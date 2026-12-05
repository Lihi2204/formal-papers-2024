module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, Reham Mansour, "The problem of
   computing a $2$-T-connected spanning subgraph with minimum number of edges in directed
   graphs", arXiv:2409.19773, https://arxiv.org/abs/2409.19773. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19773.Dominators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Linear Edge Bounds for Minimal $2$-Edge- and $2$-Vertex-Connected Digraphs

This module proves the two linear edge bounds used in the approximation-factor analysis of
Algorithm 1 and Theorem 2.2 in Jaberi and Mansour (`arXiv:2409.19773`):

1. **Edmonds (1972) for $k = 2$** (via Lovász's 1976 submodular cut-minimality proof): every
   finite $2$-edge-connected digraph admits two arc-disjoint spanning out-arborescences rooted at
   any vertex `r`; consequently every minimal $2$-edge-connected digraph on `n` vertices has at
   most `4 * (n - 1) ≤ 4 * n` directed edges.
2. **Mader (1985) for $k = 2$** (via critical-cut uncrossing and bipartite-forest counting):
   every minimal $2$-vertex-connected digraph on `n` vertices has at most `4 * n` directed edges.

## Main results

* `Papers.arxiv_2409_19773.exists_two_disjoint_outArborescences`: Edmonds' branching theorem
  for `k = 2` on finite $2$-edge-connected digraphs.
* `Papers.arxiv_2409_19773.arcCount_le_four_mul_sub_one_of_isMinimalTwoEdgeConnected`:
  `arcCount G ≤ 4 * (Fintype.card V - 1)` for minimal $2$-edge-connected `G`.
* `Papers.arxiv_2409_19773.arcCount_le_four_mul_of_isMinimalTwoEdgeConnected`:
  `arcCount G ≤ 4 * Fintype.card V` for minimal $2$-edge-connected `G`.
* `Papers.arxiv_2409_19773.arcCount_le_four_mul_of_isMinimalTwoVertexConnected`:
  `arcCount G ≤ 4 * Fintype.card V` for minimal $2$-vertex-connected `G`.

## References

* J. Edmonds, *Edge-disjoint branchings*, in Combinatorial Algorithms (R. Rustin, ed.), 1973.
* L. Lovász, *On two minimax theorems in graph*, J. Combin. Theory Ser. B 21 (1976), 96–103.
* W. Mader, *Minimal $n$-fach kantenzusammenhängende Digraphen*, J. Combin. Theory Ser. B 38
  (1985), 102–117.
* R. Jaberi and R. Mansour, *The problem of computing a $2$-T-connected spanning subgraph with
  minimum number of edges in directed graphs*, arXiv:2409.19773, 2024.
-/

open Relation TauCeti
open scoped Finset

namespace Papers.arxiv_2409_19773

public section

variable {V : Type*}

/-! ### Part 1: Edmonds' branching theorem (`k = 2`) and minimal $2$-edge-connected bound -/

/-- Number of arcs of `G` entering a vertex set `X` (from `Xᶜ` into `X`). -/
private noncomputable def inCutCard [Fintype V] (G : Digraph V) (X : Finset V) : ℕ := by
  classical
  exact #{p : V × V | G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X}

private theorem inCutCard_eq_card [Fintype V] (G : Digraph V) (X : Finset V)
    [DecidablePred fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X] :
    inCutCard G X = #{p : V × V | G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X} := by
  unfold inCutCard
  congr 1
  ext p
  simp

private theorem inCutCard_submod [Fintype V] [DecidableEq V] (G : Digraph V) (X Y : Finset V) :
    inCutCard G (X ∩ Y) + inCutCard G (X ∪ Y) ≤ inCutCard G X + inCutCard G Y := by
  classical
  simp only [inCutCard, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases hadj : G.Adj p.1 p.2 <;> by_cases h1X : p.1 ∈ X <;> by_cases h2X : p.2 ∈ X <;>
    by_cases h1Y : p.1 ∈ Y <;> by_cases h2Y : p.2 ∈ Y <;>
    simp [hadj, h1X, h2X, h1Y, h2Y]

private theorem inCutCard_sdiff_edgeDigraph_of_mem [Fintype V] (G : Digraph V)
    {u v : V} (huv : G.Adj u v) {X : Finset V} (hu : u ∉ X) (hv : v ∈ X) :
    inCutCard (G \ edgeDigraph u v) X + 1 = inCutCard G X := by
  classical
  rw [inCutCard_eq_card, inCutCard_eq_card]
  have h : (Finset.univ.filter fun p : V × V ↦
        (G \ edgeDigraph u v).Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X) =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X).erase (u, v) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdiff_edgeDigraph_adj,
      Finset.mem_erase, ne_eq, Prod.mk.injEq]
    tauto
  rw [h]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hu, hv⟩)

private theorem inCutCard_sdiff_edgeDigraph_of_not [Fintype V] (G : Digraph V)
    {u v : V} {X : Finset V} (hnot : ¬(u ∉ X ∧ v ∈ X)) :
    inCutCard (G \ edgeDigraph u v) X = inCutCard G X := by
  classical
  unfold inCutCard
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sdiff_edgeDigraph_adj]
  constructor
  · exact fun ⟨⟨hab, _⟩, ha, hb⟩ ↦ ⟨hab, ha, hb⟩
  · refine fun ⟨hab, ha, hb⟩ ↦ ⟨⟨hab, ?_⟩, ha, hb⟩
    rintro ⟨rfl, rfl⟩
    exact hnot ⟨ha, hb⟩

private theorem inCutCard_sdiff_eq_of_no_enter [Fintype V] (G F : Digraph V) (X : Finset V)
    (hno : ∀ a b : V, F.Adj a b → b ∉ X) :
    inCutCard (G \ F) X = inCutCard G X := by
  classical
  unfold inCutCard
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.sdiff_adj]
  constructor
  · exact fun ⟨⟨hab, _⟩, ha, hb⟩ ↦ ⟨hab, ha, hb⟩
  · exact fun ⟨hab, ha, hb⟩ ↦ ⟨⟨hab, fun hF ↦ hno a b hF hb⟩, ha, hb⟩

private theorem not_reachable_of_inCutCard_zero [Fintype V] {H : Digraph V} {X : Finset V}
    (h0 : inCutCard H X = 0) {r v : V} (hr : r ∉ X) (hv : v ∈ X) :
    ¬ ReflTransGen H.Adj r v := by
  classical
  intro hreach
  have hstay : ∀ x : V, ReflTransGen H.Adj r x → x ∉ X := by
    intro x hrx
    induction hrx with
    | refl => exact hr
    | @tail a b _ hab iha =>
      intro hb
      have hmem : (a, b) ∈ Finset.univ.filter fun p : V × V ↦ H.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, iha, hb⟩
      have hpos : 0 < inCutCard H X := Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
  exact hstay v hreach hv

private theorem two_le_inCutCard_of_isTwoEdgeConnected [Fintype V] {G : Digraph V}
    (hG : IsTwoEdgeConnected G) {r : V} {X : Finset V} (hX : X.Nonempty) (hr : r ∉ X) :
    2 ≤ inCutCard G X := by
  classical
  obtain ⟨v, hv⟩ := hX
  obtain ⟨hSC, hdel⟩ := isTwoEdgeConnected_iff.mp hG
  by_contra hlt
  have h01 : inCutCard G X = 0 ∨ inCutCard G X = 1 := by omega
  rcases h01 with h0 | h1
  · exact not_reachable_of_inCutCard_zero h0 hr hv ((isStronglyConnected_iff.mp hSC) r v)
  · have h1' : #(Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X) = 1 := h1
    obtain ⟨⟨a, b⟩, hab_eq⟩ := Finset.card_eq_one.mp h1'
    have hmem : (a, b) ∈ Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∉ X ∧ p.2 ∈ X := by
      rw [hab_eq]; exact Finset.mem_singleton_self _
    obtain ⟨hab, haX, hbX⟩ := (Finset.mem_filter.mp hmem).2
    dsimp only at hab haX hbX
    have hsub := inCutCard_sdiff_edgeDigraph_of_mem G hab haX hbX
    have h0' : inCutCard (G \ edgeDigraph a b) X = 0 := by omega
    exact not_reachable_of_inCutCard_zero h0' hr hv
      ((isStronglyConnected_iff.mp (hdel a b hab)) r v)

private theorem reachable_of_one_le_inCutCard [Fintype V] {H : Digraph V} {r : V}
    (hcut : ∀ X : Finset V, X.Nonempty → r ∉ X → 1 ≤ inCutCard H X) :
    ∀ v : V, ReflTransGen H.Adj r v := by
  classical
  intro v
  by_contra hnot
  let X : Finset V := Finset.univ.filter fun x : V ↦ ¬ ReflTransGen H.Adj r x
  have hmemX : ∀ x : V, x ∈ X ↔ ¬ ReflTransGen H.Adj r x := fun x ↦ by simp [X]
  have hX : X.Nonempty := ⟨v, (hmemX v).mpr hnot⟩
  have hrX : r ∉ X := by simp [X, ReflTransGen.refl]
  have hpos : 0 < inCutCard H X := Nat.lt_of_lt_of_le Nat.zero_lt_one (hcut X hX hrX)
  obtain ⟨⟨a, b⟩, hab⟩ := Finset.card_pos.mp hpos
  obtain ⟨hadj, haX, hbX⟩ := (Finset.mem_filter.mp hab).2
  have hra : ReflTransGen H.Adj r a := not_not.mp ((hmemX a).not.mp haX)
  have hnb : ¬ ReflTransGen H.Adj r b := (hmemX b).mp hbX
  exact hnb (hra.tail hadj)

/-- **Edmonds (1972) branching theorem for `k = 2`**: every finite $2$-edge-connected digraph
admits two arc-disjoint spanning out-arborescences `T₁ ≤ G` and `T₂ ≤ G \ T₁` rooted at `r`. -/
theorem exists_two_disjoint_outArborescences [Finite V] {G : Digraph V}
    (hG : IsTwoEdgeConnected G) (r : V) :
    ∃ T₁ T₂ : Digraph V,
      T₁ ≤ G ∧ T₂ ≤ G \ T₁ ∧ T₁.IsOutArborescence r ∧ T₂.IsOutArborescence r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  -- Grow a partial out-arborescence `F` on `U ∋ r` maintaining `inCutCard (G \ F) X ≥ 1`.
  have hgrow : ∀ k : ℕ, ∀ (U : Finset V) (F : Digraph V),
      #(Finset.univ \ U) = k → r ∈ U → F ≤ G →
      (∀ x ∈ U, ReflTransGen F.Adj r x) →
      (∀ a b : V, F.Adj a b → a ∈ U ∧ b ∈ U) →
      (∀ u : V, ¬ F.Adj u r) →
      (∀ v ∈ U, v ≠ r → ∃! u : V, F.Adj u v) →
      (∀ X : Finset V, X.Nonempty → r ∉ X → 1 ≤ inCutCard (G \ F) X) →
      ∃ T₁ : Digraph V, T₁ ≤ G ∧ T₁.IsOutArborescence r ∧
        ∀ X : Finset V, X.Nonempty → r ∉ X → 1 ≤ inCutCard (G \ T₁) X := by
    intro k
    induction k with
    | zero =>
      intro U F hk _ hFG hreach _ hno_r huniq hcut
      have hU : U = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
        exact Finset.Subset.antisymm (Finset.subset_univ U) hk
      refine ⟨F, hFG, Digraph.isOutArborescence_iff.mpr ⟨hno_r, ?_, ?_⟩, hcut⟩
      · intro v hvr; exact huniq v (hU ▸ Finset.mem_univ v) hvr
      · intro v; exact hreach v (hU ▸ Finset.mem_univ v)
    | succ k ih =>
      intro U F hk hrU hFG hreach hF_in hno_r huniq hcut
      let tight : Finset (Finset V) :=
        Finset.univ.filter fun X : Finset V ↦
          r ∉ X ∧ (X \ U).Nonempty ∧ inCutCard (G \ F) X = 1
      have hsafe : ∃ u v : V, (G \ F).Adj u v ∧ u ∈ U ∧ v ∉ U ∧
          ∀ Y : Finset V, Y.Nonempty → r ∉ Y →
            1 ≤ inCutCard ((G \ F) \ edgeDigraph u v) Y := by
        by_cases ht : tight.Nonempty
        · obtain ⟨X₀, hX₀_mem, hX₀_min⟩ := Finset.exists_min_image tight Finset.card ht
          obtain ⟨hrX₀, hX₀U, hcutX₀⟩ := (Finset.mem_filter.mp hX₀_mem).2
          have hr_sdiff : r ∉ X₀ \ U := fun h ↦ hrX₀ (Finset.mem_sdiff.mp h).1
          have h2 : 2 ≤ inCutCard (G \ F) (X₀ \ U) := by
            rw [inCutCard_sdiff_eq_of_no_enter G F (X₀ \ U) (fun a b hab hb ↦
              (Finset.mem_sdiff.mp hb).2 (hF_in a b hab).2)]
            exact two_le_inCutCard_of_isTwoEdgeConnected hG hX₀U hr_sdiff
          have hex_uv : ∃ u v : V, (G \ F).Adj u v ∧ u ∈ X₀ ∩ U ∧ v ∈ X₀ \ U := by
            by_contra hnone
            push Not at hnone
            have hsub : (Finset.univ.filter fun p : V × V ↦
                  (G \ F).Adj p.1 p.2 ∧ p.1 ∉ X₀ \ U ∧ p.2 ∈ X₀ \ U) ⊆
                (Finset.univ.filter fun p : V × V ↦
                  (G \ F).Adj p.1 p.2 ∧ p.1 ∉ X₀ ∧ p.2 ∈ X₀) := by
              intro ⟨a, b⟩ hab
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hab ⊢
              obtain ⟨hadj, ha_not, hbX₀, hbU⟩ := hab
              refine ⟨hadj, fun haX₀ ↦ ?_, hbX₀⟩
              have haU : a ∈ U := by_contra fun haU ↦ ha_not ⟨haX₀, haU⟩
              exact hnone a b hadj (Finset.mem_inter.mpr ⟨haX₀, haU⟩)
                (Finset.mem_sdiff.mpr ⟨hbX₀, hbU⟩)
            have hle : inCutCard (G \ F) (X₀ \ U) ≤ inCutCard (G \ F) X₀ := by
              rw [inCutCard_eq_card, inCutCard_eq_card]
              exact Finset.card_le_card hsub
            omega
          obtain ⟨u, v, huv, hu_inter, hv_sdiff⟩ := hex_uv
          obtain ⟨huX₀, huU⟩ := Finset.mem_inter.mp hu_inter
          obtain ⟨hvX₀, hvU⟩ := Finset.mem_sdiff.mp hv_sdiff
          refine ⟨u, v, huv, huU, hvU, fun Y hY hrY ↦ ?_⟩
          by_cases hcross : u ∉ Y ∧ v ∈ Y
          · have hsub1 := inCutCard_sdiff_edgeDigraph_of_mem (G \ F) huv hcross.1 hcross.2
            have hY_ge1 := hcut Y hY hrY
            by_contra hlt
            have hY1 : inCutCard (G \ F) Y = 1 := by omega
            have hv_inter : v ∈ (X₀ ∩ Y) \ U :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvX₀, hcross.2⟩, hvU⟩
            have hXY_ne : (X₀ ∩ Y).Nonempty := ⟨v, (Finset.mem_sdiff.mp hv_inter).1⟩
            have hXY_r : r ∉ X₀ ∩ Y := fun h ↦ hrX₀ (Finset.mem_inter.mp h).1
            have hXUY_ne : (X₀ ∪ Y).Nonempty := hY.mono Finset.subset_union_right
            have hXUY_r : r ∉ X₀ ∪ Y := by
              simp only [Finset.mem_union, not_or]; exact ⟨hrX₀, hrY⟩
            have h1 := hcut (X₀ ∩ Y) hXY_ne hXY_r
            have h2' := hcut (X₀ ∪ Y) hXUY_ne hXUY_r
            have hsm := inCutCard_submod (G \ F) X₀ Y
            have hinter1 : inCutCard (G \ F) (X₀ ∩ Y) = 1 := by omega
            have hinter_mem : X₀ ∩ Y ∈ tight :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY_r, ⟨v, hv_inter⟩, hinter1⟩
            have hcard_le : #X₀ ≤ #(X₀ ∩ Y) := hX₀_min (X₀ ∩ Y) hinter_mem
            have hcard_lt : #(X₀ ∩ Y) < #X₀ :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨Finset.inter_subset_left, fun heq ↦ hcross.1
                  (Finset.mem_inter.mp (heq ▸ huX₀)).2⟩)
            omega
          · rw [inCutCard_sdiff_edgeDigraph_of_not (G \ F) hcross]
            exact hcut Y hY hrY
        · have hne : (Finset.univ \ U).Nonempty := Finset.card_pos.mp (by omega)
          have hr_not : r ∉ Finset.univ \ U := by simp [hrU]
          have hpos : 0 < inCutCard (G \ F) (Finset.univ \ U) :=
            Nat.lt_of_lt_of_le Nat.zero_lt_one (hcut _ hne hr_not)
          rw [inCutCard_eq_card] at hpos
          obtain ⟨⟨u, v⟩, huv_mem⟩ := Finset.card_pos.mp hpos
          obtain ⟨huv, hu_not, hv_in⟩ := (Finset.mem_filter.mp huv_mem).2
          dsimp only at huv hu_not hv_in
          have huU : u ∈ U := by simpa using hu_not
          have hvU : v ∉ U := (Finset.mem_sdiff.mp hv_in).2
          refine ⟨u, v, huv, huU, hvU, fun Y hY hrY ↦ ?_⟩
          by_cases hcross : u ∉ Y ∧ v ∈ Y
          · have hsub1 := inCutCard_sdiff_edgeDigraph_of_mem (G \ F) huv hcross.1 hcross.2
            have hY_ge1 := hcut Y hY hrY
            have hY_ne1 : inCutCard (G \ F) Y ≠ 1 := fun h1 ↦
              ht ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrY,
                ⟨v, Finset.mem_sdiff.mpr ⟨hcross.2, hvU⟩⟩, h1⟩⟩
            omega
          · rw [inCutCard_sdiff_edgeDigraph_of_not (G \ F) hcross]
            exact hcut Y hY hrY
      obtain ⟨u, v, huv, huU, hvU, hcut'⟩ := hsafe
      let U' : Finset V := insert v U
      let F' : Digraph V := F ⊔ edgeDigraph u v
      have hvr : v ≠ r := fun h ↦ hvU (h ▸ hrU)
      have hsdiff_eq : G \ F' = (G \ F) \ edgeDigraph u v := by
        ext a b
        simp only [F', Digraph.sdiff_adj, Digraph.sup_adj, edgeDigraph_adj]
        tauto
      have hk' : #(Finset.univ \ U') = k := by
        have h : Finset.univ \ U' = (Finset.univ \ U).erase v := by
          ext x
          simp only [U', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or,
            Finset.mem_erase, ne_eq]
        rw [h]
        have hmem : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
        have := Finset.card_erase_add_one hmem
        omega
      refine ih U' F' hk' (Finset.mem_insert_of_mem hrU)
        (sup_le hFG (edgeDigraph_le_iff.mpr huv.1)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxU
        · exact (ReflTransGen.mono (fun _ _ h ↦ Or.inl h) r u (hreach u huU)).tail
            (Or.inr ⟨rfl, rfl⟩)
        · exact ReflTransGen.mono (fun _ _ h ↦ Or.inl h) r x (hreach x hxU)
      · intro a b hab
        rcases hab with hab | ⟨ha, hb⟩
        · exact ⟨Finset.mem_insert_of_mem (hF_in a b hab).1,
            Finset.mem_insert_of_mem (hF_in a b hab).2⟩
        · rw [ha, hb]
          exact ⟨Finset.mem_insert_of_mem huU, Finset.mem_insert_self v U⟩
      · intro a ha
        rcases ha with ha | ⟨_, hr⟩
        · exact hno_r a ha
        · exact hvr hr.symm
      · intro x hx hxr
        rcases Finset.mem_insert.mp hx with hxv | hxU
        · rw [hxv]
          refine ⟨u, Or.inr ⟨rfl, rfl⟩, fun a ha ↦ ?_⟩
          rcases ha with ha | ⟨ha, _⟩
          · exact (hvU (hF_in a v ha).2).elim
          · exact ha
        · obtain ⟨a₀, ha₀, huniq₀⟩ := huniq x hxU hxr
          refine ⟨a₀, Or.inl ha₀, fun a ha ↦ ?_⟩
          rcases ha with ha | ⟨_, hxv⟩
          · exact huniq₀ a ha
          · exact (hvU (hxv ▸ hxU)).elim
      · intro Y hY hrY
        rw [hsdiff_eq]
        exact hcut' Y hY hrY
  obtain ⟨T₁, hT₁G, hT₁arb, hcut₁⟩ := hgrow #(Finset.univ \ ({r} : Finset V)) {r} ⊥ rfl
    (Finset.mem_singleton_self r) bot_le
    (fun x hx ↦ (Finset.mem_singleton.mp hx).symm ▸ ReflTransGen.refl)
    (fun _ _ h ↦ False.elim h) (fun _ h ↦ False.elim h)
    (fun v hv hvr ↦ (hvr (Finset.mem_singleton.mp hv)).elim)
    (fun X hX hrX ↦ by
      have hbot : G \ (⊥ : Digraph V) = G := by ext a b; simp
      rw [hbot]
      have h2 := two_le_inCutCard_of_isTwoEdgeConnected hG hX hrX
      omega)
  have hreach₂ : ∀ v : V, ReflTransGen (G \ T₁).Adj r v :=
    reachable_of_one_le_inCutCard hcut₁
  obtain ⟨T₂, hT₂le, hT₂arb⟩ := exists_isOutArborescence_of_reachable hreach₂
  exact ⟨T₁, T₂, hT₁G, hT₂le, hT₁arb, hT₂arb⟩

/-- Every finite minimal $2$-edge-connected digraph has at most `4 * (|V| - 1)` directed edges
(consequence of Edmonds' 1972 branching theorem for `k = 2`). -/
theorem arcCount_le_four_mul_sub_one_of_isMinimalTwoEdgeConnected [Fintype V] {G : Digraph V}
    (hG : IsMinimalTwoEdgeConnected G) :
    arcCount G ≤ 4 * (Fintype.card V - 1) := by
  obtain ⟨h2e, hmin⟩ := isMinimalTwoEdgeConnected_iff.mp hG
  by_cases hne : Nonempty V
  · obtain ⟨r⟩ := hne
    obtain ⟨T₁, T₂, hT₁le, hT₂le, hT₁arb, hT₂arb⟩ :=
      exists_two_disjoint_outArborescences h2e r
    obtain ⟨R₁, R₂, hR₁le, hR₂le, hR₁arb, hR₂arb⟩ :=
      exists_two_disjoint_outArborescences h2e.reverse r
    let H : Digraph V := T₁ ⊔ T₂ ⊔ R₁.reverse ⊔ R₂.reverse
    have hHle : H ≤ G := by
      refine sup_le (sup_le (sup_le hT₁le (hT₂le.trans sdiff_le)) ?_) ?_
      · intro a b hab; exact hR₁le (Digraph.reverse_adj.mp hab)
      · intro a b hab; exact (hR₂le (Digraph.reverse_adj.mp hab)).1
    have hH2e : IsTwoEdgeConnected H := by
      have hreach_from : ∀ (D : Digraph V), (T₁ ≤ D ∨ T₂ ≤ D) → ∀ v : V, ReflTransGen D.Adj r v :=
        fun D hD v ↦ by
          rcases hD with h1 | h2
          · exact ReflTransGen.mono (fun _ _ h ↦ h1 h) r v
              ((Digraph.isOutArborescence_iff.mp hT₁arb).2.2 v)
          · exact ReflTransGen.mono (fun _ _ h ↦ h2 h) r v
              ((Digraph.isOutArborescence_iff.mp hT₂arb).2.2 v)
      have hreach_to : ∀ (D : Digraph V), (R₁.reverse ≤ D ∨ R₂.reverse ≤ D) →
          ∀ u : V, ReflTransGen D.Adj u r :=
        fun D hD u ↦ by
          rcases hD with h1 | h2
          · exact ReflTransGen.mono (fun _ _ h ↦ h1 h) u r
              (Relation.reflTransGen_swap.mpr ((Digraph.isOutArborescence_iff.mp hR₁arb).2.2 u))
          · exact ReflTransGen.mono (fun _ _ h ↦ h2 h) u r
              (Relation.reflTransGen_swap.mpr ((Digraph.isOutArborescence_iff.mp hR₂arb).2.2 u))
      rw [isTwoEdgeConnected_iff]
      refine ⟨isStronglyConnected_iff.mpr fun u v ↦
        (hreach_to H (Or.inl (le_trans le_sup_right le_sup_left)) u).trans
          (hreach_from H (Or.inl (le_trans (le_trans le_sup_left le_sup_left) le_sup_left)) v),
        fun a b _ ↦ isStronglyConnected_iff.mpr fun u v ↦ ?_⟩
      have h1 : T₁ ≤ H \ edgeDigraph a b ∨ T₂ ≤ H \ edgeDigraph a b := by
        by_cases hT₁ab : T₁.Adj a b
        · right
          intro x y hxy
          refine ⟨Or.inl (Or.inl (Or.inr hxy)), ?_⟩
          rintro ⟨rfl, rfl⟩
          exact (hT₂le hxy).2 hT₁ab
        · left
          intro x y hxy
          refine ⟨Or.inl (Or.inl (Or.inl hxy)), ?_⟩
          rintro ⟨rfl, rfl⟩
          exact hT₁ab hxy
      have h2 : R₁.reverse ≤ H \ edgeDigraph a b ∨ R₂.reverse ≤ H \ edgeDigraph a b := by
        by_cases hR₁ba : R₁.Adj b a
        · right
          intro x y hxy
          refine ⟨Or.inr hxy, ?_⟩
          rintro ⟨rfl, rfl⟩
          exact (hR₂le (Digraph.reverse_adj.mp hxy)).2 hR₁ba
        · left
          intro x y hxy
          refine ⟨Or.inl (Or.inr hxy), ?_⟩
          rintro ⟨rfl, rfl⟩
          exact hR₁ba (Digraph.reverse_adj.mp hxy)
      exact (hreach_to _ h2 u).trans (hreach_from _ h1 v)
    have hEq : H = G := by
      by_contra hne'
      have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
        by_contra hall
        push Not at hall
        exact hne' (le_antisymm hHle fun u v huv ↦ hall u v huv)
      obtain ⟨u, v, huv, hnot⟩ := hex
      have hle : H ≤ G \ edgeDigraph u v := by
        intro a b hab
        refine ⟨hHle hab, ?_⟩
        rintro ⟨rfl, rfl⟩
        exact hnot hab
      exact hmin u v huv (hH2e.mono hle)
    rw [← hEq]
    dsimp only [H]
    have h1 := arcCount_sup_le (T₁ ⊔ T₂ ⊔ R₁.reverse) R₂.reverse
    have h2 := arcCount_sup_le (T₁ ⊔ T₂) R₁.reverse
    have h3 := arcCount_sup_le T₁ T₂
    rw [arcCount_reverse, arcCount_of_isOutArborescence hR₂arb] at h1
    rw [arcCount_reverse, arcCount_of_isOutArborescence hR₁arb] at h2
    rw [arcCount_of_isOutArborescence hT₁arb, arcCount_of_isOutArborescence hT₂arb] at h3
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hne
    have h0 : arcCount G = 0 := by
      rw [arcCount_eq_natCard]
      have : IsEmpty {p : V × V // G.Adj p.1 p.2} := ⟨fun ⟨⟨v, _⟩, _⟩ ↦ IsEmpty.false v⟩
      simp
    omega

/-- Every finite minimal $2$-edge-connected digraph has at most `4 * |V|` directed edges. -/
theorem arcCount_le_four_mul_of_isMinimalTwoEdgeConnected [Fintype V] {G : Digraph V}
    (hG : IsMinimalTwoEdgeConnected G) :
    arcCount G ≤ 4 * Fintype.card V :=
  (arcCount_le_four_mul_sub_one_of_isMinimalTwoEdgeConnected hG).trans (by omega)

/-! ### Part 2: Mader's theorem (`k = 2`) for minimal $2$-vertex-connected digraphs -/

/-- A critical $1$-vertex cut `(S, z)` for an arc `(u, v)`: `u ∈ S`, `z ∉ S`, `v ∉ S`, `v ≠ z`,
and `(u, v)` is the unique arc from `S` into `(V \ {z}) \ S`. -/
private def IsCritCut (G : Digraph V) (u v : V) (S : Finset V) (z : V) : Prop :=
  u ∈ S ∧ z ∉ S ∧ v ∉ S ∧ v ≠ z ∧
    ∀ a ∈ S, ∀ b : V, G.Adj a b → b ∉ S → b ≠ z → a = u ∧ b = v

private theorem IsCritCut.reverse [Fintype V] [DecidableEq V] {G : Digraph V} {u v z : V}
    {S : Finset V} (h : IsCritCut G u v S z) :
    IsCritCut G.reverse v u ((Finset.univ.erase z) \ S) z := by
  obtain ⟨huS, hzS, hvS, hvz, huniq⟩ := h
  refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvz, Finset.mem_univ _⟩, hvS⟩,
    fun h ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl,
    fun h ↦ (Finset.mem_sdiff.mp h).2 huS,
    fun h ↦ hzS (h ▸ huS),
    fun b hb a hab ha_not haz ↦ ?_⟩
  have haS : a ∈ S := by
    by_contra haS
    exact ha_not (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨haz, Finset.mem_univ _⟩, haS⟩)
  have hbz : b ≠ z := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hb).1).1
  have hbS : b ∉ S := (Finset.mem_sdiff.mp hb).2
  obtain ⟨rfl, rfl⟩ := huniq a haS b hab hbS hbz
  exact ⟨rfl, rfl⟩

private theorem isMinimalTwoVertexConnected_reverse {G : Digraph V}
    (hG : IsMinimalTwoVertexConnected G) :
    IsMinimalTwoVertexConnected G.reverse := by
  obtain ⟨h2v, hmin⟩ := isMinimalTwoVertexConnected_iff.mp hG
  rw [isMinimalTwoVertexConnected_iff]
  refine ⟨h2v.reverse, fun u v huv hdel ↦ hmin v u huv ?_⟩
  have hEq : (G.reverse \ edgeDigraph u v).reverse = G \ edgeDigraph v u := by
    ext a b
    simp only [Digraph.reverse_adj, sdiff_edgeDigraph_adj, and_comm]
  exact hEq ▸ hdel.reverse

private theorem not_adj_self_of_isMinimalTwoVertexConnected {G : Digraph V}
    (hmin : IsMinimalTwoVertexConnected G) (u : V) : ¬ G.Adj u u := by
  obtain ⟨h2v, hdel⟩ := isMinimalTwoVertexConnected_iff.mp hmin
  obtain ⟨hSC, hcard, hnoSAP⟩ := isTwoVertexConnected_iff.mp h2v
  intro huu
  let G' := G \ edgeDigraph u u
  have hreach_eq : ∀ {a b : V}, ReflTransGen G.Adj a b → ReflTransGen G'.Adj a b := by
    intro a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | @tail x y _ hxy ih =>
      by_cases h : x = u ∧ y = u
      · have hxy' : x = y := h.1.trans h.2.symm
        exact hxy' ▸ ih
      · exact ih.tail ⟨hxy, h⟩
  have hreach_ind : ∀ (w : V) {a b : ↑({w}ᶜ : Set V)},
      ReflTransGen (G.induce ({w}ᶜ : Set V)).Adj a b →
      ReflTransGen (G'.induce ({w}ᶜ : Set V)).Adj a b := by
    intro w a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | @tail x y _ hxy ih =>
      by_cases h : x.1 = u ∧ y.1 = u
      · have hxy_eq : x = y := Subtype.ext (h.1.trans h.2.symm)
        exact hxy_eq ▸ ih
      · exact ih.tail (Digraph.induce_adj.mpr ⟨Digraph.induce_adj.mp hxy, h⟩)
  have hG'2v : IsTwoVertexConnected G' := by
    rw [isTwoVertexConnected_iff]
    refine ⟨isStronglyConnected_iff.mpr fun a b ↦ hreach_eq ((isStronglyConnected_iff.mp hSC) a b),
      hcard, fun w hSAP ↦ ?_⟩
    have hnot := (isStrongArticulationPoint_iff.mp hSAP).2
    have hSCw : IsStronglyConnected (G.induce ({w}ᶜ : Set V)) :=
      by_contra fun h ↦ hnoSAP w (isStrongArticulationPoint_iff.mpr ⟨hSC, h⟩)
    exact hnot (isStronglyConnected_iff.mpr fun a b ↦
      hreach_ind w ((isStronglyConnected_iff.mp hSCw) a b))
  exact hdel u u huu hG'2v

private theorem exists_isCritCut_of_isMinimalTwoVertexConnected [Finite V]
    {G : Digraph V} (hmin : IsMinimalTwoVertexConnected G) {u v : V} (huv : G.Adj u v) :
    ∃ (S : Finset V) (z : V), IsCritCut G u v S z := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨h2v, hdel⟩ := isMinimalTwoVertexConnected_iff.mp hmin
  obtain ⟨hSC, hcard, hnoSAP⟩ := isTwoVertexConnected_iff.mp h2v
  let G' := G \ edgeDigraph u v
  have hSC' : IsStronglyConnected G' :=
    (isTwoEdgeConnected_iff.mp h2v.isTwoEdgeConnected).2 u v huv
  have hnot2v : ¬ IsTwoVertexConnected G' := hdel u v huv
  have hex_sap : ∃ z : V, ¬ IsStronglyConnected (G'.induce ({z}ᶜ : Set V)) := by
    by_contra hall
    push Not at hall
    exact hnot2v (isTwoVertexConnected_iff.mpr ⟨hSC', hcard, fun z hSAP ↦
      (isStrongArticulationPoint_iff.mp hSAP).2 (hall z)⟩)
  obtain ⟨z, hz_notSC⟩ := hex_sap
  have hz_SC : IsStronglyConnected (G.induce ({z}ᶜ : Set V)) :=
    by_contra fun h ↦ hnoSAP z (isStrongArticulationPoint_iff.mpr ⟨hSC, h⟩)
  have huv_ne_z : u ≠ z ∧ v ≠ z := by
    by_contra h
    have hEq : G'.induce ({z}ᶜ : Set V) = G.induce ({z}ᶜ : Set V) := by
      ext ⟨a, ha⟩ ⟨b, hb⟩
      simp only [G', Digraph.induce_adj, sdiff_edgeDigraph_adj, and_iff_left_iff_imp]
      rintro _ ⟨rfl, rfl⟩
      exact h ⟨ha, hb⟩
    exact hz_notSC (hEq ▸ hz_SC)
  obtain ⟨huz, hvz⟩ := huv_ne_z
  have hnot_uv : ¬ ReflTransGen (G'.induce ({z}ᶜ : Set V)).Adj ⟨u, huz⟩ ⟨v, hvz⟩ := by
    intro hreach_uv
    apply hz_notSC
    rw [isStronglyConnected_iff]
    intro a b
    have hlift : ∀ {x y : ↑({z}ᶜ : Set V)},
        ReflTransGen (G.induce ({z}ᶜ : Set V)).Adj x y →
        ReflTransGen (G'.induce ({z}ᶜ : Set V)).Adj x y := by
      intro x y hxy
      induction hxy with
      | refl => exact ReflTransGen.refl
      | @tail c d _ hcd ih =>
        by_cases hcd_uv : c.1 = u ∧ d.1 = v
        · have hc : c = ⟨u, huz⟩ := Subtype.ext hcd_uv.1
          have hd : d = ⟨v, hvz⟩ := Subtype.ext hcd_uv.2
          exact (hc ▸ ih).trans (hd ▸ hreach_uv)
        · exact ih.tail (Digraph.induce_adj.mpr ⟨Digraph.induce_adj.mp hcd, hcd_uv⟩)
    exact hlift ((isStronglyConnected_iff.mp hz_SC) a b)
  let S : Finset V := Finset.univ.filter fun x : V ↦
    ∃ hx : x ≠ z, ReflTransGen (G'.induce ({z}ᶜ : Set V)).Adj ⟨u, huz⟩ ⟨x, hx⟩
  refine ⟨S, z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, ReflTransGen.refl⟩,
    fun h ↦ (Finset.mem_filter.mp h).2.1 rfl,
    fun h ↦ hnot_uv (Finset.mem_filter.mp h).2.2, hvz, fun a ha b hab hbS hbz ↦ ?_⟩
  obtain ⟨haz, hreach_a⟩ := (Finset.mem_filter.mp ha).2
  by_contra hne
  apply hbS
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz, ?_⟩
  exact hreach_a.tail (Digraph.induce_adj.mpr ⟨hab, hne⟩)

private theorem two_le_card_of_isCritCut [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hloop : ∀ x : V, ¬ G.Adj x x) {u v z : V} {S : Finset V}
    (hcut : IsCritCut G u v S z) (hdeg : 3 ≤ #{w : V | G.Adj u w}) :
    2 ≤ #S := by
  classical
  have hsub : (Finset.univ.filter fun w : V ↦ G.Adj u w) ⊆
      insert z (insert v (S.erase u)) := by
    intro w hw
    have huw : G.Adj u w := (Finset.mem_filter.mp hw).2
    have hwu : w ≠ u := fun h ↦ hloop u (h ▸ huw)
    by_cases hwz : w = z
    · exact Finset.mem_insert.mpr (Or.inl hwz)
    · by_cases hwv : w = v
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hwv))
      · by_cases hwS : w ∈ S
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨hwu, hwS⟩))
        · exact (hwv (hcut.2.2.2.2 u hcut.1 w huw hwS hwz).2).elim
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le z (insert v (S.erase u))
  have h3 := Finset.card_insert_le v (S.erase u)
  have h4 : #(S.erase u) + 1 = #S := Finset.card_erase_add_one hcut.1
  omega

private theorem univ_subset_insert_of_no_exit {G : Digraph V}
    (h2v : IsTwoVertexConnected G) {A : Finset V} (hA : A.Nonempty) (c : V) (hcA : c ∉ A)
    (hno : ∀ a ∈ A, ∀ b : V, G.Adj a b → b ∈ A ∨ b = c) :
    ∀ x : V, x ∈ A ∨ x = c := by
  obtain ⟨hSC, _, hnoSAP⟩ := isTwoVertexConnected_iff.mp h2v
  intro x
  by_contra hnot
  push Not at hnot
  obtain ⟨hxA, hxc⟩ := hnot
  obtain ⟨a₀, ha₀⟩ := hA
  have ha₀c : a₀ ≠ c := fun h ↦ hcA (h ▸ ha₀)
  have hSCc : IsStronglyConnected (G.induce ({c}ᶜ : Set V)) :=
    by_contra fun h ↦ hnoSAP c (isStrongArticulationPoint_iff.mpr ⟨hSC, h⟩)
  have hstay : ∀ y : ↑({c}ᶜ : Set V),
      ReflTransGen (G.induce ({c}ᶜ : Set V)).Adj ⟨a₀, ha₀c⟩ y → y.1 ∈ A := by
    intro y hy
    induction hy with
    | refl => exact ha₀
    | @tail p q _ hpq ih =>
      exact (hno p.1 ih q.1 (Digraph.induce_adj.mp hpq)).resolve_right q.2
  exact hxA (hstay ⟨x, hxc⟩ ((isStronglyConnected_iff.mp hSCc) ⟨a₀, ha₀c⟩ ⟨x, hxc⟩))

private theorem univ_eq_of_no_exit {G : Digraph V}
    (hSC : IsStronglyConnected G) {A : Finset V} (hA : A.Nonempty)
    (hno : ∀ a ∈ A, ∀ b : V, G.Adj a b → b ∈ A) :
    ∀ x : V, x ∈ A := by
  obtain ⟨a₀, ha₀⟩ := hA
  intro x
  have hstay : ∀ y : V, ReflTransGen G.Adj a₀ y → y ∈ A := by
    intro y hy
    induction hy with
    | refl => exact ha₀
    | @tail p q _ hpq ih => exact hno p ih q hpq
  exact hstay x ((isStronglyConnected_iff.mp hSC) a₀ x)

private theorem not_min_critCut_left [Fintype V] [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hmin : IsMinimalTwoVertexConnected G) {F : Finset (V × V)}
    (hF_adj : ∀ e ∈ F, G.Adj e.1 e.2)
    (hF_out_deg : ∀ e ∈ F, 3 ≤ #{w : V | G.Adj e.1 w})
    (hF_out : ∀ e ∈ F, ∃ v' : V, v' ≠ e.2 ∧ (e.1, v') ∈ F)
    {u v z : V} {S : Finset V} (huvF : (u, v) ∈ F) (hcut : IsCritCut G u v S z)
    (hminimal : ∀ e' ∈ F, ∀ (S' : Finset V) (z' : V), IsCritCut G e'.1 e'.2 S' z' →
      #S ≤ #S' ∧ #S ≤ #((Finset.univ.erase z') \ S')) :
    False := by
  have h2v : IsTwoVertexConnected G := (isMinimalTwoVertexConnected_iff.mp hmin).1
  have hSC : IsStronglyConnected G := (isTwoVertexConnected_iff.mp h2v).1
  have hloop := not_adj_self_of_isMinimalTwoVertexConnected hmin
  have h2S : 2 ≤ #S := two_le_card_of_isCritCut hloop hcut (hF_out_deg (u, v) huvF)
  obtain ⟨v', hv'v, huv'F⟩ := hF_out (u, v) huvF
  have huv' : G.Adj u v' := hF_adj (u, v') huv'F
  have huv : G.Adj u v := hF_adj (u, v) huvF
  have hv'_cases : v' ∈ S ∨ v' = z := by
    by_contra h
    push Not at h
    exact hv'v (hcut.2.2.2.2 u hcut.1 v' huv' h.1 h.2).2
  obtain ⟨S', z', hcut'⟩ := exists_isCritCut_of_isMinimalTwoVertexConnected hmin huv'
  obtain ⟨_, hS_le_Sbar'⟩ := hminimal (u, v') huv'F S' z' hcut'
  have hv_in : v ∈ S' ∨ v = z' := by
    by_contra h
    push Not at h
    exact hv'v (hcut'.2.2.2.2 u hcut'.1 v huv h.1 h.2).2.symm
  rcases hv'_cases with hv'S | hv'z
  · -- Case 1: `v' ∈ S`
    by_cases hz'S : z' ∈ S
    · -- Subcase 1a: `z' ∈ S`
      have hcov : ∀ x : V, x ∈ S ∪ S' ∨ x = z := by
        by_cases hzS' : z ∈ S'
        · intro x
          refine Or.inl (univ_eq_of_no_exit hSC ⟨u, Finset.mem_union_left _ hcut.1⟩ ?_ x)
          intro a ha b hab
          by_contra hb_not
          have hbS : b ∉ S := fun h ↦ hb_not (Finset.mem_union_left _ h)
          have hbS' : b ∉ S' := fun h ↦ hb_not (Finset.mem_union_right _ h)
          have hbz : b ≠ z := fun h ↦ hbS' (h ▸ hzS')
          have hbz' : b ≠ z' := fun h ↦ hbS (h ▸ hz'S)
          rcases Finset.mem_union.mp ha with haS | haS'
          · obtain ⟨_, rfl⟩ := hcut.2.2.2.2 a haS b hab hbS hbz
            rcases hv_in with h | h
            · exact hbS' h
            · exact hbz' h
          · obtain ⟨_, rfl⟩ := hcut'.2.2.2.2 a haS' b hab hbS' hbz'
            exact hbS hv'S
        · refine univ_subset_insert_of_no_exit h2v ⟨u, Finset.mem_union_left _ hcut.1⟩ z
            (by simp [hcut.2.1, hzS']) fun a ha b hab ↦ ?_
          by_contra hnot
          push Not at hnot
          obtain ⟨hb_not, hbz⟩ := hnot
          have hbS : b ∉ S := fun h ↦ hb_not (Finset.mem_union_left _ h)
          have hbS' : b ∉ S' := fun h ↦ hb_not (Finset.mem_union_right _ h)
          have hbz' : b ≠ z' := fun h ↦ hbS (h ▸ hz'S)
          rcases Finset.mem_union.mp ha with haS | haS'
          · obtain ⟨_, rfl⟩ := hcut.2.2.2.2 a haS b hab hbS hbz
            rcases hv_in with h | h
            · exact hbS' h
            · exact hbz' h
          · obtain ⟨_, rfl⟩ := hcut'.2.2.2.2 a haS' b hab hbS' hbz'
            exact hbS hv'S
      have hsub : (Finset.univ.erase z') \ S' ⊆ insert z ((S.erase u).erase z') := by
        intro w hw
        obtain ⟨hwz', hwS'⟩ := Finset.mem_sdiff.mp hw
        have hne_z' : w ≠ z' := (Finset.mem_erase.mp hwz').1
        have hne_u : w ≠ u := fun h ↦ hwS' (h ▸ hcut'.1)
        rcases hcov w with h | hwz
        · rcases Finset.mem_union.mp h with hwS | hwS'2
          · exact Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hne_z', Finset.mem_erase.mpr ⟨hne_u, hwS⟩⟩)
          · exact (hwS' hwS'2).elim
        · rw [hwz]; exact Finset.mem_insert_self z _
      have huz' : z' ≠ u := fun h ↦ hcut'.2.1 (h ▸ hcut'.1)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le z ((S.erase u).erase z')
      have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huz', hz'S⟩)
      have h4 := Finset.card_erase_add_one hcut.1
      omega
    · by_cases hzz' : z = z'
      · -- Subcase 1b: `z' ∉ S ∧ z = z'`
        have hzS' : z ∉ S' := hzz'.symm ▸ hcut'.2.1
        have hcov : ∀ x : V, x ∈ S ∪ S' ∨ x = z :=
          univ_subset_insert_of_no_exit h2v ⟨u, Finset.mem_union_left _ hcut.1⟩ z
            (by simp [hcut.2.1, hzS']) fun a ha b hab ↦ by
              by_contra hnot
              push Not at hnot
              obtain ⟨hb_not, hbz⟩ := hnot
              have hbS : b ∉ S := fun h ↦ hb_not (Finset.mem_union_left _ h)
              have hbS' : b ∉ S' := fun h ↦ hb_not (Finset.mem_union_right _ h)
              rcases Finset.mem_union.mp ha with haS | haS'
              · obtain ⟨_, rfl⟩ := hcut.2.2.2.2 a haS b hab hbS hbz
                rcases hv_in with h | h
                · exact hbS' h
                · exact hbz (h.trans hzz'.symm)
              · obtain ⟨_, rfl⟩ := hcut'.2.2.2.2 a haS' b hab hbS' (hzz' ▸ hbz)
                exact hbS hv'S
        have hsub : (Finset.univ.erase z') \ S' ⊆ S.erase u := by
          intro w hw
          obtain ⟨hwz', hwS'⟩ := Finset.mem_sdiff.mp hw
          have hne_z : w ≠ z := hzz'.symm ▸ (Finset.mem_erase.mp hwz').1
          have hne_u : w ≠ u := fun h ↦ hwS' (h ▸ hcut'.1)
          rcases (hcov w).resolve_right hne_z |> Finset.mem_union.mp with hwS | hwS'2
          · exact Finset.mem_erase.mpr ⟨hne_u, hwS⟩
          · exact (hwS' hwS'2).elim
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hcut.1
        omega
      · by_cases hzS' : z ∈ S'
        · -- Subcase 1c: `z' ∉ S ∧ z ≠ z' ∧ z ∈ S'`
          have hcov : ∀ x : V, x ∈ S ∪ S' ∨ x = z' :=
            univ_subset_insert_of_no_exit h2v ⟨u, Finset.mem_union_left _ hcut.1⟩ z'
              (by simp [hz'S, hcut'.2.1]) fun a ha b hab ↦ by
                by_contra hnot
                push Not at hnot
                obtain ⟨hb_not, hbz'⟩ := hnot
                have hbS : b ∉ S := fun h ↦ hb_not (Finset.mem_union_left _ h)
                have hbS' : b ∉ S' := fun h ↦ hb_not (Finset.mem_union_right _ h)
                have hbz : b ≠ z := fun h ↦ hbS' (h ▸ hzS')
                rcases Finset.mem_union.mp ha with haS | haS'
                · obtain ⟨_, rfl⟩ := hcut.2.2.2.2 a haS b hab hbS hbz
                  rcases hv_in with h | h
                  · exact hbS' h
                  · exact hbz' h
                · obtain ⟨_, rfl⟩ := hcut'.2.2.2.2 a haS' b hab hbS' hbz'
                  exact hbS hv'S
          have hsub : (Finset.univ.erase z') \ S' ⊆ S.erase u := by
            intro w hw
            obtain ⟨hwz', hwS'⟩ := Finset.mem_sdiff.mp hw
            have hne_z' : w ≠ z' := (Finset.mem_erase.mp hwz').1
            have hne_u : w ≠ u := fun h ↦ hwS' (h ▸ hcut'.1)
            rcases (hcov w).resolve_right hne_z' |> Finset.mem_union.mp with hwS | hwS'2
            · exact Finset.mem_erase.mpr ⟨hne_u, hwS⟩
            · exact (hwS' hwS'2).elim
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_erase_add_one hcut.1
          omega
        · -- Subcase 1d: `z' ∉ S ∧ z ≠ z' ∧ z ∉ S'` — `S ∩ S'` is a smaller cut for `(u, v)`
          have hcutB : IsCritCut G u v (S ∩ S') v' := by
            refine ⟨Finset.mem_inter.mpr ⟨hcut.1, hcut'.1⟩,
              fun h ↦ hcut'.2.2.1 (Finset.mem_inter.mp h).2,
              fun h ↦ hcut.2.2.1 (Finset.mem_inter.mp h).1, hv'v.symm,
              fun a ha b hab hbB hbv' ↦ ?_⟩
            obtain ⟨haS, haS'⟩ := Finset.mem_inter.mp ha
            by_cases hbS : b ∈ S
            · have hbS' : b ∉ S' := fun h ↦ hbB (Finset.mem_inter.mpr ⟨hbS, h⟩)
              have hbz' : b ≠ z' := fun h ↦ hz'S (h ▸ hbS)
              exact (hbv' (hcut'.2.2.2.2 a haS' b hab hbS' hbz').2).elim
            · have hbz : b ≠ z := by
                intro hbz
                rw [hbz] at hab
                have hzv' := (hcut'.2.2.2.2 a haS' z hab hzS' hzz').2
                exact hcut.2.1 (hzv' ▸ hv'S)
              exact hcut.2.2.2.2 a haS b hab hbS hbz
          have hle := (hminimal (u, v) huvF (S ∩ S') v' hcutB).1
          have hlt : #(S ∩ S') < #S :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_left, fun heq ↦ hcut'.2.2.1
                (Finset.mem_inter.mp (heq ▸ hv'S)).2⟩)
          omega
  · -- Case 2: `v' = z`
    have hcut'z : IsCritCut G u z S' z' := hv'z ▸ hcut'
    by_cases hSS' : S ⊆ S'
    · -- Subcase 2a: `S ⊆ S'` — `u` separates `S.erase u` from `v`
      have hne : (S.erase u).Nonempty := by
        have h1 := Finset.card_erase_add_one hcut.1
        exact Finset.card_pos.mp (by omega)
      have hcov := univ_subset_insert_of_no_exit h2v hne u (Finset.notMem_erase u S)
        fun a ha b hab ↦ by
          by_contra hnot
          push Not at hnot
          obtain ⟨hb_not, hbu⟩ := hnot
          obtain ⟨hau, haS⟩ := Finset.mem_erase.mp ha
          have hbS : b ∉ S := fun h ↦ hb_not (Finset.mem_erase.mpr ⟨hbu, h⟩)
          by_cases hbz : b = z
          · rw [hbz] at hab
            exact hau (hcut'z.2.2.2.2 a (hSS' haS) z hab hcut'z.2.2.1 hcut'z.2.2.2.1).1
          · exact hau (hcut.2.2.2.2 a haS b hab hbS hbz).1
      rcases hcov v with hv1 | hvu
      · exact hcut.2.2.1 (Finset.mem_of_mem_erase hv1)
      · exact hcut.2.2.1 (hvu ▸ hcut.1)
    · by_cases hz'S : z' ∈ S
      · -- Subcase 2b: `¬(S ⊆ S') ∧ z' ∈ S`
        have hcov : ∀ x : V, x ∈ S ∪ S' ∨ x = z :=
          univ_subset_insert_of_no_exit h2v ⟨u, Finset.mem_union_left _ hcut.1⟩ z
            (by simp [hcut.2.1, hcut'z.2.2.1]) fun a ha b hab ↦ by
              by_contra hnot
              push Not at hnot
              obtain ⟨hb_not, hbz⟩ := hnot
              have hbS : b ∉ S := fun h ↦ hb_not (Finset.mem_union_left _ h)
              have hbS' : b ∉ S' := fun h ↦ hb_not (Finset.mem_union_right _ h)
              have hbz' : b ≠ z' := fun h ↦ hbS (h ▸ hz'S)
              rcases Finset.mem_union.mp ha with haS | haS'
              · obtain ⟨_, rfl⟩ := hcut.2.2.2.2 a haS b hab hbS hbz
                rcases hv_in with h | h
                · exact hbS' h
                · exact hbz' h
              · exact hbz (hcut'z.2.2.2.2 a haS' b hab hbS' hbz').2
        have hsub : (Finset.univ.erase z') \ S' ⊆ insert z ((S.erase u).erase z') := by
          intro w hw
          obtain ⟨hwz', hwS'⟩ := Finset.mem_sdiff.mp hw
          have hne_z' : w ≠ z' := (Finset.mem_erase.mp hwz').1
          have hne_u : w ≠ u := fun h ↦ hwS' (h ▸ hcut'z.1)
          rcases hcov w with h | hwz
          · rcases Finset.mem_union.mp h with hwS | hwS'2
            · exact Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hne_z', Finset.mem_erase.mpr ⟨hne_u, hwS⟩⟩)
            · exact (hwS' hwS'2).elim
          · rw [hwz]; exact Finset.mem_insert_self z _
        have huz' : z' ≠ u := fun h ↦ hcut'z.2.1 (h ▸ hcut'z.1)
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_insert_le z ((S.erase u).erase z')
        have h3 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨huz', hz'S⟩)
        have h4 := Finset.card_erase_add_one hcut.1
        omega
      · -- Subcase 2c: `¬(S ⊆ S') ∧ z' ∉ S` — `S ∩ S'` is a smaller cut for `(u, v)`
        have hcutB : IsCritCut G u v (S ∩ S') z := by
          refine ⟨Finset.mem_inter.mpr ⟨hcut.1, hcut'z.1⟩,
            fun h ↦ hcut.2.1 (Finset.mem_inter.mp h).1,
            fun h ↦ hcut.2.2.1 (Finset.mem_inter.mp h).1, hcut.2.2.2.1,
            fun a ha b hab hbB hbz ↦ ?_⟩
          obtain ⟨haS, haS'⟩ := Finset.mem_inter.mp ha
          by_cases hbS : b ∈ S
          · have hbS' : b ∉ S' := fun h ↦ hbB (Finset.mem_inter.mpr ⟨hbS, h⟩)
            have hbz' : b ≠ z' := fun h ↦ hz'S (h ▸ hbS)
            exact (hbz (hcut'z.2.2.2.2 a haS' b hab hbS' hbz').2).elim
          · exact hcut.2.2.2.2 a haS b hab hbS hbz
        have hle := (hminimal (u, v) huvF (S ∩ S') z hcutB).1
        have hlt : #(S ∩ S') < #S :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun heq ↦ hSS' fun x hx ↦
              (Finset.mem_inter.mp (heq ▸ hx)).2⟩)
        omega

private theorem not_exists_two_core_highDeg [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] (hmin : IsMinimalTwoVertexConnected G) {F : Finset (V × V)}
    (hFne : F.Nonempty)
    (hF_adj : ∀ e ∈ F, G.Adj e.1 e.2)
    (hF_out_deg : ∀ e ∈ F, 3 ≤ #{w : V | G.Adj e.1 w})
    (hF_in_deg : ∀ e ∈ F, 3 ≤ #{u : V | G.Adj u e.2})
    (hF_out : ∀ e ∈ F, ∃ v' : V, v' ≠ e.2 ∧ (e.1, v') ∈ F)
    (hF_in : ∀ e ∈ F, ∃ u' : V, u' ≠ e.1 ∧ (u', e.2) ∈ F) :
    False := by
  classical
  let score : (V × V) × Finset V × V → ℕ :=
    fun t ↦ min #t.2.1 #((Finset.univ.erase t.2.2) \ t.2.1)
  let cuts : Finset ((V × V) × Finset V × V) :=
    (F ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t ↦ IsCritCut G t.1.1 t.1.2 t.2.1 t.2.2
  have hcuts_ne : cuts.Nonempty := by
    obtain ⟨e, he⟩ := hFne
    obtain ⟨S, z, hcut⟩ := exists_isCritCut_of_isMinimalTwoVertexConnected hmin (hF_adj e he)
    exact ⟨(e, S, z), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨he, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
       hcut⟩⟩
  obtain ⟨⟨⟨u, v⟩, S, z⟩, ht_mem, ht_min⟩ := Finset.exists_min_image cuts score hcuts_ne
  obtain ⟨hprod, hcut⟩ := Finset.mem_filter.mp ht_mem
  have huvF : (u, v) ∈ F := (Finset.mem_product.mp hprod).1
  have hmin_score : ∀ e' ∈ F, ∀ (S' : Finset V) (z' : V), IsCritCut G e'.1 e'.2 S' z' →
      min #S #((Finset.univ.erase z) \ S) ≤ min #S' #((Finset.univ.erase z') \ S') := by
    intro e' he' S' z' hcut'
    exact ht_min (e', S', z') (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨he', Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
       hcut'⟩)
  by_cases hle : #S ≤ #((Finset.univ.erase z) \ S)
  · exact not_min_critCut_left hmin hF_adj hF_out_deg hF_out huvF hcut fun e' he' S' z' hcut' ↦ by
      have hm := hmin_score e' he' S' z' hcut'
      rw [min_eq_left hle] at hm
      exact le_min_iff.mp hm
  · let F' : Finset (V × V) := F.image Prod.swap
    have hF'_mem : ∀ a b : V, (a, b) ∈ F' ↔ (b, a) ∈ F := by
      intro a b
      simp only [F', Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun ⟨x, y, h, hx, hy⟩ ↦ hx ▸ hy ▸ h, fun h ↦ ⟨b, a, h, rfl, rfl⟩⟩
    have hle' : #((Finset.univ.erase z) \ S) ≤ #S := by omega
    refine not_min_critCut_left (isMinimalTwoVertexConnected_reverse hmin)
      (F := F')
      (fun e he ↦ hF_adj (e.2, e.1) ((hF'_mem e.1 e.2).mp he))
      (fun e he ↦ hF_in_deg (e.2, e.1) ((hF'_mem e.1 e.2).mp he))
      (fun e he ↦ by
        obtain ⟨u', hu', hmem⟩ := hF_in (e.2, e.1) ((hF'_mem e.1 e.2).mp he)
        exact ⟨u', hu', (hF'_mem e.1 u').mpr hmem⟩)
      ((hF'_mem v u).mpr huvF) hcut.reverse fun e' he' S' z' hcut' ↦ ?_
    have hback := hcut'.reverse
    have hrev_G : G.reverse.reverse = G := Digraph.reverse_reverse G
    rw [hrev_G] at hback
    have hS'_eq : (Finset.univ.erase z') \ ((Finset.univ.erase z') \ S') = S' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hxS' : x ∈ S'
      · have hxz' : x ≠ z' := fun h ↦ hcut'.2.1 (h ▸ hxS')
        simp [hxS', hxz']
      · simp [hxS']
    have hm := hmin_score (e'.2, e'.1) ((hF'_mem e'.1 e'.2).mp he')
      ((Finset.univ.erase z') \ S') z' hback
    rw [min_eq_right hle', hS'_eq] at hm
    have := le_min_iff.mp hm
    exact ⟨this.2, this.1⟩

private theorem card_le_add_of_no_two_core {α β : Type*}
    (U : Finset α) (W : Finset β) (S : Finset (α × β))
    (hsub : ∀ e ∈ S, e.1 ∈ U ∧ e.2 ∈ W)
    (hno : ∀ F ⊆ S, F.Nonempty →
      (∃ e ∈ F, ∀ v' : β, (e.1, v') ∈ F → v' = e.2) ∨
      (∃ e ∈ F, ∀ u' : α, (u', e.2) ∈ F → u' = e.1)) :
    #S ≤ #U + #W := by
  classical
  suffices ∀ n : ℕ, ∀ (U : Finset α) (W : Finset β) (S : Finset (α × β)),
      #U + #W = n → (∀ e ∈ S, e.1 ∈ U ∧ e.2 ∈ W) →
      (∀ F ⊆ S, F.Nonempty →
        (∃ e ∈ F, ∀ v' : β, (e.1, v') ∈ F → v' = e.2) ∨
        (∃ e ∈ F, ∀ u' : α, (u', e.2) ∈ F → u' = e.1)) →
      #S ≤ #U + #W by
    exact this (#U + #W) U W S rfl hsub hno
  intro n
  induction n with
  | zero =>
    intro U W S hn hsub _
    have hS0 : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
      have hpos : 0 < #U := Finset.card_pos.mpr ⟨e.1, (hsub e he).1⟩
      omega
    simp [hS0]
  | succ n ih =>
    intro U W S hn hsub hno
    by_cases hSne : S.Nonempty
    · rcases hno S Finset.Subset.rfl hSne with ⟨e, heS, huniq⟩ | ⟨e, heS, huniq⟩
      · have he1 : e.1 ∈ U := (hsub e heS).1
        have hn' : #(U.erase e.1) + #W = n := by
          have := Finset.card_erase_add_one he1
          omega
        have hsub' : ∀ f ∈ S.erase e, f.1 ∈ U.erase e.1 ∧ f.2 ∈ W := by
          intro f hf
          obtain ⟨hfe, hfS⟩ := Finset.mem_erase.mp hf
          refine ⟨Finset.mem_erase.mpr ⟨fun h1 ↦ hfe ?_, (hsub f hfS).1⟩, (hsub f hfS).2⟩
          exact Prod.ext h1 (huniq f.2 (h1 ▸ hfS))
        have hle := ih (U.erase e.1) W (S.erase e) hn' hsub'
          (fun F hF hFne ↦ hno F (hF.trans (Finset.erase_subset e S)) hFne)
        have h1 := Finset.card_erase_add_one heS
        have h2 := Finset.card_erase_add_one he1
        omega
      · have he2 : e.2 ∈ W := (hsub e heS).2
        have hn' : #U + #(W.erase e.2) = n := by
          have := Finset.card_erase_add_one he2
          omega
        have hsub' : ∀ f ∈ S.erase e, f.1 ∈ U ∧ f.2 ∈ W.erase e.2 := by
          intro f hf
          obtain ⟨hfe, hfS⟩ := Finset.mem_erase.mp hf
          refine ⟨(hsub f hfS).1, Finset.mem_erase.mpr ⟨fun h2 ↦ hfe ?_, (hsub f hfS).2⟩⟩
          exact Prod.ext (huniq f.1 (h2 ▸ hfS)) h2
        have hle := ih U (W.erase e.2) (S.erase e) hn' hsub'
          (fun F hF hFne ↦ hno F (hF.trans (Finset.erase_subset e S)) hFne)
        have h1 := Finset.card_erase_add_one heS
        have h2 := Finset.card_erase_add_one he2
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      simp

/-- **Mader (1985) for `k = 2`**: every finite minimal $2$-vertex-connected digraph has at most
`4 * |V|` directed edges. -/
theorem arcCount_le_four_mul_of_isMinimalTwoVertexConnected [Fintype V] {G : Digraph V}
    (hmin : IsMinimalTwoVertexConnected G) :
    arcCount G ≤ 4 * Fintype.card V := by
  classical
  let A : Finset V := Finset.univ.filter fun u : V ↦ #{w : V | G.Adj u w} ≤ 2
  let B : Finset V := Finset.univ.filter fun v : V ↦ #{u : V | G.Adj u v} ≤ 2
  let U : Finset V := Finset.univ \ A
  let W : Finset V := Finset.univ \ B
  let E : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  let E₁ : Finset (V × V) := E.filter fun p ↦ p.1 ∈ A
  let E₂ : Finset (V × V) := E.filter fun p ↦ p.2 ∈ B
  let E₃ : Finset (V × V) := E.filter fun p ↦ p.1 ∈ U ∧ p.2 ∈ W
  have hE_sub : E ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro p hp
    by_cases hpA : p.1 ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hpA⟩))
    · by_cases hpB : p.2 ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hpB⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hp, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpA⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpB⟩⟩)
  have hE₁_le : #E₁ ≤ 2 * #A := by
    have hE₁_eq : E₁ = Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.1 ∈ A := by
      ext p; simp [E₁, E]
    have hsum : #E₁ = ∑ u ∈ A, #{w : V | G.Adj u w} := by
      rw [hE₁_eq, Finset.card_filter, Fintype.sum_prod_type]
      have hite : (∑ u : V, ∑ w : V, if G.Adj u w ∧ u ∈ A then (1 : ℕ) else 0) =
          ∑ u : V, if u ∈ A then #{w : V | G.Adj u w} else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        split_ifs with huA
        · simp only [huA, and_true, Finset.card_filter]
        · simp [huA]
      rw [hite, ← Finset.sum_filter]
      congr 1
      ext u; simp
    rw [hsum]
    calc
      ∑ u ∈ A, #{w : V | G.Adj u w} ≤ ∑ _u ∈ A, 2 :=
        Finset.sum_le_sum fun u hu ↦ (Finset.mem_filter.mp hu).2
      _ = 2 * #A := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hE₂_le : #E₂ ≤ 2 * #B := by
    have hE₂_eq : E₂ = Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2 ∧ p.2 ∈ B := by
      ext p; simp [E₂, E]
    have hsum : #E₂ = ∑ v ∈ B, #{u : V | G.Adj u v} := by
      rw [hE₂_eq, Finset.card_filter, Fintype.sum_prod_type_right]
      have hite : (∑ v : V, ∑ u : V, if G.Adj u v ∧ v ∈ B then (1 : ℕ) else 0) =
          ∑ v : V, if v ∈ B then #{u : V | G.Adj u v} else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs with hvB
        · simp only [hvB, and_true, Finset.card_filter]
        · simp [hvB]
      rw [hite, ← Finset.sum_filter]
      congr 1
      ext v; simp
    rw [hsum]
    calc
      ∑ v ∈ B, #{u : V | G.Adj u v} ≤ ∑ _v ∈ B, 2 :=
        Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 2 * #B := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hE₃_le : #E₃ ≤ #U + #W := by
    refine card_le_add_of_no_two_core U W E₃ (fun e he ↦ (Finset.mem_filter.mp he).2)
      fun F hFE₃ hFne ↦ ?_
    by_contra hnot
    push Not at hnot
    obtain ⟨hno_out, hno_in⟩ := hnot
    refine not_exists_two_core_highDeg hmin hFne
      (fun e he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (hFE₃ he)).1).2)
      (fun e he ↦ ?_) (fun e he ↦ ?_)
      (fun e he ↦ by
        obtain ⟨v', hv'mem, hv'ne⟩ := hno_out e he
        exact ⟨v', hv'ne, hv'mem⟩)
      (fun e he ↦ by
        obtain ⟨u', hu'mem, hu'ne⟩ := hno_in e he
        exact ⟨u', hu'ne, hu'mem⟩)
    · have hnotA : e.1 ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hFE₃ he)).2.1).2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotA
      omega
    · have hnotB : e.2 ∉ B := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hFE₃ he)).2.2).2
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotB
      omega
  have hAU : #A + #U = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    simpa [U, Finset.card_univ, add_comm] using this
  have hBW : #B + #W = Fintype.card V := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    simpa [W, Finset.card_univ, add_comm] using this
  have hA_le : #A ≤ Fintype.card V := Finset.card_le_univ A
  have hB_le : #B ≤ Fintype.card V := Finset.card_le_univ B
  rw [arcCount_eq_card_filter]
  change #E ≤ 4 * Fintype.card V
  have hE_le : #E ≤ #E₁ + #E₂ + #E₃ :=
    (Finset.card_le_card hE_sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

end

end Papers.arxiv_2409_19773
