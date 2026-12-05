module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atílio Gomes Luiz, Francisco Anderson Silva
   Vieira, "Independent [k]-Roman Domination on Graphs", arXiv:2406.11688 (v1),
   https://arxiv.org/abs/2406.11688v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Papers.arxiv_2406_11688.Defs

import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Leaf Normalization and the Orientation-Free Reduction Gadget Graph

Formalization of the leaf-label normalization results (Lemma 3, Proposition 4, and Proposition 5)
and the edge-replacement gadget graph $F = \mathrm{gadgetGraph}(G)$ (Figure 3) from Section 2 of
Atílio G. Luiz and Francisco Anderson Silva Vieira,
*Independent `[k]`-Roman Domination on Graphs* (`arXiv:2406.11688v1`).

For any simple graph `G : SimpleGraph V`, `GadgetVert G` and `gadgetGraph G` construct the
orientation-free subdivision-and-ladder replacement of each undirected edge $e = uv \in E(G)$ by
the `10`-vertex gadget $G_e$ of Figure 3. We establish vertex cardinality
$|V(F)| = |V(G)| + 10 |E(G)|$, exact vertex degrees, maximum degree `3` on `3`-regular graphs,
connectedness preservation, explicit `2`-coloring (`IsBipartite`), graph-isomorphism functoriality,
and equivalence of Wagner planarity (`(gadgetGraph G).IsWagnerPlanar ↔ G.IsWagnerPlanar`).

## Main declarations

- **Leaf normalization**: `bound_activeNeighborFinset_of_adj_eq_succ`,
  `exists_isMinKRomanDomFn_ne_one`, `exists_isMinKRomanDomFn_leaf_ne_succ`,
  `exists_isMinKRomanDomFn_normalized`, `exists_isMinKRomanDomFn_leaf_eq_zero_or_eq`.
- **Orientation-free gadget graph**: `GadgetVert`, `gadgetX1`..`gadgetX10`, `gadgetVertEquiv`,
  `card_gadgetVert`, `gadgetGraph`, `gadgetGraphIso`.
- **Degrees, connectedness, and bipartiteness**: `degree_gadgetGraph_orig`,
  `degree_gadgetGraph_side_zero`, `degree_gadgetGraph_side_one`, `degree_gadgetGraph_side_two`,
  `degree_gadgetGraph_side_three`, `degree_gadgetGraph_mid`, `maxDegree_gadgetGraph_le_three`,
  `maxDegree_gadgetGraph`, `connected_gadgetGraph`, `gadgetColor`, `gadgetColoring`,
  `isBipartite_gadgetGraph`.
- **Minors and Wagner planarity**: `isMinor_gadgetGraph`, `isWagnerPlanar_gadgetGraph_iff`.

## Source correspondence

- `main.tex`, Section 2:
  - Figure 3 (`\label{fig:gagdet}`, lines 225–248): `GadgetVert`, `gadgetGraph`, `card_gadgetVert`,
    `maxDegree_gadgetGraph`, `isBipartite_gadgetGraph`, `isWagnerPlanar_gadgetGraph_iff`.
  - Lemma 3 (`\label{lemma:label1}`, line 252): `exists_isMinKRomanDomFn_ne_one`.
  - Proposition 4 (`\label{prop:prohibitedLabel1}`, line 257):
    `exists_isMinKRomanDomFn_leaf_ne_succ`.
  - Proposition 5 (`\label{prop:aux6543}`, line 268): `exists_isMinKRomanDomFn_leaf_eq_zero_or_eq`,
    `exists_isMinKRomanDomFn_normalized`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11688

open SimpleGraph

/-! ### 1. Leaf Normalization Lemmas -/

section LeafNormalization

variable {V : Type*}

/-- Any vertex `u` adjacent to a neighbor `w` assigned label `k + 1` satisfies the `[k]`-Roman
neighborhood domination bound. -/
theorem bound_activeNeighborFinset_of_adj_eq_succ [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f : V → ℕ} {u w : V} (hadj : G.Adj u w) (hfw : f w = k + 1) :
    k + (G.activeNeighborFinset f u).card ≤
      f u + ∑ x ∈ G.activeNeighborFinset f u, f x := by
  classical
  have hw_mem : w ∈ G.activeNeighborFinset f u :=
    mem_activeNeighborFinset.mpr ⟨hadj, by omega⟩
  have hcard := Finset.card_erase_add_one hw_mem
  have hsum := (Finset.add_sum_erase (G.activeNeighborFinset f u) f hw_mem).symm
  have herase : ((G.activeNeighborFinset f u).erase w).card ≤
      ∑ x ∈ (G.activeNeighborFinset f u).erase w, f x := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun x hx ↦
      (mem_activeNeighborFinset.mp (Finset.mem_of_mem_erase hx)).2
  omega

/-- Every finite simple graph `G` admits a minimum `[k]`-Roman dominating function avoiding label
`1` whenever `2 ≤ k`. -/
theorem exists_isMinKRomanDomFn_ne_one [Fintype V] (G : SimpleGraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : V → ℕ, G.IsMinKRomanDomFn k f ∧ ∀ v : V, f v ≠ 1 :=
  G.exists_isMinKRomanDomFn_forall_ne_one hk

private lemma kRomanWeight_update_local [Fintype V] [DecidableEq V] (f : V → ℕ) (v : V) (a : ℕ) :
    f v + kRomanWeight (Function.update f v a) = a + kRomanWeight f := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ v)).symm
  have h2 := (Finset.add_sum_erase Finset.univ (Function.update f v a) (Finset.mem_univ v)).symm
  have hsum : ∑ x ∈ Finset.univ.erase v, Function.update f v a x =
      ∑ x ∈ Finset.univ.erase v, f x :=
    Finset.sum_congr rfl fun x hx ↦ Function.update_of_ne (Finset.ne_of_mem_erase hx) a f
  simp only [kRomanWeight_def, Function.update_self] at *; omega

private lemma degree_ne_one_of_adj_leaf [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {v w : V}
    (hv : G.degree v = 1) (hadj : G.Adj v w) : G.degree w ≠ 1 := by
  classical
  intro hw
  have hsub : ({v, w} : Finset V).card < (Finset.univ : Finset V).card := by
    have hle : ({v, w} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ]; omega
  obtain ⟨z, _, hzv⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzv
  obtain ⟨hzw_v, hzw_w⟩ := hzv
  obtain ⟨_, _, hv_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv
  obtain ⟨_, _, hw_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hw
  obtain ⟨p⟩ := hconn v z
  let q := p.toPath
  have hnodup := q.2.support_nodup
  rcases hq : q.1 with _ | ⟨h₁, q₁⟩
  · exact hzw_v rfl
  · have hu₁ : _ = w := hv_uniq _ h₁ ▸ (hv_uniq w hadj).symm
    subst hu₁
    rcases hq₁ : q₁ with _ | ⟨h₂, q₂⟩
    · exact hzw_w rfl
    · have hu₂ : _ = v := hw_uniq _ h₂ ▸ (hw_uniq v hadj.symm).symm
      subst hu₂
      rw [hq, hq₁] at hnodup
      simp [Walk.support_cons] at hnodup

private lemma isKRomanDomFn_of_leaf_relabel [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {f f' : V → ℕ} (hf : G.IsKRomanDomFn k f) {v w : V} (hadj_vw : G.Adj v w)
    (hw_uniq : ∀ u : V, G.Adj v u → u = w)
    (hle : ∀ u : V, f' u ≤ k + 1) (hf'w : f' w = k + 1)
    (heq : ∀ u : V, u ≠ v → u ≠ w → f' u = f u) :
    G.IsKRomanDomFn k f' := by
  rw [isKRomanDomFn_iff_activeNeighborFinset]
  refine ⟨hle, fun u hu_lt ↦ ?_⟩
  by_cases huw : u = w
  · subst huw; omega
  · by_cases huv : u = v
    · subst huv; exact bound_activeNeighborFinset_of_adj_eq_succ hadj_vw hf'w
    · have hnadj_uv : ¬ G.Adj u v := fun h ↦ huw (hw_uniq u h.symm)
      by_cases hadj_uw : G.Adj u w
      · exact bound_activeNeighborFinset_of_adj_eq_succ hadj_uw hf'w
      · have hfu : f' u = f u := heq u huv huw
        have han : G.activeNeighborFinset f' u = G.activeNeighborFinset f u := by
          ext x; simp only [mem_activeNeighborFinset]; refine and_congr_right fun hux ↦ ?_
          rw [heq x (fun h ↦ hnadj_uv (h ▸ hux)) (fun h ↦ hadj_uw (h ▸ hux))]
        have hsum : ∑ x ∈ G.activeNeighborFinset f u, f' x =
            ∑ x ∈ G.activeNeighborFinset f u, f x :=
          Finset.sum_congr rfl fun x hx ↦ by
            have hux := (mem_activeNeighborFinset.mp hx).1
            exact heq x (fun h ↦ hnadj_uv (h ▸ hux)) (fun h ↦ hadj_uw (h ▸ hux))
        rw [han, hsum, hfu]
        exact hf.bound_activeNeighborFinset_of_lt (hfu ▸ hu_lt)

private lemma leaf_ne_succ_aux [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) (P : ℕ → Prop) :
    ∀ c : ℕ, ∀ f : V → ℕ, G.IsMinKRomanDomFn k f → (∀ u : V, P (f u)) →
      (Finset.univ.filter fun v ↦ G.degree v = 1 ∧ f v = k + 1).card = c →
      ∃ g : V → ℕ, G.IsMinKRomanDomFn k g ∧ (∀ u : V, P (g u)) ∧
        ∀ v : V, G.degree v = 1 → g v ≠ k + 1
  | 0, f, hf, hP, hc =>
    ⟨f, hf, hP, fun v hv hfv ↦ by
      have hmem : v ∈ Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f x = k + 1 := by simp [hv, hfv]
      have := Finset.card_pos.mpr ⟨v, hmem⟩; omega⟩
  | c + 1, f, hf, hP, hc => by
    classical
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f x = k + 1).card)
    obtain ⟨hv_deg, hfv⟩ := (Finset.mem_filter.mp hv_mem).2
    obtain ⟨w, hadj_vw, hw_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have hw_deg : G.degree w ≠ 1 := degree_ne_one_of_adj_leaf hconn hcard hv_deg hadj_vw
    have hvw : v ≠ w := hadj_vw.ne
    have hfw_le_k : f w ≤ k := by
      by_contra! hfw_gt
      have hfw : f w = k + 1 := by have := hf.1.le_add_one w; omega
      let f₀ : V → ℕ := Function.update f v 0
      have hf₀_rdf : G.IsKRomanDomFn k f₀ :=
        isKRomanDomFn_of_leaf_relabel hf.1 hadj_vw hw_uniq
          (fun u ↦ by by_cases huv : u = v <;> simp [f₀, huv, hf.1.le_add_one u])
          (by simp [f₀, hvw.symm, hfw])
          (fun u huv _ ↦ Function.update_of_ne huv 0 f)
      have hwf₀ := kRomanWeight_update_local f v 0
      have hle := hf.le_kRomanWeight hf₀_rdf
      dsimp only [f₀] at hle; omega
    let f' : V → ℕ := f ∘ Equiv.swap v w
    have hf'v : f' v = f w := by simp [f']
    have hf'w : f' w = k + 1 := by simp [f', hfv]
    have hf'_rdf : G.IsKRomanDomFn k f' :=
      isKRomanDomFn_of_leaf_relabel hf.1 hadj_vw hw_uniq (fun _ ↦ hf.1.le_add_one _) hf'w
        (fun u huv huw ↦ by simp [f', Equiv.swap_apply_of_ne_of_ne huv huw])
    have hwf' : kRomanWeight f' = G.kRomanDomNum k :=
      (kRomanWeight_comp_equiv (Equiv.swap v w) f).trans hf.2
    have hflt : (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f' x = k + 1) =
        (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f x = k + 1).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hf'v]; omega
      · by_cases hxw : x = w
        · subst hxw; simp [hw_deg, hvw.symm]
        · simp [hxv, f', Equiv.swap_apply_of_ne_of_ne hxv hxw]
    have hcard' : (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f' x = k + 1).card = c := by
      have := Finset.card_erase_add_one hv_mem; rw [hflt]; omega
    exact leaf_ne_succ_aux G hconn hcard hk P c f' ⟨hf'_rdf, hwf'⟩ (fun _ ↦ hP _) hcard'

/-- On any connected finite graph `G` with `3 ≤ Fintype.card V` and `1 ≤ k`, there exists a
minimum `[k]`-Roman dominating function assigning `k + 1` to no leaf vertex. -/
theorem exists_isMinKRomanDomFn_leaf_ne_succ [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ f : V → ℕ, G.IsMinKRomanDomFn k f ∧ ∀ v : V, G.degree v = 1 → f v ≠ k + 1 := by
  obtain ⟨f, hf⟩ := G.exists_isMinKRomanDomFn k
  obtain ⟨g, hg, -, hleaf⟩ := leaf_ne_succ_aux G hconn hcard hk (fun _ ↦ True) _ f hf
    (fun _ ↦ trivial) rfl
  exact ⟨g, hg, hleaf⟩

private lemma leaf_normalized_aux [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    ∀ c : ℕ, ∀ f : V → ℕ, G.IsMinKRomanDomFn k f → (∀ u : V, f u ≠ 1) →
      (∀ v : V, G.degree v = 1 → f v ≠ k + 1) →
      (Finset.univ.filter fun v ↦ G.degree v = 1 ∧ f v ≠ 0 ∧ f v ≠ k).card = c →
      ∃ g : V → ℕ, G.IsMinKRomanDomFn k g ∧ (∀ u : V, g u ≠ 1) ∧
        ∀ v : V, G.degree v = 1 → g v = 0 ∨ g v = k
  | 0, f, hf, hne1, _, hc =>
    ⟨f, hf, hne1, fun v hv ↦ by
      by_contra! hbad
      have hmem : v ∈ Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f x ≠ 0 ∧ f x ≠ k := by
        simp [hv, hbad.1, hbad.2]
      have := Finset.card_pos.mpr ⟨v, hmem⟩; omega⟩
  | c + 1, f, hf, hne1, hnek1, hc => by
    classical
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp
      (by omega : 0 < (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f x ≠ 0 ∧ f x ≠ k).card)
    obtain ⟨hv_deg, hfv0, hfvk⟩ := (Finset.mem_filter.mp hv_mem).2
    have hfv_lt_k : f v < k := by
      have := hf.1.le_add_one v; have := hnek1 v hv_deg; omega
    obtain ⟨w, hadj_vw, hw_uniq⟩ := G.degree_eq_one_iff_existsUnique_adj.mp hv_deg
    have hw_deg : G.degree w ≠ 1 := degree_ne_one_of_adj_leaf hconn hcard hv_deg hadj_vw
    have hvw : v ≠ w := hadj_vw.ne
    have hsum_vw : k + 1 ≤ f v + f w := by
      have hb := hf.1.bound_activeNeighborFinset_of_lt hfv_lt_k
      by_cases hfw0 : f w = 0
      · have hemp : G.activeNeighborFinset f v = ∅ := by
          ext x; simp only [mem_activeNeighborFinset, Finset.notMem_empty, iff_false, not_and]
          intro hvx; rw [hw_uniq x hvx]; omega
        rw [hemp] at hb; simp at hb; omega
      · have han : G.activeNeighborFinset f v = {w} := by
          ext x; simp only [mem_activeNeighborFinset, Finset.mem_singleton]
          exact ⟨fun ⟨hvx, _⟩ ↦ hw_uniq x hvx, fun hEq ↦ hEq ▸ ⟨hadj_vw, by omega⟩⟩
        rw [han] at hb; simpa using hb
    let f₁ : V → ℕ := Function.update f v 0
    let f' : V → ℕ := Function.update f₁ w (k + 1)
    have hf'w : f' w = k + 1 := Function.update_self w (k + 1) f₁
    have hf'v : f' v = 0 := by simp [f', hvw, f₁]
    have hf'_rdf : G.IsKRomanDomFn k f' :=
      isKRomanDomFn_of_leaf_relabel hf.1 hadj_vw hw_uniq
        (fun u ↦ by
          by_cases huw : u = w
          · subst huw; simp [f']
          · by_cases huv : u = v
            · subst huv; simp [f', huw, f₁]
            · simp [f', huw, f₁, huv, hf.1.le_add_one u])
        hf'w (fun u huv huw ↦ by simp [f', huw, f₁, huv])
    have hwf' : kRomanWeight f' = G.kRomanDomNum k := by
      have hup1 := kRomanWeight_update_local f v 0
      have hup2 := kRomanWeight_update_local f₁ w (k + 1)
      have hf₁w : f₁ w = f w := Function.update_of_ne hvw.symm 0 f
      rw [hf₁w] at hup2
      have hle := hf.le_kRomanWeight hf'_rdf
      have hwf_eq := hf.2
      dsimp only [f₁, f'] at hup1 hup2 hle ⊢
      omega
    have hne1' : ∀ u : V, f' u ≠ 1 := fun u ↦ by
      by_cases huw : u = w
      · subst huw; omega
      · by_cases huv : u = v
        · subst huv; omega
        · simpa [f', huw, f₁, huv] using hne1 u
    have hnek1' : ∀ u : V, G.degree u = 1 → f' u ≠ k + 1 := fun u hu_deg ↦ by
      by_cases huw : u = w
      · exact (hw_deg (huw ▸ hu_deg)).elim
      · by_cases huv : u = v
        · subst huv; omega
        · simpa [f', huw, f₁, huv] using hnek1 u hu_deg
    have hflt : (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f' x ≠ 0 ∧ f' x ≠ k) =
        (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f x ≠ 0 ∧ f x ≠ k).erase v := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hf'v]
      · by_cases hxw : x = w
        · subst hxw; simp [hw_deg, hvw.symm]
        · simp [hxv, f', hxw, f₁]
    have hcard' : (Finset.univ.filter fun x ↦ G.degree x = 1 ∧ f' x ≠ 0 ∧ f' x ≠ k).card = c := by
      have := Finset.card_erase_add_one hv_mem; rw [hflt]; omega
    exact leaf_normalized_aux G hconn hcard hk c f' ⟨hf'_rdf, hwf'⟩ hne1' hnek1' hcard'

/-- Joint normalization for `2 ≤ k` on a connected finite graph with `3 ≤ Fintype.card V`: there
exists a minimum `[k]`-Roman dominating function avoiding label `1` everywhere and assigning every
leaf vertex label `0` or `k`. -/
theorem exists_isMinKRomanDomFn_normalized [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : V → ℕ, G.IsMinKRomanDomFn k f ∧ (∀ u : V, f u ≠ 1) ∧
      ∀ v : V, G.degree v = 1 → f v = 0 ∨ f v = k := by
  obtain ⟨f₀, hf₀, hne1₀⟩ := G.exists_isMinKRomanDomFn_forall_ne_one hk
  obtain ⟨f₁, hf₁, hne1₁, hnek1₁⟩ :=
    leaf_ne_succ_aux G hconn hcard (by omega) (· ≠ 1) _ f₀ hf₀ hne1₀ rfl
  exact leaf_normalized_aux G hconn hcard hk _ f₁ hf₁ hne1₁ hnek1₁ rfl

/-- On any connected finite graph `G` with `3 ≤ Fintype.card V` and `1 ≤ k`, there exists a
minimum `[k]`-Roman dominating function assigning every leaf vertex label `0` or `k`. -/
theorem exists_isMinKRomanDomFn_leaf_eq_zero_or_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ f : V → ℕ, G.IsMinKRomanDomFn k f ∧ ∀ v : V, G.degree v = 1 → f v = 0 ∨ f v = k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨f, hf, hleaf⟩ := exists_isMinKRomanDomFn_leaf_ne_succ G hconn hcard le_rfl
    exact ⟨f, hf, fun v hv ↦ by have := hf.1.le_add_one v; have := hleaf v hv; omega⟩
  · obtain ⟨f, hf, -, hleaf⟩ := exists_isMinKRomanDomFn_normalized G hconn hcard hk2
    exact ⟨f, hf, hleaf⟩

end LeafNormalization

/-! ### 2. Orientation-Free Canonical Gadget Graph -/

section GadgetGraph

variable {V W : Type*}

/-- Vertex type of the edge-replacement gadget graph $F = \mathrm{gadgetGraph}(G)$:
- `orig v`: an original vertex $v \in V(G)$,
- `side d i`: one of the four half-gadget vertices (`0 ↦ x₁`, `1 ↦ x₂`, `2 ↦ x₇`, `3 ↦ x₆`)
  associated with an oriented dart `d : G.Dart`,
- `mid e b`: one of the two central bridge vertices (`false ↦ x₃`, `true ↦ x₈`) associated with an
  undirected edge `e : G.edgeSet`. -/
inductive GadgetVert (G : SimpleGraph V) : Type _
  | orig (v : V)
  | side (d : G.Dart) (i : Fin 4)
  | mid (e : G.edgeSet) (b : Bool)

/-- Gadget vertex $x_1^d$ adjacent to `orig d.fst` and `gadgetX2 d`. -/
abbrev gadgetX1 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d 0
/-- Gadget vertex $x_2^d$ adjacent to `gadgetX1 d`, `gadgetX3 d`, and `gadgetX7 d`. -/
abbrev gadgetX2 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d 1
/-- Central bottom gadget vertex $x_3^d$ shared by `d` and `d.symm`. -/
abbrev gadgetX3 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .mid ⟨d.edge, d.edge_mem⟩ false
/-- Gadget vertex $x_4^d = x_2^{d^{\mathrm{symm}}}$. -/
abbrev gadgetX4 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d.symm 1
/-- Gadget vertex $x_5^d = x_1^{d^{\mathrm{symm}}}$ adjacent to `orig d.snd`. -/
abbrev gadgetX5 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d.symm 0
/-- Leaf gadget vertex $x_6^d$ adjacent only to `gadgetX7 d`. -/
abbrev gadgetX6 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d 3
/-- Upper degree-`3` gadget vertex $x_7^d$ adjacent to `gadgetX2 d`, `gadgetX6 d`, `gadgetX8 d`. -/
abbrev gadgetX7 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d 2
/-- Central top gadget vertex $x_8^d$ shared by `d` and `d.symm`. -/
abbrev gadgetX8 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .mid ⟨d.edge, d.edge_mem⟩ true
/-- Upper degree-`3` gadget vertex $x_9^d = x_7^{d^{\mathrm{symm}}}$. -/
abbrev gadgetX9 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d.symm 2
/-- Leaf gadget vertex $x_{10}^d = x_6^{d^{\mathrm{symm}}}$ adjacent only to `gadgetX9 d`. -/
abbrev gadgetX10 {G : SimpleGraph V} (d : G.Dart) : GadgetVert G := .side d.symm 3

/-- Canonical equivalence between `GadgetVert G` and `V ⊕ (G.Dart × Fin 4) ⊕ (G.edgeSet × Bool)`. -/
def gadgetVertEquiv (G : SimpleGraph V) :
    GadgetVert G ≃ V ⊕ (G.Dart × Fin 4) ⊕ (G.edgeSet × Bool) where
  toFun
    | .orig v => .inl v
    | .side d i => .inr (.inl (d, i))
    | .mid e b => .inr (.inr (e, b))
  invFun
    | .inl v => .orig v
    | .inr (.inl (d, i)) => .side d i
    | .inr (.inr (e, b)) => .mid e b
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with v | ⟨d, i⟩ | ⟨e, b⟩ <;> rfl

/-- Decidable equality on `GadgetVert G` inherited from `V`. -/
instance instDecidableEqGadgetVert [DecidableEq V] (G : SimpleGraph V) :
    DecidableEq (GadgetVert G) :=
  (gadgetVertEquiv G).decidableEq

/-- Finite vertex enumeration for `GadgetVert G` on a finite decidable graph `G`. -/
instance instFintypeGadgetVert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (GadgetVert G) :=
  Fintype.ofEquiv _ (gadgetVertEquiv G).symm

/-- Exact vertex count $|V(\mathrm{gadgetGraph}(G))| = |V(G)| + 10 |E(G)|$. -/
theorem card_gadgetVert [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (GadgetVert G) = Fintype.card V + 10 * G.edgeFinset.card := by
  rw [Fintype.card_congr (gadgetVertEquiv G), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    G.dart_card_eq_twice_card_edges, ← G.edgeFinset_card]
  omega

/-- The orientation-free edge-replacement **gadget graph** $F = \mathrm{gadgetGraph}(G)$ obtained
by replacing every edge $e \in E(G)$ with its `10`-vertex subdivision-and-ladder gadget. -/
def gadgetGraph (G : SimpleGraph V) : SimpleGraph (GadgetVert G) where
  Adj
    | .orig u, .side d i => d.fst = u ∧ i = 0
    | .side d i, .orig u => d.fst = u ∧ i = 0
    | .side d₁ i, .side d₂ j => d₁ = d₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    | .side d i, .mid e b => e.1 = d.edge ∧ ((i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true))
    | .mid e b, .side d i => e.1 = d.edge ∧ ((i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true))
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> try exact h
    exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> try exact h
    rcases h with ⟨_, hstep⟩; omega⟩

/-- Decidable adjacency relation on `gadgetGraph G`. -/
instance instDecidableAdjGadgetGraph [DecidableEq V] (G : SimpleGraph V) :
    DecidableRel (gadgetGraph G).Adj
  | .orig u, .side d i => by change Decidable (d.fst = u ∧ i = 0); infer_instance
  | .side d i, .orig u => by change Decidable (d.fst = u ∧ i = 0); infer_instance
  | .side d₁ i, .side d₂ j => by
      change Decidable (d₁ = d₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)); infer_instance
  | .side d i, .mid e b => by
      change Decidable (e.1 = d.edge ∧ ((i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true))); infer_instance
  | .mid e b, .side d i => by
      change Decidable (e.1 = d.edge ∧ ((i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true))); infer_instance
  | .orig _, .orig _ => isFalse id
  | .orig _, .mid _ _ => isFalse id
  | .mid _ _, .orig _ => isFalse id
  | .mid _ _, .mid _ _ => isFalse id

@[simp] lemma not_gadgetGraph_adj_orig_orig {G : SimpleGraph V} (u v : V) :
    ¬ (gadgetGraph G).Adj (.orig u) (.orig v) := id
@[simp] lemma not_gadgetGraph_adj_orig_mid {G : SimpleGraph V} (u : V) (e : G.edgeSet) (b : Bool) :
    ¬ (gadgetGraph G).Adj (.orig u) (.mid e b) := id
@[simp] lemma not_gadgetGraph_adj_mid_orig {G : SimpleGraph V} (e : G.edgeSet) (b : Bool) (u : V) :
    ¬ (gadgetGraph G).Adj (.mid e b) (.orig u) := id
@[simp] lemma not_gadgetGraph_adj_mid_mid {G : SimpleGraph V} (e₁ e₂ : G.edgeSet) (b₁ b₂ : Bool) :
    ¬ (gadgetGraph G).Adj (.mid e₁ b₁) (.mid e₂ b₂) := id
@[simp] lemma gadgetGraph_adj_orig_side {G : SimpleGraph V} {u : V} {d : G.Dart} {i : Fin 4} :
    (gadgetGraph G).Adj (.orig u) (.side d i) ↔ d.fst = u ∧ i = 0 := Iff.rfl
@[simp] lemma gadgetGraph_adj_side_orig {G : SimpleGraph V} {d : G.Dart} {i : Fin 4} {u : V} :
    (gadgetGraph G).Adj (.side d i) (.orig u) ↔ d.fst = u ∧ i = 0 := Iff.rfl
@[simp] lemma gadgetGraph_adj_side_side {G : SimpleGraph V} {d₁ d₂ : G.Dart} {i j : Fin 4} :
    (gadgetGraph G).Adj (.side d₁ i) (.side d₂ j) ↔
      d₁ = d₂ ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := Iff.rfl
@[simp] lemma gadgetGraph_adj_side_mid {G : SimpleGraph V} {d : G.Dart} {i : Fin 4}
    {e : G.edgeSet} {b : Bool} :
    (gadgetGraph G).Adj (.side d i) (.mid e b) ↔
      e.1 = d.edge ∧ ((i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true)) := Iff.rfl
@[simp] lemma gadgetGraph_adj_mid_side {G : SimpleGraph V} {e : G.edgeSet} {b : Bool}
    {d : G.Dart} {i : Fin 4} :
    (gadgetGraph G).Adj (.mid e b) (.side d i) ↔
      e.1 = d.edge ∧ ((i = 1 ∧ b = false) ∨ (i = 2 ∧ b = true)) := Iff.rfl

/-- Graph isomorphisms `φ : G ≃g H` lift canonically to `gadgetGraph G ≃g gadgetGraph H`. -/
def gadgetGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    gadgetGraph G ≃g gadgetGraph H where
  toFun
    | .orig v => .orig (φ v)
    | .side d i => .side (φ.toHom.mapDart d) i
    | .mid e b => .mid ⟨e.1.map φ, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v => exact φ.map_rel_iff.mpr hs⟩ b
  invFun
    | .orig w => .orig (φ.symm w)
    | .side d i => .side (φ.symm.toHom.mapDart d) i
    | .mid e b => .mid ⟨e.1.map φ.symm, by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.ind with | _ u v => exact φ.symm.map_rel_iff.mpr hs⟩ b
  left_inv x := by
    rcases x with v | ⟨⟨⟨u, v⟩, h⟩, i⟩ | ⟨⟨s, hs⟩, b⟩
    · simp
    · dsimp only; congr 1; ext <;> simp [Hom.mapDart]
    · dsimp only; congr 1; apply Subtype.ext; simp [Sym2.map_map]
  right_inv y := by
    rcases y with w | ⟨⟨⟨u, v⟩, h⟩, i⟩ | ⟨⟨s, hs⟩, b⟩
    · simp
    · dsimp only; congr 1; ext <;> simp [Hom.mapDart]
    · dsimp only; congr 1; apply Subtype.ext; simp [Sym2.map_map]
  map_rel_iff' := by
    intro x y
    rcases x with u | ⟨d₁, i⟩ | ⟨e₁, b₁⟩ <;> rcases y with v | ⟨d₂, j⟩ | ⟨e₂, b₂⟩ <;>
      simp only [Equiv.coe_fn_mk, not_gadgetGraph_adj_orig_orig, not_gadgetGraph_adj_orig_mid,
        not_gadgetGraph_adj_mid_orig, not_gadgetGraph_adj_mid_mid, gadgetGraph_adj_orig_side,
        gadgetGraph_adj_side_orig, gadgetGraph_adj_side_side, gadgetGraph_adj_side_mid,
        gadgetGraph_adj_mid_side, Hom.mapDart, iff_self]
    · exact and_congr_left' φ.injective.eq_iff
    · exact and_congr_left' φ.injective.eq_iff
    · refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      ext
      · exact φ.injective (congrArg (·.fst) h)
      · exact φ.injective (congrArg (·.snd) h)
    · refine and_congr_left' ?_
      change Sym2.map φ e₂.1 = Sym2.map φ d₁.edge ↔ e₂.1 = d₁.edge
      exact (Sym2.map.injective φ.injective).eq_iff
    · refine and_congr_left' ?_
      change Sym2.map φ e₁.1 = Sym2.map φ d₂.edge ↔ e₁.1 = d₂.edge
      exact (Sym2.map.injective φ.injective).eq_iff

end GadgetGraph

/-! ### 3. Neighborhoods, Exact Degrees, Connectedness, and Bipartiteness -/

section Structure

variable {V : Type*}

/-- Neighbor finset of `GadgetVert.orig u` in `gadgetGraph G`. -/
theorem neighborFinset_gadgetGraph_orig [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (gadgetGraph G).neighborFinset (.orig u) =
      (Finset.univ.filter fun d : G.Dart ↦ d.fst = u).map
        ⟨fun d ↦ .side d 0, fun _ _ h ↦ by injection h⟩ := by
  ext x
  rcases x with v | ⟨d, i⟩ | ⟨e, b⟩
  · simp [mem_neighborFinset]
  · simp only [mem_neighborFinset, gadgetGraph_adj_orig_side, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨d, h₁, congrArg (GadgetVert.side d) h₂.symm⟩,
      fun ⟨d', hd', hEq⟩ ↦ by injection hEq with h₁ h₂; exact ⟨h₁ ▸ hd', h₂.symm⟩⟩
  · simp [mem_neighborFinset]

/-- Neighbor finset of `GadgetVert.side d 0` ($x_1^d$ / $x_5^{d^{\mathrm{symm}}}$). -/
theorem neighborFinset_gadgetGraph_side_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).neighborFinset (.side d 0) = {.orig d.fst, .side d 1} := by
  ext x
  rcases x with v | ⟨d', i⟩ | ⟨e, b⟩
  · simp [mem_neighborFinset, eq_comm]
  · simp only [Fin.isValue, mem_neighborFinset, gadgetGraph_adj_side_side, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, zero_add, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff, one_ne_zero, and_false,
      or_false, Finset.mem_insert, reduceCtorEq, Finset.mem_singleton, GadgetVert.side.injEq,
      false_or]
    exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, Fin.ext h.symm⟩, fun ⟨h₁, h₂⟩ ↦ by subst h₁ h₂; exact ⟨rfl, rfl⟩⟩
  · simp [mem_neighborFinset]

/-- Neighbor finset of `GadgetVert.side d 1` ($x_2^d$ / $x_4^{d^{\mathrm{symm}}}$). -/
theorem neighborFinset_gadgetGraph_side_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).neighborFinset (.side d 1) =
      {.side d 0, .side d 2, .mid ⟨d.edge, d.edge_mem⟩ false} := by
  ext x
  rcases x with v | ⟨d', i⟩ | ⟨e, b⟩
  · simp [mem_neighborFinset]
  · simp only [Fin.isValue, mem_neighborFinset, gadgetGraph_adj_side_side, Finset.mem_insert,
      Finset.mem_singleton, GadgetVert.side.injEq, reduceCtorEq, or_false]
    refine ⟨fun ⟨rfl, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · fin_cases i <;> simp_all
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp only [Fin.isValue, mem_neighborFinset, gadgetGraph_adj_side_mid, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, GadgetVert.mid.injEq, false_or]
    cases b <;> simp [Subtype.ext_iff]

/-- Neighbor finset of `GadgetVert.side d 2` ($x_7^d$ / $x_9^{d^{\mathrm{symm}}}$). -/
theorem neighborFinset_gadgetGraph_side_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).neighborFinset (.side d 2) =
      {.side d 1, .side d 3, .mid ⟨d.edge, d.edge_mem⟩ true} := by
  ext x
  rcases x with v | ⟨d', i⟩ | ⟨e, b⟩
  · simp [mem_neighborFinset]
  · simp only [Fin.isValue, mem_neighborFinset, gadgetGraph_adj_side_side, Finset.mem_insert,
      Finset.mem_singleton, GadgetVert.side.injEq, reduceCtorEq, or_false]
    refine ⟨fun ⟨rfl, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · fin_cases i <;> simp_all
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp only [Fin.isValue, mem_neighborFinset, gadgetGraph_adj_side_mid, Finset.mem_insert,
      Finset.mem_singleton, reduceCtorEq, GadgetVert.mid.injEq, false_or]
    cases b <;> simp [Subtype.ext_iff]

/-- Neighbor finset of `GadgetVert.side d 3` ($x_6^d$ / $x_{10}^{d^{\mathrm{symm}}}$). -/
theorem neighborFinset_gadgetGraph_side_three [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).neighborFinset (.side d 3) = {.side d 2} := by
  ext x
  rcases x with v | ⟨d', i⟩ | ⟨e, b⟩
  · simp [mem_neighborFinset]
  · simp only [Fin.isValue, mem_neighborFinset, gadgetGraph_adj_side_side, Finset.mem_singleton,
      GadgetVert.side.injEq]
    refine ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    · fin_cases i <;> simp_all
    · subst h₁ h₂; exact ⟨rfl, Or.inr rfl⟩
  · simp [mem_neighborFinset]

/-- Neighbor finset of `GadgetVert.mid` along a dart `d` representing `e`. -/
theorem neighborFinset_gadgetGraph_mid_of_dart [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) (b : Bool) :
    (gadgetGraph G).neighborFinset (.mid ⟨d.edge, d.edge_mem⟩ b) =
      {.side d (if b then 2 else 1), .side d.symm (if b then 2 else 1)} := by
  ext x
  rcases x with v | ⟨d', i⟩ | ⟨e', b'⟩
  · simp [mem_neighborFinset]
  · simp only [mem_neighborFinset, gadgetGraph_adj_mid_side, Finset.mem_insert,
      Finset.mem_singleton, GadgetVert.side.injEq]
    rw [eq_comm, dart_edge_eq_iff]
    cases b <;> simp <;> tauto
  · simp [mem_neighborFinset]

/-- Original vertices keep their `G`-degree inside `gadgetGraph G`. -/
@[simp] theorem degree_gadgetGraph_orig [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (gadgetGraph G).degree (.orig u) = G.degree u := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_gadgetGraph_orig, Finset.card_map,
    G.dart_fst_fiber_card_eq_degree]

/-- Every `side d 0` ($x_1^d$ / $x_5^d$) has degree `2` in `gadgetGraph G`. -/
@[simp] theorem degree_gadgetGraph_side_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).degree (.side d 0) = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_gadgetGraph_side_zero,
    Finset.card_pair (by simp)]

/-- Every `side d 1` ($x_2^d$ / $x_4^d$) has degree `3` in `gadgetGraph G`. -/
@[simp] theorem degree_gadgetGraph_side_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).degree (.side d 1) = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_gadgetGraph_side_one,
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Every `side d 2` ($x_7^d$ / $x_9^d$) has degree `3` in `gadgetGraph G`. -/
@[simp] theorem degree_gadgetGraph_side_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).degree (.side d 2) = 3 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_gadgetGraph_side_two,
    Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]

/-- Every `side d 3` ($x_6^d$ / $x_{10}^d$) is a leaf of degree `1` in `gadgetGraph G`. -/
@[simp] theorem degree_gadgetGraph_side_three [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : G.Dart) :
    (gadgetGraph G).degree (.side d 3) = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_gadgetGraph_side_three,
    Finset.card_singleton]

/-- Every central bridge vertex `mid e b` ($x_3^e$ / $x_8^e$) has degree `2` in `gadgetGraph G`. -/
@[simp] theorem degree_gadgetGraph_mid [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : G.edgeSet) (b : Bool) :
    (gadgetGraph G).degree (.mid e b) = 2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    let d : G.Dart := ⟨(u, v), hs⟩
    have heq : (⟨s(u, v), hs⟩ : G.edgeSet) = ⟨d.edge, d.edge_mem⟩ := rfl
    rw [heq, ← card_neighborFinset_eq_degree, neighborFinset_gadgetGraph_mid_of_dart,
      Finset.card_pair (by simp [d.symm_ne.symm])]

/-- If every vertex of `G` has degree at most `3`, so does every vertex of `gadgetGraph G`. -/
theorem degree_gadgetGraph_le_three [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, G.degree v ≤ 3) (x : GadgetVert G) :
    (gadgetGraph G).degree x ≤ 3 := by
  rcases x with v | ⟨d, i⟩ | ⟨e, b⟩
  · simpa using hdeg v
  · fin_cases i <;> simp
  · simp

/-- If `G.maxDegree ≤ 3`, then `(gadgetGraph G).maxDegree ≤ 3`. -/
theorem maxDegree_gadgetGraph_le_three [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 3) :
    (gadgetGraph G).maxDegree ≤ 3 :=
  (gadgetGraph G).maxDegree_le_of_forall_degree_le 3
    (degree_gadgetGraph_le_three G fun v ↦ (G.degree_le_maxDegree v).trans hΔ)

/-- For every nonempty `3`-regular finite graph `G`, `(gadgetGraph G).maxDegree = 3`. -/
theorem maxDegree_gadgetGraph [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    (gadgetGraph G).maxDegree = 3 := by
  apply le_antisymm
  · exact maxDegree_gadgetGraph_le_three G (hreg.maxDegree_eq.le)
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have h3 : (gadgetGraph G).degree (.orig v₀) = 3 := by simp [hreg v₀]
    exact h3 ▸ (gadgetGraph G).degree_le_maxDegree (.orig v₀)

private lemma reachable_orig_of_side {G : SimpleGraph V} (d : G.Dart) :
    ∀ i : Fin 4, (gadgetGraph G).Reachable (.orig d.fst) (.side d i)
  | 0 => Adj.reachable (show (gadgetGraph G).Adj _ _ from ⟨rfl, rfl⟩)
  | 1 => (Adj.reachable (show (gadgetGraph G).Adj (.orig d.fst) (.side d 0) from ⟨rfl, rfl⟩)).trans
      (Adj.reachable (show (gadgetGraph G).Adj (.side d 0) (.side d 1) from ⟨rfl, Or.inl rfl⟩))
  | 2 => ((Adj.reachable (show (gadgetGraph G).Adj (.orig d.fst) (.side d 0) from ⟨rfl, rfl⟩)).trans
      (Adj.reachable (show (gadgetGraph G).Adj (.side d 0) (.side d 1) from
        ⟨rfl, Or.inl rfl⟩))).trans
      (Adj.reachable (show (gadgetGraph G).Adj (.side d 1) (.side d 2) from ⟨rfl, Or.inl rfl⟩))
  | 3 => (((Adj.reachable (show (gadgetGraph G).Adj (.orig d.fst) (.side d 0) from
        ⟨rfl, rfl⟩)).trans
      (Adj.reachable (show (gadgetGraph G).Adj (.side d 0) (.side d 1) from
        ⟨rfl, Or.inl rfl⟩))).trans
      (Adj.reachable (show (gadgetGraph G).Adj (.side d 1) (.side d 2) from
        ⟨rfl, Or.inl rfl⟩))).trans
      (Adj.reachable (show (gadgetGraph G).Adj (.side d 2) (.side d 3) from ⟨rfl, Or.inl rfl⟩))

private lemma reachable_orig_of_adj {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v) :
    (gadgetGraph G).Reachable (.orig u) (.orig v) := by
  let d : G.Dart := ⟨(u, v), hadj⟩
  let m : GadgetVert G := .mid ⟨d.edge, d.edge_mem⟩ false
  have h1 : (gadgetGraph G).Reachable (.orig u) (.side d 1) := reachable_orig_of_side d 1
  have h2 : (gadgetGraph G).Adj (.side d 1) m := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have h3 : (gadgetGraph G).Adj m (.side d.symm 1) := ⟨d.edge_symm.symm, Or.inl ⟨rfl, rfl⟩⟩
  have h4 : (gadgetGraph G).Reachable (.orig v) (.side d.symm 1) := reachable_orig_of_side d.symm 1
  exact ((h1.trans h2.reachable).trans h3.reachable).trans h4.symm

/-- Connectedness is preserved by `gadgetGraph`: if `G` is connected, so is `gadgetGraph G`. -/
theorem connected_gadgetGraph {G : SimpleGraph V} (hG : G.Connected) :
    (gadgetGraph G).Connected := by
  obtain ⟨v₀⟩ := hG.nonempty
  have to_v₀ : ∀ x : GadgetVert G, (gadgetGraph G).Reachable (.orig v₀) x := by
    have orig_reach : ∀ v : V, (gadgetGraph G).Reachable (.orig v₀) (.orig v) := fun v ↦ by
      obtain ⟨p⟩ := hG v₀ v
      induction p with
      | nil => exact .refl _
      | cons hadj _ ih => exact (reachable_orig_of_adj hadj).trans ih
    rintro (v | ⟨d, i⟩ | ⟨⟨s, hs⟩, b⟩)
    · exact orig_reach v
    · exact (orig_reach d.fst).trans (reachable_orig_of_side d i)
    · induction s using Sym2.ind with
      | _ u v =>
        let d : G.Dart := ⟨(u, v), hs⟩
        cases b
        · exact ((orig_reach u).trans (reachable_orig_of_side d 1)).trans
            (Adj.reachable (show (gadgetGraph G).Adj _ _ from ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩))
        · exact ((orig_reach u).trans (reachable_orig_of_side d 2)).trans
            (Adj.reachable (show (gadgetGraph G).Adj _ _ from ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))
  exact (connected_iff _).mpr ⟨fun x y ↦ (to_v₀ x).symm.trans (to_v₀ y), ⟨.orig v₀⟩⟩

/-- Canonical `2`-coloring map `GadgetVert G → Fin 2` witnessing bipartiteness of
`gadgetGraph G`. -/
def gadgetColor {G : SimpleGraph V} : GadgetVert G → Fin 2
  | .orig _ => 0
  | .side _ i => if i.val % 2 = 0 then 1 else 0
  | .mid _ b => if b then 0 else 1

/-- Bundled proper `2`-coloring of `gadgetGraph G` for any simple graph `G`. -/
def gadgetColoring (G : SimpleGraph V) : (gadgetGraph G).Coloring (Fin 2) :=
  Coloring.mk gadgetColor fun {x y} hadj ↦ by
    rcases x with u | ⟨d₁, i⟩ | ⟨e₁, b₁⟩ <;> rcases y with v | ⟨d₂, j⟩ | ⟨e₂, b₂⟩ <;>
      simp only [not_gadgetGraph_adj_orig_orig, not_gadgetGraph_adj_orig_mid,
        not_gadgetGraph_adj_mid_orig, not_gadgetGraph_adj_mid_mid, gadgetGraph_adj_orig_side,
        gadgetGraph_adj_side_orig, gadgetGraph_adj_side_side, gadgetGraph_adj_side_mid,
        gadgetGraph_adj_mid_side] at hadj
    · rcases hadj with ⟨_, rfl⟩; simp [gadgetColor]
    · rcases hadj with ⟨_, rfl⟩; simp [gadgetColor]
    · rcases hadj with ⟨_, hstep⟩
      fin_cases i <;> fin_cases j <;> simp_all [gadgetColor]
    · rcases hadj with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [gadgetColor]
    · rcases hadj with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [gadgetColor]

/-- For every simple graph `G`, `gadgetGraph G` is bipartite (`Colorable 2`). -/
theorem isBipartite_gadgetGraph (G : SimpleGraph V) : (gadgetGraph G).IsBipartite :=
  ⟨gadgetColoring G⟩

end Structure

/-! ### 4. Minor Embedding and Wagner Planarity Equivalence -/

section WagnerPlanarity

variable {V W : Type*}

/-- Every graph `G` embeds as a graph minor of `gadgetGraph G`. -/
theorem isMinor_gadgetGraph (G : SimpleGraph V) : IsMinor G (gadgetGraph G) := by
  classical
  have hex_pair (e : G.edgeSet) : ∃ p : V × V, e.1 = s(p.1, p.2) :=
    e.1.inductionOn fun a b ↦ ⟨(a, b), rfl⟩
  let endpt : G.edgeSet → V := fun e ↦ (hex_pair e).choose.1
  let B : V → Set (GadgetVert G) := fun u ↦
    {x | x = .orig u ∨ (∃ d : G.Dart, d.fst = u ∧ (x = .side d 0 ∨ x = .side d 1)) ∨
      ∃ e : G.edgeSet, endpt e = u ∧ x = .mid e false}
  have hmem_orig (u : V) : GadgetVert.orig u ∈ B u := Or.inl rfl
  refine ⟨B, fun u ↦ ⟨.orig u, hmem_orig u⟩, fun u ↦ ?_, fun u v hne ↦ ?_, fun {u v} hadj ↦ ?_⟩
  · have to_orig : ∀ x : B u, ((gadgetGraph G).induce (B u)).Reachable
        ⟨.orig u, hmem_orig u⟩ x := by
      rintro ⟨x, rfl | ⟨d, rfl, rfl | rfl⟩ | ⟨e, he, rfl⟩⟩
      · exact .refl _
      · exact Adj.reachable (show ((gadgetGraph G).induce (B d.fst)).Adj _ _ from ⟨rfl, rfl⟩)
      · have h0 : GadgetVert.side d 0 ∈ B d.fst := Or.inr (Or.inl ⟨d, rfl, Or.inl rfl⟩)
        exact (Adj.reachable (show ((gadgetGraph G).induce (B d.fst)).Adj
            ⟨.orig d.fst, _⟩ ⟨.side d 0, h0⟩ from ⟨rfl, rfl⟩)).trans
          (Adj.reachable (show ((gadgetGraph G).induce (B d.fst)).Adj _ _ from ⟨rfl, Or.inl rfl⟩))
      · set p := (hex_pair e).choose
        have hp : e.1 = s(p.1, p.2) := (hex_pair e).choose_spec
        have hpu : p.1 = u := he
        have hadj_e : G.Adj u p.2 := by
          have hm := e.2; rwa [hp, hpu, mem_edgeSet] at hm
        let d : G.Dart := ⟨(u, p.2), hadj_e⟩
        have h0 : GadgetVert.side d 0 ∈ B u := Or.inr (Or.inl ⟨d, rfl, Or.inl rfl⟩)
        have h1 : GadgetVert.side d 1 ∈ B u := Or.inr (Or.inl ⟨d, rfl, Or.inr rfl⟩)
        have hde : e.1 = d.edge := by rw [hp, hpu]; rfl
        exact ((Adj.reachable (show ((gadgetGraph G).induce (B u)).Adj
            ⟨.orig u, _⟩ ⟨.side d 0, h0⟩ from ⟨rfl, rfl⟩)).trans
          (Adj.reachable (show ((gadgetGraph G).induce (B u)).Adj
            ⟨.side d 0, h0⟩ ⟨.side d 1, h1⟩ from ⟨rfl, Or.inl rfl⟩))).trans
          (Adj.reachable (show ((gadgetGraph G).induce (B u)).Adj _ _ from
            ⟨hde, Or.inl ⟨rfl, rfl⟩⟩))
    exact (connected_iff _).mpr
      ⟨fun x y ↦ (to_orig x).symm.trans (to_orig y), ⟨⟨.orig u, hmem_orig u⟩⟩⟩
  · dsimp only; rw [Set.disjoint_left]
    rintro x (rfl | ⟨d, rfl, rfl | rfl⟩ | ⟨e, rfl, rfl⟩)
      (h₂ | ⟨d', hd', h₂⟩ | ⟨e', he', h₂⟩) <;> simp_all
  · let e : G.edgeSet := ⟨s(u, v), hadj⟩
    have hp : s(u, v) = s((hex_pair e).choose.1, (hex_pair e).choose.2) :=
      (hex_pair e).choose_spec
    rcases Sym2.eq_iff.mp hp.symm with ⟨hu, _⟩ | ⟨hv, _⟩
    · let d' : G.Dart := ⟨(v, u), hadj.symm⟩
      exact ⟨.mid e false, Or.inr (Or.inr ⟨e, hu, rfl⟩),
        .side d' 1, Or.inr (Or.inl ⟨d', rfl, Or.inr rfl⟩), Sym2.eq_swap, Or.inl ⟨rfl, rfl⟩⟩
    · let d : G.Dart := ⟨(u, v), hadj⟩
      exact ⟨.side d 1, Or.inr (Or.inl ⟨d, rfl, Or.inr rfl⟩),
        .mid e false, Or.inr (Or.inr ⟨e, hv, rfl⟩), rfl, Or.inl ⟨rfl, rfl⟩⟩

-- Vertices of `G_e + uv` ordered in perfect elimination order `0..11`:
-- `0:x₆, 1:x₁₀, 2:x₈, 3:x₇, 4:x₃, 5:x₉, 6:x₂, 7:x₄, 8:x₁, 9:x₅, 10:u, 11:v`.
private def gadgetLocalAdjBool : Fin 12 → Fin 12 → Bool := fun i j ↦
  let a := min i.val j.val
  let b := max i.val j.val
  decide ((a, b) ∈
    [(0, 3), (1, 5), (2, 3), (2, 5), (3, 6), (4, 6), (4, 7), (5, 7),
     (6, 8), (7, 9), (8, 10), (9, 11), (10, 11)])

private def gadgetLocalGraph : SimpleGraph (Fin 12) where
  Adj i j := gadgetLocalAdjBool i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private instance instDecidableAdjGadgetLocalGraph : DecidableRel gadgetLocalGraph.Adj :=
  fun i j ↦ by change Decidable (gadgetLocalAdjBool i j = true); infer_instance

private def gadgetChordalAdjBool : Fin 12 → Fin 12 → Bool := fun i j ↦
  let a := min i.val j.val
  let b := max i.val j.val
  decide ((a, b) ∈
    [(0, 3), (1, 5), (2, 3), (2, 5), (3, 5), (3, 6), (5, 6), (4, 6), (4, 7),
     (5, 7), (6, 7), (6, 8), (7, 8), (7, 9), (8, 9), (8, 10), (9, 10), (9, 11), (10, 11)])

private def gadgetChordalGraph : SimpleGraph (Fin 12) where
  Adj i j := gadgetChordalAdjBool i j = true
  symm := ⟨fun i j h ↦ by revert i j h; decide⟩
  loopless := ⟨fun i h ↦ by revert i h; decide⟩

private instance instDecidableAdjGadgetChordalGraph : DecidableRel gadgetChordalGraph.Adj :=
  fun i j ↦ by change Decidable (gadgetChordalAdjBool i j = true); infer_instance

private lemma gadgetLocalGraph_le_chordal : gadgetLocalGraph ≤ gadgetChordalGraph := by
  intro i j; revert i j; decide

private lemma isChordal_gadgetChordalGraph : gadgetChordalGraph.IsChordal := by
  have hpeo : ∀ i j k : Fin 12, i < j → i < k → j ≠ k →
      gadgetChordalAdjBool i j = true → gadgetChordalAdjBool i k = true →
      gadgetChordalAdjBool j k = true := by
    intro i; fin_cases i <;> decide
  rw [isChordal_iff_exists_isPerfectElimination]
  let σ : Fin (Fintype.card (Fin 12)) ≃ Fin 12 := finCongr (Fintype.card_fin 12)
  exact ⟨σ, fun i j k hij hik hjk hadj₁ hadj₂ ↦
    hpeo (σ i) (σ j) (σ k) hij hik (σ.injective.ne hjk) hadj₁ hadj₂⟩

private lemma cliqueNum_gadgetChordalGraph_le : gadgetChordalGraph.cliqueNum ≤ 3 := by
  have hcard_flt : ∀ i : Fin 12, (Finset.univ.filter fun j : Fin 12 ↦
      i < j ∧ gadgetChordalGraph.Adj i j).card ≤ 2 := by
    intro i; fin_cases i <;> decide
  obtain ⟨s, hs⟩ := gadgetChordalGraph.exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · let i := s.min' hne
    have hi_mem : i ∈ s := s.min'_mem hne
    have hsub : s.erase i ⊆ Finset.univ.filter fun j : Fin 12 ↦
        i < j ∧ gadgetChordalGraph.Adj i j := by
      intro j hj
      have hj_ne : j ≠ i := Finset.ne_of_mem_erase hj
      have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        lt_of_le_of_ne (s.min'_le j hj_mem) hj_ne.symm, hs.isClique hi_mem hj_mem hj_ne.symm⟩
    have herase := (Finset.card_le_card hsub).trans (hcard_flt i)
    have hadd := Finset.card_erase_add_one hi_mem
    omega

private lemma hasTreewidthLe_two_gadgetLocalGraph : gadgetLocalGraph.HasTreewidthLe 2 :=
  hasTreewidthLe_iff_exists_isChordal_supergraph.mpr
    ⟨gadgetChordalGraph, gadgetLocalGraph_le_chordal, isChordal_gadgetChordalGraph,
      cliqueNum_gadgetChordalGraph_le⟩

private lemma not_hasTreewidthLe_two_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).HasTreewidthLe 2 := by
  rw [← treewidth_le_iff, treewidth_completeGraph_fin]; omega

private lemma four_clique_of_part {G' : SimpleGraph (Fin 3 ⊕ Fin 3)}
    (ι : Fin 3 ↪ Fin 3 ⊕ Fin 3) (w : Fin 3 ⊕ Fin 3) (hw : ∀ a : Fin 3, w ≠ ι a)
    (hpart : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → G'.Adj (ι a₁) (ι a₂))
    (hw_adj : ∀ a : Fin 3, G'.Adj (ι a) w) : 4 ≤ G'.cliqueNum := by
  classical
  let s : Finset (Fin 3 ⊕ Fin 3) := insert w (Finset.univ.map ι)
  have hnotMem : w ∉ Finset.univ.map ι := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    exact fun a h ↦ hw a h.symm
  have hs_card : s.card = 4 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hs_cl : G'.IsClique (s : Set (Fin 3 ⊕ Fin 3)) := by
    intro x hx y hy hne
    simp only [s, Finset.coe_insert, Finset.coe_map, Finset.coe_univ, Set.image_univ,
      Set.mem_insert_iff, Set.mem_range] at hx hy
    rcases hx with rfl | ⟨a₁, rfl⟩ <;> rcases hy with rfl | ⟨a₂, rfl⟩
    · exact (hne rfl).elim
    · exact (hw_adj a₂).symm
    · exact hw_adj a₁
    · exact hpart a₁ a₂ fun h ↦ hne (congrArg ι h)
  exact hs_card ▸ hs_cl.card_le_cliqueNum

private lemma not_hasTreewidthLe_two_completeBipartiteGraph_fin3 :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).HasTreewidthLe 2 := by
  classical
  rw [hasTreewidthLe_iff_exists_isChordal_supergraph]
  rintro ⟨G', hle, hch, hcl⟩
  by_cases hL : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → G'.Adj (.inl a₁) (.inl a₂)
  · have := four_clique_of_part ⟨Sum.inl, Sum.inl_injective⟩ (.inr 0) (by simp) hL
      (fun a ↦ hle (by simp))
    omega
  · push Not at hL
    obtain ⟨a₁, a₂, ha_ne, hnadj_a⟩ := hL
    by_cases hR : ∀ b₁ b₂ : Fin 3, b₁ ≠ b₂ → G'.Adj (.inr b₁) (.inr b₂)
    · have := four_clique_of_part ⟨Sum.inr, Sum.inr_injective⟩ (.inl 0) (by simp) hR
        (fun b ↦ hle (by simp))
      omega
    · push Not at hR
      obtain ⟨b₁, b₂, hb_ne, hnadj_b⟩ := hR
      rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hch
      have hemp := hch (m := 4) (by omega)
      let f : Fin 4 → Fin 3 ⊕ Fin 3
        | 0 => .inl a₁ | 1 => .inr b₁ | 2 => .inl a₂ | 3 => .inr b₂
      have hf_inj : Function.Injective f := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [f]
      have hc4 : ∀ i j : Fin 4, (cycleGraph 4).Adj i j ↔
          (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
          (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 0)) := by decide
      refine hemp.false ⟨⟨f, hf_inj⟩, ?_⟩
      have hab₁₁ : G'.Adj (.inl a₁) (.inr b₁) := hle (by simp)
      have hab₁₂ : G'.Adj (.inl a₁) (.inr b₂) := hle (by simp)
      have hab₂₁ : G'.Adj (.inl a₂) (.inr b₁) := hle (by simp)
      have hab₂₂ : G'.Adj (.inl a₂) (.inr b₂) := hle (by simp)
      have hnadj_a' : ¬ G'.Adj (.inl a₂) (.inl a₁) := fun h ↦ hnadj_a h.symm
      have hnadj_b' : ¬ G'.Adj (.inr b₂) (.inr b₁) := fun h ↦ hnadj_b h.symm
      intro i j; rw [hc4]
      fin_cases i <;> fin_cases j <;>
        simp [f, hab₁₁, hab₁₁.symm, hab₁₂, hab₁₂.symm, hab₂₁, hab₂₁.symm, hab₂₂, hab₂₂.symm,
          hnadj_a, hnadj_a', hnadj_b, hnadj_b']

private def internalEdgeSet {G : SimpleGraph V} (e : G.edgeSet) : Set (GadgetVert G) :=
  {x | (∃ d : G.Dart, d.edge = e.1 ∧ ∃ i : Fin 4, x = .side d i) ∨
    ∃ b : Bool, x = .mid e b}

private lemma boundary_internalEdgeSet {G : SimpleGraph V} {u v : V} (hadj_uv : G.Adj u v)
    {x y : GadgetVert G} (hx : x ∈ internalEdgeSet ⟨s(u, v), hadj_uv⟩)
    (hy : y ∉ internalEdgeSet ⟨s(u, v), hadj_uv⟩) (hxy : (gadgetGraph G).Adj x y) :
    y = .orig u ∨ y = .orig v := by
  let e : G.edgeSet := ⟨s(u, v), hadj_uv⟩
  rcases hx with ⟨d, hde, i, rfl⟩ | ⟨b, rfl⟩
  · rcases y with w | ⟨d', j⟩ | ⟨e', b'⟩
    · rcases hxy with ⟨rfl, _⟩
      exact (dart_edge_eq_mk'_iff'.mp hde).imp (fun h ↦ by rw [h.1]) (fun h ↦ by rw [h.1])
    · rcases hxy with ⟨rfl, _⟩; exact (hy (Or.inl ⟨d, hde, j, rfl⟩)).elim
    · rcases hxy with ⟨he', _⟩
      exact (hy (Or.inr ⟨b', Subtype.ext (he'.trans hde) ▸ rfl⟩)).elim
  · rcases y with w | ⟨d', j⟩ | ⟨e', b'⟩
    · exact hxy.elim
    · rcases hxy with ⟨hde', _⟩; exact (hy (Or.inl ⟨d', hde'.symm, j, rfl⟩)).elim
    · exact hxy.elim

private def gadgetLocalEmbed {G : SimpleGraph V} (d : G.Dart) : Fin 12 → GadgetVert G
  | 0 => .side d 3 | 1 => .side d.symm 3 | 2 => .mid ⟨d.edge, d.edge_mem⟩ true
  | 3 => .side d 2 | 4 => .mid ⟨d.edge, d.edge_mem⟩ false | 5 => .side d.symm 2
  | 6 => .side d 1 | 7 => .side d.symm 1 | 8 => .side d 0 | 9 => .side d.symm 0
  | 10 => .orig d.fst | 11 => .orig d.snd

private lemma injective_gadgetLocalEmbed {G : SimpleGraph V} (d : G.Dart) :
    Function.Injective (gadgetLocalEmbed d) := by
  intro i j h
  have hds : d ≠ d.symm := d.symm_ne.symm
  have huv : d.fst ≠ d.snd := d.fst_ne_snd
  fin_cases i <;> fin_cases j <;> simp_all [gadgetLocalEmbed]

private lemma mem_internalEdgeSet_embed_of_ne {G : SimpleGraph V} (d : G.Dart) {i : Fin 12}
    (h10 : i ≠ 10) (h11 : i ≠ 11) :
    gadgetLocalEmbed d i ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩ := by
  fin_cases i
  exacts [Or.inl ⟨d, rfl, 3, rfl⟩, Or.inl ⟨d.symm, d.edge_symm, 3, rfl⟩, Or.inr ⟨true, rfl⟩,
    Or.inl ⟨d, rfl, 2, rfl⟩, Or.inr ⟨false, rfl⟩, Or.inl ⟨d.symm, d.edge_symm, 2, rfl⟩,
    Or.inl ⟨d, rfl, 1, rfl⟩, Or.inl ⟨d.symm, d.edge_symm, 1, rfl⟩, Or.inl ⟨d, rfl, 0, rfl⟩,
    Or.inl ⟨d.symm, d.edge_symm, 0, rfl⟩, (h10 rfl).elim, (h11 rfl).elim]

private lemma range_gadgetLocalEmbed {G : SimpleGraph V} (d : G.Dart) :
    Set.range (gadgetLocalEmbed d) =
      internalEdgeSet ⟨d.edge, d.edge_mem⟩ ∪ {.orig d.fst, .orig d.snd} := by
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi
    by_cases h10 : i = 10
    · subst h10; exact Or.inr (Or.inl rfl)
    · by_cases h11 : i = 11
      · subst h11; exact Or.inr (Or.inr rfl)
      · exact Or.inl (mem_internalEdgeSet_embed_of_ne d h10 h11)
  · rintro ((⟨d', hd', i, rfl⟩ | ⟨b, rfl⟩) | rfl | rfl)
    · rcases (dart_edge_eq_iff d' d).mp hd' with rfl | rfl <;> fin_cases i
      exacts [⟨8, rfl⟩, ⟨6, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨9, rfl⟩, ⟨7, rfl⟩, ⟨5, rfl⟩, ⟨1, rfl⟩]
    · cases b; exacts [⟨4, rfl⟩, ⟨2, rfl⟩]
    · exact ⟨10, rfl⟩
    · exact ⟨11, rfl⟩

private lemma gadgetLocalGraph_adj_of_gadgetGraph_adj {G : SimpleGraph V} (d : G.Dart)
    {i j : Fin 12} (hadj : (gadgetGraph G).Adj (gadgetLocalEmbed d i) (gadgetLocalEmbed d j)) :
    gadgetLocalGraph.Adj i j := by
  have hds : d ≠ d.symm := d.symm_ne.symm
  fin_cases i <;> fin_cases j <;>
    simp_all [gadgetLocalEmbed, gadgetLocalGraph, gadgetLocalAdjBool]

private lemma exit_walk_internalEdgeSet {G : SimpleGraph V} {u v : V} (hadj_uv : G.Adj u v)
    {B : Set (GadgetVert G)} {x z : B}
    (p : ((gadgetGraph G).induce B).Walk x z)
    (hx : x.1 ∈ internalEdgeSet ⟨s(u, v), hadj_uv⟩)
    (hz : z.1 ∉ internalEdgeSet ⟨s(u, v), hadj_uv⟩) :
    GadgetVert.orig u ∈ B ∨ GadgetVert.orig v ∈ B := by
  induction p with
  | nil => exact (hz hx).elim
  | @cons a b c hadj q ih =>
    by_cases hb : b.1 ∈ internalEdgeSet ⟨s(u, v), hadj_uv⟩
    · exact ih hb hz
    · rcases boundary_internalEdgeSet hadj_uv hx hb hadj with h | h
      · exact Or.inl (h ▸ b.2)
      · exact Or.inr (h ▸ b.2)

private lemma orig_notMem_internalEdgeSet {G : SimpleGraph V} (e : G.edgeSet) (u : V) :
    GadgetVert.orig u ∉ internalEdgeSet e := by
  rintro (⟨_, _, _, h⟩ | ⟨_, h⟩) <;> cases h

private lemma mem_range_embed_of_adj_internal {G : SimpleGraph V} (d : G.Dart)
    {x y : GadgetVert G} (hx : x ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩)
    (hadj : (gadgetGraph G).Adj x y) :
    y ∈ Set.range (gadgetLocalEmbed d) := by
  rw [range_gadgetLocalEmbed]
  by_cases hy : y ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩
  · exact Or.inl hy
  · exact Or.inr (boundary_internalEdgeSet d.adj hx hy hadj)

private lemma local_reach_to_endpoint {G : SimpleGraph V} (d : G.Dart) {B : Set (GadgetVert G)}
    {x z : B} (p : ((gadgetGraph G).induce B).Walk x z)
    (hz : z.1 ∉ internalEdgeSet ⟨d.edge, d.edge_mem⟩)
    {i : Fin 12} (hi : gadgetLocalEmbed d i = x.1) :
    ∃ r : Fin 12, (r = 10 ∨ r = 11) ∧ ∃ hr : gadgetLocalEmbed d r ∈ B,
      (gadgetLocalGraph.induce (gadgetLocalEmbed d ⁻¹' B)).Reachable
        ⟨i, show gadgetLocalEmbed d i ∈ B by rw [hi]; exact x.2⟩ ⟨r, hr⟩ := by
  induction p generalizing i with
  | @nil a =>
    have hiB : gadgetLocalEmbed d i ∈ B := by rw [hi]; exact a.2
    by_cases h10 : i = 10
    · exact ⟨i, Or.inl h10, hiB, .refl _⟩
    · by_cases h11 : i = 11
      · exact ⟨i, Or.inr h11, hiB, .refl _⟩
      · exact (hz (hi ▸ mem_internalEdgeSet_embed_of_ne d h10 h11)).elim
  | @cons a b c hadj q ih =>
    have hiB : gadgetLocalEmbed d i ∈ B := by rw [hi]; exact a.2
    by_cases h10 : i = 10
    · exact ⟨i, Or.inl h10, hiB, .refl _⟩
    · by_cases h11 : i = 11
      · exact ⟨i, Or.inr h11, hiB, .refl _⟩
      · have ha_int : a.1 ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩ :=
          hi ▸ mem_internalEdgeSet_embed_of_ne d h10 h11
        obtain ⟨j, hj⟩ := mem_range_embed_of_adj_internal d ha_int hadj
        have hadj_ij : gadgetLocalGraph.Adj i j :=
          gadgetLocalGraph_adj_of_gadgetGraph_adj d (by rw [hi, hj]; exact hadj)
        have hjB : gadgetLocalEmbed d j ∈ B := by rw [hj]; exact b.2
        obtain ⟨r, hr_end, hrB, hreach⟩ := ih hz hj
        exact ⟨r, hr_end, hrB,
          (Adj.reachable (show (gadgetLocalGraph.induce _).Adj ⟨i, hiB⟩ ⟨j, hjB⟩
            from hadj_ij)).trans hreach⟩

private lemma isMinor_gadgetLocalGraph_of_cover {K : SimpleGraph W} {G : SimpleGraph V}
    {B : W → Set (GadgetVert G)} (hB : IsMinorModel K (gadgetGraph G) B) (d : G.Dart)
    (hcover : ∀ a : W, B a ⊆ internalEdgeSet ⟨d.edge, d.edge_mem⟩ ∨
      (.orig d.fst ∈ B a ∨ .orig d.snd ∈ B a)) :
    IsMinor K gadgetLocalGraph := by
  let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
  let φ := gadgetLocalEmbed d
  let B' : W → Set (Fin 12) := fun a ↦ φ ⁻¹' B a
  have hadj1011 : gadgetLocalGraph.Adj 10 11 := by decide
  refine ⟨B', fun a ↦ ?_, fun a ↦ ?_, fun a b hne ↦ ?_, fun {a b} hadjK ↦ ?_⟩
  · rcases hcover a with hsub | (hu | hv)
    · obtain ⟨x, hx⟩ := hB.nonempty a
      obtain ⟨i, rfl⟩ : x ∈ Set.range φ := by rw [range_gadgetLocalEmbed]; exact Or.inl (hsub hx)
      exact ⟨i, hx⟩
    · exact ⟨10, hu⟩
    · exact ⟨11, hv⟩
  · rcases hcover a with hsub | horig
    · obtain ⟨x₀, hx₀⟩ := hB.nonempty a
      obtain ⟨i₀, hi₀⟩ : x₀ ∈ Set.range φ := by
        rw [range_gadgetLocalEmbed]; exact Or.inl (hsub hx₀)
      have hi₀B : φ i₀ ∈ B a := by rw [hi₀]; exact hx₀
      refine (connected_iff _).mpr ⟨fun ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ↦ ?_, ⟨⟨i₀, hi₀B⟩⟩⟩
      obtain ⟨p⟩ := (hB.connected a).preconnected ⟨φ i₁, hi₁⟩ ⟨φ i₂, hi₂⟩
      have walk_lift : ∀ {x y : B a} (q : ((gadgetGraph G).induce (B a)).Walk x y)
          {j₁ j₂ : Fin 12} (hj₁ : φ j₁ = x.1) (hj₂ : φ j₂ = y.1),
          (gadgetLocalGraph.induce (B' a)).Reachable
            ⟨j₁, show φ j₁ ∈ B a by rw [hj₁]; exact x.2⟩
            ⟨j₂, show φ j₂ ∈ B a by rw [hj₂]; exact y.2⟩ := by
        intro x y q
        induction q with
        | nil =>
          intro j₁ j₂ hj₁ hj₂
          have : j₁ = j₂ := injective_gadgetLocalEmbed d (hj₁.trans hj₂.symm)
          subst this; exact .refl _
        | @cons x₁ x₂ x₃ hadj q' ih =>
          intro j₁ j₂ hj₁ hj₂
          obtain ⟨m, hm⟩ : x₂.1 ∈ Set.range φ := by
            rw [range_gadgetLocalEmbed]; exact Or.inl (hsub x₂.2)
          have hadj' : (gadgetGraph G).Adj x₁.1 x₂.1 := hadj
          have hadj_jm : gadgetLocalGraph.Adj j₁ m :=
            gadgetLocalGraph_adj_of_gadgetGraph_adj d (by rwa [← hj₁, ← hm] at hadj')
          have hmB : φ m ∈ B a := by rw [hm]; exact x₂.2
          exact (Adj.reachable (show (gadgetLocalGraph.induce _).Adj ⟨j₁, _⟩ ⟨m, hmB⟩
            from hadj_jm)).trans (ih hm hj₂)
      exact walk_lift p rfl rfl
    · obtain ⟨r₀, hr₀_end, hr₀B⟩ : ∃ r₀ : Fin 12, (r₀ = 10 ∨ r₀ = 11) ∧ φ r₀ ∈ B a :=
        horig.elim (fun hu ↦ ⟨10, Or.inl rfl, hu⟩) (fun hv ↦ ⟨11, Or.inr rfl, hv⟩)
      have hnot_int : φ r₀ ∉ internalEdgeSet e := by
        rcases hr₀_end with rfl | rfl <;> exact orig_notMem_internalEdgeSet e _
      have to_r₀ : ∀ x : B' a, (gadgetLocalGraph.induce (B' a)).Reachable x ⟨r₀, hr₀B⟩ := by
        rintro ⟨i, hi⟩
        obtain ⟨p⟩ := (hB.connected a).preconnected ⟨φ i, hi⟩ ⟨φ r₀, hr₀B⟩
        obtain ⟨r, hr_end, hrB, hreach⟩ := local_reach_to_endpoint d p hnot_int rfl
        rcases eq_or_ne r r₀ with rfl | hne_r
        · exact hreach
        · have hadj_rr₀ : gadgetLocalGraph.Adj r r₀ := by
            rcases hr_end with rfl | rfl <;> rcases hr₀_end with rfl | rfl
            exacts [(hne_r rfl).elim, hadj1011, hadj1011.symm, (hne_r rfl).elim]
          exact hreach.trans (Adj.reachable hadj_rr₀)
      exact (connected_iff _).mpr
        ⟨fun x y ↦ (to_r₀ x).trans (to_r₀ y).symm, ⟨⟨r₀, hr₀B⟩⟩⟩
  · exact (hB.disjoint hne).preimage φ
  · have hne : a ≠ b := hadjK.ne
    have hdisj := Set.disjoint_left.mp (hB.disjoint hne)
    by_cases haS : B a ⊆ internalEdgeSet e
    · obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjK
      obtain ⟨i, rfl⟩ : x ∈ Set.range φ := by rw [range_gadgetLocalEmbed]; exact Or.inl (haS hx)
      obtain ⟨j, rfl⟩ : y ∈ Set.range φ := mem_range_embed_of_adj_internal d (haS hx) hadj
      exact ⟨i, hx, j, hy, gadgetLocalGraph_adj_of_gadgetGraph_adj d hadj⟩
    · by_cases hbS : B b ⊆ internalEdgeSet e
      · obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjK
        obtain ⟨j, rfl⟩ : y ∈ Set.range φ := by rw [range_gadgetLocalEmbed]; exact Or.inl (hbS hy)
        obtain ⟨i, rfl⟩ : x ∈ Set.range φ :=
          mem_range_embed_of_adj_internal d (hbS hy) hadj.symm
        exact ⟨i, hx, j, hy, gadgetLocalGraph_adj_of_gadgetGraph_adj d hadj⟩
      · have haC := (hcover a).resolve_left haS
        have hbC := (hcover b).resolve_left hbS
        rcases haC with hu_a | hv_a <;> rcases hbC with hu_b | hv_b
        · exact (hdisj hu_a hu_b).elim
        · exact ⟨10, hu_a, 11, hv_b, hadj1011⟩
        · exact ⟨11, hv_a, 10, hu_b, hadj1011.symm⟩
        · exact (hdisj hv_a hv_b).elim

private lemma no_two_cut_completeGraph_fin5 (S C : Set (Fin 5))
    (hcross : ∀ a ∈ S, ∀ b, b ∉ S → (completeGraph (Fin 5)).Adj a b → b ∈ C) :
    S = ∅ ∨ S ∪ C = Set.univ := by
  by_cases hS : S = ∅
  · exact Or.inl hS
  · right
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hS
    ext b; simp only [Set.mem_union, Set.mem_univ, iff_true]
    exact em (b ∈ S) |>.imp_right fun hb ↦ hcross a ha b hb fun hEq ↦ hb (hEq ▸ ha)

private lemma exists_fin3_map_ne {α : Type*} (ι : Fin 3 ↪ α) (c₁ c₂ : α) :
    ∃ j : Fin 3, ι j ≠ c₁ ∧ ι j ≠ c₂ := by
  classical
  have hlt : ({c₁, c₂} : Finset α).card < (Finset.univ.map ι).card := by
    have hle : ({c₁, c₂} : Finset α).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨y, hy_mem, hy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hy_mem
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not
  exact ⟨j, hy_not⟩

private lemma no_two_cut_completeBipartiteGraph_fin3 (S C : Set (Fin 3 ⊕ Fin 3))
    (hC2 : ∃ c₁ c₂ : Fin 3 ⊕ Fin 3, ∀ w ∈ C, w = c₁ ∨ w = c₂)
    (hcross : ∀ a ∈ S, ∀ b, b ∉ S → (completeBipartiteGraph (Fin 3) (Fin 3)).Adj a b → b ∈ C) :
    S = ∅ ∨ S ∪ C = Set.univ := by
  by_cases hS : S = ∅
  · exact Or.inl hS
  · right
    obtain ⟨c₁, c₂, hC⟩ := hC2
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hS
    ext d; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_contra! hd
    obtain ⟨hdS, hdC⟩ := hd
    rcases a with aL | aR <;> rcases d with dL | dR
    · obtain ⟨j, hj₁, hj₂⟩ := exists_fin3_map_ne ⟨Sum.inr, Sum.inr_injective⟩ c₁ c₂
      have hjC : Sum.inr j ∉ C := fun h ↦ (hC _ h).elim hj₁ hj₂
      have hjS : Sum.inr j ∈ S := by
        by_contra hjnotS; exact hjC (hcross (.inl aL) ha (.inr j) hjnotS (by simp))
      exact hdC (hcross (.inr j) hjS (.inl dL) hdS (by simp))
    · exact hdC (hcross (.inl aL) ha (.inr dR) hdS (by simp))
    · exact hdC (hcross (.inr aR) ha (.inl dL) hdS (by simp))
    · obtain ⟨j, hj₁, hj₂⟩ := exists_fin3_map_ne ⟨Sum.inl, Sum.inl_injective⟩ c₁ c₂
      have hjC : Sum.inl j ∉ C := fun h ↦ (hC _ h).elim hj₁ hj₂
      have hjS : Sum.inl j ∈ S := by
        by_contra hjnotS; exact hjC (hcross (.inr aR) ha (.inl j) hjnotS (by simp))
      exact hdC (hcross (.inl j) hjS (.inr dR) hdS (by simp))

private lemma first_orig_step {G : SimpleGraph V} {B : Set (GadgetVert G)} {u : V} {d : G.Dart}
    (hd : d.fst = u) {x z : B} (hx : x.1 ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩)
    (hz : ∃ w : V, z.1 = .orig w) (q : ((gadgetGraph G).induce B).Walk x z) :
    ∃ (v' : V) (hv' : GadgetVert.orig v' ∈ B)
      (q' : ((gadgetGraph G).induce B).Walk ⟨.orig v', hv'⟩ z),
      (v' = u ∨ G.Adj u v') ∧ q'.length ≤ q.length := by
  induction q with
  | @nil a =>
    obtain ⟨w, hw⟩ := hz
    exact (orig_notMem_internalEdgeSet ⟨d.edge, d.edge_mem⟩ w (hw ▸ hx)).elim
  | @cons a b c hadj r ih =>
    by_cases hb : b.1 ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩
    · obtain ⟨v', hv', q', hstep, hlen⟩ := ih hb hz
      exact ⟨v', hv', q', hstep, hlen.trans (Nat.le_succ _)⟩
    · rcases boundary_internalEdgeSet d.adj hx hb hadj with hbu | hbv
      · refine ⟨u, hd ▸ hbu ▸ b.2, r.copy (Subtype.ext (hbu.trans (congrArg _ hd))) rfl,
          Or.inl rfl, ?_⟩
        rw [Walk.length_copy]; exact Nat.le_succ _
      · refine ⟨d.snd, hbv ▸ b.2, r.copy (Subtype.ext hbv) rfl, Or.inr (hd ▸ d.adj), ?_⟩
        rw [Walk.length_copy]; exact Nat.le_succ _

private lemma orig_reachable_of_gadget_walk {G : SimpleGraph V} {B : Set (GadgetVert G)} :
    ∀ n : ℕ, ∀ {u w : V} (hu : GadgetVert.orig u ∈ B) (hw : GadgetVert.orig w ∈ B)
      (p : ((gadgetGraph G).induce B).Walk ⟨.orig u, hu⟩ ⟨.orig w, hw⟩),
      p.length ≤ n →
      (G.induce {v : V | GadgetVert.orig v ∈ B}).Reachable ⟨u, hu⟩ ⟨w, hw⟩
  | 0, u, w, hu, hw, p, hlen => by
    cases p with
    | nil => exact .refl _
    | cons _ _ => simp at hlen
  | n + 1, u, w, hu, hw, p, hlen => by
    cases p with
    | nil => exact .refl _
    | @cons _ b _ hadj q =>
      have hq_len : q.length ≤ n := by rw [Walk.length_cons] at hlen; omega
      rcases b with ⟨v | ⟨d, i⟩ | ⟨e, bool⟩, hbB⟩
      · exact hadj.elim
      · obtain ⟨hdu, rfl⟩ := hadj
        have hmem : GadgetVert.side d 0 ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩ :=
          Or.inl ⟨d, rfl, 0, rfl⟩
        obtain ⟨v', hv'B, q', hstep, hq'len⟩ :=
          first_orig_step hdu hmem ⟨w, rfl⟩ q
        have hrec := orig_reachable_of_gadget_walk n hv'B hw q' (hq'len.trans hq_len)
        rcases hstep with rfl | hadj_uv'
        · exact hrec
        · exact (Adj.reachable (show (G.induce _).Adj ⟨u, hu⟩ ⟨v', hv'B⟩ from hadj_uv')).trans hrec
      · exact hadj.elim

private lemma isMinor_of_isMinor_gadgetGraph {K : SimpleGraph W} [Nonempty W] {G : SimpleGraph V}
    (hnot_tw : ¬ K.HasTreewidthLe 2)
    (hnocut : ∀ S C : Set W,
      (∃ c₁ c₂ : W, ∀ w ∈ C, w = c₁ ∨ w = c₂) →
      (∀ a ∈ S, ∀ b, b ∉ S → K.Adj a b → b ∈ C) →
      S = ∅ ∨ S ∪ C = Set.univ)
    (hmin : IsMinor K (gadgetGraph G)) : IsMinor K G := by
  classical
  rcases hmin with ⟨B, hB⟩
  have hS_empty : ∀ d : G.Dart, ∀ a : W, ¬ (B a ⊆ internalEdgeSet ⟨d.edge, d.edge_mem⟩) := by
    intro d
    let e : G.edgeSet := ⟨d.edge, d.edge_mem⟩
    let S : Set W := {a : W | B a ⊆ internalEdgeSet e}
    let C : Set W := {c : W | c ∉ S ∧ (.orig d.fst ∈ B c ∨ .orig d.snd ∈ B c)}
    have hC2 : ∃ c₁ c₂ : W, ∀ w ∈ C, w = c₁ ∨ w = c₂ := by
      obtain ⟨w₀⟩ := ‹Nonempty W›
      let c₁ : W := if h₁ : ∃ c, GadgetVert.orig d.fst ∈ B c then h₁.choose else w₀
      let c₂ : W := if h₂ : ∃ c, GadgetVert.orig d.snd ∈ B c then h₂.choose else w₀
      refine ⟨c₁, c₂, fun w hw ↦ ?_⟩
      rcases hw.2 with hu | hv
      · left
        have hex : ∃ c, GadgetVert.orig d.fst ∈ B c := ⟨w, hu⟩
        have hc₁ : GadgetVert.orig d.fst ∈ B c₁ := by
          simp only [c₁, hex, ↓reduceDIte]; exact hex.choose_spec
        by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) hu hc₁
      · right
        have hex : ∃ c, GadgetVert.orig d.snd ∈ B c := ⟨w, hv⟩
        have hc₂ : GadgetVert.orig d.snd ∈ B c₂ := by
          simp only [c₂, hex, ↓reduceDIte]; exact hex.choose_spec
        by_contra hne; exact Set.disjoint_left.mp (hB.disjoint hne) hv hc₂
    have hcross : ∀ a ∈ S, ∀ b, b ∉ S → K.Adj a b → b ∈ C := by
      intro a ha b hb hadjK
      obtain ⟨x, hx, y, hy, hadjxy⟩ := hB.exists_adj hadjK
      obtain ⟨z, hzB, hznot⟩ := Set.not_subset.mp hb
      refine ⟨hb, ?_⟩
      by_cases hy_int : y ∈ internalEdgeSet e
      · obtain ⟨p⟩ := (hB.connected b).preconnected ⟨y, hy⟩ ⟨z, hzB⟩
        exact exit_walk_internalEdgeSet d.adj p hy_int hznot
      · rcases boundary_internalEdgeSet d.adj (ha hx) hy_int hadjxy with rfl | rfl
        · exact Or.inl hy
        · exact Or.inr hy
    rcases hnocut S C hC2 hcross with hemp | huniv
    · exact fun a ha ↦ Set.eq_empty_iff_forall_notMem.mp hemp a ha
    · exfalso
      have hmin_loc : IsMinor K gadgetLocalGraph :=
        isMinor_gadgetLocalGraph_of_cover hB d fun a ↦ by
          have : a ∈ S ∪ C := huniv.symm ▸ Set.mem_univ a
          exact this.imp_right And.right
      exact hnot_tw (hasTreewidthLe_two_gadgetLocalGraph.of_isMinor hmin_loc)
  have hex_exit : ∀ (d : G.Dart) (a : W) {x : GadgetVert G},
      x ∈ B a → x ∈ internalEdgeSet ⟨d.edge, d.edge_mem⟩ →
      GadgetVert.orig d.fst ∈ B a ∨ GadgetVert.orig d.snd ∈ B a := by
    intro d a x hxB hxI
    obtain ⟨z, hzB, hznot⟩ := Set.not_subset.mp (hS_empty d a)
    obtain ⟨p⟩ := (hB.connected a).preconnected ⟨x, hxB⟩ ⟨z, hzB⟩
    exact exit_walk_internalEdgeSet d.adj p hxI hznot
  let B' : W → Set V := fun a ↦ {v : V | .orig v ∈ B a}
  refine ⟨B', fun a ↦ ?_, fun a ↦ ?_, fun a b hne ↦ ?_, fun {a b} hadjK ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hB.nonempty a
    rcases x with v | ⟨d, i⟩ | ⟨⟨s, hs⟩, b⟩
    · exact ⟨v, hx⟩
    · rcases hex_exit d a hx (Or.inl ⟨d, rfl, i, rfl⟩) with hu | hv
      exacts [⟨d.fst, hu⟩, ⟨d.snd, hv⟩]
    · induction s using Sym2.ind with
      | _ u v =>
        let d : G.Dart := ⟨(u, v), hs⟩
        rcases hex_exit d a hx (Or.inr ⟨b, rfl⟩) with hu | hv
        exacts [⟨u, hu⟩, ⟨v, hv⟩]
  · obtain ⟨u₀, hu₀⟩ : (B' a).Nonempty := by
      obtain ⟨x, hx⟩ := hB.nonempty a
      rcases x with v | ⟨d, i⟩ | ⟨⟨s, hs⟩, b⟩
      · exact ⟨v, hx⟩
      · exact (hex_exit d a hx (Or.inl ⟨d, rfl, i, rfl⟩)).elim
          (fun h ↦ ⟨d.fst, h⟩) (fun h ↦ ⟨d.snd, h⟩)
      · induction s using Sym2.ind with
        | _ u v =>
          let d : G.Dart := ⟨(u, v), hs⟩
          exact (hex_exit d a hx (Or.inr ⟨b, rfl⟩)).elim (fun h ↦ ⟨u, h⟩) (fun h ↦ ⟨v, h⟩)
    refine (connected_iff _).mpr ⟨fun ⟨u, hu⟩ ⟨w, hw⟩ ↦ ?_, ⟨⟨u₀, hu₀⟩⟩⟩
    obtain ⟨p⟩ := (hB.connected a).preconnected ⟨.orig u, hu⟩ ⟨.orig w, hw⟩
    exact orig_reachable_of_gadget_walk p.length hu hw p le_rfl
  · exact (hB.disjoint hne).preimage GadgetVert.orig
  · have hdisj := Set.disjoint_left.mp (hB.disjoint hadjK.ne)
    obtain ⟨x, hx, y, hy, hadj⟩ := hB.exists_adj hadjK
    have both_in_edge : ∀ d : G.Dart,
        GadgetVert.orig d.fst ∈ B a ∨ GadgetVert.orig d.snd ∈ B a →
        GadgetVert.orig d.fst ∈ B b ∨ GadgetVert.orig d.snd ∈ B b →
        ∃ u ∈ B' a, ∃ v ∈ B' b, G.Adj u v := by
      intro d ha_e hb_e
      rcases ha_e with hu_a | hv_a <;> rcases hb_e with hu_b | hv_b
      · exact (hdisj hu_a hu_b).elim
      · exact ⟨d.fst, hu_a, d.snd, hv_b, d.adj⟩
      · exact ⟨d.snd, hv_a, d.fst, hu_b, d.adj.symm⟩
      · exact (hdisj hv_a hv_b).elim
    rcases x with u | ⟨d₁, i⟩ | ⟨e₁, b₁⟩ <;> rcases y with v | ⟨d₂, j⟩ | ⟨e₂, b₂⟩
    · exact hadj.elim
    · obtain ⟨rfl, rfl⟩ := hadj
      exact both_in_edge d₂ (Or.inl hx) (hex_exit d₂ b hy (Or.inl ⟨d₂, rfl, 0, rfl⟩))
    · exact hadj.elim
    · obtain ⟨rfl, rfl⟩ := hadj
      exact both_in_edge d₁ (hex_exit d₁ a hx (Or.inl ⟨d₁, rfl, 0, rfl⟩)) (Or.inl hy)
    · obtain ⟨rfl, _⟩ := hadj
      exact both_in_edge d₁ (hex_exit d₁ a hx (Or.inl ⟨d₁, rfl, i, rfl⟩))
        (hex_exit d₁ b hy (Or.inl ⟨d₁, rfl, j, rfl⟩))
    · obtain ⟨he₂, _⟩ := hadj
      have hyI : GadgetVert.mid e₂ b₂ ∈ internalEdgeSet ⟨d₁.edge, d₁.edge_mem⟩ :=
        Or.inr ⟨b₂, congrArg (GadgetVert.mid · b₂) (Subtype.ext he₂)⟩
      exact both_in_edge d₁ (hex_exit d₁ a hx (Or.inl ⟨d₁, rfl, i, rfl⟩))
        (hex_exit d₁ b hy hyI)
    · exact hadj.elim
    · obtain ⟨he₁, _⟩ := hadj
      have hxI : GadgetVert.mid e₁ b₁ ∈ internalEdgeSet ⟨d₂.edge, d₂.edge_mem⟩ :=
        Or.inr ⟨b₁, congrArg (GadgetVert.mid · b₁) (Subtype.ext he₁)⟩
      exact both_in_edge d₂ (hex_exit d₂ a hx hxI)
        (hex_exit d₂ b hy (Or.inl ⟨d₂, rfl, j, rfl⟩))
    · exact hadj.elim

/-- Wagner planarity is preserved and reflected by `gadgetGraph`:
`(gadgetGraph G).IsWagnerPlanar ↔ G.IsWagnerPlanar` for every simple graph `G`. -/
theorem isWagnerPlanar_gadgetGraph_iff (G : SimpleGraph V) :
    (gadgetGraph G).IsWagnerPlanar ↔ G.IsWagnerPlanar := by
  refine ⟨fun h ↦ h.of_isMinor (isMinor_gadgetGraph G), fun ⟨h5, h33⟩ ↦ ⟨fun hm5 ↦ h5 ?_,
    fun hm33 ↦ h33 ?_⟩⟩
  · exact isMinor_of_isMinor_gadgetGraph not_hasTreewidthLe_two_completeGraph_fin5
      (fun S C _ hcross ↦ no_two_cut_completeGraph_fin5 S C hcross) hm5
  · exact isMinor_of_isMinor_gadgetGraph not_hasTreewidthLe_two_completeBipartiteGraph_fin3
      no_two_cut_completeBipartiteGraph_fin3 hm33

end WagnerPlanarity

end Papers.arxiv_2406_11688

