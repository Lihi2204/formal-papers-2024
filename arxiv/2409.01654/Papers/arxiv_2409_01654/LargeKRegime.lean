module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01654.EquivalenceCertificate
public import Papers.arxiv_2409_01654.ExtremalConstruction
public import Papers.arxiv_2409_01654.QuasiSunflower

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-Small Homomorphisms, Bollobás's Theorem, and the Large-$k$ Regime for `arXiv:2409.01654`

Unique $k$-colorability when all homomorphisms have small color classes, the graph case $r = 2$ and
Bollobás's clique-coloring theorem, shared vertex-link and codegree structural lemmas, and the
inductive proof in the large-$k$ regime $k \ge \frac{4r - 2}{3}$ from Xizhi Liu, Jie Ma, Tianhen
Wang, and Tianming Zhu, *Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved in Lean with
standard Lean axioms.

## Main declarations

- `isUniquelyKColorable_of_all_isSmallHom`, `isUniquelyKColorable_of_all_isSmallHom_of_k_large`
- `isUniquelyKColorable_two_of_minPosCodegree_gt`, `phiCodegree_two_eq`,
  `bollobas_hasNoIsolatedVertices`, `bollobas_unique_colorable`, `bollobas_unique_coloring`,
  `bollobas_clique_theorem`
- `card_image_le_two_of_three_mul_inter_gt`, `card_vertexNeighborhood_add_card_fiberFinset_le`,
  `sum_three_add_sdiff_eq_card`, `vertexLinkGraph_isKPartite_and_card_ge`,
  `vertexLink_neighborhood_claims_of_unique`, `exists_min_neighborhood_pair_of_three_colors`,
  `codegree_le_inter_neighborhood_add_compl`, `codegree_le_colorClass_inter_add_compl`
- `isUniquelyKColorable_of_k_large`, `k_large_induction_claim`, `k_large_small_part_claim`,
  `k_large_large_part_claim`

## Source correspondence

- `main.tex`:
  - Lines `181–198`, `644–647` (`\label{THM:Bollobas-clique}` and $r = 2$ remark):
    `isUniquelyKColorable_two_of_minPosCodegree_gt`, `phiCodegree_two_eq`,
    `bollobas_hasNoIsolatedVertices`, `bollobas_unique_colorable`, `bollobas_unique_coloring`,
    `bollobas_clique_theorem`.
  - Lines `638–642`: `isUniquelyKColorable_of_all_isSmallHom`,
    `isUniquelyKColorable_of_all_isSmallHom_of_k_large`.
  - Lines `656–1084`: `isUniquelyKColorable_of_k_large`,
    `k_large_induction_claim`, `k_large_small_part_claim`, `k_large_large_part_claim`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Unique $k$-colorability when all homomorphisms have small color classes -/

section AllSmallHomomorphisms

/-- Under the standing codegree threshold bound, if every homomorphism in
$\mathrm{Hom}(\mathcal{H}, K_k^r)$ has only small color classes, then $\mathcal{H}$ is uniquely
$k$-colorable. -/
theorem isUniquelyKColorable_of_all_isSmallHom {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hall : ∀ ψ : V → Fin k, H.IsHom (complete r (Fin k)) ψ → IsSmallHom k ψ) :
    IsUniquelyKColorable k H :=
  isUniquelyKColorable_iff.mpr ⟨hcol, fun _ _ hψ₁ hψ₂ ↦
    homEquiv_of_card_image_fiber_le_two hr hrk hkV hno hdeg hψ₂ hψ₁
      (card_image_fiber_le_two_of_all_isSmallHom hr hrk hno hdeg hall hψ₂ hψ₁)⟩

/-- Large-$k$ specialization ($k \ge \frac{4r - 2}{3}$) when all homomorphisms have small color
classes. -/
theorem isUniquelyKColorable_of_all_isSmallHom_of_k_large {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hcol : H.IsKPartite k)
    (hno : HasNoIsolatedVertices H) (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) *
      (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hall : ∀ ψ : V → Fin k, H.IsHom (complete r (Fin k)) ψ → IsSmallHom k ψ) :
    IsUniquelyKColorable k H := by
  rw [← mainCodegreeThresholdVal_eq_right (by omega) hregime] at hdeg
  exact isUniquelyKColorable_of_all_isSmallHom hr hrk hkV hcol hno hdeg hall

end AllSmallHomomorphisms

/-! ### 2. Graph case $r = 2$ and Bollobás's unique $k$-colorability theorem -/

section BollobasGraphTheorem

/-- Every isolated-vertex-free $k$-colorable $2$-graph on $n \ge k \ge 2$ vertices with
$\delta_1^+(\mathcal{H}) > \frac{3k - 5}{3k - 2} n$ is uniquely $k$-colorable. -/
theorem isUniquelyKColorable_two_of_minPosCodegree_gt {k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph 2 V} (hk : 2 ≤ k) (hkV : k ≤ Fintype.card V)
    (hcol : H.IsKPartite k) (hno : HasNoIsolatedVertices H) (hdeg : (3 * (k : ℝ) - 5) /
      (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) :
    IsUniquelyKColorable k H := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg_r : (3 * (k : ℝ) - 3 * ((2 : ℕ) : ℝ) + 1) / (3 * (k : ℝ) - 2) *
      (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ) := by convert hdeg using 3; push_cast; ring
  refine isUniquelyKColorable_of_all_isSmallHom le_rfl hk hkV hcol hno
    (by rwa [mainCodegreeThresholdVal_two hk]) fun ψ hψ ↦ ?_
  have hle := prelim_A_card_largeColors_le_of_lt le_rfl hk hno.edges_nonempty hdeg_r hψ
  exact isSmallHom_iff_largeColors_eq_empty.mpr (card_eq_zero.mp (by omega))

/-- Exact evaluation $\Phi_{k,2} = \frac{3k - 5}{3k - 2}$ for every $k \ge 2$. -/
theorem phiCodegree_two_eq {k : ℕ} (hk : 2 ≤ k) :
    phiCodegree k 2 = (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) := by
  refine le_antisymm ((isLeast_phiCodegree le_rfl hk).2 ?_) ?_
  · rw [mem_codegreeThresholdSet_iff]; intro n hkn H hcol hno hlt
    exact isUniquelyKColorable_two_of_minPosCodegree_gt hk
      (by simpa using hkn) hcol hno (by simpa using hlt)
  · convert div_three_k_sub_two_le_phiCodegree le_rfl hk using 2; push_cast; ring

private lemma isHom_toUniformHypergraph_of_coloring {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (c : G.Coloring (Fin k)) :
    G.toUniformHypergraph.IsHom (complete 2 (Fin k)) c := by
  rw [isHom_complete_right_iff]; intro e he u hu v hv hEq; by_contra huv
  rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff] at he; exact c.valid (he.1 hu hv huv) hEq

/-- Any finite graph $G$ on $n \ge k \ge 2$ vertices with $\delta(G) > \frac{3k - 5}{3k - 2} n$ has
no isolated vertices in `G.toUniformHypergraph`. -/
theorem bollobas_hasNoIsolatedVertices {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 2 ≤ k) (hkV : k ≤ Fintype.card V)
    (hdeg : (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) < (G.minDegree : ℝ)) :
    HasNoIsolatedVertices G.toUniformHypergraph := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin_pos : 0 < G.minDegree := by
    exact_mod_cast (mul_pos (div_pos (by linarith) (by linarith)) hn_pos).trans hdeg
  rw [hasNoIsolatedVertices_iff_exists_mem_edges]; intro v
  obtain ⟨u, hu⟩ := card_pos.mp (G.card_neighborFinset_eq_degree v ▸
    hmin_pos.trans_le (G.minDegree_le_degree v))
  exact ⟨{v, u}, SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr
    ((SimpleGraph.mem_neighborFinset G v u).mp hu), mem_insert_self v {u}⟩

/-- Bollobás's unique $k$-colorability theorem on `G.toUniformHypergraph` ($n \ge k \ge 2$,
$\delta(G) > \frac{3k - 5}{3k - 2} n$, with no isolated-vertex hypothesis needed). -/
theorem bollobas_unique_colorable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 2 ≤ k) (hkV : k ≤ Fintype.card V)
    (hcol : G.Colorable k)
    (hdeg : (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) < (G.minDegree : ℝ)) :
    IsUniquelyKColorable k G.toUniformHypergraph := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hno := bollobas_hasNoIsolatedVertices G hk hkV hdeg; obtain ⟨c⟩ := hcol
  rw [← minPosCodegree_toUniformHypergraph_eq_minDegree G hno] at hdeg
  exact isUniquelyKColorable_two_of_minPosCodegree_gt hk hkV
    (isKPartite_iff.mpr ⟨c, isHom_toUniformHypergraph_of_coloring c⟩) hno hdeg

/-- Graph-coloring formulation of Bollobás's theorem: any two proper $k$-colorings of $G$ differ by
a permutation of $\mathrm{Fin}\,k$. -/
theorem bollobas_unique_coloring {k : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hk : 2 ≤ k) (hkV : k ≤ Fintype.card V)
    (hdeg : (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) < (G.minDegree : ℝ))
    (c₁ c₂ : G.Coloring (Fin k)) : ∃ σ : Equiv.Perm (Fin k), ∀ v : V, c₂ v = σ (c₁ v) := by
  classical
  have huniq := bollobas_unique_colorable G hk hkV ⟨c₁⟩ hdeg
  exact homEquiv_complete_iff_exists_perm.mp ((isUniquelyKColorable_iff.mp huniq).2 c₁ c₂
    (isHom_toUniformHypergraph_of_coloring c₁) (isHom_toUniformHypergraph_of_coloring c₂))

/-- Bollobás's minimum-degree theorem for uniquely $k$-colorable graphs, combining unique
$k$-colorability above $\frac{3k - 5}{3k - 2} n$ with optimality of $\frac{3k - 5}{3k - 2}$. -/
theorem bollobas_clique_theorem {k : ℕ} (hk : 2 ≤ k) :
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      k ≤ Fintype.card V → G.Colorable k →
        (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) < (G.minDegree : ℝ) →
        IsUniquelyKColorable k G.toUniformHypergraph ∧
          ∀ c₁ c₂ : G.Coloring (Fin k), ∃ σ : Equiv.Perm (Fin k), ∀ v : V, c₂ v = σ (c₁ v)) ∧
      (∀ {c : ℝ}, c < (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) → ∀ m : ℕ, 1 ≤ m →
        ∃ (G : SimpleGraph (Fin ((3 * k - 2) * m))) (_ : DecidableRel G.Adj),
          k ≤ (3 * k - 2) * m ∧ G.Colorable k ∧ G.toUniformHypergraph.IsKPartite k ∧
          HasNoIsolatedVertices G.toUniformHypergraph ∧
          c * (((3 * k - 2) * m : ℕ) : ℝ) < (G.minDegree : ℝ) ∧
          ¬ IsUniquelyKColorable k G.toUniformHypergraph) :=
  ⟨fun G _ hkV hcol hdeg ↦ ⟨bollobas_unique_colorable G hk hkV hcol hdeg,
    bollobas_unique_coloring G hk hkV hdeg⟩, fun hc m hm ↦ bollobas_threshold_optimal hk hc m hm⟩

end BollobasGraphTheorem

/-! ### 3. Shared vertex-link and codegree structural lemmas -/

section SharedRegimeHelpers

/-- If $|S| < 3 \cdot |[v]_\vartheta \cap S|$ for every $v \in S$, then $|\vartheta(S)| \le 2$. -/
theorem card_image_le_two_of_three_mul_inter_gt {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] {S : Finset V} {ϑ : V → W}
    (hgt : ∀ v ∈ S, #S < 3 * #(colorClass ϑ v ∩ S)) : #(S.image ϑ) ≤ 2 := by
  by_contra hlt
  obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq (s := S.image ϑ) (n := 3) (by omega)
  obtain ⟨c₁, c₂, c₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hT_card
  obtain ⟨v₁, hv₁S, hv₁⟩ := mem_image.mp (hT_sub (mem_insert_self c₁ {c₂, c₃}))
  obtain ⟨v₂, hv₂S, hv₂⟩ := mem_image.mp (hT_sub (mem_insert_of_mem (mem_insert_self c₂ {c₃})))
  obtain ⟨v₃, hv₃S, hv₃⟩ := mem_image.mp
    (hT_sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c₃))))
  have hdisj : ∀ {u w : V}, ϑ u ≠ ϑ w → Disjoint (colorClass ϑ u ∩ S) (colorClass ϑ w ∩ S) :=
    fun hne ↦ Finset.disjoint_left.mpr fun z hzu hzw ↦ hne
      ((mem_colorClass_iff.mp (mem_inter.mp hzu).1).symm.trans
        (mem_colorClass_iff.mp (mem_inter.mp hzw).1))
  have hsum_le : #(colorClass ϑ v₁ ∩ S) + #(colorClass ϑ v₂ ∩ S) + #(colorClass ϑ v₃ ∩ S) ≤ #S := by
    rw [← card_union_of_disjoint (hdisj (hv₁.trans_ne (h12.trans_eq hv₂.symm))),
      ← card_union_of_disjoint (disjoint_union_left.mpr
        ⟨hdisj (hv₁.trans_ne (h13.trans_eq hv₃.symm)),
         hdisj (hv₂.trans_ne (h23.trans_eq hv₃.symm))⟩)]
    exact card_le_card (union_subset
      (union_subset inter_subset_right inter_subset_right) inter_subset_right)
  have := hgt v₁ hv₁S; have := hgt v₂ hv₂S; have := hgt v₃ hv₃S; omega

private lemma ne_color_of_mem_neighborhood {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {ψ : V → Fin k} (hψ : H.IsHom (complete r (Fin k)) ψ)
    {v u : V} (hu : u ∈ H.neighborhood {v}) : ψ u ≠ ψ v := by
  rcases mem_neighborhood_singleton_iff.mp hu with ⟨huv, E, hEH, huvE⟩
  exact fun hEq ↦ huv (hψ.injOn hEH (huvE (mem_insert_self u {v}))
    (huvE (mem_insert_of_mem (mem_singleton_self v))) hEq)

/-- Disjointness bound $|N_{\mathcal{H}}(v)| + |\varphi^{-1}(i)| \le |V|$ for $v \in
\varphi^{-1}(i)$. -/
theorem card_vertexNeighborhood_add_card_fiberFinset_le {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} {φ : V → Fin k}
    (hφ : H.IsHom (complete r (Fin k)) φ) {i : Fin k} {v : V} (hv : v ∈ fiberFinset φ i) :
    #(H.neighborhood {v}) + #(fiberFinset φ i) ≤ Fintype.card V := by
  have hdisj : Disjoint (H.neighborhood {v}) (fiberFinset φ i) :=
    Finset.disjoint_left.mpr fun u huN hu_i ↦ ne_color_of_mem_neighborhood hφ huN
      ((mem_fiberFinset_iff.mp hu_i).trans (mem_fiberFinset_iff.mp hv).symm)
  rw [← card_union_of_disjoint hdisj]; exact (card_le_univ _).trans_eq card_univ

/-- Partition of $|V|$ across $\varphi^{-1}(i)$, $\varphi^{-1}(i_\ast) \cup \varphi^{-1}(j_\ast)$,
$A \subseteq \{i, i_\ast, j_\ast\}^c$, and $\{i, i_\ast, j_\ast\}^c \setminus A$. -/
theorem sum_three_add_sdiff_eq_card {k : ℕ} {V : Type*} [Fintype V] (φ : V → Fin k)
    {i i_star j_star : Fin k} (hi_ne : i_star ≠ i) (hj_ne : j_star ≠ i) (hij_ne : i_star ≠ j_star)
    {A : Finset (Fin k)} (hA : A ⊆ ({i, i_star, j_star} : Finset (Fin k))ᶜ) :
    (#(fiberFinset φ i) + (#(fiberFinset φ i_star) + #(fiberFinset φ j_star))) +
      (∑ j ∈ A, #(fiberFinset φ j) +
        ∑ j ∈ ({i, i_star, j_star} : Finset (Fin k))ᶜ \ A, #(fiberFinset φ j)) =
      Fintype.card V := by
  have hP₃ : #(fiberFinset φ i) + (#(fiberFinset φ i_star) + #(fiberFinset φ j_star)) =
      ∑ j ∈ ({i, i_star, j_star} : Finset (Fin k)), #(fiberFinset φ j) := by
    rw [sum_insert (by simp [hi_ne.symm, hj_ne.symm]), sum_pair hij_ne]
  rw [hP₃, add_comm (∑ j ∈ A, _), sum_sdiff hA, sum_add_sum_compl,
    ← card_filter_mem_eq_sum_card_fiberFinset, filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]

private noncomputable def subtypeComplEquivFin {k : ℕ} (c₀ : Fin k) :
    {c : Fin k // c ≠ c₀} ≃ Fin (k - 1) :=
  Fintype.equivFinOfCardEq
    (by simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])

private noncomputable def linkInducedColoring {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {ψ : V → Fin k} (hψ : H.IsHom (complete r (Fin k)) ψ) (v : V) :
    H.neighborhood {v} → Fin (k - 1) :=
  fun u ↦ subtypeComplEquivFin (ψ v) ⟨ψ u.1, ne_color_of_mem_neighborhood hψ u.2⟩

private lemma isHom_linkInducedColoring {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {ψ : V → Fin k} (hψ : H.IsHom (complete r (Fin k)) ψ) (v : V) :
    (vertexLinkGraph H v).IsHom (complete (r - 1) (Fin (k - 1))) (linkInducedColoring hψ v) := by
  rw [isHom_complete_right_iff]; intro f hf u₁ hu₁ u₂ hu₂ hEq
  rcases mem_vertexLinkGraph_edges_iff.mp hf with ⟨_, hfH⟩
  exact Subtype.ext <| hψ.injOn hfH (mem_insert_of_mem (mem_map.mpr ⟨u₁, hu₁, rfl⟩))
    (mem_insert_of_mem (mem_map.mpr ⟨u₂, hu₂, rfl⟩))
    (Subtype.ext_iff.mp ((subtypeComplEquivFin (ψ v)).injective hEq))

private lemma mem_neighborhood_singleton_of_mem_edge {r : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph r V} {E : Finset V} (hE : E ∈ H.edges) {u v : V}
    (hu : u ∈ E) (hv : v ∈ E) (huv : u ≠ v) : u ∈ H.neighborhood {v} :=
  mem_neighborhood_singleton_iff.mpr ⟨huv, E, hE,
    fun _ hz ↦ (mem_insert.mp hz).elim (fun h ↦ h.symm ▸ hu) (fun h ↦ mem_singleton.mp h ▸ hv)⟩

private lemma nonempty_neighborhood_singleton_of_degree_pos {r : ℕ} {V : Type*}
    [DecidableEq V] {H : UniformHypergraph r V} {v : V} (hr : 2 ≤ r) (hdeg_v : 0 < H.degree v) :
    Nonempty (H.neighborhood {v}) := by
  obtain ⟨E, hE_inc⟩ := card_pos.mp (degree_def H v ▸ hdeg_v)
  obtain ⟨hEH, hvE⟩ := mem_incEdges_iff.mp hE_inc
  obtain ⟨w, hw⟩ := card_pos.mp
    (by rw [card_erase_of_mem hvE, H.edge_card E hEH]; omega : 0 < #(E.erase v))
  exact ⟨⟨w, mem_neighborhood_singleton_of_mem_edge hEH (mem_erase.mp hw).2 hvE
    (mem_erase.mp hw).1⟩⟩

/-- Positive-degree link $(k - 1)$-partiteness and $|N_{\mathcal{H}}(v)| \ge k - 1$ under the
large-$k$ codegree bound on $L_{\mathcal{H}}(v)$. -/
theorem vertexLinkGraph_isKPartite_and_card_ge {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hφ : H.IsHom (complete r (Fin k)) φ) {v : V} (hdeg_v : 0 < H.degree v)
    (hcodeg_L : (3 * ((k - 1 : ℕ) : ℝ) - 3 * ((r - 1 : ℕ) : ℝ) + 1) /
      (3 * ((k - 1 : ℕ) : ℝ) - 2) * (#(H.neighborhood {v}) : ℝ) <
        ((vertexLinkGraph H v).minPosCodegree : ℝ)) :
    (vertexLinkGraph H v).IsKPartite (k - 1) ∧
      k - 1 ≤ Fintype.card (H.neighborhood {v}) := by
  have : Nonempty (H.neighborhood {v}) :=
    nonempty_neighborhood_singleton_of_degree_pos (by omega) hdeg_v
  have hφ_L := isHom_linkInducedColoring hφ v
  have hsurj := prelim_A_surjective_of_lt (by omega) (by omega)
    (vertexLinkGraph_hasNoIsolatedVertices H v).edges_nonempty
    (by rwa [Fintype.card_coe]) hφ_L
  exact ⟨isKPartite_iff.mpr ⟨_, hφ_L⟩, by simpa using Fintype.card_le_of_surjective _ hsurj⟩

/-- Induced slices $N_{\mathcal{H}}(v) \cap \varphi^{-1}(j)$ ($j \ne i = \varphi(v)$) have pairwise
distinct singleton $\vartheta$-images avoiding $\vartheta(v)$ when $L_{\mathcal{H}}(v)$ is uniquely
$(k - 1)$-colorable. -/
theorem vertexLink_neighborhood_claims_of_unique {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ) {i : Fin k} {v : V}
    (hv : v ∈ fiberFinset φ i) (hdeg_v : 0 < H.degree v)
    (hcodeg_L : (3 * ((k - 1 : ℕ) : ℝ) - 3 * ((r - 1 : ℕ) : ℝ) + 1) /
      (3 * ((k - 1 : ℕ) : ℝ) - 2) * (#(H.neighborhood {v}) : ℝ) <
        ((vertexLinkGraph H v).minPosCodegree : ℝ))
    (huniq_L : IsUniquelyKColorable (k - 1) (vertexLinkGraph H v)) :
    (∀ j ∈ univ.erase i, #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1) ∧
      (∀ j ∈ univ.erase i, ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) ∧
      (∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
        (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
          (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) := by
  have : Nonempty (H.neighborhood {v}) :=
    nonempty_neighborhood_singleton_of_degree_pos (by omega) hdeg_v
  have hφ_L := isHom_linkInducedColoring hφ v; have hϑ_L := isHom_linkInducedColoring hϑ v
  have hsurj_φ := prelim_A_surjective_of_lt (by omega) (by omega)
    (vertexLinkGraph_hasNoIsolatedVertices H v).edges_nonempty
    (by rwa [Fintype.card_coe]) hφ_L
  obtain ⟨σ, hσ⟩ := homEquiv_complete_iff_exists_perm.mp
    ((isUniquelyKColorable_iff.mp huniq_L).2 _ _ hφ_L hϑ_L)
  have hφv : φ v = i := mem_fiberFinset_iff.mp hv
  let g : {j : Fin k // j ≠ i} ≃ {c : Fin k // c ≠ ϑ v} :=
    ((Equiv.subtypeEquivRight fun c ↦ by rw [hφv]).trans (subtypeComplEquivFin (φ v))).trans
      (σ.trans (subtypeComplEquivFin (ϑ v)).symm)
  have hval_u : ∀ (u : H.neighborhood {v}) (j : Fin k) (hj : j ≠ i), φ u.1 = j →
      ϑ u.1 = (g ⟨j, hj⟩).1 := fun u j hj hu_φ ↦ by
    have hval := congrArg (subtypeComplEquivFin (ϑ v)).symm (hσ u)
    simp only [linkInducedColoring, Equiv.symm_apply_apply] at hval
    have hval1 := congrArg Subtype.val hval
    have hsub : (⟨φ u.1, ne_color_of_mem_neighborhood hφ u.2⟩ :
        {c : Fin k // c ≠ φ v}) = ⟨j, hφv.symm ▸ hj⟩ := Subtype.ext hu_φ
    rwa [hsub] at hval1
  have himg_eq : ∀ (j : Fin k) (hj : j ≠ i),
      (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ = {(g ⟨j, hj⟩).1} := fun j hj ↦ by
    obtain ⟨u₀, hu₀⟩ := hsurj_φ (subtypeComplEquivFin (φ v) ⟨j, hφv.symm ▸ hj⟩)
    have hu₀_φ : φ u₀.1 = j := Subtype.ext_iff.mp ((subtypeComplEquivFin (φ v)).injective hu₀)
    ext c; simp only [mem_image, mem_inter, mem_fiberFinset_iff, mem_singleton]
    exact ⟨fun ⟨w, ⟨hwN, hw_φ⟩, hc⟩ ↦ hc ▸ hval_u ⟨w, hwN⟩ j hj hw_φ,
      fun hc ↦ ⟨u₀.1, ⟨u₀.2, hu₀_φ⟩, hc ▸ hval_u u₀ j hj hu₀_φ⟩⟩
  refine ⟨fun j hj ↦ by rw [himg_eq j (mem_erase.mp hj).1, card_singleton],
    fun j hj ↦ by
      rw [himg_eq j (mem_erase.mp hj).1, mem_singleton]; exact (g ⟨j, (mem_erase.mp hj).1⟩).2.symm,
    fun j₁ hj₁ j₂ hj₂ hne hEq ↦ hne ?_⟩
  rw [himg_eq j₁ (mem_erase.mp hj₁).1, himg_eq j₂ (mem_erase.mp hj₂).1, singleton_inj] at hEq
  exact congrArg Subtype.val (g.injective (Subtype.ext hEq))

/-- Existence of distinct colors $i_\ast, j_\ast \ne i$, $v_\ell \in \varphi^{-1}(i)$, and
$m \in \{i_\ast, j_\ast\}$ with $4|\varphi^{-1}(m) \cap N_{\mathcal{H}}(v_\ell)| \le
|\varphi^{-1}(i_\ast)| + |\varphi^{-1}(j_\ast)|$ when $|\vartheta(\varphi^{-1}(i))| \ge 3$. -/
theorem exists_min_neighborhood_pair_of_three_colors {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} {φ ϑ : V → Fin k} {i : Fin k}
    (h3 : 3 ≤ #((fiberFinset φ i).image ϑ))
    (h1 : ∀ v ∈ fiberFinset φ i, ∀ j ∈ univ.erase i,
      #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1)
    (h2 : ∀ v ∈ fiberFinset φ i, ∀ j ∈ univ.erase i,
      ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ)
    (h3_inj : ∀ v ∈ fiberFinset φ i, ∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
      (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
        (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) :
    ∃ i_star j_star : Fin k, i_star ≠ i ∧ j_star ≠ i ∧ i_star ≠ j_star ∧
      ∃ v_ell ∈ fiberFinset φ i, ∃ m ∈ ({i_star, j_star} : Finset (Fin k)),
        4 * #(fiberFinset φ m ∩ H.neighborhood {v_ell}) ≤
          #(fiberFinset φ i_star) + #(fiberFinset φ j_star) := by
  obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq h3
  obtain ⟨c₁, c₂, c₃, h12, h13, h23, rfl⟩ := card_eq_three.mp hT_card
  obtain ⟨v₁, hv₁, hv₁_eq⟩ := mem_image.mp (hT_sub (mem_insert_self c₁ {c₂, c₃}))
  obtain ⟨v₂, hv₂, hv₂_eq⟩ := mem_image.mp (hT_sub (mem_insert_of_mem (mem_insert_self c₂ {c₃})))
  obtain ⟨v₃, hv₃, hv₃_eq⟩ := mem_image.mp
    (hT_sub (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c₃))))
  have hsing : ∀ j : {j : Fin k // j ≠ i}, ∃ c : {c : Fin k // c ≠ ϑ v₁},
      (H.neighborhood {v₁} ∩ fiberFinset φ j.1).image ϑ = {c.1} := fun j ↦ by
    have hj_er : j.1 ∈ univ.erase i := mem_erase.mpr ⟨j.2, mem_univ _⟩
    obtain ⟨c, hc⟩ := card_eq_one.mp (h1 v₁ hv₁ j.1 hj_er)
    exact ⟨⟨c, fun hEq ↦ h2 v₁ hv₁ j.1 hj_er (hc ▸ mem_singleton.mpr hEq.symm)⟩, hc⟩
  choose F hF using hsing
  have hF_inj : Function.Injective F := fun j₁ j₂ hEq ↦ Subtype.ext <| by
    by_contra hne
    exact h3_inj v₁ hv₁ j₁.1 (mem_erase.mpr ⟨j₁.2, mem_univ _⟩)
      j₂.1 (mem_erase.mpr ⟨j₂.2, mem_univ _⟩) hne (by rw [hF j₁, hF j₂, congrArg Subtype.val hEq])
  have hF_surj := ((Fintype.bijective_iff_injective_and_card F).mpr ⟨hF_inj,
    by simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]⟩).2
  obtain ⟨i_s, hi_s⟩ := hF_surj ⟨ϑ v₂, fun h ↦ h12 (hv₁_eq.symm.trans h.symm |>.trans hv₂_eq)⟩
  obtain ⟨j_s, hj_s⟩ := hF_surj ⟨ϑ v₃, fun h ↦ h13 (hv₁_eq.symm.trans h.symm |>.trans hv₃_eq)⟩
  have hi_val := congrArg Subtype.val hi_s; have hj_val := congrArg Subtype.val hj_s
  have hij_ne : i_s.1 ≠ j_s.1 := fun hEq ↦ h23 <| by
    have hF_eq : (F i_s).1 = (F j_s).1 := congrArg (fun x ↦ (F x).1) (Subtype.ext hEq)
    rw [hi_val, hj_val] at hF_eq; exact hv₂_eq.symm.trans hF_eq |>.trans hv₃_eq
  have hpair_le : ∀ (s : {j : Fin k // j ≠ i}) {vb : V}, vb ∈ fiberFinset φ i → (F s).1 = ϑ vb →
      #(fiberFinset φ s.1 ∩ H.neighborhood {v₁}) +
        #(fiberFinset φ s.1 ∩ H.neighborhood {vb}) ≤ #(fiberFinset φ s.1) :=
    fun s vb hvb hs ↦ by
      have hdisj : Disjoint (fiberFinset φ s.1 ∩ H.neighborhood {v₁})
          (fiberFinset φ s.1 ∩ H.neighborhood {vb}) :=
        Finset.disjoint_left.mpr fun w hw₁ hwb ↦ by
          have hw₁_img : ϑ w ∈ (H.neighborhood {v₁} ∩ fiberFinset φ s.1).image ϑ :=
            mem_image_of_mem ϑ (mem_inter.mpr (mem_inter.mp hw₁).symm)
          rw [hF s, hs, mem_singleton] at hw₁_img
          exact h2 vb hvb s.1 (mem_erase.mpr ⟨s.2, mem_univ _⟩)
            (hw₁_img ▸ mem_image_of_mem ϑ (mem_inter.mpr (mem_inter.mp hwb).symm))
      exact (card_union_of_disjoint hdisj).symm.trans_le
        (card_le_card (union_subset inter_subset_left inter_subset_left))
  have hsum_i := hpair_le i_s hv₂ hi_val; have hsum_j := hpair_le j_s hv₃ hj_val
  refine ⟨i_s.1, j_s.1, i_s.2, j_s.2, hij_ne, ?_⟩
  by_cases h1i : 4 * #(fiberFinset φ i_s.1 ∩ H.neighborhood {v₁}) ≤
      #(fiberFinset φ i_s.1) + #(fiberFinset φ j_s.1)
  · exact ⟨v₁, hv₁, i_s.1, mem_insert_self _ _, h1i⟩
  · by_cases h2i : 4 * #(fiberFinset φ i_s.1 ∩ H.neighborhood {v₂}) ≤
        #(fiberFinset φ i_s.1) + #(fiberFinset φ j_s.1)
    · exact ⟨v₂, hv₂, i_s.1, mem_insert_self _ _, h2i⟩
    · by_cases h1j : 4 * #(fiberFinset φ j_s.1 ∩ H.neighborhood {v₁}) ≤
          #(fiberFinset φ i_s.1) + #(fiberFinset φ j_s.1)
      · exact ⟨v₁, hv₁, j_s.1, mem_insert_of_mem (mem_singleton_self _), h1j⟩
      · exact ⟨v₃, hv₃, j_s.1, mem_insert_of_mem (mem_singleton_self _), by omega⟩

private lemma mem_compl_image_of_codegree_erase {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r)
    (hφ : H.IsHom (complete r (Fin k)) φ) {e : Finset V} (he : e ∈ H.edges) {x w : V}
    (hx : x ∈ e) (hw : w ∈ H.neighborhood (e.erase x)) (hne : φ w ≠ φ x) :
    φ w ∈ (e.image φ)ᶜ := by
  have hw_not_er : w ∉ e.erase x := fun hm ↦ H.notMem_neighborhood_self hm hw
  have hw_edge : insert w (e.erase x) ∈ H.edges := (mem_neighborhood_iff_insert_edges (by omega)
    (by rw [card_erase_of_mem hx, H.edge_card e he])).mp hw
  refine mem_compl.mpr fun hmem ↦ ?_
  obtain ⟨y, hy_e, hy_eq⟩ := mem_image.mp hmem
  by_cases hyx : y = x
  · exact hne (hy_eq.symm.trans (congrArg φ hyx))
  · exact hw_not_er ((hφ.injOn hw_edge (mem_insert_self w _)
      (mem_insert_of_mem (mem_erase.mpr ⟨hyx, hy_e⟩)) hy_eq.symm) ▸ mem_erase.mpr ⟨hyx, hy_e⟩)

/-- Codegree upper bound $\delta_{r-1}^+(\mathcal{H}) \le |\varphi^{-1}(m) \cap N_{\mathcal{H}}(v)|
+ \sum_{j \in \overline{\varphi(e)}} |\varphi^{-1}(j)|$ around $e \setminus \{u\}$. -/
theorem codegree_le_inter_neighborhood_add_compl {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r) (hφ : H.IsHom (complete r (Fin k)) φ)
    {e : Finset V} (he : e ∈ H.edges) {v u : V} (hv : v ∈ e) (hu : u ∈ e) (huv : u ≠ v)
    {m : Fin k} (hu_φ : φ u = m) :
    u ∈ fiberFinset φ m ∩ H.neighborhood {v} ∧ H.minPosCodegree ≤
      #(fiberFinset φ m ∩ H.neighborhood {v}) + ∑ j ∈ (e.image φ)ᶜ, #(fiberFinset φ j) := by
  have hv_er : v ∈ e.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have hsub : H.neighborhood (e.erase u) ⊆
      (fiberFinset φ m ∩ H.neighborhood {v}) ∪ univ.filter (fun w ↦ φ w ∈ (e.image φ)ᶜ) := by
    intro w hw
    have hw_not_er : w ∉ e.erase u := fun hm ↦ H.notMem_neighborhood_self hm hw
    have hw_edge : insert w (e.erase u) ∈ H.edges := (mem_neighborhood_iff_insert_edges (by omega)
      (by rw [card_erase_of_mem hu, H.edge_card e he])).mp hw
    by_cases hφw : φ w = m
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_fiberFinset_iff.mpr hφw,
        mem_neighborhood_singleton_of_mem_edge hw_edge
          (mem_insert_self w _) (mem_insert_of_mem hv_er) fun hEq ↦ hw_not_er (hEq ▸ hv_er)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ w,
        mem_compl_image_of_codegree_erase hr hφ he hu hw (hu_φ.symm ▸ hφw)⟩)
  exact ⟨mem_inter.mpr ⟨mem_fiberFinset_iff.mpr hu_φ,
      mem_neighborhood_singleton_of_mem_edge he hu hv huv⟩,
    (minPosCodegree_le_card_neighborhood (by omega)
      (UniformHypergraph.erase_mem_shadow he hu)).trans ((card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left
          (card_filter_mem_eq_sum_card_fiberFinset φ _).le _)))⟩

/-- Codegree upper bound $\delta_{r-1}^+(\mathcal{H}) \le |[v]_\vartheta \cap \varphi^{-1}(i)| +
\sum_{j \in \overline{\varphi(e)}} |\varphi^{-1}(j)|$ around $e \setminus \{v\}$. -/
theorem codegree_le_colorClass_inter_add_compl {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hφ : H.IsHom (complete r (Fin k)) φ)
    {e : Finset V} (he : e ∈ H.edges) {i : Fin k} {v u : V} (hv_φ : v ∈ fiberFinset φ i)
    (hv : v ∈ e) (hu : u ∈ e) (huv : u ≠ v)
    (hsing : #((H.neighborhood {u} ∩ fiberFinset φ i).image ϑ) = 1) :
    H.minPosCodegree ≤
      #(colorClass ϑ v ∩ fiberFinset φ i) + ∑ j ∈ (e.image φ)ᶜ, #(fiberFinset φ j) := by
  have hu_er : u ∈ e.erase v := mem_erase.mpr ⟨huv, hu⟩
  obtain ⟨c₀, hc₀⟩ := card_eq_one.mp hsing
  have hv_c₀ : ϑ v = c₀ := mem_singleton.mp <| hc₀ ▸ mem_image_of_mem ϑ
    (mem_inter.mpr ⟨mem_neighborhood_singleton_of_mem_edge he hv hu huv.symm, hv_φ⟩)
  have hsub : H.neighborhood (e.erase v) ⊆
      (colorClass ϑ v ∩ fiberFinset φ i) ∪ univ.filter (fun w ↦ φ w ∈ (e.image φ)ᶜ) := by
    intro w hw
    have hw_not_er : w ∉ e.erase v := fun hm ↦ H.notMem_neighborhood_self hm hw
    have hw_edge : insert w (e.erase v) ∈ H.edges := (mem_neighborhood_iff_insert_edges (by omega)
      (by rw [card_erase_of_mem hv, H.edge_card e he])).mp hw
    by_cases hw_i : φ w = i
    · have hw_c₀ : ϑ w = c₀ := mem_singleton.mp <| hc₀ ▸ mem_image_of_mem ϑ
        (mem_inter.mpr ⟨mem_neighborhood_singleton_of_mem_edge hw_edge
          (mem_insert_self w _) (mem_insert_of_mem hu_er) (fun hEq ↦ hw_not_er (hEq ▸ hu_er)),
          mem_fiberFinset_iff.mpr hw_i⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨mem_colorClass_iff.mpr (hw_c₀.trans hv_c₀.symm),
        mem_fiberFinset_iff.mpr hw_i⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ w, mem_compl_image_of_codegree_erase hr hφ
        he hv hw ((mem_fiberFinset_iff.mp hv_φ).symm ▸ hw_i)⟩)
  exact (minPosCodegree_le_card_neighborhood (by omega)
    (UniformHypergraph.erase_mem_shadow he hv)).trans ((card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left
        (card_filter_mem_eq_sum_card_fiberFinset φ _).le _)))

end SharedRegimeHelpers

/-! ### 4. Inductive proof of unique $k$-colorability in the large-$k$ regime -/

section LargeKRegimeProof

private lemma k_large_link_codegree_gt {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    {i : Fin k} (hi : i ∈ largeColors k φ) {v : V} (hv : v ∈ fiberFinset φ i) :
    (3 * ((k - 1 : ℕ) : ℝ) - 3 * ((r - 1 : ℕ) : ℝ) + 1) / (3 * ((k - 1 : ℕ) : ℝ) - 2) *
        (#(H.neighborhood {v}) : ℝ) < ((vertexLinkGraph H v).minPosCodegree : ℝ) := by
  have hN_add : (#(H.neighborhood {v}) : ℝ) + (#(fiberFinset φ i) : ℝ) ≤ (Fintype.card V : ℝ) :=
    by exact_mod_cast card_vertexNeighborhood_add_card_fiberFinset_le hφ hv
  have hi_large := isLargeSet_iff.mp (mem_largeColors_iff.mp hi)
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have hrk' : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hden2 : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hden5 : (0 : ℝ) < 3 * (k : ℝ) - 5 := by linarith
  have hN_le : (#(H.neighborhood {v}) : ℝ) ≤
      (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
    have hsub : (Fintype.card V : ℝ) - 3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) =
        (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
      field_simp [hden2.ne']; ring
    linarith
  have hcoef_eq : (3 * ((k - 1 : ℕ) : ℝ) - 3 * ((r - 1 : ℕ) : ℝ) + 1) /
      (3 * ((k - 1 : ℕ) : ℝ) - 2) = (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 5) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
  have hlink_ge : (H.minPosCodegree : ℝ) ≤ ((vertexLinkGraph H v).minPosCodegree : ℝ) := by
    exact_mod_cast minPosCodegree_le_vertexLinkGraph H v hr (hasNoIsolatedVertices_iff.mp hno v)
  have hmul_le := mul_le_mul_of_nonneg_left hN_le
    (div_nonneg (by linarith : 0 ≤ 3 * (k : ℝ) - 3 * r + 1) hden5.le)
  have hcancel : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 5) *
      ((3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) =
      (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
    field_simp [hden2.ne', hden5.ne']
  rw [hcoef_eq]; linarith

private lemma k_large_small_part_aux {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    (hclaim1 : ∀ j₀ ∈ largeColors k φ, ∀ u ∈ fiberFinset φ j₀, ∀ j ∈ univ.erase j₀,
      #((H.neighborhood {u} ∩ fiberFinset φ j).image ϑ) = 1)
    (hne_large : (largeColors k φ).Nonempty) {i : Fin k} (hi : i ∉ largeColors k φ) :
    #((fiberFinset φ i).image ϑ) ≤ 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hne_large; have hij₀ : i ≠ j₀ := fun hEq ↦ hi (hEq ▸ hj₀)
  have hJ_card := prelim_A_card_largeColors_le_of_lt (by omega) hrk hno.edges_nonempty hdeg hφ
  obtain ⟨T, _, hT_sup, hT_card⟩ := exists_superset_subset_card_eq (m := r)
    (subset_univ (insert i (largeColors k φ)))
    (by rw [card_insert_of_notMem hi]; omega) (by rw [card_univ, Fintype.card_fin]; exact hrk)
  refine card_image_le_two_of_three_mul_inter_gt fun v hv ↦ ?_
  obtain ⟨e, he, hv_e, he_img⟩ := prelim_B_eq_target_of_lt (by omega) hrk hno hdeg hφ hT_card
    ((subset_insert i _).trans hT_sup)
    (by rw [mem_fiberFinset_iff.mp hv]; exact hT_sup (mem_insert_self i _))
  obtain ⟨u, hu_e, hu_φ⟩ := mem_image.mp (he_img ▸ hT_sup (mem_insert_of_mem hj₀))
  have huv : u ≠ v := fun hEq ↦ hij₀.symm (hu_φ.symm.trans (hEq ▸ mem_fiberFinset_iff.mp hv))
  have hcodeg_real : (H.minPosCodegree : ℝ) ≤ (#(colorClass ϑ v ∩ fiberFinset φ i) : ℝ) +
      ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) := by
    exact_mod_cast codegree_le_colorClass_inter_add_compl (ϑ := ϑ) (by omega) hφ he hv hv_e hu_e
      huv (hclaim1 j₀ hj₀ u (mem_fiberFinset_iff.mpr hu_φ) i (mem_erase.mpr ⟨hij₀, mem_univ _⟩))
  have hcompl_le : ∑ j ∈ (e.image φ)ᶜ, (#(fiberFinset φ j) : ℝ) ≤
      ((k : ℝ) - r) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    refine (sum_le_sum fun j hj ↦ ?_).trans_eq (by
      rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, he_img, hT_card, Nat.cast_sub hrk])
    have hj_not : j ∉ largeColors k φ :=
      fun hjJ ↦ (mem_compl.mp hj) (he_img ▸ hT_sup (mem_insert_of_mem hjJ))
    rw [mem_largeColors_iff, isLargeSet_iff] at hj_not; exact (not_le.mp hj_not).le
  have hi_small : (#(fiberFinset φ i) : ℝ) < 3 * ((Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    rw [← mul_div_assoc]; exact not_le.mp (isLargeSet_iff.not.mp (mem_largeColors_iff.not.mp hi))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden : 3 * (k : ℝ) - 2 ≠ 0 := by linarith
  have halg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) -
      ((k : ℝ) - r) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
      (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by field_simp [hden]; ring
  exact_mod_cast (by linarith :
    (#(fiberFinset φ i) : ℝ) < 3 * (#(colorClass ϑ v ∩ fiberFinset φ i) : ℝ))

private lemma k_large_alg_identity {P N K R : ℝ} (hden : 3 * K - 2 ≠ 0) :
    P * (3 * N / (3 * K - 2)) + 4 * P * ((3 * K - 3 * R + 1) / (3 * K - 2) * N) -
      (4 * (K - R) - P) * (P * (3 * N / (3 * K - 2))) +
      P * ((K - 3 - P) * (3 * N / (3 * K - 2))) = P * N := by field_simp [hden]; ring

private lemma k_large_large_part_aux {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    {i : Fin k} (hi : i ∈ largeColors k φ)
    (h1 : ∀ v ∈ fiberFinset φ i, ∀ j ∈ univ.erase i,
      #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1)
    (h2 : ∀ v ∈ fiberFinset φ i, ∀ j ∈ univ.erase i,
      ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ)
    (h3_inj : ∀ v ∈ fiberFinset φ i, ∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
      (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
        (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) :
    #((fiberFinset φ i).image ϑ) ≤ 2 := by
  by_contra hgt
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h4r_3k : 4 * r ≤ 3 * k + 2 := by
    exact_mod_cast (by linarith : 4 * (r : ℝ) ≤ 3 * (k : ℝ) + 2)
  obtain ⟨i_star, j_star, hi_ne, hj_ne, hij_ne, v_ell, hv_ell, m, hm_pair, h4min⟩ :=
    exists_min_neighborhood_pair_of_three_colors (H := H) (by omega) h1 h2 h3_inj
  let P₃ : Finset (Fin k) := {i, i_star, j_star}; let K' : Finset (Fin k) := P₃ᶜ
  have hK'_card : #K' = k - 3 := by
    rw [card_compl, Fintype.card_fin, card_insert_of_notMem (by simp [hi_ne.symm, hj_ne.symm]),
      card_pair hij_ne]
  let I : Finset (Fin k) := K'.filter (fun j ↦ j ∉ largeColors k φ); let p : ℕ := #I
  have hK'_sdiff_sub : K' \ I ⊆ (largeColors k φ).erase i := fun j hj ↦ by
    obtain ⟨hjK', hj_not_I⟩ := mem_sdiff.mp hj
    have hj_large : j ∈ largeColors k φ := by
      by_contra hnot; exact hj_not_I (mem_filter.mpr ⟨hjK', hnot⟩)
    exact mem_erase.mpr ⟨fun hEq ↦ (mem_compl.mp hjK') (hEq ▸ mem_insert_self i _), hj_large⟩
  have hJ_card := prelim_A_card_largeColors_le_of_lt (by omega) hrk hno.edges_nonempty hdeg hφ
  have hK'_sdiff_le : #(K' \ I) ≤ r - 3 :=
    (card_le_card hK'_sdiff_sub).trans (by rw [card_erase_of_mem hi]; omega)
  have hI_part : p + #(K' \ I) = #K' := by
    dsimp [p]; rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ K')]
  have hp_ge : k - r ≤ p := by omega
  have hp_lt : p < 4 * (k - r) := by omega
  obtain ⟨S, hS_K', hS_card, hS_dom⟩ :=
    exists_subset_card_le_compl K' (fun j ↦ #(fiberFinset φ j)) (by omega : k - r ≤ #K')
  have hS_sub_I : S ⊆ I := by
    by_contra hnot_sub; obtain ⟨s, hsS, hs_not_I⟩ := not_subset.mp hnot_sub
    have hs_large : s ∈ largeColors k φ := by
      by_contra hnot; exact hs_not_I (mem_filter.mpr ⟨hS_K' hsS, hnot⟩)
    have hIS_pos : 0 < #(I \ S) := by
      have h1 := card_sdiff_add_card_inter I S
      have h2 : #(I ∩ S) < #S := card_lt_card (_root_.ssubset_iff_subset_ne.mpr
        ⟨inter_subset_right, fun hEq ↦ hs_not_I (mem_inter.mp (hEq ▸ hsS)).1⟩)
      dsimp [p] at hp_ge; omega
    obtain ⟨b, hb⟩ := card_pos.mp hIS_pos; obtain ⟨hbI, hb_not_S⟩ := mem_sdiff.mp hb
    exact (mem_filter.mp hbI).2 (mem_largeColors_iff_nat.mpr
      ((mem_largeColors_iff_nat.mp hs_large).trans (Nat.mul_le_mul_left (3 * k - 2)
        (hS_dom s hsS b (mem_sdiff.mpr ⟨(mem_filter.mp hbI).1, hb_not_S⟩)))))
  have hJ_sub_Sc : largeColors k φ ⊆ Sᶜ := fun j hj ↦
    mem_compl.mpr fun hjS ↦ (mem_filter.mp (hS_sub_I hjS)).2 hj
  have hP₃_sub_Sc : P₃ ⊆ Sᶜ := fun j hj ↦ mem_compl.mpr fun hjS ↦ (mem_compl.mp (hS_K' hjS)) hj
  have hSc_card : #(Sᶜ) = r := by rw [card_compl, Fintype.card_fin, hS_card]; omega
  obtain ⟨e, he, hv_e, he_img⟩ := prelim_B_eq_target_of_lt (by omega) hrk hno hdeg hφ hSc_card
    hJ_sub_Sc ((mem_fiberFinset_iff.mp hv_ell).symm ▸ hP₃_sub_Sc (mem_insert_self i _))
  obtain ⟨u, hu_e, hu_φ⟩ := mem_image.mp (he_img ▸ hP₃_sub_Sc (mem_insert_of_mem hm_pair))
  have hm_ne_i : m ≠ i :=
    (mem_insert.mp hm_pair).elim (· ▸ hi_ne) (fun h ↦ mem_singleton.mp h ▸ hj_ne)
  have huv_ne : u ≠ v_ell :=
    fun hEq ↦ hm_ne_i (hu_φ.symm.trans (hEq ▸ mem_fiberFinset_iff.mp hv_ell))
  have hcodeg := (codegree_le_inter_neighborhood_add_compl (by omega) hφ he hv_e hu_e huv_ne hu_φ).2
  rw [he_img, compl_compl] at hcodeg
  have h4codeg : 4 * H.minPosCodegree ≤
      #(fiberFinset φ i_star) + #(fiberFinset φ j_star) + 4 * ∑ s ∈ S, #(fiberFinset φ s) := by
    have := Nat.mul_le_mul_left 4 hcodeg; omega
  have havg : p * ∑ s ∈ S, #(fiberFinset φ s) ≤ (k - r) * ∑ j ∈ I, #(fiberFinset φ j) := by
    simpa [p, hS_card] using card_mul_sum_le_of_le_sdiff (filter_subset _ K')
      (by rw [hS_card]; exact hp_ge) hS_dom
  have hp4codeg : 4 * (p : ℝ) * (H.minPosCodegree : ℝ) ≤
      (p : ℝ) * ((#(fiberFinset φ i_star) : ℝ) + (#(fiberFinset φ j_star) : ℝ)) +
        4 * ((k : ℝ) - r) * ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) := by
    have hp4_nat : 4 * p * H.minPosCodegree ≤
        p * (#(fiberFinset φ i_star) + #(fiberFinset φ j_star)) +
          4 * (k - r) * ∑ j ∈ I, #(fiberFinset φ j) := by
      have := Nat.mul_le_mul_left p h4codeg; have := Nat.mul_le_mul_left 4 havg; nlinarith
    have hr1 : ((4 * p * H.minPosCodegree : ℕ) : ℝ) ≤
        ((p * (#(fiberFinset φ i_star) + #(fiberFinset φ j_star)) +
          4 * (k - r) * ∑ j ∈ I, #(fiberFinset φ j) : ℕ) : ℝ) := by exact_mod_cast hp4_nat
    push_cast at hr1; rw [Nat.cast_sub hrk] at hr1; linarith
  have htot_real : ((#(fiberFinset φ i) : ℝ) +
      ((#(fiberFinset φ i_star) : ℝ) + (#(fiberFinset φ j_star) : ℝ))) +
      (∑ j ∈ I, (#(fiberFinset φ j) : ℝ) + ∑ j ∈ K' \ I, (#(fiberFinset φ j) : ℝ)) =
      (Fintype.card V : ℝ) := by
    exact_mod_cast sum_three_add_sdiff_eq_card φ hi_ne hj_ne hij_ne (filter_subset _ K')
  have hi_large := isLargeSet_iff.mp (mem_largeColors_iff.mp hi)
  have hI_small : ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) ≤
      (p : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    refine (sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul])
    have hj_not := (mem_filter.mp hj).2
    rw [mem_largeColors_iff, isLargeSet_iff] at hj_not; exact (not_le.mp hj_not).le
  have hsdiff_large : (((k : ℝ) - 3 - p) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2))) ≤
      ∑ j ∈ K' \ I, (#(fiberFinset φ j) : ℝ) := by
    have hcast : ((k - 3 - p : ℕ) : ℝ) = (k : ℝ) - 3 - p := by
      rw [Nat.cast_sub (by omega : p ≤ k - 3), Nat.cast_sub (by omega : 3 ≤ k)]; push_cast; rfl
    rw [← hcast]
    refine (by rw [sum_const, nsmul_eq_mul, show #(K' \ I) = k - 3 - p by omega] :
      _ = ∑ _j ∈ K' \ I, _).trans_le (sum_le_sum fun j hj ↦
        isLargeSet_iff.mp (mem_largeColors_iff.mp (mem_erase.mp (hK'_sdiff_sub hj)).2))
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcoef_pos : 0 < 4 * ((k : ℝ) - r) - (p : ℝ) := by
    have hp_lt_r : (p : ℝ) < 4 * ((k : ℝ) - r) := by rw [← Nat.cast_sub hrk]; exact_mod_cast hp_lt
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have h_p_deg := mul_lt_mul_of_pos_left hdeg (show (0 : ℝ) < 4 * (p : ℝ) by positivity)
  have h_p_hi := mul_le_mul_of_nonneg_left hi_large hp_pos_r.le
  have h_coef_I := mul_le_mul_of_nonneg_left hI_small hcoef_pos.le
  have h_p_sdiff := mul_le_mul_of_nonneg_left hsdiff_large hp_pos_r.le
  have h_p_tot := congrArg ((p : ℝ) * ·) htot_real
  have halg := k_large_alg_identity (P := (p : ℝ)) (N := (Fintype.card V : ℝ)) (K := (k : ℝ))
    (R := (r : ℝ)) (by linarith)
  linarith

private lemma k_large_induction_aux {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ)) (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) {i : Fin k} (hi : i ∈ largeColors k φ)
    {v : V} (hv : v ∈ fiberFinset φ i) (ih : k - 1 ≤ Fintype.card (H.neighborhood {v}) →
      (4 * ((r - 1 : ℕ) : ℝ) - 2) / 3 ≤ ((k - 1 : ℕ) : ℝ) →
      (vertexLinkGraph H v).IsKPartite (k - 1) → HasNoIsolatedVertices (vertexLinkGraph H v) →
      (3 * ((k - 1 : ℕ) : ℝ) - 3 * (r - 1 : ℕ) + 1) / (3 * ((k - 1 : ℕ) : ℝ) - 2) *
        (Fintype.card (H.neighborhood {v}) : ℝ) < ((vertexLinkGraph H v).minPosCodegree : ℝ) →
      IsUniquelyKColorable (k - 1) (vertexLinkGraph H v)) :
    (∀ j ∈ univ.erase i, #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1) ∧
      (∀ j ∈ univ.erase i, ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) ∧
      (∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
        (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
          (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) := by
  have hcodeg_L := k_large_link_codegree_gt hr hrk hno hdeg hφ hi hv
  obtain ⟨hcol_L, hcard_L⟩ := vertexLinkGraph_isKPartite_and_card_ge hr hrk hφ
    (hasNoIsolatedVertices_iff.mp hno v) hcodeg_L
  have hreg_L : (4 * ((r - 1 : ℕ) : ℝ) - 2) / 3 ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ k)]; linarith
  exact vertexLink_neighborhood_claims_of_unique hr hrk hφ hϑ hv
    (hasNoIsolatedVertices_iff.mp hno v) hcodeg_L (ih hcard_L hreg_L hcol_L
      (vertexLinkGraph_hasNoIsolatedVertices H v) (by rwa [Fintype.card_coe]))

private lemma isUniquelyKColorable_of_k_large_aux.{u} :
    ∀ (r : ℕ) {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V] {H : UniformHypergraph r V},
      2 ≤ r → r ≤ k → k ≤ Fintype.card V → (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ) → H.IsKPartite k →
      HasNoIsolatedVertices H → (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) *
        (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ) → IsUniquelyKColorable k H := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro k V _ _ H hr hrk hkV hregime hcol hno hdeg
    by_cases hr2 : r = 2
    · subst hr2; exact isUniquelyKColorable_two_of_minPosCodegree_gt hrk hkV hcol hno
        (by convert hdeg using 3; push_cast; ring)
    · have hr3 : 3 ≤ r := by omega
      by_cases hall : ∀ ψ : V → Fin k, H.IsHom (complete r (Fin k)) ψ → IsSmallHom k ψ
      · exact isUniquelyKColorable_of_all_isSmallHom_of_k_large hr hrk hkV hregime hcol hno hdeg
          hall
      · push Not at hall; obtain ⟨φ, hφ, hnot_small⟩ := hall
        have hne_large : (largeColors k φ).Nonempty := nonempty_iff_ne_empty.mpr fun hEq ↦
          hnot_small (isSmallHom_iff_largeColors_eq_empty.mpr hEq)
        have hlink := fun ϑ (hϑ : H.IsHom (complete r (Fin k)) ϑ) i (hi : i ∈ largeColors k φ)
            v (hv : v ∈ fiberFinset φ i) ↦ k_large_induction_aux hr3 hrk hregime hno hdeg hφ hϑ
            hi hv (ih (r - 1) (by omega) (by omega) (by omega))
        have h_equiv_φ : ∀ ϑ : V → Fin k, H.IsHom (complete r (Fin k)) ϑ →
            HomEquiv H (complete r (Fin k)) ϑ φ := fun ϑ hϑ ↦
          homEquiv_of_card_image_fiber_le_two_of_k_large hr hrk hkV hregime hno hdeg hφ hϑ
            fun i ↦ if hi : i ∈ largeColors k φ then
              k_large_large_part_aux hr3 hrk hkV hregime hno hdeg hφ hi
                (fun v hv ↦ (hlink ϑ hϑ i hi v hv).1) (fun v hv ↦ (hlink ϑ hϑ i hi v hv).2.1)
                (fun v hv ↦ (hlink ϑ hϑ i hi v hv).2.2)
            else k_large_small_part_aux hr3 hrk hkV hno hdeg hφ
                (fun j₀ hj₀ u hu ↦ (hlink ϑ hϑ j₀ hj₀ u hu).1) hne_large hi
        exact isUniquelyKColorable_iff.mpr ⟨hcol, fun ψ₁ ψ₂ hψ₁ hψ₂ ↦
          (h_equiv_φ ψ₁ hψ₁).trans (h_equiv_φ ψ₂ hψ₂).symm⟩

/-- Unique $k$-colorability in the large-$k$ regime ($k \ge \frac{4r - 2}{3}$, $n \ge k \ge r \ge
2$) above codegree $\frac{3k - 3r + 1}{3k - 2} n$. -/
theorem isUniquelyKColorable_of_k_large {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} (hr : 2 ≤ r) (hrk : r ≤ k) (hkV : k ≤ Fintype.card V)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ)) (hcol : H.IsKPartite k)
    (hno : HasNoIsolatedVertices H) (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) *
      (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) : IsUniquelyKColorable k H :=
  isUniquelyKColorable_of_k_large_aux r hr hrk hkV hregime hcol hno hdeg

/-- Vertex-link neighborhood structure on large color classes ($k \ge \frac{4r - 2}{3}$). -/
theorem k_large_induction_claim {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ)) (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) {i : Fin k} (hi : i ∈ largeColors k φ)
    {v : V} (hv : v ∈ fiberFinset φ i) :
    (∀ j ∈ univ.erase i, #((H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) = 1) ∧
      (∀ j ∈ univ.erase i, ϑ v ∉ (H.neighborhood {v} ∩ fiberFinset φ j).image ϑ) ∧
      (∀ j₁ ∈ univ.erase i, ∀ j₂ ∈ univ.erase i, j₁ ≠ j₂ →
        (H.neighborhood {v} ∩ fiberFinset φ j₁).image ϑ ≠
          (H.neighborhood {v} ∩ fiberFinset φ j₂).image ϑ) :=
  k_large_induction_aux hr hrk hregime hno hdeg hφ hϑ hi hv
    (isUniquelyKColorable_of_k_large (by omega) (by omega))

/-- Two-color bound $|\vartheta(\varphi^{-1}(i))| \le 2$ on small color fibers ($i \notin
J_\varphi$) when $J_\varphi \ne \emptyset$ in the large-$k$ regime. -/
theorem k_large_small_part_claim {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hno : HasNoIsolatedVertices H) (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) *
      (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) (hne_large : (largeColors k φ).Nonempty)
    {i : Fin k} (hi : i ∉ largeColors k φ) : #((fiberFinset φ i).image ϑ) ≤ 2 :=
  k_large_small_part_aux hr hrk hkV hno hdeg hφ
    (fun _ hj₀ _ hu ↦ (k_large_induction_claim hr hrk hregime hno hdeg hφ hϑ hj₀ hu).1)
    hne_large hi

/-- Two-color bound $|\vartheta(\varphi^{-1}(i))| \le 2$ on large color fibers ($i \in J_\varphi$)
in the large-$k$ regime. -/
theorem k_large_large_part_claim {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hno : HasNoIsolatedVertices H) (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) *
      (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ)) (hφ : H.IsHom (complete r (Fin k)) φ)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) {i : Fin k} (hi : i ∈ largeColors k φ) :
    #((fiberFinset φ i).image ϑ) ≤ 2 :=
  k_large_large_part_aux hr hrk hkV hregime hno hdeg hφ hi
    (fun _ hv ↦ (k_large_induction_claim hr hrk hregime hno hdeg hφ hϑ hi hv).1)
    (fun _ hv ↦ (k_large_induction_claim hr hrk hregime hno hdeg hφ hϑ hi hv).2.1)
    (fun _ hv ↦ (k_large_induction_claim hr hrk hregime hno hdeg hφ hϑ hi hv).2.2)

end LargeKRegimeProof

end Papers.arxiv_2409_01654
