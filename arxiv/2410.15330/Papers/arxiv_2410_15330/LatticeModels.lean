module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Christian Bick, Péter L.
   Simon, "Decoding how higher-order network interactions shape complex contagion dynamics",
   arXiv:2410.15330 (v1), https://arxiv.org/abs/2410.15330, DOI:
   https://doi.org/10.1007/s00285-025-02247-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2410_15330.Models

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Concrete Lattice and Hypergraph Instantiations (Section 2 and Table 1)

Formalization in Lean under standard Lean axioms of the concrete network families,
simplex/hyperedge counts, node-level and synchrony ODE reductions, and source counterexamples in
Sections 2.1, 2.2, 3.1, and 3.2 (Table 1 and Examples `exam:hyp_graph` and
`eq:individual based _reg_ring_latt_up_to_sq`) of Kiss, Bick, and Simon (`arXiv:2410.15330v1`).

## Main declarations

- **Complete graph**: `completeGraph_simplex_counts`
  (`(N - 1, (N - 1).choose 2, (N - 1).choose 3)`).
- **Regular ring lattice (`ZMod N`)**: `ringLattice`, `ringLattice_adj`,
  `ringLattice_edge_count` (`2 * n`), `ringLattice_triangle_count` (`3 * (n * (n - 1) / 2)`),
  `ringLattice_tetrahedron_count` (`4 * Nat.choose n 3`), `ringLattice_cliqueComplexIBMF_eq`,
  `ringLattice_eq24_counterexample`, `ringLattice_synchrony_eq`,
  `ringLattice_paper_count_counterexamples`.
- **Toroidal 2D lattices (`ZMod 4 × ZMod 4`)**: `torusSquareGraph`, `torusSquareGraph_counts`
  (`(4, 0, 0)`), `torusSquareGraph_table1_counterexample`, `torusTriangularGraph`,
  `torusTriangularGraph_counts` (`(6, 6, 0)`), `torusKingGraph`, `torusKingGraph_counts`
  (`(8, 12, 4)`), `torusTriangularComplex`, `torusTriangularComplex_counts`,
  `torusDiagonalSquareComplex`, `torusDiagonalSquareComplex_counts`.
- **Periodic 3D cubic lattice with square 4-hyperedges (`ZMod 3 × ZMod 3 × ZMod 3`)**:
  `torusCubicHypergraph`, `torusCubicHypergraph_counts` (`(6, 0, 12)`),
  `torusCubicHypergraph_synchrony_bistable`.
- **Minimal non-simplicial 4-node hypergraph (Example 2.2)**: `exampleHypGraph`,
  `exampleHypGraph_ibmf_zero`, `exampleHypGraph_paper_typo_counterexample`.

## Source correspondence

- Section 2.1 & Example 2.2: `exampleHypGraph`,
  `exampleHypGraph_ibmf_zero`, `exampleHypGraph_paper_typo_counterexample`.
- Section 2.1 & Example 2.3: `ringLattice`, `ringLattice_cliqueComplexIBMF_eq`,
  `ringLattice_eq24_counterexample`, `ringLattice_synchrony_eq`.
- Section 2.2 & Table 1: `completeGraph_simplex_counts`,
  `ringLattice_edge_count`, `ringLattice_triangle_count`, `ringLattice_tetrahedron_count`,
  `ringLattice_paper_count_counterexamples`, `torusSquareGraph_counts`,
  `torusSquareGraph_table1_counterexample`, `torusTriangularGraph_counts`,
  `torusKingGraph_counts`, `torusTriangularComplex_counts`, `torusDiagonalSquareComplex_counts`,
  `torusCubicHypergraph_counts`, `torusCubicHypergraph_synchrony_bistable`.

## Formalization Notes

- Example 2.2: on `Fin 4` with triangles `{{0, 1, 2}, {0, 2, 3}}`, node
  `0` has quadratic infection pressure `x 1 * x 2 + x 2 * x 3` (`exampleHypGraph_ibmf_zero`),
  whereas the source displays `x₂ x₃ + x₂ x₄` (`exampleHypGraph_paper_typo_counterexample`).
- Example 2.3, Equation `\eqref{eq:reg_ring_latt_up_to_sq}`, Section 2.2(i), and Table 1 row (i):
  on `ringLattice N n` (`4 * n < N`), the displayed
  node-level equation omits straddling 3- and 4-cliques across node `i` and prints `l = k + 1` up
  to `i - n` in the left-side 4-clique sum (`ringLattice_cliqueComplexIBMF_eq`,
  `ringLattice_eq24_counterexample`), and each node belongs to `3 * (n * (n - 1) / 2)` triangles
  and `4 * Nat.choose n 3` tetrahedra (`ringLattice_synchrony_eq`), not `n * (n - 1) + 1` and
  `n * (n - 1) * (n - 2) / 3 + 2` (`ringLattice_paper_count_counterexamples`).
- Table 1 row (iii): the square lattice on a torus has
  degree `4` (`torusSquareGraph_counts`, `torusSquareGraph_table1_counterexample`), not `6`.
-/

public section

open Finset
open scoped Hypergraph

namespace Papers.arxiv_2410_15330

/-! ### 1. Complete Graph and Regular Ring Lattice -/

private theorem card_top_cliqueFinset_filter (N m : ℕ) (i : Fin N) :
    (((⊤ : SimpleGraph (Fin N)).cliqueFinset (m + 1)).filter (i ∈ ·)).card =
      (N - 1).choose m := by
  rw [show (((⊤ : SimpleGraph (Fin N)).cliqueFinset (m + 1)).filter (i ∈ ·)).card =
      ((Finset.univ.erase i).powersetCard m).card from
    Finset.card_bij (fun s _ ↦ s.erase i)
      (fun s hs ↦ by
        rcases Finset.mem_filter.mp hs with ⟨hc, hi⟩
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ s),
          by rw [Finset.card_erase_of_mem hi, (SimpleGraph.mem_cliqueFinset_iff.mp hc).2,
            Nat.add_sub_cancel]⟩)
      (fun s₁ hs₁ s₂ hs₂ h ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, h])
      (fun t ht ↦ by
        have ht' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp ht)
        have hit : i ∉ t := fun h ↦ Finset.notMem_erase i Finset.univ (ht'.1 h)
        exact ⟨insert i t, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
          ⟨SimpleGraph.IsClique.top _, by rw [Finset.card_insert_of_notMem hit, ht'.2]⟩,
          Finset.mem_insert_self i t⟩, Finset.erase_insert hit⟩),
    Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

/-- Exact 2-, 3-, and 4-clique counts incident to each vertex `i : Fin N` in the complete graph
`⊤ : SimpleGraph (Fin N)`. -/
theorem completeGraph_simplex_counts (N : ℕ) (i : Fin N) :
    (((⊤ : SimpleGraph (Fin N)).cliqueFinset 2).filter (i ∈ ·)).card = N - 1 ∧
    (((⊤ : SimpleGraph (Fin N)).cliqueFinset 3).filter (i ∈ ·)).card = (N - 1).choose 2 ∧
    (((⊤ : SimpleGraph (Fin N)).cliqueFinset 4).filter (i ∈ ·)).card = (N - 1).choose 3 := by
  refine ⟨?_, card_top_cliqueFinset_filter N 2 i, card_top_cliqueFinset_filter N 3 i⟩
  simpa only [Nat.choose_one_right] using card_top_cliqueFinset_filter N 1 i

private lemma card_cliqueFinset_filter_le_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G ≃g G) (m : ℕ) (i : V) :
    ((G.cliqueFinset m).filter (i ∈ ·)).card ≤ ((G.cliqueFinset m).filter (e i ∈ ·)).card :=
  Finset.card_le_card_of_injOn (Finset.image e)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hc, hi⟩
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hc
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_image_of_injective _ e.injective, hc.2]⟩,
        Finset.mem_image_of_mem e hi⟩)
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      exact e.map_rel_iff.mpr (hc.1 hu' hv' (fun h ↦ huv (congrArg e h))))
    (fun _ _ _ _ h ↦ Finset.image_injective e.injective h)

private theorem card_cliqueFinset_filter_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : G ≃g G) (m : ℕ) (i : V) :
    ((G.cliqueFinset m).filter (i ∈ ·)).card = ((G.cliqueFinset m).filter (e i ∈ ·)).card :=
  Nat.le_antisymm (card_cliqueFinset_filter_le_equiv G e m i)
    (by simpa using card_cliqueFinset_filter_le_equiv G e.symm m (e i))

/-- The `n`-nearest-neighbor ring lattice on `ZMod N`, where `u` and `v` are adjacent iff
`u ≠ v` and `v - u` or `u - v` lies in `{1, ..., n}` modulo `N`. -/
def ringLattice (N n : ℕ) : SimpleGraph (ZMod N) where
  Adj u v := u ≠ v ∧ ∃ k ∈ Finset.Icc 1 n, v = u + (k : ZMod N) ∨ u = v + (k : ZMod N)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hk ↦ ⟨hk.1, hk.2.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (N n : ℕ) : DecidableRel (ringLattice N n).Adj := fun u v ↦ inferInstanceAs
  (Decidable (u ≠ v ∧ ∃ k ∈ Finset.Icc 1 n, v = u + (k : ZMod N) ∨ u = v + (k : ZMod N)))

/-- Adjacency characterization for `ringLattice`. -/
@[simp, grind =]
theorem ringLattice_adj (N n : ℕ) (u v : ZMod N) :
    (ringLattice N n).Adj u v ↔
      u ≠ v ∧ ∃ k ∈ Finset.Icc 1 n, v = u + (k : ZMod N) ∨ u = v + (k : ZMod N) := Iff.rfl

private def ringLatticeTransIso (N n : ℕ) (i : ZMod N) :
    ringLattice N n ≃g ringLattice N n where
  toEquiv := Equiv.addRight (-i)
  map_rel_iff' := by
    intro u v; simp only [Equiv.coe_addRight, ringLattice_adj, ne_eq, add_left_inj]
    refine and_congr_right fun _ ↦ exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linear_combination h

private theorem intCast_eq_intCast_of_natAbs_lt {N : ℕ} {a b : ℤ} (h : (a - b).natAbs < N) :
    (a : ZMod N) = (b : ZMod N) ↔ a = b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  exact ⟨fun hdvd ↦ by have := Nat.eq_zero_of_dvd_of_lt hdvd h; omega, fun h ↦ by subst h; simp⟩

private theorem ringLattice_adj_intCast_iff {N n : ℕ} {a b : ℤ} (h : (a - b).natAbs + n < N) :
    (ringLattice N n).Adj (a : ZMod N) (b : ZMod N) ↔
      1 ≤ (a - b).natAbs ∧ (a - b).natAbs ≤ n := by
  rw [ringLattice_adj]
  have hab_eq : (a : ZMod N) ≠ (b : ZMod N) ↔ 1 ≤ (a - b).natAbs := by
    rw [ne_eq, intCast_eq_intCast_of_natAbs_lt (by omega)]; omega
  refine ⟨?_, fun ⟨h1, hn⟩ ↦ ⟨hab_eq.mpr h1, (a - b).natAbs, Finset.mem_Icc.mpr ⟨h1, hn⟩, ?_⟩⟩
  · rintro ⟨hne, k, hk, h1 | h2⟩ <;> rw [Finset.mem_Icc] at hk <;> refine ⟨hab_eq.mp hne, ?_⟩
    · have hz : ((b - (a + k) : ℤ) : ZMod N) = 0 := by push_cast; rw [← h1]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hz
      have := Nat.eq_zero_of_dvd_of_lt hz (by omega); omega
    · have hz : ((a - (b + k) : ℤ) : ZMod N) = 0 := by push_cast; rw [← h2]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at hz
      have := Nat.eq_zero_of_dvd_of_lt hz (by omega); omega
  · rcases Int.natAbs_eq (a - b) with _ | _
    · exact Or.inr (eq_add_of_sub_eq' (by rw [← Int.cast_natCast, ← Int.cast_sub]; congr 1))
    · exact Or.inl (eq_add_of_sub_eq' (by rw [← Int.cast_natCast, ← Int.cast_sub]; congr 1; omega))

private lemma mem_erase_Icc {n : ℕ} {z : ℤ} :
    z ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0 ↔ z ≠ 0 ∧ -(n : ℤ) ≤ z ∧ z ≤ n := by
  rw [Finset.mem_erase, Finset.mem_Icc]

private lemma natAbs_sub_add_lt_of_mem_W {N n m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3)
    (hN : (m + 1) * n < N) {T : Finset ℤ} (hTcard : T.card = m)
    (hW : ∀ u ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0, 1 ≤ u.natAbs ∧ u.natAbs ≤ n)
    (hTW : T ⊆ (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0) {x y : ℤ} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) : (x - y).natAbs + n < N := by
  rcases hW x (hTW hx) with ⟨_, _⟩; rcases hW y (hTW hy) with ⟨_, _⟩
  interval_cases m <;> first | omega | (
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hTcard; rw [hz] at hx hy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy)

private theorem sum_ringLattice_clique_zero_eq_offsets (N n m : ℕ) [NeZero N]
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (hn : 1 ≤ n) (hN : (m + 1) * n < N) (f : ZMod N → ℝ) :
    (∑ e ∈ ((ringLattice N n).cliqueFinset (m + 1)).filter ((0 : ZMod N) ∈ ·),
      ∏ u ∈ e.erase 0, f u) =
      ∑ T ∈ (((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).powersetCard m |>.filter
        (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs ≤ n)),
        ∏ z ∈ T, f (z : ZMod N) := by
  let W : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0
  have hW : ∀ x ∈ W, 1 ≤ x.natAbs ∧ x.natAbs ≤ n := fun x hx ↦ by
    rw [mem_erase_Icc] at hx; omega
  have hinj : Set.InjOn (Int.cast : ℤ → ZMod N) W := fun x hx y hy hxy ↦ by
    rcases hW x hx with ⟨_, _⟩; rcases hW y hy with ⟨_, _⟩
    have hxy_le : (x - y).natAbs ≤ 2 * n := by omega
    have hlt : (x - y).natAbs < N := by interval_cases m <;> omega
    exact (intCast_eq_intCast_of_natAbs_lt hlt).mp hxy
  have hzero : (0 : ZMod N) ∉ W.image (Int.cast : ℤ → ZMod N) := by
    rw [Finset.mem_image]; rintro ⟨x, hx, hx0⟩; rcases hW x hx with ⟨_, _⟩
    have hx_le : (x - 0).natAbs ≤ n := by omega
    have hlt : (x - 0).natAbs < N := by interval_cases m <;> omega
    have h0 : x = 0 := (intCast_eq_intCast_of_natAbs_lt hlt).mp (by simpa using hx0); omega
  symm; refine Finset.sum_bij (fun (T : Finset ℤ) _ ↦ insert (0 : ZMod N) (T.image Int.cast))
    (fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hTp, hdist⟩
      rcases Finset.mem_powersetCard.mp hTp with ⟨hTW, hTcard⟩
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ⟨?_, ?_⟩,
        Finset.mem_insert_self _ _⟩
      · rw [Finset.coe_insert, SimpleGraph.isClique_insert]
        refine ⟨fun u hu v hv huv ↦ ?_, fun u hu _ ↦ ?_⟩
        · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          rcases hW x (hTW hx) with ⟨_, _⟩; rcases hW y (hTW hy) with ⟨_, _⟩
          have hxy : x ≠ y := fun h ↦ huv (congrArg Int.cast h)
          exact (ringLattice_adj_intCast_iff (natAbs_sub_add_lt_of_mem_W hm1 hm3 hN hTcard
            hW hTW hx hy hxy)).mpr ⟨by omega, hdist x hx y hy⟩
        · rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
          rcases hW x (hTW hx) with ⟨_, _⟩
          have h0x_le : (0 - x).natAbs ≤ n := by omega
          have hlt : (0 - x).natAbs + n < N := by interval_cases m <;> omega
          simpa using (ringLattice_adj_intCast_iff hlt).mpr ⟨by omega, by omega⟩
      · rw [Finset.card_insert_of_notMem (fun h ↦ hzero (Finset.image_subset_image hTW h)),
          Finset.card_image_of_injOn (hinj.mono hTW), hTcard])
    (fun T₁ hT₁ T₂ hT₂ h ↦ by
      have hTW₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₁).1).1
      have hTW₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT₂).1).1
      have him : T₁.image (Int.cast : ℤ → ZMod N) = T₂.image Int.cast := by
        simpa [Finset.erase_insert (fun m ↦ hzero (Finset.image_subset_image hTW₁ m)),
          Finset.erase_insert (fun m ↦ hzero (Finset.image_subset_image hTW₂ m))]
          using congrArg (fun s ↦ Finset.erase s (0 : ZMod N)) h
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases Finset.mem_image.mp (him ▸ Finset.mem_image_of_mem _ hx) with ⟨y, hy, hyx⟩
        exact (hinj (hTW₁ hx) (hTW₂ hy) hyx.symm) ▸ hy
      · rcases Finset.mem_image.mp (him.symm ▸ Finset.mem_image_of_mem _ hx) with ⟨y, hy, hyx⟩
        exact (hinj (hTW₂ hx) (hTW₁ hy) hyx.symm) ▸ hy)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hc, h0s⟩
      rcases SimpleGraph.mem_cliqueFinset_iff.mp hc with ⟨hcl, hcard⟩
      let T : Finset ℤ := W.filter (fun x ↦ (x : ZMod N) ∈ s.erase 0)
      have hTW : T ⊆ W := Finset.filter_subset _ _
      have himT : T.image (Int.cast : ℤ → ZMod N) = s.erase 0 := by
        ext v; simp only [T, Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨x, ⟨_, hxs⟩, hxv⟩ ↦ hxv ▸ hxs, fun hvs ↦ ?_⟩
        rcases Finset.mem_erase.mp hvs with ⟨hv0, hv⟩
        rcases ((ringLattice_adj N n 0 v).mp (hcl h0s hv hv0.symm)).2 with ⟨k, hk, h1 | h2⟩ <;>
          rw [Finset.mem_Icc] at hk
        · exact ⟨(k : ℤ), ⟨mem_erase_Icc.mpr ⟨by omega, by omega, by omega⟩,
            by simpa [h1] using hvs⟩, by rw [h1]; simp⟩
        · exact ⟨-(k : ℤ), ⟨mem_erase_Icc.mpr ⟨by omega, by omega, by omega⟩,
            by simpa [eq_neg_of_add_eq_zero_left h2.symm] using hvs⟩,
            by rw [eq_neg_of_add_eq_zero_left h2.symm]; simp⟩
      have hTcard : T.card = m := by
        have hlen : (s.erase 0).card = m := by
          rw [Finset.card_erase_of_mem h0s, hcard, Nat.add_sub_cancel]
        rw [← Finset.card_image_of_injOn (hinj.mono hTW), himT, hlen]
      refine ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTW, hTcard⟩,
        fun x hx y hy ↦ by
          by_cases hxy : x = y
          · subst hxy; simp
          · exact ((ringLattice_adj_intCast_iff (natAbs_sub_add_lt_of_mem_W hm1 hm3 hN hTcard
              hW hTW hx hy hxy)).mp (hcl (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).2)
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).2)
              (fun h ↦ hxy (hinj (hTW hx) (hTW hy) h)))).2⟩, by rw [himT, Finset.insert_erase h0s]⟩)
    (fun T hT ↦ by
      have hTW := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
      rw [Finset.erase_insert (fun m ↦ hzero (Finset.image_subset_image hTW m)),
        Finset.prod_image (hinj.mono hTW)])

private theorem ringLattice_clique_card_eq (N n m : ℕ) [NeZero N]
    (hm1 : 1 ≤ m) (hm3 : m ≤ 3) (hn : 1 ≤ n) (hN : (m + 1) * n < N) :
    (((ringLattice N n).cliqueFinset (m + 1)).filter ((0 : ZMod N) ∈ ·)).card =
      (((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).powersetCard m |>.filter
        (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs ≤ n)).card := by
  have h := sum_ringLattice_clique_zero_eq_offsets N n m hm1 hm3 hn hN (fun _ ↦ (1 : ℝ))
  simp only [Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private theorem card_int_bounded_subsets (n m : ℕ) (hm : 1 ≤ m) :
    (((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).powersetCard m |>.filter
      (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs ≤ n)).card =
      n.choose m + n * (n - 1).choose (m - 1) := by
  let W : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0
  let S : Finset (Finset ℤ) :=
    (W.powersetCard m).filter (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs ≤ n)
  let P : Finset ℤ → Prop := fun T ↦ ∀ x ∈ T, 0 < x
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) P
  have hpos : (S.filter P).card = n.choose m := by
    rw [← show ((Finset.Icc 1 n).powersetCard m).card = n.choose m by
      rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]]; symm
    refine Finset.card_bij (fun (P : Finset ℕ) _ ↦ P.image Nat.cast)
      (fun Q hQ ↦ by
        have hQ' := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hQ)
        have hm' : ∀ z ∈ Q.image (Nat.cast : ℕ → ℤ), 1 ≤ z ∧ z ≤ n := fun z hz ↦ by
          rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
          have := Finset.mem_Icc.mp (hQ'.1 hk); omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun z hz ↦
          by rcases hm' z hz with ⟨_, _⟩; exact mem_erase_Icc.mpr ⟨by omega, by omega, by omega⟩,
          by rw [Finset.card_image_of_injective _ Nat.cast_injective, hQ'.2]⟩, fun x hx y hy ↦ by
            rcases hm' x hx with ⟨_, _⟩; rcases hm' y hy with ⟨_, _⟩; omega⟩,
          fun z hz ↦ by rcases hm' z hz with ⟨_, _⟩; omega⟩)
      (fun _ _ _ _ h ↦ Finset.image_injective Nat.cast_injective h)
      (fun T hT ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hT) with ⟨hTS, hposT⟩
        refine ⟨T.image Int.natAbs, Finset.mem_powersetCard.mpr ⟨fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨z, hz, rfl⟩
          have := mem_erase_Icc.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTS).1).1 hz)
          have := hposT z hz; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by rw [← (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hTS).1).2]
             exact Finset.card_image_of_injOn fun x hx y hy _ ↦ by
               have := hposT x hx; have := hposT y hy; omega⟩, by
          ext z; simp only [Finset.mem_image]
          exact ⟨fun ⟨k, ⟨w, hw, _⟩, _⟩ ↦ by have := hposT w hw; rwa [show z = w by omega],
            fun hz ↦ ⟨z.natAbs, ⟨z, hz, rfl⟩, by have := hposT z hz; omega⟩⟩⟩)
  have hneg : (S.filter (fun T ↦ ¬ P T)).card = n * (n - 1).choose (m - 1) := by
    let f : ℕ → Finset ℕ → Finset ℤ :=
      fun k Q ↦ insert (-(k : ℤ)) (Q.image (fun d : ℕ ↦ -(k : ℤ) + (d : ℤ)))
    let B : ℕ → Finset (Finset ℤ) :=
      fun k ↦ (((Finset.Icc 1 n).erase k).powersetCard (m - 1)).image (f k)
    have hnot : ∀ k, ∀ Q ⊆ (Finset.Icc 1 n).erase k,
        -(k : ℤ) ∉ Q.image (fun d : ℕ ↦ -(k : ℤ) + (d : ℤ)) := fun k Q hQ hmem ↦ by
      rcases Finset.mem_image.mp hmem with ⟨d, hd, _⟩
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp (hQ hd)).2; omega
    have hBk_card : ∀ k ∈ Finset.Icc 1 n, (B k).card = (n - 1).choose (m - 1) := fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      refine Eq.trans (Finset.card_image_of_injOn fun Q₁ hQ₁ Q₂ hQ₂ h ↦ ?_) (by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_Icc.mpr hk),
          Nat.card_Icc, Nat.add_sub_cancel])
      have her : Q₁.image (fun d : ℕ ↦ -(k : ℤ) + (d : ℤ)) =
          Q₂.image (fun d : ℕ ↦ -(k : ℤ) + (d : ℤ)) := by
        simpa [f, Finset.erase_insert
            (hnot k Q₁ (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hQ₁)).1),
          Finset.erase_insert (hnot k Q₂ (Finset.mem_powersetCard.mp (Finset.mem_coe.mp hQ₂)).1)]
          using congrArg (fun s ↦ Finset.erase s (-(k : ℤ))) h
      exact Finset.image_injective (f := fun d : ℕ ↦ -(k : ℤ) + (d : ℤ))
        (fun _ _ hab ↦ Int.ofNat.inj (add_left_cancel hab)) her
    have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint B := fun k₁ _ k₂ _ hne ↦ by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro T hT₁ hT₂; rcases Finset.mem_image.mp hT₁ with ⟨Q₁, hQ₁, rfl⟩
      rcases Finset.mem_image.mp hT₂ with ⟨Q₂, hQ₂, hTeq⟩
      have hle : ∀ k Q, Q ⊆ (Finset.Icc 1 n).erase k → ∀ z ∈ f k Q, -(k : ℤ) ≤ z :=
        fun k Q hQ z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz' <;> [omega; (
            rcases Finset.mem_image.mp hz' with ⟨d, hd, rfl⟩
            have := Finset.mem_Icc.mp (Finset.mem_erase.mp (hQ hd)).2; omega)]
      have := hle k₂ Q₂ (Finset.mem_powersetCard.mp hQ₂).1 (-(k₁ : ℤ))
        (hTeq ▸ Finset.mem_insert_self _ _)
      have := hle k₁ Q₁ (Finset.mem_powersetCard.mp hQ₁).1 (-(k₂ : ℤ))
        (hTeq.symm ▸ Finset.mem_insert_self _ _)
      exact hne (by omega)
    have hbiU : (Finset.Icc 1 n).biUnion B = S.filter (fun T ↦ ¬ P T) := by
      ext T; simp only [Finset.mem_biUnion, B, Finset.mem_image, Finset.mem_powersetCard,
        Finset.mem_filter, S, W, P]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, Q, ⟨hQsub, hQcard⟩, rfl⟩; rw [Finset.mem_Icc] at hk
        have hb : ∀ z ∈ f k Q, z ≠ 0 ∧ -(k : ℤ) ≤ z ∧ z ≤ -(k : ℤ) + (n : ℤ) := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact ⟨by omega, by omega, by omega⟩
          · rcases Finset.mem_image.mp hz' with ⟨d, hd, rfl⟩
            have := Finset.mem_erase.mp (hQsub hd); have := Finset.mem_Icc.mp this.2
            exact ⟨by omega, by omega, by omega⟩
        refine ⟨⟨⟨fun z hz ↦ by rcases hb z hz with ⟨_, _, _⟩; exact mem_erase_Icc.mpr ⟨by omega,
          by omega, by omega⟩, by rw [Finset.card_insert_of_notMem (hnot k Q hQsub),
            Finset.card_image_of_injective _ (fun a b hab ↦ by omega), hQcard]; omega⟩,
          fun x hx y hy ↦ by rcases hb x hx with ⟨_, _, _⟩; rcases hb y hy with ⟨_, _, _⟩; omega⟩,
          fun hf ↦ by have := hf (-(k : ℤ)) (Finset.mem_insert_self _ _); omega⟩
      · rintro ⟨⟨⟨hTW, hTcard⟩, hdist⟩, hnot_pos⟩
        have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
        set x₀ := T.min' hTne; have hx₀T : x₀ ∈ T := Finset.min'_mem T hTne
        have hmin : ∀ y ∈ T, x₀ ≤ y := Finset.min'_le T; have := mem_erase_Icc.mp (hTW hx₀T)
        have hx₀_neg : x₀ < 0 := by
          by_contra hle; exact hnot_pos fun z hz ↦ lt_of_lt_of_le (by omega) (hmin z hz)
        refine ⟨x₀.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          (T.erase x₀).image (fun y ↦ (y - x₀).natAbs), ⟨fun d hd ↦ by
            rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
            have hyE := Finset.mem_erase.mp hy; have := mem_erase_Icc.mp (hTW hyE.2)
            have hlt : x₀ < y := lt_of_le_of_ne (hmin y hyE.2) hyE.1.symm
            have hadj : (y - x₀).natAbs ≤ n := hdist y hyE.2 x₀ hx₀T
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
            by rw [← hTcard, ← Finset.card_erase_of_mem hx₀T]
               exact Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ _ ↦ by
                 have := hmin y₁ (Finset.mem_erase.mp hy₁).2
                 have := hmin y₂ (Finset.mem_erase.mp hy₂).2; omega⟩,
          (by
            ext z; simp only [f, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
            refine ⟨?_, ?_⟩
            · rintro (rfl | ⟨d, ⟨w, ⟨_, hwT⟩, rfl⟩, rfl⟩)
              · exact show -(x₀.natAbs : ℤ) ∈ T by rwa [show -(x₀.natAbs : ℤ) = x₀ by omega]
              · have := hmin w hwT
                rwa [show -(x₀.natAbs : ℤ) + ((w - x₀).natAbs : ℤ) = w by omega]
            · intro hzT
              by_cases hzx : z = x₀
              · exact Or.inl (by omega)
              · have := hmin z hzT
                exact Or.inr ⟨(z - x₀).natAbs, ⟨z, ⟨hzx, hzT⟩, rfl⟩, by omega⟩)⟩
    rw [← hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hBk_card, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  rw [← hsplit, hpos, hneg]

/-- Each node of `ringLattice N n` (`1 ≤ n`, `2 * n < N`) has degree `d = 2 * n` (Table 1, row
(i)). -/
theorem ringLattice_edge_count (N n : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 2 * n < N) (i : ZMod N) :
    (((ringLattice N n).cliqueFinset 2).filter (i ∈ ·)).card = 2 * n := by
  rw [card_cliqueFinset_filter_equiv (ringLattice N n) (ringLatticeTransIso N n i) 2 i,
    show ringLatticeTransIso N n i i = 0 from add_neg_cancel i,
    ringLattice_clique_card_eq N n 1 (by omega) (by omega) hn hN,
    card_int_bounded_subsets n 1 (by omega), Nat.choose_one_right, Nat.sub_self,
    Nat.choose_zero_right, mul_one]
  omega

/-- Each node of `ringLattice N n` (`1 ≤ n`, `3 * n < N`) belongs to `r = 3 * (n * (n - 1) / 2)`
triangles. -/
theorem ringLattice_triangle_count (N n : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 3 * n < N) (i : ZMod N) :
    (((ringLattice N n).cliqueFinset 3).filter (i ∈ ·)).card = 3 * (n * (n - 1) / 2) := by
  rw [card_cliqueFinset_filter_equiv (ringLattice N n) (ringLatticeTransIso N n i) 3 i,
    show ringLatticeTransIso N n i i = 0 from add_neg_cancel i,
    ringLattice_clique_card_eq N n 2 (by omega) (by omega) hn hN,
    card_int_bounded_subsets n 2 (by omega), Nat.choose_two_right]
  simp only [show (2 - 1 : ℕ) = 1 from rfl, Nat.choose_one_right]
  have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  omega

/-- Each node of `ringLattice N n` (`1 ≤ n`, `4 * n < N`) belongs to `q = 4 * Nat.choose n 3`
tetrahedra. -/
theorem ringLattice_tetrahedron_count (N n : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 4 * n < N)
    (i : ZMod N) :
    (((ringLattice N n).cliqueFinset 4).filter (i ∈ ·)).card = 4 * Nat.choose n 3 := by
  rw [card_cliqueFinset_filter_equiv (ringLattice N n) (ringLatticeTransIso N n i) 4 i,
    show ringLatticeTransIso N n i i = 0 from add_neg_cancel i,
    ringLattice_clique_card_eq N n 3 (by omega) (by omega) hn hN,
    card_int_bounded_subsets n 3 (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hmul : (k + 1) * Nat.choose k 2 = Nat.choose (k + 1) 3 * 3 := Nat.add_one_mul_choose_eq k 2
  rw [show (3 - 1 : ℕ) = 2 from rfl, Nat.add_sub_cancel, hmul]
  omega

private theorem sum_cliqueFinset_filter_equiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (φ : G ≃g G) (m : ℕ) (i : V) (x : V → ℝ) :
    (∑ e ∈ (G.cliqueFinset m).filter (i ∈ ·), ∏ u ∈ e.erase i, x u) =
      ∑ e ∈ (G.cliqueFinset m).filter (φ i ∈ ·), ∏ u ∈ e.erase (φ i), x (φ.symm u) := by
  refine Finset.sum_bij (fun s _ ↦ s.image φ)
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hc, hi⟩
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hc
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_image_of_injective _ φ.injective, hc.2]⟩,
        Finset.mem_image_of_mem φ hi⟩
      rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
      exact φ.map_rel_iff.mpr (hc.1 hu' hv' fun h ↦ huv (congrArg φ h)))
    (fun _ _ _ _ h ↦ Finset.image_injective φ.injective h)
    (fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨hc, hφi⟩
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff] at hc
      refine ⟨t.image φ.symm, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_image_of_injective _ φ.symm.injective, hc.2]⟩,
        by simpa using Finset.mem_image_of_mem φ.symm hφi⟩, ?_⟩
      · rcases Finset.mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases Finset.mem_image.mp hv with ⟨v', hv', rfl⟩
        exact φ.symm.map_rel_iff.mpr (hc.1 hu' hv' fun h ↦ huv (congrArg φ.symm h))
      · rw [Finset.image_image]
        simp [Function.comp_def])
    (fun s _ ↦ by
      have her : (s.image φ).erase (φ i) = (s.erase i).image φ := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_image]
        exact ⟨fun ⟨hne, a, ha, hφa⟩ ↦ ⟨a, ⟨fun h ↦ hne (hφa ▸ congrArg φ h), ha⟩, hφa⟩,
          fun ⟨a, ⟨hne, ha⟩, hφa⟩ ↦ ⟨fun h ↦ hne (φ.injective (hφa.trans h)), a, ha, hφa⟩⟩
      rw [her, Finset.prod_image (fun a _ b _ h ↦ φ.injective h)]
      exact Finset.prod_congr rfl fun u _ ↦ by simp)

private theorem cliqueComplexIBMF_synchrony_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d r q : ℕ) (i : V)
    (hd : ((G.cliqueFinset 2).filter (i ∈ ·)).card = d)
    (hr : ((G.cliqueFinset 3).filter (i ∈ ·)).card = r)
    (hq : ((G.cliqueFinset 4).filter (i ∈ ·)).card = q) (τ β δ γ y : ℝ) :
    cliqueComplexIBMF G τ β δ γ (fun _ ↦ y) i = onePopQuarticField τ d β r δ q γ y := by
  have hsum : ∀ k : ℕ, (∑ e ∈ (G.cliqueFinset k).filter (i ∈ ·), ∏ _j ∈ e.erase i, y) =
      (((G.cliqueFinset k).filter (i ∈ ·)).card : ℝ) * y ^ (k - 1) := fun k ↦ by
    rw [Finset.sum_congr rfl fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨hc, hi⟩
        rw [Finset.prod_const, Finset.card_erase_of_mem hi,
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [cliqueComplexIBMF_apply, hsum 2, hsum 3, hsum 4, hd, hr, hq, onePopQuarticField_apply]
  ring

/-- Nonzero integer offset subsets `T ⊆ {-n, ..., n} \ {0}` of size `m` and diameter at most `n`,
indexing the `(m + 1)`-cliques of `ringLattice N n` containing vertex `i` via `z ↦ i + z` when
`(m + 1) * n < N`. -/
def ringOffsetCliques (n m : ℕ) : Finset (Finset ℤ) :=
  (((Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0).powersetCard m).filter
    (fun T ↦ ∀ x ∈ T, ∀ y ∈ T, (x - y).natAbs ≤ n)

/-- Exact node-level clique-complex IBMF equation on `ringLattice N n` (`1 ≤ n`, `4 * n < N`),
repairing the omitted straddling 3- and 4-cliques and left-side index misprint in Example 2.3. -/
theorem ringLattice_cliqueComplexIBMF_eq (N n : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 4 * n < N)
    (τ₂ τ₃ τ₄ γ : ℝ) (x : ZMod N → ℝ) (i : ZMod N) :
    cliqueComplexIBMF (ringLattice N n) τ₂ τ₃ τ₄ γ x i =
      τ₂ * (1 - x i) * ((∑ j ∈ Finset.Icc 1 n, x (i + (j : ZMod N))) +
        ∑ j ∈ Finset.Icc 1 n, x (i - (j : ZMod N))) +
      τ₃ * (1 - x i) * (∑ T ∈ ringOffsetCliques n 2, ∏ z ∈ T, x (i + (z : ZMod N))) +
      τ₄ * (1 - x i) * (∑ T ∈ ringOffsetCliques n 3, ∏ z ∈ T, x (i + (z : ZMod N))) -
      γ * x i := by
  have hshift : ∀ m, 1 ≤ m → m ≤ 3 →
      (∑ e ∈ ((ringLattice N n).cliqueFinset (m + 1)).filter (i ∈ ·), ∏ u ∈ e.erase i, x u) =
        ∑ T ∈ ringOffsetCliques n m, ∏ z ∈ T, x (i + (z : ZMod N)) := fun m hm1 hm3 ↦ by
    rw [sum_cliqueFinset_filter_equiv (ringLattice N n) (ringLatticeTransIso N n i) (m + 1) i x]
    have h0 : ringLatticeTransIso N n i i = 0 := add_neg_cancel i
    have hsymm : ∀ u : ZMod N, (ringLatticeTransIso N n i).symm u = i + u := fun u ↦ by
      change (Equiv.addRight (-i)).symm u = i + u
      simp [add_comm]
    have hNm : (m + 1) * n < N := by interval_cases m <;> omega
    rw [h0, sum_ringLattice_clique_zero_eq_offsets N n m hm1 hm3 hn hNm]
    refine Finset.sum_congr rfl fun T _ ↦ Finset.prod_congr rfl fun z _ ↦ ?_
    rw [hsymm]
  have hm1 : (∑ T ∈ ringOffsetCliques n 1, ∏ z ∈ T, x (i + (z : ZMod N))) =
      (∑ j ∈ Finset.Icc 1 n, x (i + (j : ZMod N))) +
        ∑ j ∈ Finset.Icc 1 n, x (i - (j : ZMod N)) := by
    let W : Finset ℤ := (Finset.Icc (-(n : ℤ)) (n : ℤ)).erase 0
    have h1 : ringOffsetCliques n 1 = W.image singleton := by
      ext T
      simp only [ringOffsetCliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      refine ⟨fun ⟨⟨hTW, hcard⟩, _⟩ ↦ ?_, fun ⟨z, hz, hTz⟩ ↦ ?_⟩
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hcard
        exact ⟨z, hTW (Finset.mem_singleton_self z), rfl⟩
      · subst hTz
        exact ⟨⟨Finset.singleton_subset_iff.mpr hz, Finset.card_singleton z⟩,
          fun a ha b hb ↦ by
            rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, sub_self]; simp⟩
    have hW_union : W = (Finset.Icc 1 n).image (Nat.cast : ℕ → ℤ) ∪
        (Finset.Icc 1 n).image (fun j : ℕ ↦ -(j : ℤ)) := by
      ext z
      simp only [W, mem_erase_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      refine ⟨fun ⟨hz0, hlo, hhi⟩ ↦ ?_, ?_⟩
      · by_cases hpos : 0 < z
        · exact Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨j, ⟨hj1, hjn⟩, rfl⟩ | ⟨j, ⟨hj1, hjn⟩, rfl⟩) <;>
          exact ⟨by omega, by omega, by omega⟩
    have hdisj : Disjoint ((Finset.Icc 1 n).image (Nat.cast : ℕ → ℤ))
        ((Finset.Icc 1 n).image (fun j : ℕ ↦ -(j : ℤ))) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨j₂, hj₂, heq⟩
      have := Finset.mem_Icc.mp hj₁
      have := Finset.mem_Icc.mp hj₂
      omega
    rw [h1, Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    simp only [Finset.prod_singleton]
    rw [hW_union, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
      Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective (neg_inj.mp h))]
    simp only [Int.cast_natCast, Int.cast_neg, sub_eq_add_neg]
  rw [cliqueComplexIBMF_apply, hshift 1 (by omega) (by omega), hshift 2 (by omega) (by omega),
    hshift 3 (by omega) (by omega), hm1]
  ring

/-- Homogeneous synchrony reduction on `ringLattice N n` (`1 ≤ n`, `4 * n < N`): at a uniform
state `x = fun _ ↦ y`, `cliqueComplexIBMF (ringLattice N n)` reduces to `onePopQuarticField` with
`d = 2 * n`, `r = 3 * (n * (n - 1) / 2)`, and `q = 4 * n.choose 3` (repairing Equation
`\eqref{eq:reg_ring_latt_up_to_sq}`). -/
theorem ringLattice_synchrony_eq (N n : ℕ) [NeZero N] (hn : 1 ≤ n) (hN : 4 * n < N)
    (τ β δ γ y : ℝ) (i : ZMod N) :
    cliqueComplexIBMF (ringLattice N n) τ β δ γ (fun _ ↦ y) i =
      onePopQuarticField τ ((2 * n : ℕ) : ℝ) β ((3 * (n * (n - 1) / 2) : ℕ) : ℝ) δ
        ((4 * n.choose 3 : ℕ) : ℝ) γ y :=
  cliqueComplexIBMF_synchrony_eq (ringLattice N n) _ _ _ i
    (ringLattice_edge_count N n hn (by omega) i)
    (ringLattice_triangle_count N n hn (by omega) i)
    (ringLattice_tetrahedron_count N n hn hN i) τ β δ γ y

/-- Explicit counterexample on `ringLattice 13 3` (`4 * 3 < 13`) with strictly positive rates
`τ₂ = τ₃ = τ₄ = γ = 1` and interior state `x = fun _ ↦ 1 / 2`: node `0` satisfies
`cliqueComplexIBMF (ringLattice 13 3) 1 1 1 1 x 0 = 19 / 8`, whereas Example 2.3 Equation `(2.4)`
gives `29 / 16` as printed (`15 / 8` even with the left 4-clique index direction corrected) and
Equation `(2.5)` gives `17 / 8`. -/
theorem ringLattice_eq24_counterexample :
    let x : ZMod 13 → ℝ := fun _ ↦ 1 / 2
    cliqueComplexIBMF (ringLattice 13 3) 1 1 1 1 x 0 = 19 / 8 ∧
      cliqueComplexIBMF (ringLattice 13 3) 1 1 1 1 x 0 ≠
        1 * (1 - x 0) * ((∑ j ∈ Finset.Icc (1 : ℕ) 3, x (0 + (j : ZMod 13))) +
          ∑ j ∈ Finset.Icc (1 : ℕ) 3, x (0 - (j : ZMod 13))) +
        1 * (1 - x 0) * ((∑ j ∈ Finset.Icc (1 : ℕ) 2, ∑ k ∈ Finset.Icc (j + 1) 3,
            x (0 + (j : ZMod 13)) * x (0 + (k : ZMod 13))) +
          ∑ j ∈ Finset.Icc (1 : ℕ) 2, ∑ k ∈ Finset.Icc (j + 1) 3,
            x (0 - (j : ZMod 13)) * x (0 - (k : ZMod 13))) +
        1 * (1 - x 0) * ((∑ j ∈ Finset.Icc (1 : ℕ) 1, ∑ k ∈ Finset.Icc (j + 1) 2,
            ∑ l ∈ Finset.Icc (k + 1) 3,
              x (0 + (j : ZMod 13)) * x (0 + (k : ZMod 13)) * x (0 + (l : ZMod 13))) +
          ∑ j ∈ Finset.Icc (-(3 - 2 : ℤ)) (-1), ∑ k ∈ Finset.Icc (-(3 - 1 : ℤ)) (j - 1),
            ∑ l ∈ Finset.Icc (k + 1) (-3),
              x (0 + (j : ZMod 13)) * x (0 + (k : ZMod 13)) * x (0 + (l : ZMod 13))) -
        1 * x 0 ∧
      cliqueComplexIBMF (ringLattice 13 3) 1 1 1 1 x 0 ≠
        onePopQuarticField 1 (2 * 3) 1 (3 * (3 - 1) + 1) 1 (3 * (3 - 1) * (3 - 2) / 3 + 2)
          1 (1 / 2) := by
  intro x
  have hval : cliqueComplexIBMF (ringLattice 13 3) 1 1 1 1 x 0 = 19 / 8 := by
    rw [ringLattice_synchrony_eq 13 3 (by decide) (by decide) 1 1 1 1 (1 / 2) 0,
      onePopQuarticField_apply]
    norm_num [Nat.choose]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide,
      show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, show Finset.Icc (1 : ℕ) 1 = {1} by decide,
      show Finset.Icc (-(3 - 2 : ℤ)) (-1) = {-1} by decide]
    simp only [x, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide, show Finset.Icc (3 : ℕ) 3 = {3} by decide,
      show Finset.Icc (2 : ℕ) 2 = {2} by decide,
      show Finset.Icc (-(3 - 1 : ℤ)) (-1 - 1) = {-2} by decide]
    simp only [Finset.sum_insert, Finset.mem_singleton, Nat.reduceEqDiff, not_false_eq_true,
      Finset.sum_singleton, show Finset.Icc (-2 + 1 : ℤ) (-3) = ∅ by decide, Finset.sum_empty]
    rw [show Finset.Icc (3 : ℕ) 3 = {3} by decide, Finset.sum_singleton]
    norm_num
  · rw [hval, onePopQuarticField_apply]
    norm_num

/-- Explicit counterexamples to the ring-lattice simplex counts `n * (n - 1) + 1` and
`n * (n - 1) * (n - 2) / 3 + 2` printed in Section 2.2(i) and Table 1 row (i): for `N = 10, n = 3`
each node belongs to `9 ≠ 7` triangles, and for `N = 9, n = 2` each node belongs to `0 ≠ 2`
tetrahedra. -/
theorem ringLattice_paper_count_counterexamples :
    (((ringLattice 10 3).cliqueFinset 3).filter ((0 : ZMod 10) ∈ ·)).card = 9 ∧
      (((ringLattice 10 3).cliqueFinset 3).filter ((0 : ZMod 10) ∈ ·)).card ≠
        3 * (3 - 1) + 1 ∧
    (((ringLattice 9 2).cliqueFinset 4).filter ((0 : ZMod 9) ∈ ·)).card = 0 ∧
      (((ringLattice 9 2).cliqueFinset 4).filter ((0 : ZMod 9) ∈ ·)).card ≠
        2 * (2 - 1) * (2 - 2) / 3 + 2 := by
  have htri := ringLattice_triangle_count 10 3 (by decide) (by decide) 0
  have htet := ringLattice_tetrahedron_count 9 2 (by decide) (by decide) 0
  exact ⟨htri, by omega, htet, by omega⟩

/-! ### 2. Toroidal 2D and 3D Lattice Instantiations (Table 1) -/

private theorem torus2D_clique_card_eq (G : SimpleGraph (ZMod 4 × ZMod 4)) [DecidableRel G.Adj]
    (hshift : ∀ a b c : ZMod 4 × ZMod 4, G.Adj (a + c) (b + c) ↔ G.Adj a b)
    (N0 : Finset (ZMod 4 × ZMod 4)) (hN0 : ∀ u, u ∈ N0 ↔ G.Adj (0, 0) u)
    (m : ℕ) (v : ZMod 4 × ZMod 4) :
    ((G.cliqueFinset (m + 1)).filter (v ∈ ·)).card =
      ((N0.powersetCard m).filter (fun s ↦ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y)).card := by
  let e : G ≃g G := { toEquiv := Equiv.addRight (-v), map_rel_iff' := fun {a b} ↦ hshift a b (-v) }
  rw [card_cliqueFinset_filter_equiv G e (m + 1) v, show e v = (0, 0) from add_neg_cancel v]
  refine Finset.card_bij (fun s _ ↦ s.erase (0, 0))
    (fun s hs ↦ by
      rcases Finset.mem_filter.mp hs with ⟨hc, hv₀⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun u hu ↦ (hN0 u).mpr
        ((SimpleGraph.mem_cliqueFinset_iff.mp hc).1 hv₀
          (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1.symm),
        by rw [Finset.card_erase_of_mem hv₀, (SimpleGraph.mem_cliqueFinset_iff.mp hc).2,
          Nat.add_sub_cancel]⟩, fun x hx y hy hxy ↦
          (SimpleGraph.mem_cliqueFinset_iff.mp hc).1
            (Finset.erase_subset _ _ hx) (Finset.erase_subset _ _ hy) hxy⟩)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by
      rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, h])
    (fun t ht ↦ by
      rcases Finset.mem_filter.mp ht with ⟨htp, htcl⟩
      have hv₀t : (0, 0) ∉ t := fun h ↦
        G.loopless.irrefl (0, 0) ((hN0 (0, 0)).mp ((Finset.mem_powersetCard.mp htp).1 h))
      exact ⟨insert (0, 0) t, Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨by rw [Finset.coe_insert, SimpleGraph.isClique_insert]
            exact ⟨htcl, fun u hu _ ↦ (hN0 u).mp ((Finset.mem_powersetCard.mp htp).1 hu)⟩,
         by rw [Finset.card_insert_of_notMem hv₀t, (Finset.mem_powersetCard.mp htp).2]⟩,
        Finset.mem_insert_self _ t⟩, Finset.erase_insert hv₀t⟩)

private lemma zmod4_step_symm {a b : ZMod 4} :
    (b - a = 1 ∨ b - a = 3) ↔ (a - b = 1 ∨ a - b = 3) := by fin_cases a <;> fin_cases b <;> decide

private lemma zmod4_near_symm {a b : ZMod 4} :
    (b - a = 0 ∨ b - a = 1 ∨ b - a = 3) ↔ (a - b = 0 ∨ a - b = 1 ∨ a - b = 3) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Nearest-neighbor 4-regular square lattice on the `4 × 4` discrete torus `ZMod 4 × ZMod 4`
(Section 2.2(iii), Table 1 row (iii)). -/
def torusSquareGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := (u.1 = v.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = 3)) ∨
    (u.2 = v.2 ∧ (v.1 - u.1 = 1 ∨ v.1 - u.1 = 3))
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, zmod4_step_symm.mp h2⟩)
    fun ⟨h2, h1⟩ ↦ Or.inr ⟨h2.symm, zmod4_step_symm.mp h1⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> simp only [sub_self] at h <;> revert h <;> decide⟩

instance : DecidableRel torusSquareGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 = v.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = 3)) ∨
    (u.2 = v.2 ∧ (v.1 - u.1 = 1 ∨ v.1 - u.1 = 3))))

/-- Adjacency characterization for `torusSquareGraph`. -/
@[simp, grind =]
theorem torusSquareGraph_adj (u v : ZMod 4 × ZMod 4) :
    torusSquareGraph.Adj u v ↔ (u.1 = v.1 ∧ (v.2 - u.2 = 1 ∨ v.2 - u.2 = 3)) ∨
      (u.2 = v.2 ∧ (v.1 - u.1 = 1 ∨ v.1 - u.1 = 3)) := Iff.rfl

/-- Exact 2-, 3-, and 4-clique counts `(d, r, q) = (4, 0, 0)` at each vertex `v` of
`torusSquareGraph` (confirming `d = 4 ≠ 6` against Table 1 row (iii)'s misprint). -/
theorem torusSquareGraph_counts (v : ZMod 4 × ZMod 4) :
    ((torusSquareGraph.cliqueFinset 2).filter (v ∈ ·)).card = 4 ∧
    ((torusSquareGraph.cliqueFinset 3).filter (v ∈ ·)).card = 0 ∧
    ((torusSquareGraph.cliqueFinset 4).filter (v ∈ ·)).card = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [torus2D_clique_card_eq torusSquareGraph (fun a b c ↦ by simp [torusSquareGraph_adj])
      {(0, 1), (0, 3), (1, 0), (3, 0)} (fun u ↦ by fin_cases u <;> decide)] <;> decide

/-- Explicit counterexample on `torusSquareGraph` with `τ = β = δ = γ = 1` and `y = 1 / 2`:
`cliqueComplexIBMF torusSquareGraph 1 1 1 1 (fun _ ↦ 1 / 2) (0, 0) = 1 / 2 ≠ 1`, refuting the
misprinted degree `6` (`(6 τ - γ) y - 6 τ y²`) in Table 1, row (iii). -/
theorem torusSquareGraph_table1_counterexample :
    cliqueComplexIBMF torusSquareGraph 1 1 1 1 (fun _ ↦ 1 / 2) (0, 0) = 1 / 2 ∧
      cliqueComplexIBMF torusSquareGraph 1 1 1 1 (fun _ ↦ 1 / 2) (0, 0) ≠
        (1 * 6 - 1) * (1 / 2 : ℝ) - 1 * 6 * (1 / 2 : ℝ) ^ 2 := by
  obtain ⟨hd, hr, hq⟩ := torusSquareGraph_counts (0, 0)
  rw [cliqueComplexIBMF_synchrony_eq torusSquareGraph 4 0 0 (0, 0) hd hr hq 1 1 1 1 (1 / 2),
    onePopQuarticField_apply]
  norm_num

/-- Six-regular triangular lattice on the `4 × 4` discrete torus `ZMod 4 × ZMod 4`
(Section 2.2(ii), Table 1 row (ii)). -/
def torusTriangularGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := (v - u) ∈ ({(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} :
    Finset (ZMod 4 × ZMod 4))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel torusTriangularGraph.Adj := fun u v ↦ inferInstanceAs
  (Decidable ((v - u) ∈ ({(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} :
    Finset (ZMod 4 × ZMod 4))))

/-- Adjacency characterization for `torusTriangularGraph`. -/
@[simp, grind =]
theorem torusTriangularGraph_adj (u v : ZMod 4 × ZMod 4) :
    torusTriangularGraph.Adj u v ↔
      (v - u) ∈ ({(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} :
        Finset (ZMod 4 × ZMod 4)) := Iff.rfl

/-- Exact 2-, 3-, and 4-clique counts `(d, r, q) = (6, 6, 0)` at each vertex `v` of
`torusTriangularGraph` (Section 2.2(ii), Table 1 row (ii)). -/
theorem torusTriangularGraph_counts (v : ZMod 4 × ZMod 4) :
    ((torusTriangularGraph.cliqueFinset 2).filter (v ∈ ·)).card = 6 ∧
    ((torusTriangularGraph.cliqueFinset 3).filter (v ∈ ·)).card = 6 ∧
    ((torusTriangularGraph.cliqueFinset 4).filter (v ∈ ·)).card = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [torus2D_clique_card_eq torusTriangularGraph
    (fun a b c ↦ by simp [torusTriangularGraph_adj])
    {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)} (fun u ↦ by fin_cases u <;> decide)] <;> decide

/-- Eight-regular King's graph (square lattice with both diagonals) on the `4 × 4` discrete
torus `ZMod 4 × ZMod 4` (Section 2.2(iv), Table 1 row (iv)). -/
def torusKingGraph : SimpleGraph (ZMod 4 × ZMod 4) where
  Adj u v := u ≠ v ∧ (v.1 - u.1 = 0 ∨ v.1 - u.1 = 1 ∨ v.1 - u.1 = 3) ∧
    (v.2 - u.2 = 0 ∨ v.2 - u.2 = 1 ∨ v.2 - u.2 = 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, zmod4_near_symm.mp h.2.1, zmod4_near_symm.mp h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel torusKingGraph.Adj := fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧
  (v.1 - u.1 = 0 ∨ v.1 - u.1 = 1 ∨ v.1 - u.1 = 3) ∧
  (v.2 - u.2 = 0 ∨ v.2 - u.2 = 1 ∨ v.2 - u.2 = 3)))

/-- Adjacency characterization for `torusKingGraph`. -/
@[simp, grind =]
theorem torusKingGraph_adj (u v : ZMod 4 × ZMod 4) :
    torusKingGraph.Adj u v ↔ u ≠ v ∧ (v.1 - u.1 = 0 ∨ v.1 - u.1 = 1 ∨ v.1 - u.1 = 3) ∧
      (v.2 - u.2 = 0 ∨ v.2 - u.2 = 1 ∨ v.2 - u.2 = 3) := Iff.rfl

/-- Exact 2-, 3-, and 4-clique counts `(d, r, q) = (8, 12, 4)` at each vertex `v` of
`torusKingGraph` (Section 2.2(iv), Table 1 row (iv)). -/
theorem torusKingGraph_counts (v : ZMod 4 × ZMod 4) :
    ((torusKingGraph.cliqueFinset 2).filter (v ∈ ·)).card = 8 ∧
    ((torusKingGraph.cliqueFinset 3).filter (v ∈ ·)).card = 12 ∧
    ((torusKingGraph.cliqueFinset 4).filter (v ∈ ·)).card = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [torus2D_clique_card_eq torusKingGraph
    (fun a b c ↦ by simp [torusKingGraph_adj])
    {(0, 1), (0, 3), (1, 0), (3, 0), (1, 1), (1, 3), (3, 1), (3, 3)}
    (fun u ↦ by fin_cases u <;> decide)] <;> decide

/-- Rank-4 simplicial complex on `ZMod 4 × ZMod 4` formed by all cliques of
`torusTriangularGraph` (Table 1 row (ii)): `(d, r, q) = (6, 6, 0)`. -/
@[expose] noncomputable def torusTriangularComplex :
    TauCeti.HypergraphComplex 4 (ZMod 4 × ZMod 4) :=
  TauCeti.HypergraphComplex.ofPreAbstractSimplicialComplex
    torusTriangularGraph.cliqueComplex.toPreAbstractSimplicialComplex (Set.toFinite _)

/-- Exact 2-, 3-, and 4-face counts `(d, r, q) = (6, 6, 0)` incident to each vertex `v` in
`torusTriangularComplex`. -/
theorem torusTriangularComplex_counts (v : ZMod 4 × ZMod 4) :
    ((torusTriangularComplex.faces 2 (by decide)).filter (v ∈ ·)).card = 6 ∧
    ((torusTriangularComplex.faces 3 (by decide)).filter (v ∈ ·)).card = 6 ∧
    ((torusTriangularComplex.faces 4 (by decide)).filter (v ∈ ·)).card = 0 := by
  dsimp only [torusTriangularComplex]
  rw [faces_cliqueComplex_eq_cliqueFinset torusTriangularGraph 2 (by decide) (by decide),
    faces_cliqueComplex_eq_cliqueFinset torusTriangularGraph 3 (by decide) (by decide),
    faces_cliqueComplex_eq_cliqueFinset torusTriangularGraph 4 (by decide) (by decide)]
  exact torusTriangularGraph_counts v

/-- Rank-4 simplicial complex on `ZMod 4 × ZMod 4` formed by all cliques of `torusKingGraph`
(Table 1 row (iv)): `(d, r, q) = (8, 12, 4)`. -/
@[expose] noncomputable def torusDiagonalSquareComplex :
    TauCeti.HypergraphComplex 4 (ZMod 4 × ZMod 4) :=
  TauCeti.HypergraphComplex.ofPreAbstractSimplicialComplex
    torusKingGraph.cliqueComplex.toPreAbstractSimplicialComplex (Set.toFinite _)

/-- Exact 2-, 3-, and 4-face counts `(d, r, q) = (8, 12, 4)` incident to each vertex `v` in
`torusDiagonalSquareComplex`. -/
theorem torusDiagonalSquareComplex_counts (v : ZMod 4 × ZMod 4) :
    ((torusDiagonalSquareComplex.faces 2 (by decide)).filter (v ∈ ·)).card = 8 ∧
    ((torusDiagonalSquareComplex.faces 3 (by decide)).filter (v ∈ ·)).card = 12 ∧
    ((torusDiagonalSquareComplex.faces 4 (by decide)).filter (v ∈ ·)).card = 4 := by
  dsimp only [torusDiagonalSquareComplex]
  rw [faces_cliqueComplex_eq_cliqueFinset torusKingGraph 2 (by decide) (by decide),
    faces_cliqueComplex_eq_cliqueFinset torusKingGraph 3 (by decide) (by decide),
    faces_cliqueComplex_eq_cliqueFinset torusKingGraph 4 (by decide) (by decide)]
  exact torusKingGraph_counts v

private def cubicEdge2 (w : ZMod 3 × ZMod 3 × ZMod 3) (k : Fin 3) :
    Finset (ZMod 3 × ZMod 3 × ZMod 3) :=
  if k.1 = 0 then {w, w + (1, 0, 0)}
  else if k.1 = 1 then {w, w + (0, 1, 0)}
  else {w, w + (0, 0, 1)}

private def cubicSq4 (w : ZMod 3 × ZMod 3 × ZMod 3) (k : Fin 3) :
    Finset (ZMod 3 × ZMod 3 × ZMod 3) :=
  if k.1 = 0 then {w, w + (1, 0, 0), w + (0, 1, 0), w + (1, 1, 0)}
  else if k.1 = 1 then {w, w + (0, 1, 0), w + (0, 0, 1), w + (0, 1, 1)}
  else {w, w + (1, 0, 0), w + (0, 0, 1), w + (1, 0, 1)}

private def cubicEdgesFinset : Finset (Finset (ZMod 3 × ZMod 3 × ZMod 3)) :=
  (Finset.univ : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3)).image fun p ↦ cubicEdge2 p.1 p.2

private def cubicSquaresFinset : Finset (Finset (ZMod 3 × ZMod 3 × ZMod 3)) :=
  (Finset.univ : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3)).image fun p ↦ cubicSq4 p.1 p.2

/-- Periodic 3D cubic lattice hypergraph on `ZMod 3 × ZMod 3 × ZMod 3` with unit 2-edges and unit
square 4-hyperedges (Section 2.2(v), Table 1 row (v)): `(d, r, q) = (6, 0, 12)`. -/
def torusCubicHypergraph : Hypergraph (ZMod 3 × ZMod 3 × ZMod 3) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f : Finset (ZMod 3 × ZMod 3 × ZMod 3),
    f ∈ cubicEdgesFinset ∪ cubicSquaresFinset ∧ (f : Set _) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mem_torusCubicHypergraph_edgeSet (e : Set (ZMod 3 × ZMod 3 × ZMod 3)) :
    e ∈ E(torusCubicHypergraph) ↔ ∃ f : Finset (ZMod 3 × ZMod 3 × ZMod 3),
      f ∈ cubicEdgesFinset ∪ cubicSquaresFinset ∧ (f : Set _) = e := Iff.rfl

private lemma mem_cubicEdgesFinset_card {f : Finset (ZMod 3 × ZMod 3 × ZMod 3)}
    (hf : f ∈ cubicEdgesFinset) : f.card = 2 := by
  rcases Finset.mem_image.mp hf with ⟨⟨w, ⟨k, hk⟩⟩, _, rfl⟩
  interval_cases k <;> simp only [cubicEdge2, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  · exact (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3, ({u, u + (1, 0, 0)} : Finset _).card = 2) w
  · exact (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3, ({u, u + (0, 1, 0)} : Finset _).card = 2) w
  · exact (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3, ({u, u + (0, 0, 1)} : Finset _).card = 2) w

private lemma mem_cubicSquaresFinset_card {f : Finset (ZMod 3 × ZMod 3 × ZMod 3)}
    (hf : f ∈ cubicSquaresFinset) : f.card = 4 := by
  rcases Finset.mem_image.mp hf with ⟨⟨w, ⟨k, hk⟩⟩, _, rfl⟩
  interval_cases k <;> simp only [cubicSq4, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff]
  · exact (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3,
      ({u, u + (1, 0, 0), u + (0, 1, 0), u + (1, 1, 0)} : Finset _).card = 4) w
  · exact (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3,
      ({u, u + (0, 1, 0), u + (0, 0, 1), u + (0, 1, 1)} : Finset _).card = 4) w
  · exact (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3,
      ({u, u + (1, 0, 0), u + (0, 0, 1), u + (1, 0, 1)} : Finset _).card = 4) w

private lemma filter_mem_card_le {α : Type*} [AddCommGroup α] [DecidableEq α]
    (S : Finset (Finset α)) (u v : α) (hS : ∀ e ∈ S, e.image (· + (v - u)) ∈ S) :
    (S.filter (u ∈ ·)).card ≤ (S.filter (v ∈ ·)).card :=
  Finset.card_le_card_of_injOn (Finset.image (· + (v - u)))
    (fun e he ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS e (Finset.mem_filter.mp he).1,
       Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp he).2, add_sub_cancel u v⟩⟩))
    (fun _ _ _ _ h ↦ Finset.image_injective (add_left_injective (v - u)) h)

private lemma filter_image_eq {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (p : β → Prop) [DecidablePred p] :
    (s.image f).filter p = (s.filter (fun x ↦ p (f x))).image f := by
  ext y; simp only [Finset.mem_filter, Finset.mem_image]
  exact ⟨fun ⟨⟨x, hx, hfx⟩, hy⟩ ↦ ⟨x, ⟨hx, hfx ▸ hy⟩, hfx⟩,
    fun ⟨x, ⟨hx, hy⟩, hfx⟩ ↦ ⟨⟨x, hx, hfx⟩, hfx ▸ hy⟩⟩

private lemma torusCubic_inj_of_shift
    (f : ZMod 3 × ZMod 3 × ZMod 3 → Fin 3 → Finset (ZMod 3 × ZMod 3 × ZMod 3))
    (hf : ∀ w k u, (f w k).image (· + u) = f (w + u) k)
    (h0 : ∀ u : ZMod 3 × ZMod 3 × ZMod 3, ∀ k₁ k₂ : Fin 3,
      f (0, 0, 0) k₁ = f u k₂ → u = (0, 0, 0) ∧ k₁ = k₂) :
    Function.Injective (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ f p.1 p.2) := by
  rintro ⟨w₁, k₁⟩ ⟨w₂, k₂⟩ h
  have him : (f w₁ k₁).image (· + (-w₁)) = (f w₂ k₂).image (· + (-w₁)) := congrArg _ h
  rw [hf, hf, show w₁ + (-w₁) = (0, 0, 0) from add_neg_cancel w₁] at him
  obtain ⟨hu, hk⟩ := h0 (w₂ + (-w₁)) k₁ k₂ him
  have hw : w₁ = w₂ := ((eq_neg_of_add_eq_zero_left hu).trans (neg_neg w₁)).symm
  exact Prod.ext hw hk

private lemma torusCubic_count_eq
    (f : ZMod 3 × ZMod 3 × ZMod 3 → Fin 3 → Finset (ZMod 3 × ZMod 3 × ZMod 3))
    (hf : ∀ w k u, (f w k).image (· + u) = f (w + u) k)
    (hinj : Function.Injective (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ f p.1 p.2))
    (S : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3))
    (hS : Finset.univ.filter (fun q : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦
      (0, 0, 0) ∈ f q.1 q.2) = S) (v : ZMod 3 × ZMod 3 × ZMod 3) :
    ((Finset.univ.image (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ f p.1 p.2)).filter
      (v ∈ ·)).card = S.card := by
  let E := Finset.univ.image (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ f p.1 p.2)
  have hs : ∀ u w, ∀ e ∈ E, e.image (· + (w - u)) ∈ E := fun u w e he ↦ by
    rcases Finset.mem_image.mp he with ⟨⟨p, k⟩, _, rfl⟩
    exact Finset.mem_image.mpr ⟨(p + (w - u), k), Finset.mem_univ _, (hf p k (w - u)).symm⟩
  have h0 : (E.filter ((0, 0, 0) ∈ ·)).card = S.card := by
    change ((Finset.univ.image
      (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ f p.1 p.2)).filter
      ((0, 0, 0) ∈ ·)).card = S.card
    rw [filter_image_eq, hS, Finset.card_image_of_injective _ hinj]
  rw [← h0]
  exact Nat.le_antisymm (filter_mem_card_le E v _ (hs v _))
    (filter_mem_card_le E _ v (hs _ v))

private lemma cubicEdge2_shift (w u : ZMod 3 × ZMod 3 × ZMod 3) (k : Fin 3) :
    (cubicEdge2 w k).image (· + u) = cubicEdge2 (w + u) k := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> simp only [cubicEdge2, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
    Finset.image_insert, Finset.image_singleton, add_right_comm]

private lemma cubicSq4_shift (w u : ZMod 3 × ZMod 3 × ZMod 3) (k : Fin 3) :
    (cubicSq4 w k).image (· + u) = cubicSq4 (w + u) k := by
  rcases k with ⟨k, hk⟩
  interval_cases k <;> simp only [cubicSq4, ↓reduceIte, Nat.one_ne_zero, Nat.reduceEqDiff,
    Finset.image_insert, Finset.image_singleton, add_right_comm]

private lemma cubicEdge2_origin_mem_iff (w : ZMod 3 × ZMod 3 × ZMod 3) (k : Fin 3) :
    (0, 0, 0) ∈ cubicEdge2 w k ↔
      (w, k) ∈ ({((0, 0, 0), 0), ((2, 0, 0), 0), ((0, 0, 0), 1), ((0, 2, 0), 1),
        ((0, 0, 0), 2), ((0, 0, 2), 2)} : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3)) := by
  revert w k; decide

private lemma cubicSq4_origin_mem_iff (w : ZMod 3 × ZMod 3 × ZMod 3) (k : Fin 3) :
    (0, 0, 0) ∈ cubicSq4 w k ↔
      (w, k) ∈ ({((0, 0, 0), 0), ((2, 0, 0), 0), ((0, 2, 0), 0), ((2, 2, 0), 0), ((0, 0, 0), 1),
        ((0, 2, 0), 1), ((0, 0, 2), 1), ((0, 2, 2), 1), ((0, 0, 0), 2), ((2, 0, 0), 2),
        ((0, 0, 2), 2), ((2, 0, 2), 2)} : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3)) := by
  revert w k; decide

/-- Exact hyperedge order condition and 2-, 3-, and 4-hyperedge counts `(d, r, q) = (6, 0, 12)`
at each vertex `v` of `torusCubicHypergraph` (Section 2.2(v), Table 1 row (v)). -/
theorem torusCubicHypergraph_counts (v : ZMod 3 × ZMod 3 × ZMod 3) :
    (∀ e ∈ E(torusCubicHypergraph), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4) ∧
    ((uniformSubhypergraph torusCubicHypergraph 2).edges.filter (v ∈ ·)).card = 6 ∧
    ((uniformSubhypergraph torusCubicHypergraph 3).edges.filter (v ∈ ·)).card = 0 ∧
    ((uniformSubhypergraph torusCubicHypergraph 4).edges.filter (v ∈ ·)).card = 12 := by
  have hmem : ∀ f : Finset (ZMod 3 × ZMod 3 × ZMod 3),
      (f : Set _) ∈ E(torusCubicHypergraph) ↔ f ∈ cubicEdgesFinset ∪ cubicSquaresFinset := fun f ↦
    ⟨fun h ↦ by rcases (mem_torusCubicHypergraph_edgeSet _).mp h with ⟨g, hg, hgf⟩
                exact Finset.coe_injective hgf ▸ hg,
     fun hf ↦ (mem_torusCubicHypergraph_edgeSet _).mpr ⟨f, hf, rfl⟩⟩
  have h2 : (uniformSubhypergraph torusCubicHypergraph 2).edges = cubicEdgesFinset := by
    ext f; rw [mem_uniformSubhypergraph_edges, hmem, Finset.mem_union]
    refine ⟨?_, fun hf ↦ ⟨Or.inl hf, mem_cubicEdgesFinset_card hf⟩⟩
    rintro ⟨hf | hf, hcard⟩
    · exact hf
    · exact absurd (hcard.symm.trans (mem_cubicSquaresFinset_card hf)) (by decide)
  have h3 : (uniformSubhypergraph torusCubicHypergraph 3).edges = ∅ := by
    ext f; simp only [mem_uniformSubhypergraph_edges, hmem, Finset.mem_union,
      Finset.notMem_empty, iff_false, not_and]
    rintro (hf | hf) hcard
    · exact absurd (hcard.symm.trans (mem_cubicEdgesFinset_card hf)) (by decide)
    · exact absurd (hcard.symm.trans (mem_cubicSquaresFinset_card hf)) (by decide)
  have h4 : (uniformSubhypergraph torusCubicHypergraph 4).edges = cubicSquaresFinset := by
    ext f; rw [mem_uniformSubhypergraph_edges, hmem, Finset.mem_union]
    refine ⟨?_, fun hf ↦ ⟨Or.inr hf, mem_cubicSquaresFinset_card hf⟩⟩
    rintro ⟨hf | hf, hcard⟩
    · exact absurd (hcard.symm.trans (mem_cubicEdgesFinset_card hf)) (by decide)
    · exact hf
  have hinj2 : Function.Injective
      (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ cubicEdge2 p.1 p.2) :=
    torusCubic_inj_of_shift cubicEdge2 (fun w k u ↦ cubicEdge2_shift w u k)
      (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3, ∀ k₁ k₂ : Fin 3,
        cubicEdge2 (0, 0, 0) k₁ = cubicEdge2 u k₂ → u = (0, 0, 0) ∧ k₁ = k₂)
  have hinj4 : Function.Injective
      (fun p : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦ cubicSq4 p.1 p.2) :=
    torusCubic_inj_of_shift cubicSq4 (fun w k u ↦ cubicSq4_shift w u k)
      (by decide : ∀ u : ZMod 3 × ZMod 3 × ZMod 3, ∀ k₁ k₂ : Fin 3,
        cubicSq4 (0, 0, 0) k₁ = cubicSq4 u k₂ → u = (0, 0, 0) ∧ k₁ = k₂)
  have hS2 : Finset.univ.filter (fun q : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦
      (0, 0, 0) ∈ cubicEdge2 q.1 q.2) =
      ({((0, 0, 0), 0), ((2, 0, 0), 0), ((0, 0, 0), 1), ((0, 2, 0), 1),
        ((0, 0, 0), 2), ((0, 0, 2), 2)} : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3)) :=
    Finset.ext fun ⟨w, k⟩ ↦ by simpa using cubicEdge2_origin_mem_iff w k
  have hS4 : Finset.univ.filter (fun q : (ZMod 3 × ZMod 3 × ZMod 3) × Fin 3 ↦
      (0, 0, 0) ∈ cubicSq4 q.1 q.2) =
      ({((0, 0, 0), 0), ((2, 0, 0), 0), ((0, 2, 0), 0), ((2, 2, 0), 0), ((0, 0, 0), 1),
        ((0, 2, 0), 1), ((0, 0, 2), 1), ((0, 2, 2), 1), ((0, 0, 0), 2), ((2, 0, 0), 2),
        ((0, 0, 2), 2), ((2, 0, 2), 2)} : Finset ((ZMod 3 × ZMod 3 × ZMod 3) × Fin 3)) :=
    Finset.ext fun ⟨w, k⟩ ↦ by simpa using cubicSq4_origin_mem_iff w k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    rcases (mem_torusCubicHypergraph_edgeSet e).mp he with ⟨f, hf, rfl⟩
    rw [Set.ncard_coe_finset]
    rcases Finset.mem_union.mp hf with hf2 | hf4
    · exact Or.inl (mem_cubicEdgesFinset_card hf2)
    · exact Or.inr (Or.inr (mem_cubicSquaresFinset_card hf4))
  · rw [h2]
    exact torusCubic_count_eq cubicEdge2 (fun w k u ↦ cubicEdge2_shift w u k) hinj2 _ hS2 v
  · simp [h3]
  · rw [h4]
    exact torusCubic_count_eq cubicSq4 (fun w k u ↦ cubicSq4_shift w u k) hinj4 _ hS4 v

/-- Synchronized endemic bistability on `torusCubicHypergraph`: with 4-body rate `δ = 1 / 3`
(`C₄ = 4`), `C₃ = 0`, `γ = 1`, the synchronized IBMF dynamics reduces to
`quarticField (6 * τ) 0 4 1` and admits two fold points and two linearly stable positive endemic
equilibria in `(0, 1)`. -/
theorem torusCubicHypergraph_synchrony_bistable (τ : ℝ) :
    (∀ y : ℝ, ∀ v : ZMod 3 × ZMod 3 × ZMod 3,
      hypergraphOrderIBMF torusCubicHypergraph
        (fun k ↦ if k = 2 then τ else if k = 4 then 1 / 3 else 0) 1 (fun _ ↦ y) v =
        quarticField (τ * 6) 0 4 1 y) ∧
    (∃ yFold₁ ∈ Set.Ioo 0 (quarticInflectionPoint 4 1),
      ∃ yFold₂ ∈ Set.Ioo (quarticInflectionPoint 4 1) 1,
        deriv (quarticBranchParam 0 4 1) yFold₁ = 0 ∧
        deriv (quarticBranchParam 0 4 1) yFold₂ = 0 ∧
        ∀ C₂ ∈ Set.Ioo (max 1 (quarticBranchParam 0 4 1 yFold₂))
            (quarticBranchParam 0 4 1 yFold₁),
          ∃ y₁ ∈ Set.Ioo 0 yFold₁, ∃ y₂ ∈ Set.Ioo yFold₁ yFold₂, ∃ y₃ ∈ Set.Ioo yFold₂ 1,
            {y ∈ Set.Ico (0 : ℝ) 1 | quarticField C₂ 0 4 1 y = 0} = {0, y₁, y₂, y₃} ∧
            deriv (quarticField C₂ 0 4 1) y₁ < 0 ∧
            0 < deriv (quarticField C₂ 0 4 1) y₂ ∧
            deriv (quarticField C₂ 0 4 1) y₃ < 0) := by
  refine ⟨fun y v ↦ ?_, ?_⟩
  · obtain ⟨hord, h2, h3, h4⟩ := torusCubicHypergraph_counts v
    rw [synchrony_hypergraphOrderIBMF_eq torusCubicHypergraph hord
      (fun k ↦ if k = 2 then τ else if k = 4 then 1 / 3 else 0) 1 6 0 12
      (fun w ↦ (torusCubicHypergraph_counts w).2.1)
      (fun w ↦ (torusCubicHypergraph_counts w).2.2.1)
      (fun w ↦ (torusCubicHypergraph_counts w).2.2.2) y v,
      onePopQuarticField_eq_quarticField]
    norm_num
  · obtain ⟨yF₁, hyF₁, yF₂, hyF₂, hd1, hd2, _, _, htri⟩ := cubicLattice_bistable_at_one_third
    exact ⟨yF₁, hyF₁, yF₂, hyF₂, hd1, hd2, fun C₂ hC₂ ↦ by
      obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hset, _, hs1, hs2, hs3⟩ := htri C₂ hC₂
      exact ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hset, hs1, hs2, hs3⟩⟩

/-! ### 3. Minimal Non-Simplicial 4-Node Hypergraph (Example 2.2) -/

private def exampleEdgesFinset : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powersetCard 2 ∪
    ({{0, 1, 2}, {0, 2, 3}, {0, 1, 2, 3}} : Finset (Finset (Fin 4)))

/-- Four-vertex non-simplicial hypergraph from Example 2.2:
all 6 pairs, 2 triangles `{{0, 1, 2}, {0, 2, 3}}`, and 1 four-vertex hyperedge `{{0, 1, 2, 3}}`.
-/
def exampleHypGraph : Hypergraph (Fin 4) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ f : Finset (Fin 4), f ∈ exampleEdgesFinset ∧ (f : Set (Fin 4)) = e}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma mem_exampleHypGraph_edgeSet (e : Set (Fin 4)) :
    e ∈ E(exampleHypGraph) ↔ ∃ f : Finset (Fin 4), f ∈ exampleEdgesFinset ∧ (f : Set (Fin 4)) = e :=
  Iff.rfl

/-- Exact node-`0` IBMF equation for `exampleHypGraph` (Example 2.2), showing the quadratic
infection pressure is `x 1 * x 2 + x 2 * x 3` (repairing `x₂ x₃ + x₂ x₄`). -/
theorem exampleHypGraph_ibmf_zero (τ : ℕ → ℝ) (γ : ℝ) (x : Fin 4 → ℝ) :
    hypergraphOrderIBMF exampleHypGraph τ γ x 0 =
      (1 - x 0) * (τ 2 * (x 1 + x 2 + x 3) + τ 3 * (x 1 * x 2 + x 2 * x 3) +
        τ 4 * (x 1 * x 2 * x 3)) - γ * x 0 := by
  have hmem : ∀ f : Finset (Fin 4),
      (f : Set (Fin 4)) ∈ E(exampleHypGraph) ↔ f ∈ exampleEdgesFinset := fun f ↦
    ⟨fun h ↦ by rcases (mem_exampleHypGraph_edgeSet _).mp h with ⟨g, hg, hgf⟩
                exact Finset.coe_injective hgf ▸ hg,
     fun hf ↦ (mem_exampleHypGraph_edgeSet _).mpr ⟨f, hf, rfl⟩⟩
  have hord : ∀ e ∈ E(exampleHypGraph), e.ncard = 2 ∨ e.ncard = 3 ∨ e.ncard = 4 := by
    have hall : ∀ f ∈ exampleEdgesFinset, f.card = 2 ∨ f.card = 3 ∨ f.card = 4 := by decide
    intro e he
    rcases (mem_exampleHypGraph_edgeSet e).mp he with ⟨f, hf, rfl⟩
    rw [Set.ncard_coe_finset]
    exact hall f hf
  have hf2 : (uniformSubhypergraph exampleHypGraph 2).edges.filter ((0 : Fin 4) ∈ ·) =
      {{0, 1}, {0, 2}, {0, 3}} := by
    ext f; rw [Finset.mem_filter, mem_uniformSubhypergraph_edges, hmem]; revert f; decide
  have hf3 : (uniformSubhypergraph exampleHypGraph 3).edges.filter ((0 : Fin 4) ∈ ·) =
      {{0, 1, 2}, {0, 2, 3}} := by
    ext f; rw [Finset.mem_filter, mem_uniformSubhypergraph_edges, hmem]; revert f; decide
  have hf4 : (uniformSubhypergraph exampleHypGraph 4).edges.filter ((0 : Fin 4) ∈ ·) =
      {{0, 1, 2, 3}} := by
    ext f; rw [Finset.mem_filter, mem_uniformSubhypergraph_edges, hmem]; revert f; decide
  rw [hypergraphOrderIBMF_eq_uniform_sums exampleHypGraph hord τ γ x 0, hf2, hf3, hf4]
  have hp1 : (∏ j ∈ ({0, 1} : Finset (Fin 4)).erase 0, x j) = x 1 := by
    rw [show ({0, 1} : Finset (Fin 4)).erase 0 = {1} by decide, Finset.prod_singleton]
  have hp2 : (∏ j ∈ ({0, 2} : Finset (Fin 4)).erase 0, x j) = x 2 := by
    rw [show ({0, 2} : Finset (Fin 4)).erase 0 = {2} by decide, Finset.prod_singleton]
  have hp3 : (∏ j ∈ ({0, 3} : Finset (Fin 4)).erase 0, x j) = x 3 := by
    rw [show ({0, 3} : Finset (Fin 4)).erase 0 = {3} by decide, Finset.prod_singleton]
  have ht1 : (∏ j ∈ ({0, 1, 2} : Finset (Fin 4)).erase 0, x j) = x 1 * x 2 := by
    rw [show ({0, 1, 2} : Finset (Fin 4)).erase 0 = {1, 2} by decide,
      Finset.prod_pair (by decide)]
  have ht2 : (∏ j ∈ ({0, 2, 3} : Finset (Fin 4)).erase 0, x j) = x 2 * x 3 := by
    rw [show ({0, 2, 3} : Finset (Fin 4)).erase 0 = {2, 3} by decide,
      Finset.prod_pair (by decide)]
  have hs1 : (∏ j ∈ ({0, 1, 2, 3} : Finset (Fin 4)).erase 0, x j) = x 1 * x 2 * x 3 := by
    rw [show ({0, 1, 2, 3} : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
      Finset.prod_insert (by decide), Finset.prod_pair (by decide), mul_assoc]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide), Finset.sum_singleton,
    hp1, hp2, hp3, ht1, ht2, hs1]
  ring

/-- Explicit counterexample at `x = ![1 / 4, 3 / 4, 1 / 4, 3 / 4]` (`τ = fun _ ↦ 1`, `γ = 1`)
showing `hypergraphOrderIBMF exampleHypGraph τ γ x 0 = 371 / 256 ≠ 443 / 256`, refuting the
misprinted `x₂ x₃ + x₂ x₄` term in Example 2.2. -/
theorem exampleHypGraph_paper_typo_counterexample :
    let x : Fin 4 → ℝ := ![1 / 4, 3 / 4, 1 / 4, 3 / 4]
    hypergraphOrderIBMF exampleHypGraph (fun _ ↦ 1) 1 x 0 = 371 / 256 ∧
      hypergraphOrderIBMF exampleHypGraph (fun _ ↦ 1) 1 x 0 ≠
        (1 - x 0) * (1 * (x 1 + x 2 + x 3) + 1 * (x 1 * x 2 + x 1 * x 3) +
          1 * (x 1 * x 2 * x 3)) - 1 * x 0 := by
  intro x
  rw [exampleHypGraph_ibmf_zero]
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end Papers.arxiv_2410_15330

end
