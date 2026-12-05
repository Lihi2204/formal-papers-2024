module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2401_05696.Basic

import PaperLib.Combinatorics.VertexSpan.Metric
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Connected Graphs with General Position Number Equal to Two

Characterization of finite connected simple graphs whose general position number (equivalently,
the degree of the general position polynomial) equals `2`: precisely the `4`-cycle `C_4` and the
path graphs `P_n` with `n ≥ 2`. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_05696.generalPositionNum_pathGraph_one`
- `Papers.arxiv_2401_05696.isGeneralPositionSet_pathGraph_iff`
- `Papers.arxiv_2401_05696.isGeneralPositionSet_pathGraph_finset_iff`
- `Papers.arxiv_2401_05696.generalPositionNum_pathGraph`
- `Papers.arxiv_2401_05696.generalPositionNum_cycleGraph_four`
- `Papers.arxiv_2401_05696.three_le_generalPositionNum_cycleGraph_of_ne_four`
- `Papers.arxiv_2401_05696.degree_le_two_of_generalPositionNum_le_two`
- `Papers.arxiv_2401_05696.connected_generalPositionNum_eq_two_iff`
- `Papers.arxiv_2401_05696.connected_natDegree_generalPositionPoly_eq_two_iff`

## Source correspondence

- `main.tex`:
  - Section 2 (`sec:basics`, line 111): `connected_generalPositionNum_eq_two_iff` and
    `connected_natDegree_generalPositionPoly_eq_two_iff` (characterization of connected graphs
    with $\gp(G) = 2$, cited from Chandran et al., 2016, Theorem 2.10).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section PathGraphs

/-- The single-vertex path graph has general position number `1`. -/
theorem generalPositionNum_pathGraph_one : generalPositionNum (pathGraph 1) = 1 := by
  have hle : generalPositionNum (pathGraph 1) ≤ 1 := by
    simpa using generalPositionNum_le_card (pathGraph 1)
  have hge : 1 ≤ generalPositionNum (pathGraph 1) := one_le_generalPositionNum (pathGraph 1)
  omega

/-- A vertex subset of a path graph is in general position if and only if it contains no strictly
increasing triple. -/
theorem isGeneralPositionSet_pathGraph_iff {n : ℕ} {S : Set (Fin n)} :
    IsGeneralPositionSet (pathGraph n) S ↔
      ∀ u v w : Fin n, u ∈ S → v ∈ S → w ∈ S → u < v → v < w → False := by
  rw [isGeneralPositionSet_iff_dist]
  refine ⟨fun hS u v w hu hv hw huv hvw ↦ ?_, fun hord u v w hu hv hw huv huw hvw ⟨_, hd⟩ ↦ ?_⟩
  · apply hS hu hw hv (ne_of_lt (huv.trans hvw)) (ne_of_lt huv) (ne_of_gt hvw)
    refine ⟨preconnected_pathGraph n u w, ?_⟩
    simp only [dist_pathGraph_eq_natDist, Nat.dist]
    have h1 : u.val < v.val := huv
    have h2 : v.val < w.val := hvw
    omega
  · simp only [dist_pathGraph_eq_natDist, Nat.dist] at hd
    have huv' : u.val ≠ v.val := Fin.val_ne_of_ne huv
    have huw' : u.val ≠ w.val := Fin.val_ne_of_ne huw
    have hvw' : v.val ≠ w.val := Fin.val_ne_of_ne hvw
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · have h1 : u.val < v.val := hlt
      exact hord u w v hu hw hv (by exact Fin.mk_lt_mk.mpr (by omega))
        (by exact Fin.mk_lt_mk.mpr (by omega))
    · have h1 : v.val < u.val := hgt
      exact hord v w u hv hw hu (by exact Fin.mk_lt_mk.mpr (by omega))
        (by exact Fin.mk_lt_mk.mpr (by omega))

/-- A finite vertex subset of a path graph is in general position if and only if it has
cardinality at most `2`. -/
theorem isGeneralPositionSet_pathGraph_finset_iff {n : ℕ} {S : Finset (Fin n)} :
    IsGeneralPositionSet (pathGraph n) (S : Set (Fin n)) ↔ S.card ≤ 2 := by
  refine ⟨fun hS ↦ ?_, isGeneralPositionSet_of_card_le_two⟩
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  have hord := isGeneralPositionSet_pathGraph_iff.mp hS
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact hord a b c ha hb hc h1 h2
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · exact hord a c b ha hc hb h3 h2
      · exact hord c a b hc ha hb h3 h1
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · exact hord b a c hb ha hc h1 h2
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact hord b c a hb hc ha h3 h2
      · exact hord c b a hc hb ha h3 h1

/-- Every path graph on at least `2` vertices has general position number `2`. -/
theorem generalPositionNum_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    generalPositionNum (pathGraph n) = 2 := by
  refine le_antisymm ?_ (two_le_generalPositionNum (pathGraph n) (by simpa using hn))
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_generalPositionNum (pathGraph n)
  rw [← hcard]
  exact isGeneralPositionSet_pathGraph_finset_iff.mp hS

end PathGraphs

section CycleGraphs

private lemma isGeneralPositionSet_triple_of_dist {V : Type*} {G : SimpleGraph V}
    {a b c : V}
    (h1 : G.dist a c + G.dist c b ≠ G.dist a b)
    (h2 : G.dist a b + G.dist b c ≠ G.dist a c)
    (h3 : G.dist b a + G.dist a c ≠ G.dist b c) :
    IsGeneralPositionSet G ({a, b, c} : Set V) := by
  have h1' : G.dist b c + G.dist c a ≠ G.dist b a := by
    rwa [SimpleGraph.dist_comm (u := b) (v := c), SimpleGraph.dist_comm (u := c) (v := a),
      SimpleGraph.dist_comm (u := b) (v := a), add_comm]
  have h2' : G.dist c b + G.dist b a ≠ G.dist c a := by
    rwa [SimpleGraph.dist_comm (u := c) (v := b), SimpleGraph.dist_comm (u := b) (v := a),
      SimpleGraph.dist_comm (u := c) (v := a), add_comm]
  have h3' : G.dist c a + G.dist a b ≠ G.dist c b := by
    rwa [SimpleGraph.dist_comm (u := c) (v := a), SimpleGraph.dist_comm (u := a) (v := b),
      SimpleGraph.dist_comm (u := c) (v := b), add_comm]
  rw [isGeneralPositionSet_iff_dist]
  rintro u v w hu hv hw huv huw hvw ⟨_, hd⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv hw
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl
  all_goals first
    | exact huv rfl
    | exact huw rfl
    | exact hvw rfl
    | exact h1 hd
    | exact h2 hd
    | exact h3 hd
    | exact h1' hd
    | exact h2' hd
    | exact h3' hd

private lemma cycleDist_four_triple (a b c : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    min (c - a).val (a - c).val + min (b - c).val (c - b).val = min (b - a).val (a - b).val ∨
    min (b - a).val (a - b).val + min (c - b).val (b - c).val = min (c - a).val (a - c).val ∨
    min (a - b).val (b - a).val + min (c - a).val (a - c).val = min (c - b).val (b - c).val := by
  revert a b c
  decide

/-- The `4`-cycle has general position number `2`. -/
theorem generalPositionNum_cycleGraph_four : generalPositionNum (cycleGraph 4) = 2 := by
  refine le_antisymm ?_ (two_le_generalPositionNum (cycleGraph 4) (by simp))
  obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_generalPositionNum (cycleGraph 4)
  rw [← hcard]
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  have hdist := isGeneralPositionSet_iff_dist.mp hS
  rcases cycleDist_four_triple a b c hab hac hbc with h1 | h2 | h3
  · apply hdist ha hb hc hab hac hbc
    refine ⟨preconnected_cycleGraph a b, ?_⟩
    simpa only [dist_cycleGraph, cycleDist_def] using h1
  · apply hdist ha hc hb hac hab hbc.symm
    refine ⟨preconnected_cycleGraph a c, ?_⟩
    simpa only [dist_cycleGraph, cycleDist_def] using h2
  · apply hdist hb hc ha hbc hab.symm hac.symm
    refine ⟨preconnected_cycleGraph b c, ?_⟩
    simpa only [dist_cycleGraph, cycleDist_def] using h3

private lemma cycleDist_of_le {m : ℕ} {i j : Fin m} (h : i.val ≤ j.val) :
    cycleDist m i j = min (j.val - i.val) (m - (j.val - i.val)) := by
  rw [cycleDist_def]
  rcases eq_or_lt_of_le h with heq | hlt
  · have hij : i = j := Fin.ext heq
    subst hij
    have : NeZero m := i.neZero
    simp
  · have h1 : (j - i).val = j.val - i.val := Fin.coe_sub_iff_le.mpr h
    have h2 : (i - j).val = m - (j.val - i.val) := by
      have := Fin.coe_sub_iff_lt.mpr (show i < j from hlt)
      omega
    rw [h1, h2]

/-- Every cycle graph `C_m` with `m ≥ 3` and `m ≠ 4` has general position number at least `3`. -/
theorem three_le_generalPositionNum_cycleGraph_of_ne_four {m : ℕ} (hm : 3 ≤ m) (hne : m ≠ 4) :
    3 ≤ generalPositionNum (cycleGraph m) := by
  by_cases hm3 : m = 3
  · subst hm3
    have hclique : (cycleGraph 3).IsClique (Finset.univ : Finset (Fin 3)) := by
      intro u _ v _ huv
      rw [cycleGraph_three_eq_top]
      exact huv
    simpa using card_le_generalPositionNum (G := cycleGraph 3) (S := Finset.univ)
      (IsClique.isGeneralPositionSet hclique)
  · have hm5 : 5 ≤ m := by omega
    by_cases hodd : m % 2 = 1
    · set k := m / 2
      have hk2 : 2 ≤ k := by omega
      have hm_eq : m = 2 * k + 1 := by omega
      let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨k, by omega⟩
      let c : Fin m := ⟨k + 1, by omega⟩
      have hab : a ≠ b := by
        intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hac : a ≠ c := by
        intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
      have hbc : b ≠ c := by
        intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
      have hdab : (cycleGraph m).dist a b = k := by
        rw [dist_cycleGraph, cycleDist_of_le (by dsimp [a, b]; omega)]
        dsimp [a, b]; omega
      have hdac : (cycleGraph m).dist a c = k := by
        rw [dist_cycleGraph, cycleDist_of_le (by dsimp [a, c]; omega)]
        dsimp [a, c]; omega
      have hdbc : (cycleGraph m).dist b c = 1 := by
        rw [dist_cycleGraph, cycleDist_of_le (by dsimp [b, c]; omega)]
        dsimp [b, c]; omega
      have hgp :
          IsGeneralPositionSet (cycleGraph m) (({a, b, c} : Finset (Fin m)) : Set (Fin m)) := by
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        refine isGeneralPositionSet_triple_of_dist ?_ ?_ ?_
        · rw [hdac, SimpleGraph.dist_comm (u := c) (v := b), hdbc, hdab]; omega
        · rw [hdab, hdbc, hdac]; omega
        · rw [SimpleGraph.dist_comm (u := b) (v := a), hdab, hdac, hdbc]; omega
      have hcard : ({a, b, c} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hac]
      simpa [hcard] using card_le_generalPositionNum (G := cycleGraph m) hgp
    · set k := m / 2
      have hk3 : 3 ≤ k := by omega
      have hm_eq : m = 2 * k := by omega
      let a : Fin m := ⟨0, by omega⟩
      let b : Fin m := ⟨k - 1, by omega⟩
      let c : Fin m := ⟨k + 1, by omega⟩
      have hab : a ≠ b := by
        intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
      have hac : a ≠ c := by
        intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
      have hbc : b ≠ c := by
        intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
      have hdab : (cycleGraph m).dist a b = k - 1 := by
        rw [dist_cycleGraph, cycleDist_of_le (by dsimp [a, b]; omega)]
        dsimp [a, b]; omega
      have hdac : (cycleGraph m).dist a c = k - 1 := by
        rw [dist_cycleGraph, cycleDist_of_le (by dsimp [a, c]; omega)]
        dsimp [a, c]; omega
      have hdbc : (cycleGraph m).dist b c = 2 := by
        rw [dist_cycleGraph, cycleDist_of_le (by dsimp [b, c]; omega)]
        dsimp [b, c]; omega
      have hgp :
          IsGeneralPositionSet (cycleGraph m) (({a, b, c} : Finset (Fin m)) : Set (Fin m)) := by
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
        refine isGeneralPositionSet_triple_of_dist ?_ ?_ ?_
        · rw [hdac, SimpleGraph.dist_comm (u := c) (v := b), hdbc, hdab]; omega
        · rw [hdab, hdbc, hdac]; omega
        · rw [SimpleGraph.dist_comm (u := b) (v := a), hdab, hdac, hdbc]; omega
      have hcard : ({a, b, c} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
        simp [hab, hac]
      simpa [hcard] using card_le_generalPositionNum (G := cycleGraph m) hgp

end CycleGraphs

section DegreeAndClassification

private lemma not_triangle_of_gp_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    (hgp : generalPositionNum G ≤ 2) {v x y : V}
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : G.Adj x y) : False := by
  classical
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := G.ne_of_adj hvy
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hclique : G.IsClique (({v, x, y} : Finset V) : Set V) := by
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact (hab rfl).elim
      | exact hvx
      | exact hvy
      | exact hxy
      | exact hvx.symm
      | exact hvy.symm
      | exact hxy.symm
  have hcard : ({v, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy_ne]
    simp [hvx_ne, hvy_ne]
  have hle := card_le_generalPositionNum (IsClique.isGeneralPositionSet hclique)
  omega

/-- Every vertex in a finite graph with general position number at most `2` has degree at most
`2`. -/
theorem degree_le_two_of_generalPositionNum_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hgp : generalPositionNum G ≤ 2) (v : V) :
    G.degree v ≤ 2 := by
  classical
  by_contra hgt
  push Not at hgt
  have hcard_nb : 2 < (G.neighborFinset v).card := by
    simpa [G.card_neighborFinset_eq_degree] using hgt
  obtain ⟨u, hu, w, hw, z, hz, huw, huz, hwz⟩ := Finset.two_lt_card.mp hcard_nb
  let S : Finset V := {u, w, z}
  have hS_card : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hwz]
    simp [huw, huz]
  have hS_not_gp : ¬ IsGeneralPositionSet G (S : Set V) := by
    intro hS_gp
    have := card_le_generalPositionNum hS_gp
    omega
  rw [isGeneralPositionSet_iff_dist] at hS_not_gp
  push Not at hS_not_gp
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, _, hdist⟩ := hS_not_gp
  have hS_sub : ∀ x ∈ (S : Set V), G.Adj v x := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_neighborFinset G v x).mp hu
    · exact (mem_neighborFinset G v x).mp hw
    · exact (mem_neighborFinset G v x).mp hz
  have hva : G.Adj v a := hS_sub a ha
  have hvb : G.Adj v b := hS_sub b hb
  have hvc : G.Adj v c := hS_sub c hc
  have hdab : G.dist a b ≤ 2 :=
    (dist_le (Walk.cons hva.symm (Walk.cons hvb Walk.nil))).trans_eq rfl
  have hrac : G.Reachable a c :=
    ⟨Walk.cons hva.symm (Walk.cons hvc Walk.nil)⟩
  have hrcb : G.Reachable c b :=
    ⟨Walk.cons hvc.symm (Walk.cons hvb Walk.nil)⟩
  have hdac_pos : 0 < G.dist a c := hrac.pos_dist_of_ne hac
  have hdcb_pos : 0 < G.dist c b := hrcb.pos_dist_of_ne hbc.symm
  have hdac_one : G.dist a c = 1 := by omega
  have hadj_ac : G.Adj a c := dist_eq_one_iff_adj.mp hdac_one
  exact not_triangle_of_gp_le_two hgp hva hvc hadj_ac

private lemma walk_mem_range_of_closed {V W : Type*} {G : SimpleGraph V} {f : W → V}
    (hclosed : ∀ x y, x ∈ Set.range f → G.Adj x y → y ∈ Set.range f)
    {a b : V} (w : G.Walk a b) (ha : a ∈ Set.range f) : b ∈ Set.range f := by
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)

private lemma nonempty_iso_cycleGraph_of_copy_of_degree_le_two
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ x, G.degree x ≤ 2)
    {k : ℕ} (f : Copy (cycleGraph (k + 3)) G) :
    Nonempty (G ≃g cycleGraph (k + 3)) := by
  have hnb : ∀ i : Fin (k + 3),
      ((cycleGraph (k + 3)).neighborFinset i).map f.toEmbedding = G.neighborFinset (f i) := by
    intro i
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      rw [mem_neighborFinset] at hj ⊢
      exact f.toHom.map_adj hj
    · rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        cycleGraph_degree_three_le]
      exact hdeg (f i)
  have hclosed : ∀ x y, x ∈ Set.range f → G.Adj x y → y ∈ Set.range f := by
    rintro _ y ⟨i, rfl⟩ hadj
    have hy : y ∈ G.neighborFinset (f i) := (mem_neighborFinset G (f i) y).mpr hadj
    rw [← hnb i, Finset.mem_map] at hy
    obtain ⟨j, _, rfl⟩ := hy
    exact ⟨j, rfl⟩
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨w⟩ := hconn (f 0) y
    exact walk_mem_range_of_closed hclosed w ⟨0, rfl⟩
  have hmap_adj : ∀ {i j : Fin (k + 3)}, G.Adj (f i) (f j) ↔ (cycleGraph (k + 3)).Adj i j := by
    intro i j
    refine ⟨fun hadj ↦ ?_, f.toHom.map_adj⟩
    have hj : f j ∈ G.neighborFinset (f i) := (mem_neighborFinset G (f i) (f j)).mpr hadj
    rw [← hnb i, Finset.mem_map] at hj
    obtain ⟨j', hj', heq⟩ := hj
    have hjj : j' = j := f.injective heq
    subst hjj
    exact (mem_neighborFinset (cycleGraph (k + 3)) i j').mp hj'
  let e : cycleGraph (k + 3) ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨f.injective, hsurj⟩
      map_rel_iff' := hmap_adj }
  exact ⟨e.symm⟩

/-- A finite connected simple graph has general position number `2` if and only if it is
isomorphic to the `4`-cycle `C_4` or to a path graph `P_n` with `n ≥ 2`. -/
theorem connected_generalPositionNum_eq_two_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    generalPositionNum G = 2 ↔
      Nonempty (G ≃g cycleGraph 4) ∨ ∃ n ≥ 2, Nonempty (G ≃g pathGraph n) := by
  refine ⟨fun hgp ↦ ?_, fun h ↦ ?_⟩
  · classical
    let _ : Fintype V := Fintype.ofFinite V
    have hdeg : ∀ v : V, G.degree v ≤ 2 :=
      degree_le_two_of_generalPositionNum_le_two hgp.le
    by_cases hacyc : G.IsAcyclic
    · have htree : G.IsTree := ⟨hconn, hacyc⟩
      have hcard : 2 ≤ Fintype.card V := by
        have := generalPositionNum_le_card G
        rw [Nat.card_eq_fintype_card] at this
        omega
      exact Or.inr ⟨Fintype.card V, hcard, htree.nonempty_iso_pathGraph_of_degree_le_two hdeg⟩
    · obtain ⟨v, p, hp⟩ := not_isAcyclic_iff_exists_isCycle.mp hacyc
      have h3 : 3 ≤ p.length := hp.three_le_length
      obtain ⟨k, hk⟩ : ∃ k, p.length = k + 3 := ⟨p.length - 3, by omega⟩
      have hcont : cycleGraph (k + 3) ⊑ G :=
        (cycleGraph_isContained_iff (by omega)).mpr ⟨v, p, hp, hk⟩
      obtain ⟨f⟩ := hcont
      obtain ⟨e⟩ := nonempty_iso_cycleGraph_of_copy_of_degree_le_two hconn hdeg f
      have hgp_c : generalPositionNum (cycleGraph (k + 3)) = 2 := by
        rw [← Iso.generalPositionNum_eq e, hgp]
      have h4 : k + 3 = 4 := by
        by_contra hne
        have := three_le_generalPositionNum_cycleGraph_of_ne_four (by omega : 3 ≤ k + 3) hne
        omega
      rw [h4] at e
      exact Or.inl ⟨e⟩
  · rcases h with h1 | ⟨n, hn, h2⟩
    · obtain ⟨e⟩ := h1
      rw [Iso.generalPositionNum_eq e, generalPositionNum_cycleGraph_four]
    · obtain ⟨e⟩ := h2
      rw [Iso.generalPositionNum_eq e, generalPositionNum_pathGraph hn]

/-- A finite connected simple graph has general position polynomial of degree `2` if and only if
it is isomorphic to the `4`-cycle `C_4` or to a path graph `P_n` with `n ≥ 2`. -/
theorem connected_natDegree_generalPositionPoly_eq_two_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    (generalPositionPoly G).natDegree = 2 ↔
      Nonempty (G ≃g cycleGraph 4) ∨ ∃ n ≥ 2, Nonempty (G ≃g pathGraph n) := by
  rw [natDegree_generalPositionPoly, connected_generalPositionNum_eq_two_iff hconn]

end DegreeAndClassification

end Papers.arxiv_2401_05696
