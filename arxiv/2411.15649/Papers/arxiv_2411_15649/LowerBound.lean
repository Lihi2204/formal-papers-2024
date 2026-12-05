module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ji Zeng, "3-uniform monotone
   paths and multicolor Ramsey numbers", arXiv:2411.15649, https://arxiv.org/abs/2411.15649.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2411_15649.OrderedHypergraph

import Mathlib.Data.Finset.Sort

/-!
# Multicolor Ramsey Lower Bounds via Jump Graphs and Power Paths

This module establishes the multicolor clique Ramsey lower bounds in terms of ordered `3`-uniform
Ramsey numbers of monotone paths, monotone paths with jumps, and power paths:

1. **Jump graph `jumpGraph`**: given a jump set `J : Finset (Fin k)`, `jumpGraph J` is the simple
   graph on `Fin k` whose edges are all consecutive pairs `(i, i + 1)` together with all skip
   edges `(w - 1, w + 1)` for `w ∈ J`.
2. **Non-increasing edge-coloring triangle lemma (`exists_mono_triangle_jumpGraph`)**: any
   `Fin n`-edge-labeling of `jumpGraph J` associated to a monotone path with `n` jumps that is
   non-increasing along every `3`-hyperedge `(u, v, w)` forces a monochromatic triangle in
   `jumpGraph J`.
3. **Lower bound against monotone paths with `n` jumps**: for `1 ≤ n`,
   `multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤ orderedRamseyFamily 3 (monotonePath (n + 2))
   (IsMonotonePathWithJumps n)`.
4. **Lower bound against power paths**: for `3 ≤ m` and `3 ≤ n`,
   `multicolorCliqueRamsey (fun _ : Fin n ↦ m) ≤ orderedHypergraphRamsey 3 (monotonePath (n + 2))
   (powerPath (m + 1) (m * n))`.

## Main declarations

- `Papers.arxiv_2411_15649.jumpGraph`, `Papers.arxiv_2411_15649.jumpGraph_def`,
  `Papers.arxiv_2411_15649.jumpGraph_adj`, `Papers.arxiv_2411_15649.jumpGraph_adj_of_lt`
- `Papers.arxiv_2411_15649.isMonotonePathWithJumps_one_monotonePath_three`,
  `Papers.arxiv_2411_15649.exists_isMonotonePathWithJumps`
- `Papers.arxiv_2411_15649.exists_mono_triangle_jumpGraph`
- `Papers.arxiv_2411_15649.multicolorCliqueRamsey_three_le_orderedRamseyFamily`
- `Papers.arxiv_2411_15649.multicolorCliqueRamsey_le_orderedHypergraphRamsey_powerPath`
-/

@[expose] public section

namespace Papers.arxiv_2411_15649

/-! ### 1. Jump graphs and nonemptiness of `IsMonotonePathWithJumps` -/

section JumpGraph

/-- The jump graph `G_H` on `Fin k` associated to a jump set `J`: vertices `u` and `v` are
adjacent iff they are distinct and either consecutive (`|u - v| = 1`) or bracket some jump
`w ∈ J` (`{u, v} = {w - 1, w + 1}`). -/
def jumpGraph {k : ℕ} (J : Finset (Fin k)) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧
    ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
      ∃ w ∈ J, (w.1 = u.1 + 1 ∧ v.1 = u.1 + 2) ∨
        (w.1 = v.1 + 1 ∧ u.1 = v.1 + 2))
  symm := ⟨by
    rintro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with (h | h) | ⟨w, hw, h | h⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨w, hw, Or.inr h⟩
    · exact Or.inr ⟨w, hw, Or.inl h⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `jumpGraph`. -/
lemma jumpGraph_def {k : ℕ} (J : Finset (Fin k)) :
    jumpGraph J =
      { Adj := fun u v ↦ u ≠ v ∧
          ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
            ∃ w ∈ J, (w.1 = u.1 + 1 ∧ v.1 = u.1 + 2) ∨
              (w.1 = v.1 + 1 ∧ u.1 = v.1 + 2)),
        symm := ⟨fun _ _ h ↦ (jumpGraph J).symm.symm _ _ h⟩,
        loopless := ⟨fun _ h ↦ (jumpGraph J).loopless.irrefl _ h⟩ } := by
  ext u v
  rfl

/-- Adjacency characterization for `jumpGraph J`. -/
@[simp, grind =]
lemma jumpGraph_adj {k : ℕ} (J : Finset (Fin k)) (u v : Fin k) :
    (jumpGraph J).Adj u v ↔
      u ≠ v ∧
        ((u.1 + 1 = v.1 ∨ v.1 + 1 = u.1) ∨
          ∃ w ∈ J, (w.1 = u.1 + 1 ∧ v.1 = u.1 + 2) ∨
            (w.1 = v.1 + 1 ∧ u.1 = v.1 + 2)) := Iff.rfl

/-- Ordered adjacency characterization for `jumpGraph J` when `u < v`. -/
lemma jumpGraph_adj_of_lt {k : ℕ} {J : Finset (Fin k)} {u v : Fin k} (huv : u < v) :
    (jumpGraph J).Adj u v ↔
      u.1 + 1 = v.1 ∨ ∃ w ∈ J, w.1 = u.1 + 1 ∧ v.1 = u.1 + 2 := by
  rw [jumpGraph_adj]
  have hlt : u.1 < v.1 := huv
  constructor
  · rintro ⟨_, (h | h) | ⟨w, hw, h | h⟩⟩
    · exact Or.inl h
    · omega
    · exact Or.inr ⟨w, hw, h⟩
    · omega
  · rintro (h | ⟨w, hw, h⟩)
    · exact ⟨huv.ne, Or.inl (Or.inl h)⟩
    · exact ⟨huv.ne, Or.inr ⟨w, hw, Or.inl h⟩⟩

/-- At `n = 1`, `monotonePath 3` is a monotone path with `1` jump, witnessed by `J = {1}`. -/
theorem isMonotonePathWithJumps_one_monotonePath_three :
    IsMonotonePathWithJumps 1 (monotonePath 3) := by
  rw [isMonotonePathWithJumps_iff]
  refine ⟨({1} : Finset (Fin 3)), by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [monotonePath_def]
  · intro v hv
    simp only [Finset.mem_singleton] at hv
    subst hv
    decide
  · intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv
    subst hu hv
    decide
  · intro v hv h2 _
    simp only [Finset.mem_singleton] at hv
    subst hv
    exfalso
    omega
  · intro v hv _ h2
    simp only [Finset.mem_singleton] at hv
    subst hv
    exfalso
    omega
  · intro v h1 h2 _ _
    exfalso
    omega

/-- For every `n ≥ 1`, the family `IsMonotonePathWithJumps n` is nonempty. -/
theorem exists_isMonotonePathWithJumps (n : ℕ) (hn : 1 ≤ n) :
    ∃ (k : ℕ) (H : TauCeti.UniformHypergraph 3 (Fin k)), IsMonotonePathWithJumps n H := by
  by_cases hn1 : n = 1
  · subst hn1
    exact ⟨3, monotonePath 3, isMonotonePathWithJumps_one_monotonePath_three⟩
  · exact ⟨3 * n, powerPath 4 (3 * n), powerPath_four_mem_jumps n (by omega)⟩

end JumpGraph

/-! ### 2. Inductive key claim on `jumpGraph J` -/

section JumpGraphClaim

private lemma map_triple {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (a b c : α) :
    ({a, b, c} : Finset α).map f = {f a, f b, f c} := by
  rw [Finset.map_eq_image, Finset.image_insert, Finset.image_insert, Finset.image_singleton]

private lemma image_triple {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (a b c : α) :
    ({a, b, c} : Finset α).image f = {f a, f b, f c} := by
  rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]

private lemma tightPathEdge_three_eq {k i : ℕ} (hi : i + 3 ≤ k) :
    TauCeti.UniformHypergraph.tightPathEdge 3 k i =
      ({⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩} : Finset (Fin k)) := by
  ext x
  simp only [TauCeti.UniformHypergraph.mem_tightPathEdge_iff, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma tightPathEdge_three_map_castLE {w k i : ℕ} (hwk : w ≤ k) (hi : i + 3 ≤ w) :
    (TauCeti.UniformHypergraph.tightPathEdge 3 w i).map (Fin.castLEEmb hwk) =
      TauCeti.UniformHypergraph.tightPathEdge 3 k i := by
  rw [tightPathEdge_three_eq hi, tightPathEdge_three_eq (by omega), map_triple]
  rfl

private lemma jumpGraph_propagate_to_pred {k : ℕ}
    {H : TauCeti.UniformHypergraph 3 (Fin k)} {J : Finset (Fin k)}
    (hpath : (TauCeti.UniformHypergraph.tightPath 3 k).edges ⊆ H.edges)
    (hright : ∀ v ∈ J, ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < k,
      ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges)
    {w x₀ : Fin k} (hx₀ : x₀.1 = w.1 - 1)
    {χ : (jumpGraph J).EdgeLabeling ℕ} {c : ℕ}
    (hcmin : ∀ ⦃a b : Fin k⦄ (hab : (jumpGraph J).Adj a b), c ≤ χ.get a b hab)
    (hχ : ∀ ⦃u v z : Fin k⦄ (_huv : u < v) (_hvz : v < z),
      ({u, v, z} : Finset (Fin k)) ∈ H.edges →
      ∀ (hxy : (jumpGraph J).Adj u v) (hyz : (jumpGraph J).Adj v z),
        χ.get v z hyz ≤ χ.get u v hxy) :
    ∀ (d : ℕ) {u v : Fin k}, u < v → v.1 ≤ x₀.1 → x₀.1 - v.1 = d →
      ∀ (huv : (jumpGraph J).Adj u v), χ.get u v huv = c →
      ∃ (u' : Fin k) (hux : (jumpGraph J).Adj u' x₀), u' < x₀ ∧ χ.get u' x₀ hux = c := by
  intro d
  induction d with
  | zero =>
    intro u v huv hvle hd h_uv hcol
    have hveq : v = x₀ := Fin.ext (by omega)
    subst hveq
    exact ⟨u, h_uv, huv, hcol⟩
  | succ d ih =>
    intro u v huv hvle hd h_uv hcol
    have hvlt : v.1 < x₀.1 := by omega
    let v' : Fin k := ⟨v.1 + 1, by omega⟩
    have hvv' : v < v' := Fin.lt_def.mpr (by dsimp [v']; omega)
    have h_vv' : (jumpGraph J).Adj v v' :=
      (jumpGraph_adj_of_lt hvv').mpr (Or.inl (by dsimp [v']))
    have hedge : ({u, v, v'} : Finset (Fin k)) ∈ H.edges := by
      rcases (jumpGraph_adj_of_lt huv).mp h_uv with hu1 | ⟨z, hzJ, hzu, hzv⟩
      · have htp : ({u, v, v'} : Finset (Fin k)) =
            TauCeti.UniformHypergraph.tightPathEdge 3 k u.1 := by
          rw [tightPathEdge_three_eq (by omega)]
          ext a
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp [v']
          omega
        rw [htp]
        exact hpath (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr
          ⟨u.1, by omega, rfl⟩)
      · have hz1 : 1 ≤ z.1 := by omega
        have hz2 : z.1 + 2 < k := by omega
        have he_eq : ({u, v, v'} : Finset (Fin k)) =
            {⟨z.1 - 1, by omega⟩, ⟨z.1 + 1, by omega⟩, ⟨z.1 + 2, hz2⟩} := by
          ext a
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp [v']
          omega
        rw [he_eq]
        exact hright z hzJ hz1 hz2
    have hle : χ.get v v' h_vv' ≤ χ.get u v h_uv := hχ huv hvv' hedge h_uv h_vv'
    have hge : c ≤ χ.get v v' h_vv' := hcmin h_vv'
    have hcol' : χ.get v v' h_vv' = c := le_antisymm (hle.trans_eq hcol) hge
    exact ih hvv' (by dsimp [v']; omega) (by dsimp [v']; omega) h_vv' hcol'

private lemma exists_mono_triangle_jumpGraph_aux :
    ∀ (n : ℕ), 1 ≤ n → ∀ {k : ℕ} {H : TauCeti.UniformHypergraph 3 (Fin k)}
      {J : Finset (Fin k)} (C : Finset ℕ),
      C.card ≤ n →
      J.card = n →
      (TauCeti.UniformHypergraph.tightPath 3 k).edges ⊆ H.edges →
      (∀ v ∈ J, 0 < v.1 ∧ v.1 + 1 < k) →
      (∀ u ∈ J, ∀ v ∈ J, u.1 + 1 ≠ v.1) →
      (∀ v ∈ J, ∀ h2 : 2 ≤ v.1, ∀ hv1 : v.1 + 1 < k,
        ({⟨v.1 - 2, by omega⟩, ⟨v.1 - 1, by omega⟩,
          ⟨v.1 + 1, hv1⟩} : Finset (Fin k)) ∈ H.edges) →
      (∀ v ∈ J, ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < k,
        ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩,
          ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges) →
      (∀ v : Fin k, ∀ h1 : 2 ≤ v.1, ∀ h2 : v.1 + 2 < k,
        ⟨v.1 - 1, by omega⟩ ∈ J → ⟨v.1 + 1, by omega⟩ ∈ J →
          ({⟨v.1 - 2, by omega⟩, v, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges) →
      ∀ (χ : (jumpGraph J).EdgeLabeling ℕ),
      (∀ (e : (jumpGraph J).edgeSet), χ e ∈ C) →
      (∀ ⦃u v w : Fin k⦄, u < v → v < w →
        ({u, v, w} : Finset (Fin k)) ∈ H.edges →
        ∀ (hxy : (jumpGraph J).Adj u v) (hyz : (jumpGraph J).Adj v w),
          χ.get v w hyz ≤ χ.get u v hxy) →
      ∃ (x y z : Fin k) (hxy : (jumpGraph J).Adj x y) (hyz : (jumpGraph J).Adj y z)
        (hxz : (jumpGraph J).Adj x z), x < y ∧ y < z ∧
          χ.get x y hxy = χ.get y z hyz ∧ χ.get y z hyz = χ.get x z hxz := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro k H J C hC hJcard hpath hbounds hnonadj hleft hright hmid χ hmem hχ
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    rcases hJne with ⟨v, hv⟩
    obtain ⟨hv0, hv1⟩ := hbounds v hv
    let x : Fin k := ⟨v.1 - 1, by omega⟩
    let z : Fin k := ⟨v.1 + 1, hv1⟩
    have hxy_lt : x < v := Fin.lt_def.mpr (by dsimp [x]; omega)
    have hyz_lt : v < z := Fin.lt_def.mpr (by dsimp [z]; omega)
    have hxz_lt : x < z := hxy_lt.trans hyz_lt
    have hxy : (jumpGraph J).Adj x v :=
      (jumpGraph_adj_of_lt hxy_lt).mpr (Or.inl (by dsimp [x]; omega))
    have hyz : (jumpGraph J).Adj v z :=
      (jumpGraph_adj_of_lt hyz_lt).mpr (Or.inl rfl)
    have hxz : (jumpGraph J).Adj x z :=
      (jumpGraph_adj_of_lt hxz_lt).mpr
        (Or.inr ⟨v, hv, by dsimp [x]; omega, by dsimp [x, z]; omega⟩)
    have hle1 := Finset.card_le_one.mp hC
    refine ⟨x, v, z, hxy, hyz, hxz, hxy_lt, hyz_lt, ?_, ?_⟩
    · exact hle1 _ (hmem ⟨s(x, v), hxy⟩) _ (hmem ⟨s(v, z), hyz⟩)
    · exact hle1 _ (hmem ⟨s(v, z), hyz⟩) _ (hmem ⟨s(x, z), hxz⟩)
  | succ n hn1 ih =>
    intro k H J C hC hJcard hpath hbounds hnonadj hleft hright hmid χ hmem hχ
    classical
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    let w : Fin k := J.max' hJne
    have hwJ : w ∈ J := J.max'_mem hJne
    obtain ⟨hw0, hw1⟩ := hbounds w hwJ
    let x₀ : Fin k := ⟨w.1 - 1, by omega⟩
    let z₀ : Fin k := ⟨w.1 + 1, hw1⟩
    have hx₀w : x₀ < w := Fin.lt_def.mpr (by dsimp [x₀]; omega)
    have hwz₀ : w < z₀ := Fin.lt_def.mpr (by dsimp [z₀]; omega)
    have hx₀z₀ : x₀ < z₀ := hx₀w.trans hwz₀
    have h_x₀w : (jumpGraph J).Adj x₀ w :=
      (jumpGraph_adj_of_lt hx₀w).mpr (Or.inl (by dsimp [x₀]; omega))
    have h_wz₀ : (jumpGraph J).Adj w z₀ :=
      (jumpGraph_adj_of_lt hwz₀).mpr (Or.inl rfl)
    have h_x₀z₀ : (jumpGraph J).Adj x₀ z₀ :=
      (jumpGraph_adj_of_lt hx₀z₀).mpr
        (Or.inr ⟨w, hwJ, by dsimp [x₀]; omega, by dsimp [x₀, z₀]; omega⟩)
    let used : Finset ℕ := Finset.univ.image χ
    have hused_ne : used.Nonempty :=
      ⟨χ ⟨s(x₀, w), h_x₀w⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let c : ℕ := used.min' hused_ne
    have hc_used : c ∈ used := Finset.min'_mem used hused_ne
    rcases Finset.mem_image.mp hc_used with ⟨e₀, -, he₀⟩
    have hcC : c ∈ C := he₀ ▸ hmem e₀
    have hcmin : ∀ ⦃a b : Fin k⦄ (hab : (jumpGraph J).Adj a b), c ≤ χ.get a b hab := by
      intro a b hab
      rw [SimpleGraph.EdgeLabeling.get_eq]
      exact Finset.min'_le used _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨s(a, b), hab⟩))
    by_cases hcase :
        ∀ ⦃u v : Fin k⦄ (huv : u < v) (hvw : v < w) (hadj : (jumpGraph J).Adj u v),
          χ.get u v hadj ≠ c
    · let emb : Fin w.1 ↪ Fin k := Fin.castLEEmb (le_of_lt w.2)
      let J' : Finset (Fin w.1) := Finset.univ.filter (fun v ↦ emb v ∈ J)
      have hJ'_mem : ∀ {v : Fin w.1}, v ∈ J' ↔ emb v ∈ J := fun {v} ↦ by
        simp [J']
      have hJ'_img : J'.image emb = J.erase w := by
        ext u
        rw [Finset.mem_image, Finset.mem_erase]
        simp_rw [hJ'_mem]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨Fin.ne_of_lt v.2, hv⟩
        · rintro ⟨hne, huJ⟩
          have hu_le : u ≤ w := J.le_max' u huJ
          have hu_lt : u < w := lt_of_le_of_ne hu_le hne
          exact ⟨⟨u.1, hu_lt⟩, huJ, rfl⟩
      have hJ'card : J'.card = n := by
        have h1 : (J'.image emb).card = J'.card := Finset.card_image_of_injective J' emb.injective
        rw [← h1, hJ'_img, Finset.card_erase_of_mem hwJ, hJcard]
        omega
      let H' : TauCeti.UniformHypergraph 3 (Fin w.1) :=
        { edges := Finset.univ.filter (fun e : Finset (Fin w.1) ↦ e.map emb ∈ H.edges)
          edge_card := fun e he ↦ by
            have hm := (Finset.mem_filter.mp he).2
            rw [← Finset.card_map (f := emb) (s := e)]
            exact H.edge_card _ hm }
      have hH'_mem : ∀ {e : Finset (Fin w.1)}, e ∈ H'.edges ↔ e.map emb ∈ H.edges := fun {e} ↦ by
        simp [H']
      have hpath' : (TauCeti.UniformHypergraph.tightPath 3 w.1).edges ⊆ H'.edges := by
        intro e he
        rcases TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mp he with ⟨i, hi, rfl⟩
        rw [hH'_mem, tightPathEdge_three_map_castLE (le_of_lt w.2) hi]
        exact hpath (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr ⟨i, by omega, rfl⟩)
      have hbounds' : ∀ v ∈ J', 0 < v.1 ∧ v.1 + 1 < w.1 := by
        intro v hv
        have hvJ : emb v ∈ J := hJ'_mem.mp hv
        have h0 : 0 < v.1 := (hbounds (emb v) hvJ).1
        have hne : v.1 + 1 ≠ w.1 := hnonadj (emb v) hvJ w hwJ
        have hlt : v.1 < w.1 := v.2
        omega
      have hnonadj' : ∀ u ∈ J', ∀ v ∈ J', u.1 + 1 ≠ v.1 := by
        intro u hu v hv
        exact hnonadj (emb u) (hJ'_mem.mp hu) (emb v) (hJ'_mem.mp hv)
      have hleft' : ∀ v ∈ J', ∀ h2 : 2 ≤ v.1, ∀ hv1 : v.1 + 1 < w.1,
          ({⟨v.1 - 2, by omega⟩, ⟨v.1 - 1, by omega⟩,
            ⟨v.1 + 1, hv1⟩} : Finset (Fin w.1)) ∈ H'.edges := by
        intro v hv h2 hv1
        rw [hH'_mem, map_triple]
        exact hleft (emb v) (hJ'_mem.mp hv) h2 (by exact lt_trans hv1 w.2)
      have hright' : ∀ v ∈ J', ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < w.1,
          ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩,
            ⟨v.1 + 2, h2⟩} : Finset (Fin w.1)) ∈ H'.edges := by
        intro v hv hv1 h2
        rw [hH'_mem, map_triple]
        exact hright (emb v) (hJ'_mem.mp hv) hv1 (by exact lt_trans h2 w.2)
      have hmid' : ∀ v : Fin w.1, ∀ h1 : 2 ≤ v.1, ∀ h2 : v.1 + 2 < w.1,
          ⟨v.1 - 1, by omega⟩ ∈ J' → ⟨v.1 + 1, by omega⟩ ∈ J' →
            ({⟨v.1 - 2, by omega⟩, v, ⟨v.1 + 2, h2⟩} : Finset (Fin w.1)) ∈ H'.edges := by
        intro v h1 h2 hm hp
        rw [hH'_mem, map_triple]
        exact hmid (emb v) h1 (by exact lt_trans h2 w.2) (hJ'_mem.mp hm) (hJ'_mem.mp hp)
      let g : jumpGraph J' →g jumpGraph J :=
        ⟨emb, fun {u v} hadj ↦ by
          rcases (jumpGraph_adj J' u v).mp hadj with ⟨hne, (h | h) | ⟨z, hz, h | h⟩⟩
          · exact (jumpGraph_adj J (emb u) (emb v)).mpr
              ⟨emb.injective.ne hne, Or.inl (Or.inl h)⟩
          · exact (jumpGraph_adj J (emb u) (emb v)).mpr
              ⟨emb.injective.ne hne, Or.inl (Or.inr h)⟩
          · exact (jumpGraph_adj J (emb u) (emb v)).mpr
              ⟨emb.injective.ne hne, Or.inr ⟨emb z, hJ'_mem.mp hz, Or.inl h⟩⟩
          · exact (jumpGraph_adj J (emb u) (emb v)).mpr
              ⟨emb.injective.ne hne, Or.inr ⟨emb z, hJ'_mem.mp hz, Or.inr h⟩⟩⟩
      let χ' : (jumpGraph J').EdgeLabeling ℕ := χ.pullback g
      have hmem' : ∀ (e : (jumpGraph J').edgeSet), χ' e ∈ C.erase c := by
        rintro ⟨e, he⟩
        induction e using Sym2.inductionOn with | hf u v =>
        have hadj : (jumpGraph J').Adj u v := he
        have hne : u ≠ v := (jumpGraph J').ne_of_adj hadj
        have hinc : χ' ⟨s(u, v), he⟩ ∈ C := hmem _
        refine Finset.mem_erase.mpr ⟨?_, hinc⟩
        rcases lt_or_gt_of_ne hne with huv | hvu
        · exact hcase (Fin.lt_def.mpr huv) (Fin.lt_def.mpr v.2) (g.map_adj hadj)
        · have he' : (jumpGraph J').Adj v u := hadj.symm
          have heq : χ' ⟨s(u, v), he⟩ = χ.get (emb v) (emb u) (g.map_adj he') := by
            change χ.get (g u) (g v) (g.map_adj hadj) = χ.get (g v) (g u) (g.map_adj he')
            exact SimpleGraph.EdgeLabeling.get_comm (g v) (g u) (g.map_adj hadj)
          rw [heq]
          exact hcase (Fin.lt_def.mpr hvu) (Fin.lt_def.mpr u.2) (g.map_adj he')
      have hχ' : ∀ ⦃u v z : Fin w.1⦄ (huv : u < v) (hvz : v < z),
          ({u, v, z} : Finset (Fin w.1)) ∈ H'.edges →
          ∀ (hxy : (jumpGraph J').Adj u v) (hyz : (jumpGraph J').Adj v z),
            χ'.get v z hyz ≤ χ'.get u v hxy := by
        intro u v z huv hvz hedge hxy hyz
        rw [hH'_mem, map_triple] at hedge
        exact hχ huv hvz hedge (g.map_adj hxy) (g.map_adj hyz)
      have hC' : (C.erase c).card ≤ n := by
        rw [Finset.card_erase_of_mem hcC]
        omega
      obtain ⟨x, y, z, hxy, hyz, hxz, hlt1, hlt2, heq1, heq2⟩ :=
        ih (C.erase c) hC' hJ'card hpath' hbounds' hnonadj' hleft' hright' hmid' χ' hmem' hχ'
      refine ⟨emb x, emb y, emb z, g.map_adj hxy, g.map_adj hyz, g.map_adj hxz, hlt1, hlt2, ?_, ?_⟩
      · exact heq1
      · exact heq2
    · push Not at hcase
      rcases hcase with ⟨u₀, v₀, hu₀v₀, hv₀w, h₀, hcol₀⟩
      have hv₀le : v₀.1 ≤ x₀.1 := by
        have : v₀.1 < w.1 := hv₀w
        dsimp [x₀]
        omega
      obtain ⟨u', h_ux, hu'x, hcol'⟩ :=
        jumpGraph_propagate_to_pred hpath hright (by dsimp [x₀]) hcmin hχ
          (x₀.1 - v₀.1) hu₀v₀ hv₀le rfl h₀ hcol₀
      have h_x₀w_col : χ.get x₀ w h_x₀w = c := by
        rcases (jumpGraph_adj_of_lt hu'x).mp h_ux with hu1 | ⟨z, hzJ, hzu, hzx⟩
        · have htp : ({u', x₀, w} : Finset (Fin k)) =
              TauCeti.UniformHypergraph.tightPathEdge 3 k u'.1 := by
            rw [tightPathEdge_three_eq (by dsimp [x₀] at hu1 ⊢; omega)]
            ext a
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            dsimp [x₀] at hu1 ⊢
            omega
          have hedge : ({u', x₀, w} : Finset (Fin k)) ∈ H.edges := by
            rw [htp]
            exact hpath (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr
              ⟨u'.1, by dsimp [x₀] at hu1 ⊢; omega, rfl⟩)
          exact le_antisymm ((hχ hu'x hx₀w hedge h_ux h_x₀w).trans_eq hcol') (hcmin h_x₀w)
        · have hz1 : 1 ≤ z.1 := by omega
          have hz2 : z.1 + 2 < k := by dsimp [x₀] at hzx; omega
          have he_eq : ({u', x₀, w} : Finset (Fin k)) =
              {⟨z.1 - 1, by omega⟩, ⟨z.1 + 1, by omega⟩, ⟨z.1 + 2, hz2⟩} := by
            ext a
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            dsimp [x₀] at hzx ⊢
            omega
          have hedge : ({u', x₀, w} : Finset (Fin k)) ∈ H.edges := by
            rw [he_eq]
            exact hright z hzJ hz1 hz2
          exact le_antisymm ((hχ hu'x hx₀w hedge h_ux h_x₀w).trans_eq hcol') (hcmin h_x₀w)
      have h_x₀z₀_col : χ.get x₀ z₀ h_x₀z₀ = c := by
        rcases (jumpGraph_adj_of_lt hu'x).mp h_ux with hu1 | ⟨z, hzJ, hzu, hzx⟩
        · have hw2 : 2 ≤ w.1 := by dsimp [x₀] at hu1; omega
          have he_eq : ({u', x₀, z₀} : Finset (Fin k)) =
              {⟨w.1 - 2, by omega⟩, ⟨w.1 - 1, by omega⟩, ⟨w.1 + 1, hw1⟩} := by
            ext a
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            dsimp [x₀, z₀] at hu1 ⊢
            omega
          have hedge : ({u', x₀, z₀} : Finset (Fin k)) ∈ H.edges := by
            rw [he_eq]
            exact hleft w hwJ hw2 hw1
          exact le_antisymm ((hχ hu'x hx₀z₀ hedge h_ux h_x₀z₀).trans_eq hcol') (hcmin h_x₀z₀)
        · have hx1 : 2 ≤ x₀.1 := by dsimp [x₀] at hzx ⊢; omega
          have hx2 : x₀.1 + 2 < k := by dsimp [x₀]; omega
          have hm : ⟨x₀.1 - 1, by omega⟩ ∈ J := by
            have : (⟨x₀.1 - 1, by omega⟩ : Fin k) = z :=
              Fin.ext (by dsimp [x₀] at hzx ⊢; omega)
            rwa [this]
          have hp : ⟨x₀.1 + 1, by omega⟩ ∈ J := by
            have : (⟨x₀.1 + 1, by omega⟩ : Fin k) = w := Fin.ext (by dsimp [x₀]; omega)
            rwa [this]
          have he_eq : ({u', x₀, z₀} : Finset (Fin k)) =
              {⟨x₀.1 - 2, by omega⟩, x₀, ⟨x₀.1 + 2, hx2⟩} := by
            ext a
            simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            dsimp [x₀, z₀] at hzx ⊢
            omega
          have hedge : ({u', x₀, z₀} : Finset (Fin k)) ∈ H.edges := by
            rw [he_eq]
            exact hmid x₀ hx1 hx2 hm hp
          exact le_antisymm ((hχ hu'x hx₀z₀ hedge h_ux h_x₀z₀).trans_eq hcol') (hcmin h_x₀z₀)
      have h_wz₀_col : χ.get w z₀ h_wz₀ = c := by
        have htp : ({x₀, w, z₀} : Finset (Fin k)) =
            TauCeti.UniformHypergraph.tightPathEdge 3 k x₀.1 := by
          rw [tightPathEdge_three_eq (by dsimp [x₀]; omega)]
          ext a
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          dsimp [x₀, z₀]
          omega
        have hedge : ({x₀, w, z₀} : Finset (Fin k)) ∈ H.edges := by
          rw [htp]
          exact hpath (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mpr
            ⟨x₀.1, by dsimp [x₀]; omega, rfl⟩)
        exact le_antisymm ((hχ hx₀w hwz₀ hedge h_x₀w h_wz₀).trans_eq h_x₀w_col) (hcmin h_wz₀)
      exact ⟨x₀, w, z₀, h_x₀w, h_wz₀, h_x₀z₀, hx₀w, hwz₀,
        h_x₀w_col.trans h_wz₀_col.symm, h_wz₀_col.trans h_x₀z₀_col.symm⟩

/-- Inductive key claim on `jumpGraph J`: if `1 ≤ n`, `H` is a monotone path on `Fin k` with `n`
jumps `J`, and `χ` is a `Fin n`-edge-labeling of `jumpGraph J` satisfying `χ(v, w) ≤ χ(u, v)` on
every ordered triple `{u, v, w} ∈ H.edges`, then `jumpGraph J` contains a monochromatic
triangle under `χ`. -/
theorem exists_mono_triangle_jumpGraph {n k : ℕ} (hn : 1 ≤ n)
    {H : TauCeti.UniformHypergraph 3 (Fin k)} {J : Finset (Fin k)}
    (hJcard : J.card = n)
    (hpath : (TauCeti.UniformHypergraph.tightPath 3 k).edges ⊆ H.edges)
    (hbounds : ∀ v ∈ J, 0 < v.1 ∧ v.1 + 1 < k)
    (hnonadj : ∀ u ∈ J, ∀ v ∈ J, u.1 + 1 ≠ v.1)
    (hleft : ∀ v ∈ J, ∀ h2 : 2 ≤ v.1, ∀ hv1 : v.1 + 1 < k,
      ({⟨v.1 - 2, by omega⟩, ⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, hv1⟩} : Finset (Fin k)) ∈ H.edges)
    (hright : ∀ v ∈ J, ∀ hv1 : 1 ≤ v.1, ∀ h2 : v.1 + 2 < k,
      ({⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges)
    (hmid : ∀ v : Fin k, ∀ h1 : 2 ≤ v.1, ∀ h2 : v.1 + 2 < k,
      ⟨v.1 - 1, by omega⟩ ∈ J → ⟨v.1 + 1, by omega⟩ ∈ J →
        ({⟨v.1 - 2, by omega⟩, v, ⟨v.1 + 2, h2⟩} : Finset (Fin k)) ∈ H.edges)
    (χ : (jumpGraph J).EdgeLabeling (Fin n))
    (hχ : ∀ ⦃u v w : Fin k⦄, u < v → v < w →
      ({u, v, w} : Finset (Fin k)) ∈ H.edges →
      ∀ (hxy : (jumpGraph J).Adj u v) (hyz : (jumpGraph J).Adj v w),
        χ.get v w hyz ≤ χ.get u v hxy) :
    ∃ (x y z : Fin k) (hxy : (jumpGraph J).Adj x y) (hyz : (jumpGraph J).Adj y z)
      (hxz : (jumpGraph J).Adj x z), x < y ∧ y < z ∧
        χ.get x y hxy = χ.get y z hyz ∧ χ.get y z hyz = χ.get x z hxz := by
  let χN : (jumpGraph J).EdgeLabeling ℕ := χ.compRight Fin.val
  have hmem : ∀ e : (jumpGraph J).edgeSet, χN e ∈ Finset.range n := fun e ↦ by
    change (χ.compRight Fin.val) e ∈ Finset.range n
    rw [SimpleGraph.EdgeLabeling.compRight_apply, Finset.mem_range]
    exact (χ e).2
  have hχN : ∀ ⦃u v w : Fin k⦄ (huv : u < v) (hvw : v < w),
      ({u, v, w} : Finset (Fin k)) ∈ H.edges →
      ∀ (hxy : (jumpGraph J).Adj u v) (hyz : (jumpGraph J).Adj v w),
        χN.get v w hyz ≤ χN.get u v hxy := fun u v w huv hvw hedge hxy hyz ↦ by
    simpa [χN, SimpleGraph.EdgeLabeling.compRight_get] using hχ huv hvw hedge hxy hyz
  obtain ⟨x, y, z, hxy, hyz, hxz, hlt1, hlt2, heq1, heq2⟩ :=
    exists_mono_triangle_jumpGraph_aux n hn (Finset.range n) (by simp) hJcard hpath hbounds
      hnonadj hleft hright hmid χN hmem hχN
  refine ⟨x, y, z, hxy, hyz, hxz, hlt1, hlt2, Fin.ext ?_, Fin.ext ?_⟩
  · simpa [χN, SimpleGraph.EdgeLabeling.compRight_get] using heq1
  · simpa [χN, SimpleGraph.EdgeLabeling.compRight_get] using heq2

end JumpGraphClaim

/-! ### 3. Shared two-coloring construction and Ramsey lower bounds -/

section LowerBounds

private def chiTriplesColor {N n : ℕ} (χ : SimpleGraph.TopEdgeLabeling (Fin N) (Fin n))
    (e : {e : Finset (Fin N) // e.card = 3}) : Fin 2 :=
  let g : Fin 3 ↪o Fin N := e.1.orderEmbOfFin e.2
  if χ.get (g 0) (g 1) (g.strictMono (by decide)).ne <
      χ.get (g 1) (g 2) (g.strictMono (by decide)).ne then
    0
  else
    1

private lemma chiTriplesColor_triple {N n : ℕ} (χ : SimpleGraph.TopEdgeLabeling (Fin N) (Fin n))
    {u v w : Fin N} (huv : u < v) (hvw : v < w)
    (hcard : ({u, v, w} : Finset (Fin N)).card = 3) :
    chiTriplesColor χ ⟨{u, v, w}, hcard⟩ =
      if χ.get u v huv.ne < χ.get v w hvw.ne then 0 else 1 := by
  let f : Fin 3 → Fin N := fun i ↦ if i = 0 then u else if i = 1 then v else w
  have hf_mem : ∀ i : Fin 3, f i ∈ ({u, v, w} : Finset (Fin N)) := by
    intro i
    fin_cases i <;> simp [f]
  have hf_mono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.reduceFinMk, Fin.reduceLT,
      f] at hij ⊢
    · exact huv
    · exact huv.trans hvw
    · exact hvw
  let g := ({u, v, w} : Finset (Fin N)).orderEmbOfFin hcard
  have huniq : f = g := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have hg0 : g 0 = u := by
    simpa [f] using (congrFun huniq 0).symm
  have hg1 : g 1 = v := by
    simpa [f] using (congrFun huniq 1).symm
  have hg2 : g 2 = w := by
    simpa [f] using (congrFun huniq 2).symm
  have h01 : χ.get (g 0) (g 1) (g.strictMono (by decide)).ne = χ.get u v huv.ne := by
    simp only [SimpleGraph.EdgeLabeling.get_eq, hg0, hg1]
  have h12 : χ.get (g 1) (g 2) (g.strictMono (by decide)).ne = χ.get v w hvw.ne := by
    simp only [SimpleGraph.EdgeLabeling.get_eq, hg1, hg2]
  change (if χ.get (g 0) (g 1) (g.strictMono (by decide)).ne <
      χ.get (g 1) (g 2) (g.strictMono (by decide)).ne then (0 : Fin 2) else 1) =
    if χ.get u v huv.ne < χ.get v w hvw.ne then 0 else 1
  rw [h01, h12]

private lemma not_isOrderedContained_monotonePath_chiTriplesColor_zero
    {N n : ℕ} (χ : SimpleGraph.TopEdgeLabeling (Fin N) (Fin n)) :
    ¬ IsOrderedContained (monotonePath (n + 2))
        (colorHypergraph (chiTriplesColor χ) 0) := by
  rw [isOrderedContained_iff]
  rintro ⟨f⟩
  let col : Fin (n + 1) → Fin n := fun i ↦
    χ.get (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
      (f.map_lt (Fin.lt_def.mpr (by dsimp; omega))).ne
  have hstep : ∀ i : Fin n, col i.castSucc < col i.succ := by
    intro i
    let a : Fin (n + 2) := ⟨i.1, by omega⟩
    let b : Fin (n + 2) := ⟨i.1 + 1, by omega⟩
    let c : Fin (n + 2) := ⟨i.1 + 2, by omega⟩
    have hab : a < b := Fin.lt_def.mpr (by dsimp [a, b]; omega)
    have hbc : b < c := Fin.lt_def.mpr (by dsimp [b, c]; omega)
    have hedge : ({a, b, c} : Finset (Fin (n + 2))) ∈ (monotonePath (n + 2)).edges := by
      rw [mem_monotonePath_edges_iff]
      refine ⟨i.1, by omega, ?_⟩
      rw [tightPathEdge_three_eq (by omega)]
    have hmem := f.image_mem hedge
    rw [image_triple] at hmem
    rcases mem_colorHypergraph_edges_iff.mp hmem with ⟨hcard, hc⟩
    rw [chiTriplesColor_triple χ (f.map_lt hab) (f.map_lt hbc) hcard] at hc
    split_ifs at hc with hlt
    · exact hlt
    · exact absurd hc (by decide)
  have hstrict : StrictMono col := by
    intro i j hij
    have hdiff : ∀ d : ℕ, ∀ i j : Fin (n + 1), i < j → j.1 - i.1 = d + 1 → col i < col j := by
      intro d
      induction d with
      | zero =>
        intro i j hij hd
        have hij1 : j.1 = i.1 + 1 := by omega
        have hi : i.1 < n := by omega
        have heq1 : (⟨i.1, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        have heq2 : (⟨i.1, hi⟩ : Fin n).succ = j := Fin.ext hij1.symm
        simpa [heq1, heq2] using hstep ⟨i.1, hi⟩
      | succ d ih =>
        intro i j hij hd
        have hj1 : i.1 + 1 < j.1 := by omega
        let m : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
        have hi : i.1 < n := by omega
        have h1 : col i < col m := by
          have heq1 : (⟨i.1, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
          have heq2 : (⟨i.1, hi⟩ : Fin n).succ = m := Fin.ext rfl
          simpa [heq1, heq2] using hstep ⟨i.1, hi⟩
        have h2 : col m < col j :=
          ih m j (Fin.lt_def.mpr (by dsimp [m]; exact hj1)) (by dsimp [m]; omega)
        exact h1.trans h2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hij))
    exact hdiff d i j hij (by omega)
  have hle := Fintype.card_le_of_injective col hstrict.injective
  simp only [Fintype.card_fin] at hle
  omega

private def top_three_copy_labelGraph {V κ : Type*}
    {χ : SimpleGraph.TopEdgeLabeling V κ} {c : κ} {a b d : V}
    (hab : a ≠ b) (hbd : b ≠ d) (had : a ≠ d)
    (h1 : χ.get a b hab = c) (h2 : χ.get b d hbd = c) (h3 : χ.get a d had = c) :
    (⊤ : SimpleGraph (Fin 3)).Copy (χ.labelGraph c) :=
  let g : Fin 3 → V := fun i ↦ if i = 0 then a else if i = 1 then b else d
  have hinj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [g] at hij
    · rfl
    · exact absurd hij hab
    · exact absurd hij had
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbd
    · exact absurd hij.symm had
    · exact absurd hij.symm hbd
    · rfl
  ⟨⟨g, fun {i j} hij ↦ by
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    refine ⟨hinj.ne hij, ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp [g]
    · exact absurd rfl hij
    · exact h1
    · exact h3
    · rw [SimpleGraph.EdgeLabeling.get_comm]; exact h1
    · exact absurd rfl hij
    · exact h2
    · rw [SimpleGraph.EdgeLabeling.get_comm]; exact h3
    · rw [SimpleGraph.EdgeLabeling.get_comm]; exact h2
    · exact absurd rfl hij⟩, hinj⟩

private def top_clique_copy_labelGraph {m N : ℕ} {κ : Type*}
    {χ : SimpleGraph.TopEdgeLabeling (Fin N) κ} {c : κ} {g : Fin m → Fin N}
    (hg : StrictMono g)
    (hcol : ∀ ⦃i j : Fin m⦄ (hij : i < j), χ.get (g i) (g j) (hg hij).ne = c) :
    (⊤ : SimpleGraph (Fin m)).Copy (χ.labelGraph c) :=
  ⟨⟨g, fun {i j} hij ↦ by
    rw [SimpleGraph.TopEdgeLabeling.labelGraph_adj]
    refine ⟨hg.injective.ne hij, ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hcol hlt
    · rw [SimpleGraph.EdgeLabeling.get_comm]
      exact hcol hgt⟩, hg.injective⟩

/-- Lower bound for multicolor triangle Ramsey numbers against monotone paths with `n` jumps:
for every `n ≥ 1`,
`multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤ orderedRamseyFamily 3 (monotonePath (n + 2))
(IsMonotonePathWithJumps n)`. -/
theorem multicolorCliqueRamsey_three_le_orderedRamseyFamily (n : ℕ) (hn : 1 ≤ n) :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) ≤
      orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) := by
  by_contra! hlt
  rw [SimpleGraph.lt_multicolorCliqueRamsey_iff, SimpleGraph.isEdgeRamsey_iff] at hlt
  push Not at hlt
  obtain ⟨χ, hnoχ⟩ := hlt
  let M := orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n)
  have hRamsey := isOrderedRamseyFamily_orderedRamseyFamily 3 (monotonePath (n + 2))
    (IsMonotonePathWithJumps n) (exists_isMonotonePathWithJumps n hn)
  rw [isOrderedRamseyFamily_iff] at hRamsey
  rcases hRamsey (chiTriplesColor χ) with h0 | ⟨k, H₁, hH₁, h1⟩
  · exact not_isOrderedContained_monotonePath_chiTriplesColor_zero χ h0
  · rw [isOrderedContained_iff] at h1
    rcases h1 with ⟨f⟩
    rw [isMonotonePathWithJumps_iff] at hH₁
    rcases hH₁ with ⟨J, hJcard, hpath, hbounds, hnonadj, hleft, hright, hmid⟩
    let fHom : jumpGraph J →g (⊤ : SimpleGraph (Fin M)) :=
      ⟨f, fun hadj ↦ f.injective.ne ((jumpGraph J).ne_of_adj hadj)⟩
    let χ' : (jumpGraph J).EdgeLabeling (Fin n) := χ.pullback fHom
    have hχ' : ∀ ⦃u v w : Fin k⦄ (huv : u < v) (hvw : v < w),
        ({u, v, w} : Finset (Fin k)) ∈ H₁.edges →
        ∀ (hxy : (jumpGraph J).Adj u v) (hyz : (jumpGraph J).Adj v w),
          χ'.get v w hyz ≤ χ'.get u v hxy := by
      intro u v w huv hvw hedge hxy hyz
      have hmem := f.image_mem hedge
      rw [image_triple] at hmem
      rcases mem_colorHypergraph_edges_iff.mp hmem with ⟨hcard, hc⟩
      rw [chiTriplesColor_triple χ (f.map_lt huv) (f.map_lt hvw) hcard] at hc
      split_ifs at hc with hlt_col
      · exact absurd hc (by decide)
      · exact not_lt.mp hlt_col
    obtain ⟨x, y, z, hxy, hyz, hxz, hlt1, hlt2, heq1, heq2⟩ :=
      exists_mono_triangle_jumpGraph hn hJcard hpath hbounds hnonadj hleft hright hmid χ' hχ'
    let col : Fin n := χ'.get x y hxy
    have h1 : χ.get (f x) (f y) (f.map_lt hlt1).ne = col := rfl
    have h2 : χ.get (f y) (f z) (f.map_lt hlt2).ne = col := heq1.symm
    have h3 : χ.get (f x) (f z) (f.map_lt (hlt1.trans hlt2)).ne = col :=
      (heq1.trans heq2).symm
    exact (hnoχ col).false (top_three_copy_labelGraph (f.map_lt hlt1).ne (f.map_lt hlt2).ne
      (f.map_lt (hlt1.trans hlt2)).ne h1 h2 h3)

/-- Multicolor clique Ramsey lower bound against monotone paths and power paths: for all integers
`m, n ≥ 3`,
`multicolorCliqueRamsey (fun _ : Fin n ↦ m) ≤
  orderedHypergraphRamsey 3 (monotonePath (n + 2)) (powerPath (m + 1) (m * n))`. -/
theorem multicolorCliqueRamsey_le_orderedHypergraphRamsey_powerPath
    {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ m) ≤
      orderedHypergraphRamsey 3 (monotonePath (n + 2)) (powerPath (m + 1) (m * n)) := by
  by_contra! hlt
  rw [SimpleGraph.lt_multicolorCliqueRamsey_iff, SimpleGraph.isEdgeRamsey_iff] at hlt
  push Not at hlt
  obtain ⟨χ, hnoχ⟩ := hlt
  have hRamsey := isOrderedHypergraphRamsey_orderedHypergraphRamsey 3 (monotonePath (n + 2))
    (powerPath (m + 1) (m * n))
  rw [isOrderedHypergraphRamsey_iff] at hRamsey
  rcases hRamsey (chiTriplesColor χ) with h0 | h1
  · exact not_isOrderedContained_monotonePath_chiTriplesColor_zero χ h0
  · rw [isOrderedContained_iff] at h1
    rcases h1 with ⟨f⟩
    have hm1_le : m + 1 ≤ m * n := by
      calc m + 1 ≤ m * 3 := by omega
        _ ≤ m * n := Nat.mul_le_mul_left m hn
    have hmn_ge : 9 ≤ m * n := by
      calc 9 = 3 * 3 := by decide
        _ ≤ m * n := Nat.mul_le_mul hm hn
    have htri : ∀ ⦃a b c : Fin (m * n)⦄ (hab : a < b) (hbc : b < c),
        c.1 - a.1 < m + 1 →
        χ.get (f b) (f c) (f.map_lt hbc).ne ≤ χ.get (f a) (f b) (f.map_lt hab).ne := by
      intro a b c hab hbc hspan
      have hedge := mem_powerPath_edges_of_sub_lt hm1_le hab hbc hspan
      have hmem := f.image_mem hedge
      rw [image_triple] at hmem
      rcases mem_colorHypergraph_edges_iff.mp hmem with ⟨hcard, hc⟩
      rw [chiTriplesColor_triple χ (f.map_lt hab) (f.map_lt hbc) hcard] at hc
      split_ifs at hc with hlt_col
      · exact absurd hc (by decide)
      · exact not_lt.mp hlt_col
    let d : Fin (m * n - 1) → Fin n := fun i ↦
      χ.get (f ⟨i.1, by omega⟩) (f ⟨i.1 + 1, by omega⟩)
        (f.map_lt (Fin.lt_def.mpr (by dsimp; omega))).ne
    have hd_step : ∀ t : ℕ, ∀ ht : t + 1 < m * n - 1,
        d ⟨t + 1, ht⟩ ≤ d ⟨t, by omega⟩ := by
      intro t ht
      have hlt1 : (⟨t, by omega⟩ : Fin (m * n)) < ⟨t + 1, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hlt2 : (⟨t + 1, by omega⟩ : Fin (m * n)) < ⟨t + 2, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      exact htri hlt1 hlt2 (by dsimp; omega)
    have hd_anti : Antitone d := by
      intro i j hij
      have hdiff : ∀ δ : ℕ, ∀ i j : Fin (m * n - 1),
          i ≤ j → j.1 - i.1 = δ → d j ≤ d i := by
        intro δ
        induction δ with
        | zero =>
          intro i j hij hδ
          have heq : i = j := Fin.ext (by omega)
          subst heq
          exact le_rfl
        | succ δ ih =>
          intro i j hij hδ
          have h1 : i.1 + 1 ≤ j.1 := by omega
          have hi1 : i.1 + 1 < m * n - 1 := by omega
          have hstep1 : d ⟨i.1 + 1, hi1⟩ ≤ d i := hd_step i.1 hi1
          have hstep2 : d j ≤ d ⟨i.1 + 1, hi1⟩ :=
            ih ⟨i.1 + 1, hi1⟩ j (Fin.le_def.mpr (by dsimp; exact h1)) (by dsimp; omega)
          exact hstep2.trans hstep1
      exact hdiff (j.1 - i.1) i j hij rfl
    have hupper : ∀ ⦃a b : Fin (m * n)⦄ (hab : a < b), 1 ≤ a.1 → b.1 - a.1 < m →
        χ.get (f a) (f b) (f.map_lt hab).ne ≤
          d ⟨a.1 - 1, by have := Fin.lt_def.mp hab; have := b.2; omega⟩ := by
      intro a b hab ha1 hspan
      have hab' : a.1 < b.1 := hab
      have hb2 : b.1 < m * n := b.2
      let a' : Fin (m * n) := ⟨a.1 - 1, by omega⟩
      have ha'a : a' < a := Fin.lt_def.mpr (by dsimp [a']; omega)
      simpa [a', d, SimpleGraph.EdgeLabeling.get_eq, Nat.sub_add_cancel ha1] using
        htri ha'a hab (by dsimp [a']; omega)
    have hlower : ∀ ⦃a b : Fin (m * n)⦄ (hab : a < b) (hb1 : b.1 + 1 < m * n), b.1 - a.1 < m →
        d ⟨b.1, by omega⟩ ≤ χ.get (f a) (f b) (f.map_lt hab).ne := by
      intro a b hab hb1 hspan
      let b' : Fin (m * n) := ⟨b.1 + 1, hb1⟩
      have hbb' : b < b' := Fin.lt_def.mpr (by dsimp [b']; omega)
      simpa [b', d, SimpleGraph.EdgeLabeling.get_eq] using
        htri hab hbb' (by dsimp [b']; omega)
    let fib : Fin n → Finset (Fin (m * n - 1)) :=
      fun col ↦ Finset.univ.filter (fun i ↦ d i = col)
    have hfib_sum : ∑ col : Fin n, (fib col).card = m * n - 1 := by
      have h := Finset.card_eq_sum_card_fiberwise (f := d)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      simpa [fib, Finset.card_univ, Fintype.card_fin] using h.symm
    let botCol : Fin n := ⟨0, by omega⟩
    let topCol : Fin n := ⟨n - 1, by omega⟩
    have hbot_ne_top : botCol ≠ topCol := by
      intro h
      have h1 := congrArg Fin.val h
      dsimp [botCol, topCol] at h1
      omega
    have hcases : m ≤ (fib topCol).card ∨ m ≤ (fib botCol).card ∨
        ∃ col : Fin n, m + 1 ≤ (fib col).card := by
      by_contra hnone
      push Not at hnone
      rcases hnone with ⟨htop_lt, hbot_lt, hmid_lt⟩
      have hsplit : ∑ col : Fin n, (fib col).card =
          (fib botCol).card + ((fib topCol).card +
            ∑ col ∈ (Finset.univ.erase botCol).erase topCol, (fib col).card) := by
        rw [← Finset.add_sum_erase Finset.univ (fun c ↦ (fib c).card) (Finset.mem_univ botCol)]
        congr 1
        exact (Finset.add_sum_erase (Finset.univ.erase botCol) (fun c ↦ (fib c).card)
          (Finset.mem_erase.mpr ⟨hbot_ne_top.symm, Finset.mem_univ topCol⟩)).symm
      have hmid_card : ((Finset.univ.erase botCol).erase topCol).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbot_ne_top.symm,
          Finset.mem_univ topCol⟩), Finset.card_erase_of_mem (Finset.mem_univ botCol),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hmid_sum : ∑ col ∈ (Finset.univ.erase botCol).erase topCol, (fib col).card ≤
          (n - 2) * m := by
        calc ∑ col ∈ (Finset.univ.erase botCol).erase topCol, (fib col).card
            ≤ ∑ _col ∈ (Finset.univ.erase botCol).erase topCol, m :=
              Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (hmid_lt c)
          _ = (n - 2) * m := by rw [Finset.sum_const, smul_eq_mul, hmid_card]
      have hmul : (n - 2) * m + 2 * m = n * m := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hmn : m * n = n * m := mul_comm m n
      omega
    rcases hcases with htop_ge | hbot_ge | ⟨col, hcol_ge⟩
    · have hd_top : ∀ t : ℕ, ∀ ht : t < m, d ⟨t, by omega⟩ = topCol := by
        intro t ht
        by_contra hne
        have hlt_top : d ⟨t, by omega⟩ < topCol :=
          lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [topCol]; omega)) hne
        have hsub : fib topCol ⊆ Finset.univ.filter (fun j : Fin (m * n - 1) ↦ j.1 < t) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ j, ?_⟩
          by_contra! hle
          have hanti : d j ≤ d ⟨t, by omega⟩ := hd_anti (Fin.le_def.mpr (by dsimp; exact hle))
          rw [hj.2] at hanti
          exact absurd (lt_of_le_of_lt hanti hlt_top) (lt_irrefl _)
        have hcard_le : (fib topCol).card ≤ t := by
          calc (fib topCol).card
              ≤ (Finset.univ.filter (fun j : Fin (m * n - 1) ↦ j.1 < t)).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.range t).card := by
                refine Finset.card_le_card_of_injOn Fin.val
                  (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                  (fun j₁ _ j₂ _ h ↦ Fin.ext h)
            _ = t := Finset.card_range t
        omega
      let g : Fin m → Fin (m * n) := fun i ↦ ⟨i.1, by omega⟩
      have hg : StrictMono g := fun i j hij ↦ Fin.lt_def.mpr (by dsimp [g]; exact hij)
      refine (hnoχ topCol).false
        (top_clique_copy_labelGraph (f.strictMono.comp hg) fun i j hij ↦ ?_)
      have hlow := hlower (hg hij) (by dsimp [g]; omega) (by dsimp [g]; omega)
      have hj_top : d ⟨(g j).1, by dsimp [g]; omega⟩ = topCol := hd_top j.1 j.2
      rw [hj_top] at hlow
      exact le_antisymm (Fin.le_def.mpr (by dsimp [topCol]; omega)) hlow
    · have hmn_sub : m * n - m - 1 + m = m * n - 1 := by omega
      have hd_bot : ∀ t : ℕ, m * n - m - 1 ≤ t → ∀ ht : t < m * n - 1,
          d ⟨t, ht⟩ = botCol := by
        intro t ht1 ht2
        by_contra hne
        have hpos : botCol < d ⟨t, ht2⟩ :=
          lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [botCol]; omega)) (Ne.symm hne)
        have hsub : fib botCol ⊆ Finset.univ.filter (fun j : Fin (m * n - 1) ↦ t < j.1) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ j, ?_⟩
          by_contra! hle
          have hanti : d ⟨t, ht2⟩ ≤ d j := hd_anti (Fin.le_def.mpr (by dsimp; exact hle))
          rw [hj.2] at hanti
          exact absurd (lt_of_lt_of_le hpos hanti) (lt_irrefl _)
        have hcard_le : (fib botCol).card ≤ m - 1 := by
          calc (fib botCol).card
              ≤ (Finset.univ.filter (fun j : Fin (m * n - 1) ↦ t < j.1)).card :=
                Finset.card_le_card hsub
            _ ≤ (Finset.range (m - 1)).card := by
                refine Finset.card_le_card_of_injOn (fun j : Fin (m * n - 1) ↦ j.1 - (t + 1))
                  (fun j hj ↦ Finset.mem_range.mpr (by
                    have hjlt := (Finset.mem_filter.mp hj).2
                    have hj2 : j.1 < m * n - 1 := j.2
                    dsimp only
                    omega))
                  (fun j₁ hj₁ j₂ hj₂ h ↦ by
                    have h1 := (Finset.mem_filter.mp hj₁).2
                    have h2 := (Finset.mem_filter.mp hj₂).2
                    dsimp only at h
                    exact Fin.ext (by omega))
            _ = m - 1 := Finset.card_range _
        omega
      let g : Fin m → Fin (m * n) := fun i ↦ ⟨m * n - m + i.1, by omega⟩
      have hg : StrictMono g := fun i j hij ↦ Fin.lt_def.mpr (by dsimp [g]; omega)
      refine (hnoχ botCol).false
        (top_clique_copy_labelGraph (f.strictMono.comp hg) fun i j hij ↦ ?_)
      have hup := hupper (hg hij) (by dsimp [g]; omega) (by dsimp [g]; omega)
      have hi_bot : d ⟨(g i).1 - 1, by dsimp [g]; omega⟩ = botCol :=
        hd_bot ((g i).1 - 1) (by dsimp [g]; omega) (by dsimp [g]; omega)
      rw [hi_bot] at hup
      exact le_antisymm hup (Fin.le_def.mpr (by dsimp [botCol]; omega))
    · have hne : (fib col).Nonempty := Finset.card_pos.mp (by omega)
      set s : Fin (m * n - 1) := (fib col).min' hne
      set t : Fin (m * n - 1) := (fib col).max' hne
      have hs_mem : s ∈ fib col := Finset.min'_mem (fib col) hne
      have ht_mem : t ∈ fib col := Finset.max'_mem (fib col) hne
      have hs_col : d s = col := (Finset.mem_filter.mp hs_mem).2
      have ht_col : d t = col := (Finset.mem_filter.mp ht_mem).2
      have hsub : fib col ⊆
          Finset.univ.filter (fun u : Fin (m * n - 1) ↦ s.1 ≤ u.1 ∧ u.1 ≤ t.1) := by
        intro u hu
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, Fin.le_def.mp (Finset.min'_le _ _ hu),
            Fin.le_def.mp (Finset.le_max' _ _ hu)⟩
      have hcard_le : (fib col).card ≤ t.1 + 1 - s.1 := by
        calc (fib col).card
            ≤ (Finset.univ.filter (fun u : Fin (m * n - 1) ↦ s.1 ≤ u.1 ∧ u.1 ≤ t.1)).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.range (t.1 + 1 - s.1)).card := by
              refine Finset.card_le_card_of_injOn (fun u : Fin (m * n - 1) ↦ u.1 - s.1)
                (fun u hu ↦ Finset.mem_range.mpr (by
                  have hu2 := (Finset.mem_filter.mp hu).2
                  dsimp only
                  omega))
                (fun u₁ hu₁ u₂ hu₂ h ↦ by
                  have h1 := (Finset.mem_filter.mp hu₁).2
                  have h2 := (Finset.mem_filter.mp hu₂).2
                  dsimp only at h
                  exact Fin.ext (by omega))
          _ = t.1 + 1 - s.1 := Finset.card_range _
      have hst : s.1 + m ≤ t.1 := by
        have hst0 : s.1 ≤ t.1 := Fin.le_def.mp (Finset.min'_le _ _ ht_mem)
        omega
      let g : Fin m → Fin (m * n) := fun i ↦ ⟨s.1 + 1 + i.1, by omega⟩
      have hg : StrictMono g := fun i j hij ↦ Fin.lt_def.mpr (by dsimp [g]; omega)
      refine (hnoχ col).false
        (top_clique_copy_labelGraph (f.strictMono.comp hg) fun i j hij ↦ ?_)
      have hup := hupper (hg hij) (by dsimp [g]; omega) (by dsimp [g]; omega)
      have hlow := hlower (hg hij) (by dsimp [g]; omega) (by dsimp [g]; omega)
      have hi_le : s ≤ ⟨(g i).1 - 1, by dsimp [g]; omega⟩ :=
        Fin.le_def.mpr (by dsimp [g]; omega)
      have hi_le' : (⟨(g i).1 - 1, by dsimp [g]; omega⟩ : Fin (m * n - 1)) ≤ t :=
        Fin.le_def.mpr (by dsimp [g]; omega)
      have hj_le : s ≤ ⟨(g j).1, by dsimp [g]; omega⟩ :=
        Fin.le_def.mpr (by dsimp [g]; omega)
      have hj_le' : (⟨(g j).1, by dsimp [g]; omega⟩ : Fin (m * n - 1)) ≤ t :=
        Fin.le_def.mpr (by dsimp [g]; omega)
      have hdi : d ⟨(g i).1 - 1, by dsimp [g]; omega⟩ = col :=
        le_antisymm ((hd_anti hi_le).trans_eq hs_col) (ht_col.symm.trans_le (hd_anti hi_le'))
      have hdj : d ⟨(g j).1, by dsimp [g]; omega⟩ = col :=
        le_antisymm ((hd_anti hj_le).trans_eq hs_col) (ht_col.symm.trans_le (hd_anti hj_le'))
      rw [hdi] at hup
      rw [hdj] at hlow
      exact le_antisymm hup hlow

end LowerBounds

end Papers.arxiv_2411_15649
