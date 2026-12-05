module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.FamiliesCycles
public import PaperLib.Combinatorics.Permutation.PinnacleSet.TypeA
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Pinnacle Sets of Path Graphs, Permutation Comparison, and Table Checks

This module continues the formalization of Section 3 of Bozeman, Cheng, Harris, Lasinis, and
Walker, *The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard Lean axioms,
re-exporting `Papers.arxiv_2406_19562.FamiliesCycles` (complete graphs, complete bipartite
graphs, stars with the `n = 1` erratum disproof and `2 ≤ n` repair, the gapping lemma, and
cycle graphs) and adding:

1. **Path graphs**: `card_le_ceil_half_of_isPinnacleSet_pathGraph`,
   `isPinnacleSet_pathGraph_iff_gapCount`, and `isPinnacleSet_pathGraph_iff`.
2. **Comparison with permutation pinnacle sets**: connection to `Combinatorics.apsIcc` (type-$A$
   admissible pinnacle sets of permutations) and witness separations showing why permutation
   pinnacle sets and `P_n` pinnacle sets differ.
3. **Table checks**: exact pinnacle-set families and size-`k` counts for `C_3` through `C_6` and
   `P_2` through `P_5`.

## Main declarations

- `Papers.arxiv_2406_19562.card_le_ceil_half_of_isPinnacleSet_pathGraph`
- `Papers.arxiv_2406_19562.isPinnacleSet_pathGraph_iff_gapCount`
- `Papers.arxiv_2406_19562.isPinnacleSet_pathGraph_iff`
- `Papers.arxiv_2406_19562.mem_apsIcc_iff_orderEmb`
- `Papers.arxiv_2406_19562.isPinnacleSet_pathGraph_of_mem_apsIcc`
- `Papers.arxiv_2406_19562.isPinnacleSet_cycleGraph_of_mem_apsIcc`
- `Papers.arxiv_2406_19562.pinnacleSets_cycleGraph_three` .. `pinnacleSets_cycleGraph_six`
- `Papers.arxiv_2406_19562.pinnacleSets_pathGraph_two` .. `pinnacleSets_pathGraph_five`

## Source correspondence

Corresponds to Section 3.5, Remark on Davis et al., and Tables 1–2 (`lines 702–873`) of
`mainarxiv.tex` (`arXiv:2406.19562v1`):
- Path bound, Theorem `thm:pinnacles of paths`, Corollary `cor:gaps for paths` (lines 733–824):
  `card_le_ceil_half_of_isPinnacleSet_pathGraph`, `isPinnacleSet_pathGraph_iff_gapCount`,
  `isPinnacleSet_pathGraph_iff`.
- Remark on Davis et al. (lines 827–849): `mem_apsIcc_iff_orderEmb`,
  `isPinnacleSet_pathGraph_of_mem_apsIcc`, `isPinnacleSet_cycleGraph_of_mem_apsIcc`,
  `empty_mem_apsIcc_not_isPinnacleSet_pathGraph`,
  `singleton_three_mem_apsIcc_four_not_isPinnacleSet_pathGraph`,
  `pair_two_four_isPinnacleSet_pathGraph_not_mem_apsIcc`,
  `pair_three_four_isPinnacleSet_cycleGraph_and_pathGraph_not_mem_apsIcc`.
- Tables 1–2 (lines 702–718, 857–873): `pinnacleSets_cycleGraph_three` through
  `pinnacleSets_pathGraph_five` and corresponding size-`k` count theorems.

## Formalization Notes

See `Papers.arxiv_2406_19562.FamiliesCycles` for the `lem:pinnacles of stars` (`n = 1`) erratum.
No errata occur in Section 3.5 or Tables 1–2.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

/-! ### Path Graphs -/

section PathGraphs

/-- Any pinnacle set of the path graph `P_n` has cardinality at most `(n + 1) / 2` (`⌈n / 2⌉`). -/
theorem card_le_ceil_half_of_isPinnacleSet_pathGraph {n : ℕ} {S : Finset ℕ}
    (hS : IsPinnacleSet (SimpleGraph.pathGraph n) S) :
    S.card ≤ (n + 1) / 2 := by
  obtain ⟨lam, rfl⟩ := hS
  let I := preimagePinnacleSet (SimpleGraph.pathGraph n) lam
  rw [pinnacleSet_card_eq_preimage_card]
  change I.card ≤ (n + 1) / 2
  let f : Fin n → Fin ((n + 1) / 2) := fun v ↦ ⟨v.1 / 2, by omega⟩
  have hfinj : Set.InjOn f (I : Set (Fin n)) := by
    intro u hu v hv huv
    have hind := isIndepSet_preimagePinnacleSet (SimpleGraph.pathGraph n) lam
    have hdiv : u.1 / 2 = v.1 / 2 := Fin.mk.inj huv
    by_cases heq : u = v
    · exact heq
    · have hadj : (SimpleGraph.pathGraph n).Adj u v := by
        rw [SimpleGraph.pathGraph_adj]
        have hne : u.1 ≠ v.1 := fun h ↦ heq (Fin.ext h)
        omega
      exact False.elim (hind hu hv heq hadj)
  calc I.card = (I.image f).card := (Finset.card_image_of_injOn hfinj).symm
    _ ≤ (Finset.univ : Finset (Fin ((n + 1) / 2))).card := Finset.card_le_univ _
    _ = (n + 1) / 2 := Fintype.card_fin _

private lemma pathGraph_degree {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    (SimpleGraph.pathGraph n).degree v = if v.1 = 0 ∨ v.1 = n - 1 then 1 else 2 := by
  rw [SimpleGraph.degree]
  by_cases h0 : v.1 = 0
  · rw [ite_eq_left (Or.inl h0)]
    have hnf : (SimpleGraph.pathGraph n).neighborFinset v = {⟨1, by omega⟩} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
        Fin.ext_iff]
      dsimp
      omega
    rw [hnf, Finset.card_singleton]
  · by_cases hlast : v.1 = n - 1
    · rw [ite_eq_left (Or.inr hlast)]
      have hnf : (SimpleGraph.pathGraph n).neighborFinset v = {⟨n - 2, by omega⟩} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
          Fin.ext_iff]
        dsimp
        omega
      rw [hnf, Finset.card_singleton]
    · rw [ite_eq_right (by omega)]
      have hnf : (SimpleGraph.pathGraph n).neighborFinset v =
          {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
        dsimp
        omega
      rw [hnf, Finset.card_pair]
      simp [Fin.ext_iff]

private lemma isAcyclic_induce_of_isAcyclic {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) (W : Set V) : (G.induce W).IsAcyclic :=
  fun _ _ hc ↦
    hG _ (hc.map (f := (SimpleGraph.Embedding.induce (G := G) W).toHom)
      (SimpleGraph.Embedding.induce (G := G) W).injective)

private lemma isPinnacleSet_pathGraph_of_gapCount {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ (n + 1) / 2) {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k)
    (hgap : ∀ i : Fin k, i.1 + 1 < k → i.1 + 1 ≤ gapCount n S (S.orderEmbOfFin hcard i))
    (hlast : S.orderEmbOfFin hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n) :
    IsPinnacleSet (SimpleGraph.pathGraph n) S := by
  have h2k : 2 * k ≤ n + 1 := by omega
  let e := S.orderEmbOfFin hcard
  let R := Finset.Icc 1 n \ S
  have hrem : R.card = n - k := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, hcard]
    omega
  let y := R.orderEmbOfFin hrem
  have hy_lt_e : ∀ (j : ℕ) (hj : j + 1 < k),
      y ⟨j, by omega⟩ < e ⟨j, by omega⟩ := by
    intro j hj
    have hgap_j : j + 1 ≤ gapCount n S (e ⟨j, by omega⟩) := hgap ⟨j, by omega⟩ hj
    by_contra hnot
    have hle : e ⟨j, by omega⟩ ≤ y ⟨j, by omega⟩ := not_lt.mp hnot
    have hfilt_sub : R.filter (· < e ⟨j, by omega⟩) ⊆
        (Finset.univ.filter (fun m : Fin (n - k) ↦ m.1 < j)).image y := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrR, hr_lt⟩
      have hr_img : r ∈ Finset.univ.image y := (Finset.image_orderEmbOfFin_univ R hrem).symm ▸ hrR
      rcases Finset.mem_image.mp hr_img with ⟨m, _, rfl⟩
      have hm_lt : m.1 < j := Fin.mk_lt_mk.mp (y.lt_iff_lt.mp (lt_of_lt_of_le hr_lt hle))
      exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
    have hcard_le := Finset.card_le_card hfilt_sub
    have hval : (Finset.univ.filter (fun m : Fin (n - k) ↦ m.1 < j)).image Fin.val =
        Finset.range j := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨m, hm, h⟩ ↦ h ▸ hm, fun ha ↦ ⟨⟨a, by omega⟩, ha, rfl⟩⟩
    rw [Finset.card_image_of_injective _ y.injective,
      ← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range] at hcard_le
    rw [gapCount_def] at hgap_j
    dsimp only [R] at hcard_le
    omega
  have hy_lt_n : ∀ m : Fin (n - k), y m < n := by
    intro m
    have hmR : y m ∈ R := Finset.orderEmbOfFin_mem R hrem m
    have hm_le : y m ≤ n := (Finset.mem_Icc.mp (Finset.sdiff_subset hmR)).2
    have hm_ne : y m ≠ n := by
      intro heq
      have hnS : n ∈ S := by
        rw [← hlast]
        exact Finset.orderEmbOfFin_mem S hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩
      rw [← heq] at hnS
      exact (Finset.mem_sdiff.mp hmR).2 hnS
    omega
  let tag : Fin n → Fin k ⊕ Fin (n - k) := fun v ↦
    if hv : v.1 = n - 1 then .inl ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩
    else if hlt : v.1 < 2 * (k - 1) then
      if heven : v.1 % 2 = 0 then .inl ⟨v.1 / 2, by omega⟩
      else .inr ⟨v.1 / 2, by omega⟩
    else .inr ⟨v.1 - (k - 1), by omega⟩
  have htag_inl : ∀ {v : Fin n} {a : Fin k}, tag v = .inl a →
      (v.1 = n - 1 ∧ a.1 = k - 1) ∨
        (v.1 < 2 * (k - 1) ∧ v.1 % 2 = 0 ∧ a.1 = v.1 / 2 ∧ a.1 < k - 1) := by
    intro v a h
    by_cases hv : v.1 = n - 1
    · simp only [tag, dite_eq_left hv, Sum.inl.injEq] at h
      have ha : a.1 = k - 1 := by simpa using congrArg Fin.val h.symm
      exact Or.inl ⟨hv, ha⟩
    · by_cases hlt : v.1 < 2 * (k - 1)
      · by_cases heven : v.1 % 2 = 0
        · simp only [tag, dite_eq_right hv, dite_eq_left hlt, dite_eq_left heven,
            Sum.inl.injEq] at h
          have ha : a.1 = v.1 / 2 := by simpa using congrArg Fin.val h.symm
          exact Or.inr ⟨hlt, heven, ha, by omega⟩
        · simp [tag, hv, hlt, heven] at h
      · simp [tag, hv, hlt] at h
  have htag_inr : ∀ {v : Fin n} {b : Fin (n - k)}, tag v = .inr b →
      (v.1 < 2 * (k - 1) ∧ v.1 % 2 = 1 ∧ b.1 = v.1 / 2 ∧ b.1 < k - 1) ∨
        (2 * (k - 1) ≤ v.1 ∧ v.1 < n - 1 ∧ b.1 = v.1 - (k - 1) ∧ k - 1 ≤ b.1) := by
    intro v b h
    by_cases hv : v.1 = n - 1
    · simp [tag, hv] at h
    · by_cases hlt : v.1 < 2 * (k - 1)
      · by_cases heven : v.1 % 2 = 0
        · simp [tag, hv, hlt, heven] at h
        · simp only [tag, dite_eq_right hv, dite_eq_left hlt, dite_eq_right heven,
            Sum.inr.injEq] at h
          have hb : b.1 = v.1 / 2 := by simpa using congrArg Fin.val h.symm
          exact Or.inl ⟨hlt, by omega, hb, by omega⟩
      · simp only [tag, dite_eq_right hv, dite_eq_right hlt, Sum.inr.injEq] at h
        have hb : b.1 = v.1 - (k - 1) := by simpa using congrArg Fin.val h.symm
        exact Or.inr ⟨by omega, by omega, hb, by omega⟩
  have htag_inj : Function.Injective tag := by
    intro u v huv
    rcases htu : tag u with a | b
    · have hu := htag_inl htu
      have hv := htag_inl (huv.symm.trans htu)
      rcases hu with ⟨hu1, ha1⟩ | ⟨_, hu2, ha2, ha_lt⟩ <;>
        rcases hv with ⟨hv1, ha1'⟩ | ⟨_, hv2, ha2', ha_lt'⟩ <;>
        exact Fin.ext (by omega)
    · have hu := htag_inr htu
      have hv := htag_inr (huv.symm.trans htu)
      rcases hu with ⟨_, hu2, hb1, hb_lt⟩ | ⟨hu1, _, hb2, hb_ge⟩ <;>
        rcases hv with ⟨_, hv2, hb1', hb_lt'⟩ | ⟨hv1, _, hb2', hb_ge'⟩ <;>
        exact Fin.ext (by omega)
  let valFun : Fin n → ℕ := fun v ↦ Sum.elim e y (tag v)
  have hval_bounds : ∀ v : Fin n, 1 ≤ valFun v ∧ valFun v ≤ n := by
    intro v
    dsimp only [valFun]
    rcases tag v with a | b
    · exact Finset.mem_Icc.mp (hsub (Finset.orderEmbOfFin_mem S hcard a))
    · exact Finset.mem_Icc.mp (Finset.sdiff_subset (Finset.orderEmbOfFin_mem R hrem b))
  have hdisj_e_y : ∀ (a : Fin k) (b : Fin (n - k)), e a ≠ y b := by
    intro a b heq
    have ha : e a ∈ S := Finset.orderEmbOfFin_mem S hcard a
    have hb : y b ∈ R := Finset.orderEmbOfFin_mem R hrem b
    exact (Finset.mem_sdiff.mp hb).2 (heq ▸ ha)
  have hsum_elim_inj : Function.Injective (Sum.elim e y) := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (hdisj_e_y a₁ b₂ h)
    · exact False.elim (hdisj_e_y a₂ b₁ h.symm)
    · exact congrArg Sum.inr (y.injective h)
  have hval_inj : Function.Injective valFun := hsum_elim_inj.comp htag_inj
  have hf_inj : Function.Injective (fun v : Fin n ↦
      (⟨valFun v - 1, by
        have := (hval_bounds v).2
        rw [Fintype.card_fin]
        omega⟩ : Fin (Fintype.card (Fin n)))) := by
    intro u v h
    apply hval_inj
    have h1 := congrArg Fin.val h
    dsimp at h1
    have hu := (hval_bounds u).1
    have hv := (hval_bounds v).1
    omega
  let lam : VertexLabeling (Fin n) :=
    Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf_inj, by simp⟩)
  have hlab : ∀ v : Fin n, labelVal lam v = valFun v := by
    intro v
    change (⟨valFun v - 1, _⟩ : Fin (Fintype.card (Fin n))).1 + 1 = valFun v
    dsimp
    have := (hval_bounds v).1
    omega
  have htag_last : tag ⟨n - 1, by omega⟩ = .inl ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := by
    dsimp only [tag]
    rw [dite_eq_left rfl]
  have htag_even : ∀ (v : Fin n) (h1 : v.1 ≠ n - 1) (h2 : v.1 < 2 * (k - 1))
      (h3 : v.1 % 2 = 0), tag v = .inl ⟨v.1 / 2, by omega⟩ := by
    intro v h1 h2 h3
    dsimp only [tag]
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h3]
  have htag_odd : ∀ (v : Fin n) (h1 : v.1 ≠ n - 1) (h2 : v.1 < 2 * (k - 1))
      (h3 : v.1 % 2 ≠ 0),
      tag v = .inr ⟨v.1 / 2, by
        have hkn' : k - 1 ≤ n - k := by omega
        omega⟩ := by
    intro v h1 h2 h3
    dsimp only [tag]
    rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3]
  have htag_tail : ∀ (v : Fin n) (h1 : v.1 ≠ n - 1) (h2 : ¬ v.1 < 2 * (k - 1)),
      tag v = .inr ⟨v.1 - (k - 1), by
        have hv_lt : v.1 < n - 1 := by omega
        omega⟩ := by
    intro v h1 h2
    dsimp only [tag]
    rw [dite_eq_right h1, dite_eq_right h2]
  refine ⟨lam, ?_⟩
  ext x
  rw [mem_pinnacleSet_iff]
  constructor
  · rintro ⟨v, rfl, hp⟩
    rw [hlab v]
    rcases htu : tag v with a | b
    · change Sum.elim e y (tag v) ∈ S
      rw [htu, Sum.elim_inl]
      exact Finset.orderEmbOfFin_mem S hcard a
    · exfalso
      rcases htag_inr htu with ⟨hv_lt, hv_odd, hb_eq, hb_lt⟩ | ⟨hv_ge, hv_lt, hb_eq, hb_ge⟩
      · let w : Fin n := ⟨v.1 + 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj v w :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
        have hlt := hp.lt_of_adj hadj
        rw [hlab v, hlab w] at hlt
        change valFun w < Sum.elim e y (tag v) at hlt
        rw [htu, Sum.elim_inr] at hlt
        by_cases hwn : w.1 = n - 1
        · have hw_eq : w = ⟨n - 1, by omega⟩ := Fin.ext hwn
          have hvalw : valFun w = n := by
            change Sum.elim e y (tag w) = n
            rw [hw_eq, htag_last, Sum.elim_inl, hlast]
          rw [hvalw] at hlt
          have := hy_lt_n b
          omega
        · by_cases hw_lt : w.1 < 2 * (k - 1)
          · have htagw : tag w = .inl ⟨v.1 / 2 + 1, by dsimp [w] at hw_lt; omega⟩ := by
              convert htag_even w hwn hw_lt (by dsimp [w]; omega)
              dsimp [w]; omega
            have hvalw : valFun w = e ⟨v.1 / 2 + 1, by dsimp [w] at hw_lt; omega⟩ := by
              change Sum.elim e y (tag w) = _
              rw [htagw, Sum.elim_inl]
            rw [hvalw] at hlt
            have hlt1 : y b < y ⟨v.1 / 2 + 1, by dsimp [w] at hw_lt; omega⟩ := by
              apply y.strictMono
              change b.1 < v.1 / 2 + 1
              omega
            have hye := hy_lt_e (v.1 / 2 + 1) (by dsimp [w] at hw_lt; omega)
            omega
          · dsimp [w] at hw_lt
            have htagw : tag w = .inr ⟨w.1 - (k - 1), by omega⟩ :=
              htag_tail w hwn (by dsimp [w]; omega)
            have hvalw : valFun w = y ⟨w.1 - (k - 1), by omega⟩ := by
              change Sum.elim e y (tag w) = _
              rw [htagw, Sum.elim_inr]
            rw [hvalw] at hlt
            have hmono : y b < y ⟨w.1 - (k - 1), by omega⟩ := by
              apply y.strictMono
              change b.1 < w.1 - (k - 1)
              dsimp [w]; omega
            omega
      · let w : Fin n := ⟨v.1 + 1, by omega⟩
        have hadj : (SimpleGraph.pathGraph n).Adj v w :=
          SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
        have hlt := hp.lt_of_adj hadj
        rw [hlab v, hlab w] at hlt
        change valFun w < Sum.elim e y (tag v) at hlt
        rw [htu, Sum.elim_inr] at hlt
        by_cases hwn : w.1 = n - 1
        · have hw_eq : w = ⟨n - 1, by omega⟩ := Fin.ext hwn
          have hvalw : valFun w = n := by
            change Sum.elim e y (tag w) = n
            rw [hw_eq, htag_last, Sum.elim_inl, hlast]
          rw [hvalw] at hlt
          have := hy_lt_n b
          omega
        · have htagw : tag w = .inr ⟨w.1 - (k - 1), by omega⟩ :=
            htag_tail w hwn (by dsimp [w]; omega)
          have hvalw : valFun w = y ⟨w.1 - (k - 1), by omega⟩ := by
            change Sum.elim e y (tag w) = _
            rw [htagw, Sum.elim_inr]
          rw [hvalw] at hlt
          have hmono : y b < y ⟨w.1 - (k - 1), by omega⟩ := by
            apply y.strictMono
            change b.1 < w.1 - (k - 1)
            dsimp [w]; omega
          omega
  · intro hx
    have hx_img : x ∈ Finset.univ.image e := (Finset.image_orderEmbOfFin_univ S hcard).symm ▸ hx
    rcases Finset.mem_image.mp hx_img with ⟨j, _, rfl⟩
    by_cases hj : j.1 = k - 1
    · have hj_eq : j = ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := Fin.ext hj
      subst hj_eq
      refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩
      · rw [hlab]
        change Sum.elim e y (tag ⟨n - 1, by omega⟩) = _
        rw [htag_last, Sum.elim_inl]
      · intro w hadj
        rw [hlab, hlab]
        change Sum.elim e y (tag w) < Sum.elim e y (tag ⟨n - 1, by omega⟩)
        rw [htag_last, Sum.elim_inl, hlast]
        have hne : w ≠ ⟨n - 1, by omega⟩ := hadj.ne.symm
        have hw1 : w.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        rcases htw : tag w with a | b
        · rw [Sum.elim_inl]
          rcases htag_inl htw with ⟨hw_last, _⟩ | ⟨_, _, _, ha_lt⟩
          · exact False.elim (hw1 hw_last)
          · have halt : a < ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := Fin.mk_lt_mk.mpr ha_lt
            exact (e.strictMono halt).trans_eq hlast
        · rw [Sum.elim_inr]
          exact hy_lt_n b
    · have hj_lt : j.1 + 1 < k := by omega
      let v : Fin n := ⟨2 * j.1, by omega⟩
      refine ⟨v, ?_, ?_⟩
      · rw [hlab]
        change Sum.elim e y (tag v) = e j
        rw [htag_even v (by dsimp [v]; omega) (by dsimp [v]; omega) (by dsimp [v]; omega),
          Sum.elim_inl]
        exact congrArg e (Fin.ext (by dsimp [v]; omega))
      · intro w hadj
        have hv_val : labelVal lam v = e j := by
          rw [hlab]
          change Sum.elim e y (tag v) = e j
          rw [htag_even v (by dsimp [v]; omega) (by dsimp [v]; omega) (by dsimp [v]; omega),
            Sum.elim_inl]
          exact congrArg e (Fin.ext (by dsimp [v]; omega))
        rw [hv_val]
        rw [SimpleGraph.pathGraph_adj] at hadj
        rcases hadj with hvw | hwv
        · have hwn : w.1 ≠ n - 1 := by dsimp [v] at hvw; omega
          have hw_lt : w.1 < 2 * (k - 1) := by dsimp [v] at hvw; omega
          have hw_val : labelVal lam w = y ⟨j.1, by omega⟩ := by
            rw [hlab]
            change Sum.elim e y (tag w) = _
            rw [htag_odd w hwn hw_lt (by dsimp [v] at hvw; omega), Sum.elim_inr]
            exact congrArg y (Fin.ext (by dsimp [v] at hvw; dsimp; omega))
          rw [hw_val]
          exact hy_lt_e j.1 hj_lt
        · have hj0 : 0 < j.1 := by dsimp [v] at hwv; omega
          have hwn : w.1 ≠ n - 1 := by dsimp [v] at hwv; omega
          have hw_lt : w.1 < 2 * (k - 1) := by dsimp [v] at hwv; omega
          have hw_val : labelVal lam w = y ⟨j.1 - 1, by omega⟩ := by
            rw [hlab]
            change Sum.elim e y (tag w) = _
            rw [htag_odd w hwn hw_lt (by dsimp [v] at hwv; omega), Sum.elim_inr]
            exact congrArg y (Fin.ext (by dsimp [v] at hwv; dsimp; omega))
          rw [hw_val]
          have hym : y ⟨j.1 - 1, by omega⟩ < y ⟨j.1, by omega⟩ :=
            y.strictMono (Fin.mk_lt_mk.mpr (by omega))
          exact lt_trans hym (hy_lt_e j.1 hj_lt)

/-- Gap-count characterization of pinnacle sets of the path graph `P_n` (`2 ≤ n`). -/
theorem isPinnacleSet_pathGraph_iff_gapCount {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ (n + 1) / 2) {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k) :
    IsPinnacleSet (SimpleGraph.pathGraph n) S ↔
      (∀ i : Fin k, i.1 + 1 < k →
        i.1 + 1 ≤ gapCount n S (S.orderEmbOfFin hcard i)) ∧
      S.orderEmbOfFin hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n := by
  constructor
  · rintro ⟨lam, rfl⟩
    let S := pinnacleSet (SimpleGraph.pathGraph n) lam
    let e := S.orderEmbOfFin hcard
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hlast_mem : n ∈ S := by
      rw [← Fintype.card_fin n]
      exact card_mem_pinnacleSet (SimpleGraph.pathGraph n) lam
    have hlast_eq : e ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n := by
      rw [Finset.orderEmbOfFin_last hcard hk1]
      apply le_antisymm
      · exact (Finset.mem_Icc.mp (hsub (S.max'_mem _))).2
      · exact S.le_max' n hlast_mem
    refine ⟨fun i hi ↦ ?_, hlast_eq⟩
    by_contra hnot
    have hgap_le : gapCount (Fintype.card (Fin n)) S (e i) ≤ i.1 := by
      rw [Fintype.card_fin]
      dsimp only [S, e]
      omega
    let W : Set (Fin n) := {v : Fin n | labelVal lam v ≤ e i}
    let G_i := (SimpleGraph.pathGraph n).induce W
    have hcardW := card_sub_le_pinnacle_threshold (SimpleGraph.pathGraph n) lam hcard i
    change Nat.card W = gapCount (Fintype.card (Fin n)) S (e i) + (i.1 + 1) at hcardW
    have hW_le : Nat.card W ≤ 2 * i.1 + 1 := by omega
    let hmem : ∀ j : Fin (i.1 + 1), e ⟨j.1, by omega⟩ ∈ Finset.Icc 1 (Fintype.card (Fin n)) :=
      fun j ↦ pinnacleSet_subset_Icc (SimpleGraph.pathGraph n) lam
        (Finset.orderEmbOfFin_mem S hcard ⟨j.1, by omega⟩)
    let v_of : Fin (i.1 + 1) → Fin n := fun j ↦
      vertexOfLabel lam (Finset.mem_Icc.mp (hmem j)).1 (Finset.mem_Icc.mp (hmem j)).2
    have hv_val : ∀ j : Fin (i.1 + 1), labelVal lam (v_of j) = e ⟨j.1, by omega⟩ := fun j ↦
      labelVal_vertexOfLabel lam _ _
    have hv_inj : Function.Injective v_of := by
      intro a b hab
      have hval := congrArg (labelVal lam) hab
      rw [hv_val a, hv_val b] at hval
      have heq : (⟨a.1, by omega⟩ : Fin k) = ⟨b.1, by omega⟩ := e.injective hval
      exact Fin.ext (Fin.mk.inj heq)
    have hv_memW : ∀ j : Fin (i.1 + 1), v_of j ∈ W := by
      intro j
      change labelVal lam (v_of j) ≤ e i
      rw [hv_val j]
      exact e.monotone (by change j.1 ≤ i.1; omega)
    have hneW : Nonempty W := ⟨⟨v_of ⟨0, Nat.zero_lt_succ _⟩, hv_memW _⟩⟩
    have hacyc : G_i.IsAcyclic :=
      isAcyclic_induce_of_isAcyclic (SimpleGraph.isAcyclic_pathGraph n) W
    have hed_le : G_i.edgeSet.ncard + 1 ≤ Nat.card W := hacyc.ncard_edgeSet_add_one_le_card
    have hsum_le :=
      sum_degree_pinnacle_prefix_le_ncard_edgeSet (SimpleGraph.pathGraph n) lam hcard i
    change ∑ j : Fin (i.1 + 1), (SimpleGraph.pathGraph n).degree (v_of j) ≤ G_i.edgeSet.ncard
      at hsum_le
    let E : Finset (Fin (i.1 + 1)) :=
      Finset.univ.filter (fun j ↦ (v_of j).1 = 0 ∨ (v_of j).1 = n - 1)
    let ends : Finset (Fin n) := {⟨0, by omega⟩, ⟨n - 1, by omega⟩}
    have hE_sub : E.image v_of ⊆ ends := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, hj, rfl⟩
      rcases (Finset.mem_filter.mp hj).2 with h0 | hlast
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h0))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext hlast)))
    have hends_card : ends.card = 2 := by
      rw [Finset.card_pair]
      simp [Fin.ext_iff]
      omega
    have hE_card : E.card ≤ 2 := by
      calc E.card = (E.image v_of).card :=
          (Finset.card_image_of_injective E hv_inj).symm
        _ ≤ ends.card := Finset.card_le_card hE_sub
        _ = 2 := hends_card
    have hE_le_tot : E.card ≤ i.1 + 1 := by
      calc E.card ≤ (Finset.univ : Finset (Fin (i.1 + 1))).card := Finset.card_le_univ _
        _ = i.1 + 1 := Fintype.card_fin _
    have hsum_ge : E.card + 2 * (i.1 + 1 - E.card) ≤
        ∑ j : Fin (i.1 + 1), (SimpleGraph.pathGraph n).degree (v_of j) := by
      rw [← Finset.sum_add_sum_compl E (fun j ↦ (SimpleGraph.pathGraph n).degree (v_of j))]
      have h1 : E.card ≤ ∑ j ∈ E, (SimpleGraph.pathGraph n).degree (v_of j) := by
        calc E.card = ∑ _j ∈ E, 1 := by simp
          _ ≤ ∑ j ∈ E, (SimpleGraph.pathGraph n).degree (v_of j) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [pathGraph_degree hn]
            split_ifs <;> omega
      have h2 : 2 * (i.1 + 1 - E.card) ≤
          ∑ j ∈ Eᶜ, (SimpleGraph.pathGraph n).degree (v_of j) := by
        have hcomp : Eᶜ.card = i.1 + 1 - E.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        apply le_of_eq
        calc 2 * (i.1 + 1 - E.card)
            = ∑ _j ∈ Eᶜ, 2 := by rw [Finset.sum_const, smul_eq_mul, hcomp, Nat.mul_comm]
          _ = ∑ j ∈ Eᶜ, (SimpleGraph.pathGraph n).degree (v_of j) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hnotE : ¬((v_of j).1 = 0 ∨ (v_of j).1 = n - 1) := by
              simpa [E] using Finset.mem_compl.mp hj
            rw [pathGraph_degree hn, ite_eq_right hnotE]
      exact Nat.add_le_add h1 h2
    have hE_eq : E.card = 2 := by omega
    have hcard_eq : G_i.edgeSet.ncard + 1 = Nat.card W := by omega
    have hE_img_eq : E.image v_of = ends := by
      apply Finset.eq_of_subset_of_card_le hE_sub
      rw [Finset.card_image_of_injective E hv_inj, hE_eq, hends_card]
    have h0W : ⟨0, by omega⟩ ∈ W := by
      have hmem0 : (⟨0, by omega⟩ : Fin n) ∈ E.image v_of := by
        rw [hE_img_eq]
        exact Finset.mem_insert_self _ _
      rcases Finset.mem_image.mp hmem0 with ⟨j, _, hj⟩
      exact hj ▸ hv_memW j
    have hn1W : ⟨n - 1, by omega⟩ ∈ W := by
      have hmem1 : (⟨n - 1, by omega⟩ : Fin n) ∈ E.image v_of := by
        rw [hE_img_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_image.mp hmem1 with ⟨j, _, hj⟩
      exact hj ▸ hv_memW j
    have htree : G_i.IsTree :=
      SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr ⟨hacyc, hcard_eq⟩
    let q := (htree.connected ⟨⟨0, by omega⟩, h0W⟩ ⟨⟨n - 1, by omega⟩, hn1W⟩).some
    let q' : (SimpleGraph.hasse (Fin n)).Walk ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
      q.map (SimpleGraph.Embedding.induce (G := SimpleGraph.pathGraph n) W).toHom
    let z := vertexOfLabel lam (by omega : 1 ≤ n) (by rw [Fintype.card_fin])
    have hz_supp : z ∈ q'.support :=
      SimpleGraph.Walk.mem_support_hasse_of_ge_of_le (Fin n) q'
        (Fin.mk_le_mk.mpr (Nat.zero_le _)) (Fin.mk_le_mk.mpr (by omega))
    change z ∈ (q.map (SimpleGraph.Embedding.induce (G := SimpleGraph.pathGraph n) W).toHom).support
      at hz_supp
    rw [SimpleGraph.Walk.support_map] at hz_supp
    rcases List.mem_map.mp hz_supp with ⟨w, _, hw_eq⟩
    have hw_le : labelVal lam w.1 ≤ e i := w.2
    change w.1 = z at hw_eq
    rw [hw_eq, labelVal_vertexOfLabel] at hw_le
    have hilt : i < ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ := Fin.mk_lt_mk.mpr (by omega)
    have hlt := e.strictMono hilt
    rw [hlast_eq] at hlt
    omega
  · rintro ⟨hgap, hlast⟩
    exact isPinnacleSet_pathGraph_of_gapCount hn hk1 hkn hsub hcard hgap hlast

/-- Value characterization of pinnacle sets of the path graph `P_n` (`2 ≤ n`):
`S` is a pinnacle set iff `s_i ≥ 2 * (i + 1)` for all `i + 1 < k` and `s_{k-1} = n`. -/
theorem isPinnacleSet_pathGraph_iff {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ (n + 1) / 2) {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n) (hcard : S.card = k) :
    IsPinnacleSet (SimpleGraph.pathGraph n) S ↔
      (∀ i : Fin k, i.1 + 1 < k → 2 * (i.1 + 1) ≤ S.orderEmbOfFin hcard i) ∧
      S.orderEmbOfFin hcard ⟨k - 1, Nat.sub_lt hk1 Nat.one_pos⟩ = n := by
  rw [isPinnacleSet_pathGraph_iff_gapCount hn hk1 hkn hsub hcard]
  refine and_congr_left fun _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [gapCount_orderEmbOfFin hsub hcard i]
  constructor <;> omega

end PathGraphs

/-! ### Comparison with Permutation Pinnacle Sets (Davis et al.) -/

section DavisComparison

open PaperLib

/-- Reformulation of `Combinatorics.mem_apsIcc_iff` in terms of `S.orderEmbOfFin`:
`S ⊆ {1, ..., n}` is a permutation pinnacle set iff `2 * (i + 1) < s_i` for every `i : Fin k`. -/
theorem mem_apsIcc_iff_orderEmb {n k : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Icc 1 n)
    (hcard : S.card = k) :
    S ∈ Combinatorics.apsIcc n ↔
      ∀ i : Fin k, 2 * (i.1 + 1) < S.orderEmbOfFin hcard i := by
  let e := S.orderEmbOfFin hcard
  have hfilt_card : ∀ i : Fin k, (S.filter (· ≤ e i)).card = i.1 + 1 := by
    intro i
    have hfilt : S.filter (· ≤ e i) = (Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).image e := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxS, hle⟩
        have hx_img : x ∈ Finset.univ.image e :=
          (Finset.image_orderEmbOfFin_univ S hcard).symm ▸ hxS
        rcases Finset.mem_image.mp hx_img with ⟨j, _, rfl⟩
        exact ⟨j, e.le_iff_le.mp hle, rfl⟩
      · rintro ⟨j, hji, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem S hcard j, e.monotone hji⟩
    have hval : (Finset.univ.filter (fun j : Fin k ↦ j ≤ i)).image Fin.val =
        Finset.range (i.1 + 1) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact Nat.lt_succ_of_le hj
      · intro ha
        exact ⟨⟨a, by omega⟩, by change a ≤ i.1; omega, rfl⟩
    rw [hfilt, Finset.card_image_of_injective _ e.injective,
      ← Finset.card_image_of_injective _ Fin.val_injective, hval, Finset.card_range]
  rw [Combinatorics.mem_apsIcc_iff]
  constructor
  · rintro ⟨_, hbound⟩ i
    simpa [hfilt_card i] using hbound (e i) (Finset.orderEmbOfFin_mem S hcard i)
  · intro hbound
    refine ⟨hsub, fun s hs ↦ ?_⟩
    have hs_img : s ∈ Finset.univ.image e := (Finset.image_orderEmbOfFin_univ S hcard).symm ▸ hs
    rcases Finset.mem_image.mp hs_img with ⟨i, _, rfl⟩
    simpa [hfilt_card i] using hbound i

/-- Every permutation pinnacle set on `{1, ..., n}` containing `n` is a pinnacle set of `P_n`
(`2 ≤ n`). -/
theorem isPinnacleSet_pathGraph_of_mem_apsIcc {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ}
    (hS : S ∈ Combinatorics.apsIcc n) (hnS : n ∈ S) :
    IsPinnacleSet (SimpleGraph.pathGraph n) S := by
  have hsub := Combinatorics.subset_Icc_of_mem_apsIcc hS
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨n, hnS⟩
  have hle_aps := Combinatorics.card_le_of_mem_apsIcc hS
  have hkn : S.card ≤ (n + 1) / 2 := by omega
  have hEmb := (mem_apsIcc_iff_orderEmb hsub rfl).mp hS
  refine (isPinnacleSet_pathGraph_iff hn hk1 hkn hsub rfl).mpr ⟨?_, ?_⟩
  · intro i _
    exact le_of_lt (hEmb i)
  · rw [Finset.orderEmbOfFin_last rfl hk1]
    apply le_antisymm
    · exact (Finset.mem_Icc.mp (hsub (S.max'_mem _))).2
    · exact S.le_max' n hnS

/-- Every permutation pinnacle set on `{1, ..., n}` containing `n` is a pinnacle set of `C_n`
(`3 ≤ n`). -/
theorem isPinnacleSet_cycleGraph_of_mem_apsIcc {n : ℕ} (hn : 3 ≤ n) {S : Finset ℕ}
    (hS : S ∈ Combinatorics.apsIcc n) (hnS : n ∈ S) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) S := by
  have hsub := Combinatorics.subset_Icc_of_mem_apsIcc hS
  have hk1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨n, hnS⟩
  have hle_aps := Combinatorics.card_le_of_mem_apsIcc hS
  have hkn : S.card ≤ n / 2 := by omega
  have hEmb := (mem_apsIcc_iff_orderEmb hsub rfl).mp hS
  refine (isPinnacleSet_cycleGraph_iff hn hk1 hkn hsub rfl).mpr ⟨?_, ?_⟩
  · intro i _
    have hi := hEmb i
    omega
  · rw [Finset.orderEmbOfFin_last rfl hk1]
    apply le_antisymm
    · exact (Finset.mem_Icc.mp (hsub (S.max'_mem _))).2
    · exact S.le_max' n hnS

/-- Separation 1: `∅` is a permutation pinnacle set on `{1, ..., n}` (`1 ≤ n`), but not a
pinnacle set of `P_n`. -/
theorem empty_mem_apsIcc_not_isPinnacleSet_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    ∅ ∈ Combinatorics.apsIcc n ∧ ¬ IsPinnacleSet (SimpleGraph.pathGraph n) ∅ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨Combinatorics.empty_mem_apsIcc n, fun h ↦ ?_⟩
  exact Finset.notMem_empty _ (card_mem_of_isPinnacleSet h)

/-- Separation 2: `{3}` is a permutation pinnacle set of `[4]`, but not a pinnacle set of `P_4`.
-/
theorem singleton_three_mem_apsIcc_four_not_isPinnacleSet_pathGraph :
    ({3} : Finset ℕ) ∈ Combinatorics.apsIcc 4 ∧
      ¬ IsPinnacleSet (SimpleGraph.pathGraph 4) {3} := by
  refine ⟨?_, ?_⟩
  · rw [Combinatorics.mem_apsIcc_iff]
    decide
  · intro h
    have hmem : (4 : ℕ) ∈ ({3} : Finset ℕ) := by
      have := card_mem_of_isPinnacleSet h
      simp at this
    revert hmem
    decide

/-- Separation 3: `{2, 4}` is a pinnacle set of `P_4`, but not a permutation pinnacle set of `[4]`.
-/
theorem pair_two_four_isPinnacleSet_pathGraph_not_mem_apsIcc :
    IsPinnacleSet (SimpleGraph.pathGraph 4) {2, 4} ∧
      ({2, 4} : Finset ℕ) ∉ Combinatorics.apsIcc 4 := by
  refine ⟨?_, ?_⟩
  · have hcard : ({2, 4} : Finset ℕ).card = 2 := by decide
    have hsub : ({2, 4} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
    rw [isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hcard]
    let e := ({2, 4} : Finset ℕ).orderEmbOfFin hcard
    have he0 : e 0 ∈ ({2, 4} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 0
    have he1 : e 1 ∈ ({2, 4} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 1
    have hlt : e 0 < e 1 := e.strictMono (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton] at he0 he1
    constructor
    · intro i hi
      fin_cases i
      · change 2 ≤ e 0; omega
      · exact False.elim (by dsimp at hi; omega)
    · change e 1 = 4; omega
  · rw [Combinatorics.mem_apsIcc_iff]
    decide

/-- Separation 4: `{3, 4}` is a pinnacle set of both `C_4` and `P_4`, but not a permutation
pinnacle set of `[4]`. -/
theorem pair_three_four_isPinnacleSet_cycleGraph_and_pathGraph_not_mem_apsIcc :
    IsPinnacleSet (SimpleGraph.cycleGraph 4) {3, 4} ∧
      IsPinnacleSet (SimpleGraph.pathGraph 4) {3, 4} ∧
      ({3, 4} : Finset ℕ) ∉ Combinatorics.apsIcc 4 := by
  have hcard : ({3, 4} : Finset ℕ).card = 2 := by decide
  have hsub : ({3, 4} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
  let e := ({3, 4} : Finset ℕ).orderEmbOfFin hcard
  have he0 : e 0 ∈ ({3, 4} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 0
  have he1 : e 1 ∈ ({3, 4} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 1
  have hlt : e 0 < e 1 := e.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he0 he1
  refine ⟨?_, ?_, ?_⟩
  · rw [isPinnacleSet_cycleGraph_iff (by omega) (by omega) (by omega) hsub hcard]
    constructor
    · intro i hi
      fin_cases i
      · change 3 ≤ e 0; omega
      · exact False.elim (by dsimp at hi; omega)
    · change e 1 = 4; omega
  · rw [isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hcard]
    constructor
    · intro i hi
      fin_cases i
      · change 2 ≤ e 0; omega
      · exact False.elim (by dsimp at hi; omega)
    · change e 1 = 4; omega
  · rw [Combinatorics.mem_apsIcc_iff]
    decide

end DavisComparison

/-! ### Small-Parameter Table Checks (Tables 1 and 2) -/

section TableChecks

private lemma eq_singleton_of_card_one {S : Finset ℕ} (hcard : S.card = 1) {n : ℕ}
    (hlast : S.orderEmbOfFin hcard ⟨0, Nat.zero_lt_one⟩ = n) : S = {n} := by
  rcases Finset.card_eq_one.mp hcard with ⟨a, rfl⟩
  have ha := Finset.orderEmbOfFin_mem ({a} : Finset ℕ) hcard ⟨0, Nat.zero_lt_one⟩
  rw [Finset.mem_singleton] at ha
  rw [hlast] at ha
  rw [ha]

private lemma eq_pair_of_card_two {S : Finset ℕ} (hcard : S.card = 2) {n : ℕ}
    (hlast : S.orderEmbOfFin hcard ⟨1, by omega⟩ = n) :
    let e := S.orderEmbOfFin hcard
    e 0 < n ∧ S = {e 0, n} := by
  let e := S.orderEmbOfFin hcard
  have hlt : e 0 < e 1 := e.strictMono (by decide)
  change e 1 = n at hlast
  refine ⟨hlast ▸ hlt, ?_⟩
  have hImg : S = Finset.univ.image e := (Finset.image_orderEmbOfFin_univ S hcard).symm
  ext x
  have hx_iff : x ∈ S ↔ x ∈ Finset.univ.image e := by rw [← hImg]
  rw [hx_iff, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr hlast
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, hlast⟩

private lemma pair_orderEmbOfFin {a b : ℕ} (hab : a < b) :
    ∃ hcard : ({a, b} : Finset ℕ).card = 2,
      ({a, b} : Finset ℕ).orderEmbOfFin hcard 0 = a ∧
      ({a, b} : Finset ℕ).orderEmbOfFin hcard 1 = b := by
  have hcard : ({a, b} : Finset ℕ).card = 2 := Finset.card_pair hab.ne
  let e := ({a, b} : Finset ℕ).orderEmbOfFin hcard
  have h0 : e 0 ∈ ({a, b} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 0
  have h1 : e 1 ∈ ({a, b} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 1
  have hlt : e 0 < e 1 := e.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  refine ⟨hcard, ?_, ?_⟩ <;> dsimp only [e] at h0 h1 hlt <;> omega

private lemma eq_triple_of_card_three {S : Finset ℕ} (hcard : S.card = 3) {n : ℕ}
    (hlast : S.orderEmbOfFin hcard ⟨2, by omega⟩ = n) :
    let e := S.orderEmbOfFin hcard
    e 0 < e 1 ∧ e 1 < n ∧ S = {e 0, e 1, n} := by
  let e := S.orderEmbOfFin hcard
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  change e 2 = n at hlast
  refine ⟨h01, hlast ▸ h12, ?_⟩
  have hImg : S = Finset.univ.image e := (Finset.image_orderEmbOfFin_univ S hcard).symm
  ext x
  have hx_iff : x ∈ S ↔ x ∈ Finset.univ.image e := by rw [← hImg]
  rw [hx_iff, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hlast)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, hlast⟩

private lemma triple_orderEmbOfFin {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ∃ hcard : ({a, b, c} : Finset ℕ).card = 3,
      ({a, b, c} : Finset ℕ).orderEmbOfFin hcard 0 = a ∧
      ({a, b, c} : Finset ℕ).orderEmbOfFin hcard 1 = b ∧
      ({a, b, c} : Finset ℕ).orderEmbOfFin hcard 2 = c := by
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
    simp [hab.ne, (lt_trans hab hbc).ne]
  let e := ({a, b, c} : Finset ℕ).orderEmbOfFin hcard
  have h0 : e 0 ∈ ({a, b, c} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 0
  have h1 : e 1 ∈ ({a, b, c} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 1
  have h2 : e 2 ∈ ({a, b, c} : Finset ℕ) := Finset.orderEmbOfFin_mem _ hcard 2
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  refine ⟨hcard, ?_, ?_, ?_⟩ <;> dsimp only [e] at h0 h1 h2 h01 h12 <;> omega

private lemma singleton_isPinnacleSet_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) {n} := by
  have hsub : ({n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : ({n} : Finset ℕ).card = 1 := Finset.card_singleton n
  rw [isPinnacleSet_cycleGraph_iff hn (by omega) (by omega) hsub hcard]
  refine ⟨fun i hi ↦ False.elim (by omega), ?_⟩
  have h := Finset.orderEmbOfFin_mem ({n} : Finset ℕ) hcard ⟨0, Nat.zero_lt_one⟩
  simp only [Finset.mem_singleton] at h
  exact h

private lemma pair_isPinnacleSet_cycleGraph {n a : ℕ} (hn : 4 ≤ n) (ha3 : 3 ≤ a) (han : a < n) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) {a, n} := by
  obtain ⟨hcard, h0, h1⟩ := pair_orderEmbOfFin han
  have hsub : ({a, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [isPinnacleSet_cycleGraph_iff (by omega) (by omega) (by omega) hsub hcard]
  refine ⟨fun i hi ↦ ?_, h1⟩
  fin_cases i
  · change 3 ≤ ({a, n} : Finset ℕ).orderEmbOfFin hcard 0; omega
  · exact False.elim (by dsimp at hi; omega)

private lemma triple_isPinnacleSet_cycleGraph {n a b : ℕ} (hn : 6 ≤ n) (ha3 : 3 ≤ a)
    (hb5 : 5 ≤ b) (hab : a < b) (hbn : b < n) :
    IsPinnacleSet (SimpleGraph.cycleGraph n) {a, b, n} := by
  obtain ⟨hcard, h0, h1, h2⟩ := triple_orderEmbOfFin hab hbn
  have hsub : ({a, b, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [isPinnacleSet_cycleGraph_iff (by omega) (by omega) (by omega) hsub hcard]
  refine ⟨fun i hi ↦ ?_, h2⟩
  fin_cases i
  · change 3 ≤ ({a, b, n} : Finset ℕ).orderEmbOfFin hcard 0; omega
  · change 5 ≤ ({a, b, n} : Finset ℕ).orderEmbOfFin hcard 1; omega
  · exact False.elim (by dsimp at hi; omega)

private lemma singleton_isPinnacleSet_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    IsPinnacleSet (SimpleGraph.pathGraph n) {n} := by
  have hsub : ({n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : ({n} : Finset ℕ).card = 1 := Finset.card_singleton n
  rw [isPinnacleSet_pathGraph_iff hn (by omega) (by omega) hsub hcard]
  refine ⟨fun i hi ↦ False.elim (by omega), ?_⟩
  have h := Finset.orderEmbOfFin_mem ({n} : Finset ℕ) hcard ⟨0, Nat.zero_lt_one⟩
  simp only [Finset.mem_singleton] at h
  exact h

private lemma pair_isPinnacleSet_pathGraph {n a : ℕ} (hn : 3 ≤ n) (ha2 : 2 ≤ a) (han : a < n) :
    IsPinnacleSet (SimpleGraph.pathGraph n) {a, n} := by
  obtain ⟨hcard, h0, h1⟩ := pair_orderEmbOfFin han
  have hsub : ({a, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hcard]
  refine ⟨fun i hi ↦ ?_, h1⟩
  fin_cases i
  · change 2 ≤ ({a, n} : Finset ℕ).orderEmbOfFin hcard 0; omega
  · exact False.elim (by dsimp at hi; omega)

private lemma triple_isPinnacleSet_pathGraph {n a b : ℕ} (hn : 5 ≤ n) (ha2 : 2 ≤ a)
    (hb4 : 4 ≤ b) (hab : a < b) (hbn : b < n) :
    IsPinnacleSet (SimpleGraph.pathGraph n) {a, b, n} := by
  obtain ⟨hcard, h0, h1, h2⟩ := triple_orderEmbOfFin hab hbn
  have hsub : ({a, b, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hcard]
  refine ⟨fun i hi ↦ ?_, h2⟩
  fin_cases i
  · change 2 ≤ ({a, b, n} : Finset ℕ).orderEmbOfFin hcard 0; omega
  · change 4 ≤ ({a, b, n} : Finset ℕ).orderEmbOfFin hcard 1; omega
  · exact False.elim (by dsimp at hi; omega)

private lemma isPinnacleSet_cycleGraph_le_six {n : ℕ} (hn : 4 ≤ n) (hn6 : n ≤ 6) {S : Finset ℕ}
    (hS : IsPinnacleSet (SimpleGraph.cycleGraph n) S) :
    S = {n} ∨ (∃ a, 3 ≤ a ∧ a < n ∧ S = {a, n}) ∨
      (∃ a b, 3 ≤ a ∧ 5 ≤ b ∧ a < b ∧ b < n ∧ S = {a, b, n}) := by
  have hcard_le : S.card ≤ n / 2 := card_le_half_of_isPinnacleSet_cycleGraph (by omega) hS
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨n, by simpa using card_mem_of_isPinnacleSet hS⟩
  have hsub := isPinnacleSet_subset_Icc hS
  rw [Fintype.card_fin] at hsub
  rcases show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega with hk | hk | hk
  · have hiff := (isPinnacleSet_cycleGraph_iff (by omega) (by omega) (by omega) hsub hk).mp hS
    exact Or.inl (eq_singleton_of_card_one hk hiff.2)
  · have hiff := (isPinnacleSet_cycleGraph_iff (by omega) (by omega) (by omega) hsub hk).mp hS
    rcases eq_pair_of_card_two hk hiff.2 with ⟨hlt, hS_eq⟩
    have h0 := hiff.1 ⟨0, by omega⟩ (by simp)
    change 2 * (0 + 1) + 1 ≤ S.orderEmbOfFin hk 0 at h0
    change S.orderEmbOfFin hk 0 < n at hlt
    exact Or.inr (Or.inl ⟨S.orderEmbOfFin hk 0, by omega, hlt, hS_eq⟩)
  · have hiff := (isPinnacleSet_cycleGraph_iff (by omega) (by omega) (by omega) hsub hk).mp hS
    rcases eq_triple_of_card_three hk hiff.2 with ⟨h01, h12, hS_eq⟩
    have h0 := hiff.1 ⟨0, by omega⟩ (by simp)
    have h1 := hiff.1 ⟨1, by omega⟩ (by simp)
    change 2 * (0 + 1) + 1 ≤ S.orderEmbOfFin hk 0 at h0
    change 2 * (1 + 1) + 1 ≤ S.orderEmbOfFin hk 1 at h1
    change S.orderEmbOfFin hk 0 < S.orderEmbOfFin hk 1 at h01
    change S.orderEmbOfFin hk 1 < n at h12
    exact Or.inr (Or.inr ⟨S.orderEmbOfFin hk 0, S.orderEmbOfFin hk 1, by omega, by omega,
      h01, h12, hS_eq⟩)

private lemma isPinnacleSet_pathGraph_le_five {n : ℕ} (hn : 3 ≤ n) (hn5 : n ≤ 5) {S : Finset ℕ}
    (hS : IsPinnacleSet (SimpleGraph.pathGraph n) S) :
    S = {n} ∨ (∃ a, 2 ≤ a ∧ a < n ∧ S = {a, n}) ∨
      (∃ a b, 2 ≤ a ∧ 4 ≤ b ∧ a < b ∧ b < n ∧ S = {a, b, n}) := by
  have hcard_le : S.card ≤ (n + 1) / 2 := card_le_ceil_half_of_isPinnacleSet_pathGraph hS
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hcard_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨n, by simpa using card_mem_of_isPinnacleSet hS⟩
  have hsub := isPinnacleSet_subset_Icc hS
  rw [Fintype.card_fin] at hsub
  rcases show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega with hk | hk | hk
  · have hiff := (isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hk).mp hS
    exact Or.inl (eq_singleton_of_card_one hk hiff.2)
  · have hiff := (isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hk).mp hS
    rcases eq_pair_of_card_two hk hiff.2 with ⟨hlt, hS_eq⟩
    have h0 := hiff.1 ⟨0, by omega⟩ (by simp)
    change 2 * (0 + 1) ≤ S.orderEmbOfFin hk 0 at h0
    change S.orderEmbOfFin hk 0 < n at hlt
    exact Or.inr (Or.inl ⟨S.orderEmbOfFin hk 0, by omega, hlt, hS_eq⟩)
  · have hiff := (isPinnacleSet_pathGraph_iff (by omega) (by omega) (by omega) hsub hk).mp hS
    rcases eq_triple_of_card_three hk hiff.2 with ⟨h01, h12, hS_eq⟩
    have h0 := hiff.1 ⟨0, by omega⟩ (by simp)
    have h1 := hiff.1 ⟨1, by omega⟩ (by simp)
    change 2 * (0 + 1) ≤ S.orderEmbOfFin hk 0 at h0
    change 2 * (1 + 1) ≤ S.orderEmbOfFin hk 1 at h1
    change S.orderEmbOfFin hk 0 < S.orderEmbOfFin hk 1 at h01
    change S.orderEmbOfFin hk 1 < n at h12
    exact Or.inr (Or.inr ⟨S.orderEmbOfFin hk 0, S.orderEmbOfFin hk 1, by omega, by omega,
      h01, h12, hS_eq⟩)

/-- Exact pinnacle set family of `C_3`: `Pin(C_3) = {{3}}`. -/
theorem pinnacleSets_cycleGraph_three :
    pinnacleSets (SimpleGraph.cycleGraph 3) = {{3}} := by
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact pinnacleSets_top_fin (by omega)

/-- Exact pinnacle set family of `C_4`: `Pin(C_4) = {{4}, {3, 4}}`. -/
theorem pinnacleSets_cycleGraph_four :
    pinnacleSets (SimpleGraph.cycleGraph 4) = {{4}, {3, 4}} := by
  ext S
  rw [mem_pinnacleSets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    rcases isPinnacleSet_cycleGraph_le_six (by omega) (by omega) hS with
      rfl | ⟨a, ha3, ha4, rfl⟩ | ⟨a, b, ha3, hb5, hab, hb4, rfl⟩
    · exact Or.inl rfl
    · have : a = 3 := by omega
      subst this; exact Or.inr rfl
    · omega
  · rintro (rfl | rfl)
    · exact singleton_isPinnacleSet_cycleGraph (by omega)
    · exact pair_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega)

/-- Exact pinnacle set family of `C_5`: `Pin(C_5) = {{5}, {3, 5}, {4, 5}}`. -/
theorem pinnacleSets_cycleGraph_five :
    pinnacleSets (SimpleGraph.cycleGraph 5) = {{5}, {3, 5}, {4, 5}} := by
  ext S
  rw [mem_pinnacleSets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    rcases isPinnacleSet_cycleGraph_le_six (by omega) (by omega) hS with
      rfl | ⟨a, ha3, ha5, rfl⟩ | ⟨a, b, ha3, hb5, hab, hb5', rfl⟩
    · exact Or.inl rfl
    · rcases show a = 3 ∨ a = 4 by omega with rfl | rfl <;> simp
    · omega
  · rintro (rfl | rfl | rfl)
    · exact singleton_isPinnacleSet_cycleGraph (by omega)
    · exact pair_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega)
    · exact pair_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega)

/-- Exact pinnacle set family of `C_6`:
`Pin(C_6) = {{6}, {3, 6}, {4, 6}, {5, 6}, {3, 5, 6}, {4, 5, 6}}`. -/
theorem pinnacleSets_cycleGraph_six :
    pinnacleSets (SimpleGraph.cycleGraph 6) =
      {{6}, {3, 6}, {4, 6}, {5, 6}, {3, 5, 6}, {4, 5, 6}} := by
  ext S
  rw [mem_pinnacleSets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    rcases isPinnacleSet_cycleGraph_le_six (by omega) (by omega) hS with
      rfl | ⟨a, ha3, ha6, rfl⟩ | ⟨a, b, ha3, hb5, hab, hb6, rfl⟩
    · exact Or.inl rfl
    · rcases show a = 3 ∨ a = 4 ∨ a = 5 by omega with rfl | rfl | rfl <;> simp
    · have : b = 5 := by omega
      subst this
      rcases show a = 3 ∨ a = 4 by omega with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact singleton_isPinnacleSet_cycleGraph (by omega)
    · exact pair_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega)
    · exact pair_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega)
    · exact pair_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega)
    · exact triple_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact triple_isPinnacleSet_cycleGraph (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Exact pinnacle set family of `P_2`: `Pin(P_2) = {{2}}`. -/
theorem pinnacleSets_pathGraph_two :
    pinnacleSets (SimpleGraph.pathGraph 2) = {{2}} := by
  rw [SimpleGraph.pathGraph_two_eq_top]
  exact pinnacleSets_top_fin (by omega)

/-- Exact pinnacle set family of `P_3`: `Pin(P_3) = {{3}, {2, 3}}`. -/
theorem pinnacleSets_pathGraph_three :
    pinnacleSets (SimpleGraph.pathGraph 3) = {{3}, {2, 3}} := by
  ext S
  rw [mem_pinnacleSets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    rcases isPinnacleSet_pathGraph_le_five (by omega) (by omega) hS with
      rfl | ⟨a, ha2, ha3, rfl⟩ | ⟨a, b, ha2, hb4, hab, hb3, rfl⟩
    · exact Or.inl rfl
    · have : a = 2 := by omega
      subst this; exact Or.inr rfl
    · omega
  · rintro (rfl | rfl)
    · exact singleton_isPinnacleSet_pathGraph (by omega)
    · exact pair_isPinnacleSet_pathGraph (by omega) (by omega) (by omega)

/-- Exact pinnacle set family of `P_4`: `Pin(P_4) = {{4}, {2, 4}, {3, 4}}`. -/
theorem pinnacleSets_pathGraph_four :
    pinnacleSets (SimpleGraph.pathGraph 4) = {{4}, {2, 4}, {3, 4}} := by
  ext S
  rw [mem_pinnacleSets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    rcases isPinnacleSet_pathGraph_le_five (by omega) (by omega) hS with
      rfl | ⟨a, ha2, ha4, rfl⟩ | ⟨a, b, ha2, hb4, hab, hb4', rfl⟩
    · exact Or.inl rfl
    · rcases show a = 2 ∨ a = 3 by omega with rfl | rfl <;> simp
    · omega
  · rintro (rfl | rfl | rfl)
    · exact singleton_isPinnacleSet_pathGraph (by omega)
    · exact pair_isPinnacleSet_pathGraph (by omega) (by omega) (by omega)
    · exact pair_isPinnacleSet_pathGraph (by omega) (by omega) (by omega)

/-- Exact pinnacle set family of `P_5`:
`Pin(P_5) = {{5}, {2, 5}, {3, 5}, {4, 5}, {2, 4, 5}, {3, 4, 5}}`. -/
theorem pinnacleSets_pathGraph_five :
    pinnacleSets (SimpleGraph.pathGraph 5) =
      {{5}, {2, 5}, {3, 5}, {4, 5}, {2, 4, 5}, {3, 4, 5}} := by
  ext S
  rw [mem_pinnacleSets_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    rcases isPinnacleSet_pathGraph_le_five (by omega) (by omega) hS with
      rfl | ⟨a, ha2, ha5, rfl⟩ | ⟨a, b, ha2, hb4, hab, hb5, rfl⟩
    · exact Or.inl rfl
    · rcases show a = 2 ∨ a = 3 ∨ a = 4 by omega with rfl | rfl | rfl <;> simp
    · have : b = 4 := by omega
      subst this
      rcases show a = 2 ∨ a = 3 by omega with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact singleton_isPinnacleSet_pathGraph (by omega)
    · exact pair_isPinnacleSet_pathGraph (by omega) (by omega) (by omega)
    · exact pair_isPinnacleSet_pathGraph (by omega) (by omega) (by omega)
    · exact pair_isPinnacleSet_pathGraph (by omega) (by omega) (by omega)
    · exact triple_isPinnacleSet_pathGraph (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact triple_isPinnacleSet_pathGraph (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Exact size-`k` and total pinnacle-set counts for small cycle graphs `C_3` through `C_6`. -/
theorem cycleGraph_table_checks :
    pinnK (SimpleGraph.cycleGraph 3) 1 = 1 ∧
      pinnK (SimpleGraph.cycleGraph 4) 1 = 1 ∧
      pinnK (SimpleGraph.cycleGraph 4) 2 = 1 ∧
      pinnK (SimpleGraph.cycleGraph 5) 1 = 1 ∧
      pinnK (SimpleGraph.cycleGraph 5) 2 = 2 ∧
      pinnK (SimpleGraph.cycleGraph 6) 1 = 1 ∧
      pinnK (SimpleGraph.cycleGraph 6) 2 = 3 ∧
      pinnK (SimpleGraph.cycleGraph 6) 3 = 2 ∧
      pinn (SimpleGraph.cycleGraph 3) = 1 ∧
      pinn (SimpleGraph.cycleGraph 4) = 2 ∧
      pinn (SimpleGraph.cycleGraph 5) = 3 ∧
      pinn (SimpleGraph.cycleGraph 6) = 6 := by
  simp only [pinn_def, pinnK_def, pinnacleSetsOfCard_def, pinnacleSets_cycleGraph_three,
    pinnacleSets_cycleGraph_four, pinnacleSets_cycleGraph_five, pinnacleSets_cycleGraph_six]
  decide

/-- Exact size-`k` and total pinnacle-set counts for small path graphs `P_2` through `P_5`. -/
theorem pathGraph_table_checks :
    pinnK (SimpleGraph.pathGraph 2) 1 = 1 ∧
      pinnK (SimpleGraph.pathGraph 3) 1 = 1 ∧
      pinnK (SimpleGraph.pathGraph 3) 2 = 1 ∧
      pinnK (SimpleGraph.pathGraph 4) 1 = 1 ∧
      pinnK (SimpleGraph.pathGraph 4) 2 = 2 ∧
      pinnK (SimpleGraph.pathGraph 5) 1 = 1 ∧
      pinnK (SimpleGraph.pathGraph 5) 2 = 3 ∧
      pinnK (SimpleGraph.pathGraph 5) 3 = 2 ∧
      pinn (SimpleGraph.pathGraph 2) = 1 ∧
      pinn (SimpleGraph.pathGraph 3) = 2 ∧
      pinn (SimpleGraph.pathGraph 4) = 3 ∧
      pinn (SimpleGraph.pathGraph 5) = 6 := by
  simp only [pinn_def, pinnK_def, pinnacleSetsOfCard_def, pinnacleSets_pathGraph_two,
    pinnacleSets_pathGraph_three, pinnacleSets_pathGraph_four, pinnacleSets_pathGraph_five]
  decide

end TableChecks

end Papers.arxiv_2406_19562
