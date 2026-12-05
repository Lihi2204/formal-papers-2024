module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boštjan Brešar, Jaka Hedžet, Michael A.
   Henning, "Spreading in claw-free cubic graphs", arXiv:2411.14889,
   https://arxiv.org/abs/2411.14889. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14889.NecklaceFamilies
public import Papers.arxiv_2411_14889.TwoPercolation

/-!
# `(2, 2)`- and `(2, 1)`-Spreading in Claw-Free Cubic Graphs

Formalization of the `(2, 2)`- and `(2, 1)`-spreading results of Section 4 of
`arXiv:2411.14889` (*Spreading in claw-free cubic graphs*): equality
`σ_{(2, 2)}(G) = σ_{(2, 3)}(G)` for `K₄` and diamond-necklaces `𝒩_cubic`
(`prop1:22-spread-23spread`), the upper bound `σ_{(2, 2)}(G) ≤ σ_{(2, 3)}(G) + 1`
(`prop2:22-spread-23spread`) and two-value bounds `cor:sigma22-23`, exact `(2, 2)`-spreading
numbers for triangle-necklaces `F_{2k}` (including the counterexample at `F₂` and the
`x ↔ z`-label discrepancy in the literal set of `revised.tex` line 1378 vs. `fig:Tneck`), the
`18`-vertex separating example `fig:s22s23` with `σ_{(2, 3)} = 5` and `σ_{(2, 2)} = 6`, and the
`(2, 1)`-spreading bounds `u(G) + 1 ≤ σ_{(2, 1)}(G) ≤ u(G) + 2` (`thm:s21`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14889.spreadingNumber_diamondNecklace_two_two`,
  `Papers.arxiv_2411_14889.prop1_22_spread_23spread`
- `Papers.arxiv_2411_14889.prop2_22_spread_23spread`,
  `Papers.arxiv_2411_14889.cor_sigma22_23`
- `Papers.arxiv_2411_14889.triangleNecklace_one_spreadingNumber_two_two`,
  `Papers.arxiv_2411_14889.triangleNecklace_literal_set_not_spreading_two_two`,
  `Papers.arxiv_2411_14889.spreadingNumber_triangleNecklace_two_two`
- `Papers.arxiv_2411_14889.figS22S23Edges`, `Papers.arxiv_2411_14889.figS22S23Graph`,
  `Papers.arxiv_2411_14889.connected_figS22S23Graph`,
  `Papers.arxiv_2411_14889.isRegularOfDegree_figS22S23Graph`,
  `Papers.arxiv_2411_14889.isClawFree_figS22S23Graph`,
  `Papers.arxiv_2411_14889.isEmpty_iso_completeGraph_fin_four_figS22S23Graph`,
  `Papers.arxiv_2411_14889.unitCount_figS22S23Graph`,
  `Papers.arxiv_2411_14889.spreadingNumber_figS22S23Graph_two_three`,
  `Papers.arxiv_2411_14889.spreadingNumber_figS22S23Graph_two_two`
- `Papers.arxiv_2411_14889.thm_s21`

## Source correspondence & errata

- `revised.tex`, Section 4 (`\label{sec:2-percolation}`, lines
  1349–1497, and `fig:Tneck` lines 388–473).
- Minor, repairable discrepancies in the `F_{2k}` `(2, 2)` remarks (`revised.tex:1378`): for
  `k = 1`, `σ_{(2, 2)}(F₂) = 3 ≠ 2 = u(F₂)`; for all `k ≥ 1`, the literal text set
  `{z_i : i ∈ [2k - 1]} ∪ {x_{2k}}` fails to be `(2, 2)`-spreading under the vertex labeling of
  lines 376–384, whereas the `fig:Tneck`-aligned set (`x` and `z` swapped) gives
  `σ_{(2, 2)}(F_{2k}) = 2k` for `k ≥ 2`.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 0. Shared Cubic-Spreading and Unit Helpers -/

section Helpers

variable {V : Type*}

private lemma unit_nonempty {G : SimpleGraph V} {U : Set V} (hU : U ∈ units G) : U.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h0 ↦ (isPartition_units G).1 (h0 ▸ hU)

private lemma isPercolatingSet_of_isSpreadingSet_two {G : SimpleGraph V} {q : ℕ∞} {S : Set V}
    (hS : IsSpreadingSet G 2 q S) : IsPercolatingSet G 2 S :=
  (isSpreadingSet_top_iff_isPercolatingSet G (by omega) S).mp (hS.of_le_params le_rfl le_top)

private lemma eq_univ_of_spreadingStep_eq {G : SimpleGraph V} {p : ℕ} {q : ℕ∞} {S : Set V}
    (hS : IsSpreadingSet G p q S) (hstep : spreadingStep G p q S = S) : S = Set.univ := by
  have hiter : ∀ n : ℕ, (spreadingStep G p q)^[n] S = S := fun n ↦
    Nat.rec rfl (fun _ ih ↦ by rw [Function.iterate_succ_apply', ih, hstep]) n
  have hcl : spreadingClosure G p q S = S := by ext x; simp [mem_spreadingClosure, hiter]
  exact (((isSpreadingSet_iff G p q S).mp hS).symm.trans hcl).symm

private lemma encard_sdiff_le_two_of_adj_mem [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {C : Set V} {u x : V} (hxC : x ∈ C) (hux : G.Adj u x) :
    (G.neighborSet u \ C).encard ≤ 2 := by
  rw [← (Set.toFinite _).cast_ncard_eq]
  have hsub : G.neighborSet u \ C ⊆ G.neighborSet u \ {x} :=
    Set.sdiff_subset_sdiff le_rfl (Set.singleton_subset_iff.mpr hxC)
  have hle := Set.ncard_le_ncard hsub ((Set.toFinite _).subset Set.sdiff_subset)
  rw [Set.ncard_sdiff_singleton_of_mem hux, G.ncard_neighborSet u, hreg u] at hle
  exact_mod_cast (by omega : (G.neighborSet u \ C).ncard ≤ 2)

private lemma encard_sdiff_le_one_of_two_adj_mem [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {C : Set V} {u x y : V} (hxy : x ≠ y)
    (hxC : x ∈ C) (hyC : y ∈ C) (hux : G.Adj u x) (huy : G.Adj u y) :
    (G.neighborSet u \ C).encard ≤ 1 := by
  rw [← (Set.toFinite _).cast_ncard_eq]
  have hsub : G.neighborSet u \ C ⊆ G.neighborSet u \ {x, y} :=
    Set.sdiff_subset_sdiff le_rfl (Set.pair_subset hxC hyC)
  have hpair : ({x, y} : Set V) ⊆ G.neighborSet u := Set.pair_subset hux huy
  have hle := Set.ncard_le_ncard hsub ((Set.toFinite _).subset Set.sdiff_subset)
  rw [Set.ncard_sdiff hpair (Set.toFinite _), G.ncard_neighborSet u, hreg u,
    Set.ncard_pair hxy] at hle
  exact_mod_cast (by omega : (G.neighborSet u \ C).ncard ≤ 1)

private lemma mem_spreadingClosure_two_two_of_nbr_in [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {S : Set V} {w y z x : V} (hyz : y ≠ z)
    (hwy : G.Adj w y) (hwz : G.Adj w z) (hyC : y ∈ spreadingClosure G 2 2 S)
    (hzC : z ∈ spreadingClosure G 2 2 S) (hxC : x ∈ spreadingClosure G 2 2 S)
    (hyx : G.Adj y x) : w ∈ spreadingClosure G 2 2 S := by
  refine mem_spreadingClosure_of_step ?_
    ⟨y, ⟨hwy, hyC⟩, encard_sdiff_le_two_of_adj_mem hreg hxC hyx⟩
  have hpair : ({y, z} : Set V) ⊆ G.neighborSet w ∩ spreadingClosure G 2 2 S :=
    Set.pair_subset ⟨hwy, hyC⟩ ⟨hwz, hzC⟩
  calc (2 : ℕ∞) = ({y, z} : Set V).encard := (Set.encard_pair hyz).symm
    _ ≤ (G.neighborSet w ∩ spreadingClosure G 2 2 S).encard := Set.encard_le_encard hpair

private lemma mem_spreadingClosure_two_two_of_adj_pair [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {S : Set V} {w y z : V}
    (hyz : G.Adj y z) (hwy : G.Adj w y) (hwz : G.Adj w z)
    (hyC : y ∈ spreadingClosure G 2 2 S) (hzC : z ∈ spreadingClosure G 2 2 S) :
    w ∈ spreadingClosure G 2 2 S :=
  mem_spreadingClosure_two_two_of_nbr_in hreg hyz.ne hwy hwz hyC hzC hzC hyz

private lemma unit_subset_spreadingClosure_two_two_of_adj [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {U : Set V} (hU : U ∈ units G) {S : Set V}
    {v v₁ : V} (hv : v ∈ U) (hv₁ : v₁ ∈ U) (hvv₁ : G.Adj v v₁)
    (hvC : v ∈ spreadingClosure G 2 2 S) (hv₁C : v₁ ∈ spreadingClosure G 2 2 S) :
    U ⊆ spreadingClosure G 2 2 S := by
  let C := spreadingClosure G 2 2 S
  rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hU with
    hT | hD
  · have hclq : G.IsClique U :=
      (isTriangleIn_iff.mp (isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT).2)).2
    intro x hxU
    rcases eq_or_ne x v with rfl | hxv
    · exact hvC
    · rcases eq_or_ne x v₁ with rfl | hxv₁
      · exact hv₁C
      · exact mem_spreadingClosure_two_two_of_adj_pair hreg hvv₁ (hclq hxU hv hxv)
          (hclq hxU hv₁ hxv₁) hvC hv₁C
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hUeq, _, gac, gad, gbc, gbd, gcd,
      hdomc, hdomd, _⟩ := diamondUnit_structure hcf hreg hD
    have hdom_mem : ∀ z : V, IsDominatingInUnit G U z → z ∈ C := fun z hz ↦ by
      rcases eq_or_ne z v with rfl | hzv
      · exact hvC
      · rcases eq_or_ne z v₁ with rfl | hzv₁
        · exact hv₁C
        · exact mem_spreadingClosure_two_two_of_adj_pair hreg hvv₁
            ((isDominatingInUnit_iff.mp hz).2 v hv hzv.symm)
            ((isDominatingInUnit_iff.mp hz).2 v₁ hv₁ hzv₁.symm) hvC hv₁C
    have hcC : c ∈ C := hdom_mem c hdomc
    have hdC : d ∈ C := hdom_mem d hdomd
    intro x hxU
    rw [hUeq] at hxU
    rcases hxU with rfl | rfl | rfl | rfl
    · exact mem_spreadingClosure_two_two_of_adj_pair hreg gcd gac gad hcC hdC
    · exact mem_spreadingClosure_two_two_of_adj_pair hreg gcd gbc gbd hcC hdC
    · exact hcC
    · exact hdC

private lemma obs_adjacent_units_two_two [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {W : Set V} (hW : W ∈ units G) {S : Set V}
    {u x v v₁ : V} (huW : u ∉ W) (hv : v ∈ W) (hv₁ : v₁ ∈ W) (huv : G.Adj u v)
    (hvv₁ : G.Adj v v₁) (hux : G.Adj u x) (hxC : x ∈ spreadingClosure G 2 2 S)
    (huC : u ∈ spreadingClosure G 2 2 S) (hv₁C : v₁ ∈ spreadingClosure G 2 2 S) :
    W ⊆ spreadingClosure G 2 2 S := by
  have huv₁ : u ≠ v₁ := fun h ↦ huW (h ▸ hv₁)
  have hvC : v ∈ spreadingClosure G 2 2 S :=
    mem_spreadingClosure_two_two_of_nbr_in hreg huv₁ huv.symm hvv₁ huC hv₁C hxC hux
  exact unit_subset_spreadingClosure_two_two_of_adj hconn hcf hreg hne hW hv hv₁ hvv₁ hvC hv₁C

private lemma isPercolatingSet_inter_unit_nonempty [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {U : Set V} (hU : U ∈ units G) {S : Set V}
    (hS : IsPercolatingSet G 2 S) : (S ∩ U).Nonempty := by
  refine lem_subgraph_condition_set (r := 2) le_rfl (unit_nonempty hU) (fun v hv ↦ ?_) hS
  rw [← (Set.toFinite _).cast_ncard_eq]
  exact_mod_cast
    (ncard_neighborSet_sdiff_unit_le_one hconn hcf hreg hne hU hv).trans_lt (by omega)

private lemma ncard_inter_eq_one_of_forall_inter_nonempty [Finite V] {G : SimpleGraph V}
    {S : Set V} (hne : ∀ U ∈ units G, (S ∩ U).Nonempty) (hle : S.ncard ≤ unitCount G) :
    ∀ U ∈ units G, (S ∩ U).ncard = 1 := by
  cases nonempty_fintype V
  classical
  let Sf : Finset V := S.toFinset
  let Uf : Finset (Set V) := (units G).toFinset
  have hbi : Sf = Uf.biUnion fun U ↦ Sf ∩ U.toFinset := by
    ext v
    simp only [Sf, Uf, Finset.mem_biUnion, Finset.mem_inter, Set.mem_toFinset]
    refine ⟨fun hv ↦ ⟨unitOf G v, unitOf_mem_units G v, hv, mem_unitOf_self G v⟩,
      fun ⟨_, _, hv, _⟩ ↦ hv⟩
  have hpwd : (Uf : Set (Set V)).PairwiseDisjoint fun U ↦ Sf ∩ U.toFinset := by
    intro U hU W hW hUW
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_inter, Set.mem_toFinset]
    intro v hvU hvW
    simp only [Uf, Finset.mem_coe, Set.mem_toFinset] at hU hW
    exact Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hU hW).resolve_left hUW)
      hvU.2 hvW.2
  have hsum : Sf.card = ∑ U ∈ Uf, (Sf ∩ U.toFinset).card := by
    conv_lhs => rw [hbi, Finset.card_biUnion hpwd]
  have hge1 : ∀ U ∈ Uf, 1 ≤ (Sf ∩ U.toFinset).card := fun U hU ↦ by
    obtain ⟨v, hvS, hvU⟩ := hne U (Set.mem_toFinset.mp hU)
    exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
      ⟨Set.mem_toFinset.mpr hvS, Set.mem_toFinset.mpr hvU⟩⟩
  have hSfc : Sf.card ≤ Uf.card := by
    rwa [← Set.ncard_eq_toFinset_card' S, ← Set.ncard_eq_toFinset_card' (units G), ← unitCount_def]
  intro U hU
  have hUmem : U ∈ Uf := Set.mem_toFinset.mpr hU
  have heq : (Sf ∩ U.toFinset).card = 1 := by
    by_contra hne1
    have hgt1 : 2 ≤ (Sf ∩ U.toFinset).card := by have := hge1 U hUmem; omega
    have hadd := Finset.add_sum_erase Uf (fun W ↦ (Sf ∩ W.toFinset).card) hUmem
    have hrest : Uf.card - 1 ≤ ∑ W ∈ Uf.erase U, (Sf ∩ W.toFinset).card := by
      have h1 : Uf.card - 1 = ∑ _W ∈ Uf.erase U, 1 := by simp [Finset.card_erase_of_mem hUmem]
      rw [h1]
      exact Finset.sum_le_sum fun W hW ↦ hge1 W (Finset.mem_of_mem_erase hW)
    omega
  rw [show S ∩ U = ((Sf ∩ U.toFinset : Finset V) : Set V) by ext v; simp [Sf],
    Set.ncard_coe_finset, heq]

private lemma isDominatingInUnit_of_ncard_inter_le_one [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) {D : Set V}
    (hD : D ∈ diamondUnits G) {S : Set V} (hS : IsPercolatingSet G 2 S)
    (hle : (S ∩ D).ncard ≤ 1) {x : V} (hxS : x ∈ S) (hxD : x ∈ D) :
    IsDominatingInUnit G D x := by
  obtain ⟨a, b, c, d, hab, _, _, _, _, _, hDeq, nab, _, _, _, _, _,
    hdomc, hdomd, hNc, hNd, ⟨wa, hwa, hwa_u⟩, ⟨wb, hwb, hwb_u⟩, _⟩ :=
    diamondUnit_structure hcf hreg hD
  have hnot_dom : ∀ p q w : V, p ∈ D → q ∈ D → p ≠ q → ¬ G.Adj p q →
      (w ∉ D ∧ G.Adj q w) → (∀ y, y ∉ D ∧ G.Adj q y → y = w) →
      D = {p, q, c, d} → p = x → False := by
    rintro p q w _ hqD hpq npq ⟨_, _⟩ hw_u hDeq' rfl
    let H : Set V := D \ {p}
    have hHne : H.Nonempty := ⟨q, hqD, hpq.symm⟩
    have hHdeg : ∀ z ∈ H, (G.neighborSet z \ H).encard < (2 : ℕ∞) := by
      intro z ⟨hzD, hzp⟩
      rw [← (Set.toFinite _).cast_ncard_eq]
      have hz_cases : z = q ∨ z = c ∨ z = d := by
        rw [hDeq'] at hzD
        rcases hzD with rfl | rfl | rfl | rfl
        · exact (hzp rfl).elim
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hz_cases with rfl | rfl | rfl
      · have hsub : G.neighborSet z \ H ⊆ ({w} : Set V) := by
          rintro y ⟨gzy, hyH⟩
          by_cases hyD : y ∈ D
          · exact absurd ((by_contra fun hne ↦ hyH ⟨hyD, hne⟩ : y = p) ▸ gzy.symm) npq
          · exact Set.mem_singleton_iff.mpr (hw_u y ⟨hyD, gzy⟩)
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (by rw [Set.ncard_singleton]; omega)
      · have hsub : G.neighborSet z \ H ⊆ ({p} : Set V) := fun y ⟨gzy, hyH⟩ ↦
          Set.mem_singleton_iff.mpr (by_contra fun hyp ↦ hyH ⟨hNc gzy, hyp⟩)
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (by rw [Set.ncard_singleton]; omega)
      · have hsub : G.neighborSet z \ H ⊆ ({p} : Set V) := fun y ⟨gzy, hyH⟩ ↦
          Set.mem_singleton_iff.mpr (by_contra fun hyp ↦ hyH ⟨hNd gzy, hyp⟩)
        exact_mod_cast (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_lt
          (by rw [Set.ncard_singleton]; omega)
    obtain ⟨y, hyS, hyD, hyp⟩ := lem_subgraph_condition_set (r := 2) le_rfl hHne hHdeg hS
    have hpair : ({p, y} : Set V) ⊆ S ∩ D := by
      rintro z (rfl | rfl)
      · exact ⟨hxS, hxD⟩
      · exact ⟨hyS, hyD⟩
    have h2 := (Set.ncard_pair (Ne.symm hyp)).symm.trans_le
      (Set.ncard_le_ncard hpair ((Set.toFinite D).subset Set.inter_subset_right))
    omega
  have hxmem : x ∈ ({a, b, c, d} : Set V) := hDeq ▸ hxD
  rcases hxmem with hxa | hxb | hxc | hxd
  · exact (hnot_dom a b wb (hDeq ▸ by simp) (hDeq ▸ by simp) hab nab hwb
      (fun y hy ↦ hwb_u y hy) hDeq hxa.symm).elim
  · have hDeq' : D = {b, a, c, d} := by
      rw [hDeq]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact (hnot_dom b a wa (hDeq ▸ by simp) (hDeq ▸ by simp) hab.symm
      (fun h ↦ nab h.symm) hwa (fun y hy ↦ hwa_u y hy) hDeq' hxb.symm).elim
  · exact hxc ▸ hdomc
  · exact hxd ▸ hdomd

end Helpers

/-! ### 1. Equality for `K₄` and `𝒩_cubic` (`prop1:22-spread-23spread`) -/

section Prop1

/-- For `k ≥ 2`, the `(2, 2)`-spreading number of the diamond-necklace `N_k` equals `k + 1`. -/
theorem spreadingNumber_diamondNecklace_two_two {k : ℕ} (hk : 2 ≤ k) :
    spreadingNumber (diamondNecklace k) 2 2 = k + 1 := by
  let G := diamondNecklace k
  have hreg := isRegularOfDegree_diamondNecklace hk
  refine le_antisymm ?_ ?_
  · let S : Set (Fin k × Fin 4) :=
      insert (⟨0, by omega⟩, (3 : Fin 4)) (Set.range fun i : Fin k ↦ (i, (2 : Fin 4)))
    let C : Set (Fin k × Fin 4) := spreadingClosure G 2 2 S
    have hScard : S.ncard = k + 1 := by
      have hnot : (⟨0, by omega⟩, (3 : Fin 4)) ∉
          Set.range fun i : Fin k ↦ (i, (2 : Fin 4)) := by
        rintro ⟨i, hi⟩
        simp at hi
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _),
        Set.ncard_range_of_injective (fun _ _ h ↦ congrArg Prod.fst h), Nat.card_fin]
    have hdom_all : ∀ i : Fin k, (i, (2 : Fin 4)) ∈ C → (i, (3 : Fin 4)) ∈ C →
        (i, (0 : Fin 4)) ∈ C ∧ (i, (1 : Fin 4)) ∈ C := fun i h2 h3 ↦ by
      have hadj23 : G.Adj (i, 2) (i, 3) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj02 : G.Adj (i, 0) (i, 2) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj03 : G.Adj (i, 0) (i, 3) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj12 : G.Adj (i, 1) (i, 2) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      have hadj13 : G.Adj (i, 1) (i, 3) := diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
      exact ⟨mem_spreadingClosure_two_two_of_adj_pair hreg hadj23 hadj02 hadj03 h2 h3,
        mem_spreadingClosure_two_two_of_adj_pair hreg hadj23 hadj12 hadj13 h2 h3⟩
    have hind : ∀ m : ℕ, (hm : m < k) → ∀ s : Fin 4, (⟨m, hm⟩, s) ∈ C := by
      intro m
      induction m with
      | zero =>
        intro hm s
        have h2 : (⟨0, hm⟩, (2 : Fin 4)) ∈ C :=
          subset_spreadingClosure G 2 2 S (Or.inr ⟨⟨0, hm⟩, rfl⟩)
        have h3 : (⟨0, hm⟩, (3 : Fin 4)) ∈ C :=
          subset_spreadingClosure G 2 2 S (Or.inl rfl)
        obtain ⟨h0, h1⟩ := hdom_all ⟨0, hm⟩ h2 h3
        fin_cases s <;> assumption
      | succ m ih =>
        intro hm s
        let im : Fin k := ⟨m, by omega⟩
        let im1 : Fin k := ⟨m + 1, hm⟩
        have h0_prev : (im, (0 : Fin 4)) ∈ C := ih (by omega) 0
        have h2_prev : (im, (2 : Fin 4)) ∈ C := ih (by omega) 2
        have hadj_prev : G.Adj (im, 0) (im, 2) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have h2_cur : (im1, (2 : Fin 4)) ∈ C :=
          subset_spreadingClosure G 2 2 S (Or.inr ⟨im1, rfl⟩)
        have hne_cross : (im, (0 : Fin 4)) ≠ (im1, (2 : Fin 4)) := by
          intro h; simp [im, im1] at h
        have hadj_cross : G.Adj (im1, 1) (im, 0) := by
          rw [diamondNecklace_adj]
          refine Or.inr ⟨fun h ↦ by simp [im, im1] at h, Or.inr ⟨rfl, rfl, ?_⟩⟩
          simp [im, im1, Nat.mod_eq_of_lt hm]
        have hadj_in : G.Adj (im1, 1) (im1, 2) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have h1_cur : (im1, (1 : Fin 4)) ∈ C :=
          mem_spreadingClosure_two_two_of_nbr_in hreg hne_cross hadj_cross hadj_in
            h0_prev h2_cur h2_prev hadj_prev
        have hadj31 : G.Adj (im1, 3) (im1, 1) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have hadj32 : G.Adj (im1, 3) (im1, 2) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have hadj12 : G.Adj (im1, 1) (im1, 2) :=
          diamondNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have h3_cur : (im1, (3 : Fin 4)) ∈ C :=
          mem_spreadingClosure_two_two_of_adj_pair hreg hadj12 hadj31 hadj32 h1_cur h2_cur
        have h0_cur : (im1, (0 : Fin 4)) ∈ C := (hdom_all im1 h2_cur h3_cur).1
        fin_cases s
        · exact h0_cur
        · exact h1_cur
        · exact h2_cur
        · exact h3_cur
    have hspread : IsSpreadingSet G 2 2 S := (isSpreadingSet_iff G 2 2 S).mpr
      (Set.eq_univ_iff_forall.mpr fun ⟨i, s⟩ ↦ hind i.val i.isLt s)
    exact (spreadingNumber_le_of_isSpreadingSet hspread).trans_eq hScard
  · have hobs := (obs_basic G (p := 2) le_rfl 2).1
    have h23 : spreadingNumber G 2 3 = k + 1 := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
        spreadingNumber_eq_percolationNumber_of_isRegularOfDegree hreg (by omega) le_rfl,
        percolationNumber_diamondNecklace_two hk]
    simpa [show (2 : ℕ∞) + 1 = 3 from rfl, h23] using hobs

/-- **`prop1:22-spread-23spread`**: if `G ≃g K₄` or `G ∈ 𝒩_cubic`, then
`σ_{(2, 2)}(G) = σ_{(2, 3)}(G)`. -/
theorem prop1_22_spread_23spread {V : Type*} {G : SimpleGraph V}
    (hG : Nonempty (G ≃g completeGraph (Fin 4)) ∨ InNCubic G) :
    spreadingNumber G 2 2 = spreadingNumber G 2 3 := by
  rcases hG with hK4 | hN
  · obtain ⟨e⟩ := hK4
    rw [Iso.spreadingNumber_eq e 2 2, Iso.spreadingNumber_eq e 2 3,
      spreadingNumber_two_two_completeGraph_fin_four,
      spreadingNumber_two_three_completeGraph_fin_four]
  · obtain ⟨k, hk, ⟨e⟩⟩ := inNCubic_iff.mp hN
    have hIn : InNCubic (diamondNecklace k) :=
      inNCubic_iff.mpr ⟨k, hk, ⟨SimpleGraph.Iso.refl⟩⟩
    rw [Iso.spreadingNumber_eq e 2 2, Iso.spreadingNumber_eq e 2 3,
      spreadingNumber_diamondNecklace_two_two hk,
      cor_2percolation_three (connected_diamondNecklace hk) (isClawFree_diamondNecklace hk)
        (isRegularOfDegree_diamondNecklace hk)
        (isEmpty_iso_completeGraph_fin_four_diamondNecklace hk),
      unitCount_diamondNecklace hk]
    simp only [hIn, ↓reduceIte]

end Prop1

/-! ### 2. General `(2, 2)` Upper Bound (`prop2:22-spread-23spread` and `cor:sigma22-23`) -/

section Prop2

variable {V : Type*}

private lemma unit_preconnected' {G : SimpleGraph V} {U : Set V}
    (hU : IsTriangleUnit G U ∨ IsDiamondUnit G U) : (G.induce U).Preconnected := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rcases hU with htri | hdia
  · rcases eq_or_ne x y with rfl | hxy
    · exact Reachable.rfl
    · exact SimpleGraph.Adj.reachable (G := G.induce U)
        ((isTriangleIn_iff.mp (isTriangleUnit_iff_isTriangleIn.mp htri)).2 hx hy hxy)
  · obtain ⟨a, b, c, d, _, hac, had, hbc, hbd, hcd, hUeq, _, gac, gad, gbc, gbd, gcd⟩ :=
      isDiamondUnit_iff_exists.mp hdia
    have hcU : c ∈ U := hUeq ▸ by simp
    have hto_c : ∀ {z : V} (hz : z ∈ U), (G.induce U).Reachable ⟨z, hz⟩ ⟨c, hcU⟩ := by
      intro z hz
      rw [hUeq] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Adj.reachable (G := G.induce U) gac
      · exact SimpleGraph.Adj.reachable (G := G.induce U) gbc
      · exact Reachable.rfl
      · exact SimpleGraph.Adj.reachable (G := G.induce U) gcd.symm
    exact (hto_c hx).trans (hto_c hy).symm

private lemma exists_entry_in_unit_of_minWalk' {G : SimpleGraph V} (hconn : G.Connected)
    {A U : Set V} (hAne : A.Nonempty) (hUne : U.Nonempty) :
    ∃ a ∈ A, ∃ v ∈ U, ∃ p : G.Walk a v,
      p.length = sInf {n : ℕ | ∃ x ∈ A, ∃ y ∈ U, ∃ q : G.Walk x y, q.length = n} := by
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨v₀, hv₀⟩ := hUne
  obtain ⟨p₀⟩ := hconn a₀ v₀
  exact Nat.sInf_mem (s := {n : ℕ | ∃ x ∈ A, ∃ y ∈ U, ∃ q : G.Walk x y, q.length = n})
    ⟨p₀.length, a₀, ha₀, v₀, hv₀, p₀, rfl⟩

private lemma walk_first_step' {G : SimpleGraph V} {x y : V} (r : G.Walk x y) (hxy : x ≠ y) :
    ∃ z : V, G.Adj x z ∧ ∃ q : G.Walk z y, q.length + 1 = r.length := by
  cases r with
  | nil => exact (hxy rfl).elim
  | cons hadj q => exact ⟨_, hadj, q, rfl⟩

private lemma spreadingNumber_two_two_le_of_not_inNCubic [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) (hnot : ¬ InNCubic G) :
    spreadingNumber G 2 2 ≤ spreadingNumber G 2 3 + 1 := by
  cases nonempty_fintype V
  classical
  obtain ⟨T₁, hT₁, C_a, C_b, hComp⟩ := lem_special_triangle_unit hconn hcf hreg hne hnot
  have hT₁u : T₁ ∈ units G := (mem_triangleUnits_iff.mp hT₁).1
  have hT₁tri : IsTriangleIn G T₁ :=
    isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT₁).2
  have hT₁clq : G.IsClique T₁ := (isTriangleIn_iff.mp hT₁tri).2
  obtain ⟨a, b, c, hab, hac, hbc, hT₁eq, _, _, _⟩ := isTriangleIn_iff_exists_three.mp hT₁tri
  let H : SimpleGraph (T₁ᶜ : Set V) := G.induce (T₁ᶜ : Set V)
  have hex_ext : ∀ t ∈ T₁, ∃ w : V, w ∉ T₁ ∧ G.Adj t w := fun t ht ↦ by
    obtain ⟨w, hw, _⟩ := ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT₁ ht
    exact ⟨w, hw⟩
  have haT : a ∈ T₁ := hT₁eq ▸ by simp
  have hbT : b ∈ T₁ := hT₁eq ▸ by simp
  have hcT : c ∈ T₁ := hT₁eq ▸ by simp
  let wa := (hex_ext a haT).choose
  let wb := (hex_ext b hbT).choose
  let wc := (hex_ext c hcT).choose
  have hwa : wa ∉ T₁ ∧ G.Adj a wa := (hex_ext a haT).choose_spec
  have hwb : wb ∉ T₁ ∧ G.Adj b wb := (hex_ext b hbT).choose_spec
  have hwc : wc ∉ T₁ ∧ G.Adj c wc := (hex_ext c hcT).choose_spec
  let ca := H.connectedComponentMk ⟨wa, hwa.1⟩
  let cb := H.connectedComponentMk ⟨wb, hwb.1⟩
  let cc := H.connectedComponentMk ⟨wc, hwc.1⟩
  have hpair_same : ∃ t₁ ∈ T₁, ∃ t₂ ∈ T₁, t₁ ≠ t₂ ∧ ∃ w₁ w₂ : V,
      ∃ hw₁ : w₁ ∉ T₁, ∃ hw₂ : w₂ ∉ T₁, G.Adj t₁ w₁ ∧ G.Adj t₂ w₂ ∧
      H.connectedComponentMk ⟨w₁, hw₁⟩ = H.connectedComponentMk ⟨w₂, hw₂⟩ := by
    by_cases h12 : ca = cb
    · exact ⟨a, haT, b, hbT, hab, wa, wb, hwa.1, hwb.1, hwa.2, hwb.2, h12⟩
    · by_cases h13 : ca = cc
      · exact ⟨a, haT, c, hcT, hac, wa, wc, hwa.1, hwc.1, hwa.2, hwc.2, h13⟩
      · have h23 : cb = cc := by
          rcases hComp ca with h1 | h1 <;> rcases hComp cb with h2 | h2 <;>
            rcases hComp cc with h3 | h3 <;> simp_all
        exact ⟨b, hbT, c, hcT, hbc, wb, wc, hwb.1, hwc.1, hwb.2, hwc.2, h23⟩
  obtain ⟨t₁, ht₁T, t₂, ht₂T, ht₁₂, w₁, w₂, hw₁T, hw₂T, _, gt₂w₂, hw₁₂⟩ := hpair_same
  let C₁ : H.ConnectedComponent := H.connectedComponentMk ⟨w₁, hw₁T⟩
  let S₁ : Set V := Subtype.val '' C₁.supp
  have hw₁S₁ : w₁ ∈ S₁ := ⟨⟨w₁, hw₁T⟩, rfl, rfl⟩
  have hw₂S₁ : w₂ ∈ S₁ := ⟨⟨w₂, hw₂T⟩, hw₁₂.symm, rfl⟩
  have hS₁_disj_T₁ : Disjoint S₁ T₁ := by
    rw [Set.disjoint_left]; rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx
  let U₁ : Set V := unitOf G w₁
  have hU₁ : U₁ ∈ units G := unitOf_mem_units G w₁
  have hU₁ne : U₁ ≠ T₁ := fun heq ↦ hw₁T (heq ▸ mem_unitOf_self G w₁)
  have hunit_sub_or_disj : ∀ U ∈ units G, U ≠ T₁ → (U ⊆ S₁ ↔ (U ∩ S₁).Nonempty) := by
    intro U hU hUT₁
    refine ⟨fun hsub ↦ let ⟨x, hx⟩ := unit_nonempty hU; ⟨x, hx, hsub hx⟩, fun ⟨x, hxU, hxS₁⟩ ↦ ?_⟩
    have hUdisj : Disjoint U T₁ := (eq_or_disjoint_of_mem_units hU hT₁u).resolve_left hUT₁
    have hUshape := (isDeltaDPartition_iff.mp (isDeltaDPartition_units hconn hcf hreg hne)).2 U hU
    intro y hyU
    have hxT₁ : x ∉ T₁ := Set.disjoint_left.mp hUdisj hxU
    have hyT₁ : y ∉ T₁ := Set.disjoint_left.mp hUdisj hyU
    obtain ⟨p⟩ := unit_preconnected' hUshape ⟨y, hyU⟩ ⟨x, hxU⟩
    have hp' : H.Walk ⟨y, hyT₁⟩ ⟨x, hxT₁⟩ :=
      (p.map (Embedding.induce U).toHom).induce (T₁ᶜ) fun z hz ↦ by
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨⟨a', ha'⟩, _, hza⟩ := hz
        dsimp at hza; rw [← hza]; exact Set.disjoint_left.mp hUdisj ha'
    obtain ⟨⟨a', ha'⟩, haC₁, hax⟩ := hxS₁
    have hxC₁ : ⟨x, hxT₁⟩ ∈ C₁.supp := by cases hax; exact haC₁
    have hyC₁ : ⟨y, hyT₁⟩ ∈ C₁.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hxC₁ ⊢
      exact (ConnectedComponent.eq.mpr hp'.reachable).trans hxC₁
    exact ⟨⟨y, hyT₁⟩, hyC₁, rfl⟩
  have hU₁sub : U₁ ⊆ S₁ :=
    (hunit_sub_or_disj U₁ hU₁ hU₁ne).mpr ⟨w₁, mem_unitOf_self G w₁, hw₁S₁⟩
  have hnbr_in_unit : ∀ {U : Set V}, U ∈ units G → ∀ {v : V}, v ∈ U →
      ∃ s ∈ U, G.Adj v s := fun {U} hU {v} hv ↦ by
    have h2 := two_le_ncard_neighborSet_inter_unit hconn hcf hreg hne hU hv
    obtain ⟨s, hvs, hsU⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v ∩ U).ncard ≠ 0)
    exact ⟨s, hsU, hvs⟩
  let dIn (U : Set V) : ℕ := sInf {n : ℕ | ∃ u ∈ U₁, ∃ v ∈ U,
    ∃ hu : u ∉ T₁, ∃ hv : v ∉ T₁, ∃ p : H.Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length = n}
  have hexIn : ∀ U ∈ units G, U ⊆ S₁ → U ≠ U₁ →
      ∃ v ∈ U, ∃ y : V, y ∉ U ∧ y ∈ S₁ ∧ G.Adj y v ∧
        (unitOf G y = U₁ ∨ dIn (unitOf G y) < dIn U) := by
    intro U hU hUS₁ hUU₁
    obtain ⟨v₀, hv₀⟩ := unit_nonempty hU
    obtain ⟨⟨a₀, ha₀⟩, ha₀C₁, ha₀eq⟩ := hUS₁ hv₀
    have hv₀T₁ : v₀ ∉ T₁ := by cases ha₀eq; exact ha₀
    have hv₀C₁ : ⟨v₀, hv₀T₁⟩ ∈ C₁.supp := by cases ha₀eq; exact ha₀C₁
    obtain ⟨p₀⟩ := C₁.connected_toSimpleGraph ⟨⟨w₁, hw₁T⟩, rfl⟩ ⟨⟨v₀, hv₀T₁⟩, hv₀C₁⟩
    let p₀H : H.Walk ⟨w₁, hw₁T⟩ ⟨v₀, hv₀T₁⟩ := p₀.map C₁.toSimpleGraph_hom
    have hne_set : {n : ℕ | ∃ u ∈ U₁, ∃ v ∈ U, ∃ hu : u ∉ T₁, ∃ hv : v ∉ T₁,
        ∃ p : H.Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length = n}.Nonempty :=
      ⟨p₀H.length, w₁, mem_unitOf_self G w₁, v₀, hv₀, hw₁T, hv₀T₁, p₀H, rfl⟩
    obtain ⟨u, huU₁, v, hvU, huT, hvT, p, hplen⟩ := Nat.sInf_mem hne_set
    have huv : (⟨u, huT⟩ : (T₁ᶜ : Set V)) ≠ ⟨v, hvT⟩ := fun h ↦ by
      have huv' : u = v := congrArg Subtype.val h
      rw [huv'] at huU₁
      exact Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hU₁ hU).resolve_left hUU₁.symm)
        huU₁ hvU
    obtain ⟨⟨y, hyT⟩, hvy, q, hqlen⟩ := walk_first_step' p.reverse huv.symm
    have hqrev_len : q.reverse.length + 1 = dIn U := by
      simpa [Walk.length_reverse, hplen] using hqlen
    have hyU : y ∉ U := fun hyU' ↦ by
      have hle : dIn U ≤ q.reverse.length :=
        Nat.sInf_le ⟨u, huU₁, y, hyU', huT, hyT, q.reverse, rfl⟩
      omega
    have hvC₁ : ⟨v, hvT⟩ ∈ C₁.supp := by
      obtain ⟨⟨a', ha'⟩, ha'C₁, ha'eq⟩ := hUS₁ hvU
      cases ha'eq; exact ha'C₁
    have hyC₁ : ⟨y, hyT⟩ ∈ C₁.supp := C₁.mem_supp_of_adj_mem_supp hvC₁ hvy
    have hyS₁ : y ∈ S₁ := ⟨⟨y, hyT⟩, hyC₁, rfl⟩
    refine ⟨v, hvU, y, hyU, hyS₁, hvy.symm, ?_⟩
    by_cases hWU₁ : unitOf G y = U₁
    · exact Or.inl hWU₁
    · refine Or.inr ?_
      have hle : dIn (unitOf G y) ≤ q.reverse.length :=
        Nat.sInf_le ⟨u, huU₁, y, mem_unitOf_self G y, huT, hyT, q.reverse, rfl⟩
      omega
  let dOut (U : Set V) : ℕ :=
    sInf {n : ℕ | ∃ t ∈ T₁, ∃ v ∈ U, ∃ p : G.Walk t v, p.length = n}
  have hexOut : ∀ U ∈ units G, ¬ U ⊆ S₁ → U ≠ T₁ →
      ∃ v ∈ U, ∃ y : V, y ∉ U ∧ y ∉ S₁ ∧ G.Adj y v ∧
        (unitOf G y = T₁ ∨ dOut (unitOf G y) < dOut U) := by
    intro U hU hnotS₁ hUT₁
    obtain ⟨t, htT₁, v, hvU, p, hplen⟩ :=
      exists_entry_in_unit_of_minWalk' hconn ⟨t₁, ht₁T⟩ (unit_nonempty hU)
    have htv : t ≠ v := fun h ↦
      Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hT₁u hU).resolve_left hUT₁.symm)
        htT₁ (h ▸ hvU)
    obtain ⟨y, hvy, q, hqlen⟩ := walk_first_step' p.reverse htv.symm
    have hqrev_len : q.reverse.length + 1 = dOut U := by
      simpa [Walk.length_reverse, hplen] using hqlen
    have hyU : y ∉ U := fun hyU' ↦ by
      have hle : dOut U ≤ q.reverse.length :=
        Nat.sInf_le ⟨t, htT₁, y, hyU', q.reverse, rfl⟩
      omega
    have hyS₁ : y ∉ S₁ := fun ⟨⟨a', ha'⟩, ha'C₁, ha'eq⟩ ↦ by
      cases ha'eq
      have hvT₁ : v ∉ T₁ :=
        Set.disjoint_left.mp ((eq_or_disjoint_of_mem_units hU hT₁u).resolve_left hUT₁) hvU
      have hvC₁ : ⟨v, hvT₁⟩ ∈ C₁.supp :=
        C₁.mem_supp_of_adj_mem_supp ha'C₁ (show H.Adj ⟨a', ha'⟩ ⟨v, hvT₁⟩ from hvy.symm)
      have hvS₁ : v ∈ S₁ := ⟨⟨v, hvT₁⟩, hvC₁, rfl⟩
      exact hnotS₁ ((hunit_sub_or_disj U hU hUT₁).mpr ⟨v, hvU, hvS₁⟩)
    refine ⟨v, hvU, y, hyU, hyS₁, hvy.symm, ?_⟩
    by_cases hWT₁ : unitOf G y = T₁
    · exact Or.inl hWT₁
    · refine Or.inr ?_
      have hle : dOut (unitOf G y) ≤ q.reverse.length :=
        Nat.sInf_le ⟨t, htT₁, y, mem_unitOf_self G y, q.reverse, rfl⟩
      omega
  let pick (U : Set V) : V :=
    if hU : U ∈ units G then
      if hT : U = T₁ then t₁
      else if hU1 : U = U₁ then (hnbr_in_unit hU₁ (mem_unitOf_self G w₁)).choose
      else if hS1 : U ⊆ S₁ then
        (hnbr_in_unit hU (hexIn U hU hS1 hU1).choose_spec.1).choose
      else
        (hnbr_in_unit hU (hexOut U hU hS1 hT).choose_spec.1).choose
    else t₁
  let S : Set V := pick '' units G
  let S' : Set V := insert w₁ S
  have hS'card : S'.ncard ≤ unitCount G + 1 :=
    (Set.ncard_insert_le w₁ S).trans (Nat.add_le_add_right
      ((Set.ncard_image_le (Set.toFinite (units G))).trans_eq (unitCount_def G).symm) 1)
  let C : Set V := spreadingClosure G 2 2 S'
  have hpick_in_C : ∀ U ∈ units G, pick U ∈ C := fun U hU ↦
    subset_spreadingClosure G 2 2 S' (Or.inr ⟨U, hU, rfl⟩)
  have ht₁C : t₁ ∈ C := by
    have hpt : pick T₁ = t₁ := by dsimp only [pick]; split_ifs <;> first | rfl | contradiction
    exact hpt ▸ hpick_in_C T₁ hT₁u
  have hw₁C : w₁ ∈ C := subset_spreadingClosure G 2 2 S' (Or.inl rfl)
  have hU₁C : U₁ ⊆ C := by
    let s₁ := (hnbr_in_unit hU₁ (mem_unitOf_self G w₁)).choose
    have hs₁_spec := (hnbr_in_unit hU₁ (mem_unitOf_self G w₁)).choose_spec
    have hpU₁ : pick U₁ = s₁ := by
      dsimp only [pick]; split_ifs <;> first | rfl | contradiction
    have hs₁C : s₁ ∈ C := hpU₁ ▸ hpick_in_C U₁ hU₁
    exact unit_subset_spreadingClosure_two_two_of_adj hconn hcf hreg hne hU₁
      (mem_unitOf_self G w₁) hs₁_spec.1 hs₁_spec.2 hw₁C hs₁C
  have hunit_nbr_in_C : ∀ {A : Set V}, A ∈ units G → A ⊆ C → ∀ x ∈ A, ∃ z ∈ C, G.Adj x z := by
    intro A hA hAC x hxA
    obtain ⟨z, hzA, hxz⟩ := hnbr_in_unit hA hxA
    exact ⟨z, hAC hzA, hxz⟩
  have hS₁C_ind : ∀ n : ℕ, ∀ U ∈ units G, U ⊆ S₁ → dIn U = n → U ⊆ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU hUS₁ hdn
      by_cases hUU₁ : U = U₁
      · exact hUU₁ ▸ hU₁C
      · have hUT₁ : U ≠ T₁ := fun heq ↦
          let ⟨x, hx⟩ := unit_nonempty hU
          Set.disjoint_left.mp hS₁_disj_T₁ (hUS₁ hx) (heq ▸ hx)
        let v := (hexIn U hU hUS₁ hUU₁).choose
        have hvU : v ∈ U := (hexIn U hU hUS₁ hUU₁).choose_spec.1
        obtain ⟨y, hyU, hyS₁, gyv, hor⟩ := (hexIn U hU hUS₁ hUU₁).choose_spec.2
        let s := (hnbr_in_unit hU (hexIn U hU hUS₁ hUU₁).choose_spec.1).choose
        have hs_spec := (hnbr_in_unit hU (hexIn U hU hUS₁ hUU₁).choose_spec.1).choose_spec
        have hpU : pick U = s := by dsimp only [pick]; split_ifs; rfl
        have hsC : s ∈ C := hpU ▸ hpick_in_C U hU
        have hWyC : unitOf G y ⊆ C := by
          have hWT₁ : unitOf G y ≠ T₁ := fun heq ↦
            Set.disjoint_left.mp hS₁_disj_T₁ hyS₁ (heq ▸ mem_unitOf_self G y)
          have hWS₁ : unitOf G y ⊆ S₁ :=
            (hunit_sub_or_disj _ (unitOf_mem_units G y) hWT₁).mpr
              ⟨y, mem_unitOf_self G y, hyS₁⟩
          rcases hor with hWU₁ | hlt
          · exact hWU₁ ▸ hU₁C
          · exact ih (dIn (unitOf G y)) (hdn ▸ hlt) (unitOf G y) (unitOf_mem_units G y)
              hWS₁ rfl
        obtain ⟨z, hzC, hyz⟩ :=
          hunit_nbr_in_C (unitOf_mem_units G y) hWyC y (mem_unitOf_self G y)
        exact obs_adjacent_units_two_two hconn hcf hreg hne hU hyU hvU hs_spec.1 gyv hs_spec.2
          hyz hzC (hWyC (mem_unitOf_self G y)) hsC
  have hS₁C : S₁ ⊆ C := fun x hxS₁ ↦ by
    have hxT₁ : unitOf G x ≠ T₁ := fun heq ↦
      Set.disjoint_left.mp hS₁_disj_T₁ hxS₁ (heq ▸ mem_unitOf_self G x)
    have hxsub : unitOf G x ⊆ S₁ :=
      (hunit_sub_or_disj _ (unitOf_mem_units G x) hxT₁).mpr ⟨x, mem_unitOf_self G x, hxS₁⟩
    exact hS₁C_ind (dIn (unitOf G x)) (unitOf G x) (unitOf_mem_units G x) hxsub rfl
      (mem_unitOf_self G x)
  have hT₁C : T₁ ⊆ C := by
    have hUw₂T₁ : unitOf G w₂ ≠ T₁ := fun heq ↦ hw₂T (heq ▸ mem_unitOf_self G w₂)
    have hUw₂sub : unitOf G w₂ ⊆ S₁ :=
      (hunit_sub_or_disj _ (unitOf_mem_units G w₂) hUw₂T₁).mpr
        ⟨w₂, mem_unitOf_self G w₂, hw₂S₁⟩
    have hUw₂C : unitOf G w₂ ⊆ C := hUw₂sub.trans hS₁C
    obtain ⟨z, hzC, hw₂z⟩ :=
      hunit_nbr_in_C (unitOf_mem_units G w₂) hUw₂C w₂ (mem_unitOf_self G w₂)
    exact obs_adjacent_units_two_two hconn hcf hreg hne hT₁u hw₂T ht₂T ht₁T gt₂w₂.symm
      (hT₁clq ht₂T ht₁T ht₁₂.symm) hw₂z hzC (hS₁C hw₂S₁) ht₁C
  have hOutC_ind : ∀ n : ℕ, ∀ U ∈ units G, ¬ U ⊆ S₁ → U ≠ T₁ → dOut U = n → U ⊆ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro U hU hnotS₁ hUT₁ hdn
      have hUU₁ : U ≠ U₁ := fun heq ↦ hnotS₁ (heq ▸ hU₁sub)
      let v := (hexOut U hU hnotS₁ hUT₁).choose
      have hvU : v ∈ U := (hexOut U hU hnotS₁ hUT₁).choose_spec.1
      obtain ⟨y, hyU, hyS₁, gyv, hor⟩ := (hexOut U hU hnotS₁ hUT₁).choose_spec.2
      let s := (hnbr_in_unit hU (hexOut U hU hnotS₁ hUT₁).choose_spec.1).choose
      have hs_spec := (hnbr_in_unit hU (hexOut U hU hnotS₁ hUT₁).choose_spec.1).choose_spec
      have hpU : pick U = s := by dsimp only [pick]; split_ifs; rfl
      have hsC : s ∈ C := hpU ▸ hpick_in_C U hU
      have hWyC : unitOf G y ⊆ C := by
        by_cases hWT₁ : unitOf G y = T₁
        · exact hWT₁ ▸ hT₁C
        · have hlt : dOut (unitOf G y) < dOut U := hor.resolve_left hWT₁
          have hWnotS₁ : ¬ unitOf G y ⊆ S₁ := fun hsub ↦ hyS₁ (hsub (mem_unitOf_self G y))
          exact ih (dOut (unitOf G y)) (hdn ▸ hlt) (unitOf G y) (unitOf_mem_units G y)
            hWnotS₁ hWT₁ rfl
      obtain ⟨z, hzC, hyz⟩ := hunit_nbr_in_C (unitOf_mem_units G y) hWyC y (mem_unitOf_self G y)
      exact obs_adjacent_units_two_two hconn hcf hreg hne hU hyU hvU hs_spec.1 gyv hs_spec.2
        hyz hzC (hWyC (mem_unitOf_self G y)) hsC
  have hspread : IsSpreadingSet G 2 2 S' := by
    refine (isSpreadingSet_iff G 2 2 S').mpr (Set.eq_univ_iff_forall.mpr fun x ↦ ?_)
    let U := unitOf G x
    have hU : U ∈ units G := unitOf_mem_units G x
    by_cases hUT₁ : U = T₁
    · exact hT₁C (hUT₁ ▸ mem_unitOf_self G x)
    · by_cases hUS₁ : U ⊆ S₁
      · exact hS₁C (hUS₁ (mem_unitOf_self G x))
      · exact hOutC_ind (dOut U) U hU hUS₁ hUT₁ rfl (mem_unitOf_self G x)
  have h23 : spreadingNumber G 2 3 = unitCount G := by
    simp only [cor_2percolation_three hconn hcf hreg hne, hnot, ↓reduceIte]
  exact (spreadingNumber_le_of_isSpreadingSet hspread).trans (hS'card.trans_eq (by rw [h23]))

/-- **`prop2:22-spread-23spread`**: for every finite connected claw-free cubic graph `G`,
`σ_{(2, 2)}(G) ≤ σ_{(2, 3)}(G) + 1`. -/
theorem prop2_22_spread_23spread {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    spreadingNumber G 2 2 ≤ spreadingNumber G 2 3 + 1 := by
  by_cases hK4 : Nonempty (G ≃g completeGraph (Fin 4))
  · exact (prop1_22_spread_23spread (Or.inl hK4)).le.trans (Nat.le_succ _)
  · have hne : IsEmpty (G ≃g completeGraph (Fin 4)) := not_nonempty_iff.mp hK4
    by_cases hN : InNCubic G
    · exact (prop1_22_spread_23spread (Or.inr hN)).le.trans (Nat.le_succ _)
    · exact spreadingNumber_two_two_le_of_not_inNCubic hconn hcf hreg hne hN

/-- **`cor:sigma22-23`**: for every finite connected claw-free cubic graph `G`,
`σ_{(2, 3)}(G) ≤ σ_{(2, 2)}(G) ≤ σ_{(2, 3)}(G) + 1` and
`u(G) ≤ σ_{(2, 2)}(G) ≤ u(G) + 1`. -/
theorem cor_sigma22_23 {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    spreadingNumber G 2 3 ≤ spreadingNumber G 2 2 ∧
      spreadingNumber G 2 2 ≤ spreadingNumber G 2 3 + 1 ∧
      unitCount G ≤ spreadingNumber G 2 2 ∧
      spreadingNumber G 2 2 ≤ unitCount G + 1 := by
  have hlow : spreadingNumber G 2 3 ≤ spreadingNumber G 2 2 := by
    have hobs := (obs_basic G (p := 2) le_rfl 2).1
    simpa [show (2 : ℕ∞) + 1 = 3 from rfl] using hobs
  have hup : spreadingNumber G 2 2 ≤ spreadingNumber G 2 3 + 1 :=
    prop2_22_spread_23spread hconn hcf hreg
  refine ⟨hlow, hup, ?_⟩
  by_cases hK4 : Nonempty (G ≃g completeGraph (Fin 4))
  · obtain ⟨e⟩ := hK4
    rw [Iso.unitCount_eq e, unitCount_completeGraph_fin_four,
      Iso.spreadingNumber_eq e 2 2, spreadingNumber_two_two_completeGraph_fin_four]
    omega
  · have hne : IsEmpty (G ≃g completeGraph (Fin 4)) := not_nonempty_iff.mp hK4
    have h23 := cor_2percolation_three hconn hcf hreg hne
    by_cases hN : InNCubic G
    · have h1 := prop1_22_spread_23spread (Or.inr hN)
      simp only [hN, ↓reduceIte] at h23
      omega
    · simp only [hN, ↓reduceIte] at h23
      omega

end Prop2

/-! ### 3. Exact `(2, 2)`-Spreading Numbers for `F_{2k}` and Source Discrepancy -/

section TriangleNecklaces

private lemma triangleNecklace_adj_diff {k : ℕ} {u v : Fin (2 * k) × Fin 3} (hne : u.1 ≠ v.1)
    (hadj : (triangleNecklace k).Adj u v) : u.2 = v.2 := by
  rw [triangleNecklace_adj] at hadj
  rcases hadj with ⟨h1, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
  · exact (hne h1).elim
  · rw [h1, h2]
  · rw [h1, h2]
  · rw [h1, h2]

/-- On the triangular prism `F₂ ≅ K₃ □ K₂`, `σ_{(2, 2)}(F₂) = 3 ≠ u(F₂) = 2`. -/
theorem triangleNecklace_one_spreadingNumber_two_two :
    spreadingNumber (triangleNecklace 1) 2 2 = 3 := by
  let G := triangleNecklace 1
  have hconn := connected_triangleNecklace (k := 1) le_rfl
  have hcf := isClawFree_triangleNecklace (k := 1) le_rfl
  have hreg := isRegularOfDegree_triangleNecklace (k := 1) le_rfl
  have hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)) :=
    isEmpty_iso_completeGraph_fin_four_triangleNecklace
  refine le_antisymm ?_ ?_
  · have hle := (cor_sigma22_23 hconn hcf hreg).2.2.2
    rwa [unitCount_triangleNecklace le_rfl] at hle
  · refine le_spreadingNumber_iff.mpr fun S hS ↦ ?_
    by_contra! hlt
    have hSle : S.ncard ≤ 2 := by omega
    have hperc : IsPercolatingSet G 2 S := isPercolatingSet_of_isSpreadingSet_two hS
    have hne_u : ∀ U ∈ units G, (S ∩ U).Nonempty :=
      fun U hU ↦ isPercolatingSet_inter_unit_nonempty hconn hcf hreg hneK4 hU hperc
    have hU0 : triangleNecklaceUnit 1 0 ∈ units G := by
      rw [units_triangleNecklace le_rfl]; exact ⟨0, rfl⟩
    have hU1 : triangleNecklaceUnit 1 1 ∈ units G := by
      rw [units_triangleNecklace le_rfl]; exact ⟨1, rfl⟩
    obtain ⟨u₀, hu₀S, hu₀U⟩ := hne_u _ hU0
    obtain ⟨u₁, hu₁S, hu₁U⟩ := hne_u _ hU1
    have hu₀1 : u₀.1 = 0 := mem_triangleNecklaceUnit_iff.mp hu₀U
    have hu₁1 : u₁.1 = 1 := mem_triangleNecklaceUnit_iff.mp hu₁U
    have hu₀ne₁ : u₀ ≠ u₁ := fun h ↦ by
      have : (0 : Fin 2) = 1 := hu₀1.symm.trans ((congrArg Prod.fst h).trans hu₁1)
      exact absurd this (by decide)
    have hpair_eq : ({u₀, u₁} : Set (Fin (2 * 1) × Fin 3)) = S :=
      Set.eq_of_subset_of_ncard_le (Set.pair_subset hu₀S hu₁S)
        (by rw [Set.ncard_pair hu₀ne₁]; exact hSle) (Set.toFinite S)
    have hScard2 : S.ncard = 2 := by rw [← hpair_eq, Set.ncard_pair hu₀ne₁]
    have hS_ne_univ : S ≠ Set.univ := fun heq ↦ by
      have hcard : S.ncard = 6 := by
        rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
      omega
    have hstep_ne : spreadingStep G 2 2 S ≠ S := fun hfix ↦
      hS_ne_univ (eq_univ_of_spreadingStep_eq hS hfix)
    have hss : S ⊂ spreadingStep G 2 2 S :=
      (subset_spreadingStep G 2 2 S).ssubset_of_ne hstep_ne.symm
    obtain ⟨w, hwStep, hwS⟩ := Set.exists_of_ssubset hss
    rcases (mem_spreadingStep G 2 2 S w).mp hwStep with hwS' | ⟨h2, x, ⟨hxw, hxS⟩, hwhite⟩
    · exact hwS hwS'
    · have h2' : 2 ≤ (G.neighborSet w ∩ S).ncard := by
        rw [← (Set.toFinite (G.neighborSet w ∩ S)).cast_ncard_eq] at h2
        exact_mod_cast h2
      have hInt : G.neighborSet w ∩ S = S := Set.eq_of_subset_of_ncard_le
        Set.inter_subset_right (hScard2.symm ▸ h2') (Set.toFinite _)
      have hSsubN : S ⊆ G.neighborSet w := hInt ▸ Set.inter_subset_left
      have hwu₀ : G.Adj w u₀ := hSsubN hu₀S
      have hwu₁ : G.Adj w u₁ := hSsubN hu₁S
      have hred : (G.neighborSet x ∩ S).Nonempty := by
        by_contra hempty
        have hdisj : Disjoint (G.neighborSet x) S := Set.disjoint_iff_inter_eq_empty.mpr
          (Set.not_nonempty_iff_eq_empty.mp hempty)
        have h3 : (G.neighborSet x \ S).encard = 3 := by
          rw [hdisj.sdiff_eq_left, ← (Set.toFinite _).cast_ncard_eq, G.ncard_neighborSet x,
            hreg x]
          rfl
        rw [h3] at hwhite
        exact absurd hwhite (by decide)
      obtain ⟨y, hxy, hyS⟩ := hred
      have hadj01 : G.Adj u₀ u₁ := by
        rw [← hpair_eq] at hxS hyS
        rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
        · exact absurd rfl hxy.ne
        · exact hxy
        · exact hxy.symm
        · exact absurd rfl hxy.ne
      have hsnd : u₀.2 = u₁.2 :=
        triangleNecklace_adj_diff (fun h ↦ hu₀ne₁ (Prod.ext h (by
          exfalso; have : (0 : Fin 2) = 1 := hu₀1.symm.trans (h.trans hu₁1)
          exact absurd this (by decide)))) hadj01
      rcases (by omega : w.1.val = 0 ∨ w.1.val = 1) with hw0 | hw1
      · have hw0' : w.1 = 0 := Fin.ext hw0
        have hw_ne : w.1 ≠ u₁.1 := by rw [hw0', hu₁1]; decide
        have hw2 : w.2 = u₁.2 := triangleNecklace_adj_diff hw_ne hwu₁
        exact hwS (Prod.ext (hw0'.trans hu₀1.symm) (hw2.trans hsnd.symm) ▸ hu₀S)
      · have hw1' : w.1 = 1 := Fin.ext hw1
        have hw_ne : w.1 ≠ u₀.1 := by rw [hw1', hu₀1]; decide
        have hw2 : w.2 = u₀.2 := triangleNecklace_adj_diff hw_ne hwu₀
        exact hwS (Prod.ext (hw1'.trans hu₁1.symm) (hw2.trans hsnd) ▸ hu₁S)

/-- **Erratum (`revised.tex:1378`)**: under the vertex labeling of `F_{2k}` in `revised.tex`
lines 376–384, the literal set `{z_i | i ∈ [2k - 1]} ∪ {x_{2k}}` fails to be `(2, 2)`-spreading
for every `k ≥ 1`. -/
theorem triangleNecklace_literal_set_not_spreading_two_two {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsSpreadingSet (triangleNecklace k) 2 2
      (insert (⟨2 * k - 1, by omega⟩, (0 : Fin 3)) {u | u.2 = 2 ∧ u.1.val < 2 * k - 1}) := by
  let S : Set (Fin (2 * k) × Fin 3) :=
    insert (⟨2 * k - 1, by omega⟩, (0 : Fin 3)) {u | u.2 = 2 ∧ u.1.val < 2 * k - 1}
  intro hS
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hsub : S ⊆ {((⟨1, by omega⟩ : Fin 2), (0 : Fin 3)), ((⟨0, by omega⟩ : Fin 2), 2)} := by
      rintro ⟨i, t⟩ (heq | ⟨ht2, hi⟩)
      · rw [heq]; exact Or.inl (Prod.ext (Fin.ext rfl) rfl)
      · exact Or.inr (Prod.ext (Fin.ext (by dsimp only [Fin.val_mk] at hi ⊢; omega)) ht2)
    have hle2 : S.ncard ≤ 2 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    have hge3 : spreadingNumber (triangleNecklace 1) 2 2 ≤ S.ncard :=
      spreadingNumber_le_of_isSpreadingSet hS
    rw [triangleNecklace_one_spreadingNumber_two_two] at hge3
    omega
  · have hreg := isRegularOfDegree_triangleNecklace hk
    have hperc : IsPercolatingSet (triangleNecklace k) 2 S :=
      isPercolatingSet_of_isSpreadingSet_two hS
    let H : Set (Fin (2 * k) × Fin 3) := {u | u.1.val < 2 * k - 2 ∧ (u.2 = 0 ∨ u.2 = 1)}
    have hHne : H.Nonempty := ⟨(⟨0, by omega⟩, 0), by dsimp [H]; exact ⟨by omega, Or.inl rfl⟩⟩
    have hHdeg : ∀ u ∈ H, ((triangleNecklace k).neighborSet u \ H).encard < (2 : ℕ∞) := by
      rintro ⟨i, t⟩ ⟨hi, ht⟩
      dsimp only at hi ht
      let j : Fin (2 * k) := ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
        split_ifs <;> omega⟩
      have hj_lt : j.val < 2 * k - 2 := by dsimp only [j, Fin.val_mk]; split_ifs <;> omega
      have hji : j ≠ i := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [j, Fin.val_mk] at hv; split_ifs at hv <;> omega
      have hjdiv : i.val / 2 = j.val / 2 := by dsimp only [j, Fin.val_mk]; split_ifs <;> omega
      rcases ht with rfl | rfl
      · have h1 : (i, (1 : Fin 3)) ∈ H := ⟨hi, Or.inr rfl⟩
        have h2 : (j, (0 : Fin 3)) ∈ H := ⟨hj_lt, Or.inl rfl⟩
        have hadj1 : (triangleNecklace k).Adj (i, 0) (i, 1) :=
          triangleNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have hadj2 : (triangleNecklace k).Adj (i, 0) (j, 0) :=
          triangleNecklace_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl, hjdiv, hji.symm⟩))
        have hne12 : (i, (1 : Fin 3)) ≠ (j, (0 : Fin 3)) := by simp
        exact (encard_sdiff_le_one_of_two_adj_mem hreg hne12 h1 h2 hadj1 hadj2).trans_lt
          (by decide)
      · have h1 : (i, (0 : Fin 3)) ∈ H := ⟨hi, Or.inl rfl⟩
        have h2 : (j, (1 : Fin 3)) ∈ H := ⟨hj_lt, Or.inr rfl⟩
        have hadj1 : (triangleNecklace k).Adj (i, 1) (i, 0) :=
          triangleNecklace_adj.mpr (Or.inl ⟨rfl, by simp⟩)
        have hadj2 : (triangleNecklace k).Adj (i, 1) (j, 1) :=
          triangleNecklace_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hjdiv, hji.symm⟩)))
        have hne12 : (i, (0 : Fin 3)) ≠ (j, (1 : Fin 3)) := by simp
        exact (encard_sdiff_le_one_of_two_adj_mem hreg hne12 h1 h2 hadj1 hadj2).trans_lt
          (by decide)
    obtain ⟨u, huS, huH⟩ := lem_subgraph_condition_set (r := 2) le_rfl hHne hHdeg hperc
    rcases huS with rfl | ⟨hu2, _⟩
    · exact absurd huH.1 (by dsimp; omega)
    · rcases huH.2 with h0 | h1
      · rw [hu2] at h0; exact absurd h0 (by decide)
      · rw [hu2] at h1; exact absurd h1 (by decide)

/-- For `k ≥ 2`, the `(2, 2)`-spreading number of the triangle-necklace `F_{2k}` equals `2k`
(witnessed by the `fig:Tneck`-aligned set `{x_i | i ∈ [2k - 1]} ∪ {z_{2k}}`). -/
theorem spreadingNumber_triangleNecklace_two_two {k : ℕ} (hk : 2 ≤ k) :
    spreadingNumber (triangleNecklace k) 2 2 = 2 * k := by
  let G := triangleNecklace k
  have hk1 : 1 ≤ k := by omega
  have hconn := connected_triangleNecklace hk1
  have hcf := isClawFree_triangleNecklace hk1
  have hreg := isRegularOfDegree_triangleNecklace hk1
  refine le_antisymm ?_ ?_
  · let S : Set (Fin (2 * k) × Fin 3) :=
      insert (⟨2 * k - 1, by omega⟩, (2 : Fin 3)) {u | u.2 = 0 ∧ u.1.val < 2 * k - 1}
    let C : Set (Fin (2 * k) × Fin 3) := spreadingClosure G 2 2 S
    have hrange : {u : Fin (2 * k) × Fin 3 | u.2 = 0 ∧ u.1.val < 2 * k - 1} =
        Set.range fun i : Fin (2 * k - 1) ↦ (⟨i.val, by omega⟩, (0 : Fin 3)) := by
      ext ⟨i, t⟩
      simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.mk.injEq, Fin.ext_iff]
      exact ⟨fun ⟨ht, hi⟩ ↦ ⟨⟨i.val, hi⟩, rfl, ht.symm⟩,
        fun ⟨j, hi, ht⟩ ↦ ⟨ht.symm, hi ▸ j.isLt⟩⟩
    have hScard : S.ncard = 2 * k := by
      have hnot : (⟨2 * k - 1, by omega⟩, (2 : Fin 3)) ∉
          {u : Fin (2 * k) × Fin 3 | u.2 = 0 ∧ u.1.val < 2 * k - 1} := fun h ↦ by
        exact absurd h.1 (by simp)
      rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), hrange,
        Set.ncard_range_of_injective (fun a b h ↦ Fin.ext (by
          have := congrArg (fun p : Fin (2 * k) × Fin 3 ↦ p.1.val) h; exact this)),
        Nat.card_fin]
      omega
    have hS0 : ∀ {m : ℕ} (hm : m < 2 * k - 1), (⟨m, by omega⟩, (0 : Fin 3)) ∈ C :=
      fun {m} hm ↦ subset_spreadingClosure G 2 2 S (Or.inr ⟨rfl, hm⟩)
    have hadj_same : ∀ {i : Fin (2 * k)} {s t : Fin 3}, s ≠ t → G.Adj (i, s) (i, t) :=
      fun hst ↦ triangleNecklace_adj.mpr (Or.inl ⟨rfl, hst⟩)
    have hadj_pair : ∀ {a b : Fin (2 * k)} {t : Fin 3}, (t = 0 ∨ t = 1) →
        a.val / 2 = b.val / 2 → a ≠ b → G.Adj (a, t) (b, t) := fun ht hdiv hab ↦ by
      rcases ht with rfl | rfl
      · exact triangleNecklace_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl, hdiv, hab⟩))
      · exact triangleNecklace_adj.mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hdiv, hab⟩)))
    have hadj_z : ∀ {a b : Fin (2 * k)}, a.val % 2 = 1 → b.val = (a.val + 1) % (2 * k) →
        G.Adj (a, 2) (b, 2) := fun ha hb ↦
      triangleNecklace_adj.mpr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨ha, hb⟩⟩)))
    have h00 : (⟨0, by omega⟩, (0 : Fin 3)) ∈ C := hS0 (by omega)
    have h10 : (⟨1, by omega⟩, (0 : Fin 3)) ∈ C := hS0 (by omega)
    have hlast2 : (⟨2 * k - 1, by omega⟩, (2 : Fin 3)) ∈ C :=
      subset_spreadingClosure G 2 2 S (Or.inl rfl)
    have h02 : (⟨0, by omega⟩, (2 : Fin 3)) ∈ C :=
      mem_spreadingClosure_two_two_of_nbr_in hreg (by simp) (hadj_same (by decide))
        (hadj_z (by dsimp; omega) (by dsimp; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])).symm
        h00 hlast2 h10 (hadj_pair (Or.inl rfl) (by simp) (Fin.ne_of_val_ne (by simp)))
    have h01 : (⟨0, by omega⟩, (1 : Fin 3)) ∈ C :=
      mem_spreadingClosure_two_two_of_adj_pair hreg (hadj_same (by decide))
        (hadj_same (by decide)) (hadj_same (by decide)) h00 h02
    have h11 : (⟨1, by omega⟩, (1 : Fin 3)) ∈ C :=
      mem_spreadingClosure_two_two_of_nbr_in hreg (by simp [Fin.ext_iff])
        (hadj_pair (Or.inr rfl) (by simp) (Fin.ne_of_val_ne (by simp))).symm
        (hadj_same (by decide)) h01 h10 h00 (hadj_same (by decide))
    have h12 : (⟨1, by omega⟩, (2 : Fin 3)) ∈ C :=
      mem_spreadingClosure_two_two_of_adj_pair hreg (hadj_same (by decide))
        (hadj_same (by decide)) (hadj_same (by decide)) h10 h11
    have hind : ∀ m : ℕ, ∀ hm : 2 * m + 1 < 2 * k,
        (∀ t : Fin 3, (⟨2 * m, by omega⟩, t) ∈ C) ∧
        (∀ t : Fin 3, (⟨2 * m + 1, hm⟩, t) ∈ C) := fun m ↦ by
      induction m with
      | zero =>
        intro hm
        refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
        · fin_cases t <;> first | exact h00 | exact h01 | exact h02
        · fin_cases t <;> first | exact h10 | exact h11 | exact h12
      | succ m ih =>
        intro hm
        obtain ⟨_, ih1⟩ := ih (by omega)
        have hp0 : (⟨2 * m + 1, by omega⟩, (0 : Fin 3)) ∈ C := ih1 0
        have hp2 : (⟨2 * m + 1, by omega⟩, (2 : Fin 3)) ∈ C := ih1 2
        have hcur0 : (⟨2 * (m + 1), by omega⟩, (0 : Fin 3)) ∈ C := hS0 (by omega)
        have hcur2 : (⟨2 * (m + 1), by omega⟩, (2 : Fin 3)) ∈ C :=
          mem_spreadingClosure_two_two_of_nbr_in hreg (by simp)
            (hadj_z (by dsimp; omega)
              (by dsimp; rw [Nat.mod_eq_of_lt (by omega : 2 * m + 1 + 1 < 2 * k)]; omega)).symm
            (hadj_same (by decide)) hp2 hcur0 hp0 (hadj_same (by decide))
        have hcur1 : (⟨2 * (m + 1), by omega⟩, (1 : Fin 3)) ∈ C :=
          mem_spreadingClosure_two_two_of_adj_pair hreg (hadj_same (by decide))
            (hadj_same (by decide)) (hadj_same (by decide)) hcur0 hcur2
        have hodd_all : ∀ t : Fin 3, (⟨2 * (m + 1) + 1, hm⟩, t) ∈ C := by
          by_cases hlast : 2 * (m + 1) + 1 < 2 * k - 1
          · have ho0 : (⟨2 * (m + 1) + 1, hm⟩, (0 : Fin 3)) ∈ C := hS0 hlast
            have ho1 : (⟨2 * (m + 1) + 1, hm⟩, (1 : Fin 3)) ∈ C :=
              mem_spreadingClosure_two_two_of_nbr_in hreg (by simp [Fin.ext_iff])
                (hadj_pair (Or.inr rfl) (by dsimp only [Fin.val_mk]; omega)
                  (Fin.ne_of_val_ne (by dsimp only [Fin.val_mk]; omega))).symm
                (hadj_same (by decide)) hcur1 ho0 hcur0 (hadj_same (by decide))
            have ho2 : (⟨2 * (m + 1) + 1, hm⟩, (2 : Fin 3)) ∈ C :=
              mem_spreadingClosure_two_two_of_adj_pair hreg (hadj_same (by decide))
                (hadj_same (by decide)) (hadj_same (by decide)) ho0 ho1
            intro t; fin_cases t <;> assumption
          · have ho2 : (⟨2 * (m + 1) + 1, hm⟩, (2 : Fin 3)) ∈ C := by
              simpa [show 2 * (m + 1) + 1 = 2 * k - 1 by omega] using hlast2
            have ho0 : (⟨2 * (m + 1) + 1, hm⟩, (0 : Fin 3)) ∈ C :=
              mem_spreadingClosure_two_two_of_nbr_in hreg (by simp [Fin.ext_iff])
                (hadj_pair (Or.inl rfl) (by dsimp only [Fin.val_mk]; omega)
                  (Fin.ne_of_val_ne (by dsimp only [Fin.val_mk]; omega))).symm
                (hadj_same (by decide)) hcur0 ho2 hcur1 (hadj_same (by decide))
            have ho1 : (⟨2 * (m + 1) + 1, hm⟩, (1 : Fin 3)) ∈ C :=
              mem_spreadingClosure_two_two_of_adj_pair hreg (hadj_same (by decide))
                (hadj_same (by decide)) (hadj_same (by decide)) ho0 ho2
            intro t; fin_cases t <;> assumption
        refine ⟨fun t ↦ ?_, hodd_all⟩
        fin_cases t <;> assumption
    have hspread : IsSpreadingSet G 2 2 S := by
      refine (isSpreadingSet_iff G 2 2 S).mpr (Set.eq_univ_iff_forall.mpr fun ⟨i, t⟩ ↦ ?_)
      obtain ⟨h0, h1⟩ := hind (i.val / 2) (by omega)
      rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · exact (Prod.ext (Fin.ext (by dsimp; omega)) rfl :
          (⟨2 * (i.val / 2), by omega⟩, t) = (i, t)) ▸ h0 t
      · exact (Prod.ext (Fin.ext (by dsimp; omega)) rfl :
          (⟨2 * (i.val / 2) + 1, by omega⟩, t) = (i, t)) ▸ h1 t
    exact (spreadingNumber_le_of_isSpreadingSet hspread).trans_eq hScard
  · have hge := (cor_sigma22_23 hconn hcf hreg).2.2.1
    rwa [unitCount_triangleNecklace hk1] at hge

end TriangleNecklaces

/-! ### 4. Separating Example for `σ_{(2, 3)}` vs. `σ_{(2, 2)}` (`fig:s22s23`) -/

section FigS22S23

/-- Edge list of the `18`-vertex separating graph `figS22S23Graph` (`fig:s22s23`). -/
def figS22S23Edges : List (Fin 18 × Fin 18) :=
  [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
   (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (12, 13), (12, 14), (13, 14),
   (15, 16), (15, 17), (16, 17), (15, 0), (16, 4), (17, 8), (12, 1), (13, 5), (14, 9)]

theorem figS22S23Edges_def :
    figS22S23Edges =
      [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7),
       (8, 10), (8, 11), (9, 10), (9, 11), (10, 11), (12, 13), (12, 14), (13, 14),
       (15, 16), (15, 17), (16, 17), (15, 0), (16, 4), (17, 8), (12, 1), (13, 5), (14, 9)] := by
  rfl

/-- The `18`-vertex connected claw-free cubic graph from `fig:s22s23`, consisting of three
diamond-units `{0..3}`, `{4..7}`, `{8..11}` and two triangle-units `{12,13,14}`, `{15,16,17}`,
satisfying `σ_{(2, 3)} = u = 5` and `σ_{(2, 2)} = u + 1 = 6`. -/
def figS22S23Graph : SimpleGraph (Fin 18) where
  Adj u v := (u, v) ∈ figS22S23Edges ∨ (v, u) ∈ figS22S23Edges
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | h <;> rw [figS22S23Edges_def] at h <;> fin_cases u <;> simp at h⟩

theorem figS22S23Graph_def :
    figS22S23Graph.Adj = fun u v ↦
      (u, v) ∈ figS22S23Edges ∨ (v, u) ∈ figS22S23Edges := by rfl

@[simp, grind =]
theorem figS22S23Graph_adj (u v : Fin 18) :
    figS22S23Graph.Adj u v ↔
      (u, v) ∈ figS22S23Edges ∨ (v, u) ∈ figS22S23Edges := by rfl

/-- Decidable adjacency relation for `figS22S23Graph`. -/
instance instDecidableRelFigS22S23GraphAdj : DecidableRel figS22S23Graph.Adj := fun u v ↦
  decidable_of_iff' _ (figS22S23Graph_adj u v)

/-- `figS22S23Graph` is connected. -/
theorem connected_figS22S23Graph : figS22S23Graph.Connected := by
  let G := figS22S23Graph
  have hs (u v : Fin 18) (hu : G.Reachable 0 u) (h : G.Adj u v := by decide) :
      G.Reachable 0 v := hu.trans h.reachable
  have r0 : G.Reachable 0 0 := Reachable.rfl
  have r2 := hs 0 2 r0; have r3 := hs 0 3 r0; have r1 := hs 2 1 r2; have r15 := hs 0 15 r0
  have r16 := hs 15 16 r15; have r17 := hs 15 17 r15; have r4 := hs 16 4 r16
  have r6 := hs 4 6 r4; have r7 := hs 4 7 r4; have r5 := hs 6 5 r6; have r8 := hs 17 8 r17
  have r10 := hs 8 10 r8; have r11 := hs 8 11 r8; have r9 := hs 10 9 r10
  have r12 := hs 1 12 r1; have r13 := hs 12 13 r12; have r14 := hs 12 14 r12
  have hreach0 : ∀ v : Fin 18, G.Reachable 0 v := fun v ↦ by
    fin_cases v; exacts [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
      r16, r17]
  exact { preconnected := fun u v ↦ (hreach0 u).symm.trans (hreach0 v), nonempty := ⟨0⟩ }

/-- `figS22S23Graph` is `3`-regular. -/
theorem isRegularOfDegree_figS22S23Graph : figS22S23Graph.IsRegularOfDegree 3 := fun v ↦ by
  rw [← figS22S23Graph.card_neighborFinset_eq_degree]
  have hfilt : figS22S23Graph.neighborFinset v = Finset.univ.filter fun w ↦
      (v, w) ∈ figS22S23Edges ∨ (w, v) ∈ figS22S23Edges := by
    ext w
    simp only [figS22S23Graph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hfilt]
  fin_cases v <;> decide

/-- `figS22S23Graph` is claw-free. -/
theorem isClawFree_figS22S23Graph : figS22S23Graph.IsClawFree := by
  let p : Fin 18 → Fin 18 × Fin 18 := fun v ↦ match v.val with
    | 0 => (2, 3) | 1 => (2, 3) | 2 => (0, 3) | 3 => (0, 2)
    | 4 => (6, 7) | 5 => (6, 7) | 6 => (4, 7) | 7 => (4, 6)
    | 8 => (10, 11) | 9 => (10, 11) | 10 => (8, 11) | 11 => (8, 10)
    | 12 => (13, 14) | 13 => (12, 14) | 14 => (12, 13)
    | 15 => (16, 17) | 16 => (15, 17) | _ => (15, 16)
  have htri : ∀ v : Fin 18, figS22S23Graph.Adj v (p v).1 ∧
      figS22S23Graph.Adj v (p v).2 ∧ figS22S23Graph.Adj (p v).1 (p v).2 := by decide
  exact isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
    (fun v ↦ by rw [figS22S23Graph.ncard_neighborSet v, isRegularOfDegree_figS22S23Graph v])
    fun v ↦ ⟨(p v).1, (p v).2, htri v⟩

/-- `figS22S23Graph` is not isomorphic to `K₄`. -/
theorem isEmpty_iso_completeGraph_fin_four_figS22S23Graph :
    IsEmpty (figS22S23Graph ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
  have h := Fintype.card_congr e.toEquiv
  simp at h⟩

private lemma units_figS22S23Graph :
    units figS22S23Graph =
      {({0, 1, 2, 3} : Set (Fin 18)), {4, 5, 6, 7}, {8, 9, 10, 11}, {12, 13, 14}, {15, 16, 17}} ∧
      ¬ InNCubic figS22S23Graph := by
  let G := figS22S23Graph
  let D₀ : Set (Fin 18) := {0, 1, 2, 3}
  let D₁ : Set (Fin 18) := {4, 5, 6, 7}
  let D₂ : Set (Fin 18) := {8, 9, 10, 11}
  let Ttop : Set (Fin 18) := {12, 13, 14}
  let Tbot : Set (Fin 18) := {15, 16, 17}
  let P5 : Set (Set (Fin 18)) := {D₀, D₁, D₂, Ttop, Tbot}
  have hP5 : IsDeltaDPartition G P5 := by
    rw [isDeltaDPartition_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro (h | h | h | h | h)
      · exact Set.Nonempty.ne_empty ⟨0, by simp [D₀]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨4, by simp [D₁]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨8, by simp [D₂]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨12, by simp [Ttop]⟩ h.symm
      · exact Set.Nonempty.ne_empty ⟨15, by simp [Tbot]⟩ h.symm
    · intro x
      let f : Fin 18 → Set (Fin 18) := fun y ↦
        if y.val < 4 then D₀ else if y.val < 8 then D₁ else if y.val < 12 then D₂
        else if y.val < 15 then Ttop else Tbot
      refine ⟨f x, ⟨?_, ?_⟩, ?_⟩
      · fin_cases x <;> simp [f, P5]
      · fin_cases x <;> simp [f, D₀, D₁, D₂, Ttop, Tbot]
      · rintro U ⟨rfl | rfl | rfl | rfl | rfl, hx⟩ <;> fin_cases x <;>
          simp [f, D₀, D₁, D₂, Ttop, Tbot] at hx ⊢
    · rintro U (rfl | rfl | rfl | rfl | rfl)
      · exact Or.inr (isDiamondUnit_iff_exists.mpr
          ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
            by decide, by decide, by decide, by decide, by decide, by decide⟩)
      · exact Or.inr (isDiamondUnit_iff_exists.mpr
          ⟨4, 5, 6, 7, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
            by decide, by decide, by decide, by decide, by decide, by decide⟩)
      · exact Or.inr (isDiamondUnit_iff_exists.mpr
          ⟨8, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, rfl,
            by decide, by decide, by decide, by decide, by decide, by decide⟩)
      · exact Or.inl (isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
          ⟨12, 13, 14, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩))
      · exact Or.inl (isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
          ⟨15, 16, 17, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩))
  have hP5_eq : P5 = units G := eq_units_of_isDeltaDPartition isRegularOfDegree_figS22S23Graph hP5
  refine ⟨hP5_eq.symm, ?_⟩
  rw [not_inNCubic_iff_triangleUnits_nonempty connected_figS22S23Graph isClawFree_figS22S23Graph
    isRegularOfDegree_figS22S23Graph isEmpty_iso_completeGraph_fin_four_figS22S23Graph]
  exact ⟨Ttop, mem_triangleUnits_iff.mpr ⟨hP5_eq ▸ by simp [P5],
    isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
      ⟨12, 13, 14, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩)⟩⟩

/-- `figS22S23Graph` has `5` units (`3` diamond-units and `2` triangle-units). -/
theorem unitCount_figS22S23Graph : unitCount figS22S23Graph = 5 := by
  rw [unitCount_def, units_figS22S23Graph.1]
  have hn (a : Fin 18) {A B : Set (Fin 18)} (hA : a ∈ A) (hB : a ∉ B) (h : A = B) : False :=
    hB (h ▸ hA)
  rw [Set.ncard_insert_of_notMem (by rintro (h | h | h | h) <;> exact hn 0 (by simp) (by decide) h),
    Set.ncard_insert_of_notMem (by rintro (h | h | h) <;> exact hn 4 (by simp) (by decide) h),
    Set.ncard_insert_of_notMem (by rintro (h | h) <;> exact hn 8 (by simp) (by decide) h),
    Set.ncard_pair (hn 12 (by simp) (by decide))]

/-- For `figS22S23Graph` (`fig:s22s23`), `σ_{(2, 3)} = u = 5`. -/
theorem spreadingNumber_figS22S23Graph_two_three :
    spreadingNumber figS22S23Graph 2 3 = 5 := by
  have h23 := cor_2percolation_three connected_figS22S23Graph isClawFree_figS22S23Graph
    isRegularOfDegree_figS22S23Graph isEmpty_iso_completeGraph_fin_four_figS22S23Graph
  simp only [units_figS22S23Graph.2, ↓reduceIte, unitCount_figS22S23Graph] at h23
  exact h23

private lemma figS22S23_adj_nonDom_or_same {u v : Fin 18} (h : figS22S23Graph.Adj u v)
    (hu : u ∉ ({0, 1, 4, 5, 8, 9} : Finset (Fin 18)))
    (hv : v ∉ ({0, 1, 4, 5, 8, 9} : Finset (Fin 18))) :
    ∃ B ∈ ([{0, 1, 2, 3}, {4, 5, 6, 7}, {8, 9, 10, 11}, {12, 13, 14},
        {15, 16, 17}] : List (Finset (Fin 18))), u ∈ B ∧ v ∈ B := by
  revert u v h hu hv
  decide

/-- For `figS22S23Graph` (`fig:s22s23`), `σ_{(2, 2)} = u + 1 = 6`. -/
theorem spreadingNumber_figS22S23Graph_two_two :
    spreadingNumber figS22S23Graph 2 2 = 6 := by
  let G := figS22S23Graph
  have hconn := connected_figS22S23Graph
  have hcf := isClawFree_figS22S23Graph
  have hreg := isRegularOfDegree_figS22S23Graph
  have hneK4 := isEmpty_iso_completeGraph_fin_four_figS22S23Graph
  refine le_antisymm ?_ ?_
  · have hle := (cor_sigma22_23 hconn hcf hreg).2.2.2
    rwa [unitCount_figS22S23Graph] at hle
  · refine le_spreadingNumber_iff.mpr fun S hS ↦ ?_
    by_contra! hlt
    have hSle : S.ncard ≤ unitCount G := by rw [unitCount_figS22S23Graph]; omega
    have hperc : IsPercolatingSet G 2 S := isPercolatingSet_of_isSpreadingSet_two hS
    have h1_u : ∀ U ∈ units G, (S ∩ U).ncard = 1 :=
      ncard_inter_eq_one_of_forall_inter_nonempty
        (fun U hU ↦ isPercolatingSet_inter_unit_nonempty hconn hcf hreg hneK4 hU hperc) hSle
    have hnd_of : ∀ {x y : Fin 18} {U : Set (Fin 18)}, U ∈ units G → x ∈ U → y ∈ U →
        x ≠ y → ¬ G.Adj x y → x ∉ S := by
      intro x y U hU hxU hyU hxy hnotadj hxS
      rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hneK4).mp hU with
        hT | hD
      · exact hnotadj ((isTriangleIn_iff.mp (isTriangleUnit_iff_isTriangleIn.mp
          (mem_triangleUnits_iff.mp hT).2)).2 hxU hyU hxy)
      · exact hnotadj ((isDominatingInUnit_iff.mp (isDominatingInUnit_of_ncard_inter_le_one
          hcf hreg hD hperc (h1_u U hU).le hxS hxU)).2 y hyU hxy.symm)
    have hnd : ∀ x ∈ S, x ∉ ({0, 1, 4, 5, 8, 9} : Finset (Fin 18)) := by
      have hd (x y : Fin 18) (U : Set (Fin 18)) (hxS : x ∈ S)
          (hU : U ∈ units G := by rw [units_figS22S23Graph.1]; simp)
          (hx : x ∈ U := by simp) (hy : y ∈ U := by simp)
          (hne : x ≠ y := by decide) (hn : ¬ G.Adj x y := by decide) : False :=
        hnd_of hU hx hy hne hn hxS
      intro x hxS hxnd
      rcases (by simpa using hxnd) with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hd 0 1 {0, 1, 2, 3} hxS, hd 1 0 {0, 1, 2, 3} hxS, hd 4 5 {4, 5, 6, 7} hxS,
        hd 5 4 {4, 5, 6, 7} hxS, hd 8 9 {8, 9, 10, 11} hxS, hd 9 8 {8, 9, 10, 11} hxS]
    have hsame_u : ∀ u v : Fin 18, u ∈ S → v ∈ S → G.Adj u v → v ∈ unitOf G u := by
      intro u v huS hvS huv
      obtain ⟨B, hB, huB, hvB⟩ := figS22S23_adj_nonDom_or_same huv (hnd u huS) (hnd v hvS)
      have hBU : (B : Set (Fin 18)) ∈ units G := by
        rw [units_figS22S23Graph.1]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
        rcases hB with rfl | rfl | rfl | rfl | rfl <;> simp
      exact unitOf_eq_of_mem hBU huB ▸ hvB
    have hnot_adj : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := fun u huS v hvS huv ↦ by
      have hvU := hsame_u u v huS hvS huv
      have hcard1 := h1_u (unitOf G u) (unitOf_mem_units G u)
      have hpair : ({u, v} : Set (Fin 18)) ⊆ S ∩ unitOf G u := by
        rintro z (rfl | rfl); exacts [⟨huS, mem_unitOf_self G z⟩, ⟨hvS, hvU⟩]
      have h2 := (Set.ncard_pair huv.ne).symm.trans_le (Set.ncard_le_ncard hpair (Set.toFinite _))
      omega
    have hstep : spreadingStep G 2 2 S = S := by
      refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_spreadingStep G 2 2 S)
      rcases (mem_spreadingStep G 2 2 S w).mp hw with hwS | ⟨_, x, ⟨_, hxS⟩, hwhite⟩
      · exact hwS
      · exfalso
        have hdisj : Disjoint (G.neighborSet x) S :=
          Set.disjoint_left.mpr fun y hxy hyS ↦ hnot_adj x hxS y hyS hxy
        have h3 : (G.neighborSet x \ S).encard = 3 := by
          rw [hdisj.sdiff_eq_left, ← (Set.toFinite _).cast_ncard_eq, G.ncard_neighborSet x,
            hreg x]; rfl
        rw [h3] at hwhite; exact absurd hwhite (by decide)
    have h18 : S.ncard = 18 := by
      rw [eq_univ_of_spreadingStep_eq hS hstep, Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin]
    omega

end FigS22S23

/-! ### 5. `(2, 1)`-Spreading Bounds (`thm:s21`) -/

section ThmS21

private lemma mem_spreadingClosure_two_one_of_nbr_in {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} {w y z : V} (hyz : y ≠ z) (hwy : G.Adj w y) (hwz : G.Adj w z)
    (hyC : y ∈ spreadingClosure G 2 1 S) (hzC : z ∈ spreadingClosure G 2 1 S)
    (hy1 : (G.neighborSet y \ spreadingClosure G 2 1 S).encard ≤ 1) :
    w ∈ spreadingClosure G 2 1 S := by
  refine mem_spreadingClosure_of_step ?_ ⟨y, ⟨hwy, hyC⟩, hy1⟩
  calc (2 : ℕ∞) = ({y, z} : Set V).encard := (Set.encard_pair hyz).symm
    _ ≤ (G.neighborSet w ∩ spreadingClosure G 2 1 S).encard :=
      Set.encard_le_encard (Set.pair_subset ⟨hwy, hyC⟩ ⟨hwz, hzC⟩)

private lemma obs_adjacent_units_two_one {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {A B : Set V} (hA : A ∈ units G) (hB : B ∈ units G)
    (hAB : A ≠ B) {S : Set V} {a b s : V} (ha : a ∈ A) (hb : b ∈ B) (hs : s ∈ B)
    (hab : G.Adj a b) (hbs : G.Adj b s) (hAC : A ⊆ spreadingClosure G 2 1 S)
    (hsC : s ∈ spreadingClosure G 2 1 S) (hdom : B ∈ diamondUnits G → IsDominatingInUnit G B s) :
    B ⊆ spreadingClosure G 2 1 S := by
  let C := spreadingClosure G 2 1 S
  have hdisj : Disjoint A B := (eq_or_disjoint_of_mem_units hA hB).resolve_left hAB
  have ha_one : (G.neighborSet a \ C).encard ≤ 1 := by
    rw [← (Set.toFinite _).cast_ncard_eq]
    exact_mod_cast (Set.ncard_le_ncard (Set.sdiff_subset_sdiff le_rfl hAC)
      (Set.toFinite _)).trans (ncard_neighborSet_sdiff_unit_le_one hconn hcf hreg hne hA ha)
  have has : a ≠ s := fun h ↦ Set.disjoint_left.mp hdisj ha (h ▸ hs)
  have hbC : b ∈ C := mem_spreadingClosure_two_one_of_nbr_in has hab.symm hbs (hAC ha) hsC ha_one
  have hb_one : (G.neighborSet b \ C).encard ≤ 1 :=
    encard_sdiff_le_one_of_two_adj_mem hreg has (hAC ha) hsC hab.symm hbs
  rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hB with hT | hD
  · have htri := isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT).2
    have hclq := (isTriangleIn_iff.mp htri).2
    intro x hx
    by_cases hxb : x = b
    · exact hxb ▸ hbC
    · by_cases hxs : x = s
      · exact hxs ▸ hsC
      · exact mem_spreadingClosure_two_one_of_nbr_in hbs.ne (hclq hx hb hxb) (hclq hx hs hxs)
          hbC hsC hb_one
  · obtain ⟨a', b', c, d, hab', _, _, _, _, hcd, hBeq, nab, gac, _, gbc, _, gcd,
      hdomc, hdomd, hNc, hNd, _⟩ := diamondUnit_structure hcf hreg hD
    have hdom_s := hdom hD
    have hcd_s : s = c ∨ s = d := by
      rcases (hBeq ▸ hs : s ∈ ({a', b', c, d} : Set V)) with rfl | rfl | rfl | rfl
      · exact absurd ((isDominatingInUnit_iff.mp hdom_s).2 b' (hBeq ▸ by simp) hab'.symm) nab
      · exact absurd ((isDominatingInUnit_iff.mp hdom_s).2 a' (hBeq ▸ by simp) hab')
          (fun h ↦ nab h.symm)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hb_ab : b = a' ∨ b = b' := by
      rcases (hBeq ▸ hb : b ∈ ({a', b', c, d} : Set V)) with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd (hNc hab.symm) (Set.disjoint_left.mp hdisj ha)
      · exact absurd (hNd hab.symm) (Set.disjoint_left.mp hdisj ha)
    have hs'_ex : ∃ s' : V, s ≠ s' ∧ G.Adj b s' ∧ G.Adj s s' ∧ IsDominatingInUnit G B s' := by
      rcases hcd_s with rfl | rfl
      · exact ⟨d, hcd, by rcases hb_ab with rfl | rfl <;> assumption, gcd, hdomd⟩
      · exact ⟨c, hcd.symm, by rcases hb_ab with rfl | rfl <;> assumption, gcd.symm, hdomc⟩
    obtain ⟨s', hss', hbs', hss'_adj, hdom_s'⟩ := hs'_ex
    have hs'C : s' ∈ C :=
      mem_spreadingClosure_two_one_of_nbr_in hbs.ne hbs'.symm hss'_adj.symm hbC hsC hb_one
    have hss'_one : (G.neighborSet s \ C).encard ≤ 1 :=
      encard_sdiff_le_one_of_two_adj_mem hreg hbs'.ne hbC hs'C hbs.symm hss'_adj
    intro x hx
    by_cases hxs : x = s
    · exact hxs ▸ hsC
    · by_cases hxs' : x = s'
      · exact hxs' ▸ hs'C
      · exact mem_spreadingClosure_two_one_of_nbr_in hss'
          ((isDominatingInUnit_iff.mp hdom_s).2 x hx hxs).symm
          ((isDominatingInUnit_iff.mp hdom_s').2 x hx hxs').symm hsC hs'C hss'_one

/-- **`thm:s21`**: for every finite connected claw-free cubic graph `G ≇ K₄`,
`u(G) + 1 ≤ σ_{(2, 1)}(G) ≤ u(G) + 2`. -/
theorem thm_s21 {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    unitCount G + 1 ≤ spreadingNumber G 2 1 ∧ spreadingNumber G 2 1 ≤ unitCount G + 2 := by
  cases nonempty_fintype V
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let U₀ := unitOf G v₀
  have hU₀ : U₀ ∈ units G := unitOf_mem_units G v₀
  have h1 : 1 ≤ unitCount G := by
    rw [unitCount_def]; exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨U₀, hU₀⟩
  refine ⟨?_, ?_⟩
  · refine le_spreadingNumber_iff.mpr fun S hS ↦ ?_
    by_contra! hlt
    have hSle : S.ncard ≤ unitCount G := by omega
    have hperc : IsPercolatingSet G 2 S := isPercolatingSet_of_isSpreadingSet_two hS
    have h1_u : ∀ U ∈ units G, (S ∩ U).ncard = 1 :=
      ncard_inter_eq_one_of_forall_inter_nonempty
        (fun U hU ↦ isPercolatingSet_inter_unit_nonempty hconn hcf hreg hne hU hperc) hSle
    have hstep : spreadingStep G 2 1 S = S := by
      refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_spreadingStep G 2 1 S)
      rcases (mem_spreadingStep G 2 1 S w).mp hw with hwS | ⟨_, x, ⟨_, hxS⟩, hwhite⟩
      · exact hwS
      · exfalso
        let U := unitOf G x
        have hU : U ∈ units G := unitOf_mem_units G x
        have hxU : x ∈ U := mem_unitOf_self G x
        have hSU : S ∩ U = {x} := (Set.eq_of_subset_of_ncard_le
          (by rintro y rfl; exact ⟨hxS, hxU⟩)
          (by rw [Set.ncard_singleton, h1_u U hU]) (Set.toFinite _)).symm
        have hsub : G.neighborSet x ∩ U ⊆ G.neighborSet x \ S := fun y ⟨hxy, hyU⟩ ↦
          ⟨hxy, fun hyS ↦ hxy.ne ((Set.mem_singleton_iff.mp (hSU ▸ ⟨hyS, hyU⟩)).symm)⟩
        have h2 : 2 ≤ (G.neighborSet x \ S).ncard :=
          (two_le_ncard_neighborSet_inter_unit hconn hcf hreg hne hU hxU).trans
            (Set.ncard_le_ncard hsub (Set.toFinite _))
        rw [← (Set.toFinite _).cast_ncard_eq] at hwhite
        have : (G.neighborSet x \ S).ncard ≤ 1 := by exact_mod_cast hwhite
        omega
    have hcard : Fintype.card V ≤ unitCount G := by
      simpa [eq_univ_of_spreadingStep_eq hS hstep, Set.ncard_univ, Nat.card_eq_fintype_card]
        using hSle
    have h3 : 3 * unitCount G ≤ Fintype.card V := three_mul_unitCount_le_card hconn hcf hreg hne
    omega
  · have hex_S₀ : ∃ S₀ : Set V, S₀ ⊆ U₀ ∧ S₀.ncard ≤ 3 ∧
        ∀ {S : Set V}, S₀ ⊆ S → U₀ ⊆ spreadingClosure G 2 1 S := by
      rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hU₀ with
        hT | hD
      · obtain ⟨_, _, _, _, _, hbc, hU₀eq, _⟩ :=
          isTriangleIn_iff_exists_three.mp (isTriangleUnit_iff_isTriangleIn.mp
            (mem_triangleUnits_iff.mp hT).2)
        refine ⟨U₀, le_rfl, ?_, fun hsub ↦ hsub.trans (subset_spreadingClosure G 2 1 _)⟩
        rw [hU₀eq]; exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (Set.ncard_pair hbc).le)
      · obtain ⟨a, b, c, d, _, _, had, _, _, hcd, hU₀eq, _, gac, _, gbc, gbd, gcd, _⟩ :=
          diamondUnit_structure hcf hreg hD
        refine ⟨{a, c, d}, by rw [hU₀eq]; rintro z (rfl | rfl | rfl) <;> simp,
          (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (Set.ncard_pair hcd).le),
          fun {S} hsub ↦ ?_⟩
        let C := spreadingClosure G 2 1 S
        have haC : a ∈ C := subset_spreadingClosure G 2 1 S (hsub (by simp))
        have hcC : c ∈ C := subset_spreadingClosure G 2 1 S (hsub (by simp))
        have hdC : d ∈ C := subset_spreadingClosure G 2 1 S (hsub (by simp))
        have hbC : b ∈ C := mem_spreadingClosure_two_one_of_nbr_in hcd gbc gbd hcC hdC
          (encard_sdiff_le_one_of_two_adj_mem hreg had haC hdC gac.symm gcd)
        rw [hU₀eq]; rintro z (rfl | rfl | rfl | rfl) <;> assumption
    obtain ⟨S₀, _, hS₀card, hU₀C⟩ := hex_S₀
    have hnbr_pick : ∀ {U : Set V}, U ∈ units G → ∀ {v y : V}, v ∈ U → y ∉ U → G.Adj y v →
        ∃ s ∈ U, G.Adj v s ∧ (U ∈ diamondUnits G → IsDominatingInUnit G U s) := by
      intro U hU v y hv hyU hyv
      rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hU with
        hT | hD
      · have h2 := two_le_ncard_neighborSet_inter_unit hconn hcf hreg hne hU hv
        obtain ⟨s, hvs, hsU⟩ :=
          Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v ∩ U).ncard ≠ 0)
        exact ⟨s, hsU, hvs, fun hD ↦ (Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits G)
          hT hD).elim⟩
      · obtain ⟨a, b, c, d, _, _, _, _, _, _, hUeq, _, gac, _, gbc, _, _, hdomc, _, hNc, hNd, _⟩ :=
          diamondUnit_structure hcf hreg hD
        rcases (hUeq ▸ hv : v ∈ ({a, b, c, d} : Set V)) with rfl | rfl | rfl | rfl
        exacts [⟨c, hUeq ▸ by simp, gac, fun _ ↦ hdomc⟩, ⟨c, hUeq ▸ by simp, gbc, fun _ ↦ hdomc⟩,
          absurd (hNc hyv.symm) hyU, absurd (hNd hyv.symm) hyU]
    let d (U : Set V) : ℕ := sInf {n : ℕ | ∃ u ∈ U₀, ∃ v ∈ U, ∃ p : G.Walk u v, p.length = n}
    have hex : ∀ U ∈ units G, U ≠ U₀ → ∃ v ∈ U, ∃ y : V, y ∉ U ∧ G.Adj y v ∧
        (unitOf G y = U₀ ∨ d (unitOf G y) < d U) := by
      intro U hU hUU₀
      obtain ⟨u, huU₀, v, hvU, p, hplen⟩ :=
        exists_entry_in_unit_of_minWalk' hconn (unit_nonempty hU₀) (unit_nonempty hU)
      have huv : u ≠ v := fun h ↦ Set.disjoint_left.mp
        ((eq_or_disjoint_of_mem_units hU₀ hU).resolve_left hUU₀.symm) huU₀ (h ▸ hvU)
      obtain ⟨y, hvy, q, hqlen⟩ := walk_first_step' p.reverse huv.symm
      have hqrev_len : q.reverse.length + 1 = d U := by
        simpa [Walk.length_reverse, hplen] using hqlen
      have hyU : y ∉ U := fun hyU' ↦ by
        have hle : d U ≤ q.reverse.length := Nat.sInf_le ⟨u, huU₀, y, hyU', q.reverse, rfl⟩
        omega
      refine ⟨v, hvU, y, hyU, hvy.symm, ?_⟩
      by_cases hWU₀ : unitOf G y = U₀
      · exact Or.inl hWU₀
      · have hle : d (unitOf G y) ≤ q.reverse.length :=
          Nat.sInf_le ⟨u, huU₀, y, mem_unitOf_self G y, q.reverse, rfl⟩
        exact Or.inr (by omega)
    let pick (U : Set V) : V :=
      if hU : U ∈ units G then if h0 : U = U₀ then v₀ else
        let h1 := hex U hU h0
        (hnbr_pick hU h1.choose_spec.1 h1.choose_spec.2.choose_spec.1
          h1.choose_spec.2.choose_spec.2.1).choose
      else v₀
    let S : Set V := S₀ ∪ pick '' (units G \ {U₀})
    have hScard : S.ncard ≤ unitCount G + 2 := by
      have him : (pick '' (units G \ {U₀})).ncard ≤ unitCount G - 1 :=
        (Set.ncard_image_le (Set.toFinite _)).trans_eq
          (by rw [Set.ncard_sdiff_singleton_of_mem hU₀, unitCount_def])
      exact ((Set.ncard_union_le S₀ _).trans (Nat.add_le_add hS₀card him)).trans (by omega)
    let C := spreadingClosure G 2 1 S
    have hind : ∀ n : ℕ, ∀ U ∈ units G, d U = n → U ⊆ C := fun n ↦ by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro U hU hdn
        by_cases h0 : U = U₀
        · exact h0 ▸ hU₀C Set.subset_union_left
        · have h1 := hex U hU h0
          let v := h1.choose; let y := h1.choose_spec.2.choose
          have hvU : v ∈ U := h1.choose_spec.1
          have hyU : y ∉ U := h1.choose_spec.2.choose_spec.1
          have gyv : G.Adj y v := h1.choose_spec.2.choose_spec.2.1
          let sp := hnbr_pick hU hvU hyU gyv
          have hsC : sp.choose ∈ C := subset_spreadingClosure G 2 1 S
            (Or.inr ⟨U, ⟨hU, h0⟩, by dsimp only [pick]; split_ifs; rfl⟩)
          have hWyC : unitOf G y ⊆ C := h1.choose_spec.2.choose_spec.2.2.elim
            (· ▸ hU₀C Set.subset_union_left)
            (fun hlt ↦ ih (d (unitOf G y)) (hdn ▸ hlt) (unitOf G y) (unitOf_mem_units G y) rfl)
          exact obs_adjacent_units_two_one hconn hcf hreg hne (unitOf_mem_units G y) hU
            (fun h ↦ hyU (h ▸ mem_unitOf_self G y)) (mem_unitOf_self G y) hvU sp.choose_spec.1
            gyv sp.choose_spec.2.1 hWyC hsC sp.choose_spec.2.2
    have hspread : IsSpreadingSet G 2 1 S := (isSpreadingSet_iff G 2 1 S).mpr
      (Set.eq_univ_iff_forall.mpr fun x ↦
        hind (d (unitOf G x)) (unitOf G x) (unitOf_mem_units G x) rfl (mem_unitOf_self G x))
    exact (spreadingNumber_le_of_isSpreadingSet hspread).trans hScard

end ThmS21

end Papers.arxiv_2411_14889

end
