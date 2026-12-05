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
public import Papers.arxiv_2411_14889.ThreePercolation

/-!
# `(3, q)`-Spreading and Tightness of `3`-Percolation in Claw-Free Cubic Graphs

Formalization of the tightness constructions (`F_{2k}` and `H_{2k}` for `thm:bounds-alpha-cubic`)
and Section 3 of `arXiv:2411.14889` (*Spreading in claw-free cubic graphs*): `prop:sigma32`
(`σ_{(3,q)}(G) = β(G)` for `q ≥ 2`), `σ_{(3,1)}(H_{2k}) > β(H_{2k})`, `lem:independent set-1`,
`K_4` counterexamples and sharp repairs for `lem:independent set-2` and `lem:independent set`, and
`prp:s31` (`σ_{(3,1)}(G) ≤ β(G) + 1`, sharp on `H_{2k}`). Proved under standard Lean axioms.

## Main declarations

- **Tightness**: `triangleNecklaceMaxIndepSet`, `indepNum_triangleNecklace`,
  `percolationNumber_triangleNecklace_three`, `neighborPercolationNum_triangleNecklace_three`,
  `thm_bounds_alpha_cubic_tight_of_inTCubic`, `triangleDiamondNecklaceMaxIndepSet`,
  `indepNum_triangleDiamondNecklace`, `percolationNumber_triangleDiamondNecklace_three`,
  `neighborPercolationNum_triangleDiamondNecklace_three`,
  `thm_bounds_alpha_cubic_tight_of_inHCubic`.
- **`(3, q)`-spreading (`q ≥ 2`) & `H_{2k}`**: `prop_sigma32`,
  `spreadingNumber_three_ge_two_eq_percolationNumber_three`,
  `triangleDiamondNecklace_vertexCoverNum_lt_spreadingNumber_three_one`.
- **Triangle-hitting sets**: `lem_independent_set_1`, `lem_independent_set_2_counterexample_K4`,
  `lem_independent_set_counterexample_K4`, `exists_max_isIndepSet_hitting_every_triangle`,
  `lem_independent_set_2`, `exists_min_isVertexCover_meeting_every_triangle_two`,
  `lem_independent_set`.
- **`(3, 1)`-spreading bound**: `prp_s31`, `prp_s31_sharp`, `prp_s31_eq_of_inHCubic`.

## Source correspondence & errata

- `revised.tex`, lines 735–1001 (`fig:Tneck1`, `fig:TDneck1`).
- Minor, repairable discrepancies in `\label{lem:independent set-2}` and
  `\label{lem:independent set}` (`revised.tex:970-984`): both omit `G ≇ K_4`; disproved on
  `K_4` (`*_counterexample_K4`) and repaired for `G ≇ K_4` (strengthened to maximum independent
  sets / minimum vertex covers).
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 0. Elementary Graph, Unit, and Diamond Helpers -/

section Helpers

variable {V : Type*}

private lemma encard_neighborSet_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (u : V) :
    (G.neighborSet u).encard = (d : ℕ∞) := by
  rw [← G.coe_neighborFinset u, Set.encard_coe_eq_coe_finsetCard,
    G.card_neighborFinset_eq_degree, hreg u]

private lemma finite_of_isTriangleIn {G : SimpleGraph V} {T : Set V} (hT : IsTriangleIn G T) :
    T.Finite := Set.finite_of_ncard_ne_zero (by rw [(isTriangleIn_iff.mp hT).1]; omega)

private lemma ncard_inter_le_one_of_isIndepSet_isTriangleIn {G : SimpleGraph V} {I T : Set V}
    (hI : G.IsIndepSet I) (hT : IsTriangleIn G T) : (I ∩ T).ncard ≤ 1 :=
  (Set.ncard_le_one ((finite_of_isTriangleIn hT).subset Set.inter_subset_right)).mpr
    fun _ hx _ hy ↦ by_contra fun hxy ↦
      hI hx.1 hy.1 hxy ((isTriangleIn_iff.mp hT).2 hx.2 hy.2 hxy)

private lemma ncard_inter_eq_one_of_isIndepSet_isTriangleIn {G : SimpleGraph V} {I T : Set V}
    (hI : G.IsIndepSet I) (hT : IsTriangleIn G T) (hne : (I ∩ T).Nonempty) :
    (I ∩ T).ncard = 1 :=
  le_antisymm (ncard_inter_le_one_of_isIndepSet_isTriangleIn hI hT)
    (Set.Nonempty.ncard_pos ((finite_of_isTriangleIn hT).subset Set.inter_subset_right) hne)

private lemma exists_other_two_in_triangle {G : SimpleGraph V} {T : Set V} (hT : IsTriangleIn G T)
    {u : V} (hu : u ∈ T) :
    ∃ y z : V, y ≠ z ∧ u ≠ y ∧ u ≠ z ∧ T = {u, y, z} ∧ G.Adj u y ∧ G.Adj u z ∧ G.Adj y z := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl, gab, gac, gbc⟩ := isTriangleIn_iff_exists_three.mp hT
  rcases hu with rfl | rfl | rfl
  exacts [⟨b, c, hbc, hab, hac, rfl, gab, gac, gbc⟩,
    ⟨a, c, hac, hab.symm, hbc, by ext; simp; tauto, gab.symm, gbc, gac⟩,
    ⟨a, b, hab, hac.symm, hbc.symm, by ext; simp; tauto, gac.symm, gbc.symm, gab⟩]

private lemma tri_u {G : SimpleGraph V} {T : Set V} (hT : T ∈ triangleUnits G) : T ∈ units G :=
  (mem_triangleUnits_iff.mp hT).1

private lemma dia_u {G : SimpleGraph V} {D : Set V} (hD : D ∈ diamondUnits G) : D ∈ units G :=
  (mem_diamondUnits_iff.mp hD).1

private lemma tri_isTri {G : SimpleGraph V} {T : Set V} (hT : T ∈ triangleUnits G) :
    IsTriangleIn G T := isTriangleUnit_iff_isTriangleIn.mp (mem_triangleUnits_iff.mp hT).2

private lemma unit_disjoint_of_ne {G : SimpleGraph V} {U W : Set V} (hU : U ∈ units G)
    (hW : W ∈ units G) (hne : U ≠ W) : Disjoint U W :=
  (eq_or_disjoint_of_mem_units hU hW).resolve_left hne

private lemma eq_unit_of_mem_both {G : SimpleGraph V} {U W : Set V} (hU : U ∈ units G)
    (hW : W ∈ units G) {x : V} (hxU : x ∈ U) (hxW : x ∈ W) : U = W :=
  (eq_or_disjoint_of_mem_units hU hW).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxU hxW

private lemma disjoint_tri_dia {G : SimpleGraph V} {T D : Set V} (hT : T ∈ triangleUnits G)
    (hD : D ∈ diamondUnits G) : Disjoint T D := unit_disjoint_of_ne (tri_u hT) (dia_u hD)
  fun h ↦ Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits G) (h ▸ hT) hD

private lemma ncard_inter_diamond_le_one_of_dom {G : SimpleGraph V} {I D : Set V}
    (hI : G.IsIndepSet I) (hDfin : D.Finite) {u : V} (huI : u ∈ I)
    (hdom : IsDominatingInUnit G D u) : (I ∩ D).ncard ≤ 1 :=
  have eq_u {x} (hx : x ∈ I ∩ D) : x = u :=
    by_contra fun h ↦ hI hx.1 huI h ((isDominatingInUnit_iff.mp hdom).2 _ hx.2 h).symm
  (Set.ncard_le_one (hDfin.subset Set.inter_subset_right)).mpr fun _ hx _ hy ↦
    (eq_u hx).trans (eq_u hy).symm

private lemma ncard_inter_diamond_le_two {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) {I D : Set V} (hI : G.IsIndepSet I)
    (hD : D ∈ diamondUnits G) : (I ∩ D).ncard ≤ 2 := by
  obtain ⟨a, b, c, d, _, _, _, _, _, _, hDeq, _, gac, gad, _, _, gcd, _, _, _, _, _, _, _⟩ :=
    diamondUnit_structure hcf hreg hD
  have hCfin : ({a, c, d} : Set V).Finite := (Set.finite_singleton d).insert c |>.insert a
  have h1 : (I ∩ {a, c, d}).ncard ≤ 1 := (Set.ncard_le_one (hCfin.subset
      Set.inter_subset_right)).mpr fun _ hx _ hy ↦ by_contra fun h ↦ hI hx.1 hy.1 h (by
    rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl <;>
      first | exact (h rfl).elim | exact gac | exact gac.symm | exact gad | exact gad.symm |
        exact gcd | exact gcd.symm)
  have hle := (Set.ncard_le_ncard (s := I ∩ D) (t := (I ∩ {a, c, d}) ∪ {b}) (fun u ⟨huI, huD⟩ ↦
    by rw [hDeq] at huD; rcases huD with rfl | rfl | rfl | rfl <;> simp [huI])
    ((hCfin.subset Set.inter_subset_right).union (Set.finite_singleton b))).trans
    (Set.ncard_union_le _ {b})
  rw [Set.ncard_singleton] at hle; omega

private lemma neighborSet_eq_triple [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) {w x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : G.Adj w x) (hy : G.Adj w y) (hz : G.Adj w z) : G.neighborSet w = {x, y, z} :=
  (Set.eq_of_subset_of_ncard_le (by rintro v (rfl | rfl | rfl) <;> assumption) (by
    rw [G.ncard_neighborSet w, hreg w, Set.ncard_insert_of_notMem (by simp [hxy, hxz]),
      Set.ncard_pair hyz]) (Set.toFinite _)).symm

private lemma sum_ncard_inter_eq_of_partition [Finite V] {S : Set V} {PU : Finset (Set V)}
    (hpwd : (PU : Set (Set V)).PairwiseDisjoint id) (hcover : ∀ x ∈ S, ∃ U ∈ PU, x ∈ U) :
    S.ncard = ∑ U ∈ PU, (S ∩ U).ncard := by
  classical
  let fS := (Set.toFinite S).toFinset
  have hbi : PU.biUnion (fun U ↦ fS.filter (· ∈ U)) = fS := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, fS, Set.Finite.mem_toFinset]
    exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦ let ⟨U, hU, hvU⟩ := hcover v hv; ⟨U, hU, hv, hvU⟩⟩
  have hpw : (PU : Set (Set V)).PairwiseDisjoint (fun U ↦ fS.filter (· ∈ U)) :=
    fun _ hU _ hW h ↦ Finset.disjoint_left.mpr fun _ hu hw ↦ Set.disjoint_left.mp (hpwd hU hW h)
      (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  rw [show S.ncard = (PU.biUnion fun U ↦ fS.filter (· ∈ U)).card by
      rw [hbi, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset], Finset.card_biUnion hpw]
  exact Finset.sum_congr rfl fun U _ ↦ by rw [← Set.ncard_coe_finset]; congr 1; ext; simp [fS]

private lemma indepNum_le_of_iso {W : Type*} [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have ht : H.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
    rintro _ hx _ hy hxy hadj; simp only [Finset.coe_map, Equiv.coe_toEmbedding,
      Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact hs.isIndepSet ha hb (fun h ↦ hxy (congrArg e h)) (e.map_adj_iff.mp hadj)
  simpa [hs.card_eq] using ht.card_le_indepNum

private lemma indepNum_eq_of_iso {W : Type*} [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.indepNum = H.indepNum :=
  le_antisymm (indepNum_le_of_iso e) (indepNum_le_of_iso e.symm)

private lemma tri_disjoint_of_ne {G : SimpleGraph V} {T₁ T₂ : Set V}
    (h₁ : T₁ ∈ triangleUnits G) (h₂ : T₂ ∈ triangleUnits G) (hne : T₁ ≠ T₂) : Disjoint T₁ T₂ :=
  unit_disjoint_of_ne (tri_u h₁) (tri_u h₂) hne

private lemma triUnit_ext_adj_unique {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {T : Set V} (hT : T ∈ triangleUnits G) {p x y : V}
    (hp : p ∈ T) (hxT : x ∉ T) (hpx : G.Adj p x) (hyT : y ∉ T) (hpy : G.Adj p y) : x = y :=
  let ⟨_, _, hu⟩ := ncard_neighborSet_sdiff_eq_one_of_mem_triangleUnits hreg hT hp
  (hu x ⟨hxT, hpx⟩).trans (hu y ⟨hyT, hpy⟩).symm

private lemma eq_of_mem_indep_tri {G : SimpleGraph V} {I T : Set V} (hI : G.IsIndepSet I)
    (hT : IsTriangleIn G T) {x y : V} (hx : x ∈ I ∩ T) (hy : y ∈ I ∩ T) : x = y :=
  (Set.ncard_le_one ((finite_of_isTriangleIn hT).subset Set.inter_subset_right)).mp
    (ncard_inter_le_one_of_isIndepSet_isTriangleIn hI hT) x hx y hy

private lemma tri_eq_unitOf_of_mem {G : SimpleGraph V} {T : Set V} (hT : IsTriangleIn G T)
    {v : V} (hv : v ∈ T) (hU : unitOf G v ∈ triangleUnits G) : T = unitOf G v :=
  Set.eq_of_subset_of_ncard_le (triangle_subset_unitOf hT hv)
    (by rw [(isTriangleIn_iff.mp hT).1, (isTriangleIn_iff.mp (tri_isTri hU)).1])
    (finite_of_isTriangleIn (tri_isTri hU))

private lemma diamond_tri_mem_dom {G : SimpleGraph V} {D T : Set V} {a b c d : V}
    (hab : a ≠ b) (nab : ¬ G.Adj a b) (hcd : c ≠ d) (hDeq : D = {a, b, c, d})
    (hT : IsTriangleIn G T) (hTD : T ⊆ D) : c ∈ T ∧ d ∈ T ∧ (a ∈ T ∨ b ∈ T) := by
  have hmem : ∀ x ∈ T, x = a ∨ x = b ∨ x = c ∨ x = d := fun x hx ↦ by simpa [hDeq] using hTD hx
  have hnot_triple (z : V) (hsub : ∀ x ∈ T, x ∈ ({a, b, z} : Set V)) : False := by
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [(isTriangleIn_iff.mp hT).1]
      exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ
        ((Set.ncard_insert_le _ _).trans (by simp))))
      ((Set.finite_singleton z).insert b |>.insert a)
    exact nab ((isTriangleIn_iff.mp hT).2 (heq ▸ by simp) (heq ▸ by simp) hab)
  refine ⟨by_contra fun hc ↦ hnot_triple d fun x hx ↦ by
      rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all,
    by_contra fun hd ↦ hnot_triple c fun x hx ↦ by
      rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all,
    by_contra fun hnot ↦ ?_⟩
  push Not at hnot
  have hle := (Set.ncard_le_ncard (s := T) (t := {c, d}) (fun x hx ↦ by
    rcases hmem x hx with rfl | rfl | rfl | rfl <;> simp_all)
    ((Set.finite_singleton d).insert c)).trans (Set.ncard_pair hcd).le
  rw [(isTriangleIn_iff.mp hT).1] at hle; omega

private lemma ncard_sdiff_tri {G : SimpleGraph V} {S T : Set V} (hT : IsTriangleIn G T)
    {k : ℕ} (hk : (S ∩ T).ncard = k) : (T \ S).ncard = 3 - k := by
  rw [show T \ S = T \ (S ∩ T) by ext x; simp, Set.ncard_sdiff Set.inter_subset_right
    ((finite_of_isTriangleIn hT).subset Set.inter_subset_right), (isTriangleIn_iff.mp hT).1, hk]

end Helpers

/-! ### 1. Tightness of `thm:bounds-alpha-cubic` on `F_{2k}` and `H_{2k}` -/

section Tightness

/-- Explicit maximum independent set `I = {y_{2j}, z_{2j+1}}` in the triangle-necklace `F_{2k}`
(`triangleNecklace k`), matching the white vertices in Figure 2 (`fig:Tneck1`). -/
def triangleNecklaceMaxIndepSet (k : ℕ) : Set (Fin (2 * k) × Fin 3) :=
  {u | (u.1.val % 2 = 0 ∧ u.2 = 1) ∨ (u.1.val % 2 = 1 ∧ u.2 = 2)}

theorem triangleNecklaceMaxIndepSet_def (k : ℕ) :
    triangleNecklaceMaxIndepSet k =
      {u | (u.1.val % 2 = 0 ∧ u.2 = 1) ∨ (u.1.val % 2 = 1 ∧ u.2 = 2)} := by rfl

@[simp, grind =]
theorem mem_triangleNecklaceMaxIndepSet_iff {k : ℕ} {u : Fin (2 * k) × Fin 3} :
    u ∈ triangleNecklaceMaxIndepSet k ↔
      (u.1.val % 2 = 0 ∧ u.2 = 1) ∨ (u.1.val % 2 = 1 ∧ u.2 = 2) := by rfl

/-- `triangleNecklaceMaxIndepSet k` is an independent set of `triangleNecklace k`. -/
theorem isIndepSet_triangleNecklaceMaxIndepSet (k : ℕ) :
    (triangleNecklace k).IsIndepSet (triangleNecklaceMaxIndepSet k) := by
  rintro ⟨i₁, t₁⟩ h1 ⟨i₂, t₂⟩ h2 hne hadj
  simp only [mem_triangleNecklaceMaxIndepSet_iff] at h1 h2
  rw [triangleNecklace_adj] at hadj; dsimp only at hadj
  rcases hadj with ⟨rfl, h12⟩ | ⟨ht1, _⟩ | ⟨ht1, ht2, _, hi12⟩ | ⟨ht1, ht2, hmod⟩
  · rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first | exact absurd rfl h12 | omega
  · rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact absurd ht1 (by decide)
  · rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first | exact absurd ht1 (by decide) | exact absurd ht2 (by decide) |
        exact hi12 (Fin.ext (by omega))
  · have hpar (a b : Fin (2 * k)) (ha : a.val % 2 = 1) (hb : b.val % 2 = 1)
        (hm : b.val = (a.val + 1) % (2 * k)) : False := by
      have := congrArg (· % 2) hm; rw [Nat.mod_mod_of_dvd _ ⟨k, rfl⟩] at this; omega
    rcases h1 with ⟨_, rfl⟩ | ⟨e1, rfl⟩ <;> rcases h2 with ⟨_, rfl⟩ | ⟨e2, rfl⟩ <;>
      first | exact absurd ht1 (by decide) | exact absurd ht2 (by decide) |
        exact hmod.elim (fun h ↦ hpar i₁ i₂ e1 e2 h.2) (fun h ↦ hpar i₂ i₁ e2 e1 h.2)

/-- `triangleNecklaceMaxIndepSet k` has cardinality `2k`. -/
theorem ncard_triangleNecklaceMaxIndepSet (k : ℕ) :
    (triangleNecklaceMaxIndepSet k).ncard = 2 * k := by
  let f : Fin (2 * k) → Fin (2 * k) × Fin 3 := fun i ↦ (i, if i.val % 2 = 0 then 1 else 2)
  rw [← show Set.range f = triangleNecklaceMaxIndepSet k from Set.ext fun ⟨i, t⟩ ↦ by
      simp only [Set.mem_range, mem_triangleNecklaceMaxIndepSet_iff, f, Prod.mk.injEq]
      exact ⟨fun ⟨j, hj, ht⟩ ↦ by subst hj; rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;>
        simp [h, ht.symm], fun h ↦ h.elim (fun ⟨e, ht⟩ ↦ ⟨i, rfl, by simp [e, ht]⟩)
          fun ⟨e, ht⟩ ↦ ⟨i, rfl, by simp [e, ht]⟩⟩,
    Set.ncard_range_of_injective (fun _ _ h ↦ congrArg Prod.fst h), Nat.card_fin]

/-- For `k ≥ 1`, `α(F_{2k}) = 2k = |V(F_{2k})| / 3`. -/
theorem indepNum_triangleNecklace {k : ℕ} (_hk : 1 ≤ k) :
    (triangleNecklace k).indepNum = 2 * k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI⟩ := (triangleNecklace k).exists_isNIndepSet_indepNum
    simpa [hI.card_eq] using Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _)
      fun u hu v hv heq ↦ by_contra fun hne ↦ hI.isIndepSet hu hv hne
        (triangleNecklace_adj.mpr (Or.inl ⟨heq, fun h2 ↦ hne (Prod.ext heq h2)⟩))
  · have hS := Set.Finite.coe_toFinset (Set.toFinite (triangleNecklaceMaxIndepSet k))
    have hle := (hS ▸ isIndepSet_triangleNecklaceMaxIndepSet k).card_le_indepNum
    rwa [← Set.ncard_coe_finset, hS, ncard_triangleNecklaceMaxIndepSet] at hle

/-- For `k ≥ 1`, `m(F_{2k}, 3) = 4k = 2|V(F_{2k})| / 3`. -/
theorem percolationNumber_triangleNecklace_three {k : ℕ} (hk : 1 ≤ k) :
    percolationNumber (triangleNecklace k) 3 = 4 * k := by
  rw [percolationNumber_eq_card_sub_indepNum (by omega) (isRegularOfDegree_triangleNecklace hk),
    indepNum_triangleNecklace hk, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega

/-- Finset percolation number `b_3(F_{2k}) = 4k` for `k ≥ 1`. -/
theorem neighborPercolationNum_triangleNecklace_three {k : ℕ} (hk : 1 ≤ k) :
    (triangleNecklace k).neighborPercolationNum 3 = 4 * k := by
  rw [← percolationNumber_eq_neighborPercolationNum, percolationNumber_triangleNecklace_three hk]

/-- Real-valued tightness of `thm:bounds-alpha-cubic` on `𝒯_cubic`: every `G ∈ 𝒯_cubic` satisfies
`α(G) = (1 / 3) * |V(G)|` and `m(G, 3) = (2 / 3) * |V(G)|`. -/
theorem thm_bounds_alpha_cubic_tight_of_inTCubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InTCubic G) :
    (G.indepNum : ℝ) = (1 : ℝ) / 3 * Fintype.card V ∧
      (percolationNumber G 3 : ℝ) = (2 : ℝ) / 3 * Fintype.card V := by
  obtain ⟨k, hk, ⟨e⟩⟩ := (inTCubic_iff).mp hG
  have hcard : Fintype.card V = 6 * k := by
    have h := Fintype.card_congr e.toEquiv; simp [Fintype.card_prod, Fintype.card_fin] at h; omega
  rw [hcard, (indepNum_eq_of_iso e).trans (indepNum_triangleNecklace hk),
    (Iso.percolationNumber_eq e 3).trans (percolationNumber_triangleNecklace_three hk)]
  constructor <;> push_cast <;> ring

/-- Explicit maximum independent set `I = {a_j, b_j, z_i}` in the triangle-diamond-necklace
`H_{2k}` (`triangleDiamondNecklace k`), matching Figure 3 (`fig:TDneck1`). -/
def triangleDiamondNecklaceMaxIndepSet (k : ℕ) :
    Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) :=
  {u | (∃ i : Fin (2 * k), u = Sum.inl (i, 2)) ∨
    (∃ j : Fin k, u = Sum.inr (j, 0) ∨ u = Sum.inr (j, 1))}

theorem triangleDiamondNecklaceMaxIndepSet_def (k : ℕ) :
    triangleDiamondNecklaceMaxIndepSet k =
      {u | (∃ i : Fin (2 * k), u = Sum.inl (i, 2)) ∨
        (∃ j : Fin k, u = Sum.inr (j, 0) ∨ u = Sum.inr (j, 1))} := by rfl

@[simp, grind =]
theorem mem_triangleDiamondNecklaceMaxIndepSet_iff {k : ℕ}
    {u : (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)} :
    u ∈ triangleDiamondNecklaceMaxIndepSet k ↔
      (∃ i : Fin (2 * k), u = Sum.inl (i, 2)) ∨
      (∃ j : Fin k, u = Sum.inr (j, 0) ∨ u = Sum.inr (j, 1)) := by rfl

/-- `triangleDiamondNecklaceMaxIndepSet k` is an independent set of
`triangleDiamondNecklace k`. -/
theorem isIndepSet_triangleDiamondNecklaceMaxIndepSet (k : ℕ) :
    (triangleDiamondNecklace k).IsIndepSet (triangleDiamondNecklaceMaxIndepSet k) := by
  rintro u hu v hv _ hadj; rw [mem_triangleDiamondNecklaceMaxIndepSet_iff] at hu hv
  rcases hu with ⟨i₁, rfl⟩ | ⟨j₁, rfl | rfl⟩ <;>
    rcases hv with ⟨i₂, rfl⟩ | ⟨j₂, rfl | rfl⟩ <;> simp only [triangleDiamondNecklace_adj] at hadj
  · rcases hadj with ⟨rfl, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp_all
  all_goals first | exact absurd hadj.1 (by decide) | exact hadj.2.1 rfl |
    exact hadj.2.2 (by simp)

/-- `triangleDiamondNecklaceMaxIndepSet k` has cardinality `4k`. -/
theorem ncard_triangleDiamondNecklaceMaxIndepSet (k : ℕ) :
    (triangleDiamondNecklaceMaxIndepSet k).ncard = 4 * k := by
  let f : Fin (2 * k) ⊕ (Fin k ⊕ Fin k) → (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)
    | .inl i => .inl (i, 2) | .inr (.inl j) => .inr (j, 0) | .inr (.inr j) => .inr (j, 1)
  rw [← show Set.range f = triangleDiamondNecklaceMaxIndepSet k from Set.ext fun u ↦ by
      simp only [Set.mem_range, mem_triangleDiamondNecklaceMaxIndepSet_iff]
      exact ⟨by rintro ⟨i | j | j, rfl⟩; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨j, Or.inl rfl⟩,
          Or.inr ⟨j, Or.inr rfl⟩],
        by rintro (⟨i, rfl⟩ | ⟨j, rfl | rfl⟩); exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl j), rfl⟩,
          ⟨.inr (.inr j), rfl⟩]⟩,
    Set.ncard_range_of_injective (by rintro (i₁ | j₁ | j₁) (i₂ | j₂ | j₂) h <;> simp_all [f]),
    Nat.card_eq_fintype_card]; simp; ring

private lemma td_inter_tri_ncard_le_one {k : ℕ} (hk : 2 ≤ k)
    {I : Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4))}
    (hI : (triangleDiamondNecklace k).IsIndepSet I) (i : Fin (2 * k)) :
    (I ∩ triangleDiamondNecklaceTri k i).ncard ≤ 1 :=
  ncard_inter_le_one_of_isIndepSet_isTriangleIn hI
    (tri_isTri (triangleUnits_triangleDiamondNecklace hk ▸ ⟨i, rfl⟩))

private lemma td_inter_dia_ncard_le_two {k : ℕ} (hk : 2 ≤ k)
    {I : Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4))}
    (hI : (triangleDiamondNecklace k).IsIndepSet I) (j : Fin k) :
    (I ∩ triangleDiamondNecklaceDia k j).ncard ≤ 2 := ncard_inter_diamond_le_two
  (isClawFree_triangleDiamondNecklace hk) (isRegularOfDegree_triangleDiamondNecklace hk) hI
  (diamondUnits_triangleDiamondNecklace hk ▸ ⟨j, rfl⟩)

private lemma td_ncard_eq_sum_units {k : ℕ} (hk : 2 ≤ k)
    (I : Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4))) :
    I.ncard = ∑ i : Fin (2 * k), (I ∩ triangleDiamondNecklaceTri k i).ncard +
      ∑ j : Fin k, (I ∩ triangleDiamondNecklaceDia k j).ncard := by
  classical
  let f : Fin (2 * k) ⊕ Fin k → Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) :=
    Sum.elim (triangleDiamondNecklaceTri k) (triangleDiamondNecklaceDia k)
  have hfinj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) h
    · simpa [f] using (h ▸ by simp [f] : Sum.inl (i₁, (0 : Fin 3)) ∈ f (.inl i₂))
    · exact absurd (h ▸ by simp [f] : Sum.inl (i₁, (0 : Fin 3)) ∈ f (.inr j₂)) (by simp [f])
    · exact absurd (h ▸ by simp [f] : Sum.inr (j₁, (0 : Fin 4)) ∈ f (.inl i₂)) (by simp [f])
    · simpa [f] using (h ▸ by simp [f] : Sum.inr (j₁, (0 : Fin 4)) ∈ f (.inr j₂))
  have hfU (x) : f x ∈ units (triangleDiamondNecklace k) := by
    rw [units_triangleDiamondNecklace hk]
    rcases x with i | j; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨j, rfl⟩]
  rw [sum_ncard_inter_eq_of_partition (S := I) (PU := Finset.univ.image f) (fun _ hU _ hW hne ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hU)
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
      exact unit_disjoint_of_ne (hfU x) (hfU y) hne)
    (by rintro (⟨i, t⟩ | ⟨j, d⟩) _
        exacts [⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (.inl i)), by simp [f]⟩,
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (.inr j)), by simp [f]⟩]),
    Finset.sum_image (fun x _ y _ h ↦ hfinj h), Fintype.sum_sum_type]; rfl

/-- For `k ≥ 2`, `α(H_{2k}) = 4k = 2|V(H_{2k})| / 5`. -/
theorem indepNum_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).indepNum = 4 * k := by
  classical
  refine le_antisymm ?_ ?_
  · have hb := (thm_bounds_alpha_cubic_nat (connected_triangleDiamondNecklace hk)
      (isClawFree_triangleDiamondNecklace hk) (isRegularOfDegree_triangleDiamondNecklace hk)
      isEmpty_iso_completeGraph_fin_four_triangleDiamondNecklace).1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hb; omega
  · have hS := Set.Finite.coe_toFinset (Set.toFinite (triangleDiamondNecklaceMaxIndepSet k))
    have hle := (hS ▸ isIndepSet_triangleDiamondNecklaceMaxIndepSet k).card_le_indepNum
    rwa [← Set.ncard_coe_finset, hS, ncard_triangleDiamondNecklaceMaxIndepSet] at hle

/-- For `k ≥ 2`, `m(H_{2k}, 3) = 6k = 3|V(H_{2k})| / 5`. -/
theorem percolationNumber_triangleDiamondNecklace_three {k : ℕ} (hk : 2 ≤ k) :
    percolationNumber (triangleDiamondNecklace k) 3 = 6 * k := by
  rw [percolationNumber_eq_card_sub_indepNum (by omega)
      (isRegularOfDegree_triangleDiamondNecklace hk), indepNum_triangleDiamondNecklace hk]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

/-- Finset percolation number `b_3(H_{2k}) = 6k` for `k ≥ 2`. -/
theorem neighborPercolationNum_triangleDiamondNecklace_three {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).neighborPercolationNum 3 = 6 * k := by
  rw [← percolationNumber_eq_neighborPercolationNum,
    percolationNumber_triangleDiamondNecklace_three hk]

/-- For `k ≥ 2`, `β(H_{2k}) = 6k`. -/
theorem vertexCoverNum_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).vertexCoverNum.toNat = 6 * k := by
  have h := (triangleDiamondNecklace k).indepNum_add_vertexCoverNum
  rw [indepNum_triangleDiamondNecklace hk] at h
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h; omega

/-- Real-valued tightness of `thm:bounds-alpha-cubic` on `ℋ_cubic`: every `G ∈ ℋ_cubic` satisfies
`α(G) = (2 / 5) * |V(G)|` and `m(G, 3) = (3 / 5) * |V(G)|`. -/
theorem thm_bounds_alpha_cubic_tight_of_inHCubic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : InHCubic G) :
    (G.indepNum : ℝ) = (2 : ℝ) / 5 * Fintype.card V ∧
      (percolationNumber G 3 : ℝ) = (3 : ℝ) / 5 * Fintype.card V := by
  obtain ⟨k, hk, ⟨e⟩⟩ := (inHCubic_iff).mp hG
  have hcard : Fintype.card V = 10 * k := by
    have h := Fintype.card_congr e.toEquiv; simp at h; omega
  rw [hcard, (indepNum_eq_of_iso e).trans (indepNum_triangleDiamondNecklace hk),
    (Iso.percolationNumber_eq e 3).trans (percolationNumber_triangleDiamondNecklace_three hk)]
  constructor <;> push_cast <;> ring

end Tightness

/-! ### 2. `(3, q)`-Spreading for `q ≥ 2` (`prop:sigma32`) -/

section PropSigma32

/-- For every finite claw-free cubic graph `G` (including `K₄`) and every `q ≥ 2`,
`σ_{(3, q)}(G) = m(G, 3)`. -/
theorem spreadingNumber_three_ge_two_eq_percolationNumber_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) {q : ℕ∞} (hq : 2 ≤ q) :
    spreadingNumber G 3 q = percolationNumber G 3 := by
  rcases eq_or_lt_of_le hq with rfl | hgt
  · have h3 : spreadingNumber G 3 3 = percolationNumber G 3 :=
      spreadingNumber_eq_percolationNumber_of_isRegularOfDegree hreg (by omega) (q := 3) le_rfl
    refine le_antisymm ?_ (by simpa [show (2 : ℕ∞) + 1 = 3 from rfl, h3] using
      (obs_basic G (p := 3) (by omega) 2).1)
    obtain ⟨P, hP, hcard⟩ := exists_isPercolatingSet_ncard_eq G 3
    have hvc : G.IsVertexCover P := (isPercolatingSet_iff_isVertexCover (by omega) hreg P).mp hP
    have hstep : spreadingStep G 3 2 P = Set.univ := Set.eq_univ_iff_forall.mpr fun w ↦
      (mem_spreadingStep G 3 2 P w).mpr <| (em (w ∈ P)).elim Or.inl fun hw ↦ by
        have hNw : G.neighborSet w ⊆ P := fun _ hv ↦ (hvc hv).elim (absurd · hw) id
        have hcardw : (G.neighborSet w ∩ P).encard = 3 := by
          rw [Set.inter_eq_left.mpr hNw, encard_neighborSet_of_isRegularOfDegree hreg w]; rfl
        obtain ⟨u, huw⟩ : (G.neighborSet w).Nonempty :=
          Set.nonempty_of_ncard_ne_zero (by rw [G.ncard_neighborSet, hreg w]; omega)
        obtain ⟨T, hT, huT⟩ := exists_isTriangleIn_of_clawFree_cubic hcf hreg u
        obtain ⟨y, z, _, _, _, _, guy, guz, gyz⟩ := exists_other_two_in_triangle hT huT
        obtain ⟨v, hvP, huv⟩ : ∃ v ∈ P, G.Adj u v :=
          (hvc gyz).elim (fun hy ↦ ⟨y, hy, guy⟩) (fun hz ↦ ⟨z, hz, guz⟩)
        have hle := Set.ncard_le_ncard (s := G.neighborSet u \ P) (t := G.neighborSet u \ {v})
          (fun _ ⟨hxN, hxP⟩ ↦ ⟨hxN, fun hxv ↦ hxP (hxv ▸ hvP)⟩) (Set.toFinite _)
        rw [Set.ncard_sdiff_singleton_of_mem huv, G.ncard_neighborSet u, hreg u] at hle
        exact Or.inr ⟨by rw [hcardw]; rfl, u, ⟨huw, hNw huw⟩, by
          rw [← (Set.toFinite _).cast_ncard_eq]; exact Nat.cast_le.mpr (by omega)⟩
    have hsp : IsSpreadingSet G 3 2 P := by
      rw [isSpreadingSet_iff, spreadingClosure_def]
      exact Set.eq_univ_of_univ_subset
        (hstep ▸ Set.subset_iUnion (fun n ↦ (spreadingStep G 3 2)^[n] P) 1)
    exact hcard ▸ spreadingNumber_le_of_isSpreadingSet hsp
  · exact spreadingNumber_eq_percolationNumber_of_isRegularOfDegree hreg (by omega) <|
      match q, hgt with | ⊤, _ => le_top | (n : ℕ), hgt => Nat.cast_le.mpr (Nat.cast_lt.mp hgt)

/-- **Proposition (`prop:sigma32`)**: for every finite connected claw-free cubic graph `G`
(including `K₄`) and every `q ≥ 2`, `σ_{(3, q)}(G) = β(G)`. -/
theorem prop_sigma32 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (_hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {q : ℕ∞} (hq : 2 ≤ q) :
    spreadingNumber G 3 q = G.vertexCoverNum.toNat := by
  rw [spreadingNumber_three_ge_two_eq_percolationNumber_three hcf hreg hq]
  simpa using congrArg ENat.toNat (percolationNumber_eq_vertexCoverNum (r := 3) (by omega) hreg)

end PropSigma32

/-! ### 3. Strict Inequality `σ_{(3, 1)}(H_{2k}) > β(H_{2k})` -/

section TriangleDiamondSpreadingLower

private def tdStep2 (k : ℕ) (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨(i.val + 2) % (2 * k), Nat.mod_lt _ (by have := i.isLt; omega)⟩

private lemma tdStep2_iterate_val {k : ℕ} (n : ℕ) (i : Fin (2 * k)) :
    ((tdStep2 k)^[n] i).val = (i.val + 2 * n) % (2 * k) := by
  induction n with
  | zero => simpa using (Nat.mod_eq_of_lt i.isLt).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply']; dsimp only [tdStep2]
    rw [ih, Nat.mod_add_mod, show i.val + 2 * n + 2 = i.val + 2 * (n + 1) by omega]

private lemma tdStep2_iterate_k {k : ℕ} (i : Fin (2 * k)) : (tdStep2 k)^[k] i = i :=
  Fin.ext <| by rw [tdStep2_iterate_val k i, show i.val + 2 * k = i.val + 1 * (2 * k) by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

private lemma tdStep2_ne_self {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) : tdStep2 k i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp only [tdStep2] at hv; have := i.isLt
  by_cases hc : i.val + 2 < 2 * k; · rw [Nat.mod_eq_of_lt hc] at hv; omega
  rw [show i.val + 2 = (i.val + 2 - 2 * k) + 2 * k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma tdStep2_iterate_pred_eq {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k)) :
    tdStep2 k ((tdStep2 k)^[k - 1] i) = i := by
  rw [← Function.iterate_succ_apply' (tdStep2 k) (k - 1) i, Nat.succ_eq_add_one,
    Nat.sub_add_cancel hk, tdStep2_iterate_k i]

private lemma tdStep2_iterate_pred_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin (2 * k)) :
    (tdStep2 k)^[k - 1] i ≠ i := fun h ↦
  tdStep2_ne_self hk i ((tdStep2_iterate_pred_eq (by omega) i).symm.trans (congrArg _ h)).symm

/-- For `k ≥ 2`, `6 * k < σ_{(3, 1)}(H_{2k})`. -/
theorem triangleDiamondNecklace_six_mul_lt_spreadingNumber_three_one {k : ℕ} (hk : 2 ≤ k) :
    6 * k < spreadingNumber (triangleDiamondNecklace k) 3 1 := by
  let G := triangleDiamondNecklace k
  by_contra hnot
  obtain ⟨S, hS, hScard⟩ := exists_isSpreadingSet_ncard_eq G 3 1
  have hSle : S.ncard ≤ 6 * k := hScard ▸ Nat.le_of_not_lt hnot
  have hvc : G.IsVertexCover S := (isPercolatingSet_iff_isVertexCover (by omega)
    (isRegularOfDegree_triangleDiamondNecklace hk) S).mp
    ((isSpreadingSet_top_iff_isPercolatingSet G (by omega) S).mp
      (hS.of_le_params le_rfl (le_top : (1 : ℕ∞) ≤ ⊤)))
  let I : Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) := Sᶜ
  have hI : G.IsIndepSet I := isIndepSet_compl_iff_isVertexCover.mpr hvc
  have htri_sum : ∑ i : Fin (2 * k), (I ∩ triangleDiamondNecklaceTri k i).ncard ≤ 2 * k := by
    simpa [Finset.sum_const, Fintype.card_fin] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ td_inter_tri_ncard_le_one hk hI i
  have hdia_sum : ∑ j : Fin k, (I ∩ triangleDiamondNecklaceDia k j).ncard ≤ 2 * k := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ td_inter_dia_ncard_le_two hk hI j
    simp at h; omega
  have hsum := td_ncard_eq_sum_units hk I
  have hI_eq : I.ncard = 4 * k := by
    have hcard : I.ncard + S.ncard = 10 * k := by
      rw [← Set.ncard_union_eq disjoint_compl_left (Set.toFinite _) (Set.toFinite _),
        Set.compl_union_self, Set.ncard_univ, Nat.card_eq_fintype_card]; simp; ring
    omega
  have htri_eq (i) : (I ∩ triangleDiamondNecklaceTri k i).ncard = 1 := by_contra fun hn ↦ by
    have hlt := Finset.sum_lt_sum (fun i' _ ↦ td_inter_tri_ncard_le_one hk hI i')
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (td_inter_tri_ncard_le_one hk hI i) hn⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hlt
    omega
  have hdia_eq (j) : (I ∩ triangleDiamondNecklaceDia k j).ncard = 2 := by_contra fun hn ↦ by
    have hlt := Finset.sum_lt_sum (fun j' _ ↦ td_inter_dia_ncard_le_two hk hI j')
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (td_inter_dia_ncard_le_two hk hI j) hn⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt; omega
  have hab_mem (j : Fin k) : Sum.inr (j, (0 : Fin 4)) ∈ I ∧ Sum.inr (j, (1 : Fin 4)) ∈ I := by
    have hcd_not (d : Fin 4) (hd : d = 2 ∨ d = 3) (hm : Sum.inr (j, d) ∈ I) : False := by
      have hle := Set.ncard_le_ncard (s := I ∩ triangleDiamondNecklaceDia k j)
        (t := {Sum.inr (j, d)}) (fun _ ⟨huI, huD⟩ ↦ by
          obtain ⟨d', rfl⟩ := mem_triangleDiamondNecklaceDia_iff.mp huD
          rcases eq_or_ne d d' with rfl | hdd'; · exact Set.mem_singleton _
          exact absurd (hI hm huI (by simp [hdd']) (triangleDiamondNecklace_adj.mpr
            ⟨rfl, hdd', fun hc ↦ by rcases hd with rfl | rfl <;> simp_all⟩)) False.elim)
        (Set.toFinite _)
      rw [Set.ncard_singleton, hdia_eq j] at hle; omega
    have heq := Set.eq_of_subset_of_ncard_le (s := I ∩ triangleDiamondNecklaceDia k j)
      (t := {Sum.inr (j, 0), Sum.inr (j, 1)}) (fun _ ⟨huI, huD⟩ ↦ by
        obtain ⟨d, rfl⟩ := mem_triangleDiamondNecklaceDia_iff.mp huD
        match d with
        | 0 | 1 => simp
        | 2 => exact absurd huI (hcd_not 2 (Or.inl rfl))
        | 3 => exact absurd huI (hcd_not 3 (Or.inr rfl)))
      (by rw [hdia_eq j, Set.ncard_pair (by simp)]) (Set.toFinite _)
    exact ⟨(heq.symm ▸ Set.mem_insert _ _).1,
      (heq.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)).1⟩
  have hx_not (i : Fin (2 * k)) (hi : Sum.inl (i, (0 : Fin 3)) ∈ I) : False := by
    let j : Fin k := ⟨i.val / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · exact hI hi (hab_mem j).1 (by simp) (by simp [G, triangleDiamondNecklace_adj, j]; omega)
    · exact hI hi (hab_mem j).2 (by simp) (by simp [G, triangleDiamondNecklace_adj, j]; omega)
  have hyz_xor (i : Fin (2 * k)) :
      (Sum.inl (i, (1 : Fin 3)) ∈ I ∧ Sum.inl (i, (2 : Fin 3)) ∉ I) ∨
      (Sum.inl (i, (2 : Fin 3)) ∈ I ∧ Sum.inl (i, (1 : Fin 3)) ∉ I) := by
    obtain ⟨u, huI, huT⟩ := Set.nonempty_of_ncard_ne_zero (by rw [htri_eq i]; omega)
    obtain ⟨t, rfl⟩ := mem_triangleDiamondNecklaceTri_iff.mp huT
    fin_cases t
    · exact absurd huI (hx_not i)
    · exact Or.inl ⟨huI, fun h2 ↦ hI huI h2 (by simp) (by simp [G, triangleDiamondNecklace_adj])⟩
    · exact Or.inr ⟨huI, fun h1 ↦ hI huI h1 (by simp) (by simp [G, triangleDiamondNecklace_adj])⟩
  have hy_step (i) (hy : Sum.inl (i, (1 : Fin 3)) ∈ I) : Sum.inl (tdStep2 k i, (1 : Fin 3)) ∈ I :=
    (hyz_xor (tdStep2 k i)).elim And.left fun h ↦ absurd h.1 fun hz ↦
      hI hy hz (by simp) (by simp [G, triangleDiamondNecklace_adj, tdStep2])
  have hy_iter : ∀ n i, Sum.inl (i, (1 : Fin 3)) ∈ I →
      Sum.inl ((tdStep2 k)^[n] i, (1 : Fin 3)) ∈ I := fun n ↦ Nat.rec (fun _ hi ↦ hi)
    (fun _ ih i hi ↦ Function.iterate_succ_apply' .. ▸ hy_step _ (ih i hi)) n
  have hz_step (i) (hz : Sum.inl (i, (2 : Fin 3)) ∈ I) : Sum.inl (tdStep2 k i, (2 : Fin 3)) ∈ I :=
    (hyz_xor (tdStep2 k i)).elim (fun ⟨hy2, _⟩ ↦ by
      have hy_back := hy_iter (k - 1) (tdStep2 k i) hy2
      rw [← Function.iterate_succ_apply (tdStep2 k) (k - 1) i, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega : 1 ≤ k), tdStep2_iterate_k i] at hy_back
      exact absurd (hI hy_back hz (by simp)
        (by simp [G, triangleDiamondNecklace_adj])) False.elim) And.left
  have hpair_le {u} (x₁ x₂ : (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) (hne : x₁ ≠ x₂)
      (hx1 : x₁ ∈ G.neighborSet u ∩ I) (hx2 : x₂ ∈ G.neighborSet u ∩ I) :
      2 ≤ (G.neighborSet u ∩ I).ncard := (Set.ncard_pair hne).symm.trans_le
    (Set.ncard_le_ncard (by rintro z (rfl | rfl) <;> assumption) (Set.toFinite _))
  have htwo_nbrs (u) (huS : u ∈ S) : 2 ≤ (G.neighborSet u \ S).ncard := by
    rw [show G.neighborSet u \ S = G.neighborSet u ∩ I by ext v; simp [I]]
    have huI : u ∉ I := fun h ↦ h huS
    rcases u with ⟨i, t⟩ | ⟨j, d⟩
    · fin_cases t
      · let j : Fin k := ⟨i.val / 2, by omega⟩
        let d : Fin 4 := if i.val % 2 = 0 then 0 else 1
        have h1 : Sum.inr (j, d) ∈ G.neighborSet (Sum.inl (i, 0)) ∩ I := by
          rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> exact ⟨by
            simp [G, triangleDiamondNecklace_adj, j, d, h]; omega, by simp [d, h, hab_mem j]⟩
        rcases hyz_xor i with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact hpair_le _ _ (by simp) h1 ⟨by simp [G, triangleDiamondNecklace_adj], h⟩
      · have hz := (hyz_xor i).elim (fun h ↦ absurd h.1 huI) And.left
        exact hpair_le _ _ (fun h ↦ tdStep2_ne_self hk i (Prod.ext_iff.mp (Sum.inl.inj h.symm)).1)
          ⟨by simp [G, triangleDiamondNecklace_adj], hz⟩
          ⟨by simp [G, triangleDiamondNecklace_adj, tdStep2], hz_step i hz⟩
      · have hy := (hyz_xor i).elim And.left (fun h ↦ absurd h.1 huI)
        have hi'_val : i.val = (((tdStep2 k)^[k - 1] i).val + 2) % (2 * k) :=
          (congrArg Fin.val (tdStep2_iterate_pred_eq (by omega) i)).symm
        exact hpair_le _ _
          (fun h ↦ tdStep2_iterate_pred_ne hk i (Prod.ext_iff.mp (Sum.inl.inj h.symm)).1)
          ⟨by simp [G, triangleDiamondNecklace_adj], hy⟩
          ⟨triangleDiamondNecklace_adj.mpr (Or.inr (Or.inr ⟨rfl, rfl, hi'_val⟩)),
            hy_iter (k - 1) i hy⟩
    · rcases eq_or_ne d 0 with rfl | hd0; · exact absurd (hab_mem j).1 huI
      rcases eq_or_ne d 1 with rfl | hd1; · exact absurd (hab_mem j).2 huI
      exact hpair_le _ _ (by simp)
        ⟨by simp [G, triangleDiamondNecklace_adj, hd0, hd1], (hab_mem j).1⟩
        ⟨by simp [G, triangleDiamondNecklace_adj, hd0, hd1], (hab_mem j).2⟩
  have hfix : spreadingStep G 3 1 S = S := Set.Subset.antisymm (fun _ hw ↦
    ((mem_spreadingStep G 3 1 S _).mp hw).elim id fun ⟨_, u, hu, hle1⟩ ↦ by
      have := htwo_nbrs u hu.2; rw [← (Set.toFinite _).cast_ncard_eq] at hle1
      have : (G.neighborSet u \ S).ncard ≤ 1 := Nat.cast_le.mp hle1; omega)
    (subset_spreadingStep G 3 1 S)
  rw [isSpreadingSet_iff] at hS
  exact (hab_mem ⟨0, by omega⟩).1 (by
    simpa [mem_spreadingClosure, Function.iterate_fixed hfix] using
      Set.ext_iff.mp hS (.inr (⟨0, by omega⟩, 0)))

/-- For `k ≥ 2`, `β(H_{2k}) < σ_{(3, 1)}(H_{2k})`. -/
theorem triangleDiamondNecklace_vertexCoverNum_lt_spreadingNumber_three_one {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).vertexCoverNum.toNat <
      spreadingNumber (triangleDiamondNecklace k) 3 1 := by
  rw [vertexCoverNum_triangleDiamondNecklace hk]
  exact triangleDiamondNecklace_six_mul_lt_spreadingNumber_three_one hk

end TriangleDiamondSpreadingLower

/-! ### 4. Triangle-Hitting Independent Sets on Triangle-Unit Graphs (`lem:independent set-1`) -/

section OnlyTriangleUnits

private lemma ne_K4_of_only_triangleUnits {V : Type*} [Finite V] {G : SimpleGraph V}
    (hunits : ∀ U ∈ units G, U ∈ triangleUnits G) :
    IsEmpty (G ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
  classical
  cases nonempty_fintype V
  have h4 := sum_ncard_inter_eq_of_partition (S := (Set.univ : Set V)) (PU := (units G).toFinset)
    (fun _ hU _ hW h ↦ unit_disjoint_of_ne (Set.mem_toFinset.mp hU) (Set.mem_toFinset.mp hW) h)
    fun v _ ↦ ⟨unitOf G v, Set.mem_toFinset.mpr (unitOf_mem_units G v), mem_unitOf_self G v⟩
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card,
    show Fintype.card V = 4 by simpa [Fintype.card_fin] using Fintype.card_congr e.toEquiv,
    Set.univ_inter] at h4
  rw [Finset.sum_eq_card_nsmul fun U hU ↦ (isTriangleIn_iff.mp
      (tri_isTri (hunits U (Set.mem_toFinset.mp hU)))).1, smul_eq_mul] at h4; omega⟩

/-- Strengthened `lem:independent set-1`: if every unit of a connected claw-free cubic graph `G`
is a triangle-unit, then every maximum independent set of `G` contains a vertex from every
triangle of `G`. -/
theorem forall_max_isIndepSet_hitting_every_triangle_of_only_triangleUnits {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hunits : ∀ U ∈ units G, U ∈ triangleUnits G)
    {I : Set V} (hI : G.IsIndepSet I) (hIcard : I.ncard = G.indepNum) :
    ∀ T : Set V, IsTriangleIn G T → (I ∩ T).Nonempty := by
  classical
  have hne := ne_K4_of_only_triangleUnits hunits
  have hdia : diamondUnits G = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun U hU ↦
    Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits G) (hunits U (dia_u hU)) hU
  have hcardV := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits hconn hcf hreg hne
  rw [hdia, Set.ncard_empty, mul_zero, add_zero] at hcardV
  have hbounds := (thm_bounds_alpha_cubic_nat hconn hcf hreg hne).1.1
  rw [hcardV, Set.ncard_eq_toFinset_card'] at hbounds
  have hI_part : I.ncard = ∑ U ∈ (triangleUnits G).toFinset, (I ∩ U).ncard :=
    sum_ncard_inter_eq_of_partition
      (fun _ hU _ hW h ↦ tri_disjoint_of_ne (Set.mem_toFinset.mp hU) (Set.mem_toFinset.mp hW) h)
      fun v _ ↦
        ⟨unitOf G v, Set.mem_toFinset.mpr (hunits _ (unitOf_mem_units G v)), mem_unitOf_self G v⟩
  intro T hT
  obtain ⟨v, hvT⟩ := Set.nonempty_of_ncard_ne_zero (by rw [(isTriangleIn_iff.mp hT).1]; omega)
  have hU : unitOf G v ∈ triangleUnits G := hunits _ (unitOf_mem_units G v)
  rw [tri_eq_unitOf_of_mem hT hvT hU]; by_contra hempty
  have hlt := Finset.sum_lt_sum (fun U hU ↦ ncard_inter_le_one_of_isIndepSet_isTriangleIn hI
    (tri_isTri (Set.mem_toFinset.mp hU))) ⟨unitOf G v, Set.mem_toFinset.mpr hU, by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.ncard_empty]; omega⟩
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega

/-- **Lemma (`lem:independent set-1`)**: if `G` is a connected, claw-free cubic graph containing
only triangle-units (`∀ U ∈ units G, U ∈ triangleUnits G`), then there exists a maximum
independent set in `G` that meets every triangle of `G`. -/
theorem lem_independent_set_1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hunits : ∀ U ∈ units G, U ∈ triangleUnits G) :
    ∃ I : Set V, G.IsIndepSet I ∧ I.ncard = G.indepNum ∧
      ∀ T : Set V, IsTriangleIn G T → (I ∩ T).Nonempty := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨(s : Set V), hs.isIndepSet, by rw [Set.ncard_coe_finset, hs.card_eq],
    forall_max_isIndepSet_hitting_every_triangle_of_only_triangleUnits
      hconn hcf hreg hunits hs.isIndepSet (by rw [Set.ncard_coe_finset, hs.card_eq])⟩

/-- Equivalent form of `lem_independent_set_1` when `G ≇ K₄` and `diamondUnits G = ∅`. -/
theorem lem_independent_set_1_of_diamondUnits_eq_empty {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4)))
    (hdia : diamondUnits G = ∅) :
    ∃ I : Set V, G.IsIndepSet I ∧ I.ncard = G.indepNum ∧
      ∀ T : Set V, IsTriangleIn G T → (I ∩ T).Nonempty :=
  lem_independent_set_1 hconn hcf hreg fun U hU ↦
    ((mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hU).resolve_right
      (hdia ▸ Set.notMem_empty U)

end OnlyTriangleUnits

/-! ### 5. `K₄` Counterexamples and Repairs (`lem:independent set-2`, `lem:independent set`) -/

section TriangleHittingSets

/-- `K₄` counterexample to `lem:independent set-2` (`revised.tex:970-973`): no independent set
of `K₄` meets every triangle of `K₄`. -/
theorem lem_independent_set_2_counterexample_K4 :
    ¬ ∃ I : Set (Fin 4), (completeGraph (Fin 4)).IsIndepSet I ∧
      ∀ T : Set (Fin 4), IsTriangleIn (completeGraph (Fin 4)) T → (I ∩ T).Nonempty := by
  rintro ⟨I, hI, hhit⟩
  have hsub : I.Subsingleton := fun _ ha _ hb ↦ by_contra fun hab ↦ hI ha hb hab hab
  rcases hsub.eq_empty_or_singleton with rfl | ⟨v, rfl⟩
  · exact (hhit {0, 1, 2} (isTriangleIn_iff_exists_three.mpr
      ⟨0, 1, 2, by decide, by decide, by decide, rfl, by decide, by decide, by decide⟩)).elim
      fun _ hx ↦ hx.1
  · exact (hhit {v}ᶜ (isTriangleIn_iff.mpr ⟨by rw [Set.ncard_compl, Nat.card_eq_fintype_card,
      Fintype.card_fin, Set.ncard_singleton], fun _ _ _ _ h ↦ h⟩)).elim fun _ hx ↦ hx.2 hx.1

/-- `K₄` counterexample to `lem:independent set` (`revised.tex:981-984`): no vertex cover of `K₄`
meets every triangle of `K₄` in `2` vertices. -/
theorem lem_independent_set_counterexample_K4 :
    ¬ ∃ P : Set (Fin 4), (completeGraph (Fin 4)).IsVertexCover P ∧
      ∀ T : Set (Fin 4), IsTriangleIn (completeGraph (Fin 4)) T → (P ∩ T).ncard = 2 := by
  rintro ⟨P, hP, htwo⟩
  refine lem_independent_set_2_counterexample_K4 ⟨Pᶜ, isIndepSet_compl_iff_isVertexCover.mpr hP,
    fun T hT ↦ by_contra fun hem ↦ ?_⟩
  have h := htwo T hT
  rw [Set.inter_eq_right.mpr fun _ hx ↦ by_contra fun hxP ↦ hem ⟨_, hxP, hx⟩,
    (isTriangleIn_iff.mp hT).1] at h; omega

private def GoodMaxIndepSet {V : Type*} (G : SimpleGraph V) (I : Set V) : Prop :=
  G.IsIndepSet I ∧ I.ncard = G.indepNum ∧
    ∀ D ∈ diamondUnits G, (I ∩ D).ncard = 2 ∨ ∃ c ∈ I, IsDominatingInUnit G D c

private lemma inter_diamond_eq_nondom_of_ncard_eq_two {V : Type*} {G : SimpleGraph V}
    {I D : Set V} (hI : G.IsIndepSet I) {a b c d : V} (hab : a ≠ b) (hDeq : D = {a, b, c, d})
    (hdomc : IsDominatingInUnit G D c) (hdomd : IsDominatingInUnit G D d)
    (hcard : (I ∩ D).ncard = 2) : c ∉ I ∧ d ∉ I ∧ I ∩ D = {a, b} := by
  have hDfin : D.Finite := hDeq ▸ ((Set.finite_singleton d).insert c |>.insert b |>.insert a)
  have hc : c ∉ I := fun h ↦ by have := ncard_inter_diamond_le_one_of_dom hI hDfin h hdomc; omega
  have hd : d ∉ I := fun h ↦ by have := ncard_inter_diamond_le_one_of_dom hI hDfin h hdomd; omega
  refine ⟨hc, hd, Set.eq_of_subset_of_ncard_le (fun _ ⟨hxI, hxD⟩ ↦ by
    rw [hDeq] at hxD; rcases hxD with rfl | rfl | rfl | rfl <;> first
      | exact Set.mem_insert _ _ | exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      | exact absurd hxI hc | exact absurd hxI hd)
    (by rw [hcard, Set.ncard_pair hab]) ((Set.finite_singleton b).insert a)⟩

private lemma good_dia_of_inter_eq {V : Type*} {G : SimpleGraph V} {I J D : Set V}
    (heq : I ∩ D = J ∩ D) (h : (J ∩ D).ncard = 2 ∨ ∃ c ∈ J, IsDominatingInUnit G D c) :
    (I ∩ D).ncard = 2 ∨ ∃ c ∈ I, IsDominatingInUnit G D c := by
  rw [heq]; exact h.elim Or.inl fun ⟨c, hcJ, hd⟩ ↦
    Or.inr ⟨c, (heq ▸ ⟨hcJ, (isDominatingInUnit_iff.mp hd).1⟩ : c ∈ I ∩ D).1, hd⟩

private lemma isIndepSet_insert_of_disjoint {V : Type*} {G : SimpleGraph V} {I D : Set V}
    (hI : G.IsIndepSet I) (hdisj : Disjoint I D) {c : V} (hNc : G.neighborSet c ⊆ D) :
    G.IsIndepSet (insert c I) := fun _ hx _ hy hxy hadj ↦ by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> first
    | exact hxy rfl | exact Set.disjoint_left.mp hdisj hy (hNc hadj)
    | exact Set.disjoint_left.mp hdisj hx (hNc hadj.symm) | exact hI hx hy hxy hadj

private lemma goodMaxIndepSet_hits_diamond_triangles {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) {I : Set V}
    (hG : GoodMaxIndepSet G I) {D : Set V} (hD : D ∈ diamondUnits G) :
    ∀ T : Set V, IsTriangleIn G T → T ⊆ D → (I ∩ T).Nonempty := by
  obtain ⟨a, b, c, d, hab, _, _, _, _, hcd, hDeq, nab, _, _, _, _, _,
    hdomc, hdomd, _, _, _, _, _⟩ := diamondUnit_structure hcf hreg hD
  intro T hT hTD
  obtain ⟨hcT, hdT, hab1⟩ := diamond_tri_mem_dom hab nab hcd hDeq hT hTD
  rcases hG.2.2 D hD with hcard2 | ⟨u, huI, huD⟩
  · obtain ⟨_, _, heq⟩ := inter_diamond_eq_nondom_of_ncard_eq_two hG.1 hab hDeq hdomc hdomd hcard2
    exact hab1.elim (fun ha ↦ ⟨a, (heq.symm ▸ Set.mem_insert _ _).1, ha⟩)
      (fun hb ↦ ⟨b, (heq.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)).1, hb⟩)
  · have hu_memD := (isDominatingInUnit_iff.mp huD).1; rw [hDeq] at hu_memD
    rcases hu_memD with rfl | rfl | rfl | rfl <;> first
      | exact absurd ((isDominatingInUnit_iff.mp huD).2 b (hDeq ▸ by simp) hab.symm) nab
      | exact absurd ((isDominatingInUnit_iff.mp huD).2 a (hDeq ▸ by simp) hab).symm nab
      | exact ⟨u, huI, hcT⟩ | exact ⟨u, huI, hdT⟩

private lemma exists_goodMaxIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    ∃ I : Set V, GoodMaxIndepSet G I := by
  classical
  have := Fintype.ofFinite V
  let badSets (I : Finset V) : Finset (Set V) := (diamondUnits G).toFinset.filter fun D ↦
    ¬ (((I : Set V) ∩ D).ncard = 2 ∨ ∃ c ∈ (I : Set V), IsDominatingInUnit G D c)
  obtain ⟨I₀, hI₀mem, hI₀min⟩ := Finset.exists_min_image
    (Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ I.card = G.indepNum)
    (fun I ↦ (badSets I).card) (let ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum;
      ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.isIndepSet, hI.card_eq⟩⟩)
  obtain ⟨hI₀, hI₀card⟩ := (Finset.mem_filter.mp hI₀mem).2
  suffices h0 : (badSets I₀).card = 0 from ⟨(I₀ : Set V), hI₀, by rw [Set.ncard_coe_finset,
    hI₀card], fun D hD ↦ by_contra fun hn ↦ Nat.ne_of_gt (Finset.card_pos.mpr
      ⟨D, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hD, hn⟩⟩) h0⟩
  by_contra hbad0
  obtain ⟨D, hDmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad0)
  obtain ⟨hDdu, hDbad⟩ := Finset.mem_filter.mp hDmem
  have hD : D ∈ diamondUnits G := Set.mem_toFinset.mp hDdu
  obtain ⟨_, _, c, _, _, _, _, _, _, _, hDeq, _, _, _, _, _, _, hdomc, _, hNc, _, _, _, _⟩ :=
    diamondUnit_structure hcf hreg hD
  have hI₀D_one : ((I₀ : Set V) ∩ D).ncard = 1 := by
    have hne : ((I₀ : Set V) ∩ D).Nonempty := by_contra fun hem ↦ by
      have hdisj := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hem)
      have hle := (Finset.coe_insert c I₀ ▸
        isIndepSet_insert_of_disjoint hI₀ hdisj hNc).card_le_indepNum
      rw [Finset.card_insert_of_notMem (fun h ↦ Set.disjoint_left.mp hdisj h (hDeq ▸ by simp)),
        hI₀card] at hle; omega
    have := ncard_inter_diamond_le_two hcf hreg hI₀ hD; have := hne.ncard_pos (Set.toFinite _)
    have : ((I₀ : Set V) ∩ D).ncard ≠ 2 := fun h ↦ hDbad (Or.inl h); omega
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hI₀D_one
  have hu_mem : u ∈ (I₀ : Set V) ∩ D := hu_eq ▸ Set.mem_singleton u
  let I' : Finset V := insert c (I₀.erase u)
  have hdisj' : Disjoint (I₀.erase u : Set V) D := Set.disjoint_left.mpr fun x hx hxD ↦
    (Finset.mem_erase.mp hx).1 (Set.mem_singleton_iff.mp
      (hu_eq ▸ (⟨(Finset.mem_erase.mp hx).2, hxD⟩ : x ∈ (I₀ : Set V) ∩ D)))
  have hI' : G.IsIndepSet (I' : Set V) := Finset.coe_insert c (I₀.erase u) ▸
    isIndepSet_insert_of_disjoint (hI₀.mono (Finset.coe_subset.mpr (Finset.erase_subset u I₀)))
      hdisj' hNc
  have hI'card : I'.card = G.indepNum := by
    have := Finset.card_pos.mpr ⟨u, hu_mem.1⟩
    rw [Finset.card_insert_of_notMem (fun h ↦ Set.disjoint_left.mp hdisj' h (hDeq ▸ by simp)),
      Finset.card_erase_of_mem hu_mem.1, hI₀card]; omega
  have hsub_bad : badSets I' ⊂ badSets I₀ := (Finset.ssubset_iff_of_subset fun D' hD' ↦ by
    obtain ⟨hD'du, hD'not⟩ := Finset.mem_filter.mp hD'
    have hdisjDD' := unit_disjoint_of_ne (dia_u hD) (dia_u (Set.mem_toFinset.mp hD'du))
      (by rintro rfl; exact hD'not (Or.inr ⟨c, by simp [I'], hdomc⟩))
    refine Finset.mem_filter.mpr ⟨hD'du, fun hok ↦ hD'not <|
      good_dia_of_inter_eq (Set.ext fun x ↦ ?_) hok⟩
    simp only [I', Finset.coe_insert, Finset.coe_erase, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hx⟩ ↦ ⟨h.elim (fun hr ↦ absurd (hr ▸ hx) (Set.disjoint_left.mp hdisjDD'
      (hDeq ▸ by simp))) And.left, hx⟩, fun ⟨hxI, hx⟩ ↦ ⟨Or.inr ⟨hxI, fun h ↦
        Set.disjoint_left.mp hdisjDD' hu_mem.2 (h ▸ hx)⟩, hx⟩⟩).mpr
    ⟨D, hDmem, fun h ↦ (Finset.mem_filter.mp h).2 (Or.inr ⟨c, by simp [I'], hdomc⟩)⟩
  have := Finset.card_lt_card hsub_bad
  have := hI₀min I' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI', hI'card⟩); omega

private structure AltPath {V : Type*} (G : SimpleGraph V) (I : Set V) where
  len : ℕ
  tri : Fin (len + 1) → Set V
  tri_mem : ∀ i, tri i ∈ triangleUnits G
  tri_inj : Function.Injective tri
  start_missed : Disjoint I (tri 0)
  step_p : Fin len → V
  step_w : Fin len → V
  p_mem : ∀ j : Fin len, step_p j ∈ tri j.castSucc \ I
  w_mem : ∀ j : Fin len, step_w j ∈ I ∩ tri j.succ
  step_adj : ∀ j : Fin len, G.Adj (step_p j) (step_w j)

private def AltPath.extend {V : Type*} {G : SimpleGraph V} {I : Set V}
    (P : AltPath G I) {T' : Set V} (hT' : T' ∈ triangleUnits G) (hfresh : T' ∉ Set.range P.tri)
    {q w' : V} (hq : q ∈ P.tri (Fin.last P.len) \ I) (hw' : w' ∈ I ∩ T')
    (hadj : G.Adj q w') : AltPath G I where
  len := P.len + 1
  tri i := if h : i.val < P.len + 1 then P.tri ⟨i.val, h⟩ else T'
  tri_mem i := by by_cases h : i.val < P.len + 1 <;> simp [h, P.tri_mem, hT']
  tri_inj i₁ i₂ heq := by
    by_cases h1 : i₁.val < P.len + 1 <;> by_cases h2 : i₂.val < P.len + 1 <;>
      simp only [h1, h2, ↓reduceDIte] at heq
    exacts [Fin.ext (Fin.mk.inj (P.tri_inj heq)), absurd ⟨_, heq⟩ hfresh,
      absurd ⟨_, heq.symm⟩ hfresh, Fin.ext (by omega)]
  start_missed := by simpa [Nat.zero_lt_succ P.len] using P.start_missed
  step_p j := if h : j.val < P.len then P.step_p ⟨j.val, h⟩ else q
  step_w j := if h : j.val < P.len then P.step_w ⟨j.val, h⟩ else w'
  p_mem j := by
    have hlt : j.castSucc.val < P.len + 1 := by simp; omega
    simp only [hlt, ↓reduceDIte]; by_cases h : j.val < P.len
    · simpa [h] using P.p_mem ⟨j.val, h⟩
    · simp only [h, ↓reduceDIte]; exact (Fin.ext (by simp; omega) :
        (⟨j.castSucc.val, hlt⟩ : Fin (P.len + 1)) = Fin.last P.len) ▸ hq
  w_mem j := by
    by_cases h : j.val < P.len
    · simpa [h, show j.succ.val < P.len + 1 by simp; omega] using P.w_mem ⟨j.val, h⟩
    · simpa [h, show ¬ j.succ.val < P.len + 1 by simp; omega] using hw'
  step_adj j := by by_cases h : j.val < P.len <;> simp [h, P.step_adj, hadj]

private noncomputable def altPathSwapped {V : Type*} {G : SimpleGraph V} {I : Set V}
    (P : AltPath G I) : Set V := (I \ Set.range P.step_w) ∪ Set.range P.step_p

private lemma altPath_step_adj_eq_w {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {I : Set V} (P : AltPath G I) (j : Fin P.len) {v : V}
    (hv : v ∉ P.tri j.castSucc) (hadj : G.Adj (P.step_p j) v) : v = P.step_w j :=
  triUnit_ext_adj_unique hreg (P.tri_mem j.castSucc) (P.p_mem j).1 hv hadj
    (Set.disjoint_left.mp (tri_disjoint_of_ne (P.tri_mem j.succ) (P.tri_mem j.castSucc)
      (P.tri_inj.ne (by simp [Fin.ext_iff]))) (P.w_mem j).2) (P.step_adj j)

private lemma altPath_not_mem_tri_of_sdiff {V : Type*} {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) (P : AltPath G I) {x : V} (hxI : x ∈ I)
    (hxW : x ∉ Set.range P.step_w) (i : Fin (P.len + 1)) (hxT : x ∈ P.tri i) : False := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
  · exact Set.disjoint_left.mp P.start_missed hxI hxT
  · exact hxW ⟨k, (eq_of_mem_indep_tri hI (tri_isTri (P.tri_mem k.succ))
      ⟨hxI, hxT⟩ (P.w_mem k)).symm⟩

private lemma altPathSwapped_isIndepSet {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) {I : Set V} (hI : G.IsIndepSet I) (P : AltPath G I) :
    G.IsIndepSet (altPathSwapped P) := fun _ hx _ hy hxy hadj ↦ by
  rcases hx with ⟨hxI, hxW⟩ | ⟨j₁, rfl⟩ <;> rcases hy with ⟨hyI, hyW⟩ | ⟨j₂, rfl⟩
  · exact hI hxI hyI hxy hadj
  · exact hxW ⟨j₂, (altPath_step_adj_eq_w hreg P j₂
      (altPath_not_mem_tri_of_sdiff hI P hxI hxW j₂.castSucc) hadj.symm).symm⟩
  · exact hyW ⟨j₁, (altPath_step_adj_eq_w hreg P j₁
      (altPath_not_mem_tri_of_sdiff hI P hyI hyW j₁.castSucc) hadj).symm⟩
  · exact (P.p_mem j₂).2 (altPath_step_adj_eq_w hreg P j₁ (Set.disjoint_left.mp
      (tri_disjoint_of_ne (P.tri_mem j₂.castSucc) (P.tri_mem j₁.castSucc) (P.tri_inj.ne
        (Fin.castSucc_inj.ne.mpr fun h ↦ hxy (congrArg P.step_p h.symm))))
      (P.p_mem j₂).1) hadj ▸ (P.w_mem j₁).1)

private lemma altPathSwapped_good_and_missed {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {I : Set V} (hG : GoodMaxIndepSet G I)
    (P : AltPath G I) :
    GoodMaxIndepSet G (altPathSwapped P) ∧
      Disjoint (altPathSwapped P) (P.tri (Fin.last P.len)) ∧
      {T ∈ triangleUnits G | Disjoint (altPathSwapped P) T}.ncard =
        {T ∈ triangleUnits G | Disjoint I T}.ncard := by
  have hsubW : Set.range P.step_w ⊆ I := by rintro _ ⟨j, rfl⟩; exact (P.w_mem j).1
  have hinjW : Function.Injective P.step_w := fun j₁ j₂ heq ↦ Fin.succ_inj.mp (P.tri_inj
    (eq_unit_of_mem_both (tri_u (P.tri_mem j₁.succ)) (tri_u (P.tri_mem j₂.succ))
      (P.w_mem j₁).2 (heq ▸ (P.w_mem j₂).2)))
  have hinjP : Function.Injective P.step_p := fun j₁ j₂ heq ↦ Fin.castSucc_inj.mp (P.tri_inj
    (eq_unit_of_mem_both (tri_u (P.tri_mem j₁.castSucc)) (tri_u (P.tri_mem j₂.castSucc))
      (P.p_mem j₁).1 (heq ▸ (P.p_mem j₂).1)))
  have hcardW : (Set.range P.step_w).ncard = P.len :=
    (Set.ncard_range_of_injective hinjW).trans (Nat.card_fin _)
  have hcard_swap : (altPathSwapped P).ncard = G.indepNum := by
    have hdisjP : Disjoint (Set.range P.step_p) (I \ Set.range P.step_w) :=
      Set.disjoint_left.mpr fun _ ⟨j, hj⟩ ⟨hxI, _⟩ ↦ (P.p_mem j).2 (hj ▸ hxI)
    have := hG.2.1 ▸ hcardW ▸ Set.ncard_le_ncard hsubW (Set.toFinite _)
    rw [altPathSwapped, Set.ncard_union_eq hdisjP.symm (Set.toFinite _) (Set.toFinite _),
      Set.ncard_sdiff hsubW (Set.toFinite _), hcardW,
      (Set.ncard_range_of_injective hinjP).trans (Nat.card_fin _), hG.2.1]; omega
  have hinter_eq {U : Set V} (hU : U ∈ units G) (hne : ∀ i, P.tri i ≠ U) :
      altPathSwapped P ∩ U = I ∩ U := Set.ext fun x ↦ by
    simp only [altPathSwapped, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff, Set.mem_range]
    exact ⟨fun ⟨h, hxU⟩ ↦ ⟨h.elim And.left fun ⟨j, hj⟩ ↦ absurd (eq_unit_of_mem_both
      (tri_u (P.tri_mem j.castSucc)) hU (P.p_mem j).1 (hj ▸ hxU)) (hne j.castSucc), hxU⟩,
      fun ⟨hxI, hxU⟩ ↦ ⟨Or.inl ⟨hxI, fun ⟨j, hj⟩ ↦ hne j.succ (eq_unit_of_mem_both
        (tri_u (P.tri_mem j.succ)) hU (P.w_mem j).2 (hj ▸ hxU))⟩, hxU⟩⟩
  have hgood : GoodMaxIndepSet G (altPathSwapped P) := ⟨altPathSwapped_isIndepSet hreg hG.1 P,
    hcard_swap, fun D hD ↦ good_dia_of_inter_eq (hinter_eq (dia_u hD) fun i h ↦
      Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits G) (h ▸ P.tri_mem i) hD)
      (hG.2.2 D hD)⟩
  have hdisj_last : Disjoint (altPathSwapped P) (P.tri (Fin.last P.len)) :=
    Set.disjoint_left.mpr fun v hv hvL ↦ hv.elim
      (fun ⟨hvI, hvW⟩ ↦ altPath_not_mem_tri_of_sdiff hG.1 P hvI hvW (Fin.last P.len) hvL)
      (fun ⟨j, hj⟩ ↦ Set.disjoint_left.mp (tri_disjoint_of_ne (P.tri_mem j.castSucc)
        (P.tri_mem (Fin.last P.len)) (P.tri_inj.ne (Fin.ne_of_lt (Fin.castSucc_lt_last j))))
        (P.p_mem j).1 (hj ▸ hvL))
  refine ⟨hgood, hdisj_last, ?_⟩
  by_cases h0 : P.len = 0
  · have : IsEmpty (Fin P.len) := ⟨fun j ↦ absurd j.isLt (by omega)⟩
    simp [altPathSwapped, Set.range_eq_empty]
  · have hmissed_eq : {T ∈ triangleUnits G | Disjoint (altPathSwapped P) T} =
        insert (P.tri (Fin.last P.len)) ({T ∈ triangleUnits G | Disjoint I T} \ {P.tri 0}) := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨hT, hdisj⟩ ↦ (em (T = P.tri (Fin.last P.len))).imp_right fun hlast ↦ ?_,
        fun h ↦ h.elim (fun h ↦ h ▸ ⟨P.tri_mem _, hdisj_last⟩) fun ⟨⟨hT, hdisj⟩, hne0⟩ ↦
          ⟨hT, Set.disjoint_left.mpr fun _ hx hxT ↦ hx.elim (fun h ↦ Set.disjoint_left.mp hdisj
            h.1 hxT) fun ⟨j, hj⟩ ↦ by
            have heq := eq_unit_of_mem_both (tri_u (P.tri_mem j.castSucc)) (tri_u hT)
              (P.p_mem j).1 (hj ▸ hxT)
            rcases Fin.eq_zero_or_eq_succ j.castSucc with hj0 | ⟨k, hk⟩
            · exact hne0 (heq.symm.trans (congrArg P.tri hj0))
            · have hw := P.w_mem k; rw [← hk, heq] at hw
              exact Set.disjoint_left.mp hdisj hw.1 hw.2⟩⟩
      by_cases hr : ∃ i, P.tri i = T
      · obtain ⟨i, rfl⟩ := hr
        have hi : i.val < P.len :=
          by_contra fun _ ↦ hlast (congrArg P.tri (Fin.ext (by have := i.isLt; simp; omega)))
        exact absurd (Set.disjoint_left.mp hdisj (Or.inr ⟨⟨i.val, hi⟩, rfl⟩)
          (P.p_mem ⟨i.val, hi⟩).1) False.elim
      · push Not at hr; refine ⟨⟨hT, ?_⟩, fun h ↦ hr 0 h.symm⟩
        rwa [Set.disjoint_iff_inter_eq_empty, hinter_eq (tri_u hT) hr,
          ← Set.disjoint_iff_inter_eq_empty] at hdisj
    have hnot_last : P.tri (Fin.last P.len) ∉
        {T ∈ triangleUnits G | Disjoint I T} \ {P.tri 0} := fun h ↦ by
      let k : Fin P.len := ⟨P.len - 1, Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one⟩
      have hw := (Fin.ext (by simp [k]; omega) : k.succ = Fin.last P.len) ▸ P.w_mem k
      exact Set.disjoint_left.mp h.1.2 hw.1 hw.2
    have h0_mem : P.tri 0 ∈ {T ∈ triangleUnits G | Disjoint I T} := ⟨P.tri_mem 0, P.start_missed⟩
    have := Set.Nonempty.ncard_pos (Set.toFinite _) ⟨P.tri 0, h0_mem⟩
    rw [hmissed_eq, Set.ncard_insert_of_notMem hnot_last (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem h0_mem]; omega

private lemma exists_adj_of_missed_last {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) {I : Set V} (hG : GoodMaxIndepSet G I)
    (P : AltPath G I) {q : V} (hq : q ∈ P.tri (Fin.last P.len)) :
    ∃ u ∈ altPathSwapped P, u ∉ P.tri (Fin.last P.len) ∧ G.Adj q u := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hGP, hdisj_last, _⟩ := altPathSwapped_good_and_missed hreg hG P
  by_contra hnone; push Not at hnone
  let Pf := (Set.toFinite (altPathSwapped P)).toFinset
  have hS_indep : G.IsIndepSet ((insert q Pf : Finset V) : Set V) := fun x hx y hy hxy hadj ↦ by
    rw [Finset.coe_insert, Set.Finite.coe_toFinset] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    exacts [hxy rfl, hnone y hy (Set.disjoint_left.mp hdisj_last hy) hadj,
      hnone x hx (Set.disjoint_left.mp hdisj_last hx) hadj.symm, hGP.1 hx hy hxy hadj]
  have hle := hS_indep.card_le_indepNum
  rw [Finset.card_insert_of_notMem ((Set.Finite.mem_toFinset _).not.mpr
    (Set.disjoint_left.mp hdisj_last.symm hq)), ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset, hGP.2.1] at hle; omega

private lemma not_adj_diamond_of_min_missCount {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {I : Set V} (hG : GoodMaxIndepSet G I)
    (hmin : ∀ J : Set V, GoodMaxIndepSet G J →
      {T ∈ triangleUnits G | Disjoint I T}.ncard ≤
        {T ∈ triangleUnits G | Disjoint J T}.ncard)
    (P : AltPath G I) {q : V} (hq : q ∈ P.tri (Fin.last P.len))
    {D : Set V} (hD : D ∈ diamondUnits G) {u : V} (hu : u ∈ altPathSwapped P ∩ D) :
    ¬ G.Adj q u := by
  intro hqu; obtain ⟨huP, huD⟩ := hu
  obtain ⟨hGP, hdisj_last, hmissed_eq⟩ := altPathSwapped_good_and_missed hreg hG P
  have hq_notP : q ∉ altPathSwapped P := Set.disjoint_left.mp hdisj_last.symm hq
  have hT_last := P.tri_mem (Fin.last P.len)
  obtain ⟨a, b, c, d, hab, _, _, _, _, _, hDeq, nab, _, _, _, _, _,
    hdomc, hdomd, hNc, hNd, _, _, _⟩ := diamondUnit_structure hcf hreg hD
  have hq_notD : q ∉ D := Set.disjoint_left.mp (disjoint_tri_dia hT_last hD) hq
  have hu_nondom : u = a ∨ u = b := by
    rw [hDeq] at huD; rcases huD with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl, absurd (hNc hqu.symm) hq_notD, absurd (hNd hqu.symm) hq_notD]
  have hcard2 : (altPathSwapped P ∩ D).ncard = 2 :=
    (hGP.2.2 D hD).elim id fun ⟨c', hc'P, hd⟩ ↦ by
      have heq : u = c' := by_contra fun hne ↦
        hGP.1 hc'P huP (fun h ↦ hne h.symm) ((isDominatingInUnit_iff.mp hd).2 u huD hne)
      rw [← heq] at hd
      rcases hu_nondom with rfl | rfl
      · exact absurd ((isDominatingInUnit_iff.mp hd).2 b (hDeq ▸ by simp) hab.symm) nab
      · exact absurd ((isDominatingInUnit_iff.mp hd).2 a (hDeq ▸ by simp) hab).symm nab
  obtain ⟨hc_not, _, heq_ab⟩ :=
    inter_diamond_eq_nondom_of_ncard_eq_two hGP.1 hab hDeq hdomc hdomd hcard2
  let I'' : Set V := insert c (insert q (altPathSwapped P \ {a, b}))
  have hI''_indep : G.IsIndepSet I'' := fun _ hx _ hy hxy hadj ↦ by
    have hq_uniq {v} (hvP : v ∈ altPathSwapped P) (hqv : G.Adj q v) : v = u :=
      triUnit_ext_adj_unique hreg hT_last hq (Set.disjoint_left.mp hdisj_last hvP) hqv
        (Set.disjoint_left.mp hdisj_last huP) hqu
    rcases hx with rfl | rfl | ⟨hxP, hxab⟩ <;> rcases hy with rfl | rfl | ⟨hyP, hyab⟩ <;> first
      | exact hxy rfl | exact hq_notD (hNc hadj) | exact hq_notD (hNc hadj.symm)
      | exact hyab (heq_ab ▸ ⟨hyP, hNc hadj⟩) | exact hxab (heq_ab ▸ ⟨hxP, hNc hadj.symm⟩)
      | exact hyab (hq_uniq hyP hadj ▸ hu_nondom.elim (by simp [·]) (by simp [·]))
      | exact hxab (hq_uniq hxP hadj.symm ▸ hu_nondom.elim (by simp [·]) (by simp [·]))
      | exact hGP.1 hxP hyP hxy hadj
  have hI''_card : I''.ncard = G.indepNum := by
    have hab_sub : ({a, b} : Set V) ⊆ altPathSwapped P := fun _ hx ↦
      (heq_ab.symm ▸ hx : _ ∈ altPathSwapped P ∩ D).1
    have h2 : 2 ≤ G.indepNum :=
      hGP.2.1 ▸ (Set.ncard_le_ncard hab_sub (Set.toFinite _)).trans_eq' (Set.ncard_pair hab)
    have hc_not' : c ∉ insert q (altPathSwapped P \ {a, b}) := fun h ↦
      h.elim (fun hr ↦ hq_notD (hr ▸ hDeq ▸ by simp)) (fun ⟨hcP, _⟩ ↦ hc_not hcP)
    rw [Set.ncard_insert_of_notMem hc_not' (Set.toFinite _),
      Set.ncard_insert_of_notMem (fun h ↦ hq_notP h.1 : q ∉ altPathSwapped P \ {a, b})
        (Set.toFinite _), Set.ncard_sdiff hab_sub (Set.toFinite _), hGP.2.1,
      Set.ncard_pair hab]; omega
  have habD : ({a, b} : Set V) ⊆ D := fun _ hx ↦ hDeq ▸ by rcases hx with rfl | rfl <;> simp
  have hI''_good : GoodMaxIndepSet G I'' := ⟨hI''_indep, hI''_card, fun D' hD' ↦ by
    by_cases hDD' : D' = D; · exact hDD' ▸ Or.inr ⟨c, Set.mem_insert _ _, hdomc⟩
    have hdisjD' := unit_disjoint_of_ne (dia_u hD) (dia_u hD') (Ne.symm hDD')
    refine good_dia_of_inter_eq (Set.ext fun x ↦ ?_) (hGP.2.2 D' hD')
    simp only [I'', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, hxD'⟩ ↦ ⟨hx.elim (fun r ↦ absurd (r ▸ hxD') (Set.disjoint_left.mp hdisjD'
      (hDeq ▸ by simp))) (fun h ↦ h.elim (fun r ↦ absurd (r ▸ hxD') (Set.disjoint_left.mp
      (disjoint_tri_dia hT_last hD') hq)) And.left), hxD'⟩, fun ⟨hxP, hxD'⟩ ↦
      ⟨Or.inr (Or.inr ⟨hxP, fun h ↦ Set.disjoint_left.mp hdisjD' (habD h) hxD'⟩), hxD'⟩⟩⟩
  have hss_missed : {T ∈ triangleUnits G | Disjoint I'' T} ⊂
      {T ∈ triangleUnits G | Disjoint (altPathSwapped P) T} :=
    ⟨fun T ⟨hT, hd⟩ ↦ ⟨hT, Set.disjoint_left.mpr fun _ hxP hxT ↦ Set.disjoint_left.mp hd
      (Or.inr (Or.inr ⟨hxP, fun h ↦ Set.disjoint_left.mp (disjoint_tri_dia hT hD) hxT
        (habD h)⟩)) hxT⟩, fun h ↦ Set.disjoint_left.mp (h ⟨hT_last, hdisj_last⟩).2
      (Or.inr (Or.inl rfl)) hq⟩
  have := (Set.ncard_lt_ncard hss_missed (Set.toFinite _)).trans_eq hmissed_eq
  have := hmin I'' hI''_good; omega

/-- Sharp repair of `lem:independent set-2` (`revised.tex:970-973`) strengthened to maximum
independent sets: every connected claw-free cubic graph `G ≇ K₄` has a maximum independent set
that meets every triangle of `G`. -/
theorem exists_max_isIndepSet_hitting_every_triangle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ∃ I : Set V, G.IsIndepSet I ∧ I.ncard = G.indepNum ∧
      ∀ T : Set V, IsTriangleIn G T → (I ∩ T).Nonempty := by
  classical
  let missCount (J : Finset V) : ℕ :=
    ((triangleUnits G).toFinset.filter fun T ↦ Disjoint (J : Set V) T).card
  obtain ⟨If, hIfmem, hIfmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun I : Finset V ↦ GoodMaxIndepSet G (I : Set V)) missCount
    (let ⟨I, hI⟩ := exists_goodMaxIndepSet hcf hreg; ⟨(Set.toFinite I).toFinset,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hI⟩⟩)
  let I : Set V := (If : Set V); have hG : GoodMaxIndepSet G I := (Finset.mem_filter.mp hIfmem).2
  have hmin (J : Set V) (hJ : GoodMaxIndepSet G J) :
      {T ∈ triangleUnits G | Disjoint I T}.ncard ≤
        {T ∈ triangleUnits G | Disjoint J T}.ncard := by
    have hmc (K : Finset V) :
        missCount K = {T ∈ triangleUnits G | Disjoint (K : Set V) T}.ncard := by
      dsimp only [missCount]; rw [← Set.ncard_coe_finset]; congr 1; ext; simp
    let Jf := (Set.toFinite J).toFinset; have hJf : (Jf : Set V) = J := Set.Finite.coe_toFinset _
    simpa [hmc, hJf] using hIfmin Jf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hJf]⟩)
  have hr0 : ∀ T ∈ triangleUnits G, ¬ Disjoint I T := by
    by_contra hnot; push Not at hnot
    let R : Set (Set V) := {T ∈ triangleUnits G | Disjoint I T}
    let Reachable : Set (Set V) :=
      {T ∈ triangleUnits G | ∃ P : AltPath G I, P.tri (Fin.last P.len) = T}
    let K : Set (Set V) := Reachable \ R
    let Src : Set V := {q : V | ∃ T ∈ Reachable, q ∈ T \ I}
    let Tgt : Set V := {u : V | u ∈ I ∧ unitOf G u ∈ K}
    have hstep_q : ∀ q ∈ Src, ∃ u ∈ Tgt, u ∉ unitOf G q ∧ G.Adj q u := by
      rintro q ⟨T, ⟨hT, P, hPlast⟩, hqT, hqI⟩
      obtain ⟨u, huP, hu_notT, hqu⟩ := exists_adj_of_missed_last hreg hG P (hPlast ▸ hqT)
      have hTu : unitOf G u ∈ triangleUnits G :=
        ((mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp
          (unitOf_mem_units G u)).resolve_right fun hdu ↦ not_adj_diamond_of_min_missCount hcf
            hreg hG hmin P (hPlast ▸ hqT) hdu ⟨huP, mem_unitOf_self G u⟩ hqu
      have hu_IW : u ∈ I \ Set.range P.step_w := huP.elim id fun ⟨j, hj⟩ ↦ False.elim <| by
        subst hj; exact hqI ((altPath_step_adj_eq_w hreg P j (Set.disjoint_left.mp
          (tri_disjoint_of_ne hT (P.tri_mem j.castSucc) (hPlast ▸ P.tri_inj.ne
            (Fin.ne_of_lt (Fin.castSucc_lt_last j))).symm) hqT) hqu.symm) ▸ (P.w_mem j).1)
      have hfresh : unitOf G u ∉ Set.range P.tri := fun ⟨i, hi⟩ ↦
        altPath_not_mem_tri_of_sdiff hG.1 P hu_IW.1 hu_IW.2 i (hi ▸ mem_unitOf_self G u)
      exact ⟨u, ⟨hu_IW.1, ⟨hTu, P.extend hTu hfresh ⟨hPlast ▸ hqT, hqI⟩
          ⟨hu_IW.1, mem_unitOf_self G u⟩ hqu, by simp [AltPath.extend]⟩,
        fun ⟨_, hd⟩ ↦ Set.disjoint_left.mp hd hu_IW.1 (mem_unitOf_self G u)⟩,
        (unitOf_eq_of_mem (tri_u hT) hqT) ▸ hPlast ▸ hu_notT, hqu⟩
    let f (q : V) : V := if hq : q ∈ Src then Classical.choose (hstep_q q hq) else q
    have hf_spec {q} (hq : q ∈ Src) : f q ∈ Tgt ∧ f q ∉ unitOf G q ∧ G.Adj q (f q) := by
      simpa [f, hq] using Classical.choose_spec (hstep_q _ hq)
    have hf_inj : Set.InjOn f Src := fun q₁ hq₁ q₂ hq₂ heq ↦ by
      obtain ⟨hT1, hnot1, hadj1⟩ := hf_spec hq₁; obtain ⟨_, hnot2, hadj2⟩ := hf_spec hq₂
      have hnu {q} (hnq : f q ∉ unitOf G q) (hfq : f q = f q₁) : q ∉ unitOf G (f q₁) := fun hm ↦
        hnq (eq_unit_of_mem_both (unitOf_mem_units G _) (unitOf_mem_units G _)
          (mem_unitOf_self G _) hm ▸ hfq ▸ mem_unitOf_self G _)
      exact triUnit_ext_adj_unique hreg hT1.2.1.1 (mem_unitOf_self G _)
        (hnu hnot1 rfl) hadj1.symm (hnu hnot2 heq.symm) (heq ▸ hadj2.symm)
    have hcard_le :=
      Set.ncard_le_ncard_of_injOn f (fun _ hq ↦ (hf_spec hq).1) hf_inj (Set.toFinite _)
    let ReachFin := Reachable.toFinset; let RFin := R.toFinset; let KFin := K.toFinset
    have hdisjRK : Disjoint RFin KFin := Finset.disjoint_left.mpr fun _ hTR hTK ↦
      (Set.mem_toFinset.mp hTK).2 (Set.mem_toFinset.mp hTR)
    have hReach_eq : ReachFin = RFin ∪ KFin := Finset.ext fun T ↦ by
      simp only [ReachFin, RFin, KFin, Finset.mem_union, Set.mem_toFinset, K]
      exact ⟨fun h ↦ if hr : T ∈ R then Or.inl hr else Or.inr ⟨h, hr⟩,
        fun h ↦ h.elim (fun ⟨hT, hd⟩ ↦ ⟨hT, ⟨0, fun _ ↦ T, fun _ ↦ hT,
          fun _ _ _ ↦ Fin.ext (by omega), hd, Fin.elim0, Fin.elim0,
          fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩, rfl⟩) And.left⟩
    have hK1 {T'} (hTK : T' ∈ K) : (I ∩ T').ncard = 1 :=
      ncard_inter_eq_one_of_isIndepSet_isTriangleIn hG.1 (tri_isTri hTK.1.1)
        (Set.not_disjoint_iff_nonempty_inter.mp fun hd ↦ hTK.2 ⟨hTK.1.1, hd⟩)
    have hSrc_card : Src.ncard = 3 * RFin.card + 2 * KFin.card := by
      have hinter {T} (hT : T ∈ ReachFin) : Src ∩ T = T \ I := Set.ext fun x ↦
        ⟨fun ⟨⟨_, hT', hxT', hxI⟩, hxT⟩ ↦ ⟨eq_unit_of_mem_both (tri_u hT'.1)
          (tri_u (Set.mem_toFinset.mp hT).1) hxT' hxT ▸ hxT', hxI⟩,
          fun hx ↦ ⟨⟨T, Set.mem_toFinset.mp hT, hx⟩, hx.1⟩⟩
      rw [sum_ncard_inter_eq_of_partition (S := Src) (PU := ReachFin) (fun _ hT _ hW hTW ↦
          tri_disjoint_of_ne (Set.mem_toFinset.mp hT).1 (Set.mem_toFinset.mp hW).1 hTW)
          fun _ ⟨T, hT, hq⟩ ↦ ⟨T, Set.mem_toFinset.mpr hT, hq.1⟩,
        hReach_eq, Finset.sum_union hdisjRK, Finset.sum_eq_card_nsmul fun T hT ↦ by
          have hTR := Set.mem_toFinset.mp hT
          rw [hinter (hReach_eq ▸ Finset.mem_union_left _ hT), Disjoint.sdiff_eq_left hTR.2.symm,
            (isTriangleIn_iff.mp (tri_isTri hTR.1)).1],
        Finset.sum_eq_card_nsmul fun T hT ↦ by
          have hTK := Set.mem_toFinset.mp hT
          rw [hinter (hReach_eq ▸ Finset.mem_union_right _ hT)]
          exact ncard_sdiff_tri (tri_isTri hTK.1.1) (hK1 hTK), smul_eq_mul, smul_eq_mul]; ring
    have hTgt_card : Tgt.ncard = KFin.card := by
      rw [sum_ncard_inter_eq_of_partition (S := Tgt) (PU := KFin) (fun _ hT _ hW hTW ↦
          tri_disjoint_of_ne (Set.mem_toFinset.mp hT).1.1 (Set.mem_toFinset.mp hW).1.1 hTW)
          fun u ⟨_, huK⟩ ↦ ⟨unitOf G u, Set.mem_toFinset.mpr huK, mem_unitOf_self G u⟩,
        Finset.sum_eq_card_nsmul fun T' hT' ↦ by
          have hTK := Set.mem_toFinset.mp hT'
          rw [show Tgt ∩ T' = I ∩ T' from Set.ext fun u ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩,
            fun ⟨huI, huT'⟩ ↦ ⟨⟨huI, unitOf_eq_of_mem (tri_u hTK.1.1) huT' ▸ hTK⟩, huT'⟩⟩]
          exact hK1 hTK, smul_eq_mul, mul_one]
    have hRpos : 0 < RFin.card :=
      Finset.card_pos.mpr (let ⟨T, hT⟩ := hnot; ⟨T, Set.mem_toFinset.mpr hT⟩); omega
  refine ⟨I, hG.1, hG.2.1, fun T hT ↦ ?_⟩
  obtain ⟨v, hvT⟩ := Set.nonempty_of_ncard_ne_zero (by rw [(isTriangleIn_iff.mp hT).1]; omega)
  rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp
      (unitOf_mem_units G v) with hTU | hDU
  · exact (tri_eq_unitOf_of_mem hT hvT hTU) ▸ Set.not_disjoint_iff_nonempty_inter.mp (hr0 _ hTU)
  · exact goodMaxIndepSet_hits_diamond_triangles hcf hreg hG hDU T hT
      (triangle_subset_unitOf hT hvT)

/-- **Sharp repair of `lem:independent set-2` (`revised.tex:970-973`)**: every connected,
claw-free cubic graph `G ≇ K₄` has an independent set meeting every triangle of `G`. -/
theorem lem_independent_set_2 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ∃ I : Set V, G.IsIndepSet I ∧ ∀ T : Set V, IsTriangleIn G T → (I ∩ T).Nonempty :=
  let ⟨I, hI, _, hhit⟩ := exists_max_isIndepSet_hitting_every_triangle hconn hcf hreg hne
  ⟨I, hI, hhit⟩

/-- Strengthened sharp repair of `lem:independent set` (`revised.tex:981-984`): every connected,
claw-free cubic graph `G ≇ K₄` admits a minimum vertex cover `P` (`|P| = β(G)`) that meets every
triangle of `G` in exactly `2` vertices. -/
theorem exists_min_isVertexCover_meeting_every_triangle_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ∃ P : Set V, G.IsVertexCover P ∧ P.ncard = G.vertexCoverNum.toNat ∧
      ∀ T : Set V, IsTriangleIn G T → (P ∩ T).ncard = 2 := by
  obtain ⟨I, hI, hIcard, hhit⟩ := exists_max_isIndepSet_hitting_every_triangle hconn hcf hreg hne
  refine ⟨Iᶜ, isVertexCover_compl.mpr hI, ?_, fun T hT ↦ ?_⟩
  · have := G.indepNum_add_vertexCoverNum
    rw [Set.ncard_compl, Nat.card_eq_fintype_card, hIcard]; omega
  · rw [Set.inter_comm, ← Set.sdiff_eq]
    exact ncard_sdiff_tri hT (ncard_inter_eq_one_of_isIndepSet_isTriangleIn hI hT (hhit T hT))

/-- **Sharp repair of `lem:independent set` (`revised.tex:981-984`)**: every connected,
claw-free cubic graph `G ≇ K₄` has a vertex cover meeting every triangle of `G` in `2` vertices.
-/
theorem lem_independent_set {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ∃ P : Set V, G.IsVertexCover P ∧ ∀ T : Set V, IsTriangleIn G T → (P ∩ T).ncard = 2 :=
  let ⟨P, hP, _, htwo⟩ := exists_min_isVertexCover_meeting_every_triangle_two hconn hcf hreg hne
  ⟨P, hP, htwo⟩

end TriangleHittingSets

/-! ### 6. `(3, 1)`-Spreading Upper Bound and Sharpness (`prp:s31`) -/

section PrpS31

private lemma adj_mem_spreadingClosure_three_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {P : Set V} (hvc : G.IsVertexCover P)
    {S : Set V} (hPS : P ⊆ S) {x y : V} (hx : x ∈ spreadingClosure G 3 1 S)
    (hdeg : (G.neighborSet x \ spreadingClosure G 3 1 S).ncard ≤ 1) (hadj : G.Adj x y) :
    y ∈ spreadingClosure G 3 1 S := by
  by_contra hyC
  have hyP : y ∉ P := fun h ↦ hyC (subset_spreadingClosure G 3 1 S (hPS h))
  have hp : (3 : ℕ∞) ≤ (G.neighborSet y ∩ spreadingClosure G 3 1 S).encard := by
    rw [Set.inter_eq_left.mpr fun _ hz ↦
        subset_spreadingClosure G 3 1 S (hPS ((hvc hz).elim (absurd · hyP) id)),
      encard_neighborSet_of_isRegularOfDegree hreg y]; rfl
  have hq : (G.neighborSet x \ spreadingClosure G 3 1 S).encard ≤ (1 : ℕ∞) := by
    rw [← (Set.toFinite (G.neighborSet x \ spreadingClosure G 3 1 S)).cast_ncard_eq]
    exact Nat.cast_le.mpr hdeg
  exact hyC (mem_spreadingClosure_of_step hp ⟨x, ⟨hadj.symm, hx⟩, hq⟩)

private lemma step_closure_of_triple {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {P S : Set V}
    (hvc : G.IsVertexCover P) (hPS : P ⊆ S) {x p₁ p₂ u : V}
    (hxC : x ∈ spreadingClosure G 3 1 S) (hp₁ : p₁ ∈ spreadingClosure G 3 1 S)
    (huC : u ∈ spreadingClosure G 3 1 S) (hNx : G.neighborSet x = {p₁, p₂, u})
    (hxp₂ : G.Adj x p₂) : p₂ ∈ spreadingClosure G 3 1 S :=
  adj_mem_spreadingClosure_three_one hreg hvc hPS hxC
    ((Set.ncard_le_ncard (s := G.neighborSet x \ spreadingClosure G 3 1 S) (t := {p₂})
      (fun _ ⟨hyN, hyC⟩ ↦ by
        rw [hNx] at hyN; rcases hyN with rfl | rfl | rfl
        exacts [absurd hp₁ hyC, rfl, absurd huC hyC])
      (Set.toFinite _)).trans (Set.ncard_singleton p₂).le) hxp₂

private lemma mem_or_mem_of_tri_two {V : Type*} {G : SimpleGraph V} {P T : Set V}
    (hPtri : ∀ T : Set V, IsTriangleIn G T → (P ∩ T).ncard = 2) (hT : IsTriangleIn G T)
    {w y z : V} (hTeq : T = {w, y, z}) : y ∈ P ∨ z ∈ P := by_contra fun hnone ↦ by
  push Not at hnone
  have hle := (Set.ncard_le_ncard (s := P ∩ T) (t := {w}) (fun _ ⟨hxP, hxT⟩ ↦ by
    rw [hTeq] at hxT; rcases hxT with rfl | rfl | rfl
    exacts [rfl, absurd hxP hnone.1, absurd hxP hnone.2])
    (Set.finite_singleton w)).trans (Set.ncard_singleton w).le
  have := hPtri T hT; omega

private lemma diamond_nondom_mem_closure {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {P S : Set V}
    (hvc : G.IsVertexCover P) (hPS : P ⊆ S) {a b c d : V} (hab : a ≠ b) (had : a ≠ d)
    (hbd : b ≠ d) (gac : G.Adj a c) (gbc : G.Adj b c) (gcd : G.Adj c d)
    (hcC : c ∈ spreadingClosure G 3 1 S) (hdC : d ∈ spreadingClosure G 3 1 S)
    (habC : a ∈ spreadingClosure G 3 1 S ∨ b ∈ spreadingClosure G 3 1 S) :
    a ∈ spreadingClosure G 3 1 S ∧ b ∈ spreadingClosure G 3 1 S :=
  habC.elim
    (fun ha ↦ ⟨ha, step_closure_of_triple hreg hvc hPS hcC ha hdC
      (neighborSet_eq_triple hreg hab had hbd gac.symm gbc.symm gcd) gbc.symm⟩)
    (fun hb ↦ ⟨step_closure_of_triple hreg hvc hPS hcC hb hdC
      (neighborSet_eq_triple hreg hab.symm hbd had gbc.symm gac.symm gcd) gac.symm, hb⟩)

private lemma diamond_other_dom_mem_closure {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {P S : Set V}
    (hvc : G.IsVertexCover P) (hPtri : ∀ T : Set V, IsTriangleIn G T → (P ∩ T).ncard = 2)
    (hPS : P ⊆ S) {a b c d u w : V} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (huc : u ≠ c) (hud : u ≠ d) (gac : G.Adj a c) (gad : G.Adj a d)
    (gbc : G.Adj b c) (gbd : G.Adj b d) (gcd : G.Adj c d)
    (huC : u ∈ spreadingClosure G 3 1 S) (hw_ab : w = a ∨ w = b)
    (hwC : w ∈ spreadingClosure G 3 1 S) (huw : G.Adj u w) (hcP : c ∈ P) (hdP : d ∉ P) :
    a ∈ spreadingClosure G 3 1 S ∧ b ∈ spreadingClosure G 3 1 S ∧
      d ∈ spreadingClosure G 3 1 S := by
  have hPC : P ⊆ spreadingClosure G 3 1 S := hPS.trans (subset_spreadingClosure G 3 1 S)
  have dom_mem {x} (hxc : x ≠ c) (hxd : x ≠ d) (gxc : G.Adj x c) (gxd : G.Adj x d) : x ∈ P :=
    (mem_or_mem_of_tri_two hPtri (isTriangleIn_iff_exists_three.mpr
      ⟨c, x, d, hxc.symm, hcd, hxd, rfl, gxc.symm, gcd, gxd⟩) rfl).resolve_right hdP
  refine ⟨hPC (dom_mem hac had gac gad), hPC (dom_mem hbc hbd gbc gbd), ?_⟩
  rcases hw_ab with rfl | rfl
  · exact step_closure_of_triple hreg hvc hPS hwC (hPC hcP) huC
      (neighborSet_eq_triple hreg hcd huc.symm hud.symm gac gad huw.symm) gad
  · exact step_closure_of_triple hreg hvc hPS hwC (hPC hcP) huC
      (neighborSet_eq_triple hreg hcd huc.symm hud.symm gbc gbd huw.symm) gbd

private lemma unit_subset_spreadingClosure_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) {P : Set V} (hvc : G.IsVertexCover P)
    (hPtri : ∀ T : Set V, IsTriangleIn G T → (P ∩ T).ncard = 2) {S : Set V} (hPS : P ⊆ S)
    {W : Set V} (hW : W ∈ units G) {u w : V} (huC : u ∈ spreadingClosure G 3 1 S)
    (huW : u ∉ W) (hwW : w ∈ W) (hwC : w ∈ spreadingClosure G 3 1 S) (huw : G.Adj u w) :
    W ⊆ spreadingClosure G 3 1 S := by
  have hPC : P ⊆ spreadingClosure G 3 1 S := hPS.trans (subset_spreadingClosure G 3 1 S)
  rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hW with hTW | hDW
  · obtain ⟨y, z, hyz, _, _, hWeq, gwy, gwz, _⟩ :=
      exists_other_two_in_triangle (tri_isTri hTW) hwW
    have hyu : y ≠ u := fun h ↦ huW (hWeq ▸ h ▸ by simp)
    have hzu : z ≠ u := fun h ↦ huW (hWeq ▸ h ▸ by simp)
    have ⟨hyC, hzC⟩ : y ∈ spreadingClosure G 3 1 S ∧ z ∈ spreadingClosure G 3 1 S :=
      (mem_or_mem_of_tri_two hPtri (tri_isTri hTW) hWeq).elim
        (fun hyP ↦ ⟨hPC hyP, step_closure_of_triple hreg hvc hPS hwC (hPC hyP) huC
          (neighborSet_eq_triple hreg hyz hyu hzu gwy gwz huw.symm) gwz⟩)
        (fun hzP ↦ ⟨step_closure_of_triple hreg hvc hPS hwC (hPC hzP) huC
          (neighborSet_eq_triple hreg hyz.symm hzu hyu gwz gwy huw.symm) gwy, hPC hzP⟩)
    intro v hv; rw [hWeq] at hv; rcases hv with rfl | rfl | rfl <;> assumption
  · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hWeq, _, gac, gad, gbc, gbd, gcd,
      _, _, hNc, hNd, _, _, _⟩ := diamondUnit_structure hcf hreg hDW
    have hw_ab : w = a ∨ w = b := by
      rw [hWeq] at hwW; rcases hwW with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl, absurd (hNc huw.symm) huW, absurd (hNd huw.symm) huW]
    have huc : u ≠ c := fun h ↦ huW (hWeq ▸ h ▸ by simp)
    have hud : u ≠ d := fun h ↦ huW (hWeq ▸ h ▸ by simp)
    have ⟨haC, hbC, hcC, hdC⟩ : a ∈ spreadingClosure G 3 1 S ∧ b ∈ spreadingClosure G 3 1 S ∧
        c ∈ spreadingClosure G 3 1 S ∧ d ∈ spreadingClosure G 3 1 S := by
      by_cases hcP : c ∈ P <;> by_cases hdP : d ∈ P
      · have habC := diamond_nondom_mem_closure hreg hvc hPS hab had hbd gac gbc gcd (hPC hcP)
          (hPC hdP) (hw_ab.elim (fun h ↦ Or.inl (h ▸ hwC)) (fun h ↦ Or.inr (h ▸ hwC)))
        exact ⟨habC.1, habC.2, hPC hcP, hPC hdP⟩
      · obtain ⟨haC, hbC, hdC⟩ := diamond_other_dom_mem_closure hreg hvc hPtri hPS hac had hbc hbd
          hcd huc hud gac gad gbc gbd gcd huC hw_ab hwC huw hcP hdP
        exact ⟨haC, hbC, hPC hcP, hdC⟩
      · obtain ⟨haC, hbC, hcC⟩ := diamond_other_dom_mem_closure hreg hvc hPtri hPS had hac hbd hbc
          hcd.symm hud huc gad gac gbd gbc gcd.symm huC hw_ab hwC huw hdP hcP
        exact ⟨haC, hbC, hcC, hPC hdP⟩
      · exact absurd (mem_or_mem_of_tri_two hPtri (isTriangleIn_iff_exists_three.mpr
          ⟨a, c, d, hac, had, hcd, rfl, gac, gad, gcd⟩) rfl) (not_or.mpr ⟨hcP, hdP⟩)
    intro x hx; rw [hWeq] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- **Proposition (`prp:s31`)**: for every finite connected claw-free cubic graph `G` (including
`K₄`), `σ_{(3, 1)}(G) ≤ β(G) + 1`. -/
theorem prp_s31 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) :
    spreadingNumber G 3 1 ≤ G.vertexCoverNum.toNat + 1 := by
  classical
  by_cases hne : IsEmpty (G ≃g completeGraph (Fin 4))
  · obtain ⟨P, hvc, hPcard, hPtri⟩ :=
      exists_min_isVertexCover_meeting_every_triangle_two hconn hcf hreg hne
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨T₀, hT₀, hv₀T₀⟩ := exists_isTriangleIn_of_clawFree_cubic hcf hreg v₀
    obtain ⟨v, heq_v⟩ := Set.ncard_eq_one.mp (ncard_sdiff_tri hT₀ (hPtri T₀ hT₀))
    let Pstar : Set V := insert v P
    have hPS : P ⊆ Pstar := Set.subset_insert v P
    have hT₀_C : T₀ ⊆ spreadingClosure G 3 1 Pstar := fun x hxT₀ ↦
      subset_spreadingClosure G 3 1 Pstar <| if hxP : x ∈ P then hPS hxP else
        (by rw [← Set.mem_singleton_iff, ← heq_v]; exact ⟨hxT₀, hxP⟩ : x = v) ▸ Set.mem_insert _ _
    have hU₀_sub : unitOf G v₀ ⊆ spreadingClosure G 3 1 Pstar := by
      rcases (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp
          (unitOf_mem_units G v₀) with hTU | hDU
      · exact (tri_eq_unitOf_of_mem hT₀ hv₀T₀ hTU) ▸ hT₀_C
      · obtain ⟨a, b, c, d, hab, _, had, _, hbd, hcd, hDeq, nab, gac, _, gbc, _, gcd,
          _, _, _, _, _, _, _⟩ := diamondUnit_structure hcf hreg hDU
        obtain ⟨hcT, hdT, hab_one⟩ :=
          diamond_tri_mem_dom hab nab hcd hDeq hT₀ (triangle_subset_unitOf hT₀ hv₀T₀)
        obtain ⟨haC, hbC⟩ := diamond_nondom_mem_closure hreg hvc hPS hab had hbd gac gbc gcd
          (hT₀_C hcT) (hT₀_C hdT) (hab_one.elim (fun h ↦ Or.inl (hT₀_C h))
            (fun h ↦ Or.inr (hT₀_C h)))
        intro x hx; rw [hDeq] at hx; rcases hx with rfl | rfl | rfl | rfl
        exacts [haC, hbC, hT₀_C hcT, hT₀_C hdT]
    have hwalk {x y : V} (p : G.Walk x y) : unitOf G x ⊆ spreadingClosure G 3 1 Pstar →
        unitOf G y ⊆ spreadingClosure G 3 1 Pstar := by
      induction p with
      | nil => exact id
      | @cons a b _ hadj _ ih =>
        refine fun haC ↦ ih <| if heq : unitOf G a = unitOf G b then heq ▸ haC else
          unit_subset_spreadingClosure_of_adj hconn hcf hreg hne hvc hPtri hPS
            (unitOf_mem_units G b) (haC (mem_unitOf_self G a))
            (Set.disjoint_left.mp (unit_disjoint_of_ne (unitOf_mem_units G a)
              (unitOf_mem_units G b) heq) (mem_unitOf_self G a)) (mem_unitOf_self G b)
            (adj_mem_spreadingClosure_three_one hreg hvc hPS (haC (mem_unitOf_self G a))
              ((Set.ncard_le_ncard (Set.sdiff_subset_sdiff le_rfl haC) (Set.toFinite _)).trans
                (ncard_neighborSet_sdiff_unit_le_one hconn hcf hreg hne (unitOf_mem_units G a)
                  (mem_unitOf_self G a))) hadj) hadj
    rw [← hPcard, ← Set.ncard_insert_of_notMem (heq_v ▸ Set.mem_singleton v).2 (Set.toFinite _)]
    exact spreadingNumber_le_of_isSpreadingSet ((isSpreadingSet_iff ..).mpr
      (Set.eq_univ_iff_forall.mpr fun z ↦
        hwalk (hconn.preconnected v₀ z).some hU₀_sub (mem_unitOf_self G z)))
  · obtain ⟨e⟩ := not_isEmpty_iff.mp hne
    have hcard : Fintype.card V = 4 := by simpa using Fintype.card_congr e.toEquiv
    have halpha : G.indepNum ≤ 1 := by
      obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum; rw [← hs.card_eq]; by_contra hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      exact hs.isIndepSet hx hy hxy (e.map_adj_iff.mp (fun h ↦ hxy (e.injective h)))
    have := G.indepNum_add_vertexCoverNum
    have := (spreadingNumber_le_of_isSpreadingSet (isSpreadingSet_univ G 3 1)).trans_eq
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard]); omega

/-- Sharpness of `prp:s31` on `H_{2k}` (`k ≥ 2`): `σ_{(3, 1)}(H_{2k}) = β(H_{2k}) + 1`. -/
theorem prp_s31_sharp {k : ℕ} (hk : 2 ≤ k) :
    spreadingNumber (triangleDiamondNecklace k) 3 1 =
      (triangleDiamondNecklace k).vertexCoverNum.toNat + 1 :=
  le_antisymm
    (prp_s31 (connected_triangleDiamondNecklace hk) (isClawFree_triangleDiamondNecklace hk)
      (isRegularOfDegree_triangleDiamondNecklace hk))
    (triangleDiamondNecklace_vertexCoverNum_lt_spreadingNumber_three_one hk)

/-- Every graph `G ∈ ℋ_cubic` attains equality in `prp:s31`: `σ_{(3, 1)}(G) = β(G) + 1`. -/
theorem prp_s31_eq_of_inHCubic {V : Type*} {G : SimpleGraph V} (hG : InHCubic G) :
    spreadingNumber G 3 1 = G.vertexCoverNum.toNat + 1 := by
  obtain ⟨k, hk, ⟨e⟩⟩ := (inHCubic_iff).mp hG
  let _ : Fintype V := Fintype.ofEquiv _ e.symm.toEquiv
  have := G.indepNum_add_vertexCoverNum; have := Fintype.card_congr e.toEquiv
  have := (triangleDiamondNecklace k).indepNum_add_vertexCoverNum; have := indepNum_eq_of_iso e
  rw [Iso.spreadingNumber_eq e 3 1, prp_s31_sharp hk]; omega

end PrpS31

end Papers.arxiv_2411_14889

end
