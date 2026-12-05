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

public import PaperLib.Combinatorics.SimpleGraph.DiamondNecklace
public import Papers.arxiv_2411_14889.Units

/-!
# Diamond-Necklaces and Unit Characterizations for Claw-Free Cubic Graphs

Formalization of the diamond-necklaces `N_k` (`𝒩_cubic`, reusing
`SimpleGraph.diamondNecklace` from `PaperLib.Combinatorics.SimpleGraph.DiamondNecklace`),
their connectivity, `3`-regularity, claw-freeness, unit decompositions, and the structural
equivalence `InNCubic G ↔ triangleUnits G = ∅` for finite connected claw-free cubic graphs
`G ≇ K₄` (`arXiv:2411.14889`, Sections 2 and 4). Every declaration is proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2411_14889.isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle`
- `Papers.arxiv_2411_14889.diamondNecklace`, `Papers.arxiv_2411_14889.diamondNecklaceUnit`,
  `Papers.arxiv_2411_14889.InNCubic`
- `Papers.arxiv_2411_14889.connected_diamondNecklace`,
  `Papers.arxiv_2411_14889.isRegularOfDegree_diamondNecklace`,
  `Papers.arxiv_2411_14889.isClawFree_diamondNecklace`,
  `Papers.arxiv_2411_14889.isEmpty_iso_completeGraph_fin_four_diamondNecklace`
- `Papers.arxiv_2411_14889.units_diamondNecklace`,
  `Papers.arxiv_2411_14889.diamondUnits_diamondNecklace`,
  `Papers.arxiv_2411_14889.triangleUnits_diamondNecklace`,
  `Papers.arxiv_2411_14889.unitCount_diamondNecklace`,
  `Papers.arxiv_2411_14889.isDominatingInUnit_diamondNecklaceUnit`
- `Papers.arxiv_2411_14889.inNCubic_iff_triangleUnits_eq_empty`,
  `Papers.arxiv_2411_14889.not_inNCubic_iff_triangleUnits_nonempty`

## Source correspondence & errata

- `revised.tex`, lines 254–255 (`N_k`, `\cN_\cub`) and lines
  1126–1158 (`G ∉ \cN_\cub ↔ (triangleUnits G).Nonempty`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 0. Reusable Claw-Freeness Criterion for Cubic Graphs -/

section ClawFreeCriterion

variable {V : Type*}

/-- A locally finite graph of maximum degree at most `3` in which every vertex belongs to a
triangle is claw-free. -/
theorem isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
    {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (htri : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    G.IsClawFree := by
  rw [SimpleGraph.isClawFree_iff G]
  intro v t htsub htind
  obtain ⟨hind, htcard⟩ := (SimpleGraph.isNIndepSet_iff G 3 t).mp htind
  have hNeq : (t : Set V) = G.neighborSet v :=
    Set.eq_of_subset_of_ncard_le htsub
      (by rw [Set.ncard_coe_finset, htcard]; exact hdeg v) (Set.toFinite _)
  obtain ⟨a, b, hva, hvb, hab⟩ := htri v
  have ha : a ∈ t := by rw [← Finset.mem_coe, hNeq]; exact hva
  have hb : b ∈ t := by rw [← Finset.mem_coe, hNeq]; exact hvb
  exact hind ha hb hab.ne hab

end ClawFreeCriterion

/-! ### 1. Diamond-Necklaces `diamondNecklace k` (`N_k`) and `InNCubic` (`𝒩_cubic`) -/

section DiamondNecklace

/-- The diamond-necklace `N_k` on `Fin k × Fin 4`, with diamond `D_i = {a_i, b_i, c_i, d_i}`
(`0 = a_i`, `1 = b_i`, `2 = c_i`, `3 = d_i`), missing edge `a_i b_i`, and cyclic necklace edges
`a_i b_{i+1}` (`a_k b_1`), reusing `SimpleGraph.diamondNecklace`. -/
abbrev diamondNecklace (k : ℕ) : SimpleGraph (Fin k × Fin 4) :=
  SimpleGraph.diamondNecklace k

theorem diamondNecklace_def (k : ℕ) :
    (diamondNecklace k).Adj = fun u v ↦
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0))) ∨
      (u.1 ≠ v.1 ∧ ((u.2 = 0 ∧ v.2 = 1 ∧ v.1.val = (u.1.val + 1) % k) ∨
        (v.2 = 0 ∧ u.2 = 1 ∧ u.1.val = (v.1.val + 1) % k))) :=
  SimpleGraph.diamondNecklace_def k

theorem diamondNecklace_adj {k : ℕ} {u v : Fin k × Fin 4} :
    (diamondNecklace k).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0))) ∨
      (u.1 ≠ v.1 ∧ ((u.2 = 0 ∧ v.2 = 1 ∧ v.1.val = (u.1.val + 1) % k) ∨
        (v.2 = 0 ∧ u.2 = 1 ∧ u.1.val = (v.1.val + 1) % k))) :=
  SimpleGraph.diamondNecklace_adj

/-- The `i`-th diamond unit `D_i` inside `diamondNecklace k`, reusing
`SimpleGraph.diamondNecklaceUnit`. -/
abbrev diamondNecklaceUnit (k : ℕ) (i : Fin k) : Set (Fin k × Fin 4) :=
  SimpleGraph.diamondNecklaceUnit k i

theorem diamondNecklaceUnit_def (k : ℕ) (i : Fin k) :
    diamondNecklaceUnit k i = {u | u.1 = i} :=
  SimpleGraph.diamondNecklaceUnit_def k i

theorem mem_diamondNecklaceUnit_iff {k : ℕ} {i : Fin k} {u : Fin k × Fin 4} :
    u ∈ diamondNecklaceUnit k i ↔ u.1 = i :=
  SimpleGraph.mem_diamondNecklaceUnit_iff

/-- The family `𝒩_cubic = {N_k | k ≥ 2}` of diamond-necklaces. -/
def InNCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k ≥ 2, Nonempty (G ≃g diamondNecklace k)

theorem inNCubic_def {V : Type*} (G : SimpleGraph V) :
    InNCubic G = (∃ k ≥ 2, Nonempty (G ≃g diamondNecklace k)) := by rfl

@[simp, grind =]
theorem inNCubic_iff {V : Type*} {G : SimpleGraph V} :
    InNCubic G ↔ ∃ k ≥ 2, Nonempty (G ≃g diamondNecklace k) := by rfl

private lemma fin_add_one_val_eq_iff {k : ℕ} (_hk : 2 ≤ k) (i j : Fin k) :
    j.val = (i.val + 1) % k ↔ j = i + ⟨1, by omega⟩ := by
  rw [Fin.ext_iff, Fin.val_add]

private lemma pair_snd_ne {α : Type*} {a : α} {x y : Fin 4} (h : x ≠ y) :
    ((a, x) : α × Fin 4) ≠ (a, y) :=
  mt (congrArg Prod.snd) h

private lemma diamondNecklace_adj_same {k : ℕ} {i : Fin k} {s t : Fin 4} :
    (diamondNecklace k).Adj (i, s) (i, t) ↔
      s ≠ t ∧ ¬ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  simp

private lemma diamondNecklace_adj_diff {k : ℕ} (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    {s t : Fin 4} :
    (diamondNecklace k).Adj (i, s) (j, t) ↔
      (s = 0 ∧ t = 1 ∧ j = i + ⟨1, by omega⟩) ∨
      (t = 0 ∧ s = 1 ∧ i = j + ⟨1, by omega⟩) := by
  simp [hij, fin_add_one_val_eq_iff hk]

/-- For `k ≥ 2`, the diamond-necklace `diamondNecklace k` is connected. -/
theorem connected_diamondNecklace {k : ℕ} (hk : 2 ≤ k) : (diamondNecklace k).Connected :=
  SimpleGraph.connected_diamondNecklace hk

/-- For `k ≥ 2`, `diamondNecklace k` is `3`-regular. -/
theorem isRegularOfDegree_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (diamondNecklace k).IsRegularOfDegree 3 :=
  SimpleGraph.isRegularOfDegree_diamondNecklace hk

/-- For `k ≥ 2`, `diamondNecklace k` is claw-free. -/
theorem isClawFree_diamondNecklace {k : ℕ} (hk : 2 ≤ k) : (diamondNecklace k).IsClawFree :=
  SimpleGraph.isClawFree_diamondNecklace hk

/-- For `k ≥ 2`, `diamondNecklace k` has `4k ≥ 8` vertices and is not isomorphic to `K₄`. -/
theorem isEmpty_iso_completeGraph_fin_four_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    IsEmpty (diamondNecklace k ≃g completeGraph (Fin 4)) :=
  SimpleGraph.isEmpty_iso_completeGraph_fin_four_diamondNecklace hk

private lemma isDeltaDPartition_diamondNecklaceUnit {k : ℕ} (_hk : 2 ≤ k) :
    IsDeltaDPartition (diamondNecklace k) (Set.range (diamondNecklaceUnit k)) := by
  rw [isDeltaDPartition_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    exact Set.Nonempty.ne_empty ⟨(i, 0), mem_diamondNecklaceUnit_iff.mpr rfl⟩ hi
  · rintro ⟨i, t⟩
    exact ⟨diamondNecklaceUnit k i, ⟨⟨i, rfl⟩, mem_diamondNecklaceUnit_iff.mpr rfl⟩,
      fun U ⟨hU, hm⟩ ↦ by
        obtain ⟨j, rfl⟩ := hU
        exact congrArg (diamondNecklaceUnit k) (mem_diamondNecklaceUnit_iff.mp hm).symm⟩
  · rintro U ⟨i, rfl⟩
    refine Or.inr (isDiamondUnit_iff_exists.mpr ?_)
    refine ⟨(i, 0), (i, 1), (i, 2), (i, 3),
      pair_snd_ne (by decide), pair_snd_ne (by decide), pair_snd_ne (by decide),
      pair_snd_ne (by decide), pair_snd_ne (by decide), pair_snd_ne (by decide), ?_,
      fun h ↦ by simp at h, diamondNecklace_adj_same.mpr (by decide),
      diamondNecklace_adj_same.mpr (by decide), diamondNecklace_adj_same.mpr (by decide),
      diamondNecklace_adj_same.mpr (by decide), diamondNecklace_adj_same.mpr (by decide)⟩
    ext ⟨j, s⟩
    simp only [mem_diamondNecklaceUnit_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq]
    exact ⟨fun h ↦ h ▸ by fin_cases s <;> simp,
      fun h ↦ by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl⟩

/-- The canonical units of `diamondNecklace k` (`k ≥ 2`) are the `k` diamonds
`diamondNecklaceUnit k i`. -/
theorem units_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    units (diamondNecklace k) = Set.range (diamondNecklaceUnit k) :=
  (eq_units_of_isDeltaDPartition (isRegularOfDegree_diamondNecklace hk)
    (isDeltaDPartition_diamondNecklaceUnit hk)).symm

/-- Every unit of `diamondNecklace k` (`k ≥ 2`) is a diamond-unit. -/
theorem diamondUnits_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    diamondUnits (diamondNecklace k) = Set.range (diamondNecklaceUnit k) := by
  ext U
  simp only [mem_diamondUnits_iff, units_diamondNecklace hk]
  refine ⟨And.left, fun hU ↦ ⟨hU, ?_⟩⟩
  rcases (isDeltaDPartition_iff.mp (isDeltaDPartition_diamondNecklaceUnit hk)).2 U hU with
    htri | hdia
  · obtain ⟨i, rfl⟩ := hU
    exact absurd ((isTriangleIn_iff.mp (isTriangleUnit_iff_isTriangleIn.mp htri)).2
      (mem_diamondNecklaceUnit_iff.mpr rfl : (i, 0) ∈ diamondNecklaceUnit k i)
      (mem_diamondNecklaceUnit_iff.mpr rfl : (i, 1) ∈ diamondNecklaceUnit k i)
      (pair_snd_ne (by decide : (0 : Fin 4) ≠ 1))) (by simp)
  · exact hdia

/-- `diamondNecklace k` (`k ≥ 2`) has no triangle-units. -/
theorem triangleUnits_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    triangleUnits (diamondNecklace k) = ∅ := by
  ext U
  simp only [mem_triangleUnits_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hU htri
  have hdia : U ∈ diamondUnits (diamondNecklace k) := by
    rw [diamondUnits_diamondNecklace hk, ← units_diamondNecklace hk]; exact hU
  exact Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits (diamondNecklace k))
    (mem_triangleUnits_iff.mpr ⟨hU, htri⟩) hdia

/-- `diamondNecklace k` (`k ≥ 2`) has exactly `k` units. -/
theorem unitCount_diamondNecklace {k : ℕ} (hk : 2 ≤ k) : unitCount (diamondNecklace k) = k := by
  rw [unitCount_def, units_diamondNecklace hk, Set.ncard_range_of_injective, Nat.card_fin]
  intro i j hij
  exact mem_diamondNecklaceUnit_iff.mp
    (Eq.mp (congrArg ((i, 0) ∈ ·) hij) (mem_diamondNecklaceUnit_iff.mpr rfl))

/-- In `diamondNecklace k` (`k ≥ 2`), the dominating vertices of `diamondNecklaceUnit k i` are
precisely `(i, 2)` and `(i, 3)`. -/
theorem isDominatingInUnit_diamondNecklaceUnit {k : ℕ} (_hk : 2 ≤ k)
    (i : Fin k) (u : Fin k × Fin 4) :
    IsDominatingInUnit (diamondNecklace k) (diamondNecklaceUnit k i) u ↔
      u = (i, 2) ∨ u = (i, 3) := by
  rw [isDominatingInUnit_iff]
  constructor
  · rintro ⟨hu, hdom⟩; rcases u with ⟨j, s⟩; rw [mem_diamondNecklaceUnit_iff] at hu; subst hu
    fin_cases s
    · exact absurd (hdom (j, 1) (mem_diamondNecklaceUnit_iff.mpr rfl)
        (pair_snd_ne (by decide))) (by simp)
    · exact absurd (hdom (j, 0) (mem_diamondNecklaceUnit_iff.mpr rfl)
        (pair_snd_ne (by decide))) (by simp)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;>
      refine ⟨mem_diamondNecklaceUnit_iff.mpr rfl, fun ⟨j, s⟩ hj hne ↦ ?_⟩ <;>
      · rw [mem_diamondNecklaceUnit_iff] at hj; subst hj
        fin_cases s <;> first
          | exact absurd rfl hne | exact diamondNecklace_adj_same.mpr (by decide)

end DiamondNecklace

/-! ### 2. Characterization `G ∈ 𝒩_cubic ↔ triangleUnits G = ∅` -/

section NCubicCharacterization

variable {V : Type*}

private structure PortProps {V : Type*} (G : SimpleGraph V) (p ext partner dom1 dom2 : V) :
    Prop where
  ext_notMem : ext ∉ unitOf G p
  ext_adj : G.Adj p ext
  ext_unique : ∀ w : V, w ∉ unitOf G p ∧ G.Adj p w → w = ext
  partner_mem : partner ∈ unitOf G p
  partner_ne : partner ≠ p
  partner_notAdj : ¬ G.Adj p partner
  partner_unique : ∀ q : V, q ∈ unitOf G p ∧ q ≠ p ∧ ¬ G.Adj p q → q = partner
  partner_isPort : (G.neighborSet partner \ unitOf G partner).Nonempty
  dom_ne : dom1 ≠ dom2
  unit_eq : unitOf G p = {p, partner, dom1, dom2}
  adj_dom1 : G.Adj p dom1
  adj_dom2 : G.Adj p dom2
  partner_adj_dom1 : G.Adj partner dom1
  partner_adj_dom2 : G.Adj partner dom2
  dom1_adj_dom2 : G.Adj dom1 dom2
  neighborSet_dom1_sub : G.neighborSet dom1 ⊆ unitOf G p
  neighborSet_dom2_sub : G.neighborSet dom2 ⊆ unitOf G p

private structure PortInfo {V : Type*} (G : SimpleGraph V) (p : V) where
  ext : V
  partner : V
  dom1 : V
  dom2 : V
  props : PortProps G p ext partner dom1 dom2

private lemma isPort_iff_ext {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) {v : V} :
    (G.neighborSet v \ unitOf G v).Nonempty ↔ Nonempty (PortInfo G v) := by
  constructor
  · rintro ⟨w, hvw, hwU⟩
    have hD : unitOf G v ∈ diamondUnits G := hdia _ (unitOf_mem_units G v)
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hDeq, nab, gac, gad, gbc, gbd, gcd,
      _, _, hNc, hNd, ⟨wa, hwa, hwa_u⟩, ⟨wb, hwb, hwb_u⟩, _⟩ :=
      diamondUnit_structure hcf hreg hD
    have mk : ∀ {p q wa wb : V}, p ∈ unitOf G v → q ∈ unitOf G v → p ≠ q → ¬ G.Adj p q →
        G.Adj p c → G.Adj p d → G.Adj q c → G.Adj q d →
        unitOf G v = {p, q, c, d} → (wa ∉ unitOf G v ∧ G.Adj p wa) →
        (∀ z, z ∉ unitOf G v ∧ G.Adj p z → z = wa) →
        (wb ∉ unitOf G v ∧ G.Adj q wb) → Nonempty (PortInfo G p) := by
      intro p q wa wb hpU hqU hpq npq gpc gpd gqc gqd hU hwa' hwa_u' hwb'
      have hUp : unitOf G p = unitOf G v := unitOf_eq_of_mem (unitOf_mem_units G v) hpU
      have hUq : unitOf G q = unitOf G v := unitOf_eq_of_mem (unitOf_mem_units G v) hqU
      refine ⟨⟨wa, q, c, d, ⟨hUp ▸ hwa'.1, hwa'.2, fun z hz ↦ hwa_u' z ⟨hUp ▸ hz.1, hz.2⟩,
        hUp ▸ hqU, hpq.symm, npq, fun r hr ↦ ?_, ⟨wb, hwb'.2, hUq ▸ hwb'.1⟩,
        hcd, hUp ▸ hU, gpc, gpd, gqc, gqd, gcd, hUp ▸ hDeq ▸ hNc, hUp ▸ hDeq ▸ hNd⟩⟩⟩
      rcases (hU ▸ hUp ▸ hr.1 : r ∈ ({p, q, c, d} : Set V)) with rfl | rfl | rfl | rfl
      · exact (hr.2.1 rfl).elim
      · rfl
      · exact (hr.2.2 gpc).elim
      · exact (hr.2.2 gpd).elim
    rcases (hDeq ▸ mem_unitOf_self G v : v ∈ ({a, b, c, d} : Set V)) with rfl | rfl | rfl | rfl
    · exact mk (hDeq ▸ by simp) (hDeq ▸ by simp) hab nab gac gad gbc gbd hDeq hwa hwa_u hwb
    · exact mk (hDeq ▸ by simp) (hDeq ▸ by simp) hab.symm (fun h ↦ nab h.symm) gbc gbd gac gad
        (by rw [hDeq]; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
        hwb hwb_u hwa
    · exact (hwU (hDeq ▸ hNc hvw)).elim
    · exact (hwU (hDeq ▸ hNd hvw)).elim
  · rintro ⟨info⟩
    exact ⟨info.ext, info.props.ext_adj, info.props.ext_notMem⟩

private lemma exists_port_in_unit {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (v : V) :
    ∃ p ∈ unitOf G v, (G.neighborSet p \ unitOf G p).Nonempty := by
  have hD : unitOf G v ∈ diamondUnits G := hdia _ (unitOf_mem_units G v)
  obtain ⟨a, _, _, _, _, _, _, _, _, _, hDeq, _, _, _, _, _, _, _, _, _, _,
    ⟨w, hw, _⟩, _, _⟩ := diamondUnit_structure hcf hreg hD
  have haU : a ∈ unitOf G v := hDeq ▸ by simp
  exact ⟨a, haU, w, hw.2, (unitOf_eq_of_mem (unitOf_mem_units G v) haU) ▸ hDeq ▸ hw.1⟩

private abbrev Port (G : SimpleGraph V) : Type _ :=
  {v : V // (G.neighborSet v \ unitOf G v).Nonempty}

private noncomputable def portInfo {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) : PortInfo G p.1 :=
  Classical.choice ((isPort_iff_ext hcf hreg hdia).mp p.2)

private noncomputable def extStep {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) : Port G :=
  let info := portInfo hcf hreg hdia p
  ⟨info.ext, p.1, info.props.ext_adj.symm, fun hp ↦ info.props.ext_notMem
    ((unitOf_eq_of_mem (unitOf_mem_units G info.ext) hp) ▸ mem_unitOf_self G info.ext)⟩

private noncomputable def intStep {G : SimpleGraph V} [G.LocallyFinite]
    (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) : Port G :=
  ⟨(portInfo hcf hreg hdia p).partner, (portInfo hcf hreg hdia p).props.partner_isPort⟩

private lemma extStep_unit_ne {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) :
    unitOf G (extStep hcf hreg hdia p).1 ≠ unitOf G p.1 := fun heq ↦
  (portInfo hcf hreg hdia p).props.ext_notMem (heq ▸ mem_unitOf_self G _)

private lemma extStep_ne {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) :
    extStep hcf hreg hdia p ≠ p := fun heq ↦
  (portInfo hcf hreg hdia p).props.ext_adj.ne (congrArg Subtype.val heq).symm

private lemma extStep_invol {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) :
    extStep hcf hreg hdia (extStep hcf hreg hdia p) = p := Subtype.ext <| by
  have hp_notMem : p.1 ∉ unitOf G (extStep hcf hreg hdia p).1 := fun hm ↦
    extStep_unit_ne hcf hreg hdia p (unitOf_eq_of_mem (unitOf_mem_units G _) hm).symm
  exact ((portInfo hcf hreg hdia (extStep hcf hreg hdia p)).props.ext_unique p.1
    ⟨hp_notMem, (portInfo hcf hreg hdia p).props.ext_adj.symm⟩).symm

private lemma intStep_unit_eq {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) :
    unitOf G (intStep hcf hreg hdia p).1 = unitOf G p.1 :=
  unitOf_eq_of_mem (unitOf_mem_units G p.1) (portInfo hcf hreg hdia p).props.partner_mem

private lemma intStep_ne {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) :
    intStep hcf hreg hdia p ≠ p := fun heq ↦
  (portInfo hcf hreg hdia p).props.partner_ne (congrArg Subtype.val heq)

private lemma intStep_invol {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p : Port G) :
    intStep hcf hreg hdia (intStep hcf hreg hdia p) = p := Subtype.ext <| by
  have hp_mem : p.1 ∈ unitOf G (intStep hcf hreg hdia p).1 :=
    intStep_unit_eq hcf hreg hdia p ▸ mem_unitOf_self G p.1
  have hp_ne : p.1 ≠ (intStep hcf hreg hdia p).1 :=
    fun h ↦ (intStep_ne hcf hreg hdia p) (Subtype.ext h.symm)
  have hp_notAdj : ¬ G.Adj (intStep hcf hreg hdia p).1 p.1 :=
    fun hadj ↦ (portInfo hcf hreg hdia p).props.partner_notAdj hadj.symm
  exact ((portInfo hcf hreg hdia (intStep hcf hreg hdia p)).props.partner_unique p.1
    ⟨hp_mem, hp_ne, hp_notAdj⟩).symm

private lemma port_mem_unit_eq_or_eq {G : SimpleGraph V} [G.LocallyFinite] (hcf : G.IsClawFree)
    (hreg : G.IsRegularOfDegree 3) (hdia : ∀ U ∈ units G, U ∈ diamondUnits G) (p x : Port G)
    (hx : unitOf G x.1 = unitOf G p.1) : x = p ∨ x = intStep hcf hreg hdia p := by
  let info := portInfo hcf hreg hdia p
  rcases (info.props.unit_eq ▸ hx ▸ mem_unitOf_self G x.1 :
      x.1 ∈ ({p.1, info.partner, info.dom1, info.dom2} : Set V)) with h1 | h2 | h3 | h4
  · exact Or.inl (Subtype.ext h1)
  · exact Or.inr (Subtype.ext h2)
  · obtain ⟨w, hxw, hw⟩ := x.2
    exact (hw (hx ▸ info.props.neighborSet_dom1_sub (h3 ▸ hxw))).elim
  · obtain ⟨w, hxw, hw⟩ := x.2
    exact (hw (hx ▸ info.props.neighborSet_dom2_sub (h4 ▸ hxw))).elim

private lemma tau_iterate_intStep_tau_iterate {α : Type*} (e i : α → α)
    (he : ∀ x, e (e x) = x) (hi : ∀ x, i (i x) = x) (n : ℕ) (x : α) :
    (fun y ↦ i (e y))^[n] (i ((fun y ↦ i (e y))^[n] x)) = i x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply' (fun y ↦ i (e y)) n,
      Function.iterate_succ_apply (fun y ↦ i (e y)) n x, ih (i (e x)), hi, he]

private lemma tau_iterate_ne_intStep {α : Type*} (e i : α → α)
    (he : ∀ x, e (e x) = x) (hi : ∀ x, i (i x) = x)
    (hne_e : ∀ x, e x ≠ x) (hne_i : ∀ x, i x ≠ x) (m : ℕ) (p : α) :
    (fun y ↦ i (e y))^[m] p ≠ i p := by
  have he_inj : Function.Injective e := fun a b h ↦ by rw [← he a, ← he b, h]
  have hi_inj : Function.Injective i := fun a b h ↦ by rw [← hi a, ← hi b, h]
  have htau_inj : Function.Injective (fun y ↦ i (e y)) := hi_inj.comp he_inj
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · intro heq
    have h1 : (fun y ↦ i (e y))^[r] ((fun y ↦ i (e y))^[r] p) =
        (fun y ↦ i (e y))^[r] (i ((fun y ↦ i (e y))^[r] p)) := by
      rw [← Function.iterate_add_apply, heq, tau_iterate_intStep_tau_iterate e i he hi r p]
    exact hne_i _ (htau_inj.iterate r h1).symm
  · intro heq
    have h1 : (fun y ↦ i (e y))^[r + 1] ((fun y ↦ i (e y))^[r] p) =
        (fun y ↦ i (e y))^[r + 1] (i ((fun y ↦ i (e y))^[r + 1] p)) := by
      rw [← Function.iterate_add_apply, show r + 1 + r = 2 * r + 1 by omega, heq,
        tau_iterate_intStep_tau_iterate e i he hi (r + 1) p]
    have h2 := htau_inj.iterate (r + 1) h1
    rw [Function.iterate_succ_apply', hi] at h2
    exact hne_e _ h2.symm

/-- A finite connected claw-free cubic graph `G ≇ K₄` belongs to `𝒩_cubic` iff it has no
triangle-units. -/
theorem inNCubic_iff_triangleUnits_eq_empty [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    InNCubic G ↔ triangleUnits G = ∅ := by
  constructor
  · rintro ⟨k, hk, ⟨e⟩⟩
    have himg := Iso.image_triangleUnits e
    rw [triangleUnits_diamondNecklace hk] at himg
    ext U; simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hU ↦ Set.eq_empty_iff_forall_notMem.mp himg (e '' U) ⟨U, hU, rfl⟩
  · intro htri
    classical
    have hdia : ∀ U ∈ units G, U ∈ diamondUnits G := fun U hU ↦
      (mem_units_iff_mem_triangleUnits_or_diamondUnits hconn hcf hreg hne).mp hU |>.elim
        (fun hT ↦ absurd (htri ▸ hT) (Set.notMem_empty U)) id
    let eS := extStep hcf hreg hdia
    let iS := intStep hcf hreg hdia
    let tau : Port G → Port G := fun p ↦ iS (eS p)
    have he_inv : ∀ p, eS (eS p) = p := extStep_invol hcf hreg hdia
    have hi_inv : ∀ p, iS (iS p) = p := intStep_invol hcf hreg hdia
    have he_ne : ∀ p, eS p ≠ p := extStep_ne hcf hreg hdia
    have hi_ne : ∀ p, iS p ≠ p := intStep_ne hcf hreg hdia
    have hi_unit : ∀ p, unitOf G (iS p).1 = unitOf G p.1 := intStep_unit_eq hcf hreg hdia
    have he_inj : Function.Injective eS := Function.Involutive.injective he_inv
    have hi_inj : Function.Injective iS := Function.Involutive.injective hi_inv
    have htau_inj : Function.Injective tau := hi_inj.comp he_inj
    obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨p₀v, _, hp₀⟩ := exists_port_in_unit hcf hreg hdia v₀
    let p₀ : Port G := ⟨p₀v, hp₀⟩
    have hex_per : ∃ m : ℕ, 1 ≤ m ∧ tau^[m] p₀ = p₀ := by
      have : Fintype (Port G) := Fintype.ofFinite (Port G)
      obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun x : Fin (Fintype.card (Port G) + 1) ↦ tau^[x.val] p₀) (by simp)
      wlog hlt : a.val < b.val generalizing a b
      · exact this b a hab.symm heq.symm
          (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hab).symm)
      refine ⟨b.val - a.val, Nat.sub_pos_of_lt hlt, htau_inj.iterate a.val ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact heq.symm
    let k : ℕ := Nat.find hex_per
    have hk_spec : 1 ≤ k ∧ tau^[k] p₀ = p₀ := Nat.find_spec hex_per
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      have htau1 : iS (eS p₀) = p₀ := by simpa [hk1, tau] using hk_spec.2
      have hei : eS p₀ = iS p₀ := (hi_inv (eS p₀)).symm.trans (congrArg iS htau1)
      exact extStep_unit_ne hcf hreg hdia p₀
        (by change unitOf G (eS p₀).1 = _; rw [hei, hi_unit])
    let one : Fin k := ⟨1, by omega⟩
    have htau_mod : ∀ m : ℕ, tau^[m] p₀ = tau^[m % k] p₀ := fun m ↦ by
      have hmul : ∀ q : ℕ, tau^[q * k + m % k] p₀ = tau^[m % k] p₀ := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, add_assoc, add_comm k (m % k), ← add_assoc,
            Function.iterate_add_apply, hk_spec.2, ih]
      simpa [mul_comm, Nat.div_add_mod m k] using hmul (m / k)
    let S : Set V := ⋃ m : ℕ, unitOf G (tau^[m] p₀).1
    have hS_closed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S := by
      rintro x hx y hxy
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
      let pm := tau^[m] p₀
      by_cases hy : y ∈ unitOf G pm.1
      · exact Set.mem_iUnion.mpr ⟨m, hy⟩
      · have hUx : unitOf G x = unitOf G pm.1 := unitOf_eq_of_mem (unitOf_mem_units G pm.1) hxm
        let px : Port G := ⟨x, ⟨y, hxy, hUx ▸ hy⟩⟩
        have hy_ext : y = (eS px).1 :=
          (portInfo hcf hreg hdia px).props.ext_unique y ⟨hUx ▸ hy, hxy⟩
        rcases port_mem_unit_eq_or_eq hcf hreg hdia pm px hUx with hpx | hpx
        · have hmem : y ∈ unitOf G (tau^[m + 1] p₀).1 := by
            rw [hy_ext, hpx, Function.iterate_succ_apply']
            change (eS pm).1 ∈ unitOf G (iS (eS pm)).1
            rw [hi_unit]; exact mem_unitOf_self G _
          exact Set.mem_iUnion.mpr ⟨m + 1, hmem⟩
        · have hpx' : px = iS pm := hpx
          have hpred : eS (iS pm) = tau^[m + k - 1] p₀ := htau_inj <| by
            have hback : tau (eS (iS pm)) = pm := by simp [tau, he_inv, hi_inv]
            rw [hback, ← Function.iterate_succ_apply' tau (m + k - 1) p₀, Nat.succ_eq_add_one,
              Nat.sub_add_cancel (by omega : 1 ≤ m + k), Function.iterate_add_apply, hk_spec.2]
          refine Set.mem_iUnion.mpr ⟨m + k - 1, ?_⟩
          rw [hy_ext, hpx', hpred]; exact mem_unitOf_self G _
    have hS_univ : S = Set.univ := by
      have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S := fun w ha ↦ by
        induction w with | nil => exact ha | cons h _ ih => exact ih (hS_closed _ ha _ h)
      exact Set.eq_univ_iff_forall.mpr fun z ↦
        let ⟨w⟩ := hconn.preconnected p₀.1 z
        hwalk w (Set.mem_iUnion.mpr ⟨0, mem_unitOf_self G p₀.1⟩)
    let p : Fin k → Port G := fun i ↦ tau^[i.val] p₀
    let q : Fin k → Port G := fun i ↦ iS (p i)
    let info : ∀ i : Fin k, PortInfo G (p i).1 := fun i ↦ portInfo hcf hreg hdia (p i)
    have hq_succ : ∀ i : Fin k, q (i + one) = eS (p i) := fun i ↦ by
      have hp_succ : p (i + one) = tau (p i) := by
        simp only [p, one, Fin.val_add, ← htau_mod]; rw [Function.iterate_succ_apply']
      dsimp only [q]; rw [hp_succ]; exact hi_inv (eS (p i))
    have heq_pred : ∀ j : Fin k, eS (q j) = p (j - one) := fun j ↦ by
      have : NeZero k := ⟨by omega⟩
      have h1 := hq_succ (j - one); rw [sub_add_cancel] at h1; rw [h1, he_inv]
    have hunit_inj : ∀ i j : Fin k, unitOf G (p i).1 = unitOf G (p j).1 → i = j := by
      have hle : ∀ i j : Fin k, i.val ≤ j.val → unitOf G (p i).1 = unitOf G (p j).1 → i = j := by
        intro i j hij hUeq
        rcases port_mem_unit_eq_or_eq hcf hreg hdia (p i) (p j) hUeq.symm with hpj | hpj
        · have hdiff : tau^[j.val - i.val] p₀ = p₀ := htau_inj.iterate i.val <| by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij]; exact hpj
          have h0 : j.val - i.val = 0 := by
            by_contra hne0
            exact Nat.find_min hex_per (by omega : j.val - i.val < k) ⟨by omega, hdiff⟩
          exact Fin.ext (by omega)
        · have hdiff : tau^[j.val - i.val] (p i) = iS (p i) := by
            dsimp only [p] at hpj ⊢
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij]; exact hpj
          exact absurd hdiff (tau_iterate_ne_intStep eS iS he_inv hi_inv he_ne hi_ne _ _)
      exact fun i j hUeq ↦ (le_total i.val j.val).elim (fun h ↦ hle i j h hUeq)
        (fun h ↦ (hle j i h hUeq.symm).symm)
    let φ : Fin k × Fin 4 → V := fun (i, s) ↦ match s with
      | 0 => (p i).1 | 1 => (q i).1 | 2 => (info i).dom1 | 3 => (info i).dom2
    have hphi_mem : ∀ i : Fin k, ∀ s : Fin 4, φ (i, s) ∈ unitOf G (p i).1 := fun i s ↦ by
      fin_cases s
      · exact mem_unitOf_self G _
      · exact (info i).props.partner_mem
      all_goals (rw [(info i).props.unit_eq]; dsimp only [φ]; simp)
    have hunit_phi : ∀ i : Fin k, ∀ s : Fin 4, unitOf G (φ (i, s)) = unitOf G (p i).1 :=
      fun i s ↦ unitOf_eq_of_mem (unitOf_mem_units G (p i).1) (hphi_mem i s)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨i, s⟩ ⟨j, t⟩ heq
      obtain rfl : i = j := hunit_inj i j (by rw [← hunit_phi i s, ← hunit_phi j t, heq])
      let P := (info i).props
      fin_cases s <;> fin_cases t <;>
        first
        | rfl | exact absurd heq P.partner_ne.symm | exact absurd heq P.partner_ne
        | exact absurd heq P.dom_ne | exact absurd heq P.dom_ne.symm
        | exact absurd heq P.adj_dom1.ne | exact absurd heq P.adj_dom1.ne.symm
        | exact absurd heq P.adj_dom2.ne | exact absurd heq P.adj_dom2.ne.symm
        | exact absurd heq P.partner_adj_dom1.ne | exact absurd heq P.partner_adj_dom1.ne.symm
        | exact absurd heq P.partner_adj_dom2.ne | exact absurd heq P.partner_adj_dom2.ne.symm
    have hφ_surj : Function.Surjective φ := fun z ↦ by
      obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp (hS_univ ▸ Set.mem_univ z)
      let i : Fin k := ⟨m % k, Nat.mod_lt m (by omega)⟩
      have hzm' : z ∈ unitOf G (p i).1 := by simpa [p, i, ← htau_mod m] using hzm
      rw [(info i).props.unit_eq] at hzm'
      change z ∈ ({(p i).1, (q i).1, (info i).dom1, (info i).dom2} : Set V) at hzm'
      rcases hzm' with rfl | rfl | rfl | rfl <;>
        first
        | exact ⟨(i, 0), rfl⟩ | exact ⟨(i, 1), rfl⟩
        | exact ⟨(i, 2), rfl⟩ | exact ⟨(i, 3), rfl⟩
    have hφ_adj : ∀ u v : Fin k × Fin 4, (diamondNecklace k).Adj u v ↔ G.Adj (φ u) (φ v) := by
      rintro ⟨i, s⟩ ⟨j, t⟩
      by_cases hij : i = j
      · subst hij
        let P := (info i).props
        fin_cases s <;> fin_cases t <;> simp only [diamondNecklace_adj_same, φ] <;>
          first
          | exact ⟨fun h ↦ by simp at h, fun h ↦ absurd rfl (G.ne_of_adj h)⟩
          | exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h P.partner_notAdj⟩
          | exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.symm P.partner_notAdj⟩
          | refine ⟨fun _ ↦ ?_, fun _ ↦ by decide⟩
        all_goals first
          | exact P.adj_dom1 | exact P.adj_dom2 | exact P.partner_adj_dom1
          | exact P.partner_adj_dom2 | exact P.adj_dom1.symm | exact P.partner_adj_dom1.symm
          | exact P.dom1_adj_dom2 | exact P.adj_dom2.symm | exact P.partner_adj_dom2.symm
          | exact P.dom1_adj_dom2.symm
      · have hnotmem : φ (j, t) ∉ unitOf G (p i).1 := fun hm ↦
          hij (hunit_inj j i ((hunit_phi j t).symm.trans
            (unitOf_eq_of_mem (unitOf_mem_units G (p i).1) hm))).symm
        have hnotmem' : φ (i, s) ∉ unitOf G (p j).1 := fun hm ↦
          hij (hunit_inj i j ((hunit_phi i s).symm.trans
            (unitOf_eq_of_mem (unitOf_mem_units G (p j).1) hm)))
        constructor
        · intro hadj
          rw [diamondNecklace_adj_diff hk2 hij] at hadj
          rcases hadj with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · change G.Adj (p i).1 (q (i + one)).1; rw [hq_succ i]; exact (info i).props.ext_adj
          · change G.Adj (q (j + one)).1 (p j).1
            rw [hq_succ j]; exact (info j).props.ext_adj.symm
        · intro hadj
          fin_cases s <;> fin_cases t <;> (try first
            | exact absurd ((info j).props.neighborSet_dom1_sub hadj.symm) hnotmem'
            | exact absurd ((info j).props.neighborSet_dom2_sub hadj.symm) hnotmem'
            | exact absurd ((info i).props.neighborSet_dom1_sub hadj) hnotmem
            | exact absurd ((info i).props.neighborSet_dom2_sub hadj) hnotmem)
          · exfalso
            have hpj : (p j).1 = (eS (p i)).1 :=
              (info i).props.ext_unique (p j).1 ⟨hnotmem, hadj⟩
            have hq1 : (p j).1 = (q (i + one)).1 :=
              hpj.trans (congrArg Subtype.val (hq_succ i)).symm
            obtain rfl := hunit_inj j (i + one) (by rw [hq1]; exact hi_unit _)
            exact hi_ne (p (i + one)) (Subtype.ext hq1.symm)
          · have hqj : (q j).1 = (eS (p i)).1 :=
              (info i).props.ext_unique (q j).1 ⟨hnotmem, hadj⟩
            have hq1 : (q j).1 = (q (i + one)).1 :=
              hqj.trans (congrArg Subtype.val (hq_succ i)).symm
            have hj1 := hunit_inj j (i + one) (by
              rw [← hi_unit (p j)]; change unitOf G (q j).1 = _; rw [hq1]; exact hi_unit _)
            exact (diamondNecklace_adj_diff hk2 hij).mpr (Or.inl ⟨rfl, rfl, hj1⟩)
          · have hqi : (q i).1 = (eS (p j)).1 :=
              (info j).props.ext_unique (q i).1 ⟨hnotmem', hadj.symm⟩
            have hq1 : (q i).1 = (q (j + one)).1 :=
              hqi.trans (congrArg Subtype.val (hq_succ j)).symm
            have hi1 := hunit_inj i (j + one) (by
              rw [← hi_unit (p i)]; change unitOf G (q i).1 = _; rw [hq1]; exact hi_unit _)
            exact (diamondNecklace_adj_diff hk2 hij).mpr (Or.inr ⟨rfl, rfl, hi1⟩)
          · exfalso
            have hqj : (q j).1 = (eS (q i)).1 :=
              (portInfo hcf hreg hdia (q i)).props.ext_unique (q j).1
                ⟨by rwa [hi_unit (p i)], hadj⟩
            have hp1 : (q j).1 = (p (i - one)).1 :=
              hqj.trans (congrArg Subtype.val (heq_pred i))
            obtain rfl := hunit_inj j (i - one) (by
              rw [← hi_unit (p j)]; change unitOf G (q j).1 = _; rw [hp1])
            exact hi_ne (p (i - one)) (Subtype.ext hp1)
    exact ⟨k, hk2, ⟨SimpleGraph.Iso.symm
      { toEquiv := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
        map_rel_iff' := fun {u v} ↦ (hφ_adj u v).symm }⟩⟩

/-- A finite connected claw-free cubic graph `G ≇ K₄` fails to belong to `𝒩_cubic` iff it
possesses at least one triangle-unit. -/
theorem not_inNCubic_iff_triangleUnits_nonempty [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeGraph (Fin 4))) :
    ¬ InNCubic G ↔ (triangleUnits G).Nonempty := by
  rw [inNCubic_iff_triangleUnits_eq_empty hconn hcf hreg hne, Set.nonempty_iff_ne_empty]

end NCubicCharacterization

end Papers.arxiv_2411_14889

end
