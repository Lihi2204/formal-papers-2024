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

public import Papers.arxiv_2411_14889.Necklaces
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Triangle-Necklace (`F_{2k}`) and Triangle-Diamond-Necklace (`H_{2k}`) Graph Families

Formalization of the triangle-necklaces `F_{2k}` (`𝒯_cubic`, `k ≥ 1`), the isomorphism
`F₂ ≅ K₃ □ K₂`, and the triangle-diamond-necklaces `H_{2k}` (`ℋ_cubic`, `k ≥ 2`), including
connectivity, `3`-regularity, claw-freeness, `≇ K₄`, and exact unit decompositions
(`arXiv:2411.14889`, Section 2). Every declaration is proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_14889.triangleNecklace`,
  `Papers.arxiv_2411_14889.triangleNecklaceUnit`, `Papers.arxiv_2411_14889.InTCubic`,
  `Papers.arxiv_2411_14889.connected_triangleNecklace`,
  `Papers.arxiv_2411_14889.isRegularOfDegree_triangleNecklace`,
  `Papers.arxiv_2411_14889.isClawFree_triangleNecklace`,
  `Papers.arxiv_2411_14889.isEmpty_iso_completeGraph_fin_four_triangleNecklace`,
  `Papers.arxiv_2411_14889.units_triangleNecklace`,
  `Papers.arxiv_2411_14889.triangleUnits_triangleNecklace`,
  `Papers.arxiv_2411_14889.diamondUnits_triangleNecklace_eq_empty`,
  `Papers.arxiv_2411_14889.unitCount_triangleNecklace`,
  `Papers.arxiv_2411_14889.triangleNecklace_one_iso_boxProd`
- `Papers.arxiv_2411_14889.triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.triangleDiamondNecklaceTri`,
  `Papers.arxiv_2411_14889.triangleDiamondNecklaceDia`, `Papers.arxiv_2411_14889.InHCubic`,
  `Papers.arxiv_2411_14889.connected_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.isRegularOfDegree_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.isClawFree_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.isEmpty_iso_completeGraph_fin_four_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.units_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.triangleUnits_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.diamondUnits_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.ncard_triangleUnits_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.ncard_diamondUnits_triangleDiamondNecklace`,
  `Papers.arxiv_2411_14889.unitCount_triangleDiamondNecklace`

## Source correspondence & errata

- `revised.tex`, lines 376–489 (`F_{2k}`, `\cT_\cub`, `H_{2k}`,
  `\cH_\cub`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2411_14889

open SimpleGraph

/-! ### 1. Modular Arithmetic and Pair Helpers -/

private lemma mod_add_one_eq {m x : ℕ} (hx : x < m) :
    (x + 1) % m = if x + 1 < m then x + 1 else 0 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show x + 1 = m by omega, Nat.mod_self]

private lemma mod_sub_one_eq {m x : ℕ} (hm : 1 ≤ m) (hx : x < m) :
    (x + m - 1) % m = if x = 0 then m - 1 else x - 1 := by
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show x + m - 1 = (x - 1) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_two_eq {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) :
    (x + 2) % m = if x + 2 < m then x + 2 else x + 2 - m := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show x + 2 = (x + 2 - m) + m by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_two_eq {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) :
    (x + m - 2) % m = if x < 2 then x + m - 2 else x - 2 := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show x + m - 2 = (x - 2) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_add_one_ne {m x : ℕ} (hm : 2 ≤ m) (hx : x < m) : (x + 1) % m ≠ x := by
  rw [mod_add_one_eq hx]; split_ifs <;> omega

private lemma mod_add_two_ne {m x : ℕ} (hm : 4 ≤ m) (hx : x < m) : (x + 2) % m ≠ x := by
  rw [mod_add_two_eq (by omega) hx]; split_ifs <;> omega

private def triPartner0 {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by split_ifs <;> omega⟩

private def triPartner2 {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.val % 2 = 1 then (i.val + 1) % (2 * k) else (i.val + 2 * k - 1) % (2 * k),
    by split_ifs <;> exact Nat.mod_lt _ (by omega)⟩

private lemma triPartner0_ne {k : ℕ} (i : Fin (2 * k)) : triPartner0 i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [triPartner0] at hv; split_ifs at hv <;> omega

private lemma triPartner2_ne {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k)) :
    triPartner2 hk i ≠ i := by
  intro h; have hv := congrArg Fin.val h; dsimp [triPartner2] at hv
  rw [mod_add_one_eq i.isLt, mod_sub_one_eq (by omega) i.isLt] at hv
  have := i.isLt; split_ifs at hv <;> omega

private lemma triPartner0_iff {k : ℕ} (i j : Fin (2 * k)) :
    i.val / 2 = j.val / 2 ∧ i ≠ j ↔ j = triPartner0 i := by
  rw [Fin.ext_iff]; dsimp only [triPartner0]
  have := i.isLt; have := j.isLt; split_ifs <;> omega

private lemma triPartner2_iff {k : ℕ} (hk : 1 ≤ k) (i j : Fin (2 * k)) :
    ((i.val % 2 = 1 ∧ j.val = (i.val + 1) % (2 * k)) ∨
      (j.val % 2 = 1 ∧ i.val = (j.val + 1) % (2 * k))) ↔ j = triPartner2 hk i := by
  rw [Fin.ext_iff]; dsimp only [triPartner2]
  rw [mod_add_one_eq i.isLt, mod_add_one_eq j.isLt, mod_sub_one_eq (by omega) i.isLt]
  have := i.isLt; have := j.isLt; split_ifs <;> omega

private lemma add_two_mod_eq_iff {k : ℕ} (i j : Fin (2 * k)) :
    j.val = (i.val + 2) % (2 * k) ↔ i.val = (j.val + 2 * k - 2) % (2 * k) := by
  have := i.isLt; have := j.isLt
  rw [mod_add_two_eq (by omega) i.isLt, mod_sub_two_eq (by omega) j.isLt]
  split_ifs <;> omega

private lemma even_div_two_iff {k : ℕ} (i : Fin (2 * k)) (j : Fin k) :
    i.val = 2 * j.val ↔ j.val = i.val / 2 ∧ i.val % 2 = 0 := by constructor <;> omega

private lemma odd_div_two_iff {k : ℕ} (i : Fin (2 * k)) (j : Fin k) :
    i.val = 2 * j.val + 1 ↔ j.val = i.val / 2 ∧ i.val % 2 = 1 := by constructor <;> omega

private lemma pair_snd_ne3 {α : Type*} {a : α} {x y : Fin 3} (h : x ≠ y) :
    ((a, x) : α × Fin 3) ≠ (a, y) := mt (congrArg Prod.snd) h

/-! ### 2. Triangle-Necklaces `triangleNecklace k` (`F_{2k}`) and `InTCubic` (`𝒯_cubic`) -/

section TriangleNecklace

/-- The triangle-necklace `F_{2k}` (`k ≥ 1`) on `Fin (2 * k) × Fin 3`, with triangles
`T_i = {x_i, y_i, z_i}` (`0 = x`, `1 = y`, `2 = z`), paired `x_{2j} x_{2j+1}`, `y_{2j} y_{2j+1}`,
and shifted `z_{2j+1} z_{(2j+2) mod 2k}`. -/
def triangleNecklace (k : ℕ) : SimpleGraph (Fin (2 * k) × Fin 3) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
    (u.2 = 0 ∧ v.2 = 0 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1) ∨
    (u.2 = 1 ∧ v.2 = 1 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1) ∨
    (u.2 = 2 ∧ v.2 = 2 ∧
      ((u.1.val % 2 = 1 ∧ v.1.val = (u.1.val + 1) % (2 * k)) ∨
       (v.1.val % 2 = 1 ∧ u.1.val = (v.1.val + 1) % (2 * k))))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm, h4.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3.symm, h4.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3.symm⟩))⟩
  loopless := ⟨fun u h ↦ by
    by_cases hk0 : k = 0
    · subst hk0; exact Fin.elim0 u.1
    · rcases h with ⟨_, h2⟩ | ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ | ⟨_, _, h3⟩
      · exact h2 rfl
      · exact h4 rfl
      · exact h4 rfl
      · rcases h3 with ⟨_, hu⟩ | ⟨_, hu⟩ <;>
          exact mod_add_one_ne (by omega) u.1.isLt hu.symm⟩

theorem triangleNecklace_def (k : ℕ) :
    (triangleNecklace k).Adj = fun u v ↦
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1) ∨
      (u.2 = 1 ∧ v.2 = 1 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1) ∨
      (u.2 = 2 ∧ v.2 = 2 ∧
        ((u.1.val % 2 = 1 ∧ v.1.val = (u.1.val + 1) % (2 * k)) ∨
         (v.1.val % 2 = 1 ∧ u.1.val = (v.1.val + 1) % (2 * k)))) := by rfl

@[simp, grind =]
theorem triangleNecklace_adj {k : ℕ} {u v : Fin (2 * k) × Fin 3} :
    (triangleNecklace k).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      (u.2 = 0 ∧ v.2 = 0 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1) ∨
      (u.2 = 1 ∧ v.2 = 1 ∧ u.1.val / 2 = v.1.val / 2 ∧ u.1 ≠ v.1) ∨
      (u.2 = 2 ∧ v.2 = 2 ∧
        ((u.1.val % 2 = 1 ∧ v.1.val = (u.1.val + 1) % (2 * k)) ∨
         (v.1.val % 2 = 1 ∧ u.1.val = (v.1.val + 1) % (2 * k)))) := by rfl

instance instDecidableRelTriangleNecklaceAdj (k : ℕ) :
    DecidableRel (triangleNecklace k).Adj := fun _ _ ↦
  decidable_of_iff' _ triangleNecklace_adj

/-- The `i`-th triangle unit `T_i` inside `triangleNecklace k`. -/
def triangleNecklaceUnit (k : ℕ) (i : Fin (2 * k)) : Set (Fin (2 * k) × Fin 3) :=
  {u | u.1 = i}

theorem triangleNecklaceUnit_def (k : ℕ) (i : Fin (2 * k)) :
    triangleNecklaceUnit k i = {u | u.1 = i} := by rfl

@[simp, grind =]
theorem mem_triangleNecklaceUnit_iff {k : ℕ} {i : Fin (2 * k)} {u : Fin (2 * k) × Fin 3} :
    u ∈ triangleNecklaceUnit k i ↔ u.1 = i := by rfl

/-- The family `𝒯_cubic = {F_{2k} | k ≥ 1}` of triangle-necklaces. -/
def InTCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k ≥ 1, Nonempty (G ≃g triangleNecklace k)

theorem inTCubic_def {V : Type*} (G : SimpleGraph V) :
    InTCubic G = (∃ k ≥ 1, Nonempty (G ≃g triangleNecklace k)) := by rfl

@[simp, grind =]
theorem inTCubic_iff {V : Type*} {G : SimpleGraph V} :
    InTCubic G ↔ ∃ k ≥ 1, Nonempty (G ≃g triangleNecklace k) := by rfl

private lemma tri_adj_same {k : ℕ} {i : Fin (2 * k)} {s t : Fin 3} :
    (triangleNecklace k).Adj (i, s) (i, t) ↔ s ≠ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨rfl, h⟩⟩
  rcases h with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h3⟩
  · exact h
  · exact (h rfl).elim
  · exact (h rfl).elim
  · have hk : 1 ≤ k := by have := i.isLt; omega
    rcases h3 with ⟨_, hi⟩ | ⟨_, hi⟩ <;> exact absurd hi.symm (mod_add_one_ne (by omega) i.isLt)

private lemma neighborSet_triangleNecklace {k : ℕ} (hk : 1 ≤ k) (i : Fin (2 * k)) (t : Fin 3) :
    (triangleNecklace k).neighborSet (i, t) = match t with
      | 0 => {(i, 1), (i, 2), (triPartner0 i, 0)}
      | 1 => {(i, 0), (i, 2), (triPartner0 i, 1)}
      | 2 => {(i, 0), (i, 1), (triPartner2 hk i, 2)} := by
  fin_cases t <;> ext ⟨j, s⟩ <;>
    simp only [mem_neighborSet, triangleNecklace_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
  · fin_cases s <;> first | (simp [eq_comm]; done) | (rw [triPartner0_iff i j]; simp [eq_comm])
  · fin_cases s <;> first | (simp [eq_comm]; done) | (rw [triPartner0_iff i j]; simp [eq_comm])
  · fin_cases s <;> first | (simp [eq_comm]; done) | (rw [triPartner2_iff hk i j]; simp [eq_comm])

/-- For `k ≥ 1`, `triangleNecklace k` is connected. -/
theorem connected_triangleNecklace {k : ℕ} (hk : 1 ≤ k) : (triangleNecklace k).Connected where
  nonempty := ⟨(⟨0, by omega⟩, 0)⟩
  preconnected := by
    have hstep : ∀ i : Fin (2 * k), (triangleNecklace k).Reachable (i, 0)
        (⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩, 0) := fun i ↦ by
      let i' : Fin (2 * k) := ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hne : i' ≠ i := fun h ↦ mod_add_one_ne (by omega) i.isLt (congrArg Fin.val h)
      by_cases hi : i.val % 2 = 0
      · have hilt : i.val + 1 < 2 * k := by omega
        refine Adj.reachable (triangleNecklace_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl, ?_, hne.symm⟩)))
        dsimp only [i']; rw [Nat.mod_eq_of_lt hilt]; omega
      · refine ((tri_adj_same.mpr (by decide : (0 : Fin 3) ≠ 2)).reachable.trans ?_).trans
          (tri_adj_same.mpr (by decide : (2 : Fin 3) ≠ 0)).reachable
        exact Adj.reachable (by simp [triangleNecklace_adj]; omega)
    have hfrom0 : ∀ n : ℕ, (triangleNecklace k).Reachable
        (⟨0, by omega⟩, 0) (⟨n % (2 * k), Nat.mod_lt _ (by omega)⟩, 0) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hfin : (⟨(n + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨((n % (2 * k)) + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp [Nat.add_mod])
        exact hfin ▸ ih.trans (hstep ⟨n % (2 * k), Nat.mod_lt _ (by omega)⟩)
    have hto0 : ∀ u : Fin (2 * k) × Fin 3, (triangleNecklace k).Reachable u (u.1, 0) := by
      rintro ⟨i, t⟩
      fin_cases t <;> first
        | exact Reachable.rfl | exact (tri_adj_same.mpr (by decide)).reachable
    have h0to : ∀ u : Fin (2 * k) × Fin 3,
        (triangleNecklace k).Reachable (⟨0, by omega⟩, 0) u := fun u ↦
      ((Fin.ext (Nat.mod_eq_of_lt u.1.isLt) :
        (⟨u.1.val % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = u.1) ▸
        hfrom0 u.1.val).trans (hto0 u).symm
    exact fun u v ↦ (h0to u).symm.trans (h0to v)

/-- For `k ≥ 1`, `triangleNecklace k` is `3`-regular. -/
theorem isRegularOfDegree_triangleNecklace {k : ℕ} (hk : 1 ≤ k) :
    (triangleNecklace k).IsRegularOfDegree 3 := fun ⟨i, t⟩ ↦ by
  rw [← (triangleNecklace k).ncard_neighborSet (i, t), neighborSet_triangleNecklace hk i t]
  fin_cases t <;> rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- For `k ≥ 1`, `triangleNecklace k` is claw-free. -/
theorem isClawFree_triangleNecklace {k : ℕ} (hk : 1 ≤ k) : (triangleNecklace k).IsClawFree := by
  refine isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
    (fun v ↦ by
      rw [(triangleNecklace k).ncard_neighborSet v, isRegularOfDegree_triangleNecklace hk v]) ?_
  rintro ⟨i, t⟩
  fin_cases t <;> first
    | exact ⟨(i, 1), (i, 2), tri_adj_same.mpr (by decide),
        tri_adj_same.mpr (by decide), tri_adj_same.mpr (by decide)⟩
    | exact ⟨(i, 0), (i, 2), tri_adj_same.mpr (by decide),
        tri_adj_same.mpr (by decide), tri_adj_same.mpr (by decide)⟩
    | exact ⟨(i, 0), (i, 1), tri_adj_same.mpr (by decide),
        tri_adj_same.mpr (by decide), tri_adj_same.mpr (by decide)⟩

/-- For every `k`, `triangleNecklace k` has `6k` vertices and is not isomorphic to `K₄`. -/
theorem isEmpty_iso_completeGraph_fin_four_triangleNecklace {k : ℕ} :
    IsEmpty (triangleNecklace k ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega⟩

private lemma isTriangleUnit_triangleNecklaceUnit {k : ℕ} (i : Fin (2 * k)) :
    IsTriangleUnit (triangleNecklace k) (triangleNecklaceUnit k i) := by
  refine isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
    ⟨(i, 0), (i, 1), (i, 2), pair_snd_ne3 (by decide), pair_snd_ne3 (by decide),
      pair_snd_ne3 (by decide), ?_, tri_adj_same.mpr (by decide),
      tri_adj_same.mpr (by decide), tri_adj_same.mpr (by decide)⟩)
  ext ⟨j, s⟩
  simp only [mem_triangleNecklaceUnit_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  exact ⟨fun h ↦ h ▸ by fin_cases s <;> simp,
    fun h ↦ by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl⟩

private lemma isDeltaDPartition_triangleNecklaceUnit {k : ℕ} :
    IsDeltaDPartition (triangleNecklace k) (Set.range (triangleNecklaceUnit k)) := by
  rw [isDeltaDPartition_iff]
  refine ⟨⟨?_, ?_⟩, fun U ⟨i, hi⟩ ↦ hi ▸ Or.inl (isTriangleUnit_triangleNecklaceUnit i)⟩
  · rintro ⟨i, hi⟩; exact Set.Nonempty.ne_empty ⟨(i, 0), rfl⟩ hi
  · rintro ⟨i, t⟩
    exact ⟨triangleNecklaceUnit k i, ⟨⟨i, rfl⟩, rfl⟩,
      fun U ⟨hU, hm⟩ ↦ by obtain ⟨j, rfl⟩ := hU; exact congrArg (triangleNecklaceUnit k) hm.symm⟩

/-- The canonical units of `triangleNecklace k` (`k ≥ 1`) are the `2k` triangles
`triangleNecklaceUnit k i`. -/
theorem units_triangleNecklace {k : ℕ} (hk : 1 ≤ k) :
    units (triangleNecklace k) = Set.range (triangleNecklaceUnit k) :=
  (eq_units_of_isDeltaDPartition (isRegularOfDegree_triangleNecklace hk)
    isDeltaDPartition_triangleNecklaceUnit).symm

/-- Every unit of `triangleNecklace k` (`k ≥ 1`) is a triangle-unit. -/
theorem triangleUnits_triangleNecklace {k : ℕ} (hk : 1 ≤ k) :
    triangleUnits (triangleNecklace k) = Set.range (triangleNecklaceUnit k) := by
  ext U
  simp only [mem_triangleUnits_iff, units_triangleNecklace hk]
  exact ⟨And.left, fun ⟨i, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ isTriangleUnit_triangleNecklaceUnit i⟩⟩

/-- `triangleNecklace k` (`k ≥ 1`) has no diamond-units. -/
theorem diamondUnits_triangleNecklace_eq_empty {k : ℕ} (hk : 1 ≤ k) :
    diamondUnits (triangleNecklace k) = ∅ := by
  ext U
  simp only [mem_diamondUnits_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hU hdia
  have htri : U ∈ triangleUnits (triangleNecklace k) := by
    rw [triangleUnits_triangleNecklace hk, ← units_triangleNecklace hk]; exact hU
  exact Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits (triangleNecklace k))
    htri (mem_diamondUnits_iff.mpr ⟨hU, hdia⟩)

/-- `triangleNecklace k` (`k ≥ 1`) has exactly `2k` units. -/
theorem unitCount_triangleNecklace {k : ℕ} (hk : 1 ≤ k) :
    unitCount (triangleNecklace k) = 2 * k := by
  rw [unitCount_def, units_triangleNecklace hk, Set.ncard_range_of_injective, Nat.card_fin]
  intro i j hij
  exact Eq.mp (congrArg ((i, 0) ∈ ·) hij) rfl

/-- The triangular prism `F₂` (`triangleNecklace 1`) is isomorphic to `K₃ □ K₂`. -/
theorem triangleNecklace_one_iso_boxProd :
    Nonempty (triangleNecklace 1 ≃g completeGraph (Fin 3) □ completeGraph (Fin 2)) := by
  let φ : Fin (2 * 1) × Fin 3 → Fin 3 × Fin 2 := fun (i, t) ↦ (t, ⟨i.val, by omega⟩)
  let ψ : Fin 3 × Fin 2 → Fin (2 * 1) × Fin 3 := fun (t, j) ↦ (⟨j.val, by omega⟩, t)
  refine ⟨{
    toFun := φ
    invFun := ψ
    left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext rfl) rfl
    right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Fin.ext rfl)
    map_rel_iff' := fun {u v} ↦ ?_ }⟩
  rcases u with ⟨i₁, t₁⟩; rcases v with ⟨i₂, t₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases t₁ <;> fin_cases t₂ <;>
    simp [φ, triangleNecklace_adj, boxProd_adj]

end TriangleNecklace

/-! ### 3. Triangle-Diamond-Necklaces `triangleDiamondNecklace k` (`H_{2k}`) and `InHCubic` -/

section TriangleDiamondNecklace

/-- The triangle-diamond-necklace `H_{2k}` (`k ≥ 2`) on `(Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)`,
with triangles `T_i = {x_i, y_i, z_i}`, diamonds `D_j = {a_j, b_j, c_j, d_j}` (missing `a_j b_j`),
edges `x_{2j} a_j` and `x_{2j+1} b_j`, and shifted edges `y_i z_{(i+2) mod 2k}`. -/
def triangleDiamondNecklace (k : ℕ) :
    SimpleGraph ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) where
  Adj u v := match u, v with
    | Sum.inl (i₁, t₁), Sum.inl (i₂, t₂) =>
        (i₁ = i₂ ∧ t₁ ≠ t₂) ∨
        (t₁ = 1 ∧ t₂ = 2 ∧ i₂.val = (i₁.val + 2) % (2 * k)) ∨
        (t₂ = 1 ∧ t₁ = 2 ∧ i₁.val = (i₂.val + 2) % (2 * k))
    | Sum.inr (j₁, d₁), Sum.inr (j₂, d₂) =>
        j₁ = j₂ ∧ d₁ ≠ d₂ ∧ ¬ ((d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 0))
    | Sum.inl (i, t), Sum.inr (j, d) =>
        t = 0 ∧ ((d = 0 ∧ i.val = 2 * j.val) ∨ (d = 1 ∧ i.val = 2 * j.val + 1))
    | Sum.inr (j, d), Sum.inl (i, t) =>
        t = 0 ∧ ((d = 0 ∧ i.val = 2 * j.val) ∨ (d = 1 ∧ i.val = 2 * j.val + 1))
  symm := ⟨fun u v h ↦ by
    rcases u with ⟨i₁, t₁⟩ | ⟨j₁, d₁⟩ <;> rcases v with ⟨i₂, t₂⟩ | ⟨j₂, d₂⟩
    · rcases h with ⟨h1, h2⟩ | h2 | h2
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h2)
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, by tauto⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with ⟨i, t⟩ | ⟨j, d⟩
    · rcases h with ⟨_, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · exact h2 rfl
      · exact absurd (h1.symm.trans h2) (by decide)
      · exact absurd (h1.symm.trans h2) (by decide)
    · exact h.2.1 rfl⟩

theorem triangleDiamondNecklace_def (k : ℕ) :
    (triangleDiamondNecklace k).Adj = fun u v ↦ match u, v with
      | Sum.inl (i₁, t₁), Sum.inl (i₂, t₂) =>
          (i₁ = i₂ ∧ t₁ ≠ t₂) ∨
          (t₁ = 1 ∧ t₂ = 2 ∧ i₂.val = (i₁.val + 2) % (2 * k)) ∨
          (t₂ = 1 ∧ t₁ = 2 ∧ i₁.val = (i₂.val + 2) % (2 * k))
      | Sum.inr (j₁, d₁), Sum.inr (j₂, d₂) =>
          j₁ = j₂ ∧ d₁ ≠ d₂ ∧ ¬ ((d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 0))
      | Sum.inl (i, t), Sum.inr (j, d) =>
          t = 0 ∧ ((d = 0 ∧ i.val = 2 * j.val) ∨ (d = 1 ∧ i.val = 2 * j.val + 1))
      | Sum.inr (j, d), Sum.inl (i, t) =>
          t = 0 ∧ ((d = 0 ∧ i.val = 2 * j.val) ∨ (d = 1 ∧ i.val = 2 * j.val + 1)) := by rfl

@[simp, grind =]
theorem triangleDiamondNecklace_adj {k : ℕ}
    {u v : (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)} :
    (triangleDiamondNecklace k).Adj u v ↔ match u, v with
      | Sum.inl (i₁, t₁), Sum.inl (i₂, t₂) =>
          (i₁ = i₂ ∧ t₁ ≠ t₂) ∨
          (t₁ = 1 ∧ t₂ = 2 ∧ i₂.val = (i₁.val + 2) % (2 * k)) ∨
          (t₂ = 1 ∧ t₁ = 2 ∧ i₁.val = (i₂.val + 2) % (2 * k))
      | Sum.inr (j₁, d₁), Sum.inr (j₂, d₂) =>
          j₁ = j₂ ∧ d₁ ≠ d₂ ∧ ¬ ((d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 0))
      | Sum.inl (i, t), Sum.inr (j, d) =>
          t = 0 ∧ ((d = 0 ∧ i.val = 2 * j.val) ∨ (d = 1 ∧ i.val = 2 * j.val + 1))
      | Sum.inr (j, d), Sum.inl (i, t) =>
          t = 0 ∧ ((d = 0 ∧ i.val = 2 * j.val) ∨ (d = 1 ∧ i.val = 2 * j.val + 1)) := by rfl

instance instDecidableRelTriangleDiamondNecklaceAdj (k : ℕ) :
    DecidableRel (triangleDiamondNecklace k).Adj
  | Sum.inl (_, _), Sum.inl (_, _) => decidable_of_iff' _ triangleDiamondNecklace_adj
  | Sum.inr (_, _), Sum.inr (_, _) => decidable_of_iff' _ triangleDiamondNecklace_adj
  | Sum.inl (_, _), Sum.inr (_, _) => decidable_of_iff' _ triangleDiamondNecklace_adj
  | Sum.inr (_, _), Sum.inl (_, _) => decidable_of_iff' _ triangleDiamondNecklace_adj

/-- The `i`-th triangle unit `T_i` inside `triangleDiamondNecklace k`. -/
def triangleDiamondNecklaceTri (k : ℕ) (i : Fin (2 * k)) :
    Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) :=
  Sum.inl '' {u | u.1 = i}

theorem triangleDiamondNecklaceTri_def (k : ℕ) (i : Fin (2 * k)) :
    triangleDiamondNecklaceTri k i = Sum.inl '' {u | u.1 = i} := by rfl

@[simp, grind =]
theorem mem_triangleDiamondNecklaceTri_iff {k : ℕ} {i : Fin (2 * k)}
    {u : (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)} :
    u ∈ triangleDiamondNecklaceTri k i ↔ ∃ t : Fin 3, u = Sum.inl (i, t) := by
  simp only [triangleDiamondNecklaceTri, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, t⟩, ha, heq⟩ ↦ ⟨t, ha ▸ heq.symm⟩, fun ⟨t, heq⟩ ↦ ⟨(i, t), rfl, heq.symm⟩⟩

/-- The `j`-th diamond unit `D_j` inside `triangleDiamondNecklace k`. -/
def triangleDiamondNecklaceDia (k : ℕ) (j : Fin k) :
    Set ((Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)) :=
  Sum.inr '' {u | u.1 = j}

theorem triangleDiamondNecklaceDia_def (k : ℕ) (j : Fin k) :
    triangleDiamondNecklaceDia k j = Sum.inr '' {u | u.1 = j} := by rfl

@[simp, grind =]
theorem mem_triangleDiamondNecklaceDia_iff {k : ℕ} {j : Fin k}
    {u : (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4)} :
    u ∈ triangleDiamondNecklaceDia k j ↔ ∃ d : Fin 4, u = Sum.inr (j, d) := by
  simp only [triangleDiamondNecklaceDia, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, d⟩, ha, heq⟩ ↦ ⟨d, ha ▸ heq.symm⟩, fun ⟨d, heq⟩ ↦ ⟨(j, d), rfl, heq.symm⟩⟩

/-- The family `ℋ_cubic = {H_{2k} | k ≥ 2}` of triangle-diamond-necklaces. -/
def InHCubic {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k ≥ 2, Nonempty (G ≃g triangleDiamondNecklace k)

theorem inHCubic_def {V : Type*} (G : SimpleGraph V) :
    InHCubic G = (∃ k ≥ 2, Nonempty (G ≃g triangleDiamondNecklace k)) := by rfl

@[simp, grind =]
theorem inHCubic_iff {V : Type*} {G : SimpleGraph V} :
    InHCubic G ↔ ∃ k ≥ 2, Nonempty (G ≃g triangleDiamondNecklace k) := by rfl

private lemma td_adj_tri_same {k : ℕ} {i : Fin (2 * k)} {s t : Fin 3} :
    (triangleDiamondNecklace k).Adj (Sum.inl (i, s)) (Sum.inl (i, t)) ↔ s ≠ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ triangleDiamondNecklace_adj.mpr (Or.inl ⟨rfl, h⟩)⟩
  simp only [triangleDiamondNecklace_adj] at h
  rcases h with ⟨_, h⟩ | ⟨hs, ht, _⟩ | ⟨ht, hs, _⟩
  · exact h
  · intro hst; rw [hst, ht] at hs; exact absurd hs (by decide)
  · intro hst; rw [hst, ht] at hs; exact absurd hs (by decide)

private lemma td_adj_dia_same {k : ℕ} {j : Fin k} {s t : Fin 4} :
    (triangleDiamondNecklace k).Adj (Sum.inr (j, s)) (Sum.inr (j, t)) ↔
      s ≠ t ∧ ¬ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  simp [triangleDiamondNecklace_adj]

private lemma neighborSet_triangleDiamondNecklace_inl {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (2 * k)) (t : Fin 3) :
    (triangleDiamondNecklace k).neighborSet (Sum.inl (i, t)) = match t with
      | 0 => {Sum.inl (i, 1), Sum.inl (i, 2),
          Sum.inr (⟨i.val / 2, by omega⟩, if i.val % 2 = 0 then 0 else 1)}
      | 1 => {Sum.inl (i, 0), Sum.inl (i, 2),
          Sum.inl (⟨(i.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩, 2)}
      | 2 => {Sum.inl (i, 0), Sum.inl (i, 1),
          Sum.inl (⟨(i.val + 2 * k - 2) % (2 * k), Nat.mod_lt _ (by omega)⟩, 1)} := by
  fin_cases t <;> ext (⟨i', s⟩ | ⟨j, d⟩) <;>
    simp only [mem_neighborSet, triangleDiamondNecklace_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq]
  · fin_cases s <;> simp [eq_comm]
  · rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
      fin_cases d <;> simp [Fin.ext_iff, hi, even_div_two_iff, odd_div_two_iff]
  · fin_cases s <;> simp [eq_comm, Fin.ext_iff]
  · simp
  · fin_cases s <;> simp [eq_comm, Fin.ext_iff, add_two_mod_eq_iff i' i]
  · simp

private lemma neighborSet_triangleDiamondNecklace_inr {k : ℕ}
    (j : Fin k) (d : Fin 4) :
    (triangleDiamondNecklace k).neighborSet (Sum.inr (j, d)) = match d with
      | 0 => {Sum.inr (j, 2), Sum.inr (j, 3), Sum.inl (⟨2 * j.val, by omega⟩, 0)}
      | 1 => {Sum.inr (j, 2), Sum.inr (j, 3), Sum.inl (⟨2 * j.val + 1, by omega⟩, 0)}
      | 2 => {Sum.inr (j, 0), Sum.inr (j, 1), Sum.inr (j, 3)}
      | 3 => {Sum.inr (j, 0), Sum.inr (j, 1), Sum.inr (j, 2)} := by
  fin_cases d <;> ext (⟨i, t⟩ | ⟨j', s⟩) <;>
    simp only [mem_neighborSet, triangleDiamondNecklace_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] <;>
    first | (fin_cases t <;> simp [Fin.ext_iff, eq_comm]) | (fin_cases s <;> simp [eq_comm])

/-- For `k ≥ 2`, `triangleDiamondNecklace k` is connected. -/
theorem connected_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).Connected where
  nonempty := ⟨Sum.inl (⟨0, by omega⟩, 0)⟩
  preconnected := by
    let G := triangleDiamondNecklace k
    have hstep2 : ∀ i : Fin (2 * k), G.Reachable (Sum.inl (i, 0))
        (Sum.inl (⟨(i.val + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩, 0)) := fun i ↦
      ((td_adj_tri_same.mpr (by decide : (0 : Fin 3) ≠ 1)).reachable.trans
        (Adj.reachable (triangleDiamondNecklace_adj.mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))).trans
        (td_adj_tri_same.mpr (by decide : (2 : Fin 3) ≠ 0)).reachable
    have heven : ∀ n : ℕ, G.Reachable (Sum.inl (⟨0, by omega⟩, 0))
        (Sum.inl (⟨(2 * n) % (2 * k), Nat.mod_lt _ (by omega)⟩, 0)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hfin : (⟨(2 * (n + 1)) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
            ⟨((2 * n) % (2 * k) + 2) % (2 * k), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by simp [mul_add, Nat.add_mod])
        exact hfin ▸ ih.trans (hstep2 ⟨(2 * n) % (2 * k), Nat.mod_lt _ (by omega)⟩)
    have h02 : ∀ j : Fin k, G.Adj (Sum.inr (j, 0)) (Sum.inr (j, 2)) :=
      fun _ ↦ td_adj_dia_same.mpr (by decide)
    have h21 : ∀ j : Fin k, G.Adj (Sum.inr (j, 2)) (Sum.inr (j, 1)) :=
      fun _ ↦ td_adj_dia_same.mpr (by decide)
    have hodd : ∀ j : Fin k, G.Reachable (Sum.inl (⟨2 * j.val, by omega⟩, 0))
        (Sum.inl (⟨2 * j.val + 1, by omega⟩, 0)) := fun j ↦ by
      have e1 : G.Adj (Sum.inl (⟨2 * j.val, by omega⟩, 0)) (Sum.inr (j, 0)) := by
        simp [G, triangleDiamondNecklace_adj]
      have e4 : G.Adj (Sum.inr (j, 1)) (Sum.inl (⟨2 * j.val + 1, by omega⟩, 0)) := by
        simp [G, triangleDiamondNecklace_adj]
      exact ((e1.reachable.trans (h02 j).reachable).trans (h21 j).reachable).trans e4.reachable
    have h0inl : ∀ i : Fin (2 * k), G.Reachable (Sum.inl (⟨0, by omega⟩, 0)) (Sum.inl (i, 0)) := by
      intro i
      let j : Fin k := ⟨i.val / 2, by omega⟩
      have hmodj : (⟨(2 * j.val) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) =
          ⟨2 * j.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hj2 : G.Reachable (Sum.inl (⟨0, by omega⟩, 0)) (Sum.inl (⟨2 * j.val, by omega⟩, 0)) :=
        hmodj ▸ heven j.val
      rcases Nat.mod_two_eq_zero_or_one i.val with h0 | h1
      · exact (Fin.ext (by dsimp [j]; omega) : (⟨2 * j.val, by omega⟩ : Fin (2 * k)) = i) ▸ hj2
      · exact (Fin.ext (by dsimp [j]; omega) :
          (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = i) ▸ hj2.trans (hodd j)
    have h0to : ∀ u : (Fin (2 * k) × Fin 3) ⊕ (Fin k × Fin 4),
        G.Reachable (Sum.inl (⟨0, by omega⟩, 0)) u := by
      rintro (⟨i, t⟩ | ⟨j, d⟩)
      · refine (h0inl i).trans ?_
        fin_cases t <;> first
          | exact Reachable.rfl | exact (td_adj_tri_same.mpr (by decide)).reachable
      · have e1 : G.Adj (Sum.inl (⟨2 * j.val, by omega⟩, 0)) (Sum.inr (j, 0)) := by
          simp [G, triangleDiamondNecklace_adj]
        refine ((h0inl ⟨2 * j.val, by omega⟩).trans e1.reachable).trans ?_
        fin_cases d <;> first
          | exact Reachable.rfl | exact (td_adj_dia_same.mpr (by decide)).reachable
          | exact (h02 j).reachable.trans (h21 j).reachable
    exact fun u v ↦ (h0to u).symm.trans (h0to v)

/-- For `k ≥ 2`, `triangleDiamondNecklace k` is `3`-regular. -/
theorem isRegularOfDegree_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).IsRegularOfDegree 3 := by
  rintro (⟨i, t⟩ | ⟨j, d⟩)
  · rw [← (triangleDiamondNecklace k).ncard_neighborSet _,
      neighborSet_triangleDiamondNecklace_inl hk i t]
    fin_cases t
    · rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
    · have hne := mod_add_two_ne (by omega : 4 ≤ 2 * k) i.isLt
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp [Fin.ext_iff, hne.symm])]
    · have hne : (i.val + 2 * k - 2) % (2 * k) ≠ i.val := fun h ↦
        mod_add_two_ne (by omega : 4 ≤ 2 * k) i.isLt ((add_two_mod_eq_iff i i).mpr h.symm).symm
      rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp [Fin.ext_iff, hne.symm])]
  · rw [← (triangleDiamondNecklace k).ncard_neighborSet _,
      neighborSet_triangleDiamondNecklace_inr j d]
    fin_cases d <;> rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- For `k ≥ 2`, `triangleDiamondNecklace k` is claw-free. -/
theorem isClawFree_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (triangleDiamondNecklace k).IsClawFree := by
  refine isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
    (fun v ↦ by
      rw [(triangleDiamondNecklace k).ncard_neighborSet v,
        isRegularOfDegree_triangleDiamondNecklace hk v]) ?_
  rintro (⟨i, t⟩ | ⟨j, d⟩)
  · fin_cases t <;> first
      | exact ⟨Sum.inl (i, 1), Sum.inl (i, 2), td_adj_tri_same.mpr (by decide),
          td_adj_tri_same.mpr (by decide), td_adj_tri_same.mpr (by decide)⟩
      | exact ⟨Sum.inl (i, 0), Sum.inl (i, 2), td_adj_tri_same.mpr (by decide),
          td_adj_tri_same.mpr (by decide), td_adj_tri_same.mpr (by decide)⟩
      | exact ⟨Sum.inl (i, 0), Sum.inl (i, 1), td_adj_tri_same.mpr (by decide),
          td_adj_tri_same.mpr (by decide), td_adj_tri_same.mpr (by decide)⟩
  · fin_cases d <;> first
      | exact ⟨Sum.inr (j, 2), Sum.inr (j, 3), td_adj_dia_same.mpr (by decide),
          td_adj_dia_same.mpr (by decide), td_adj_dia_same.mpr (by decide)⟩
      | exact ⟨Sum.inr (j, 0), Sum.inr (j, 3), td_adj_dia_same.mpr (by decide),
          td_adj_dia_same.mpr (by decide), td_adj_dia_same.mpr (by decide)⟩
      | exact ⟨Sum.inr (j, 0), Sum.inr (j, 2), td_adj_dia_same.mpr (by decide),
          td_adj_dia_same.mpr (by decide), td_adj_dia_same.mpr (by decide)⟩

/-- For every `k`, `triangleDiamondNecklace k` has `10k` vertices and is not isomorphic to `K₄`. -/
theorem isEmpty_iso_completeGraph_fin_four_triangleDiamondNecklace {k : ℕ} :
    IsEmpty (triangleDiamondNecklace k ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega⟩

private lemma isTriangleUnit_tdTri {k : ℕ} (i : Fin (2 * k)) :
    IsTriangleUnit (triangleDiamondNecklace k) (triangleDiamondNecklaceTri k i) := by
  refine isTriangleUnit_iff_isTriangleIn.mpr (isTriangleIn_iff_exists_three.mpr
    ⟨Sum.inl (i, 0), Sum.inl (i, 1), Sum.inl (i, 2), by simp, by simp, by simp, ?_,
      td_adj_tri_same.mpr (by decide), td_adj_tri_same.mpr (by decide),
      td_adj_tri_same.mpr (by decide)⟩)
  ext (⟨i', s⟩ | ⟨j', d⟩) <;> simp only [mem_triangleDiamondNecklaceTri_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq]
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ h1 ▸ by fin_cases t <;> simp [h2],
      fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩⟩
  · simp

private lemma isDiamondUnit_tdDia {k : ℕ} (j : Fin k) :
    IsDiamondUnit (triangleDiamondNecklace k) (triangleDiamondNecklaceDia k j) := by
  refine isDiamondUnit_iff_exists.mpr
    ⟨Sum.inr (j, 0), Sum.inr (j, 1), Sum.inr (j, 2), Sum.inr (j, 3),
      by simp, by simp, by simp, by simp, by simp, by simp, ?_,
      fun h ↦ by simp at h, td_adj_dia_same.mpr (by decide), td_adj_dia_same.mpr (by decide),
      td_adj_dia_same.mpr (by decide), td_adj_dia_same.mpr (by decide),
      td_adj_dia_same.mpr (by decide)⟩
  ext (⟨i', s⟩ | ⟨j', d⟩) <;> simp only [mem_triangleDiamondNecklaceDia_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq]
  · simp
  · exact ⟨fun ⟨t, h1, h2⟩ ↦ h1 ▸ by fin_cases t <;> simp [h2],
      fun h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, rfl⟩⟩

private lemma isDeltaDPartition_triangleDiamondNecklace {k : ℕ} :
    IsDeltaDPartition (triangleDiamondNecklace k)
      (Set.range (triangleDiamondNecklaceTri k) ∪ Set.range (triangleDiamondNecklaceDia k)) := by
  rw [isDeltaDPartition_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact Set.Nonempty.ne_empty ⟨Sum.inl (i, 0), by simp⟩ hi
    · exact Set.Nonempty.ne_empty ⟨Sum.inr (j, 0), by simp⟩ hj
  · rintro (⟨i, t⟩ | ⟨j, d⟩)
    · refine ⟨triangleDiamondNecklaceTri k i, ⟨Or.inl ⟨i, rfl⟩, by simp⟩, ?_⟩
      rintro U (⟨⟨i', rfl⟩ | ⟨j', rfl⟩, hm⟩)
      · simp only [mem_triangleDiamondNecklaceTri_iff, Sum.inl.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl, _⟩ := hm; rfl
      · simp at hm
    · refine ⟨triangleDiamondNecklaceDia k j, ⟨Or.inr ⟨j, rfl⟩, by simp⟩, ?_⟩
      rintro U (⟨⟨i', rfl⟩ | ⟨j', rfl⟩, hm⟩)
      · simp at hm
      · simp only [mem_triangleDiamondNecklaceDia_iff, Sum.inr.injEq, Prod.mk.injEq] at hm
        obtain ⟨_, rfl, _⟩ := hm; rfl
  · rintro U (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact Or.inl (isTriangleUnit_tdTri i)
    · exact Or.inr (isDiamondUnit_tdDia j)

/-- The canonical units of `triangleDiamondNecklace k` (`k ≥ 2`) are the `2k` triangles
`triangleDiamondNecklaceTri k i` and `k` diamonds `triangleDiamondNecklaceDia k j`. -/
theorem units_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    units (triangleDiamondNecklace k) =
      Set.range (triangleDiamondNecklaceTri k) ∪ Set.range (triangleDiamondNecklaceDia k) :=
  (eq_units_of_isDeltaDPartition (isRegularOfDegree_triangleDiamondNecklace hk)
    isDeltaDPartition_triangleDiamondNecklace).symm

/-- The triangle-units of `triangleDiamondNecklace k` (`k ≥ 2`) are precisely
`triangleDiamondNecklaceTri k i`. -/
theorem triangleUnits_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    triangleUnits (triangleDiamondNecklace k) = Set.range (triangleDiamondNecklaceTri k) := by
  ext U
  simp only [mem_triangleUnits_iff, units_triangleDiamondNecklace hk]
  constructor
  · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, htri⟩
    · exact ⟨i, rfl⟩
    · have hcl := (isTriangleIn_iff.mp (isTriangleUnit_iff_isTriangleIn.mp htri)).2
      exact absurd (hcl (by simp : Sum.inr (j, 0) ∈ triangleDiamondNecklaceDia k j)
        (by simp : Sum.inr (j, 1) ∈ triangleDiamondNecklaceDia k j) (by simp)) (by simp)
  · rintro ⟨i, rfl⟩
    exact ⟨Or.inl ⟨i, rfl⟩, isTriangleUnit_tdTri i⟩

/-- The diamond-units of `triangleDiamondNecklace k` (`k ≥ 2`) are precisely
`triangleDiamondNecklaceDia k j`. -/
theorem diamondUnits_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    diamondUnits (triangleDiamondNecklace k) = Set.range (triangleDiamondNecklaceDia k) := by
  ext U
  simp only [mem_diamondUnits_iff, units_triangleDiamondNecklace hk]
  constructor
  · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, hdia⟩
    · have htri : triangleDiamondNecklaceTri k i ∈ triangleUnits (triangleDiamondNecklace k) := by
        rw [triangleUnits_triangleDiamondNecklace hk]; exact ⟨i, rfl⟩
      exact absurd (mem_diamondUnits_iff.mpr
        ⟨units_triangleDiamondNecklace hk ▸ Or.inl ⟨i, rfl⟩, hdia⟩)
        (Set.disjoint_left.mp (disjoint_triangleUnits_diamondUnits _) htri)
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Or.inr ⟨j, rfl⟩, isDiamondUnit_tdDia j⟩

/-- `triangleDiamondNecklace k` (`k ≥ 2`) has exactly `2k` triangle-units. -/
theorem ncard_triangleUnits_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (triangleUnits (triangleDiamondNecklace k)).ncard = 2 * k := by
  rw [triangleUnits_triangleDiamondNecklace hk, Set.ncard_range_of_injective, Nat.card_fin]
  intro i₁ i₂ h; simpa using congrArg (Sum.inl (i₁, 0) ∈ ·) h

/-- `triangleDiamondNecklace k` (`k ≥ 2`) has exactly `k` diamond-units. -/
theorem ncard_diamondUnits_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (diamondUnits (triangleDiamondNecklace k)).ncard = k := by
  rw [diamondUnits_triangleDiamondNecklace hk, Set.ncard_range_of_injective, Nat.card_fin]
  intro j₁ j₂ h; simpa using congrArg (Sum.inr (j₁, 0) ∈ ·) h

/-- `triangleDiamondNecklace k` (`k ≥ 2`) has exactly `3k` units in total. -/
theorem unitCount_triangleDiamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    unitCount (triangleDiamondNecklace k) = 3 * k := by
  rw [unitCount_eq_add (connected_triangleDiamondNecklace hk)
    (isClawFree_triangleDiamondNecklace hk) (isRegularOfDegree_triangleDiamondNecklace hk)
    isEmpty_iso_completeGraph_fin_four_triangleDiamondNecklace,
    ncard_triangleUnits_triangleDiamondNecklace hk,
    ncard_diamondUnits_triangleDiamondNecklace hk]
  omega

end TriangleDiamondNecklace

end Papers.arxiv_2411_14889

end
