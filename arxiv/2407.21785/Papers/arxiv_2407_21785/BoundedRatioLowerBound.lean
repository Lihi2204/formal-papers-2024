module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naveen Durvasula, Tim Roughgarden, "Robust
   Restaking Networks", arXiv:2407.21785, https://arxiv.org/abs/2407.21785. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21785.LocalSecurity
public import Papers.arxiv_2407_21785.LongCascades

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Profit-Stake Ratio Lower Bounds and Non-Vacuity Witnesses

This module formalizes Appendix A (`clm:proper` and `thm:localtight2`, `main.tex:1060-1111`) of
Naveen Durvasula and Tim Roughgarden, *Robust Restaking Networks* (`arXiv:2407.21785`), together
with unconditional non-degenerate joint-hypothesis witnesses for the main global, local, and
cascade-length theorems.

## Main results

- `boundedRatioGraph`: explicit connected cyclic bipartite restaking graph on `6N` validators and
  `3N` services (`N` services of degree `6` and `2N` services of degree `3`).
- `boundedRatioGraph_proper_coalition_stake_ge` (Claim `clm:proper`, `main.tex:1077-1094`): every
  attacking coalition `(A, B)` with `(A, B) ≠ (S, V)` and `(A, B) ≠ (∅, ∅)` satisfies
  `σ_B ≥ π_A + 1`, plus counterexample `boundedRatioGraph_empty_coalition_violates_margin` for
  `(A, B) = (∅, ∅)`.
- `exists_boundedRatio_eigenLayer_worstCaseLoss_eq_one` (Theorem `thm:localtight2`,
  `main.tex:1064-1111`): for any `0 < ε < 1`, there exists a secure EigenLayer-compliant graph
  with `max_{(s, v) ∈ S × V} π_s / σ_v = 2`, proper coalitions `C ⊂ S` with `R_0(C, G) = 1`, and
  `R_ψ(S, G) = 1` for all `ψ ≥ ε`.
- Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for `thm:slack`,
  `cor:ELslack`, `thm:local`, `cor:local`, and `thm:length`.
-/

public section

namespace Papers.arxiv_2407_21785

open RestakingGraph

section BoundedRatioConstruction

/-- Index of the unique degree-`6` service (`∈ {0, ..., N - 1}`) adjacent to validator `v`. -/
def s6Of (v : ℕ) : ℕ := v / 6

/-- Index of the unique degree-`3` service (`∈ {N, ..., 3N - 1}`) adjacent to validator `v` in
the shift-by-1 cyclic partition of `Finset.range (6 * N)`. -/
def s3Of (N v : ℕ) : ℕ := N + ((v + 6 * N - 1) % (6 * N)) / 3

/-- Explicit connected bipartite restaking graph from Appendix A (`main.tex:1072-1076`) with
`n = 6N` validators of unit stake and `3N` services of profit `2` and threshold `1`. -/
def boundedRatioGraph (N : ℕ) (hN : 1 ≤ N) : RestakingGraph ℕ ℕ where
  services := Finset.range (3 * N)
  validators := Finset.range (6 * N)
  edges :=
    (Finset.range (6 * N)).image (fun v ↦ (s6Of v, v)) ∪
      (Finset.range (6 * N)).image (fun v ↦ (s3Of N v, v))
  mem_services_of_mem_edges := by
    intro s v h
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
    rcases h with ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Finset.mem_range] at hw ⊢
      dsimp [s6Of]
      omega
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [Finset.mem_range] at hw ⊢
      dsimp [s3Of]
      have hmod : (w + 6 * N - 1) % (6 * N) < 6 * N := Nat.mod_lt _ (by omega)
      omega
  mem_validators_of_mem_edges := by
    intro s v h
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at h
    rcases h with ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩
    · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact hw
    · rcases Prod.mk.inj heq with ⟨_, rfl⟩; exact hw
  pi := fun _ ↦ 2
  sigma := fun _ ↦ 1
  alpha := fun _ ↦ 1
  pi_nonneg := by intro _ _; norm_num
  sigma_nonneg := by intro _ _; norm_num
  alpha_pos := by intro _ _; norm_num
  alpha_le_one := by intro _ _; norm_num

/-- Edge membership characterization for `boundedRatioGraph`. -/
private theorem mem_boundedRatioGraph_edges (N : ℕ) (hN : 1 ≤ N) {s v : ℕ} :
    (s, v) ∈ (boundedRatioGraph N hN).edges ↔ v < 6 * N ∧ (s = s6Of v ∨ s = s3Of N v) := by
  simp only [boundedRatioGraph, Finset.mem_union, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro (⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩)
    · exact ⟨hw, Or.inl rfl⟩
    · exact ⟨hw, Or.inr rfl⟩
  · rintro ⟨hv, rfl | rfl⟩
    · exact Or.inl ⟨v, hv, rfl, rfl⟩
    · exact Or.inr ⟨v, hv, rfl, rfl⟩

/-- Every validator `v < 6N` is adjacent to `{s6Of v, s3Of N v}`. -/
private theorem boundedRatioGraph_validatorNeighbors (N : ℕ) (hN : 1 ≤ N) {v : ℕ}
    (hv : v < 6 * N) :
    (boundedRatioGraph N hN).validatorNeighbors {v} = {s6Of v, s3Of N v} := by
  ext s
  rw [mem_validatorNeighbors_singleton, mem_boundedRatioGraph_edges,
    Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hv, h⟩⟩

/-- For `v < 6N`, `s6Of v < N ≤ s3Of N v`, so the two adjacent services are distinct. -/
private theorem s6Of_lt_s3Of (N : ℕ) {v : ℕ} (hv : v < 6 * N) : s6Of v < s3Of N v := by
  dsimp [s6Of, s3Of]
  omega

/-- Each degree-`6` service `i < N` has neighborhood `{6i + r | r ∈ Finset.range 6}` of size `6`. -/
private theorem boundedRatioGraph_serviceNeighbors_s6 (N : ℕ) (hN : 1 ≤ N) {i : ℕ} (hi : i < N) :
    (boundedRatioGraph N hN).serviceNeighbors {i} = (Finset.range 6).image (fun r ↦ 6 * i + r) := by
  ext v
  rw [mem_serviceNeighbors_singleton, mem_boundedRatioGraph_edges, Finset.mem_image]
  constructor
  · rintro ⟨hv, h6 | h3⟩
    · refine ⟨v % 6, Finset.mem_range.2 (Nat.mod_lt v (by decide)), ?_⟩
      dsimp [s6Of] at h6
      omega
    · exfalso
      dsimp [s3Of] at h3
      omega
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    refine ⟨by omega, Or.inl ?_⟩
    dsimp [s6Of]
    omega

/-- Cardinality of `N_G({i})` is `6` for every `i < N`. -/
private theorem boundedRatioGraph_card_s6 (N : ℕ) (hN : 1 ≤ N) {i : ℕ} (hi : i < N) :
    ((boundedRatioGraph N hN).serviceNeighbors {i}).card = 6 := by
  rw [boundedRatioGraph_serviceNeighbors_s6 N hN hi, Finset.card_image_of_injective]
  · simp
  · intro a b hab; dsimp only at hab; omega

/-- Each degree-`3` service `N + j` (`j < 2N`) has neighborhood
`{(3j + 1 + r) % (6N) | r ∈ Finset.range 3}` of size `3`. -/
private theorem boundedRatioGraph_serviceNeighbors_s3 (N : ℕ) (hN : 1 ≤ N) {j : ℕ}
    (hj : j < 2 * N) :
    (boundedRatioGraph N hN).serviceNeighbors {N + j} =
      (Finset.range 3).image (fun r ↦ (3 * j + 1 + r) % (6 * N)) := by
  ext v
  rw [mem_serviceNeighbors_singleton, mem_boundedRatioGraph_edges, Finset.mem_image]
  constructor
  · rintro ⟨hv, h6 | h3⟩
    · exfalso
      dsimp [s6Of] at h6
      omega
    · dsimp [s3Of] at h3
      have hq : ((v + 6 * N - 1) % (6 * N)) / 3 = j := by omega
      let r : ℕ := ((v + 6 * N - 1) % (6 * N)) % 3
      refine ⟨r, Finset.mem_range.2 (Nat.mod_lt _ (by decide)), ?_⟩
      have hmod : (v + 6 * N - 1) % (6 * N) = 3 * j + r := by dsimp [r]; omega
      have hr : r < 3 := Nat.mod_lt _ (by decide)
      by_cases hv0 : v = 0
      · subst hv0
        have h1 : (0 + 6 * N - 1) % (6 * N) = 6 * N - 1 := by
          rw [Nat.zero_add]
          exact Nat.mod_eq_of_lt (by omega)
        have h2 : 3 * j + r = 6 * N - 1 := by omega
        have h3' : 3 * j + 1 + r = 6 * N := by omega
        rw [h3', Nat.mod_self]
      · have h1 : (v + 6 * N - 1) % (6 * N) = v - 1 := by
          have : v + 6 * N - 1 = (v - 1) + 6 * N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : 3 * j + 1 + r = v := by omega
        rw [h2, Nat.mod_eq_of_lt hv]
  · rintro ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    refine ⟨Nat.mod_lt _ (by omega), Or.inr ?_⟩
    dsimp [s3Of]
    have hlt : 3 * j + 1 + r ≤ 6 * N := by omega
    by_cases heq : 3 * j + 1 + r = 6 * N
    · rw [heq, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (show 6 * N - 1 < 6 * N by omega)]
      omega
    · have hlt' : 3 * j + 1 + r < 6 * N := by omega
      rw [Nat.mod_eq_of_lt hlt']
      have hsub : 3 * j + 1 + r + 6 * N - 1 = (3 * j + r) + 6 * N := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show 3 * j + r < 6 * N by omega)]
      omega

/-- Cardinality of `N_G({N + j})` is `3` for every `j < 2N`. -/
private theorem boundedRatioGraph_card_s3 (N : ℕ) (hN : 1 ≤ N) {j : ℕ} (hj : j < 2 * N) :
    ((boundedRatioGraph N hN).serviceNeighbors {N + j}).card = 3 := by
  rw [boundedRatioGraph_serviceNeighbors_s3 N hN hj, Finset.card_image_of_injOn]
  · simp
  · intro x hx y hy hxy
    dsimp only at hxy
    rw [Finset.mem_coe, Finset.mem_range] at hx hy
    by_cases hx6 : 3 * j + 1 + x = 6 * N
    · rw [hx6, Nat.mod_self] at hxy
      by_cases hy6 : 3 * j + 1 + y = 6 * N
      · omega
      · rw [Nat.mod_eq_of_lt (show 3 * j + 1 + y < 6 * N by omega)] at hxy; omega
    · rw [Nat.mod_eq_of_lt (show 3 * j + 1 + x < 6 * N by omega)] at hxy
      by_cases hy6 : 3 * j + 1 + y = 6 * N
      · rw [hy6, Nat.mod_self] at hxy; omega
      · rw [Nat.mod_eq_of_lt (show 3 * j + 1 + y < 6 * N by omega)] at hxy; omega

/-- Cyclic connectedness helper: any nonempty subset `U ⊆ range (6N)` closed under both `s6Of` and
`s3Of N` fibers equals `range (6N)` (`main.tex:1093`). -/
private theorem cyclic_connected (N : ℕ) (hN : 1 ≤ N) {U : Finset ℕ}
    (hU_sub : U ⊆ Finset.range (6 * N)) (hU_ne : U.Nonempty)
    (h6 : ∀ v < 6 * N, v ∈ U → ∀ w < 6 * N, s6Of w = s6Of v → w ∈ U)
    (h3 : ∀ v < 6 * N, v ∈ U → ∀ w < 6 * N, s3Of N w = s3Of N v → w ∈ U) :
    U = Finset.range (6 * N) := by
  have hstep : ∀ v < 6 * N, v ∈ U → (v + 1) % (6 * N) ∈ U := by
    intro v hv hvU
    have hv1 : (v + 1) % (6 * N) < 6 * N := Nat.mod_lt _ (by omega)
    by_cases hmod : v % 6 < 5
    · refine h6 v hv hvU ((v + 1) % (6 * N)) hv1 ?_
      rw [Nat.mod_eq_of_lt (by omega)]
      dsimp [s6Of]
      omega
    · refine h3 v hv hvU ((v + 1) % (6 * N)) hv1 ?_
      dsimp [s3Of]
      have hv5 : v % 6 = 5 := by omega
      have hv_ge : 1 ≤ v := by omega
      have hR : (v + 6 * N - 1) % (6 * N) = v - 1 := by
        have : v + 6 * N - 1 = (v - 1) + 6 * N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hL : ((v + 1) % (6 * N) + 6 * N - 1) % (6 * N) = v := by
        by_cases htop : v + 1 = 6 * N
        · rw [htop, Nat.mod_self]
          have : 0 + 6 * N - 1 = v := by omega
          rw [this, Nat.mod_eq_of_lt hv]
        · have hv1_lt : v + 1 < 6 * N := by omega
          rw [Nat.mod_eq_of_lt hv1_lt]
          have : v + 1 + 6 * N - 1 = v + 6 * N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
      rw [hL, hR]
      omega
  rcases hU_ne with ⟨v₀, hv₀⟩
  have hv₀_lt : v₀ < 6 * N := Finset.mem_range.1 (hU_sub hv₀)
  have hwalk : ∀ d : ℕ, (v₀ + d) % (6 * N) ∈ U := by
    intro d
    induction d with
    | zero => simpa [Nat.mod_eq_of_lt hv₀_lt] using hv₀
    | succ d ih =>
      have hlt : (v₀ + d) % (6 * N) < 6 * N := Nat.mod_lt _ (by omega)
      have hnext := hstep _ hlt ih
      have hmod : ((v₀ + d) % (6 * N) + 1) % (6 * N) = (v₀ + (d + 1)) % (6 * N) := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [hmod] at hnext
  refine Finset.Subset.antisymm hU_sub fun v hv ↦ ?_
  have hv_lt : v < 6 * N := Finset.mem_range.1 hv
  have hmem := hwalk (6 * N + v - v₀)
  have hmod : (v₀ + (6 * N + v - v₀)) % (6 * N) = v := by
    have : v₀ + (6 * N + v - v₀) = v + 6 * N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
  rwa [hmod] at hmem

/-- Every service in `boundedRatioGraph` has positive stake (`6` on `S_6`, `3` on `S_3`). -/
theorem boundedRatioGraph_serviceStake (N : ℕ) (hN : 1 ≤ N) {s : ℕ} (hs : s < 3 * N) :
    (boundedRatioGraph N hN).serviceStake s = if s < N then 6 else 3 := by
  let G := boundedRatioGraph N hN
  have hst : ∀ B : Finset ℕ, G.stake B = (B.card : ℝ) := by
    intro B
    rw [G.stake_eq_sum]
    simp [G, boundedRatioGraph]
  rw [serviceStake_eq, hst]
  split_ifs with hlt
  · rw [boundedRatioGraph_card_s6 N hN hlt]; norm_num
  · have heq : s = N + (s - N) := by omega
    rw [heq, boundedRatioGraph_card_s3 N hN (by omega)]; norm_num

/-- `boundedRatioGraph N hN` satisfies the EigenLayer condition `eq:EL` (`main.tex:1074`) and is
therefore secure. -/
theorem boundedRatioGraph_eigenLayer_and_secure (N : ℕ) (hN : 1 ≤ N) :
    let G := boundedRatioGraph N hN
    (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
    G.SatisfiesEigenLayer ∧
    G.IsSecure := by
  let G := boundedRatioGraph N hN
  have hpos : ∀ s ∈ G.services, 0 < G.serviceStake s := by
    intro s hs
    have hs_lt : s < 3 * N := Finset.mem_range.1 hs
    rw [boundedRatioGraph_serviceStake N hN hs_lt]
    split_ifs <;> norm_num
  have hEL : G.SatisfiesEigenLayer := by
    rw [satisfiesEigenLayer_iff]
    intro v hv
    have hv_lt : v < 6 * N := Finset.mem_range.1 hv
    have hNv := boundedRatioGraph_validatorNeighbors N hN hv_lt
    have hne : s6Of v ≠ s3Of N v := (s6Of_lt_s3Of N hv_lt).ne
    have h6_lt : s6Of v < N := by dsimp [s6Of]; omega
    have h3_lt : s3Of N v < 3 * N := by
      dsimp [s3Of]
      have := Nat.mod_lt (v + 6 * N - 1) (show 0 < 6 * N by omega)
      omega
    have h3_ge : ¬ s3Of N v < N := by dsimp [s3Of]; omega
    rw [hNv, Finset.sum_pair hne,
      boundedRatioGraph_serviceStake N hN (by omega : s6Of v < 3 * N),
      boundedRatioGraph_serviceStake N hN h3_lt]
    simp only [h6_lt, h3_ge, ↓reduceIte, G, boundedRatioGraph]
    norm_num
  exact ⟨hpos, hEL, eigenLayer_secure G hpos hEL⟩

/-- **Claim (`clm:proper`, `main.tex:1077-1094`, sharp form)**:
For every attacking coalition `(A, B)` on `G = boundedRatioGraph N hN` such that
`(A, B) ≠ (G.services, G.validators)` and `(A, B) ≠ (∅, ∅)`, we have `σ_B ≥ π_A + 1`. -/
theorem boundedRatioGraph_proper_coalition_stake_ge (N : ℕ) (hN : 1 ≤ N)
    {A B : Finset ℕ} (hAB : (boundedRatioGraph N hN).IsAttackingCoalition A B)
    (hne_full : (A, B) ≠ ((boundedRatioGraph N hN).services, (boundedRatioGraph N hN).validators))
    (hne_empty : (A, B) ≠ (∅, ∅)) :
    (boundedRatioGraph N hN).profit A + 1 ≤ (boundedRatioGraph N hN).stake B := by
  let G := boundedRatioGraph N hN
  have hst : ∀ X : Finset ℕ, G.stake X = (X.card : ℝ) := by
    intro X; rw [G.stake_eq_sum]; simp [G, boundedRatioGraph]
  have hpr : ∀ X : Finset ℕ, G.profit X = 2 * (X.card : ℝ) := by
    intro X; rw [G.profit_eq_sum]; simp [G, boundedRatioGraph]; ring
  -- Step 1: Because `α_s = 1` and `σ_v = 1`, `N_G(A) ⊆ B`.
  have hNA_sub : G.serviceNeighbors A ⊆ B := by
    intro v hv
    rcases (G.mem_serviceNeighbors).1 hv with ⟨s, hsA, he⟩
    have hvNs : v ∈ G.serviceNeighbors {s} := (G.mem_serviceNeighbors_singleton).2 he
    have hth := hAB.threshold hsA
    rw [serviceStake_eq, hst, hst] at hth
    have hal : G.alpha s = 1 := rfl
    rw [hal, one_mul] at hth
    have hcard_le : (G.serviceNeighbors {s}).card ≤ (B ∩ G.serviceNeighbors {s}).card := by
      exact_mod_cast hth
    have heq : B ∩ G.serviceNeighbors {s} = G.serviceNeighbors {s} :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard_le
    exact (Finset.mem_inter.1 (heq.symm ▸ hvNs)).1
  -- Step 2: Handle `A = ∅` and `A = G.services`.
  by_cases hA_empty : A = ∅
  · subst hA_empty
    have hB_ne : B.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hBe
      exact hne_empty (Prod.ext rfl hBe)
    have hB_card : 1 ≤ B.card := Finset.card_pos.2 hB_ne
    rw [profit_empty, hst]
    have : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB_card
    linarith
  · by_cases hA_full : A = G.services
    · exfalso
      have hV_sub : G.validators ⊆ B := by
        intro v hv
        have hv_lt : v < 6 * N := Finset.mem_range.1 hv
        have hs6_in : s6Of v ∈ G.services := by
          simp only [G, boundedRatioGraph, Finset.mem_range, s6Of]; omega
        have hvN : v ∈ G.serviceNeighbors A := by
          rw [hA_full, mem_serviceNeighbors]
          exact ⟨s6Of v, hs6_in, (mem_boundedRatioGraph_edges N hN).2 ⟨hv_lt, Or.inl rfl⟩⟩
        exact hNA_sub hvN
      have hB_full : B = G.validators := Finset.Subset.antisymm hAB.validators_subset hV_sub
      exact hne_full (Prod.ext hA_full hB_full)
    · -- Step 3: Proper nonempty `A`: prove `2 * A.card < (G.serviceNeighbors A).card`.
      have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.2 hA_empty
      have hcard_lt : 2 * A.card < (G.serviceNeighbors A).card := by
        let A₆ := A.filter (· < N)
        let A₃ := A.filter (fun s ↦ ¬ s < N)
        have hA_card : A.card = A₆.card + A₃.card := by
          have hunion : A = A₆ ∪ A₃ := by
            ext s; simp only [A₆, A₃, Finset.mem_union, Finset.mem_filter]; tauto
          have hdisj : Disjoint A₆ A₃ := by
            rw [Finset.disjoint_left]
            intro s hs1 hs2
            exact (Finset.mem_filter.1 hs2).2 (Finset.mem_filter.1 hs1).2
          conv_lhs => rw [hunion]
          exact Finset.card_union_of_disjoint hdisj
        have hN_union : G.serviceNeighbors A = G.serviceNeighbors A₆ ∪ G.serviceNeighbors A₃ := by
          rw [← G.serviceNeighbors_union]
          congr 1
          ext s; simp only [A₆, A₃, Finset.mem_union, Finset.mem_filter]; tauto
        have hN6_bi : G.serviceNeighbors A₆ = A₆.biUnion fun s ↦ G.serviceNeighbors {s} := by
          ext v; simp [mem_serviceNeighbors]
        have hN3_bi : G.serviceNeighbors A₃ = A₃.biUnion fun s ↦ G.serviceNeighbors {s} := by
          ext v; simp [mem_serviceNeighbors]
        have hN6_card : (G.serviceNeighbors A₆).card = 6 * A₆.card := by
          rw [hN6_bi, Finset.card_biUnion]
          · calc ∑ s ∈ A₆, (G.serviceNeighbors {s}).card
                = ∑ _ ∈ A₆, 6 := Finset.sum_congr rfl fun s hs ↦
                    boundedRatioGraph_card_s6 N hN (Finset.mem_filter.1 hs).2
              _ = 6 * A₆.card := by simp [mul_comm]
          · intro s₁ hs₁ s₂ hs₂ hne
            change Disjoint (G.serviceNeighbors {s₁}) (G.serviceNeighbors {s₂})
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            have hs₁_lt : s₁ < N := (Finset.mem_filter.1 hs₁).2
            have hs₂_lt : s₂ < N := (Finset.mem_filter.1 hs₂).2
            have he1 := (mem_boundedRatioGraph_edges N hN).1
              ((G.mem_serviceNeighbors_singleton).1 hv1)
            have he2 := (mem_boundedRatioGraph_edges N hN).1
              ((G.mem_serviceNeighbors_singleton).1 hv2)
            rcases he1.2 with rfl | h31
            · rcases he2.2 with h62 | h32
              · exact hne h62.symm
              · dsimp [s3Of] at h32; omega
            · dsimp [s3Of] at h31; omega
        have hN3_card : (G.serviceNeighbors A₃).card = 3 * A₃.card := by
          rw [hN3_bi, Finset.card_biUnion]
          · calc ∑ s ∈ A₃, (G.serviceNeighbors {s}).card
                = ∑ _ ∈ A₃, 3 := by
                    refine Finset.sum_congr rfl fun s hs ↦ ?_
                    have hsS : s < 3 * N := Finset.mem_range.1 (hAB.services_subset
                      (Finset.mem_filter.1 hs).1)
                    have hs_ge : ¬ s < N := (Finset.mem_filter.1 hs).2
                    have heq : s = N + (s - N) := by omega
                    rw [heq]
                    exact boundedRatioGraph_card_s3 N hN (by omega)
              _ = 3 * A₃.card := by simp [mul_comm]
          · intro s₁ hs₁ s₂ hs₂ hne
            change Disjoint (G.serviceNeighbors {s₁}) (G.serviceNeighbors {s₂})
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            have hs₁_ge : ¬ s₁ < N := (Finset.mem_filter.1 hs₁).2
            have hs₂_ge : ¬ s₂ < N := (Finset.mem_filter.1 hs₂).2
            have he1 := (mem_boundedRatioGraph_edges N hN).1
              ((G.mem_serviceNeighbors_singleton).1 hv1)
            have he2 := (mem_boundedRatioGraph_edges N hN).1
              ((G.mem_serviceNeighbors_singleton).1 hv2)
            rcases he1.2 with h61 | rfl
            · dsimp [s6Of] at h61; omega
            · rcases he2.2 with h62 | h32
              · dsimp [s6Of] at h62; omega
              · exact hne h32.symm
        by_contra hle
        push Not at hle
        have hge6 : 6 * A₆.card ≤ (G.serviceNeighbors A).card := by
          rw [← hN6_card, hN_union]
          exact Finset.card_le_card Finset.subset_union_left
        have hge3 : 3 * A₃.card + (G.serviceNeighbors A₆ \ G.serviceNeighbors A₃).card =
            (G.serviceNeighbors A).card := by
          rw [← hN3_card, hN_union, add_comm]
          have hdisj : Disjoint (G.serviceNeighbors A₆ \ G.serviceNeighbors A₃)
              (G.serviceNeighbors A₃) := Finset.sdiff_disjoint
          rw [← Finset.card_union_of_disjoint hdisj, Finset.sdiff_union_self_eq_union]
        have h3_eq : A₃.card = 2 * A₆.card := by omega
        have hsdiff_zero : (G.serviceNeighbors A₆ \ G.serviceNeighbors A₃).card = 0 := by omega
        have h6_sub_3 : G.serviceNeighbors A₆ ⊆ G.serviceNeighbors A₃ :=
          Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hsdiff_zero)
        have hU_eq : G.serviceNeighbors A₆ = G.serviceNeighbors A₃ :=
          Finset.eq_of_subset_of_card_le h6_sub_3 (by omega)
        -- Show `U := N_G(A₆) = N_G(A₃)` is nonempty and closed under both `s6Of` and `s3Of N`.
        have hA₆_pos : 0 < A₆.card := by
          have : 0 < A.card := Finset.card_pos.2 hA_ne
          omega
        have hU_ne : (G.serviceNeighbors A₆).Nonempty :=
          Finset.card_pos.1 (by omega)
        have hU_full : G.serviceNeighbors A₆ = Finset.range (6 * N) := by
          refine cyclic_connected N hN (G.serviceNeighbors_subset_validators A₆) hU_ne ?_ ?_
          · intro v hv hvU w hw hw6
            rcases (G.mem_serviceNeighbors).1 hvU with ⟨s, hs, he⟩
            have hs_lt : s < N := (Finset.mem_filter.1 hs).2
            have hs_eq : s = s6Of v := by
              rcases ((mem_boundedRatioGraph_edges N hN).1 he).2 with h | h
              · exact h
              · dsimp [s3Of] at h; omega
            rw [G.mem_serviceNeighbors]
            exact ⟨s, hs, (mem_boundedRatioGraph_edges N hN).2 ⟨hw, Or.inl (hs_eq.trans hw6.symm)⟩⟩
          · intro v hv hvU w hw hw3
            rw [hU_eq] at hvU ⊢
            rcases (G.mem_serviceNeighbors).1 hvU with ⟨s, hs, he⟩
            have hs_ge : ¬ s < N := (Finset.mem_filter.1 hs).2
            have hs_eq : s = s3Of N v := by
              rcases ((mem_boundedRatioGraph_edges N hN).1 he).2 with h | h
              · dsimp [s6Of] at h; omega
              · exact h
            rw [G.mem_serviceNeighbors]
            exact ⟨s, hs, (mem_boundedRatioGraph_edges N hN).2 ⟨hw, Or.inr (hs_eq.trans hw3.symm)⟩⟩
        have hU_card : (G.serviceNeighbors A₆).card = 6 * N := by rw [hU_full, Finset.card_range]
        have hA_card_full : A.card = G.services.card := by
          simp only [G, boundedRatioGraph, Finset.card_range]
          omega
        exact hA_full (Finset.eq_of_subset_of_card_le hAB.services_subset hA_card_full.ge)
      have hcard_B : 2 * A.card + 1 ≤ B.card :=
        Nat.succ_le_of_lt (hcard_lt.trans_le (Finset.card_le_card hNA_sub))
      rw [hpr, hst]
      have : ((2 * A.card + 1 : ℕ) : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard_B
      push_cast at this
      linarith

/-- Formalization note counterexample for Claim `clm:proper` (`main.tex:1077-1079`):
the empty attacking coalition `(∅, ∅)` satisfies `(∅, ∅) ≠ (S, V)` yet violates
`σ_∅ ≥ π_∅ + 1`. -/
theorem boundedRatioGraph_empty_coalition_violates_margin (N : ℕ) (hN : 1 ≤ N) :
    let G := boundedRatioGraph N hN
    G.IsAttackingCoalition ∅ ∅ ∧
    ((∅ : Finset ℕ), (∅ : Finset ℕ)) ≠ (G.services, G.validators) ∧
    ¬ (G.profit ∅ + 1 ≤ G.stake ∅) := by
  let G := boundedRatioGraph N hN
  refine ⟨G.isAttackingCoalition_empty (Finset.empty_subset _), ?_, by simp⟩
  intro heq
  have h1 : (∅ : Finset ℕ) = G.services := congrArg Prod.fst heq
  have h0 : (0 : ℕ) ∈ G.services := by simp only [G, boundedRatioGraph, Finset.mem_range]; omega
  rw [← h1] at h0
  exact Finset.notMem_empty 0 h0

/-- **Theorem (`thm:localtight2`, `main.tex:1064-1111`)**:
For any `0 < ε` (generalizing `0 < ε < 1`), there exists a secure restaking graph `G` satisfying
the EigenLayer condition `eq:EL` with `π_s / σ_v = 2` for every `(s, v) ∈ S × V` (hence
`max_{(s, v) ∈ S × V} π_s / σ_v = 2`), a proper subset `C ⊂ S` with positive exclusive stake and
`R_0(C, G) = 1` over stable cascades, and `R_ψ(S, G) = 1` (and
`min 1 (literalStableLocalWorstCaseLoss G S ψ) = 1`) for every `ψ ≥ ε`. -/
theorem exists_boundedRatio_eigenLayer_worstCaseLoss_eq_one {ε : ℝ} (hε0 : 0 < ε) :
    ∃ G : RestakingGraph ℕ ℕ,
      G.services.Nonempty ∧
      G.validators.Nonempty ∧
      (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
      G.IsSecure ∧
      G.SatisfiesEigenLayer ∧
      (∀ s ∈ G.services, ∀ v ∈ G.validators, G.pi s / G.sigma v = 2) ∧
      (∃ C : Finset ℕ, C ⊂ G.services ∧ 0 < G.stake (G.exclusiveValidators C) ∧
        G.stableLocalWorstCaseLoss C 0 = 1 ∧ G.literalStableLocalWorstCaseLoss C 0 = 1) ∧
      (∀ ψ, ε ≤ ψ → G.stableLocalWorstCaseLoss G.services ψ = 1 ∧
        min 1 (G.literalStableLocalWorstCaseLoss G.services ψ) = 1) := by
  -- Step 1: Pick `N ≥ 1` with `1 / (6N) < ε`.
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (6 * ε))
  let N : ℕ := max 1 M
  have hN : 1 ≤ N := le_max_left 1 M
  have hN_real : (1 : ℝ) / (6 * ε) < (N : ℝ) :=
    hM.trans_le (by exact_mod_cast le_max_right 1 M)
  have hinv_lt : (1 : ℝ) / (6 * (N : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * ε)).1 hN_real
    linarith
  let G := boundedRatioGraph N hN
  rcases boundedRatioGraph_eigenLayer_and_secure N hN with ⟨hpos, hEL, hsec⟩
  have hst : ∀ X : Finset ℕ, G.stake X = (X.card : ℝ) := by
    intro X; rw [G.stake_eq_sum]; simp [G, boundedRatioGraph]
  have hpr : ∀ X : Finset ℕ, G.profit X = 2 * (X.card : ℝ) := by
    intro X; rw [G.profit_eq_sum]; simp [G, boundedRatioGraph]; ring
  have h0V : (0 : ℕ) ∈ G.validators := by
    simp only [G, boundedRatioGraph, Finset.mem_range]; omega
  -- Step 2: Show `(S, V \ {0})` is a stable attack on `G ↘ {0}`.
  have hst_att : (G.deleteValidators {0}).IsStableAttack G.services (G.validators \ {0}) := by
    have hcoal : (G.deleteValidators {0}).IsAttackingCoalition G.services (G.validators \ {0}) := by
      refine isAttackingCoalition_of_neighbors_subset (by simp) (by simp) fun s _ ↦ ?_
      rw [serviceNeighbors_deleteValidators]
      exact Finset.sdiff_subset_sdiff (G.serviceNeighbors_subset_validators {s})
        (Finset.Subset.refl _)
    have hval : (G.deleteValidators {0}).IsValidAttack G.services (G.validators \ {0}) := by
      rw [isValidAttack_iff]
      refine ⟨hcoal, ?_⟩
      rw [deleteValidators_profit, deleteValidators_stake, hpr, hst,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 h0V), Finset.card_singleton]
      simp only [G, boundedRatioGraph, Finset.card_range]
      have hcard_cast : ((6 * N - 1 : ℕ) : ℝ) = 6 * (N : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 6 * N)]
        push_cast
        ring
      rw [hcard_cast]
      push_cast
      linarith
    rw [isStableAttack_iff]
    refine ⟨hval, fun A' B' hA' hB' hne hval' ↦ ?_⟩
    exfalso
    -- Every valid sub-attack `(A', B')` on `G ↘ {0}` yields `(A', B' ∪ {0})` on `G`.
    have hcomb : G.IsAttackingCoalition A' (B' ∪ {0}) :=
      isAttackingCoalition_union_of_deleteValidators G (Finset.singleton_subset_iff.2 h0V)
        hval'.coalition
    have hne_emp : (A', B' ∪ {0}) ≠ (∅, ∅) := by
      intro heq
      have h2 : B' ∪ {0} = ∅ := congrArg Prod.snd heq
      have h0mem : (0 : ℕ) ∈ B' ∪ {0} := Finset.mem_union_right _ (Finset.mem_singleton_self 0)
      rw [h2] at h0mem
      exact Finset.notMem_empty 0 h0mem
    have hB'0_disj : Disjoint B' {0} := by
      rw [Finset.disjoint_singleton_right]
      intro h0B'
      exact (Finset.mem_sdiff.1 (hB' h0B')).2 (Finset.mem_singleton_self 0)
    have hne_full : (A', B' ∪ {0}) ≠ (G.services, G.validators) := by
      intro heq
      have hAeq : A' = G.services := congrArg Prod.fst heq
      have hBeq : B' ∪ {0} = G.validators := congrArg Prod.snd heq
      have hB'eq : B' = G.validators \ {0} := by
        rw [← hBeq, Finset.union_sdiff_cancel_right hB'0_disj]
      exact hne (Prod.ext hAeq hB'eq)
    have hmargin := boundedRatioGraph_proper_coalition_stake_ge N hN hcomb hne_full hne_emp
    rw [G.stake_union_of_disjoint hB'0_disj, stake_singleton] at hmargin
    have hσ0 : G.sigma 0 = 1 := rfl
    have hgt := hval'.profit_gt_stake
    rw [deleteValidators_profit, deleteValidators_stake] at hgt
    linarith
  have hcasc : (G.deleteValidators {0}).IsStableCascade [(G.services, G.validators \ {0})] :=
    (isStableCascade_singleton_iff _ _ _).2 hst_att
  -- Step 3: Proper coalition `C = S \ {s3Of N 0}` has `0 ∉ Γ(C)`, `1 ∈ Γ(C)`, and `R_0(C, G) = 1`.
  let sBad : ℕ := s3Of N 0
  let C : Finset ℕ := G.services \ {sBad}
  have hsBad_eq : sBad = 3 * N - 1 := by
    dsimp [sBad, s3Of]
    rw [Nat.zero_add, Nat.mod_eq_of_lt (show 6 * N - 1 < 6 * N by omega)]
    omega
  have hsBad_mem : sBad ∈ G.services := by
    simp only [G, boundedRatioGraph, Finset.mem_range]; omega
  have hC_ssub : C ⊂ G.services := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩
    have hmem : sBad ∈ C := heq.symm ▸ hsBad_mem
    exact (Finset.mem_sdiff.1 hmem).2 (Finset.mem_singleton_self sBad)
  have h0_not_Γ : (0 : ℕ) ∉ G.exclusiveValidators C := by
    intro h
    have hsub := ((G.mem_exclusiveValidators C).1 h).2
    rw [boundedRatioGraph_validatorNeighbors N hN (by omega)] at hsub
    have hmem : sBad ∈ C := hsub (by simp [sBad])
    exact (Finset.mem_sdiff.1 hmem).2 (Finset.mem_singleton_self sBad)
  have h1_in_Γ : (1 : ℕ) ∈ G.exclusiveValidators C := by
    rw [mem_exclusiveValidators]
    refine ⟨by simp only [G, boundedRatioGraph, Finset.mem_range]; omega, ?_⟩
    rw [boundedRatioGraph_validatorNeighbors N hN (by omega)]
    intro s hs
    have h6_1 : s6Of 1 = 0 := by decide
    have h3_1 : s3Of N 1 = N := by
      dsimp [s3Of]
      have : (1 + 6 * N - 1) % (6 * N) = 0 := by
        have : 1 + 6 * N - 1 = 6 * N := by omega
        rw [this, Nat.mod_self]
      rw [this]
      omega
    rcases Finset.mem_insert.1 hs with rfl | hs'
    · rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨by simp only [G, boundedRatioGraph, Finset.mem_range]; omega, by omega⟩
    · have rfl_s : s = s3Of N 1 := Finset.mem_singleton.1 hs'
      subst rfl_s
      rw [Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨by simp only [G, boundedRatioGraph, Finset.mem_range]; omega, by omega⟩
  have hΓ_pos : 0 < G.stake (G.exclusiveValidators C) := by
    rw [hst]
    exact_mod_cast Finset.card_pos.2 ⟨1, h1_in_Γ⟩
  have hDC : ({0} : Finset ℕ) ∈ G.localShockSet C 0 := by
    rw [mem_localShockSet]
    have hinter : ({0} : Finset ℕ) ∩ G.exclusiveValidators C = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact h0_not_Γ
    rw [hinter, stake_empty, zero_div]
    exact ⟨Finset.singleton_subset_iff.2 h0V, le_rfl⟩
  have hΓ_sub_del : G.exclusiveValidators C ⊆ G.validators \ {0} := by
    intro v hv
    refine Finset.mem_sdiff.2 ⟨G.exclusiveValidators_subset_validators C hv, ?_⟩
    intro hv0
    exact h0_not_Γ (Finset.mem_singleton.1 hv0 ▸ hv)
  have hC_ge : 1 ≤ G.stableLocalWorstCaseLoss C 0 := by
    have h := G.le_stableLocalWorstCaseLoss_of_cascade hDC hcasc
    have hd_emp : ({0} : Finset ℕ) ∩ G.exclusiveValidators C = ∅ := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact h0_not_Γ
    rw [hd_emp, stake_empty, zero_add, cascadeValidators_cons, cascadeValidators_nil,
      Finset.union_empty, Finset.inter_eq_right.2 hΓ_sub_del, div_self hΓ_pos.ne'] at h
    exact h
  have hC_act : G.stableLocalWorstCaseLoss C 0 = 1 :=
    le_antisymm (G.stableLocalWorstCaseLoss_le_one le_rfl hΓ_pos) hC_ge
  have hC_lit : G.literalStableLocalWorstCaseLoss C 0 = 1 :=
    le_antisymm (G.literalStableLocalWorstCaseLoss_zero_le_one hΓ_pos)
      (hC_ge.trans (G.stableLocalWorstCaseLoss_le_literal le_rfl))
  -- Step 4: Full coalition `C = S` gives `R_ψ(S, G) = 1` for all `ψ ≥ ε`.
  have hV_stake : G.stake G.validators = 6 * (N : ℝ) := by
    rw [hst]
    simp only [G, boundedRatioGraph, Finset.card_range]
    push_cast
    ring
  have hV_pos : 0 < G.stake G.validators := by rw [hV_stake]; positivity
  refine ⟨G, ⟨0, by simp only [G, boundedRatioGraph, Finset.mem_range]; omega⟩, ⟨0, h0V⟩,
    hpos, hsec, hEL, fun _ _ _ _ ↦ by norm_num [G, boundedRatioGraph],
    ⟨C, hC_ssub, hΓ_pos, hC_act, hC_lit⟩, fun ψ hψ ↦ ?_⟩
  have hψ0 : 0 ≤ ψ := hε0.le.trans hψ
  have hDS : ({0} : Finset ℕ) ∈ G.localShockSet G.services ψ := by
    rw [localShockSet_services, mem_shockSet, hV_stake, stake_singleton]
    refine ⟨Finset.singleton_subset_iff.2 h0V, ?_⟩
    have hσ0 : G.sigma 0 = 1 := rfl
    rw [hσ0]
    exact hinv_lt.le.trans hψ
  have hS_ge : 1 ≤ G.stableLocalWorstCaseLoss G.services ψ := by
    have h := G.le_stableLocalWorstCaseLoss_of_cascade hDS hcasc
    rw [exclusiveValidators_services,
      Finset.inter_eq_left.2 (Finset.singleton_subset_iff.2 h0V),
      cascadeValidators_cons, cascadeValidators_nil, Finset.union_empty,
      Finset.inter_eq_left.2 Finset.sdiff_subset,
      add_comm, G.stake_sdiff_add_stake (Finset.singleton_subset_iff.2 h0V),
      div_self hV_pos.ne'] at h
    exact h
  have hS_le : G.stableLocalWorstCaseLoss G.services ψ ≤ 1 := by
    refine G.stableLocalWorstCaseLoss_le_one hψ0 ?_
    rwa [exclusiveValidators_services]
  have hS_lit : 1 ≤ G.literalStableLocalWorstCaseLoss G.services ψ :=
    hS_ge.trans (G.stableLocalWorstCaseLoss_le_literal hψ0)
  exact ⟨le_antisymm hS_le hS_ge, min_eq_left hS_lit⟩

end BoundedRatioConstruction

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems `thm:slack`, `cor:ELslack`,
`thm:local`, and `cor:local` on a nontrivial 2-service, 3-validator bipartite network with shared
and exclusive validators, `γ = 1`, `ψ = 1 / 4`, and positive effective thresholds `α'_s > 0`. -/
theorem nonvacuity_global_and_local_robust_security :
    ∃ (G : RestakingGraph ℕ ℕ) (C : Finset ℕ),
      2 ≤ G.services.card ∧
      3 ≤ G.validators.card ∧
      C ⊂ G.services ∧
      0 < G.stake G.validators ∧
      0 < G.stake (G.exclusiveValidators C) ∧
      (∀ s ∈ G.services, 0 < G.serviceStake s) ∧
      (∀ s ∈ C, 0 < G.effectiveAlpha C s) ∧
      G.SatisfiesEigenLayerSlack 1 ∧
      G.IsGammaSlackSecure 1 ∧
      G.SatisfiesLocalEigenLayer C 1 ∧
      G.IsCAttackHeaderSlack C 1 := by
  -- Services `{0, 1}`, validators `{0, 1, 2}`: validator 0 secures `{0}`, validator 1 secures
  -- `{0, 1}`, validator 2 secures `{1}`, with stakes `σ = (10, 2, 10)`, profits `π = (1, 1)`,
  -- and thresholds `α = (1/2, 1/2)`. Then `Γ({0}) = {0}`, `α'_0 = 1/2 - 2/12 = 1/3 > 0`.
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1}
      validators := {0, 1, 2}
      edges := {(0, 0), (0, 1), (1, 1), (1, 2)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun _ ↦ 1
      sigma := fun v ↦ if v = 1 then 2 else 10
      alpha := fun _ ↦ 1 / 2
      pi_nonneg := by intro _ _; norm_num
      sigma_nonneg := by intro v _; split_ifs <;> norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hNs0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNs1 : G.serviceNeighbors {1} = {1, 2} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNv0 : G.validatorNeighbors {0} = {0} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hNv1 : G.validatorNeighbors {1} = {0, 1} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hNv2 : G.validatorNeighbors {2} = {1} := by
    ext s; simp [G, mem_validatorNeighbors_singleton]
  have hS0 : G.serviceStake 0 = 12 := by
    rw [serviceStake_eq, hNs0, G.stake_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num [G]
  have hS1 : G.serviceStake 1 = 12 := by
    rw [serviceStake_eq, hNs1, G.stake_eq_sum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [G]
  have hpos : ∀ s ∈ G.services, 0 < G.serviceStake s := by
    intro s hs
    have hs' : s = 0 ∨ s = 1 := by simpa [G] using hs
    rcases hs' with rfl | rfl <;> linarith
  have hV_stake : G.stake G.validators = 22 := by
    rw [G.stake_eq_sum]
    simp only [G]
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  have hΓ : G.exclusiveValidators {0} = {0} := by
    ext v
    simp only [mem_exclusiveValidators, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hsub⟩
      have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hv
      rcases hv' with rfl | rfl | rfl
      · rfl
      · rw [hNv1] at hsub
        have : (1 : ℕ) ∈ ({0} : Finset ℕ) := hsub (by simp)
        simp at this
      · rw [hNv2] at hsub
        have : (1 : ℕ) ∈ ({0} : Finset ℕ) := hsub (by simp)
        simp at this
    · rintro rfl
      exact ⟨by simp [G], by rw [hNv0]⟩
  have hα'0 : G.effectiveAlpha {0} 0 = 1 / 3 := by
    rw [effectiveAlpha_eq, hNs0, hΓ, hS0]
    have hsdiff : ({0, 1} : Finset ℕ) \ {0} = {1} := by decide
    rw [hsdiff, stake_singleton]
    norm_num [G]
  have hEL : G.SatisfiesEigenLayerSlack 1 := by
    rw [satisfiesEigenLayerSlack_iff]
    intro v hv
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hv
    rcases hv' with rfl | rfl | rfl
    · rw [hNv0, Finset.sum_singleton, hS0]; norm_num [G]
    · rw [hNv1, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hS0, hS1]; norm_num [G]
    · rw [hNv2, Finset.sum_singleton, hS1]; norm_num [G]
  have hLoc : G.SatisfiesLocalEigenLayer {0} 1 := by
    rw [satisfiesLocalEigenLayer_iff]
    intro v hv hsub
    have hvΓ : v ∈ G.exclusiveValidators {0} :=
      (G.mem_exclusiveValidators {0}).2 ⟨G.serviceNeighbors_subset_validators {0} hv, hsub⟩
    have hv0 : v = 0 := Finset.mem_singleton.1 (hΓ ▸ hvΓ)
    subst hv0
    rw [hNv0, Finset.sum_singleton, hS0, hα'0]
    norm_num [G]
  have hC_ssub : ({0} : Finset ℕ) ⊂ G.services := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by simp [G], fun heq ↦ ?_⟩
    have h1 : (1 : ℕ) ∈ ({0} : Finset ℕ) := heq.symm ▸ by simp [G]
    simp at h1
  have hα'_pos : ∀ s ∈ ({0} : Finset ℕ), 0 < G.effectiveAlpha {0} s := by
    intro s hs
    have hs0 : s = 0 := Finset.mem_singleton.1 hs
    subst hs0; linarith
  exact ⟨G, {0}, by decide, by decide, hC_ssub, by linarith,
    by rw [hΓ, stake_singleton]; norm_num [G], hpos, hα'_pos, hEL,
    eigenLayerSlack_isGammaSlackSecure G (by norm_num) hpos hEL, hLoc,
    cAttackHeaderSlack_of_satisfiesLocalEigenLayer G (by simp [G]) (by norm_num)
      (fun s hs ↦ hpos s (by simp [G, Finset.mem_singleton.1 hs])) hα'_pos hLoc⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem `thm:length` (`main.tex:992`)
exhibiting a 2-step cascade of reference depth `1` with nonempty validator sets in a `1/2`-slack
secure 3-validator, 2-service network after an initial shock of size `ψ = 1/2`. -/
theorem nonvacuity_cascade_length :
    ∃ (G : RestakingGraph ℕ ℕ) (B₀ : Finset ℕ) (c : List (Finset ℕ × Finset ℕ)),
      2 ≤ G.services.card ∧
      3 ≤ G.validators.card ∧
      G.IsGammaSlackSecure (1 / 2) ∧
      (∀ v ∈ G.validators, (1 : ℝ) ≤ G.sigma v) ∧
      0 < G.stake G.validators ∧
      B₀ ∈ G.shockSet (3 / 4) ∧
      (G.deleteValidators B₀).IsValidCascade c ∧
      G.HasReferenceDepth B₀ c 1 ∧
      c.length = 2 ∧
      (∀ p ∈ c, p.2.Nonempty) := by
  -- 2 services `{0, 1}` with `π = (2, 4/3)`, `α = (1, 1)` and 3 validators `{0, 1, 2}` with
  -- `σ = (4, 3/2, 1)`, edges `(0, 0), (0, 1), (1, 1), (1, 2)`:
  -- `1/2`-slack holds (`σ_{0,1} = 11/2 ≥ 3`, `σ_{1,2} = 5/2 ≥ 2`, `σ_V = 13/2 ≥ 5`);
  -- shock `B₀ = {0}` (`8/13 ≤ 3/4`) enables the 2-step cascade `[({0}, {1}), ({1}, {2})]`
  -- of reference depth `1` (`N_G({0}) ∩ B₀ = {0}`, `N_G({1}) ∩ B₁ = {1}`, `N_G({1}) ∩ B₀ = ∅`).
  let G : RestakingGraph ℕ ℕ :=
    { services := {0, 1}
      validators := {0, 1, 2}
      edges := {(0, 0), (0, 1), (1, 1), (1, 2)}
      mem_services_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      mem_validators_of_mem_edges := by
        intro s v h
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
        rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      pi := fun s ↦ if s = 0 then 2 else 4 / 3
      sigma := fun v ↦ if v = 0 then 4 else if v = 1 then 3 / 2 else 1
      alpha := fun _ ↦ 1
      pi_nonneg := by intro s _; split_ifs <;> norm_num
      sigma_nonneg := by intro v _; split_ifs <;> norm_num
      alpha_pos := by intro _ _; norm_num
      alpha_le_one := by intro _ _; norm_num }
  have hNs0 : G.serviceNeighbors {0} = {0, 1} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hNs1 : G.serviceNeighbors {1} = {1, 2} := by
    ext v; simp [G, mem_serviceNeighbors_singleton]
  have hV_stake : G.stake G.validators = 13 / 2 := by
    rw [G.stake_eq_sum]
    simp only [G]
    rw [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num
  have hS0 : G.serviceStake 0 = 11 / 2 := by
    rw [serviceStake_eq, hNs0, G.stake_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
    norm_num [G]
  have hS1 : G.serviceStake 1 = 5 / 2 := by
    rw [serviceStake_eq, hNs1, G.stake_eq_sum, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [G]
  have hslack : G.IsGammaSlackSecure (1 / 2) := by
    rw [isGammaSlackSecure_iff]
    intro A B hAB
    have hsub_of_mem : ∀ s ∈ A, G.serviceNeighbors {s} ⊆ B := by
      intro s hs
      have hth := hAB.threshold hs
      have hal : G.alpha s = 1 := rfl
      rw [hal, one_mul, serviceStake_eq] at hth
      intro v hv
      by_contra hvB
      have hsub : B ∩ G.serviceNeighbors {s} ⊆ G.serviceNeighbors {s} \ {v} := by
        intro w hw
        rcases Finset.mem_inter.1 hw with ⟨hwB, hwN⟩
        exact Finset.mem_sdiff.2 ⟨hwN, fun heq ↦ hvB (Finset.mem_singleton.1 heq ▸ hwB)⟩
      have hle := G.stake_mono hsub
        (Finset.sdiff_subset.trans (G.serviceNeighbors_subset_validators {s}))
      have hpart := G.stake_sdiff_add_stake (Finset.singleton_subset_iff.2 hv)
      rw [stake_singleton] at hpart
      have hv_pos : 0 < G.sigma v := by
        have hvV := G.serviceNeighbors_subset_validators {s} hv
        have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hvV
        rcases hv' with rfl | rfl | rfl <;> norm_num [G]
      linarith
    have hAsub : A ⊆ {0, 1} := hAB.services_subset
    by_cases h0A : (0 : ℕ) ∈ A
    · by_cases h1A : (1 : ℕ) ∈ A
      · have hAeq : A = {0, 1} :=
          Finset.Subset.antisymm hAsub fun s hs ↦ by
            rcases Finset.mem_insert.1 hs with rfl | hs'
            · exact h0A
            · exact Finset.mem_singleton.1 hs' ▸ h1A
        have hBeq : B = G.validators := by
          refine Finset.Subset.antisymm hAB.validators_subset fun v hv ↦ ?_
          have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by simpa [G] using hv
          rcases hv' with rfl | rfl | rfl
          · exact hsub_of_mem 0 h0A (by rw [hNs0]; simp)
          · exact hsub_of_mem 0 h0A (by rw [hNs0]; simp)
          · exact hsub_of_mem 1 h1A (by rw [hNs1]; simp)
        rw [hAeq, hBeq, hV_stake, G.profit_eq_sum, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        norm_num [G]
      · have hAeq : A = {0} := by
          ext s; simp only [Finset.mem_singleton]
          constructor
          · intro hs
            have : s = 0 ∨ s = 1 := by simpa using hAsub hs
            rcases this with rfl | rfl
            · rfl
            · exact absurd hs h1A
          · rintro rfl; exact h0A
        have hBle : G.stake {0, 1} ≤ G.stake B :=
          G.stake_mono (hNs0 ▸ hsub_of_mem 0 h0A) hAB.validators_subset
        rw [← hNs0, ← serviceStake_eq, hS0] at hBle
        rw [hAeq, profit_singleton]
        norm_num [G] at hBle ⊢
        linarith
    · by_cases h1A : (1 : ℕ) ∈ A
      · have hAeq : A = {1} := by
          ext s; simp only [Finset.mem_singleton]
          constructor
          · intro hs
            have : s = 0 ∨ s = 1 := by simpa using hAsub hs
            rcases this with rfl | rfl
            · exact absurd hs h0A
            · rfl
          · rintro rfl; exact h1A
        have hBle : G.stake {1, 2} ≤ G.stake B :=
          G.stake_mono (hNs1 ▸ hsub_of_mem 1 h1A) hAB.validators_subset
        rw [← hNs1, ← serviceStake_eq, hS1] at hBle
        rw [hAeq, profit_singleton]
        norm_num [G] at hBle ⊢
        linarith
      · have hAeq : A = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro s hs
          have : s = 0 ∨ s = 1 := by simpa using hAsub hs
          rcases this with rfl | rfl
          · exact h0A hs
          · exact h1A hs
        rw [hAeq, profit_empty, mul_zero]
        exact G.stake_nonneg hAB.validators_subset
  have hB₀ : ({0} : Finset ℕ) ∈ G.shockSet (3 / 4) := by
    rw [mem_shockSet, hV_stake, stake_singleton]
    exact ⟨by simp [G], by norm_num [G]⟩
  have hstep1 : (G.deleteValidators {0}).IsValidAttack {0} {1} := by
    rw [isValidAttack_iff]
    refine ⟨?_, ?_⟩
    · refine isAttackingCoalition_of_neighbors_subset (by simp [G]) (by simp [G]) fun s hs ↦ ?_
      have rfl_s : s = 0 := Finset.mem_singleton.1 hs
      subst rfl_s
      rw [serviceNeighbors_deleteValidators, hNs0]
      intro v hv; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      omega
    · rw [deleteValidators_profit, deleteValidators_stake, profit_singleton, stake_singleton]
      norm_num [G]
  have hstep2 : ((G.deleteValidators {0}).deleteValidators {1}).IsValidAttack {1} {2} := by
    rw [isValidAttack_iff]
    refine ⟨?_, ?_⟩
    · refine isAttackingCoalition_of_neighbors_subset (by simp [G]) (by simp [G]) fun s hs ↦ ?_
      have rfl_s : s = 1 := Finset.mem_singleton.1 hs
      subst rfl_s
      rw [serviceNeighbors_deleteValidators, serviceNeighbors_deleteValidators, hNs1]
      intro v hv; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      omega
    · rw [deleteValidators_profit, deleteValidators_profit, deleteValidators_stake,
        deleteValidators_stake, profit_singleton, stake_singleton]
      norm_num [G]
  have hcasc : (G.deleteValidators {0}).IsValidCascade [({0}, {1}), ({1}, {2})] := by
    refine ⟨by simp, by simp, fun i hi ↦ ?_⟩
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · simpa using hstep1
    · simpa using hstep2
  have hdepth : G.HasReferenceDepth {0} [({0}, {1}), ({1}, {2})] 1 := by
    refine ⟨le_rfl, by simp, ⟨0, by simp, le_rfl, ?_⟩, ?_⟩
    · simp only [List.getElem_cons_zero, Nat.sub_self, stepValidators_zero, hNs0]
      exact ⟨0, by simp⟩
    · intro i t ht hi1 hi2 hne
      have ht2 : t = 0 ∨ t = 1 := by simp at ht; omega
      rcases ht2 with rfl | rfl
      · omega
      · by_contra hgt
        have hi_eq : i = 2 := by omega
        subst hi_eq
        simp only [List.getElem_cons_succ, List.getElem_cons_zero,
          show 1 + 1 - 2 = 0 by decide, stepValidators_zero, hNs1] at hne
        rcases hne with ⟨v, hv⟩
        simp at hv
  refine ⟨G, {0}, [({0}, {1}), ({1}, {2})], by decide, by decide, hslack,
    fun v _ ↦ by dsimp [G]; split_ifs <;> norm_num, by linarith, hB₀, hcasc, hdepth, rfl, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact Finset.singleton_nonempty _

end NonVacuityWitnesses

end Papers.arxiv_2407_21785
