module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.TwoPlayerPath

import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Misère Search on Star Graphs and Extremality Across Trees

Formalizes Section 4 and Theorem 1.3 of Ben Andrews, *Strategies in a misère two-player tree
search game* (`arXiv:2411.10502`):

- Optimal moves on star graphs under both two-player play (`isOptimalTwoPlayerMove_starGraph_iff`)
  and exploitative play against a random opponent (`isOptimalExploitativeMove_starGraph_iff`).
- Refutation of tree-structure independence for two-player misère search (`n ≥ 4`):
  `optimalWinProb_pathGraph_lt_starGraph` and `optimalWinProb_pathGraph_eq_starGraph_iff`.
- Asymptotic limits `lim_{n → ∞} P(S_n) = lim_{n → ∞} Q(S_n) = 1`
  (`tendsto_exploitativeFirstProb_starGraph`, `tendsto_exploitativeSecondProb_starGraph`).
- Theorem 1.3 (`exploitativeFirstProb_le_starGraph`, `exploitativeSecondProb_le_starGraph`,
  `exploitativeProb_le_starGraph`): for every `n`-vertex tree `T`, `P(T) ≤ P(S_n)` and
  `Q(T) ≤ Q(S_n)`.

## Main declarations

- `isOptimalTwoPlayerMove_starGraph_center`, `isOptimalTwoPlayerMove_starGraph_iff`:
  uniqueness of the center as the optimal two-player move for `|V| ≥ 3`.
- `optimalWinProb_pathGraph_lt_starGraph`, `optimalWinProb_pathGraph_eq_starGraph_iff`:
  strict gap between `MS(P_n)` and `MS(S_n)` for all `n ≥ 4`.
- `isOptimalExploitativeMove_starGraph_center`, `isOptimalExploitativeMove_starGraph_iff`:
  uniqueness of the center as the optimal exploitative move for `|V| ≥ 3`.
- `tendsto_optimalWinProb_starGraph`, `tendsto_exploitativeFirstProb_starGraph`,
  `tendsto_exploitativeSecondProb_starGraph`: limits equal `1` as `n → ∞`.
- `exploitativeFirstProb_le_starGraph`, `exploitativeSecondProb_le_starGraph`,
  `exploitativeProb_le_starGraph`: Theorem 1.3 extremality of stars among all `n`-vertex trees.

## Source correspondence

Formalizes Theorem 1.3 and Section 4 of `arXiv:2411.10502`.

## Formalization Notes

None (in the display equation on line 552 of `main.tex`, a minus sign is omitted before
`∑_{v ∈ T} deg_T(v)` and immediately restored on the next line `n_T(n_T - 1) - ∑_{v ∈ T} deg_T(v)`).
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open Filter SimpleGraph
open scoped BigOperators Topology

/-! ### 1. Optimal moves on star graphs and comparison with path graphs -/

/-- Guessing the center `r` of a star graph is always an optimal two-player move. -/
theorem isOptimalTwoPlayerMove_starGraph_center {V : Type*} [Fintype V] (r : V) :
    IsOptimalTwoPlayerMove (SimpleGraph.isTree_starGraph r) r := by
  rw [isOptimalTwoPlayerMove_iff, optimalMoveProb_starGraph_center, optimalWinProb_starGraph]

/-- On a star graph with at least `3` vertices, the center `r` is the unique optimal two-player
first move. -/
theorem isOptimalTwoPlayerMove_starGraph_iff {V : Type*} [Fintype V] (r x : V)
    (hcard : 3 ≤ Fintype.card V) :
    IsOptimalTwoPlayerMove (SimpleGraph.isTree_starGraph r) x ↔ x = r := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ isOptimalTwoPlayerMove_starGraph_center r⟩
  rw [isOptimalTwoPlayerMove_iff, optimalMoveProb_starGraph_ne hne,
    optimalWinProb_starGraph, optimalWinProb_starGraph, Fintype.card_fin] at h
  set m : ℕ := Fintype.card V
  have hm1 : 1 ≤ m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hcast] at h
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm10 : (m : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ 1))
  have hm_ge : (3 : ℝ) ≤ m := by exact_mod_cast hcard
  have hlt : (((m : ℝ) - 1) / (m : ℝ)) * (1 - ((m : ℝ) - 1 - 1) / ((m : ℝ) - 1)) <
      ((m : ℝ) - 1) / (m : ℝ) := by
    have hsimp : (((m : ℝ) - 1) / (m : ℝ)) * (1 - ((m : ℝ) - 1 - 1) / ((m : ℝ) - 1)) =
        1 / (m : ℝ) := by
      field_simp
      ring
    rw [hsimp]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  linarith

/-- Failure of tree-structure independence in two-player misère search: for every `n ≥ 4`,
`MS(P_n)` has strictly smaller first-player win probability than `MS(S_n)`. -/
theorem optimalWinProb_pathGraph_lt_starGraph {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    optimalWinProb (isTree_pathGraph n) <
      optimalWinProb (SimpleGraph.isTree_starGraph (0 : Fin n)) := by
  rw [optimalWinProb_starGraph, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have heven : Even n := ⟨n / 2, by omega⟩
    rw [optimalWinProb_pathGraph_even heven, div_lt_div_iff₀ (by norm_num) hn_pos]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
    have hk : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [optimalWinProb_pathGraph_four_mul_add_one k]
    push_cast
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · have heven : Even n := ⟨n / 2, by omega⟩
    rw [optimalWinProb_pathGraph_even heven, div_lt_div_iff₀ (by norm_num) hn_pos]
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨n / 4, by omega⟩
    have hk : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [optimalWinProb_pathGraph_four_mul_add_three k]
    push_cast
    exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- `MS(P_n)` and `MS(S_n)` have equal two-player optimal win probabilities if and only if
`n ≤ 3` (where `P_n` and `S_n` are isomorphic). -/
theorem optimalWinProb_pathGraph_eq_starGraph_iff (n : ℕ) [NeZero n] :
    optimalWinProb (isTree_pathGraph n) =
      optimalWinProb (SimpleGraph.isTree_starGraph (0 : Fin n)) ↔ n ≤ 3 := by
  refine ⟨fun h ↦ by_contra fun hgt ↦ (optimalWinProb_pathGraph_lt_starGraph (by omega)).ne h,
    fun hle ↦ ?_⟩
  have hn1 : 1 ≤ n := NeZero.pos n
  interval_cases n
  · rw [optimalWinProb_pathGraph_one, optimalWinProb_starGraph, Fintype.card_fin]
    norm_num
  · rw [optimalWinProb_pathGraph_two, optimalWinProb_starGraph, Fintype.card_fin]
    norm_num
  · rw [optimalWinProb_pathGraph_three, optimalWinProb_starGraph, Fintype.card_fin]
    norm_num

/-- Guessing the center `r` of a star graph is always an optimal exploitative first move. -/
theorem isOptimalExploitativeMove_starGraph_center {V : Type*} [Fintype V] (r : V) :
    IsOptimalExploitativeMove (SimpleGraph.isTree_starGraph r) r := by
  rw [isOptimalExploitativeMove_iff, exploitativeMoveProb_starGraph_center,
    exploitativeFirstProb_starGraph]

/-- On a star graph with at least `3` vertices, the center `r` is the unique optimal exploitative
first move against `R`. -/
theorem isOptimalExploitativeMove_starGraph_iff {V : Type*} [Fintype V] (r x : V)
    (hcard : 3 ≤ Fintype.card V) :
    IsOptimalExploitativeMove (SimpleGraph.isTree_starGraph r) x ↔ x = r := by
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_,
    fun h ↦ h ▸ isOptimalExploitativeMove_starGraph_center r⟩
  rw [isOptimalExploitativeMove_iff, exploitativeMoveProb_starGraph_ne hne,
    exploitativeSecondProb_starGraph, exploitativeFirstProb_starGraph, Fintype.card_fin] at h
  set m : ℕ := Fintype.card V
  have hm1 : 1 ≤ m := by omega
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
  rw [hcast] at h
  have hm_ge : (3 : ℝ) ≤ m := by exact_mod_cast hcard
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hpos_fac : 0 < ((m : ℝ) - 1) / (m : ℝ) := div_pos hm1_pos (by linarith)
  have hfrac_lt : (((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) - 1) + 2) / ((m : ℝ) - 1) ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hm1_pos 2)]
    linarith
  have hmul_lt := mul_lt_of_lt_one_right hpos_fac hfrac_lt
  linarith

/-! ### 2. Asymptotic limits on star graphs -/

private lemma tendsto_pred_div_succ_one :
    Filter.Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have heq : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) =
      fun n : ℕ ↦ 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
    ext n
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  simpa using tendsto_const_nhds.sub h0

/-- As `n → ∞`, the two-player optimal win probability on `S_n` converges to `1`. -/
theorem tendsto_optimalWinProb_starGraph :
    Filter.Tendsto (fun n : ℕ ↦ optimalWinProb (SimpleGraph.isTree_starGraph (0 : Fin (n + 1))))
      Filter.atTop (nhds 1) := by
  simp_rw [optimalWinProb_starGraph, Fintype.card_fin]
  exact tendsto_pred_div_succ_one

/-- As `n → ∞`, `P(S_n)` converges to `1`. -/
theorem tendsto_exploitativeFirstProb_starGraph :
    Filter.Tendsto
      (fun n : ℕ ↦ exploitativeFirstProb (SimpleGraph.isTree_starGraph (0 : Fin (n + 1))))
      Filter.atTop (nhds 1) := by
  simp_rw [exploitativeFirstProb_starGraph, Fintype.card_fin]
  exact tendsto_pred_div_succ_one

/-- As `n → ∞`, `Q(S_n)` converges to `1`. -/
theorem tendsto_exploitativeSecondProb_starGraph :
    Filter.Tendsto
      (fun n : ℕ ↦ exploitativeSecondProb (SimpleGraph.isTree_starGraph (0 : Fin (n + 1))))
      Filter.atTop (nhds 1) := by
  simp_rw [exploitativeSecondProb_starGraph, Fintype.card_fin]
  have heq : (fun n : ℕ ↦
      (((n + 1 : ℕ) : ℝ) ^ 2 - 2 * ((n + 1 : ℕ) : ℝ) + 2) / ((n + 1 : ℕ) : ℝ) ^ 2) =
      fun n : ℕ ↦ 1 - 2 * (1 / ((n + 1 : ℕ) : ℝ)) + 2 * (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    ext n
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - 2 * (1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (1 - 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
  have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * (1 / ((n + 1 : ℕ) : ℝ)) ^ 2)
      Filter.atTop (nhds (2 * 0 ^ 2)) :=
    tendsto_const_nhds.mul (h0.pow 2)
  simpa using h1.add h2

/-! ### 3. Theorem 1.3: Stars maximize both `P(T)` and `Q(T)` among `n`-vertex trees -/

/-- First-player star extremality: for any finite tree `T` on `V` and any star graph on `W` with
the same number of vertices, `P(T) ≤ P(S_n)`. -/
theorem exploitativeFirstProb_le_starGraph {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) (r : W) (hcard : Fintype.card V = Fintype.card W) :
    exploitativeFirstProb hT ≤ exploitativeFirstProb (SimpleGraph.isTree_starGraph r) := by
  rw [exploitativeFirstProb_starGraph, ← hcard]
  exact exploitativeFirstProb_le_pred_div hT

/-- Second-player star extremality: for any finite tree `T` on `V` and any star graph on `W` with
the same number of vertices, `Q(T) ≤ Q(S_n)`. -/
theorem exploitativeSecondProb_le_starGraph {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} (hT : T.IsTree) (r : W) (hcard : Fintype.card V = Fintype.card W) :
    exploitativeSecondProb hT ≤ exploitativeSecondProb (SimpleGraph.isTree_starGraph r) := by
  classical
  rw [exploitativeSecondProb_starGraph, ← hcard, exploitativeSecondProb_eq hT]
  set n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv_le : ∀ v : V,
      (n : ℝ)⁻¹ +
        ∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
          ((Fintype.card ↥C : ℝ) / (n : ℝ)) *
            exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤
        ((n : ℝ) - (T.degree v : ℝ)) / (n : ℝ) := by
    intro v
    have hcomp_le : ∀ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) / (n : ℝ)) *
          exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤
          ((Fintype.card ↥C : ℝ) - 1) / (n : ℝ) := by
      intro C
      have hc0 : (Fintype.card ↥C : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (NeZero.ne (Fintype.card ↥C))
      calc ((Fintype.card ↥C : ℝ) / (n : ℝ)) *
            exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C)
          ≤ ((Fintype.card ↥C : ℝ) / (n : ℝ)) *
              (((Fintype.card ↥C : ℝ) - 1) / (Fintype.card ↥C : ℝ)) :=
            mul_le_mul_of_nonneg_left (exploitativeFirstProb_le_pred_div _) (by positivity)
        _ = ((Fintype.card ↥C : ℝ) - 1) / (n : ℝ) := by
            field_simp
    have hsum_le : ∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) / (n : ℝ)) *
          exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C) ≤
        ∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
          ((Fintype.card ↥C : ℝ) - 1) / (n : ℝ) :=
      Finset.sum_le_sum fun C _ ↦ hcomp_le C
    have hsum_eq : (∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        ((Fintype.card ↥C : ℝ) - 1) / (n : ℝ)) =
        ((n : ℝ) - 1 - (T.degree v : ℝ)) / (n : ℝ) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, ← Nat.cast_sum, sum_card_connectedComponent_induce_compl v,
        card_connectedComponent_induce_compl_eq_degree hT v,
        Nat.cast_sub hn1, Nat.cast_one]
    have hadd : (n : ℝ)⁻¹ + ((n : ℝ) - 1 - (T.degree v : ℝ)) / (n : ℝ) =
        ((n : ℝ) - (T.degree v : ℝ)) / (n : ℝ) := by
      field_simp
      ring
    linarith
  calc (n : ℝ)⁻¹ * ∑ v : V,
        ((n : ℝ)⁻¹ +
          ∑ C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
            ((Fintype.card ↥C : ℝ) / (n : ℝ)) *
              exploitativeFirstProb (hT.isAcyclic.induce _ |>.isTree_connectedComponent C))
      ≤ (n : ℝ)⁻¹ * ∑ v : V, (((n : ℝ) - (T.degree v : ℝ)) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv_le v) (by positivity)
    _ = ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) / (n : ℝ) ^ 2 := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Nat.cast_sum, sum_degrees_isTree hT, Nat.cast_mul,
          Nat.cast_sub hn1, Nat.cast_ofNat, Nat.cast_one]
        change (n : ℝ)⁻¹ * (((n : ℝ) * (n : ℝ) - 2 * ((n : ℝ) - 1)) / (n : ℝ)) = _
        field_simp
        ring

/-- Star graphs maximize both `P(T)` and `Q(T)` among all finite `n`-vertex trees `T`:
`P(T) ≤ P(S_n)` and `Q(T) ≤ Q(S_n)`. -/
theorem exploitativeProb_le_starGraph {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    let _ : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr
      hT.connected.nonempty)⟩
    exploitativeFirstProb hT ≤
      exploitativeFirstProb (SimpleGraph.isTree_starGraph (0 : Fin (Fintype.card V))) ∧
    exploitativeSecondProb hT ≤
      exploitativeSecondProb (SimpleGraph.isTree_starGraph (0 : Fin (Fintype.card V))) := by
  let _ : NeZero (Fintype.card V) := ⟨Nat.ne_of_gt (Fintype.card_pos_iff.mpr
    hT.connected.nonempty)⟩
  exact ⟨exploitativeFirstProb_le_starGraph hT 0 (Fintype.card_fin _).symm,
    exploitativeSecondProb_le_starGraph hT 0 (Fintype.card_fin _).symm⟩

end Papers.arxiv_2411_10502
