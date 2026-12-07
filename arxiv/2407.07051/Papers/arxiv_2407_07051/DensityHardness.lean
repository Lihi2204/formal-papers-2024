module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.PrefixAdversary
public import Papers.arxiv_2407_07051.RandSparsify
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordPredicates
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge-Density Hardness and Random Vertex Subsampling Isolation

This module proves the edge-density lower bounds and the Williams–Wang–Williams–Yu isolation lemma
under standard Lean axioms:

* `density_makes_hard_decision_eth`: **Theorem A.6 (`fact:density-makes-hard-decision`)**,
  deterministic ETH lower bound for `DecColSub(H)` in terms of average degree `2 |E(H)| / |V(H)|`.
* `density_makes_hard_decision_reth`: randomized `rETH` counterpart for `DecColSub(H)` under
  `ErrorModel.rp`.
* `density_makes_hard_counting_eth`: **Theorem 1.1 (`fact:density-makes-hard`)**, deterministic
  ETH lower bound for `#ColSub(H)` in terms of `|E(H)| / |V(H)|`.
* `induceByBits` and `card_induceByBits_mod_ne_zero_ge`: Williams–Wang–Williams–Yu random vertex
  subsampling (`[WilliamsWWY15, Lemma 2.1]`) proved via `card_support_ge_two_pow_sub_totalDegree`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Cslib.BitString Turing Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Section 1: Regime-1 Sublinear Lower Bounds for `DecColSub(H)` -/

section SublinearColSub

private def emptyColorGraph (k n : ℕ) : EncColoredGraph :=
  if k = 1 then ⟨(List.range n).map fun v => (v, 1), []⟩
  else ⟨(List.range n).map fun v => (v, 0), []⟩

private def witnessColorGraph {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (n : ℕ) : EncColoredGraph :=
  if k = 1 then ⟨((List.range n).map fun v => (v, 1)) ++ [(n, 0)], []⟩
  else
    ⟨((List.range n).map fun v => (v, 0)) ++ ((List.range (k - 1)).map fun j => (n + j, j + 1)),
     (encEdgesOfFin H).map fun e =>
       (if e.1 = 0 then 0 else n + (e.1 - 1), if e.2 = 0 then 0 else n + (e.2 - 1))⟩

private theorem emptyColorGraph_numVertices (k n : ℕ) :
    (emptyColorGraph k n).numVertices = n := by
  have hmap (c : ℕ) : (((List.range n).map fun v => (v, c)).map Prod.fst) = List.range n := by
    rw [List.map_map]; exact List.map_id _
  rw [EncColoredGraph.numVertices_eq, Cslib.Complexity.Graph.length_distinctVertices,
    EncColoredGraph.toGraph_vertices]
  unfold emptyColorGraph
  split_ifs
  · rw [hmap 1, List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  · rw [hmap 0, List.toFinset_card_of_nodup List.nodup_range, List.length_range]

private theorem emptyColorGraph_not_mem_encDecColSub {k : ℕ} (hk : 1 ≤ k)
    (H : SimpleGraph (Fin k)) (n : ℕ) : emptyColorGraph k n ∉ EncColoredGraph.encDecColSub H := by
  intro hmem
  have hpos : 0 < EncColoredGraph.encColSubCount H (emptyColorGraph k n) :=
    (EncColoredGraph.mem_encDecColSub_iff H _).mp hmem
  rw [EncColoredGraph.encColSubCount_eq_card_hom, Nat.card_pos_iff] at hpos
  obtain ⟨⟨φ, hφv, hφc, _⟩⟩ := hpos.1
  have hnd (c : ℕ) : ((((List.range n).map fun v => (v, c)).map Prod.fst)).Nodup := by
    rw [List.map_map]
    simpa [Function.comp_def] using List.nodup_range (n := n)
  by_cases hk1 : k = 1
  · have hmem0 : φ ⟨0, hk⟩ ∈ (emptyColorGraph k n).toGraph.vertices := hφv ⟨0, hk⟩
    simp only [emptyColorGraph, hk1, ↓reduceIte, EncColoredGraph.toGraph_vertices,
      List.map_map, Function.comp_def, List.map_id', List.mem_range] at hmem0
    have hc1 : (emptyColorGraph k n).colorOf (φ ⟨0, hk⟩) = 1 := by
      refine EncColoredGraph.colorOf_eq_of_nodup ?_ ?_
      · simp only [emptyColorGraph, hk1, ↓reduceIte]; exact hnd 1
      · simp only [emptyColorGraph, hk1, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨φ ⟨0, hk⟩, hmem0, rfl⟩
    have hc0 := hφc ⟨0, hk⟩
    dsimp only at hc0
    omega
  · have hk2 : 1 < k := by omega
    have hmem1 : φ ⟨1, hk2⟩ ∈ (emptyColorGraph k n).toGraph.vertices := hφv ⟨1, hk2⟩
    simp only [emptyColorGraph, hk1, ↓reduceIte, EncColoredGraph.toGraph_vertices,
      List.map_map, Function.comp_def, List.map_id', List.mem_range] at hmem1
    have hc0 : (emptyColorGraph k n).colorOf (φ ⟨1, hk2⟩) = 0 := by
      refine EncColoredGraph.colorOf_eq_of_nodup ?_ ?_
      · simp only [emptyColorGraph, hk1, ↓reduceIte]; exact hnd 0
      · simp only [emptyColorGraph, hk1, ↓reduceIte, List.mem_map, List.mem_range]
        exact ⟨φ ⟨1, hk2⟩, hmem1, rfl⟩
    have hc1 := hφc ⟨1, hk2⟩
    dsimp only at hc1
    omega

private theorem witnessColorGraph_mem_encDecColSub {k : ℕ} (hk : 1 ≤ k)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] {n : ℕ} (hn : 1 ≤ n) :
    witnessColorGraph H n ∈ EncColoredGraph.encDecColSub H := by
  rw [EncColoredGraph.mem_encDecColSub_iff]
  rw [EncColoredGraph.encColSubCount_eq_card_hom, Nat.card_pos_iff]
  have hfin : Finite {φ : Fin k → ℕ //
      (∀ i, φ i ∈ (witnessColorGraph H n).toGraph.vertices) ∧
      (∀ i, (witnessColorGraph H n).colorOf (φ i) = i.1) ∧
      ∀ i j, H.Adj i j → (witnessColorGraph H n).toGraph.toSimpleGraph.Adj (φ i) (φ j)} := by
    refine Finite.of_injective
      (f := fun p : {φ : Fin k → ℕ // _} =>
        fun i : Fin k => (⟨p.1 i, p.2.1 i⟩ : {v // v ∈ (witnessColorGraph H n).toGraph.vertices}))
      fun p q h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine ⟨?_, hfin⟩
  by_cases hk1 : k = 1
  · have hnd : ((witnessColorGraph H n).coloredVertices.map Prod.fst).Nodup := by
      simp only [witnessColorGraph, hk1, ↓reduceIte, List.map_append, List.map_map,
        Function.comp_def, List.map_id', List.map_cons, List.map_nil, List.nodup_append,
        List.nodup_range, List.nodup_singleton, List.mem_range, List.mem_singleton, true_and]
      intro a ha b hb; omega
    refine ⟨⟨fun _ => n, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩⟩
    · simp [witnessColorGraph, hk1]
    · have hi0 : i.1 = 0 := by omega
      rw [hi0]
      exact EncColoredGraph.colorOf_eq_of_nodup hnd (by simp [witnessColorGraph, hk1])
    · exact absurd (Fin.ext (by omega) : i = j) (H.ne_of_adj hij)
  · have hnd : ((witnessColorGraph H n).coloredVertices.map Prod.fst).Nodup := by
      simp only [witnessColorGraph, hk1, ↓reduceIte, List.map_append, List.map_map,
        Function.comp_def, List.map_id', List.nodup_append, List.nodup_range, true_and]
      refine ⟨?_, fun a ha b hb => ?_⟩
      · exact List.nodup_range.map (fun _ _ h => by omega)
      · simp only [List.mem_range, List.mem_map] at ha hb
        rcases hb with ⟨j, _, rfl⟩
        omega
    let φ : Fin k → ℕ := fun i => if i.1 = 0 then 0 else n + (i.1 - 1)
    refine ⟨⟨φ, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩⟩
    · simp only [witnessColorGraph, hk1, ↓reduceIte, EncColoredGraph.toGraph_vertices,
        List.map_append, List.map_map, Function.comp_def, List.map_id', List.mem_append,
        List.mem_range, List.mem_map, φ]
      by_cases hi0 : i.1 = 0
      · left; simp [hi0]; omega
      · right; simp only [hi0, ↓reduceIte]; exact ⟨i.1 - 1, by omega, rfl⟩
    · refine EncColoredGraph.colorOf_eq_of_nodup hnd ?_
      simp only [witnessColorGraph, hk1, ↓reduceIte, List.mem_append, List.mem_map,
        List.mem_range, φ]
      by_cases hi0 : i.1 = 0
      · left; exact ⟨0, by omega, by simp [hi0]⟩
      · right; exact ⟨i.1 -
        1, by omega, by simp only [hi0, ↓reduceIte, Prod.mk.injEq, true_and]; omega⟩
    · have hne : φ i ≠ φ j := by
        have hij_ne : i.1 ≠ j.1 := Fin.val_ne_of_ne (H.ne_of_adj hij)
        dsimp only [φ]
        split_ifs <;> omega
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
      refine ⟨hne, ?_⟩
      have hmem_e : (i.1, j.1) ∈ encEdgesOfFin H ∨ (j.1, i.1) ∈ encEdgesOfFin H := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (H.ne_of_adj hij)) with hlt | hgt
        · left; exact (mem_encEdgesOfFin_iff H).mpr ⟨i.2, j.2, hlt, hij⟩
        · right; exact (mem_encEdgesOfFin_iff H).mpr ⟨j.2, i.2, hgt, hij.symm⟩
      rcases hmem_e with h1 | h2
      · left
        simp only [witnessColorGraph, hk1, ↓reduceIte, EncColoredGraph.toGraph_edges, List.mem_map]
        exact ⟨(i.1, j.1), h1, rfl⟩
      · right
        simp only [witnessColorGraph, hk1, ↓reduceIte, EncColoredGraph.toGraph_edges, List.mem_map]
        exact ⟨(j.1, i.1), h2, rfl⟩

private theorem sublinear_half_lt_two_mul (M : ℕ) {e : ℝ} (he1 : e ≤ 1 / 2) :
    (M : ℝ) * (((M + 2) ^ 2 + 1 : ℕ) : ℝ) ^ e + M < 2 * ((M + 2) ^ 2 : ℕ) := by
  set n := (M + 2) ^ 2
  have h1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hpow : ((n + 1 : ℕ) : ℝ) ^ e ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 he1
  have hsq_le : ((n + 1 : ℕ) : ℝ) ≤ ((M + 3 : ℝ) ^ 2) := by
    dsimp only [n]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hhalf : ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ M + 3 := by
    calc ((n + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        ≤ ((M + 3 : ℝ) ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)
      _ = M + 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
  have hmul := mul_le_mul_of_nonneg_left (hpow.trans hhalf) (Nat.cast_nonneg M)
  have h2n : (2 * (n : ℕ) : ℝ) = 2 * ((M : ℝ) + 2) ^ 2 := by dsimp only [n]; push_cast; rfl
  linarith [show 2 * ((M : ℝ) + 2) ^ 2 - ((M : ℝ) * ((M : ℝ) + 3) + (M : ℝ)) =
      (M : ℝ) ^ 2 + 4 * (M : ℝ) + 8 by ring, sq_nonneg (M : ℝ)]

/-- Unconditional sublinear deterministic lower bound for `DecColSub(H)` (`e ≤ 1 / 2`). -/
theorem decColSub_not_sublinear_det {k : ℕ} (hk : 1 ≤ k) (H : SimpleGraph (Fin k))
    {e : ℝ} (he1 : e ≤ 1 / 2) :
    ¬ DecidableInTimeO (EncColoredGraph.encDecColSub H) encColoredGraph
        (fun G => (G.numVertices + 1 : ℝ) ^ e) := by
  classical
  refine not_decidableInTimeO_of_prefix_sep (fun _ => by positivity) fun M => ?_
  set n := (M + 2) ^ 2
  have hn1 : 1 ≤ n := by
    have : 0 < (M + 2) ^ 2 := by positivity
    dsimp only [n]; omega
  let P : List (ℕ × ℕ) :=
    if k = 1 then (List.range n).map fun v => (v, 1) else (List.range n).map fun v => (v, 0)
  have hP_len : P.length = n := by dsimp only [P]; split_ifs <;> simp
  have h1 : (emptyColorGraph k n).coloredVertices = P ++ [] := by
    dsimp only [emptyColorGraph, P]; split_ifs <;> simp
  have h2 : (witnessColorGraph H n).coloredVertices =
      P ++ (if k = 1 then [(n, 0)] else (List.range (k - 1)).map fun j => (n + j, j + 1)) := by
    dsimp only [witnessColorGraph, P]; split_ifs <;> rfl
  obtain ⟨htake, hL1, hL2⟩ := take_encColoredGraph_eq_of_prefix h1 h2
  rw [hP_len] at htake hL1 hL2
  refine ⟨emptyColorGraph k n, witnessColorGraph H n, 2 * n, htake, hL1, hL2, ?_, ?_⟩
  · rw [emptyColorGraph_numVertices]
    simpa [n, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      sublinear_half_lt_two_mul M he1
  · exact ⟨fun h => absurd h (emptyColorGraph_not_mem_encDecColSub hk H n),
      fun h => absurd (witnessColorGraph_mem_encDecColSub hk H hn1) h⟩

/-- Unconditional sublinear randomized lower bound for `DecColSub(H)` (`e ≤ 1 / 2`). -/
theorem decColSub_not_sublinear_rp {k : ℕ} (H : SimpleGraph (Fin k))
    {E : ErrorModel} {e : ℝ} (he1 : e ≤ 1 / 2) :
    ¬ SolvesWithErrorInTimeO (PromiseProblem.ofSet (EncColoredGraph.encDecColSub H))
        encColoredGraph E (fun G => (G.numVertices + 1 : ℝ) ^ e) := by
  refine not_solvesWithErrorInTimeO_of_len_gt (fun _ => by positivity) fun M => ?_
  set n := (M + 2) ^ 2
  refine ⟨emptyColorGraph k n, ?_⟩
  have hlen : 2 * n ≤ (encColoredGraph (emptyColorGraph k n)).length := by
    let P : List (ℕ × ℕ) :=
      if k = 1 then (List.range n).map fun v => (v, 1) else (List.range n).map fun v => (v, 0)
    have hP_len : P.length = n := by dsimp only [P]; split_ifs <;> simp
    have h1 : (emptyColorGraph k n).coloredVertices = P ++ [] := by
      dsimp only [emptyColorGraph, P]; split_ifs <;> simp
    have h := (take_encColoredGraph_eq_of_prefix h1 h1).2.1
    rwa [hP_len] at h
  rw [emptyColorGraph_numVertices]
  have hlt := sublinear_half_lt_two_mul M he1
  have hlenR : ((2 * n : ℕ) : ℝ) ≤ (encColoredGraph (emptyColorGraph k n)).length := by
    exact_mod_cast hlen
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [← hcast]
  have hcast2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  linarith

end SublinearColSub

/-! ### Section 2: Theorems A.6 and 1.1 (`fact:density-makes-hard-decision`,
  `fact:density-makes-hard`) -/

section DensityHardness

private theorem rpow_embed_numVertices_le {k t : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    (r : LinkedRouter k t H) (φ : Cslib.Logic.PL.CNF ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (((embedGraph r φ).numVertices : ℝ) + 1) ^ α ≤
      ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ α * (2 : ℝ) ^ (12 * α * (φ.length / t : ℕ)) := by
  have h1 : (embedGraph r φ).numVertices + 1 ≤
      (k * 2 ^ 16 + 1) * 2 ^ (12 * (φ.length / t)) := by
    have hnv := embedGraph_numVertices_le r φ
    have h2 : 1 ≤ 2 ^ (12 * (φ.length / t)) := Nat.one_le_two_pow
    have hdist : (k * 2 ^ 16 + 1) * 2 ^ (12 * (φ.length / t)) =
        k * 2 ^ 16 * 2 ^ (12 * (φ.length / t)) + 2 ^ (12 * (φ.length / t)) := by ring
    omega
  have h1R : ((embedGraph r φ).numVertices : ℝ) + 1 ≤
      ((k * 2 ^ 16 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (12 * (φ.length / t)) := by
    exact_mod_cast h1
  calc (((embedGraph r φ).numVertices : ℝ) + 1) ^ α
      ≤ (((k * 2 ^ 16 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (12 * (φ.length / t))) ^ α :=
        Real.rpow_le_rpow (by positivity) h1R hα
    _ = ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ α * ((2 : ℝ) ^ (12 * (φ.length / t))) ^ α :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ α * (2 : ℝ) ^ (12 * α * (φ.length / t : ℕ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 2; push_cast; ring

private theorem two_rpow_mul_div_le {a : ℝ} (ha : 0 ≤ a) {δ : ℝ} {t m : ℕ} (ht : 1 ≤ t)
    (hfrac : a / t ≤ δ) :
    (2 : ℝ) ^ (a * (m / t : ℕ)) ≤ (2 : ℝ) ^ (δ * m) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hdiv : ((m / t : ℕ) : ℝ) ≤ (m : ℝ) / t := Nat.cast_div_le
  have h1 : a * ((m / t : ℕ) : ℝ) ≤ a * ((m : ℝ) / t) := mul_le_mul_of_nonneg_left hdiv ha
  have h2 : a * ((m : ℝ) / t) = (a / t) * (m : ℝ) := by ring
  have h3 : (a / t) * (m : ℝ) ≤ δ * (m : ℝ) := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg m)
  linarith

private theorem choose_router_of_avgDeg {k : ℕ} (hk : 1 ≤ k) (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] {β δ : ℝ} {d_emb : ℕ}
    (hβ_pos : 0 < β) (hβ_le1 : β ≤ 1 / 400) (hβ_le2 : β ≤ δ / (2400 * d_emb))
    (hd_emb : 1 ≤ d_emb) (hreg2 : 1 / 2 < β * ((2 * #H.edgeFinset : ℝ) / k)) :
    ∃ t : ℕ, 3 ≤ t ∧ 33 * t * k < #H.edgeFinset ∧
      ((12 * d_emb : ℝ) / t ≤ δ) ∧
      ((12 * (β * ((2 * #H.edgeFinset : ℝ) / k))) / t ≤ δ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hE_gt : 100 * k < #H.edgeFinset := by
    have h1 : (1 / 2 : ℝ) < (1 / 400 : ℝ) * ((2 * #H.edgeFinset : ℝ) / k) :=
      lt_of_lt_of_le hreg2 (mul_le_mul_of_nonneg_right hβ_le1 (by positivity))
    have h1' : (2 * (#H.edgeFinset : ℝ)) / k = 2 * ((#H.edgeFinset : ℝ) / k) := mul_div_assoc 2 _ _
    have h2 : (100 * k : ℝ) < (#H.edgeFinset : ℝ) := by
      have := (lt_div_iff₀ hkpos).mp (show (100 : ℝ) < (#H.edgeFinset : ℝ) / k by linarith)
      linarith
    exact_mod_cast h2
  set t := (#H.edgeFinset - 1) / (33 * k)
  have ht3 : 3 ≤ t := by
    dsimp only [t]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h33 : 33 * t * k < #H.edgeFinset := by
    have h1 : t * (33 * k) ≤ #H.edgeFinset - 1 := Nat.div_mul_le_self _ _
    have h2 : 33 * t * k = t * (33 * k) := by ring
    omega
  have h44 : #H.edgeFinset ≤ 44 * t * k := by
    have h1 : #H.edgeFinset - 1 < (t + 1) * (33 * k) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self t)
    have h2 : (t + 1) * (33 * k) ≤ 44 * t * k := by
      have : 33 * (t + 1) ≤ 44 * t := by omega
      calc (t + 1) * (33 * k) = (33 * (t + 1)) * k := by ring
        _ ≤ (44 * t) * k := Nat.mul_le_mul_right k this
        _ = 44 * t * k := by ring
    omega
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hd_le_88t : (2 * #H.edgeFinset : ℝ) / k ≤ 88 * t := by
    rw [div_le_iff₀ hkpos]
    have h44R : (#H.edgeFinset : ℝ) ≤ 44 * (t : ℝ) * (k : ℝ) := by exact_mod_cast h44
    linarith
  have hd_emb_pos : (0 : ℝ) < d_emb := by exact_mod_cast hd_emb
  refine ⟨t, ht3, h33, ?_, ?_⟩
  · have hd_gt : (1 : ℝ) / (2 * β) < (2 * #H.edgeFinset : ℝ) / k := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have h88 : (1 : ℝ) / (2 * β) < 88 * t := lt_of_lt_of_le hd_gt hd_le_88t
    have ht_gt : (1 : ℝ) / (176 * β) < t := by
      rw [show (1 : ℝ) / (176 * β) = (1 / (2 * β)) / 88 by ring]
      linarith
    have h1 : (12 * (d_emb : ℝ)) / t ≤ 12 * (d_emb : ℝ) * (176 * β) := by
      rw [div_le_iff₀ htpos]
      have hmul := mul_le_mul_of_nonneg_left ht_gt.le (by positivity : (0 : ℝ) ≤
        12 * d_emb * (176 * β))
      have hsimp : 12 * (d_emb : ℝ) * (176 * β) * (1 / (176 * β)) = 12 * d_emb := by field_simp
      linarith
    have h2 : 12 * (d_emb : ℝ) * (176 * β) ≤ δ := by
      have h3 : 2400 * (d_emb : ℝ) * β ≤ δ := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2400 * d_emb)).mp hβ_le2
        linarith
      linarith [show (0 : ℝ) ≤ 288 * (d_emb : ℝ) * β by positivity]
    exact h1.trans h2
  · have h1 : (12 * (β * ((2 * #H.edgeFinset : ℝ) / k))) / t ≤ 12 * β * 88 := by
      rw [div_le_iff₀ htpos]
      have := mul_le_mul_of_nonneg_left hd_le_88t (by positivity : (0 : ℝ) ≤ 12 * β)
      linarith
    have h2 : 12 * β * 88 ≤ δ := by
      have h3 : 2400 * (d_emb : ℝ) * β ≤ δ := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2400 * d_emb)).mp hβ_le2
        linarith
      have h4 : (1 : ℝ) ≤ d_emb := by exact_mod_cast hd_emb
      nlinarith
    exact h1.trans h2

/-- **Theorem A.6 (`fact:density-makes-hard-decision`, deterministic ETH)**: assuming `ETH`, there
exists a universal constant `β > 0` such that for every `k ≥ 1` and every `k`-vertex graph `H` of
average degree `d = 2 |E(H)| / k`, no deterministic multi-tape Turing machine decides `DecColSub(H)`
in time `O((n + 1)^(β · d))` on `n`-vertex colored graphs. -/
theorem density_makes_hard_decision_eth (hETH : ETH) :
    ∃ β : ℝ, 0 < β ∧ ∀ {k : ℕ} (_ : 1 ≤ k) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
      ¬ DecidableInTimeO (EncColoredGraph.encDecColSub H) encColoredGraph
          (fun G => (G.numVertices + 1 : ℝ) ^ (β * ((2 * #H.edgeFinset : ℝ) / k))) := by
  obtain ⟨d_emb, hd_emb, hemb_all⟩ := exists_degree_embedGraph
  obtain ⟨δ_det, hδ_pos, hδ_not⟩ := eth_not_decidableInExpTime_threeSATThree hETH
  set β := min (1 / 400 : ℝ) (δ_det / (2400 * d_emb))
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  refine ⟨β, hβ_pos, fun {k} hk H _ hDec => ?_⟩
  set d := (2 * #H.edgeFinset : ℝ) / k
  have hd_nn : 0 ≤ d := by positivity
  by_cases hreg : β * d ≤ 1 / 2
  · exact decColSub_not_sublinear_det hk H hreg hDec
  · push Not at hreg
    obtain ⟨t, ht3, h33, hfrac1, hfrac2⟩ := choose_router_of_avgDeg hk H hβ_pos
      (min_le_left _ _) (min_le_right _ _) hd_emb hreg
    obtain ⟨r⟩ := exists_linkedRouter (by omega : 1 ≤ t) H h33
    obtain ⟨C_e, e_e, hembO⟩ := hemb_all r
    rw [decidableInTimeO_iff_exists_computableInTimeO] at hDec
    obtain ⟨g, hgA, hg_time⟩ := hDec
    obtain ⟨tg, cg, hgO, htg⟩ := hg_time.exists_computableInO
    have hcomp := hgO.comp hembO
    have hcorr : ∀ φ, φ ∈ ThreeSATThree ↔ (g ∘ embedGraph r) φ = true := fun φ => by
      rw [embedGraph_correct (by omega : 1 ≤ t) r φ,
        ← EncColoredGraph.mem_encDecColSub_iff H (embedGraph r φ)]
      exact hgA (embedGraph r φ)
    apply hδ_not
    refine ⟨e_e, ?_⟩
    rw [decidableInTimeO_iff_exists_computableInTimeO]
    set K0 : ℝ := C_e + cg * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + cg + 1
    refine ⟨g ∘ embedGraph r, hcorr, ?_⟩
    refine (ComputableInTimeO.of_computableInO hcomp (T := fun φ =>
        K0 * (2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e)) fun φ => ?_).mono
      ⌈K0⌉₊ (fun φ => ?_) (fun _ => by positivity)
    · have h1 : ((C_e * 2 ^ (12 * d_emb * (φ.length / t)) * ((encCNF φ).length + 1) ^ e_e : ℕ) :
          ℝ) ≤ C_e * (2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e) := by
        have hpow : ((2 ^ (12 * d_emb * (φ.length / t)) : ℕ) : ℝ) ≤ 2 ^ (δ_det * φ.length) := by
          have heq : ((2 ^ (12 * d_emb * (φ.length / t)) : ℕ) : ℝ) =
              (2 : ℝ) ^ ((12 * (d_emb : ℝ)) * ((φ.length / t : ℕ) : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [heq]
          exact two_rpow_mul_div_le (by positivity) (by omega) hfrac1
        have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤
          (((encCNF φ).length : ℝ) + 1) ^ e_e)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg C_e)
        push_cast at hmul2 ⊢
        linarith [show (C_e : ℝ) * (2 ^ (12 * d_emb * (φ.length / t)) * (((encCNF φ).length : ℝ) +
          1) ^ e_e) = (C_e : ℝ) * 2 ^ (12 * d_emb * (φ.length / t)) *
            (((encCNF φ).length : ℝ) + 1) ^ e_e by ring]
      have h2 : (tg (embedGraph r φ) : ℝ) ≤
          (cg * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + cg) *
            (2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e) := by
        have htg' := htg (embedGraph r φ)
        have hnv := rpow_embed_numVertices_le r φ (mul_nonneg hβ_pos.le hd_nn)
        have hpow2 : (2 : ℝ) ^ (12 * (β * d) * ((φ.length / t : ℕ) : ℝ)) ≤
            2 ^ (δ_det * φ.length) :=
          two_rpow_mul_div_le (by positivity) (by omega) hfrac2
        have hX1 : (1 : ℝ) ≤ 2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
            (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encCNF φ).length]))
        have hPE1 : (1 : ℝ) ≤ (((encCNF φ).length : ℝ) + 1) ^ e_e :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (encCNF φ).length])
        have hmul1 : ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) *
            (2 : ℝ) ^ (12 * (β * d) * ((φ.length / t : ℕ) : ℝ)) ≤
            ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) *
              (2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e) :=
          mul_le_mul_of_nonneg_left
            (hpow2.trans (le_mul_of_one_le_right (by positivity) hPE1)) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left (hnv.trans hmul1) (Nat.cast_nonneg cg)
        have hcg1 : (cg : ℝ) ≤
          cg * (2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e) :=
          le_mul_of_one_le_right (Nat.cast_nonneg cg) hX1
        linarith
      rw [Nat.cast_add]
      have hK0 : (C_e : ℝ) + (cg * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + cg) ≤ K0 := by
        dsimp only [K0]; linarith
      have hm := mul_le_mul_of_nonneg_right hK0
        (by positivity : (0 : ℝ) ≤ 2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e)
      linarith
    · have hceil := Nat.le_ceil K0
      have hm := mul_le_mul_of_nonneg_right hceil
        (by positivity : (0 : ℝ) ≤ 2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e_e)
      linarith [Nat.cast_nonneg (α := ℝ) ⌈K0⌉₊]

/-- **Theorem A.6 (`fact:density-makes-hard-decision`, randomized `rETH`)**: assuming `rETH`, there
exists a universal constant `β > 0` such that for every `k ≥ 1` and every `k`-vertex graph `H` of
average degree `d = 2 |E(H)| / k`, no `ErrorModel.rp` randomized algorithm solves `DecColSub(H)`
in time `O((n + 1)^(β · d))` on `n`-vertex colored graphs. -/
theorem density_makes_hard_decision_reth (hRETH : rETH) :
    ∃ β : ℝ, 0 < β ∧ ∀ {k : ℕ} (_ : 1 ≤ k) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
      ¬ SolvesWithErrorInTimeO (PromiseProblem.ofSet (EncColoredGraph.encDecColSub H))
          encColoredGraph ErrorModel.rp
          (fun G => (G.numVertices + 1 : ℝ) ^ (β * ((2 * #H.edgeFinset : ℝ) / k))) := by
  obtain ⟨d_emb, hd_emb, hemb_all⟩ := exists_degree_embedGraph
  obtain ⟨δ_rp, hδ_pos, hδ_not⟩ := reth_not_solvesWithErrorInExpTime_threeSATThree hRETH
  set β := min (1 / 400 : ℝ) (δ_rp / (2400 * d_emb))
  have hβ_pos : 0 < β := lt_min (by norm_num) (by positivity)
  refine ⟨β, hβ_pos, fun {k} hk H _ hRP => ?_⟩
  set d := (2 * #H.edgeFinset : ℝ) / k
  have hd_nn : 0 ≤ d := by positivity
  by_cases hreg : β * d ≤ 1 / 2
  · exact decColSub_not_sublinear_rp H hreg hRP
  · push Not at hreg
    obtain ⟨t, ht3, h33, hfrac1, hfrac2⟩ := choose_router_of_avgDeg hk H hβ_pos
      (min_le_left _ _) (min_le_right _ _) hd_emb hreg
    obtain ⟨r⟩ := exists_linkedRouter (by omega : 1 ≤ t) H h33
    obtain ⟨C_e, e_e, hembO⟩ := hemb_all r
    obtain ⟨ℓ, V, Tℓ, Sℓ, Tv, Sv, c₀, hℓ, hV, ht, hyes, hno⟩ := hRP
    obtain ⟨cℓ, hcℓ⟩ := hℓ.length_le_time
    have hℓ' := hℓ.comp hembO
    have hV' := hV.comp ((hembO.comp (ComputableInO.fst encCNF encBits)).prod
      (ComputableInO.snd encCNF encBits))
    apply hδ_not
    set K0 : ℝ := (10 + 4 * cℓ) * (C_e + c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 4)
    refine ⟨max e_e 1, ℓ ∘ embedGraph r, fun p => V (embedGraph r p.1, p.2), _, _, _, _,
      ⌈K0⌉₊, hℓ', hV', fun φ w hw => ?_, fun φ hφ => ?_, fun φ hφ => ?_⟩
    · set L := (encCNF φ).length
      set Z : ℝ := 2 ^ (δ_rp * φ.length) * ((L : ℝ) + 1) ^ max e_e 1
      have hZ1 : 1 ≤ Z :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
          (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]))
      have hPE : ((L : ℝ) + 1) ^ e_e ≤ ((L : ℝ) + 1) ^ max e_e 1 :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (le_max_left _ _)
      have hL_le_Z : (L : ℝ) + 1 ≤ Z := by
        have h1 : (L : ℝ) + 1 ≤ ((L : ℝ) + 1) ^ max e_e 1 := by
          simpa only [pow_one] using
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) L]) (le_max_right e_e 1)
        exact h1.trans (le_mul_of_one_le_left (by positivity)
          (Real.one_le_rpow (by norm_num) (by positivity)))
      have hemb_le : ((C_e * 2 ^ (12 * d_emb * (φ.length / t)) * (L + 1) ^ e_e : ℕ) : ℝ) ≤
          C_e * Z := by
        have hpow : ((2 ^ (12 * d_emb * (φ.length / t)) : ℕ) : ℝ) ≤ 2 ^ (δ_rp * φ.length) := by
          have heq : ((2 ^ (12 * d_emb * (φ.length / t)) : ℕ) : ℝ) =
              (2 : ℝ) ^ ((12 * (d_emb : ℝ)) * ((φ.length / t : ℕ) : ℝ)) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; ring
          rw [heq]; exact two_rpow_mul_div_le (by positivity) (by omega) hfrac1
        have hm := mul_le_mul hpow hPE (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C_e)
        push_cast at hm2 ⊢
        dsimp only [Z] at hm2 ⊢
        linarith [show (C_e : ℝ) * (2 ^ (12 * d_emb * (φ.length / t)) * ((L : ℝ) + 1) ^ e_e) =
          (C_e : ℝ) * 2 ^ (12 * d_emb * (φ.length / t)) * ((L : ℝ) + 1) ^ e_e by ring]
      have hsol_le : ((encColoredGraph (embedGraph r φ)).length + Tℓ (embedGraph r φ) +
          Tv (embedGraph r φ, w) : ℝ) ≤
          (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀) * Z := by
        have hta := ht (embedGraph r φ) w hw
        have hnv := rpow_embed_numVertices_le r φ (mul_nonneg hβ_pos.le hd_nn)
        have hpow2 : (2 : ℝ) ^ (12 * (β * d) * ((φ.length / t : ℕ) : ℝ)) ≤
            2 ^ (δ_rp * φ.length) :=
          two_rpow_mul_div_le (by positivity) (by omega) hfrac2
        have hPE1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ max e_e 1 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])
        have hmul1 : ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) *
            (2 : ℝ) ^ (12 * (β * d) * ((φ.length / t : ℕ) : ℝ)) ≤
            ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) * Z :=
          mul_le_mul_of_nonneg_left
            (hpow2.trans (le_mul_of_one_le_right (by positivity) hPE1)) (by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left (hnv.trans hmul1) (Nat.cast_nonneg c₀)
        have hc1 : (c₀ : ℝ) ≤ c₀ * Z := le_mul_of_one_le_right (Nat.cast_nonneg c₀) hZ1
        linarith
      have hTℓ_le : (Tℓ (embedGraph r φ) : ℝ) ≤
          (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀) * Z := by
        linarith [Nat.cast_nonneg (α := ℝ) (encColoredGraph (embedGraph r φ)).length,
          Nat.cast_nonneg (α := ℝ) (Tv (embedGraph r φ, w))]
      have hTv_le : (Tv (embedGraph r φ, w) : ℝ) ≤
          (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀) * Z := by
        linarith [Nat.cast_nonneg (α := ℝ) (encColoredGraph (embedGraph r φ)).length,
          Nat.cast_nonneg (α := ℝ) (Tℓ (embedGraph r φ))]
      have hw_le : (w.length : ℝ) ≤
          cℓ * (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 1) * Z := by
        have h1 := hcℓ (embedGraph r φ)
        rw [encUnary_apply, List.length_replicate] at h1
        have h1R : (w.length : ℝ) ≤ cℓ * ((Tℓ (embedGraph r φ) : ℝ) + 1) := by
          rw [hw]; exact_mod_cast h1
        have hm := mul_le_mul_of_nonneg_left (by linarith : (Tℓ (embedGraph r φ) : ℝ) + 1 ≤
          (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 1) * Z) (Nat.cast_nonneg cℓ)
        linarith [show (cℓ : ℝ) * ((c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 1) * Z) =
          cℓ * (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 1) * Z by ring]
      have hpair_le : ((encPair encCNF encBits (φ, w)).length : ℝ) ≤
          (2 + cℓ * (c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 1)) * Z := by
        rw [length_encPair, encBits_apply]
        have hcast : ((2 * L + 1 + w.length : ℕ) : ℝ) = 2 * (L : ℝ) + 1 + (w.length : ℝ) := by
          push_cast; rfl
        change ((2 * L + 1 + w.length : ℕ) : ℝ) ≤ _
        rw [hcast]
        linarith
      set U : ℝ := C_e + c₀ * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 4
      have hK0_eq : K0 * Z = (10 + 4 * cℓ) * (U * Z) := by dsimp only [K0, U]; ring
      have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil K0) (by positivity : (0 : ℝ) ≤ Z)
      dsimp only [Function.comp_apply]
      have hce_nn : (0 : ℝ) ≤ (C_e : ℝ) * Z := by positivity
      have hcℓ_nn : (0 : ℝ) ≤ (cℓ : ℝ) * Z := by positivity
      have hc0_nn : (0 : ℝ) ≤ (c₀ : ℝ) * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) * Z := by positivity
      have hceil_nn : (0 : ℝ) ≤ (⌈K0⌉₊ : ℝ) := Nat.cast_nonneg _
      have hU_expand : (10 + 4 * (cℓ : ℝ)) * (U * Z) =
          10 * (C_e : ℝ) * Z + 10 * ((c₀ : ℝ) * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀) * Z +
          40 * Z + 4 * (cℓ : ℝ) * (C_e : ℝ) * Z +
          4 * (cℓ : ℝ) * ((c₀ : ℝ) * ((k * 2 ^ 16 + 1 : ℕ) : ℝ) ^ (β * d) + c₀ + 1) * Z +
          12 * (cℓ : ℝ) * Z := by dsimp only [U]; ring
      have h4cℓ_Ce : (0 : ℝ) ≤ 4 * (cℓ : ℝ) * (C_e : ℝ) * Z := by positivity
      change (L : ℝ) +
          ((C_e * 2 ^ (12 * d_emb * (φ.length / t)) * (L + 1) ^ e_e + Tℓ (embedGraph r φ) : ℕ) :
            ℝ) +
          ((((encPair encCNF encBits (φ, w)).length +
              C_e * 2 ^ (12 * d_emb * (φ.length / t)) * (L + 1) ^ e_e) +
            (encPair encCNF encBits (φ, w)).length + Tv (embedGraph r φ, w) : ℕ) : ℝ) ≤
        (⌈K0⌉₊ : ℝ) * Z + (⌈K0⌉₊ : ℝ)
      simp only [Nat.cast_add]
      linarith
    · exact hyes (embedGraph r φ)
        ((EncColoredGraph.mem_encDecColSub_iff H _).mpr
          ((embedGraph_correct (by omega : 1 ≤ t) r φ).mp hφ))
    · exact hno (embedGraph r φ) fun h =>
        hφ ((embedGraph_correct (by omega : 1 ≤ t) r φ).mpr
          ((EncColoredGraph.mem_encDecColSub_iff H _).mp h))

private theorem computableInDegree_posNat :
    ComputableInDegree (fun n : ℕ => decide (0 < n)) encNat encBool 1 0 := by
  refine Internal.WordPredicates.computableInDegree_of_nonemptyT fun n => ?_
  rw [encNat_apply]
  cases h : n.bits with
  | nil =>
    have hn0 : n = 0 := Nat.bits_eq_nil_iff.mp h
    subst hn0; rfl
  | cons b bs =>
    have hn_ne : n ≠ 0 := fun h0 => by rw [h0] at h; simp at h
    have hpos : 0 < n := Nat.pos_of_ne_zero hn_ne
    simp only [hpos, decide_true, encBool_apply]
    change [true] = [true] ++ Internal.WordPredicates.nonemptyT.run true bs
    rw [Internal.WordPredicates.nonemptyT_run_true, List.append_nil]

/-- **Theorem 1.1 (`fact:density-makes-hard`)**: assuming `ETH`, there exists a universal constant
`β > 0` such that for every `k ≥ 1` and every `k`-vertex graph `H`, no deterministic multi-tape
Turing machine computes `#Sub(H^{can} → G)` in time `O((n + 1)^(β · |E(H)| / k))` on `n`-vertex
colored graphs `G`. -/
theorem density_makes_hard_counting_eth (hETH : ETH) :
    ∃ β : ℝ, 0 < β ∧ ∀ {k : ℕ} (_ : 1 ≤ k) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
      ¬ ComputableInTimeO (EncColoredGraph.encColSubCount H) encColoredGraph encNat
          (fun G => (G.numVertices + 1 : ℝ) ^ (β * ((#H.edgeFinset : ℝ) / k))) := by
  obtain ⟨β₀, hβ₀_pos, hβ₀_not⟩ := density_makes_hard_decision_eth hETH
  refine ⟨2 * β₀, by positivity, fun {k} hk H _ hCnt => ?_⟩
  obtain ⟨t, c, hCntO, ht⟩ := hCnt.exists_computableInO
  obtain ⟨cL, hcL⟩ := hCntO.length_le_time
  have hcomp := computableInDegree_posNat.inO.comp hCntO
  have hdec : DecidableInTimeO (EncColoredGraph.encDecColSub H) encColoredGraph
      (fun G => (G.numVertices + 1 : ℝ) ^ (β₀ * ((2 * #H.edgeFinset : ℝ) / k))) := by
    rw [decidableInTimeO_iff_exists_computableInTimeO]
    refine ⟨fun G => decide (0 < EncColoredGraph.encColSubCount H G),
      fun G => by rw [EncColoredGraph.mem_encDecColSub_iff, decide_eq_true_eq], ?_⟩
    have hexp : (2 * β₀) * ((#H.edgeFinset : ℝ) / k) = β₀ * ((2 * #H.edgeFinset : ℝ) / k) := by ring
    refine (ComputableInTimeO.of_computableInO hcomp (T := fun G =>
        ((1 + cL) * c + cL + 2 : ℕ) *
          (G.numVertices + 1 : ℝ) ^ (β₀ * ((2 * #H.edgeFinset : ℝ) / k)) +
        ((1 + cL) * c + cL + 2 : ℕ)) fun G => ?_).mono
      ((1 + cL) * c + cL + 2) (fun G => le_rfl) (fun _ => by positivity)
    have h1 := hcL G
    have h2 : (t G : ℝ) ≤
      c * (G.numVertices + 1 : ℝ) ^ (β₀ * ((2 * #H.edgeFinset : ℝ) / k)) + c := by
      rw [← hexp]; exact ht G
    have hpow1 : (1 : ℝ) ≤ (G.numVertices + 1 : ℝ) ^ (β₀ * ((2 * #H.edgeFinset : ℝ) / k)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) G.numVertices]) (by positivity)
    have hnat : t G + ((encNat (EncColoredGraph.encColSubCount H G)).length + 1) ^ 1 ≤
        (1 + cL) * t G + cL + 1 := by
      rw [pow_one, Nat.add_mul, one_mul]
      rw [Nat.mul_add, mul_one] at h1
      omega
    have hnatR : ((t G + ((encNat (EncColoredGraph.encColSubCount H G)).length + 1) ^ 1 : ℕ) : ℝ) ≤
        ((1 + cL : ℕ) : ℝ) * (t G : ℝ) + (cL : ℝ) + 1 := by exact_mod_cast hnat
    have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (1 + cL))
    push_cast at hnatR hm ⊢
    nlinarith
  exact hβ₀_not hk H hdec

end DensityHardness

/-! ### Section 3: Williams–Wang–Williams–Yu Random Vertex Subsampling (`[WilliamsWWY15,
  Lemma 2.1]`) -/

section SubsamplingIsolation

/-- Vertex-induced subsampling of an encoded colored graph `G` by a bitmask `w`: retains vertices
whose paired bit in `G.coloredVertices.zip w` is `true`, and all edges between retained vertices. -/
def induceByBits (G : EncColoredGraph) (w : List Bool) : EncColoredGraph :=
  let kept := ((G.coloredVertices.zip w).filter fun p => p.2).map Prod.fst
  let keptVs := kept.map Prod.fst
  ⟨kept, G.edges.filter fun e => decide (e.1 ∈ keptVs) && decide (e.2 ∈ keptVs)⟩

theorem computableInPolyTime_induceByBits :
    ComputableInPolyTime (fun p : EncColoredGraph × List Bool => induceByBits p.1 p.2)
      (encPair encColoredGraph encBits) encColoredGraph := by
  have hzip : ComputableInPolyTime
      (fun p : EncColoredGraph × List Bool => p.1.coloredVertices.zip p.2)
      (encPair encColoredGraph encBits) (encList (encPair (encPair encNat encNat) encBool)) :=
    (ComputableInPolyTime.zip (encPair encNat encNat) encBool).comp
      ((encColoredGraph_coloredVertices_polyTime.comp
          (ComputableInPolyTime.fst encColoredGraph encBits)).prod
        (ComputableInPolyTime.bitsToList.comp
          (ComputableInPolyTime.snd encColoredGraph encBits)))
  have hfilt : ComputableInPolyTime
      (fun p : EncColoredGraph × List Bool => (p.1.coloredVertices.zip p.2).filter fun q => q.2)
      (encPair encColoredGraph encBits) (encList (encPair (encPair encNat encNat) encBool)) :=
    ComputableInPolyTime.filterWithInput hzip
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hkept : ComputableInPolyTime
      (fun p : EncColoredGraph × List Bool =>
        ((p.1.coloredVertices.zip p.2).filter fun q => q.2).map Prod.fst)
      (encPair encColoredGraph encBits) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id' hfilt
  have hkeptVs : ComputableInPolyTime
      (fun p : EncColoredGraph × List Bool =>
        (((p.1.coloredVertices.zip p.2).filter fun q => q.2).map Prod.fst).map Prod.fst)
      (encPair encColoredGraph encBits) (encList encNat) :=
    ComputableInPolyTime.mapWith
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)) .id' hkept
  have hedges : ComputableInPolyTime
      (fun p : EncColoredGraph × List Bool =>
        p.1.edges.filter fun e =>
          decide (e.1 ∈ (((p.1.coloredVertices.zip p.2).filter fun q => q.2).map Prod.fst).map
              Prod.fst) &&
          decide (e.2 ∈ (((p.1.coloredVertices.zip p.2).filter fun q => q.2).map Prod.fst).map
              Prod.fst))
      (encPair encColoredGraph encBits) (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput
      (encColoredGraph_edges_polyTime.comp (ComputableInPolyTime.fst _ _)) ?_
    have hkv := hkeptVs.comp
      (ComputableInPolyTime.fst (encPair encColoredGraph encBits) (encPair encNat encNat))
    have hm1 := ComputableInPolyTime.decide_mem hkv
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encColoredGraph encBits) (encPair encNat encNat)))
    have hm2 := ComputableInPolyTime.decide_mem hkv
      ((ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encColoredGraph encBits) (encPair encNat encNat)))
    exact ComputableInPolyTime.bool_and.comp (hm1.prod hm2)
  exact (encColoredGraph_mk_polyTime.comp (hkept.prod hedges)).of_enc_eq fun _ => rfl

private theorem mem_coloredVertices_induceByBits_iff (G : EncColoredGraph)
    (x : Fin G.coloredVertices.length → Bool) (p : ℕ × ℕ) :
    p ∈ (induceByBits G (List.ofFn x)).coloredVertices ↔
      ∃ i : Fin G.coloredVertices.length, G.coloredVertices[i.1] = p ∧ x i = true := by
  simp only [induceByBits, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨q, b⟩, ⟨hmem, hb⟩, rfl⟩
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hi_len : i < G.coloredVertices.length := by
      rw [List.length_zip, List.length_ofFn, min_self] at hi; exact hi
    rw [List.getElem_zip, List.getElem_ofFn] at hget
    rcases Prod.mk.inj hget with ⟨hq, hbx⟩
    exact ⟨⟨i, hi_len⟩, hq, hbx ▸ hb⟩
  · rintro ⟨i, hp, hxi⟩
    refine ⟨(p, true), ⟨?_, rfl⟩, rfl⟩
    have hi_zip : i.1 < (G.coloredVertices.zip (List.ofFn x)).length := by
      rw [List.length_zip, List.length_ofFn, min_self]; exact i.2
    have hget : (G.coloredVertices.zip (List.ofFn x))[i.1]'hi_zip = (p, true) := by
      rw [List.getElem_zip, List.getElem_ofFn, hp, hxi]
    exact hget ▸ List.getElem_mem hi_zip

private theorem map_fst_zip_eq_take {α β : Type*} (l : List α) (w : List β) :
    (l.zip w).map Prod.fst = l.take w.length := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih =>
    cases w with
    | nil => simp
    | cons b bs => simp [ih]

private theorem induceByBits_sublist (G : EncColoredGraph) (w : List Bool) :
    List.Sublist (induceByBits G w).coloredVertices G.coloredVertices := by
  dsimp only [induceByBits]
  have h1 := List.filter_sublist (p := fun p : (ℕ × ℕ) × Bool => p.2) (l := G.coloredVertices.zip w)
  have h2 := h1.map Prod.fst
  rw [map_fst_zip_eq_take] at h2
  exact h2.trans (List.take_sublist _ _)

theorem induceByBits_numVertices_le (G : EncColoredGraph) (w : List Bool) :
    (induceByBits G w).numVertices ≤ G.numVertices := by
  rw [EncColoredGraph.numVertices_eq, EncColoredGraph.numVertices_eq,
    Cslib.Complexity.Graph.length_distinctVertices, Cslib.Complexity.Graph.length_distinctVertices,
    EncColoredGraph.toGraph_vertices, EncColoredGraph.toGraph_vertices]
  refine Finset.card_le_card fun v hv => ?_
  rw [List.mem_toFinset] at hv ⊢
  exact ((induceByBits_sublist G w).map Prod.fst).subset hv

theorem encColSubCount_induceByBits_eq_zero_of_zero {k : ℕ} (H : SimpleGraph (Fin k))
    {G : EncColoredGraph} (hnd : (G.coloredVertices.map Prod.fst).Nodup)
    (h0 : EncColoredGraph.encColSubCount H G = 0) (w : List Bool) :
    EncColoredGraph.encColSubCount H (induceByBits G w) = 0 := by
  by_contra hne
  have hpos : 0 < EncColoredGraph.encColSubCount H (induceByBits G w) := Nat.pos_of_ne_zero hne
  rw [EncColoredGraph.encColSubCount_eq_card_hom, Nat.card_pos_iff] at hpos
  obtain ⟨⟨φ, hφv, hφc, hφadj⟩⟩ := hpos.1
  have hsub := induceByBits_sublist G w
  have hnd_sub : ((induceByBits G w).coloredVertices.map Prod.fst).Nodup :=
    hnd.sublist (hsub.map Prod.fst)
  have hposG : 0 < EncColoredGraph.encColSubCount H G := by
    rw [EncColoredGraph.encColSubCount_eq_card_hom, Nat.card_pos_iff]
    have hfin : Finite {ψ : Fin k → ℕ //
        (∀ i, ψ i ∈ G.toGraph.vertices) ∧ (∀ i, G.colorOf (ψ i) = i.1) ∧
        ∀ i j, H.Adj i j → G.toGraph.toSimpleGraph.Adj (ψ i) (ψ j)} :=
      Finite.of_injective
        (f := fun p => fun i => (⟨p.1 i, p.2.1 i⟩ : {v // v ∈ G.toGraph.vertices}))
        fun p q h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
    refine ⟨⟨⟨φ, fun i => by
        rw [EncColoredGraph.toGraph_vertices]
        exact (hsub.map Prod.fst).subset
          (by simpa only [EncColoredGraph.toGraph_vertices] using hφv i),
      fun i => ?_, fun i j hij => ?_⟩⟩, hfin⟩
    · have hmem_map : φ i ∈ (induceByBits G w).coloredVertices.map Prod.fst := by
        simpa only [EncColoredGraph.toGraph_vertices] using hφv i
      obtain ⟨⟨v, c⟩, hmem, hv⟩ := List.mem_map.mp hmem_map
      dsimp only at hv; subst hv
      have hc1 := EncColoredGraph.colorOf_eq_of_nodup hnd_sub hmem
      have hc2 := EncColoredGraph.colorOf_eq_of_nodup hnd (hsub.subset hmem)
      rw [hc2, ← hc1, hφc i]
    · have hadj := hφadj i j hij
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj, EncColoredGraph.toGraph_edges] at hadj ⊢
      dsimp only [induceByBits] at hadj
      refine ⟨hadj.1, ?_⟩
      rcases hadj.2 with he | he
      · left; exact (List.mem_filter.mp he).1
      · right; exact (List.mem_filter.mp he).1
  omega

/-- **Williams–Wang–Williams–Yu Random Vertex Subsampling (`[WilliamsWWY15, Lemma 2.1]`)**:
for any prime `p`, `k`-vertex pattern `H`, and vertex-deduplicated colored graph `G` with
`#Sub(H^{can} → G) > 0`, at least `2^(|V(G)| - k)` vertex subsets `x : Fin |V(G)| → Bool` satisfy
`#Sub(H^{can} → G[x]) ≢ 0 (mod p)`. -/
theorem card_induceByBits_mod_ne_zero_ge {p k : ℕ} [Fact p.Prime]
    (H : SimpleGraph (Fin k)) {G : EncColoredGraph}
    (hnd : (G.coloredVertices.map Prod.fst).Nodup)
    (hpos : 0 < EncColoredGraph.encColSubCount H G) :
    k ≤ G.coloredVertices.length ∧
      2 ^ (G.coloredVertices.length - k) ≤
        (Finset.univ.filter fun x : Fin G.coloredVertices.length → Bool =>
          (EncColoredGraph.encColSubCount H (induceByBits G (List.ofFn x)) : ZMod p) ≠ 0).card := by
  classical
  set n := G.coloredVertices.length
  let HomG := {φ : Fin k → ℕ //
    (∀ i, φ i ∈ G.toGraph.vertices) ∧ (∀ i, G.colorOf (φ i) = i.1) ∧
    ∀ i j, H.Adj i j → G.toGraph.toSimpleGraph.Adj (φ i) (φ j)}
  have : Finite HomG := Finite.of_injective
    (f := fun p : HomG => fun i : Fin k => (⟨p.1 i, p.2.1 i⟩ : {v // v ∈ G.toGraph.vertices}))
    fun p q h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  let _ : Fintype HomG := Fintype.ofFinite HomG
  have hpos' : 0 < Nat.card HomG := by rwa [EncColoredGraph.encColSubCount_eq_card_hom] at hpos
  obtain ⟨φ₀⟩ := (Nat.card_pos_iff.mp hpos').1
  -- Unique index map `idxOf v` for vertices declared in `G`.
  have hex_idx (v : ℕ) (hv : v ∈ G.toGraph.vertices) :
      ∃ i : Fin n, G.coloredVertices[i.1].1 = v := by
    rw [EncColoredGraph.toGraph_vertices] at hv
    obtain ⟨⟨u, c⟩, hmem, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, congrArg Prod.fst hget⟩
  have huniq_idx {i j : Fin n} (heq : G.coloredVertices[i.1].1 = G.coloredVertices[j.1].1) :
      i = j := by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hi' : i.1 < (G.coloredVertices.map Prod.fst).length := by simp [n]
    have hj' : j.1 < (G.coloredVertices.map Prod.fst).length := by simp [n]
    have h1 : (G.coloredVertices.map Prod.fst)[i.1]'hi' =
        (G.coloredVertices.map Prod.fst)[j.1]'hj' := by simp [heq]
    have hfin := hinj (a₁ := ⟨i.1, hi'⟩) (a₂ := ⟨j.1, hj'⟩) h1
    exact Fin.ext (congrArg (Fin.val : Fin (G.coloredVertices.map Prod.fst).length → ℕ) hfin)
  let idxHom (φ : HomG) (i : Fin k) : Fin n := (hex_idx (φ.1 i) (φ.2.1 i)).choose
  have hidx_val (φ : HomG) (i : Fin k) : G.coloredVertices[(idxHom φ i).1].1 = φ.1 i :=
    (hex_idx (φ.1 i) (φ.2.1 i)).choose_spec
  have hidx_inj (φ : HomG) : Function.Injective (idxHom φ) := fun i j hij => by
    have hget : G.coloredVertices[(idxHom φ i).1].1 = G.coloredVertices[(idxHom φ j).1].1 :=
      congrArg (fun idx : Fin n => G.coloredVertices[idx.1].1) hij
    have hv : φ.1 i = φ.1 j := (hidx_val φ i).symm.trans (hget.trans (hidx_val φ j))
    exact Fin.ext (by rw [← φ.2.2.1 i, ← φ.2.2.1 j, hv])
  have hk_le : k ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (idxHom φ₀) (hidx_inj φ₀)
  refine ⟨hk_le, ?_⟩
  let S_of (φ : HomG) : Finset (Fin n) := Finset.univ.image (idxHom φ)
  have hS_card (φ : HomG) : (S_of φ).card = k := by
    rw [Finset.card_image_of_injective _ (hidx_inj φ), Finset.card_univ, Fintype.card_fin]
  -- Exact count of colorful `H`-copies surviving in `induceByBits G (List.ofFn x)`.
  have hcount_eq (x : Fin n → Bool) :
      EncColoredGraph.encColSubCount H (induceByBits G (List.ofFn x)) =
        (Finset.univ.filter fun φ : HomG => ∀ i : Fin k, x (idxHom φ i) = true).card := by
    have hsub := induceByBits_sublist G (List.ofFn x)
    have hnd_sub : ((induceByBits G (List.ofFn x)).coloredVertices.map Prod.fst).Nodup :=
      hnd.sublist (hsub.map Prod.fst)
    rw [EncColoredGraph.encColSubCount_eq_card_hom, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    let liftHom :
        {φ : Fin k → ℕ //
          (∀ i, φ i ∈ (induceByBits G (List.ofFn x)).toGraph.vertices) ∧
          (∀ i, (induceByBits G (List.ofFn x)).colorOf (φ i) = i.1) ∧
          ∀ i j, H.Adj i j → (induceByBits G (List.ofFn x)).toGraph.toSimpleGraph.Adj (φ i) (φ j)} →
        HomG := fun ψ =>
      ⟨ψ.1,
        fun i => by
          rw [EncColoredGraph.toGraph_vertices]
          exact (hsub.map Prod.fst).subset
            (by simpa only [EncColoredGraph.toGraph_vertices] using ψ.2.1 i),
        fun i => by
          have hmem_map : ψ.1 i ∈ (induceByBits G (List.ofFn x)).coloredVertices.map Prod.fst := by
            simpa only [EncColoredGraph.toGraph_vertices] using ψ.2.1 i
          obtain ⟨⟨v, c⟩, hmem, hv⟩ := List.mem_map.mp hmem_map
          dsimp only at hv; subst hv
          rw [EncColoredGraph.colorOf_eq_of_nodup hnd (hsub.subset hmem),
            ← EncColoredGraph.colorOf_eq_of_nodup hnd_sub hmem, ψ.2.2.1 i],
        fun i j hij => by
          have hadj := ψ.2.2.2 i j hij
          rw [Cslib.Complexity.Graph.toSimpleGraph_adj, EncColoredGraph.toGraph_edges] at hadj ⊢
          dsimp only [induceByBits] at hadj
          exact ⟨hadj.1, hadj.2.imp (fun h => (List.mem_filter.mp h).1)
            (fun h => (List.mem_filter.mp h).1)⟩⟩
    refine Nat.card_congr
      { toFun := fun ψ => ⟨liftHom ψ, ?_⟩
        invFun := fun φ =>
          ⟨φ.1.1, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have hmem_map : ψ.1 i ∈ (induceByBits G (List.ofFn x)).coloredVertices.map Prod.fst := by
        simpa only [EncColoredGraph.toGraph_vertices] using ψ.2.1 i
      obtain ⟨⟨v, c⟩, hmem, hv⟩ := List.mem_map.mp hmem_map
      dsimp only at hv
      obtain ⟨j, hj_get, hxj⟩ := (mem_coloredVertices_induceByBits_iff G x (v, c)).mp hmem
      have hjeq : idxHom (liftHom ψ) i = j := huniq_idx (by
        rw [hidx_val, show (liftHom ψ).1 i = ψ.1 i from rfl, ← hv]
        exact (congrArg Prod.fst hj_get).symm)
      rw [hjeq]; exact hxj
    · rw [EncColoredGraph.toGraph_vertices]
      have hxi : x (idxHom φ.1 i) = true := (Finset.mem_filter.mp φ.2).2 i
      have hmem : G.coloredVertices[(idxHom φ.1 i).1] ∈
          (induceByBits G (List.ofFn x)).coloredVertices :=
        (mem_coloredVertices_induceByBits_iff G x _).mpr ⟨idxHom φ.1 i, rfl, hxi⟩
      exact List.mem_map.mpr ⟨G.coloredVertices[(idxHom φ.1 i).1], hmem, hidx_val φ.1 i⟩
    · have hxi : x (idxHom φ.1 i) = true := (Finset.mem_filter.mp φ.2).2 i
      set p := G.coloredVertices[(idxHom φ.1 i).1]
      have hmem : (p.1, p.2) ∈ (induceByBits G (List.ofFn x)).coloredVertices :=
        (mem_coloredVertices_induceByBits_iff G x _).mpr ⟨idxHom φ.1 i, rfl, hxi⟩
      have hmemG : (p.1, p.2) ∈ G.coloredVertices := List.getElem_mem _
      have hv_eq : p.1 = φ.1.1 i := hidx_val φ.1 i
      rw [← hv_eq, EncColoredGraph.colorOf_eq_of_nodup hnd_sub hmem,
        ← EncColoredGraph.colorOf_eq_of_nodup hnd hmemG, hv_eq, φ.1.2.2.1 i]
    · have hadj := φ.1.2.2.2 i j hij
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj, EncColoredGraph.toGraph_edges] at hadj ⊢
      dsimp only [induceByBits]
      have hv_in (r : Fin k) : φ.1.1 r ∈
          ((G.coloredVertices.zip (List.ofFn x)).filter (fun p => p.2) |>.map Prod.fst).map
            Prod.fst := by
        have hxr : x (idxHom φ.1 r) = true := (Finset.mem_filter.mp φ.2).2 r
        have hmem : G.coloredVertices[(idxHom φ.1 r).1] ∈
            (induceByBits G (List.ofFn x)).coloredVertices :=
          (mem_coloredVertices_induceByBits_iff G x _).mpr ⟨idxHom φ.1 r, rfl, hxr⟩
        exact List.mem_map.mpr ⟨_, hmem, hidx_val φ.1 r⟩
      refine ⟨hadj.1, ?_⟩
      rcases hadj.2 with he | he
      · left
        refine List.mem_filter.mpr ⟨he, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hv_in i, hv_in j⟩
      · right
        refine List.mem_filter.mpr ⟨he, ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact ⟨hv_in j, hv_in i⟩
  -- Express `x ↦ (encColSubCount H (induceByBits G (List.ofFn x)) : ZMod p)` as a degree-`≤ k`
  -- polynomial over `ZMod p`.
  let f : (Fin n → Bool) → ZMod p := fun x =>
    (EncColoredGraph.encColSubCount H (induceByBits G (List.ofFn x)) : ZMod p)
  have hf_eq (x : Fin n → Bool) : f x = ∑ φ : HomG, monomial (ZMod p) (S_of φ) x := by
    dsimp only [f]
    rw [hcount_eq x, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [monomial_apply, S_of, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    by_cases hall : ∀ i : Fin k, x (idxHom φ i) = true
    · simp [hall]
    · simp [hall]
  have hf_deg : totalDegree f ≤ k := by
    rw [totalDegree_le_iff_mem_lowDegree]
    have hfun : f = ∑ φ : HomG, monomial (ZMod p) (S_of φ) := by
      funext x; rw [hf_eq x, Finset.sum_apply]
    rw [hfun]
    refine Submodule.sum_mem _ fun φ _ => ?_
    exact Submodule.subset_span ⟨S_of φ, Set.mem_ofPred.mpr (le_of_eq (hS_card φ)), rfl⟩
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval := congrFun h0 (boolIndicator (S_of φ₀))
    dsimp only [f, Pi.zero_apply] at hval
    rw [hcount_eq] at hval
    have hcard1 : (Finset.univ.filter fun φ : HomG =>
        ∀ i : Fin k, boolIndicator (S_of φ₀) (idxHom φ i) = true).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨φ₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, boolIndicator_apply,
          decide_eq_true_eq]
        intro i; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · intro φ hφ
        have hall := (Finset.mem_filter.mp hφ).2
        refine Subtype.ext (funext fun i => ?_)
        have hmem : idxHom φ i ∈ S_of φ₀ := by
          simpa [boolIndicator_apply] using hall i
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hget : G.coloredVertices[(idxHom φ i).1].1 = G.coloredVertices[(idxHom φ₀ j).1].1 :=
          congrArg (fun idx : Fin n => G.coloredVertices[idx.1].1) hj.symm
        have hv : φ.1 i = φ₀.1 j := (hidx_val φ i).symm.trans (hget.trans (hidx_val φ₀ j))
        have hij : i = j := Fin.ext (by rw [← φ.2.2.1 i, ← φ₀.2.2.1 j, hv])
        rw [hv, hij]
    rw [hcard1, Nat.cast_one] at hval
    exact one_ne_zero hval
  have hsz := card_support_ge_two_pow_sub_totalDegree hf_ne
  rw [Fintype.card_fin] at hsz
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hf_deg n)).trans hsz

end SubsamplingIsolation

end Papers.arxiv_2407_07051
