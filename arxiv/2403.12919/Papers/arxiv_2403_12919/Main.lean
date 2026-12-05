/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Suyun Jiang, Hong Liu and Maya
   Sankar, "Generalized Ramsey--Tur\'an density for cliques", arXiv:2403.12919 (v1),
   https://arxiv.org/abs/2403.12919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12919.WeightedBasic

import Papers.arxiv_2403_12919.Counterexamples
import Papers.arxiv_2403_12919.EventualPeriodicity
import Papers.arxiv_2403_12919.ReductionLB
import Papers.arxiv_2403_12919.ReductionUB
import Papers.arxiv_2403_12919.SmallCases
import Papers.arxiv_2403_12919.WeightedStructure

/-!
# Main Results on Generalized Ramsey–Turán Density for Cliques

Top-level assembly for Gao–Jiang–Liu–Sankar, *Generalized Ramsey–Turán density for cliques*:
the exact equivalence between the generalized Ramsey–Turán density $\varrho_s(K_t)$ and the
weighted Turán density $\pi_s(\mathcal{K}_t)$, the diagonalizing weighted-to-graph bridge from
weighted $(b,a)$-partitions to extremal graph sequences admitting $(b,a)$-partitions, the full
existence theorem for extremal graph sequences admitting $(b,a)$-partitions with $a + b = t - 1$,
the unconditional small-parameter lemmas, and the complete resolution (positive cases and
counterexamples) of the Balogh–Liu–Sharifzadeh conjecture in both weighted and graph forms.

## Main declarations

- **Reduction to weighted graphs**: `RamseyTuran.ramseyTuranDensity_eq_weightedTuranDensity`.
- **Weighted-to-graph extremal family bridge**:
  `RamseyTuran.exists_extremalFamily_admitsGraphPartition_of_weightedGraph`,
  `RamseyTuran.blsConjecture_of_blsWeightedConjecture`.
- **Main structure theorem for graph sequences**:
  `RamseyTuran.exists_extremalFamily_admitsGraphPartition`.
- **Small-parameter lemmas**:
  `RamseyTuran.IsMinOrderExtremal.admitsWeightedPartition_of_eq_add_two`,
  `RamseyTuran.IsMinOrderExtremal.admitsWeightedPartition_of_s_eq_three`,
  `RamseyTuran.IsMinOrderExtremal.admitsWeightedPartition_of_s_eq_four`.
- **Positive cases of the BLS conjecture**: `RamseyTuran.blsWeightedConjecture_of_gt_cube`,
  `RamseyTuran.blsConjecture_of_gt_cube`, `RamseyTuran.blsWeightedConjecture_of_eq_add_two`,
  `RamseyTuran.blsConjecture_of_eq_add_two`, `RamseyTuran.blsWeightedConjecture_of_s_eq_three`,
  `RamseyTuran.blsConjecture_of_s_eq_three`, `RamseyTuran.blsWeightedConjecture_of_s_eq_four`,
  `RamseyTuran.blsConjecture_of_s_eq_four`.
- **Resolution of the BLS conjecture**: `RamseyTuran.blsWeightedConjecture_main`,
  `RamseyTuran.blsConjecture_main`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem `\ref{thm:reduction-to-R}` (lines 695–697):
  `RamseyTuran.ramseyTuranDensity_eq_weightedTuranDensity`.
- Theorem `\ref{main 1}` (lines 650–652): `RamseyTuran.exists_extremalFamily_admitsGraphPartition`.
- Section 4.2 lemmas (lines 1400–1406, 1411–1433, 1435–1646):
  `IsMinOrderExtremal.admitsWeightedPartition_of_eq_add_two`,
  `IsMinOrderExtremal.admitsWeightedPartition_of_s_eq_three`,
  `IsMinOrderExtremal.admitsWeightedPartition_of_s_eq_four`.
- Theorem `\ref{main 2}` (lines 644–646): `RamseyTuran.blsWeightedConjecture_main`,
  `RamseyTuran.blsConjecture_main`.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Papers.arxiv_2403_12919

namespace RamseyTuran

/-! ### 1. Equivalence of Ramsey–Turán and Weighted Turán Densities -/

/-- For all integers $2 \le s < t$, the generalized Ramsey–Turán density $\varrho_s(K_t)$ equals
the weighted Turán density $\pi_s(\mathcal{K}_t)$. -/
theorem ramseyTuranDensity_eq_weightedTuranDensity {s t : ℕ} (hs : 2 ≤ s) (hst : s < t) :
    ramseyTuranDensity s t = weightedTuranDensity s t :=
  le_antisymm (ramseyTuranDensity_le_weightedTuranDensity hs hst)
    (weightedTuranDensity_le_ramseyTuranDensity hs hst)

/-! ### 2. Weighted-to-Graph Extremal Family Bridge -/

section WeightedToGraphBridge

/-- Any balanced `Fin a`-indexed partition of `Fin b` satisfying `(A3)` has every part size equal
to `b / a` or `(b + a - 1) / a`. -/
private lemma part_card_eq_div_or_ceil_of_satisfiesA3 {a b : ℕ} {B : Fin a → Finset (Fin b)}
    (ha : 1 ≤ a) (hA3 : WeightedGraph.SatisfiesA3 B) (hsum : ∑ i : Fin a, (B i).card = b) :
    ∀ i : Fin a, (B i).card = b / a ∨ (B i).card = (b + a - 1) / a := by
  have hne : (Finset.univ : Finset (Fin a)).Nonempty := ⟨⟨0, ha⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin a ↦ (B i).card) hne
  set q := (B i₀).card
  have hrange : ∀ i : Fin a, (B i).card = q ∨ (B i).card = q + 1 := fun i ↦ by
    have h1 := hmin i (Finset.mem_univ i)
    have h2 := hA3 i i₀
    omega
  set S := Finset.univ.filter (fun i : Fin a ↦ (B i).card = q + 1)
  have hi₀_not : i₀ ∉ S := by simp [S, q]
  have hS_lt : S.card < a := by
    have hss : S ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun h ↦ hi₀_not (h ▸ Finset.mem_univ _)⟩
    simpa using Finset.card_lt_card hss
  have hsum_eq : b = a * q + S.card := by
    rw [← hsum]
    have hpt : ∀ i : Fin a, (B i).card = q + if i ∈ S then 1 else 0 := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]; exact (Finset.mem_filter.mp hi).2
      · simp only [hi, ↓reduceIte, add_zero]
        rcases hrange i with h | h
        · exact h
        · exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    calc ∑ i : Fin a, (B i).card
        = ∑ i : Fin a, (q + if i ∈ S then 1 else 0) := Finset.sum_congr rfl fun i _ ↦ hpt i
      _ = (∑ _i : Fin a, q) + ∑ i : Fin a, (if i ∈ S then 1 else 0) := Finset.sum_add_distrib
      _ = a * q + S.card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Finset.sum_ite_mem, Finset.univ_inter, mul_one]
  have hq_eq : b / a = q := by
    rw [hsum_eq, Nat.mul_add_div ha, Nat.div_eq_of_lt hS_lt, add_zero]
  intro i
  by_cases hS0 : S.card = 0
  · have hni : i ∉ S := by rw [Finset.card_eq_zero.mp hS0]; simp
    rcases hrange i with h | h
    · exact Or.inl (h.trans hq_eq.symm)
    · exfalso; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
  · have hrem : S.card - 1 < a := by omega
    have hceil_eq : b + a - 1 = a * (q + 1) + (S.card - 1) := by
      rw [hsum_eq, Nat.mul_add, mul_one]; omega
    have hceil : (b + a - 1) / a = q + 1 := by
      rw [hceil_eq, Nat.mul_add_div ha, Nat.div_eq_of_lt hrem, add_zero]
    rcases hrange i with h | h
    · exact Or.inl (h.trans hq_eq.symm)
    · exact Or.inr (h.trans hceil.symm)

/-- If every pair of parts between `S₁` and `S₂` has edge density `1` and all parts are nonempty,
then the edge density between the unions `S₁.biUnion V` and `S₂.biUnion V` is `1`. -/
private lemma edgeDensity_biUnion_eq_one {N b : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (V : Fin b → Finset (Fin N)) {S₁ S₂ : Finset (Fin b)}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hVne : ∀ u, (V u).Nonempty)
    (hadj : ∀ u ∈ S₁, ∀ v ∈ S₂, (G.edgeDensity (V u) (V v) : ℝ) = 1) :
    (G.edgeDensity (S₁.biUnion V) (S₂.biUnion V) : ℝ) = 1 := by
  let A := S₁.biUnion V
  let B := S₂.biUnion V
  have hAne : A.Nonempty := by
    rcases hS₁ with ⟨u, hu⟩
    rcases hVne u with ⟨x, hx⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨u, hu, hx⟩⟩
  have hBne : B.Nonempty := by
    rcases hS₂ with ⟨v, hv⟩
    rcases hVne v with ⟨y, hy⟩
    exact ⟨y, Finset.mem_biUnion.mpr ⟨v, hv, hy⟩⟩
  have hpair_adj : ∀ u ∈ S₁, ∀ v ∈ S₂, ∀ x ∈ V u, ∀ y ∈ V v, G.Adj x y := by
    intro u hu v hv x hx y hy
    have h1 : (G.edgeDensity (V u) (V v) : ℚ) = 1 := by exact_mod_cast hadj u hu v hv
    rw [SimpleGraph.edgeDensity_def] at h1
    have hden_ne : ((V u).card : ℚ) * ((V v).card : ℚ) ≠ 0 := by
      have hu0 : (V u).card ≠ 0 := (hVne u).card_pos.ne'
      have hv0 : (V v).card ≠ 0 := (hVne v).card_pos.ne'
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hu0) (Nat.cast_ne_zero.mpr hv0)
    have hcard_eq : (G.interedges (V u) (V v)).card = (V u ×ˢ V v).card := by
      have hq : ((G.interedges (V u) (V v)).card : ℚ) = ((V u).card : ℚ) * ((V v).card : ℚ) :=
        (div_eq_one_iff_eq hden_ne).mp h1
      rw [Finset.card_product]
      exact_mod_cast hq
    have hinter_eq : G.interedges (V u) (V v) = V u ×ˢ V v :=
      Finset.eq_of_subset_of_card_le
        (fun _ hp ↦ by
          rw [SimpleGraph.interedges_def, Finset.mem_filter] at hp
          exact hp.1)
        hcard_eq.ge
    have hmem : (x, y) ∈ G.interedges (V u) (V v) :=
      hinter_eq ▸ Finset.mem_product.mpr ⟨hx, hy⟩
    rw [SimpleGraph.interedges_def, Finset.mem_filter] at hmem
    exact hmem.2
  have hinter : G.interedges A B = A ×ˢ B := by
    ext ⟨x, y⟩
    rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun h ↦ h.1, fun ⟨hxA, hyB⟩ ↦ ⟨⟨hxA, hyB⟩, ?_⟩⟩
    rcases Finset.mem_biUnion.mp hxA with ⟨u, hu, hxu⟩
    rcases Finset.mem_biUnion.mp hyB with ⟨v, hv, hyv⟩
    exact hpair_adj u hu v hv x hxu y hyv
  have hden_ne : (A.card : ℚ) * (B.card : ℚ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hAne.card_pos.ne') (Nat.cast_ne_zero.mpr hBne.card_pos.ne')
  have hq : (G.edgeDensity A B : ℚ) = 1 := by
    rw [SimpleGraph.edgeDensity_def, hinter, Finset.card_product, Nat.cast_mul, div_self hden_ne]
  exact_mod_cast hq

/-- At precision level `k : ℕ` (with `η = 1 / (k + 1)`), for all sufficiently large `N` there exists
a `K_t`-free `N`-vertex graph approximating the weighted graph `R` with all error terms bounded by
multiples of `η`. -/
private lemma exists_graph_of_weightedGraph_at_level {s t b a : ℕ}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) (R : WeightedGraph (Fin b))
    (hpos : ∀ v : Fin b, 0 < R.vWeight v) (hfree : R.IsWeightedCliqueFree t)
    (hext : R.cliqueDensity s = weightedTuranDensity s t) (hA1 : R.SatisfiesA1)
    {B : Fin a → Finset (Fin b)} (hB : R.HasBlockPartition a B) (k : ℕ) :
    ∃ N₀ : ℕ, s + 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (V : Fin b → Finset (Fin N)),
        G.CliqueFree t ∧
        (∀ u v, u ≠ v → Disjoint (V u) (V v)) ∧
        Finset.univ.biUnion V = Finset.univ ∧
        (∀ u, (V u).Nonempty) ∧
        (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, (V u).card ≤ (V v).card + 1) ∧
        (G.indepNum : ℝ) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (N : ℝ) ∧
        (∀ u v, R.eWeight u v = 1 → (G.edgeDensity (V u) (V v) : ℝ) = 1) ∧
        (∀ u, (G.edgeDensity (V u) (V u) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          (G.edgeDensity (V u) (V v) : ℝ) ≤ 1 / 2 + 1 / ((k + 1 : ℕ) : ℝ)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          1 / 2 - 2 * (1 / ((k + 1 : ℕ) : ℝ)) ≤ (G.edgeDensity (V u) (V v) : ℝ)) ∧
        R.cliqueDensity s - (1 / ((k + 1 : ℕ) : ℝ)) ≤ graphCliqueDensity G s ∧
        graphCliqueDensity G s ≤ R.cliqueDensity s + 1 / ((k + 1 : ℕ) : ℝ) := by
  let η : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ', hδ', hUB'⟩ :=
    graphCliqueDensity_le_weightedTuranDensity_add (s := s) (t := t) (by omega) (by omega) hη
  let ε : ℝ := min (1 / (8 * Real.sqrt 2))
    (η / (6 * Real.sqrt 2 * ((s : ℝ) ^ 2 + (b : ℝ) ^ 2 + 1)))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < 1 / (4 * Real.sqrt 2) :=
    lt_of_le_of_lt (min_le_left _ _)
      (div_lt_div_of_pos_left one_pos (by positivity) (by
        have hsq2 : 0 < Real.sqrt 2 := by positivity
        linarith))
  let m : ℝ := min δ' (min (η / 2) (η / (6 * (b : ℝ) ^ 2 + 1)))
  have hm0 : 0 < m := lt_min hδ' (lt_min (by positivity) (by positivity))
  let L : ℝ := 4 * max 0 (Real.log (1 / m)) / ε + 1
  have hL0 : 0 < L := by positivity
  let h : ℕ := max 16 (Nat.ceil L ^ 2 + 1)
  have hh16 : 16 ≤ h := le_max_left _ _
  have hsqrt_gt : L < Real.sqrt (h : ℝ) := by
    have h1 : (Nat.ceil L : ℝ) ^ 2 < (h : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 16 _)
    have hsq : L ^ 2 ≤ (Nat.ceil L : ℝ) ^ 2 := pow_le_pow_left₀ hL0.le (Nat.le_ceil L) 2
    rw [Real.lt_sqrt hL0.le]; linarith
  let c : ℝ := Real.exp (-ε * Real.sqrt (h : ℝ) / 4)
  have hc_lt_m : c < m := by
    have hlog_lt : Real.log (1 / m) < ε * Real.sqrt (h : ℝ) / 4 := by
      have h2 := (div_lt_iff₀ hε0).mp
        (show 4 * max 0 (Real.log (1 / m)) / ε < Real.sqrt (h : ℝ) by linarith)
      linarith [le_max_right (0 : ℝ) (Real.log (1 / m))]
    calc c = Real.exp (-ε * Real.sqrt (h : ℝ) / 4) := rfl
      _ < Real.exp (-Real.log (1 / m)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (Real.exp (Real.log (1 / m)))⁻¹ := Real.exp_neg _
      _ = m := by rw [Real.exp_log (by positivity), inv_div, div_one]
  have hc_le_δ' : c ≤ δ' := hc_lt_m.le.trans (min_le_left _ _)
  have h2c_le_η : 2 * c ≤ η := by
    linarith [hc_lt_m.le.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hc_le_η : c ≤ η := by linarith [Real.exp_nonneg (-ε * Real.sqrt (h : ℝ) / 4)]
  have herr_le : 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε +
      (b : ℝ) ^ 2 * (2 * c + Real.sqrt 2 * ε) ≤ η := by
    have hε_bd : ε ≤ η / (6 * Real.sqrt 2 * ((s : ℝ) ^ 2 + (b : ℝ) ^ 2 + 1)) := min_le_right _ _
    have hdenom1 : (0 : ℝ) < 6 * Real.sqrt 2 * ((s : ℝ) ^ 2 + (b : ℝ) ^ 2 + 1) := by positivity
    have hε_mul : 6 * Real.sqrt 2 * ((s : ℝ) ^ 2 + (b : ℝ) ^ 2 + 1) * ε ≤ η :=
      (le_div_iff₀ hdenom1).mp hε_bd |>.trans_eq' (mul_comm _ _)
    have h1 : 2 * Real.sqrt 2 * (s : ℝ) ^ 2 * ε + (b : ℝ) ^ 2 * (Real.sqrt 2 * ε) ≤ 2 * η / 3 := by
      have hsq_nonneg : 0 ≤ Real.sqrt 2 * ε := by positivity
      nlinarith
    have hc_bd : c ≤ η / (6 * (b : ℝ) ^ 2 + 1) :=
      hc_lt_m.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hdenom2 : (0 : ℝ) < 6 * (b : ℝ) ^ 2 + 1 := by positivity
    have hc_mul : (6 * (b : ℝ) ^ 2 + 1) * c ≤ η :=
      (le_div_iff₀ hdenom2).mp hc_bd |>.trans_eq' (mul_comm _ _)
    have hc_nn : 0 ≤ c := Real.exp_nonneg _
    have h2 : (b : ℝ) ^ 2 * (2 * c) ≤ η / 3 := by nlinarith
    linarith
  have hev := exists_partitioned_graph_of_weightedGraph (a := a) (b := b) (s := s) (t := t)
    (h := h) (by omega) R hpos hfree hA1 hB hε0 hε_lt hh16 (η := η)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨max (s + 1) N₁, le_max_left _ _, fun N hN ↦ ?_⟩
  have hUB_N : ∀ (G' : SimpleGraph (Fin N)) [DecidableRel G'.Adj],
      G'.CliqueFree t → (G'.indepNum : ℝ) ≤ c * (N : ℝ) →
      graphCliqueDensity G' s ≤ R.cliqueDensity s + η := by
    intro G' _ hcf' hind'
    have hind_δ' : (G'.indepNum : ℝ) ≤ δ' * (Fintype.card (Fin N) : ℝ) := by
      simpa [Fintype.card_fin] using
        hind'.trans (mul_le_mul_of_nonneg_right hc_le_δ' (Nat.cast_nonneg _))
    have hle := hUB' G' hcf' hind_δ'
    linarith
  obtain ⟨G, dec, V, hcf, hdisj, huni, hVne, hequip, hind, h1, hself, hhalf_le, hcl_ge, hhalf_ge⟩ :=
    hN₁ N ((le_max_right _ _).trans hN) hUB_N
  refine ⟨G, dec, V, hcf, hdisj, huni, hVne, hequip, ?_, h1, ?_, ?_, ?_, ?_, ?_⟩
  · exact hind.trans (mul_le_mul_of_nonneg_right hc_le_η (Nat.cast_nonneg _))
  · intro u; exact (hself u).trans hc_le_η
  · intro u v huv; exact (hhalf_le u v huv).trans (by linarith)
  · intro u v huv; linarith [hhalf_ge u v huv]
  · linarith
  · exact hUB_N G hcf hind

/-- Strictly increasing threshold sequence dominating a given threshold sequence `N₀`. -/
private def diagThresh (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => N₀ 0
  | k + 1 => max (diagThresh N₀ k + 1) (N₀ (k + 1))

private lemma diagThresh_strictMono (N₀ : ℕ → ℕ) : StrictMono (diagThresh N₀) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (diagThresh N₀ k)) (le_max_left _ _)

private lemma le_diagThresh (N₀ : ℕ → ℕ) (k : ℕ) : N₀ k ≤ diagThresh N₀ k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

/-- Largest index `k ≤ n` with `M k ≤ n` (defaulting to `0` when `n < M 0`). -/
private def diagIndex (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  if h : M 0 ≤ n then
    ((Finset.range (n + 1)).filter (fun k ↦ M k ≤ n)).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), h⟩⟩
  else 0

private lemma diagThresh_diagIndex_le {M : ℕ → ℕ} {n : ℕ} (hn : M 0 ≤ n) :
    M (diagIndex M n) ≤ n := by
  have hmem := Finset.max'_mem ((Finset.range (n + 1)).filter (fun k ↦ M k ≤ n))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩⟩
  simp only [diagIndex, hn, ↓reduceDIte]
  exact (Finset.mem_filter.mp hmem).2

private lemma tendsto_diagIndex {M : ℕ → ℕ} (hM : StrictMono M) :
    Tendsto (diagIndex M) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  refine ⟨max (M 0) (M K), fun n hn ↦ ?_⟩
  have hn0 : M 0 ≤ n := (le_max_left _ _).trans hn
  have hnK : M K ≤ n := (le_max_right _ _).trans hn
  have hK_lt : K < n + 1 := Nat.lt_succ_of_le ((hM.id_le K).trans hnK)
  simp only [diagIndex, hn0, ↓reduceDIte]
  exact Finset.le_max' _ K (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hK_lt, hnK⟩)

end WeightedToGraphBridge

/-- **Weighted-to-graph extremal family bridge**: any $\mathcal{K}_t$-free weighted graph $R$
attaining $\pi_s(\mathcal{K}_t)$ and admitting a $(b, a)$-partition lifts to a sequence of
$n$-vertex graphs forming an extremal family for $\varrho_s(K_t)$ that admits a
$(b, a)$-partition. -/
theorem exists_extremalFamily_admitsGraphPartition_of_weightedGraph {s t b a : ℕ}
    (hs : 3 ≤ s) (hst : s + 2 ≤ t) (R : WeightedGraph (Fin b))
    (hfree : R.IsWeightedCliqueFree t) (hext : R.cliqueDensity s = weightedTuranDensity s t)
    (hpart : R.AdmitsWeightedPartition s b a) :
    ∃ (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
      IsExtremalFamily s t G ∧ AdmitsGraphPartition G b a := by
  rcases (WeightedGraph.admitsWeightedPartition_iff R s b a).mp hpart with
    ⟨_, _, ha1, hab, hA1, B, hB, hA3, _, _⟩
  have hpos : ∀ v : Fin b, 0 < R.vWeight v :=
    vWeight_pos_of_extremal_satisfiesA1 hs hst hfree hext hA1
  let bPart : Fin a → ℕ := fun i ↦ (B i).card
  have hbPart_sum : ∑ i : Fin a, bPart i = b := by
    simpa [bPart, Fintype.card_fin] using hB.sum_card_eq
  have hbPart_cases : ∀ i : Fin a, bPart i = b / a ∨ bPart i = (b + a - 1) / a :=
    part_card_eq_div_or_ceil_of_satisfiesA3 ha1 hA3 hbPart_sum
  have hlevel : ∀ k : ℕ, ∃ N₀ : ℕ, s + 1 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (V : Fin b → Finset (Fin N)),
        G.CliqueFree t ∧
        (∀ u v, u ≠ v → Disjoint (V u) (V v)) ∧
        Finset.univ.biUnion V = Finset.univ ∧
        (∀ u, (V u).Nonempty) ∧
        (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, (V u).card ≤ (V v).card + 1) ∧
        (G.indepNum : ℝ) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (N : ℝ) ∧
        (∀ u v, R.eWeight u v = 1 → (G.edgeDensity (V u) (V v) : ℝ) = 1) ∧
        (∀ u, (G.edgeDensity (V u) (V u) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          (G.edgeDensity (V u) (V v) : ℝ) ≤ 1 / 2 + 1 / ((k + 1 : ℕ) : ℝ)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          1 / 2 - 2 * (1 / ((k + 1 : ℕ) : ℝ)) ≤ (G.edgeDensity (V u) (V v) : ℝ)) ∧
        R.cliqueDensity s - (1 / ((k + 1 : ℕ) : ℝ)) ≤ graphCliqueDensity G s ∧
        graphCliqueDensity G s ≤ R.cliqueDensity s + 1 / ((k + 1 : ℕ) : ℝ) :=
    fun k ↦ exists_graph_of_weightedGraph_at_level hs hst R hpos hfree hext hA1 hB k
  let N₀ : ℕ → ℕ := fun k ↦ (hlevel k).choose
  have hN₀_ge : ∀ k, s + 1 ≤ N₀ k := fun k ↦ (hlevel k).choose_spec.1
  have hN₀_spec : ∀ k N, N₀ k ≤ N →
      ∃ (G : SimpleGraph (Fin N)) (_ : DecidableRel G.Adj) (V : Fin b → Finset (Fin N)),
        G.CliqueFree t ∧
        (∀ u v, u ≠ v → Disjoint (V u) (V v)) ∧
        Finset.univ.biUnion V = Finset.univ ∧
        (∀ u, (V u).Nonempty) ∧
        (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, (V u).card ≤ (V v).card + 1) ∧
        (G.indepNum : ℝ) ≤ (1 / ((k + 1 : ℕ) : ℝ)) * (N : ℝ) ∧
        (∀ u v, R.eWeight u v = 1 → (G.edgeDensity (V u) (V v) : ℝ) = 1) ∧
        (∀ u, (G.edgeDensity (V u) (V u) : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          (G.edgeDensity (V u) (V v) : ℝ) ≤ 1 / 2 + 1 / ((k + 1 : ℕ) : ℝ)) ∧
        (∀ u v, R.eWeight u v = 1 / 2 →
          1 / 2 - 2 * (1 / ((k + 1 : ℕ) : ℝ)) ≤ (G.edgeDensity (V u) (V v) : ℝ)) ∧
        R.cliqueDensity s - (1 / ((k + 1 : ℕ) : ℝ)) ≤ graphCliqueDensity G s ∧
        graphCliqueDensity G s ≤ R.cliqueDensity s + 1 / ((k + 1 : ℕ) : ℝ) :=
    fun k N hN ↦ (hlevel k).choose_spec.2 N hN
  let M : ℕ → ℕ := diagThresh N₀
  let kIdx : ℕ → ℕ := diagIndex M
  have hkIdx_N₀ : ∀ {n : ℕ}, M 0 ≤ n → N₀ (kIdx n) ≤ n := fun {n} hn ↦
    (le_diagThresh N₀ (kIdx n)).trans (diagThresh_diagIndex_le hn)
  have hkIdx_tendsto : Tendsto kIdx atTop atTop := tendsto_diagIndex (diagThresh_strictMono N₀)
  let choice : (n : ℕ) → M 0 ≤ n →
      Σ (G : SimpleGraph (Fin n)), DecidableRel G.Adj × (Fin b → Finset (Fin n)) :=
    fun n hn ↦
      let hw := hN₀_spec (kIdx n) n (hkIdx_N₀ hn)
      ⟨hw.choose, hw.choose_spec.choose, hw.choose_spec.choose_spec.choose⟩
  let G : (n : ℕ) → SimpleGraph (Fin n) := fun n ↦ if hn : M 0 ≤ n then (choice n hn).1 else ⊥
  let dec : ∀ n, DecidableRel (G n).Adj := fun n ↦ Classical.decRel (G n).Adj
  let V : (n : ℕ) → Fin b → Finset (Fin n) := fun n ↦
    if hn : M 0 ≤ n then (choice n hn).2.2 else fun _ ↦ ∅
  have hG_spec : ∀ n, M 0 ≤ n →
      (G n).CliqueFree t ∧
      (∀ u v, u ≠ v → Disjoint (V n u) (V n v)) ∧
      Finset.univ.biUnion (V n) = Finset.univ ∧
      (∀ u, (V n u).Nonempty) ∧
      (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, (V n u).card ≤ (V n v).card + 1) ∧
      ((G n).indepNum : ℝ) ≤ (1 / ((kIdx n + 1 : ℕ) : ℝ)) * (n : ℝ) ∧
      (∀ u v, R.eWeight u v = 1 → ((G n).edgeDensity (V n u) (V n v) : ℝ) = 1) ∧
      (∀ u, ((G n).edgeDensity (V n u) (V n u) : ℝ) ≤ 1 / ((kIdx n + 1 : ℕ) : ℝ)) ∧
      (∀ u v, R.eWeight u v = 1 / 2 →
        ((G n).edgeDensity (V n u) (V n v) : ℝ) ≤ 1 / 2 + 1 / ((kIdx n + 1 : ℕ) : ℝ)) ∧
      (∀ u v, R.eWeight u v = 1 / 2 →
        1 / 2 - 2 * (1 / ((kIdx n + 1 : ℕ) : ℝ)) ≤
          ((G n).edgeDensity (V n u) (V n v) : ℝ)) ∧
      R.cliqueDensity s - (1 / ((kIdx n + 1 : ℕ) : ℝ)) ≤ graphCliqueDensity (G n) s ∧
      graphCliqueDensity (G n) s ≤ R.cliqueDensity s + 1 / ((kIdx n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hw := hN₀_spec (kIdx n) n (hkIdx_N₀ hn)
    have hsp := hw.choose_spec.choose_spec.choose_spec
    have hG_eq : G n = hw.choose := by simp only [G, choice, hn, ↓reduceDIte]
    have hV_eq : V n = hw.choose_spec.choose_spec.choose := by
      simp only [V, choice, hn, ↓reduceDIte]
    have htransfer : ∀ {H : SimpleGraph (Fin n)} (d : DecidableRel H.Adj),
        G n = H →
        (H.CliqueFree t ∧
          (∀ u v, u ≠ v → Disjoint (hw.choose_spec.choose_spec.choose u)
            (hw.choose_spec.choose_spec.choose v)) ∧
          Finset.univ.biUnion hw.choose_spec.choose_spec.choose = Finset.univ ∧
          (∀ u, (hw.choose_spec.choose_spec.choose u).Nonempty) ∧
          (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i,
            (hw.choose_spec.choose_spec.choose u).card ≤
              (hw.choose_spec.choose_spec.choose v).card + 1) ∧
          (H.indepNum : ℝ) ≤ (1 / ((kIdx n + 1 : ℕ) : ℝ)) * (n : ℝ) ∧
          (∀ u v, R.eWeight u v = 1 →
            (@SimpleGraph.edgeDensity _ H d (hw.choose_spec.choose_spec.choose u)
              (hw.choose_spec.choose_spec.choose v) : ℝ) = 1) ∧
          (∀ u, (@SimpleGraph.edgeDensity _ H d (hw.choose_spec.choose_spec.choose u)
            (hw.choose_spec.choose_spec.choose u) : ℝ) ≤ 1 / ((kIdx n + 1 : ℕ) : ℝ)) ∧
          (∀ u v, R.eWeight u v = 1 / 2 →
            (@SimpleGraph.edgeDensity _ H d (hw.choose_spec.choose_spec.choose u)
              (hw.choose_spec.choose_spec.choose v) : ℝ) ≤ 1 / 2 + 1 / ((kIdx n + 1 : ℕ) : ℝ)) ∧
          (∀ u v, R.eWeight u v = 1 / 2 →
            1 / 2 - 2 * (1 / ((kIdx n + 1 : ℕ) : ℝ)) ≤
              (@SimpleGraph.edgeDensity _ H d (hw.choose_spec.choose_spec.choose u)
                (hw.choose_spec.choose_spec.choose v) : ℝ)) ∧
          R.cliqueDensity s - (1 / ((kIdx n + 1 : ℕ) : ℝ)) ≤ @graphCliqueDensity _ _ H d s ∧
          @graphCliqueDensity _ _ H d s ≤ R.cliqueDensity s + 1 / ((kIdx n + 1 : ℕ) : ℝ)) →
        (G n).CliqueFree t ∧
          (∀ u v, u ≠ v → Disjoint (V n u) (V n v)) ∧
          Finset.univ.biUnion (V n) = Finset.univ ∧
          (∀ u, (V n u).Nonempty) ∧
          (∀ i : Fin a, ∀ u ∈ B i, ∀ v ∈ B i, (V n u).card ≤ (V n v).card + 1) ∧
          ((G n).indepNum : ℝ) ≤ (1 / ((kIdx n + 1 : ℕ) : ℝ)) * (n : ℝ) ∧
          (∀ u v, R.eWeight u v = 1 → ((G n).edgeDensity (V n u) (V n v) : ℝ) = 1) ∧
          (∀ u, ((G n).edgeDensity (V n u) (V n u) : ℝ) ≤ 1 / ((kIdx n + 1 : ℕ) : ℝ)) ∧
          (∀ u v, R.eWeight u v = 1 / 2 →
            ((G n).edgeDensity (V n u) (V n v) : ℝ) ≤ 1 / 2 + 1 / ((kIdx n + 1 : ℕ) : ℝ)) ∧
          (∀ u v, R.eWeight u v = 1 / 2 →
            1 / 2 - 2 * (1 / ((kIdx n + 1 : ℕ) : ℝ)) ≤
              ((G n).edgeDensity (V n u) (V n v) : ℝ)) ∧
          R.cliqueDensity s - (1 / ((kIdx n + 1 : ℕ) : ℝ)) ≤ graphCliqueDensity (G n) s ∧
          graphCliqueDensity (G n) s ≤ R.cliqueDensity s + 1 / ((kIdx n + 1 : ℕ) : ℝ) := by
      rintro H d rfl hp
      rw [hV_eq]; cases Subsingleton.elim (dec n) d; exact hp
    exact htransfer hw.choose_spec.choose hG_eq hsp
  have hη_tendsto : Tendsto (fun n ↦ (1 : ℝ) / ((kIdx n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      ((tendsto_add_atTop_nat 1).comp hkIdx_tendsto)
  let e : (i : Fin a) → Fin (bPart i) ≃ B i := fun i ↦
    (Fintype.equivFinOfCardEq (Fintype.card_coe (B i))).symm
  let Vpart : (n : ℕ) → Fin a → Finset (Fin n) := fun n i ↦ (B i).biUnion (V n)
  let Vsub : (n : ℕ) → (i : Fin a) → Fin (bPart i) → Finset (Fin n) := fun n i j ↦ V n (e i j).1
  refine ⟨G, dec, ?_, ?_⟩
  · rw [isExtremalFamily_iff]
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (M 0)] with n hn
      exact (hG_spec n hn).1
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη_tendsto
        (Eventually.of_forall fun n ↦ by positivity) ?_
      filter_upwards [eventually_ge_atTop (max 1 (M 0))] with n hn
      have hn0 : M 0 ≤ n := (le_max_right _ _).trans hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
        ((le_max_left _ _).trans hn))
      exact (div_le_iff₀ hnpos).mpr (hG_spec n hn0).2.2.2.2.2.1
    · rw [ramseyTuranDensity_eq_weightedTuranDensity (by omega) (by omega), ← hext]
      have hlo_lim : Tendsto (fun n ↦ R.cliqueDensity s - (1 : ℝ) / ((kIdx n + 1 : ℕ) : ℝ))
          atTop (𝓝 (R.cliqueDensity s)) := by
        simpa using tendsto_const_nhds.sub hη_tendsto
      have hhi_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ s / (Nat.descFactorial n s : ℝ)) *
          (R.cliqueDensity s + (1 : ℝ) / ((kIdx n + 1 : ℕ) : ℝ)))
          atTop (𝓝 (R.cliqueDensity s)) := by
        simpa using (tendsto_pow_div_descFactorial s).mul (tendsto_const_nhds.add hη_tendsto)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop (M 0)] with n hn
        have hs_le : s ≤ Fintype.card (Fin n) := by
          simpa [Fintype.card_fin] using (Nat.le_succ s).trans ((hN₀_ge 0).trans hn)
        exact (hG_spec n hn).2.2.2.2.2.2.2.2.2.2.1.trans
          (graphCliqueDensity_le_chooseCliqueDensity (G n) hs_le)
      · filter_upwards [eventually_ge_atTop (M 0)] with n hn
        have hs_le : s ≤ Fintype.card (Fin n) := by
          simpa [Fintype.card_fin] using (Nat.le_succ s).trans ((hN₀_ge 0).trans hn)
        have hch := chooseCliqueDensity_eq_pow_div_descFactorial_mul_graphCliqueDensity
          (G n) hs_le
        simp only [Fintype.card_fin] at hch
        rw [hch]
        exact mul_le_mul_of_nonneg_left (hG_spec n hn).2.2.2.2.2.2.2.2.2.2.2 (by positivity)
  · rw [admitsGraphPartition_iff]
    refine ⟨ha1, hab, bPart, hbPart_cases, hbPart_sum, Vpart, Vsub, ?_, ?_, ?_, ?_⟩
    · filter_upwards [eventually_ge_atTop (M 0)] with n hn
      obtain ⟨_, hdisj, huni, _, hequip, _⟩ := hG_spec n hn
      refine ⟨?_, ?_, fun i ↦ ⟨?_, ?_, ?_⟩⟩
      · intro i j hij
        rw [Finset.disjoint_left]
        intro x hxi hxj
        rcases Finset.mem_biUnion.mp hxi with ⟨u, hu, hxu⟩
        rcases Finset.mem_biUnion.mp hxj with ⟨v, hv, hxv⟩
        have huv : u ≠ v := fun h ↦
          Finset.disjoint_left.mp (hB.2.1 i j hij) hu (h ▸ hv)
        exact Finset.disjoint_left.mp (hdisj u v huv) hxu hxv
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, Vpart]
        have hx : x ∈ Finset.univ.biUnion (V n) := huni ▸ Finset.mem_univ x
        rcases Finset.mem_biUnion.mp hx with ⟨u, _, hxu⟩
        rcases hB.2.2.1 u with ⟨i, hi⟩
        exact ⟨i, u, hi, hxu⟩
      · intro j k hjk
        have hene : (e i j).1 ≠ (e i k).1 := fun h ↦ hjk ((e i).injective (Subtype.ext h))
        exact hdisj _ _ hene
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Vsub, Vpart]
        constructor
        · rintro ⟨j, hxj⟩
          exact ⟨(e i j).1, (e i j).2, hxj⟩
        · rintro ⟨u, hu, hxu⟩
          obtain ⟨j, hj⟩ := (e i).surjective ⟨u, hu⟩
          exact ⟨j, by simpa [hj] using hxu⟩
      · intro j k
        exact hequip i (e i j).1 (e i j).2 (e i k).1 (e i k).2
    · intro i j hij
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (M 0)] with n hn
      obtain ⟨_, _, _, hVne, _, _, h1, _⟩ := hG_spec n hn
      symm
      exact edgeDensity_biUnion_eq_one (G n) (V n) (hB.1 i) (hB.1 j) hVne
        fun u hu v hv ↦ h1 u v (hB.2.2.2.2.2 i j hij u hu v hv)
    · intro i j
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη_tendsto
        (Eventually.of_forall fun n ↦ by exact_mod_cast (G n).edgeDensity_nonneg _ _) ?_
      filter_upwards [eventually_ge_atTop (M 0)] with n hn
      exact (hG_spec n hn).2.2.2.2.2.2.2.1 (e i j).1
    · intro i j k hjk
      have hene : (e i j).1 ≠ (e i k).1 := fun h ↦ hjk ((e i).injective (Subtype.ext h))
      have hew : R.eWeight (e i j).1 (e i k).1 = 1 / 2 :=
        hB.2.2.2.2.1 i (e i j).1 (e i j).2 (e i k).1 (e i k).2 hene
      have hlo : Tendsto (fun n ↦ (1 / 2 : ℝ) - 2 * (1 / ((kIdx n + 1 : ℕ) : ℝ)))
          atTop (𝓝 (1 / 2)) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hη_tendsto)
      have hhi : Tendsto (fun n ↦ (1 / 2 : ℝ) + 1 / ((kIdx n + 1 : ℕ) : ℝ))
          atTop (𝓝 (1 / 2)) := by
        simpa using tendsto_const_nhds.add hη_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop (M 0)] with n hn
        exact (hG_spec n hn).2.2.2.2.2.2.2.2.2.1 _ _ hew
      · filter_upwards [eventually_ge_atTop (M 0)] with n hn
        exact (hG_spec n hn).2.2.2.2.2.2.2.2.1 _ _ hew

/-- The weighted Balogh–Liu–Sharifzadeh conjecture implies the graph Balogh–Liu–Sharifzadeh
conjecture for all integers $3 \le s$ and $s + 2 \le t$. -/
theorem blsConjecture_of_blsWeightedConjecture {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t)
    (h : BLSWeightedConjecture s t) : BLSConjecture s t := by
  rw [blsWeightedConjecture_iff] at h
  rcases h with ⟨R, hfree, hpart, hext⟩
  exact exists_extremalFamily_admitsGraphPartition_of_weightedGraph hs hst R hfree hext hpart

/-! ### 3. Main Structure Theorem for Extremal Graph Sequences -/

/-- For all integers $t - 2 \ge s \ge 3$, there exists an extremal family of graphs for
$\varrho_s(K_t)$ admitting a $(b, a)$-partition with $1 \le a \le b$ and $a + b = t - 1$. -/
theorem exists_extremalFamily_admitsGraphPartition {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t) :
    ∃ (b a : ℕ) (G : (n : ℕ) → SimpleGraph (Fin n)) (_ : ∀ n, DecidableRel (G n).Adj),
      1 ≤ a ∧ a ≤ b ∧ a + b = t - 1 ∧ IsExtremalFamily s t G ∧ AdmitsGraphPartition G b a := by
  obtain ⟨⟨b, a, R, hfree, hext, hab, hpart⟩, _⟩ :=
    exists_extremal_weightedGraph_admitsWeightedPartition hs hst
  obtain ⟨G, dec, hGext, hGpart⟩ :=
    exists_extremalFamily_admitsGraphPartition_of_weightedGraph hs hst R hfree hext hpart
  have hba := (WeightedGraph.admitsWeightedPartition_iff R s b a).mp hpart
  exact ⟨b, a, G, dec, hba.2.2.1, hba.2.2.2.1, hab, hGext, hGpart⟩

/-! ### 4. Small-Parameter Lemmas and Positive Cases of the BLS Conjecture -/

section SmallAndPositiveCases

/-- For $s \ge 3$ and $t = s + 2$, every minimum-order extremal $\mathcal{K}_t$-free weighted graph
for $K_s$ has $b = s$ vertices and admits an $(s, 1)$-partition. -/
theorem IsMinOrderExtremal.admitsWeightedPartition_of_eq_add_two {s b : ℕ}
    {R : WeightedGraph (Fin b)} (hs : 3 ≤ s) (hmin : IsMinOrderExtremal R s (s + 2)) :
    b = s ∧ R.AdmitsWeightedPartition s s 1 := by
  obtain ⟨a, hab, hpart⟩ := hmin.admitsWeightedPartition hs (le_refl (s + 2))
  obtain ⟨_, hb, hpart'⟩ :=
    _root_.Papers.arxiv_2403_12919.RamseyTuran.admitsWeightedPartition_of_eq_add_two
      hs rfl hpart hab
  exact ⟨hb, hpart'⟩

/-- For $s = 3$ and $t \ge 6$, every minimum-order extremal $\mathcal{K}_t$-free weighted graph for
$K_3$ on $\mathrm{Fin}\,b$ satisfies $b = \max(3, \lfloor t / 2 \rfloor)$ and admits a
$(b, t - 1 - b)$-partition. -/
theorem IsMinOrderExtremal.admitsWeightedPartition_of_s_eq_three {t b : ℕ}
    {R : WeightedGraph (Fin b)} (ht : 6 ≤ t) (hmin : IsMinOrderExtremal R 3 t) :
    b = max 3 (t / 2) ∧ R.AdmitsWeightedPartition 3 b (t - 1 - b) := by
  obtain ⟨a, hab, hpart⟩ := hmin.admitsWeightedPartition (by omega) (by omega)
  obtain ⟨hb, ha⟩ := b_eq_max_of_s_eq_three ht R hmin hpart hab
  exact ⟨hb, ha ▸ hpart⟩

/-- For $s = 4$ and $t \ge 7$, every minimum-order extremal $\mathcal{K}_t$-free weighted graph for
$K_4$ on $\mathrm{Fin}\,b$ satisfies $b = \max(4, \lfloor t / 2 \rfloor)$ and admits a
$(b, t - 1 - b)$-partition. -/
theorem IsMinOrderExtremal.admitsWeightedPartition_of_s_eq_four {t b : ℕ}
    {R : WeightedGraph (Fin b)} (ht : 7 ≤ t) (hmin : IsMinOrderExtremal R 4 t) :
    b = max 4 (t / 2) ∧ R.AdmitsWeightedPartition 4 b (t - 1 - b) := by
  obtain ⟨a, hab, hpart⟩ := hmin.admitsWeightedPartition (by omega) (by omega)
  obtain ⟨hb, ha⟩ := b_eq_max_of_s_eq_four ht R hmin.1 hmin.2.1 hpart hab
  exact ⟨hb, ha ▸ hpart⟩

/-- Positive case $2t > s^2(s - 1) + 2s$ of the weighted BLS conjecture for $s \ge 3$ and
$s + 2 \le t$. -/
theorem blsWeightedConjecture_of_gt_cube {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t)
    (hlarge : s ^ 2 * (s - 1) + 2 * s < 2 * t) : BLSWeightedConjecture s t := by
  have h2s : 2 * s < t := by
    have hsm : 2 ≤ s - 1 := by omega
    have hs1 : 2 ≤ s * (s - 1) := by nlinarith
    have h4s : 4 * s ≤ s ^ 2 * (s - 1) + 2 * s := by nlinarith
    omega
  have hmax : max s (t / 2) = t / 2 := Nat.max_eq_right (by omega)
  rw [blsWeightedConjecture_iff, hmax]
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨⟨b, a, R, hfree, hext, hab, hpart⟩, _⟩ :=
      exists_extremal_weightedGraph_admitsWeightedPartition hs hst
    obtain ⟨hb, ha⟩ := even_extremal_part_card_eq hs hst ht hlarge R hpart hab hext
    subst hb
    exact ⟨R, hfree, ha ▸ hpart, hext⟩
  · set r : ℕ := t / 2
    have htr : t = 2 * r + 1 := by rcases ht with ⟨m, rfl⟩; dsimp [r]; omega
    have hr_pos : 0 < r := by omega
    have hsr : s ≤ r := by omega
    have hr_half : (t - 1) / 2 = r := by omega
    let K := completeBalancedWeightedGraph r hr_pos
    have hK_free : K.IsWeightedCliqueFree t :=
      htr ▸ isWeightedCliqueFree_completeBalancedWeightedGraph r hr_pos
    have hK_part : K.AdmitsWeightedPartition s r (t - 1 - r) := by
      simpa [show t - 1 - r = r by omega] using
        completeBalancedWeightedGraph_admitsWeightedPartition (by omega : 2 ≤ s) hsr
    obtain ⟨⟨b, a, R, _, hext, hab, hpart⟩, _⟩ :=
      exists_extremal_weightedGraph_admitsWeightedPartition hs hst
    have hodd := (odd_cliqueDensity_le_completeBalanced hs hst ht (by omega) R hpart hab).1
    have hK_eq : (completeBalancedWeightedGraph ((t - 1) / 2) (by omega)).cliqueDensity s =
        K.cliqueDensity s := by
      simp only [K, cliqueDensity_completeBalancedWeightedGraph, hr_half]
    have hK_ext : K.cliqueDensity s = weightedTuranDensity s t :=
      le_antisymm (cliqueDensity_le_weightedTuranDensity K hK_free)
        (by linarith [hodd, hK_eq, hext])
    exact ⟨K, hK_free, hK_part, hK_ext⟩

/-- Positive case $2t > s^2(s - 1) + 2s$ of the graph BLS conjecture for $s \ge 3$ and
$s + 2 \le t$. -/
theorem blsConjecture_of_gt_cube {s t : ℕ} (hs : 3 ≤ s) (hst : s + 2 ≤ t)
    (hlarge : s ^ 2 * (s - 1) + 2 * s < 2 * t) : BLSConjecture s t :=
  blsConjecture_of_blsWeightedConjecture hs hst (blsWeightedConjecture_of_gt_cube hs hst hlarge)

/-- Positive case $t = s + 2$ of the weighted BLS conjecture for $s \ge 3$. -/
theorem blsWeightedConjecture_of_eq_add_two {s : ℕ} (hs : 3 ≤ s) :
    BLSWeightedConjecture s (s + 2) := by
  obtain ⟨b, R, _, _, hmin⟩ := exists_minOrder_extremal_weightedGraph s (s + 2) (by omega)
  obtain ⟨hb, hpart⟩ := hmin.admitsWeightedPartition_of_eq_add_two hs
  rw [blsWeightedConjecture_iff, Nat.max_eq_left (by omega : (s + 2) / 2 ≤ s),
    show s + 2 - 1 - s = 1 by omega]
  subst hb
  exact ⟨R, hmin.1, hpart, hmin.2.1⟩

/-- Positive case $t = s + 2$ of the graph BLS conjecture for $s \ge 3$. -/
theorem blsConjecture_of_eq_add_two {s : ℕ} (hs : 3 ≤ s) : BLSConjecture s (s + 2) :=
  blsConjecture_of_blsWeightedConjecture hs (le_refl _) (blsWeightedConjecture_of_eq_add_two hs)

/-- Positive case $s = 3$, $t \ge 5$ of the weighted BLS conjecture. -/
theorem blsWeightedConjecture_of_s_eq_three {t : ℕ} (ht : 5 ≤ t) : BLSWeightedConjecture 3 t := by
  by_cases ht5 : t = 5
  · subst ht5; exact blsWeightedConjecture_of_eq_add_two (by omega)
  · obtain ⟨b, R, _, _, hmin⟩ := exists_minOrder_extremal_weightedGraph 3 t (by omega)
    obtain ⟨hb, hpart⟩ := hmin.admitsWeightedPartition_of_s_eq_three (by omega)
    rw [blsWeightedConjecture_iff]
    subst hb
    exact ⟨R, hmin.1, hpart, hmin.2.1⟩

/-- Positive case $s = 3$, $t \ge 5$ of the graph BLS conjecture. -/
theorem blsConjecture_of_s_eq_three {t : ℕ} (ht : 5 ≤ t) : BLSConjecture 3 t :=
  blsConjecture_of_blsWeightedConjecture (by omega) ht (blsWeightedConjecture_of_s_eq_three ht)

/-- Positive case $s = 4$, $t \ge 6$ of the weighted BLS conjecture. -/
theorem blsWeightedConjecture_of_s_eq_four {t : ℕ} (ht : 6 ≤ t) : BLSWeightedConjecture 4 t := by
  by_cases ht6 : t = 6
  · subst ht6; exact blsWeightedConjecture_of_eq_add_two (by omega)
  · obtain ⟨b, R, _, _, hmin⟩ := exists_minOrder_extremal_weightedGraph 4 t (by omega)
    obtain ⟨hb, hpart⟩ := hmin.admitsWeightedPartition_of_s_eq_four (by omega)
    rw [blsWeightedConjecture_iff]
    subst hb
    exact ⟨R, hmin.1, hpart, hmin.2.1⟩

/-- Positive case $s = 4$, $t \ge 6$ of the graph BLS conjecture. -/
theorem blsConjecture_of_s_eq_four {t : ℕ} (ht : 6 ≤ t) : BLSConjecture 4 t :=
  blsConjecture_of_blsWeightedConjecture (by omega) ht (blsWeightedConjecture_of_s_eq_four ht)

end SmallAndPositiveCases

/-! ### 5. Main Theorem on the Balogh–Liu–Sharifzadeh Conjecture -/

/-- **Resolution of the weighted BLS conjecture**: the conjecture fails for $2s \le t \le 2.08s$
whenever $s$ is sufficiently large, and holds for all $t - 2 \ge s \ge 3$ satisfying
$2t > s^2(s - 1) + 2s$, $t = s + 2$, $s = 3$, or $s = 4$. -/
theorem blsWeightedConjecture_main :
    (∃ s₀ : ℕ, ∀ s t : ℕ, s₀ ≤ s → 2 * s ≤ t → (t : ℝ) ≤ (2.08 : ℝ) * s →
      ¬ BLSWeightedConjecture s t) ∧
    (∀ s t : ℕ, 3 ≤ s → s + 2 ≤ t →
      (s ^ 2 * (s - 1) + 2 * s < 2 * t ∨ t = s + 2 ∨ s = 3 ∨ s = 4) →
      BLSWeightedConjecture s t) := by
  refine ⟨exists_not_blsWeightedConjecture_of_range, fun s t hs hst hcases ↦ ?_⟩
  rcases hcases with hlarge | rfl | rfl | rfl
  · exact blsWeightedConjecture_of_gt_cube hs hst hlarge
  · exact blsWeightedConjecture_of_eq_add_two hs
  · exact blsWeightedConjecture_of_s_eq_three hst
  · exact blsWeightedConjecture_of_s_eq_four hst

/-- **Resolution of the BLS conjecture**: the conjecture fails for $2s \le t \le 2.08s$ whenever
$s$ is sufficiently large, and holds for all $t - 2 \ge s \ge 3$ satisfying
$2t > s^2(s - 1) + 2s$, $t = s + 2$, $s = 3$, or $s = 4$. -/
theorem blsConjecture_main :
    (∃ s₀ : ℕ, ∀ s t : ℕ, s₀ ≤ s → 2 * s ≤ t → (t : ℝ) ≤ (2.08 : ℝ) * s →
      ¬ BLSConjecture s t) ∧
    (∀ s t : ℕ, 3 ≤ s → s + 2 ≤ t →
      (s ^ 2 * (s - 1) + 2 * s < 2 * t ∨ t = s + 2 ∨ s = 3 ∨ s = 4) →
      BLSConjecture s t) :=
  ⟨exists_not_blsConjecture_of_range, fun s t hs hst hcases ↦
    blsConjecture_of_blsWeightedConjecture hs hst (blsWeightedConjecture_main.2 s t hs hst hcases)⟩

end RamseyTuran

end Papers.arxiv_2403_12919
