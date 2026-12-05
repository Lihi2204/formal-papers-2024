module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.SemibipartiteHypergraphTuran
public import Papers.arxiv_2411_15579.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Critical-Point Upper Bound for Degenerate Hypergraph $p$-Norm Turán Problems

This module formalizes Section 5 of `arXiv:2411.15579`
(*Phase transition of degenerate Turán problems in $p$-norms* by Jun Gao, Xizhi Liu, Jie Ma, and
Oleg Pikhurko), proved under standard Lean axioms inside `namespace Papers.arxiv_2411_15579`.

## Main declarations

- `prop_divide_log_bound`: dyadic degree bucketing for `r`-partite `r`-uniform hypergraphs.
- `thm_r_graph_critical_point`: critical-point upper bound
  `ex_{p_*}(n, ℱ) = O(n ^ (p_* * (r - 1)) * log2 n)`.
- `counterexample_r_graph_critical_point_ge_r_sub_one`: $K_{1, 3}$ witness showing the tacit
  restriction $\alpha < r - 1$ in `\label{THM:r-graph-critical-point}` is necessary.

## Source correspondence

- `arXiv-version.tex`:
  - `\label{PROP:divide-log-bound}` (`lines 1185–1232`): `prop_divide_log_bound`.
  - `\label{THM:r-graph-critical-point}` (`lines 378–387`, `1236–1276`):
    `thm_r_graph_critical_point`, `counterexample_r_graph_critical_point_ge_r_sub_one`.

## Formalization notes

1. In `\label{THM:r-graph-critical-point}` (`arXiv-version.tex`, line 380), the hypothesis
   `\alpha \ge r - 2` omits the upper bound `\alpha < r - 1` required for $p_* > 0$; for
   $r = 2$ and $\mathcal{F} = \{K_{1, 3}\}$, every $\alpha \ge 1$ fails the stated $O$-bound
   (`counterexample_r_graph_critical_point_ge_r_sub_one`). See
   `Papers/arxiv_2411_15579/README.md#formalization-notes`.
- In the proof of `\label{PROP:divide-log-bound}` (`arXiv-version.tex`, line 1200), the top dyadic
  degree bucket `[2^{t-1}, 2^t]` is taken closed on the right (`t = ⌈log2 N⌉₊`) so vertices of
  maximum degree `d = N` when `N = 2^t` are covered.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter TauCeti

/-! ### Section 5: Critical-point upper bound -/

section CriticalPoint

private lemma sum_degree_eq_sum_card_inter {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    ∑ u ∈ U, H.degree u = ∑ e ∈ H.edges, #(e ∩ U) := by
  have h1 : ∀ u ∈ U, H.degree u = ∑ e ∈ H.edges, if u ∈ e then 1 else 0 := fun u _ ↦ by
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]

private lemma card_edges_partiteSubgraph_update {r : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph r V} {P : Fin r → Finset V}
    (hpart : ∀ e ∈ G.edges, ∀ i : Fin r, #(e ∩ P i) = 1) (i₀ : Fin r) {U : Finset V}
    (hUP : U ⊆ P i₀) :
    #(partiteSubgraph G (Function.update P i₀ U)).edges = ∑ u ∈ U, G.degree u := by
  have hfilt : (partiteSubgraph G (Function.update P i₀ U)).edges =
      G.edges.filter (fun e ↦ #(e ∩ U) = 1) := by
    ext e; simp only [mem_edges_partiteSubgraph_iff, mem_filter]
    refine ⟨fun ⟨he, hall⟩ ↦ ⟨he, by simpa using hall i₀⟩, fun ⟨he, hU1⟩ ↦ ⟨he, fun i ↦ ?_⟩⟩
    by_cases hi : i = i₀
    · subst hi; simpa using hU1
    · rw [Function.update_of_ne hi]; exact hpart e he i
  have hcap_le : ∀ e ∈ G.edges, #(e ∩ U) ≤ 1 := fun e he ↦
    (card_le_card (inter_subset_inter_left hUP)).trans_eq (hpart e he i₀)
  rw [hfilt, sum_degree_eq_sum_card_inter, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun e he ↦ ?_
  have hle := hcap_le e he
  rcases (by omega : #(e ∩ U) = 0 ∨ #(e ∩ U) = 1) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Dyadic degree bucketing for `r`-partite `r`-uniform hypergraphs: when each part `P i` has size
at least `2`, some nonempty subset `U ⊆ P i₀` satisfies the lower bound on incident edges between
`U` and the remaining `r - 1` parts in terms of the `p`-th degree moment on `P i₀` and `log2 N`. -/
theorem prop_divide_log_bound {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {V : Type*} [DecidableEq V] {G : UniformHypergraph r V}
    {P : Fin r → Finset V} (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint P)
    (hP2 : ∀ i : Fin r, 2 ≤ #(P i)) (hpart : ∀ e ∈ G.edges, ∀ i : Fin r, #(e ∩ P i) = 1)
    (i₀ : Fin r) :
    ∃ U : Finset V, U.Nonempty ∧ U ⊆ P i₀ ∧
      let N : ℕ := ∏ i ∈ univ.erase i₀, #(P i)
      ((#U : ℝ) ^ (1 - 1 / p) / 4) *
          ((∑ v ∈ P i₀, (G.degree v : ℝ) ^ p) / log2 (N : ℝ)) ^ (1 / p) ≤
        ((#U : ℝ) ^ (1 - 1 / p) / 2) *
          ((∑ v ∈ P i₀, (G.degree v : ℝ) ^ p) / (⌈log2 (N : ℝ)⌉₊ : ℝ)) ^ (1 / p) ∧
      ((#U : ℝ) ^ (1 - 1 / p) / 2) *
          ((∑ v ∈ P i₀, (G.degree v : ℝ) ^ p) / (⌈log2 (N : ℝ)⌉₊ : ℝ)) ^ (1 / p) ≤
        (#(partiteSubgraph G (Function.update P i₀ U)).edges : ℝ) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  let N : ℕ := ∏ i ∈ univ.erase i₀, #(P i)
  have hN2 : 2 ≤ N := by
    rcases exists_ne i₀ with ⟨j₀, hj₀⟩
    exact (hP2 j₀).trans (Finset.single_le_prod (fun i _ ↦ (by linarith [hP2 i] : 1 ≤ #(P i)))
      (mem_erase.mpr ⟨hj₀, mem_univ _⟩))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN_ge1 : 1 ≤ log2 (N : ℝ) := by
    rw [← log2_two, log2_def, log2_def]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (Nat.ofNat_le_cast.mpr hN2)
  have hlogN_pos : 0 < log2 (N : ℝ) := zero_lt_one.trans_le hlogN_ge1
  let t : ℕ := ⌈log2 (N : ℝ)⌉₊
  have ht_pos : 1 ≤ t := Nat.ceil_pos.mpr hlogN_pos
  have ht_le_2log : (t : ℝ) ≤ 2 * log2 (N : ℝ) := by
    have hlt := (Nat.ceil_lt_add_one hlogN_pos.le).le
    linarith
  have h2p_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
  have hceil_ge_log : ∀ m : ℝ, 0 ≤ m →
      (m ^ (1 - 1 / p) / 4) * ((∑ v ∈ P i₀, (G.degree v : ℝ) ^ p) / log2 (N : ℝ)) ^ (1 / p) ≤
        (m ^ (1 - 1 / p) / 2) * ((∑ v ∈ P i₀, (G.degree v : ℝ) ^ p) / (t : ℝ)) ^ (1 / p) := by
    intro m hm
    let S := ∑ v ∈ P i₀, (G.degree v : ℝ) ^ p
    have hS_nn : 0 ≤ S := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
    have hdiv_le : S / ((2 : ℝ) ^ p * log2 (N : ℝ)) ≤ S / (t : ℝ) := by
      rcases hS_nn.eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact div_le_div_of_nonneg_left hpos.le (Nat.cast_pos.mpr ht_pos)
          (ht_le_2log.trans (mul_le_mul_of_nonneg_right h2p_ge2 hlogN_pos.le))
    have hrpow := Real.rpow_le_rpow (div_nonneg hS_nn (by positivity)) hdiv_le
      (one_div_pos.mpr hp0).le
    have hlhs : (S / ((2 : ℝ) ^ p * log2 (N : ℝ))) ^ (1 / p) =
        (1 / 2 : ℝ) * (S / log2 (N : ℝ)) ^ (1 / p) := by
      rw [mul_comm ((2 : ℝ) ^ p), ← div_div, Real.div_rpow (div_nonneg hS_nn hlogN_pos.le)
        (by positivity), ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]
      ring
    rw [hlhs] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow
      (div_nonneg (Real.rpow_nonneg hm (1 - 1 / p)) (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  let S_tot : ℝ := ∑ v ∈ P i₀, (G.degree v : ℝ) ^ p
  by_cases hS0 : S_tot = 0
  · refine ⟨P i₀, card_pos.mp (by linarith [hP2 i₀]), Subset.rfl,
      hceil_ge_log _ (Nat.cast_nonneg _), ?_⟩
    dsimp only [S_tot] at hS0
    rw [hS0, zero_div, Real.zero_rpow (one_div_ne_zero hp0.ne'), mul_zero]
    exact Nat.cast_nonneg _
  · have hS_pos : 0 < S_tot := lt_of_le_of_ne
      (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p) (Ne.symm hS0)
    have hdeg_le_2t : ∀ v ∈ P i₀, G.degree v ≤ 2 ^ t := by
      intro v hv
      have hdeg_le_N : G.degree v ≤ N := by
        rw [UniformHypergraph.degree_def]
        let Choice := (i : ↥(univ.erase i₀)) → ↥(P i.1)
        have hcard_C : Fintype.card Choice = N := by
          rw [Fintype.card_pi]; simp only [Fintype.card_coe]; exact prod_coe_sort _ (fun i ↦ #(P i))
        rw [← hcard_C, ← card_univ]
        let φ : (e : Finset V) → e ∈ G.incEdges v → Choice := fun e he i ↦
          let hex := card_pos.mp (by
            rw [hpart e (UniformHypergraph.mem_incEdges_iff.mp he).1 i.1]; omega)
          ⟨hex.choose, (mem_inter.mp hex.choose_spec).2⟩
        let ψ : Finset V → Finset V := fun e ↦
          if he : e ∈ G.incEdges v then insert v ((univ : Finset ↥(univ.erase i₀)).image
            fun i ↦ (φ e he i).1) else ∅
        have hleft : ∀ e ∈ G.incEdges v, ψ e = e := by
          intro e he
          rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heG, hve⟩
          have hsub : e ⊆ ψ e := by
            intro x hxe
            have hcov_e : #(e ∩ univ.biUnion P) = r := by
              rw [inter_biUnion, card_biUnion (fun i _ j _ hne ↦
                (hdisj trivial trivial hne).mono inter_subset_right inter_subset_right)]
              simp [hpart e heG]
            have hEq_e : e ∩ univ.biUnion P = e := eq_of_subset_of_card_le inter_subset_left
              (by rw [hcov_e, G.edge_card e heG])
            rcases mem_biUnion.mp (mem_inter.mp (hEq_e.symm ▸ hxe)).2 with ⟨j, -, hxj⟩
            simp only [ψ, he, ↓reduceDIte]
            by_cases hj : j = i₀
            · subst hj
              rcases card_eq_one.mp (hpart e heG j) with ⟨z, hz⟩
              have hxz : x = z := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hxe, hxj⟩)
              have hvz : v = z := mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hve, hv⟩)
              exact mem_insert.mpr (Or.inl (hxz.trans hvz.symm))
            · refine mem_insert_of_mem (mem_image.mpr ⟨⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩,
                mem_univ _, ?_⟩)
              rcases card_eq_one.mp (hpart e heG j) with ⟨z, hz⟩
              have hchoose_mem : (φ e he ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩⟩).1 ∈ e ∩ P j := by
                dsimp only [φ]
                exact (card_pos.mp (by rw [hpart e heG j]; omega)).choose_spec
              exact (mem_singleton.mp (hz ▸ hchoose_mem)).trans
                (mem_singleton.mp (hz ▸ mem_inter.mpr ⟨hxe, hxj⟩)).symm
          have hpsi_sub : ψ e ⊆ e := by
            simp only [ψ, he, ↓reduceDIte]
            refine insert_subset hve ?_
            intro x hx
            rcases mem_image.mp hx with ⟨i, -, rfl⟩
            exact (mem_inter.mp (card_pos.mp (by rw [hpart e heG i.1]; omega)).choose_spec).1
          exact Subset.antisymm hpsi_sub hsub
        have hinj : ∀ e₁ (he₁ : e₁ ∈ G.incEdges v) e₂ (he₂ : e₂ ∈ G.incEdges v),
            φ e₁ he₁ = φ e₂ he₂ → e₁ = e₂ := by
          intro e₁ he₁ e₂ he₂ hEq
          rw [← hleft e₁ he₁, ← hleft e₂ he₂]
          simp only [ψ, he₁, he₂, ↓reduceDIte, hEq]
        let f_tot : Finset V → Choice := fun e ↦
          if he : e ∈ G.incEdges v then φ e he else fun i ↦
            ⟨(card_pos.mp (by linarith [hP2 i.1])).choose,
              (card_pos.mp (by linarith [hP2 i.1])).choose_spec⟩
        refine card_le_card_of_injOn f_tot (fun _ _ ↦ mem_univ _) fun e₁ he₁ e₂ he₂ hEq ↦ ?_
        have he₁' : e₁ ∈ G.incEdges v := he₁
        have he₂' : e₂ ∈ G.incEdges v := he₂
        simp only [f_tot, he₁', he₂', ↓reduceDIte] at hEq
        exact hinj e₁ he₁' e₂ he₂' hEq
      have hN_le_2t : (N : ℝ) ≤ (2 : ℝ) ^ (t : ℝ) := by
        have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (Nat.le_ceil (log2 (N : ℝ)))
        have h2log : (2 : ℝ) ^ log2 (N : ℝ) = (N : ℝ) := by
          rw [log2_def]; exact Real.rpow_logb (by norm_num) (by norm_num) hN_pos
        rwa [h2log] at hrpow
      rw [Real.rpow_natCast] at hN_le_2t
      exact hdeg_le_N.trans (by exact_mod_cast hN_le_2t)
    let B : ℕ → Finset V := fun k ↦ (P i₀).filter fun v ↦ 2 ^ k ≤ G.degree v ∧
      (if k + 1 < t then G.degree v < 2 ^ (k + 1) else G.degree v ≤ 2 ^ (k + 1))
    have hdisj_B : (range t : Set ℕ).PairwiseDisjoint B := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hk₁_lt : k₁ < t := mem_range.mp hk₁
      have hk₂_lt : k₂ < t := mem_range.mp hk₂
      wlog hlt : k₁ < k₂ generalizing k₁ k₂
      · exact (this hk₂ hk₁ hne.symm hk₂_lt hk₁_lt (by omega)).symm
      exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
        have h1 := (mem_filter.mp hv₁).2.2
        have hlt_t : k₁ + 1 < t := by omega
        simp only [hlt_t, ↓reduceIte] at h1
        have h2 := (mem_filter.mp hv₂).2.1
        have hpow : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    have hsum_buckets : S_tot ≤ ∑ k ∈ range t, ∑ v ∈ B k, (G.degree v : ℝ) ^ p := by
      have hsub_pos : (P i₀).filter (fun v ↦ 1 ≤ G.degree v) ⊆ (range t).biUnion B := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvP, hv1⟩
        let k₀ := min (Nat.log 2 (G.degree v)) (t - 1)
        refine mem_biUnion.mpr ⟨k₀, mem_range.mpr (by omega), mem_filter.mpr ⟨hvP, ?_, ?_⟩⟩
        · dsimp only [k₀]
          rcases le_total (Nat.log 2 (G.degree v)) (t - 1) with hle | hge
          · rw [min_eq_left hle]; exact Nat.pow_log_le_self 2 (by omega)
          · rw [min_eq_right hge]
            exact (Nat.pow_le_pow_right (by norm_num) hge).trans
              (Nat.pow_log_le_self 2 (by omega))
        · split_ifs with hklt
          · have hmin : k₀ = Nat.log 2 (G.degree v) := min_eq_left (by omega)
            rw [hmin]; exact Nat.lt_pow_succ_log_self (by norm_num) _
          · have hk_eq : k₀ + 1 = t := by omega
            rw [hk_eq]; exact hdeg_le_2t v hvP
      calc S_tot = ∑ v ∈ (P i₀).filter (fun v ↦ 1 ≤ G.degree v), (G.degree v : ℝ) ^ p := by
            dsimp only [S_tot]; symm; refine sum_subset (filter_subset _ _) fun v hvP hnot ↦ ?_
            have hd0 : G.degree v = 0 := by
              have : ¬ (1 ≤ G.degree v) := fun h1 ↦ hnot (mem_filter.mpr ⟨hvP, h1⟩); omega
            simp [hd0, hp0.ne']
        _ ≤ ∑ v ∈ (range t).biUnion B, (G.degree v : ℝ) ^ p :=
            sum_le_sum_of_subset_of_nonneg hsub_pos fun _ _ _ ↦
              Real.rpow_nonneg (Nat.cast_nonneg _) p
        _ = ∑ k ∈ range t, ∑ v ∈ B k, (G.degree v : ℝ) ^ p := sum_biUnion hdisj_B
    have hconst_sum : ∑ _k ∈ range t, (S_tot / (t : ℝ)) ≤
        ∑ k ∈ range t, ∑ v ∈ B k, (G.degree v : ℝ) ^ p := by
      rwa [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    rcases exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) hconst_sum with ⟨k, _, hk_ge⟩
    let U := B k
    have hU_sub : U ⊆ P i₀ := filter_subset _ _
    have hU_ne : U.Nonempty := by
      by_contra hne
      have h0 : B k = ∅ := not_nonempty_iff_eq_empty.mp hne
      rw [h0, sum_empty] at hk_ge
      linarith [div_pos hS_pos (Nat.cast_pos.mpr ht_pos)]
    let m : ℕ := #U
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
    have hBk_ub : ∑ v ∈ U, (G.degree v : ℝ) ^ p ≤ (m : ℝ) * ((2 : ℝ) ^ (k + 1)) ^ p := by
      refine (sum_le_sum fun v hv ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hp0.le).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
      have h2 := (mem_filter.mp hv).2.2
      split_ifs at h2 with hlt
      · exact_mod_cast h2.le
      · exact_mod_cast h2
    have h2k_ge : (1 / 2 : ℝ) * (S_tot / ((m : ℝ) * (t : ℝ))) ^ (1 / p) ≤ (2 : ℝ) ^ k := by
      have hdiv : S_tot / ((m : ℝ) * (t : ℝ)) ≤ ((2 : ℝ) ^ (k + 1)) ^ p := by
        rw [div_le_iff₀ (mul_pos hm_pos (Nat.cast_pos.mpr ht_pos))]
        have := (div_le_iff₀ (Nat.cast_pos.mpr ht_pos)).mp (hk_ge.trans hBk_ub)
        linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hdiv (one_div_pos.mpr hp0).le
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one, pow_succ,
        mul_comm ((2 : ℝ) ^ k) 2] at hrpow
      linarith
    have hedges_ge : (m : ℝ) * (2 : ℝ) ^ k ≤
        (#(partiteSubgraph G (Function.update P i₀ U)).edges : ℝ) := by
      rw [card_edges_partiteSubgraph_update hpart i₀ hU_sub, Nat.cast_sum]
      calc (m : ℝ) * (2 : ℝ) ^ k = ∑ _v ∈ U, ((2 : ℝ) ^ k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ U, (G.degree v : ℝ) := sum_le_sum fun v hv ↦ by
            exact_mod_cast (mem_filter.mp hv).2.1
    refine ⟨U, hU_ne, hU_sub, hceil_ge_log (m : ℝ) hm_pos.le, ?_⟩
    have hm_rpow : (m : ℝ) * ((S_tot / ((m : ℝ) * (t : ℝ))) ^ (1 / p)) =
        (m : ℝ) ^ (1 - 1 / p) * (S_tot / (t : ℝ)) ^ (1 / p) := by
      have hm_div : (m : ℝ) / (m : ℝ) ^ (1 / p) = (m : ℝ) ^ (1 - 1 / p) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
        exact (Real.rpow_sub hm_pos 1 (1 / p)).symm
      rw [mul_comm (m : ℝ) (t : ℝ), ← div_div,
        Real.div_rpow (div_nonneg hS_pos.le (Nat.cast_nonneg t)) hm_pos.le,
        mul_div_assoc', mul_comm (m : ℝ), mul_div_assoc, hm_div, mul_comm]
    calc ((m : ℝ) ^ (1 - 1 / p) / 2) * (S_tot / (t : ℝ)) ^ (1 / p)
        = (1 / 2 : ℝ) * ((m : ℝ) ^ (1 - 1 / p) * (S_tot / (t : ℝ)) ^ (1 / p)) := by ring
      _ = (m : ℝ) * ((1 / 2 : ℝ) * (S_tot / ((m : ℝ) * (t : ℝ))) ^ (1 / p)) := by
          rw [← hm_rpow]; ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left h2k_ge hm_pos.le
      _ ≤ (#(partiteSubgraph G (Function.update P i₀ U)).edges : ℝ) := hedges_ge

private lemma card_edges_le_semibipartiteTuranNumber_of_finset {r : ℕ}
    {V : Type*} [Fintype V] [DecidableEq V] {U W : Finset V}
    {ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    {S : UniformHypergraph r V} (hsb : S.IsSemibipartite U W) (hfree : S.IsFree ℱ) :
    #S.edges ≤ UniformHypergraph.semibipartiteTuranNumber r #U #W ℱ := by
  classical
  rcases UniformHypergraph.isSemibipartite_iff.mp hsb with ⟨hdisj, hunion, hcap⟩
  have hmemW : ∀ x : V, x ∉ U → x ∈ W := fun x hx ↦
    (mem_union.mp (hunion ▸ mem_univ x)).resolve_left hx
  let eU : ↥U ≃ Fin #U := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let eW : ↥W ≃ Fin #W := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  let φ : V ≃ Fin #U ⊕ Fin #W :=
    { toFun := fun x ↦ if hx : x ∈ U then Sum.inl (eU ⟨x, hx⟩) else Sum.inr (eW ⟨x, hmemW x hx⟩)
      invFun := Sum.elim (fun a ↦ (eU.symm a).1) (fun b ↦ (eW.symm b).1)
      left_inv := fun x ↦ by dsimp only; split_ifs with hx <;> simp
      right_inv := fun s ↦ by
        cases s with
        | inl a => simp [(eU.symm a).2]
        | inr b =>
          have hnot : (eW.symm b).1 ∉ U := Finset.disjoint_right.mp hdisj (eW.symm b).2
          simp [hnot] }
  let S' := S.mapEquiv φ
  have hS'_free : S'.IsFree ℱ := by
    rw [UniformHypergraph.isFree_iff] at hfree ⊢
    intro F hF hemb
    rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    exact hfree F hF ((S.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hf).embeds
  have hS'_sb : S'.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) := by
    rw [UniformHypergraph.isSemibipartite_inl_inr_iff]
    intro e he
    have heS := UniformHypergraph.mem_mapEquiv_edges_iff.mp he
    rw [← hcap _ heS]
    refine card_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ ?_)
      (fun _ _ _ _ h ↦ φ.symm.injective h) (fun x hx ↦ ?_)
    · rcases mem_inter.mp hy with ⟨hye, hyinl⟩
      rcases mem_image.mp hyinl with ⟨a, _, rfl⟩
      exact mem_inter.mpr ⟨mem_map_of_mem _ hye, (eU.symm a).2⟩
    · rcases mem_inter.mp hx with ⟨hxe, hxU⟩
      rcases mem_map.mp hxe with ⟨y, hye, hxy⟩
      have hφx : φ x = y := by rw [← hxy]; exact φ.apply_symm_apply y
      refine ⟨y, mem_inter.mpr ⟨hye, ?_⟩, hxy⟩
      rw [← hφx]; simp [φ, hxU]
  exact (S.isoMapEquiv φ).card_edges_eq.trans_le
    (UniformHypergraph.card_edges_le_semibipartiteTuranNumber hS'_sb hS'_free)

/-- Critical-point `p`-norm Turán upper bound: for `2 ≤ r`, `r - 2 ≤ α < r - 1`,
`ex(n, ℱ) = O(n ^ (1 + α))`, and `p_* := 1 / (r - 1 - α)`,
`ex_{p_*}(n, ℱ) = O(n ^ (p_* * (r - 1)) * log2 n)`. -/
theorem thm_r_graph_critical_point {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα_lo : (r : ℝ) - 2 ≤ α) (hα_hi : α < (r : ℝ) - 1)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α)) :
    let p_star : ℝ := 1 / ((r : ℝ) - 1 - α)
    (fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber r ℱ n p_star) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (p_star * ((r - 1 : ℕ) : ℝ)) * log2 (n : ℝ) := by
  intro p_star
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  have : Nonempty (Fin r) := inferInstance
  have hgap_pos : 0 < (r : ℝ) - 1 - α := sub_pos.mpr hα_hi
  have hp_ge1 : 1 ≤ p_star := (one_le_div hgap_pos).mpr (by linarith)
  have hp_pos : 0 < p_star := zero_lt_one.trans_le hp_ge1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases prop_hypergraph_kst_zaran_b_all hr hO with ⟨C_ℱ, hC_pos, hKST_all⟩
  let C_main : ℝ :=
    (8 * C_ℱ) ^ p_star * ((r : ℝ) ^ r / (r.factorial : ℝ)) ^ p_star * (r : ℝ) * ((r - 1 : ℕ) : ℝ)
  have hC_main_pos : 0 < C_main := by
    have : 0 < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    positivity
  refine Asymptotics.isBigO_iff.mpr ⟨C_main, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * r + 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < log2 (n : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hlogn_pos.le)]
  by_cases hne_free : {G : UniformHypergraph r (Fin n) | G.IsFree ℱ}.Nonempty
  · rw [UniformHypergraph.pNormTuranNumber_def]
    refine csSup_le (hne_free.image _) ?_
    rintro _ ⟨G, hGfree, rfl⟩
    rcases prop_r_partite_subgp_p_norm_sharp hr hp_ge1
      (by rw [Fintype.card_fin]; omega) G with ⟨P, hPbal, hH_ge⟩
    let H := partiteSubgraph G P
    rcases isBalancedPartition_iff.mp hPbal with ⟨hdisj, hcov, hdiff⟩
    have hsum_n : ∑ j : Fin r, #(P j) = n := by
      rw [← card_biUnion (fun a _ b _ hab ↦ hdisj trivial trivial hab), hcov, card_univ,
        Fintype.card_fin]
    have hP2 : ∀ i : Fin r, 2 ≤ #(P i) := by
      intro i; by_contra! hlt
      have hle2 : ∀ j : Fin r, #(P j) ≤ 2 := fun j ↦ by have := hdiff j i; omega
      have hsum_le : ∑ j : Fin r, #(P j) ≤ 2 * r :=
        (sum_le_sum fun j _ ↦ hle2 j).trans_eq (by rw [sum_const, card_fin, smul_eq_mul, mul_comm])
      omega
    have hH_sum : H.degreePower p_star = ∑ i : Fin r, ∑ v ∈ P i, (H.degree v : ℝ) ^ p_star := by
      rw [UniformHypergraph.degreePower_def, ← hcov,
        sum_biUnion (fun a _ b _ hab ↦ hdisj trivial trivial hab)]
    have hconst_i : ∑ _i : Fin r, (H.degreePower p_star / (r : ℝ)) ≤
        ∑ i : Fin r, ∑ v ∈ P i, (H.degree v : ℝ) ^ p_star := by
      rw [sum_const, card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr_pos.ne', hH_sum]
    rcases exists_le_of_sum_le (univ_nonempty (α := Fin r)) hconst_i with ⟨i₀, -, hi₀_ge⟩
    have hH_part : ∀ e ∈ H.edges, ∀ i : Fin r, #(e ∩ P i) = 1 :=
      fun e he ↦ (mem_edges_partiteSubgraph_iff.mp he).2
    rcases prop_divide_log_bound hr hp_ge1 hdisj hP2 hH_part i₀ with ⟨U, hUne, hUP, hceil, hdiv_U⟩
    let H_U := partiteSubgraph H (Function.update P i₀ U)
    let N_prod : ℕ := ∏ i ∈ univ.erase i₀, #(P i)
    have hN2 : 2 ≤ N_prod := by
      rcases exists_ne i₀ with ⟨j₀, hj₀⟩
      exact (hP2 j₀).trans (Finset.single_le_prod (fun i _ ↦ (by linarith [hP2 i] : 1 ≤ #(P i)))
        (mem_erase.mpr ⟨hj₀, mem_univ _⟩))
    have hlogN_pos : 0 < log2 (N_prod : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < N_prod))
    have hHU_lo : ((#U : ℝ) ^ (1 - 1 / p_star) / 4) *
        ((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ)) ^ (1 / p_star) ≤
        (#H_U.edges : ℝ) := hceil.trans hdiv_U
    have hN_le_nr : (N_prod : ℝ) ≤ (n : ℝ) ^ (r - 1) := by
      have hnat : N_prod ≤ n ^ (r - 1) :=
        (Finset.prod_le_prod fun i _ ↦
          (card_le_univ (P i)).trans_eq (Fintype.card_fin n)).trans_eq
          (by rw [prod_const, card_erase_of_mem (mem_univ i₀), card_fin])
      exact_mod_cast hnat
    have hlogN_le : log2 (N_prod : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * log2 (n : ℝ) := by
      have hN_pos : (0 : ℝ) < (N_prod : ℝ) := Nat.cast_pos.mpr (by omega)
      calc log2 (N_prod : ℝ) ≤ log2 ((n : ℝ) ^ (r - 1)) := by
            rw [log2_def, log2_def]; exact Real.logb_le_logb_of_le (by norm_num) hN_pos hN_le_nr
        _ = ((r - 1 : ℕ) : ℝ) * log2 (n : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) (r - 1), log2_rpow hn_pos]
    have hPi0_le : 2 * #(P i₀) ≤ n + 1 := by
      have hsum_er_add : ∑ j ∈ univ.erase i₀, #(P j) + #(P i₀) = n :=
        (sum_erase_add _ _ (mem_univ i₀)).trans hsum_n
      have hsum_er : ∑ j ∈ univ.erase i₀, (#(P j) + 1) = (n - #(P i₀)) + (r - 1) := by
        rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ i₀), card_fin, smul_eq_mul,
          mul_one]
        omega
      have hmul_le : (r - 1) * #(P i₀) ≤ (n - #(P i₀)) + (r - 1) := by
        calc (r - 1) * #(P i₀) = ∑ _j ∈ univ.erase i₀, #(P i₀) := by
              rw [sum_const, card_erase_of_mem (mem_univ i₀), card_fin, smul_eq_mul]
          _ ≤ ∑ j ∈ univ.erase i₀, (#(P j) + 1) := sum_le_sum fun j _ ↦ hdiff i₀ j
          _ = _ := hsum_er
      rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | hr3
      · omega
      · have hP2_i0 := hP2 i₀
        have heq1 : (r - 1) * (#(P i₀) - 1) + (r - 1) = (r - 1) * #(P i₀) := by
          conv_lhs => arg 2; rw [← Nat.mul_one (r - 1)]
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hle_mul : 2 * (#(P i₀) - 1) ≤ (r - 1) * (#(P i₀) - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    have hnonneg_base : 0 ≤ ((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) /
        log2 (N_prod : ℝ)) ^ (1 / p_star) :=
      Real.rpow_nonneg (div_nonneg
        (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p_star) hlogN_pos.le) _
    have hex_U' : ∃ U' : Finset (Fin n), U'.Nonempty ∧ U' ⊆ U ∧ 2 * #U' ≤ n ∧
        ((#U' : ℝ) ^ (1 - 1 / p_star) / 8) *
            ((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ)) ^ (1 / p_star) ≤
          (#(partiteSubgraph H (Function.update P i₀ U')).edges : ℝ) := by
      by_cases hU_half : 2 * #U ≤ n
      · refine ⟨U, hUne, Subset.rfl, hU_half, ?_⟩
        have hle2 : ((#U : ℝ) ^ (1 - 1 / p_star) / 8) ≤ ((#U : ℝ) ^ (1 - 1 / p_star) / 4) := by
          have : 0 ≤ (#U : ℝ) ^ (1 - 1 / p_star) := Real.rpow_nonneg (Nat.cast_nonneg _) _
          linarith
        exact (mul_le_mul_of_nonneg_right hle2 hnonneg_base).trans hHU_lo
      · have hU_ge2 : 2 ≤ #U := by omega
        rcases Set.exists_min_image (U : Set (Fin n)) H.degree U.finite_toSet hUne with
          ⟨u₀, hu₀_mem, hu₀_min⟩
        have hu₀U : u₀ ∈ U := hu₀_mem
        let U' := U.erase u₀
        have hU'_card : #U' = #U - 1 := card_erase_of_mem hu₀U
        have hU'_ne : U'.Nonempty := card_pos.mp (by omega)
        have hU'_sub : U' ⊆ U := erase_subset u₀ U
        have h2U'_le : 2 * #U' ≤ n := by have := card_le_card hUP; omega
        have h2sum : #H_U.edges ≤ 2 * #(partiteSubgraph H (Function.update P i₀ U')).edges := by
          rw [show #H_U.edges = ∑ u ∈ U, H.degree u from
              card_edges_partiteSubgraph_update hH_part i₀ hUP,
            card_edges_partiteSubgraph_update hH_part i₀ (hU'_sub.trans hUP)]
          have hmin_sum : #U * H.degree u₀ ≤ ∑ u ∈ U, H.degree u := by
            calc #U * H.degree u₀ = ∑ _u ∈ U, H.degree u₀ := by rw [sum_const, smul_eq_mul]
              _ ≤ ∑ u ∈ U, H.degree u := sum_le_sum fun u hu ↦ hu₀_min u hu
          have hsplit : ∑ u ∈ U, H.degree u = ∑ u ∈ U', H.degree u + H.degree u₀ :=
            (sum_erase_add U H.degree hu₀U).symm
          have hmul2 : 2 * H.degree u₀ ≤ #U * H.degree u₀ := Nat.mul_le_mul_right _ hU_ge2
          omega
        refine ⟨U', hU'_ne, hU'_sub, h2U'_le, ?_⟩
        have hm'_le : (#U' : ℝ) ^ (1 - 1 / p_star) ≤ (#U : ℝ) ^ (1 - 1 / p_star) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hU'_sub))
            (sub_nonneg.mpr ((div_le_one hp_pos).mpr hp_ge1))
        have hdiv8 : ((#U' : ℝ) ^ (1 - 1 / p_star) / 8) *
              ((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ)) ^ (1 / p_star) ≤
            (#H_U.edges : ℝ) / 2 := by
          have h1 := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hm'_le (by norm_num : (0 : ℝ) ≤ 8)) hnonneg_base
          have hhalf := div_le_div_of_nonneg_right hHU_lo (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have h2cast : (#H_U.edges : ℝ) ≤
            2 * (#(partiteSubgraph H (Function.update P i₀ U')).edges : ℝ) := by
          exact_mod_cast h2sum
        linarith
    rcases hex_U' with ⟨U', hU'ne, _, h2U'_le, hU'_lo⟩
    let S := partiteSubgraph H (Function.update P i₀ U')
    let W := univ \ U'
    have hS_sb : S.IsSemibipartite U' W := UniformHypergraph.isSemibipartite_iff.mpr
      ⟨disjoint_sdiff_self_right, union_sdiff_of_subset (subset_univ U'),
        fun e he ↦ by simpa using (mem_edges_partiteSubgraph_iff.mp he).2 i₀⟩
    have hS_free : S.IsFree ℱ := hGfree.mono_edges
      ((edges_partiteSubgraph_subset _ _).trans (edges_partiteSubgraph_subset _ _))
    have hm'_pos_nat : 1 ≤ #U' := hU'ne.card_pos
    have hm'_le_W : #U' ≤ #W := by
      rw [card_sdiff_of_subset (subset_univ U'), card_univ, Fintype.card_fin]; omega
    have hW_le_n : #W ≤ n := (card_le_univ W).trans_eq (Fintype.card_fin n)
    have hS_ub : (#S.edges : ℝ) ≤
        C_ℱ * (#U' : ℝ) ^ (1 - 1 / p_star) * (n : ℝ) ^ (r - 1) := by
      have h1 : (#S.edges : ℝ) ≤
          C_ℱ * (#U' : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) * (#W : ℝ) ^ (r - 1) :=
        (Nat.cast_le.mpr (card_edges_le_semibipartiteTuranNumber_of_finset hS_sb hS_free)).trans
          (hKST_all #U' #W hm'_pos_nat hm'_le_W)
      have hexp_eq : 1 + α - ((r - 1 : ℕ) : ℝ) = 1 - 1 / p_star := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        dsimp only [p_star]; rw [one_div_one_div]; ring
      rw [hexp_eq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hW_le_n) (r - 1))
        (mul_nonneg hC_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    have hm'_rpow_pos : 0 < (#U' : ℝ) ^ (1 - 1 / p_star) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm'_pos_nat) _
    have hcancel_m :
        ((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ)) ^ (1 / p_star) ≤
          8 * C_ℱ * (n : ℝ) ^ (r - 1) := by
      have hcomb := hU'_lo.trans hS_ub
      have hrew : ((#U' : ℝ) ^ (1 - 1 / p_star) / 8) *
          ((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ)) ^ (1 / p_star) =
          (#U' : ℝ) ^ (1 - 1 / p_star) *
            (((∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ)) ^ (1 / p_star) / 8) := by
        ring
      have hrhs : C_ℱ * (#U' : ℝ) ^ (1 - 1 / p_star) * (n : ℝ) ^ (r - 1) =
          (#U' : ℝ) ^ (1 - 1 / p_star) * (C_ℱ * (n : ℝ) ^ (r - 1)) := by ring
      rw [hrew, hrhs] at hcomb
      have hle := le_of_mul_le_mul_left hcomb hm'_rpow_pos
      linarith
    have hsum_Pi0_le : ∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star ≤
        (8 * C_ℱ) ^ p_star * ((r - 1 : ℕ) : ℝ) *
          (n : ℝ) ^ (p_star * ((r - 1 : ℕ) : ℝ)) * log2 (n : ℝ) := by
      have hnn_div : 0 ≤ (∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) / log2 (N_prod : ℝ) :=
        div_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p_star) hlogN_pos.le
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn_div _) hcancel_m hp_pos.le
      rw [← Real.rpow_mul hnn_div, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) (r - 1),
        ← Real.rpow_mul hn_pos.le, mul_comm ((r - 1 : ℕ) : ℝ) p_star] at hrpow
      have hmul_log := (div_le_iff₀ hlogN_pos).mp hrpow
      exact hmul_log.trans ((mul_le_mul_of_nonneg_left hlogN_le (by positivity)).trans_eq (by ring))
    have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    have hrr_pos : (0 : ℝ) < (r : ℝ) ^ r := pow_pos hr_pos r
    have hratio_pos : 0 < ((r.factorial : ℝ) / (r : ℝ) ^ r) ^ p_star :=
      Real.rpow_pos_of_pos (div_pos hfac_pos hrr_pos) p_star
    have hG_div : G.degreePower p_star ≤
        ((r : ℝ) ^ r / (r.factorial : ℝ)) ^ p_star * (r : ℝ) *
          (∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star) := by
      have hH_le_r : H.degreePower p_star ≤ (r : ℝ) * ∑ v ∈ P i₀, (H.degree v : ℝ) ^ p_star := by
        have := (div_le_iff₀' hr_pos).mp hi₀_ge; linarith
      have h1 := hH_ge.trans hH_le_r
      have hinv : (((r.factorial : ℝ) / (r : ℝ) ^ r) ^ p_star)⁻¹ =
          ((r : ℝ) ^ r / (r.factorial : ℝ)) ^ p_star := by
        rw [← Real.inv_rpow (div_nonneg hfac_pos.le hrr_pos.le), inv_div]
      have h2 := (le_inv_mul_iff₀ hratio_pos).mpr h1
      rwa [hinv, ← mul_assoc] at h2
    exact hG_div.trans ((mul_le_mul_of_nonneg_left hsum_Pi0_le (by positivity)).trans_eq
      (by dsimp only [C_main]; ring))
  · rw [Set.not_nonempty_iff_eq_empty] at hne_free
    rw [UniformHypergraph.pNormTuranNumber_def, hne_free, Set.image_empty, Real.sSup_empty]
    positivity

/-- Witness showing that the tacit restriction `α < r - 1` in `\label{THM:r-graph-critical-point}`
(`arXiv-version.tex`, line 380) cannot be omitted: for `r = 2` and `F = K_{1, 3}`
(`starLikeHypergraph 2 4 1`), `ℱ = singletonFamily F` is Turán-degenerate with
`ex(n, ℱ) ≤ n = O(n ^ (1 + α))` for every `α ≥ 1`, yet `C_n` (`n ≥ 3`) is `2`-regular and
`ℱ`-free, yielding `n * 2 ^ p_* ≤ ex_{p_*}(n, ℱ)` for `p_* := 1 / (2 - 1 - α) ≤ 0` and
refuting `ex_{p_*}(n, ℱ) = O(n ^ (p_* * (2 - 1)) * log2 n)` (for both `α = 1`, where `p_* = 0`,
and `α > 1`, where `p_* < 0`). -/
theorem counterexample_r_graph_critical_point_ge_r_sub_one :
    let F : UniformHypergraph 2 (Fin 4) := UniformHypergraph.starLikeHypergraph 2 4 1
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := UniformHypergraph.singletonFamily F
    UniformHypergraph.IsTuranDegenerate 2 ℱ ∧
      (∀ n : ℕ, UniformHypergraph.turanNumber 2 ℱ n ≤ n) ∧
      ∀ α : ℝ, (2 : ℝ) - 1 ≤ α →
        (fun n : ℕ ↦ (UniformHypergraph.turanNumber 2 ℱ n : ℝ)) =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (1 + α)) ∧
        let p_star : ℝ := 1 / ((2 : ℝ) - 1 - α)
        (∀ n : ℕ, 3 ≤ n →
          (n : ℝ) * (2 : ℝ) ^ p_star ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n p_star) ∧
        ¬ ((fun n : ℕ ↦ UniformHypergraph.pNormTuranNumber 2 ℱ n p_star) =O[Filter.atTop]
            fun n : ℕ ↦ (n : ℝ) ^ (p_star * ((2 - 1 : ℕ) : ℝ)) * log2 (n : ℝ)) := by
  classical
  intro F ℱ
  have hFpart : F.IsPartite := by
    rw [UniformHypergraph.isPartite_iff]
    refine ⟨fun v ↦ if v.val < 1 then 0 else 1, fun e he ⦃u⦄ hue ⦃v⦄ hve hcol ↦ ?_⟩
    rcases UniformHypergraph.mem_edges_starLikeHypergraph_iff.mp he with ⟨hec, heA⟩
    by_cases hu : u.val < 1 <;> by_cases hv : v.val < 1
    · exact card_le_one.mp heA.le u (mem_inter.mpr ⟨hue, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
        v (mem_inter.mpr ⟨hve, mem_filter.mpr ⟨mem_univ _, hv⟩⟩)
    · simp only [hu, hv, ↓reduceIte] at hcol; exact absurd hcol (by decide)
    · simp only [hu, hv, ↓reduceIte] at hcol; exact absurd hcol (by decide)
    · rcases card_eq_one.mp heA with ⟨w, hw⟩
      rcases mem_inter.mp (hw ▸ mem_singleton_self w) with ⟨hw_mem, hwA⟩
      have hwlt : w.val < 1 := (mem_filter.mp hwA).2
      exact card_le_one.mp (by rw [card_erase_of_mem hw_mem, hec] : #(e.erase w) ≤ 1)
        u (mem_erase.mpr ⟨fun hEq ↦ hu (hEq ▸ hwlt), hue⟩)
        v (mem_erase.mpr ⟨fun hEq ↦ hv (hEq ▸ hwlt), hve⟩)
  have hdeg : UniformHypergraph.IsTuranDegenerate 2 ℱ :=
    (UniformHypergraph.isTuranDegenerate_singletonFamily_iff (by omega)).mpr hFpart
  have hdeg_le_two_of_free : ∀ {n : ℕ} {H : UniformHypergraph 2 (Fin n)},
      ¬ F.Embeds H → ∀ v : Fin n, H.degree v ≤ 2 := by
    intro n H hfree v
    by_contra! hgt
    let N : Finset (Fin n) := univ.filter fun w ↦ ({v, w} : Finset (Fin n)) ∈ H.edges
    have hv_notN : v ∉ N := fun hv ↦ by
      have := H.edge_card ({v, v} : Finset (Fin n)) (mem_filter.mp hv).2
      simp at this
    have hN_card : #N = H.degree v := by
      rw [UniformHypergraph.degree_def]
      refine card_bij (fun w _ ↦ ({v, w} : Finset (Fin n)))
        (fun w hw ↦ UniformHypergraph.mem_incEdges_iff.mpr
          ⟨(mem_filter.mp hw).2, mem_insert_self v _⟩)
        (fun w₁ _ w₂ _ hEq ↦ ?_) fun e he ↦ ?_
      · have hw₁_ne : w₁ ≠ v := fun h ↦ hv_notN (h ▸ (by assumption))
        have hmem : w₁ ∈ ({v, w₂} : Finset (Fin n)) :=
          hEq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hmem with rfl | h1
        · exact False.elim (hw₁_ne rfl)
        · exact mem_singleton.mp h1
      · rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hve⟩
        rcases card_eq_one.mp (by rw [card_erase_of_mem hve, H.edge_card e heH] :
            #(e.erase v) = 1) with ⟨w, hw⟩
        have hw_mem : w ∈ e.erase v := hw ▸ mem_singleton_self w
        have he_eq : e = {v, w} := (eq_of_subset_of_card_le
          (insert_subset hve (singleton_subset_iff.mpr (mem_erase.mp hw_mem).2))
          (by rw [H.edge_card e heH, card_pair (mem_erase.mp hw_mem).1.symm])).symm
        exact ⟨w, mem_filter.mpr ⟨mem_univ w, he_eq ▸ heH⟩, he_eq.symm⟩
    have hc_le : Fintype.card {x : Fin 4 // x ≠ 0} ≤ Fintype.card ↥N := by
      have : Fintype.card {x : Fin 4 // x ≠ 0} = 3 := by decide
      rw [this, Fintype.card_coe, hN_card]; omega
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc_le
    let f : Fin 4 → Fin n := fun x ↦ if hx : x = 0 then v else (g ⟨x, hx⟩).1
    refine hfree (UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
      ⟨fun x y hxy ↦ ?_, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
    · by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp only [f, hx, hy, ↓reduceDIte] at hxy
      · exact hx.trans hy.symm
      · exact False.elim (hv_notN (hxy ▸ (g ⟨y, hy⟩).2))
      · exact False.elim (hv_notN (hxy.symm ▸ (g ⟨x, hx⟩).2))
      · exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
    · rcases UniformHypergraph.mem_edges_starLikeHypergraph_iff.mp he with ⟨hec, heA⟩
      have h0e : (0 : Fin 4) ∈ e := by
        rcases card_eq_one.mp heA with ⟨w, hw⟩
        have hw_mem : w ∈ e ∩ univ.filter fun z : Fin 4 ↦ z.val < 1 :=
          hw ▸ mem_singleton_self w
        have hw0 : w = 0 := Fin.ext (by have := (mem_filter.mp (mem_inter.mp hw_mem).2).2; omega)
        exact hw0 ▸ (mem_inter.mp hw_mem).1
      rcases card_eq_one.mp (by rw [card_erase_of_mem h0e, hec] : #(e.erase 0) = 1) with ⟨y, hy⟩
      have hy_mem : y ∈ e.erase 0 := hy ▸ mem_singleton_self y
      have hy0 : y ≠ 0 := (mem_erase.mp hy_mem).1
      have he_eq : e = {0, y} := (eq_of_subset_of_card_le
        (insert_subset h0e (singleton_subset_iff.mpr (mem_erase.mp hy_mem).2))
        (by rw [hec, card_pair hy0.symm])).symm
      rw [he_eq, image_insert, image_singleton]
      simp only [f, ↓reduceDIte, hy0]
      exact (mem_filter.mp (g ⟨y, hy0⟩).2).2
  have hex_le : ∀ n : ℕ, UniformHypergraph.turanNumber 2 ℱ n ≤ n := by
    intro n
    rw [UniformHypergraph.turanNumber_def]
    refine Finset.sup_le fun H hH ↦ ?_
    have hHfree := UniformHypergraph.mem_freeHypergraphs_iff.mp hH
    have hnotF : ¬ F.Embeds H := fun hemb ↦ (UniformHypergraph.isFree_iff.mp hHfree) ⟨4, F⟩
      (by
        dsimp only [ℱ]
        rw [UniformHypergraph.singletonFamily_def]
        exact ⟨rfl, UniformHypergraph.isIso_iff.mpr ⟨UniformHypergraph.Iso.refl F⟩⟩)
      hemb
    have hsum : 2 * #H.edges ≤ 2 * n := by
      rw [← H.sum_degree_eq_mul_card_edges]
      exact (sum_le_sum fun v _ ↦ hdeg_le_two_of_free hnotF v).trans_eq (by simp [mul_comm])
    omega
  refine ⟨hdeg, hex_le, fun α hα ↦ ?_⟩
  have hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber 2 ℱ n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + α)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn1
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
    have hn_le : (UniformHypergraph.turanNumber 2 ℱ n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hex_le n
    have hrpow : (n : ℝ) ≤ (n : ℝ) ^ (1 + α) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith)
    exact hn_le.trans hrpow
  let p_star : ℝ := 1 / ((2 : ℝ) - 1 - α)
  have hlow : ∀ n : ℕ, 3 ≤ n →
      (n : ℝ) * (2 : ℝ) ^ p_star ≤ UniformHypergraph.pNormTuranNumber 2 ℱ n p_star := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    let C := SimpleGraph.cycleGraph (k + 3)
    have hnotF : ¬ F.Embeds C.toUniformHypergraph := by
      intro hemb
      rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hf_inj, hf_hom⟩
      have hadj : ∀ j : Fin 4, j ≠ 0 → C.Adj (f 0) (f j) := fun j hj ↦ by
        have hej : ({0, j} : Finset (Fin 4)) ∈ F.edges := by
          refine UniformHypergraph.mem_edges_starLikeHypergraph_iff.mpr ⟨card_pair hj.symm, ?_⟩
          have hj_not : j ∉ (univ.filter fun x : Fin 4 ↦ x.val < 1) := by
            simp only [mem_filter, mem_univ, true_and]
            intro hlt; exact hj (Fin.ext (by omega))
          have h0_mem : (0 : Fin 4) ∈ (univ.filter fun x : Fin 4 ↦ x.val < 1) := by simp
          have hinter :
              ({0, j} : Finset (Fin 4)) ∩ (univ.filter fun x : Fin 4 ↦ x.val < 1) = {0} := by
            ext x; simp only [mem_inter, mem_insert, mem_singleton]
            exact ⟨fun ⟨hx, hxA⟩ ↦ hx.elim id fun hxj ↦ False.elim (hj_not (hxj ▸ hxA)),
              fun hEq ↦ ⟨Or.inl hEq, hEq ▸ h0_mem⟩⟩
          rw [hinter, card_singleton]
        have himg := hf_hom.image_mem hej
        rw [image_insert, image_singleton] at himg
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mp himg
      have hsub : ({f 1, f 2, f 3} : Finset (Fin (k + 3))) ⊆ C.neighborFinset (f 0) := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;>
          exact (C.mem_neighborFinset _ _).mpr (hadj _ (by decide))
      have hcard3 : 3 ≤ C.degree (f 0) := by
        rw [← C.card_neighborFinset_eq_degree]
        have h12 : f 1 ≠ f 2 := hf_inj.ne (by decide)
        have h13 : f 1 ≠ f 3 := hf_inj.ne (by decide)
        have h23 : f 2 ≠ f 3 := hf_inj.ne (by decide)
        have hc3 : #({f 1, f 2, f 3} : Finset (Fin (k + 3))) = 3 := by
          rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
        exact hc3.symm.trans_le (card_le_card hsub)
      have hcdeg : C.degree (f 0) = 2 := SimpleGraph.cycleGraph_degree_three_le
      omega
    have hfree : C.toUniformHypergraph.IsFree ℱ :=
      UniformHypergraph.isFree_singletonFamily_iff.mpr hnotF
    have hpow : C.toUniformHypergraph.degreePower p_star =
        ((k + 3 : ℕ) : ℝ) * (2 : ℝ) ^ p_star := by
      rw [SimpleGraph.toUniformHypergraph_degreePower_eq, SimpleGraph.degreePower_def]
      calc ∑ v : Fin (k + 3), (C.degree v : ℝ) ^ p_star
          = ∑ _v : Fin (k + 3), (2 : ℝ) ^ p_star := by
            refine sum_congr rfl fun v _ ↦ ?_
            rw [SimpleGraph.cycleGraph_degree_three_le, Nat.cast_ofNat]
        _ = ((k + 3 : ℕ) : ℝ) * (2 : ℝ) ^ p_star := by rw [sum_const, card_fin, nsmul_eq_mul]
    exact hpow.symm.trans_le (UniformHypergraph.degreePower_le_pNormTuranNumber hfree p_star)
  refine ⟨hO, hlow, fun hbad ↦ ?_⟩
  rcases Asymptotics.isBigO_iff.mp hbad with ⟨C, hC⟩
  rw [eventually_atTop] at hC
  rcases hC with ⟨N₀, hN₀⟩
  have hp_nonpos : p_star ≤ 0 := by
    dsimp only [p_star]
    exact div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
  have h1p_pos : 0 < 1 - p_star := by linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ p_star := Real.rpow_pos_of_pos (by norm_num) _
  let K : ℝ := (|C| + 1) / ((2 : ℝ) ^ p_star * Real.log 2)
  have hlo := (isLittleO_log_rpow_atTop h1p_pos).bound (by positivity : 0 < (K + 1)⁻¹)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hlo
  let n : ℕ := max 3 (max N₀ (max 1 ⌈R⌉₊))
  have hn3 : 3 ≤ n := le_max_left _ _
  have hnN₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hn1 : 1 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hnR : R ≤ (n : ℝ) := (Nat.le_ceil R).trans
    (by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hbound := hN₀ n hnN₀
  have hge := hlow n hn3
  have hlogn_nn : 0 ≤ log2 (n : ℝ) := log2_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hlogn_nn)] at hbound
  change UniformHypergraph.pNormTuranNumber 2 ℱ n p_star ≤
      C * ((n : ℝ) ^ (p_star * ((2 - 1 : ℕ) : ℝ)) * log2 (n : ℝ)) at hbound
  have hC_pos : 0 ≤ C := by
    have := mul_nonneg (by positivity : 0 ≤ (n : ℝ)) h2_pos.le
    have hprod_pos : 0 < (n : ℝ) ^ (p_star * ((2 - 1 : ℕ) : ℝ)) * log2 (n : ℝ) := by
      have hlog_pos : 0 < log2 (n : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    nlinarith [hge.trans hbound]
  have hsub : (n : ℝ) ^ (p_star * ((2 - 1 : ℕ) : ℝ)) = (n : ℝ) ^ p_star := by simp
  rw [hsub] at hbound
  have hmul_log : (n : ℝ) ^ (1 - p_star) * (2 : ℝ) ^ p_star ≤ C * log2 (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right (hge.trans hbound)
      (Real.rpow_pos_of_pos hn_pos p_star).le
    have h1 : (n : ℝ) * (2 : ℝ) ^ p_star / (n : ℝ) ^ p_star =
        (n : ℝ) ^ (1 - p_star) * (2 : ℝ) ^ p_star := by
      conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [mul_div_right_comm, ← Real.rpow_sub hn_pos]
    have h2 : C * ((n : ℝ) ^ p_star * log2 (n : ℝ)) / (n : ℝ) ^ p_star = C * log2 (n : ℝ) := by
      field_simp [(Real.rpow_pos_of_pos hn_pos p_star).ne']
    linarith
  have hRn := hR (n : ℝ) hnR
  have h1le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - p_star) :=
    Real.one_le_rpow (by exact_mod_cast hn1) h1p_pos.le
  have hnorm_log : ‖Real.log (n : ℝ)‖ = Real.log (n : ℝ) :=
    Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn1))
  have hnorm_np : ‖(n : ℝ) ^ (1 - p_star)‖ = (n : ℝ) ^ (1 - p_star) :=
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)
  rw [hnorm_log, hnorm_np] at hRn
  have hlog_lt : C * log2 (n : ℝ) < (n : ℝ) ^ (1 - p_star) * (2 : ℝ) ^ p_star := by
    have hlog_eq : C * log2 (n : ℝ) = (C / Real.log 2) * Real.log (n : ℝ) := by
      rw [log2_def, Real.logb]; ring
    have hK_pos : 0 < K + 1 := by
      have : 0 ≤ K :=
        div_nonneg (by positivity) (mul_nonneg h2_pos.le (Real.log_pos (by norm_num)).le)
      linarith
    have hCK : C / Real.log 2 < (K + 1) * (2 : ℝ) ^ p_star := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hC_le_abs : C ≤ |C| := le_abs_self C
      have hK_eq : K * (2 : ℝ) ^ p_star = (|C| + 1) / Real.log 2 := by
        dsimp only [K]; field_simp [h2_pos.ne', hlog2_pos.ne']
      have hC1 : C / Real.log 2 < (|C| + 1) / Real.log 2 :=
        div_lt_div_of_pos_right (by linarith) hlog2_pos
      have : K * (2 : ℝ) ^ p_star < (K + 1) * (2 : ℝ) ^ p_star := by nlinarith
      linarith
    have hlog_bound : Real.log (n : ℝ) ≤ (K + 1)⁻¹ * (n : ℝ) ^ (1 - p_star) := hRn
    have hpos_rpow : 0 < (n : ℝ) ^ (1 - p_star) := Real.rpow_pos_of_pos hn_pos _
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    calc C * log2 (n : ℝ) = (C / Real.log 2) * Real.log (n : ℝ) := hlog_eq
      _ ≤ (C / Real.log 2) * ((K + 1)⁻¹ * (n : ℝ) ^ (1 - p_star)) :=
          mul_le_mul_of_nonneg_left hlog_bound (div_nonneg hC_pos (Real.log_pos (by norm_num)).le)
      _ < ((K + 1) * (2 : ℝ) ^ p_star) * ((K + 1)⁻¹ * (n : ℝ) ^ (1 - p_star)) := by
          have : 0 < (K + 1)⁻¹ * (n : ℝ) ^ (1 - p_star) := mul_pos (inv_pos.mpr hK_pos) hpos_rpow
          exact mul_lt_mul_of_pos_right hCK this
      _ = (n : ℝ) ^ (1 - p_star) * (2 : ℝ) ^ p_star := by field_simp [hK_pos.ne']
  linarith

end CriticalPoint

end Papers.arxiv_2411_15579
