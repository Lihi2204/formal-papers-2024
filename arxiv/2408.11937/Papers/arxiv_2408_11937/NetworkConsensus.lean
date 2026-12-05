/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Aravind, Debasish Chatterjee, Ashish
   Cherukuri, "Distributed alternating gradient descent for convex semi-infinite programs over a
   network", arXiv:2408.11937, https://arxiv.org/abs/2408.11937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11937.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Network Transition Matrix Convergence for Time-Varying Directed Graphs

Formalization of the time-varying network properties (`S1_Pre_Network.tex`) and geometric
convergence of the network transition matrix (`\label{lem:graph_flow}` in `S3_Lemmas.tex`) for
`arXiv:2408.11937` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.11937».TimeVaryingNetwork.transitionMatrix_mem_doublyStochastic`,
  `Papers.«arxiv-2408.11937».TimeVaryingNetwork.transitionMatrix_mul_split`: double stochasticity
  and multiplicative splitting of `φ(t, s)`.
- `Papers.«arxiv-2408.11937».doublyStochastic_sum_sq_sub_mulVec`,
  `Papers.«arxiv-2408.11937».doublyStochastic_centered_sum_sq_sub`: quadratic Lyapunov identity for
  doubly stochastic consensus steps.
- `Papers.«arxiv-2408.11937».block_variance_contraction_uncond`,
  `Papers.«arxiv-2408.11937».block_variance_contraction_small`: one-block (`T`-step) variance
  contraction under `(G1)`–`(G3)` and positive self-loops.
- `Papers.«arxiv-2408.11937».lemma_graph_flow_uncond`,
  `Papers.«arxiv-2408.11937».lemma_graph_flow_exact`: entrywise geometric convergence of `φ(t, s)`
  to `(1 / V) 1 1ᵀ`.
- `Papers.«arxiv-2408.11937».counterexample_graph_flow_no_self_loops`: periodic two-node
  permutation network demonstrating that positive self-loops are essential.
-/

@[expose] public section

open Set BigOperators Matrix

namespace Papers.arxiv_2408_11937

/-! ### 1. Transition matrix double stochasticity and splitting -/

namespace TimeVaryingNetwork

/-- Under `(G1)`, every network transition matrix `φ(t, s)` is doubly stochastic. -/
theorem transitionMatrix_mem_doublyStochastic {V : ℕ} (net : TimeVaryingNetwork V)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (t s : ℕ) :
    net.transitionMatrix t s ∈ doublyStochastic ℝ (Fin V) := by
  induction t with
  | zero =>
    rw [transitionMatrix_zero]
    exact one_mem _
  | succ m ih =>
    by_cases hlt : m + 1 < s
    · rw [transitionMatrix_of_lt net hlt]
      exact one_mem _
    · by_cases heq : m + 1 = s
      · subst heq
        rw [transitionMatrix_self net (by omega)]
        exact hG1 (m + 1) (by omega)
      · have hsm : s ≤ m := by omega
        rw [transitionMatrix_succ net hsm]
        exact mul_mem (hG1 (m + 1) (by omega)) ih

/-- Multiplicative splitting `φ(t, s) = φ(t, r + 1) * φ(r, s)` for `s ≤ r < t`. -/
theorem transitionMatrix_mul_split {V : ℕ} (net : TimeVaryingNetwork V) {t r s : ℕ}
    (hsr : s ≤ r) (hrt : r < t) :
    net.transitionMatrix t s = net.transitionMatrix t (r + 1) * net.transitionMatrix r s := by
  induction t with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrt) with rfl | hrm
    · rw [transitionMatrix_succ net hsr, transitionMatrix_self net (by omega)]
    · have hsm : s ≤ m := by omega
      have hr1m : r + 1 ≤ m := by omega
      rw [transitionMatrix_succ net hsm, transitionMatrix_succ net hr1m, ih hrm, Matrix.mul_assoc]

/-- Every entry of `φ(t, s)` is nonnegative under `(G1)`. -/
theorem transitionMatrix_nonneg {V : ℕ} (net : TimeVaryingNetwork V)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (t s : ℕ) (i j : Fin V) :
    0 ≤ net.transitionMatrix t s i j :=
  nonneg_of_mem_doublyStochastic (net.transitionMatrix_mem_doublyStochastic hG1 t s)

/-- Every entry of `φ(t, s)` is at most `1` under `(G1)`. -/
theorem transitionMatrix_le_one {V : ℕ} (net : TimeVaryingNetwork V)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (t s : ℕ) (i j : Fin V) :
    net.transitionMatrix t s i j ≤ 1 :=
  le_one_of_mem_doublyStochastic (net.transitionMatrix_mem_doublyStochastic hG1 t s)

/-- Each row sum of `φ(t, s)` equals `1` under `(G1)`. -/
theorem transitionMatrix_row_sum {V : ℕ} (net : TimeVaryingNetwork V)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (t s : ℕ) (i : Fin V) :
    ∑ j : Fin V, net.transitionMatrix t s i j = 1 :=
  sum_row_of_mem_doublyStochastic (net.transitionMatrix_mem_doublyStochastic hG1 t s) i

/-- Each column sum of `φ(t, s)` equals `1` under `(G1)`. -/
theorem transitionMatrix_col_sum {V : ℕ} (net : TimeVaryingNetwork V)
    (hG1 : ∀ k ≥ 1, net.A k ∈ doublyStochastic ℝ (Fin V)) (t s : ℕ) (j : Fin V) :
    ∑ i : Fin V, net.transitionMatrix t s i j = 1 :=
  sum_col_of_mem_doublyStochastic (net.transitionMatrix_mem_doublyStochastic hG1 t s) j

end TimeVaryingNetwork

/-! ### 2. Doubly-stochastic quadratic Lyapunov identity -/

/-- Quadratic energy dissipation identity for a doubly stochastic matrix `M`:
`∑ i, w i ^ 2 - ∑ i, (M *ᵥ w) i ^ 2 = ∑ i, ∑ j, M i j * (w j - (M *ᵥ w) i) ^ 2`. -/
theorem doublyStochastic_sum_sq_sub_mulVec {V : ℕ} {M : Matrix (Fin V) (Fin V) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin V)) (w : Fin V → ℝ) :
    ∑ i : Fin V, w i ^ 2 - ∑ i : Fin V, (M *ᵥ w) i ^ 2 =
      ∑ i : Fin V, ∑ j : Fin V, M i j * (w j - (M *ᵥ w) i) ^ 2 := by
  have h1 : ∑ i : Fin V, ∑ j : Fin V, M i j * w j ^ 2 = ∑ j : Fin V, w j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hM j, one_mul]
  have h2 : ∑ i : Fin V, ∑ j : Fin V, 2 * (M *ᵥ w) i * (M i j * w j) =
      2 * ∑ i : Fin V, (M *ᵥ w) i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    simp only [mulVec, dotProduct]
    ring
  have h3 : ∑ i : Fin V, ∑ j : Fin V, (M *ᵥ w) i ^ 2 * M i j =
      ∑ i : Fin V, (M *ᵥ w) i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hM i, mul_one]
  have hexpand : ∑ i : Fin V, ∑ j : Fin V, M i j * (w j - (M *ᵥ w) i) ^ 2 =
      (∑ i : Fin V, ∑ j : Fin V, M i j * w j ^ 2) -
        (∑ i : Fin V, ∑ j : Fin V, 2 * (M *ᵥ w) i * (M i j * w j)) +
        (∑ i : Fin V, ∑ j : Fin V, (M *ᵥ w) i ^ 2 * M i j) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hexpand, h1, h2, h3]
  ring

/-- Centered quadratic Lyapunov identity around the network mean `wBar = V⁻¹ * ∑ i, w i`. -/
theorem doublyStochastic_centered_sum_sq_sub {V : ℕ} {M : Matrix (Fin V) (Fin V) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin V)) (w : Fin V → ℝ) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∑ i : Fin V, (w i - wBar) ^ 2 - ∑ i : Fin V, ((M *ᵥ w) i - wBar) ^ 2 =
      ∑ i : Fin V, ∑ j : Fin V, M i j * (w j - (M *ᵥ w) i) ^ 2 := by
  intro wBar
  let w' : Fin V → ℝ := fun i ↦ w i - wBar
  have hmul : ∀ i : Fin V, (M *ᵥ w') i = (M *ᵥ w) i - wBar := by
    intro i
    simp only [mulVec, dotProduct, w', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_row_of_mem_doublyStochastic hM i, one_mul]
  simpa only [w', hmul, sub_sub_sub_cancel_right] using doublyStochastic_sum_sq_sub_mulVec hM w'

/-- Applying a doubly stochastic matrix never increases the centered sum of squares. -/
theorem doublyStochastic_centered_sum_sq_le {V : ℕ} {M : Matrix (Fin V) (Fin V) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin V)) (w : Fin V → ℝ) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∑ i : Fin V, ((M *ᵥ w) i - wBar) ^ 2 ≤ ∑ i : Fin V, (w i - wBar) ^ 2 := by
  intro wBar
  have hid := doublyStochastic_centered_sum_sq_sub hM w
  dsimp at hid
  have hnonneg : 0 ≤ ∑ i : Fin V, ∑ j : Fin V, M i j * (w j - (M *ᵥ w) i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (nonneg_of_mem_doublyStochastic hM) (sq_nonneg _)
  linarith

/-! ### 3. Cut invariance, Popoviciu variance bound, and `T`-step block contraction -/

/-- If a doubly stochastic matrix `M` has no edges from `S` to `Sᶜ`, then it also has no edges from
`Sᶜ` to `S`. -/
private lemma doublyStochastic_cut_symmetric {V : ℕ} {M : Matrix (Fin V) (Fin V) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin V)) (S : Finset (Fin V))
    (hcut : ∀ i ∈ S, ∀ j ∉ S, M i j = 0) :
    ∀ i ∉ S, ∀ j ∈ S, M i j = 0 := by
  have hrowS : ∀ i ∈ S, ∑ j ∈ S, M i j = 1 := by
    intro i hi
    rw [← sum_row_of_mem_doublyStochastic hM i]
    exact Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ hcut i hi j hjS
  have hsum_eq : ∑ j ∈ S, ∑ i ∈ S, M i j = ∑ j ∈ S, (1 : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ hrowS i hi
  have hcol_le : ∀ j ∈ S, ∑ i ∈ S, M i j ≤ 1 := by
    intro j _
    rw [← sum_col_of_mem_doublyStochastic hM j]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
      nonneg_of_mem_doublyStochastic hM
  have hcolS : ∀ j ∈ S, ∑ i ∈ S, M i j = 1 := by
    intro j hj
    by_contra hne
    have hlt : ∑ i ∈ S, M i j < 1 := lt_of_le_of_ne (hcol_le j hj) hne
    have hsum_lt : ∑ j' ∈ S, ∑ i ∈ S, M i j' < ∑ j' ∈ S, (1 : ℝ) :=
      Finset.sum_lt_sum hcol_le ⟨j, hj, hlt⟩
    linarith
  intro i hiS j hjS
  have hcol_compl : ∑ i' ∈ Finset.univ \ S, M i' j = 0 := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i' ↦ M i' j)
    rw [sum_col_of_mem_doublyStochastic hM j, hcolS j hjS] at hsplit
    linarith
  have hi_mem : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
    nonneg_of_mem_doublyStochastic hM).mp hcol_compl i hi_mem

/-- Absence of crossing edges across `S` preserves upper/lower bounds on `S` and `Sᶜ`. -/
private lemma doublyStochastic_preserve_cut_bounds {V : ℕ} {M : Matrix (Fin V) (Fin V) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin V)) (S : Finset (Fin V))
    (hcut : ∀ i ∈ S, ∀ j ∉ S, M i j = 0) {hi lo : ℝ} {v : Fin V → ℝ}
    (hhi : ∀ i ∈ S, hi ≤ v i) (hlo : ∀ j ∉ S, v j ≤ lo) :
    (∀ i ∈ S, hi ≤ (M *ᵥ v) i) ∧ (∀ j ∉ S, (M *ᵥ v) j ≤ lo) := by
  have hcut' := doublyStochastic_cut_symmetric hM S hcut
  refine ⟨fun i hiS ↦ ?_, fun j hjS ↦ ?_⟩
  · have hrowS : ∑ k ∈ S, M i k = 1 := by
      rw [← sum_row_of_mem_doublyStochastic hM i]
      exact Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ hcut i hiS k hkS
    have hmul : (M *ᵥ v) i = ∑ k ∈ S, M i k * v k := by
      simp only [mulVec, dotProduct]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hkS ↦ ?_
      rw [hcut i hiS k hkS, zero_mul]
    rw [hmul]
    calc
      hi = (∑ k ∈ S, M i k) * hi := by rw [hrowS, one_mul]
      _ = ∑ k ∈ S, M i k * hi := Finset.sum_mul S (fun k ↦ M i k) hi
      _ ≤ ∑ k ∈ S, M i k * v k := Finset.sum_le_sum fun k hkS ↦
        mul_le_mul_of_nonneg_left (hhi k hkS) (nonneg_of_mem_doublyStochastic hM)
  · have hrowC : ∑ k ∈ Finset.univ \ S, M j k = 1 := by
      have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun k ↦ M j k)
      have hzero : ∑ k ∈ S, M j k = 0 :=
        Finset.sum_eq_zero fun k hkS ↦ hcut' j hjS k hkS
      rw [sum_row_of_mem_doublyStochastic hM j, hzero] at hsplit
      linarith
    have hmul : (M *ᵥ v) j = ∑ k ∈ Finset.univ \ S, M j k * v k := by
      simp only [mulVec, dotProduct]
      symm
      refine Finset.sum_subset Finset.sdiff_subset fun k _ hkC ↦ ?_
      have hkS : k ∈ S := by
        by_contra hkS
        exact hkC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkS⟩)
      rw [hcut' j hjS k hkS, zero_mul]
    rw [hmul]
    calc
      ∑ k ∈ Finset.univ \ S, M j k * v k ≤ ∑ k ∈ Finset.univ \ S, M j k * lo :=
        Finset.sum_le_sum fun k hkC ↦
          mul_le_mul_of_nonneg_left (hlo k (Finset.mem_sdiff.mp hkC).2)
            (nonneg_of_mem_doublyStochastic hM)
      _ = (∑ k ∈ Finset.univ \ S, M j k) * lo :=
        (Finset.sum_mul (Finset.univ \ S) (fun k ↦ M j k) lo).symm
      _ = lo := by rw [hrowC, one_mul]

/-- Any directed path in `E` starting inside `S` and ending outside `S` must cross from `S` to
`Sᶜ` in a single step. -/
private lemma exists_crossing_edge_of_reflTransGen {V : ℕ} {E : Set (Fin V × Fin V)}
    {S : Finset (Fin V)} {u v : Fin V}
    (hpath : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ E) u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, (a, b) ∈ E := by
  induction hpath with
  | refl => exact False.elim (hv hu)
  | @tail y z _ hyz ih =>
    by_cases hy : y ∈ S
    · exact ⟨y, hy, z, hv, hyz⟩
    · exact ih hy

/-- Popoviciu variance bound: for `a ≤ w i ≤ b` across `i : Fin V`,
`∑ i, (w i - wBar) ^ 2 ≤ ((V : ℝ) / 4) * (b - a) ^ 2`. -/
private lemma popoviciu_sum_sq_le {V : ℕ} [NeZero V] (w : Fin V → ℝ) {a b : ℝ}
    (ha : ∀ i : Fin V, a ≤ w i) (hb : ∀ i : Fin V, w i ≤ b) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∑ i : Fin V, (w i - wBar) ^ 2 ≤ ((V : ℝ) / 4) * (b - a) ^ 2 := by
  intro wBar
  have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne V)
  have hsum_w : ∑ i : Fin V, w i = (V : ℝ) * wBar := by
    dsimp [wBar]
    rw [mul_inv_cancel_left₀ hVne]
  let mid : ℝ := (a + b) / 2
  have hshift : ∑ i : Fin V, (w i - mid) ^ 2 - ∑ i : Fin V, (w i - wBar) ^ 2 =
      (V : ℝ) * (wBar - mid) ^ 2 := by
    have hterm : ∀ i : Fin V,
        (w i - mid) ^ 2 - (w i - wBar) ^ 2 = 2 * (wBar - mid) * w i + (mid ^ 2 - wBar ^ 2) := by
      intro i
      ring
    simp only [← Finset.sum_sub_distrib, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_w]
    ring
  have hmid_le : ∀ i : Fin V, (w i - mid) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
    intro i
    have hai := ha i
    have hbi := hb i
    dsimp [mid]
    nlinarith
  have hsum_mid : ∑ i : Fin V, (w i - mid) ^ 2 ≤ ((V : ℝ) / 4) * (b - a) ^ 2 := by
    calc
      ∑ i : Fin V, (w i - mid) ^ 2 ≤ ∑ _ : Fin V, ((b - a) / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ hmid_le i
      _ = (V : ℝ) * ((b - a) / 2) ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((V : ℝ) / 4) * (b - a) ^ 2 := by ring
  have hnonneg : 0 ≤ (V : ℝ) * (wBar - mid) ^ 2 := by positivity
  linarith

/-- Multi-step trajectory `networkIter net w r τ = A^{r + τ - 1} ⋯ A^r w`. -/
private def networkIter {V : ℕ} (net : TimeVaryingNetwork V) (w : Fin V → ℝ) (r : ℕ) :
    ℕ → Fin V → ℝ
  | 0 => w
  | τ + 1 => net.A (r + τ) *ᵥ networkIter net w r τ

private lemma networkIter_eq_transitionMatrix {V : ℕ} (net : TimeVaryingNetwork V) (w : Fin V → ℝ)
    {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) :
    networkIter net w r k = net.transitionMatrix (r + k - 1) r *ᵥ w := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hm
    · simp [networkIter, net.transitionMatrix_self hr]
    · have hidx : r + (m + 1) - 1 = (r + m - 1) + 1 := by omega
      have hle : r ≤ r + m - 1 := by omega
      have hA_eq : net.A (r + m) = net.A ((r + m - 1) + 1) := by congr 1
      rw [networkIter, ih hm, hidx, net.transitionMatrix_succ hle, Matrix.mulVec_mulVec, hA_eq]

/-- Core one-block (`T`-step) variance drop `(ε / 2) * gap ^ 2` where `gap` is the largest adjacent
sorted gap of `w` for `V ≥ 2`. -/
private lemma block_variance_drop_gap {V : ℕ} (net : TimeVaryingNetwork V) {ε : ℝ} {T : ℕ}
    (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε) (hV2 : 2 ≤ V)
    {r : ℕ} (hr : 1 ≤ r) (w : Fin V → ℝ) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∃ m : ℕ, ∃ hm : m + 1 < V,
      let u : Fin V → ℝ := w ∘ Tuple.sortDesc w
      let gap : ℝ := u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩
      (∀ k : ℕ, ∀ hk : k + 1 < V, u ⟨k, by omega⟩ - u ⟨k + 1, hk⟩ ≤ gap) ∧
        (ε / 2) * gap ^ 2 ≤
          ∑ i : Fin V, (w i - wBar) ^ 2 -
            ∑ i : Fin V, ((net.transitionMatrix (r + T - 1) r *ᵥ w) i - wBar) ^ 2 := by
  classical
  intro wBar
  rcases hnet with ⟨hG1, ⟨hε0, _, hG2⟩, ⟨hT0, hG3⟩⟩
  let σ : Equiv.Perm (Fin V) := Tuple.sortDesc w
  let u : Fin V → ℝ := w ∘ σ
  have hu_anti : Antitone u := Tuple.antitone_sortDesc w
  let N : ℕ := V - 1
  let d : ℕ → ℝ := fun k ↦ if hk : k + 1 < V then u ⟨k, by omega⟩ - u ⟨k + 1, hk⟩ else 0
  have hmax_mem : (Finset.range N).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm_range, hm_max⟩ := Finset.exists_max_image (Finset.range N) d hmax_mem
  have hm : m + 1 < V := by
    have := Finset.mem_range.mp hm_range
    omega
  refine ⟨m, hm, ?_⟩
  dsimp only
  set gap : ℝ := u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩
  have hgap_max : ∀ k : ℕ, ∀ hk : k + 1 < V, u ⟨k, by omega⟩ - u ⟨k + 1, hk⟩ ≤ gap := by
    intro k hk
    have hle := hm_max k (Finset.mem_range.mpr (by omega))
    have hdk : d k = u ⟨k, by omega⟩ - u ⟨k + 1, hk⟩ := by
      dsimp [d]
      split_ifs
      rfl
    have hdm : d m = gap := by
      dsimp [d, gap]
      split_ifs
      rfl
    linarith
  refine ⟨hgap_max, ?_⟩
  let S : Finset (Fin V) := Finset.univ.filter fun i ↦ (σ.symm i).val ≤ m
  have hi0 : σ ⟨0, by omega⟩ ∈ S := by simp [S]
  have hj0 : σ ⟨m + 1, hm⟩ ∉ S := by simp [S]
  obtain ⟨iStar, hiStarS, jStar, hjStarS, hEdgeUnion⟩ :=
    exists_crossing_edge_of_reflTransGen (hG3 r hr (σ ⟨0, by omega⟩) (σ ⟨m + 1, hm⟩)) hi0 hj0
  let crossTimes : Finset ℕ :=
    (Finset.range T).filter fun τ ↦ ∃ i ∈ S, ∃ j ∉ S, (i, j) ∈ net.edgeSet (r + τ)
  have hcross_nonempty : crossTimes.Nonempty := by
    rcases Set.mem_iUnion₂.mp hEdgeUnion with ⟨τ, hτT, hτE⟩
    exact ⟨τ, Finset.mem_filter.mpr ⟨hτT, iStar, hiStarS, jStar, hjStarS, hτE⟩⟩
  let τ₁ : ℕ := crossTimes.min' hcross_nonempty
  have hτ₁_mem : τ₁ ∈ crossTimes := Finset.min'_mem crossTimes hcross_nonempty
  have hτ₁_T : τ₁ < T := Finset.mem_range.mp (Finset.mem_filter.mp hτ₁_mem).1
  obtain ⟨i₁, hi₁S, j₁, hj₁S, hA_pos⟩ := (Finset.mem_filter.mp hτ₁_mem).2
  set hi : ℝ := u ⟨m, by omega⟩
  set lo : ℝ := u ⟨m + 1, hm⟩
  have hinv : ∀ τ ≤ τ₁,
      (∀ i ∈ S, hi ≤ networkIter net w r τ i) ∧ (∀ j ∉ S, networkIter net w r τ j ≤ lo) := by
    intro τ hτ
    induction τ with
    | zero =>
      refine ⟨fun i hiS ↦ ?_, fun j hjS ↦ ?_⟩
      · have hle : (σ.symm i).val ≤ m := (Finset.mem_filter.mp hiS).2
        have hwi : w i = u (σ.symm i) := by simp [u]
        rw [networkIter, hwi]
        exact hu_anti (Fin.mk_le_mk.mpr hle)
      · have hgt : m + 1 ≤ (σ.symm j).val := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjS
          omega
        have hwj : w j = u (σ.symm j) := by simp [u]
        rw [networkIter, hwj]
        exact hu_anti (Fin.mk_le_mk.mpr hgt)
    | succ k ih =>
      obtain ⟨ih_hi, ih_lo⟩ := ih (by omega)
      have hnocross : ∀ i ∈ S, ∀ j ∉ S, net.A (r + k) i j = 0 := by
        intro i hiS j hjS
        have hnot_mem : k ∉ crossTimes := fun hk_mem ↦ by
          have := Finset.min'_le crossTimes k hk_mem
          omega
        have hk_range : k ∈ Finset.range T := Finset.mem_range.mpr (by omega)
        have hnot_pos : ¬ 0 < net.A (r + k) i j := fun hpos ↦
          hnot_mem (Finset.mem_filter.mpr ⟨hk_range, i, hiS, j, hjS, hpos⟩)
        exact le_antisymm (not_lt.mp hnot_pos)
          (nonneg_of_mem_doublyStochastic (hG1 (r + k) (by omega)))
      simpa [networkIter] using
        doublyStochastic_preserve_cut_bounds (hG1 (r + k) (by omega)) S hnocross ih_hi ih_lo
  obtain ⟨hv_hi, hv_lo⟩ := hinv τ₁ le_rfl
  have hmean_iter : ∀ τ : ℕ, (V : ℝ)⁻¹ * ∑ i : Fin V, networkIter net w r τ i = wBar := by
    intro τ
    induction τ with
    | zero => rfl
    | succ k ih =>
      dsimp [networkIter]
      rw [sum_mulVec_of_mem_doublyStochastic (hG1 (r + k) (by omega)), ih]
  let v : Fin V → ℝ := networkIter net w r τ₁
  let M : Matrix (Fin V) (Fin V) ℝ := net.A (r + τ₁)
  have hM : M ∈ doublyStochastic ℝ (Fin V) := hG1 (r + τ₁) (by omega)
  have hstep_drop : (ε / 2) * gap ^ 2 ≤
      ∑ i : Fin V, (v i - wBar) ^ 2 - ∑ i : Fin V, ((M *ᵥ v) i - wBar) ^ 2 := by
    have hv_mean : (V : ℝ)⁻¹ * ∑ i : Fin V, v i = wBar := hmean_iter τ₁
    have hquad_id := doublyStochastic_centered_sum_sq_sub hM v
    dsimp only at hquad_id
    rw [hv_mean] at hquad_id
    rw [hquad_id]
    have hdiag : ε ≤ M i₁ i₁ := hloops (r + τ₁) (by omega) i₁
    have hoff : ε ≤ M i₁ j₁ := hG2 (r + τ₁) (by omega) i₁ j₁ hA_pos
    have hne : i₁ ≠ j₁ := fun heq ↦ hj₁S (heq ▸ hi₁S)
    have hinner : M i₁ i₁ * (v i₁ - (M *ᵥ v) i₁) ^ 2 + M i₁ j₁ * (v j₁ - (M *ᵥ v) i₁) ^ 2 ≤
        ∑ j : Fin V, M i₁ j * (v j - (M *ᵥ v) i₁) ^ 2 := by
      calc
        M i₁ i₁ * (v i₁ - (M *ᵥ v) i₁) ^ 2 + M i₁ j₁ * (v j₁ - (M *ᵥ v) i₁) ^ 2 =
            ∑ j ∈ ({i₁, j₁} : Finset (Fin V)), M i₁ j * (v j - (M *ᵥ v) i₁) ^ 2 := by
          rw [Finset.sum_pair hne]
        _ ≤ ∑ j : Fin V, M i₁ j * (v j - (M *ᵥ v) i₁) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
            mul_nonneg (nonneg_of_mem_doublyStochastic hM) (sq_nonneg _)
    have houter : ∑ j : Fin V, M i₁ j * (v j - (M *ᵥ v) i₁) ^ 2 ≤
        ∑ i : Fin V, ∑ j : Fin V, M i j * (v j - (M *ᵥ v) i) ^ 2 :=
      Finset.single_le_sum
        (f := fun i ↦ ∑ j : Fin V, M i j * (v j - (M *ᵥ v) i) ^ 2)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          mul_nonneg (nonneg_of_mem_doublyStochastic hM) (sq_nonneg _)) (Finset.mem_univ i₁)
    have hvi₁ : hi ≤ v i₁ := hv_hi i₁ hi₁S
    have hvj₁ : v j₁ ≤ lo := hv_lo j₁ hj₁S
    have hquad : (ε / 2) * gap ^ 2 ≤
        M i₁ i₁ * (v i₁ - (M *ᵥ v) i₁) ^ 2 + M i₁ j₁ * (v j₁ - (M *ᵥ v) i₁) ^ 2 := by
      have hgap0 : 0 ≤ gap := sub_nonneg.mpr (hu_anti (Fin.mk_le_mk.mpr (by omega)))
      have hsq : gap ^ 2 ≤ 2 * ((v i₁ - (M *ᵥ v) i₁) ^ 2 + (v j₁ - (M *ᵥ v) i₁) ^ 2) := by
        have h1 : gap ≤ v i₁ - v j₁ := by dsimp [gap]; linarith
        have h2 : gap ^ 2 ≤ (v i₁ - v j₁) ^ 2 := by
          simpa only [sq] using mul_self_le_mul_self hgap0 h1
        nlinarith [sq_nonneg ((v i₁ - (M *ᵥ v) i₁) + (v j₁ - (M *ᵥ v) i₁))]
      nlinarith [sq_nonneg (v i₁ - (M *ᵥ v) i₁), sq_nonneg (v j₁ - (M *ᵥ v) i₁)]
    linarith
  have hmono_le : ∀ a b : ℕ, a ≤ b →
      ∑ i : Fin V, (networkIter net w r b i - wBar) ^ 2 ≤
        ∑ i : Fin V, (networkIter net w r a i - wBar) ^ 2 := by
    intro a b hab
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this
      exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hak
      · exact le_rfl
      · have hstep := doublyStochastic_centered_sum_sq_le
          (hG1 (r + k) (by omega)) (networkIter net w r k)
        dsimp only at hstep
        rw [hmean_iter k] at hstep
        exact le_trans hstep (ih (by omega))
  have h0 : ∑ i : Fin V, (v i - wBar) ^ 2 ≤ ∑ i : Fin V, (w i - wBar) ^ 2 :=
    hmono_le 0 τ₁ (Nat.zero_le τ₁)
  have h1 : ∑ i : Fin V, ((net.transitionMatrix (r + T - 1) r *ᵥ w) i - wBar) ^ 2 ≤
      ∑ i : Fin V, ((M *ᵥ v) i - wBar) ^ 2 := by
    rw [← networkIter_eq_transitionMatrix net w hr hT0]
    exact hmono_le (τ₁ + 1) T (by omega)
  linarith

/-- Relates the centered sum of squares to the largest sorted gap `gap` for `V ≥ 2`:
`∑ i, (w i - wBar) ^ 2 ≤ ((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2`. -/
private lemma centered_sum_sq_le_gap_sq {V : ℕ} [NeZero V] (hV2 : 2 ≤ V) (w : Fin V → ℝ)
    {m : ℕ} (hm : m + 1 < V) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    let u : Fin V → ℝ := w ∘ Tuple.sortDesc w
    let gap : ℝ := u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩
    (∀ k : ℕ, ∀ hk : k + 1 < V,
      u ⟨k, Nat.lt_of_succ_lt hk⟩ - u ⟨k + 1, hk⟩ ≤ gap) →
    ∑ i : Fin V, (w i - wBar) ^ 2 ≤ ((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2 := by
  intro wBar u gap hmax
  have hu_anti : Antitone u := Tuple.antitone_sortDesc w
  have hgap0 : 0 ≤ gap := sub_nonneg.mpr (hu_anti (Fin.mk_le_mk.mpr (by omega)))
  have hbound : ∀ i : Fin V, u ⟨V - 1, by omega⟩ ≤ w i ∧ w i ≤ u ⟨0, by omega⟩ := by
    intro i
    have hwi : w i = u ((Tuple.sortDesc w).symm i) := by simp [u]
    rw [hwi]
    exact ⟨hu_anti (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sortDesc w).symm i).isLt)),
      hu_anti (Fin.mk_le_mk.mpr (Nat.zero_le _))⟩
  have hpop := popoviciu_sum_sq_le w (fun i ↦ (hbound i).1) (fun i ↦ (hbound i).2)
  dsimp only at hpop
  have htelescope : ∀ (k : ℕ) (hk : k ≤ V - 1),
      u ⟨0, by omega⟩ - u ⟨k, by omega⟩ ≤ (k : ℝ) * gap := by
    intro k hk
    induction k with
    | zero => simp
    | succ s ih =>
      have hsV : s + 1 < V := by omega
      have hstep := hmax s hsV
      have hih := ih (by omega)
      push_cast
      linarith
  have hspan : u ⟨0, by omega⟩ - u ⟨V - 1, by omega⟩ ≤ ((V : ℝ) - 1) * gap := by
    have h1 := htelescope (V - 1) le_rfl
    have hcast : ((V - 1 : ℕ) : ℝ) = (V : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt hV2), Nat.cast_one]
    rwa [hcast] at h1
  have hspan_sq : (u ⟨0, by omega⟩ - u ⟨V - 1, by omega⟩) ^ 2 ≤
      (((V : ℝ) - 1) * gap) ^ 2 := by
    have hnonneg : 0 ≤ u ⟨0, by omega⟩ - u ⟨V - 1, by omega⟩ :=
      sub_nonneg.mpr (hu_anti (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    nlinarith
  calc
    ∑ i : Fin V, (w i - wBar) ^ 2 ≤
        ((V : ℝ) / 4) * (u ⟨0, by omega⟩ - u ⟨V - 1, by omega⟩) ^ 2 := hpop
    _ ≤ ((V : ℝ) / 4) * (((V : ℝ) - 1) * gap) ^ 2 :=
      mul_le_mul_of_nonneg_left hspan_sq (by positivity)
    _ = ((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2 := by ring

/-- When `V = 1`, every vector equals its network average, so the centered sum of squares is `0`. -/
private lemma centered_sum_sq_eq_zero_of_one {V : ℕ} (hV : V = 1) (w : Fin V → ℝ) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∑ i : Fin V, (w i - wBar) ^ 2 = 0 := by
  subst hV
  intro wBar
  have hbar : wBar = w 0 := by simp [wBar]
  simp [hbar]

/-- Unconditional `T`-step variance contraction valid for all `V ≥ 1`:
`Φ(φ(r + T - 1, r) w) ≤ (1 - 2 ε / V³) Φ(w)`. -/
theorem block_variance_contraction_uncond {V : ℕ} [NeZero V] (net : TimeVaryingNetwork V)
    {ε : ℝ} {T : ℕ} (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε)
    {r : ℕ} (hr : 1 ≤ r) (w : Fin V → ℝ) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∑ i : Fin V, ((net.transitionMatrix (r + T - 1) r *ᵥ w) i - wBar) ^ 2 ≤
      (1 - 2 * ε / (V : ℝ) ^ 3) * ∑ i : Fin V, (w i - wBar) ^ 2 := by
  intro wBar
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  rcases eq_or_lt_of_le hV1 with hV | hV2
  · have hzero1 := centered_sum_sq_eq_zero_of_one hV.symm w
    have hzero2 := centered_sum_sq_eq_zero_of_one hV.symm (net.transitionMatrix (r + T - 1) r *ᵥ w)
    have hsum_eq : ∑ i : Fin V, (net.transitionMatrix (r + T - 1) r *ᵥ w) i = ∑ i : Fin V, w i :=
      sum_mulVec_of_mem_doublyStochastic
        (net.transitionMatrix_mem_doublyStochastic hnet.1 (r + T - 1) r)
    dsimp only at hzero1 hzero2
    rw [hsum_eq] at hzero2
    rw [hzero1, hzero2, mul_zero]
  · obtain ⟨m, hm, hmax, hdrop⟩ := block_variance_drop_gap net hnet hloops hV2 hr w
    have hvar := centered_sum_sq_le_gap_sq hV2 w hm hmax
    set u : Fin V → ℝ := w ∘ Tuple.sortDesc w
    set gap : ℝ := u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩
    have hε0 : 0 < ε := hnet.2.1.1
    have hVreal : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV2
    have hcoef : (2 * ε / (V : ℝ) ^ 3) * (((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2) ≤
        (ε / 2) * gap ^ 2 := by
      have hnum : ((V : ℝ) - 1) ^ 2 ≤ (V : ℝ) ^ 2 := by nlinarith
      have hdiv : ((V : ℝ) - 1) ^ 2 / (V : ℝ) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr hnum
      calc
        (2 * ε / (V : ℝ) ^ 3) * (((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2) =
            ((ε / 2) * gap ^ 2) * (((V : ℝ) - 1) ^ 2 / (V : ℝ) ^ 2) := by
          field_simp
          ring
        _ ≤ ((ε / 2) * gap ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (ε / 2) * gap ^ 2 := mul_one _
    have hbound : (2 * ε / (V : ℝ) ^ 3) * ∑ i : Fin V, (w i - wBar) ^ 2 ≤ (ε / 2) * gap ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hvar (by positivity)) hcoef
    linarith

/-- Sharp `T`-step variance contraction valid for `1 ≤ V ≤ 5`:
`Φ(φ(r + T - 1, r) w) ≤ (1 - ε / (2 V²)) Φ(w)`. -/
theorem block_variance_contraction_small {V : ℕ} [NeZero V] (net : TimeVaryingNetwork V)
    {ε : ℝ} {T : ℕ} (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε)
    (hV : V ≤ 5) {r : ℕ} (hr : 1 ≤ r) (w : Fin V → ℝ) :
    let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
    ∑ i : Fin V, ((net.transitionMatrix (r + T - 1) r *ᵥ w) i - wBar) ^ 2 ≤
      (1 - ε / (2 * (V : ℝ) ^ 2)) * ∑ i : Fin V, (w i - wBar) ^ 2 := by
  intro wBar
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  rcases eq_or_lt_of_le hV1 with hVeq | hV2
  · have hzero1 := centered_sum_sq_eq_zero_of_one hVeq.symm w
    have hzero2 := centered_sum_sq_eq_zero_of_one hVeq.symm
      (net.transitionMatrix (r + T - 1) r *ᵥ w)
    have hsum_eq : ∑ i : Fin V, (net.transitionMatrix (r + T - 1) r *ᵥ w) i = ∑ i : Fin V, w i :=
      sum_mulVec_of_mem_doublyStochastic
        (net.transitionMatrix_mem_doublyStochastic hnet.1 (r + T - 1) r)
    dsimp only at hzero1 hzero2
    rw [hsum_eq] at hzero2
    rw [hzero1, hzero2, mul_zero]
  · obtain ⟨m, hm, hmax, hdrop⟩ := block_variance_drop_gap net hnet hloops hV2 hr w
    have hvar := centered_sum_sq_le_gap_sq hV2 w hm hmax
    set u : Fin V → ℝ := w ∘ Tuple.sortDesc w
    set gap : ℝ := u ⟨m, by omega⟩ - u ⟨m + 1, hm⟩
    have hε0 : 0 < ε := hnet.2.1.1
    have hVlo : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV2
    have hVhi : (V : ℝ) ≤ 5 := by exact_mod_cast hV
    have hcoef : (ε / (2 * (V : ℝ) ^ 2)) * (((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2) ≤
        (ε / 2) * gap ^ 2 := by
      have hnum : ((V : ℝ) - 1) ^ 2 ≤ 4 * (V : ℝ) := by nlinarith
      have hdiv : ((V : ℝ) - 1) ^ 2 / (4 * (V : ℝ)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hnum
      calc
        (ε / (2 * (V : ℝ) ^ 2)) * (((V : ℝ) * ((V : ℝ) - 1) ^ 2 / 4) * gap ^ 2) =
            ((ε / 2) * gap ^ 2) * (((V : ℝ) - 1) ^ 2 / (4 * (V : ℝ))) := by
          field_simp
        _ ≤ ((ε / 2) * gap ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (ε / 2) * gap ^ 2 := mul_one _
    have hbound : (ε / (2 * (V : ℝ) ^ 2)) * ∑ i : Fin V, (w i - wBar) ^ 2 ≤
        (ε / 2) * gap ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hvar (by positivity)) hcoef
    linarith

/-! ### 4. Geometric convergence of the network transition matrix (`\label{lem:graph_flow}`) -/

private lemma sqrt_one_sub_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  rw [Real.sqrt_le_iff]
  exact ⟨by linarith, by nlinarith⟩

private lemma sqrt_pow_nat {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private lemma rpow_div_nat_le {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {T m s t : ℕ}
    (hT : 1 ≤ T) (hm : m = t - s + 1) :
    b ^ (m / T : ℕ) ≤ b ^ (-1 : ℝ) * (b ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hdiv_lt : (m : ℝ) / (T : ℝ) - 1 ≤ ((m / T : ℕ) : ℝ) := by
    have hlt : m < (m / T + 1) * T := by
      have hmod := Nat.mod_lt m hT
      have hdm := Nat.div_add_mod m T
      nlinarith
    have hltR : (m : ℝ) < (((m / T : ℕ) : ℝ) + 1) * (T : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hTpos]
    linarith
  have hstep1 : b ^ (m / T : ℕ) ≤ b ^ ((m : ℝ) / (T : ℝ) - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hdiv_lt
  have hstep2 : b ^ ((m : ℝ) / (T : ℝ) - 1) =
      b ^ (-1 : ℝ) * ((b ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) * b ^ ((1 : ℝ) / (T : ℝ))) := by
    have hmR : (m : ℝ) = ((t - s : ℕ) : ℝ) + 1 := by
      rw [hm]
      push_cast
      rfl
    have hdiv_eq : (m : ℝ) / (T : ℝ) = ((1 : ℝ) / (T : ℝ)) * (m : ℝ) := by ring
    rw [Real.rpow_sub hb0, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg_one, hdiv_eq,
      Real.rpow_mul hb0.le, hmR, Real.rpow_add (Real.rpow_pos_of_pos hb0 _),
      Real.rpow_natCast, Real.rpow_one]
    ring
  have hfrac_le : b ^ ((1 : ℝ) / (T : ℝ)) ≤ 1 :=
    Real.rpow_le_one hb0.le hb1 (by positivity)
  have hprod_nonneg : 0 ≤ b ^ (-1 : ℝ) * (b ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) := by positivity
  calc
    b ^ (m / T : ℕ) ≤ b ^ ((m : ℝ) / (T : ℝ) - 1) := hstep1
    _ = (b ^ (-1 : ℝ) * (b ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s)) * b ^ ((1 : ℝ) / (T : ℝ)) := by
      rw [hstep2]; ring
    _ ≤ (b ^ (-1 : ℝ) * (b ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s)) * 1 :=
      mul_le_mul_of_nonneg_left hfrac_le hprod_nonneg
    _ = b ^ (-1 : ℝ) * (b ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) := mul_one _

/-- Entrywise transition matrix decay from any `T`-step quadratic variance contraction rate. -/
theorem transitionMatrix_entry_bound_of_block_contraction {V : ℕ} [NeZero V]
    (net : TimeVaryingNetwork V) {ε c₂ c : ℝ} {T : ℕ}
    (hnet : NetworkAssumptions net ε T)
    (hc₂1 : c₂ < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hsqrt : Real.sqrt (1 - c₂) ≤ 1 - c)
    (hblock : ∀ r ≥ 1, ∀ w : Fin V → ℝ,
      let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
      ∑ i : Fin V, ((net.transitionMatrix (r + T - 1) r *ᵥ w) i - wBar) ^ 2 ≤
        (1 - c₂) * ∑ i : Fin V, (w i - wBar) ^ 2)
    {t s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (i j : Fin V) :
    |net.transitionMatrix t s i j - (V : ℝ)⁻¹| ≤
      Real.sqrt (1 - (V : ℝ)⁻¹) *
        ((1 - c) ^ (-1 : ℝ) * ((1 - c) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s)) := by
  have hG1 := hnet.1
  have hT0 : 1 ≤ T := hnet.2.2.1
  let m : ℕ := t - s + 1
  have hblocks : ∀ k : ℕ, ∀ w : Fin V → ℝ,
      let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
      ∑ i : Fin V, ((net.transitionMatrix (s + k * T - 1) s *ᵥ w) i - wBar) ^ 2 ≤
        (1 - c₂) ^ k * ∑ i : Fin V, (w i - wBar) ^ 2 := by
    intro k w wBar
    induction k with
    | zero =>
      have hlt : s + 0 * T - 1 < s := by omega
      rw [net.transitionMatrix_of_lt hlt, Matrix.one_mulVec, pow_zero, one_mul]
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hblock s hs w
      · have hnT : 1 ≤ n * T := Nat.mul_pos hn hT0
        let r₁ : ℕ := s + n * T - 1
        let r₂ : ℕ := s + (n + 1) * T - 1
        have hsr₁ : s ≤ r₁ := by dsimp [r₁]; omega
        have hr₁r₂ : r₁ < r₂ := by
          have : n * T < (n + 1) * T := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self n) hT0
          dsimp [r₁, r₂]
          omega
        have hr₂_eq : r₂ = (r₁ + 1) + T - 1 := by
          have : (n + 1) * T = n * T + T := Nat.succ_mul n T
          dsimp [r₁, r₂]
          omega
        let w₁ : Fin V → ℝ := net.transitionMatrix r₁ s *ᵥ w
        have hmean₁ : (V : ℝ)⁻¹ * ∑ a : Fin V, w₁ a = wBar := by
          dsimp [w₁, wBar]
          rw [sum_mulVec_of_mem_doublyStochastic
            (net.transitionMatrix_mem_doublyStochastic hG1 r₁ s)]
        have hstep := hblock (r₁ + 1) (by omega) w₁
        dsimp only at hstep
        rw [hmean₁] at hstep
        have hsplit := net.transitionMatrix_mul_split hsr₁ hr₁r₂
        calc
          ∑ a : Fin V, ((net.transitionMatrix r₂ s *ᵥ w) a - wBar) ^ 2 =
              ∑ a : Fin V,
                ((net.transitionMatrix ((r₁ + 1) + T - 1) (r₁ + 1) *ᵥ w₁) a - wBar) ^ 2 := by
            rw [hsplit, ← Matrix.mulVec_mulVec, hr₂_eq]
          _ ≤ (1 - c₂) * ∑ a : Fin V, (w₁ a - wBar) ^ 2 := hstep
          _ ≤ (1 - c₂) * ((1 - c₂) ^ n * ∑ a : Fin V, (w a - wBar) ^ 2) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - c₂) ^ (n + 1) * ∑ a : Fin V, (w a - wBar) ^ 2 := by ring
  let q : ℕ := m / T
  have hrem : ∀ w : Fin V → ℝ,
      let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
      ∑ i : Fin V, ((net.transitionMatrix t s *ᵥ w) i - wBar) ^ 2 ≤
        (1 - c₂) ^ q * ∑ i : Fin V, (w i - wBar) ^ 2 := by
    intro w wBar
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0, pow_zero, one_mul]
      exact doublyStochastic_centered_sum_sq_le
        (net.transitionMatrix_mem_doublyStochastic hG1 t s) w
    · have hqT_pos : 1 ≤ q * T := Nat.mul_pos hqpos hT0
      have hqT_le : q * T ≤ m := Nat.div_mul_le_self m T
      let r₁ : ℕ := s + q * T - 1
      have hsr₁ : s ≤ r₁ := by dsimp [r₁]; omega
      have hr₁_le_t : r₁ ≤ t := by dsimp [r₁, m]; omega
      rcases eq_or_lt_of_le hr₁_le_t with hr₁_eq | hr₁_lt
      · rw [← hr₁_eq]
        exact hblocks q w
      · let w₁ : Fin V → ℝ := net.transitionMatrix r₁ s *ᵥ w
        have hmean₁ : (V : ℝ)⁻¹ * ∑ a : Fin V, w₁ a = wBar := by
          dsimp [w₁, wBar]
          rw [sum_mulVec_of_mem_doublyStochastic
            (net.transitionMatrix_mem_doublyStochastic hG1 r₁ s)]
        have htail := doublyStochastic_centered_sum_sq_le
          (net.transitionMatrix_mem_doublyStochastic hG1 t (r₁ + 1)) w₁
        dsimp only at htail
        rw [hmean₁] at htail
        rw [net.transitionMatrix_mul_split hsr₁ hr₁_lt, ← Matrix.mulVec_mulVec]
        exact le_trans htail (hblocks q w)
  let e : Fin V → ℝ := Pi.single j (1 : ℝ)
  have he_mul : (net.transitionMatrix t s *ᵥ e) i = net.transitionMatrix t s i j := by
    simp [mulVec, dotProduct, e, Pi.single_apply]
  have he_bar : (V : ℝ)⁻¹ * ∑ a : Fin V, e a = (V : ℝ)⁻¹ := by
    simp [e]
  have he_var : ∑ a : Fin V, (e a - (V : ℝ)⁻¹) ^ 2 = 1 - (V : ℝ)⁻¹ := by
    have hVne : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne V)
    have hterm : ∀ a : Fin V,
        (e a - (V : ℝ)⁻¹) ^ 2 = e a - 2 * (V : ℝ)⁻¹ * e a + ((V : ℝ)⁻¹) ^ 2 := by
      intro a
      dsimp [e]
      by_cases ha : a = j
      · subst ha; simp; ring
      · simp [ha]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e,
      Finset.sum_pi_single']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hinv : (V : ℝ) * ((V : ℝ)⁻¹) ^ 2 = (V : ℝ)⁻¹ := by
      field_simp
    linarith
  have hsingle_sq :
      (net.transitionMatrix t s i j - (V : ℝ)⁻¹) ^ 2 ≤ (1 - c₂) ^ q * (1 - (V : ℝ)⁻¹) := by
    have hle_sum : (net.transitionMatrix t s i j - (V : ℝ)⁻¹) ^ 2 ≤
        ∑ a : Fin V, ((net.transitionMatrix t s *ᵥ e) a - (V : ℝ)⁻¹) ^ 2 := by
      rw [← he_mul]
      exact Finset.single_le_sum
        (f := fun a ↦ ((net.transitionMatrix t s *ᵥ e) a - (V : ℝ)⁻¹) ^ 2)
        (fun a _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hvec := hrem e
    dsimp only at hvec
    rw [he_bar, he_var] at hvec
    exact le_trans hle_sum hvec
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  have hV1R : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
  have hinv_le : (V : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV1R
  have hpow_nonneg : 0 ≤ (1 - c₂) ^ q := pow_nonneg (by linarith) q
  calc
    |net.transitionMatrix t s i j - (V : ℝ)⁻¹| =
        Real.sqrt ((net.transitionMatrix t s i j - (V : ℝ)⁻¹) ^ 2) :=
      (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((1 - c₂) ^ q * (1 - (V : ℝ)⁻¹)) := Real.sqrt_le_sqrt hsingle_sq
    _ = Real.sqrt (1 - (V : ℝ)⁻¹) * Real.sqrt ((1 - c₂) ^ q) := by
      rw [Real.sqrt_mul hpow_nonneg, mul_comm]
    _ = Real.sqrt (1 - (V : ℝ)⁻¹) * (Real.sqrt (1 - c₂)) ^ q := by
      rw [sqrt_pow_nat (by linarith) q]
    _ ≤ Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - c) ^ q :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt q) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (1 - (V : ℝ)⁻¹) *
          ((1 - c) ^ (-1 : ℝ) * ((1 - c) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s)) :=
      mul_le_mul_of_nonneg_left (rpow_div_nat_le (by linarith) (by linarith) hT0 rfl)
        (Real.sqrt_nonneg _)

/-- General corollary deriving entrywise transition matrix bounds for any `(Γ, γ)` dominating
the block contraction constants. -/
theorem lemma_graph_flow_of_rate_bounds {V : ℕ} [NeZero V] (net : TimeVaryingNetwork V)
    {ε c₂ c Γ γ : ℝ} {T : ℕ} (hnet : NetworkAssumptions net ε T)
    (hc₂1 : c₂ < 1) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hsqrt : Real.sqrt (1 - c₂) ≤ 1 - c)
    (hΓ : Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - c) ^ (-1 : ℝ) ≤ Γ)
    (hγ : (1 - c) ^ ((1 : ℝ) / (T : ℝ)) ≤ γ)
    (hblock : ∀ r ≥ 1, ∀ w : Fin V → ℝ,
      let wBar : ℝ := (V : ℝ)⁻¹ * ∑ i : Fin V, w i
      ∑ i : Fin V, ((net.transitionMatrix (r + T - 1) r *ᵥ w) i - wBar) ^ 2 ≤
        (1 - c₂) * ∑ i : Fin V, (w i - wBar) ^ 2)
    {t s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (i j : Fin V) :
    |net.transitionMatrix t s i j - (V : ℝ)⁻¹| ≤ Γ * γ ^ (t - s) := by
  have hbase := transitionMatrix_entry_bound_of_block_contraction net hnet hc₂1 hc0 hc1 hsqrt
    hblock hs hst i j
  have hγ0 : 0 ≤ (1 - c) ^ ((1 : ℝ) / (T : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hpow : ((1 - c) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) ≤ γ ^ (t - s) :=
    pow_le_pow_left₀ hγ0 hγ (t - s)
  have hΓ0 : 0 ≤ Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - c) ^ (-1 : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
  calc
    |net.transitionMatrix t s i j - (V : ℝ)⁻¹| ≤
        (Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - c) ^ (-1 : ℝ)) *
          ((1 - c) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) := by
      linarith [show Real.sqrt (1 - (V : ℝ)⁻¹) *
        ((1 - c) ^ (-1 : ℝ) * ((1 - c) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s)) =
        (Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - c) ^ (-1 : ℝ)) *
          ((1 - c) ^ ((1 : ℝ) / (T : ℝ))) ^ (t - s) by ring]
    _ ≤ Γ * γ ^ (t - s) := mul_le_mul hΓ hpow (pow_nonneg hγ0 _) (le_trans hΓ0 hΓ)

/-- Unconditional entrywise convergence of the network transition matrix (`\label{lem:graph_flow}`
with rate `uncondDecayRate V ε T = (1 - ε / V³)^{1/T}`) valid for all `V ≥ 1` under
`NetworkAssumptions` and `HasSelfLoops`. -/
theorem lemma_graph_flow_uncond {V : ℕ} [NeZero V] (net : TimeVaryingNetwork V)
    {ε : ℝ} {T : ℕ} (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε)
    {t s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (i j : Fin V) :
    |net.transitionMatrix t s i j - (V : ℝ)⁻¹| ≤
      consensusScaleConst V ε * (uncondDecayRate V ε T) ^ (t - s) := by
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  have hε0 : 0 < ε := hnet.2.1.1
  have hε1 : ε < 1 := hnet.2.1.2.1
  have hV1R : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
  have hVsq : (1 : ℝ) ≤ (V : ℝ) ^ 2 := by nlinarith [sq_nonneg ((V : ℝ) - 1)]
  have hpos_small : 0 < 1 - ε / (4 * (V : ℝ) ^ 2) := by
    have : ε / (4 * (V : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hq_nonneg : 0 ≤ ε / (4 * (V : ℝ) ^ 2) := by positivity
  have hscale_ge : 1 ≤ consensusScaleConst V ε := by
    rw [consensusScaleConst_def, Real.rpow_neg hpos_small.le, Real.rpow_two]
    exact (one_le_inv₀ (sq_pos_of_pos hpos_small)).mpr (by nlinarith)
  rcases eq_or_lt_of_le hV1 with hV | hV2
  · subst hV
    have hi0 : i = 0 := Subsingleton.elim i 0
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hi0 hj0
    have hrow := net.transitionMatrix_row_sum hnet.1 t s 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hrow
    rw [hrow]
    simp only [Nat.cast_one, inv_one, sub_self, abs_zero]
    rw [consensusScaleConst_def, uncondDecayRate_def]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (pow_nonneg (Real.rpow_nonneg (by linarith) _) _)
  · have hV2R : (2 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV2
    have hVcube : (2 : ℝ) ≤ (V : ℝ) ^ 3 := by
      have : (V : ℝ) ^ 3 = (V : ℝ) * (V : ℝ) ^ 2 := by ring
      nlinarith
    have hc₂0 : 0 ≤ 2 * ε / (V : ℝ) ^ 3 := by positivity
    have hc₂1 : 2 * ε / (V : ℝ) ^ 3 < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    have hc0 : 0 ≤ ε / (V : ℝ) ^ 3 := by positivity
    have hc1 : ε / (V : ℝ) ^ 3 < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    have hsqrt : Real.sqrt (1 - 2 * ε / (V : ℝ) ^ 3) ≤ 1 - ε / (V : ℝ) ^ 3 := by
      have h := sqrt_one_sub_le_one_sub_half hc₂0 hc₂1.le
      have hhalf : (2 * ε / (V : ℝ) ^ 3) / 2 = ε / (V : ℝ) ^ 3 := by ring
      rwa [hhalf] at h
    have hΓ : Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - ε / (V : ℝ) ^ 3) ^ (-1 : ℝ) ≤
        consensusScaleConst V ε := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hV2) with hV2eq | hV3
      · subst hV2eq
        have hsqrt2 : Real.sqrt (1 - ((Nat.succ 1 : ℕ) : ℝ)⁻¹) ≤ 3 / 4 := by
          rw [Real.sqrt_le_iff]
          norm_num
        have hinv2 : (1 - ε / ((Nat.succ 1 : ℕ) : ℝ) ^ 3) ^ (-1 : ℝ) ≤ 8 / 7 := by
          rw [Real.rpow_neg_one]
          have hlo : (7 / 8 : ℝ) ≤ 1 - ε / ((Nat.succ 1 : ℕ) : ℝ) ^ 3 := by norm_num; linarith
          calc
            (1 - ε / ((Nat.succ 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ :=
              inv_anti₀ (by norm_num) hlo
            _ = 8 / 7 := by norm_num
        have hprod2 : Real.sqrt (1 - ((Nat.succ 1 : ℕ) : ℝ)⁻¹) *
            (1 - ε / ((Nat.succ 1 : ℕ) : ℝ) ^ 3) ^ (-1 : ℝ) ≤ 1 := by
          have hrpow_nn : 0 ≤ (1 - ε / ((Nat.succ 1 : ℕ) : ℝ) ^ 3) ^ (-1 : ℝ) :=
            Real.rpow_nonneg (by norm_num; linarith) (-1 : ℝ)
          nlinarith [Real.sqrt_nonneg (1 - ((Nat.succ 1 : ℕ) : ℝ)⁻¹)]
        exact le_trans hprod2 hscale_ge
      · have hV3R : (3 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV3
        have hsqrt_le : Real.sqrt (1 - (V : ℝ)⁻¹) ≤ 1 :=
          Real.sqrt_le_one.mpr (by linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (V : ℝ) by linarith)])
        have hsq_le : (1 - ε / (4 * (V : ℝ) ^ 2)) ^ 2 ≤ 1 - ε / (V : ℝ) ^ 3 := by
          have h16V : 16 * (V : ℝ) ^ 2 ≤ 7 * (V : ℝ) ^ 3 := by
            calc
              16 * (V : ℝ) ^ 2 ≤ 21 * (V : ℝ) ^ 2 := by nlinarith
              _ = 7 * (3 * (V : ℝ) ^ 2) := by ring
              _ ≤ 7 * ((V : ℝ) * (V : ℝ) ^ 2) := by
                nlinarith [sq_nonneg (V : ℝ)]
              _ = 7 * (V : ℝ) ^ 3 := by ring
          have hcmp : ε / (V : ℝ) ^ 3 ≤ 7 * ε / (16 * (V : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc
              ε * (16 * (V : ℝ) ^ 2) ≤ ε * (7 * (V : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_left h16V hε0.le
              _ = 7 * ε * (V : ℝ) ^ 3 := by ring
          have hq_le4 : ε / (4 * (V : ℝ) ^ 2) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have hexp : (1 - ε / (4 * (V : ℝ) ^ 2)) ^ 2 =
              1 - 2 * (ε / (4 * (V : ℝ) ^ 2)) + (ε / (4 * (V : ℝ) ^ 2)) ^ 2 := by ring
          have hq_sq : (ε / (4 * (V : ℝ) ^ 2)) ^ 2 ≤ (1 / 4) * (ε / (4 * (V : ℝ) ^ 2)) := by
            nlinarith
          have h74 : (7 / 4) * (ε / (4 * (V : ℝ) ^ 2)) = 7 * ε / (16 * (V : ℝ) ^ 2) := by ring
          linarith
        have hinv_le' : (1 - ε / (V : ℝ) ^ 3) ^ (-1 : ℝ) ≤ consensusScaleConst V ε := by
          rw [consensusScaleConst_def, Real.rpow_neg_one, Real.rpow_neg hpos_small.le,
            Real.rpow_two]
          exact inv_anti₀ (sq_pos_of_pos hpos_small) hsq_le
        calc
          Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - ε / (V : ℝ) ^ 3) ^ (-1 : ℝ) ≤
              1 * (1 - ε / (V : ℝ) ^ 3) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg (by linarith) _)
          _ = (1 - ε / (V : ℝ) ^ 3) ^ (-1 : ℝ) := one_mul _
          _ ≤ consensusScaleConst V ε := hinv_le'
    exact lemma_graph_flow_of_rate_bounds net hnet hc₂1 hc0 hc1 hsqrt hΓ le_rfl
      (fun r hr w ↦ block_variance_contraction_uncond net hnet hloops hr w) hs hst i j

/-- Exact paper decay bound (`\label{lem:graph_flow}`) with `consensusDecayRate V ε T =
(1 - ε / (4 V²))^{1/T}` valid for all `1 ≤ V ≤ 5` under `NetworkAssumptions` and
`HasSelfLoops`. -/
theorem lemma_graph_flow_exact {V : ℕ} [NeZero V] (net : TimeVaryingNetwork V)
    {ε : ℝ} {T : ℕ} (hnet : NetworkAssumptions net ε T) (hloops : HasSelfLoops net ε)
    (hV : V ≤ 5) {t s : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (i j : Fin V) :
    |net.transitionMatrix t s i j - (V : ℝ)⁻¹| ≤
      consensusScaleConst V ε * (consensusDecayRate V ε T) ^ (t - s) := by
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (NeZero.ne V)
  have hε0 : 0 < ε := hnet.2.1.1
  have hε1 : ε < 1 := hnet.2.1.2.1
  have hV1R : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
  have hVsq : (1 : ℝ) ≤ (V : ℝ) ^ 2 := by nlinarith [sq_nonneg ((V : ℝ) - 1)]
  have hc₂0 : 0 ≤ ε / (2 * (V : ℝ) ^ 2) := by positivity
  have hc₂1 : ε / (2 * (V : ℝ) ^ 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hc0 : 0 ≤ ε / (4 * (V : ℝ) ^ 2) := by positivity
  have hc1 : ε / (4 * (V : ℝ) ^ 2) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  have hpos : 0 < 1 - ε / (4 * (V : ℝ) ^ 2) := by linarith
  have hsqrt : Real.sqrt (1 - ε / (2 * (V : ℝ) ^ 2)) ≤ 1 - ε / (4 * (V : ℝ) ^ 2) := by
    have h := sqrt_one_sub_le_one_sub_half hc₂0 hc₂1.le
    have hhalf : (ε / (2 * (V : ℝ) ^ 2)) / 2 = ε / (4 * (V : ℝ) ^ 2) := by ring
    rwa [hhalf] at h
  have hsqrt_le : Real.sqrt (1 - (V : ℝ)⁻¹) ≤ 1 :=
    Real.sqrt_le_one.mpr (by linarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (V : ℝ) by linarith)])
  have hΓ : Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-1 : ℝ) ≤
      consensusScaleConst V ε := by
    have hinv : (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-1 : ℝ) ≤ consensusScaleConst V ε := by
      rw [consensusScaleConst_def, Real.rpow_neg_one, Real.rpow_neg hpos.le, Real.rpow_two]
      exact inv_anti₀ (sq_pos_of_pos hpos) (by nlinarith)
    calc
      Real.sqrt (1 - (V : ℝ)⁻¹) * (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-1 : ℝ) ≤
          1 * (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt_le (Real.rpow_nonneg hpos.le _)
      _ = (1 - ε / (4 * (V : ℝ) ^ 2)) ^ (-1 : ℝ) := one_mul _
      _ ≤ consensusScaleConst V ε := hinv
  exact lemma_graph_flow_of_rate_bounds net hnet hc₂1 hc0 hc1 hsqrt hΓ le_rfl
    (fun r hr w ↦ block_variance_contraction_small net hnet hloops hV hr w) hs hst i j

/-! ### 5. Counterexample without self-loops -/

/-- Periodic two-node swap matrix `!![0, 1; 1, 0]`. -/
private def twoNodeSwap : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

private lemma twoNodeSwap_mul_self : twoNodeSwap * twoNodeSwap = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twoNodeSwap, Matrix.mul_apply]

private lemma twoNodeSwap_transitionMatrix {t : ℕ} (ht : 1 ≤ t) :
    (⟨fun _ ↦ twoNodeSwap⟩ : TimeVaryingNetwork 2).transitionMatrix t 1 =
      if Odd t then twoNodeSwap else 1 := by
  induction t with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp ht) with rfl | hm
    · simp [TimeVaryingNetwork.transitionMatrix_self]
    · rw [TimeVaryingNetwork.transitionMatrix_succ _ (by omega), ih hm]
      by_cases hodd : Odd m
      · have heven : ¬ Odd (m + 1) := by rw [Nat.odd_iff] at hodd ⊢; omega
        simp [hodd, heven, twoNodeSwap_mul_self]
      · have hodd' : Odd (m + 1) := by rw [Nat.odd_iff] at hodd ⊢; omega
        simp [hodd, hodd']

/-- Counterexample demonstrating that `(G1)`–`(G3)` alone do not imply consensus convergence of
`φ(t, s)` without positive self-loops: the periodic two-node swap network satisfies
`NetworkAssumptions` with `ε = 1 / 2` and `T = 1`, yet `|φ(t, 1)_{0, 0} - 1 / 2| = 1 / 2` for
all `t ≥ 1` while the claimed upper bound `Γ γ^{t - 1}` converges to `0`. -/
theorem counterexample_graph_flow_no_self_loops :
    ∃ net : TimeVaryingNetwork 2,
      NetworkAssumptions net (1 / 2) 1 ∧
      (∀ t ≥ 1, |(net.transitionMatrix t 1) 0 0 - 1 / 2| = 1 / 2) ∧
      Filter.Tendsto
        (fun t : ℕ ↦ consensusScaleConst 2 (1 / 2) * (consensusDecayRate 2 (1 / 2) 1) ^ (t - 1))
        Filter.atTop (nhds 0) ∧
      consensusScaleConst 2 (1 / 2) * (consensusDecayRate 2 (1 / 2) 1) ^ (30 - 1) <
        |(net.transitionMatrix 30 1) 0 0 - 1 / 2| := by
  refine ⟨⟨fun _ ↦ twoNodeSwap⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro k _
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [twoNodeSwap]
      · fin_cases i <;> simp [twoNodeSwap]
      · fin_cases j <;> simp [twoNodeSwap]
    · refine ⟨by norm_num, by norm_num, fun k _ i j hpos ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [twoNodeSwap] at hpos ⊢ <;> norm_num
    · refine ⟨by omega, fun k _ i j ↦ ?_⟩
      have h01 : (0, 1) ∈ (⟨fun _ ↦ twoNodeSwap⟩ : TimeVaryingNetwork 2).edgeSet (k + 0) := by
        simp [TimeVaryingNetwork.edgeSet_def, twoNodeSwap]
      have h10 : (1, 0) ∈ (⟨fun _ ↦ twoNodeSwap⟩ : TimeVaryingNetwork 2).edgeSet (k + 0) := by
        simp [TimeVaryingNetwork.edgeSet_def, twoNodeSwap]
      have h01u : (0, 1) ∈ ⋃ τ ∈ Finset.range 1,
          (⟨fun _ ↦ twoNodeSwap⟩ : TimeVaryingNetwork 2).edgeSet (k + τ) :=
        Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), h01⟩
      have h10u : (1, 0) ∈ ⋃ τ ∈ Finset.range 1,
          (⟨fun _ ↦ twoNodeSwap⟩ : TimeVaryingNetwork 2).edgeSet (k + τ) :=
        Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), h10⟩
      fin_cases i <;> fin_cases j
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single h01u
      · exact Relation.ReflTransGen.single h10u
      · exact Relation.ReflTransGen.refl
  · intro t ht
    rw [twoNodeSwap_transitionMatrix ht]
    split_ifs
    · simp [twoNodeSwap]
    · simp
      norm_num
  · have hrate_val : consensusDecayRate 2 (1 / 2) 1 = 31 / 32 := by
      rw [consensusDecayRate_def]
      norm_num
    have htend : Filter.Tendsto (fun t : ℕ ↦ (31 / 32 : ℝ) ^ (t - 1)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (31 / 32 : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact h0.comp (Filter.tendsto_sub_atTop_nat 1)
    have hmul := htend.const_mul (consensusScaleConst 2 (1 / 2))
    rw [mul_zero] at hmul
    simpa only [hrate_val] using hmul
  · have hscale : consensusScaleConst 2 (1 / 2) = (32 / 31) ^ 2 := by
      rw [consensusScaleConst_def]
      norm_num
    have hrate_val : consensusDecayRate 2 (1 / 2) 1 = 31 / 32 := by
      rw [consensusDecayRate_def]
      norm_num
    rw [hscale, hrate_val, twoNodeSwap_transitionMatrix (by omega)]
    simp [Nat.odd_iff]
    norm_num

end Papers.arxiv_2408_11937
