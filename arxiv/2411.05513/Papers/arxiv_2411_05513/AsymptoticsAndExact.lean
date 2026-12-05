module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Brezovnik, Matthias Dehmer, Niko
   Tratnik, Petra Žigert Pleteršek, "On the Wiener-like root-indices of graphs",
   arXiv:2411.05513v1, https://arxiv.org/abs/2411.05513v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05513.CompleteCycleStar
public import Papers.arxiv_2411_05513.RootIndex
public import Papers.arxiv_2411_05513.WheelPath

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Asymptotic Convergence and Exact Root-Indices of Basic Graph Families

Formalizes the asymptotic convergence to $0$ of the Wiener, Schultz, Gutman, and edge-Wiener
root-indices for the five basic graph families $K_n$, $C_n$, $S_n$, $W_n$, and $P_n$, together
with the exact closed-form formulas for the Wiener, Schultz, and Gutman root-indices of the
complete graph $K_n$ ($n \ge 2$), from Brezovnik, Dehmer, Tratnik, and Žigert Pleteršek,
*On the Wiener-like root-indices of graphs* (`arXiv:2411.05513`).

All results are proved under standard Lean axioms.

## Main declarations

* `tendsto_wienerRootIndex_completeGraph`, `tendsto_schultzRootIndex_completeGraph`,
  `tendsto_gutmanRootIndex_completeGraph`, `tendsto_edgeWienerRootIndex_completeGraph`:
  convergence to $0$ of the four root-indices on complete graphs $K_n$.
* `tendsto_wienerRootIndex_cycleGraph`, `tendsto_schultzRootIndex_cycleGraph`,
  `tendsto_gutmanRootIndex_cycleGraph`, `tendsto_edgeWienerRootIndex_cycleGraph`:
  convergence to $0$ of the four root-indices on cycle graphs $C_n$.
* `tendsto_wienerRootIndex_starGraph`, `tendsto_schultzRootIndex_starGraph`,
  `tendsto_gutmanRootIndex_starGraph`, `tendsto_edgeWienerRootIndex_starGraph`:
  convergence to $0$ of the four root-indices on star graphs $S_n$.
* `tendsto_wienerRootIndex_wheelGraph`, `tendsto_schultzRootIndex_wheelGraph`,
  `tendsto_gutmanRootIndex_wheelGraph`, `tendsto_edgeWienerRootIndex_wheelGraph`:
  convergence to $0$ of the four root-indices on wheel graphs $W_n$.
* `tendsto_wienerRootIndex_pathGraph`, `tendsto_schultzRootIndex_pathGraph`,
  `tendsto_gutmanRootIndex_pathGraph`, `tendsto_edgeWienerRootIndex_pathGraph`:
  convergence to $0$ of the four root-indices on path graphs $P_n$.
* `wienerRootIndex_completeGraph`, `schultzRootIndex_completeGraph`,
  `gutmanRootIndex_completeGraph`, `prop_rootIndex_completeGraph`:
  exact root-index formulas for $K_n$ ($n \ge 2$).
-/

public section

namespace Papers.arxiv_2411_05513

open SimpleGraph Polynomial

/-! ### Shared connectivity, validity, and polynomial-coefficient helpers -/

private lemma one_le_natDegree_of_coeff_ne_zero {p : Polynomial ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hc : p.coeff d ≠ 0) : 1 ≤ p.natDegree :=
  hd.trans (Polynomial.le_natDegree_of_ne_zero hc)

private lemma hasPositiveRootPoly_hosoyaPoly_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    HasPositiveRootPoly (hosoyaPoly G) :=
  hasPositiveRootPoly_hosoyaPoly hG (Connected.edgeSet_nonempty_of_two_le_card hG (by omega))

private lemma hasPositiveRootPoly_schultzPoly_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    HasPositiveRootPoly (schultzPoly G) :=
  hasPositiveRootPoly_schultzPoly hG (Connected.edgeSet_nonempty_of_two_le_card hG (by omega))

private lemma hasPositiveRootPoly_gutmanPoly_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    HasPositiveRootPoly (gutmanPoly G) :=
  hasPositiveRootPoly_gutmanPoly hG (Connected.edgeSet_nonempty_of_two_le_card hG (by omega))

private lemma hasPositiveRootPoly_edgeHosoyaPoly_of_three_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hV : 3 ≤ Fintype.card V) :
    HasPositiveRootPoly (edgeHosoyaPoly G) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite _
  exact hasPositiveRootPoly_edgeHosoyaPoly hG (two_le_card_edgeSet_of_three_le_card hG hV)

private lemma connected_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact SimpleGraph.connected_top

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  have : NeZero n := ⟨by omega⟩
  have hreach0 : ∀ k : ℕ, (hk : k < n) →
      (SimpleGraph.cycleGraph n).Reachable 0 ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Reachable.refl 0
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep : (SimpleGraph.cycleGraph n).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
        have h1 : (⟨m, by omega⟩ : Fin n) + 1 = ⟨m + 1, hm⟩ := by
          ext
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hm]
        rw [← h1]
        exact TauCeti.cycleGraph_adj_add_one hn ⟨m, by omega⟩
      exact hprev.trans hstep.reachable
  refine ⟨fun u v ↦ ?_⟩
  exact (hreach0 u.val u.isLt).symm.trans (hreach0 v.val v.isLt)

private lemma connected_starGraph_option (n : ℕ) :
    (SimpleGraph.starGraph (none : Option (Fin n))).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hto : ∀ w : Option (Fin n),
      (SimpleGraph.starGraph (none : Option (Fin n))).Reachable w none := by
    rintro (_ | i)
    · exact Reachable.refl _
    · exact Adj.reachable (by simp [SimpleGraph.starGraph_adj])
  exact (hto u).trans (hto v).symm

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

private lemma coeff_zero_sum_range_X_pow {m : ℕ} (hm : 1 ≤ m) :
    (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℝ) ^ i).coeff 0 = 1 := by
  rw [coeff_finset_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [Polynomial.coeff_X_pow, Ne.symm hi0]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma coeff_sum_Icc_smul_X_pow {a b : ℕ} (f : ℕ → ℝ) {k : ℕ}
    (hk : k ∈ Finset.Icc a b) :
    (∑ i ∈ Finset.Icc a b, f i • (Polynomial.X : Polynomial ℝ) ^ i).coeff k = f k := by
  rw [coeff_finset_sum, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    simp [Polynomial.coeff_X_pow, Ne.symm hik]
  · intro h
    exact absurd hk h

private lemma coeff_one_hosoyaPoly_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (hosoyaPoly (SimpleGraph.cycleGraph n)).coeff 1 = (n : ℝ) := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [hosoyaPoly_cycleGraph_even hn heven, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_mul, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow]
    have h1 : 1 ≤ n / 2 - 1 := by
      obtain ⟨m, rfl⟩ := heven
      omega
    rw [coeff_zero_sum_range_X_pow h1, ite_eq_right_iff.mpr (by omega)]
    simp
  · rw [hosoyaPoly_cycleGraph_odd hn hodd, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_mul, coeff_zero_sum_range_X_pow (by omega)]
    simp

/-! ### Asymptotic convergence for complete graphs $K_n$ -/

/-- The Wiener root-index of the complete graph $K_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_wienerRootIndex_completeGraph :
    Filter.Tendsto (fun n ↦ wienerRootIndex (⊤ : SimpleGraph (Fin n)))
      Filter.atTop (nhds 0) := by
  simp_rw [wienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_hosoyaPoly_of_three_le
      (connected_completeGraph (by omega)) (by simpa using hn))
    (k := 1) le_rfl
    (p := (1 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 2 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [hosoyaPoly_completeGraph (by omega)]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, ite_true, smul_eq_mul, mul_one,
    Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The Schultz root-index of the complete graph $K_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_schultzRootIndex_completeGraph :
    Filter.Tendsto (fun n ↦ schultzRootIndex (⊤ : SimpleGraph (Fin n)))
      Filter.atTop (nhds 0) := by
  simp_rw [schultzRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_schultzPoly_of_three_le
      (connected_completeGraph (by omega)) (by simpa using hn))
    (k := 1) le_rfl
    (p := Polynomial.X ^ 3 - (2 : ℝ) • Polynomial.X ^ 2 + Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 3) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [schultzPoly_completeGraph (by omega)]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, ite_true, smul_eq_mul, mul_one,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- The Gutman root-index of the complete graph $K_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_gutmanRootIndex_completeGraph :
    Filter.Tendsto (fun n ↦ gutmanRootIndex (⊤ : SimpleGraph (Fin n)))
      Filter.atTop (nhds 0) := by
  simp_rw [gutmanRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_gutmanPoly_of_three_le
      (connected_completeGraph (by omega)) (by simpa using hn))
    (k := 1) le_rfl
    (p := (1 / 2 : ℝ) • Polynomial.X ^ 4 - (3 / 2 : ℝ) • Polynomial.X ^ 3 +
      (3 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 2 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 4) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [gutmanPoly_completeGraph (by omega)]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, ite_true, smul_eq_mul, mul_one,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X]
  ring

/-- The edge-Wiener root-index of the complete graph $K_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_edgeWienerRootIndex_completeGraph :
    Filter.Tendsto (fun n ↦ edgeWienerRootIndex (⊤ : SimpleGraph (Fin n)))
      Filter.atTop (nhds 0) := by
  simp_rw [edgeWienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_edgeHosoyaPoly_of_three_le
      (connected_completeGraph (by omega)) (by simpa using hn))
    (k := 1) le_rfl
    (p := (1 / 2 : ℝ) • Polynomial.X ^ 3 - (3 / 2 : ℝ) • Polynomial.X ^ 2 + Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 3) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [edgeHosoyaPoly_completeGraph (by omega)]
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, ite_true, smul_eq_mul, mul_one, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X]
  norm_num
  ring

/-! ### Asymptotic convergence for cycle graphs $C_n$ -/

/-- The Wiener root-index of the cycle graph $C_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_wienerRootIndex_cycleGraph :
    Filter.Tendsto (fun n ↦ wienerRootIndex (SimpleGraph.cycleGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [wienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_hosoyaPoly_of_three_le
      (connected_cycleGraph_of_three_le hn) (by simpa using hn))
    (k := 1) le_rfl (p := Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [coeff_one_hosoyaPoly_cycleGraph hn, Polynomial.eval_X]

/-- The Schultz root-index of the cycle graph $C_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_schultzRootIndex_cycleGraph :
    Filter.Tendsto (fun n ↦ schultzRootIndex (SimpleGraph.cycleGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [schultzRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_schultzPoly_of_three_le
      (connected_cycleGraph_of_three_le hn) (by simpa using hn))
    (k := 1) le_rfl (p := (4 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [schultzPoly_cycleGraph_eq hn, AddMonoidAlgebra.coeff_smul_apply,
    coeff_one_hosoyaPoly_cycleGraph hn, Polynomial.eval_smul, Polynomial.eval_X]

/-- The Gutman root-index of the cycle graph $C_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_gutmanRootIndex_cycleGraph :
    Filter.Tendsto (fun n ↦ gutmanRootIndex (SimpleGraph.cycleGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [gutmanRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_gutmanPoly_of_three_le
      (connected_cycleGraph_of_three_le hn) (by simpa using hn))
    (k := 1) le_rfl (p := (4 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [gutmanPoly_cycleGraph_eq hn, AddMonoidAlgebra.coeff_smul_apply,
    coeff_one_hosoyaPoly_cycleGraph hn, Polynomial.eval_smul, Polynomial.eval_X]

/-- The edge-Wiener root-index of the cycle graph $C_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_edgeWienerRootIndex_cycleGraph :
    Filter.Tendsto (fun n ↦ edgeWienerRootIndex (SimpleGraph.cycleGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [edgeWienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_edgeHosoyaPoly_of_three_le
      (connected_cycleGraph_of_three_le hn) (by simpa using hn))
    (k := 1) le_rfl (p := Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [edgeHosoyaPoly_cycleGraph_eq hn, coeff_one_hosoyaPoly_cycleGraph hn, Polynomial.eval_X]

/-! ### Asymptotic convergence for star graphs $S_n$ -/

/-- The Wiener root-index of the star graph $S_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_wienerRootIndex_starGraph :
    Filter.Tendsto (fun n ↦ wienerRootIndex (SimpleGraph.starGraph (none : Option (Fin n))))
      Filter.atTop (nhds 0) := by
  simp_rw [wienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_hosoyaPoly_of_three_le
      (connected_starGraph_option n) (by simp; omega))
    (k := 1) le_rfl (p := Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [hosoyaPoly_starGraph (by omega)]
  simp [Polynomial.coeff_X_pow]

/-- The Schultz root-index of the star graph $S_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_schultzRootIndex_starGraph :
    Filter.Tendsto (fun n ↦ schultzRootIndex (SimpleGraph.starGraph (none : Option (Fin n))))
      Filter.atTop (nhds 0) := by
  simp_rw [schultzRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_schultzPoly_of_three_le
      (connected_starGraph_option n) (by simp; omega))
    (k := 1) le_rfl (p := Polynomial.X ^ 2 + Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [schultzPoly_starGraph (by omega)]
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, ite_true, smul_eq_mul, mul_one, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X]
  norm_num
  ring

/-- The Gutman root-index of the star graph $S_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_gutmanRootIndex_starGraph :
    Filter.Tendsto (fun n ↦ gutmanRootIndex (SimpleGraph.starGraph (none : Option (Fin n))))
      Filter.atTop (nhds 0) := by
  simp_rw [gutmanRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_gutmanPoly_of_three_le
      (connected_starGraph_option n) (by simp; omega))
    (k := 1) le_rfl (p := Polynomial.X ^ 2)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega) (by simp [Polynomial.coeff_X_pow])) ?_
  intro n hn
  rw [gutmanPoly_starGraph (by omega)]
  simp [Polynomial.coeff_X_pow]

/-- The edge-Wiener root-index of the star graph $S_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_edgeWienerRootIndex_starGraph :
    Filter.Tendsto (fun n ↦ edgeWienerRootIndex (SimpleGraph.starGraph (none : Option (Fin n))))
      Filter.atTop (nhds 0) := by
  simp_rw [edgeWienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_edgeHosoyaPoly_of_three_le
      (connected_starGraph_option n) (by simp; omega))
    (k := 1) le_rfl
    (p := (1 / 2 : ℝ) • Polynomial.X ^ 2 - (1 / 2 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [edgeHosoyaPoly_starGraph (by omega)]
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, ite_true, smul_eq_mul, mul_one,
    Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-! ### Asymptotic convergence for wheel graphs $W_n$ -/

/-- The Wiener root-index of the wheel graph $W_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_wienerRootIndex_wheelGraph :
    Filter.Tendsto (fun n ↦ wienerRootIndex (SimpleGraph.wheelGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [wienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_hosoyaPoly_of_three_le
      (SimpleGraph.connected_wheelGraph n) (by simp; omega))
    (k := 1) le_rfl (p := (2 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [hosoyaPoly_wheelGraph hn]
  simp [Polynomial.coeff_X_pow]

/-- The Schultz root-index of the wheel graph $W_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_schultzRootIndex_wheelGraph :
    Filter.Tendsto (fun n ↦ schultzRootIndex (SimpleGraph.wheelGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [schultzRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_schultzPoly_of_three_le
      (SimpleGraph.connected_wheelGraph n) (by simp; omega))
    (k := 1) le_rfl (p := Polynomial.X ^ 2 + (9 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [schultzPoly_wheelGraph hn]
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, ite_true, smul_eq_mul, mul_one, Polynomial.eval_add,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X]
  norm_num
  ring

/-- The Gutman root-index of the wheel graph $W_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_gutmanRootIndex_wheelGraph :
    Filter.Tendsto (fun n ↦ gutmanRootIndex (SimpleGraph.wheelGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [gutmanRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_gutmanPoly_of_three_le
      (SimpleGraph.connected_wheelGraph n) (by simp; omega))
    (k := 1) le_rfl (p := (3 : ℝ) • Polynomial.X ^ 2 + (9 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [gutmanPoly_wheelGraph hn]
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, ite_true, smul_eq_mul, mul_one, Polynomial.eval_add,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X]
  norm_num
  ring

/-- The edge-Wiener root-index of the wheel graph $W_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_edgeWienerRootIndex_wheelGraph :
    Filter.Tendsto (fun n ↦ edgeWienerRootIndex (SimpleGraph.wheelGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [edgeWienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 5)
    (fun n hn ↦ hasPositiveRootPoly_edgeHosoyaPoly_of_three_le
      (SimpleGraph.connected_wheelGraph n) (by simp; omega))
    (k := 1) le_rfl (p := (1 / 2 : ℝ) • Polynomial.X ^ 2 + (5 / 2 : ℝ) • Polynomial.X)
    (one_le_natDegree_of_coeff_ne_zero (d := 2) (by omega)
      (by simp [Polynomial.coeff_X_pow, Polynomial.coeff_X])) ?_
  intro n hn
  rw [edgeHosoyaPoly_wheelGraph hn]
  simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X,
    Polynomial.coeff_X_pow, ite_true, smul_eq_mul, mul_one, Polynomial.eval_add,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X]
  norm_num
  ring

/-! ### Asymptotic convergence for path graphs $P_n$ -/

/-- The Wiener root-index of the path graph $P_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_wienerRootIndex_pathGraph :
    Filter.Tendsto (fun n ↦ wienerRootIndex (SimpleGraph.pathGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [wienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_hosoyaPoly_of_three_le
      (SimpleGraph.connected_pathGraph.mpr (by omega)) (by simpa using hn))
    (k := 1) le_rfl (p := Polynomial.X - 1)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl
      (by simp [Polynomial.coeff_one])) ?_
  intro n hn
  rw [hosoyaPoly_pathGraph hn,
    coeff_sum_Icc_smul_X_pow _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  simp

/-- The Schultz root-index of the path graph $P_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_schultzRootIndex_pathGraph :
    Filter.Tendsto (fun n ↦ schultzRootIndex (SimpleGraph.pathGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [schultzRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_schultzPoly_of_three_le
      (SimpleGraph.connected_pathGraph.mpr (by omega)) (by simpa using hn))
    (k := 1) le_rfl (p := (4 : ℝ) • Polynomial.X - Polynomial.C 6)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [schultzPoly_pathGraph hn, Polynomial.coeff_add,
    coeff_sum_Icc_smul_X_pow _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr (by omega)]
  simp only [Nat.cast_one, smul_eq_mul, mul_zero, add_zero, Polynomial.eval_sub,
    Polynomial.eval_smul, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- The Gutman root-index of the path graph $P_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_gutmanRootIndex_pathGraph :
    Filter.Tendsto (fun n ↦ gutmanRootIndex (SimpleGraph.pathGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [gutmanRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_gutmanPoly_of_three_le
      (SimpleGraph.connected_pathGraph.mpr (by omega)) (by simpa using hn))
    (k := 1) le_rfl (p := (4 : ℝ) • Polynomial.X - Polynomial.C 8)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [gutmanPoly_pathGraph hn, Polynomial.coeff_add,
    coeff_sum_Icc_smul_X_pow _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
    Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
  simp only [Nat.cast_one, add_zero, Polynomial.eval_sub, Polynomial.eval_smul,
    Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
  ring

/-- The edge-Wiener root-index of the path graph $P_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_edgeWienerRootIndex_pathGraph :
    Filter.Tendsto (fun n ↦ edgeWienerRootIndex (SimpleGraph.pathGraph n))
      Filter.atTop (nhds 0) := by
  simp_rw [edgeWienerRootIndex_def]
  refine tendsto_rootIndex_zero_of_eventually_coeff_eq_poly (N₀ := 3)
    (fun n hn ↦ hasPositiveRootPoly_edgeHosoyaPoly_of_three_le
      (SimpleGraph.connected_pathGraph.mpr (by omega)) (by simpa using hn))
    (k := 1) le_rfl (p := Polynomial.X - Polynomial.C 2)
    (one_le_natDegree_of_coeff_ne_zero (d := 1) le_rfl (by simp)) ?_
  intro n hn
  rw [edgeHosoyaPoly_pathGraph hn,
    coeff_sum_Icc_smul_X_pow _ (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
  simp only [Nat.cast_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-! ### Exact root-index formulas for complete graphs $K_n$ -/

private lemma rootIndex_smul_X {c : ℝ} (hc : 1 ≤ c) :
    rootIndex (c • (Polynomial.X : Polynomial ℝ)) = 1 / c := by
  have hQ : HasPositiveRootPoly (c • (Polynomial.X : Polynomial ℝ)) := by
    rw [hasPositiveRootPoly_iff]
    refine ⟨by simp, fun k ↦ ?_, by simp; linarith⟩
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X, smul_eq_mul]
    split_ifs <;> linarith
  refine rootIndex_eq_of_pos_root hQ (by positivity) ?_
  rw [modifiedPoly_eval, Polynomial.eval_smul, Polynomial.eval_X, smul_eq_mul]
  have hc0 : c ≠ 0 := by linarith
  field_simp
  ring

/-- Exact Wiener root-index of the complete graph $K_n$ ($n \ge 2$):
$\delta(H^*(K_n, x)) = \frac{2}{n(n - 1)}$. -/
theorem wienerRootIndex_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    wienerRootIndex (⊤ : SimpleGraph (Fin n)) = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by nlinarith
  rw [wienerRootIndex_def, hosoyaPoly_completeGraph (by omega),
    rootIndex_smul_X (by nlinarith)]
  field_simp

/-- Exact Schultz root-index of the complete graph $K_n$ ($n \ge 2$):
$\delta(Sc^*(K_n, x)) = \frac{1}{n(n - 1)^2}$. -/
theorem schultzRootIndex_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    schultzRootIndex (⊤ : SimpleGraph (Fin n)) = 1 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [schultzRootIndex_def, schultzPoly_completeGraph (by omega),
    rootIndex_smul_X (by nlinarith)]

/-- Exact Gutman root-index of the complete graph $K_n$ ($n \ge 2$):
$\delta(Gut^*(K_n, x)) = \frac{2}{n(n - 1)^3}$. -/
theorem gutmanRootIndex_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    gutmanRootIndex (⊤ : SimpleGraph (Fin n)) = 2 / ((n : ℝ) * ((n : ℝ) - 1) ^ 3) := by
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hsq : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
  have hcube : (1 : ℝ) ≤ ((n : ℝ) - 1) ^ 3 := by nlinarith
  have hden : (n : ℝ) * ((n : ℝ) - 1) ^ 3 ≠ 0 := by nlinarith
  rw [gutmanRootIndex_def, gutmanPoly_completeGraph (by omega),
    rootIndex_smul_X (by nlinarith)]
  field_simp

/-- Combined exact formulas for the Wiener, Schultz, and Gutman root-indices of the complete
graph $K_n$ for $n \ge 2$. -/
theorem prop_rootIndex_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    wienerRootIndex (⊤ : SimpleGraph (Fin n)) = 2 / ((n : ℝ) * ((n : ℝ) - 1)) ∧
    schultzRootIndex (⊤ : SimpleGraph (Fin n)) = 1 / ((n : ℝ) * ((n : ℝ) - 1) ^ 2) ∧
    gutmanRootIndex (⊤ : SimpleGraph (Fin n)) = 2 / ((n : ℝ) * ((n : ℝ) - 1) ^ 3) :=
  ⟨wienerRootIndex_completeGraph hn, schultzRootIndex_completeGraph hn,
    gutmanRootIndex_completeGraph hn⟩

end Papers.arxiv_2411_05513

end
