module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matin Macktoobian, Zhan Shu, Qing Zhao,
   "Traffic Divergence Theory: An Analysis Formalism for Dynamic Networks", arXiv:2404.03066 (v1),
   https://arxiv.org/abs/2404.03066 (DOI: 10.1109/ACCESS.2024.3383436). Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2404_03066.Routing
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Traffic Divergence Theory: Routing Computational Complexity

Formalizes operation-count models, concrete finite-graph instance work bounds, and worst-case
computational complexity of the congestion-avoiding minimum-hop router on `SimpleGraph` networks
under standard Lean axioms (`arXiv:2404.03066v1`, Section 4.1 `\label{prop:cc}` and Appendix I
`\label{app:cc}` of `paper.tex`, vs. Lines 5–7 of `alg.pdf`):
- `rowVectorRouterOps`, `appendixIOps`, `matrixPowerRouterOps`: operation-count models for `1 × n`
  row-vector reachability propagation, literal per-hop candidate work, and `n` full `n × n`
  adjacency-matrix powers.
- `candidateSet_step_ops_le`, `router_instance_ops_le_rowVectorRouterOps`: concrete finite-graph
  operation bounds linking `candidateSet` and `phaseOneHopCount` to `rowVectorRouterOps`.
- `rowVectorRouterOps_isBigO_cube`, `appendixIOps_isBigO_cube`, `routerOps_maxDegree_isBigO_cube`,
  `matrixPowerRouterOps_isBigO_fourth`, `matrixPowerRouterOps_isTheta_fourth`,
  `not_matrixPowerRouterOps_isBigO_cube`: `O(n^3)` row-vector complexity vs. tight `Θ(n^4)` growth
  (and non-`O(n^3)` lower bound) for full `n × n` matrix-power materialization.
-/

public section

namespace Papers.arxiv_2404_03066

open SimpleGraph

section ComputationalComplexity

/-- Worst-case operation count of the congestion-avoiding router on an `n`-switch network with
maximum degree `maxDeg` under `1 × n` row-vector reachability propagation (`n * n ^ 2` operations)
followed by `n - 1` candidate-selection steps of cost `n * (maxDeg + 1) + 4`. -/
def rowVectorRouterOps (n maxDeg : ℕ) : ℕ :=
  n * n ^ 2 + (n - 1) * (n * (maxDeg + 1) + 4)

/-- Unapplied definitional expansion of `rowVectorRouterOps`. -/
theorem rowVectorRouterOps_def :
    rowVectorRouterOps = fun n maxDeg ↦ n * n ^ 2 + (n - 1) * (n * (maxDeg + 1) + 4) := by rfl

/-- Evaluation of `rowVectorRouterOps` at `(n, maxDeg)`. -/
@[simp, grind =]
theorem rowVectorRouterOps_apply (n maxDeg : ℕ) :
    rowVectorRouterOps n maxDeg = n * n ^ 2 + (n - 1) * (n * (maxDeg + 1) + 4) := by rfl

/-- Literal operation-count formula `n ^ 3 + (n - 1) * (maxDeg + 4)` combining an `n ^ 3`
first-phase budget with `n - 1` iterations of `maxDeg + 4` operations. -/
def appendixIOps (n maxDeg : ℕ) : ℕ :=
  n ^ 3 + (n - 1) * (maxDeg + 4)

/-- Unapplied definitional expansion of `appendixIOps`. -/
theorem appendixIOps_def :
    appendixIOps = fun n maxDeg ↦ n ^ 3 + (n - 1) * (maxDeg + 4) := by rfl

/-- Evaluation of `appendixIOps` at `(n, maxDeg)`. -/
@[simp, grind =]
theorem appendixIOps_apply (n maxDeg : ℕ) :
    appendixIOps n maxDeg = n ^ 3 + (n - 1) * (maxDeg + 4) := by rfl

/-- Worst-case operation count when up to `n` full `n × n` adjacency-matrix powers are computed
by standard `O(n ^ 3)` matrix multiplication before the `n - 1` backward routing iterations. -/
def matrixPowerRouterOps (n maxDeg : ℕ) : ℕ :=
  n * n ^ 3 + (n - 1) * (n * (maxDeg + 1) + 4)

/-- Unapplied definitional expansion of `matrixPowerRouterOps`. -/
theorem matrixPowerRouterOps_def :
    matrixPowerRouterOps = fun n maxDeg ↦ n * n ^ 3 + (n - 1) * (n * (maxDeg + 1) + 4) := by rfl

/-- Evaluation of `matrixPowerRouterOps` at `(n, maxDeg)`. -/
@[simp, grind =]
theorem matrixPowerRouterOps_apply (n maxDeg : ℕ) :
    matrixPowerRouterOps n maxDeg = n * n ^ 3 + (n - 1) * (n * (maxDeg + 1) + 4) := by rfl

/-- At any backward routing step `(cur, rem)` on `G : SimpleGraph V`, scanning `candidateSet` and
summing over `G.neighborFinset z` uses at most `Fintype.card V * (G.maxDegree + 1) + 4` ops. -/
theorem candidateSet_step_ops_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u cur : V) (rem : ℕ) :
    (∑ z ∈ candidateSet G u cur rem, ((G.neighborFinset z).card + 1)) + 4 ≤
      Fintype.card V * (G.maxDegree + 1) + 4 := by
  refine Nat.add_le_add_right ?_ 4
  calc
    ∑ z ∈ candidateSet G u cur rem, ((G.neighborFinset z).card + 1)
        ≤ ∑ _z ∈ candidateSet G u cur rem, (G.maxDegree + 1) :=
      Finset.sum_le_sum fun z _ ↦ Nat.add_le_add_right
        (G.card_neighborFinset_eq_degree z ▸ G.degree_le_maxDegree z) 1
    _ = (candidateSet G u cur rem).card * (G.maxDegree + 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card V * (G.maxDegree + 1) := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

/-- For reachable `(u, v)` on `G : SimpleGraph V`, the cost of `phaseOneHopCount G u v + 1` row
products and `phaseOneHopCount G u v` backward steps is at most `rowVectorRouterOps`. -/
theorem router_instance_ops_le_rowVectorRouterOps {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hr : G.Reachable u v) :
    (phaseOneHopCount G u v + 1) * (Fintype.card V) ^ 2 +
      phaseOneHopCount G u v * (Fintype.card V * (G.maxDegree + 1) + 4) ≤
      rowVectorRouterOps (Fintype.card V) G.maxDegree := by
  have hlt : phaseOneHopCount G u v < Fintype.card V := phaseOneHopCount_lt_card G hr
  rw [rowVectorRouterOps_apply]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
    (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hlt))

/-- Whenever `maxDeg n ≤ n` for all `n`, `rowVectorRouterOps n (maxDeg n)` is `O(n ^ 3)`. -/
theorem rowVectorRouterOps_isBigO_cube {maxDeg : ℕ → ℕ} (hdeg : ∀ n, maxDeg n ≤ n) :
    (fun n ↦ (rowVectorRouterOps n (maxDeg n) : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnat : rowVectorRouterOps n (maxDeg n) ≤ 7 * n ^ 3 := by
    have hd : maxDeg n ≤ n := hdeg n
    have hstep : n * (maxDeg n + 1) + 4 ≤ 6 * n ^ 2 := by nlinarith
    calc
      rowVectorRouterOps n (maxDeg n) = n * n ^ 2 + (n - 1) * (n * (maxDeg n + 1) + 4) := rfl
      _ ≤ n * n ^ 2 + n * (6 * n ^ 2) :=
        Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le n 1) hstep) _
      _ = 7 * n ^ 3 := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)]
  exact_mod_cast hnat

/-- Whenever `maxDeg n ≤ n` for all `n`, `appendixIOps n (maxDeg n)` is `O(n ^ 3)` as `n → ∞`. -/
theorem appendixIOps_isBigO_cube {maxDeg : ℕ → ℕ} (hdeg : ∀ n, maxDeg n ≤ n) :
    (fun n ↦ (appendixIOps n (maxDeg n) : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 3 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨6, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnat : appendixIOps n (maxDeg n) ≤ 6 * n ^ 3 := by
    have hd : maxDeg n ≤ n := hdeg n
    have hstep : maxDeg n + 4 ≤ 5 * n := by omega
    have hpow : 5 * n ^ 2 ≤ 5 * n ^ 3 := by
      calc 5 * n ^ 2 = 5 * n ^ 2 * 1 := by ring
        _ ≤ 5 * n ^ 2 * n := Nat.mul_le_mul_left _ hn
        _ = 5 * n ^ 3 := by ring
    calc
      appendixIOps n (maxDeg n) = n ^ 3 + (n - 1) * (maxDeg n + 4) := rfl
      _ ≤ n ^ 3 + n * (5 * n) := Nat.add_le_add_left (Nat.mul_le_mul (Nat.sub_le n 1) hstep) _
      _ = n ^ 3 + 5 * n ^ 2 := by ring
      _ ≤ n ^ 3 + 5 * n ^ 3 := Nat.add_le_add_left hpow _
      _ = 6 * n ^ 3 := by ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)]
  exact_mod_cast hnat

/-- On any sequence of simple graphs `G n : SimpleGraph (Fin n)`, both
`rowVectorRouterOps n (G n).maxDegree` and `appendixIOps n (G n).maxDegree` are `O(n ^ 3)`. -/
theorem routerOps_maxDegree_isBigO_cube (G : ∀ n, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj] :
    ((fun n ↦ (rowVectorRouterOps n (G n).maxDegree : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 3) ∧
    ((fun n ↦ (appendixIOps n (G n).maxDegree : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 3) := by
  have hdeg : ∀ n, (G n).maxDegree ≤ n := fun n ↦
    calc
      (G n).maxDegree ≤ Fintype.card (Fin n) :=
        (G n).maxDegree_le_of_forall_degree_le _ fun v ↦ ((G n).degree_lt_card_verts v).le
      _ = n := Fintype.card_fin n
  exact ⟨rowVectorRouterOps_isBigO_cube hdeg, appendixIOps_isBigO_cube hdeg⟩

/-- Whenever `maxDeg n ≤ n` for all `n`, full matrix-power materialization
`matrixPowerRouterOps n (maxDeg n)` is `O(n ^ 4)` as `n → ∞`. -/
theorem matrixPowerRouterOps_isBigO_fourth {maxDeg : ℕ → ℕ} (hdeg : ∀ n, maxDeg n ≤ n) :
    (fun n ↦ (matrixPowerRouterOps n (maxDeg n) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 4 := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨7, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnat : matrixPowerRouterOps n (maxDeg n) ≤ 7 * n ^ 4 := by
    have hd : maxDeg n ≤ n := hdeg n
    have hsub : n - 1 ≤ n := Nat.sub_le n 1
    have hstep : n * (maxDeg n + 1) + 4 ≤ 6 * n ^ 2 := by nlinarith
    have hpow : 6 * n ^ 3 ≤ 6 * n ^ 4 := by
      calc
        6 * n ^ 3 = 6 * n ^ 3 * 1 := by ring
        _ ≤ 6 * n ^ 3 * n := Nat.mul_le_mul_left _ hn
        _ = 6 * n ^ 4 := by ring
    calc
      matrixPowerRouterOps n (maxDeg n)
          = n * n ^ 3 + (n - 1) * (n * (maxDeg n + 1) + 4) := rfl
      _ ≤ n * n ^ 3 + n * (6 * n ^ 2) := Nat.add_le_add_left (Nat.mul_le_mul hsub hstep) _
      _ = n ^ 4 + 6 * n ^ 3 := by ring
      _ ≤ n ^ 4 + 6 * n ^ 4 := Nat.add_le_add_left hpow _
      _ = 7 * n ^ 4 := by ring
  have hreal : (matrixPowerRouterOps n (maxDeg n) : ℝ) ≤ 7 * (n : ℝ) ^ 4 := by
    exact_mod_cast hnat
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 4)]
  exact hreal

/-- Whenever `maxDeg n ≤ n` for all `n`, `matrixPowerRouterOps n (maxDeg n)` has exact tight order
`Θ(n ^ 4)` as `n → ∞`. -/
theorem matrixPowerRouterOps_isTheta_fourth {maxDeg : ℕ → ℕ} (hdeg : ∀ n, maxDeg n ≤ n) :
    (fun n ↦ (matrixPowerRouterOps n (maxDeg n) : ℝ)) =Θ[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 4 := by
  refine (matrixPowerRouterOps_isBigO_fourth hdeg).antisymm ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  have hnat : n ^ 4 ≤ matrixPowerRouterOps n (maxDeg n) := by
    rw [matrixPowerRouterOps_apply]
    have hpow : n ^ 4 = n * n ^ 3 := by ring
    omega
  have hreal : (n : ℝ) ^ 4 ≤ (matrixPowerRouterOps n (maxDeg n) : ℝ) := by
    exact_mod_cast hnat
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 4),
    Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
  exact hreal

/-- Quartic lower-bound disproof: for any nonnegative degree profile `d : ℕ → ℕ`, materializing
`n` full `n × n` matrix powers (`matrixPowerRouterOps n (d n)`) is *not* `O(n ^ 3)`. -/
theorem not_matrixPowerRouterOps_isBigO_cube (d : ℕ → ℕ) :
    ¬ ((fun n ↦ (matrixPowerRouterOps n (d n) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 3) := by
  intro hbigO
  rw [Asymptotics.isBigO_iff] at hbigO
  rcases hbigO with ⟨c, hc⟩
  rw [Filter.eventually_atTop] at hc
  rcases hc with ⟨N, hN⟩
  obtain ⟨M, hM⟩ := exists_nat_gt c
  let n : ℕ := max N (M + 1)
  have hnN : N ≤ n := le_max_left _ _
  have hnM : M + 1 ≤ n := le_max_right _ _
  have hbound := hN n hnN
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) 3)] at hbound
  have hlow_nat : n ^ 4 ≤ matrixPowerRouterOps n (d n) := by
    rw [matrixPowerRouterOps_apply]
    have hpow : n ^ 4 = n * n ^ 3 := by ring
    omega
  have hlow : (n : ℝ) ^ 4 ≤ (matrixPowerRouterOps n (d n) : ℝ) := by
    exact_mod_cast hlow_nat
  have hc_lt_n : c < (n : ℝ) :=
    lt_trans hM (by exact_mod_cast Nat.lt_of_succ_le hnM : (M : ℝ) < (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcube_pos : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos hn_pos 3
  have hstrict : c * (n : ℝ) ^ 3 < (n : ℝ) ^ 4 := by
    calc
      c * (n : ℝ) ^ 3 < (n : ℝ) * (n : ℝ) ^ 3 := mul_lt_mul_of_pos_right hc_lt_n hcube_pos
      _ = (n : ℝ) ^ 4 := by ring
  linarith

end ComputationalComplexity

end Papers.arxiv_2404_03066
