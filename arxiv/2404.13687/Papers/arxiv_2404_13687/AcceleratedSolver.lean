module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Hausmann, "Faster Game Solving by
   Fixpoint Acceleration", arXiv:2404.13687, https://arxiv.org/abs/2404.13687, DOI:
   https://doi.org/10.4204/EPTCS.435.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_13687.DAGAttractor
public import Papers.arxiv_2404_13687.UniversalTrees
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Accelerated Parity Game Solving via DAG Attractors (Section 4, Lemma 5)

This module combines the DAG-attractor fixpoint characterization (`DAGAttractor.lean`, Section 4,
Equation (3)) with the universal-tree black-box oracle solver (`UniversalTrees.lean`) to formalize
Section 4, Lemma 5 (`main.tex:686-712`) of Daniel Hausmann,
*Faster Game Solving by Fixpoint Acceleration* (`arXiv:2404.13687`), proving every bound
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2404_13687.parityGameDAGOracleSolver`: the black-box oracle algorithm solving a
  parity game on the real nodes `RealNode W` via oracle queries to `dagAttractor`.

## Main results

* `Papers.arxiv_2404_13687.choose_add_le_pow`: `Nat.choose (d + h) h ≤ (h + 1) ^ d`.
* `Papers.arxiv_2404_13687.numLeaves_universalTree_le_real`:
  `((universalTree m h).numLeaves : ℝ) ≤ (m : ℝ) ^ (Real.logb 2 k + 1)` for `m ≥ 1`, `h + 1 ≤ k`,
  `2 ≤ k`.
* `Papers.arxiv_2404_13687.solveParityGameViaDAG_eq`: Section 4, Lemma 5 correctness — running
  `parityGameDAGOracleSolver` against `dagAttractor G W (2 * ((k + 1) / 2))` computes
  `{ v : RealNode W | v.val ∈ G.winningRegion }` exactly for every DAG `W`.
* `Papers.arxiv_2404_13687.solveParityGameViaDAG_queries_quasipoly`: Section 4, Lemma 5
  quasipolynomial query bound — at most `2 * m ^ (Real.logb 2 k + 3) ≤ 2 * m ^ (4 * Real.logb 2 k)`
  oracle calls to `DAttr_W` for `m ≥ 1`, `k ≥ 2`.
* `Papers.arxiv_2404_13687.solveParityGameViaDAG_queries_poly`: Section 4, Lemma 5 polynomial
  regime — at most `2 * m ^ 5` oracle calls to `DAttr_W` whenever `k < Real.logb 2 m`.
-/

public section

namespace Papers.arxiv_2404_13687

universe u

/-! ### Combinatorial and Asymptotic Bounds on Universal Trees -/

/-- Hockey-stick identity `choose (d + 1 + h) h = ∑ j ∈ range (h + 1), choose (d + j) j`. -/
private theorem choose_add_succ_eq_sum (d h : ℕ) :
    Nat.choose (d + 1 + h) h = ∑ j ∈ Finset.range (h + 1), Nat.choose (d + j) j := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : d + 1 + (h + 1) = (d + 1 + h) + 1 := by omega
    have h2 : d + 1 + h = d + (h + 1) := by omega
    rw [h1, Nat.choose_succ_succ, h2]

/-- Elementary binomial upper bound: `choose (d + h) h ≤ (h + 1) ^ d`. -/
theorem choose_add_le_pow (d h : ℕ) : Nat.choose (d + h) h ≤ (h + 1) ^ d := by
  induction d generalizing h with
  | zero => simp
  | succ d ih =>
    rw [choose_add_succ_eq_sum]
    calc ∑ j ∈ Finset.range (h + 1), Nat.choose (d + j) j
        ≤ ∑ _j ∈ Finset.range (h + 1), (h + 1) ^ d := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hle : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (ih j).trans (Nat.pow_le_pow_left (by omega) d)
      _ = (h + 1) * (h + 1) ^ d := by simp
      _ = (h + 1) ^ (d + 1) := by rw [pow_succ']

/-- Elementary binomial upper bound `choose (d + h) h ≤ 2 ^ (d + h)`. -/
theorem choose_add_le_two_pow (d h : ℕ) : Nat.choose (d + h) h ≤ 2 ^ (d + h) := by
  have hle := Finset.single_le_sum (f := fun i ↦ Nat.choose (d + h) i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega : h < d + h + 1))
  rwa [Nat.sum_range_choose] at hle

/-- Quasipolynomial real bound on `universalTree m h` leaves: for `m ≥ 1`, `k ≥ 2`, and
`h + 1 ≤ k`, `|L(T(m, h))| ≤ m ^ (log₂ k + 1)`. -/
theorem numLeaves_universalTree_le_real {m h k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hhk : h + 1 ≤ k) :
    ((universalTree m h).numLeaves : ℝ) ≤ (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 1) := by
  set d := Nat.log 2 m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow_le_m : ((2 : ℝ) ^ d) ≤ (m : ℝ) := by
    have hnat : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_nonneg : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
  have hnat_bound : (universalTree m h).numLeaves ≤ 2 ^ d * k ^ d := by
    calc (universalTree m h).numLeaves
        ≤ 2 ^ d * Nat.choose (d + h) h := numLeaves_universalTree_le hm h
      _ ≤ 2 ^ d * (h + 1) ^ d := Nat.mul_le_mul_left _ (choose_add_le_pow d h)
      _ ≤ 2 ^ d * k ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhk d)
  have hreal_bound : ((universalTree m h).numLeaves : ℝ) ≤ (2 : ℝ) ^ d * (k : ℝ) ^ d := by
    exact_mod_cast hnat_bound
  have hk_eq : (k : ℝ) ^ d = ((2 : ℝ) ^ d) ^ Real.logb 2 (k : ℝ) := by
    have h2 : (2 : ℝ) ^ Real.logb 2 (k : ℝ) = (k : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hk_pos
    calc (k : ℝ) ^ d
        = ((2 : ℝ) ^ Real.logb 2 (k : ℝ)) ^ d := by rw [h2]
      _ = (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (k : ℝ)) := by rw [mul_comm]
      _ = ((2 : ℝ) ^ (d : ℝ)) ^ Real.logb 2 (k : ℝ) := by rw [Real.rpow_mul (by norm_num)]
      _ = ((2 : ℝ) ^ d) ^ Real.logb 2 (k : ℝ) := by rw [Real.rpow_natCast]
  have hkd_le : (k : ℝ) ^ d ≤ (m : ℝ) ^ Real.logb 2 (k : ℝ) := by
    rw [hk_eq]
    exact Real.rpow_le_rpow hpow_pos.le hpow_le_m hlogk_nonneg
  calc ((universalTree m h).numLeaves : ℝ)
      ≤ (2 : ℝ) ^ d * (k : ℝ) ^ d := hreal_bound
    _ ≤ (m : ℝ) * (m : ℝ) ^ Real.logb 2 (k : ℝ) := by
        exact mul_le_mul hpow_le_m hkd_le (by positivity) hm_pos.le
    _ = (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 1) := by
        rw [Real.rpow_add hm_pos, Real.rpow_one, mul_comm]

/-- Polynomial bound on `universalTree m h` leaves when `h ≤ Nat.log 2 m`:
`|L(T(m, h))| ≤ m ^ 3`. -/
theorem numLeaves_universalTree_le_cube {m h : ℕ} (hm : 1 ≤ m) (hhl : h ≤ Nat.log 2 m) :
    (universalTree m h).numLeaves ≤ m ^ 3 := by
  set d := Nat.log 2 m
  have hpow_le_m : 2 ^ d ≤ m := Nat.pow_log_le_self 2 (by omega)
  calc (universalTree m h).numLeaves
      ≤ 2 ^ d * Nat.choose (d + h) h := numLeaves_universalTree_le hm h
    _ ≤ 2 ^ d * 2 ^ (d + h) := Nat.mul_le_mul_left _ (choose_add_le_two_pow d h)
    _ = 2 ^ (d + (d + h)) := by rw [← pow_add]
    _ ≤ 2 ^ (3 * d) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (2 ^ d) ^ 3 := by rw [mul_comm, pow_mul]
    _ ≤ m ^ 3 := Nat.pow_le_pow_left hpow_le_m 3

/-! ### Section 4, Lemma 5: Accelerated Parity Game Solving via DAG Attractors -/

section ParityGameTrick

variable {V : Type u}

/-- The oracle algorithm for Section 4, Lemma 5 (`main.tex:686-712`): solves a parity game
with priorities in `{1, ..., k}` on the real nodes `RealNode W` by querying the DAG-attractor
oracle `dagAttractor G W (2 * ((k + 1) / 2))`. -/
noncomputable def parityGameDAGOracleSolver (W : Set V) [Fintype (RealNode W)] (k : ℕ) :
    OracleComp (Fin (2 * ((k + 1) / 2)) → Set (RealNode W)) (Set (RealNode W))
      (Set (RealNode W)) :=
  solveNestedFixpointWithTree (U := RealNode W)
    (universalTree (Fintype.card (RealNode W)) ((k + 1) / 2))

/-- **Section 4, Lemma 5 (correctness, `main.tex:686-692`)**: For any finite serial parity game
`G` with priorities in `{1, ..., k}` and any DAG `W`, running `parityGameDAGOracleSolver W k`
against the DAG-attractor oracle computes `{ v : RealNode W | v.val ∈ G.winningRegion }`
exactly. -/
theorem solveParityGameViaDAG_eq [Finite V] (G : ParityGame V) (W : Set V)
    [Fintype (RealNode W)] (k : ℕ) (hser : G.arena.IsSerial) (hdag : IsDAG G.arena W)
    (hprio : ∀ v, 1 ≤ G.prio v ∧ G.prio v ≤ k) :
    (parityGameDAGOracleSolver W k).run (dagAttractor G W (2 * ((k + 1) / 2))) =
      { v : RealNode W | v.val ∈ G.winningRegion } := by
  have hlo : ∀ v, 1 ≤ G.prio v := fun v ↦ (hprio v).1
  have hhi : ∀ v, G.prio v ≤ 2 * ((k + 1) / 2) := fun v ↦ (hprio v).2.trans (by omega)
  unfold parityGameDAGOracleSolver
  rw [run_solveNestedFixpointWithTree_universalTree]
  ext v
  exact (mem_winningRegion_iff_mem_evalFixpoint_dagAttractor G hser hlo hhi hdag v).symm

/-- **Section 4, Lemma 5 (exact query count)**: `parityGameDAGOracleSolver W k` issues at most
`m² · 2^(⌊log₂ m⌋) · choose (⌊log₂ m⌋ + ⌈k/2⌉) ⌈k/2⌉ + m` queries to `DAttr_W`, where
`m = Fintype.card (RealNode W) ≥ 1`. -/
theorem solveParityGameViaDAG_queries_exact (G : ParityGame V) (W : Set V)
    [Fintype (RealNode W)] (k : ℕ) (hm : 1 ≤ Fintype.card (RealNode W)) :
    (parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) ≤
      Fintype.card (RealNode W) ^ 2 *
        (2 ^ Nat.log 2 (Fintype.card (RealNode W)) *
          Nat.choose (Nat.log 2 (Fintype.card (RealNode W)) + (k + 1) / 2) ((k + 1) / 2)) +
      Fintype.card (RealNode W) := by
  unfold parityGameDAGOracleSolver
  have h1 := queries_solveNestedFixpointWithTree_le (U := RealNode W)
    (universalTree (Fintype.card (RealNode W)) ((k + 1) / 2))
    (dagAttractor G W (2 * ((k + 1) / 2)))
  have h2 := numLeaves_universalTree_le hm ((k + 1) / 2)
  exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _)

/-- **Section 4, Lemma 5 (quasipolynomial query complexity, `main.tex:689`)**: For `m ≥ 1`
real nodes and `k ≥ 2` priorities, `parityGameDAGOracleSolver W k` performs at most
`2 * m ^ (Real.logb 2 k + 3)` (and hence at most `2 * m ^ (4 * Real.logb 2 k)`) calls to
`DAttr_W`. -/
theorem solveParityGameViaDAG_queries_quasipoly (G : ParityGame V) (W : Set V)
    [Fintype (RealNode W)] (k : ℕ) (hm : 1 ≤ Fintype.card (RealNode W)) (hk : 2 ≤ k) :
    ((parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) : ℝ) ≤
      2 * (Fintype.card (RealNode W) : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) ∧
    ((parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) : ℝ) ≤
      2 * (Fintype.card (RealNode W) : ℝ) ^ (4 * Real.logb 2 (k : ℝ)) := by
  set m := Fintype.card (RealNode W)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hhhk : (k + 1) / 2 + 1 ≤ k := by omega
  have hlogk_ge1 : 1 ≤ Real.logb 2 (k : ℝ) := by
    have h1 : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hk)
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hq_nat := queries_solveNestedFixpointWithTree_le (U := RealNode W)
    (universalTree m ((k + 1) / 2)) (dagAttractor G W (2 * ((k + 1) / 2)))
  have hq_real :
      ((parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) : ℝ) ≤
        (m : ℝ) ^ 2 * ((universalTree m ((k + 1) / 2)).numLeaves : ℝ) + (m : ℝ) := by
    unfold parityGameDAGOracleSolver
    exact_mod_cast hq_nat
  have hleaves := numLeaves_universalTree_le_real hm hk hhhk
  have hm_le_pow : (m : ℝ) ≤ (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) := by
    calc (m : ℝ)
        = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) :=
          Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith)
  have hbound1 :
      ((parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) : ℝ) ≤
        2 * (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) := by
    calc ((parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) : ℝ)
        ≤ (m : ℝ) ^ 2 * ((universalTree m ((k + 1) / 2)).numLeaves : ℝ) + (m : ℝ) := hq_real
      _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 1) + (m : ℝ) := by
          gcongr
      _ = (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) + (m : ℝ) := by
          have hpow : (m : ℝ) ^ (2 : ℕ) * (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 1) =
              (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) := by
            rw [← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_add hm_pos]
            congr 1
            norm_num
            ring
          rw [hpow]
      _ ≤ (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) + (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) := by
          gcongr
      _ = 2 * (m : ℝ) ^ (Real.logb 2 (k : ℝ) + 3) := by ring
  refine ⟨hbound1, hbound1.trans ?_⟩
  have hexp : Real.logb 2 (k : ℝ) + 3 ≤ 4 * Real.logb 2 (k : ℝ) := by linarith
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm_ge1 hexp) (by norm_num)

/-- **Section 4, Lemma 5 (polynomial regime, `main.tex:690-691`)**: If `k < log₂ m` (with
`m = Fintype.card (RealNode W) ≥ 1`), then `parityGameDAGOracleSolver W k` performs at most
`2 * m ^ 5` (polynomial in `m`) calls to `DAttr_W`. -/
theorem solveParityGameViaDAG_queries_poly (G : ParityGame V) (W : Set V)
    [Fintype (RealNode W)] (k : ℕ) (hm : 1 ≤ Fintype.card (RealNode W))
    (hk_lt : (k : ℝ) < Real.logb 2 (Fintype.card (RealNode W) : ℝ)) :
    (parityGameDAGOracleSolver W k).queries (dagAttractor G W (2 * ((k + 1) / 2))) ≤
      2 * Fintype.card (RealNode W) ^ 5 := by
  set m := Fintype.card (RealNode W)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2k_lt_m : 2 ^ k < m := by
    have h1 : (2 : ℝ) ^ (k : ℝ) < (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hk_lt
    rw [Real.rpow_logb (by norm_num) (by norm_num) hm_pos, Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hk_le_log : k ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) h2k_lt_m.le
  have hhl : (k + 1) / 2 ≤ Nat.log 2 m := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · omega
  have hq := queries_solveNestedFixpointWithTree_le (U := RealNode W)
    (universalTree m ((k + 1) / 2)) (dagAttractor G W (2 * ((k + 1) / 2)))
  have hleaves := numLeaves_universalTree_le_cube hm hhl
  have hm_le_m5 : m ≤ m ^ 5 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 5 := Nat.pow_le_pow_right hm (by omega)
  unfold parityGameDAGOracleSolver
  calc (solveNestedFixpointWithTree (U := RealNode W) (universalTree m ((k + 1) / 2))).queries
        (dagAttractor G W (2 * ((k + 1) / 2)))
      ≤ m ^ 2 * (universalTree m ((k + 1) / 2)).numLeaves + m := hq
    _ ≤ m ^ 2 * m ^ 3 + m := Nat.add_le_add_right (Nat.mul_le_mul_left _ hleaves) _
    _ = m ^ 5 + m := by ring
    _ ≤ m ^ 5 + m ^ 5 := Nat.add_le_add_left hm_le_m5 _
    _ = 2 * m ^ 5 := by ring

end ParityGameTrick

end Papers.arxiv_2404_13687
