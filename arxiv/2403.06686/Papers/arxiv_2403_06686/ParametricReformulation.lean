module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2403_06686.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Parametric Reformulation of the Non-Convex Relaxation

This module formalizes Section 3.1 of Kim and Lee (arXiv:2403.06686), introducing the parametric
weights `a_j(δ)`, profit-to-weight ratios `p_j(δ)`, tie-broken canonical variable sequence `τ(δ)`,
greedy continuous packing solutions `x(δ)` along permutations, and the surrogate fractional
knapsack problem `FK(δ*)`. It proves that any optimal solution of `FK(δ*)` is feasible and optimal
for the non-convex relaxation, that `x(δ*)` solves `FK(δ*)`, and consequently that the non-convex
relaxation is equivalent to the single-variable optimization problem `max_{δ ≥ 0} c^T x(δ)`.

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance.paramWeight`,
  `Papers.«arxiv-2403.06686».CKPInstance.zeroVarSet`,
  `Papers.«arxiv-2403.06686».CKPInstance.paramRatio`,
  `Papers.«arxiv-2403.06686».CKPInstance.tauKey`,
  `Papers.«arxiv-2403.06686».CKPInstance.tau`: parametric weights `a_j(δ)`, zero-variance index
  set `\bar{N}`, profit-to-weight ratios `p_j(δ)`, lexicographic tie-breaking key, and canonical
  item permutation `τ(δ)` with uniqueness (`eq_tau_of_strictMono_key`) and explicit order
  characterizations (`tau_lt_iff_of_pos`, `tau_zero_zeroVar_lt_nonZeroVar`).
* `Papers.«arxiv-2403.06686».CKPInstance.critIdx`,
  `Papers.«arxiv-2403.06686».CKPInstance.critTheta`,
  `Papers.«arxiv-2403.06686».CKPInstance.greedyPack`,
  `Papers.«arxiv-2403.06686».CKPInstance.paramSol`: critical split index `t`, fractional fill value
  `θ*` (characterized both as the least root of the associated quadratic equation and via exact
  capacity saturation), greedy continuous packing along any permutation, and parametric solution
  `x(δ) = greedyPack (τ(δ))`.
* `Papers.«arxiv-2403.06686».CKPInstance.fkCap`,
  `Papers.«arxiv-2403.06686».CKPInstance.feasibleFK`,
  `Papers.«arxiv-2403.06686».CKPInstance.zFK`: surrogate fractional knapsack capacity, feasible
  region `\mathcal{P}_{FK}`, and optimal objective value `z_{FK}`.
* `Papers.«arxiv-2403.06686».CKPInstance.isMaxOn_feasibleNC_of_isMaxOn_feasibleFK`,
  `Papers.«arxiv-2403.06686».CKPInstance.paramSol_isMaxOn_feasibleFK`,
  `Papers.«arxiv-2403.06686».CKPInstance.paramSol_isMaxOn_feasibleNC`,
  `Papers.«arxiv-2403.06686».CKPInstance.obj_paramSol_le_obj_paramSol_varSum`,
  `Papers.«arxiv-2403.06686».CKPInstance.sSup_paramSol_eq_zNC`,
  `Papers.«arxiv-2403.06686».witnessInstance_sSup_paramSol_pos`: optimality transfer from `FK(δ*)`
  to `P_{NC}`, optimality of `x(δ*)` for `FK(δ*)` and `P_{NC}`, equivalence of the
  single-variable reformulation `NCR` over `δ ∈ [0, ∞)`, and concrete verification on
  `witnessInstance`.

## Source correspondence

Formalizes Section 3.1 of Junyoung Kim and Kyungsik Lee, arXiv:2403.06686:

* `\label{chap4:sec:algorithm}` (Section 3.1): `CKPInstance.paramWeight`, `CKPInstance.zeroVarSet`,
  `CKPInstance.paramRatio`, `CKPInstance.tauKey`, `CKPInstance.tau`, `CKPInstance.critIdx`,
  `CKPInstance.critTheta`, `CKPInstance.greedyPack`, `CKPInstance.paramSol`,
  `CKPInstance.paramSol_isMaxOn_feasibleNC`, `CKPInstance.obj_paramSol_le_obj_paramSol_varSum`,
  `CKPInstance.sSup_paramSol_eq_zNC`.
* `\label{FKconst1}`, `\label{FKconst2}`: `CKPInstance.fkCap`, `CKPInstance.feasibleFK`,
  `CKPInstance.zFK`.
* `\label{chap4:prop:surrogateknapsack}`: `CKPInstance.xStar_mem_feasibleFK`,
  `CKPInstance.feasibleFK_subset_feasibleNC`, `CKPInstance.zFK_eq_zNC`,
  `CKPInstance.isMaxOn_feasibleNC_of_isMaxOn_feasibleFK`.
* `\label{deltastaropt}`: `CKPInstance.paramSol_isMaxOn_feasibleFK`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2403_06686

namespace CKPInstance

section ParametricSequence

variable {n : ℕ} (P : CKPInstance n)

/-! ### Parametric weights, ratios, and canonical variable sequence `τ(δ)` -/

/-- The parametric item weight `a_j(δ)`, equal to `a_j` at `δ = 0` and
`a_j + (Φ⁻¹(ρ) / (2 √δ)) σ_j^2` otherwise. -/
noncomputable def paramWeight (δ : ℝ) (j : Fin n) : ℝ :=
  if δ = 0 then P.a j else P.a j + (P.phi / (2 * Real.sqrt δ)) * (P.σ j) ^ 2

/-- Definitional formula for `CKPInstance.paramWeight`. -/
theorem paramWeight_def (δ : ℝ) (j : Fin n) :
    P.paramWeight δ j =
      if δ = 0 then P.a j else P.a j + (P.phi / (2 * Real.sqrt δ)) * (P.σ j) ^ 2 := rfl

/-- At `δ = 0`, `P.paramWeight 0 j` equals the mean weight `P.a j`. -/
@[simp, grind =] theorem paramWeight_zero (j : Fin n) : P.paramWeight 0 j = P.a j := by
  simp [paramWeight_def]

/-- For `0 < δ`, `P.paramWeight δ j = P.a j + (P.phi / (2 * Real.sqrt δ)) * (P.σ j) ^ 2`. -/
theorem paramWeight_of_pos {δ : ℝ} (hδ : 0 < δ) (j : Fin n) :
    P.paramWeight δ j = P.a j + (P.phi / (2 * Real.sqrt δ)) * (P.σ j) ^ 2 := by
  rw [paramWeight_def, ite_eq_right hδ.ne']

/-- For every `δ ≥ 0` and item `j`, `P.paramWeight δ j` is strictly positive. -/
theorem paramWeight_pos {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin n) : 0 < P.paramWeight δ j := by
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · simpa using P.a_pos j
  · rw [P.paramWeight_of_pos hpos]
    have hterm : 0 ≤ (P.phi / (2 * Real.sqrt δ)) * (P.σ j) ^ 2 :=
      mul_nonneg (div_nonneg P.phi_nonneg (mul_pos zero_lt_two (Real.sqrt_pos.mpr hpos)).le)
        (sq_nonneg _)
    linarith [P.a_pos j]

/-- The subset `\bar{N} = {j ∈ N | σ_j = 0}` of items with zero weight variance. -/
noncomputable def zeroVarSet : Finset (Fin n) := Finset.univ.filter (fun j ↦ P.σ j = 0)

/-- Definitional formula for `CKPInstance.zeroVarSet`. -/
theorem zeroVarSet_def : P.zeroVarSet = Finset.univ.filter (fun j ↦ P.σ j = 0) := rfl

/-- Membership characterization for `CKPInstance.zeroVarSet`. -/
@[simp, grind =] theorem mem_zeroVarSet_iff {j : Fin n} : j ∈ P.zeroVarSet ↔ P.σ j = 0 := by
  simp [zeroVarSet_def]

/-- The parametric profit-to-weight ratio `p_j(δ) = c_j / a_j(δ)`. -/
noncomputable def paramRatio (δ : ℝ) (j : Fin n) : ℝ := P.c j / P.paramWeight δ j

/-- Definitional formula for `CKPInstance.paramRatio`. -/
theorem paramRatio_def (δ : ℝ) (j : Fin n) : P.paramRatio δ j = P.c j / P.paramWeight δ j := rfl

/-- At `δ = 0`, `P.paramRatio 0 j = P.c j / P.a j`. -/
@[simp, grind =] theorem paramRatio_zero (j : Fin n) : P.paramRatio 0 j = P.c j / P.a j := by
  simp [paramRatio_def]

/-- For every `δ ≥ 0` and item `j`, the parametric ratio `P.paramRatio δ j` is strictly
positive. -/
theorem paramRatio_pos {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin n) : 0 < P.paramRatio δ j :=
  div_pos (P.c_pos j) (P.paramWeight_pos hδ j)

/-- Lexicographic sorting key defining the canonical item sequence `τ(δ)`:
at `δ = 0`, zero-variance items (`σ_j = 0`) precede positive-variance items (`σ_j ≠ 0`);
items are then ordered by descending `p_j(δ)`, with ties broken by descending `σ_j^2 / c_j`
and finally by ascending index `j : Fin n`. -/
noncomputable def tauKey (δ : ℝ) (j : Fin n) : ℕ ×ₗ ℝᵒᵈ ×ₗ ℝᵒᵈ ×ₗ Fin n :=
  toLex (if δ = 0 ∧ P.σ j ≠ 0 then 1 else 0,
    toLex (OrderDual.toDual (P.paramRatio δ j),
      toLex (OrderDual.toDual ((P.σ j) ^ 2 / P.c j), j)))

/-- Definitional formula for `CKPInstance.tauKey`. -/
theorem tauKey_def (δ : ℝ) (j : Fin n) :
    P.tauKey δ j =
      toLex (if δ = 0 ∧ P.σ j ≠ 0 then 1 else 0,
        toLex (OrderDual.toDual (P.paramRatio δ j),
          toLex (OrderDual.toDual ((P.σ j) ^ 2 / P.c j), j))) := rfl

/-- Because the final tie-breaker is the item index `j : Fin n`, `P.tauKey δ` is injective for
every `δ`. -/
theorem tauKey_injective (δ : ℝ) : Function.Injective (P.tauKey δ) := fun _ _ h ↦ by
  have h1 := (Prod.mk.inj (toLex.injective (by simpa only [tauKey_def] using h))).2
  exact (Prod.mk.inj (toLex.injective (Prod.mk.inj (toLex.injective h1)).2)).2

/-- The canonical parametric variable sequence `τ(δ) : Fin n ≃ Fin n` obtained by sorting items
according to `P.tauKey δ`. -/
noncomputable def tau (δ : ℝ) : Fin n ≃ Fin n := Tuple.sort (P.tauKey δ)

/-- Definitional formula for `CKPInstance.tau`. -/
theorem tau_def (δ : ℝ) : P.tau δ = Tuple.sort (P.tauKey δ) := rfl

/-- Along `P.tau δ`, the lexicographic key `P.tauKey δ` is strictly increasing. -/
theorem tau_strictMono_key (δ : ℝ) : StrictMono (P.tauKey δ ∘ P.tau δ) := by
  rw [tau_def]
  exact (Tuple.monotone_sort (P.tauKey δ)).strictMono_of_injective
    ((P.tauKey_injective δ).comp (Tuple.sort (P.tauKey δ)).injective)

/-- Uniqueness of `τ(δ)`: any permutation `σ : Fin n ≃ Fin n` along which `P.tauKey δ` is strictly
increasing coincides with `P.tau δ`. -/
theorem eq_tau_of_strictMono_key {δ : ℝ} (σ : Fin n ≃ Fin n)
    (hσ : StrictMono (P.tauKey δ ∘ σ)) : σ = P.tau δ := by
  rw [tau_def, Tuple.eq_sort_iff]
  exact ⟨hσ.monotone, fun _ _ _ heq ↦ le_of_eq (P.tauKey_injective δ heq)⟩

/-- Item `k` precedes item `l` in `P.tau δ` if and only if `P.tauKey δ k < P.tauKey δ l`. -/
theorem tau_symm_lt_iff {δ : ℝ} {k l : Fin n} :
    (P.tau δ).symm k < (P.tau δ).symm l ↔ P.tauKey δ k < P.tauKey δ l := by
  have h := (P.tau_strictMono_key δ).lt_iff_lt
    (a := (P.tau δ).symm k) (b := (P.tau δ).symm l)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h.symm

/-- Explicit order characterization of `τ(δ)` for `0 < δ`: item `k` precedes item `l` in `P.tau δ`
iff `k` has strictly larger `p(δ)`-ratio, or equal `p(δ)`-ratio and strictly larger `σ^2 / c`,
or both equal and `k < l`. -/
theorem tau_lt_iff_of_pos {δ : ℝ} (hδ : 0 < δ) {k l : Fin n} :
    (P.tau δ).symm k < (P.tau δ).symm l ↔
      P.paramRatio δ l < P.paramRatio δ k ∨
        (P.paramRatio δ l = P.paramRatio δ k ∧
          ((P.σ l) ^ 2 / P.c l < (P.σ k) ^ 2 / P.c k ∨
            ((P.σ l) ^ 2 / P.c l = (P.σ k) ^ 2 / P.c k ∧ k < l))) := by
  rw [P.tau_symm_lt_iff, tauKey_def, tauKey_def, ite_eq_right (fun h ↦ hδ.ne' h.1),
    ite_eq_right (fun h ↦ hδ.ne' h.1)]
  simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, true_and, false_or,
    OrderDual.toDual_lt_toDual, OrderDual.toDual.injective.eq_iff]
  tauto

/-- At `δ = 0`, every zero-variance item `k` (`P.σ k = 0`) precedes every positive-variance item
`l` (`P.σ l ≠ 0`) in `P.tau 0`. -/
theorem tau_zero_zeroVar_lt_nonZeroVar {k l : Fin n} (hk : P.σ k = 0) (hl : P.σ l ≠ 0) :
    (P.tau 0).symm k < (P.tau 0).symm l := by
  rw [P.tau_symm_lt_iff, tauKey_def, tauKey_def, ite_eq_right (by simp [hk]),
    ite_eq_left ⟨rfl, hl⟩, Prod.Lex.toLex_lt_toLex]
  exact Or.inl zero_lt_one

/-- For `0 < δ`, the parametric ratio `P.paramRatio δ` is nonincreasing along `P.tau δ`. -/
theorem antitone_paramRatio_comp_tau_of_pos {δ : ℝ} (hδ : 0 < δ) :
    Antitone (P.paramRatio δ ∘ P.tau δ) := fun i j hij ↦ by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hlt' : (P.tau δ).symm (P.tau δ i) < (P.tau δ).symm (P.tau δ j) := by simpa using hlt
    exact ((P.tau_lt_iff_of_pos hδ).mp hlt').elim (·.le) (·.1.le)

/-- At `δ = 0`, between any two positions inside `P.zeroVarSet`, `P.paramRatio 0` is
nonincreasing along `P.tau 0`. -/
theorem paramRatio_zero_tau_le_of_mem_zeroVarSet {i j : Fin n} (hij : i ≤ j)
    (hi : P.tau 0 i ∈ P.zeroVarSet) (hj : P.tau 0 j ∈ P.zeroVarSet) :
    P.paramRatio 0 (P.tau 0 j) ≤ P.paramRatio 0 (P.tau 0 i) := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hkey := P.tau_strictMono_key 0 hlt
    rw [Function.comp_apply, Function.comp_apply, tauKey_def, tauKey_def,
      ite_eq_right (by simp [P.mem_zeroVarSet_iff.mp hi]),
      ite_eq_right (by simp [P.mem_zeroVarSet_iff.mp hj]), Prod.Lex.toLex_lt_toLex] at hkey
    have hkey2 := (hkey.resolve_left (lt_irrefl 0)).2
    rw [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
      OrderDual.toDual.injective.eq_iff] at hkey2
    exact hkey2.elim (·.le) (fun h ↦ h.1.symm.le)

end ParametricSequence

section GreedyPacking

variable {n : ℕ} (P : CKPInstance n)

/-! ### Critical index, fractional fill value, and greedy continuous packing -/

/-- Along any enumeration `σ : Fin n ≃ Fin n`, the set of indices `k : Fin n` whose inclusive
prefix `chainPrefix σ k.succ` satisfies `b ≤ F(...)` is nonempty. -/
theorem critIdxFilter_nonempty (σ : Fin n ≃ Fin n) :
    (Finset.univ.filter (fun k : Fin n ↦ P.b ≤ P.F (chainPrefix σ k.succ))).Nonempty := by
  have hn : 0 < n := P.n_pos
  let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  refine ⟨kLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hsucc : kLast.succ = Fin.last n := Fin.ext (by simp [kLast]; omega)
  rw [hsucc, chainPrefix_last, P.F_def]
  exact (by simpa [P.phi_def] using P.sum_gt_b : P.b < _).le

/-- The critical split index `t ∈ Fin n` along an enumeration `σ : Fin n ≃ Fin n`, defined as the
smallest `k : Fin n` whose inclusive prefix `chainPrefix σ k.succ` satisfies `b ≤ F(...)`. -/
noncomputable def critIdx (σ : Fin n ≃ Fin n) : Fin n :=
  (Finset.univ.filter (fun k : Fin n ↦ P.b ≤ P.F (chainPrefix σ k.succ))).min'
    (P.critIdxFilter_nonempty σ)

/-- Definitional formula for `CKPInstance.critIdx`. -/
theorem critIdx_def (σ : Fin n ≃ Fin n) :
    P.critIdx σ =
      (Finset.univ.filter (fun k : Fin n ↦ P.b ≤ P.F (chainPrefix σ k.succ))).min'
        (P.critIdxFilter_nonempty σ) := rfl

/-- At `P.critIdx σ`, the inclusive prefix `chainPrefix σ (P.critIdx σ).succ` reaches or exceeds
the knapsack capacity `P.b` under `P.F`. -/
theorem b_le_F_critIdx_succ (σ : Fin n ≃ Fin n) :
    P.b ≤ P.F (chainPrefix σ (P.critIdx σ).succ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (P.critIdxFilter_nonempty σ))).2

/-- Every index `k` strictly preceding `P.critIdx σ` satisfies `P.F (chainPrefix σ k.succ) < P.b`.
-/
theorem F_lt_b_of_lt_critIdx {σ : Fin n ≃ Fin n} {k : Fin n} (hk : k < P.critIdx σ) :
    P.F (chainPrefix σ k.succ) < P.b := by
  by_contra! hge
  have hmem : k ∈ Finset.univ.filter (fun i : Fin n ↦ P.b ≤ P.F (chainPrefix σ i.succ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩
  exact hk.not_ge (Finset.min'_le _ k hmem)

/-- The strict prefix `chainPrefix σ (P.critIdx σ).castSucc` before the critical item has `F`-value
strictly less than `P.b`. -/
theorem F_critIdx_castSucc_lt_b (σ : Fin n ≃ Fin n) :
    P.F (chainPrefix σ (P.critIdx σ).castSucc) < P.b := by
  rcases Nat.eq_zero_or_pos (P.critIdx σ).val with h0 | hpos
  · rw [show (P.critIdx σ).castSucc = 0 from Fin.ext (by simp [h0]), chainPrefix_zero, P.F_empty]
    exact P.b_pos
  · let k : Fin n := ⟨(P.critIdx σ).val - 1, by omega⟩
    rw [← show k.succ = (P.critIdx σ).castSucc from Fin.ext (by simp [k]; omega)]
    exact P.F_lt_b_of_lt_critIdx (Fin.lt_def.mpr (by simp [k]; omega))

private noncomputable def prefixEval (σ : Fin n ≃ Fin n) (t : Fin n) (θ : ℝ) : ℝ :=
  ∑ j ∈ chainPrefix σ t.castSucc, P.a j + P.a (σ t) * θ +
    P.phi * Real.sqrt (∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2 + (P.σ (σ t)) ^ 2 * θ)

private lemma strictMono_prefixEval (σ : Fin n ≃ Fin n) (t : Fin n) :
    StrictMono (P.prefixEval σ t) := by
  intro u v huv
  dsimp only [prefixEval]
  have ha : P.a (σ t) * u < P.a (σ t) * v := mul_lt_mul_of_pos_left huv (P.a_pos (σ t))
  have hv_le : ∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2 + (P.σ (σ t)) ^ 2 * u ≤
      ∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2 + (P.σ (σ t)) ^ 2 * v := by gcongr
  have hsqrt : P.phi * Real.sqrt
        (∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2 + (P.σ (σ t)) ^ 2 * u) ≤
      P.phi * Real.sqrt
        (∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2 + (P.σ (σ t)) ^ 2 * v) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_le) P.phi_nonneg
  linarith

private lemma continuous_prefixEval (σ : Fin n ≃ Fin n) (t : Fin n) :
    Continuous (P.prefixEval σ t) := by unfold prefixEval; fun_prop

private lemma prefixEval_zero (σ : Fin n ≃ Fin n) (t : Fin n) :
    P.prefixEval σ t 0 = P.F (chainPrefix σ t.castSucc) := by simp [prefixEval, P.F_def]

private lemma prefixEval_one (σ : Fin n ≃ Fin n) (t : Fin n) :
    P.prefixEval σ t 1 = P.F (chainPrefix σ t.succ) := by
  rw [prefixEval, mul_one, mul_one, P.F_def, chainPrefix_succ,
    Finset.sum_insert (notMem_chainPrefix_castSucc σ t),
    Finset.sum_insert (notMem_chainPrefix_castSucc σ t)]; ring_nf

private lemma exists_root_and_isLeast_quad (σ : Fin n ≃ Fin n) :
    ∃ θ₀ ∈ Set.Ioc (0 : ℝ) 1,
      P.prefixEval σ (P.critIdx σ) θ₀ = P.b ∧
      IsLeast {θ : ℝ |
        P.phi ^ 2 * ((∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, (P.σ j) ^ 2) +
          (P.σ (σ (P.critIdx σ))) ^ 2 * θ) =
          (P.b - (∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, P.a j) -
            P.a (σ (P.critIdx σ)) * θ) ^ 2} θ₀ := by
  let t := P.critIdx σ
  have h0 : P.prefixEval σ t 0 < P.b := by
    rw [P.prefixEval_zero]; exact P.F_critIdx_castSucc_lt_b σ
  have h1 : P.b ≤ P.prefixEval σ t 1 := by
    rw [P.prefixEval_one]; exact P.b_le_F_critIdx_succ σ
  obtain ⟨θ₀, hθ₀_Icc, hθ₀_eq⟩ := intermediate_value_Icc zero_le_one
    (P.continuous_prefixEval σ t).continuousOn ⟨h0.le, h1⟩
  have hθ₀_pos : 0 < θ₀ := by
    rcases eq_or_lt_of_le hθ₀_Icc.1 with rfl | hpos
    · exfalso; exact h0.ne hθ₀_eq
    · exact hpos
  refine ⟨θ₀, ⟨hθ₀_pos, hθ₀_Icc.2⟩, hθ₀_eq, ?_, ?_⟩
  · have hV_nonneg : 0 ≤ (∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) +
        (P.σ (σ t)) ^ 2 * θ₀ :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) hθ₀_pos.le)
    have hsub : P.b - (∑ j ∈ chainPrefix σ t.castSucc, P.a j) - P.a (σ t) * θ₀ =
        P.phi * Real.sqrt ((∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) +
          (P.σ (σ t)) ^ 2 * θ₀) := by
      dsimp only [prefixEval] at hθ₀_eq; linarith
    change P.phi ^ 2 * _ = _
    rw [hsub, mul_pow, Real.sq_sqrt hV_nonneg]
  · intro θ (hθ : P.phi ^ 2 * _ = _)
    by_contra! hlt
    have hrhs_θ₀ : 0 ≤ P.b - (∑ j ∈ chainPrefix σ t.castSucc, P.a j) - P.a (σ t) * θ₀ := by
      have heq : P.b - (∑ j ∈ chainPrefix σ t.castSucc, P.a j) - P.a (σ t) * θ₀ =
          P.phi * Real.sqrt ((∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) +
            (P.σ (σ t)) ^ 2 * θ₀) := by
        dsimp only [prefixEval] at hθ₀_eq; linarith
      rw [heq]
      exact mul_nonneg P.phi_nonneg (Real.sqrt_nonneg _)
    have hrhs_pos : 0 < P.b - (∑ j ∈ chainPrefix σ t.castSucc, P.a j) - P.a (σ t) * θ := by
      have hmul : P.a (σ t) * θ < P.a (σ t) * θ₀ := mul_lt_mul_of_pos_left hlt (P.a_pos (σ t))
      linarith
    have hsq_pos : 0 < P.phi ^ 2 * ((∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) +
        (P.σ (σ t)) ^ 2 * θ) := by
      rw [hθ]; exact sq_pos_of_pos hrhs_pos
    have hrad_pos : 0 < (∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) + (P.σ (σ t)) ^ 2 * θ := by
      by_contra! hle
      have hle' : P.phi ^ 2 * ((∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) +
          (P.σ (σ t)) ^ 2 * θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
      linarith
    have hsqrt_eq : P.phi * Real.sqrt ((∑ j ∈ chainPrefix σ t.castSucc, (P.σ j) ^ 2) +
        (P.σ (σ t)) ^ 2 * θ) =
        P.b - (∑ j ∈ chainPrefix σ t.castSucc, P.a j) - P.a (σ t) * θ := by
      have h1' := congrArg Real.sqrt hθ
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq P.phi_nonneg,
        Real.sqrt_sq hrhs_pos.le] at h1'
      exact h1'
    have heval_θ : P.prefixEval σ t θ = P.b := by
      dsimp only [prefixEval]; linarith
    exact (P.strictMono_prefixEval σ t hlt).ne (heval_θ.trans hθ₀_eq.symm)

/-- The fractional fill value `θ*` at the critical item `σ (P.critIdx σ)` along `σ`, defined as
the smallest real root of the associated quadratic capacity equation. -/
noncomputable def critTheta (σ : Fin n ≃ Fin n) : ℝ :=
  sInf {θ : ℝ |
    P.phi ^ 2 * ((∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, (P.σ j) ^ 2) +
      (P.σ (σ (P.critIdx σ))) ^ 2 * θ) =
      (P.b - (∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, P.a j) -
        P.a (σ (P.critIdx σ)) * θ) ^ 2}

/-- Definitional formula for `CKPInstance.critTheta`. -/
theorem critTheta_def (σ : Fin n ≃ Fin n) :
    P.critTheta σ =
      sInf {θ : ℝ |
        P.phi ^ 2 * ((∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, (P.σ j) ^ 2) +
          (P.σ (σ (P.critIdx σ))) ^ 2 * θ) =
          (P.b - (∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, P.a j) -
            P.a (σ (P.critIdx σ)) * θ) ^ 2} := rfl

private lemma critTheta_eq_of_isLeast {σ : Fin n ≃ Fin n} {θ₀ : ℝ}
    (hleast : IsLeast {θ : ℝ |
      P.phi ^ 2 * ((∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, (P.σ j) ^ 2) +
        (P.σ (σ (P.critIdx σ))) ^ 2 * θ) =
        (P.b - (∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, P.a j) -
          P.a (σ (P.critIdx σ)) * θ) ^ 2} θ₀) :
    P.critTheta σ = θ₀ :=
  le_antisymm (csInf_le ⟨θ₀, hleast.2⟩ hleast.1) (le_csInf ⟨θ₀, hleast.1⟩ hleast.2)

/-- `P.critTheta σ` is the least real solution of the quadratic capacity equation at `P.critIdx σ`.
-/
theorem isLeast_critTheta (σ : Fin n ≃ Fin n) :
    IsLeast {θ : ℝ |
      P.phi ^ 2 * ((∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, (P.σ j) ^ 2) +
        (P.σ (σ (P.critIdx σ))) ^ 2 * θ) =
        (P.b - (∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, P.a j) -
          P.a (σ (P.critIdx σ)) * θ) ^ 2} (P.critTheta σ) := by
  obtain ⟨θ₀, -, -, hleast⟩ := P.exists_root_and_isLeast_quad σ
  rwa [P.critTheta_eq_of_isLeast hleast]

/-- The fractional fill value `P.critTheta σ` lies in `(0, 1]`. -/
theorem critTheta_mem_Ioc (σ : Fin n ≃ Fin n) : P.critTheta σ ∈ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨θ₀, hIoc, -, hleast⟩ := P.exists_root_and_isLeast_quad σ
  rwa [P.critTheta_eq_of_isLeast hleast]

/-- Exact capacity saturation equation satisfied by `P.critTheta σ`. -/
theorem sum_add_critTheta_eq_b (σ : Fin n ≃ Fin n) :
    ∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, P.a j +
      P.a (σ (P.critIdx σ)) * P.critTheta σ +
      P.phi * Real.sqrt (∑ j ∈ chainPrefix σ (P.critIdx σ).castSucc, (P.σ j) ^ 2 +
        (P.σ (σ (P.critIdx σ))) ^ 2 * P.critTheta σ) = P.b := by
  obtain ⟨θ₀, -, heval, hleast⟩ := P.exists_root_and_isLeast_quad σ
  rwa [P.critTheta_eq_of_isLeast hleast]

/-- The greedy continuous packing vector along an enumeration `σ : Fin n ≃ Fin n`, setting items
before `P.critIdx σ` to `1`, the critical item `σ (P.critIdx σ)` to `P.critTheta σ`, and
subsequent items to `0`. -/
noncomputable def greedyPack (σ : Fin n ≃ Fin n) (i : Fin n) : ℝ :=
  if σ.symm i < P.critIdx σ then 1 else if σ.symm i = P.critIdx σ then P.critTheta σ else 0

/-- Definitional formula for `CKPInstance.greedyPack`. -/
theorem greedyPack_def (σ : Fin n ≃ Fin n) :
    P.greedyPack σ = fun i ↦
      if σ.symm i < P.critIdx σ then 1 else if σ.symm i = P.critIdx σ then P.critTheta σ else 0 :=
  rfl

/-- Pointwise formula for `CKPInstance.greedyPack`. -/
@[grind =] theorem greedyPack_apply (σ : Fin n ≃ Fin n) (i : Fin n) :
    P.greedyPack σ i =
      if σ.symm i < P.critIdx σ then 1 else if σ.symm i = P.critIdx σ then P.critTheta σ else 0 :=
  rfl

/-- Evaluation of `P.greedyPack σ` along the enumeration `σ`. -/
theorem greedyPack_sigma (σ : Fin n ≃ Fin n) (j : Fin n) :
    P.greedyPack σ (σ j) =
      if j < P.critIdx σ then 1 else if j = P.critIdx σ then P.critTheta σ else 0 := by
  simp [greedyPack_apply]

/-- For `j < P.critIdx σ`, `P.greedyPack σ (σ j) = 1`. -/
theorem greedyPack_sigma_of_lt {σ : Fin n ≃ Fin n} {j : Fin n} (hj : j < P.critIdx σ) :
    P.greedyPack σ (σ j) = 1 := by rw [P.greedyPack_sigma, ite_eq_left hj]

/-- At `P.critIdx σ`, `P.greedyPack σ (σ (P.critIdx σ)) = P.critTheta σ`. -/
@[simp, grind =] theorem greedyPack_sigma_critIdx (σ : Fin n ≃ Fin n) :
    P.greedyPack σ (σ (P.critIdx σ)) = P.critTheta σ := by simp [greedyPack_sigma]

/-- For `P.critIdx σ < j`, `P.greedyPack σ (σ j) = 0`. -/
theorem greedyPack_sigma_of_gt {σ : Fin n ≃ Fin n} {j : Fin n} (hj : P.critIdx σ < j) :
    P.greedyPack σ (σ j) = 0 := by
  rw [P.greedyPack_sigma, ite_eq_right hj.not_gt, ite_eq_right hj.ne']

/-- Every coordinate of `P.greedyPack σ` other than the critical item `σ (P.critIdx σ)` is binary
(`0` or `1`). -/
theorem greedyPack_eq_zero_or_one_of_ne (σ : Fin n ≃ Fin n) {i : Fin n}
    (hi : i ≠ σ (P.critIdx σ)) : P.greedyPack σ i = 0 ∨ P.greedyPack σ i = 1 := by
  have hne : σ.symm i ≠ P.critIdx σ := fun h ↦ hi (by rw [← h, σ.apply_symm_apply])
  rw [greedyPack_apply, ite_eq_right hne]
  by_cases hlt : σ.symm i < P.critIdx σ
  · exact Or.inr (ite_eq_left hlt)
  · exact Or.inl (ite_eq_right hlt)

private lemma sum_mul_of_prefix (σ : Fin n ≃ Fin n) (t : Fin n) (θ : ℝ) (w y : Fin n → ℝ)
    (hy : ∀ j : Fin n, y (σ j) = if j < t then 1 else if j = t then θ else 0) :
    ∑ i, w i * y i = ∑ i ∈ chainPrefix σ t.castSucc, w i + w (σ t) * θ := by
  rw [← Equiv.sum_comp σ (fun i ↦ w i * y i)]
  have hterm : ∀ j : Fin n, w (σ j) * y (σ j) =
      (if j < t then w (σ j) else 0) + (if j = t then w (σ t) * θ else 0) := fun j ↦ by
    rw [hy j]; rcases lt_trichotomy j t with hlt | rfl | hgt
    · simp [hlt, hlt.ne]
    · simp
    · simp [hgt.not_gt, hgt.ne']
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ t]
  simp only [Finset.mem_univ, ↓reduceIte]; congr 1
  rw [chainPrefix_def, Finset.sum_map, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- Weighted inner product against `P.greedyPack σ` decomposes into the prefix sum before
`P.critIdx σ` plus `P.critTheta σ` times the critical item weight. -/
theorem sum_mul_greedyPack (σ : Fin n ≃ Fin n) (w : Fin n → ℝ) :
    ∑ i, w i * P.greedyPack σ i =
      ∑ i ∈ chainPrefix σ (P.critIdx σ).castSucc, w i +
        w (σ (P.critIdx σ)) * P.critTheta σ :=
  sum_mul_of_prefix σ (P.critIdx σ) (P.critTheta σ) w (P.greedyPack σ) (P.greedyPack_sigma σ)

/-- For every permutation `σ`, `P.greedyPack σ` lies in `unitBox n`. -/
theorem greedyPack_mem_unitBox (σ : Fin n ≃ Fin n) : P.greedyPack σ ∈ unitBox n :=
  mem_unitBox_iff.mpr fun i ↦ by
    rw [greedyPack_apply]; have hθ := P.critTheta_mem_Ioc σ; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hθ.1.le, hθ.2⟩
    · exact ⟨le_rfl, zero_le_one⟩

/-- For every permutation `σ`, `P.greedyPack σ` saturates the non-convex constraint `g = b`. -/
@[simp, grind =] theorem g_greedyPack (σ : Fin n ≃ Fin n) : P.g (P.greedyPack σ) = P.b := by
  rw [P.g_def, P.varSum_def, P.sum_mul_greedyPack σ P.a,
    P.sum_mul_greedyPack σ (fun i ↦ (P.σ i) ^ 2)]
  exact P.sum_add_critTheta_eq_b σ

/-- For every permutation `σ`, `P.greedyPack σ` is feasible for the non-convex relaxation. -/
theorem greedyPack_mem_feasibleNC (σ : Fin n ≃ Fin n) : P.greedyPack σ ∈ P.feasibleNC :=
  P.mem_feasibleNC_iff.mpr ⟨P.greedyPack_mem_unitBox σ, (P.g_greedyPack σ).le⟩

/-- Uniqueness of greedy packing along `σ`: if `y` is a prefix vector along `σ` with fractional
entry `θ ∈ (0, 1]` at index `t` and satisfies `P.g y = P.b`, then `y = P.greedyPack σ`. -/
theorem eq_greedyPack_of_prefix_of_g_eq_b {σ : Fin n ≃ Fin n} {y : Fin n → ℝ}
    (hpref : ∃ t : Fin n, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
      ∀ j : Fin n, y (σ j) = if j < t then 1 else if j = t then θ else 0)
    (hg : P.g y = P.b) : y = P.greedyPack σ := by
  rcases hpref with ⟨t, θ, hθ, hy⟩
  have hgy : P.prefixEval σ t θ = P.b := by
    rw [← hg, P.g_def, P.varSum_def, sum_mul_of_prefix σ t θ P.a y hy,
      sum_mul_of_prefix σ t θ (fun i ↦ (P.σ i) ^ 2) y hy]; rfl
  have hcast_lt : P.F (chainPrefix σ t.castSucc) < P.b := by
    rw [← P.prefixEval_zero σ t, ← hgy]; exact P.strictMono_prefixEval σ t hθ.1
  have hsucc_ge : P.b ≤ P.F (chainPrefix σ t.succ) := by
    rw [← P.prefixEval_one σ t, ← hgy]; exact (P.strictMono_prefixEval σ t).monotone hθ.2
  have ht_eq : t = P.critIdx σ := by
    rcases lt_trichotomy t (P.critIdx σ) with hlt | rfl | hgt
    · exfalso; exact (P.F_lt_b_of_lt_critIdx hlt).not_ge hsucc_ge
    · rfl
    · exfalso
      have hsub := chainPrefix_mono σ (Fin.succ_le_castSucc_iff.mpr hgt)
      exact hcast_lt.not_ge ((P.b_le_F_critIdx_succ σ).trans (P.F_mono hsub))
  subst ht_eq
  have hθ_eq : θ = P.critTheta σ := (P.strictMono_prefixEval σ (P.critIdx σ)).injective
    (hgy.trans (P.sum_add_critTheta_eq_b σ).symm)
  subst hθ_eq; ext i
  rw [← σ.apply_symm_apply i, hy (σ.symm i), P.greedyPack_sigma]

/-- The parametric feasible solution `x(δ) = P.greedyPack (P.tau δ)` of the non-convex relaxation
associated with `δ ∈ ℝ`. -/
noncomputable def paramSol (δ : ℝ) : Fin n → ℝ := P.greedyPack (P.tau δ)

/-- Definitional formula for `CKPInstance.paramSol`. -/
theorem paramSol_def (δ : ℝ) : P.paramSol δ = P.greedyPack (P.tau δ) := rfl

/-- For every `δ`, `P.paramSol δ` belongs to `unitBox n`. -/
theorem paramSol_mem_unitBox (δ : ℝ) : P.paramSol δ ∈ unitBox n :=
  P.greedyPack_mem_unitBox (P.tau δ)

/-- For every `δ`, `P.paramSol δ` satisfies `P.g (P.paramSol δ) = P.b`. -/
@[simp, grind =] theorem g_paramSol (δ : ℝ) : P.g (P.paramSol δ) = P.b :=
  P.g_greedyPack (P.tau δ)

/-- For every `δ`, `P.paramSol δ` is feasible for the non-convex relaxation. -/
theorem paramSol_mem_feasibleNC (δ : ℝ) : P.paramSol δ ∈ P.feasibleNC :=
  P.greedyPack_mem_feasibleNC (P.tau δ)

end GreedyPacking

section SurrogateFK

variable {n : ℕ} (P : CKPInstance n)

/-! ### Surrogate fractional knapsack `FK(δ)` and single-variable NCR reformulation -/

private lemma g_eq_b_of_max {xStar : Fin n → ℝ} (hx : xStar ∈ P.feasibleNC)
    (hopt : IsMaxOn P.obj P.feasibleNC xStar) : P.g xStar = P.b := by
  rcases P.mem_feasibleNC_iff.mp hx with ⟨hbox, hgle⟩
  refine le_antisymm hgle ?_
  by_contra! hlt
  have hne_one : xStar ≠ 1 := fun h1 ↦ (P.g_one_gt_b).not_ge (h1 ▸ hgle)
  have hex_lt : ∃ j₀ : Fin n, xStar j₀ < 1 := by
    by_contra! hall
    apply hne_one
    ext j
    exact le_antisymm (mem_unitBox_iff.mp hbox j).2 (hall j)
  rcases hex_lt with ⟨j₀, hj₀⟩
  let f : ℝ → Fin n → ℝ := fun ε j ↦ xStar j + if j = j₀ then ε else 0
  have hf0 : f 0 = xStar := by ext j; simp [f]
  have hcont : Continuous (P.g ∘ f) := P.continuous_g.comp <| continuous_pi fun j ↦ by
    by_cases h : j = j₀
    · simpa only [f, ite_eq_left h] using (by fun_prop : Continuous fun ε ↦ xStar j + ε)
    · simpa only [f, ite_eq_right h, add_zero] using continuous_const
  have hopen : IsOpen {ε : ℝ | P.g (f ε) < P.b} := isOpen_lt hcont continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa [hf0] using hlt)
  let ε := min (δ / 2) (1 - xStar j₀)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (sub_pos.mpr hj₀)
  have hε_dist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have hf_box : f ε ∈ unitBox n := mem_unitBox_iff.mpr fun j ↦ by
    have hxj := mem_unitBox_iff.mp hbox j
    dsimp only [f]; split_ifs with h
    · subst h; exact ⟨by linarith [hxj.1], by linarith [min_le_right (δ / 2) (1 - xStar j)]⟩
    · simpa using hxj
  have hf_feas : f ε ∈ P.feasibleNC := P.mem_feasibleNC_iff.mpr ⟨hf_box, (hball hε_dist).le⟩
  have hobj_gt : P.obj xStar < P.obj (f ε) := by
    have hdiff : P.obj (f ε) = P.obj xStar + P.c j₀ * ε := by
      simp only [P.obj_def, f, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith [mul_pos (P.c_pos j₀) hε_pos]
  exact hobj_gt.not_ge (hopt hf_feas)

/-- The surrogate fractional knapsack capacity `b - (Φ⁻¹(ρ) / 2) √δ`. -/
noncomputable def fkCap (δ : ℝ) : ℝ := P.b - (P.phi / 2) * Real.sqrt δ

/-- Definitional formula for `CKPInstance.fkCap`. -/
theorem fkCap_def (δ : ℝ) : P.fkCap δ = P.b - (P.phi / 2) * Real.sqrt δ := rfl

/-- At `δ = 0`, `P.fkCap 0 = P.b`. -/
@[simp, grind =] theorem fkCap_zero : P.fkCap 0 = P.b := by simp [fkCap_def]

/-- The feasible set `\mathcal{P}_{FK}(δ)` of the surrogate fractional knapsack problem `FK(δ)`. -/
noncomputable def feasibleFK (δ : ℝ) : Set (Fin n → ℝ) :=
  {x ∈ unitBox n | ∑ j, P.paramWeight δ j * x j ≤ P.fkCap δ ∧
    (δ = 0 → ∀ j, j ∉ P.zeroVarSet → x j = 0)}

/-- Definitional formula for `CKPInstance.feasibleFK`. -/
theorem feasibleFK_def (δ : ℝ) :
    P.feasibleFK δ =
      {x ∈ unitBox n | ∑ j, P.paramWeight δ j * x j ≤ P.fkCap δ ∧
        (δ = 0 → ∀ j, j ∉ P.zeroVarSet → x j = 0)} := rfl

/-- Membership characterization for `CKPInstance.feasibleFK`. -/
@[simp, grind =] theorem mem_feasibleFK_iff {δ : ℝ} {x : Fin n → ℝ} :
    x ∈ P.feasibleFK δ ↔
      x ∈ unitBox n ∧ ∑ j, P.paramWeight δ j * x j ≤ P.fkCap δ ∧
        (δ = 0 → ∀ j, j ∉ P.zeroVarSet → x j = 0) := Iff.rfl

/-- The optimal objective value `z_{FK}(δ)` of the surrogate fractional knapsack problem `FK(δ)`.
-/
noncomputable def zFK (δ : ℝ) : ℝ := sSup (P.obj '' P.feasibleFK δ)

/-- Definitional formula for `CKPInstance.zFK`. -/
theorem zFK_def (δ : ℝ) : P.zFK δ = sSup (P.obj '' P.feasibleFK δ) := rfl

/-- For any optimal solution `xStar` of the non-convex relaxation, `xStar` satisfies the capacity
constraint of `FK(P.varSum xStar)` with equality. -/
theorem sum_paramWeight_mul_eq_fkCap {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleNC)
    (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    ∑ j, P.paramWeight (P.varSum xStar) j * xStar j = P.fkCap (P.varSum xStar) := by
  have hg : P.g xStar = P.b := P.g_eq_b_of_max hxStar hoptStar
  have hbox := (P.mem_feasibleNC_iff.mp hxStar).1
  have hδ : 0 ≤ P.varSum xStar := P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp hbox j).1
  rcases eq_or_lt_of_le hδ with hzero | hpos
  · rw [← hzero, P.fkCap_zero]
    simp only [paramWeight_zero]
    rw [P.g_def, ← hzero, Real.sqrt_zero, mul_zero, add_zero] at hg
    exact hg
  · have hsqrt_pos : 0 < Real.sqrt (P.varSum xStar) := Real.sqrt_pos.mpr hpos
    have hsum : ∑ j, P.paramWeight (P.varSum xStar) j * xStar j =
        ∑ j, P.a j * xStar j + (P.phi / (2 * Real.sqrt (P.varSum xStar))) * P.varSum xStar := by
      simp_rw [P.paramWeight_of_pos hpos, add_mul]
      rw [Finset.sum_add_distrib, P.varSum_def, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hhalf : (P.phi / (2 * Real.sqrt (P.varSum xStar))) * P.varSum xStar =
        (P.phi / 2) * Real.sqrt (P.varSum xStar) := by
      have hsq : P.varSum xStar = Real.sqrt (P.varSum xStar) * Real.sqrt (P.varSum xStar) :=
        (Real.mul_self_sqrt hpos.le).symm
      nth_rw 2 [hsq]
      field_simp [hsqrt_pos.ne']
    rw [hsum, hhalf, P.fkCap_def]
    rw [P.g_def] at hg
    linarith

/-- Any optimal solution `xStar` of the non-convex relaxation belongs to
`P.feasibleFK (P.varSum xStar)`. -/
theorem xStar_mem_feasibleFK {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleNC)
    (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    xStar ∈ P.feasibleFK (P.varSum xStar) := by
  have hbox := (P.mem_feasibleNC_iff.mp hxStar).1
  refine P.mem_feasibleFK_iff.mpr ⟨hbox, (P.sum_paramWeight_mul_eq_fkCap hxStar hoptStar).le, ?_⟩
  intro hδ j hj
  rw [P.mem_zeroVarSet_iff] at hj
  rw [P.varSum_def] at hδ
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (sq_nonneg _) (mem_unitBox_iff.mp hbox i).1)).mp hδ j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hterm_zero).resolve_left (pow_ne_zero 2 hj)

/-- For every `δ ≥ 0`, every solution feasible for the surrogate fractional knapsack `FK(δ)` is
feasible for the non-convex relaxation (`\mathcal{P}_{FK}(δ) ⊆ \mathcal{P}_{NC}`). -/
theorem feasibleFK_subset_feasibleNC {δ : ℝ} (hδ : 0 ≤ δ) :
    P.feasibleFK δ ⊆ P.feasibleNC := by
  intro x hx
  rcases P.mem_feasibleFK_iff.mp hx with ⟨hbox, hcap, hzero_cond⟩
  refine P.mem_feasibleNC_iff.mpr ⟨hbox, ?_⟩
  rcases eq_or_lt_of_le hδ with rfl | hpos
  · have hvar : P.varSum x = 0 := by
      rw [P.varSum_def]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j ∈ P.zeroVarSet
      · simp [P.mem_zeroVarSet_iff.mp hj]
      · simp [hzero_cond rfl j hj]
    rw [P.g_def, hvar, Real.sqrt_zero, mul_zero, add_zero]
    simpa using hcap
  · have hsqrt_δ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hpos
    have hd_nonneg : 0 ≤ P.varSum x := P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp hbox j).1
    have hsum : ∑ j, P.paramWeight δ j * x j =
        ∑ j, P.a j * x j + (P.phi / 2) * (P.varSum x / Real.sqrt δ) := by
      simp_rw [P.paramWeight_of_pos hpos, add_mul]
      rw [Finset.sum_add_distrib]; congr 1
      rw [P.varSum_def, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hsqrt_δ.ne']
    have hamgm : 2 * Real.sqrt (P.varSum x) ≤ P.varSum x / Real.sqrt δ + Real.sqrt δ := by
      have hsq : 0 ≤ (Real.sqrt (P.varSum x) - Real.sqrt δ) ^ 2 := sq_nonneg _
      rw [sub_sq, Real.sq_sqrt hd_nonneg, Real.sq_sqrt hpos.le] at hsq
      have hmul_le : 2 * Real.sqrt (P.varSum x) * Real.sqrt δ ≤
          P.varSum x + Real.sqrt δ * Real.sqrt δ := by rw [Real.mul_self_sqrt hpos.le]; linarith
      have hdiv := div_le_div_of_nonneg_right hmul_le hsqrt_δ.le
      rwa [mul_div_cancel_right₀ _ hsqrt_δ.ne', add_div,
        mul_div_cancel_right₀ _ hsqrt_δ.ne'] at hdiv
    have hphi_ineq : P.phi * Real.sqrt (P.varSum x) ≤
        (P.phi / 2) * (P.varSum x / Real.sqrt δ + Real.sqrt δ) := by
      linarith [mul_le_mul_of_nonneg_left hamgm (div_nonneg P.phi_nonneg zero_le_two)]
    rw [P.fkCap_def, hsum] at hcap; rw [P.g_def]; linarith

/-- For any optimal solution `xStar` of the non-convex relaxation, the optimal value of
`FK(P.varSum xStar)` equals `P.zNC`. -/
theorem zFK_eq_zNC {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleNC)
    (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    P.zFK (P.varSum xStar) = P.zNC := by
  have hbox := (P.mem_feasibleNC_iff.mp hxStar).1
  have hδ : 0 ≤ P.varSum xStar := P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp hbox j).1
  have hxFK : xStar ∈ P.feasibleFK (P.varSum xStar) := P.xStar_mem_feasibleFK hxStar hoptStar
  have hsub : P.feasibleFK (P.varSum xStar) ⊆ P.feasibleNC := P.feasibleFK_subset_feasibleNC hδ
  have hbdd : BddAbove (P.obj '' P.feasibleFK (P.varSum xStar)) :=
    ⟨P.zNC, by rintro _ ⟨y, hy, rfl⟩; exact P.obj_le_zNC (hsub hy)⟩
  rw [P.zFK_def]
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨P.obj xStar, xStar, hxFK, rfl⟩
      (by rintro _ ⟨y, hy, rfl⟩; exact P.obj_le_zNC (hsub hy))
  · rw [← (P.isMaxOn_feasibleNC_iff_obj_eq_zNC hxStar).mp hoptStar]
    exact le_csSup hbdd ⟨xStar, hxFK, rfl⟩

/-- Any optimal solution `xFK` of the surrogate fractional knapsack problem
`FK(P.varSum xStar)` is both feasible and optimal for the non-convex relaxation. -/
theorem isMaxOn_feasibleNC_of_isMaxOn_feasibleFK {xStar xFK : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hoptStar : IsMaxOn P.obj P.feasibleNC xStar)
    (hxFK : xFK ∈ P.feasibleFK (P.varSum xStar))
    (hoptFK : IsMaxOn P.obj (P.feasibleFK (P.varSum xStar)) xFK) :
    xFK ∈ P.feasibleNC ∧ IsMaxOn P.obj P.feasibleNC xFK := by
  have hbox := (P.mem_feasibleNC_iff.mp hxStar).1
  have hδ : 0 ≤ P.varSum xStar := P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp hbox j).1
  refine ⟨P.feasibleFK_subset_feasibleNC hδ hxFK, fun y hy ↦ ?_⟩
  exact (hoptStar hy).trans (hoptFK (P.xStar_mem_feasibleFK hxStar hoptStar))

private lemma exists_prefix_isMaxOn_feasibleFK {δ : ℝ} (hδ : 0 ≤ δ) (hC_pos : 0 < P.fkCap δ)
    (hx₀ : ∃ x₀ ∈ P.feasibleFK δ, ∑ i, P.paramWeight δ i * x₀ i = P.fkCap δ) :
    ∃ xFK ∈ P.feasibleFK δ, IsMaxOn P.obj (P.feasibleFK δ) xFK ∧
      ∃ t : Fin n, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ j : Fin n, xFK (P.tau δ j) = if j < t then 1 else if j = t then θ else 0 := by
  rcases hx₀ with ⟨x₀, hx₀_FK, hx₀_cap⟩
  have hx₀_box := (P.mem_feasibleFK_iff.mp hx₀_FK).1
  set τ := P.tau δ
  set w := P.paramWeight δ
  set C := P.fkCap δ
  have hw_pos : ∀ i, 0 < w i := fun i ↦ P.paramWeight_pos hδ i
  have hC_le_tot : C ≤ ∑ i : Fin n, w i := by
    rw [← hx₀_cap]
    exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp hx₀_box i).2 (hw_pos i).le).trans_eq
        (mul_one _)
  have hn : 0 < n := P.n_pos
  have hfilt_ne :
      (Finset.univ.filter (fun k : Fin n ↦ C ≤ ∑ i ∈ chainPrefix τ k.succ, w i)).Nonempty := by
    let kLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    refine ⟨kLast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hsucc : kLast.succ = Fin.last n := Fin.ext (by simp [kLast]; omega)
    rwa [hsucc, chainPrefix_last]
  let tFK : Fin n :=
    (Finset.univ.filter (fun k : Fin n ↦ C ≤ ∑ i ∈ chainPrefix τ k.succ, w i)).min' hfilt_ne
  have htFK_succ : C ≤ ∑ i ∈ chainPrefix τ tFK.succ, w i :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hfilt_ne)).2
  have htFK_lt : ∀ k : Fin n, k < tFK → ∑ i ∈ chainPrefix τ k.succ, w i < C := fun k hk ↦ by
    by_contra! hge
    exact hk.not_ge (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hge⟩))
  have htFK_cast : ∑ i ∈ chainPrefix τ tFK.castSucc, w i < C := by
    rcases Nat.eq_zero_or_pos tFK.val with h0 | hpos
    · rw [show tFK.castSucc = 0 from Fin.ext (by simp [h0]), chainPrefix_zero, Finset.sum_empty]
      exact hC_pos
    · let k : Fin n := ⟨tFK.val - 1, by omega⟩
      rw [← show k.succ = tFK.castSucc from Fin.ext (by simp [k]; omega)]
      exact htFK_lt k (Fin.lt_def.mpr (by simp [k]; omega))
  let θFK : ℝ := (C - ∑ i ∈ chainPrefix τ tFK.castSucc, w i) / w (τ tFK)
  have hθFK_Ioc : θFK ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨div_pos (sub_pos.mpr htFK_cast) (hw_pos (τ tFK)), (div_le_one (hw_pos (τ tFK))).mpr ?_⟩
    rw [chainPrefix_succ, Finset.sum_insert (notMem_chainPrefix_castSucc τ tFK)] at htFK_succ
    linarith
  let xFK : Fin n → ℝ := fun i ↦
    if τ.symm i < tFK then 1 else if τ.symm i = tFK then θFK else 0
  have hxFK_τ : ∀ j : Fin n, xFK (τ j) = if j < tFK then 1 else if j = tFK then θFK else 0 :=
    fun j ↦ by simp [xFK]
  have hxFK_sum : ∑ i, w i * xFK i = C := by
    rw [sum_mul_of_prefix τ tFK θFK w xFK hxFK_τ]
    exact (congrArg _ (mul_div_cancel₀ _ (hw_pos (τ tFK)).ne')).trans (add_sub_cancel _ _)
  have hxFK_box : xFK ∈ unitBox n := mem_unitBox_iff.mpr fun i ↦ by
    dsimp only [xFK]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hθFK_Ioc.1.le, hθFK_Ioc.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hzero_tFK : δ = 0 → ∀ i, i ∉ P.zeroVarSet → tFK < τ.symm i := by
    intro h0 i hi
    have hC_le_z : C ≤ ∑ k ∈ P.zeroVarSet, w k := by
      rw [← hx₀_cap, ← Finset.sum_subset (Finset.subset_univ P.zeroVarSet)]
      · exact Finset.sum_le_sum fun k _ ↦
          (mul_le_mul_of_nonneg_left (mem_unitBox_iff.mp hx₀_box k).2 (hw_pos k).le).trans_eq
            (mul_one _)
      · intro k _ hk; rw [(P.mem_feasibleFK_iff.mp hx₀_FK).2.2 h0 k hk, mul_zero]
    have hne_z : P.zeroVarSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hC_le_z; linarith
    rcases hne_z with ⟨k₀, hk₀⟩
    have hi_pos : 0 < (τ.symm i).val := by
      have hk₀_lt : τ.symm k₀ < τ.symm i := by
        simpa [τ, h0] using P.tau_zero_zeroVar_lt_nonZeroVar (P.mem_zeroVarSet_iff.mp hk₀)
          (mt P.mem_zeroVarSet_iff.mpr hi)
      omega
    let p : Fin n := ⟨(τ.symm i).val - 1, by omega⟩
    have hp_lt : p < τ.symm i := Fin.lt_def.mpr (by simp [p]; omega)
    have hsub_pref : P.zeroVarSet ⊆ chainPrefix τ p.succ := fun k hk ↦ by
      rw [mem_chainPrefix_iff]
      have hlt_k : τ.symm k < τ.symm i := by
        simpa [τ, h0] using P.tau_zero_zeroVar_lt_nonZeroVar (P.mem_zeroVarSet_iff.mp hk)
          (mt P.mem_zeroVarSet_iff.mpr hi)
      simp only [p, Fin.val_succ]; omega
    have hC_le_p : C ≤ ∑ k ∈ chainPrefix τ p.succ, w k :=
      hC_le_z.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_pref fun k _ _ ↦ (hw_pos k).le)
    exact (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hC_le_p⟩)).trans_lt hp_lt
  have hxFK_mem : xFK ∈ P.feasibleFK δ := by
    refine P.mem_feasibleFK_iff.mpr ⟨hxFK_box, hxFK_sum.le, fun h0 i hi ↦ ?_⟩
    have hlt := hzero_tFK h0 i hi; simp [xFK, hlt.not_gt, hlt.ne']
  refine ⟨xFK, hxFK_mem, fun y hy ↦ ?_, tFK, θFK, hθFK_Ioc, hxFK_τ⟩
  rcases P.mem_feasibleFK_iff.mp hy with ⟨hy_box, hy_cap, hy_zero⟩
  let r := P.paramRatio δ (τ tFK)
  have ht_z_of_zero : δ = 0 → τ tFK ∈ P.zeroVarSet := fun h0 ↦ by
    by_contra ht_nz
    exact lt_irrefl tFK (by simpa using hzero_tFK h0 (τ tFK) ht_nz)
  have hterm : ∀ j : Fin n, 0 ≤ (P.c (τ j) - r * w (τ j)) * (xFK (τ j) - y (τ j)) := fun j ↦ by
    have hyj := mem_unitBox_iff.mp hy_box (τ j)
    rcases lt_trichotomy j tFK with hlt | rfl | hgt
    · rw [hxFK_τ j, ite_eq_left hlt]
      have hrat : r ≤ P.paramRatio δ (τ j) := by
        rcases eq_or_lt_of_le hδ with h0 | hpos
        · have hj_z : τ j ∈ P.zeroVarSet := by
            by_contra hj_nz; exact (hzero_tFK h0.symm (τ j) hj_nz).not_gt (by simpa using hlt)
          simpa [r, τ, h0.symm] using P.paramRatio_zero_tau_le_of_mem_zeroVarSet hlt.le
            (by simpa [τ, h0.symm] using hj_z) (by simpa [τ, h0.symm] using ht_z_of_zero h0.symm)
        · exact P.antitone_paramRatio_comp_tau_of_pos hpos hlt.le
      rw [P.paramRatio_def] at hrat
      exact mul_nonneg (by linarith [(le_div_iff₀ (hw_pos (τ j))).mp hrat]) (sub_nonneg.mpr hyj.2)
    · have hcw : P.c (τ tFK) - r * w (τ tFK) = 0 := by
        dsimp only [r]; rw [P.paramRatio_def, div_mul_cancel₀ _ (hw_pos (τ tFK)).ne', sub_self]
      rw [hcw, zero_mul]
    · rw [hxFK_τ j, ite_eq_right hgt.not_gt, ite_eq_right hgt.ne']
      rcases eq_or_lt_of_le hδ with h0 | hpos
      · by_cases hj_z : τ j ∈ P.zeroVarSet
        · have hrat : P.paramRatio δ (τ j) ≤ r := by
            simpa [r, τ, h0.symm] using P.paramRatio_zero_tau_le_of_mem_zeroVarSet hgt.le
              (by simpa [τ, h0.symm] using ht_z_of_zero h0.symm) (by simpa [τ, h0.symm] using hj_z)
          rw [P.paramRatio_def] at hrat
          exact mul_nonneg_of_nonpos_of_nonpos
            (by linarith [(div_le_iff₀ (hw_pos (τ j))).mp hrat]) (by linarith [hyj.1])
        · rw [hy_zero h0.symm (τ j) hj_z, sub_self, mul_zero]
      · have hrat : P.paramRatio δ (τ j) ≤ r := P.antitone_paramRatio_comp_tau_of_pos hpos hgt.le
        rw [P.paramRatio_def] at hrat
        exact mul_nonneg_of_nonpos_of_nonpos
          (by linarith [(div_le_iff₀ (hw_pos (τ j))).mp hrat]) (by linarith [hyj.1])
  have hsum_nonneg : 0 ≤ ∑ i, (P.c i - r * w i) * (xFK i - y i) := by
    rw [← Equiv.sum_comp τ (fun i ↦ (P.c i - r * w i) * (xFK i - y i))]
    exact Finset.sum_nonneg fun j _ ↦ hterm j
  have hident : ∑ i, (P.c i - r * w i) * (xFK i - y i) =
      (P.obj xFK - P.obj y) - r * (∑ i, w i * xFK i - ∑ i, w i * y i) := by
    simp only [P.obj_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hident, hxFK_sum] at hsum_nonneg
  have hr_slack : 0 ≤ r * (C - ∑ i, w i * y i) :=
    mul_nonneg (P.paramRatio_pos hδ (τ tFK)).le (sub_nonneg.mpr hy_cap)
  change P.obj y ≤ P.obj xFK
  linarith

/-- For any optimal solution `xStar` of the non-convex relaxation, the parametric greedy solution
`P.paramSol (P.varSum xStar)` is feasible and optimal for the surrogate fractional knapsack problem
`FK(P.varSum xStar)`. -/
theorem paramSol_isMaxOn_feasibleFK {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    P.paramSol (P.varSum xStar) ∈ P.feasibleFK (P.varSum xStar) ∧
      IsMaxOn P.obj (P.feasibleFK (P.varSum xStar)) (P.paramSol (P.varSum xStar)) := by
  have hboxStar := (P.mem_feasibleNC_iff.mp hxStar).1
  have hδ : 0 ≤ P.varSum xStar := P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp hboxStar j).1
  have hxStar_cap := P.sum_paramWeight_mul_eq_fkCap hxStar hoptStar
  have hgStar : P.g xStar = P.b := P.g_eq_b_of_max hxStar hoptStar
  have hC_pos : 0 < P.fkCap (P.varSum xStar) := by
    have hne0 : xStar ≠ 0 := fun h0 ↦ P.b_pos.ne (by simpa [h0] using hgStar)
    have hex_pos : ∃ i₀ : Fin n, 0 < xStar i₀ := by
      by_contra! hall; apply hne0; ext i
      exact le_antisymm (hall i) (mem_unitBox_iff.mp hboxStar i).1
    rcases hex_pos with ⟨i₀, hi₀⟩
    rw [← hxStar_cap]
    exact lt_of_lt_of_le (mul_pos (P.paramWeight_pos hδ i₀) hi₀)
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (P.paramWeight_pos hδ i).le
        (mem_unitBox_iff.mp hboxStar i).1) (Finset.mem_univ i₀))
  obtain ⟨xFK, hxFK_mem, hxFK_opt, hpref⟩ := P.exists_prefix_isMaxOn_feasibleFK hδ hC_pos
    ⟨xStar, P.xStar_mem_feasibleFK hxStar hoptStar, hxStar_cap⟩
  have hxFK_NC := P.isMaxOn_feasibleNC_of_isMaxOn_feasibleFK hxStar hoptStar hxFK_mem hxFK_opt
  have hg_xFK : P.g xFK = P.b := P.g_eq_b_of_max hxFK_NC.1 hxFK_NC.2
  have heq : xFK = P.paramSol (P.varSum xStar) := by
    rw [P.paramSol_def]; exact P.eq_greedyPack_of_prefix_of_g_eq_b hpref hg_xFK
  exact heq ▸ ⟨hxFK_mem, hxFK_opt⟩

/-- For any optimal solution `xStar` of the non-convex relaxation, the parametric greedy solution
`P.paramSol (P.varSum xStar)` is an optimal solution of the non-convex relaxation. -/
theorem paramSol_isMaxOn_feasibleNC {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    IsMaxOn P.obj P.feasibleNC (P.paramSol (P.varSum xStar)) := by
  obtain ⟨hmemFK, hoptFK⟩ := P.paramSol_isMaxOn_feasibleFK hxStar hoptStar
  exact (P.isMaxOn_feasibleNC_of_isMaxOn_feasibleFK hxStar hoptStar hmemFK hoptFK).2

/-- For any optimal solution `xStar` of the non-convex relaxation and every parameter `δ : ℝ`,
`P.obj (P.paramSol δ) ≤ P.obj (P.paramSol (P.varSum xStar))`. -/
theorem obj_paramSol_le_obj_paramSol_varSum {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) (δ : ℝ) :
    P.obj (P.paramSol δ) ≤ P.obj (P.paramSol (P.varSum xStar)) :=
  P.paramSol_isMaxOn_feasibleNC hxStar hoptStar (P.paramSol_mem_feasibleNC δ)

/-- For any optimal solution `xStar` of the non-convex relaxation, `δ* = P.varSum xStar` lies in
`[0, ∞)` and maximizes the single-variable NCR objective `δ ↦ P.obj (P.paramSol δ)` on `[0, ∞)`.
-/
theorem varSum_isMaxOn_paramSol_Ici {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ P.feasibleNC) (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    P.varSum xStar ∈ Set.Ici (0 : ℝ) ∧
      IsMaxOn (fun δ ↦ P.obj (P.paramSol δ)) (Set.Ici (0 : ℝ)) (P.varSum xStar) :=
  ⟨P.varSum_nonneg fun j ↦ (mem_unitBox_iff.mp (P.mem_feasibleNC_iff.mp hxStar).1 j).1,
    fun δ _ ↦ P.obj_paramSol_le_obj_paramSol_varSum hxStar hoptStar δ⟩

/-- Single-variable NCR reformulation equivalence: the supremum of `P.obj (P.paramSol δ)` over
`δ ∈ [0, ∞)` equals the optimal objective value `P.zNC` of the non-convex relaxation. -/
theorem sSup_paramSol_eq_zNC :
    sSup ((fun δ ↦ P.obj (P.paramSol δ)) '' Set.Ici (0 : ℝ)) = P.zNC := by
  obtain ⟨xStar, hxStar, hoptStar⟩ := P.exists_isMaxOn_feasibleNC
  obtain ⟨hδ_mem, -⟩ := P.varSum_isMaxOn_paramSol_Ici hxStar hoptStar
  have hbdd : BddAbove ((fun δ ↦ P.obj (P.paramSol δ)) '' Set.Ici (0 : ℝ)) :=
    ⟨P.zNC, by rintro _ ⟨δ, -, rfl⟩; exact P.obj_le_zNC (P.paramSol_mem_feasibleNC δ)⟩
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨P.obj (P.paramSol 0), 0, (le_rfl : (0 : ℝ) ∈ Set.Ici 0), rfl⟩
      (by rintro _ ⟨δ, -, rfl⟩; exact P.obj_le_zNC (P.paramSol_mem_feasibleNC δ))
  · have hzNC : P.obj (P.paramSol (P.varSum xStar)) = P.zNC :=
      (P.isMaxOn_feasibleNC_iff_obj_eq_zNC (P.paramSol_mem_feasibleNC _)).mp
        (P.paramSol_isMaxOn_feasibleNC hxStar hoptStar)
    rw [← hzNC]
    exact le_csSup hbdd ⟨P.varSum xStar, hδ_mem, rfl⟩

/-- Any maximizer `δ ∈ [0, ∞)` of the single-variable NCR objective `q ↦ P.obj (P.paramSol q)`
yields an optimal solution `P.paramSol δ` of the non-convex relaxation. -/
theorem paramSol_isMaxOn_feasibleNC_of_isMaxOn_Ici {δ : ℝ} (hδ : δ ∈ Set.Ici (0 : ℝ))
    (hopt : IsMaxOn (fun q ↦ P.obj (P.paramSol q)) (Set.Ici (0 : ℝ)) δ) :
    IsMaxOn P.obj P.feasibleNC (P.paramSol δ) := by
  obtain ⟨xStar, hxStar, hoptStar⟩ := P.exists_isMaxOn_feasibleNC
  obtain ⟨hδStar_mem, hδStar_opt⟩ := P.varSum_isMaxOn_paramSol_Ici hxStar hoptStar
  have heq : P.obj (P.paramSol δ) = P.obj (P.paramSol (P.varSum xStar)) :=
    le_antisymm (hδStar_opt hδ) (hopt hδStar_mem)
  intro y hy
  exact (P.paramSol_isMaxOn_feasibleNC hxStar hoptStar hy).trans_eq heq.symm

end SurrogateFK

end CKPInstance

/-! ### Intended-domain verification on `witnessInstance` -/

/-- On the 3-item non-degenerate `witnessInstance`, the single-variable NCR reformulation
supremum equals `witnessInstance.zNC` and is strictly positive. -/
theorem witnessInstance_sSup_paramSol_pos :
    0 < sSup ((fun δ ↦ witnessInstance.obj (witnessInstance.paramSol δ)) '' Set.Ici (0 : ℝ)) := by
  rw [witnessInstance.sSup_paramSol_eq_zNC]
  exact witnessInstance.zOPT_pos.trans_le witnessInstance.zOPT_le_zNC

end Papers.arxiv_2403_06686
