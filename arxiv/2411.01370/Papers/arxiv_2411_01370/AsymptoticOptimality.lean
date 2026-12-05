module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian Yu, Siqian Shen, "On the Value of
   Risk-Averse Multistage Stochastic Programming in Capacity Planning", arXiv:2411.01370,
   https://arxiv.org/abs/2411.01370v1, DOI: https://doi.org/10.1287/ijoc.2023.0396. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2411_01370.ApproximationAlgorithm
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Asymptotic Optimality of the Multistage Approximation Algorithm

This module formalizes the asymptotic optimality analysis of the iterative LP-rounding and
node-decomposition approximation algorithm for risk-averse multistage stochastic capacity planning
as the planning horizon grows under standard Lean axioms. We construct an explicit counterexample
under the literal Big-`O` upper-bound hypotheses of Corollary 2, establish asymptotic optimality
under linear demand growth and bounded-below operational costs (both uniformly and via
`Asymptotics.IsBigO`), and exhibit an expanding-market witness family satisfying all hypotheses
simultaneously.

## Main declarations

- `Papers.arxiv_2411_01370.corRatioCounterexampleParams`,
  `Papers.arxiv_2411_01370.exists_bigO_counterexample_cor_ratio`: concrete two-facility chain
  instance family showing that literal `O(·)` upper-bound assumptions allow Algorithm 1's
  approximation ratio to remain `15 / 14` for all horizons `T`.
- `Papers.arxiv_2411_01370.tendsto_approxAlg_ratio_one_of_linear_growth`,
  `Papers.arxiv_2411_01370.tendsto_approxAlg_ratio_one_of_isBigO`: repaired asymptotic optimality
  theorems showing convergence of Algorithm 1's approximation ratio to `1` as `T → ∞`.
- `Papers.arxiv_2411_01370.exists_expanding_market_witness_cor_ratio`: joint intended-domain
  expanding-market witness family simultaneously satisfying all asymptotic hypotheses and ratio
  convergence to `1`.

## Source correspondence

Source: Xian Yu and Siqian Shen, *On the Value of Risk-Averse Multistage Stochastic Programming in
Capacity Planning*, `arXiv:2411.01370v1` (`INFORMS-IJOC-Template.tex`):

- Section 4, Corollary 2 (`\label{cor:ratio}`, and Appendix B):
  `corRatioCounterexampleParams`, `exists_bigO_counterexample_cor_ratio`,
  `tendsto_approxAlg_ratio_one_of_linear_growth`, `tendsto_approxAlg_ratio_one_of_isBigO`,
  `exists_expanding_market_witness_cor_ratio`.

## Formalization Notes

In `arXiv:2411.01370v1`, Section 4, Corollary 2 (p. 17, lines 529–532, and Appendix B, lines
1472–1482), the asymptotic assumptions are written using Big-`O` upper-bound notation
(`f_{t,max} = O(1)`, `f_{t,min} = O(1)`, `c_{t,min} = O(1)`, and
`min_{n ∈ 𝒯_t} ∑_{j=1}^N d_{n,j} = O(t)` as `t → ∞`), whereas the proof divides an `O(T)` numerator
by a denominator requiring quadratic growth `Ω(T^2)` as described in the surrounding prose on p. 17
("the demand grows at least linearly when time increases"). Under literal `O(·)` upper bounds,
constant positive costs and demands satisfy all four hypotheses while the approximation ratio of
Algorithm 1 remains bounded away from `1` (`exists_bigO_counterexample_cor_ratio`). Replacing the
operational-cost and demand hypotheses by asymptotic lower bounds `1 = O(c_{t,min})` and
`t = O(d_{t,min})` yields asymptotic optimality (`tendsto_approxAlg_ratio_one_of_linear_growth`
and `tendsto_approxAlg_ratio_one_of_isBigO`).
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2411_01370

/-! ### Corollary 2: Big-O erratum counterexample, repaired asymptotic optimality, and witness -/

open Filter Asymptotics

/-- Concrete two-facility, one-customer chain instance family indexed by `T : ℕ` (horizon `T + 1`)
exhibiting constant positive costs and demands (`f_{t,max} = O(1)`, `f_{t,min} = O(1)`,
`c_{t,min} = O(1)`, `d_{t,min} = O(t)`) where Algorithm 1's approximation ratio remains `15 / 14`
for all `T`, illustrating why Corollary 2 requires asymptotic lower bounds on `c_{t,min}` and
`d_{t,min}`. -/
noncomputable def corRatioCounterexampleParams (T : ℕ) :
    StochCapacityParams (T + 1) 2 1 (chainScenarioTree (T + 1) (Nat.succ_pos T)) where
  hM := by decide
  hN := by decide
  maintCost := fun _ i ↦ if i = 0 then 10 else 6
  opCost := fun _ _ _ ↦ 1
  unitCap := fun _ i ↦ if i = 0 then 100 else 50
  demand := fun _ _ ↦ 50
  lam := fun _ ↦ 1 / 2
  alpha := fun _ ↦ 3 / 4
  maintCost_nonneg := fun _ i ↦ by fin_cases i <;> norm_num
  opCost_nonneg := fun _ _ _ ↦ by norm_num
  unitCap_pos := fun _ i ↦ by fin_cases i <;> norm_num
  demand_nonneg := fun _ _ ↦ by norm_num
  lam_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩
  alpha_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩

private lemma corRatio_stageCost_ge (T : ℕ) {x : Fin (T + 1) → Fin 2 → ℝ}
    {y : Fin (T + 1) → Fin 2 → Fin 1 → ℝ}
    (hy_dem : ∀ n j, ∑ i : Fin 2, y n i j = (corRatioCounterexampleParams T).demand n j)
    (hy_cap : ∀ n i, (corRatioCounterexampleParams T).reqCap n y i ≤
      ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, x m i)
    (hx_nn : ∀ n i, 0 ≤ x n i) (hy_nn : ∀ n i j, 0 ≤ y n i j) (n : Fin (T + 1)) :
    (110 : ℝ) / 2 ≤ (corRatioCounterexampleParams T).nodeStageCost x y n := by
  have hd : y n 0 0 + y n 1 0 = 50 := by
    simpa [corRatioCounterexampleParams, Fin.sum_univ_two] using hy_dem n 0
  have hc0 : (y n 0 0) / 100 ≤ ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n,
      x m 0 := by
    simpa [StochCapacityParams.reqCap_def, corRatioCounterexampleParams] using hy_cap n 0
  have hc1 : (y n 1 0) / 50 ≤ ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n,
      x m 1 := by
    simpa [StochCapacityParams.reqCap_def, corRatioCounterexampleParams] using hy_cap n 1
  have hsum_x0 : 0 ≤ ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, x m 0 :=
    Finset.sum_nonneg fun m _ ↦ hx_nn m 0
  have hsum_x1 : 0 ≤ ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, x m 1 :=
    Finset.sum_nonneg fun m _ ↦ hx_nn m 1
  have hy00 : 0 ≤ y n 0 0 := hy_nn n 0 0
  have hy10 : 0 ≤ y n 1 0 := hy_nn n 1 0
  simp only [StochCapacityParams.nodeStageCost_def, corRatioCounterexampleParams, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul]
  nlinarith

private lemma corRatio_int_stageCost_ge (T : ℕ) {x : Fin (T + 1) → Fin 2 → ℤ}
    {y : Fin (T + 1) → Fin 2 → Fin 1 → ℝ}
    (hy_dem : ∀ n j, ∑ i : Fin 2, y n i j = (corRatioCounterexampleParams T).demand n j)
    (hy_cap : ∀ n i, (corRatioCounterexampleParams T).reqCap n y i ≤
      ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, (x m i : ℝ))
    (hx_nn : ∀ n i, 0 ≤ x n i) (n : Fin (T + 1)) :
    (56 : ℝ) ≤ (corRatioCounterexampleParams T).nodeStageCost (fun m i ↦ (x m i : ℝ)) y n := by
  let tree := chainScenarioTree (T + 1) (Nat.succ_pos T)
  have hd : y n 0 0 + y n 1 0 = 50 := by
    simpa [corRatioCounterexampleParams, Fin.sum_univ_two] using hy_dem n 0
  have hc0 : (y n 0 0) / 100 ≤ ((∑ m ∈ tree.ancestors n, x m 0 : ℤ) : ℝ) := by
    have h0 := hy_cap n 0
    simp only [StochCapacityParams.reqCap_def, corRatioCounterexampleParams, Fin.sum_univ_one] at h0
    rw [Int.cast_sum]
    simpa [tree] using h0
  have hc1 : (y n 1 0) / 50 ≤ ((∑ m ∈ tree.ancestors n, x m 1 : ℤ) : ℝ) := by
    have h1 := hy_cap n 1
    simp only [StochCapacityParams.reqCap_def, corRatioCounterexampleParams, Fin.sum_univ_one] at h1
    rw [Int.cast_sum]
    simpa [tree] using h1
  set S0 : ℤ := ∑ m ∈ tree.ancestors n, x m 0
  set S1 : ℤ := ∑ m ∈ tree.ancestors n, x m 1
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun m _ ↦ hx_nn m 0
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun m _ ↦ hx_nn m 1
  have hcap_pos : (1 : ℤ) ≤ S0 + S1 := by
    by_contra! hle
    have hS00 : S0 = 0 := by omega
    have hS10 : S1 = 0 := by omega
    rw [hS00, Int.cast_zero] at hc0; rw [hS10, Int.cast_zero] at hc1
    linarith
  have hS0r : (0 : ℝ) ≤ S0 := by exact_mod_cast hS0_nn
  have hS1r : (0 : ℝ) ≤ S1 := by exact_mod_cast hS1_nn
  have h1r : (1 : ℝ) ≤ (S0 : ℝ) + (S1 : ℝ) := by exact_mod_cast hcap_pos
  have hmaint : (6 : ℝ) ≤ 10 * (S0 : ℝ) + 6 * (S1 : ℝ) := by nlinarith
  simp only [StochCapacityParams.nodeStageCost_def, corRatioCounterexampleParams, Fin.sum_univ_two,
    Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, ← Int.cast_sum]
  change 56 ≤ 10 * (S0 : ℝ) + 6 * (S1 : ℝ) + (y n 0 0 + y n 1 0)
  linarith

private lemma corRatio_treeECRMObj_eq_sum (T : ℕ) (x : Fin (T + 1) → Fin 2 → ℝ)
    (y : Fin (T + 1) → Fin 2 → Fin 1 → ℝ) :
    (corRatioCounterexampleParams T).treeECRMObj x y =
      ∑ t : Fin (T + 1), (corRatioCounterexampleParams T).nodeStageCost x y t := by
  classical
  let P := corRatioCounterexampleParams T
  let tree := chainScenarioTree (T + 1) (Nat.succ_pos T)
  rw [StochCapacityParams.treeECRMObj_def]
  have hsum_nl : ∑ n ∈ tree.nonLeaves, tree.prob n * P.nodeCondRisk x y n =
      ∑ n ∈ tree.nonLeaves.attach,
        P.nodeStageCost x y ⟨n.val.val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ := by
    rw [← Finset.sum_attach tree.nonLeaves]
    refine Finset.sum_congr rfl fun ⟨n, hn⟩ _ ↦ ?_
    have hlt : (tree.stage n).val + 1 < T + 1 := tree.mem_nonLeaves_iff.mp hn
    have hch : tree.children n = {⟨n.val + 1, hlt⟩} := chainScenarioTree_children _ n hlt
    have _ : Nonempty (tree.children n) := (tree.children_nonempty_of_lt hlt).coe_sort
    let m₀ : tree.children n := ⟨⟨n.val + 1, hlt⟩, by simp [hch]⟩
    have huniq : ∀ m : tree.children n, m = m₀ := fun m ↦
      Subtype.ext (Finset.mem_singleton.mp (hch ▸ m.prop))
    have hconst : (fun m : tree.children n ↦ P.nodeStageCost x y m.val) =
        fun _ ↦ P.nodeStageCost x y m₀.val := funext fun m ↦ by rw [huniq m]
    have hexp : ∑ m : tree.children n, tree.condProb n m * P.nodeStageCost x y m.val =
        P.nodeStageCost x y m₀.val := by
      simp_rw [congrFun hconst _]
      rw [← Finset.sum_mul, (tree.isProbDist_condProb hlt).sum_eq_one, one_mul]
    rw [P.nodeCondRisk_of_lt x y hlt]
    change tree.prob n * ((1 - P.lam _) * _ +
      P.lam _ * ProbabilityTheory.finCVaR (tree.condProb n) _
        (fun m : tree.children n ↦ P.nodeStageCost x y m.val)) = _
    rw [hexp, hconst, finCVaR_const (tree.isProbDist_condProb hlt) (P.alpha_mem _)]
    have hprob : tree.prob n = 1 := rfl
    rw [hprob, one_mul]
    ring_nf
    exact congrArg (P.nodeStageCost x y) (Fin.ext (by simp [m₀, Nat.add_comm]))
  rw [hsum_nl]
  have hbij : ∑ n ∈ tree.nonLeaves.attach,
        P.nodeStageCost x y ⟨n.val.val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩ =
      ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ s.val ≠ 0), P.nodeStageCost x y s := by
    refine Finset.sum_bij (fun n _ ↦ ⟨n.val.val + 1, tree.mem_nonLeaves_iff.mp n.prop⟩)
      (fun n _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun a _ b _ hab ↦ Subtype.ext (Fin.ext (by
        have := congrArg Fin.val hab; dsimp at this; omega)))
      (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
    have hs0 : s.val ≠ 0 := (Finset.mem_filter.mp hs).2
    let n₀ : Fin (T + 1) := ⟨s.val - 1, by omega⟩
    have hn₀ : n₀ ∈ tree.nonLeaves := tree.mem_nonLeaves_iff.mpr (by
      change (s.val - 1) + 1 < T + 1; omega)
    exact ⟨⟨n₀, hn₀⟩, Finset.mem_attach _ _, Fin.ext (by dsimp [n₀]; omega)⟩
  rw [hbij, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun s : Fin (T + 1) ↦ s.val = 0)]
  have hz : Finset.univ.filter (fun s : Fin (T + 1) ↦ s.val = 0) = {⟨0, Nat.succ_pos T⟩} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  have hne : Finset.univ.filter (fun s : Fin (T + 1) ↦ ¬ s.val = 0) =
      Finset.univ.filter (fun s : Fin (T + 1) ↦ s.val ≠ 0) := rfl
  rw [hz, Finset.sum_singleton, hne]
  rfl

private lemma chain_sum_ancestors_root_coeff {T : ℕ} (c : ℝ) (i₀ i : Fin 2)
    (n : Fin (T + 1)) :
    ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n,
      (if m.val = 0 ∧ i = i₀ then c else 0) = if i = i₀ then c else 0 := by
  rw [chainScenarioTree_ancestors]
  by_cases hi : i = i₀
  · subst hi
    have h0 : (⟨0, Nat.succ_pos T⟩ : Fin (T + 1)) ∈ Finset.univ.filter (· ≤ n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.zero_le _⟩
    rw [Finset.sum_eq_single ⟨0, Nat.succ_pos T⟩]
    · simp
    · intro m _ hm; have hm0 : m.val ≠ 0 := fun h ↦ hm (Fin.ext h); simp [hm0]
    · exact fun h ↦ absurd h0 h
  · simp only [hi, and_false, ↓reduceIte, Finset.sum_const_zero]

private lemma corRatio_const_extensiveObj (T : ℕ) (c₀ c₁ y₀ y₁ etaVal : ℝ)
    (x : Fin (T + 1) → Fin 2 → ℝ)
    (hx0 : ∀ n, ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, x m 0 = c₀)
    (hx1 : ∀ n, ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, x m 1 = c₁)
    (y : Fin (T + 1) → Fin 2 → Fin 1 → ℝ) (hy0 : ∀ n, y n 0 0 = y₀) (hy1 : ∀ n, y n 1 0 = y₁)
    (eta : Fin (T + 1) → ℝ) (heta : ∀ n : Fin (T + 1),
      eta n = if n.val + 1 < T + 1 then etaVal else 0)
    (hbal : 10 * c₀ + 6 * c₁ + (y₀ + y₁) = etaVal) :
    (corRatioCounterexampleParams T).extensiveObj x eta y (fun _ ↦ 0) =
      etaVal * ((T : ℝ) + 1) := by
  rw [StochCapacityParams.extensiveObj_def]
  have hterm : ∀ n : Fin (T + 1), (chainScenarioTree (T + 1) (Nat.succ_pos T)).prob n *
      ((∑ i : Fin 2, (corRatioCounterexampleParams T).tildeMaint n i *
          ∑ m ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).ancestors n, x m i) +
        (∑ i : Fin 2, ∑ j : Fin 1, (corRatioCounterexampleParams T).tildeOp n i j * y n i j) +
        (corRatioCounterexampleParams T).tildeLam n * eta n +
        (corRatioCounterexampleParams T).tildeAlpha n * (0 : ℝ)) =
      (if n.val = 0 then etaVal else etaVal / 2) +
        (if n.val + 1 < T + 1 then etaVal / 2 else 0) := fun n ↦ by
    have hp : (chainScenarioTree (T + 1) (Nat.succ_pos T)).prob n = 1 := rfl
    have htm0 : (corRatioCounterexampleParams T).tildeMaint n 0 =
        if n.val = 0 then 10 else 5 := by
      by_cases hn0 : n.val = 0
      · have hnr : n = (chainScenarioTree (T + 1) (Nat.succ_pos T)).root := Fin.ext hn0
        subst hnr
        rw [StochCapacityParams.tildeMaint_root]
        simp [corRatioCounterexampleParams]
      · have hne : n ≠ (chainScenarioTree (T + 1) (Nat.succ_pos T)).root :=
          fun h ↦ hn0 (congrArg Fin.val h)
        rw [StochCapacityParams.tildeMaint_of_ne_root _ hne]
        simp only [corRatioCounterexampleParams, hn0, ↓reduceIte]; norm_num
    have htm1 : (corRatioCounterexampleParams T).tildeMaint n 1 =
        if n.val = 0 then 6 else 3 := by
      by_cases hn0 : n.val = 0
      · have hnr : n = (chainScenarioTree (T + 1) (Nat.succ_pos T)).root := Fin.ext hn0
        subst hnr
        rw [StochCapacityParams.tildeMaint_root]
        simp [corRatioCounterexampleParams]
      · have hne : n ≠ (chainScenarioTree (T + 1) (Nat.succ_pos T)).root :=
          fun h ↦ hn0 (congrArg Fin.val h)
        rw [StochCapacityParams.tildeMaint_of_ne_root _ hne]
        simp only [corRatioCounterexampleParams, hn0, ↓reduceIte]; norm_num
    have hto : ∀ i : Fin 2, (corRatioCounterexampleParams T).tildeOp n i 0 =
        if n.val = 0 then 1 else 1 / 2 := fun i ↦ by
      by_cases hn0 : n.val = 0
      · have hnr : n = (chainScenarioTree (T + 1) (Nat.succ_pos T)).root := Fin.ext hn0
        subst hnr
        rw [StochCapacityParams.tildeOp_root]
        simp [corRatioCounterexampleParams]
      · have hne : n ≠ (chainScenarioTree (T + 1) (Nat.succ_pos T)).root :=
          fun h ↦ hn0 (congrArg Fin.val h)
        rw [StochCapacityParams.tildeOp_of_ne_root _ hne]
        simp only [corRatioCounterexampleParams, hn0, ↓reduceIte]; norm_num
    have htl : (corRatioCounterexampleParams T).tildeLam n =
        if n.val + 1 < T + 1 then 1 / 2 else 0 := by
      by_cases hlt : n.val + 1 < T + 1
      · have hlt' : ((chainScenarioTree (T + 1) (Nat.succ_pos T)).stage n).val + 1 < T + 1 := hlt
        rw [StochCapacityParams.tildeLam_of_lt _ hlt', ite_eq_left hlt]
        rfl
      · have hleaf : n ∈ (chainScenarioTree (T + 1) (Nat.succ_pos T)).leaves :=
          (chainScenarioTree (T + 1) (Nat.succ_pos T)).mem_leaves_iff.mpr (by
            change n.val + 1 = T + 1; have := n.isLt; omega)
        rw [StochCapacityParams.tildeLam_of_mem_leaves _ hleaf, ite_eq_right hlt]
    rw [hp, one_mul, mul_zero, add_zero, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.sum_univ_one, htm0, htm1, hto 0, hto 1, htl, hx0 n, hx1 n, hy0 n, hy1 n, heta n]
    split_ifs <;> linarith
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_add_distrib]
  have hsum1 : (∑ n : Fin (T + 1), if n.val = 0 then etaVal else etaVal / 2) =
      etaVal + (T : ℝ) * (etaVal / 2) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_one_ne_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum2 : (∑ n : Fin (T + 1), if n.val + 1 < T + 1 then etaVal / 2 else 0) =
      (T : ℝ) * (etaVal / 2) := by
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ i : Fin T,
        (if (i.castSucc : Fin (T + 1)).val + 1 < T + 1 then etaVal / 2 else 0) = etaVal / 2 :=
      fun i ↦ ite_eq_left (by simp only [Fin.val_castSucc]; exact Nat.add_lt_add_right i.isLt 1)
    have hlast : (if (Fin.last T).val + 1 < T + 1 then etaVal / 2 else 0) = 0 := by
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ hcast i, hlast, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum1, hsum2]; ring

/-- Explicit counterexample showing that the literal Big-`O` upper-bound assumptions in Corollary 2
of `arXiv:2411.01370v1` do not force the approximation ratio of Algorithm 1 to converge to `1`. -/
theorem exists_bigO_counterexample_cor_ratio :
    ∃ (P : (T : ℕ) →
        StochCapacityParams (T + 1) 2 1 (chainScenarioTree (T + 1) (Nat.succ_pos T)))
      (xH : (T : ℕ) → Fin (T + 1) → Fin 2 → ℤ)
      (etaH : (T : ℕ) → Fin (T + 1) → ℝ)
      (yH : (T : ℕ) → Fin (T + 1) → Fin 2 → Fin 1 → ℝ)
      (uH : (T : ℕ) → Fin (T + 1) → ℝ),
      (∀ T, (P T).IsApproxAlgOutput (1 : ℝ) (xH T) (etaH T) (yH T) (uH T)) ∧
      (fun t : ℕ ↦ (P t).fMax ⟨t, Nat.lt_succ_self t⟩) =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (fun t : ℕ ↦ (P t).fMin ⟨t, Nat.lt_succ_self t⟩) =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (fun t : ℕ ↦ (P t).cMin ⟨t, Nat.lt_succ_self t⟩) =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (fun t : ℕ ↦ (P t).dMin ⟨t, Nat.lt_succ_self t⟩) =O[atTop] (fun t ↦ (t + 1 : ℝ)) ∧
      ¬ Tendsto (fun T ↦
          (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) / (P T).zMSR)
        atTop (𝓝 1) := by
  let P := corRatioCounterexampleParams
  let tree := fun T ↦ chainScenarioTree (T + 1) (Nat.succ_pos T)
  let xH : (T : ℕ) → Fin (T + 1) → Fin 2 → ℤ := fun _ t i ↦
    if t.val = 0 ∧ i = 0 then 1 else 0
  let etaH : (T : ℕ) → Fin (T + 1) → ℝ := fun T t ↦
    if t.val + 1 < T + 1 then 60 else 0
  let yH : (T : ℕ) → Fin (T + 1) → Fin 2 → Fin 1 → ℝ := fun _ _ i _ ↦
    if i = 0 then 50 else 0
  let uH : (T : ℕ) → Fin (T + 1) → ℝ := fun _ _ ↦ 0
  have hzMSR_eq : ∀ T, (P T).zMSR = 56 * ((T : ℝ) + 1) := fun T ↦ by
    let xStar : Fin (T + 1) → Fin 2 → ℤ := fun t i ↦ if t.val = 0 ∧ i = 1 then 1 else 0
    let etaStar : Fin (T + 1) → ℝ := fun t ↦ if t.val + 1 < T + 1 then 56 else 0
    let yStar : Fin (T + 1) → Fin 2 → Fin 1 → ℝ := fun _ i _ ↦ if i = 1 then 50 else 0
    let uStar : Fin (T + 1) → ℝ := fun _ ↦ 0
    have hx_s0 : ∀ n, ∑ m ∈ (tree T).ancestors n, (xStar m 0 : ℝ) = 0 := fun n ↦ by
      have h := chain_sum_ancestors_root_coeff (T := T) 1 1 0 n
      have h' : ∀ m : Fin (T + 1),
          (xStar m 0 : ℝ) = if m.val = 0 ∧ (0 : Fin 2) = 1 then 1 else 0 := fun m ↦ by
        dsimp [xStar]; split_ifs <;> simp
      calc ∑ m ∈ (tree T).ancestors n, (xStar m 0 : ℝ)
          = ∑ m ∈ (tree T).ancestors n,
              (if m.val = 0 ∧ (0 : Fin 2) = 1 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun m _ ↦ h' m
        _ = 0 := h.trans (ite_eq_right (by decide))
    have hx_s1 : ∀ n, ∑ m ∈ (tree T).ancestors n, (xStar m 1 : ℝ) = 1 := fun n ↦ by
      have h := chain_sum_ancestors_root_coeff (T := T) 1 1 1 n
      have h' : ∀ m : Fin (T + 1),
          (xStar m 1 : ℝ) = if m.val = 0 ∧ (1 : Fin 2) = 1 then 1 else 0 := fun m ↦ by
        dsimp [xStar]; split_ifs <;> simp
      calc ∑ m ∈ (tree T).ancestors n, (xStar m 1 : ℝ)
          = ∑ m ∈ (tree T).ancestors n,
              (if m.val = 0 ∧ (1 : Fin 2) = 1 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun m _ ↦ h' m
        _ = 1 := h.trans (ite_eq_left rfl)
    have hfeas_star : (P T).IsMSFeasible xStar etaStar yStar uStar := by
      refine ⟨fun n j ↦ by
          fin_cases j
          simp [yStar, P, corRatioCounterexampleParams],
        fun n i ↦ ?_, fun n hn ↦ ?_, fun n i ↦ ?_, fun n i j ↦ ?_, fun _ _ ↦ le_rfl⟩
      · fin_cases i
        · change (P T).reqCap n yStar 0 ≤ ∑ m ∈ (tree T).ancestors n, (xStar m 0 : ℝ)
          rw [hx_s0 n]; simp [StochCapacityParams.reqCap_def, yStar]
        · change (P T).reqCap n yStar 1 ≤ ∑ m ∈ (tree T).ancestors n, (xStar m 1 : ℝ)
          rw [hx_s1 n]
          simp only [StochCapacityParams.reqCap_def, Fin.sum_univ_one, Fin.isValue, yStar, P,
            corRatioCounterexampleParams, one_ne_zero, ↓reduceIte]
          norm_num
      · have hpar_lt : ((tree T).parent n).val + 1 < T + 1 := by
          have hn0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
          change (if h : n.val = 0 then (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))
            else ⟨n.val - 1, by omega⟩).val + 1 < T + 1
          simp only [hn0, ↓reduceDIte]; omega
        simp only [StochCapacityParams.nodeStageCost_def, P, corRatioCounterexampleParams,
          Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul,
          yStar, etaStar, uStar]
        rw [hx_s0 n, hx_s1 n]
        change 10 * 0 + 6 * 1 + (0 + 50) ≤ 0 + if ((tree T).parent n).val + 1 < T + 1 then 56 else 0
        simp only [hpar_lt, ↓reduceIte]; norm_num
      · dsimp [xStar]; split_ifs <;> norm_num
      · dsimp [yStar]; split_ifs <;> norm_num
    have hobj_star : (P T).extensiveObj (fun n i ↦ (xStar n i : ℝ)) etaStar yStar uStar =
        56 * ((T : ℝ) + 1) :=
      corRatio_const_extensiveObj T 0 1 0 50 56 _ hx_s0 hx_s1 yStar
        (fun _ ↦ rfl) (fun _ ↦ rfl) etaStar (fun _ ↦ rfl) (by norm_num)
    refine le_antisymm (hobj_star ▸ (P T).zMSR_le_of_feasible hfeas_star) ?_
    obtain ⟨x', eta', y', u', hfeas', heq'⟩ := (P T).isLeast_zMSR_set.1
    rw [← heq']
    refine le_trans ?_ ((P T).treeECRMObj_le_extensiveObj _ eta' y' u'
      hfeas'.2.2.1 hfeas'.2.2.2.2.2)
    rw [corRatio_treeECRMObj_eq_sum]
    have hlb : ∑ _t : Fin (T + 1), (56 : ℝ) ≤
        ∑ t : Fin (T + 1), (P T).nodeStageCost (fun m i ↦ (x' m i : ℝ)) y' t :=
      Finset.sum_le_sum fun t _ ↦ corRatio_int_stageCost_ge T hfeas'.1 hfeas'.2.1
        (fun m i ↦ Int.cast_nonneg_iff.mp (hfeas'.2.2.2.1 m i)) t
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hlb
  have hout_alg : ∀ T, (P T).IsApproxAlgOutput (1 : ℝ) (xH T) (etaH T) (yH T) (uH T) := fun T ↦ by
    let x0 : Fin (T + 1) → Fin 2 → ℝ := fun t i ↦ if t.val = 0 ∧ i = 0 then 1 / 2 else 0
    let eta0 : Fin (T + 1) → ℝ := fun t ↦ if t.val + 1 < T + 1 then 55 else 0
    let y0 : Fin (T + 1) → Fin 2 → Fin 1 → ℝ := fun _ i _ ↦ if i = 0 then 50 else 0
    let u0 : Fin (T + 1) → ℝ := fun _ ↦ 0
    have hx0_0 : ∀ n, ∑ m ∈ (tree T).ancestors n, x0 m 0 = 1 / 2 := fun n ↦
      chain_sum_ancestors_root_coeff (T := T) (1 / 2) 0 0 n
    have hx0_1 : ∀ n, ∑ m ∈ (tree T).ancestors n, x0 m 1 = 0 := fun n ↦
      chain_sum_ancestors_root_coeff (T := T) (1 / 2) 0 1 n
    have hopt0 : (P T).IsMSLPOptimal x0 eta0 y0 u0 := by
      have hfeas0 : (P T).IsMSLPFeasible x0 eta0 y0 u0 := by
        refine ⟨fun n j ↦ by
            fin_cases j
            simp [y0, P, corRatioCounterexampleParams],
          fun n i ↦ ?_, fun n hn ↦ ?_, fun n i ↦ ?_, fun n i j ↦ ?_, fun _ _ ↦ le_rfl⟩
        · fin_cases i
          · change (P T).reqCap n y0 0 ≤ ∑ m ∈ (tree T).ancestors n, x0 m 0
            rw [hx0_0 n]
            simp only [StochCapacityParams.reqCap_def, Fin.sum_univ_one, Fin.isValue, y0, P,
              corRatioCounterexampleParams, ↓reduceIte]
            norm_num
          · change (P T).reqCap n y0 1 ≤ ∑ m ∈ (tree T).ancestors n, x0 m 1
            rw [hx0_1 n]; simp [StochCapacityParams.reqCap_def, y0]
        · have hpar_lt : ((tree T).parent n).val + 1 < T + 1 := by
            have hn0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
            change (if h : n.val = 0 then (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))
              else ⟨n.val - 1, by omega⟩).val + 1 < T + 1
            simp only [hn0, ↓reduceDIte]; omega
          simp only [StochCapacityParams.nodeStageCost_def, P, corRatioCounterexampleParams,
            Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul,
            y0, eta0, u0]
          rw [hx0_0 n, hx0_1 n]
          change 10 * (1 / 2) + 6 * 0 + (50 + 0) ≤
            0 + if ((tree T).parent n).val + 1 < T + 1 then 55 else 0
          simp only [hpar_lt, ↓reduceIte]; norm_num
        · dsimp [x0]; split_ifs <;> norm_num
        · dsimp [y0]; split_ifs <;> norm_num
      refine ⟨hfeas0, fun x' eta' y' u' hfeas' ↦ ?_⟩
      have hobj0 : (P T).extensiveObj x0 eta0 y0 u0 = 55 * ((T : ℝ) + 1) :=
        corRatio_const_extensiveObj T (1 / 2) 0 50 0 55 x0 hx0_0 hx0_1 y0
          (fun _ ↦ rfl) (fun _ ↦ rfl) eta0 (fun _ ↦ rfl) (by norm_num)
      rw [hobj0]
      refine le_trans ?_ ((P T).treeECRMObj_le_extensiveObj x' eta' y' u'
        hfeas'.2.2.1 hfeas'.2.2.2.2.2)
      rw [corRatio_treeECRMObj_eq_sum]
      have hlb : ∑ _t : Fin (T + 1), ((110 : ℝ) / 2) ≤
          ∑ t : Fin (T + 1), (P T).nodeStageCost x' y' t :=
        Finset.sum_le_sum fun t _ ↦ corRatio_stageCost_ge T hfeas'.1 hfeas'.2.1
          hfeas'.2.2.2.1 hfeas'.2.2.2.2.1 t
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlb
      push_cast at hlb
      change 55 * ((T : ℝ) + 1) ≤ ∑ t : Fin (T + 1), (P T).nodeStageCost x' y' t
      linarith
    have hnot_int : ¬ ∃ xInt : Fin (T + 1) → Fin 2 → ℤ, x0 = fun n i ↦ (xInt n i : ℝ) := by
      rintro ⟨xInt, hxInt⟩
      have h0 : (xInt ⟨0, Nat.succ_pos T⟩ 0 : ℝ) = 1 / 2 := by
        simpa [x0] using (congrFun (congrFun hxInt ⟨0, Nat.succ_pos T⟩) 0).symm
      have hlt : (0 : ℤ) < xInt ⟨0, Nat.succ_pos T⟩ 0 := by
        exact_mod_cast (by linarith : (0 : ℝ) < (xInt ⟨0, Nat.succ_pos T⟩ 0 : ℝ))
      have hge1 : (1 : ℝ) ≤ (xInt ⟨0, Nat.succ_pos T⟩ 0 : ℝ) := by
        exact_mod_cast (by omega : (1 : ℤ) ≤ xInt ⟨0, Nat.succ_pos T⟩ 0)
      linarith
    have hxH_0 : ∀ m, ∑ l ∈ (tree T).ancestors m, (xH T l 0 : ℝ) = 1 := fun m ↦ by
      have h := chain_sum_ancestors_root_coeff (T := T) 1 0 0 m
      have h' : ∀ l : Fin (T + 1),
          (xH T l 0 : ℝ) = if l.val = 0 ∧ (0 : Fin 2) = 0 then 1 else 0 := fun l ↦ by
        dsimp [xH]; split_ifs <;> simp
      calc ∑ l ∈ (tree T).ancestors m, (xH T l 0 : ℝ)
          = ∑ l ∈ (tree T).ancestors m,
              (if l.val = 0 ∧ (0 : Fin 2) = 0 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun l _ ↦ h' l
        _ = 1 := h.trans (ite_eq_left rfl)
    have hxH_1 : ∀ m, ∑ l ∈ (tree T).ancestors m, (xH T l 1 : ℝ) = 0 := fun m ↦ by
      have h := chain_sum_ancestors_root_coeff (T := T) 1 0 1 m
      have h' : ∀ l : Fin (T + 1),
          (xH T l 1 : ℝ) = if l.val = 0 ∧ (1 : Fin 2) = 0 then 1 else 0 := fun l ↦ by
        dsimp [xH]; split_ifs <;> simp
      calc ∑ l ∈ (tree T).ancestors m, (xH T l 1 : ℝ)
          = ∑ l ∈ (tree T).ancestors m,
              (if l.val = 0 ∧ (1 : Fin 2) = 0 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun l _ ↦ h' l
        _ = 0 := h.trans (ite_eq_right (by decide))
    have hx_step4 : (P T).algStep4X (yH T) = xH T := by
      ext n i
      have hceil : ∀ (m : Fin (T + 1)) (i' : Fin 2),
          ⌈(P T).reqCap m (yH T) i'⌉ = if i' = 0 then 1 else 0 := fun m i' ↦ by
        have hreq : (P T).reqCap m (yH T) i' = if i' = 0 then 1 / 2 else 0 := by
          fin_cases i'
          · simp only [StochCapacityParams.reqCap_def, Fin.sum_univ_one, Fin.isValue, P,
              corRatioCounterexampleParams, yH]
            norm_num
          · simp [StochCapacityParams.reqCap_def, yH]
        rw [hreq]; fin_cases i' <;> norm_num
      by_cases hn0 : n.val = 0
      · have hnr : n = (tree T).root := Fin.ext hn0
        have hrt : (tree T).root = 0 := Fin.ext rfl
        rw [hnr, StochCapacityParams.algStep4X_root, hceil, hrt]
        fin_cases i <;> simp [xH]
      · have hne : n ≠ (tree T).root := fun h ↦ hn0 (congrArg Fin.val h)
        have hne0 : n ≠ 0 := fun h ↦ hn0 (congrArg Fin.val h)
        rw [StochCapacityParams.algStep4X_of_ne_root _ _ hne]
        simp_rw [hceil]
        fin_cases i
        · simp [xH, hne0]
        · simp [xH]
    have heta_step4 : (P T).algStep4Eta (xH T) (yH T) (uH T) = etaH T := by
      ext n
      by_cases hlt : n.val + 1 < T + 1
      · have hlt' : ((tree T).stage n).val + 1 < T + 1 := hlt
        rw [(P T).algStep4Eta_of_lt _ _ _ hlt']
        have hch : (tree T).children n = {⟨n.val + 1, hlt⟩} := chainScenarioTree_children _ n hlt
        have hsup : (((tree T).children n).sup' ((tree T).children_nonempty_of_lt hlt')
            fun m ↦ (P T).nodeStageCost (fun l i ↦ (xH T l i : ℝ)) (yH T) m - uH T m) =
            (P T).nodeStageCost (fun l i ↦ (xH T l i : ℝ)) (yH T) ⟨n.val + 1, hlt⟩ -
              uH T ⟨n.val + 1, hlt⟩ := by
          refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_)
            (Finset.le_sup' (fun m ↦
              (P T).nodeStageCost (fun l i ↦ (xH T l i : ℝ)) (yH T) m - uH T m)
              (hch ▸ Finset.mem_singleton_self _))
          have hm_eq : m = ⟨n.val + 1, hlt⟩ := Finset.mem_singleton.mp (hch ▸ hm)
          exact le_of_eq (by rw [hm_eq])
        rw [hsup]
        simp only [etaH, hlt, ↓reduceIte, StochCapacityParams.nodeStageCost_def, P,
          corRatioCounterexampleParams, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue,
          one_ne_zero, one_mul, yH, uH]
        rw [hxH_0 ⟨n.val + 1, hlt⟩, hxH_1 ⟨n.val + 1, hlt⟩]; norm_num
      · have hleaf : n ∈ (tree T).leaves := (tree T).mem_leaves_iff.mpr (by
          change n.val + 1 = T + 1; have := n.isLt; omega)
        rw [(P T).algStep4Eta_of_mem_leaves _ _ _ hleaf]
        simp only [etaH, hlt, ↓reduceIte]
    have hstep5_opt : ∀ n : Fin (T + 1),
        (P T).IsNodeStep5Optimal (xH T) (etaH T) n (yH T n) (uH T n) := fun n ↦ by
      rw [(P T).isNodeStep5Optimal_def, (P T).isNodeStep5Feasible_def]
      refine ⟨⟨fun i ↦ ?_, fun j ↦ by
          fin_cases j
          simp [yH, P, corRatioCounterexampleParams],
        fun hn ↦ ?_, fun i j ↦ ?_, fun _ ↦ le_rfl⟩,
        fun yn' un' hfeas' ↦ ?_⟩
      · fin_cases i
        · change (∑ j, yH T n 0 j) / (P T).unitCap ((tree T).stage n) 0 ≤
            ∑ m ∈ (tree T).ancestors n, (xH T m 0 : ℝ)
          rw [hxH_0 n]
          simp only [Fin.sum_univ_one, Fin.isValue, yH, P, corRatioCounterexampleParams, ↓reduceIte]
          norm_num
        · change (∑ j, yH T n 1 j) / (P T).unitCap ((tree T).stage n) 1 ≤
            ∑ m ∈ (tree T).ancestors n, (xH T m 1 : ℝ)
          rw [hxH_1 n]
          simp [yH]
      · have hpar_lt : ((tree T).parent n).val + 1 < T + 1 := by
          have hn0 : n.val ≠ 0 := fun h ↦ hn (Fin.ext h)
          change (if h : n.val = 0 then (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))
            else ⟨n.val - 1, by omega⟩).val + 1 < T + 1
          simp only [hn0, ↓reduceDIte]; omega
        simp only [P, corRatioCounterexampleParams, Fin.sum_univ_two, Fin.sum_univ_one,
          Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, yH, etaH, uH]
        rw [hxH_0 n, hxH_1 n]
        change 10 * 1 + 6 * 0 + (50 + 0) ≤ 0 + if ((tree T).parent n).val + 1 < T + 1 then 60 else 0
        simp only [hpar_lt, ↓reduceIte]; norm_num
      · dsimp [yH]; split_ifs <;> norm_num
      · rw [(P T).isNodeStep5Feasible_def] at hfeas'
        have hy10 : yn' 1 0 = 0 := by
          have hcap1 := hfeas'.1 1
          rw [hxH_1 n] at hcap1
          simp only [Fin.sum_univ_one, Fin.isValue, P, corRatioCounterexampleParams] at hcap1
          norm_num at hcap1
          linarith [hfeas'.2.2.2.1 1 0]
        have hy00 : yn' 0 0 = 50 := by
          have hd := hfeas'.2.1 0
          simp only [Fin.sum_univ_two, Fin.isValue, P, corRatioCounterexampleParams] at hd
          linarith
        have hcost_eq : ∑ i : Fin 2, ∑ j : Fin 1, (P T).tildeOp n i j * yn' i j =
            ∑ i : Fin 2, ∑ j : Fin 1, (P T).tildeOp n i j * yH T n i j := by
          simp [Fin.sum_univ_two, hy10, hy00, yH]
        have hu_nn : 0 ≤ (P T).tildeAlpha n * un' := by
          rcases eq_or_ne n (tree T).root with rfl | hne
          · rw [(P T).tildeAlpha_root, zero_mul]
          · exact mul_nonneg ((P T).tildeAlpha_nonneg n) (hfeas'.2.2.2.2 hne)
        simp only [StochCapacityParams.nodeStep5Obj_def, uH, mul_zero, add_zero, hcost_eq]
        linarith
    have hseq : (P T).IsApproxAlgIterSequence x0 eta0 y0 u0
        (fun _ ↦ xH T) (fun _ ↦ etaH T) (fun _ ↦ yH T) (fun _ ↦ uH T) := by
      rw [(P T).isApproxAlgIterSequence_def]
      exact ⟨hopt0, hx_step4.symm, heta_step4.symm, hstep5_opt,
        fun _ _ ↦ ⟨hx_step4.symm, heta_step4.symm, hstep5_opt⟩⟩
    have hdist2 : StochCapacityParams.approxIterDist x0 eta0 y0 u0
        (fun _ ↦ xH T) (fun _ ↦ etaH T) (fun _ ↦ yH T) (fun _ ↦ uH T) 2 = 0 := by
      rw [StochCapacityParams.approxIterDist_def]
      simp only [show ¬ (2 : ℕ) ≤ 1 by omega, ↓reduceIte, sub_self, abs_zero,
        Finset.sum_const_zero, add_zero]
    rw [(P T).isApproxAlgOutput_def]
    by_cases hT0 : T = 0
    · refine Or.inr ⟨x0, eta0, y0, u0, fun _ ↦ xH T, fun _ ↦ etaH T, fun _ ↦ yH T,
        fun _ ↦ uH T, 1, hnot_int, hseq, le_rfl, fun _ hk1 hklt ↦ absurd hklt (by omega),
        ?_, rfl, rfl, rfl, rfl⟩
      subst hT0
      rw [StochCapacityParams.approxIterDist_def]
      simp [xH, x0, etaH, eta0, yH, y0, uH, u0]
      norm_num
    · have hdist1 : 1 ≤ StochCapacityParams.approxIterDist x0 eta0 y0 u0
          (fun _ ↦ xH T) (fun _ ↦ etaH T) (fun _ ↦ yH T) (fun _ ↦ uH T) 1 := by
        rw [StochCapacityParams.approxIterDist_def]
        simp only [le_refl, ↓reduceIte]
        have hlt : (0 : ℕ) < T := Nat.pos_of_ne_zero hT0
        have hterm_eta : (1 : ℝ) ≤
            |etaH T ⟨0, Nat.succ_pos T⟩ - eta0 ⟨0, Nat.succ_pos T⟩| := by
          simp [etaH, eta0, hlt]; norm_num
        have hsum_eta : (1 : ℝ) ≤ ∑ n : Fin (T + 1), |etaH T n - eta0 n| :=
          hterm_eta.trans (Finset.single_le_sum (f := fun n : Fin (T + 1) ↦ |etaH T n - eta0 n|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))))
        have hnn1 : 0 ≤ ∑ n : Fin (T + 1), ∑ i : Fin 2, |(xH T n i : ℝ) - x0 n i| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hnn3 : 0 ≤ ∑ n : Fin (T + 1), ∑ i : Fin 2, ∑ j : Fin 1, |yH T n i j - y0 n i j| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hnn4 : 0 ≤ ∑ n : Fin (T + 1), |uH T n - u0 n| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      refine Or.inr ⟨x0, eta0, y0, u0, fun _ ↦ xH T, fun _ ↦ etaH T, fun _ ↦ yH T,
        fun _ ↦ uH T, 2, hnot_int, hseq, by decide, fun k hk1 hklt ↦ ?_,
        by linarith, rfl, rfl, rfl, rfl⟩
      have hk_eq : k = 1 := by omega
      subst hk_eq; exact hdist1
  refine ⟨P, xH, etaH, yH, uH, hout_alg, ?_, ?_, ?_, ?_, ?_⟩
  · refine IsBigO.of_bound 10 (Eventually.of_forall fun t ↦ ?_)
    have hf : (P t).fMax ⟨t, Nat.lt_succ_self t⟩ = 10 := by
      rw [StochCapacityParams.fMax_def]
      dsimp only [P, corRatioCounterexampleParams]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num) ?_
      exact Finset.le_sup' (fun i : Fin 2 ↦ if i = 0 then (10 : ℝ) else 6)
        (Finset.mem_univ (0 : Fin 2))
    rw [hf]; norm_num
  · refine IsBigO.of_bound 6 (Eventually.of_forall fun t ↦ ?_)
    have hf : (P t).fMin ⟨t, Nat.lt_succ_self t⟩ = 6 := by
      rw [StochCapacityParams.fMin_def]
      dsimp only [P, corRatioCounterexampleParams]
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> norm_num)
      exact Finset.inf'_le (fun i : Fin 2 ↦ if i = 0 then (10 : ℝ) else 6)
        (Finset.mem_univ (1 : Fin 2))
    rw [hf]; norm_num
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    have hc : (P t).cMin ⟨t, Nat.lt_succ_self t⟩ = 1 := by
      rw [StochCapacityParams.cMin_def]
      dsimp only [P, corRatioCounterexampleParams]
      exact Finset.inf'_const _ _
    rw [hc]; norm_num
  · refine IsBigO.of_bound 50 (Eventually.of_forall fun t ↦ ?_)
    have hd : (P t).dMin ⟨t, Nat.lt_succ_self t⟩ = 50 := by
      simp [StochCapacityParams.dMin_def, P, corRatioCounterexampleParams,
        chainScenarioTree_stageNodes]
    rw [hd]; simp only [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 50),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (t + 1 : ℝ))]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast Nat.succ_pos t
    linarith
  · have hobjH : ∀ T, (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) =
        60 * ((T : ℝ) + 1) := fun T ↦ by
      have hxH_0 : ∀ n, ∑ m ∈ (tree T).ancestors n, (xH T m 0 : ℝ) = 1 := fun n ↦ by
        have h := chain_sum_ancestors_root_coeff (T := T) 1 0 0 n
        have h' : ∀ m : Fin (T + 1),
            (xH T m 0 : ℝ) = if m.val = 0 ∧ (0 : Fin 2) = 0 then 1 else 0 := fun m ↦ by
          dsimp [xH]; split_ifs <;> simp
        calc ∑ m ∈ (tree T).ancestors n, (xH T m 0 : ℝ)
            = ∑ m ∈ (tree T).ancestors n,
                (if m.val = 0 ∧ (0 : Fin 2) = 0 then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun m _ ↦ h' m
          _ = 1 := h.trans (ite_eq_left rfl)
      have hxH_1 : ∀ n, ∑ m ∈ (tree T).ancestors n, (xH T m 1 : ℝ) = 0 := fun n ↦ by
        have h := chain_sum_ancestors_root_coeff (T := T) 1 0 1 n
        have h' : ∀ m : Fin (T + 1),
            (xH T m 1 : ℝ) = if m.val = 0 ∧ (1 : Fin 2) = 0 then 1 else 0 := fun m ↦ by
          dsimp [xH]; split_ifs <;> simp
        calc ∑ m ∈ (tree T).ancestors n, (xH T m 1 : ℝ)
            = ∑ m ∈ (tree T).ancestors n,
                (if m.val = 0 ∧ (1 : Fin 2) = 0 then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun m _ ↦ h' m
          _ = 0 := h.trans (ite_eq_right (by decide))
      exact corRatio_const_extensiveObj T 1 0 50 0 60 _ hxH_0 hxH_1 (yH T)
        (fun _ ↦ rfl) (fun _ ↦ rfl) (etaH T) (fun _ ↦ rfl) (by norm_num)
    have hratio : (fun T ↦
        (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) / (P T).zMSR) =
        fun _ ↦ (60 : ℝ) / 56 := by
      ext T; rw [hobjH T, hzMSR_eq T]
      have hT : (T : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hT]
    rw [hratio]
    intro htend
    have heq := tendsto_nhds_unique htend tendsto_const_nhds
    norm_num at heq

private lemma sum_fin_succ_nat (T : ℕ) :
    2 * ∑ t : Fin (T + 1), (t.val + 1) = (T + 1) * (T + 2) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

/-- Repaired Corollary 2 (uniform linear-growth version): if stagewise `f_{t,max}` is uniformly
bounded above while `c_{t,min}` is uniformly bounded below by `c₀ > 0` and `d_{t,min}` grows at
least linearly (`d₀ (t + 1) ≤ d_{t,min}` with `d₀ > 0`), then the approximation ratio of Algorithm 1
converges to `1` as `T → ∞`. -/
theorem tendsto_approxAlg_ratio_one_of_linear_growth {M N : ℕ}
    {V : ℕ → Type*} [∀ T, Fintype (V T)]
    {tree : (T : ℕ) → ScenarioTree (T + 1) (V T)}
    (P : (T : ℕ) → StochCapacityParams (T + 1) M N (tree T))
    (ε : ℕ → ℝ) (xH : (T : ℕ) → V T → Fin M → ℤ) (etaH : (T : ℕ) → V T → ℝ)
    (yH : (T : ℕ) → V T → Fin M → Fin N → ℝ) (uH : (T : ℕ) → V T → ℝ)
    (hout : ∀ T, (P T).IsApproxAlgOutput (ε T) (xH T) (etaH T) (yH T) (uH T))
    (hF : ∃ F > 0, ∀ T (t : Fin (T + 1)), (P T).fMax t ≤ F)
    (hc : ∃ c₀ > 0, ∀ T (t : Fin (T + 1)), c₀ ≤ (P T).cMin t)
    (hd : ∃ d₀ > 0, ∀ T (t : Fin (T + 1)), d₀ * (t.val + 1 : ℝ) ≤ (P T).dMin t) :
    Tendsto (fun T ↦
        (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) / (P T).zMSR)
      atTop (𝓝 1) := by
  obtain ⟨F, hF_pos, hF_le⟩ := hF
  obtain ⟨c₀, hc₀_pos, hc_ge⟩ := hc
  obtain ⟨d₀, hd₀_pos, hd_ge⟩ := hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (f := fun T ↦
      (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) / (P T).zMSR)
    (g := fun _ ↦ (1 : ℝ)) (h := fun T ↦ 1 + ((M : ℝ) * F * (T + 1 : ℝ)) /
      ((c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ)))) ?_ ?_ ?_
  · have hlim : Tendsto (fun T : ℕ ↦ ((M : ℝ) * F * (T + 1 : ℝ)) /
          ((c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ)))) atTop (𝓝 0) := by
      have hcoeff : (fun T : ℕ ↦ ((M : ℝ) * F * (T + 1 : ℝ)) /
            ((c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ)))) =ᶠ[atTop]
          fun T : ℕ ↦ ((2 * (M : ℝ) * F) / (c₀ * d₀)) * ((T + 2 : ℝ)⁻¹) := by
        refine Eventually.of_forall fun T ↦ ?_
        have hT1 : (T + 1 : ℝ) ≠ 0 := by positivity
        have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
        have hd₀_ne : d₀ ≠ 0 := hd₀_pos.ne'
        field_simp [hT1, hc₀_ne, hd₀_ne]
      rw [tendsto_congr' hcoeff, show (0 : ℝ) = ((2 * (M : ℝ) * F) / (c₀ * d₀)) * 0 by ring]
      refine tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp ?_)
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hlim
  · filter_upwards with T
    have hLB_pos : 0 < (P T).approxLowerBound := by
      have hc0d0 : c₀ * d₀ ≤ (P T).cMin ⟨0, Nat.succ_pos T⟩ * (P T).dMin ⟨0, Nat.succ_pos T⟩ :=
        mul_le_mul (hc_ge T _) (by simpa using hd_ge T ⟨0, Nat.succ_pos T⟩)
          hd₀_pos.le ((P T).cMin_nonneg _)
      have hsum_ge : c₀ * d₀ ≤ ∑ t : Fin (T + 1), (P T).cMin t * (P T).dMin t :=
        hc0d0.trans (Finset.single_le_sum (fun t _ ↦
          mul_nonneg ((P T).cMin_nonneg t) ((P T).dMin_nonneg t))
          (Finset.mem_univ (⟨0, Nat.succ_pos T⟩ : Fin (T + 1))))
      have hm_nn : 0 ≤ ((P T).mMin : ℝ) * ∑ t : Fin (T + 1), (P T).fMin t :=
        mul_nonneg (by exact_mod_cast (P T).mMin_nonneg)
          (Finset.sum_nonneg fun t _ ↦ (P T).fMin_nonneg t)
      rw [StochCapacityParams.approxLowerBound_def]
      linarith [mul_pos hc₀_pos hd₀_pos]
    have hz_pos : 0 < (P T).zMSR := hLB_pos.trans_le (P T).approxLowerBound_le_zMSR
    have hgap : 0 ≤ (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) -
        (P T).zMSR := (P T).approxAlg_gap_nonneg (hout T)
    rw [le_div_iff₀ hz_pos, one_mul]; linarith
  · filter_upwards with T
    have hsum_nat : ∑ t : Fin (T + 1), ((t.val : ℝ) + 1) =
        ((T + 1 : ℝ) * (T + 2 : ℝ)) / 2 := by
      have h2nat : ((2 * ∑ t : Fin (T + 1), (t.val + 1) : ℕ) : ℝ) =
          (((T + 1) * (T + 2) : ℕ) : ℝ) := by
        exact_mod_cast sum_fin_succ_nat T
      push_cast at h2nat
      linarith
    have hdenom_pos : 0 < (c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ)) := by positivity
    have hLB_ge : (c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ)) ≤ (P T).approxLowerBound := by
      have hsum_cd : (c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ)) ≤
          ∑ t : Fin (T + 1), (P T).cMin t * (P T).dMin t := by
        calc (c₀ * d₀ / 2) * ((T + 1 : ℝ) * (T + 2 : ℝ))
            = (c₀ * d₀) * (((T + 1 : ℝ) * (T + 2 : ℝ)) / 2) := by ring
          _ = ∑ t : Fin (T + 1), (c₀ * (d₀ * ((t.val : ℝ) + 1))) := by
              rw [← hsum_nat, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ ∑ t : Fin (T + 1), (P T).cMin t * (P T).dMin t :=
              Finset.sum_le_sum fun t _ ↦ mul_le_mul (hc_ge T t) (hd_ge T t)
                (by positivity) ((P T).cMin_nonneg t)
      have hm_nn : 0 ≤ ((P T).mMin : ℝ) * ∑ t : Fin (T + 1), (P T).fMin t :=
        mul_nonneg (by exact_mod_cast (P T).mMin_nonneg)
          (Finset.sum_nonneg fun t _ ↦ (P T).fMin_nonneg t)
      rw [StochCapacityParams.approxLowerBound_def]
      linarith
    have hLB_pos : 0 < (P T).approxLowerBound := hdenom_pos.trans_le hLB_ge
    have hnum_le : (M : ℝ) * ∑ t : Fin (T + 1), (P T).fMax t ≤
        (M : ℝ) * F * (T + 1 : ℝ) := by
      calc (M : ℝ) * ∑ t : Fin (T + 1), (P T).fMax t
          ≤ (M : ℝ) * ∑ _t : Fin (T + 1), F :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hF_le T t) (Nat.cast_nonneg _)
        _ = (M : ℝ) * F * (T + 1 : ℝ) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hnum_nn : 0 ≤ (M : ℝ) * ∑ t : Fin (T + 1), (P T).fMax t :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun t _ ↦ (P T).fMax_nonneg t)
    refine ((P T).approxAlg_ratio_le (hout T) hLB_pos).trans (add_le_add_right ?_ 1)
    exact (div_le_div_of_nonneg_left hnum_nn hdenom_pos hLB_ge).trans
      (div_le_div_of_nonneg_right hnum_le hdenom_pos.le)

/-- Repaired Corollary 2 (`Asymptotics.IsBigO` version): if a family shares stagewise sequences
`(fMaxSeq, cMinSeq, dMinSeq)` satisfying `fMaxSeq =O[atTop] 1`, `(1) =O[atTop] cMinSeq`, and
`(fun t ↦ t + 1) =O[atTop] dMinSeq` with positive stagewise `cMinSeq` and `dMinSeq`, then the
approximation ratio of Algorithm 1 converges to `1`. -/
theorem tendsto_approxAlg_ratio_one_of_isBigO {M N : ℕ}
    {V : ℕ → Type*} [∀ T, Fintype (V T)]
    {tree : (T : ℕ) → ScenarioTree (T + 1) (V T)}
    (P : (T : ℕ) → StochCapacityParams (T + 1) M N (tree T))
    (fMaxSeq cMinSeq dMinSeq : ℕ → ℝ)
    (hf_eq : ∀ T (t : Fin (T + 1)), (P T).fMax t ≤ fMaxSeq t.val)
    (hc_eq : ∀ T (t : Fin (T + 1)), cMinSeq t.val ≤ (P T).cMin t)
    (hd_eq : ∀ T (t : Fin (T + 1)), dMinSeq t.val ≤ (P T).dMin t)
    (hc_pos : ∀ t : ℕ, 0 < cMinSeq t) (hd_pos : ∀ t : ℕ, 0 < dMinSeq t)
    (hf_O : fMaxSeq =O[atTop] (fun _ ↦ (1 : ℝ)))
    (hc_Omega : (fun _ ↦ (1 : ℝ)) =O[atTop] cMinSeq)
    (hd_Omega : (fun t : ℕ ↦ (t + 1 : ℝ)) =O[atTop] dMinSeq)
    (ε : ℕ → ℝ) (xH : (T : ℕ) → V T → Fin M → ℤ) (etaH : (T : ℕ) → V T → ℝ)
    (yH : (T : ℕ) → V T → Fin M → Fin N → ℝ) (uH : (T : ℕ) → V T → ℝ)
    (hout : ∀ T, (P T).IsApproxAlgOutput (ε T) (xH T) (etaH T) (yH T) (uH T)) :
    Tendsto (fun T ↦
        (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) / (P T).zMSR)
      atTop (𝓝 1) := by
  have hF : ∃ F > 0, ∀ T (t : Fin (T + 1)), (P T).fMax t ≤ F := by
    obtain ⟨C, hC⟩ := hf_O.bound
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC
    let F_fin := (Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩
      (fun t ↦ |fMaxSeq t|)
    let F := max 1 (max C F_fin)
    refine ⟨F, by positivity, fun T t ↦ (hf_eq T t).trans ((le_abs_self _).trans ?_)⟩
    by_cases hlt : t.val < N₁
    · exact (Finset.le_sup' (fun s ↦ |fMaxSeq s|)
        (Finset.mem_range.mpr (by omega))).trans ((le_max_right C _).trans (le_max_right 1 _))
    · have hle := hN₁ t.val (by omega)
      simp only [Real.norm_eq_abs, abs_one, mul_one] at hle
      exact hle.trans ((le_max_left C _).trans (le_max_right 1 _))
  have hc : ∃ c₀ > 0, ∀ T (t : Fin (T + 1)), c₀ ≤ (P T).cMin t := by
    obtain ⟨C, hC⟩ := hc_Omega.bound
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC
    have hCpos : 0 < C := by
      have h1 := hN₁ N₁ le_rfl
      simp only [Real.norm_eq_abs, abs_one] at h1
      have : 0 < |cMinSeq N₁| := abs_pos.mpr (hc_pos N₁).ne'
      nlinarith
    let c_fin := (Finset.range (N₁ + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩
      cMinSeq
    have hc_fin_pos : 0 < c_fin :=
      (Finset.lt_inf'_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩).mpr fun s _ ↦ hc_pos s
    let c₀ := min (1 / C) c_fin
    refine ⟨c₀, lt_min (one_div_pos.mpr hCpos) hc_fin_pos, fun T t ↦ ?_⟩
    refine le_trans ?_ (hc_eq T t)
    by_cases hlt : t.val < N₁
    · exact (min_le_right _ _).trans
        (Finset.inf'_le cMinSeq (Finset.mem_range.mpr (by omega)))
    · have h1 := hN₁ t.val (by omega)
      simp only [Real.norm_eq_abs, abs_one, abs_of_pos (hc_pos t.val)] at h1
      have hle : 1 / C ≤ cMinSeq t.val := (div_le_iff₀' hCpos).mpr h1
      exact (min_le_left _ _).trans hle
  have hd : ∃ d₀ > 0, ∀ T (t : Fin (T + 1)), d₀ * (t.val + 1 : ℝ) ≤ (P T).dMin t := by
    obtain ⟨C, hC⟩ := hd_Omega.bound
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC
    have hCpos : 0 < C := by
      have h1 := hN₁ N₁ le_rfl
      simp only [Real.norm_eq_abs] at h1
      have hpos1 : (0 : ℝ) < (N₁ + 1 : ℝ) := by positivity
      have hpos2 : 0 < |dMinSeq N₁| := abs_pos.mpr (hd_pos N₁).ne'
      rw [abs_of_pos hpos1] at h1
      nlinarith
    let d_fin := (Finset.range (N₁ + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩
      (fun s ↦ dMinSeq s / (s + 1 : ℝ))
    have hd_fin_pos : 0 < d_fin :=
      (Finset.lt_inf'_iff ⟨0, Finset.mem_range.mpr (Nat.succ_pos N₁)⟩).mpr
        fun s _ ↦ div_pos (hd_pos s) (by positivity)
    let d₀ := min (1 / C) d_fin
    refine ⟨d₀, lt_min (one_div_pos.mpr hCpos) hd_fin_pos, fun T t ↦ ?_⟩
    refine le_trans ?_ (hd_eq T t)
    have ht_pos : (0 : ℝ) < (t.val + 1 : ℝ) := by positivity
    by_cases hlt : t.val < N₁
    · have hmem : t.val ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (by omega)
      have hle1 : d₀ ≤ dMinSeq t.val / (t.val + 1 : ℝ) :=
        (min_le_right _ _).trans (Finset.inf'_le _ hmem)
      exact (le_div_iff₀ ht_pos).mp hle1
    · have h1 := hN₁ t.val (by omega)
      simp only [Real.norm_eq_abs, abs_of_pos ht_pos, abs_of_pos (hd_pos t.val)] at h1
      have hle : 1 / C * (t.val + 1 : ℝ) ≤ dMinSeq t.val := by
        rw [one_div_mul_eq_div, div_le_iff₀' hCpos]; exact h1
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht_pos.le).trans hle
  exact tendsto_approxAlg_ratio_one_of_linear_growth P ε xH etaH yH uH hout hF hc hd

/-- Joint intended-domain non-vacuity witness for the repaired Corollary 2: an expanding-market
multistage capacity planning family with linear demand growth simultaneously satisfies all
asymptotic hypotheses and achieves ratio convergence to `1`. -/
theorem exists_expanding_market_witness_cor_ratio :
    ∃ (P : (T : ℕ) →
        StochCapacityParams (T + 1) 2 1 (chainScenarioTree (T + 1) (Nat.succ_pos T)))
      (fMaxSeq cMinSeq dMinSeq : ℕ → ℝ)
      (xH : (T : ℕ) → Fin (T + 1) → Fin 2 → ℤ)
      (etaH : (T : ℕ) → Fin (T + 1) → ℝ)
      (yH : (T : ℕ) → Fin (T + 1) → Fin 2 → Fin 1 → ℝ)
      (uH : (T : ℕ) → Fin (T + 1) → ℝ),
      (∀ T, (P T).IsApproxAlgOutput (1 : ℝ) (xH T) (etaH T) (yH T) (uH T)) ∧
      (∀ T t, (P T).fMax t ≤ fMaxSeq t.val) ∧
      (∀ T t, cMinSeq t.val ≤ (P T).cMin t) ∧
      (∀ T t, dMinSeq t.val ≤ (P T).dMin t) ∧
      (∀ t, 0 < cMinSeq t) ∧ (∀ t, 0 < dMinSeq t) ∧
      fMaxSeq =O[atTop] (fun _ ↦ (1 : ℝ)) ∧
      (fun _ ↦ (1 : ℝ)) =O[atTop] cMinSeq ∧
      (fun t : ℕ ↦ (t + 1 : ℝ)) =O[atTop] dMinSeq ∧
      Tendsto (fun T ↦
          (P T).extensiveObj (fun n i ↦ (xH T n i : ℝ)) (etaH T) (yH T) (uH T) / (P T).zMSR)
        atTop (𝓝 1) := by
  classical
  let P : (T : ℕ) →
      StochCapacityParams (T + 1) 2 1 (chainScenarioTree (T + 1) (Nat.succ_pos T)) :=
    fun T ↦
      { hM := by decide
        hN := by decide
        maintCost := fun _ i ↦ if i = 0 then 10 else 6
        opCost := fun _ _ _ ↦ 2
        unitCap := fun _ i ↦ if i = 0 then 100 else 50
        demand := fun t _ ↦ 50 * ((t.val : ℝ) + 1)
        lam := fun _ ↦ 1 / 2
        alpha := fun _ ↦ 3 / 4
        maintCost_nonneg := fun _ i ↦ by fin_cases i <;> norm_num
        opCost_nonneg := fun _ _ _ ↦ by norm_num
        unitCap_pos := fun _ i ↦ by fin_cases i <;> norm_num
        demand_nonneg := fun t _ ↦ by positivity
        lam_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩
        alpha_mem := fun _ ↦ ⟨by norm_num, by norm_num⟩ }
  have hexOut : ∀ T, ∃ xH etaH yH uH, (P T).IsApproxAlgOutput (1 : ℝ) xH etaH yH uH :=
    fun T ↦ (P T).exists_isApproxAlgOutput (by norm_num)
  choose xH etaH yH uH hout using hexOut
  let fMaxSeq : ℕ → ℝ := fun _ ↦ 10
  let cMinSeq : ℕ → ℝ := fun _ ↦ 2
  let dMinSeq : ℕ → ℝ := fun t ↦ 50 * ((t : ℝ) + 1)
  have hf_eq : ∀ T (t : Fin (T + 1)), (P T).fMax t ≤ fMaxSeq t.val := fun T t ↦ by
    rw [StochCapacityParams.fMax_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    fin_cases i <;> simp [P, fMaxSeq]; norm_num
  have hc_eq : ∀ T (t : Fin (T + 1)), cMinSeq t.val ≤ (P T).cMin t := fun T t ↦ by
    rw [StochCapacityParams.cMin_def]
    exact Finset.le_inf' _ _ fun p _ ↦ by simp [P, cMinSeq]
  have hd_eq : ∀ T (t : Fin (T + 1)), dMinSeq t.val ≤ (P T).dMin t := fun T t ↦ by
    have hd : (P T).dMin t = 50 * ((t.val : ℝ) + 1) := by
      simp [StochCapacityParams.dMin_def, P, chainScenarioTree_stageNodes]
    rw [hd]
  have hc_pos : ∀ t : ℕ, 0 < cMinSeq t := fun _ ↦ by norm_num
  have hd_pos : ∀ t : ℕ, 0 < dMinSeq t := fun t ↦ by positivity
  have hf_O : fMaxSeq =O[atTop] (fun _ ↦ (1 : ℝ)) :=
    IsBigO.of_bound 10 (Eventually.of_forall fun _ ↦ by norm_num [fMaxSeq])
  have hc_Omega : (fun _ ↦ (1 : ℝ)) =O[atTop] cMinSeq :=
    IsBigO.of_bound (1 / 2) (Eventually.of_forall fun _ ↦ by norm_num [cMinSeq])
  have hd_Omega : (fun t : ℕ ↦ (t + 1 : ℝ)) =O[atTop] dMinSeq :=
    IsBigO.of_bound (1 / 50) (Eventually.of_forall fun t ↦ by
      simp only [dMinSeq, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (t + 1 : ℝ)),
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 50 * ((t : ℝ) + 1))]
      linarith)
  exact ⟨P, fMaxSeq, cMinSeq, dMinSeq, xH, etaH, yH, uH, hout, hf_eq, hc_eq, hd_eq, hc_pos,
    hd_pos, hf_O, hc_Omega, hd_Omega,
    tendsto_approxAlg_ratio_one_of_isBigO P fMaxSeq cMinSeq dMinSeq hf_eq hc_eq hd_eq hc_pos
      hd_pos hf_O hc_Omega hd_Omega (fun _ ↦ 1) xH etaH yH uH hout⟩

end Papers.arxiv_2411_01370
