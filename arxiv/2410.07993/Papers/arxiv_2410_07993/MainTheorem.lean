module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.BalancedMatching
public import Papers.arxiv_2410_07993.WarmUp
public import Papers.arxiv_2410_07993.Grouping
public import Papers.arxiv_2410_07993.PartialOrder
public import Papers.arxiv_2410_07993.SwapCounting

import Papers.arxiv_2410_07993.ConeApprox
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Uniform Bound on Almost Colour-Balanced Perfect Matchings

Formalization of Hollom's uniform discrepancy bound (`arXiv:2410.07993`): every colour-balanced
`k`-edge-colouring of `K_{2kn}` admits a perfect matching `M` with matching discrepancy
`c.matchingDiscrepancy M n ≤ 4 ^ (k ^ 2)`. Combining the normalized row-sum monotonicity
(`xi_div_groupSize_strictMono`), the weighted Chebyshev inequality (`phi_lt_zero`), and the bucket
Abel-summation nonnegativity argument (`claim_phi_nonneg`) forces any greedy-stable colour
partition associated to a quadratic-weight-minimizing perfect matching to have a single group
(`P.t = 1`), yielding the uniform bound from `discrepancy_le_of_t_eq_one`. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.xi_div_groupSize_eq`: exact formula for `ξ_i / |A_i|`.
- `Papers.arxiv_2410_07993.xi_div_groupSize_strictMono`: strict monotonicity of
  `i ↦ ξ_i / |A_i|`.
- `Papers.arxiv_2410_07993.xi_div_groupSize_ne_sub_three_of_pGroup_pos`,
  `Papers.arxiv_2410_07993.counterexample_xi_div_groupSize_sub_three`: general non-equality when
  `p_i > 0` and concrete shared-carrier refutation on `K_8` (`k = 4, n = 1`, satisfying
  `HasNoContradictingSwap`, `Antitone`, and `IsGreedyStable`) of the literal `2 * k * n - 3`
  coefficient printed in `main.tex:L461-462`.
- `Papers.arxiv_2410_07993.phi_lt_zero`: strict negativity `∑ i, a_i * r_i < 0` for strictly
  decreasing `a` and strictly increasing `r_i / |A_i|` with zero total sum.
- `Papers.arxiv_2410_07993.claim_phi_nonneg`: nonnegativity `0 ≤ ∑ i, a_i * ξ_i`
  (`main.tex:L479-481`) from bucket prefix nonnegativity via discrete Abel summation.
- `Papers.arxiv_2410_07993.counterexample_phi_proof_direction`: verified shared-carrier refutation
  on `k = 5, t = 4` of the reversed inequality and transfer direction in `main.tex:L489-494`.
- `Papers.arxiv_2410_07993.greedyPartition_t_eq_one_of_no_contradicting_swap`: contradiction
  proof showing `P.t = 1` when `M` has no contradicting 2-edge swap.
- `Papers.arxiv_2410_07993.thm_main`, `Papers.arxiv_2410_07993.thm_main_two_mul_n_mul_k`,
  `Papers.arxiv_2410_07993.pardeyRautenbach_uniform_at_k`: uniform `4 ^ (k ^ 2)` bound.
- `Papers.arxiv_2410_07993.witness_thm_main_k4`,
  `Papers.arxiv_2410_07993.nonvacuity_thm_main_k6_obstruction`,
  `Papers.arxiv_2410_07993.nonvacuity_thm_main_k8_four_colors`: concrete `[Nontrivial]`
  nonvacuity witnesses on `K_4`, `K_6` (strictly positive forced discrepancy), and `K_8` (`4 ≤ k`).

## Source correspondence

Corresponds to `arXiv:2410.07993`:
- `thm:main`, `eq:target` (`main.tex:L91-98`): `thm_main`, `thm_main_two_mul_n_mul_k`,
  `pardeyRautenbach_uniform_at_k`.
- `subsec:contradiction` (`eq:y-partial-sum`, `eq:p-partial-sum`, `claim:positive-z-sums`,
  `main.tex:L479-481`): `xi_div_groupSize_eq`, `xi_div_groupSize_strictMono`, `phi_lt_zero`,
  `claim_phi_nonneg`, `greedyPartition_t_eq_one_of_no_contradicting_swap`.

## Formalization Notes

- In `subsec:contradiction` (`main.tex:L461-462`), expanding
  `(|A_i| n (2nk - 1) - p_i - 2 p_i (nk - 1)) / |A_i|` gives
  `n (2kn - 1) - (p_i / |A_i|) (2kn - 1)`, not `n (2kn - 1) - (p_i / |A_i|) (2kn - 3)`
  (`xi_div_groupSize_ne_sub_three_of_pGroup_pos`, `counterexample_xi_div_groupSize_sub_three`).
  The repaired identity with `2kn - 1` yields `xi_div_groupSize_strictMono` for `k ≥ 2`, `n ≥ 1`.
- In the proof of `claim_phi_nonneg` (`main.tex:L489-494`), the inequalities and transfer direction
  are written with reversed signs (`counterexample_phi_proof_direction`); both sign reversals
  cancel in the claim `0 ≤ ϕ` (`main.tex:L479-481`), proved here via discrete Abel summation.
  See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_07993

open SimpleGraph Finset
open scoped SimpleGraph.EdgeLabeling

/-! ### 1. Normalized Row Sums and Strict Monotonicity -/

section NormalizedRowSums

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

private lemma pGroup_le {k n : ℕ} (hk : 1 ≤ k) (hV : Fintype.card V = 2 * k * n)
    (hK : Fintype.card K = k) {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced)
    {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj] (eK : Fin k ≃ K)
    (P : ColorPartition k) (i : Fin P.t) :
    pGroup c M eK P i ≤ P.groupSize i * n * (2 * n * k - 1) := by
  have hbal : ∀ y : K, c.edgeCount y = n * (2 * n * k - 1) :=
    (TopEdgeLabeling.isColorBalanced_iff_forall_edgeCount_eq c
      (by rw [hV]; ring) hK hk).mp hc
  rw [pGroup_def, P.groupSize_def]
  calc ∑ x ∈ P.groupSet i, c.subgraphEdgeCount M (eK x)
      ≤ ∑ x ∈ P.groupSet i, c.edgeCount (eK x) :=
        Finset.sum_le_sum fun x _ ↦ c.subgraphEdgeCount_le_edgeCount M (eK x)
    _ = ∑ _x ∈ P.groupSet i, n * (2 * n * k - 1) :=
        Finset.sum_congr rfl fun x _ ↦ hbal (eK x)
    _ = #(P.groupSet i) * n * (2 * n * k - 1) := by
        rw [Finset.sum_const, smul_eq_mul, ← mul_assoc]

/-- Exact formula for the normalized row sum `ξ_i / |A_i|` in terms of `p_i / |A_i|`. -/
theorem xi_div_groupSize_eq {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k)
    (i : Fin P.t) :
    (xi c M hM eK P i : ℝ) / (P.groupSize i : ℝ) =
      (n : ℝ) * (2 * (k : ℝ) * n - 1) -
        ((pGroup c M eK P i : ℝ) / (P.groupSize i : ℝ)) * (2 * (k : ℝ) * n - 1) := by
  have hxi : (xi c M hM eK P i : ℝ) =
      ((∑ j : Fin P.t, yCount c M hM eK P i j : ℕ) : ℝ) -
        ((∑ j : Fin P.t, pCount c M eK P i j : ℕ) : ℝ) := by
    simp only [xi_def, zDiff_def, Int.cast_sum, Int.cast_sub, Int.cast_natCast,
      Finset.sum_sub_distrib, Nat.cast_sum]
  rw [sum_yCount_eq hk hV hK hc hM eK P i, sum_pCount_eq c hM hV eK P i] at hxi
  have hle : pGroup c M eK P i ≤ P.groupSize i * n * (2 * n * k - 1) :=
    pGroup_le hk hV hK hc eK P i
  have hkn : 1 ≤ k * n := Nat.mul_pos hk hn
  have h2nk : 1 ≤ 2 * n * k := by nlinarith
  rw [Nat.cast_sub hle] at hxi
  push_cast [hkn, h2nk] at hxi
  have hgs : (P.groupSize i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (P.groupSize_pos i).ne'
  rw [div_eq_iff hgs, hxi]
  calc (P.groupSize i : ℝ) * n * (2 * n * k - 1) - pGroup c M eK P i -
        2 * pGroup c M eK P i * (k * n - 1)
      = (n * (2 * (k : ℝ) * n - 1) -
          (pGroup c M eK P i : ℝ) / (P.groupSize i : ℝ) * (2 * (k : ℝ) * n - 1)) *
          P.groupSize i := by
        field_simp [hgs]
        ring

/-- For `n ≥ 1`, `k ≥ 2`, and a greedy-stable partition under antitone `m`, the normalized row
sum `i ↦ ξ_i / |A_i|` is strictly increasing. -/
theorem xi_div_groupSize_strictMono {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k)
    (hm : Antitone (fun j ↦ c.subgraphEdgeCount M (eK j)))
    (hstable : P.IsGreedyStable (fun j ↦ c.subgraphEdgeCount M (eK j))) :
    StrictMono (fun i : Fin P.t ↦ (xi c M hM eK P i : ℝ) / (P.groupSize i : ℝ)) := by
  intro i j hij
  dsimp only
  let m : Fin k → ℕ := fun r ↦ c.subgraphEdgeCount M (eK r)
  have hk1 : 1 ≤ k := by omega
  rw [xi_div_groupSize_eq hn hk1 hV hK hc hM eK P i,
    xi_div_groupSize_eq hn hk1 hV hK hc hM eK P j]
  have hpi_ge : P.groupSize i * P.groupMin m i ≤ pGroup c M eK P i := by
    rw [pGroup_def, P.groupSize_def]
    calc #(P.groupSet i) * P.groupMin m i
        = ∑ _x ∈ P.groupSet i, P.groupMin m i := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ P.groupSet i, m x :=
          Finset.sum_le_sum fun x hx ↦ P.groupMin_le_apply hm hx
  have hpj_le : pGroup c M eK P j ≤ P.groupSize j * P.groupMax m j := by
    rw [pGroup_def, P.groupSize_def]
    calc ∑ x ∈ P.groupSet j, m x
        ≤ ∑ _x ∈ P.groupSet j, P.groupMax m j :=
          Finset.sum_le_sum fun x hx ↦ P.apply_le_groupMax hm hx
      _ = #(P.groupSet j) * P.groupMax m j := by simp [Finset.sum_const]
  have hgap : P.groupMax m j < P.groupMin m i := by
    have hgt : 4 ^ ((k - P.t + 1) * k) < P.groupMin m i - P.groupMax m j :=
      gap_gt_of_lt hstable hm hij
    have hpow : 0 < 4 ^ ((k - P.t + 1) * k) := by positivity
    omega
  have hgi : (0 : ℝ) < P.groupSize i := by exact_mod_cast P.groupSize_pos i
  have hgj : (0 : ℝ) < P.groupSize j := by exact_mod_cast P.groupSize_pos j
  have havg_j : (pGroup c M eK P j : ℝ) / (P.groupSize j : ℝ) ≤ (P.groupMax m j : ℝ) := by
    rw [div_le_iff₀ hgj]
    exact_mod_cast (by simpa [mul_comm] using hpj_le :
      pGroup c M eK P j ≤ P.groupMax m j * P.groupSize j)
  have havg_i : (P.groupMin m i : ℝ) ≤ (pGroup c M eK P i : ℝ) / (P.groupSize i : ℝ) := by
    rw [le_div_iff₀ hgi]
    exact_mod_cast (by simpa [mul_comm] using hpi_ge :
      P.groupMin m i * P.groupSize i ≤ pGroup c M eK P i)
  have hgapR : (P.groupMax m j : ℝ) < (P.groupMin m i : ℝ) := by exact_mod_cast hgap
  have hcoeff : (0 : ℝ) < 2 * (k : ℝ) * n - 1 := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  nlinarith

end NormalizedRowSums

/-- For any group `i` containing at least one matching edge (`0 < pGroup c M eK P i`), the literal
`(2 * k * n - 3)` factor printed in `main.tex:L462` strictly disagrees with `ξ_i / |A_i|`. -/
theorem xi_div_groupSize_ne_sub_three_of_pGroup_pos {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {k n : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) {M : (⊤ : SimpleGraph V).Subgraph}
    [DecidableRel M.Adj] (hM : M.IsPerfectMatching) (eK : Fin k ≃ K) (P : ColorPartition k)
    (i : Fin P.t) (hpos : 0 < pGroup c M eK P i) :
    (xi c M hM eK P i : ℝ) / (P.groupSize i : ℝ) ≠
      (n : ℝ) * (2 * (k : ℝ) * n - 1) -
        ((pGroup c M eK P i : ℝ) / (P.groupSize i : ℝ)) * (2 * (k : ℝ) * n - 3) := by
  rw [xi_div_groupSize_eq hn hk hV hK hc hM eK P i]
  have hdiv_pos : (0 : ℝ) < (pGroup c M eK P i : ℝ) / (P.groupSize i : ℝ) :=
    div_pos (Nat.cast_pos.mpr hpos) (Nat.cast_pos.mpr (P.groupSize_pos i))
  intro heq
  linarith

private def k8RainbowColor (u v : Fin 8) : Fin 4 :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  if a = 0 then 0
  else if a = 1 ∨ (a = 2 ∧ b = 3) then 1
  else if a = 2 ∨ a = 4 then 2
  else 3

private def k8RainbowLabeling : TopEdgeLabeling (Fin 8) (Fin 4) :=
  EdgeLabeling.mk (fun u v _ ↦ k8RainbowColor u v)
    (fun u v _ ↦ by simp [k8RainbowColor, min_comm, max_comm])

private def k8Partner (u : Fin 8) : Fin 8 :=
  ![1, 0, 3, 2, 5, 4, 7, 6] u

private def k8RainbowMatching : (⊤ : SimpleGraph (Fin 8)).Subgraph where
  verts := Set.univ
  Adj u v := k8Partner u = v
  adj_sub {u v} h := by
    fin_cases u
    all_goals fin_cases v
    all_goals revert h
    all_goals decide
  edge_vert _ := Set.mem_univ _
  symm.symm u v h := by
    fin_cases u
    all_goals fin_cases v
    all_goals simp_all [k8Partner]

private instance instDecidableRelK8RainbowMatchingAdj : DecidableRel k8RainbowMatching.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (k8Partner u = v))

private lemma k8Rainbow_props :
    k8RainbowLabeling.IsColorBalanced ∧
      k8RainbowMatching.IsPerfectMatching ∧
      HasNoContradictingSwap k8RainbowLabeling k8RainbowMatching ∧
      ∀ j : Fin 4, k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j = 1 := by
  have he : ∀ j : Fin 4, k8RainbowLabeling.edgeCount j = 7 := by
    intro j
    rw [EdgeLabeling.edgeCount_def]
    fin_cases j <;> decide
  have hc : k8RainbowLabeling.IsColorBalanced :=
    (EdgeLabeling.isColorBalanced_iff k8RainbowLabeling).mpr fun a b ↦ (he a).trans (he b).symm
  have hM : k8RainbowMatching.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    fin_cases v <;> exact ⟨_, rfl, fun w (hw : k8Partner _ = w) ↦ hw.symm⟩
  have hcnt : ∀ j : Fin 4, k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j = 1 := by
    intro j
    rw [EdgeLabeling.subgraphEdgeCount_def]
    fin_cases j <;> decide
  have hno : HasNoContradictingSwap k8RainbowLabeling k8RainbowMatching := by
    rw [hasNoContradictingSwap_iff]
    intro u v x y huv hxy _ hux hvy
    rw [hcnt, hcnt, hcnt, hcnt]
    omega
  exact ⟨hc, hM, hno, hcnt⟩

/-- Shared-carrier counterexample on `K_8` (`n = 1, k = 4`, satisfying `4 ≤ k`, colour-balance,
`HasNoContradictingSwap`, antitone counts, and greedy stability) refuting the literal
`(2 * k * n - 3)` factor printed in `main.tex:L461-462` for both the greedy-stable partition
(`t = 1`) and the discrete partition (`t = 4`). -/
theorem counterexample_xi_div_groupSize_sub_three :
    ∃ (k n : ℕ) (c : TopEdgeLabeling (Fin (2 * k * n)) (Fin k))
      (M : (⊤ : SimpleGraph (Fin (2 * k * n))).Subgraph) (hM : M.IsPerfectMatching)
      (P₁ P₄ : ColorPartition k) (i₁ : Fin P₁.t) (i₄ : Fin P₄.t),
      4 ≤ k ∧ 1 ≤ n ∧ c.IsColorBalanced ∧ P₁.t = 1 ∧ 2 ≤ P₄.t ∧
        ∀ [DecidableRel M.Adj],
          HasNoContradictingSwap c M ∧
          Antitone (fun j ↦ c.subgraphEdgeCount M j) ∧
          P₁.IsGreedyStable (fun j ↦ c.subgraphEdgeCount M j) ∧
          (∑ r : Fin P₁.t, P₁.groupWidth (fun j ↦ c.subgraphEdgeCount M j) r ≤
            ∑ j ∈ Finset.Icc 1 (k - P₁.t), 4 ^ (j * k)) ∧
          (xi c M hM (Equiv.refl (Fin k)) P₁ i₁ : ℝ) / (P₁.groupSize i₁ : ℝ) ≠
            (n : ℝ) * (2 * (k : ℝ) * n - 1) -
              ((pGroup c M (Equiv.refl (Fin k)) P₁ i₁ : ℝ) / (P₁.groupSize i₁ : ℝ)) *
                (2 * (k : ℝ) * n - 3) ∧
          (xi c M hM (Equiv.refl (Fin k)) P₄ i₄ : ℝ) / (P₄.groupSize i₄ : ℝ) ≠
            (n : ℝ) * (2 * (k : ℝ) * n - 1) -
              ((pGroup c M (Equiv.refl (Fin k)) P₄ i₄ : ℝ) / (P₄.groupSize i₄ : ℝ)) *
                (2 * (k : ℝ) * n - 3) := by
  obtain ⟨hc, hM, hno, hcnt⟩ := k8Rainbow_props
  let P₁ : ColorPartition 4 :=
    ⟨1, le_rfl, by decide, ![0, 4], rfl, rfl, fun a b hab ↦ by revert a b hab; decide⟩
  let P₄ : ColorPartition 4 := discreteColorPartition 4 (by decide)
  let i₁ : Fin P₁.t := ⟨0, P₁.ht⟩
  let i₄ : Fin P₄.t := ⟨0, P₄.ht⟩
  refine ⟨4, 1, k8RainbowLabeling, k8RainbowMatching, hM, P₁, P₄, i₁, i₄,
    le_rfl, le_rfl, hc, rfl, by rw [discreteColorPartition_t]; decide,
    fun [dM : DecidableRel k8RainbowMatching.Adj] ↦ ?_⟩
  obtain rfl := Subsingleton.elim dM instDecidableRelK8RainbowMatchingAdj
  have hm_anti :
      Antitone (fun j : Fin 4 ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j) :=
    fun a b _ ↦ by dsimp only; rw [hcnt a, hcnt b]
  have hst₁ : P₁.IsGreedyStable
      (fun j ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j) :=
    (P₁.isGreedyStable_iff _).mpr (Or.inl rfl)
  have hw₁ : ∑ r : Fin P₁.t,
        P₁.groupWidth (fun j ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j) r ≤
      ∑ j ∈ Finset.Icc 1 (4 - P₁.t), 4 ^ (j * 4) := by
    have h0 : ∑ r : Fin P₁.t,
        P₁.groupWidth (fun j ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j) r = 0 := by
      change (∑ r : Fin 1, P₁.groupWidth _ r) = 0
      rw [Fin.sum_univ_one, P₁.groupWidth_def, P₁.groupMax_def, P₁.groupMin_def, hcnt, hcnt]
    rw [h0]
    exact Nat.zero_le _
  have hp₁ : 0 < pGroup k8RainbowLabeling k8RainbowMatching (Equiv.refl (Fin 4)) P₁ i₁ := by
    obtain ⟨x, hx⟩ := P₁.groupSet_nonempty i₁
    have hle := Finset.single_le_sum
      (f := fun y ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching y)
      (fun _ _ ↦ Nat.zero_le _) hx
    rw [pGroup_def]
    simp only [Equiv.refl_apply]
    have hx1 : k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching x = 1 := hcnt x
    omega
  have hp₄ : 0 < pGroup k8RainbowLabeling k8RainbowMatching (Equiv.refl (Fin 4)) P₄ i₄ := by
    obtain ⟨x, hx⟩ := P₄.groupSet_nonempty i₄
    have hle := Finset.single_le_sum
      (f := fun y ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching y)
      (fun _ _ ↦ Nat.zero_le _) hx
    rw [pGroup_def]
    simp only [Equiv.refl_apply]
    have hx1 : k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching x = 1 := hcnt x
    omega
  exact ⟨hno, hm_anti, hst₁, hw₁,
    xi_div_groupSize_ne_sub_three_of_pGroup_pos le_rfl (by decide) (by simp) (by simp) hc hM
      (Equiv.refl (Fin 4)) P₁ i₁ hp₁,
    xi_div_groupSize_ne_sub_three_of_pGroup_pos le_rfl (by decide) (by simp) (by simp) hc hM
      (Equiv.refl (Fin 4)) P₄ i₄ hp₄⟩

/-! ### 2. Weighted Chebyshev Sign Inequality -/

section WeightedChebyshev

/-- If `a` is strictly decreasing, `r_i / |A_i|` is strictly increasing, `∑ i, r_i = 0`, and
`2 ≤ P.t`, then `∑ i, a_i * r_i < 0`. -/
theorem phi_lt_zero {k : ℕ} {P : ColorPartition k} (ht : 2 ≤ P.t)
    {a r : Fin P.t → ℝ} (ha : StrictAnti a)
    (hr_mono : StrictMono (fun i ↦ r i / (P.groupSize i : ℝ)))
    (hr_sum : ∑ i : Fin P.t, r i = 0) :
    ∑ i : Fin P.t, a i * r i < 0 := by
  let w : Fin P.t → ℝ := fun i ↦ (P.groupSize i : ℝ)
  let v : Fin P.t → ℝ := fun i ↦ r i / w i
  have hw_pos : ∀ i : Fin P.t, 0 < w i := fun i ↦ by dsimp [w]; exact_mod_cast P.groupSize_pos i
  have hr_eq : ∀ i : Fin P.t, r i = w i * v i := fun i ↦ by
    dsimp [v]
    rw [mul_div_cancel₀ _ (hw_pos i).ne']
  let F : Fin P.t → Fin P.t → ℝ := fun i j ↦ w i * w j * (a i - a j) * (v i - v j)
  let W : ℝ := ∑ j : Fin P.t, w j
  have hW_pos : 0 < W := Finset.sum_pos (fun j _ ↦ hw_pos j) ⟨⟨0, P.ht⟩, Finset.mem_univ _⟩
  have hpt : ∀ i j : Fin P.t,
      F i j = w j * (a i * r i) - (w i * a i) * r j - r i * (w j * a j) + w i * (a j * r j) :=
    fun i j ↦ by
      dsimp [F]
      rw [hr_eq i, hr_eq j]
      ring
  have hsum_id : ∑ i : Fin P.t, ∑ j : Fin P.t, F i j = 2 * W * ∑ i : Fin P.t, a i * r i := by
    calc ∑ i : Fin P.t, ∑ j : Fin P.t, F i j
        = ∑ i : Fin P.t, ∑ j : Fin P.t,
            (w j * (a i * r i) - (w i * a i) * r j - r i * (w j * a j) + w i * (a j * r j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hpt i j
      _ = (∑ i : Fin P.t, ∑ j : Fin P.t, w j * (a i * r i)) -
            (∑ i : Fin P.t, ∑ j : Fin P.t, (w i * a i) * r j) -
            (∑ i : Fin P.t, ∑ j : Fin P.t, r i * (w j * a j)) +
            ∑ i : Fin P.t, ∑ j : Fin P.t, w i * (a j * r j) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = W * (∑ i : Fin P.t, a i * r i) - (∑ i : Fin P.t, w i * a i) * (∑ j : Fin P.t, r j) -
            (∑ i : Fin P.t, r i) * (∑ j : Fin P.t, w j * a j) +
            W * ∑ j : Fin P.t, a j * r j := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, W]
      _ = 2 * W * ∑ i : Fin P.t, a i * r i := by
          rw [hr_sum]
          ring
  have hF_nonpos : ∀ i j : Fin P.t, F i j ≤ 0 := fun i j ↦ by
    dsimp [F]
    rcases lt_trichotomy i j with hij | rfl | hij
    · have ha_pos : 0 < a i - a j := sub_pos.mpr (ha hij)
      have hv_neg : v i - v j < 0 := sub_neg.mpr (hr_mono hij)
      have hw_mul : 0 < w i * w j := mul_pos (hw_pos i) (hw_pos j)
      exact (mul_neg_of_pos_of_neg (mul_pos hw_mul ha_pos) hv_neg).le
    · simp
    · have ha_neg : a i - a j < 0 := sub_neg.mpr (ha hij)
      have hv_pos : 0 < v i - v j := sub_pos.mpr (hr_mono hij)
      have hw_mul : 0 < w i * w j := mul_pos (hw_pos i) (hw_pos j)
      exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hw_mul ha_neg) hv_pos).le
  let i₀ : Fin P.t := ⟨0, by omega⟩
  let j₀ : Fin P.t := ⟨1, by omega⟩
  have hij0 : i₀ < j₀ := Fin.mk_lt_mk.mpr (by decide)
  have hF_neg0 : F i₀ j₀ < 0 := by
    dsimp [F]
    have ha_pos : 0 < a i₀ - a j₀ := sub_pos.mpr (ha hij0)
    have hv_neg : v i₀ - v j₀ < 0 := sub_neg.mpr (hr_mono hij0)
    have hw_mul : 0 < w i₀ * w j₀ := mul_pos (hw_pos i₀) (hw_pos j₀)
    exact mul_neg_of_pos_of_neg (mul_pos hw_mul ha_pos) hv_neg
  have hdouble_neg : ∑ i : Fin P.t, ∑ j : Fin P.t, F i j < 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest1 : ∑ j ∈ Finset.univ.erase j₀, F i₀ j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hF_nonpos i₀ j
    have hrest2 : ∑ i ∈ Finset.univ.erase i₀, ∑ j : Fin P.t, F i j ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ hF_nonpos i j
    linarith
  rw [hsum_id] at hdouble_neg
  have h2W : 0 < 2 * W := by linarith
  nlinarith

end WeightedChebyshev

/-! ### 3. Nonnegativity via Discrete Abel Summation -/

section AbelSummation

private lemma abel_sum_nonneg_succ (n : ℕ) (A Z : Fin (n + 1) → ℝ) (hA : Antitone A)
    (hZ_sum : ∑ q : Fin (n + 1), Z q = 0)
    (hS : ∀ h : ℕ, 0 ≤ ∑ q : Fin (n + 1), if q.1 < h then Z q else 0) :
    0 ≤ ∑ q : Fin (n + 1), A q * Z q := by
  let S : ℕ → ℝ := fun h ↦ ∑ q : Fin (n + 1), if q.1 < h then Z q else 0
  have hS0 : S 0 = 0 := by
    dsimp [S]
    simp
  have hSn : S (n + 1) = 0 := by
    dsimp [S]
    calc (∑ q : Fin (n + 1), if q.1 < n + 1 then Z q else 0)
        = ∑ q : Fin (n + 1), Z q := Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]
      _ = 0 := hZ_sum
  have hZ_diff : ∀ q : Fin (n + 1), Z q = S (q.1 + 1) - S q.1 := fun q ↦ by
    dsimp [S]
    rw [← Finset.sum_sub_distrib]
    trans ∑ r : Fin (n + 1), if r = q then Z r else 0
    · simp
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hrq : r = q
      · subst hrq
        simp
      · have hne : r.1 ≠ q.1 := fun h ↦ hrq (Fin.ext h)
        by_cases hlt : r.1 < q.1
        · have h1 : r.1 < q.1 + 1 := by omega
          simp [hrq, hlt, h1]
        · have h1 : ¬ r.1 < q.1 + 1 := by omega
          simp [hrq, hlt, h1]
  have hsum_diff : ∑ q : Fin (n + 1), A q * Z q =
      (∑ q : Fin (n + 1), A q * S (q.1 + 1)) - ∑ q : Fin (n + 1), A q * S q.1 := by
    calc ∑ q : Fin (n + 1), A q * Z q
        = ∑ q : Fin (n + 1), (A q * S (q.1 + 1) - A q * S q.1) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [hZ_diff q, mul_sub]
      _ = (∑ q : Fin (n + 1), A q * S (q.1 + 1)) - ∑ q : Fin (n + 1), A q * S q.1 := by
          rw [Finset.sum_sub_distrib]
  have h1 : ∑ q : Fin (n + 1), A q * S (q.1 + 1) = ∑ q : Fin n, A q.castSucc * S (q.1 + 1) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last n).1 + 1 = n + 1 := by simp
    rw [hlast, hSn, mul_zero, add_zero]
    rfl
  have h2 : ∑ q : Fin (n + 1), A q * S q.1 = ∑ q : Fin n, A q.succ * S (q.1 + 1) := by
    rw [Fin.sum_univ_succ]
    have hzero : (0 : Fin (n + 1)).1 = 0 := rfl
    rw [hzero, hS0, mul_zero, zero_add]
    rfl
  rw [hsum_diff, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun q _ ↦ ?_
  have hAq : A q.succ ≤ A q.castSucc := hA (Fin.castSucc_le_succ q)
  have hSq : 0 ≤ S (q.1 + 1) := hS (q.1 + 1)
  nlinarith

/-- Nonnegativity claim `0 ≤ ϕ` (`main.tex:L479-481`): under `HasNoContradictingSwap c M`, any
real weight vector `a : Fin P.t → ℝ` preserving `PairEquiv` with equality and `PairGt` weakly
satisfies `0 ≤ ∑ i, a_i * ξ_i`. -/
theorem claim_phi_nonneg {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    {k : ℕ} {c : TopEdgeLabeling V K} {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hno : HasNoContradictingSwap c M)
    (eK : Fin k ≃ K) (P : ColorPartition k) (a : Fin P.t → ℝ)
    (heq : ∀ p q : Fin P.t × Fin P.t,
      PairEquiv P (fun j ↦ c.subgraphEdgeCount M (eK j)) p q →
        a p.1 + a p.2 = a q.1 + a q.2)
    (hgt : ∀ p q : Fin P.t × Fin P.t,
      PairGt P (fun j ↦ c.subgraphEdgeCount M (eK j)) p q →
        a q.1 + a q.2 ≤ a p.1 + a p.2) :
    0 ≤ ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ) := by
  classical
  let m : Fin k → ℕ := fun j ↦ c.subgraphEdgeCount M (eK j)
  let s : ℕ := bucketCount P m
  have hs_pos : 0 < s := bucketCount_pos P m
  let Z : Fin s → ℝ := fun q ↦ ∑ p ∈ bucket P m q, (zDiff c M hM eK P p.1 p.2 : ℝ)
  let A : Fin s → ℝ := fun q ↦
    let p := (bucket_nonempty P m q).choose
    a p.1 + a p.2
  have hA_anti : Antitone A := by
    intro q₁ q₂ hq
    let p₁ := (bucket_nonempty P m q₁).choose
    let p₂ := (bucket_nonempty P m q₂).choose
    have hp₁ : bucketOf P m p₁ = q₁ :=
      (mem_bucket_iff p₁ q₁).mp (bucket_nonempty P m q₁).choose_spec
    have hp₂ : bucketOf P m p₂ = q₂ :=
      (mem_bucket_iff p₂ q₂).mp (bucket_nonempty P m q₂).choose_spec
    exact bucketOf_le_add_ge heq hgt (by rw [hp₁, hp₂]; exact hq)
  have hdouble : 2 * ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ) =
      ∑ p : Fin P.t × Fin P.t, (a p.1 + a p.2) * (zDiff c M hM eK P p.1 p.2 : ℝ) := by
    have hleft : ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ) =
        ∑ i : Fin P.t, ∑ j : Fin P.t, a i * (zDiff c M hM eK P i j : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [xi_def, Int.cast_sum, Finset.mul_sum]
    have hright : ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ) =
        ∑ i : Fin P.t, ∑ j : Fin P.t, a j * (zDiff c M hM eK P i j : ℝ) := by
      calc ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ)
          = ∑ j : Fin P.t, ∑ i : Fin P.t, a j * (zDiff c M hM eK P j i : ℝ) := hleft
        _ = ∑ i : Fin P.t, ∑ j : Fin P.t, a j * (zDiff c M hM eK P j i : ℝ) := Finset.sum_comm
        _ = ∑ i : Fin P.t, ∑ j : Fin P.t, a j * (zDiff c M hM eK P i j : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
              rw [zDiff_symm]
    calc 2 * ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ)
        = (∑ i : Fin P.t, ∑ j : Fin P.t, a i * (zDiff c M hM eK P i j : ℝ)) +
            (∑ i : Fin P.t, ∑ j : Fin P.t, a j * (zDiff c M hM eK P i j : ℝ)) := by
          rw [two_mul]
          exact congrArg₂ (· + ·) hleft hright
      _ = ∑ i : Fin P.t, ∑ j : Fin P.t, (a i + a j) * (zDiff c M hM eK P i j : ℝ) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ p : Fin P.t × Fin P.t, (a p.1 + a p.2) * (zDiff c M hM eK P p.1 p.2 : ℝ) := by
          rw [Fintype.sum_prod_type]
  have hfib : ∑ p : Fin P.t × Fin P.t, (a p.1 + a p.2) * (zDiff c M hM eK P p.1 p.2 : ℝ) =
      ∑ q : Fin s, A q * Z q := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := bucketOf P m) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hset : Finset.univ.filter (fun p : Fin P.t × Fin P.t ↦ bucketOf P m p = q) =
        bucket P m q := by
      ext p
      simp [mem_bucket_iff]
    rw [hset]
    let pq := (bucket_nonempty P m q).choose
    have hpq : bucketOf P m pq = q :=
      (mem_bucket_iff pq q).mp (bucket_nonempty P m q).choose_spec
    calc ∑ p ∈ bucket P m q, (a p.1 + a p.2) * (zDiff c M hM eK P p.1 p.2 : ℝ)
        = ∑ p ∈ bucket P m q, A q * (zDiff c M hM eK P p.1 p.2 : ℝ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hbp : bucketOf P m p = q := (mem_bucket_iff p q).mp hp
          have heq' : a p.1 + a p.2 = a pq.1 + a pq.2 :=
            bucketOf_eq_add_eq heq (hbp.trans hpq.symm)
          dsimp [A]
          rw [heq']
      _ = A q * Z q := by rw [← Finset.mul_sum]
  have hZ_sum : ∑ q : Fin s, Z q = 0 := by
    dsimp [Z]
    have hfibZ : ∑ q : Fin s, ∑ p ∈ Finset.univ.filter (fun p ↦ bucketOf P m p = q),
          (zDiff c M hM eK P p.1 p.2 : ℝ) =
        ∑ p : Fin P.t × Fin P.t, (zDiff c M hM eK P p.1 p.2 : ℝ) :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hset : ∀ q : Fin s,
        Finset.univ.filter (fun p : Fin P.t × Fin P.t ↦ bucketOf P m p = q) = bucket P m q :=
      fun q ↦ by ext p; simp [mem_bucket_iff]
    simp_rw [← hset, hfibZ, Fintype.sum_prod_type]
    exact_mod_cast sum_zDiff_eq_zero c hM eK P
  have hS : ∀ h : ℕ, 0 ≤ ∑ q : Fin s, if q.1 < h then Z q else 0 := fun h ↦ by
    let Hq : Finset (Fin s) := Finset.univ.filter fun q ↦ q.1 < h
    let Hp : Finset (Fin P.t × Fin P.t) := Finset.univ.filter fun p ↦ (bucketOf P m p).1 < h
    have hsplit : ∑ q : Fin s, (if q.1 < h then Z q else 0) =
        ∑ q ∈ Hq, ∑ p ∈ Hp.filter (fun p ↦ bucketOf P m p = q),
          (zDiff c M hM eK P p.1 p.2 : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      dsimp [Z]
      congr 1
      ext p
      simp only [Hp, Hq, Finset.mem_filter, Finset.mem_univ, true_and, mem_bucket_iff] at hq ⊢
      exact ⟨fun hp ↦ ⟨by rw [hp]; exact hq, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩
    rw [hsplit, Finset.sum_fiberwise_of_maps_to (s := Hp) (t := Hq) (g := bucketOf P m)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
    exact_mod_cast claim_positive_z_sums hM hno eK P h
  obtain ⟨s', hs'⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  have hs_eq : s' + 1 = s := hs'.symm
  let e : Fin (s' + 1) ≃ Fin s := (Fin.castOrderIso hs_eq).toEquiv
  have habel := abel_sum_nonneg_succ s' (A ∘ e) (Z ∘ e)
    (fun x y hxy ↦ hA_anti (show e x ≤ e y from hxy))
    (by
      change ∑ q : Fin (s' + 1), Z (e q) = 0
      rw [Equiv.sum_comp e Z, hZ_sum])
    (fun h ↦ by
      have hsub := hS h
      rw [← Equiv.sum_comp e (fun q : Fin s ↦ if q.1 < h then Z q else 0)] at hsub
      simpa [e] using hsub)
  have hsum_eq : ∑ q : Fin (s' + 1), (A ∘ e) q * (Z ∘ e) q = ∑ q : Fin s, A q * Z q :=
    Equiv.sum_comp e (fun q ↦ A q * Z q)
  rw [hsum_eq, ← hfib, ← hdouble] at habel
  linarith

end AbelSummation

/-- Shared-carrier counterexample on `k = 5, t = 4` (satisfying `4 ≤ k` and `P.t < k`) refuting
the reversed inequality and weight-transfer direction printed in `main.tex:L489-494`: under all
structural assumptions and weights `a` from `exists_approx_weights`, pairs `(0, 0)` and `(3, 3)`
satisfy `bucketOf P m (0, 0) ≤ bucketOf P m (3, 3)` yet `¬ (a 0 + a 0 ≤ a 3 + a 3)`, and moving
symmetric weight `ζ = 1` from `(0, 0)` to `(3, 3)` violates both nonnegativity of the first
bucket prefix sum and `0 ≤ ∑ i, a i * (∑ j, z i j)`. -/
theorem counterexample_phi_proof_direction :
    let k : ℕ := 5
    let bd : Fin 5 → ℕ := ![0, 2, 3, 4, 5]
    let P : ColorPartition 5 :=
      ⟨4, by decide, by decide, bd, rfl, rfl, fun i j hij ↦ by revert i j hij; decide⟩
    let m : Fin 5 → ℕ := ![5000000, 5000000, 3500000, 2000000, 0]
    let i₀ : Fin P.t := ⟨0, P.ht⟩
    let i₁ : Fin P.t := ⟨3, by decide⟩
    4 ≤ k ∧ P.t < k ∧ 2 ≤ P.t ∧ Antitone m ∧ P.IsGreedyStable m ∧
      (∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) ∧
      ∃ a : Fin P.t → ℝ,
        StrictAnti a ∧
        (∀ p q : Fin P.t × Fin P.t, PairEquiv P m p q → a p.1 + a p.2 = a q.1 + a q.2) ∧
        (∀ p q : Fin P.t × Fin P.t, PairGt P m p q → a q.1 + a q.2 ≤ a p.1 + a p.2) ∧
        i₀ ≤ i₀ ∧ i₁ ≤ i₁ ∧ bucketOf P m (i₀, i₀) ≤ bucketOf P m (i₁, i₁) ∧
        ¬ (a i₀ + a i₀ ≤ a i₁ + a i₁) ∧
        let z : Fin P.t → Fin P.t → ℝ := fun u v ↦
          if u = i₀ ∧ v = i₀ then -2 else if u = i₁ ∧ v = i₁ then 2 else 0
        (∀ u v, z u v = z v u) ∧
        (∑ u : Fin P.t, ∑ v : Fin P.t, z u v = 0) ∧
        (∑ p ∈ Finset.univ.filter (fun p : Fin P.t × Fin P.t ↦
            (bucketOf P m p).1 < (bucketOf P m (i₀, i₀)).1 + 1), z p.1 p.2 < 0) ∧
        (∑ u : Fin P.t, a u * (∑ v : Fin P.t, z u v) < 0) := by
  intro k bd P m i₀ i₁
  have hm : Antitone m := fun i j hij ↦ by
    revert i j hij
    decide
  have hstable : P.IsGreedyStable m := by
    rw [ColorPartition.isGreedyStable_iff]
    right
    intro i hi
    rcases i with ⟨idx, _⟩
    have hlt4 : idx + 1 < 4 := hi
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl
    · change 4 ^ ((5 - 4 + 1) * 5) <
        P.groupMin m ⟨0, by decide⟩ - P.groupMax m ⟨1, by decide⟩
      rw [P.groupMin_def, P.groupMax_def]
      decide
    · change 4 ^ ((5 - 4 + 1) * 5) <
        P.groupMin m ⟨1, by decide⟩ - P.groupMax m ⟨2, by decide⟩
      rw [P.groupMin_def, P.groupMax_def]
      decide
    · change 4 ^ ((5 - 4 + 1) * 5) <
        P.groupMin m ⟨2, by decide⟩ - P.groupMax m ⟨3, by decide⟩
      rw [P.groupMin_def, P.groupMax_def]
      decide
  have hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k) := by
    have h0 : ∑ i : Fin P.t, P.groupWidth m i = 0 := by
      change (∑ i : Fin 4, P.groupWidth m i) = 0
      simp only [Fin.sum_univ_four, P.groupWidth_def, P.groupMax_def, P.groupMin_def]
      decide
    rw [h0]
    exact Nat.zero_le _
  obtain ⟨a, ha_anti, ha_eq, ha_gt⟩ :=
    exists_approx_weights (k := 5) (by decide) (by decide) hm hstable hwidth
  have hb0 : bucketOf P m (i₀, i₀) = ⟨0, bucketCount_pos P m⟩ :=
    bucketOf_zero_zero (by decide) hm hstable hwidth
  have hbl : bucketOf P m (i₁, i₁) =
      ⟨bucketCount P m - 1, Nat.sub_lt (bucketCount_pos P m) one_pos⟩ :=
    bucketOf_last_last (by decide) hm hstable hwidth
  have hs7 : 7 ≤ bucketCount P m := by
    have hcard := lem_s_is_big_card (by decide) hm hstable hwidth
    change 2 * 4 - 1 ≤ bucketCount P m at hcard
    omega
  have hi_lt : i₀ < i₁ := by decide
  have ha_lt : a i₁ < a i₀ := ha_anti hi_lt
  refine ⟨by decide, by decide, by decide, hm, hstable, hwidth, a, ha_anti, ha_eq, ha_gt,
    le_rfl, le_rfl, ?_, ?_, ?_⟩
  · rw [hb0]
    exact Fin.le_def.mpr (Nat.zero_le _)
  · linarith
  · intro z
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v
      dsimp only [z]
      have h0 : (u = i₀ ∧ v = i₀) ↔ (v = i₀ ∧ u = i₀) := and_comm
      have h1 : (u = i₁ ∧ v = i₁) ↔ (v = i₁ ∧ u = i₁) := and_comm
      simp only [h0, h1]
    · dsimp only [z]
      change (∑ u : Fin 4, ∑ v : Fin 4,
        if u = 0 ∧ v = 0 then (-2 : ℝ) else if u = 3 ∧ v = 3 then 2 else 0) = 0
      simp only [Fin.sum_univ_four]
      norm_num
    · let H : Finset (Fin P.t × Fin P.t) :=
        Finset.univ.filter fun p ↦ (bucketOf P m p).1 < (bucketOf P m (i₀, i₀)).1 + 1
      change ∑ p ∈ H, z p.1 p.2 < 0
      have hmem : (i₀, i₀) ∈ H := by
        simp [H]
      have hnot_last : (i₁, i₁) ∉ H := by
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, hb0, hbl]
        omega
      have hsumH : ∑ p ∈ H, z p.1 p.2 = z i₀ i₀ := by
        refine Finset.sum_eq_single (i₀, i₀) (fun p hp hpne ↦ ?_) (fun h ↦ absurd hmem h)
        dsimp only [z]
        split_ifs with h1 h2
        · exact absurd (Prod.ext h1.1 h1.2) hpne
        · have hp_eq : p = (i₁, i₁) := Prod.ext h2.1 h2.2
          exact absurd (hp_eq ▸ hp) hnot_last
        · rfl
      rw [hsumH]
      dsimp only [z]
      simp
    · dsimp only [z]
      change (∑ u : Fin 4, a u * ∑ v : Fin 4,
        if u = 0 ∧ v = 0 then (-2 : ℝ) else if u = 3 ∧ v = 3 then 2 else 0) < 0
      simp only [Fin.sum_univ_four]
      have ha_lt03 : a 3 < a 0 := ha_lt
      norm_num
      linarith

/-! ### 4. Main Uniform Discrepancy Theorem and Sanity Witness -/

section MainTheorem

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- Any greedy-stable colour partition associated to a perfect matching with no contradicting
2-edge swap in a colour-balanced `K_{2kn}` (`n ≥ 1`, `k ≥ 2`) must have a single group
(`P.t = 1`). -/
theorem greedyPartition_t_eq_one_of_no_contradicting_swap {k n : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced)
    {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hM : M.IsPerfectMatching) (hno : HasNoContradictingSwap c M)
    (eK : Fin k ≃ K) (P : ColorPartition k)
    (hm : Antitone (fun j ↦ c.subgraphEdgeCount M (eK j)))
    (hstable : P.IsGreedyStable (fun j ↦ c.subgraphEdgeCount M (eK j)))
    (hwidth : ∑ i : Fin P.t, P.groupWidth (fun j ↦ c.subgraphEdgeCount M (eK j)) i ≤
      ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    P.t = 1 := by
  by_contra ht1
  have ht2 : 2 ≤ P.t := by have := P.ht; omega
  obtain ⟨a, ha, heq, hgt⟩ := exists_approx_weights hk ht2 hm hstable hwidth
  have hr_mono : StrictMono (fun i : Fin P.t ↦
      ((xi c M hM eK P i : ℤ) : ℝ) / (P.groupSize i : ℝ)) :=
    xi_div_groupSize_strictMono hn hk hV hK hc hM eK P hm hstable
  have hr_sum : ∑ i : Fin P.t, (xi c M hM eK P i : ℝ) = 0 := by
    exact_mod_cast sum_xi_eq_zero c hM eK P
  have hlt : ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ) < 0 :=
    phi_lt_zero ht2 ha hr_mono hr_sum
  have hge : 0 ≤ ∑ i : Fin P.t, a i * (xi c M hM eK P i : ℝ) :=
    claim_phi_nonneg hM hno eK P a heq hgt
  linarith

/-- Hollom's uniform bound (`\label{thm:main}`, `main.tex:L91-98`): for all
`n ≥ 1` and `k ≥ 1`, every colour-balanced `k`-edge-colouring of `K_{2kn}` admits a perfect
matching `M` with discrepancy `c.matchingDiscrepancy M n ≤ 4 ^ (k ^ 2)`. -/
theorem thm_main {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k * n) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ 4 ^ (k ^ 2) := by
  classical
  obtain ⟨M, hM, -, hno_all⟩ := exists_min_weightSqSum_perfectMatching hn hk hV c
  refine ⟨M, hM, fun [DecidableRel M.Adj] ↦ ?_⟩
  by_cases hk1 : k = 1
  · have hV1 : Fintype.card V = 2 * n := by rw [hV, hk1, mul_one]
    have hK1 : Fintype.card K = 1 := by rw [hK, hk1]
    rw [c.matchingDiscrepancy_eq_zero_of_card_one hV1 hK1 hM]
    exact Nat.zero_le _
  · have hk2 : 2 ≤ k := by omega
    have hno : HasNoContradictingSwap c M := hno_all
    obtain ⟨eK, hm⟩ := exists_antitone_reindex hK (fun i : K ↦ c.subgraphEdgeCount M i)
    change Antitone (fun j ↦ c.subgraphEdgeCount M (eK j)) at hm
    obtain ⟨P, hstable, hwidth⟩ :=
      exists_greedyColorPartition hk (fun j ↦ c.subgraphEdgeCount M (eK j)) hm
    have ht1 : P.t = 1 :=
      greedyPartition_t_eq_one_of_no_contradicting_swap hn hk2 hV hK hc hM hno eK P hm
        hstable hwidth
    have hsum_m : ∑ j : Fin k, c.subgraphEdgeCount M (eK j) = n * k := by
      rw [Equiv.sum_comp eK (fun i ↦ c.subgraphEdgeCount M i),
        c.sum_subgraphEdgeCount_eq_card_edgeFinset M]
      have hcard := SimpleGraph.card_edgeFinset_spanningCoe_of_isPerfectMatching hM
      rw [hV, mul_assoc, mul_comm k n] at hcard
      exact Nat.eq_of_mul_eq_mul_left two_pos hcard
    have hwidth1 :
        ∑ i : Fin P.t, P.groupWidth (fun j ↦ c.subgraphEdgeCount M (eK j)) i ≤
          ∑ j ∈ Finset.Icc 1 (k - 1), 4 ^ (j * k) :=
      hwidth.trans_eq (by rw [ht1])
    have hdisc_le := discrepancy_le_of_t_eq_one hk hsum_m hm ht1 hwidth1
    have hdisc_eq : c.matchingDiscrepancy M n =
        ∑ j : Fin k, Int.natAbs ((c.subgraphEdgeCount M (eK j) : ℤ) - n) := by
      rw [c.matchingDiscrepancy_def M n]
      exact (Equiv.sum_comp eK (fun i ↦ Int.natAbs ((c.subgraphEdgeCount M i : ℤ) - n))).symm
    exact hdisc_eq ▸ hdisc_le

/-- Variant of `thm_main` (`\label{thm:main}`, `main.tex:L91-98`) with
vertex-count hypothesis written `2 * n * k`. -/
theorem thm_main_two_mul_n_mul_k {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * n * k) (hK : Fintype.card K = k)
    {c : TopEdgeLabeling V K} (hc : c.IsColorBalanced) :
    ∃ M : (⊤ : SimpleGraph V).Subgraph,
      M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ 4 ^ (k ^ 2) :=
  thm_main hn hk (by rw [hV]; ring) hK hc

/-- Uniform-in-`n` discrepancy bound for each fixed number of colours `k ≥ 1`, resolving the
`n`-independence aspect of `\label{conj:pardey}` (`main.tex:L67-77`) via `\label{thm:main}`
(`main.tex:L91-98`). -/
theorem pardeyRautenbach_uniform_at_k {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n →
      ∀ {W L : Type*} [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L],
        Fintype.card W = 2 * k * n → Fintype.card L = k →
        ∀ c : TopEdgeLabeling W L, c.IsColorBalanced →
          ∃ M : (⊤ : SimpleGraph W).Subgraph,
            M.IsPerfectMatching ∧ ∀ [DecidableRel M.Adj], c.matchingDiscrepancy M n ≤ C :=
  ⟨4 ^ (k ^ 2), fun _ hn _ _ _ _ _ _ hW hL c hc ↦ thm_main hn hk hW hL (c := c) hc⟩

end MainTheorem

/-- `[Nontrivial]` sanity witness on `K_4` (`n = 1, k = 2`): `thm_main` produces a perfect
matching satisfying the `4 ^ (2 ^ 2)` bound, and `k4BalancedMatching` attains discrepancy
`0 ≤ 16`. -/
theorem witness_thm_main_k4 :
    Nontrivial (Fin 4) ∧
      (∃ M : (⊤ : SimpleGraph (Fin 4)).Subgraph, M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj], k4BalancedLabeling.matchingDiscrepancy M 1 ≤ 4 ^ (2 ^ 2)) ∧
      (k4BalancedMatching.IsPerfectMatching ∧
        k4BalancedLabeling.matchingDiscrepancy k4BalancedMatching 1 ≤ 4 ^ (2 ^ 2)) := by
  have hw := witness_k4_colorBalanced_perfectMatching
  refine ⟨hw.1, thm_main (by decide) (by decide) (by decide) (by decide) hw.2.1,
    hw.2.2.2.1, ?_⟩
  rw [hw.2.2.2.2.1]
  decide

/-- `[Nontrivial]` joint-hypothesis nonvacuity witness on Pardey–Rautenbach's `K_6` obstruction
(`n = 1, k = 3`): `k6PardeyRautenbachLabeling` is colour-balanced, every perfect matching of `K_6`
has strictly positive discrepancy (`2 ≤ f(M)`, so exact colour-balance is impossible), and
`thm_main`, `thm_warm_up_lt`, and `thm_pardey` simultaneously witness perfect matchings satisfying
their respective discrepancy bounds. -/
theorem nonvacuity_thm_main_k6_obstruction :
    Nontrivial (Fin 6) ∧ k6PardeyRautenbachLabeling.IsColorBalanced ∧
      (∀ (M : (⊤ : SimpleGraph (Fin 6)).Subgraph) [DecidableRel M.Adj],
        M.IsPerfectMatching → 2 ≤ k6PardeyRautenbachLabeling.matchingDiscrepancy M 1) ∧
      (∃ M : (⊤ : SimpleGraph (Fin 6)).Subgraph, M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          2 ≤ k6PardeyRautenbachLabeling.matchingDiscrepancy M 1 ∧
          k6PardeyRautenbachLabeling.matchingDiscrepancy M 1 ≤ 4 ^ (3 ^ 2)) ∧
      (∃ M : (⊤ : SimpleGraph (Fin 6)).Subgraph, M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          (k6PardeyRautenbachLabeling.matchingDiscrepancy M 1 : ℝ) <
            (3 : ℝ) * Real.sqrt (2 * (1 : ℝ))) ∧
      (∃ M : (⊤ : SimpleGraph (Fin 6)).Subgraph, M.IsPerfectMatching ∧
        ∀ [DecidableRel M.Adj],
          (k6PardeyRautenbachLabeling.matchingDiscrepancy M 1 : ℝ) ≤
            3 * (3 : ℝ) * Real.sqrt ((3 : ℝ) * 1 * Real.log (2 * 3))) := by
  obtain ⟨hnt, hbal, -, hobs⟩ := witness_k6_pardeyRautenbach_obstruction
  obtain ⟨M₁, hM₁, hdisc₁⟩ := thm_main (n := 1) (k := 3) le_rfl (by decide) (by decide)
    (by decide) hbal
  refine ⟨hnt, hbal, hobs, ⟨M₁, hM₁, fun [DecidableRel M₁.Adj] ↦ ⟨hobs M₁ hM₁, hdisc₁⟩⟩,
    by simpa using thm_warm_up_lt (n := 1) (k := 3) le_rfl (by decide) (by decide) (by decide) hbal,
    by simpa using thm_pardey (n := 1) (k := 3) le_rfl (by decide) (by decide) (by decide) hbal⟩

/-- `[Nontrivial]` joint-hypothesis nonvacuity witness in the `4 ≤ k` regime (`K_8`, `n = 1, k = 4`)
for `thm_main` and `greedyPartition_t_eq_one_of_no_contradicting_swap`. -/
theorem nonvacuity_thm_main_k8_four_colors :
    Nontrivial (Fin 8) ∧
      ∃ (c : TopEdgeLabeling (Fin 8) (Fin 4)) (M : (⊤ : SimpleGraph (Fin 8)).Subgraph),
        c.IsColorBalanced ∧ M.IsPerfectMatching ∧
          ∀ [DecidableRel M.Adj],
            HasNoContradictingSwap c M ∧
            c.matchingDiscrepancy M 1 ≤ 4 ^ (4 ^ 2) ∧
            ∀ (P : ColorPartition 4),
              P.IsGreedyStable (fun j ↦ c.subgraphEdgeCount M j) →
              (∑ i : Fin P.t, P.groupWidth (fun j ↦ c.subgraphEdgeCount M j) i ≤
                ∑ j ∈ Finset.Icc 1 (4 - P.t), 4 ^ (j * 4)) →
              P.t = 1 := by
  obtain ⟨hc, hM, hno, hcnt⟩ := k8Rainbow_props
  refine ⟨inferInstance, k8RainbowLabeling, k8RainbowMatching, hc, hM,
    fun [dM : DecidableRel k8RainbowMatching.Adj] ↦ ?_⟩
  obtain rfl := Subsingleton.elim dM instDecidableRelK8RainbowMatchingAdj
  have hm_anti :
      Antitone (fun j : Fin 4 ↦ k8RainbowLabeling.subgraphEdgeCount k8RainbowMatching j) :=
    fun a b _ ↦ by dsimp only; rw [hcnt a, hcnt b]
  have hdisc : k8RainbowLabeling.matchingDiscrepancy k8RainbowMatching 1 ≤ 4 ^ (4 ^ 2) := by
    rw [k8RainbowLabeling.matchingDiscrepancy_def]
    simp_rw [hcnt]
    decide
  refine ⟨hno, hdisc, fun P hst hw ↦ ?_⟩
  exact greedyPartition_t_eq_one_of_no_contradicting_swap (n := 1) (k := 4) le_rfl (by decide)
    (by decide) (by decide) hc hM hno (Equiv.refl (Fin 4)) P hm_anti hst hw

end Papers.arxiv_2410_07993
