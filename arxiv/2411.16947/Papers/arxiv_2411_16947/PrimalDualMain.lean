module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, Sebastian Schubert, "Online
   $b$-Matching with Stochastic Rewards", arXiv:2411.16947, https://arxiv.org/abs/2411.16947.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16947.PrimalDual

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-Dual Analysis (Fact 1, Lemmas 11–14) and Theorems 2 & 3 (`arXiv:2411.16947`, §3 & App. A)

This module completes the primal-dual analysis of Algorithm 1 (`StochasticBalance`) from Section 3
and Appendix A of Susanne Albers and Sebastian Schubert, *Online $b$-Matching with Stochastic
Rewards* (`arXiv:2411.16947`):

* **Fact 1 (`fac:sbp`)**: `fact_summation_by_parts`.
* **Lemma 11 (`lem:x(s)`)**: `lemma_x_integral_expect_eq`, `lemma_x_cond_lower` (general
  weighted/variable-$b_s$), `lemma_x_cond_lower_unweighted` (Section 3 specialization), and the
  concrete disproof `lemma_x_eq_counterexample` showing that the literal equality in `main.tex:844`
  fails while the lower bound (`≥`, matching `main.tex:834, 850`) holds unconditionally.
* **Lemma 12 (`lem:y(r)`)**: `lemma_y_cond_lower` and `lemma_y_cond_lower_unweighted`.
* **Lemma 13 (`lem:probTo1`)**: exact finite-support Poisson-binomial variance bound
  `poissonBinom_var_le_mean`, Chebyshev tail bound `poissonBinom_ge_prob_le`, and asymptotic
  convergence `lemma_probTo1`.
* **Lemma 14 (`lem:condSatisfiability`)**: explicit monotone ratio `sbalRatio b → 1 - 1/e`,
  vanishing dual slack `dualEps b → 0`, and conditional dual feasibility
  `lemma_cond_satisfiability`.
* **Theorem 3 (`theo:ext`)**: `theorem_sbal_ext_opt` and `theorem_sbal_ext_sopt` (arbitrary
  vertex weights, variable capacities `b_s ≥ b_min`, arbitrary edge probabilities).
* **Theorem 2 (`theo:SBalSOPT`)**: `theorem_sbal_opt` and `theorem_sbal_sopt` (unweighted
  uniform capacity `b`).
* Non-degenerate joint non-vacuity witnesses for Theorems 2 and 3.
-/

open scoped ENNReal BigOperators Topology
open Filter MeasureTheory intervalIntegral

public section

namespace Papers.arxiv_2411_16947

open Cslib.Algorithms.Lean.OnlineMatching.AdWords
open BMatchingInstance

/-! ### Fact 1 (`fac:sbp`): Summation by Parts -/

/-- **Fact 1 (`fac:sbp`, Summation by Parts)** (`arXiv:2411.16947`, §3):
for any sequences `f g : ℕ → ℝ` and indices `m ≤ n + 1`,
`∑ k ∈ Icc m n, (f (k + 1) - f k) * g k = (f (n + 1) * g (n + 1) - f m * g m) -
  ∑ k ∈ Icc m n, f (k + 1) * (g (k + 1) - g k)`. -/
theorem fact_summation_by_parts (f g : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n + 1) :
    ∑ k ∈ Finset.Icc m n, (f (k + 1) - f k) * g k =
      (f (n + 1) * g (n + 1) - f m * g m) -
        ∑ k ∈ Finset.Icc m n, f (k + 1) * (g (k + 1) - g k) := by
  induction n with
  | zero =>
    by_cases hm0 : m = 0
    · subst hm0; simp; ring
    · have hm1 : m = 1 := by omega
      subst hm1; simp
  | succ n ih =>
    by_cases hle : m ≤ n + 1
    · rw [Finset.sum_Icc_succ_top hle, Finset.sum_Icc_succ_top hle, ih hle]
      ring
    · have hmeq : m = n + 2 := by omega
      subst hmeq
      have hemp : Finset.Icc (n + 2) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp]
      simp

/-! ### Lemma 11 (`lem:x(s)`) and literal-equality counterexample -/

/-- Prefix load `l_s^j = ∑_{i=1}^j p_{s, r_i}` along `R_s = assignedList G s zRest`
(`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def prefixLoad {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) (j : ℕ) : ℝ :=
  (((assignedList G s zRest).take j).map fun r ↦ G.prob s r).sum

/-- Integral quantity `I_j = (1 / b_s) * ∫_{-1}^{l_s^j - 1} f_{b_s}(x) dx`
(`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def prefixIntegral {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) (j : ℕ) : ℝ :=
  (1 / (G.cap s : ℝ)) * ∫ x in (-1 : ℝ)..(prefixLoad G s zRest j - 1), balanceF (G.cap s) x

/-- Conditional CDF `Pr_{Z_s}[L_s ≤ j | Z_{-s}]` (`arXiv:2411.16947`, §3). -/
@[expose] noncomputable def stopProbLE {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) (j : ℕ) : ℝ :=
  pmfExpect (G.serverPMF s) fun zS ↦ if stopIndex G s zRest zS ≤ j then 1 else 0

/-- `prefixLoad` at `j = 0` vanishes. -/
theorem prefixLoad_zero {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    prefixLoad G s zRest 0 = 0 := by
  simp [prefixLoad]

/-- `prefixIntegral` at `j = 0` vanishes (`I_0 = 0`). -/
theorem prefixIntegral_zero {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    prefixIntegral G s zRest 0 = 0 := by
  simp [prefixIntegral, prefixLoad_zero]

/-- `prefixLoad` is monotone non-decreasing in `j`. -/
theorem prefixLoad_mono {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    Monotone (prefixLoad G s zRest) := by
  intro a b hab
  unfold prefixLoad
  set R := assignedList G s zRest
  have hpref : R.take a <+: R.take b := by
    have : R.take a = (R.take b).take a := by rw [List.take_take, Nat.min_eq_left hab]
    rw [this]; exact List.take_prefix a _
  rcases hpref with ⟨t, ht⟩
  rw [← ht, List.map_append, List.sum_append]
  have ht_nn : 0 ≤ (t.map fun r ↦ G.prob s r).sum :=
    List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
      exact (G.prob_mem_Icc s r).1
  linarith

/-- `prefixIntegral` is monotone non-decreasing in `j` (so `0 ≤ I_{j+1} - I_j`). -/
theorem prefixIntegral_mono {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (hb : 1 ≤ G.cap s)
    (zRest : OtherEdges S T s → Bool) :
    Monotone (prefixIntegral G s zRest) := by
  intro a b hab
  unfold prefixIntegral
  have hb_pos : (0 : ℝ) < (G.cap s : ℝ) := Nat.cast_pos.mpr hb
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : prefixLoad G s zRest a - 1 ≤ prefixLoad G s zRest b - 1 := by
    linarith [prefixLoad_mono G s zRest hab]
  have hcont := continuous_balanceF hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) (prefixLoad G s zRest a - 1))
    (hcont.intervalIntegrable (prefixLoad G s zRest a - 1) (prefixLoad G s zRest b - 1))]
  have hnn : 0 ≤ ∫ x in (prefixLoad G s zRest a - 1)..(prefixLoad G s zRest b - 1),
      balanceF (G.cap s) x :=
    intervalIntegral.integral_nonneg hle fun x _ ↦ balanceF_nonneg (G.cap s) x
  linarith

/-- `Pr[L_s ≤ 0] = 0`. -/
theorem stopProbLE_zero {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    stopProbLE G s zRest 0 = 0 := by
  unfold stopProbLE
  trans (pmfExpect (G.serverPMF s) fun _ ↦ (0 : ℝ))
  · refine pmfExpect_congr fun zS ↦ ?_
    have h1 := (stopIndex_bounds G s zRest zS).1
    have hneg : ¬ stopIndex G s zRest zS ≤ 0 := by omega
    simp [hneg]
  · exact pmfExpect_zero _

/-- Exact expectation of the integral lower bound `I_{min(L_s, k)} / c` via summation by parts
(`arXiv:2411.16947`, proof of Lemma 11). -/
theorem lemma_x_integral_expect_eq {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (zRest : OtherEdges S T s → Bool) :
    let k := (assignedList G s zRest).length
    pmfExpect (G.serverPMF s) (fun zS ↦
      (G.weight s / compConst) *
        prefixIntegral G s zRest (min (stopIndex G s zRest zS) k)) =
      (G.weight s / compConst) *
        ∑ j ∈ Finset.range k,
          (prefixIntegral G s zRest (j + 1) - prefixIntegral G s zRest j) *
            (1 - stopProbLE G s zRest j) := by
  intro k
  let I := prefixIntegral G s zRest
  -- Derive the exact summation-by-parts identity using Fact 1 (`fact_summation_by_parts`)!
  let F : ℕ → ℝ := fun j ↦
    if j = 0 then 0 else stopProbLE G s zRest (j - 1)
  have hF_diff (j : ℕ) (hj : 1 ≤ j) :
      F (j + 1) - F j =
        pmfExpect (G.serverPMF s) fun zS ↦ if stopIndex G s zRest zS = j then 1 else 0 := by
    have hj1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
    have hj0 : j ≠ 0 := by omega
    simp only [F, hj1, hj0, ↓reduceIte, Nat.add_sub_cancel]
    unfold stopProbLE
    rw [← pmfExpect_sub]
    refine pmfExpect_congr fun zS ↦ ?_
    by_cases hle : stopIndex G s zRest zS ≤ j
    · by_cases heq : stopIndex G s zRest zS = j
      · have hnot : ¬ stopIndex G s zRest zS ≤ j - 1 := by omega
        simp only [hle, hnot, ↓reduceIte, sub_zero]
        simp [heq]
      · have hle' : stopIndex G s zRest zS ≤ j - 1 := by omega
        simp only [hle, hle', heq, ↓reduceIte, sub_self]
    · have hne : stopIndex G s zRest zS ≠ j := by omega
      have hnot : ¬ stopIndex G s zRest zS ≤ j - 1 := by omega
      simp only [hle, hnot, hne, ↓reduceIte, sub_self]
  have hpmf_decomp :
      pmfExpect (G.serverPMF s) (fun zS ↦ I (min (stopIndex G s zRest zS) k)) =
        (∑ j ∈ Finset.Icc 1 (k - 1),
          (pmfExpect (G.serverPMF s) fun zS ↦ if stopIndex G s zRest zS = j then 1 else 0) * I j) +
        (1 - stopProbLE G s zRest (k - 1)) * I k := by
    cases k with
    | zero =>
      simp [I, prefixIntegral_zero, pmfExpect_zero]
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have h1_sub : 1 - stopProbLE G s zRest k' =
          pmfExpect (G.serverPMF s) fun zS ↦ if k' + 1 ≤ stopIndex G s zRest zS then 1 else 0 := by
        calc 1 - stopProbLE G s zRest k'
            = pmfExpect (G.serverPMF s) (fun _ ↦ (1 : ℝ)) - stopProbLE G s zRest k' := by
              rw [pmfExpect_const]
          _ = pmfExpect (G.serverPMF s) fun zS ↦
                1 - (if stopIndex G s zRest zS ≤ k' then (1 : ℝ) else 0) :=
              (pmfExpect_sub (G.serverPMF s) _ _).symm
          _ = _ := by
              refine pmfExpect_congr fun zS ↦ ?_
              by_cases hle : stopIndex G s zRest zS ≤ k'
              · have hnot : ¬ k' + 1 ≤ stopIndex G s zRest zS := by omega
                simp [hle, hnot]
              · have hge : k' + 1 ≤ stopIndex G s zRest zS := by omega
                simp [hle, hge]
      rw [h1_sub]
      simp_rw [← pmfExpect_mul_const, ← pmfExpect_sum, ← pmfExpect_add]
      refine pmfExpect_congr fun zS ↦ ?_
      have hL1 := (stopIndex_bounds G s zRest zS).1
      by_cases hLk : stopIndex G s zRest zS ≤ k'
      · have hmin : min (stopIndex G s zRest zS) (k' + 1) = stopIndex G s zRest zS :=
          Nat.min_eq_left (by omega)
        have hnot : ¬ k' + 1 ≤ stopIndex G s zRest zS := by omega
        simp only [hmin, hnot, ↓reduceIte, zero_mul, add_zero]
        rw [Finset.sum_eq_single (stopIndex G s zRest zS)]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hL1, hLk⟩) hmem
      · have hge : k' + 1 ≤ stopIndex G s zRest zS := by omega
        have hmin : min (stopIndex G s zRest zS) (k' + 1) = k' + 1 := Nat.min_eq_right hge
        have hsum0 : ∑ j ∈ Finset.Icc 1 k',
            (if stopIndex G s zRest zS = j then (1 : ℝ) else 0) * I j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : stopIndex G s zRest zS ≠ j := by
            have := (Finset.mem_Icc.mp hj).2; omega
          simp [hne]
        simp only [hmin, hsum0, zero_add, hge, ↓reduceIte, one_mul]
  rw [pmfExpect_const_mul, hpmf_decomp]
  congr 1
  cases k with
  | zero =>
    simp [I, prefixIntegral_zero]
  | succ k' =>
    simp only [Nat.add_sub_cancel]
    have hsbp := fact_summation_by_parts F I (m := 1) (n := k') (by omega)
    have hcongr_lhs : ∑ j ∈ Finset.Icc 1 k',
          (pmfExpect (G.serverPMF s) fun zS ↦ if stopIndex G s zRest zS = j then 1 else 0) * I j =
        ∑ j ∈ Finset.Icc 1 k', (F (j + 1) - F j) * I j :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hF_diff j (Finset.mem_Icc.mp hj).1]
    rw [hcongr_lhs, hsbp]
    have hF1 : F 1 = 0 := by simp [F, stopProbLE_zero]
    have hFk1 : F (k' + 1) = stopProbLE G s zRest k' := by simp [F]
    rw [hF1, zero_mul, sub_zero, hFk1]
    have htele : I (k' + 1) = ∑ j ∈ Finset.range (k' + 1), (I (j + 1) - I j) := by
      have h1 := Finset.sum_range_sub I (k' + 1)
      have hI0 : I 0 = 0 := prefixIntegral_zero G s zRest
      linarith
    have hshift : ∑ j ∈ Finset.Icc 1 k', F (j + 1) * (I (j + 1) - I j) =
        ∑ j ∈ Finset.range (k' + 1), (I (j + 1) - I j) * stopProbLE G s zRest j := by
      have hsplit : Finset.range (k' + 1) = insert 0 (Finset.Icc 1 k') := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), stopProbLE_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [F, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_comm]
    have hrhs : ∑ j ∈ Finset.range (k' + 1), (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) =
        (∑ j ∈ Finset.range (k' + 1), (I (j + 1) - I j)) -
          ∑ j ∈ Finset.range (k' + 1), (I (j + 1) - I j) * stopProbLE G s zRest j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrhs, ← htele, ← hshift]
    ring

/-- **Lemma 11 (`lem:x(s)`) — general weighted/variable-`b_s` lower bound**
(`arXiv:2411.16947`, §3 & App. A.1–A.2):
`E_{Z_s}[x̂(s) | Z_{-s}] ≥ (w_s / c) * ∑_{j=0}^{k-1} (I_{j+1} - I_j) * (1 - Pr[L_s ≤ j])`. -/
theorem lemma_x_cond_lower {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (s : S) (hb : 1 ≤ G.cap s)
    (zRest : OtherEdges S T s → Bool) :
    let k := (assignedList G s zRest).length
    (G.weight s / compConst) *
        ∑ j ∈ Finset.range k,
          (prefixIntegral G s zRest (j + 1) - prefixIntegral G s zRest j) *
            (1 - stopProbLE G s zRest j) ≤
      pmfExpect (G.serverPMF s) fun zS ↦ xHat G (combineZ s zRest zS) s := by
  intro k
  rw [← lemma_x_integral_expect_eq G s zRest]
  refine pmfExpect_mono (G.serverPMF s) fun zS ↦ ?_
  have hL8 := lemma_xHat_integral G (combineZ s zRest zS) s hb
  have hload : loadAfter G (combineZ s zRest zS) s =
      prefixLoad G s zRest (min (stopIndex G s zRest zS) k) := by
    rw [loadAfter_eq_assignedReqs_sum, assignedReqs_eq_take_stopIndex G s hb zRest zS]
    rfl
  rw [hload] at hL8
  calc (G.weight s / compConst) * prefixIntegral G s zRest (min (stopIndex G s zRest zS) k)
      = (G.weight s / ((G.cap s : ℝ) * compConst)) *
          ∫ x in (-1 : ℝ)..(prefixLoad G s zRest (min (stopIndex G s zRest zS) k) - 1),
            balanceF (G.cap s) x := by
        unfold prefixIntegral
        ring
    _ ≤ xHat G (combineZ s zRest zS) s := hL8

/-- **Lemma 11 (`lem:x(s)`) — Section 3 unweighted uniform-`b` specialization**. -/
theorem lemma_x_cond_lower_unweighted {S : Type*} [LinearOrder S] {T b : ℕ}
    (hb : 1 ≤ b) (G : BMatchingInstance S T) (hcap : ∀ u, G.cap u = b)
    (hwt : ∀ u, G.weight u = 1) (s : S) (zRest : OtherEdges S T s → Bool) :
    let k := (assignedList G s zRest).length
    (1 / compConst) *
        ∑ j ∈ Finset.range k,
          (prefixIntegral G s zRest (j + 1) - prefixIntegral G s zRest j) *
            (1 - stopProbLE G s zRest j) ≤
      pmfExpect (G.serverPMF s) fun zS ↦ xHat G (combineZ s zRest zS) s := by
  have h := lemma_x_cond_lower G s (by rw [hcap s]; exact hb) zRest
  simpa [hwt s] using h

/-- **Counterexample to the literal equality in Lemma 11 (`main.tex:844`)**:
on the 1-server, 1-request unweighted unit-capacity instance with `p = 1`, `E[x̂(s) | Z_{-s}] =
e⁻¹ / c` is strictly greater than the RHS `(1 / c) * ∑_{j=0}^{k-1} (I_{j+1} - I_j) (1 - Pr[L_s ≤ j])
= (e⁻¹ - e⁻²) / c` stated with `=` in `main.tex:844`. -/
theorem lemma_x_eq_counterexample :
    ∃ (G : BMatchingInstance (Fin 1) 1) (s : Fin 1) (zRest : OtherEdges (Fin 1) 1 s → Bool),
      (∀ u, G.cap u = 1) ∧ (∀ u, G.weight u = 1) ∧
      (1 / compConst) *
        ∑ j ∈ Finset.range (assignedList G s zRest).length,
          (prefixIntegral G s zRest (j + 1) - prefixIntegral G s zRest j) *
            (1 - stopProbLE G s zRest j) <
        pmfExpect (G.serverPMF s) fun zS ↦ xHat G (combineZ s zRest zS) s := by
  let G : BMatchingInstance (Fin 1) 1 :=
    BMatchingInstance.unweightedUniform 1 (fun _ ↦ Finset.univ) (fun _ _ ↦ 1)
      (fun _ _ ↦ by norm_num)
  let s : Fin 1 := 0
  let zRest : OtherEdges (Fin 1) 1 s → Bool := fun _ ↦ false
  refine ⟨G, s, zRest, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  have hassign (Z : Fin 1 × Fin 1 → Bool) :
      ((stochasticBalance (S := Fin 1)).toOffline G).assignmentAt G Z 0 = some 0 := by
    have havail : (G.neighbors 0).filter (fun u ↦
        matchesOfEnrichedHist (DetOnlineAlg.enrichHist G
          (((stochasticBalance (S := Fin 1)).toOffline G).runHistoryUpTo G Z 0 (Nat.zero_le 1))) u <
          G.cap u) = {0} := by
      ext u
      have hu : u = 0 := Subsingleton.elim u 0
      subst hu
      simp [G]
    have hch : ((stochasticBalance (S := Fin 1)).toOffline G).choose 0
        (((stochasticBalance (S := Fin 1)).toOffline G).runHistoryUpTo G Z 0 (Nat.zero_le 1)) =
        some 0 := by
      change argmaxOver _ _ = some 0
      rw [havail, argmaxOver_eq_some_iff]
      refine ⟨Finset.mem_singleton_self 0, fun k hk ↦ ?_, fun k hk hlt ↦ ?_⟩
      · have hk0 : k = 0 := Finset.mem_singleton.mp hk
        subst hk0; exact le_rfl
      · have hk0 : k = 0 := Finset.mem_singleton.mp hk
        subst hk0; exact absurd hlt (lt_irrefl _)
    rw [DetOfflineAlg.assignmentAt_eq_admissibleStep]
    simp only [Fin.val_zero]
    rw [hch, admissibleStep_some]
    simp [G]
  have hlist : assignedList G s zRest = [0] := by
    rw [assignedList_eq_assignedReqs, assignedReqs_eq_filter]
    have hfin1 : List.finRange 1 = [0] := rfl
    rw [hfin1]
    simp [hassign, s]
  have hx_val (Z : Fin 1 × Fin 1 → Bool) : xHat G Z s = Real.exp (-1) / compConst := by
    rw [xHat_eq_sum, Fin.sum_univ_one, hassign Z]
    have hlb : loadBefore G Z s 0 = 0 := loadBefore_eq_zero_of_val_eq_zero G Z s rfl
    rw [show (if some (0 : Fin 1) = some s then
        G.weight s * G.prob s 0 * balanceF (G.cap s) (loadBefore G Z s 0) /
          ((G.cap s : ℝ) * compConst) else 0) =
        G.weight s * G.prob s 0 * balanceF (G.cap s) (loadBefore G Z s 0) /
          ((G.cap s : ℝ) * compConst) by simp [s]]
    rw [hlb, balanceF_of_le (by simp [G])]
    simp [G]
  have hLHS_exp : pmfExpect (G.serverPMF s) (fun zS ↦ xHat G (combineZ s zRest zS) s) =
      Real.exp (-1) / compConst := by
    simp_rw [hx_val]
    exact pmfExpect_const (G.serverPMF s) (Real.exp (-1) / compConst)
  have hload1 : prefixLoad G s zRest 1 = 1 := by
    unfold prefixLoad
    rw [hlist]
    simp [G]
  have hI1 : prefixIntegral G s zRest 1 = Real.exp (-1) - Real.exp (-2) := by
    unfold prefixIntegral
    rw [hload1, sub_self]
    have hcap1 : G.cap s = 1 := rfl
    rw [hcap1, Nat.cast_one, div_one, integral_balanceF_of_le le_rfl (by norm_num) (by norm_num)]
    norm_num
  have hlen1 : (assignedList G s zRest).length = 1 := by rw [hlist]; rfl
  rw [hLHS_exp, hlen1, Finset.sum_range_one, prefixIntegral_zero, sub_zero,
    stopProbLE_zero, sub_zero, mul_one, hI1]
  have hc_pos : 0 < compConst := compConst_pos
  have hexp2_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  rw [one_div_mul_eq_div]
  exact div_lt_div_of_pos_right (by linarith) hc_pos

/-! ### Lemma 12 (`lem:y(r)`): Conditional lower bound on `E_{Z_s}[ŷ(r) | Z_{-s}]` -/

/-- **Lemma 12 (`lem:y(r)`) — general weighted/variable-`b_s` version**
(`arXiv:2411.16947`, §3 & App. A.1–A.2):
for any edge `(s, r)` with `s ∈ G.neighbors r` and any `zRest`,
`E_{Z_s}[ŷ(r) | Z_{-s}] ≥ (1 - Pr[L_s ≤ k]) * (w_s * p_{s, r} / c) * (1 - f_{b_s}(l_s^k))`. -/
theorem lemma_y_cond_lower {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ u, 1 ≤ G.cap u)
    (s : S) (r : Fin T) (hr : s ∈ G.neighbors r) (zRest : OtherEdges S T s → Bool) :
    let k := (assignedList G s zRest).length
    (1 - stopProbLE G s zRest k) *
        (G.weight s * G.prob s r / compConst) *
        (1 - balanceF (G.cap s) (prefixLoad G s zRest k)) ≤
      pmfExpect (G.serverPMF s) fun zS ↦ yHat G (combineZ s zRest zS) r := by
  intro k
  have h1_sub : 1 - stopProbLE G s zRest k =
      pmfExpect (G.serverPMF s) fun zS ↦ if ¬ stopIndex G s zRest zS ≤ k then 1 else 0 := by
    calc 1 - stopProbLE G s zRest k
        = pmfExpect (G.serverPMF s) (fun _ ↦ (1 : ℝ)) - stopProbLE G s zRest k := by
          rw [pmfExpect_const]
      _ = pmfExpect (G.serverPMF s) fun zS ↦
            1 - (if stopIndex G s zRest zS ≤ k then (1 : ℝ) else 0) :=
          (pmfExpect_sub (G.serverPMF s) _ _).symm
      _ = _ := by
          refine pmfExpect_congr fun zS ↦ ?_
          by_cases h : stopIndex G s zRest zS ≤ k <;> simp [h]
  rw [h1_sub, mul_assoc, ← pmfExpect_mul_const]
  refine pmfExpect_mono (G.serverPMF s) fun zS ↦ ?_
  by_cases hLk : stopIndex G s zRest zS ≤ k
  · simp only [hLk, not_true_eq_false, ↓reduceIte, zero_mul]
    exact yHat_nonneg G hcap (combineZ s zRest zS) r
  · simp only [hLk, not_false_eq_true, ↓reduceIte, one_mul]
    set Z := combineZ s zRest zS
    set Ao := (stochasticBalance (S := S)).toOffline G
    -- Since `L_s > k`, `s` has `< G.cap s` total matches across all `T` steps, hence `< G.cap s`
    -- before step `r`!
    have htot_lt : matchesOfHist (Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)) s < G.cap s := by
      have hcnt_lt : (assignedList G s zRest).countP (fun r' ↦ zS r') < G.cap s := by
        have hnot := mt (stopIndex_le_iff G s (hcap s) zRest zS le_rfl).mpr hLk
        rw [List.take_length] at hnot
        exact not_le.mp hnot
      have hle_tot : matchesOfHist (Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)) s ≤
          Ao.matchCount G Z s := by
        -- Compare via `matchCount_eq_sum` and monotonicity of `runHistoryUpTo`!
        have hmono : ∀ a b (ha : a ≤ T) (hb : b ≤ T), a ≤ b →
            matchesOfHist (Ao.runHistoryUpTo G Z a ha) s ≤
              matchesOfHist (Ao.runHistoryUpTo G Z b hb) s := by
          intro a b ha hb hab
          induction b with
          | zero =>
            have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
            subst ha0; exact le_rfl
          | succ b ihb =>
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact le_rfl
            · have h1 := ihb (Nat.le_of_succ_le hb) (Nat.lt_succ_iff.mp hlt)
              have h2 : matchesOfHist (Ao.runHistoryUpTo G Z b (Nat.le_of_succ_le hb)) s ≤
                  matchesOfHist (Ao.runHistoryUpTo G Z (b + 1) hb) s := by
                change _ ≤
                  matchesOfHist (Ao.runHistoryUpTo G Z b (Nat.le_of_succ_le hb) ++ [(_, _)]) s
                rw [matchesOfHist_append]; exact Nat.le_add_right _ _
              exact le_trans h1 h2
        exact hmono r.1 T (Nat.le_of_lt r.2) le_rfl (Nat.le_of_lt r.2)
      have hmatch_eq : Ao.matchCount G Z s = (assignedList G s zRest).countP (fun r' ↦ zS r') := by
        rw [Ao.matchCount_eq_sum G Z s]
        have hreqs : assignedReqs G Z s = assignedList G s zRest := by
          rw [assignedReqs_eq_take_stopIndex G s (hcap s) zRest zS,
            Nat.min_eq_right (by omega : k ≤ stopIndex G s zRest zS), List.take_length]
        have haux : ∀ (l : List (Fin T)), l.Nodup →
            (∑ r' ∈ l.toFinset,
              if Ao.assignmentAt G Z r' = some s ∧ Z (s, r') = true then 1 else 0) =
            (l.filter fun r' ↦
              decide (Ao.assignmentAt G Z r' = some s)).countP (fun r' ↦ zS r') := by
          intro l hl
          induction l with
          | nil => simp
          | cons hd tl ihtl =>
            rw [List.nodup_cons] at hl
            have hnot : hd ∉ tl.toFinset := by simpa using hl.1
            rw [List.toFinset_cons, Finset.sum_insert hnot, ihtl hl.2, List.filter_cons]
            have hzh : Z (s, hd) = zS hd := by simp [Z]
            by_cases ha : Ao.assignmentAt G Z hd = some s
            · simp only [ha, true_and, hzh, decide_true, ↓reduceIte, List.countP_cons]
              cases zS hd
              · simp
              · simp [add_comm]
            · simp [ha]
        have huniv : (List.finRange T).toFinset = Finset.univ := by ext x; simp
        have hres := haux (List.finRange T) (List.nodup_finRange T)
        rw [huniv] at hres
        rw [hres]
        exact congrArg (List.countP fun r' ↦ zS r') hreqs
      omega
    -- Therefore `s` is in `avail` at step `r`, so `stochasticBalance` chooses a maximizer `s'`!
    set hist := Ao.runHistoryUpTo G Z r.1 (Nat.le_of_lt r.2)
    set avail := (G.neighbors r).filter fun u ↦
      matchesOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u < G.cap u
    have hs_avail : s ∈ avail :=
      Finset.mem_filter.mpr ⟨hr, by rwa [matchesOfEnrichedHist_enrichHist]⟩
    have hne_none : argmaxOver avail (fun u ↦ G.weight u * G.prob u r *
        (1 - balanceF (G.cap u)
          (loadOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u))) ≠ none := by
      intro h
      have hsort : avail.sort (· ≤ ·) = [] := by
        classical
        simpa [argmaxOver] using (List.argmax_eq_none (l := avail.sort (· ≤ ·))
          (f := fun u ↦ G.weight u * G.prob u r *
            (1 - balanceF (G.cap u) (loadOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u)))).mp h
      have := (Finset.mem_sort (· ≤ ·)).mpr hs_avail
      rw [hsort] at this; simp at this
    cases hch : argmaxOver avail (fun u ↦ G.weight u * G.prob u r *
        (1 - balanceF (G.cap u) (loadOfEnrichedHist (DetOnlineAlg.enrichHist G hist) u))) with
    | none => exact absurd hch hne_none
    | some s' =>
      have hspec := (argmaxOver_eq_some_iff (S := avail) (j := s')).mp hch
      have hs'_spec := Finset.mem_filter.mp hspec.1
      rw [matchesOfEnrichedHist_enrichHist] at hs'_spec
      have hassign : Ao.assignmentAt G Z r = some s' := by
        change admissibleStep G.cap (G.neighbors r) (matchesOfHist hist) (Ao.choose r hist) =
          some s'
        have hchoose_eq : Ao.choose r hist = some s' := hch
        rw [hchoose_eq]
        exact admissibleStep_some_of_mem hs'_spec.1 hs'_spec.2
      have hscore_ge := hspec.2.1 s hs_avail
      rw [loadOfEnrichedHist_eq_loadBefore, loadOfEnrichedHist_eq_loadBefore] at hscore_ge
      have hload_le : loadBefore G Z s r ≤ prefixLoad G s zRest k := by
        have hreqs : assignedReqs G Z s = assignedList G s zRest := by
          rw [assignedReqs_eq_take_stopIndex G s (hcap s) zRest zS,
            Nat.min_eq_right (by omega : k ≤ stopIndex G s zRest zS), List.take_length]
        have hpk : prefixLoad G s zRest k = loadAfter G Z s := by
          rw [loadAfter_eq_assignedReqs_sum, hreqs]
          simp [prefixLoad, k]
        rw [hpk]
        exact loadBefore_le_loadAfter G Z s r
      have hf_le : balanceF (G.cap s) (loadBefore G Z s r) ≤
          balanceF (G.cap s) (prefixLoad G s zRest k) :=
        monotone_balanceF (hcap s) hload_le
      have hsub_ge : 1 - balanceF (G.cap s) (prefixLoad G s zRest k) ≤
          1 - balanceF (G.cap s) (loadBefore G Z s r) := by linarith
      have hwp_nn : 0 ≤ G.weight s * G.prob s r :=
        mul_nonneg (G.weight_nonneg s) (G.prob_mem_Icc s r).1
      have hscore_chain : G.weight s * G.prob s r *
            (1 - balanceF (G.cap s) (prefixLoad G s zRest k)) ≤
          G.weight s' * G.prob s' r * (1 - balanceF (G.cap s') (loadBefore G Z s' r)) :=
        le_trans (mul_le_mul_of_nonneg_left hsub_ge hwp_nn) hscore_ge
      rw [yHat_of_assignmentAt_some G Z r hassign]
      have hdiv := div_le_div_of_nonneg_right hscore_chain compConst_pos.le
      linarith [show G.weight s * G.prob s r / compConst *
          (1 - balanceF (G.cap s) (prefixLoad G s zRest k)) =
          G.weight s * G.prob s r *
            (1 - balanceF (G.cap s) (prefixLoad G s zRest k)) / compConst by ring]

/-- **Lemma 12 (`lem:y(r)`) — Section 3 unweighted uniform-`b` specialization**. -/
theorem lemma_y_cond_lower_unweighted {S : Type*} [LinearOrder S] {T b : ℕ}
    (hb : 1 ≤ b) (G : BMatchingInstance S T) (hcap : ∀ u, G.cap u = b)
    (hwt : ∀ u, G.weight u = 1) (s : S) (r : Fin T) (hr : s ∈ G.neighbors r)
    (zRest : OtherEdges S T s → Bool) :
    let k := (assignedList G s zRest).length
    (1 - stopProbLE G s zRest k) *
        (G.prob s r / compConst) *
        (1 - balanceF b (prefixLoad G s zRest k)) ≤
      pmfExpect (G.serverPMF s) fun zS ↦ yHat G (combineZ s zRest zS) r := by
  have h := lemma_y_cond_lower G (fun u ↦ by rw [hcap u]; exact hb) s r hr zRest
  simpa [hcap s, hwt s] using h

/-! ### Lemma 13 (`lem:probTo1`): Poisson-binomial variance and Chebyshev concentration -/

private theorem pmfExpect_pi_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (i : ι) (f : Bool → ℝ) :
    pmfExpect (Cslib.Probability.PMF.pi fun j ↦ bernoulliReal (p j) (hp j)) (fun z ↦ f (z i)) =
      p i * f true + (1 - p i) * f false := by
  have h1 := pmfExpect_pi_coord_mul (fun j ↦ bernoulliReal (p j) (hp j)) i (fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl)
  simp only [mul_one, pmfExpect_const, toReal_bernoulliReal_true] at h1
  have hlin (z : ι → Bool) :
      f (z i) = f false + (f true - f false) * (if z i then (1 : ℝ) else 0) := by
    cases z i <;> simp
  simp_rw [hlin]
  rw [pmfExpect_add, pmfExpect_const, pmfExpect_const_mul, h1]
  ring

/-- Exact variance of a Poisson-binomial sum `X = ∑_{i ∈ A} 1_{z_i}` equals
`∑_{i ∈ A} p_i (1 - p_i)` and is bounded above by its mean `∑_{i ∈ A} p_i`
(`arXiv:2411.16947`, proof of Lemma 13). -/
theorem poissonBinom_var_le_mean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (A : Finset ι) :
    let μ := Cslib.Probability.PMF.pi fun j ↦ bernoulliReal (p j) (hp j)
    let X : (ι → Bool) → ℝ := fun z ↦ ∑ i ∈ A, if z i then 1 else 0
    let L : ℝ := ∑ i ∈ A, p i
    pmfExpect μ (fun z ↦ (X z - L) ^ 2) = ∑ i ∈ A, p i * (1 - p i) ∧
    pmfExpect μ (fun z ↦ (X z - L) ^ 2) ≤ L := by
  intro μ X L
  let d : ι → (ι → Bool) → ℝ := fun i z ↦ (if z i then 1 else 0) - p i
  have hdiff (z : ι → Bool) : X z - L = ∑ i ∈ A, d i z := by
    simp only [X, L, d, Finset.sum_sub_distrib]
  have hsq (z : ι → Bool) : (X z - L) ^ 2 = ∑ i ∈ A, ∑ j ∈ A, d i z * d j z := by
    rw [hdiff z, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hmean0 (i : ι) : pmfExpect μ (d i) = 0 := by
    change pmfExpect μ (fun z ↦ (if z i then (1 : ℝ) else 0) - p i) = 0
    rw [pmfExpect_pi_coord p hp i (fun ok ↦ (if ok then (1 : ℝ) else 0) - p i)]
    simp; ring
  have hdiag (i : ι) : pmfExpect μ (fun z ↦ d i z * d i z) = p i * (1 - p i) := by
    change pmfExpect μ (fun z ↦ ((if z i then (1 : ℝ) else 0) - p i) *
      ((if z i then (1 : ℝ) else 0) - p i)) = _
    rw [pmfExpect_pi_coord p hp i (fun ok ↦ ((if ok then (1 : ℝ) else 0) - p i) *
      ((if ok then (1 : ℝ) else 0) - p i))]
    simp; ring
  have hoff (i j : ι) (hne : i ≠ j) : pmfExpect μ (fun z ↦ d i z * d j z) = 0 := by
    have hsplit (z : ι → Bool) : d i z * d j z =
        (if z i then (1 : ℝ) else 0) * d j z - p i * d j z := by
      dsimp only [d]; ring
    simp_rw [hsplit]
    rw [pmfExpect_sub, pmfExpect_const_mul,
      pmfExpect_pi_coord_mul (fun k ↦ bernoulliReal (p k) (hp k)) i (d j)
        (fun z b ↦ by simp [d, Function.update_of_ne hne.symm]),
      toReal_bernoulliReal_true, hmean0 j]
    ring
  have hvar : pmfExpect μ (fun z ↦ (X z - L) ^ 2) = ∑ i ∈ A, p i * (1 - p i) := by
    simp_rw [hsq, pmfExpect_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · exact hdiag i
    · intro j _ hne; exact hoff i j hne.symm
    · intro hi'; exact absurd hi hi'
  refine ⟨hvar, ?_⟩
  rw [hvar]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h0 := (hp i).1
  have h1 : 1 - p i ≤ 1 := by linarith [h0]
  nlinarith

/-- Finite-sample Chebyshev tail bound for a Poisson-binomial random variable (`arXiv:2411.16947`,
proof of Lemma 13): whenever `L = ∑_{i ∈ A} p_i < b`, `Pr[X ≥ b] ≤ L / (b - L)^2`. -/
theorem poissonBinom_ge_prob_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (A : Finset ι) {b : ℝ}
    (hLb : ∑ i ∈ A, p i < b) :
    let μ := Cslib.Probability.PMF.pi fun j ↦ bernoulliReal (p j) (hp j)
    let X : (ι → Bool) → ℝ := fun z ↦ ∑ i ∈ A, if z i then 1 else 0
    let L : ℝ := ∑ i ∈ A, p i
    pmfExpect μ (fun z ↦ if b ≤ X z then 1 else 0) ≤ L / (b - L) ^ 2 := by
  intro μ X L
  have hgap_pos : 0 < b - L := sub_pos.mpr hLb
  have hsq_pos : 0 < (b - L) ^ 2 := pow_pos hgap_pos 2
  rw [le_div_iff₀ hsq_pos, mul_comm, ← pmfExpect_const_mul]
  calc pmfExpect μ (fun z ↦ (b - L) ^ 2 * if b ≤ X z then 1 else 0)
      ≤ pmfExpect μ (fun z ↦ (X z - L) ^ 2) := by
        refine pmfExpect_mono μ fun z ↦ ?_
        by_cases h : b ≤ X z
        · simp only [h, ↓reduceIte, mul_one]
          exact pow_le_pow_left₀ hgap_pos.le (by linarith) 2
        · simp only [h, ↓reduceIte, mul_zero]
          exact sq_nonneg _
    _ ≤ L := (poissonBinom_var_le_mean p hp A).2

/-- **Lemma 13 (`lem:probTo1`)** (`arXiv:2411.16947`, §3):
for any deviation `δ : ℕ → ℝ` with `δ(b) / √b → ∞` (i.e., `δ(b) = ω(√b)`) and any family of
Poisson-binomial sums `X_b` with mean `l_b ≤ b - δ(b)`, `Pr[X_b < b] → 1` as `b → ∞`. -/
theorem lemma_probTo1 (δ : ℕ → ℝ)
    (hδ : Tendsto (fun b : ℕ ↦ δ b / Real.sqrt (b : ℝ)) atTop atTop)
    (ι : ℕ → Type*) [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    (p : ∀ b, ι b → ℝ) (hp : ∀ b i, p b i ∈ Set.Icc (0 : ℝ) 1) (A : ∀ b, Finset (ι b))
    (hload : ∀ᶠ b : ℕ in atTop, ∑ i ∈ A b, p b i ≤ (b : ℝ) - δ b) :
    Tendsto (fun b : ℕ ↦
      let μ := Cslib.Probability.PMF.pi fun j ↦ bernoulliReal (p b j) (hp b j)
      pmfExpect μ fun z ↦ if (∑ i ∈ A b, if z i then (1 : ℝ) else 0) < (b : ℝ) then 1 else 0)
      atTop (𝓝 1) := by
  have hev_pos : ∀ᶠ b : ℕ in atTop, (1 : ℝ) ≤ δ b / Real.sqrt (b : ℝ) :=
    hδ.eventually (eventually_ge_atTop 1)
  have htail_lim : Tendsto (fun b : ℕ ↦ ((δ b / Real.sqrt (b : ℝ)) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hsq : Tendsto (fun b : ℕ ↦ (δ b / Real.sqrt (b : ℝ)) ^ 2) atTop atTop := by
      have := hδ.atTop_mul_atTop₀ hδ
      exact this.congr fun b ↦ (sq _).symm
    exact tendsto_inv_atTop_zero.comp hsq
  have hlim_sub : Tendsto (fun b : ℕ ↦ 1 - ((δ b / Real.sqrt (b : ℝ)) ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htail_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_sub tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1, hev_pos, hload] with b hb1 hδ1 hL
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
    have hsqb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
    have hδ_pos : 0 < δ b := by
      have := (le_div_iff₀ hsqb_pos).mp hδ1
      linarith
    have hLb : ∑ i ∈ A b, p b i < (b : ℝ) := by linarith
    let μ := Cslib.Probability.PMF.pi fun j ↦ bernoulliReal (p b j) (hp b j)
    have hcomp : pmfExpect μ (fun z ↦
          if (∑ i ∈ A b, if z i then (1 : ℝ) else 0) < (b : ℝ) then 1 else 0) =
        1 - pmfExpect μ (fun z ↦
          if (b : ℝ) ≤ (∑ i ∈ A b, if z i then (1 : ℝ) else 0) then 1 else 0) := by
      calc pmfExpect μ (fun z ↦
              if (∑ i ∈ A b, if z i then (1 : ℝ) else 0) < (b : ℝ) then 1 else 0)
          = pmfExpect μ (fun z ↦
              1 - if (b : ℝ) ≤ (∑ i ∈ A b, if z i then (1 : ℝ) else 0) then (1 : ℝ) else 0) := by
            refine pmfExpect_congr fun z ↦ ?_
            by_cases h : (b : ℝ) ≤ ∑ i ∈ A b, if z i then (1 : ℝ) else 0
            · have hnot : ¬ (∑ i ∈ A b, if z i then (1 : ℝ) else 0) < (b : ℝ) := not_lt.mpr h
              simp only [h, hnot, ↓reduceIte, sub_self]
            · have hlt : (∑ i ∈ A b, if z i then (1 : ℝ) else 0) < (b : ℝ) := not_le.mp h
              simp only [h, hlt, ↓reduceIte, sub_zero]
        _ = 1 - pmfExpect μ (fun z ↦
              if (b : ℝ) ≤ (∑ i ∈ A b, if z i then (1 : ℝ) else 0) then 1 else 0) := by
            rw [pmfExpect_sub, pmfExpect_const]
    rw [hcomp]
    have hcheb := poissonBinom_ge_prob_le (p b) (hp b) (A b) hLb
    have hbound : (∑ i ∈ A b, p b i) / ((b : ℝ) - ∑ i ∈ A b, p b i) ^ 2 ≤
        ((δ b / Real.sqrt (b : ℝ)) ^ 2)⁻¹ := by
      have hgap : δ b ≤ (b : ℝ) - ∑ i ∈ A b, p b i := by linarith
      have hL_nn : 0 ≤ ∑ i ∈ A b, p b i := Finset.sum_nonneg fun i _ ↦ (hp b i).1
      have hden_le : (δ b) ^ 2 ≤ ((b : ℝ) - ∑ i ∈ A b, p b i) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le hgap 2
      have hinv_eq : ((δ b / Real.sqrt (b : ℝ)) ^ 2)⁻¹ = (b : ℝ) / (δ b) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hb_pos.le, inv_div]
      rw [hinv_eq]
      calc (∑ i ∈ A b, p b i) / ((b : ℝ) - ∑ i ∈ A b, p b i) ^ 2
          ≤ (b : ℝ) / ((b : ℝ) - ∑ i ∈ A b, p b i) ^ 2 :=
            div_le_div_of_nonneg_right hLb.le (sq_nonneg _)
        _ ≤ (b : ℝ) / (δ b) ^ 2 :=
            div_le_div_of_nonneg_left hb_pos.le (pow_pos hδ_pos 2) hden_le
    linarith
  · filter_upwards with b
    let μ := Cslib.Probability.PMF.pi fun j ↦ bernoulliReal (p b j) (hp b j)
    calc pmfExpect μ (fun z ↦
            if (∑ i ∈ A b, if z i then (1 : ℝ) else 0) < (b : ℝ) then 1 else 0)
        ≤ pmfExpect μ (fun _ ↦ (1 : ℝ)) :=
          pmfExpect_mono μ fun z ↦ by split_ifs <;> norm_num
      _ = 1 := pmfExpect_const μ 1

/-! ### Lemma 14 (`lem:condSatisfiability`), Theorem 3 (`theo:ext`), and Theorem 2 -/

/-- Explicit monotone competitive-ratio lower bound for `StochasticBalance` with minimum server
capacity `b` (`arXiv:2411.16947`, Lemma 14, Theorem 2, Theorem 3):
`0` for `b ≤ 1`, and `(1 - b^(-1/3)) * exp(-1/b) * (exp(-b^(-1/3)) - exp(-1))` for `b ≥ 2`.
Strictly positive for all `b ≥ 2`, monotone increasing, and converging to `1 - 1/e` as `b → ∞`. -/
@[expose] noncomputable def sbalRatio (b : ℕ) : ℝ :=
  if b ≤ 1 then 0
  else (1 - (b : ℝ) ^ (-(1 : ℝ) / 3)) * Real.exp (-(1 : ℝ) / (b : ℝ)) *
    (Real.exp (-((b : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1))

/-- Explicit dual slack `ε(b) = 1 - sbalRatio b / (1 - 1/e)` (`arXiv:2411.16947`, Lemma 14):
antitone in `b`, strictly less than `1` for `b ≥ 2`, and converging to `0` as `b → ∞`. -/
@[expose] noncomputable def dualEps (b : ℕ) : ℝ :=
  1 - sbalRatio b / compConst

private theorem rpow_neg_third_lt_one {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) ^ (-(1 : ℝ) / 3) < 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  exact Real.rpow_lt_one_of_one_lt_of_neg hb1 (by norm_num)

private theorem rpow_neg_third_pos {b : ℕ} (hb : 2 ≤ b) :
    0 < (b : ℝ) ^ (-(1 : ℝ) / 3) :=
  Real.rpow_pos_of_pos (by positivity) _

/-- `sbalRatio b` is strictly positive for all `b ≥ 2`. -/
theorem sbalRatio_pos {b : ℕ} (hb : 2 ≤ b) : 0 < sbalRatio b := by
  unfold sbalRatio
  simp only [show ¬ b ≤ 1 by omega, ↓reduceIte]
  have h1 : 0 < 1 - (b : ℝ) ^ (-(1 : ℝ) / 3) := sub_pos.mpr (rpow_neg_third_lt_one hb)
  have h2 : 0 < Real.exp (-(1 : ℝ) / (b : ℝ)) := Real.exp_pos _
  have h3 : 0 < Real.exp (-((b : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1) := by
    rw [sub_pos, Real.exp_lt_exp]
    linarith [rpow_neg_third_lt_one hb]
  positivity

/-- `sbalRatio b` is nonnegative for all `b`. -/
theorem sbalRatio_nonneg (b : ℕ) : 0 ≤ sbalRatio b := by
  by_cases hb : b ≤ 1
  · simp [sbalRatio, hb]
  · exact (sbalRatio_pos (by omega)).le

/-- `sbalRatio` is monotone non-decreasing on `ℕ`. -/
theorem monotone_sbalRatio : Monotone sbalRatio := by
  intro a b hab
  by_cases ha : a ≤ 1
  · simp only [sbalRatio, ha, ↓reduceIte]
    exact sbalRatio_nonneg b
  · have ha2 : 2 ≤ a := by omega
    have hb2 : 2 ≤ b := by omega
    have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hrpow : (b : ℝ) ^ (-(1 : ℝ) / 3) ≤ (a : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos ha_pos habR (by norm_num)
    have hinv : -(1 : ℝ) / (a : ℝ) ≤ -(1 : ℝ) / (b : ℝ) := by
      have : (1 : ℝ) / (b : ℝ) ≤ 1 / (a : ℝ) := one_div_le_one_div_of_le ha_pos habR
      linarith [show -(1 : ℝ) / (a : ℝ) = -(1 / (a : ℝ)) by ring,
        show -(1 : ℝ) / (b : ℝ) = -(1 / (b : ℝ)) by ring]
    have h1 : 1 - (a : ℝ) ^ (-(1 : ℝ) / 3) ≤ 1 - (b : ℝ) ^ (-(1 : ℝ) / 3) := by linarith
    have h2 : Real.exp (-(1 : ℝ) / (a : ℝ)) ≤ Real.exp (-(1 : ℝ) / (b : ℝ)) :=
      Real.exp_le_exp.mpr hinv
    have h3 : Real.exp (-((a : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1) ≤
        Real.exp (-((b : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1) := by
      linarith [Real.exp_le_exp.mpr (show -((a : ℝ) ^ (-(1 : ℝ) / 3)) ≤
        -((b : ℝ) ^ (-(1 : ℝ) / 3)) by linarith)]
    have ha1_nn : 0 ≤ 1 - (a : ℝ) ^ (-(1 : ℝ) / 3) := (sub_pos.mpr (rpow_neg_third_lt_one ha2)).le
    have ha2_nn : 0 ≤ Real.exp (-(1 : ℝ) / (a : ℝ)) := (Real.exp_pos _).le
    have ha3_nn : 0 ≤ Real.exp (-((a : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1) := by
      have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < -((a : ℝ) ^ (-(1 : ℝ) / 3)) by
        linarith [rpow_neg_third_lt_one ha2])
      linarith
    have hb1_nn : 0 ≤ 1 - (b : ℝ) ^ (-(1 : ℝ) / 3) := (sub_pos.mpr (rpow_neg_third_lt_one hb2)).le
    have hb2_nn : 0 ≤ Real.exp (-(1 : ℝ) / (b : ℝ)) := (Real.exp_pos _).le
    unfold sbalRatio
    simp only [show ¬ a ≤ 1 by omega, show ¬ b ≤ 1 by omega, ↓reduceIte]
    have h12 : (1 - (a : ℝ) ^ (-(1 : ℝ) / 3)) * Real.exp (-(1 : ℝ) / (a : ℝ)) ≤
        (1 - (b : ℝ) ^ (-(1 : ℝ) / 3)) * Real.exp (-(1 : ℝ) / (b : ℝ)) :=
      mul_le_mul h1 h2 ha2_nn hb1_nn
    exact mul_le_mul h12 h3 ha3_nn (mul_nonneg hb1_nn hb2_nn)

/-- `dualEps` is antitone (non-increasing) on `ℕ`. -/
theorem antitone_dualEps : Antitone dualEps := by
  intro a b hab
  unfold dualEps
  have h := div_le_div_of_nonneg_right (monotone_sbalRatio hab) compConst_pos.le
  linarith

/-- `sbalRatio b → 1 - 1/e` as `b → ∞`. -/
theorem tendsto_sbalRatio : Tendsto sbalRatio atTop (𝓝 (1 - Real.exp (-1))) := by
  have hrpow0 : Tendsto (fun b : ℕ ↦ (b : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp
      tendsto_natCast_atTop_atTop |>.congr fun b ↦ by
        dsimp only [Function.comp_apply]
        congr 1; norm_num
  have hinv0 : Tendsto (fun b : ℕ ↦ -(1 : ℝ) / (b : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    simpa only [neg_zero, neg_div] using this
  have h1 : Tendsto (fun b : ℕ ↦ 1 - (b : ℝ) ^ (-(1 : ℝ) / 3)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrpow0
  have h2 : Tendsto (fun b : ℕ ↦ Real.exp (-(1 : ℝ) / (b : ℝ))) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hinv0
    rw [Real.exp_zero] at h
    exact h
  have h3 : Tendsto (fun b : ℕ ↦ Real.exp (-((b : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1))
      atTop (𝓝 (1 - Real.exp (-1))) := by
    have hneg : Tendsto (fun b : ℕ ↦ -((b : ℝ) ^ (-(1 : ℝ) / 3))) atTop (𝓝 0) := by
      simpa only [neg_zero] using hrpow0.neg
    have he : Tendsto (fun b : ℕ ↦ Real.exp (-((b : ℝ) ^ (-(1 : ℝ) / 3)))) atTop (𝓝 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hneg
      rw [Real.exp_zero] at h
      exact h
    exact he.sub tendsto_const_nhds
  have hprod : Tendsto (fun b : ℕ ↦ (1 - (b : ℝ) ^ (-(1 : ℝ) / 3)) *
      Real.exp (-(1 : ℝ) / (b : ℝ)) *
      (Real.exp (-((b : ℝ) ^ (-(1 : ℝ) / 3))) - Real.exp (-1)))
      atTop (𝓝 (1 - Real.exp (-1))) := by
    simpa only [one_mul] using (h1.mul h2).mul h3
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with b hb
  simp [sbalRatio, show ¬ b ≤ 1 by omega]

/-- `dualEps b → 0` as `b → ∞`. -/
theorem tendsto_dualEps : Tendsto dualEps atTop (𝓝 0) := by
  unfold dualEps
  have hdiv : Tendsto (fun b : ℕ ↦ sbalRatio b / compConst) atTop (𝓝 1) := by
    have := tendsto_sbalRatio.div_const compConst
    rwa [show (1 - Real.exp (-1)) / compConst = 1 from div_self compConst_pos.ne'] at this
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  rw [sub_self] at h
  exact h

/-- **Lemma 14 (`lem:condSatisfiability`) — general weighted/variable-`b_s` version**
(`arXiv:2411.16947`, §3 & App. A.1–A.2):
for any edge `(s, r)` with `s ∈ G.neighbors r` and any realization `zRest`,
`E_{Z_s}[p_{s, r} * x̂(s) + ŷ(r) | Z_{-s}] ≥ w_s * p_{s, r} * (1 - dualEps (G.cap s))`. -/
theorem lemma_cond_satisfiability {S : Type*} [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ u, 1 ≤ G.cap u)
    (s : S) (r : Fin T) (hr : s ∈ G.neighbors r) (zRest : OtherEdges S T s → Bool) :
    G.weight s * G.prob s r * (1 - dualEps (G.cap s)) ≤
      pmfExpect (G.serverPMF s) fun zS ↦
        G.prob s r * xHat G (combineZ s zRest zS) s + yHat G (combineZ s zRest zS) r := by
  set b := G.cap s
  by_cases hb1 : b ≤ 1
  · have hzero : 1 - dualEps b = 0 := by simp [dualEps, sbalRatio, hb1]
    rw [hzero, mul_zero]
    refine pmfExpect_nonneg (G.serverPMF s) fun zS ↦ ?_
    exact add_nonneg (mul_nonneg (G.prob_mem_Icc s r).1 (xHat_nonneg G _ s))
      (yHat_nonneg G hcap _ r)
  · have hb2 : 2 ≤ b := by omega
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have h1_sub : 1 - dualEps b = sbalRatio b / compConst := by unfold dualEps; ring
    rw [h1_sub]
    -- Combine Lemma 11 and Lemma 12!
    set k := (assignedList G s zRest).length
    let I := prefixIntegral G s zRest
    let l := prefixLoad G s zRest
    have hL11 := lemma_x_cond_lower G s (hcap s) zRest
    have hL12 := lemma_y_cond_lower G hcap s r hr zRest
    have hcomb : (G.weight s * G.prob s r / compConst) *
          ((∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j)) +
            (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k))) ≤
        pmfExpect (G.serverPMF s) fun zS ↦
          G.prob s r * xHat G (combineZ s zRest zS) s + yHat G (combineZ s zRest zS) r := by
      rw [pmfExpect_add, pmfExpect_const_mul]
      have hp_nn := (G.prob_mem_Icc s r).1
      have h1 := mul_le_mul_of_nonneg_left hL11 hp_nn
      calc (G.weight s * G.prob s r / compConst) *
            ((∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j)) +
              (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k)))
          = G.prob s r * ((G.weight s / compConst) *
              ∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j)) +
            (1 - stopProbLE G s zRest k) * (G.weight s * G.prob s r / compConst) *
              (1 - balanceF b (l k)) := by ring
        _ ≤ G.prob s r * pmfExpect (G.serverPMF s) (fun zS ↦ xHat G (combineZ s zRest zS) s) +
            pmfExpect (G.serverPMF s) (fun zS ↦ yHat G (combineZ s zRest zS) r) :=
            add_le_add h1 hL12
    -- It suffices to lower bound the sum + `y(r)` term by `sbalRatio b`.
    have hwp_nn : 0 ≤ G.weight s * G.prob s r / compConst :=
      div_nonneg (mul_nonneg (G.weight_nonneg s) (G.prob_mem_Icc s r).1) compConst_pos.le
    suffices hsuff : sbalRatio b ≤
        (∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j)) +
          (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k)) by
      calc G.weight s * G.prob s r * (sbalRatio b / compConst)
          = (G.weight s * G.prob s r / compConst) * sbalRatio b := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsuff hwp_nn
        _ ≤ _ := hcomb
    -- Key Chebyshev bound: when `j ≤ k` and `l j ≤ b - b^(2/3)`, `1 - Pr[L ≤ j] ≥ 1 - b^(-1/3)`.
    set h_b : ℝ := (b : ℝ) ^ ((2 : ℝ) / 3)
    set eps' : ℝ := (b : ℝ) ^ (-(1 : ℝ) / 3)
    have hh_pos : 0 < h_b := Real.rpow_pos_of_pos hb_pos _
    have heps'_lt : eps' < 1 := rpow_neg_third_lt_one hb2
    have h1_eps'_nn : 0 ≤ 1 - eps' := by linarith
    have hh_div : h_b / (b : ℝ) = eps' := by
      calc h_b / (b : ℝ)
          = (b : ℝ) ^ ((2 : ℝ) / 3) / (b : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (b : ℝ) ^ ((2 : ℝ) / 3 - 1) := (Real.rpow_sub hb_pos _ _).symm
        _ = eps' := by congr 1; norm_num
    have hb_div_h2 : (b : ℝ) / h_b ^ 2 = eps' := by
      have hsq : h_b ^ 2 = (b : ℝ) ^ ((4 : ℝ) / 3) := by
        rw [← Real.rpow_natCast h_b 2, ← Real.rpow_mul hb_pos.le]
        congr 1; norm_num
      calc (b : ℝ) / h_b ^ 2
          = (b : ℝ) ^ (1 : ℝ) / (b : ℝ) ^ ((4 : ℝ) / 3) := by rw [Real.rpow_one, hsq]
        _ = (b : ℝ) ^ ((1 : ℝ) - 4 / 3) := (Real.rpow_sub hb_pos _ _).symm
        _ = eps' := by congr 1; norm_num
    have hh_lt_b : h_b < (b : ℝ) := by
      have := (div_lt_one hb_pos).mp (hh_div.symm ▸ heps'_lt)
      exact this
    have htail_j (j : ℕ) (hj : j ≤ k) (hlj : l j ≤ (b : ℝ) - h_b) :
        1 - eps' ≤ 1 - stopProbLE G s zRest j := by
      have hnodup : ((assignedList G s zRest).take j).Nodup :=
        ((List.nodup_finRange T).filter _).take
      let A : Finset (Fin T) := ((assignedList G s zRest).take j).toFinset
      have hsumA : ∑ r' ∈ A, G.prob s r' = l j := by
        unfold l prefixLoad
        rw [List.sum_toFinset _ hnodup]
      have hcount_eq (zS : Fin T → Bool) :
          (((assignedList G s zRest).take j).countP fun r' ↦ zS r' : ℝ) =
            ∑ r' ∈ A, if zS r' then (1 : ℝ) else 0 := by
        have haux (xs : List (Fin T)) (hnd : xs.Nodup) :
            (xs.countP (fun r' ↦ zS r') : ℝ) =
              ∑ r' ∈ xs.toFinset, if zS r' then (1 : ℝ) else 0 := by
          induction xs with
          | nil => simp
          | cons hd tl ihtl =>
            rw [List.nodup_cons] at hnd
            have hnot : hd ∉ tl.toFinset := by simpa using hnd.1
            rw [List.toFinset_cons, Finset.sum_insert hnot, List.countP_cons, ← ihtl hnd.2]
            cases zS hd <;> simp [add_comm]
        exact haux _ hnodup
      have hstop_eq : stopProbLE G s zRest j =
          pmfExpect (G.serverPMF s) fun zS ↦
            if (b : ℝ) ≤ ∑ r' ∈ A, if zS r' then (1 : ℝ) else 0 then 1 else 0 := by
        unfold stopProbLE
        refine pmfExpect_congr fun zS ↦ ?_
        have hiff : stopIndex G s zRest zS ≤ j ↔
            (b : ℝ) ≤ ∑ r' ∈ A, if zS r' then (1 : ℝ) else 0 := by
          rw [stopIndex_le_iff G s (hcap s) zRest zS hj, ← hcount_eq zS]
          exact Nat.cast_le.symm
        simp [hiff]
      have hLb : ∑ r' ∈ A, G.prob s r' < (b : ℝ) := by rw [hsumA]; linarith
      have hcheb := poissonBinom_ge_prob_le (fun r' ↦ G.prob s r') (fun r' ↦ G.prob_mem_Icc s r')
        A hLb
      have hle_eps : (∑ r' ∈ A, G.prob s r') / ((b : ℝ) - ∑ r' ∈ A, G.prob s r') ^ 2 ≤ eps' := by
        rw [hsumA, ← hb_div_h2]
        have hgap : h_b ≤ (b : ℝ) - l j := by linarith
        have hden : h_b ^ 2 ≤ ((b : ℝ) - l j) ^ 2 := pow_le_pow_left₀ hh_pos.le hgap 2
        calc l j / ((b : ℝ) - l j) ^ 2
            ≤ (b : ℝ) / ((b : ℝ) - l j) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
          _ ≤ (b : ℝ) / h_b ^ 2 := div_le_div_of_nonneg_left hb_pos.le (pow_pos hh_pos 2) hden
      have hprob_le : stopProbLE G s zRest j ≤ eps' := by
        rw [hstop_eq]
        exact le_trans hcheb hle_eps
      linarith
    have hIdiff_nn (j : ℕ) : 0 ≤ I (j + 1) - I j :=
      sub_nonneg.mpr (prefixIntegral_mono G s (hcap s) zRest (Nat.le_succ j))
    have hprob_ge0 (j : ℕ) : 0 ≤ 1 - stopProbLE G s zRest j := by
      have h1 : 1 - stopProbLE G s zRest j =
          pmfExpect (G.serverPMF s) fun zS ↦
            1 - if stopIndex G s zRest zS ≤ j then (1 : ℝ) else 0 := by
        rw [pmfExpect_sub, pmfExpect_const]; rfl
      rw [h1]
      exact pmfExpect_nonneg (G.serverPMF s) fun zS ↦ by split_ifs <;> norm_num
    have hratio_eq : sbalRatio b =
        (1 - eps') * Real.exp (-(1 : ℝ) / (b : ℝ)) * (Real.exp (-eps') - Real.exp (-1)) := by
      simp [sbalRatio, show ¬ b ≤ 1 by omega, eps']
    rw [hratio_eq]
    -- Case split on `l k ≤ b - b^(2/3)` vs `b - b^(2/3) < l k`!
    by_cases hcase : l k ≤ (b : ℝ) - h_b
    · -- Case 1: all `j ≤ k` have `l j ≤ b - b^(2/3)`.
      have hterm1 : (1 - eps') * (I k + (1 - balanceF b (l k))) ≤
          (∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j)) +
            (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k)) := by
        have hsum_ge : (1 - eps') * I k ≤
            ∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) := by
          have htele : I k = ∑ j ∈ Finset.range k, (I (j + 1) - I j) := by
            have := Finset.sum_range_sub I k
            have h0 : I 0 = 0 := prefixIntegral_zero G s zRest
            linarith
          rw [htele, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjk : j ≤ k := Nat.le_of_lt (Finset.mem_range.mp hj)
          have hlj : l j ≤ (b : ℝ) - h_b := le_trans (prefixLoad_mono G s zRest hjk) hcase
          calc (1 - eps') * (I (j + 1) - I j)
              = (I (j + 1) - I j) * (1 - eps') := mul_comm _ _
            _ ≤ (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) :=
                mul_le_mul_of_nonneg_left (htail_j j hjk hlj) (hIdiff_nn j)
        have hf_nn : 0 ≤ 1 - balanceF b (l k) := sub_nonneg.mpr (balanceF_le_one (hcap s) _)
        have hlast_ge : (1 - eps') * (1 - balanceF b (l k)) ≤
            (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k)) :=
          mul_le_mul_of_nonneg_right (htail_j k le_rfl hcase) hf_nn
        linarith
      refine le_trans ?_ hterm1
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h1_eps'_nn
      have hlk_nn : 0 ≤ l k := by
        have := prefixLoad_mono G s zRest (Nat.zero_le k)
        rwa [prefixLoad_zero] at this
      have hlk_le_b : l k ≤ (b : ℝ) := by linarith
      have hIk_eq : I k = Real.exp ((l k - 1) / (b : ℝ) - 1) -
          Real.exp (-(1 : ℝ) / (b : ℝ) - 1) := by
        unfold I prefixIntegral
        rw [integral_balanceF_of_le (hcap s) (by linarith) (by linarith)]
        have h1 : (1 / (b : ℝ)) * (b : ℝ) = 1 := one_div_mul_cancel hb_pos.ne'
        calc (1 / (b : ℝ)) * ((b : ℝ) *
              (Real.exp ((l k - 1) / (b : ℝ) - 1) - Real.exp (-(1 : ℝ) / (b : ℝ) - 1)))
            = ((1 / (b : ℝ)) * (b : ℝ)) *
              (Real.exp ((l k - 1) / (b : ℝ) - 1) - Real.exp (-(1 : ℝ) / (b : ℝ) - 1)) := by ring
          _ = _ := by rw [h1, one_mul]
      have hf_eq : balanceF b (l k) = Real.exp (l k / (b : ℝ) - 1) := balanceF_of_le hlk_le_b
      have hexp_split1 : Real.exp ((l k - 1) / (b : ℝ) - 1) =
          Real.exp (l k / (b : ℝ) - 1) * Real.exp (-(1 : ℝ) / (b : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_split2 : Real.exp (-(1 : ℝ) / (b : ℝ) - 1) =
          Real.exp (-(1 : ℝ) / (b : ℝ)) * Real.exp (-1) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have hfl_le1 : Real.exp (l k / (b : ℝ) - 1) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : l k / (b : ℝ) ≤ 1 := (div_le_one hb_pos).mpr hlk_le_b
        linarith
      have h1_eb_nn : 0 ≤ 1 - Real.exp (-(1 : ℝ) / (b : ℝ)) := by
        rw [sub_nonneg, Real.exp_le_one_iff]
        have : (0 : ℝ) < (1 : ℝ) / (b : ℝ) := by positivity
        linarith [show -(1 : ℝ) / (b : ℝ) = -(1 / (b : ℝ)) by ring]
      have hbound_c : Real.exp (-(1 : ℝ) / (b : ℝ)) * (1 - Real.exp (-1)) ≤
          I k + (1 - balanceF b (l k)) := by
        rw [hIk_eq, hf_eq, hexp_split1, hexp_split2]
        nlinarith
      have heps_le1 : Real.exp (-eps') ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have heps_pos : 0 < eps' := rpow_neg_third_pos hb2
        linarith
      calc Real.exp (-(1 : ℝ) / (b : ℝ)) * (Real.exp (-eps') - Real.exp (-1))
          ≤ Real.exp (-(1 : ℝ) / (b : ℝ)) * (1 - Real.exp (-1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ ≤ I k + (1 - balanceF b (l k)) := hbound_c
    · -- Case 2: `b - b^(2/3) < l k`. Let `m` be the largest index in `0..k` with `l m ≤ b - h_b`.
      push Not at hcase
      let S_lo := (Finset.range (k + 1)).filter fun j ↦ l j ≤ (b : ℝ) - h_b
      have h0_mem : 0 ∈ S_lo := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), ?_⟩
        change prefixLoad G s zRest 0 ≤ (b : ℝ) - h_b
        rw [prefixLoad_zero]; linarith
      let m := S_lo.max' ⟨0, h0_mem⟩
      have hm_mem : m ∈ S_lo := Finset.max'_mem S_lo ⟨0, h0_mem⟩
      have hm_le_k : m ≤ k :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
      have hlm_le : l m ≤ (b : ℝ) - h_b := (Finset.mem_filter.mp hm_mem).2
      have hm_lt_k : m < k := by
        by_contra hge
        have hmeq : m = k := by omega
        rw [hmeq] at hlm_le
        linarith
      have hlm1_gt : (b : ℝ) - h_b < l (m + 1) := by
        by_contra hle
        push Not at hle
        have hm1_mem : m + 1 ∈ S_lo :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
        have := Finset.le_max' S_lo (m + 1) hm1_mem
        omega
      -- Drop all terms `j > m` and the `y(r)` term (all nonnegative)!
      have hdrop : (1 - eps') * I (m + 1) ≤
          (∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j)) +
            (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k)) := by
        have hy_nn : 0 ≤ (1 - stopProbLE G s zRest k) * (1 - balanceF b (l k)) :=
          mul_nonneg (hprob_ge0 k) (sub_nonneg.mpr (balanceF_le_one (hcap s) _))
        have hsub_sum : ∑ j ∈ Finset.range (m + 1),
              (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) ≤
            ∑ j ∈ Finset.range k, (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun j _ _ ↦ mul_nonneg (hIdiff_nn j) (hprob_ge0 j))
        have htele : (1 - eps') * I (m + 1) ≤
            ∑ j ∈ Finset.range (m + 1), (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) := by
          have ht : I (m + 1) = ∑ j ∈ Finset.range (m + 1), (I (j + 1) - I j) := by
            have := Finset.sum_range_sub I (m + 1)
            have h0 : I 0 = 0 := prefixIntegral_zero G s zRest
            linarith
          rw [ht, Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hlj : l j ≤ (b : ℝ) - h_b := le_trans (prefixLoad_mono G s zRest hjm) hlm_le
          calc (1 - eps') * (I (j + 1) - I j)
              = (I (j + 1) - I j) * (1 - eps') := mul_comm _ _
            _ ≤ (I (j + 1) - I j) * (1 - stopProbLE G s zRest j) :=
                mul_le_mul_of_nonneg_left (htail_j j (le_trans hjm hm_le_k) hlj) (hIdiff_nn j)
        linarith
      refine le_trans ?_ hdrop
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ h1_eps'_nn
      -- Lower bound `I (m + 1) ≥ (1 / b) * ∫_{-1}^{b - b^(2/3) - 1} f_b(x) dx`!
      have hcont := continuous_balanceF (hcap s)
      have hI_ge : (1 / (b : ℝ)) * ∫ x in (-1 : ℝ)..((b : ℝ) - h_b - 1), balanceF b x ≤
          I (m + 1) := by
        unfold I prefixIntegral
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (-1) ((b : ℝ) - h_b - 1))
          (hcont.intervalIntegrable ((b : ℝ) - h_b - 1) (l (m + 1) - 1))]
        have htail_nn : 0 ≤ ∫ x in ((b : ℝ) - h_b - 1)..(l (m + 1) - 1), balanceF b x :=
          intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ balanceF_nonneg b x
        linarith
      have hint_eval : (1 / (b : ℝ)) * ∫ x in (-1 : ℝ)..((b : ℝ) - h_b - 1), balanceF b x =
          Real.exp (-(1 : ℝ) / (b : ℝ)) * (Real.exp (-eps') - Real.exp (-1)) := by
        rw [integral_balanceF_of_le (hcap s) (by linarith) (by linarith)]
        have hcancel : (1 / (b : ℝ)) * ((b : ℝ) *
            (Real.exp (((b : ℝ) - h_b - 1) / (b : ℝ) - 1) - Real.exp (-(1 : ℝ) / (b : ℝ) - 1))) =
            Real.exp (((b : ℝ) - h_b - 1) / (b : ℝ) - 1) - Real.exp (-(1 : ℝ) / (b : ℝ) - 1) := by
          field_simp [hb_pos.ne']
        rw [hcancel]
        have harg1 : ((b : ℝ) - h_b - 1) / (b : ℝ) - 1 = -(1 : ℝ) / (b : ℝ) + (-eps') := by
          rw [← hh_div]
          field_simp [hb_pos.ne']
          ring
        have harg2 : -(1 : ℝ) / (b : ℝ) - 1 = -(1 : ℝ) / (b : ℝ) + (-1) := by ring
        rw [harg1, harg2, Real.exp_add, Real.exp_add]
        ring
      linarith

/-- **Theorem 3 (`theo:ext`) — competitive ratio against `Opt` (general weighted & variable-`b_s`)**
(`arXiv:2411.16947`, §1.1 & App. A):
for any finite weighted bipartite instance `G` with arbitrary probabilities `p_{s, r} ∈ [0, 1]`,
nonnegative vertex weights `w_s`, and variable server capacities `G.cap s ≥ b_min`,
`sbalRatio b_min * G.opt ≤ stochasticBalance.expectedReward G`, where `sbalRatio b_min → 1 - 1/e`
as `b_min → ∞` (`tendsto_sbalRatio`). -/
theorem theorem_sbal_ext_opt {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) {b_min : ℕ} (hb : ∀ s, b_min ≤ G.cap s) :
    sbalRatio b_min * G.opt ≤ (stochasticBalance (S := S)).expectedReward G := by
  by_cases hb1 : b_min ≤ 1
  · have h0 : sbalRatio b_min = 0 := by simp [sbalRatio, hb1]
    rw [h0, zero_mul, DetOnlineAlg.expectedReward_eq_toOffline]
    exact ((stochasticBalance (S := S)).toOffline G).expectedReward_nonneg G
  · have hb2 : 2 ≤ b_min := by omega
    have hcap1 : ∀ s, 1 ≤ G.cap s := fun s ↦ le_trans (by omega) (hb s)
    have h1_eps_pos : 0 < 1 - dualEps b_min := by
      have : 1 - dualEps b_min = sbalRatio b_min / compConst := by unfold dualEps; ring
      rw [this]
      exact div_pos (sbalRatio_pos hb2) compConst_pos
    -- Construct the scaled dual solution `x' = xBar / scale`, `y' = yBar / scale`.
    let scale := 1 - dualEps b_min
    let x' : S → ℝ := fun s ↦ xBar G s / scale
    let y' : Fin T → ℝ := fun r ↦ yBar G r / scale
    have hfeas : IsDualFeasible G x' y' := by
      refine ⟨fun s ↦ div_nonneg (xBar_nonneg G s) h1_eps_pos.le,
        fun r ↦ div_nonneg (yBar_nonneg G hcap1 r) h1_eps_pos.le, fun s r hr ↦ ?_⟩
      -- Take expectation over `Z_{-s}` of Lemma 14 via `pmfExpect_edgePMF_split`!
      have hcond (zRest : OtherEdges S T s → Bool) :
          G.weight s * G.prob s r * scale ≤
            pmfExpect (G.serverPMF s) fun zS ↦
              G.prob s r * xHat G (combineZ s zRest zS) s + yHat G (combineZ s zRest zS) r := by
        have h14 := lemma_cond_satisfiability G hcap1 s r hr zRest
        have hmono : scale ≤ 1 - dualEps (G.cap s) := by
          have := antitone_dualEps (hb s)
          dsimp only [scale]; linarith
        have hwp_nn : 0 ≤ G.weight s * G.prob s r :=
          mul_nonneg (G.weight_nonneg s) (G.prob_mem_Icc s r).1
        exact le_trans (mul_le_mul_of_nonneg_left hmono hwp_nn) h14
      have hexp : G.weight s * G.prob s r * scale ≤ G.prob s r * xBar G s + yBar G r := by
        have htot := pmfExpect_mono (G.restPMF s) hcond
        rw [pmfExpect_const (G.restPMF s)] at htot
        rw [← pmfExpect_edgePMF_split G s
          (fun Z ↦ G.prob s r * xHat G Z s + yHat G Z r)] at htot
        rwa [pmfExpect_add, pmfExpect_const_mul] at htot
      dsimp only [x', y']
      have hsum : G.prob s r * (xBar G s / scale) + yBar G r / scale =
          (G.prob s r * xBar G s + yBar G r) / scale := by ring
      rw [hsum, le_div_iff₀ h1_eps_pos]
      linarith
    have hweak : G.opt ≤ dualObj G x' y' := G.opt_le_dualObj hfeas
    have hdual_scale : dualObj G x' y' = dualObj G (xBar G) (yBar G) / scale := by
      unfold dualObj
      dsimp only [x', y']
      simp_rw [← mul_div_assoc, ← Finset.sum_div, ← add_div]
    rw [expectedReward_stochasticBalance_eq_dualObj G hcap1]
    rw [hdual_scale, le_div_iff₀ h1_eps_pos] at hweak
    have hratio : sbalRatio b_min = compConst * scale := by
      dsimp only [scale]; unfold dualEps
      have hc_ne : compConst ≠ 0 := compConst_pos.ne'
      field_simp [hc_ne]
      ring
    rw [hratio, mul_assoc, mul_comm scale G.opt]
    exact mul_le_mul_of_nonneg_left hweak compConst_pos.le

/-- **Theorem 3 (`theo:ext`) — competitive ratio against `SOpt` (general weighted &
variable-`b_s`)** (`arXiv:2411.16947`, §1.1 & App. A). -/
theorem theorem_sbal_ext_sopt {S : Type*} [Fintype S] [LinearOrder S] {T : ℕ}
    (G : BMatchingInstance S T) {b_min : ℕ} (hb : ∀ s, b_min ≤ G.cap s) :
    sbalRatio b_min * G.sopt ≤ (stochasticBalance (S := S)).expectedReward G :=
  le_trans (mul_le_mul_of_nonneg_left G.sopt_le_opt (sbalRatio_nonneg b_min))
    (theorem_sbal_ext_opt G hb)

/-- **Theorem 2 (`theo:SBalSOPT`) — competitive ratio against `Opt` (unweighted uniform `b`)**
(`arXiv:2411.16947`, §3):
for any finite unweighted instance `G` with uniform server capacity `b` and arbitrary probabilities
`p_{s, r} ∈ [0, 1]`, `sbalRatio b * G.opt ≤ stochasticBalance.expectedReward G`, with
`sbalRatio b → 1 - 1/e` as `b → ∞` (`tendsto_sbalRatio`). -/
theorem theorem_sbal_opt {S : Type*} [Fintype S] [LinearOrder S] {T b : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ s, G.cap s = b) (_hwt : ∀ s, G.weight s = 1) :
    sbalRatio b * G.opt ≤ (stochasticBalance (S := S)).expectedReward G :=
  theorem_sbal_ext_opt G (fun s ↦ by rw [hcap s])

/-- **Theorem 2 (`theo:SBalSOPT`) — competitive ratio against `SOpt` (unweighted uniform `b`)**
(`arXiv:2411.16947`, §3). -/
theorem theorem_sbal_sopt {S : Type*} [Fintype S] [LinearOrder S] {T b : ℕ}
    (G : BMatchingInstance S T) (hcap : ∀ s, G.cap s = b) (_hwt : ∀ s, G.weight s = 1) :
    sbalRatio b * G.sopt ≤ (stochasticBalance (S := S)).expectedReward G :=
  theorem_sbal_ext_sopt G (fun s ↦ by rw [hcap s])

/-! ### Non-degenerate joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for **Theorem 3 (`theo:ext`)** on a concrete non-degenerate weighted
variable-capacity instance (`2` servers with unequal capacities `4, 5`, unequal weights `2, 3`,
and `3` requests with heterogeneous non-vanishing probabilities `1/2, 1/3, 3/4`): all hypotheses
hold simultaneously with strictly positive `sbalRatio 4`, `G.opt`, and `G.sopt`. -/
theorem nonvacuity_theorem_sbal_ext :
    ∃ (G : BMatchingInstance (Fin 2) 3),
      (∀ s, 4 ≤ G.cap s) ∧ G.cap 0 ≠ G.cap 1 ∧ G.weight 0 ≠ G.weight 1 ∧
      0 < sbalRatio 4 ∧ 0 < G.sopt ∧ 0 < G.opt ∧
      sbalRatio 4 * G.opt ≤ (stochasticBalance (S := Fin 2)).expectedReward G := by
  let G : BMatchingInstance (Fin 2) 3 :=
    { cap := fun s ↦ if s = 0 then 4 else 5
      weight := fun s ↦ if s = 0 then 2 else 3
      weight_nonneg := fun s ↦ by split_ifs <;> norm_num
      neighbors := fun _ ↦ Finset.univ
      prob := fun s r ↦ if s = 0 then (if r = 0 then 1 / 2 else 1 / 3) else 3 / 4
      prob_mem_Icc := fun s r ↦ by split_ifs <;> constructor <;> norm_num }
  have hcap4 : ∀ s : Fin 2, 4 ≤ G.cap s := by
    intro s; fin_cases s <;> simp [G]
  have hsopt_pos : 0 < G.sopt := by
    let A0 : DetOfflineAlg (Fin 2) 3 := ⟨fun _ _ ↦ some 0⟩
    have hA_le : A0.expectedReward G ≤ G.sopt := G.expectedReward_le_sopt A0
    have hA_pos : 0 < A0.expectedReward G := by
      rw [A0.expectedReward_eq_sum_assignProb G]
      have h0_assign (Z : Fin 2 × Fin 3 → Bool) : A0.assignmentAt G Z 0 = some 0 := by
        rw [DetOfflineAlg.assignmentAt_eq_admissibleStep]
        simp [A0, admissibleStep_some, G]
      have hterm_nn (r : Fin 3) (s : Fin 2) :
          0 ≤ G.weight s * G.prob s r *
            pmfExpect G.edgePMF (fun Z ↦ if A0.assignmentAt G Z r = some s then 1 else 0) :=
        mul_nonneg (mul_nonneg (G.weight_nonneg s) (G.prob_mem_Icc s r).1)
          (pmfExpect_nonneg _ fun _ ↦ by split_ifs <;> norm_num)
      have hge1 : (∑ s : Fin 2, G.weight s * G.prob s 0 *
            pmfExpect G.edgePMF (fun Z ↦ if A0.assignmentAt G Z 0 = some s then 1 else 0)) ≤
          ∑ r : Fin 3, ∑ s : Fin 2, G.weight s * G.prob s r *
            pmfExpect G.edgePMF (fun Z ↦ if A0.assignmentAt G Z r = some s then 1 else 0) :=
        Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ hterm_nn r s)
          (Finset.mem_univ (0 : Fin 3))
      have hge2 : G.weight 0 * G.prob 0 0 *
            pmfExpect G.edgePMF (fun Z ↦ if A0.assignmentAt G Z 0 = some 0 then 1 else 0) ≤
          ∑ s : Fin 2, G.weight s * G.prob s 0 *
            pmfExpect G.edgePMF (fun Z ↦ if A0.assignmentAt G Z 0 = some s then 1 else 0) :=
        Finset.single_le_sum (fun s _ ↦ hterm_nn 0 s) (Finset.mem_univ (0 : Fin 2))
      have hval0 : G.weight 0 * G.prob 0 0 *
          pmfExpect G.edgePMF (fun Z ↦ if A0.assignmentAt G Z 0 = some 0 then 1 else 0) = 1 := by
        simp only [h0_assign, ↓reduceIte, pmfExpect_const]
        norm_num [G]
      linarith
    exact lt_of_lt_of_le hA_pos hA_le
  exact ⟨G, hcap4, by decide, by norm_num [G], sbalRatio_pos (by omega), hsopt_pos,
    lt_of_lt_of_le hsopt_pos G.sopt_le_opt, theorem_sbal_ext_opt G hcap4⟩

end Papers.arxiv_2411_16947
