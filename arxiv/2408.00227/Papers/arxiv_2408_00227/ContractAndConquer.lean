module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Z. Wan, "Finding a Shortest $M$-link
   Path in a Monge Directed Acyclic Graph", arXiv:2408.00227, https://arxiv.org/abs/2408.00227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2408_00227.Defs
public import Papers.arxiv_2408_00227.LinearDP
public import Papers.arxiv_2408_00227.PBF
public import Papers.arxiv_2408_00227.Probe

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Contract-and-Conquer Algorithm (Section 6)

This module formalizes Section 6 and the polylogarithmic regime corollaries (Sections 1 & 7) of
Joy Z. Wan, *Finding a Shortest $M$-link Path in a Monge Directed Acyclic Graph*
(`arXiv:2408.00227`, lines 1276–1540):

* `LargeRegime`, `stageCount` ($K = \lceil \sqrt{M(N - M) / (N \log_2(N - M))} \rceil$,
  eq. `eq_stages`), and `stageSize` ($m_1, \dots, m_K$, lines 1293–1338).
* `contractAndConquerLambda`: iterative contract-and-conquer procedure finding a member
  $\lambda \in \Lambda_1(M, N)$ while maintaining only a single contraction array $h$ of size
  $\le N$ (lines 1342–1401).
* `contractAndConquer`: full algorithm returning a shortest $M$-link $1$-$N$ path in
  $\mathcal{P}_1^*(M, N)$ by combining `contractAndConquerLambda` with linear-time path
  reconstruction `reconstructPathCostM`.
* **Theorem 6.1 (main.tex:1409–1412)**: `contractAndConquerLambda_complexity`,
  `contractAndConquer_complexity`, `contractAndConquer_space_isBigO`, and
  `contractAndConquer_time_isBigO` proving $O(\sqrt{N M (N - M) \log_2(N - M)})$ time and
  $O(N)$ space via Jensen's inequality on $\log_2$.
* **Polylogarithmic regimes (Sections 1 & 7, lines 172–176 & 1511–1514)**:
  `contractAndConquer_polylog_low` and `contractAndConquer_polylog_high`.
* **Non-degenerate witnesses**: `quadMongeDAG`, `witness_largeRegime_100_50`, and
  `witness_smallRegime_10_4`.
-/

namespace Papers.arxiv_2408_00227

open Cslib.Algorithms.Lean

public section

/-! ### Edge-Agreement Invariance for Monge DAGs -/

namespace MongeDAG

variable {s N : ℕ}

/-- If two Monge DAGs on $[s : N]$ have identical edge lengths on all valid edges
$s \le i < j \le N$, then they have identical minimum $m$-link path lengths $f_s(m, n)$. -/
theorem minLinkLen_eq_of_c_eq {G G' : MongeDAG s N}
    (hc : ∀ i j, s ≤ i → i < j → j ≤ N → G.c i j = G'.c i j)
    {m n : ℕ} (hn : s < n) (hnN : n ≤ N) (hm₁ : 1 ≤ m) (hm₂ : m ≤ n - s) :
    G.minLinkLen m n = G'.minLinkLen m n := by
  have hlen : ∀ (P : DAGPath s N m), P.length G.c = P.length G'.c := by
    intro P
    simp only [DAGPath.length_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hc _ _ (P.mem_bounds _).1 (P.strictMono Fin.castSucc_lt_succ) (P.mem_bounds _).2
  apply le_antisymm
  · obtain ⟨P, hP⟩ := G'.exists_shortestLinkPath hn hnN hm₁ hm₂
    obtain ⟨hPs, hPn, hPl⟩ := G'.mem_shortestLinkPaths_eq_iff.mp hP
    calc G.minLinkLen m n ≤ P.length G.c := G.minLinkLen_le_length P hPs hPn
      _ = P.length G'.c := hlen P
      _ = G'.minLinkLen m n := hPl
  · obtain ⟨P, hP⟩ := G.exists_shortestLinkPath hn hnN hm₁ hm₂
    obtain ⟨hPs, hPn, hPl⟩ := G.mem_shortestLinkPaths_eq_iff.mp hP
    calc G'.minLinkLen m n ≤ P.length G'.c := G'.minLinkLen_le_length P hPs hPn
      _ = P.length G.c := (hlen P).symm
      _ = G.minLinkLen m n := hPl

/-- Edge-agreement invariance for marginal differences $\delta_s(m, n)$. -/
theorem delta_eq_of_c_eq {G G' : MongeDAG s N}
    (hc : ∀ i j, s ≤ i → i < j → j ≤ N → G.c i j = G'.c i j)
    {m n : ℕ} (hn : s < n) (hnN : n ≤ N) :
    G.delta m n = G'.delta m n := by
  by_cases h0 : m = 0
  · subst h0; simp [delta_zero]
  · by_cases hlt : m < n - s
    · rw [G.delta_eq_coe (by omega) hlt, G'.delta_eq_coe (by omega) hlt]
      congr 1
      change G.minLinkLen (m + 1) n - G.minLinkLen m n =
        G'.minLinkLen (m + 1) n - G'.minLinkLen m n
      rw [minLinkLen_eq_of_c_eq hc hn hnN (by omega) (by omega),
        minLinkLen_eq_of_c_eq hc hn hnN (by omega) (by omega)]
    · rw [G.delta_top (by omega) (by omega), G'.delta_top (by omega) (by omega)]

/-- Edge-agreement invariance for parameter intervals $\Lambda_s(m, n)$. -/
theorem lambdaInterval_eq_of_c_eq {G G' : MongeDAG s N}
    (hc : ∀ i j, s ≤ i → i < j → j ≤ N → G.c i j = G'.c i j)
    {m n : ℕ} (hn : s < n) (hnN : n ≤ N) :
    G.lambdaInterval m n = G'.lambdaInterval m n := by
  ext lam
  simp only [mem_lambdaInterval_iff, delta_eq_of_c_eq hc hn hnN]

end MongeDAG

/-! ### Regime Threshold, Stage Count, and Even Link Partition (Section 6, lines 1293–1338) -/

/-- The large contract-and-conquer regime $M(N - M) > 4 N \log_2(N - M)$ (Section 6, line 1302). -/
def LargeRegime (N M : ℕ) : Prop :=
  4 * (N : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ) < (M : ℝ) * ((N - M : ℕ) : ℝ)

/-- Number of stages $K = \lceil \sqrt{M(N - M) / (N \log_2(N - M))} \rceil$ in the large regime
(Section 6, eq. `eq_stages`, line 1318). -/
noncomputable def stageCount (N M : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (((M : ℝ) * ((N - M : ℕ) : ℝ)) /
    ((N : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ))))

/-- Even partition of $M$ into $K$ stage link counts $m_1, \dots, m_K$ (Section 6, lines 1326–1338):
$m_k = \lfloor M / K \rfloor$ for $1 \le k \le K - (M \bmod K)$ and $\lfloor M / K \rfloor + 1$
for $K - (M \bmod K) < k \le K$. -/
def stageSize (M K k : ℕ) : ℕ :=
  if k ≤ K - M % K then M / K else M / K + 1

private theorem two_pow_le_pow_four : ∀ d : ℕ, 2 ≤ d → d ≤ 16 → 2 ^ d ≤ d ^ 4 := by
  intro d hd1 hd2
  have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- In the large regime $M(N - M) > 4 N \log_2(N - M)$, we necessarily have $16 < M < N - 16$
(Section 6, lines 1304–1311). -/
theorem largeRegime_bounds {N M : ℕ} (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) (hL : LargeRegime N M) :
    16 < M ∧ M < N - 16 := by
  set d := N - M
  have hd2 : 2 ≤ d := by omega
  have hNM_gt : 16 < d := by
    by_contra hle
    push Not at hle
    have hpow_nat : 2 ^ d ≤ d ^ 4 := two_pow_le_pow_four d hd2 hle
    have hpow_r : (2 : ℝ) ^ (d : ℝ) ≤ (d : ℝ) ^ (4 : ℕ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_nat
    have hlog_le : (d : ℝ) ≤ Real.logb 2 ((d : ℝ) ^ (4 : ℕ)) :=
      (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr hpow_r
    have hd_le_4log : (d : ℝ) ≤ 4 * Real.logb 2 (d : ℝ) := by
      rw [Real.logb_pow] at hlog_le
      simpa using hlog_le
    have hMN_le : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M ≤ N by omega)
    have hlog_pos : 0 < Real.logb 2 (d : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < d by omega))
    have h1 : (M : ℝ) * (d : ℝ) ≤ (M : ℝ) * (4 * Real.logb 2 (d : ℝ)) :=
      mul_le_mul_of_nonneg_left hd_le_4log (by positivity)
    have h2 : (M : ℝ) * (4 * Real.logb 2 (d : ℝ)) ≤ 4 * (N : ℝ) * Real.logb 2 (d : ℝ) := by
      nlinarith
    exact not_lt_of_ge (le_trans h1 h2) hL
  have hlog_gt4 : (4 : ℝ) < Real.logb 2 (d : ℝ) := by
    have h16 : (16 : ℝ) < (d : ℝ) := by exact_mod_cast hNM_gt
    have h1 : (2 : ℝ) ^ (4 : ℝ) < (d : ℝ) := by norm_num; linarith
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr h1
  have hM_gt : 16 < M := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_lt_N : (d : ℝ) < (N : ℝ) := by exact_mod_cast (show d < N by omega)
    have h1 : 16 * (d : ℝ) < 4 * (N : ℝ) * Real.logb 2 (d : ℝ) := by nlinarith
    have h2 : 16 * (d : ℝ) < (M : ℝ) * (d : ℝ) := lt_trans h1 hL
    have h3 : (16 : ℝ) < (M : ℝ) := lt_of_mul_lt_mul_right h2 (le_of_lt hd_pos)
    exact_mod_cast h3
  exact ⟨hM_gt, by omega⟩

/-- Key structural bounds on the stage count $K = \text{stageCount}(N, M)$ in the large regime
(Section 6, lines 1318–1326): $2 < K$, $(K : \mathbb{R}) < \sqrt{M}$, $4 \le M / K$, $K < N - M$,
and $(K - 1 : \mathbb{R}) \le \sqrt{M(N - M) / (N \log_2(N - M))} \le (K : \mathbb{R})$. -/
theorem stageCount_bounds {N M : ℕ} (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) (hL : LargeRegime N M) :
    let K := stageCount N M
    let x := Real.sqrt (((M : ℝ) * ((N - M : ℕ) : ℝ)) /
      ((N : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ)))
    2 < K ∧ (K : ℝ) < Real.sqrt (M : ℝ) ∧ 4 ≤ M / K ∧ K < N - M ∧
      ((K - 1 : ℕ) : ℝ) ≤ x ∧ x ≤ (K : ℝ) := by
  have ⟨hM16, hNM16⟩ := largeRegime_bounds hM₁ hM₂ hL
  set d := N - M
  have hd16 : 16 < d := by omega
  have hN_pos : 0 < N := by omega
  have hM_pos : 0 < M := by omega
  have hd_pos : 0 < d := by omega
  have hlog4 : (4 : ℝ) < Real.logb 2 (d : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) < (d : ℝ) := by
      norm_num; exact_mod_cast hd16
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr h1
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) := by linarith
  set den := (N : ℝ) * Real.logb 2 (d : ℝ)
  have hden_pos : 0 < den := by positivity
  set rad := ((M : ℝ) * (d : ℝ)) / den
  set x := Real.sqrt rad
  set K := stageCount N M
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt16 : Real.sqrt (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad_gt4 : (4 : ℝ) < rad := by
    rw [lt_div_iff₀ hden_pos]
    unfold LargeRegime at hL
    dsimp only [den]
    linarith
  have hx_gt2 : (2 : ℝ) < x := by
    rw [← hsqrt4]
    exact Real.sqrt_lt_sqrt (by norm_num) hrad_gt4
  have hx_le_K : x ≤ (K : ℝ) := Nat.le_ceil x
  have hK_gt2 : 2 < K := by
    have : (2 : ℝ) < (K : ℝ) := lt_of_lt_of_le hx_gt2 hx_le_K
    exact_mod_cast this
  have hK_lt_x1 : (K : ℝ) < x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hKm1_le_x : ((K - 1 : ℕ) : ℝ) ≤ x := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hrad_lt_M4 : rad < (M : ℝ) / 4 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have hd_lt_N : (d : ℝ) < (N : ℝ) := by exact_mod_cast (show d < N by omega)
    dsimp only [den]
    have h1 : (d : ℝ) * 4 < (N : ℝ) * Real.logb 2 (d : ℝ) := by
      calc (d : ℝ) * 4 < (N : ℝ) * 4 := by linarith
        _ < (N : ℝ) * Real.logb 2 (d : ℝ) :=
            mul_lt_mul_of_pos_left hlog4 (by positivity)
    calc (M : ℝ) * (d : ℝ) * 4 = (M : ℝ) * ((d : ℝ) * 4) := by ring
      _ < (M : ℝ) * ((N : ℝ) * Real.logb 2 (d : ℝ)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
  have hx_lt_sM2 : x < Real.sqrt (M : ℝ) / 2 := by
    have h1 : x < Real.sqrt ((M : ℝ) / 4) := Real.sqrt_lt_sqrt (by positivity) hrad_lt_M4
    rw [Real.sqrt_div (by positivity), hsqrt4] at h1
    exact h1
  have hsM_gt4 : (4 : ℝ) < Real.sqrt (M : ℝ) := by
    rw [← hsqrt16]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hM16)
  have hK_lt_sM : (K : ℝ) < Real.sqrt (M : ℝ) := by linarith
  have h4le_div : 4 ≤ M / K := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < K)]
    have h1 : (4 * K : ℝ) < (M : ℝ) := by
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith
    have h2 : 4 * K < M := by exact_mod_cast h1
    omega
  have hrad_lt_d4 : rad < (d : ℝ) / 4 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    have hM_lt_N : (M : ℝ) < (N : ℝ) := by exact_mod_cast (show M < N by omega)
    dsimp only [den]
    have h1 : (M : ℝ) * 4 < (N : ℝ) * Real.logb 2 (d : ℝ) := by
      calc (M : ℝ) * 4 < (N : ℝ) * 4 := by linarith
        _ < (N : ℝ) * Real.logb 2 (d : ℝ) :=
            mul_lt_mul_of_pos_left hlog4 (by positivity)
    calc (M : ℝ) * (d : ℝ) * 4 = (d : ℝ) * ((M : ℝ) * 4) := by ring
      _ < (d : ℝ) * ((N : ℝ) * Real.logb 2 (d : ℝ)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
  have hx_lt_sd2 : x < Real.sqrt (d : ℝ) / 2 := by
    have h1 : x < Real.sqrt ((d : ℝ) / 4) := Real.sqrt_lt_sqrt (by positivity) hrad_lt_d4
    rw [Real.sqrt_div (by positivity), hsqrt4] at h1
    exact h1
  have hsd_gt4 : (4 : ℝ) < Real.sqrt (d : ℝ) := by
    rw [← hsqrt16]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hd16)
  have hK_lt_d : K < d := by
    have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have h1 : (K : ℝ) < (d : ℝ) := by nlinarith
    exact_mod_cast h1
  exact ⟨hK_gt2, hK_lt_sM, h4le_div, hK_lt_d, hKm1_le_x, hx_le_K⟩

theorem sum_stageSize_eq {M K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, stageSize M K k = M := by
  set K' := K - M % K
  have hmod : M % K < K := Nat.mod_lt M (by omega)
  have hsplit : Finset.Icc 1 K = Finset.Icc 1 K' ∪ Finset.Icc (K' + 1) K := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 K') (Finset.Icc (K' + 1) K) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have h1 : ∑ k ∈ Finset.Icc 1 K', stageSize M K k = K' * (M / K) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 K', stageSize M K k = ∑ _k ∈ Finset.Icc 1 K', (M / K) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := (Finset.mem_Icc.mp hk).2
      simp [stageSize, K', hk']
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have h2 : ∑ k ∈ Finset.Icc (K' + 1) K, stageSize M K k = (M % K) * (M / K + 1) := by
    have hcongr : ∑ k ∈ Finset.Icc (K' + 1) K, stageSize M K k =
        ∑ _k ∈ Finset.Icc (K' + 1) K, (M / K + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : ¬ k ≤ K' := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [stageSize, K', hk']
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    congr 1; omega
  rw [h1, h2]
  have hdiv : K * (M / K) + M % K = M := Nat.div_add_mod M K
  have hKeq : K' + M % K = K := by omega
  calc K' * (M / K) + M % K * (M / K + 1)
      = (K' + M % K) * (M / K) + M % K := by ring
    _ = K * (M / K) + M % K := by rw [hKeq]
    _ = M := hdiv

theorem stageSize_ge_div (M K k : ℕ) : M / K ≤ stageSize M K k := by
  unfold stageSize; split_ifs <;> omega

theorem stageSize_le_div_succ (M K k : ℕ) : stageSize M K k ≤ M / K + 1 := by
  unfold stageSize; split_ifs <;> omega

/-! ### Iterative Contract-and-Conquer Algorithm (Section 6, lines 1342–1401) -/

/-- Explicit single-array contracted Monge DAG $G_{r - 1}$ represented using ONLY the original
graph $G_1$ and the contraction array $h$ of size $N - r + 1$ (Section 6, lines 1344–1347). -/
private noncomputable def contractedGraphFromArray {N s : ℕ} (G₁ : MongeDAG 1 N)
    (Gcur : MongeDAG s N) (mk r : ℕ) (h : Array ℝ)
    (hm : 1 ≤ mk) (hr : s + mk < r) (hrN : r < N)
    (hTail : ∀ i j, s < i → i < j → j ≤ N → Gcur.c i j = G₁.c i j)
    (hh : ∀ j, r ≤ j → j ≤ N → shiftedGet h r j = Gcur.contractEdge mk r hr j) :
    MongeDAG (r - 1) N where
  hs := by have := Gcur.hs; omega
  hsN := by omega
  c i j := if i = r - 1 then shiftedGet h r j else G₁.c i j
  monge := by
    intro i₁ i₂ j₁ j₂ hi₁ h12 h2j1 hj12 hj2N
    have hAgree : ∀ i j, r - 1 ≤ i → i < j → j ≤ N →
        (if i = r - 1 then shiftedGet h r j else G₁.c i j) =
          (Gcur.contractDAG mk r hm hr hrN).c i j := by
      intro i j hi hij hjN
      by_cases hroot : i = r - 1
      · subst hroot
        rw [ite_eq_left rfl, Gcur.contractDAG_c_root hm hr hrN j]
        exact hh j (by omega) hjN
      · rw [ite_eq_right hroot, Gcur.contractDAG_c_other hm hr hrN hroot j]
        exact (hTail i j (by omega) hij hjN).symm
    rw [hAgree i₁ j₁ hi₁ (by omega) (by omega), hAgree i₂ j₂ (by omega) (by omega) hj2N,
      hAgree i₁ j₂ hi₁ (by omega) hj2N, hAgree i₂ j₁ (by omega) h2j1 (by omega)]
    exact Gcur.contractDAG_monge hm hr hrN hi₁ h12 h2j1 hj12 hj2N

private theorem contractedGraphFromArray_c_eq_contractDAG {N s : ℕ} (G₁ : MongeDAG 1 N)
    (Gcur : MongeDAG s N) (mk r : ℕ) (h : Array ℝ)
    (hm : 1 ≤ mk) (hr : s + mk < r) (hrN : r < N)
    (hTail : ∀ i j, s < i → i < j → j ≤ N → Gcur.c i j = G₁.c i j)
    (hh : ∀ j, r ≤ j → j ≤ N → shiftedGet h r j = Gcur.contractEdge mk r hr j) :
    ∀ i j, r - 1 ≤ i → i < j → j ≤ N →
      (contractedGraphFromArray G₁ Gcur mk r h hm hr hrN hTail hh).c i j =
        (Gcur.contractDAG mk r hm hr hrN).c i j := by
  intro i j hi hij hjN
  change (if i = r - 1 then shiftedGet h r j else G₁.c i j) = _
  by_cases hroot : i = r - 1
  · subst hroot
    rw [ite_eq_left rfl, Gcur.contractDAG_c_root hm hr hrN j]
    exact hh j (by omega) hjN
  · rw [ite_eq_right hroot, Gcur.contractDAG_c_other hm hr hrN hroot j]
    exact (hTail i j (by omega) hij hjN).symm

/-- Iterative contract-and-conquer stage loop (Section 6, lines 1348–1389).
`rem` is the number of probe stages remaining before the final PBF stage (`rem = K - k`).
`liveH` tracks the live memory of the single contraction array $h$ (`≤ N`). -/
private noncomputable def contractAndConquerLoop {N : ℕ} (G₁ : MongeDAG 1 N) (M K : ℕ) :
    (rem : ℕ) → (k s Mcur : ℕ) → (Gcur : MongeDAG s N) → (liveH : ℕ) → CostM ℝ
  | 0, _, s, Mcur, Gcur, liveH => do
    let (f, fBar) ← CostM.withLiveSpace liveH (pbf Gcur Mcur N)
    CostM.tickBoth 1 (liveH + f.size + fBar.size)
    pure (shiftedGet fBar (s + Mcur + 1) N - shiftedGet f (s + Mcur) N)
  | rem + 1, k, s, Mcur, Gcur, liveH => do
    let mk := stageSize M K k
    let res ← CostM.withLiveSpace liveH (probe Gcur Mcur mk)
    match res with
    | .hit lam =>
      CostM.tickBoth 1 liveH
      pure lam
    | .contracted r h =>
      CostM.tickBoth 1 h.size
      let _ := Classical.propDecidable
      if h1 : 1 ≤ mk ∧ s + mk < r ∧ r < N then
        if h2 : (∀ i j, s < i → i < j → j ≤ N → Gcur.c i j = G₁.c i j) ∧
            (∀ j, r ≤ j → j ≤ N → shiftedGet h r j = Gcur.contractEdge mk r h1.2.1 j) then
          contractAndConquerLoop G₁ M K rem (k + 1) (r - 1) (Mcur - mk)
            (contractedGraphFromArray G₁ Gcur mk r h h1.1 h1.2.1 h1.2.2 h2.1 h2.2) h.size
        else pure 0
      else pure 0

/-- The Contract-and-Conquer (C&C) algorithm for finding a parameter $\lambda \in \Lambda_1(M, N)$
(Section 6, lines 1286–1401):
* Small regime ($M(N - M) \le 4 N \log_2(N - M)$): invokes `pbf G M N` and returns
  $\delta_1(M, N)$.
* Large regime ($M(N - M) > 4 N \log_2(N - M)$): runs at most $K = \text{stageCount}(N, M)$
  iterative stages of `probe` and contraction, finishing with `pbf` on stage $K$. -/
noncomputable def contractAndConquerLambda {N : ℕ} (G : MongeDAG 1 N) (M : ℕ) : CostM ℝ :=
  let _ := Classical.propDecidable
  if LargeRegime N M then
    let K := stageCount N M
    contractAndConquerLoop G M K (K - 1) 1 1 M G 0
  else do
    let (f, fBar) ← pbf G M N
    CostM.tickBoth 1 (f.size + fBar.size)
    pure (shiftedGet fBar (1 + M + 1) N - shiftedGet f (1 + M) N)

/-! ### Correctness and Stage-Sum Analysis for `contractAndConquerLambda` -/

private theorem contractAndConquerLoop_spec {N M K : ℕ} (G₁ : MongeDAG 1 N)
    (hMdiv : 4 ≤ M / K) :
    ∀ (rem k s Mcur : ℕ) (Gcur : MongeDAG s N) (liveH : ℕ),
      k + rem = K → 1 ≤ k →
      Mcur = ∑ i ∈ Finset.Icc k K, stageSize M K i →
      Mcur ≤ N - s - 1 →
      liveH ≤ N →
      (∀ i j, s < i → i < j → j ≤ N → Gcur.c i j = G₁.c i j) →
      Gcur.lambdaInterval Mcur N = G₁.lambdaInterval M N →
      let out := contractAndConquerLoop G₁ M K rem k s Mcur Gcur liveH
      out.ret ∈ G₁.lambdaInterval M N ∧
      out.time.space ≤ 34 * N + 8 ∧
      ∃ (t : ℕ) (d : Fin t → ℕ),
        t ≤ rem ∧
        (∀ i, 2 ≤ d i) ∧
        (∑ i : Fin t, (d i - 2) ≤ N - s - Mcur - 1) ∧
        ((out.time.steps : ℝ) ≤
          801 * ((((M / K + 1 : ℕ) : ℝ) * ((N - s - Mcur + 2 * (rem + 1) : ℕ) : ℝ)) +
            (N : ℝ) * ∑ i : Fin t, Real.logb 2 (d i : ℝ))) := by
  intro rem
  induction rem with
  | zero =>
    intro k s Mcur Gcur liveH hkrem hk1 hMcur hMcur_le hlive _ hLam
    have hkK : k = K := by omega
    have hMcur_eq : Mcur = stageSize M K K := by
      rw [hMcur, hkK, Finset.Icc_self, Finset.sum_singleton]
    have hMcur_ge4 : 4 ≤ Mcur := by
      rw [hMcur_eq]; exact le_trans hMdiv (stageSize_ge_div M K K)
    have hMcur_le_div : Mcur ≤ M / K + 1 := by
      rw [hMcur_eq]; exact stageSize_le_div_succ M K K
    have hpbf := pbf_spec Gcur (by omega : 1 ≤ Mcur) (by omega : s + Mcur < N) le_rfl
    obtain ⟨pRes, hpRes_eq⟩ : ∃ a, (pbf Gcur Mcur N).ret = a := ⟨_, rfl⟩
    dsimp only at hpbf
    simp only [hpRes_eq] at hpbf
    have hf_sz : pRes.1.size = N - s + 1 - Mcur := hpbf.1.1
    have hfBar_sz : pRes.2.size = N - s - Mcur := hpbf.2.1.1
    have hlam_eq : shiftedGet pRes.2 (s + Mcur + 1) N - shiftedGet pRes.1 (s + Mcur) N =
        Gcur.deltaReal Mcur N := by
      rw [shiftedGet_eq (by rw [hfBar_sz]; omega), shiftedGet_eq (by rw [hf_sz]; omega),
        hpbf.2.1.2 N (by omega) le_rfl, hpbf.1.2 N (by omega) le_rfl]
    have hret : (contractAndConquerLoop G₁ M K 0 k s Mcur Gcur liveH).ret =
        Gcur.deltaReal Mcur N := by
      simp only [contractAndConquerLoop, TimeM.ret_bind, CostM.ret_withLiveSpace,
        TimeM.ret_pure, hpRes_eq, hlam_eq]
    have hst : (contractAndConquerLoop G₁ M K 0 k s Mcur Gcur liveH).time.steps =
        (pbf Gcur Mcur N).time.steps + 1 := by
      simp only [contractAndConquerLoop, CostM.steps_bind, CostM.steps_withLiveSpace,
        CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace, hpRes_eq, Nat.add_zero]
    have hsp : (contractAndConquerLoop G₁ M K 0 k s Mcur Gcur liveH).time.space =
        max (liveH + (pbf Gcur Mcur N).time.space) (liveH + pRes.1.size + pRes.2.size) := by
      simp only [contractAndConquerLoop, CostM.space_bind, CostM.space_withLiveSpace,
        CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace, hpRes_eq, Nat.max_zero]
    refine ⟨?_, ?_, 0, Fin.elim0, le_rfl, fun i ↦ i.elim0, by simp, ?_⟩
    · rw [hret, ← hLam]
      exact (Gcur.deltaReal_mem_lambdaInterval Gcur.hsN le_rfl (by omega) (by omega)).1
    · rw [hsp]
      have h1 := hpbf.2.2.2.2
      have hs := Gcur.hs
      simp only [max_le_iff]; omega
    · rw [hst]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
      have hst_nat : (pbf Gcur Mcur N).time.steps + 1 ≤
          801 * ((M / K + 1) * (N - s - Mcur + 2 * (0 + 1))) := by
        have h1 : (pbf Gcur Mcur N).time.steps ≤ 24 * Mcur * (N - s + 1 - Mcur) := hpbf.2.2.2.1
        have h2 : Mcur * (N - s + 1 - Mcur) ≤ (M / K + 1) * (N - s - Mcur + 2) :=
          Nat.mul_le_mul hMcur_le_div (by omega)
        have h3 : 1 ≤ (M / K + 1) * (N - s - Mcur + 2) :=
          Nat.mul_pos (by omega) (by omega)
        calc (pbf Gcur Mcur N).time.steps + 1
            ≤ 24 * (Mcur * (N - s + 1 - Mcur)) + 1 := by linarith only [h1]
          _ ≤ 24 * ((M / K + 1) * (N - s - Mcur + 2)) +
                (M / K + 1) * (N - s - Mcur + 2) := Nat.add_le_add (Nat.mul_le_mul_left 24 h2) h3
          _ = 25 * ((M / K + 1) * (N - s - Mcur + 2 * (0 + 1))) := by ring
          _ ≤ 801 * ((M / K + 1) * (N - s - Mcur + 2 * (0 + 1))) :=
                Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hst_nat
  | succ rem ih =>
    intro k s Mcur Gcur liveH hkrem hk1 hMcur hMcur_le hlive hTail hLam
    set mk := stageSize M K k
    have hmk_ge4 : 4 ≤ mk := le_trans hMdiv (stageSize_ge_div M K k)
    have hmk_le : mk ≤ M / K + 1 := stageSize_le_div_succ M K k
    have hMcur_split : Mcur = mk + ∑ i ∈ Finset.Icc (k + 1) K, stageSize M K i := by
      rw [hMcur]
      have hIcc : Finset.Icc k K = insert k (Finset.Icc (k + 1) K) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Icc (k + 1) K := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
    have hrem_ge4 : 4 ≤ ∑ i ∈ Finset.Icc (k + 1) K, stageSize M K i := by
      have hK_mem : K ∈ Finset.Icc (k + 1) K := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
      have hle := Finset.single_le_sum (f := stageSize M K) (fun _ _ ↦ Nat.zero_le _) hK_mem
      exact le_trans hMdiv (le_trans (stageSize_ge_div M K K) hle)
    have hMcur_ge8 : 4 ≤ Mcur := by omega
    have hmk_le_M : mk ≤ Mcur - 2 := by omega
    have hprobe := probe_spec Gcur hMcur_ge8 hMcur_le (by omega : 2 ≤ mk) hmk_le_M
    have hpc := probe_complexity Gcur hMcur_ge8 hMcur_le (by omega : 2 ≤ mk) hmk_le_M
    set r := Gcur.mProbe Mcur mk hMcur_ge8 hMcur_le (by omega) hmk_le_M
    have hr_ge : s + mk + 1 ≤ r := Gcur.mProbe_ge hMcur_ge8 hMcur_le (by omega) hmk_le_M
    have hr_le : r ≤ N - Mcur + mk := Gcur.mProbe_le hMcur_ge8 hMcur_le (by omega) hmk_le_M
    have hr_def : Gcur.mProbe Mcur mk hMcur_ge8 hMcur_le (by omega) hmk_le_M = r := rfl
    dsimp only at hprobe hpc
    simp only [hr_def] at hprobe hpc
    set d0 := r - s - mk + 1
    have hd0_ge2 : 2 ≤ d0 := by omega
    have hs := Gcur.hs
    have hNs_le : N - s + 1 ≤ N := by omega
    have hprobe_sp : liveH + (probe Gcur Mcur mk).time.space ≤ 34 * N + 8 := by
      have := hprobe.2.2; omega
    have hprobe_st_r : ((probe Gcur Mcur mk).time.steps : ℝ) + 1 ≤
        801 * ((mk : ℝ) * (d0 : ℝ) + (N : ℝ) * Real.logb 2 (d0 : ℝ)) := by
      have hlog0 : 0 ≤ Real.logb 2 (d0 : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ d0 by omega))
      have hNs_r : ((N - s + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNs_le
      have h1 : ((N - s + 1 : ℕ) : ℝ) * Real.logb 2 (d0 : ℝ) ≤ (N : ℝ) * Real.logb 2 (d0 : ℝ) :=
        mul_le_mul_of_nonneg_right hNs_r hlog0
      have hmd_ge1 : (1 : ℝ) ≤ (mk : ℝ) * (d0 : ℝ) := by
        have : 1 ≤ mk * d0 := by nlinarith
        exact_mod_cast this
      have hNlog0 : (0 : ℝ) ≤ (N : ℝ) * Real.logb 2 (d0 : ℝ) := by positivity
      linarith only [hpc.1, h1, hmd_ge1, hNlog0]
    cases hres : (probe Gcur Mcur mk).ret with
    | hit lam =>
      rw [hres] at hprobe
      have hret : (contractAndConquerLoop G₁ M K (rem + 1) k s Mcur Gcur liveH).ret = lam := by
        simp only [contractAndConquerLoop, TimeM.ret_bind, CostM.ret_withLiveSpace,
          TimeM.ret_pure, hres, mk]
      have hst : (contractAndConquerLoop G₁ M K (rem + 1) k s Mcur Gcur liveH).time.steps =
          (probe Gcur Mcur mk).time.steps + 1 := by
        simp only [contractAndConquerLoop, CostM.steps_bind, CostM.steps_withLiveSpace,
          CostM.steps_tickBoth, CostM.steps_pure, CostM.ret_withLiveSpace, hres, mk, Nat.add_zero]
      have hsp : (contractAndConquerLoop G₁ M K (rem + 1) k s Mcur Gcur liveH).time.space =
          max (liveH + (probe Gcur Mcur mk).time.space) liveH := by
        simp only [contractAndConquerLoop, CostM.space_bind, CostM.space_withLiveSpace,
          CostM.space_tickBoth, CostM.space_pure, CostM.ret_withLiveSpace, hres, mk, Nat.max_zero]
      refine ⟨by rw [hret, ← hLam]; exact hprobe.1,
        by rw [hsp]; exact max_le hprobe_sp (by omega),
        1, fun _ ↦ d0, by omega, fun _ ↦ hd0_ge2, ?_, ?_⟩
      · simp only [Fin.sum_univ_one]; omega
      · rw [hst, Nat.cast_add, Nat.cast_one]
        simp only [Fin.sum_univ_one]
        have hmk_r : (mk : ℝ) ≤ ((M / K + 1 : ℕ) : ℝ) := by exact_mod_cast hmk_le
        have hd0_le_lin : (d0 : ℝ) ≤ ((N - s - Mcur + 2 * (rem + 1 + 1) : ℕ) : ℝ) := by
          exact_mod_cast (show d0 ≤ N - s - Mcur + 2 * (rem + 1 + 1) by omega)
        have hprod : (mk : ℝ) * (d0 : ℝ) ≤
            ((M / K + 1 : ℕ) : ℝ) * ((N - s - Mcur + 2 * (rem + 1 + 1) : ℕ) : ℝ) :=
          mul_le_mul hmk_r hd0_le_lin (by positivity) (by positivity)
        linarith only [hprobe_st_r, hprod]
    | contracted r' h =>
      rw [hres] at hprobe
      rcases hprobe.1 with ⟨hr'_eq, _, hLamCon, hh_sz, hh_val⟩
      subst hr'_eq
      have h1 : 1 ≤ mk ∧ s + mk < r ∧ r < N := ⟨by omega, by omega, by omega⟩
      have hh_shift : ∀ j, r ≤ j → j ≤ N → shiftedGet h r j = Gcur.contractEdge mk r h1.2.1 j := by
        intro j hj1 hj2
        rw [shiftedGet_eq (by rw [hh_sz]; omega)]
        exact hh_val j hj1 hj2
      have h2 : (∀ i j, s < i → i < j → j ≤ N → Gcur.c i j = G₁.c i j) ∧
          (∀ j, r ≤ j → j ≤ N → shiftedGet h r j = Gcur.contractEdge mk r h1.2.1 j) :=
        ⟨hTail, hh_shift⟩
      set Gnext := contractedGraphFromArray G₁ Gcur mk r h h1.1 h1.2.1 h1.2.2 h2.1 h2.2
      have hTailNext : ∀ i j, r - 1 < i → i < j → j ≤ N → Gnext.c i j = G₁.c i j := by
        intro i j hi _ _
        change (if i = r - 1 then shiftedGet h r j else G₁.c i j) = G₁.c i j
        rw [ite_eq_right (by omega)]
      have hLamNext : Gnext.lambdaInterval (Mcur - mk) N = G₁.lambdaInterval M N := by
        have heq := MongeDAG.lambdaInterval_eq_of_c_eq
          (contractedGraphFromArray_c_eq_contractDAG G₁ Gcur mk r h h1.1 h1.2.1 h1.2.2 h2.1 h2.2)
          (m := Mcur - mk) (n := N) Gnext.hsN le_rfl
        exact heq.trans (hLamCon.trans hLam)
      have hrec := ih (k + 1) (r - 1) (Mcur - mk) Gnext h.size (by omega) (by omega)
        (by omega) (by omega) (by omega) hTailNext hLamNext
      dsimp only at hrec
      have hret : (contractAndConquerLoop G₁ M K (rem + 1) k s Mcur Gcur liveH).ret =
          (contractAndConquerLoop G₁ M K rem (k + 1) (r - 1) (Mcur - mk) Gnext h.size).ret := by
        simp only [contractAndConquerLoop, TimeM.ret_bind, CostM.ret_withLiveSpace,
          hres, dite_eq_left h1, dite_eq_left h2, mk, Gnext]
      have hst : (contractAndConquerLoop G₁ M K (rem + 1) k s Mcur Gcur liveH).time.steps =
          (probe Gcur Mcur mk).time.steps +
            (1 + (contractAndConquerLoop G₁ M K rem (k + 1) (r - 1) (Mcur - mk)
              Gnext h.size).time.steps) := by
        simp only [contractAndConquerLoop, CostM.steps_bind, CostM.steps_withLiveSpace,
          CostM.steps_tickBoth, CostM.ret_withLiveSpace, hres, dite_eq_left h1, dite_eq_left h2,
          mk, Gnext]
      have hsp : (contractAndConquerLoop G₁ M K (rem + 1) k s Mcur Gcur liveH).time.space =
          max (liveH + (probe Gcur Mcur mk).time.space)
            (max h.size (contractAndConquerLoop G₁ M K rem (k + 1) (r - 1) (Mcur - mk)
              Gnext h.size).time.space) := by
        simp only [contractAndConquerLoop, CostM.space_bind, CostM.space_withLiveSpace,
          CostM.space_tickBoth, CostM.ret_withLiveSpace, hres, dite_eq_left h1, dite_eq_left h2,
          mk, Gnext]
      rcases hrec.2.2 with ⟨t', d', ht'_le, hd'_ge2, hd'_sum, hrec_st⟩
      refine ⟨by rw [hret]; exact hrec.1,
        by rw [hsp]; exact max_le hprobe_sp (max_le (by omega) hrec.2.1),
        t' + 1, Fin.cons d0 d', by omega, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases hd0_ge2 (fun j ↦ hd'_ge2 j) i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · rw [hst, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hmk_r : (mk : ℝ) ≤ ((M / K + 1 : ℕ) : ℝ) := by exact_mod_cast hmk_le
        have hmk_mul : (mk : ℝ) * (d0 : ℝ) ≤ ((M / K + 1 : ℕ) : ℝ) * (d0 : ℝ) :=
          mul_le_mul_of_nonneg_right hmk_r (by positivity)
        have htel_nat : d0 + (N - (r - 1) - (Mcur - mk) + 2 * (rem + 1)) =
            N - s - Mcur + 2 * (rem + 1 + 1) := by omega
        have htel_r : (d0 : ℝ) + ((N - (r - 1) - (Mcur - mk) + 2 * (rem + 1) : ℕ) : ℝ) =
            ((N - s - Mcur + 2 * (rem + 1 + 1) : ℕ) : ℝ) := by
          exact_mod_cast htel_nat
        calc (((probe Gcur Mcur mk).time.steps +
                (1 + (contractAndConquerLoop G₁ M K rem (k + 1) (r - 1) (Mcur - mk)
                  Gnext h.size).time.steps) : ℕ) : ℝ)
            = (((probe Gcur Mcur mk).time.steps : ℝ) + 1) +
              ((contractAndConquerLoop G₁ M K rem (k + 1) (r - 1) (Mcur - mk)
                Gnext h.size).time.steps : ℝ) := by push_cast; ring
          _ ≤ 801 * ((mk : ℝ) * (d0 : ℝ) + (N : ℝ) * Real.logb 2 (d0 : ℝ)) +
              801 * (((M / K + 1 : ℕ) : ℝ) *
                  ((N - (r - 1) - (Mcur - mk) + 2 * (rem + 1) : ℕ) : ℝ) +
                (N : ℝ) * ∑ i : Fin t', Real.logb 2 (d' i : ℝ)) :=
              add_le_add hprobe_st_r hrec_st
          _ ≤ 801 * (((M / K + 1 : ℕ) : ℝ) * ((N - s - Mcur + 2 * (rem + 1 + 1) : ℕ) : ℝ) +
                (N : ℝ) * (Real.logb 2 (d0 : ℝ) + ∑ i : Fin t', Real.logb 2 (d' i : ℝ))) := by
              nlinarith only [hmk_mul, htel_r]

/-- Correctness of `contractAndConquerLambda`: returns $\lambda \in \Lambda_1(M, N)$ for every
Monge DAG $G$ on $[1 : N]$ and $2 \le M \le N - 2$. -/
theorem contractAndConquerLambda_mem {N M : ℕ} (G : MongeDAG 1 N)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) :
    (contractAndConquerLambda G M).ret ∈ G.lambdaInterval M N := by
  unfold contractAndConquerLambda
  split_ifs with hL
  · have ⟨hK2, _, hdiv, _, _, _⟩ := stageCount_bounds hM₁ hM₂ hL
    have hspec := contractAndConquerLoop_spec G hdiv (stageCount N M - 1) 1 1 M G 0
      (by omega) le_rfl (sum_stageSize_eq (by omega)).symm (by omega) (Nat.zero_le N)
      (fun _ _ _ _ _ ↦ rfl) rfl
    exact hspec.1
  · have hpbf := pbf_spec G (by omega : 1 ≤ M) (by omega : 1 + M < N) le_rfl
    obtain ⟨pRes, hpRes_eq⟩ : ∃ a, (pbf G M N).ret = a := ⟨_, rfl⟩
    dsimp only at hpbf
    simp only [hpRes_eq] at hpbf
    have hf_sz : pRes.1.size = N - 1 + 1 - M := hpbf.1.1
    have hfBar_sz : pRes.2.size = N - 1 - M := hpbf.2.1.1
    have hlam_eq : shiftedGet pRes.2 (1 + M + 1) N - shiftedGet pRes.1 (1 + M) N =
        G.deltaReal M N := by
      rw [shiftedGet_eq (by rw [hfBar_sz]; omega), shiftedGet_eq (by rw [hf_sz]; omega),
        hpbf.2.1.2 N (by omega) le_rfl, hpbf.1.2 N (by omega) le_rfl]
    simp only [TimeM.ret_bind, TimeM.ret_pure, hpRes_eq, hlam_eq]
    exact (G.deltaReal_mem_lambdaInterval G.hsN le_rfl (by omega) (by omega)).1

/-! ### Jensen's Inequality and Theorem 6.1 Complexity Proof (main.tex:1409–1493) -/

/-- Concavity of $\log_2$ (Jensen's inequality) applied to the stage probe-window widths
$d_1, \dots, d_t$ (Section 6, lines 1466–1477). -/
private theorem sum_logb_le_mul_logb_avg {t : ℕ} (ht : 1 ≤ t) (d : Fin t → ℕ)
    (hd : ∀ i, 2 ≤ d i) {B : ℝ} (hsum : ∑ i : Fin t, (d i : ℝ) ≤ B) :
    ∑ i : Fin t, Real.logb 2 (d i : ℝ) ≤ (t : ℝ) * Real.logb 2 (B / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hB_pos : 0 < B := by
    have h1 : (0 : ℝ) < ∑ i : Fin t, (d i : ℝ) := by
      refine Finset.sum_pos (fun i _ ↦ ?_) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      have := hd i; positivity
    linarith
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ) (w := fun _ : Fin t ↦ ((t : ℝ)⁻¹)) (p := fun i ↦ (d i : ℝ))
    (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt ht_pos)])
    (fun i _ ↦ by have := hd i; change (0 : ℝ) < (d i : ℝ); positivity)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have havg_le : (t : ℝ)⁻¹ * ∑ i : Fin t, (d i : ℝ) ≤ B / (t : ℝ) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have havg_pos : 0 < (t : ℝ)⁻¹ * ∑ i : Fin t, (d i : ℝ) := by
    refine mul_pos (by positivity) (Finset.sum_pos (fun i _ ↦ ?_)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩))
    have := hd i; positivity
  have hlog_mono : Real.log ((t : ℝ)⁻¹ * ∑ i : Fin t, (d i : ℝ)) ≤ Real.log (B / (t : ℝ)) :=
    Real.log_le_log havg_pos havg_le
  have hlog_sum : (t : ℝ)⁻¹ * ∑ i : Fin t, Real.log (d i : ℝ) ≤ Real.log (B / (t : ℝ)) :=
    le_trans hjensen hlog_mono
  have hlog_mul : ∑ i : Fin t, Real.log (d i : ℝ) ≤ (t : ℝ) * Real.log (B / (t : ℝ)) := by
    calc ∑ i : Fin t, Real.log (d i : ℝ)
        = (t : ℝ) * ((t : ℝ)⁻¹ * ∑ i : Fin t, Real.log (d i : ℝ)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul]
      _ ≤ (t : ℝ) * Real.log (B / (t : ℝ)) := mul_le_mul_of_nonneg_left hlog_sum (by positivity)
  simp only [Real.logb, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlog_mul (by positivity)

/-- **Theorem 6.1 (main.tex:1409–1412) for `contractAndConquerLambda`**: finds
$\lambda \in \Lambda_1(M, N)$ in $O(\sqrt{N M (N - M) \log_2(N - M)})$ time (`C_time = 5620`)
and $O(N)$ space (`C_space = 42`). -/
theorem contractAndConquerLambda_complexity {N M : ℕ} (G : MongeDAG 1 N)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) :
    ((contractAndConquerLambda G M).time.steps : ℝ) ≤
      5620 * Real.sqrt ((N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) *
        Real.logb 2 ((N - M : ℕ) : ℝ)) ∧
    (contractAndConquerLambda G M).time.space ≤ 42 * N := by
  set d := N - M
  have hd2 : 2 ≤ d := by omega
  have hN4 : 4 ≤ N := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd2)
  have hlog_pos : 0 < Real.logb 2 (d : ℝ) := by linarith
  set S := Real.sqrt ((N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ))
  unfold contractAndConquerLambda
  split_ifs with hL
  · -- Large regime: $M(N - M) > 4 N \log_2(N - M)$
    set K := stageCount N M
    set x := Real.sqrt (((M : ℝ) * (d : ℝ)) / ((N : ℝ) * Real.logb 2 (d : ℝ)))
    have hK_def : stageCount N M = K := rfl
    have ⟨hK2, _, hdiv4, hK_lt_d, hKm1_le_x, hx_le_K⟩ := stageCount_bounds hM₁ hM₂ hL
    rw [hK_def] at hK2 hdiv4 hK_lt_d hKm1_le_x hx_le_K
    have hspec := contractAndConquerLoop_spec G hdiv4 (K - 1) 1 1 M G 0
      (by omega) le_rfl (sum_stageSize_eq (by omega)).symm (by omega) (Nat.zero_le N)
      (fun _ _ _ _ _ ↦ rfl) rfl
    dsimp only at hspec ⊢
    rcases hspec.2.2 with ⟨t, ds, ht_le, hds_ge2, hds_sum, hsteps⟩
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < (N : ℝ) * Real.logb 2 (d : ℝ) := by positivity
    -- Algebraic identities connecting $x$ and $S$:
    have hterm1_id : ((M : ℝ) / x) * (d : ℝ) = S := by
      have hsq : ((M : ℝ) / x * (d : ℝ)) ^ 2 =
          (N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ) := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (M : ℝ) / x * (d : ℝ)), hsq]
    have hterm2_id : (N : ℝ) * x * Real.logb 2 (d : ℝ) = S := by
      have hsq : ((N : ℝ) * x * Real.logb 2 (d : ℝ)) ^ 2 =
          (N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (N : ℝ) * x * Real.logb 2 (d : ℝ)), hsq]
    -- Bound term 1: `(M / K + 1) * (N - 1 - M + 2 * K) ≤ 6 * S`
    have hlin_bound : ((M / K + 1 : ℕ) : ℝ) * ((N - 1 - M + 2 * (K - 1 + 1) : ℕ) : ℝ) ≤ 6 * S := by
      have hMK_le : ((M / K + 1 : ℕ) : ℝ) ≤ 2 * ((M : ℝ) / x) := by
        have h1 : ((M / K + 1 : ℕ) : ℝ) ≤ 2 * ((M / K : ℕ) : ℝ) := by
          exact_mod_cast (show M / K + 1 ≤ 2 * (M / K) by omega)
        have h2 : ((M / K : ℕ) : ℝ) ≤ (M : ℝ) / (K : ℝ) := by
          rw [le_div_iff₀ hK_pos]
          exact_mod_cast Nat.div_mul_le_self M K
        have h3 : (M : ℝ) / (K : ℝ) ≤ (M : ℝ) / x :=
          div_le_div_of_nonneg_left (by positivity) hx_pos hx_le_K
        linarith
      have hwid_le : ((N - 1 - M + 2 * (K - 1 + 1) : ℕ) : ℝ) ≤ 3 * (d : ℝ) := by
        exact_mod_cast (show N - 1 - M + 2 * (K - 1 + 1) ≤ 3 * d by omega)
      calc ((M / K + 1 : ℕ) : ℝ) * ((N - 1 - M + 2 * (K - 1 + 1) : ℕ) : ℝ)
          ≤ (2 * ((M : ℝ) / x)) * (3 * (d : ℝ)) :=
            mul_le_mul hMK_le hwid_le (by positivity) (by positivity)
        _ = 6 * (((M : ℝ) / x) * (d : ℝ)) := by ring
        _ = 6 * S := by rw [hterm1_id]
    -- Bound term 2 via Jensen's inequality: `N * ∑ logb 2 (ds i) ≤ S`
    have hlog_bound : (N : ℝ) * ∑ i : Fin t, Real.logb 2 (ds i : ℝ) ≤ S := by
      by_cases ht0 : t = 0
      · subst ht0; simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]; positivity
      · have ht1 : 1 ≤ t := by omega
        have hds_sum_r : ∑ i : Fin t, (ds i : ℝ) ≤ (d : ℝ) * (t : ℝ) := by
          have hsub_eq : ∑ i : Fin t, (ds i : ℝ) =
              ((∑ i : Fin t, (ds i - 2) : ℕ) : ℝ) + 2 * (t : ℝ) := by
            have hnat : ∑ i : Fin t, ds i = ∑ i : Fin t, (ds i - 2) + 2 * t := by
              have h1 : ∑ i : Fin t, ds i = ∑ i : Fin t, ((ds i - 2) + 2) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have := hds_ge2 i; omega
              rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                smul_eq_mul, mul_comm]
            exact_mod_cast hnat
          rw [hsub_eq]
          have h1 : ((∑ i : Fin t, (ds i - 2) : ℕ) : ℝ) ≤ (d - 2 : ℝ) := by
            have hnat : ∑ i : Fin t, (ds i - 2) ≤ d - 2 := by omega
            have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
              rw [Nat.cast_sub hd2, Nat.cast_ofNat]
            rw [← hcast]
            exact_mod_cast hnat
          have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have hd_sub_nonneg : (0 : ℝ) ≤ (d : ℝ) - 2 := by
            have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            linarith
          nlinarith
        have hj := sum_logb_le_mul_logb_avg ht1 ds hds_ge2 hds_sum_r
        have hdiv_eq : (d : ℝ) * (t : ℝ) / (t : ℝ) = (d : ℝ) :=
          mul_div_cancel_right₀ (d : ℝ) (by positivity)
        rw [hdiv_eq] at hj
        have ht_le_x : (t : ℝ) ≤ x :=
          le_trans (by exact_mod_cast ht_le : (t : ℝ) ≤ ((K - 1 : ℕ) : ℝ)) hKm1_le_x
        calc (N : ℝ) * ∑ i : Fin t, Real.logb 2 (ds i : ℝ)
            ≤ (N : ℝ) * ((t : ℝ) * Real.logb 2 (d : ℝ)) :=
              mul_le_mul_of_nonneg_left hj (by positivity)
          _ ≤ (N : ℝ) * (x * Real.logb 2 (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_le_x (by positivity))
                (by positivity)
          _ = (N : ℝ) * x * Real.logb 2 (d : ℝ) := by ring
          _ = S := hterm2_id
    refine ⟨?_, by have := hspec.2.1; omega⟩
    have htotal : 801 * (6 * S + S) ≤ 5620 * S := by
      linarith [Real.sqrt_nonneg ((N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ))]
    linarith only [hsteps, hlin_bound, hlog_bound, htotal]
  · -- Small regime: $M(N - M) \le 4 N \log_2(N - M)$
    unfold LargeRegime at hL
    push Not at hL
    have hpbf := pbf_spec G (by omega : 1 ≤ M) (by omega : 1 + M < N) le_rfl
    obtain ⟨pRes, hpRes_eq⟩ : ∃ a, (pbf G M N).ret = a := ⟨_, rfl⟩
    dsimp only at hpbf
    simp only [hpRes_eq] at hpbf
    have hf_sz : pRes.1.size = d := by have := hpbf.1.1; omega
    have hfBar_sz : pRes.2.size = d - 1 := by have := hpbf.2.1.1; omega
    have hst : (do
          let (f, fBar) ← pbf G M N
          CostM.tickBoth 1 (f.size + fBar.size)
          pure (shiftedGet fBar (1 + M + 1) N - shiftedGet f (1 + M) N)).time.steps =
        (pbf G M N).time.steps + 1 := by
      simp only [CostM.steps_bind, CostM.steps_tickBoth, CostM.steps_pure, hpRes_eq, Nat.add_zero]
    have hsp : (do
          let (f, fBar) ← pbf G M N
          CostM.tickBoth 1 (f.size + fBar.size)
          pure (shiftedGet fBar (1 + M + 1) N - shiftedGet f (1 + M) N)).time.space =
        max (pbf G M N).time.space (pRes.1.size + pRes.2.size) := by
      simp only [CostM.space_bind, CostM.space_tickBoth, CostM.space_pure, hpRes_eq, Nat.max_zero]
    constructor
    · rw [hst, Nat.cast_add, Nat.cast_one]
      have hMd_le : ((pbf G M N).time.steps : ℝ) + 1 ≤ 25 * ((M : ℝ) * (d : ℝ)) := by
        have h1 : (pbf G M N).time.steps ≤ 24 * M * d := by
          have := hpbf.2.2.2.1; rwa [show N - 1 + 1 - M = d by omega] at this
        have h2 : (pbf G M N).time.steps + 1 ≤ 25 * (M * d) := by
          have h1' : (pbf G M N).time.steps ≤ 24 * (M * d) := by linarith only [h1]
          have hpos : 1 ≤ M * d := by nlinarith
          linarith only [h1', hpos]
        exact_mod_cast h2
      have hMd_le_2S : (M : ℝ) * (d : ℝ) ≤ 2 * S := by
        have hL' : (M : ℝ) * (d : ℝ) ≤ 4 * (N : ℝ) * Real.logb 2 (d : ℝ) := hL
        have hsq : ((M : ℝ) * (d : ℝ)) ^ 2 ≤ (2 * S) ^ 2 := by
          rw [show (2 * S) ^ 2 = 4 * S ^ 2 by ring]
          dsimp only [S]
          rw [Real.sq_sqrt (by positivity)]
          calc ((M : ℝ) * (d : ℝ)) ^ 2 = ((M : ℝ) * (d : ℝ)) * ((M : ℝ) * (d : ℝ)) := by ring
            _ ≤ ((M : ℝ) * (d : ℝ)) * (4 * (N : ℝ) * Real.logb 2 (d : ℝ)) :=
                mul_le_mul_of_nonneg_left hL' (by positivity)
            _ = 4 * ((N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ)) := by ring
        nlinarith [Real.sqrt_nonneg ((N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ))]
      have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
      linarith
    · rw [hsp]
      have h1 := hpbf.2.2.2.2
      simp only [max_le_iff]; omega

/-! ### Full Contract-and-Conquer Shortest $M$-Link Path Algorithm -/

/-- Full **Contract-and-Conquer (C&C)** algorithm (Sections 4 & 6): computes
$\lambda \in \Lambda_1(M, N)$ via `contractAndConquerLambda`, then reconstructs a shortest
$M$-link $1$-$N$ path in $\mathcal{P}_1^*(M, N)$ in linear time and space via
`reconstructPathCostM`. -/
noncomputable def contractAndConquer {N : ℕ} (G : MongeDAG 1 N) (M : ℕ)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) : CostM (DAGPath 1 N M) := by
  have h1 : 1 ≤ M := by omega
  have h2 : M ≤ N - 1 := by omega
  have h3 : M < N - 1 := by omega
  exact do
    let lam ← contractAndConquerLambda G M
    let _ := Classical.propDecidable
    if hlam : lam ∈ G.lambdaInterval M N then
      reconstructPathCostM G h1 h2 lam hlam
    else
      reconstructPathCostM G h1 h2 (G.deltaReal M N)
        (G.deltaReal_mem_lambdaInterval G.hsN le_rfl h1 h3).1

/-- Correctness of `contractAndConquer`: returns a genuine shortest $M$-link $1$-$N$ path
$P \in \mathcal{P}_1^*(M, N)$. -/
theorem contractAndConquer_mem_shortestLinkPaths {N M : ℕ} (G : MongeDAG 1 N)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) :
    (contractAndConquer G M hM₁ hM₂).ret ∈ G.shortestLinkPaths M N := by
  have hmem := contractAndConquerLambda_mem G hM₁ hM₂
  have hrec := reconstructPathCostM_spec G (by omega : 1 ≤ M) (by omega : M ≤ N - 1)
    (contractAndConquerLambda G M).ret hmem
  simpa [contractAndConquer, TimeM.ret_bind, hmem] using hrec.1

/-- **Theorem 6.1 (main.tex:1409–1412)** for the full shortest $M$-link path algorithm
`contractAndConquer`: runs in $O(\sqrt{N M (N - M) \log_2(N - M)})$ time (`C_time = 6000`) and
$O(N)$ space (`C_space = 46`). -/
theorem contractAndConquer_complexity {N M : ℕ} (G : MongeDAG 1 N)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) :
    ((contractAndConquer G M hM₁ hM₂).time.steps : ℝ) ≤
      6000 * Real.sqrt ((N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) *
        Real.logb 2 ((N - M : ℕ) : ℝ)) ∧
    (contractAndConquer G M hM₁ hM₂).time.space ≤ 46 * N := by
  have hmem := contractAndConquerLambda_mem G hM₁ hM₂
  have hcc := contractAndConquerLambda_complexity G hM₁ hM₂
  have hrec := reconstructPathCostM_spec G (by omega : 1 ≤ M) (by omega : M ≤ N - 1)
    (contractAndConquerLambda G M).ret hmem
  have hst : (contractAndConquer G M hM₁ hM₂).time.steps =
      (contractAndConquerLambda G M).time.steps +
        (reconstructPathCostM G (by omega) (by omega)
          (contractAndConquerLambda G M).ret hmem).time.steps := by
    simp only [contractAndConquer, CostM.steps_bind, hmem, dite_true]
  have hsp : (contractAndConquer G M hM₁ hM₂).time.space =
      max (contractAndConquerLambda G M).time.space
        (reconstructPathCostM G (by omega) (by omega)
          (contractAndConquerLambda G M).ret hmem).time.space := by
    simp only [contractAndConquer, CostM.space_bind, hmem, dite_true]
  set d := N - M
  have hN4 : 4 ≤ N := by omega
  have hd2 : 2 ≤ d := by omega
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (d : ℝ) := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd2)
  set S := Real.sqrt ((N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ))
  have hN_le_S : (N : ℝ) ≤ S := by
    have hsq : (N : ℝ) ^ 2 ≤ S ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hMd_sum : M + d = N := by omega
      have hMd_ge_N : (N : ℝ) ≤ (M : ℝ) * (d : ℝ) := by
        have hnat : N ≤ M * d := by nlinarith
        exact_mod_cast hnat
      calc (N : ℝ) ^ 2 = (N : ℝ) * (N : ℝ) := by ring
        _ ≤ (N : ℝ) * ((M : ℝ) * (d : ℝ)) := mul_le_mul_of_nonneg_left hMd_ge_N (by positivity)
        _ = (N : ℝ) * (M : ℝ) * (d : ℝ) * 1 := by ring
        _ ≤ (N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ) :=
            mul_le_mul_of_nonneg_left hlog_ge1 (by positivity)
    nlinarith [Real.sqrt_nonneg ((N : ℝ) * (M : ℝ) * (d : ℝ) * Real.logb 2 (d : ℝ))]
  constructor
  · rw [hst, Nat.cast_add]
    have hrec_st : ((reconstructPathCostM G (by omega) (by omega)
        (contractAndConquerLambda G M).ret hmem).time.steps : ℝ) ≤ 380 * (N : ℝ) := by
      have h1 : (reconstructPathCostM G (by omega) (by omega)
          (contractAndConquerLambda G M).ret hmem).time.steps ≤ 380 * N := by
        have := hrec.2.1; omega
      exact_mod_cast h1
    linarith only [hcc.1, hrec_st, hN_le_S]
  · rw [hsp]
    have h1 := hcc.2
    have h2 := hrec.2.2
    simp only [max_le_iff]; omega

/-! ### Asymptotic `Cslib.CostIsBigO` & Polylogarithmic Regime Corollaries -/

/-- Bundled valid input instance for the shortest $M$-link path problem on a Monge DAG
($2 \le M \le N - 2$). -/
structure MongeInstance where
  /-- Number of vertices $N$. -/
  N : ℕ
  /-- Target number of links $M$. -/
  M : ℕ
  /-- Lower bound $2 \le M$. -/
  hM₁ : 2 ≤ M
  /-- Upper bound $M \le N - 2$. -/
  hM₂ : M ≤ N - 2
  /-- Monge DAG $G$ on $[1 : N]$. -/
  G : MongeDAG 1 N

/-- Target asymptotic time-complexity function
$T(N, M) = \sqrt{N M (N - M) \log_2(N - M)}$. -/
noncomputable def ccTimeBound (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((p.1 : ℝ) * (p.2 : ℝ) * ((p.1 - p.2 : ℕ) : ℝ) *
    Real.logb 2 ((p.1 - p.2 : ℕ) : ℝ))

/-- **Theorem 6.1 (linear space, `Cslib.CostIsBigO` form)**: `contractAndConquer` has $O(N)$
working space complexity across all Monge DAG instances. -/
theorem contractAndConquer_space_isBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun inst : MongeInstance ↦ inst.N)
      (fun inst : MongeInstance ↦
        (contractAndConquer inst.G inst.M inst.hM₁ inst.hM₂).time.space) := by
  refine Cslib.CostIsBigO.of_le_add_mul 0 46 fun inst ↦ ?_
  simpa using (contractAndConquer_complexity inst.G inst.hM₁ inst.hM₂).2

/-- **Theorem 6.1 (asymptotic time, `Asymptotics.IsBigO` form)**: the step count of
`contractAndConquer` is $O(\sqrt{N M (N - M) \log_2(N - M)})$ uniformly over all instances
`MongeInstance`. -/
theorem contractAndConquer_time_isBigO :
    Asymptotics.IsBigO (⊤ : Filter MongeInstance)
      (fun inst : MongeInstance ↦
        ((contractAndConquer inst.G inst.M inst.hM₁ inst.hM₂).time.steps : ℝ))
      (fun inst : MongeInstance ↦ ccTimeBound (inst.N, inst.M)) := by
  refine Asymptotics.IsBigO.of_bound 6000 ?_
  rw [Filter.eventually_top]
  intro inst
  have h := (contractAndConquer_complexity inst.G inst.hM₁ inst.hM₂).1
  unfold ccTimeBound
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact h

/-- **Polylogarithmic low-$M$ regime (Abstract, Sections 1 & 7, lines 172–176 & 1511–1514)**:
whenever $M \le C_0 (\log_2 N)^d$, `contractAndConquer` runs in time
$O(N (\log_2 N)^{(d + 1) / 2})$. -/
theorem contractAndConquer_polylog_low {N M : ℕ} (G : MongeDAG 1 N)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) {C₀ d : ℝ} (hC₀ : 0 ≤ C₀)
    (hM_poly : (M : ℝ) ≤ C₀ * (Real.logb 2 (N : ℝ)) ^ d) :
    ((contractAndConquer G M hM₁ hM₂).time.steps : ℝ) ≤
      6000 * Real.sqrt C₀ * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ ((d + 1) / 2) := by
  have h := (contractAndConquer_complexity G hM₁ hM₂).1
  have hN4 : 4 ≤ N := by omega
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - M by omega)
  have hNM_le_N : ((N - M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N M
  have hlog_le : Real.logb 2 ((N - M : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hNM_pos hNM_le_N
  have hlog_nm_nonneg : 0 ≤ Real.logb 2 ((N - M : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N - M by omega))
  have hrad_le : (N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ) ≤
      C₀ * (N : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ (d + 1) := by
    have h1 : (M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ) ≤
        (C₀ * (Real.logb 2 (N : ℝ)) ^ d) * (N : ℝ) * Real.logb 2 (N : ℝ) := by
      have ha : (M : ℝ) * ((N - M : ℕ) : ℝ) ≤ (C₀ * (Real.logb 2 (N : ℝ)) ^ d) * (N : ℝ) :=
        mul_le_mul hM_poly hNM_le_N (by positivity) (by positivity)
      exact mul_le_mul ha hlog_le hlog_nm_nonneg (by positivity)
    have h2 : (N : ℝ) * ((M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ)) ≤
        (N : ℝ) * ((C₀ * (Real.logb 2 (N : ℝ)) ^ d) * (N : ℝ) * Real.logb 2 (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Real.rpow_add hlogN_pos, Real.rpow_one]
    linarith
  have hsqrt_le : Real.sqrt ((N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) *
      Real.logb 2 ((N - M : ℕ) : ℝ)) ≤
      Real.sqrt C₀ * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ ((d + 1) / 2) := by
    calc Real.sqrt ((N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ))
        ≤ Real.sqrt (C₀ * (N : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ (d + 1)) :=
          Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt C₀ * Real.sqrt ((N : ℝ) ^ 2) *
            Real.sqrt ((Real.logb 2 (N : ℝ)) ^ (d + 1)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₀]
      _ = Real.sqrt C₀ * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ ((d + 1) / 2) := by
          rw [Real.sqrt_sq (by positivity)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlogN_pos)]
          congr 1; ring
  nlinarith

/-- **Polylogarithmic high-$M$ regime (Abstract, Sections 1 & 7, lines 172–176 & 1511–1514)**:
whenever $N - M \le C_0 (\log_2 N)^d$, `contractAndConquer` runs in time
$O(N (\log_2 N)^{(d + 1) / 2})$. -/
theorem contractAndConquer_polylog_high {N M : ℕ} (G : MongeDAG 1 N)
    (hM₁ : 2 ≤ M) (hM₂ : M ≤ N - 2) {C₀ d : ℝ} (hC₀ : 0 ≤ C₀)
    (hNM_poly : ((N - M : ℕ) : ℝ) ≤ C₀ * (Real.logb 2 (N : ℝ)) ^ d) :
    ((contractAndConquer G M hM₁ hM₂).time.steps : ℝ) ≤
      6000 * Real.sqrt C₀ * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ ((d + 1) / 2) := by
  have h := (contractAndConquer_complexity G hM₁ hM₂).1
  have hN4 : 4 ≤ N := by omega
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < N by omega))
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show M ≤ N by omega)
  have hNM_pos : (0 : ℝ) < ((N - M : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - M by omega)
  have hNM_le_N : ((N - M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N M
  have hlog_le : Real.logb 2 ((N - M : ℕ) : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hNM_pos hNM_le_N
  have hlog_nm_nonneg : 0 ≤ Real.logb 2 ((N - M : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ N - M by omega))
  have hrad_le : (N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ) ≤
      C₀ * (N : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ (d + 1) := by
    have h1 : (M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ) ≤
        (N : ℝ) * (C₀ * (Real.logb 2 (N : ℝ)) ^ d) * Real.logb 2 (N : ℝ) := by
      have ha : (M : ℝ) * ((N - M : ℕ) : ℝ) ≤ (N : ℝ) * (C₀ * (Real.logb 2 (N : ℝ)) ^ d) :=
        mul_le_mul hM_le_N hNM_poly (by positivity) (by positivity)
      exact mul_le_mul ha hlog_le hlog_nm_nonneg (by positivity)
    have h2 : (N : ℝ) * ((M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ)) ≤
        (N : ℝ) * ((N : ℝ) * (C₀ * (Real.logb 2 (N : ℝ)) ^ d) * Real.logb 2 (N : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [Real.rpow_add hlogN_pos, Real.rpow_one]
    linarith
  have hsqrt_le : Real.sqrt ((N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) *
      Real.logb 2 ((N - M : ℕ) : ℝ)) ≤
      Real.sqrt C₀ * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ ((d + 1) / 2) := by
    calc Real.sqrt ((N : ℝ) * (M : ℝ) * ((N - M : ℕ) : ℝ) * Real.logb 2 ((N - M : ℕ) : ℝ))
        ≤ Real.sqrt (C₀ * (N : ℝ) ^ 2 * (Real.logb 2 (N : ℝ)) ^ (d + 1)) :=
          Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt C₀ * Real.sqrt ((N : ℝ) ^ 2) *
            Real.sqrt ((Real.logb 2 (N : ℝ)) ^ (d + 1)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC₀]
      _ = Real.sqrt C₀ * (N : ℝ) * (Real.logb 2 (N : ℝ)) ^ ((d + 1) / 2) := by
          rw [Real.sqrt_sq (by positivity)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hlogN_pos)]
          congr 1; ring
  nlinarith

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Canonical strictly Monge quadratic DAG on $[1 : N]$ with edge weights $c(i, j) = (j - i)^2$:
$c(i_1, j_1) + c(i_2, j_2) - c(i_1, j_2) - c(i_2, j_1) = -2 (i_2 - i_1)(j_2 - j_1) < 0$. -/
def quadMongeDAG (N : ℕ) (hN : 1 < N) : MongeDAG 1 N where
  hs := le_rfl
  hsN := hN
  c i j := ((j : ℝ) - (i : ℝ)) ^ 2
  monge := by
    intro i₁ i₂ j₁ j₂ _ h12 _ hj12 _
    have h1 : (i₁ : ℝ) < (i₂ : ℝ) := by exact_mod_cast h12
    have h2 : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hj12
    nlinarith

/-- Non-degenerate joint-hypothesis witness in the **large contract-and-conquer regime**:
for the quadratic Monge DAG on $N = 100$ vertices with $M = 50$ links, `LargeRegime 100 50` holds
(exercising iterative multi-stage probing and contraction), and `contractAndConquer` produces a
shortest $50$-link $1$-$100$ path within the Theorem 6.1 time and linear-space bounds. -/
theorem witness_largeRegime_100_50 :
    LargeRegime 100 50 ∧
    let G := quadMongeDAG 100 (by omega)
    let out := contractAndConquer G 50 (by omega) (by omega)
    out.ret ∈ G.shortestLinkPaths 50 100 ∧
    (out.time.steps : ℝ) ≤
      6000 * Real.sqrt ((100 : ℝ) * 50 * 50 * Real.logb 2 50) ∧
    out.time.space ≤ 46 * 100 := by
  have hL : LargeRegime 100 50 := by
    unfold LargeRegime
    have hlog_lt6 : Real.logb 2 (50 : ℝ) < 6 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
      norm_num
    have hsub : ((100 - 50 : ℕ) : ℝ) = 50 := by norm_num
    rw [hsub]
    norm_num
    linarith
  refine ⟨hL, ?_⟩
  let G := quadMongeDAG 100 (by omega)
  have hmem := contractAndConquer_mem_shortestLinkPaths G (M := 50) (by omega) (by omega)
  have hcomp := contractAndConquer_complexity G (M := 50) (by omega) (by omega)
  have hsub : ((100 - 50 : ℕ) : ℝ) = 50 := by norm_num
  dsimp only
  simp only [hsub, Nat.cast_ofNat] at hcomp
  exact ⟨hmem, hcomp.1, hcomp.2⟩

/-- Non-degenerate joint-hypothesis witness in the **small PBF regime**:
for the quadratic Monge DAG on $N = 10$ vertices with $M = 4$ links, `¬ LargeRegime 10 4` holds
(exercising the direct PBF branch), and `contractAndConquer` produces a shortest $4$-link $1$-$10$
path within the Theorem 6.1 bounds. -/
theorem witness_smallRegime_10_4 :
    ¬ LargeRegime 10 4 ∧
    let G := quadMongeDAG 10 (by omega)
    let out := contractAndConquer G 4 (by omega) (by omega)
    out.ret ∈ G.shortestLinkPaths 4 10 ∧
    (out.time.steps : ℝ) ≤
      6000 * Real.sqrt ((10 : ℝ) * 4 * 6 * Real.logb 2 6) ∧
    out.time.space ≤ 46 * 10 := by
  have hnotL : ¬ LargeRegime 10 4 := by
    unfold LargeRegime
    have hlog_gt2 : (2 : ℝ) < Real.logb 2 (6 : ℝ) := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      norm_num
    have hsub : ((10 - 4 : ℕ) : ℝ) = 6 := by norm_num
    rw [hsub]
    norm_num
    linarith
  refine ⟨hnotL, ?_⟩
  let G := quadMongeDAG 10 (by omega)
  have hmem := contractAndConquer_mem_shortestLinkPaths G (M := 4) (by omega) (by omega)
  have hcomp := contractAndConquer_complexity G (M := 4) (by omega) (by omega)
  have hsub : ((10 - 4 : ℕ) : ℝ) = 6 := by norm_num
  dsimp only
  simp only [hsub, Nat.cast_ofNat] at hcomp
  exact ⟨hmem, hcomp.1, hcomp.2⟩

end

end Papers.arxiv_2408_00227
