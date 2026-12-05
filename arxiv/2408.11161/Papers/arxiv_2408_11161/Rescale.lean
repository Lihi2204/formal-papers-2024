module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, Judit Nagy-György, "On the
   Advice Complexity of Online Matching on the Line", arXiv:2408.11161,
   https://arxiv.org/abs/2408.11161, DOI: https://doi.org/10.46298/dmtcs.14125. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11161.Divide

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm `RESCALE` and Theorem 7 (`main.tex:257-273`)

Real-valued rescaling reduction Algorithm `RESCALE` and Theorem 7 (`main.tex:260-262`) from
Section 3 of Csaba and Nagy-György, *On the Advice Complexity of Online Matching on the Line*
(`arXiv:2408.11161`), using the repaired span bound `N = ⌈s'_n - s'_1⌉₊ + 2` so that
`1 = s'_1 ≤ s'_n ≤ N - 1` holds unconditionally.

## Main definitions

- `Papers.arxiv_2408_11161.rescaleServer`, `rescaleReqInt`, `rescaleN`: affine rescaling of
  arbitrary real servers and requests into `[1, N - 1]` and `ℤ`.
- `Papers.arxiv_2408_11161.algorithmRescale`: Algorithm `RESCALE` as an `OnlineAdviceAlg`.

## Main results

- `Papers.arxiv_2408_11161.matchingCost_rescale_bounds`,
  `Papers.arxiv_2408_11161.optimalCost_rescale_le`: exact distortion bounds
  `n^3 * cost(I) - n ≤ cost(I') ≤ n^3 * cost(I) + n`.
- `Papers.arxiv_2408_11161.theorem_rescale_competitive_and_advice`: Theorem 7 (`main.tex:260-262`)
  with explicit additive term `(c ⌈n/k⌉ + 1) / n^2 + (k * b) / n^3` and advice bound
  `55 * k * (log₂ (max 1 (s_n - s_1)) + log₂ n)`.
- `Papers.arxiv_2408_11161.theorem_rescale_competitive_const_additive`: uniform constant additive
  error `C + 1 + b` under `∀ m, c m ≤ C * m^2` (`main.tex:272`).
- `Papers.arxiv_2408_11161.theorem_rescale_competitive_of_dvd`: exact `c (n / k)` form when
  `k ∣ n`.
-/

public section

namespace Papers.arxiv_2408_11161

/-! ### Rescaling transformation (`main.tex:258`) -/

/-- Rescaled server positions `s'_i = n^3 (s_i - s_0) + 1` (`main.tex:258`). -/
def rescaleServer {n : ℕ} (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  (n : ℝ) ^ 3 * (s i - s ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩) + 1

/-- Rescaled integer request `r'_i = ⌊n^3 (x - s_0)⌋ + 1` (`main.tex:258`). -/
noncomputable def rescaleReqInt (n : ℕ) (s0 x : ℝ) : ℤ :=
  ⌊(n : ℝ) ^ 3 * (x - s0)⌋ + 1

/-- Repaired span parameter `N = ⌈s'_n - s'_1⌉₊ + 2` (repairing `- 2` in `main.tex:258` so that
`s'_n ≤ N - 1` holds for all monotone `s`). -/
noncomputable def rescaleN {n : ℕ} (s : Fin n → ℝ) : ℕ :=
  if hn : 1 ≤ n then
    ⌈(n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)⌉₊ + 2
  else
    2

/-- Pointwise formula for `rescaleServer`. -/
theorem rescaleServer_apply {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    rescaleServer s i =
      (n : ℝ) ^ 3 * (s i - s ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩) + 1 := by
  rfl

/-- Explicit formula for `rescaleN` when `1 ≤ n`. -/
theorem rescaleN_of_pos {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ) :
    rescaleN s = ⌈(n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)⌉₊ + 2 := by
  unfold rescaleN
  rw [dite_eq_left hn]

/-- `2 ≤ rescaleN s`. -/
theorem two_le_rescaleN {n : ℕ} (s : Fin n → ℝ) : 2 ≤ rescaleN s := by
  unfold rescaleN
  split_ifs <;> omega

/-- `rescaleServer s` is monotone when `s` is monotone. -/
theorem rescaleServer_monotone {n : ℕ} {s : Fin n → ℝ} (hs : Monotone s) :
    Monotone (rescaleServer s) := by
  intro i j hij
  unfold rescaleServer
  have h1 : s i ≤ s j := hs hij
  have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  nlinarith

/-- First rescaled server sits at `1`. -/
theorem rescaleServer_zero {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ) :
    rescaleServer s ⟨0, by omega⟩ = 1 := by
  unfold rescaleServer
  ring

/-- Last rescaled server satisfies `s'_n ≤ rescaleN s - 1`. -/
theorem rescaleServer_last_le {n : ℕ} (hn : 1 ≤ n) (s : Fin n → ℝ) :
    rescaleServer s ⟨n - 1, by omega⟩ ≤ (rescaleN s : ℝ) - 1 := by
  unfold rescaleServer rescaleN
  rw [dite_eq_left hn]
  have hceil : (n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩) ≤
      (⌈(n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)⌉₊ : ℝ) :=
    Nat.le_ceil _
  push_cast
  linarith

/-! ### Cost distortion bounds (`main.tex:267-271`) -/

/-- Exact cost distortion between the original real instance `(s, r)` and the rescaled integer
instance `(rescaleServer s, rescaleReqInt)`: for every permutation `π`,
`n^3 * cost(s, r, π) - n ≤ cost(s', r', π) ≤ n^3 * cost(s, r, π) + n`. -/
theorem matchingCost_rescale_bounds {n : ℕ} (hn : 1 ≤ n) (s r : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    let s' := rescaleServer s
    let r' : Fin n → ℝ := fun i ↦ (rescaleReqInt n (s ⟨0, by omega⟩) (r i) : ℝ)
    (n : ℝ) ^ 3 * matchingCost s r π - (n : ℝ) ≤ matchingCost s' r' π ∧
    matchingCost s' r' π ≤ (n : ℝ) ^ 3 * matchingCost s r π + (n : ℝ) := by
  intro s' r'
  have hpt : ∀ i : Fin n,
      (n : ℝ) ^ 3 * |r i - s (π i)| - 1 ≤ |r' i - s' (π i)| ∧
      |r' i - s' (π i)| ≤ (n : ℝ) ^ 3 * |r i - s (π i)| + 1 := by
    intro i
    let y : ℝ := (n : ℝ) ^ 3 * (r i - s ⟨0, by omega⟩)
    let z : ℝ := (n : ℝ) ^ 3 * (s (π i) - s ⟨0, by omega⟩)
    have hfl_le : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
    have hlt_fl : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
    have hdiff : r' i - s' (π i) = (⌊y⌋ : ℝ) - z := by
      dsimp only [r', s', rescaleReqInt, rescaleServer, y, z]
      push_cast
      ring
    have hyz : y - z = (n : ℝ) ^ 3 * (r i - s (π i)) := by
      dsimp only [y, z]; ring
    have habs_yz : |y - z| = (n : ℝ) ^ 3 * |r i - s (π i)| := by
      rw [hyz, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
    have herr : |(⌊y⌋ : ℝ) - z - (y - z)| ≤ 1 := by
      have h1 : (⌊y⌋ : ℝ) - z - (y - z) = (⌊y⌋ : ℝ) - y := by ring
      rw [h1, abs_le]
      constructor <;> linarith
    have htri1 : |y - z| - |(⌊y⌋ : ℝ) - z| ≤ |(⌊y⌋ : ℝ) - z - (y - z)| := by
      have h := abs_sub_abs_le_abs_sub (y - z) ((⌊y⌋ : ℝ) - z)
      rw [abs_sub_comm (y - z) ((⌊y⌋ : ℝ) - z)] at h
      exact h
    have htri2 : |(⌊y⌋ : ℝ) - z| - |y - z| ≤ |(⌊y⌋ : ℝ) - z - (y - z)| :=
      abs_sub_abs_le_abs_sub ((⌊y⌋ : ℝ) - z) (y - z)
    rw [hdiff]
    rw [habs_yz] at htri1 htri2
    exact ⟨by linarith, by linarith⟩
  rw [matchingCost_eq_sum, matchingCost_eq_sum]
  have hsum_lo :
      ∑ i : Fin n, ((n : ℝ) ^ 3 * |r i - s (π i)| - 1) ≤ ∑ i : Fin n, |r' i - s' (π i)| :=
    Finset.sum_le_sum fun i _ ↦ (hpt i).1
  have hsum_hi :
      ∑ i : Fin n, |r' i - s' (π i)| ≤ ∑ i : Fin n, ((n : ℝ) ^ 3 * |r i - s (π i)| + 1) :=
    Finset.sum_le_sum fun i _ ↦ (hpt i).2
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_lo
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_hi
  exact ⟨hsum_lo, hsum_hi⟩

/-- Optimal cost of the rescaled instance is at most `n^3 * optimalCost s r + n`. -/
theorem optimalCost_rescale_le {n : ℕ} (hn : 1 ≤ n) (s r : Fin n → ℝ) :
    optimalCost (rescaleServer s) (fun i ↦ (rescaleReqInt n (s ⟨0, by omega⟩) (r i) : ℝ)) ≤
      (n : ℝ) ^ 3 * optimalCost s r + (n : ℝ) := by
  obtain ⟨π, hπ⟩ := exists_optimalMatching s r
  have h1 := optimalCost_le (rescaleServer s)
    (fun i ↦ (rescaleReqInt n (s ⟨0, by omega⟩) (r i) : ℝ)) π
  have h2 := (matchingCost_rescale_bounds hn s r π).2
  rw [isOptimalMatching_iff_cost_eq.mp hπ] at h2
  exact le_trans h1 h2

/-! ### Online Algorithm `RESCALE` and Theorem 7 (`main.tex:257-273`) -/

/-- Algorithm `RESCALE` (`main.tex:258`) as an `OnlineAdviceAlg` delegating online to
`algorithmDivide A k (rescaleN s)` on the rescaled instance `(rescaleServer s, rescaleReqInt)`. -/
noncomputable def algorithmRescale (A : OnlineAlg) (k : ℕ) : OnlineAdviceAlg where
  step {n} i s reqPrefix pastBits curBits :=
    if hn : 1 ≤ n then
      (algorithmDivide A k (rescaleN s)).step i (rescaleServer s)
        (fun u ↦ (rescaleReqInt n (s ⟨0, by omega⟩) (reqPrefix u) : ℝ)) pastBits curBits
    else
      some i

/-- Upper bound on `log₂ (rescaleN s)` in terms of `log₂ (max 1 (s_n - s_1))` and `log₂ n`. -/
theorem realLogb_rescaleN_le {n : ℕ} (hn : 2 ≤ n) {s : Fin n → ℝ} (hs : Monotone s) :
    Real.logb 2 (rescaleN s : ℝ) ≤
      Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) + 4 * Real.logb 2 (n : ℝ) := by
  let D : ℝ := max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)
  have hD1 : (1 : ℝ) ≤ D := le_max_left _ _
  have hD_pos : (0 : ℝ) < D := by linarith
  have hspan_le : s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩ ≤ D := le_max_right _ _
  have hspan_nn : (0 : ℝ) ≤ s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩ := by
    have := hs (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from
      Fin.mk_le_mk.mpr (Nat.zero_le (n - 1)))
    linarith
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hN_le : (rescaleN s : ℝ) ≤ 2 * (n : ℝ) ^ 3 * D := by
    unfold rescaleN
    rw [dite_eq_left (show 1 ≤ n by omega)]
    push_cast
    have hceil : (⌈(n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)⌉₊ : ℝ) <
        (n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1 : (n : ℝ) ^ 3 * (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩) ≤ (n : ℝ) ^ 3 * D :=
      mul_le_mul_of_nonneg_left hspan_le (by positivity)
    have h8 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hp : (2 : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hnR 3
      linarith
    have h3 : (3 : ℝ) ≤ (n : ℝ) ^ 3 * D := by nlinarith
    linarith
  have hN_pos : (0 : ℝ) < (rescaleN s : ℝ) := by
    have := two_le_rescaleN s
    exact_mod_cast (by omega : 0 < rescaleN s)
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hN_pos hN_le
  have hlog_rhs : Real.logb 2 (2 * (n : ℝ) ^ 3 * D) =
      1 + 3 * Real.logb 2 (n : ℝ) + Real.logb 2 D := by
    rw [Real.logb_mul (by positivity) (ne_of_gt hD_pos),
      Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Real.logb_pow]
    push_cast
    ring
  have h1n : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := (natLog_le_realLogb hn).2
  linarith

/-- Theorem 7 (`main.tex:260-262`): on arbitrary real server positions `s` and real requests `r`,
Algorithm `RESCALE` achieves competitive ratio `c ⌈n/k⌉` up to additive error
`(c ⌈n/k⌉ + 1) / n^2 + (k * b_add) / n^3`, reading at most
`55 * k * (log₂ (max 1 (s_n - s_1)) + log₂ n)` bits of advice. -/
theorem theorem_rescale_competitive_and_advice
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {s : Fin n → ℝ} (hs : Monotone s) (r : Fin n → ℝ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmRescale A k).HasRun s r φ pos π ∧
      matchingCost s r π ≤
        c ((n + k - 1) / k) * optimalCost s r +
          (c ((n + k - 1) / k) + 1) / (n : ℝ) ^ 2 +
          ((k : ℝ) * b_add) / (n : ℝ) ^ 3 ∧
      (pos (Fin.last n) : ℝ) ≤
        55 * (k : ℝ) *
          (Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) + Real.logb 2 (n : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  let s' := rescaleServer s
  let rInt : Fin n → ℤ := fun i ↦ rescaleReqInt n (s ⟨0, by omega⟩) (r i)
  let r' : Fin n → ℝ := fun i ↦ (rInt i : ℝ)
  have hs' : Monotone s' := rescaleServer_monotone hs
  have hs'0 : 1 ≤ s' ⟨0, by omega⟩ := by
    dsimp only [s']
    rw [rescaleServer_zero hn1 s]
  have hs'N : s' ⟨n - 1, by omega⟩ ≤ (rescaleN s : ℝ) - 1 := rescaleServer_last_le hn1 s
  have hN2 : 2 ≤ rescaleN s := two_le_rescaleN s
  obtain ⟨φ, pos, π, hrun', hcost', hadv'⟩ :=
    theorem_divide_competitive_and_advice hcomp hc_mono hk hkn hN2 hs' hs'0 hs'N rInt
  -- Transfer HasRun directly to algorithmRescale
  have hrun : (algorithmRescale A k).HasRun s r φ pos π := by
    refine OnlineAdviceAlg.HasRun.mk hrun'.pos_zero hrun'.pos_step_le fun i ↦ ?_
    have hstep := hrun'.step_readsFrom i
    unfold algorithmRescale
    dsimp only
    simp only [dite_eq_left hn1]
    exact hstep
  -- Cost bound from distortion inequalities
  have hdist_lo := (matchingCost_rescale_bounds hn1 s r π).1
  have hopt_hi := optimalCost_rescale_le hn1 s r
  have hceil_pos : 1 ≤ (n + k - 1) / k := Nat.div_pos (by omega) (by omega)
  have hc_nn : (0 : ℝ) ≤ c ((n + k - 1) / k) :=
    le_trans (by norm_num) (hcomp.one_le_ratio hceil_pos)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn3_pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hscaled : (n : ℝ) ^ 3 * matchingCost s r π ≤
      (n : ℝ) ^ 3 * (c ((n + k - 1) / k) * optimalCost s r) +
        (c ((n + k - 1) / k) + 1) * (n : ℝ) + (k : ℝ) * b_add := by
    have hmul : c ((n + k - 1) / k) * optimalCost s' r' ≤
        c ((n + k - 1) / k) * ((n : ℝ) ^ 3 * optimalCost s r + (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hopt_hi hc_nn
    linarith
  have hcost : matchingCost s r π ≤
      c ((n + k - 1) / k) * optimalCost s r +
        (c ((n + k - 1) / k) + 1) / (n : ℝ) ^ 2 +
        ((k : ℝ) * b_add) / (n : ℝ) ^ 3 := by
    have hdiv := (le_div_iff₀' hn3_pos).mpr hscaled
    have hrhs : ((n : ℝ) ^ 3 * (c ((n + k - 1) / k) * optimalCost s r) +
          (c ((n + k - 1) / k) + 1) * (n : ℝ) + (k : ℝ) * b_add) / (n : ℝ) ^ 3 =
        c ((n + k - 1) / k) * optimalCost s r +
          (c ((n + k - 1) / k) + 1) / (n : ℝ) ^ 2 +
          ((k : ℝ) * b_add) / (n : ℝ) ^ 3 := by
      field_simp [ne_of_gt hn_pos]
    linarith
  -- Advice bound from divideAdviceBits_le_real_log and realLogb_rescaleN_le
  have hadv : (pos (Fin.last n) : ℝ) ≤
      55 * (k : ℝ) *
        (Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) + Real.logb 2 (n : ℝ)) := by
    have h1 : (pos (Fin.last n) : ℝ) ≤ (divideAdviceBits n k (rescaleN s) : ℝ) := by
      exact_mod_cast hadv'
    have h2 := divideAdviceBits_le_real_log (k := k) hn hN2
    have h3 := realLogb_rescaleN_le hn hs
    have hlogD_nn : (0 : ℝ) ≤ Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (le_max_left _ _)
    have hlogn_nn : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      le_trans (by norm_num) (natLog_le_realLogb hn).2
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc (pos (Fin.last n) : ℝ)
        ≤ 11 * (k : ℝ) * (Real.logb 2 (rescaleN s : ℝ) + Real.logb 2 (n : ℝ)) := le_trans h1 h2
      _ ≤ 11 * (k : ℝ) *
            (Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) +
              5 * Real.logb 2 (n : ℝ)) := by nlinarith
      _ ≤ 55 * (k : ℝ) *
            (Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) +
              Real.logb 2 (n : ℝ)) := by nlinarith
  exact ⟨φ, pos, π, hrun, hcost, hadv⟩

/-- Theorem 7 with uniform constant additive error (`main.tex:272`): whenever `c m ≤ C * m^2` for
all `m`, Algorithm `RESCALE` is `(c ⌈n/k⌉, C + 1 + b_add)`-competitive (constant additive error
independent of `n, k, s, r`). -/
theorem theorem_rescale_competitive_const_additive
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add C : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    (hC : 0 ≤ C) (hc_quad : ∀ m : ℕ, c m ≤ C * (m : ℝ) ^ 2)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {s : Fin n → ℝ} (hs : Monotone s) (r : Fin n → ℝ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmRescale A k).HasRun s r φ pos π ∧
      matchingCost s r π ≤
        c ((n + k - 1) / k) * optimalCost s r + (C + 1 + b_add) ∧
      (pos (Fin.last n) : ℝ) ≤
        55 * (k : ℝ) *
          (Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) + Real.logb 2 (n : ℝ)) := by
  obtain ⟨φ, pos, π, hrun, hcost, hadv⟩ :=
    theorem_rescale_competitive_and_advice hcomp hc_mono hn hk hkn hs r
  have hb_nn : 0 ≤ b_add := (OnlineAlg.isCompetitive_iff.mp hcomp).2.1
  have hceil_le : (n + k - 1) / k ≤ n := by
    have hmul : n + k - 1 < k * (n + 1) := by
      have hkn_le : n ≤ k * n := Nat.le_mul_of_pos_left n hk
      calc n + k - 1 < n + k := by omega
        _ ≤ k * n + k := by omega
        _ = k * (n + 1) := by ring
    have hlt : (n + k - 1) / k < n + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hmul)
    omega
  have hceil_leR : (((n + k - 1) / k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hceil_le
  have hceil_nn : (0 : ℝ) ≤ (((n + k - 1) / k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hterm1 : (c ((n + k - 1) / k) + 1) / (n : ℝ) ^ 2 ≤ C + 1 := by
    rw [div_le_iff₀ (by positivity)]
    have hc1 : c ((n + k - 1) / k) ≤ C * (((n + k - 1) / k : ℕ) : ℝ) ^ 2 :=
      hc_quad ((n + k - 1) / k)
    have hsq : (((n + k - 1) / k : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hc2 : c ((n + k - 1) / k) ≤ C * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hterm2 : ((k : ℝ) * b_add) / (n : ℝ) ^ 3 ≤ b_add := by
    rw [div_le_iff₀ (by positivity)]
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hn_le3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  exact ⟨φ, pos, π, hrun, by linarith, hadv⟩

/-- Exact `c (n / k)` form of Theorem 7 (`main.tex:260-262`) when `k ∣ n`. -/
theorem theorem_rescale_competitive_of_dvd
    {A : OnlineAlg} {c : ℕ → ℝ} {b_add C : ℝ}
    (hcomp : A.IsCompetitive c b_add) (hc_mono : Monotone c)
    (hC : 0 ≤ C) (hc_quad : ∀ m : ℕ, c m ≤ C * (m : ℝ) ^ 2)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) (hdvd : k ∣ n)
    {s : Fin n → ℝ} (hs : Monotone s) (r : Fin n → ℝ) :
    ∃ (φ : ℕ → Bool) (pos : Fin (n + 1) → ℕ) (π : Equiv.Perm (Fin n)),
      (algorithmRescale A k).HasRun s r φ pos π ∧
      matchingCost s r π ≤ c (n / k) * optimalCost s r + (C + 1 + b_add) ∧
      (pos (Fin.last n) : ℝ) ≤
        55 * (k : ℝ) *
          (Real.logb 2 (max 1 (s ⟨n - 1, by omega⟩ - s ⟨0, by omega⟩)) + Real.logb 2 (n : ℝ)) := by
  obtain ⟨φ, pos, π, hrun, hcost, hadv⟩ :=
    theorem_rescale_competitive_const_additive hcomp hc_mono hC hc_quad hn hk hkn hs r
  rw [ceil_div_eq_div_of_dvd hk hdvd] at hcost
  exact ⟨φ, pos, π, hrun, hcost, hadv⟩

end Papers.arxiv_2408_11161
