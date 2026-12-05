module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihyun Kang, Michael Missethan, Dominik
   Schmid, "Bootstrap Percolation on the High-Dimensional Hamming Graph", arXiv:2406.13341,
   https://arxiv.org/abs/2406.13341v1, DOI: https://doi.org/10.1137/24m1670937. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13341.LowerSumDom
public import Papers.arxiv_2406_13341.LowerReformulation

/-!
# Inductive Triple-Sum Domination and Internal-Spanning Probability Upper Bound

Formalizes the inductive lower-threshold estimates of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`) under
standard Lean axioms:

1. **`lem_triplesumdomination`**: dominates the quadruple
   sum over `admissibleQuadsFinset m m` for `15 ≤ m ≤ tCrit n` by the single peak term
   `(m, m - 2, 0, 2)` up to factor `(1 + k ^ (-(m - 11) / 2)) * (1 + 4 / n)`.
2. **`lem_probintspanupperbound`** (`\label{lem:probintspanupperbound}`, `eq:expectednumberSS`):
   inductive upper bound `phiProb k p m ≤ Phi n k (p : ℝ) m` for all `0 ≤ m ≤ tCrit n`.
3. **`fFunc_univ_eq_choose_mul`** (`eq:relation:ffuncG_and_ffuncH`): exact scaling relation
   between `fFunc` on the ambient Hamming graph `Finset.univ` and on any `t`-dimensional
   projection `H` at `l = t`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2406_13341

section Helpers

private lemma projDim_univ {n k : ℕ} (hk : 2 ≤ k) :
    projDim (Finset.univ : Finset (Fin n → Fin k)) = n := by
  have h : (Finset.univ : Finset (Fin n → Fin k)) =
      projSubcube Finset.univ (fun _ ↦ ⟨0, by omega⟩) := by
    ext x; simp
  rw [h, projDim_projSubcube hk, Finset.card_univ, Fintype.card_fin]

private lemma fFunc_nonneg {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (H : Finset (Fin n → Fin k)) (t l i j d : ℕ) : 0 ≤ fFunc n k p H t l i j d := by
  rw [fFunc_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Phi_pos hn hk hp0 i).le)
    (Phi_pos hn hk hp0 j).le

private lemma fFunc_eq_zero_of_not_admissible {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    (p : ℝ) (hnot : ¬ admissibleIndices m t l i j d) :
    fFunc n k p H t l i j d = 0 := by
  rw [fFunc_def, lem_U_count hk hH hdim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
  ring

private lemma tCrit_le_two_sqrt {n : ℕ} : (tCrit n : ℝ) ≤ 2 * Real.sqrt n := by
  rw [tCrit_def]
  exact ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le _ 2)).trans (Nat.floor_le (by positivity))

private lemma tCrit_le_self {n : ℕ} (hn : 100000 ≤ n) : tCrit n ≤ n := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
  have hsq : (2 * Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn0]
    nlinarith
  have h2sqrt : 2 * Real.sqrt n ≤ (n : ℝ) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hn0] at h
  exact_mod_cast tCrit_le_two_sqrt.trans h2sqrt

private lemma two_mul_six_succ_sq_le_two_pow {r : ℕ} (hr : 52 ≤ r) :
    2 * (6 * (r + 1)) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hsq : 2 * (6 * (r + 1 + 1)) ^ 2 ≤ 2 * (2 * (6 * (r + 1)) ^ 2) := by nlinarith
    calc 2 * (6 * (r + 1 + 1)) ^ 2
        ≤ 2 * (2 * (6 * (r + 1)) ^ 2) := hsq
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (r + 1) := by ring

private lemma one_add_rpow_mul_one_add_three_div_le {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) :
    (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) * (1 + 3 / (n : ℝ)) ≤ 1 + 4 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hsqrt316 : (316 : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    exact_mod_cast (by omega : 316 ^ 2 ≤ n)
  let r := Nat.floor (Real.sqrt n / 6)
  have hr52 : 52 ≤ r := Nat.le_floor (by linarith)
  have hr_le : (r : ℝ) ≤ Real.sqrt n / 6 := Nat.floor_le (by positivity)
  have hsqrt_lt : Real.sqrt n < 6 * ((r : ℝ) + 1) := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt n / 6)
    dsimp only [r]
    linarith
  have hn_le_r : 2 * (n : ℝ) ≤ (2 : ℝ) ^ (r : ℝ) := by
    have hsq : (n : ℝ) ≤ (6 * ((r : ℝ) + 1)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg n) hsqrt_lt.le 2
      rwa [Real.sq_sqrt hn0.le] at h1
    have hnat : (2 * (6 * (r + 1)) ^ 2 : ℝ) ≤ (2 : ℝ) ^ (r : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast two_mul_six_succ_sq_le_two_pow hr52
    linarith
  have h2n_le_k : 2 * (n : ℝ) ≤ (k : ℝ) ^ (Real.sqrt n / 6) :=
    hn_le_r.trans ((Real.rpow_le_rpow (by norm_num) hk2 (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hr_le))
  have hx_le : (k : ℝ) ^ (-Real.sqrt n / 6) ≤ 1 / (2 * (n : ℝ)) := by
    rw [show -Real.sqrt n / 6 = -(Real.sqrt n / 6) by ring, Real.rpow_neg hk0.le, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) h2n_le_k
  have hx_nn : 0 ≤ (k : ℝ) ^ (-Real.sqrt n / 6) := by positivity
  have hn3 : 3 / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn0]
    exact_mod_cast (by omega : 3 ≤ n)
  calc (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) * (1 + 3 / (n : ℝ))
      = 1 + 3 / (n : ℝ) + (k : ℝ) ^ (-Real.sqrt n / 6) * (1 + 3 / (n : ℝ)) := by ring
    _ ≤ 1 + 3 / (n : ℝ) + (1 / (2 * (n : ℝ))) * 2 := by nlinarith
    _ = 1 + 4 / (n : ℝ) := by field_simp [hn0.ne']; ring

private lemma fFunc_peak_eq {n k m : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    (hm15 : 15 ≤ m) :
    fFunc n k p H m m (m - 2) 0 2 =
      cSeq n k (m - 2) * (p ^ ((m : ℝ) / 2 + 1) * (m.factorial : ℝ) *
        (2 : ℝ) ^ (-(m : ℝ) / 2) * ((k : ℝ) - 1) ^ m *
        (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm2 : 2 ≤ m := by omega
  have hadm : admissibleIndices m m m (m - 2) 0 2 :=
    admissibleIndices_iff.mpr
      ⟨le_rfl, le_min (by omega) le_rfl, Nat.zero_le _, by omega, by omega, by simp⟩
  have hU := lem_U_count (n := n) (k := k) (m := m) (t := m) (l := m) (i := m - 2) (j := 0)
    (d := 2) hk hH hdim
  rw [ite_eq_left_iff.mpr fun h ↦ (h hadm).elim,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    Nat.choose_self, show m - (m - 2) = 2 by omega, Nat.choose_self,
    show m - 2 + 0 + 2 - m = 0 by omega, Nat.choose_zero_right,
    show m + m - (m - 2) - 0 - 2 = m by omega] at hU
  simp only [Nat.cast_one, mul_one, one_mul] at hU
  have hfact : (Nat.choose m (m - 2) : ℝ) * ((m - 2).factorial : ℝ) = (m.factorial : ℝ) / 2 := by
    have hR : ((m.choose (m - 2) * 2 * (m - 2).factorial : ℕ) : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.choose_symm hm2, ← Nat.factorial_two]
        exact Nat.choose_mul_factorial_mul_factorial hm2)
    push_cast at hR
    linarith
  have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub hm2]
    norm_num
  have htwo : (2 : ℝ) ^ (-((m - 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [hcast, show -((m : ℝ) - 2) / 2 = -(m : ℝ) / 2 + 1 by ring, Real.rpow_add two_pos,
      Real.rpow_one]
    ring
  have hp_pow : p ^ (((m - 2 : ℕ) : ℝ) / 2 + 1) * p = p ^ ((m : ℝ) / 2 + 1) := by
    rw [hcast, show ((m : ℝ) - 2) / 2 + 1 = ((m : ℝ) / 2 + 1) + (-1 : ℝ) by ring,
      Real.rpow_add hp0, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hp0.ne', mul_one]
  have hkm1 : ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 1) ^ (m - 2) = ((k : ℝ) - 1) ^ m := by
    rw [← pow_add, show 2 + (m - 2) = m by omega]
  have hk_pow : (k : ℝ) ^ m * (k : ℝ) ^ ((((m - 2 : ℕ) : ℝ) ^ 2 +
      2 * ((m - 2 : ℕ) : ℝ)) / 4) = (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4) := by
    rw [← Real.rpow_natCast (k : ℝ) m, ← Real.rpow_add hk0, hcast]
    congr 1
    ring
  rw [fFunc_def, hU, Phi_zero, Phi_def]
  calc (↑(m.choose (m - 2)) * ↑k ^ m * (↑k - 1) ^ 2) *
        (cSeq n k (m - 2) * p ^ ((↑(m - 2) : ℝ) / 2 + 1) * ↑(m - 2).factorial *
          (2 : ℝ) ^ (-(↑(m - 2) : ℝ) / 2) * (↑k - 1) ^ (m - 2) *
          ↑k ^ (((↑(m - 2) : ℝ) ^ 2 + 2 * ↑(m - 2)) / 4)) * p
      = cSeq n k (m - 2) * ((p ^ ((↑(m - 2) : ℝ) / 2 + 1) * p) *
          (↑(m.choose (m - 2)) * ↑(m - 2).factorial) * (2 : ℝ) ^ (-(↑(m - 2) : ℝ) / 2) *
          ((↑k - 1) ^ 2 * (↑k - 1) ^ (m - 2)) *
          (↑k ^ m * ↑k ^ (((↑(m - 2) : ℝ) ^ 2 + 2 * ↑(m - 2)) / 4))) := by ring
    _ = _ := by rw [hp_pow, hfact, htwo, hkm1, hk_pow]; ring

end Helpers

/-- **Triple-sum domination**: for `100000 ≤ n`, `2 ≤ k`,
`0 < p ≤ pLower n k`, and any `m`-dimensional projection `H` with `15 ≤ m ≤ tCrit n`, the sum of
`fFunc` over `admissibleQuadsFinset m m` is dominated by the peak `(m, m - 2, 0, 2)` term. -/
theorem lem_triplesumdomination {n k m : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    (hm15 : 15 ≤ m) (hm_crit : m ≤ tCrit n) :
    ∑ q ∈ admissibleQuadsFinset m m,
        fFunc n k p H m q.1 q.2.1 q.2.2.1 q.2.2.2 ≤
      (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) *
        fFunc n k p H m m (m - 2) 0 2 := by
  have hn_pos : 0 < n := by omega
  have hm3sqrt : (m : ℝ) ≤ 3 * Real.sqrt n := by
    have hm_t : (m : ℝ) ≤ tCrit n := by exact_mod_cast hm_crit
    linarith [tCrit_le_two_sqrt (n := n), Real.sqrt_nonneg n]
  let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
    (Finset.Icc m m) ×ˢ (Finset.range m) ×ˢ (Finset.range m) ×ˢ ({0, 1, 2} : Finset ℕ)
  have hsum_eq : ∑ q ∈ admissibleQuadsFinset m m, fFunc n k p H m q.1 q.2.1 q.2.2.1 q.2.2.2 =
      ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (i + 1),
        fFunc n k p H m m i j d := by
    have hadm_sub : admissibleQuadsFinset m m ⊆ B := by
      rw [admissibleQuadsFinset_def]
      exact Finset.filter_subset _ _
    have hB_eq : ∑ q ∈ admissibleQuadsFinset m m, fFunc n k p H m q.1 q.2.1 q.2.2.1 q.2.2.2 =
        ∑ q ∈ B, fFunc n k p H m q.1 q.2.1 q.2.2.1 q.2.2.2 :=
      Finset.sum_subset hadm_sub fun q _ hq_not ↦
        fFunc_eq_zero_of_not_admissible hk hH hdim p (by rwa [← mem_admissibleQuadsFinset])
    rw [hB_eq]
    dsimp only [B]
    rw [Finset.sum_product, Finset.Icc_self, Finset.sum_singleton]
    simp_rw [Finset.sum_product]
    have hswap1 :
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, ∑ d ∈ ({0, 1, 2} : Finset ℕ),
            fFunc n k p H m m i j d =
          ∑ i ∈ Finset.range m, ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ j ∈ Finset.range m,
            fFunc n k p H m m i j d :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn ↦ ?_).symm
    rw [Finset.mem_range] at hj hjn
    exact fFunc_eq_zero_of_not_admissible hk hH hdim p fun h ↦ by
      have := ((admissibleIndices_iff).mp h).2.2.1
      omega
  have hj_bound : ∀ d ∈ ({0, 1, 2} : Finset ℕ), ∀ i ∈ Finset.range m,
      ∑ j ∈ Finset.range (i + 1), fFunc n k p H m m i j d ≤
        fFunc n k p H m m i (m - i - d) d * (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) := by
    intro d _ i _
    by_cases hadm : ∃ j₀, admissibleIndices m m m i j₀ d
    · exact lem_sumdom_j hn hk hp0 hp hH hdim hm_crit hm3sqrt hadm
    · have hzero : ∑ j ∈ Finset.range (i + 1), fFunc n k p H m m i j d = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          fFunc_eq_zero_of_not_admissible hk hH hdim p fun h ↦ hadm ⟨j, h⟩
      rw [hzero]
      exact mul_nonneg (fFunc_nonneg hn_pos hk hp0 H m m i (m - i - d) d) (by positivity)
  have hstep_j : ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (i + 1),
        fFunc n k p H m m i j d ≤
      (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
        ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range m,
          fFunc n k p H m m i (m - i - d) d := by
    have h1 := Finset.sum_le_sum fun d hd ↦
      Finset.sum_le_sum fun i hi ↦ hj_bound d hd i hi
    simp_rw [← Finset.sum_mul] at h1
    rwa [mul_comm] at h1
  have hstep_i : ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range m,
        fFunc n k p H m m i (m - i - d) d ≤
      (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
        ∑ d ∈ ({0, 1, 2} : Finset ℕ),
          fFunc n k p H m m (m - 1 - if d = 2 then 1 else 0)
            (1 + (if d = 2 then 1 else 0) - d) d := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d hd ↦ lem_sumdom_i_part_b hn hk hp0 hH hdim hm15 hd
  have hstep_d : ∑ d ∈ ({0, 1, 2} : Finset ℕ),
        fFunc n k p H m m (m - 1 - if d = 2 then 1 else 0)
          (1 + (if d = 2 then 1 else 0) - d) d ≤
      (1 + 3 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 :=
    lem_sumdom_d_part_b hn hk hp0 hp hH hdim hm15 hm_crit
  have hcomb : (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
      ((1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
        ((1 + 3 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2)) ≤
      (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) *
        fFunc n k p H m m (m - 2) 0 2 := by
    have hnum := one_add_rpow_mul_one_add_three_div_le hn hk
    have hnn : 0 ≤ (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
        fFunc n k p H m m (m - 2) 0 2 :=
      mul_nonneg (by positivity) (fFunc_nonneg hn_pos hk hp0 H m m (m - 2) 0 2)
    calc (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
          ((1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
            ((1 + 3 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2))
        = ((1 + (k : ℝ) ^ (-Real.sqrt n / 6)) * (1 + 3 / (n : ℝ))) *
            ((1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * fFunc n k p H m m (m - 2) 0 2) := by ring
      _ ≤ (1 + 4 / (n : ℝ)) *
            ((1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * fFunc n k p H m m (m - 2) 0 2) :=
          mul_le_mul_of_nonneg_right hnum hnn
      _ = _ := by ring
  rw [hsum_eq]
  exact hstep_j.trans ((mul_le_mul_of_nonneg_left
    (hstep_i.trans (mul_le_mul_of_nonneg_left hstep_d (by positivity)))
    (by positivity)).trans hcomb)

/-- **Internal-spanning probability upper bound (`\label{lem:probintspanupperbound}`,
`eq:expectednumberSS`)**: for `100000 ≤ n`, `2 ≤ k`, `0 < p ≤ pLower n k`, and all
`0 ≤ m ≤ tCrit n`, `phiProb k p m ≤ Phi n k (p : ℝ) m`. -/
theorem lem_probintspanupperbound {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) ≤ pLower n k)
    {m : ℕ} (hm : m ≤ tCrit n) :
    phiProb k p m ≤ Phi n k (p : ℝ) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm14 : m ≤ 14
    · exact lem_probintspanupperbound_small hn hk hp0 hp hm14
    · have hm15 : 15 ≤ m := by omega
      have hmn : m ≤ n := hm.trans (tCrit_le_self hn)
      let free : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
      let H : Finset (Fin n → Fin k) := projSubcube free (fun _ ↦ ⟨0, by omega⟩)
      have hfree_eq : free = (Finset.univ : Finset (Fin m)).image (Fin.castLE hmn) := by
        ext i
        simp only [free, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      have hfree_card : free.card = m := by
        rw [hfree_eq, Finset.card_image_of_injective _ (Fin.castLE_injective hmn),
          Finset.card_univ, Fintype.card_fin]
      have hH : IsProjection n k H := isProjection_projSubcube free _
      have hdim : projDim H = m := (projDim_projSubcube hk free _).trans hfree_card
      have hstep1 : phiProb k p m ≤ ∑ q ∈ admissibleQuadsFinset m m,
          fFunc n k (p : ℝ) H m q.1 q.2.1 q.2.2.1 q.2.2.2 := by
        refine (lem_perc_unionbound_reformulation_proj hk p hH hdim (t := m)
          (by omega) le_rfl).trans (Finset.sum_le_sum fun q hq ↦ ?_)
        rw [mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
        rcases hq with ⟨_, _, hji, hit, _, _⟩
        rw [fFunc_def]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (ih q.2.1 hit (hit.le.trans hm)) (Nat.cast_nonneg _))
          (ih q.2.2.1 (hji.trans_lt hit) ((hji.trans_lt hit).le.trans hm))
          (phiProb_nonneg k p q.2.2.1)
          (mul_nonneg (Nat.cast_nonneg _) (Phi_pos (by omega) hk hp0 q.2.1).le)
      have hstep2 := hstep1.trans (lem_triplesumdomination hn hk hp0 hp hH hdim hm15 hm)
      let rest : ℝ := (p : ℝ) ^ ((m : ℝ) / 2 + 1) * (m.factorial : ℝ) *
        (2 : ℝ) ^ (-(m : ℝ) / 2) * ((k : ℝ) - 1) ^ m *
        (k : ℝ) ^ (((m : ℝ) ^ 2 + 2 * (m : ℝ)) / 4)
      have hrest_nn : 0 ≤ rest := by
        have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
          have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        dsimp only [rest]
        positivity
      have hpeak : fFunc n k (p : ℝ) H m m (m - 2) 0 2 = cSeq n k (m - 2) * rest :=
        fFunc_peak_eq hk hp0 hH hdim hm15
      have hc_mono : cSeq n k (m - 2) ≤ cSeq n k (m - 1) :=
        cSeq_mono_of_one_le (by omega) hk (by omega) (by omega)
      have hPhi_m : Phi n k (p : ℝ) m = cSeq n k m * rest := by
        rw [Phi_def]
        dsimp only [rest]
        ring
      have hstep3 : (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) *
          fFunc n k (p : ℝ) H m m (m - 2) 0 2 ≤ Phi n k (p : ℝ) m := by
        rw [hpeak, hPhi_m, cSeq_ge_fifteen n k hm15]
        calc (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) *
              (cSeq n k (m - 2) * rest)
            = cSeq n k (m - 2) * (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
                (1 + 4 / (n : ℝ)) * rest := by ring
          _ ≤ cSeq n k (m - 1) * (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
                (1 + 4 / (n : ℝ)) * rest :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hc_mono (by positivity)) (by positivity))
                hrest_nn
      exact hstep2.trans hstep3

/-- **Ambient-to-projection `fFunc` scaling relation (`eq:relation:ffuncG_and_ffuncH`)**:
for `2 ≤ k`, any `p : ℝ`, and any `t`-dimensional projection `H` with `t ≤ n`,
`fFunc n k p Finset.univ t t i j d` equals
`(n.choose t : ℝ) * (k : ℝ) ^ (n - t) * fFunc n k p H t t i j d`. -/
theorem fFunc_univ_eq_choose_mul {n k t i j d : ℕ} (hk : 2 ≤ k) (p : ℝ)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = t)
    (htn : t ≤ n) :
    fFunc n k p Finset.univ t t i j d =
      (Nat.choose n t : ℝ) * (k : ℝ) ^ (n - t) * fFunc n k p H t t i j d := by
  have hU_univ := lem_U_count hk (isProjection_univ n (by omega)) (projDim_univ (n := n) hk)
    (t := t) (l := t) (i := i) (j := j) (d := d)
  have hU_H := lem_U_count hk hH hdim (t := t) (l := t) (i := i) (j := j) (d := d)
  have hadm_iff : admissibleIndices n t t i j d ↔ admissibleIndices t t t i j d := by
    simp only [admissibleIndices_iff]
    constructor
    · rintro ⟨htl, hmin, hji, hit, hid, hd⟩
      exact ⟨htl, le_min (hmin.trans (min_le_left _ _)) le_rfl, hji, hit, hid, hd⟩
    · rintro ⟨htl, hmin, hji, hit, hid, hd⟩
      exact ⟨htl, le_min (hmin.trans (min_le_left _ _)) htn, hji, hit, hid, hd⟩
  have hU_eq : (U_count n k Finset.univ t t i j d : ℝ) =
      (Nat.choose n t : ℝ) * (k : ℝ) ^ (n - t) * (U_count n k H t t i j d : ℝ) := by
    rw [hU_univ, hU_H]
    by_cases hadm : admissibleIndices t t t i j d
    · have hadm_n : admissibleIndices n t t i j d := hadm_iff.mpr hadm
      rcases admissibleIndices_iff.mp hadm with ⟨_, _, hji, hit, _, hd⟩
      have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
      have hexp : n + t - i - j - d = (n - t) + (t + t - i - j - d) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ (h hadm_n).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hadm).elim,
        Nat.choose_self, Nat.cast_one, one_mul, hexp, pow_add]
      ring
    · have hadm_n : ¬ admissibleIndices n t t i j d := fun h ↦ hadm (hadm_iff.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hadm_n h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hadm h).elim]
      ring
  rw [fFunc_def, fFunc_def, hU_eq]
  ring

end Papers.arxiv_2406_13341
