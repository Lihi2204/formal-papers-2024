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

public import Papers.arxiv_2406_13341.LowerInductive

/-!
# Lower Threshold Bound for Bootstrap Percolation on the Hamming Graph

Formalizes the proof of Theorem 1.1(a) from Sections 3 and 5 of
Kang, Missethan, and Schmid (*Bootstrap percolation on the high-dimensional Hamming graph*,
`arXiv:2406.13341v1`) under standard Lean axioms:

1. `largeQuadFinset`, `claim_expec_to_zero_largeterms_uniform`, and
   `claim_expec_to_zero_largeterms`.
2. `lem_sumdom_l` (`\label{lem:sumdom:l}`, `eq:sumdom:l`).
3. `smallQuadFinset` and `lem_triplesumdomination_part2`.
4. `claim_ffuncSmaller_Upboundcubeintspan`.
5. `lem_percolation_bottleneck_explicit` and `lem_percolation_bottleneck`.
6. `lem_expec_to_zero_smallterm_uniform` and `lem_expec_to_zero_smallterm`.
7. `errLower`, `percolatesProb_le_of_pLower`, and `thm_main_threshold_lower`
   (`\label{thm:main:threshold}` (a)).
-/

public section

open Finset Filter Function MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped BigOperators Topology

namespace Papers.arxiv_2406_13341

section Definitions

/-- Admissible quadruples `(ℓ, i, j, d)` with `3 * √n < ℓ` (`I_{G, t_*}^{(2)}`). -/
noncomputable def largeQuadFinset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (admissibleQuadsFinset n (tCrit n)).filter fun q ↦ (3 * Real.sqrt n : ℝ) < (q.1 : ℝ)

@[simp]
theorem mem_largeQuadFinset {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ largeQuadFinset n ↔
      q ∈ admissibleQuadsFinset n (tCrit n) ∧ (3 * Real.sqrt n : ℝ) < (q.1 : ℝ) := by
  change q ∈ (@Finset.filter _ (fun q ↦ (3 * Real.sqrt n : ℝ) < (q.1 : ℝ))
    (Classical.decPred _) (admissibleQuadsFinset n (tCrit n))) ↔ _
  rw [Finset.mem_filter]

theorem largeQuadFinset_def (n : ℕ)
    [DecidablePred fun q : ℕ × ℕ × ℕ × ℕ ↦ (3 * Real.sqrt n : ℝ) < (q.1 : ℝ)] :
    largeQuadFinset n =
      (admissibleQuadsFinset n (tCrit n)).filter fun q ↦ (3 * Real.sqrt n : ℝ) < (q.1 : ℝ) := by
  ext q
  simp only [mem_largeQuadFinset, Finset.mem_filter]

/-- Admissible quadruples `(ℓ, i, j, d)` with `ℓ ≤ 3 * √n` (`I_{G, t_*}^{(1)}`). -/
noncomputable def smallQuadFinset (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (admissibleQuadsFinset n (tCrit n)).filter fun q ↦ (q.1 : ℝ) ≤ 3 * Real.sqrt n

@[simp]
theorem mem_smallQuadFinset {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ smallQuadFinset n ↔
      q ∈ admissibleQuadsFinset n (tCrit n) ∧ (q.1 : ℝ) ≤ 3 * Real.sqrt n := by
  change q ∈ (@Finset.filter _ (fun q ↦ (q.1 : ℝ) ≤ 3 * Real.sqrt n)
    (Classical.decPred _) (admissibleQuadsFinset n (tCrit n))) ↔ _
  rw [Finset.mem_filter]

theorem smallQuadFinset_def (n : ℕ)
    [DecidablePred fun q : ℕ × ℕ × ℕ × ℕ ↦ (q.1 : ℝ) ≤ 3 * Real.sqrt n] :
    smallQuadFinset n =
      (admissibleQuadsFinset n (tCrit n)).filter fun q ↦ (q.1 : ℝ) ≤ 3 * Real.sqrt n := by
  ext q
  simp only [mem_smallQuadFinset, Finset.mem_filter]

/-- Explicit quantitative upper-bound function `errLower n` for `percolatesProb n k p` when
`p ≤ pLower n k`. -/
noncomputable def errLower (n : ℕ) : ℝ :=
  5000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) +
    3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12)

theorem errLower_def (n : ℕ) :
    errLower n =
      5000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) +
        3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12) := by
  unfold errLower
  rfl

end Definitions

section Helpers

private lemma projDim_univ {n k : ℕ} (hk : 2 ≤ k) :
    projDim (Finset.univ : Finset (Fin n → Fin k)) = n := by
  have h : (Finset.univ : Finset (Fin n → Fin k)) =
      projSubcube Finset.univ (fun _ ↦ ⟨0, by omega⟩) := by ext x; simp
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

private lemma fFunc_pos_of_admissible {n k m t l i j d : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) (hadm : admissibleIndices m t l i j d) :
    0 < fFunc n k p H t l i j d := by
  rcases admissibleIndices_iff.mp hadm with ⟨_, hl_min, hji, _, hidl, hd_mem⟩
  have hlm : l ≤ m := hl_min.trans (min_le_right _ _)
  have hl_span : l ≤ i + j + d := hl_min.trans (min_le_left _ _)
  have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hind : (0 : ℝ) < if i = j then (1 / 2 : ℝ) else 1 := by split_ifs <;> norm_num
  have hpi := Phi_pos hn hk hp0 i; have hpj := Phi_pos hn hk hp0 j
  have h1 := Nat.choose_pos hlm; have h2 := Nat.choose_pos (show i ≤ l by omega)
  have h3 := Nat.choose_pos (show d ≤ l - i by omega)
  have h4 := Nat.choose_pos (show i + j + d - l ≤ i by omega)
  rw [fFunc_def, lem_U_count hk hH hdim, ite_eq_left_iff.mpr fun h ↦ (h hadm).elim, mul_one]
  positivity

private lemma U_count_of_adm {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    (hadm : admissibleIndices m t l i j d) :
    (U_count n k H t l i j d : ℝ) =
      (m.choose l : ℝ) * (l.choose i : ℝ) * ((l - i).choose d : ℝ) *
        (i.choose (i + j + d - l) : ℝ) * (k : ℝ) ^ (m + l - i - j - d) *
        ((k : ℝ) - 1) ^ d * (if i = j then (1 / 2 : ℝ) else 1) := by
  rw [lem_U_count hk hH hdim, ite_eq_left_iff.mpr fun h ↦ (h hadm).elim, mul_one]

private lemma sqrt_ge_316 {n : ℕ} (hn : 100000 ≤ n) : (316 : ℝ) ≤ Real.sqrt n :=
  Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 99856 ≤ n))

private lemma sqrt_ge_2000 {n : ℕ} (hn : 4000000 ≤ n) : (2000 : ℝ) ≤ Real.sqrt n :=
  Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hn)

private lemma three_sqrt_le_cast {n : ℕ} (hn : 100000 ≤ n) : 3 * Real.sqrt n ≤ (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.sqrt_le_sqrt
    (by rw [mul_pow, Real.sq_sqrt hn0]; nlinarith : (3 * Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2)
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hn0] at h

private lemma tCrit_ge_630 {n : ℕ} (hn : 100000 ≤ n) : 630 ≤ tCrit n := by
  have hf : 632 ≤ Nat.floor (2 * Real.sqrt n) :=
    Nat.le_floor (by norm_num; linarith [sqrt_ge_316 hn])
  rw [tCrit_def]; omega

private lemma tCrit_le_two_sqrt {n : ℕ} : (tCrit n : ℝ) ≤ 2 * Real.sqrt n := by
  rw [tCrit_def]
  exact ((Nat.cast_le (α := ℝ)).mpr (Nat.sub_le _ 2)).trans (Nat.floor_le (by positivity))

private lemma tCrit_le_real {n : ℕ} (hn : 100000 ≤ n) :
    (tCrit n : ℝ) ≤ 2 * Real.sqrt n - 2 := by
  have hge := tCrit_ge_630 hn; rw [tCrit_def] at hge ⊢
  have hf := Nat.floor_le (by positivity : 0 ≤ 2 * Real.sqrt n)
  rw [Nat.cast_sub (by omega)]; norm_num; linarith

private lemma two_sqrt_sub_three_lt_tCrit {n : ℕ} (hn : 100000 ≤ n) :
    2 * Real.sqrt n - 3 < (tCrit n : ℝ) := by
  have hge := tCrit_ge_630 hn; rw [tCrit_def] at hge ⊢
  have hlt := Nat.lt_floor_add_one (2 * Real.sqrt n)
  rw [Nat.cast_sub (by omega)]; norm_num; linarith

private lemma tCrit_le_self {n : ℕ} (hn : 100000 ≤ n) : tCrit n ≤ n := by
  have h3 := three_sqrt_le_cast hn
  exact_mod_cast (tCrit_le_two_sqrt.trans (by linarith [Real.sqrt_nonneg n] :
    2 * Real.sqrt n ≤ (n : ℝ)))

private lemma cSeq_le_1000 {n k m : ℕ} (hn : 225 ≤ n) (hk : 2 ≤ k) (hm : m ≤ tCrit n) :
    cSeq n k m ≤ 1000 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · rw [cSeq_zero]; norm_num
  · exact lem_upperboundcubeintspanconst_le hn hk hm1 hm

private lemma choose_two_cast_mul_two {m : ℕ} (hm : 1 ≤ m) :
    ((m.choose 2 : ℕ) : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
  have hN : m.choose 2 * 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd]
  have hR : ((m.choose 2 * 2 : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by exact_mod_cast hN
  push_cast [Nat.cast_sub hm] at hR
  exact hR

private lemma nat_choose_succ_sub_mul {n d : ℕ} (hd : d ≤ n) :
    (n + 1 - d) * (n + 1).choose d = (n + 1) * n.choose d := by
  cases d with
  | zero => simp
  | succ k =>
    have h3 : (n - k) * n.choose k = (k + 1) * n.choose (k + 1) := by
      rw [Nat.mul_comm _ (n.choose k), ← Nat.choose_succ_right_eq n k, Nat.mul_comm]
    rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_succ_succ, Nat.mul_add, h3,
      ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]

private lemma sum_range_geom_half (m : ℕ) :
    ∀ h : ℕ → ℝ, (∀ r ≤ m, 0 ≤ h r) →
      (∀ r < m, h (r + 1) ≤ (1 / 2 : ℝ) * h r) →
      ∑ r ∈ Finset.range (m + 1), h r ≤ 2 * h 0 := by
  induction m with
  | zero => intro h hnn _; rw [Finset.sum_range_one]; linarith [hnn 0 le_rfl]
  | succ m ih =>
    intro h hnn hstep; rw [Finset.sum_range_succ', add_comm]
    have h1 := ih (fun r ↦ h (r + 1)) (fun r hr ↦ hnn (r + 1) (by omega))
      (fun r hr ↦ hstep (r + 1) (by omega))
    have h0 := hstep 0 (Nat.succ_pos m); linarith

private lemma sum_Icc_geom_half {A B : ℕ} (hAB : A ≤ B) (h : ℕ → ℝ)
    (hnn : ∀ l ∈ Finset.Icc A B, 0 ≤ h l)
    (hstep : ∀ l, A ≤ l → l < B → h (l + 1) ≤ (1 / 2 : ℝ) * h l) :
    ∑ l ∈ Finset.Icc A B, h l ≤ 2 * h A := by
  have hset : Finset.Icc A B = (Finset.range (B - A + 1)).image (fun r ↦ A + r) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨l - A, by omega, by omega⟩, fun ⟨r, hr, hEq⟩ ↦ by omega⟩
  rw [hset, Finset.sum_image (fun r₁ _ r₂ _ hEq ↦ by omega)]
  have h0 := sum_range_geom_half (B - A) (fun r ↦ h (A + r))
    (fun r hr ↦ hnn (A + r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (fun r hr ↦ by
      rw [show A + (r + 1) = (A + r) + 1 by omega]; exact hstep _ (by omega) (by omega))
  simpa using h0

end Helpers

section LargeTerms

private lemma eighty_succ_sq_le_two_pow {r : ℕ} (hr : 25 ≤ r) :
    (80 * (r + 1)) ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hsq : (80 * (r + 1 + 1)) ^ 2 ≤ 2 * (80 * (r + 1)) ^ 2 := by nlinarith
    exact hsq.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))

private lemma n_pow_five_l_mul_k_pow_le {n k l : ℕ} (hn : 4000000 ≤ n) (hk : 2 ≤ k)
    (hl : l ≤ 2 * tCrit n) :
    (n : ℝ) ^ (5 * l) * (k : ℝ) ^ (-(n : ℝ) / 2 + (l : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / 12) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt : 2000 ≤ Real.sqrt n := sqrt_ge_2000 hn
  have hl_4sqrt : (l : ℝ) ≤ 4 * Real.sqrt n := by
    have h1 : (l : ℝ) ≤ 2 * (tCrit n : ℝ) := by exact_mod_cast hl
    linarith [tCrit_le_two_sqrt (n := n)]
  have hl_n6 : (l : ℝ) ≤ (n : ℝ) / 6 := by
    have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0.le).symm
    nlinarith
  have hk_le : (k : ℝ) ^ (-(n : ℝ) / 2 + (l : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℝ) / 3) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hk2 (by linarith))
  let r : ℕ := Nat.floor (Real.sqrt n / 80)
  have hr25 : 25 ≤ r := Nat.le_floor (by linarith)
  have hsqrt_lt : Real.sqrt n < 80 * ((r : ℝ) + 1) := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt n / 80); dsimp only [r]; linarith
  have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt n / 80) := by
    have hsq : (n : ℝ) ≤ (80 * ((r : ℝ) + 1)) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg n) hsqrt_lt.le 2
      rwa [Real.sq_sqrt hn0.le] at h1
    have hnat : (80 * ((r : ℝ) + 1)) ^ 2 ≤ (2 : ℝ) ^ (r : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast eighty_succ_sq_le_two_pow hr25
    exact hsq.trans (hnat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Nat.floor_le (by positivity))))
  have hn_5l : (n : ℝ) ^ (5 * l) ≤ (2 : ℝ) ^ ((n : ℝ) / 4) := by
    calc (n : ℝ) ^ (5 * l)
        = (n : ℝ) ^ ((5 * l : ℕ) : ℝ) := (Real.rpow_natCast (n : ℝ) (5 * l)).symm
      _ ≤ (n : ℝ) ^ (20 * Real.sqrt n) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      _ ≤ ((2 : ℝ) ^ (Real.sqrt n / 80)) ^ (20 * Real.sqrt n) :=
          Real.rpow_le_rpow hn0.le hn_le_2 (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) / 4) := by
          rw [← Real.rpow_mul zero_le_two, show Real.sqrt n / 80 * (20 * Real.sqrt n) =
            (Real.sqrt n * Real.sqrt n) / 4 by ring, Real.mul_self_sqrt hn0.le]
  calc (n : ℝ) ^ (5 * l) * (k : ℝ) ^ (-(n : ℝ) / 2 + (l : ℝ))
      ≤ (2 : ℝ) ^ ((n : ℝ) / 4) * (2 : ℝ) ^ (-(n : ℝ) / 3) :=
        mul_le_mul hn_5l hk_le (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ) / 12) := by rw [← Real.rpow_add two_pos]; congr 1; ring

private lemma quad_exp_four_mul_le {n : ℕ} (hn : 4000000 ≤ n) {x y : ℝ}
    (hx : x ≤ 2 * Real.sqrt n - 3) (hy : y ≤ 2 * Real.sqrt n - 3)
    (hs : 3 * Real.sqrt n - 2 ≤ x + y) :
    x ^ 2 + y ^ 2 - (x + y) * (4 * Real.sqrt n - 8) - 16 * Real.sqrt n + 8 ≤ -6 * (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hsqrt : 2000 ≤ Real.sqrt n := sqrt_ge_2000 hn
  set M : ℝ := 2 * Real.sqrt n - 3
  set s : ℝ := x + y
  have hxy_sq : x ^ 2 + y ^ 2 ≤ M ^ 2 + (s - M) ^ 2 := by
    have hdiff : M ^ 2 + (s - M) ^ 2 - (x ^ 2 + y ^ 2) = 2 * (M - x) * (M - y) := by
      dsimp only [s]; ring
    have hnn : 0 ≤ 2 * (M - x) * (M - y) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  have hdiff_s_le : (s - 2 * M) ^ 2 ≤ (Real.sqrt n - 4) ^ 2 := by
    have h1 : 0 ≤ 2 * M - s := by dsimp only [M]; linarith
    have h2 : 2 * M - s ≤ Real.sqrt n - 4 := by dsimp only [M]; linarith
    have hsq := pow_le_pow_left₀ h1 h2 2; nlinarith
  have hM_id : M ^ 2 + (s - M) ^ 2 = (s - 2 * M) ^ 2 - 2 * M ^ 2 + 2 * M * s := by ring
  have hcoef_s : 2 * M - (4 * Real.sqrt n - 8) = 2 := by dsimp only [M]; ring
  have hM_sq : M ^ 2 = 4 * (n : ℝ) - 12 * Real.sqrt n + 9 := by
    dsimp only [M]; rw [sub_sq, mul_pow, Real.sq_sqrt hn0]; ring
  have hsqrt_sq : (Real.sqrt n - 4) ^ 2 = (n : ℝ) - 8 * Real.sqrt n + 16 := by
    rw [sub_sq, Real.sq_sqrt hn0]; ring
  have hn_sqrt : 2000 * Real.sqrt n ≤ (n : ℝ) := by
    have h1 : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn0).symm; nlinarith
  have hs_le : s ≤ 2 * M := by dsimp only [M, s]; linarith
  calc x ^ 2 + y ^ 2 - s * (4 * Real.sqrt n - 8) - 16 * Real.sqrt n + 8
      ≤ M ^ 2 + (s - M) ^ 2 - s * (4 * Real.sqrt n - 8) - 16 * Real.sqrt n + 8 := by linarith
    _ = (s - 2 * M) ^ 2 - 2 * M ^ 2 + 2 * s - 16 * Real.sqrt n + 8 := by
        rw [hM_id]; linear_combination s * hcoef_s
    _ ≤ (Real.sqrt n - 4) ^ 2 - 2 * M ^ 2 + 2 * (2 * M) - 16 * Real.sqrt n + 8 := by linarith
    _ = -7 * (n : ℝ) + 8 * Real.sqrt n - 6 := by rw [hsqrt_sq, hM_sq]; dsimp only [M]; ring
    _ ≤ -6 * (n : ℝ) := by linarith

private lemma fFunc_largeQuad_le {n k : ℕ} (hn : 4000000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) {q : ℕ × ℕ × ℕ × ℕ}
    (hq : q ∈ largeQuadFinset n) :
    fFunc n k p Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 ≤
      1000 ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 12) := by
  rcases q with ⟨l, i, j, d⟩
  rw [mem_largeQuadFinset, mem_admissibleQuadsFinset] at hq
  rcases hq with ⟨hadm, hl_gt⟩
  dsimp only at hadm hl_gt
  rcases admissibleIndices_iff.mp hadm with ⟨htl, hl_min, hji, hit, hid, hd_mem⟩
  have hlm : l ≤ n := hl_min.trans (min_le_right _ _)
  have hl_span : l ≤ i + j + d := hl_min.trans (min_le_left _ _)
  have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem; omega
  have hn_pos : 0 < n := by omega
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 (by omega)
  have hl_pos : 1 ≤ l := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hkm1_le : (k : ℝ) - 1 ≤ k := by linarith
  have hpow_le : ∀ a b : ℕ, a ≤ n → b ≤ l → a ^ b ≤ n ^ l := fun a b ha hb ↦
    (Nat.pow_le_pow_left ha b).trans (Nat.pow_le_pow_right hn_pos hb)
  have hU_le : (U_count n k Finset.univ (tCrit n) l i j d : ℝ) ≤
      (n : ℝ) ^ (3 * l) * (k : ℝ) ^ (n + l) := by
    have h1 : n.choose l ≤ n ^ l := Nat.choose_le_pow n l
    have h2 : l.choose i * (l - i).choose d ≤ n ^ l :=
      (Nat.mul_le_mul (Nat.choose_le_pow l i) ((Nat.choose_le_pow (l - i) d).trans
        (Nat.pow_le_pow_left (Nat.sub_le l i) d))).trans
        ((by rw [← pow_add] : l ^ i * l ^ d = l ^ (i + d)).symm ▸ hpow_le l (i + d) hlm hid)
    have h3 : i.choose (i + j + d - l) ≤ n ^ l :=
      (Nat.choose_le_pow i _).trans (hpow_le i (i + j + d - l) (by omega) (by omega))
    have hbin : (n.choose l : ℝ) * (l.choose i : ℝ) * ((l - i).choose d : ℝ) *
        (i.choose (i + j + d - l) : ℝ) ≤ (n : ℝ) ^ (3 * l) := by
      have hnat : n.choose l * l.choose i * (l - i).choose d * i.choose (i + j + d - l) ≤
          n ^ (3 * l) := by
        calc n.choose l * l.choose i * (l - i).choose d * i.choose (i + j + d - l)
            = n.choose l * (l.choose i * (l - i).choose d) * i.choose (i + j + d - l) := by ring
          _ ≤ n ^ l * n ^ l * n ^ l := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
          _ = n ^ (3 * l) := by rw [← pow_add, ← pow_add, show l + l + l = 3 * l by omega]
      exact_mod_cast hnat
    have hk_pow : (k : ℝ) ^ (n + l - i - j - d) * ((k : ℝ) - 1) ^ d ≤ (k : ℝ) ^ (n + l) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hkm1_nn hkm1_le d) (by positivity)).trans
        ((pow_add (k : ℝ) _ d).symm ▸ pow_le_pow_right₀ hk1 (by omega))
    rw [U_count_of_adm hk (isProjection_univ n (by omega)) (projDim_univ hk) hadm]
    refine (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)).trans ?_
    calc _ = ((n.choose l : ℝ) * (l.choose i : ℝ) * ((l - i).choose d : ℝ) *
              (i.choose (i + j + d - l) : ℝ)) *
            ((k : ℝ) ^ (n + l - i - j - d) * ((k : ℝ) - 1) ^ d) := by ring
      _ ≤ (n : ℝ) ^ (3 * l) * (k : ℝ) ^ (n + l) :=
          mul_le_mul hbin hk_pow (by positivity) (by positivity)
  have hPhi_le : Phi n k p i * Phi n k p j ≤
      1000 ^ 2 * (n : ℝ) ^ (2 * l) * (k : ℝ) ^ (-3 * (n : ℝ) / 2) := by
    have hc_i := cSeq_le_1000 (by omega) hk hit.le
    have hc_j := cSeq_le_1000 (by omega) hk (hji.trans_lt hit).le
    have hc_i_nn := (cSeq_pos hn_pos hk i).le
    have hc_j_nn := (cSeq_pos hn_pos hk j).le
    have hfac_i : (i.factorial : ℝ) ≤ (n : ℝ) ^ l := by
      exact_mod_cast (Nat.factorial_le_pow i).trans (hpow_le i i (by omega) (by omega))
    have hfac_j : (j.factorial : ℝ) ≤ (n : ℝ) ^ l := by
      exact_mod_cast (Nat.factorial_le_pow j).trans (hpow_le j j (by omega) (by omega))
    have htwo_i : (2 : ℝ) ^ (-(i : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have htwo_j : (2 : ℝ) ^ (-(j : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hp_le_k : p ≤ (k : ℝ) ^ (-2 * Real.sqrt n + 1) := by
      have hn_neg : (n : ℝ) ^ (-2 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn_pos) (by norm_num)
      refine hp.trans ?_; rw [pLower_def]; exact mul_le_of_le_one_left (by positivity) hn_neg
    have hp_pow : p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1) ≤
        (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * (((i : ℝ) + (j : ℝ)) / 2 + 2)) := by
      rw [← Real.rpow_add hp0, show ((i : ℝ) / 2 + 1) + ((j : ℝ) / 2 + 1) =
        ((i : ℝ) + (j : ℝ)) / 2 + 2 by ring]
      exact (Real.rpow_le_rpow hp0.le hp_le_k (by positivity)).trans_eq
        (by rw [← Real.rpow_mul hk0.le])
    have hkm1_ij : ((k : ℝ) - 1) ^ i * ((k : ℝ) - 1) ^ j ≤ (k : ℝ) ^ ((i : ℝ) + (j : ℝ)) := by
      rw [← pow_add, ← Nat.cast_add, Real.rpow_natCast]
      exact pow_le_pow_left₀ hkm1_nn hkm1_le (i + j)
    have hi_M : (i : ℝ) ≤ 2 * Real.sqrt n - 3 := by
      have h1 : ((i + 1 : ℕ) : ℝ) ≤ tCrit n := by exact_mod_cast hit
      push_cast at h1; linarith [tCrit_le_real (by omega : 100000 ≤ n)]
    have hj_M : (j : ℝ) ≤ 2 * Real.sqrt n - 3 :=
      ((Nat.cast_le (α := ℝ)).mpr hji).trans hi_M
    have hij_s : 3 * Real.sqrt n - 2 ≤ (i : ℝ) + (j : ℝ) := by
      have h1 : (l : ℝ) ≤ (i : ℝ) + (j : ℝ) + (d : ℝ) := by exact_mod_cast hl_span
      have hdR : (d : ℝ) ≤ 2 := by exact_mod_cast hd2
      linarith
    have hexp_k : ((-2 * Real.sqrt n + 1) * (((i : ℝ) + (j : ℝ)) / 2 + 2)) +
        ((i : ℝ) + (j : ℝ)) + (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) +
        (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) ≤ -3 * (n : ℝ) / 2 := by
      have hid_alg : ((-2 * Real.sqrt n + 1) * (((i : ℝ) + (j : ℝ)) / 2 + 2)) +
          ((i : ℝ) + (j : ℝ)) + (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) +
          (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) =
          ((i : ℝ) ^ 2 + (j : ℝ) ^ 2 - ((i : ℝ) + (j : ℝ)) * (4 * Real.sqrt n - 8) -
            16 * Real.sqrt n + 8) / 4 := by ring
      rw [hid_alg]; linarith [quad_exp_four_mul_le hn hi_M hj_M hij_s]
    have hk_tot : (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * (((i : ℝ) + (j : ℝ)) / 2 + 2)) *
        (k : ℝ) ^ ((i : ℝ) + (j : ℝ)) * (k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
        (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) ≤ (k : ℝ) ^ (-3 * (n : ℝ) / 2) := by
      rw [← Real.rpow_add hk0, ← Real.rpow_add hk0, ← Real.rpow_add hk0]
      exact Real.rpow_le_rpow_of_exponent_le hk1 hexp_k
    have hfront : (cSeq n k i * cSeq n k j) * ((i.factorial : ℝ) * (j.factorial : ℝ)) *
        ((2 : ℝ) ^ (-(i : ℝ) / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2)) ≤
        1000 ^ 2 * (n : ℝ) ^ (2 * l) := by
      calc (cSeq n k i * cSeq n k j) * ((i.factorial : ℝ) * (j.factorial : ℝ)) *
            ((2 : ℝ) ^ (-(i : ℝ) / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2))
          ≤ (1000 * 1000) * ((n : ℝ) ^ l * (n : ℝ) ^ l) * (1 * 1) := by gcongr
        _ = 1000 ^ 2 * (n : ℝ) ^ (2 * l) := by
            rw [← pow_add, show l + l = 2 * l by omega]; ring
    have hback : (p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1)) *
        (((k : ℝ) - 1) ^ i * ((k : ℝ) - 1) ^ j) *
        ((k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
          (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4)) ≤ (k : ℝ) ^ (-3 * (n : ℝ) / 2) := by
      calc _ ≤ (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * (((i : ℝ) + (j : ℝ)) / 2 + 2)) *
              (k : ℝ) ^ ((i : ℝ) + (j : ℝ)) *
              ((k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
                (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4)) := by gcongr
        _ = (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * (((i : ℝ) + (j : ℝ)) / 2 + 2)) *
              (k : ℝ) ^ ((i : ℝ) + (j : ℝ)) * (k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
              (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4) := by ring
        _ ≤ (k : ℝ) ^ (-3 * (n : ℝ) / 2) := hk_tot
    rw [Phi_def, Phi_def]
    calc _ = (cSeq n k i * cSeq n k j * (↑i.factorial * ↑j.factorial) *
            ((2 : ℝ) ^ (-(i : ℝ) / 2) * (2 : ℝ) ^ (-(j : ℝ) / 2))) *
            (p ^ ((i : ℝ) / 2 + 1) * p ^ ((j : ℝ) / 2 + 1) *
              (((k : ℝ) - 1) ^ i * ((k : ℝ) - 1) ^ j) *
              ((k : ℝ) ^ (((i : ℝ) ^ 2 + 2 * (i : ℝ)) / 4) *
                (k : ℝ) ^ (((j : ℝ) ^ 2 + 2 * (j : ℝ)) / 4))) := by ring
      _ ≤ (1000 ^ 2 * (n : ℝ) ^ (2 * l)) * (k : ℝ) ^ (-3 * (n : ℝ) / 2) :=
          mul_le_mul hfront hback (by positivity) (by positivity)
      _ = 1000 ^ 2 * (n : ℝ) ^ (2 * l) * (k : ℝ) ^ (-3 * (n : ℝ) / 2) := by ring
  have hnk := n_pow_five_l_mul_k_pow_le hn hk (by omega : l ≤ 2 * tCrit n)
  rw [fFunc_def, mul_assoc]
  calc (U_count n k Finset.univ (tCrit n) l i j d : ℝ) * (Phi n k p i * Phi n k p j)
      ≤ ((n : ℝ) ^ (3 * l) * (k : ℝ) ^ (n + l)) *
          (1000 ^ 2 * (n : ℝ) ^ (2 * l) * (k : ℝ) ^ (-3 * (n : ℝ) / 2)) :=
        mul_le_mul hU_le hPhi_le (mul_nonneg (Phi_pos hn_pos hk hp0 i).le
          (Phi_pos hn_pos hk hp0 j).le) (by positivity)
    _ = 1000 ^ 2 * (((n : ℝ) ^ (3 * l) * (n : ℝ) ^ (2 * l)) *
          ((k : ℝ) ^ (n + l) * (k : ℝ) ^ (-3 * (n : ℝ) / 2))) := by ring
    _ = 1000 ^ 2 * ((n : ℝ) ^ (5 * l) * (k : ℝ) ^ (-(n : ℝ) / 2 + (l : ℝ))) := by
        rw [← pow_add, show 3 * l + 2 * l = 5 * l by omega,
          ← Real.rpow_natCast (k : ℝ) (n + l), ← Real.rpow_add hk0]
        push_cast; ring_nf
    _ ≤ 1000 ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 12) := mul_le_mul_of_nonneg_left hnk (by positivity)

private lemma largeQuadFinset_card_le {n : ℕ} (hn : 100000 ≤ n) :
    (largeQuadFinset n).card ≤ 3 * n ^ 3 := by
  have ht1 : 1 ≤ tCrit n := by linarith [tCrit_ge_630 hn]
  have htn : tCrit n ≤ n := tCrit_le_self hn
  have hsub : largeQuadFinset n ⊆
      (Finset.Icc (tCrit n) n) ×ˢ (Finset.range (tCrit n)) ×ˢ
        (Finset.range (tCrit n)) ×ˢ ({0, 1, 2} : Finset ℕ) := by
    intro q hq; rw [mem_largeQuadFinset] at hq
    have hq' := hq.1; rw [admissibleQuadsFinset_def, Finset.mem_filter] at hq'; exact hq'.1
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_product, Nat.card_Icc, Finset.card_range,
    show ({0, 1, 2} : Finset ℕ).card = 3 by decide] at hcard
  have h2 : (n + 1 - tCrit n) * (tCrit n * (tCrit n * 3)) ≤ n * (n * (n * 3)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul htn (Nat.mul_le_mul htn le_rfl))
  calc (largeQuadFinset n).card ≤ (n + 1 - tCrit n) * (tCrit n * (tCrit n * 3)) := hcard
    _ ≤ n * (n * (n * 3)) := h2
    _ = 3 * n ^ 3 := by ring

/-- **Explicit uniform bound for large `ℓ`**:
for `4000000 ≤ n`, `2 ≤ k`, and `0 < p ≤ pLower n k`, the sum of `fFunc` over
`largeQuadFinset n` is at most `3 * 1000^2 * n^3 * 2^(-n/12)`. -/
theorem claim_expec_to_zero_largeterms_uniform {n k : ℕ} (hn : 4000000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) :
    ∑ q ∈ largeQuadFinset n, fFunc n k p Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 ≤
      3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12) := by
  have hcard : ((largeQuadFinset n).card : ℝ) ≤ 3 * (n : ℝ) ^ 3 := by
    exact_mod_cast largeQuadFinset_card_le (by omega)
  calc ∑ q ∈ largeQuadFinset n, fFunc n k p Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2
      ≤ ∑ _q ∈ largeQuadFinset n, (1000 ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 12)) :=
        Finset.sum_le_sum fun q hq ↦ fFunc_largeQuad_le hn hk hp0 hp hq
    _ = ((largeQuadFinset n).card : ℝ) * (1000 ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 12)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (n : ℝ) ^ 3) * (1000 ^ 2 * (2 : ℝ) ^ (-(n : ℝ) / 12)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12) := by ring

private lemma twenty_four_succ_cube_le_two_pow {r : ℕ} (hr : 40 ≤ r) :
    (24 * (r + 1)) ^ 3 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hr2 : 6 ≤ r * r := by nlinarith
    have hcube : (24 * (r + 1 + 1)) ^ 3 ≤ 2 * (24 * (r + 1)) ^ 3 := by nlinarith
    exact hcube.trans ((Nat.mul_le_mul_left 2 ih).trans_eq (by ring))

private lemma tendsto_cube_mul_two_pow_neg_div_12 :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12)) atTop (𝓝 0) := by
  let b : ℝ := (2 : ℝ) ^ (-(1 / 24 : ℝ))
  have hb1 : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb1) ?_ ?_
  · filter_upwards with n; positivity
  · filter_upwards [Filter.eventually_ge_atTop 960] with n hn
    let r : ℕ := n / 24
    have hr40 : 40 ≤ r := by dsimp only [r]; omega
    have hn_lt : (n : ℝ) < 24 * ((r : ℝ) + 1) := by
      exact_mod_cast (show n < 24 * (r + 1) by dsimp only [r]; omega)
    have hr_le : (r : ℝ) ≤ (n : ℝ) / 24 := by
      have h1 : (24 : ℝ) * r ≤ n := by exact_mod_cast (show 24 * r ≤ n by dsimp only [r]; omega)
      linarith
    have hn_cube : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((n : ℝ) / 24) := by
      have hnat : (24 * ((r : ℝ) + 1)) ^ 3 ≤ (2 : ℝ) ^ (r : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast twenty_four_succ_cube_le_two_pow hr40
      exact (pow_le_pow_left₀ (by positivity) hn_lt.le 3).trans
        (hnat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le))
    calc (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12)
        ≤ (2 : ℝ) ^ ((n : ℝ) / 24) * (2 : ℝ) ^ (-(n : ℝ) / 12) :=
          mul_le_mul_of_nonneg_right hn_cube (by positivity)
      _ = (2 : ℝ) ^ (-(1 / 24 : ℝ) * (n : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
      _ = b ^ n := by dsimp only [b]; rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- **Asymptotic vanishing of large-`ℓ` terms**:
for sequences `k n ≥ 2` and `0 < p n ≤ pLower n (k n)` eventually in `n`, the sum of `fFunc` over
`largeQuadFinset n` tends to `0`. -/
theorem claim_expec_to_zero_largeterms (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 2 ≤ k n) (p : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ pLower n (k n)) :
    Tendsto (fun n ↦ ∑ q ∈ largeQuadFinset n,
      fFunc n (k n) (p n) Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 3 * 1000 ^ 2 * ((n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12)))
      atTop (𝓝 0) := by
    simpa using tendsto_cube_mul_two_pow_neg_div_12.const_mul (3 * 1000 ^ 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hk, hp] with n hn hk_n hp_n
    exact Finset.sum_nonneg fun q _ ↦ fFunc_nonneg hn hk_n hp_n.1 _ _ _ _ _ _
  · filter_upwards [Filter.eventually_ge_atTop 4000000, hk, hp] with n hn hk_n hp_n
    linarith [claim_expec_to_zero_largeterms_uniform hn hk_n hp_n.1 hp_n.2]

end LargeTerms

section SumDomL

private lemma fFunc_l_step_le {n k l : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ pLower n k) (hl_lo : tCrit n + 1 ≤ l)
    (hl_hi : l + 1 ≤ Nat.floor (3 * Real.sqrt n)) :
    fFunc n k p Finset.univ (tCrit n) (l + 1) (tCrit n - 1) ((l + 1) - tCrit n - 1) 2 ≤
      (1 / 2 : ℝ) * fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - tCrit n - 1) 2 := by
  have hn_pos : 0 < n := by omega
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have hH := isProjection_univ n (by omega : 1 ≤ k)
  have hdim : projDim (Finset.univ : Finset (Fin n → Fin k)) = n := projDim_univ hk
  have hsqrt : 316 ≤ Real.sqrt n := sqrt_ge_316 hn
  have hl1_3sqrt : ((l + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt n :=
    ((Nat.cast_le (α := ℝ)).mpr hl_hi).trans (Nat.floor_le (by positivity))
  have hl_3sqrt : (l : ℝ) ≤ 3 * Real.sqrt n := by push_cast at hl1_3sqrt; linarith
  have hl_n : l ≤ n := by exact_mod_cast hl_3sqrt.trans (three_sqrt_le_cast hn)
  have hl1_n : l + 1 ≤ n := by exact_mod_cast hl1_3sqrt.trans (three_sqrt_le_cast hn)
  let t := tCrit n; let i := t - 1; let j := l - t - 1
  have hj1_eq : (l + 1) - t - 1 = j + 1 := by dsimp only [j]; omega
  have hj_lt : j + 1 < i := by
    have hiR : (i : ℝ) = (tCrit n : ℝ) - 1 := by
      dsimp only [i, t]; rw [Nat.cast_sub (by omega)]; norm_num
    have hjR : ((j + 1 : ℕ) : ℝ) = (l : ℝ) - (tCrit n : ℝ) := by
      rw [← hj1_eq]; dsimp only [t]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have hltR : ((j + 1 : ℕ) : ℝ) < (i : ℝ) := by
      push_cast at hl1_3sqrt
      linarith [two_sqrt_sub_three_lt_tCrit hn, hsqrt]
    exact_mod_cast hltR
  have hadm0 : admissibleIndices n t l i j 2 :=
    admissibleIndices_iff.mpr
      ⟨by omega, le_min (by omega) hl_n, by omega, by omega, by omega, by simp⟩
  have hadm1 : admissibleIndices n t (l + 1) i (j + 1) 2 :=
    admissibleIndices_iff.mpr
      ⟨by omega, le_min (by omega) hl1_n, by omega, by omega, by omega, by simp⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hPhi_i := Phi_pos hn_pos hk hp0 i; have hPhi_j := Phi_pos hn_pos hk hp0 j
  have hf0_pos := fFunc_pos_of_admissible hn_pos hk hp0 hH hdim hadm0
  have hind0 : (if i = j then (1 / 2 : ℝ) else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ by omega
  have hind1 : (if i = j + 1 then (1 / 2 : ℝ) else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ by omega
  have hnl_ne : (n.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hl_n).ne'
  have hli_ne : (l.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hch2_ne : (((l - i).choose 2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show 2 ≤ l - i by omega)).ne'
  have hl1_ne : ((l : ℝ) + 1) ≠ 0 := by positivity
  have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
  have hj3_ne : ((j : ℝ) + 3) ≠ 0 := by positivity
  have hn_choose_ratio : (n.choose (l + 1) : ℝ) / (n.choose l : ℝ) =
      ((n : ℝ) - l) / ((l : ℝ) + 1) := by
    have hR : (n.choose (l + 1) : ℝ) * ((l : ℝ) + 1) = (n.choose l : ℝ) * ((n : ℝ) - l) := by
      rw [← Nat.cast_sub hl_n]; exact_mod_cast Nat.choose_succ_right_eq n l
    rw [div_eq_div_iff hnl_ne hl1_ne]; linarith
  have hl_choose_ratio : ((l + 1).choose i : ℝ) / (l.choose i : ℝ) =
      ((l : ℝ) + 1) / ((j : ℝ) + 3) := by
    have h0 := nat_choose_succ_sub_mul (show i ≤ l by omega)
    rw [show l + 1 - i = j + 3 by dsimp only [i, j]; omega] at h0
    have hR : ((j : ℝ) + 3) * ((l + 1).choose i : ℝ) = ((l : ℝ) + 1) * (l.choose i : ℝ) := by
      exact_mod_cast h0
    rw [div_eq_div_iff hli_ne hj3_ne]; linarith
  have h2_choose_ratio : ((l + 1 - i).choose 2 : ℝ) / ((l - i).choose 2 : ℝ) =
      ((j : ℝ) + 3) / ((j : ℝ) + 1) := by
    rw [show l - i = j + 2 by dsimp only [i, j]; omega,
      show l + 1 - i = j + 3 by dsimp only [i, j]; omega]
    have hnum := choose_two_cast_mul_two (show 1 ≤ j + 3 by omega)
    have hden := choose_two_cast_mul_two (show 1 ≤ j + 2 by omega)
    push_cast at hnum hden
    have hj2_ne : ((j : ℝ) + 2) ≠ 0 := by positivity
    rw [div_eq_div_iff (by rwa [show l - i = j + 2 by dsimp only [i, j]; omega] at hch2_ne)
      hj1_ne]
    nlinarith [show (((j + 3).choose 2 : ℕ) : ℝ) * 2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) =
      (((j + 2).choose 2 : ℕ) : ℝ) * 2 * ((j : ℝ) + 3) * ((j : ℝ) + 2) by
      rw [hnum, hden]; ring]
  have hU_ratio : (U_count n k Finset.univ t (l + 1) i (j + 1) 2 : ℝ) /
      (U_count n k Finset.univ t l i j 2 : ℝ) = ((n : ℝ) - l) / ((j : ℝ) + 1) := by
    rw [U_count_of_adm hk hH hdim hadm1, U_count_of_adm hk hH hdim hadm0, hind1, hind0,
      show i + (j + 1) + 2 - (l + 1) = 0 by dsimp only [i, j]; omega,
      show i + j + 2 - l = 0 by dsimp only [i, j]; omega,
      show n + (l + 1) - i - (j + 1) - 2 = n by dsimp only [i, j]; omega,
      show n + l - i - j - 2 = n by dsimp only [i, j]; omega]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hk_ne : (k : ℝ) ^ n ≠ 0 := by positivity
    calc _ = ((n.choose (l + 1) : ℝ) / (n.choose l : ℝ)) *
            (((l + 1).choose i : ℝ) / (l.choose i : ℝ)) *
            (((l + 1 - i).choose 2 : ℝ) / ((l - i).choose 2 : ℝ)) := by
          field_simp [hnl_ne, hli_ne, hch2_ne, hk_ne, hkm1_ne]
      _ = (((n : ℝ) - l) / ((l : ℝ) + 1)) * (((l : ℝ) + 1) / ((j : ℝ) + 3)) *
            (((j : ℝ) + 3) / ((j : ℝ) + 1)) := by
          rw [hn_choose_ratio, hl_choose_ratio, h2_choose_ratio]
      _ = ((n : ℝ) - l) / ((j : ℝ) + 1) := by field_simp [hl1_ne, hj3_ne, hj1_ne]
  have hPhi_ratio := lem_ratio_Phi_estimate (by omega : 225 ≤ n) hk hp0 hp j
  have hexp_le : ((j : ℝ) + 5 - 2 * Real.sqrt n) / 2 ≤ -Real.sqrt n / 3 := by
    have hj_cast : (j : ℝ) = (l : ℝ) - (tCrit n : ℝ) - 1 := by
      dsimp only [j, t]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    push_cast at hl1_3sqrt
    linarith [two_sqrt_sub_three_lt_tCrit hn]
  have hpow_half : (k : ℝ) ^ (((j : ℝ) + 5 - 2 * Real.sqrt n) / 2) ≤ 1 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le hk1 hexp_le).trans
      ((Real.rpow_le_rpow_of_nonpos (by norm_num) hk2
        (by linarith [Real.sqrt_nonneg n] : -Real.sqrt n / 3 ≤ 0)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith : -Real.sqrt n / 3 ≤ -1)).trans_eq (by norm_num)))
  have hU_ne : (U_count n k Finset.univ t l i j 2 : ℝ) ≠ 0 := fun h0 ↦ by
    have hpos := hf0_pos; rw [fFunc_def, h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hf_div : fFunc n k p Finset.univ t (l + 1) i (j + 1) 2 /
      fFunc n k p Finset.univ t l i j 2 ≤ 1 / 2 := by
    rw [fFunc_def, fFunc_def, show ((U_count n k Finset.univ t (l + 1) i (j + 1) 2 : ℝ) *
      Phi n k p i * Phi n k p (j + 1)) / ((U_count n k Finset.univ t l i j 2 : ℝ) *
      Phi n k p i * Phi n k p j) = ((U_count n k Finset.univ t (l + 1) i (j + 1) 2 : ℝ) /
      (U_count n k Finset.univ t l i j 2 : ℝ)) * (Phi n k p (j + 1) / Phi n k p j) by
      field_simp [hU_ne, hPhi_i.ne', hPhi_j.ne'], hU_ratio]
    have hnl_nn : 0 ≤ ((n : ℝ) - l) / ((j : ℝ) + 1) := by
      have : (l : ℝ) ≤ n := by exact_mod_cast hl_n
      positivity
    have h1 : (((n : ℝ) - l) / ((j : ℝ) + 1)) * (Phi n k p (j + 1) / Phi n k p j) ≤
        (((n : ℝ) - l) / (n : ℝ)) * (k : ℝ) ^ (((j : ℝ) + 5 - 2 * Real.sqrt n) / 2) :=
      (mul_le_mul_of_nonneg_left hPhi_ratio hnl_nn).trans_eq (by field_simp [hj1_ne, hn0.ne'])
    have hnl_div : ((n : ℝ) - l) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn0]; linarith [Nat.cast_nonneg (α := ℝ) l]
    exact h1.trans
      ((mul_le_mul hnl_div hpow_half (by positivity) zero_le_one).trans_eq (one_mul _))
  rw [hj1_eq]; exact (div_le_iff₀ hf0_pos).mp hf_div

private lemma fFunc_l_base_le {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ pLower n k) :
    fFunc n k p Finset.univ (tCrit n) (tCrit n + 1) (tCrit n - 1) 0 2 ≤
      (k : ℝ) ^ (1 / 2 : ℝ) * fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
  have hn_pos : 0 < n := by omega
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have htn : tCrit n ≤ n := tCrit_le_self hn
  have ht1_n : tCrit n + 1 ≤ n := by
    have h1 : (tCrit n : ℝ) + 1 ≤ 3 * Real.sqrt n := by
      linarith [tCrit_le_real hn, sqrt_ge_316 hn]
    exact_mod_cast h1.trans (three_sqrt_le_cast hn)
  have hH := isProjection_univ n (by omega : 1 ≤ k)
  have hdim : projDim (Finset.univ : Finset (Fin n → Fin k)) = n := projDim_univ hk
  let t := tCrit n
  have hadm1 : admissibleIndices n t (t + 1) (t - 1) 0 2 :=
    admissibleIndices_iff.mpr
      ⟨by omega, le_min (by omega) ht1_n, by omega, by omega, by omega, by simp⟩
  have hadm0 : admissibleIndices n t t (t - 2) 0 2 :=
    admissibleIndices_iff.mpr
      ⟨le_rfl, le_min (by omega) htn, by omega, by omega, by omega, by simp⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hPhi_0 := Phi_pos hn_pos hk hp0 0; have hPhi_tm2 := Phi_pos hn_pos hk hp0 (t - 2)
  have hf0_pos := fFunc_pos_of_admissible hn_pos hk hp0 hH hdim hadm0
  have hnt_ne : (n.choose t : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos htn).ne'
  have ht2_ne : (t.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ t)).ne'
  have ht1_ne : ((t : ℝ) + 1) ≠ 0 := by positivity
  have htm1_ne : ((t : ℝ) - 1) ≠ 0 := by
    have : (630 : ℝ) ≤ t := by exact_mod_cast ht_ge
    linarith
  have hn_choose_ratio : (n.choose (t + 1) : ℝ) / (n.choose t : ℝ) =
      ((n : ℝ) - t) / ((t : ℝ) + 1) := by
    have hR : (n.choose (t + 1) : ℝ) * ((t : ℝ) + 1) = (n.choose t : ℝ) * ((n : ℝ) - t) := by
      rw [← Nat.cast_sub htn]; exact_mod_cast Nat.choose_succ_right_eq n t
    rw [div_eq_div_iff hnt_ne ht1_ne]; linarith
  have ht_choose_ratio : ((t + 1).choose (t - 1) : ℝ) / (t.choose (t - 2) : ℝ) =
      ((t : ℝ) + 1) / ((t : ℝ) - 1) := by
    rw [← Nat.choose_symm (by omega : t - 1 ≤ t + 1), show t + 1 - (t - 1) = 2 by omega,
      ← Nat.choose_symm (by omega : t - 2 ≤ t), show t - (t - 2) = 2 by omega]
    have hnum := choose_two_cast_mul_two (by omega : 1 ≤ t + 1)
    have hden := choose_two_cast_mul_two (by omega : 1 ≤ t)
    push_cast at hnum hden
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    rw [div_eq_div_iff ht2_ne htm1_ne]
    nlinarith [show (((t + 1).choose 2 : ℕ) : ℝ) * 2 * ((t : ℝ) - 1) * (t : ℝ) =
      ((t.choose 2 : ℕ) : ℝ) * 2 * ((t : ℝ) + 1) * (t : ℝ) by rw [hnum, hden]; ring]
  have hU_ratio : (U_count n k Finset.univ t (t + 1) (t - 1) 0 2 : ℝ) /
      (U_count n k Finset.univ t t (t - 2) 0 2 : ℝ) = ((n : ℝ) - t) / ((t : ℝ) - 1) := by
    have hind1 : (if t - 1 = 0 then (1 / 2 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ by omega
    have hind0 : (if t - 2 = 0 then (1 / 2 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ by omega
    rw [U_count_of_adm hk hH hdim hadm1, U_count_of_adm hk hH hdim hadm0, hind1, hind0,
      show t + 1 - (t - 1) = 2 by omega, show t - (t - 2) = 2 by omega, Nat.choose_self,
      show t - 1 + 0 + 2 - (t + 1) = 0 by omega, show t - 2 + 0 + 2 - t = 0 by omega,
      show n + (t + 1) - (t - 1) - 0 - 2 = n by omega,
      show n + t - (t - 2) - 0 - 2 = n by omega]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hk_ne : (k : ℝ) ^ n ≠ 0 := by positivity
    calc _ = ((n.choose (t + 1) : ℝ) / (n.choose t : ℝ)) *
            (((t + 1).choose (t - 1) : ℝ) / (t.choose (t - 2) : ℝ)) := by
          field_simp [hnt_ne, ht2_ne, hk_ne, hkm1_ne]
      _ = (((n : ℝ) - t) / ((t : ℝ) + 1)) * (((t : ℝ) + 1) / ((t : ℝ) - 1)) := by
          rw [hn_choose_ratio, ht_choose_ratio]
      _ = ((n : ℝ) - t) / ((t : ℝ) - 1) := by field_simp [ht1_ne, htm1_ne]
  have hPhi_ratio : Phi n k p (t - 1) / Phi n k p (t - 2) ≤
      (((t : ℝ) - 1) / (n : ℝ)) * (k : ℝ) ^ (((t : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
    have h0 := lem_ratio_Phi_estimate (by omega : 225 ≤ n) hk hp0 hp (t - 2)
    rw [show t - 2 + 1 = t - 1 by omega] at h0
    have hcast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rwa [hcast, show (t : ℝ) - 2 + 1 = (t : ℝ) - 1 by ring,
      show (t : ℝ) - 2 + 5 - 2 * Real.sqrt n = (t : ℝ) + 3 - 2 * Real.sqrt n by ring] at h0
  have hexp_half : ((t : ℝ) + 3 - 2 * Real.sqrt n) / 2 ≤ 1 / 2 := by linarith [tCrit_le_real hn]
  have hU_ne : (U_count n k Finset.univ t t (t - 2) 0 2 : ℝ) ≠ 0 := fun h0 ↦ by
    have hpos := hf0_pos; rw [fFunc_def, h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hf_div : fFunc n k p Finset.univ t (t + 1) (t - 1) 0 2 /
      fFunc n k p Finset.univ t t (t - 2) 0 2 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
    rw [fFunc_def, fFunc_def, show ((U_count n k Finset.univ t (t + 1) (t - 1) 0 2 : ℝ) *
      Phi n k p (t - 1) * Phi n k p 0) / ((U_count n k Finset.univ t t (t - 2) 0 2 : ℝ) *
      Phi n k p (t - 2) * Phi n k p 0) = ((U_count n k Finset.univ t (t + 1) (t - 1) 0 2 : ℝ) /
      (U_count n k Finset.univ t t (t - 2) 0 2 : ℝ)) * (Phi n k p (t - 1) / Phi n k p (t - 2)) by
      field_simp [hU_ne, hPhi_tm2.ne', hPhi_0.ne'], hU_ratio]
    have hnt_nn : 0 ≤ ((n : ℝ) - t) / ((t : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast htn))
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ t)))
    have h1 : (((n : ℝ) - t) / ((t : ℝ) - 1)) * (Phi n k p (t - 1) / Phi n k p (t - 2)) ≤
        (((n : ℝ) - t) / (n : ℝ)) * (k : ℝ) ^ (((t : ℝ) + 3 - 2 * Real.sqrt n) / 2) :=
      (mul_le_mul_of_nonneg_left hPhi_ratio hnt_nn).trans_eq (by field_simp [htm1_ne, hn0.ne'])
    have hnt_div : ((n : ℝ) - t) / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn0]; linarith [Nat.cast_nonneg (α := ℝ) t]
    exact h1.trans ((mul_le_mul hnt_div (Real.rpow_le_rpow_of_exponent_le hk1 hexp_half)
      (by positivity) zero_le_one).trans_eq (one_mul _))
  exact (div_le_iff₀ hf0_pos).mp hf_div

/-- **Sum domination over `ℓ` (`\label{lem:sumdom:l}`, `eq:sumdom:l`)**: for `100000 ≤ n`,
`2 ≤ k`, and `0 < p ≤ pLower n k`, the diagonal `d = 2` sum over `tCrit n < ℓ ≤ 3√n` is at most
`2 * k ^ (1/2)` times the peak `tCrit n` term. -/
theorem lem_sumdom_l {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ pLower n k) :
    ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - tCrit n - 1) 2 ≤
      2 * (k : ℝ) ^ (1 / 2 : ℝ) *
        fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
  have hAB : tCrit n + 1 ≤ Nat.floor (3 * Real.sqrt n) := Nat.le_floor (by
    have h1 : ((tCrit n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt n - 1 := by
      push_cast; linarith [tCrit_le_real hn]
    linarith [sqrt_ge_316 hn])
  have hsum := sum_Icc_geom_half hAB
    (fun l ↦ fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - tCrit n - 1) 2)
    (fun _ _ ↦ fFunc_nonneg (by omega) hk hp0 _ _ _ _ _ _)
    (fun l hlo hhi ↦ fFunc_l_step_le hn hk hp0 hp hlo hhi)
  rw [show tCrit n + 1 - tCrit n - 1 = 0 by omega] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left (fFunc_l_base_le hn hk hp0 hp)
    (by norm_num)).trans_eq (by ring))

end SumDomL

section TripleSumPart2AndPeak

/-- **Triple-sum domination on `smallQuadFinset`**:
for `100000 ≤ n`, `2 ≤ k`, and `0 < p ≤ pLower n k`, the sum of `fFunc` over `smallQuadFinset n`
is at most `5 * k ^ (1/2)` times `fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2`.
-/
theorem lem_triplesumdomination_part2 {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp : p ≤ pLower n k) :
    ∑ q ∈ smallQuadFinset n,
        fFunc n k p Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 ≤
      5 * (k : ℝ) ^ (1 / 2 : ℝ) *
        fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
  have hn_pos : 0 < n := by omega
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have htn : tCrit n ≤ n := tCrit_le_self hn
  have hH_univ := isProjection_univ n (by omega : 1 ≤ k)
  have hdim_univ : projDim (Finset.univ : Finset (Fin n → Fin k)) = n := projDim_univ hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hsqrt : 316 ≤ Real.sqrt n := sqrt_ge_316 hn
  let f : ℕ × ℕ × ℕ × ℕ → ℝ := fun q ↦
    fFunc n k p Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2
  have hf_nn : ∀ q, 0 ≤ f q := fun q ↦ fFunc_nonneg hn_pos hk hp0 _ _ _ _ _ _
  have hpart_a : ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ q.1 = tCrit n), f q ≤
      2 * (k : ℝ) ^ (1 / 2 : ℝ) *
        fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
    let free : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < tCrit n
    let H : Finset (Fin n → Fin k) := projSubcube free (fun _ ↦ ⟨0, by omega⟩)
    have hfree_card : free.card = tCrit n := by
      have hfree_eq : free = (Finset.univ : Finset (Fin (tCrit n))).map
          ⟨Fin.castLE htn, Fin.castLE_injective htn⟩ := by
        ext i; simp only [free, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
      rw [hfree_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hH : IsProjection n k H := isProjection_projSubcube free _
    have hdim : projDim H = tCrit n := (projDim_projSubcube hk free _).trans hfree_card
    have hsub : (smallQuadFinset n).filter (fun q ↦ q.1 = tCrit n) ⊆
        admissibleQuadsFinset (tCrit n) (tCrit n) := by
      intro ⟨l, i, j, d⟩ hq
      rw [Finset.mem_filter, mem_smallQuadFinset, mem_admissibleQuadsFinset,
        admissibleIndices_iff] at hq
      dsimp only at hq
      rcases hq with ⟨⟨⟨htl, hmin, hji, hit, hid, hd⟩, _⟩, rfl⟩
      exact mem_admissibleQuadsFinset.mpr (admissibleIndices_iff.mpr
        ⟨htl, le_min (hmin.trans (min_le_left _ _)) le_rfl, hji, hit, hid, hd⟩)
    have hscale : ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ q.1 = tCrit n), f q ≤
        (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) *
          ∑ q ∈ admissibleQuadsFinset (tCrit n) (tCrit n),
            fFunc n k p H (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
      have h1 : ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ q.1 = tCrit n), f q =
          ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ q.1 = tCrit n),
            (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) *
              fFunc n k p H (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 :=
        Finset.sum_congr rfl fun q hq ↦ by
          dsimp only [f]
          rw [(Finset.mem_filter.mp hq).2, fFunc_univ_eq_choose_mul hk p hH hdim htn]
      rw [h1, Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
        mul_nonneg (by positivity) (fFunc_nonneg hn_pos hk hp0 H _ _ _ _ _)
    have hdom := lem_triplesumdomination hn hk hp0 hp hH hdim (by omega : 15 ≤ tCrit n) le_rfl
    have hcoeff : (1 + (k : ℝ) ^ (-((tCrit n : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) ≤ 2 := by
      have hk_bd : (k : ℝ) ^ (-((tCrit n : ℝ) - 11) / 2) ≤ 1 / 4 := by
        have htR : (630 : ℝ) ≤ tCrit n := by exact_mod_cast ht_ge
        calc (k : ℝ) ^ (-((tCrit n : ℝ) - 11) / 2)
            ≤ (k : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
          _ ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hk2 (by norm_num)
          _ = 1 / 4 := by norm_num
      have hn_bd : 4 / (n : ℝ) ≤ 4 / 100000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hn)
      have hk_nn : 0 ≤ (k : ℝ) ^ (-((tCrit n : ℝ) - 11) / 2) := by positivity
      have hn_nn : 0 ≤ 4 / (n : ℝ) := by positivity
      nlinarith
    have hdom2 : (1 + (k : ℝ) ^ (-((tCrit n : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) *
        fFunc n k p H (tCrit n) (tCrit n) (tCrit n - 2) 0 2 ≤
        2 * fFunc n k p H (tCrit n) (tCrit n) (tCrit n - 2) 0 2 :=
      mul_le_mul_of_nonneg_right hcoeff (fFunc_nonneg hn_pos hk hp0 H _ _ _ _ _)
    have hpeak_le : 2 * fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 ≤
        2 * (k : ℝ) ^ (1 / 2 : ℝ) *
          fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
      have h1 : (2 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 2 : ℝ) := by
        linarith [Real.one_le_rpow hk1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_mul_of_nonneg_right h1 (fFunc_nonneg hn_pos hk hp0 _ _ _ _ _ _)
    calc ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ q.1 = tCrit n), f q
        ≤ (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) *
            ∑ q ∈ admissibleQuadsFinset (tCrit n) (tCrit n),
              fFunc n k p H (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 := hscale
      _ ≤ (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) *
            ((1 + (k : ℝ) ^ (-((tCrit n : ℝ) - 11) / 2)) * (1 + 4 / (n : ℝ)) *
              fFunc n k p H (tCrit n) (tCrit n) (tCrit n - 2) 0 2) :=
          mul_le_mul_of_nonneg_left hdom (by positivity)
      _ ≤ (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) *
            (2 * fFunc n k p H (tCrit n) (tCrit n) (tCrit n - 2) 0 2) :=
          mul_le_mul_of_nonneg_left hdom2 (by positivity)
      _ = 2 * ((Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) *
            fFunc n k p H (tCrit n) (tCrit n) (tCrit n - 2) 0 2) := by ring
      _ = 2 * fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
          rw [← fFunc_univ_eq_choose_mul hk p hH hdim htn]
      _ ≤ _ := hpeak_le
  have hpart_b : ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ ¬ q.1 = tCrit n), f q ≤
      3 * (k : ℝ) ^ (1 / 2 : ℝ) *
        fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 := by
    let B : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n))) ×ˢ
        (Finset.range (tCrit n)) ×ˢ (Finset.range (tCrit n)) ×ˢ ({0, 1, 2} : Finset ℕ)
    have hsub_B : (smallQuadFinset n).filter (fun q ↦ ¬ q.1 = tCrit n) ⊆ B := by
      intro ⟨l, i, j, d⟩ hq
      rw [Finset.mem_filter, mem_smallQuadFinset, mem_admissibleQuadsFinset,
        admissibleIndices_iff] at hq
      dsimp only at hq; rcases hq with ⟨⟨⟨htl, _, hji, hit, _, hd⟩, hl3⟩, hne⟩
      simp only [B, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨⟨by omega, Nat.le_floor hl3⟩, hit, hji.trans_lt hit, hd⟩
    have hB_eq : ∑ q ∈ B, f q =
        ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
          ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range (tCrit n),
            ∑ j ∈ Finset.range (i + 1), fFunc n k p Finset.univ (tCrit n) l i j d := by
      dsimp only [B]; rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; simp_rw [Finset.sum_product]
      have hswap1 :
          ∑ i ∈ Finset.range (tCrit n), ∑ j ∈ Finset.range (tCrit n),
              ∑ d ∈ ({0, 1, 2} : Finset ℕ), fFunc n k p Finset.univ (tCrit n) l i j d =
            ∑ i ∈ Finset.range (tCrit n), ∑ d ∈ ({0, 1, 2} : Finset ℕ),
              ∑ j ∈ Finset.range (tCrit n), fFunc n k p Finset.univ (tCrit n) l i j d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      have hit : i < tCrit n := Finset.mem_range.mp hi
      refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hjn ↦ ?_).symm
      rw [Finset.mem_range] at hj hjn
      exact fFunc_eq_zero_of_not_admissible hk hH_univ hdim_univ p fun h ↦ by
        have := (admissibleIndices_iff.mp h).2.2.1; omega
    have hj_bound : ∀ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
        ∀ d ∈ ({0, 1, 2} : Finset ℕ), ∀ i ∈ Finset.range (tCrit n),
          ∑ j ∈ Finset.range (i + 1), fFunc n k p Finset.univ (tCrit n) l i j d ≤
            fFunc n k p Finset.univ (tCrit n) l i (l - i - d) d *
              (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) := by
      intro l hl d _ i _
      have hl_lo : tCrit n + 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hl3 : (l : ℝ) ≤ 3 * Real.sqrt n :=
        ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hl).2).trans (Nat.floor_le (by positivity))
      by_cases hadm : ∃ j₀, admissibleIndices n (tCrit n) l i j₀ d
      · exact lem_sumdom_j hn hk hp0 hp hH_univ hdim_univ le_rfl hl3 hadm
      · have hzero : ∑ j ∈ Finset.range (i + 1), fFunc n k p Finset.univ (tCrit n) l i j d = 0 :=
          Finset.sum_eq_zero fun j _ ↦
            fFunc_eq_zero_of_not_admissible hk hH_univ hdim_univ p fun h ↦ hadm ⟨j, h⟩
        rw [hzero]; exact mul_nonneg (fFunc_nonneg hn_pos hk hp0 _ _ _ _ _ _) (by positivity)
    have hstep_j : ∑ q ∈ B, f q ≤
        (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
          ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
            ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range (tCrit n),
              fFunc n k p Finset.univ (tCrit n) l i (l - i - d) d := by
      rw [hB_eq]
      have h1 := Finset.sum_le_sum fun l hl ↦ Finset.sum_le_sum fun d hd ↦
        Finset.sum_le_sum fun i hi ↦ hj_bound l hl d hd i hi
      simp_rw [← Finset.sum_mul] at h1
      rwa [mul_comm _ (1 + (k : ℝ) ^ (-Real.sqrt n / 6))] at h1
    have hstep_i : ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
          ∑ d ∈ ({0, 1, 2} : Finset ℕ), ∑ i ∈ Finset.range (tCrit n),
            fFunc n k p Finset.univ (tCrit n) l i (l - i - d) d ≤
        (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
          ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
            ∑ d ∈ ({0, 1, 2} : Finset ℕ),
              fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - d) d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl_lo : tCrit n + 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hl3 : (l : ℝ) ≤ 3 * Real.sqrt n :=
        ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hl).2).trans (Nat.floor_le (by positivity))
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun d hd ↦
        lem_sumdom_i_part_a hn hk hp0 (by omega : tCrit n < l) hl3 hd
    have hstep_d : ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
          ∑ d ∈ ({0, 1, 2} : Finset ℕ),
            fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - d) d ≤
        (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
          ∑ l ∈ Finset.Icc (tCrit n + 1) (Nat.floor (3 * Real.sqrt n)),
            fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - tCrit n - 1) 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hl_lo : tCrit n + 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hl3 : (l : ℝ) ≤ 3 * Real.sqrt n :=
        ((Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hl).2).trans (Nat.floor_le (by positivity))
      exact lem_sumdom_d_part_a hn hk hp0 hp (by omega : tCrit n < l) hl3
    have hk_neg : (k : ℝ) ^ (-Real.sqrt n / 6) ≤ 1 / 8 :=
      (Real.rpow_le_rpow_of_exponent_le hk1
        (by linarith : -Real.sqrt n / 6 ≤ (-3 : ℝ))).trans
        ((Real.rpow_le_rpow_of_nonpos (by norm_num) hk2
          (by norm_num : (-3 : ℝ) ≤ 0)).trans_eq (by norm_num))
    have hcoef_le : (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) ^ 3 * 2 ≤ 3 := by
      have h1nn : 0 ≤ 1 + (k : ℝ) ^ (-Real.sqrt n / 6) := by positivity
      nlinarith [pow_two (1 + (k : ℝ) ^ (-Real.sqrt n / 6)),
        pow_three (1 + (k : ℝ) ^ (-Real.sqrt n / 6))]
    calc ∑ q ∈ (smallQuadFinset n).filter (fun q ↦ ¬ q.1 = tCrit n), f q
        ≤ ∑ q ∈ B, f q := Finset.sum_le_sum_of_subset_of_nonneg hsub_B fun q _ _ ↦ hf_nn q
      _ ≤ (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) ^ 3 *
            (2 * (k : ℝ) ^ (1 / 2 : ℝ) *
              fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2) := by
          have hstep := hstep_j.trans (mul_le_mul_of_nonneg_left
            (hstep_i.trans (mul_le_mul_of_nonneg_left
              (hstep_d.trans (mul_le_mul_of_nonneg_left (lem_sumdom_l hn hk hp0 hp)
                (by positivity)))
              (by positivity)))
            (by positivity))
          linarith [show (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) ^ 3 *
            (2 * (k : ℝ) ^ (1 / 2 : ℝ) *
              fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2) =
            (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) * ((1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
              ((1 + (k : ℝ) ^ (-Real.sqrt n / 6)) * (2 * (k : ℝ) ^ (1 / 2 : ℝ) *
                fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2))) by ring]
      _ = ((1 + (k : ℝ) ^ (-Real.sqrt n / 6)) ^ 3 * 2) *
            ((k : ℝ) ^ (1 / 2 : ℝ) *
              fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2) := by ring
      _ ≤ 3 * ((k : ℝ) ^ (1 / 2 : ℝ) *
            fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2) :=
          mul_le_mul_of_nonneg_right hcoef_le (mul_nonneg (by positivity)
            (fFunc_nonneg hn_pos hk hp0 _ _ _ _ _ _))
      _ = _ := by ring
  rw [← Finset.sum_filter_add_sum_filter_not (smallQuadFinset n) (fun q ↦ q.1 = tCrit n) f]
  linarith

/-- **Bound on peak quadruple term**:
for `100000 ≤ n`, `2 ≤ k`, and `0 < p`,
`fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 ≤
  (n.choose (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) * Phi n k p (tCrit n)`. -/
theorem claim_ffuncSmaller_Upboundcubeintspan {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) :
    fFunc n k p Finset.univ (tCrit n) (tCrit n) (tCrit n - 2) 0 2 ≤
      (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) * Phi n k p (tCrit n) := by
  have hn_pos : 0 < n := by omega
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have htn : tCrit n ≤ n := tCrit_le_self hn
  let t := tCrit n
  have hadm : admissibleIndices n t t (t - 2) 0 2 :=
    admissibleIndices_iff.mpr
      ⟨le_rfl, le_min (by omega) htn, by omega, by omega, by omega, by simp⟩
  have hU := U_count_of_adm hk (isProjection_univ n (by omega)) (projDim_univ hk) hadm
  have hind : (if t - 2 = 0 then (1 / 2 : ℝ) else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hind, show t - (t - 2) = 2 by omega, Nat.choose_self,
    show t - 2 + 0 + 2 - t = 0 by omega, Nat.choose_zero_right,
    show n + t - (t - 2) - 0 - 2 = n by omega] at hU
  simp only [Nat.cast_one, mul_one] at hU
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hfact : (Nat.choose t (t - 2) : ℝ) * ((t - 2).factorial : ℝ) = (t.factorial : ℝ) / 2 := by
    have hR : ((t.choose (t - 2) * 2 * (t - 2).factorial : ℕ) : ℝ) = (t.factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.choose_symm (by omega : 2 ≤ t), ← Nat.factorial_two]
        exact Nat.choose_mul_factorial_mul_factorial (by omega : 2 ≤ t))
    push_cast at hR; linarith
  have hcast : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have htwo : (2 : ℝ) ^ (-((t - 2 : ℕ) : ℝ) / 2) = 2 * (2 : ℝ) ^ (-(t : ℝ) / 2) := by
    rw [hcast, show -((t : ℝ) - 2) / 2 = -(t : ℝ) / 2 + 1 by ring, Real.rpow_add two_pos,
      Real.rpow_one]; ring
  have hp_pow : p ^ (((t - 2 : ℕ) : ℝ) / 2 + 1) * p = p ^ ((t : ℝ) / 2 + 1) := by
    rw [hcast, show ((t : ℝ) - 2) / 2 + 1 = ((t : ℝ) / 2 + 1) + (-1 : ℝ) by ring,
      Real.rpow_add hp0, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hp0.ne', mul_one]
  have hkm1 : ((k : ℝ) - 1) ^ 2 * ((k : ℝ) - 1) ^ (t - 2) = ((k : ℝ) - 1) ^ t := by
    rw [← pow_add, show 2 + (t - 2) = t by omega]
  have hk_pow : (k : ℝ) ^ n * (k : ℝ) ^ ((((t - 2 : ℕ) : ℝ) ^ 2 + 2 * ((t - 2 : ℕ) : ℝ)) / 4) =
      (k : ℝ) ^ (n - t) * (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) := by
    calc (k : ℝ) ^ n * (k : ℝ) ^ ((((t - 2 : ℕ) : ℝ) ^ 2 + 2 * ((t - 2 : ℕ) : ℝ)) / 4)
        = (k : ℝ) ^ (n - t) * ((k : ℝ) ^ t *
            (k : ℝ) ^ ((((t - 2 : ℕ) : ℝ) ^ 2 + 2 * ((t - 2 : ℕ) : ℝ)) / 4)) := by
          conv_lhs => rw [show n = (n - t) + t by omega, pow_add, mul_assoc]
      _ = (k : ℝ) ^ (n - t) * (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) := by
          congr 1; rw [← Real.rpow_natCast (k : ℝ) t, ← Real.rpow_add hk0, hcast]; congr 1; ring
  let rest : ℝ := p ^ ((t : ℝ) / 2 + 1) * (t.factorial : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 2) *
    ((k : ℝ) - 1) ^ t * (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4)
  have hrest_nn : 0 ≤ rest := by dsimp only [rest]; positivity
  have hpeak_eq : fFunc n k p Finset.univ t t (t - 2) 0 2 =
      (Nat.choose n t : ℝ) * (k : ℝ) ^ (n - t) * (cSeq n k (t - 2) * rest) := by
    rw [fFunc_def, hU, Phi_zero, Phi_def]
    calc _ = ↑(n.choose t) * cSeq n k (t - 2) * (p ^ ((↑(t - 2) : ℝ) / 2 + 1) * p) *
            (↑(t.choose (t - 2)) * ↑(t - 2).factorial) * (2 : ℝ) ^ (-(↑(t - 2) : ℝ) / 2) *
            ((↑k - 1) ^ 2 * (↑k - 1) ^ (t - 2)) *
            (↑k ^ n * ↑k ^ (((↑(t - 2) : ℝ) ^ 2 + 2 * ↑(t - 2)) / 4)) := by ring
      _ = ↑(n.choose t) * (k : ℝ) ^ (n - t) * (cSeq n k (t - 2) * rest) := by
          rw [hp_pow, hfact, htwo, hkm1, hk_pow]; dsimp only [rest]; ring
  have hPhi_eq : Phi n k p t = cSeq n k t * rest := by rw [Phi_def]; dsimp only [rest]; ring
  have hc_mono := cSeq_mono_of_one_le hn_pos hk (by omega : 1 ≤ t - 2) (by omega : t - 2 ≤ t)
  rw [hpeak_eq, hPhi_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_mono hrest_nn) (by positivity)

end TripleSumPart2AndPeak

section BottleneckAndSmallTerm

/-- **Explicit non-asymptotic bottleneck inequality**:
for `100000 ≤ n`, `2 ≤ k`, and `0 < p ≤ pLower n k`, `percolatesProb n k p` is bounded by the
critical-dimension `Phi` term plus the large-`ℓ` sum over `largeQuadFinset n`. -/
theorem lem_percolation_bottleneck_explicit {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp : (p : ℝ) ≤ pLower n k) :
    percolatesProb n k p ≤
      5 * (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ ((n : ℝ) - (tCrit n : ℝ) + 1 / 2) *
          Phi n k (p : ℝ) (tCrit n) +
        ∑ q ∈ largeQuadFinset n,
          fFunc n k (p : ℝ) Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have ht1 : 1 ≤ tCrit n := by linarith [tCrit_ge_630 hn]
  have htn : tCrit n ≤ n := tCrit_le_self hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 := lem_perc_unionbound_reformulation hk p ht1 htn
  let f : ℕ × ℕ × ℕ × ℕ → ℝ := fun q ↦
    fFunc n k (p : ℝ) Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2
  have h2 : ∑ q ∈ admissibleQuadsFinset n (tCrit n),
        (U_count n k Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2 : ℝ) *
          phiProb k p q.2.1 * phiProb k p q.2.2.1 ≤
      ∑ q ∈ admissibleQuadsFinset n (tCrit n), f q := by
    refine Finset.sum_le_sum fun q hq ↦ ?_
    rw [mem_admissibleQuadsFinset, admissibleIndices_iff] at hq
    rcases hq with ⟨_, _, hji, hit, _, _⟩
    dsimp only [f]; rw [fFunc_def]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (lem_probintspanupperbound hn hk hp0 hp hit.le)
        (Nat.cast_nonneg _))
      (lem_probintspanupperbound hn hk hp0 hp (hji.trans_lt hit).le)
      (phiProb_nonneg k p q.2.2.1)
      (mul_nonneg (Nat.cast_nonneg _) (Phi_pos (by omega) hk hp0 q.2.1).le)
  have hsplit : ∑ q ∈ admissibleQuadsFinset n (tCrit n), f q =
      ∑ q ∈ smallQuadFinset n, f q + ∑ q ∈ largeQuadFinset n, f q := by
    have hsm : smallQuadFinset n =
        (admissibleQuadsFinset n (tCrit n)).filter (fun q ↦ (q.1 : ℝ) ≤ 3 * Real.sqrt n) := by
      ext q; simp only [mem_smallQuadFinset, Finset.mem_filter]
    have hlg : largeQuadFinset n =
        (admissibleQuadsFinset n (tCrit n)).filter (fun q ↦ ¬ (q.1 : ℝ) ≤ 3 * Real.sqrt n) := by
      ext q; simp only [mem_largeQuadFinset, Finset.mem_filter, not_le]
    rw [hsm, hlg]
    exact (Finset.sum_filter_add_sum_filter_not (admissibleQuadsFinset n (tCrit n))
      (fun q ↦ (q.1 : ℝ) ≤ 3 * Real.sqrt n) f).symm
  have hsmall := (lem_triplesumdomination_part2 hn hk hp0 hp).trans
    (mul_le_mul_of_nonneg_left (claim_ffuncSmaller_Upboundcubeintspan hn hk hp0) (by positivity))
  have hpow_eq : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (n - tCrit n) =
      (k : ℝ) ^ ((n : ℝ) - (tCrit n : ℝ) + 1 / 2) := by
    rw [← Real.rpow_natCast (k : ℝ) (n - tCrit n), ← Real.rpow_add hk0, Nat.cast_sub htn]
    congr 1; ring
  have hsmall_eq : 5 * (k : ℝ) ^ (1 / 2 : ℝ) *
      ((Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ (n - tCrit n) * Phi n k (p : ℝ) (tCrit n)) =
      5 * (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ ((n : ℝ) - (tCrit n : ℝ) + 1 / 2) *
        Phi n k (p : ℝ) (tCrit n) := by
    calc _ = 5 * (Nat.choose n (tCrit n) : ℝ) *
            ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (n - tCrit n)) * Phi n k (p : ℝ) (tCrit n) := by
          ring
      _ = _ := by rw [hpow_eq]
  rw [hsmall_eq] at hsmall; linarith [h1.trans h2]

/-- **Percolation bottleneck lemma**:
for sequences `k n ≥ 2` and `0 < p n ≤ pLower n (k n)` eventually in `n`,
`percolatesProb n (k n) (p n)` is bounded by the `Phi` bottleneck term at `tCrit n` plus an
`o(1)` error term. -/
theorem lem_percolation_bottleneck (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    (p : ℕ → unitInterval) (hp0 : ∀ᶠ n in atTop, 0 < (p n : ℝ))
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ≤ pLower n (k n)) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      percolatesProb n (k n) (p n) ≤
        5 * (Nat.choose n (tCrit n) : ℝ) *
          (k n : ℝ) ^ ((n : ℝ) - (tCrit n : ℝ) + 1 / 2) *
          Phi n (k n) (p n : ℝ) (tCrit n) + err n := by
  refine ⟨fun n ↦ ∑ q ∈ largeQuadFinset n,
    fFunc n (k n) (p n : ℝ) Finset.univ (tCrit n) q.1 q.2.1 q.2.2.1 q.2.2.2,
    claim_expec_to_zero_largeterms k hk (fun n ↦ (p n : ℝ)) (hp0.and hp), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 100000, hk, hp0, hp] with n hn hk_n hp0_n hp_n
  exact lem_percolation_bottleneck_explicit hn hk_n hp0_n hp_n

/-- **Explicit uniform small-term bound**:
for `100000 ≤ n`, `2 ≤ k ≤ 2 ^ √n`, and `0 < p ≤ pLower n k`,
`n.choose (tCrit n) * k ^ (n - tCrit n + 1/2) * Phi n k p (tCrit n) ≤
  1000 * 2 ^ (1/2) * 2 ^ (-√n / 4)`. -/
theorem lem_expec_to_zero_smallterm_uniform {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    (hk_ub : (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) :
    (Nat.choose n (tCrit n) : ℝ) * (k : ℝ) ^ ((n : ℝ) - (tCrit n : ℝ) + 1 / 2) *
        Phi n k p (tCrit n) ≤
      1000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) := by
  have hn_pos : 0 < n := by omega
  let t := tCrit n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkm1_nn : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hkm1_le : (k : ℝ) - 1 ≤ k := by linarith
  have hc_le : cSeq n k t ≤ 1000 := cSeq_le_1000 (by omega) hk le_rfl
  have hdesc : (Nat.choose n t : ℝ) * (t.factorial : ℝ) ≤ (n : ℝ) ^ t := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n t)
  have hp_pow : p ^ ((t : ℝ) / 2 + 1) ≤ (n : ℝ) ^ (-(t : ℝ) - 2) *
      (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1)) := by
    calc p ^ ((t : ℝ) / 2 + 1)
        ≤ (pLower n k) ^ ((t : ℝ) / 2 + 1) := Real.rpow_le_rpow hp0.le hp (by positivity)
      _ = ((n : ℝ) ^ (-2 : ℝ)) ^ ((t : ℝ) / 2 + 1) *
            ((k : ℝ) ^ (-2 * Real.sqrt n + 1)) ^ ((t : ℝ) / 2 + 1) := by
          rw [pLower_def, Real.mul_rpow (by positivity) (by positivity)]
      _ = (n : ℝ) ^ (-(t : ℝ) - 2) * (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1)) := by
          rw [← Real.rpow_mul hn0.le, ← Real.rpow_mul hk0.le]; congr 2; ring
  have hn_pow :
      ((Nat.choose n t : ℝ) * (t.factorial : ℝ)) * (n : ℝ) ^ (-(t : ℝ) - 2) ≤ 1 / 2 := by
    have h1 : ((Nat.choose n t : ℝ) * (t.factorial : ℝ)) * (n : ℝ) ^ (-(t : ℝ) - 2) ≤
        (n : ℝ) ^ (-2 : ℝ) := by
      calc _ ≤ (n : ℝ) ^ t * (n : ℝ) ^ (-(t : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right hdesc (by positivity)
        _ = (n : ℝ) ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast (n : ℝ) t, ← Real.rpow_add hn0]; congr 1; ring
    have h2 : (n : ℝ) ^ (-2 : ℝ) ≤ (100000 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hn) (by norm_num)
    exact h1.trans (h2.trans (by norm_num))
  have hg_le : ((n : ℝ) - (t : ℝ) + 1 / 2) + (t : ℝ) + (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) +
      ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1)) ≤ 3 / 4 := by
    have ht_lo := two_sqrt_sub_three_lt_tCrit hn; have ht_hi := tCrit_le_real hn
    have hsq : ((t : ℝ) - (2 * Real.sqrt n - 2)) ^ 2 ≤ 1 := by
      have ha : -1 ≤ (t : ℝ) - (2 * Real.sqrt n - 2) := by linarith
      have hb : (t : ℝ) - (2 * Real.sqrt n - 2) ≤ 0 := by linarith
      nlinarith
    have hid : 4 * (((n : ℝ) - (t : ℝ) + 1 / 2) + (t : ℝ) +
        (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) + ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1))) =
        ((t : ℝ) - (2 * Real.sqrt n - 2)) ^ 2 + 2 + 4 * ((n : ℝ) - Real.sqrt n ^ 2) := by ring
    rw [Real.sq_sqrt hn0.le, sub_self, mul_zero, add_zero] at hid; linarith
  have hk_pow : (k : ℝ) ^ ((n : ℝ) - (t : ℝ) + 1 / 2) * ((k : ℝ) - 1) ^ t *
      (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) *
      (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1)) ≤
        (2 : ℝ) ^ (3 * Real.sqrt n / 4) := by
    have hkm1_pow : ((k : ℝ) - 1) ^ t ≤ (k : ℝ) ^ (t : ℝ) := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hkm1_nn hkm1_le t
    calc (k : ℝ) ^ ((n : ℝ) - (t : ℝ) + 1 / 2) * ((k : ℝ) - 1) ^ t *
          (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) *
          (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1))
        ≤ (k : ℝ) ^ ((n : ℝ) - (t : ℝ) + 1 / 2) * (k : ℝ) ^ (t : ℝ) *
            (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) *
            (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1)) := by gcongr
      _ = (k : ℝ) ^ (((n : ℝ) - (t : ℝ) + 1 / 2) + (t : ℝ) +
            (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) +
            ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1))) := by
          rw [← Real.rpow_add hk0, ← Real.rpow_add hk0, ← Real.rpow_add hk0]
      _ ≤ (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk1 hg_le
      _ ≤ ((2 : ℝ) ^ Real.sqrt n) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow hk0.le hk_ub (by norm_num)
      _ = (2 : ℝ) ^ (3 * Real.sqrt n / 4) := by rw [← Real.rpow_mul zero_le_two]; congr 1; ring
  have htwo_pow : (2 : ℝ) ^ (-(t : ℝ) / 2) * (2 : ℝ) ^ (3 * Real.sqrt n / 4) ≤
      2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) := by
    have hexp : -(t : ℝ) / 2 + 3 * Real.sqrt n / 4 ≤ (-Real.sqrt n / 4 + 1 / 2) + 1 := by
      linarith [two_sqrt_sub_three_lt_tCrit hn]
    calc (2 : ℝ) ^ (-(t : ℝ) / 2) * (2 : ℝ) ^ (3 * Real.sqrt n / 4)
        = (2 : ℝ) ^ (-(t : ℝ) / 2 + 3 * Real.sqrt n / 4) := (Real.rpow_add two_pos _ _).symm
      _ ≤ (2 : ℝ) ^ ((-Real.sqrt n / 4 + 1 / 2) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one]; ring
  rw [Phi_def]
  calc (Nat.choose n t : ℝ) * (k : ℝ) ^ ((n : ℝ) - (t : ℝ) + 1 / 2) *
        (cSeq n k t * p ^ ((t : ℝ) / 2 + 1) * (t.factorial : ℝ) *
          (2 : ℝ) ^ (-(t : ℝ) / 2) * ((k : ℝ) - 1) ^ t *
          (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4))
      ≤ cSeq n k t * ((Nat.choose n t : ℝ) * (t.factorial : ℝ) *
          ((n : ℝ) ^ (-(t : ℝ) - 2) * (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1)))) *
          ((2 : ℝ) ^ (-(t : ℝ) / 2) * ((k : ℝ) ^ ((n : ℝ) - (t : ℝ) + 1 / 2) *
            ((k : ℝ) - 1) ^ t * (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4))) := by
          have hc_nn := (cSeq_pos hn_pos hk t).le
          refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp_pow (by positivity)) hc_nn)
            (by positivity))
          ring
    _ = cSeq n k t * (((Nat.choose n t : ℝ) * (t.factorial : ℝ) * (n : ℝ) ^ (-(t : ℝ) - 2)) *
          ((2 : ℝ) ^ (-(t : ℝ) / 2) * ((k : ℝ) ^ ((n : ℝ) - (t : ℝ) + 1 / 2) *
            ((k : ℝ) - 1) ^ t * (k : ℝ) ^ (((t : ℝ) ^ 2 + 2 * (t : ℝ)) / 4) *
            (k : ℝ) ^ ((-2 * Real.sqrt n + 1) * ((t : ℝ) / 2 + 1))))) := by ring
    _ ≤ 1000 * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(t : ℝ) / 2) * (2 : ℝ) ^ (3 * Real.sqrt n / 4))) := by
          have hc_nn := (cSeq_pos hn_pos hk t).le; gcongr
    _ ≤ 1000 * ((1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htwo_pow (by norm_num))
            (by norm_num)
    _ = 1000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) := by ring

private lemma tendsto_two_pow_neg_sqrt_div_4 :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-Real.sqrt n / 4)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨16 * m ^ 2, fun n hn ↦ ?_⟩
  have h4m : (4 * m : ℝ) ≤ Real.sqrt n := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [show (4 * m : ℝ) ^ 2 = ((16 * m ^ 2 : ℕ) : ℝ) by push_cast; ring]
    exact_mod_cast hn
  have hpow : (2 : ℝ) ^ (-Real.sqrt n / 4) ≤ (1 / 2 : ℝ) ^ m :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith : -Real.sqrt n / 4 ≤ -(m : ℝ))).trans_eq
      (by rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow, one_div])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hpow.trans_lt hm

/-- **Vanishing of critical-dimension bottleneck term**:
for sequences `2 ≤ k n ≤ 2 ^ √n` and `0 < p n ≤ pLower n (k n)` eventually in `n`, the
bottleneck expectation term tends to `0`. -/
theorem lem_expec_to_zero_smallterm (k : ℕ → ℕ) (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    (hk_ub : ∀ᶠ n in atTop, (k n : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n) (p : ℕ → ℝ)
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ pLower n (k n)) :
    Tendsto (fun n ↦ (Nat.choose n (tCrit n) : ℝ) *
      (k n : ℝ) ^ ((n : ℝ) - (tCrit n : ℝ) + 1 / 2) * Phi n (k n) (p n) (tCrit n))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4))
      atTop (𝓝 0) := by
    simpa using tendsto_two_pow_neg_sqrt_div_4.const_mul (1000 * (2 : ℝ) ^ (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hk, hp] with n hn hk_n hp_n
    have hPhi := (Phi_pos hn hk_n hp_n.1 (tCrit n)).le; positivity
  · filter_upwards [Filter.eventually_ge_atTop 100000, hk, hk_ub, hp]
      with n hn hk_n hkub_n hp_n
    exact lem_expec_to_zero_smallterm_uniform hn hk_n hkub_n hp_n.1 hp_n.2

end BottleneckAndSmallTerm

section MainThreshold

private lemma percolatesProb_zero {n k : ℕ} (hk : 1 ≤ k) :
    percolatesProb n k 0 = 0 := by
  classical
  rw [percolatesProb_def, bernoulliHomMeasure_zero, Measure.real,
    Measure.dirac_apply' _ (Set.Countable.measurableSet (Set.to_countable _))]
  have hnot : (fun _ : Fin n → Fin k ↦ false) ∉
      percolatesEvent (uniformHammingGraph n k) 2 := by
    intro hperc
    rw [mem_percolatesEvent, isNeighborPercolating_iff_bpClosure_eq_univ] at hperc
    have hemp : infectedSet (fun _ : Fin n → Fin k ↦ false) = ∅ := by
      ext v; simp [mem_infectedSet]
    have hcl : bpClosure (uniformHammingGraph n k) 2 (∅ : Finset (Fin n → Fin k)) = ∅ :=
      isBpClosed_iff.mp (isBpClosed_iff_forall_lt.mpr fun _ _ ↦ by simp)
    rw [hemp, hcl] at hperc
    have hv : (fun _ : Fin n ↦ (⟨0, hk⟩ : Fin k)) ∈ (∅ : Finset (Fin n → Fin k)) :=
      hperc ▸ Finset.mem_univ _
    exact Finset.notMem_empty _ hv
  simp [Set.indicator_of_notMem hnot]

/-- The explicit error bound `errLower n` tends to `0` as `n → ∞`. -/
theorem tendsto_errLower : Tendsto errLower atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ 5000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4))
      atTop (𝓝 0) := by
    simpa using tendsto_two_pow_neg_sqrt_div_4.const_mul (5000 * (2 : ℝ) ^ (1 / 2 : ℝ))
  have h2 : Tendsto (fun n : ℕ ↦ 3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12))
      atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ 3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12)) =
        fun n : ℕ ↦ (3 * 1000 ^ 2 : ℝ) * ((n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12)) := by
      ext n; ring
    rw [heq]
    simpa using tendsto_cube_mul_two_pow_neg_div_12.const_mul (3 * 1000 ^ 2 : ℝ)
  have hadd := h1.add h2
  rw [add_zero] at hadd
  have herr : errLower = fun n : ℕ ↦
      5000 * (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-Real.sqrt n / 4) +
        3 * 1000 ^ 2 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(n : ℝ) / 12) := funext errLower_def
  rw [herr]
  simpa using hadd

/-- **Explicit lower-threshold percolation upper bound**: for `4000000 ≤ n`, `2 ≤ k ≤ 2 ^ √n`,
and `p ≤ pLower n k` (including `p = 0`), `percolatesProb n k p ≤ errLower n`. -/
theorem percolatesProb_le_of_pLower {n k : ℕ} (hn : 4000000 ≤ n) (hk : 2 ≤ k)
    (hk_ub : (k : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n) {p : unitInterval} (hp : (p : ℝ) ≤ pLower n k) :
    percolatesProb n k p ≤ errLower n := by
  by_cases hp0 : (p : ℝ) = 0
  · have hp_eq : p = 0 := Subtype.ext hp0
    rw [hp_eq, percolatesProb_zero (by omega), errLower_def]; positivity
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
    have hbot := lem_percolation_bottleneck_explicit (by omega : 100000 ≤ n) hk hp_pos hp
    have hsmall := lem_expec_to_zero_smallterm_uniform (by omega : 100000 ≤ n) hk hk_ub hp_pos hp
    have hlarge := claim_expec_to_zero_largeterms_uniform hn hk hp_pos hp
    rw [errLower_def]; linarith

/-- **Main lower-threshold theorem (`\label{thm:main:threshold}` (a))**:
for sequences `2 ≤ k n ≤ 2 ^ √n` and `(p n : ℝ) ≤ pLower n (k n)` (including `p n = 0`) eventually
in `n`, `percolatesProb n (k n) (p n) → 0` as `n → ∞`. -/
theorem thm_main_threshold_lower (k : ℕ → ℕ) (p : ℕ → unitInterval)
    (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    (hk_ub : ∀ᶠ n in atTop, (k n : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n)
    (hp : ∀ᶠ n in atTop, (p n : ℝ) ≤ pLower n (k n)) :
    Tendsto (fun n ↦ percolatesProb n (k n) (p n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_errLower ?_ ?_
  · filter_upwards with n; rw [percolatesProb_def]; exact measureReal_nonneg
  · filter_upwards [Filter.eventually_ge_atTop 4000000, hk, hk_ub, hp]
      with n hn hk_n hkub_n hp_n
    exact percolatesProb_le_of_pLower hn hk_n hkub_n hp_n

end MainThreshold

end Papers.arxiv_2406_13341
