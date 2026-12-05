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

public import Papers.arxiv_2406_13341.LowerCount

/-!
# Sum Domination Inequalities for Lower-Bound Candidate Quadruples

Formalizes the three index-domination lemmas from Section 5 of Kang, Missethan, and Schmid
(*Bootstrap percolation on the high-dimensional Hamming graph*, `arXiv:2406.13341v1`):

1. **`lem_sumdom_j`**: domination of the sum over `j ≤ i` by
   `j* = l - i - d`.
2. **`lem_sumdom_i_part_a` & `lem_sumdom_i_part_b`** (`\label{lem:sumdom:i}` (a)–(b)):
   domination of the diagonal sum over `i` for `t_* < l ≤ 3√n` and `15 ≤ m ≤ t_*`, `l = m`.
3. **`lem_sumdom_d_part_a` & `lem_sumdom_d_part_b`** (`\label{lem:sumdom:d}` (a)–(b)):
   domination of the sum over `d ∈ {0, 1, 2}` by the `d = 2` term.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2406_13341

section Helpers

private lemma projDim_univ {n k : ℕ} (hk : 2 ≤ k) :
    projDim (Finset.univ : Finset (Fin n → Fin k)) = n := by
  have h : (Finset.univ : Finset (Fin n → Fin k)) =
      projSubcube Finset.univ (fun _ ↦ ⟨0, by omega⟩) := by ext x; simp
  rw [h, projDim_projSubcube hk, Finset.card_univ, Fintype.card_fin]

private lemma sqrt_ge_316 {n : ℕ} (hn : 100000 ≤ n) : (316 : ℝ) ≤ Real.sqrt n := by
  have : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.le_sqrt_of_sq_le (by norm_num; linarith)

private lemma three_sqrt_le_cast {n : ℕ} (hn : 100000 ≤ n) : 3 * Real.sqrt n ≤ (n : ℝ) := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt hn0]; nlinarith :
    (3 * Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2)
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hn0] at h

private lemma tCrit_ge_630 {n : ℕ} (hn : 100000 ≤ n) : 630 ≤ tCrit n := by
  have hf : 632 ≤ Nat.floor (2 * Real.sqrt n) :=
    Nat.le_floor (by norm_num; linarith [sqrt_ge_316 hn])
  rw [tCrit_def]; omega

private lemma tCrit_le_real {n : ℕ} (hn : 100000 ≤ n) : (tCrit n : ℝ) ≤ 2 * Real.sqrt n - 2 := by
  have hge := tCrit_ge_630 hn; rw [tCrit_def] at hge ⊢
  have hf : (Nat.floor (2 * Real.sqrt n) : ℝ) ≤ 2 * Real.sqrt n := Nat.floor_le (by positivity)
  rw [Nat.cast_sub (by omega)]; norm_num; linarith

private lemma two_sqrt_sub_three_lt_tCrit {n : ℕ} (hn : 100000 ≤ n) :
    2 * Real.sqrt n - 3 < (tCrit n : ℝ) := by
  have hge := tCrit_ge_630 hn; rw [tCrit_def] at hge ⊢
  have hlt := Nat.lt_floor_add_one (2 * Real.sqrt n)
  rw [Nat.cast_sub (by omega)]; norm_num; linarith

private lemma nat_linear_le_two_pow {m : ℕ} (hm : 10 ≤ m) : 60 * (m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h2m : 60 ≤ 2 ^ m := (Nat.le_mul_of_pos_right 60 (Nat.succ_pos m)).trans ih
    calc 60 * (m + 1 + 1) = 60 * (m + 1) + 60 := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h2m
      _ = 2 ^ (m + 1) := by ring

private lemma two_mul_sqrt_le_pow_div_30 {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) :
    2 * Real.sqrt n ≤ (k : ℝ) ^ (Real.sqrt n / 30) := by
  let x := Real.sqrt n; let m := Nat.floor (x / 30)
  have hx : 316 ≤ x := sqrt_ge_316 hn
  have hm10 : 10 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm_lt : x / 30 < (m : ℝ) + 1 := Nat.lt_floor_add_one (x / 30)
  have hlin : 2 * x ≤ (2 : ℝ) ^ (m : ℝ) := by
    have hnat : (60 * (m + 1) : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast nat_linear_le_two_pow hm10
    linarith
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  exact hlin.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Nat.floor_le (by positivity))).trans (Real.rpow_le_rpow (by norm_num) hk2 (by positivity)))

private lemma nat_choose_succ_sub_mul {n d : ℕ} (hd : d ≤ n) :
    (n + 1 - d) * (n + 1).choose d = (n + 1) * n.choose d := by
  cases d with
  | zero => simp
  | succ k =>
    have h3 : (n - k) * n.choose k = (k + 1) * n.choose (k + 1) := by
      rw [Nat.mul_comm _ (n.choose k), ← Nat.choose_succ_right_eq n k, Nat.mul_comm]
    rw [show n + 1 - (k + 1) = n - k by omega, Nat.choose_succ_succ, Nat.mul_add, h3,
      ← Nat.add_mul, show k + 1 + (n - k) = n + 1 by omega]

private lemma U_count_of_adm {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    (hadm : admissibleIndices m t l i j d) :
    (U_count n k H t l i j d : ℝ) =
      (m.choose l : ℝ) * (l.choose i : ℝ) * ((l - i).choose d : ℝ) *
        (i.choose (i + j + d - l) : ℝ) * (k : ℝ) ^ (m + l - i - j - d) *
        ((k : ℝ) - 1) ^ d * (if i = j then (1 / 2 : ℝ) else 1) := by
  rw [lem_U_count hk hH hdim, ite_eq_left_iff.mpr fun h ↦ (h hadm).elim, mul_one]

private lemma fFunc_nonneg {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (H : Finset (Fin n → Fin k)) (t l i j d : ℕ) : 0 ≤ fFunc n k p H t l i j d := by
  rw [fFunc_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Phi_pos hn hk hp0 i).le)
    (Phi_pos hn hk hp0 j).le

private lemma fFunc_eq_zero_of_not_admissible {n k m t l i j d : ℕ} (hk : 2 ≤ k)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H) (hdim : projDim H = m)
    (p : ℝ) (hnot : ¬ admissibleIndices m t l i j d) :
    fFunc n k p H t l i j d = 0 := by
  rw [fFunc_def, lem_U_count hk hH hdim, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]; ring

private lemma fFunc_pos_of_admissible {n k m t l i j d : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) (hadm : admissibleIndices m t l i j d) :
    0 < fFunc n k p H t l i j d := by
  rcases (admissibleIndices_iff).mp hadm with ⟨_, hl_min, hji, _, hidl, hd_mem⟩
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
  rw [fFunc_def, U_count_of_adm hk hH hdim hadm]; positivity

private lemma sum_geom_nine_tenths {g : ℕ → ℝ} {M : ℕ} (hM : 1 ≤ M)
    (hnn : ∀ i ≤ M, 0 ≤ g i)
    (hratio : ∀ i, 1 ≤ i → i ≤ M → g (i - 1) ≤ (9 / 10 : ℝ) * g i) :
    ∑ i ∈ Finset.range (M + 1), g i ≤ g M + 10 * g (M - 1) := by
  have hsub : ∀ K ≤ M - 1, ∑ i ∈ Finset.range (K + 1), g i ≤ 10 * g K := by
    intro K hKM
    induction K with
    | zero => rw [Finset.sum_range_one]; linarith [hnn 0 (by omega)]
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have hK := ih (by omega)
      have hstep := hratio (K + 1) (Nat.succ_pos K) (by omega)
      rw [Nat.add_sub_cancel] at hstep; linarith
  have h1 := hsub (M - 1) le_rfl; rw [show M - 1 + 1 = M by omega] at h1
  conv_lhs => rw [show M = (M - 1) + 1 by omega, Finset.sum_range_succ]
  rw [show M - 1 + 1 = M by omega] at *; linarith

end Helpers

section SumDomJ

private lemma fFunc_succ_j_div_le {n k m t l i j d : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) (hdim : projDim H = m)
    (hadm_j : admissibleIndices m t l i j d) (hji : j < i) :
    fFunc n k p H t l i (j + 1) d / fFunc n k p H t l i j d ≤
      (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) *
        (((j : ℝ) + 1) * ((l : ℝ) - j - d) / ((n : ℝ) * ((j : ℝ) + 1 + i + d - l))) := by
  have hn_pos : 0 < n := by omega
  rcases (admissibleIndices_iff).mp hadm_j with ⟨htl, hl_min, _, hit, hidl, hd_mem⟩
  have hlm : l ≤ m := hl_min.trans (min_le_right _ _)
  have hl_span : l ≤ i + j + d := hl_min.trans (min_le_left _ _)
  have hadm_j1 : admissibleIndices m t l i (j + 1) d :=
    admissibleIndices_iff.mpr ⟨htl, le_min (by omega) hlm, by omega, hit, hidl, hd_mem⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hphi_i := Phi_pos hn_pos hk hp0 i; have hphi_j := Phi_pos hn_pos hk hp0 j
  let r := i + j + d - l
  have hr_def : i + j + d - l = r := rfl
  have hr1 : i + (j + 1) + d - l = r + 1 := by omega
  have hcr : (i.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hr1_real : (r : ℝ) + 1 = (j : ℝ) + 1 + i + d - l := by
    dsimp only [r]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hden_pos : 0 < (j : ℝ) + 1 + i + d - l := by rw [← hr1_real]; positivity
  have hjd_real : (j : ℝ) + d ≤ l := by exact_mod_cast (show j + d ≤ l by omega)
  have hnum_nn : 0 ≤ (l : ℝ) - j - d := by linarith
  have hchoose_ratio : (i.choose (r + 1) : ℝ) / (i.choose r : ℝ) =
      ((l : ℝ) - j - d) / ((j : ℝ) + 1 + i + d - l) := by
    have hreal : (i.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
        (i.choose r : ℝ) * ((i - r : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq i r
    have hir_real : ((i - r : ℕ) : ℝ) = (l : ℝ) - j - d := by
      rw [show i - r = l - j - d by omega, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    rw [div_eq_div_iff hcr hden_pos.ne', ← hir_real, ← hr1_real]; linarith
  have hpow_ratio : (k : ℝ) ^ (m + l - i - (j + 1) - d) / (k : ℝ) ^ (m + l - i - j - d) =
      1 / k := by
    have hsub : m + l - i - j - d = (m + l - i - (j + 1) - d) + 1 := by
      have := hidl.trans hlm; omega
    rw [hsub, pow_succ]
    field_simp [(by positivity : (k : ℝ) ^ (m + l - i - (j + 1) - d) ≠ 0), hk0.ne']
  have hU_ratio : (U_count n k H t l i (j + 1) d : ℝ) / (U_count n k H t l i j d : ℝ) ≤
      ((l : ℝ) - j - d) / ((k : ℝ) * ((j : ℝ) + 1 + i + d - l)) := by
    have hind_j : (if i = j then (1 / 2 : ℝ) else 1) = 1 := ite_eq_right_iff.mpr fun h ↦ by omega
    rw [U_count_of_adm hk hH hdim hadm_j1, U_count_of_adm hk hH hdim hadm_j, hind_j, hr1, hr_def]
    have hc1 : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hlm).ne'
    have hc2 : (l.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc3 : ((l - i).choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hkm1 : ((k : ℝ) - 1) ^ d ≠ 0 := by positivity
    have hkpow : (k : ℝ) ^ (m + l - i - j - d) ≠ 0 := by positivity
    calc _ = ((i.choose (r + 1) : ℝ) / (i.choose r : ℝ)) *
            ((k : ℝ) ^ (m + l - i - (j + 1) - d) / (k : ℝ) ^ (m + l - i - j - d)) *
            (if i = j + 1 then (1 / 2 : ℝ) else 1) := by
          field_simp [hc1, hc2, hc3, hkm1, hkpow, hcr]
      _ = ((l : ℝ) - j - d) / ((k : ℝ) * ((j : ℝ) + 1 + i + d - l)) *
            (if i = j + 1 then (1 / 2 : ℝ) else 1) := by
          rw [hchoose_ratio, hpow_ratio, div_mul_div_comm, mul_one, mul_comm _ (k : ℝ)]
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg hnum_nn (mul_nonneg hk0.le hden_pos.le))
            (by split_ifs <;> norm_num)
  have hPhi_ratio := lem_ratio_Phi_estimate (by omega : 225 ≤ n) hk hp0 hp j
  have hf_eq : fFunc n k p H t l i (j + 1) d / fFunc n k p H t l i j d =
      ((U_count n k H t l i (j + 1) d : ℝ) / (U_count n k H t l i j d : ℝ)) *
        (Phi n k p (j + 1) / Phi n k p j) := by
    have hU_ne : (U_count n k H t l i j d : ℝ) ≠ 0 := by
      have hpos := fFunc_pos_of_admissible hn_pos hk hp0 hH hdim hadm_j
      intro h0; rw [fFunc_def, h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
    rw [fFunc_def, fFunc_def]; field_simp [hU_ne, hphi_i.ne', hphi_j.ne']
  rw [hf_eq]
  refine (mul_le_mul hU_ratio (by simpa [Nat.cast_add, Nat.cast_one] using hPhi_ratio)
    (div_nonneg (Phi_pos hn_pos hk hp0 (j + 1)).le hphi_j.le)
    (div_nonneg hnum_nn (mul_nonneg hk0.le hden_pos.le))).trans_eq ?_
  have hrpow : (1 / (k : ℝ)) * (k : ℝ) ^ (((j : ℝ) + 5 - 2 * Real.sqrt n) / 2) =
      (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
    rw [one_div, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk0]; congr 1; ring
  rw [← hrpow]; field_simp [hk0.ne', hn0.ne', hden_pos.ne']

private lemma sumdom_j_num_le {n l j d : ℕ} (hn : 100000 ≤ n) (hj1 : j + 1 ≤ tCrit n)
    (hl3 : (l : ℝ) ≤ 3 * Real.sqrt n) (hjd : j + d ≤ l) :
    ((j : ℝ) + 1) * ((l : ℝ) - j - d) ≤ 6 * n := by
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hj1_le : (j : ℝ) + 1 ≤ 2 * Real.sqrt n := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ tCrit n := by exact_mod_cast hj1
    push_cast at h1; linarith [tCrit_le_real hn]
  have hjdR : (j : ℝ) + d ≤ l := by exact_mod_cast hjd
  calc ((j : ℝ) + 1) * ((l : ℝ) - j - d) ≤ (2 * Real.sqrt n) * (3 * Real.sqrt n) :=
        mul_le_mul hj1_le (by linarith [show (0 : ℝ) ≤ (j : ℝ) + d by positivity])
          (by linarith) (by positivity)
    _ = 6 * n := by
        rw [show 2 * Real.sqrt n * (3 * Real.sqrt n) = 6 * Real.sqrt n ^ 2 by ring,
          Real.sq_sqrt hn0]

private lemma fFunc_succ_j_div_le_six {n k m t l i j d : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) (hdim : projDim H = m) (ht_crit : t ≤ tCrit n)
    (hl3 : (l : ℝ) ≤ 3 * Real.sqrt n)
    (hadm_j : admissibleIndices m t l i j d) (hji : j < i) :
    fFunc n k p H t l i (j + 1) d / fFunc n k p H t l i j d ≤
      6 * (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) := by
  rcases (admissibleIndices_iff).mp hadm_j with ⟨_, hl_min, _, hit, _, _⟩
  have hl_span : l ≤ i + j + d := hl_min.trans (min_le_left _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnum_le := sumdom_j_num_le hn (by omega : j + 1 ≤ tCrit n) hl3 (by omega : j + d ≤ l)
  have hspanR : (l : ℝ) ≤ (i : ℝ) + j + d := by exact_mod_cast hl_span
  have hfrac_le : ((j : ℝ) + 1) * ((l : ℝ) - j - d) /
      ((n : ℝ) * ((j : ℝ) + 1 + i + d - l)) ≤ 6 :=
    (div_le_div₀ (by positivity) hnum_le hn0
      (le_mul_of_one_le_right hn0.le (by linarith))).trans_eq (by field_simp [hn0.ne'])
  exact ((fFunc_succ_j_div_le hn hk hp0 hp hH hdim hadm_j hji).trans
    (mul_le_mul_of_nonneg_left hfrac_le (by positivity))).trans_eq (by ring)

private lemma fFunc_succ_j_le {n k m t l i j d : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) {H : Finset (Fin n → Fin k)}
    (hH : IsProjection n k H) (hdim : projDim H = m) (ht_crit : t ≤ tCrit n)
    (hl3 : (l : ℝ) ≤ 3 * Real.sqrt n)
    (hadm_j : admissibleIndices m t l i j d) (hji : j < i) :
    fFunc n k p H t l i (j + 1) d ≤ fFunc n k p H t l i j d := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt : 316 ≤ Real.sqrt n := sqrt_ge_316 hn
  have hf_pos := fFunc_pos_of_admissible (by omega) hk hp0 hH hdim hadm_j
  suffices hratio : fFunc n k p H t l i (j + 1) d / fFunc n k p H t l i j d ≤ 1 from
    (div_le_one hf_pos).mp hratio
  by_cases hj_le : (j : ℝ) ≤ 5 * Real.sqrt n / 3
  · have hpow := (Real.rpow_le_rpow_of_exponent_le hk1
      (by linarith : ((j : ℝ) + 3 - 2 * Real.sqrt n) / 2 ≤ -Real.sqrt n / 7)).trans
      ((Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hk2
        (by linarith : -Real.sqrt n / 7 ≤ 0)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : -Real.sqrt n / 7 ≤ -3)).trans_eq
        (by norm_num : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8)))
    linarith [fFunc_succ_j_div_le_six hn hk hp0 hp hH hdim ht_crit hl3 hadm_j hji]
  · have hj_gt : 5 * Real.sqrt n / 3 < j := lt_of_not_ge hj_le
    rcases (admissibleIndices_iff).mp hadm_j with ⟨_, _, _, hit, _, _⟩
    have hj1_lt : (j : ℝ) + 1 ≤ (tCrit n : ℝ) - 1 := by
      have hge := tCrit_ge_630 hn
      have hR : ((j + 1 : ℕ) : ℝ) ≤ ((tCrit n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j + 1 ≤ tCrit n - 1)
      rw [Nat.cast_sub (by omega)] at hR; push_cast at hR; linarith
    have hpow_le1 : (k : ℝ) ^ (((j : ℝ) + 3 - 2 * Real.sqrt n) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith [tCrit_le_real hn])
    have hden_ge : Real.sqrt n / 3 ≤ (j : ℝ) + 1 + i + d - l := by
      have h1 : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
      linarith [show (0 : ℝ) ≤ d by positivity]
    have hnum_le := sumdom_j_num_le hn (by omega : j + 1 ≤ tCrit n) hl3 (by omega : j + d ≤ l)
    have hfrac_le : ((j : ℝ) + 1) * ((l : ℝ) - j - d) /
        ((n : ℝ) * ((j : ℝ) + 1 + i + d - l)) ≤ 1 := by
      calc _ ≤ (6 * n) / ((n : ℝ) * (Real.sqrt n / 3)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity)
              (mul_le_mul_of_nonneg_left hden_ge hn0.le)
        _ = 18 / Real.sqrt n := by field_simp [hn0.ne', (by linarith : Real.sqrt n ≠ 0)]; ring
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have hjd : (j : ℝ) + d ≤ l := by exact_mod_cast (by omega : j + d ≤ l)
    exact (fFunc_succ_j_div_le hn hk hp0 hp hH hdim hadm_j hji).trans
      ((mul_le_mul hpow_le1 hfrac_le (div_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg hn0.le (by linarith))) zero_le_one).trans_eq (one_mul 1))

/-- **Sum domination over `j` (`\label{lem:sumdom:j}`, `eq:varyingj`)**:
for a projection `H` of dimension `m`, `t ≤ tCrit n`, `l ≤ 3√n`, and an admissible `(l, i, j₀, d)`,
the sum over `j ≤ i` is dominated by the `j* = l - i - d` term. -/
theorem lem_sumdom_j {n k m : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ pLower n k) {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) {t l i d : ℕ} (ht_crit : t ≤ tCrit n)
    (hl3 : (l : ℝ) ≤ 3 * Real.sqrt n) (hadm : ∃ j₀, admissibleIndices m t l i j₀ d) :
    ∑ j ∈ Finset.range (i + 1), fFunc n k p H t l i j d ≤
      fFunc n k p H t l i (l - i - d) d * (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) := by
  have hn_pos : 0 < n := by omega
  obtain ⟨j₀, hj₀⟩ := hadm
  obtain ⟨htl, hl_min, hj₀i, hit, hidl, hd_mem⟩ := (admissibleIndices_iff).mp hj₀
  have hlm : l ≤ m := hl_min.trans (min_le_right _ _)
  have hl_span₀ : l ≤ i + j₀ + d := hl_min.trans (min_le_left _ _)
  let jStar := l - i - d
  have hjStar_le : jStar ≤ i := by omega
  have hadm_star : admissibleIndices m t l i jStar d :=
    admissibleIndices_iff.mpr ⟨htl, le_min (by omega) hlm, hjStar_le, hit, hidl, hd_mem⟩
  have hzero_lt : ∀ j < jStar, fFunc n k p H t l i j d = 0 := fun j hj ↦
    fFunc_eq_zero_of_not_admissible hk hH hdim p fun h ↦ by
      have hspan := ((admissibleIndices_iff).mp h).2.1.trans (min_le_left _ _); omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  by_cases hj_eq : jStar = i
  · rw [Finset.sum_eq_single jStar
        (fun j hj _ ↦ hzero_lt j (by rw [Finset.mem_range] at hj; omega))
        fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim]
    exact le_mul_of_one_le_right (fFunc_nonneg hn_pos hk hp0 H t l i jStar d)
      (by linarith [show (0 : ℝ) ≤ (k : ℝ) ^ (-Real.sqrt n / 6) by positivity])
  · have hjStar_lt : jStar < i := lt_of_le_of_ne hjStar_le hj_eq
    have hdecr : ∀ j, jStar + 1 ≤ j → j ≤ i →
        fFunc n k p H t l i j d ≤ fFunc n k p H t l i (jStar + 1) d := by
      intro j hj1 hji; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj1; clear hj1
      induction r with
      | zero => simp
      | succ r ih =>
        have hadm_r : admissibleIndices m t l i (jStar + 1 + r) d :=
          admissibleIndices_iff.mpr ⟨htl, le_min (by omega) hlm, by omega, hit, hidl, hd_mem⟩
        exact (fFunc_succ_j_le hn hk hp0 hp hH hdim ht_crit hl3 hadm_r (by omega)).trans
          (ih (by omega))
    have hsum_le : ∑ j ∈ Finset.range (i + 1), fFunc n k p H t l i j d ≤
        fFunc n k p H t l i jStar d + (i : ℝ) * fFunc n k p H t l i (jStar + 1) d := by
      have h1 : ∑ j ∈ Finset.range (i + 1), fFunc n k p H t l i j d =
          ∑ j ∈ Finset.Ico jStar (i + 1), fFunc n k p H t l i j d :=
        (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
          fun j hj1 hj2 ↦ hzero_lt j (by
            rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega)).symm
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : jStar < i + 1)]
      have h2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico (jStar + 1) (i + 1)) ↦
        hdecr j (Finset.mem_Ico.mp hj).1 (by have := (Finset.mem_Ico.mp hj).2; omega)
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h2
      have hcard : ((i + 1 - (jStar + 1) : ℕ) : ℝ) ≤ i := by exact_mod_cast (by omega : _ ≤ i)
      linarith [h2.trans (mul_le_mul_of_nonneg_right hcard
        (fFunc_nonneg hn_pos hk hp0 H t l i (jStar + 1) d))]
    have hjStar_bound : (jStar : ℝ) ≤ 3 * Real.sqrt n / 2 := by
      have : (2 : ℝ) * jStar ≤ l := by exact_mod_cast (by omega : 2 * jStar ≤ l)
      linarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hsqrt : 316 ≤ Real.sqrt n := sqrt_ge_316 hn
    have h6_pow : (6 : ℝ) ≤ (k : ℝ) ^ (Real.sqrt n / 20 - 3 / 2) :=
      (by norm_num : (6 : ℝ) ≤ (2 : ℝ) ^ (3 : ℝ)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith : (3 : ℝ) ≤ Real.sqrt n / 20 - 3 / 2)).trans
          (Real.rpow_le_rpow (by norm_num) hk2 (by linarith)))
    have h6_le : 6 * (k : ℝ) ^ (((jStar : ℝ) + 3 - 2 * Real.sqrt n) / 2) ≤
        (k : ℝ) ^ (-Real.sqrt n / 5) :=
      (mul_le_mul h6_pow (Real.rpow_le_rpow_of_exponent_le hk1
        (by linarith : ((jStar : ℝ) + 3 - 2 * Real.sqrt n) / 2 ≤ (3 - Real.sqrt n / 2) / 2))
        (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hk0,
        show Real.sqrt n / 20 - 3 / 2 + (3 - Real.sqrt n / 2) / 2 = -Real.sqrt n / 5 by ring])
    have hf_star_pos := fFunc_pos_of_admissible hn_pos hk hp0 hH hdim hadm_star
    have hf1_le : fFunc n k p H t l i (jStar + 1) d ≤
        (k : ℝ) ^ (-Real.sqrt n / 5) * fFunc n k p H t l i jStar d := (div_le_iff₀ hf_star_pos).mp
      ((fFunc_succ_j_div_le_six hn hk hp0 hp hH hdim ht_crit hl3 hadm_star hjStar_lt).trans h6_le)
    have hi_le : (i : ℝ) ≤ 2 * Real.sqrt n := by
      have : (i : ℝ) ≤ tCrit n := by exact_mod_cast (by omega : i ≤ tCrit n)
      linarith [tCrit_le_real hn]
    have hi_pow : (i : ℝ) * (k : ℝ) ^ (-Real.sqrt n / 5) ≤ (k : ℝ) ^ (-Real.sqrt n / 6) :=
      ((mul_le_mul_of_nonneg_right hi_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (two_mul_sqrt_le_pow_div_30 hn hk) (by positivity))).trans_eq
        (by rw [← Real.rpow_add hk0,
          show Real.sqrt n / 30 + -Real.sqrt n / 5 = -Real.sqrt n / 6 by ring])
    have h_step : fFunc n k p H t l i jStar d + (i : ℝ) * fFunc n k p H t l i (jStar + 1) d ≤
        (1 + (i : ℝ) * (k : ℝ) ^ (-Real.sqrt n / 5)) * fFunc n k p H t l i jStar d := by
      linarith [mul_le_mul_of_nonneg_left hf1_le (by positivity : (0 : ℝ) ≤ i)]
    exact (hsum_le.trans h_step).trans
      ((mul_le_mul_of_nonneg_right (by linarith) hf_star_pos.le).trans_eq (mul_comm _ _))

end SumDomJ

section SumDomI

private lemma fFunc_diag_pred_div_le {n k m t l i d : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) (h1i : 1 ≤ i) (hit : i < t) (hidl : i + d ≤ l)
    (hadm_prev : admissibleIndices m t l (i - 1) (l - (i - 1) - d) d) :
    0 < fFunc n k p H t l i (l - i - d) d ∧
      fFunc n k p H t l (i - 1) (l - (i - 1) - d) d /
          fFunc n k p H t l i (l - i - d) d ≤
        (9 / 10 : ℝ) * (k : ℝ) ^ (-(((i : ℝ) - ((l - i - d : ℕ) : ℝ) - 2) / 2)) := by
  have hn_pos : 0 < n := by omega
  rcases (admissibleIndices_iff).mp hadm_prev with ⟨htl, hl_min, hjprev_le, _, _, hd_mem⟩
  have hlm : l ≤ m := hl_min.trans (min_le_right _ _)
  let jStar := l - i - d
  have hjStar_succ : l - (i - 1) - d = jStar + 1 := by omega
  have hjStar_le2 : jStar + 2 ≤ i := by omega
  have hadm_i : admissibleIndices m t l i jStar d :=
    admissibleIndices_iff.mpr ⟨htl, le_min (by omega) hlm, by omega, hit, hidl, hd_mem⟩
  have hf_pos := fFunc_pos_of_admissible hn_pos hk hp0 hH hdim hadm_i
  refine ⟨hf_pos, ?_⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hli_eq : l - (i - 1) = l - i + 1 := by omega
  have hl_i1_ne : ((l - i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hj1_ne : ((jStar : ℝ) + 1) ≠ 0 := by positivity
  have hcl_ne : (l.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hcli_ne : ((l - i).choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  have hchoose_l_ratio : (l.choose (i - 1) : ℝ) / (l.choose i : ℝ) =
      (i : ℝ) / ((l - i + 1 : ℕ) : ℝ) := by
    have h0 := Nat.choose_succ_right_eq l (i - 1); rw [show (i - 1) + 1 = i by omega] at h0
    have hreal : (l.choose i : ℝ) * i = (l.choose (i - 1) : ℝ) * ((l - i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show l.choose i * i = l.choose (i - 1) * (l - i + 1) by rwa [← hli_eq])
    rw [div_eq_div_iff hcl_ne hl_i1_ne]; linarith
  have hchoose_li_ratio : ((l - (i - 1)).choose d : ℝ) / ((l - i).choose d : ℝ) =
      ((l - i + 1 : ℕ) : ℝ) / ((jStar : ℝ) + 1) := by
    have h0 := nat_choose_succ_sub_mul (show d ≤ l - i by omega)
    rw [show l - i + 1 - d = jStar + 1 by omega] at h0
    have hreal : ((jStar : ℝ) + 1) * ((l - i + 1).choose d : ℝ) =
        ((l - i + 1 : ℕ) : ℝ) * ((l - i).choose d : ℝ) := by exact_mod_cast h0
    rw [hli_eq, div_eq_div_iff hcli_ne hj1_ne]; linarith
  have hU_ratio : (U_count n k H t l (i - 1) (jStar + 1) d : ℝ) /
      (U_count n k H t l i jStar d : ℝ) ≤ (i : ℝ) / ((jStar : ℝ) + 1) := by
    have hind_cur : (if i = jStar then (1 / 2 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ by omega
    rw [U_count_of_adm hk hH hdim (hjStar_succ ▸ hadm_prev), U_count_of_adm hk hH hdim hadm_i,
      show (i - 1) + (jStar + 1) + d - l = 0 by omega, show i + jStar + d - l = 0 by omega,
      show m + l - (i - 1) - (jStar + 1) - d = m by omega,
      show m + l - i - jStar - d = m by omega, Nat.choose_zero_right, Nat.choose_zero_right,
      hind_cur]
    have hc1 : (m.choose l : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hlm).ne'
    have hkm1 : ((k : ℝ) - 1) ^ d ≠ 0 := by positivity
    have hkm : (k : ℝ) ^ m ≠ 0 := by positivity
    calc _ = ((l.choose (i - 1) : ℝ) / (l.choose i : ℝ)) *
            (((l - (i - 1)).choose d : ℝ) / ((l - i).choose d : ℝ)) *
            (if i - 1 = jStar + 1 then (1 / 2 : ℝ) else 1) := by
          field_simp [hc1, hkm1, hkm, hcl_ne, hcli_ne]
      _ = ((i : ℝ) / ((jStar : ℝ) + 1)) * (if i - 1 = jStar + 1 then (1 / 2 : ℝ) else 1) := by
          rw [hchoose_l_ratio, hchoose_li_ratio]; field_simp [hl_i1_ne, hj1_ne]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)
  have hPhi_j := Phi_succ_div_eq hn_pos hk hp0 jStar
  have hPhi_i := Phi_succ_div_eq hn_pos hk hp0 (i - 1)
  rw [show (i - 1) + 1 = i by omega] at hPhi_i
  have hc_ratio : (cSeq n k (jStar + 1) / cSeq n k jStar) / (cSeq n k i / cSeq n k (i - 1)) ≤
      9 * Real.sqrt 2 / 10 :=
    (div_le_div_of_nonneg_left (div_nonneg (cSeq_pos hn_pos hk (jStar + 1)).le
      (cSeq_pos hn_pos hk jStar).le) zero_lt_one
      ((one_le_div (cSeq_pos hn_pos hk (i - 1))).mpr
        (cSeq_mono_of_one_le hn_pos hk (by omega : 1 ≤ i - 1) (by omega)))).trans
      ((div_one _).trans_le (cSeq_div_le (by omega : 225 ≤ n) hk jStar))
  have hPhi_i_pos := Phi_pos hn_pos hk hp0 i; have hPhi_ip_pos := Phi_pos hn_pos hk hp0 (i - 1)
  have hPhi_j_pos := Phi_pos hn_pos hk hp0 jStar
  have hPhi_j1_pos := Phi_pos hn_pos hk hp0 (jStar + 1)
  have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hi_ne : (i : ℝ) ≠ 0 := by positivity
  have hi1_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub h1i]; norm_num
  have hPhi_ratio_le :
      (Phi n k p (i - 1) * Phi n k p (jStar + 1)) / (Phi n k p i * Phi n k p jStar) ≤
        (9 / 10 : ℝ) * (((jStar : ℝ) + 1) / i) * (k : ℝ) ^ (-(((i : ℝ) - jStar - 2) / 2)) := by
    have hsplit : (Phi n k p (i - 1) * Phi n k p (jStar + 1)) / (Phi n k p i * Phi n k p jStar) =
        (Phi n k p (jStar + 1) / Phi n k p jStar) / (Phi n k p i / Phi n k p (i - 1)) := by
      field_simp [hPhi_i_pos.ne', hPhi_ip_pos.ne', hPhi_j_pos.ne']
    have hsqrt_p_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    have hci_ne : cSeq n k i / cSeq n k (i - 1) ≠ 0 :=
      div_ne_zero (cSeq_pos hn_pos hk i).ne' (cSeq_pos hn_pos hk (i - 1)).ne'
    have hpow2 : (k : ℝ) ^ ((2 * ((i : ℝ) - 1) + 3) / 4) ≠ 0 := by positivity
    have hpow_split :
        (k : ℝ) ^ ((2 * (jStar : ℝ) + 3) / 4) / (k : ℝ) ^ ((2 * ((i : ℝ) - 1) + 3) / 4) =
          (k : ℝ) ^ (-(((i : ℝ) - jStar - 2) / 2)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hk0, ← Real.rpow_add hk0]; congr 1; ring
    have hk_half : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt 2 :=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hk2 (by norm_num)).trans_eq
        (by rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div])
    have hc_prod : ((cSeq n k (jStar + 1) / cSeq n k jStar) /
        (cSeq n k i / cSeq n k (i - 1))) * (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 9 / 10 :=
      (mul_le_mul hc_ratio hk_half (by positivity) (by positivity)).trans_eq
        (by field_simp [hsqrt_2_ne])
    rw [hsplit, hPhi_j, hPhi_i, hi1_cast, show (i : ℝ) - 1 + 1 = i by ring,
      (div_eq_iff hpow2).mp hpow_split]
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_prod (by positivity)) (by positivity))
    field_simp [hsqrt_p_ne, hsqrt_2_ne, hk1.ne', hci_ne, hpow2, hi_ne]
  have hf_eq : fFunc n k p H t l (i - 1) (jStar + 1) d / fFunc n k p H t l i jStar d =
      ((U_count n k H t l (i - 1) (jStar + 1) d : ℝ) / (U_count n k H t l i jStar d : ℝ)) *
        ((Phi n k p (i - 1) * Phi n k p (jStar + 1)) / (Phi n k p i * Phi n k p jStar)) := by
    have hU_ne : (U_count n k H t l i jStar d : ℝ) ≠ 0 := fun h0 ↦ by
      have hpos := hf_pos; rw [fFunc_def, h0, zero_mul, zero_mul] at hpos; exact lt_irrefl 0 hpos
    rw [fFunc_def, fFunc_def]; field_simp [hU_ne, hPhi_i_pos.ne', hPhi_j_pos.ne']
  rw [hjStar_succ, hf_eq]
  exact (mul_le_mul hU_ratio hPhi_ratio_le (div_nonneg (mul_nonneg hPhi_ip_pos.le hPhi_j1_pos.le)
    (mul_nonneg hPhi_i_pos.le hPhi_j_pos.le)) (by positivity)).trans_eq (by
    dsimp only [jStar]; field_simp [hi_ne, hj1_ne])

private lemma fFunc_diag_pred_le_nine_tenths {n k m t l i d : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) (h1i : 1 ≤ i) (hit : i < t) (hidl : i + d ≤ l) :
    fFunc n k p H t l (i - 1) (l - (i - 1) - d) d ≤
      (9 / 10 : ℝ) * fFunc n k p H t l i (l - i - d) d := by
  by_cases hadm_prev : admissibleIndices m t l (i - 1) (l - (i - 1) - d) d
  · obtain ⟨hf_pos, hdiv⟩ := fFunc_diag_pred_div_le hn hk hp0 hH hdim h1i hit hidl hadm_prev
    have hj_le2 : l - i - d + 2 ≤ i := by
      have := ((admissibleIndices_iff).mp hadm_prev).2.2.1; omega
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hR : ((l - i - d : ℕ) : ℝ) + 2 ≤ i := by exact_mod_cast hj_le2
    have hpow_le1 : (k : ℝ) ^ (-(((i : ℝ) - ((l - i - d : ℕ) : ℝ) - 2) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith)
    exact (div_le_iff₀ hf_pos).mp (hdiv.trans (by linarith))
  · rw [fFunc_eq_zero_of_not_admissible hk hH hdim p hadm_prev]
    linarith [fFunc_nonneg (by omega) hk hp0 H t l i (l - i - d) d]

/-- **Sum domination over `i`, part (a) (`\label{lem:sumdom:i}`, `eq:lem:sumdom:i:secondpart`)**:
for `tCrit n < l ≤ 3√n`, `0 < p`, and `d ∈ {0, 1, 2}` on `Finset.univ`, the diagonal sum over
`i < tCrit n` is dominated by the `i = tCrit n - 1` term. -/
theorem lem_sumdom_i_part_a {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    {l d : ℕ} (hl_lo : tCrit n < l) (hl_hi : (l : ℝ) ≤ 3 * Real.sqrt n)
    (hd : d ∈ ({0, 1, 2} : Finset ℕ)) :
    ∑ i ∈ Finset.range (tCrit n),
        fFunc n k p Finset.univ (tCrit n) l i (l - i - d) d ≤
      (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - d) d := by
  have hn_pos : 0 < n := by omega
  have hH := isProjection_univ n (by omega : 1 ≤ k)
  have hdim : projDim (Finset.univ : Finset (Fin n → Fin k)) = n := projDim_univ hk
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have hd2 : d ≤ 2 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hd; omega
  have hlm : l ≤ n := by exact_mod_cast hl_hi.trans (three_sqrt_le_cast hn)
  let g : ℕ → ℝ := fun i ↦ fFunc n k p Finset.univ (tCrit n) l i (l - i - d) d
  let M := tCrit n - 1
  have hM1 : 1 ≤ M := by omega
  have hgeom : ∑ i ∈ Finset.range (tCrit n), g i ≤ g M + 10 * g (M - 1) := by
    rw [show tCrit n = M + 1 by omega]
    exact sum_geom_nine_tenths hM1 (fun i _ ↦ fFunc_nonneg hn_pos hk hp0 _ _ _ _ _ _)
      fun i hi1 hi2 ↦ fFunc_diag_pred_le_nine_tenths hn hk hp0 hH hdim hi1 (by omega) (by omega)
  have hadm_M1 : admissibleIndices n (tCrit n) l (M - 1) (l - (M - 1) - d) d := by
    have hM_eq : ((M - 1 : ℕ) : ℝ) = (tCrit n : ℝ) - 2 := by
      rw [show M - 1 = tCrit n - 2 by omega, Nat.cast_sub (by omega)]; norm_num
    have hsqrt := sqrt_ge_316 hn
    have hl_lt : l ≤ 2 * (M - 1) := by
      exact_mod_cast (by linarith [two_sqrt_sub_three_lt_tCrit hn, hM_eq] :
        (l : ℝ) ≤ 2 * ((M - 1 : ℕ) : ℝ))
    exact admissibleIndices_iff.mpr ⟨by omega, le_min (by omega) hlm, by omega, by omega,
      by omega, hd⟩
  obtain ⟨hfM_pos, hdiv_M⟩ := fFunc_diag_pred_div_le hn hk hp0 hH hdim hM1 (by omega)
    (by omega) hadm_M1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hsqrt : 316 ≤ Real.sqrt n := sqrt_ge_316 hn
  have hexp_M : -(((M : ℝ) - ((l - M - d : ℕ) : ℝ) - 2) / 2) ≤ -Real.sqrt n / 4 := by
    have hM_cast : (M : ℝ) = (tCrit n : ℝ) - 1 := by
      dsimp only [M]; rw [Nat.cast_sub (by omega)]; norm_num
    have hj_cast : ((l - M - d : ℕ) : ℝ) = (l : ℝ) - M - d := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hd0 : (0 : ℝ) ≤ d := by positivity
    rw [hj_cast, hM_cast]; linarith [two_sqrt_sub_three_lt_tCrit hn]
  have hgM1_le : g (M - 1) ≤ (k : ℝ) ^ (-Real.sqrt n / 4) * g M := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hk1 hexp_M
    have hk_nn : 0 ≤ (k : ℝ) ^ (-(((M : ℝ) - ((l - M - d : ℕ) : ℝ) - 2) / 2)) := by positivity
    exact (div_le_iff₀ hfM_pos).mp (hdiv_M.trans (by linarith))
  have h10_le : 10 * (k : ℝ) ^ (-Real.sqrt n / 4) ≤ (k : ℝ) ^ (-Real.sqrt n / 6) :=
    (mul_le_mul_of_nonneg_right ((by norm_num : (10 : ℝ) ≤ (2 : ℝ) ^ (4 : ℝ)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith : (4 : ℝ) ≤ Real.sqrt n / 12)).trans
        (Real.rpow_le_rpow (by norm_num) hk2 (by linarith : (0 : ℝ) ≤ Real.sqrt n / 12))))
      (by positivity)).trans_eq (by rw [← Real.rpow_add hk0,
      show Real.sqrt n / 12 + -Real.sqrt n / 4 = -Real.sqrt n / 6 by ring])
  have h1 : g M + 10 * g (M - 1) ≤ (1 + 10 * (k : ℝ) ^ (-Real.sqrt n / 4)) * g M := by linarith
  exact (hgeom.trans h1).trans (mul_le_mul_of_nonneg_right (by linarith) hfM_pos.le)

/-- **Sum domination over `i`, part (b) (`\label{lem:sumdom:i}`, `eq:lem:sumdom:i:secondpartb`)**:
for a projection `H` of dimension `m` with `15 ≤ m`, `0 < p`, and `d ∈ {0, 1, 2}`, the diagonal
sum over `i < m` is dominated by the peak term at `i = m - 1 - 1_{d=2}`.
(Written `1 + (if d = 2 then 1 else 0) - d` so `ℕ` subtraction matches `1 - d + 1_{d=2}`.) -/
theorem lem_sumdom_i_part_b {n k m : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) (hm15 : 15 ≤ m) {d : ℕ}
    (hd : d ∈ ({0, 1, 2} : Finset ℕ)) :
    ∑ i ∈ Finset.range m, fFunc n k p H m m i (m - i - d) d ≤
      (1 + (k : ℝ) ^ (-((m : ℝ) - 11) / 2)) *
        fFunc n k p H m m (m - 1 - if d = 2 then 1 else 0)
          (1 + (if d = 2 then 1 else 0) - d) d := by
  have hn_pos : 0 < n := by omega
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd; exact hd
  let g : ℕ → ℝ := fun i ↦ fFunc n k p H m m i (m - i - d) d
  let M := m - 1 - (if d = 2 then 1 else 0)
  have hM_ge : 13 ≤ M := by dsimp only [M]; split_ifs <;> omega
  have hM_eq_j : m - M - d = 1 + (if d = 2 then 1 else 0) - d := by
    dsimp only [M]; rcases hd_cases with rfl | rfl | rfl <;> simp <;> omega
  have hMd : M + d ≤ m := by
    dsimp only [M]; rcases hd_cases with rfl | rfl | rfl <;> simp <;> omega
  have hsum_eq : ∑ i ∈ Finset.range m, g i = ∑ i ∈ Finset.range (M + 1), g i := by
    dsimp only [M]; split_ifs with hd_eq
    · subst hd_eq; rw [show m - 1 - 1 + 1 = m - 1 by omega]
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
      rw [show g (m - 1) = 0 from fFunc_eq_zero_of_not_admissible hk hH hdim p fun h ↦ by
        have := ((admissibleIndices_iff).mp h).2.2.2.2.1; omega, add_zero]
    · rw [Nat.sub_zero, show m - 1 + 1 = m by omega]
  have hgeom : ∑ i ∈ Finset.range (M + 1), g i ≤ g M + 10 * g (M - 1) :=
    sum_geom_nine_tenths (by omega) (fun i _ ↦ fFunc_nonneg hn_pos hk hp0 _ _ _ _ _ _)
      fun i hi1 hi2 ↦ fFunc_diag_pred_le_nine_tenths hn hk hp0 hH hdim hi1 (by omega) (by omega)
  have hadm_M1 : admissibleIndices m m m (M - 1) (m - (M - 1) - d) d := by
    have hM1_j : m - (M - 1) - d ≤ M - 1 := by
      dsimp only [M]; rcases hd_cases with rfl | rfl | rfl <;> simp <;> omega
    exact admissibleIndices_iff.mpr ⟨le_rfl, le_min (by omega) le_rfl, hM1_j, by omega,
      by omega, hd⟩
  obtain ⟨hfM_pos, hdiv_M⟩ := fFunc_diag_pred_div_le hn hk hp0 hH hdim (by omega : 1 ≤ M)
    (by omega) hMd hadm_M1
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hexp_M : -(((M : ℝ) - ((m - M - d : ℕ) : ℝ) - 2) / 2) ≤ -(((m : ℝ) - 4) / 2) := by
    have hm4 : ((m - 4 : ℕ) : ℝ) = (m : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    have h1 : ((m - M - d : ℕ) : ℝ) + 2 + ((m : ℝ) - 4) ≤ M := by
      rw [← hm4]; exact_mod_cast (show m - M - d + 2 + (m - 4) ≤ M by
        rw [hM_eq_j]; dsimp only [M]; rcases hd_cases with rfl | rfl | rfl <;> simp <;> omega)
    linarith
  have hgM1_le : g (M - 1) ≤ (k : ℝ) ^ (-(((m : ℝ) - 4) / 2)) * g M := by
    have hpow := Real.rpow_le_rpow_of_exponent_le hk1 hexp_M
    have hk_nn : 0 ≤ (k : ℝ) ^ (-(((M : ℝ) - ((m - M - d : ℕ) : ℝ) - 2) / 2)) := by positivity
    exact (div_le_iff₀ hfM_pos).mp (hdiv_M.trans (by linarith))
  have h10_le : 10 * (k : ℝ) ^ (-(((m : ℝ) - 4) / 2)) ≤ (k : ℝ) ^ (-((m : ℝ) - 11) / 2) := by
    have h10_2 : (10 : ℝ) ≤ (2 : ℝ) ^ (7 / 2 : ℝ) := by
      have hsq : (10 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (7 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (7 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)] at hsqrt
    exact (mul_le_mul_of_nonneg_right (h10_2.trans (Real.rpow_le_rpow (by norm_num) hk2
      (by norm_num))) (by positivity)).trans_eq (by rw [← Real.rpow_add hk0,
      show (7 / 2 : ℝ) + -(((m : ℝ) - 4) / 2) = -((m : ℝ) - 11) / 2 by ring])
  rw [show 1 + (if d = 2 then 1 else 0) - d = m - M - d from hM_eq_j.symm]
  have h1 : g M + 10 * g (M - 1) ≤ (1 + 10 * (k : ℝ) ^ (-(((m : ℝ) - 4) / 2))) * g M := by
    linarith
  exact ((hsum_eq.trans_le hgeom).trans h1).trans
    (mul_le_mul_of_nonneg_right (by linarith) hfM_pos.le)

end SumDomI

section SumDomD

private lemma fFunc_d_step_part_a {n k l d : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k)
    {p : ℝ} (hp0 : 0 < p) (hp : p ≤ pLower n k) (hl_lo : tCrit n < l)
    (hl_hi : (l : ℝ) ≤ 3 * Real.sqrt n) (hd : d = 0 ∨ d = 1) :
    fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - d) d ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (-Real.sqrt n / 6) *
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - (d + 1))
          (d + 1) := by
  have hn_pos : 0 < n := by omega
  have hH := isProjection_univ n (by omega : 1 ≤ k)
  have hdim : projDim (Finset.univ : Finset (Fin n → Fin k)) = n := projDim_univ hk
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have hlm : l ≤ n := by exact_mod_cast hl_hi.trans (three_sqrt_le_cast hn)
  let t := tCrit n; let i := t - 1; let j0 := l - i - d; let j1 := l - i - (d + 1)
  have hij_lt : ∀ d' ≤ 2, l - i - d' < i := fun d' _ ↦ by
    have hiR : (i : ℝ) = (t : ℝ) - 1 := by dsimp only [i]; rw [Nat.cast_sub (by omega)]; norm_num
    have hsqrt := sqrt_ge_316 hn
    have hnat : l < 2 * i := by
      exact_mod_cast (by linarith [two_sqrt_sub_three_lt_tCrit hn] : (l : ℝ) < 2 * i)
    omega
  have hadm0 : admissibleIndices n t l i j0 d :=
    admissibleIndices_iff.mpr ⟨hl_lo.le, le_min (by omega) hlm, (hij_lt d (by omega)).le,
      by omega, by omega, by rcases hd with rfl | rfl <;> simp⟩
  have hadm1 : admissibleIndices n t l i j1 (d + 1) :=
    admissibleIndices_iff.mpr ⟨hl_lo.le, le_min (by omega) hlm, (hij_lt (d + 1) (by omega)).le,
      by omega, by omega, by rcases hd with rfl | rfl <;> simp⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hkm1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hj0_eq : j0 = j1 + 1 := by omega
  have hU_le : (U_count n k Finset.univ t l i j0 d : ℝ) ≤
      2 * (U_count n k Finset.univ t l i j1 (d + 1) : ℝ) := by
    have hind0 : (if i = j0 then (1 / 2 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ ((hij_lt d (by omega)).ne h.symm).elim
    have hind1 : (if i = j1 then (1 / 2 : ℝ) else 1) = 1 :=
      ite_eq_right_iff.mpr fun h ↦ ((hij_lt (d + 1) (by omega)).ne h.symm).elim
    rw [U_count_of_adm hk hH hdim hadm0, U_count_of_adm hk hH hdim hadm1, hind0, hind1,
      show i + j0 + d - l = 0 by omega, show i + j1 + (d + 1) - l = 0 by omega,
      show n + l - i - j0 - d = n by omega, show n + l - i - j1 - (d + 1) = n by omega]
    simp only [Nat.choose_zero_right]
    have hch_nat : (l - i).choose d ≤ 2 * (l - i).choose (d + 1) := by
      have h1 := Nat.choose_succ_right_eq (l - i) d
      have hd1 : d + 1 ≤ 2 := by rcases hd with rfl | rfl <;> omega
      have hli1 : 1 ≤ l - i - d := by omega
      nlinarith [Nat.zero_le ((l - i).choose d)]
    have hchoose_real : ((l - i).choose d : ℝ) ≤
        2 * (((l - i).choose (d + 1) : ℝ) * ((k : ℝ) - 1)) :=
      (by exact_mod_cast hch_nat : ((l - i).choose d : ℝ) ≤
        2 * ((l - i).choose (d + 1) : ℝ)).trans
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hkm1) (by norm_num))
    calc _ = ((n.choose l : ℝ) * (l.choose i : ℝ) * (k : ℝ) ^ n * ((k : ℝ) - 1) ^ d) *
          ((l - i).choose d : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hchoose_real (by positivity)
      _ = 2 * ((n.choose l : ℝ) * (l.choose i : ℝ) * ((l - i).choose (d + 1) : ℝ) *
            (1 : ℕ) * (k : ℝ) ^ n * ((k : ℝ) - 1) ^ (d + 1) * 1) := by rw [pow_succ]; ring
  have hPhi_i_pos := Phi_pos hn_pos hk hp0 i; have hPhi_j0_pos := Phi_pos hn_pos hk hp0 j0
  have hPhi_j1_pos := Phi_pos hn_pos hk hp0 j1
  have hPhi_j0_le : Phi n k p j0 ≤
      (((j1 : ℝ) + 1) / n) * (k : ℝ) ^ (((j1 : ℝ) + 5 - 2 * Real.sqrt n) / 2) *
        Phi n k p j1 := by
    rw [hj0_eq]; exact (div_le_iff₀ hPhi_j1_pos).mp
      (lem_ratio_Phi_estimate (by omega : 225 ≤ n) hk hp0 hp j1)
  have hj0_bound : (j1 : ℝ) + 1 ≤ Real.sqrt n + 4 := by
    have hj0_cast : (j1 : ℝ) + 1 = j0 := by exact_mod_cast hj0_eq.symm
    have hi_cast : (i : ℝ) = (t : ℝ) - 1 := by
      dsimp only [i]; rw [Nat.cast_sub (by omega)]; norm_num
    have hj0_real : (j0 : ℝ) = (l : ℝ) - i - d := by
      dsimp only [j0]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hd0 : (0 : ℝ) ≤ d := by positivity
    rw [hj0_cast, hj0_real, hi_cast]; linarith [two_sqrt_sub_three_lt_tCrit hn]
  have hsqrt : 316 ≤ Real.sqrt n := sqrt_ge_316 hn
  have hfactor_le : 2 * (((j1 : ℝ) + 1) / n) *
      (k : ℝ) ^ (((j1 : ℝ) + 5 - 2 * Real.sqrt n) / 2) ≤
      (1 / 2 : ℝ) * (k : ℝ) ^ (-Real.sqrt n / 6) := by
    have hfront : 2 * (((j1 : ℝ) + 1) / n) ≤ 1 / 2 := by
      have hnR : (100000 : ℝ) ≤ n := by exact_mod_cast hn
      have hsqrt_le : Real.sqrt n ≤ (n : ℝ) / 316 := by
        have h1 : (n : ℝ) = (Real.sqrt n) ^ 2 := (Real.sq_sqrt hn0.le).symm; nlinarith
      rw [mul_div_assoc', div_le_iff₀ hn0]; nlinarith
    exact mul_le_mul hfront (Real.rpow_le_rpow_of_exponent_le hk1
      (by linarith : ((j1 : ℝ) + 5 - 2 * Real.sqrt n) / 2 ≤ -Real.sqrt n / 6))
      (by positivity) (by positivity)
  rw [fFunc_def, fFunc_def]
  calc (U_count n k Finset.univ t l i j0 d : ℝ) * Phi n k p i * Phi n k p j0
        ≤ (2 * (U_count n k Finset.univ t l i j1 (d + 1) : ℝ)) * Phi n k p i *
          ((((j1 : ℝ) + 1) / n) * (k : ℝ) ^ (((j1 : ℝ) + 5 - 2 * Real.sqrt n) / 2) *
            Phi n k p j1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU_le hPhi_i_pos.le) hPhi_j0_le hPhi_j0_pos.le
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hPhi_i_pos.le)
    _ = (2 * (((j1 : ℝ) + 1) / n) * (k : ℝ) ^ (((j1 : ℝ) + 5 - 2 * Real.sqrt n) / 2)) *
          ((U_count n k Finset.univ t l i j1 (d + 1) : ℝ) * Phi n k p i * Phi n k p j1) := by ring
    _ ≤ ((1 / 2 : ℝ) * (k : ℝ) ^ (-Real.sqrt n / 6)) *
          ((U_count n k Finset.univ t l i j1 (d + 1) : ℝ) * Phi n k p i * Phi n k p j1) :=
          mul_le_mul_of_nonneg_right hfactor_le
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hPhi_i_pos.le) hPhi_j1_pos.le)

/-- **Sum domination over `d`, part (a) (`\label{lem:sumdom:d}`, `eq:lem:sumdom:d:secondpart`)**:
for `tCrit n < l ≤ 3√n` on `Finset.univ`, the sum over `d ∈ {0, 1, 2}` is dominated by the
`d = 2` term. -/
theorem lem_sumdom_d_part_a {n k : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ pLower n k) {l : ℕ} (hl_lo : tCrit n < l) (hl_hi : (l : ℝ) ≤ 3 * Real.sqrt n) :
    ∑ d ∈ ({0, 1, 2} : Finset ℕ),
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - d) d ≤
      (1 + (k : ℝ) ^ (-Real.sqrt n / 6)) *
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - tCrit n - 1) 2 := by
  have ht_ge : 630 ≤ tCrit n := tCrit_ge_630 hn
  have hsum_expand : ∑ d ∈ ({0, 1, 2} : Finset ℕ),
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - d) d =
      fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - 0) 0 +
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - 1) 1 +
        fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - 2) 2 := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have h2_eq : l - (tCrit n - 1) - 2 = l - tCrit n - 1 := by omega
  have h01 := fFunc_d_step_part_a hn hk hp0 hp hl_lo hl_hi (Or.inl rfl)
  have h12 := fFunc_d_step_part_a hn hk hp0 hp hl_lo hl_hi (Or.inr rfl)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hrpow_le1 : (k : ℝ) ^ (-Real.sqrt n / 6) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith [Real.sqrt_nonneg n])
  have h0_le1 : fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - 0) 0 ≤
      fFunc n k p Finset.univ (tCrit n) l (tCrit n - 1) (l - (tCrit n - 1) - 1) 1 :=
    h01.trans ((mul_le_mul_of_nonneg_right (by linarith)
      (fFunc_nonneg (by omega) hk hp0 _ _ _ _ _ _)).trans_eq (one_mul _))
  rw [hsum_expand, h2_eq]; rw [h2_eq] at h12; linarith

/-- **Sum domination over `d`, part (b) (`\label{lem:sumdom:d}`, `eq:lem:sumdom:d:secondpartb`)**:
for a projection `H` of dimension `m` with `15 ≤ m ≤ tCrit n`, the sum over `d ∈ {0, 1, 2}` is
dominated by the `d = 2` peak term `(m - 2, 0, 2)` up to factor `1 + 3 / n`.
(Written `1 + (if d = 2 then 1 else 0) - d` so `ℕ` subtraction matches `1 - d + 1_{d=2}`.) -/
theorem lem_sumdom_d_part_b {n k m : ℕ} (hn : 100000 ≤ n) (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp : p ≤ pLower n k) {H : Finset (Fin n → Fin k)} (hH : IsProjection n k H)
    (hdim : projDim H = m) (hm15 : 15 ≤ m) (hm_crit : m ≤ tCrit n) :
    ∑ d ∈ ({0, 1, 2} : Finset ℕ),
        fFunc n k p H m m (m - 1 - if d = 2 then 1 else 0)
          (1 + (if d = 2 then 1 else 0) - d) d ≤
      (1 + 3 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 := by
  have hn_pos : 0 < n := by omega
  have hsum_expand : ∑ d ∈ ({0, 1, 2} : Finset ℕ),
        fFunc n k p H m m (m - 1 - if d = 2 then 1 else 0)
          (1 + (if d = 2 then 1 else 0) - d) d =
      fFunc n k p H m m (m - 1) 1 0 + fFunc n k p H m m (m - 1) 0 1 +
        fFunc n k p H m m (m - 2) 0 2 := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp [show m - 1 - 1 = m - 2 by omega]; ring
  have hadm0 : admissibleIndices m m m (m - 1) 1 0 := admissibleIndices_iff.mpr
    ⟨le_rfl, le_min (by omega) le_rfl, by omega, by omega, by omega, by simp⟩
  have hadm1 : admissibleIndices m m m (m - 1) 0 1 := admissibleIndices_iff.mpr
    ⟨le_rfl, le_min (by omega) le_rfl, by omega, by omega, by omega, by simp⟩
  have hadm2 : admissibleIndices m m m (m - 2) 0 2 := admissibleIndices_iff.mpr
    ⟨le_rfl, le_min (by omega) le_rfl, by omega, by omega, by omega, by simp⟩
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hkm1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hm_ch1 : m.choose (m - 1) = m := by
    rw [← Nat.choose_symm (by omega), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
  have hU0 : (U_count n k H m m (m - 1) 1 0 : ℝ) = (m : ℝ) * (k : ℝ) ^ m := by
    rw [U_count_of_adm hk hH hdim hadm0, ite_eq_right_iff.mpr fun h ↦ by omega,
      show m - (m - 1) = 1 by omega, show m - 1 + 1 + 0 - m = 0 by omega,
      show m + m - (m - 1) - 1 - 0 = m by omega, hm_ch1,
      Nat.choose_self, Nat.choose_zero_right, Nat.choose_zero_right]; norm_num
  have hU1 : (U_count n k H m m (m - 1) 0 1 : ℝ) = (m : ℝ) * (k : ℝ) ^ m * ((k : ℝ) - 1) := by
    rw [U_count_of_adm hk hH hdim hadm1, ite_eq_right_iff.mpr fun h ↦ by omega,
      show m - (m - 1) = 1 by omega, show m - 1 + 0 + 1 - m = 0 by omega,
      show m + m - (m - 1) - 0 - 1 = m by omega, hm_ch1,
      Nat.choose_self, Nat.choose_self, Nat.choose_zero_right]; norm_num
  have hU2 : (U_count n k H m m (m - 2) 0 2 : ℝ) =
      ((m : ℝ) * ((m : ℝ) - 1) / 2) * (k : ℝ) ^ m * ((k : ℝ) - 1) ^ 2 := by
    have hm_ch2 : (m.choose (m - 2) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
      rw [← Nat.choose_symm (by omega), show m - (m - 2) = 2 by omega, Nat.choose_two_right]
      have h2 : ((m * (m - 1) / 2 : ℕ) : ℝ) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
        have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
        rw [← hm1]; exact_mod_cast Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd
      linarith
    rw [U_count_of_adm hk hH hdim hadm2, ite_eq_right_iff.mpr fun h ↦ by omega,
      show m - (m - 2) = 2 by omega, show m - 2 + 0 + 2 - m = 0 by omega,
      show m + m - (m - 2) - 0 - 2 = m by omega,
      Nat.choose_self, Nat.choose_self, Nat.choose_zero_right, hm_ch2]; norm_num
  have hT0_le : fFunc n k p H m m (m - 1) 1 0 ≤ (1 / 2 : ℝ) * fFunc n k p H m m (m - 1) 0 1 := by
    have hPhi_0_pos := Phi_pos hn_pos hk hp0 0
    have hPhi_1_le : Phi n k p 1 ≤ (1 / 2 : ℝ) * Phi n k p 0 := by
      have hratio := lem_ratio_Phi_estimate (by omega : 225 ≤ n) hk hp0 hp 0
      simp only [Nat.cast_zero, zero_add] at hratio
      have hpow : (k : ℝ) ^ ((5 - 2 * Real.sqrt n) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hk1 (by linarith [sqrt_ge_316 hn])
      have h1n : (1 / (n : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
      exact (div_le_iff₀ hPhi_0_pos).mp
        (hratio.trans ((mul_le_mul h1n hpow (by positivity) (by norm_num)).trans_eq (mul_one _)))
    have hU0_le : (U_count n k H m m (m - 1) 1 0 : ℝ) ≤ (U_count n k H m m (m - 1) 0 1 : ℝ) := by
      rw [hU0, hU1]; exact le_mul_of_one_le_right (by positivity) hkm1
    have hPhi_m1_nn := (Phi_pos hn_pos hk hp0 (m - 1)).le
    rw [fFunc_def, fFunc_def]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hU0_le hPhi_m1_nn) hPhi_1_le
      (Phi_pos hn_pos hk hp0 1).le (mul_nonneg (Nat.cast_nonneg _) hPhi_m1_nn)).trans_eq
      (by ring)
  have hT1_le : fFunc n k p H m m (m - 1) 0 1 ≤
      (2 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 := by
    have hPhi_m2_pos := Phi_pos hn_pos hk hp0 (m - 2)
    have hPhi_ratio :=
      Phi_succ_div_le_mul_k_minus_one (by omega : 225 ≤ n) hk hp0 hp (by omega : 2 ≤ m)
    have hpow_le1 : (k : ℝ) ^ (((m : ℝ) + 2 - 2 * Real.sqrt n) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk1 (by
        have : (m : ℝ) ≤ tCrit n := by exact_mod_cast hm_crit
        linarith [tCrit_le_real hn])
    have : (15 : ℝ) ≤ m := by exact_mod_cast hm15
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have hPhi_m1_le : Phi n k p (m - 1) ≤
        (((k : ℝ) - 1) * ((m : ℝ) - 1) / n) * Phi n k p (m - 2) :=
      (div_le_iff₀ hPhi_m2_pos).mp
        (hPhi_ratio.trans (mul_le_of_le_one_right (by positivity) hpow_le1))
    rw [fFunc_def, fFunc_def, hU1, hU2]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPhi_m1_le (by positivity))
      (Phi_pos hn_pos hk hp0 0).le).trans_eq (by ring)
  have hT0_le' : fFunc n k p H m m (m - 1) 1 0 ≤
      (1 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 :=
    (hT0_le.trans (mul_le_mul_of_nonneg_left hT1_le (by norm_num))).trans_eq (by ring)
  rw [hsum_expand]
  linarith [show (1 + 3 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 =
    (1 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 +
      (2 / (n : ℝ)) * fFunc n k p H m m (m - 2) 0 2 + fFunc n k p H m m (m - 2) 0 2 by ring]

end SumDomD

end Papers.arxiv_2406_13341
