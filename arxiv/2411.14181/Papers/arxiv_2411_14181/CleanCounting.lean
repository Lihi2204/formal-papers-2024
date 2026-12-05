module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Y. Wang, Max Wenqiang Xu, "Average
   sizes of mixed character sums", arXiv:2411.14181, https://arxiv.org/abs/2411.14181, DOI:
   https://doi.org/10.1017/prm.2026.10123. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14181.CleanCountingPrep

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Clean Point-Counting Theorem and Fourth-Moment Shell Bound (`arXiv:2411.14181`)

Clean point-counting estimate and the resulting dyadic-shell
fourth-moment bound $\mathcal{N}_4(I_j) \ll T_j^2 + T_j^4 / r$ (*Average sizes of mixed character
sums* by Victor Y. Wang and Max Wenqiang Xu, `main.tex`, Section 4).

## Main declarations

- `exists_sum_pointCountSP_le`: Theorem 4.4, proving
  $\sum_{|S| \le C_S T,\, |P| \le C_P T^2,\, kS \equiv P \pmod r} N_{S,P}(T) \ll T^2 + T^4 / r$.
- `exists_dualQuadCongCount_le`: immediate shell corollary
  $\mathcal{N}_4(I_j) \ll T_j^2 + T_j^4 / r$.

## Source correspondence

`main.tex`:
- Theorem 4.4: `exists_sum_pointCountSP_le`,
  `exists_dualQuadCongCount_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_14181

/-! ### 1. Local finite-sum, dyadic-covering, and congruence-interval helpers -/

private lemma mem_Icc_floor_iff_abs_le' (B : ℝ) (z : ℤ) :
    z ∈ Finset.Icc (-⌊B⌋) ⌊B⌋ ↔ |(z : ℝ)| ≤ B := by
  rw [Finset.mem_Icc, abs_le, Int.le_floor, neg_le, Int.le_floor]; push_cast
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩⟩

private lemma log_le_ten_mul_rpow {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 10 * u ^ ((1 : ℝ) / 10) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu ((1 : ℝ) / 10))
  rw [Real.log_rpow hu] at h1; linarith

private lemma sum_Icc_pow_le {q : ℝ} (hq : 1 < q) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, q ^ m ≤ (q / (q - 1)) * q ^ M := by
  induction M with
  | zero => simp [div_nonneg (by linarith : 0 ≤ q) (by linarith : 0 ≤ q - 1)]
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hid : (q / (q - 1)) * q ^ k + q ^ (k + 1) = (q / (q - 1)) * q ^ (k + 1) := by
      rw [pow_succ]; field_simp [show q - 1 ≠ 0 by linarith]; ring
    linarith

private lemma sum_range_nat_div_two_pow (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) / (2 : ℝ) ^ j = 2 - ((n : ℝ) + 2) / (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

private lemma sum_Icc_nat_div_two_pow_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (j : ℝ) / (2 : ℝ) ^ j ≤ 2 := by
  have hsub : Finset.Icc 1 J ⊆ Finset.range (J + 1) := fun j hj ↦
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega)
  have h1 : ∑ j ∈ Finset.Icc 1 J, (j : ℝ) / (2 : ℝ) ^ j ≤
      ∑ j ∈ Finset.range (J + 1), (j : ℝ) / (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [sum_range_nat_div_two_pow] at h1
  have hnn : 0 ≤ ((J : ℝ) + 2) / (2 : ℝ) ^ J := by positivity
  linarith

private lemma dyadicIco_cover' (N : ℕ) :
    Finset.Icc 1 N ⊆ (Finset.Icc 1 (Nat.log 2 N + 1)).biUnion
      fun j : ℕ ↦ Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j) := by
  intro g hg; rcases Finset.mem_Icc.mp hg with ⟨hg1, hgN⟩
  refine Finset.mem_biUnion.mpr ⟨Nat.log 2 g + 1,
    Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Nat.log_mono_right hgN) 1⟩,
    Finset.mem_Ico.mpr ⟨by simpa using Nat.pow_log_le_self 2 (by omega : g ≠ 0),
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) g⟩⟩

private lemma card_Icc_int_zmod_le_two_mul_div {r : ℕ} (hr : 1 ≤ r) {M : ℝ} (hM : 0 ≤ M)
    (v : ℤ) :
    (((Finset.Icc (-⌊M⌋) ⌊M⌋).filter (fun b : ℤ ↦ (b : ZMod r) = (v : ZMod r))).card : ℝ) ≤
      2 * M / (r : ℝ) + 1 := by
  classical
  have : NeZero r := ⟨by omega⟩
  set F := (Finset.Icc (-⌊M⌋) ⌊M⌋).filter (fun b : ℤ ↦ (b : ZMod r) = (v : ZMod r))
  have hr_pos : (0 : ℝ) < r := by positivity
  rcases F.eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.card_empty, Nat.cast_zero]; positivity
  · set b₀ := F.min' hF
    have hb₀_mem := Finset.min'_mem F hF
    have hb₀_abs := (mem_Icc_floor_iff_abs_le' M b₀).mp (Finset.mem_filter.mp hb₀_mem).1
    have hstep_eq : ∀ b ∈ F, (((b - b₀) / (r : ℤ)).toNat : ℤ) * (r : ℤ) = b - b₀ := fun b hb ↦ by
      have hdvd : (r : ℤ) ∣ b - b₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, (Finset.mem_filter.mp hb).2,
          (Finset.mem_filter.mp hb₀_mem).2, sub_self]
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr (Finset.min'_le F b hb))
        (by positivity))]
      exact Int.ediv_mul_cancel hdvd
    have hmap : ∀ b ∈ F, ((b - b₀) / (r : ℤ)).toNat ∈ Finset.range (⌊2 * M / (r : ℝ)⌋₊ + 1) :=
      fun b hb ↦ by
        have hb_abs := (mem_Icc_floor_iff_abs_le' M b).mp (Finset.mem_filter.mp hb).1
        have hq_real : ((((b - b₀) / (r : ℤ)).toNat : ℕ) : ℝ) * (r : ℝ) = (b : ℝ) - (b₀ : ℝ) := by
          exact_mod_cast hstep_eq b hb
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hr_pos).mpr
          (by linarith [(abs_le.mp hb_abs).2, (abs_le.mp hb₀_abs).1]))))
    have hinj : Set.InjOn (fun b : ℤ ↦ ((b - b₀) / (r : ℤ)).toNat) (F : Set ℤ) :=
      fun b₁ hb₁ b₂ hb₂ heq ↦ by
        dsimp only at heq
        have h1 := hstep_eq b₁ hb₁; have h2 := hstep_eq b₂ hb₂; rw [heq] at h1; linarith
    have hcard_r : (F.card : ℝ) ≤ (⌊2 * M / (r : ℝ)⌋₊ : ℝ) + 1 := by
      exact_mod_cast (Finset.card_le_card_of_injOn _ hmap hinj).trans_eq (Finset.card_range _)
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * M / (r : ℝ))]

/-! ### 2. Modular decomposition of the `¬ r ∣ g` contribution -/

private noncomputable def notDvdTailTerm (C_M K₀ T : ℝ) (r j : ℕ) : ℝ :=
  if 2 * C_M * T ^ 2 / (r : ℝ) < (2 : ℝ) ^ j then
    K₀ / (Real.log (2 + (r : ℝ) * (2 : ℝ) ^ j / (C_M * T ^ 2))) ^ 3
  else 0

private lemma notDvdTailTerm_nonneg {C_M K₀ T : ℝ} (hC_M : 0 < C_M) (hK₀ : 0 < K₀)
    (hT : 1 ≤ T) (r j : ℕ) : 0 ≤ notDvdTailTerm C_M K₀ T r j := by
  dsimp [notDvdTailTerm]; split_ifs
  · have harg_nn : 0 ≤ (r : ℝ) * (2 : ℝ) ^ j / (C_M * T ^ 2) := by positivity
    have hlog_p : 0 < Real.log (2 + (r : ℝ) * (2 : ℝ) ^ j / (C_M * T ^ 2)) :=
      Real.log_pos (by linarith)
    positivity
  · exact le_rfl

private lemma not_dvd_congr_box_card_le {r : ℕ} (hr : r.Prime) {θ K₀ C_M T : ℝ}
    (hC_M_pos : 0 < C_M) (hT : 1 ≤ T) (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ {r : ℕ}, 2 ≤ r → ∀ {k : ℤ}, k = ⌊(r : ℝ) * θ⌋ → ∀ {M N : ℝ},
      1 ≤ N → N ≤ M → M < (r : ℝ) / 2 →
        ((((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
          (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤
          K₀ * N / (Real.log (2 + (r : ℝ) / M)) ^ ((1 : ℝ) / ((1 : ℝ) / 3)))
    {j m : ℕ} (hm1 : 1 ≤ m) (h𝒮_le_M' : (2 : ℝ) ^ m ≤ C_M * T ^ 2 / (2 : ℝ) ^ j) :
    (((Finset.Icc (1 : ℤ) ⌊(2 : ℝ) ^ m⌋ ×ˢ
        Finset.Icc (-⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋) ⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋).filter
      (fun p : ℤ × ℤ ↦ ((approxNum r θ : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ) ≤
      (2 : ℝ) ^ m *
        (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j) + notDvdTailTerm C_M K₀ T r j) := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  set G_r : ℝ := (2 : ℝ) ^ j; set M' : ℝ := C_M * T ^ 2 / G_r
  set 𝒮 : ℝ := (2 : ℝ) ^ m; set k : ℤ := approxNum r θ
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hG_pos : 0 < G_r := by dsimp [G_r]; positivity
  have hM'_pos : 0 < M' := by positivity
  have h𝒮_ge2 : 2 ≤ 𝒮 := by
    have hnat : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
    dsimp [𝒮]; exact_mod_cast hnat
  set A := (Finset.Icc (1 : ℤ) ⌊𝒮⌋ ×ˢ Finset.Icc (-⌊M'⌋) ⌊M'⌋).filter
    (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))
  by_cases hM'r : M' < (r : ℝ) / 2
  · have hcond : 2 * C_M * T ^ 2 / (r : ℝ) < G_r := by
      dsimp [M'] at hM'r; rw [div_lt_iff₀ hr_pos]
      rw [div_lt_div_iff₀ hG_pos (by norm_num)] at hM'r; linarith
    have hpig := hK₀ hr.two_le (approxNum_def r θ) (by linarith : 1 ≤ 𝒮) h𝒮_le_M' hM'r
    have hexp3 : ((1 : ℝ) / ((1 : ℝ) / 3)) = ((3 : ℕ) : ℝ) := by norm_num
    have hratio : (r : ℝ) / (C_M * T ^ 2 / G_r) = (r : ℝ) * G_r / (C_M * T ^ 2) := by
      field_simp [hG_pos.ne', hC_M_pos.ne', (by linarith : T ≠ 0)]
    rw [hexp3, Real.rpow_natCast, hratio] at hpig
    have htail : notDvdTailTerm C_M K₀ T r j =
        K₀ / (Real.log (2 + (r : ℝ) * G_r / (C_M * T ^ 2))) ^ 3 := by
      dsimp [notDvdTailTerm, G_r]; rw [ite_eq_left hcond]
    have hnn1 : 0 ≤ 4 * C_M * T ^ 2 / ((r : ℝ) * G_r) := by positivity
    calc (A.card : ℝ) ≤ K₀ * 𝒮 / (Real.log (2 + (r : ℝ) * G_r / (C_M * T ^ 2))) ^ 3 := hpig
      _ = 𝒮 * notDvdTailTerm C_M K₀ T r j := by rw [htail]; ring
      _ ≤ 𝒮 * (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := by nlinarith
  · push Not at hM'r
    have hA_eq : A.card = ∑ s ∈ Finset.Icc (1 : ℤ) ⌊𝒮⌋, ((Finset.Icc (-⌊M'⌋) ⌊M'⌋).filter
        fun P' : ℤ ↦ (P' : ZMod r) = ((k * s : ℤ) : ZMod r)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun P' _ ↦ by simp [Int.cast_mul, eq_comm]
    have hfib : ∀ s ∈ Finset.Icc (1 : ℤ) ⌊𝒮⌋, (((Finset.Icc (-⌊M'⌋) ⌊M'⌋).filter
          fun P' : ℤ ↦ (P' : ZMod r) = ((k * s : ℤ) : ZMod r)).card : ℝ) ≤
        4 * C_M * T ^ 2 / ((r : ℝ) * G_r) := fun s _ ↦ by
      have h1 : (((Finset.Icc (-⌊M'⌋) ⌊M'⌋).filter
          fun P' : ℤ ↦ (P' : ZMod r) = ((k * s : ℤ) : ZMod r)).card : ℝ) ≤ 2 * M' / (r : ℝ) + 1 :=
        by convert card_Icc_int_zmod_le_two_mul_div hr.one_le hM'_pos.le (k * s)
      have h2 : 1 ≤ 2 * M' / (r : ℝ) := (one_le_div hr_pos).mpr (by linarith)
      have h3 : 2 * (2 * M' / (r : ℝ)) = 4 * C_M * T ^ 2 / ((r : ℝ) * G_r) := by
        dsimp [M']; field_simp [hr_pos.ne', hG_pos.ne']; ring
      linarith
    have hcard_S : ((Finset.Icc (1 : ℤ) ⌊𝒮⌋).card : ℝ) ≤ 𝒮 := by
      have h𝒮_nat : 𝒮 = ((2 ^ m : ℕ) : ℝ) := by dsimp [𝒮]; push_cast; rfl
      have hfl : ⌊𝒮⌋ = ((2 ^ m : ℕ) : ℤ) := by rw [h𝒮_nat]; exact Int.floor_natCast _
      rw [hfl, Int.card_Icc, h𝒮_nat, add_sub_cancel_right, Int.toNat_natCast]
    have hA_le : (A.card : ℝ) ≤ 𝒮 * (4 * C_M * T ^ 2 / ((r : ℝ) * G_r)) := by
      rw [hA_eq, Nat.cast_sum]
      have hsum_le : (∑ s ∈ Finset.Icc (1 : ℤ) ⌊𝒮⌋, (((Finset.Icc (-⌊M'⌋) ⌊M'⌋).filter
            fun P' : ℤ ↦ (P' : ZMod r) = ((k * s : ℤ) : ZMod r)).card : ℝ)) ≤
          ((Finset.Icc (1 : ℤ) ⌊𝒮⌋).card : ℝ) * (4 * C_M * T ^ 2 / ((r : ℝ) * G_r)) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.Icc (1 : ℤ) ⌊𝒮⌋) _ _ hfib
      exact hsum_le.trans (by gcongr)
    have htail_nn := notDvdTailTerm_nonneg hC_M_pos hK₀_pos hT r j
    nlinarith

private lemma not_dvd_innerPos_shell_le {r : ℕ} (hr : r.Prime) {θ K₀ C_S C_M T : ℝ}
    (hC_S : 0 < C_S) (hC_M_pos : 0 < C_M) (hC_M : 4 * C_S ≤ C_M) (hT : 1 ≤ T)
    (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ {r : ℕ}, 2 ≤ r → ∀ {k : ℤ}, k = ⌊(r : ℝ) * θ⌋ → ∀ {M N : ℝ},
      1 ≤ N → N ≤ M → M < (r : ℝ) / 2 →
        ((((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
          (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤
          K₀ * N / (Real.log (2 + (r : ℝ) / M)) ^ ((1 : ℝ) / ((1 : ℝ) / 3)))
    {j m : ℕ} (hm1 : 1 ≤ m) (h𝒮_le : (2 : ℝ) ^ m ≤ 4 * C_S * T / (2 : ℝ) ^ j) :
    (∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m),
      ∑ P' ∈ Finset.Icc (-⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋) ⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋,
        if ((approxNum r θ : ZMod r) * ((s : ℤ) : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + 2 * T / ((2 : ℝ) ^ j * (s : ℝ))) else 0) ≤
    (10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)) * T *
      (T / (2 : ℝ) ^ j) ^ ((1 : ℝ) / 10) * ((2 : ℝ) ^ ((9 : ℝ) / 10)) ^ m *
      (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j) + notDvdTailTerm C_M K₀ T r j) := by
  classical
  set G_r : ℝ := (2 : ℝ) ^ j; set M' : ℝ := C_M * T ^ 2 / G_r
  set k : ℤ := approxNum r θ; set q : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 10); set 𝒮 : ℝ := (2 : ℝ) ^ m
  set C_log : ℝ := 10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)
  have hG_pos : 0 < G_r := by dsimp [G_r]; positivity
  have h𝒮_pos : 0 < 𝒮 := by dsimp [𝒮]; positivity
  have h𝒮_le_M' : 𝒮 ≤ M' := by
    have hT_sq : T ≤ T ^ 2 := by nlinarith
    exact h𝒮_le.trans (div_le_div_of_nonneg_right (by nlinarith) hG_pos.le)
  have hlog_m : ∀ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m),
      Real.log (2 + 2 * T / (G_r * (s : ℝ))) ≤ C_log * (T / (G_r * 𝒮)) ^ ((1 : ℝ) / 10) := by
    intro s hs
    have hnat : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h1 : ((2 ^ (m - 1) : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hs).1
    have h2 : 𝒮 = 2 * ((2 ^ (m - 1) : ℕ) : ℝ) := by dsimp [𝒮]; push_cast; exact_mod_cast hnat
    have h𝒮_2s : 𝒮 ≤ 2 * (s : ℝ) := by linarith
    have hs_pos : (0 : ℝ) < s := by linarith
    have h1_le : 1 ≤ 4 * C_S * T / (G_r * 𝒮) := by
      rw [one_le_div (by positivity)]; linarith [(le_div_iff₀ hG_pos).mp h𝒮_le]
    have hdiv : 2 * T / (G_r * (s : ℝ)) ≤ 4 * T / (G_r * 𝒮) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * T * (G_r * 𝒮) ≤ 2 * T * (G_r * (2 * (s : ℝ))) := by gcongr
        _ = 4 * T * (G_r * (s : ℝ)) := by ring
    have h4eq : 4 * T / (G_r * 𝒮) = C_S⁻¹ * (4 * C_S * (T / (G_r * 𝒮))) := by
      field_simp [hC_S.ne', hG_pos.ne', h𝒮_pos.ne']
    have hmul_eq : 4 * C_S * T / (G_r * 𝒮) = 4 * C_S * (T / (G_r * 𝒮)) := by ring
    calc Real.log (2 + 2 * T / (G_r * (s : ℝ)))
        ≤ Real.log ((2 + C_S⁻¹) * (4 * C_S * (T / (G_r * 𝒮)))) :=
          Real.log_le_log (by positivity) (by nlinarith)
      _ ≤ 10 * ((2 + C_S⁻¹) * (4 * C_S * (T / (G_r * 𝒮)))) ^ ((1 : ℝ) / 10) :=
          log_le_ten_mul_rpow (by positivity)
      _ = C_log * (T / (G_r * 𝒮)) ^ ((1 : ℝ) / 10) := by
          dsimp [C_log]
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]; ring
  set A := (Finset.Icc (1 : ℤ) ⌊𝒮⌋ ×ˢ Finset.Icc (-⌊M'⌋) ⌊M'⌋).filter
    (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))
  let indSum : ℤ → ℝ := fun z ↦ ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
    if ((k : ZMod r) * (z : ZMod r)) = (P' : ZMod r) then (1 : ℝ) else 0
  have hsum_le_A :
      (∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m), indSum (s : ℤ)) ≤ (A.card : ℝ) := by
    have hA_sum : (A.card : ℝ) = ∑ z ∈ Finset.Icc (1 : ℤ) ⌊𝒮⌋, indSum z := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun P' _ ↦ by split_ifs <;> simp
    have himg := Finset.sum_image (f := indSum) (g := fun s : ℕ ↦ (s : ℤ))
      (s := Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m)) (fun _ _ _ _ h ↦ Int.ofNat.inj h)
    rw [hA_sum, ← himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun _ _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_Ico.mp hs with ⟨h1, h2⟩
    have hfl : ⌊𝒮⌋ = ((2 ^ m : ℕ) : ℤ) := by
      rw [show 𝒮 = ((2 ^ m : ℕ) : ℝ) by dsimp [𝒮]; push_cast; rfl]; exact Int.floor_natCast _
    have hp := Nat.one_le_pow (m - 1) 2 (by decide)
    rw [hfl]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hpow_q : (T / (G_r * 𝒮)) ^ ((1 : ℝ) / 10) * 𝒮 = (T / G_r) ^ ((1 : ℝ) / 10) * q ^ m := by
    have h1 : T / (G_r * 𝒮) = (T / G_r) / 𝒮 := by ring
    have h2 : 𝒮 / 𝒮 ^ ((1 : ℝ) / 10) = 𝒮 ^ ((9 : ℝ) / 10) := by
      conv_lhs => lhs; rw [← Real.rpow_one 𝒮]
      rw [← Real.rpow_sub h𝒮_pos]; norm_num
    have h3 : 𝒮 ^ ((9 : ℝ) / 10) = q ^ m := by
      dsimp [𝒮, q]
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 10)) m, ← Real.rpow_mul (by norm_num)]; ring_nf
    rw [h1, Real.div_rpow (by positivity) h𝒮_pos.le, div_mul_eq_mul_div, mul_div_assoc, h2, h3]
  set B : ℝ := C_log * T * (T / (G_r * 𝒮)) ^ ((1 : ℝ) / 10)
  have hstep1 :
      (∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m),
        ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
          if ((k : ZMod r) * ((s : ℤ) : ZMod r)) = (P' : ZMod r) then
            T * Real.log (2 + 2 * T / (G_r * (s : ℝ))) else 0) ≤
      B * ∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m), indSum (s : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun s hs ↦ ?_
    dsimp [indSum]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P' _ ↦ ?_
    split_ifs
    · have hmul := mul_le_mul_of_nonneg_left (hlog_m s hs) (by linarith : 0 ≤ T)
      dsimp [B]; linarith
    · rw [mul_zero]
  have hB_nn : 0 ≤ B := by dsimp [B, C_log]; positivity
  have hcard_A := not_dvd_congr_box_card_le hr hC_M_pos hT hK₀_pos hK₀ hm1 h𝒮_le_M'
  calc _ ≤ B * ∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m), indSum (s : ℤ) := hstep1
    _ ≤ B * (𝒮 * (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j)) :=
        mul_le_mul_of_nonneg_left (hsum_le_A.trans hcard_A) hB_nn
    _ = C_log * T * ((T / (G_r * 𝒮)) ^ ((1 : ℝ) / 10) * 𝒮) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := by dsimp [B]; ring
    _ = C_log * T * (T / G_r) ^ ((1 : ℝ) / 10) * q ^ m *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := by
        rw [hpow_q]; ring

private lemma not_dvd_innerPos_le {r : ℕ} (hr : r.Prime) {θ K₀ C_S C_M T : ℝ}
    (hC_S : 0 < C_S) (hC_M_pos : 0 < C_M) (hC_M : 4 * C_S ≤ C_M) (hT : 1 ≤ T)
    (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ {r : ℕ}, 2 ≤ r → ∀ {k : ℤ}, k = ⌊(r : ℝ) * θ⌋ → ∀ {M N : ℝ},
      1 ≤ N → N ≤ M → M < (r : ℝ) / 2 →
        ((((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
          (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤
          K₀ * N / (Real.log (2 + (r : ℝ) / M)) ^ ((1 : ℝ) / ((1 : ℝ) / 3)))
    {j : ℕ} (hG_le : (2 : ℝ) ^ j ≤ 2 * C_S * T) :
    (∑ S' ∈ Finset.Icc (1 : ℤ) ⌊2 * C_S * T / (2 : ℝ) ^ j⌋,
      ∑ P' ∈ Finset.Icc (-⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋) ⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋,
        if ((approxNum r θ : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + 2 * T / ((2 : ℝ) ^ j * (S' : ℝ))) else 0) ≤
    (10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)) *
      (((2 : ℝ) ^ ((9 : ℝ) / 10) / ((2 : ℝ) ^ ((9 : ℝ) / 10) - 1)) * (4 * C_S) ^ ((9 : ℝ) / 10)) *
      (T ^ 2 / (2 : ℝ) ^ j) *
      (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j) + notDvdTailTerm C_M K₀ T r j) := by
  classical
  set G_r : ℝ := (2 : ℝ) ^ j; set M' : ℝ := C_M * T ^ 2 / G_r
  set k : ℤ := approxNum r θ; set q : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 10)
  set C_log : ℝ := 10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)
  set C_geom : ℝ := (q / (q - 1)) * (4 * C_S) ^ ((9 : ℝ) / 10)
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hG_pos : 0 < G_r := by dsimp [G_r]; positivity
  set X_G : ℝ := 2 * C_S * T / G_r
  have hXG_ge1 : 1 ≤ X_G := (one_le_div hG_pos).mpr hG_le
  set N_S : ℕ := ⌊X_G⌋₊
  have hNS_pos : 1 ≤ N_S := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X_G by simpa using hXG_ge1)
  have hfl_XG : ⌊X_G⌋ = (N_S : ℤ) := (Int.natCast_floor_eq_floor (by linarith)).symm
  let M_S : ℕ := Nat.log 2 N_S + 1
  have hMS_pow : (2 : ℝ) ^ M_S ≤ 4 * C_S * T / G_r := by
    have h1 : 2 ^ (M_S - 1) ≤ N_S := by
      simpa [M_S] using Nat.pow_log_le_self 2 (by omega : N_S ≠ 0)
    have h2 : (2 : ℕ) ^ M_S = 2 * 2 ^ (M_S - 1) := by
      conv_lhs => rw [show M_S = (M_S - 1) + 1 by omega, pow_succ']
    have h1_r : ((2 ^ (M_S - 1) : ℕ) : ℝ) ≤ X_G :=
      (by exact_mod_cast h1 : ((2 ^ (M_S - 1) : ℕ) : ℝ) ≤ (N_S : ℝ)).trans
        (Nat.floor_le (by linarith))
    have h2_r : ((2 ^ M_S : ℕ) : ℝ) = 2 * ((2 ^ (M_S - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1_r h2_r; linarith [show 2 * X_G = 4 * C_S * T / G_r by dsimp [X_G]; ring]
  let posTerm : ℕ → ℝ := fun s ↦ ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
    if ((k : ZMod r) * ((s : ℤ) : ZMod r)) = (P' : ZMod r) then
      T * Real.log (2 + 2 * T / (G_r * (s : ℝ))) else 0
  have hpos_nat :
      (∑ S' ∈ Finset.Icc (1 : ℤ) ⌊X_G⌋, ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
        if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + 2 * T / (G_r * (S' : ℝ))) else 0) =
      ∑ s ∈ Finset.Icc 1 N_S, posTerm s := by
    refine Finset.sum_bij (fun z _ ↦ z.toNat)
      (fun z hz ↦ by rcases Finset.mem_Icc.mp hz with ⟨_, h2⟩; rw [hfl_XG] at h2
                     exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun z₁ hz₁ z₂ hz₂ h ↦ by
        have := (Finset.mem_Icc.mp hz₁).1; have := (Finset.mem_Icc.mp hz₂).1; omega)
      (fun s hs ↦ by
        rcases Finset.mem_Icc.mp hs with ⟨_, h2⟩
        exact ⟨(s : ℤ), Finset.mem_Icc.mpr ⟨by omega, by rw [hfl_XG]; omega⟩, by omega⟩)
      (fun z hz ↦ by
        have := (Finset.mem_Icc.mp hz).1
        have hz_eq : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
        have hz_r : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast hz_eq
        dsimp [posTerm]; simp only [hz_eq, hz_r])
  have hblk_m : ∀ m ∈ Finset.Icc 1 M_S,
      ∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m), posTerm s ≤
        C_log * T * (T / G_r) ^ ((1 : ℝ) / 10) * q ^ m *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    exact not_dvd_innerPos_shell_le hr hC_S hC_M_pos hC_M hT hK₀_pos hK₀ hm1
      ((by exact_mod_cast Nat.pow_le_pow_right (by decide) hmM : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M_S).trans
        hMS_pow)
  have hq_MS : q ^ M_S ≤ (4 * C_S) ^ ((9 : ℝ) / 10) * (T / G_r) ^ ((9 : ℝ) / 10) := by
    have h1 : q ^ M_S = ((2 : ℝ) ^ M_S) ^ ((9 : ℝ) / 10) := by
      dsimp [q]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((9 : ℝ) / 10)) M_S, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) M_S, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [h1, ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
    linarith [show 4 * C_S * (T / G_r) = 4 * C_S * T / G_r by ring]
  have hden_nn : 0 ≤ 4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j :=
    add_nonneg (by positivity) (notDvdTailTerm_nonneg hC_M_pos hK₀_pos hT r j)
  change (∑ S' ∈ Finset.Icc (1 : ℤ) ⌊X_G⌋, ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
    if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
      T * Real.log (2 + 2 * T / (G_r * (S' : ℝ))) else 0) ≤ _
  rw [hpos_nat]
  calc (∑ s ∈ Finset.Icc 1 N_S, posTerm s)
      ≤ ∑ s ∈ (Finset.Icc 1 M_S).biUnion
          (fun m : ℕ ↦ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m)), posTerm s :=
        Finset.sum_le_sum_of_subset_of_nonneg (dyadicIco_cover' N_S) fun s _ _ ↦
          Finset.sum_nonneg fun P' _ ↦ by
            split_ifs
            · have harg_nn : 0 ≤ 2 * T / (G_r * (s : ℝ)) := by positivity
              exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
            · exact le_rfl
    _ = ∑ m ∈ Finset.Icc 1 M_S,
          ∑ s ∈ Finset.Ico ((2 : ℕ) ^ (m - 1)) ((2 : ℕ) ^ m), posTerm s :=
        Finset.sum_biUnion (pairwiseDisjoint_dyadicIco M_S)
    _ ≤ C_log * T * (T / G_r) ^ ((1 : ℝ) / 10) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) *
          ∑ m ∈ Finset.Icc 1 M_S, q ^ m := by
        refine (Finset.sum_le_sum hblk_m).trans_eq ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C_log * T * (T / G_r) ^ ((1 : ℝ) / 10) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) *
          ((q / (q - 1)) * ((4 * C_S) ^ ((9 : ℝ) / 10) * (T / G_r) ^ ((9 : ℝ) / 10))) :=
        mul_le_mul_of_nonneg_left
          ((sum_Icc_pow_le hq1 M_S).trans (mul_le_mul_of_nonneg_left hq_MS (by positivity)))
          (mul_nonneg (by positivity) hden_nn)
    _ = C_log * C_geom * T * ((T / G_r) ^ ((1 : ℝ) / 10) * (T / G_r) ^ ((9 : ℝ) / 10)) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := by
        dsimp [C_geom]; ring
    _ = C_log * C_geom * (T ^ 2 / G_r) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := by
        rw [← Real.rpow_add (by positivity : 0 < T / G_r),
          show (1 : ℝ) / 10 + (9 : ℝ) / 10 = 1 by norm_num, Real.rpow_one]; ring

private lemma not_dvd_symm_inner_le {r j g : ℕ} {θ C_S C_P C_M T : ℝ}
    (hC_S : 0 < C_S) (hC_P : 0 < C_P) (h2CP : 2 * C_P ≤ C_M) (hT : 1 ≤ T)
    (hg_ge : (2 : ℝ) ^ j / 2 ≤ (g : ℝ)) :
    (∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
      ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
        if ((approxNum r θ : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0) ≤
    2 * ∑ S' ∈ Finset.Icc (1 : ℤ) ⌊2 * C_S * T / (2 : ℝ) ^ j⌋,
      ∑ P' ∈ Finset.Icc (-⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋) ⌊C_M * T ^ 2 / (2 : ℝ) ^ j⌋,
        if ((approxNum r θ : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + 2 * T / ((2 : ℝ) ^ j * (S' : ℝ))) else 0 := by
  classical
  set G_r : ℝ := (2 : ℝ) ^ j; set M' : ℝ := C_M * T ^ 2 / G_r
  set X_G : ℝ := 2 * C_S * T / G_r; set k : ℤ := approxNum r θ
  have hG_pos : 0 < G_r := by dsimp [G_r]; positivity
  have hg_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hG_2g : G_r ≤ 2 * (g : ℝ) := by linarith
  have hS_sub : (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0) ⊆
      (Finset.Icc (-⌊X_G⌋) ⌊X_G⌋).filter (· ≠ 0) := fun S' hS' ↦ by
    rcases Finset.mem_filter.mp hS' with ⟨hI, hne⟩
    refine Finset.mem_filter.mpr ⟨(mem_Icc_floor_iff_abs_le' _ _).mpr ?_, hne⟩
    have h2 : C_S * T / (g : ℝ) ≤ X_G := by
      dsimp [X_G]; rw [div_le_div_iff₀ hg_pos hG_pos]
      calc C_S * T * G_r ≤ C_S * T * (2 * (g : ℝ)) := by gcongr
        _ = 2 * C_S * T * (g : ℝ) := by ring
    exact ((mem_Icc_floor_iff_abs_le' _ _).mp hI).trans h2
  have hP_sub : Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋ ⊆
      Finset.Icc (-⌊M'⌋) ⌊M'⌋ := fun P' hP' ↦ by
    refine (mem_Icc_floor_iff_abs_le' _ _).mpr (((mem_Icc_floor_iff_abs_le' _ _).mp hP').trans ?_)
    dsimp [M']; rw [div_le_div_iff₀ hg_pos hG_pos]
    calc C_P * T ^ 2 * G_r ≤ C_P * T ^ 2 * (2 * (g : ℝ)) := by gcongr
      _ = (2 * C_P) * (T ^ 2 * (g : ℝ)) := by ring
      _ ≤ C_M * (T ^ 2 * (g : ℝ)) := by gcongr
      _ = C_M * T ^ 2 * (g : ℝ) := by ring
  let boxTerm : ℤ → ℤ → ℝ := fun S' P' ↦
    if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
      T * Real.log (2 + 2 * T / (G_r * |(S' : ℝ)|)) else 0
  have hterm_nn : ∀ S' P' : ℤ, 0 ≤ boxTerm S' P' := fun S' P' ↦ by
    dsimp [boxTerm]; split_ifs
    · have harg_nn : 0 ≤ 2 * T / (G_r * |(S' : ℝ)|) := by positivity
      exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    · exact le_rfl
  have hstep1 :
      (∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
        ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
          if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
            T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0) ≤
      ∑ S' ∈ (Finset.Icc (-⌊X_G⌋) ⌊X_G⌋).filter (· ≠ 0),
        ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋, boxTerm S' P' := by
    refine (Finset.sum_le_sum fun S' hS' ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun S' _ _ ↦
        Finset.sum_nonneg fun P' _ ↦ hterm_nn S' P')
    have hS'_abs : (0 : ℝ) < |(S' : ℝ)| :=
      abs_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp hS').2)
    refine (Finset.sum_le_sum fun P' _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun P' _ _ ↦ hterm_nn S' P')
    dsimp [boxTerm]; split_ifs
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by linarith)
      have hdiv : T / ((g : ℝ) * |(S' : ℝ)|) ≤ 2 * T / (G_r * |(S' : ℝ)|) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc T * (G_r * |(S' : ℝ)|) ≤ T * ((2 * (g : ℝ)) * |(S' : ℝ)|) := by gcongr
          _ = 2 * T * ((g : ℝ) * |(S' : ℝ)|) := by ring
      linarith
    · exact le_rfl
  set innerPos : ℝ := ∑ S' ∈ Finset.Icc (1 : ℤ) ⌊X_G⌋, ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
    if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
      T * Real.log (2 + 2 * T / (G_r * (S' : ℝ))) else 0
  have hsymm :
      (∑ S' ∈ (Finset.Icc (-⌊X_G⌋) ⌊X_G⌋).filter (· ≠ 0),
        ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋, boxTerm S' P') = 2 * innerPos := by
    set Pos := Finset.Icc (1 : ℤ) ⌊X_G⌋; set Neg := Finset.Icc (-⌊X_G⌋) (-1 : ℤ)
    have hpart : (Finset.Icc (-⌊X_G⌋) ⌊X_G⌋).filter (· ≠ 0) = Pos ∪ Neg := by
      ext z; simp only [Pos, Neg, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint Pos Neg := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have := (Finset.mem_Icc.mp hz1).1; have := (Finset.mem_Icc.mp hz2).2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hpos_eq : (∑ S' ∈ Pos, ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋, boxTerm S' P') = innerPos := by
      refine Finset.sum_congr rfl fun S' hS' ↦ Finset.sum_congr rfl fun P' _ ↦ ?_
      have h1 : (0 : ℝ) < (S' : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hS').1; omega : (0 : ℤ) < S')
      dsimp [boxTerm]; rw [abs_of_pos h1]
    have hneg_Icc : ∀ {a b z : ℤ}, z ∈ Finset.Icc (-b) (-a) → -z ∈ Finset.Icc a b :=
      fun hz ↦ by simp only [Finset.mem_Icc] at hz ⊢; omega
    have hneg_Icc' : ∀ {a b z : ℤ}, z ∈ Finset.Icc a b → -z ∈ Finset.Icc (-b) (-a) :=
      fun hz ↦ by simp only [Finset.mem_Icc] at hz ⊢; omega
    have hIcc_symm : ∀ z : ℤ, z ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋ → -z ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋ :=
      fun z hz ↦ by simp only [Finset.mem_Icc] at hz ⊢; omega
    have hneg_eq : (∑ S' ∈ Neg, ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋, boxTerm S' P') = innerPos := by
      rw [← hpos_eq]
      refine Finset.sum_bij (fun S' _ ↦ -S') (fun _ hz ↦ hneg_Icc hz)
        (fun _ _ _ _ h ↦ by omega) (fun z hz ↦ ⟨-z, hneg_Icc' hz, by omega⟩)
        (fun S' _ ↦ Finset.sum_bij (fun P' _ ↦ -P') (fun P' hz ↦ hIcc_symm P' hz)
          (fun _ _ _ _ h ↦ by omega) (fun P' hz ↦ ⟨-P', hIcc_symm P' hz, by omega⟩)
          (fun P' _ ↦ by
            dsimp [boxTerm]; simp only [Int.cast_neg, abs_neg]
            have hiff : ((k : ZMod r) * (S' : ZMod r) = (P' : ZMod r)) ↔
                ((k : ZMod r) * -(S' : ZMod r) = -(P' : ZMod r)) := by simp [mul_neg, neg_inj]
            by_cases hcond : ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r)
            · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
            · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond)]))
    rw [hpos_eq, hneg_eq]; ring
  exact hstep1.trans_eq hsymm

private lemma not_dvd_block_le {r : ℕ} (hr : r.Prime) {θ K₀ C_S C_P T : ℝ}
    (hC_S : 0 < C_S) (hC_P : 0 < C_P) (hT : 1 ≤ T) (hK₀_pos : 0 < K₀)
    (hK₀ : ∀ {r : ℕ}, 2 ≤ r → ∀ {k : ℤ}, k = ⌊(r : ℝ) * θ⌋ → ∀ {M N : ℝ},
      1 ≤ N → N ≤ M → M < (r : ℝ) / 2 →
        ((((Finset.Icc 1 ⌊N⌋ ×ˢ Finset.Icc (-⌊M⌋) ⌊M⌋).filter
          (fun p : ℤ × ℤ ↦ ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r))).card : ℝ)) ≤
          K₀ * N / (Real.log (2 + (r : ℝ) / M)) ^ ((1 : ℝ) / ((1 : ℝ) / 3)))
    {j : ℕ} (hj1 : 1 ≤ j) (hN_ne : ⌊C_S * T⌋₊ ≠ 0) (hjJ : j ≤ Nat.log 2 ⌊C_S * T⌋₊ + 1) :
    let C_M : ℝ := max (2 * C_P) (4 * C_S)
    let C_log : ℝ := 10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)
    let q : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 10)
    let C_geom : ℝ := (q / (q - 1)) * (4 * C_S) ^ ((9 : ℝ) / 10)
    (∑ g ∈ (Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j)).filter
        (fun g ↦ g ≤ ⌊C_S * T⌋₊ ∧ ¬ r ∣ g),
      (g.divisors.card : ℝ) *
        ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
          ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
            if ((approxNum r θ : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
              T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0) ≤
    (4 * C_log * C_geom) * T ^ 2 * (j : ℝ) *
      (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j) + notDvdTailTerm C_M K₀ T r j) := by
  classical
  set N : ℕ := ⌊C_S * T⌋₊; set C_M : ℝ := max (2 * C_P) (4 * C_S)
  set C_log : ℝ := 10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)
  set q : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 10)
  set C_geom : ℝ := (q / (q - 1)) * (4 * C_S) ^ ((9 : ℝ) / 10)
  set k : ℤ := approxNum r θ; set G : ℕ := 2 ^ j; set G_r : ℝ := (2 : ℝ) ^ j
  have hG_cast : (G : ℝ) = G_r := by dsimp [G, G_r]; push_cast; rfl
  have hC_M_pos : 0 < C_M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have h2CP : 2 * C_P ≤ C_M := le_max_left _ _
  have h4CS : 4 * C_S ≤ C_M := le_max_right _ _
  have hG_pos : 0 < G_r := by dsimp [G_r]; positivity
  have hG_eq2 : G_r = 2 * (2 : ℝ) ^ (j - 1) := by
    have hnat : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    dsimp [G_r]; exact_mod_cast hnat
  have hG_le : G_r ≤ 2 * C_S * T := by
    have hpow_le : 2 ^ (j - 1) ≤ N :=
      (Nat.pow_le_pow_right (by decide) (by omega : j - 1 ≤ Nat.log 2 N)).trans
        (Nat.pow_log_le_self 2 hN_ne)
    have hpow_r : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ C_S * T :=
      (by exact_mod_cast hpow_le : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ (N : ℝ)).trans
        (Nat.floor_le (by positivity))
    push_cast at hpow_r; linarith
  set M' : ℝ := C_M * T ^ 2 / G_r; set X_G : ℝ := 2 * C_S * T / G_r
  set innerPos : ℝ := ∑ S' ∈ Finset.Icc (1 : ℤ) ⌊X_G⌋, ∑ P' ∈ Finset.Icc (-⌊M'⌋) ⌊M'⌋,
    if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
      T * Real.log (2 + 2 * T / (G_r * (S' : ℝ))) else 0
  have hinnerPos_le := not_dvd_innerPos_le hr hC_S hC_M_pos h4CS hT hK₀_pos hK₀ hG_le
  set F := (Finset.Ico ((2 : ℕ) ^ (j - 1)) G).filter (fun g ↦ g ≤ N ∧ ¬ r ∣ g)
  have htau_G : ∑ g ∈ F, (g.divisors.card : ℝ) ≤ G_r * (2 * (j : ℝ)) := by
    have hsub_G : F ⊆ Finset.Icc 1 G := fun g hg ↦ by
      rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hg).1 with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.one_le_pow _ _ (by decide)).trans h1, h2.le⟩
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogG : 1 + Real.log (G : ℝ) ≤ 2 * (j : ℝ) := by
      have hj_r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have h1 : Real.log (G : ℝ) = (j : ℝ) * Real.log 2 := by
        dsimp [G]; push_cast; rw [Real.log_pow]
      nlinarith
    calc ∑ g ∈ F, (g.divisors.card : ℝ) ≤ ∑ g ∈ Finset.Icc 1 G, (g.divisors.card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_G fun _ _ _ ↦ by positivity
      _ ≤ (G : ℝ) * (1 + Real.log (G : ℝ)) :=
          sum_card_divisors_Icc_le G (Nat.one_le_pow _ _ (by decide))
      _ ≤ (G : ℝ) * (2 * (j : ℝ)) := by gcongr
      _ = G_r * (2 * (j : ℝ)) := by rw [hG_cast]
  have hinnerPos_nn : 0 ≤ innerPos := Finset.sum_nonneg fun S' hS' ↦ Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · have hS_pos : (0 : ℝ) < (S' : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hS').1; omega : (0 : ℤ) < S')
      have harg_nn : 0 ≤ 2 * T / (G_r * (S' : ℝ)) := by positivity
      exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
    · exact le_rfl
  let innerG : ℕ → ℝ := fun g ↦
    ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
      ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
        if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0
  have hg_inner_le : ∀ g ∈ F, innerG g ≤ 2 * innerPos := fun g hg ↦ by
    have h1 : ((2 ^ (j - 1) : ℕ) : ℝ) ≤ (g : ℝ) := by
      exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hg).1).1
    push_cast at h1; exact not_dvd_symm_inner_le hC_S hC_P h2CP hT (by linarith)
  calc (∑ g ∈ F, (g.divisors.card : ℝ) * innerG g)
      ≤ (∑ g ∈ F, (g.divisors.card : ℝ)) * (2 * innerPos) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun g hg ↦
          mul_le_mul_of_nonneg_left (hg_inner_le g hg) (Nat.cast_nonneg _)
    _ ≤ (G_r * (2 * (j : ℝ))) * (2 * (C_log * C_geom * (T ^ 2 / G_r) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j))) := by gcongr
    _ = (4 * C_log * C_geom) * T ^ 2 * (j : ℝ) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * G_r) + notDvdTailTerm C_M K₀ T r j) := by
        field_simp [hG_pos.ne']; ring

private lemma not_dvd_tail_sum_le {r J : ℕ} (hr : r.Prime) {K₀ C_M C_D T : ℝ}
    (hK₀_pos : 0 < K₀) (hC_M_pos : 0 < C_M) (hC_D_pos : 0 < C_D) (hT : 1 ≤ T)
    (hC_D : ∀ s : ℤ, (∑' j : ℕ, if max 1 s ≤ (j : ℤ) then
      (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0) ≤ C_D * ((max 1 s : ℤ) : ℝ)) :
    ∑ j ∈ Finset.Icc 1 J, (j : ℝ) * notDvdTailTerm C_M K₀ T r j ≤
      K₀ * (Real.log 2)⁻¹ ^ 3 * C_D * (1 + (2 * C_M / Real.log 2) * (T ^ 2 / (r : ℝ))) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set X₀ : ℝ := 2 * C_M * T ^ 2 / (r : ℝ)
  have hX₀_pos : 0 < X₀ := by positivity
  set s : ℤ := ⌊Real.log X₀ / Real.log 2⌋
  have hs_le : (s : ℝ) ≤ Real.log X₀ / Real.log 2 := Int.floor_le _
  have hlt_s1 : Real.log X₀ / Real.log 2 < (s : ℝ) + 1 := Int.lt_floor_add_one _
  have hpt : ∀ j ∈ Finset.Icc 1 J, (j : ℝ) * notDvdTailTerm C_M K₀ T r j ≤
      K₀ * (Real.log 2)⁻¹ ^ 3 *
        (if max 1 s ≤ (j : ℤ) then (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0) := by
    intro j hj; have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    dsimp [notDvdTailTerm]
    by_cases hcond : X₀ < (2 : ℝ) ^ j
    · rw [ite_eq_left hcond]
      have hlog_lt : Real.log X₀ < (j : ℝ) * Real.log 2 := by
        simpa [Real.log_pow] using Real.log_lt_log hX₀_pos hcond
      have hs_lt_j : s < (j : ℤ) := by
        exact_mod_cast (by linarith [(div_lt_iff₀ hlog2_pos).mpr hlog_lt] : (s : ℝ) < (j : ℝ))
      have hmax_le : max 1 s ≤ (j : ℤ) := max_le (by omega) hs_lt_j.le
      have hdiff_ge1 : (1 : ℤ) ≤ (j : ℤ) - s := by omega
      rw [ite_eq_left hmax_le, max_eq_right hdiff_ge1]
      have hlog_lb : Real.log 2 * (((j : ℤ) - s : ℤ) : ℝ) ≤
          Real.log (2 + (r : ℝ) * (2 : ℝ) ^ j / (C_M * T ^ 2)) := by
        rw [show (r : ℝ) * (2 : ℝ) ^ j / (C_M * T ^ 2) = 2 * (2 : ℝ) ^ j / X₀ by
          dsimp [X₀]; field_simp [hr_pos.ne', hC_M_pos.ne', (by linarith : T ≠ 0)]]
        have h1 : Real.log (2 * (2 : ℝ) ^ j / X₀) ≤ Real.log (2 + 2 * (2 : ℝ) ^ j / X₀) :=
          Real.log_le_log (by positivity) (by linarith)
        have h2 : Real.log (2 * (2 : ℝ) ^ j / X₀) = ((j : ℝ) + 1) * Real.log 2 - Real.log X₀ := by
          rw [Real.log_div (by positivity) hX₀_pos.ne',
            Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
        have h3 : Real.log X₀ < ((s : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hlt_s1
        push_cast; linarith
      have hden_pos : 0 < Real.log 2 * (((j : ℤ) - s : ℤ) : ℝ) :=
        mul_pos hlog2_pos (by exact_mod_cast hdiff_ge1)
      have hcube : (Real.log 2 * (((j : ℤ) - s : ℤ) : ℝ)) ^ 3 ≤
          (Real.log (2 + (r : ℝ) * (2 : ℝ) ^ j / (C_M * T ^ 2))) ^ 3 :=
        pow_le_pow_left₀ hden_pos.le hlog_lb 3
      have hdiv_le := div_le_div_of_nonneg_left hK₀_pos.le (pow_pos hden_pos 3) hcube
      refine (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg j)).trans_eq ?_
      rw [mul_pow]; field_simp [hlog2_pos.ne']
    · rw [ite_eq_right hcond, mul_zero]; split_ifs
      · have : (1 : ℝ) ≤ ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) := by exact_mod_cast le_max_left 1 _
        positivity
      · norm_num
  have hmax_s_le : ((max 1 s : ℤ) : ℝ) ≤ 1 + (2 * C_M / Real.log 2) * (T ^ 2 / (r : ℝ)) := by
    by_cases hs1 : s ≤ 1
    · rw [max_eq_left hs1]; push_cast; exact le_add_of_nonneg_right (by positivity)
    · push Not at hs1; rw [max_eq_right hs1.le]
      have hlog_X₀ : Real.log X₀ ≤ X₀ := by linarith [Real.log_le_sub_one_of_pos hX₀_pos]
      have h1 := hs_le.trans (div_le_div_of_nonneg_right hlog_X₀ hlog2_pos.le)
      linarith [show X₀ / Real.log 2 = (2 * C_M / Real.log 2) * (T ^ 2 / (r : ℝ)) by
        dsimp [X₀]; ring]
  calc ∑ j ∈ Finset.Icc 1 J, (j : ℝ) * notDvdTailTerm C_M K₀ T r j
      ≤ (K₀ * (Real.log 2)⁻¹ ^ 3) * ∑ j ∈ Finset.Icc 1 J,
          (if max 1 s ≤ (j : ℤ) then (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ (K₀ * (Real.log 2)⁻¹ ^ 3) * ∑' j : ℕ,
          (if max 1 s ≤ (j : ℤ) then (j : ℝ) / ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) ^ 3 else 0) := by
        gcongr; exact (summable_dyadicGNumerics s).sum_le_tsum _ fun j _ ↦ by
          split_ifs
          · have : (1 : ℝ) ≤ ((max 1 ((j : ℤ) - s) : ℤ) : ℝ) := by
              exact_mod_cast le_max_left 1 _
            positivity
          · exact le_rfl
    _ ≤ K₀ * (Real.log 2)⁻¹ ^ 3 * C_D * (1 + (2 * C_M / Real.log 2) * (T ^ 2 / (r : ℝ))) :=
        (mul_le_mul_of_nonneg_left
          ((hC_D s).trans (mul_le_mul_of_nonneg_left hmax_s_le hC_D_pos.le))
          (by positivity : 0 ≤ K₀ * (Real.log 2)⁻¹ ^ 3)).trans_eq (by ring)

private lemma exists_sum_not_dvd_r_le {θ C : ℝ} (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ))
    {C_S C_P : ℝ} (hC_S : 0 < C_S) (hC_P : 0 < C_P) :
    ∃ K_A : ℝ, 0 < K_A ∧
      ∀ {r : ℕ}, r.Prime → ∀ {T : ℝ}, 1 ≤ T →
        (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ ¬ r ∣ g),
          (g.divisors.card : ℝ) *
            ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
              ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
                if ((approxNum r θ : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
                  T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|))
                else 0) ≤ K_A * (T ^ 2 + T ^ 4 / (r : ℝ)) := by
  have hθ_third : ∀ q : ℕ, 1 ≤ q →
      C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 3)) ≤ Real.distInt ((q : ℝ) * θ) := fun q hq ↦ by
    have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq : (1 : ℝ) ≤ q)
      (by norm_num : (1 : ℝ) / 4 ≤ (1 : ℝ) / 3)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le).trans (hθ q hq)
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_congr_line_card_le_of_exp_rpow θ hC (by norm_num) hθ_third
  obtain ⟨C_D, hC_D_pos, hC_D⟩ := exists_tsum_dyadicGNumerics_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_M : ℝ := max (2 * C_P) (4 * C_S)
  have hC_M_pos : 0 < C_M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let q : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 10)
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hqsub_pos : 0 < q - 1 := by linarith
  let C_log : ℝ := 10 * (2 + C_S⁻¹) ^ ((1 : ℝ) / 10) * (4 * C_S) ^ ((1 : ℝ) / 10)
  let C_geom : ℝ := (q / (q - 1)) * (4 * C_S) ^ ((9 : ℝ) / 10)
  let C_blk : ℝ := 4 * C_log * C_geom
  let K₁ : ℝ := 8 * C_blk * C_M; let K₂ : ℝ := C_blk * K₀ * (Real.log 2)⁻¹ ^ 3 * C_D
  let K_A : ℝ := max K₂ (K₁ + K₂ * (2 * C_M / Real.log 2))
  refine ⟨K_A, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro r hr T hT; classical
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  set k : ℤ := approxNum r θ; set N : ℕ := ⌊C_S * T⌋₊
  rcases eq_or_ne N 0 with hN0 | hN_ne
  · rw [hN0, Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.filter_empty, Finset.sum_empty]
    positivity
  let J : ℕ := Nat.log 2 N + 1
  let termG : ℕ → ℝ := fun g ↦ (g.divisors.card : ℝ) *
    ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
      ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
        if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
          T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0
  let blk : ℕ → Finset ℕ := fun j ↦
    (Finset.Ico ((2 : ℕ) ^ (j - 1)) ((2 : ℕ) ^ j)).filter (fun g ↦ g ≤ N ∧ ¬ r ∣ g)
  have hsum_j1 : ∑ j ∈ Finset.Icc 1 J,
      C_blk * T ^ 2 * (j : ℝ) * (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j)) ≤
      K₁ * (T ^ 4 / (r : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (sum_Icc_nat_div_two_pow_le J)
      (by positivity : 0 ≤ 4 * C_blk * C_M * (T ^ 4 / (r : ℝ)))
    rw [Finset.mul_sum] at h
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans_le (h.trans_eq (by dsimp [K₁]; ring))
  have hsum_j2 : ∑ j ∈ Finset.Icc 1 J, C_blk * T ^ 2 * (j : ℝ) * notDvdTailTerm C_M K₀ T r j ≤
      K₂ * T ^ 2 * (1 + (2 * C_M / Real.log 2) * (T ^ 2 / (r : ℝ))) := by
    have h := mul_le_mul_of_nonneg_left
      (not_dvd_tail_sum_le (J := J) hr hK₀_pos hC_M_pos hC_D_pos hT hC_D)
      (by positivity : 0 ≤ C_blk * T ^ 2)
    rw [Finset.mul_sum] at h
    exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans_le (h.trans_eq (by dsimp [K₂]; ring))
  have hcov_filt : (Finset.Icc 1 N).filter (fun g ↦ ¬ r ∣ g) ⊆ (Finset.Icc 1 J).biUnion blk := by
    intro g hg; rcases Finset.mem_filter.mp hg with ⟨hgI, hndvd⟩
    obtain ⟨j, hj, hg_Ico⟩ := Finset.mem_biUnion.mp (dyadicIco_cover' N hgI)
    exact Finset.mem_biUnion.mpr ⟨j, hj,
      Finset.mem_filter.mpr ⟨hg_Ico, (Finset.mem_Icc.mp hgI).2, hndvd⟩⟩
  have hdisj_filt : ((Finset.Icc 1 J : Finset ℕ) : Set ℕ).PairwiseDisjoint blk :=
    fun j₁ hj₁ j₂ hj₂ hne ↦ (pairwiseDisjoint_dyadicIco J hj₁ hj₂ hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_nn : ∀ g : ℕ, 0 ≤ termG g := fun g ↦
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun S' _ ↦ Finset.sum_nonneg fun P' _ ↦ by
      split_ifs
      · have harg_nn : 0 ≤ T / ((g : ℝ) * |(S' : ℝ)|) := by positivity
        exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      · exact le_rfl)
  calc (∑ g ∈ (Finset.Icc 1 N).filter (fun g ↦ ¬ r ∣ g), termG g)
      ≤ ∑ g ∈ (Finset.Icc 1 J).biUnion blk, termG g :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov_filt fun g _ _ ↦ hsum_nn g
    _ = ∑ j ∈ Finset.Icc 1 J, ∑ g ∈ blk j, termG g := Finset.sum_biUnion hdisj_filt
    _ ≤ ∑ j ∈ Finset.Icc 1 J, C_blk * T ^ 2 * (j : ℝ) *
          (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j) + notDvdTailTerm C_M K₀ T r j) :=
        Finset.sum_le_sum fun _ hj ↦ not_dvd_block_le hr hC_S hC_P hT hK₀_pos hK₀
          (Finset.mem_Icc.mp hj).1 hN_ne (Finset.mem_Icc.mp hj).2
    _ = (∑ j ∈ Finset.Icc 1 J,
          C_blk * T ^ 2 * (j : ℝ) * (4 * C_M * T ^ 2 / ((r : ℝ) * (2 : ℝ) ^ j))) +
          ∑ j ∈ Finset.Icc 1 J, C_blk * T ^ 2 * (j : ℝ) * notDvdTailTerm C_M K₀ T r j := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ K₂ * T ^ 2 + (K₁ + K₂ * (2 * C_M / Real.log 2)) * (T ^ 4 / (r : ℝ)) :=
        (add_le_add hsum_j1 hsum_j2).trans_eq (by ring)
    _ ≤ K_A * (T ^ 2 + T ^ 4 / (r : ℝ)) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### 3. Clean point-counting theorem (Theorem 4.4) and shell corollary -/

private lemma sum_pointCountSP_nz_le_sum_gcd {r : ℕ} (k : ℤ) {C_box C_S C_P K_pc T : ℝ}
    (hK_pc_pos : 0 < K_pc) (hT : 1 ≤ T)
    (hK_pc : ∀ {T : ℝ}, 1 ≤ T → ∀ {S P : ℤ}, S ≠ 0 → |(S : ℝ)| ≤ C_S * T → |(P : ℝ)| ≤ C_P * T ^ 2 →
      (pointCountSP C_box T S P : ℝ) ≤
        K_pc * (T / |(S : ℝ)|) * Real.log (2 + T / |(S : ℝ)|) *
          (congrMulCount (-4 * P) S.natAbs : ℝ)) :
    (∑ S ∈ (Finset.Icc (-⌊C_S * T⌋) ⌊C_S * T⌋).erase 0,
      ∑ P ∈ Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋,
        if ((k : ZMod r) * (S : ZMod r)) = (P : ZMod r) then
          (pointCountSP C_box T S P : ℝ) else 0) ≤
    3 * K_pc * ∑ S ∈ (Finset.Icc (-⌊C_S * T⌋) ⌊C_S * T⌋).erase 0,
      ∑ P ∈ Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋,
        if ((k : ZMod r) * (S : ZMod r)) = (P : ZMod r) then
          ((Nat.gcd S.natAbs P.natAbs).divisors.card : ℝ) *
            (T * Real.log (2 + T / |(S : ℝ)|)) else 0 := by
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun S hS ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun P hP ↦ ?_
  split_ifs
  · have hSne : S ≠ 0 := (Finset.mem_erase.mp hS).1
    have hS_pos : 0 < |(S : ℝ)| := abs_pos.mpr (by exact_mod_cast hSne)
    have hSn_real : (S.natAbs : ℝ) = |(S : ℝ)| := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    have h1 := hK_pc hT hSne ((mem_Icc_floor_iff_abs_le' _ _).mp (Finset.mem_erase.mp hS).2)
      ((mem_Icc_floor_iff_abs_le' _ _).mp hP)
    have h2 : (congrMulCount (-4 * P) S.natAbs : ℝ) ≤
        ((Nat.gcd (4 * P).natAbs S.natAbs).divisors.card : ℝ) * |(S : ℝ)| := by
      have h := congrMulCount_le_divisor_mul (-4 * P) (Int.natAbs_pos.mpr hSne)
      rw [show (-4 * P).natAbs = (4 * P).natAbs by rw [neg_mul, Int.natAbs_neg]] at h
      rw [← hSn_real]; exact_mod_cast h
    have h3 := card_divisors_gcd_four_mul_le P S
    have harg_nn : 0 ≤ T / |(S : ℝ)| := by positivity
    have hlog_nn : 0 ≤ Real.log (2 + T / |(S : ℝ)|) := Real.log_nonneg (by linarith)
    calc (pointCountSP C_box T S P : ℝ)
        ≤ K_pc * (T / |(S : ℝ)|) * Real.log (2 + T / |(S : ℝ)|) *
            ((3 * ((Nat.gcd P.natAbs S.natAbs).divisors.card : ℝ)) * |(S : ℝ)|) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (by gcongr)) (by positivity))
      _ = 3 * K_pc * (((Nat.gcd S.natAbs P.natAbs).divisors.card : ℝ) *
            (T * Real.log (2 + T / |(S : ℝ)|))) := by
          rw [Nat.gcd_comm]; field_simp [hS_pos.ne']
  · simp

private lemma sum_gcd_congr_nz_le_split {r : ℕ} (hr : r.Prime) (k : ℤ) {C_S C_P T : ℝ}
    (hT : 1 ≤ T) :
    (∑ S ∈ (Finset.Icc (-⌊C_S * T⌋) ⌊C_S * T⌋).erase 0,
      ∑ P ∈ Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋,
        if ((k : ZMod r) * (S : ZMod r)) = (P : ZMod r) then
          ((Nat.gcd S.natAbs P.natAbs).divisors.card : ℝ) *
            (T * Real.log (2 + T / |(S : ℝ)|)) else 0) ≤
    (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ r ∣ g),
      (g.divisors.card : ℝ) *
        ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
          ∑ _P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
            T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|))) +
    (∑ g ∈ (Finset.Icc 1 ⌊C_S * T⌋₊).filter (fun g ↦ ¬ r ∣ g),
      (g.divisors.card : ℝ) *
        ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
          ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
            if ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
              T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0) := by
  classical
  have : Fact r.Prime := ⟨hr⟩
  set SB := Finset.Icc (-⌊C_S * T⌋) ⌊C_S * T⌋
  set PB := Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋
  let toGSP : ℤ × ℤ → ℕ × (ℤ × ℤ) := fun p ↦
    let g := Nat.gcd p.1.natAbs p.2.natAbs
    (g, (p.1 / (g : ℤ), p.2 / (g : ℤ)))
  set Dom := ((SB.erase 0) ×ˢ PB).filter fun p : ℤ × ℤ ↦
    ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r)
  let boxG : ℕ → Finset (ℕ × (ℤ × ℤ)) := fun g ↦
    (((Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0)) ×ˢ
      Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋).image (fun q ↦ (g, q))
  set Cod := (Finset.Icc 1 ⌊C_S * T⌋₊).biUnion boxG
  have hed : ∀ a b : ℤ,
      ((Nat.gcd a.natAbs b.natAbs : ℤ) * (a / (Nat.gcd a.natAbs b.natAbs : ℤ)) = a) ∧
      ((Nat.gcd a.natAbs b.natAbs : ℤ) * (b / (Nat.gcd a.natAbs b.natAbs : ℤ)) = b) := fun a b ↦
    ⟨Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)),
     Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))⟩
  have hDom_map : ∀ p ∈ Dom, toGSP p ∈ Cod := fun p hp ↦ by
    rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hS, hP⟩
    have hSne : p.1 ≠ 0 := (Finset.mem_erase.mp hS).1
    have hS_bd := (mem_Icc_floor_iff_abs_le' _ _).mp (Finset.mem_erase.mp hS).2
    have hP_bd := (mem_Icc_floor_iff_abs_le' _ _).mp hP
    set g := Nat.gcd p.1.natAbs p.2.natAbs
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hSne)
    have hg_pos : (0 : ℝ) < g := by positivity
    have hS_nat : (p.1.natAbs : ℝ) ≤ C_S * T := by
      rwa [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    have hg_le_S : (g : ℝ) ≤ (p.1.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hSne) (Nat.gcd_dvd_left _ _)
    obtain ⟨hS_eq, hP_eq⟩ := hed p.1 p.2
    have hS'_ne : p.1 / (g : ℤ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hS_eq; exact hSne hS_eq.symm
    have hbd : ∀ a : ℤ, (g : ℤ) * (a / (g : ℤ)) = a → ∀ B : ℝ, |(a : ℝ)| ≤ B →
        |((a / (g : ℤ) : ℤ) : ℝ)| ≤ B / (g : ℝ) := fun a ha B hB ↦ by
      rw [le_div_iff₀ hg_pos, mul_comm]
      have h : (g : ℝ) * |((a / (g : ℤ) : ℤ) : ℝ)| = |(a : ℝ)| := by
        rw [← abs_of_pos hg_pos, ← abs_mul]; exact_mod_cast congrArg (fun z : ℤ ↦ |(z : ℝ)|) ha
      linarith
    refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_Icc.mpr ⟨hg1, Nat.le_floor (hg_le_S.trans hS_nat)⟩,
      Finset.mem_image.mpr ⟨(p.1 / (g : ℤ), p.2 / (g : ℤ)), Finset.mem_product.mpr ⟨
        Finset.mem_filter.mpr ⟨(mem_Icc_floor_iff_abs_le' _ _).mpr (hbd _ hS_eq _ hS_bd), hS'_ne⟩,
        (mem_Icc_floor_iff_abs_le' _ _).mpr (hbd _ hP_eq _ hP_bd)⟩, rfl⟩⟩
  have hDom_inj : Set.InjOn toGSP (Dom : Set (ℤ × ℤ)) := fun p₁ _ p₂ _ heq ↦ by
    obtain ⟨hS1, hP1⟩ := hed p₁.1 p₁.2; obtain ⟨hS2, hP2⟩ := hed p₂.1 p₂.2
    have hg : Nat.gcd p₁.1.natAbs p₁.2.natAbs = Nat.gcd p₂.1.natAbs p₂.2.natAbs :=
      congrArg Prod.fst heq
    have hS' : p₁.1 / (Nat.gcd p₁.1.natAbs p₁.2.natAbs : ℤ) =
        p₂.1 / (Nat.gcd p₂.1.natAbs p₂.2.natAbs : ℤ) := congrArg (fun x ↦ x.2.1) heq
    have hP' : p₁.2 / (Nat.gcd p₁.1.natAbs p₁.2.natAbs : ℤ) =
        p₂.2 / (Nat.gcd p₂.1.natAbs p₂.2.natAbs : ℤ) := congrArg (fun x ↦ x.2.2) heq
    exact Prod.ext (by rw [← hS1, ← hS2, hS', hg]) (by rw [← hP1, ← hP2, hP', hg])
  let F : ℕ × (ℤ × ℤ) → ℝ := fun x ↦
    if r ∣ x.1 ∨ ((k : ZMod r) * (x.2.1 : ZMod r)) = (x.2.2 : ZMod r) then
      (x.1.divisors.card : ℝ) * (T * Real.log (2 + T / ((x.1 : ℝ) * |(x.2.1 : ℝ)|))) else 0
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦ by
    dsimp [F]; split_ifs
    · have harg_nn : 0 ≤ T / ((x.1 : ℝ) * |(x.2.1 : ℝ)|) := by positivity
      exact mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
    · exact le_rfl
  have hDom_eval : ∀ p ∈ Dom,
      ((Nat.gcd p.1.natAbs p.2.natAbs).divisors.card : ℝ) * (T * Real.log (2 + T / |(p.1 : ℝ)|)) =
        F (toGSP p) := fun p hp ↦ by
    have hmod : ((k : ZMod r) * (p.1 : ZMod r)) = (p.2 : ZMod r) := (Finset.mem_filter.mp hp).2
    set g := Nat.gcd p.1.natAbs p.2.natAbs; obtain ⟨hg_S, hg_P⟩ := hed p.1 p.2
    have hcond : r ∣ g ∨ ((k : ZMod r) * ((p.1 / (g : ℤ) : ℤ) : ZMod r)) =
        ((p.2 / (g : ℤ) : ℤ) : ZMod r) := by
      by_cases hrg : r ∣ g
      · exact Or.inl hrg
      · refine Or.inr (mul_left_cancel₀ (by rwa [Ne, ZMod.natCast_eq_zero_iff]) ?_)
        have h1 : (p.1 : ZMod r) = (g : ZMod r) * ((p.1 / (g : ℤ) : ℤ) : ZMod r) := by
          nth_rw 1 [← hg_S]; push_cast; rfl
        have h2 : (p.2 : ZMod r) = (g : ZMod r) * ((p.2 / (g : ℤ) : ℤ) : ZMod r) := by
          nth_rw 1 [← hg_P]; push_cast; rfl
        rw [← h2, ← hmod, h1]; ring
    have habs_eq : (g : ℝ) * |((p.1 / (g : ℤ) : ℤ) : ℝ)| = |(p.1 : ℝ)| := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g), ← abs_mul]
      exact_mod_cast congrArg (fun z : ℤ ↦ |(z : ℝ)|) hg_S
    dsimp [F, toGSP]; rw [ite_eq_left hcond, habs_eq]
  have h1 :
      (∑ S ∈ SB.erase 0, ∑ P ∈ PB,
        if ((k : ZMod r) * (S : ZMod r)) = (P : ZMod r) then
          ((Nat.gcd S.natAbs P.natAbs).divisors.card : ℝ) *
            (T * Real.log (2 + T / |(S : ℝ)|)) else 0) ≤ ∑ x ∈ Cod, F x := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_congr rfl hDom_eval,
      ← Finset.sum_image hDom_inj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ hF_nn x
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hDom_map p hp
  have hdisj_Cod : ((Finset.Icc 1 ⌊C_S * T⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint boxG :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hx1 hx2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
      exact hne (congrArg Prod.fst h2).symm
  have hbox_eq : ∀ g : ℕ, ∑ x ∈ boxG g, F x = (g.divisors.card : ℝ) *
      ∑ S' ∈ (Finset.Icc (-⌊C_S * T / (g : ℝ)⌋) ⌊C_S * T / (g : ℝ)⌋).filter (· ≠ 0),
        ∑ P' ∈ Finset.Icc (-⌊C_P * T ^ 2 / (g : ℝ)⌋) ⌊C_P * T ^ 2 / (g : ℝ)⌋,
          if r ∣ g ∨ ((k : ZMod r) * (S' : ZMod r)) = (P' : ZMod r) then
            T * Real.log (2 + T / ((g : ℝ) * |(S' : ℝ)|)) else 0 := fun g ↦ by
    dsimp [boxG]; rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h),
      Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [F]; split_ifs <;> ring
  refine h1.trans_eq ?_
  dsimp [Cod]
  rw [Finset.sum_biUnion hdisj_Cod, ← Finset.sum_filter_add_sum_filter_not _ (fun g ↦ r ∣ g)]
  congr 1 <;> refine Finset.sum_congr rfl fun g hg ↦ ?_ <;> rw [hbox_eq g] <;> congr 1 <;>
    refine Finset.sum_congr rfl fun S' _ ↦ Finset.sum_congr rfl fun P' _ ↦ ?_
  · rw [ite_eq_left (Or.inl (Finset.mem_filter.mp hg).2)]
  · simp only [(Finset.mem_filter.mp hg).2, false_or]

/-- **Clean point-counting estimate** (Theorem 4.4): under the
Diophantine assumption $\|q\theta\| \ge C \exp(-q^{1/4})$ for $q \ge 1$, there is a constant
$K > 0$ depending only on $\theta, C, C_{\mathrm{box}}, C_S, C_P$ such that for every prime $r$
and $T \ge 1$,
$\sum_{|S| \le C_S T,\, |P| \le C_P T^2,\, kS \equiv P \pmod r} N_{S,P}(T) \le K (T^2 + T^4 / r)$
with $k = \lfloor r\theta \rfloor$. -/
theorem exists_sum_pointCountSP_le {θ C : ℝ} (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ))
    {C_box C_S C_P : ℝ} (hC_box : 0 < C_box) (hC_S : 0 < C_S) (hC_P : 0 < C_P) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {r : ℕ}, r.Prime → ∀ {T : ℝ}, 1 ≤ T →
        (∑ S ∈ Finset.Icc (-⌊C_S * T⌋) ⌊C_S * T⌋,
          ∑ P ∈ Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋,
            if ((approxNum r θ : ZMod r) * (S : ZMod r)) = (P : ZMod r) then
              (pointCountSP C_box T S P : ℝ)
            else 0) ≤ K * (T ^ 2 + T ^ 4 / (r : ℝ)) := by
  obtain ⟨K_0, hK_0_pos, hK_0⟩ := exists_sum_pointCountSP_zero_le hC_box hC_P
  obtain ⟨K_pc, hK_pc_pos, hK_pc⟩ := exists_pointCountSP_le_congrMulCount hC_box hC_S hC_P
  obtain ⟨K_B, hK_B_pos, hK_B⟩ := exists_sum_dvd_r_le hC_S hC_P
  obtain ⟨K_A, hK_A_pos, hK_A⟩ := exists_sum_not_dvd_r_le hC hθ hC_S hC_P
  refine ⟨K_0 + 3 * K_pc * (K_A + K_B), by positivity, ?_⟩
  intro r hr T hT; classical
  set k : ℤ := approxNum r θ
  set SB := Finset.Icc (-⌊C_S * T⌋) ⌊C_S * T⌋
  set PB := Finset.Icc (-⌊C_P * T ^ 2⌋) ⌊C_P * T ^ 2⌋
  have h0_mem : (0 : ℤ) ∈ SB := by
    rw [mem_Icc_floor_iff_abs_le']; simp only [Int.cast_zero, abs_zero]; positivity
  rw [← Finset.add_sum_erase SB _ h0_mem]
  have hnz_step1 := sum_pointCountSP_nz_le_sum_gcd (r := r) k hK_pc_pos hT hK_pc
  have hnz_split := sum_gcd_congr_nz_le_split hr (C_S := C_S) (C_P := C_P) k hT
  have hT2_nn : 0 ≤ T ^ 2 := sq_nonneg T
  have hnz_step2 := (hnz_split.trans (add_le_add (hK_B hr hT) (hK_A hr hT))).trans
    (show K_B * (T ^ 4 / (r : ℝ)) + K_A * (T ^ 2 + T ^ 4 / (r : ℝ)) ≤
        (K_A + K_B) * (T ^ 2 + T ^ 4 / (r : ℝ)) by nlinarith)
  have hnz := (hnz_step1.trans (mul_le_mul_of_nonneg_left hnz_step2 (by positivity))).trans_eq
    (by ring : 3 * K_pc * ((K_A + K_B) * (T ^ 2 + T ^ 4 / (r : ℝ))) =
      3 * K_pc * (K_A + K_B) * (T ^ 2 + T ^ 4 / (r : ℝ)))
  linarith [add_le_add (hK_0 hr k hT) hnz]

/-- **Dyadic shell fourth-moment bound** (Section 4 corollary of Lemma 3.2 and Theorem 4.4):
under $\|q\theta\| \ge C \exp(-q^{1/4})$ for $q \ge 1$, there exists $K > 0$ depending only on
$\theta$ and $C$ such that $\mathcal{N}_4(I_j) \le K (T_j^2 + T_j^4 / r)$ for every prime $r$,
every $x > 0$, and every dyadic shell $j \in \mathbb{N}$. -/
theorem exists_dualQuadCongCount_le {θ C : ℝ} (hC : 0 < C)
    (hθ : ∀ q : ℕ, 1 ≤ q → C * Real.exp (-(q : ℝ) ^ ((1 : ℝ) / 4)) ≤
      Real.distInt ((q : ℝ) * θ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {r : ℕ}, r.Prime → ∀ {x : ℝ}, 0 < x → ∀ j : ℕ,
        (dualQuadCongCount r (approxNum r θ) (dyadicFreqSet x r j) : ℝ) ≤
          K * ((dyadicFreqScale x r j) ^ 2 + (dyadicFreqScale x r j) ^ 4 / (r : ℝ)) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_sum_pointCountSP_le hC hθ
    (C_box := 4) (C_S := 4) (C_P := 2) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨K, hK_pos, fun {r} hr {x} hx j ↦ ?_⟩
  have hT1 : 1 ≤ dyadicFreqScale x r j := by
    rw [dyadicFreqScale_def]
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hrx_nn : 0 ≤ (r : ℝ) / x := by positivity
    nlinarith
  have hnat := (Nat.cast_le (α := ℝ)).mpr
    (dualQuadCongCount_le_sum_pointCountSP hr.one_le (approxNum r θ) hx j)
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] at hnat
  exact hnat.trans (hK hr hT1)

end Papers.arxiv_2411_14181
