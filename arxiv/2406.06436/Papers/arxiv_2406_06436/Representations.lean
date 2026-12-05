module

/- Source paper attribution (adapted work):
Title: On other two representations of the C-recursive integer sequences by terms in modular
arithmetic
Authors: Mihai Prunescu
Source: arXiv:2406.06436, https://arxiv.org/abs/2406.06436
Copyright: Copyright (c) 2024 Mihai Prunescu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2406_06436.GenMonicPoly
public import Papers.arxiv_2406_06436.ModularExtraction

/-!
# Remainder–Quotient and Remainder–Remainder Representations

This module formalizes the two general modular arithmetic term representations for C-recursive
natural-number sequences `s : ℕ → ℕ` of degree `d ≥ 2`: the remainder–quotient representation
and the remainder–remainder representation.

## Main declarations

* `modDiv_rep`, `floor_modDiv_rep`: remainder–quotient representation for C-recursive sequences
  of natural numbers of degree `d ≥ 2`.
* `modMod_rep`, `real_modMod_rep`: remainder–remainder representation for C-recursive sequences of
  natural numbers of degree `d ≥ 2` with nonzero trailing coefficient.

## Source correspondence

* Section 4 (`arXiv:2406.06436`, `Theoremmoddivrep`): `modDiv_rep`, `floor_modDiv_rep`.
* Section 5 (`arXiv:2406.06436`, `Theoremmodmodrep`): `modMod_rep`, `real_modMod_rep`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06436

open Finset Filter Polynomial Topology

section RemainderQuotient

private lemma rpow_half_le_pow_natCeil (b : ℕ) (hb : 1 ≤ b) (n : ℕ) :
    (b : ℝ) ^ ((n : ℝ) / 2) ≤ (b : ℝ) ^ (Nat.ceil ((n : ℝ) / 2)) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hb1 (Nat.le_ceil ((n : ℝ) / 2))

private lemma pow_natCeil_le_rpow_two_thirds (b : ℕ) (hb : 1 ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    (b : ℝ) ^ (Nat.ceil ((n : ℝ) / 2)) ≤ (b : ℝ) ^ (2 * (n : ℝ) / 3) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [← Real.rpow_natCast, natCeil_div_two_eq]
  refine Real.rpow_le_rpow_of_exponent_le hb1 ?_
  rcases Nat.eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  · have hdivR : (2 : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.mul_div_le (n + 1) 2
    have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith

private lemma list_range_map_rpow_sum (m : ℕ) (c Y : ℝ) :
    ((List.range m).map fun i : ℕ ↦ c * Y ^ ((i : ℝ) + 1 / 3)).sum =
      c * ∑ i ∈ Finset.range m, Y ^ ((i : ℝ) + 1 / 3) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ, mul_add]

private lemma eval_map_recurrencePoly_int (d : ℕ) (α : Fin d → ℤ) (x : ℤ) :
    (((recurrencePoly d α).eval x : ℤ) : ℝ) =
      ((recurrencePoly d α).map (Int.castRingHom ℝ)).eval (x : ℝ) := by
  rw [eval_recurrencePoly, eval_map, recurrencePoly_def, eval₂_add, eval₂_X_pow, eval₂_finsetSum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma remPoly_coeff_mul_pow_abs_lt {d b b₁ : ℕ} (hb₁ : 1 ≤ b₁) (hb : b₁ ≤ b)
    {α : Fin d → ℤ} {s : ℕ → ℕ}
    (hc : ∀ k : ℕ, d - 1 ≤ k → ∀ i : ℕ, i < d →
      |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| < (b₁ : ℝ) ^ ((k : ℝ) / 3))
    {k n i : ℕ} (hk : d - 1 ≤ k) (hkn : k ≤ n) (hi : i < d) :
    |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| * ((b : ℝ) ^ n) ^ i <
      ((b : ℝ) ^ n) ^ ((i : ℝ) + 1 / 3) := by
  have hb₁1 : (1 : ℝ) ≤ (b₁ : ℝ) := by exact_mod_cast hb₁
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := pow_pos hb0 n
  have hcoeff_lt : |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| <
      ((b : ℝ) ^ n) ^ ((1 : ℝ) / 3) := by
    calc
      |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)|
        < (b₁ : ℝ) ^ ((k : ℝ) / 3) := hc k hk i hi
      _ ≤ (b₁ : ℝ) ^ ((n : ℝ) / 3) := by
          refine Real.rpow_le_rpow_of_exponent_le hb₁1 ?_
          have hknR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          linarith
      _ ≤ (b : ℝ) ^ ((n : ℝ) / 3) :=
          Real.rpow_le_rpow (Nat.cast_nonneg b₁) (by exact_mod_cast hb) (by positivity)
      _ = ((b : ℝ) ^ n) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le]
          congr 1
          ring
  calc
    |((remPoly d α (fun m ↦ (s m : ℤ)) k).coeff i : ℝ)| * ((b : ℝ) ^ n) ^ i
      < ((b : ℝ) ^ n) ^ ((1 : ℝ) / 3) * ((b : ℝ) ^ n) ^ i :=
        mul_lt_mul_of_pos_right hcoeff_lt (pow_pos hbn_pos i)
    _ = ((b : ℝ) ^ n) ^ ((i : ℝ) + 1 / 3) := by
        rw [← Real.rpow_natCast ((b : ℝ) ^ n) i, ← Real.rpow_add hbn_pos]
        congr 1
        ring

private lemma eval_corr_bounds {d : ℕ} (hd : 2 ≤ d) (b : ℕ) (hb : 1 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
    let Y : ℝ := (b : ℝ) ^ n
    Y ^ ((d : ℝ) - 2 + 1 / 2) ≤ (b : ℝ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) ∧
      (b : ℝ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) ≤ Y ^ ((d : ℝ) - 2 + 2 / 3) := by
  intro Y
  have hY_pos : 0 < Y := pow_pos (by exact_mod_cast (by omega : 0 < b)) n
  have hd2_add : ((d - 2 : ℕ) : ℝ) + 2 = (d : ℝ) := by exact_mod_cast (by omega : d - 2 + 2 = d)
  have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by linarith
  constructor
  · rw [pow_add, pow_mul]
    have hpow_eq : Y ^ ((d : ℝ) - 2 + 1 / 2) = Y ^ (d - 2) * (b : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← hd2, Real.rpow_add hY_pos, Real.rpow_natCast]
      congr 1
      dsimp [Y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
      congr 1
      ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left (rpow_half_le_pow_natCeil b hb n) (pow_nonneg hY_pos.le _)
  · rw [pow_add, pow_mul]
    have hpow_eq : Y ^ ((d : ℝ) - 2 + 2 / 3) = Y ^ (d - 2) * (b : ℝ) ^ (2 * (n : ℝ) / 3) := by
      rw [← hd2, Real.rpow_add hY_pos, Real.rpow_natCast]
      congr 1
      dsimp [Y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
      congr 1
      ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left (pow_natCeil_le_rpow_two_thirds b hb hn)
      (pow_nonneg hY_pos.le _)

private lemma modDiv_rep_bounds {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b, b₀ ≤ b → ∀ n, d ≤ n →
      let x : ℤ := (b : ℤ) ^ n
      let corr : ℤ := (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))
      let sZ : ℕ → ℤ := fun m ↦ (s m : ℤ)
      0 ≤ corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α sZ (n - 1)).coeff i * x ^ i ∧
      corr - ∑ i ∈ Finset.range (d - 1), (remPoly d α sZ (n - 1)).coeff i * x ^ i <
        x ^ (d - 1) ∧
      0 ≤ corr - (remPoly d α sZ (n - 1)).eval x ∧
      corr - (remPoly d α sZ (n - 1)).eval x < (recurrencePoly d α).eval x := by
  obtain ⟨b₁, hb₁_ge2, hs_lt, hc_lt⟩ := exists_abs_coeff_remPoly_lt_rpow_div_three hd hs
  let f : GenMonicPoly :=
    { deg := (d : ℝ) - 1 + 1 / 3
      constTerm := 0
      terms := (1, (d : ℝ) - 2 + 2 / 3) ::
        (List.range (d - 1)).map fun i : ℕ ↦ (1, (i : ℝ) + 1 / 3) }
  let g : GenMonicPoly :=
    { deg := (d : ℝ) - 1
      constTerm := 0
      terms := (-1, (d : ℝ) - 2 + 2 / 3) ::
        (List.range (d - 1)).map fun i : ℕ ↦ (-1, (i : ℝ) + 1 / 3) }
  let h : GenMonicPoly :=
    { deg := (d : ℝ) - 2 + 1 / 2
      constTerm := 0
      terms := (List.range (d - 1)).map fun i : ℕ ↦ (-1, (i : ℝ) + 1 / 3) }
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hf_can : f.IsCanonical := by
    rw [GenMonicPoly.isCanonical_iff]
    refine ⟨by dsimp [f]; linarith, fun t ht ↦ ?_⟩
    simp only [f, List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨i, hi, rfl⟩
    · dsimp [f]; constructor <;> linarith
    · have hiR : (i : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ d)
      dsimp [f]; exact ⟨by positivity, by linarith⟩
  have hg_can : g.IsCanonical := by
    rw [GenMonicPoly.isCanonical_iff]
    refine ⟨by dsimp [g]; linarith, fun t ht ↦ ?_⟩
    simp only [g, List.mem_cons, List.mem_map, List.mem_range] at ht
    rcases ht with rfl | ⟨i, hi, rfl⟩
    · dsimp [g]; constructor <;> linarith
    · have hiR : (i : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ d)
      dsimp [g]; exact ⟨by positivity, by linarith⟩
  have hh_can : h.IsCanonical := by
    rw [GenMonicPoly.isCanonical_iff]
    refine ⟨by dsimp [h]; linarith, fun t ht ↦ ?_⟩
    simp only [h, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hiR : (i : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ d)
    dsimp [h]; exact ⟨by positivity, by linarith⟩
  have hf_deg : f.deg < ((recurrencePoly d α : ℤ[X]).natDegree : ℝ) := by
    rw [natDegree_recurrencePoly d α]
    dsimp [f]
    linarith
  obtain ⟨y₀, hy₀⟩ :=
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly d α) hf_can hf_deg
  obtain ⟨y₁, hy₁⟩ := g.exists_pos hg_can
  obtain ⟨y₂, hy₂⟩ := h.exists_pos hh_can
  let yMax : ℝ := max y₀ (max y₁ y₂)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt yMax
  refine ⟨max b₁ m₀, le_trans hb₁_ge2 (le_max_left b₁ m₀), fun b hb n hn ↦ ?_⟩
  have hb₁_le_b : b₁ ≤ b := (le_max_left b₁ m₀).trans hb
  have hm₀_le_b : m₀ ≤ b := (le_max_right b₁ m₀).trans hb
  have hb_ge1 : 1 ≤ b := by omega
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_d : d - 1 ≤ n - 1 := by omega
  have hbn_gt : yMax < ((b : ℝ) ^ n) := by
    have hb_gt_y : yMax < (b : ℝ) := hm₀.trans_le (by exact_mod_cast hm₀_le_b)
    have hb_le_pow : (b : ℝ) ≤ (b : ℝ) ^ n := le_self_pow₀ (by exact_mod_cast hb_ge1) (by omega)
    exact hb_gt_y.trans_le hb_le_pow
  have hB_gt_f : f.eval ((b : ℝ) ^ n) <
      (((recurrencePoly d α).map (Int.castRingHom ℝ)).eval ((b : ℝ) ^ n)) :=
    (hy₀ _ ((le_max_left _ _).trans_lt hbn_gt)).1
  have hg_pos : 0 < g.eval ((b : ℝ) ^ n) :=
    hy₁ _ (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbn_gt)
  have hh_pos : 0 < h.eval ((b : ℝ) ^ n) :=
    hy₂ _ (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbn_gt)
  set Y : ℝ := (b : ℝ) ^ n
  have hY_pos : 0 < Y := by positivity
  have hbn_cast : (((b : ℤ) ^ n : ℤ) : ℝ) = Y := by push_cast; rfl
  let sZ : ℕ → ℤ := fun m ↦ (s m : ℤ)
  have hsum_bound :
      ∑ i ∈ Finset.range (d - 1), |((remPoly d α sZ (n - 1)).coeff i : ℝ)| * Y ^ i <
        ∑ i ∈ Finset.range (d - 1), Y ^ ((i : ℝ) + 1 / 3) := by
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hid : i < d := (Finset.mem_range.mp hi).trans_le (Nat.sub_le d 1)
      exact (remPoly_coeff_mul_pow_abs_lt (by omega : 1 ≤ b₁) hb₁_le_b hc_lt hn_d
        (Nat.sub_le n 1) hid).le
    · exact remPoly_coeff_mul_pow_abs_lt (by omega : 1 ≤ b₁) hb₁_le_b hc_lt hn_d
        (Nat.sub_le n 1) (by omega)
  have hf_eq : f.eval Y = Y ^ ((d : ℝ) - 1 + 1 / 3) + Y ^ ((d : ℝ) - 2 + 2 / 3) +
      ∑ i ∈ Finset.range (d - 1), Y ^ ((i : ℝ) + 1 / 3) := by
    rw [GenMonicPoly.eval_def]
    simp only [f, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_zero]
    rw [list_range_map_rpow_sum, one_mul]
    ring
  have hg_eq : g.eval Y = Y ^ ((d : ℝ) - 1) - Y ^ ((d : ℝ) - 2 + 2 / 3) -
      ∑ i ∈ Finset.range (d - 1), Y ^ ((i : ℝ) + 1 / 3) := by
    rw [GenMonicPoly.eval_def]
    simp only [g, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, add_zero]
    rw [list_range_map_rpow_sum, neg_one_mul]
    ring
  have hh_eq : h.eval Y = Y ^ ((d : ℝ) - 2 + 1 / 2) -
      ∑ i ∈ Finset.range (d - 1), Y ^ ((i : ℝ) + 1 / 3) := by
    rw [GenMonicPoly.eval_def]
    simp only [h, List.map_map, Function.comp_def, add_zero]
    rw [list_range_map_rpow_sum, neg_one_mul]
    ring
  obtain ⟨hcorr_lo, hcorr_hi⟩ := eval_corr_bounds hd b hb_ge1 n hn2
  have hsum_abs_bound :
      |∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ (n - 1)).coeff i : ℝ) * Y ^ i| ≤
        ∑ i ∈ Finset.range (d - 1), |((remPoly d α sZ (n - 1)).coeff i : ℝ)| * Y ^ i := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hY_pos.le i)]
  have hr_bounds := abs_lt.mp (hsum_abs_bound.trans_lt hsum_bound)
  have hs_term_lt : (s n : ℝ) * Y ^ (d - 1) < Y ^ ((d : ℝ) - 1 + 1 / 3) := by
    have hs_b : (s n : ℝ) < Y ^ ((1 : ℝ) / 3) := by
      have h1 : (s n : ℝ) < (b₁ : ℝ) ^ ((n : ℝ) / 3) := hs_lt n hn1
      have h2 : (b₁ : ℝ) ^ ((n : ℝ) / 3) ≤ (b : ℝ) ^ ((n : ℝ) / 3) :=
        Real.rpow_le_rpow (Nat.cast_nonneg b₁) (by exact_mod_cast hb₁_le_b) (by positivity)
      have h3 : (b : ℝ) ^ ((n : ℝ) / 3) = Y ^ ((1 : ℝ) / 3) := by
        dsimp [Y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]
        congr 1
        ring
      exact (h1.trans_le h2).trans_eq h3
    calc
      (s n : ℝ) * Y ^ (d - 1) < Y ^ ((1 : ℝ) / 3) * Y ^ (d - 1) :=
        mul_lt_mul_of_pos_right hs_b (pow_pos hY_pos (d - 1))
      _ = Y ^ ((d : ℝ) - 1 + 1 / 3) := by
        have hd1_add : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
          exact_mod_cast (by omega : d - 1 + 1 = d)
        rw [← Real.rpow_natCast, ← Real.rpow_add hY_pos]
        congr 1
        linarith
  have hneg_rem :
      (-((remPoly d α sZ (n - 1)).eval ((b : ℤ) ^ n) : ℤ) : ℝ) =
        (s n : ℝ) * Y ^ (d - 1) -
          ∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ (n - 1)).coeff i : ℝ) * Y ^ i := by
    have hneg := neg_eval_remPoly hd hs hn_d ((b : ℤ) ^ n)
    have hnk : n - 1 + 1 = n := by omega
    rw [hnk] at hneg
    have hcast := congrArg (Int.cast : ℤ → ℝ) hneg
    simpa [sZ, hbn_cast] using hcast
  have hr0_Z : 0 ≤ (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) -
      ∑ i ∈ Finset.range (d - 1), (remPoly d α sZ (n - 1)).coeff i * ((b : ℤ) ^ n) ^ i := by
    have hltR : (0 : ℝ) < ((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) -
        ∑ i ∈ Finset.range (d - 1), (remPoly d α sZ (n - 1)).coeff i * ((b : ℤ) ^ n) ^ i : ℤ) := by
      push_cast [hbn_cast]
      linarith [hh_pos, hh_eq, hcorr_lo, hr_bounds.2]
    exact (Int.cast_pos.mp hltR).le
  refine ⟨hr0_Z, ?_, ?_, ?_⟩
  · have hltR : (((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) -
        ∑ i ∈ Finset.range (d - 1),
          (remPoly d α sZ (n - 1)).coeff i * ((b : ℤ) ^ n) ^ i : ℤ) : ℝ) <
        ((((b : ℤ) ^ n) ^ (d - 1) : ℤ) : ℝ) := by
      have hd1_add : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast (by omega : d - 1 + 1 = d)
      have hYd1 : Y ^ ((d : ℝ) - 1) = Y ^ (d - 1) := by
        rw [← Real.rpow_natCast Y (d - 1)]
        congr 1
        linarith
      push_cast [hbn_cast]
      linarith [hg_pos, hg_eq, hcorr_hi, hr_bounds.1, hYd1]
    exact Int.cast_lt.mp hltR
  · have hneg := neg_eval_remPoly hd hs hn_d ((b : ℤ) ^ n)
    have hnk : n - 1 + 1 = n := by omega
    rw [hnk] at hneg
    have hsn : 0 ≤ sZ n * ((b : ℤ) ^ n) ^ (d - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (pow_nonneg (Nat.cast_nonneg b) n) (d - 1))
    linarith [hr0_Z, hneg]
  · have hltR : (((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) -
        (remPoly d α sZ (n - 1)).eval ((b : ℤ) ^ n) : ℤ) : ℝ) <
        (((recurrencePoly d α).eval ((b : ℤ) ^ n) : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, eval_map_recurrencePoly_int, hbn_cast,
        sub_eq_add_neg, hneg_rem]
      linarith [hB_gt_f, hf_eq, hs_term_lt, hcorr_hi, hr_bounds.2]
    exact Int.cast_lt.mp hltR

/-- **Remainder–quotient representation (`Theoremmoddivrep`):** for any natural-number sequence
`s : ℕ → ℕ` satisfying a homogeneous linear recurrence of order `d ≥ 2` over `ℤ`, there exist
`n₀ b₀ : ℕ` such that for all `b ≥ b₀` and `n ≥ n₀`,
`s n = ((b ^ (n * (d - 2) + ⌈n / 2⌉₊) + b ^ (n ^ 2) * A(b ^ n)) % B(b ^ n)) / b ^ (n * (d - 1))`.
-/
theorem modDiv_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        (((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
            (b : ℤ) ^ (n ^ 2) * (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n)) %
          (recurrencePoly d α).eval ((b : ℤ) ^ n)) /
          (b : ℤ) ^ (n * (d - 1)) := by
  obtain ⟨b₀, _, hbounds⟩ := modDiv_rep_bounds hd α hs
  refine ⟨d, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hr0, hrx, hM0, hMB⟩ := hbounds b hb n hn
  have hres := modDiv_eq_of_bounds hd α hs (by omega : d - 1 ≤ n - 1)
    ((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) ((b : ℤ) ^ n) hr0 hrx hM0 hMB
  have hnk : n - 1 + 1 = n := by omega
  have hpow1 : ((b : ℤ) ^ n) ^ (n - 1 + 1) = (b : ℤ) ^ (n ^ 2) := by rw [hnk, ← pow_mul, sq]
  have hpow2 : ((b : ℤ) ^ n) ^ (d - 1) = (b : ℤ) ^ (n * (d - 1)) := by rw [← pow_mul]
  rw [hpow1, hpow2, hnk] at hres
  exact hres.symm

/-- Real-floor form of `modDiv_rep`. -/
theorem floor_modDiv_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ⌊((((((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
              (b : ℤ) ^ (n ^ 2) * (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n)) %
            (recurrencePoly d α).eval ((b : ℤ) ^ n)) : ℤ) : ℝ) /
          ((b : ℝ) ^ (n * (d - 1))))⌋ := by
  obtain ⟨b₀, _, hbounds⟩ := modDiv_rep_bounds hd α hs
  refine ⟨d, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hr0, hrx, hM0, hMB⟩ := hbounds b hb n hn
  have hres := floor_modDiv_eq_of_bounds hd α hs (by omega : d - 1 ≤ n - 1)
    ((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) ((b : ℤ) ^ n) hr0 hrx hM0 hMB
  have hnk : n - 1 + 1 = n := by omega
  have hpow1 : ((b : ℤ) ^ n) ^ (n - 1 + 1) = (b : ℤ) ^ (n ^ 2) := by rw [hnk, ← pow_mul, sq]
  have hpow2 : (((((b : ℤ) ^ n : ℤ) : ℝ) ^ (d - 1))) = (b : ℝ) ^ (n * (d - 1)) := by
    push_cast; rw [← pow_mul]
  rw [hpow1, hpow2, hnk] at hres
  exact hres.symm

end RemainderQuotient

section RemainderRemainder

private lemma sign_mul_self_eq_abs (a : ℤ) : Int.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Int.sign_eq_neg_one_of_neg ha, neg_one_mul, abs_of_neg ha]
  · simp
  · rw [Int.sign_eq_one_of_pos ha, one_mul, abs_of_pos ha]

private lemma abs_sign_le_one (a : ℤ) : |Int.sign a| ≤ 1 := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [Int.sign_eq_neg_one_of_neg ha]; norm_num
  · simp
  · rw [Int.sign_eq_one_of_pos ha]; norm_num

private lemma modMod_rep_bounds {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ)
    (hα : α ⟨d - 1, by omega⟩ ≠ 0) {s : ℕ → ℕ}
    (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ b₀ : ℕ, 2 ≤ b₀ ∧ ∀ b, b₀ ≤ b → ∀ n, d ≤ n →
      let x : ℤ := (b : ℤ) ^ n
      let q₀ : ℤ := (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))
      let sZ : ℕ → ℤ := fun m ↦ (s m : ℤ)
      |α ⟨d - 1, by omega⟩| * sZ n < x ∧
      0 ≤ x * q₀ + Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α sZ n).eval x ∧
      x * q₀ + Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α sZ n).eval x <
        (recurrencePoly d α).eval x := by
  have hd0 : 0 < d := by omega
  obtain ⟨b₁, hb₁_ge2, _, hc_lt⟩ := exists_abs_coeff_remPoly_lt_rpow_div_three hd hs
  let f : GenMonicPoly :=
    { deg := (d : ℝ) - 1 + 2 / 3
      constTerm := 0
      terms := (List.range d).map fun i : ℕ ↦ (1, (i : ℝ) + 1 / 3) }
  let g : GenMonicPoly :=
    { deg := (d : ℝ) - 1 + 1 / 2
      constTerm := 0
      terms := (List.range d).map fun i : ℕ ↦ (-1, (i : ℝ) + 1 / 3) }
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hf_can : f.IsCanonical := by
    rw [GenMonicPoly.isCanonical_iff]
    refine ⟨by dsimp [f]; linarith, fun t ht ↦ ?_⟩
    simp only [f, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hiR : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ d)
    dsimp [f]; exact ⟨by positivity, by linarith⟩
  have hg_can : g.IsCanonical := by
    rw [GenMonicPoly.isCanonical_iff]
    refine ⟨by dsimp [g]; linarith, fun t ht ↦ ?_⟩
    simp only [g, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hiR : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ d)
    dsimp [g]; exact ⟨by positivity, by linarith⟩
  have hf_deg : f.deg < ((recurrencePoly d α : ℤ[X]).natDegree : ℝ) := by
    rw [natDegree_recurrencePoly d α]
    dsimp [f]
    linarith
  obtain ⟨y₀, hy₀⟩ :=
    exists_eval_gt_genMonicPoly_of_monic (monic_recurrencePoly d α) hf_can hf_deg
  obtain ⟨y₁, hy₁⟩ := g.exists_pos hg_can
  let yMax : ℝ := max y₀ y₁
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt yMax
  refine ⟨max b₁ m₀, le_trans hb₁_ge2 (le_max_left b₁ m₀), fun b hb n hn ↦ ?_⟩
  have hb₁_le_b : b₁ ≤ b := (le_max_left b₁ m₀).trans hb
  have hm₀_le_b : m₀ ≤ b := (le_max_right b₁ m₀).trans hb
  have hb_ge2 : 2 ≤ b := hb₁_ge2.trans hb₁_le_b
  have hb_ge1 : 1 ≤ b := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_d : d - 1 ≤ n := by omega
  have hbn_gt : yMax < ((b : ℝ) ^ n) := by
    have hb_gt_y : yMax < (b : ℝ) := hm₀.trans_le (by exact_mod_cast hm₀_le_b)
    have hb_le_pow : (b : ℝ) ≤ (b : ℝ) ^ n := le_self_pow₀ (by exact_mod_cast hb_ge1) (by omega)
    exact hb_gt_y.trans_le hb_le_pow
  have hB_gt_f : f.eval ((b : ℝ) ^ n) <
      (((recurrencePoly d α).map (Int.castRingHom ℝ)).eval ((b : ℝ) ^ n)) :=
    (hy₀ _ ((le_max_left _ _).trans_lt hbn_gt)).1
  have hg_pos : 0 < g.eval ((b : ℝ) ^ n) := hy₁ _ ((le_max_right _ _).trans_lt hbn_gt)
  set Y : ℝ := (b : ℝ) ^ n
  have hY_pos : 0 < Y := by positivity
  have hY_gt1 : 1 < Y := one_lt_pow₀ (by exact_mod_cast hb_ge2 : (1 : ℝ) < (b : ℝ)) (by omega)
  have hbn_cast : (((b : ℤ) ^ n : ℤ) : ℝ) = Y := by push_cast; rfl
  let sZ : ℕ → ℤ := fun m ↦ (s m : ℤ)
  have hc0_lt : |((remPoly d α sZ n).coeff 0 : ℝ)| < Y ^ ((1 : ℝ) / 3) := by
    have h0 := remPoly_coeff_mul_pow_abs_lt (by omega : 1 ≤ b₁) hb₁_le_b hc_lt hn_d le_rfl hd0
    simpa only [pow_zero, mul_one, Nat.cast_zero, zero_add] using h0
  have hlead_lt_R : |(α ⟨d - 1, by omega⟩ : ℝ)| * (s n : ℝ) < Y ^ ((1 : ℝ) / 3) := by
    have hc0_eq : (remPoly d α sZ n).coeff 0 = α ⟨d - 1, by omega⟩ * sZ n :=
      coeff_remPoly_zero hd0 α sZ n
    have hcast : |((remPoly d α sZ n).coeff 0 : ℝ)| =
        |(α ⟨d - 1, by omega⟩ : ℝ)| * (s n : ℝ) := by
      rw [hc0_eq]
      dsimp [sZ]
      push_cast
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (s n) : (0 : ℝ) ≤ (s n : ℝ))]
    exact hcast ▸ hc0_lt
  have hlead_lt_Z : |α ⟨d - 1, by omega⟩| * sZ n < (b : ℤ) ^ n := by
    have hY_rpow_lt : Y ^ ((1 : ℝ) / 3) < Y := by
      nth_rw 2 [← Real.rpow_one Y]
      exact Real.rpow_lt_rpow_of_exponent_lt hY_gt1 (by norm_num)
    have hltR : ((|α ⟨d - 1, by omega⟩| * sZ n : ℤ) : ℝ) < (((b : ℤ) ^ n : ℤ) : ℝ) := by
      push_cast [hbn_cast, Int.cast_abs]
      exact hlead_lt_R.trans hY_rpow_lt
    exact Int.cast_lt.mp hltR
  have hsum_bound :
      ∑ i ∈ Finset.range (d - 1), |((remPoly d α sZ n).coeff (i + 1) : ℝ)| * Y ^ (i + 1) <
        ∑ i ∈ Finset.range (d - 1), Y ^ (((i + 1 : ℕ) : ℝ) + 1 / 3) := by
    refine Finset.sum_lt_sum (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hid : i + 1 < d := by have hi' := Finset.mem_range.mp hi; omega
      exact (remPoly_coeff_mul_pow_abs_lt (by omega : 1 ≤ b₁) hb₁_le_b hc_lt hn_d
        le_rfl hid).le
    · exact remPoly_coeff_mul_pow_abs_lt (by omega : 1 ≤ b₁) hb₁_le_b hc_lt hn_d
        le_rfl (by omega)
  have hsum_split :
      ∑ i ∈ Finset.range d, Y ^ ((i : ℝ) + 1 / 3) =
        Y ^ ((1 : ℝ) / 3) + ∑ i ∈ Finset.range (d - 1), Y ^ (((i + 1 : ℕ) : ℝ) + 1 / 3) := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ d), add_comm (d - 1) 1,
      Finset.sum_range_add, Finset.sum_range_one, Nat.cast_zero, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm 1 i]
  have hf_eq : f.eval Y = Y ^ ((d : ℝ) - 1 + 2 / 3) + Y ^ ((1 : ℝ) / 3) +
      ∑ i ∈ Finset.range (d - 1), Y ^ (((i + 1 : ℕ) : ℝ) + 1 / 3) := by
    rw [GenMonicPoly.eval_def]
    simp only [f, List.map_map, Function.comp_def, add_zero]
    rw [list_range_map_rpow_sum, one_mul, hsum_split]
    ring
  have hg_eq : g.eval Y = Y ^ ((d : ℝ) - 1 + 1 / 2) - Y ^ ((1 : ℝ) / 3) -
      ∑ i ∈ Finset.range (d - 1), Y ^ (((i + 1 : ℕ) : ℝ) + 1 / 3) := by
    rw [GenMonicPoly.eval_def]
    simp only [g, List.map_map, Function.comp_def, add_zero]
    rw [list_range_map_rpow_sum, neg_one_mul, hsum_split]
    ring
  obtain ⟨hcorr_lo_sub, hcorr_hi_sub⟩ := eval_corr_bounds hd b hb_ge1 n hn2
  have hcorr_lo : Y ^ ((d : ℝ) - 1 + 1 / 2) ≤
      Y * ((b : ℝ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) := by
    have hpow : Y ^ ((d : ℝ) - 1 + 1 / 2) = Y * Y ^ ((d : ℝ) - 2 + 1 / 2) := by
      rw [← Real.rpow_one_add' hY_pos.le (by linarith)]
      congr 1; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hcorr_lo_sub hY_pos.le
  have hcorr_hi : Y * ((b : ℝ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) ≤
      Y ^ ((d : ℝ) - 1 + 2 / 3) := by
    have hpow : Y ^ ((d : ℝ) - 1 + 2 / 3) = Y * Y ^ ((d : ℝ) - 2 + 2 / 3) := by
      rw [← Real.rpow_one_add' hY_pos.le (by linarith)]
      congr 1; ring
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hcorr_hi_sub hY_pos.le
  have hsign_abs : |(Int.sign (α ⟨d - 1, by omega⟩) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_sign_le_one (α ⟨d - 1, by omega⟩)
  have hsum_abs_bound :
      |((Int.sign (α ⟨d - 1, by omega⟩) : ℝ) * Y *
          ∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ n).coeff (i + 1) : ℝ) * Y ^ i)| ≤
        ∑ i ∈ Finset.range (d - 1), |((remPoly d α sZ n).coeff (i + 1) : ℝ)| * Y ^ (i + 1) := by
    rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hY_pos.le]
    calc
      |(Int.sign (α ⟨d - 1, by omega⟩) : ℝ)| *
          (Y * |∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ n).coeff (i + 1) : ℝ) * Y ^ i|)
        ≤ 1 * (Y * |∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ n).coeff (i + 1) : ℝ) * Y ^ i|) :=
          mul_le_mul_of_nonneg_right hsign_abs (mul_nonneg hY_pos.le (abs_nonneg _))
      _ = Y * |∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ n).coeff (i + 1) : ℝ) * Y ^ i| :=
          one_mul _
      _ ≤ Y * ∑ i ∈ Finset.range (d - 1),
            |((remPoly d α sZ n).coeff (i + 1) : ℝ) * Y ^ i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hY_pos.le
      _ = ∑ i ∈ Finset.range (d - 1),
            |((remPoly d α sZ n).coeff (i + 1) : ℝ)| * Y ^ (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg hY_pos.le i), pow_succ']
          ring
  have htail_bounds := abs_lt.mp (hsum_abs_bound.trans_lt hsum_bound)
  have hM_expr :
      (((((b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
          Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α sZ n).eval ((b : ℤ) ^ n)) : ℤ) : ℝ)) =
        Y * ((b : ℝ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) +
          |(α ⟨d - 1, by omega⟩ : ℝ)| * (s n : ℝ) +
            ((Int.sign (α ⟨d - 1, by omega⟩) : ℝ) * Y *
              ∑ i ∈ Finset.range (d - 1), ((remPoly d α sZ n).coeff (i + 1) : ℝ) * Y ^ i) := by
    have hev := eval_remPoly_eq_add_mul_sum hd0 α sZ n ((b : ℤ) ^ n)
    have hmul : Int.sign (α ⟨d - 1, by omega⟩) * (α ⟨d - 1, by omega⟩ * sZ n) =
        |α ⟨d - 1, by omega⟩| * sZ n := by
      rw [← mul_assoc, sign_mul_self_eq_abs]
    have heqZ : (b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
          Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α sZ n).eval ((b : ℤ) ^ n) =
        (b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
          |α ⟨d - 1, by omega⟩| * sZ n +
            Int.sign (α ⟨d - 1, by omega⟩) * (b : ℤ) ^ n *
              ∑ i ∈ Finset.range (d - 1), (remPoly d α sZ n).coeff (i + 1) * ((b : ℤ) ^ n) ^ i := by
      rw [hev]
      linarith [hmul]
    rw [heqZ]
    push_cast [hbn_cast, Int.cast_abs]
    rfl
  refine ⟨hlead_lt_Z, ?_, ?_⟩
  · have hlead_nonneg : 0 ≤ |(α ⟨d - 1, by omega⟩ : ℝ)| * (s n : ℝ) := by positivity
    have hY13_pos : 0 < Y ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hY_pos _
    have hM_pos_R : (0 : ℝ) <
        (((((b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
          Int.sign (α ⟨d - 1, by omega⟩) * (remPoly d α sZ n).eval ((b : ℤ) ^ n)) : ℤ) : ℝ)) := by
      rw [hM_expr]
      linarith [hg_pos, hg_eq, hcorr_lo, htail_bounds.1, hlead_nonneg, hY13_pos]
    exact (Int.cast_pos.mp hM_pos_R).le
  · have hltR : (((((b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) +
        Int.sign (α ⟨d - 1, by omega⟩) *
          (remPoly d α sZ n).eval ((b : ℤ) ^ n)) : ℤ) : ℝ)) <
        (((recurrencePoly d α).eval ((b : ℤ) ^ n) : ℤ) : ℝ) := by
      rw [hM_expr, eval_map_recurrencePoly_int, hbn_cast]
      linarith [hB_gt_f, hf_eq, hcorr_hi, hlead_lt_R, htail_bounds.2]
    exact Int.cast_lt.mp hltR

/-- **Remainder–remainder representation (`Theoremmodmodrep`):** for any natural-number sequence
`s : ℕ → ℕ` satisfying a homogeneous linear recurrence of order `d ≥ 2` over `ℤ` with nonzero
trailing coefficient `α ⟨d - 1, _⟩ ≠ 0`, there exist `n₀ b₀ : ℕ` such that for all `b ≥ b₀` and
`n ≥ n₀`, `s n` equals the double remainder divided by `|α ⟨d - 1, _⟩|`. -/
theorem modMod_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) (hα : α ⟨d - 1, by omega⟩ ≠ 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      (s n : ℤ) =
        ((((b : ℤ) ^ (n * (d - 1) + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) * Int.sign (α ⟨d - 1, by omega⟩) *
              (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n)) %
          (recurrencePoly d α).eval ((b : ℤ) ^ n)) %
          (b : ℤ) ^ n) /
          |α ⟨d - 1, by omega⟩| := by
  obtain ⟨b₀, _, hbounds⟩ := modMod_rep_bounds hd α hα hs
  refine ⟨d, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hlead, hM0, hMB⟩ := hbounds b hb n hn
  have hres := modMod_eq_of_bounds hd α hα hs (by omega : d - 1 ≤ n)
    ((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) ((b : ℤ) ^ n)
    (Nat.cast_nonneg (s n)) hlead hM0 hMB
  have hpow_mul : (b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) =
      (b : ℤ) ^ (n * (d - 1) + Nat.ceil ((n : ℝ) / 2)) := by
    rw [← pow_add]
    congr 1
    have hd1 : d - 1 = 1 + (d - 2) := by omega
    rw [hd1, mul_add, mul_one, add_assoc]
  have hpow_npow : Int.sign (α ⟨d - 1, by omega⟩) *
      (((b : ℤ) ^ n) ^ (n + 1) * (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n)) =
      (b : ℤ) ^ (n * (n + 1)) * Int.sign (α ⟨d - 1, by omega⟩) *
        (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n) := by
    rw [← pow_mul]
    ring
  rw [hpow_mul, hpow_npow] at hres
  exact hres.symm

/-- Real-division form of `modMod_rep`. -/
theorem real_modMod_rep {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℤ) (hα : α ⟨d - 1, by omega⟩ ≠ 0)
    {s : ℕ → ℕ} (hs : IsHomogRecurrence d α (fun n ↦ (s n : ℤ))) :
    ∃ n₀ b₀ : ℕ, ∀ b, b₀ ≤ b → ∀ n, n₀ ≤ n →
      1 / |(α ⟨d - 1, by omega⟩ : ℝ)| *
        (((((b : ℤ) ^ (n * (d - 1) + Nat.ceil ((n : ℝ) / 2)) -
            (b : ℤ) ^ (n * (n + 1)) * Int.sign (α ⟨d - 1, by omega⟩) *
              (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n)) %
            (recurrencePoly d α).eval ((b : ℤ) ^ n)) %
          (b : ℤ) ^ n : ℤ) : ℝ) = (s n : ℝ) := by
  obtain ⟨b₀, _, hbounds⟩ := modMod_rep_bounds hd α hα hs
  refine ⟨d, b₀, fun b hb n hn ↦ ?_⟩
  obtain ⟨hlead, hM0, hMB⟩ := hbounds b hb n hn
  have hres := real_modMod_eq_of_bounds hd α hα hs (by omega : d - 1 ≤ n)
    ((b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2))) ((b : ℤ) ^ n)
    (Nat.cast_nonneg (s n)) hlead hM0 hMB
  have hpow_mul : (b : ℤ) ^ n * (b : ℤ) ^ (n * (d - 2) + Nat.ceil ((n : ℝ) / 2)) =
      (b : ℤ) ^ (n * (d - 1) + Nat.ceil ((n : ℝ) / 2)) := by
    rw [← pow_add]
    congr 1
    have hd1 : d - 1 = 1 + (d - 2) := by omega
    rw [hd1, mul_add, mul_one, add_assoc]
  have hpow_npow : Int.sign (α ⟨d - 1, by omega⟩) *
      (((b : ℤ) ^ n) ^ (n + 1) * (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n)) =
      (b : ℤ) ^ (n * (n + 1)) * Int.sign (α ⟨d - 1, by omega⟩) *
        (numPoly d α (fun m ↦ (s m : ℤ))).eval ((b : ℤ) ^ n) := by
    rw [← pow_mul]
    ring
  rw [hpow_mul, hpow_npow] at hres
  exact hres

end RemainderRemainder

end Papers.arxiv_2406_06436

end
