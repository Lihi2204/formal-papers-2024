module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.HypergeometricNonexistence
public import Papers.arxiv_2411_10502.RecurrenceMonotonicity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Hypergeometricity of the Path Search Sequences

Applies the Petkovšek characterization of `IsSearchSumRecurrence` (`HypergeometricNonexistence`)
and the super-exponential error bounds of `RecurrenceConvergence` to prove that none of the three
exploitative path-search sequences `(s_n)`, `(q_n)`, or `(p_n)` is hypergeometric.

## Main declarations

- `not_isHypergeometric_pathWeightedSum`: the path weighted sum sequence `pathWeightedSum` (`s_n`)
  is not hypergeometric.
- `not_isHypergeometric_pathSecondSeq`: the second-player path win-probability sequence
  `pathSecondSeq` (`q_n`) is not hypergeometric.
- `not_isHypergeometric_pathFirstSeq`: the first-player path win-probability sequence
  `pathFirstSeq` (`p_n`) is not hypergeometric.

## Source correspondence

Formalizes Proposition 3.7 applied to `(s_n)` and its consequences for `(p_n)` and `(q_n)` in
Section 3.2 of Ben Andrews, *Strategies in a misère two-player tree search game*
(`arXiv:2411.10502`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_10502

open PaperLib
open Filter Finset Polynomial
open scoped Topology

private lemma aSeq_sub_three_pred {k : ℕ} (hk : 3 ≤ k) :
    aSeq k - aSeq (k - 3) =
      ((k : ℝ) * ((k : ℝ) + 5) / (((k : ℝ) + 6) * ((k : ℝ) + 1))) *
        (aSeq (k - 1) - aSeq (k - 3)) := by
  rw [aSeq_rec hk]
  have hk6 : (k : ℝ) + 6 ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma not_eventually_aSeq_const (aStar : ℝ) :
    ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → aSeq n = aStar := by
  rintro ⟨N, hN⟩
  have hall : ∀ d : ℕ, ∀ n : ℕ, N - d ≤ n → aSeq n = aStar := by
    intro d
    induction d with
    | zero => rw [Nat.sub_zero]; exact hN
    | succ d ih =>
      intro n hn
      rcases le_or_gt (N - d) n with hge | hlt
      · exact ih n hge
      · have hn_eq : n = N - (d + 1) := by omega
        subst hn_eq
        have hk3 : 3 ≤ N - (d + 1) + 3 := by omega
        have hrec := aSeq_rec hk3
        have hm1 : aSeq (N - (d + 1) + 3) = aStar := ih _ (by omega)
        have hm2 : aSeq (N - (d + 1) + 3 - 1) = aStar := ih _ (by omega)
        rw [hm1, hm2, Nat.add_sub_cancel] at hrec
        have hk6 : ((N - (d + 1) + 3 : ℕ) : ℝ) + 6 ≠ 0 := by positivity
        have hk1 : ((N - (d + 1) + 3 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hk3_pos : (0 : ℝ) < ((N - (d + 1) + 3 : ℕ) : ℝ) + 3 := by positivity
        have hmul : 2 * (aSeq (N - (d + 1)) - aStar) *
            (((N - (d + 1) + 3 : ℕ) : ℝ) + 3) = 0 := by
          field_simp at hrec; linarith
        rcases mul_eq_zero.mp hmul with h2 | hpos
        · linarith
        · exact False.elim (hk3_pos.ne' hpos)
  have ha0 : aSeq 0 = aStar := hall N 0 (by omega)
  have ha1 : aSeq 1 = aStar := hall N 1 (by omega)
  have hv0 : aSeq 0 = 1 / 3 := by
    have hs0 : pathWeightedSum 0 = 0 := by rw [pathWeightedSum_eq_sum]; simp
    have h := aSeq_eq_of_sum hs0; norm_num at h; exact h
  have hv1 : aSeq 1 = 2 / 7 := by
    have h := aSeq_eq_of_sum pathWeightedSum_one; norm_num at h; exact h
  linarith

/-- The path weighted sum sequence `pathWeightedSum` (`s_n = ∑_{i=1}^n i p_i`) is not
hypergeometric. -/
theorem not_isHypergeometric_pathWeightedSum : ¬ Seq.IsHypergeometric pathWeightedSum := by
  intro hhyp
  have hrec : IsSearchSumRecurrence pathWeightedSum :=
    ⟨3, le_rfl, fun n hn ↦ pathWeightedSum_rec hn⟩
  obtain ⟨aStar, N, hN⟩ := hypergeometric_searchSumRecurrence_eq_quadratic_real hhyp hrec
  refine not_eventually_aSeq_const aStar ⟨N, fun n hn ↦ ?_⟩
  rw [aSeq_eq_of_sum (hN n hn)]
  have hden : (n : ℝ) ^ 2 + 7 * (n : ℝ) + 6 ≠ 0 := by positivity
  field_simp; ring

private lemma tendsto_pow_nat_mul_pow_zero :
    ∀ (e : ℕ) {r : ℝ}, 0 ≤ r → r < 1 →
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ e * r ^ k) Filter.atTop (nhds 0)
  | 0, r, hr0, hr1 => by simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  | e + 1, r, hr0, hr1 => by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · refine tendsto_nhds_of_eventually_eq (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
      simp [show k ≠ 0 by omega]
    · set s : ℝ := (r + 1) / 2
      have hrs : r < s := by dsimp [s]; linarith
      have hs1 : s < 1 := by dsimp [s]; linarith
      have hs0 : 0 ≤ s := by linarith
      have hs_pos : 0 < s := by linarith
      set δ : ℝ := s / r - 1
      have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hr_pos).mpr hrs)
      have hih := tendsto_pow_nat_mul_pow_zero e hs0 hs1
      have hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / δ) * ((k : ℝ) ^ e * s ^ k))
          Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hih
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Eventually.of_forall fun k ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
      have hbern : 1 + (k : ℝ) * δ ≤ (s / r) ^ k := by
        have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
        rw [show 1 + δ = s / r by dsimp [δ]; ring] at h
        linarith
      have hkδ : (k : ℝ) * δ ≤ (s / r) ^ k := by linarith
      have hmul_le : (k : ℝ) * (r / s) ^ k ≤ 1 / δ := by
        rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hs_pos k), one_div_mul_eq_div,
          le_div_iff₀ hδ]
        calc (k : ℝ) * r ^ k * δ = ((k : ℝ) * δ) * r ^ k := by ring
          _ ≤ (s / r) ^ k * r ^ k := mul_le_mul_of_nonneg_right hkδ (by positivity)
          _ = s ^ k := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hr_pos.ne')]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      calc (k : ℝ) ^ (e + 1) * r ^ k
          = ((k : ℝ) * (r / s) ^ k) * ((k : ℝ) ^ e * s ^ k) := by
            rw [pow_succ, div_pow]; field_simp
        _ ≤ (1 / δ) * ((k : ℝ) ^ e * s ^ k) :=
            mul_le_mul_of_nonneg_right hmul_le (by positivity)

private lemma tendsto_sum_range_zero {f : ℕ → ℕ → ℝ} :
    ∀ d : ℕ, (∀ i ∈ Finset.range d, Filter.Tendsto (f i) Filter.atTop (nhds 0)) →
      Filter.Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range d, f i k) Filter.atTop (nhds 0)
  | 0, _ => by simp
  | d + 1, h => by
    simp_rw [Finset.sum_range_succ]
    simpa using
      (tendsto_sum_range_zero d fun i hi ↦
        h i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).add
      (h d (Finset.mem_range.mpr (Nat.lt_succ_self d)))

private lemma poly_eq_zero_of_nat_eval_le_pow {H : ℝ[X]} {C r : ℝ} {N : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ k : ℕ, N ≤ k → |H.eval (k : ℝ)| ≤ C * r ^ k) : H = 0 := by
  by_contra hH
  set d : ℕ := H.natDegree
  have hcoeff : H.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH
  have hlim_ratio : Filter.Tendsto (fun k : ℕ ↦ H.eval (k : ℝ) / (k : ℝ) ^ d)
      Filter.atTop (nhds H.leadingCoeff) := by
    have hsplit : ∀ k : ℕ, 1 ≤ k →
        H.eval (k : ℝ) / (k : ℝ) ^ d = H.leadingCoeff +
          ∑ i ∈ Finset.range d, H.coeff i * (1 / (k : ℝ)) ^ (d - i) := by
      intro k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
        add_comm, add_div, mul_div_cancel_right₀ _ (pow_ne_zero d hk_ne), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hpow_eq : (k : ℝ) ^ d = (k : ℝ) ^ (d - i) * (k : ℝ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hid)]
      rw [hpow_eq, one_div, inv_pow]
      field_simp [pow_ne_zero i hk_ne, pow_ne_zero (d - i) hk_ne]
    have hsum_zero : Filter.Tendsto
        (fun k : ℕ ↦ H.leadingCoeff +
          ∑ i ∈ Finset.range d, H.coeff i * (1 / (k : ℝ)) ^ (d - i))
        Filter.atTop (nhds H.leadingCoeff) := by
      have hterm : ∀ i ∈ Finset.range d,
          Filter.Tendsto (fun k : ℕ ↦ H.coeff i * (1 / (k : ℝ)) ^ (d - i))
            Filter.atTop (nhds 0) := fun i hi ↦ by
        have hpos : 0 < d - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm]
        simpa [zero_pow (Nat.succ_ne_zero m)] using tendsto_const_nhds.mul
          ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow (m + 1))
      simpa using tendsto_const_nhds.add (tendsto_sum_range_zero d hterm)
    exact hsum_zero.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ (hsplit k hk).symm⟩)
  have hlim_abs : Filter.Tendsto (fun k : ℕ ↦ |H.eval (k : ℝ)| / (k : ℝ) ^ d)
      Filter.atTop (nhds |H.leadingCoeff|) := by
    refine hlim_ratio.abs.congr' (eventually_atTop.mpr ⟨1, fun k _ ↦ ?_⟩)
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) ^ d := by positivity
    rw [abs_div, abs_of_nonneg hk_nn]
  have hzero_abs : Filter.Tendsto (fun k : ℕ ↦ |H.eval (k : ℝ)| / (k : ℝ) ^ d)
      Filter.atTop (nhds 0) := by
    have hC0 : Filter.Tendsto (fun k : ℕ ↦ C * r ^ k) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC0
      (Eventually.of_forall fun k ↦ by positivity) (eventually_atTop.mpr ⟨max N 1, fun k hk ↦ ?_⟩)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hpow1 : (1 : ℝ) ≤ (k : ℝ) ^ d := one_le_pow₀ hk1
    exact (div_le_self (abs_nonneg _) hpow1).trans (hbound k (by omega))
  exact (abs_pos.mpr hcoeff).ne' (tendsto_nhds_unique hlim_abs hzero_abs)

private lemma bSeq_le_exp (k : ℕ) : bSeq k ≤ (2 ^ 13 * bSeq 0) * (1 / 2 : ℝ) ^ k := by
  have hb0 : 0 ≤ bSeq 0 := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg 0
  rcases lt_or_ge k 13 with hlt | hge
  · have hanti : bSeq k ≤ bSeq 0 := bSeq_antitone (Nat.zero_le k)
    have hpow : (1 : ℝ) ≤ 2 ^ 13 * (1 / 2 : ℝ) ^ k := by
      have : (1 / 2 : ℝ) ^ 12 ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    calc bSeq k ≤ bSeq 0 := hanti
      _ ≤ bSeq 0 * (2 ^ 13 * (1 / 2 : ℝ) ^ k) := le_mul_of_one_le_right hb0 hpow
      _ = (2 ^ 13 * bSeq 0) * (1 / 2 : ℝ) ^ k := by ring
  · obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, 12 + 2 * m ≤ k ∧ k ≤ 12 + 2 * m + 1 :=
      ⟨(k - 12) / 2, by omega, by omega⟩
    have hanti : bSeq k ≤ bSeq (12 + 2 * m) := bSeq_antitone hm1
    have hgeom : bSeq (12 + 2 * m) ≤ (1 / 4 : ℝ) ^ m * bSeq 12 := by
      have hrec_geom : ∀ n : ℕ, bSeq (12 + 2 * n) ≤ (1 / 4 : ℝ) ^ n * bSeq 12 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hst := bSeq_step_le (12 + 2 * n)
          have h14 : (4 / (((12 + 2 * n : ℕ) : ℝ) + 4)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            exact_mod_cast (by omega : 4 * 4 ≤ 1 * ((12 + 2 * n) + 4))
          have hnn : 0 ≤ bSeq (12 + 2 * n) := by
            rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg _
          rw [show 12 + 2 * (n + 1) = (12 + 2 * n) + 2 by omega, pow_succ']
          calc bSeq ((12 + 2 * n) + 2)
              ≤ (1 / 4 : ℝ) * bSeq (12 + 2 * n) := hst.trans (mul_le_mul_of_nonneg_right h14 hnn)
            _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ n * bSeq 12) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n * bSeq 12 := by ring
      exact hrec_geom m
    have hb12 : bSeq 12 ≤ bSeq 0 := bSeq_antitone (Nat.zero_le 12)
    have hpow_le : (1 / 4 : ℝ) ^ m ≤ 2 ^ 13 * (1 / 2 : ℝ) ^ k := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hk_le : (1 / 2 : ℝ) ^ (2 * m) ≤ (1 / 2 : ℝ) ^ (k - 13) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hk_eq : (1 / 2 : ℝ) ^ (k - 13) = 2 ^ 13 * (1 / 2 : ℝ) ^ k := by
        obtain ⟨t, rfl⟩ : ∃ t, k = t + 13 := ⟨k - 13, by omega⟩
        rw [Nat.add_sub_cancel, pow_add]; ring
      linarith
    calc bSeq k ≤ bSeq (12 + 2 * m) := hanti
      _ ≤ (1 / 4 : ℝ) ^ m * bSeq 12 := hgeom
      _ ≤ (1 / 4 : ℝ) ^ m * bSeq 0 := mul_le_mul_of_nonneg_left hb12 (by positivity)
      _ ≤ (2 ^ 13 * (1 / 2 : ℝ) ^ k) * bSeq 0 := mul_le_mul_of_nonneg_right hpow_le hb0
      _ = (2 ^ 13 * bSeq 0) * (1 / 2 : ℝ) ^ k := by ring

private lemma sup_pow_mul_eight_ninths (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, (k : ℝ) ^ d * (8 / 9 : ℝ) ^ k ≤ K := by
  have hlim := tendsto_pow_nat_mul_pow_zero d (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  have hne : (Finset.range (M + 1)).Nonempty := Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero M)
  let K : ℝ := max 1 (Finset.sup' (Finset.range (M + 1)) hne
    fun k ↦ (k : ℝ) ^ d * (8 / 9 : ℝ) ^ k)
  refine ⟨K, le_trans zero_le_one (le_max_left _ _), fun k ↦ ?_⟩
  rcases lt_or_ge k (M + 1) with hlt | hge
  · exact le_max_of_le_right (Finset.le_sup'
      (fun j : ℕ ↦ (j : ℝ) ^ d * (8 / 9 : ℝ) ^ j) (Finset.mem_range.mpr hlt))
  · have hm := hM k (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
    exact le_max_of_le_left hm.le

private lemma linear_approx_not_isHypergeometric {t : ℕ → ℝ} {α β : ℝ}
    (hα : α ≠ 0)
    (herr : ∃ C₁ : ℝ, ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      |t n - (α + β / (n : ℝ))| ≤ C₁ * (3 / 4 : ℝ) ^ n)
    (hne_exact : ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t n = α + β / (n : ℝ)) :
    ¬ Seq.IsHypergeometric t := by
  rintro ⟨k₀, r, hr⟩
  obtain ⟨p, q, _, _, hrat⟩ := (Seq.hasRationalRatioFrom_iff t k₀ r).mp hr
  obtain ⟨C₁, N₁, hC₁⟩ := herr
  let L : ℕ → ℝ := fun n ↦ α + β / (n : ℝ)
  let PL : ℝ[X] := C α * X + C β
  let H : ℝ[X] := q * (PL.comp (X + 1)) * X - p * PL * (X + 1)
  have hpoly_bound : ∃ C₂ : ℝ, ∀ k : ℕ, max (max k₀ N₁) 1 ≤ k →
      |H.eval (k : ℝ)| ≤ C₂ * (27 / 32 : ℝ) ^ k := by
    let Bp : ℝ := ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|
    let Bq : ℝ := ∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|
    have hBp : 0 ≤ Bp := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hBq : 0 ≤ Bq := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    obtain ⟨Kp, hKp0, hKp⟩ := sup_pow_mul_eight_ninths (p.natDegree + 2)
    obtain ⟨Kq, hKq0, hKq⟩ := sup_pow_mul_eight_ninths (q.natDegree + 2)
    refine ⟨2 * (Bp * Kp * |C₁| + Bq * Kq * |C₁| * (3 / 4)), fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := by omega
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    obtain ⟨htk, hqk, hratio⟩ := hrat k (by omega)
    have hmul_rec : q.eval (k : ℝ) * t (k + 1) - p.eval (k : ℝ) * t k = 0 := by
      rw [div_eq_div_iff htk hqk] at hratio; linarith
    have hHeval : H.eval (k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) *
        (p.eval (k : ℝ) * (t k - L k) - q.eval (k : ℝ) * (t (k + 1) - L (k + 1))) := by
      have hPLk : PL.eval (k : ℝ) = (k : ℝ) * L k := by
        dsimp [PL, L]; simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp
      have hPLk1 : (PL.comp (X + 1)).eval (k : ℝ) = ((k : ℝ) + 1) * L (k + 1) := by
        dsimp [PL, L]
        simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one, Nat.cast_add,
          Nat.cast_one]
        field_simp
      have hH0 : H.eval (k : ℝ) =
          q.eval (k : ℝ) * ((PL.comp (X + 1)).eval (k : ℝ)) * (k : ℝ) -
            p.eval (k : ℝ) * (PL.eval (k : ℝ)) * ((k : ℝ) + 1) := by
        dsimp [H]; simp only [eval_sub, eval_mul, eval_add, eval_X, eval_one]
      rw [hH0, hPLk, hPLk1]
      linear_combination (k : ℝ) * ((k : ℝ) + 1) * hmul_rec
    have hp_le : |p.eval (k : ℝ)| ≤ Bp * (k : ℝ) ^ p.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
      have hk_pow : (0 : ℝ) ≤ (k : ℝ) ^ i := by positivity
      rw [abs_mul, show |(k : ℝ) ^ i| = (k : ℝ) ^ i from abs_of_nonneg hk_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast hk1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (abs_nonneg _)
    have hq_le : |q.eval (k : ℝ)| ≤ Bq * (k : ℝ) ^ q.natDegree := by
      rw [Polynomial.eval_eq_sum_range]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun i hi ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
      have hk_pow : (0 : ℝ) ≤ (k : ℝ) ^ i := by positivity
      rw [abs_mul, show |(k : ℝ) ^ i| = (k : ℝ) ^ i from abs_of_nonneg hk_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast hk1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
        (abs_nonneg _)
    have hek := hC₁ k (by omega)
    have hek1 := hC₁ (k + 1) (by omega)
    rw [pow_succ] at hek1
    have hk_prod : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (k : ℝ) ^ 2 := by
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      nlinarith
    have hrate : (3 / 4 : ℝ) ^ k = (8 / 9 : ℝ) ^ k * (27 / 32 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hp_term : (k : ℝ) ^ 2 * (|p.eval (k : ℝ)| * |t k - L k|) ≤
        (Bp * Kp * |C₁|) * (27 / 32 : ℝ) ^ k := by
      have hek' : |t k - L k| ≤ |C₁| * (3 / 4 : ℝ) ^ k :=
        hek.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
      calc (k : ℝ) ^ 2 * (|p.eval (k : ℝ)| * |t k - L k|)
          ≤ (k : ℝ) ^ 2 * ((Bp * (k : ℝ) ^ p.natDegree) * (|C₁| * (3 / 4 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hp_le hek' (abs_nonneg _) (by positivity))
              (by positivity)
        _ = Bp * ((k : ℝ) ^ (p.natDegree + 2) * (8 / 9 : ℝ) ^ k) * |C₁| * (27 / 32 : ℝ) ^ k := by
            rw [hrate, pow_add]; ring
        _ ≤ Bp * Kp * |C₁| * (27 / 32 : ℝ) ^ k := by gcongr; exact hKp k
    have hq_term : (k : ℝ) ^ 2 * (|q.eval (k : ℝ)| * |t (k + 1) - L (k + 1)|) ≤
        (Bq * Kq * |C₁| * (3 / 4)) * (27 / 32 : ℝ) ^ k := by
      have hek1' : |t (k + 1) - L (k + 1)| ≤ |C₁| * (3 / 4) * (3 / 4 : ℝ) ^ k := by
        have h := hek1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity))
        linarith
      calc (k : ℝ) ^ 2 * (|q.eval (k : ℝ)| * |t (k + 1) - L (k + 1)|)
          ≤ (k : ℝ) ^ 2 * ((Bq * (k : ℝ) ^ q.natDegree) * (|C₁| * (3 / 4) * (3 / 4 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hq_le hek1' (abs_nonneg _) (by positivity))
              (by positivity)
        _ = Bq * ((k : ℝ) ^ (q.natDegree + 2) * (8 / 9 : ℝ) ^ k) * |C₁| * (3 / 4) *
              (27 / 32 : ℝ) ^ k := by rw [hrate, pow_add]; ring
        _ ≤ Bq * Kq * |C₁| * (3 / 4) * (27 / 32 : ℝ) ^ k := by gcongr; exact hKq k
    rw [hHeval, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_nonneg (by positivity)]
    calc (k : ℝ) * ((k : ℝ) + 1) *
          |p.eval (k : ℝ) * (t k - L k) - q.eval (k : ℝ) * (t (k + 1) - L (k + 1))|
        ≤ (2 * (k : ℝ) ^ 2) *
            (|p.eval (k : ℝ)| * |t k - L k| + |q.eval (k : ℝ)| * |t (k + 1) - L (k + 1)|) :=
          mul_le_mul hk_prod ((abs_sub _ _).trans (by rw [abs_mul, abs_mul]))
            (abs_nonneg _) (by positivity)
      _ = 2 * ((k : ℝ) ^ 2 * (|p.eval (k : ℝ)| * |t k - L k|) +
            (k : ℝ) ^ 2 * (|q.eval (k : ℝ)| * |t (k + 1) - L (k + 1)|)) := by ring
      _ ≤ 2 * ((Bp * Kp * |C₁|) * (27 / 32 : ℝ) ^ k +
            (Bq * Kq * |C₁| * (3 / 4)) * (27 / 32 : ℝ) ^ k) := by gcongr
      _ = 2 * (Bp * Kp * |C₁| + Bq * Kq * |C₁| * (3 / 4)) * (27 / 32 : ℝ) ^ k := by ring
  obtain ⟨C₂, hC₂⟩ := hpoly_bound
  have hHzero : H = 0 := poly_eq_zero_of_nat_eval_le_pow (r := (27 / 32 : ℝ))
    (by norm_num) (by norm_num) hC₂
  have hlimL : Filter.Tendsto (fun n : ℕ ↦ α + β / (n : ℝ)) Filter.atTop (nhds α) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat β)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlimL (|α| / 2) (half_pos (abs_pos.mpr hα))
  let N₂ : ℕ := max (max k₀ N₁) (max M₀ 1)
  have hL_ne : ∀ n : ℕ, N₂ ≤ n → L n ≠ 0 := fun n hn h0 ↦ by
    have hm := hM₀ n (by omega)
    dsimp [L] at h0
    rw [Real.dist_eq, h0, zero_sub, abs_neg] at hm
    linarith [abs_pos.mpr hα]
  have hconst_ratio : ∀ n : ℕ, N₂ ≤ n →
      (t (n + 1) - L (n + 1)) / L (n + 1) = (t n - L n) / L n := fun n hn ↦ by
    obtain ⟨htn, hqn, hratio⟩ := hrat n (by omega)
    have hmul_rec : q.eval (n : ℝ) * t (n + 1) = p.eval (n : ℝ) * t n := by
      have h := (div_eq_div_iff htn hqn).mp hratio
      linarith
    have hHn : H.eval (n : ℝ) = 0 := by rw [hHzero, Polynomial.eval_zero]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have hPLn : PL.eval (n : ℝ) = (n : ℝ) * L n := by
      dsimp [PL, L]; simp only [eval_add, eval_mul, eval_C, eval_X]; field_simp
    have hPLn1 : (PL.comp (X + 1)).eval (n : ℝ) = ((n : ℝ) + 1) * L (n + 1) := by
      dsimp [PL, L]
      simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_one, Nat.cast_add,
        Nat.cast_one]
      field_simp
    have hLmul : q.eval (n : ℝ) * L (n + 1) = p.eval (n : ℝ) * L n := by
      have hH0 : H.eval (n : ℝ) =
          q.eval (n : ℝ) * ((PL.comp (X + 1)).eval (n : ℝ)) * (n : ℝ) -
            p.eval (n : ℝ) * (PL.eval (n : ℝ)) * ((n : ℝ) + 1) := by
        dsimp [H]; simp only [eval_sub, eval_mul, eval_add, eval_X, eval_one]
      rw [hHn, hPLn, hPLn1] at hH0
      have hprod : (n : ℝ) * ((n : ℝ) + 1) *
          (q.eval (n : ℝ) * L (n + 1) - p.eval (n : ℝ) * L n) = 0 := by
        linear_combination -hH0
      rcases mul_eq_zero.mp hprod with hnn1 | hsub
      · exact False.elim (mul_ne_zero hn_ne hn1_ne hnn1)
      · exact sub_eq_zero.mp hsub
    have hL1 : L (n + 1) ≠ 0 := hL_ne (n + 1) (by omega)
    have hL0 : L n ≠ 0 := hL_ne n hn
    have hLmul' : q.eval (n : ℝ) * (L (n + 1) * t n - t (n + 1) * L n) = 0 := by
      calc q.eval (n : ℝ) * (L (n + 1) * t n - t (n + 1) * L n)
          = (q.eval (n : ℝ) * L (n + 1)) * t n - (q.eval (n : ℝ) * t (n + 1)) * L n := by ring
        _ = (p.eval (n : ℝ) * L n) * t n - (p.eval (n : ℝ) * t n) * L n := by rw [hLmul, hmul_rec]
        _ = 0 := by ring
    have hcross : L (n + 1) * t n = t (n + 1) * L n :=
      sub_eq_zero.mp ((mul_eq_zero.mp hLmul').resolve_left hqn)
    rw [div_eq_div_iff hL1 hL0]
    linarith
  have hconst_all : ∀ n : ℕ, N₂ ≤ n → (t n - L n) / L n = (t N₂ - L N₂) / L N₂ := by
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = N₂ + d := ⟨n - N₂, (Nat.add_sub_cancel' hn).symm⟩
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc]
      exact (hconst_ratio (N₂ + d) (by omega)).trans (ih (by omega))
  set c : ℝ := (t N₂ - L N₂) / L N₂
  have hc_zero : c = 0 := by
    have hlim_ratio : Filter.Tendsto (fun n : ℕ ↦ (t n - L n) / L n) Filter.atTop (nhds 0) := by
      have hdiff_zero : Filter.Tendsto (fun n : ℕ ↦ t n - L n) Filter.atTop (nhds 0) := by
        have hpow_zero : Filter.Tendsto (fun n : ℕ ↦ |C₁| * (3 / 4 : ℝ) ^ n)
            Filter.atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hpow_zero.neg) hpow_zero
          (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩) (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
        · exact (abs_le.mp ((hC₁ n hn).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)))).1
        · exact (abs_le.mp ((hC₁ n hn).trans
            (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)))).2
      have hlimL' : Filter.Tendsto L Filter.atTop (nhds α) := hlimL
      have hmul := hdiff_zero.mul (hlimL'.inv₀ hα)
      rw [zero_mul] at hmul
      exact hmul.congr fun n ↦ (div_eq_mul_inv _ _).symm
    exact tendsto_nhds_unique
      (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₂, fun n hn ↦ (hconst_all n hn).symm⟩))
      hlim_ratio
  refine hne_exact ⟨N₂, fun n hn ↦ ?_⟩
  have hne := hconst_all n hn
  change (t n - L n) / L n = c at hne
  rw [hc_zero, div_eq_zero_iff] at hne
  exact sub_eq_zero.mp (hne.resolve_right (hL_ne n hn))

/-- The second-player path win-probability sequence `pathSecondSeq` (`q_n`) is not
hypergeometric. -/
theorem not_isHypergeometric_pathSecondSeq : ¬ Seq.IsHypergeometric pathSecondSeq := by
  have hα : (2 * limitConst : ℝ) ≠ 0 := by linarith [limitConst_bounds.1]
  refine linear_approx_not_isHypergeometric hα (β := 10 * limitConst - 3) ?_ ?_
  · refine ⟨14 * (2 ^ 13 * bSeq 0) * 4, 2, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv : (2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 + 5 * n) ≤ 14 := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
      ring_nf; positivity
    have hq : |pathSecondSeq n - (2 * limitConst + (10 * limitConst - 3) / (n : ℝ))| ≤
        (2 / (n : ℝ) ^ 2) * bSeq (n - 2) * ((n : ℝ) ^ 2 + 5 * n) := by
      rw [pathSecondSeq_of_one_le (by omega : 1 ≤ n)]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have hrew : (1 / (n : ℝ)) * (1 + (2 / (n : ℝ)) * pathWeightedSum (n - 1)) -
          (2 * limitConst + (10 * limitConst - 3) / (n : ℝ)) =
          (2 / (n : ℝ) ^ 2) * (pathWeightedSum (n - 1) - approxSum (n - 1)) := by
        rw [approxSum_def, hcast]; field_simp; ring
      rw [hrew, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_pathWeightedSum_pred_sub_approxSum hn) (by positivity)
    have hnn2 : 0 ≤ bSeq (n - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (n - 2)
    have hb := bSeq_le_exp (n - 2)
    have hpow : (1 / 2 : ℝ) ^ (n - 2) = 4 * (1 / 2 : ℝ) ^ n := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
      rw [Nat.add_sub_cancel, pow_add]; ring
    have h34 : (1 / 2 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hb0 : 0 ≤ bSeq 0 := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg 0
    calc |pathSecondSeq n - (2 * limitConst + (10 * limitConst - 3) / (n : ℝ))|
        ≤ ((2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 + 5 * n)) * bSeq (n - 2) := by linarith
      _ ≤ 14 * bSeq (n - 2) := mul_le_mul_of_nonneg_right hdiv hnn2
      _ ≤ 14 * ((2 ^ 13 * bSeq 0) * (1 / 2 : ℝ) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (14 * (2 ^ 13 * bSeq 0) * 4) * (1 / 2 : ℝ) ^ n := by rw [hpow]; ring
      _ ≤ (14 * (2 ^ 13 * bSeq 0) * 4) * (3 / 4 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left h34 (by positivity)
  · rintro ⟨N, hN⟩
    refine not_eventually_aSeq_const limitConst ⟨N, fun k hk ↦ ?_⟩
    have hq := pathSecondSeq_of_one_le (by omega : 1 ≤ k + 1)
    rw [Nat.add_sub_cancel] at hq
    have heq := hN (k + 1) (by omega)
    rw [hq] at heq
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hsum : pathWeightedSum k =
        limitConst * ((k : ℝ) ^ 2 + 7 * k + 6) - 2 * ((k : ℝ) + 1) := by
      push_cast at heq; field_simp at heq; linarith
    rw [aSeq_eq_of_sum hsum]
    have hden : (k : ℝ) ^ 2 + 7 * k + 6 ≠ 0 := by positivity
    field_simp; ring

/-- The first-player path win-probability sequence `pathFirstSeq` (`p_n`) is not
hypergeometric. -/
theorem not_isHypergeometric_pathFirstSeq : ¬ Seq.IsHypergeometric pathFirstSeq := by
  have hα : (2 * limitConst : ℝ) ≠ 0 := by linarith [limitConst_bounds.1]
  refine linear_approx_not_isHypergeometric hα (β := 6 * limitConst - 2) ?_ ?_
  · have h23_all : ∀ m : ℕ, (m : ℝ) * (2 / 3 : ℝ) ^ m ≤ 2 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        rcases lt_or_ge m 2 with hm | hm
        · (obtain rfl | rfl : m = 0 ∨ m = 1 := by omega) <;> norm_num
        · have hst : ((m + 1 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (m + 1) ≤
              (m : ℝ) * (2 / 3 : ℝ) ^ m := by
            have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
            rw [pow_succ]; push_cast
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) m]
          exact hst.trans ih
    refine ⟨192 * (2 ^ 13 * bSeq 0), 3, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hpn : pathFirstSeq n = (pathWeightedSum n - pathWeightedSum (n - 1)) / n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn1).symm⟩
      rw [pathWeightedSum_succ m, Nat.add_sub_cancel]
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hadj : 2 * limitConst + (6 * limitConst - 2) / (n : ℝ) =
        (approxSum n - approxSum (n - 1)) / (n : ℝ) := by
      rw [approxSum_sub_pred hn1]; field_simp
    have herr1 := abs_pathWeightedSum_sub_approxSum hn1
    have herr2 := abs_pathWeightedSum_pred_sub_approxSum hn2
    have hpoly1 : ((n : ℝ) ^ 2 + 7 * n + 6) / (n : ℝ) ≤ 16 * (n : ℝ) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
      push_cast; rw [div_le_iff₀ (by positivity), ← sub_nonneg]; ring_nf; positivity
    have hpoly2 : ((n : ℝ) ^ 2 + 5 * n) / (n : ℝ) ≤ 16 * (n : ℝ) := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
      push_cast; rw [div_le_iff₀ (by positivity), ← sub_nonneg]; ring_nf; positivity
    have hnn2 : 0 ≤ bSeq (n - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (n - 2)
    have hanti : bSeq (n - 1) ≤ bSeq (n - 2) := bSeq_antitone (by omega)
    have hb_exp := bSeq_le_exp (n - 2)
    have hpow : (n : ℝ) * (1 / 2 : ℝ) ^ (n - 2) ≤ 6 * (3 / 4 : ℝ) ^ n := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
      rw [show t + 3 - 2 = t + 1 by rfl, pow_add, pow_add]
      have h23 := h23_all t
      push_cast
      have hpow_eq : ((t : ℝ) + 3) * ((1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ 1) =
          (1 / 2 : ℝ) * ((t : ℝ) * (2 / 3 : ℝ) ^ t + 3 * (2 / 3 : ℝ) ^ t) * (3 / 4 : ℝ) ^ t := by
        have hp : (1 / 2 : ℝ) ^ t = (2 / 3 : ℝ) ^ t * (3 / 4 : ℝ) ^ t := by
          rw [← mul_pow]; norm_num
        rw [hp]; ring
      have h23_le : (2 / 3 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h34_nn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ t := by positivity
      calc ((t : ℝ) + 3) * ((1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ 1)
          = (1 / 2 : ℝ) * ((t : ℝ) * (2 / 3 : ℝ) ^ t + 3 * (2 / 3 : ℝ) ^ t) *
              (3 / 4 : ℝ) ^ t := hpow_eq
        _ ≤ (1 / 2 : ℝ) * (2 + 3 * 1) * (3 / 4 : ℝ) ^ t := by gcongr
        _ ≤ 6 * ((3 / 4 : ℝ) ^ t * (3 / 4 : ℝ) ^ 3) := by
            have h34_3 : (3 / 4 : ℝ) ^ 3 = 27 / 64 := by norm_num
            rw [h34_3]; linarith
    have hb0 : 0 ≤ bSeq 0 := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg 0
    have hsplit : pathFirstSeq n - (2 * limitConst + (6 * limitConst - 2) / (n : ℝ)) =
        ((pathWeightedSum n - approxSum n) -
          (pathWeightedSum (n - 1) - approxSum (n - 1))) / (n : ℝ) := by
      rw [hpn, hadj]; ring
    rw [hsplit, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
    calc |(pathWeightedSum n - approxSum n) - (pathWeightedSum (n - 1) - approxSum (n - 1))|
        ≤ bSeq (n - 1) * ((n : ℝ) ^ 2 + 7 * n + 6) + bSeq (n - 2) * ((n : ℝ) ^ 2 + 5 * n) :=
          (abs_sub _ _).trans (add_le_add herr1 herr2)
      _ ≤ bSeq (n - 2) * (16 * (n : ℝ) * (n : ℝ)) +
            bSeq (n - 2) * (16 * (n : ℝ) * (n : ℝ)) := by
          have h1 : bSeq (n - 1) * ((n : ℝ) ^ 2 + 7 * n + 6) ≤
              bSeq (n - 2) * (16 * (n : ℝ) * (n : ℝ)) := by
            calc bSeq (n - 1) * ((n : ℝ) ^ 2 + 7 * n + 6)
                ≤ bSeq (n - 2) * ((n : ℝ) ^ 2 + 7 * n + 6) :=
                  mul_le_mul_of_nonneg_right hanti (by positivity)
              _ ≤ bSeq (n - 2) * (16 * (n : ℝ) * (n : ℝ)) := by
                  have h' : (n : ℝ) ^ 2 + 7 * n + 6 ≤ 16 * (n : ℝ) * (n : ℝ) := by
                    rw [div_le_iff₀ hn_pos] at hpoly1; nlinarith
                  exact mul_le_mul_of_nonneg_left h' hnn2
          have h2 : bSeq (n - 2) * ((n : ℝ) ^ 2 + 5 * n) ≤
              bSeq (n - 2) * (16 * (n : ℝ) * (n : ℝ)) := by
            have h' : (n : ℝ) ^ 2 + 5 * n ≤ 16 * (n : ℝ) * (n : ℝ) := by
              rw [div_le_iff₀ hn_pos] at hpoly2; nlinarith
            exact mul_le_mul_of_nonneg_left h' hnn2
          exact add_le_add h1 h2
      _ = 32 * ((n : ℝ) * bSeq (n - 2)) * (n : ℝ) := by ring
      _ ≤ 32 * ((2 ^ 13 * bSeq 0) * ((n : ℝ) * (1 / 2 : ℝ) ^ (n - 2))) * (n : ℝ) := by
          have hmul : (n : ℝ) * bSeq (n - 2) ≤
              (2 ^ 13 * bSeq 0) * ((n : ℝ) * (1 / 2 : ℝ) ^ (n - 2)) := by
            calc (n : ℝ) * bSeq (n - 2)
                ≤ (n : ℝ) * ((2 ^ 13 * bSeq 0) * (1 / 2 : ℝ) ^ (n - 2)) :=
                  mul_le_mul_of_nonneg_left hb_exp (Nat.cast_nonneg n)
              _ = (2 ^ 13 * bSeq 0) * ((n : ℝ) * (1 / 2 : ℝ) ^ (n - 2)) := by ring
          gcongr
      _ ≤ 32 * ((2 ^ 13 * bSeq 0) * (6 * (3 / 4 : ℝ) ^ n)) * (n : ℝ) := by gcongr
      _ = (192 * (2 ^ 13 * bSeq 0) * (3 / 4 : ℝ) ^ n) * (n : ℝ) := by ring
  · rintro ⟨N, hN⟩
    let M : ℕ := max N 3
    set c : ℝ :=
      pathWeightedSum M - (limitConst * ((M : ℝ) ^ 2 + 7 * M + 6) - 2 * ((M : ℝ) + 1)) with hc_def
    have hsum_eq : ∀ j : ℕ, pathWeightedSum (M + j) =
        limitConst * (((M + j : ℕ) : ℝ) ^ 2 + 7 * (M + j : ℕ) + 6) -
          2 * (((M + j : ℕ) : ℝ) + 1) + c := by
      intro j
      induction j with
      | zero => rw [Nat.add_zero, hc_def]; ring
      | succ j ih =>
        rw [← Nat.add_assoc, pathWeightedSum_succ (M + j), ih]
        have hp := hN (M + j + 1) (by omega)
        have hm1_ne : (M + j + 1 : ℝ) ≠ 0 := by positivity
        push_cast at hp ⊢; field_simp at hp; linear_combination hp
    have ha_eq : ∀ j : ℕ,
        aSeq (M + j) = limitConst + c / (((M : ℝ) + j + 6) * ((M : ℝ) + j + 1)) := by
      intro j
      rw [aSeq_eq_of_sum (hsum_eq j)]
      have hden : ((M : ℝ) + j + 6) * ((M : ℝ) + j + 1) ≠ 0 := by positivity
      push_cast; field_simp; ring
    have hrec := aSeq_sub_three_pred (by omega : 3 ≤ M + 3)
    rw [show M + 3 - 3 = M by rfl, show M + 3 - 1 = M + 2 by rfl] at hrec
    have ha3 := ha_eq 3
    have ha2 := ha_eq 2
    have ha0 := ha_eq 0
    rw [Nat.add_zero] at ha0
    push_cast at ha3 ha2 ha0 hrec
    rw [add_zero] at ha0
    have halg : ∀ c₀ : ℝ,
        (limitConst + c₀ / (((M : ℝ) + 3 + 6) * ((M : ℝ) + 3 + 1))) -
          (limitConst + c₀ / (((M : ℝ) + 6) * ((M : ℝ) + 1))) =
        (((M : ℝ) + 3) * (((M : ℝ) + 3) + 5) /
          ((((M : ℝ) + 3) + 6) * (((M : ℝ) + 3) + 1))) *
          ((limitConst + c₀ / (((M : ℝ) + 2 + 6) * ((M : ℝ) + 2 + 1))) -
            (limitConst + c₀ / (((M : ℝ) + 6) * ((M : ℝ) + 1)))) →
        c₀ * (2 * ((M : ℝ) + 8) * ((M : ℝ) + 3) * ((M : ℝ) + 6)) = 0 := by
      intro c₀ hc₀
      have hsub1 : (limitConst + c₀ / (((M : ℝ) + 3 + 6) * ((M : ℝ) + 3 + 1))) -
          (limitConst + c₀ / (((M : ℝ) + 6) * ((M : ℝ) + 1))) =
          c₀ / (((M : ℝ) + 3 + 6) * ((M : ℝ) + 3 + 1)) -
            c₀ / (((M : ℝ) + 6) * ((M : ℝ) + 1)) := by ring
      have hsub2 : (limitConst + c₀ / (((M : ℝ) + 2 + 6) * ((M : ℝ) + 2 + 1))) -
          (limitConst + c₀ / (((M : ℝ) + 6) * ((M : ℝ) + 1))) =
          c₀ / (((M : ℝ) + 2 + 6) * ((M : ℝ) + 2 + 1)) -
            c₀ / (((M : ℝ) + 6) * ((M : ℝ) + 1)) := by ring
      rw [hsub1, hsub2] at hc₀
      have hd1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have hd6 : (M : ℝ) + 6 ≠ 0 := by positivity
      have hd4' : (M : ℝ) + 3 + 1 ≠ 0 := by positivity
      have hd8' : (M : ℝ) + 2 + 6 ≠ 0 := by positivity
      have hd3' : (M : ℝ) + 2 + 1 ≠ 0 := by positivity
      have hd9' : (M : ℝ) + 3 + 6 ≠ 0 := by positivity
      field_simp at hc₀; linear_combination -hc₀
    rw [ha3, ha2, ha0] at hrec
    have hc0 : c = 0 := (mul_eq_zero.mp (halg c hrec)).resolve_right
      (by positivity : (0 : ℝ) < 2 * ((M : ℝ) + 8) * ((M : ℝ) + 3) * ((M : ℝ) + 6)).ne'
    refine not_eventually_aSeq_const limitConst ⟨M, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = M + j := ⟨k - M, (Nat.add_sub_cancel' hk).symm⟩
    rw [ha_eq j, hc0, zero_div, add_zero]

end Papers.arxiv_2411_10502
