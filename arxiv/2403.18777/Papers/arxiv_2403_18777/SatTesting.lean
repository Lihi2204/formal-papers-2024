module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Blais, Cameron Seth, "New Graph and
   Hypergraph Container Lemmas with Applications in Property Testing", arXiv:2403.18777,
   https://arxiv.org/abs/2403.18777. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18777.Defs
public import Papers.arxiv_2403_18777.HypergraphContainer
public import Papers.arxiv_2403_18777.SatContainer
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sample Complexity of Canonical `(q,k)`-SAT Testing

This module formalizes Section 3.4 (Theorem 1, `thm:sat`) of Eric Blais and Cameron Seth,
*New Graph and Hypergraph Container Lemmas with Applications in Property Testing*
(`arXiv:2403.18777`), bounding the sample complexity of the natural canonical tester for
`(q,k)`-SAT using `lem:GCL-sat` from `SatContainer.lean`.

## Main results

* `Papers.arxiv_2403_18777.sat_canonical_tester_sound_small_eps`: soundness of the natural
  canonical tester for `(q,k)`-SAT in the small-`ε` regime `0 < ε ≤ exp (-8)`.
* `Papers.arxiv_2403_18777.sat_sample_complexity` (`thm:sat`): the canonical sample complexity
  of `ε`-testing `(q,k)`-SAT is `O((k q^3 / ε) ln^2(k q / ε))`.

## References

* Eric Blais and Cameron Seth, *New Graph and Hypergraph Container Lemmas with Applications in
  Property Testing*, `arXiv:2403.18777`, 2024, Section 3.4.
-/

public section

namespace Papers.arxiv_2403_18777

open Finset TauCeti

/-! ### 4. Theorem 1 (`thm:sat`): Sample Complexity of `(q,k)`-SAT -/

section SatSampleComplexity

/-- Falling-factorial ratio bound: for `M ≤ N` and `m ≤ N`,
`C(M, m) / C(N, m) ≤ (M / N)^m`. -/
private lemma choose_div_choose_le_pow (M N m : ℕ) (hMN : M ≤ N) (hmN : m ≤ N) :
    (M.choose m : ℝ) / (N.choose m : ℝ) ≤ ((M : ℝ) / (N : ℝ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hmN' : m ≤ N := by omega
      by_cases hMm : M ≤ m
      · have h0 : M.choose (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.cast_zero, zero_div]
        positivity
      · have hmM : m + 1 ≤ M := by omega
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
        have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
        have hchN : (0 : ℝ) < (N.choose (m + 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos hmN
        have hchNm : (0 : ℝ) < (N.choose m : ℝ) := by
          exact_mod_cast Nat.choose_pos hmN'
        have hrecM : ((m + 1 : ℕ) : ℝ) * (M.choose (m + 1) : ℝ) =
            (M.choose m : ℝ) * ((M - m : ℕ) : ℝ) := by
          rw [mul_comm]
          exact_mod_cast Nat.choose_succ_right_eq M m
        have hrecN : ((m + 1 : ℕ) : ℝ) * (N.choose (m + 1) : ℝ) =
            (N.choose m : ℝ) * ((N - m : ℕ) : ℝ) := by
          rw [mul_comm]
          exact_mod_cast Nat.choose_succ_right_eq N m
        have hstep : (M.choose (m + 1) : ℝ) / (N.choose (m + 1) : ℝ) =
            ((M.choose m : ℝ) / (N.choose m : ℝ)) *
              (((M - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) := by
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hchN.ne', hchNm.ne', hNm_pos.ne']
          nlinarith [hrecM, hrecN]
        have hfrac : ((M - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) ≤ (M : ℝ) / (N : ℝ) := by
          rw [div_le_div_iff₀ hNm_pos hNpos]
          have hsubM : ((M - m : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) :=
            Nat.cast_sub (show m ≤ M by omega)
          have hsubN : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) :=
            Nat.cast_sub hmN'
          have hMNr : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
          rw [hsubM, hsubN]
          nlinarith
        rw [hstep, pow_succ]
        exact mul_le_mul (ih hmN') hfrac (by positivity) (by positivity)

/-- Binomial-ratio identity: for `r ≤ s ≤ n`,
`C(n, r) * C(n - r, s - r) = C(n, s) * C(s, r)`. -/
private lemma choose_mul_choose_sdiff (n s r : ℕ) (hrs : r ≤ s) (_hsn : s ≤ n) :
    n.choose r * (n - r).choose (s - r) = n.choose s * s.choose r :=
  (Nat.choose_mul (n := n) (k := s) (s := r) hrs).symm

/-- Elementary upper bound `C(s, r) ≤ s ^ r`. -/
private lemma choose_le_pow_self (s r : ℕ) : (s.choose r : ℝ) ≤ (s : ℝ) ^ r := by
  have hnat : s.choose r ≤ s ^ r := by
    induction r with
    | zero => simp
    | succ r ih =>
        have hrec := Nat.choose_succ_right_eq s r
        have h1 : s.choose (r + 1) ≤ s.choose (r + 1) * (r + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
        have h2 : s.choose r * (s - r) ≤ s ^ r * s :=
          Nat.mul_le_mul ih (Nat.sub_le s r)
        rw [hrec] at h1
        exact h1.trans (h2.trans (by rw [pow_succ]))
  exact_mod_cast hnat

/-- Geometric tail bound `∑_{t=1}^T exp (-4 t) ≤ 1 / 3`. -/
private lemma sum_exp_neg_four_le (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, Real.exp (-(4 : ℝ) * (t : ℝ))) ≤ 1 / 3 := by
  have hle : ∀ t ∈ Finset.Icc 1 T,
      Real.exp (-(4 : ℝ) * (t : ℝ)) ≤ (1 / 4 : ℝ) ^ t := by
    intro t _
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (4 : ℝ) ≤ Real.exp 4 := by
      have h := pow_lt_pow_left₀ he (by norm_num) (show 4 ≠ 0 by norm_num)
      rw [← Real.exp_nat_mul] at h
      norm_num at h
      linarith
    have h1 : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he4
    have hpow : Real.exp (-(4 : ℝ) * (t : ℝ)) = (Real.exp (-4 : ℝ)) ^ t := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 t
  calc ∑ t ∈ Finset.Icc 1 T, Real.exp (-(4 : ℝ) * (t : ℝ))
      ≤ ∑ t ∈ Finset.Icc 1 T, (1 / 4 : ℝ) ^ t := Finset.sum_le_sum hle
    _ ≤ 1 / 3 := by
        clear hle
        induction T with
        | zero => norm_num
        | succ T ih =>
            have hgeom : ∀ m : ℕ,
                (∑ t ∈ Finset.Icc 1 m, (1 / 4 : ℝ) ^ t) =
                  (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ m) := by
              intro m
              induction m with
              | zero => simp
              | succ m ihm =>
                  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
                  rw [hIcc, Finset.sum_insert hnot, ihm, pow_succ]
                  ring
            rw [hgeom (T + 1)]
            have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ (T + 1) := by positivity
            linarith

/-- Exponent estimate for `sat_testing_t_term_le`:
`q * ln(k * s) - δ * s / 4 ≤ -4`. -/
private lemma sat_testing_exp_le {q k s : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε8 : ε ≤ Real.exp (-8))
    (hL_ge8 : 8 ≤ Real.log ((k : ℝ) * (q : ℝ) / ε))
    (hs_ge : 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) *
      (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 ≤ (s : ℝ)) :
    let L := Real.log ((k : ℝ) * (q : ℝ) / ε)
    let δ := ε / (4 * (k : ℝ) * ((q : ℝ) ^ 2) * L)
    (q : ℝ) * Real.log ((k : ℝ) * (s : ℝ)) - δ * (s : ℝ) / 4 ≤ -4 := by
  intro L δ
  have hL_pos : (0 : ℝ) < L := by linarith
  set s₀ := 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * L ^ 2
  have hs₀_pos : (0 : ℝ) < s₀ := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hs₀_pos hs_ge
  have hlog_split : Real.log ((k : ℝ) * (s : ℝ)) =
      Real.log ((k : ℝ) * s₀) + Real.log ((s : ℝ) / s₀) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp [hs₀_pos.ne']
  have hlog_ratio : Real.log ((s : ℝ) / s₀) ≤ (s : ℝ) / s₀ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_ks0 : Real.log ((k : ℝ) * s₀) ≤ 11 * L := by
    have hks0_le : (k : ℝ) * s₀ ≤ 256 * ((k : ℝ) * (q : ℝ) / ε) ^ 3 * L ^ 2 := by
      dsimp only [s₀]
      have hε_le1 : ε ≤ 1 := hε8.trans (Real.exp_le_one_iff.mpr (by norm_num))
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) ^ 2 * (q : ℝ) ^ 3 / ε ≤ ((k : ℝ) * (q : ℝ) / ε) ^ 3 := by
        rw [div_pow, mul_pow, div_le_div_iff₀ hε0 (by positivity)]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        have hε3 : ε ^ 3 ≤ ε := by nlinarith
        have hq3 : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
        have hk_le : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
        have hkq_le : (k : ℝ) ^ 2 * (q : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 * (q : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hk_le hq3
        exact mul_le_mul hkq_le hε3 (by positivity) (by positivity)
      have hrew : (k : ℝ) * (256 * ((k : ℝ) * (q : ℝ) ^ 3 / ε) * L ^ 2) =
          256 * ((k : ℝ) ^ 2 * (q : ℝ) ^ 3 / ε) * L ^ 2 := by ring
      rw [hrew]
      gcongr
    have hlog1 := Real.log_le_log (by positivity) hks0_le
    have hlog_rhs :
        Real.log (256 * ((k : ℝ) * (q : ℝ) / ε) ^ 3 * L ^ 2) =
          Real.log 256 + 3 * L + 2 * Real.log L := by
      have hkqε : 0 < (k : ℝ) * (q : ℝ) / ε := by positivity
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      rfl
    rw [hlog_rhs] at hlog1
    have hlog256 : Real.log 256 ≤ 6 := by
      have h256 : (256 : ℝ) ≤ Real.exp 6 := by
        have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h6 : (2.7 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
          pow_lt_pow_left₀ he (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at h6
        norm_num at h6
        linarith
      have h := Real.log_le_log (by norm_num) h256
      rwa [Real.log_exp] at h
    have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    linarith
  have hδs0 : δ * s₀ / 4 = 16 * (q : ℝ) * L := by
    dsimp only [δ, s₀]
    have : (k : ℝ) ≠ 0 := by positivity
    have : (q : ℝ) ≠ 0 := by positivity
    field_simp [hε0.ne', hL_pos.ne']
    ring
  have hδs : δ * (s : ℝ) / 4 = 16 * (q : ℝ) * L * ((s : ℝ) / s₀) := by
    rw [← hδs0]; field_simp [hs₀_pos.ne']
  have hratio_ge1 : (1 : ℝ) ≤ (s : ℝ) / s₀ := (one_le_div hs₀_pos).mpr hs_ge
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [hlog_split, hδs]
  set u := (s : ℝ) / s₀
  have hlog_sum : Real.log ((k : ℝ) * s₀) + Real.log u ≤ 11 * L + u - 1 := by linarith
  have hmul_q := mul_le_mul_of_nonneg_left hlog_sum (by positivity : (0 : ℝ) ≤ (q : ℝ))
  have h16L : 11 * L + u - 1 - 16 * L * u ≤ -2 := by
    have hLu : L * 1 ≤ L * u := mul_le_mul_of_nonneg_left hratio_ge1 hL_pos.le
    have h15 : 15 * u ≤ 15 * (L * u) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ L by linarith) (by linarith : 0 ≤ u)
      linarith
    linarith
  have hmul_q2 := mul_le_mul_of_nonneg_left h16L (by positivity : (0 : ℝ) ≤ (q : ℝ))
  linarith [hmul_q, hmul_q2, hq2]

/-- Per-`t` union-bound term estimate for `sat_canonical_tester_sound_small_eps`. -/
private lemma sat_testing_t_term_le {q k n s T t : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε8 : ε ≤ Real.exp (-8))
    (hs_lt : s < n)
    (hs_ge : 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) *
      (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 ≤ (s : ℝ))
    (hT_le : (T : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε)
    (h2Tq_le_s : 2 * (T : ℝ) * (q : ℝ) ≤ (s : ℝ))
    (hL_ge8 : 8 ≤ Real.log ((k : ℝ) * (q : ℝ) / ε))
    (ht1 : 1 ≤ t) (htT : t ≤ T) :
    let L := Real.log ((k : ℝ) * (q : ℝ) / ε)
    let δ := ε / (4 * (k : ℝ) * ((q : ℝ) ^ 2) * L)
    (∑ r ∈ Finset.Icc t (t * (q - 1)),
      (n.choose r : ℝ) * ((k : ℝ) ^ r) *
        (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ)) /
      (n.choose s : ℝ) ≤ Real.exp (-(4 : ℝ) * (t : ℝ)) := by
  intro L δ
  have hL_pos : (0 : ℝ) < L := by linarith
  have hch_ns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_lt.le
  have ht_le_T_r : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  have hδt_le : δ * (t : ℝ) ≤ 1 / 4 := by
    have h1 : δ * (t : ℝ) ≤ δ * (8 * (k : ℝ) * (q : ℝ) / ε) :=
      mul_le_mul_of_nonneg_left (ht_le_T_r.trans hT_le) (by positivity)
    have h2 : δ * (8 * (k : ℝ) * (q : ℝ) / ε) = 2 / ((q : ℝ) * L) := by
      dsimp only [δ]
      have : (k : ℝ) ≠ 0 := by positivity
      have : (q : ℝ) ≠ 0 := by positivity
      field_simp [hε0.ne', hL_pos.ne']
      ring
    have h3 : 2 / ((q : ℝ) * L) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    linarith
  have hterm_r : ∀ r ∈ Finset.Icc t (t * (q - 1)),
      (n.choose r : ℝ) * ((k : ℝ) ^ r) *
        (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ) /
        (n.choose s : ℝ) ≤
        (((k : ℝ) * (s : ℝ)) ^ r) * Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hrt, hr_le⟩
    have hrs : r ≤ s := by
      have h1 : (r : ℝ) ≤ 2 * (T : ℝ) * (q : ℝ) := by
        have : (r : ℝ) ≤ (t : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        nlinarith
      exact_mod_cast (h1.trans h2Tq_le_s)
    have hrn : r ≤ n := hrs.trans hs_lt.le
    have hsr_le : s - r ≤ n - r := by omega
    have hch_nr_pos : (0 : ℝ) < ((n - r).choose (s - r) : ℝ) := by
      exact_mod_cast Nat.choose_pos hsr_le
    have hratio_id : (n.choose r : ℝ) / (n.choose s : ℝ) =
        (s.choose r : ℝ) / ((n - r).choose (s - r) : ℝ) := by
      rw [div_eq_div_iff hch_ns_pos.ne' hch_nr_pos.ne']
      exact_mod_cast (choose_mul_choose_sdiff n s r hrs hs_lt.le).trans (mul_comm _ _)
    set M := min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))
    have hM_le_nr : M ≤ n - r := min_le_left _ _
    have hM_pow := choose_div_choose_le_pow M (n - r) (s - r) hM_le_nr hsr_le
    have hr_le_half_δtn : (r : ℝ) ≤ (δ * (t : ℝ) / 2) * (n : ℝ) := by
      have h1 : (r : ℝ) ≤ (t : ℝ) * (q : ℝ) := by
        have : (r : ℝ) ≤ (t : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hr_le
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        nlinarith
      have h2 : (q : ℝ) ≤ (δ / 2) * (n : ℝ) := by
        have hn_ge : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs_lt.le
        have h3 : (q : ℝ) ≤ (δ / 2) * (256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * L ^ 2) := by
          have hrew : (δ / 2) * (256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * L ^ 2) =
              32 * (q : ℝ) * L := by
            dsimp only [δ]
            have : (k : ℝ) ≠ 0 := by positivity
            have : (q : ℝ) ≠ 0 := by positivity
            field_simp [hε0.ne', hL_pos.ne']
            ring
          rw [hrew]
          nlinarith
        have hδnn : 0 ≤ δ / 2 := by positivity
        nlinarith
      nlinarith
    have hnr_pos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - r by omega)
    have hM_frac : (M : ℝ) / ((n - r : ℕ) : ℝ) ≤ Real.exp (-(δ * (t : ℝ)) / 2) := by
      have h1m_nn : 0 ≤ (1 - δ * (t : ℝ)) * (n : ℝ) := by
        have : 0 ≤ 1 - δ * (t : ℝ) := by linarith [hδt_le]
        positivity
      have hM_le_fl : (M : ℝ) ≤ (1 - δ * (t : ℝ)) * (n : ℝ) :=
        (by exact_mod_cast min_le_right (n - r) _ : (M : ℝ) ≤ _).trans (Nat.floor_le h1m_nn)
      have hnr_ge : (1 - δ * (t : ℝ) / 2) * (n : ℝ) ≤ ((n - r : ℕ) : ℝ) := by
        have hsub : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hrn
        linarith [hr_le_half_δtn]
      have h1 : (M : ℝ) / ((n - r : ℕ) : ℝ) ≤ 1 - δ * (t : ℝ) / 2 := by
        rw [div_le_iff₀ hnr_pos]
        have hnonneg : 0 ≤ 1 - δ * (t : ℝ) / 2 := by linarith [hδt_le]
        have hsq : (1 - δ * (t : ℝ)) * (n : ℝ) ≤
            (1 - δ * (t : ℝ) / 2) * ((1 - δ * (t : ℝ) / 2) * (n : ℝ)) := by
          have hdiff : (1 - δ * (t : ℝ) / 2) * (1 - δ * (t : ℝ) / 2) - (1 - δ * (t : ℝ)) =
              (δ * (t : ℝ) / 2) ^ 2 := by ring
          have hnn : 0 ≤ (δ * (t : ℝ) / 2) ^ 2 := by positivity
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
          have hle : 1 - δ * (t : ℝ) ≤ (1 - δ * (t : ℝ) / 2) * (1 - δ * (t : ℝ) / 2) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_right hle hn_nn
          linarith [hmul, show (1 - δ * (t : ℝ) / 2) * (1 - δ * (t : ℝ) / 2) * (n : ℝ) =
            (1 - δ * (t : ℝ) / 2) * ((1 - δ * (t : ℝ) / 2) * (n : ℝ)) by ring]
        have hstep := mul_le_mul_of_nonneg_left hnr_ge hnonneg
        linarith [hM_le_fl, hsq, hstep]
      exact h1.trans (by linarith [Real.add_one_le_exp (-(δ * (t : ℝ)) / 2)])
    have hsr_ge_half : (s : ℝ) / 2 ≤ ((s - r : ℕ) : ℝ) := by
      have h2r_le : 2 * (r : ℝ) ≤ (s : ℝ) := by
        have h1 : (r : ℝ) ≤ (t : ℝ) * (q : ℝ) :=
          (by exact_mod_cast hr_le : (r : ℝ) ≤ (t : ℝ) * ((q - 1 : ℕ) : ℝ)).trans
            (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le q 1) (by positivity))
        have h2 : (t : ℝ) * (q : ℝ) ≤ (T : ℝ) * (q : ℝ) :=
          mul_le_mul_of_nonneg_right ht_le_T_r (by positivity)
        linarith [h1, h2, h2Tq_le_s]
      have hsub : ((s - r : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := Nat.cast_sub hrs
      linarith [h2r_le, hsub]
    have hpow_exp : ((M : ℝ) / ((n - r : ℕ) : ℝ)) ^ (s - r) ≤
        Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
      calc ((M : ℝ) / ((n - r : ℕ) : ℝ)) ^ (s - r)
          ≤ (Real.exp (-(δ * (t : ℝ)) / 2)) ^ (s - r) :=
            pow_le_pow_left₀ (by positivity) hM_frac (s - r)
        _ = Real.exp (((s - r : ℕ) : ℝ) * (-(δ * (t : ℝ)) / 2)) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
            refine Real.exp_le_exp.mpr ?_
            have hδt_nn : 0 ≤ δ * (t : ℝ) / 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_right hsr_ge_half hδt_nn
            linarith [hmul]
    have hcomb : (n.choose r : ℝ) * ((k : ℝ) ^ r) * (M.choose (s - r) : ℝ) / (n.choose s : ℝ) =
        (s.choose r : ℝ) * ((k : ℝ) ^ r) *
          ((M.choose (s - r) : ℝ) / ((n - r).choose (s - r) : ℝ)) := by
      calc (n.choose r : ℝ) * ((k : ℝ) ^ r) * (M.choose (s - r) : ℝ) / (n.choose s : ℝ)
          = ((n.choose r : ℝ) / (n.choose s : ℝ)) * ((k : ℝ) ^ r) * (M.choose (s - r) : ℝ) := by
            ring
        _ = ((s.choose r : ℝ) / ((n - r).choose (s - r) : ℝ)) *
              ((k : ℝ) ^ r) * (M.choose (s - r) : ℝ) := by rw [hratio_id]
        _ = (s.choose r : ℝ) * ((k : ℝ) ^ r) *
              ((M.choose (s - r) : ℝ) / ((n - r).choose (s - r) : ℝ)) := by ring
    rw [hcomb]
    have hsr_pow : (s.choose r : ℝ) * ((k : ℝ) ^ r) ≤ ((k : ℝ) * (s : ℝ)) ^ r := by
      rw [mul_pow, mul_comm ((k : ℝ) ^ r)]
      exact mul_le_mul_of_nonneg_right (choose_le_pow_self s r) (by positivity)
    exact mul_le_mul hsr_pow (hM_pow.trans hpow_exp) (by positivity) (by positivity)
  rw [Finset.sum_div]
  have hs_ge2 : 2 ≤ s := by
    have : (2 : ℝ) ≤ (s : ℝ) := by
      have h1 : (2 : ℝ) ≤ 2 * (T : ℝ) * (q : ℝ) := by
        have ht1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
        have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      linarith
    exact_mod_cast this
  have hsum_r : ∑ r ∈ Finset.Icc t (t * (q - 1)),
      (n.choose r : ℝ) * ((k : ℝ) ^ r) *
        (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ) /
        (n.choose s : ℝ) ≤
      ((k : ℝ) * (s : ℝ)) ^ (t * q) * Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
    have hks_ge1 : (1 : ℝ) ≤ (k : ℝ) * (s : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
      nlinarith
    have hcnt : (#(Finset.Icc t (t * (q - 1))) : ℝ) ≤ ((k : ℝ) * (s : ℝ)) ^ t := by
      have h1 : #(Finset.Icc t (t * (q - 1))) ≤ t * (q - 1) := by
        rw [Nat.card_Icc]; omega
      have h2 : ((t * (q - 1) : ℕ) : ℝ) ≤ (s : ℝ) := by
        rw [Nat.cast_mul]
        have : (t : ℝ) * ((q - 1 : ℕ) : ℝ) ≤ 2 * (T : ℝ) * (q : ℝ) := by
          have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
          nlinarith
        exact this.trans h2Tq_le_s
      have h3 : (s : ℝ) ≤ (k : ℝ) * (s : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have h4 : (k : ℝ) * (s : ℝ) ≤ ((k : ℝ) * (s : ℝ)) ^ t :=
        le_self_pow₀ hks_ge1 (by omega)
      exact (by exact_mod_cast h1 : (#(Finset.Icc t (t * (q - 1))) : ℝ) ≤ _).trans
        (h2.trans (h3.trans h4))
    calc ∑ r ∈ Finset.Icc t (t * (q - 1)),
          (n.choose r : ℝ) * ((k : ℝ) ^ r) *
            (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ) /
            (n.choose s : ℝ)
        ≤ ∑ r ∈ Finset.Icc t (t * (q - 1)),
            (((k : ℝ) * (s : ℝ)) ^ r) * Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) :=
          Finset.sum_le_sum hterm_r
      _ ≤ ∑ _r ∈ Finset.Icc t (t * (q - 1)),
            (((k : ℝ) * (s : ℝ)) ^ (t * (q - 1))) *
              Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
          refine Finset.sum_le_sum fun r hr => ?_
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact pow_le_pow_right₀ hks_ge1 (Finset.mem_Icc.mp hr).2
      _ = (#(Finset.Icc t (t * (q - 1))) : ℝ) *
            (((k : ℝ) * (s : ℝ)) ^ (t * (q - 1))) *
              Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((k : ℝ) * (s : ℝ)) ^ t * (((k : ℝ) * (s : ℝ)) ^ (t * (q - 1))) *
            Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
          gcongr
      _ = ((k : ℝ) * (s : ℝ)) ^ (t * q) * Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) := by
          rw [← pow_add]
          congr 2
          have : t + t * (q - 1) = t * q := by
            have hq1 : 1 + (q - 1) = q := by omega
            calc t + t * (q - 1) = t * (1 + (q - 1)) := by ring
              _ = t * q := by rw [hq1]
          exact this
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hks_pos : (0 : ℝ) < (k : ℝ) * (s : ℝ) := by positivity
  have hks_eq : ((k : ℝ) * (s : ℝ)) ^ (t * q) * Real.exp (-(δ * (t : ℝ) * (s : ℝ)) / 4) =
      Real.exp ((t : ℝ) * ((q : ℝ) * Real.log ((k : ℝ) * (s : ℝ)) - δ * (s : ℝ) / 4)) := by
    have h1 : ((k : ℝ) * (s : ℝ)) ^ (t * q) =
        Real.exp (((t * q : ℕ) : ℝ) * Real.log ((k : ℝ) * (s : ℝ))) := by
      rw [Real.exp_nat_mul, Real.exp_log hks_pos]
    rw [h1, ← Real.exp_add]
    congr 1
    push_cast; ring
  have hexp_le : (q : ℝ) * Real.log ((k : ℝ) * (s : ℝ)) - δ * (s : ℝ) / 4 ≤ -4 :=
    sat_testing_exp_le hq hk hε0 hε8 hL_ge8 hs_ge
  refine hsum_r.trans ?_
  rw [hks_eq]
  refine Real.exp_le_exp.mpr ?_
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hexp_le ht_nn
  linarith [hmul]

/-- Soundness of the natural canonical tester for `(q,k)`-SAT (`main.tex:752-772`) in the
regime `0 < ε ≤ exp (-8)`, `s < n`, with sample size
`s ≥ 256 * (k * q^3 / ε) * (ln(k * q / ε))^2`. -/
theorem sat_canonical_tester_sound_small_eps {q k n s : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε8 : ε ≤ Real.exp (-8))
    (hs_lt : s < n)
    (hs_ge : 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) *
      (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 ≤ (s : ℝ))
    (φ : UniformCSP q (Fin n) k) (hfar : φ.IsFar ε) :
    canonicalCSPAcceptProb q k n s φ UniformCSP.IsSatisfiable ≤ 1 / 3 := by
  classical
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set H := cspHypergraph φ
  set L := Real.log ((k : ℝ) * (q : ℝ) / ε)
  set T := Nat.floor (8 * (k : ℝ) * (q : ℝ) / ε)
  set δ := ε / (4 * (k : ℝ) * ((q : ℝ) ^ 2) * L)
  have hkq_ge2 : (2 : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
    have : 2 ≤ k * q := by nlinarith
    exact_mod_cast this
  have hL_ge8 : (8 : ℝ) ≤ L := by
    have hge : Real.exp 8 ≤ (k : ℝ) * (q : ℝ) / ε := by
      rw [le_div_iff₀ hε0]
      have hmul : Real.exp 8 * ε ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hε8 (Real.exp_pos 8).le
        rw [← Real.exp_add] at h1
        simpa using h1
      nlinarith
    have h := Real.log_le_log (Real.exp_pos 8) hge
    rwa [Real.log_exp] at h
  have hL_pos : (0 : ℝ) < L := by linarith
  have hT_le : (T : ℝ) ≤ 8 * (k : ℝ) * (q : ℝ) / ε := Nat.floor_le (by positivity)
  have h2qn : 2 * q ≤ n := by
    have h1 : (2 * q : ℝ) ≤ (s : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hε1 : ε < 1 := lt_of_le_of_lt hε8 (Real.exp_lt_one_iff.mpr (by norm_num))
      have hL2 : (64 : ℝ) ≤ L ^ 2 := by nlinarith
      have hkq3_ge : (q : ℝ) ≤ (k : ℝ) * ((q : ℝ) ^ 3) / ε := by
        rw [le_div_iff₀ hε0]
        have hq3 : (q : ℝ) ^ 3 = (q : ℝ) * ((q : ℝ) ^ 2) := by ring
        have hq2_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        nlinarith [hq3, hq2_ge4]
      nlinarith
    have h2 : 2 * q ≤ s := by exact_mod_cast h1
    omega
  -- Check `2 * T * q ≤ s` and `T * (q - 1) ≤ s`
  have h2Tq_le_s : 2 * (T : ℝ) * (q : ℝ) ≤ (s : ℝ) := by
    have h1 : 2 * (T : ℝ) * (q : ℝ) ≤ 16 * (k : ℝ) * ((q : ℝ) ^ 2) / ε := by
      have hmul := mul_le_mul_of_nonneg_right hT_le (show (0 : ℝ) ≤ 2 * (q : ℝ) by positivity)
      have hrew1 : (T : ℝ) * (2 * (q : ℝ)) = 2 * (T : ℝ) * (q : ℝ) := by ring
      have hrew2 : 8 * (k : ℝ) * (q : ℝ) / ε * (2 * (q : ℝ)) =
          16 * (k : ℝ) * ((q : ℝ) ^ 2) / ε := by ring
      linarith
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hL2 : (64 : ℝ) ≤ L ^ 2 := by nlinarith
    have h2 : 16 * (k : ℝ) * ((q : ℝ) ^ 2) / ε ≤
        256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * L ^ 2 := by
      have hnn : (0 : ℝ) ≤ (k : ℝ) * ((q : ℝ) ^ 2) / ε := by positivity
      have hrew : 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * L ^ 2 =
          ((k : ℝ) * ((q : ℝ) ^ 2) / ε) * (256 * (q : ℝ) * L ^ 2) := by ring
      have hrewL : 16 * (k : ℝ) * ((q : ℝ) ^ 2) / ε =
          ((k : ℝ) * ((q : ℝ) ^ 2) / ε) * 16 := by ring
      have hbig : (16 : ℝ) ≤ 256 * (q : ℝ) * L ^ 2 := by nlinarith
      rw [hrew, hrewL]
      exact mul_le_mul_of_nonneg_left hbig hnn
    linarith
  -- Step 1: cover every satisfiable `s`-subset `S` by a small container `(t, F)`
  set Good := (Finset.univ.powersetCard s).filter fun S : Finset (Fin n) =>
    (φ.restrict S).IsSatisfiable
  -- Define valid `(A, α)` pairs indexing fingerprints `F` of size `r`
  let mkF : (A : Finset (Fin n)) → (A → Fin k) → Finset (Fin n × Fin k) :=
    fun A α => A.attach.image fun v => (v.1, α v)
  let setsFor (t : ℕ) (A : Finset (Fin n)) (α : A → Fin k) : Finset (Finset (Fin n)) :=
    let F := mkF A α
    let C := hContainerSet H n F t
    if (#(varsOf C) : ℝ) ≤ (1 - δ * (t : ℝ)) * (n : ℝ) then
      ((varsOf C \ A).powersetCard (s - #A)).image fun B => A ∪ B
    else ∅
  have hGood_cover : Good ⊆
      (Finset.Icc 1 T).biUnion fun t =>
        (Finset.Icc t (t * (q - 1))).biUnion fun r =>
          (Finset.univ.powersetCard r).biUnion fun A =>
            (Finset.univ : Finset (A → Fin k)).biUnion fun α =>
              setsFor t A α := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpow, hSsat⟩
    have hScard : #S = s := (Finset.mem_powersetCard.mp hSpow).2
    obtain ⟨I, hIindep, hIdist, hIvars⟩ :=
      (isSatisfiable_restrict_iff_exists_indep φ S).mp hSsat
    have hIcard : #I = s := by
      rw [← card_varsOf_eq_of_distinctVars hIdist, hIvars, hScard]
    obtain ⟨t, ht1, ht_le, hCbound⟩ :=
      hypergraph_container_lemma_sat φ hq (by simpa using h2qn) hk hε0 hε8 hfar hIindep
    have ht_le_T : t ≤ T := Nat.le_floor ht_le
    set F := hContainerFingerprint H n I t
    have hinv := hContainer_invariants H n hIindep t
    have hclos := hContainer_closure H n hIindep t
    have hFdist : DistinctVars F := distinctVars_subset hinv.1 hIdist
    have hF_le : #F ≤ t * (q - 1) := card_hContainerFingerprint_le H n hq hIindep t
    have htq_le_I : t * (q - 1) ≤ #I := by
      rw [hIcard]
      have h1 : ((t * (q - 1) : ℕ) : ℝ) ≤ 2 * (T : ℝ) * (q : ℝ) := by
        rw [Nat.cast_mul]
        have htT : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht_le_T
        have hqm1 : ((q - 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.sub_le q 1
        nlinarith
      exact_mod_cast (h1.trans h2Tq_le_s)
    have ht_le_F : t ≤ #F := le_card_hContainerFingerprint H n hq hIindep t htq_le_I
    set A := varsOf F
    have hAcard : #A = #F := card_varsOf_eq_of_distinctVars hFdist
    have hAsubS : A ⊆ S := hIvars ▸ varsOf_mono hinv.1
    have hchooseF : ∀ v : A, ∃ c : Fin k, (v.1, c) ∈ F := fun v => mem_varsOf.mp v.2
    let α : A → Fin k := fun v => (hchooseF v).choose
    have hF_eq : mkF A α = F := by
      ext ⟨v, c⟩
      simp only [mkF, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨v', hv', hpair⟩
        cases hpair
        exact (hchooseF ⟨v, hv'⟩).choose_spec
      · intro hvc
        have hvA : v ∈ A := mem_varsOf.mpr ⟨c, hvc⟩
        refine ⟨v, hvA, ?_⟩
        exact Prod.ext rfl ((distinctVars_iff.mp hFdist) (v, α ⟨v, hvA⟩)
          (hchooseF ⟨v, hvA⟩).choose_spec (v, c) hvc rfl)
    refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le_T⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨#F, Finset.mem_Icc.mpr ⟨ht_le_F, hF_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩,
      ?_⟩
    refine Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _, ?_⟩
    dsimp only [setsFor]
    rw [hF_eq, hclos]
    have hCbound' : (#(varsOf (hContainerSet H n I t)) : ℝ) ≤ (1 - δ * (t : ℝ)) * (n : ℝ) := by
      have hrew : 1 - ε * (t : ℝ) / (4 * (k : ℝ) * (q : ℝ) ^ 2 * L) = 1 - δ * (t : ℝ) := by
        dsimp only [δ]; ring
      rw [Fintype.card_fin] at hCbound
      dsimp only [H, L] at hrew ⊢
      rw [← hrew]
      exact hCbound
    simp only [hCbound', ↓reduceIte]
    refine Finset.mem_image.mpr ⟨S \ A, ?_, Finset.union_sdiff_of_subset hAsubS⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_sdiff_of_subset hAsubS, hScard]⟩
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvS, hvnotA⟩
    rw [Finset.mem_sdiff]
    refine ⟨?_, hvnotA⟩
    rcases mem_varsOf.mp (hIvars.symm ▸ hvS) with ⟨c, hvcI⟩
    have hvcNotF : (v, c) ∉ F := fun h => hvnotA (mem_varsOf.mpr ⟨c, h⟩)
    exact mem_varsOf.mpr ⟨c, hinv.2.1 (v, c) hvcI hvcNotF⟩
  -- Step 2: cardinal bound on each term in the union
  have hGood_card : (#Good : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
        (n.choose r : ℝ) * ((k : ℝ) ^ r) *
          (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ) := by
    have hnat : #Good ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
          n.choose r * k ^ r *
            (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
      calc #Good
          ≤ #((Finset.Icc 1 T).biUnion fun t =>
              (Finset.Icc t (t * (q - 1))).biUnion fun r =>
                (Finset.univ.powersetCard r).biUnion fun A =>
                  (Finset.univ : Finset (A → Fin k)).biUnion fun α => setsFor t A α) :=
            Finset.card_le_card hGood_cover
        _ ≤ ∑ t ∈ Finset.Icc 1 T,
              #((Finset.Icc t (t * (q - 1))).biUnion fun r =>
                (Finset.univ.powersetCard r).biUnion fun A =>
                  (Finset.univ : Finset (A → Fin k)).biUnion fun α => setsFor t A α) :=
            Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
              #((Finset.univ.powersetCard r).biUnion fun A =>
                (Finset.univ : Finset (A → Fin k)).biUnion fun α => setsFor t A α) :=
            Finset.sum_le_sum fun t _ => Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
              ∑ A ∈ Finset.univ.powersetCard r,
                #((Finset.univ : Finset (A → Fin k)).biUnion fun α => setsFor t A α) :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun r _ => Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
              ∑ A ∈ Finset.univ.powersetCard r, ∑ α : A → Fin k, #(setsFor t A α) :=
            Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun r _ =>
              Finset.sum_le_sum fun A _ => Finset.card_biUnion_le
        _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
              n.choose r * k ^ r *
                (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
            refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun r _ => ?_
            have hA_each : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
                (∑ α : A → Fin k, #(setsFor t A α)) ≤
                  k ^ r *
                    (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
              intro A hA
              have hAcard : #A = r := (Finset.mem_powersetCard.mp hA).2
              have hα_each : ∀ α : A → Fin k,
                  #(setsFor t A α) ≤
                    (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
                intro α
                dsimp only [setsFor]
                split_ifs with hC
                · refine Finset.card_image_le.trans ?_
                  rw [Finset.card_powersetCard, hAcard]
                  refine Nat.choose_le_choose (s - r) (le_min ?_ ?_)
                  · have hsub : varsOf (hContainerSet H n (mkF A α) t) \ A ⊆ Finset.univ \ A :=
                      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
                    calc #(varsOf (hContainerSet H n (mkF A α) t) \ A)
                        ≤ #(Finset.univ \ A) := Finset.card_le_card hsub
                      _ = n - r := by
                        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
                          Fintype.card_fin, hAcard]
                  · exact (Finset.card_le_card Finset.sdiff_subset).trans (Nat.le_floor hC)
                · simp
              calc ∑ α : A → Fin k, #(setsFor t A α)
                  ≤ ∑ _α : A → Fin k,
                      (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) :=
                    Finset.sum_le_sum fun α _ => hα_each α
                _ = Fintype.card (A → Fin k) *
                      (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
                    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
                _ = k ^ r *
                      (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
                    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hAcard]
            calc ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
                    ∑ α : A → Fin k, #(setsFor t A α)
                ≤ ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
                    (k ^ r *
                      (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r)) :=
                  Finset.sum_le_sum hA_each
              _ = n.choose r *
                    (k ^ r *
                      (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r)) := by
                  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                    Fintype.card_fin, smul_eq_mul]
              _ = n.choose r * k ^ r *
                    (min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) := by
                  ring
    exact_mod_cast hnat
  -- Step 3: divide by `n.choose s` and apply the exponential bound
  rw [canonicalCSPAcceptProb_eq]
  have hch_ns_pos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_lt.le
  rw [div_le_iff₀ hch_ns_pos]
  -- Show each `t`-term divided by `n.choose s` is at most `exp (-4 * t)`
  have hterm_le : ∀ t ∈ Finset.Icc 1 T,
      (∑ r ∈ Finset.Icc t (t * (q - 1)),
        (n.choose r : ℝ) * ((k : ℝ) ^ r) *
          (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ)) /
        (n.choose s : ℝ) ≤ Real.exp (-(4 : ℝ) * (t : ℝ)) := fun t ht =>
    sat_testing_t_term_le hq hk hε0 hε8 hs_lt hs_ge hT_le h2Tq_le_s hL_ge8
      (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
  have hsum_all : (∑ t ∈ Finset.Icc 1 T, ∑ r ∈ Finset.Icc t (t * (q - 1)),
      (n.choose r : ℝ) * ((k : ℝ) ^ r) *
        (((min (n - r) (Nat.floor ((1 - δ * (t : ℝ)) * (n : ℝ)))).choose (s - r) : ℕ) : ℝ)) /
      (n.choose s : ℝ) ≤ 1 / 3 := by
    rw [Finset.sum_div]
    exact (Finset.sum_le_sum hterm_le).trans (sum_exp_neg_four_le T)
  have hGood_div : (#Good : ℝ) / (n.choose s : ℝ) ≤ 1 / 3 :=
    (div_le_div_of_nonneg_right hGood_card hch_ns_pos.le).trans hsum_all
  exact (div_le_iff₀ hch_ns_pos).mp hGood_div

/-- **Theorem 1 (`thm:sat`, `main.tex:180-183` & `main.tex:745-750`)**:
the natural canonical tester for `(q,k)`-SAT (`2 ≤ q`, `q ≤ n`, `1 ≤ k`, `0 < ε ≤ 1`) is a
one-sided `(1/3, 1)` `ε`-tester with sample complexity `O((k q^3 / ε) ln^2(k q / ε))`. -/
theorem sat_sample_complexity :
    ∃ C : ℝ, 0 < C ∧ ∀ {q k n : ℕ} {ε : ℝ},
      2 ≤ q → q ≤ n → 1 ≤ k → 0 < ε → ε ≤ 1 →
      ∃ s : ℕ,
        IsCanonicalCSPTester q k n s ε (1 / 3) 1 UniformCSP.IsSatisfiable ∧
        (cspSampleComplexity q k n ε : ℝ) ≤ (s : ℝ) ∧
        (s : ℝ) ≤ C * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) *
          (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by
  classical
  let C : ℝ := 256 * Real.exp 8 * (1 + 8 / Real.log 2) ^ 2 + 1 / (8 * Real.log 2 ^ 2)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {q k n} {ε} hq hqn hk hε0 hε1 => ?_⟩
  set ε' := min ε (Real.exp (-8))
  have hε'_pos : 0 < ε' := lt_min hε0 (Real.exp_pos _)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hε'_le8 : ε' ≤ Real.exp (-8) := min_le_right _ _
  set s_target : ℕ := Nat.ceil (256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε') *
    (Real.log ((k : ℝ) * (q : ℝ) / ε')) ^ 2)
  set s := min n s_target
  have hs_le_n : s ≤ n := min_le_left _ _
  have haccept : ∀ φ : UniformCSP q (Fin n) k, φ.IsSatisfiable →
      (1 : ℝ) ≤ canonicalCSPAcceptProb q k n s φ UniformCSP.IsSatisfiable := by
    intro φ hsat
    rw [canonicalCSPAcceptProb_eq]
    have hfilt : (Finset.univ.powersetCard s).filter
        (fun S : Finset (Fin n) => (φ.restrict S).IsSatisfiable) =
        Finset.univ.powersetCard s :=
      Finset.filter_true_of_mem fun S _ => UniformCSP.isSatisfiable_restrict hsat S
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hpos : (0 : ℝ) < (n.choose s : ℝ) := by exact_mod_cast Nat.choose_pos hs_le_n
    rw [div_self hpos.ne']
  have hreject : ∀ φ : UniformCSP q (Fin n) k, φ.IsFar ε →
      canonicalCSPAcceptProb q k n s φ UniformCSP.IsSatisfiable ≤ 1 / 3 := by
    intro φ hfar
    by_cases hsn : s < n
    · have hs_eq : s = s_target := by omega
      have hs_ge : 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε') *
          (Real.log ((k : ℝ) * (q : ℝ) / ε')) ^ 2 ≤ (s : ℝ) := by
        rw [hs_eq]; exact Nat.le_ceil _
      have hfar' : φ.IsFar ε' := by
        rw [UniformCSP.isFar_iff_forall_falsified] at hfar ⊢
        intro a
        have hch : (0 : ℝ) ≤ ((Fintype.card (Fin n)).choose q : ℝ) := by positivity
        exact (mul_le_mul_of_nonneg_right hε'_le_ε hch).trans (hfar a)
      exact sat_canonical_tester_sound_small_eps hq hk hε'_pos hε'_le8 hsn hs_ge φ hfar'
    · have hseq : s = n := by omega
      rw [hseq, canonicalCSPAcceptProb_eq]
      have hunsat : ¬ φ.IsSatisfiable :=
        UniformCSP.not_isSatisfiable_of_isFar hfar hε0 (by simpa using hqn)
      have hfilt_empty : (Finset.univ.powersetCard n).filter
          (fun S : Finset (Fin n) => (φ.restrict S).IsSatisfiable) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS hsatS
        have hSeq : S = Finset.univ :=
          Finset.eq_univ_of_card S (by simpa using (Finset.mem_powersetCard.mp hS).2)
        rw [hSeq] at hsatS
        apply hunsat
        rw [UniformCSP.isSatisfiable_iff] at hsatS ⊢
        rcases hsatS with ⟨a, ha⟩
        exact ⟨a, UniformCSP.satisfies_iff.mpr fun e =>
          (UniformCSP.accepts_restrict φ Finset.univ e a).mp
            ((UniformCSP.satisfies_iff.mp ha) e) (Finset.subset_univ e)⟩
      rw [hfilt_empty, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
  have htester : IsCanonicalCSPTester q k n s ε (1 / 3) 1 UniformCSP.IsSatisfiable :=
    ⟨hs_le_n, by norm_num, by norm_num, le_rfl, haccept, hreject⟩
  have hsc_le : (cspSampleComplexity q k n ε : ℝ) ≤ (s : ℝ) := by
    exact_mod_cast cspSampleComplexity_le htester
  -- Bound `(s : ℝ) ≤ s_target ≤ C * (k q^3 / ε) * (ln(k q / ε))^2`
  have hinv_eps' : 1 / ε' ≤ Real.exp 8 / ε := by
    have hmin : ε * Real.exp (-8) ≤ ε' := by
      refine le_min ?_ ?_
      · have : Real.exp (-8 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith
      · nlinarith [Real.exp_pos (-8 : ℝ)]
    rw [div_le_div_iff₀ hε'_pos hε0]
    have hmul := mul_le_mul_of_nonneg_left hmin (Real.exp_pos 8).le
    have hcancel : Real.exp 8 * (ε * Real.exp (-8)) = ε := by
      calc Real.exp 8 * (ε * Real.exp (-8)) = ε * (Real.exp 8 * Real.exp (-8)) := by ring
        _ = ε * Real.exp (8 + (-8)) := by rw [← Real.exp_add]
        _ = ε := by simp
    linarith
  have hkq_ge2 : (2 : ℝ) ≤ (k : ℝ) * (q : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    have hkq2 : (2 : ℝ) ≤ (k : ℝ) * (q : ℝ) := by
      have : 2 ≤ k * q := by nlinarith
      exact_mod_cast this
    nlinarith
  have hL_ge : Real.log 2 ≤ Real.log ((k : ℝ) * (q : ℝ) / ε) :=
    Real.log_le_log (by norm_num) hkq_ge2
  have hL_pos : 0 < Real.log ((k : ℝ) * (q : ℝ) / ε) := lt_of_lt_of_le hlog2_pos hL_ge
  have hL'_le : Real.log ((k : ℝ) * (q : ℝ) / ε') ≤
      (1 + 8 / Real.log 2) * Real.log ((k : ℝ) * (q : ℝ) / ε) := by
    have hratio : (k : ℝ) * (q : ℝ) / ε' ≤ Real.exp 8 * ((k : ℝ) * (q : ℝ) / ε) := by
      have hnn : (0 : ℝ) ≤ (k : ℝ) * (q : ℝ) := by positivity
      calc (k : ℝ) * (q : ℝ) / ε' = (k : ℝ) * (q : ℝ) * (1 / ε') := by ring
        _ ≤ (k : ℝ) * (q : ℝ) * (Real.exp 8 / ε) := mul_le_mul_of_nonneg_left hinv_eps' hnn
        _ = Real.exp 8 * ((k : ℝ) * (q : ℝ) / ε) := by ring
    have hlog := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (Real.exp_pos 8).ne' (by positivity), Real.log_exp] at hlog
    have h8 : (8 : ℝ) ≤ (8 / Real.log 2) * Real.log ((k : ℝ) * (q : ℝ) / ε) := by
      have h1 := mul_le_mul_of_nonneg_left hL_ge (show (0 : ℝ) ≤ 8 / Real.log 2 by positivity)
      have h2 : (8 / Real.log 2) * Real.log 2 = 8 := by field_simp [hlog2_pos.ne']
      linarith
    linarith
  have hbase_ge : 8 * Real.log 2 ^ 2 ≤
      ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hkq3 : (8 : ℝ) ≤ (k : ℝ) * ((q : ℝ) ^ 3) / ε := by
      rw [le_div_iff₀ hε0]
      have hq8 : (8 : ℝ) ≤ (q : ℝ) ^ 3 := by
        have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
        have hq3 : (q : ℝ) ^ 3 = (q : ℝ) * ((q : ℝ) ^ 2) := by ring
        nlinarith
      nlinarith
    have hL2 : Real.log 2 ^ 2 ≤ (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by nlinarith
    nlinarith
  have hs_bound : (s : ℝ) ≤ C * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) *
      (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by
    have hs_le_st : (s : ℝ) ≤ (s_target : ℝ) := by exact_mod_cast min_le_right n s_target
    have hst_lt : (s_target : ℝ) ≤
        256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε') * (Real.log ((k : ℝ) * (q : ℝ) / ε')) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmain : 256 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε') *
        (Real.log ((k : ℝ) * (q : ℝ) / ε')) ^ 2 ≤
        256 * Real.exp 8 * (1 + 8 / Real.log 2) ^ 2 *
          ((k : ℝ) * ((q : ℝ) ^ 3) / ε) * (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by
      have hdiv : (k : ℝ) * ((q : ℝ) ^ 3) / ε' ≤ Real.exp 8 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) := by
        have hnn : (0 : ℝ) ≤ (k : ℝ) * ((q : ℝ) ^ 3) := by positivity
        calc (k : ℝ) * ((q : ℝ) ^ 3) / ε' = (k : ℝ) * ((q : ℝ) ^ 3) * (1 / ε') := by ring
          _ ≤ (k : ℝ) * ((q : ℝ) ^ 3) * (Real.exp 8 / ε) := mul_le_mul_of_nonneg_left hinv_eps' hnn
          _ = Real.exp 8 * ((k : ℝ) * ((q : ℝ) ^ 3) / ε) := by ring
      have hL2 : (Real.log ((k : ℝ) * (q : ℝ) / ε')) ^ 2 ≤
          ((1 + 8 / Real.log 2) * Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 := by
        have hL'_nn : 0 ≤ Real.log ((k : ℝ) * (q : ℝ) / ε') :=
          Real.log_nonneg (by
            have : (1 : ℝ) ≤ (k : ℝ) * (q : ℝ) / ε := by linarith
            exact this.trans (div_le_div_of_nonneg_left (by positivity) hε'_pos hε'_le_ε))
        exact pow_le_pow_left₀ hL'_nn hL'_le 2
      have h1 := mul_le_mul hdiv hL2 (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 256 by norm_num)
      linarith [show 256 * (Real.exp 8 * ((k : ℝ) * (q : ℝ) ^ 3 / ε) *
          ((1 + 8 / Real.log 2) * Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2) =
          256 * Real.exp 8 * (1 + 8 / Real.log 2) ^ 2 * ((k : ℝ) * (q : ℝ) ^ 3 / ε) *
          (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2 by ring]
    have hone : (1 : ℝ) ≤ (1 / (8 * Real.log 2 ^ 2)) *
        (((k : ℝ) * ((q : ℝ) ^ 3) / ε) * (Real.log ((k : ℝ) * (q : ℝ) / ε)) ^ 2) := by
      rw [one_div_mul_eq_div, one_le_div (by positivity)]
      exact hbase_ge
    dsimp only [C]
    linarith
  exact ⟨s, htester, hsc_le, hs_bound⟩

end SatSampleComplexity

end Papers.arxiv_2403_18777
