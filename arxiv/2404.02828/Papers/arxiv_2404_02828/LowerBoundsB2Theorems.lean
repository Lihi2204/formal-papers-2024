module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "A camel with a less
   strict diet", arXiv:2404.02828 (v1), https://arxiv.org/abs/2404.02828v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02828.LowerBoundsB2

/-!
# Section 3 (`B = 2`): Stepping and Optimal Round-Trip Theorems (Lemma 3.4, Theorem 3.5)

This module completes the formalization of Lemma 3.4 (Parts 1 and 3) and Theorem 3.5 in
Section 3 of Michiel de Bondt, *"A camel with a less strict diet"*, `arXiv:2404.02828v1`, under
standard Lean axioms:

* **Lemma 3.4, Parts 1 & 3** (`b2_step_round_trip`, `b2_frac_step_round_trip_ge`): Integer and
  upper fractional stepping bounds for $B = 2$ round trips.
* **Theorem 3.5** (`round_trip_b2_upper_bound`, `round_trip_b2_lower_bound`,
  `round_trip_b2_exact_le4`, `round_trip_b2_exact_pow_two`, `round_trip_b2_not_attained_4_to_8`,
  `round_trip_b2_exact_4_to_6`, `round_trip_b2_exact_6_to_8`): Upper and lower bounds,
  exact attainability for $2 \le N \le 4$ and $N = 2^k$, non-attainability of $p_2^{-1}(N)$ on
  $(4, 8)$, and exact optimal distances on $[4, 6]$ and $[6, 8]$.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Lemma 3.4, Parts 1 and 3: Stepping bounds for `B = 2` -/

/-- Lemma 3.4, Part 1: for $n \ge 1$, with $4n$ bananas and back capacity $B = 2$, the camel
can penetrate at least $1$ mile farther into the desert with return than with $2n$ bananas. -/
theorem b2_step_round_trip {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc : CanRoundTrip 2 (2 * (n : ℝ)) c) :
    CanRoundTrip 2 (4 * (n : ℝ)) (c + 1) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hx_eq : (4 * (n : ℝ) - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1) = 1 := by
    rw [show 4 * (n : ℝ) - 1 - 2 * (n : ℝ) = 2 * (n : ℝ) - 1 by ring, div_self hden.ne']
  rcases hc with ⟨s, t, hs_pos, hc_max⟩
  rcases b2_prep_to_pos hn (N := 4 * (n : ℝ)) (by linarith) le_rfl with ⟨tr_prep⟩
  rw [hx_eq] at tr_prep
  rcases b2_skip_first_eat_shift hn zero_le_one le_rfl t hs_pos hc_max with
    ⟨s_fin, t_fin, hs_fin_pos, hmax, _⟩
  refine ⟨s_fin, tr_prep.append t_fin, hs_fin_pos, ?_⟩
  rw [CamelTrace.maxPos_append]
  exact le_trans hmax (le_max_right _ _)

/-- Lemma 3.4, Part 3: for $n \ge 1$ and $2n + 1 \le N \le 4n$, with $N$ bananas and back
capacity $B = 2$, the camel can penetrate at least $(N - 1 - 2n) / (2n - 1)$ miles farther into
the desert with return than with $2n$ bananas. -/
theorem b2_frac_step_round_trip_ge {n : ℕ} (hn : 1 ≤ n) {N c : ℝ}
    (hN1 : 2 * (n : ℝ) + 1 ≤ N) (hN2 : N ≤ 4 * (n : ℝ))
    (hc : CanRoundTrip 2 (2 * (n : ℝ)) c) :
    CanRoundTrip 2 N (c + (N - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  let x : ℝ := (N - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hden.le
  have hx1 : x ≤ 1 := (div_le_one hden).mpr (by linarith)
  rcases hc with ⟨s, t, hs_pos, hc_max⟩
  rcases b2_prep_to_pos hn hN1 hN2 with ⟨tr_prep⟩
  rcases b2_skip_first_eat_shift hn hx0 hx1 t hs_pos hc_max with
    ⟨s_fin, t_fin, hs_fin_pos, hmax, _⟩
  refine ⟨s_fin, tr_prep.append t_fin, hs_fin_pos, ?_⟩
  rw [CamelTrace.maxPos_append]
  exact le_trans hmax (le_max_right _ _)

/-! ### Helper identities for `invPotential 2` and dyadic round trips -/

private lemma invPotential_two_pow_two (k : ℕ) :
    invPotential 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  have h12 : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  have h := invPotential_pow (by norm_num : (0 : ℝ) < 2) k
  rwa [h12] at h

private lemma invPotential_two_cell {k : ℕ} {N : ℝ}
    (h1 : (2 : ℝ) ^ k ≤ N) (h2 : N ≤ (2 : ℝ) ^ (k + 1)) :
    invPotential 2 N = (k : ℝ) + (N - (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by
  have h12 : (1 : ℝ) + 2 / 2 = 2 := by norm_num
  have hcell := invPotential_linear_cell (y := N) (by norm_num : (0 : ℝ) < 2) k
    (by rw [h12]; exact h1) (by rw [h12]; exact h2)
  have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
  rw [hcell, h12]
  field_simp [hpow]

private lemma invPotential_two_le4 {N : ℝ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4) :
    invPotential 2 N = N / 2 := by
  have h := invPotential_two_cell (k := 1) (by simpa using hN2) (by norm_num; exact hN4)
  rw [h]
  norm_num
  ring

private lemma invPotential_two_4_to_8 {N : ℝ} (hN4 : 4 ≤ N) (hN8 : N ≤ 8) :
    invPotential 2 N = (N - 4) / 4 + 2 := by
  have h := invPotential_two_cell (k := 2) (by norm_num; exact hN4) (by norm_num; exact hN8)
  rw [h]
  norm_num
  ring

private lemma b2_round_trip_pow_two {k : ℕ} (hk : 1 ≤ k) :
    CanRoundTrip 2 ((2 : ℝ) ^ k) (k : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h1 | hgt
    · have hk0 : k = 0 := by omega
      subst hk0
      simpa using b2_round_trip_one_of_ge2 (N := 2) le_rfl
    · have hk1 : 1 ≤ k := by omega
      have ih' := ih hk1
      let n : ℕ := 2 ^ (k - 1)
      have hn : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
      have h2n : 2 * (n : ℝ) = (2 : ℝ) ^ k := by
        dsimp [n]
        push_cast
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ (k + 1) := by
        calc 4 * (n : ℝ) = 2 * (2 * (n : ℝ)) := by ring
          _ = 2 * (2 : ℝ) ^ k := by rw [h2n]
          _ = (2 : ℝ) ^ (k + 1) := by rw [← pow_succ']
      have hstep := b2_step_round_trip hn (h2n ▸ ih')
      rw [h4n] at hstep
      push_cast
      exact hstep

private lemma exists_pow_two_bounds {N : ℝ} (hN4 : 4 < N) :
    ∃ k : ℕ, 2 ≤ k ∧ (2 : ℝ) ^ k ≤ N ∧ N ≤ (2 : ℝ) ^ (k + 1) := by
  classical
  have hnat_pow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast
      rw [pow_succ']
      linarith
  have hex : ∃ j : ℕ, N < (2 : ℝ) ^ (j + 1) := by
    refine ⟨⌊N⌋₊ + 1, ?_⟩
    have hfl : N < ((⌊N⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one N
    have hp := hnat_pow (⌊N⌋₊ + 1)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (⌊N⌋₊ + 1) := by positivity
    rw [pow_succ']
    linarith
  let k := Nat.find hex
  have hk_spec : N < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk1 : k ≤ 1 := by omega
    have hpow : (2 : ℝ) ^ (k + 1) ≤ 4 := by
      have : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ 2 := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
      linarith
    linarith
  have hk_min : (2 : ℝ) ^ k ≤ N := by
    have hlt_k : k - 1 < k := by omega
    have hnot := Nat.find_min hex hlt_k
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hnot
    exact le_of_not_gt hnot
  exact ⟨k, hk_ge2, hk_min, hk_spec.le⟩

/-! ### Theorem 3.5: Optimal round-trip bounds for `B = 2` -/

/-- Theorem 3.5, upper bound: in the round-trip variant with $B = 2$ and $N \ge 2$ bananas,
the camel cannot penetrate farther than $p_2^{-1}(N)$ miles into the desert. -/
theorem round_trip_b2_upper_bound {N c : ℝ} (hN : 2 ≤ N)
    (hc : CanRoundTrip 2 N c) : c ≤ invPotential 2 N := by
  have hub := round_trip_upper_bound (B := 2) (by norm_num) (by norm_num; exact hN) hc
  have hmul := invPotential_pow_mul (B := 2) (y := N / 2) (by norm_num) (by linarith) 1
  have h12 : (1 + 2 / (2 : ℝ)) ^ 1 * (N / 2) = N := by norm_num; ring
  rw [h12] at hmul
  linarith

/-- Theorem 3.5, lower bound: in the round-trip variant with $B = 2$ and $N \ge 2$ bananas,
the camel can penetrate strictly farther than $p_2^{-1}(N) - 1/(N - 1)$ miles into the desert. -/
theorem round_trip_b2_lower_bound {N : ℝ} (hN : 2 ≤ N) :
    ∃ c : ℝ, invPotential 2 N - 1 / (N - 1) < c ∧ CanRoundTrip 2 N c := by
  rcases le_or_gt N 4 with hN4 | hN4
  · refine ⟨N / 2, ?_, b2_round_trip_le4 hN hN4⟩
    rw [invPotential_two_le4 hN hN4]
    have hpos : 0 < 1 / (N - 1) := one_div_pos.mpr (by linarith)
    linarith
  · rcases exists_pow_two_bounds hN4 with ⟨k, hk2, hlow, hhigh⟩
    have hinv : invPotential 2 N = (k : ℝ) + (N - (2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
      invPotential_two_cell hlow hhigh
    have hrt_k : CanRoundTrip 2 ((2 : ℝ) ^ k) (k : ℝ) :=
      b2_round_trip_pow_two (by omega)
    rcases eq_or_lt_of_le hlow with hNeq | hNgt
    · refine ⟨(k : ℝ), ?_, ?_⟩
      · have hpos : 0 < 1 / (N - 1) := one_div_pos.mpr (by linarith)
        rw [← hNeq] at hinv hpos ⊢
        rw [hinv, sub_self, zero_div, add_zero]
        linarith
      · rwa [← hNeq]
    · let n : ℕ := 2 ^ (k - 1)
      have hn : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
      have hk1 : 1 ≤ k := by omega
      have h2n : 2 * (n : ℝ) = (2 : ℝ) ^ k := by
        dsimp [n]
        push_cast
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ (k + 1) := by
        calc 4 * (n : ℝ) = 2 * (2 * (n : ℝ)) := by ring
          _ = 2 * (2 : ℝ) ^ k := by rw [h2n]
          _ = (2 : ℝ) ^ (k + 1) := by rw [← pow_succ']
      have ha4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk2 : (2 : ℕ) ^ 2 ≤ 2 ^ k)
      have ha_sub2 : (0 : ℝ) < (2 : ℝ) ^ k - 2 := by linarith
      have ha_sub1 : (0 : ℝ) < (2 : ℝ) ^ k - 1 := by linarith
      have ha_pos : (0 : ℝ) < (2 : ℝ) ^ k := by linarith
      have hN1_pos : (0 : ℝ) < N - 1 := by linarith
      rcases le_or_gt N ((2 : ℝ) ^ k + 2) with hle2 | hgt2
      · let c : ℝ := (k : ℝ) + (N - (2 : ℝ) ^ k) / (2 * ((2 : ℝ) ^ k - 1))
        refine ⟨c, ?_, ?_⟩
        · have hdiff1 :
              invPotential 2 N - c =
                (N - (2 : ℝ) ^ k) * ((2 : ℝ) ^ k - 2) /
                  (2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ k) := by
            dsimp [c]
            rw [hinv]
            field_simp [ha_pos.ne', ha_sub1.ne']
            ring
          have hden_lt :
              2 * ((2 : ℝ) ^ k - 2) * ((2 : ℝ) ^ k + 1) <
                2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ k := by
            nlinarith
          have hstep1 :
              (N - (2 : ℝ) ^ k) * ((2 : ℝ) ^ k - 2) /
                  (2 * ((2 : ℝ) ^ k - 1) * (2 : ℝ) ^ k) <
                (N - (2 : ℝ) ^ k) * ((2 : ℝ) ^ k - 2) /
                  (2 * ((2 : ℝ) ^ k - 2) * ((2 : ℝ) ^ k + 1)) := by
            exact div_lt_div_of_pos_left (mul_pos (by linarith) ha_sub2) (by positivity) hden_lt
          have hcancel :
              (N - (2 : ℝ) ^ k) * ((2 : ℝ) ^ k - 2) /
                  (2 * ((2 : ℝ) ^ k - 2) * ((2 : ℝ) ^ k + 1)) =
                (N - (2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k + 2) := by
            field_simp [ha_sub2.ne']
          have hquad : (N - (2 : ℝ) ^ k) * (N - 1) ≤ 2 * (2 : ℝ) ^ k + 2 := by
            have hid :
                2 * (2 : ℝ) ^ k + 2 - (N - (2 : ℝ) ^ k) * (N - 1) =
                  (N + 1) * ((2 : ℝ) ^ k + 2 - N) := by
              ring
            nlinarith
          have hstep2 : (N - (2 : ℝ) ^ k) / (2 * (2 : ℝ) ^ k + 2) ≤ 1 / (N - 1) := by
            rw [div_le_div_iff₀ (by positivity) hN1_pos]
            linarith
          linarith [hdiff1, hstep1, hcancel, hstep2]
        · have hstep := b2_frac_step_round_trip_le hn (N := N) (by linarith) (by linarith)
            (h2n ▸ hrt_k)
          have hceq :
              (k : ℝ) + (N - 2 * (n : ℝ)) / (4 * (n : ℝ) - 2) = c := by
            dsimp [c]
            rw [show 4 * (n : ℝ) - 2 = 2 * ((2 : ℝ) ^ k - 1) by linarith, h2n]
          rwa [hceq] at hstep
      · let c : ℝ := (k : ℝ) + (N - 1 - (2 : ℝ) ^ k) / ((2 : ℝ) ^ k - 1)
        refine ⟨c, ?_, ?_⟩
        · have hdiff2 :
              invPotential 2 N - c =
                ((2 : ℝ) ^ (k + 1) - N) / ((2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1)) := by
            dsimp [c]
            rw [hinv, pow_succ']
            field_simp [ha_pos.ne', ha_sub1.ne']
            ring
          have hquad :
              ((2 : ℝ) ^ (k + 1) - N) * (N - 1) < (2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1) := by
            have hid :
                (2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1) - ((2 : ℝ) ^ (k + 1) - N) * (N - 1) =
                  (N - (2 : ℝ) ^ k) * (N - (2 : ℝ) ^ k - 1) := by
              rw [pow_succ']
              ring
            have hpos_prod : 0 < (N - (2 : ℝ) ^ k) * (N - (2 : ℝ) ^ k - 1) :=
              mul_pos (by linarith) (by linarith)
            linarith
          have hstep :
              ((2 : ℝ) ^ (k + 1) - N) / ((2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1)) <
                1 / (N - 1) := by
            rw [div_lt_div_iff₀ (mul_pos ha_pos ha_sub1) hN1_pos]
            linarith
          linarith [hdiff2, hstep]
        · have hstep := b2_frac_step_round_trip_ge hn (N := N) (by linarith) (by linarith)
            (h2n ▸ hrt_k)
          have hceq :
              (k : ℝ) + (N - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1) = c := by
            dsimp [c]
            rw [h2n]
          rwa [hceq] at hstep

/-- Theorem 3.5, exactness on $[2, 4]$: for $2 \le N \le 4$ and $B = 2$, the camel can penetrate
exactly $p_2^{-1}(N) = N/2$ miles into the desert with return. -/
theorem round_trip_b2_exact_le4 {N : ℝ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4) :
    CanRoundTrip 2 N (invPotential 2 N) ∧
    ∀ c, CanRoundTrip 2 N c → c ≤ invPotential 2 N := by
  refine ⟨?_, fun _ hc ↦ round_trip_b2_upper_bound hN2 hc⟩
  rw [invPotential_two_le4 hN2 hN4]
  exact b2_round_trip_le4 hN2 hN4

/-- Theorem 3.5, exactness at powers of two: for $k \ge 1$ and $B = 2$, with $2^k$ bananas the
camel can penetrate exactly $p_2^{-1}(2^k) = k$ miles into the desert with return. -/
theorem round_trip_b2_exact_pow_two {k : ℕ} (hk : 1 ≤ k) :
    CanRoundTrip 2 ((2 : ℝ) ^ k) (invPotential 2 ((2 : ℝ) ^ k)) ∧
    ∀ c, CanRoundTrip 2 ((2 : ℝ) ^ k) c → c ≤ invPotential 2 ((2 : ℝ) ^ k) := by
  have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk : (2 : ℕ) ^ 1 ≤ 2 ^ k)
  refine ⟨?_, fun _ hc ↦ round_trip_b2_upper_bound h2pow hc⟩
  rw [invPotential_two_pow_two k]
  exact b2_round_trip_pow_two hk

/-- Theorem 3.5, non-attainability on $(4, 8)$: for $4 < N < 8$ and $B = 2$, the upper bound
$p_2^{-1}(N)$ cannot be attained in a round trip. -/
theorem round_trip_b2_not_attained_4_to_8 {N : ℝ} (hN4 : 4 < N) (hN8 : N < 8) :
    ¬ CanRoundTrip 2 N (invPotential 2 N) := by
  intro hc
  have hinv := invPotential_two_4_to_8 hN4.le hN8.le
  rcases le_or_gt N 6 with hN6 | hN6
  · have hub := round_trip_b2_jeep_upper_bound_le6 hN4.le hN6 hc
    linarith
  · have hub := round_trip_b2_jeep_upper_bound_ge6 hN6.le hN8.le hc
    linarith

/-- Theorem 3.5, exactness on $[4, 6]$: for $4 \le N \le 6$ and $B = 2$, the camel can penetrate
exactly $(N - 4)/6 + 2$ miles into the desert with return. -/
theorem round_trip_b2_exact_4_to_6 {N : ℝ} (hN4 : 4 ≤ N) (hN6 : N ≤ 6) :
    CanRoundTrip 2 N ((N - 4) / 6 + 2) ∧
    ∀ c, CanRoundTrip 2 N c → c ≤ (N - 4) / 6 + 2 := by
  refine ⟨?_, fun _ hc ↦ round_trip_b2_jeep_upper_bound_le6 hN4 hN6 hc⟩
  have h4 : CanRoundTrip 2 (2 * ((2 : ℕ) : ℝ)) 2 := by
    rw [show 2 * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num]
    exact_mod_cast b2_round_trip_pow_two (k := 2) (by norm_num)
  have hstep := b2_frac_step_round_trip_le (n := 2) (by norm_num) (N := N)
    (by norm_num; exact hN4) (by norm_num; exact hN6) h4
  have hceq : (2 : ℝ) + (N - 2 * ((2 : ℕ) : ℝ)) / (4 * ((2 : ℕ) : ℝ) - 2) =
      (N - 4) / 6 + 2 := by
    norm_num; ring
  rwa [hceq] at hstep

/-- Theorem 3.5, exactness on $[6, 8]$: for $6 \le N \le 8$ and $B = 2$, the camel can penetrate
exactly $(N - 5)/3 + 2$ miles into the desert with return. -/
theorem round_trip_b2_exact_6_to_8 {N : ℝ} (hN6 : 6 ≤ N) (hN8 : N ≤ 8) :
    CanRoundTrip 2 N ((N - 5) / 3 + 2) ∧
    ∀ c, CanRoundTrip 2 N c → c ≤ (N - 5) / 3 + 2 := by
  refine ⟨?_, fun _ hc ↦ round_trip_b2_jeep_upper_bound_ge6 hN6 hN8 hc⟩
  have h4 : CanRoundTrip 2 (2 * ((2 : ℕ) : ℝ)) 2 := by
    rw [show 2 * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num]
    exact_mod_cast b2_round_trip_pow_two (k := 2) (by norm_num)
  have hstep := b2_frac_step_round_trip_ge (n := 2) (by norm_num) (N := N)
    (by norm_num; linarith) (by norm_num; exact hN8) h4
  have hceq : (2 : ℝ) + (N - 1 - 2 * ((2 : ℕ) : ℝ)) / (2 * ((2 : ℕ) : ℝ) - 1) =
      (N - 5) / 3 + 2 := by
    norm_num; ring
  rwa [hceq] at hstep

end Papers.arxiv_2404_02828
