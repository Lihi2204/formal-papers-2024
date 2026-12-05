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

public import Papers.arxiv_2404_02828.LowerBoundsB2Core

/-!
# Section 3: Uncounted-Final-Fuel Round-Trip Characterization for `B = 2` (Theorem 3.6)

This module formalizes Theorem 3.6 of Michiel de Bondt,
*"A camel with a less strict diet"*, `arXiv:2404.02828v1`, Section 3:

* `round_trip_b2_uncounted_upper_bound`: In the round-trip variant with back capacity $B = 2$
  and $N \ge 2$ bananas, even if final fuel remaining in the camel's stomach at position $0$ is
  not counted as used fuel (`CanRoundTripUncounted 2 N c`), the camel cannot penetrate farther
  than $p_2^{-1}(N)$ miles into the desert.
* `round_trip_b2_uncounted_attained`: For every $N \ge 2$, penetration depth $p_2^{-1}(N)$ is
  attained under `CanRoundTripUncounted 2 N (invPotential 2 N)`.
-/

public section

namespace Papers.arxiv_2404_02828

/-! ### Potential and Abel-summation helpers for `B = 2` -/

private lemma invPotential_two_add_one {y : ℝ} (hy : 0 < y) :
    invPotential 2 (2 * y) = 1 + invPotential 2 y := by
  have h1 := invPotential_pow_mul (B := 2) (by norm_num) hy 1
  rw [show (1 + 2 / (2 : ℝ)) ^ 1 * y = 2 * y by ring, Nat.cast_one] at h1
  exact h1

private lemma invPotential_two_le4 {N : ℝ} (hN2 : 2 ≤ N) (hN4 : N ≤ 4) :
    invPotential 2 N = N / 2 := by
  have hhalf_pos : (0 : ℝ) < N / 2 := by linarith
  conv_lhs => rw [show N = 2 * (N / 2) by ring, invPotential_two_add_one hhalf_pos]
  rw [invPotential_linear_base (B := 2) (by norm_num) (by linarith) (by norm_num; linarith)]
  ring

private lemma potential_two_of_mem_Icc01 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    potential 2 x = 1 + x := by
  rw [potential_of_mem_Icc (by norm_num) (by simpa using hx0 : ((0 : ℤ) : ℝ) ≤ x)
    (by simpa using hx1 : x ≤ ((0 : ℤ) : ℝ) + 1)]
  norm_num

private lemma allBananas_nonneg {B : ℕ} {s : CamelState} (hv : s.Valid B)
    {x : ℝ} (hx : x ∈ s.allBananas.support) : 0 ≤ x := by
  rw [CamelState.allBananas_def] at hx
  rcases Finset.mem_union.mp (Finsupp.support_add hx) with h1 | h2
  · exact (Finset.mem_singleton.mp (Finsupp.support_single_subset h1)) ▸ hv.1
  · exact hv.2.2.2.2 x h2

private lemma allBananas_sum_eq_totalBananas (s : CamelState) :
    s.allBananas.sum (fun _ k ↦ k) = s.totalBananas := by
  rw [CamelState.allBananas_def, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl, CamelState.totalBananas_def, CamelState.totalStocks_def]

private lemma sum_potential_min_zero {B : ℕ} {s : CamelState} (hv : s.Valid B) :
    (s.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x 0)) = (s.totalBananas : ℝ) := by
  have hsum : (s.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x 0)) =
      s.allBananas.sum fun _ k ↦ (k : ℝ) := by
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [min_eq_right (allBananas_nonneg hv hx), potential_zero, mul_one]
  rw [hsum, ← Nat.cast_finsupp_sum, allBananas_sum_eq_totalBananas]

private lemma sum_Icc_telescope_b2 (f : ℕ → ℝ) (k : ℕ) :
    ∀ (j : ℕ), ∑ i ∈ Finset.Icc j (j + k),
      (if i = j + k then f (j + k) else f i - f (i + 1)) = f j := by
  induction k with
  | zero => intro j; simp
  | succ k ih =>
    intro j
    have hsp : Finset.Icc j (j + (k + 1)) = insert j (Finset.Icc (j + 1) (j + (k + 1))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hne : j ≠ j + (k + 1) := by omega
    have hrest :
        ∑ i ∈ Finset.Icc (j + 1) (j + (k + 1)),
          (if i = j + (k + 1) then f (j + (k + 1)) else f i - f (i + 1)) =
        ∑ i ∈ Finset.Icc (j + 1) ((j + 1) + k),
          (if i = (j + 1) + k then f ((j + 1) + k) else f i - f (i + 1)) := by
      rw [show Finset.Icc (j + 1) (j + (k + 1)) = Finset.Icc (j + 1) ((j + 1) + k) by
        congr 1; omega]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [show j + (k + 1) = (j + 1) + k by omega]
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), hrest, ih (j + 1)]
    ring

private lemma abel_sum_Icc_b2 (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, (if i = m then f m else f i - f (i + 1)) * (i : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, f j := by
  let w : ℕ → ℝ := fun i ↦ if i = m then f m else f i - f (i + 1)
  have hL :
      ∑ i ∈ Finset.Icc 1 m, w i * (i : ℝ) =
      ∑ i ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, (if j ≤ i then w i else 0) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hfilt : (Finset.Icc 1 m).filter (fun j ↦ j ≤ i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_comm]
  have hR :
      ∑ j ∈ Finset.Icc 1 m, ∑ i ∈ Finset.Icc 1 m, (if j ≤ i then w i else 0) =
      ∑ j ∈ Finset.Icc 1 m, f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨h1j, hjm⟩
    have hfilt : (Finset.Icc 1 m).filter (fun i ↦ j ≤ i) = Finset.Icc j m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [← Finset.sum_filter, hfilt]
    have heq := sum_Icc_telescope_b2 f (m - j) j
    rwa [show j + (m - j) = m by omega] at heq
  rw [hL, Finset.sum_comm, hR]

private lemma uncounted_sz_level_sum {sz s : CamelState} (hv_sz : sz.Valid 2)
    (hs_pos : s.pos = 0) (t_zs : CamelTrace 2 sz s) (hsz1 : sz.stomach = 1) :
    potential 2 sz.pos ≤
      (sz.allBananas.sum fun x k ↦
        (k : ℝ) * potential 2 (min x (max 0 (sz.pos - 1)))) +
        (2 - s.stomach) := by
  have hB_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hfuel_rem : s.stomach + sz.pos ≤ 1 + (sz.totalBananas : ℝ) := by
    have hf := t_zs.totalFuel_eq
    simp only [CamelState.totalFuel_def, hsz1] at hf
    have hwd := t_zs.end_sub_start_le_walkDist
    rw [hs_pos, zero_sub, abs_neg] at hwd
    have hpos_le : sz.pos ≤ t_zs.walkDist := le_trans (le_abs_self _) hwd
    linarith [show (0 : ℝ) ≤ (s.totalBananas : ℝ) from Nat.cast_nonneg _]
  by_cases hsz_le1 : sz.pos ≤ 1
  · rw [max_eq_left (by linarith : sz.pos - 1 ≤ 0), sum_potential_min_zero hv_sz,
      potential_two_of_mem_Icc01 hv_sz.1 hsz_le1]
    linarith
  · push Not at hsz_le1
    rw [max_eq_right (by linarith : 0 ≤ sz.pos - 1)]
    let m : ℕ := ⌈sz.pos - 1⌉₊
    have hm_pos : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
    have hm_lt : (m : ℝ) < sz.pos := by
      linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ sz.pos - 1)]
    have hm_ge : sz.pos - 1 ≤ (m : ℝ) := Nat.le_ceil (sz.pos - 1)
    let g : ℕ → ℝ := fun i ↦ potential 2 (max 0 (sz.pos - (i : ℝ)))
    let w' : ℕ → ℝ := fun i ↦ if i = m + 1 then g (m + 1) else g i - g (i + 1)
    have hg_m1 : g (m + 1) = 1 := by
      have hnonpos : sz.pos - ((m + 1 : ℕ) : ℝ) ≤ 0 := by push_cast; linarith
      simp only [g, max_eq_left hnonpos, potential_zero]
    have hw'_m1 : w' (m + 1) = 1 := by simp [w', hg_m1]
    have hw'_nonneg : ∀ i : ℕ, 0 ≤ w' i := fun i ↦ by
      simp only [w']
      split_ifs
      · exact potential_nonneg hB_pos _
      · exact sub_nonneg.mpr (potential_mono hB_pos
          (max_le (le_max_left _ _) (le_trans (by push_cast; linarith) (le_max_right _ _))))
    have hcnt_m : ∀ i ∈ Finset.Icc 1 m,
        (i : ℝ) ≤ sz.allBananas.sum
          (fun x k ↦ if max 0 (sz.pos - (i : ℝ)) ≤ x then (k : ℝ) else 0) := by
      intro i hi
      have hi_lt : (i : ℝ) < sz.pos :=
        lt_of_le_of_lt (Nat.cast_le.mpr (Finset.mem_Icc.mp hi).2) hm_lt
      have hc := countGe_bound_of_reach_zero hs_pos i t_zs hv_sz (by linarith)
        (by rw [hsz1, sub_self, max_self, add_zero]; exact hi_lt)
      rw [hsz1, sub_self, max_self, sub_zero] at hc
      have hcR : (i : ℝ) ≤ (countGe (sz.pos - (i : ℝ)) sz.allBananas : ℝ) := Nat.cast_le.mpr hc
      rw [max_eq_right (sub_nonneg.mpr (le_of_lt hi_lt))]
      simpa [countGe_def] using hcR
    have hcnt_top :
        sz.allBananas.sum
          (fun x k ↦ if max 0 (sz.pos - ((m + 1 : ℕ) : ℝ)) ≤ x then (k : ℝ) else 0) =
        (sz.totalBananas : ℝ) := by
      rw [max_eq_left (by push_cast; linarith : sz.pos - ((m + 1 : ℕ) : ℝ) ≤ 0)]
      have hsum : (sz.allBananas.sum fun x k ↦ if 0 ≤ x then (k : ℝ) else 0) =
          sz.allBananas.sum fun _ k ↦ (k : ℝ) := by
        simp only [Finsupp.sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (allBananas_nonneg hv_sz hx))
      rw [hsum, ← Nat.cast_finsupp_sum, allBananas_sum_eq_totalBananas]
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnm : m + 1 ∉ Finset.Icc 1 m := by simp
    have habel_lhs :
        ∑ i ∈ Finset.Icc 1 m, w' i * (i : ℝ) = (∑ j ∈ Finset.Icc 1 m, g j) - (m : ℝ) := by
      have hfull : ∑ i ∈ Finset.Icc 1 (m + 1), w' i * (i : ℝ) = ∑ j ∈ Finset.Icc 1 (m + 1), g j :=
        abel_sum_Icc_b2 g (m + 1)
      rw [hsp, Finset.sum_insert hnm, Finset.sum_insert hnm, hw'_m1, hg_m1] at hfull
      push_cast at hfull
      linarith
    have hweighted :
        (∑ j ∈ Finset.Icc 1 m, g j) + (sz.totalBananas : ℝ) - (m : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 (m + 1), w' i *
          (sz.allBananas.sum fun x k ↦
            if max 0 (sz.pos - (i : ℝ)) ≤ x then (k : ℝ) else 0) := by
      have hsum_m :
          ∑ i ∈ Finset.Icc 1 m, w' i * (i : ℝ) ≤
          ∑ i ∈ Finset.Icc 1 m, w' i *
            (sz.allBananas.sum fun x k ↦
              if max 0 (sz.pos - (i : ℝ)) ≤ x then (k : ℝ) else 0) :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hcnt_m i hi) (hw'_nonneg i)
      rw [hsp, Finset.sum_insert hnm, hcnt_top, hw'_m1, one_mul]
      linarith
    have habel_rhs :
        ∑ i ∈ Finset.Icc 1 (m + 1), w' i *
          (sz.allBananas.sum fun x k ↦
            if max 0 (sz.pos - (i : ℝ)) ≤ x then (k : ℝ) else 0) ≤
        sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x (sz.pos - 1)) := by
      simp_rw [Finsupp.sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hx0 : 0 ≤ x := allBananas_nonneg hv_sz hx
      have hfactor :
          ∑ i ∈ Finset.Icc 1 (m + 1),
            w' i * (if max 0 (sz.pos - (i : ℝ)) ≤ x then (sz.allBananas x : ℝ) else 0) =
          (sz.allBananas x : ℝ) *
            ∑ i ∈ Finset.Icc 1 (m + 1), (if max 0 (sz.pos - (i : ℝ)) ≤ x then w' i else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [hfactor]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      let Sx : Finset ℕ :=
        (Finset.Icc 1 (m + 1)).filter fun i ↦ max 0 (sz.pos - (i : ℝ)) ≤ x
      have hSx_ne : Sx.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩,
          by rwa [max_eq_left (by push_cast; linarith : sz.pos - ((m + 1 : ℕ) : ℝ) ≤ 0)]⟩⟩
      let j := Sx.min' hSx_ne
      have hj_mem := Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)
      rcases Finset.mem_Icc.mp hj_mem.1 with ⟨hj1, hjm⟩
      have hfilt :
          ∑ i ∈ Finset.Icc 1 (m + 1),
            (if max 0 (sz.pos - (i : ℝ)) ≤ x then w' i else 0) =
          ∑ i ∈ Finset.Icc j (m + 1), w' i := by
        rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨fun ⟨⟨_, him⟩, hle⟩ ↦ ⟨Finset.min'_le Sx i
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, him⟩, hle⟩), him⟩,
          fun ⟨hji, him⟩ ↦ ⟨⟨le_trans hj1 hji, him⟩, ?_⟩⟩
        have hjiR : (j : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji
        exact le_trans (max_le (le_max_left _ _)
          (le_trans (by linarith) (le_max_right _ _))) hj_mem.2
      have hsum_j : ∑ i ∈ Finset.Icc j (m + 1), w' i = g j := by
        have heq := sum_Icc_telescope_b2 g ((m + 1) - j) j
        rwa [show j + ((m + 1) - j) = m + 1 by omega] at heq
      rw [hfilt, hsum_j]
      apply potential_mono hB_pos
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1
      exact le_min hj_mem.2 (max_le (by linarith) (by linarith))
    have hstep : ∀ (d : ℕ), 1 ≤ d → d ≤ m →
        potential 2 sz.pos = (∑ j ∈ Finset.Icc 1 d, g j) + potential 2 (sz.pos - (d : ℝ)) := by
      intro d hd hdm
      induction d, hd using Nat.le_induction with
      | base =>
        have hg1 : g 1 = potential 2 (sz.pos - 1) := by
          simp only [g, Nat.cast_one, max_eq_right (by linarith : 0 ≤ sz.pos - 1)]
        have hadd1 := potential_add_one hB_pos (sz.pos - 1)
        rw [show (sz.pos - 1) + 1 = sz.pos by ring, show (1 + 2 / (2 : ℝ)) = 2 by norm_num]
          at hadd1
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, hg1]
        linarith
      | succ d hd ihd =>
        have hsp_d : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
          ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hd1_lt : ((d + 1 : ℕ) : ℝ) < sz.pos :=
          lt_of_le_of_lt (Nat.cast_le.mpr hdm) hm_lt
        have hg_d1 : g (d + 1) = potential 2 (sz.pos - ((d + 1 : ℕ) : ℝ)) := by
          simp only [g, max_eq_right (by linarith : 0 ≤ sz.pos - ((d + 1 : ℕ) : ℝ))]
        have hadd1 := potential_add_one hB_pos (sz.pos - ((d + 1 : ℕ) : ℝ))
        rw [show (sz.pos - ((d + 1 : ℕ) : ℝ)) + 1 = sz.pos - (d : ℝ) by push_cast; ring,
          show (1 + 2 / (2 : ℝ)) = 2 by norm_num] at hadd1
        rw [hsp_d, Finset.sum_insert (by simp), ihd (by omega), hg_d1]
        linarith
    have hpot_m := hstep m hm_pos le_rfl
    have hpot_rem : potential 2 (sz.pos - (m : ℝ)) = 1 + (sz.pos - (m : ℝ)) :=
      potential_two_of_mem_Icc01 (by linarith) (by linarith)
    linarith

/-! ### Theorem 3.6 Part 1: Uncounted-fuel round-trip upper bound for `B = 2` -/

/-- Theorem 3.6 (upper bound, `main.tex` lines 443–467): in the
round-trip variant with back capacity $B = 2$ and $N \ge 2$ bananas, even if the final fuel
remaining in the camel's stomach at position $0$ is not counted as used fuel, the camel cannot
penetrate farther than $p_2^{-1}(N)$ miles into the desert. -/
theorem round_trip_b2_uncounted_upper_bound {N c : ℝ} (hN : 2 ≤ N)
    (hc : CanRoundTripUncounted 2 N c) : c ≤ invPotential 2 N := by
  have hB : (0 : ℕ) < 2 := by decide
  have hB_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  rcases hc with ⟨N_init, s, t, hN_init, hs_pos, hN_sub, hc_le⟩
  have hv0 : (initialState N_init).Valid 2 := initialState_valid 2 hN_init
  have hv_s : s.Valid 2 := t.valid hv0
  have h2T_le : 2 * t.maxPos ≤ N_init - s.stomach - (s.totalBananas : ℝ) := by
    rcases t.exists_split_maxPos with ⟨sc, t_out, t_ret, hsc, _⟩
    have h1 := t_out.end_sub_start_le_walkDist
    have h2 := t_ret.end_sub_start_le_walkDist
    rw [hsc, initialState_pos, sub_zero] at h1
    rw [hs_pos, hsc, zero_sub, abs_neg] at h2
    have hfuel := t.totalFuel_eq
    rw [initialState_totalFuel, CamelState.totalFuel_def] at hfuel
    linarith [le_abs_self t.maxPos]
  by_cases hN4 : N ≤ 4
  · rw [invPotential_two_le4 hN hN4]
    linarith [show (0 : ℝ) ≤ (s.totalBananas : ℝ) from Nat.cast_nonneg _]
  · push Not at hN4
    have hM_ge : (2 : ℝ) ≤ invPotential 2 N := by
      have h2_eq : (2 : ℝ) = invPotential 2 4 := by
        have h := invPotential_pow hB_pos 2
        rw [show (1 + 2 / (2 : ℝ)) ^ 2 = (4 : ℝ) by norm_num, Nat.cast_ofNat] at h
        exact h.symm
      linarith [invPotential_mono (y₁ := 4) (y₂ := N) hB_pos (by norm_num) (by linarith)]
    by_cases hshort : t.maxPos ≤ 2
    · exact le_trans hc_le (le_trans hshort hM_ge)
    push Not at hshort
    let T : ℝ := t.maxPos
    have hN_init_gt4 : 4 < N_init := by
      linarith [hv_s.2.1, show (0 : ℝ) ≤ (s.totalBananas : ℝ) from Nat.cast_nonneg _]
    rcases exists_split_maxPos_ret t with ⟨sc, t_out, t_ret, hsc, _, hret_max⟩
    have hv_sc : sc.Valid 2 := t_out.valid hv0
    have hsc_pos : sc.pos = T := hsc
    rcases exists_return_checkpoint_near_half hB hv_sc t_ret hs_pos
        (by norm_num; linarith) (by linarith) with
      ⟨sz, t_cz, t_zs, hsz1, hsz_ge, hsz_le, hcz_ge, hcz_sum⟩
    norm_num at hsz_ge hsz_le
    let d₀ : ℝ :=
      if t_cz.walkDist + (T - sz.pos) < (2 : ℝ) then (T - sz.pos) + 1
      else min ((T - sz.pos) + 1) ((2 : ℝ) + 1 - (T - sz.pos))
    have hd0_ge1 : 1 ≤ d₀ := by
      simp only [d₀]; split_ifs <;> [linarith; exact le_min (by linarith) (by linarith)]
    have hcz_ge_dist : T - sz.pos ≤ t_cz.walkDist := by
      have h1 := t_cz.end_sub_start_le_walkDist
      rw [hsc_pos] at h1
      exact le_trans (by rw [abs_sub_comm]; exact le_abs_self _) h1
    have hd0_lt_T : d₀ < T := by
      simp only [d₀]
      split_ifs with hlt
      · linarith
      · linarith [min_le_left ((T - sz.pos) + 1) ((2 : ℝ) + 1 - (T - sz.pos)),
          min_le_right ((T - sz.pos) + 1) ((2 : ℝ) + 1 - (T - sz.pos))]
    have hTout_wd : T ≤ t_out.walkDist := by
      have h1 := t_out.end_sub_start_le_walkDist
      rw [hsc_pos, initialState_pos, sub_zero] at h1
      exact le_trans (le_abs_self _) h1
    have hst0 : (initialState N_init).stomach ≤ 1 := by
      simp only [initialState_stomach]; linarith [Nat.lt_floor_add_one N_init]
    rcases exists_unit_stomach_window_of_walkDist hv0 t_out hst0 hd0_ge1
        (le_trans (le_of_lt hd0_lt_T) hTout_wd) with
      ⟨sx, t_0x, t_xc, hsx1, hxc_gt, hxc_le⟩
    have hv_sx : sx.Valid 2 := t_0x.valid hv0
    have hv_sz : sz.Valid 2 := (t_xc.append t_cz).valid hv_sx
    let t_xz : CamelTrace 2 sx sz := t_xc.append t_cz
    have hxz_wd : t_xz.walkDist = t_xc.walkDist + t_cz.walkDist :=
      CamelTrace.walkDist_append _ _
    have hxz_fuel := t_xz.totalFuel_eq
    simp only [CamelState.totalFuel_def, hsx1, hsz1] at hxz_fuel
    have hwd_eq_eaten : t_xz.walkDist = (t_xz.eatenCount : ℝ) := by
      have hban : (sz.totalBananas : ℝ) + (t_xz.eatenCount : ℝ) = (sx.totalBananas : ℝ) := by
        exact_mod_cast t_xz.totalBananas_sub_eatenCount
      linarith
    have hk_ge_2 : 2 ≤ t_xz.eatenCount := by
      have hk_gt : (1 : ℝ) < (t_xz.eatenCount : ℝ) := by
        simp only [d₀] at hxc_gt
        split_ifs at hxc_gt
        · linarith
        · rcases min_cases ((T - sz.pos) + 1) ((2 : ℝ) + 1 - (T - sz.pos)) with
            ⟨hm, _⟩ | ⟨hm, _⟩ <;> [rw [hm] at hxc_gt; rw [hm] at hxc_gt] <;> linarith
      exact Nat.succ_le_of_lt (Nat.cast_lt.mp (by push_cast; exact hk_gt))
    have hd0_le_1 : d₀ ≤ (T - sz.pos) + 1 := by
      simp only [d₀]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
    have hd0_le_B1 : d₀ ≤ (2 : ℝ) + 1 - (T - sz.pos) := by
      simp only [d₀]; split_ifs <;> [linarith; exact min_le_right _ _]
    have htrace_ge : TraceAll (fun q ↦ sz.pos - 1 ≤ q.pos) t_xz :=
      TraceAll.append (t_xc.traceAll_of_end_walkDist_le (by rw [hsc_pos]; linarith)) hcz_ge
    have htrace_sum : TraceAll (fun q ↦ (T - q.pos) + (T - sz.pos) ≤ (2 : ℝ) + 1) t_xz := by
      refine TraceAll.append (t_xc.traceAll_of_splits fun q ta tb _ ↦ ?_)
        (TraceAll.mono (fun q hq ↦ by rw [hsc_pos] at hq; norm_num at hq; linarith) hcz_sum)
      have h1 := tb.end_sub_start_le_walkDist
      rw [hsc_pos] at h1
      linarith [le_trans (le_abs_self (T - q.pos)) h1, ta.walkDist_nonneg]
    rcases t_xz.allBananas_mapDomain_of_traceAll (sz.pos - 1) htrace_ge with
      ⟨e0, he0_le, he0_sum, he0_sup, hmap_xz⟩
    have he0_ne : e0.support.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
      subst hemp; simp at he0_sum; omega
    let y : ℝ := e0.support.min' he0_ne
    rcases he0_sup y (Finset.min'_mem e0.support he0_ne) with ⟨sy, t_x1, hsy, hpfx_x1⟩
    have hy_nonneg : 0 ≤ y := hsy ▸ (t_x1.valid hv_sx).1
    have hy_ge_sz1 : sz.pos - 1 ≤ y := hsy ▸ htrace_ge.of_isTracePrefix hpfx_x1
    have hy_sum_le : (T - y) + (T - sz.pos) ≤ 3 := by
      have h := hsy ▸ htrace_sum.of_isTracePrefix hpfx_x1; linarith
    have hsx_ge_sz1 : sz.pos - 1 ≤ sx.pos := htrace_ge.start
    have hsx_sum_le : (T - sx.pos) + (T - sz.pos) ≤ 3 := by linarith [htrace_sum.start]
    let u : ℝ := min sx.pos (min y sz.pos)
    have hu_nonneg : 0 ≤ u := le_min hv_sx.1 (le_min hy_nonneg hv_sz.1)
    have hu_le_x : u ≤ sx.pos := min_le_left _ _
    have hu_le_y : u ≤ y := le_trans (min_le_right _ _) (min_le_left _ _)
    have hsz_sub_u : sz.pos - 1 ≤ u := le_min hsx_ge_sz1 (le_min hy_ge_sz1 (by linarith))
    have htr_sx : CamelTrace 2 (initialState N_init) (truncateState u sx) :=
      truncateState_initialState hu_nonneg ▸ truncateTrace hu_nonneg hv0 t_0x
    have hpot_u_upper := statePotential_le_at_unit_stomach hB (by linarith) htr_sx hsx1
    rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] at hpot_u_upper
    have hsub_sx : sx.allBananas = e0 + (sx.allBananas - e0) :=
      (add_tsub_cancel_of_le he0_le).symm
    have he1_sum :
        (t_xz.eatenCount : ℝ) * potential 2 u ≤
        e0.sum fun x k ↦ (k : ℝ) * potential 2 (min x u) := by
      have h1 :
          e0.sum (fun _ k ↦ (k : ℝ) * potential 2 u) ≤
          e0.sum (fun x k ↦ (k : ℝ) * potential 2 (min x u)) :=
        Finsupp.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left
          (potential_mono hB_pos (le_min (le_trans hu_le_y (Finset.min'_le _ _ hx)) le_rfl))
          (Nat.cast_nonneg _)
      rwa [← Finsupp.sum_mul, ← Nat.cast_finsupp_sum, he0_sum] at h1
    have hrem_ge :
        (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x (max 0 (sz.pos - 1)))) ≤
        (sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 2 (min x u) := by
      by_cases hsz_le1 : sz.pos ≤ 1
      · rw [max_eq_left (by linarith : sz.pos - 1 ≤ 0), sum_potential_min_zero hv_sz]
        have hrem_cnt : (sx.allBananas - e0).sum (fun _ k ↦ k) = sz.totalBananas := by
          have h1 := congrArg (Finsupp.sum · (fun _ k ↦ k)) hsub_sx
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            allBananas_sum_eq_totalBananas, he0_sum] at h1
          have := t_xz.totalBananas_sub_eatenCount; omega
        have hge1 : (sx.allBananas - e0).sum (fun _ k ↦ (k : ℝ)) ≤
            (sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 2 (min x u) := by
          simp only [Finsupp.sum]
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hpot1 : 1 ≤ potential 2 (min x u) := by
            rw [← potential_zero 2]
            exact potential_mono hB_pos
              (le_min (allBananas_nonneg hv_sx (Finsupp.support_tsub hx)) hu_nonneg)
          calc ((sx.allBananas - e0) x : ℝ)
              = ((sx.allBananas - e0) x : ℝ) * 1 := (mul_one _).symm
            _ ≤ ((sx.allBananas - e0) x : ℝ) * potential 2 (min x u) :=
                mul_le_mul_of_nonneg_left hpot1 (Nat.cast_nonneg _)
        rwa [← Nat.cast_finsupp_sum, hrem_cnt] at hge1
      · push Not at hsz_le1
        rw [max_eq_right (by linarith : 0 ≤ sz.pos - 1)]
        have hrem_map :
            (sx.allBananas - e0).mapDomain (fun v ↦ min v (sz.pos - 1)) =
            sz.allBananas.mapDomain (fun v ↦ min v (sz.pos - 1)) := by
          have h1 := hmap_xz
          conv_lhs at h1 => rw [Finsupp.mapDomain_add, add_comm]
          conv_rhs at h1 => rw [hsub_sx, Finsupp.mapDomain_add]
          exact (add_left_cancel h1).symm
        have hrem_sum :
            ((sx.allBananas - e0).sum fun x k ↦ (k : ℝ) * potential 2 (min x (sz.pos - 1))) =
            sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x (sz.pos - 1)) := by
          have h1 := congrArg
            (fun f : ℝ →₀ ℕ ↦ f.sum fun z k ↦ (k : ℝ) * potential 2 z) hrem_map
          rwa [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
            Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
            at h1
        rw [← hrem_sum]
        exact Finsupp.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (potential_mono hB_pos (min_le_min_left x hsz_sub_u))
            (Nat.cast_nonneg _)
    have htrunc_ge_both :
        ((t_xz.eatenCount : ℝ) - 1) * potential 2 u +
        (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x (max 0 (sz.pos - 1)))) ≤
        statePotential 2 (truncateState u sx) := by
      have hsplit_sx :
          (sz.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x (max 0 (sz.pos - 1)))) +
          (t_xz.eatenCount : ℝ) * potential 2 u ≤
          sx.allBananas.sum fun x k ↦ (k : ℝ) * potential 2 (min x u) := by
        conv_rhs => rw [hsub_sx]
        rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)]
        linarith
      rw [CamelState.statePotential_eq_allBananas, CamelState.allBananas_truncateState,
        Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
        truncateState_pos, min_eq_right hu_le_x]
      norm_num; linarith
    have hpot_sum : ((t_xz.eatenCount : ℝ) - 1) * potential 2 u + potential 2 sz.pos ≤ N := by
      linarith [uncounted_sz_level_sum hv_sz hs_pos t_zs hsz1]
    have h2_pot : (2 : ℝ) * potential 2 (T - 1) ≤ N := by
      rcases eq_or_lt_of_le hk_ge_2 with hk2_eq | hk2_gt
      · have hk_cast : (t_xz.eatenCount : ℝ) = 2 := by exact_mod_cast hk2_eq.symm
        have hif_lt : t_cz.walkDist + (T - sz.pos) < (2 : ℝ) := by
          by_contra hge
          push Not at hge
          have hd0_eq : d₀ = min ((T - sz.pos) + 1) ((2 : ℝ) + 1 - (T - sz.pos)) := by
            simp only [d₀, ite_eq_right_iff]; intro hlt; linarith
          rw [hd0_eq] at hxc_gt
          rcases min_cases ((T - sz.pos) + 1) ((2 : ℝ) + 1 - (T - sz.pos)) with
            ⟨hm, _⟩ | ⟨hm, _⟩ <;> [rw [hm] at hxc_gt; rw [hm] at hxc_gt] <;> linarith
        have htrace_2 : TraceAll (fun q ↦ (T - q.pos) + (T - sz.pos) ≤ 2) t_xz := by
          refine TraceAll.append (t_xc.traceAll_of_splits fun q ta tb _ ↦ ?_)
            (t_cz.traceAll_of_splits fun q ta tb _ ↦ ?_)
          · have h1 := tb.end_sub_start_le_walkDist; rw [hsc_pos] at h1
            linarith [le_trans (le_abs_self (T - q.pos)) h1, ta.walkDist_nonneg]
          · have h1 := ta.end_sub_start_le_walkDist; rw [hsc_pos] at h1
            have hTq : T - q.pos ≤ ta.walkDist :=
              le_trans (show T - q.pos ≤ |q.pos - T| by rw [abs_sub_comm]; exact le_abs_self _) h1
            linarith [tb.walkDist_nonneg]
        have hsx_2 : (T - sx.pos) + (T - sz.pos) ≤ 2 := htrace_2.start
        have hy_2 : (T - y) + (T - sz.pos) ≤ 2 := hsy ▸ htrace_2.of_isTracePrefix hpfx_x1
        have hu_2 : (T - u) + (T - sz.pos) ≤ 2 := by
          simp only [u, min_def]; split_ifs <;> linarith
        have h1 : T - 1 ≤ (u + sz.pos) / 2 := by linarith
        have hmono := potential_mono hB_pos h1
        have hjen := potential_jensen_two hB_pos u sz.pos
        rw [hk_cast] at hpot_sum
        linarith
      · have hk_ge3 : (3 : ℝ) ≤ (t_xz.eatenCount : ℝ) := by
          exact_mod_cast (show 3 ≤ t_xz.eatenCount by omega)
        have hsz_sum_le : (T - sz.pos) + (T - sz.pos) ≤ 3 := by linarith
        have hu_sum_le : (T - u) + (T - sz.pos) ≤ 3 := by
          simp only [u, min_def]; split_ifs <;> linarith
        have hadd1 := potential_add_one hB_pos u
        rw [show (1 + 2 / (2 : ℝ)) = 2 by norm_num] at hadd1
        have hpot_le_k :
            (2 : ℝ) * potential 2 u ≤ ((t_xz.eatenCount : ℝ) - 1) * potential 2 u :=
          mul_le_mul_of_nonneg_right (by linarith) (potential_nonneg hB_pos u)
        have h1 : T - 1 ≤ (u + 1 + sz.pos) / 2 := by linarith
        have hmono := potential_mono hB_pos h1
        have hjen := potential_jensen_two hB_pos (u + 1) sz.pos
        linarith
    have hpos_half : (0 : ℝ) < N / 2 := by linarith
    have hT1 : T - 1 ≤ invPotential 2 (N / 2) := by
      rw [le_invPotential_iff hB_pos _ hpos_half, le_div_iff₀ hB_pos]; linarith
    have hinvN : invPotential 2 N = 1 + invPotential 2 (N / 2) := by
      conv_lhs => rw [show N = 2 * (N / 2) by ring]
      exact invPotential_two_add_one hpos_half
    linarith

/-! ### Theorem 3.6 Part 2: Attainment of `p_2⁻¹(N)` with uncounted final stomach fuel -/

private lemma cast_trace_maxPos {B : ℕ} {a b s : CamelState} (h : a = b)
    (tr : CamelTrace B a s) : (h ▸ tr).maxPos = tr.maxPos := by
  subst h; rfl

private lemma b2_pow_round_trip_zero_stomach (m : ℕ) (hm : 1 ≤ m) :
    ∃ (s : CamelState) (t : CamelTrace 2 (initialState ((2 : ℝ) ^ m)) s),
      s.pos = 0 ∧ s.stomach = 0 ∧ (m : ℝ) ≤ t.maxPos := by
  induction m, hm using Nat.le_induction with
  | base =>
    let s₀ : CamelState := initialState ((2 : ℝ) ^ (1 : ℕ))
    have hs₀_st : s₀.stomach = 0 := by simp [s₀]
    have hs₀_0 : 1 ≤ s₀.stocks s₀.pos := by simp [s₀]
    let s₁ : CamelState :=
      { s₀ with stomach := s₀.stomach + 1, stocks := s₀.stocks - Finsupp.single s₀.pos 1 }
    have hs₁_0 : 1 ≤ s₁.stocks s₁.pos := by
      simp only [s₁, s₀, initialState_pos, initialState_stocks, pow_one,
        Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      norm_num
    let s₂ : CamelState :=
      { s₁ with back := s₁.back + 1, stocks := s₁.stocks - Finsupp.single s₁.pos 1 }
    have hs₂_pos : s₂.pos = 0 := rfl
    have hs₂_st : s₂.stomach = 1 := by simp [s₂, s₁, hs₀_st]
    let s₃ : CamelState := { s₂ with pos := 1, stomach := s₂.stomach - |(1 : ℝ) - s₂.pos| }
    have hs₃_pos : s₃.pos = 1 := rfl
    have hs₃_st : s₃.stomach = 0 := by dsimp [s₃]; rw [hs₂_pos, hs₂_st]; norm_num
    let s₄ : CamelState := { s₃ with back := s₃.back - 1, stomach := s₃.stomach + 1 }
    have hs₄_pos : s₄.pos = 1 := rfl
    have hs₄_st : s₄.stomach = 1 := by simp [s₄, hs₃_st]
    let s₅ : CamelState := { s₄ with pos := 0, stomach := s₄.stomach - |(0 : ℝ) - s₄.pos| }
    have hs₅_st : s₅.stomach = 0 := by dsimp [s₅]; rw [hs₄_pos, hs₄_st]; norm_num
    let tr₁ : CamelTrace 2 s₀ s₃ :=
      .cons (.eatFromStock s₀ (by linarith) hs₀_0)
        (.cons (.pickUp s₁ 1 (by simp [s₁, s₀]) hs₁_0)
          (.cons (.walk s₂ 1 zero_le_one (by rw [hs₂_pos, hs₂_st]; norm_num)) (.nil s₃)))
    let tr₂ : CamelTrace 2 s₃ s₅ :=
      .cons (.eatFromBack s₃ (by linarith) (by simp [s₃, s₂, s₁, s₀]))
        (.cons (.walk s₄ 0 le_rfl (by rw [hs₄_pos, hs₄_st]; norm_num)) (.nil s₅))
    refine ⟨s₅, tr₁.append tr₂, rfl, hs₅_st, ?_⟩
    rw [CamelTrace.maxPos_append, Nat.cast_one]
    exact le_trans (le_of_eq hs₃_pos.symm) (le_trans tr₁.right_le_maxPos (le_max_left _ _))
  | succ m hm ih =>
    rcases ih with ⟨s, t, hs_pos, hs_st, hmax⟩
    let n : ℕ := 2 ^ (m - 1)
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
    have h2n_nat : 2 * n = 2 ^ m := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    have h4n_nat : 4 * n = 2 ^ (m + 1) := by
      rw [show 4 * n = 2 * (2 * n) by ring, h2n_nat, Nat.pow_succ']
    have h2n : 2 * (n : ℝ) = (2 : ℝ) ^ m := by exact_mod_cast h2n_nat
    have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ (m + 1) := by exact_mod_cast h4n_nat
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rcases b2_prep_to_pos hn (by linarith : 2 * (n : ℝ) + 1 ≤ 4 * (n : ℝ)) le_rfl with ⟨tr_prep⟩
    have hx1_eq : (4 * (n : ℝ) - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1) = 1 := by
      rw [div_eq_one_iff_eq (by linarith)]; ring
    have hinit_m1 : initialState (4 * (n : ℝ)) = initialState ((2 : ℝ) ^ (m + 1)) :=
      congrArg initialState h4n
    have hinit_m : initialState ((2 : ℝ) ^ m) = initialState (2 * (n : ℝ)) :=
      congrArg initialState h2n.symm
    let t' : CamelTrace 2 (initialState (2 * (n : ℝ))) s := hinit_m ▸ t
    have ht'_max : (m : ℝ) ≤ t'.maxPos := by
      simpa [t', cast_trace_maxPos hinit_m t] using hmax
    rcases b2_skip_first_eat_shift hn zero_le_one le_rfl t' hs_pos ht'_max with
      ⟨s_fin, t_fin, hs_fin_pos, hfin_max, hfin_st⟩
    have hmid_eq :
        CamelState.mk ((4 * (n : ℝ) - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) 1 0
          (Finsupp.single ((4 * (n : ℝ) - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) (2 * n)) =
        CamelState.mk 1 1 0 (Finsupp.single 1 (2 * n)) := by
      rw [hx1_eq]
    let tr_prep' :
        CamelTrace 2 (initialState ((2 : ℝ) ^ (m + 1)))
          { pos := 1, stomach := 1, back := 0, stocks := Finsupp.single 1 (2 * n) } :=
      hinit_m1 ▸ (hmid_eq ▸ tr_prep)
    refine ⟨s_fin, tr_prep'.append t_fin, hs_fin_pos, by linarith [hfin_st hs_st], ?_⟩
    rw [CamelTrace.maxPos_append]; push_cast
    exact le_trans hfin_max (le_max_right _ _)

/-- Theorem 3.6 (attainment, `main.tex` lines 443–467): for every
$N \ge 2$, the upper bound $p_2^{-1}(N)$ is attained when final stomach fuel at position $0$ is
not counted as used fuel. -/
theorem round_trip_b2_uncounted_attained {N : ℝ} (hN : 2 ≤ N) :
    CanRoundTripUncounted 2 N (invPotential 2 N) := by
  by_cases hN4 : N ≤ 4
  · rcases b2_round_trip_le4 hN hN4 with ⟨s, t, hs_pos, hmax⟩
    have hv_s : s.Valid 2 := t.valid (initialState_valid 2 (by linarith))
    refine ⟨N, s, t, by linarith, hs_pos, by linarith [hv_s.2.1], ?_⟩
    rwa [invPotential_two_le4 hN hN4]
  · push Not at hN4
    let k : ℕ := Nat.log 2 ⌊N⌋₊
    have hfl4 : 4 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hk_ge2 : 2 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have hk_ge1 : 1 ≤ k := by omega
    have hpow_lo : (2 : ℝ) ^ k ≤ N := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊N⌋₊ : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
      push_cast at h1; linarith [Nat.floor_le (by linarith : 0 ≤ N)]
    have hpow_hi : N ≤ (2 : ℝ) ^ (k + 1) := by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊N⌋₊
      have h1 : ((⌊N⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)
      push_cast at h1; linarith [Nat.lt_floor_add_one N]
    have hinv_eq : invPotential 2 N = (k : ℝ) + (N / (2 : ℝ) ^ k - 1) := by
      have hcell := invPotential_linear_cell (B := 2) (y := N) (by norm_num) k
        (by norm_num; exact hpow_lo) (by norm_num; exact hpow_hi)
      norm_num at hcell; rw [hcell]
    let n : ℕ := 2 ^ (k - 1)
    have hn : 1 ≤ n := Nat.one_le_pow _ _ (by norm_num)
    have h2n_nat : 2 * n = 2 ^ k := by
      rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hk_ge1]
    have h4n_nat : 4 * n = 2 ^ (k + 1) := by
      rw [show 4 * n = 2 * (2 * n) by ring, h2n_nat, Nat.pow_succ']
    have h2n : 2 * (n : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast h2n_nat
    have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ (k + 1) := by exact_mod_cast h4n_nat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hpow_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk_ge2 : (2 : ℕ) ^ 2 ≤ 2 ^ k)
    let N' : ℝ := N + 2 - N / (2 : ℝ) ^ k
    have hN'_lo : 2 * (n : ℝ) + 1 ≤ N' := by
      have hdiff : N' - (2 * (n : ℝ) + 1) =
          ((2 : ℝ) ^ k - 1) * (N - (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by
        simp only [N']; rw [h2n]; field_simp [ne_of_gt hpow_pos]; ring
      linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ k - 1)
        (by linarith : 0 ≤ N - (2 : ℝ) ^ k)) (le_of_lt hpow_pos)]
    have hN'_hi : N' ≤ 4 * (n : ℝ) := by
      have hdiff : 4 * (n : ℝ) - N' =
          ((2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ (k + 1) - N) / (2 : ℝ) ^ k := by
        simp only [N']; rw [h4n]; field_simp [ne_of_gt hpow_pos]; ring
      linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ k - 1)
        (by linarith : 0 ≤ (2 : ℝ) ^ (k + 1) - N)) (le_of_lt hpow_pos)]
    let x : ℝ := N / (2 : ℝ) ^ k - 1
    have hx0 : 0 ≤ x := sub_nonneg.mpr ((one_le_div hpow_pos).mpr hpow_lo)
    have hx1 : x ≤ 1 := by
      have : N / (2 : ℝ) ^ k ≤ 2 := by
        rw [div_le_iff₀ hpow_pos, ← pow_succ']; exact hpow_hi
      linarith
    have hx_eq : (N' - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1) = x := by
      have hden : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
      have hnum : N' - 1 - 2 * (n : ℝ) = x * ((2 : ℝ) ^ k - 1) := by
        simp only [N', x]; rw [h2n]
        have hcancel : (N / (2 : ℝ) ^ k - 1) * ((2 : ℝ) ^ k - 1) =
            (N / (2 : ℝ) ^ k) * (2 : ℝ) ^ k - N / (2 : ℝ) ^ k - (2 : ℝ) ^ k + 1 := by ring
        rw [hcancel, div_mul_cancel₀ N (ne_of_gt hpow_pos)]; ring
      rw [hnum, h2n, mul_div_cancel_right₀ _ hden]
    rcases b2_prep_to_pos hn hN'_lo hN'_hi with ⟨tr_prep⟩
    have hmid_eq :
        CamelState.mk ((N' - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) 1 0
          (Finsupp.single ((N' - 1 - 2 * (n : ℝ)) / (2 * (n : ℝ) - 1)) (2 * n)) =
        CamelState.mk x 1 0 (Finsupp.single x (2 * n)) := by
      rw [hx_eq]
    let tr_prep' :
        CamelTrace 2 (initialState N')
          { pos := x, stomach := 1, back := 0, stocks := Finsupp.single x (2 * n) } :=
      hmid_eq ▸ tr_prep
    rcases b2_pow_round_trip_zero_stomach k hk_ge1 with ⟨s, t, hs_pos, hs_st, hk_max⟩
    have hinit_k : initialState ((2 : ℝ) ^ k) = initialState (2 * (n : ℝ)) :=
      congrArg initialState h2n.symm
    let t' : CamelTrace 2 (initialState (2 * (n : ℝ))) s := hinit_k ▸ t
    have ht'_max : (k : ℝ) ≤ t'.maxPos := by
      simpa [t', cast_trace_maxPos hinit_k t] using hk_max
    rcases b2_skip_first_eat_shift hn hx0 hx1 t' hs_pos ht'_max with
      ⟨s_fin, t_fin, hs_fin_pos, hfin_max, hfin_st⟩
    refine ⟨N', s_fin, tr_prep'.append t_fin, by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity],
      hs_fin_pos, ?_, ?_⟩
    · have hs_fin_st := hfin_st hs_st
      simp only [N', x] at hs_fin_st ⊢; linarith
    · rw [CamelTrace.maxPos_append, hinv_eq]
      exact le_trans hfin_max (le_max_right _ _)

end Papers.arxiv_2404_02828
