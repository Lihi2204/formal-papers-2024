module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479 (v1),
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15479.FixedPoints
public import Papers.arxiv_2402_15479.NullclinePartition

import Papers.arxiv_2402_15479.DiagDynamics
import Papers.arxiv_2402_15479.LimitPoints

/-!
# Basin Classification for $W$ and Convergence of $F$ in $\ell^1_+$

Formalization of the regional basin classification and infinite-dimensional lifting theorems at the
end of Section 3.4.4 (`arXiv:2402.15479v1`, lines 1510–1542) of U. R. Olimov and U. A. Rozikov,
*Dynamical systems of an infinite-dimensional non-linear operator*, proved under standard Lean
axioms (continuing from `Papers.arxiv_2402_15479.NullclinePartition`):

- Basin classification across parameter regions (`theorem5_part1_A10`, `theorem5_part2_A12`,
  `regionA14_basin_structure`, `theorem5_part3_A14_p2`, `theorem5_part4_A14_repel_to_sym`,
  `theorem5_part4_A14_symFixedPt1`, `theorem5_part5_multi`, `theorem5_part5_A22_A32`; Theorem 5
  with sharp boundary and South-East orientation repairs; see
  `Papers.arxiv_2402_15479.ErrataCounterexamples`).
- Coordinate-swap symmetry and $\omega$-limit localization (`remark3_swap_symmetry`,
  `remark3_omegaLimitSet_subset`; Remark 3).
- Convergence of iterates of the infinite-dimensional operator $F$ on $\ell^1_+$
  (`theorem6_tendsto_iterate_opF`; Theorem 6).
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### Regional Basin Classification (Theorem 5, Remark 3, Theorem 6) -/

section BasinClassificationAndTheorem6

/-- Fixed-point classification above the pitchfork parabola `(θ + 3)^2 / 4 ≤ L`: every positive
fixed point of `opWSym θ L` is either a diagonal fixed point `(x₁, x₁)` with `1 ≤ x₁` or one of the
two outer asymmetric fixed points `asymFixedPt1 θ L`, `asymFixedPt2 θ L`. -/
private lemma isFixedPt_of_sq_le_cases {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hsq : (θ + 3) ^ 2 / 4 ≤ L) (h5_of_eq : L = (θ + 3) ^ 2 / 4 → 5 < θ)
    {q : ℝ × ℝ} (hq_pos : q ∈ R2Pos) (hq_fix : IsFixedPt (opWSym θ L) q) :
    (∃ x₁ : ℝ, 1 ≤ x₁ ∧ q = (x₁, x₁)) ∨
      q = asymFixedPt1 θ L ∨ q = asymFixedPt2 θ L := by
  rcases (isFixedPt_opWSym_mem_r2Pos_iff hθ hL q).mp ⟨hq_pos, hq_fix⟩ with
      ⟨u, hu, rfl, _⟩ | ⟨u, v, hu, hv, huv_ne, huv1, rfl, hq⟩
  · left
    refine ⟨u ^ 2, ?_, rfl⟩
    set x₁ := u ^ 2
    have hx₁_pos : 0 < x₁ := sq_pos_of_pos hu
    have hL_eq : L * ((1 + x₁) / (1 + θ + 2 * x₁)) ^ 2 = x₁ := by
      simpa [opWSym_fst, two_mul, add_assoc] using congr_arg Prod.fst hq_fix.eq
    by_contra hlt1; push Not at hlt1
    have hD : 0 < 1 + θ + 2 * x₁ := by linarith
    have h1 : L * (1 + x₁) ^ 2 = x₁ * (1 + θ + 2 * x₁) ^ 2 := by
      rwa [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hD.ne')] at hL_eq
    have h4 : (θ + 3) ^ 2 * (1 + x₁) ^ 2 ≤ 4 * L * (1 + x₁) ^ 2 := by nlinarith [sq_nonneg (1 + x₁)]
    have hid : (θ + 3) ^ 2 * (1 + x₁) ^ 2 - 4 * x₁ * (1 + θ + 2 * x₁) ^ 2 =
        (1 - x₁) * ((θ + 3) ^ 2 * (1 - x₁) + 16 * (θ + 2) * x₁ + 16 * x₁ ^ 2) := by ring
    have hpos_diff : 0 < (θ + 3) ^ 2 * (1 + x₁) ^ 2 - 4 * x₁ * (1 + θ + 2 * x₁) ^ 2 :=
      hid ▸ mul_pos (by linarith) (by positivity)
    linarith
  · right
    have h4 : 4 * (θ - 1) ≤ L := by nlinarith [sq_nonneg (θ - 5)]
    have hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L :=
      (eq_or_lt_of_le hsq).elim (fun h_eq ↦ Or.inl (h5_of_eq h_eq.symm)) Or.inr
    have hsL := Real.sqrt_pos.mpr hL; have hsL2 := Real.sq_sqrt hL.le
    have hsD := Real.sqrt_nonneg (L - 4 * (θ - 1))
    have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
    have h2sL : θ + 3 ≤ 2 * Real.sqrt L := by nlinarith
    have huv_gt2 : 2 < u + v := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne)]
    have hfac : (2 * (u + v) - Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) *
        (2 * (u + v) - Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) = 0 := by
      linear_combination 4 * hq + hsL2 - hsD2
    have hplus : 2 * (u + v) - Real.sqrt L - Real.sqrt (L - 4 * (θ - 1)) = 0 := by
      rcases mul_eq_zero.mp hfac with hp0 | hm0
      · exact hp0
      · exfalso
        have hlt_sD : Real.sqrt (L - 4 * (θ - 1)) < Real.sqrt L - 4 := by linarith
        have hsq_lt : Real.sqrt (L - 4 * (θ - 1)) ^ 2 < (Real.sqrt L - 4) ^ 2 := by nlinarith
        nlinarith
    obtain ⟨_, _, _, h12, hsum12, _, _⟩ := asym_pair12_props hL h4 hgt
    have huv_sum : u ^ 2 + v ^ 2 = asymFixedPtT1 θ L + asymFixedPtT2 θ L := by
      rw [hsum12, show (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2 = u + v by linarith]
      linear_combination -2 * huv1
    have huv_prod : u ^ 2 * v ^ 2 = asymFixedPtT1 θ L * asymFixedPtT2 θ L := by
      rw [h12]; linear_combination (u * v + 1) * huv1
    have hquad_u2 : (u ^ 2 - asymFixedPtT1 θ L) * (u ^ 2 - asymFixedPtT2 θ L) = 0 := by
      linear_combination u ^ 2 * huv_sum - huv_prod
    rcases mul_eq_zero.mp hquad_u2 with hu1 | hu2
    · left; rw [asymFixedPt1_def]
      exact Prod.ext (sub_eq_zero.mp hu1) (by linarith [sub_eq_zero.mp hu1, huv_sum])
    · right; rw [asymFixedPt2_def]
      exact Prod.ext (sub_eq_zero.mp hu2) (by linarith [sub_eq_zero.mp hu2, huv_sum])

/-- Transverse instability of any diagonal fixed point `(x₁, x₁)` with `1 ≤ x₁` against trajectories
in `MNeg` when `(θ + 3)^2 / 4 ≤ L` (and `5 < θ` at equality). -/
private lemma not_tendsto_diag_of_sq_le {θ L x₁ : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (h5_of_eq : L = (θ + 3) ^ 2 / 4 → 5 < θ) (hx1_ge1 : 1 ≤ x₁)
    (hfix1 : IsFixedPt (opWSym θ L) (x₁, x₁)) {w₀ : ℝ × ℝ} (hw₀ : w₀ ∈ MNeg) :
    ¬ Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] w₀) atTop (nhds (x₁, x₁)) := by
  intro ht
  let s : ℕ → ℝ := fun n ↦ ((opWSym θ L)^[n] w₀).1 + ((opWSym θ L)^[n] w₀).2
  let t : ℕ → ℝ := fun n ↦ ((opWSym θ L)^[n] w₀).2 - ((opWSym θ L)^[n] w₀).1
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by
    have hm := ((mapsTo_opWSym_mNeg hθ hL).iterate n hw₀).2
    dsimp [t]; linarith
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by
    have hm := (mem_r2Pos_iff _).mp ((mapsTo_opWSym_mNeg hθ hL).iterate n hw₀).1
    dsimp [s]; linarith [hm.1, hm.2]
  have hs_tend : Tendsto s atTop (nhds (2 * x₁)) := by
    have h1 := (continuous_fst.continuousAt.tendsto.comp ht).add
      (continuous_snd.continuousAt.tendsto.comp ht)
    simpa [s, two_mul] using h1
  have ht_tend : Tendsto t atTop (nhds 0) := by
    have h1 := (continuous_snd.continuousAt.tendsto.comp ht).sub
      (continuous_fst.continuousAt.tendsto.comp ht)
    simpa [t, sub_self] using h1
  have ht_step : ∀ n : ℕ, t (n + 1) = L * psiFunc θ (s n) * t n := fun n ↦ by
    have hsc := congr_arg Prod.snd (semiConj_opWSym_opWHat θ L ((opWSym θ L)^[n] w₀))
    rw [← Function.iterate_succ_apply' (opWSym θ L) n w₀] at hsc
    simpa [s, t, opWHat_snd, psiFunc_apply] using hsc
  have hs_step : ∀ n : ℕ, s (n + 1) =
      L * ((2 + s n) ^ 2 + (t n) ^ 2) / (2 * (1 + θ + s n) ^ 2) := fun n ↦ by
    have hsc := congr_arg Prod.fst (semiConj_opWSym_opWHat θ L ((opWSym θ L)^[n] w₀))
    rw [← Function.iterate_succ_apply' (opWSym θ L) n w₀] at hsc
    simpa [s, t, opWHat_fst] using hsc
  have hL_eq : L * ((1 + x₁) / (1 + θ + 2 * x₁)) ^ 2 = x₁ := by
    have hf := congr_arg Prod.fst hfix1.eq
    simpa [opWSym_fst, two_mul, add_assoc] using hf
  rcases eq_or_lt_of_le hx1_ge1 with hx1_eq1 | hx1_gt1
  · have hL_val : L = (θ + 3) ^ 2 / 4 := by
      rw [← hx1_eq1] at hL_eq
      norm_num at hL_eq
      have hD : 1 + θ + 2 ≠ 0 := by linarith
      rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hD)] at hL_eq
      linarith
    have hθ5 : 5 < θ := h5_of_eq hL_val
    have hs_tend2 : Tendsto s atTop (nhds 2) := by simpa [← hx1_eq1] using hs_tend
    have hs_id : ∀ n : ℕ, s (n + 1) - 2 =
        ((θ - 1) * (s n - 2) * ((θ + 7) * s n + 6 * θ + 10) + (θ + 3) ^ 2 * (t n) ^ 2) /
          (8 * (1 + θ + s n) ^ 2) := fun n ↦ by
      have hD : 1 + θ + s n ≠ 0 := by linarith [hs_pos n]
      rw [hs_step n, hL_val]
      field_simp [hD]; ring
    have hpsi_id : ∀ n : ℕ, L * psiFunc θ (s n) - 1 =
        (s n - 2) * ((θ - 1) ^ 2 - 4 * (s n + 2)) / (4 * (1 + θ + s n) ^ 2) := fun n ↦ by
      have hD : 1 + θ + s n ≠ 0 := by linarith [hs_pos n]
      simp only [psiFunc_apply, hL_val]
      field_simp [hD]; ring
    have hθ16 : 16 < (θ - 1) ^ 2 := by nlinarith
    let ε₀ : ℝ := min 1 (((θ - 1) ^ 2 - 16) / 8)
    have hε₀ : 0 < ε₀ := lt_min zero_lt_one (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs_tend2 ε₀ hε₀
    have hN_bounds : ∀ n ≥ N, 1 < s n ∧ 0 < (θ - 1) ^ 2 - 4 * (s n + 2) := fun n hn ↦ by
      have hd := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
      have h1 : s n - 2 > -1 := by linarith [min_le_left (1 : ℝ) (((θ - 1) ^ 2 - 16) / 8)]
      have h2 : s n - 2 < ((θ - 1) ^ 2 - 16) / 8 := by
        linarith [min_le_right (1 : ℝ) (((θ - 1) ^ 2 - 16) / 8)]
      exact ⟨by linarith, by linarith⟩
    by_cases hex : ∃ M ≥ N, 2 ≤ s M
    · obtain ⟨M, hMN, hM2⟩ := hex
      have hstay : ∀ k : ℕ, 2 ≤ s (M + k) ∧ t M ≤ t (M + k) := fun k ↦ by
        induction k with
        | zero => exact ⟨hM2, le_rfl⟩
        | succ k ih =>
          obtain ⟨hsk, htk⟩ := ih
          obtain ⟨_, hquad⟩ := hN_bounds (M + k) (hMN.trans (Nat.le_add_right M k))
          have hs_next : 2 ≤ s (M + k + 1) := by
            have hnum : 0 ≤ (θ - 1) * (s (M + k) - 2) * ((θ + 7) * s (M + k) + 6 * θ + 10) +
                (θ + 3) ^ 2 * (t (M + k)) ^ 2 := by
              have : 0 ≤ (θ - 1) * (s (M + k) - 2) * ((θ + 7) * s (M + k) + 6 * θ + 10) :=
                mul_nonneg (mul_nonneg (by linarith) (by linarith))
                  (by nlinarith only [hθ5, hs_pos (M + k)])
              positivity
            have hdiv : 0 ≤ s (M + k + 1) - 2 := by
              rw [hs_id]; exact div_nonneg hnum (by positivity)
            linarith
          have hmul_ge1 : 1 ≤ L * psiFunc θ (s (M + k)) := by
            have hdiv : 0 ≤ L * psiFunc θ (s (M + k)) - 1 := by
              rw [hpsi_id]
              exact div_nonneg (mul_nonneg (by linarith) hquad.le) (by positivity)
            linarith
          have ht_next : t M ≤ t (M + k + 1) := by
            rw [ht_step]
            nlinarith only [htk, hmul_ge1, ht_pos (M + k), ht_pos M]
          exact ⟨hs_next, ht_next⟩
      have hlim_ge : t M ≤ 0 :=
        ge_of_tendsto' (ht_tend.comp (tendsto_add_atTop_nat M)) fun k ↦ by
          dsimp only [Function.comp_apply]; rw [Nat.add_comm]; exact (hstay k).2
      linarith [ht_pos M]
    · push Not at hex
      let r : ℝ := (θ - 1) * (θ + 3) / (θ + 2) ^ 2
      have hr0 : 0 < r := div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
      have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by positivity)]; nlinarith only [hθ]
      have hgap : ∀ k : ℕ, 0 < 2 - s (N + k) ∧ 2 - s (N + k) ≤ r ^ k * (2 - s N) := fun k ↦ by
        induction k with
        | zero => simp [hex N le_rfl]
        | succ k ih =>
          have hMk : N ≤ N + k := Nat.le_add_right N k
          have hs_lt2 : s (N + k) < 2 := hex (N + k) hMk
          have hs_gt1 : 1 < s (N + k) := (hN_bounds (N + k) hMk).1
          have h2s : 0 < 2 - s (N + k) := by linarith
          have hstep_gap : 2 - s (N + k + 1) ≤ r * (2 - s (N + k)) := by
            have heq : 2 - s (N + k + 1) =
                ((θ - 1) * (2 - s (N + k)) * ((θ + 7) * s (N + k) + 6 * θ + 10) -
                  (θ + 3) ^ 2 * (t (N + k)) ^ 2) / (8 * (1 + θ + s (N + k)) ^ 2) := by
              have hid := hs_id (N + k)
              linear_combination -hid
            rw [heq]
            have hlin_s : (θ + 7) * s (N + k) + 6 * θ + 10 ≤ 8 * (θ + 3) := by
              nlinarith only [hθ, hs_lt2]
            have hprod_le : (θ - 1) * (2 - s (N + k)) * ((θ + 7) * s (N + k) + 6 * θ + 10) ≤
                (θ - 1) * (2 - s (N + k)) * (8 * (θ + 3)) :=
              mul_le_mul_of_nonneg_left hlin_s (mul_nonneg (by linarith) h2s.le)
            have hnum : (θ - 1) * (2 - s (N + k)) * ((θ + 7) * s (N + k) + 6 * θ + 10) -
                (θ + 3) ^ 2 * (t (N + k)) ^ 2 ≤
                (θ - 1) * (2 - s (N + k)) * (8 * (θ + 3)) := by
              linarith [sq_nonneg ((θ + 3) * t (N + k)),
                show (θ + 3) ^ 2 * (t (N + k)) ^ 2 = ((θ + 3) * t (N + k)) ^ 2 by ring]
            have hden : 8 * (θ + 2) ^ 2 ≤ 8 * (1 + θ + s (N + k)) ^ 2 := by
              nlinarith only [hθ, hs_gt1]
            calc
              ((θ - 1) * (2 - s (N + k)) * ((θ + 7) * s (N + k) + 6 * θ + 10) -
                  (θ + 3) ^ 2 * (t (N + k)) ^ 2) / (8 * (1 + θ + s (N + k)) ^ 2)
                  ≤ ((θ - 1) * (2 - s (N + k)) * (8 * (θ + 3))) /
                      (8 * (1 + θ + s (N + k)) ^ 2) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ ((θ - 1) * (2 - s (N + k)) * (8 * (θ + 3))) / (8 * (θ + 2) ^ 2) :=
                    div_le_div_of_nonneg_left
                      (mul_nonneg (mul_nonneg (by linarith) h2s.le) (by linarith))
                      (by positivity) hden
              _ = r * (2 - s (N + k)) := by
                    dsimp [r]; field_simp [show θ + 2 ≠ 0 by linarith]
          refine ⟨by linarith [hex (N + (k + 1)) (Nat.le_add_right N (k + 1))], ?_⟩
          rw [show N + (k + 1) = N + k + 1 by omega]
          calc
            2 - s (N + k + 1) ≤ r * (2 - s (N + k)) := hstep_gap
            _ ≤ r * (r ^ k * (2 - s N)) := mul_le_mul_of_nonneg_left ih.2 hr0.le
            _ = r ^ (k + 1) * (2 - s N) := by ring
      have h2sN : 0 < 2 - s N := (hgap 0).1
      let C : ℝ := (θ - 1) ^ 2 * (2 - s N) / (4 * (θ + 2) ^ 2)
      have ha_bound : ∀ k : ℕ, 1 - L * psiFunc θ (s (N + k)) ≤ C * r ^ k := fun k ↦ by
        have hMk : N ≤ N + k := Nat.le_add_right N k
        have hs_lt2 : s (N + k) < 2 := hex (N + k) hMk
        have hs_gt1 : 1 < s (N + k) := (hN_bounds (N + k) hMk).1
        have heq : 1 - L * psiFunc θ (s (N + k)) =
            (2 - s (N + k)) * ((θ - 1) ^ 2 - 4 * (s (N + k) + 2)) /
              (4 * (1 + θ + s (N + k)) ^ 2) := by
          have hid := hpsi_id (N + k)
          linear_combination -hid
        rw [heq]
        have hq_pos : 0 < (θ - 1) ^ 2 - 4 * (s (N + k) + 2) := (hN_bounds (N + k) hMk).2
        have hq_le : (θ - 1) ^ 2 - 4 * (s (N + k) + 2) ≤ (θ - 1) ^ 2 := by linarith [hs_pos (N + k)]
        have hden : 4 * (θ + 2) ^ 2 ≤ 4 * (1 + θ + s (N + k)) ^ 2 := by
          nlinarith only [hθ, hs_gt1]
        have hrk_nn : 0 ≤ r ^ k * (2 - s N) := mul_nonneg (pow_nonneg hr0.le k) h2sN.le
        calc
          (2 - s (N + k)) * ((θ - 1) ^ 2 - 4 * (s (N + k) + 2)) / (4 * (1 + θ + s (N + k)) ^ 2)
              ≤ (r ^ k * (2 - s N)) * (θ - 1) ^ 2 / (4 * (1 + θ + s (N + k)) ^ 2) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul (hgap k).2 hq_le hq_pos.le hrk_nn) (by positivity)
          _ ≤ (r ^ k * (2 - s N)) * (θ - 1) ^ 2 / (4 * (θ + 2) ^ 2) :=
                div_le_div_of_nonneg_left (mul_nonneg hrk_nn (sq_nonneg _)) (by positivity) hden
          _ = C * r ^ k := by dsimp [C]; ring
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
        (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C).eventually
          (gt_mem_nhds (show C * 0 < (1 - r) / 4 by rw [mul_zero]; linarith)))
      have hK₀_le : C * r ^ K₀ ≤ (1 - r) / 4 := (hK₀ K₀ le_rfl).le
      have hprod_lb : ∀ j : ℕ,
          t (N + K₀) * ((1 + r ^ j) / 2) ≤ t (N + K₀ + j) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          have hidx : N + K₀ + j = N + (K₀ + j) := by omega
          have hrj_nn : 0 ≤ r ^ j := pow_nonneg hr0.le j
          have hrj_le1 : r ^ j ≤ 1 := pow_le_one₀ hr0.le hr1.le
          have hmul_lb : 1 - ((1 - r) / 4) * r ^ j ≤ L * psiFunc θ (s (N + (K₀ + j))) := by
            have ha := ha_bound (K₀ + j)
            rw [pow_add, ← mul_assoc] at ha
            have hcr : C * r ^ K₀ * r ^ j ≤ ((1 - r) / 4) * r ^ j :=
              mul_le_mul_of_nonneg_right hK₀_le hrj_nn
            linarith
          have hstep_poly : ((1 + r ^ (j + 1)) / 2) ≤
              ((1 + r ^ j) / 2) * (1 - ((1 - r) / 4) * r ^ j) := by
            have hid : ((1 + r ^ j) / 2) * (1 - ((1 - r) / 4) * r ^ j) -
                (1 + r ^ (j + 1)) / 2 = (1 - r) * r ^ j * (3 - r ^ j) / 8 := by
              rw [pow_succ']
              ring
            have hnn : 0 ≤ (1 - r) * r ^ j * (3 - r ^ j) / 8 :=
              div_nonneg (mul_nonneg (mul_nonneg (by linarith) hrj_nn) (by linarith)) (by norm_num)
            linarith
          have hfactor_nn : 0 ≤ 1 - ((1 - r) / 4) * r ^ j := by
            nlinarith only [hr0, hr1, hrj_nn, hrj_le1]
          rw [show N + K₀ + (j + 1) = (N + (K₀ + j)) + 1 by omega, ht_step]
          calc
            t (N + K₀) * ((1 + r ^ (j + 1)) / 2)
                ≤ t (N + K₀) * (((1 + r ^ j) / 2) * (1 - ((1 - r) / 4) * r ^ j)) :=
                  mul_le_mul_of_nonneg_left hstep_poly (ht_pos _).le
            _ = (t (N + K₀) * ((1 + r ^ j) / 2)) * (1 - ((1 - r) / 4) * r ^ j) := by ring
            _ ≤ t (N + (K₀ + j)) * (L * psiFunc θ (s (N + (K₀ + j)))) :=
                  mul_le_mul (by rwa [← hidx]) hmul_lb hfactor_nn (ht_pos _).le
            _ = L * psiFunc θ (s (N + (K₀ + j))) * t (N + (K₀ + j)) := mul_comm _ _
      have hhalf_lb : ∀ j : ℕ, t (N + K₀) / 2 ≤ t (N + K₀ + j) := fun j ↦ by
        have hrj_nn : 0 ≤ r ^ j := pow_nonneg hr0.le j
        have hpos_t : 0 < t (N + K₀) := ht_pos (N + K₀)
        exact (by nlinarith only [hrj_nn, hpos_t] :
          t (N + K₀) / 2 ≤ t (N + K₀) * ((1 + r ^ j) / 2)).trans (hprod_lb j)
      have hlim_ge : t (N + K₀) / 2 ≤ 0 :=
        ge_of_tendsto' (ht_tend.comp (tendsto_add_atTop_nat (N + K₀))) fun j ↦ by
          dsimp only [Function.comp_apply]; rw [Nat.add_comm j (N + K₀)]; exact hhalf_lb j
      linarith [ht_pos (N + K₀)]
  · have hD : 0 < 1 + θ + 2 * x₁ := by linarith
    have h1 : L * (1 + x₁) ^ 2 = x₁ * (1 + θ + 2 * x₁) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hD.ne')] at hL_eq
      exact hL_eq
    have hmul_gt1 : 1 < L * psiFunc θ (2 * x₁) := by
      simp only [psiFunc_apply]
      rw [mul_div_assoc', one_lt_div (pow_pos hD 2)]
      have hpos_x : 0 < (x₁ - 1) * (1 + θ + 2 * x₁) ^ 2 :=
        mul_pos (by linarith) (pow_pos hD 2)
      have hid : (1 + x₁) * (L * (2 + 2 * x₁) - (1 + θ + 2 * x₁) ^ 2) =
          (x₁ - 1) * (1 + θ + 2 * x₁) ^ 2 := by linear_combination 2 * h1
      have hprod_pos : 0 < (1 + x₁) * (L * (2 + 2 * x₁) - (1 + θ + 2 * x₁) ^ 2) := by
        linarith only [hid, hpos_x]
      linarith [pos_of_mul_pos_right hprod_pos (by linarith : 0 ≤ 1 + x₁)]
    have hcont_psi : ContinuousAt (fun r : ℝ ↦ L * psiFunc θ r) (2 * x₁) := by
      simp only [psiFunc_apply]
      exact continuousAt_const.mul ((continuousAt_const.add continuousAt_id).div
        ((by fun_prop : Continuous fun r : ℝ ↦ (1 + θ + r) ^ 2).continuousAt)
        (pow_ne_zero 2 hD.ne'))
    have hev : ∀ᶠ n : ℕ in atTop, 1 < L * psiFunc θ (s n) :=
      (hcont_psi.tendsto.comp hs_tend).eventually (lt_mem_nhds hmul_gt1)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have ht_ge : ∀ k : ℕ, t N ≤ t (N + k) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N + (k + 1) = (N + k) + 1 by omega, ht_step]
        have hpos_k : 0 < t (N + k) := ht_pos (N + k)
        have hmul1 : 1 ≤ L * psiFunc θ (s (N + k)) := (hN (N + k) (Nat.le_add_right N k)).le
        nlinarith only [ih, hpos_k, hmul1]
    have hlim_ge : t N ≤ 0 :=
      ge_of_tendsto' (ht_tend.comp (tendsto_add_atTop_nat N)) fun k ↦ by
        dsimp only [Function.comp_apply]; rw [Nat.add_comm]; exact ht_ge k
    linarith [ht_pos N]

/-- Theorem 5(1) (line 1512): for $(\theta, L) \in A_{1,0}$ ($\theta > 0, L > 0$),
every initial point $v^{(0)} \in \mathbb{R}^2_+$ converges under $W$ to the unique symmetric
fixed point $p_1^* = \mathrm{symFixedPt1}\,\theta\,L$. -/
theorem theorem5_part1_A10 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hp : (θ, L) ∈ regionA10) {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ R2Pos) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (symFixedPt1 θ L)) := by
  have hne : ¬(17 < θ ∧ L = 6 + 6 * θ) := by
    rintro ⟨h17, rfl⟩
    rw [mem_regionA10_iff] at hp
    rcases hp with ⟨_, _, _⟩ | ⟨_, _⟩ <;> linarith
  obtain ⟨hset, _⟩ := (fixedPoints_opWSym hθ hL hne).1 hp
  have huniq : ∀ p ∈ R2Pos, ∀ q ∈ R2Pos,
      IsFixedPt (opWSym θ L) p → IsFixedPt (opWSym θ L) q → p = q := by
    intro p hp_pos q hq_pos hfp hfq
    have hp1 : p ∈ ({symFixedPt1 θ L} : Set (ℝ × ℝ)) := hset ▸ ⟨hp_pos, hfp⟩
    have hq1 : q ∈ ({symFixedPt1 θ L} : Set (ℝ × ℝ)) := hset ▸ ⟨hq_pos, hfq⟩
    rw [mem_singleton_iff] at hp1 hq1
    exact hp1.trans hq1.symm
  have htell := tendsto_ellSeq hθ hL
  have hell_eq : ellHat θ L = symFixedPt1 θ L := by
    have hmem : ellHat θ L ∈ ({symFixedPt1 θ L} : Set (ℝ × ℝ)) :=
      hset ▸ ⟨htell.2.1, htell.2.2.2.1⟩
    exact mem_singleton_iff.mp hmem
  have hconv := ((proposition1_b_r2Pos hθ hL huniq).2 v₀ hv₀).1
  rwa [hell_eq] at hconv

private lemma continuousAt_opWSym_of_r2Nonneg {θ L : ℝ} (hθ : 0 < θ) {z : ℝ × ℝ}
    (hz : z ∈ R2Nonneg) : ContinuousAt (opWSym θ L) z := by
  obtain ⟨hx, hy⟩ := (mem_r2Nonneg_iff _).mp hz
  have hden_pos : 0 < 1 + θ + z.1 + z.2 := by linarith
  have hden : ContinuousAt (fun w : ℝ × ℝ ↦ 1 + θ + w.1 + w.2) z := by fun_prop
  exact (continuousAt_const.mul
    (((continuousAt_const.add continuous_fst.continuousAt).div hden hden_pos.ne').pow 2)).prodMk
    (continuousAt_const.mul
    (((continuousAt_const.add continuous_snd.continuousAt).div hden hden_pos.ne').pow 2))

/-- Theorem 5(2) (line 1513, with the sharp boundary hypothesis
$L \ne 4(\theta - 1)$; see `erratum_theorem5_A12_boundary_counterexample`): for
$(\theta, L) \in A_{1,2}$ with $L \ne 4(\theta - 1)$, every initial point $v^{(0)} \in M_-$
converges under $W$ to $p_2 = \mathrm{asymFixedPt2}\,\theta\,L$. -/
theorem theorem5_part2_A12 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hp : (θ, L) ∈ regionA12) (hne4 : L ≠ 4 * (θ - 1))
    {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ MNeg) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (asymFixedPt2 θ L)) := by
  have hsq : (θ + 3) ^ 2 / 4 ≤ L := by
    have hp' := hp; rw [mem_regionA12_iff] at hp'; dsimp only at hp'
    rcases hp' with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, h17⟩ | ⟨heq, _⟩
    · exact h.le
    · exact h
    · exact h
    · exact (sq_add_three_div_four_lt_LHat2 h17.le).le.trans h.le
    · exact False.elim (hne4 heq)
  have hcase1 : (0 < θ ∧ θ ≤ 17 ∧ 0 < L) ∨
      (17 < θ ∧ 0 < L ∧ (L < LHat1 θ ∨ LHat2 θ < L)) := by
    have hp' := hp; rw [mem_regionA12_iff] at hp'; dsimp only at hp'
    rcases hp' with ⟨_, _, h5⟩ | ⟨_, _, h17⟩ | ⟨_, hL1, h17, _⟩ | ⟨hL2, h17⟩ | ⟨heq, _⟩
    · exact Or.inl ⟨hθ, by linarith, hL⟩
    · exact Or.inl ⟨hθ, h17, hL⟩
    · exact Or.inr ⟨h17, hL, Or.inl hL1⟩
    · exact Or.inr ⟨h17, hL, Or.inr hL2⟩
    · exact False.elim (hne4 heq)
  have h4 : 4 * (θ - 1) ≤ L := by nlinarith only [hsq, sq_nonneg (θ - 5)]
  have h5_of_eq : L = (θ + 3) ^ 2 / 4 → 5 < θ := fun heq ↦ by
    by_contra hle; push Not at hle
    have hp' := hp; rw [mem_regionA12_iff] at hp'; dsimp only at hp'
    rcases hp' with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have hgt : 5 < θ ∨ (θ + 3) ^ 2 / 4 < L :=
    (eq_or_lt_of_le hsq).elim (fun h_eq ↦ Or.inl (h5_of_eq h_eq.symm)) Or.inr
  obtain ⟨ht2, ht2_lt1, ht1, _, _, _, hp2_fix⟩ := asym_pair12_props hL h4 hgt
  have hp2_pos : asymFixedPt2 θ L ∈ R2Pos :=
    (mem_r2Pos_iff _).mpr ⟨ht2, by rw [asymFixedPt2_def]; dsimp only; linarith⟩
  have hp2_nn : asymFixedPt2 θ L ∈ R2Nonneg :=
    (mem_r2Nonneg_iff _).mpr ⟨ht2.le, by rw [asymFixedPt2_def]; dsimp only; linarith⟩
  have htell := tendsto_ellSeq hθ hL
  have hell_eq : ellHat θ L = asymFixedPt2 θ L := by
    rcases isFixedPt_of_sq_le_cases hθ hL hsq h5_of_eq htell.2.1 htell.2.2.2.1 with
        ⟨x₁, hx1_ge1, h1⟩ | h2 | h3
    · exfalso
      have hle : (ellHat θ L).1 ≤ asymFixedPtT2 θ L :=
        (ellHat_fst_le_of_isFixedPt hθ hL hp2_nn hp2_fix).1
      rw [h1] at hle; dsimp only at hle; linarith
    · exfalso
      have hle := htell.2.2.2.2
      rw [h2, asymFixedPt1_def] at hle; dsimp only at hle; linarith
    · exact h3
  obtain ⟨x₁, hx₁_pos, hdiag_tend⟩ := tendsto_iterate_opWSym_setMZero_case1 hcase1
  have hx₁_pos_pair : (x₁, x₁) ∈ R2Pos := (mem_r2Pos_iff _).mpr ⟨hx₁_pos, hx₁_pos⟩
  have hx₁_nn : (x₁, x₁) ∈ R2Nonneg := (mem_r2Nonneg_iff _).mpr ⟨hx₁_pos.le, hx₁_pos.le⟩
  have hx₁_mz : (x₁, x₁) ∈ setMZero := (mem_setMZero_iff _).mpr ⟨hx₁_pos_pair, rfl⟩
  have hx₁_fix : IsFixedPt (opWSym θ L) (x₁, x₁) := by
    have ht0 := hdiag_tend (x₁, x₁) hx₁_mz
    have ht1 : Tendsto (fun n : ℕ ↦ opWSym θ L ((opWSym θ L)^[n] (x₁, x₁)))
        atTop (nhds (x₁, x₁)) := by
      have h := (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (opWSym θ L)^[n] (x₁, x₁)) 1).mpr ht0
      simpa only [Function.iterate_succ_apply'] using h
    exact tendsto_nhds_unique
      ((continuousAt_opWSym_of_r2Nonneg hθ hx₁_nn).tendsto.comp ht0) ht1
  have hx1_ge1 : 1 ≤ x₁ := by
    rcases isFixedPt_of_sq_le_cases hθ hL hsq h5_of_eq hx₁_pos_pair hx₁_fix with
        ⟨x', hx'_ge1, hpair⟩ | hpair | hpair
    · linarith [congr_arg Prod.fst hpair]
    · exfalso
      have e1 := congr_arg Prod.fst hpair; have e2 := congr_arg Prod.snd hpair
      rw [asymFixedPt1_def] at e1 e2; dsimp only at e1 e2; linarith
    · exfalso
      have e1 := congr_arg Prod.fst hpair; have e2 := congr_arg Prod.snd hpair
      rw [asymFixedPt2_def] at e1 e2; dsimp only at e1 e2; linarith
  have ht2_lt_x1 : asymFixedPtT2 θ L < x₁ := ht2_lt1.trans_le hx1_ge1
  have hp2_se_x1 : Dynamics.SouthEastLE (asymFixedPt2 θ L) (x₁, x₁) := by
    have hb := proposition1_a hθ hL hx₁_nn hx₁_fix
    rw [hell_eq, asymFixedPt2_def] at hb; dsimp only at hb
    rw [Dynamics.southEastLE_iff, asymFixedPt2_def]; exact ⟨hb.1, hb.2.1⟩
  have hp2_ne_x1 : asymFixedPt2 θ L ≠ (x₁, x₁) := fun h ↦ by
    have e1 := congr_arg Prod.fst h; rw [asymFixedPt2_def] at e1; dsimp only at e1; linarith
  have hx1_lt_t1 : x₁ < asymFixedPtT1 θ L := by
    have hstr := (lemma8_strictSouthEast hθ hL hp2_pos hx₁_pos_pair hp2_se_x1 hp2_ne_x1).2
    rw [hx₁_fix.eq, hp2_fix.eq, asymFixedPt2_def] at hstr; dsimp only at hstr; exact hstr
  have hpos_nn : ∀ z ∈ R2Pos, z ∈ R2Nonneg := fun z hz ↦
    (mem_r2Nonneg_iff _).mpr ⟨((mem_r2Pos_iff _).mp hz).1.le, ((mem_r2Pos_iff _).mp hz).2.le⟩
  have hrect_pos : Icc (asymFixedPt2 θ L).1 (x₁, x₁).1 ×ˢ
      Icc (x₁, x₁).2 (asymFixedPt2 θ L).2 ⊆ R2Pos := fun z ⟨hz1, hz2⟩ ↦ by
    rw [asymFixedPt2_def] at hz1 hz2; dsimp only [mem_Icc] at hz1 hz2
    exact (mem_r2Pos_iff _).mpr ⟨ht2.trans_le hz1.1, hx₁_pos.trans_le hz2.1⟩
  have hopen_basin : Ioo (asymFixedPtT2 θ L) x₁ ×ˢ Ioo x₁ (asymFixedPtT1 θ L) ⊆
      Dynamics.discreteBasin (opWSym θ L) (asymFixedPt2 θ L) := by
    rcases Dynamics.Ioo_prod_subset_discreteBasin_or_of_isCompetitiveOn hp2_se_x1
      (fun z hz ↦
        (continuousAt_opWSym_of_r2Nonneg hθ (hpos_nn z (hrect_pos hz))).continuousWithinAt)
      (fun u hu v hv huv ↦ lemma8_isCompetitiveOn hθ hL (hrect_pos hu) (hrect_pos hv) huv)
      hp2_fix hx₁_fix (fun z hz hz_fix ↦ by
        rcases isFixedPt_of_sq_le_cases hθ hL hsq h5_of_eq (hrect_pos hz) hz_fix with
            ⟨x', _, rfl⟩ | rfl | rfl
        · exact Or.inr (tendsto_nhds_unique
            (tendsto_const_nhds.congr fun n ↦ (hz_fix.iterate n).symm)
            (hdiag_tend (x', x') ((mem_setMZero_iff _).mpr ⟨hrect_pos hz, rfl⟩)))
        · exfalso; have hz1 := hz.1.2; rw [asymFixedPt1_def] at hz1; dsimp only at hz1; linarith
        · exact Or.inl rfl) with hbas2 | hbas1
    · simpa only [asymFixedPt2_def] using hbas2
    · exfalso
      let m : ℝ × ℝ := ((asymFixedPtT2 θ L + x₁) / 2, (x₁ + asymFixedPtT1 θ L) / 2)
      have hm_rect : m ∈ Ioo (asymFixedPt2 θ L).1 (x₁, x₁).1 ×ˢ
          Ioo (x₁, x₁).2 (asymFixedPt2 θ L).2 := by
        rw [asymFixedPt2_def]; dsimp only [m, mem_prod, mem_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hm_mneg : m ∈ MNeg := (mem_mNeg_iff _).mpr
        ⟨(mem_r2Pos_iff _).mpr ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩,
         by dsimp only [m]; linarith⟩
      exact not_tendsto_diag_of_sq_le hθ hL h5_of_eq hx1_ge1 hx₁_fix hm_mneg
        (Dynamics.mem_discreteBasin_iff.mp (hbas1 hm_rect))
  let f : ℕ → ℝ × ℝ := fun n ↦ (opWSym θ L)^[n] v₀
  have hnot_diag : ¬ Tendsto f atTop (nhds (x₁, x₁)) :=
    not_tendsto_diag_of_sq_le hθ hL h5_of_eq hx1_ge1 hx₁_fix hv₀
  rw [Metric.tendsto_atTop] at hnot_diag; push Not at hnot_diag
  obtain ⟨ε, hε, hex⟩ := hnot_diag
  choose g hg_ge hg_dist using hex
  let ψ : ℕ → ℕ := Nat.rec (g 1) (fun _ prev ↦ g (prev + 1))
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hg_ge (ψ k + 1))
  have hψ_pos : ∀ k : ℕ, 1 ≤ ψ k := fun k ↦ by
    induction k with
    | zero => exact hg_ge 1
    | succ k ih => exact ih.trans (hψ_mono (Nat.lt_succ_self k)).le
  have hψ_dist : ∀ k : ℕ, ε ≤ dist (f (ψ k)) (x₁, x₁) := fun k ↦ by
    cases k <;> exact hg_dist _
  have hψ_box : ∀ k : ℕ, f (ψ k) ∈ Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L := fun k ↦ by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (hψ_pos k))
    have hs := ellSeq_sandwich hθ hL hv₀.1 m; have hb := ellSeq_bounds hθ hL m
    dsimp only [f]; rw [hm]
    exact ⟨⟨hb.1.trans hs.1.le, hs.2.1.le.trans hb.2.2⟩,
      ⟨hb.1.trans hs.2.2.1.le, hs.2.2.2.le.trans hb.2.2⟩⟩
  obtain ⟨zStar, _, τ, hτ_mono, hsub_tend⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hψ_box
  let σ : ℕ → ℕ := fun k ↦ ψ (τ k)
  have hσ_mono : StrictMono σ := hψ_mono.comp hτ_mono
  have hσ_pos : ∀ k : ℕ, 1 ≤ σ k := fun k ↦ hψ_pos (τ k)
  have hzStar_dist : ε ≤ dist zStar (x₁, x₁) :=
    ge_of_tendsto' ((Continuous.dist continuous_id continuous_const).continuousAt.tendsto.comp
      hsub_tend) fun k ↦ by dsimp only [Function.comp_apply]; exact hψ_dist (τ k)
  have hzStar_ne_x1 : zStar ≠ (x₁, x₁) := fun h ↦ by rw [h, dist_self] at hzStar_dist; linarith
  have hcomp_nn := lemma8_isCompetitiveOn_r2Nonneg hθ hL
  have hv₀_pos := (mem_r2Pos_iff _).mp hv₀.1
  have hb₀_pos : (v₀.2, v₀.2) ∈ R2Pos := (mem_r2Pos_iff _).mpr ⟨hv₀_pos.2, hv₀_pos.2⟩
  have hb₀_mz : (v₀.2, v₀.2) ∈ setMZero := (mem_setMZero_iff _).mpr ⟨hb₀_pos, rfl⟩
  have hf_le_diag : ∀ n : ℕ, Dynamics.SouthEastLE (f n) ((opWSym θ L)^[n] (v₀.2, v₀.2)) :=
    fun n ↦ by
      induction n with
      | zero => exact Dynamics.southEastLE_iff.mpr ⟨hv₀.2.le, le_rfl⟩
      | succ n ih =>
        dsimp only [f] at ih ⊢; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hcomp_nn (hpos_nn _ ((mapsTo_opWSym_R2Pos hθ hL).iterate n hv₀.1))
          (hpos_nn _ ((mapsTo_opWSym_R2Pos hθ hL).iterate n hb₀_pos)) ih
  have hdiag_sub := (hdiag_tend (v₀.2, v₀.2) hb₀_mz).comp hσ_mono.tendsto_atTop
  have hzStar_se_x1 : Dynamics.SouthEastLE zStar (x₁, x₁) := Dynamics.southEastLE_iff.mpr
    ⟨le_of_tendsto_of_tendsto' (continuous_fst.continuousAt.tendsto.comp hsub_tend)
       (continuous_fst.continuousAt.tendsto.comp hdiag_sub)
       (fun k ↦ (Dynamics.southEastLE_iff.mp (hf_le_diag (σ k))).1),
     le_of_tendsto_of_tendsto' (continuous_snd.continuousAt.tendsto.comp hdiag_sub)
       (continuous_snd.continuousAt.tendsto.comp hsub_tend)
       (fun k ↦ (Dynamics.southEastLE_iff.mp (hf_le_diag (σ k))).2)⟩
  have hpred_atTop : Tendsto (fun k : ℕ ↦ σ k - 1) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨B + 1, fun k hk ↦ by
      have hle : k ≤ σ k := hσ_mono.id_le k; omega⟩
  have hell_sub : Tendsto (fun k : ℕ ↦ ellSeq θ L (σ k - 1)) atTop (nhds (asymFixedPt2 θ L)) :=
    (hell_eq ▸ htell.1).comp hpred_atTop
  have hell_le_f : ∀ k : ℕ, Dynamics.SouthEastLE (ellSeq θ L (σ k - 1)) (f (σ k)) := fun k ↦ by
    have hs := ellSeq_sandwich hθ hL hv₀.1 (σ k - 1)
    dsimp only [f]; rw [← Nat.sub_add_cancel (hσ_pos k)]
    exact Dynamics.southEastLE_iff.mpr ⟨hs.1.le, hs.2.2.2.le⟩
  have hp2_se_zStar : Dynamics.SouthEastLE (asymFixedPt2 θ L) zStar := Dynamics.southEastLE_iff.mpr
    ⟨le_of_tendsto_of_tendsto' (continuous_fst.continuousAt.tendsto.comp hell_sub)
       (continuous_fst.continuousAt.tendsto.comp hsub_tend)
       (fun k ↦ (Dynamics.southEastLE_iff.mp (hell_le_f k)).1),
     le_of_tendsto_of_tendsto' (continuous_snd.continuousAt.tendsto.comp hsub_tend)
       (continuous_snd.continuousAt.tendsto.comp hell_sub)
       (fun k ↦ (Dynamics.southEastLE_iff.mp (hell_le_f k)).2)⟩
  have hzStar_pos : zStar ∈ R2Pos := by
    have h1 := (Dynamics.southEastLE_iff.mp hp2_se_zStar).1
    have h2 := (Dynamics.southEastLE_iff.mp hzStar_se_x1).2
    rw [asymFixedPt2_def] at h1; dsimp only at h1 h2
    exact (mem_r2Pos_iff _).mpr ⟨ht2.trans_le h1, hx₁_pos.trans_le h2⟩
  have hWz_lt : (opWSym θ L zStar).1 < x₁ ∧ x₁ < (opWSym θ L zStar).2 := by
    have hstr := lemma8_strictSouthEast hθ hL hzStar_pos hx₁_pos_pair hzStar_se_x1 hzStar_ne_x1
    rw [hx₁_fix.eq] at hstr; exact ⟨hstr.1, hstr.2⟩
  have hWz_ge : asymFixedPtT2 θ L ≤ (opWSym θ L zStar).1 ∧
      (opWSym θ L zStar).2 ≤ asymFixedPtT1 θ L := by
    have hle := lemma8_isCompetitiveOn hθ hL hp2_pos hzStar_pos hp2_se_zStar
    rw [hp2_fix.eq, asymFixedPt2_def] at hle; exact Dynamics.southEastLE_iff.mp hle
  let u : ℝ × ℝ := (((opWSym θ L zStar).1 + x₁) / 2, (x₁ + (opWSym θ L zStar).2) / 2)
  have hu_rect : u ∈ Ioo (asymFixedPtT2 θ L) x₁ ×ˢ Ioo x₁ (asymFixedPtT1 θ L) := by
    dsimp only [u, mem_prod, mem_Ioo]
    exact ⟨⟨by linarith [hWz_ge.1, hWz_lt.1], by linarith [hWz_lt.1]⟩,
      ⟨by linarith [hWz_lt.2], by linarith [hWz_lt.2, hWz_ge.2]⟩⟩
  have hu_pos : u ∈ R2Pos := (mem_r2Pos_iff _).mpr
    ⟨ht2.trans hu_rect.1.1, hx₁_pos.trans hu_rect.2.1⟩
  have hu_tend : Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] u) atTop (nhds (asymFixedPt2 θ L)) :=
    Dynamics.mem_discreteBasin_iff.mp (hopen_basin hu_rect)
  have hnext_tend : Tendsto (fun k : ℕ ↦ f (σ k + 1)) atTop (nhds (opWSym θ L zStar)) := by
    have h1 :=
      (continuousAt_opWSym_of_r2Nonneg (L := L) hθ (hpos_nn zStar hzStar_pos)).tendsto.comp
        hsub_tend
    simpa only [f, Function.comp_def, Function.iterate_succ_apply'] using h1
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (((continuous_fst.continuousAt.tendsto.comp hnext_tend).eventually
        (gt_mem_nhds (by dsimp only [u]; linarith [hWz_lt.1] : (opWSym θ L zStar).1 < u.1))).and
      ((continuous_snd.continuousAt.tendsto.comp hnext_tend).eventually
        (lt_mem_nhds (by dsimp only [u]; linarith [hWz_lt.2] : u.2 < (opWSym θ L zStar).2))))
  have hfK_se_u : Dynamics.SouthEastLE (f (σ K + 1)) u :=
    Dynamics.southEastLE_iff.mpr ⟨(hK K le_rfl).1.le, (hK K le_rfl).2.le⟩
  have hlower_iter : ∀ n : ℕ,
      Dynamics.SouthEastLE (ellSeq θ L (n + σ K)) ((opWSym θ L)^[n] (f (σ K + 1))) := fun n ↦ by
    induction n with
    | zero =>
      rw [zero_add, Function.iterate_zero_apply]
      have hs := ellSeq_sandwich hθ hL hv₀.1 (σ K)
      exact Dynamics.southEastLE_iff.mpr ⟨hs.1.le, hs.2.2.2.le⟩
    | succ n ih =>
      rw [Nat.succ_add, ellSeq_succ, Function.iterate_succ_apply']
      exact hcomp_nn ((mem_r2Nonneg_iff _).mpr ⟨(ellSeq_bounds hθ hL _).1,
          (ellSeq_bounds hθ hL _).1.trans (ellSeq_bounds hθ hL _).2.1.le⟩)
        (hpos_nn _ ((mapsTo_opWSym_R2Pos hθ hL).iterate n
          ((mapsTo_opWSym_R2Pos hθ hL).iterate (σ K + 1) hv₀.1))) ih
  have hupper_iter : ∀ n : ℕ,
      Dynamics.SouthEastLE ((opWSym θ L)^[n] (f (σ K + 1))) ((opWSym θ L)^[n] u) := fun n ↦ by
    induction n with
    | zero => exact hfK_se_u
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hcomp_nn (hpos_nn _ ((mapsTo_opWSym_R2Pos hθ hL).iterate n
          ((mapsTo_opWSym_R2Pos hθ hL).iterate (σ K + 1) hv₀.1)))
        (hpos_nn _ ((mapsTo_opWSym_R2Pos hθ hL).iterate n hu_pos)) ih
  have hell_shift : Tendsto (fun n : ℕ ↦ ellSeq θ L (n + σ K)) atTop
      (nhds (asymFixedPt2 θ L)) :=
    (tendsto_add_atTop_iff_nat (f := ellSeq θ L) (σ K)).mpr (hell_eq ▸ htell.1)
  have hc1 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (continuous_fst.continuousAt.tendsto.comp hell_shift)
    (continuous_fst.continuousAt.tendsto.comp hu_tend)
    (fun n ↦ (Dynamics.southEastLE_iff.mp (hlower_iter n)).1)
    (fun n ↦ (Dynamics.southEastLE_iff.mp (hupper_iter n)).1)
  have hc2 := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (continuous_snd.continuousAt.tendsto.comp hu_tend)
    (continuous_snd.continuousAt.tendsto.comp hell_shift)
    (fun n ↦ (Dynamics.southEastLE_iff.mp (hupper_iter n)).2)
    (fun n ↦ (Dynamics.southEastLE_iff.mp (hlower_iter n)).2)
  have hshift_tend : Tendsto (fun n : ℕ ↦ f (n + (σ K + 1))) atTop
      (nhds (asymFixedPt2 θ L)) := by
    simpa only [f, Function.iterate_add_apply] using hc1.prodMk_nhds hc2
  exact (tendsto_add_atTop_iff_nat (f := f) (σ K + 1)).mp hshift_tend

/-! #### Parameter Region $A_{1,4}$ Structure and Basin Classification -/

private lemma regionA14_params {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    5 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4 ∧
      ((0 < θ ∧ θ ≤ 17 ∧ 0 < L) ∨ (17 < θ ∧ 0 < L ∧ (L < LHat1 θ ∨ LHat2 θ < L))) := by
  have h17_9 := seventeen_lt_nine_add_eight_sqrt_two
  rw [mem_regionA14_iff] at hp
  have hθ5 : 5 < θ := by rcases hp with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> linarith
  have h4L : 4 * (θ - 1) < L := by rcases hp with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  have hLsq : L < (θ + 3) ^ 2 / 4 := by
    rcases hp with ⟨_, h, _, _⟩ | ⟨_, h, h9⟩
    · exact h
    · exact h.trans (LHat1_lt_sq_add_three_div_four h9)
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨hθ5, h4L, hLsq, ?_⟩
  rcases le_or_gt θ 17 with h17 | h17
  · exact Or.inl ⟨hθ0, h17, hL0⟩
  · refine Or.inr ⟨h17, hL0, Or.inl ?_⟩
    rcases hp with ⟨_, h, _, h9⟩ | ⟨_, h, _⟩
    · rcases eq_or_lt_of_le h9 with rfl | h9lt
      · rwa [LHat1_at_nine_add_eight_sqrt_two]
      · exact h.trans (sq_add_three_div_four_lt_LHat1 h17.le h9lt)
    · exact h

private lemma regionA14_fixedPts {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    ∃ x₁ : ℝ,
      asymFixedPtT4 θ L < x₁ ∧ x₁ < 1 ∧
      asymFixedPt2 θ L ∈ MNeg ∧ IsFixedPt (opWSym θ L) (asymFixedPt2 θ L) ∧
      asymFixedPt4 θ L ∈ MNeg ∧ IsFixedPt (opWSym θ L) (asymFixedPt4 θ L) ∧
      asymFixedPtT2 θ L < asymFixedPtT4 θ L ∧ asymFixedPtT3 θ L < asymFixedPtT1 θ L ∧
      IsFixedPt (opWSym θ L) (x₁, x₁) ∧
      (∀ q ∈ R2Pos, IsFixedPt (opWSym θ L) q → q.1 = q.2 → q = (x₁, x₁)) ∧
      (∀ q ∈ R2Pos, IsFixedPt (opWSym θ L) q → q.1 ≤ q.2 →
        q = (x₁, x₁) ∨ q = asymFixedPt2 θ L ∨ q = asymFixedPt4 θ L) := by
  obtain ⟨hθ5, h4L, hLsq, hcase1⟩ := regionA14_params hp
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨x₁, hx₁_pos, hx₁_set⟩ := fixedPoints_diagMapF_Ioi_case1 hcase1
  have hx₁_diag : IsFixedPt (diagMapF θ L) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} by rw [hx₁_set]; simp).2
  have hx₁_fix : IsFixedPt (opWSym θ L) (x₁, x₁) :=
    (isFixedPt_opWSym_diag_iff θ L x₁).mpr hx₁_diag
  have hsym_uniq : ∀ q ∈ R2Pos, IsFixedPt (opWSym θ L) q → q.1 = q.2 → q = (x₁, x₁) := by
    intro q hq_pos hq_fix hq_eq
    have hq1_pos : 0 < q.1 := ((mem_r2Pos_iff _).mp hq_pos).1
    have hq_pair : q = (q.1, q.1) := Prod.ext rfl hq_eq.symm
    rw [hq_pair] at hq_fix
    have hqd : q.1 ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF θ L) x} :=
      ⟨hq1_pos, (isFixedPt_opWSym_diag_iff θ L q.1).mp hq_fix⟩
    rw [hx₁_set, mem_singleton_iff] at hqd
    exact hq_pair.trans (by rw [hqd])
  obtain ⟨ht2, ht2_1, ht1_1, h12, hsum12, _, hf2⟩ := asym_pair12_props hL0 h4L.le (Or.inl hθ5)
  obtain ⟨ht4, ht4_1, ht3_1, ht31, ht24, h34, _, hf4⟩ := asym_pair34_props hθ5 h4L hLsq
  have hp2_mneg : asymFixedPt2 θ L ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr
      ⟨ht2, by rw [asymFixedPt2_def]; dsimp only; linarith⟩,
      by rw [asymFixedPt2_def]; dsimp only; linarith⟩
  have hp4_mneg : asymFixedPt4 θ L ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr
      ⟨ht4, by rw [asymFixedPt4_def]; dsimp only; linarith⟩,
      by rw [asymFixedPt4_def]; dsimp only; linarith⟩
  have hp4_branch : ∃ u₄ v₄ : ℝ, 0 < u₄ ∧ 0 < v₄ ∧ u₄ * v₄ = 1 ∧
      asymFixedPt4 θ L = (u₄ ^ 2, v₄ ^ 2) ∧
      (u₄ + v₄) ^ 2 - Real.sqrt L * (u₄ + v₄) + (θ - 1) = 0 := by
    rcases (isFixedPt_opWSym_mem_r2Pos_iff hθ0 hL0 (asymFixedPt4 θ L)).mp
        ⟨hp4_mneg.1, hf4⟩ with ⟨u, _, heq, _⟩ | ⟨u₄, v₄, hu₄, hv₄, _, huv4, heq4, hq4⟩
    · exfalso
      have e1 := congr_arg Prod.fst heq; have e2 := congr_arg Prod.snd heq
      rw [asymFixedPt4_def] at e1 e2; dsimp only at e1 e2; linarith
    · exact ⟨u₄, v₄, hu₄, hv₄, huv4, heq4, hq4⟩
  obtain ⟨u₄, v₄, hu₄, hv₄, huv4, heq4, hq4⟩ := hp4_branch
  have hu₄_sq : u₄ ^ 2 = asymFixedPtT4 θ L := (congr_arg Prod.fst heq4).symm
  have hv₄_sq : v₄ ^ 2 = asymFixedPtT3 θ L := (congr_arg Prod.snd heq4).symm
  have hu₄_lt1 : u₄ < 1 := by nlinarith only [hu₄, hu₄_sq, ht4_1]
  let P : ℝ → ℝ := fun w ↦ 2 * w ^ 3 - Real.sqrt L * w ^ 2 + (1 + θ) * w - Real.sqrt L
  have huP : u₄ * P u₄ = u₄ ^ 4 - 1 := by
    dsimp [P]
    linear_combination u₄ ^ 2 * hq4 - (2 * u₄ ^ 2 + u₄ * v₄ + 1 - Real.sqrt L * u₄) * huv4
  have hPu : P u₄ < 0 := by
    have hu4_sq_lt1 : u₄ ^ 2 < 1 := by nlinarith only [hu₄, hu₄_lt1]
    have hu4_lt : u₄ ^ 4 < 1 := by nlinarith only [hu4_sq_lt1, sq_nonneg u₄]
    nlinarith only [hu₄, huP, hu4_lt]
  have hP1 : 0 < P 1 := by
    have hsL := Real.sqrt_pos.mpr hL0; have hsL2 := Real.sq_sqrt hL0.le
    have : 2 * Real.sqrt L < θ + 3 := by nlinarith only [hθ5, hLsq, hsL, hsL2]
    dsimp [P]; linarith
  obtain ⟨u₁, hu₁_mem, hu₁_root⟩ :=
    intermediate_value_Icc hu₄_lt1.le (by fun_prop : Continuous P).continuousOn ⟨hPu.le, hP1.le⟩
  have hu₁_gt : u₄ < u₁ := lt_of_le_of_ne hu₁_mem.1 fun h ↦ by rw [← h] at hu₁_root; linarith
  have hu₁_lt1 : u₁ < 1 := lt_of_le_of_ne hu₁_mem.2 fun h ↦ by rw [h] at hu₁_root; linarith
  have hu₁_pos : 0 < u₁ := hu₄.trans hu₁_gt
  have hu₁_fix := (isFixedPt_opWSym_mem_r2Pos_iff hθ0 hL0 (u₁ ^ 2, u₁ ^ 2)).mpr
    (Or.inl ⟨u₁, hu₁_pos, rfl, hu₁_root⟩)
  have hx₁_eq : x₁ = u₁ ^ 2 := congr_arg Prod.fst (hsym_uniq _ hu₁_fix.1 hu₁_fix.2 rfl).symm
  have ht4_lt_x1 : asymFixedPtT4 θ L < x₁ := by rw [← hu₄_sq, hx₁_eq]; nlinarith only [hu₄, hu₁_gt]
  have hx1_lt_1 : x₁ < 1 := by rw [hx₁_eq]; nlinarith only [hu₁_pos, hu₁_lt1]
  refine ⟨x₁, ht4_lt_x1, hx1_lt_1, hp2_mneg, hf2, hp4_mneg, hf4, ht24, ht31, hx₁_fix,
    hsym_uniq, fun q hq_pos hq_fix hq_le ↦ ?_⟩
  rcases eq_or_lt_of_le hq_le with hq_eq | hq_lt
  · exact Or.inl (hsym_uniq q hq_pos hq_fix hq_eq)
  · rcases (isFixedPt_opWSym_mem_r2Pos_iff hθ0 hL0 q).mp ⟨hq_pos, hq_fix⟩ with
        ⟨u, _, rfl, _⟩ | ⟨u, v, hu, hv, _, huv1, rfl, hq⟩
    · exact False.elim (lt_irrefl _ hq_lt)
    · have hsL2 := Real.sq_sqrt hL0.le
      have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
      have hfac_uv : (2 * (u + v) - Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) *
          (2 * (u + v) - Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) = 0 := by
        linear_combination 4 * hq + hsL2 - hsD2
      have hfac_4 : (2 * (u₄ + v₄) - Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) *
          (2 * (u₄ + v₄) - Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) = 0 := by
        linear_combination 4 * hq4 + hsL2 - hsD2
      have hu4_minus : 2 * (u₄ + v₄) - Real.sqrt L + Real.sqrt (L - 4 * (θ - 1)) = 0 := by
        rcases mul_eq_zero.mp hfac_4 with hp0 | hm0
        · exfalso
          have hsum4 : u₄ ^ 2 + v₄ ^ 2 = asymFixedPtT1 θ L + asymFixedPtT2 θ L := by
            rw [hsum12, show (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2 = u₄ + v₄ by linarith]
            linear_combination -2 * huv4
          have hprod4 : u₄ ^ 2 * v₄ ^ 2 = asymFixedPtT1 θ L * asymFixedPtT2 θ L := by
            rw [h12]; linear_combination (u₄ * v₄ + 1) * huv4
          have hquad4 : (u₄ ^ 2 - asymFixedPtT1 θ L) * (u₄ ^ 2 - asymFixedPtT2 θ L) = 0 := by
            linear_combination u₄ ^ 2 * hsum4 - hprod4
          rw [hu₄_sq] at hquad4
          rcases mul_eq_zero.mp hquad4 with h1 | h2 <;> linarith [sub_eq_zero.mp ‹_›]
        · exact hm0
      rcases mul_eq_zero.mp hfac_uv with hp0 | hm0
      · have huv_sum : u ^ 2 + v ^ 2 = asymFixedPtT1 θ L + asymFixedPtT2 θ L := by
          rw [hsum12, show (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2 = u + v by linarith]
          linear_combination -2 * huv1
        have huv_prod : u ^ 2 * v ^ 2 = asymFixedPtT1 θ L * asymFixedPtT2 θ L := by
          rw [h12]; linear_combination (u * v + 1) * huv1
        have hquad_u2 : (u ^ 2 - asymFixedPtT1 θ L) * (u ^ 2 - asymFixedPtT2 θ L) = 0 := by
          linear_combination u ^ 2 * huv_sum - huv_prod
        rcases mul_eq_zero.mp hquad_u2 with hu1 | hu2
        · exfalso
          have hv2 : v ^ 2 = asymFixedPtT2 θ L := by linarith [sub_eq_zero.mp hu1, huv_sum]
          have hu2 : u ^ 2 = asymFixedPtT1 θ L := sub_eq_zero.mp hu1
          linarith [show u ^ 2 < v ^ 2 from hq_lt]
        · right; left; rw [asymFixedPt2_def]
          exact Prod.ext (sub_eq_zero.mp hu2) (by linarith [sub_eq_zero.mp hu2, huv_sum])
      · have hsum_eq : u + v = u₄ + v₄ := by linarith
        have hquad_u : (u - u₄) * (u - v₄) = 0 := by linear_combination u * hsum_eq - huv1 + huv4
        rcases mul_eq_zero.mp hquad_u with hu_eq | hv_eq
        · right; right
          have hu_val : u = u₄ := sub_eq_zero.mp hu_eq
          have hv_val : v = v₄ := by linarith [hu_val, hsum_eq]
          rw [hu_val, hv_val, ← heq4]
        · exfalso
          have hu_val : u = v₄ := sub_eq_zero.mp hv_eq
          have hv_val : v = u₄ := by linarith [hu_val, hsum_eq]
          have : v₄ ^ 2 < u₄ ^ 2 := by rw [← hu_val, ← hv_val]; exact hq_lt
          linarith [hu₄_sq, hv₄_sq]

private lemma inv_sub_nullclinePsi_sq {θ L c : ℝ} (hL : 0 < L) (h4L : 4 * (θ - 1) ≤ L)
    (hc : 0 < c) :
    1 / c ^ 2 - nullclinePsi θ L (c ^ 2) =
      (c + 1 / c - (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2) *
        (c + 1 / c - (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2) := by
  have hsL2 := Real.sq_sqrt hL.le
  have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
  rw [nullclinePsi_apply, Real.sqrt_sq hc.le]
  have h1 : 1 / c ^ 2 - (Real.sqrt L * (1 / c + c) - (1 + θ + c ^ 2)) =
      (c + 1 / c) ^ 2 - Real.sqrt L * (c + 1 / c) + (θ - 1) := by
    field_simp [hc.ne']; ring
  rw [h1]
  linear_combination (1 / 4 : ℝ) * hsD2 - (1 / 4 : ℝ) * hsL2

private lemma regionA14_xi_roots {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    let b₁ := Real.sqrt (asymFixedPtT1 θ L)
    let b₃ := Real.sqrt (asymFixedPtT3 θ L)
    1 < b₃ ∧ b₃ < b₁ ∧
      b₁ + 1 / b₁ = (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2 ∧
      b₃ + 1 / b₃ = (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2 := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨ht2, _, ht1_1, h12, _, _, hf2⟩ := asym_pair12_props hL0 h4L.le (Or.inl hθ5)
  obtain ⟨ht4, _, ht3_1, ht31, _, h34, _, hf4⟩ := asym_pair34_props hθ5 h4L hLsq
  intro b₁ b₃
  have hb₁_sq : b₁ ^ 2 = asymFixedPtT1 θ L := Real.sq_sqrt (by linarith)
  have hb₃_sq : b₃ ^ 2 = asymFixedPtT3 θ L := Real.sq_sqrt (by linarith)
  have hb₁_nn : 0 ≤ b₁ := Real.sqrt_nonneg _; have hb₃_nn : 0 ≤ b₃ := Real.sqrt_nonneg _
  have hb₃_gt1 : 1 < b₃ := by nlinarith only [hb₃_nn, hb₃_sq, ht3_1]
  have hb₃_lt_b₁ : b₃ < b₁ := by nlinarith only [hb₁_nn, hb₃_nn, hb₁_sq, hb₃_sq, ht31]
  have hb₁_pos : 0 < b₁ := by linarith
  have hb₃_pos : 0 < b₃ := by linarith
  have hp2_null : (asymFixedPt2 θ L).1 = nullclinePsi θ L (asymFixedPt2 θ L).2 := by
    have hm : asymFixedPt2 θ L ∈ {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} :=
      ⟨(mem_r2Pos_iff _).mpr ⟨ht2, by rw [asymFixedPt2_def]; dsimp only; linarith⟩, hf2⟩
    rw [proposition6_part3 hθ0 hL0] at hm; exact hm.2.1
  have hp4_null : (asymFixedPt4 θ L).1 = nullclinePsi θ L (asymFixedPt4 θ L).2 := by
    have hm : asymFixedPt4 θ L ∈ {z ∈ R2Pos | IsFixedPt (opWSym θ L) z} :=
      ⟨(mem_r2Pos_iff _).mpr ⟨ht4, by rw [asymFixedPt4_def]; dsimp only; linarith⟩, hf4⟩
    rw [proposition6_part3 hθ0 hL0] at hm; exact hm.2.1
  rw [asymFixedPt2_def] at hp2_null; dsimp only at hp2_null
  rw [asymFixedPt4_def] at hp4_null; dsimp only at hp4_null
  have ht2_inv : asymFixedPtT2 θ L = 1 / asymFixedPtT1 θ L := by
    rw [eq_div_iff (by linarith)]; linarith [h12]
  have ht4_inv : asymFixedPtT4 θ L = 1 / asymFixedPtT3 θ L := by
    rw [eq_div_iff (by linarith)]; linarith [h34]
  have hr1 := inv_sub_nullclinePsi_sq hL0 h4L.le hb₁_pos
  rw [hb₁_sq, ← ht2_inv, hp2_null, sub_self] at hr1
  have hr3 := inv_sub_nullclinePsi_sq hL0 h4L.le hb₃_pos
  rw [hb₃_sq, ← ht4_inv, hp4_null, sub_self] at hr3
  have hsD_pos : 0 < Real.sqrt (L - 4 * (θ - 1)) := Real.sqrt_pos.mpr (by linarith)
  have hsum_lt : b₃ + 1 / b₃ < b₁ + 1 / b₁ := by
    have hid : (b₁ + 1 / b₁) - (b₃ + 1 / b₃) =
        (b₁ - b₃) * (b₁ * b₃ - 1) / (b₁ * b₃) := by field_simp [hb₁_pos.ne', hb₃_pos.ne']; ring
    have hpos : 0 < (b₁ - b₃) * (b₁ * b₃ - 1) / (b₁ * b₃) :=
      div_pos (mul_pos (by linarith) (by nlinarith only [hb₃_gt1, hb₃_lt_b₁]))
        (mul_pos hb₁_pos hb₃_pos)
    linarith
  rcases mul_eq_zero.mp hr1.symm with h1a | h1b <;>
    rcases mul_eq_zero.mp hr3.symm with h3a | h3b
  · exfalso; linarith [sub_eq_zero.mp h1a, sub_eq_zero.mp h3a]
  · exact ⟨hb₃_gt1, hb₃_lt_b₁, sub_eq_zero.mp h1a, sub_eq_zero.mp h3b⟩
  · exfalso; linarith [sub_eq_zero.mp h1b, sub_eq_zero.mp h3a]
  · exfalso; linarith [sub_eq_zero.mp h1b, sub_eq_zero.mp h3b]

private lemma regionA14_nullclineSEAbove_bounds {θ L : ℝ} (hp : (θ, L) ∈ regionA14)
    {z : ℝ × ℝ} (hz_mneg : z ∈ MNeg) (hse : Dynamics.SouthEastLE (opWSym θ L z) z) :
    asymFixedPtT3 θ L ≤ z.2 ∧ z.2 ≤ asymFixedPtT1 θ L ∧ 1 / z.2 ≤ z.1 := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨_, _, ht3_1, ht31, _, _, _, _⟩ := asym_pair34_props hθ5 h4L hLsq
  have hsL := Real.sqrt_pos.mpr hL0
  have hz_above : z ∈ nullclineSEAbove θ L := by
    rw [proposition6_part2 hθ0 hL0]; exact ⟨hz_mneg.1, hse⟩
  obtain ⟨hz_pos, hx_le_psi, hpsi_le_y⟩ := (mem_nullclineSEAbove_iff θ L z).mp hz_above
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hz_pos
  have hxy : z.1 < z.2 := hz_mneg.2
  let a := Real.sqrt z.1; let b := Real.sqrt z.2
  have ha : 0 < a := Real.sqrt_pos.mpr hx; have hb : 0 < b := Real.sqrt_pos.mpr hy
  have ha2 : a ^ 2 = z.1 := Real.sq_sqrt hx.le; have hb2 : b ^ 2 = z.2 := Real.sq_sqrt hy.le
  have hab_lt : a < b := by nlinarith only [ha, hb, ha2, hb2, hxy]
  have hsum_psi : z.1 + nullclinePsi θ L z.1 ≤ z.2 + nullclinePsi θ L z.2 := by linarith
  rw [nullclinePsi_apply, nullclinePsi_apply] at hsum_psi
  have hmul_le : Real.sqrt L * (1 / a + a) ≤ Real.sqrt L * (1 / b + b) := by
    dsimp only [a, b]; linarith only [hsum_psi]
  have hab_sum_le : a + 1 / a ≤ b + 1 / b := by
    linarith only [le_of_mul_le_mul_left hmul_le hsL]
  have hab_ge1 : 1 ≤ a * b := by
    have hid : (b + 1 / b) - (a + 1 / a) = (b - a) * (a * b - 1) / (a * b) := by
      field_simp [ha.ne', hb.ne']; ring
    have hnn : 0 ≤ (b - a) * (a * b - 1) / (a * b) := by linarith only [hid, hab_sum_le]
    have hnum_nn : 0 ≤ (b - a) * (a * b - 1) :=
      (div_nonneg_iff.mp hnn).resolve_right (not_and_of_not_right _ (not_le.mpr (mul_pos ha hb)))
        |>.1
    nlinarith only [hab_lt, hnum_nn]
  have hinv_le_x : 1 / z.2 ≤ z.1 := by
    rw [← ha2, ← hb2, div_le_iff₀ (sq_pos_of_pos hb)]; nlinarith only [hab_ge1]
  have hb_gt1 : 1 < b := by nlinarith only [ha, hb, hab_lt, hab_ge1]
  have hpsi_ge_inv : 1 / b ^ 2 - nullclinePsi θ L (b ^ 2) ≤ 0 := by rw [hb2]; linarith
  obtain ⟨hb₃_gt1, hb₃_lt_b₁, hxi1, hxi2⟩ := regionA14_xi_roots hp
  set b₁ := Real.sqrt (asymFixedPtT1 θ L); set b₃ := Real.sqrt (asymFixedPtT3 θ L)
  rw [inv_sub_nullclinePsi_sq hL0 h4L.le hb, ← hxi1, ← hxi2] at hpsi_ge_inv
  have hb_between : b₃ + 1 / b₃ ≤ b + 1 / b ∧ b + 1 / b ≤ b₁ + 1 / b₁ := by
    have hlt_xi : b₃ + 1 / b₃ < b₁ + 1 / b₁ := by
      rw [hxi1, hxi2]; linarith [Real.sqrt_pos.mpr (show 0 < L - 4 * (θ - 1) by linarith)]
    refine ⟨?_, ?_⟩ <;> (by_contra h; push Not at h)
    · linarith [mul_pos_of_neg_of_neg (by linarith : b + 1 / b - (b₁ + 1 / b₁) < 0)
        (by linarith : b + 1 / b - (b₃ + 1 / b₃) < 0)]
    · linarith [mul_pos (by linarith : 0 < b + 1 / b - (b₁ + 1 / b₁))
        (by linarith : 0 < b + 1 / b - (b₃ + 1 / b₃))]
  have hb3_le_b : b₃ ≤ b := by
    by_contra hlt; push Not at hlt
    have hid : (b₃ + 1 / b₃) - (b + 1 / b) = (b₃ - b) * (b₃ * b - 1) / (b₃ * b) := by
      field_simp [(zero_lt_one.trans hb₃_gt1).ne', hb.ne']; ring
    have hpos : 0 < (b₃ - b) * (b₃ * b - 1) / (b₃ * b) :=
      div_pos (mul_pos (by linarith) (by nlinarith only [hb₃_gt1, hb_gt1]))
        (mul_pos (zero_lt_one.trans hb₃_gt1) hb)
    linarith [hb_between.1]
  have hb_le_b1 : b ≤ b₁ := by
    by_contra hgt; push Not at hgt
    have hid : (b + 1 / b) - (b₁ + 1 / b₁) = (b - b₁) * (b * b₁ - 1) / (b * b₁) := by
      field_simp [hb.ne', (zero_lt_one.trans (hb₃_gt1.trans hb₃_lt_b₁)).ne']; ring
    have hpos : 0 < (b - b₁) * (b * b₁ - 1) / (b * b₁) :=
      div_pos (mul_pos (by linarith) (by nlinarith only [hb_gt1, hb₃_gt1, hb₃_lt_b₁]))
        (mul_pos hb (zero_lt_one.trans (hb₃_gt1.trans hb₃_lt_b₁)))
    linarith [hb_between.2]
  have hb₁_nn : 0 ≤ b₁ := Real.sqrt_nonneg _
  have hb₃_nn : 0 ≤ b₃ := Real.sqrt_nonneg _
  have hb₁_sq : b₁ ^ 2 = asymFixedPtT1 θ L := Real.sq_sqrt (by linarith)
  have hb₃_sq : b₃ ^ 2 = asymFixedPtT3 θ L := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_, hinv_le_x⟩
  · rw [← hb₃_sq, ← hb2]; nlinarith only [hb₃_nn, hb, hb3_le_b]
  · rw [← hb₁_sq, ← hb2]; nlinarith only [hb₁_nn, hb, hb_le_b1]

private lemma regionA14_eq_p4_of_seAbove_ge_p4 {θ L : ℝ} (hp : (θ, L) ∈ regionA14)
    {z : ℝ × ℝ} (hz_mneg : z ∈ MNeg) (hse : Dynamics.SouthEastLE (opWSym θ L z) z)
    (hp4_le : Dynamics.SouthEastLE (asymFixedPt4 θ L) z) :
    z = asymFixedPt4 θ L := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨ht4, _, ht3_1, _, _, _, _, hf4⟩ := asym_pair34_props hθ5 h4L hLsq
  obtain ⟨ht3_le_y, _, _⟩ := regionA14_nullclineSEAbove_bounds hp hz_mneg hse
  obtain ⟨ht4_le_x, hy_le_t3⟩ := Dynamics.southEastLE_iff.mp hp4_le
  rw [asymFixedPt4_def] at ht4_le_x hy_le_t3 ⊢
  dsimp only at ht4_le_x hy_le_t3
  have hy_eq : z.2 = asymFixedPtT3 θ L := le_antisymm hy_le_t3 ht3_le_y
  have hz_above : z ∈ nullclineSEAbove θ L := by
    rw [proposition6_part2 hθ0 hL0]; exact ⟨hz_mneg.1, hse⟩
  have hx_le_psi := ((mem_nullclineSEAbove_iff θ L z).mp hz_above).2.1
  have hp4_null : asymFixedPtT4 θ L = nullclinePsi θ L (asymFixedPtT3 θ L) := by
    have hm : asymFixedPt4 θ L ∈ {w ∈ R2Pos | IsFixedPt (opWSym θ L) w} :=
      ⟨(mem_r2Pos_iff _).mpr ⟨ht4, by rw [asymFixedPt4_def]; dsimp only; linarith⟩, hf4⟩
    rw [proposition6_part3 hθ0 hL0] at hm
    simpa [asymFixedPt4_def] using hm.2.1
  rw [hy_eq, ← hp4_null] at hx_le_psi
  exact Prod.ext (le_antisymm hx_le_psi ht4_le_x) hy_eq

private lemma regionA14_nullclineSEBelow_not_Icc {θ L : ℝ} (hp : (θ, L) ∈ regionA14)
    {z : ℝ × ℝ} (hz_mneg : z ∈ MNeg) (hse : Dynamics.SouthEastLE z (opWSym θ L z))
    (hne : z ≠ opWSym θ L z)
    (hy_ge : asymFixedPtT3 θ L ≤ z.2) (hy_le : z.2 ≤ asymFixedPtT1 θ L) : False := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨_, _, ht3_1, ht31, _, _, _, _⟩ := asym_pair34_props hθ5 h4L hLsq
  have hsL := Real.sqrt_pos.mpr hL0
  have hz_below : z ∈ nullclineSEBelow θ L := by
    rw [proposition6_part1 hθ0 hL0]; exact ⟨hz_mneg.1, hse⟩
  obtain ⟨hz_pos, hpsi_y_le_x, hy_le_psi_x⟩ := (mem_nullclineSEBelow_iff θ L z).mp hz_below
  obtain ⟨hx, hy⟩ := (mem_r2Pos_iff _).mp hz_pos
  have hxy : z.1 < z.2 := hz_mneg.2
  let a := Real.sqrt z.1; let b := Real.sqrt z.2
  have ha : 0 < a := Real.sqrt_pos.mpr hx; have hb : 0 < b := Real.sqrt_pos.mpr hy
  have ha2 : a ^ 2 = z.1 := Real.sq_sqrt hx.le; have hb2 : b ^ 2 = z.2 := Real.sq_sqrt hy.le
  have hab_lt : a < b := by nlinarith only [ha, hb, ha2, hb2, hxy]
  obtain ⟨hb₃_gt1, hb₃_lt_b₁, hxi1, hxi2⟩ := regionA14_xi_roots hp
  set b₁ := Real.sqrt (asymFixedPtT1 θ L); set b₃ := Real.sqrt (asymFixedPtT3 θ L)
  have hb₁_nn : 0 ≤ b₁ := Real.sqrt_nonneg _; have hb₃_nn : 0 ≤ b₃ := Real.sqrt_nonneg _
  have hb₁_sq : b₁ ^ 2 = asymFixedPtT1 θ L := Real.sq_sqrt (by linarith)
  have hb₃_sq : b₃ ^ 2 = asymFixedPtT3 θ L := Real.sq_sqrt (by linarith)
  have hb3_le_b : b₃ ≤ b := by nlinarith only [hb₃_nn, hb, hb₃_sq, hb2, hy_ge]
  have hb_le_b1 : b ≤ b₁ := by nlinarith only [hb₁_nn, hb, hb₁_sq, hb2, hy_le]
  have hb_gt1 : 1 < b := hb₃_gt1.trans_le hb3_le_b
  have hsum_lo : b₃ + 1 / b₃ ≤ b + 1 / b := by
    have hid : (b + 1 / b) - (b₃ + 1 / b₃) = (b - b₃) * (b * b₃ - 1) / (b * b₃) := by
      field_simp [hb.ne', (zero_lt_one.trans hb₃_gt1).ne']; ring
    have hnn : 0 ≤ (b - b₃) * (b * b₃ - 1) / (b * b₃) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith only [hb_gt1, hb₃_gt1]))
        (mul_nonneg hb.le (zero_lt_one.trans hb₃_gt1).le)
    linarith
  have hsum_hi : b + 1 / b ≤ b₁ + 1 / b₁ := by
    have hid : (b₁ + 1 / b₁) - (b + 1 / b) = (b₁ - b) * (b₁ * b - 1) / (b₁ * b) := by
      field_simp [(zero_lt_one.trans (hb₃_gt1.trans hb₃_lt_b₁)).ne', hb.ne']; ring
    have hnn : 0 ≤ (b₁ - b) * (b₁ * b - 1) / (b₁ * b) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith only [hb_gt1, hb₃_gt1, hb₃_lt_b₁]))
        (mul_nonneg (zero_lt_one.trans (hb₃_gt1.trans hb₃_lt_b₁)).le hb.le)
    linarith
  have hprod_nonpos :
      (b + 1 / b - (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2) *
        (b + 1 / b - (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2) ≤ 0 := by
    rw [← hxi1, ← hxi2]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hinv_le_psi : 1 / z.2 ≤ nullclinePsi θ L z.2 := by
    have h := inv_sub_nullclinePsi_sq hL0 h4L.le hb; rw [hb2] at h; linarith
  have hinv_le_x : 1 / z.2 ≤ z.1 := hinv_le_psi.trans hpsi_y_le_x
  have hab_ge1 : 1 ≤ a * b := by
    have h1 := hinv_le_x; rw [← ha2, ← hb2, div_le_iff₀ (sq_pos_of_pos hb)] at h1
    by_contra hlt; push Not at hlt; set p := a * b
    have hp_nn : 0 ≤ p := mul_nonneg ha.le hb.le
    have hp_sq : p ^ 2 = a ^ 2 * b ^ 2 := by dsimp only [p]; ring
    nlinarith only [hp_nn, hlt, hp_sq, h1]
  have hab_sum_le : a + 1 / a ≤ b + 1 / b := by
    have hid : (b + 1 / b) - (a + 1 / a) = (b - a) * (a * b - 1) / (a * b) := by
      field_simp [ha.ne', hb.ne']; ring
    have hnn : 0 ≤ (b - a) * (a * b - 1) / (a * b) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg ha.le hb.le)
    linarith
  have hsum_psi_le : z.1 + nullclinePsi θ L z.1 ≤ z.2 + nullclinePsi θ L z.2 := by
    have h1 : 1 / Real.sqrt z.1 + Real.sqrt z.1 ≤ 1 / Real.sqrt z.2 + Real.sqrt z.2 := by
      dsimp only [a, b] at hab_sum_le; linarith only [hab_sum_le]
    have hmul := mul_le_mul_of_nonneg_left h1 hsL.le
    rw [nullclinePsi_apply, nullclinePsi_apply]; linarith only [hmul]
  have hfix_z : z ∈ {w ∈ R2Pos | IsFixedPt (opWSym θ L) w} := by
    rw [proposition6_part3 hθ0 hL0]; exact ⟨hz_pos, by linarith, by linarith⟩
  exact hne hfix_z.2.eq.symm

private lemma nullclinePsi_lt_of_lt_le_one {θ L x₁ x₂ : ℝ} (hL : 0 < L)
    (hx₁ : 0 < x₁) (hlt : x₁ < x₂) (hx₂ : x₂ ≤ 1) :
    nullclinePsi θ L x₂ < nullclinePsi θ L x₁ := by
  let a := Real.sqrt x₁; let b := Real.sqrt x₂
  have ha : 0 < a := Real.sqrt_pos.mpr hx₁; have hb : 0 < b := Real.sqrt_pos.mpr (hx₁.trans hlt)
  have ha2 : a ^ 2 = x₁ := Real.sq_sqrt hx₁.le
  have hb2 : b ^ 2 = x₂ := Real.sq_sqrt (hx₁.trans hlt).le
  have hab_lt : a < b := by nlinarith only [ha, hb, ha2, hb2, hlt]
  have hb_le1 : b ≤ 1 := by nlinarith only [hb, hb2, hx₂]
  have hsum_lt : 1 / b + b < 1 / a + a := by
    have hid : (1 / a + a) - (1 / b + b) = (b - a) * (1 - a * b) / (a * b) := by
      field_simp [ha.ne', hb.ne']; ring
    have hpos : 0 < (b - a) * (1 - a * b) / (a * b) :=
      div_pos (mul_pos (by linarith) (by nlinarith only [ha, hab_lt, hb_le1])) (mul_pos ha hb)
    linarith
  have hmul : Real.sqrt L * (1 / Real.sqrt x₂ + Real.sqrt x₂) <
      Real.sqrt L * (1 / Real.sqrt x₁ + Real.sqrt x₁) := by
    dsimp only [a, b] at hsum_lt; exact mul_lt_mul_of_pos_left hsum_lt (Real.sqrt_pos.mpr hL)
  rw [nullclinePsi_apply, nullclinePsi_apply]; linarith only [hmul, hlt]

/-- Exact structure of the South-East basin and repulsion sets in region $A_{1,4}$:
$B^<(p_4) = B^<(p_2)$, $B^>(p_4) = \emptyset$, $R^<(p_2) = \emptyset$, and
$R^>(p_4) \subseteq R^>(p_2)$. -/
theorem regionA14_basin_structure {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    basinSEBelow (opWSym θ L) (asymFixedPt4 θ L) =
      basinSEBelow (opWSym θ L) (asymFixedPt2 θ L) ∧
    basinSEAbove (opWSym θ L) (asymFixedPt4 θ L) = ∅ ∧
    repelSEBelow (opWSym θ L) (asymFixedPt2 θ L) = ∅ ∧
    repelSEAbove (opWSym θ L) (asymFixedPt4 θ L) ⊆
      repelSEAbove (opWSym θ L) (asymFixedPt2 θ L) := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨ht2, ht2_1, ht1_1, h12, _, _, hf2⟩ := asym_pair12_props hL0 h4L.le (Or.inl hθ5)
  obtain ⟨ht4, ht4_1, ht3_1, ht31, ht24, _, _, hf4⟩ := asym_pair34_props hθ5 h4L hLsq
  have hp2_le_p4 : Dynamics.SouthEastLE (asymFixedPt2 θ L) (asymFixedPt4 θ L) := by
    rw [Dynamics.southEastLE_iff, asymFixedPt2_def, asymFixedPt4_def]
    exact ⟨ht24.le, ht31.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    simp only [mem_basinSEBelow_iff]
    refine ⟨fun ⟨hz_mneg, hstep, hne, hw_le4⟩ ↦ ⟨hz_mneg, hstep, hne, ?_⟩,
      fun ⟨hz_mneg, hstep, hne, hw_le2⟩ ↦
        ⟨hz_mneg, hstep, hne, southEastLE_trans hw_le2 hp2_le_p4⟩⟩
    have hw_mem : opWSym θ L z ∈ basinSEBelow (opWSym θ L) (asymFixedPt4 θ L) :=
      (isInvariantSet_iff _ _).mp (lemma9_invariant hθ0 hL0 hf4).1 z
        (by rw [mem_basinSEBelow_iff]; exact ⟨hz_mneg, hstep, hne, hw_le4⟩)
    obtain ⟨hw_mneg, hw_step, hw_ne, _⟩ := (mem_basinSEBelow_iff _ _ _).mp hw_mem
    obtain ⟨hw1_le_t4, ht3_le_w2⟩ := Dynamics.southEastLE_iff.mp hw_le4
    rw [asymFixedPt4_def] at hw1_le_t4 ht3_le_w2
    dsimp only at hw1_le_t4 ht3_le_w2
    have ht1_lt_w2 : asymFixedPtT1 θ L < (opWSym θ L z).2 := by
      by_contra hle; push Not at hle
      exact regionA14_nullclineSEBelow_not_Icc hp hw_mneg hw_step hw_ne ht3_le_w2 hle
    have hw_below : opWSym θ L z ∈ nullclineSEBelow θ L := by
      rw [proposition6_part1 hθ0 hL0]; exact ⟨hw_mneg.1, hw_step⟩
    have hw2_le_psi := ((mem_nullclineSEBelow_iff θ L _).mp hw_below).2.2
    have hp2_null : asymFixedPtT1 θ L = nullclinePsi θ L (asymFixedPtT2 θ L) := by
      have hm : asymFixedPt2 θ L ∈ {w ∈ R2Pos | IsFixedPt (opWSym θ L) w} :=
        ⟨(mem_r2Pos_iff _).mpr ⟨ht2, by rw [asymFixedPt2_def]; dsimp only; linarith⟩, hf2⟩
      rw [proposition6_part3 hθ0 hL0] at hm
      simpa [asymFixedPt2_def] using hm.2.2
    have hpsi_lt : nullclinePsi θ L (asymFixedPtT2 θ L) < nullclinePsi θ L (opWSym θ L z).1 := by
      linarith
    have hw1_pos : 0 < (opWSym θ L z).1 := ((mem_r2Pos_iff _).mp hw_mneg.1).1
    have hw1_lt_t2 : (opWSym θ L z).1 < asymFixedPtT2 θ L := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq] at hpsi_lt; exact lt_irrefl _ hpsi_lt
      · exact lt_irrefl _ (hpsi_lt.trans
          (nullclinePsi_lt_of_lt_le_one hL0 ht2 hlt (hw1_le_t4.trans ht4_1.le)))
    rw [Dynamics.southEastLE_iff, asymFixedPt2_def]
    exact ⟨hw1_lt_t2.le, ht1_lt_w2.le⟩
  · ext z
    simp only [mem_basinSEAbove_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hz_mneg, hp4_le_w, hw_le_z, hw_ne⟩
    have hz_eq := regionA14_eq_p4_of_seAbove_ge_p4 hp hz_mneg hw_le_z
      (southEastLE_trans hp4_le_w hw_le_z)
    rw [hz_eq] at hw_ne
    exact hw_ne hf4.eq
  · ext z
    simp only [mem_repelSEBelow_iff, mem_empty_iff_false, iff_false]
    rintro ⟨hz_mneg, hw_le_z, hw_ne, hz_le2⟩
    obtain ⟨_, hy_le_t1, hinv_le_x⟩ := regionA14_nullclineSEAbove_bounds hp hz_mneg hw_le_z
    obtain ⟨hx_le_t2, ht1_le_y⟩ := Dynamics.southEastLE_iff.mp hz_le2
    rw [asymFixedPt2_def] at hx_le_t2 ht1_le_y
    dsimp only at hx_le_t2 ht1_le_y
    have hy_eq : z.2 = asymFixedPtT1 θ L := le_antisymm hy_le_t1 ht1_le_y
    have ht2_inv : 1 / asymFixedPtT1 θ L = asymFixedPtT2 θ L := by
      rw [div_eq_iff (by linarith)]; linarith [h12]
    rw [hy_eq, ht2_inv] at hinv_le_x
    have hz_eq : z = asymFixedPt2 θ L := by
      rw [asymFixedPt2_def]; exact Prod.ext (le_antisymm hx_le_t2 hinv_le_x) hy_eq
    rw [hz_eq] at hw_ne
    exact hw_ne hf2.eq
  · intro z hz
    rw [mem_repelSEAbove_iff] at hz ⊢
    exact ⟨hz.1, southEastLE_trans hp2_le_p4 hz.2.1, hz.2.2⟩

/-- Theorem 5(3) (lines 1514–1515, repaired by excluding $R^>(p_4)$, which converges
to the symmetric fixed point in $M_0$; see `erratum_theorem5_A14_counterexamples`): for
$(\theta, L) \in A_{1,4}$, every
$v^{(0)} \in B^<(p_2) \cup B^>(p_2) \cup R^<(p_4)$ (note $B^<(p_4) = B^<(p_2)$ and
$R^<(p_2) = \emptyset$ by `regionA14_basin_structure`) converges under $W$ to
$p_2 = \mathrm{asymFixedPt2}\,\theta\,L$. -/
theorem theorem5_part3_A14_p2 {θ L : ℝ} (hp : (θ, L) ∈ regionA14) {v₀ : ℝ × ℝ}
    (hv₀ : v₀ ∈ basinSEBelow (opWSym θ L) (asymFixedPt2 θ L) ∪
      basinSEAbove (opWSym θ L) (asymFixedPt2 θ L) ∪
      repelSEBelow (opWSym θ L) (asymFixedPt4 θ L)) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (asymFixedPt2 θ L)) := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ : 0 < θ := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨x₁, ht4_lt_x1, hx1_lt_1, hp2_mneg, hp2_fix, hp4_mneg, hp4_fix, ht24, ht31, _, _,
    hcases⟩ := regionA14_fixedPts hp
  obtain ⟨_, _, ht1_1, _, _, _, _⟩ := asym_pair12_props hL h4L.le (Or.inl hθ5)
  obtain ⟨_, ht4_1, ht3_1, _, _, _, _, _⟩ := asym_pair34_props hθ5 h4L hLsq
  have hp2_nn : asymFixedPt2 θ L ∈ R2Nonneg :=
    (mem_r2Nonneg_iff _).mpr ⟨((mem_r2Pos_iff _).mp hp2_mneg.1).1.le,
      ((mem_r2Pos_iff _).mp hp2_mneg.1).2.le⟩
  have hcomp := lemma8_isCompetitiveOn hθ hL; have hmaps := mapsTo_opWSym_R2Pos hθ hL
  rcases hv₀ with (hv_b1 | hv_b2) | hv_r4
  · obtain ⟨hv_mneg, hstep, _, hw_le⟩ := (mem_basinSEBelow_iff _ _ _).mp hv_b1
    have hub : ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] v₀) (asymFixedPt2 θ L) := fun n ↦ by
      cases n with
      | zero => exact southEastLE_trans hstep hw_le
      | succ n =>
        induction n with
        | zero => exact hw_le
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          simpa only [hp2_fix.eq] using hcomp (hmaps.iterate (n + 1) hv_mneg.1) hp2_mneg.1 ih
    obtain ⟨q, hq_pos, hq_fix, hq_tend, _, hq_le2⟩ :=
      tendsto_of_southEast_increasing hθ hL hv_mneg.1 hp2_nn hstep hub
    have hq_diag : q.1 ≤ q.2 := le_of_tendsto_of_tendsto'
      (continuous_fst.continuousAt.tendsto.comp hq_tend)
      (continuous_snd.continuousAt.tendsto.comp hq_tend)
      fun n ↦ ((mapsTo_opWSym_mNeg hθ hL).iterate n hv_mneg).2.le
    rcases hcases q hq_pos hq_fix hq_diag with rfl | rfl | rfl
    · exfalso; have hq1 := (Dynamics.southEastLE_iff.mp hq_le2).1
      rw [asymFixedPt2_def] at hq1; dsimp only at hq1; linarith
    · exact hq_tend
    · exfalso; have hq1 := (Dynamics.southEastLE_iff.mp hq_le2).1
      rw [asymFixedPt2_def, asymFixedPt4_def] at hq1; dsimp only at hq1; linarith
  · obtain ⟨hv_mneg, hw_ge2, hstep, hne_v⟩ := (mem_basinSEAbove_iff _ _ _).mp hv_b2
    have hlb : ∀ n : ℕ, Dynamics.SouthEastLE (asymFixedPt2 θ L) ((opWSym θ L)^[n] v₀) := fun n ↦ by
      cases n with
      | zero => exact southEastLE_trans hw_ge2 hstep
      | succ n =>
        induction n with
        | zero => exact hw_ge2
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          simpa only [hp2_fix.eq] using hcomp hp2_mneg.1 (hmaps.iterate (n + 1) hv_mneg.1) ih
    obtain ⟨q, hq_pos, hq_fix, hq_tend, hq_le_iter, _⟩ :=
      tendsto_of_southEast_decreasing hθ hL hv_mneg.1 hp2_nn hstep hlb
    have hq_diag : q.1 ≤ q.2 := le_of_tendsto_of_tendsto'
      (continuous_fst.continuousAt.tendsto.comp hq_tend)
      (continuous_snd.continuousAt.tendsto.comp hq_tend)
      fun n ↦ ((mapsTo_opWSym_mNeg hθ hL).iterate n hv_mneg).2.le
    rcases hcases q hq_pos hq_fix hq_diag with rfl | rfl | rfl
    · exfalso
      have ht3_v := (regionA14_nullclineSEAbove_bounds hp hv_mneg hstep).1
      have h0 : Dynamics.SouthEastLE (x₁, x₁) v₀ := by
        simpa only [Function.iterate_zero_apply] using hq_le_iter 0
      have hv_q := (Dynamics.southEastLE_iff.mp h0).2; dsimp only at hv_q; linarith
    · exact hq_tend
    · exfalso
      have hv_eq := regionA14_eq_p4_of_seAbove_ge_p4 hp hv_mneg hstep (by simpa using hq_le_iter 0)
      rw [hv_eq] at hne_v; exact hne_v hp4_fix.eq
  · obtain ⟨hv_mneg, hstep, hne_v, hv_le4⟩ := (mem_repelSEBelow_iff _ _ _).mp hv_r4
    have hlb : ∀ n : ℕ, Dynamics.SouthEastLE (0, max L v₀.2) ((opWSym θ L)^[n] v₀) := fun n ↦ by
      cases n with
      | zero =>
        rw [Function.iterate_zero_apply, Dynamics.southEastLE_iff]
        exact ⟨((mem_r2Pos_iff _).mp hv_mneg.1).1.le, le_max_right L v₀.2⟩
      | succ n =>
        have hs := ellSeq_sandwich hθ hL hv_mneg.1 n; have hb := ellSeq_bounds hθ hL n
        rw [Dynamics.southEastLE_iff]
        exact ⟨hb.1.trans hs.1.le, (hs.2.2.2.le.trans hb.2.2).trans (le_max_left L v₀.2)⟩
    obtain ⟨q, hq_pos, hq_fix, hq_tend, hq_le_iter, _⟩ :=
      tendsto_of_southEast_decreasing hθ hL hv_mneg.1
        ((mem_r2Nonneg_iff _).mpr ⟨le_rfl, hL.le.trans (le_max_left L v₀.2)⟩) hstep hlb
    have hq_le_w : Dynamics.SouthEastLE q (opWSym θ L v₀) := by simpa using hq_le_iter 1
    have hq_le4 : Dynamics.SouthEastLE q (asymFixedPt4 θ L) :=
      southEastLE_trans (southEastLE_trans hq_le_w hstep) hv_le4
    have hq_diag : q.1 ≤ q.2 := le_of_tendsto_of_tendsto'
      (continuous_fst.continuousAt.tendsto.comp hq_tend)
      (continuous_snd.continuousAt.tendsto.comp hq_tend)
      fun n ↦ ((mapsTo_opWSym_mNeg hθ hL).iterate n hv_mneg).2.le
    rcases hcases q hq_pos hq_fix hq_diag with rfl | rfl | rfl
    · exfalso; have h1 := (Dynamics.southEastLE_iff.mp hq_le4).1
      rw [asymFixedPt4_def] at h1; dsimp only at h1; linarith
    · exact hq_tend
    · exfalso
      have hw_eq : opWSym θ L v₀ = asymFixedPt4 θ L :=
        southEastLE_antisymm (southEastLE_trans hstep hv_le4) hq_le_w
      have hv_eq : v₀ = asymFixedPt4 θ L :=
        southEastLE_antisymm hv_le4 (southEastLE_trans hq_le_w hstep)
      exact hne_v (hw_eq.trans hv_eq.symm)

/-- Theorem 5(4), repaired (lines 1516–1517; see
`erratum_theorem5_A14_counterexamples`): in region $A_{1,4}$, the saddle $p_4$ has empty upper
basin $B^>(p_4) = \emptyset$, its lower basin $B^<(p_4) = B^<(p_2)$ converges to $p_2$,
$R^<(p_2) = \emptyset$, and every initial point in $R^>(p_2)$ (including all $v^{(0)} \in R^>(p_4)$)
converges under $W$ to the unique symmetric fixed point $p_1^* \in M_0$ (satisfying
$t_4 < (p_1^*)_1 < 1$). -/
theorem theorem5_part4_A14_repel_to_sym {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    ∃! p₁ : ℝ × ℝ, p₁ ∈ MZero ∧ IsFixedPt (opWSym θ L) p₁ ∧
      asymFixedPtT4 θ L < p₁.1 ∧ p₁.1 < 1 ∧
      ∀ v₀ ∈ repelSEAbove (opWSym θ L) (asymFixedPt2 θ L),
        Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₁) := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ : 0 < θ := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨x₁, ht4_lt_x1, hx1_lt_1, _, hp2_fix, _, _, _, ht31, hx₁_fix, hsym_uniq,
    hcases⟩ := regionA14_fixedPts hp
  obtain ⟨ht4, _, _, _, _, _, _, _⟩ := asym_pair34_props hθ5 h4L hLsq
  have hx₁_pos : 0 < x₁ := ht4.trans ht4_lt_x1
  have hp1_mzero : (x₁, x₁) ∈ MZero :=
    (mem_mZero_iff _).mpr ⟨(mem_r2Pos_iff _).mpr ⟨hx₁_pos, hx₁_pos⟩, rfl⟩
  have hconv : ∀ v₀ ∈ repelSEAbove (opWSym θ L) (asymFixedPt2 θ L),
      Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (x₁, x₁)) := by
    intro v₀ hv₀
    obtain ⟨hv_mneg, hp2_le_v, hstep, hne_v⟩ := (mem_repelSEAbove_iff _ _ _).mp hv₀
    have hy_lt_t3 : v₀.2 < asymFixedPtT3 θ L := by
      have hy_le_t1 : v₀.2 ≤ asymFixedPtT1 θ L := by
        have h2 := (Dynamics.southEastLE_iff.mp hp2_le_v).2
        rw [asymFixedPt2_def] at h2; dsimp only at h2; exact h2
      by_contra hge; push Not at hge
      exact regionA14_nullclineSEBelow_not_Icc hp hv_mneg hstep hne_v hge hy_le_t1
    have hv1_mneg : opWSym θ L v₀ ∈ MNeg := mapsTo_opWSym_mNeg hθ hL hv_mneg
    have hcomp := lemma8_isCompetitiveOn hθ hL
    have hsw0 := ellSeq_sandwich hθ hL hv_mneg.1 0
    rw [zero_add, Function.iterate_one, ellSeq_zero] at hsw0
    have hub : ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] (opWSym θ L v₀)) (L, 0) := fun n ↦ by
      cases n with
      | zero =>
        rw [Function.iterate_zero_apply, Dynamics.southEastLE_iff]
        exact ⟨hsw0.2.1.le, ((mem_r2Pos_iff _).mp hv1_mneg.1).2.le⟩
      | succ n =>
        have hs := ellSeq_sandwich hθ hL hv1_mneg.1 n
        have hb := ellSeq_bounds hθ hL n
        rw [Dynamics.southEastLE_iff]
        exact ⟨hs.2.1.le.trans hb.2.2, hb.1.trans hs.2.2.1.le⟩
    have hstep1 : Dynamics.SouthEastLE (opWSym θ L v₀) (opWSym θ L (opWSym θ L v₀)) :=
      hcomp hv_mneg.1 hv1_mneg.1 hstep
    obtain ⟨q, hq_pos, hq_fix, hq_tend1, hiter_le_q, _⟩ :=
      tendsto_of_southEast_increasing hθ hL hv1_mneg.1
        ((mem_r2Nonneg_iff _).mpr ⟨hL.le, le_rfl⟩) hstep1 hub
    have hq_tend : Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds q) := by
      have h1 : Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n + 1] v₀) atTop (nhds q) := by
        simpa only [Function.iterate_succ_apply] using hq_tend1
      exact (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ (opWSym θ L)^[n] v₀) 1).mp h1
    have hv_le_q : Dynamics.SouthEastLE v₀ q :=
      southEastLE_trans hstep (by simpa using hiter_le_q 0)
    have hq2_le : q.2 ≤ v₀.2 := (Dynamics.southEastLE_iff.mp hv_le_q).2
    have hq_diag : q.1 ≤ q.2 := by
      have h1 := continuous_fst.continuousAt.tendsto.comp hq_tend
      have h2 := continuous_snd.continuousAt.tendsto.comp hq_tend
      exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦
        ((mapsTo_opWSym_mNeg hθ hL).iterate n hv_mneg).2.le
    rcases hcases q hq_pos hq_fix hq_diag with rfl | rfl | rfl
    · exact hq_tend
    · exfalso; rw [asymFixedPt2_def] at hq2_le; dsimp only at hq2_le; linarith
    · exfalso; rw [asymFixedPt4_def] at hq2_le; dsimp only at hq2_le; linarith
  refine ⟨(x₁, x₁), ⟨hp1_mzero, hx₁_fix, ht4_lt_x1, hx1_lt_1, hconv⟩, ?_⟩
  rintro p ⟨hp_mz, hp_fix, _, _, _⟩
  exact hsym_uniq p hp_mz.1 hp_fix hp_mz.2

/-- Specialization of `theorem5_part4_A14_repel_to_sym` away from the Cardano $0/0$ locus
$17 < \theta \land L = 6 + 6\theta$: every $v^{(0)} \in R^>(p_2)$ (including $R^>(p_4)$) converges
under $W$ to `symFixedPt1 θ L`. -/
theorem theorem5_part4_A14_symFixedPt1 {θ L : ℝ} (hp : (θ, L) ∈ regionA14)
    (hne : ¬(17 < θ ∧ L = 6 + 6 * θ)) {v₀ : ℝ × ℝ}
    (hv₀ : v₀ ∈ repelSEAbove (opWSym θ L) (asymFixedPt2 θ L)) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (symFixedPt1 θ L)) := by
  obtain ⟨hθ5, h4L, hLsq, _⟩ := regionA14_params hp
  have hθ : 0 < θ := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨p₁, ⟨hp1_mz, hp1_fix, _, _, hconv⟩, _⟩ := theorem5_part4_A14_repel_to_sym hp
  obtain ⟨hset, _⟩ := (fixedPoints_opWSym hθ hL hne).2.2.2.1 hp
  have hmem : p₁ ∈ ({symFixedPt1 θ L, asymFixedPt1 θ L, asymFixedPt2 θ L,
      asymFixedPt3 θ L, asymFixedPt4 θ L} : Set (ℝ × ℝ)) := hset ▸ ⟨hp1_mz.1, hp1_fix⟩
  obtain ⟨_, ht2_1, ht1_1, _, _, _, _⟩ := asym_pair12_props hL h4L.le (Or.inl hθ5)
  obtain ⟨_, ht4_1, ht3_1, _, _, _, _, _⟩ := asym_pair34_props hθ5 h4L hLsq
  have hp1_eq_diag : p₁.1 = p₁.2 := hp1_mz.2
  simp only [mem_insert_iff, mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact hconv v₀ hv₀
  · exfalso; rw [asymFixedPt1_def] at hp1_eq_diag; dsimp only at hp1_eq_diag; linarith
  · exfalso; rw [asymFixedPt2_def] at hp1_eq_diag; dsimp only at hp1_eq_diag; linarith
  · exfalso; rw [asymFixedPt3_def] at hp1_eq_diag; dsimp only at hp1_eq_diag; linarith
  · exfalso; rw [asymFixedPt4_def] at hp1_eq_diag; dsimp only at hp1_eq_diag; linarith

/-- Theorem 5(5) (lines 1518–1519): for $(\theta, L)$ in any multi-symmetric
region $\bigcup_{i \in \{2, 3\},\, j \in \{2, 4\}} A_{i,j}$, if $p \in \mathrm{Fix}(W) \cap
(M_- \cup M_0)$ and $v^{(0)} \in B^<(p) \cup B^>(p)$ admits no other fixed point $q \in
\mathrm{Fix}(W) \cap (M_- \cup M_0)$ between $v^{(0)}$ and $p$ in the South-East order,
then $\lim_{n \to \infty} W^n(v^{(0)}) = p$. -/
theorem theorem5_part5_multi {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (_hp_reg : (θ, L) ∈ regionA22 ∪ regionA32 ∪ regionA24 ∪ regionA34)
    {p v₀ : ℝ × ℝ} (hp : p ∈ MNeg ∪ MZero) (hfix : IsFixedPt (opWSym θ L) p)
    (hv₀ : v₀ ∈ basinSEBelow (opWSym θ L) p ∪ basinSEAbove (opWSym θ L) p)
    (hno_between : ∀ q ∈ MNeg ∪ MZero, IsFixedPt (opWSym θ L) q →
      ((Dynamics.SouthEastLE v₀ q ∧ Dynamics.SouthEastLE q p) ∨
       (Dynamics.SouthEastLE p q ∧ Dynamics.SouthEastLE q v₀)) → q = p) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds p) := by
  have hp_pos : p ∈ R2Pos := hp.elim (fun h ↦ h.1) (fun h ↦ h.1)
  have hp_nn : p ∈ R2Nonneg := by
    have h := (mem_r2Pos_iff _).mp hp_pos
    exact (mem_r2Nonneg_iff _).mpr ⟨h.1.le, h.2.le⟩
  have hcomp := lemma8_isCompetitiveOn hθ hL
  have hmaps := mapsTo_opWSym_R2Pos hθ hL
  rcases hv₀ with hv_b1 | hv_b2
  · obtain ⟨hv_mneg, hstep, _, hw_le⟩ := (mem_basinSEBelow_iff _ _ _).mp hv_b1
    have hub : ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] v₀) p := fun n ↦ by
      cases n with
      | zero => exact southEastLE_trans hstep hw_le
      | succ n =>
        induction n with
        | zero => exact hw_le
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          simpa only [hfix.eq] using hcomp (hmaps.iterate (n + 1) hv_mneg.1) hp_pos ih
    obtain ⟨q, hq_pos, hq_fix, hq_tend, hiter_le_q, hq_le_p⟩ :=
      tendsto_of_southEast_increasing hθ hL hv_mneg.1 hp_nn hstep hub
    have hq_mem : q ∈ MNeg ∪ MZero := by
      have hp_le : p.1 ≤ p.2 := hp.elim (fun h ↦ h.2.le) (fun h ↦ h.2.le)
      have hqp := Dynamics.southEastLE_iff.mp hq_le_p
      rcases lt_or_eq_of_le (show q.1 ≤ q.2 by linarith) with hlt | heq
      · exact Or.inl ((mem_mNeg_iff _).mpr ⟨hq_pos, hlt⟩)
      · exact Or.inr ((mem_mZero_iff _).mpr ⟨hq_pos, heq⟩)
    have hq_eq := hno_between q hq_mem hq_fix
      (Or.inl ⟨by simpa using hiter_le_q 0, hq_le_p⟩)
    rwa [hq_eq] at hq_tend
  · obtain ⟨hv_mneg, hw_ge, hstep, _⟩ := (mem_basinSEAbove_iff _ _ _).mp hv_b2
    have hlb : ∀ n : ℕ, Dynamics.SouthEastLE p ((opWSym θ L)^[n] v₀) := fun n ↦ by
      cases n with
      | zero => exact southEastLE_trans hw_ge hstep
      | succ n =>
        induction n with
        | zero => exact hw_ge
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          simpa only [hfix.eq] using hcomp hp_pos (hmaps.iterate (n + 1) hv_mneg.1) ih
    obtain ⟨q, hq_pos, hq_fix, hq_tend, hq_le_iter, hp_le_q⟩ :=
      tendsto_of_southEast_decreasing hθ hL hv_mneg.1 hp_nn hstep hlb
    have hq_mneg : q ∈ MNeg := by
      have hv_lt := hv_mneg.2
      have h0 := Dynamics.southEastLE_iff.mp (by simpa using hq_le_iter 0)
      exact (mem_mNeg_iff _).mpr ⟨hq_pos, by linarith⟩
    have hq_eq := hno_between q (Or.inl hq_mneg) hq_fix
      (Or.inr ⟨hp_le_q, by simpa using hq_le_iter 0⟩)
    rwa [hq_eq] at hq_tend

/-- Unconditional specialization of Theorem 5(5) on $A_{2,2} \cup A_{3,2}$, where $p_2$ is the
unique fixed point in $M_-$: every $v^{(0)} \in B^<(p_2) \cup B^>(p_2)$ converges under $W$ to
$p_2 = \mathrm{asymFixedPt2}\,\theta\,L$. -/
theorem theorem5_part5_A22_A32 {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hp : (θ, L) ∈ regionA22 ∪ regionA32) {v₀ : ℝ × ℝ}
    (hv₀ : v₀ ∈ basinSEBelow (opWSym θ L) (asymFixedPt2 θ L) ∪
      basinSEAbove (opWSym θ L) (asymFixedPt2 θ L)) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds (asymFixedPt2 θ L)) := by
  have h17 : 17 < θ := by
    rcases hp with hp22 | hp32
    · rw [mem_regionA22_iff] at hp22; dsimp only at hp22
      rcases hp22 with ⟨_, h⟩ | ⟨_, h, _⟩ <;> exact h
    · rw [mem_regionA32_iff] at hp32; dsimp only at hp32
      rcases hp32 with ⟨_, _, h, _⟩ | ⟨_, _, h9⟩ <;>
        linarith [seventeen_lt_nine_add_eight_sqrt_two]
  have hL_ge_sq : (θ + 3) ^ 2 / 4 ≤ L := by
    rcases hp with hp22 | hp32
    · rw [mem_regionA22_iff] at hp22; dsimp only at hp22
      rcases hp22 with ⟨rfl, _⟩ | ⟨rfl, _, h9⟩
      · exact (sq_add_three_div_four_lt_LHat2 h17.le).le
      · exact (sq_add_three_div_four_lt_LHat1 h17.le h9).le
    · rw [mem_regionA32_iff] at hp32; dsimp only at hp32
      rcases hp32 with ⟨hL1, _, _, h9⟩ | ⟨hsq, _, _⟩
      · rcases eq_or_lt_of_le h9 with rfl | h9lt
        · rw [LHat1_at_nine_add_eight_sqrt_two] at hL1; exact hL1.le
        · exact ((sq_add_three_div_four_lt_LHat1 h17.le h9lt).trans hL1).le
      · exact hsq
  have h4 : 4 * (θ - 1) ≤ L := by nlinarith only [h17, hL_ge_sq, sq_nonneg (θ - 5)]
  obtain ⟨ht2, ht2_1, ht1, _, _, _, hp2_fix⟩ :=
    asym_pair12_props hL h4 (Or.inl (by linarith))
  have hp2_mneg : asymFixedPt2 θ L ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr
      ⟨ht2, by rw [asymFixedPt2_def]; dsimp only; linarith⟩,
      by rw [asymFixedPt2_def]; dsimp only; linarith⟩
  have hv₀_mneg : v₀ ∈ MNeg := hv₀.elim
    (fun h ↦ ((mem_basinSEBelow_iff _ _ _).mp h).1)
    (fun h ↦ ((mem_basinSEAbove_iff _ _ _).mp h).1)
  refine theorem5_part5_multi hθ hL (Or.inl (Or.inl hp)) (Or.inl hp2_mneg) hp2_fix hv₀
    fun q hq_mem hq_fix hbet ↦ ?_
  have hq_pos : q ∈ R2Pos := hq_mem.elim (fun h ↦ h.1) (fun h ↦ h.1)
  rcases isFixedPt_of_sq_le_cases hθ hL hL_ge_sq (fun _ ↦ by linarith) hq_pos hq_fix with
      ⟨x₁, _, rfl⟩ | rfl | rfl
  · rcases hbet with ⟨_, hqp⟩ | ⟨_, hqv⟩
    · have h1 := Dynamics.southEastLE_iff.mp hqp; rw [asymFixedPt2_def] at h1; linarith
    · have h1 := Dynamics.southEastLE_iff.mp hqv; linarith [hv₀_mneg.2]
  · exfalso
    rcases hq_mem with hq_mneg | hq_mzero
    · have hlt := hq_mneg.2; rw [asymFixedPt1_def] at hlt; linarith
    · have hlt := hq_mzero.2; rw [asymFixedPt1_def] at hlt; linarith
  · rfl

/-- Remark 3(1) (`main.tex`, line 1526): coordinate reflection `(x, y) ↦ (y, x)` conjugates
`opWSym θ L` to itself, maps `MPos` onto `MNeg`, exchanges `asymFixedPt1` with `asymFixedPt2`
and `asymFixedPt3` with `asymFixedPt4`, and thus transfers convergence on `MNeg` to `MPos`. -/
theorem remark3_swap_symmetry (θ L : ℝ) :
    (∀ x y : ℝ, opWSym θ L (y, x) = ((opWSym θ L (x, y)).2, (opWSym θ L (x, y)).1)) ∧
    (∀ z : ℝ × ℝ, z ∈ MPos ↔ (z.2, z.1) ∈ MNeg) ∧
    (asymFixedPt1 θ L).2 = (asymFixedPt2 θ L).1 ∧
    (asymFixedPt1 θ L).1 = (asymFixedPt2 θ L).2 ∧
    (asymFixedPt3 θ L).2 = (asymFixedPt4 θ L).1 ∧
    (asymFixedPt3 θ L).1 = (asymFixedPt4 θ L).2 ∧
    ∀ (v₀ p : ℝ × ℝ),
      Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] (v₀.2, v₀.1)) atTop (nhds (p.2, p.1)) →
      Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] v₀) atTop (nhds p) := by
  refine ⟨opWSym_swap θ L, ?_, rfl, rfl, rfl, rfl, fun v₀ p ht ↦ ?_⟩
  · intro ⟨x, y⟩
    simp only [mem_mPos_iff, mem_mNeg_iff, mem_r2Pos_iff]
    tauto
  · have hiter : ∀ n : ℕ,
        ((opWSym θ L)^[n] v₀) =
          (((opWSym θ L)^[n] (v₀.2, v₀.1)).2, ((opWSym θ L)^[n] (v₀.2, v₀.1)).1) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, opWSym_swap]
    have ht1 : Tendsto (fun n : ℕ ↦ ((opWSym θ L)^[n] (v₀.2, v₀.1)).2) atTop (nhds p.1) :=
      continuous_snd.continuousAt.tendsto.comp ht
    have ht2 : Tendsto (fun n : ℕ ↦ ((opWSym θ L)^[n] (v₀.2, v₀.1)).1) atTop (nhds p.2) :=
      continuous_fst.continuousAt.tendsto.comp ht
    simpa only [← hiter] using ht1.prodMk_nhds ht2

/-- Remark 3(2) (`main.tex`, line 1527): for every initial point $v^{(0)} \in \mathbb{R}^2_+$
(with $\theta > 0, L > 0$), the $\omega$-limit set $\omega(v^{(0)})$ is a subset of the
closed square $[\hat\ell_1, \hat\ell_2]^2$. -/
theorem remark3_omegaLimitSet_subset {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {v₀ : ℝ × ℝ} (hv₀ : v₀ ∈ R2Pos) :
    omegaLimitSet (opWSym θ L) v₀ ⊆
      Icc (ellHat θ L).1 (ellHat θ L).2 ×ˢ Icc (ellHat θ L).1 (ellHat θ L).2 := by
  by_cases hmult : ∃ p ∈ R2Nonneg, ∃ q ∈ R2Nonneg,
      IsFixedPt (opWSym θ L) p ∧ IsFixedPt (opWSym θ L) q ∧ p ≠ q
  · exact (proposition1_c hθ hL hmult).2 v₀ hv₀
  · push Not at hmult
    obtain ⟨hell_eq, hconv⟩ := proposition1_b hθ hL hmult
    rw [(hconv v₀ hv₀).2, singleton_subset_iff, mem_prod, mem_Icc, mem_Icc]
    exact ⟨⟨le_rfl, hell_eq.le⟩, ⟨hell_eq.le, le_rfl⟩⟩

/-- Theorem 6 (`main.tex`, lines 1536–1542): if $x^{(0)} \in l^1_+$ has odd and even coordinate sums
$(v_1^{(0)}, v_2^{(0)}) = (\sum_{j \ge 1} x_{2j-1}^{(0)}, \sum_{j \ge 1} x_{2j}^{(0)})$ whose
trajectory under $W$ converges to a positive fixed point $(a, b) = p \in \mathrm{Fix}(W)$, then
$\lim_{m \to \infty} F^m(x^{(0)}) = \frac{1}{L}(a\lambda_1, b\lambda_2, a\lambda_3, b\lambda_4,
\dots)$ in $l^1_+$ (in $\ell^1$ norm), where
$L = \sum_{j \ge 1} \lambda_{2j-1} = \sum_{j \ge 1} \lambda_{2j}$. -/
theorem theorem6_tendsto_iterate_opF {θ L : ℝ} (hθ : 0 < θ) (lam x₀ : l1Pos)
    (hodd : oddSum lam.1 = L) (heven : evenSum lam.1 = L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : Tendsto (fun m : ℕ ↦ (opWSym θ L)^[m] (oddSum x₀.1, evenSum x₀.1)) atTop (nhds (a, b))) :
    Tendsto (fun m : ℕ ↦ (opF hθ lam)^[m] x₀) atTop (nhds (liftToL1Pos lam ha hb)) := by
  have hW : opW θ (oddSum lam.1) (evenSum lam.1) = opWSym θ L := by
    rw [hodd, heven]; rfl
  refine tendsto_iterate_opF_of_tendsto_iterate_opW hθ lam x₀ ha hb ?_
  rwa [hW]

end BasinClassificationAndTheorem6

end Papers.arxiv_2402_15479
