module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Banjac, Branko Malesevic, Milos
   Micovic, Bojana Mihailovic, Milica Savatovic, "The best possible constants approach for
   Wilker-Cusa-Huygens inequalities via stratification", arXiv:2404.05733 (v2),
   https://arxiv.org/abs/2404.05733v2, DOI: https://doi.org/10.2298/AADM240308012B. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_05733.CusaHuygensBounds

import PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_05733.Errata

/-!
# Cusa–Huygens Minimax & Proposition 2 (`arXiv:2404.05733v2`, Statement 2(iv)–(v) & Theorem 2)

This module completes the formalization of Part 2 (`Improvement of Theorem 2`) from Banjac,
Malešević, Mićović, Mihailović, and Savatović (`arXiv:2404.05733v2`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimax existence, uniqueness, and optimality (`statement2_iv_v`)**: combining
   `nike_theorem_of_zero` and `theorem7_repaired` with
   `Real.minimax_sInf_sSup_of_increasinglyStratified` on `(0, π / 2)` for `phi2`.
2. **Certified decimal enclosures (`statement2_p0_bounds`, `statement2_d0_bounds`)**:
   rigorous verification of `p₀ ∈ (0.00025234, 0.00025235)` and
   `d₀ = phi2_b p₀ ∈ (0.000014887, 0.000014888)` via Maclaurin bounds and double mean value
   estimates.
3. **Sharp inequality and Mortici's theorem (`proposition2`, `theorem2_mortici`)**: double
   inequality on `(0, π / 2)` with best-possible constants `A2`, `B2`, and Mortici's
   Theorem 2.

## Source correspondence (`arXiv.TeX`, `arXiv:2404.05733v2`)
* Theorem 2 (lines 121–130): `theorem2_mortici`.
* Statement 2 `(iv)`–`(v)` (lines 1231–1267, 1353–1491): `statement2_iv_v`,
  `statement2_p0_bounds`, `statement2_d0_bounds`.
* Proposition 2 (lines 1496–1507): `proposition2`.

## Formalization Notes
None for this section (`arXiv.TeX` lines 121–130 and 1231–1507).
-/

namespace Papers.arxiv_2404_05733

public section

open Filter Real Set
open scoped Topology

/-! ### 1. Nike extremum uniqueness and Statement 2(iv)–(v) -/

private lemma phi2_nike_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo A2 B2) :
    ∃ t ∈ Set.Ioo 0 (π / 2),
      (∀ x ∈ Set.Ioo 0 (π / 2), x ≠ t → phi2 p t < phi2 p x) ∧
      IsLocalMin (phi2 p) t ∧
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p) u → u = t) := by
  obtain ⟨x₀, hx₀_mem, _, _, _, _, t, ht_mem, ht_min, _, hmin, hextr⟩ :=
    nike_theorem_of_zero (half_pos Real.pi_pos) (by decide : 2 ≤ 7)
      (fun k _ ↦ phi2_differentiableOn_iteratedDeriv p k)
      (fun _ hx ↦ phi2_iteratedDeriv_seven_pos p hx)
      (phi2_iteratedDeriv_neg_nhdsGT hp.2) (phi2_iteratedDeriv_pos_nhdsLT hp.1)
  exact ⟨t, ⟨ht_mem.1, ht_mem.2.trans hx₀_mem.2⟩, ht_min, hmin, hextr⟩

/-- Statement 2(iv)–(v): existence, uniqueness on `(A₂, B₂)`, equioscillation bounds, and global
`Set.Ioi 0` minimax optimality for `phi2`. -/
theorem statement2_iv_v :
    (∃! p₀ ∈ Set.Ioo A2 B2, ∃ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi2 p₀) t₀ ∧
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p₀) u → u = t₀) ∧
      |phi2 p₀ t₀| = phi2_b p₀) ∧
    (∀ p₀ ∈ Set.Ioo A2 B2, ∀ t₀ ∈ Set.Ioo 0 (π / 2), IsLocalMin (phi2 p₀) t₀ →
      (∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p₀) u → u = t₀) →
      |phi2 p₀ t₀| = phi2_b p₀ →
      0 < phi2_b p₀ ∧ phi2 p₀ t₀ < 0 ∧
      (∀ x ∈ Set.Ioo 0 (π / 2), |phi2 p₀ x| ≤ phi2_b p₀) ∧
      sSup ((fun x ↦ |phi2 p₀ x|) '' Set.Ioo 0 (π / 2)) = phi2_b p₀ ∧
      (∀ p ∈ Set.Ioi 0, ∀ M : ℝ, (∀ x ∈ Set.Ioo 0 (π / 2), |phi2 p x| ≤ M) →
        phi2_b p₀ ≤ M) ∧
      |phi2 p₀ t₀| =
        sInf ((fun p ↦ sSup ((fun x ↦ |phi2 p x|) '' Set.Ioo 0 (π / 2))) '' Set.Ioi 0)) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  have hcont_x : ∀ p ∈ Set.Icc A2 B2, ContinuousOn (phi2 p) (Set.Ioo 0 (π / 2)) :=
    fun p _ ↦ (phi2_continuousOn_Ioi p).mono Set.Ioo_subset_Ioi_self
  have hcont_p : ∀ x ∈ Set.Ioo 0 (π / 2), ContinuousOn (fun p ↦ phi2 p x) (Set.Icc A2 B2) :=
    fun x _ ↦ ((continuous_const.add (continuous_id.mul continuous_const) :
      Continuous fun p : ℝ ↦
        (-Real.sin x / x + (Real.cos x + 2) / 3 - x ^ 4 / 180) + p * x ^ 6).congr
      fun p ↦ by simp only [Pi.add_apply, phi2_apply]).continuousOn
  have hcont_b : ContinuousOn phi2_b (Set.Icc A2 B2) :=
    ((continuous_const.add (continuous_const.mul continuous_id) :
      Continuous fun p : ℝ ↦ -2 / π + 2 / 3 - π ^ 4 / 2880 + π ^ 6 / 64 * p).congr
      fun p ↦ by simp only [Pi.add_apply, phi2_b_apply]).continuousOn
  have hb : ∀ p ∈ Set.Icc A2 B2, Tendsto (phi2 p) (𝓝[<] (π / 2)) (𝓝 (phi2_b p)) :=
    fun p _ ↦ phi2_tendsto_nhdsLT_pi_div_two p
  have hc_lt : ∃ x ∈ Set.Ioo 0 (π / 2), phi2 A2 x < -phi2_b A2 := by
    have h1 : (1 : ℝ) ∈ Set.Ioo 0 (π / 2) := ⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩
    have hphi : phi2 A2 1 < 0 := by
      have hst := (statement2_i A2 ⟨A2_pos, le_rfl⟩ 1 h1).2
      rw [phi2_apply, neg_div]
      linarith
    exact ⟨1, h1, by rw [phi2_b_A2, neg_zero]; exact hphi⟩
  have hd_pos : 0 < phi2_b B2 := phi2_b_pos A2_lt_B2
  have hd_lt : ∀ x ∈ Set.Ioo 0 (π / 2), -phi2_b B2 < phi2 B2 x := fun x hx ↦ by
    have hpos : 0 < phi2 B2 x := by
      have hst := (statement2_iii B2 le_rfl x hx).1
      rw [phi2_apply, neg_div]
      linarith
    linarith [hd_pos]
  have hlextr : ∀ p ∈ Set.Ioo A2 B2, ∃ t ∈ Set.Ioo 0 (π / 2),
      IsLocalMin (phi2 p) t ∧ ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p) u → u = t := by
    intro p hp
    obtain ⟨t, ht, _, hmin, hextr⟩ := phi2_nike_of_mem_Ioo hp
    exact ⟨t, ht, hmin, hextr⟩
  obtain ⟨huniq, hprop⟩ :=
    theorem7_repaired hpi2 A2_pos A2_lt_B2
      lemma4_phi2_increasinglyStratified hcont_x hcont_p (phi2_tendsto_nhdsGT_zero A2)
      (phi2_tendsto_nhdsGT_zero B2) hb hcont_b hlextr hc_lt hd_pos hd_lt
  obtain ⟨_, hinf⟩ := Real.minimax_sInf_sSup_of_increasinglyStratified hpi2 A2_pos A2_lt_B2
    lemma4_phi2_increasinglyStratified hcont_x hcont_p (phi2_tendsto_nhdsGT_zero A2)
    (phi2_tendsto_nhdsGT_zero B2) hb hcont_b hlextr hc_lt hd_pos hd_lt
    (fun p _ ↦ phi2_abs_bddAbove p)
  refine ⟨huniq, fun p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀ ↦ ?_⟩
  obtain ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt⟩ := hprop p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀
  exact ⟨hb_pos, hneg₀, hle₀, hsup₀, hopt, hinf p₀ hp₀ t₀ ht₀ hmin₀ hextr₀ heq₀⟩

/-! ### 2. Certified rational brackets for `p₀` and `d₀` -/

private lemma sinMaclaurinPoly_five_eq (t : ℝ) :
    Real.sinMaclaurinPoly 5 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  conv_lhs =>
    rw [show (5 : ℕ) = 4 + 1 from rfl, Real.sinMaclaurinPoly_succ, Real.sinMaclaurinPoly_four]
  norm_num [Nat.factorial]

private lemma sinMaclaurinPoly_six_eq (t : ℝ) :
    Real.sinMaclaurinPoly 6 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 := by
  conv_lhs =>
    rw [show (6 : ℕ) = 5 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_five_eq]
  have hfac : ((2 * 5 + 1).factorial : ℝ) = 39916800 := by
    rw [show 2 * 5 + 1 = 11 by rfl, show Nat.factorial 11 = 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_seven_eq (t : ℝ) :
    Real.sinMaclaurinPoly 7 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  conv_lhs =>
    rw [show (7 : ℕ) = 6 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_six_eq]
  have hfac : ((2 * 6 + 1).factorial : ℝ) = 6227020800 := by
    rw [show 2 * 6 + 1 = 13 by rfl,
      show Nat.factorial 13 = 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma sinMaclaurinPoly_eight_eq (t : ℝ) :
    Real.sinMaclaurinPoly 8 t =
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
        t ^ 11 / 39916800 + t ^ 13 / 6227020800 - t ^ 15 / 1307674368000 := by
  conv_lhs =>
    rw [show (8 : ℕ) = 7 + 1 from rfl, Real.sinMaclaurinPoly_succ, sinMaclaurinPoly_seven_eq]
  have hfac : ((2 * 7 + 1).factorial : ℝ) = 1307674368000 := by
    rw [show 2 * 7 + 1 = 15 by rfl,
      show Nat.factorial 15 = 15 * 14 * 13 * 12 * 11 * 10 * Nat.factorial 9 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_five_eq (t : ℝ) :
    Real.cosMaclaurinPoly 5 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  conv_lhs =>
    rw [show (5 : ℕ) = 4 + 1 from rfl, Real.cosMaclaurinPoly_succ, Real.cosMaclaurinPoly_four]
  norm_num [Nat.factorial]

private lemma cosMaclaurinPoly_six_eq (t : ℝ) :
    Real.cosMaclaurinPoly 6 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 := by
  conv_lhs =>
    rw [show (6 : ℕ) = 5 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_five_eq]
  norm_num [Nat.factorial]; ring

private lemma cosMaclaurinPoly_seven_eq (t : ℝ) :
    Real.cosMaclaurinPoly 7 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  conv_lhs =>
    rw [show (7 : ℕ) = 6 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_six_eq]
  have hfac : ((2 * 6).factorial : ℝ) = 479001600 := by
    rw [show 2 * 6 = 12 by rfl, show Nat.factorial 12 = 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma cosMaclaurinPoly_eight_eq (t : ℝ) :
    Real.cosMaclaurinPoly 8 t =
      1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
        t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 := by
  conv_lhs =>
    rw [show (8 : ℕ) = 7 + 1 from rfl, Real.cosMaclaurinPoly_succ, cosMaclaurinPoly_seven_eq]
  have hfac : ((2 * 7).factorial : ℝ) = 87178291200 := by
    rw [show 2 * 7 = 14 by rfl,
      show Nat.factorial 14 = 14 * 13 * 12 * 11 * Nat.factorial 10 from rfl]
    norm_num [Nat.factorial]
  rw [hfac]; ring

private lemma phi2_b_bounds_at {p : ℝ} (hp : 0 ≤ p) :
    -2 / (3.14159265358979 : ℝ) + 2 / 3 - (3.14159265358980 : ℝ) ^ 4 / 2880 +
        (3.14159265358979 : ℝ) ^ 6 / 64 * p ≤ phi2_b p ∧
      phi2_b p ≤ -2 / (3.14159265358980 : ℝ) + 2 / 3 - (3.14159265358979 : ℝ) ^ 4 / 2880 +
        (3.14159265358980 : ℝ) ^ 6 / 64 * p := by
  have hpi_lo : (3.14159265358979 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < 3.14159265358980 := by linarith [Real.pi_lt_d20]
  have h2_lo : (2 : ℝ) / 3.14159265358980 < 2 / π :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_hi
  have h2_hi : (2 : ℝ) / π < 2 / 3.14159265358979 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
  have h4_lo : (3.14159265358979 : ℝ) ^ 4 < π ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h4_hi : π ^ 4 < (3.14159265358980 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have h6_lo : (3.14159265358979 : ℝ) ^ 6 < π ^ 6 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have h6_hi : π ^ 6 < (3.14159265358980 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  rw [phi2_b_apply]
  constructor
  · have hmul : (3.14159265358979 : ℝ) ^ 6 / 64 * p ≤ π ^ 6 / 64 * p := by nlinarith
    linarith [show -2 / (3.14159265358979 : ℝ) = -(2 / 3.14159265358979) by ring,
      show -2 / π = -(2 / π) by ring]
  · have hmul : π ^ 6 / 64 * p ≤ (3.14159265358980 : ℝ) ^ 6 / 64 * p := by nlinarith
    linarith [show -2 / (3.14159265358980 : ℝ) = -(2 / 3.14159265358980) by ring,
      show -2 / π = -(2 / π) by ring]

private lemma mem_Ioo_of_unique_min {f : ℝ → ℝ} {a b c d t : ℝ}
    (hac : a < c) (hcd : c < d) (hdb : d < b) (ht : t ∈ Set.Ioo a b)
    (hcont : ContinuousOn f (Set.Ioo a b)) (hdiffc : DifferentiableAt ℝ f c)
    (hdiffd : DifferentiableAt ℝ f d) (hmin : ∀ x ∈ Set.Ioo a b, x ≠ t → f t < f x)
    (hextr : ∀ u ∈ Set.Ioo a b, IsLocalExtr f u → u = t)
    (hc_neg : deriv f c < 0) (hd_pos : 0 < deriv f d) :
    t ∈ Set.Ioo c d := by
  have hc_mem : c ∈ Set.Ioo a b := ⟨hac, hcd.trans hdb⟩
  have hd_mem : d ∈ Set.Ioo a b := ⟨hac.trans hcd, hdb⟩
  have hmin_on : IsMinOn f (Set.Ioo a b) t := fun x hx ↦ by
    rcases eq_or_ne x t with rfl | hxt
    · exact le_rfl
    · exact (hmin x hx hxt).le
  have ht_deriv : deriv f t = 0 := (hmin_on.isLocalMin (isOpen_Ioo.mem_nhds ht)).deriv_eq_zero
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | htc
    · linarith
    · have : NeBot (𝓝[>] c) := nhdsGT_neBot_of_exists_gt ⟨b, hcd.trans hdb⟩
      have hslope : Tendsto (slope f c) (𝓝[>] c) (𝓝 (deriv f c)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiffc.hasDerivAt).mono_left
          (nhdsWithin_mono c fun _ h ↦ h.ne')
      obtain ⟨y, hy_neg, hy_oo⟩ :=
        ((hslope.eventually (Iio_mem_nhds hc_neg)).and (Ioo_mem_nhdsGT (hcd.trans hdb))).exists
      rw [slope_def_field] at hy_neg
      have hfy_lt : f y < f c := by
        have hyc : 0 < y - c := sub_pos.mpr hy_oo.1
        nlinarith [div_mul_cancel₀ (f y - f c) hyc.ne']
      have hsub : Set.Icc t y ⊆ Set.Ioo a b :=
        fun z hz ↦ ⟨ht.1.trans_le hz.1, hz.2.trans_lt hy_oo.2⟩
      obtain ⟨M, hM_Icc, hM_max⟩ :=
        isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (htc.trans hy_oo.1).le) (hcont.mono hsub)
      have hfc_le : f c ≤ f M := hM_max ⟨htc.le, hy_oo.1.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin c hc_mem htc.ne']
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      have hM_Ioo : M ∈ Set.Ioo t y :=
        ⟨lt_of_le_of_ne hM_Icc.1 hMt.symm, lt_of_le_of_ne hM_Icc.2 hMy⟩
      exact hMt (hextr M (hsub hM_Icc)
        (Or.inr (hM_max.isLocalMax (Icc_mem_nhds hM_Ioo.1 hM_Ioo.2))))
  · by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hdt
    · linarith
    · have : NeBot (𝓝[<] d) := nhdsLT_neBot_of_exists_lt ⟨a, hac.trans hcd⟩
      have hslope : Tendsto (slope f d) (𝓝[<] d) (𝓝 (deriv f d)) :=
        (hasDerivAt_iff_tendsto_slope.mp hdiffd.hasDerivAt).mono_left
          (nhdsWithin_mono d fun _ h ↦ h.ne)
      obtain ⟨y, hy_pos, hy_oo⟩ :=
        ((hslope.eventually (Ioi_mem_nhds hd_pos)).and (Ioo_mem_nhdsLT (hac.trans hcd))).exists
      rw [slope_def_field] at hy_pos
      have hfy_lt : f y < f d := by
        have hyd : y - d < 0 := sub_neg.mpr hy_oo.2
        have hmul := mul_neg_of_pos_of_neg hy_pos hyd
        rw [div_mul_cancel₀ _ hyd.ne] at hmul
        linarith
      have hsub : Set.Icc y t ⊆ Set.Ioo a b :=
        fun z hz ↦ ⟨hy_oo.1.trans_le hz.1, hz.2.trans_lt ht.2⟩
      obtain ⟨M, hM_Icc, hM_max⟩ :=
        isCompact_Icc.exists_isMaxOn
          (Set.nonempty_Icc.mpr (hy_oo.2.trans hdt).le) (hcont.mono hsub)
      have hfd_le : f d ≤ f M := hM_max ⟨hy_oo.2.le, hdt.le⟩
      have hMt : M ≠ t := fun h ↦ by subst h; linarith [hmin d hd_mem hdt.ne]
      have hMy : M ≠ y := fun h ↦ by subst h; linarith
      have hM_Ioo : M ∈ Set.Ioo y t :=
        ⟨lt_of_le_of_ne hM_Icc.1 hMy.symm, lt_of_le_of_ne hM_Icc.2 hMt⟩
      exact hMt (hextr M (hsub hM_Icc)
        (Or.inr (hM_max.isLocalMax (Icc_mem_nhds hM_Ioo.1 hM_Ioo.2))))

private noncomputable def phi2Deriv (p x : ℝ) : ℝ :=
  6 * p * x ^ 5 - x ^ 3 / 45 - Real.sin x / 3 - Real.cos x / x + Real.sin x / x ^ 2

private noncomputable def phi2Deriv2 (p x : ℝ) : ℝ :=
  30 * p * x ^ 4 - x ^ 2 / 15 - Real.cos x / 3 + Real.sin x / x +
    2 * Real.cos x / x ^ 2 - 2 * Real.sin x / x ^ 3

private lemma phi2_hasDerivAt (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phi2 p) (phi2Deriv p x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.sin t / t)
      ((-Real.cos x * x - (-Real.sin x) * 1) / x ^ 2) x :=
    (Real.hasDerivAt_sin x).fun_neg.div (hasDerivAt_id' x) hx
  have h2 : HasDerivAt (fun t : ℝ ↦ (Real.cos t + 2) / 3) ((-Real.sin x + 0) / 3) x :=
    ((Real.hasDerivAt_cos x).fun_add (hasDerivAt_const x 2)).div_const 3
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 180) (((4 : ℕ) * x ^ 3) / 180) x :=
    (hasDerivAt_pow 4 x).div_const 180
  have h4 : HasDerivAt (fun t : ℝ ↦ p * t ^ 6) (p * ((6 : ℕ) * x ^ 5)) x :=
    (hasDerivAt_pow 6 x).const_mul p
  have hsum := (((h1.fun_add h2).fun_sub h3).fun_add h4).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ phi2_apply p t)
  refine hsum.congr_deriv ?_
  rw [phi2Deriv]
  push_cast
  field_simp [hx]
  ring

private lemma phi2Deriv_hasDerivAt (p : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phi2Deriv p) (phi2Deriv2 p x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 6 * p * t ^ 5) (6 * p * ((5 : ℕ) * x ^ 4)) x :=
    (hasDerivAt_pow 5 x).const_mul (6 * p)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 45) (((3 : ℕ) * x ^ 2) / 45) x :=
    (hasDerivAt_pow 3 x).div_const 45
  have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin t / 3) (Real.cos x / 3) x :=
    (Real.hasDerivAt_sin x).div_const 3
  have h4 : HasDerivAt (fun t : ℝ ↦ Real.cos t / t)
      ((-Real.sin x * x - Real.cos x * 1) / x ^ 2) x :=
    (Real.hasDerivAt_cos x).div (hasDerivAt_id' x) hx
  have h5 : HasDerivAt (fun t : ℝ ↦ Real.sin t / t ^ 2)
      ((Real.cos x * x ^ 2 - Real.sin x * ((2 : ℕ) * x ^ 1)) / (x ^ 2) ^ 2) x :=
    (Real.hasDerivAt_sin x).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
  have hsum : HasDerivAt (phi2Deriv p) _ x :=
    ((((h1.fun_sub h2).fun_sub h3).fun_sub h4).fun_add h5).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by rw [phi2Deriv])
  refine hsum.congr_deriv ?_
  rw [phi2Deriv2]
  push_cast
  field_simp [hx]
  ring

private lemma deriv_phi2_hasDerivAt (p : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    HasDerivAt (deriv (phi2 p)) (phi2Deriv2 p x) x := by
  have hev : deriv (phi2 p) =ᶠ[𝓝 x] phi2Deriv p := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (phi2_hasDerivAt p hy.1.ne').deriv
  exact (phi2Deriv_hasDerivAt p hx.1.ne').congr_of_eventuallyEq hev

private lemma phi2Deriv2_abs_le_on (y : ℝ) (hy : y ∈ Set.Icc (1.3056 : ℝ) 1.3057) :
    |phi2Deriv2 0.00025234115 y| ≤ 0.005 := by
  set a : ℝ := 1.3056
  set b : ℝ := 1.3057
  have ha0 : 0 ≤ a := by norm_num [a]
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num [a]) hy.1
  have hpi2 : b ≤ π / 2 := by dsimp only [b]; linarith [Real.pi_gt_d4]
  have hpi : b ≤ π := hpi2.trans (half_le_self Real.pi_pos.le)
  have hsin_mono : Real.sin a ≤ Real.sin y ∧ Real.sin y ≤ Real.sin b :=
    ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (hy.2.trans hpi2) hy.1,
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hpi2 hy.2⟩
  have hcos_anti : Real.cos b ≤ Real.cos y ∧ Real.cos y ≤ Real.cos a :=
    ⟨Real.cos_le_cos_of_nonneg_of_le_pi (ha0.trans hy.1) hpi hy.2,
      Real.cos_le_cos_of_nonneg_of_le_pi ha0 (hy.2.trans hpi) hy.1⟩
  have hs_lo : Real.sinMaclaurinPoly 4 a ≤ Real.sin y :=
    (Real.sinMaclaurin_le_sin (by decide) ha0 (by norm_num [a])).trans hsin_mono.1
  have hs_hi : Real.sin y ≤ Real.sinMaclaurinPoly 5 b :=
    hsin_mono.2.trans
      (Real.sin_le_sinMaclaurin (by decide) (by norm_num [b]) (by norm_num [b]))
  have hc_lo : Real.cosMaclaurinPoly 4 b ≤ Real.cos y :=
    (Real.cosMaclaurin_le_cos (by decide) (by norm_num [b])).trans hcos_anti.1
  have hc_hi : Real.cos y ≤ Real.cosMaclaurinPoly 5 a :=
    hcos_anti.2.trans (Real.cos_le_cosMaclaurin (by decide) (by norm_num [a]))
  have hs_lo_pos : 0 < Real.sinMaclaurinPoly 4 a := by
    rw [Real.sinMaclaurinPoly_four]; norm_num [a]
  have hs_hi_pos : 0 < Real.sinMaclaurinPoly 5 b := by
    rw [sinMaclaurinPoly_five_eq]; norm_num [b]
  have hc_lo_pos : 0 < Real.cosMaclaurinPoly 4 b := by
    rw [Real.cosMaclaurinPoly_four]; norm_num [b]
  have hsin_pos : 0 < Real.sin y := hs_lo_pos.trans_le hs_lo
  have hcos_nn : 0 ≤ Real.cos y := hc_lo_pos.le.trans hc_lo
  have ht1_lo : Real.sinMaclaurinPoly 4 a / b ≤ Real.sin y / y :=
    div_le_div₀ hsin_pos.le hs_lo hy0 hy.2
  have ht1_hi : Real.sin y / y ≤ Real.sinMaclaurinPoly 5 b / a :=
    div_le_div₀ hs_hi_pos.le hs_hi (by dsimp [a]; norm_num) hy.1
  have hy2_lo : a ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ha0 hy.1 2
  have hy2_hi : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hy0.le hy.2 2
  have ht2_lo : 2 * Real.cosMaclaurinPoly 4 b / b ^ 2 ≤ 2 * Real.cos y / y ^ 2 :=
    div_le_div₀ (by positivity) (by linarith [hc_lo]) (sq_pos_of_pos hy0) hy2_hi
  have ht2_hi : 2 * Real.cos y / y ^ 2 ≤ 2 * Real.cosMaclaurinPoly 5 a / a ^ 2 :=
    div_le_div₀ (by linarith [hcos_nn, hc_hi]) (by linarith [hc_hi])
      (by dsimp [a]; norm_num) hy2_lo
  have hy3_lo : a ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ ha0 hy.1 3
  have hy3_hi : y ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hy0.le hy.2 3
  have ht3_lo : 2 * Real.sinMaclaurinPoly 4 a / b ^ 3 ≤ 2 * Real.sin y / y ^ 3 :=
    div_le_div₀ (by positivity) (by linarith [hs_lo]) (pow_pos hy0 3) hy3_hi
  have ht3_hi : 2 * Real.sin y / y ^ 3 ≤ 2 * Real.sinMaclaurinPoly 5 b / a ^ 3 :=
    div_le_div₀ (by positivity) (by linarith [hs_hi]) (by dsimp [a]; norm_num) hy3_lo
  have hy4_lo : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ ha0 hy.1 4
  have hy4_hi : y ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ hy0.le hy.2 4
  rw [Real.sinMaclaurinPoly_four] at ht1_lo ht3_lo
  rw [Real.cosMaclaurinPoly_four] at hc_lo ht2_lo
  rw [sinMaclaurinPoly_five_eq] at ht1_hi ht3_hi
  rw [cosMaclaurinPoly_five_eq] at hc_hi ht2_hi
  rw [phi2Deriv2, abs_le]
  constructor <;> dsimp only [a, b] at * <;> linarith

private lemma double_mvt_abs_sub_le {f : ℝ → ℝ} {c d t x M : ℝ}
    (ht : t ∈ Set.Icc c d) (hx : x ∈ Set.Icc c d)
    (hdiff_f : ∀ y ∈ Set.Icc c d, DifferentiableAt ℝ f y)
    (hdiff_df : ∀ y ∈ Set.Icc c d, DifferentiableAt ℝ (deriv f) y)
    (ht0 : deriv f t = 0) (hbound : ∀ y ∈ Set.Icc c d, |deriv (deriv f) y| ≤ M) :
    |f x - f t| ≤ M * (d - c) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound t ht)
  have hcd : 0 ≤ d - c := sub_nonneg.mpr (ht.1.trans ht.2)
  have hdf_le : ∀ y ∈ Set.Icc c d, |deriv f y| ≤ M * (d - c) := fun y hy ↦ by
    rcases lt_trichotomy y t with hlt | rfl | hgt
    · have hsub : Set.Icc y t ⊆ Set.Icc c d :=
        fun z hz ↦ ⟨hy.1.trans hz.1, hz.2.trans ht.2⟩
      obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hlt
        (fun z hz ↦ (hdiff_df z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff_df z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
      have hdiv : deriv f y - deriv f t = deriv (deriv f) z * (y - t) := by
        have := hz_eq
        rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at this
        linarith
      rw [ht0, sub_zero] at hdiv
      have hyt : |y - t| ≤ d - c := by rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [hy.1, ht.2]
      calc |deriv f y| = |deriv (deriv f) z| * |y - t| := by rw [hdiv, abs_mul]
        _ ≤ M * (d - c) := mul_le_mul (hbound z (hsub ⟨hz.1.le, hz.2.le⟩)) hyt (abs_nonneg _) hM0
    · rw [ht0, abs_zero]; exact mul_nonneg hM0 hcd
    · have hsub : Set.Icc t y ⊆ Set.Icc c d :=
        fun z hz ↦ ⟨ht.1.trans hz.1, hz.2.trans hy.2⟩
      obtain ⟨z, hz, hz_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hgt
        (fun z hz ↦ (hdiff_df z (hsub hz)).continuousAt.continuousWithinAt)
        (fun z hz ↦ (hdiff_df z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
      have hdiv : deriv f y - deriv f t = deriv (deriv f) z * (y - t) := by
        have := hz_eq
        rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at this
        linarith
      rw [ht0, sub_zero] at hdiv
      have hyt : |y - t| ≤ d - c := by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.1, hy.2]
      calc |deriv f y| = |deriv (deriv f) z| * |y - t| := by rw [hdiv, abs_mul]
        _ ≤ M * (d - c) := mul_le_mul (hbound z (hsub ⟨hz.1.le, hz.2.le⟩)) hyt (abs_nonneg _) hM0
  rcases lt_trichotomy x t with hlt | rfl | hgt
  · have hsub : Set.Icc x t ⊆ Set.Icc c d := fun z hz ↦ ⟨hx.1.trans hz.1, hz.2.trans ht.2⟩
    obtain ⟨y, hy, hy_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt
      (fun z hz ↦ (hdiff_f z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff_f z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
    have hdiv : f x - f t = deriv f y * (x - t) := by
      have := hy_eq
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at this
      linarith
    have hxt : |x - t| ≤ d - c := by rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [hx.1, ht.2]
    calc |f x - f t| = |deriv f y| * |x - t| := by rw [hdiv, abs_mul]
      _ ≤ M * (d - c) * (d - c) :=
        mul_le_mul (hdf_le y (hsub ⟨hy.1.le, hy.2.le⟩)) hxt (abs_nonneg _) (mul_nonneg hM0 hcd)
      _ = M * (d - c) ^ 2 := by ring
  · rw [sub_self, abs_zero]; positivity
  · have hsub : Set.Icc t x ⊆ Set.Icc c d := fun z hz ↦ ⟨ht.1.trans hz.1, hz.2.trans hx.2⟩
    obtain ⟨y, hy, hy_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hgt
      (fun z hz ↦ (hdiff_f z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hdiff_f z (hsub ⟨hz.1.le, hz.2.le⟩)).hasDerivAt)
    have hdiv : f x - f t = deriv f y * (x - t) := by
      have := hy_eq
      rw [eq_div_iff (sub_ne_zero.mpr hgt.ne')] at this
      linarith
    have hxt : |x - t| ≤ d - c := by rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [ht.1, hx.2]
    calc |f x - f t| = |deriv f y| * |x - t| := by rw [hdiv, abs_mul]
      _ ≤ M * (d - c) * (d - c) :=
        mul_le_mul (hdf_le y (hsub ⟨hy.1.le, hy.2.le⟩)) hxt (abs_nonneg _) (mul_nonneg hM0 hcd)
      _ = M * (d - c) ^ 2 := by ring

private lemma phi2_p0_mem_sharp {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A2 B2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi2 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p₀) u → u = t₀)
    (heq : |phi2 p₀ t₀| = phi2_b p₀) :
    p₀ ∈ Set.Ioo (0.0002523411 : ℝ) 0.00025234115 := by
  set p_lo : ℝ := 0.0002523411
  set p_hi : ℝ := 0.00025234115
  set x_star : ℝ := 1.305656
  set a_int : ℝ := 1.3056
  set b_int : ℝ := 1.3057
  have hx_mem : x_star ∈ Set.Ioo 0 (π / 2) := ⟨by norm_num [x_star], by linarith [Real.pi_gt_d4]⟩
  obtain ⟨_, hneg₀, hle₀, _, _, _⟩ := statement2_iv_v.2 p₀ hp₀ t₀ ht₀ hmin hextr heq
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hmono_b : phi2_b p₀ ≤ phi2_b p_lo := phi2_b_strictMono.monotone hle
    have hmono_phi : phi2 p₀ x_star ≤ phi2 p_lo x_star := by
      have hmul : p₀ * x_star ^ 6 ≤ p_lo * x_star ^ 6 :=
        mul_le_mul_of_nonneg_right hle (by positivity)
      rw [phi2_apply, phi2_apply]
      exact add_le_add le_rfl hmul
    have hsin8 : Real.sinMaclaurinPoly 8 x_star ≤ Real.sin x_star :=
      Real.sinMaclaurin_le_sin (by decide) (by norm_num [x_star]) (by norm_num [x_star])
    have hcos7 : Real.cos x_star ≤ Real.cosMaclaurinPoly 7 x_star :=
      Real.cos_le_cosMaclaurin (by decide) (by norm_num [x_star])
    have hdiv8 : Real.sinMaclaurinPoly 8 x_star / x_star ≤ Real.sin x_star / x_star :=
      div_le_div_of_nonneg_right hsin8 (by norm_num [x_star])
    have hdivc : (Real.cos x_star + 2) / 3 ≤ (Real.cosMaclaurinPoly 7 x_star + 2) / 3 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hphi_hi : phi2 p_lo x_star ≤
        -Real.sinMaclaurinPoly 8 x_star / x_star + (Real.cosMaclaurinPoly 7 x_star + 2) / 3 -
          x_star ^ 4 / 180 + p_lo * x_star ^ 6 := by
      rw [phi2_apply, neg_div, neg_div]
      linarith
    rw [sinMaclaurinPoly_eight_eq, cosMaclaurinPoly_seven_eq] at hphi_hi
    have hb_hi := (phi2_b_bounds_at (by norm_num [p_lo] : 0 ≤ p_lo)).2
    have hnum_neg : phi2 p_lo x_star + phi2_b p_lo < 0 := by
      dsimp only [p_lo, x_star] at hphi_hi hb_hi ⊢
      linarith [show (-(1.305656 - 1.305656 ^ 3 / 6 + 1.305656 ^ 5 / 120 -
          1.305656 ^ 7 / 5040 + 1.305656 ^ 9 / 362880 - 1.305656 ^ 11 / 39916800 +
          1.305656 ^ 13 / 6227020800 - 1.305656 ^ 15 / 1307674368000) / 1.305656 +
          ((1 - 1.305656 ^ 2 / 2 + 1.305656 ^ 4 / 24 - 1.305656 ^ 6 / 720 +
          1.305656 ^ 8 / 40320 - 1.305656 ^ 10 / 3628800 + 1.305656 ^ 12 / 479001600) + 2) / 3 -
          1.305656 ^ 4 / 180 + 0.0002523411 * 1.305656 ^ 6) +
          (-2 / 3.14159265358980 + 2 / 3 - 3.14159265358979 ^ 4 / 2880 +
          3.14159265358980 ^ 6 / 64 * 0.0002523411) < (0 : ℝ) by norm_num]
    have hneg_le : -phi2 p₀ x_star ≤ phi2_b p₀ := (neg_le_abs _).trans (hle₀ x_star hx_mem)
    linarith
  · by_contra hle; push Not at hle
    have hA_lt_hi : A2 < p_hi := lt_trans A2_bounds.2 (by norm_num [p_hi])
    have hhi_lt_B : p_hi < B2 := lt_trans (by norm_num [p_hi]) B2_bounds.1
    obtain ⟨t_hi, ht_hi, ht_strict, hmin_hi, hextr_hi⟩ :=
      phi2_nike_of_mem_Ioo ⟨hA_lt_hi, hhi_lt_B⟩
    have ha_gt : 0 < a_int := by norm_num [a_int]
    have hb_lt : b_int < π / 2 := by dsimp only [b_int]; linarith [Real.pi_gt_d4]
    have hda_neg : deriv (phi2 p_hi) a_int < 0 := by
      rw [(phi2_hasDerivAt p_hi ha_gt.ne').deriv, phi2Deriv]
      have hsin8 : Real.sinMaclaurinPoly 8 a_int ≤ Real.sin a_int :=
        Real.sinMaclaurin_le_sin (by decide) ha_gt.le (by norm_num [a_int])
      have hsin7 : Real.sin a_int ≤ Real.sinMaclaurinPoly 7 a_int :=
        Real.sin_le_sinMaclaurin (by decide) ha_gt.le (by norm_num [a_int])
      have hcos8 : Real.cosMaclaurinPoly 8 a_int ≤ Real.cos a_int :=
        Real.cosMaclaurin_le_cos (by decide) (by norm_num [a_int])
      have hterm_s : Real.sin a_int / a_int ^ 2 ≤ Real.sinMaclaurinPoly 7 a_int / a_int ^ 2 :=
        div_le_div_of_nonneg_right hsin7 (by positivity)
      have hterm_c : Real.cosMaclaurinPoly 8 a_int / a_int ≤ Real.cos a_int / a_int :=
        div_le_div_of_nonneg_right hcos8 ha_gt.le
      rw [sinMaclaurinPoly_eight_eq] at hsin8
      rw [sinMaclaurinPoly_seven_eq] at hterm_s
      rw [cosMaclaurinPoly_eight_eq] at hterm_c
      dsimp only [p_hi, a_int] at hsin8 hterm_s hterm_c ⊢
      linarith [show 6 * 0.00025234115 * 1.3056 ^ 5 - 1.3056 ^ 3 / 45 -
          (1.3056 - 1.3056 ^ 3 / 6 + 1.3056 ^ 5 / 120 - 1.3056 ^ 7 / 5040 +
          1.3056 ^ 9 / 362880 - 1.3056 ^ 11 / 39916800 + 1.3056 ^ 13 / 6227020800 -
          1.3056 ^ 15 / 1307674368000) / 3 -
          (1 - 1.3056 ^ 2 / 2 + 1.3056 ^ 4 / 24 - 1.3056 ^ 6 / 720 +
          1.3056 ^ 8 / 40320 - 1.3056 ^ 10 / 3628800 + 1.3056 ^ 12 / 479001600 -
          1.3056 ^ 14 / 87178291200) / 1.3056 +
          (1.3056 - 1.3056 ^ 3 / 6 + 1.3056 ^ 5 / 120 - 1.3056 ^ 7 / 5040 +
          1.3056 ^ 9 / 362880 - 1.3056 ^ 11 / 39916800 + 1.3056 ^ 13 / 6227020800) /
          1.3056 ^ 2 < (0 : ℝ) by norm_num]
    have hdb_pos : 0 < deriv (phi2 p_hi) b_int := by
      have hb_pos : (0 : ℝ) < b_int := by norm_num [b_int]
      rw [(phi2_hasDerivAt p_hi hb_pos.ne').deriv, phi2Deriv]
      have hsin8 : Real.sinMaclaurinPoly 8 b_int ≤ Real.sin b_int :=
        Real.sinMaclaurin_le_sin (by decide) hb_pos.le (by norm_num [b_int])
      have hsin7 : Real.sin b_int ≤ Real.sinMaclaurinPoly 7 b_int :=
        Real.sin_le_sinMaclaurin (by decide) hb_pos.le (by norm_num [b_int])
      have hcos7 : Real.cos b_int ≤ Real.cosMaclaurinPoly 7 b_int :=
        Real.cos_le_cosMaclaurin (by decide) (by norm_num [b_int])
      have hterm_s : Real.sinMaclaurinPoly 8 b_int / b_int ^ 2 ≤ Real.sin b_int / b_int ^ 2 :=
        div_le_div_of_nonneg_right hsin8 (by positivity)
      have hterm_c : Real.cos b_int / b_int ≤ Real.cosMaclaurinPoly 7 b_int / b_int :=
        div_le_div_of_nonneg_right hcos7 hb_pos.le
      rw [sinMaclaurinPoly_seven_eq] at hsin7
      rw [sinMaclaurinPoly_eight_eq] at hterm_s
      rw [cosMaclaurinPoly_seven_eq] at hterm_c
      dsimp only [p_hi, b_int] at hsin7 hterm_s hterm_c ⊢
      linarith [show (0 : ℝ) < 6 * 0.00025234115 * 1.3057 ^ 5 - 1.3057 ^ 3 / 45 -
          (1.3057 - 1.3057 ^ 3 / 6 + 1.3057 ^ 5 / 120 - 1.3057 ^ 7 / 5040 +
          1.3057 ^ 9 / 362880 - 1.3057 ^ 11 / 39916800 + 1.3057 ^ 13 / 6227020800) / 3 -
          (1 - 1.3057 ^ 2 / 2 + 1.3057 ^ 4 / 24 - 1.3057 ^ 6 / 720 +
          1.3057 ^ 8 / 40320 - 1.3057 ^ 10 / 3628800 + 1.3057 ^ 12 / 479001600) / 1.3057 +
          (1.3057 - 1.3057 ^ 3 / 6 + 1.3057 ^ 5 / 120 - 1.3057 ^ 7 / 5040 +
          1.3057 ^ 9 / 362880 - 1.3057 ^ 11 / 39916800 + 1.3057 ^ 13 / 6227020800 -
          1.3057 ^ 15 / 1307674368000) / 1.3057 ^ 2 by norm_num]
    have ht_ab : t_hi ∈ Set.Ioo a_int b_int := by
      refine mem_Ioo_of_unique_min ha_gt (by norm_num [a_int, b_int]) hb_lt ht_hi
        ((phi2_continuousOn_Ioi p_hi).mono Set.Ioo_subset_Ioi_self)
        (phi2_hasDerivAt p_hi ha_gt.ne').differentiableAt
        (phi2_hasDerivAt p_hi (by norm_num [b_int])).differentiableAt
        ht_strict hextr_hi hda_neg hdb_pos
    have hsub_Ioo : Set.Icc a_int b_int ⊆ Set.Ioo 0 (π / 2) :=
      fun y hy ↦ ⟨ha_gt.trans_le hy.1, hy.2.trans_lt hb_lt⟩
    have hdiff_f : ∀ y ∈ Set.Icc a_int b_int, DifferentiableAt ℝ (phi2 p_hi) y := fun y hy ↦
      (phi2_hasDerivAt p_hi (hsub_Ioo hy).1.ne').differentiableAt
    have hdiff_df : ∀ y ∈ Set.Icc a_int b_int, DifferentiableAt ℝ (deriv (phi2 p_hi)) y :=
      fun y hy ↦ (deriv_phi2_hasDerivAt p_hi (hsub_Ioo hy)).differentiableAt
    have ht_zero : deriv (phi2 p_hi) t_hi = 0 := hmin_hi.deriv_eq_zero
    have hbound_d2 : ∀ y ∈ Set.Icc a_int b_int, |deriv (deriv (phi2 p_hi)) y| ≤ 0.005 :=
      fun y hy ↦ by
        rw [(deriv_phi2_hasDerivAt p_hi (hsub_Ioo hy)).deriv]
        exact phi2Deriv2_abs_le_on y hy
    have hmvt := double_mvt_abs_sub_le ⟨ht_ab.1.le, ht_ab.2.le⟩
      (⟨by norm_num [a_int, x_star], by norm_num [x_star, b_int]⟩ : x_star ∈ Set.Icc a_int b_int)
      hdiff_f hdiff_df ht_zero hbound_d2
    have hsin7 : Real.sin x_star ≤ Real.sinMaclaurinPoly 7 x_star :=
      Real.sin_le_sinMaclaurin (by decide) (by norm_num [x_star]) (by norm_num [x_star])
    have hcos8 : Real.cosMaclaurinPoly 8 x_star ≤ Real.cos x_star :=
      Real.cosMaclaurin_le_cos (by decide) (by norm_num [x_star])
    have hdiv7 : Real.sin x_star / x_star ≤ Real.sinMaclaurinPoly 7 x_star / x_star :=
      div_le_div_of_nonneg_right hsin7 (by norm_num [x_star])
    have hdivc : (Real.cosMaclaurinPoly 8 x_star + 2) / 3 ≤ (Real.cos x_star + 2) / 3 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have hphi_lo :
        -Real.sinMaclaurinPoly 7 x_star / x_star + (Real.cosMaclaurinPoly 8 x_star + 2) / 3 -
          x_star ^ 4 / 180 + p_hi * x_star ^ 6 ≤ phi2 p_hi x_star := by
      rw [phi2_apply, neg_div, neg_div]
      linarith
    rw [sinMaclaurinPoly_seven_eq, cosMaclaurinPoly_eight_eq] at hphi_lo
    have hb_lo := (phi2_b_bounds_at (by norm_num [p_hi] : 0 ≤ p_hi)).1
    have hdiff_pos : 0.005 * (b_int - a_int) ^ 2 < phi2 p_hi x_star + phi2_b p_hi := by
      dsimp only [p_hi, x_star, a_int, b_int] at hphi_lo hb_lo ⊢
      linarith [show (0.005 : ℝ) * (1.3057 - 1.3056) ^ 2 <
          (-(1.305656 - 1.305656 ^ 3 / 6 + 1.305656 ^ 5 / 120 - 1.305656 ^ 7 / 5040 +
          1.305656 ^ 9 / 362880 - 1.305656 ^ 11 / 39916800 +
          1.305656 ^ 13 / 6227020800) / 1.305656 +
          ((1 - 1.305656 ^ 2 / 2 + 1.305656 ^ 4 / 24 - 1.305656 ^ 6 / 720 +
          1.305656 ^ 8 / 40320 - 1.305656 ^ 10 / 3628800 + 1.305656 ^ 12 / 479001600 -
          1.305656 ^ 14 / 87178291200) + 2) / 3 - 1.305656 ^ 4 / 180 +
          0.00025234115 * 1.305656 ^ 6) +
          (-2 / 3.14159265358979 + 2 / 3 - 3.14159265358980 ^ 4 / 2880 +
          3.14159265358979 ^ 6 / 64 * 0.00025234115) by norm_num]
    have hthi_pos : 0 < phi2 p_hi t_hi + phi2_b p_hi := by
      have hsub : phi2 p_hi x_star - phi2 p_hi t_hi < phi2 p_hi x_star + phi2_b p_hi :=
        lt_of_le_of_lt (abs_le.mp hmvt).2 hdiff_pos
      linarith only [hsub]
    have hmono_b : phi2_b p_hi ≤ phi2_b p₀ := phi2_b_strictMono.monotone hle
    have hmono_phi : phi2 p_hi t₀ ≤ phi2 p₀ t₀ := by
      have hmul : p_hi * t₀ ^ 6 ≤ p₀ * t₀ ^ 6 :=
        mul_le_mul_of_nonneg_right hle (pow_nonneg ht₀.1.le 6)
      rw [phi2_apply, phi2_apply]
      exact add_le_add le_rfl hmul
    have hmin_t : phi2 p_hi t_hi ≤ phi2 p_hi t₀ := by
      by_cases hteq : t₀ = t_hi
      · rw [hteq]
      · exact (ht_strict t₀ ht₀ hteq).le
    rw [abs_of_neg hneg₀] at heq
    linarith

/-- Certified rational bracket `p₀ ∈ (0.00025234, 0.00025235)` for the minimax parameter `p₀`
of Statement 2. -/
theorem statement2_p0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A2 B2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi2 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p₀) u → u = t₀)
    (heq : |phi2 p₀ t₀| = phi2_b p₀) :
    p₀ ∈ Set.Ioo (0.00025234 : ℝ) 0.00025235 := by
  have hs := phi2_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- Certified rational bracket `d₀ = phi2_b p₀ ∈ (0.000014887, 0.000014888)` for the minimax
approximation error of Statement 2. -/
theorem statement2_d0_bounds {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Ioo A2 B2)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo 0 (π / 2)) (hmin : IsLocalMin (phi2 p₀) t₀)
    (hextr : ∀ u ∈ Set.Ioo 0 (π / 2), IsLocalExtr (phi2 p₀) u → u = t₀)
    (heq : |phi2 p₀ t₀| = phi2_b p₀) :
    phi2_b p₀ ∈ Set.Ioo (0.000014887 : ℝ) 0.000014888 := by
  have hs := phi2_p0_mem_sharp hp₀ ht₀ hmin hextr heq
  have hlo : phi2_b (0.0002523411 : ℝ) < phi2_b p₀ := phi2_b_strictMono hs.1
  have hhi : phi2_b p₀ < phi2_b (0.00025234115 : ℝ) := phi2_b_strictMono hs.2
  have hb_lo := (phi2_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.0002523411)).1
  have hb_hi := (phi2_b_bounds_at (by norm_num : (0 : ℝ) ≤ 0.00025234115)).2
  constructor
  · linarith [show (0.000014887 : ℝ) < -2 / 3.14159265358979 + 2 / 3 -
      3.14159265358980 ^ 4 / 2880 + 3.14159265358979 ^ 6 / 64 * 0.0002523411 by norm_num]
  · linarith [show -2 / (3.14159265358980 : ℝ) + 2 / 3 - 3.14159265358979 ^ 4 / 2880 +
      3.14159265358980 ^ 6 / 64 * 0.00025234115 < 0.000014888 by norm_num]

/-! ### 3. Proposition 2 and Mortici's Theorem 2 -/

/-- Proposition 2: sharp sixth-order inequality on `(0, π / 2)` with best-possible constants
`A2` and `B2`. -/
theorem proposition2 :
    (∀ x ∈ Set.Ioo 0 (π / 2),
      -x ^ 4 / 180 + A2 * x ^ 6 < Real.sin x / x - (Real.cos x + 2) / 3 ∧
        Real.sin x / x - (Real.cos x + 2) / 3 < -x ^ 4 / 180 + B2 * x ^ 6) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        -x ^ 4 / 180 + p * x ^ 6 ≤ Real.sin x / x - (Real.cos x + 2) / 3) → p ≤ A2) ∧
    (∀ p : ℝ,
      (∀ x ∈ Set.Ioo 0 (π / 2),
        Real.sin x / x - (Real.cos x + 2) / 3 ≤ -x ^ 4 / 180 + p * x ^ 6) → B2 ≤ p) := by
  have hpi2 : 0 < π / 2 := half_pos Real.pi_pos
  refine ⟨fun x hx ↦ ⟨(statement2_i A2 ⟨A2_pos, le_rfl⟩ x hx).2,
      (statement2_iii B2 le_rfl x hx).1⟩, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine ge_of_tendsto g2_tendsto_nhdsLT_pi_div_two ?_
    filter_upwards [Ioo_mem_nhdsLT hpi2] with x hx
    have hphi : phi2 p x ≤ 0 := by rw [phi2_apply, neg_div]; linarith [hp x hx]
    rw [phi2_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hphi (pow_pos hx.1 6))
  · refine le_of_tendsto g2_tendsto_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT hpi2] with x hx
    have hphi : 0 ≤ phi2 p x := by rw [phi2_apply, neg_div]; linarith [hp x hx]
    rw [phi2_eq_sub_mul hx.1.ne'] at hphi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hphi (pow_pos hx.1 6))

/-- Mortici's Theorem 2: for every `x ∈ (0, π / 2)`,
`-x ^ 4 / 180 < sin x / x - (cos x + 2) / 3 < -x ^ 4 / 180 + 1 / 3780 * x ^ 6`. -/
theorem theorem2_mortici :
    ∀ x ∈ Set.Ioo 0 (π / 2),
      -x ^ 4 / 180 < Real.sin x / x - (Real.cos x + 2) / 3 ∧
        Real.sin x / x - (Real.cos x + 2) / 3 < -x ^ 4 / 180 + 1 / 3780 * x ^ 6 := by
  intro x hx
  have hprop := proposition2.1 x hx
  have htail : 0 < A2 * x ^ 6 := mul_pos A2_pos (pow_pos hx.1 6)
  refine ⟨by linarith [hprop.1], ?_⟩
  rw [B2_def] at hprop
  exact hprop.2

end

end Papers.arxiv_2404_05733
