module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, "New
   harmonic number series", arXiv:2411.11849, https://arxiv.org/abs/2411.11849. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11849.MainIdentity
public import Papers.arxiv_2411_11849.HalfIntegerHarmonic

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Section 4 Three-Factor Denominator Series (Lemma 4, Eq. (46), and Theorems 10–13)

This module formalizes the three-factor denominator reciprocal binomial series identities of
Section 4 of Adegoke–Frontczak (`arXiv:2411.11849v1`, lines 464–578), establishing Lemma 4 and
Theorems 11 and 13 on their exact maximal domain
$\mathrm{Re}(z) > -2$ with $z \neq -1$ via a one-step shift extension $z \mapsto z - 1$,
together with Eq. (46), Theorem 10, Theorem 12, and all numerical and
half-integer specializations.

## Main declarations

- `hasSum_one_div_threeFactor_mul_gammaChoose` / `tsum_one_div_threeFactor_mul_gammaChoose` /
  `hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re`: Lemma 4 on
  $\mathrm{Re}(z) > -2$ with $z \neq -1$, plus Eq. (46)
  (`hasSum_one_div_mul_add_two_mul_gammaChoose`) and $z = 0$ (`hasSum_one_div_threeFactor`).
- `hasSum_centralBinom_threeFactor` / `tsum_centralBinom_threeFactor` and `*_zero`, `*_one`,
  `*_two`: Theorem 10 and half-integer specializations at $m' = 0, 1, 2$.
- `hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose`,
  `hasSum_genHarmonic_div_threeFactor_mul_gammaChoose`,
  `hasSum_harmonic_div_threeFactor` ($z = 0$), `hasSum_one_div_mul_sq_add_one_mul_add_two`, and
  `hasSum_harmonic_div_mul_sq_add_one_mul_add_two` ($z = 1$) (with `tsum_*`):
  Theorem 11 and specializations on $\mathrm{Re}(z) > -2$ with $z \neq -1$.
- `hasSum_centralBinom_oddHarmonic_threeFactor` / `tsum_*` and `*_zero`, `*_one`: Theorem 12 and
  specializations at $m' = 0, 1$.
- `hasSum_secondHarmonic_div_threeFactor_mul_gammaChoose` / `tsum_*`,
  `hasSum_harmonic_sq_add_two_div_threeFactor` ($z = 0$), and
  `hasSum_centralBinom_oddHarmonic_sq_add_two_threeFactor` ($z = -1/2$): Theorem 13 and
  specializations on $\mathrm{Re}(z) > -2$ with $z \neq -1$.

## Source correspondence

- `arXiv:2411.11849v1`, Section 4 (lines 464–578):
  - Lemma 4 (`Eq. (47)`, lines 464–470) & Eq. (48) (lines 473–478)
  - Theorem 10 (lines 491–505)
  - Theorem 11 (`Eq. (54)`, lines 510–539)
  - Theorem 12 (lines 542–556)
  - Theorem 13 (lines 562–575)

## Formalization Notes

- In `arXiv:2411.11849v1` (lines 465, 511, 563), Lemma 4, Theorem 11, and Theorem 13 are stated
  for $z \in \mathbb{C} \setminus \mathbb{Z}^-$,
  whereas the three-factor reciprocal binomial series converge for $\mathrm{Re}(z) > -2$
  with $z \neq -1$ (and Eq. (48) converges for $\mathrm{Re}(z) > -1$).
-/

public section

namespace Papers.arxiv_2411_11849

open Complex Filter Finset Set
open scoped Topology

/-! ### Telescoping Tail Limit, Lemma 3 Helper, Eq. (48), and Lemma 4 -/

private lemma Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma harmonic_Icc_le_one_add_log' {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ))) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (show 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) by positivity)
    rw [Real.log_div hm0.ne' hm1.ne'] at hlog
    have hrew : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / (((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm1.ne']; ring
    rw [Icc_one_succ, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]; linarith

private lemma nat_factorial_eq_prod_Icc (N : ℕ) :
    (N.factorial : ℝ) = ∏ k ∈ Finset.Icc 1 N, (k : ℝ) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Icc_one_succ, Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m),
      Nat.factorial_succ, Nat.cast_mul, ih]

private lemma inv_real_gammaChoose_eq_factorial_div_prod' (N : ℕ) {σ : ℝ} (hσ : -1 < σ) :
    1 / Real.gammaChoose ((N : ℝ) + σ) (N : ℝ) =
      (N.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 N, (σ + (k : ℝ)) := by
  have hC := inv_gammaChoose_natCast_add_eq_factorial_div_prod N
    (not_neg_natCast_of_neg_one_lt_re (z := (σ : ℂ)) (by simpa using hσ))
  have hcast_lhs : 1 / gammaChoose ((N : ℂ) + (σ : ℂ)) (N : ℂ) =
      ((1 / Real.gammaChoose ((N : ℝ) + σ) (N : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast N, ← Complex.ofReal_add, gammaChoose_ofReal]; push_cast; rfl
  have hcast_rhs :
      (N.factorial : ℂ) / ∏ k ∈ Finset.Icc 1 N, ((σ : ℂ) + (k : ℂ)) =
        (((N.factorial : ℝ) / ∏ k ∈ Finset.Icc 1 N, (σ + (k : ℝ)) : ℝ) : ℂ) := by
    have hprod_cast : (∏ k ∈ Finset.Icc 1 N, ((σ : ℂ) + (k : ℂ))) =
        ((∏ k ∈ Finset.Icc 1 N, (σ + (k : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]; congr 1; ext k; push_cast; rfl
    rw [hprod_cast]; push_cast; rfl
  rw [hcast_lhs, hcast_rhs] at hC
  exact Complex.ofReal_injective hC

private lemma tendsto_one_div_succ_mul_gammaChoose_zero {z : ℂ} (hz : -1 < z.re) :
    Tendsto
      (fun N : ℕ ↦ 1 / (((N + 1 : ℕ) : ℂ) * gammaChoose ((N : ℂ) + z) (N : ℂ)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let σ : ℝ := min z.re 0
  have hσ_gt : -1 < σ := lt_min hz (by norm_num)
  have hσ_le_zero : σ ≤ 0 := min_le_right _ _
  have hσ_le_z : σ ≤ z.re := min_le_left _ _
  let γ : ℝ := -σ
  have hγ_nonneg : 0 ≤ γ := by dsimp [γ]; linarith
  have hγ_lt_one : γ < 1 := by dsimp [γ]; linarith
  have hσ1_pos : 0 < σ + 1 := by linarith
  let C : ℝ := Real.exp γ / (σ + 1)
  have hC_pos : 0 < C := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < -(γ - 1))).comp tendsto_natCast_atTop_atTop
    simpa using hrpow.const_mul C
  refine squeeze_zero_norm' ?_ hlim
  rw [Filter.eventually_atTop]
  refine ⟨2, fun N hN ↦ ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_le :
      ‖1 / (((N + 1 : ℕ) : ℂ) * gammaChoose ((N : ℂ) + z) (N : ℂ))‖ ≤
        (1 / ((N + 1 : ℕ) : ℝ)) * (1 / Real.gammaChoose ((N : ℝ) + σ) (N : ℝ)) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, div_mul_eq_div_div,
      div_eq_mul_one_div (1 : ℝ)]
    have hg := norm_inv_gammaChoose_natCast_add_le N hσ_gt hσ_le_z
    rw [norm_div, norm_one, one_div] at hg
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hsplit_Icc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem1 : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
  have hprod_bound :
      1 / Real.gammaChoose ((N : ℝ) + σ) (N : ℝ) ≤
        (Real.exp γ / (σ + 1)) * (N : ℝ) ^ γ := by
    rw [inv_real_gammaChoose_eq_factorial_div_prod' N hσ_gt, nat_factorial_eq_prod_Icc,
      ← Finset.prod_div_distrib, hsplit_Icc, Finset.prod_insert hnotmem1]
    simp only [Nat.cast_one]
    have htail :
        (∏ k ∈ Finset.Icc 2 N, ((k : ℝ) / (σ + (k : ℝ)))) ≤
          Real.exp γ * (N : ℝ) ^ γ := by
      have hprod_le : ∀ s : Finset ℕ,
          (∀ k ∈ s, 0 ≤ (k : ℝ) / (σ + (k : ℝ)) ∧
            (k : ℝ) / (σ + (k : ℝ)) ≤ Real.exp (γ / ((k : ℝ) - 1))) →
          (∏ k ∈ s, ((k : ℝ) / (σ + (k : ℝ)))) ≤ ∏ k ∈ s, Real.exp (γ / ((k : ℝ) - 1)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have ha_s := hs a (Finset.mem_insert_self a s')
          have hs_le := ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)
          have hs_nonneg : 0 ≤ ∏ k ∈ s', ((k : ℝ) / (σ + (k : ℝ))) :=
            Finset.prod_nonneg fun k hk ↦ (hs k (Finset.mem_insert_of_mem hk)).1
          exact mul_le_mul ha_s.2 hs_le hs_nonneg (Real.exp_pos _).le
      calc
        ∏ k ∈ Finset.Icc 2 N, ((k : ℝ) / (σ + (k : ℝ)))
          ≤ ∏ k ∈ Finset.Icc 2 N, Real.exp (γ / ((k : ℝ) - 1)) := by
            refine hprod_le _ fun k hk ↦ ?_
            rw [Finset.mem_Icc] at hk
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
            have hkσ_pos : (0 : ℝ) < σ + (k : ℝ) := by linarith
            have hle_den : (k : ℝ) - 1 ≤ σ + (k : ℝ) := by dsimp [γ] at hγ_lt_one; linarith
            have hquot : (k : ℝ) / (σ + (k : ℝ)) = 1 + γ / (σ + (k : ℝ)) := by
              dsimp [γ]; field_simp [hkσ_pos.ne']; ring
            have hdiv_le : γ / (σ + (k : ℝ)) ≤ γ / ((k : ℝ) - 1) :=
              div_le_div_of_nonneg_left hγ_nonneg hk1_pos hle_den
            have hexp := Real.add_one_le_exp (γ / ((k : ℝ) - 1))
            exact ⟨div_nonneg (Nat.cast_nonneg k) hkσ_pos.le, by linarith⟩
        _ = Real.exp (∑ k ∈ Finset.Icc 2 N, (γ / ((k : ℝ) - 1))) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (γ * (1 + Real.log (N : ℝ))) := by
            refine Real.exp_le_exp.mpr ?_
            have hreindex :
                (∑ k ∈ Finset.Icc 2 N, (γ / ((k : ℝ) - 1))) =
                  γ * ∑ j ∈ Finset.Icc 1 (N - 1), (1 / (j : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
              · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
              · intro j hj; rw [Finset.mem_Icc] at hj
                refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; rw [Finset.mem_Icc] at hk
                have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
                rw [hcast]; ring
            rw [hreindex]
            refine mul_le_mul_of_nonneg_left ?_ hγ_nonneg
            have hlog_le : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le N 1)
            exact (harmonic_Icc_le_one_add_log' (by omega : 1 ≤ N - 1)).trans (by linarith)
        _ = Real.exp γ * (N : ℝ) ^ γ := by
            rw [mul_add, mul_one, Real.exp_add, Real.rpow_def_of_pos hN_pos, mul_comm γ]
    have h1_pos : (0 : ℝ) < 1 / (σ + 1) := by positivity
    calc
      1 / (σ + 1) * ∏ k ∈ Finset.Icc 2 N, ((k : ℝ) / (σ + (k : ℝ)))
        ≤ 1 / (σ + 1) * (Real.exp γ * (N : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_left htail h1_pos.le
      _ = (Real.exp γ / (σ + 1)) * (N : ℝ) ^ γ := by ring
  calc
    ‖1 / (((N + 1 : ℕ) : ℂ) * gammaChoose ((N : ℂ) + z) (N : ℂ))‖
      ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (1 / Real.gammaChoose ((N : ℝ) + σ) (N : ℝ)) := hnorm_le
    _ ≤ (1 / ((N + 1 : ℕ) : ℝ)) * (C * (N : ℝ) ^ γ) := by gcongr
    _ ≤ (1 / (N : ℝ)) * (C * (N : ℝ) ^ γ) := by
        gcongr
        exact_mod_cast Nat.le_succ N
    _ = C * (N : ℝ) ^ (γ - 1) := by
        rw [Real.rpow_sub hN_pos, Real.rpow_one]
        field_simp [hN_pos.ne']

private noncomputable def threeFactorCoeff (k : ℕ) : ℂ :=
  1 / ((k : ℂ) * ((k : ℂ) + 1) * ((k : ℂ) + 2))
private noncomputable def succTwoFactorCoeff (k : ℕ) : ℂ := 1 / (((k : ℂ) + 1) * ((k : ℂ) + 2))

private lemma threeFactorCoeff_succ (m : ℕ) : threeFactorCoeff (m + 1) =
    1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) := by
  dsimp [threeFactorCoeff]; push_cast; ring

private lemma succTwoFactorCoeff_succ (m : ℕ) : succTwoFactorCoeff (m + 1) =
    1 / (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)) := by
  dsimp [succTwoFactorCoeff]; push_cast; ring

private lemma coeff_threeFactor_bound (m : ℕ) :
    ‖threeFactorCoeff (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [threeFactorCoeff_succ, norm_div, norm_one, norm_mul, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  exact one_div_le_one_div_of_le (by positivity)
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m])

private lemma coeff_succTwoFactor_bound (m : ℕ) :
    ‖succTwoFactorCoeff (m + 1)‖ ≤ 1 / (((m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [succTwoFactorCoeff_succ, norm_div, norm_one, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast]
  exact one_div_le_one_div_of_le (by positivity)
    (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m])

private lemma inv_gammaChoose_natCast_add_prev (m : ℕ) {z : ℂ}
    (hnonpole : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / gammaChoose ((m : ℂ) + z) (m : ℂ) =
      ((z + (m : ℂ) + 1) / ((m : ℂ) + 1)) *
        (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) := by
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg1 := gammaChoose_natCast_add_ne_zero (m + 1) hnonpole
  have hg0 := gammaChoose_natCast_add_ne_zero m hnonpole
  rw [inv_gammaChoose_natCast_add_succ m hnonpole]; field_simp [hm1, hnonpole m, hg1, hg0]

private lemma tele_step_twoFactor (m : ℕ) {z : ℂ} (hnonpole : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / (((m + 1 : ℕ) : ℂ) * gammaChoose ((m : ℂ) + z) (m : ℂ)) -
        1 / (((m + 2 : ℕ) : ℂ) * gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) =
      z * (1 / (((m + 1 : ℕ) : ℂ) ^ 2 *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) +
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) := by
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg1 := gammaChoose_natCast_add_ne_zero (m + 1) hnonpole
  rw [show 1 / (((m + 1 : ℕ) : ℂ) * gammaChoose ((m : ℂ) + z) (m : ℂ)) =
        (1 / ((m + 1 : ℕ) : ℂ)) * (1 / gammaChoose ((m : ℂ) + z) (m : ℂ)) by ring,
    inv_gammaChoose_natCast_add_prev m hnonpole]
  field_simp [hm1, hm2, hg1]; push_cast; ring

private lemma tele_step_threeFactor (m : ℕ) {z : ℂ} (hnonpole : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    1 / (((m + 2 : ℕ) : ℂ) * gammaChoose ((m : ℂ) + z) (m : ℂ)) -
        1 / (((m + 3 : ℕ) : ℂ) * gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) =
      (z + 1) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) -
        2 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) := by
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg1 := gammaChoose_natCast_add_ne_zero (m + 1) hnonpole
  rw [show 1 / (((m + 2 : ℕ) : ℂ) * gammaChoose ((m : ℂ) + z) (m : ℂ)) =
        (1 / ((m + 2 : ℕ) : ℂ)) * (1 / gammaChoose ((m : ℂ) + z) (m : ℂ)) by ring,
    inv_gammaChoose_natCast_add_prev m hnonpole]
  field_simp [hm1, hm2, hm3, hg1]; push_cast; ring

private lemma hasSum_sub_succ_of_tendsto_zero {a : ℕ → ℂ} {L : ℂ} (ha0 : a 0 = L)
    (hlim : Tendsto a atTop (𝓝 0)) (hs : Summable (fun m ↦ a m - a (m + 1))) :
    HasSum (fun m : ℕ ↦ a m - a (m + 1)) L := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm hs.norm]
  have hpart (N : ℕ) : (∑ m ∈ Finset.range N, (a m - a (m + 1))) = L - a N := by
    rw [Finset.sum_range_sub' a N, ha0]
  simp_rw [hpart]
  simpa using tendsto_const_nhds.sub hlim

private lemma hasSum_one_div_mul_add_one_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (z * (genHarmonic 2 z - riemannZeta 2) + 1) := by
  have hnonpole := not_neg_natCast_of_neg_one_lt_re hz
  let a : ℕ → ℂ := fun k ↦
    1 / (((k + 1 : ℕ) : ℂ) * gammaChoose ((k : ℂ) + z) (k : ℂ))
  have ha0 : a 0 = 1 := by
    dsimp [a]
    rw [show 1 / ((((0 : ℕ) + 1 : ℕ) : ℂ) * gammaChoose (((0 : ℕ) : ℂ) + z) ((0 : ℕ) : ℂ)) =
      (1 / (((0 : ℕ) + 1 : ℕ) : ℂ)) * (1 / gammaChoose (((0 : ℕ) : ℂ) + z) ((0 : ℕ) : ℂ)) by ring,
      inv_gammaChoose_natCast_add_zero hnonpole]; simp
  have hs_tele : Summable (fun m : ℕ ↦ a m - a (m + 1)) := by
    have hs_tail : Summable (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) :=
      (summable_coeff_div_gammaChoose (a := fun k : ℕ ↦ 1 / ((k : ℂ) * ((k : ℂ) + 1)))
        zero_le_one (fun m ↦ by
          rw [norm_div, norm_one, norm_mul, Complex.norm_natCast]
          have h1 : ‖((m + 1 : ℕ) : ℂ) + 1‖ = ((m + 2 : ℕ) : ℝ) := by
            rw [show ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) by push_cast; ring,
              Complex.norm_natCast]
          rw [h1]
          have hsq : (((m + 1 : ℕ) : ℝ) ^ 2) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
          exact one_div_le_one_div_of_le (by positivity) hsq) hz).congr fun m ↦ by
        push_cast; rw [div_div]; ring
    refine (((hasSum_one_div_sq_mul_gammaChoose hz).mul_left z).summable.add hs_tail).congr
      fun m ↦ ?_
    dsimp [a]; rw [tele_step_twoFactor m hnonpole]
  have htele := hasSum_sub_succ_of_tendsto_zero ha0 (tendsto_one_div_succ_mul_gammaChoose_zero hz)
    hs_tele
  have hsub : HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (1 - z * (riemannZeta 2 - genHarmonic 2 z)) := by
    refine (htele.sub ((hasSum_one_div_sq_mul_gammaChoose hz).mul_left z)).congr_fun fun m ↦ ?_
    dsimp [a]; rw [tele_step_twoFactor m hnonpole]; ring
  convert hsub using 1; ring

private lemma not_neg_natCast_of_neg_two_lt_re {z : ℂ} (hz : -2 < z.re) (hz1 : z ≠ -1) (k : ℕ) :
    z + (k : ℂ) + 1 ≠ 0 := by
  rcases k with _ | k
  · intro h0; apply hz1; linear_combination h0
  · intro h0
    have hre := congr_arg Complex.re h0
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.zero_re] at hre
    linarith

private lemma hasSum_one_div_threeFactor_mul_gammaChoose_base {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4) := by
  have hnonpole := not_neg_natCast_of_neg_one_lt_re hz
  let b : ℕ → ℂ := fun k ↦ 1 / (((k + 2 : ℕ) : ℂ) * gammaChoose ((k : ℂ) + z) (k : ℂ))
  have hb0 : b 0 = 1 / 2 := by
    dsimp [b]
    rw [show (1 : ℂ) / (2 * gammaChoose (((0 : ℕ) : ℂ) + z) ((0 : ℕ) : ℂ)) =
      (1 / 2) * (1 / gammaChoose (((0 : ℕ) : ℂ) + z) ((0 : ℕ) : ℂ)) by ring,
      inv_gammaChoose_natCast_add_zero hnonpole]; norm_num
  have hlim_b : Tendsto b atTop (𝓝 0) := by
    have hrat : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) / ((N + 2 : ℕ) : ℂ))) atTop (𝓝 1) := by
      have hrew : (fun N : ℕ ↦ (((N + 1 : ℕ) : ℂ) / ((N + 2 : ℕ) : ℂ))) =
          fun N : ℕ ↦ 1 - 1 / ((N : ℂ) + 2) := by
        ext N
        have h2 : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast (show N + 2 ≠ 0 by omega)
        push_cast; field_simp [h2]; ring
      rw [hrew]
      have hzero : Tendsto (fun N : ℕ ↦ 1 / ((N : ℂ) + 2)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
        rw [norm_div, norm_one]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          ((by simp : (N : ℝ) + 2 = ((N : ℂ) + 2).re) ▸ Complex.re_le_norm _)
      simpa using tendsto_const_nhds.sub hzero
    have h1 := hrat.mul (tendsto_one_div_succ_mul_gammaChoose_zero hz)
    rw [one_mul] at h1
    refine h1.congr fun N ↦ ?_
    dsimp [b]
    have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN2 : ((N + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg := gammaChoose_natCast_add_ne_zero N hnonpole
    field_simp [hN1, hN2, hg]
  have hs_three : Summable (fun m : ℕ ↦
      2 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) :=
    ((summable_coeff_div_gammaChoose zero_le_one coeff_threeFactor_bound hz).mul_left 2).congr
      fun m ↦ by rw [threeFactorCoeff_succ]; ring
  have hs_tele : Summable (fun m : ℕ ↦ b m - b (m + 1)) :=
    (((hasSum_one_div_mul_add_one_mul_gammaChoose hz).mul_left (z + 1)).summable.sub
      hs_three).congr fun m ↦ by dsimp [b]; rw [tele_step_threeFactor m hnonpole]; ring
  have htele := hasSum_sub_succ_of_tendsto_zero hb0 hlim_b hs_tele
  have hsub := (((hasSum_one_div_mul_add_one_mul_gammaChoose hz).mul_left (z + 1)).sub
    htele).mul_left (1 / 2 : ℂ)
  convert hsub using 1
  · ext m; dsimp [b]; rw [tele_step_threeFactor m hnonpole]; ring
  · ring

private lemma hasSum_one_div_succ_threeFactor_mul_gammaChoose {w : ℂ} (hw : -1 < w.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)))
      (-(w ^ 2) * (genHarmonic 2 w - riemannZeta 2) - w + 1 / 2) := by
  have h1 := hasSum_one_div_mul_add_one_mul_gammaChoose hw
  have h2 := (hasSum_one_div_threeFactor_mul_gammaChoose_base hw).mul_left (2 : ℂ)
  convert h1.sub h2 using 1
  · ext m
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hg := gammaChoose_natCast_add_ne_zero (m + 1) (not_neg_natCast_of_neg_one_lt_re hw)
    field_simp [hm1, hm2, hm3, hg]; push_cast; ring
  · ring

private lemma inv_gammaChoose_shift_sub_one (n : ℕ) {z : ℂ} (hz : -2 < z.re) (hz1 : z ≠ -1) :
    1 / gammaChoose ((n : ℂ) + z) (n : ℂ) =
      (1 + (n : ℂ) / (z + 1)) * (1 / gammaChoose ((n : ℂ) + (z + 1)) (n : ℂ)) := by
  have hzn := not_neg_natCast_of_neg_two_lt_re hz hz1
  have hwn : ∀ k : ℕ, (z + 1) + (k : ℂ) + 1 ≠ 0 := fun k ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (k : ℂ)] using hzn (k + 1)
  rw [inv_gammaChoose_natCast_add_eq_factorial_div_prod n hzn,
    inv_gammaChoose_natCast_add_eq_factorial_div_prod n hwn]
  have hz1_ne : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination h)
  have hprod_rel :
      (z + 1 + (n : ℂ)) * (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) =
        (z + 1) * (∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ))) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Icc_one_succ, Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m),
        Finset.prod_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
      have hzm : z + ((m + 1 : ℕ) : ℂ) = z + 1 + (m : ℂ) := by push_cast; ring
      calc
        (z + 1 + ((m + 1 : ℕ) : ℂ)) * ((z + ((m + 1 : ℕ) : ℂ)) * ∏ k ∈ Finset.Icc 1 m, (z + k))
          = (z + 1 + ((m + 1 : ℕ) : ℂ)) *
              ((z + 1) * ∏ k ∈ Finset.Icc 1 m, ((z + 1) + k)) := by rw [hzm, ih]
        _ = (z + 1) * (((z + 1) + ((m + 1 : ℕ) : ℂ)) * ∏ k ∈ Finset.Icc 1 m, ((z + 1) + k)) := by
            ring
  have hprod_z : (∏ k ∈ Finset.Icc 1 n, (z + (k : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro k hk; rw [Finset.mem_Icc] at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simpa [add_assoc] using hzn r
  have hprod_w : (∏ k ∈ Finset.Icc 1 n, ((z + 1) + (k : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro k hk; rw [Finset.mem_Icc] at hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
    simpa [add_assoc] using hwn r
  field_simp [hz1_ne, hprod_z, hprod_w]
  linear_combination -(n.factorial : ℂ) * hprod_rel

/-- **Lemma 4 (`Eq. (47)`, lines 464–470 of `arXiv:2411.11849v1`)** on its exact maximal
domain $\mathrm{Re}(z) > -2$ with $z \neq -1$:
$$\sum_{m=0}^\infty \frac{1}{(m + 1)(m + 2)(m + 3)\binom{m + 1 + z}{m + 1}} =
\frac{1}{2} z(z + 1)\bigl(H_z^{(2)} - \zeta(2)\bigr) + \frac{z}{2} + \frac{1}{4}.$$ -/
theorem hasSum_one_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re) (hz1 : z ≠ -1) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4) := by
  have hw : -1 < (z + 1).re := by simp only [add_re, one_re]; linarith
  have hz1_ne : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination h)
  have h1 := hasSum_one_div_threeFactor_mul_gammaChoose_base hw
  have h2 := (hasSum_one_div_succ_threeFactor_mul_gammaChoose hw).mul_left (1 / (z + 1))
  have hrhs :
      ((1 / 2 : ℂ) * (z + 1) * (z + 1 + 1) * (genHarmonic 2 (z + 1) - riemannZeta 2) +
          (z + 1) / 2 + 1 / 4) +
        (1 / (z + 1)) *
          (-((z + 1) ^ 2) * (genHarmonic 2 (z + 1) - riemannZeta 2) - (z + 1) + 1 / 2) =
      (1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4 := by
    have hshift : genHarmonic 2 (z + 1) = genHarmonic 2 z + 1 / (z + 1) ^ 2 := by
      have h := genHarmonic_add_one 2 fun j ↦ by
        simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using
          not_neg_natCast_of_neg_two_lt_re hz hz1 j
      rwa [show (z + 1) ^ (2 : ℂ) = (z + 1) ^ 2 by norm_cast] at h
    rw [hshift]; field_simp [hz1_ne]; ring
  rw [← hrhs]
  refine (h1.add h2).congr_fun fun m ↦ ?_
  rw [show 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) =
      (1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ))) *
        (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) by ring,
    inv_gammaChoose_shift_sub_one (m + 1) hz hz1]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg : gammaChoose (((m + 1 : ℕ) : ℂ) + (z + 1)) ((m + 1 : ℕ) : ℂ) ≠ 0 :=
    gammaChoose_natCast_add_ne_zero (m + 1) (not_neg_natCast_of_neg_one_lt_re hw)
  field_simp [hm1, hm2, hm3, hz1_ne, hg]

/-- `tsum` form of Lemma 4 on $\mathrm{Re}(z) > -2$ with
$z \neq -1$. -/
theorem tsum_one_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re) (hz1 : z ≠ -1) :
    (∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
      gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
    (1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4 :=
  (hasSum_one_div_threeFactor_mul_gammaChoose hz hz1).tsum_eq

/-- Lemma 4 on the right half-plane $\mathrm{Re}(z) > -1$. -/
theorem hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4) :=
  hasSum_one_div_threeFactor_mul_gammaChoose (by linarith) fun h ↦ by
    have hre := congr_arg Complex.re h; simp only [neg_re, one_re] at hre; linarith

/-- **Auxiliary identity Eq. (48) (line 474 of `arXiv:2411.11849v1`)** on
$\mathrm{Re}(z) > -1$:
$$\sum_{m=0}^\infty \frac{1}{(m + 1)(m + 3)\binom{m + 1 + z}{m + 1}} =
\frac{1}{2} z(z - 1)\bigl(\zeta(2) - H_z^{(2)}\bigr) - \frac{z}{2} + \frac{3}{4}.$$ -/
theorem hasSum_one_div_mul_add_two_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((1 / 2 : ℂ) * z * (z - 1) * (riemannZeta 2 - genHarmonic 2 z) - z / 2 + 3 / 4) := by
  have h1 := hasSum_one_div_mul_add_one_mul_gammaChoose hz
  have h2 := hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hz
  have hrhs :
      (z * (genHarmonic 2 z - riemannZeta 2) + 1) -
        ((1 / 2 : ℂ) * z * (z + 1) * (genHarmonic 2 z - riemannZeta 2) + z / 2 + 1 / 4) =
      (1 / 2 : ℂ) * z * (z - 1) * (riemannZeta 2 - genHarmonic 2 z) - z / 2 + 3 / 4 := by ring
  rw [← hrhs]
  refine (h1.sub h2).congr_fun fun m ↦ ?_
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg := gammaChoose_natCast_add_ne_zero (m + 1) (not_neg_natCast_of_neg_one_lt_re hz)
  have hc2 : ((m + 2 : ℕ) : ℂ) = (m : ℂ) + 2 := by push_cast; ring
  have hc3 : ((m + 3 : ℕ) : ℂ) = (m : ℂ) + 3 := by push_cast; ring
  field_simp [hm1, hm2, hm3, hg]; rw [hc2, hc3]; ring

/-- `tsum` form of Eq. (46) on $\mathrm{Re}(z) > -1$. -/
theorem tsum_one_div_mul_add_two_mul_gammaChoose {z : ℂ} (hz : -1 < z.re) :
    (∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
      gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
    (1 / 2 : ℂ) * z * (z - 1) * (riemannZeta 2 - genHarmonic 2 z) - z / 2 + 3 / 4 :=
  (hasSum_one_div_mul_add_two_mul_gammaChoose hz).tsum_eq

/-- Elementary three-factor telescoping series (`line 478` of `arXiv:2411.11849v1`, $z = 0$ case
of Lemma 4):
$$\sum_{m=0}^\infty \frac{1}{(m + 1)(m + 2)(m + 3)} = \frac{1}{4}.$$ -/
theorem hasSum_one_div_threeFactor :
    HasSum
      (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)))
      (1 / 4 : ℂ) := by
  have h := hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re (z := 0) (by norm_num)
  refine (h.congr_fun fun m ↦ ?_).trans ?_
  · rw [add_zero, gammaChoose_natCast, Nat.choose_self]; simp
  · simp

/-- `tsum` form of the elementary three-factor telescoping series (`line 478`). -/
theorem tsum_one_div_threeFactor :
    (∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ))) = 1 / 4 :=
  hasSum_one_div_threeFactor.tsum_eq

/-! ### Theorem 10 and Half-Integer Specializations (lines 491–505) -/

/-- **Theorem 10 (`lines 495–496` of `arXiv:2411.11849v1`)**: for every $m' \in \mathbb{N}$,
$$\sum_{m=0}^\infty \frac{2^{2(m+1)}}{(m + 1)(m + 2)(m + 3)\binom{2(m + 1 + m')}{m + 1 + m'}
\binom{m + 1 + m'}{m'}} = \frac{1}{2\binom{2m'}{m'}}
\left(\left(m' - \frac{1}{2}\right)\left(m' + \frac{1}{2}\right)
\bigl(4 O_{m'}^{(2)} - 3\zeta(2)\bigr) + m'\right).$$ -/
theorem hasSum_centralBinom_threeFactor (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m' : ℕ) : ℂ)))
      ((1 / (2 * (Nat.centralBinom m' : ℂ))) *
        ((((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2)) *
          (4 * (Harmonic.oddHarmonic m' 2 : ℂ) - 3 * riemannZeta 2) + (m' : ℂ))) := by
  have hz : -1 < ((m' : ℂ) - 1 / 2).re := by
    simp only [sub_re, natCast_re, div_ofNat_re, one_re]
    linarith [Nat.cast_nonneg (α := ℝ) m']
  have hcb_m' : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have h := (hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hz).mul_left
    ((Nat.centralBinom m' : ℂ)⁻¹)
  have hrhs :
      (Nat.centralBinom m' : ℂ)⁻¹ *
          ((1 / 2 : ℂ) * ((m' : ℂ) - 1 / 2) * (((m' : ℂ) - 1 / 2) + 1) *
            (genHarmonic 2 ((m' : ℂ) - 1 / 2) - riemannZeta 2) +
            ((m' : ℂ) - 1 / 2) / 2 + 1 / 4) =
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
        ((((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2)) *
          (4 * (Harmonic.oddHarmonic m' 2 : ℂ) - 3 * riemannZeta 2) + (m' : ℂ)) := by
    rw [genHarmonic_two_natCast_sub_half m']; field_simp [hcb_m']; ring
  rw [← hrhs]
  refine h.congr_fun fun m ↦ ?_
  rw [show 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)) =
      (1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ))) *
        (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2)) ((m + 1 : ℕ) : ℂ)) by ring,
    inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m']
  field_simp [hcb_m']

/-- `tsum` form of Theorem 10 (`lines 495–496`). -/
theorem tsum_centralBinom_threeFactor (m' : ℕ) :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m' : ℕ) : ℂ))) =
    (1 / (2 * (Nat.centralBinom m' : ℂ))) *
      ((((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2)) *
        (4 * (Harmonic.oddHarmonic m' 2 : ℂ) - 3 * riemannZeta 2) + (m' : ℂ)) :=
  (hasSum_centralBinom_threeFactor m').tsum_eq

/-- Specialization of Theorem 10 at $m' = 0$ (`line 501` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{2^{2(m+1)}}{(m + 1)(m + 2)(m + 3)\binom{2(m + 1)}{m + 1}} =
\frac{\pi^2}{16}.$$ -/
theorem hasSum_centralBinom_threeFactor_zero :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1) : ℂ)))
      ((Real.pi : ℂ) ^ 2 / 16) := by
  have h := hasSum_centralBinom_threeFactor 0
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    Nat.cast_zero, Harmonic.oddHarmonic_zero_left] at h
  convert h using 1; simp [riemannZeta_two]; ring

/-- `tsum` form of Theorem 10 at $m' = 0$ (`line 501`). -/
theorem tsum_centralBinom_threeFactor_zero :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 1) : ℂ))) =
    (Real.pi : ℂ) ^ 2 / 16 :=
  hasSum_centralBinom_threeFactor_zero.tsum_eq

/-- Specialization of Theorem 10 at $m' = 1$ (`line 502` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{2^{2(m+1)}}{(m + 1)(m + 2)^2 (m + 3)\binom{2(m + 2)}{m + 2}} =
1 - \frac{3\pi^2}{32}.$$ -/
theorem hasSum_centralBinom_threeFactor_one :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 2) : ℂ)))
      (1 - 3 * (Real.pi : ℂ) ^ 2 / 32) := by
  have h := hasSum_centralBinom_threeFactor 1
  have hcb1 : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  simp only [Nat.choose_one_right, Harmonic.oddHarmonic_one_left, Nat.cast_one] at h
  rw [hcb1] at h
  have hrhs :
      (1 / (2 * 2) * ((((1 : ℂ) - 1 / 2) * ((1 : ℂ) + 1 / 2)) *
        (4 * 1 - 3 * riemannZeta 2) + 1)) = 1 - 3 * (Real.pi : ℂ) ^ 2 / 32 := by
    rw [riemannZeta_two]; ring
  rw [← hrhs]
  refine h.congr_fun fun m ↦ ?_
  have hidx : m + 1 + 1 = m + 2 := by omega
  rw [hidx]; ring

/-- `tsum` form of Theorem 10 at $m' = 1$ (`line 502`). -/
theorem tsum_centralBinom_threeFactor_one :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 2) : ℂ))) =
    1 - 3 * (Real.pi : ℂ) ^ 2 / 32 :=
  hasSum_centralBinom_threeFactor_one.tsum_eq

private lemma choose_add_three_two_cast (m : ℕ) :
    (((m + 3).choose 2 : ℕ) : ℂ) = ((m + 3 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) / 2 := by
  have hnat : (m + 3).choose 2 * 2 = (m + 3) * (m + 2) := by
    have h := Nat.choose_two_right (m + 3)
    have hsub : m + 3 - 1 = m + 2 := by omega
    rw [hsub] at h; rw [h]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Nat.div_mul_cancel ⟨(2 * k + 3) * (k + 1), by ring⟩
    · exact Nat.div_mul_cancel ⟨(k + 2) * (2 * k + 3), by ring⟩
  have hcast : (((m + 3).choose 2 * 2 : ℕ) : ℂ) = (((m + 3) * (m + 2) : ℕ) : ℂ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢; linear_combination hcast / 2

/-- Specialization of Theorem 10 at $m' = 2$ (`line 503` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{2^{2(m+1) + 1}}{(m + 1)(m + 2)^2 (m + 3)^2\binom{2(m + 3)}{m + 3}} =
\frac{14}{9} - \frac{5\pi^2}{32}.$$ -/
theorem hasSum_centralBinom_threeFactor_two :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1) + 1) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) ^ 2 *
            (Nat.centralBinom (m + 3) : ℂ)))
      (14 / 9 - 5 * (Real.pi : ℂ) ^ 2 / 32) := by
  have h := hasSum_centralBinom_threeFactor 2
  have hcb2 : (Nat.centralBinom 2 : ℂ) = 6 := by
    exact_mod_cast (by decide : Nat.centralBinom 2 = 6)
  have hodd2 : (Harmonic.oddHarmonic 2 2 : ℝ) = 10 / 9 := by
    rw [Harmonic.oddHarmonic_succ, Harmonic.oddHarmonic_one_left]; norm_num
  rw [hcb2, hodd2] at h
  have hrhs :
      (1 / (2 * 6) * ((((2 : ℕ) : ℂ) - 1 / 2) * (((2 : ℕ) : ℂ) + 1 / 2) *
        (4 * ((10 / 9 : ℝ) : ℂ) - 3 * riemannZeta 2) + ((2 : ℕ) : ℂ))) =
      14 / 9 - 5 * (Real.pi : ℂ) ^ 2 / 32 := by
    rw [riemannZeta_two]; push_cast; ring
  rw [← hrhs]
  refine h.congr_fun fun m ↦ ?_
  have hidx : m + 1 + 2 = m + 3 := by omega
  rw [hidx, choose_add_three_two_cast m, pow_succ]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcb3 : (Nat.centralBinom (m + 3) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (m + 3)).ne'
  field_simp [hm1, hm2, hm3, hcb3]

/-- `tsum` form of Theorem 10 at $m' = 2$ (`line 503`). -/
theorem tsum_centralBinom_threeFactor_two :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1) + 1) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) ^ 2 *
        (Nat.centralBinom (m + 3) : ℂ))) =
    14 / 9 - 5 * (Real.pi : ℂ) ^ 2 / 32 :=
  hasSum_centralBinom_threeFactor_two.tsum_eq

/-! ### Complex Differentiation Engine on $\mathrm{Re}(z) > -2$, $z \neq -1$ -/

private noncomputable def threeFactorRHS (w : ℂ) : ℂ :=
  (1 / 2 : ℂ) * w * (w + 1) * (genHarmonic 2 w - riemannZeta 2) + w / 2 + 1 / 4

private noncomputable def succTwoFactorRHS (w : ℂ) : ℂ :=
  -(w ^ 2) * (genHarmonic 2 w - riemannZeta 2) - w + 1 / 2

private noncomputable def threeFactorDiffRHS (w : ℂ) : ℂ :=
  (w + 1 / 2) * (riemannZeta 2 - genHarmonic 2 w) -
    w * (w + 1) * (riemannZeta 3 - genHarmonic 3 w) - 1 / 2

private noncomputable def succTwoFactorDiffRHS (w : ℂ) : ℂ :=
  -(2 * w) * (riemannZeta 2 - genHarmonic 2 w) +
    (w ^ 2) * (2 * (riemannZeta 3 - genHarmonic 3 w)) + 1

private lemma hasDerivAt_comp_add_one {f : ℂ → ℂ} {f' w : ℂ} (hf : HasDerivAt f f' (w + 1)) :
    HasDerivAt (fun v : ℂ ↦ f (v + 1)) f' w := by
  have hd : HasDerivAt (fun v : ℂ ↦ v + 1) 1 w := by
    simpa using (hasDerivAt_id' w).add_const (1 : ℂ)
  simpa [Function.comp_def] using hf.comp w hd

private lemma hasDerivAt_genHarmonic2_sub {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ genHarmonic 2 w - riemannZeta 2)
      (2 * (riemannZeta 3 - genHarmonic 3 z)) z := by
  simpa using (hasDerivAt_genHarmonic (r := 2) (by decide) fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j).sub_const (riemannZeta 2)

private lemma hasDerivAt_zeta_sub_genHarmonic2 {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ riemannZeta 2 - genHarmonic 2 w)
      (-(2 * (riemannZeta 3 - genHarmonic 3 z))) z := by
  simpa using (hasDerivAt_genHarmonic (r := 2) (by decide) fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j).const_sub (riemannZeta 2)

private lemma hasDerivAt_zeta_sub_genHarmonic3 {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ riemannZeta 3 - genHarmonic 3 w)
      (-(3 * (riemannZeta 4 - genHarmonic 4 z))) z := by
  simpa using (hasDerivAt_genHarmonic (r := 3) (by decide) fun j ↦ by
    simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hz j).const_sub (riemannZeta 3)

private lemma hasDerivAt_threeFactorRHS {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt threeFactorRHS (-threeFactorDiffRHS z) z := by
  have hd_id := hasDerivAt_id' z
  have hd_quad : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) * w * (w + 1)) (z + 1 / 2) z :=
    ((hd_id.const_mul (1 / 2 : ℂ)).mul
      (by simpa using hd_id.add_const (1 : ℂ))).congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun w : ℂ ↦ w / 2 + 1 / 4) (1 / 2 : ℂ) z := by
    simpa using (hd_id.div_const (2 : ℂ)).add_const (1 / 4 : ℂ)
  have hfn : threeFactorRHS = fun w : ℂ ↦
      ((1 / 2 : ℂ) * w * (w + 1)) * (genHarmonic 2 w - riemannZeta 2) + (w / 2 + 1 / 4) := by
    ext w; dsimp [threeFactorRHS]; ring
  rw [hfn]
  exact ((hd_quad.mul (hasDerivAt_genHarmonic2_sub hz)).add hd_lin).congr_deriv
    (by dsimp [threeFactorDiffRHS]; ring)

private lemma hasDerivAt_succTwoFactorRHS {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt succTwoFactorRHS (-succTwoFactorDiffRHS z) z := by
  have hd_id := hasDerivAt_id' z
  have hfn : succTwoFactorRHS =
      fun w : ℂ ↦ -(w ^ 2) * (genHarmonic 2 w - riemannZeta 2) - w + 1 / 2 := by
    ext w; dsimp [succTwoFactorRHS]
  rw [hfn]
  exact (((((hd_id.pow 2).neg).mul (hasDerivAt_genHarmonic2_sub hz)).sub hd_id).add_const
    (1 / 2 : ℂ)).congr_deriv (by dsimp [succTwoFactorDiffRHS]; ring)

private lemma hasDerivAt_threeFactorDiffRHS {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt threeFactorDiffRHS
      (-(genHarmonic 2 z - riemannZeta 2 - 2 * (2 * z + 1) * (genHarmonic 3 z - riemannZeta 3) +
        3 * z * (z + 1) * (genHarmonic 4 z - riemannZeta 4))) z := by
  have hd_id := hasDerivAt_id' z
  have hd_quad : HasDerivAt (fun w : ℂ ↦ w * (w + 1)) (2 * z + 1) z :=
    (hd_id.mul (by simpa using hd_id.add_const (1 : ℂ))).congr_deriv (by ring)
  have hfn : threeFactorDiffRHS = fun w : ℂ ↦
      (w + 1 / 2) * (riemannZeta 2 - genHarmonic 2 w) -
        (w * (w + 1)) * (riemannZeta 3 - genHarmonic 3 w) - 1 / 2 := by
    ext w; dsimp [threeFactorDiffRHS]
  rw [hfn]
  have hd_lin : HasDerivAt (fun w : ℂ ↦ w + 1 / 2) 1 z := by
    simpa using hd_id.add_const (1 / 2 : ℂ)
  exact (((hd_lin.mul (hasDerivAt_zeta_sub_genHarmonic2 hz)).sub
    (hd_quad.mul (hasDerivAt_zeta_sub_genHarmonic3 hz))).sub_const
    (1 / 2 : ℂ)).congr_deriv (by ring)

private lemma hasDerivAt_succTwoFactorDiffRHS {z : ℂ} (hz : ∀ k : ℕ, z + (k : ℂ) + 1 ≠ 0) :
    HasDerivAt succTwoFactorDiffRHS
      (-2 * (riemannZeta 2 - genHarmonic 2 z) +
        8 * z * (riemannZeta 3 - genHarmonic 3 z) -
        6 * (z ^ 2) * (riemannZeta 4 - genHarmonic 4 z)) z := by
  have hd_id := hasDerivAt_id' z
  have hd_z3 : HasDerivAt (fun w : ℂ ↦ 2 * (riemannZeta 3 - genHarmonic 3 w))
      (-(6 * (riemannZeta 4 - genHarmonic 4 z))) z :=
    ((hasDerivAt_zeta_sub_genHarmonic3 hz).const_mul 2).congr_deriv (by norm_num; ring)
  have hfn : succTwoFactorDiffRHS = fun w : ℂ ↦
      -(2 * w) * (riemannZeta 2 - genHarmonic 2 w) +
        (w ^ 2) * (2 * (riemannZeta 3 - genHarmonic 3 w)) + 1 := by
    ext w; dsimp [succTwoFactorDiffRHS]
  rw [hfn]
  exact (((((hd_id.const_mul 2).neg).mul (hasDerivAt_zeta_sub_genHarmonic2 hz)).add
    ((hd_id.pow 2).mul hd_z3)).add_const 1).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_inv_add_one {z : ℂ} (hz1 : z ≠ -1) :
    HasDerivAt (fun w : ℂ ↦ (w + 1)⁻¹) (-(z + 1) ^ (-2 : ℤ)) z := by
  have hz1_ne : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination h)
  refine ((by simpa using (hasDerivAt_id' z).add_const (1 : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w + 1) 1 z).inv hz1_ne).congr_deriv ?_
  rw [zpow_neg, show ((z + 1) ^ (2 : ℤ)) = (z + 1) ^ 2 by norm_cast]; ring

private lemma hasDerivAt_inv_sq_add_one {z : ℂ} (hz1 : z ≠ -1) :
    HasDerivAt (fun w : ℂ ↦ (w + 1) ^ (-2 : ℤ)) (-2 * (z + 1) ^ (-3 : ℤ)) z := by
  have hz1_ne : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination h)
  have h := ((by simpa using (hasDerivAt_id' z).add_const (1 : ℂ) :
    HasDerivAt (fun w : ℂ ↦ w + 1) 1 z).pow 2).inv (pow_ne_zero 2 hz1_ne)
  have hfn : ((fun w : ℂ ↦ w + 1) ^ 2)⁻¹ = fun w : ℂ ↦ (w + 1) ^ (-2 : ℤ) := by
    ext w; simp [zpow_neg]
  rw [hfn] at h
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, zpow_neg, show ((z + 1) ^ (3 : ℤ)) = (z + 1) ^ 3 by norm_cast]
  field_simp [hz1_ne]; ring

private lemma hasSum_succTwoFactor_deriv {u : ℂ} (hu : -1 < u.re) :
    HasSum
      (fun m : ℕ ↦ succTwoFactorCoeff (m + 1) *
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + u) - genHarmonic 1 u) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ)))
      (succTwoFactorDiffRHS u) := by
  have hd := hasSum_deriv_tsum_div_gammaChoose zero_le_one coeff_succTwoFactor_bound
    (fun v hv ↦ (hasSum_one_div_succ_threeFactor_mul_gammaChoose hv).congr_fun fun m ↦ by
      rw [succTwoFactorCoeff_succ, div_div]) hu
  have hder : deriv (fun v : ℂ ↦ -v ^ 2 * (genHarmonic 2 v - riemannZeta 2) - v + 1 / 2) u = _ :=
    (hasDerivAt_succTwoFactorRHS (not_neg_natCast_of_neg_one_lt_re hu)).deriv
  rw [hder] at hd
  have hneg := hd.neg; simp only [neg_neg] at hneg; exact hneg

private lemma isOpen_domain_threeFactor : IsOpen {w : ℂ | -2 < w.re ∧ w ≠ -1} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

private lemma hasDerivAt_const_div_gammaChoose_add_one (c : ℂ) (m : ℕ) {w : ℂ}
    (hw : -1 < (w + 1).re) :
    HasDerivAt
      (fun v : ℂ ↦ c / gammaChoose (((m + 1 : ℕ) : ℂ) + (v + 1)) ((m + 1 : ℕ) : ℂ))
      (-(c * ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + (w + 1)) - genHarmonic 1 (w + 1)) /
        gammaChoose (((m + 1 : ℕ) : ℂ) + (w + 1)) ((m + 1 : ℕ) : ℂ)))) w := by
  have hd := (hasDerivAt_inv_gammaChoose_natCast_add (m + 1)
    (not_neg_natCast_of_neg_one_lt_re hw)).const_mul c
  have hfn : (fun u : ℂ ↦ c * (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ))) =
      fun u : ℂ ↦ c / gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ) := by
    ext u; rw [mul_one_div]
  rw [hfn] at hd; exact (hasDerivAt_comp_add_one hd).congr_deriv (by ring)

private lemma threeFactor_harmonicDiff_term_shift (m : ℕ) {w : ℂ} (hw : -2 < w.re)
    (hw1 : w ≠ -1) :
    threeFactorCoeff (m + 1) *
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)) =
      threeFactorCoeff (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + (w + 1)) - genHarmonic 1 (w + 1)) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + (w + 1)) ((m + 1 : ℕ) : ℂ)) +
        (w + 1) ^ (-2 : ℤ) * (succTwoFactorCoeff (m + 1) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + (w + 1)) ((m + 1 : ℕ) : ℂ)) +
        (w + 1)⁻¹ * (succTwoFactorCoeff (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + (w + 1)) - genHarmonic 1 (w + 1)) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + (w + 1)) ((m + 1 : ℕ) : ℂ))) := by
  have hwu : -1 < (w + 1).re := by simp only [add_re, one_re]; linarith
  let f_loc : ℂ → ℂ := fun v ↦
    threeFactorCoeff (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + v) ((m + 1 : ℕ) : ℂ)
  let g_loc : ℂ → ℂ := fun v ↦
    threeFactorCoeff (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + (v + 1)) ((m + 1 : ℕ) : ℂ) +
      (v + 1)⁻¹ * (succTwoFactorCoeff (m + 1) /
        gammaChoose (((m + 1 : ℕ) : ℂ) + (v + 1)) ((m + 1 : ℕ) : ℂ))
  have hfg_loc : f_loc =ᶠ[𝓝 w] g_loc := by
    filter_upwards [isOpen_domain_threeFactor.mem_nhds ⟨hw, hw1⟩] with v hv
    dsimp [f_loc, g_loc]
    rw [threeFactorCoeff_succ, succTwoFactorCoeff_succ, div_eq_mul_one_div, div_eq_mul_one_div,
      div_eq_mul_one_div, inv_gammaChoose_shift_sub_one (m + 1) hv.1 hv.2]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv1_ne : v + 1 ≠ 0 := fun h ↦ hv.2 (by linear_combination h)
    have hvu : -1 < (v + 1).re := by simp only [add_re, one_re]; linarith [hv.1]
    have hg := gammaChoose_natCast_add_ne_zero (m + 1) (not_neg_natCast_of_neg_one_lt_re hvu)
    field_simp [hm1, hm2, hm3, hv1_ne, hg]
  have hdf_w : HasDerivAt f_loc
      (-(threeFactorCoeff (m + 1) *
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ)))) w := by
    have hd := (hasDerivAt_inv_gammaChoose_natCast_add (m + 1)
      (not_neg_natCast_of_neg_two_lt_re hw hw1)).const_mul (threeFactorCoeff (m + 1))
    have hfn : (fun v : ℂ ↦ threeFactorCoeff (m + 1) *
        (1 / gammaChoose (((m + 1 : ℕ) : ℂ) + v) ((m + 1 : ℕ) : ℂ))) = f_loc := by
      ext v; dsimp [f_loc]; rw [mul_one_div]
    rw [hfn] at hd; exact hd.congr_deriv (by ring)
  have huniq_w := (hdf_w.congr_of_eventuallyEq hfg_loc.symm).unique
    ((hasDerivAt_const_div_gammaChoose_add_one (threeFactorCoeff (m + 1)) m hwu).add
      ((hasDerivAt_inv_add_one hw1).mul
        (hasDerivAt_const_div_gammaChoose_add_one (succTwoFactorCoeff (m + 1)) m hwu)))
  linear_combination -huniq_w

private lemma hasSum_deriv_threeFactor_domain {z : ℂ} (hz : -2 < z.re) (hz1 : z ≠ -1) :
    HasSum
      (fun m : ℕ ↦
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      (threeFactorDiffRHS z) := by
  have hw : -1 < (z + 1).re := by simp only [add_re, one_re]; linarith
  have hzn := not_neg_natCast_of_neg_two_lt_re hz hz1
  have hwn := not_neg_natCast_of_neg_one_lt_re hw
  have hd1 := hasSum_deriv_tsum_div_gammaChoose zero_le_one coeff_threeFactor_bound
    (fun u hu ↦ (hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hu).congr_fun
      fun m ↦ by rw [threeFactorCoeff_succ, div_div]) hw
  have hd2 := hasSum_deriv_tsum_div_gammaChoose zero_le_one coeff_succTwoFactor_bound
    (fun u hu ↦ (hasSum_one_div_succ_threeFactor_mul_gammaChoose hu).congr_fun fun m ↦ by
      rw [succTwoFactorCoeff_succ, div_div]) hw
  have hs2 := summable_coeff_div_gammaChoose zero_le_one coeff_succTwoFactor_bound hw
  let S1 : ℂ → ℂ := fun u ↦ ∑' m : ℕ,
    threeFactorCoeff (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ)
  let S2 : ℂ → ℂ := fun u ↦ ∑' m : ℕ,
    succTwoFactorCoeff (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ)
  have hopen1 : IsOpen {u : ℂ | -1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hS1_ev : S1 =ᶠ[𝓝 (z + 1)] threeFactorRHS := by
    filter_upwards [hopen1.mem_nhds hw] with u hu
    exact ((hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hu).congr_fun
      fun m ↦ by rw [threeFactorCoeff_succ, div_div]).tsum_eq
  have hS2_ev : S2 =ᶠ[𝓝 (z + 1)] succTwoFactorRHS := by
    filter_upwards [hopen1.mem_nhds hw] with u hu
    exact ((hasSum_one_div_succ_threeFactor_mul_gammaChoose hu).congr_fun fun m ↦ by
      rw [succTwoFactorCoeff_succ, div_div]).tsum_eq
  have heq_fun :
      (fun w : ℂ ↦ S1 (w + 1) + (w + 1)⁻¹ * S2 (w + 1)) =ᶠ[𝓝 z] threeFactorRHS := by
    filter_upwards [isOpen_domain_threeFactor.mem_nhds ⟨hz, hz1⟩] with w hw'
    have hwu : -1 < (w + 1).re := by simp only [add_re, one_re]; linarith [hw'.1]
    have hw1_ne : w + 1 ≠ 0 := fun h ↦ hw'.2 (by linear_combination h)
    dsimp [S1, S2]
    rw [((hasSum_one_div_threeFactor_mul_gammaChoose_of_neg_one_lt_re hwu).congr_fun fun m ↦ by
        rw [threeFactorCoeff_succ, div_div]).tsum_eq,
      ((hasSum_one_div_succ_threeFactor_mul_gammaChoose hwu).congr_fun fun m ↦ by
        rw [succTwoFactorCoeff_succ, div_div]).tsum_eq]
    have hshift : genHarmonic 2 (w + 1) = genHarmonic 2 w + 1 / (w + 1) ^ 2 := by
      have h := genHarmonic_add_one 2 fun j ↦ by
        simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using
          not_neg_natCast_of_neg_two_lt_re hw'.1 hw'.2 j
      rwa [show (w + 1) ^ (2 : ℂ) = (w + 1) ^ 2 by norm_cast] at h
    dsimp [threeFactorRHS, succTwoFactorRHS]; rw [hshift]; field_simp [hw1_ne]; ring
  have hd_S1 : HasDerivAt S1 (-threeFactorDiffRHS (z + 1)) (z + 1) :=
    (hasDerivAt_threeFactorRHS hwn).congr_of_eventuallyEq hS1_ev
  have hd_S2 : HasDerivAt S2 (-succTwoFactorDiffRHS (z + 1)) (z + 1) :=
    (hasDerivAt_succTwoFactorRHS hwn).congr_of_eventuallyEq hS2_ev
  have huniq := (((hasDerivAt_comp_add_one hd_S1).add
    ((hasDerivAt_inv_add_one hz1).mul (hasDerivAt_comp_add_one hd_S2))).congr_of_eventuallyEq
    heq_fun.symm).unique (hasDerivAt_threeFactorRHS hzn)
  have hcomb_sum := hd1.add ((hs2.hasSum.mul_left (-(z + 1) ^ (-2 : ℤ))).add
    (hd2.mul_left ((z + 1)⁻¹)))
  have hder1 : deriv (fun u ↦ (1 / 2 : ℂ) * u * (u + 1) * (genHarmonic 2 u - riemannZeta 2) +
      u / 2 + 1 / 4) (z + 1) = -threeFactorDiffRHS (z + 1) :=
    (hasDerivAt_threeFactorRHS hwn).deriv
  have hder2 : deriv (fun u ↦ -(u ^ 2) * (genHarmonic 2 u - riemannZeta 2) - u + 1 / 2) (z + 1) =
      -succTwoFactorDiffRHS (z + 1) := (hasDerivAt_succTwoFactorRHS hwn).deriv
  rw [hder1, hder2] at hcomb_sum
  have hsum_eq :
      -threeFactorDiffRHS (z + 1) +
        (-(z + 1) ^ (-2 : ℤ) * S2 (z + 1) + (z + 1)⁻¹ * -succTwoFactorDiffRHS (z + 1)) =
        -threeFactorDiffRHS z := huniq
  rw [hsum_eq] at hcomb_sum
  have hneg := hcomb_sum.neg; rw [neg_neg] at hneg
  refine hneg.congr_fun fun m ↦ ?_
  rw [show (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
        (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) =
      threeFactorCoeff (m + 1) *
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)) by
      rw [threeFactorCoeff_succ]; ring,
    threeFactor_harmonicDiff_term_shift m hz hz1]
  ring

/-! ### Theorem 11 and Specializations (lines 510–539) -/

/-- **Intermediate identity Eq. (57) (lines 527–529 of `arXiv:2411.11849v1`)**
on its exact maximal domain $\mathrm{Re}(z) > -2$ with $z \neq -1$:
$$\sum_{m=0}^\infty \frac{H_{m + 1 + z} - H_z}{(m + 1)(m + 2)(m + 3)\binom{m + 1 + z}{m + 1}} =
\left(z + \frac{1}{2}\right)\bigl(\zeta(2) - H_z^{(2)}\bigr) -
z(z + 1)\bigl(\zeta(3) - H_z^{(3)}\bigr) - \frac{1}{2}.$$ -/
theorem hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    HasSum
      (fun m : ℕ ↦
        (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((z + 1 / 2) * (riemannZeta 2 - genHarmonic 2 z) -
        z * (z + 1) * (riemannZeta 3 - genHarmonic 3 z) - 1 / 2) :=
  hasSum_deriv_threeFactor_domain hz hz1

/-- `tsum` form of Eq. (57) on $\mathrm{Re}(z) > -2$ with
$z \neq -1$. -/
theorem tsum_harmonicDiff_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    (∑' m : ℕ, (genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
    (z + 1 / 2) * (riemannZeta 2 - genHarmonic 2 z) -
      z * (z + 1) * (riemannZeta 3 - genHarmonic 3 z) - 1 / 2 :=
  (hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose hz hz1).tsum_eq

/-- **Theorem 11 (`Eq. (54)`, lines 510–517 of `arXiv:2411.11849v1`)** on its exact
maximal domain $\mathrm{Re}(z) > -2$ with $z \neq -1$:
$$\sum_{m=0}^\infty \frac{H_{m + 1 + z}}{(m + 1)(m + 2)(m + 3)\binom{m + 1 + z}{m + 1}} =
\left(z + \frac{1}{2} - \frac{1}{2} z(z + 1) H_z\right)\bigl(\zeta(2) - H_z^{(2)}\bigr) +
\left(\frac{z}{2} + \frac{1}{4}\right) H_z -
z(z + 1)\bigl(\zeta(3) - H_z^{(3)}\bigr) - \frac{1}{2}.$$ -/
theorem hasSum_genHarmonic_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    HasSum
      (fun m : ℕ ↦
        genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))
      ((z + 1 / 2 - (1 / 2 : ℂ) * z * (z + 1) * genHarmonic 1 z) *
          (riemannZeta 2 - genHarmonic 2 z) +
        (z / 2 + 1 / 4) * genHarmonic 1 z -
        z * (z + 1) * (riemannZeta 3 - genHarmonic 3 z) - 1 / 2) := by
  have h1 := hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose hz hz1
  have h2 := (hasSum_one_div_threeFactor_mul_gammaChoose hz hz1).mul_left (genHarmonic 1 z)
  convert h1.add h2 using 1
  · ext m; ring
  · ring

/-- `tsum` form of Theorem 11 on $\mathrm{Re}(z) > -2$ with
$z \neq -1$. -/
theorem tsum_genHarmonic_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    (∑' m : ℕ, genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ))) =
    (z + 1 / 2 - (1 / 2 : ℂ) * z * (z + 1) * genHarmonic 1 z) *
        (riemannZeta 2 - genHarmonic 2 z) +
      (z / 2 + 1 / 4) * genHarmonic 1 z -
      z * (z + 1) * (riemannZeta 3 - genHarmonic 3 z) - 1 / 2 :=
  (hasSum_genHarmonic_div_threeFactor_mul_gammaChoose hz hz1).tsum_eq

/-- Specialization of Theorem 11 at $z = 0$ (`line 520` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{H_{m + 1}}{(m + 1)(m + 2)(m + 3)} = \frac{\pi^2}{12} - \frac{1}{2}.$$ -/
theorem hasSum_harmonic_div_threeFactor :
    HasSum
      (fun m : ℕ ↦
        (harmonic (m + 1) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)))
      ((Real.pi : ℂ) ^ 2 / 12 - 1 / 2) := by
  have h := hasSum_genHarmonic_div_threeFactor_mul_gammaChoose (z := 0) (by norm_num) (by norm_num)
  simp only [add_zero, genHarmonic_one_natCast, gammaChoose_natCast, Nat.choose_self,
    Nat.cast_one, mul_one, genHarmonic_zero_right] at h
  convert h using 1; rw [riemannZeta_two]; ring

/-- `tsum` form of Theorem 11 at $z = 0$ (`line 520`). -/
theorem tsum_harmonic_div_threeFactor :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ))) =
    (Real.pi : ℂ) ^ 2 / 12 - 1 / 2 :=
  hasSum_harmonic_div_threeFactor.tsum_eq

/-- Auxiliary series (`line 534` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{1}{(m + 1)(m + 2)^3 (m + 3)} = \frac{5}{4} - \zeta(3).$$ -/
theorem hasSum_one_div_mul_sq_add_one_mul_add_two :
    HasSum
      (fun m : ℕ ↦
        1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 3 * ((m + 3 : ℕ) : ℂ)))
      (5 / 4 - riemannZeta 3) := by
  have hz3 : HasSum (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℂ) ^ 3) (riemannZeta 3 - 1) := by
    have h3 : (3 : ℂ) = (((3 : ℕ) : ℂ)) := by norm_num
    rw [h3]
    have hs := hasSum_riemannZeta_sub_genHarmonic (r := 3) (by decide) (z := 0) fun j ↦ by
      rw [zero_add]; exact_mod_cast Nat.succ_ne_zero j
    have hs' : HasSum (fun j : ℕ ↦ 1 / ((j : ℂ) + 0 + 1) ^ 3)
        ((riemannZeta ↑3 - 1) + ∑ i ∈ Finset.range 1, 1 / ((i : ℂ) + 0 + 1) ^ 3) := by
      convert hs using 1; simp
    refine ((hasSum_nat_add_iff (f := fun j : ℕ ↦ 1 / ((j : ℂ) + 0 + 1) ^ 3) 1).mpr
      hs').congr_fun fun m ↦ ?_
    have hden : ((m + 1 : ℕ) : ℂ) + 0 + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [hden]
  have hsub := hasSum_one_div_threeFactor.sub hz3
  have hsum : (1 / 4 : ℂ) - (riemannZeta 3 - 1) = 5 / 4 - riemannZeta 3 := by ring
  rw [← hsum]
  refine hsub.congr_fun fun m ↦ ?_
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm1, hm2, hm3]; push_cast; ring

/-- `tsum` form of the auxiliary series (`line 534`). -/
theorem tsum_one_div_mul_sq_add_one_mul_add_two :
    (∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 3 * ((m + 3 : ℕ) : ℂ))) =
      5 / 4 - riemannZeta 3 :=
  hasSum_one_div_mul_sq_add_one_mul_add_two.tsum_eq

/-- Specialization of Theorem 11 at $z = 1$ (`Eq. (56)`, line 521 of
`arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{H_{m + 1}}{(m + 1)(m + 2)^2 (m + 3)} =
\frac{\pi^2}{12} + \frac{1}{2} - \zeta(3).$$ -/
theorem hasSum_harmonic_div_mul_sq_add_one_mul_add_two :
    HasSum
      (fun m : ℕ ↦
        (harmonic (m + 1) : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ)))
      ((Real.pi : ℂ) ^ 2 / 12 + 1 / 2 - riemannZeta 3) := by
  have h1 := hasSum_genHarmonic_div_threeFactor_mul_gammaChoose (z := 1) (by norm_num) (by norm_num)
  have hrhs :
      ((1 + 1 / 2 - (1 / 2 : ℂ) * 1 * (1 + 1) * genHarmonic 1 1) *
          (riemannZeta 2 - genHarmonic 2 1) +
        (1 / 2 + 1 / 4) * genHarmonic 1 1 -
        1 * (1 + 1) * (riemannZeta 3 - genHarmonic 3 1) - 1 / 2) -
      (5 / 4 - riemannZeta 3) = (Real.pi : ℂ) ^ 2 / 12 + 1 / 2 - riemannZeta 3 := by
    have hh1 : genHarmonic 1 1 = 1 := by simpa using genHarmonic_natCast 1 1
    have hh2 : genHarmonic 2 1 = 1 := by simpa using genHarmonic_natCast 2 1
    have hh3 : genHarmonic 3 1 = 1 := by simpa using genHarmonic_natCast 3 1
    rw [hh1, hh2, hh3, riemannZeta_two]; ring
  rw [← hrhs]
  refine (h1.sub hasSum_one_div_mul_sq_add_one_mul_add_two).congr_fun fun m ↦ ?_
  have harg : ((m + 1 : ℕ) : ℂ) + 1 = ((m + 2 : ℕ) : ℂ) := by push_cast; ring
  have hharm2 : (harmonic (m + 2) : ℂ) = (harmonic (m + 1) : ℂ) + 1 / ((m + 2 : ℕ) : ℂ) := by
    rw [harmonic_succ]; push_cast; ring
  have hch : (m + 2).choose (m + 1) = m + 2 := by
    rw [← Nat.choose_symm (show m + 1 ≤ m + 2 by omega), show m + 2 - (m + 1) = 1 by omega,
      Nat.choose_one_right]
  rw [harg, genHarmonic_one_natCast, hharm2, gammaChoose_natCast, hch]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2 : ((m + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm3 : ((m + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm1, hm2, hm3]; ring

/-- `tsum` form of Theorem 11 at $z = 1$ (`Eq. (56)`, line 521). -/
theorem tsum_harmonic_div_mul_sq_add_one_mul_add_two :
    (∑' m : ℕ, (harmonic (m + 1) : ℂ) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ))) =
    (Real.pi : ℂ) ^ 2 / 12 + 1 / 2 - riemannZeta 3 :=
  hasSum_harmonic_div_mul_sq_add_one_mul_add_two.tsum_eq

/-! ### Theorem 12 and Specializations (lines 542–556) -/

/-- **Theorem 12 (`lines 546–548` of `arXiv:2411.11849v1`)**: for every $m' \in \mathbb{N}$,
$$\sum_{m=0}^\infty \frac{2^{2(m+1)} O_{m + 1 + m'}}{(m + 1)(m + 2)(m + 3)
\binom{2(m + 1 + m')}{m + 1 + m'}\binom{m + 1 + m'}{m'}} =
\frac{1}{2\binom{2m'}{m'}}\left(m' - O_{m'}\left(m' - \frac{1}{2}\right)
\left(m' + \frac{1}{2}\right)\right)\bigl(3\zeta(2) - 4 O_{m'}^{(2)}\bigr) -
\frac{1}{2\binom{2m'}{m'}}\left(\left(m' - \frac{1}{2}\right)\left(m' + \frac{1}{2}\right)
\bigl(7\zeta(3) - 8 O_{m'}^{(3)}\bigr) - m' O_{m'} + \frac{1}{2}\right).$$ -/
theorem hasSum_centralBinom_oddHarmonic_threeFactor (m' : ℕ) :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m' : ℕ) : ℂ)))
      ((1 / (2 * (Nat.centralBinom m' : ℂ))) *
          ((m' : ℂ) - (Harmonic.oddHarmonic m' 1 : ℂ) *
            (((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2))) *
          (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ)) -
        (1 / (2 * (Nat.centralBinom m' : ℂ))) *
          ((((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2)) *
              (7 * riemannZeta 3 - 8 * (Harmonic.oddHarmonic m' 3 : ℂ)) -
            (m' : ℂ) * (Harmonic.oddHarmonic m' 1 : ℂ) + 1 / 2)) := by
  have hz : -2 < ((m' : ℂ) - 1 / 2).re := by
    simp only [sub_re, natCast_re, div_ofNat_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) m']
  have hz1 : ((m' : ℂ) - 1 / 2) ≠ -1 := by
    intro h; have hre := congr_arg Complex.re h
    simp only [sub_re, natCast_re, div_ofNat_re, one_re, neg_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m']
  have hcb_m' : (Nat.centralBinom m' : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos m').ne'
  have hdiff := (hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose hz hz1).mul_left
    ((1 / 2 : ℂ) * (Nat.centralBinom m' : ℂ)⁻¹)
  have hbase := (hasSum_centralBinom_threeFactor m').mul_left (Harmonic.oddHarmonic m' 1 : ℂ)
  convert hdiff.add hbase using 1
  · ext m
    have harg : ((m + 1 : ℕ) : ℂ) + ((m' : ℂ) - 1 / 2) =
        ((m + 1 + m' : ℕ) : ℂ) - 1 / 2 := by push_cast; ring
    rw [← div_div _ _ (gammaChoose _ _), div_eq_mul_one_div _ (gammaChoose _ _),
      inv_gammaChoose_natCast_add_natCast_sub_half (m + 1) m', harg,
      genHarmonic_one_natCast_sub_half (m + 1 + m'), genHarmonic_one_natCast_sub_half m']
    field_simp [hcb_m']; ring
  · have h3 : genHarmonic 3 ((m' : ℂ) - 1 / 2) =
        -6 * riemannZeta 3 + 8 * (Harmonic.oddHarmonic m' 3 : ℂ) := by
      have h := genHarmonic_succ_natCast_sub_half 2 m'
      rw [Nat.cast_ofNat, show (2 : ℂ) + 1 = 3 by norm_num,
        show ((2 + 1 : ℕ) : ℝ) = 3 by norm_num, show (2 : ℂ) ^ (2 + 1) = 8 by norm_num,
        genHarmonic_three_neg_one_half] at h; linear_combination h
    rw [genHarmonic_two_natCast_sub_half m', h3]; field_simp [hcb_m']; ring

/-- `tsum` form of Theorem 12 (`lines 546–548`). -/
theorem tsum_centralBinom_oddHarmonic_threeFactor (m' : ℕ) :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 1 + m') 1 : ℂ) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 1 + m') : ℂ) * (((m + 1 + m').choose m' : ℕ) : ℂ))) =
    (1 / (2 * (Nat.centralBinom m' : ℂ))) *
        ((m' : ℂ) - (Harmonic.oddHarmonic m' 1 : ℂ) *
          (((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2))) *
        (3 * riemannZeta 2 - 4 * (Harmonic.oddHarmonic m' 2 : ℂ)) -
      (1 / (2 * (Nat.centralBinom m' : ℂ))) *
        ((((m' : ℂ) - 1 / 2) * ((m' : ℂ) + 1 / 2)) *
            (7 * riemannZeta 3 - 8 * (Harmonic.oddHarmonic m' 3 : ℂ)) -
          (m' : ℂ) * (Harmonic.oddHarmonic m' 1 : ℂ) + 1 / 2) :=
  (hasSum_centralBinom_oddHarmonic_threeFactor m').tsum_eq

/-- Specialization of Theorem 12 at $m' = 0$ (`line 553` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{2^{2(m+1)} O_{m + 1}}{(m + 1)(m + 2)(m + 3)\binom{2(m + 1)}{m + 1}} =
\frac{7}{8}\zeta(3) - \frac{1}{4}.$$ -/
theorem hasSum_centralBinom_oddHarmonic_threeFactor_zero :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 1) 1 : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1) : ℂ)))
      (7 / 8 * riemannZeta 3 - 1 / 4) := by
  have h := hasSum_centralBinom_oddHarmonic_threeFactor 0
  simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.centralBinom_zero,
    Nat.cast_zero, Harmonic.oddHarmonic_zero_left] at h
  convert h using 1; norm_num; ring

/-- `tsum` form of Theorem 12 at $m' = 0$ (`line 553`). -/
theorem tsum_centralBinom_oddHarmonic_threeFactor_zero :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 1) 1 : ℂ) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 1) : ℂ))) =
    7 / 8 * riemannZeta 3 - 1 / 4 :=
  hasSum_centralBinom_oddHarmonic_threeFactor_zero.tsum_eq

/-- Specialization of Theorem 12 at $m' = 1$ (`line 554` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{2^{2(m+1)} O_{m + 2}}{(m + 1)(m + 2)^2 (m + 3)\binom{2(m + 2)}{m + 2}} =
\frac{\pi^2}{32} - \frac{21}{16}\zeta(3) + \frac{11}{8}.$$ -/
theorem hasSum_centralBinom_oddHarmonic_threeFactor_one :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 2) 1 : ℂ) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 2) : ℂ)))
      ((Real.pi : ℂ) ^ 2 / 32 - 21 / 16 * riemannZeta 3 + 11 / 8) := by
  have h := hasSum_centralBinom_oddHarmonic_threeFactor 1
  have hcb1 : (Nat.centralBinom 1 : ℂ) = 2 := by norm_num [Nat.centralBinom]
  simp only [Nat.choose_one_right, Harmonic.oddHarmonic_one_left, Nat.cast_one] at h
  rw [hcb1] at h
  have hrhs :
      (1 / (2 * 2) * ((1 : ℂ) - 1 * (((1 : ℂ) - 1 / 2) * ((1 : ℂ) + 1 / 2))) *
          (3 * riemannZeta 2 - 4 * 1) -
        1 / (2 * 2) * ((((1 : ℂ) - 1 / 2) * ((1 : ℂ) + 1 / 2)) *
          (7 * riemannZeta 3 - 8 * 1) - 1 * 1 + 1 / 2)) =
      (Real.pi : ℂ) ^ 2 / 32 - 21 / 16 * riemannZeta 3 + 11 / 8 := by
    rw [riemannZeta_two]; ring
  rw [← hrhs]
  refine h.congr_fun fun m ↦ ?_
  have hidx : m + 1 + 1 = m + 2 := by omega
  rw [hidx]; push_cast; ring

/-- `tsum` form of Theorem 12 at $m' = 1$ (`line 554`). -/
theorem tsum_centralBinom_oddHarmonic_threeFactor_one :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) * (Harmonic.oddHarmonic (m + 2) 1 : ℂ) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 2) : ℂ))) =
    (Real.pi : ℂ) ^ 2 / 32 - 21 / 16 * riemannZeta 3 + 11 / 8 :=
  hasSum_centralBinom_oddHarmonic_threeFactor_one.tsum_eq

/-! ### Theorem 13 and Specializations (lines 562–575) -/

/-- **Theorem 13 (`lines 562–569` of `arXiv:2411.11849v1`)** on its exact maximal domain
$\mathrm{Re}(z) > -2$ with $z \neq -1$:
$$\sum_{m=0}^\infty \frac{(H_{m + 1 + z} - H_z)^2 + H_{m + 1 + z}^{(2)} - H_z^{(2)}}
{(m + 1)(m + 2)(m + 3)\binom{m + 1 + z}{z}} =
H_z^{(2)} - \zeta(2) - 2(2z + 1)\bigl(H_z^{(3)} - \zeta(3)\bigr) +
3z(z + 1)\bigl(H_z^{(4)} - \zeta(4)\bigr).$$ -/
theorem hasSum_secondHarmonic_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    HasSum
      (fun m : ℕ ↦
        ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) z))
      (genHarmonic 2 z - riemannZeta 2 -
        2 * (2 * z + 1) * (genHarmonic 3 z - riemannZeta 3) +
        3 * z * (z + 1) * (genHarmonic 4 z - riemannZeta 4)) := by
  have hw : -1 < (z + 1).re := by simp only [add_re, one_re]; linarith
  have hzn := not_neg_natCast_of_neg_two_lt_re hz hz1
  have hwn := not_neg_natCast_of_neg_one_lt_re hw
  have hG1 : ∀ u : ℂ, -1 < u.re →
      HasSum (fun m : ℕ ↦
        threeFactorCoeff (m + 1) *
          ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + u) - genHarmonic 1 u) /
            gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ)))
        (threeFactorDiffRHS u) := fun u hu ↦
    (hasSum_harmonicDiff_div_threeFactor_mul_gammaChoose (by linarith) fun h ↦ by
      have hre := congr_arg Complex.re h; simp only [neg_re, one_re] at hre; linarith).congr_fun
      fun m ↦ by rw [threeFactorCoeff_succ]; ring
  have hA2 : ∀ u : ℂ, -1 < u.re →
      HasSum (fun m : ℕ ↦ succTwoFactorCoeff (m + 1) /
        gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ)) (succTwoFactorRHS u) :=
    fun u hu ↦ (hasSum_one_div_succ_threeFactor_mul_gammaChoose hu).congr_fun fun m ↦ by
      rw [succTwoFactorCoeff_succ, div_div]
  have h2_G1 := hasSum_second_deriv_tsum_div_gammaChoose zero_le_one coeff_threeFactor_bound hG1 hw
  have h2_G2 := hasSum_second_deriv_tsum_div_gammaChoose zero_le_one coeff_succTwoFactor_bound
    (fun u hu ↦ hasSum_succTwoFactor_deriv hu) hw
  have h1_a2 := hasSum_deriv_tsum_div_gammaChoose zero_le_one coeff_succTwoFactor_bound hA2 hw
  have hs_a2 := summable_coeff_div_gammaChoose zero_le_one coeff_succTwoFactor_bound hw
  have hs_G2 := summable_coeff_mul_harmonicDiff_div_gammaChoose zero_le_one
    coeff_succTwoFactor_bound hw
  let T1 : ℂ → ℂ := fun u ↦ ∑' m : ℕ, threeFactorCoeff (m + 1) *
    ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + u) - genHarmonic 1 u) /
      gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ))
  let T2 : ℂ → ℂ := fun u ↦ ∑' m : ℕ, succTwoFactorCoeff (m + 1) *
    ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + u) - genHarmonic 1 u) /
      gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ))
  let S2 : ℂ → ℂ := fun u ↦ ∑' m : ℕ,
    succTwoFactorCoeff (m + 1) / gammaChoose (((m + 1 : ℕ) : ℂ) + u) ((m + 1 : ℕ) : ℂ)
  have hopen1 : IsOpen {u : ℂ | -1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hT1_ev : T1 =ᶠ[𝓝 (z + 1)] threeFactorDiffRHS := by
    filter_upwards [hopen1.mem_nhds hw] with u hu; exact (hG1 u hu).tsum_eq
  have hT2_ev : T2 =ᶠ[𝓝 (z + 1)] succTwoFactorDiffRHS := by
    filter_upwards [hopen1.mem_nhds hw] with u hu; exact (hasSum_succTwoFactor_deriv hu).tsum_eq
  have hS2_ev : S2 =ᶠ[𝓝 (z + 1)] succTwoFactorRHS := by
    filter_upwards [hopen1.mem_nhds hw] with u hu; exact (hA2 u hu).tsum_eq
  have h_identity_open :
      (fun w : ℂ ↦ T1 (w + 1) + (w + 1) ^ (-2 : ℤ) * S2 (w + 1) + (w + 1)⁻¹ * T2 (w + 1)) =ᶠ[𝓝 z]
        threeFactorDiffRHS := by
    filter_upwards [isOpen_domain_threeFactor.mem_nhds ⟨hz, hz1⟩] with w hw'
    have hwu : -1 < (w + 1).re := by simp only [add_re, one_re]; linarith [hw'.1]
    have hw1_ne : w + 1 ≠ 0 := fun h ↦ hw'.2 (by linear_combination h)
    dsimp [T1, T2, S2]
    rw [(hG1 (w + 1) hwu).tsum_eq, (hasSum_succTwoFactor_deriv hwu).tsum_eq,
      (hA2 (w + 1) hwu).tsum_eq]
    have hwn' := not_neg_natCast_of_neg_two_lt_re hw'.1 hw'.2
    have hshift2 : genHarmonic 2 (w + 1) = genHarmonic 2 w + 1 / (w + 1) ^ 2 := by
      have h := genHarmonic_add_one 2 fun j ↦ by
        simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hwn' j
      rwa [show (w + 1) ^ (2 : ℂ) = (w + 1) ^ 2 by norm_cast] at h
    have hshift3 : genHarmonic 3 (w + 1) = genHarmonic 3 w + 1 / (w + 1) ^ 3 := by
      have h := genHarmonic_add_one 3 fun j ↦ by
        simpa [add_assoc, add_comm (1 : ℂ) (j : ℂ)] using hwn' j
      rwa [show (w + 1) ^ (3 : ℂ) = (w + 1) ^ 3 by norm_cast] at h
    dsimp [threeFactorDiffRHS, succTwoFactorDiffRHS, succTwoFactorRHS]
    rw [hshift2, hshift3, zpow_neg, show ((w + 1) ^ (2 : ℤ)) = (w + 1) ^ 2 by norm_cast]
    field_simp [hw1_ne]; ring
  have hd_T1 := (hasDerivAt_threeFactorDiffRHS hwn).congr_of_eventuallyEq hT1_ev
  have hd_T2 := (hasDerivAt_succTwoFactorDiffRHS hwn).congr_of_eventuallyEq hT2_ev
  have hd_S2 := (hasDerivAt_succTwoFactorRHS hwn).congr_of_eventuallyEq hS2_ev
  have hderiv_tot := (((hasDerivAt_comp_add_one hd_T1).add
    ((hasDerivAt_inv_sq_add_one hz1).mul (hasDerivAt_comp_add_one hd_S2))).add
    ((hasDerivAt_inv_add_one hz1).mul (hasDerivAt_comp_add_one hd_T2))).congr_of_eventuallyEq
    h_identity_open.symm |>.unique (hasDerivAt_threeFactorDiffRHS hzn)
  have htot_sum := (h2_G1.neg.add ((hs_a2.hasSum.mul_left (-2 * (z + 1) ^ (-3 : ℤ))).add
    (h1_a2.mul_left ((z + 1) ^ (-2 : ℤ))))).add
    ((hs_G2.hasSum.mul_left (-(z + 1) ^ (-2 : ℤ))).add (h2_G2.neg.mul_left ((z + 1)⁻¹)))
  rw [(hasDerivAt_threeFactorDiffRHS hwn).deriv, (hasDerivAt_succTwoFactorRHS hwn).deriv,
    (hasDerivAt_succTwoFactorDiffRHS hwn).deriv, (hA2 (z + 1) hw).tsum_eq,
    (hasSum_succTwoFactor_deriv hw).tsum_eq] at htot_sum
  convert htot_sum.neg using 1
  · ext m
    rw [← gammaChoose_natCast_add_natCast (m + 1) z]
    let df : ℂ → ℂ := fun w ↦ threeFactorCoeff (m + 1) *
      ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + w) - genHarmonic 1 w) /
        gammaChoose (((m + 1 : ℕ) : ℂ) + w) ((m + 1 : ℕ) : ℂ))
    have hddf : HasDerivAt df
        (-(((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
            (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            gammaChoose (((m + 1 : ℕ) : ℂ) + z) ((m + 1 : ℕ) : ℂ)))) z := by
      refine ((hasDerivAt_harmonicDiff_div_gammaChoose (m + 1) hzn).const_mul
        (threeFactorCoeff (m + 1))).congr_deriv ?_
      rw [threeFactorCoeff_succ]; ring
    have hddg := ((hasDerivAt_comp_add_one ((hasDerivAt_harmonicDiff_div_gammaChoose (m + 1)
        hwn).const_mul (threeFactorCoeff (m + 1)))).add
      ((hasDerivAt_inv_sq_add_one hz1).mul
        (hasDerivAt_const_div_gammaChoose_add_one (succTwoFactorCoeff (m + 1)) m hw))).add
      ((hasDerivAt_inv_add_one hz1).mul (hasDerivAt_comp_add_one
        ((hasDerivAt_harmonicDiff_div_gammaChoose (m + 1) hwn).const_mul
          (succTwoFactorCoeff (m + 1)))))
    have huniq := (hddf.congr_of_eventuallyEq (by
      filter_upwards [isOpen_domain_threeFactor.mem_nhds ⟨hz, hz1⟩] with w hw'
      exact (threeFactor_harmonicDiff_term_shift m hw'.1 hw'.2).symm)).unique hddg
    linear_combination -huniq
  · dsimp [S2, T2] at hderiv_tot
    rw [(hA2 (z + 1) hw).tsum_eq, (hasSum_succTwoFactor_deriv hw).tsum_eq] at hderiv_tot
    simp only [neg_add, neg_neg, mul_neg, neg_mul] at hderiv_tot ⊢
    linear_combination hderiv_tot

/-- `tsum` form of Theorem 13 on $\mathrm{Re}(z) > -2$ with $z \neq -1$. -/
theorem tsum_secondHarmonic_div_threeFactor_mul_gammaChoose {z : ℂ} (hz : -2 < z.re)
    (hz1 : z ≠ -1) :
    (∑' m : ℕ, ((genHarmonic 1 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 1 z) ^ 2 +
        (genHarmonic 2 (((m + 1 : ℕ) : ℂ) + z) - genHarmonic 2 z)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        gammaChoose (((m + 1 : ℕ) : ℂ) + z) z)) =
    genHarmonic 2 z - riemannZeta 2 -
      2 * (2 * z + 1) * (genHarmonic 3 z - riemannZeta 3) +
      3 * z * (z + 1) * (genHarmonic 4 z - riemannZeta 4) :=
  (hasSum_secondHarmonic_div_threeFactor_mul_gammaChoose hz hz1).tsum_eq

/-- Specialization of Theorem 13 at $z = 0$ (`line 572` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{H_{m + 1}^2 + H_{m + 1}^{(2)}}{(m + 1)(m + 2)(m + 3)} =
2\zeta(3) - \zeta(2).$$ -/
theorem hasSum_harmonic_sq_add_two_div_threeFactor :
    HasSum
      (fun m : ℕ ↦
        ((harmonic (m + 1) : ℂ) ^ 2 + (Harmonic.genHarmonic (m + 1) 2 : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ)))
      (2 * riemannZeta 3 - riemannZeta 2) := by
  have h := hasSum_secondHarmonic_div_threeFactor_mul_gammaChoose (z := 0)
    (by norm_num) (by norm_num)
  have hrhs :
      genHarmonic 2 0 - riemannZeta 2 - 2 * (2 * 0 + 1) * (genHarmonic 3 0 - riemannZeta 3) +
        3 * 0 * (0 + 1) * (genHarmonic 4 0 - riemannZeta 4) =
      2 * riemannZeta 3 - riemannZeta 2 := by simp; ring
  rw [← hrhs]
  refine h.congr_fun fun m ↦ ?_
  have h0 : (0 : ℂ) = ((0 : ℕ) : ℂ) := by norm_num
  rw [add_zero, genHarmonic_zero_right, sub_zero, h0, gammaChoose_natCast, Nat.choose_zero_right,
    Nat.cast_one, mul_one, genHarmonic_one_natCast, ← h0, genHarmonic_zero_right, sub_zero,
    show genHarmonic 2 ((m + 1 : ℕ) : ℂ) = (Harmonic.genHarmonic (m + 1) 2 : ℂ) from
      genHarmonic_natCast_eq_real 2 (m + 1)]

/-- `tsum` form of Theorem 13 at $z = 0$ (`line 572`). -/
theorem tsum_harmonic_sq_add_two_div_threeFactor :
    (∑' m : ℕ, ((harmonic (m + 1) : ℂ) ^ 2 + (Harmonic.genHarmonic (m + 1) 2 : ℂ)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ))) =
    2 * riemannZeta 3 - riemannZeta 2 :=
  hasSum_harmonic_sq_add_two_div_threeFactor.tsum_eq

/-- Specialization of Theorem 13 at $z = -1/2$ (`line 573` of `arXiv:2411.11849v1`):
$$\sum_{m=0}^\infty \frac{2^{2(m+1)}\bigl(O_{m + 1}^2 + O_{m + 1}^{(2)}\bigr)}
{(m + 1)(m + 2)(m + 3)\binom{2(m + 1)}{m + 1}} = \frac{\pi^4}{32} - \frac{\pi^2}{8}.$$ -/
theorem hasSum_centralBinom_oddHarmonic_sq_add_two_threeFactor :
    HasSum
      (fun m : ℕ ↦
        (2 : ℂ) ^ (2 * (m + 1)) *
            ((Harmonic.oddHarmonic (m + 1) 1 : ℂ) ^ 2 + (Harmonic.oddHarmonic (m + 1) 2 : ℂ)) /
          (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
            (Nat.centralBinom (m + 1) : ℂ)))
      ((Real.pi : ℂ) ^ 4 / 32 - (Real.pi : ℂ) ^ 2 / 8) := by
  have h := (hasSum_secondHarmonic_div_threeFactor_mul_gammaChoose (z := -1 / 2)
    (by norm_num) (by norm_num)).mul_left (1 / 4 : ℂ)
  have hrhs :
      (1 / 4 : ℂ) *
          (genHarmonic 2 (-1 / 2) - riemannZeta 2 -
            2 * (2 * (-1 / 2) + 1) * (genHarmonic 3 (-1 / 2) - riemannZeta 3) +
            3 * (-1 / 2) * (-1 / 2 + 1) * (genHarmonic 4 (-1 / 2) - riemannZeta 4)) =
      (Real.pi : ℂ) ^ 4 / 32 - (Real.pi : ℂ) ^ 2 / 8 := by
    have hh2 := genHarmonic_neg_one_half (r := 2) (by decide)
    rw [Nat.cast_ofNat, show (2 - (2 : ℂ) ^ 2) = -2 by norm_num] at hh2
    rw [hh2, genHarmonic_four_neg_one_half, riemannZeta_two, riemannZeta_four]; ring
  rw [← hrhs]; refine h.congr_fun fun m ↦ ?_
  have hd1 := genHarmonic_succ_natCast_sub_half 0 (m + 1)
  have hd2 := genHarmonic_succ_natCast_sub_half 1 (m + 1)
  rw [Nat.cast_zero, zero_add, Nat.cast_one, pow_one] at hd1
  rw [Nat.cast_one, one_add_one_eq_two, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num,
    show (2 : ℂ) ^ (1 + 1) = 4 by norm_num] at hd2
  have hcb : (Nat.centralBinom (m + 1) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_pos (m + 1)).ne'
  rw [← gammaChoose_natCast_add_natCast (m + 1) (-1 / 2),
    show ((m + 1 : ℕ) : ℂ) + (-1 / 2 : ℂ) = ((m + 1 : ℕ) : ℂ) - 1 / 2 by ring, hd1, hd2,
    ← div_div _ _ (gammaChoose _ _), div_eq_mul_one_div _ (gammaChoose _ _),
    inv_gammaChoose_natCast_sub_half (m + 1)]
  field_simp [hcb]; ring

/-- `tsum` form of Theorem 13 at $z = -1/2$ (`line 573`). -/
theorem tsum_centralBinom_oddHarmonic_sq_add_two_threeFactor :
    (∑' m : ℕ, (2 : ℂ) ^ (2 * (m + 1)) *
        ((Harmonic.oddHarmonic (m + 1) 1 : ℂ) ^ 2 + (Harmonic.oddHarmonic (m + 1) 2 : ℂ)) /
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * ((m + 3 : ℕ) : ℂ) *
        (Nat.centralBinom (m + 1) : ℂ))) =
    (Real.pi : ℂ) ^ 4 / 32 - (Real.pi : ℂ) ^ 2 / 8 :=
  hasSum_centralBinom_oddHarmonic_sq_add_two_threeFactor.tsum_eq
end Papers.arxiv_2411_11849
