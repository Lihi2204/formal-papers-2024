/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Trang H. Tran, Lam M.
   Nguyen, "Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization",
   arXiv:2410.22297, https://arxiv.org/abs/2410.22297. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22297.Alg2Schemes

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Algorithm 2 One-Epoch Key Estimates (Supplementary Document C.1)

Formalizes the one-epoch technical lemmas from Supplementary Document C.1 of Tran-Dinh, Tran,
and Nguyen, *"Shuffling Gradient-Based Methods for Nonconvex-Concave Minimax Optimization"*
(`arXiv:2410.22297`, NeurIPS 2024, CC BY 4.0) for the Algorithm 2 (`alg:SGM2`) schemes defined in
`Alg2Schemes.lean`.

## Main declarations

- **Supplementary Document C.1 key estimates**: `MinimaxProblem.alg2LowerGD_dist_sq_le`,
  `MinimaxProblem.alg2LowerStarSeq`, `MinimaxProblem.alg2LowerStarSeq_dist_sq_le`, `alg2CS`,
  `MinimaxProblem.bregmanNegHComp`, `MinimaxProblem.alg2LowerShufflingInner_sub_star_sq_le`,
  `MinimaxProblem.alg2LowerShufflingEpoch_dist_sq_le`,
  `MinimaxProblem.alg2LowerShuffling_dist_sq_le`, `MinimaxProblem.alg2UpperDrift_le`,
  `MinimaxProblem.alg2GradWEst_sub_gradWAvg_sq_le`, `MinimaxProblem.gradWAvg_sub_gradPhi0_sq_le`,
  `MinimaxProblem.alg2GradWEst_sub_gradPhi0_sq_le`,
  `MinimaxProblem.alg2UpperShufflingEpoch_descent_le`.

## Source correspondence

- `suppdocs/SGM_supp_docs_part3.tex`: `le:SGM2_bound_u1_dist1`, `\eqref{eq:SGM2_ui^star_quantity}`,
  `le:SGM2_bound_ut_dist2`, `le:SGM2_key_bounds_for_ut2`, `\eqref{eq:SGM2_gt_quantity}`,
  `le:SGM2_key_bounds_for_wt_2`, `le:SGM2_key_bounds_for_Phi_2`.

## Formalization notes

See `Papers/arxiv_2410_22297/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2410_22297/Counterexamples.lean`:
- `le:SGM2_bound_ut_dist2` and `le:SGM2_key_bounds_for_ut2` replace the paper's typographical
  $\nabla\Phi_0(\widetilde{w}_{t-1})$ with the exact lower-level average gradient
  $\nabla_u \mathcal{H}(\widetilde{w}_{t-1}, u_0^*(\widetilde{w}_{t-1}))$.
- `eq:SGM2_key_est_for_ut2b` and `eq:SGM2_key_est_for_ut2c` require the inner step-size bound
  $L_u \hat{\eta}_t \le n$ (and $\mu_H \le L_u$, automatic when $q > 0$).
-/

public section

noncomputable section

open Filter Metric Set Topology VariationalAnalysis
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22297

private lemma prefixFinset_card {n i : ℕ} (hi : i ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i).card = i := by
  have hbij : (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i) =
      Finset.univ.image (Fin.castLE hi) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ (Fin.castLE_injective hi), Finset.card_fin]

private lemma sum_fin_val_le_half_sq (n : ℕ) : (∑ i : Fin n, (i : ℝ)) ≤ (n : ℝ) ^ 2 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ)) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith

private lemma sum_fin_val_sq_le_third_cube (n : ℕ) :
    (∑ i : Fin n, (i : ℝ) ^ 2) ≤ (n : ℝ) ^ 3 / 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ℝ) ^ 2) n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]; push_cast
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith

private lemma sum_ite_lt_succ {n k : ℕ} {α : Type*} [AddCommMonoid α] (hk : k < n)
    (f : Fin n → α) :
    (∑ j : Fin n, if (j : ℕ) < k + 1 then f j else 0) =
      (∑ j : Fin n, if (j : ℕ) < k then f j else 0) + f ⟨k, hk⟩ := by
  let fk : Fin n := ⟨k, hk⟩
  have hterm : ∀ j : Fin n, (if (j : ℕ) < k + 1 then f j else 0) =
      (if (j : ℕ) < k then f j else 0) + (if j = fk then f j else 0) := fun j ↦ by
    by_cases hj : j = fk
    · subst hj; simp [fk]
    · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
      have hiff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
      simp [hj, hiff]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rfl

private lemma norm_sum_sq_le_card_mul_sum_sq {α E : Type*} [NormedAddCommGroup E]
    (s : Finset α) (f : α → E) :
    ‖∑ j ∈ s, f j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := s) (f := fun j ↦ ‖f j‖))

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private lemma norm_add3_sq_le_three_mul {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a + (b + c)‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + (b + c)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le a (b + c)).trans (by linarith [norm_add_le b c])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-! ### Supplementary Document C.1: Lower-level gradient ascent bound (`le:SGM2_bound_u1_dist1`) -/

private lemma coercivity_neg_HAvg_scaled {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (w : Euc p) (u₁ u₂ : Euc q) :
    Lu * μH * ‖u₁ - u₂‖ ^ 2 + ‖(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂)‖ ^ 2 ≤
      (Lu + μH) * ⟪(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂), u₁ - u₂⟫ := by
  by_cases hsub : Subsingleton (Euc q)
  · rw [Subsingleton.elim u₁ u₂]; simp
  · have hnt : Nontrivial (Euc q) := not_subsingleton_iff_nontrivial.1 hsub
    have hsc : StrongConvexOn univ μH (fun u ↦ -P.HAvg w u) :=
      UniformConcaveOn.neg (hNC.strongConcave_HAvg_u w)
    have hsm := hNC.hasLipschitzGrad_neg_HAvg_u hA0 w
    have hμLu : μH ≤ Lu := hsc.le_of_hasLipschitzGrad hsm
    rcases hNC.muH_nonneg.eq_or_lt with hμ0 | hμpos
    · rw [← hμ0, mul_zero, zero_mul, zero_add, add_zero]
      rcases hNC.Lu_nonneg.eq_or_lt with hL0 | hLpos
      · have hlip := hsm.lipschitz u₁ u₂
        rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
        rw [hlip, norm_zero, zero_pow two_ne_zero, inner_zero_left, mul_zero]
      · exact TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hLpos
          (hA0.concave_HAvg_u P w).neg hsm.hasFDerivAt
          hsm.apply_le_add_inner_add_div_norm_sq u₁ u₂
    · have hLpos : 0 < Lu := lt_of_lt_of_le hμpos hμLu
      have hsum_pos : 0 < μH + Lu := add_pos hμpos hLpos
      have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
        hμpos hLpos hsc hsm u₁ u₂
      have hmul := mul_le_mul_of_nonneg_left hnest hsum_pos.le
      have hne : μH + Lu ≠ 0 := hsum_pos.ne'
      have hlhs : (μH + Lu) * (μH * Lu / (μH + Lu) * ‖u₁ - u₂‖ ^ 2 +
            1 / (μH + Lu) * ‖(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂)‖ ^ 2) =
          Lu * μH * ‖u₁ - u₂‖ ^ 2 +
            ‖(-gradUAvg gradU w u₁) - (-gradUAvg gradU w u₂)‖ ^ 2 := by field_simp
      rwa [hlhs, add_comm μH Lu] at hmul

private lemma alg2LowerGDStep_dist_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    {ηHat : ℝ≥0} (hηHat : 0 < ηHat) (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (wPrev : Euc p) (u : Euc q) :
    ‖P.alg2LowerGDStep gradU ηHat wPrev u - P.u0Star wPrev‖ ^ 2 ≤
      (1 / (1 + 2 * μh * (ηHat : ℝ))) * (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) *
        ‖u - P.u0Star wPrev‖ ^ 2 := by
  set uStar : Euc q := P.u0Star wPrev
  have huStar_fp := P.u0Star_eq_proximalOp hA0 hNC hμh hpos hηHat wPrev
  have hprox := prox_contraction_of_strongConvexOn P.hh hμh0 hμh hηHat
    (u + (ηHat : ℝ) • gradUAvg gradU wPrev u)
    (uStar + (ηHat : ℝ) • gradUAvg gradU wPrev uStar)
  rw [← huStar_fp, ← P.alg2LowerGDStep_apply gradU ηHat wPrev u] at hprox
  set g : Euc q → Euc q := fun z ↦ -gradUAvg gradU wPrev z
  have hdiff_eq : (u + (ηHat : ℝ) • gradUAvg gradU wPrev u) -
      (uStar + (ηHat : ℝ) • gradUAvg gradU wPrev uStar) =
      (u - uStar) - (ηHat : ℝ) • (g u - g uStar) := by
    simp only [g, neg_sub_neg, smul_sub]; abel
  have hη_nn : 0 ≤ (ηHat : ℝ) := NNReal.coe_nonneg ηHat
  have hsq_exp : ‖(u - uStar) - (ηHat : ℝ) • (g u - g uStar)‖ ^ 2 =
      ‖u - uStar‖ ^ 2 - 2 * (ηHat : ℝ) * ⟪g u - g uStar, u - uStar⟫ +
        (ηHat : ℝ) ^ 2 * ‖g u - g uStar‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη_nn, real_inner_smul_right,
      real_inner_comm, mul_pow]; ring
  have hstep_sq : ‖(u - uStar) - (ηHat : ℝ) • (g u - g uStar)‖ ^ 2 ≤
      (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) * ‖u - uStar‖ ^ 2 := by
    rcases (add_nonneg hNC.Lu_nonneg hNC.muH_nonneg).eq_or_lt with hsum0 | hsum_pos
    · have hLu0 : Lu = 0 := by linarith [hNC.Lu_nonneg, hNC.muH_nonneg]
      have hμ0 : μH = 0 := by linarith [hNC.Lu_nonneg, hNC.muH_nonneg]
      have hlip := (hNC.hasLipschitzGrad_neg_HAvg_u hA0 wPrev).lipschitz u uStar
      rw [hLu0, zero_mul, norm_le_zero_iff] at hlip
      have hg0 : g u - g uStar = 0 := hlip
      rw [hsq_exp, hg0, hLu0, hμ0]; simp
    · have hcoerc := P.coercivity_neg_HAvg_scaled hA0 hNC wPrev u uStar
      have hsum_ne : Lu + μH ≠ 0 := hsum_pos.ne'
      have hcoerc_div : (Lu * μH / (Lu + μH)) * ‖u - uStar‖ ^ 2 +
          (1 / (Lu + μH)) * ‖g u - g uStar‖ ^ 2 ≤ ⟪g u - g uStar, u - uStar⟫ := by
        have hmul := mul_le_mul_of_nonneg_left hcoerc (inv_nonneg.mpr hsum_pos.le)
        have hL : (Lu + μH)⁻¹ * (Lu * μH * ‖u - uStar‖ ^ 2 + ‖g u - g uStar‖ ^ 2) =
            (Lu * μH / (Lu + μH)) * ‖u - uStar‖ ^ 2 +
              (1 / (Lu + μH)) * ‖g u - g uStar‖ ^ 2 := by field_simp
        have hR : (Lu + μH)⁻¹ * ((Lu + μH) * ⟪g u - g uStar, u - uStar⟫) =
            ⟪g u - g uStar, u - uStar⟫ := by field_simp
        rwa [hL, hR] at hmul
      have h2η := mul_le_mul_of_nonneg_left hcoerc_div (show 0 ≤ 2 * (ηHat : ℝ) by positivity)
      have hcoeff_g : (ηHat : ℝ) ^ 2 - 2 * (ηHat : ℝ) * (1 / (Lu + μH)) ≤ 0 := by
        have hdiv : (ηHat : ℝ) * ((Lu + μH) * (ηHat : ℝ) - 2) / (Lu + μH) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos hη_nn (sub_nonpos.mpr hηHat_ub)) hsum_pos.le
        have hid : (ηHat : ℝ) * ((Lu + μH) * (ηHat : ℝ) - 2) / (Lu + μH) =
            (ηHat : ℝ) ^ 2 - 2 * (ηHat : ℝ) * (1 / (Lu + μH)) := by field_simp
        linarith
      have hg_nonpos : ((ηHat : ℝ) ^ 2 - 2 * (ηHat : ℝ) * (1 / (Lu + μH))) *
          ‖g u - g uStar‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcoeff_g (sq_nonneg _)
      rw [hsq_exp]
      have halg : 2 * (ηHat : ℝ) * (Lu * μH / (Lu + μH)) * ‖u - uStar‖ ^ 2 =
          (2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) * ‖u - uStar‖ ^ 2 := by ring
      linarith
  rw [hdiff_eq] at hprox
  exact (hprox.trans (mul_le_mul_of_nonneg_left hstep_sq (by positivity))).trans_eq (by ring)

/-- **Lemma C.1 (`le:SGM2_bound_u1_dist1`)**: $S$-step contraction of the lower-level proximal
gradient ascent scheme `\eqref{eq:GD4lower_prob}` when $(L_u + \mu_H)\hat{\eta} \le 2$:
$$\|\widetilde{u}_t - u_0^*(\widetilde{w}_{t-1})\|^2 \le
  \frac{1}{(1 + 2\mu_h \hat{\eta})^S}
  \Bigl(1 - \frac{2 L_u \mu_H \hat{\eta}}{L_u + \mu_H}\Bigr)^S
  \|\widetilde{u}_{t-1} - u_0^*(\widetilde{w}_{t-1})\|^2.$$ -/
theorem alg2LowerGD_dist_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    {ηHat : ℝ≥0} (hηHat : 0 < ηHat) (hηHat_ub : (Lu + μH) * (ηHat : ℝ) ≤ 2)
    (wPrev : Euc p) (S : ℕ) (uPrev : Euc q) :
    ‖P.alg2LowerGD gradU ηHat wPrev S uPrev - P.u0Star wPrev‖ ^ 2 ≤
      (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S *
        (1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH)) ^ S *
        ‖uPrev - P.u0Star wPrev‖ ^ 2 := by
  have hfac_nn : 0 ≤ 1 - 2 * Lu * μH * (ηHat : ℝ) / (Lu + μH) := by
    rcases (add_nonneg hNC.Lu_nonneg hNC.muH_nonneg).eq_or_lt with hsum0 | hsum_pos
    · have hLu0 : Lu = 0 := by linarith [hNC.Lu_nonneg, hNC.muH_nonneg]
      simp [hLu0]
    · rw [sub_nonneg, div_le_iff₀ hsum_pos, one_mul]
      have h1 : 2 * Lu * μH * (ηHat : ℝ) ≤ 4 * Lu * μH / (Lu + μH) := by
        have h2nn : (0 : ℝ) ≤ 2 * Lu * μH := by positivity [hNC.Lu_nonneg, hNC.muH_nonneg]
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hηHat_ub h2nn)
          hsum_pos.le
        have hne : Lu + μH ≠ 0 := hsum_pos.ne'
        have hL : 2 * Lu * μH * ((Lu + μH) * (ηHat : ℝ)) / (Lu + μH) =
            2 * Lu * μH * (ηHat : ℝ) := by field_simp
        linarith [hdiv, hL, show 2 * Lu * μH * 2 / (Lu + μH) = 4 * Lu * μH / (Lu + μH) by ring]
      exact h1.trans (by rw [div_le_iff₀ hsum_pos]; nlinarith [sq_nonneg (Lu - μH)])
  have hden_nn : 0 ≤ 1 / (1 + 2 * μh * (ηHat : ℝ)) := by positivity
  induction S with
  | zero => simp
  | succ S ih =>
    rw [alg2LowerGD_succ]
    have h1 := P.alg2LowerGDStep_dist_sq_le hA0 hNC hμh hμh0 hpos hηHat hηHat_ub wPrev
      (P.alg2LowerGD gradU ηHat wPrev S uPrev)
    refine (h1.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hden_nn hfac_nn))).trans_eq ?_
    rw [pow_succ', pow_succ']; ring

/-! ### Supplementary Document C.1: Shuffling reference sequence and Bregman bounds -/

/-- Reference sequence `\eqref{eq:SGM2_ui^star_quantity}` for the lower-level shuffling
analysis: $u_i^{s*} := u_0^*(w) + \frac{\hat{\eta}}{n} \sum_{j < i}
\nabla_u \mathcal{H}_{\pi(j)}(w, u_0^*(w))$. -/
def alg2LowerStarSeq (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (i : ℕ) : Euc q :=
  P.u0Star wPrev + ((ηHat : ℝ) / n) •
    ∑ j : Fin n, if (j : ℕ) < i then gradU (π j) wPrev (P.u0Star wPrev) else 0

@[grind =]
theorem alg2LowerStarSeq_apply (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (i : ℕ) :
    P.alg2LowerStarSeq gradU ηHat wPrev π i =
      P.u0Star wPrev + ((ηHat : ℝ) / n) •
        ∑ j : Fin n, if (j : ℕ) < i then gradU (π j) wPrev (P.u0Star wPrev) else 0 := by rfl

@[simp, grind =]
theorem alg2LowerStarSeq_zero (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) :
    P.alg2LowerStarSeq gradU ηHat wPrev π 0 = P.u0Star wPrev := by
  simp [alg2LowerStarSeq_apply]

@[simp]
theorem alg2LowerStarSeq_succ (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    P.alg2LowerStarSeq gradU ηHat wPrev π (i + 1) =
      P.alg2LowerStarSeq gradU ηHat wPrev π i +
        ((ηHat : ℝ) / n) • gradU (π ⟨i, hi⟩) wPrev (P.u0Star wPrev) := by
  simp only [alg2LowerStarSeq_apply]
  rw [sum_ite_lt_succ hi fun j ↦ gradU (π j) wPrev (P.u0Star wPrev), smul_add]; abel

theorem alg2LowerStarSeq_n (gradU : Fin n → Euc p → Euc q → Euc q) (ηHat : ℝ≥0)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) :
    P.alg2LowerStarSeq gradU ηHat wPrev π n =
      P.u0Star wPrev + (ηHat : ℝ) • gradUAvg gradU wPrev (P.u0Star wPrev) := by
  rw [alg2LowerStarSeq_apply, gradUAvg_apply, smul_smul, div_eq_mul_inv]
  congr 2
  have hsum : (∑ j : Fin n, if (j : ℕ) < n then gradU (π j) wPrev (P.u0Star wPrev) else 0) =
      ∑ j : Fin n, gradU (π j) wPrev (P.u0Star wPrev) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  rw [hsum]; exact Equiv.sum_comp π fun k ↦ gradU k wPrev (P.u0Star wPrev)

/-- **Lemma C.2 (`le:SGM2_bound_ut_dist2`, repaired with exact `gradUAvg`)**:
For all $0 \le i \le n$,
$$\|u_i^{s*} - u_0^*(w)\|^2 \le
  \frac{2\hat{\eta}^2 i}{n}\bigl(\Theta_u \|\nabla_u\mathcal{H}(w, u_0^*(w))\|^2 + \sigma_u^2\bigr)
  + \frac{2\hat{\eta}^2 i^2}{n^2} \|\nabla_u\mathcal{H}(w, u_0^*(w))\|^2
  \le 2\hat{\eta}^2 \bigl[(\Theta_u + 1)\|\nabla_u\mathcal{H}(w, u_0^*(w))\|^2 + \sigma_u^2\bigr].$$
-/
theorem alg2LowerStarSeq_dist_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (ηHat : ℝ≥0) (wPrev : Euc p) (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) :
    ‖P.alg2LowerStarSeq gradU ηHat wPrev π i - P.u0Star wPrev‖ ^ 2 ≤
        (2 * (ηHat : ℝ) ^ 2 * i / n) *
          (Θu * ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 + σu ^ 2) +
          (2 * (ηHat : ℝ) ^ 2 * i ^ 2 / n ^ 2) *
            ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 ∧
      ‖P.alg2LowerStarSeq gradU ηHat wPrev π i - P.u0Star wPrev‖ ^ 2 ≤
        2 * (ηHat : ℝ) ^ 2 *
          ((Θu + 1) * ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 + σu ^ 2) := by
  set uStar : Euc q := P.u0Star wPrev
  set gAvg : Euc q := gradUAvg gradU wPrev uStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have h1 : ‖P.alg2LowerStarSeq gradU ηHat wPrev π i - uStar‖ ^ 2 ≤
      (2 * (ηHat : ℝ) ^ 2 * i / n) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) +
        (2 * (ηHat : ℝ) ^ 2 * i ^ 2 / n ^ 2) * ‖gAvg‖ ^ 2 := by
    rw [alg2LowerStarSeq_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (NNReal.coe_nonneg ηHat) hn_pos.le), mul_pow]
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < i
    have hs_card : s.card = i := prefixFinset_card hi
    have hs_sum : (∑ j : Fin n, if (j : ℕ) < i then gradU (π j) wPrev uStar else 0) =
        ∑ j ∈ s, gradU (π j) wPrev uStar := (Finset.sum_filter _ _).symm
    rw [hs_sum]
    have hdecomp : ∑ j ∈ s, gradU (π j) wPrev uStar =
        (∑ j ∈ s, (gradU (π j) wPrev uStar - gAvg)) + (i : ℝ) • gAvg := by
      calc ∑ j ∈ s, gradU (π j) wPrev uStar
          = ∑ j ∈ s, ((gradU (π j) wPrev uStar - gAvg) + gAvg) :=
            Finset.sum_congr rfl fun j _ ↦ by abel
        _ = (∑ j ∈ s, (gradU (π j) wPrev uStar - gAvg)) + (i : ℝ) • gAvg := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hs_card, Nat.cast_smul_eq_nsmul]
    have hcs := norm_sum_sq_le_card_mul_sum_sq s (fun j : Fin n ↦ gradU (π j) wPrev uStar - gAvg)
    rw [hs_card] at hcs
    have hsum_all : ∑ j ∈ s, ‖gradU (π j) wPrev uStar - gAvg‖ ^ 2 ≤
        ∑ k : Fin n, ‖gradU k wPrev uStar - gAvg‖ ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ sq_nonneg _).trans_eq
        (Equiv.sum_comp π fun k ↦ ‖gradU k wPrev uStar - gAvg‖ ^ 2)
    have hvar : ∑ k : Fin n, ‖gradU k wPrev uStar - gAvg‖ ^ 2 ≤
        (n : ℝ) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) := by
      have hv := mul_le_mul_of_nonneg_left (hNC.variance_u wPrev uStar) hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hv
    have hterm1 : ‖∑ j ∈ s, (gradU (π j) wPrev uStar - gAvg)‖ ^ 2 ≤
        (i : ℝ) * ((n : ℝ) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hsum_all.trans hvar) (Nat.cast_nonneg i))
    have hterm2 : ‖(i : ℝ) • gAvg‖ ^ 2 = (i : ℝ) ^ 2 * ‖gAvg‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg i), mul_pow]
    have hcomb : ‖∑ j ∈ s, gradU (π j) wPrev uStar‖ ^ 2 ≤
        2 * ((i : ℝ) * ((n : ℝ) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2))) +
          2 * ((i : ℝ) ^ 2 * ‖gAvg‖ ^ 2) := by
      rw [hdecomp]; exact (norm_add_sq_le_two_mul _ _).trans (by linarith [hterm1, hterm2])
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg ((ηHat : ℝ) / n))
    have halg : ((ηHat : ℝ) / n) ^ 2 *
        (2 * ((i : ℝ) * ((n : ℝ) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2))) +
          2 * ((i : ℝ) ^ 2 * ‖gAvg‖ ^ 2)) =
        (2 * (ηHat : ℝ) ^ 2 * i / n) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) +
          (2 * (ηHat : ℝ) ^ 2 * i ^ 2 / n ^ 2) * ‖gAvg‖ ^ 2 := by field_simp [hn0]
    exact hmul.trans_eq halg
  have hi_le : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hi_div : (i : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr hi_le
  have hi_sq_div : (i : ℝ) ^ 2 / n ^ 2 ≤ 1 :=
    (div_le_one (pow_pos hn_pos 2)).mpr (pow_le_pow_left₀ (Nat.cast_nonneg i) hi_le 2)
  have hv_nn : 0 ≤ Θu * ‖gAvg‖ ^ 2 + σu ^ 2 :=
    add_nonneg (mul_nonneg hNC.thetaU_nonneg (sq_nonneg _)) (sq_nonneg _)
  have h2η_nn : (0 : ℝ) ≤ 2 * (ηHat : ℝ) ^ 2 := by positivity
  have hA : (2 * (ηHat : ℝ) ^ 2 * i / n) * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) ≤
      2 * (ηHat : ℝ) ^ 2 * (Θu * ‖gAvg‖ ^ 2 + σu ^ 2) := by
    rw [show 2 * (ηHat : ℝ) ^ 2 * i / n = 2 * (ηHat : ℝ) ^ 2 * ((i : ℝ) / n) by ring]
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi_div h2η_nn) hv_nn
  have hB : (2 * (ηHat : ℝ) ^ 2 * i ^ 2 / n ^ 2) * ‖gAvg‖ ^ 2 ≤
      2 * (ηHat : ℝ) ^ 2 * ‖gAvg‖ ^ 2 := by
    rw [show 2 * (ηHat : ℝ) ^ 2 * i ^ 2 / n ^ 2 =
        2 * (ηHat : ℝ) ^ 2 * ((i : ℝ) ^ 2 / n ^ 2) by ring]
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi_sq_div h2η_nn) (sq_nonneg _)
  exact ⟨h1, h1.trans (by linarith)⟩

end MinimaxProblem

/-- Constant $C_S$ from `le:SGM2_key_bounds_for_ut2` (`\eqref{eq:SGM2_key_est_for_ut2c}`):
$$C_S := \Bigl(\sum_{j=0}^{n-1} \frac{1}{1 + 2\mu_h \hat{\eta}}
    \bigl(1 - \tfrac{\mu_H \hat{\eta}}{n}\bigr)^j\Bigr)
  \sum_{s=0}^{S-1} \frac{1}{(1 + 2\mu_h \hat{\eta})^s}
    \bigl(1 - \tfrac{\mu_H \hat{\eta}}{n}\bigr)^{n s}.$$ -/
def alg2CS (n : ℕ) (μh μH : ℝ) (ηHat : ℝ≥0) (S : ℕ) : ℝ :=
  (∑ j : Fin n, (1 / (1 + 2 * μh * (ηHat : ℝ))) * (1 - μH * (ηHat : ℝ) / n) ^ (j : ℕ)) *
    ∑ s : Fin S, (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ (s : ℕ) *
      (1 - μH * (ηHat : ℝ) / n) ^ (n * (s : ℕ))

@[grind =]
theorem alg2CS_apply (n : ℕ) (μh μH : ℝ) (ηHat : ℝ≥0) (S : ℕ) :
    alg2CS n μh μH ηHat S =
      (∑ j : Fin n, (1 / (1 + 2 * μh * (ηHat : ℝ))) *
          (1 - μH * (ηHat : ℝ) / n) ^ (j : ℕ)) *
        ∑ s : Fin S, (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ (s : ℕ) *
          (1 - μH * (ηHat : ℝ) / n) ^ (n * (s : ℕ)) := by rfl

namespace MinimaxProblem

variable {p q n : ℕ} (P : MinimaxProblem p q n)

/-- Component Bregman divergence `\eqref{eq:SGM2_key_bounds_for_ut2_breg_dist}` generated by
$g_i(u) := -\mathcal{H}_i(w, u)$:
$D_i(u_1, u_2) := -\mathcal{H}_i(w, u_1) + \mathcal{H}_i(w, u_2) -
\langle -\nabla_u \mathcal{H}_i(w, u_2), u_1 - u_2 \rangle$. -/
def bregmanNegHComp (gradU : Fin n → Euc p → Euc q → Euc q) (i : Fin n)
    (w : Euc p) (u₁ u₂ : Euc q) : ℝ :=
  (-P.HComp i w u₁) - (-P.HComp i w u₂) - ⟪-gradU i w u₂, u₁ - u₂⟫

@[grind =]
theorem bregmanNegHComp_apply (gradU : Fin n → Euc p → Euc q → Euc q) (i : Fin n)
    (w : Euc p) (u₁ u₂ : Euc q) :
    P.bregmanNegHComp gradU i w u₁ u₂ =
      (-P.HComp i w u₁) - (-P.HComp i w u₂) - ⟪-gradU i w u₂, u₁ - u₂⟫ := by rfl

private lemma bregmanNegHComp_nonneg {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} (hA0 : P.AssumptionA0 gradW gradU)
    (i : Fin n) (w : Euc p) (u₁ u₂ : Euc q) :
    0 ≤ P.bregmanNegHComp gradU i w u₁ u₂ := by
  have hd : HasFDerivAt (fun u ↦ -P.HComp i w u) (innerSL ℝ (-gradU i w u₂)) u₂ :=
    (hA0.hasFDerivAt_u i w u₂).neg.congr_fderiv (by ext; simp)
  have hle := (hA0.concave_u i w).neg.add_inner_le_of_hasFDerivAt
    (g := fun _ ↦ -gradU i w u₂) hd u₁
  simp only [Pi.neg_apply] at hle
  rw [bregmanNegHComp_apply]; linarith

private lemma hasLipschitzGrad_neg_HComp_u {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w : Euc p) :
    TauCeti.HasLipschitzGrad Lu (fun u ↦ -P.HComp i w u) (fun u ↦ -gradU i w u) := by
  refine ⟨hNC.Lu_nonneg, fun u ↦ (hA0.hasFDerivAt_u i w u).neg.congr_fderiv (by ext; simp),
    fun u₁ u₂ ↦ ?_⟩
  rw [neg_sub_neg, norm_sub_rev]; exact hNC.gradU_lipschitz_u i w u₁ u₂

private lemma norm_gradU_sub_sq_le_two_mul_Lu_bregman {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (i : Fin n) (w : Euc p) (u uStar : Euc q) :
    ‖(-gradU i w u) - (-gradU i w uStar)‖ ^ 2 ≤ 2 * Lu * P.bregmanNegHComp gradU i w u uStar := by
  have hsm := P.hasLipschitzGrad_neg_HComp_u hA0 hNC i w
  let φ : Euc q → ℝ := fun z ↦ P.bregmanNegHComp gradU i w z uStar
  let gφ : Euc q → Euc q := fun z ↦ (-gradU i w z) - (-gradU i w uStar)
  have hφ_sm : TauCeti.HasLipschitzGrad Lu φ gφ := by
    refine ⟨hNC.Lu_nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · have hz := (hsm.hasFDerivAt z).sub_const (-P.HComp i w uStar)
      have hlin : HasFDerivAt (fun x ↦ ⟪-gradU i w uStar, x - uStar⟫)
          (innerSL ℝ (-gradU i w uStar)) z :=
        ((innerSL ℝ (-gradU i w uStar)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const uStar)).congr_fderiv (by ext v; simp)
      exact (hz.sub hlin).congr_fderiv (by ext v; simp [gφ])
    · rw [show gφ z₁ - gφ z₂ = (-gradU i w z₁) - (-gradU i w z₂) by simp only [gφ]; abel]
      exact hsm.lipschitz z₁ z₂
  have hmin : IsMinOn φ univ uStar := fun z _ ↦ by
    have h0 : φ uStar = 0 := by simp [φ, bregmanNegHComp_apply]
    rw [h0]; exact P.bregmanNegHComp_nonneg hA0 i w z uStar
  have h0 : φ uStar = 0 := by simp [φ, bregmanNegHComp_apply]
  simpa only [gφ, φ, h0, sub_zero] using hφ_sm.norm_grad_sq_le_two_mul_sub_of_isMin hmin u

/-- **Lemma C.3 (`le:SGM2_key_bounds_for_ut2`), inner step (`\eqref{eq:SGM2_key_est_for_ut2}`,
repaired with exact `gradUAvg`)**:
For each $i \in \mathrm{Fin}\,n$,
$$\|u_{i+1} - u_{i+1}^{s*}\|^2 \le
  \bigl(1 - \tfrac{\mu_H \hat{\eta}}{n}\bigr) \|u_i - u_i^{s*}\|^2 +
  \frac{2 L_u \hat{\eta}^3}{n}\bigl[(\Theta_u + 1)\|\nabla_u\mathcal{H}(w, u_0^*(w))\|^2 +
    \sigma_u^2\bigr] -
  \frac{2\hat{\eta}}{n}\bigl(1 - \tfrac{L_u \hat{\eta}}{n}\bigr)
    D_{\pi(i)}(u_i, u_0^*(w)).$$ -/
theorem alg2LowerShufflingInner_sub_star_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (ηHat : ℝ≥0) (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uStart : Euc q) (i : Fin n) :
    ‖alg2LowerShufflingInner gradU ηHat wPrev π uStart i.succ -
        P.alg2LowerStarSeq gradU ηHat wPrev π (i + 1)‖ ^ 2 ≤
      (1 - μH * (ηHat : ℝ) / n) *
          ‖alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc -
            P.alg2LowerStarSeq gradU ηHat wPrev π i‖ ^ 2 +
        (2 * Lu * (ηHat : ℝ) ^ 3 / n) *
          ((Θu + 1) * ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 + σu ^ 2) -
        (2 * (ηHat : ℝ) / n) * (1 - Lu * (ηHat : ℝ) / n) *
          P.bregmanNegHComp gradU (π i) wPrev
            (alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc) (P.u0Star wPrev) := by
  set uPrev := alg2LowerShufflingInner gradU ηHat wPrev π uStart i.castSucc
  set uPrevStar := P.alg2LowerStarSeq gradU ηHat wPrev π i
  set uStar := P.u0Star wPrev
  set dg : Euc q → Euc q := fun u ↦ -gradU (π i) wPrev u
  have hstep_u : alg2LowerShufflingInner gradU ηHat wPrev π uStart i.succ =
      uPrev - ((ηHat : ℝ) / n) • dg uPrev := by
    rw [alg2LowerShufflingInner_succ]; simp only [dg, smul_neg, sub_neg_eq_add, uPrev]
  have hstep_s : P.alg2LowerStarSeq gradU ηHat wPrev π (i + 1) =
      uPrevStar - ((ηHat : ℝ) / n) • dg uStar := by
    rw [P.alg2LowerStarSeq_succ gradU ηHat wPrev π i.isLt]
    simp only [dg, smul_neg, sub_neg_eq_add, uPrevStar, uStar]
  have hdiff_eq :
      (uPrev - ((ηHat : ℝ) / n) • dg uPrev) - (uPrevStar - ((ηHat : ℝ) / n) • dg uStar) =
      (uPrev - uPrevStar) - ((ηHat : ℝ) / n) • (dg uPrev - dg uStar) := by
    rw [smul_sub]; abel
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hstep_nn : 0 ≤ (ηHat : ℝ) / n := div_nonneg (NNReal.coe_nonneg ηHat) hn_pos.le
  rw [hstep_u, hstep_s, hdiff_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hstep_nn,
    real_inner_smul_right, real_inner_comm, mul_pow]
  have hthree : ⟪dg uPrev - dg uStar, uPrev - uPrevStar⟫ =
      P.bregmanNegHComp gradU (π i) wPrev uPrevStar uPrev +
        P.bregmanNegHComp gradU (π i) wPrev uPrev uStar -
        P.bregmanNegHComp gradU (π i) wPrev uPrevStar uStar := by
    simp only [bregmanNegHComp_apply, dg, inner_sub_left]
    have h1 : ⟪-gradU (π i) wPrev uPrev, uPrevStar - uPrev⟫ =
        -⟪-gradU (π i) wPrev uPrev, uPrev - uPrevStar⟫ := by rw [← inner_neg_right, neg_sub]
    have h2 : ⟪-gradU (π i) wPrev uStar, uPrev - uStar⟫ -
          ⟪-gradU (π i) wPrev uStar, uPrevStar - uStar⟫ =
        ⟪-gradU (π i) wPrev uStar, uPrev - uPrevStar⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hsc : μH / 2 * ‖uPrev - uPrevStar‖ ^ 2 ≤
      P.bregmanNegHComp gradU (π i) wPrev uPrevStar uPrev := by
    have hd : HasFDerivAt (fun u ↦ -P.HComp (π i) wPrev u) (innerSL ℝ (dg uPrev)) uPrev :=
      (hA0.hasFDerivAt_u (π i) wPrev uPrev).neg.congr_fderiv (by ext; simp [dg])
    have hsc_neg : StrongConvexOn univ μH (fun u ↦ -P.HComp (π i) wPrev u) :=
      UniformConcaveOn.neg (hNC.strongConcave_u (π i) wPrev)
    have hle := hsc_neg.add_inner_add_half_le_of_hasFDerivAt (g := dg) hd uPrevStar
    rw [norm_sub_rev uPrevStar uPrev] at hle
    rw [bregmanNegHComp_apply]
    change -P.HComp (π i) wPrev uPrev + ⟪-gradU (π i) wPrev uPrev, uPrevStar - uPrev⟫ +
      μH / 2 * ‖uPrev - uPrevStar‖ ^ 2 ≤ -P.HComp (π i) wPrev uPrevStar at hle
    linarith
  have hsm_ub : P.bregmanNegHComp gradU (π i) wPrev uPrevStar uStar ≤
      Lu / 2 * ‖uPrevStar - uStar‖ ^ 2 := by
    have hle := (P.hasLipschitzGrad_neg_HComp_u hA0 hNC (π i)
      wPrev).apply_le_add_inner_add_div_norm_sq uStar uPrevStar
    rw [bregmanNegHComp_apply]; linarith
  have hgrad_bd := P.norm_gradU_sub_sq_le_two_mul_Lu_bregman hA0 hNC (π i) wPrev uPrev uStar
  have hstar_bd : ‖uPrevStar - uStar‖ ^ 2 ≤
      2 * (ηHat : ℝ) ^ 2 * ((Θu + 1) * ‖gradUAvg gradU wPrev uStar‖ ^ 2 + σu ^ 2) :=
    (P.alg2LowerStarSeq_dist_sq_le hNC ηHat wPrev π (Nat.le_of_lt i.isLt)).2
  have h2_lin : (μH * (ηHat : ℝ) / n) * ‖uPrev - uPrevStar‖ ^ 2 +
      2 * ((ηHat : ℝ) / n) * P.bregmanNegHComp gradU (π i) wPrev uPrev uStar -
      ((ηHat : ℝ) / n) * Lu * ‖uPrevStar - uStar‖ ^ 2 ≤
      2 * ((ηHat : ℝ) / n) * ⟪dg uPrev - dg uStar, uPrev - uPrevStar⟫ := by
    have hmul := mul_le_mul_of_nonneg_left
      (show μH / 2 * ‖uPrev - uPrevStar‖ ^ 2 + P.bregmanNegHComp gradU (π i) wPrev uPrev uStar -
          Lu / 2 * ‖uPrevStar - uStar‖ ^ 2 ≤ ⟪dg uPrev - dg uStar, uPrev - uPrevStar⟫ by
        rw [hthree]; linarith)
      (show 0 ≤ 2 * ((ηHat : ℝ) / n) by positivity)
    linarith [show 2 * ((ηHat : ℝ) / n) *
        (μH / 2 * ‖uPrev - uPrevStar‖ ^ 2 + P.bregmanNegHComp gradU (π i) wPrev uPrev uStar -
          Lu / 2 * ‖uPrevStar - uStar‖ ^ 2) =
        (μH * (ηHat : ℝ) / n) * ‖uPrev - uPrevStar‖ ^ 2 +
          2 * ((ηHat : ℝ) / n) * P.bregmanNegHComp gradU (π i) wPrev uPrev uStar -
          ((ηHat : ℝ) / n) * Lu * ‖uPrevStar - uStar‖ ^ 2 by ring]
  have hgrad_mul : ((ηHat : ℝ) / n) ^ 2 * ‖dg uPrev - dg uStar‖ ^ 2 ≤
      ((ηHat : ℝ) / n) ^ 2 * (2 * Lu * P.bregmanNegHComp gradU (π i) wPrev uPrev uStar) :=
    mul_le_mul_of_nonneg_left (by simpa only [dg] using hgrad_bd) (sq_nonneg _)
  have hstar_mul : ((ηHat : ℝ) / n) * Lu * ‖uPrevStar - uStar‖ ^ 2 ≤
      (2 * Lu * (ηHat : ℝ) ^ 3 / n) *
        ((Θu + 1) * ‖gradUAvg gradU wPrev uStar‖ ^ 2 + σu ^ 2) :=
    (mul_le_mul_of_nonneg_left hstar_bd (mul_nonneg hstep_nn hNC.Lu_nonneg)).trans_eq (by ring)
  have halg : 2 * ((ηHat : ℝ) / n) * P.bregmanNegHComp gradU (π i) wPrev uPrev uStar -
      ((ηHat : ℝ) / n) ^ 2 * (2 * Lu * P.bregmanNegHComp gradU (π i) wPrev uPrev uStar) =
      (2 * (ηHat : ℝ) / n) * (1 - Lu * (ηHat : ℝ) / n) *
        P.bregmanNegHComp gradU (π i) wPrev uPrev uStar := by field_simp [hn0]
  linarith

/-- **Lemma C.3 (`le:SGM2_key_bounds_for_ut2`), one-epoch shuffling bound
(`\eqref{eq:SGM2_key_est_for_ut2b}`, repaired with exact `gradUAvg`, $L_u\hat{\eta} \le n$,
and $\mu_H \le L_u$)**:
$$\|\widehat{u}_s - u_0^*(w)\|^2 \le
  \frac{1}{1 + 2\mu_h\hat{\eta}}\Bigl(1 - \frac{\mu_H\hat{\eta}}{n}\Bigr)^n
    \|\widehat{u}_{s-1} - u_0^*(w)\|^2
  + \frac{2 L_u \hat{\eta}^3}{n(1 + 2\mu_h\hat{\eta})}
    \Bigl(\sum_{j=0}^{n-1}\bigl(1 - \tfrac{\mu_H\hat{\eta}}{n}\bigr)^j\Bigr)
    \bigl[(\Theta_u + 1)\|\nabla_u\mathcal{H}(w, u_0^*(w))\|^2 + \sigma_u^2\bigr].$$ -/
theorem alg2LowerShufflingEpoch_dist_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    (hμLu : μH ≤ Lu) {ηHat : ℝ≥0} (hηHat : 0 < ηHat) (hstep : Lu * (ηHat : ℝ) ≤ n)
    (wPrev : Euc p) (π : Equiv.Perm (Fin n)) (uPrev : Euc q) :
    ‖P.alg2LowerShufflingEpoch gradU ηHat wPrev π uPrev - P.u0Star wPrev‖ ^ 2 ≤
      (1 / (1 + 2 * μh * (ηHat : ℝ))) * (1 - μH * (ηHat : ℝ) / n) ^ n *
          ‖uPrev - P.u0Star wPrev‖ ^ 2 +
        (2 * Lu * (ηHat : ℝ) ^ 3 / (n * (1 + 2 * μh * (ηHat : ℝ)))) *
          (∑ j : Fin n, (1 - μH * (ηHat : ℝ) / n) ^ (j : ℕ)) *
          ((Θu + 1) * ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 + σu ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set uStar : Euc q := P.u0Star wPrev
  set a : ℝ := 1 - μH * (ηHat : ℝ) / n
  set C : ℝ := (2 * Lu * (ηHat : ℝ) ^ 3 / n) *
    ((Θu + 1) * ‖gradUAvg gradU wPrev uStar‖ ^ 2 + σu ^ 2)
  have ha_nn : 0 ≤ a := by
    rw [show a = 1 - μH * (ηHat : ℝ) / n from rfl, sub_nonneg, div_le_one hn_pos]
    exact (mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hstep
  have h1_step : ∀ (k : ℕ) (hk : k ≤ n),
      ‖alg2LowerShufflingInner gradU ηHat wPrev π uPrev ⟨k, Nat.lt_succ_of_le hk⟩ -
          P.alg2LowerStarSeq gradU ηHat wPrev π k‖ ^ 2 ≤
        a ^ k * ‖uPrev - uStar‖ ^ 2 + C * ∑ j ∈ Finset.range k, a ^ j := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, alg2LowerShufflingInner_zero, alg2LowerStarSeq_zero]; simp [uStar]
    | succ k ih =>
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      let fk : Fin n := ⟨k, hk⟩
      have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = fk.succ := rfl
      have hcast : fk.castSucc = ⟨k, Nat.lt_succ_of_le hk_le⟩ := rfl
      have hinner := P.alg2LowerShufflingInner_sub_star_sq_le hA0 hNC ηHat wPrev π uPrev fk
      have hdrop : 0 ≤ (2 * (ηHat : ℝ) / n) * (1 - Lu * (ηHat : ℝ) / n) *
          P.bregmanNegHComp gradU (π fk) wPrev
            (alg2LowerShufflingInner gradU ηHat wPrev π uPrev fk.castSucc) uStar := by
        have hb0 : 0 ≤ 1 - Lu * (ηHat : ℝ) / n := by
          rw [sub_nonneg, div_le_one hn_pos]; exact hstep
        exact mul_nonneg (mul_nonneg (by positivity) hb0)
          (P.bregmanNegHComp_nonneg hA0 (π fk) wPrev _ uStar)
      have hstep_k : ‖alg2LowerShufflingInner gradU ηHat wPrev π uPrev fk.succ -
            P.alg2LowerStarSeq gradU ηHat wPrev π (k + 1)‖ ^ 2 ≤
          a * ‖alg2LowerShufflingInner gradU ηHat wPrev π uPrev fk.castSucc -
              P.alg2LowerStarSeq gradU ηHat wPrev π k‖ ^ 2 + C := by
        dsimp only [a, C, uStar]; linarith
      rw [hsucc]
      have hih := ih hk_le; rw [← hcast] at hih
      have hsum_range : ∑ j ∈ Finset.range (k + 1), a ^ j =
          1 + a * ∑ j ∈ Finset.range k, a ^ j := by
        rw [Finset.sum_range_succ']; simp only [pow_zero, pow_succ', ← Finset.mul_sum]; ring
      refine (hstep_k.trans (add_le_add (mul_le_mul_of_nonneg_left hih ha_nn) le_rfl)).trans_eq ?_
      rw [hsum_range, pow_succ']; ring
  have hn_bd := h1_step n le_rfl
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ a ^ j) n] at hn_bd
  have hprox_star : proximalOp P.h ηHat (P.alg2LowerStarSeq gradU ηHat wPrev π n) = uStar := by
    rw [P.alg2LowerStarSeq_n]; exact (P.u0Star_eq_proximalOp hA0 hNC hμh hpos hηHat wPrev).symm
  have hprox_contr := prox_contraction_of_strongConvexOn P.hh hμh0 hμh hηHat
    (alg2LowerShufflingInner gradU ηHat wPrev π uPrev ⟨n, Nat.lt_succ_self n⟩)
    (P.alg2LowerStarSeq gradU ηHat wPrev π n)
  rw [← P.alg2LowerShufflingEpoch_apply, hprox_star] at hprox_contr
  have hcomb := hprox_contr.trans (mul_le_mul_of_nonneg_left hn_bd (by positivity))
  have hrhs_eq : (1 / (1 + 2 * μh * (ηHat : ℝ))) *
      (a ^ n * ‖uPrev - uStar‖ ^ 2 + C * ∑ j : Fin n, a ^ (j : ℕ)) =
      (1 / (1 + 2 * μh * (ηHat : ℝ))) * a ^ n * ‖uPrev - uStar‖ ^ 2 +
        (2 * Lu * (ηHat : ℝ) ^ 3 / (n * (1 + 2 * μh * (ηHat : ℝ)))) *
          (∑ j : Fin n, a ^ (j : ℕ)) *
          ((Θu + 1) * ‖gradUAvg gradU wPrev uStar‖ ^ 2 + σu ^ 2) := by
    dsimp only [C]
    have hden_ne : 1 + 2 * μh * (ηHat : ℝ) ≠ 0 := by positivity
    field_simp [hn0, hden_ne]
  exact hcomb.trans_eq hrhs_eq

/-- **Lemma C.3 (`le:SGM2_key_bounds_for_ut2`), $S$-epoch shuffling bound
(`\eqref{eq:SGM2_key_est_for_ut2c}`, repaired with exact `gradUAvg`, $L_u\hat{\eta} \le n$,
and $\mu_H \le L_u$)**:
$$\|\widetilde{u}_t - u_0^*(w)\|^2 \le
  \frac{1}{(1 + 2\mu_h\hat{\eta})^S}\Bigl(1 - \frac{\mu_H\hat{\eta}}{n}\Bigr)^{n S}
    \|\widetilde{u}_{t-1} - u_0^*(w)\|^2
  + \frac{2 L_u}{n} C_S \hat{\eta}^3
    \bigl[(\Theta_u + 1)\|\nabla_u\mathcal{H}(w, u_0^*(w))\|^2 + \sigma_u^2\bigr].$$ -/
theorem alg2LowerShuffling_dist_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hμh0 : 0 ≤ μh) (hpos : 0 < μH + μh)
    (hμLu : μH ≤ Lu) {ηHat : ℝ≥0} (hηHat : 0 < ηHat) (hstep : Lu * (ηHat : ℝ) ≤ n)
    (wPrev : Euc p) {S : ℕ} (πs : Fin S → Equiv.Perm (Fin n)) (uPrev : Euc q) :
    ‖P.alg2LowerShuffling gradU ηHat wPrev πs uPrev - P.u0Star wPrev‖ ^ 2 ≤
      (1 / (1 + 2 * μh * (ηHat : ℝ))) ^ S * (1 - μH * (ηHat : ℝ) / n) ^ (n * S) *
          ‖uPrev - P.u0Star wPrev‖ ^ 2 +
        (2 * Lu / n) * alg2CS n μh μH ηHat S * (ηHat : ℝ) ^ 3 *
          ((Θu + 1) * ‖gradUAvg gradU wPrev (P.u0Star wPrev)‖ ^ 2 + σu ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set uStar : Euc q := P.u0Star wPrev
  set d : ℝ := 1 / (1 + 2 * μh * (ηHat : ℝ))
  set a : ℝ := 1 - μH * (ηHat : ℝ) / n
  set r : ℝ := d * a ^ n
  have ha_nn : 0 ≤ a := by
    rw [show a = 1 - μH * (ηHat : ℝ) / n from rfl, sub_nonneg, div_le_one hn_pos]
    exact (mul_le_mul_of_nonneg_right hμLu (NNReal.coe_nonneg ηHat)).trans hstep
  have hr_nn : 0 ≤ r := mul_nonneg (by dsimp only [d]; positivity) (pow_nonneg ha_nn n)
  set J : ℝ := ∑ j : Fin n, d * a ^ (j : ℕ)
  set G : ℝ := (Θu + 1) * ‖gradUAvg gradU wPrev uStar‖ ^ 2 + σu ^ 2
  induction S with
  | zero =>
    simp only [alg2LowerShuffling_zero, pow_zero, mul_zero, one_mul, alg2CS_apply,
      Fin.sum_univ_zero, zero_mul, add_zero, le_refl]
  | succ S ih =>
    rw [alg2LowerShuffling_succ]
    have hprev := P.alg2LowerShufflingEpoch_dist_sq_le hA0 hNC hμh hμh0 hpos hμLu hηHat hstep
      wPrev (πs (Fin.last S)) (P.alg2LowerShuffling gradU ηHat wPrev (fun j ↦ πs j.castSucc) uPrev)
    have hih := ih (fun j ↦ πs j.castSucc)
    have hJ_eq : (2 * Lu * (ηHat : ℝ) ^ 3 / (n * (1 + 2 * μh * (ηHat : ℝ)))) *
        (∑ j : Fin n, a ^ (j : ℕ)) * G = (2 * Lu / n) * J * (ηHat : ℝ) ^ 3 * G := by
      dsimp only [J, d]; rw [← Finset.mul_sum]
      have hden_ne : 1 + 2 * μh * (ηHat : ℝ) ≠ 0 := by positivity
      field_simp [hn0, hden_ne]
    have hcs_eq : ∀ K : ℕ, alg2CS n μh μH ηHat K = J * ∑ s : Fin K, r ^ (s : ℕ) := fun K ↦ by
      rw [alg2CS_apply]; congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [r, d, a]; rw [mul_pow, ← pow_mul]
    have hstep_r : ‖P.alg2LowerShufflingEpoch gradU ηHat wPrev (πs (Fin.last S))
          (P.alg2LowerShuffling gradU ηHat wPrev (fun j ↦ πs j.castSucc) uPrev) - uStar‖ ^ 2 ≤
        r * ‖P.alg2LowerShuffling gradU ηHat wPrev (fun j ↦ πs j.castSucc) uPrev - uStar‖ ^ 2 +
          (2 * Lu / n) * J * (ηHat : ℝ) ^ 3 * G := by
      dsimp only [r, d, a, G, uStar] at hJ_eq ⊢
      rw [← hJ_eq]; exact hprev.trans_eq (by ring)
    have hih_r : ‖P.alg2LowerShuffling gradU ηHat wPrev (fun j ↦ πs j.castSucc) uPrev -
          uStar‖ ^ 2 ≤
        r ^ S * ‖uPrev - uStar‖ ^ 2 +
          (2 * Lu / n) * (J * ∑ s : Fin S, r ^ (s : ℕ)) * (ηHat : ℝ) ^ 3 * G := by
      rw [← hcs_eq S]; simpa only [r, d, a, G, uStar, mul_pow, ← pow_mul, mul_assoc] using hih
    have hcomb := hstep_r.trans (add_le_add (mul_le_mul_of_nonneg_left hih_r hr_nn) le_rfl)
    have hsum_split : ∑ s : Fin (S + 1), r ^ (s : ℕ) = 1 + r * ∑ s : Fin S, r ^ (s : ℕ) := by
      rw [Fin.sum_univ_succ]; simp [pow_succ', ← Finset.mul_sum]
    have hpow_eq : r ^ (S + 1) = d ^ (S + 1) * a ^ (n * (S + 1)) := by
      dsimp only [r]; rw [mul_pow, ← pow_mul]
    calc ‖P.alg2LowerShufflingEpoch gradU ηHat wPrev (πs (Fin.last S))
            (P.alg2LowerShuffling gradU ηHat wPrev (fun j ↦ πs j.castSucc) uPrev) - uStar‖ ^ 2
        ≤ r * (r ^ S * ‖uPrev - uStar‖ ^ 2 +
              (2 * Lu / n) * (J * ∑ s : Fin S, r ^ (s : ℕ)) * (ηHat : ℝ) ^ 3 * G) +
            (2 * Lu / n) * J * (ηHat : ℝ) ^ 3 * G := hcomb
      _ = r ^ (S + 1) * ‖uPrev - uStar‖ ^ 2 +
            (2 * Lu / n) * (J * (1 + r * ∑ s : Fin S, r ^ (s : ℕ))) * (ηHat : ℝ) ^ 3 * G := by
          rw [pow_succ']; ring
      _ = d ^ (S + 1) * a ^ (n * (S + 1)) * ‖uPrev - uStar‖ ^ 2 +
            (2 * Lu / n) * alg2CS n μh μH ηHat (S + 1) * (ηHat : ℝ) ^ 3 * G := by
          rw [hpow_eq, ← hsum_split, ← hcs_eq (S + 1)]

/-! ### Supplementary Document C.1: Upper-level drift, gradient error, and descent -/

/-- **Lemma C.4 (`le:SGM2_key_bounds_for_wt_2`, `\eqref{eq:SGM2_key_bounds_for_wt_2}`)**:
Under $3 L_w^2 \eta^2 \le 1$, the upper-level inner drift satisfies
$$\Delta_t \le 2(3\Theta_w + 1)\eta^2 \|\nabla\Phi_0(\widetilde{w}_{t-1})\|^2 +
  6\eta^2 \sigma_w^2 + 4 L_u^2 \eta^2 \|\widetilde{u}_t - u_0^*(\widetilde{w}_{t-1})\|^2.$$ -/
theorem alg2UpperDrift_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    {η : ℝ≥0} (hstep : 3 * Lw ^ 2 * (η : ℝ) ^ 2 ≤ 1)
    (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wPrev : Euc p) :
    alg2UpperDrift gradW η uNext πHat wPrev ≤
      2 * (3 * Θw + 1) * (η : ℝ) ^ 2 * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
        6 * (η : ℝ) ^ 2 * σw ^ 2 +
        4 * Lu ^ 2 * (η : ℝ) ^ 2 * ‖uNext - P.u0Star wPrev‖ ^ 2 := by
  set wInner := alg2UpperShufflingInner gradW η uNext πHat wPrev
  set uStar : Euc q := P.u0Star wPrev
  set Δ : ℝ := alg2UpperDrift gradW η uNext πHat wPrev
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]; rw [alg2UpperDrift_apply]
    exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hpoint : ∀ i : Fin n,
      ‖wInner i.castSucc - wPrev‖ ^ 2 ≤
        (6 * (i : ℝ) ^ 2 * Lu ^ 2 * (η : ℝ) ^ 2 / n ^ 2) * ‖uNext - uStar‖ ^ 2 +
          ((3 * (i : ℝ) * (η : ℝ) ^ 2 / n ^ 2) * (2 * n * Θw + i)) *
            ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
          (6 * (i : ℝ) * (η : ℝ) ^ 2 / n) * σw ^ 2 +
          (3 * (i : ℝ) * Lw ^ 2 * (η : ℝ) ^ 2 / n) * Δ := by
    intro i
    have hin : (i : ℕ) ≤ n := Nat.le_of_lt i.isLt
    have hsub := alg2UpperShufflingInner_eq_sub_sum gradW η uNext πHat wPrev (i : ℕ) hin
    have hcast : (⟨(i : ℕ), Nat.lt_succ_of_le hin⟩ : Fin (n + 1)) = i.castSucc := rfl
    rw [hcast] at hsub
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)
    have hs_card : s.card = (i : ℕ) := prefixFinset_card hin
    have hs_sum : (∑ j : Fin n, if (j : ℕ) < (i : ℕ) then
          gradW (πHat j) (wInner j.castSucc) uNext else 0) =
        ∑ j ∈ s, gradW (πHat j) (wInner j.castSucc) uNext := (Finset.sum_filter _ _).symm
    have hw_diff : wInner i.castSucc - wPrev =
        (-((η : ℝ) / n)) • ∑ j ∈ s, gradW (πHat j) (wInner j.castSucc) uNext := by
      dsimp only [wInner] at hs_sum ⊢
      rw [hsub, ← hs_sum, sub_sub_cancel_left, ← neg_smul]
    rw [hw_diff, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (div_nonneg (NNReal.coe_nonneg η) hn_pos.le), mul_pow]
    have hdecomp : ∑ j ∈ s, gradW (πHat j) (wInner j.castSucc) uNext =
        (∑ j ∈ s, (gradW (πHat j) wPrev uNext - P.gradPhi0 gradW wPrev)) +
          ((i : ℝ) • P.gradPhi0 gradW wPrev +
            ∑ j ∈ s, (gradW (πHat j) (wInner j.castSucc) uNext - gradW (πHat j) wPrev uNext)) := by
      calc ∑ j ∈ s, gradW (πHat j) (wInner j.castSucc) uNext
          = ∑ j ∈ s, ((gradW (πHat j) wPrev uNext - P.gradPhi0 gradW wPrev) +
              (P.gradPhi0 gradW wPrev +
                (gradW (πHat j) (wInner j.castSucc) uNext - gradW (πHat j) wPrev uNext))) :=
            Finset.sum_congr rfl fun j _ ↦ by abel
        _ = _ := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, hs_card, Nat.cast_smul_eq_nsmul]
    have ha_le : ‖∑ j ∈ s, (gradW (πHat j) wPrev uNext - gradW (πHat j) wPrev uStar)‖ ^ 2 ≤
        (i : ℝ) ^ 2 * Lu ^ 2 * ‖uNext - uStar‖ ^ 2 := by
      have hcs := norm_sum_sq_le_card_mul_sum_sq s
        (fun j : Fin n ↦ gradW (πHat j) wPrev uNext - gradW (πHat j) wPrev uStar)
      rw [hs_card] at hcs
      have hsum_u : ∑ j ∈ s, ‖gradW (πHat j) wPrev uNext - gradW (πHat j) wPrev uStar‖ ^ 2 ≤
          (i : ℝ) * (Lu ^ 2 * ‖uNext - uStar‖ ^ 2) := by
        calc ∑ j ∈ s, ‖gradW (πHat j) wPrev uNext - gradW (πHat j) wPrev uStar‖ ^ 2
            ≤ ∑ _j ∈ s, (Lu * ‖uNext - uStar‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hNC.gradW_lipschitz_u (πHat j) wPrev uNext uStar) 2
          _ = (i : ℝ) * (Lu ^ 2 * ‖uNext - uStar‖ ^ 2) := by
              rw [Finset.sum_const, hs_card, nsmul_eq_mul]; ring
      exact hcs.trans ((mul_le_mul_of_nonneg_left hsum_u (Nat.cast_nonneg _)).trans_eq (by ring))
    have hb_le : ‖∑ j ∈ s, (gradW (πHat j) wPrev uStar - P.gradPhi0 gradW wPrev)‖ ^ 2 ≤
        (i : ℝ) * n * (Θw * ‖P.gradPhi0 gradW wPrev‖ ^ 2 + σw ^ 2) := by
      have hcs := norm_sum_sq_le_card_mul_sum_sq s
        (fun j : Fin n ↦ gradW (πHat j) wPrev uStar - P.gradPhi0 gradW wPrev)
      rw [hs_card] at hcs
      have hsum_all : ∑ j ∈ s, ‖gradW (πHat j) wPrev uStar - P.gradPhi0 gradW wPrev‖ ^ 2 ≤
          ∑ k : Fin n, ‖gradW k wPrev uStar - gradWAvg gradW wPrev uStar‖ ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _).trans_eq
          (Equiv.sum_comp πHat fun k ↦ ‖gradW k wPrev uStar - gradWAvg gradW wPrev uStar‖ ^ 2)
      have hvar : ∑ k : Fin n, ‖gradW k wPrev uStar - gradWAvg gradW wPrev uStar‖ ^ 2 ≤
          (n : ℝ) * (Θw * ‖P.gradPhi0 gradW wPrev‖ ^ 2 + σw ^ 2) := by
        have hv := mul_le_mul_of_nonneg_left (hNC.variance_w wPrev uStar) hn_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hn0, one_mul] at hv
      exact hcs.trans ((mul_le_mul_of_nonneg_left (hsum_all.trans hvar)
        (Nat.cast_nonneg _)).trans_eq (by ring))
    have ht1 : ‖∑ j ∈ s, (gradW (πHat j) wPrev uNext - P.gradPhi0 gradW wPrev)‖ ^ 2 ≤
        2 * (i : ℝ) ^ 2 * Lu ^ 2 * ‖uNext - uStar‖ ^ 2 +
          2 * (i : ℝ) * n * (Θw * ‖P.gradPhi0 gradW wPrev‖ ^ 2 + σw ^ 2) := by
      have hsplit : ∑ j ∈ s, (gradW (πHat j) wPrev uNext - P.gradPhi0 gradW wPrev) =
          (∑ j ∈ s, (gradW (πHat j) wPrev uNext - gradW (πHat j) wPrev uStar)) +
            ∑ j ∈ s, (gradW (πHat j) wPrev uStar - P.gradPhi0 gradW wPrev) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by abel
      rw [hsplit]; exact (norm_add_sq_le_two_mul _ _).trans (by linarith [ha_le, hb_le])
    have ht2 : ‖(i : ℝ) • P.gradPhi0 gradW wPrev‖ ^ 2 =
        (i : ℝ) ^ 2 * ‖P.gradPhi0 gradW wPrev‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow]
    have ht3 : ‖∑ j ∈ s, (gradW (πHat j) (wInner j.castSucc) uNext -
          gradW (πHat j) wPrev uNext)‖ ^ 2 ≤ (i : ℝ) * n * Lw ^ 2 * Δ := by
      have hcs := norm_sum_sq_le_card_mul_sum_sq s
        (fun j : Fin n ↦ gradW (πHat j) (wInner j.castSucc) uNext - gradW (πHat j) wPrev uNext)
      rw [hs_card] at hcs
      have hsum_w : ∑ j ∈ s, ‖gradW (πHat j) (wInner j.castSucc) uNext -
            gradW (πHat j) wPrev uNext‖ ^ 2 ≤ (n : ℝ) * Lw ^ 2 * Δ := by
        calc ∑ j ∈ s, ‖gradW (πHat j) (wInner j.castSucc) uNext -
                gradW (πHat j) wPrev uNext‖ ^ 2
            ≤ ∑ j ∈ s, (Lw * ‖wInner j.castSucc - wPrev‖) ^ 2 := Finset.sum_le_sum fun j _ ↦
              pow_le_pow_left₀ (norm_nonneg _)
                (hNC.gradW_lipschitz_w (πHat j) (wInner j.castSucc) wPrev uNext) 2
          _ ≤ ∑ j : Fin n, (Lw * ‖wInner j.castSucc - wPrev‖) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ sq_nonneg _
          _ = Lw ^ 2 * ∑ j : Fin n, ‖wInner j.castSucc - wPrev‖ ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
          _ = (n : ℝ) * Lw ^ 2 * Δ := by
              dsimp only [Δ, wInner]; rw [alg2UpperDrift_apply]; field_simp [hn0]
      exact hcs.trans ((mul_le_mul_of_nonneg_left hsum_w (Nat.cast_nonneg _)).trans_eq (by ring))
    have htri3 : ‖∑ j ∈ s, gradW (πHat j) (wInner j.castSucc) uNext‖ ^ 2 ≤
        6 * (i : ℝ) ^ 2 * Lu ^ 2 * ‖uNext - uStar‖ ^ 2 +
          (3 * (i : ℝ) * (2 * n * Θw + i)) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
          6 * (i : ℝ) * n * σw ^ 2 + 3 * (i : ℝ) * n * Lw ^ 2 * Δ := by
      rw [hdecomp]; exact (norm_add3_sq_le_three_mul _ _ _).trans (by linarith [ht1, ht2, ht3])
    have hmul := mul_le_mul_of_nonneg_left htri3 (sq_nonneg ((η : ℝ) / n))
    have halg : ((η : ℝ) / n) ^ 2 *
        (6 * (i : ℝ) ^ 2 * Lu ^ 2 * ‖uNext - uStar‖ ^ 2 +
          (3 * (i : ℝ) * (2 * n * Θw + i)) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
          6 * (i : ℝ) * n * σw ^ 2 + 3 * (i : ℝ) * n * Lw ^ 2 * Δ) =
        (6 * (i : ℝ) ^ 2 * Lu ^ 2 * (η : ℝ) ^ 2 / n ^ 2) * ‖uNext - uStar‖ ^ 2 +
          ((3 * (i : ℝ) * (η : ℝ) ^ 2 / n ^ 2) * (2 * n * Θw + i)) *
            ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
          (6 * (i : ℝ) * (η : ℝ) ^ 2 / n) * σw ^ 2 +
          (3 * (i : ℝ) * Lw ^ 2 * (η : ℝ) ^ 2 / n) * Δ := by field_simp [hn0]
    exact hmul.trans_eq halg
  have hsum_pts := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpoint i
  have hsum_i := sum_fin_val_le_half_sq n
  have hsum_i2 := sum_fin_val_sq_le_third_cube n
  have hsum_rw : ∑ i : Fin n,
        ((6 * (i : ℝ) ^ 2 * Lu ^ 2 * (η : ℝ) ^ 2 / n ^ 2) * ‖uNext - uStar‖ ^ 2 +
          ((3 * (i : ℝ) * (η : ℝ) ^ 2 / n ^ 2) * (2 * n * Θw + i)) *
            ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
          (6 * (i : ℝ) * (η : ℝ) ^ 2 / n) * σw ^ 2 +
          (3 * (i : ℝ) * Lw ^ 2 * (η : ℝ) ^ 2 / n) * Δ) =
      (6 * (∑ i : Fin n, (i : ℝ) ^ 2) * Lu ^ 2 * (η : ℝ) ^ 2 / n ^ 2) * ‖uNext - uStar‖ ^ 2 +
        ((6 * n * Θw * (∑ i : Fin n, (i : ℝ)) + 3 * (∑ i : Fin n, (i : ℝ) ^ 2)) *
            (η : ℝ) ^ 2 / n ^ 2) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
        (6 * (∑ i : Fin n, (i : ℝ)) * (η : ℝ) ^ 2 / n) * σw ^ 2 +
        (3 * (∑ i : Fin n, (i : ℝ)) * Lw ^ 2 * (η : ℝ) ^ 2 / n) * Δ := by
    have hdist : ∑ x : Fin n, 3 * (x : ℝ) * (η : ℝ) ^ 2 / n ^ 2 * (2 * n * Θw + x) =
        (6 * n * Θw * ∑ x : Fin n, (x : ℝ) + 3 * ∑ x : Fin n, (x : ℝ) ^ 2) *
          (η : ℝ) ^ 2 / n ^ 2 := by
      have hterm : ∀ x : Fin n, 3 * (x : ℝ) * (η : ℝ) ^ 2 / n ^ 2 * (2 * n * Θw + x) =
          (6 * n * Θw * (η : ℝ) ^ 2 / n ^ 2) * (x : ℝ) +
            (3 * (η : ℝ) ^ 2 / n ^ 2) * (x : ℝ) ^ 2 := fun x ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hdist]
  rw [hsum_rw] at hsum_pts
  have havg_bd : Δ ≤ (2 * Lu ^ 2 * (η : ℝ) ^ 2) * ‖uNext - uStar‖ ^ 2 +
      ((3 * Θw + 1) * (η : ℝ) ^ 2) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
      (3 * (η : ℝ) ^ 2) * σw ^ 2 + (3 / 2 * Lw ^ 2 * (η : ℝ) ^ 2) * Δ := by
    have hΔ_def : Δ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖wInner i.castSucc - wPrev‖ ^ 2 := by
      dsimp only [Δ, wInner]; rw [alg2UpperDrift_apply]
    have h1 : Δ ≤
        (n : ℝ)⁻¹ *
          ((6 * ((n : ℝ) ^ 3 / 3) * Lu ^ 2 * (η : ℝ) ^ 2 / n ^ 2) * ‖uNext - uStar‖ ^ 2 +
            ((6 * n * Θw * ((n : ℝ) ^ 2 / 2) + 3 * ((n : ℝ) ^ 3 / 3)) *
                (η : ℝ) ^ 2 / n ^ 2) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
            (6 * ((n : ℝ) ^ 2 / 2) * (η : ℝ) ^ 2 / n) * σw ^ 2 +
            (3 * ((n : ℝ) ^ 2 / 2) * Lw ^ 2 * (η : ℝ) ^ 2 / n) * Δ) := by
      conv_lhs => rw [hΔ_def]
      refine mul_le_mul_of_nonneg_left (hsum_pts.trans ?_) (inv_nonneg.mpr hn_pos.le)
      have hΘ : 0 ≤ Θw := hNC.thetaW_nonneg; gcongr
    have hrhs_eq : (n : ℝ)⁻¹ *
          ((6 * ((n : ℝ) ^ 3 / 3) * Lu ^ 2 * (η : ℝ) ^ 2 / n ^ 2) * ‖uNext - uStar‖ ^ 2 +
            ((6 * n * Θw * ((n : ℝ) ^ 2 / 2) + 3 * ((n : ℝ) ^ 3 / 3)) *
                (η : ℝ) ^ 2 / n ^ 2) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
            (6 * ((n : ℝ) ^ 2 / 2) * (η : ℝ) ^ 2 / n) * σw ^ 2 +
            (3 * ((n : ℝ) ^ 2 / 2) * Lw ^ 2 * (η : ℝ) ^ 2 / n) * Δ) =
        (2 * Lu ^ 2 * (η : ℝ) ^ 2) * ‖uNext - uStar‖ ^ 2 +
          ((3 * Θw + 1) * (η : ℝ) ^ 2) * ‖P.gradPhi0 gradW wPrev‖ ^ 2 +
          (3 * (η : ℝ) ^ 2) * σw ^ 2 + (3 / 2 * Lw ^ 2 * (η : ℝ) ^ 2) * Δ := by
      field_simp [hn0]; ring
    exact h1.trans_eq hrhs_eq
  have hhalf : (3 / 2 * Lw ^ 2 * (η : ℝ) ^ 2) * Δ ≤ (1 / 2 : ℝ) * Δ :=
    mul_le_mul_of_nonneg_right (by linarith) hΔ_nn
  linarith

/-- **Lemma C.4 (`le:SGM2_key_bounds_for_wt_2`)**, `\eqref{eq:SGM2_key_bounds_for_gt_2}` line 1:
$\|g_t - \nabla_w \mathcal{H}(\widetilde{w}_{t-1}, \widetilde{u}_t)\|^2 \le L_w^2 \Delta_t$. -/
theorem alg2GradWEst_sub_gradWAvg_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (η : ℝ≥0) (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wPrev : Euc p) :
    ‖alg2GradWEst gradW η uNext πHat wPrev - gradWAvg gradW wPrev uNext‖ ^ 2 ≤
      Lw ^ 2 * alg2UpperDrift gradW η uNext πHat wPrev := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set wInner := alg2UpperShufflingInner gradW η uNext πHat wPrev
  have havg_perm : gradWAvg gradW wPrev uNext =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, gradW (πHat i) wPrev uNext := by
    rw [gradWAvg_apply]; congr 1; exact (Equiv.sum_comp πHat fun k ↦ gradW k wPrev uNext).symm
  have hdiff : alg2GradWEst gradW η uNext πHat wPrev - gradWAvg gradW wPrev uNext =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (gradW (πHat i) (wInner i.castSucc) uNext - gradW (πHat i) wPrev uNext) := by
    rw [alg2GradWEst_apply, havg_perm, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  have hcs := norm_sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ gradW (πHat i) (wInner i.castSucc) uNext - gradW (πHat i) wPrev uNext)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_lip : ∑ i : Fin n, ‖gradW (πHat i) (wInner i.castSucc) uNext -
        gradW (πHat i) wPrev uNext‖ ^ 2 ≤
      Lw ^ 2 * ∑ i : Fin n, ‖wInner i.castSucc - wPrev‖ ^ 2 := by
    calc ∑ i : Fin n, ‖gradW (πHat i) (wInner i.castSucc) uNext -
            gradW (πHat i) wPrev uNext‖ ^ 2
        ≤ ∑ i : Fin n, (Lw * ‖wInner i.castSucc - wPrev‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (hNC.gradW_lipschitz_w (πHat i) (wInner i.castSucc) wPrev uNext) 2
      _ = Lw ^ 2 * ∑ i : Fin n, ‖wInner i.castSucc - wPrev‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
  have hcomb := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hsum_lip hn_pos.le)) (sq_nonneg (n : ℝ)⁻¹)
  exact hcomb.trans_eq (by rw [alg2UpperDrift_apply]; dsimp only [wInner]; field_simp [hn0])

/-- **Lemma C.4 (`le:SGM2_key_bounds_for_wt_2`)**, `\eqref{eq:SGM2_key_bounds_for_gt_2}` line 2:
$\|\nabla_w \mathcal{H}(\widetilde{w}_{t-1}, \widetilde{u}_t) -
\nabla\Phi_0(\widetilde{w}_{t-1})\|^2 \le L_u^2 \|\widetilde{u}_t - u_0^*(\widetilde{w}_{t-1})\|^2$.
-/
theorem gradWAvg_sub_gradPhi0_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (wPrev : Euc p) (uNext : Euc q) :
    ‖gradWAvg gradW wPrev uNext - P.gradPhi0 gradW wPrev‖ ^ 2 ≤
      Lu ^ 2 * ‖uNext - P.u0Star wPrev‖ ^ 2 := by
  change ‖gradWAvg gradW wPrev uNext - gradWAvg gradW wPrev (P.u0Star wPrev)‖ ^ 2 ≤ _
  have h := hNC.gradWAvg_lipschitz_joint wPrev wPrev uNext (P.u0Star wPrev)
  simpa only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] using h

/-- **Lemma C.4 (`le:SGM2_key_bounds_for_wt_2`)**, `\eqref{eq:SGM2_key_bounds_for_gt_2}` line 3:
$\|g_t - \nabla\Phi_0(\widetilde{w}_{t-1})\|^2 \le
L_w^2 \Delta_t + L_u^2 \|\widetilde{u}_t - u_0^*(\widetilde{w}_{t-1})\|^2$. -/
theorem alg2GradWEst_sub_gradPhi0_sq_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu : ℝ}
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (η : ℝ≥0) (uNext : Euc q) (πHat : Equiv.Perm (Fin n)) (wPrev : Euc p) :
    ‖alg2GradWEst gradW η uNext πHat wPrev - P.gradPhi0 gradW wPrev‖ ^ 2 ≤
      Lw ^ 2 * alg2UpperDrift gradW η uNext πHat wPrev +
        Lu ^ 2 * ‖uNext - P.u0Star wPrev‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr P.hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  set wInner := alg2UpperShufflingInner gradW η uNext πHat wPrev
  set uStar := P.u0Star wPrev
  have hgrad : P.gradPhi0 gradW wPrev = gradWAvg gradW wPrev uStar := by rfl
  have havg_perm : P.gradPhi0 gradW wPrev =
      ((n : ℝ)⁻¹) • ∑ i : Fin n, gradW (πHat i) wPrev uStar := by
    rw [hgrad, gradWAvg_apply]; congr 1
    exact (Equiv.sum_comp πHat fun k ↦ gradW k wPrev uStar).symm
  have hdiff : alg2GradWEst gradW η uNext πHat wPrev - P.gradPhi0 gradW wPrev =
      ((n : ℝ)⁻¹) • ∑ i : Fin n,
        (gradW (πHat i) (wInner i.castSucc) uNext - gradW (πHat i) wPrev uStar) := by
    rw [alg2GradWEst_apply, havg_perm, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), mul_pow]
  have hcs := norm_sum_sq_le_card_mul_sum_sq (Finset.univ : Finset (Fin n))
    (fun i : Fin n ↦ gradW (πHat i) (wInner i.castSucc) uNext - gradW (πHat i) wPrev uStar)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_lip : ∑ i : Fin n, ‖gradW (πHat i) (wInner i.castSucc) uNext -
        gradW (πHat i) wPrev uStar‖ ^ 2 ≤
      Lw ^ 2 * ∑ i : Fin n, ‖wInner i.castSucc - wPrev‖ ^ 2 +
        (n : ℝ) * Lu ^ 2 * ‖uNext - uStar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖gradW (πHat i) (wInner i.castSucc) uNext -
            gradW (πHat i) wPrev uStar‖ ^ 2
        ≤ ∑ i : Fin n,
            (Lw ^ 2 * ‖wInner i.castSucc - wPrev‖ ^ 2 + Lu ^ 2 * ‖uNext - uStar‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            hNC.gradW_lipschitz_joint (πHat i) (wInner i.castSucc) wPrev uNext uStar
      _ = Lw ^ 2 * ∑ i : Fin n, ‖wInner i.castSucc - wPrev‖ ^ 2 +
            (n : ℝ) * Lu ^ 2 * ‖uNext - uStar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hcomb := mul_le_mul_of_nonneg_left
    (hcs.trans (mul_le_mul_of_nonneg_left hsum_lip hn_pos.le)) (sq_nonneg (n : ℝ)⁻¹)
  exact hcomb.trans_eq (by
    rw [alg2UpperDrift_apply]; dsimp only [wInner, uStar]; field_simp [hn0])

/-- **Lemma C.5 (`le:SGM2_key_bounds_for_Phi_2`, `\eqref{eq:SGM2_key_bounds_for_Phi_2}`)**:
One-epoch proximal descent inequality for Algorithm 2 on $\Psi_0(w) := \Phi_0(w) + f(w)$:
$$\Psi_0(\widetilde{w}_t) \le \Psi_0(\widetilde{w}_{t-1}) -
  \frac{1 - L_{\Phi_0}\eta}{2\eta} \|\widetilde{w}_t - \widetilde{w}_{t-1}\|^2 -
  \frac{\eta(1 - 2 L_{\Phi_0}\eta)}{2} \|\mathcal{G}_\eta(\widetilde{w}_{t-1})\|^2 +
  \frac{\eta}{2} \|g_t - \nabla\Phi_0(\widetilde{w}_{t-1})\|^2.$$ -/
theorem alg2UpperShufflingEpoch_descent_le {gradW : Fin n → Euc p → Euc q → Euc p}
    {gradU : Fin n → Euc p → Euc q → Euc q} {μH Lw Lu Θw σw Θu σu μh : ℝ}
    (hA0 : P.AssumptionA0 gradW gradU)
    (hNC : AssumptionA3_NC P gradW gradU μH Lw Lu Θw σw Θu σu)
    (hμh : IsStronglyConvexWith μh P.h) (hpos : 0 < μH + μh)
    {η : ℝ≥0} (hη : 0 < η) (uNext : Euc q) (πHat : Equiv.Perm (Fin n))
    {wPrev : Euc p} (hwPrev : P.f wPrev ≠ ⊤) :
    let LPhi0 : ℝ := (1 + Lu / (μH + μh)) * Lw
    let wNext : Euc p := P.alg2UpperShufflingEpoch gradW η uNext πHat wPrev
    let gt : Euc p := alg2GradWEst gradW η uNext πHat wPrev
    P.f wNext ≠ ⊤ ∧
      P.Phi0Real wNext + (P.f wNext).toReal ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal -
          ((1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ))) * ‖wNext - wPrev‖ ^ 2 -
          ((η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ)) / 2) *
            ‖P.gradMapping (P.gradPhi0 gradW) η wPrev‖ ^ 2 +
          ((η : ℝ) / 2) * ‖gt - P.gradPhi0 gradW wPrev‖ ^ 2 := by
  intro LPhi0 wNext gt
  have hLip := P.Phi0Real_hasLipschitzGrad hA0 hNC hμh hpos
  set wn : Euc p := alg2UpperShufflingInner gradW η uNext πHat wPrev ⟨n, Nat.lt_succ_self n⟩
  set wHat : Euc p := proximalOp P.f η (wPrev - (η : ℝ) • P.gradPhi0 gradW wPrev)
  have hwNext_def : wNext = proximalOp P.f η wn :=
    P.alg2UpperShufflingEpoch_apply gradW η uNext πHat wPrev
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.mpr hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hsub_next := smul_sub_proximalOp_mem_subdifferential P.hf.isProperPotential
    P.hf.convex_epigraph P.hf.lowerSemicontinuous hη wn
  have hsub_hat := smul_sub_proximalOp_mem_subdifferential P.hf.isProperPotential
    P.hf.convex_epigraph P.hf.lowerSemicontinuous hη (wPrev - (η : ℝ) • P.gradPhi0 gradW wPrev)
  have hwNext_dom : P.f wNext ≠ ⊤ := by
    rw [hwNext_def]
    exact apply_proximalOp_ne_top P.hf.isProperPotential P.hf.convex_epigraph
      P.hf.lowerSemicontinuous hη wn
  have hwHat_dom : P.f wHat ≠ ⊤ :=
    apply_proximalOp_ne_top P.hf.isProperPotential P.hf.convex_epigraph
      P.hf.lowerSemicontinuous hη (wPrev - (η : ℝ) • P.gradPhi0 gradW wPrev)
  refine ⟨hwNext_dom, ?_⟩
  set gradPrev : Euc p := P.gradPhi0 gradW wPrev
  set gMap : Euc p := P.gradMapping (P.gradPhi0 gradW) η wPrev
  have hG_eq : wHat - wPrev = -((η : ℝ) • gMap) := by
    dsimp only [gMap, wHat]
    rw [gradMapping_apply, smul_sub, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hη_ne,
      one_smul, one_smul]; abel
  have hG_norm : ‖wHat - wPrev‖ ^ 2 = (η : ℝ) ^ 2 * ‖gMap‖ ^ 2 := by
    rw [hG_eq, norm_neg, norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow]
  have hconv_f1 : (P.f wHat).toReal - (P.f wPrev).toReal ≤
      ⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wHat - wPrev⟫ := by
    have hsubg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc p))
      hsub_hat hwPrev
    rw [innerₗ_apply_apply, real_inner_comm] at hsubg
    have hneg : ⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wHat - wPrev⟫ =
        -⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wPrev - wHat⟫ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hinner_f1 : ⟪((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat), wHat - wPrev⟫ =
      -⟪gradPrev, wHat - wPrev⟫ - (η : ℝ)⁻¹ * ‖wHat - wPrev‖ ^ 2 := by
    have hvec : ((η : ℝ)⁻¹) • (wPrev - (η : ℝ) • gradPrev - wHat) =
        -gradPrev - ((η : ℝ)⁻¹) • (wHat - wPrev) := by
      rw [smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]; module
    rw [hvec, inner_sub_left, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hPhi1 := hLip.apply_le_add_inner_add_div_norm_sq wPrev wHat
  have hPsi_hat : P.Phi0Real wHat + (P.f wHat).toReal ≤
      P.Phi0Real wPrev + (P.f wPrev).toReal -
        (2 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) * ‖wHat - wPrev‖ ^ 2 := by
    have hlin : P.Phi0Real wHat + (P.f wHat).toReal ≤
        P.Phi0Real wPrev + (P.f wPrev).toReal - ((η : ℝ)⁻¹ - LPhi0 / 2) * ‖wHat - wPrev‖ ^ 2 := by
      linarith [hconv_f1, hinner_f1]
    have heq : ((η : ℝ)⁻¹ - LPhi0 / 2) = (2 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) := by
      field_simp [hη_ne]
    rwa [heq] at hlin
  have hwn_eq : wn = wPrev - (η : ℝ) • gt :=
    alg2UpperShufflingInner_last_eq_sub_gradWEst gradW η uNext πHat wPrev
  have hconv_f2 : (P.f wNext).toReal - (P.f wHat).toReal ≤
      ⟪((η : ℝ)⁻¹) • (wn - wNext), wNext - wHat⟫ := by
    have hsubg := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ (Euc p))
      (hwNext_def ▸ hsub_next) hwHat_dom
    rw [innerₗ_apply_apply, real_inner_comm] at hsubg
    have hneg : ⟪((η : ℝ)⁻¹) • (wn - wNext), wNext - wHat⟫ =
        -⟪((η : ℝ)⁻¹) • (wn - wNext), wHat - wNext⟫ := by rw [← inner_neg_right, neg_sub]
    linarith
  have hinner_f2 : ⟪((η : ℝ)⁻¹) • (wn - wNext), wNext - wHat⟫ =
      -⟪gt, wNext - wHat⟫ + (1 / (2 * (η : ℝ))) *
        (‖wHat - wPrev‖ ^ 2 - ‖wNext - wPrev‖ ^ 2 - ‖wNext - wHat‖ ^ 2) := by
    have hvec : ((η : ℝ)⁻¹) • (wn - wNext) = -gt - ((η : ℝ)⁻¹) • (wNext - wPrev) := by
      rw [hwn_eq, smul_sub, smul_sub, smul_smul, inv_mul_cancel₀ hη_ne, one_smul]; module
    have hpar : -2 * ⟪wNext - wPrev, wNext - wHat⟫ =
        ‖wHat - wPrev‖ ^ 2 - ‖wNext - wPrev‖ ^ 2 - ‖wNext - wHat‖ ^ 2 := by
      have hsq : ‖wHat - wPrev‖ ^ 2 = ‖(wNext - wPrev) - (wNext - wHat)‖ ^ 2 := by
        congr 1; abel_nf
      rw [hsq, norm_sub_sq_real]; ring
    rw [hvec, inner_sub_left, inner_neg_left, real_inner_smul_left]
    have hpar2 : -((η : ℝ)⁻¹ * ⟪wNext - wPrev, wNext - wHat⟫) =
        (1 / (2 * (η : ℝ))) *
          (‖wHat - wPrev‖ ^ 2 - ‖wNext - wPrev‖ ^ 2 - ‖wNext - wHat‖ ^ 2) := by
      rw [← hpar]; field_simp [hη_ne]
    linarith [hpar2]
  have hPhi2a := hLip.apply_le_add_inner_add_div_norm_sq wPrev wNext
  have hPhi2b : P.Phi0Real wPrev ≤ P.Phi0Real wHat + ⟪gradPrev, wPrev - wHat⟫ +
      LPhi0 / 2 * ‖wHat - wPrev‖ ^ 2 := by
    have hneg_ub := hLip.neg.apply_le_add_inner_add_div_norm_sq wPrev wHat
    simp only [Pi.neg_apply, inner_neg_left] at hneg_ub
    have hneg_r : ⟪gradPrev, wHat - wPrev⟫ = -⟪gradPrev, wPrev - wHat⟫ := by
      rw [← inner_neg_right, neg_sub]
    change -P.Phi0Real wHat ≤ -P.Phi0Real wPrev + -⟪gradPrev, wHat - wPrev⟫ +
      LPhi0 / 2 * ‖wHat - wPrev‖ ^ 2 at hneg_ub
    linarith
  have hsum_Phi2 : P.Phi0Real wNext ≤ P.Phi0Real wHat + ⟪gradPrev, wNext - wHat⟫ +
      LPhi0 / 2 * (‖wNext - wPrev‖ ^ 2 + ‖wHat - wPrev‖ ^ 2) := by
    have hin : ⟪gradPrev, wNext - wPrev⟫ + ⟪gradPrev, wPrev - wHat⟫ =
        ⟪gradPrev, wNext - wHat⟫ := by rw [← inner_add_right]; congr 1; abel
    linarith
  have hyoung_gt : ⟪gradPrev - gt, wNext - wHat⟫ ≤
      ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 + (1 / (2 * (η : ℝ))) * ‖wNext - wHat‖ ^ 2 := by
    have hcs : ⟪gradPrev - gt, wNext - wHat⟫ ≤ ‖gradPrev - gt‖ * ‖wNext - wHat‖ :=
      real_inner_le_norm _ _
    have hdiv : ((η : ℝ) * ‖gradPrev - gt‖) * ‖wNext - wHat‖ ≤
        ((η : ℝ) ^ 2 * ‖gradPrev - gt‖ ^ 2 + ‖wNext - wHat‖ ^ 2) / 2 := by
      linarith [sq_nonneg ((η : ℝ) * ‖gradPrev - gt‖ - ‖wNext - wHat‖)]
    calc ⟪gradPrev - gt, wNext - wHat⟫
        ≤ ‖gradPrev - gt‖ * ‖wNext - wHat‖ := hcs
      _ = ((η : ℝ) * ‖gradPrev - gt‖ * ‖wNext - wHat‖) / (η : ℝ) := by field_simp [hη_ne]
      _ ≤ (((η : ℝ) ^ 2 * ‖gradPrev - gt‖ ^ 2 + ‖wNext - wHat‖ ^ 2) / 2) / (η : ℝ) :=
          div_le_div_of_nonneg_right hdiv hη_pos.le
      _ = ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 + (1 / (2 * (η : ℝ))) * ‖wNext - wHat‖ ^ 2 := by
          field_simp [hη_ne]
  have hin_diff : ⟪gradPrev, wNext - wHat⟫ - ⟪gt, wNext - wHat⟫ =
      ⟪gradPrev - gt, wNext - wHat⟫ := (inner_sub_left _ _ _).symm
  have hPsi_next : P.Phi0Real wNext + (P.f wNext).toReal ≤
      P.Phi0Real wHat + (P.f wHat).toReal + ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 -
        (1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) * ‖wNext - wPrev‖ ^ 2 +
        (1 + LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) * ‖wHat - wPrev‖ ^ 2 := by
    have heq1 : (1 / (2 * (η : ℝ)) - LPhi0 / 2) = (1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) := by
      field_simp [hη_ne]
    have heq2 : (1 / (2 * (η : ℝ)) + LPhi0 / 2) = (1 + LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) := by
      field_simp [hη_ne]
    have hstep1 : P.Phi0Real wNext + (P.f wNext).toReal ≤
        P.Phi0Real wHat + (P.f wHat).toReal + ⟪gradPrev - gt, wNext - wHat⟫ -
          (1 / (2 * (η : ℝ)) - LPhi0 / 2) * ‖wNext - wPrev‖ ^ 2 +
          (1 / (2 * (η : ℝ)) + LPhi0 / 2) * ‖wHat - wPrev‖ ^ 2 -
          (1 / (2 * (η : ℝ))) * ‖wNext - wHat‖ ^ 2 := by linarith [hsum_Phi2, hconv_f2, hinner_f2]
    rw [heq1, heq2] at hstep1; linarith [hstep1, hyoung_gt]
  have hg_symm : ‖gradPrev - gt‖ ^ 2 = ‖gt - gradPrev‖ ^ 2 := by rw [norm_sub_rev]
  have hg_coeff : ((2 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) -
        (1 + LPhi0 * (η : ℝ)) / (2 * (η : ℝ))) * ‖wHat - wPrev‖ ^ 2 =
      ((η : ℝ) * (1 - 2 * LPhi0 * (η : ℝ)) / 2) * ‖gMap‖ ^ 2 := by
    rw [hG_norm]; field_simp [hη_ne]; ring
  have hadd : P.Phi0Real wNext + (P.f wNext).toReal ≤
      P.Phi0Real wPrev + (P.f wPrev).toReal -
        (1 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) * ‖wNext - wPrev‖ ^ 2 -
        ((2 - LPhi0 * (η : ℝ)) / (2 * (η : ℝ)) -
          (1 + LPhi0 * (η : ℝ)) / (2 * (η : ℝ))) * ‖wHat - wPrev‖ ^ 2 +
        ((η : ℝ) / 2) * ‖gradPrev - gt‖ ^ 2 := by linarith [hPsi_hat, hPsi_next]
  rwa [hg_coeff, hg_symm] at hadd

end MinimaxProblem

end Papers.arxiv_2410_22297
