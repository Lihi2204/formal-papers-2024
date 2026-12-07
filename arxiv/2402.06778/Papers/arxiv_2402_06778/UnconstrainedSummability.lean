module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ola Shorinwa, Mac Schwager, "Distributed
   Quasi-Newton Method for Multi-Agent Optimization", arXiv:2402.06778,
   https://arxiv.org/abs/2402.06778. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06778.UnconstrainedCumBounds

/-!
# Cumulative `ℓ₂` Gradient and Disagreement Summability for Unconstrained DQN

Proves `mean_grad_sq_summable_of_dqn` via coupled `(X, V)` linear cumulative bounds and
quadratic descent telescoping for `arXiv:2402.06778v2` (Lemma 1).
-/

namespace Papers.arxiv_2402_06778

open Filter Topology
open scoped InnerProductSpace Matrix

public section

section DescentAndSummability

private lemma quad_step_descent {αmax μ rα γ Lmax Nsqrt cV cX_tot s_coeff C_stab eV eX
    obj0 objStar obj G V X S a_q B_lin C_const : ℝ}
    (hα_nn : 0 ≤ αmax) (hα_le1 : αmax ≤ 1) (hγ : 0 ≤ γ) (hLmax : 0 ≤ Lmax)
    (hN_pos : 0 < Nsqrt) (hN_inv : Nsqrt⁻¹ ≤ 1)
    (hcV_nn : 0 ≤ cV) (hcX_tot_nn : 0 ≤ cX_tot) (heV_nn : 0 ≤ eV) (heX_nn : 0 ≤ eX)
    (hG_nn : 0 ≤ G) (hV_nn : 0 ≤ V) (hX_nn : 0 ≤ X) (hS_nn : 0 ≤ S)
    (hs_coeff : s_coeff = γ * (cV + 1))
    (hC_stab : C_stab = γ * cV + (Lmax / 2) * s_coeff ^ 2 + Lmax * cX_tot * s_coeff)
    (ha_q : a_q = -(αmax * μ / rα) + αmax ^ 2 * C_stab)
    (hB_lin : B_lin = αmax * (γ * eV) + Lmax * cX_tot * (αmax * γ * eV) +
      Lmax * eX * (αmax * s_coeff) + Lmax * (αmax ^ 2 * γ * eV * s_coeff))
    (hC_const : C_const = (obj0 - objStar) + (Lmax / 2) * (αmax * γ * eV) ^ 2 +
      Lmax * eX * (αmax * γ * eV))
    (hV_bd : V ≤ αmax * cV * G + eV) (hX_bd : X ≤ αmax * cX_tot * G + eX)
    (hS_bd : S ≤ (αmax * γ / Nsqrt) * (V + Nsqrt * G))
    (h_step_sum : obj ≤ obj0 - (αmax * μ / rα) * G ^ 2 +
      (αmax * γ / Nsqrt) * (G * V) + (Lmax / Nsqrt) * (X * S) + (Lmax / 2) * S ^ 2) :
    obj - objStar ≤ a_q * G ^ 2 + B_lin * G + C_const := by
  have hS_bd_G : S ≤ αmax * s_coeff * G + αmax * γ * eV := by
    have hαcV : αmax * cV * G ≤ cV * G :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_le1 hcV_nn) hG_nn).trans_eq
        (by ring)
    have hv1 : V ≤ cV * G + eV := hV_bd.trans (add_le_add hαcV le_rfl)
    have h_nn : 0 ≤ αmax * γ * V := mul_nonneg (mul_nonneg hα_nn hγ) hV_nn
    have h1 : (αmax * γ / Nsqrt) * V ≤ αmax * γ * (cV * G + eV) :=
      calc (αmax * γ / Nsqrt) * V = Nsqrt⁻¹ * (αmax * γ * V) := by ring
        _ ≤ 1 * (αmax * γ * V) := mul_le_mul_of_nonneg_right hN_inv h_nn
        _ ≤ αmax * γ * (cV * G + eV) :=
            (one_mul (αmax * γ * V)).symm ▸ mul_le_mul_of_nonneg_left hv1 (mul_nonneg hα_nn hγ)
    have h2 : (αmax * γ / Nsqrt) * (Nsqrt * G) = αmax * γ * G := by field_simp [hN_pos.ne']
    calc S ≤ (αmax * γ / Nsqrt) * (V + Nsqrt * G) := hS_bd
      _ = (αmax * γ / Nsqrt) * V + (αmax * γ / Nsqrt) * (Nsqrt * G) := by ring
      _ ≤ αmax * γ * (cV * G + eV) + αmax * γ * G := add_le_add h1 (le_of_eq h2)
      _ = αmax * s_coeff * G + αmax * γ * eV := by rw [hs_coeff]; ring
  have h_t1 : (αmax * γ / Nsqrt) * (G * V) ≤
      αmax ^ 2 * (γ * cV) * G ^ 2 + αmax * (γ * eV) * G := by
    have h_nn : 0 ≤ αmax * γ * (G * V) :=
      mul_nonneg (mul_nonneg hα_nn hγ) (mul_nonneg hG_nn hV_nn)
    have h1 : (αmax * γ / Nsqrt) * (G * V) ≤ αmax * γ * (G * V) :=
      calc (αmax * γ / Nsqrt) * (G * V) = Nsqrt⁻¹ * (αmax * γ * (G * V)) := by ring
        _ ≤ 1 * (αmax * γ * (G * V)) := mul_le_mul_of_nonneg_right hN_inv h_nn
        _ = αmax * γ * (G * V) := one_mul _
    have h2 : αmax * γ * (G * V) ≤ αmax * γ * (G * (αmax * cV * G + eV)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV_bd hG_nn) (mul_nonneg hα_nn hγ)
    exact (h1.trans h2).trans_eq (by ring)
  have h_t2 : (Lmax / Nsqrt) * (X * S) ≤ αmax ^ 2 * (Lmax * cX_tot * s_coeff) * G ^ 2 +
      (Lmax * cX_tot * (αmax * γ * eV) + Lmax * eX * (αmax * s_coeff)) * G +
      Lmax * eX * (αmax * γ * eV) := by
    have hxs := mul_le_mul hX_bd hS_bd_G hS_nn
      (add_nonneg (mul_nonneg (mul_nonneg hα_nn hcX_tot_nn) hG_nn) heX_nn)
    have h1 : (Lmax / Nsqrt) * (X * S) ≤ Lmax * (X * S) :=
      calc (Lmax / Nsqrt) * (X * S) = Nsqrt⁻¹ * (Lmax * (X * S)) := by ring
        _ ≤ 1 * (Lmax * (X * S)) :=
            mul_le_mul_of_nonneg_right hN_inv (mul_nonneg hLmax (mul_nonneg hX_nn hS_nn))
        _ = Lmax * (X * S) := one_mul _
    have h2 := mul_le_mul_of_nonneg_left hxs hLmax
    have hα_sq : αmax ^ 2 ≤ αmax := by nlinarith only [hα_nn, hα_le1]
    have hterm : Lmax * ((αmax * cX_tot * G + eX) * (αmax * s_coeff * G + αmax * γ * eV)) =
        αmax ^ 2 * (Lmax * cX_tot * s_coeff) * G ^ 2 +
          αmax ^ 2 * (Lmax * cX_tot * (γ * eV)) * G +
          (Lmax * eX * (αmax * s_coeff)) * G + Lmax * eX * (αmax * γ * eV) := by ring
    have hbound : αmax ^ 2 * (Lmax * cX_tot * (γ * eV)) * G ≤
        αmax * (Lmax * cX_tot * (γ * eV)) * G :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα_sq (by positivity)) hG_nn
    have hfin : αmax ^ 2 * (Lmax * cX_tot * s_coeff) * G ^ 2 +
          αmax * (Lmax * cX_tot * (γ * eV)) * G +
          (Lmax * eX * (αmax * s_coeff)) * G + Lmax * eX * (αmax * γ * eV) =
        αmax ^ 2 * (Lmax * cX_tot * s_coeff) * G ^ 2 +
          (Lmax * cX_tot * (αmax * γ * eV) + Lmax * eX * (αmax * s_coeff)) * G +
          Lmax * eX * (αmax * γ * eV) := by ring
    linarith only [h1, h2, hterm, hbound, hfin]
  have h_t3 : (Lmax / 2) * S ^ 2 ≤ αmax ^ 2 * ((Lmax / 2) * s_coeff ^ 2) * G ^ 2 +
      Lmax * (αmax ^ 2 * γ * eV * s_coeff) * G + (Lmax / 2) * (αmax * γ * eV) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS_nn hS_bd_G 2)
      (div_nonneg hLmax (by norm_num : (0 : ℝ) ≤ 2))
    exact hmul.trans_eq (by ring)
  have h_sub := sub_le_sub_right h_step_sum objStar
  have hid : obj0 - (αmax * μ / rα) * G ^ 2 +
      (αmax ^ 2 * (γ * cV) * G ^ 2 + αmax * (γ * eV) * G) +
      (αmax ^ 2 * (Lmax * cX_tot * s_coeff) * G ^ 2 +
        (Lmax * cX_tot * (αmax * γ * eV) + Lmax * eX * (αmax * s_coeff)) * G +
        Lmax * eX * (αmax * γ * eV)) +
      (αmax ^ 2 * ((Lmax / 2) * s_coeff ^ 2) * G ^ 2 +
        Lmax * (αmax ^ 2 * γ * eV * s_coeff) * G + (Lmax / 2) * (αmax * γ * eV) ^ 2) - objStar =
      a_q * G ^ 2 + B_lin * G + C_const := by
    rw [ha_q, hC_stab, hB_lin, hC_const]; ring
  exact (h_sub.trans (sub_le_sub_right
    (add_le_add (add_le_add (add_le_add le_rfl h_t1) h_t2) h_t3) objStar)).trans_eq hid

private lemma quad_root_bound {a b c x : ℝ} (ha : a < 0) (hc : 0 ≤ c)
    (hquad : 0 ≤ a * x ^ 2 + b * x + c) :
    x ≤ (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (-2 * a) := by
  have ha_neg : 0 < -a := neg_pos.mpr ha
  have hac : a * c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le hc
  have hdisc : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith only [hac, sq_nonneg b]
  let U := (b + Real.sqrt (b ^ 2 - 4 * a * c)) / (-2 * a)
  by_contra hlt
  push Not at hlt
  have hf1 : 0 < x - U := sub_pos.mpr hlt
  have h2aU : -2 * a * U = b + Real.sqrt (b ^ 2 - 4 * a * c) := by
    dsimp only [U]
    exact mul_div_cancel₀ _ (by linarith only [ha])
  have hf2 : 0 < -a * x - a * U - b := by
    have h1 : 0 < (-a) * (x - U) := mul_pos ha_neg hf1
    have h2 : 0 ≤ Real.sqrt (b ^ 2 - 4 * a * c) := Real.sqrt_nonneg _
    linarith only [h1, h2, h2aU]
  have hprod : 0 < (x - U) * (-a * x - a * U - b) := mul_pos hf1 hf2
  have h_id : (x - U) * (-a * x - a * U - b) =
      -(a * x ^ 2 + b * x + c) + (a * U ^ 2 + b * U + c) := by ring
  have hU_zero : a * U ^ 2 + b * U + c = 0 := by
    have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hdisc
    have hnum : (b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 -
        2 * b * (b + Real.sqrt (b ^ 2 - 4 * a * c)) + 4 * a * c = 0 := by linarith only [hsq]
    calc a * U ^ 2 + b * U + c
        = ((b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 -
            2 * b * (b + Real.sqrt (b ^ 2 - 4 * a * c)) + 4 * a * c) / (4 * a) := by
          dsimp only [U]; field_simp [ha.ne]; ring
      _ = 0 / (4 * a) := by rw [hnum]
      _ = 0 := zero_div _
  linarith only [hprod, h_id, hU_zero, hquad]

/-- **Cumulative `ℓ₂` gradient and disagreement summability** (`eq:obj_value_error_step_a`–
`eq:R_bound_lim` in `arXiv:2402.06778v2` §A, under the explicit stability threshold
`dqnStepBound`). -/
theorem mean_grad_sq_summable_of_dqn {ι κ : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {W : Matrix ι ι ℝ} (hW : IsConsensusMixing W)
    {f : ι → EuclideanSpace ℝ κ → ℝ} {g : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {L : ι → ℝ} (hf : IsSmoothConvexCoercive f g L) {Lmax : ℝ} (hL : ∀ i, L i ≤ Lmax)
    {x v z d : ℕ → AgentState ι κ} {C : ℕ → ι → Matrix κ κ ℝ} {α : ℕ → ι → ℝ}
    (hdqn : IsDQNSequence W g x v z d C α) {μ γ : ℝ}
    (hC : ∀ k i, HasSpectralBounds (C k i) μ γ)
    {αmax rα : ℝ} (hα : IsBoundedStepSchedule α αmax rα)
    (h_step : αmax < dqnStepBound (mixingRate W) Lmax μ γ rα (Fintype.card ι))
    {xStar : EuclideanSpace ℝ κ} (hxStar : IsMinOn (aggAvgObj f) Set.univ xStar) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ t : ℕ, aggAvgObj f (agentMeanVec (x t)) ≤ aggAvgObj f xStar + B) ∧
      (∀ t : ℕ, ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 ≤ B) ∧
      (∀ t : ℕ, cumDisagreementX x t ≤ B) ∧
      (∀ t : ℕ, cumDisagreementV v t ≤ B) ∧
      (∀ t : ℕ, cumProgressR g x z α t ≤ B) := by
  have hLmax : 0 ≤ Lmax :=
    (((isSmoothConvexCoercive_iff f g L).mp hf ‹Nonempty ι›.some).2.2.1.trans_le (hL _)).le
  have hCi₀ := (hasSpectralBounds_iff _ _ _).mp (hC 0 ‹Nonempty ι›.some)
  have hμ : 0 < μ := hCi₀.2.1
  have hγ : 0 ≤ γ := (hμ.trans_le hCi₀.2.2.1).le
  have hα_bd := (isBoundedStepSchedule_iff α αmax rα).mp hα
  have hr_pos : 0 < rα := zero_lt_one.trans_le (one_le_stepSizeRatio hα)
  have hW_mix := (isConsensusMixing_iff W).mp hW
  have hlam0 : 0 ≤ mixingRate W := mixingRate_nonneg W
  have hlam1 : mixingRate W < 1 := hW_mix.2
  have h1mlam : 0 < 1 - mixingRate W := sub_pos.mpr hlam1
  have h1mlam_nn : 0 ≤ 1 - mixingRate W := h1mlam.le
  have hr_nn : 0 ≤ rα := hα_bd.2.1
  have hα_nn : 0 ≤ αmax := hα_bd.1.le
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt : 0 < Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hcard
  have hN1 : 1 ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    have hc1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc1
  have hN_inv : (Real.sqrt (Fintype.card ι : ℝ))⁻¹ ≤ 1 := by
    simpa only [one_div] using div_le_one_of_le₀ hN1 hsqrt.le
  have h_step' := dqnStepBound_def (mixingRate W) Lmax μ γ rα (Fintype.card ι) ▸ h_step
  have hα_le1 : αmax ≤ 1 :=
    ((h_step'.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)).le
  have h_stab : αmax <
      μ / (2 * rα * (dqnStabCoeff (mixingRate W) Lmax γ rα (Fintype.card ι) + 1)) :=
    ((h_step'.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  let lam := mixingRate W
  let Nsqrt := Real.sqrt (Fintype.card ι : ℝ)
  let cX := (lam * rα * γ + lam ^ 2 * (1 + rα) * γ * (γ + 1)) / (1 - lam)
  let cV0 := 4 / (1 - lam) * (lam * Lmax * (1 + lam) * cX +
    lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ)
  let cV := cV0 * (1 + Nsqrt)
  let cX_tot := cX * (cV + 1 + Nsqrt)
  let s_coeff := γ * (cV + 1)
  let C_stab := dqnStabCoeff lam Lmax γ rα (Fintype.card ι)
  have hC_stab_eq : C_stab = γ * cV + (Lmax / 2) * s_coeff ^ 2 + Lmax * cX_tot * s_coeff := by
    dsimp only [C_stab, lam, cX, cV0, cV, cX_tot, s_coeff, Nsqrt]; rw [dqnStabCoeff_def]
  have hC_stab_nn : 0 ≤ C_stab := dqnStabCoeff_nonneg hlam0 hlam1 hLmax hγ hα_bd.2.1 _
  let a_q := -(αmax * μ / rα) + αmax ^ 2 * C_stab
  have h_a_neg : a_q < 0 := by
    have hd : 0 < 2 * rα * (C_stab + 1) := by positivity
    have hmul : αmax * (2 * rα * (C_stab + 1)) < μ := (lt_div_iff₀ hd).mp h_stab
    have h_mul1 : αmax * C_stab < αmax * (C_stab + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one C_stab) hα_bd.1
    have h_div : αmax * (C_stab + 1) < μ / (2 * rα) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hmul]
    have h_mul2 : αmax * (αmax * C_stab) < αmax * (μ / (2 * rα)) :=
      mul_lt_mul_of_pos_left (h_mul1.trans h_div) hα_bd.1
    have heq1 : αmax ^ 2 * C_stab = αmax * (αmax * C_stab) := by ring
    have heq2 : αmax * (μ / (2 * rα)) = αmax * μ / (2 * rα) := by ring
    have hpos : 0 < αmax * μ / (2 * rα) :=
      div_pos (mul_pos hα_bd.1 hμ) (mul_pos (by norm_num) hr_pos)
    have heq3 : αmax * μ / rα = αmax * μ / (2 * rα) + αmax * μ / (2 * rα) := by ring
    dsimp only [a_q]
    linarith only [h_mul2, heq1, heq2, hpos, heq3]
  let eX0 := ‖agentDisagreement (x 0)‖ / Real.sqrt (1 - lam)
  let eV0 := 2 / (1 - lam) * (lam * Lmax * (1 + lam) * eX0) +
    ‖agentDisagreement (v 0)‖ / Real.sqrt ((1 - lam) / 2)
  let eV := 2 * eV0
  let eX := αmax * cX * eV + eX0
  have heX0_nn : 0 ≤ eX0 := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  have heV_nn : 0 ≤ eV := by
    dsimp only [eV, eV0]
    have h1 : 0 ≤ 2 / (1 - lam) := div_nonneg (by norm_num) h1mlam_nn
    have h2 : 0 ≤ lam * Lmax * (1 + lam) * eX0 := by dsimp only [lam]; positivity
    exact mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg h1 h2) (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
  have hcX_nn : 0 ≤ cX := div_nonneg (by dsimp only [cX, lam]; positivity) h1mlam_nn
  have heX_nn : 0 ≤ eX := add_nonneg (mul_nonneg (mul_nonneg hα_nn hcX_nn) heV_nn) heX0_nn
  have hcV_nn : 0 ≤ cV := by
    dsimp only [cV, cV0]
    have h1 : 0 ≤ 4 / (1 - lam) := div_nonneg (by norm_num) h1mlam_nn
    have h2 : 0 ≤ lam * Lmax * (1 + lam) * cX +
        lam ^ 3 * Lmax * (1 + rα) * γ + lam * Lmax * (1 + lam * rα) * γ := by
      dsimp only [lam]; positivity
    exact mul_nonneg (mul_nonneg h1 h2) (add_nonneg zero_le_one (Real.sqrt_nonneg _))
  have hcX_tot_nn : 0 ≤ cX_tot :=
    mul_nonneg hcX_nn (add_nonneg (add_nonneg hcV_nn zero_le_one) (Real.sqrt_nonneg _))
  have hs_coeff_nn : 0 ≤ s_coeff := mul_nonneg hγ (add_nonneg hcV_nn zero_le_one)
  let B_lin := αmax * (γ * eV) + Lmax * cX_tot * (αmax * γ * eV) +
    Lmax * eX * (αmax * s_coeff) + Lmax * (αmax ^ 2 * γ * eV * s_coeff)
  have hB_lin_nn : 0 ≤ B_lin :=
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg hα_nn (mul_nonneg hγ heV_nn))
      (mul_nonneg (mul_nonneg hLmax hcX_tot_nn) (mul_nonneg (mul_nonneg hα_nn hγ) heV_nn)))
      (mul_nonneg (mul_nonneg hLmax heX_nn) (mul_nonneg hα_nn hs_coeff_nn)))
      (mul_nonneg hLmax (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg αmax) hγ) heV_nn)
        hs_coeff_nn))
  let f0 := aggAvgObj f (agentMeanVec (x 0)) - aggAvgObj f xStar
  have hf0_nn : 0 ≤ f0 := sub_nonneg.mpr (hxStar (Set.mem_univ _))
  let C_const := f0 + (Lmax / 2) * (αmax * γ * eV) ^ 2 + Lmax * eX * (αmax * γ * eV)
  have hC_const_nn : 0 ≤ C_const :=
    add_nonneg (add_nonneg hf0_nn (mul_nonneg (div_nonneg hLmax (by norm_num)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg hLmax heX_nn) (mul_nonneg (mul_nonneg hα_nn hγ) heV_nn))
  let U_G := (B_lin + Real.sqrt (B_lin ^ 2 - 4 * a_q * C_const)) / (-2 * a_q)
  have hU_G_nn : 0 ≤ U_G :=
    div_nonneg (add_nonneg hB_lin_nn (Real.sqrt_nonneg _)) (by linarith only [h_a_neg])
  have h_all_t : ∀ t : ℕ,
      Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) ≤ U_G ∧
        cumDisagreementX x t ≤ αmax * cX_tot * U_G + eX ∧
        cumDisagreementV v t ≤ αmax * cV * U_G + eV ∧
        aggAvgObj f (agentMeanVec (x (t + 1))) ≤
          aggAvgObj f xStar + (B_lin * U_G + C_const) := by
    intro t
    let G := Real.sqrt (∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2)
    have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
    have hG_sq : G ^ 2 = ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    obtain ⟨hX_bd', hV_bd'⟩ := linear_cum_bounds hW hf hL hdqn hC hα h_step
      (cX := cX) (cV0 := cV0) (cV := cV) (cX_tot := cX_tot)
      (eX0 := eX0) (eV0 := eV0) (eV := eV) (eX := eX)
      rfl rfl rfl rfl rfl rfl rfl rfl t
    let S := Real.sqrt (∑ l ∈ Finset.range (t + 1),
      ‖agentMeanVec (scaleAgents (α l) (z l))‖ ^ 2)
    have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
    have hS_sq : S ^ 2 =
        ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (scaleAgents (α l) (z l))‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have h_step_sum : aggAvgObj f (agentMeanVec (x (t + 1))) ≤
        aggAvgObj f (agentMeanVec (x 0)) - (αmax * μ / rα) * G ^ 2 +
          (αmax * γ / Nsqrt) * (G * cumDisagreementV v t) +
          (Lmax / Nsqrt) * (cumDisagreementX x t * S) + (Lmax / 2) * S ^ 2 := by
      have htele : aggAvgObj f (agentMeanVec (x (t + 1))) - aggAvgObj f (agentMeanVec (x 0)) =
          ∑ k ∈ Finset.range (t + 1),
            (aggAvgObj f (agentMeanVec (x (k + 1))) - aggAvgObj f (agentMeanVec (x k))) :=
        (Finset.sum_range_sub (fun k ↦ aggAvgObj f (agentMeanVec (x k))) (t + 1)).symm
      have h_each : ∀ k ∈ Finset.range (t + 1),
          aggAvgObj f (agentMeanVec (x (k + 1))) - aggAvgObj f (agentMeanVec (x k)) ≤
            -(αmax * μ / rα) * ‖agentMeanVec (jointGrad g (x k))‖ ^ 2 +
              (αmax * γ / Nsqrt) *
                (‖agentMeanVec (jointGrad g (x k))‖ * ‖agentDisagreement (v k)‖) +
              (Lmax / Nsqrt) *
                (‖agentDisagreement (x k)‖ * ‖agentMeanVec (scaleAgents (α k) (z k))‖) +
              (Lmax / 2) * ‖agentMeanVec (scaleAgents (α k) (z k))‖ ^ 2 := fun k _ ↦ by
        linarith only [dqn_one_step_descent hW_mix.1 hf hL hdqn hC hα k]
      have hsum_bd := Finset.sum_le_sum h_each
      rw [← htele] at hsum_bd
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_bd
      have hcs1 := sum_mul_le_sqrt_sum_sq (Finset.range (t + 1))
        (fun k ↦ ‖agentMeanVec (jointGrad g (x k))‖) (fun k ↦ ‖agentDisagreement (v k)‖)
        (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      rw [← cumDisagreementV_def] at hcs1
      have hcs2 := sum_mul_le_sqrt_sum_sq (Finset.range (t + 1))
        (fun k ↦ ‖agentDisagreement (x k)‖) (fun k ↦ ‖agentMeanVec (scaleAgents (α k) (z k))‖)
        (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_nonneg _)
      rw [← cumDisagreementX_def] at hcs2
      have h1 := mul_le_mul_of_nonneg_left hcs1 (div_nonneg (mul_nonneg hα_nn hγ) hsqrt.le)
      have h2 := mul_le_mul_of_nonneg_left hcs2 (div_nonneg hLmax hsqrt.le)
      rw [← hG_sq, ← hS_sq] at hsum_bd
      linarith only [hsum_bd, h1, h2]
    have h_obj : aggAvgObj f (agentMeanVec (x (t + 1))) - aggAvgObj f xStar ≤
        a_q * G ^ 2 + B_lin * G + C_const :=
      quad_step_descent hα_nn hα_le1 hγ hLmax hsqrt hN_inv hcV_nn hcX_tot_nn heV_nn heX_nn
        hG_nn (cumDisagreementV_nonneg _ _) (cumDisagreementX_nonneg _ _) hS_nn
        rfl hC_stab_eq rfl rfl rfl hV_bd' hX_bd'
        (sqrt_sum_range_meanVec_scale_z_le hW_mix.1 hdqn hC hα t) h_step_sum
    have h_quad_nn : 0 ≤ a_q * G ^ 2 + B_lin * G + C_const :=
      (sub_nonneg.mpr (hxStar (Set.mem_univ _))).trans h_obj
    have hG_ug : G ≤ U_G := quad_root_bound h_a_neg hC_const_nn h_quad_nn
    have ha_le : a_q * G ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_a_neg.le (sq_nonneg _)
    have hb_le : B_lin * G ≤ B_lin * U_G := mul_le_mul_of_nonneg_left hG_ug hB_lin_nn
    have hX_ug : cumDisagreementX x t ≤ αmax * cX_tot * U_G + eX :=
      hX_bd'.trans (add_le_add (mul_le_mul_of_nonneg_left hG_ug
        (mul_nonneg hα_nn hcX_tot_nn)) le_rfl)
    have hV_ug : cumDisagreementV v t ≤ αmax * cV * U_G + eV :=
      hV_bd'.trans (add_le_add (mul_le_mul_of_nonneg_left hG_ug (mul_nonneg hα_nn hcV_nn)) le_rfl)
    have hobj_ug : aggAvgObj f (agentMeanVec (x (t + 1))) ≤
        aggAvgObj f xStar + (B_lin * U_G + C_const) := by
      have h1 : a_q * G ^ 2 + B_lin * G + C_const ≤ 0 + B_lin * U_G + C_const :=
        add_le_add (add_le_add ha_le hb_le) le_rfl
      rw [zero_add] at h1
      exact sub_le_iff_le_add'.mp (h_obj.trans h1)
    exact ⟨hG_ug, hX_ug, hV_ug, hobj_ug⟩
  let B_obj := max f0 (B_lin * U_G + C_const)
  let B_G := U_G ^ 2
  let B_X := αmax * cX_tot * U_G + eX
  let B_V := αmax * cV * U_G + eV
  let B_R := Real.sqrt (2 * (αmax * γ) ^ 2 * (B_V ^ 2 + Nsqrt ^ 2 * B_G) + 2 * Nsqrt ^ 2 * B_G)
  let B := max B_obj (max B_G (max B_X (max B_V B_R)))
  have hB_obj : B_obj ≤ B := le_max_left _ _
  have hB_G : B_G ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB_X : B_X ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hB_V : B_V ≤ B := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hB_R : B_R ≤ B := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨B, le_trans (le_trans hf0_nn (le_max_left _ _)) hB_obj, fun t ↦ ?_, fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · cases t with
    | zero =>
      have h0 : aggAvgObj f (agentMeanVec (x 0)) ≤ aggAvgObj f xStar + f0 := by
        dsimp only [f0]; exact le_of_eq (add_sub_cancel _ _).symm
      exact h0.trans (add_le_add le_rfl ((le_max_left _ _).trans hB_obj))
    | succ m =>
      exact (h_all_t m).2.2.2.trans (add_le_add le_rfl ((le_max_right _ _).trans hB_obj))
  · exact ((Real.sqrt_le_iff.mp (h_all_t t).1).2).trans hB_G
  · exact (h_all_t t).2.1.trans hB_X
  · exact (h_all_t t).2.2.1.trans hB_V
  · rw [cumProgressR_def]
    have hV_bd : cumDisagreementV v t ≤ B_V := (h_all_t t).2.2.1
    have hG_bd' : ∑ l ∈ Finset.range (t + 2), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 ≤ B_G :=
      (Real.sqrt_le_iff.mp (h_all_t (t + 1)).1).2
    have hG_bd : ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 ≤ B_G :=
      (Real.sqrt_le_iff.mp (h_all_t t).1).2
    have hS_sq : ∑ l ∈ Finset.range (t + 1), ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 ≤
        2 * (αmax * γ) ^ 2 * (B_V ^ 2 + Nsqrt ^ 2 * B_G) := by
      have h_all : ∀ l, ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 ≤
          2 * (αmax * γ) ^ 2 * (‖agentDisagreement (v l)‖ ^ 2 +
            Nsqrt ^ 2 * ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) := fun l ↦ by
        have h1 : ‖agentMean (scaleAgents (α l) (z l))‖ ≤
            αmax * γ * (‖agentDisagreement (v l)‖ +
              Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) := by
          have hα_abs : ∀ i, |α l i| ≤ αmax := fun i ↦ by
            rw [abs_of_pos (hα_bd.2.2.1 l i).1]; exact (hα_bd.2.2.1 l i).2
          calc ‖agentMean (scaleAgents (α l) (z l))‖
              ≤ ‖scaleAgents (α l) (z l)‖ := norm_agentMean_le _
            _ ≤ αmax * ‖z l‖ := norm_scaleAgents_le hα_abs _
            _ ≤ αmax * (γ * (‖agentDisagreement (v l)‖ +
                  Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖)) :=
                mul_le_mul_of_nonneg_left (norm_z_le_gamma_mul hW_mix.1 hdqn (hC l)) hα_nn
            _ = αmax * γ * (‖agentDisagreement (v l)‖ +
                  Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) := by ring
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have hsq2 : (‖agentDisagreement (v l)‖ +
              Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) ^ 2 ≤
            2 * (‖agentDisagreement (v l)‖ ^ 2 +
              (Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) ^ 2) := by
          nlinarith only [sq_nonneg (‖agentDisagreement (v l)‖ -
            Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖)]
        calc ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2
            ≤ (αmax * γ) ^ 2 * (‖agentDisagreement (v l)‖ +
                Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) ^ 2 := by
              simpa only [mul_pow] using hsq1
          _ ≤ (αmax * γ) ^ 2 * (2 * (‖agentDisagreement (v l)‖ ^ 2 +
                (Nsqrt * ‖agentMeanVec (jointGrad g (x l))‖) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
          _ = 2 * (αmax * γ) ^ 2 * (‖agentDisagreement (v l)‖ ^ 2 +
                Nsqrt ^ 2 * ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) := by ring
      calc ∑ l ∈ Finset.range (t + 1), ‖agentMean (scaleAgents (α l) (z l))‖ ^ 2
          ≤ ∑ l ∈ Finset.range (t + 1), 2 * (αmax * γ) ^ 2 *
              (‖agentDisagreement (v l)‖ ^ 2 +
                Nsqrt ^ 2 * ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) :=
            Finset.sum_le_sum fun l _ ↦ h_all l
        _ = 2 * (αmax * γ) ^ 2 *
              ((∑ l ∈ Finset.range (t + 1), ‖agentDisagreement (v l)‖ ^ 2) + Nsqrt ^ 2 *
                ∑ l ∈ Finset.range (t + 1), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ 2 * (αmax * γ) ^ 2 * (B_V ^ 2 + Nsqrt ^ 2 * B_G) := by
            have hV_sq : ∑ l ∈ Finset.range (t + 1), ‖agentDisagreement (v l)‖ ^ 2 ≤ B_V ^ 2 :=
              (Real.sqrt_le_iff.mp (cumDisagreementV_def v t ▸ hV_bd)).2
            gcongr
    have hG_succ : ∑ l ∈ Finset.range (t + 1), ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2 ≤
        2 * Nsqrt ^ 2 * B_G := by
      have hsub : ∑ l ∈ Finset.range (t + 1), ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2 ≤
          ∑ l ∈ Finset.range (t + 2), ‖agentMean (jointGrad g (x l))‖ ^ 2 := by
        rw [Finset.sum_range_succ' (fun l ↦ ‖agentMean (jointGrad g (x l))‖ ^ 2) (t + 1)]
        exact le_add_of_nonneg_right (sq_nonneg ‖agentMean (jointGrad g (x 0))‖)
      have heq : ∑ l ∈ Finset.range (t + 2), ‖agentMean (jointGrad g (x l))‖ ^ 2 =
          Nsqrt ^ 2 * ∑ l ∈ Finset.range (t + 2), ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 := by
        have hsum : ∑ l ∈ Finset.range (t + 2), ‖agentMean (jointGrad g (x l))‖ ^ 2 =
            ∑ l ∈ Finset.range (t + 2),
              ((Fintype.card ι : ℝ) * ‖agentMeanVec (jointGrad g (x l))‖ ^ 2) :=
          Finset.sum_congr rfl fun l _ ↦ norm_agentMean_sq_eq _
        rw [hsum, ← Finset.mul_sum, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h1 : Nsqrt ^ 2 * ∑ l ∈ Finset.range (t + 2),
          ‖agentMeanVec (jointGrad g (x l))‖ ^ 2 ≤ Nsqrt ^ 2 * B_G :=
        mul_le_mul_of_nonneg_left hG_bd' (sq_nonneg _)
      have h2 : Nsqrt ^ 2 * B_G ≤ 2 * Nsqrt ^ 2 * B_G := by
        have hnn : 0 ≤ Nsqrt ^ 2 * B_G := mul_nonneg (sq_nonneg Nsqrt) (sq_nonneg U_G)
        rw [mul_assoc (2 : ℝ)]
        exact le_mul_of_one_le_left hnn (by norm_num)
      exact (hsub.trans (heq ▸ h1)).trans h2
    have hsum_R : ∑ l ∈ Finset.range (t + 1), (‖agentMean (scaleAgents (α l) (z l))‖ ^ 2 +
        ‖agentMean (jointGrad g (x (l + 1)))‖ ^ 2) ≤
        2 * (αmax * γ) ^ 2 * (B_V ^ 2 + Nsqrt ^ 2 * B_G) + 2 * Nsqrt ^ 2 * B_G := by
      rw [Finset.sum_add_distrib]
      exact add_le_add hS_sq hG_succ
    exact (Real.sqrt_le_sqrt hsum_R).trans hB_R

end DescentAndSummability

end

end Papers.arxiv_2402_06778
