module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11554.Defs
public import Papers.arxiv_2412_11554.ProximalSplitting
public import Papers.arxiv_2412_11554.ErrorBound

import Papers.arxiv_2412_11554.PopulationAndUniqueness

/-!
# Global Monotone and Linear Convergence of ACCORD-FBS

This module formalizes global monotone objective convergence and non-asymptotic linear
convergence rates for forward-backward splitting (`accordFbsSeq`, `accordFixedFbsSeq`, and
`accordBacktrackFbsSeq`) under bounded step sizes and adaptive backtracking line search, under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open Filter Topology
open scoped BigOperators NNReal Matrix RealInnerProductSpace

section LinearConvergence
variable {n p : ℕ}

private lemma spectralNorm_sampleSecondMoment_pos (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) :
    0 < Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)) := by
  have hne : TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k) ≠ 0 := fun h0 ↦ hX <| by
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq0 : X.frobNorm ^ 2 = 0 := by
      rw [Matrix.frobNorm_sq_eq_sum_sq, Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hii := congr_fun (congr_fun h0 i) i
      rw [sampleSecondMoment_apply_real] at hii
      simp only [Matrix.zero_apply, ← sq] at hii
      exact (mul_eq_zero.mp hii).resolve_left (one_div_ne_zero hn_pos.ne')
    exact (Matrix.frobNorm_eq_zero_iff X).mp (sq_eq_zero_iff.mp hsq0)
  exact lt_of_le_of_ne (Matrix.spectralNorm_nonneg _)
    (fun h0 ↦ hne ((Matrix.spectralNorm_eq_zero_iff _).mp h0.symm))

/-- Convergence conclusion predicate for ACCORD-FBS iterates. -/
def FbsLinearConvergenceProp (S : Matrix (Fin p) (Fin p) ℝ) (lam a σ : ℝ)
    (Ω_seq : ℕ → Matrix (Fin p) (Fin p) ℝ) (ΩHat : Matrix (Fin p) (Fin p) ℝ) : Prop :=
  Antitone (fun t ↦ accordObj S lam (Ω_seq t)) ∧
    Tendsto (fun t ↦ accordObj S lam (Ω_seq t)) atTop (nhds (accordObj S lam ΩHat)) ∧
    (accordObj S lam (Ω_seq 0) ≤ (1 / 2 : ℝ) * S.trace + lam * (p : ℝ) →
      (∀ t : ℕ, accordObj S lam (Ω_seq t) - accordObj S lam ΩHat ≤
        (1 / (1 + 2 * a * σ)) ^ t * (accordObj S lam (Ω_seq 0) - accordObj S lam ΩHat)) ∧
      (∀ t : ℕ, 1 ≤ t → (Ω_seq t - ΩHat).frobNorm ≤
        (1 / Real.sqrt (1 + 2 * a * σ)) ^ (t - 1) *
          (1 + 1 / (a * σ * Real.sqrt (1 + 1 / (2 * a * σ)))) *
          Real.sqrt ((accordObj S lam (Ω_seq 0) - accordObj S lam ΩHat) / a)))

@[simp] theorem fbsLinearConvergenceProp_iff (S : Matrix (Fin p) (Fin p) ℝ) (lam a σ : ℝ)
    (Ω_seq : ℕ → Matrix (Fin p) (Fin p) ℝ) (ΩHat : Matrix (Fin p) (Fin p) ℝ) :
    FbsLinearConvergenceProp S lam a σ Ω_seq ΩHat ↔
      Antitone (fun t ↦ accordObj S lam (Ω_seq t)) ∧
        Tendsto (fun t ↦ accordObj S lam (Ω_seq t)) atTop (nhds (accordObj S lam ΩHat)) ∧
        (accordObj S lam (Ω_seq 0) ≤ (1 / 2 : ℝ) * S.trace + lam * (p : ℝ) →
          (∀ t : ℕ, accordObj S lam (Ω_seq t) - accordObj S lam ΩHat ≤
            (1 / (1 + 2 * a * σ)) ^ t * (accordObj S lam (Ω_seq 0) - accordObj S lam ΩHat)) ∧
          (∀ t : ℕ, 1 ≤ t → (Ω_seq t - ΩHat).frobNorm ≤
            (1 / Real.sqrt (1 + 2 * a * σ)) ^ (t - 1) *
              (1 + 1 / (a * σ * Real.sqrt (1 + 1 / (2 * a * σ)))) *
              Real.sqrt ((accordObj S lam (Ω_seq 0) - accordObj S lam ΩHat) / a))) :=
  Iff.rfl

private theorem abstract_fbs_convergence {S : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : S.IsSymm) (hPSD : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam)
    {ΩHat : Matrix (Fin p) (Fin p) ℝ} (hOpt : IsAccordEstimator S lam ΩHat)
    (hUniq : ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat)
    {Ω_seq : ℕ → Matrix (Fin p) (Fin p) ℝ} (hdom : ∀ t, Ω_seq t ∈ accordDom p)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hH1 : ∀ t, accordObj S lam (Ω_seq (t + 1)) +
        a * (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2 ≤ accordObj S lam (Ω_seq t))
    (hH2 : ∀ t, ∃ W, MemAccordObjSubdiff S lam (Ω_seq (t + 1)) W ∧
      W.frobNorm ≤ b * (Ω_seq (t + 1) - Ω_seq t).frobNorm) :
    FbsLinearConvergenceProp S lam a ((4 * accordErrorBoundConst S lam * b ^ 2)⁻¹)
      Ω_seq ΩHat := by
  let κ := accordErrorBoundConst S lam
  let σ := (4 * κ * b ^ 2)⁻¹
  let fStar := accordObj S lam ΩHat
  have hκ_pos : 0 < κ := accordErrorBoundConst_pos S lam
  have hb_pos : 0 < b := ha.trans_le hab
  have hσ_pos : 0 < σ := inv_pos.mpr (by positivity)
  have hanti : Antitone (fun t ↦ accordObj S lam (Ω_seq t)) :=
    antitone_nat_of_succ_le fun t ↦ by
      linarith [hH1 t, mul_nonneg ha.le (sq_nonneg (Ω_seq (t + 1) - Ω_seq t).frobNorm)]
  let r : ℕ → ℝ := fun t ↦ accordObj S lam (Ω_seq t) - fStar
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦
    sub_nonneg.mpr ((isAccordEstimator_iff.mp hOpt).2 _ (hdom t))
  have hr_anti : Antitone r := fun i j hij ↦ sub_le_sub_right (hanti hij) fStar
  have htend : Tendsto (fun t ↦ accordObj S lam (Ω_seq t)) atTop (nhds fStar) := by
    let M_init := max (accordObj S lam (Ω_seq 0)) (accordObj S lam 1)
    let R_init := sublevelRadius p lam M_init
    obtain ⟨hR1, _, _, hsub_init⟩ := sublevel_bounds hPSD hlam M_init
    have hR_pos : 0 < R_init := zero_lt_one.trans_le hR1
    have hHat_R : ΩHat.entryL1Norm ≤ R_init :=
      (hsub_init ΩHat (isAccordEstimator_iff.mp hOpt).1
        (((isAccordEstimator_iff.mp hOpt).2 1 (one_mem_accordDom p)).trans
          (le_max_right _ _))).1
    have hseq_R : ∀ t, (Ω_seq t).entryL1Norm ≤ R_init := fun t ↦
      (hsub_init (Ω_seq t) (hdom t) ((hanti (Nat.zero_le t)).trans (le_max_left _ _))).1
    have hr_step_sq : ∀ k, r (k + 1) ^ 2 ≤
        (2 * b * R_init) ^ 2 * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2 := fun k ↦ by
      obtain ⟨W, hW_sub, hW_le⟩ := hH2 k
      have hconv := hW_sub.subgrad_ineq hSymm hPSD hlam.le (isAccordEstimator_iff.mp hOpt).1
      have hinner_neg : Matrix.frobInner W (ΩHat - Ω_seq (k + 1)) =
          -Matrix.frobInner W (Ω_seq (k + 1) - ΩHat) := by
        have h1 : ΩHat - Ω_seq (k + 1) = (-1 : ℝ) • (Ω_seq (k + 1) - ΩHat) := by ext i j; simp
        rw [h1, Matrix.frobInner_smul_right]; ring
      have hd_le : (Ω_seq (k + 1) - ΩHat).frobNorm ≤ 2 * R_init := by
        calc (Ω_seq (k + 1) - ΩHat).frobNorm
            ≤ (Ω_seq (k + 1) - ΩHat).entryL1Norm := frobNorm_le_entryL1Norm _
          _ ≤ (Ω_seq (k + 1)).entryL1Norm + (-ΩHat).entryL1Norm := by
              simpa [sub_eq_add_neg] using Matrix.entryL1Norm_add_le (Ω_seq (k + 1)) (-ΩHat)
          _ ≤ 2 * R_init := by rw [Matrix.entryL1Norm_neg]; linarith [hseq_R (k + 1)]
      have hr_le : r (k + 1) ≤ (2 * b * R_init) * (Ω_seq (k + 1) - Ω_seq k).frobNorm := by
        have h1 : r (k + 1) ≤ Matrix.frobInner W (Ω_seq (k + 1) - ΩHat) := by
          dsimp [r, fStar]; linarith
        have h2 := h1.trans ((le_abs_self _).trans
          (abs_frobInner_le_frobNorm_mul W (Ω_seq (k + 1) - ΩHat)))
        have h3 := h2.trans (mul_le_mul hW_le hd_le (Matrix.frobNorm_nonneg _)
          (mul_nonneg hb_pos.le (Matrix.frobNorm_nonneg _)))
        linarith [show b * (Ω_seq (k + 1) - Ω_seq k).frobNorm * (2 * R_init) =
          (2 * b * R_init) * (Ω_seq (k + 1) - Ω_seq k).frobNorm by ring]
      exact (pow_le_pow_left₀ (hr_nn _) hr_le 2).trans_eq (by rw [mul_pow])
    have htele : ∀ T : ℕ, (∑ k ∈ Finset.range T,
        a * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2) ≤ r 0 := fun T ↦ by
      have hrec : ∀ T : ℕ, (∑ k ∈ Finset.range T,
          a * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2) ≤ r 0 - r T := fun T ↦ by
        induction T with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hm := hH1 m; dsimp [r, fStar] at ih ⊢; linarith
      linarith [hrec T, hr_nn T]
    let C_num := ((2 * b * R_init) ^ 2 / a) * r 0
    have hC_nn : 0 ≤ C_num := mul_nonneg (div_nonneg (sq_nonneg _) ha.le) (hr_nn 0)
    have hr_ub : ∀ t : ℕ, 1 ≤ t → r t ≤ Real.sqrt (C_num / (t : ℝ)) := fun t ht1 ↦ by
      refine Real.le_sqrt_of_sq_le ?_
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
      rw [le_div_iff₀ ht_pos]
      calc r t ^ 2 * (t : ℝ) = ∑ _ ∈ Finset.range t, r t ^ 2 := by simp [mul_comm]
        _ ≤ ∑ k ∈ Finset.range t, r (k + 1) ^ 2 := Finset.sum_le_sum fun k hk ↦ by
              have hle_t : k + 1 ≤ t := Finset.mem_range.mp hk
              exact pow_le_pow_left₀ (hr_nn t) (hr_anti hle_t) 2
        _ ≤ ∑ k ∈ Finset.range t,
              ((2 * b * R_init) ^ 2 / a) * (a * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by
              have ha0 : a ≠ 0 := ha.ne'
              have heq : ((2 * b * R_init) ^ 2 / a) *
                  (a * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2) =
                  (2 * b * R_init) ^ 2 * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2 := by
                field_simp
              rw [heq]; exact hr_step_sq k
        _ = ((2 * b * R_init) ^ 2 / a) *
              ∑ k ∈ Finset.range t, a * (Ω_seq (k + 1) - Ω_seq k).frobNorm ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_num := mul_le_mul_of_nonneg_left (htele t) (div_nonneg (sq_nonneg _) ha.le)
    have hr_tend0 : Tendsto r atTop (nhds 0) := by
      have hsq_tend : Tendsto (fun t : ℕ ↦ Real.sqrt (C_num / (t : ℝ))) atTop (nhds 0) := by
        have hcomp : Tendsto (fun t : ℕ ↦ Real.sqrt (C_num / (t : ℝ))) atTop
            (nhds (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            (tendsto_const_div_atTop_nhds_zero_nat C_num)
        rwa [Real.sqrt_zero] at hcomp
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq_tend
        (Eventually.of_forall hr_nn) ?_
      exact eventually_atTop.mpr ⟨1, hr_ub⟩
    have hadd := hr_tend0.add_const fStar
    simpa [r, sub_add_cancel] using hadd
  refine ⟨hanti, htend, fun hinit ↦ ?_⟩
  have hinit1 : accordObj S lam (Ω_seq 0) ≤ accordObj S lam 1 := by rwa [accordObj_one]
  have hseq_sub : ∀ t, accordObj S lam (Ω_seq t) ≤ accordObj S lam 1 := fun t ↦
    (hanti (Nat.zero_le t)).trans hinit1
  let q := 1 / (1 + 2 * a * σ)
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hstep_lin : ∀ t, r (t + 1) ≤ q * r t := fun t ↦ by
    rcases eq_or_lt_of_le (hr_nn (t + 1)) with hr0 | hr_pos
    · rw [← hr0]; exact mul_nonneg hq_nn (hr_nn t)
    · obtain ⟨W, hW_sub, hW_le⟩ := hH2 t
      have hkl := accord_kl_inequality hSymm hPSD hlam hOpt hUniq (hdom (t + 1))
        (hseq_sub (t + 1)) (sub_pos.mp hr_pos) hW_sub
      have hsr_pos : 0 < Real.sqrt (r (t + 1)) := Real.sqrt_pos.mpr hr_pos
      have hkl' : Real.sqrt (r (t + 1)) ≤ Real.sqrt (2 * κ) * W.frobNorm := by
        rw [div_mul_eq_mul_div, one_le_div hsr_pos] at hkl; exact hkl
      have hsq_kl :
          r (t + 1) ≤ 2 * κ * b ^ 2 * (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2 := by
        have h1 := hkl'.trans (mul_le_mul_of_nonneg_left hW_le (Real.sqrt_nonneg _))
        have h2 := (pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2).trans_eq
          (by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)])
        rw [Real.sq_sqrt hr_pos.le] at h2
        nlinarith [sq_nonneg (Ω_seq (t + 1) - Ω_seq t).frobNorm]
      have h2σ :
          2 * σ * r (t + 1) ≤ (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hsq_kl (mul_nonneg zero_le_two hσ_pos.le)
        have hκ0 : κ ≠ 0 := hκ_pos.ne'; have hb0 : b ≠ 0 := hb_pos.ne'
        have hcancel : 2 * σ * (2 * κ * b ^ 2 * (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2) =
            (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2 := by dsimp [σ]; field_simp; ring
        rwa [hcancel] at hmul
      have h1_step : (1 + 2 * a * σ) * r (t + 1) ≤ r t := by
        have hh1 := hH1 t; dsimp [r, fStar] at hh1 ⊢; nlinarith [ha.le]
      have hden_pos : 0 < 1 + 2 * a * σ := by positivity
      dsimp [q]; rw [one_div_mul_eq_div, le_div_iff₀' hden_pos]; exact h1_step
  have hobj_rate : ∀ t : ℕ, r t ≤ q ^ t * r 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ k ih =>
      calc r (k + 1) ≤ q * r k := hstep_lin k
        _ ≤ q * (q ^ k * r 0) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = q ^ (k + 1) * r 0 := by rw [pow_succ']; ring
  refine ⟨hobj_rate, fun t ht1 ↦ ?_⟩
  let u := a * σ
  have hu_pos : 0 < u := mul_pos ha hσ_pos
  have heb_t := (exists_accord_quadratic_error_bound hSymm hPSD hlam hOpt hUniq).2
    (Ω_seq t) (hdom t) (hseq_sub t)
  have h2κ_le : 2 * κ ≤ 1 / (2 * σ * a ^ 2) := by
    have h2κ_eq : 2 * κ = 1 / (2 * σ * b ^ 2) := by
      have hκ0 : κ ≠ 0 := hκ_pos.ne'; have hb0 : b ≠ 0 := hb_pos.ne'
      dsimp [σ]; field_simp; ring
    rw [h2κ_eq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hab 2) (by positivity))
  have ht_split : q ^ t = q ^ (t - 1) * q := by
    conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
  have hfrob_sq : (Ω_seq t - ΩHat).frobNorm ^ 2 ≤
      q ^ (t - 1) * (1 / (2 * u * (1 + 2 * u))) * (r 0 / a) := by
    calc (Ω_seq t - ΩHat).frobNorm ^ 2 ≤ (2 * κ) * (q ^ t * r 0) :=
          heb_t.trans (mul_le_mul_of_nonneg_left (hobj_rate t) (by positivity))
      _ ≤ (1 / (2 * σ * a ^ 2)) * (q ^ t * r 0) :=
          mul_le_mul_of_nonneg_right h2κ_le (mul_nonneg (pow_nonneg hq_nn t) (hr_nn 0))
      _ = q ^ (t - 1) * (1 / (2 * u * (1 + 2 * u))) * (r 0 / a) := by
          rw [ht_split]; dsimp [q, u]
          have ha0 : a ≠ 0 := ha.ne'; have hσ0 : σ ≠ 0 := hσ_pos.ne'
          field_simp
  have hcoef_le : 1 / Real.sqrt (2 * u * (1 + 2 * u)) ≤
      1 + 1 / (u * Real.sqrt (1 + 1 / (2 * u))) := by
    have hden_eq : u * Real.sqrt (1 + 1 / (2 * u)) = Real.sqrt (2 * u * (1 + 2 * u)) / 2 := by
      have hsq : (u * Real.sqrt (1 + 1 / (2 * u))) ^ 2 =
          (Real.sqrt (2 * u * (1 + 2 * u)) / 2) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hu0 : u ≠ 0 := hu_pos.ne'; field_simp; ring
      have h1 : 0 ≤ u * Real.sqrt (1 + 1 / (2 * u)) := by positivity
      have h2 : 0 ≤ Real.sqrt (2 * u * (1 + 2 * u)) / 2 := by positivity
      nlinarith [sq_nonneg (u * Real.sqrt (1 + 1 / (2 * u)) -
        Real.sqrt (2 * u * (1 + 2 * u)) / 2)]
    rw [hden_eq, one_div_div]
    have hpos_rt : 0 < Real.sqrt (2 * u * (1 + 2 * u)) := Real.sqrt_pos.mpr (by positivity)
    have hinv_pos : 0 < 1 / Real.sqrt (2 * u * (1 + 2 * u)) := one_div_pos.mpr hpos_rt
    have htwo : 2 / Real.sqrt (2 * u * (1 + 2 * u)) =
        2 * (1 / Real.sqrt (2 * u * (1 + 2 * u))) := div_eq_mul_one_div _ _
    linarith
  have hrt_q : Real.sqrt (q ^ (t - 1)) = (1 / Real.sqrt (1 + 2 * u)) ^ (t - 1) := by
    have hpow : Real.sqrt (q ^ (t - 1)) = (Real.sqrt q) ^ (t - 1) := by
      induction (t - 1) with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hq_nn k), ih, ← pow_succ]
    rw [hpow]; dsimp [q, u]; congr 1
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_assoc]
  have hrt_mid : Real.sqrt (1 / (2 * u * (1 + 2 * u))) =
      1 / Real.sqrt (2 * u * (1 + 2 * u)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hres : (Ω_seq t - ΩHat).frobNorm ≤
      (1 / Real.sqrt (1 + 2 * u)) ^ (t - 1) *
        (1 + 1 / (u * Real.sqrt (1 + 1 / (2 * u)))) * Real.sqrt (r 0 / a) := by
    calc (Ω_seq t - ΩHat).frobNorm
        ≤ Real.sqrt (q ^ (t - 1) * (1 / (2 * u * (1 + 2 * u))) * (r 0 / a)) := by
          rw [← Real.sqrt_sq (Matrix.frobNorm_nonneg _)]; exact Real.sqrt_le_sqrt hfrob_sq
      _ = (1 / Real.sqrt (1 + 2 * u)) ^ (t - 1) *
            (1 / Real.sqrt (2 * u * (1 + 2 * u))) * Real.sqrt (r 0 / a) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (pow_nonneg hq_nn _), hrt_q, hrt_mid]
      _ ≤ (1 / Real.sqrt (1 + 2 * u)) ^ (t - 1) *
            (1 + 1 / (u * Real.sqrt (1 + 1 / (2 * u)))) * Real.sqrt (r 0 / a) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef_le ?_)
            (Real.sqrt_nonneg _)
          positivity
  have hu_eq : u = a * σ := rfl
  have heq1 : 1 + 2 * u = 1 + 2 * a * σ := by dsimp [u]; ring
  have heq2 : 2 * u = 2 * a * σ := by dsimp [u]; ring
  rw [heq1, heq2, hu_eq] at hres
  exact hres

/-- Global monotone convergence and non-asymptotic linear convergence rates for ACCORD-FBS with
step sizes `τ t ∈ [τ_low, τ_high]` where
`0 < τ_low ≤ τ_high < 2 / Matrix.spectralNorm S`. -/
theorem accord_fbs_linear_convergence_step_bounds (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) {lam : ℝ} (hlam : 0 < lam) (hGP : ColumnsInGeneralPosition X)
    {τ : ℕ → ℝ} {τ_low τ_high : ℝ} (hτ_low : 0 < τ_low) (hτ_le : τ_low ≤ τ_high)
    (hτ_high :
      τ_high < 2 / Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)))
    (hτ_mem : ∀ t : ℕ, τ t ∈ Set.Icc τ_low τ_high)
    {Ω₀ : Matrix (Fin p) (Fin p) ℝ} (hΩ₀ : Ω₀ ∈ accordDom p) :
    let S := TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)
    let L := Matrix.spectralNorm S
    let κ := accordErrorBoundConst S lam
    let a := 1 / τ_high - L / 2
    let σ := (4 * κ * (1 / τ_low + L) ^ 2)⁻¹
    let Ω_seq := accordFbsSeq S lam τ Ω₀
    ∃! ΩHat : Matrix (Fin p) (Fin p) ℝ, IsAccordEstimator S lam ΩHat ∧
      FbsLinearConvergenceProp S lam a σ Ω_seq ΩHat := by
  intro S L κ a σ Ω_seq
  have hSymm : S.IsSymm := sampleSecondMoment_isSymm _
  have hPSD : S.PosSemidef := sampleSecondMoment_posSemidef _
  have hL_pos : 0 < L := spectralNorm_sampleSecondMoment_pos hn hX
  obtain ⟨ΩHat, hOpt, hUniq_est⟩ := accord_unique_of_columnsInGeneralPosition hn hlam hGP
  have hUniq : ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat :=
    fun Ω hΩ hle ↦ hUniq_est Ω (isAccordEstimator_iff.mpr ⟨hΩ, fun Ω' hΩ' ↦
      hle.trans ((isAccordEstimator_iff.mp hOpt).2 Ω' hΩ')⟩)
  have hτ_pos : ∀ t, 0 < τ t := fun t ↦ hτ_low.trans_le (hτ_mem t).1
  have hdom : ∀ t, Ω_seq t ∈ accordDom p := fun t ↦ by
    induction t with
    | zero => dsimp [Ω_seq]; rw [accordFbsSeq_zero]; exact hΩ₀
    | succ k _ =>
      dsimp [Ω_seq]; rw [accordFbsSeq_succ]
      exact accordProxStep_mem_accordDom (hτ_pos k) S lam (Ω_seq k)
  have hτ_high_pos : 0 < τ_high := hτ_low.trans_le hτ_le
  have ha_pos : 0 < a := by
    have hmul : τ_high * L < 2 := (lt_div_iff₀ hL_pos).mp hτ_high
    have hdiv : L / 2 < 1 / τ_high := by rw [div_lt_div_iff₀ zero_lt_two hτ_high_pos]; linarith
    dsimp [a]; linarith
  let b := 1 / τ_low + L
  have hab : a ≤ b := by
    have hinv : 1 / τ_high ≤ 1 / τ_low := one_div_le_one_div_of_le hτ_low hτ_le
    dsimp [a, b]; linarith
  have hH1 : ∀ t, accordObj S lam (Ω_seq (t + 1)) +
      a * (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2 ≤ accordObj S lam (Ω_seq t) := fun t ↦ by
    have hsucc : Ω_seq (t + 1) = accordProxStep S lam (τ t) (Ω_seq t) := by
      dsimp [Ω_seq]; exact accordFbsSeq_succ S lam τ Ω₀ t
    have hns := prox_step_descent S (hτ_pos t) hlam.le (hdom t)
    have hsm := accordSmoothPart_quadratic_upper_bound hSymm (Ω_seq t)
      (accordProxStep S lam (τ t) (Ω_seq t))
    have hinv : 1 / τ_high ≤ 1 / τ t := one_div_le_one_div_of_le (hτ_pos t) (hτ_mem t).2
    have hcoef : a ≤ 1 / τ t - L / 2 := by dsimp [a]; linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (sq_nonneg (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t).frobNorm)
    rw [hsucc,
      ← accordSmoothPart_add_accordNonsmoothPart S lam (accordProxStep S lam (τ t) (Ω_seq t)),
      ← accordSmoothPart_add_accordNonsmoothPart S lam (Ω_seq t)]
    linarith
  have hH2 : ∀ t, ∃ W, MemAccordObjSubdiff S lam (Ω_seq (t + 1)) W ∧
      W.frobNorm ≤ b * (Ω_seq (t + 1) - Ω_seq t).frobNorm := fun t ↦ by
    have hsucc : Ω_seq (t + 1) = accordProxStep S lam (τ t) (Ω_seq t) := by
      dsimp [Ω_seq]; exact accordFbsSeq_succ S lam τ Ω₀ t
    rw [hsucc]
    refine ⟨_, memAccordObjSubdiff_accordProxStep (hτ_pos t) hlam.le S (Ω_seq t), ?_⟩
    have htri := frobNorm_sub_le (accordProxStep S lam (τ t) (Ω_seq t) * S - Ω_seq t * S)
      ((τ t)⁻¹ • (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t))
    have hlip := frobNorm_accordSmoothGrad_sub_le S
      (accordProxStep S lam (τ t) (Ω_seq t)) (Ω_seq t)
    have hsmul : ((τ t)⁻¹ • (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t)).frobNorm =
        (1 / τ t) * (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t).frobNorm := by
      rw [Matrix.frobNorm_smul, abs_of_pos (inv_pos.mpr (hτ_pos t)), one_div]
    have hinv : 1 / τ t ≤ 1 / τ_low := one_div_le_one_div_of_le hτ_low (hτ_mem t).1
    have hmul := mul_le_mul_of_nonneg_right hinv
      (Matrix.frobNorm_nonneg (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t))
    calc (accordProxStep S lam (τ t) (Ω_seq t) * S - Ω_seq t * S -
            (τ t)⁻¹ • (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t)).frobNorm
        ≤ (accordProxStep S lam (τ t) (Ω_seq t) * S - Ω_seq t * S).frobNorm +
            ((τ t)⁻¹ • (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t)).frobNorm := htri
      _ ≤ L * (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t).frobNorm +
            (1 / τ t) * (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t).frobNorm := by
          rw [← hsmul]; exact add_le_add hlip le_rfl
      _ ≤ b * (accordProxStep S lam (τ t) (Ω_seq t) - Ω_seq t).frobNorm := by
          dsimp [b]; linarith
  have hconv := abstract_fbs_convergence hSymm hPSD hlam hOpt hUniq hdom ha_pos hab hH1 hH2
  exact ⟨ΩHat, ⟨hOpt, hconv⟩, fun Ω' h' ↦ hUniq_est Ω' h'.1⟩

/-- Global monotone convergence and non-asymptotic linear convergence rates for fixed-step
ACCORD-FBS (`accordFixedFbsSeq S lam τ₀ Ω₀`) with `0 < τ_low ≤ τ₀ ≤ τ_high < 2 / L`. -/
theorem accord_fbs_linear_convergence_fixed (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) {lam : ℝ} (hlam : 0 < lam) (hGP : ColumnsInGeneralPosition X)
    {τ₀ τ_low τ_high : ℝ} (hτ_low : 0 < τ_low) (hτ₀_mem : τ₀ ∈ Set.Icc τ_low τ_high)
    (hτ_high :
      τ_high < 2 / Matrix.spectralNorm (TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)))
    {Ω₀ : Matrix (Fin p) (Fin p) ℝ} (hΩ₀ : Ω₀ ∈ accordDom p) :
    let S := TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)
    let L := Matrix.spectralNorm S
    let κ := accordErrorBoundConst S lam
    let a := 1 / τ_high - L / 2
    let σ := (4 * κ * (1 / τ_low + L) ^ 2)⁻¹
    let Ω_seq := accordFixedFbsSeq S lam τ₀ Ω₀
    ∃! ΩHat : Matrix (Fin p) (Fin p) ℝ, IsAccordEstimator S lam ΩHat ∧
      FbsLinearConvergenceProp S lam a σ Ω_seq ΩHat := by
  simpa [accordFixedFbsSeq_def] using accord_fbs_linear_convergence_step_bounds hn hX hlam hGP
    hτ_low (hτ₀_mem.1.trans hτ₀_mem.2) hτ_high (fun _ ↦ hτ₀_mem) hΩ₀

/-- Global monotone convergence and non-asymptotic linear convergence rates for backtracking
ACCORD-FBS (`accordBacktrackFbsSeq S lam τ₀ β Ω₀`) with `0 < τ₀` and `0 < β < 1`. -/
theorem accord_fbs_linear_convergence_backtrack (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) {lam : ℝ} (hlam : 0 < lam) (hGP : ColumnsInGeneralPosition X)
    {τ₀ β : ℝ} (hτ₀ : 0 < τ₀) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {Ω₀ : Matrix (Fin p) (Fin p) ℝ} (hΩ₀ : Ω₀ ∈ accordDom p) :
    let S := TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)
    let L := Matrix.spectralNorm S
    let κ := accordErrorBoundConst S lam
    let τ_min := min τ₀ (β / L)
    let a := (2 * τ₀)⁻¹
    let σ := (4 * κ * (1 / τ_min + L) ^ 2)⁻¹
    let Ω_seq := accordBacktrackFbsSeq S lam τ₀ β Ω₀
    ∃! ΩHat : Matrix (Fin p) (Fin p) ℝ, IsAccordEstimator S lam ΩHat ∧
      FbsLinearConvergenceProp S lam a σ Ω_seq ΩHat := by
  intro S L κ τ_min a σ Ω_seq
  have hSymm : S.IsSymm := sampleSecondMoment_isSymm _
  have hPSD : S.PosSemidef := sampleSecondMoment_posSemidef _
  have hL_pos : 0 < L := spectralNorm_sampleSecondMoment_pos hn hX
  obtain ⟨ΩHat, hOpt, hUniq_est⟩ := accord_unique_of_columnsInGeneralPosition hn hlam hGP
  have hUniq : ∀ Ω ∈ accordDom p, accordObj S lam Ω ≤ accordObj S lam ΩHat → Ω = ΩHat :=
    fun Ω hΩ hle ↦ hUniq_est Ω (isAccordEstimator_iff.mpr ⟨hΩ, fun Ω' hΩ' ↦
      hle.trans ((isAccordEstimator_iff.mp hOpt).2 Ω' hΩ')⟩)
  let τ_bt : ℕ → ℝ := fun t ↦ accordBacktrackStepSize S lam τ₀ β (Ω_seq t)
  have hτ_pos : ∀ t, 0 < τ_bt t := fun t ↦
    accordBacktrackStepSize_pos hL_pos lam hτ₀ hβ₀ hβ₁ (Ω_seq t)
  have hdom : ∀ t, Ω_seq t ∈ accordDom p := fun t ↦ by
    induction t with
    | zero => dsimp [Ω_seq]; rw [accordBacktrackFbsSeq_zero]; exact hΩ₀
    | succ k _ =>
      dsimp [Ω_seq]; rw [accordBacktrackFbsSeq_succ]
      exact accordProxStep_mem_accordDom (hτ_pos k) S lam (Ω_seq k)
  have hτ_min_pos : 0 < τ_min := lt_min hτ₀ (div_pos hβ₀ hL_pos)
  have ha_pos : 0 < a := inv_pos.mpr (by positivity)
  let b := 1 / τ_min + L
  have hab : a ≤ b := by
    have h1 : a ≤ 1 / τ₀ := by
      dsimp [a]; rw [← one_div]; exact one_div_le_one_div_of_le hτ₀ (by linarith)
    have h2 : 1 / τ₀ ≤ 1 / τ_min := one_div_le_one_div_of_le hτ_min_pos (min_le_left _ _)
    dsimp [b]; linarith
  have hH1 : ∀ t, accordObj S lam (Ω_seq (t + 1)) +
      a * (Ω_seq (t + 1) - Ω_seq t).frobNorm ^ 2 ≤ accordObj S lam (Ω_seq t) := fun t ↦ by
    have hsucc : Ω_seq (t + 1) = accordProxStep S lam (τ_bt t) (Ω_seq t) := by
      dsimp [Ω_seq, τ_bt]; exact accordBacktrackFbsSeq_succ S lam τ₀ β Ω₀ t
    have hbt_eq : accordBacktrackStepSize S lam τ₀ β (Ω_seq t) = τ_bt t := rfl
    obtain ⟨hcond, _, hle_init⟩ := accordBacktrackStepSize_spec hL_pos lam hτ₀ hβ₀ hβ₁ (Ω_seq t)
    have hsm := hcond.quadratic_upper_bound hSymm (hτ_pos t)
    rw [hbt_eq] at hle_init
    have hns := prox_step_descent S (hτ_pos t) hlam.le (hdom t)
    have hcoef : a ≤ 1 / (2 * τ_bt t) := by
      dsimp [a]; rw [← one_div]
      exact one_div_le_one_div_of_le (mul_pos zero_lt_two (hτ_pos t)) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hcoef
      (sq_nonneg (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm)
    have hhalf : 1 / (2 * τ_bt t) + 1 / (2 * τ_bt t) = 1 / τ_bt t := by
      have hne : τ_bt t ≠ 0 := (hτ_pos t).ne'; field_simp; ring
    have hhalf_sq :
        (1 / (2 * τ_bt t)) *
            (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm ^ 2 +
          (1 / (2 * τ_bt t)) *
            (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm ^ 2 =
        (1 / τ_bt t) * (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm ^ 2 := by
      rw [← add_mul, hhalf]
    rw [hsucc,
      ← accordSmoothPart_add_accordNonsmoothPart S lam (accordProxStep S lam (τ_bt t) (Ω_seq t)),
      ← accordSmoothPart_add_accordNonsmoothPart S lam (Ω_seq t)]
    linarith
  have hH2 : ∀ t, ∃ W, MemAccordObjSubdiff S lam (Ω_seq (t + 1)) W ∧
      W.frobNorm ≤ b * (Ω_seq (t + 1) - Ω_seq t).frobNorm := fun t ↦ by
    have hsucc : Ω_seq (t + 1) = accordProxStep S lam (τ_bt t) (Ω_seq t) := by
      dsimp [Ω_seq, τ_bt]; exact accordBacktrackFbsSeq_succ S lam τ₀ β Ω₀ t
    rw [hsucc]
    obtain ⟨_, hge_min, _⟩ := accordBacktrackStepSize_spec hL_pos lam hτ₀ hβ₀ hβ₁ (Ω_seq t)
    refine ⟨_, memAccordObjSubdiff_accordProxStep (hτ_pos t) hlam.le S (Ω_seq t), ?_⟩
    have htri := frobNorm_sub_le (accordProxStep S lam (τ_bt t) (Ω_seq t) * S - Ω_seq t * S)
      ((τ_bt t)⁻¹ • (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t))
    have hlip := frobNorm_accordSmoothGrad_sub_le S
      (accordProxStep S lam (τ_bt t) (Ω_seq t)) (Ω_seq t)
    have hsmul :
        ((τ_bt t)⁻¹ • (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t)).frobNorm =
        (1 / τ_bt t) * (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm := by
      rw [Matrix.frobNorm_smul, abs_of_pos (inv_pos.mpr (hτ_pos t)), one_div]
    have hinv : 1 / τ_bt t ≤ 1 / τ_min := one_div_le_one_div_of_le hτ_min_pos hge_min
    have hmul := mul_le_mul_of_nonneg_right hinv
      (Matrix.frobNorm_nonneg (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t))
    calc (accordProxStep S lam (τ_bt t) (Ω_seq t) * S - Ω_seq t * S -
            (τ_bt t)⁻¹ • (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t)).frobNorm
        ≤ (accordProxStep S lam (τ_bt t) (Ω_seq t) * S - Ω_seq t * S).frobNorm +
            ((τ_bt t)⁻¹ • (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t)).frobNorm := htri
      _ ≤ L * (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm +
            (1 / τ_bt t) * (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm := by
          rw [← hsmul]; exact add_le_add hlip le_rfl
      _ ≤ b * (accordProxStep S lam (τ_bt t) (Ω_seq t) - Ω_seq t).frobNorm := by
          dsimp [b]; linarith
  have hconv := abstract_fbs_convergence hSymm hPSD hlam hOpt hUniq hdom ha_pos hab hH1 hH2
  exact ⟨ΩHat, ⟨hOpt, hconv⟩, fun Ω' h' ↦ hUniq_est Ω' h'.1⟩

/-- Combined statement of global monotone convergence and linear complexity bounds for ACCORD-FBS
under both bounded prescribed step sizes and adaptive backtracking line search. -/
theorem accord_fbs_linear_convergence (hn : 1 ≤ n) {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : X ≠ 0) {lam : ℝ} (hlam : 0 < lam) (hGP : ColumnsInGeneralPosition X)
    {Ω₀ : Matrix (Fin p) (Fin p) ℝ} (hΩ₀ : Ω₀ ∈ accordDom p) :
    let S := TauCeti.sampleSecondMoment (fun k : Fin n ↦ X k)
    let L := Matrix.spectralNorm S
    let κ := accordErrorBoundConst S lam
    ∃! ΩHat : Matrix (Fin p) (Fin p) ℝ, IsAccordEstimator S lam ΩHat ∧
      (∀ (τ : ℕ → ℝ) (τ_low τ_high : ℝ),
        0 < τ_low → τ_low ≤ τ_high → τ_high < 2 / L →
        (∀ t : ℕ, τ t ∈ Set.Icc τ_low τ_high) →
        FbsLinearConvergenceProp S lam (1 / τ_high - L / 2)
          ((4 * κ * (1 / τ_low + L) ^ 2)⁻¹) (accordFbsSeq S lam τ Ω₀) ΩHat) ∧
      (∀ (τ₀ β : ℝ), 0 < τ₀ → 0 < β → β < 1 →
        FbsLinearConvergenceProp S lam ((2 * τ₀)⁻¹)
          ((4 * κ * (1 / min τ₀ (β / L) + L) ^ 2)⁻¹)
          (accordBacktrackFbsSeq S lam τ₀ β Ω₀) ΩHat) := by
  obtain ⟨ΩHat, hOpt, hUniq_est⟩ := accord_unique_of_columnsInGeneralPosition hn hlam hGP
  refine ⟨ΩHat, ⟨hOpt, fun τ τ_low τ_high hlow hle hhigh hmem ↦ ?_,
    fun τ₀ β hτ₀ hβ₀ hβ₁ ↦ ?_⟩, fun Ω' h' ↦ hUniq_est Ω' h'.1⟩
  · obtain ⟨Ω₁, ⟨hOpt₁, h1⟩, _⟩ := accord_fbs_linear_convergence_step_bounds hn hX hlam hGP
      hlow hle hhigh hmem hΩ₀
    rwa [hUniq_est Ω₁ hOpt₁] at h1
  · obtain ⟨Ω₂, ⟨hOpt₂, h2⟩, _⟩ := accord_fbs_linear_convergence_backtrack hn hX hlam hGP
      hτ₀ hβ₀ hβ₁ hΩ₀
    rwa [hUniq_est Ω₂ hOpt₂] at h2

/-- Joint non-vacuity witness for `accord_fbs_linear_convergence`,
`accord_fbs_linear_convergence_fixed`, and `accord_fbs_linear_convergence_backtrack`: at
`n = 1, p = 2, X = !![1, 2], λ = 1, Ω₀ = 1`, all hypotheses hold simultaneously together with the
linear-rate sublevel condition `accordObj S 1 Ω₀ ≤ (1 / 2) * S.trace + 1 * 2`. -/
theorem accord_fbs_linear_convergence_nonvacuity :
    let X : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let S := TauCeti.sampleSecondMoment (fun k : Fin 1 ↦ X k)
    let L := Matrix.spectralNorm S
    let κ := accordErrorBoundConst S 1
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    (1 : ℕ) ≤ 1 ∧ X ≠ 0 ∧ (0 : ℝ) < 1 ∧ ColumnsInGeneralPosition X ∧ Ω₀ ∈ accordDom 2 ∧
      0 < L ∧ 0 < κ ∧ accordObj S 1 Ω₀ ≤ (1 / 2 : ℝ) * S.trace + 1 * ((2 : ℕ) : ℝ) ∧
      (∃! ΩHat, IsAccordEstimator S 1 ΩHat ∧
        FbsLinearConvergenceProp S 1 ((2 * (1 : ℝ))⁻¹)
          ((4 * κ * (1 / min 1 ((1 / 2 : ℝ) / L) + L) ^ 2)⁻¹)
          (accordBacktrackFbsSeq S 1 1 (1 / 2) Ω₀) ΩHat) := by
  intro X S L κ Ω₀
  have hX : X ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [X] at h00
  have hGP : ColumnsInGeneralPosition X := by
    rw [columnsInGeneralPosition_def]
    intro k hk1 hkn idx s hs j hj sgn hsgn hmem
    have hk : k = 1 := by omega
    subst hk
    have hrange : (Set.range fun m : Fin 1 ↦ s m • fun r : Fin 1 ↦ X r (idx m)) =
        {s 0 • fun r : Fin 1 ↦ X r (idx 0)} := by
      ext v; simp [Fin.exists_fin_one, eq_comm]
    rw [hrange, AffineSubspace.affineSpan_singleton, AffineSubspace.mem_singleton_iff] at hmem
    have h0 := congr_fun hmem 0
    simp only [Pi.smul_apply, smul_eq_mul] at h0
    have hne : j ≠ idx 0 := fun heq ↦ hj ⟨0, heq.symm⟩
    have hi0 : idx 0 = 0 ∨ idx 0 = 1 := by
      have := (idx 0).isLt
      rcases eq_or_ne (idx 0) 0 with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext (by omega))
    have hij : (j = 0 ∧ idx 0 = 1) ∨ (j = 1 ∧ idx 0 = 0) := by
      fin_cases j <;> rcases hi0 with hid | hid <;> simp_all
    rcases hs 0 with hs0 | hs0 <;> rcases hsgn with hsgn1 | hsgn1 <;>
      rcases hij with ⟨rfl, hid⟩ | ⟨rfl, hid⟩ <;>
      simp [X, hs0, hsgn1, hid] at h0 <;> linarith
  have hΩ₀ : Ω₀ ∈ accordDom 2 := one_mem_accordDom 2
  have hL : 0 < L := spectralNorm_sampleSecondMoment_pos le_rfl hX
  have hκ : 0 < κ := accordErrorBoundConst_pos S 1
  have hObj : accordObj S 1 Ω₀ ≤ (1 / 2 : ℝ) * S.trace + 1 * ((2 : ℕ) : ℝ) :=
    (accordObj_one S 1).le
  obtain ⟨ΩHat, hMain, _⟩ :=
    accord_fbs_linear_convergence le_rfl hX one_pos hGP hΩ₀
  obtain ⟨Ωbt, hbt_spec, hbt_uniq⟩ :=
    accord_fbs_linear_convergence_backtrack le_rfl hX one_pos hGP one_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hΩ₀
  refine ⟨le_rfl, hX, one_pos, hGP, hΩ₀, hL, hκ, hObj,
    ⟨ΩHat, ⟨hMain.1, hMain.2.2 1 (1 / 2) one_pos (by norm_num) (by norm_num)⟩,
      fun Ω' h' ↦ (hbt_uniq Ω' h').trans
        (hbt_uniq ΩHat ⟨hMain.1, hMain.2.2 1 (1 / 2) one_pos (by norm_num) (by norm_num)⟩).symm⟩⟩

end LinearConvergence

end Papers.arxiv_2412_11554
