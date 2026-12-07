module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RelativeSizeDoikov

/-!
# Two-Stage Linear Convergence Under Relative Size (`2 ≤ s ≤ q`)

Re-exports `RelativeSizeDoikov`, and establishes Theorem 10 (`\label{th:linrate2}` via a discrete
crossing-step piecewise potential) for `RN`, `UN`, `GRLS`, and `GN` on `EuclideanSpace ℝ (Fin d)`
(`UN.tex`, `arXiv:2405.18926v2`).

## Main declarations

- `Papers.arxiv_2405_18926.linrate_two_lt_of_one_step_decrease`,
  `Papers.arxiv_2405_18926.linrate_two_eq_of_one_step_decrease`,
  `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.linrate_two_lt_rnSeq`,
  `Papers.arxiv_2405_18926.IsLocalHolderSmoothQ.linrate_two_lt_unSeq`,
  `Papers.arxiv_2405_18926.IsGRLSSeq.linrate_two_lt`,
  `Papers.arxiv_2405_18926.IsGreedyNewtonSeq.linrate_two_lt`.

## Formalization notes

- **Two-stage errors in `\label{th:linrate2}` (`UN.tex`, lines 1356, 1363, 1424)**:
  Requires `ε ≤ f_m^*`, corrects `(s / (s - 1)) ^ (s - 1)` inside the bracket to
  `((s - 1) / s) ^ (s - 1)`, and retains `+(q - 1)` in the `s = q` limit.
-/

public section

open Optimization Set
open scoped Gradient

namespace Papers.arxiv_2405_18926

/-! ### Theorem 10 (`\label{th:linrate2}`, `UN.tex`, lines 1350–1438) -/

section TheoremEight

variable {d : ℕ}

private lemma step_stage_one_bound {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k t : ℕ} {q M_q D c_scale : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (ht : t < k) (hft1 : 0 < f (x (t + 1)) - f x_star) :
    localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
        localDualNorm f (x t) (gradient f (x t)) ^ 2 ≤
      2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) * D ^ (q / (q - 1)) *
        (f (x t) - f (x (t + 1))) / (f (x t) - f x_star) ^ (q / (q - 1)) := by
  let c₅ := (1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))
  have hc₅ : 0 < c₅ := by dsimp [c₅]; positivity
  have hle := hdec.apply_succ_le hc₅.le ht
  let ft := f (x t) - f x_star; let gt := localDualNorm f (x t) (gradient f (x t))
  let ut := localDualNorm f (x t) (gradient f (x (t + 1)))
  have hft : 0 < ft := by dsimp [ft]; linarith
  have hdiam := hf.sub_min_le_diam_mul_localDualNorm hmin hD
    (hdec.mem_initialLevelSet hc₅.le ht.le)
  have hgt : 0 < gt := pos_of_mul_pos_right (lt_of_lt_of_le hft hdiam) hD.nonneg
  have hq1 : 0 < q - 1 := by linarith
  have hft_pow : ft ^ (q / (q - 1)) ≤ D ^ (q / (q - 1)) * gt ^ (q / (q - 1)) :=
    (Real.rpow_le_rpow hft.le hdiam (by positivity)).trans_eq (Real.mul_rpow hD.nonneg hgt.le)
  have hgt_split : gt ^ ((q - 2) / (q - 1)) * gt ^ (q / (q - 1)) = gt ^ 2 := by
    rw [← Real.rpow_add hgt, show (q - 2) / (q - 1) + q / (q - 1) = 2 by
      field_simp [hq1.ne']; ring, Real.rpow_two]
  have hmul := mul_le_mul_of_nonneg_left hft_pow (by positivity : 0 ≤ c₅ * (ut ^ 2 / gt ^ 2))
  have hlhs_eq : c₅ * (ut ^ 2 / gt ^ 2) * (D ^ (q / (q - 1)) * gt ^ (q / (q - 1))) =
      D ^ (q / (q - 1)) * (c₅ * (ut ^ 2 / gt ^ ((q - 2) / (q - 1)))) := by
    have hgt_q : gt ^ ((q - 2) / (q - 1)) ≠ 0 := (Real.rpow_pos_of_pos hgt _).ne'
    have hgt_inv : gt ^ (q / (q - 1)) / gt ^ 2 = 1 / gt ^ ((q - 2) / (q - 1)) := by
      rw [div_eq_div_iff (sq_pos_of_pos hgt).ne' hgt_q, one_mul, mul_comm, hgt_split]
    calc _ = D ^ (q / (q - 1)) * (c₅ * (ut ^ 2 * (gt ^ (q / (q - 1)) / gt ^ 2))) := by ring
      _ = _ := by rw [hgt_inv]; ring
  have hchain : (ut ^ 2 / gt ^ 2) * (c₅ * ft ^ (q / (q - 1))) ≤
      D ^ (q / (q - 1)) * (f (x t) - f (x (t + 1))) :=
    (le_of_eq (by ring)).trans (hmul.trans (hlhs_eq ▸
      mul_le_mul_of_nonneg_left (hdec.le_sub ht) (Real.rpow_nonneg hD.nonneg _)))
  have hdiv := (le_div_iff₀ (mul_pos hc₅ (Real.rpow_pos_of_pos hft (q / (q - 1))))).mpr hchain
  refine hdiv.trans_eq ?_
  have hc₅_inv : c₅⁻¹ = 2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) := by
    dsimp [c₅]; rw [mul_inv, one_div, inv_inv, one_div, Real.inv_rpow (by positivity), inv_inv]
  rw [div_eq_mul_inv _ (c₅ * _), mul_inv, ← hc₅_inv]; dsimp [ft]; ring

private lemma sub_div_rpow_le_inv_sub {q a b' : ℝ} (hq : 2 ≤ q) (ha : 0 < a) (hab : a ≤ b') :
    (b' - a) / b' ^ (q / (q - 1)) ≤ (q - 1) * (a ^ (-(1 / (q - 1))) - b' ^ (-(1 / (q - 1)))) := by
  have hq1 : 0 < q - 1 := by linarith
  let β := 1 / (q - 1)
  have hβ : 0 < β := div_pos one_pos hq1; have hb' := lt_of_lt_of_le ha hab
  have haβ := Real.rpow_pos_of_pos ha β; have hbβ := Real.rpow_pos_of_pos hb' β
  have hconc := rpow_sub_rpow_ge_of_pos ⟨hβ.le, (div_le_one hq1).mpr (by linarith)⟩ ha.le hb'
  have hb_split : b' ^ (1 - β) * b' ^ β = b' := by
    rw [← Real.rpow_add hb', sub_add_cancel, Real.rpow_one]
  have hdiv := div_le_div_of_nonneg_right hconc (mul_pos haβ hbβ).le
  have hlhs : (β / b' ^ (1 - β) * (b' - a)) / (a ^ β * b' ^ β) = β * (b' - a) / (b' * a ^ β) := by
    have hb1β : b' ^ (1 - β) ≠ 0 := (Real.rpow_pos_of_pos hb' _).ne'
    calc (β / b' ^ (1 - β) * (b' - a)) / (a ^ β * b' ^ β)
        = (β * (b' - a)) / (a ^ β * (b' ^ (1 - β) * b' ^ β)) := by
          field_simp [hb1β, haβ.ne', hbβ.ne']
      _ = β * (b' - a) / (b' * a ^ β) := by rw [hb_split]; ring
  have hpow : b' * a ^ β ≤ b' ^ (q / (q - 1)) := by
    calc b' * a ^ β ≤ b' * b' ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.le hab hβ.le) hb'.le
      _ = b' ^ (1 : ℝ) * b' ^ β := by rw [Real.rpow_one]
      _ = b' ^ (1 + β) := (Real.rpow_add hb' 1 β).symm
      _ = b' ^ (q / (q - 1)) := by congr 1; dsimp [β]; field_simp [hq1.ne']; ring
  have h1 := (div_le_div_of_nonneg_left (mul_nonneg hβ.le (sub_nonneg.mpr hab))
    (mul_pos hb' haβ) hpow).trans (hlhs ▸ hdiv)
  rw [show (b' ^ β - a ^ β) / (a ^ β * b' ^ β) = a ^ (-β) - b' ^ (-β) by
    rw [Real.rpow_neg ha.le, Real.rpow_neg hb'.le]; field_simp [haβ.ne', hbβ.ne']] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 hq1.le
  rwa [mul_div_assoc', ← mul_assoc (q - 1) β,
    show (q - 1) * β = 1 by dsimp [β]; field_simp [hq1.ne'], one_mul] at hmul

private lemma stage_one_step_of_gt_b {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x : ℕ → EuclideanSpace ℝ (Fin d)}
    {x_star : EuclideanSpace ℝ (Fin d)} {k t : ℕ} {q M_q D c_scale b c₂ : ℝ}
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (ht : t < k) (hb_pos : 0 < b) (hb_ft : b < f (x t) - f x_star)
    (hft1_pos : 0 < f (x (t + 1)) - f x_star)
    (hcross : 2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) * D ^ (q / (q - 1)) *
        b ^ (-(1 / (q - 1))) = c₂ * b) :
    let K₁ := 2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) * D ^ (q / (q - 1))
    let A₁ := (q - 1) * K₁
    localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
        localDualNorm f (x t) (gradient f (x t)) ^ 2 ≤
      if b < f (x (t + 1)) - f x_star then
        A₁ * ((f (x (t + 1)) - f x_star) ^ (-(1 / (q - 1))) -
          (f (x t) - f x_star) ^ (-(1 / (q - 1))))
      else
        A₁ * (b ^ (-(1 / (q - 1))) - (f (x t) - f x_star) ^ (-(1 / (q - 1)))) +
          c₂ * (b - (f (x (t + 1)) - f x_star)) := by
  intro K₁ A₁
  have hq1 : 0 < q - 1 := by linarith
  have hD_nn := hD.nonneg; have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  let ft := f (x t) - f x_star; let ft1 := f (x (t + 1)) - f x_star
  have hle : ft1 ≤ ft := by
    have := hdec.apply_succ_le (by positivity) ht; dsimp [ft, ft1]; linarith
  have h1 : localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
      localDualNorm f (x t) (gradient f (x t)) ^ 2 ≤ K₁ * (ft - ft1) / ft ^ (q / (q - 1)) :=
    (step_stage_one_bound hf hmin hD hq hM hc hdec ht hft1_pos).trans_eq
      (by dsimp [K₁, ft, ft1]; ring)
  split_ifs with hb_ft1
  · have hm := mul_le_mul_of_nonneg_left (sub_div_rpow_le_inv_sub hq hft1_pos hle) hK₁
    exact h1.trans (le_trans (le_of_eq (by ring)) (hm.trans_eq (by dsimp [A₁, ft, ft1]; ring)))
  · have hft1_le : ft1 ≤ b := not_lt.mp hb_ft1
    have hsub1 := mul_le_mul_of_nonneg_left (sub_div_rpow_le_inv_sub hq hb_pos hb_ft.le) hK₁
    have hcross_le : K₁ / ft ^ (q / (q - 1)) ≤ c₂ := by
      have h1' := div_le_div_of_nonneg_left hK₁ (Real.rpow_pos_of_pos hb_pos _)
        (Real.rpow_le_rpow hb_pos.le hb_ft.le (by positivity : 0 ≤ q / (q - 1)))
      refine h1'.trans_eq ?_
      have hbq : b ^ (q / (q - 1)) = b ^ (1 / (q - 1)) * b := by
        rw [← Real.rpow_add_one hb_pos.ne']; congr 1; field_simp [hq1.ne']; ring
      have hinv : K₁ / b ^ (q / (q - 1)) = (K₁ * b ^ (-(1 / (q - 1)))) / b := by
        rw [hbq, Real.rpow_neg hb_pos.le]
        field_simp [hb_pos.ne', (Real.rpow_pos_of_pos hb_pos _).ne']
      rw [hinv, hcross, mul_div_cancel_right₀ _ hb_pos.ne']
    have hsplit : K₁ * (ft - ft1) / ft ^ (q / (q - 1)) =
        K₁ * (ft - b) / ft ^ (q / (q - 1)) + (K₁ / ft ^ (q / (q - 1))) * (b - ft1) := by ring
    have h2nd := mul_le_mul_of_nonneg_right hcross_le (sub_nonneg.mpr hft1_le)
    have hfirst : K₁ * (ft - b) / ft ^ (q / (q - 1)) ≤
        A₁ * (b ^ (-(1 / (q - 1))) - ft ^ (-(1 / (q - 1)))) :=
      (le_of_eq (by ring)).trans (hsub1.trans_eq (by dsimp [A₁]; ring))
    refine h1.trans ?_; rw [hsplit]; linarith

private lemma linrate_two_from_potential {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {γ ε δ : ℝ} (Φ : ℝ → ℝ) (U_hi U_lo : ℝ)
    (hγ : HasBoundedHessianChange f x γ) (hε : 0 < ε) (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t)))
    (hU : 0 ≤ U_hi - U_lo)
    (hΦ_up : 0 < f (x 0) - f x_star → Φ (f (x 0) - f x_star) ≤ U_hi)
    (hΦ_lo : U_lo ≤ Φ (f (x k) - f x_star))
    (hstep : ∀ t < k, localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
        localDualNorm f (x t) (gradient f (x t)) ^ 2 ≤
      Φ (f (x t) - f x_star) - Φ (f (x (t + 1)) - f x_star)) :
    (k : ℝ) ≤
      γ⁻¹ * (U_hi - U_lo) + 2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) := by
  have hγ_pos := hγ.pos; have hg₀ := hδ.trans_le (hg_ge 0 (Nat.zero_le k))
  have hlog_nn : 0 ≤ Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) :=
    Real.log_nonneg ((one_le_div hδ).mpr (hg_ge 0 (Nat.zero_le k)))
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Nat.cast_zero]; positivity
  · have hsum_upper : ∑ t ∈ Finset.range k, localDualNorm f (x t) (gradient f (x (t + 1))) ^ 2 /
        localDualNorm f (x t) (gradient f (x t)) ^ 2 ≤ U_hi - U_lo := by
      calc _ ≤ ∑ t ∈ Finset.range k, (Φ (f (x t) - f x_star) - Φ (f (x (t + 1)) - f x_star)) :=
            Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
        _ = Φ (f (x 0) - f x_star) - Φ (f (x k) - f x_star) :=
            Finset.sum_range_sub' (fun t ↦ Φ (f (x t) - f x_star)) k
        _ ≤ U_hi - U_lo := sub_le_sub (hΦ_up (hε.trans_le (hft 0 (Nat.zero_le k)))) hΦ_lo
    have hg_pos : ∀ t ≤ k, 0 < localDualNorm f (x t) (gradient f (x t)) :=
      fun t ht ↦ hδ.trans_le (hg_ge t ht)
    have hsum_lower := sum_dualNorm_ratio_ge_sub_two_mul_log hk_pos hγ hg_pos
    have hlog_le := Real.log_le_log (div_pos hg₀ (hg_pos k le_rfl))
      (div_le_div_of_nonneg_left hg₀.le hδ (hg_ge k le_rfl))
    have hlin : (k : ℝ) - 2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) ≤
        (k : ℝ) - 2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) /
          localDualNorm f (x k) (gradient f (x k))) := by linarith
    have hchain := (mul_le_mul_of_nonneg_left hlin hγ_pos.le).trans (hsum_lower.trans hsum_upper)
    have hdiv := div_le_div_of_nonneg_right hchain hγ_pos.le
    rw [mul_div_cancel_left₀ _ hγ_pos.ne', div_eq_mul_inv _ γ, mul_comm _ γ⁻¹] at hdiv; linarith

/-- Repaired Theorem 10 (`\label{th:linrate2}`, `2 ≤ s < q`, `UN.tex`, lines 1355–1358) via a
discrete crossing-step piecewise potential, with `γ⁻¹`, `ε ≤ f_m^*`, and
`((s - 1) / s) ^ (s - 1)`. -/
theorem linrate_two_lt_of_one_step_decrease {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q s V D D_s c_scale γ ε δ : ℝ}
    (hf : HasPosDefHessian f) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D) (hrel : HasBoundedRelativeSize f (x 0) s V D_s)
    (hγ : HasBoundedHessianChange f x γ) (hq : 2 ≤ q) (hsq : s < q)
    (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold s V D D_s)
    (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_scale * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) := by
  have hs := hrel.s_ge_two
  have hq1 : 0 < q - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hqs_pos : 0 < q - s := sub_pos.mpr hsq
  have hf_pos : ∀ t ≤ k, 0 < f (x t) - f x_star := fun t ht ↦ hε.trans_le (hft t ht)
  obtain ⟨hV, hDs, hD_pos, -⟩ := pos_of_sub_min_pos hf hmin hD hrel
    (hdec.mem_initialLevelSet (by positivity) (Nat.zero_le k)) (hf_pos 0 (Nat.zero_le k))
  let b := linrateThreshold s V D D_s; let ω := relRateConst q s V M_q D_s c_scale
  let γ_hat := relRateExp q s
  let K₁ := 2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) * D ^ (q / (q - 1))
  let A₁ := (q - 1) * K₁; let A₂ := 1 / (ω * (1 - γ_hat))
  let U := 2 * c_scale * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
    (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1))
  have hb : 0 < b := linrateThreshold_pos hs hV hD_pos hDs
  have hω : 0 < ω := relRateConst_pos hs hV hM hDs hc
  have h1γ : 0 < 1 - γ_hat := by
    dsimp [γ_hat]; rw [one_sub_relRateExp (by linarith) hs0.ne']; positivity
  have hA₁ : 0 < A₁ := by dsimp [A₁, K₁]; positivity
  have hA₂ : 0 < A₂ := div_pos one_pos (mul_pos hω h1γ)
  obtain ⟨hcross₁, hcross₂⟩ := crossing_const_eq (c_scale := c_scale) hq hs hV hM hD_pos hDs
  change K₁ * b ^ (-(1 / (q - 1))) = U at hcross₁
  change (1 / ω) * b ^ (1 - γ_hat) = U at hcross₂
  have hcross_b : K₁ * b ^ (-(1 / (q - 1))) = ((1 / ω) / b ^ γ_hat) * b := by
    rw [hcross₁, ← hcross₂, show b ^ (1 - γ_hat) = b / b ^ γ_hat by
      rw [Real.rpow_sub hb, Real.rpow_one]]; ring
  let Φ : ℝ → ℝ := fun u ↦ if u ≤ b then A₂ * u ^ (1 - γ_hat)
    else A₂ * b ^ (1 - γ_hat) + A₁ * (b ^ (-(1 / (q - 1))) - u ^ (-(1 / (q - 1))))
  have hU_nn : 0 ≤ (A₂ * b ^ (1 - γ_hat) + A₁ * b ^ (-(1 / (q - 1)))) - A₂ * ε ^ (1 - γ_hat) := by
    have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hε_le h1γ.le) hA₂.le
    linarith [mul_nonneg hA₁.le (Real.rpow_nonneg hb.le (-(1 / (q - 1))))]
  have hlin := linrate_two_from_potential Φ _ _ hγ hε hft hδ hg_ge hU_nn
    (fun hu ↦ by
      dsimp [Φ]; split_ifs with hub
      · linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le hub h1γ.le) hA₂.le,
          mul_nonneg hA₁.le (Real.rpow_nonneg hb.le (-(1 / (q - 1))))]
      · linarith [mul_pos hA₁ (Real.rpow_pos_of_pos hu (-(1 / (q - 1))))])
    (by
      dsimp [Φ]; split_ifs with hub
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le (hft k le_rfl) h1γ.le) hA₂.le
      · have hu_gt := not_le.mp hub
        have hsub_nn : 0 ≤ b ^ (-(1 / (q - 1))) - (f (x k) - f x_star) ^ (-(1 / (q - 1))) := by
          rw [Real.rpow_neg hb.le, Real.rpow_neg (hb.trans hu_gt).le]
          exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos hb _)
            (Real.rpow_le_rpow hb.le hu_gt.le (by positivity)))
        linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε.le hε_le h1γ.le) hA₂.le,
          mul_nonneg hA₁.le hsub_nn])
    (fun t ht ↦ by
      have hft1 := hf_pos (t + 1) ht
      rcases le_or_gt (f (x t) - f x_star) b with hft_le | hb_lt_ft
      · have hle : f (x (t + 1)) - f x_star ≤ f (x t) - f x_star := by
          linarith [hdec.apply_succ_le (by positivity) ht]
        have hdiv := div_le_div_of_nonneg_right
          (hf.strictly_one_step_of_lt hmin hrel hq hsq hM hc hdec ht hft1) hω.le
        rw [mul_div_cancel_left₀ _ hω.ne'] at hdiv
        dsimp [Φ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hft_le h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hle.trans hft_le) h)]
        exact hdiv.trans_eq (by dsimp [A₂, γ_hat]; field_simp [hω.ne', h1γ.ne'])
      · have hst := stage_one_step_of_gt_b hf hmin hD hq hM hc hdec ht hb hb_lt_ft hft1 hcross_b
        dsimp [Φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hb_lt_ft))]
        split_ifs at hst with hb_ft1
        · refine hst.trans_eq ?_
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hb_ft1))]; ring
        · have hft1_le := not_lt.mp hb_ft1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hft1_le h)]
          have hconc := rpow_sub_rpow_ge_of_pos
            ⟨h1γ.le, by dsimp [γ_hat]; linarith [relRateExp_pos hq hs]⟩ hft1.le hb
          rw [show 1 - (1 - γ_hat) = γ_hat by ring] at hconc
          have hsub2 := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hconc h1γ.le) (div_nonneg one_pos.le hω.le)
          have heq1 : (1 / ω) * ((1 - γ_hat) / b ^ γ_hat * (b - (f (x (t + 1)) - f x_star)) /
              (1 - γ_hat)) = (1 / ω) / b ^ γ_hat * (b - (f (x (t + 1)) - f x_star)) := by
            field_simp [h1γ.ne']
          have heq2 : (1 / ω) * ((b ^ (1 - γ_hat) - (f (x (t + 1)) - f x_star) ^ (1 - γ_hat)) /
              (1 - γ_hat)) =
              A₂ * b ^ (1 - γ_hat) - A₂ * (f (x (t + 1)) - f x_star) ^ (1 - γ_hat) := by
            dsimp [A₂]; field_simp [hω.ne', h1γ.ne']
          rw [heq1, heq2] at hsub2; linarith)
  have hinv1γ : 1 / (1 - γ_hat) = s * (q - 1) / (q - s) := by
    dsimp [γ_hat]; rw [one_sub_relRateExp (by linarith) hs0.ne', one_div_div]; ring
  have hA₂b : A₂ * b ^ (1 - γ_hat) = (s * (q - 1) / (q - s)) * U := by
    rw [show A₂ * b ^ (1 - γ_hat) = (1 / (1 - γ_hat)) * ((1 / ω) * b ^ (1 - γ_hat)) by
      dsimp [A₂]; field_simp [hω.ne', h1γ.ne'], hinv1γ, hcross₂]
  have hA₁b : A₁ * b ^ (-(1 / (q - 1))) = (q - 1) * U := by dsimp [A₁]; rw [mul_assoc, hcross₁]
  have hε_ratio : A₂ * ε ^ (1 - γ_hat) = (s * (q - 1) / (q - s)) * U * (ε / b) ^ (1 - γ_hat) := by
    rw [show ε ^ (1 - γ_hat) = b ^ (1 - γ_hat) * (ε / b) ^ (1 - γ_hat) by
      rw [← Real.mul_rpow hb.le (div_nonneg hε.le hb.le), mul_div_cancel₀ _ hb.ne'],
      ← mul_assoc, hA₂b]
  have hεb : ε / b = ((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s) := by
    dsimp [b]; rw [div_linrateThreshold hs]; ring
  have hexp : 1 - γ_hat = (q - s) / (s * (q - 1)) := by
    dsimp [γ_hat]; rw [one_sub_relRateExp (by linarith) hs0.ne']; ring
  have hrhs_eq :
      γ⁻¹ * ((A₂ * b ^ (1 - γ_hat) + A₁ * b ^ (-(1 / (q - 1)))) - A₂ * ε ^ (1 - γ_hat)) =
      2 * γ⁻¹ * c_scale * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
        (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
        (1 - (s / q) * (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^
          ((q - s) / (s * (q - 1)))) := by
    rw [hA₂b, hA₁b, hε_ratio, hεb, hexp]; dsimp [U]; field_simp [hs0.ne', hqs_pos.ne']; ring
  linarith [hlin, hrhs_eq]

/-- Repaired Theorem 10 (`\label{th:linrate2}`, `s = q` limit, `UN.tex`, lines 1360–1364) with
`γ⁻¹`, `ε ≤ f_m^*`, and the retained Stage-1 constant `+ (q - 1)`. -/
theorem linrate_two_eq_of_one_step_decrease {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q V D D_q c_scale γ ε δ : ℝ}
    (hf : HasPosDefHessian f) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f (x 0) D) (hrel : HasBoundedRelativeSize f (x 0) q V D_q)
    (hγ : HasBoundedHessianChange f x γ) (hq : 2 ≤ q) (hM : 0 < M_q) (hc : 0 < c_scale)
    (hdec : HasOneStepDecreaseUpTo f x k q ((1 / (2 * c_scale)) * (1 / (9 * M_q)) ^ (1 / (q - 1))))
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold q V D D_q)
    (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_scale * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          ((q - 1) + Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hf_pos : ∀ t ≤ k, 0 < f (x t) - f x_star := fun t ht ↦ hε.trans_le (hft t ht)
  obtain ⟨hV, hDq, hD_pos, -⟩ := pos_of_sub_min_pos hf hmin hD hrel
    (hdec.mem_initialLevelSet (by positivity) (Nat.zero_le k)) (hf_pos 0 (Nat.zero_le k))
  let b := linrateThreshold q V D D_q; let ω := relRateConst q q V M_q D_q c_scale
  let K₁ := 2 * c_scale * (9 * M_q) ^ (1 / (q - 1)) * D ^ (q / (q - 1)); let A₁ := (q - 1) * K₁
  have hb : 0 < b := linrateThreshold_pos hq hV hD_pos hDq
  have hω : 0 < ω := relRateConst_pos hq hV hM hDq hc
  have hA₁ : 0 < A₁ := by dsimp [A₁, K₁]; positivity
  obtain ⟨hcross₁, hcross₂⟩ := crossing_const_eq (c_scale := c_scale) hq hq hV hM hD_pos hDq
  rw [relRateExp_self (by linarith) hq0.ne', sub_self, Real.rpow_zero, mul_one] at hcross₂
  have hK₁_b : K₁ * b ^ (-(1 / (q - 1))) = 1 / ω := hcross₁.trans hcross₂.symm
  have hcross_b : K₁ * b ^ (-(1 / (q - 1))) = ((1 / ω) / b) * b := by
    rw [hK₁_b, div_mul_cancel₀ _ hb.ne']
  let Φ : ℝ → ℝ := fun u ↦ if u ≤ b then (1 / ω) * Real.log (u / b)
    else A₁ * (b ^ (-(1 / (q - 1))) - u ^ (-(1 / (q - 1))))
  have hU_nn : 0 ≤ A₁ * b ^ (-(1 / (q - 1))) - (1 / ω) * Real.log (ε / b) := by
    have h1 := mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hω.le)
      (Real.log_nonpos (div_pos hε hb).le ((div_le_one hb).mpr hε_le))
    linarith [mul_nonneg hA₁.le (Real.rpow_nonneg hb.le (-(1 / (q - 1))))]
  have hlin := linrate_two_from_potential Φ _ _ hγ hε hft hδ hg_ge hU_nn
    (fun hu ↦ by
      dsimp [Φ]; split_ifs with hub
      · have hlog_le0 := mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hω.le)
          (Real.log_nonpos (div_pos hu hb).le ((div_le_one hb).mpr hub))
        linarith [mul_pos hA₁ (Real.rpow_pos_of_pos hb (-(1 / (q - 1))))]
      · linarith [mul_pos hA₁ (Real.rpow_pos_of_pos hu (-(1 / (q - 1))))])
    (by
      dsimp [Φ]; split_ifs with hub
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hε hb)
          (div_le_div_of_nonneg_right (hft k le_rfl) hb.le)) (one_div_nonneg.mpr hω.le)
      · have h1 := mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hω.le)
          (Real.log_nonpos (div_pos hε hb).le ((div_le_one hb).mpr hε_le))
        have hu_gt := not_le.mp hub
        have hsub_nn : 0 ≤ b ^ (-(1 / (q - 1))) - (f (x k) - f x_star) ^ (-(1 / (q - 1))) := by
          rw [Real.rpow_neg hb.le, Real.rpow_neg (hb.trans hu_gt).le]
          exact sub_nonneg.mpr (inv_anti₀ (Real.rpow_pos_of_pos hb _)
            (Real.rpow_le_rpow hb.le hu_gt.le (by positivity)))
        linarith [mul_nonneg hA₁.le hsub_nn])
    (fun t ht ↦ by
      have hft_pos := hf_pos t ht.le; have hft1 := hf_pos (t + 1) ht
      rcases le_or_gt (f (x t) - f x_star) b with hft_le | hb_lt_ft
      · have hle : f (x (t + 1)) - f x_star ≤ f (x t) - f x_star := by
          linarith [hdec.apply_succ_le (by positivity) ht]
        have hdiv := div_le_div_of_nonneg_right
          (hf.strictly_one_step_of_eq hmin hrel hq hM hc hdec ht hft1) hω.le
        rw [mul_div_cancel_left₀ _ hω.ne'] at hdiv
        dsimp [Φ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hft_le h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (hle.trans hft_le) h)]
        refine hdiv.trans_eq ?_
        rw [div_eq_mul_inv _ ω, mul_comm _ ω⁻¹, ← one_div, ← mul_sub,
          Real.log_div hft_pos.ne' hft1.ne', Real.log_div hft_pos.ne' hb.ne',
          Real.log_div hft1.ne' hb.ne']; ring
      · have hst := stage_one_step_of_gt_b hf hmin hD hq hM hc hdec ht hb hb_lt_ft hft1 hcross_b
        dsimp [Φ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hb_lt_ft))]
        split_ifs at hst with hb_ft1
        · refine hst.trans_eq ?_
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hb_ft1))]; ring
        · have hft1_le := not_lt.mp hb_ft1
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hft1_le h)]
          have hlog := Real.log_le_sub_one_of_pos (div_pos hft1 hb)
          have hlog_neg : (b - (f (x (t + 1)) - f x_star)) / b ≤
              Real.log (b / (f (x (t + 1)) - f x_star)) := by
            rw [← inv_div (f (x (t + 1)) - f x_star) b, Real.log_inv,
              show (b - (f (x (t + 1)) - f x_star)) / b =
                1 - (f (x (t + 1)) - f x_star) / b by field_simp [hb.ne']]; linarith
          have hsub2 := mul_le_mul_of_nonneg_left hlog_neg (one_div_nonneg.mpr hω.le)
          have hneg_log : (1 / ω) * Real.log (b / (f (x (t + 1)) - f x_star)) =
              -(1 / ω * Real.log ((f (x (t + 1)) - f x_star) / b)) := by
            rw [← inv_div (f (x (t + 1)) - f x_star) b, Real.log_inv]; ring
          rw [show (1 / ω) / b * (b - (f (x (t + 1)) - f x_star)) =
            (1 / ω) * ((b - (f (x (t + 1)) - f x_star)) / b) by ring] at hst
          linarith [hst, hsub2, hneg_log])
  have hω_inv := inv_relRateConst_eq (q := q) (s := q) (M_q := M_q) (D_s := D_q)
    (c_scale := c_scale) hq hV hM.le hDq.le
  rw [relRateExp_self (by linarith) hq0.ne', Real.rpow_one, div_self hq0.ne',
    Real.rpow_one] at hω_inv
  have hrhs_eq : γ⁻¹ * (A₁ * b ^ (-(1 / (q - 1))) - (1 / ω) * Real.log (ε / b)) =
      2 * γ⁻¹ * c_scale * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
        ((q - 1) + Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)))) := by
    rw [show A₁ * b ^ (-(1 / (q - 1))) = (1 / ω) * (q - 1) by
        dsimp [A₁]; rw [mul_assoc, hK₁_b]; ring,
      sub_eq_add_neg, show -(1 / ω * Real.log (ε / b)) = 1 / ω * Real.log (b / ε) by
        rw [← inv_div b ε, Real.log_inv]; ring,
      ← mul_add, hω_inv, show b / ε = (q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)) by
        dsimp [b]; rw [linrateThreshold_def]; ring]; ring
  linarith [hlin, hrhs_eq]

/-- Theorem 10 (`\label{th:linrate2}`, `2 ≤ s < q`) for Root Newton (`rnSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_two_lt_rnSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q s V D D_s γ ε δ : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ s V D_s)
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ) (hsq : s < q)
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold s V D D_s)
    (hft : ∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) (hδ : 0 < δ)
    (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (rnSeq f q M_q x₀ t) (gradient f (rnSeq f q M_q x₀ t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) := by
  simpa only [rnSeq_zero, mul_one] using linrate_two_lt_of_one_step_decrease hf.hasPosDefHessian
    hmin (by simpa [rnSeq_zero] using hD) (by simpa [rnSeq_zero] using hrel) hγ hf.q_ge_two hsq hM
    one_pos (by simpa using (hf.hasOneStepDecrease_rnSeq hM x₀).upTo k) hε hε_le hft hδ hg_ge

/-- Theorem 10 (`\label{th:linrate2}`, `s = q` limit) for Root Newton (`rnSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_two_eq_rnSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q V D D_q γ ε δ : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ q V D_q)
    (hγ : HasBoundedHessianChange f (rnSeq f q M_q x₀) γ)
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold q V D D_q)
    (hft : ∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) (hδ : 0 < δ)
    (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (rnSeq f q M_q x₀ t) (gradient f (rnSeq f q M_q x₀ t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          ((q - 1) + Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) := by
  simpa only [rnSeq_zero, mul_one] using linrate_two_eq_of_one_step_decrease hf.hasPosDefHessian
    hmin (by simpa [rnSeq_zero] using hD) (by simpa [rnSeq_zero] using hrel) hγ hf.q_ge_two hM
    one_pos (by simpa using (hf.hasOneStepDecrease_rnSeq hM x₀).upTo k) hε hε_le hft hδ hg_ge

/-- Theorem 10 (`\label{th:linrate2}`, `2 ≤ s < q`) for Universal Backtracking (`unSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_two_lt_unSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q β c σ₀ s V D D_s γ ε δ : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ s V D_s)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ) (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀) (hc_gt : 1 < c)
    (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c) (hsq : s < q)
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold s V D D_s)
    (hft : ∀ t ≤ k, ε ≤ f (unSeq f β c x₀ σ₀ t) - f x_star) (hδ : 0 < δ)
    (hg_ge : ∀ t ≤ k,
      δ ≤ localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) := by
  simpa only [unSeq_zero] using linrate_two_lt_of_one_step_decrease hf.hasPosDefHessian hmin
    (by simpa [unSeq_zero] using hD) (by simpa [unSeq_zero] using hrel) hγ hf.q_ge_two hsq hM
    (zero_lt_one.trans hc_gt)
    ((hf.hasOneStepDecrease_unSeq hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge).upTo k) hε hε_le hft hδ hg_ge

/-- Theorem 10 (`\label{th:linrate2}`, `s = q` limit) for Universal Backtracking (`unSeq`). -/
theorem IsLocalHolderSmoothQ.linrate_two_eq_unSeq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {q M_q β c σ₀ V D D_q γ ε δ : ℝ} {x₀ x_star : EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q) (hmin : IsMinOn f Set.univ x_star)
    (hD : HasBoundedLevelSet f x₀ D) (hrel : HasBoundedRelativeSize f x₀ q V D_q)
    (hγ : HasBoundedHessianChange f (unSeq f β c x₀ σ₀) γ) (hβ : β ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hσ₀_pos : 0 < σ₀) (hσ₀_le : σ₀ ≤ universalParamAt f q M_q β x₀) (hc_gt : 1 < c)
    (hc_ge : (max 1 (2 / Real.sqrt γ)) ^ β ≤ c)
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold q V D D_q)
    (hft : ∀ t ≤ k, ε ≤ f (unSeq f β c x₀ σ₀ t) - f x_star) (hδ : 0 < δ)
    (hg_ge : ∀ t ≤ k,
      δ ≤ localDualNorm f (unSeq f β c x₀ σ₀ t) (gradient f (unSeq f β c x₀ σ₀ t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          ((q - 1) + Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) := by
  simpa only [unSeq_zero] using linrate_two_eq_of_one_step_decrease hf.hasPosDefHessian hmin
    (by simpa [unSeq_zero] using hD) (by simpa [unSeq_zero] using hrel) hγ hf.q_ge_two hM
    (zero_lt_one.trans hc_gt)
    ((hf.hasOneStepDecrease_unSeq hγ hβ hσ₀_pos hσ₀_le hc_gt hc_ge).upTo k) hε hε_le hft hδ hg_ge

/-- Theorem 10 (`\label{th:linrate2}`, `2 ≤ s < q`) for `GRLS` (`IsGRLSSeq`). -/
theorem IsGRLSSeq.linrate_two_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q s V D D_s γ ε δ : ℝ}
    (hseq : IsGRLSSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) s V D_s) (hγ : HasBoundedHessianChange f x γ)
    (hsq : s < q) (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold s V D D_s)
    (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) := by
  simpa only [mul_one] using linrate_two_lt_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel
    hγ hf.q_ge_two hsq hM one_pos (by simpa using (hseq.hasOneStepDecrease hf hM).upTo k) hε hε_le
    hft hδ hg_ge

/-- Theorem 10 (`\label{th:linrate2}`, `s = q` limit) for `GRLS` (`IsGRLSSeq`). -/
theorem IsGRLSSeq.linrate_two_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q V D D_q γ ε δ : ℝ}
    (hseq : IsGRLSSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) q V D_q) (hγ : HasBoundedHessianChange f x γ)
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold q V D D_q)
    (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          ((q - 1) + Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) := by
  simpa only [mul_one] using linrate_two_eq_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel
    hγ hf.q_ge_two hM one_pos (by simpa using (hseq.hasOneStepDecrease hf hM).upTo k) hε hε_le
    hft hδ hg_ge

/-- Remark on Theorem 10 (`\label{th:linrate2}`, `2 ≤ s < q`) for `GN` (`IsGreedyNewtonSeq`). -/
theorem IsGreedyNewtonSeq.linrate_two_lt {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q c_bar s V D D_s γ ε δ : ℝ}
    (hseq : IsGreedyNewtonSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) s V D_s) (hγ : HasBoundedHessianChange f x γ)
    (hsq : s < q) (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold s V D D_s)
    (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_bar ^ 2 * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) :=
  linrate_two_lt_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel hγ hf.q_ge_two hsq hM
    (sq_pos_of_pos (by linarith)) ((hseq.hasOneStepDecrease hf hM hc hgrad).upTo k)
    hε hε_le hft hδ hg_ge

/-- Remark on Theorem 10 (`\label{th:linrate2}`, `s = q` limit) for `GN` (`IsGreedyNewtonSeq`). -/
theorem IsGreedyNewtonSeq.linrate_two_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {x_star : EuclideanSpace ℝ (Fin d)}
    {k : ℕ} {q M_q c_bar V D D_q γ ε δ : ℝ}
    (hseq : IsGreedyNewtonSeq f x) (hf : IsLocalHolderSmoothQ f q M_q) (hM : 0 < M_q)
    (hc : 3 / 5 ≤ c_bar)
    (hgrad : ∀ t : ℕ, localDualNorm f (x t) (gradient f (x (t + 1))) ≤
      c_bar * localDualNorm f (x t) (gradient f (x t)))
    (hmin : IsMinOn f Set.univ x_star) (hD : HasBoundedLevelSet f (x 0) D)
    (hrel : HasBoundedRelativeSize f (x 0) q V D_q) (hγ : HasBoundedHessianChange f x γ)
    (hε : 0 < ε) (hε_le : ε ≤ linrateThreshold q V D D_q)
    (hft : ∀ t ≤ k, ε ≤ f (x t) - f x_star)
    (hδ : 0 < δ) (hg_ge : ∀ t ≤ k, δ ≤ localDualNorm f (x t) (gradient f (x t))) :
    (k : ℝ) ≤
      2 * γ⁻¹ * c_bar ^ 2 * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          ((q - 1) + Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε)))) +
        2 * Real.log (localDualNorm f (x 0) (gradient f (x 0)) / δ) :=
  linrate_two_eq_of_one_step_decrease hf.hasPosDefHessian hmin hD hrel hγ hf.q_ge_two hM
    (sq_pos_of_pos (by linarith)) ((hseq.hasOneStepDecrease hf hM hc hgrad).upTo k)
    hε hε_le hft hδ hg_ge

end TheoremEight

end Papers.arxiv_2405_18926
