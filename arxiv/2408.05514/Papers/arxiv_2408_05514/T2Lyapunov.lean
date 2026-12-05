module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.T2Moments

/-!
# First-Order U-Statistic Variance (`ψ₁`) and Lyapunov Fourth-Moment Bound (`T_{n,2}`)

Formalizes the asymptotic expansion of `ψ₁` in both stable-rank regimes (`lem:psi1`) and the
fourth-moment Lyapunov condition for the centered projection `h₁(x₁)` (`lem:4thmomentofh1`).

## Main declarations

* `tendsto_psi1_div_nu_one_pow_four_div_p`: large stable-rank bound `ψ₁ = o(ν₁⁴ / p)` (`lem:psi1`).
* `tendsto_psi1_smallRank`: small stable-rank limit `(ψ₁ - (4 ν₄ + 2 ν₂²)) / ν₂² → 0`
  (`lem:psi1`).
* `tendsto_h1Proj_fourth_moment_div`: fourth-moment Lyapunov condition
  `E[h₁(x₀)⁴] / (n * Var(h₁(x₀))²) → 0` (`lem:4thmomentofh1`).

## Source correspondence

Formalizes `lem:psi1` and `lem:4thmomentofh1` in
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

section T2Psi1AndLyapunov

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- Asymptotic bound for `ψ₁` in the large stable-rank regime: `ψ₁ = o(ν₁⁴ / p)` (`lem:psi1`). -/
theorem tendsto_psi1_div_nu_one_pow_four_div_p (h : IsEllipticalNullArray n p P S u ξ τ)
    (hlarge : Tendsto (fun k ↦ stableRank (S k) / √(p k : ℝ)) atTop atTop) :
    Tendsto (fun k ↦ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) /
      (nu (S k) 1 ^ 4 / (p k : ℝ))) atTop (𝓝 0) := by
  obtain ⟨hnu2_lim, hp_nu2_lim, hp_nu4_lim, _⟩ := tendsto_largeRank_nu_ratios h hlarge
  have hnu2_div : Tendsto (fun k ↦ nu (S k) 2 / nu (S k) 1 ^ 2) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √(nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hnu2_lim
    refine hsqrt.congr' (Eventually.of_forall fun k ↦ ?_)
    have hS := h.sigma_posSemidef k; have h2 := nu_nonneg hS 2
    dsimp only; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h2,
      show nu (S k) 1 ^ 4 = (nu (S k) 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hsqrt_p_nu2 : Tendsto (fun k ↦ √(p k : ℝ) * (nu (S k) 2 / nu (S k) 1 ^ 2)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun k ↦ √((p k : ℝ) * (nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hp_nu2_lim
    refine hsqrt.congr' (Eventually.of_forall fun k ↦ ?_)
    have hS := h.sigma_posSemidef k; have h2 := nu_nonneg hS 2
    dsimp only; rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq h2,
      show nu (S k) 1 ^ 4 = (nu (S k) 1 ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hnu13_p14 : Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) *
      (nu (S k) 1 * nu (S k) 3 / nu (S k) 1 ^ 4)) atTop (𝓝 0) := by
    have hp_m14 : Tendsto (fun k ↦ ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ *
        ((p k : ℝ) * (nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4))) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 4)).mul hp_nu2_lim
    refine squeeze_zero (fun k ↦ by
        have hS := h.sigma_posSemidef k
        have := nu_nonneg hS 3; have := nu_nonneg hS 1; positivity) (fun k ↦ ?_) hp_m14
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have h13 := nu_one_mul_nu_three_le_sqrt_mul_nu_two_sq (h.sigma_posSemidef k)
    have hsqrt_eq : (p k : ℝ) ^ (1 / 4 : ℝ) * √(p k : ℝ) =
        ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (p k : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have h1 : (p k : ℝ) ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = (p k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hp_pos]; norm_num
      have h2 : (p k : ℝ) ^ (1 / 2 : ℝ) * (p k : ℝ) ^ (1 / 2 : ℝ) = p k := by
        rw [← Real.rpow_add hp_pos]; norm_num
      field_simp [(Real.rpow_pos_of_pos hp_pos _).ne']; rw [sq, h1, h2]
    calc (p k : ℝ) ^ (1 / 4 : ℝ) * (nu (S k) 1 * nu (S k) 3 / nu (S k) 1 ^ 4)
        ≤ (p k : ℝ) ^ (1 / 4 : ℝ) * ((√(p k : ℝ) * nu (S k) 2 ^ 2) / nu (S k) 1 ^ 4) := by
          gcongr
      _ = ((p k : ℝ) ^ (1 / 4 : ℝ) * √(p k : ℝ)) * (nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4) := by ring
      _ = ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹ * ((p k : ℝ) * (nu (S k) 2 ^ 2 / nu (S k) 1 ^ 4)) := by
          rw [hsqrt_eq]; ring
  have hnu13_p : Tendsto (fun k ↦
      (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) *
      ((p k : ℝ) * (nu (S k) 1 * nu (S k) 3 / nu (S k) 1 ^ 4))) atTop (𝓝 0) := by
    have hdiff := ((tendsto_ellipticalRatio_sub_one h 3 (by decide)).sub
      (tendsto_ellipticalRatio_sub_one h 2 (by decide))).mul hnu13_p14
    rw [sub_self, zero_mul] at hdiff
    refine hdiff.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hp_split : (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = p k := by
      rw [← Real.rpow_add hp_pos]; norm_num
    dsimp only; conv_rhs => rw [← hp_split]
    ring
  have hp14_nu12 : Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) *
      (nu (S k) 2 / nu (S k) 1 ^ 2)) atTop (𝓝 0) := by
    have hinv := ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 4)).mul hsqrt_p_nu2)
    rw [zero_mul] at hinv
    refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have h14 : (p k : ℝ) ^ (1 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = √(p k : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp_pos]; norm_num
    dsimp only; rw [← h14]
    field_simp [(Real.rpow_pos_of_pos hp_pos _).ne']
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hr3 := tendsto_ellipticalRatio_one h 3 (by decide)
  have hr4 := tendsto_ellipticalRatio_one h 4 (by decide)
  have hvarA : Tendsto (fun k ↦ Var[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 2; P k] / (nu (S k) 1 ^ 4 / (p k : ℝ))) atTop (𝓝 0) := by
    have ht1 := (hr4.const_mul 48).mul hp_nu4_lim
    have ht2 := (hr4.const_mul 12).mul hp_nu2_lim
    have h34 : Tendsto (fun k ↦ 32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
        ((p k : ℝ) * (nu (S k) 1 * nu (S k) 3 / nu (S k) 1 ^ 4))) atTop (𝓝 0) := by
      have hd := (((tendsto_ellipticalRatio_sub_one h 3 (by decide)).sub
        (tendsto_ellipticalRatio_sub_one h 4 (by decide))).const_mul 32).mul hnu13_p14
      simp only [sub_self, mul_zero] at hd
      refine hd.congr' (Eventually.of_forall fun k ↦ ?_)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp_split : (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = p k := by
        rw [← Real.rpow_add hp_pos]; norm_num
      dsimp only; conv_rhs => rw [← hp_split]
      ring
    have hmid : Tendsto (fun k ↦ 12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
        ((p k : ℝ) * (nu (S k) 2 / nu (S k) 1 ^ 2))) atTop (𝓝 0) := by
      have hd := (tendsto_fourth_central_moment_mid h).mul hp14_nu12
      rw [zero_mul] at hd
      refine hd.congr' (Eventually.of_forall fun k ↦ ?_)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp_split : (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = p k := by
        rw [← Real.rpow_add hp_pos]; norm_num
      dsimp only; conv_rhs => rw [← hp_split]
      ring
    have hrem := tendsto_fourth_central_moment_rem h
    have hvarsig_sq : Tendsto (fun k ↦ (p k : ℝ) *
        (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2 / nu (S k) 1 ^ 4))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ √(p k : ℝ) *
          (varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 1 ^ 2)) atTop (𝓝 0) := by
        have hsqrt_r2 : Tendsto (fun k ↦ √(p k : ℝ) *
            (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)) atTop (𝓝 0) := by
          have hm := (tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).mul
            (tendsto_mul_ellipticalRatio_two_sub_one h)
          rw [zero_mul] at hm
          refine hm.congr' (Eventually.of_forall fun k ↦ ?_)
          have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
          have h12 : ((p k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = p k := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num
          dsimp only; rw [Real.sqrt_eq_rpow]
          field_simp [(Real.rpow_pos_of_pos hp_pos _).ne']; rw [h12]
        have hcomb := hsqrt_r2.add ((hr2.const_mul 2).mul hsqrt_p_nu2)
        rw [mul_zero, add_zero] at hcomb
        refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
        have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
        dsimp only; rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
        field_simp [hnu1.ne']; ring
      have h1_sq := h1.pow 2
      rw [zero_pow (by decide : 2 ≠ 0)] at h1_sq
      refine h1_sq.congr' (Eventually.of_forall fun k ↦ ?_)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      dsimp only; rw [mul_pow, div_pow, Real.sq_sqrt hp_pos.le,
        show (nu (S k) 1 ^ 2) ^ 2 = nu (S k) 1 ^ 4 by ring]
    simp only [mul_zero] at ht1 ht2
    have hcomb := ((((ht1.add ht2).sub h34).add hmid).sub hrem).sub hvarsig_sq
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu1_ne : nu (S k) 1 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1.ne'
    dsimp only
    rw [(psi1Param_exact_decomposition h k).2.1, integral_norm_sq_sub_trace_pow_four_obsVec h k]
    field_simp [hp_pos.ne', hnu1_ne]
  have hvarB : Tendsto (fun k ↦ Var[fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] /
      (nu (S k) 1 ^ 4 / (p k : ℝ))) atTop (𝓝 0) := by
    have ht1 := ((hr2.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul hp_nu2_lim)
    rw [sub_self, zero_mul] at ht1
    have ht2 := (hr2.const_mul 2).mul hp_nu4_lim
    rw [mul_zero] at ht2
    have hcomb := ht1.add ht2
    rw [add_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu1_ne : nu (S k) 1 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1.ne'
    dsimp only; rw [(psi1Param_exact_decomposition h k).2.2.1]
    field_simp [hp_pos.ne', hnu1_ne]
  have hcovAB : Tendsto (fun k ↦ cov[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 2, fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] /
      (nu (S k) 1 ^ 4 / (p k : ℝ))) atTop (𝓝 0) := by
    have ht1 := (hr3.const_mul 8).mul hp_nu4_lim
    have ht2 := hnu13_p.const_mul 4
    have ht3 := ((hr3.sub hr2).const_mul 2).mul hp_nu2_lim
    have ht4 : Tendsto (fun k ↦ (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2) *
        ((p k : ℝ) * (nu (S k) 2 / nu (S k) 1 ^ 2))) atTop (𝓝 0) := by
      have hp34 : Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2)) atTop (𝓝 0) := by
        have h31 := tendsto_ellipticalRatio_sub_one h 3 (by decide)
        have h21 := (tendsto_ellipticalRatio_sub_one h 2 (by decide)).const_mul 3
        have hc := h31.sub h21
        rw [mul_zero, sub_zero] at hc
        refine hc.congr' (Eventually.of_forall fun k ↦ by dsimp only; ring)
      have hm := hp34.mul hp14_nu12
      rw [zero_mul] at hm
      refine hm.congr' (Eventually.of_forall fun k ↦ ?_)
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp_split : (p k : ℝ) ^ (3 / 4 : ℝ) * (p k : ℝ) ^ (1 / 4 : ℝ) = p k := by
        rw [← Real.rpow_add hp_pos]; norm_num
      dsimp only; conv_rhs => rw [← hp_split]
      ring
    simp only [mul_zero, sub_self] at ht1 ht2 ht3
    have hcomb := ((ht1.add ht2).add ht3).add ht4
    simp only [add_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu1_ne : nu (S k) 1 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1.ne'
    dsimp only; rw [(psi1Param_exact_decomposition h k).2.2.2]
    field_simp [hp_pos.ne', hnu1_ne]
  obtain ⟨hc1, hc2⟩ := tendsto_c1_c2 h
  have hcomb := (((hc1.pow 2).mul hvarA).add ((hc2.pow 2).mul hvarB)).sub
    ((((hc1.const_mul 2).mul hc2)).mul hcovAB)
  simp only [mul_zero, add_zero, sub_zero] at hcomb
  refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only; rw [(psi1Param_exact_decomposition h k).1]; ring

/-- Asymptotic expansion for `ψ₁` in the small stable-rank regime (`lem:psi1`):
`(ψ₁ - (4 ν₄ + 2 ν₂²)) / ν₂² → 0` when `r(Σ) ≤ C √p`. -/
theorem tendsto_psi1_smallRank (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    Tendsto (fun k ↦ (psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
      (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2)) / nu (S k) 2 ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, hC_ev⟩ := hsmall
  obtain ⟨_, hbdd_r4, hsr_le, _, hsr_3⟩ := smallRank_nu_bounds h hC_ev
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hr3 := tendsto_ellipticalRatio_one h 3 (by decide)
  have hr4 := tendsto_ellipticalRatio_one h 4 (by decide)
  have hnu4_bdd : ∀ᶠ k in atTop, |nu (S k) 4 / nu (S k) 2 ^ 2| ≤ 1 :=
    Eventually.of_forall fun k ↦ by
      have hnu2_sq := nu_two_sq_pos h k
      rw [abs_of_nonneg (div_nonneg (nu_nonneg (h.sigma_posSemidef k) 4) hnu2_sq.le)]
      exact (div_le_one hnu2_sq).mpr (nu_four_le_nu_two_sq (h.sigma_posSemidef k))
  have hnu13_0 : Tendsto (fun k ↦ (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) *
      (nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
    have hdiff := ((tendsto_ellipticalRatio_sub_one h 3 (by decide)).sub
      (tendsto_ellipticalRatio_sub_one h 2 (by decide))).abs.mul
      ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (√C))
    rw [sub_self, abs_zero, mul_zero, zero_mul] at hdiff
    refine squeeze_zero_norm' ?_ hdiff
    filter_upwards [hsr_3] with k hk
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hp34 : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
    have hnu13 : 0 ≤ nu (S k) 1 * nu (S k) 3 :=
      mul_nonneg (nu_nonneg (h.sigma_posSemidef k) 1) (nu_nonneg (h.sigma_posSemidef k) 3)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hnu13 (sq_nonneg _)),
      show nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2 =
        (p k : ℝ) ^ (3 / 4 : ℝ) *
          (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) by
        field_simp [hp34.ne']]
    calc |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2| *
          ((p k : ℝ) ^ (3 / 4 : ℝ) *
            (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)))
        = |(p k : ℝ) ^ (3 / 4 : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1) -
            (p k : ℝ) ^ (3 / 4 : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
          (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) := by
          rw [← mul_sub, abs_mul, abs_of_pos hp34]; ring_nf
      _ ≤ |(p k : ℝ) ^ (3 / 4 : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1) -
            (p k : ℝ) ^ (3 / 4 : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
          (√C * ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          gcongr; exact hk.trans_eq (div_eq_mul_inv _ _)
  have hnu12_0 : Tendsto (fun k ↦ (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) *
      (nu (S k) 1 ^ 2 / nu (S k) 2)) atTop (𝓝 0) := by
    have hm := (tendsto_mul_ellipticalRatio_two_sub_one h).abs.mul
      ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C)
    rw [mul_zero, mul_zero] at hm
    refine squeeze_zero_norm' ?_ hm
    filter_upwards [hC_ev] with k hk
    have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
    have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    rw [stableRank_def, divOne_of_ne_zero hnu2.ne'] at hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hnu2.le)]
    have hr2_eq : |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| =
        |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| / (p k : ℝ) := by
      rw [abs_mul, abs_of_pos hp_pos, mul_div_cancel_left₀ _ hp_pos.ne']
    have h12 : √(p k : ℝ) / (p k : ℝ) = ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [Real.sqrt_eq_rpow]
      have hmul : ((p k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = p k := by
        rw [sq, ← Real.rpow_add hp_pos]; norm_num
      field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos _).ne']; exact hmul
    calc |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| *
          (nu (S k) 1 ^ 2 / nu (S k) 2)
        ≤ |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| * (C * √(p k : ℝ)) := by
          gcongr
      _ = |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
            (C * (√(p k : ℝ) / (p k : ℝ))) := by
          rw [hr2_eq]; ring
      _ = |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
            (C * ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
          rw [h12]
  have hvarA : Tendsto (fun k ↦ (Var[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 2; P k] - (48 * nu (S k) 4 + 8 * nu (S k) 2 ^ 2)) / nu (S k) 2 ^ 2)
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ 48 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1) *
        (nu (S k) 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
      have h0 := ((hr4.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 48).abs
      rw [sub_self, mul_zero, abs_zero] at h0
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hnu4_bdd] with k hk
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hk
    have ht2 : Tendsto (fun k ↦ 12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 - 1))
        atTop (𝓝 0) := by
      simpa [sub_self] using (hr4.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 12
    have h34 : Tendsto (fun k ↦ 32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
        (nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
      have hdiff_p34 : Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
          (32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))) atTop (𝓝 0) := by
        have h34' := ((tendsto_ellipticalRatio_sub_one h 3 (by decide)).sub
          (tendsto_ellipticalRatio_sub_one h 4 (by decide))).const_mul 32
        rw [sub_self, mul_zero] at h34'
        refine h34'.congr' (Eventually.of_forall fun k ↦ ?_)
        dsimp only; ring
      have hupper := hdiff_p34.abs.mul
        ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (√C))
      rw [abs_zero, mul_zero, zero_mul] at hupper
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hsr_3] with k hk
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp34 : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hnu13 : 0 ≤ nu (S k) 1 * nu (S k) 3 :=
        mul_nonneg (nu_nonneg (h.sigma_posSemidef k) 1) (nu_nonneg (h.sigma_posSemidef k) 3)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hnu13 (sq_nonneg _)),
        show nu (S k) 1 * nu (S k) 3 / nu (S k) 2 ^ 2 =
          (p k : ℝ) ^ (3 / 4 : ℝ) *
            (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) by
          field_simp [hp34.ne']]
      calc |32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
            ((p k : ℝ) ^ (3 / 4 : ℝ) *
              (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)))
          = |(p k : ℝ) ^ (3 / 4 : ℝ) *
              (32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
                ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
            (nu (S k) 1 * nu (S k) 3 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2 ^ 2)) := by
            rw [abs_mul ((p k : ℝ) ^ (3 / 4 : ℝ)), abs_of_pos hp34]; ring
        _ ≤ |(p k : ℝ) ^ (3 / 4 : ℝ) * (32 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
            (√C * ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
            gcongr; exact hk.trans_eq (div_eq_mul_inv _ _)
    have hmid : Tendsto (fun k ↦ 12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
        (nu (S k) 1 ^ 2 / nu (S k) 2)) atTop (𝓝 0) := by
      have hupper := (tendsto_fourth_central_moment_mid h).abs.mul
        ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C)
      rw [abs_zero, mul_zero, zero_mul] at hupper
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hsr_le] with k hk
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp34 : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hnu2.le),
        show nu (S k) 1 ^ 2 / nu (S k) 2 =
          (p k : ℝ) ^ (3 / 4 : ℝ) * (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) by
          field_simp [hp34.ne']]
      calc |12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
              2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
            ((p k : ℝ) ^ (3 / 4 : ℝ) * (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)))
          = |(p k : ℝ) ^ (3 / 4 : ℝ) *
              (12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
                2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
                ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
            (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) := by
            rw [abs_mul ((p k : ℝ) ^ (3 / 4 : ℝ)), abs_of_pos hp34]; ring
        _ ≤ |(p k : ℝ) ^ (3 / 4 : ℝ) *
              (12 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 -
                2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 +
                ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4))| *
            (C * ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
            gcongr; exact hk.trans_eq (div_eq_mul_inv _ _)
    have hrem : Tendsto (fun k ↦ (3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
        4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4) *
        (nu (S k) 1 ^ 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
      have hupper := (tendsto_fourth_central_moment_rem h).abs.const_mul (C ^ 2)
      rw [abs_zero, mul_zero] at hupper
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hbdd_r4] with k hk
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu2_sq := nu_two_sq_pos h k
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (nu_one_pow_four_pos h k).le hnu2_sq.le)]
      calc |(3 : ℝ) - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
            4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4| *
            (nu (S k) 1 ^ 4 / nu (S k) 2 ^ 2)
          = (|(p k : ℝ)| * |3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
              4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4|) *
            (nu (S k) 1 ^ 4 / ((p k : ℝ) * nu (S k) 2 ^ 2)) := by
            rw [abs_of_pos hp_pos]; field_simp [hp_pos.ne']
        _ = |(p k : ℝ) * (3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
              4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| *
            (nu (S k) 1 ^ 4 / ((p k : ℝ) * nu (S k) 2 ^ 2)) := by
            rw [← abs_mul]
        _ ≤ C ^ 2 * |(p k : ℝ) * (3 - 6 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 +
              4 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
              ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4)| := by
            rw [mul_comm (C ^ 2)]; exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    have hvs : Tendsto (fun k ↦ varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2 /
        nu (S k) 2 ^ 2 - 4) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ varsigmaSq (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 2)
          atTop (𝓝 2) := by
        have hc := hnu12_0.add (hr2.const_mul 2)
        rw [zero_add, mul_one] at hc
        refine hc.congr' (Eventually.of_forall fun k ↦ ?_)
        have hnu2 :=
          (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
        dsimp only; rw [varsigmaSq_obsVec_eq h k ⟨0, h.n_pos k⟩]
        field_simp [hnu2.ne']; ring
      have h2 := (h1.pow 2).sub (tendsto_const_nhds (x := (4 : ℝ)))
      norm_num at h2
      refine h2.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only; rw [div_pow]
    have hcomb := ((((ht1.add ht2).sub h34).add hmid).sub hrem).sub hvs
    simp only [add_zero, sub_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu2_ne : nu (S k) 2 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
    dsimp only
    rw [(psi1Param_exact_decomposition h k).2.1, integral_norm_sq_sub_trace_pow_four_obsVec h k]
    field_simp [hnu2_ne]; ring
  have hvarB : Tendsto (fun k ↦ (Var[fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] - 2 * nu (S k) 4) /
      nu (S k) 2 ^ 2) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)
        atTop (𝓝 0) := by
      simpa only [sub_self] using hr2.sub (tendsto_const_nhds (x := (1 : ℝ)))
    have ht2 : Tendsto (fun k ↦ 2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1) *
        (nu (S k) 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
      have h0 := ((hr2.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 2).abs
      rw [sub_self, mul_zero, abs_zero] at h0
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hnu4_bdd] with k hk
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hk
    have hcomb := ht1.add ht2
    rw [add_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu2_ne : nu (S k) 2 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
    dsimp only; rw [(psi1Param_exact_decomposition h k).2.2.1]
    field_simp [hnu2_ne]; ring
  have hcovAB : Tendsto (fun k ↦ (cov[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 2, fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] - 8 * nu (S k) 4) /
      nu (S k) 2 ^ 2) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun k ↦ 8 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 - 1) *
        (nu (S k) 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) := by
      have h0 := ((hr3.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul 8).abs
      rw [sub_self, mul_zero, abs_zero] at h0
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [hnu4_bdd] with k hk
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hk
    have ht2 := hnu13_0.const_mul 4
    have ht3 : Tendsto (fun k ↦ 2 * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2)) atTop (𝓝 0) := by
      simpa only [sub_self, mul_zero] using (hr3.sub hr2).const_mul 2
    have ht4 : Tendsto (fun k ↦ (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
        3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2) *
        (nu (S k) 1 ^ 2 / nu (S k) 2)) atTop (𝓝 0) := by
      have hp34 : Tendsto (fun k ↦ (p k : ℝ) ^ (3 / 4 : ℝ) *
          (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
            3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2)) atTop (𝓝 0) := by
        have h31 := tendsto_ellipticalRatio_sub_one h 3 (by decide)
        have h21 := (tendsto_ellipticalRatio_sub_one h 2 (by decide)).const_mul 3
        have hc := h31.sub h21
        rw [mul_zero, sub_zero] at hc
        refine hc.congr' (Eventually.of_forall fun k ↦ by dsimp only; ring)
      have hupper := hp34.abs.mul
        ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C)
      rw [abs_zero, mul_zero, zero_mul] at hupper
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hsr_le] with k hk
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hp34_pos : (0 : ℝ) < (p k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hp_pos _
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hnu2.le),
        show nu (S k) 1 ^ 2 / nu (S k) 2 =
          (p k : ℝ) ^ (3 / 4 : ℝ) * (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) by
          field_simp [hp34_pos.ne']]
      calc |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
              3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2| *
            ((p k : ℝ) ^ (3 / 4 : ℝ) * (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)))
          = |(p k : ℝ) ^ (3 / 4 : ℝ) *
              (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
                3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2)| *
            (nu (S k) 1 ^ 2 / ((p k : ℝ) ^ (3 / 4 : ℝ) * nu (S k) 2)) := by
            rw [abs_mul, abs_of_pos hp34_pos]; ring
        _ ≤ |(p k : ℝ) ^ (3 / 4 : ℝ) *
              (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 3 -
                3 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 + 2)| *
            (C * ((p k : ℝ) ^ (1 / 4 : ℝ))⁻¹) := by
            gcongr; exact hk.trans_eq (div_eq_mul_inv _ _)
    rw [mul_zero] at ht2
    have hcomb := ((ht1.add ht2).add ht3).add ht4
    simp only [add_zero] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu2_ne : nu (S k) 2 ≠ 0 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
    dsimp only; rw [(psi1Param_exact_decomposition h k).2.2.2]
    field_simp [hnu2_ne]; ring
  have hvarA_lim : Tendsto (fun k ↦ Var[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 2; P k] / nu (S k) 2 ^ 2 - (48 * (nu (S k) 4 / nu (S k) 2 ^ 2) + 8))
      atTop (𝓝 0) :=
    hvarA.congr' (Eventually.of_forall fun k ↦ by
      have hnu2_ne : nu (S k) 2 ≠ 0 :=
        (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
      dsimp only; field_simp [hnu2_ne])
  have hvarB_lim : Tendsto (fun k ↦ Var[fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] / nu (S k) 2 ^ 2 -
      2 * (nu (S k) 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) :=
    hvarB.congr' (Eventually.of_forall fun k ↦ by
      have hnu2_ne : nu (S k) 2 ≠ 0 :=
        (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
      dsimp only; field_simp [hnu2_ne])
  have hcovAB_lim : Tendsto (fun k ↦ cov[fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 2, fun ω ↦ ⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ; P k] / nu (S k) 2 ^ 2 -
      8 * (nu (S k) 4 / nu (S k) 2 ^ 2)) atTop (𝓝 0) :=
    hcovAB.congr' (Eventually.of_forall fun k ↦ by
      have hnu2_ne : nu (S k) 2 ≠ 0 :=
        (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
      dsimp only; field_simp [hnu2_ne])
  obtain ⟨hc1, hc2⟩ := tendsto_c1_c2 h
  have hdiff_c1 : Tendsto (fun k ↦
      ((1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 2 - (1 / 2 : ℝ) ^ 2) *
        (48 * (nu (S k) 4 / nu (S k) 2 ^ 2) + 8)) atTop (𝓝 0) := by
    have hc1_d := ((hc1.pow 2).sub (tendsto_const_nhds (x := (1 / 2 : ℝ) ^ 2))).abs.const_mul
      (48 * 1 + 8)
    rw [sub_self, abs_zero, mul_zero] at hc1_d
    refine squeeze_zero_norm' ?_ hc1_d
    filter_upwards [hnu4_bdd] with k _
    have h4_le : nu (S k) 4 / nu (S k) 2 ^ 2 ≤ 1 := (div_le_one (nu_two_sq_pos h k)).mpr
      (nu_four_le_nu_two_sq (h.sigma_posSemidef k))
    have h4_nn : 0 ≤ nu (S k) 4 / nu (S k) 2 ^ 2 :=
      div_nonneg (nu_nonneg (h.sigma_posSemidef k) 4) (nu_two_sq_pos h k).le
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 48 * (nu (S k) 4 / nu (S k) 2 ^ 2) + 8),
      mul_comm (48 * 1 + 8)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hdiff_c2 : Tendsto (fun k ↦
      ((2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 - (2 : ℝ) ^ 2) *
        (2 * (nu (S k) 4 / nu (S k) 2 ^ 2))) atTop (𝓝 0) := by
    have hc2_d := ((hc2.pow 2).sub (tendsto_const_nhds (x := (2 : ℝ) ^ 2))).abs.const_mul 2
    rw [sub_self, abs_zero, mul_zero] at hc2_d
    refine squeeze_zero_norm' ?_ hc2_d
    filter_upwards [hnu4_bdd] with k _
    have h4_le : nu (S k) 4 / nu (S k) 2 ^ 2 ≤ 1 := (div_le_one (nu_two_sq_pos h k)).mpr
      (nu_four_le_nu_two_sq (h.sigma_posSemidef k))
    have h4_nn : 0 ≤ nu (S k) 4 / nu (S k) 2 ^ 2 :=
      div_nonneg (nu_nonneg (h.sigma_posSemidef k) 4) (nu_two_sq_pos h k).le
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 2 * (nu (S k) 4 / nu (S k) 2 ^ 2))]
    calc |(2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 - 2 ^ 2| * (2 * (nu (S k) 4 / nu (S k) 2 ^ 2))
        ≤ |(2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 - 2 ^ 2| * (2 * 1) := by gcongr
      _ = 2 * |(2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 2 - 2 ^ 2| := by ring
  have hdiff_c12 : Tendsto (fun k ↦
      (2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
          (2 * ((n k : ℝ) - 2) / (n k : ℝ)) - 2) *
        (8 * (nu (S k) 4 / nu (S k) 2 ^ 2))) atTop (𝓝 0) := by
    have hc12 :=
      (((hc1.const_mul 2).mul hc2).sub (tendsto_const_nhds (x := (2 : ℝ)))).abs.const_mul 8
    norm_num at hc12
    refine squeeze_zero_norm' ?_ hc12
    filter_upwards [hnu4_bdd] with k _
    have h4_le : nu (S k) 4 / nu (S k) 2 ^ 2 ≤ 1 := (div_le_one (nu_two_sq_pos h k)).mpr
      (nu_four_le_nu_two_sq (h.sigma_posSemidef k))
    have h4_nn : 0 ≤ nu (S k) 4 / nu (S k) 2 ^ 2 :=
      div_nonneg (nu_nonneg (h.sigma_posSemidef k) 4) (nu_two_sq_pos h k).le
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 8 * (nu (S k) 4 / nu (S k) 2 ^ 2))]
    calc |2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
            (2 * ((n k : ℝ) - 2) / (n k : ℝ)) - 2| *
            (8 * (nu (S k) 4 / nu (S k) 2 ^ 2))
        ≤ |2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
            (2 * ((n k : ℝ) - 2) / (n k : ℝ)) - 2| * (8 * 1) := by gcongr
      _ = 8 * |2 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) *
            (2 * ((n k : ℝ) - 2) / (n k : ℝ)) - 2| := by ring
  have hp1 := ((hc1.pow 2).mul hvarA_lim).add hdiff_c1
  have hp2 := ((hc2.pow 2).mul hvarB_lim).add hdiff_c2
  have hp3 := (((hc1.const_mul 2).mul hc2).mul hcovAB_lim).add hdiff_c12
  simp only [mul_zero, add_zero] at hp1 hp2 hp3
  have htot := (hp1.add hp2).sub hp3
  simp only [add_zero, sub_zero] at htot
  refine htot.congr' (Eventually.of_forall fun k ↦ ?_)
  have hnu2_ne : nu (S k) 2 ≠ 0 :=
    (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
  dsimp only
  rw [(psi1Param_exact_decomposition h k).1]
  field_simp [hnu2_ne]; ring

private lemma three_sum_pow_four_le (a b c : ℝ) :
    (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
  have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
  calc (a + b + c) ^ 4 = ((a + b + c) ^ 2) ^ 2 := by ring
    _ ≤ (3 * (a ^ 2 + b ^ 2 + c ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 9 * (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 := by ring
    _ ≤ 9 * (3 * (a ^ 4 + b ^ 4 + c ^ 4)) := by gcongr
    _ = 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by ring

private lemma eLpNorm_pow_eq_integral_abs_pow_lyap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {r : ℕ} (hr : 0 < r) (hf : MemLp f (r : ℝ≥0∞) μ) :
    (eLpNorm f (r : ℝ≥0∞) μ).toReal ^ r = ∫ ω, |f ω| ^ r ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hr.ne') (ENNReal.natCast_ne_top r)
      hf.aestronglyMeasurable, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel (Nat.cast_ne_zero.mpr hr.ne'),
    Real.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) r)
      ((continuous_abs.pow r).comp_aestronglyMeasurable hf.aestronglyMeasurable)]
  exact congrArg ENNReal.toReal (lintegral_congr fun _ ↦ by
    rw [ENNReal.rpow_natCast, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_pow (abs_nonneg _)])

private lemma tendsto_lyap_term1 (h : IsEllipticalNullArray n p P S u ξ τ) {C K : ℝ} (hC : 0 < C)
    (hC_ev : ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ))
    {η : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k)
    (hη_lim : Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) * η k) atTop (𝓝 0))
    (hK_ev : ∀ᶠ k in atTop, ∀ (i : Fin (n k)) {q : ℝ}, 1 ≤ q → q ≤ 8 →
      ∀ M : Matrix (Fin (p k)) (Fin (p k)) ℝ,
        (eLpNorm (fun ω ↦ ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ -
          (M * S k).trace) (ENNReal.ofReal q) (P k)).toReal ≤
          K * √(M * S k * Mᵀ * S k).trace + η k * |(M * S k).trace|) :
    Tendsto (fun k ↦ (n k : ℝ)⁻¹ * (∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 -
      nu (S k) 1) ^ 8 ∂P k) / nu (S k) 2 ^ 4) atTop (𝓝 0) := by
  have hsr_p : ∀ᶠ k in atTop, nu (S k) 1 ^ 2 / nu (S k) 2 ≤ C * √(p k : ℝ) :=
    hC_ev.mono fun k hk ↦ by
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rwa [stableRank_def, divOne_of_ne_zero hnu2.ne'] at hk
  have hn_inv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
  have hupper := hn_inv.mul (((tendsto_const_nhds (x := K)).add
    (hη_lim.const_mul (√C))).pow 8)
  rw [zero_mul] at hupper
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by
      refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_nonneg fun _ ↦ ?_)) (pow_nonneg (nu_nonneg (h.sigma_posSemidef k) 2) 4)
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; positivity) ?_ hupper
  filter_upwards [hK_ev, hsr_p] with k hk_quad hsr
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hnu1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
  have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hq8 := hk_quad i₀ (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : (8 : ℝ) ≤ 8)
    (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)
  have htr1 : ((1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) * S k).trace = nu (S k) 1 := by
    rw [Matrix.one_mul, nu_one]
  have htr2 : ((1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) * S k *
      (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ)ᵀ * S k).trace = nu (S k) 2 := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, nu_def, pow_two]
  have hquad_eq : (fun ω ↦ ⟪X₀ ω, (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).toEuclideanLin
      (X₀ ω)⟫_ℝ - ((1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) * S k).trace) =
      fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1 := funext fun ω ↦ by
    rw [htr1]; simp [X₀, i₀]
  rw [hquad_eq, htr1, htr2, abs_of_pos hnu1, show ENNReal.ofReal 8 = (8 : ℝ≥0∞) by norm_num]
    at hq8
  have hmem8 : MemLp (fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1) (8 : ℕ) (P k) := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1) (P k) :=
      (((continuous_norm.pow 2).sub continuous_const).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
    have h16 := integrable_norm_pow_obsVec h k i₀ (r := 16) (by decide)
    have hint : Integrable (fun ω ↦ |‖X₀ ω‖ ^ 2 - nu (S k) 1| ^ 8) (P k) :=
      ((h16.add (integrable_const (nu (S k) 1 ^ 8))).const_mul (2 ^ 8)).mono'
        ((continuous_abs.pow 8).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          have hle : |‖X₀ ω‖ ^ 2 - nu (S k) 1| ≤ ‖X₀ ω‖ ^ 2 + nu (S k) 1 :=
            (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_pos hnu1])
          have hp : (‖X₀ ω‖ ^ 2 + nu (S k) 1) ^ 8 ≤
              (2 : ℝ) ^ 8 * (‖X₀ ω‖ ^ 16 + nu (S k) 1 ^ 8) := by
            have hmax : ‖X₀ ω‖ ^ 2 + nu (S k) 1 ≤ 2 * max (‖X₀ ω‖ ^ 2) (nu (S k) 1) := by
              linarith [le_max_left (‖X₀ ω‖ ^ 2) (nu (S k) 1),
                le_max_right (‖X₀ ω‖ ^ 2) (nu (S k) 1)]
            calc (‖X₀ ω‖ ^ 2 + nu (S k) 1) ^ 8
                ≤ (2 * max (‖X₀ ω‖ ^ 2) (nu (S k) 1)) ^ 8 :=
                  pow_le_pow_left₀ (by positivity) hmax 8
              _ = (2 : ℝ) ^ 8 * (max (‖X₀ ω‖ ^ 2) (nu (S k) 1)) ^ 8 := mul_pow _ _ _
              _ ≤ (2 : ℝ) ^ 8 * (‖X₀ ω‖ ^ 16 + nu (S k) 1 ^ 8) := by
                  gcongr
                  rcases le_total (‖X₀ ω‖ ^ 2) (nu (S k) 1) with hm | hm
                  · rw [max_eq_right hm]
                    linarith [pow_nonneg (norm_nonneg (X₀ ω)) 16]
                  · rw [max_eq_left hm, show (16 : ℕ) = 2 * 8 by rfl, pow_mul]
                    linarith [pow_nonneg hnu1.le 8]
          exact (pow_le_pow_left₀ (abs_nonneg _) hle 8).trans hp)
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 8) hmeas hint
  have heLp8 : (eLpNorm (fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1) 8 (P k)).toReal ^ 8 =
      ∫ ω, (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 ∂P k := by
    have hsub := eLpNorm_pow_eq_integral_abs_pow_lyap (by decide : 0 < 8) hmem8
    simp only [Nat.cast_ofNat] at hsub
    rw [hsub]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
  have hnu1_le : nu (S k) 1 ≤ √C * (p k : ℝ) ^ (1 / 4 : ℝ) * √(nu (S k) 2) := by
    have hsq := (Real.sqrt_sq hnu1.le).symm.trans_le
      (Real.sqrt_le_sqrt ((div_le_iff₀ hnu2).mp hsr))
    rw [Real.sqrt_mul (mul_nonneg hC.le (Real.sqrt_nonneg _)), Real.sqrt_mul hC.le,
      Real.sqrt_eq_rpow (√(p k : ℝ)), Real.sqrt_eq_rpow (p k : ℝ),
      ← Real.rpow_mul hp_pos.le, show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at hsq
    exact hsq
  have hbound_norm : (eLpNorm (fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1) 8 (P k)).toReal ≤
      (K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) * √(nu (S k) 2) := by
    calc (eLpNorm (fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1) 8 (P k)).toReal
        ≤ K * √(nu (S k) 2) + η k * nu (S k) 1 := hq8
      _ ≤ K * √(nu (S k) 2) + η k * (√C * (p k : ℝ) ^ (1 / 4 : ℝ) * √(nu (S k) 2)) := by
          gcongr; exact hη_nn k
      _ = (K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) * √(nu (S k) 2) := by ring
  have hpow8 : ∫ ω, (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 ∂P k ≤
      (K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) ^ 8 * nu (S k) 2 ^ 4 := by
    rw [← heLp8]
    calc (eLpNorm (fun ω ↦ ‖X₀ ω‖ ^ 2 - nu (S k) 1) 8 (P k)).toReal ^ 8
        ≤ ((K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) * √(nu (S k) 2)) ^ 8 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hbound_norm 8
      _ = (K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) ^ 8 * (√(nu (S k) 2) ^ 2) ^ 4 := by
          rw [mul_pow]; ring
      _ = (K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) ^ 8 * nu (S k) 2 ^ 4 := by
          rw [Real.sq_sqrt hnu2.le]
  calc (n k : ℝ)⁻¹ * (∫ ω, (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 ∂P k) / nu (S k) 2 ^ 4
      ≤ (n k : ℝ)⁻¹ * ((K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) ^ 8 * nu (S k) 2 ^ 4) /
          nu (S k) 2 ^ 4 := by gcongr
    _ = (n k : ℝ)⁻¹ * (K + √C * ((p k : ℝ) ^ (1 / 4 : ℝ) * η k)) ^ 8 := by
          field_simp [hnu2.ne']

private lemma tendsto_lyap_term2 (h : IsEllipticalNullArray n p P S u ξ τ) {K : ℝ} (hK : 0 < K)
    {η : ℕ → ℝ} (hη_lim : Tendsto (fun k ↦ (p k : ℝ) ^ (1 / 4 : ℝ) * η k) atTop (𝓝 0))
    (hK_ev : ∀ᶠ k in atTop, ∀ (i : Fin (n k)) {q : ℝ}, 1 ≤ q → q ≤ 8 →
      ∀ M : Matrix (Fin (p k)) (Fin (p k)) ℝ,
        (eLpNorm (fun ω ↦ ⟪obsVec S u ξ k i ω, M.toEuclideanLin (obsVec S u ξ k i ω)⟫_ℝ -
          (M * S k).trace) (ENNReal.ofReal q) (P k)).toReal ≤
          K * √(M * S k * Mᵀ * S k).trace + η k * |(M * S k).trace|) :
    Tendsto (fun k ↦ (n k : ℝ)⁻¹ * (∫ ω, (⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
      (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k) /
      nu (S k) 2 ^ 4) atTop (𝓝 0) := by
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hinv := (tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 4)).mul hη_lim
    rw [zero_mul] at hinv
    refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
    have hq_pos : (0 : ℝ) < (p k : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (h.p_pos k)) _
    field_simp [hq_pos.ne']
  have hn_inv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
  have hupper := hn_inv.mul (((tendsto_const_nhds (x := K)).add hη_zero).pow 4)
  rw [zero_mul] at hupper
  refine squeeze_zero' (Eventually.of_forall fun k ↦ by
      refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (integral_nonneg fun _ ↦ ?_)) (pow_nonneg (nu_nonneg (h.sigma_posSemidef k) 2) 4)
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity) ?_ hupper
  filter_upwards [hK_ev] with k hk_quad
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hS_symm : (S k).IsSymm := (h.sigma_posSemidef k).isHermitian.isSymm
  have hq4 := hk_quad i₀ (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) ≤ 8) (S k)
  have htr2 : (S k * S k).trace = nu (S k) 2 := by rw [nu_def, pow_two]
  have htr4 : (S k * S k * (S k)ᵀ * S k).trace = nu (S k) 4 := by
    rw [hS_symm.eq, nu_def, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add,
      pow_one]
  rw [htr2, htr4, abs_of_pos hnu2, show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num] at hq4
  have hmem4 : MemLp (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) (4 : ℕ)
      (P k) := by
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) (P k) :=
      (((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).sub
        continuous_const).measurable.comp_aemeasurable (h.aemeasurable_obsVec k i₀))
        |>.aestronglyMeasurable
    have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
    let opS : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)‖
    have hint : Integrable
        (fun ω ↦ |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2| ^ 4) (P k) :=
      (((h8.const_mul (opS ^ 4)).add (integrable_const (nu (S k) 2 ^ 4))).const_mul 8).mono'
        ((continuous_abs.pow 4).comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_pow, abs_abs]
          have hq : |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ| ≤ opS * ‖X₀ ω‖ ^ 2 := by
            calc |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ|
                ≤ ‖X₀ ω‖ * ‖(S k).toEuclideanLin (X₀ ω)‖ := by
                    simpa using abs_real_inner_le_norm _ _
              _ ≤ ‖X₀ ω‖ * (opS * ‖X₀ ω‖) :=
                    mul_le_mul_of_nonneg_left
                      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)).le_opNorm _) (norm_nonneg _)
              _ = opS * ‖X₀ ω‖ ^ 2 := by ring
          have hle : |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2| ≤
              opS * ‖X₀ ω‖ ^ 2 + nu (S k) 2 :=
            (abs_sub _ _).trans (by rw [abs_of_pos hnu2]; linarith)
          have hp : (opS * ‖X₀ ω‖ ^ 2 + nu (S k) 2) ^ 4 ≤
              8 * (opS ^ 4 * ‖X₀ ω‖ ^ 8 + nu (S k) 2 ^ 4) := by
            have h1 : (opS * ‖X₀ ω‖ ^ 2 + nu (S k) 2) ^ 2 ≤
                2 * (opS ^ 2 * ‖X₀ ω‖ ^ 4 + nu (S k) 2 ^ 2) := by
              nlinarith [sq_nonneg (opS * ‖X₀ ω‖ ^ 2 - nu (S k) 2)]
            calc (opS * ‖X₀ ω‖ ^ 2 + nu (S k) 2) ^ 4
                = ((opS * ‖X₀ ω‖ ^ 2 + nu (S k) 2) ^ 2) ^ 2 := by ring
              _ ≤ (2 * (opS ^ 2 * ‖X₀ ω‖ ^ 4 + nu (S k) 2 ^ 2)) ^ 2 :=
                  pow_le_pow_left₀ (sq_nonneg _) h1 2
              _ ≤ 8 * (opS ^ 4 * ‖X₀ ω‖ ^ 8 + nu (S k) 2 ^ 4) := by
                  nlinarith [sq_nonneg (opS ^ 2 * ‖X₀ ω‖ ^ 4 - nu (S k) 2 ^ 2)]
          exact (pow_le_pow_left₀ (abs_nonneg _) hle 4).trans hp)
    exact memLp_of_integrable_abs_pow_t2 (by decide : 0 < 4) hmeas hint
  have heLp4 : (eLpNorm (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) 4
      (P k)).toReal ^ 4 =
      ∫ ω, (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k := by
    have hsub := eLpNorm_pow_eq_integral_abs_pow_lyap (by decide : 0 < 4) hmem4
    simp only [Nat.cast_ofNat] at hsub
    rw [hsub]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hnu4_sqrt : √(nu (S k) 4) ≤ nu (S k) 2 :=
    Real.sqrt_le_iff.mpr ⟨hnu2.le, nu_four_le_nu_two_sq (h.sigma_posSemidef k)⟩
  have hbound4 : (eLpNorm (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) 4
      (P k)).toReal ≤ (K + η k) * nu (S k) 2 := by
    calc (eLpNorm (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) 4
          (P k)).toReal
        ≤ K * √(nu (S k) 4) + η k * nu (S k) 2 := hq4
      _ ≤ K * nu (S k) 2 + η k * nu (S k) 2 := by
          have hK_nn := hK.le
          gcongr
      _ = (K + η k) * nu (S k) 2 := by ring
  have hpow4 : ∫ ω, (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k ≤
      (K + η k) ^ 4 * nu (S k) 2 ^ 4 := by
    rw [← heLp4]
    calc (eLpNorm (fun ω ↦ ⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) 4
          (P k)).toReal ^ 4
        ≤ ((K + η k) * nu (S k) 2) ^ 4 :=
          pow_le_pow_left₀ ENNReal.toReal_nonneg hbound4 4
      _ = (K + η k) ^ 4 * nu (S k) 2 ^ 4 := mul_pow _ _ _
  calc (n k : ℝ)⁻¹ * (∫ ω, (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k) /
        nu (S k) 2 ^ 4
      ≤ (n k : ℝ)⁻¹ * ((K + η k) ^ 4 * nu (S k) 2 ^ 4) / nu (S k) 2 ^ 4 := by gcongr
    _ = (n k : ℝ)⁻¹ * (K + η k) ^ 4 := by field_simp [hnu2.ne']

private lemma tendsto_lyap_term3 (h : IsEllipticalNullArray n p P S u ξ τ) {C : ℝ}
    (hC_ev : ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    Tendsto (fun k ↦ (n k : ℝ)⁻¹ *
      ((1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2) ^ 4 /
      nu (S k) 2 ^ 4) atTop (𝓝 0) := by
  have hsr_p : ∀ᶠ k in atTop, nu (S k) 1 ^ 2 / nu (S k) 2 ≤ C * √(p k : ℝ) :=
    hC_ev.mono fun k hk ↦ by
      have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rwa [stableRank_def, divOne_of_ne_zero hnu2.ne'] at hk
  have hn_inv : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
  have hr2 := tendsto_ellipticalRatio_one h 2 (by decide)
  have hr2_sub := tendsto_mul_ellipticalRatio_two_sub_one h
  have hconst : Tendsto (fun k ↦
      ((1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
        2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2) / nu (S k) 2)
      atTop (𝓝 (-2)) := by
    have hr2_term : Tendsto (fun k ↦
        (1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) *
          (nu (S k) 1 ^ 2 / nu (S k) 2)) atTop (𝓝 0) := by
      have hm := hr2_sub.abs.mul
        ((tendsto_inv_p_rpow_t2 h (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C)
      rw [mul_zero, mul_zero] at hm
      refine squeeze_zero_norm' ?_ hm
      filter_upwards [hsr_p] with k hk
      have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
      have hnu2 :=
        (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) hnu2.le),
        abs_sub_comm 1]
      have hr2_eq : |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| =
          |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| / (p k : ℝ) := by
        rw [abs_mul, abs_of_pos hp_pos, mul_div_cancel_left₀ _ hp_pos.ne']
      have h12 : √(p k : ℝ) / (p k : ℝ) = ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow]
        have hmul : ((p k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = p k := by
          rw [sq, ← Real.rpow_add hp_pos]; norm_num
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos _).ne']; exact hmul
      calc |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| *
            (nu (S k) 1 ^ 2 / nu (S k) 2)
          ≤ |ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1| * (C * √(p k : ℝ)) := by
            gcongr
        _ = |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
              (C * (√(p k : ℝ) / (p k : ℝ))) := by
            rw [hr2_eq]; ring
        _ = |(p k : ℝ) * (ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 - 1)| *
              (C * ((p k : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
            rw [h12]
    have hcomb := hr2_term.sub (hr2.const_mul 2)
    rw [zero_sub, mul_one] at hcomb
    refine hcomb.congr' (Eventually.of_forall fun k ↦ ?_)
    have hnu2 :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    dsimp only; field_simp [hnu2.ne']
  have hpow4 := hn_inv.mul (hconst.pow 4)
  rw [zero_mul] at hpow4
  refine hpow4.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only; rw [div_pow, mul_div_assoc']

private lemma integral_h1Proj_pow_four_le (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    ∫ ω, h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k ≤
      27 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 4 *
          (∫ ω, (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 - nu (S k) 1) ^ 8 ∂P k) +
        27 * (1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2) ^ 4 *
          ((1 - ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2) * nu (S k) 1 ^ 2 -
            2 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * nu (S k) 2) ^ 4 +
        27 * (2 * ((n k : ℝ) - 2) / (n k : ℝ)) ^ 4 *
          (∫ ω, (⟪obsVec S u ξ k ⟨0, h.n_pos k⟩ ω,
            (S k).toEuclideanLin (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let i₀ : Fin (n k) := ⟨0, h.n_pos k⟩
  let X₀ := obsVec S u ξ k i₀
  let c₁ : ℝ := 1 / 2 - 2 * ((n k : ℝ) - 2) / (n k : ℝ) ^ 2
  let c₂ : ℝ := 2 * ((n k : ℝ) - 2) / (n k : ℝ)
  let constC : ℝ := (1 - ellipticalRatio (P k) (p k) (ξ k i₀) 2) * nu (S k) 1 ^ 2 -
    2 * ellipticalRatio (P k) (p k) (ξ k i₀) 2 * nu (S k) 2
  have hpt_le (ω : Ω k) : h1Proj (n k) (p k) (P k) X₀ (X₀ ω) ^ 4 ≤
      27 * c₁ ^ 4 * (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 + 27 * c₁ ^ 4 * constC ^ 4 +
        27 * c₂ ^ 4 * (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4 := by
    have heq := h1Proj_eq h k (X₀ ω)
    have h3 := three_sum_pow_four_le (c₁ * (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2) (c₁ * constC)
      (-(c₂ * (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2)))
    have heq' : h1Proj (n k) (p k) (P k) X₀ (X₀ ω) =
        c₁ * (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 2 + c₁ * constC +
          -(c₂ * (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2)) := by
      dsimp only [c₁, c₂, constC]; rw [heq]; ring
    rw [heq']
    refine h3.trans_eq ?_
    ring
  have hi1 : Integrable (fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8) (P k) := by
    have h16 := integrable_norm_pow_obsVec h k i₀ (r := 16) (by decide)
    have hmeas : AEStronglyMeasurable (fun ω ↦ (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8) (P k) :=
      ((((continuous_norm.pow 2).sub continuous_const).pow 8).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k i₀)).aestronglyMeasurable
    exact ((h16.add (integrable_const (|nu (S k) 1| ^ 8))).const_mul (2 ^ 8)).mono' hmeas
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (by rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul]; positivity)]
        have hle : |‖X₀ ω‖ ^ 2 - nu (S k) 1| ≤ ‖X₀ ω‖ ^ 2 + |nu (S k) 1| :=
          (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)])
        have hmax : ‖X₀ ω‖ ^ 2 + |nu (S k) 1| ≤ 2 * max (‖X₀ ω‖ ^ 2) |nu (S k) 1| := by
          linarith [le_max_left (‖X₀ ω‖ ^ 2) |nu (S k) 1|, le_max_right (‖X₀ ω‖ ^ 2) |nu (S k) 1|]
        calc (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 = |‖X₀ ω‖ ^ 2 - nu (S k) 1| ^ 8 := by
              rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs]
          _ ≤ (2 * max (‖X₀ ω‖ ^ 2) |nu (S k) 1|) ^ 8 :=
              pow_le_pow_left₀ (abs_nonneg _) (hle.trans hmax) 8
          _ ≤ 2 ^ 8 * (‖X₀ ω‖ ^ 16 + |nu (S k) 1| ^ 8) := by
              rw [mul_pow]; gcongr
              rcases le_total (‖X₀ ω‖ ^ 2) |nu (S k) 1| with hm | hm
              · rw [max_eq_right hm]; linarith [pow_nonneg (norm_nonneg (X₀ ω)) 16]
              · rw [max_eq_left hm, show (16 : ℕ) = 2 * 8 by rfl, pow_mul]
                linarith [pow_nonneg (abs_nonneg (nu (S k) 1)) 8])
  have hi3 : Integrable (fun ω ↦ (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4)
      (P k) := by
    have h8 := integrable_norm_pow_obsVec h k i₀ (r := 8) (by decide)
    let opS : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)‖
    have hmeas : AEStronglyMeasurable
        (fun ω ↦ (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4) (P k) :=
      ((((continuous_id.inner (S k).toEuclideanLin.continuous_of_finiteDimensional).sub
        continuous_const).pow 4).measurable.comp_aemeasurable (h.aemeasurable_obsVec k i₀))
        |>.aestronglyMeasurable
    exact (((h8.const_mul (opS ^ 4)).add (integrable_const (|nu (S k) 2| ^ 4))).const_mul 8).mono'
      hmeas (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity)]
        have hq : |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ| ≤ opS * ‖X₀ ω‖ ^ 2 := by
          calc |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ|
              ≤ ‖X₀ ω‖ * ‖(S k).toEuclideanLin (X₀ ω)‖ := by
                  simpa using abs_real_inner_le_norm _ _
            _ ≤ ‖X₀ ω‖ * (opS * ‖X₀ ω‖) :=
                  mul_le_mul_of_nonneg_left
                    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (S k)).le_opNorm _) (norm_nonneg _)
            _ = opS * ‖X₀ ω‖ ^ 2 := by ring
        have hle : |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2| ≤
            opS * ‖X₀ ω‖ ^ 2 + |nu (S k) 2| :=
          (abs_sub _ _).trans (by linarith)
        have h1 : (opS * ‖X₀ ω‖ ^ 2 + |nu (S k) 2|) ^ 2 ≤
            2 * (opS ^ 2 * ‖X₀ ω‖ ^ 4 + |nu (S k) 2| ^ 2) := by
          nlinarith [sq_nonneg (opS * ‖X₀ ω‖ ^ 2 - |nu (S k) 2|)]
        calc (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4
            = |⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2| ^ 4 := by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          _ ≤ (opS * ‖X₀ ω‖ ^ 2 + |nu (S k) 2|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hle 4
          _ = ((opS * ‖X₀ ω‖ ^ 2 + |nu (S k) 2|) ^ 2) ^ 2 := by ring
          _ ≤ (2 * (opS ^ 2 * ‖X₀ ω‖ ^ 4 + |nu (S k) 2| ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (sq_nonneg _) h1 2
          _ ≤ 8 * (opS ^ 4 * ‖X₀ ω‖ ^ 8 + |nu (S k) 2| ^ 4) := by
              nlinarith [sq_nonneg (opS ^ 2 * ‖X₀ ω‖ ^ 4 - |nu (S k) 2| ^ 2)])
  have hh1_4 : Integrable (fun ω ↦ h1Proj (n k) (p k) (P k) X₀ (X₀ ω) ^ 4) (P k) := by
    have hint4 := (memLp_h1Proj_obsVec h k i₀ (r := 4) (by decide)
      (by decide)).integrable_norm_pow (by decide)
    refine hint4.congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hi1c : Integrable (fun ω ↦ 27 * c₁ ^ 4 * (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8) (P k) :=
    hi1.const_mul _
  have hi3c : Integrable (fun ω ↦ 27 * c₂ ^ 4 *
      (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4) (P k) := hi3.const_mul _
  have hdom_int : Integrable (fun ω ↦ 27 * c₁ ^ 4 * (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 +
      27 * c₁ ^ 4 * constC ^ 4 +
      27 * c₂ ^ 4 * (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4) (P k) :=
    (hi1c.add (integrable_const _)).add hi3c
  have hadd1 := integral_add (hi1c.add (integrable_const (27 * c₁ ^ 4 * constC ^ 4))) hi3c
  have hadd2 := integral_add hi1c (integrable_const (27 * c₁ ^ 4 * constC ^ 4))
  have hcm1 : (∫ ω, 27 * c₁ ^ 4 * (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 ∂P k) =
      27 * c₁ ^ 4 * ∫ ω, (‖X₀ ω‖ ^ 2 - nu (S k) 1) ^ 8 ∂P k := integral_const_mul _ _
  have hcm3 : (∫ ω, 27 * c₂ ^ 4 *
      (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k) =
      27 * c₂ ^ 4 * ∫ ω, (⟪X₀ ω, (S k).toEuclideanLin (X₀ ω)⟫_ℝ - nu (S k) 2) ^ 4 ∂P k :=
    integral_const_mul _ _
  have hcst : (∫ _ : Ω k, 27 * c₁ ^ 4 * constC ^ 4 ∂P k) = 27 * c₁ ^ 4 * constC ^ 4 := by
    rw [integral_const, probReal_univ, one_smul]
  dsimp only [Pi.add_apply] at hadd1 hadd2
  exact (integral_mono hh1_4 hdom_int hpt_le).trans_eq
    (hadd1.trans (by rw [hadd2, hcm1, hcm3, hcst]))

/-- Fourth-moment Lyapunov condition for the U-statistic first-order projection `h₁(x₀)` in the
small stable-rank regime (`lem:4thmomentofh1`). -/
theorem tendsto_h1Proj_fourth_moment_div (h : IsEllipticalNullArray n p P S u ξ τ)
    (hsmall : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, stableRank (S k) ≤ C * √(p k : ℝ)) :
    Tendsto (fun k ↦ (∫ ω, h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k) /
      ((n k : ℝ) * Var[fun ω ↦ h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
        (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω); P k] ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hC_ev⟩ := hsmall
  obtain ⟨K, hK, η, hη_nn, hη_lim, hK_ev⟩ := exists_bound_eLpNorm_quadForm_obsVec h
  have hpsi1_lim := tendsto_psi1_smallRank h ⟨C, hC, hC_ev⟩
  obtain ⟨hc1, hc2⟩ := tendsto_c1_c2 h
  have hterm1 := tendsto_lyap_term1 h hC hC_ev hη_nn hη_lim hK_ev
  have hterm2 := tendsto_lyap_term2 h hK hη_lim hK_ev
  have hterm3 := tendsto_lyap_term3 h hC_ev
  have hnum_zero : Tendsto (fun k ↦ (n k : ℝ)⁻¹ * (∫ ω, h1Proj (n k) (p k) (P k)
      (obsVec S u ξ k ⟨0, h.n_pos k⟩) (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k) /
      nu (S k) 2 ^ 4) atTop (𝓝 0) := by
    have hupper := ((((hc1.pow 4).const_mul 27).mul (hterm1.add hterm3)).add
      (((hc2.pow 4).const_mul 27).mul hterm2))
    simp only [mul_zero, add_zero] at hupper
    refine squeeze_zero' (Eventually.of_forall fun k ↦ by
        refine div_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          (integral_nonneg fun _ ↦ ?_)) (pow_nonneg (nu_nonneg (h.sigma_posSemidef k) 2) 4)
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity) ?_ hupper
    refine Eventually.of_forall fun k ↦ ?_
    have hnu2_pos :=
      (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have hnu2_4_pos : 0 < nu (S k) 2 ^ 4 := pow_pos hnu2_pos 4
    have hn_inv_nn : 0 ≤ (n k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hint_le := integral_h1Proj_pow_four_le h k
    calc (n k : ℝ)⁻¹ * (∫ ω, h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
            (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k) / nu (S k) 2 ^ 4
        ≤ (n k : ℝ)⁻¹ * _ / nu (S k) 2 ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_le hn_inv_nn) hnu2_4_pos.le
      _ = _ := by ring
  have hden_ge : ∀ᶠ k in atTop, (1 : ℝ) ≤ (psi1Param (n k) (p k) (P k)
      (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 2 ^ 2) ^ 2 := by
    filter_upwards [hpsi1_lim.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with k hk
    have hnu4_nn : 0 ≤ nu (S k) 4 := nu_nonneg (h.sigma_posSemidef k) 4
    have hnu2_sq := nu_two_sq_pos h k
    have hge1 :
        1 ≤ psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 2 ^ 2 := by
      have hdiv4 : 0 ≤ nu (S k) 4 / nu (S k) 2 ^ 2 := div_nonneg hnu4_nn hnu2_sq.le
      have hsep : psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) / nu (S k) 2 ^ 2 -
          (4 * (nu (S k) 4 / nu (S k) 2 ^ 2) + 2) =
          (psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) -
            (4 * nu (S k) 4 + 2 * nu (S k) 2 ^ 2)) / nu (S k) 2 ^ 2 := by
        have hne : nu (S k) 2 ≠ 0 :=
          (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1.ne'
        field_simp [hne]
      linarith
    nlinarith
  refine squeeze_zero' (Eventually.of_forall fun k ↦ div_nonneg (integral_nonneg fun _ ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity) (mul_nonneg (Nat.cast_nonneg _)
      (sq_nonneg _))) ?_ hnum_zero
  filter_upwards [hden_ge] with k hk_den
  have hnu2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
  have hnu2_sq := nu_two_sq_pos h k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  rw [psi1Param_eq_variance_obsVec h k ⟨0, h.n_pos k⟩]
  have hle_den : nu (S k) 2 ^ 4 ≤
      psi1Param (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩) ^ 2 := by
    rw [div_pow, one_le_div (pow_pos hnu2_sq 2)] at hk_den
    calc nu (S k) 2 ^ 4 = (nu (S k) 2 ^ 2) ^ 2 := by ring
      _ ≤ _ := hk_den
  have hint_h1_nn : 0 ≤ ∫ ω, h1Proj (n k) (p k) (P k) (obsVec S u ξ k ⟨0, h.n_pos k⟩)
      (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) ^ 4 ∂P k :=
    integral_nonneg fun ω ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
  have hdiv_step := div_le_div_of_nonneg_left hint_h1_nn (mul_pos hn_pos (pow_pos hnu2 4))
    (mul_le_mul_of_nonneg_left hle_den hn_pos.le)
  refine hdiv_step.trans_eq ?_
  field_simp [hn_pos.ne', hnu2.ne']

end T2Psi1AndLyapunov

end Papers.arxiv_2408_05514
