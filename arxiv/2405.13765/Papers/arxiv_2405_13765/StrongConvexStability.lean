module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Travis E. Gibson, Sawal Acharya, Anjali Parashar, Joseph E. Gaudio, and Anuradha M. Annaswamy,
"On the stability of gradient descent with second order dynamics for time-varying cost
functions", arXiv:2405.13765 (v3), https://arxiv.org/abs/2405.13765. Original paper copyright
(c) 2024-2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2405_13765.Preliminaries

/-!
# Exponential Stability for Smooth and Strongly Convex Cost Functions

Formalization of Section 2.3 (repaired Proposition 2) of Gibson, Acharya,
Parashar, Gaudio, and Annaswamy (*On the stability of gradient descent with second order dynamics
for time-varying cost functions*, `arXiv:2405.13765v3`): single-step Lyapunov contraction for the
High-Order Tuner under time-varying strong convexity, uniform lower bounds on the contraction rate
`prop2Omega`, exponential decay of the Lyapunov candidate `lyapV` and iterate error `‖x_t - xStar‖`,
asymptotic convergence `x_t → xStar`, and uniform boundedness of all trajectory, gradient, and
suboptimality signals.

## Main declarations

- `Papers.arxiv_2405_13765.prop2_omega_lower_bound_of_ratio`: uniform positive lower bound on
  `prop2Omega μ β ν σ normP t` when `β_t ∈ [βMin, 1]`, `μ_t ∈ [ε, 1]`, `ν_t ∈ [ε, 1 - ε]`,
  `0 < normP_t`, and `0 < rMin ≤ σ_t / normP_t`.
- `Papers.arxiv_2405_13765.prop2_omega_lower_bound`: specialization of
  `prop2_omega_lower_bound_of_ratio` under uniform bounds `0 < σMin ≤ σ_t` and
  `0 < normP_t ≤ normPMax`.
- `Papers.arxiv_2405_13765.prop2_lyap_step_le_at`: single-step Lyapunov contraction
  `lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t` at step `t`.
- `Papers.arxiv_2405_13765.prop2_exp_decay`: geometric decay of `lyapV xStar y z t` and
  `‖x_t - xStar‖ ^ 2` together with convergence `lyapV xStar y z t → 0` and `x_t → xStar`
  under `0 < rMin ≤ σ_t / normP_t`.
- `Papers.arxiv_2405_13765.prop2_signals_bounded`: uniform boundedness (`BddAbove`) of all
  state, difference, gradient, and objective-suboptimality sequences from uniform boundedness of
  `lyapV xStar y z`.
- `Papers.arxiv_2405_13765.prop2`: full exponential convergence and signal boundedness theorem
  for smooth strongly convex time-varying objectives under `0 < rMin ≤ σ_t / normP_t` (with
  `prop2_exp_decay_of_sigma_lb` and `prop2_of_sigma_lb` for uniform `0 < σMin ≤ σ_t`).

## Source correspondence

From `main.tex` (`arXiv:2405.13765v3`), Section 2.3:

- Proposition 2, Eqs. (24), (25a)–(25b):
  `Papers.arxiv_2405_13765.prop2_omega_lower_bound_of_ratio`,
  `Papers.arxiv_2405_13765.prop2_omega_lower_bound`,
  `Papers.arxiv_2405_13765.prop2_lyap_step_le_at`,
  `Papers.arxiv_2405_13765.prop2_exp_decay`,
  `Papers.arxiv_2405_13765.prop2_exp_decay_of_sigma_lb`,
  `Papers.arxiv_2405_13765.prop2_signals_bounded`,
  `Papers.arxiv_2405_13765.prop2`,
  `Papers.arxiv_2405_13765.prop2_of_sigma_lb`.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2405_13765

/-! ### Uniform contraction rate lower bound -/

section ScalarBounds

/-- Uniform positive lower bound `ωMin := min (ε * rMin / 4) (ε * βMin / 2)` on the contraction
rate `prop2Omega μ β ν σ normP t` under uniform bounds `0 < βMin ≤ β t ≤ 1`, `ε ≤ μ t ≤ 1`,
`ε ≤ ν t ≤ 1 - ε`, `0 < normP t`, and `0 < rMin ≤ σ t / normP t`. -/
theorem prop2_omega_lower_bound_of_ratio {μ β ν σ normP : ℕ → ℝ} {ε βMin rMin : ℝ}
    (hε : 0 < ε) (hβMin : 0 < βMin) (hβ_lo : ∀ t : ℕ, βMin ≤ β t) (hβ_hi : ∀ t : ℕ, β t ≤ 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1) (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε))
    (hrMin : 0 < rMin) (hN_pos : ∀ t : ℕ, 0 < normP t)
    (hr : ∀ t : ℕ, rMin ≤ σ t / normP t) :
    0 < min (ε * rMin / 4) (ε * βMin / 2) ∧
      min (ε * rMin / 4) (ε * βMin / 2) ≤ 1 ∧
      (∀ t : ℕ, min (ε * rMin / 4) (ε * βMin / 2) ≤ prop2Omega μ β ν σ normP t) ∧
      (∀ t : ℕ, 1 - prop2Omega μ β ν σ normP t ≤
        1 - min (ε * rMin / 4) (ε * βMin / 2)) := by
  set ωMin : ℝ := min (ε * rMin / 4) (ε * βMin / 2)
  have hω_pos : 0 < ωMin := lt_min (by positivity) (by positivity)
  have hε_le : ε ≤ 1 / 2 := by linarith [(hν 0).1, (hν 0).2]
  have hβMin_le : βMin ≤ 1 := (hβ_lo 0).trans (hβ_hi 0)
  have hω_le : ωMin ≤ 1 := by
    refine (min_le_right _ _).trans ?_
    nlinarith
  have hω_lb : ∀ t : ℕ, ωMin ≤ prop2Omega μ β ν σ normP t := by
    intro t
    set b : ℝ := 1 - β t
    set m : ℝ := 1 - b ^ 2
    set ρ : ℝ := prop2Rho μ σ normP t
    have hm_eq : m = β t * (2 - β t) := by
      dsimp only [m, b]
      ring
    have hm_ge : βMin ≤ m := by
      rw [hm_eq]
      have h2β : 1 ≤ 2 - β t := by linarith [hβ_hi t]
      nlinarith [hβ_lo t]
    have hm_pos : 0 < m := hβMin.trans_le hm_ge
    have hν_ge : ε ≤ ν t := (hν t).1
    have hν_pos : 0 < ν t := hε.trans_le hν_ge
    have h1ν_ge : ε ≤ 1 - ν t := by linarith [(hν t).2]
    have hfirst : ωMin ≤ (1 - ν t) * m := by
      have hmul : ε * βMin ≤ (1 - ν t) * m :=
        mul_le_mul h1ν_ge hm_ge hβMin.le (by linarith)
      have hhalf : ε * βMin / 2 ≤ ε * βMin := by nlinarith
      exact (min_le_right _ _).trans (hhalf.trans hmul)
    have hσ_pos : 0 < σ t := (div_pos_iff_of_pos_right (hN_pos t)).1 (hrMin.trans_le (hr t))
    have hρ_ge : ε * rMin / 2 ≤ ρ := by
      dsimp only [ρ]
      rw [prop2Rho_def]
      have hμ_ge : ε / 2 ≤ μ t / 2 := by linarith [(hμ t).1]
      have hmul := mul_le_mul hμ_ge (hr t) hrMin.le
        (div_nonneg (hε.le.trans (hμ t).1) zero_le_two)
      have hid : (ε / 2) * rMin = ε * rMin / 2 := by ring
      linarith
    have hρ_pos : 0 < ρ := prop2Rho_pos (hε.trans_le (hμ t).1) hσ_pos (hN_pos t)
    have hb0 : 0 ≤ b := sub_nonneg.2 (hβ_hi t)
    have hb1 : b ≤ 1 := sub_le_self 1 (hβMin.le.trans (hβ_lo t))
    have hb2_le : b ^ 2 ≤ 1 := by nlinarith
    have hden_pos : 0 < ρ * b ^ 2 + ν t * m :=
      add_pos_of_nonneg_of_pos (mul_nonneg hρ_pos.le (sq_nonneg _)) (mul_pos hν_pos hm_pos)
    have hω_rho : ωMin ≤ ρ / 2 := by
      have h1 : ε * rMin / 4 = (ε * rMin / 2) / 2 := by ring
      have h2 : (ε * rMin / 2) / 2 ≤ ρ / 2 := by linarith
      exact (min_le_left _ _).trans (h1 ▸ h2)
    have hω_vm : ωMin ≤ (ν t * m) / 2 := by
      have h1 : ε * βMin ≤ ν t * m := mul_le_mul hν_ge hm_ge hβMin.le hν_pos.le
      have h2 : ε * βMin / 2 ≤ (ν t * m) / 2 := by linarith
      exact (min_le_right _ _).trans h2
    have hsecond : ωMin ≤ (ρ * ν t * m) / (ρ * b ^ 2 + ν t * m) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : ωMin * (ρ * b ^ 2) ≤ ωMin * ρ := by
        have hmul := mul_le_mul_of_nonneg_left hb2_le (mul_nonneg hω_pos.le hρ_pos.le)
        nlinarith
      have h2 : ωMin * ρ ≤ (ρ * ν t * m) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hω_vm hρ_pos.le
        linarith
      have h3 : ωMin * (ν t * m) ≤ (ρ * ν t * m) / 2 := by
        have hmul := mul_le_mul_of_nonneg_right hω_rho (mul_pos hν_pos hm_pos).le
        linarith
      linarith
    rw [prop2Omega_def]
    exact le_min hfirst hsecond
  exact ⟨hω_pos, hω_le, hω_lb, fun t ↦ sub_le_sub_left (hω_lb t) 1⟩

/-- Uniform positive lower bound `ωMin := min (ε * σMin / (4 * normPMax)) (ε * βMin / 2)` on the
contraction rate `prop2Omega μ β ν σ normP t` under uniform bounds `0 < βMin ≤ β t ≤ 1`,
`ε ≤ μ t ≤ 1`, `ε ≤ ν t ≤ 1 - ε`, `0 < σMin ≤ σ t`, and `0 < normP t ≤ normPMax`. -/
theorem prop2_omega_lower_bound {μ β ν σ normP : ℕ → ℝ} {ε βMin σMin normPMax : ℝ}
    (hε : 0 < ε) (hβMin : 0 < βMin) (hβ_lo : ∀ t : ℕ, βMin ≤ β t) (hβ_hi : ∀ t : ℕ, β t ≤ 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1) (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε))
    (hσMin : 0 < σMin) (hσ : ∀ t : ℕ, σMin ≤ σ t)
    (hNMax : 0 < normPMax) (hN_pos : ∀ t : ℕ, 0 < normP t) (hN_le : ∀ t : ℕ, normP t ≤ normPMax) :
    0 < min (ε * σMin / (4 * normPMax)) (ε * βMin / 2) ∧
      min (ε * σMin / (4 * normPMax)) (ε * βMin / 2) ≤ 1 ∧
      (∀ t : ℕ, min (ε * σMin / (4 * normPMax)) (ε * βMin / 2) ≤ prop2Omega μ β ν σ normP t) ∧
      (∀ t : ℕ, 1 - prop2Omega μ β ν σ normP t ≤
        1 - min (ε * σMin / (4 * normPMax)) (ε * βMin / 2)) := by
  have hr : ∀ t : ℕ, σMin / normPMax ≤ σ t / normP t :=
    fun t ↦ div_le_div₀ (hσMin.le.trans (hσ t)) (hσ t) (hN_pos t) (hN_le t)
  have hid : ε * (σMin / normPMax) / 4 = ε * σMin / (4 * normPMax) := by ring
  simpa only [hid] using
    prop2_omega_lower_bound_of_ratio hε hβMin hβ_lo hβ_hi hμ hν (div_pos hσMin hNMax) hN_pos hr

end ScalarBounds

/-! ### Single-step contraction, exponential decay, and signal boundedness -/

section StrongConvexStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-step Lyapunov contraction at step `t` for a strongly convex smooth cost:
`lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t`. -/
theorem prop2_lyap_step_le_at {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {t : ℕ}
    (hsc : StrongConvexOn Set.univ (σ t) (f t)) (hσ : 0 ≤ σ t)
    (hsmooth : TauCeti.HasLipschitzGrad (L t) (f t) (g t))
    (hmin : IsMinOn (f t) Set.univ xStar) (hLN : L t ≤ normP t) (hN : 0 < normP t)
    (hβ : β t ∈ Set.Icc (0 : ℝ) 1) (hμ : μ t ∈ Set.Icc (0 : ℝ) 1)
    (hγ : γ t = μ t / 2) (hν : ν t ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x t = β t • z t + (1 - β t) • y t)
    (hy : y (t + 1) = x t - (μ t / normP t) • g t (x t))
    (hz : z (t + 1) = z t - (γ t / normP t) • g t (x t)) :
    lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t := by
  have hconv : ConvexOn ℝ Set.univ (f t) := strongConvexOn_zero.1 (hsc.mono hσ)
  have hγ0 : 0 ≤ γ t := by linarith [hμ.1]
  have hW := lyapW_succ_sub_lyapW_le (ξ := fun _ ↦ (1 : ℝ)) (lam := fun _ ↦ (0 : ℝ))
    hconv hsmooth hmin hLN hN hγ0 le_rfl hx hy hz
  rw [lyapW_one_eq_lyapV, lyapW_one_eq_lyapV] at hW
  have hc5 : thm2C5 γ μ (fun _ ↦ 1) (fun _ ↦ 0) t ≤ 0 := by
    rw [thm2C5_def, hγ]
    nlinarith [hμ.1, hμ.2]
  have hc6 : thm2C6 γ μ (fun _ ↦ 1) t = 0 := by
    rw [thm2C6_def, hγ]
    ring
  have hd7 : thm2D7 (fun _ ↦ 1) β t = (1 - β t) ^ 2 - 1 := by
    rw [thm2D7_def]
    ring
  have hsc_min := hsc.half_mul_norm_sub_sq_le_of_isMin hmin (x t)
  have hμN : 0 ≤ μ t / normP t := div_nonneg hμ.1 hN.le
  have hf_term :
      2 * (1 - (0 : ℝ)) * γ t / normP t * (f t xStar - f t (x t)) ≤
        -prop2Rho μ σ normP t * ‖x t - xStar‖ ^ 2 := by
    have hneg : f t xStar - f t (x t) ≤ -(σ t / 2 * ‖x t - xStar‖ ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hneg hμN
    rw [prop2Rho_def, hγ]
    have hid1 : 2 * (1 - (0 : ℝ)) * (μ t / 2) / normP t * (f t xStar - f t (x t)) =
        (μ t / normP t) * (f t xStar - f t (x t)) := by ring
    have hid2 : (μ t / normP t) * -(σ t / 2 * ‖x t - xStar‖ ^ 2) =
        -((μ t / 2) * (σ t / normP t)) * ‖x t - xStar‖ ^ 2 := by ring
    linarith
  have hc5_term :
      thm2C5 γ μ (fun _ ↦ 1) (fun _ ↦ 0) t * ‖(1 / normP t) • g t (x t)‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hc5 (sq_nonneg _)
  have hV_diff : lyapV xStar y z (t + 1) - lyapV xStar y z t ≤
      ((1 - β t) ^ 2 - 1) * ‖y t - z t‖ ^ 2 - prop2Rho μ σ normP t * ‖x t - xStar‖ ^ 2 := by
    rw [hc6, zero_mul, zero_mul, add_zero, hd7] at hW
    linarith
  set b : ℝ := 1 - β t
  set c : E := y t - z t
  set d : E := z t - xStar
  have hxz : x t - xStar = d + b • c := by
    dsimp only [b, c, d]
    rw [hx]
    module
  have hx_sq : ‖x t - xStar‖ ^ 2 = ‖d‖ ^ 2 + 2 * b * ⟪c, d⟫_ℝ + b ^ 2 * ‖c‖ ^ 2 := by
    rw [hxz, norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm d c]
    ring
  set m : ℝ := 1 - b ^ 2
  set ρ : ℝ := prop2Rho μ σ normP t
  set ω : ℝ := prop2Omega μ β ν σ normP t
  set A : ℝ := ρ * b ^ 2 + ν t * m
  have hb0 : 0 ≤ b := sub_nonneg.2 hβ.2
  have hb1 : b ≤ 1 := sub_le_self 1 hβ.1
  have hm0 : 0 ≤ m := by
    dsimp only [m]
    nlinarith
  have hρ0 : 0 ≤ ρ := prop2Rho_nonneg hμ.1 hσ hN.le
  have hA0 : 0 ≤ A := add_nonneg (mul_nonneg hρ0 (sq_nonneg _)) (mul_nonneg hν.1.le hm0)
  have hquad :
      (b ^ 2 - 1 - ρ * b ^ 2 + ω) * ‖c‖ ^ 2 + (-2 * ρ * b) * ⟪c, d⟫_ℝ +
        (-ρ + ω) * ‖d‖ ^ 2 ≤ 0 := by
    rcases hA0.eq_or_lt with hA_eq | hA_pos
    · have hρb2 : ρ * b ^ 2 = 0 :=
        le_antisymm (by linarith [mul_nonneg hν.1.le hm0]) (mul_nonneg hρ0 (sq_nonneg _))
      have hρb : ρ * b = 0 := by
        have hsq : (ρ * b) ^ 2 = 0 := by
          calc (ρ * b) ^ 2 = ρ * (ρ * b ^ 2) := by ring
            _ = 0 := by rw [hρb2, mul_zero]
        exact sq_eq_zero_iff.1 hsq
      have hω0 : ω ≤ 0 := by
        dsimp only [ω]
        rw [prop2Omega_def]
        refine (min_le_right _ _).trans ?_
        change (ρ * ν t * m) / A ≤ 0
        rw [← hA_eq, div_zero]
      have hc_coeff : b ^ 2 - 1 - ρ * b ^ 2 + ω ≤ 0 := by
        have hm_eq : b ^ 2 - 1 = -m := by dsimp only [m]; ring
        linarith
      have hd_coeff : -ρ + ω ≤ 0 := by linarith
      have hB0 : (-2 * ρ * b) * ⟪c, d⟫_ℝ = 0 := by
        have h2 : -2 * ρ * b = -2 * (ρ * b) := by ring
        rw [h2, hρb, mul_zero, zero_mul]
      linarith [mul_nonpos_of_nonpos_of_nonneg hc_coeff (sq_nonneg ‖c‖),
        mul_nonpos_of_nonpos_of_nonneg hd_coeff (sq_nonneg ‖d‖)]
    · have hω1 : ω ≤ (1 - ν t) * m := by
        dsimp only [ω]
        rw [prop2Omega_def]
        exact min_le_left _ _
      have hω2 : ω ≤ (ρ * ν t * m) / A := by
        dsimp only [ω]
        rw [prop2Omega_def]
        exact min_le_right _ _
      have hc_le : b ^ 2 - 1 - ρ * b ^ 2 + ω ≤ -A := by
        dsimp only [A, m]
        linarith
      have hd_le : -ρ + ω ≤ -(ρ ^ 2 * b ^ 2) / A := by
        have hAne : A ≠ 0 := hA_pos.ne'
        have hid : -ρ + (ρ * ν t * m) / A = -(ρ ^ 2 * b ^ 2) / A := by
          field_simp
          dsimp only [A]
          ring
        linarith
      have hdisc : (-2 * ρ * b) ^ 2 ≤ 4 * (-A) * (-(ρ ^ 2 * b ^ 2) / A) := by
        have hAne : A ≠ 0 := hA_pos.ne'
        field_simp
        ring_nf
        exact le_rfl
      have hqf := quadForm_nonpos_of_four_mul_le (neg_neg_of_pos hA_pos) hdisc c d
      have hc_mul : (b ^ 2 - 1 - ρ * b ^ 2 + ω) * ‖c‖ ^ 2 ≤ (-A) * ‖c‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖c‖)
      have hd_mul : (-ρ + ω) * ‖d‖ ^ 2 ≤ (-(ρ ^ 2 * b ^ 2) / A) * ‖d‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hd_le (sq_nonneg ‖d‖)
      linarith
  dsimp only [b, c, d, ρ, ω] at hV_diff hx_sq hquad ⊢
  rw [lyapV_def, lyapV_def] at hV_diff ⊢
  rw [hx_sq] at hV_diff
  linear_combination hV_diff + hquad

/-- Exponential decay of the Lyapunov candidate `lyapV xStar y z t` and iterate error
`‖x t - xStar‖ ^ 2`, together with asymptotic convergence `lyapV xStar y z t → 0` and
`x t → xStar`, for the High-Order Tuner on smooth strongly convex objectives under the uniform
ratio bound `0 < rMin ≤ σ_t / normP_t`. -/
theorem prop2_exp_decay {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {rMin ε βMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hrMin : 0 < rMin) (hr : ∀ t : ℕ, rMin ≤ σ t / normP t)
    (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hN_pos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) :
    (∀ t : ℕ, lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t) ∧
      (∃ ωMin : ℝ, 0 < ωMin ∧ ωMin ≤ 1 ∧
        (∀ t : ℕ, ωMin ≤ prop2Omega μ β ν σ normP t) ∧
        (∀ t : ℕ, lyapV xStar y z t ≤ (1 - ωMin) ^ t * lyapV xStar y z 0) ∧
        (∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0)) ∧
      Filter.Tendsto (lyapV xStar y z) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
  have hσ_pos : ∀ t : ℕ, 0 < σ t :=
    fun t ↦ (div_pos_iff_of_pos_right (hN_pos t)).1 (hrMin.trans_le (hr t))
  have hstep : ∀ t : ℕ,
      lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t := by
    intro t
    exact prop2_lyap_step_le_at (hsc t) (hσ_pos t).le (hf.hasLipschitzGrad t)
      (hmin.isMinOn t) (hN.le t) (hN_pos t) ⟨hβMin.le.trans (hβ t).1, (hβ t).2⟩
      ⟨hε.le.trans (hμ t).1, (hμ t).2⟩ (hγ t)
      ⟨hε.trans_le (hν t).1, (hν t).2.trans_lt (sub_lt_self 1 hε)⟩
      (hht.x_eq t) (hht.y_succ t) (hht.z_succ t)
  obtain ⟨hω_pos, hω_le, hω_lb, hω_sub⟩ := prop2_omega_lower_bound_of_ratio hε hβMin
    (fun t ↦ (hβ t).1) (fun t ↦ (hβ t).2) hμ hν hrMin hN_pos hr
  set ωMin : ℝ := min (ε * rMin / 4) (ε * βMin / 2)
  have h1ω_nonneg : 0 ≤ 1 - ωMin := sub_nonneg.2 hω_le
  have hdecay : ∀ t : ℕ, lyapV xStar y z t ≤ (1 - ωMin) ^ t * lyapV xStar y z 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : lyapV xStar y z (t + 1) ≤ (1 - ωMin) * lyapV xStar y z t :=
        (hstep t).trans (mul_le_mul_of_nonneg_right (hω_sub t) (lyapV_nonneg xStar y z t))
      have h2 : (1 - ωMin) * lyapV xStar y z t ≤
          (1 - ωMin) * ((1 - ωMin) ^ t * lyapV xStar y z 0) :=
        mul_le_mul_of_nonneg_left ih h1ω_nonneg
      rw [pow_succ']
      linarith
  have hx_decay : ∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0 := by
    intro t
    have hx2 := norm_x_sub_sq_le_two_mul_lyapV (xStar := xStar) (hht.x_eq t)
      ⟨hβMin.le.trans (hβ t).1, (hβ t).2⟩
    linarith [hdecay t]
  have hpow_lim : Filter.Tendsto (fun t : ℕ ↦ (1 - ωMin) ^ t) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1ω_nonneg (sub_lt_self 1 hω_pos)
  have hV_lim : Filter.Tendsto (lyapV xStar y z) Filter.atTop (𝓝 0) := by
    have hub : Filter.Tendsto (fun t : ℕ ↦ (1 - ωMin) ^ t * lyapV xStar y z 0)
        Filter.atTop (𝓝 0) := by
      simpa using hpow_lim.mul_const (lyapV xStar y z 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (lyapV_nonneg xStar y z) hdecay
  have hx_lim : Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
    have hub2 : Filter.Tendsto (fun t : ℕ ↦ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0)
        Filter.atTop (𝓝 0) := by
      have heq : (fun t : ℕ ↦ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0) =
          fun t : ℕ ↦ (1 - ωMin) ^ t * (2 * lyapV xStar y z 0) := by
        ext t
        ring
      rw [heq]
      simpa using hpow_lim.mul_const (2 * lyapV xStar y z 0)
    have hx_sq_lim : Filter.Tendsto (fun t : ℕ ↦ ‖x t - xStar‖ ^ 2) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub2
        (fun t ↦ sq_nonneg ‖x t - xStar‖) hx_decay
    have hx_norm_lim : Filter.Tendsto (fun t : ℕ ↦ ‖x t - xStar‖) Filter.atTop (𝓝 0) := by
      have hsqrt : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt (‖x t - xStar‖ ^ 2))
          Filter.atTop (𝓝 (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hx_sq_lim
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
    exact tendsto_iff_norm_sub_tendsto_zero.2 hx_norm_lim
  exact ⟨hstep, ⟨ωMin, hω_pos, hω_le, hω_lb, hdecay, hx_decay⟩, hV_lim, hx_lim⟩

/-- Exponential decay specialization of `prop2_exp_decay` under a uniform strong-convexity lower
bound `0 < σMin ≤ σ_t` (using `normP ∈ ℓ_∞` to obtain `σMin / normPMax ≤ σ_t / normP_t`). -/
theorem prop2_exp_decay_of_sigma_lb {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {σMin ε βMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hσMin : 0 < σMin) (hσ : ∀ t : ℕ, σMin ≤ σ t)
    (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hN_pos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) :
    (∀ t : ℕ, lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t) ∧
      (∃ ωMin : ℝ, 0 < ωMin ∧ ωMin ≤ 1 ∧
        (∀ t : ℕ, ωMin ≤ prop2Omega μ β ν σ normP t) ∧
        (∀ t : ℕ, lyapV xStar y z t ≤ (1 - ωMin) ^ t * lyapV xStar y z 0) ∧
        (∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0)) ∧
      Filter.Tendsto (lyapV xStar y z) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xStar) := by
  obtain ⟨normPMax, hN_le⟩ := hN.exists_upperBound
  have hNMax : 0 < normPMax := (hN_pos 0).trans_le (hN_le 0)
  exact prop2_exp_decay hf hsc (div_pos hσMin hNMax)
    (fun t ↦ div_le_div₀ (hσMin.le.trans (hσ t)) (hσ t) (hN_pos t) (hN_le t))
    hmin hN hN_pos hht hε hβMin hβ hμ hγ hν

/-- Uniform boundedness (`BddAbove`) of all state, difference, gradient, and objective
suboptimality sequences whenever `lyapV xStar y z` is uniformly bounded above along a High-Order
Tuner trajectory on smooth convex objectives with a common minimizer `xStar`. -/
theorem prop2_signals_bounded {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L γ μ β normP : ℕ → ℝ} {x y z : ℕ → E} {xStar : E}
    (hf : IsSmoothConvexBounded f g L) (hmin : HasCommonMinimizer f xStar)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc (0 : ℝ) 1)
    (hV : BddAbove (Set.range (lyapV xStar y z))) :
    BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) := by
  obtain ⟨M, hM⟩ := hV
  have hVt : ∀ t : ℕ, lyapV xStar y z t ≤ M := fun t ↦ hM (Set.mem_range_self t)
  have hz_sub : ∀ t : ℕ, ‖z t - xStar‖ ≤ Real.sqrt M := by
    intro t
    refine Real.le_sqrt_of_sq_le ?_
    have hVdef := lyapV_def xStar y z t
    linarith [hVt t, sq_nonneg ‖y t - z t‖]
  have hz_norm : ∀ t : ℕ, ‖z t‖ ≤ Real.sqrt M + ‖xStar‖ := by
    intro t
    calc ‖z t‖ = ‖(z t - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖z t - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt M + ‖xStar‖ := add_le_add_left (hz_sub t) ‖xStar‖
  have hyz_norm : ∀ t : ℕ, ‖y t - z t‖ ≤ Real.sqrt M := by
    intro t
    refine Real.le_sqrt_of_sq_le ?_
    have hVdef := lyapV_def xStar y z t
    linarith [hVt t, sq_nonneg ‖z t - xStar‖]
  have hy_norm : ∀ t : ℕ, ‖y t‖ ≤ Real.sqrt M + (Real.sqrt M + ‖xStar‖) := by
    intro t
    calc ‖y t‖ = ‖(y t - z t) + z t‖ := by rw [sub_add_cancel]
      _ ≤ ‖y t - z t‖ + ‖z t‖ := norm_add_le _ _
      _ ≤ Real.sqrt M + (Real.sqrt M + ‖xStar‖) := add_le_add (hyz_norm t) (hz_norm t)
  have hx_sub_sq : ∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ 2 * M := by
    intro t
    exact (norm_x_sub_sq_le_two_mul_lyapV (hht.x_eq t) (hβ t)).trans
      (mul_le_mul_of_nonneg_left (hVt t) zero_le_two)
  have hx_sub : ∀ t : ℕ, ‖x t - xStar‖ ≤ Real.sqrt (2 * M) :=
    fun t ↦ Real.le_sqrt_of_sq_le (hx_sub_sq t)
  have hx_norm : ∀ t : ℕ, ‖x t‖ ≤ Real.sqrt (2 * M) + ‖xStar‖ := by
    intro t
    calc ‖x t‖ = ‖(x t - xStar) + xStar‖ := by rw [sub_add_cancel]
      _ ≤ ‖x t - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ Real.sqrt (2 * M) + ‖xStar‖ := add_le_add_left (hx_sub t) ‖xStar‖
  obtain ⟨LMax, hL_le⟩ := hf.exists_upperBound
  have hLMax0 : 0 ≤ LMax := (hf.hasLipschitzGrad 0).nonneg.trans (hL_le 0)
  have hg_norm : ∀ t : ℕ, ‖g t (x t)‖ ≤ LMax * Real.sqrt (2 * M) := by
    intro t
    have hsm := hf.hasLipschitzGrad t
    have hlip := hsm.lipschitz (x t) xStar
    rw [hmin.grad_eq_zero hsm, sub_zero] at hlip
    exact hlip.trans (mul_le_mul (hL_le t) (hx_sub t) (norm_nonneg _) hLMax0)
  have hf_sub : ∀ t : ℕ, f t (x t) - f t xStar ≤ (LMax / 2) * (2 * M) := by
    intro t
    have hsm := hf.hasLipschitzGrad t
    have hsub := hsm.sub_le_half_mul_norm_sub_sq_of_isMin (hmin.isMinOn t) (x t)
    exact hsub.trans (mul_le_mul (div_le_div_of_nonneg_right (hL_le t) zero_le_two)
      (hx_sub_sq t) (sq_nonneg _) (div_nonneg hLMax0 zero_le_two))
  exact ⟨⟨Real.sqrt M, by rintro _ ⟨t, rfl⟩; exact hz_sub t⟩,
    ⟨Real.sqrt M + ‖xStar‖, by rintro _ ⟨t, rfl⟩; exact hz_norm t⟩,
    ⟨Real.sqrt M, by rintro _ ⟨t, rfl⟩; exact hyz_norm t⟩,
    ⟨Real.sqrt M + (Real.sqrt M + ‖xStar‖), by rintro _ ⟨t, rfl⟩; exact hy_norm t⟩,
    ⟨Real.sqrt (2 * M), by rintro _ ⟨t, rfl⟩; exact hx_sub t⟩,
    ⟨Real.sqrt (2 * M) + ‖xStar‖, by rintro _ ⟨t, rfl⟩; exact hx_norm t⟩,
    ⟨LMax * Real.sqrt (2 * M), by rintro _ ⟨t, rfl⟩; exact hg_norm t⟩,
    ⟨(LMax / 2) * (2 * M), by rintro _ ⟨t, rfl⟩; exact hf_sub t⟩⟩

/-- Exponential convergence and uniform signal boundedness for the High-Order Tuner on smooth
strongly convex time-varying cost functions with a common global minimizer `xStar` under the
uniform ratio lower bound `0 < rMin ≤ σ_t / normP_t`. -/
theorem prop2 {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {rMin ε βMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hrMin : 0 < rMin) (hr : ∀ t : ℕ, rMin ≤ σ t / normP t)
    (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hN_pos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) :
    (∀ t : ℕ, lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t) ∧
      (∃ ωMin : ℝ, 0 < ωMin ∧ ωMin ≤ 1 ∧
        (∀ t : ℕ, ωMin ≤ prop2Omega μ β ν σ normP t) ∧
        (∀ t : ℕ, lyapV xStar y z t ≤ (1 - ωMin) ^ t * lyapV xStar y z 0) ∧
        (∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0)) ∧
      Filter.Tendsto (lyapV xStar y z) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
      BddAbove (Set.range (lyapV xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) := by
  obtain ⟨hstep, ⟨ωMin, hω_pos, hω_le, hω_lb, hdecay, hx_decay⟩, hV_lim, hx_lim⟩ :=
    prop2_exp_decay hf hsc hrMin hr hmin hN hN_pos hht hε hβMin hβ hμ hγ hν
  have h1ω_nonneg : 0 ≤ 1 - ωMin := sub_nonneg.2 hω_le
  have h1ω_lt : 1 - ωMin < 1 := sub_lt_self 1 hω_pos
  have hV_bdd : BddAbove (Set.range (lyapV xStar y z)) := by
    refine ⟨lyapV xStar y z 0, ?_⟩
    rintro _ ⟨t, rfl⟩
    have hpow : (1 - ωMin) ^ t ≤ 1 := pow_le_one₀ h1ω_nonneg h1ω_lt.le
    exact (hdecay t).trans (mul_le_of_le_one_left (lyapV_nonneg xStar y z 0) hpow)
  have hsig := prop2_signals_bounded hf hmin hht
    (fun t ↦ ⟨hβMin.le.trans (hβ t).1, (hβ t).2⟩) hV_bdd
  exact ⟨hstep, ⟨ωMin, hω_pos, hω_le, hω_lb, hdecay, hx_decay⟩, hV_lim, hx_lim, hV_bdd, hsig⟩

/-- Specialization of `prop2` under a uniform strong-convexity lower bound `0 < σMin ≤ σ_t`. -/
theorem prop2_of_sigma_lb {f : ℕ → E → ℝ} {g : ℕ → E → E}
    {L σ γ μ β normP ν : ℕ → ℝ} {x y z : ℕ → E} {xStar : E} {σMin ε βMin : ℝ}
    (hf : IsSmoothConvexBounded f g L)
    (hsc : ∀ t : ℕ, StrongConvexOn Set.univ (σ t) (f t))
    (hσMin : 0 < σMin) (hσ : ∀ t : ℕ, σMin ≤ σ t)
    (hmin : HasCommonMinimizer f xStar)
    (hN : IsSmoothnessUpperBound L normP) (hN_pos : ∀ t : ℕ, 0 < normP t)
    (hht : IsHighOrderTuner g γ μ β normP x y z)
    (hε : 0 < ε) (hβMin : 0 < βMin)
    (hβ : ∀ t : ℕ, β t ∈ Set.Icc βMin 1)
    (hμ : ∀ t : ℕ, μ t ∈ Set.Icc ε 1)
    (hγ : ∀ t : ℕ, γ t = μ t / 2)
    (hν : ∀ t : ℕ, ν t ∈ Set.Icc ε (1 - ε)) :
    (∀ t : ℕ, lyapV xStar y z (t + 1) ≤ (1 - prop2Omega μ β ν σ normP t) * lyapV xStar y z t) ∧
      (∃ ωMin : ℝ, 0 < ωMin ∧ ωMin ≤ 1 ∧
        (∀ t : ℕ, ωMin ≤ prop2Omega μ β ν σ normP t) ∧
        (∀ t : ℕ, lyapV xStar y z t ≤ (1 - ωMin) ^ t * lyapV xStar y z 0) ∧
        (∀ t : ℕ, ‖x t - xStar‖ ^ 2 ≤ 2 * (1 - ωMin) ^ t * lyapV xStar y z 0)) ∧
      Filter.Tendsto (lyapV xStar y z) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto x Filter.atTop (𝓝 xStar) ∧
      BddAbove (Set.range (lyapV xStar y z)) ∧
      BddAbove (Set.range fun t ↦ ‖z t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t - z t‖) ∧
      BddAbove (Set.range fun t ↦ ‖y t‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t - xStar‖) ∧
      BddAbove (Set.range fun t ↦ ‖x t‖) ∧
      BddAbove (Set.range fun t ↦ ‖g t (x t)‖) ∧
      BddAbove (Set.range fun t ↦ f t (x t) - f t xStar) := by
  obtain ⟨normPMax, hN_le⟩ := hN.exists_upperBound
  have hNMax : 0 < normPMax := (hN_pos 0).trans_le (hN_le 0)
  exact prop2 hf hsc (div_pos hσMin hNMax)
    (fun t ↦ div_le_div₀ (hσMin.le.trans (hσ t)) (hσ t) (hN_pos t) (hN_le t))
    hmin hN hN_pos hht hε hβMin hβ hμ hγ hν

end StrongConvexStability

end Papers.arxiv_2405_13765
