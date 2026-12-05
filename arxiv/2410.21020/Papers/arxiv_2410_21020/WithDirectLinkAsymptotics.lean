module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21020.WithDirectLink

/-!
# High-SNR Asymptotic Outage Probability and Diversity Order With Direct Link

Formalizes Section III.B.2 (`Asymptotic Analysis`, Eq. (11), lines 221–235) of Demirkol and Kucur
(`arXiv:2410.21020v1`):
* Repaired algebraic high-SNR asymptotic expressions `chi2Asymp` (`χ₂^∞`) and
  `outageProbU1DLAsymp` (`P_1^∞`) following the source paper's `F_{‖h₀‖_F²}^∞`-based `χ₂^∞`
  integral (with `β₃*`, `(1 - F_{‖h₂‖_F²}^∞(β₃*))` prefactor, repaired binomial powers,
  `κ = 0` logarithmic branch, and `max 0 (F^∞(β₂) - F^∞(β₁))` in `χ₄^∞`);
* Exact closed-form evaluation `chi2Asymp_integral_eq` for both `κ = 0` (`Real.log`) and `κ ≠ 0`
  power branches;
* Algebraic scaling limits `tendsto_chi2Asymp_mul_rpow` and `tendsto_outageProbU1DLAsymp_mul_rpow`
  (limit `C_asymp_inf`), sandwich bounds `outageProbU1DLAsymp_highSNR_bounds`, and diversity order
  `2mN` (`diversityOrder_outageProbU1DLAsymp`);
* True exact high-SNR prefactor limit `tendsto_outageProbU1DL_mul_rpow` (limit `C_exact` integrating
  exact `gammaCDF`, strictly smaller than `C_asymp_inf`, proved in
  `outageProbU1DL_scaling_limit_lt_asymp`), high-SNR sandwich bounds
  `outageProbU1DLExact_highSNR_bounds`, and exact diversity order `2mN`
  (`diversityOrder_outageProbU1DL`).

## Main declarations

* `chi2Asymp`, `outageProbU1DLAsymp`, `chi2Asymp_integral_eq`
* `tendsto_chi2Asymp_mul_rpow`, `tendsto_outageProbU1DLAsymp_mul_rpow`,
  `outageProbU1DLAsymp_highSNR_bounds`, `diversityOrder_outageProbU1DLAsymp`
* `tendsto_outageProbU1DL_mul_rpow`, `outageProbU1DLExact_highSNR_bounds`,
  `outageProbU1DL_scaling_limit_lt_asymp`, `diversityOrder_outageProbU1DL`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section III.B.2
  (`Asymptotic Analysis`, Eq. (11), lines 221–235).

## Formalization Notes

* Line 222 writes `(F^∞(τ₂*) + F^∞(β₃) - F^∞(β₂)) F^∞(θ₁)` (negative when `β₃ < β₂`), omits
  `χ₁^∞` (`O(P_S^{-2m(N+1)})`), uses `β₂*` instead of `β₃*` in `χ₂^∞`, and applies `F_{‖h₀‖_F²}^∞`
  to the `O(1)` argument `(σ²/(η P_{th}))(γ_{th_1} - β)`, strictly overestimating `gammaCDF` so
  `0 < C_exact < C_asymp_inf` (`P₁(P_S) / P₁^∞(P_S) ↛ 1`).
* Eq. (11) (`\label{Equation28}`, lines 227–232) omits `(1 - F_{‖h_2‖_F^2}^∞(β₃*))`, prints
  `(a_1/a_2)^{mN}` and `((γ_{th_1} a_1/a_2 - 1)/σ²)^{mN-p}` instead of
  `(a_1/a_2)^p (γ_{th_1} - a_1/a_2)^{mN-p} σ^{2p}`, and sets the log branch at `κ = 1` rather than
  `κ = 0`.
* Lines 235 and 263 state diversity order `2m(N + 1)` instead of the true diversity order `2mN`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Topology Interval

namespace Papers.arxiv_2410_21020

/-! ### High-SNR asymptotic analysis and diversity order (Section III.B.2, Eq. (11)) -/

/-- Repaired algebraic high-SNR expression `χ₂^∞` for the source's `F_{‖h₀‖_F²}^∞`-based `χ₂^∞`
integral (Eq. (11), of `arXiv:2410.21020v1` with the
`(1 - F_{‖h_2‖_F^2}^∞(β₃*))` prefactor, corrected binomial powers `(a_1/a_2)^p`,
`(γ_{th_1} - a_1/a_2)^{mN - p}`, `σ^{2p}`, and logarithmic branch at `κ = 0`). -/
def chi2Asymp (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let th1 := theta1 a1 a2 σ2 P_S γth1
  let b3s := beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
  let eps1 := 1 / σ2
  let eps2 := 1 / (a2 * (P_S / 2) * th1 + σ2)
  (1 - (m / Ω2 * b3s) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
    (((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
      ((m * σ2 / (η * P_th * Ω0)) ^ (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ)) *
      ∑ t ∈ Finset.range (2 * m * N), ∑ p ∈ Finset.range (m * N + 1),
        ((2 * m * N - 1).choose t : ℝ) * ((m * N).choose p : ℝ) *
          (-σ2) ^ (2 * m * N - 1 - t) * (a1 / a2) ^ p *
          (γth1 - a1 / a2) ^ (m * N - p) * σ2 ^ p *
          if (p : ℝ) - (t : ℝ) - 1 = 0 then
            Real.log eps1 - Real.log eps2
          else
            (eps1 ^ ((p : ℝ) - (t : ℝ) - 1) - eps2 ^ ((p : ℝ) - (t : ℝ) - 1)) /
              ((p : ℝ) - (t : ℝ) - 1))

/-- Repaired algebraic high-SNR expression `P_1^∞` for `U_1` with direct link following
Section III.B.2's `F_{‖h₀‖_F²}^∞` model (`χ₂^∞` + `χ₃^∞` + `χ₄^∞`). -/
def outageProbU1DLAsymp (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let th1 := theta1 a1 a2 σ2 P_S γth1
  let f2Inf (x : ℝ) := (m / Ω2 * x) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)
  let f1Inf (y : ℝ) := (m / Ω1 * y) ^ (2 * m * N) / Real.Gamma ((2 * m * N + 1 : ℕ) : ℝ)
  chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    (f2Inf (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) +
      max 0 (f2Inf (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
        f2Inf (beta1 η ρ ϖ σSI2 P_S P_th))) * f1Inf th1

/-- Unfolding lemma for `chi2Asymp`. -/
theorem chi2Asymp_def (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let th1 := theta1 a1 a2 σ2 P_S γth1
      let b3s := beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
      let eps1 := 1 / σ2
      let eps2 := 1 / (a2 * (P_S / 2) * th1 + σ2)
      (1 - (m / Ω2 * b3s) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
        (((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          ((m * σ2 / (η * P_th * Ω0)) ^ (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ)) *
          ∑ t ∈ Finset.range (2 * m * N), ∑ p ∈ Finset.range (m * N + 1),
            ((2 * m * N - 1).choose t : ℝ) * ((m * N).choose p : ℝ) *
              (-σ2) ^ (2 * m * N - 1 - t) * (a1 / a2) ^ p *
              (γth1 - a1 / a2) ^ (m * N - p) * σ2 ^ p *
              if (p : ℝ) - (t : ℝ) - 1 = 0 then
                Real.log eps1 - Real.log eps2
              else
                (eps1 ^ ((p : ℝ) - (t : ℝ) - 1) - eps2 ^ ((p : ℝ) - (t : ℝ) - 1)) /
                  ((p : ℝ) - (t : ℝ) - 1)) := by rfl

/-- Unfolding lemma for `outageProbU1DLAsymp`. -/
theorem outageProbU1DLAsymp_def (m N : ℕ) (Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let th1 := theta1 a1 a2 σ2 P_S γth1
      let f2Inf (x : ℝ) := (m / Ω2 * x) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)
      let f1Inf (y : ℝ) := (m / Ω1 * y) ^ (2 * m * N) / Real.Gamma ((2 * m * N + 1 : ℕ) : ℝ)
      chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        (f2Inf (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) +
          max 0 (f2Inf (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
            f2Inf (beta1 η ρ ϖ σSI2 P_S P_th))) * f1Inf th1 := by rfl

private lemma integral_u_sub_rpow_eq_log_or_rpow (t p : ℕ) {u_lo u_hi : ℝ}
    (hulo : 0 < u_lo) (hulohi : u_lo ≤ u_hi) :
    ∫ u in u_lo..u_hi, u ^ ((t : ℝ) - (p : ℝ)) =
      if (p : ℝ) - (t : ℝ) - 1 = 0 then
        Real.log (1 / u_lo) - Real.log (1 / u_hi)
      else
        ((1 / u_lo) ^ ((p : ℝ) - (t : ℝ) - 1) - (1 / u_hi) ^ ((p : ℝ) - (t : ℝ) - 1)) /
          ((p : ℝ) - (t : ℝ) - 1) := by
  let kap : ℝ := (p : ℝ) - (t : ℝ) - 1
  by_cases hkap : kap = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkap h]
    have hexp : (t : ℝ) - (p : ℝ) = (-1 : ℝ) := by dsimp [kap] at hkap; linarith
    have hcongr : ∀ u ∈ uIcc u_lo u_hi, u ^ ((t : ℝ) - (p : ℝ)) = u⁻¹ := by
      intro u _
      rw [hexp, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr hcongr,
      integral_inv_of_pos hulo (hulo.trans_le hulohi),
      one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_div (hulo.trans_le hulohi).ne' hulo.ne']
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkap]
    have hne : (t : ℝ) - (p : ℝ) ≠ (-1 : ℝ) := by
      intro heq
      apply hkap
      dsimp [kap]
      linarith
    rw [integral_rpow (Or.inr ⟨hne, fun h0 ↦ absurd h0
      (Set.notMem_uIcc_of_lt hulo (hulo.trans_le hulohi))⟩)]
    have hexp : (t : ℝ) - (p : ℝ) + 1 = -kap := by dsimp [kap]; ring
    rw [hexp, one_div, one_div, Real.inv_rpow hulo.le, Real.inv_rpow (hulo.trans_le hulohi).le,
      ← Real.rpow_neg hulo.le, ← Real.rpow_neg (hulo.trans_le hulohi).le]
    dsimp [kap] at hkap ⊢
    field_simp [hkap]
    ring

/-- Exact closed-form evaluation of the source paper's `F_{‖h₀‖_F²}^∞`-based asymptotic integral
`χ₂^∞` (repaired Eq. (11), of `arXiv:2410.21020v1`, with `β₃*`). -/
theorem chi2Asymp_integral_eq {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (ha : a2 * γth1 < a1) :
    (1 - (m / Ω2 * beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ^ (2 * m) /
        Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
      ∫ y in (0 : ℝ)..theta1 a1 a2 σ2 P_S γth1,
        ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          y ^ (2 * m * N - 1) *
          (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ (m * N) /
            Real.Gamma ((m * N + 1 : ℕ) : ℝ)) =
      chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  let k1 : ℕ := 2 * m * N
  let k0 : ℕ := m * N
  have hk1_ge : 1 ≤ k1 := by dsimp [k1]; nlinarith
  let th1 : ℝ := theta1 a1 a2 σ2 P_S γth1
  have hth1 : 0 < th1 := theta1_pos hσ2 hPS hγ1 ha
  let A : ℝ := a2 * (P_S / 2)
  have hA : 0 < A := by positivity
  let u_lo : ℝ := σ2
  let u_hi : ℝ := A * th1 + σ2
  have hulo : 0 < u_lo := hσ2
  have hulohi : u_lo ≤ u_hi := by dsimp [u_lo, u_hi]; linarith [mul_pos hA hth1]
  let c0 : ℝ := γth1 - a1 / a2
  let c1 : ℝ := a1 * σ2 / a2
  let g_u : ℝ → ℝ := fun u ↦
    ((m / Ω1) ^ k1 / Real.Gamma (k1 : ℝ)) * ((u - σ2) / A) ^ (k1 - 1) *
      (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S ((u - σ2) / A)))) ^ k0 /
        Real.Gamma ((k0 + 1 : ℕ) : ℝ))
  have hcomp : ∀ y : ℝ,
      ((m / Ω1) ^ k1 / Real.Gamma (k1 : ℝ)) * y ^ (k1 - 1) *
        (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ k0 /
          Real.Gamma ((k0 + 1 : ℕ) : ℝ)) = g_u (A * y + σ2) := by
    intro y
    have hy_eq : (A * y + σ2 - σ2) / A = y := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ y hA.ne']
    dsimp [g_u]
    rw [hy_eq]
  have hcov : ∫ y in (0 : ℝ)..th1, g_u (A * y + σ2) = A⁻¹ * ∫ u in u_lo..u_hi, g_u u := by
    have h0 : A * 0 + σ2 = u_lo := by dsimp [u_lo]; ring
    have h1 : A * th1 + σ2 = u_hi := rfl
    rw [intervalIntegral.integral_comp_mul_add g_u hA.ne' σ2, h0, h1, smul_eq_mul]
  have hcongr_u : ∀ u ∈ uIcc u_lo u_hi,
      A⁻¹ * g_u u =
        (((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          ((m * σ2 / (η * P_th * Ω0)) ^ (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ))) *
          ((u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ k0) := by
    intro u hu
    rw [uIcc_of_le hulohi] at hu
    have hupos : 0 < u := hulo.trans_le hu.1
    have hsinr : γth1 - sinr11 a1 a2 σ2 P_S ((u - σ2) / A) = c0 + c1 * u⁻¹ := by
      dsimp [A, c0, c1]
      rw [sinr11_def]
      have hden : a2 * (P_S / 2) * ((u - σ2) / (a2 * (P_S / 2))) + σ2 = u := by
        field_simp [ha2.ne', hPS.ne']
        ring
      rw [hden]
      field_simp [ha2.ne', hPS.ne', hupos.ne']
      ring
    have hAk : A ^ (k1 - 1) * A = A ^ k1 := by
      cases hk1 : k1 with
      | zero => omega
      | succ n => simp [pow_succ]
    have hpref1 : A⁻¹ * ((m / Ω1) ^ k1 / Real.Gamma (k1 : ℝ)) * ((u - σ2) / A) ^ (k1 - 1) =
        ((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          (u - σ2) ^ (k1 - 1) := by
      rw [div_pow (u - σ2) A]
      dsimp [k1, A] at hAk ⊢
      have hdiv : (m / Ω1) ^ (2 * m * N) / (a2 * (P_S / 2)) ^ (2 * m * N) =
          (2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) := by
        rw [← div_pow]
        congr 1
        field_simp [ha2.ne', hPS.ne', hΩ1.ne']
      calc
        (a2 * (P_S / 2))⁻¹ * ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            ((u - σ2) ^ (2 * m * N - 1) / (a2 * (P_S / 2)) ^ (2 * m * N - 1))
            = ((m / Ω1) ^ (2 * m * N) /
                ((a2 * (P_S / 2)) ^ (2 * m * N - 1) * (a2 * (P_S / 2)))) /
                Real.Gamma ((2 * m * N : ℕ) : ℝ) * (u - σ2) ^ (2 * m * N - 1) := by ring
        _ = ((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
              (u - σ2) ^ (2 * m * N - 1) := by rw [hAk, hdiv]
    have hpref0 : ((m / Ω0) * (σ2 / (η * P_th) * (c0 + c1 * u⁻¹))) ^ k0 /
          Real.Gamma ((k0 + 1 : ℕ) : ℝ) =
        ((m * σ2 / (η * P_th * Ω0)) ^ (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ)) *
          (c0 + c1 * u⁻¹) ^ k0 := by
      have hm0 : (m / Ω0) * (σ2 / (η * P_th) * (c0 + c1 * u⁻¹)) =
          (m * σ2 / (η * P_th * Ω0)) * (c0 + c1 * u⁻¹) := by
        field_simp [hΩ0.ne', hη.ne', hPth.ne']
      rw [hm0, mul_pow]
      dsimp [k0]
      ring
    dsimp [g_u]
    rw [hsinr]
    calc
      A⁻¹ * (((m / Ω1) ^ k1 / Real.Gamma (k1 : ℝ)) * ((u - σ2) / A) ^ (k1 - 1) *
          (((m / Ω0) * (σ2 / (η * P_th) * (c0 + c1 * u⁻¹))) ^ k0 /
            Real.Gamma ((k0 + 1 : ℕ) : ℝ)))
          = (A⁻¹ * ((m / Ω1) ^ k1 / Real.Gamma (k1 : ℝ)) * ((u - σ2) / A) ^ (k1 - 1)) *
              (((m / Ω0) * (σ2 / (η * P_th) * (c0 + c1 * u⁻¹))) ^ k0 /
                Real.Gamma ((k0 + 1 : ℕ) : ℝ)) := by ring
      _ = (((2 * m / (a2 * P_S * Ω1)) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            ((m * σ2 / (η * P_th * Ω0)) ^ (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ))) *
            ((u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ k0) := by
          rw [hpref1, hpref0]
          ring
  have hcongr_sum : ∀ u ∈ uIcc u_lo u_hi,
      (u - σ2) ^ (k1 - 1) * (c0 + c1 * u⁻¹) ^ k0 =
        ∑ t ∈ Finset.range k1, ∑ p ∈ Finset.range (k0 + 1),
          (((k1 - 1).choose t : ℝ) * (k0.choose p : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * (a1 / a2) ^ p *
            (γth1 - a1 / a2) ^ (k0 - p) * σ2 ^ p) *
            u ^ ((t : ℝ) - (p : ℝ)) := by
    intro u hu
    rw [uIcc_of_le hulohi] at hu
    have hupos : 0 < u := hulo.trans_le hu.1
    have h1 : (u - σ2) ^ (k1 - 1) =
        ∑ t ∈ Finset.range k1, ((k1 - 1).choose t : ℝ) * (-σ2) ^ (k1 - 1 - t) * u ^ t := by
      have hsub : k1 - 1 + 1 = k1 := Nat.sub_add_cancel hk1_ge
      rw [sub_eq_add_neg, add_pow, hsub]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    have h2 : (c0 + c1 * u⁻¹) ^ k0 =
        ∑ p ∈ Finset.range (k0 + 1), (k0.choose p : ℝ) * c0 ^ (k0 - p) * c1 ^ p * u⁻¹ ^ p := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_pow]
      ring
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k1) rfl fun t _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range (k0 + 1)) rfl fun p _ ↦ ?_
    have hupow : u ^ t * u⁻¹ ^ p = u ^ ((t : ℝ) - (p : ℝ)) := by
      rw [inv_pow, ← div_eq_mul_inv, ← Real.rpow_natCast u t, ← Real.rpow_natCast u p,
        ← Real.rpow_sub hupos]
    dsimp [c0, c1]
    rw [div_pow, mul_pow]
    calc
      ((k1 - 1).choose t : ℝ) * (-σ2) ^ (k1 - 1 - t) * u ^ t *
          ((k0.choose p : ℝ) * (γth1 - a1 / a2) ^ (k0 - p) *
            (a1 ^ p * σ2 ^ p / a2 ^ p) * u⁻¹ ^ p)
          = (((k1 - 1).choose t : ℝ) * (k0.choose p : ℝ) *
              (-σ2) ^ (k1 - 1 - t) * (a1 / a2) ^ p *
              (γth1 - a1 / a2) ^ (k0 - p) * σ2 ^ p) * (u ^ t * u⁻¹ ^ p) := by
            rw [div_pow]; ring
      _ = (((k1 - 1).choose t : ℝ) * (k0.choose p : ℝ) *
            (-σ2) ^ (k1 - 1 - t) * (a1 / a2) ^ p *
            (γth1 - a1 / a2) ^ (k0 - p) * σ2 ^ p) *
            u ^ ((t : ℝ) - (p : ℝ)) := by rw [hupow]
  have hint_term : ∀ t ∈ Finset.range k1, ∀ p ∈ Finset.range (k0 + 1),
      IntervalIntegrable (fun u : ℝ ↦
        (((k1 - 1).choose t : ℝ) * (k0.choose p : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * (a1 / a2) ^ p *
          (γth1 - a1 / a2) ^ (k0 - p) * σ2 ^ p) *
          u ^ ((t : ℝ) - (p : ℝ))) volume u_lo u_hi := by
    intro t _ p _
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hulohi]
    intro u hu
    have hupos : 0 < u := hulo.trans_le hu.1
    exact (continuousAt_const.mul
      (continuousAt_rpow_const u _ (Or.inl hupos.ne'))).continuousWithinAt
  have hsum_int : ∀ (ι : Type) (s : Finset ι) (f : ι → ℝ → ℝ),
      (∀ i ∈ s, IntervalIntegrable (f i) volume u_lo u_hi) →
      ∫ u in u_lo..u_hi, (∑ i ∈ s, f i) u = ∑ i ∈ s, ∫ u in u_lo..u_hi, f i u := by
    intro ι s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi, Pi.add_apply]
      rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]
  rw [chi2Asymp_def]
  dsimp only
  congr 1
  change ∫ y in (0 : ℝ)..th1,
    ((m / Ω1) ^ k1 / Real.Gamma (k1 : ℝ)) * y ^ (k1 - 1) *
      (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ k0 /
        Real.Gamma ((k0 + 1 : ℕ) : ℝ)) = _
  simp_rw [hcomp]
  rw [hcov, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hcongr_u,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_congr hcongr_sum]
  have hsum_t_fn : ∀ u : ℝ,
      (∑ t ∈ Finset.range k1, ∑ p ∈ Finset.range (k0 + 1),
        (((k1 - 1).choose t : ℝ) * (k0.choose p : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * (a1 / a2) ^ p *
          (γth1 - a1 / a2) ^ (k0 - p) * σ2 ^ p) *
          u ^ ((t : ℝ) - (p : ℝ))) =
      (∑ t ∈ Finset.range k1, ∑ p ∈ Finset.range (k0 + 1), fun x : ℝ ↦
        (((k1 - 1).choose t : ℝ) * (k0.choose p : ℝ) *
          (-σ2) ^ (k1 - 1 - t) * (a1 / a2) ^ p *
          (γth1 - a1 / a2) ^ (k0 - p) * σ2 ^ p) *
          x ^ ((t : ℝ) - (p : ℝ))) u := by
    intro u; simp
  simp_rw [hsum_t_fn]
  rw [hsum_int _ (Finset.range k1) _ fun t ht ↦
    IntervalIntegrable.sum (Finset.range (k0 + 1)) (hint_term t ht)]
  congr 1
  refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range k1) rfl fun t ht ↦ ?_
  rw [hsum_int _ (Finset.range (k0 + 1)) _ (hint_term t ht)]
  refine Finset.sum_congr (M := ℝ) (s₁ := Finset.range (k0 + 1)) rfl fun p hp ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_u_sub_rpow_eq_log_or_rpow t p hulo hulohi]

/-- Exact high-SNR scaling limit of `P_S ^ (2mN) * P_1(P_S)` as `P_S → ∞`. -/
theorem tendsto_outageProbU1DL_mul_rpow {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S ↦
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
          outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop
      (nhds (∫ t in (0 : ℝ)..(2 * γth1 * σ2 / (a1 - a2 * γth1)),
        ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          t ^ (2 * m * N - 1) *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
            (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2))))) := by
  let k2 : ℕ := 2 * m
  let k1 : ℕ := 2 * m * N
  let k0 : ℕ := m * N
  have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by dsimp [k2]; exact_mod_cast (by omega : 0 < 2 * m)
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by dsimp [k1]; exact_mod_cast (by nlinarith : 0 < 2 * m * N)
  have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by dsimp [k0]; exact_mod_cast (by nlinarith : 0 < m * N)
  let r2 : ℝ := m / Ω2
  let r1 : ℝ := m / Ω1
  let r0 : ℝ := m / Ω0
  have hr2 : 0 < r2 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ2
  have hr1 : 0 < r1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
  have hr0 : 0 < r0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
  have hphi1 : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  have hT1 : 0 < T1 := div_pos (by positivity) (sub_pos.mpr ha')
  let B1 : ℝ := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  have hB1 : 0 < B1 := div_pos (mul_pos hPth (sub_pos.mpr hloop)) hρ
  let B2 : ℝ := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hB2 : 0 < B2 := by
    dsimp [B2]
    have hnum : 0 < σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th := by positivity
    exact div_pos (mul_pos (by positivity) hnum) (mul_pos h1ρ (sub_pos.mpr ha'))
  let B3 : ℝ := max B1 B2
  have hB3 : 0 < B3 := lt_of_lt_of_le hB1 (le_max_left _ _)
  have hth1_eq : ∀ P_S : ℝ, P_S ≠ 0 → theta1 a1 a2 σ2 P_S γth1 = T1 / P_S := by
    intro P_S hPS
    rw [theta1_def]
    dsimp [T1]
    field_simp [hPS, hσ2.ne']
  have hb1_eq : ∀ P_S : ℝ, beta1 η ρ ϖ σSI2 P_S P_th = B1 / P_S := by
    intro P_S
    rw [beta1_def]
    dsimp [B1]
    ring
  have hb2_eq : ∀ P_S : ℝ, P_S ≠ 0 → beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = B2 / P_S := by
    intro P_S hPS
    rw [beta2_def]
    dsimp [B2]
    field_simp [hPS, h1ρ.ne', (sub_pos.mpr ha').ne']
  have hb3s_eq : ∀ {P_S : ℝ}, 0 < P_S →
      beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = B3 / P_S := by
    intro P_S hPS
    rw [beta3Star_def, hb1_eq, hb2_eq P_S hPS.ne', ← max_div_div_right hPS.le]
  -- Part A: `P_S ^ (2 * m * N) * chi2X21Integral ... → C_asymp`
  let f_lim : ℝ → ℝ := fun t ↦
    ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
      t ^ (2 * m * N - 1) *
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
        (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))
  let C_asymp : ℝ := ∫ t in (0 : ℝ)..T1, f_lim t
  have hflim_cont : ContinuousOn f_lim (Icc 0 T1) := by
    intro t ht
    have hden : a2 * (t / 2) + σ2 ≠ 0 := by have := ht.1; positivity
    have hcont_at : ContinuousAt f_lim t := by
      dsimp [f_lim]
      fun_prop (disch := assumption)
    exact hcont_at.continuousWithinAt
  have hflim_nonneg : ∀ t ∈ Icc 0 T1, 0 ≤ f_lim t := fun t ht ↦
    mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hr1.le _)
      (Real.Gamma_pos_of_pos hk1_pos).le) (pow_nonneg ht.1 _)) (gammaCDF_nonneg _ _ _)
  have hx21_scaled : ∀ {P_S : ℝ}, 0 < P_S →
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1 =
      ∫ t in (0 : ℝ)..T1, Real.exp (-(r1 * t / P_S)) * f_lim t := by
    intro P_S hPS
    rw [chi2X21Integral_def]
    dsimp only
    rw [hth1_eq P_S hPS.ne']
    let g : ℝ → ℝ := fun y ↦
      gammaPDFReal (k1 : ℝ) r1 y *
        gammaCDF (k0 : ℝ) r0 (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))
    have hcov : ∫ y in (0 : ℝ)..(T1 / P_S), g y =
        P_S⁻¹ * ∫ t in (0 : ℝ)..T1, g (t / P_S) := by
      have heq_fn : ∀ t : ℝ, g (t / P_S) = g (P_S⁻¹ * t) := fun t ↦ by
        rw [div_eq_inv_mul]
      have hcov'' := intervalIntegral.integral_comp_mul_left g (inv_ne_zero hPS.ne')
        (a := 0) (b := T1)
      simp only [mul_zero, inv_inv, smul_eq_mul, inv_mul_eq_div] at hcov''
      rw [hcov'', ← mul_assoc, inv_mul_cancel₀ hPS.ne', one_mul]
    change P_S ^ (2 * (m * N : ℕ) : ℝ) * ∫ y in (0 : ℝ)..(T1 / P_S), g y = _
    rw [hcov, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT1.le] at ht
    have ht_div_nonneg : 0 ≤ t / P_S := div_nonneg ht.1 hPS.le
    dsimp [g, f_lim]
    rw [sinr11_def]
    rw [TauCeti.Probability.gammaPDFReal_of_nonneg ht_div_nonneg]
    have hk1_ge : 1 ≤ 2 * m * N := by nlinarith
    have hpow_nat : (2 * (m * N : ℕ) : ℝ) = ((2 * m * N : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hnat_sub : ((k1 : ℝ) - 1) = ((2 * m * N - 1 : ℕ) : ℝ) := by
      dsimp [k1]
      rw [Nat.cast_sub hk1_ge, Nat.cast_one]
    rw [hpow_nat, hnat_sub, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, div_pow t P_S]
    have hsinr_eq : a1 * (P_S / 2) * (t / P_S) / (a2 * (P_S / 2) * (t / P_S) + σ2) =
        a1 * (t / 2) / (a2 * (t / 2) + σ2) := by
      have hnum : a1 * (P_S / 2) * (t / P_S) = a1 * (t / 2) := by field_simp [hPS.ne']
      have hden : a2 * (P_S / 2) * (t / P_S) = a2 * (t / 2) := by field_simp [hPS.ne']
      rw [hnum, hden]
    have hexp_eq : -(r1 * (t / P_S)) = -(r1 * t / P_S) := by ring
    have hPk : P_S ^ (2 * m * N - 1) * P_S = P_S ^ (2 * m * N) := by
      cases h2mN : 2 * m * N with
      | zero => omega
      | succ n => simp [pow_succ]
    rw [hsinr_eq, hexp_eq]
    calc
      P_S ^ (2 * m * N) * P_S⁻¹ *
          (r1 ^ (2 * m * N) / Real.Gamma (k1 : ℝ) *
            (t ^ (2 * m * N - 1) / P_S ^ (2 * m * N - 1)) * Real.exp (-(r1 * t / P_S)) *
            gammaCDF (k0 : ℝ) r0 (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2))))
          = (P_S ^ (2 * m * N) / (P_S ^ (2 * m * N - 1) * P_S)) *
              (Real.exp (-(r1 * t / P_S)) *
                ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ) *
                  t ^ (2 * m * N - 1) *
                  gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
                    (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2))))) := by
            dsimp [k1, k0, r1, r0]
            ring
      _ = Real.exp (-(r1 * t / P_S)) *
            ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ) *
              t ^ (2 * m * N - 1) *
              gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
                (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) := by
            rw [hPk, div_self (pow_ne_zero _ hPS.ne'), one_mul]
  have hlim_x21 : Tendsto (fun P_S ↦
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1) atTop (nhds C_asymp) := by
    have hlow : Tendsto (fun P_S ↦ Real.exp (-(r1 * T1 / P_S)) * C_asymp) atTop (nhds C_asymp) := by
      have hdiv : Tendsto (fun P_S : ℝ ↦ r1 * T1 / P_S) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have harg : Tendsto (fun P_S : ℝ ↦ -(r1 * T1 / P_S)) atTop (nhds 0) := by
        simpa using hdiv.neg
      simpa using (harg.rexp.mul_const C_asymp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      rw [hx21_scaled hPS, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hT1.le
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hT1.le]; exact continuousOn_const.mul hflim_cont))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hT1.le]
          exact (((continuous_const.mul continuous_id).div_const P_S).neg.rexp.continuousOn).mul
            hflim_cont))
        fun t ht ↦ ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hflim_nonneg t ht)
      exact neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hr1.le) hPS.le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      rw [hx21_scaled hPS]
      refine intervalIntegral.integral_mono_on hT1.le
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hT1.le]
          exact (((continuous_const.mul continuous_id).div_const P_S).neg.rexp.continuousOn).mul
            hflim_cont))
        (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hT1.le]; exact hflim_cont))
        fun t ht ↦ ?_
      exact mul_le_of_le_one_left (hflim_nonneg t ht)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg hr1.le ht.1) hPS.le)))
  -- Part B: `1 - gammaCDF k2 r2 (beta3Star ...) → 1`
  have hlim_1sub : Tendsto (fun P_S ↦
      1 - gammaCDF (k2 : ℝ) r2 (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) atTop (nhds 1) := by
    have hb3_lim :
        Tendsto (fun P_S ↦ beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) atTop (nhds 0) := by
      have h0 : Tendsto (fun P_S : ℝ ↦ B3 / P_S) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      exact (hb3s_eq hPS).symm
    have hcdf0 : gammaCDF (k2 : ℝ) r2 0 = 0 := gammaCDF_of_nonpos hr2.le le_rfl
    simpa [hcdf0] using
      tendsto_const_nhds.sub ((continuous_gammaCDF (k2 : ℝ) r2).continuousAt.tendsto.comp hb3_lim)
  have hlim_chi2 : Tendsto (fun P_S ↦
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) atTop (nhds C_asymp) := by
    have heq : (fun P_S ↦ P_S ^ (2 * (m * N : ℕ) : ℝ) *
        chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) =
        fun P_S ↦ (1 - gammaCDF (k2 : ℝ) r2 (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
          (P_S ^ (2 * (m * N : ℕ) : ℝ) *
            chi2X21Integral m N Ω1 Ω0 a1 a2 η σ2 P_S P_th γth1) := by
      ext P_S; rw [chi2_def]; ring
    rw [heq]
    simpa using hlim_1sub.mul hlim_x21
  -- Part C: `P_S ^ (2 * m * N) * (chi1 + chi3 + chi4) → 0`
  let C_rem : ℝ :=
    ((r2 * B3) ^ (k2 : ℝ) / Real.Gamma ((k2 : ℝ) + 1)) *
      ((r1 * T1) ^ (k1 : ℝ) / Real.Gamma ((k1 : ℝ) + 1))
  have hrem_bound : ∀ {P_S : ℝ}, 0 < P_S →
      0 ≤ P_S ^ (2 * (m * N : ℕ) : ℝ) *
        (chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
          chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
          chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ∧
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        (chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
          chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
          chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ≤
        3 * C_rem * P_S ^ (-(2 * (m : ℝ))) := by
    intro P_S hPS
    have h1_nn : 0 ≤ chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 :=
      chi1Integral_nonneg hm hN hΩ2 hΩ1 hΩ0 ha2 hη hρ hρ1 hϖ hSI hσ2 hPS hγ1 hloop ha
    have h3_nn : 0 ≤ chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
      rw [chi3_def]
      exact mul_nonneg (gammaCDF_nonneg _ _ _) (gammaCDF_nonneg _ _ _)
    have h4_nn : 0 ≤ chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
      rw [chi4_def]
      exact mul_nonneg (le_max_left 0 _) (gammaCDF_nonneg _ _ _)
    have hF1_le : gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1) ≤
        ((r1 * T1) ^ (k1 : ℝ) / Real.Gamma ((k1 : ℝ) + 1)) *
          P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by
      have hle := gammaCDF_le_rpow hk1_pos hr1 (theta1_pos hσ2 hPS hγ1 ha').le
      rw [hth1_eq P_S hPS.ne'] at hle
      have hpow : (r1 * (T1 / P_S)) ^ (k1 : ℝ) =
          (r1 * T1) ^ (k1 : ℝ) * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by
        have h1 : r1 * (T1 / P_S) = (r1 * T1) / P_S := by ring
        have h2 : (k1 : ℝ) = (2 * (m * N : ℕ) : ℝ) := by
          dsimp [k1]; simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
        rw [h1, Real.div_rpow (mul_nonneg hr1.le hT1.le) hPS.le, div_eq_mul_inv,
          ← Real.rpow_neg hPS.le, h2]
      rw [hpow] at hle
      rw [hth1_eq P_S hPS.ne']
      calc
        gammaCDF (k1 : ℝ) r1 (T1 / P_S)
            ≤ (r1 * T1) ^ (k1 : ℝ) * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) /
                Real.Gamma ((k1 : ℝ) + 1) := hle
        _ = ((r1 * T1) ^ (k1 : ℝ) / Real.Gamma ((k1 : ℝ) + 1)) *
              P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by ring
    have hF2_B3 : gammaCDF (k2 : ℝ) r2 (B3 / P_S) ≤
        ((r2 * B3) ^ (k2 : ℝ) / Real.Gamma ((k2 : ℝ) + 1)) * P_S ^ (-(2 * (m : ℝ))) := by
      have hle := gammaCDF_le_rpow hk2_pos hr2 (div_nonneg hB3.le hPS.le)
      have hpow : (r2 * (B3 / P_S)) ^ (k2 : ℝ) =
          (r2 * B3) ^ (k2 : ℝ) * P_S ^ (-(2 * (m : ℝ))) := by
        have h1 : r2 * (B3 / P_S) = (r2 * B3) / P_S := by ring
        have h2 : (k2 : ℝ) = 2 * (m : ℝ) := by dsimp [k2]; push_cast; ring
        rw [h1, Real.div_rpow (mul_nonneg hr2.le hB3.le) hPS.le, div_eq_mul_inv,
          ← Real.rpow_neg hPS.le, h2]
      rw [hpow] at hle
      calc
        gammaCDF (k2 : ℝ) r2 (B3 / P_S)
            ≤ (r2 * B3) ^ (k2 : ℝ) * P_S ^ (-(2 * (m : ℝ))) / Real.Gamma ((k2 : ℝ) + 1) := hle
        _ = ((r2 * B3) ^ (k2 : ℝ) / Real.Gamma ((k2 : ℝ) + 1)) * P_S ^ (-(2 * (m : ℝ))) := by ring
    have hchi1_le : chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ≤
        gammaCDF (k2 : ℝ) r2 (B3 / P_S) * gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1) := by
      rw [chi1Integral_def]
      dsimp only
      split_ifs with hlt
      · let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
        let b1 := beta1 η ρ ϖ σSI2 P_S P_th
        let th1 := theta1 a1 a2 σ2 P_S γth1
        have hstep_y : ∀ x ∈ Icc t3 b1,
            ∫ y in (0 : ℝ)..th1,
              gammaPDFReal (k1 : ℝ) r1 y *
                gammaCDF (k0 : ℝ) r0
                  ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) ≤
            gammaCDF (k1 : ℝ) r1 th1 := by
          intro x _
          have hth1_pos := theta1_pos hσ2 hPS hγ1 ha'
          have hint_lhs_y : IntervalIntegrable (fun y ↦ gammaPDFReal (k1 : ℝ) r1 y *
              gammaCDF (k0 : ℝ) r0
                ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)))
              volume 0 th1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hth1_pos.le]
            refine (TauCeti.Probability.integrable_gammaPDFReal hk1_pos hr1).integrableOn.mono'
              ((TauCeti.Probability.integrable_gammaPDFReal
                hk1_pos hr1).aestronglyMeasurable.restrict.mul
                ((continuous_gammaCDF _ _).measurable.comp
                  (by simp only [sinr11_def]; fun_prop)).aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
            rw [Real.norm_of_nonneg
              (mul_nonneg (gammaPDFReal_nonneg hk1_pos hr1 y) (gammaCDF_nonneg _ _ _))]
            exact mul_le_of_le_one_right
              (gammaPDFReal_nonneg hk1_pos hr1 y) (gammaCDF_lt_one _ _ _).le
          have hle_y : ∫ y in (0 : ℝ)..th1,
              gammaPDFReal (k1 : ℝ) r1 y *
                gammaCDF (k0 : ℝ) r0
                  ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) ≤
              ∫ y in (0 : ℝ)..th1, gammaPDFReal (k1 : ℝ) r1 y := by
            refine intervalIntegral.integral_mono_on hth1_pos.le hint_lhs_y
              (TauCeti.Probability.integrable_gammaPDFReal hk1_pos hr1).intervalIntegrable
              fun y _ ↦ ?_
            exact mul_le_of_le_one_right (gammaPDFReal_nonneg hk1_pos hr1 y)
              (gammaCDF_lt_one _ _ _).le
          rw [integral_gammaPDFReal hk1_pos hr1 hth1_pos.le,
            gammaCDF_of_nonpos hr1.le le_rfl, sub_zero] at hle_y
          exact hle_y
        have hstep_x :
            ∫ x in t3..b1,
              gammaPDFReal (k2 : ℝ) r2 x *
                ∫ y in (0 : ℝ)..th1,
                  gammaPDFReal (k1 : ℝ) r1 y *
                    gammaCDF (k0 : ℝ) r0
                      ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) ≤
            ∫ x in t3..b1, gammaPDFReal (k2 : ℝ) r2 x * gammaCDF (k1 : ℝ) r1 th1 := by
          let K : ℝ × ℝ → ℝ := fun p ↦
            gammaPDFReal (k1 : ℝ) r1 p.2 *
              gammaCDF (k0 : ℝ) r0
                ((γth1 - sinr11 a1 a2 σ2 P_S p.2) / (phi2 η ρ ϖ σSI2 σ2 * P_S * p.1))
          have hK_meas : StronglyMeasurable K := by
            dsimp [K]
            simp only [sinr11_def]
            exact (by fun_prop : Measurable _).stronglyMeasurable
          have hinner_aes : AEStronglyMeasurable (fun x ↦
              ∫ y in (0 : ℝ)..th1,
                gammaPDFReal (k1 : ℝ) r1 y *
                  gammaCDF (k0 : ℝ) r0
                    ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)))
              (volume.restrict (Ioc t3 b1)) := by
            have hth1_pos : 0 < th1 := theta1_pos hσ2 hPS hγ1 ha'
            simp_rw [intervalIntegral.integral_of_le hth1_pos.le]
            exact (StronglyMeasurable.integral_prod_right' hK_meas).aestronglyMeasurable
          have hint_lhs_x : IntervalIntegrable (fun x ↦ gammaPDFReal (k2 : ℝ) r2 x *
              ∫ y in (0 : ℝ)..th1,
                gammaPDFReal (k1 : ℝ) r1 y *
                  gammaCDF (k0 : ℝ) r0
                    ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)))
              volume t3 b1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le]
            refine (TauCeti.Probability.integrable_gammaPDFReal hk2_pos hr2).integrableOn.mono'
              ((TauCeti.Probability.integrable_gammaPDFReal
                hk2_pos hr2).aestronglyMeasurable.restrict.mul hinner_aes) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            have hx' : x ∈ Icc t3 b1 := ⟨hx.1.le, hx.2⟩
            have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..th1,
                gammaPDFReal (k1 : ℝ) r1 y *
                  gammaCDF (k0 : ℝ) r0
                    ((γth1 - sinr11 a1 a2 σ2 P_S y) / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) :=
              intervalIntegral.integral_nonneg (theta1_pos hσ2 hPS hγ1 ha').le fun y _ ↦
                mul_nonneg (gammaPDFReal_nonneg hk1_pos hr1 y) (gammaCDF_nonneg _ _ _)
            rw [Real.norm_of_nonneg (mul_nonneg (gammaPDFReal_nonneg hk2_pos hr2 x) hint_nn)]
            exact mul_le_of_le_one_right (gammaPDFReal_nonneg hk2_pos hr2 x)
              ((hstep_y x hx').trans (gammaCDF_lt_one _ _ _).le)
          refine intervalIntegral.integral_mono_on hlt.le hint_lhs_x
            ((TauCeti.Probability.integrable_gammaPDFReal
              hk2_pos hr2).intervalIntegrable.mul_const _)
            fun x hx ↦ mul_le_mul_of_nonneg_left (hstep_y x hx) (gammaPDFReal_nonneg hk2_pos hr2 x)
        rw [intervalIntegral.integral_mul_const,
          integral_gammaPDFReal hk2_pos hr2 hlt.le] at hstep_x
        have hb1_le : gammaCDF (k2 : ℝ) r2 b1 - gammaCDF (k2 : ℝ) r2 t3 ≤
            gammaCDF (k2 : ℝ) r2 (B3 / P_S) := by
          have h1 : gammaCDF (k2 : ℝ) r2 b1 ≤ gammaCDF (k2 : ℝ) r2 (B3 / P_S) := by
            apply gammaCDF_monotone _ hr2.le
            dsimp [b1]
            rw [hb1_eq]
            exact div_le_div_of_nonneg_right (le_max_left _ _) hPS.le
          linarith [gammaCDF_nonneg (k2 : ℝ) r2 t3]
        exact hstep_x.trans (mul_le_mul_of_nonneg_right hb1_le (gammaCDF_nonneg _ _ _))
      · exact mul_nonneg (gammaCDF_nonneg _ _ _) (gammaCDF_nonneg _ _ _)
    have hchi3_le : chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ≤
        gammaCDF (k2 : ℝ) r2 (B3 / P_S) * gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1) := by
      rw [chi3_def]
      refine mul_le_mul_of_nonneg_right (gammaCDF_monotone _ hr2.le ?_) (gammaCDF_nonneg _ _ _)
      rw [tau2Star_def, hb1_eq]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (le_max_left _ _) hPS.le)
    have hchi4_le : chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ≤
        gammaCDF (k2 : ℝ) r2 (B3 / P_S) * gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1) := by
      rw [chi4_def]
      refine mul_le_mul_of_nonneg_right ?_ (gammaCDF_nonneg _ _ _)
      refine max_le (gammaCDF_nonneg _ _ _) ?_
      have h1 : gammaCDF (k2 : ℝ) r2 (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) ≤
          gammaCDF (k2 : ℝ) r2 (B3 / P_S) := by
        apply gammaCDF_monotone _ hr2.le
        rw [hb2_eq P_S hPS.ne']
        exact div_le_div_of_nonneg_right (le_max_right _ _) hPS.le
      linarith [gammaCDF_nonneg (k2 : ℝ) r2 (beta1 η ρ ϖ σSI2 P_S P_th)]
    have hprod_le :
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
          (gammaCDF (k2 : ℝ) r2 (B3 / P_S) * gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1)) ≤
        C_rem * P_S ^ (-(2 * (m : ℝ))) := by
      have hmul := mul_le_mul hF2_B3 hF1_le (gammaCDF_nonneg _ _ _) (by positivity)
      have hPcancel : P_S ^ (2 * (m * N : ℕ) : ℝ) * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_add hPS, add_neg_cancel, Real.rpow_zero]
      calc
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
            (gammaCDF (k2 : ℝ) r2 (B3 / P_S) * gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1))
            ≤ P_S ^ (2 * (m * N : ℕ) : ℝ) *
                (((r2 * B3) ^ (k2 : ℝ) / Real.Gamma ((k2 : ℝ) + 1)) * P_S ^ (-(2 * (m : ℝ))) *
                  (((r1 * T1) ^ (k1 : ℝ) / Real.Gamma ((k1 : ℝ) + 1)) *
                    P_S ^ (-(2 * (m * N : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hPS.le _)
        _ = (P_S ^ (2 * (m * N : ℕ) : ℝ) * P_S ^ (-(2 * (m * N : ℕ) : ℝ))) *
              (C_rem * P_S ^ (-(2 * (m : ℝ)))) := by
            dsimp [C_rem]; ring
        _ = C_rem * P_S ^ (-(2 * (m : ℝ))) := by rw [hPcancel, one_mul]
    refine ⟨mul_nonneg (Real.rpow_nonneg hPS.le _) (by linarith), ?_⟩
    calc
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
          (chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
            chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
            chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
          ≤ P_S ^ (2 * (m * N : ℕ) : ℝ) *
              (3 * (gammaCDF (k2 : ℝ) r2 (B3 / P_S) *
                gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1))) := by
            refine mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hPS.le _)
      _ = 3 * (P_S ^ (2 * (m * N : ℕ) : ℝ) *
            (gammaCDF (k2 : ℝ) r2 (B3 / P_S) *
              gammaCDF (k1 : ℝ) r1 (theta1 a1 a2 σ2 P_S γth1))) := by ring
      _ ≤ 3 * (C_rem * P_S ^ (-(2 * (m : ℝ)))) :=
            mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ = 3 * C_rem * P_S ^ (-(2 * (m : ℝ))) := by ring
  have hlim_rem : Tendsto (fun P_S ↦
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        (chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
          chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
          chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) atTop (nhds 0) := by
    have hneg_exp : -(2 * (m : ℝ)) < 0 := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      linarith
    have hhi : Tendsto (fun P_S : ℝ ↦ 3 * C_rem * P_S ^ (-(2 * (m : ℝ)))) atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (m : ℝ))).const_mul (3 * C_rem)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      exact (hrem_bound hPS).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
      exact (hrem_bound hPS).2
  have hsplit_outage : (fun P_S ↦
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) =
      fun P_S ↦
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
          chi2 m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
          (chi1Integral m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
            chi3 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
            chi4 m N Ω2 Ω1 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) := by
    ext P_S; rw [outageProbU1DLExact_def]; ring
  rw [hsplit_outage]
  have hsum := hlim_chi2.add hlim_rem
  rw [add_zero] at hsum
  exact hsum

private lemma cExact_pos {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω1 Ω0 a1 a2 η σ2 P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1) (ha' : a2 * γth1 < a1) :
    0 < ∫ t in (0 : ℝ)..(2 * γth1 * σ2 / (a1 - a2 * γth1)),
      ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
        t ^ (2 * m * N - 1) *
        gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
          (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2))) := by
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  have hT1 : 0 < T1 := div_pos (by positivity) (sub_pos.mpr ha')
  refine intervalIntegral.integral_pos hT1 ?_ ?_ ?_
  · have hcont : ContinuousOn (fun s : ℝ ↦
        ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          s ^ (2 * m * N - 1) *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
            (σ2 / (η * P_th) * (γth1 - a1 * (s / 2) / (a2 * (s / 2) + σ2)))) (uIcc 0 T1) := by
      rw [uIcc_of_le hT1.le]
      intro t ht
      have hden : a2 * (t / 2) + σ2 ≠ 0 := by have := ht.1; positivity
      have hcont_at : ContinuousAt (fun s : ℝ ↦
          ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            s ^ (2 * m * N - 1) *
            gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
              (σ2 / (η * P_th) * (γth1 - a1 * (s / 2) / (a2 * (s / 2) + σ2)))) t := by
        fun_prop (disch := assumption)
      exact hcont_at.continuousWithinAt
    rw [uIcc_of_le hT1.le] at hcont
    exact hcont
  · intro t ht
    have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
    have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
    exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hr1.le _)
      (Real.Gamma_pos_of_pos hk1).le) (pow_nonneg ht.1.le _)) (gammaCDF_nonneg _ _ _)
  · refine ⟨T1 / 2, ⟨(half_pos hT1).le, (half_lt_self hT1).le⟩, ?_⟩
    have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
    have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * N)
    have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
    have hr0 : 0 < m / Ω0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
    have hsinr_lt : a1 * (T1 / 2 / 2) / (a2 * (T1 / 2 / 2) + σ2) < γth1 := by
      have hden : 0 < a2 * (T1 / 2 / 2) + σ2 := by positivity
      rw [div_lt_iff₀ hden]
      dsimp [T1]
      have hadiff : 0 < a1 - a2 * γth1 := sub_pos.mpr ha'
      have hadiff_ne : a1 - γth1 * a2 ≠ 0 := by linarith
      have hmul : a1 * (2 * γth1 * σ2 / (a1 - a2 * γth1) / 2 / 2) =
          γth1 * σ2 * a1 / (2 * (a1 - a2 * γth1)) := by
        field_simp [hadiff.ne', hadiff_ne]
      have hmul2 : γth1 * (a2 * (2 * γth1 * σ2 / (a1 - a2 * γth1) / 2 / 2) + σ2) =
          γth1 * σ2 * (2 * a1 - a2 * γth1) / (2 * (a1 - a2 * γth1)) := by
        rw [eq_div_iff (by positivity)]
        field_simp [hadiff.ne', hadiff_ne]
        ring
      rw [hmul, hmul2]
      have hnum_lt : γth1 * σ2 * a1 < γth1 * σ2 * (2 * a1 - a2 * γth1) := by
        have hc : 0 < γth1 * σ2 := mul_pos hγ1 hσ2
        nlinarith
      exact div_lt_div_of_pos_right hnum_lt (by positivity)
    have hcdf_pos : 0 < gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
        (σ2 / (η * P_th) * (γth1 - a1 * (T1 / 2 / 2) / (a2 * (T1 / 2 / 2) + σ2))) := by
      rw [gammaCDF_def]
      exact TauCeti.regularizedGamma_pos hk0
        (mul_pos hr0 (mul_pos (div_pos hσ2 (mul_pos hη hPth)) (sub_pos.mpr hsinr_lt)))
    exact mul_pos (mul_pos (div_pos (pow_pos hr1 _) (Real.Gamma_pos_of_pos hk1))
      (pow_pos (half_pos hT1) _)) hcdf_pos

/-- Sharp high-SNR sandwich bounds `c_lo * P_S ^ (-2mN) ≤ P_1(P_S) ≤ c_hi * P_S ^ (-2mN)`
with `0 < c_lo ≤ c_hi` for all sufficiently large `P_S`. -/
theorem outageProbU1DLExact_highSNR_bounds {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    ∃ c_lo c_hi P₀ : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 < P₀ ∧
      ∀ P_S : ℝ, P₀ ≤ P_S →
        c_lo * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) ≤
          outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ∧
        outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ≤
          c_hi * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by
  have hphi1 : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  let C_asymp : ℝ := ∫ t in (0 : ℝ)..T1,
    ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
      t ^ (2 * m * N - 1) *
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
        (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))
  have hC_pos : 0 < C_asymp :=
    cExact_pos hm hN hΩ1 hΩ0 ha2 hη hσ2 hPth hγ1 ha'
  have hlim := tendsto_outageProbU1DL_mul_rpow hm hN hΩ2 hΩ1 hΩ0 ha2 hη hρ hρ1 hϖ hSI
    hσ2 hPth hγ1 hloop ha
  have hev := (tendsto_order.mp hlim)
  have hev_lo := hev.1 (C_asymp / 2) (half_lt_self hC_pos)
  have hev_hi := hev.2 (2 * C_asymp) (by linarith)
  rw [Filter.eventually_atTop] at hev_lo hev_hi
  rcases hev_lo with ⟨P1, hP1⟩
  rcases hev_hi with ⟨P2, hP2⟩
  refine ⟨C_asymp / 2, 2 * C_asymp, max 1 (max P1 P2), half_pos hC_pos, by linarith,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun P_S hPS ↦ ?_⟩
  have hPS1 : 1 ≤ P_S := (le_max_left _ _).trans hPS
  have hPSpos : 0 < P_S := zero_lt_one.trans_le hPS1
  have hlo' := (hP1 P_S (((le_max_left _ _).trans (le_max_right _ _)).trans hPS)).le
  have hhi' := (hP2 P_S (((le_max_right _ _).trans (le_max_right _ _)).trans hPS)).le
  have hneg_pos : 0 < P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := Real.rpow_pos_of_pos hPSpos _
  have hcancel : P_S ^ (-(2 * (m * N : ℕ) : ℝ)) * P_S ^ (2 * (m * N : ℕ) : ℝ) = 1 := by
    rw [← Real.rpow_add hPSpos, neg_add_cancel, Real.rpow_zero]
  constructor
  · calc
      C_asymp / 2 * P_S ^ (-(2 * (m * N : ℕ) : ℝ))
          ≤ (P_S ^ (2 * (m * N : ℕ) : ℝ) *
              outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) *
              P_S ^ (-(2 * (m * N : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hlo' hneg_pos.le
      _ = (P_S ^ (-(2 * (m * N : ℕ) : ℝ)) * P_S ^ (2 * (m * N : ℕ) : ℝ)) *
            outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by ring
      _ = outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
            rw [hcancel, one_mul]
  · calc
      outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
          = (P_S ^ (-(2 * (m * N : ℕ) : ℝ)) * P_S ^ (2 * (m * N : ℕ) : ℝ)) *
              outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
            rw [hcancel, one_mul]
      _ = (P_S ^ (2 * (m * N : ℕ) : ℝ) *
            outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) *
            P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by ring
      _ ≤ (2 * C_asymp) * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hhi' hneg_pos.le

private lemma tendsto_neg_log_div_log_of_bounds {f : ℝ → ℝ} {d c_lo c_hi P₀ : ℝ}
    (hclo : 0 < c_lo)
    (hbounds : ∀ P_S : ℝ, P₀ ≤ P_S →
      c_lo * P_S ^ (-d) ≤ f P_S ∧ f P_S ≤ c_hi * P_S ^ (-d)) :
    Tendsto (fun P_S ↦ -Real.log (f P_S) / Real.log P_S) atTop (nhds d) := by
  have hlo_lim : Tendsto (fun P_S : ℝ ↦ d - Real.log c_hi / Real.log P_S) atTop (nhds d) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  have hhi_lim : Tendsto (fun P_S : ℝ ↦ d - Real.log c_lo / Real.log P_S) atTop (nhds d) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 2 P₀)] with P_S hPS
    have hPS2 : (2 : ℝ) ≤ P_S := (le_max_left _ _).trans hPS
    have hPSpos : 0 < P_S := by linarith
    have hlog_pos : 0 < Real.log P_S := Real.log_pos (by linarith)
    have ⟨hlo, hhi⟩ := hbounds P_S ((le_max_right _ _).trans hPS)
    have hrp := Real.rpow_pos_of_pos hPSpos (-d)
    have hp_pos : 0 < f P_S := lt_of_lt_of_le (mul_pos hclo hrp) hlo
    have hchi_pos : 0 < c_hi := by nlinarith [mul_pos hclo hrp]
    have hlog_le : Real.log (f P_S) ≤ Real.log c_hi - d * Real.log P_S := by
      calc Real.log (f P_S) ≤ Real.log (c_hi * P_S ^ (-d)) := Real.log_le_log hp_pos hhi
        _ = Real.log c_hi + Real.log (P_S ^ (-d)) := Real.log_mul hchi_pos.ne' hrp.ne'
        _ = Real.log c_hi - d * Real.log P_S := by rw [Real.log_rpow hPSpos]; ring
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hlog_pos]; linarith
  · filter_upwards [eventually_ge_atTop (max 2 P₀)] with P_S hPS
    have hPS2 : (2 : ℝ) ≤ P_S := (le_max_left _ _).trans hPS
    have hPSpos : 0 < P_S := by linarith
    have hlog_pos : 0 < Real.log P_S := Real.log_pos (by linarith)
    have hlo := (hbounds P_S ((le_max_right _ _).trans hPS)).1
    have hrp := Real.rpow_pos_of_pos hPSpos (-d)
    have hlog_ge : Real.log c_lo - d * Real.log P_S ≤ Real.log (f P_S) := by
      calc Real.log c_lo - d * Real.log P_S
          = Real.log c_lo + Real.log (P_S ^ (-d)) := by rw [Real.log_rpow hPSpos]; ring
        _ = Real.log (c_lo * P_S ^ (-d)) := (Real.log_mul hclo.ne' hrp.ne').symm
        _ ≤ Real.log (f P_S) := Real.log_le_log (mul_pos hclo hrp) hlo
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hlog_pos]; linarith

/-- Exact diversity order `2mN` of `U_1` with direct link (refuting `2m(N + 1)` in lines 235 and
263 of `arXiv:2410.21020v1`). -/
theorem diversityOrder_outageProbU1DL {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    Tendsto (fun P_S ↦
        -Real.log (outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) /
          Real.log P_S)
      atTop (nhds (2 * (m * N : ℕ) : ℝ)) := by
  rcases outageProbU1DLExact_highSNR_bounds hm hN hΩ2 hΩ1 hΩ0 ha2 hη hρ hρ1 hϖ hSI hσ2 hPth hγ1
    hloop ha with ⟨c_lo, c_hi, P₀, hclo, _, _, hbounds⟩
  exact tendsto_neg_log_div_log_of_bounds hclo hbounds

/-- High-SNR scaling limit of `P_S ^ (2mN) * χ₂^∞(P_S)` as `P_S → ∞`. -/
theorem tendsto_chi2Asymp_mul_rpow {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1) (ha : a2 * γth1 < a1) :
    Tendsto (fun P_S ↦
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
          chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop
      (nhds (∫ t in (0 : ℝ)..(2 * γth1 * σ2 / (a1 - a2 * γth1)),
        ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          t ^ (2 * m * N - 1) *
          (((m / Ω0) *
            (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
            Real.Gamma ((m * N + 1 : ℕ) : ℝ)))) := by
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  let B1 : ℝ := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  let B2 : ℝ :=
    2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  let B3StarConst : ℝ := max B1 B2
  let C_asymp_inf : ℝ := ∫ t in (0 : ℝ)..T1,
    ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
      t ^ (2 * m * N - 1) *
      (((m / Ω0) *
        (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
        Real.Gamma ((m * N + 1 : ℕ) : ℝ))
  have h1sub : Tendsto (fun P_S : ℝ ↦
      1 - (m / Ω2 * (B3StarConst / P_S)) ^ (2 * m) /
        Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have hdiv : Tendsto (fun P_S : ℝ ↦ B3StarConst / P_S) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpow :
        Tendsto (fun P_S : ℝ ↦ (m / Ω2 * (B3StarConst / P_S)) ^ (2 * m)) atTop (nhds 0) := by
      have hm2 : 2 * m ≠ 0 := by omega
      simpa [hm2] using ((tendsto_const_nhds.mul hdiv).pow (2 * m))
    simpa using tendsto_const_nhds.sub (hpow.div_const _)
  have hlim : Tendsto (fun P_S : ℝ ↦
      (1 - (m / Ω2 * (B3StarConst / P_S)) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
        C_asymp_inf) atTop (nhds C_asymp_inf) := by
    simpa using h1sub.mul_const C_asymp_inf
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
  have hb3s_eq : beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = B3StarConst / P_S := by
    rw [beta3Star_def, beta1_def, beta2_def]
    have hb1 : P_th * (1 - η * ρ * ϖ * σSI2) / (ρ * P_S) = B1 / P_S := by
      dsimp [B1]; ring
    have hb2 :
        2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / (P_S * (1 - ρ) * (a1 - a2 * γth1)) =
          B2 / P_S := by
      dsimp [B2]
      rw [show P_S * (1 - ρ) * (a1 - a2 * γth1) = (1 - ρ) * (a1 - a2 * γth1) * P_S by ring,
        div_mul_eq_div_div]
    rw [hb1, hb2, ← max_div_div_right hPS.le]
  have hth1_eq : theta1 a1 a2 σ2 P_S γth1 = T1 / P_S := by
    rw [theta1_def]
    dsimp [T1]
    field_simp [hPS.ne', hσ2.ne']
  rw [← chi2Asymp_integral_eq hm hN hΩ1 hΩ0 ha2 hη hσ2 hPS hPth hγ1 ha, hb3s_eq, hth1_eq]
  have hint_scale : P_S ^ (2 * (m * N : ℕ) : ℝ) *
      ∫ y in (0 : ℝ)..(T1 / P_S),
        ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          y ^ (2 * m * N - 1) *
          (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ (m * N) /
            Real.Gamma ((m * N + 1 : ℕ) : ℝ)) =
      C_asymp_inf := by
    let g : ℝ → ℝ := fun y ↦
      ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
        y ^ (2 * m * N - 1) *
        (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ (m * N) /
          Real.Gamma ((m * N + 1 : ℕ) : ℝ))
    have hcov : ∫ y in (0 : ℝ)..(T1 / P_S), g y = P_S⁻¹ * ∫ t in (0 : ℝ)..T1, g (t / P_S) := by
      have hcov'' := intervalIntegral.integral_comp_mul_left g (inv_ne_zero hPS.ne')
        (a := 0) (b := T1)
      simp only [mul_zero, inv_inv, smul_eq_mul, inv_mul_eq_div] at hcov''
      rw [hcov'', ← mul_assoc, inv_mul_cancel₀ hPS.ne', one_mul]
    change P_S ^ (2 * (m * N : ℕ) : ℝ) * ∫ y in (0 : ℝ)..(T1 / P_S), g y = C_asymp_inf
    rw [hcov, ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [g]
    have hpow_nat : (2 * (m * N : ℕ) : ℝ) = ((2 * m * N : ℕ) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
    have hPk : P_S ^ (2 * m * N - 1) * P_S = P_S ^ (2 * m * N) := by
      cases h2mN : 2 * m * N with
      | zero => nlinarith
      | succ n => simp [pow_succ]
    have hsinr_eq : sinr11 a1 a2 σ2 P_S (t / P_S) = a1 * (t / 2) / (a2 * (t / 2) + σ2) := by
      rw [sinr11_def]
      have hnum : a1 * (P_S / 2) * (t / P_S) = a1 * (t / 2) := by field_simp [hPS.ne']
      have hden : a2 * (P_S / 2) * (t / P_S) = a2 * (t / 2) := by field_simp [hPS.ne']
      rw [hnum, hden]
    rw [hpow_nat, Real.rpow_natCast, div_pow t P_S, hsinr_eq]
    calc
      P_S ^ (2 * m * N) * P_S⁻¹ *
          (((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            (t ^ (2 * m * N - 1) / P_S ^ (2 * m * N - 1)) *
            (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^
                (m * N) /
              Real.Gamma ((m * N + 1 : ℕ) : ℝ)))
          = (P_S ^ (2 * m * N) / (P_S ^ (2 * m * N - 1) * P_S)) *
              (((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
                t ^ (2 * m * N - 1) *
                (((m / Ω0) * (σ2 / (η * P_th) *
                    (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
                  Real.Gamma ((m * N + 1 : ℕ) : ℝ))) := by ring
      _ = ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            t ^ (2 * m * N - 1) *
            (((m / Ω0) * (σ2 / (η * P_th) *
                (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
              Real.Gamma ((m * N + 1 : ℕ) : ℝ)) := by
            rw [hPk, div_self (pow_ne_zero _ hPS.ne'), one_mul]
  calc
    (1 - (m / Ω2 * (B3StarConst / P_S)) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
        C_asymp_inf
        = (1 - (m / Ω2 * (B3StarConst / P_S)) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
            (P_S ^ (2 * (m * N : ℕ) : ℝ) *
              ∫ y in (0 : ℝ)..(T1 / P_S),
                ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
                  y ^ (2 * m * N - 1) *
                  (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ (m * N) /
                    Real.Gamma ((m * N + 1 : ℕ) : ℝ))) := by rw [hint_scale]
    _ = P_S ^ (2 * (m * N : ℕ) : ℝ) *
          ((1 - (m / Ω2 * (B3StarConst / P_S)) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)) *
            ∫ y in (0 : ℝ)..(T1 / P_S),
              ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
                y ^ (2 * m * N - 1) *
                (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - sinr11 a1 a2 σ2 P_S y))) ^ (m * N) /
                  Real.Gamma ((m * N + 1 : ℕ) : ℝ))) := by ring

/-- High-SNR scaling limit of `P_S ^ (2mN) * P_1^∞(P_S)` as `P_S → ∞`. -/
theorem tendsto_outageProbU1DLAsymp_mul_rpow {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1) (ha : a2 * γth1 < a1) :
    Tendsto (fun P_S ↦
        P_S ^ (2 * (m * N : ℕ) : ℝ) *
          outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
      atTop
      (nhds (∫ t in (0 : ℝ)..(2 * γth1 * σ2 / (a1 - a2 * γth1)),
        ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
          t ^ (2 * m * N - 1) *
          (((m / Ω0) *
            (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
            Real.Gamma ((m * N + 1 : ℕ) : ℝ)))) := by
  have hchi2 := tendsto_chi2Asymp_mul_rpow (Ω2 := Ω2) (ρ := ρ) (ϖ := ϖ) (σSI2 := σSI2) hm hN
    hΩ1 hΩ0 ha2 hη hσ2 hPth hγ1 ha
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  let ct1 : ℝ := 2 * γth1 * σ2 / ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1))
  let cb1 : ℝ := P_th * (1 - η * ρ * ϖ * σSI2) / ρ
  let cb2 : ℝ := 2 * γth1 * (σ2 + η * (1 - ρ) * ϖ * σSI2 * P_th) / ((1 - ρ) * (a1 - a2 * γth1))
  let ct2s : ℝ := min ct1 cb1
  let f2Inf (x : ℝ) := (m / Ω2 * x) ^ (2 * m) / Real.Gamma ((2 * m + 1 : ℕ) : ℝ)
  let f1Inf (y : ℝ) := (m / Ω1 * y) ^ (2 * m * N) / Real.Gamma ((2 * m * N + 1 : ℕ) : ℝ)
  have hf2_zero : ∀ c : ℝ, Tendsto (fun P_S : ℝ ↦ f2Inf (c / P_S)) atTop (nhds 0) := fun c ↦ by
    have hdiv : Tendsto (fun P_S : ℝ ↦ c / P_S) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpow : Tendsto (fun P_S : ℝ ↦ (m / Ω2 * (c / P_S)) ^ (2 * m)) atTop (nhds 0) := by
      have hm2 : 2 * m ≠ 0 := by omega
      simpa [hm2] using ((tendsto_const_nhds.mul hdiv).pow (2 * m))
    simpa [f2Inf] using hpow.div_const (Real.Gamma ((2 * m + 1 : ℕ) : ℝ))
  have htail_zero : Tendsto (fun P_S : ℝ ↦
      (f2Inf (ct2s / P_S) + max 0 (f2Inf (cb2 / P_S) - f2Inf (cb1 / P_S))) * f1Inf T1)
      atTop (nhds 0) := by
    have hzero : Tendsto (fun P_S : ℝ ↦
        f2Inf (ct2s / P_S) + max 0 (f2Inf (cb2 / P_S) - f2Inf (cb1 / P_S))) atTop (nhds 0) := by
      simpa using (hf2_zero ct2s).add ((tendsto_const_nhds (x := (0 : ℝ))).max
        ((hf2_zero cb2).sub (hf2_zero cb1)))
    simpa using hzero.mul_const (f1Inf T1)
  have hrem_lim : Tendsto (fun P_S : ℝ ↦
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        ((f2Inf (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) +
          max 0 (f2Inf (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
            f2Inf (beta1 η ρ ϖ σSI2 P_S P_th))) *
          f1Inf (theta1 a1 a2 σ2 P_S γth1))) atTop (nhds 0) := by
    refine htail_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
    have hth1_eq : theta1 a1 a2 σ2 P_S γth1 = T1 / P_S := by
      rw [theta1_def]
      dsimp [T1]
      field_simp [hPS.ne', hσ2.ne']
    have ht1_eq : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 = ct1 / P_S := by
      rw [tau1_def]
      dsimp [ct1]
      have hden : (P_S / σ2) * (1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) =
          ((1 - ρ) * (a1 - (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1) / σ2) * P_S := by ring
      rw [hden, div_mul_eq_div_div, div_div_eq_mul_div, mul_comm (2 * γth1) σ2,
        mul_comm σ2 (2 * γth1)]
    have hb1_eq : beta1 η ρ ϖ σSI2 P_S P_th = cb1 / P_S := by
      rw [beta1_def]
      dsimp [cb1]
      rw [div_mul_eq_div_div]
    have hb2_eq : beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = cb2 / P_S := by
      rw [beta2_def]
      dsimp [cb2]
      rw [show P_S * (1 - ρ) * (a1 - a2 * γth1) = (1 - ρ) * (a1 - a2 * γth1) * P_S by ring,
        div_mul_eq_div_div]
    have ht2s_eq : tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 = ct2s / P_S := by
      rw [tau2Star_def, ht1_eq, hb1_eq, ← min_div_div_right hPS.le]
    have hf1_eq : P_S ^ (2 * (m * N : ℕ) : ℝ) * f1Inf (T1 / P_S) = f1Inf T1 := by
      dsimp [f1Inf]
      have hpow_nat : (2 * (m * N : ℕ) : ℝ) = ((2 * m * N : ℕ) : ℝ) := by
        simp only [Nat.cast_mul, Nat.cast_ofNat]; ring
      have hmul : P_S ^ (2 * m * N) * (m / Ω1 * (T1 / P_S)) ^ (2 * m * N) =
          (m / Ω1 * T1) ^ (2 * m * N) := by
        rw [← mul_pow]
        congr 1
        field_simp [hPS.ne']
      rw [hpow_nat, Real.rpow_natCast, ← mul_div_assoc, hmul]
    rw [hth1_eq, ht2s_eq, hb1_eq, hb2_eq]
    calc
      (f2Inf (ct2s / P_S) + max 0 (f2Inf (cb2 / P_S) - f2Inf (cb1 / P_S))) * f1Inf T1
          = (f2Inf (ct2s / P_S) + max 0 (f2Inf (cb2 / P_S) - f2Inf (cb1 / P_S))) *
              (P_S ^ (2 * (m * N : ℕ) : ℝ) * f1Inf (T1 / P_S)) := by rw [hf1_eq]
      _ = P_S ^ (2 * (m * N : ℕ) : ℝ) *
            ((f2Inf (ct2s / P_S) + max 0 (f2Inf (cb2 / P_S) - f2Inf (cb1 / P_S))) *
              f1Inf (T1 / P_S)) := by ring
  have hsum : Tendsto (fun P_S : ℝ ↦
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        chi2Asymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
      P_S ^ (2 * (m * N : ℕ) : ℝ) *
        ((f2Inf (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) +
          max 0 (f2Inf (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
            f2Inf (beta1 η ρ ϖ σSI2 P_S P_th))) *
          f1Inf (theta1 a1 a2 σ2 P_S γth1))) atTop _ :=
    hchi2.add hrem_lim
  rw [add_zero] at hsum
  refine hsum.congr fun P_S ↦ ?_
  rw [outageProbU1DLAsymp_def]
  dsimp [f2Inf, f1Inf]
  ring

/-- Sharp high-SNR sandwich bounds `c_lo * P_S ^ (-2mN) ≤ P_1^∞(P_S) ≤ c_hi * P_S ^ (-2mN)`
with `0 < c_lo ≤ c_hi` for all sufficiently large `P_S`. -/
theorem outageProbU1DLAsymp_highSNR_bounds {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1) (ha : a2 * γth1 < a1) :
    ∃ c_lo c_hi P₀ : ℝ, 0 < c_lo ∧ c_lo ≤ c_hi ∧ 0 < P₀ ∧
      ∀ P_S : ℝ, P₀ ≤ P_S →
        c_lo * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) ≤
          outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ∧
        outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 ≤
          c_hi * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  have hT1 : 0 < T1 := div_pos (by positivity) (sub_pos.mpr ha)
  let C_asymp_inf : ℝ := ∫ t in (0 : ℝ)..T1,
    ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
      t ^ (2 * m * N - 1) *
      (((m / Ω0) *
        (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
        Real.Gamma ((m * N + 1 : ℕ) : ℝ))
  have hC_pos : 0 < C_asymp_inf := by
    refine intervalIntegral.integral_pos hT1 ?_ ?_ ?_
    · intro t ht
      have hden : a2 * (t / 2) + σ2 ≠ 0 := by have := ht.1; positivity
      have hcont_at : ContinuousAt (fun s : ℝ ↦
          ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) *
            s ^ (2 * m * N - 1) *
            (((m / Ω0) *
              (σ2 / (η * P_th) * (γth1 - a1 * (s / 2) / (a2 * (s / 2) + σ2)))) ^ (m * N) /
              Real.Gamma ((m * N + 1 : ℕ) : ℝ))) t := by
        fun_prop (disch := assumption)
      exact hcont_at.continuousWithinAt
    · intro t ht
      have hsinr_le : a1 * (t / 2) / (a2 * (t / 2) + σ2) ≤ γth1 := by
        have hden : 0 < a2 * (t / 2) + σ2 := by have := ht.1; positivity
        rw [div_le_iff₀ hden]
        have hmul : (a1 - a2 * γth1) * t ≤ 2 * γth1 * σ2 := by
          have := ht.2
          dsimp [T1] at this
          rwa [le_div_iff₀ (sub_pos.mpr ha), mul_comm] at this
        linarith
      have hdiff : 0 ≤ γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2) := sub_nonneg.mpr hsinr_le
      have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
      have hk0 : (0 : ℝ) < ((m * N + 1 : ℕ) : ℝ) := by positivity
      have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
      have hr0 : 0 < m / Ω0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
      have ht0 := ht.1.le
      have hgam1 : 0 ≤ Real.Gamma ((2 * m * N : ℕ) : ℝ) := (Real.Gamma_pos_of_pos hk1).le
      have hgam0 : 0 ≤ Real.Gamma ((m * N + 1 : ℕ) : ℝ) := (Real.Gamma_pos_of_pos hk0).le
      positivity
    · refine ⟨T1 / 2, ⟨(half_pos hT1).le, (half_lt_self hT1).le⟩, ?_⟩
      have hsinr_lt : a1 * (T1 / 2 / 2) / (a2 * (T1 / 2 / 2) + σ2) < γth1 := by
        have hden : 0 < a2 * (T1 / 2 / 2) + σ2 := by positivity
        rw [div_lt_iff₀ hden]
        have hmul : (a1 - a2 * γth1) * (T1 / 2) = γth1 * σ2 := by
          dsimp [T1]
          have hadiff : a1 - a2 * γth1 ≠ 0 := (sub_pos.mpr ha).ne'
          field_simp [hadiff]
        have hgs : 0 < γth1 * σ2 := mul_pos hγ1 hσ2
        linarith
      have hdiff : 0 < γth1 - a1 * (T1 / 2 / 2) / (a2 * (T1 / 2 / 2) + σ2) :=
        sub_pos.mpr hsinr_lt
      have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
      have hk0 : (0 : ℝ) < ((m * N + 1 : ℕ) : ℝ) := by positivity
      have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
      have hr0 : 0 < m / Ω0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
      have hgam1 : 0 < Real.Gamma ((2 * m * N : ℕ) : ℝ) := Real.Gamma_pos_of_pos hk1
      have hgam0 : 0 < Real.Gamma ((m * N + 1 : ℕ) : ℝ) := Real.Gamma_pos_of_pos hk0
      have hT2 : 0 < T1 / 2 := half_pos hT1
      positivity
  have hlim := tendsto_outageProbU1DLAsymp_mul_rpow (Ω2 := Ω2) (ρ := ρ) (ϖ := ϖ) (σSI2 := σSI2)
    hm hN hΩ1 hΩ0 ha2 hη hσ2 hPth hγ1 ha
  have hev := tendsto_order.mp hlim
  have hev_lo := hev.1 (C_asymp_inf / 2) (half_lt_self hC_pos)
  have hev_hi := hev.2 (2 * C_asymp_inf) (by linarith)
  rw [Filter.eventually_atTop] at hev_lo hev_hi
  rcases hev_lo with ⟨P1, hP1⟩
  rcases hev_hi with ⟨P2, hP2⟩
  refine ⟨C_asymp_inf / 2, 2 * C_asymp_inf, max 1 (max P1 P2), half_pos hC_pos, by linarith,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun P_S hPS ↦ ?_⟩
  have hPS1 : 1 ≤ P_S := (le_max_left _ _).trans hPS
  have hPSpos : 0 < P_S := zero_lt_one.trans_le hPS1
  have hlo' := (hP1 P_S (((le_max_left _ _).trans (le_max_right _ _)).trans hPS)).le
  have hhi' := (hP2 P_S (((le_max_right _ _).trans (le_max_right _ _)).trans hPS)).le
  have hneg_pos : 0 < P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := Real.rpow_pos_of_pos hPSpos _
  have hcancel : P_S ^ (-(2 * (m * N : ℕ) : ℝ)) * P_S ^ (2 * (m * N : ℕ) : ℝ) = 1 := by
    rw [← Real.rpow_add hPSpos, neg_add_cancel, Real.rpow_zero]
  constructor
  · calc
      C_asymp_inf / 2 * P_S ^ (-(2 * (m * N : ℕ) : ℝ))
          ≤ (P_S ^ (2 * (m * N : ℕ) : ℝ) *
              outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) *
              P_S ^ (-(2 * (m * N : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hlo' hneg_pos.le
      _ = (P_S ^ (-(2 * (m * N : ℕ) : ℝ)) * P_S ^ (2 * (m * N : ℕ) : ℝ)) *
            outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by ring
      _ = outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
            rw [hcancel, one_mul]
  · calc
      outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
          = (P_S ^ (-(2 * (m * N : ℕ) : ℝ)) * P_S ^ (2 * (m * N : ℕ) : ℝ)) *
              outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
            rw [hcancel, one_mul]
      _ = (P_S ^ (2 * (m * N : ℕ) : ℝ) *
            outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) *
            P_S ^ (-(2 * (m * N : ℕ) : ℝ)) := by ring
      _ ≤ (2 * C_asymp_inf) * P_S ^ (-(2 * (m * N : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hhi' hneg_pos.le

/-- Asymptotic diversity order `2mN` of `P_1^∞` for `U_1` with direct link
(consistent with `diversityOrder_outageProbU1DL`). -/
theorem diversityOrder_outageProbU1DLAsymp {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1) (ha : a2 * γth1 < a1) :
    Tendsto (fun P_S ↦
        -Real.log (outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) /
          Real.log P_S)
      atTop (nhds (2 * (m * N : ℕ) : ℝ)) := by
  rcases outageProbU1DLAsymp_highSNR_bounds (Ω2 := Ω2) (ρ := ρ) (ϖ := ϖ) (σSI2 := σSI2) hm hN
    hΩ1 hΩ0 ha2 hη hσ2 hPth hγ1 ha with ⟨c_lo, c_hi, P₀, hclo, _, _, hbounds⟩
  exact tendsto_neg_log_div_log_of_bounds hclo hbounds

private lemma gammaCDF_lt_rpow_nat {k : ℕ} (hk : 1 ≤ k) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    gammaCDF (k : ℝ) r x < (r * x) ^ k / Real.Gamma ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hu : 0 < r * x := mul_pos hr hx
  have hk_sub : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk, Nat.cast_one]
  let f : ℝ → ℝ := fun t ↦ t ^ (k - 1) * Real.exp (-t)
  let g : ℝ → ℝ := fun t ↦ t ^ (k - 1)
  have hcf : ContinuousOn f (Icc 0 (r * x)) := fun t _ ↦ by dsimp [f]; fun_prop
  have hcg : ContinuousOn g (Icc 0 (r * x)) := fun t _ ↦ by dsimp [g]; fun_prop
  have hpos : 0 < ∫ t in (0 : ℝ)..(r * x), (g t - f t) := by
    refine intervalIntegral.integral_pos hu (hcg.sub hcf) (fun t ht ↦ ?_)
      ⟨(r * x) / 2, ⟨(half_pos hu).le, (half_lt_self hu).le⟩, ?_⟩
    · have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le)
      have hdiff : g t - f t = t ^ (k - 1) * (1 - Real.exp (-t)) := by dsimp [f, g]; ring
      rw [hdiff]
      exact mul_nonneg (pow_nonneg ht.1.le _) (sub_nonneg.mpr hexp)
    · have hexp : Real.exp (-((r * x) / 2)) < 1 :=
        Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos hu))
      have hdiff : g ((r * x) / 2) - f ((r * x) / 2) =
          ((r * x) / 2) ^ (k - 1) * (1 - Real.exp (-((r * x) / 2))) := by dsimp [f, g]; ring
      rw [hdiff]
      exact mul_pos (pow_pos (half_pos hu) _) (sub_pos.mpr hexp)
  rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hu.le]))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hu.le])), sub_pos] at hpos
  have hf : ∫ t in (0 : ℝ)..(r * x), f t =
      ∫ t in (0 : ℝ)..(r * x), t ^ ((k : ℝ) - 1) * Real.exp (-t) :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [f]; rw [hk_sub, Real.rpow_natCast]
  have hg : ∫ t in (0 : ℝ)..(r * x), g t = (r * x) ^ k / (k : ℝ) := by
    dsimp [g]
    rw [integral_pow, Nat.sub_add_cancel hk, zero_pow (by omega), sub_zero,
      ← hk_sub, sub_add_cancel]
  rw [hf, hg] at hpos
  rw [gammaCDF_def, TauCeti.regularizedGamma_eq_div,
    TauCeti.lowerIncompleteGamma_eq_integral hu.le, Real.Gamma_add_one hk_pos.ne']
  simpa [div_div] using div_lt_div_of_pos_right hpos (Real.Gamma_pos_of_pos hk_pos)

/-- The true high-SNR prefactor `C_exact` satisfies `0 < C_exact < C_asymp_inf`, where
`C_asymp_inf` is the `F_{‖h₀‖_F²}^∞`-based scaling limit; hence
`P_1(P_S) / P_1^∞(P_S) → C_exact / C_asymp_inf < 1`. -/
theorem outageProbU1DL_scaling_limit_lt_asymp {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ1 : 0 < Ω1) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2)
    (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2)
    (hσ2 : 0 < σ2) (hPth : 0 < P_th) (hγ1 : 0 < γth1)
    (hloop : η * ρ * ϖ * σSI2 < 1) (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
    let C_exact : ℝ := ∫ t in (0 : ℝ)..T1,
      ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) * t ^ (2 * m * N - 1) *
        gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
          (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))
    let C_asymp_inf : ℝ := ∫ t in (0 : ℝ)..T1,
      ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) * t ^ (2 * m * N - 1) *
        (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^
          (m * N) / Real.Gamma ((m * N + 1 : ℕ) : ℝ))
    0 < C_exact ∧ C_exact < C_asymp_inf ∧
      Tendsto (fun P_S ↦
          outageProbU1DLExact m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 /
            outageProbU1DLAsymp m N Ω2 Ω1 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)
        atTop (nhds (C_exact / C_asymp_inf)) := by
  dsimp only
  have hphi1 : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  let T1 : ℝ := 2 * γth1 * σ2 / (a1 - a2 * γth1)
  have hT1 : 0 < T1 := div_pos (by positivity) (sub_pos.mpr ha')
  have hk1 : (0 : ℝ) < ((2 * m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < 2 * m * N)
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * N)
  have hr1 : 0 < m / Ω1 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ1
  have hr0 : 0 < m / Ω0 := div_pos (by exact_mod_cast (by omega : 0 < m)) hΩ0
  let f_ex : ℝ → ℝ := fun t ↦
    ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) * t ^ (2 * m * N - 1) *
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0)
        (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))
  let f_inf : ℝ → ℝ := fun t ↦
    ((m / Ω1) ^ (2 * m * N) / Real.Gamma ((2 * m * N : ℕ) : ℝ)) * t ^ (2 * m * N - 1) *
      (((m / Ω0) * (σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)))) ^ (m * N) /
        Real.Gamma ((m * N + 1 : ℕ) : ℝ))
  have hC_pos : 0 < ∫ t in (0 : ℝ)..T1, f_ex t :=
    cExact_pos hm hN hΩ1 hΩ0 ha2 hη hσ2 hPth hγ1 ha'
  have hcont_ex : ContinuousOn f_ex (Icc 0 T1) := fun t ht ↦ by
    have hden : a2 * (t / 2) + σ2 ≠ 0 := by have := ht.1; positivity
    exact (by dsimp [f_ex]; fun_prop (disch := assumption) : ContinuousAt f_ex t).continuousWithinAt
  have hcont_inf : ContinuousOn f_inf (Icc 0 T1) := fun t ht ↦ by
    have hden : a2 * (t / 2) + σ2 ≠ 0 := by have := ht.1; positivity
    exact (by dsimp [f_inf]; fun_prop (disch := assumption) :
      ContinuousAt f_inf t).continuousWithinAt
  have hdiff_pos : 0 < ∫ t in (0 : ℝ)..T1, (f_inf t - f_ex t) := by
    refine intervalIntegral.integral_pos hT1 (hcont_inf.sub hcont_ex) (fun t ht ↦ ?_)
      ⟨T1 / 2, ⟨(half_pos hT1).le, (half_lt_self hT1).le⟩, ?_⟩
    · have hsinr_le : a1 * (t / 2) / (a2 * (t / 2) + σ2) ≤ γth1 := by
        rw [div_le_iff₀ (by have := ht.1; positivity)]
        have := ht.2; dsimp [T1] at this; rw [le_div_iff₀ (sub_pos.mpr ha')] at this; linarith
      have harg : 0 ≤ σ2 / (η * P_th) * (γth1 - a1 * (t / 2) / (a2 * (t / 2) + σ2)) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hsinr_le)
      have hle := gammaCDF_le_rpow hk0 hr0 harg
      rw [show ((m * N : ℕ) : ℝ) + 1 = ((m * N + 1 : ℕ) : ℝ) by push_cast; rfl,
        Real.rpow_natCast] at hle
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hle (mul_nonneg (div_nonneg
        (pow_nonneg hr1.le _) (Real.Gamma_pos_of_pos hk1).le) (pow_nonneg ht.1.le _)))
    · have hsinr_lt : a1 * (T1 / 2 / 2) / (a2 * (T1 / 2 / 2) + σ2) < γth1 := by
        rw [div_lt_iff₀ (by positivity)]
        have hmul : (a1 - a2 * γth1) * (T1 / 2) = γth1 * σ2 := by
          dsimp [T1]; field_simp [(sub_pos.mpr ha').ne']
        nlinarith [mul_pos hγ1 hσ2]
      have harg : 0 < σ2 / (η * P_th) * (γth1 - a1 * (T1 / 2 / 2) / (a2 * (T1 / 2 / 2) + σ2)) :=
        mul_pos (by positivity) (sub_pos.mpr hsinr_lt)
      have hlt := gammaCDF_lt_rpow_nat (by nlinarith : 1 ≤ m * N) hr0 harg
      rw [show ((m * N : ℕ) : ℝ) + 1 = ((m * N + 1 : ℕ) : ℝ) by push_cast; rfl] at hlt
      exact sub_pos.mpr (mul_lt_mul_of_pos_left hlt (mul_pos
        (div_pos (pow_pos hr1 _) (Real.Gamma_pos_of_pos hk1)) (pow_pos (half_pos hT1) _)))
  rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT1.le]))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hT1.le])), sub_pos] at hdiff_pos
  refine ⟨hC_pos, hdiff_pos, ?_⟩
  have h1 := tendsto_outageProbU1DL_mul_rpow hm hN hΩ2 hΩ1 hΩ0 ha2 hη hρ hρ1 hϖ hSI
    hσ2 hPth hγ1 hloop ha
  have h2 := tendsto_outageProbU1DLAsymp_mul_rpow (Ω2 := Ω2) (ρ := ρ) (ϖ := ϖ) (σSI2 := σSI2)
    hm hN hΩ1 hΩ0 ha2 hη hσ2 hPth hγ1 ha'
  refine (h1.div h2 (hC_pos.trans hdiff_pos).ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with P_S hPS
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hPS _).ne'

end Papers.arxiv_2410_21020

end

