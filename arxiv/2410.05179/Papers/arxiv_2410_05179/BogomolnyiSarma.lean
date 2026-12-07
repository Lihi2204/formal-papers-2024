module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mia Kyler, Eugene B. Kolomeisky,
   "Sarma-Bogomol'nyi equations in superconductivity", arXiv:2410.05179 (v2),
   https://arxiv.org/abs/2410.05179v2, DOI: https://doi.org/10.1007/s10948-025-07071-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05179.Sarma
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cylindrical Reduction and Combined Bogomol'nyi-Sarma Functional Procedure

Formalizes the cylindrical reduction at the end of Section V (`sarma4.tex:293–296`) and the
complete Section VI ("Combined procedure: Bogomol'nyi's method employing Sarma's operators",
`sarma4.tex:297–326`) of Kyler and Kolomeisky, *Sarma-Bogomol'nyi equations in superconductivity*
(`arXiv:2410.05179v2`):

* Cylindrical reduction (`sarma4.tex:293–295`): substituting the Abrikosov ansatz (Eqs. 14 and 16)
  into the general 2D Sarma-Bogomol'nyi equations (Eqs. 33–34) recovers the cylindrical SB
  equations (Eqs. 25–26) for both $l > 0$ (`σ = 1`) and $l < 0$ (`σ = -1`)
  (`cylSB2_of_sarmaEq2_abrikosov`, `cylSB1_of_sarmaEq1_abrikosov`).
* 2D Ginzburg-Landau free energy density (`glFreeEnergyDensity2D`, 2D restriction of Eq. 1,
  connected to `glFreeEnergyDensity3D` by `glFreeEnergyDensity3D_lift2D_eq`), Eq. (40) integrand
  (`\label{BS1}`, `glFreeEnergyDensity2DBS1`), and Eq. (41) integrand (`\label{BS2}`,
  `glFreeEnergyDensity2DBogoSarma`).
* Pointwise Hermiticity divergence identities for $\hat{\Pi}_{x,y}$ and
  $(\hat{\Pi}^\pm)^\dagger = \hat{\Pi}^\mp$ (`kineticMomentumX_hermitian_pointwise`,
  `kineticMomentumY_hermitian_pointwise`, `sarmaOp_hermitian_pointwise`,
  `glFreeEnergyDensity2D_eq_BS1_pointwise`, `glFreeEnergyDensity2DBS1_eq_BS2_pointwise`,
  `glFreeEnergyDensity2D_eq_BS2_pointwise`).
* 2D integration by parts via Fubini's theorem and the improper fundamental theorem of calculus
  (`integral_partialX2D_eq_zero`, `integral_partialY2D_eq_zero`), establishing the integrated
  free-energy equalities Eq. (1) = Eq. (40) = Eq. (41) (`glFreeEnergy2D_eq_BS1`,
  `glFreeEnergy2D_BS1_eq_BS2`, `glFreeEnergy2D_eq_BS2`).
* Eq. (42) (`\label{BS3}`, `sarma4.tex:314–326`): completing the square without cylindrical
  symmetry (`glFreeEnergy2D_bogomolnyiSarma_pointwise`, `bogomolnyiSarma_crossTerm_zero_iff`,
  `glFreeEnergy2D_bogomolnyiSarma_critical`) and the quantized-flux lower bound and saturation
  proved directly for the actual 2D Ginzburg-Landau free energy functional
  (`glFreeEnergy2D_ge_quantized_bound`, `glFreeEnergy2D_eq_quantized_bound_of_sb`).

## Main declarations

* `Papers.arxiv_2410_05179.cylSB2_of_sarmaEq2_abrikosov`
* `Papers.arxiv_2410_05179.cylSB1_of_sarmaEq1_abrikosov`
* `Papers.arxiv_2410_05179.glFreeEnergyDensity2D`
* `Papers.arxiv_2410_05179.glFreeEnergyDensity3D_lift2D_eq`
* `Papers.arxiv_2410_05179.glFreeEnergyDensity2DBS1`
* `Papers.arxiv_2410_05179.glFreeEnergyDensity2DBogoSarma`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_eq_BS1`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_BS1_eq_BS2`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_eq_BS2`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_bogomolnyiSarma_pointwise`
* `Papers.arxiv_2410_05179.bogomolnyiSarma_crossTerm_zero_iff`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_bogomolnyiSarma_critical`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_ge_quantized_bound`
* `Papers.arxiv_2410_05179.glFreeEnergy2D_eq_quantized_bound_of_sb`
-/

public section

namespace Papers.arxiv_2410_05179

open MeasureTheory Complex Real Filter Topology

/-! ### Reduction of General 2D SB Equations to Cylindrical SB Equations (`sarma4.tex:293–295`) -/

/-- Substituting the Abrikosov ansatz (Eqs. 14 and 16) into the second general SB equation
(Eq. 34) in coherence-length units recovers the second cylindrical SB equation (Eq. 26):
upper sign ($\sigma = +1$) for $l > 0$, lower sign ($\sigma = -1$) for $l < 0$
(`sarma4.tex:295`). -/
theorem cylSB2_of_sarmaEq2_abrikosov {σ : ℝ} {l : ℤ}
    (hsign : σ * (l : ℝ) = |(l : ℝ)|)
    {ℏ m e c n₀ s : ℝ} (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀)
    (hs : s ≠ 0)
    (R F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hρ : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    (hF : DifferentiableAt ℝ F (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / coherenceLength ℏ m s))
    (hSB2 : SarmaBogomolnyiEq2 σ ℏ m e c n₀ s
      (fun q => abrikosovVectorPotential ℏ c e l
        (fun ρ => F (ρ / coherenceLength ℏ m s)) ![q.1, q.2, 0] 0)
      (fun q => abrikosovVectorPotential ℏ c e l
        (fun ρ => F (ρ / coherenceLength ℏ m s)) ![q.1, q.2, 0] 1)
      (fun q => (Real.sqrt n₀ : ℂ) *
        (R (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) / coherenceLength ℏ m s) : ℂ) *
        Complex.exp (Complex.I * ((l : ℝ) * φ q : ℂ))) p) :
    CylSarmaBogomolnyiEq2 l R F (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / coherenceLength ℏ m s) := by
  set ξ : ℝ := coherenceLength ℏ m s
  set r : Fin 3 → ℝ := ![p.1, p.2, 0]
  set u : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / ξ
  have hξ_pos : 0 < ξ := coherenceLength_pos hℏ hm.ne' hs
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hrad_r : cylRadius r = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    simp [cylRadius_def, r]
  have hρr : 0 < cylRadius r := by rwa [hrad_r]
  have hFξ : DifferentiableAt ℝ (fun ρ => F (ρ / ξ)) (cylRadius r) := by
    rw [hrad_r]
    exact hF.comp (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (differentiableAt_id.div_const ξ)
  have hH_eq :
      magneticField2D
        (fun q => abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ)) ![q.1, q.2, 0] 0)
        (fun q => abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ)) ![q.1, q.2, 0] 1) p =
      abrikosovMagneticFieldProfile ℏ c e l (fun ρ => F (ρ / ξ)) (cylRadius r) := by
    have h3D := abrikosov_magneticField_eq ℏ c e l (fun ρ => F (ρ / ξ)) hρr hFξ 2
    simp only [magneticField3D_apply, curl3D_two, cylUnitZ_two, mul_one] at h3D
    rw [← h3D, magneticField2D_def, partialX2D_def, partialY2D_def,
      partialDeriv3D_def, partialDeriv3D_def]
    have hupd0 : (fun t : ℝ => abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))
        (Function.update r 0 t) 1) =
        fun t : ℝ => abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ)) ![t, p.2, 0] 1 := by
      funext t; congr 1; ext i; fin_cases i <;> simp [r]
    have hupd1 : (fun t : ℝ => abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))
        (Function.update r 1 t) 0) =
        fun t : ℝ => abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ)) ![p.1, t, 0] 0 := by
      funext t; congr 1; ext i; fin_cases i <;> simp [r]
    rw [hupd0, hupd1]
    simp [r]
  rw [sarmaBogomolnyiEq2_iff, hH_eq, abrikosovMagneticFieldProfile_def, hrad_r] at hSB2
  have hdF : deriv (fun ρ => F (ρ / ξ)) (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = deriv F u / ξ := by
    have hdiv : HasDerivAt (fun ρ : ℝ => ρ / ξ) (1 / ξ) (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
      (hasDerivAt_id (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))).div_const ξ
    have hd : deriv (fun ρ => F (ρ / ξ)) (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) = deriv F u * (1 / ξ) :=
      (hF.hasDerivAt.comp (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) hdiv).deriv
    rw [hd]
    ring
  rw [hdF] at hSB2
  have hnorm : Complex.normSq
      ((Real.sqrt n₀ : ℂ) * (R u : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ))) =
      n₀ * (R u) ^ 2 := by
    have hexp : Complex.normSq (Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal, one_pow]
    rw [map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, hexp, mul_one,
      Real.mul_self_sqrt hn₀.le, sq]
  rw [hnorm] at hSB2
  have hξsq : ξ ^ 2 = ℏ ^ 2 / (2 * m ^ 2 * s ^ 2) :=
    (coherenceLength_sq ℏ m s).trans (coherenceLengthSq_def ℏ m s)
  have hρu : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = u * ξ := by
    simp only [u]; field_simp [hξ_ne]
  have hu_pos : 0 < u := div_pos hρ hξ_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  rw [hρu] at hSB2
  have hms2_ne : m * s ^ 2 ≠ 0 := mul_ne_zero hm.ne' (pow_ne_zero 2 hs)
  have hrew :
      σ * (e * ℏ / (2 * m * c)) * (-(ℏ * c * (l : ℝ) / e) * (deriv F u / ξ / (u * ξ))) +
        m * s ^ 2 / n₀ * (n₀ * (R u) ^ 2 - n₀) =
      (m * s ^ 2) * (((R u) ^ 2 - 1) - |(l : ℝ)| * deriv F u / u) := by
    have hℏ2 : ℏ ^ 2 / (2 * m * ξ ^ 2) = m * s ^ 2 := by
      rw [hξsq]; field_simp [hℏ, hm.ne', hs]
    calc
      σ * (e * ℏ / (2 * m * c)) * (-(ℏ * c * (l : ℝ) / e) * (deriv F u / ξ / (u * ξ))) +
          m * s ^ 2 / n₀ * (n₀ * (R u) ^ 2 - n₀) =
        -(ℏ ^ 2 / (2 * m * ξ ^ 2)) * ((σ * (l : ℝ)) * deriv F u / u) +
          (m * s ^ 2) * ((R u) ^ 2 - 1) := by
        field_simp [hℏ, hm.ne', he, hc, hn₀.ne', hξ_ne, hu_ne]
      _ = (m * s ^ 2) * (((R u) ^ 2 - 1) - |(l : ℝ)| * deriv F u / u) := by
        rw [hℏ2, hsign]
        ring
  rw [hrew] at hSB2
  have h0 := (mul_eq_zero.mp hSB2).resolve_left hms2_ne
  rw [cylSarmaBogomolnyiEq2_iff]
  linarith

/-- Substituting the Abrikosov ansatz (Eq. 14) into the first general SB equation (Eq. 33) in
coherence-length units recovers the first cylindrical SB equation (Eq. 25): upper sign
($\sigma = +1$) for $l > 0$, lower sign ($\sigma = -1$) for $l < 0$ (`sarma4.tex:295`). -/
theorem cylSB1_of_sarmaEq1_abrikosov {σ : ℝ} (hσ : σ ^ 2 = 1) {l : ℤ}
    (hsign : σ * (l : ℝ) = |(l : ℝ)|)
    {ℏ m e c n₀ s : ℝ} (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀)
    (hs : s ≠ 0)
    (R F : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hρ : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2))
    (hR : DifferentiableAt ℝ R (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / coherenceLength ℏ m s))
    (hDiffφX : DifferentiableAt ℝ (fun t : ℝ => φ (t, p.2)) p.1)
    (hDiffφY : DifferentiableAt ℝ (fun t : ℝ => φ (p.1, t)) p.2)
    (hGradφX : partialX2D φ p = -p.2 / (p.1 ^ 2 + p.2 ^ 2))
    (hGradφY : partialY2D φ p = p.1 / (p.1 ^ 2 + p.2 ^ 2))
    (hSB1 : SarmaBogomolnyiEq1 σ ℏ e c
      (fun q => abrikosovVectorPotential ℏ c e l
        (fun ρ => F (ρ / coherenceLength ℏ m s)) ![q.1, q.2, 0] 0)
      (fun q => abrikosovVectorPotential ℏ c e l
        (fun ρ => F (ρ / coherenceLength ℏ m s)) ![q.1, q.2, 0] 1)
      (fun q => (Real.sqrt n₀ : ℂ) *
        (R (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) / coherenceLength ℏ m s) : ℂ) *
        Complex.exp (Complex.I * ((l : ℝ) * φ q : ℂ))) p) :
    CylSarmaBogomolnyiEq1 l R F (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / coherenceLength ℏ m s) := by
  set ξ : ℝ := coherenceLength ℏ m s
  set ρ0 : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  set u : ℝ := ρ0 / ξ
  have hξ_pos : 0 < ξ := coherenceLength_pos hℏ hm.ne' hs
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hρ_ne : ρ0 ≠ 0 := hρ.ne'
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    have hsq : ρ0 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hρ]
  have hpos_ne : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := hpos.ne'
  have hρsq : ρ0 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hS1 := (sarmaEq1_explicit_iff hσ hℏ _ _ _ p).mp hSB1
  let g : ℝ × ℝ → ℝ := fun q => Real.sqrt n₀ * R (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) / ξ)
  have hdgX : HasDerivAt (fun t : ℝ => (g (t, p.2) : ℂ))
      (((Real.sqrt n₀ / ξ) * deriv R u * (p.1 / ρ0) : ℝ) : ℂ) p.1 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + p.2 ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1).add_const (p.2 ^ 2)
    have h2 := (h1.sqrt hpos_ne).div_const ξ
    have h3 := (hR.hasDerivAt.comp p.1 h2).const_mul (Real.sqrt n₀)
    have h4 : HasDerivAt (fun t : ℝ => (g (t, p.2) : ℂ))
        ((Real.sqrt n₀ * (deriv R u * (2 * p.1 / (2 * ρ0) / ξ)) : ℝ) : ℂ) p.1 := h3.ofReal_comp
    refine h4.congr_deriv (congrArg Complex.ofReal ?_)
    field_simp [hξ_ne, hρ_ne]
  have hdgY : HasDerivAt (fun t : ℝ => (g (p.1, t) : ℂ))
      (((Real.sqrt n₀ / ξ) * deriv R u * (p.2 / ρ0) : ℝ) : ℂ) p.2 := by
    have h1 : HasDerivAt (fun t : ℝ => p.1 ^ 2 + t ^ 2) (2 * p.2) p.2 := by
      simpa using (hasDerivAt_pow 2 p.2).const_add (p.1 ^ 2)
    have h2 := (h1.sqrt hpos_ne).div_const ξ
    have h3 := (hR.hasDerivAt.comp p.2 h2).const_mul (Real.sqrt n₀)
    have h4 : HasDerivAt (fun t : ℝ => (g (p.1, t) : ℂ))
        ((Real.sqrt n₀ * (deriv R u * (2 * p.2 / (2 * ρ0) / ξ)) : ℝ) : ℂ) p.2 := h3.ofReal_comp
    refine h4.congr_deriv (congrArg Complex.ofReal ?_)
    field_simp [hξ_ne, hρ_ne]
  have hexpX : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * ((l : ℝ) * φ (t, p.2) : ℂ)))
      (Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ)) *
        (Complex.I * ((l : ℝ) : ℂ) * (partialX2D φ p : ℂ))) p.1 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((l : ℝ) * φ (t, p.2) : ℂ))
        (Complex.I * ((l : ℝ) : ℂ) * (partialX2D φ p : ℂ)) p.1 := by
      rw [partialX2D_def]
      have h := (hDiffφX.hasDerivAt.ofReal_comp).const_mul (Complex.I * ((l : ℝ) : ℂ))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by ring))
    exact h1.cexp
  have hexpY : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * ((l : ℝ) * φ (p.1, t) : ℂ)))
      (Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ)) *
        (Complex.I * ((l : ℝ) : ℂ) * (partialY2D φ p : ℂ))) p.2 := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((l : ℝ) * φ (p.1, t) : ℂ))
        (Complex.I * ((l : ℝ) : ℂ) * (partialY2D φ p : ℂ)) p.2 := by
      rw [partialY2D_def]
      have h := (hDiffφY.hasDerivAt.ofReal_comp).const_mul (Complex.I * ((l : ℝ) : ℂ))
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => by ring))
    exact h1.cexp
  have hΨ_eq :
      (fun q : ℝ × ℝ => (Real.sqrt n₀ : ℂ) *
        (R (Real.sqrt (q.1 ^ 2 + q.2 ^ 2) / ξ) : ℂ) *
        Complex.exp (Complex.I * ((l : ℝ) * φ q : ℂ))) =
      fun q : ℝ × ℝ => (g q : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * φ q : ℂ)) := by
    funext q; simp only [g, Complex.ofReal_mul]
  rw [hΨ_eq] at hS1
  have hdΨX :
      cPartialX2D (fun q => (g q : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * φ q : ℂ))) p =
        ((((Real.sqrt n₀ / ξ) * deriv R u * (p.1 / ρ0) : ℝ) : ℂ) +
          (g p : ℂ) * (Complex.I * ((l : ℝ) : ℂ) * (partialX2D φ p : ℂ))) *
        Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ)) := by
    rw [cPartialX2D_def]
    have h := (hdgX.mul hexpX).deriv
    change deriv (fun t : ℝ => (g (t, p.2) : ℂ) *
      Complex.exp (Complex.I * ((l : ℝ) * φ (t, p.2) : ℂ))) p.1 = _ at h
    rw [h]
    ring
  have hdΨY :
      cPartialY2D (fun q => (g q : ℂ) * Complex.exp (Complex.I * ((l : ℝ) * φ q : ℂ))) p =
        ((((Real.sqrt n₀ / ξ) * deriv R u * (p.2 / ρ0) : ℝ) : ℂ) +
          (g p : ℂ) * (Complex.I * ((l : ℝ) : ℂ) * (partialY2D φ p : ℂ))) *
        Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ)) := by
    rw [cPartialY2D_def]
    have h := (hdgY.mul hexpY).deriv
    change deriv (fun t : ℝ => (g (p.1, t) : ℂ) *
      Complex.exp (Complex.I * ((l : ℝ) * φ (p.1, t) : ℂ))) p.2 = _ at h
    rw [h]
    ring
  rw [hdΨX, hdΨY, hGradφX, hGradφY] at hS1
  have hAx :
      abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ)) ![p.1, p.2, 0] 0 =
        (ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (-p.2 / ρ0) := by
    simp [abrikosovVectorPotential_apply, cylRadius_def, cylUnitPhi_zero, ρ0, u]
  have hAy :
      abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ)) ![p.1, p.2, 0] 1 =
        (ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (p.1 / ρ0) := by
    simp [abrikosovVectorPotential_apply, cylRadius_def, cylUnitPhi_one, ρ0, u]
  rw [hAx, hAy] at hS1
  have hexp_ne : Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hgp : g p = Real.sqrt n₀ * R u := by simp [g, ρ0, u]
  have hgp_c : (Real.sqrt n₀ : ℂ) * (R (Real.sqrt (p.1 ^ 2 + p.2 ^ 2) / ξ) : ℂ) = (g p : ℂ) := by
    simp [g]
  rw [hgp_c] at hS1
  have h1 :
      ((((Real.sqrt n₀ / ξ) * deriv R u * (p.2 / ρ0) : ℝ) : ℂ) +
          (g p : ℂ) * (Complex.I * ((l : ℝ) : ℂ) * ((p.1 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ))) -
        (σ : ℂ) * Complex.I *
          ((((Real.sqrt n₀ / ξ) * deriv R u * (p.1 / ρ0) : ℝ) : ℂ) +
            (g p : ℂ) * (Complex.I * ((l : ℝ) : ℂ) * ((-p.2 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ))) =
      (σ : ℂ) * ((e / (ℏ * c) : ℝ) : ℂ) *
        ((((ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (-p.2 / ρ0) : ℝ) : ℂ) +
          (σ : ℂ) * Complex.I *
            (((ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (p.1 / ρ0) : ℝ) : ℂ)) * (g p : ℂ) := by
    have hmul :
        ((((((Real.sqrt n₀ / ξ) * deriv R u * (p.2 / ρ0) : ℝ) : ℂ) +
            (g p : ℂ) * (Complex.I * ((l : ℝ) : ℂ) * ((p.1 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ))) -
          (σ : ℂ) * Complex.I *
            ((((Real.sqrt n₀ / ξ) * deriv R u * (p.1 / ρ0) : ℝ) : ℂ) +
              (g p : ℂ) * (Complex.I * ((l : ℝ) : ℂ) * ((-p.2 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ)))) *
          Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ))) =
        ((σ : ℂ) * ((e / (ℏ * c) : ℝ) : ℂ) *
          ((((ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (-p.2 / ρ0) : ℝ) : ℂ) +
            (σ : ℂ) * Complex.I *
              (((ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (p.1 / ρ0) : ℝ) : ℂ)) * (g p : ℂ)) *
          Complex.exp (Complex.I * ((l : ℝ) * φ p : ℂ)) := by
      linear_combination hS1
    exact mul_right_cancel₀ hexp_ne hmul
  rw [hgp] at h1
  have hdiff :
      (((Real.sqrt n₀ / ξ) * (deriv R u - |(l : ℝ)| * F u * R u / u) : ℝ) : ℂ) *
        (((p.2 / ρ0 : ℝ) : ℂ) - (σ : ℂ) * Complex.I * ((p.1 / ρ0 : ℝ) : ℂ)) = 0 := by
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hsignC : (σ : ℂ) * ((l : ℝ) : ℂ) = ((|(l : ℝ)| : ℝ) : ℂ) := by
      simpa [Complex.ofReal_mul] using congrArg Complex.ofReal hsign
    have hρu : u * ξ = ρ0 := by simp only [u]; field_simp [hξ_ne]
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
    have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
    have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ_ne
    have hρC : (ρ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_ne
    have hLHS :
        ((((Real.sqrt n₀ / ξ) * deriv R u * (p.2 / ρ0) : ℝ) : ℂ) +
            ((Real.sqrt n₀ * R u : ℝ) : ℂ) *
              (Complex.I * ((l : ℝ) : ℂ) * ((p.1 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ))) -
          (σ : ℂ) * Complex.I *
            ((((Real.sqrt n₀ / ξ) * deriv R u * (p.1 / ρ0) : ℝ) : ℂ) +
              ((Real.sqrt n₀ * R u : ℝ) : ℂ) *
                (Complex.I * ((l : ℝ) : ℂ) * ((-p.2 / (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ))) =
        (((Real.sqrt n₀ / ξ) * deriv R u -
            |(l : ℝ)| * (Real.sqrt n₀ * R u) / ρ0 : ℝ) : ℂ) *
          (((p.2 / ρ0 : ℝ) : ℂ) - (σ : ℂ) * Complex.I * ((p.1 / ρ0 : ℝ) : ℂ)) := by
      rw [← hρsq]
      push_cast
      rw [← hsignC]
      field_simp [hξC, hρC]
      linear_combination
        ((Real.sqrt n₀ : ℂ) * (R u : ℂ) * (l : ℂ) * (p.2 : ℂ) * (ξ : ℂ) * (σ : ℂ) * hI2) -
        ((Real.sqrt n₀ : ℂ) * (R u : ℂ) * (l : ℂ) * (p.1 : ℂ) * (ξ : ℂ) * Complex.I * hσC)
    have hRHS :
        (σ : ℂ) * ((e / (ℏ * c) : ℝ) : ℂ) *
          ((((ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (-p.2 / ρ0) : ℝ) : ℂ) +
            (σ : ℂ) * Complex.I *
              (((ℏ * c * (l : ℝ) / e) * ((1 - F u) / ρ0) * (p.1 / ρ0) : ℝ) : ℂ)) *
          ((Real.sqrt n₀ * R u : ℝ) : ℂ) =
        ((-(|(l : ℝ)| * (1 - F u) * (Real.sqrt n₀ * R u) / ρ0) : ℝ) : ℂ) *
          (((p.2 / ρ0 : ℝ) : ℂ) - (σ : ℂ) * Complex.I * ((p.1 / ρ0 : ℝ) : ℂ)) := by
      push_cast
      rw [← hsignC]
      field_simp [hℏC, heC, hcC, hρC]
      rw [Complex.ofReal_intCast]
      ring
    rw [hLHS, hRHS] at h1
    have hscalar_eq :
        ((Real.sqrt n₀ / ξ) * deriv R u - |(l : ℝ)| * (Real.sqrt n₀ * R u) / ρ0) -
          (-( |(l : ℝ)| * (1 - F u) * (Real.sqrt n₀ * R u) / ρ0)) =
        (Real.sqrt n₀ / ξ) * (deriv R u - |(l : ℝ)| * F u * R u / u) := by
      rw [← hρu]
      field_simp [hξ_ne, (div_pos hρ hξ_pos).ne']
      ring
    calc
      (((Real.sqrt n₀ / ξ) * (deriv R u - |(l : ℝ)| * F u * R u / u) : ℝ) : ℂ) *
          (((p.2 / ρ0 : ℝ) : ℂ) - (σ : ℂ) * Complex.I * ((p.1 / ρ0 : ℝ) : ℂ)) =
        ((((Real.sqrt n₀ / ξ) * deriv R u - |(l : ℝ)| * (Real.sqrt n₀ * R u) / ρ0 : ℝ) : ℂ) -
          ((-(|(l : ℝ)| * (1 - F u) * (Real.sqrt n₀ * R u) / ρ0) : ℝ) : ℂ)) *
          (((p.2 / ρ0 : ℝ) : ℂ) - (σ : ℂ) * Complex.I * ((p.1 / ρ0 : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_sub, hscalar_eq]
      _ = 0 := by linear_combination h1
  have hvec_ne : (((p.2 / ρ0 : ℝ) : ℂ) - (σ : ℂ) * Complex.I * ((p.1 / ρ0 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, mul_one, sub_zero, zero_add,
      add_zero] at hre him
    have hp2 : p.2 = 0 := (div_eq_zero_iff.mp hre).resolve_right hρ_ne
    have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
    have hp1 : p.1 = 0 := by
      have h' : σ * (p.1 / ρ0) = 0 := by linarith
      exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h').resolve_left hσne)).resolve_right hρ_ne
    rw [hp1, hp2] at hpos
    norm_num at hpos
  have hscalarC := (mul_eq_zero.mp hdiff).resolve_right hvec_ne
  have hscalar : (Real.sqrt n₀ / ξ) * (deriv R u - |(l : ℝ)| * F u * R u / u) = 0 :=
    Complex.ofReal_injective hscalarC
  have hpref : Real.sqrt n₀ / ξ ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hn₀).ne' hξ_ne
  have hres := (mul_eq_zero.mp hscalar).resolve_left hpref
  rw [cylSarmaBogomolnyiEq1_iff]
  linarith

/-! ### 2D Free Energy Densities: Eq. (1), Eq. (40), and Eq. (41) (`sarma4.tex:297–313`) -/

/-- 2D Ginzburg-Landau free energy density (2D restriction of Eq. 1 for $z$-independent planar
fields, `sarma4.tex:50–55, 301`):
$$\frac{1}{2m}\left(|\hat{\Pi}_x \Psi|^2 + |\hat{\Pi}_y \Psi|^2\right)
  + \frac{ms^2}{2n_0}(|\Psi|^2 - n_0)^2 + \frac{H^2}{8\pi}.$$ -/
noncomputable def glFreeEnergyDensity2D (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * m)) *
      (Complex.normSq (kineticMomentumX ℏ e c Ax Ψ p) +
        Complex.normSq (kineticMomentumY ℏ e c Ay Ψ p)) +
    (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ p) - n₀) ^ 2 +
    (magneticField2D Ax Ay p) ^ 2 / (8 * Real.pi)

theorem glFreeEnergyDensity2D_def (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p =
      (1 / (2 * m)) *
          (Complex.normSq (kineticMomentumX ℏ e c Ax Ψ p) +
            Complex.normSq (kineticMomentumY ℏ e c Ay Ψ p)) +
        (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ p) - n₀) ^ 2 +
        (magneticField2D Ax Ay p) ^ 2 / (8 * Real.pi) := by
  rfl

/-- Exact bridge from Section II Eq. (1) (`glFreeEnergyDensity3D`) to the 2D GL free energy
density (`glFreeEnergyDensity2D`) for $z$-independent planar fields (`sarma4.tex:50–55, 301`). -/
theorem glFreeEnergyDensity3D_lift2D_eq {ℏ : ℝ} (hℏ : ℏ ≠ 0) (m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (r : Fin 3 → ℝ) :
    glFreeEnergyDensity3D ℏ m e c n₀ s (lift2DWave Ψ) (lift2DVectorPotential Ax Ay) r =
      glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ (r 0, r 1) := by
  rw [glFreeEnergyDensity3D_def, glFreeEnergyDensity2D_def, cNormSq3D_def, dotSq3D_def,
    Fin.sum_univ_three, Fin.sum_univ_three, lift2DWave_apply, magneticField3D_lift2D]
  have hG := covariantGrad3D_lift2D hℏ e c Ax Ay Ψ r
  rw [hG.1, hG.2.1, hG.2.2]
  simp only [map_zero, add_zero, map_mul, map_div₀, Complex.normSq_I, Complex.normSq_ofReal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add]
  field_simp [hℏ]

/-- Pointwise 2D free energy density in the Hermitian operator form of Eq. (40)
(`\label{BS1}`, `sarma4.tex:303–307`):
$$\frac{1}{2m}\mathrm{Re}\!\left[\Psi^*\left(\hat{\Pi}_x^2 + \hat{\Pi}_y^2\right)\Psi\right]
  + \frac{ms^2}{2n_0}(|\Psi|^2 - n_0)^2 + \frac{H^2}{8\pi}.$$ -/
noncomputable def glFreeEnergyDensity2DBS1 (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * m)) *
      (starRingEnd ℂ (Ψ p) *
        (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) p +
          kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p)).re +
    (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ p) - n₀) ^ 2 +
    (magneticField2D Ax Ay p) ^ 2 / (8 * Real.pi)

theorem glFreeEnergyDensity2DBS1_def (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ p =
      (1 / (2 * m)) *
          (starRingEnd ℂ (Ψ p) *
            (kineticMomentumX ℏ e c Ax (kineticMomentumX ℏ e c Ax Ψ) p +
              kineticMomentumY ℏ e c Ay (kineticMomentumY ℏ e c Ay Ψ) p)).re +
        (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ p) - n₀) ^ 2 +
        (magneticField2D Ax Ay p) ^ 2 / (8 * Real.pi) := by
  rfl

/-- Pointwise 2D free energy density in the combined Bogomol'nyi-Sarma form, Eq. (41)
(`\label{BS2}`, `sarma4.tex:310–313`):
$$\frac{1}{2m}|\hat{\Pi}^\sigma \Psi|^2 + \sigma \frac{e\hbar}{2mc} H |\Psi|^2
  + \frac{ms^2}{2n_0}(|\Psi|^2 - n_0)^2 + \frac{H^2}{8\pi}.$$ -/
noncomputable def glFreeEnergyDensity2DBogoSarma (σ : ℝ) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
    σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p * Complex.normSq (Ψ p) +
    (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ p) - n₀) ^ 2 +
    (magneticField2D Ax Ay p) ^ 2 / (8 * Real.pi)

theorem glFreeEnergyDensity2DBogoSarma_def (σ : ℝ) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p =
      (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p * Complex.normSq (Ψ p) +
        (m * s ^ 2 / (2 * n₀)) * (Complex.normSq (Ψ p) - n₀) ^ 2 +
        (magneticField2D Ax Ay p) ^ 2 / (8 * Real.pi) := by
  rfl

/-! ### Pointwise Hermiticity Divergence Identities (`sarma4.tex:301–313`) -/

private lemma hasDerivAt_conj_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u : ℝ => starRingEnd ℂ (f u)) (starRingEnd ℂ f') t := by
  have hre : HasDerivAt (fun u : ℝ => ((f u).re : ℂ)) ((f'.re : ℝ) : ℂ) t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf).ofReal_comp
  have him : HasDerivAt (fun u : ℝ => ((f u).im : ℂ) * Complex.I)
      (((f'.im : ℝ) : ℂ) * Complex.I) t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf).ofReal_comp.mul_const Complex.I
  have hsub := hre.sub him
  have heq : (fun u : ℝ => starRingEnd ℂ (f u)) =
      fun u => ((f u).re : ℂ) - ((f u).im : ℂ) * Complex.I := by
    funext u; apply Complex.ext <;> simp
  have hderiv : starRingEnd ℂ f' = ((f'.re : ℝ) : ℂ) - ((f'.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [heq, hderiv]
  exact hsub

/-- Pointwise Hermiticity identity for $\hat{\Pi}_x$ (`sarma4.tex:301`):
$$(\hat{\Pi}_x \Psi)^* \Phi = \Psi^* (\hat{\Pi}_x \Phi) + i\hbar\,\partial_x(\Psi^*\Phi).$$ -/
theorem kineticMomentumX_hermitian_pointwise (ℏ e c : ℝ) (Ax : ℝ × ℝ → ℝ)
    (Ψ Φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΦX : DifferentiableAt ℝ (fun t : ℝ => Φ (t, p.2)) p.1) :
    starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p) * Φ p =
      starRingEnd ℂ (Ψ p) * kineticMomentumX ℏ e c Ax Φ p +
        Complex.I * (ℏ : ℂ) * cPartialX2D (fun q => starRingEnd ℂ (Ψ q) * Φ q) p := by
  have hd : cPartialX2D (fun q => starRingEnd ℂ (Ψ q) * Φ q) p =
      starRingEnd ℂ (cPartialX2D Ψ p) * Φ p + starRingEnd ℂ (Ψ p) * cPartialX2D Φ p := by
    rw [cPartialX2D_def, cPartialX2D_def, cPartialX2D_def]
    have h := ((hasDerivAt_conj_of_hasDerivAt hDiffΨX.hasDerivAt).mul hDiffΦX.hasDerivAt).deriv
    change deriv (fun t : ℝ => starRingEnd ℂ (Ψ (t, p.2)) * Φ (t, p.2)) p.1 = _ at h
    simpa only [Prod.mk.eta] using h
  rw [hd, kineticMomentumX_def, kineticMomentumX_def]
  simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Pointwise Hermiticity identity for $\hat{\Pi}_y$ (`sarma4.tex:301`):
$$(\hat{\Pi}_y \Psi)^* \Phi = \Psi^* (\hat{\Pi}_y \Phi) + i\hbar\,\partial_y(\Psi^*\Phi).$$ -/
theorem kineticMomentumY_hermitian_pointwise (ℏ e c : ℝ) (Ay : ℝ × ℝ → ℝ)
    (Ψ Φ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΦY : DifferentiableAt ℝ (fun t : ℝ => Φ (p.1, t)) p.2) :
    starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p) * Φ p =
      starRingEnd ℂ (Ψ p) * kineticMomentumY ℏ e c Ay Φ p +
        Complex.I * (ℏ : ℂ) * cPartialY2D (fun q => starRingEnd ℂ (Ψ q) * Φ q) p := by
  have hd : cPartialY2D (fun q => starRingEnd ℂ (Ψ q) * Φ q) p =
      starRingEnd ℂ (cPartialY2D Ψ p) * Φ p + starRingEnd ℂ (Ψ p) * cPartialY2D Φ p := by
    rw [cPartialY2D_def, cPartialY2D_def, cPartialY2D_def]
    have h := ((hasDerivAt_conj_of_hasDerivAt hDiffΨY.hasDerivAt).mul hDiffΦY.hasDerivAt).deriv
    change deriv (fun t : ℝ => starRingEnd ℂ (Ψ (p.1, t)) * Φ (p.1, t)) p.2 = _ at h
    simpa only [Prod.mk.eta] using h
  rw [hd, kineticMomentumY_def, kineticMomentumY_def]
  simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Pointwise adjointness identity $(\hat{\Pi}^\sigma)^\dagger = \hat{\Pi}^{-\sigma}$
(`sarma4.tex:308`):
$$\Psi^* (\hat{\Pi}^{-\sigma}\hat{\Pi}^\sigma \Psi) = |\hat{\Pi}^\sigma\Psi|^2
  - i\hbar\,\partial_x(\Psi^*\hat{\Pi}^\sigma\Psi)
  - \sigma\hbar\,\partial_y(\Psi^*\hat{\Pi}^\sigma\Psi).$$ -/
theorem sarmaOp_hermitian_pointwise (σ ℏ e c : ℝ) (Ax Ay : ℝ × ℝ → ℝ)
    (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffSX : DifferentiableAt ℝ (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) p.1)
    (hDiffSY : DifferentiableAt ℝ (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) p.2) :
    starRingEnd ℂ (Ψ p) * sarmaOp (-σ) ℏ e c Ax Ay (sarmaOp σ ℏ e c Ax Ay Ψ) p =
      (Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) : ℂ) -
        Complex.I * (ℏ : ℂ) *
          cPartialX2D (fun q => starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q) p -
        (σ : ℂ) * (ℏ : ℂ) *
          cPartialY2D (fun q => starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q) p := by
  set Φ : ℝ × ℝ → ℂ := sarmaOp σ ℏ e c Ax Ay Ψ
  have hx := kineticMomentumX_hermitian_pointwise ℏ e c Ax Ψ Φ p hDiffΨX hDiffSX
  have hy := kineticMomentumY_hermitian_pointwise ℏ e c Ay Ψ Φ p hDiffΨY hDiffSY
  have hnorm : (Complex.normSq (Φ p) : ℂ) = starRingEnd ℂ (Φ p) * Φ p :=
    Complex.normSq_eq_conj_mul_self
  have hconjΦ : starRingEnd ℂ (Φ p) =
      starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p) -
        (σ : ℂ) * Complex.I * starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p) := by
    simp only [Φ, sarmaOp_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [sarmaOp_def, hnorm, hconjΦ]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  push_cast
  linear_combination
    -hx + ((σ : ℂ) * Complex.I) * hy +
    ((σ : ℂ) * (ℏ : ℂ) * cPartialY2D (fun q => starRingEnd ℂ (Ψ q) * Φ q) p) * hI2

private lemma cPartialX2D_re (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ (fun t : ℝ => F (t, p.2)) p.1) :
    (cPartialX2D F p).re = partialX2D (fun q => (F q).re) p := by
  rw [cPartialX2D_def, partialX2D_def]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1 hF.hasDerivAt).deriv.symm

private lemma cPartialX2D_im (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ (fun t : ℝ => F (t, p.2)) p.1) :
    (cPartialX2D F p).im = partialX2D (fun q => (F q).im) p := by
  rw [cPartialX2D_def, partialX2D_def]
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1 hF.hasDerivAt).deriv.symm

private lemma cPartialY2D_re (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ (fun t : ℝ => F (p.1, t)) p.2) :
    (cPartialY2D F p).re = partialY2D (fun q => (F q).re) p := by
  rw [cPartialY2D_def, partialY2D_def]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2 hF.hasDerivAt).deriv.symm

private lemma cPartialY2D_im (F : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ (fun t : ℝ => F (p.1, t)) p.2) :
    (cPartialY2D F p).im = partialY2D (fun q => (F q).im) p := by
  rw [cPartialY2D_def, partialY2D_def]
  exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2 hF.hasDerivAt).deriv.symm

private lemma re_I_mul_ofReal_mul (a : ℝ) (z : ℂ) :
    (Complex.I * (a : ℂ) * z).re = -a * z.im := by
  simp [Complex.mul_re, Complex.mul_im]

private lemma re_ofReal_mul_ofReal_mul (a b : ℝ) (z : ℂ) :
    ((a : ℂ) * (b : ℂ) * z).re = a * b * z.re := by
  simp [Complex.mul_re, Complex.mul_im]

/-- Pointwise Hermiticity divergence identity relating Eq. (1) in 2D (`glFreeEnergyDensity2D`)
to Eq. (40) (`glFreeEnergyDensity2DBS1`, `sarma4.tex:301–307`):
$$\mathcal{F}_{2\mathrm{D}} = \mathcal{F}_{\mathrm{BS1}}
  - \frac{\hbar}{2m}\left[\partial_x\mathrm{Im}(\Psi^*\hat{\Pi}_x\Psi)
    + \partial_y\mathrm{Im}(\Psi^*\hat{\Pi}_y\Psi)\right].$$ -/
theorem glFreeEnergyDensity2D_eq_BS1_pointwise (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2) :
    glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p =
      glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ p -
        (ℏ / (2 * m)) *
          (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).im) p +
            partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).im) p) := by
  have hx := congrArg Complex.re
    (kineticMomentumX_hermitian_pointwise ℏ e c Ax Ψ (kineticMomentumX ℏ e c Ax Ψ) p
      hDiffΨX hDiffPixX)
  have hy := congrArg Complex.re
    (kineticMomentumY_hermitian_pointwise ℏ e c Ay Ψ (kineticMomentumY ℏ e c Ay Ψ) p
      hDiffΨY hDiffPiyY)
  have hDiffProdX : DifferentiableAt ℝ
      (fun t : ℝ => starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1 :=
    ((hasDerivAt_conj_of_hasDerivAt hDiffΨX.hasDerivAt).mul hDiffPixX.hasDerivAt).differentiableAt
  have hDiffProdY : DifferentiableAt ℝ
      (fun t : ℝ => starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2 :=
    ((hasDerivAt_conj_of_hasDerivAt hDiffΨY.hasDerivAt).mul hDiffPiyY.hasDerivAt).differentiableAt
  have hnx : (starRingEnd ℂ (kineticMomentumX ℏ e c Ax Ψ p) * kineticMomentumX ℏ e c Ax Ψ p).re =
      Complex.normSq (kineticMomentumX ℏ e c Ax Ψ p) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hny : (starRingEnd ℂ (kineticMomentumY ℏ e c Ay Ψ p) * kineticMomentumY ℏ e c Ay Ψ p).re =
      Complex.normSq (kineticMomentumY ℏ e c Ay Ψ p) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [hnx, Complex.add_re, re_I_mul_ofReal_mul,
    cPartialX2D_im (fun q => starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q) p
      hDiffProdX] at hx
  rw [hny, Complex.add_re, re_I_mul_ofReal_mul,
    cPartialY2D_im (fun q => starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q) p
      hDiffProdY] at hy
  rw [glFreeEnergyDensity2D_def, glFreeEnergyDensity2DBS1_def, mul_add (starRingEnd ℂ (Ψ p)),
    Complex.add_re, hx, hy]
  ring

/-- Pointwise Hermiticity + operator-square identity relating Eq. (40) (`glFreeEnergyDensity2DBS1`)
to Eq. (41) (`glFreeEnergyDensity2DBogoSarma`, `sarma4.tex:308–313`):
$$\mathcal{F}_{\mathrm{BS1}} = \mathcal{F}_{\mathrm{BS2}}
  + \frac{\hbar}{2m}\left[\partial_x\mathrm{Im}(\Psi^*\hat{\Pi}^\sigma\Psi)
    - \sigma\,\partial_y\mathrm{Re}(\Psi^*\hat{\Pi}^\sigma\Psi)\right].$$ -/
theorem glFreeEnergyDensity2DBS1_eq_BS2_pointwise {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p) :
    glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ p =
      glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p +
        (ℏ / (2 * m)) *
          (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).im) p -
            σ * partialY2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).re) p) := by
  have hDiffSX : DifferentiableAt ℝ (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) p.1 := by
    have hfun : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) =
        fun t => kineticMomentumX ℏ e c Ax Ψ (t, p.2) +
          (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ (t, p.2) := by
      funext t; rw [sarmaOp_def]
    rw [hfun]
    exact hDiffPixX.add (hDiffPiyX.const_mul _)
  have hDiffSY : DifferentiableAt ℝ (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) p.2 := by
    have hfun : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) =
        fun t => kineticMomentumX ℏ e c Ax Ψ (p.1, t) +
          (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ (p.1, t) := by
      funext t; rw [sarmaOp_def]
    rw [hfun]
    exact hDiffPixY.add (hDiffPiyY.const_mul _)
  have hDiffProdX : DifferentiableAt ℝ
      (fun t : ℝ => starRingEnd ℂ (Ψ (t, p.2)) * sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) p.1 :=
    ((hasDerivAt_conj_of_hasDerivAt hDiffΨX.hasDerivAt).mul hDiffSX.hasDerivAt).differentiableAt
  have hDiffProdY : DifferentiableAt ℝ
      (fun t : ℝ => starRingEnd ℂ (Ψ (p.1, t)) * sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) p.2 :=
    ((hasDerivAt_conj_of_hasDerivAt hDiffΨY.hasDerivAt).mul hDiffSY.hasDerivAt).differentiableAt
  have hSq := kineticMomentumSq_eq_sarmaOp hσ ℏ e c Ax Ay Ψ p hDiffAxY hDiffAyX hDiffΨX hDiffΨY
    hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY hSchwarz
  have hHerm := congrArg Complex.re
    (sarmaOp_hermitian_pointwise σ ℏ e c Ax Ay Ψ p hDiffΨX hDiffΨY hDiffSX hDiffSY)
  rw [Complex.sub_re, Complex.sub_re, Complex.ofReal_re, re_I_mul_ofReal_mul,
    re_ofReal_mul_ofReal_mul,
    cPartialX2D_im (fun q => starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q) p hDiffProdX,
    cPartialY2D_re (fun q => starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q) p hDiffProdY]
    at hHerm
  have hMag :
      (starRingEnd ℂ (Ψ p) *
        ((σ : ℂ) * ((e * ℏ / c : ℝ) : ℂ) * (magneticField2D Ax Ay p : ℂ) * Ψ p)).re =
      σ * (e * ℏ / c) * magneticField2D Ax Ay p * Complex.normSq (Ψ p) := by
    have hrew :
        starRingEnd ℂ (Ψ p) *
            ((σ : ℂ) * ((e * ℏ / c : ℝ) : ℂ) * (magneticField2D Ax Ay p : ℂ) * Ψ p) =
          ((σ * (e * ℏ / c) * magneticField2D Ax Ay p * Complex.normSq (Ψ p) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      push_cast
      ring
    rw [hrew, Complex.ofReal_re]
  rw [glFreeEnergyDensity2DBS1_def, glFreeEnergyDensity2DBogoSarma_def, hSq,
    mul_add (starRingEnd ℂ (Ψ p)), Complex.add_re, hHerm, hMag]
  ring

/-- Combined pointwise divergence identity relating Eq. (1) in 2D (`glFreeEnergyDensity2D`)
directly to Eq. (41) (`glFreeEnergyDensity2DBogoSarma`, `sarma4.tex:301–313`):
$$\mathcal{F}_{2\mathrm{D}} = \mathcal{F}_{\mathrm{BS2}}
  + \frac{\sigma\hbar}{2m}\left[\partial_x\mathrm{Re}(\Psi^*\hat{\Pi}_y\Psi)
    - \partial_y\mathrm{Re}(\Psi^*\hat{\Pi}_x\Psi)\right].$$ -/
theorem glFreeEnergyDensity2D_eq_BS2_pointwise {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hDiffAxY : DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p) :
    glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p =
      glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p +
        (σ * ℏ / (2 * m)) *
          (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re) p -
            partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re) p) := by
  have h1 := glFreeEnergyDensity2D_eq_BS1_pointwise ℏ m e c n₀ s Ax Ay Ψ p
    hDiffΨX hDiffΨY hDiffPixX hDiffPiyY
  have h2 := glFreeEnergyDensity2DBS1_eq_BS2_pointwise hσ ℏ m e c n₀ s Ax Ay Ψ p
    hDiffAxY hDiffAyX hDiffΨX hDiffΨY hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY
    hSchwarz
  have hDiffPxX : DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumX ℏ e c Ax Ψ (t, p.2)).im) p.1 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_conj_of_hasDerivAt hDiffΨX.hasDerivAt).mul
        hDiffPixX.hasDerivAt)).differentiableAt
  have hDiffPyX : DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumY ℏ e c Ay Ψ (t, p.2)).re) p.1 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_conj_of_hasDerivAt hDiffΨX.hasDerivAt).mul
        hDiffPiyX.hasDerivAt)).differentiableAt
  have hDiffPxY : DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumX ℏ e c Ax Ψ (p.1, t)).re) p.2 :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_conj_of_hasDerivAt hDiffΨY.hasDerivAt).mul
        hDiffPixY.hasDerivAt)).differentiableAt
  have hDiffPyY : DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumY ℏ e c Ay Ψ (p.1, t)).im) p.2 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_conj_of_hasDerivAt hDiffΨY.hasDerivAt).mul
        hDiffPiyY.hasDerivAt)).differentiableAt
  have hXsplit :
      partialX2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).im) p =
        partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).im) p +
          σ * partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re) p := by
    rw [partialX2D_def, partialX2D_def, partialX2D_def]
    have hfun :
        (fun t : ℝ => (starRingEnd ℂ (Ψ (t, p.2)) * sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)).im) =
        fun t => (starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumX ℏ e c Ax Ψ (t, p.2)).im +
          σ * (starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumY ℏ e c Ay Ψ (t, p.2)).re := by
      funext t
      rw [sarmaOp_def, mul_add]
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hfun]
    exact (hDiffPxX.hasDerivAt.add (hDiffPyX.hasDerivAt.const_mul σ)).deriv
  have hYsplit :
      partialY2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).re) p =
        partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re) p -
          σ * partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).im) p := by
    rw [partialY2D_def, partialY2D_def, partialY2D_def]
    have hfun :
        (fun t : ℝ => (starRingEnd ℂ (Ψ (p.1, t)) * sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)).re) =
        fun t => (starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumX ℏ e c Ax Ψ (p.1, t)).re -
          σ * (starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumY ℏ e c Ay Ψ (p.1, t)).im := by
      funext t
      rw [sarmaOp_def, mul_add]
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hfun]
    exact (hDiffPxY.hasDerivAt.sub (hDiffPyY.hasDerivAt.const_mul σ)).deriv
  rw [h1, h2, hXsplit, hYsplit]
  linear_combination
    (ℏ / (2 * m) *
      partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).im) p) * hσ

/-! ### 2D Integration by Parts and Integrated Free Energy Equalities (`sarma4.tex:301–313`) -/

/-- 2D vanishing-divergence lemma in $x$: if $F : \mathbb{R}^2 \to \mathbb{R}$ is differentiable
in $x$ everywhere with $\partial_x F \in L^1(\mathbb{R}^2)$ and $F(x, y) \to 0$ as
$x \to \pm\infty$ for every $y$, then $\int_{\mathbb{R}^2} \partial_x F\,dx\,dy = 0$. -/
theorem integral_partialX2D_eq_zero (F : ℝ × ℝ → ℝ)
    (hDiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => F (t, p.2)) p.1)
    (hInt : Integrable (partialX2D F))
    (hBot : ∀ y : ℝ, Tendsto (fun x : ℝ => F (x, y)) atBot (𝓝 0))
    (hTop : ∀ y : ℝ, Tendsto (fun x : ℝ => F (x, y)) atTop (𝓝 0)) :
    ∫ p : ℝ × ℝ, partialX2D F p = 0 := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hprod, integral_prod_symm _ hInt]
  have hae : (fun y : ℝ => ∫ x : ℝ, partialX2D F (x, y)) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hInt.prod_left_ae] with y hy
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => F (t, y)) (partialX2D F (x, y)) x := by
      intro x; rw [partialX2D_def]; exact (hDiff (x, y)).hasDerivAt
    have h := integral_of_hasDerivAt_of_tendsto hderiv hy (hBot y) (hTop y)
    simpa using h
  rw [integral_congr_ae hae, integral_zero]

/-- 2D vanishing-divergence lemma in $y$: if $F : \mathbb{R}^2 \to \mathbb{R}$ is differentiable
in $y$ everywhere with $\partial_y F \in L^1(\mathbb{R}^2)$ and $F(x, y) \to 0$ as
$y \to \pm\infty$ for every $x$, then $\int_{\mathbb{R}^2} \partial_y F\,dx\,dy = 0$. -/
theorem integral_partialY2D_eq_zero (F : ℝ × ℝ → ℝ)
    (hDiff : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => F (p.1, t)) p.2)
    (hInt : Integrable (partialY2D F))
    (hBot : ∀ x : ℝ, Tendsto (fun y : ℝ => F (x, y)) atBot (𝓝 0))
    (hTop : ∀ x : ℝ, Tendsto (fun y : ℝ => F (x, y)) atTop (𝓝 0)) :
    ∫ p : ℝ × ℝ, partialY2D F p = 0 := by
  have hprod : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hprod, integral_prod _ hInt]
  have hae : (fun x : ℝ => ∫ y : ℝ, partialY2D F (x, y)) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hInt.prod_right_ae] with x hx
    have hderiv : ∀ y : ℝ, HasDerivAt (fun t : ℝ => F (x, t)) (partialY2D F (x, y)) y := by
      intro y; rw [partialY2D_def]; exact (hDiff (x, y)).hasDerivAt
    have h := integral_of_hasDerivAt_of_tendsto hderiv hx (hBot x) (hTop x)
    simpa using h
  rw [integral_congr_ae hae, integral_zero]

/-- Integrated Hermiticity equivalence between the 2D GL free energy (Eq. 1 in 2D) and Eq. (40)
(`\label{BS1}`, `sarma4.tex:301–307`) under decaying boundary currents at infinity. -/
theorem glFreeEnergy2D_eq_BS1 (ℏ m e c n₀ s : ℝ) (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hDiffΨX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffPixX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hIntBS1 : Integrable (glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ))
    (hIntDivX : Integrable (partialX2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).im)))
    (hIntDivY : Integrable (partialY2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).im)))
    (hBotX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).im)
        atBot (𝓝 0))
    (hTopX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).im)
        atTop (𝓝 0))
    (hBotY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).im)
        atBot (𝓝 0))
    (hTopY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).im)
        atTop (𝓝 0)) :
    (∫ p : ℝ × ℝ, glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p) =
      ∫ p : ℝ × ℝ, glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ p := by
  have hfun :
      glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ =
      fun p => glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ p -
        (ℏ / (2 * m)) *
          (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).im) p +
            partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).im) p) := by
    funext p
    exact glFreeEnergyDensity2D_eq_BS1_pointwise ℏ m e c n₀ s Ax Ay Ψ p
      (hDiffΨX p) (hDiffΨY p) (hDiffPixX p) (hDiffPiyY p)
  have hDiffImX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumX ℏ e c Ax Ψ (t, p.2)).im) p.1 :=
    fun p => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_conj_of_hasDerivAt (hDiffΨX p).hasDerivAt).mul
        (hDiffPixX p).hasDerivAt)).differentiableAt
  have hDiffImY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumY ℏ e c Ay Ψ (p.1, t)).im) p.2 :=
    fun p => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_conj_of_hasDerivAt (hDiffΨY p).hasDerivAt).mul
        (hDiffPiyY p).hasDerivAt)).differentiableAt
  have hX0 := integral_partialX2D_eq_zero _ hDiffImX hIntDivX hBotX hTopX
  have hY0 := integral_partialY2D_eq_zero _ hDiffImY hIntDivY hBotY hTopY
  have hIntSub : Integrable (fun p : ℝ × ℝ => (ℏ / (2 * m)) *
      (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).im) p +
        partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).im) p)) :=
    (hIntDivX.add hIntDivY).const_mul (ℏ / (2 * m))
  rw [hfun]
  dsimp only
  rw [integral_sub hIntBS1 hIntSub, integral_const_mul, integral_add hIntDivX hIntDivY, hX0, hY0]
  ring

/-- Integrated equivalence between Eq. (40) and Eq. (41) (`\label{BS2}`,
`sarma4.tex:308–313`) using the operator square identity (Eq. 32) and
$(\hat{\Pi}^\pm)^\dagger = \hat{\Pi}^\mp$. -/
theorem glFreeEnergy2D_BS1_eq_BS2 {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hDiffAxY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : ∀ p : ℝ × ℝ, cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p)
    (hIntBS2 : Integrable (glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ))
    (hIntDivX : Integrable (partialX2D
      (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).im)))
    (hIntDivY : Integrable (partialY2D
      (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).re)))
    (hBotX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * sarmaOp σ ℏ e c Ax Ay Ψ (x, y)).im)
        atBot (𝓝 0))
    (hTopX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * sarmaOp σ ℏ e c Ax Ay Ψ (x, y)).im)
        atTop (𝓝 0))
    (hBotY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * sarmaOp σ ℏ e c Ax Ay Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * sarmaOp σ ℏ e c Ax Ay Ψ (x, y)).re)
        atTop (𝓝 0)) :
    (∫ p : ℝ × ℝ, glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ p) =
      ∫ p : ℝ × ℝ, glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p := by
  have hfun :
      glFreeEnergyDensity2DBS1 ℏ m e c n₀ s Ax Ay Ψ =
      fun p => glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p +
        (ℏ / (2 * m)) *
          (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).im) p -
            σ * partialY2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).re) p) := by
    funext p
    exact glFreeEnergyDensity2DBS1_eq_BS2_pointwise hσ ℏ m e c n₀ s Ax Ay Ψ p
      (hDiffAxY p) (hDiffAyX p) (hDiffΨX p) (hDiffΨY p) (hDiffΨXY p) (hDiffΨYX p)
      (hDiffPixX p) (hDiffPiyX p) (hDiffPixY p) (hDiffPiyY p) (hSchwarz p)
  have hDiffSX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) p.1 := by
    intro p
    have hf : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)) =
        fun t => kineticMomentumX ℏ e c Ax Ψ (t, p.2) +
          (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ (t, p.2) := by
      funext t; rw [sarmaOp_def]
    rw [hf]
    exact (hDiffPixX p).add ((hDiffPiyX p).const_mul _)
  have hDiffSY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) p.2 := by
    intro p
    have hf : (fun t : ℝ => sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)) =
        fun t => kineticMomentumX ℏ e c Ax Ψ (p.1, t) +
          (σ : ℂ) * Complex.I * kineticMomentumY ℏ e c Ay Ψ (p.1, t) := by
      funext t; rw [sarmaOp_def]
    rw [hf]
    exact (hDiffPixY p).add ((hDiffPiyY p).const_mul _)
  have hDiffImX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (t, p.2)) * sarmaOp σ ℏ e c Ax Ay Ψ (t, p.2)).im) p.1 :=
    fun p => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_conj_of_hasDerivAt (hDiffΨX p).hasDerivAt).mul
        (hDiffSX p).hasDerivAt)).differentiableAt
  have hDiffReY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (p.1, t)) * sarmaOp σ ℏ e c Ax Ay Ψ (p.1, t)).re) p.2 :=
    fun p => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_conj_of_hasDerivAt (hDiffΨY p).hasDerivAt).mul
        (hDiffSY p).hasDerivAt)).differentiableAt
  have hX0 := integral_partialX2D_eq_zero _ hDiffImX hIntDivX hBotX hTopX
  have hY0 := integral_partialY2D_eq_zero _ hDiffReY hIntDivY hBotY hTopY
  have hIntAdd : Integrable (fun p : ℝ × ℝ => (ℏ / (2 * m)) *
      (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).im) p -
        σ * partialY2D (fun q => (starRingEnd ℂ (Ψ q) * sarmaOp σ ℏ e c Ax Ay Ψ q).re) p)) :=
    (hIntDivX.sub (hIntDivY.const_mul σ)).const_mul (ℏ / (2 * m))
  rw [hfun]
  dsimp only
  rw [integral_add hIntBS2 hIntAdd, integral_const_mul,
    integral_sub hIntDivX (hIntDivY.const_mul σ), integral_const_mul, hX0, hY0]
  ring

/-- Integrated equivalence between the actual 2D GL free energy (Eq. 1 in 2D) and the combined
Bogomol'nyi-Sarma form Eq. (41) (`\label{BS2}`, `sarma4.tex:301–313`) when the planar supercurrent
components $\mathrm{Re}(\Psi^*\hat{\Pi}_{x,y}\Psi)$ vanish at infinity. -/
theorem glFreeEnergy2D_eq_BS2 {σ : ℝ} (hσ : σ ^ 2 = 1) (ℏ m e c n₀ s : ℝ)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hDiffAxY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : ∀ p : ℝ × ℝ, cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p)
    (hIntBS2 : Integrable (glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ))
    (hIntCurlX : Integrable (partialX2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re)))
    (hIntCurlY : Integrable (partialY2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re)))
    (hBotX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).re)
        atTop (𝓝 0))
    (hBotY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).re)
        atTop (𝓝 0)) :
    (∫ p : ℝ × ℝ, glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p) =
      ∫ p : ℝ × ℝ, glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p := by
  have hfun :
      glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ =
      fun p => glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p +
        (σ * ℏ / (2 * m)) *
          (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re) p -
            partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re) p) := by
    funext p
    exact glFreeEnergyDensity2D_eq_BS2_pointwise hσ ℏ m e c n₀ s Ax Ay Ψ p
      (hDiffAxY p) (hDiffAyX p) (hDiffΨX p) (hDiffΨY p) (hDiffΨXY p) (hDiffΨYX p)
      (hDiffPixX p) (hDiffPiyX p) (hDiffPixY p) (hDiffPiyY p) (hSchwarz p)
  have hDiffReX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (t, p.2)) * kineticMomentumY ℏ e c Ay Ψ (t, p.2)).re) p.1 :=
    fun p => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_conj_of_hasDerivAt (hDiffΨX p).hasDerivAt).mul
        (hDiffPiyX p).hasDerivAt)).differentiableAt
  have hDiffReY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ
      (fun t : ℝ => (starRingEnd ℂ (Ψ (p.1, t)) * kineticMomentumX ℏ e c Ax Ψ (p.1, t)).re) p.2 :=
    fun p => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_conj_of_hasDerivAt (hDiffΨY p).hasDerivAt).mul
        (hDiffPixY p).hasDerivAt)).differentiableAt
  have hX0 := integral_partialX2D_eq_zero _ hDiffReX hIntCurlX hBotX hTopX
  have hY0 := integral_partialY2D_eq_zero _ hDiffReY hIntCurlY hBotY hTopY
  have hIntAdd : Integrable (fun p : ℝ × ℝ => (σ * ℏ / (2 * m)) *
      (partialX2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re) p -
        partialY2D (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re) p)) :=
    (hIntCurlX.sub hIntCurlY).const_mul (σ * ℏ / (2 * m))
  rw [hfun]
  dsimp only
  rw [integral_add hIntBS2 hIntAdd, integral_const_mul, integral_sub hIntCurlX hIntCurlY, hX0, hY0]
  ring

/-! ### Completing the Square (Eq. 42) and Quantized-Flux Bound (`sarma4.tex:314–326`) -/

/-- Pointwise completing-the-square identity of the combined Bogomol'nyi-Sarma procedure,
Eq. (42) (`\label{BS3}`, `sarma4.tex:316–320`), valid without cylindrical symmetry for any
$\sigma \in \{+1, -1\}$:
$$\mathcal{F}_{\mathrm{BS2}} = \frac{1}{2m}|\hat{\Pi}^\sigma\Psi|^2
  + \sigma\left(\frac{e\hbar}{2mc} - \sqrt{\frac{ms^2}{4\pi n_0}}\right) H |\Psi|^2
  + \frac{n_0}{2ms^2}\left[\frac{ms^2}{n_0}(|\Psi|^2 - n_0)
    + \sigma\sqrt{\frac{ms^2}{4\pi n_0}} H\right]^2
  + \sigma n_0 \sqrt{\frac{ms^2}{4\pi n_0}} H.$$ -/
theorem glFreeEnergy2D_bogomolnyiSarma_pointwise {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℏ m e c n₀ s : ℝ} (hm : 0 < m) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p =
      (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        σ * (e * ℏ / (2 * m * c) - Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀))) *
          magneticField2D Ax Ay p * Complex.normSq (Ψ p) +
        (n₀ / (2 * m * s ^ 2)) *
          ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
            σ * Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)) * magneticField2D Ax Ay p) ^ 2 +
        σ * n₀ * Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)) * magneticField2D Ax Ay p := by
  rw [glFreeEnergyDensity2DBogoSarma_def]
  have hrad : 0 ≤ m * s ^ 2 / (4 * Real.pi * n₀) := by positivity
  have hsq : (Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀))) ^ 2 =
      m * s ^ 2 / (4 * Real.pi * n₀) := Real.sq_sqrt hrad
  set α : ℝ := Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀))
  set H : ℝ := magneticField2D Ax Ay p
  set N : ℝ := Complex.normSq (Ψ p)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : m ≠ 0 := hm.ne'
  have hn₀' : n₀ ≠ 0 := hn₀.ne'
  have hterm :
      (n₀ / (2 * m * s ^ 2)) * (σ * α * H) ^ 2 = H ^ 2 / (8 * Real.pi) := by
    calc
      (n₀ / (2 * m * s ^ 2)) * (σ * α * H) ^ 2 =
          (n₀ / (2 * m * s ^ 2)) * σ ^ 2 * α ^ 2 * H ^ 2 := by ring
      _ = (n₀ / (2 * m * s ^ 2)) * 1 * (m * s ^ 2 / (4 * Real.pi * n₀)) * H ^ 2 := by
        rw [hσ, hsq]
      _ = H ^ 2 / (8 * Real.pi) := by
        field_simp [hm', hs, hn₀', hpi]
        ring
  calc
    (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        σ * (e * ℏ / (2 * m * c)) * H * N +
        (m * s ^ 2 / (2 * n₀)) * (N - n₀) ^ 2 + H ^ 2 / (8 * Real.pi) =
      (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        σ * (e * ℏ / (2 * m * c)) * H * N +
        (m * s ^ 2 / (2 * n₀)) * (N - n₀) ^ 2 +
        (n₀ / (2 * m * s ^ 2)) * (σ * α * H) ^ 2 := by
      rw [hterm]
    _ = _ := by
      field_simp [hm', hs, hn₀']
      ring

/-- Equivalence of the vanishing of the indefinite cross-term coefficient in Eq. (42)
(`sarma4.tex:321`) with the Bogomol'nyi point $\kappa = 1/\sqrt{2}$ (for positive $e, \hbar, c, m,
n_0, s$):
$$\frac{e\hbar}{2mc} = \sqrt{\frac{ms^2}{4\pi n_0}} \iff \kappa = \frac{1}{\sqrt{2}}.$$ -/
theorem bogomolnyiSarma_crossTerm_zero_iff {ℏ m e c n₀ s : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hn₀ : 0 < n₀) (hs : 0 < s) :
    e * ℏ / (2 * m * c) - Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)) = 0 ↔
      glParameter ℏ m e c n₀ s = bogomolnyiPoint := by
  rw [sub_eq_zero, glParameter_eq_bogomolnyiPoint_iff hℏ.ne' hm he.ne' hc.ne' hn₀ hs.ne']
  have hLHS_pos : 0 < e * ℏ / (2 * m * c) := by positivity
  have hRHS_nonneg : 0 ≤ m * s ^ 2 / (4 * Real.pi * n₀) := by positivity
  have hRHS_pos : 0 < Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsq_iff :
      e * ℏ / (2 * m * c) = Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)) ↔
        (e * ℏ / (2 * m * c)) ^ 2 = m * s ^ 2 / (4 * Real.pi * n₀) := by
    constructor
    · intro h; rw [h, Real.sq_sqrt hRHS_nonneg]
    · intro h
      have hsq : (e * ℏ / (2 * m * c)) ^ 2 = (Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀))) ^ 2 := by
        rw [Real.sq_sqrt hRHS_nonneg, h]
      nlinarith [sq_nonneg (e * ℏ / (2 * m * c) - Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)))]
  rw [hsq_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd1 : (2 * m * c) ^ 2 ≠ 0 := by positivity
  have hd2 : 4 * Real.pi * n₀ ≠ 0 := by positivity
  rw [div_pow, div_eq_div_iff hd1 hd2]
  constructor <;> intro h <;> linarith

/-- At the Bogomol'nyi point $\kappa = 1/\sqrt{2}$, the combined Bogomol'nyi-Sarma 2D free energy
density (Eq. 42, `sarma4.tex:321–325`) reduces to two non-negative squares plus the topological
flux term $\sigma \frac{e\hbar n_0}{2mc} H$:
$$\mathcal{F}_{\mathrm{BS2}} = \frac{1}{2m}|\hat{\Pi}^\sigma\Psi|^2
  + \frac{n_0}{2ms^2}\left[\frac{ms^2}{n_0}(|\Psi|^2 - n_0)
    + \sigma\frac{e\hbar}{2mc} H\right]^2
  + \sigma \frac{e\hbar n_0}{2mc} H.$$ -/
theorem glFreeEnergy2D_bogomolnyiSarma_critical {σ : ℝ} (hσ : σ ^ 2 = 1)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hn₀ : 0 < n₀) (hs : 0 < s)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p =
      (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        (n₀ / (2 * m * s ^ 2)) *
          ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
            σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2 +
        σ * (e * ℏ * n₀ / (2 * m * c)) * magneticField2D Ax Ay p := by
  have hcross := (bogomolnyiSarma_crossTerm_zero_iff hℏ hm he hc hn₀ hs).mpr hκ
  have hsqrt_eq : Real.sqrt (m * s ^ 2 / (4 * Real.pi * n₀)) = e * ℏ / (2 * m * c) := by
    linarith
  rw [glFreeEnergy2D_bogomolnyiSarma_pointwise hσ hm hn₀ hs.ne' Ax Ay Ψ p, hcross, hsqrt_eq]
  ring

/-- Integrated lower bound on the Eq. (41) functional under quantized magnetic
flux (`sarma4.tex:323–325`). -/
theorem glFreeEnergy2DBS2_ge_quantized_bound {σ : ℝ} (hσ : σ ^ 2 = 1) {l : ℤ}
    (hsign : σ * (l : ℝ) = |(l : ℝ)|)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hn₀ : 0 < n₀) (hs : 0 < s)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hIntSq : Integrable (fun p : ℝ × ℝ =>
      (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        (n₀ / (2 * m * s ^ 2)) *
          ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
            σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2))
    (hIntH : Integrable (magneticField2D Ax Ay))
    (hFlux : (∫ p : ℝ × ℝ, magneticField2D Ax Ay p) = fluxQuantum ℏ c e * (l : ℝ)) :
    (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| ≤
      ∫ p : ℝ × ℝ, glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p := by
  have hfun :
      glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ =
      fun p =>
        ((1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
          (n₀ / (2 * m * s ^ 2)) *
            ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
              σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2) +
        (σ * (e * ℏ * n₀ / (2 * m * c))) * magneticField2D Ax Ay p := by
    funext p
    exact glFreeEnergy2D_bogomolnyiSarma_critical hσ hℏ hm he hc hn₀ hs hκ Ax Ay Ψ p
  rw [hfun, integral_add hIntSq (hIntH.const_mul _), integral_const_mul, hFlux, fluxQuantum_def]
  have hnonneg :
      0 ≤ ∫ p : ℝ × ℝ,
        ((1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
          (n₀ / (2 * m * s ^ 2)) *
            ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
              σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2) := by
    refine integral_nonneg (fun p => ?_)
    have h1 : 0 ≤ (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) :=
      mul_nonneg (by positivity) (Complex.normSq_nonneg _)
    have h2 : 0 ≤ (n₀ / (2 * m * s ^ 2)) *
        ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
          σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    exact add_nonneg h1 h2
  have htop :
      σ * (e * ℏ * n₀ / (2 * m * c)) * (2 * Real.pi * ℏ * c / e * (l : ℝ)) =
        (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| := by
    calc
      σ * (e * ℏ * n₀ / (2 * m * c)) * (2 * Real.pi * ℏ * c / e * (l : ℝ)) =
          (Real.pi * ℏ ^ 2 * n₀ / m) * (σ * (l : ℝ)) := by
        field_simp [hm.ne', he.ne', hc.ne']
      _ = (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| := by rw [hsign]
  linarith

/-- Saturation of the Eq. (41) lower bound on solutions of the general 2D
Sarma-Bogomol'nyi equations (Eqs. 33–34) at $\kappa = 1/\sqrt{2}$ (`sarma4.tex:325`). -/
theorem glFreeEnergy2DBS2_eq_quantized_bound_of_sb {σ : ℝ} (hσ : σ ^ 2 = 1) {l : ℤ}
    (hsign : σ * (l : ℝ) = |(l : ℝ)|)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hn₀ : 0 < n₀) (hs : 0 < s)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hFlux : (∫ p : ℝ × ℝ, magneticField2D Ax Ay p) = fluxQuantum ℏ c e * (l : ℝ))
    (hSB1 : ∀ p : ℝ × ℝ, SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p)
    (hSB2 : ∀ p : ℝ × ℝ, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ p) :
    (∫ p : ℝ × ℝ, glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ p) =
      (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| := by
  have hfun :
      glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ =
      fun p => (σ * (e * ℏ * n₀ / (2 * m * c))) * magneticField2D Ax Ay p := by
    funext p
    rw [glFreeEnergy2D_bogomolnyiSarma_critical hσ hℏ hm he hc hn₀ hs hκ Ax Ay Ψ p,
      (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ p).mp (hSB1 p), map_zero, mul_zero, zero_add]
    have h2 := (sarmaBogomolnyiEq2_iff σ ℏ m e c n₀ s Ax Ay Ψ p).mp (hSB2 p)
    have h2' : (m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
        σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p = 0 := by
      linarith
    rw [h2', zero_pow (by norm_num), mul_zero, zero_add]
  rw [hfun, integral_const_mul, hFlux, fluxQuantum_def]
  calc
    σ * (e * ℏ * n₀ / (2 * m * c)) * (2 * Real.pi * ℏ * c / e * (l : ℝ)) =
        (Real.pi * ℏ ^ 2 * n₀ / m) * (σ * (l : ℝ)) := by
      field_simp [hm.ne', he.ne', hc.ne']
    _ = (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| := by rw [hsign]

/-- Headline Section VI lower bound directly for the actual 2D Ginzburg-Landau free energy per
unit length (Eq. 1 in 2D, `sarma4.tex:297–326`): for any smooth planar configuration $(\Psi, A_x,
A_y)$ at $\kappa = 1/\sqrt{2}$ with quantized flux $\int_{\mathbb{R}^2} H\,dx\,dy = \Phi_0 l$ and
decaying boundary supercurrents, choosing $\sigma \in \{+1, -1\}$ with $\sigma l = |l|$ yields
$$\frac{\mathcal{F}}{L_z}
  = \int_{\mathbb{R}^2}\left\{\frac{1}{2m}(|\hat{\Pi}_x\Psi|^2 + |\hat{\Pi}_y\Psi|^2)
    + \frac{ms^2}{2n_0}(|\Psi|^2 - n_0)^2 + \frac{H^2}{8\pi}\right\}dx\,dy
  \ge \frac{\pi \hbar^2 n_0}{m} |l|.$$ -/
theorem glFreeEnergy2D_ge_quantized_bound {σ : ℝ} (hσ : σ ^ 2 = 1) {l : ℤ}
    (hsign : σ * (l : ℝ) = |(l : ℝ)|)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hn₀ : 0 < n₀) (hs : 0 < s)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hDiffAxY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : ∀ p : ℝ × ℝ, cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p)
    (hIntSq : Integrable (fun p : ℝ × ℝ =>
      (1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
        (n₀ / (2 * m * s ^ 2)) *
          ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
            σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2))
    (hIntH : Integrable (magneticField2D Ax Ay))
    (hIntCurlX : Integrable (partialX2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re)))
    (hIntCurlY : Integrable (partialY2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re)))
    (hBotX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).re)
        atTop (𝓝 0))
    (hBotY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).re)
        atTop (𝓝 0))
    (hFlux : (∫ p : ℝ × ℝ, magneticField2D Ax Ay p) = fluxQuantum ℏ c e * (l : ℝ)) :
    (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| ≤
      ∫ p : ℝ × ℝ, glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p := by
  have hIntBS2 : Integrable (glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ) := by
    have hfun :
        glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ =
        fun p =>
          ((1 / (2 * m)) * Complex.normSq (sarmaOp σ ℏ e c Ax Ay Ψ p) +
            (n₀ / (2 * m * s ^ 2)) *
              ((m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
                σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p) ^ 2) +
          (σ * (e * ℏ * n₀ / (2 * m * c))) * magneticField2D Ax Ay p := by
      funext p
      exact glFreeEnergy2D_bogomolnyiSarma_critical hσ hℏ hm he hc hn₀ hs hκ Ax Ay Ψ p
    rw [hfun]
    exact hIntSq.add (hIntH.const_mul _)
  rw [glFreeEnergy2D_eq_BS2 hσ ℏ m e c n₀ s Ax Ay Ψ hDiffAxY hDiffAyX hDiffΨX hDiffΨY
    hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY hSchwarz hIntBS2
    hIntCurlX hIntCurlY hBotX hTopX hBotY hTopY]
  exact glFreeEnergy2DBS2_ge_quantized_bound hσ hsign hℏ hm he hc hn₀ hs hκ Ax Ay Ψ
    hIntSq hIntH hFlux

/-- Headline Section VI saturation directly for the actual 2D Ginzburg-Landau free energy per
unit length (`sarma4.tex:325`): when a smooth planar configuration with quantized flux
$\int_{\mathbb{R}^2} H\,dx\,dy = \Phi_0 l$ and decaying boundary supercurrents satisfies both
general 2D SB equations (Eqs. 33–34) at $\kappa = 1/\sqrt{2}$, it attains the exact minimum
$\mathcal{F}/L_z = (\pi\hbar^2 n_0 / m)|l|$. -/
theorem glFreeEnergy2D_eq_quantized_bound_of_sb {σ : ℝ} (hσ : σ ^ 2 = 1) {l : ℤ}
    (hsign : σ * (l : ℝ) = |(l : ℝ)|)
    {ℏ m e c n₀ s : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (he : 0 < e) (hc : 0 < c) (hn₀ : 0 < n₀) (hs : 0 < s)
    (hκ : glParameter ℏ m e c n₀ s = bogomolnyiPoint)
    (Ax Ay : ℝ × ℝ → ℝ) (Ψ : ℝ × ℝ → ℂ)
    (hDiffAxY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ax (p.1, t)) p.2)
    (hDiffAyX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ay (t, p.2)) p.1)
    (hDiffΨX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (t, p.2)) p.1)
    (hDiffΨY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => Ψ (p.1, t)) p.2)
    (hDiffΨXY : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialY2D Ψ (t, p.2)) p.1)
    (hDiffΨYX : ∀ p : ℝ × ℝ, DifferentiableAt ℝ (fun t : ℝ => cPartialX2D Ψ (p.1, t)) p.2)
    (hDiffPixX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (t, p.2)) p.1)
    (hDiffPiyX : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (t, p.2)) p.1)
    (hDiffPixY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumX ℏ e c Ax Ψ (p.1, t)) p.2)
    (hDiffPiyY : ∀ p : ℝ × ℝ,
      DifferentiableAt ℝ (fun t : ℝ => kineticMomentumY ℏ e c Ay Ψ (p.1, t)) p.2)
    (hSchwarz : ∀ p : ℝ × ℝ, cPartialX2D (cPartialY2D Ψ) p = cPartialY2D (cPartialX2D Ψ) p)
    (hIntH : Integrable (magneticField2D Ax Ay))
    (hIntCurlX : Integrable (partialX2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumY ℏ e c Ay Ψ q).re)))
    (hIntCurlY : Integrable (partialY2D
      (fun q => (starRingEnd ℂ (Ψ q) * kineticMomentumX ℏ e c Ax Ψ q).re)))
    (hBotX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopX : ∀ y : ℝ,
      Tendsto (fun x : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumY ℏ e c Ay Ψ (x, y)).re)
        atTop (𝓝 0))
    (hBotY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).re)
        atBot (𝓝 0))
    (hTopY : ∀ x : ℝ,
      Tendsto (fun y : ℝ => (starRingEnd ℂ (Ψ (x, y)) * kineticMomentumX ℏ e c Ax Ψ (x, y)).re)
        atTop (𝓝 0))
    (hFlux : (∫ p : ℝ × ℝ, magneticField2D Ax Ay p) = fluxQuantum ℏ c e * (l : ℝ))
    (hSB1 : ∀ p : ℝ × ℝ, SarmaBogomolnyiEq1 σ ℏ e c Ax Ay Ψ p)
    (hSB2 : ∀ p : ℝ × ℝ, SarmaBogomolnyiEq2 σ ℏ m e c n₀ s Ax Ay Ψ p) :
    (∫ p : ℝ × ℝ, glFreeEnergyDensity2D ℏ m e c n₀ s Ax Ay Ψ p) =
      (Real.pi * ℏ ^ 2 * n₀ / m) * |(l : ℝ)| := by
  have hIntBS2 : Integrable (glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ) := by
    have hfun :
        glFreeEnergyDensity2DBogoSarma σ ℏ m e c n₀ s Ax Ay Ψ =
        fun p => (σ * (e * ℏ * n₀ / (2 * m * c))) * magneticField2D Ax Ay p := by
      funext p
      rw [glFreeEnergy2D_bogomolnyiSarma_critical hσ hℏ hm he hc hn₀ hs hκ Ax Ay Ψ p,
        (sarmaBogomolnyiEq1_iff σ ℏ e c Ax Ay Ψ p).mp (hSB1 p), map_zero, mul_zero, zero_add]
      have h2 := (sarmaBogomolnyiEq2_iff σ ℏ m e c n₀ s Ax Ay Ψ p).mp (hSB2 p)
      have h2' : (m * s ^ 2 / n₀) * (Complex.normSq (Ψ p) - n₀) +
          σ * (e * ℏ / (2 * m * c)) * magneticField2D Ax Ay p = 0 := by
        linarith
      rw [h2', zero_pow (by norm_num), mul_zero, zero_add]
    rw [hfun]
    exact hIntH.const_mul _
  rw [glFreeEnergy2D_eq_BS2 hσ ℏ m e c n₀ s Ax Ay Ψ hDiffAxY hDiffAyX hDiffΨX hDiffΨY
    hDiffΨXY hDiffΨYX hDiffPixX hDiffPiyX hDiffPixY hDiffPiyY hSchwarz hIntBS2
    hIntCurlX hIntCurlY hBotX hTopX hBotY hTopY]
  exact glFreeEnergy2DBS2_eq_quantized_bound_of_sb hσ hsign hℏ hm he hc hn₀ hs hκ Ax Ay Ψ
    hFlux hSB1 hSB2

end Papers.arxiv_2410_05179
