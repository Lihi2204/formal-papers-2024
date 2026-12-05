module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maxim Olshanii and Danshyl Boodhoo, "Can one hear the full nonlinearity of a PDE from its small
excitations?", arXiv:2407.05215v2 (SciPost Phys. Core 8, 055 (2025),
DOI: 10.21468/SciPostPhysCore.8.3.055), https://arxiv.org/abs/2407.05215v2. Original paper
copyright (c) 2024–2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2407_05215.Classification
public import Papers.arxiv_2407_05215.InverseLinearization
public import Papers.arxiv_2407_05215.PoschlTeller
public import Papers.arxiv_2407_05215.SingularAndGaussian

/-!
# Integration of Inverse Linearization Protocol with Concrete Worked Examples

This module connects the abstract inverse-linearization protocol (`InverseLinearization`) and the
three-case autonomous second-order ODE classification (`Classification`) directly to every concrete
worked example in `PoschlTeller` and `SingularAndGaussian`:

- Table row 1 (`n = 1` Pöschl–Teller / sine-Gordon)
- Table row 2 (`n = 2` Pöschl–Teller / `\phi^4` model)
- Table row 3 (`n = 3` Pöschl–Teller / non-elementary nonlinearity)
- Table row 4 (`n = 4` Pöschl–Teller / repaired cubic-tanh kink and nonlinearity)
- Table row 5 (attractive Dirac delta well / sawtooth-Gordon)
- Table row 6 (harmonic oscillator / Gauss error function)
- Section 5 Case 2 (`n = 2` Pöschl–Teller first excited state) and `E = 0` Liouville Goldstone mode

Each smooth worked example instantiates the abstract protocol theorems
`isStationaryBlankGordon_kinkProfile`, `hasDerivAt_reconstructedNonlinearity`, and
`isLinearizedEigenmode_reconstructedNonlinearity_iff`, witnessing joint satisfiability of their
hypotheses on the paper's intended physical models.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_05215.InverseLinearization`:

- `kinkProfile_sineGordon`, `reconstructedNonlinearity_sineGordon_eq`,
  `reconstructedNonlinearity_sineGordon_kink`, `sineGordon_protocol_main`
- `kinkProfile_phi4`, `reconstructedNonlinearity_phi4_eq`, `phi4_protocol_main`
- `kinkProfile_poschlTeller3`, `reconstructedNonlinearity_poschlTeller3_eq`,
  `poschlTeller3_protocol_main`
- `kinkProfile_poschlTeller4`, `reconstructedNonlinearity_poschlTeller4_eq`,
  `poschlTeller4_protocol_main`
- `kinkProfile_deltaWell`
- `kinkProfile_harmonic`, `reconstructedNonlinearity_harmonic_eq`, `harmonic_protocol_main`
- `poschlTeller2_excited_goldstone`, `liouville_goldstone`

## Source correspondence

Connects the abstract protocol of Sections `\label{sec:statement}`–`\label{sec:proof}` and the
classification/extensions of Section `\label{sec:extensions}` in `arXiv:2407.05215v2`
(`main_V02.tex`) to every row of Table `\label{tab:ground_state}` and the Section
`\label{sec:extensions}` Case 2 and Liouville examples. See `README.md` (`## Formalization Notes`)
for the documented formula and statement discrepancies.
-/

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2407_05215.InverseLinearization

public section

/-! ### Private Integrability and Regularity Helpers -/

private lemma integrable_of_hasDerivAt_pos {F f : ℝ → ℝ} {a b : ℝ}
    (hderiv : ∀ x, HasDerivAt F (f x) x) (hcont : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (hbot : Tendsto F atBot (𝓝 a)) (htop : Tendsto F atTop (𝓝 b)) :
    Integrable f := by
  refine integrable_of_intervalIntegral_norm_tendsto (b - a)
    (a := fun n : ℕ ↦ -(n : ℝ)) (b := fun n : ℕ ↦ (n : ℝ))
    (fun _ ↦ hcont.integrableOn_Ioc)
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    tendsto_natCast_atTop_atTop ?_
  have hlim : Tendsto (fun n : ℕ ↦ F (n : ℝ) - F (-(n : ℝ))) atTop (𝓝 (b - a)) :=
    (htop.comp tendsto_natCast_atTop_atTop).sub
      (hbot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  refine hlim.congr fun n ↦ ?_
  have hnorm : ∀ t, ‖f t‖ = f t := fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos t)]
  simp_rw [hnorm]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hderiv t) (hcont.intervalIntegrable _ _)).symm

private lemma integrable_sech : Integrable sech := by
  have hderiv : ∀ x, HasDerivAt (fun t ↦ (1 / 2 : ℝ) * sineGordonKink t) (sech x) x := fun x ↦ by
    have h := (hasDerivAt_sineGordonKink x).const_mul (1 / 2 : ℝ)
    convert h using 1
    ring
  have hcont : Continuous sech :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sech x).continuousAt
  have hbot : Tendsto (fun t ↦ (1 / 2 : ℝ) * sineGordonKink t) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ Real.arctan (Real.exp t)) atBot (𝓝 0) := by
      have h := (Real.continuous_arctan.tendsto 0).comp Real.tendsto_exp_atBot
      rw [Real.arctan_zero] at h
      exact h
    have h2 : (fun t ↦ (1 / 2 : ℝ) * sineGordonKink t) =
        fun t ↦ 2 * Real.arctan (Real.exp t) := by
      funext t
      rw [sineGordonKink_def]
      ring
    rw [h2]
    simpa using h1.const_mul (2 : ℝ)
  have htop : Tendsto (fun t ↦ (1 / 2 : ℝ) * sineGordonKink t) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun t ↦ Real.arctan (Real.exp t)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
    have h2 : (fun t ↦ (1 / 2 : ℝ) * sineGordonKink t) =
        fun t ↦ 2 * Real.arctan (Real.exp t) := by
      funext t
      rw [sineGordonKink_def]
      ring
    rw [h2]
    have hmul := h1.const_mul (2 : ℝ)
    rwa [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] at hmul
  exact integrable_of_hasDerivAt_pos hderiv hcont (fun x ↦ (sech_pos x).le) hbot htop

private lemma integrable_sech_pow {n : ℕ} (hn : 1 ≤ n) : Integrable (fun x ↦ sech x ^ n) := by
  have hle : ∀ x, sech x ≤ 1 := fun x ↦ by
    have hsq : sech x ^ 2 ≤ 1 := by linarith [sech_sq_add_tanh_sq x, sq_nonneg (Real.tanh x)]
    nlinarith [sech_pos x]
  have hcont : Continuous (fun x ↦ sech x ^ n) := by
    have h1 : Continuous sech :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_sech x).continuousAt
    exact h1.pow n
  refine integrable_sech.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (pow_pos (sech_pos x) n)]
  calc
    sech x ^ n ≤ sech x ^ 1 :=
      pow_le_pow_of_le_one (sech_pos x).le (hle x) hn
    _ = sech x := pow_one _

private lemma differentiable_sech_pow (n : ℕ) : Differentiable ℝ (fun x ↦ sech x ^ n) :=
  fun x ↦ (hasDerivAt_sech_pow n x).differentiableAt

private lemma differentiable_deriv_sech_pow (n : ℕ) :
    Differentiable ℝ (deriv (fun x ↦ sech x ^ n)) :=
  fun x ↦ (hasDerivAt_deriv_sech_pow n x).differentiableAt

private lemma isSchrodingerEigenstate_poschlTeller (n : ℕ) :
    IsSchrodingerEigenstate (poschlTellerPotential n) (-(n : ℝ) ^ 2) (fun x ↦ sech x ^ n) :=
  fun x ↦ schrodinger_poschlTeller_sech_pow n x

/-! ### Table Row 1 (`n = 1`): Sine-Gordon Protocol Specialization -/

/-- The integral kink profile `kinkProfile 2 0 sech` coincides with `sineGordonKink`. -/
theorem kinkProfile_sineGordon : kinkProfile 2 0 sech = sineGordonKink := by
  funext x
  rw [kinkProfile_def, ← sineGordonKink_eq_integral x]

/-- Along the sine-Gordon kink image, `reconstructedNonlinearity 2 0 sech` agrees with `Real.sin`.
-/
theorem reconstructedNonlinearity_sineGordon_kink (x : ℝ) :
    reconstructedNonlinearity 2 0 sech (sineGordonKink x) = Real.sin (sineGordonKink x) := by
  have hstat := isStationaryBlankGordon_kinkProfile (A := 2) (B := 0) (ψ := sech)
    (by norm_num) sech_pos (fun t ↦ (hasDerivAt_sech t).differentiableAt) integrable_sech x
  rw [kinkProfile_sineGordon] at hstat
  rw [← hstat, sineGordon_blankGordon x]

/-- On `(0, 2π)`, the reconstructed nonlinearity `reconstructedNonlinearity 2 0 sech` coincides
with `Real.sin`. -/
theorem reconstructedNonlinearity_sineGordon_eq :
    ∀ u ∈ Ioo (0 : ℝ) (2 * Real.pi), reconstructedNonlinearity 2 0 sech u = Real.sin u := by
  intro u hu
  have hhalf : u / 4 ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have htan_pos : 0 < Real.tan (u / 4) := Real.tan_pos_of_pos_of_lt_pi_div_two hhalf.1 hhalf.2
  set x : ℝ := Real.log (Real.tan (u / 4))
  have hx : sineGordonKink x = u := by
    rw [sineGordonKink_def, Real.exp_log htan_pos,
      Real.arctan_tan (by linarith [hhalf.1, Real.pi_pos]) hhalf.2]
    ring
  rw [← hx]
  exact reconstructedNonlinearity_sineGordon_kink x

/-- Full inverse-linearization protocol specialization for the `n = 1` Pöschl–Teller ground state
(sine-Gordon equation). -/
theorem sineGordon_protocol_main :
    IsStationaryBlankGordon (reconstructedNonlinearity 2 0 sech) (kinkProfile 2 0 sech) ∧
    (∀ x, HasDerivAt (reconstructedNonlinearity 2 0 sech)
      (poschlTellerPotential 1 x - (-1)) (kinkProfile 2 0 sech x)) ∧
    (∀ (E : ℝ) (δu : ℝ → ℝ),
      IsLinearizedEigenmode (reconstructedNonlinearity 2 0 sech)
        (kinkProfile 2 0 sech) (E - (-1)) δu ↔
      IsSchrodingerEigenstate (poschlTellerPotential 1) E δu) := by
  have h1 : Differentiable ℝ sech := fun x ↦ (hasDerivAt_sech x).differentiableAt
  have h2 : Differentiable ℝ (deriv sech) := by
    have hpow : (fun t ↦ sech t ^ 1) = sech := funext fun t ↦ pow_one (sech t)
    simpa [hpow] using differentiable_deriv_sech_pow 1
  have heig : IsSchrodingerEigenstate (poschlTellerPotential 1) (-1) sech := by
    intro x
    have h := schrodinger_poschlTeller_sech_pow 1 x
    have hpow : (fun t ↦ sech t ^ 1) = sech := funext fun t ↦ pow_one (sech t)
    simpa [hpow] using h
  refine ⟨isStationaryBlankGordon_kinkProfile 0 (by norm_num) sech_pos h1 integrable_sech,
    fun x ↦ hasDerivAt_reconstructedNonlinearity 0 (by norm_num) sech_pos h1 h2 integrable_sech
      heig x,
    fun E δu ↦ isLinearizedEigenmode_reconstructedNonlinearity_iff 0 (by norm_num) sech_pos h1 h2
      integrable_sech heig⟩

/-! ### Table Row 2 (`n = 2`): `\phi^4` Protocol Specialization -/

/-- The integral kink profile `kinkProfile 1 (-1) (fun x ↦ sech x ^ 2)` coincides with `phi4Kink`.
-/
theorem kinkProfile_phi4 : kinkProfile 1 (-1) (fun x ↦ sech x ^ 2) = phi4Kink := by
  funext x
  rw [kinkProfile_def, ← phi4Kink_eq_integral x]

/-- On `(-1, 1)`, `reconstructedNonlinearity 1 (-1) (fun x ↦ sech x ^ 2)` agrees with
`phi4Nonlinearity`. -/
theorem reconstructedNonlinearity_phi4_eq :
    ∀ u ∈ Ioo (-1 : ℝ) 1,
      reconstructedNonlinearity 1 (-1) (fun x ↦ sech x ^ 2) u = phi4Nonlinearity u := by
  intro u hu
  set x : ℝ := Real.artanh u
  have hx : phi4Kink x = u := by
    rw [phi4Kink_def, Real.tanh_artanh hu]
  have hstat := isStationaryBlankGordon_kinkProfile (A := 1) (B := -1) (ψ := fun t ↦ sech t ^ 2)
    one_ne_zero (fun t ↦ pow_pos (sech_pos t) 2) (differentiable_sech_pow 2)
    (integrable_sech_pow (by decide)) x
  rw [kinkProfile_phi4] at hstat
  rw [← hx, ← hstat, phi4_blankGordon x]

/-- Full inverse-linearization protocol specialization for the `n = 2` Pöschl–Teller ground state
(`\phi^4` model). -/
theorem phi4_protocol_main :
    IsStationaryBlankGordon (reconstructedNonlinearity 1 (-1) (fun x ↦ sech x ^ 2))
      (kinkProfile 1 (-1) (fun x ↦ sech x ^ 2)) ∧
    (∀ x, HasDerivAt (reconstructedNonlinearity 1 (-1) (fun x ↦ sech x ^ 2))
      (poschlTellerPotential 2 x - (-4)) (kinkProfile 1 (-1) (fun x ↦ sech x ^ 2) x)) ∧
    (∀ (E : ℝ) (δu : ℝ → ℝ),
      IsLinearizedEigenmode (reconstructedNonlinearity 1 (-1) (fun x ↦ sech x ^ 2))
        (kinkProfile 1 (-1) (fun x ↦ sech x ^ 2)) (E - (-4)) δu ↔
      IsSchrodingerEigenstate (poschlTellerPotential 2) E δu) := by
  have hpos : ∀ x, 0 < sech x ^ 2 := fun x ↦ pow_pos (sech_pos x) 2
  have h1 := differentiable_sech_pow 2
  have h2 := differentiable_deriv_sech_pow 2
  have hint := integrable_sech_pow (n := 2) (by decide)
  have heig : IsSchrodingerEigenstate (poschlTellerPotential 2) (-4) (fun x ↦ sech x ^ 2) := by
    have h := isSchrodingerEigenstate_poschlTeller 2
    rw [show -((2 : ℕ) : ℝ) ^ 2 = -4 by norm_num, show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    exact h
  refine ⟨isStationaryBlankGordon_kinkProfile (-1) one_ne_zero hpos h1 hint,
    fun x ↦ hasDerivAt_reconstructedNonlinearity (-1) one_ne_zero hpos h1 h2 hint heig x,
    fun E δu ↦ isLinearizedEigenmode_reconstructedNonlinearity_iff (-1) one_ne_zero hpos h1 h2
      hint heig⟩

/-! ### Table Row 3 (`n = 3`): Pöschl–Teller `n = 3` Protocol Specialization -/

/-- The integral kink profile `kinkProfile 1 0 (fun x ↦ sech x ^ 3)` coincides with
`poschlTeller3Kink`. -/
theorem kinkProfile_poschlTeller3 :
    kinkProfile 1 0 (fun x ↦ sech x ^ 3) = poschlTeller3Kink := by
  funext x
  rw [kinkProfile_def, ← poschlTeller3Kink_eq_integral x]

/-- Globally on `ℝ`, `reconstructedNonlinearity 1 0 (fun x ↦ sech x ^ 3)` equals
`poschlTeller3Nonlinearity`. -/
theorem reconstructedNonlinearity_poschlTeller3_eq :
    reconstructedNonlinearity 1 0 (fun x ↦ sech x ^ 3) = poschlTeller3Nonlinearity := by
  funext u
  rw [reconstructedNonlinearity_def, fAux_def, kinkInv_def, kinkProfile_poschlTeller3,
    poschlTeller3Nonlinearity_def, (hasDerivAt_sech_pow 3 _).deriv]
  push_cast
  ring

/-- Full inverse-linearization protocol specialization for the `n = 3` Pöschl–Teller ground state.
-/
theorem poschlTeller3_protocol_main :
    IsStationaryBlankGordon (reconstructedNonlinearity 1 0 (fun x ↦ sech x ^ 3))
      (kinkProfile 1 0 (fun x ↦ sech x ^ 3)) ∧
    (∀ x, HasDerivAt (reconstructedNonlinearity 1 0 (fun x ↦ sech x ^ 3))
      (poschlTellerPotential 3 x - (-9)) (kinkProfile 1 0 (fun x ↦ sech x ^ 3) x)) ∧
    (∀ (E : ℝ) (δu : ℝ → ℝ),
      IsLinearizedEigenmode (reconstructedNonlinearity 1 0 (fun x ↦ sech x ^ 3))
        (kinkProfile 1 0 (fun x ↦ sech x ^ 3)) (E - (-9)) δu ↔
      IsSchrodingerEigenstate (poschlTellerPotential 3) E δu) := by
  have hpos : ∀ x, 0 < sech x ^ 3 := fun x ↦ pow_pos (sech_pos x) 3
  have h1 := differentiable_sech_pow 3
  have h2 := differentiable_deriv_sech_pow 3
  have hint := integrable_sech_pow (n := 3) (by decide)
  have heig : IsSchrodingerEigenstate (poschlTellerPotential 3) (-9) (fun x ↦ sech x ^ 3) := by
    have h := isSchrodingerEigenstate_poschlTeller 3
    rw [show -((3 : ℕ) : ℝ) ^ 2 = -9 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
    exact h
  refine ⟨isStationaryBlankGordon_kinkProfile 0 one_ne_zero hpos h1 hint,
    fun x ↦ hasDerivAt_reconstructedNonlinearity 0 one_ne_zero hpos h1 h2 hint heig x,
    fun E δu ↦ isLinearizedEigenmode_reconstructedNonlinearity_iff 0 one_ne_zero hpos h1 h2
      hint heig⟩

/-! ### Table Row 4 (`n = 4`): Repaired Pöschl–Teller `n = 4` Protocol Specialization -/

/-- The integral kink profile `kinkProfile (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4)` coincides with
the repaired `poschlTeller4Kink`. -/
theorem kinkProfile_poschlTeller4 :
    kinkProfile (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4) = poschlTeller4Kink := by
  funext x
  rw [kinkProfile_def, ← poschlTeller4Kink_eq_integral x]

/-- Along the `n = 4` kink image, `reconstructedNonlinearity (3 / 2) (-(2 / 3)) (sech · ^ 4)`
equals the repaired `poschlTeller4Nonlinearity`. -/
theorem reconstructedNonlinearity_poschlTeller4_eq (x : ℝ) :
    reconstructedNonlinearity (3 / 2) (-(2 / 3)) (fun t ↦ sech t ^ 4) (poschlTeller4Kink x) =
      poschlTeller4Nonlinearity (poschlTeller4Kink x) := by
  have hstat := isStationaryBlankGordon_kinkProfile (A := 3 / 2) (B := -(2 / 3))
    (ψ := fun t ↦ sech t ^ 4) (by norm_num) (fun t ↦ pow_pos (sech_pos t) 4)
    (differentiable_sech_pow 4) (integrable_sech_pow (by decide)) x
  rw [kinkProfile_poschlTeller4] at hstat
  rw [← hstat, poschlTeller4_blankGordon x]

/-- Full inverse-linearization protocol specialization for the `n = 4` Pöschl–Teller ground state.
-/
theorem poschlTeller4_protocol_main :
    IsStationaryBlankGordon
      (reconstructedNonlinearity (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4))
      (kinkProfile (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4)) ∧
    (∀ x, HasDerivAt
      (reconstructedNonlinearity (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4))
      (poschlTellerPotential 4 x - (-16))
      (kinkProfile (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4) x)) ∧
    (∀ (E : ℝ) (δu : ℝ → ℝ),
      IsLinearizedEigenmode
        (reconstructedNonlinearity (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4))
        (kinkProfile (3 / 2) (-(2 / 3)) (fun x ↦ sech x ^ 4)) (E - (-16)) δu ↔
      IsSchrodingerEigenstate (poschlTellerPotential 4) E δu) := by
  have hpos : ∀ x, 0 < sech x ^ 4 := fun x ↦ pow_pos (sech_pos x) 4
  have h1 := differentiable_sech_pow 4
  have h2 := differentiable_deriv_sech_pow 4
  have hint := integrable_sech_pow (n := 4) (by decide)
  have heig : IsSchrodingerEigenstate (poschlTellerPotential 4) (-16) (fun x ↦ sech x ^ 4) := by
    have h := isSchrodingerEigenstate_poschlTeller 4
    rw [show -((4 : ℕ) : ℝ) ^ 2 = -16 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num] at h
    exact h
  refine ⟨isStationaryBlankGordon_kinkProfile (-(2 / 3)) (by norm_num) hpos h1 hint,
    fun x ↦ hasDerivAt_reconstructedNonlinearity (-(2 / 3)) (by norm_num) hpos h1 h2 hint heig x,
    fun E δu ↦ isLinearizedEigenmode_reconstructedNonlinearity_iff (-(2 / 3)) (by norm_num) hpos
      h1 h2 hint heig⟩

/-! ### Table Row 5: Dirac Delta Well / Sawtooth-Gordon -/

/-- The integral kink profile `kinkProfile (1 / 2) (-2) deltaWellGroundState` coincides with
`sawtoothKink`. -/
theorem kinkProfile_deltaWell :
    kinkProfile (1 / 2) (-2) deltaWellGroundState = sawtoothKink := by
  funext x
  rw [kinkProfile_def, deltaWell_kink_eq_sawtoothKink x]

/-! ### Table Row 6: Harmonic Oscillator Protocol Specialization -/

/-- The integral kink profile `kinkProfile (2 / √π) (-(√π / 2)) harmonicGroundState` coincides
with `TauCeti.Real.erf`. -/
theorem kinkProfile_harmonic :
    kinkProfile (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState = TauCeti.Real.erf := by
  funext x
  rw [kinkProfile_def, harmonic_kink_eq_erf x]

private lemma integrable_harmonicGroundState : Integrable harmonicGroundState := by
  have heq : harmonicGroundState = fun t ↦ Real.exp (-(1 : ℝ) * t ^ 2) := by
    funext t
    rw [harmonicGroundState_def]
    ring_nf
  rw [heq]
  exact integrable_exp_neg_mul_sq one_pos

/-- On `(-1, 1)`, the reconstructed nonlinearity for the harmonic oscillator ground state agrees
with `harmonicNonlinearity`. -/
theorem reconstructedNonlinearity_harmonic_eq :
    ∀ u ∈ Ioo (-1 : ℝ) 1,
      reconstructedNonlinearity (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState u =
        harmonicNonlinearity u := by
  intro u hu
  have hA : (2 / √Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : Differentiable ℝ harmonicGroundState :=
    fun t ↦ (hasDerivAt_harmonicGroundState t).differentiableAt
  set x : ℝ := Real.erfInv u
  have hx : TauCeti.Real.erf x = u := Real.erf_erfInv hu
  have hstat := isStationaryBlankGordon_kinkProfile (-(√Real.pi / 2)) hA
    harmonicGroundState_pos h1 integrable_harmonicGroundState x
  rw [kinkProfile_harmonic] at hstat
  rw [← hx, ← hstat, harmonic_blankGordon x]

/-- Full inverse-linearization protocol specialization for the harmonic oscillator ground state
(`V(x) = 4 x²`, `E₀ = 2`). -/
theorem harmonic_protocol_main :
    IsStationaryBlankGordon
      (reconstructedNonlinearity (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState)
      (kinkProfile (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState) ∧
    (∀ x, HasDerivAt
      (reconstructedNonlinearity (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState)
      (4 * x ^ 2 - 2)
      (kinkProfile (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState x)) ∧
    (∀ (E : ℝ) (δu : ℝ → ℝ),
      IsLinearizedEigenmode
        (reconstructedNonlinearity (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState)
        (kinkProfile (2 / √Real.pi) (-(√Real.pi / 2)) harmonicGroundState) (E - 2) δu ↔
      IsSchrodingerEigenstate (fun x ↦ 4 * x ^ 2) E δu) := by
  have hA : (2 / √Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : Differentiable ℝ harmonicGroundState :=
    fun t ↦ (hasDerivAt_harmonicGroundState t).differentiableAt
  have h2 : Differentiable ℝ (deriv harmonicGroundState) :=
    fun t ↦ (hasDerivAt_deriv_harmonicGroundState t).differentiableAt
  have heig : IsSchrodingerEigenstate (fun x ↦ 4 * x ^ 2) 2 harmonicGroundState :=
    fun x ↦ schrodinger_harmonicOscillator x
  have hint := integrable_harmonicGroundState
  refine ⟨isStationaryBlankGordon_kinkProfile (-(√Real.pi / 2)) hA harmonicGroundState_pos h1 hint,
    fun x ↦ hasDerivAt_reconstructedNonlinearity (-(√Real.pi / 2)) hA harmonicGroundState_pos h1 h2
      hint heig x,
    fun E δu ↦ isLinearizedEigenmode_reconstructedNonlinearity_iff (-(√Real.pi / 2)) hA
      harmonicGroundState_pos h1 h2 hint heig⟩

/-! ### Section 5: Case 2 Excited-State and `E = 0` Liouville Goldstone Connections -/

/-- Case 2 Goldstone connection: the first excited state `poschlTeller2ExcitedState` (`E₁ = -1`) of
the `n = 2` Pöschl–Teller potential is a Schrödinger eigenstate, its antiderivative
`poschlTeller2ExcitedKink` solves the stationary blank-Gordon ODE for `poschlTeller2ExcitedF`, and
`poschlTeller2ExcitedState` is the zero-frequency translational Goldstone mode around that kink. -/
theorem poschlTeller2_excited_goldstone :
    IsSchrodingerEigenstate poschlTeller2Potential (-1) poschlTeller2ExcitedState ∧
    IsStationaryBlankGordon poschlTeller2ExcitedF poschlTeller2ExcitedKink ∧
    IsLinearizedEigenmode poschlTeller2ExcitedF poschlTeller2ExcitedKink 0
      poschlTeller2ExcitedState := by
  obtain ⟨hF_smooth, hschrod, hderiv_kink, hode, _, _, _, _, _⟩ := poschlTeller2_excited_case2
  have hstat : IsStationaryBlankGordon poschlTeller2ExcitedF poschlTeller2ExcitedKink := hode
  have hkink_diff : Differentiable ℝ poschlTeller2ExcitedKink := fun x ↦ by
    have hfun : poschlTeller2ExcitedKink = sech :=
      funext fun t ↦ (poschlTeller2ExcitedKink_apply t).trans (sech_def t).symm
    rw [hfun]
    exact (hasDerivAt_sech x).differentiableAt
  have hF_diff : ∀ x, DifferentiableAt ℝ poschlTeller2ExcitedF (poschlTeller2ExcitedKink x) :=
    fun x ↦ (hF_smooth.differentiable one_ne_zero).differentiableAt
  have hgold := isLinearizedEigenmode_deriv_of_stationary hstat hkink_diff hF_diff
  have hstate_eq : deriv poschlTeller2ExcitedKink = poschlTeller2ExcitedState :=
    funext hderiv_kink
  rw [hstate_eq] at hgold
  exact ⟨hschrod, hstat, hgold⟩

/-- Zero-energy Liouville Goldstone connection: `deriv liouvilleKink` is a zero-energy Schrödinger
eigenstate of the `n = 1` Pöschl–Teller potential, `liouvilleKink` solves the stationary Liouville
blank-Gordon ODE, and `deriv liouvilleKink` is the zero-frequency translational Goldstone mode
around `liouvilleKink`. -/
theorem liouville_goldstone :
    IsSchrodingerEigenstate (poschlTellerPotential 1) 0 (deriv liouvilleKink) ∧
    IsStationaryBlankGordon liouvilleNonlinearity liouvilleKink ∧
    IsLinearizedEigenmode liouvilleNonlinearity liouvilleKink 0 (deriv liouvilleKink) := by
  have heig : IsSchrodingerEigenstate (poschlTellerPotential 1) 0 (deriv liouvilleKink) :=
    liouville_schrodinger_zero_energy.2.2
  have hstat : IsStationaryBlankGordon liouvilleNonlinearity liouvilleKink := liouville_blankGordon
  have hkink_diff : Differentiable ℝ liouvilleKink :=
    fun x ↦ (hasDerivAt_liouvilleKink x).differentiableAt
  have hF_diff : ∀ x, DifferentiableAt ℝ liouvilleNonlinearity (liouvilleKink x) := fun x ↦ by
    have hfun : liouvilleNonlinearity = fun u ↦ -2 * Real.exp u :=
      funext liouvilleNonlinearity_def
    rw [hfun]
    exact ((Real.hasDerivAt_exp (liouvilleKink x)).const_mul (-2)).differentiableAt
  exact ⟨heig, hstat, isLinearizedEigenmode_deriv_of_stationary hstat hkink_diff hF_diff⟩

end

end Papers.arxiv_2407_05215.InverseLinearization
