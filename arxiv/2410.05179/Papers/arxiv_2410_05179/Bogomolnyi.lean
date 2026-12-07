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

public import Papers.arxiv_2410_05179.Abrikosov
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bogomol'nyi Completing-the-Square Method and Cylindrical Sarma-Bogomol'nyi Equations

Formalizes Section IV ("Bogomol'nyi method: completing the square", `sarma4.tex:171–224`) of Kyler
and Kolomeisky, *Sarma-Bogomol'nyi equations in superconductivity* (`arXiv:2410.05179v2`):

* Eq. (20) (`\label{dimensionless_fenergy_per_unit_length}`, `sarma4.tex:175–178`): the
  dimensionless free energy per unit length `dimensionlessFreeEnergyDensity` and
  `dimensionlessFreeEnergy`, together with its derivation from the 3D Madelung free energy density
  (Eq. 5) evaluated on the Abrikosov vortex ansatz (`glMadelungDensity3D_abrikosov_eq`).
* Eq. (21) (`\label{dimensionless_fenergy_per_unit_length_Bogo1}`, `sarma4.tex:183–186`):
  completing the square pointwise in the integrand for both sign choices ($\pm$)
  (`bogomolnyiSquareIdentity_pointwise`).
* Eq. (22) (`\label{by_parts}`, `sarma4.tex:189–191`): integration by parts using the Abrikosov
  vortex boundary conditions $R(0) = 0, R(\infty) = 1, F(0) = 1, F(\infty) = 0$:
  $$\int_0^\infty F'(\rho)(R(\rho)^2 - 1)\,d\rho =
    1 - 2\int_0^\infty R'(\rho)R(\rho)F(\rho)\,d\rho$$
  (`bogomolnyi_by_parts`).
* Eq. (23) (`\label{dimensionless_fenergy_per_unit_length_Bogo2}`, `sarma4.tex:194–198`):
  general Bogomol'nyi free-energy decomposition for arbitrary $\kappa$ and both signs ($\pm$)
  (`dimensionlessFreeEnergy_bogomolnyi_general`).
* Eq. (24) (`\label{dimensionless_fenergy_per_unit_length_Bogo3}`, `sarma4.tex:201–204`):
  Bogomol'nyi lower bound $f \ge |l|$ at the Bogomol'nyi point $\kappa = 1/\sqrt{2}$ with equality
  saturated by the first-order cylindrical Sarma-Bogomol'nyi equations
  (`dimensionlessFreeEnergy_bogomolnyi_critical`, `dimensionlessFreeEnergy_ge_abs_l`,
  `dimensionlessFreeEnergy_eq_abs_l_of_sb`).
* Eqs. (25)–(26) (`\label{B1}`, `sarma4.tex:207–213`): the first-order cylindrical
  Sarma-Bogomol'nyi ODEs `CylSarmaBogomolnyiEq1` and `CylSarmaBogomolnyiEq2`.
* Recovery of the second-order Abrikosov equations (Eqs. 18–19) at $\kappa = 1/\sqrt{2}$ by
  differentiating Eqs. (25)–(26) (`abrikosovEq1_of_cylSB`, `abrikosovEq2_of_cylSB`,
  `sarma4.tex:214`).
* Monotonicity consequence (`sarma4.tex:216`): any solution $(R, F)$ of Eqs. (25)–(26) with
  $0 < R(\rho) < 1$ and $F(\rho) > 0$ on $(0, \infty)$ has $R$ strictly increasing and $F$ strictly
  decreasing (`cylSB_R_strictMonoOn`, `cylSB_F_strictAntiOn`).
* Eq. (27) (`\label{vicinity}`, `sarma4.tex:218–223`): near-critical free energy per unit length
  for a critical SB profile evaluated at $\kappa$ near $1/\sqrt{2}$
  (`dimensionlessFreeEnergy_near_critical_exact`,
  `hasDerivAt_dimensionlessFreeEnergy_bogomolnyiPoint`, `cylSB_integral_pos`).

## Main declarations

* `Papers.arxiv_2410_05179.dimensionlessFreeEnergyDensity`
* `Papers.arxiv_2410_05179.dimensionlessFreeEnergy`
* `Papers.arxiv_2410_05179.glMadelungDensity3D_abrikosov_eq`
* `Papers.arxiv_2410_05179.bogomolnyiSquareIdentity_pointwise`
* `Papers.arxiv_2410_05179.bogomolnyi_by_parts`
* `Papers.arxiv_2410_05179.dimensionlessFreeEnergy_bogomolnyi_general`
* `Papers.arxiv_2410_05179.dimensionlessFreeEnergy_bogomolnyi_critical`
* `Papers.arxiv_2410_05179.CylSarmaBogomolnyiEq1`
* `Papers.arxiv_2410_05179.CylSarmaBogomolnyiEq2`
* `Papers.arxiv_2410_05179.dimensionlessFreeEnergy_ge_abs_l`
* `Papers.arxiv_2410_05179.dimensionlessFreeEnergy_eq_abs_l_of_sb`
* `Papers.arxiv_2410_05179.abrikosovEq1_of_cylSB`
* `Papers.arxiv_2410_05179.abrikosovEq2_of_cylSB`
* `Papers.arxiv_2410_05179.cylSB_R_strictMonoOn`
* `Papers.arxiv_2410_05179.cylSB_F_strictAntiOn`
* `Papers.arxiv_2410_05179.dimensionlessFreeEnergy_near_critical_exact`
* `Papers.arxiv_2410_05179.hasDerivAt_dimensionlessFreeEnergy_bogomolnyiPoint`
* `Papers.arxiv_2410_05179.cylSB_integral_pos`
-/

public section

namespace Papers.arxiv_2410_05179

open MeasureTheory Real Filter
open scoped Topology

/-! ### Dimensionless Free Energy per Unit Length (Eq. 20) -/

/-- Radial integrand $\rho \left\{(R')^2 + l^2(RF/\rho)^2 + \frac{1}{2}(R^2-1)^2 +
\kappa^2 l^2 (F'/\rho)^2\right\}$ of the dimensionless free energy per unit length, Eq. (20)
(`\label{dimensionless_fenergy_per_unit_length}`, `sarma4.tex:175–178`). -/
noncomputable def dimensionlessFreeEnergyDensity (κ : ℝ) (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ρ * ((deriv R ρ) ^ 2 + (l : ℝ) ^ 2 * (R ρ * F ρ / ρ) ^ 2 +
    (1 / 2) * ((R ρ) ^ 2 - 1) ^ 2 + κ ^ 2 * (l : ℝ) ^ 2 * (deriv F ρ / ρ) ^ 2)

theorem dimensionlessFreeEnergyDensity_def (κ : ℝ) (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) :
    dimensionlessFreeEnergyDensity κ l R F ρ =
      ρ * ((deriv R ρ) ^ 2 + (l : ℝ) ^ 2 * (R ρ * F ρ / ρ) ^ 2 +
        (1 / 2) * ((R ρ) ^ 2 - 1) ^ 2 + κ ^ 2 * (l : ℝ) ^ 2 * (deriv F ρ / ρ) ^ 2) := by
  rfl

/-- Dimensionless free energy per unit length $f = \frac{m}{\pi\hbar^2 n_0}\frac{\mathcal{F}}{L_z}$,
Eq. (20) (`\label{dimensionless_fenergy_per_unit_length}`, `sarma4.tex:175–178`). -/
noncomputable def dimensionlessFreeEnergy (κ : ℝ) (l : ℤ) (R F : ℝ → ℝ) : ℝ :=
  ∫ ρ in Set.Ioi (0 : ℝ), dimensionlessFreeEnergyDensity κ l R F ρ

theorem dimensionlessFreeEnergy_def (κ : ℝ) (l : ℤ) (R F : ℝ → ℝ) :
    dimensionlessFreeEnergy κ l R F =
      ∫ ρ in Set.Ioi (0 : ℝ), dimensionlessFreeEnergyDensity κ l R F ρ := by
  rfl

/-- Pointwise evaluation of the 3D Madelung free energy density (Eq. 5) on the Abrikosov vortex
ansatz (Eqs. 14–16) in coherence-length units $u = \rho / \xi$, showing that
$\frac{m}{\pi\hbar^2 n_0} \cdot 2\pi\rho\, \mathcal{F}_{\mathrm{Madelung}}(\mathbf{r})\, \xi =
\text{dimensionlessFreeEnergyDensity}(\kappa, l, R, F, u)$ (`sarma4.tex:173–178`). -/
theorem glMadelungDensity3D_abrikosov_eq {ℏ m e c n₀ s : ℝ}
    (hℏ : ℏ ≠ 0) (hm : 0 < m) (he : e ≠ 0) (hc : c ≠ 0) (hn₀ : 0 < n₀) (hs : s ≠ 0)
    (l : ℤ) (R F : ℝ → ℝ) (φ : (Fin 3 → ℝ) → ℝ) {r : Fin 3 → ℝ}
    (hρ : 0 < cylRadius r)
    (hR_nhds : ∀ᶠ x in 𝓝 r, 0 ≤ R (cylRadius x / coherenceLength ℏ m s))
    (hR : DifferentiableAt ℝ R (cylRadius r / coherenceLength ℏ m s))
    (hF : DifferentiableAt ℝ F (cylRadius r / coherenceLength ℏ m s))
    (hGradφ : ∀ i : Fin 3, partialDeriv3D i φ r = cylUnitPhi r i / cylRadius r)
    (hDiffφ : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun t : ℝ => φ (Function.update r i t)) (r i)) :
    (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * cylRadius r * coherenceLength ℏ m s) *
        glMadelungDensity3D ℏ m e c n₀ s
          (abrikosovDensity n₀ (fun ρ => R (ρ / coherenceLength ℏ m s)))
          (fun x => (l : ℝ) * φ x)
          (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / coherenceLength ℏ m s))) r =
      dimensionlessFreeEnergyDensity (glParameter ℏ m e c n₀ s) l R F
        (cylRadius r / coherenceLength ℏ m s) := by
  set ξ : ℝ := coherenceLength ℏ m s
  set u : ℝ := cylRadius r / ξ
  have hξ_pos : 0 < ξ := coherenceLength_pos hℏ hm.ne' hs
  have hξ_ne : ξ ≠ 0 := hξ_pos.ne'
  have hρ_ne : cylRadius r ≠ 0 := hρ.ne'
  have hu_pos : 0 < u := div_pos hρ hξ_pos
  have hu_ne : u ≠ 0 := hu_pos.ne'
  let g : ℝ → ℝ := fun ρ => Real.sqrt n₀ * R (ρ / ξ)
  have hg_diff : DifferentiableAt ℝ g (cylRadius r) :=
    (hR.comp (cylRadius r) (differentiableAt_id.div_const ξ)).const_mul (Real.sqrt n₀)
  have hdg : deriv g (cylRadius r) = (Real.sqrt n₀ / ξ) * deriv R u := by
    have hdiv : HasDerivAt (fun ρ : ℝ => ρ / ξ) (1 / ξ) (cylRadius r) :=
      (hasDerivAt_id (cylRadius r)).div_const ξ
    have hd : deriv g (cylRadius r) = Real.sqrt n₀ * (deriv R u * (1 / ξ)) :=
      ((hR.hasDerivAt.comp (cylRadius r) hdiv).const_mul (Real.sqrt n₀)).deriv
    rw [hd]
    ring
  have hgrad_sq :
      dotSq3D (grad3D (fun x =>
        Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) x)) r) =
        (n₀ / ξ ^ 2) * (deriv R u) ^ 2 := by
    have hsqrt_ev : ∀ᶠ x in 𝓝 r,
        Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) x) = g (cylRadius x) := by
      filter_upwards [hR_nhds] with x hx
      rw [abrikosovDensity_apply, Real.sqrt_mul hn₀.le, Real.sqrt_sq hx]
    have hpd : ∀ i : Fin 3,
        partialDeriv3D i (fun x => Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) x)) r =
          partialDeriv3D i (fun x => g (cylRadius x)) r := by
      intro i
      have hcont : Continuous (fun t : ℝ => Function.update r i t) := by
        refine continuous_pi (fun j => ?_)
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hj]; exact continuous_const
      have hAt := hcont.continuousAt (x := r i)
      have hslice : ∀ᶠ t in 𝓝 (r i),
          Real.sqrt (abrikosovDensity n₀ (fun ρ => R (ρ / ξ)) (Function.update r i t)) =
            g (cylRadius (Function.update r i t)) :=
        hAt.tendsto.eventually (by rw [Function.update_eq_self]; exact hsqrt_ev)
      rw [partialDeriv3D_def, partialDeriv3D_def]
      exact Filter.EventuallyEq.deriv_eq hslice
    rw [dotSq3D_def, Fin.sum_univ_three]
    simp only [grad3D_apply, hpd, partialDeriv3D_radial_zero g hρ hg_diff,
      partialDeriv3D_radial_one g hρ hg_diff, partialDeriv3D_radial_two g r, hdg]
    have hsq := cylRadius_sq r
    have hsn : (Real.sqrt n₀) ^ 2 = n₀ := Real.sq_sqrt hn₀.le
    calc
      ((Real.sqrt n₀ / ξ) * deriv R u * (r 0 / cylRadius r)) ^ 2 +
          ((Real.sqrt n₀ / ξ) * deriv R u * (r 1 / cylRadius r)) ^ 2 + 0 ^ 2 =
        ((Real.sqrt n₀) ^ 2 / ξ ^ 2) * (deriv R u) ^ 2 *
          (((r 0) ^ 2 + (r 1) ^ 2) / (cylRadius r) ^ 2) := by ring
      _ = (n₀ / ξ ^ 2) * (deriv R u) ^ 2 := by
        rw [hsn, ← hsq, div_self (pow_ne_zero 2 hρ_ne), mul_one]
  have hv_sq :
      dotSq3D (flowVelocity3D ℏ m e c (fun x => (l : ℝ) * φ x)
        (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))) r) =
      (ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2 := by
    have hv := abrikosovFlowVelocity_eq (m := m) hℏ he hc l (fun ρ => F (ρ / ξ)) φ r hGradφ hDiffφ
    rw [dotSq3D_def]
    have hsum :
        (∑ i : Fin 3, (flowVelocity3D ℏ m e c (fun x => (l : ℝ) * φ x)
          (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))) r i) ^ 2) =
        ((ℏ * (l : ℝ) / m) * (F u / cylRadius r)) ^ 2 * dotSq3D (cylUnitPhi r) := by
      rw [dotSq3D_def, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hv i]
      ring
    rw [hsum, dotSq3D_cylUnitPhi hρ, mul_one]
    have hρu : cylRadius r = u * ξ := by simp only [u]; field_simp [hξ_ne]
    rw [hρu]
    ring
  have hH_sq :
      dotSq3D (magneticField3D
        (abrikosovVectorPotential ℏ c e l (fun ρ => F (ρ / ξ))) r) =
      (ℏ * c * (l : ℝ) / (e * ξ ^ 2)) ^ 2 * (deriv F u / u) ^ 2 := by
    have hFξ : DifferentiableAt ℝ (fun ρ => F (ρ / ξ)) (cylRadius r) :=
      hF.comp (cylRadius r) (differentiableAt_id.div_const ξ)
    have hH := abrikosov_magneticField_eq ℏ c e l (fun ρ => F (ρ / ξ)) hρ hFξ
    rw [dotSq3D_def, Fin.sum_univ_three]
    rw [hH 0, hH 1, hH 2]
    simp only [cylUnitZ_zero, cylUnitZ_one, cylUnitZ_two, mul_zero, mul_one,
      abrikosovMagneticFieldProfile_def]
    have hdF : deriv (fun ρ => F (ρ / ξ)) (cylRadius r) = deriv F u / ξ := by
      have hdiv : HasDerivAt (fun ρ : ℝ => ρ / ξ) (1 / ξ) (cylRadius r) :=
        (hasDerivAt_id (cylRadius r)).div_const ξ
      have hd : deriv (fun ρ => F (ρ / ξ)) (cylRadius r) = deriv F u * (1 / ξ) :=
        (hF.hasDerivAt.comp (cylRadius r) hdiv).deriv
      rw [hd]
      ring
    rw [hdF]
    have hρu : cylRadius r = u * ξ := by simp only [u]; field_simp [hξ_ne]
    rw [hρu]
    field_simp [hξ_ne, hu_ne, he]
    ring
  rw [glMadelungDensity3D_def, hgrad_sq, hv_sq, hH_sq, abrikosovDensity_apply,
    dimensionlessFreeEnergyDensity_def]
  have hρu : cylRadius r = u * ξ := by simp only [u]; field_simp [hξ_ne]
  have hξsq : ξ ^ 2 = ℏ ^ 2 / (2 * m ^ 2 * s ^ 2) :=
    (coherenceLength_sq ℏ m s).trans (coherenceLengthSq_def ℏ m s)
  have hκsq : glParameter ℏ m e c n₀ s ^ 2 =
      (m ^ 3 * s ^ 2 * c ^ 2) / (2 * Real.pi * n₀ * e ^ 2 * ℏ ^ 2) :=
    glParameter_sq hℏ hm he hn₀ hs
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [hρu, mul_div_cancel_right₀ u hξ_ne]
  have h1 :
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          ((ℏ ^ 2 / (2 * m)) * (n₀ / ξ ^ 2 * (deriv R u) ^ 2)) =
        u * (deriv R u) ^ 2 := by
    field_simp [hℏ, hm.ne', hn₀.ne', hξ_ne, hpi]
  have h2 :
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          (m * (n₀ * (R u) ^ 2) * ((ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2) / 2) =
        u * ((l : ℝ) ^ 2 * (R u * F u / u) ^ 2) := by
    field_simp [hℏ, hm.ne', hn₀.ne', hξ_ne, hu_ne, hpi]
  have h3 :
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          ((m * s ^ 2 / (2 * n₀)) * (n₀ * (R u) ^ 2 - n₀) ^ 2) =
        u * ((1 / 2) * ((R u) ^ 2 - 1) ^ 2) := by
    have hms : m ^ 2 * s ^ 2 * ξ ^ 2 = ℏ ^ 2 / 2 := by
      rw [hξsq]
      field_simp [hm.ne', hs]
    calc
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          ((m * s ^ 2 / (2 * n₀)) * (n₀ * (R u) ^ 2 - n₀) ^ 2) =
        (u / ℏ ^ 2) * (m ^ 2 * s ^ 2 * ξ ^ 2) * ((R u) ^ 2 - 1) ^ 2 := by
        field_simp [hℏ, hm.ne', hn₀.ne', hpi]
      _ = (u / ℏ ^ 2) * (ℏ ^ 2 / 2) * ((R u) ^ 2 - 1) ^ 2 := by rw [hms]
      _ = u * ((1 / 2) * ((R u) ^ 2 - 1) ^ 2) := by
        field_simp [hℏ]
  have h4 :
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          (((ℏ * c * (l : ℝ) / (e * ξ ^ 2)) ^ 2 * (deriv F u / u) ^ 2) / (8 * Real.pi)) =
        u * (glParameter ℏ m e c n₀ s ^ 2 * (l : ℝ) ^ 2 * (deriv F u / u) ^ 2) := by
    rw [hκsq]
    have hξ2 : ξ ^ 2 = ℏ ^ 2 / (2 * m ^ 2 * s ^ 2) := hξsq
    calc
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          (((ℏ * c * (l : ℝ) / (e * ξ ^ 2)) ^ 2 * (deriv F u / u) ^ 2) / (8 * Real.pi)) =
        u * ((m * c ^ 2 / (4 * Real.pi * n₀ * e ^ 2 * ξ ^ 2)) *
          (l : ℝ) ^ 2 * (deriv F u / u) ^ 2) := by
        field_simp [hℏ, hm.ne', he, hn₀.ne', hξ_ne, hpi]
        ring
      _ = u * (((m ^ 3 * s ^ 2 * c ^ 2) / (2 * Real.pi * n₀ * e ^ 2 * ℏ ^ 2)) *
            (l : ℝ) ^ 2 * (deriv F u / u) ^ 2) := by
        rw [hξ2]
        field_simp [hℏ, hm.ne', he, hn₀.ne', hs, hpi]
        ring
  calc
    (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
        ((ℏ ^ 2 / (2 * m)) * (n₀ / ξ ^ 2 * (deriv R u) ^ 2) +
          m * (n₀ * (R u) ^ 2) * ((ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2) / 2 +
          (m * s ^ 2 / (2 * n₀)) * (n₀ * (R u) ^ 2 - n₀) ^ 2 +
          ((ℏ * c * (l : ℝ) / (e * ξ ^ 2)) ^ 2 * (deriv F u / u) ^ 2) / (8 * Real.pi)) =
      (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          ((ℏ ^ 2 / (2 * m)) * (n₀ / ξ ^ 2 * (deriv R u) ^ 2)) +
        (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          (m * (n₀ * (R u) ^ 2) * ((ℏ * (l : ℝ) / m) ^ 2 * (F u / (u * ξ)) ^ 2) / 2) +
        (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          ((m * s ^ 2 / (2 * n₀)) * (n₀ * (R u) ^ 2 - n₀) ^ 2) +
        (m / (Real.pi * ℏ ^ 2 * n₀)) * (2 * Real.pi * (u * ξ) * ξ) *
          (((ℏ * c * (l : ℝ) / (e * ξ ^ 2)) ^ 2 * (deriv F u / u) ^ 2) / (8 * Real.pi)) := by
      ring
    _ = u * (deriv R u) ^ 2 + u * ((l : ℝ) ^ 2 * (R u * F u / u) ^ 2) +
          u * ((1 / 2) * ((R u) ^ 2 - 1) ^ 2) +
          u * (glParameter ℏ m e c n₀ s ^ 2 * (l : ℝ) ^ 2 * (deriv F u / u) ^ 2) := by
      rw [h1, h2, h3, h4]
    _ = u * ((deriv R u) ^ 2 + (l : ℝ) ^ 2 * (R u * F u / u) ^ 2 +
          (1 / 2) * ((R u) ^ 2 - 1) ^ 2 +
          glParameter ℏ m e c n₀ s ^ 2 * (l : ℝ) ^ 2 * (deriv F u / u) ^ 2) := by
      ring

/-! ### Bogomol'nyi Completing-the-Square Method (Eqs. 21–24) -/

/-- Pointwise completing-the-square identity for the dimensionless free energy density, Eq. (21)
(`\label{dimensionless_fenergy_per_unit_length_Bogo1}`, `sarma4.tex:183–186`). Here `σ = 1` gives
the upper sign (`+`/`-`) and `σ = -1` gives the lower sign (`-`/`+`). -/
theorem bogomolnyiSquareIdentity_pointwise {σ : ℝ} (hσ : σ ^ 2 = 1) (κ : ℝ) (l : ℤ)
    (R F : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    dimensionlessFreeEnergyDensity κ l R F ρ =
      ρ * ((deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
        (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2) -
      σ * (2 * |(l : ℝ)| * (deriv R ρ * R ρ * F ρ)) -
      σ * (Real.sqrt 2 * κ * |(l : ℝ)| * (deriv F ρ * ((R ρ) ^ 2 - 1))) := by
  rw [dimensionlessFreeEnergyDensity_def]
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have habs : |(l : ℝ)| ^ 2 = (l : ℝ) ^ 2 := sq_abs (l : ℝ)
  have h1 :
      (deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 =
        (deriv R ρ) ^ 2 + (l : ℝ) ^ 2 * (R ρ * F ρ / ρ) ^ 2 +
          σ * (2 * |(l : ℝ)| * (deriv R ρ * R ρ * F ρ / ρ)) := by
    calc
      (deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 =
          (deriv R ρ) ^ 2 + σ ^ 2 * |(l : ℝ)| ^ 2 * (R ρ * F ρ / ρ) ^ 2 +
            σ * (2 * |(l : ℝ)| * (deriv R ρ * R ρ * F ρ / ρ)) := by ring
      _ = _ := by rw [hσ, habs]; ring
  have h2 :
      (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2 =
        κ ^ 2 * (l : ℝ) ^ 2 * (deriv F ρ / ρ) ^ 2 + (1 / 2) * ((R ρ) ^ 2 - 1) ^ 2 +
          σ * (Real.sqrt 2 * κ * |(l : ℝ)| * (deriv F ρ * ((R ρ) ^ 2 - 1) / ρ)) := by
    have h2a : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, one_pow, hsqrt2]
    have h2b : 2 * (1 / Real.sqrt 2) = Real.sqrt 2 := by
      field_simp [hsqrt2_ne]
      linarith [hsqrt2]
    calc
      (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2 =
          κ ^ 2 * |(l : ℝ)| ^ 2 * (deriv F ρ / ρ) ^ 2 +
            σ ^ 2 * (1 / Real.sqrt 2) ^ 2 * ((R ρ) ^ 2 - 1) ^ 2 +
            σ * ((2 * (1 / Real.sqrt 2)) * κ * |(l : ℝ)| *
              (deriv F ρ * ((R ρ) ^ 2 - 1) / ρ)) := by ring
      _ = _ := by rw [hσ, habs, h2a, h2b]; ring
  rw [h1, h2]
  field_simp [hρ]
  ring

/-- Integration by parts using the Abrikosov boundary conditions $R(0) = 0, R(\infty) = 1,
F(0) = 1, F(\infty) = 0$, Eq. (22) (`\label{by_parts}`, `sarma4.tex:189–191`):
$$\int_0^\infty F'(\rho)(R(\rho)^2 - 1)\,d\rho
  = 1 - 2\int_0^\infty R'(\rho)R(\rho)F(\rho)\,d\rho.$$ -/
theorem bogomolnyi_by_parts (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0)) :
    (∫ ρ in Set.Ioi (0 : ℝ), deriv F ρ * ((R ρ) ^ 2 - 1)) =
      1 - 2 * ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ := by
  rw [abrikosovBoundaryConditions_iff] at hBC
  let G : ℝ → ℝ := fun ρ => F ρ * ((R ρ) ^ 2 - 1)
  have hContG : ContinuousOn G (Set.Ici 0) :=
    hContF.mul ((hContR.pow 2).sub continuousOn_const)
  have hDiffG : ∀ ρ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt G (deriv F ρ * ((R ρ) ^ 2 - 1) + 2 * (deriv R ρ * R ρ * F ρ)) ρ := by
    intro ρ hρ
    have hR := (hDiffR ρ hρ).hasDerivAt
    have hF := (hDiffF ρ hρ).hasDerivAt
    have hR2 : HasDerivAt (fun t => (R t) ^ 2 - 1) (2 * R ρ * deriv R ρ) ρ := by
      have h := (hR.pow 2).sub_const 1
      convert h using 1
      ring
    have hmul := hF.mul hR2
    convert hmul using 1
    ring
  have hIntG : IntegrableOn
      (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1) + 2 * (deriv R ρ * R ρ * F ρ)) (Set.Ioi 0) :=
    hInt1.add (hInt2.const_mul 2)
  have hTendG : Tendsto G atTop (𝓝 0) := by
    rcases hBC with ⟨_, hRinf, _, hFinf⟩
    have hR2 : Tendsto (fun ρ => (R ρ) ^ 2 - 1) atTop (𝓝 0) := by
      simpa using (hRinf.pow 2).sub_const (1 : ℝ)
    simpa using hFinf.mul hR2
  have hFTC :
      ∫ ρ in Set.Ioi (0 : ℝ), (deriv F ρ * ((R ρ) ^ 2 - 1) + 2 * (deriv R ρ * R ρ * F ρ)) =
        0 - G 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto (hContG 0 (Set.mem_Ici.mpr le_rfl)) hDiffG hIntG hTendG
  have hG0 : G 0 = -1 := by
    rcases hBC with ⟨hR0, _, hF0, _⟩
    simp [G, hR0, hF0]
  rw [hG0, sub_neg_eq_add, zero_add] at hFTC
  rw [integral_add hInt1 (hInt2.const_mul 2), integral_const_mul] at hFTC
  linarith

/-- General Bogomol'nyi decomposition of the dimensionless free energy per unit length for
arbitrary $\kappa$ and either sign choice $\sigma \in \{+1, -1\}$, Eq. (23)
(`\label{dimensionless_fenergy_per_unit_length_Bogo2}`, `sarma4.tex:194–198`):
$$f = -\sigma\sqrt{2}\kappa|l|
  + \int_0^\infty \rho \left\{\left(R' + \sigma\frac{|l|FR}{\rho}\right)^2
    + \left(\frac{\kappa|l|F'}{\rho} + \sigma\frac{1}{\sqrt{2}}(R^2-1)\right)^2\right\} d\rho
  - 2\sigma|l|(1 - \sqrt{2}\kappa)\int_0^\infty R'RF\,d\rho.$$ -/
theorem dimensionlessFreeEnergy_bogomolnyi_general {σ : ℝ} (hσ : σ ^ 2 = 1) (κ : ℝ) (l : ℤ)
    (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hIntSq : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
        (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2))
      (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0)) :
    dimensionlessFreeEnergy κ l R F =
      -σ * Real.sqrt 2 * κ * |(l : ℝ)| +
        (∫ ρ in Set.Ioi (0 : ℝ),
          ρ * ((deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
            (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2)) -
        2 * σ * |(l : ℝ)| * (1 - Real.sqrt 2 * κ) *
          ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ := by
  rw [dimensionlessFreeEnergy_def]
  have hae :
      (fun ρ => dimensionlessFreeEnergyDensity κ l R F ρ) =ᶠ[
        ae (volume.restrict (Set.Ioi (0 : ℝ)))]
      (fun ρ =>
        ρ * ((deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
          (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2) -
        (σ * (2 * |(l : ℝ)|)) * (deriv R ρ * R ρ * F ρ) -
        (σ * (Real.sqrt 2 * κ * |(l : ℝ)|)) * (deriv F ρ * ((R ρ) ^ 2 - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [Set.mem_Ioi] at hρ
    rw [bogomolnyiSquareIdentity_pointwise hσ κ l R F hρ.ne']
    ring
  rw [integral_congr_ae hae]
  have hIntA : IntegrableOn (fun ρ =>
      (σ * (2 * |(l : ℝ)|)) * (deriv R ρ * R ρ * F ρ)) (Set.Ioi 0) :=
    hInt2.const_mul _
  have hIntB : IntegrableOn (fun ρ =>
      (σ * (Real.sqrt 2 * κ * |(l : ℝ)|)) * (deriv F ρ * ((R ρ) ^ 2 - 1))) (Set.Ioi 0) :=
    hInt1.const_mul _
  have hIntSqA : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ + σ * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
        (κ * |(l : ℝ)| * deriv F ρ / ρ + σ * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2) -
      (σ * (2 * |(l : ℝ)|)) * (deriv R ρ * R ρ * F ρ)) (Set.Ioi 0) :=
    hIntSq.sub hIntA
  rw [integral_sub hIntSqA hIntB, integral_sub hIntSq hIntA,
    integral_const_mul, integral_const_mul,
    bogomolnyi_by_parts R F hBC hContR hContF hDiffR hDiffF hInt1 hInt2]
  ring

/-- At the Bogomol'nyi point $\kappa = 1/\sqrt{2}$ with the lower-sign choice ($\sigma = -1$),
the indefinite cross-term vanishes and the dimensionless free energy per unit length simplifies to
Eq. (24) (`\label{dimensionless_fenergy_per_unit_length_Bogo3}`, `sarma4.tex:201–204`):
$$f = |l| + \int_0^\infty \rho \left\{\left(R' - \frac{|l|FR}{\rho}\right)^2
  + \frac{1}{2}\left(\frac{|l|F'}{\rho} - (R^2 - 1)\right)^2\right\} d\rho.$$ -/
theorem dimensionlessFreeEnergy_bogomolnyi_critical (l : ℤ) (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hIntSq : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
        (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2)) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0)) :
    dimensionlessFreeEnergy bogomolnyiPoint l R F =
      |(l : ℝ)| +
        ∫ ρ in Set.Ioi (0 : ℝ),
          ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
            (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2) := by
  have hsq_eq :
      (fun ρ =>
        ρ * ((deriv R ρ + (-1 : ℝ) * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
          (bogomolnyiPoint * |(l : ℝ)| * deriv F ρ / ρ +
            (-1 : ℝ) * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2)) =
      (fun ρ =>
        ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
          (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2)) := by
    funext ρ
    rw [bogomolnyiPoint_def]
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hfac :
        (1 / Real.sqrt 2 * |(l : ℝ)| * deriv F ρ / ρ +
          -1 * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2 =
        (1 / Real.sqrt 2) ^ 2 * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2 := by
      ring
    rw [hfac, h2]
    ring
  have hIntSq' : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ + (-1 : ℝ) * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
        (bogomolnyiPoint * |(l : ℝ)| * deriv F ρ / ρ +
          (-1 : ℝ) * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2)) (Set.Ioi 0) := by
    rwa [hsq_eq]
  have hgen := dimensionlessFreeEnergy_bogomolnyi_general (σ := -1) (by norm_num)
    bogomolnyiPoint l R F hBC hContR hContF hDiffR hDiffF hIntSq' hInt1 hInt2
  rw [hsq_eq] at hgen
  have hkb : Real.sqrt 2 * bogomolnyiPoint = 1 := sqrt_two_mul_bogomolnyiPoint
  calc
    dimensionlessFreeEnergy bogomolnyiPoint l R F =
        -(-1 : ℝ) * (Real.sqrt 2 * bogomolnyiPoint) * |(l : ℝ)| +
          (∫ ρ in Set.Ioi (0 : ℝ),
            ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
              (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2)) -
          2 * (-1 : ℝ) * |(l : ℝ)| * (1 - Real.sqrt 2 * bogomolnyiPoint) *
            ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ := by
      linarith [hgen]
    _ = |(l : ℝ)| +
          ∫ ρ in Set.Ioi (0 : ℝ),
            ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
              (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2) := by
      rw [hkb]
      ring

/-- Bogomol'nyi topological lower bound at $\kappa = 1/\sqrt{2}$ (`sarma4.tex:205`):
$f \ge |l|$ for every vortex profile satisfying the Abrikosov boundary conditions. -/
theorem dimensionlessFreeEnergy_ge_abs_l (l : ℤ) (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hIntSq : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
        (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2)) (Set.Ioi 0))
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0)) :
    |(l : ℝ)| ≤ dimensionlessFreeEnergy bogomolnyiPoint l R F := by
  rw [dimensionlessFreeEnergy_bogomolnyi_critical l R F hBC hContR hContF hDiffR hDiffF
    hIntSq hInt1 hInt2]
  have hnonneg :
      0 ≤ ∫ ρ in Set.Ioi (0 : ℝ),
        ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
          (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2) := by
    refine setIntegral_nonneg measurableSet_Ioi (fun ρ hρ => ?_)
    rw [Set.mem_Ioi] at hρ
    positivity
  linarith

/-! ### First-Order Cylindrical Sarma-Bogomol'nyi Equations (Eqs. 25–26) -/

/-- First cylindrical Sarma-Bogomol'nyi equation, Eq. (25) (`\label{B1}`, `sarma4.tex:207–209`):
$$R'(\rho) = \frac{|l| F(\rho) R(\rho)}{\rho}.$$ -/
def CylSarmaBogomolnyiEq1 (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) : Prop :=
  deriv R ρ = |(l : ℝ)| * F ρ * R ρ / ρ

@[simp]
theorem cylSarmaBogomolnyiEq1_iff (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) :
    CylSarmaBogomolnyiEq1 l R F ρ ↔ deriv R ρ = |(l : ℝ)| * F ρ * R ρ / ρ := by
  rfl

/-- Second cylindrical Sarma-Bogomol'nyi equation, Eq. (26) (`\label{B2}`, `sarma4.tex:211–213`):
$$\frac{|l| F'(\rho)}{\rho} = R(\rho)^2 - 1.$$ -/
def CylSarmaBogomolnyiEq2 (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) : Prop :=
  |(l : ℝ)| * deriv F ρ / ρ = (R ρ) ^ 2 - 1

@[simp]
theorem cylSarmaBogomolnyiEq2_iff (l : ℤ) (R F : ℝ → ℝ) (ρ : ℝ) :
    CylSarmaBogomolnyiEq2 l R F ρ ↔ |(l : ℝ)| * deriv F ρ / ρ = (R ρ) ^ 2 - 1 := by
  rfl

/-- Saturation of the Bogomol'nyi lower bound (`sarma4.tex:205`): if $(R, F)$ satisfies the
cylindrical Sarma-Bogomol'nyi equations (Eqs. 25–26) for all $\rho > 0$ together with the Abrikosov
boundary conditions, then $f = |l|$ at $\kappa = 1/\sqrt{2}$. -/
theorem dimensionlessFreeEnergy_eq_abs_l_of_sb (l : ℤ) (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0))
    (hSB1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq1 l R F ρ)
    (hSB2 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq2 l R F ρ) :
    dimensionlessFreeEnergy bogomolnyiPoint l R F = |(l : ℝ)| := by
  have hzero :
      (fun ρ =>
        ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
          (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2)) =ᶠ[
        ae (volume.restrict (Set.Ioi (0 : ℝ)))]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    rw [(cylSarmaBogomolnyiEq1_iff l R F ρ).mp (hSB1 ρ hρ),
      (cylSarmaBogomolnyiEq2_iff l R F ρ).mp (hSB2 ρ hρ)]
    ring
  have hIntSq : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ - |(l : ℝ)| * F ρ * R ρ / ρ) ^ 2 +
        (1 / 2) * (|(l : ℝ)| * deriv F ρ / ρ - ((R ρ) ^ 2 - 1)) ^ 2)) (Set.Ioi 0) :=
    (integrableOn_zero (s := Set.Ioi (0 : ℝ))).congr_fun_ae hzero.symm
  rw [dimensionlessFreeEnergy_bogomolnyi_critical l R F hBC hContR hContF hDiffR hDiffF
    hIntSq hInt1 hInt2, integral_congr_ae hzero, integral_zero, add_zero]

/-! ### Recovery of Abrikosov Equations from Cylindrical SB Equations (`sarma4.tex:214`) -/

/-- Differentiating Eq. (25) and substituting Eqs. (25) and (26) recovers the first
second-order Abrikosov equation (Eq. 18) (`sarma4.tex:214`). -/
theorem abrikosovEq1_of_cylSB (l : ℤ) (R F : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hSB1_nhds : ∀ᶠ t in 𝓝 ρ, CylSarmaBogomolnyiEq1 l R F t)
    (hSB2 : CylSarmaBogomolnyiEq2 l R F ρ)
    (hDiffR : DifferentiableAt ℝ R ρ)
    (hDiffF : DifferentiableAt ℝ F ρ) :
    AbrikosovEq1 l R F ρ := by
  have hSB1 : deriv R ρ = |(l : ℝ)| * F ρ * R ρ / ρ :=
    (cylSarmaBogomolnyiEq1_iff l R F ρ).mp hSB1_nhds.self_of_nhds
  have hSB2' : |(l : ℝ)| * deriv F ρ / ρ = (R ρ) ^ 2 - 1 :=
    (cylSarmaBogomolnyiEq2_iff l R F ρ).mp hSB2
  have hderiv_eq : deriv R =ᶠ[𝓝 ρ] fun t => |(l : ℝ)| * F t * R t / t := by
    filter_upwards [hSB1_nhds] with t ht
    exact (cylSarmaBogomolnyiEq1_iff l R F t).mp ht
  have hnum_d : HasDerivAt (fun t => |(l : ℝ)| * F t * R t)
      (|(l : ℝ)| * deriv F ρ * R ρ + |(l : ℝ)| * F ρ * deriv R ρ) ρ := by
    have h1 := (hDiffF.hasDerivAt.const_mul |(l : ℝ)|).mul hDiffR.hasDerivAt
    convert h1 using 1
  have hq_d := hnum_d.div (hasDerivAt_id ρ) hρ.ne'
  have hd2R :
      deriv (deriv R) ρ =
        ((|(l : ℝ)| * deriv F ρ * R ρ + |(l : ℝ)| * F ρ * deriv R ρ) * ρ -
          |(l : ℝ)| * F ρ * R ρ * 1) / ρ ^ 2 := by
    rw [hderiv_eq.deriv_eq]
    exact hq_d.deriv
  rw [abrikosovEq1_iff, hd2R, hSB1]
  have habs : |(l : ℝ)| ^ 2 = (l : ℝ) ^ 2 := sq_abs (l : ℝ)
  have hF' : |(l : ℝ)| * deriv F ρ = ρ * ((R ρ) ^ 2 - 1) := by
    have h := congrArg (ρ * ·) hSB2'
    field_simp [hρ.ne'] at h
    linarith
  have hρne : ρ ≠ 0 := hρ.ne'
  calc
    ((|(l : ℝ)| * deriv F ρ * R ρ + |(l : ℝ)| * F ρ * (|(l : ℝ)| * F ρ * R ρ / ρ)) * ρ -
          |(l : ℝ)| * F ρ * R ρ * 1) / ρ ^ 2 +
        (|(l : ℝ)| * F ρ * R ρ / ρ) / ρ -
        (l : ℝ) ^ 2 * (F ρ / ρ) ^ 2 * R ρ - R ρ * ((R ρ) ^ 2 - 1) =
      ((ρ * ((R ρ) ^ 2 - 1) * R ρ + |(l : ℝ)| ^ 2 * (F ρ) ^ 2 * R ρ / ρ) * ρ -
          |(l : ℝ)| * F ρ * R ρ) / ρ ^ 2 +
        (|(l : ℝ)| * F ρ * R ρ / ρ) / ρ -
        (l : ℝ) ^ 2 * (F ρ / ρ) ^ 2 * R ρ - R ρ * ((R ρ) ^ 2 - 1) := by
      rw [hF']
      ring
    _ = 0 := by
      rw [habs]
      field_simp [hρne]
      ring

/-- Multiplying Eq. (26) by $\rho$ and differentiating recovers the second
second-order Abrikosov equation (Eq. 19) at the Bogomol'nyi point
$\kappa = 1/\sqrt{2}$ (`sarma4.tex:214`). -/
theorem abrikosovEq2_of_cylSB {l : ℤ} (hl : l ≠ 0) (R F : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hSB1 : CylSarmaBogomolnyiEq1 l R F ρ)
    (hSB2_nhds : ∀ᶠ t in 𝓝 ρ, CylSarmaBogomolnyiEq2 l R F t)
    (hDiffR : DifferentiableAt ℝ R ρ) :
    AbrikosovEq2 bogomolnyiPoint R F ρ := by
  have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  have hl_ne : |(l : ℝ)| ≠ 0 := hl_pos.ne'
  have hρ_nhds : ∀ᶠ t in 𝓝 ρ, 0 < t := Ioi_mem_nhds hρ
  have hderivF_eq : deriv F =ᶠ[𝓝 ρ] fun t => (t / |(l : ℝ)|) * ((R t) ^ 2 - 1) := by
    filter_upwards [hSB2_nhds, hρ_nhds] with t ht htpos
    have ht' := (cylSarmaBogomolnyiEq2_iff l R F t).mp ht
    have hmul := congrArg (t * ·) ht'
    field_simp [htpos.ne', hl_ne] at hmul ⊢
    linarith
  have hd_t : HasDerivAt (fun t => t / |(l : ℝ)|) (1 / |(l : ℝ)|) ρ :=
    (hasDerivAt_id ρ).div_const |(l : ℝ)|
  have hd_R2 : HasDerivAt (fun t => (R t) ^ 2 - 1) (2 * R ρ * deriv R ρ) ρ := by
    have h := (hDiffR.hasDerivAt.pow 2).sub_const 1
    convert h using 1
    ring
  have hd2F :
      deriv (deriv F) ρ =
        (1 / |(l : ℝ)|) * ((R ρ) ^ 2 - 1) + (ρ / |(l : ℝ)|) * (2 * R ρ * deriv R ρ) := by
    rw [hderivF_eq.deriv_eq]
    exact (hd_t.mul hd_R2).deriv
  have hSB1' : deriv R ρ = |(l : ℝ)| * F ρ * R ρ / ρ :=
    (cylSarmaBogomolnyiEq1_iff l R F ρ).mp hSB1
  have hSB2' : deriv F ρ = (ρ / |(l : ℝ)|) * ((R ρ) ^ 2 - 1) := hderivF_eq.self_of_nhds
  rw [abrikosovEq2_iff, bogomolnyiPoint_sq, hd2F, hSB1', hSB2']
  field_simp [hρ.ne', hl_ne]
  ring

/-! ### Monotonicity of Cylindrical SB Solutions (`sarma4.tex:216`) -/

/-- Any solution $(R, F)$ of the first cylindrical SB equation (Eq. 25) with $l \neq 0$,
$R(\rho) > 0$, and $F(\rho) > 0$ on $(0, \infty)$ has strictly increasing amplitude $R$ on
$(0, \infty)$ (`sarma4.tex:216`). -/
theorem cylSB_R_strictMonoOn {l : ℤ} (hl : l ≠ 0) (R F : ℝ → ℝ)
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hSB1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq1 l R F ρ)
    (hRpos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < R ρ)
    (hFpos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < F ρ) :
    StrictMonoOn R (Set.Ioi 0) := by
  have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun ρ hρ => (hDiffR ρ hρ).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioi] at hρ
    rw [(cylSarmaBogomolnyiEq1_iff l R F ρ).mp (hSB1 ρ hρ)]
    exact div_pos (mul_pos (mul_pos hl_pos (hFpos ρ hρ)) (hRpos ρ hρ)) hρ

/-- Any solution $(R, F)$ of the second cylindrical SB equation (Eq. 26) with $l \neq 0$ and
$|R(\rho)| < 1$ on $(0, \infty)$ has strictly decreasing gauge profile $F$ on $(0, \infty)$
(`sarma4.tex:216`). -/
theorem cylSB_F_strictAntiOn {l : ℤ} (hl : l ≠ 0) (R F : ℝ → ℝ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hSB2 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq2 l R F ρ)
    (hRlt1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), (R ρ) ^ 2 < 1) :
    StrictAntiOn F (Set.Ioi 0) := by
  have hl_pos : 0 < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · exact fun ρ hρ => (hDiffF ρ hρ).continuousAt.continuousWithinAt
  · intro ρ hρ
    rw [interior_Ioi] at hρ
    have h2 := (cylSarmaBogomolnyiEq2_iff l R F ρ).mp (hSB2 ρ hρ)
    have hneg : (R ρ) ^ 2 - 1 < 0 := sub_neg.mpr (hRlt1 ρ hρ)
    have hF' : deriv F ρ = (ρ / |(l : ℝ)|) * ((R ρ) ^ 2 - 1) := by
      have hmul := congrArg (ρ * ·) h2
      field_simp [hρ.ne', hl_pos.ne'] at hmul ⊢
      linarith
    rw [hF']
    exact mul_neg_of_pos_of_neg (div_pos hρ hl_pos) hneg

/-! ### Free Energy in the Vicinity of $\kappa = 1/\sqrt{2}$ (Eq. 27) -/

/-- Near-critical free energy expression obtained by evaluating the lower-sign Bogomol'nyi
decomposition (Eq. 23) on a solution of the critical SB equations (Eqs. 25–26), Eq. (27)
(`\label{vicinity}`, `sarma4.tex:218–222`):
$$f(\kappa) = |l|\left[1 + (\sqrt{2}\kappa - 1)\left(1 - 2\int_0^\infty R'RF\,d\rho\right)\right]
  + \frac{1}{2}(\sqrt{2}\kappa - 1)^2 \int_0^\infty \rho (R^2 - 1)^2\,d\rho.$$
Note: the paper drops the $O((\sqrt{2}\kappa - 1)^2)$ squared-remainder term when writing Eq. (27)
for $\kappa$ in the vicinity of $1/\sqrt{2}$; we prove the exact identity including the quadratic
term, from which the linear-order expansion Eq. (27) and the exact derivative at
$\kappa = 1/\sqrt{2}$ follow immediately. -/
theorem dimensionlessFreeEnergy_near_critical_exact (κ : ℝ) (l : ℤ) (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0))
    (hIntR4 : IntegrableOn (fun ρ => ρ * ((R ρ) ^ 2 - 1) ^ 2) (Set.Ioi 0))
    (hSB1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq1 l R F ρ)
    (hSB2 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq2 l R F ρ) :
    dimensionlessFreeEnergy κ l R F =
      |(l : ℝ)| *
          (1 + (Real.sqrt 2 * κ - 1) *
            (1 - 2 * ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ)) +
        (1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2 *
          ∫ ρ in Set.Ioi (0 : ℝ), ρ * ((R ρ) ^ 2 - 1) ^ 2 := by
  have hae :
      (fun ρ =>
        ρ * ((deriv R ρ + (-1 : ℝ) * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
          (κ * |(l : ℝ)| * deriv F ρ / ρ +
            (-1 : ℝ) * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2)) =ᶠ[
        ae (volume.restrict (Set.Ioi (0 : ℝ)))]
      (fun ρ => ((1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2) * (ρ * ((R ρ) ^ 2 - 1) ^ 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have h1 := (cylSarmaBogomolnyiEq1_iff l R F ρ).mp (hSB1 ρ hρ)
    have h2 := (cylSarmaBogomolnyiEq2_iff l R F ρ).mp (hSB2 ρ hρ)
    have h2' : κ * |(l : ℝ)| * deriv F ρ / ρ = κ * ((R ρ) ^ 2 - 1) := by
      calc
        κ * |(l : ℝ)| * deriv F ρ / ρ = κ * (|(l : ℝ)| * deriv F ρ / ρ) := by ring
        _ = κ * ((R ρ) ^ 2 - 1) := by rw [h2]
    rw [h1, h2']
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have hterm :
        (κ * ((R ρ) ^ 2 - 1) + -1 * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2 =
        (1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2 * ((R ρ) ^ 2 - 1) ^ 2 := by
      have hfactor :
          κ * ((R ρ) ^ 2 - 1) + -1 * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1) =
            ((Real.sqrt 2 * κ - 1) / Real.sqrt 2) * ((R ρ) ^ 2 - 1) := by
        field_simp [hsq2_ne]
        ring
      rw [hfactor, mul_pow, div_pow, hsq2]
      ring
    calc
      ρ * ((|(l : ℝ)| * F ρ * R ρ / ρ + -1 * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
          (κ * ((R ρ) ^ 2 - 1) + -1 * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2) =
        ρ * ((1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2 * ((R ρ) ^ 2 - 1) ^ 2) := by
        rw [hterm]; ring
      _ = ((1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2) * (ρ * ((R ρ) ^ 2 - 1) ^ 2) := by ring
  have hIntSq : IntegrableOn (fun ρ =>
      ρ * ((deriv R ρ + (-1 : ℝ) * (|(l : ℝ)| * F ρ * R ρ / ρ)) ^ 2 +
        (κ * |(l : ℝ)| * deriv F ρ / ρ +
          (-1 : ℝ) * (1 / Real.sqrt 2) * ((R ρ) ^ 2 - 1)) ^ 2)) (Set.Ioi 0) :=
    Integrable.congr (hIntR4.const_mul _) hae.symm
  have hgen := dimensionlessFreeEnergy_bogomolnyi_general (σ := -1) (by norm_num)
    κ l R F hBC hContR hContF hDiffR hDiffF hIntSq hInt1 hInt2
  rw [hgen, integral_congr_ae hae, integral_const_mul]
  ring

/-- First-order derivative of the near-critical free energy $f(\kappa)$ at the Bogomol'nyi point
$\kappa = 1/\sqrt{2}$ (`sarma4.tex:218–223`):
$$\left.\frac{df}{d\kappa}\right|_{\kappa = 1/\sqrt{2}}
  = \sqrt{2}|l|\left(1 - 2\int_0^\infty R'RF\,d\rho\right),$$
confirming that Eq. (27) is exact to first order in $(\sqrt{2}\kappa - 1)$. -/
theorem hasDerivAt_dimensionlessFreeEnergy_bogomolnyiPoint (l : ℤ) (R F : ℝ → ℝ)
    (hBC : AbrikosovBoundaryConditions R F)
    (hContR : ContinuousOn R (Set.Ici 0))
    (hContF : ContinuousOn F (Set.Ici 0))
    (hDiffR : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ R ρ)
    (hDiffF : ∀ ρ ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F ρ)
    (hInt1 : IntegrableOn (fun ρ => deriv F ρ * ((R ρ) ^ 2 - 1)) (Set.Ioi 0))
    (hInt2 : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0))
    (hIntR4 : IntegrableOn (fun ρ => ρ * ((R ρ) ^ 2 - 1) ^ 2) (Set.Ioi 0))
    (hSB1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq1 l R F ρ)
    (hSB2 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq2 l R F ρ) :
    HasDerivAt (fun κ => dimensionlessFreeEnergy κ l R F)
      (Real.sqrt 2 * |(l : ℝ)| *
        (1 - 2 * ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ))
      bogomolnyiPoint := by
  have heq : (fun κ => dimensionlessFreeEnergy κ l R F) =
      fun κ =>
        |(l : ℝ)| *
          (1 + (Real.sqrt 2 * κ - 1) *
            (1 - 2 * ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ)) +
        (1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2 *
          ∫ ρ in Set.Ioi (0 : ℝ), ρ * ((R ρ) ^ 2 - 1) ^ 2 := by
    funext κ
    exact dimensionlessFreeEnergy_near_critical_exact κ l R F hBC hContR hContF
      hDiffR hDiffF hInt1 hInt2 hIntR4 hSB1 hSB2
  rw [heq]
  set I2 : ℝ := ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ
  set I4 : ℝ := ∫ ρ in Set.Ioi (0 : ℝ), ρ * ((R ρ) ^ 2 - 1) ^ 2
  have hlin : HasDerivAt (fun κ : ℝ => Real.sqrt 2 * κ - 1) (Real.sqrt 2) bogomolnyiPoint := by
    simpa using ((hasDerivAt_id bogomolnyiPoint).const_mul (Real.sqrt 2)).sub_const 1
  have h1 : HasDerivAt
      (fun κ : ℝ => |(l : ℝ)| * (1 + (Real.sqrt 2 * κ - 1) * (1 - 2 * I2)))
      (|(l : ℝ)| * (Real.sqrt 2 * (1 - 2 * I2))) bogomolnyiPoint := by
    have h := ((hlin.mul_const (1 - 2 * I2)).const_add 1).const_mul |(l : ℝ)|
    simpa using h
  have h2 : HasDerivAt
      (fun κ : ℝ => (1 / 2) * (Real.sqrt 2 * κ - 1) ^ 2 * I4) 0 bogomolnyiPoint := by
    have hsq := hlin.pow 2
    have h := ((hsq.const_mul (1 / 2)).mul_const I4)
    convert h using 1
    rw [sqrt_two_mul_bogomolnyiPoint]
    ring
  convert h1.add h2 using 1
  ring

/-- Strict positivity of the integral $\int_0^\infty R'(\rho) R(\rho) F(\rho)\,d\rho$ appearing in
Eq. (27) (`sarma4.tex:223`) for a solution $(R, F)$ of Eq. (25) with $l \neq 0$, $R(\rho) > 0$,
and $F(\rho) > 0$ on $(0, \infty)$. -/
theorem cylSB_integral_pos {l : ℤ} (hl : l ≠ 0) (R F : ℝ → ℝ)
    (hSB1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), CylSarmaBogomolnyiEq1 l R F ρ)
    (hRpos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < R ρ)
    (hFpos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < F ρ)
    (hInt : IntegrableOn (fun ρ => deriv R ρ * R ρ * F ρ) (Set.Ioi 0)) :
    0 < ∫ ρ in Set.Ioi (0 : ℝ), deriv R ρ * R ρ * F ρ := by
  have habs_pos : (0 : ℝ) < |(l : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hl)
  have hpos : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 < deriv R ρ * R ρ * F ρ := by
    intro ρ hρ
    rw [Set.mem_Ioi] at hρ
    rw [(cylSarmaBogomolnyiEq1_iff l R F ρ).mp (hSB1 ρ hρ)]
    have hR : 0 < R ρ := hRpos ρ hρ
    have hF : 0 < F ρ := hFpos ρ hρ
    have hrew : |(l : ℝ)| * F ρ * R ρ / ρ * R ρ * F ρ =
        |(l : ℝ)| * (R ρ) ^ 2 * (F ρ) ^ 2 / ρ := by ring
    rw [hrew]
    positivity
  have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun ρ => deriv R ρ * R ρ * F ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact (hpos ρ hρ).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hInt]
  have hsub : Set.Ioi (0 : ℝ) ⊆ Function.support (fun ρ => deriv R ρ * R ρ * F ρ) ∩ Set.Ioi 0 :=
    fun ρ hρ => ⟨(hpos ρ hρ).ne', hρ⟩
  have hvol : (0 : ENNReal) < volume (Set.Ioi (0 : ℝ)) := by
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hvol (measure_mono hsub)

end Papers.arxiv_2410_05179

