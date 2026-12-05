module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Alexander Kurganov, Ruixiao
   Xin, "New Low-Dissipation Central-Upwind Schemes. Part II", arXiv:2405.07620 (v1),
   https://arxiv.org/abs/2405.07620, DOI: https://doi.org/10.1007/s10915-025-02845-w.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.EntropyPair
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.CentralUpwind
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Shifted Subcell Projection for Low-Dissipation Central-Upwind Schemes

Formalization of Sections 1–2.2 (up to Eq. (2.10)) of S. Chu, A. Kurganov, and R. Xin,
*New Low-Dissipation Central-Upwind Schemes. Part II*
(`CKX_Ustar.tex`):

1. **1-D hyperbolic system of conservation laws** (Eq. (1.1)):
   classical differential conservation law `Is1DConservationLaw` via `HasDerivAt`, with constant,
   linear-advection, and non-solution witnesses over arbitrary real normed vector spaces.
2. **Canonical 1-D ideal-gas compressible Euler carrier (Section 2.2)**:
   explicit coordinate constructor `mkEuler1D` into `ℝ × EuclideanSpace ℝ (Fin 1) × ℝ`, bridging
   polytropic pressure `CompressibleEuler.eulerPressureOfCons`, admissible domain
   `CompressibleEuler.eulerAdmissibleSet 1`, and Euler flux `CompressibleEuler.eulerFlux`.
3. **Second-order generalized $\theta$-minmod reconstruction (Section 2)**:
   parameter `ldcuTheta = 13 / 10`, componentwise generalized minmod slopes `eulerSlope1D`,
   piecewise-linear cell reconstruction `piecewiseLinear1D` over `cellIndex`, interface edge limits
   `ldcuLeft1D`/`ldcuRight1D`, exact `cellAverageInt` preservation, and density range/positivity
   preservation for $\theta \in [0, 2]$.
4. **Old vs. modified piecewise-constant subcell interpolant and integral conservation
   (Eqs. (2.1)–(2.5))**:
   moving wave-fan endpoints (`leftWavePt`, `rightWavePt`, `splitPt`), single-interface two-state
   interpolant `subcellInterp1D` (Eq. (2.4) and OLD $\tilde{u} = 0$ specialization
   Eq. (2.2)), global intermediate interpolant `globalInterp1D` (Eq. (2.1)), and exact
   Bochner `intervalIntegral` conservation equivalence (Eqs. (2.5) and (2.3)).
5. **Subcell algebraic solver and maximal-jump density projection (Eqs. (2.6)–(2.10))**:
   bidirectional equivalence of the 5-equation system Eqs. (2.6)–(2.7) with explicit
   subcell momentum/energy formulas Eq. (2.8) (together with exact velocity continuity and exact
   pressure invariance), explicit `minmod`-limited subcell jumps Eq. (2.9) and conservative
   subcell states Eq. (2.10), extremum reduction, no-new-extrema bounds, sharp directional
   maximal-jump optimality, invariant-domain preservation on
   `CompressibleEuler.eulerAdmissibleSet 1`, and a concrete asymmetric-speed air ($\gamma = 7 / 5$,
   $u = 2$) witness separating NEW from OLD.

## Main declarations

- `Papers.arxiv_2405_07620`: `Is1DConservationLaw`, `is1DConservationLaw_def`,
  `is1DConservationLaw_iff`, `is1DConservationLaw_const`,
  `is1DConservationLaw_linear_advection`, `not_is1DConservationLaw_mismatch`, `mkEuler1D`,
  `mkEuler1D_def`, `mkEuler1D_eta`, `eulerState1D_ext`, `norm_sq_euclideanSpace_fin_one`,
  `eulerPressureOfCons_mkEuler1D`, `eulerPressureOfCons_1d_primitive`,
  `mem_eulerAdmissibleSet_1d_iff`, `eulerFlux1D`, `eulerFlux1D_mkEuler1D_primitive`, `ldcuTheta`,
  `eulerSlope1D`, `piecewiseLinear1D`, `ldcuLeft1D`, `ldcuRight1D`,
  `cellAverageInt_piecewiseLinear1D`, `ldcuLeft1D_fst_mem_uIcc`, `ldcuRight1D_fst_mem_uIcc`,
  `leftWavePt`, `rightWavePt`, `splitPt`, `subcellInterp1D`, `globalInterp1D`,
  `subcellInterp1D_zero_eq`, `intervalIntegral_subcellInterp1D`,
  `intervalIntegral_globalInterp1D_waveFan`, `globalInterp1D_conservation_iff`,
  `subcellConservation1D_zero_eq`, `euler_subcell_system_iff`,
  `minmod_eq_half_sign_mul_min_abs`, `subcellSlopeMinus1D`, `subcellSlopePlus1D`,
  `subcellDelta1D`, `subcellRhoL1D`, `subcellRhoR1D`, `subcellMomL1D`, `subcellMomR1D`,
  `subcellEnergyL1D`, `subcellEnergyR1D`, `subcellStateL1D`, `subcellStateR1D`,
  `subcellState1D_conservation`, `subcellState1D_velocity_eq`, `subcellState1D_pressure_eq`,
  `subcellState1D_eq_of_extremum`, `subcellRhoL1D_mem_uIcc`, `subcellRhoR1D_mem_uIcc`,
  `subcellRhoL1D_mem_range`, `subcellRhoR1D_mem_range`, `subcellRhoJump_max_of_le`,
  `subcellRhoJump_min_of_ge`, `subcellState1D_admissible`,
  `air_asymmetric_contact_subcell_witness`, `subcellRhoR1D_new_ne_old_air`.

## Source correspondence

- `CKX_Ustar.tex`:
  - Eq. (1.1): `Is1DConservationLaw`.
  - Section 2 ($\theta = 1.3$): `ldcuTheta`, `eulerSlope1D`, `piecewiseLinear1D`,
    `ldcuLeft1D`, `ldcuRight1D`, `cellAverageInt_piecewiseLinear1D`.
  - Eqs. (2.1)–(2.5):
    `leftWavePt`, `rightWavePt`, `splitPt`, `subcellInterp1D`, `globalInterp1D`,
    `subcellInterp1D_zero_eq`, `intervalIntegral_globalInterp1D_waveFan`,
    `globalInterp1D_conservation_iff`, `subcellConservation1D_zero_eq`.
  - Section 2.2 (Eqs. (2.6)–(2.8)): `mkEuler1D`, `eulerFlux1D`,
    `eulerFlux1D_mkEuler1D_primitive`, `euler_subcell_system_iff`.
  - Eqs. (2.9)–(2.10): `minmod_eq_half_sign_mul_min_abs`, `subcellSlopeMinus1D`,
    `subcellSlopePlus1D`, `subcellDelta1D`, `subcellRhoL1D`, `subcellRhoR1D`, `subcellStateL1D`,
    `subcellStateR1D`, `subcellState1D_conservation`, `subcellState1D_velocity_eq`,
    `subcellState1D_pressure_eq`, `subcellState1D_eq_of_extremum`, `subcellRhoL1D_mem_uIcc`,
    `subcellRhoR1D_mem_uIcc`, `subcellRhoJump_max_of_le`, `subcellRhoJump_min_of_ge`,
    `subcellState1D_admissible`.

## Formalization notes

Minor typographical notes in `CKX_Ustar.tex` (documented in `README.md#formalization-notes`):
- Lines 288 and 290 (Eq. (2.8)): print $\rho^{\mathrm{int}}_{j+1/2}$ without the cell-average
  overbar $\bar{\rho}^{\mathrm{int}}_{j+1/2}$.
- Line 308: prints $\rho^{\mathrm{int}}_{j+1/2,\ell}$ twice instead of
  $\rho^{\mathrm{int}}_{j+1/2,\ell}$ and $\rho^{\mathrm{int}}_{j+1/2,r}$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07620

open MeasureTheory NumericalAnalysis.FiniteVolume CompressibleEuler

/-! ### Auxiliary Measure and Integral Helpers -/

section Helpers

private lemma volume_ae_mem_Ioo_of_le {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
  have hae : ∀ᵐ x : ℝ, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
  filter_upwards [hae] with x hx hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

private lemma intervalIntegrable_and_integral_const_of_eqOn_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} {c : E}
    (h : ∀ x ∈ Set.Ioo a b, f x = c) :
    IntervalIntegrable f MeasureTheory.volume a b ∧ ∫ x in a..b, f x = (b - a) • c := by
  have hcon : ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → c = f x := by
    filter_upwards [volume_ae_mem_Ioo_of_le hab] with x hx hmem
    exact (h x (hx hmem)).symm
  have hi : IntervalIntegrable f MeasureTheory.volume a b :=
    (intervalIntegrable_const (c := c) (μ := MeasureTheory.volume) (a := a) (b := b)).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hcon)
  have hint : ∫ x in a..b, f x = (b - a) • c := by
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [volume_ae_mem_Ioo_of_le hab] with x hx hmem
      exact h x (hx hmem)), intervalIntegral.integral_const]
  exact ⟨hi, hint⟩

private lemma intervalIntegral_centered_linear_vec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (dx : ℝ) (j : ℤ) (u s : E) :
    ∫ x in cellLeftEdge dx j..cellRightEdge dx j, (u + (x - cellCenter dx j) • s) =
      dx • u := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ u) MeasureTheory.volume
      (cellLeftEdge dx j) (cellRightEdge dx j) := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (x - cellCenter dx j) • s) MeasureTheory.volume
      (cellLeftEdge dx j) (cellRightEdge dx j) :=
    ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable _ _
  have hcent : ∫ x in cellLeftEdge dx j..cellRightEdge dx j, (x - cellCenter dx j) = 0 := by
    rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) (cellCenter dx j)]
    have hL : cellLeftEdge dx j - cellCenter dx j = -(dx / 2) := by
      rw [cellLeftEdge_def, cellCenter_def]; ring
    have hR : cellRightEdge dx j - cellCenter dx j = dx / 2 := by
      rw [cellRightEdge_def, cellCenter_def]; ring
    rw [hL, hR]
    have hsym : ∫ t in -(dx / 2)..(dx / 2), t = -∫ t in -(dx / 2)..(dx / 2), t := by
      calc ∫ t in -(dx / 2)..(dx / 2), t
          = ∫ t in -(dx / 2)..(dx / 2), -(-t) := by simp
        _ = -∫ t in -(dx / 2)..(dx / 2), (-t) := intervalIntegral.integral_neg
        _ = -∫ t in -(dx / 2)..(dx / 2), t := by
            rw [intervalIntegral.integral_comp_neg (fun t : ℝ ↦ t), neg_neg]
    linarith
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    cellRightEdge_sub_cellLeftEdge, intervalIntegral.integral_smul_const, hcent, zero_smul,
    add_zero]

end Helpers

/-! ### 1. One-Dimensional Hyperbolic Conservation Laws (`\label{1.1}`) -/

section ConservationLaw1D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical one-dimensional hyperbolic conservation law
$\mathbf{U}_t + \mathbf{F}(\mathbf{U})_x = \mathbf{0}$ on a space-time region
$S \subseteq \mathbb{R} \times \mathbb{R}$ (`\label{1.1}`). -/
def Is1DConservationLaw (F : E → E) (U : ℝ → ℝ → E) (S : Set (ℝ × ℝ)) : Prop :=
  ∀ x t : ℝ, (x, t) ∈ S →
    ∃ Ut Fx : E,
      HasDerivAt (fun τ ↦ U x τ) Ut t ∧
        HasDerivAt (fun ξ ↦ F (U ξ t)) Fx x ∧
        Ut + Fx = 0

/-- Definitional unfolding of `Is1DConservationLaw`. -/
theorem is1DConservationLaw_def (F : E → E) (U : ℝ → ℝ → E) (S : Set (ℝ × ℝ)) :
    Is1DConservationLaw F U S ↔
      ∀ x t : ℝ, (x, t) ∈ S →
        ∃ Ut Fx : E,
          HasDerivAt (fun τ ↦ U x τ) Ut t ∧
            HasDerivAt (fun ξ ↦ F (U ξ t)) Fx x ∧
            Ut + Fx = 0 := Iff.rfl

/-- Characterization of `Is1DConservationLaw`. -/
@[simp, grind =]
theorem is1DConservationLaw_iff (F : E → E) (U : ℝ → ℝ → E) (S : Set (ℝ × ℝ)) :
    Is1DConservationLaw F U S ↔
      ∀ x t : ℝ, (x, t) ∈ S →
        ∃ Ut Fx : E,
          HasDerivAt (fun τ ↦ U x τ) Ut t ∧
            HasDerivAt (fun ξ ↦ F (U ξ t)) Fx x ∧
            Ut + Fx = 0 := Iff.rfl

/-- Non-vacuity witness: every constant space-time state satisfies `Is1DConservationLaw`. -/
theorem is1DConservationLaw_const (F : E → E) (U₀ : E) (S : Set (ℝ × ℝ)) :
    Is1DConservationLaw F (fun _ _ ↦ U₀) S := fun x t _ ↦
  ⟨0, 0, hasDerivAt_const t U₀, hasDerivAt_const x (F U₀), add_zero 0⟩

/-- Linear advection traveling waves $U(x, t) = \varphi(x - c t)$ satisfy `\label{1.1}` for the
linear flux $F(u) = c\,u$ whenever $\varphi : \mathbb{R} \to E$ is everywhere differentiable. -/
theorem is1DConservationLaw_linear_advection (c : ℝ) {φ : ℝ → E}
    (hφ : ∀ s : ℝ, ∃ dφ : E, HasDerivAt φ dφ s) (S : Set (ℝ × ℝ)) :
    Is1DConservationLaw (fun u ↦ c • u) (fun x t ↦ φ (x - c * t)) S := by
  intro x t _
  rcases hφ (x - c * t) with ⟨dφ, hdφ⟩
  refine ⟨(-c) • dφ, c • dφ, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun τ ↦ x - c * τ) (-c) t := by
      have h : HasDerivAt (fun τ ↦ x - c * τ) (-(c * 1)) t :=
        ((hasDerivAt_id t).const_mul c).const_sub x
      simpa using h
    exact hdφ.scomp t hlin
  · have hlin : HasDerivAt (fun ξ ↦ ξ - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have hx : HasDerivAt (fun ξ ↦ φ (ξ - c * t)) ((1 : ℝ) • dφ) x := hdφ.scomp x hlin
    exact ((hx.const_smul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  · rw [neg_smul, neg_add_cancel]

/-- Non-tautology witness: $U(x, t) = t$ with zero flux violates `Is1DConservationLaw`. -/
theorem not_is1DConservationLaw_mismatch :
    ¬ Is1DConservationLaw (fun _ : ℝ ↦ (0 : ℝ)) (fun _ t ↦ t) Set.univ := by
  intro h
  rcases h 0 0 (Set.mem_univ (0, 0)) with ⟨Ut, Fx, ht, hx, hsum⟩
  have hut : Ut = 1 := ht.unique (hasDerivAt_id (0 : ℝ))
  have hfx : Fx = 0 := hx.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  linarith

end ConservationLaw1D

/-! ### 2. Canonical 1-D Ideal-Gas Compressible Euler Carrier (`\S 2.2`) -/

section EulerCarrier1D

/-- Canonical constructor for 1-D conservative Euler states $(\rho, m, E)$ in
`ℝ × EuclideanSpace ℝ (Fin 1) × ℝ`. -/
def mkEuler1D (ρ m E : ℝ) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  (ρ, WithLp.toLp 2 (fun _ : Fin 1 ↦ m), E)

/-- Definitional unfolding of `mkEuler1D`. -/
theorem mkEuler1D_def (ρ m E : ℝ) :
    mkEuler1D ρ m E = (ρ, WithLp.toLp 2 (fun _ : Fin 1 ↦ m), E) := rfl

@[simp, grind =]
theorem mkEuler1D_fst (ρ m E : ℝ) : (mkEuler1D ρ m E).1 = ρ := rfl

@[simp, grind =]
theorem mkEuler1D_momentum_apply (ρ m E : ℝ) (i : Fin 1) : (mkEuler1D ρ m E).2.1 i = m := rfl

@[simp, grind =]
theorem mkEuler1D_energy (ρ m E : ℝ) : (mkEuler1D ρ m E).2.2 = E := rfl

/-- Eta expansion for 1-D conservative Euler states via `mkEuler1D`. -/
theorem mkEuler1D_eta (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    mkEuler1D U.1 (U.2.1 0) U.2.2 = U := by
  rcases U with ⟨ρ, m, E⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i
  rw [Fin.eq_zero i]
  rfl

/-- Extensionality for 1-D conservative Euler states in `ℝ × EuclideanSpace ℝ (Fin 1) × ℝ`. -/
theorem eulerState1D_ext {U V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (h1 : U.1 = V.1) (hm : U.2.1 0 = V.2.1 0) (h2 : U.2.2 = V.2.2) : U = V := by
  rw [← mkEuler1D_eta U, ← mkEuler1D_eta V, h1, hm, h2]

@[simp, grind =]
theorem mkEuler1D_add (ρ₁ m₁ E₁ ρ₂ m₂ E₂ : ℝ) :
    mkEuler1D ρ₁ m₁ E₁ + mkEuler1D ρ₂ m₂ E₂ = mkEuler1D (ρ₁ + ρ₂) (m₁ + m₂) (E₁ + E₂) :=
  eulerState1D_ext rfl rfl rfl

@[simp, grind =]
theorem mkEuler1D_smul (c ρ m E : ℝ) :
    c • mkEuler1D ρ m E = mkEuler1D (c * ρ) (c * m) (c * E) :=
  eulerState1D_ext rfl rfl rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 1)` equals the square of entry `0`. -/
theorem norm_sq_euclideanSpace_fin_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

/-- Polytropic pressure of `mkEuler1D ρ m E`. -/
theorem eulerPressureOfCons_mkEuler1D (γ ρ m E : ℝ) :
    eulerPressureOfCons γ (mkEuler1D ρ m E) = (γ - 1) * (E - m ^ 2 / (2 * ρ)) := by
  rw [eulerPressureOfCons_def, mkEuler1D_fst, mkEuler1D_energy, norm_sq_euclideanSpace_fin_one,
    mkEuler1D_momentum_apply]

/-- Primitive-variable form $p = (\gamma - 1)(E - \frac{1}{2}\rho u^2)$ of 1-D pressure when
$\rho \ne 0$. -/
theorem eulerPressureOfCons_1d_primitive (γ : ℝ) {ρ u E : ℝ} (hρ : ρ ≠ 0) :
    eulerPressureOfCons γ (mkEuler1D ρ (ρ * u) E) = (γ - 1) * (E - (1 / 2 : ℝ) * ρ * u ^ 2) := by
  rw [eulerPressureOfCons_mkEuler1D]
  have hkin : (ρ * u) ^ 2 / (2 * ρ) = (1 / 2 : ℝ) * ρ * u ^ 2 := by
    field_simp [hρ]
  rw [hkin]

/-- Equivalence characterization for physical admissibility
`mkEuler1D ρ m E ∈ eulerAdmissibleSet 1`. -/
theorem mem_eulerAdmissibleSet_1d_iff (ρ m E : ℝ) :
    mkEuler1D ρ m E ∈ eulerAdmissibleSet 1 ↔ 0 < ρ ∧ 0 < E - m ^ 2 / (2 * ρ) := by
  rw [mem_eulerAdmissibleSet_iff, mkEuler1D_fst, mkEuler1D_energy, norm_sq_euclideanSpace_fin_one,
    mkEuler1D_momentum_apply]

/-- Canonical 1-D Euler flux $\mathbf{F}(\mathbf{U}) = (\rho u, \rho u^2 + p, u(E + p))^\top$ as
the `d = 1` specialization of `CompressibleEuler.eulerFlux γ 0`. -/
def eulerFlux1D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  eulerFlux γ 0 U

/-- Definitional unfolding of `eulerFlux1D`. -/
theorem eulerFlux1D_def (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    eulerFlux1D γ U = eulerFlux γ 0 U := rfl

@[simp, grind =]
theorem eulerFlux1D_fst (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (eulerFlux1D γ U).1 = U.2.1 0 := eulerFlux_fst γ 0 U

@[simp, grind =]
theorem eulerFlux1D_momentum_apply (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (eulerFlux1D γ U).2.1 0 = (U.2.1 0) ^ 2 / U.1 + eulerPressureOfCons γ U := by
  rw [eulerFlux1D_def, eulerFlux_momentum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
  ring

@[simp, grind =]
theorem eulerFlux1D_energy (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (eulerFlux1D γ U).2.2 = (U.2.2 + eulerPressureOfCons γ U) * (U.2.1 0 / U.1) :=
  eulerFlux_energy γ 0 U

/-- Primitive-variable form $\mathbf{F}(\rho, \rho u, E) = (\rho u, \rho u^2 + p, u(E + p))^\top$
matching Section 2.2 whenever $\rho \ne 0$. -/
theorem eulerFlux1D_mkEuler1D_primitive (γ : ℝ) {ρ u E : ℝ} (hρ : ρ ≠ 0) :
    eulerFlux1D γ (mkEuler1D ρ (ρ * u) E) =
      mkEuler1D (ρ * u) (ρ * u ^ 2 + eulerPressureOfCons γ (mkEuler1D ρ (ρ * u) E))
        (u * (E + eulerPressureOfCons γ (mkEuler1D ρ (ρ * u) E))) := by
  refine eulerState1D_ext ?_ ?_ ?_
  · rw [eulerFlux1D_fst, mkEuler1D_momentum_apply, mkEuler1D_fst]
  · rw [eulerFlux1D_momentum_apply, mkEuler1D_fst, mkEuler1D_momentum_apply,
      mkEuler1D_momentum_apply]
    field_simp [hρ]
  · rw [eulerFlux1D_energy, mkEuler1D_energy, mkEuler1D_fst, mkEuler1D_momentum_apply,
      mkEuler1D_energy]
    field_simp [hρ]

end EulerCarrier1D

/-! ### 3. Generalized $\theta$-Minmod 1-D Reconstruction (`\S 2`, $\theta = 1.3$) -/

section Reconstruction1D

/-- Generalized minmod parameter $\theta = 1.3$ used in the numerical experiments (`\S 2`). -/
def ldcuTheta : ℝ := 13 / 10

/-- Definitional unfolding of `ldcuTheta`. -/
theorem ldcuTheta_def : ldcuTheta = 13 / 10 := rfl

theorem zero_le_ldcuTheta : 0 ≤ ldcuTheta := by rw [ldcuTheta_def]; norm_num
theorem one_le_ldcuTheta : 1 ≤ ldcuTheta := by rw [ldcuTheta_def]; norm_num
theorem ldcuTheta_le_two : ldcuTheta ≤ 2 := by rw [ldcuTheta_def]; norm_num

/-- Componentwise generalized $\theta$-minmod cell slope $(\mathbf{U}_x)_j$ on a uniform 1-D mesh
of cell width `dx`. -/
def eulerSlope1D (θ dx : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  mkEuler1D
    (genMinmodSlope θ dx (U (j - 1)).1 (U j).1 (U (j + 1)).1)
    (genMinmodSlope θ dx ((U (j - 1)).2.1 0) ((U j).2.1 0) ((U (j + 1)).2.1 0))
    (genMinmodSlope θ dx (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2)

/-- Definitional unfolding of `eulerSlope1D`. -/
theorem eulerSlope1D_def (θ dx : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    eulerSlope1D θ dx U j =
      mkEuler1D
        (genMinmodSlope θ dx (U (j - 1)).1 (U j).1 (U (j + 1)).1)
        (genMinmodSlope θ dx ((U (j - 1)).2.1 0) ((U j).2.1 0) ((U (j + 1)).2.1 0))
        (genMinmodSlope θ dx (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2) := rfl

/-- Second-order piecewise linear interpolant
$\sum_j [\bar{\mathbf{U}}_j + (\mathbf{U}_x)_j (x - x_j)] \mathcal{X}_{C_j}(x)$ on $\mathbb{R}$. -/
def piecewiseLinear1D (dx θ : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (x : ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  let j := cellIndex dx x
  U j + (x - cellCenter dx j) • eulerSlope1D θ dx U j

/-- Definitional unfolding of `piecewiseLinear1D`. -/
theorem piecewiseLinear1D_def (dx θ : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (x : ℝ) :
    piecewiseLinear1D dx θ U x =
      U (cellIndex dx x) + (x - cellCenter dx (cellIndex dx x)) •
        eulerSlope1D θ dx U (cellIndex dx x) := rfl

/-- On any uniform mesh $\Delta x > 0$, `piecewiseLinear1D` preserves every cell average $\bar{U}_j$
under `cellAverageInt`. -/
theorem cellAverageInt_piecewiseLinear1D {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    cellAverageInt dx (piecewiseLinear1D dx θ U) j = U j := by
  have heq : ∀ x ∈ Set.Ioo (cellLeftEdge dx j) (cellRightEdge dx j),
      piecewiseLinear1D dx θ U x = U j + (x - cellCenter dx j) • eulerSlope1D θ dx U j := by
    intro x hx
    have hidx : cellIndex dx x = j := by
      symm; exact eq_cellIndex_of_isCellIndex hdx ((isCellIndex_iff dx x j).mpr ⟨hx.1.le, hx.2⟩)
    rw [piecewiseLinear1D_def, hidx]
  have hle : cellLeftEdge dx j ≤ cellRightEdge dx j := (cellLeftEdge_lt_cellRightEdge hdx j).le
  have hint_eq : ∫ x in cellLeftEdge dx j..cellRightEdge dx j, piecewiseLinear1D dx θ U x =
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        (U j + (x - cellCenter dx j) • eulerSlope1D θ dx U j) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume_ae_mem_Ioo_of_le hle] with x hx hmem
    exact heq x (hx hmem)
  rw [cellAverageInt_def, hint_eq, intervalIntegral_centered_linear_vec, smul_smul,
    inv_mul_cancel₀ hdx.ne', one_smul]

/-- Generalized-minmod interface limit $\mathbf{U}_{j+1/2}^-$ from the left cell $C_j$. -/
def ldcuLeft1D (θ : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  mkEuler1D
    (genMusclRightMinus θ (U (j - 1)).1 (U j).1 (U (j + 1)).1)
    (genMusclRightMinus θ ((U (j - 1)).2.1 0) ((U j).2.1 0) ((U (j + 1)).2.1 0))
    (genMusclRightMinus θ (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2)

/-- Generalized-minmod interface limit $\mathbf{U}_{j+1/2}^+$ from the right cell $C_{j+1}$. -/
def ldcuRight1D (θ : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  mkEuler1D
    (genMusclLeftPlus θ (U j).1 (U (j + 1)).1 (U (j + 2)).1)
    (genMusclLeftPlus θ ((U j).2.1 0) ((U (j + 1)).2.1 0) ((U (j + 2)).2.1 0))
    (genMusclLeftPlus θ (U j).2.2 (U (j + 1)).2.2 (U (j + 2)).2.2)

/-- Definitional unfolding of `ldcuLeft1D`. -/
theorem ldcuLeft1D_def (θ : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ldcuLeft1D θ U j =
      mkEuler1D
        (genMusclRightMinus θ (U (j - 1)).1 (U j).1 (U (j + 1)).1)
        (genMusclRightMinus θ ((U (j - 1)).2.1 0) ((U j).2.1 0) ((U (j + 1)).2.1 0))
        (genMusclRightMinus θ (U (j - 1)).2.2 (U j).2.2 (U (j + 1)).2.2) := rfl

/-- Definitional unfolding of `ldcuRight1D`. -/
theorem ldcuRight1D_def (θ : ℝ) (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ldcuRight1D θ U j =
      mkEuler1D
        (genMusclLeftPlus θ (U j).1 (U (j + 1)).1 (U (j + 2)).1)
        (genMusclLeftPlus θ ((U j).2.1 0) ((U (j + 1)).2.1 0) ((U (j + 2)).2.1 0))
        (genMusclLeftPlus θ (U j).2.2 (U (j + 1)).2.2 (U (j + 2)).2.2) := rfl

/-- `ldcuLeft1D` equals the right-edge limit $\bar{\mathbf{U}}_j + \frac{\Delta x}{2}
(\mathbf{U}_x)_j$ of the cell-centered linear polynomial on $C_j$ for $\Delta x > 0$. -/
theorem ldcuLeft1D_eq_linear {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ldcuLeft1D θ U j = U j + (dx / 2) • eulerSlope1D θ dx U j := by
  rw [ldcuLeft1D_def, eulerSlope1D_def]
  refine eulerState1D_ext ?_ ?_ ?_
  · rw [mkEuler1D_fst]; change _ = (U j).1 + dx / 2 * _
    rw [genMusclRightMinus_def, ← dx_mul_genMinmodSlope hdx, mkEuler1D_fst]; ring
  · rw [mkEuler1D_momentum_apply]; change _ = (U j).2.1 0 + dx / 2 * _
    rw [genMusclRightMinus_def, ← dx_mul_genMinmodSlope hdx]; simp [mkEuler1D]; ring
  · rw [mkEuler1D_energy]; change _ = (U j).2.2 + dx / 2 * _
    rw [genMusclRightMinus_def, ← dx_mul_genMinmodSlope hdx, mkEuler1D_energy]; ring

/-- `ldcuRight1D` equals the left-edge limit $\bar{\mathbf{U}}_{j+1} - \frac{\Delta x}{2}
(\mathbf{U}_x)_{j+1}$ of the cell-centered linear polynomial on $C_{j+1}$ for $\Delta x > 0$. -/
theorem ldcuRight1D_eq_linear {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    ldcuRight1D θ U j = U (j + 1) - (dx / 2) • eulerSlope1D θ dx U (j + 1) := by
  rw [ldcuRight1D_def, eulerSlope1D_def, add_sub_cancel_right,
    show (j + 1 + 1 : ℤ) = j + 2 by ring]
  refine eulerState1D_ext ?_ ?_ ?_
  · rw [mkEuler1D_fst]; change _ = (U (j + 1)).1 - dx / 2 * _
    rw [genMusclLeftPlus_def, ← dx_mul_genMinmodSlope hdx, mkEuler1D_fst]; ring
  · rw [mkEuler1D_momentum_apply]; change _ = (U (j + 1)).2.1 0 - dx / 2 * _
    rw [genMusclLeftPlus_def, ← dx_mul_genMinmodSlope hdx]; simp [mkEuler1D]; ring
  · rw [mkEuler1D_energy]; change _ = (U (j + 1)).2.2 - dx / 2 * _
    rw [genMusclLeftPlus_def, ← dx_mul_genMinmodSlope hdx, mkEuler1D_energy]; ring

/-- Neighbor-range preservation for the reconstructed density component in `ldcuLeft1D` when
$\theta \in [0, 2]$ (including $\theta = 1.3$). -/
theorem ldcuLeft1D_fst_mem_uIcc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    (ldcuLeft1D θ U j).1 ∈ Set.uIcc (U j).1 (U (j + 1)).1 := by
  have hm := genMusclRightMinus_mem_Icc hθ0 hθ2 (U (j - 1)).1 (U j).1 (U (j + 1)).1
  rw [ldcuLeft1D_def, mkEuler1D_fst, Set.mem_uIcc]
  rcases le_total (U j).1 (U (j + 1)).1 with h | h
  · rw [min_eq_left h, max_eq_right h] at hm; exact Or.inl hm
  · rw [min_eq_right h, max_eq_left h] at hm; exact Or.inr hm

/-- Neighbor-range preservation for the reconstructed density component in `ldcuRight1D` when
$\theta \in [0, 2]$ (including $\theta = 1.3$). -/
theorem ldcuRight1D_fst_mem_uIcc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) (j : ℤ) :
    (ldcuRight1D θ U j).1 ∈ Set.uIcc (U j).1 (U (j + 1)).1 := by
  have hm := genMusclLeftPlus_mem_Icc hθ0 hθ2 (U j).1 (U (j + 1)).1 (U (j + 2)).1
  rw [ldcuRight1D_def, mkEuler1D_fst, Set.mem_uIcc]
  rcases le_total (U j).1 (U (j + 1)).1 with h | h
  · rw [min_eq_left h, max_eq_right h] at hm; exact Or.inl hm
  · rw [min_eq_right h, max_eq_left h] at hm; exact Or.inr hm

/-- Positivity of reconstructed interface densities at $\theta = \mathrm{ldcuTheta} = 13 / 10$. -/
theorem ldcu_density_pos_of_pos (U : ℤ → ℝ × EuclideanSpace ℝ (Fin 1) × ℝ)
    (hpos : ∀ i : ℤ, 0 < (U i).1) (j : ℤ) :
    0 < (ldcuLeft1D ldcuTheta U j).1 ∧ 0 < (ldcuRight1D ldcuTheta U j).1 := by
  have hL := ldcuLeft1D_fst_mem_uIcc zero_le_ldcuTheta ldcuTheta_le_two U j
  have hR := ldcuRight1D_fst_mem_uIcc zero_le_ldcuTheta ldcuTheta_le_two U j
  rw [Set.mem_uIcc] at hL hR
  constructor
  · rcases hL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hpos _).trans_le h1
  · rcases hR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hpos _).trans_le h1

end Reconstruction1D

/-! ### 4. Modified Subcell Interpolant and Integral Conservation (`\label{2.2.4}`–`2.2.7`) -/

section SubcellInterpolant1D

variable {E : Type*}

/-- Left edge $x_{j+1/2,\ell}^n = x_{j+1/2} + a_{j+1/2}^- \Delta t^n$ of the wave-fan interval. -/
def leftWavePt (xFace aMinus dt : ℝ) : ℝ := xFace + aMinus * dt

/-- Right edge $x_{j+1/2,r}^n = x_{j+1/2} + a_{j+1/2}^+ \Delta t^n$ of the wave-fan interval. -/
def rightWavePt (xFace aPlus dt : ℝ) : ℝ := xFace + aPlus * dt

/-- Shifted subcell contact interface $\widetilde x_{j+1/2} = x_{j+1/2} + \widetilde u_{j+1/2}
\Delta t^n$. -/
def splitPt (xFace uTilde dt : ℝ) : ℝ := xFace + uTilde * dt

theorem leftWavePt_def (xFace aMinus dt : ℝ) : leftWavePt xFace aMinus dt = xFace + aMinus * dt :=
  rfl
theorem rightWavePt_def (xFace aPlus dt : ℝ) : rightWavePt xFace aPlus dt = xFace + aPlus * dt :=
  rfl
theorem splitPt_def (xFace uTilde dt : ℝ) : splitPt xFace uTilde dt = xFace + uTilde * dt := rfl

/-- Modified two-state piecewise-constant subcell interpolant (`\label{2.2.6}`): takes `UL` for
$x < x_{\mathrm{face}} + \widetilde u\,\Delta t$ and `UR` for
$x > x_{\mathrm{face}} + \widetilde u\,\Delta t$. -/
def subcellInterp1D (xFace uTilde dt : ℝ) (UL UR : E) (x : ℝ) : E :=
  if x < splitPt xFace uTilde dt then UL else UR

/-- Definitional unfolding of `subcellInterp1D`. -/
theorem subcellInterp1D_def (xFace uTilde dt : ℝ) (UL UR : E) (x : ℝ) :
    subcellInterp1D xFace uTilde dt UL UR x =
      if x < splitPt xFace uTilde dt then UL else UR := rfl

/-- Specialization at $\widetilde u = 0$ recovers the original unshifted subcell interpolant
(`\label{2.2.5}`). -/
theorem subcellInterp1D_zero_eq (xFace dt : ℝ) (UL UR : E) (x : ℝ) :
    subcellInterp1D xFace 0 dt UL UR x = if x < xFace then UL else UR := by
  rw [subcellInterp1D_def, splitPt_def, zero_mul, add_zero]

/-- Global intermediate piecewise-constant interpolant (`\label{2.2.4}`) on $\mathbb{R}$,
combining nonsmooth wave-fan interpolants `subcellInterp1D` over
$[x_{j+1/2,\ell}, x_{j+1/2,r}]$ and smooth cell averages `UIntC j` over
$[x_{j-1/2,r}, x_{j+1/2,\ell}]$. -/
noncomputable def globalInterp1D (dx dt : ℝ) (aMinus aPlus uTilde : ℤ → ℝ)
    (UIntC UL UR : ℤ → E) (x : ℝ) : E :=
  let j := cellIndex dx x
  if x < rightWavePt (cellLeftEdge dx j) (aPlus (j - 1)) dt then
    subcellInterp1D (cellLeftEdge dx j) (uTilde (j - 1)) dt (UL (j - 1)) (UR (j - 1)) x
  else if x < leftWavePt (cellRightEdge dx j) (aMinus j) dt then UIntC j
  else subcellInterp1D (cellRightEdge dx j) (uTilde j) dt (UL j) (UR j) x

/-- Definitional unfolding of `globalInterp1D`. -/
theorem globalInterp1D_def (dx dt : ℝ) (aMinus aPlus uTilde : ℤ → ℝ) (UIntC UL UR : ℤ → E)
    (x : ℝ) :
    globalInterp1D dx dt aMinus aPlus uTilde UIntC UL UR x =
      if x < rightWavePt (cellLeftEdge dx (cellIndex dx x)) (aPlus (cellIndex dx x - 1)) dt then
        subcellInterp1D (cellLeftEdge dx (cellIndex dx x)) (uTilde (cellIndex dx x - 1)) dt
          (UL (cellIndex dx x - 1)) (UR (cellIndex dx x - 1)) x
      else if x < leftWavePt (cellRightEdge dx (cellIndex dx x)) (aMinus (cellIndex dx x)) dt then
        UIntC (cellIndex dx x)
      else subcellInterp1D (cellRightEdge dx (cellIndex dx x)) (uTilde (cellIndex dx x)) dt
        (UL (cellIndex dx x)) (UR (cellIndex dx x)) x := rfl

/-- Restriction of `globalInterp1D` to $[x_{j+1/2,\ell}, x_{j+1/2,r})$ agrees pointwise with
`subcellInterp1D` at face $j + 1/2$ under standard wave-speed ordering and non-overlapping CFL. -/
theorem globalInterp1D_eq_subcellInterp1D_on_waveFan {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {aMinus aPlus uTilde : ℤ → ℝ} (haMinus : ∀ i : ℤ, aMinus i ≤ 0)
    (haPlus : ∀ i : ℤ, 0 ≤ aPlus i) {j : ℤ}
    (hcflL : dt * (aPlus (j - 1) - aMinus j) ≤ dx)
    (hcflR : dt * (aPlus j - aMinus (j + 1)) ≤ dx)
    (UIntC UL UR : ℤ → E) {x : ℝ}
    (hxL : leftWavePt (cellRightEdge dx j) (aMinus j) dt ≤ x)
    (hxR : x < rightWavePt (cellRightEdge dx j) (aPlus j) dt) :
    globalInterp1D dx dt aMinus aPlus uTilde UIntC UL UR x =
      subcellInterp1D (cellRightEdge dx j) (uTilde j) dt (UL j) (UR j) x := by
  have hxLeft_bound : cellLeftEdge dx j + aPlus (j - 1) * dt ≤
      cellRightEdge dx j + aMinus j * dt := by
    have hsub := cellRightEdge_sub_cellLeftEdge dx j; nlinarith
  have hxRight_bound : cellRightEdge dx j + aPlus j * dt ≤
      cellRightEdge dx (j + 1) + aMinus (j + 1) * dt := by
    have hsub := cellRightEdge_sub_cellLeftEdge dx (j + 1)
    rw [← cellRightEdge_eq_succ_cellLeftEdge] at hsub
    nlinarith
  by_cases hface : x < cellRightEdge dx j
  · have hmem : IsCellIndex dx x j := (isCellIndex_iff dx x j).mpr ⟨by
      have := mul_nonneg hdt (haPlus (j - 1)); linarith [leftWavePt_def (cellRightEdge dx j)
        (aMinus j) dt], hface⟩
    have hidx : cellIndex dx x = j := (eq_cellIndex_of_isCellIndex hdx hmem).symm
    have hnotL : ¬ x < rightWavePt (cellLeftEdge dx j) (aPlus (j - 1)) dt := by
      rw [rightWavePt_def]; rw [leftWavePt_def] at hxL; linarith
    have hnotM : ¬ x < leftWavePt (cellRightEdge dx j) (aMinus j) dt := not_lt.mpr hxL
    rw [globalInterp1D_def, hidx, ite_eq_right hnotL, ite_eq_right hnotM]
  · have hface_le : cellRightEdge dx j ≤ x := not_lt.mp hface
    have hmem : IsCellIndex dx x (j + 1) := (isCellIndex_iff dx x (j + 1)).mpr ⟨by
      rw [← cellRightEdge_eq_succ_cellLeftEdge]; exact hface_le, by
      rw [rightWavePt_def] at hxR; have := mul_nonpos_of_nonneg_of_nonpos hdt (haMinus (j + 1))
      linarith⟩
    have hidx : cellIndex dx x = j + 1 := (eq_cellIndex_of_isCellIndex hdx hmem).symm
    have hltL : x < rightWavePt (cellLeftEdge dx (j + 1)) (aPlus ((j + 1) - 1)) dt := by
      rw [show (j + 1 : ℤ) - 1 = j by ring, ← cellRightEdge_eq_succ_cellLeftEdge]
      exact hxR
    rw [globalInterp1D_def, hidx, ite_eq_left hltL,
      show (j + 1 : ℤ) - 1 = j by ring, ← cellRightEdge_eq_succ_cellLeftEdge]

section Integration1D

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Exact Bochner integral of `subcellInterp1D` over the wave-fan interval
$[x_{\mathrm{face}} + a^- \Delta t, x_{\mathrm{face}} + a^+ \Delta t]$ (`\label{2.2.6}`). -/
theorem intervalIntegral_subcellInterp1D (xFace : ℝ) {aMinus aPlus uTilde dt : ℝ}
    (hdt : 0 ≤ dt) (haL : aMinus ≤ uTilde) (haR : uTilde ≤ aPlus) (UL UR : E) :
    IntervalIntegrable (subcellInterp1D xFace uTilde dt UL UR) MeasureTheory.volume
        (leftWavePt xFace aMinus dt) (rightWavePt xFace aPlus dt) ∧
      ∫ x in leftWavePt xFace aMinus dt..rightWavePt xFace aPlus dt,
          subcellInterp1D xFace uTilde dt UL UR x =
        (dt * (uTilde - aMinus)) • UL + (dt * (aPlus - uTilde)) • UR := by
  have h1 := intervalIntegrable_and_integral_const_of_eqOn_Ioo
    (a := leftWavePt xFace aMinus dt) (b := splitPt xFace uTilde dt)
    (by rw [leftWavePt_def, splitPt_def]; nlinarith)
    (f := subcellInterp1D xFace uTilde dt UL UR) (c := UL)
    fun x hx ↦ by rw [subcellInterp1D_def, ite_eq_left hx.2]
  have h2 := intervalIntegrable_and_integral_const_of_eqOn_Ioo
    (a := splitPt xFace uTilde dt) (b := rightWavePt xFace aPlus dt)
    (by rw [splitPt_def, rightWavePt_def]; nlinarith)
    (f := subcellInterp1D xFace uTilde dt UL UR) (c := UR)
    fun x hx ↦ by rw [subcellInterp1D_def, ite_eq_right (not_lt.mpr hx.1.le)]
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1, h1.2, h2.2,
    leftWavePt_def, splitPt_def, rightWavePt_def]
  have d1 : xFace + uTilde * dt - (xFace + aMinus * dt) = dt * (uTilde - aMinus) := by ring
  have d2 : xFace + aPlus * dt - (xFace + uTilde * dt) = dt * (aPlus - uTilde) := by ring
  rw [d1, d2]

/-- Exact Bochner integral of `globalInterp1D` over the wave-fan interval
$[x_{j+1/2,\ell}, x_{j+1/2,r}]$ under non-overlapping CFL (`\label{2.2.4}`). -/
theorem intervalIntegral_globalInterp1D_waveFan {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    {aMinus aPlus uTilde : ℤ → ℝ} (haMinus : ∀ i : ℤ, aMinus i ≤ 0)
    (haPlus : ∀ i : ℤ, 0 ≤ aPlus i)
    (j : ℤ) (hcflL : dt * (aPlus (j - 1) - aMinus j) ≤ dx)
    (hcflR : dt * (aPlus j - aMinus (j + 1)) ≤ dx)
    (haL : aMinus j ≤ uTilde j) (haR : uTilde j ≤ aPlus j) (UIntC UL UR : ℤ → E) :
    IntervalIntegrable (globalInterp1D dx dt aMinus aPlus uTilde UIntC UL UR)
        MeasureTheory.volume
        (leftWavePt (cellRightEdge dx j) (aMinus j) dt)
        (rightWavePt (cellRightEdge dx j) (aPlus j) dt) ∧
      ∫ x in leftWavePt (cellRightEdge dx j) (aMinus j) dt..
          rightWavePt (cellRightEdge dx j) (aPlus j) dt,
          globalInterp1D dx dt aMinus aPlus uTilde UIntC UL UR x =
        (dt * (uTilde j - aMinus j)) • UL j + (dt * (aPlus j - uTilde j)) • UR j := by
  have hsub := intervalIntegral_subcellInterp1D (cellRightEdge dx j) hdt haL haR (UL j) (UR j)
  have hle : leftWavePt (cellRightEdge dx j) (aMinus j) dt ≤
      rightWavePt (cellRightEdge dx j) (aPlus j) dt := by
    rw [leftWavePt_def, rightWavePt_def]; nlinarith
  have hcon : ∀ᵐ x : ℝ,
      x ∈ Set.uIoc (leftWavePt (cellRightEdge dx j) (aMinus j) dt)
        (rightWavePt (cellRightEdge dx j) (aPlus j) dt) →
      subcellInterp1D (cellRightEdge dx j) (uTilde j) dt (UL j) (UR j) x =
        globalInterp1D dx dt aMinus aPlus uTilde UIntC UL UR x := by
    filter_upwards [volume_ae_mem_Ioo_of_le hle] with x hx hmem
    have hI := hx hmem
    exact (globalInterp1D_eq_subcellInterp1D_on_waveFan hdx hdt haMinus haPlus hcflL hcflR
      UIntC UL UR hI.1.le hI.2).symm
  refine ⟨hsub.1.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hcon), ?_⟩
  rw [intervalIntegral.integral_congr_ae (by
    filter_upwards [hcon] with x hx hmem; exact (hx hmem).symm), hsub.2]

/-- Integral conservation over $[x_{j+1/2,\ell}, x_{j+1/2,r}]$ holds if and only if the weighted
algebraic conservation relation (`\label{2.2.7}`) holds:
$(a^+_{j+1/2} - \widetilde u_{j+1/2}) \bar U^{\mathrm{int,R}}_{j+1/2} +
(\widetilde u_{j+1/2} - a^-_{j+1/2}) \bar U^{\mathrm{int,L}}_{j+1/2} =
(a^+_{j+1/2} - a^-_{j+1/2}) \bar U^{\mathrm{int}}_{j+1/2}$. -/
theorem globalInterp1D_conservation_iff {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 < dt)
    {aMinus aPlus uTilde : ℤ → ℝ} (haMinus : ∀ i : ℤ, aMinus i ≤ 0)
    (haPlus : ∀ i : ℤ, 0 ≤ aPlus i)
    (j : ℤ) (hcflL : dt * (aPlus (j - 1) - aMinus j) ≤ dx)
    (hcflR : dt * (aPlus j - aMinus (j + 1)) ≤ dx)
    (haL : aMinus j ≤ uTilde j) (haR : uTilde j ≤ aPlus j)
    (UIntC UL UR UInt : ℤ → E) :
    ∫ x in leftWavePt (cellRightEdge dx j) (aMinus j) dt..
        rightWavePt (cellRightEdge dx j) (aPlus j) dt,
        globalInterp1D dx dt aMinus aPlus uTilde UIntC UL UR x =
      (dt * (aPlus j - aMinus j)) • UInt j ↔
      (aPlus j - uTilde j) • UR j + (uTilde j - aMinus j) • UL j =
        (aPlus j - aMinus j) • UInt j := by
  have hint := (intervalIntegral_globalInterp1D_waveFan hdx hdt.le haMinus haPlus j hcflL hcflR
    haL haR UIntC UL UR).2
  rw [hint, add_comm ((dt * (uTilde j - aMinus j)) • UL j), ← smul_smul, ← smul_smul,
    ← smul_smul, ← smul_add]
  exact ⟨fun h ↦ smul_right_injective E hdt.ne' h, fun h ↦ by rw [h]⟩

end Integration1D

/-- Specializing `\label{2.2.7}` to $\widetilde u_{j+1/2} = 0$ recovers the original LDCU
conservation requirement `\label{3.0a}`:
$a^+ \bar U^R - a^- \bar U^L = (a^+ - a^-) \bar U^{\mathrm{int}}$. -/
theorem subcellConservation1D_zero_eq [AddCommGroup E] [Module ℝ E]
    (aMinus aPlus : ℝ) (UInt UL UR : E) :
    (aPlus - 0) • UR + (0 - aMinus) • UL = (aPlus - aMinus) • UInt ↔
      aPlus • UR - aMinus • UL = (aPlus - aMinus) • UInt := by
  rw [sub_zero, zero_sub, neg_smul, ← sub_eq_add_neg]

end SubcellInterpolant1D

/-! ### 5. Five-Equation Algebraic Subcell Solver (`\label{3.5}`–`\label{3.6}`) -/

section SubcellSolver1D

/-- Exact equivalence between the 5-equation subcell system (`\label{3.5}`–`\label{3.5a}`) and the
explicit momentum and energy equations (`\label{3.6}`) together with mass conservation, without
assuming $\widetilde u = u^{\mathrm{int}}$. -/
theorem euler_subcell_system_iff {aMinus aPlus uTilde ρInt mInt EInt ρL mL EL ρR mR ER : ℝ}
    (ha : aMinus ≠ aPlus) (hρInt : ρInt ≠ 0) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (hmass : (aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL = (aPlus - aMinus) * ρInt) :
    (mL / ρL = mR / ρR ∧
        EL - mL ^ 2 / (2 * ρL) = ER - mR ^ 2 / (2 * ρR) ∧
        (aPlus - uTilde) * mR + (uTilde - aMinus) * mL = (aPlus - aMinus) * mInt ∧
        (aPlus - uTilde) * ER + (uTilde - aMinus) * EL = (aPlus - aMinus) * EInt) ↔
      (mL = ρL * (mInt / ρInt) ∧
        mR = ρR * (mInt / ρInt) ∧
        EL = EInt + (ρL - ρInt) / 2 * (mInt / ρInt) ^ 2 ∧
        ER = EInt + (ρR - ρInt) / 2 * (mInt / ρInt) ^ 2) := by
  have ha0 : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr ha.symm
  constructor
  · rintro ⟨hu, hp, hmom, hene⟩
    have hum : mL = ρL * (mInt / ρInt) ∧ mR = ρR * (mInt / ρInt) := by
      have hmL_eq : mL = ρL * (mR / ρR) := by
        calc mL = mL / ρL * ρL := (div_mul_cancel₀ mL hρL).symm
          _ = ρL * (mR / ρR) := by rw [hu, mul_comm]
      have hfactor : ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) * (mR / ρR) =
          (aPlus - aMinus) * mInt := by
        calc ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) * (mR / ρR)
            = (aPlus - uTilde) * mR + (uTilde - aMinus) * mL := by
                rw [hmL_eq]; field_simp [hρR]
          _ = (aPlus - aMinus) * mInt := hmom
      rw [hmass] at hfactor
      have hsub_u : mR / ρR = mInt / ρInt := by
        apply mul_left_cancel₀ ha0
        apply mul_left_cancel₀ hρInt
        calc ρInt * ((aPlus - aMinus) * (mR / ρR))
            = (aPlus - aMinus) * ρInt * (mR / ρR) := by ring
          _ = (aPlus - aMinus) * mInt := hfactor
          _ = ρInt * ((aPlus - aMinus) * (mInt / ρInt)) := by field_simp [hρInt]
      exact ⟨by rw [hmL_eq, hsub_u], by rw [← hsub_u, mul_div_cancel₀ _ hρR]⟩
    refine ⟨hum.1, hum.2, ?_⟩
    set u := mInt / ρInt
    have hIL_eq : EL - ρL / 2 * u ^ 2 = ER - ρR / 2 * u ^ 2 := by
      have h1 : mL ^ 2 / (2 * ρL) = ρL / 2 * u ^ 2 := by
        rw [hum.1]; field_simp [hρL]
      have h2 : mR ^ 2 / (2 * ρR) = ρR / 2 * u ^ 2 := by
        rw [hum.2]; field_simp [hρR]
      linarith [hp]
    have hene_I : (aPlus - aMinus) * (EL - ρL / 2 * u ^ 2) +
        (aPlus - aMinus) * (ρInt / 2 * u ^ 2) = (aPlus - aMinus) * EInt := by
      calc (aPlus - aMinus) * (EL - ρL / 2 * u ^ 2) + (aPlus - aMinus) * (ρInt / 2 * u ^ 2)
          = (uTilde - aMinus) * (EL - ρL / 2 * u ^ 2) +
              (aPlus - uTilde) * (ER - ρR / 2 * u ^ 2) +
              ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) / 2 * u ^ 2 := by
                rw [← hIL_eq, hmass]; ring
        _ = (aPlus - uTilde) * ER + (uTilde - aMinus) * EL := by ring
        _ = (aPlus - aMinus) * EInt := hene
    have hEL : EL = EInt + (ρL - ρInt) / 2 * u ^ 2 := by
      apply mul_left_cancel₀ ha0
      linarith
    exact ⟨hEL, by linarith⟩
  · rintro ⟨hmL, hmR, hEL, hER⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmL, hmR, mul_div_cancel_left₀ _ hρL, mul_div_cancel_left₀ _ hρR]
    · rw [hmL, hmR, hEL, hER]; field_simp [hρInt, hρL, hρR]; ring
    · rw [hmL, hmR]
      calc (aPlus - uTilde) * (ρR * (mInt / ρInt)) + (uTilde - aMinus) * (ρL * (mInt / ρInt))
          = ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) * (mInt / ρInt) := by ring
        _ = (aPlus - aMinus) * ρInt * (mInt / ρInt) := by rw [hmass]
        _ = (aPlus - aMinus) * mInt := by field_simp [hρInt]
    · rw [hEL, hER]
      calc (aPlus - uTilde) * (EInt + (ρR - ρInt) / 2 * (mInt / ρInt) ^ 2) +
            (uTilde - aMinus) * (EInt + (ρL - ρInt) / 2 * (mInt / ρInt) ^ 2)
          = (aPlus - aMinus) * EInt +
              (((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) - (aPlus - aMinus) * ρInt) /
                2 * (mInt / ρInt) ^ 2 := by ring
        _ = (aPlus - aMinus) * EInt := by rw [hmass, sub_self, zero_div, zero_mul, add_zero]

/-- Pressure continuity and exact pressure invariance across both subcells in 1-D Euler
(`\label{3.5}`, `\label{3.6}`). -/
theorem euler_subcell_pressure_invariant (γ : ℝ)
    {ρInt mInt EInt ρL mL EL ρR mR ER : ℝ} (hρInt : ρInt ≠ 0)
    (hmL : mL = ρL * (mInt / ρInt)) (hmR : mR = ρR * (mInt / ρInt))
    (hEL : EL = EInt + (ρL - ρInt) / 2 * (mInt / ρInt) ^ 2)
    (hER : ER = EInt + (ρR - ρInt) / 2 * (mInt / ρInt) ^ 2) :
    eulerPressureOfCons γ (mkEuler1D ρL mL EL) =
        eulerPressureOfCons γ (mkEuler1D ρInt mInt EInt) ∧
      eulerPressureOfCons γ (mkEuler1D ρR mR ER) =
        eulerPressureOfCons γ (mkEuler1D ρInt mInt EInt) := by
  rw [hmL, hmR, hEL, hER]
  rw [eulerPressureOfCons_mkEuler1D, eulerPressureOfCons_mkEuler1D, eulerPressureOfCons_mkEuler1D]
  refine ⟨?_, ?_⟩ <;> congr 1
  · by_cases hL : ρL = 0
    · subst hL; field_simp [hρInt]; ring
    · field_simp [hρInt, hL]; ring
  · by_cases hR : ρR = 0
    · subst hR; field_simp [hρInt]; ring
    · field_simp [hρInt, hR]; ring

end SubcellSolver1D

/-! ### 6. Subcell Density Jump Construction and Properties (`\label{3.14}`–`\label{3.10f}`) -/

section SubcellJump1D

/-- Sign-average equivalence $\mathrm{minmod}(a, b) = \frac{1}{2}(\mathrm{sgn}(a) +
\mathrm{sgn}(b))\min(|a|, |b|)$ (`CKX_Ustar.tex:318`). -/
theorem minmod_eq_half_sign_mul_min_abs (a b : ℝ) :
    minmod a b = (1 / 2 : ℝ) * (Real.sign a + Real.sign b) * min |a| |b| := by
  rw [minmod_def]
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [ite_eq_right (fun ⟨h, _⟩ ↦ by linarith), ite_eq_left ⟨ha, hb⟩,
      Real.sign_of_neg ha, Real.sign_of_neg hb, abs_of_neg ha, abs_of_neg hb, min_neg_neg]
    ring
  · simp [abs_nonneg]
  · rw [ite_eq_right (fun ⟨h, _⟩ ↦ by linarith), ite_eq_right (fun ⟨_, h⟩ ↦ by linarith),
      Real.sign_of_neg ha, Real.sign_of_pos hb]
    ring
  · simp [abs_nonneg]
  · simp
  · simp [abs_nonneg]
  · rw [ite_eq_right (fun ⟨_, h⟩ ↦ by linarith), ite_eq_right (fun ⟨h, _⟩ ↦ by linarith),
      Real.sign_of_pos ha, Real.sign_of_neg hb]
    ring
  · simp [abs_nonneg]
  · rw [ite_eq_left ⟨ha, hb⟩, Real.sign_of_pos ha, Real.sign_of_pos hb,
      abs_of_pos ha, abs_of_pos hb]
    ring

/-- Left one-sided density difference $S^- = (u^{\mathrm{int}} - a^-)(\bar\rho^{\mathrm{int}} -
\rho^{\mathrm{int}}_\ell)$. -/
def subcellSlopeMinus1D (aMinus uInt ρℓ ρInt : ℝ) : ℝ :=
  (uInt - aMinus) * (ρInt - ρℓ)

/-- Right one-sided density difference $S^+ = (a^+ - u^{\mathrm{int}})(\rho^{\mathrm{int}}_r -
\bar\rho^{\mathrm{int}})$. -/
def subcellSlopePlus1D (aPlus uInt ρInt ρr : ℝ) : ℝ :=
  (aPlus - uInt) * (ρr - ρInt)

/-- Minmod-limited density flux jump $\delta = \mathrm{minmod}(S^-, S^+)$ (`\label{3.14}`). -/
def subcellDelta1D (aMinus aPlus uInt ρℓ ρInt ρr : ℝ) : ℝ :=
  minmod (subcellSlopeMinus1D aMinus uInt ρℓ ρInt) (subcellSlopePlus1D aPlus uInt ρInt ρr)

/-- Left subcell average density $\bar\rho^{\mathrm{int,L}} = \bar\rho^{\mathrm{int}} +
\frac{\delta}{a^- - u^{\mathrm{int}}}$ (`\label{3.14}`). -/
def subcellRhoL1D (aMinus aPlus uInt ρℓ ρInt ρr : ℝ) : ℝ :=
  ρInt + subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr / (aMinus - uInt)

/-- Right subcell average density $\bar\rho^{\mathrm{int,R}} = \bar\rho^{\mathrm{int}} +
\frac{\delta}{a^+ - u^{\mathrm{int}}}$ (`\label{3.14}`). -/
def subcellRhoR1D (aMinus aPlus uInt ρℓ ρInt ρr : ℝ) : ℝ :=
  ρInt + subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr / (aPlus - uInt)

theorem subcellSlopeMinus1D_def (aMinus uInt ρℓ ρInt : ℝ) :
    subcellSlopeMinus1D aMinus uInt ρℓ ρInt = (uInt - aMinus) * (ρInt - ρℓ) := rfl
theorem subcellSlopePlus1D_def (aPlus uInt ρInt ρr : ℝ) :
    subcellSlopePlus1D aPlus uInt ρInt ρr = (aPlus - uInt) * (ρr - ρInt) := rfl
theorem subcellDelta1D_def (aMinus aPlus uInt ρℓ ρInt ρr : ℝ) :
    subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr =
      minmod (subcellSlopeMinus1D aMinus uInt ρℓ ρInt)
        (subcellSlopePlus1D aPlus uInt ρInt ρr) := rfl
theorem subcellRhoL1D_def (aMinus aPlus uInt ρℓ ρInt ρr : ℝ) :
    subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr =
      ρInt + subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr / (aMinus - uInt) := rfl
theorem subcellRhoR1D_def (aMinus aPlus uInt ρℓ ρInt ρr : ℝ) :
    subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr =
      ρInt + subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr / (aPlus - uInt) := rfl

/-- Left subcell average momentum (`\label{3.10f}`). -/
def subcellMomL1D (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.1 0 + subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr / (aMinus - uInt) * uInt

/-- Right subcell average momentum (`\label{3.10f}`). -/
def subcellMomR1D (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.1 0 + subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr / (aPlus - uInt) * uInt

/-- Left subcell average total energy (`\label{3.10f}`). -/
def subcellEnergyL1D (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.2 + subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr / (2 * (aMinus - uInt)) * uInt ^ 2

/-- Right subcell average total energy (`\label{3.10f}`). -/
def subcellEnergyR1D (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.2 + subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr / (2 * (aPlus - uInt)) * uInt ^ 2

theorem subcellMomL1D_def (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellMomL1D aMinus aPlus ρℓ ρr UInt =
      UInt.2.1 0 + subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr /
        (aMinus - UInt.2.1 0 / UInt.1) * (UInt.2.1 0 / UInt.1) := rfl
theorem subcellMomR1D_def (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellMomR1D aMinus aPlus ρℓ ρr UInt =
      UInt.2.1 0 + subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr /
        (aPlus - UInt.2.1 0 / UInt.1) * (UInt.2.1 0 / UInt.1) := rfl
theorem subcellEnergyL1D_def (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellEnergyL1D aMinus aPlus ρℓ ρr UInt =
      UInt.2.2 + subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr /
        (2 * (aMinus - UInt.2.1 0 / UInt.1)) * (UInt.2.1 0 / UInt.1) ^ 2 := rfl
theorem subcellEnergyR1D_def (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellEnergyR1D aMinus aPlus ρℓ ρr UInt =
      UInt.2.2 + subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr /
        (2 * (aPlus - UInt.2.1 0 / UInt.1)) * (UInt.2.1 0 / UInt.1) ^ 2 := rfl

/-- Left subcell conservative Euler state $\bar{\mathbf{U}}^{\mathrm{int,L}}$ (`\label{3.10f}`). -/
def subcellStateL1D (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  mkEuler1D (subcellRhoL1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
    (subcellMomL1D aMinus aPlus ρℓ ρr UInt) (subcellEnergyL1D aMinus aPlus ρℓ ρr UInt)

/-- Right subcell conservative Euler state $\bar{\mathbf{U}}^{\mathrm{int,R}}$ (`\label{3.10f}`). -/
def subcellStateR1D (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 1) × ℝ :=
  mkEuler1D (subcellRhoR1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
    (subcellMomR1D aMinus aPlus ρℓ ρr UInt) (subcellEnergyR1D aMinus aPlus ρℓ ρr UInt)

theorem subcellStateL1D_def (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellStateL1D aMinus aPlus ρℓ ρr UInt =
      mkEuler1D (subcellRhoL1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
        (subcellMomL1D aMinus aPlus ρℓ ρr UInt) (subcellEnergyL1D aMinus aPlus ρℓ ρr UInt) := rfl
theorem subcellStateR1D_def (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellStateR1D aMinus aPlus ρℓ ρr UInt =
      mkEuler1D (subcellRhoR1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
        (subcellMomR1D aMinus aPlus ρℓ ρr UInt) (subcellEnergyR1D aMinus aPlus ρℓ ρr UInt) := rfl

@[simp, grind =]
theorem subcellStateL1D_fst (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (subcellStateL1D aMinus aPlus ρℓ ρr UInt).1 =
      subcellRhoL1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr := rfl

@[simp, grind =]
theorem subcellStateR1D_fst (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (subcellStateR1D aMinus aPlus ρℓ ρr UInt).1 =
      subcellRhoR1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr := rfl

@[simp, grind =]
theorem subcellStateL1D_momentum_apply (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (subcellStateL1D aMinus aPlus ρℓ ρr UInt).2.1 0 = subcellMomL1D aMinus aPlus ρℓ ρr UInt := rfl

@[simp, grind =]
theorem subcellStateR1D_momentum_apply (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (subcellStateR1D aMinus aPlus ρℓ ρr UInt).2.1 0 = subcellMomR1D aMinus aPlus ρℓ ρr UInt := rfl

@[simp, grind =]
theorem subcellStateL1D_energy (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (subcellStateL1D aMinus aPlus ρℓ ρr UInt).2.2 = subcellEnergyL1D aMinus aPlus ρℓ ρr UInt := rfl

@[simp, grind =]
theorem subcellStateR1D_energy (aMinus aPlus ρℓ ρr : ℝ) (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (subcellStateR1D aMinus aPlus ρℓ ρr UInt).2.2 = subcellEnergyR1D aMinus aPlus ρℓ ρr UInt := rfl

private lemma subcell_mom_energy_from_rho {ρInt mInt EInt uInt d ρSub : ℝ}
    (hρInt : ρInt ≠ 0) (huInt : uInt = mInt / ρInt) (hρSub : ρSub = ρInt + d) :
    mInt + d * uInt = ρSub * uInt ∧
      EInt + d / 2 * uInt ^ 2 = EInt + (ρSub - ρInt) / 2 * uInt ^ 2 := by
  subst hρSub
  have hm : mInt = ρInt * uInt := by rw [huInt]; field_simp [hρInt]
  refine ⟨by rw [hm]; ring, by ring⟩

/-- Substituting `\label{3.14}` into `\label{3.6}` yields `\label{3.10f}` whenever
$\bar\rho^{\mathrm{int}} \ne 0$. -/
theorem subcellState1D_eq_substitution (aMinus aPlus ρℓ ρr : ℝ)
    {UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hρInt : UInt.1 ≠ 0) :
    let uInt := UInt.2.1 0 / UInt.1
    let ρL := subcellRhoL1D aMinus aPlus uInt ρℓ UInt.1 ρr
    let ρR := subcellRhoR1D aMinus aPlus uInt ρℓ UInt.1 ρr
    subcellMomL1D aMinus aPlus ρℓ ρr UInt = ρL * uInt ∧
      subcellMomR1D aMinus aPlus ρℓ ρr UInt = ρR * uInt ∧
      subcellEnergyL1D aMinus aPlus ρℓ ρr UInt =
        UInt.2.2 + (ρL - UInt.1) / 2 * uInt ^ 2 ∧
      subcellEnergyR1D aMinus aPlus ρℓ ρr UInt =
        UInt.2.2 + (ρR - UInt.1) / 2 * uInt ^ 2 := by
  have hL := subcell_mom_energy_from_rho (ρInt := UInt.1) (mInt := UInt.2.1 0) (EInt := UInt.2.2)
    hρInt rfl (subcellRhoL1D_def aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
  have hR := subcell_mom_energy_from_rho (ρInt := UInt.1) (mInt := UInt.2.1 0) (EInt := UInt.2.2)
    hρInt rfl (subcellRhoR1D_def aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
  rw [subcellMomL1D_def, subcellMomR1D_def, subcellEnergyL1D_def, subcellEnergyR1D_def]
  refine ⟨hL.1, hR.1, ?_, ?_⟩
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hL.2
  · simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hR.2

/-- Subcell mass conservation (`\label{2.2.7}` / `\label{3.5a}`) for `subcellRhoL1D` and
`subcellRhoR1D` whenever $a^- \ne u^{\mathrm{int}}$ and $a^+ \ne u^{\mathrm{int}}$. -/
theorem subcellRho1D_conservation {aMinus aPlus uInt : ℝ}
    (haL : aMinus ≠ uInt) (haR : aPlus ≠ uInt) (ρℓ ρInt ρr : ℝ) :
    (aPlus - uInt) * subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr +
        (uInt - aMinus) * subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr =
      (aPlus - aMinus) * ρInt := by
  rw [subcellRhoL1D_def, subcellRhoR1D_def]
  have hL : aMinus - uInt ≠ 0 := sub_ne_zero.mpr haL
  have hR : aPlus - uInt ≠ 0 := sub_ne_zero.mpr haR
  field_simp [hL, hR]; ring

/-- Full vector conservation `\label{2.2.7}` of `subcellStateL1D` and `subcellStateR1D` at
$\widetilde u = u^{\mathrm{int}}$ whenever $a^- \ne u^{\mathrm{int}}$ and
$a^+ \ne u^{\mathrm{int}}$. -/
theorem subcellState1D_conservation {aMinus aPlus : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (haL : aMinus ≠ UInt.2.1 0 / UInt.1)
    (haR : aPlus ≠ UInt.2.1 0 / UInt.1) (ρℓ ρr : ℝ) :
    let uInt := UInt.2.1 0 / UInt.1
    (aPlus - uInt) • subcellStateR1D aMinus aPlus ρℓ ρr UInt +
        (uInt - aMinus) • subcellStateL1D aMinus aPlus ρℓ ρr UInt =
      (aPlus - aMinus) • UInt := by
  dsimp only
  set uInt := UInt.2.1 0 / UInt.1
  have hcL : aMinus - uInt ≠ 0 := sub_ne_zero.mpr haL
  have hcR : aPlus - uInt ≠ 0 := sub_ne_zero.mpr haR
  rw [subcellStateR1D_def, subcellStateL1D_def, mkEuler1D_smul, mkEuler1D_smul, mkEuler1D_add]
  conv_rhs => rw [← mkEuler1D_eta UInt, mkEuler1D_smul]
  refine eulerState1D_ext ?_ ?_ ?_
  · rw [mkEuler1D_fst, mkEuler1D_fst]; exact subcellRho1D_conservation haL haR ρℓ UInt.1 ρr
  · rw [mkEuler1D_momentum_apply, mkEuler1D_momentum_apply, subcellMomR1D_def, subcellMomL1D_def]
    dsimp [uInt] at hcL hcR ⊢; field_simp [hcL, hcR]; ring
  · rw [mkEuler1D_energy, mkEuler1D_energy, subcellEnergyR1D_def, subcellEnergyL1D_def]
    dsimp [uInt] at hcL hcR ⊢; field_simp [hcL, hcR]; ring

/-- Subcell velocity invariance: both subcell states inherit velocity $u^{\mathrm{int}}$ whenever
subcell and intermediate densities are nonzero. -/
theorem subcellState1D_velocity_eq {aMinus aPlus ρℓ ρr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hρInt : UInt.1 ≠ 0)
    (hρL : (subcellStateL1D aMinus aPlus ρℓ ρr UInt).1 ≠ 0)
    (hρR : (subcellStateR1D aMinus aPlus ρℓ ρr UInt).1 ≠ 0) :
    velocityOfCons (subcellStateL1D aMinus aPlus ρℓ ρr UInt) 0 = UInt.2.1 0 / UInt.1 ∧
      velocityOfCons (subcellStateR1D aMinus aPlus ρℓ ρr UInt) 0 = UInt.2.1 0 / UInt.1 := by
  have hsub := subcellState1D_eq_substitution aMinus aPlus ρℓ ρr hρInt
  dsimp only at hsub
  rw [velocityOfCons_apply, velocityOfCons_apply, subcellStateL1D_fst, subcellStateR1D_fst,
    subcellStateL1D_momentum_apply, subcellStateR1D_momentum_apply, hsub.1, hsub.2.1]
  rw [subcellStateL1D_fst] at hρL
  rw [subcellStateR1D_fst] at hρR
  exact ⟨mul_div_cancel_left₀ _ hρL, mul_div_cancel_left₀ _ hρR⟩

/-- Exact pressure invariance in 1-D: both subcell states preserve the intermediate pressure
$p(\bar{\mathbf{U}}^{\mathrm{int}})$ identically with zero pressure deficit whenever
$\bar\rho^{\mathrm{int}} \ne 0$. -/
theorem subcellState1D_pressure_eq (γ : ℝ) {aMinus aPlus ρℓ ρr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hρInt : UInt.1 ≠ 0) :
    eulerPressureOfCons γ (subcellStateL1D aMinus aPlus ρℓ ρr UInt) =
        eulerPressureOfCons γ UInt ∧
      eulerPressureOfCons γ (subcellStateR1D aMinus aPlus ρℓ ρr UInt) =
        eulerPressureOfCons γ UInt := by
  have hsub := subcellState1D_eq_substitution aMinus aPlus ρℓ ρr hρInt
  dsimp only at hsub
  rw [subcellStateL1D_def, subcellStateR1D_def]
  have hp := euler_subcell_pressure_invariant γ hρInt hsub.1 hsub.2.1 hsub.2.2.1 hsub.2.2.2
  rwa [mkEuler1D_eta] at hp

/-- Extremum reduction: whenever $\bar\rho^{\mathrm{int}}$ is not strictly monotone between
$\rho^{\mathrm{int}}_\ell$ and $\rho^{\mathrm{int}}_r$ (under $a^- < u^{\mathrm{int}} < a^+$),
the subcell jump $\delta$ vanishes and both subcell states collapse to
$\bar{\mathbf{U}}^{\mathrm{int}}$. -/
theorem subcellState1D_eq_of_extremum {aMinus aPlus ρℓ ρr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hext : (UInt.1 - ρℓ) * (ρr - UInt.1) ≤ 0) :
    subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr = 0 ∧
      subcellStateL1D aMinus aPlus ρℓ ρr UInt = UInt ∧
      subcellStateR1D aMinus aPlus ρℓ ρr UInt = UInt := by
  have hmul : subcellSlopeMinus1D aMinus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 *
      subcellSlopePlus1D aPlus (UInt.2.1 0 / UInt.1) UInt.1 ρr ≤ 0 := by
    rw [subcellSlopeMinus1D_def, subcellSlopePlus1D_def]
    have hpos : 0 < (UInt.2.1 0 / UInt.1 - aMinus) * (aPlus - UInt.2.1 0 / UInt.1) :=
      mul_pos (sub_pos.mpr haL) (sub_pos.mpr haR)
    calc (UInt.2.1 0 / UInt.1 - aMinus) * (UInt.1 - ρℓ) *
          ((aPlus - UInt.2.1 0 / UInt.1) * (ρr - UInt.1))
        = (UInt.2.1 0 / UInt.1 - aMinus) * (aPlus - UInt.2.1 0 / UInt.1) *
            ((UInt.1 - ρℓ) * (ρr - UInt.1)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hext
  have hδ : subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr = 0 :=
    minmod_eq_zero_of_mul_nonpos hmul
  refine ⟨hδ, ?_, ?_⟩
  · rw [subcellStateL1D_def, subcellRhoL1D_def, subcellMomL1D_def, subcellEnergyL1D_def, hδ]
    simpa [zero_div, add_zero, zero_mul] using mkEuler1D_eta UInt
  · rw [subcellStateR1D_def, subcellRhoR1D_def, subcellMomR1D_def, subcellEnergyR1D_def, hδ]
    simpa [zero_div, add_zero, zero_mul] using mkEuler1D_eta UInt

private lemma subcellRho_bounds_aux {aMinus aPlus uInt ρℓ ρInt ρr : ℝ}
    (haL : aMinus < uInt) (haR : uInt < aPlus) :
    min ρℓ (min ρInt ρr) ≤ subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr ∧
      subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr ≤ max ρℓ (max ρInt ρr) ∧
      min ρℓ (min ρInt ρr) ≤ subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr ∧
      subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr ≤ max ρℓ (max ρInt ρr) := by
  have huL : 0 < uInt - aMinus := sub_pos.mpr haL
  have huR : 0 < aPlus - uInt := sub_pos.mpr haR
  have hneg : aMinus - uInt = -(uInt - aMinus) := by ring
  rw [subcellRhoL1D_def, subcellRhoR1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def,
    subcellSlopePlus1D_def]
  set δ := minmod ((uInt - aMinus) * (ρInt - ρℓ)) ((aPlus - uInt) * (ρr - ρInt))
  rcases le_or_gt ρℓ ρInt with hL | hL
  · have hSm : 0 ≤ (uInt - aMinus) * (ρInt - ρℓ) := mul_nonneg huL.le (sub_nonneg.mpr hL)
    have hδ0 : 0 ≤ δ := minmod_nonneg_of_nonneg hSm
    have hδL : δ ≤ (uInt - aMinus) * (ρInt - ρℓ) := minmod_le_left_of_nonneg hSm
    have hdivL0 : 0 ≤ δ / (uInt - aMinus) := div_nonneg hδ0 huL.le
    have hdivLL : δ / (uInt - aMinus) ≤ ρInt - ρℓ :=
      (div_le_iff₀ huL).mpr (by rw [mul_comm]; exact hδL)
    have hdivR0 : 0 ≤ δ / (aPlus - uInt) := div_nonneg hδ0 huR.le
    have hdivL_lo : ρℓ ≤ ρInt + δ / (aMinus - uInt) := by
      rw [hneg, div_neg]; linarith
    have hdivL_hi : ρInt + δ / (aMinus - uInt) ≤ ρInt := by
      rw [hneg, div_neg]; linarith
    have hdivR_lo : ρInt ≤ ρInt + δ / (aPlus - uInt) := by linarith
    rcases le_or_gt ρInt ρr with hR | hR
    · have hSp : 0 ≤ (aPlus - uInt) * (ρr - ρInt) := mul_nonneg huR.le (sub_nonneg.mpr hR)
      have hδR : δ ≤ (aPlus - uInt) * (ρr - ρInt) := by
        dsimp [δ]; rw [minmod_comm]; exact minmod_le_left_of_nonneg hSp
      have hdivRR : δ / (aPlus - uInt) ≤ ρr - ρInt :=
        (div_le_iff₀ huR).mpr (by rw [mul_comm]; exact hδR)
      have hdivR_hi : ρInt + δ / (aPlus - uInt) ≤ ρr := by linarith
      refine ⟨le_trans (min_le_left _ _) hdivL_lo,
        le_trans hdivL_hi ((le_max_left _ _).trans (le_max_right _ _)),
        le_trans ((min_le_right _ _).trans (min_le_left _ _)) hdivR_lo,
        le_trans hdivR_hi ((le_max_right _ _).trans (le_max_right _ _))⟩
    · have hδ0' : δ = 0 := minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonneg_of_nonpos hSm
        (mul_nonpos_of_nonneg_of_nonpos huR.le (sub_nonpos.mpr hR.le)))
      simp only [hδ0', zero_div, add_zero]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        (min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _)⟩
  · have hSm : (uInt - aMinus) * (ρInt - ρℓ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos huL.le
      (sub_nonpos.mpr hL.le)
    have hδ0 : δ ≤ 0 := minmod_nonpos_of_nonpos hSm
    have hδL : (uInt - aMinus) * (ρInt - ρℓ) ≤ δ := minmod_ge_left_of_nonpos hSm
    have hdivL0 : δ / (uInt - aMinus) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hδ0 huL.le
    have hdivLL : ρInt - ρℓ ≤ δ / (uInt - aMinus) :=
      (le_div_iff₀ huL).mpr (by rw [mul_comm]; exact hδL)
    have hdivR0 : δ / (aPlus - uInt) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hδ0 huR.le
    have hdivL_lo : ρInt ≤ ρInt + δ / (aMinus - uInt) := by
      rw [hneg, div_neg]; linarith
    have hdivL_hi : ρInt + δ / (aMinus - uInt) ≤ ρℓ := by
      rw [hneg, div_neg]; linarith
    have hdivR_hi : ρInt + δ / (aPlus - uInt) ≤ ρInt := by linarith
    rcases le_or_gt ρr ρInt with hR | hR
    · have hSp : (aPlus - uInt) * (ρr - ρInt) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos huR.le
        (sub_nonpos.mpr hR)
      have hδR : (aPlus - uInt) * (ρr - ρInt) ≤ δ := by
        dsimp [δ]; rw [minmod_comm]; exact minmod_ge_left_of_nonpos hSp
      have hdivRR : ρr - ρInt ≤ δ / (aPlus - uInt) :=
        (le_div_iff₀ huR).mpr (by rw [mul_comm]; exact hδR)
      have hdivR_lo : ρr ≤ ρInt + δ / (aPlus - uInt) := by linarith
      refine ⟨le_trans ((min_le_right _ _).trans (min_le_left _ _)) hdivL_lo,
        le_trans hdivL_hi (le_max_left _ _),
        le_trans ((min_le_right _ _).trans (min_le_right _ _)) hdivR_lo,
        le_trans hdivR_hi ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hδ0' : δ = 0 := minmod_eq_zero_of_mul_nonpos (mul_nonpos_of_nonpos_of_nonneg hSm
        (mul_nonneg huR.le (sub_nonneg.mpr hR.le)))
      simp only [hδ0', zero_div, add_zero]
      exact ⟨(min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _),
        (min_le_right _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_right _ _)⟩

/-- No-new-extrema property (unconditional range form): for $a^- < u^{\mathrm{int}} < a^+$, both
`subcellRhoL1D` and `subcellRhoR1D` lie in $[\min(\rho_\ell, \bar\rho^{\mathrm{int}}, \rho_r),
\max(\rho_\ell, \bar\rho^{\mathrm{int}}, \rho_r)]$. -/
theorem subcellRhoL1D_mem_range {aMinus aPlus uInt : ℝ} (haL : aMinus < uInt) (haR : uInt < aPlus)
    (ρℓ ρInt ρr : ℝ) :
    min ρℓ (min ρInt ρr) ≤ subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr ∧
      subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr ≤ max ρℓ (max ρInt ρr) :=
  ⟨(subcellRho_bounds_aux haL haR).1, (subcellRho_bounds_aux haL haR).2.1⟩

/-- Right subcell version of `subcellRhoL1D_mem_range`. -/
theorem subcellRhoR1D_mem_range {aMinus aPlus uInt : ℝ} (haL : aMinus < uInt) (haR : uInt < aPlus)
    (ρℓ ρInt ρr : ℝ) :
    min ρℓ (min ρInt ρr) ≤ subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr ∧
      subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr ≤ max ρℓ (max ρInt ρr) :=
  ⟨(subcellRho_bounds_aux haL haR).2.2.1, (subcellRho_bounds_aux haL haR).2.2.2⟩

/-- When $\bar\rho^{\mathrm{int}} \in \mathrm{uIcc}(\rho_\ell, \rho_r)$ and
$a^- < u^{\mathrm{int}} < a^+$, both `subcellRhoL1D` and `subcellRhoR1D` remain in
$\mathrm{uIcc}(\rho_\ell, \rho_r)$. -/
theorem subcellRhoL1D_mem_uIcc {aMinus aPlus uInt ρℓ ρInt ρr : ℝ}
    (haL : aMinus < uInt) (haR : uInt < aPlus) (hInt : ρInt ∈ Set.uIcc ρℓ ρr) :
    subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr ∈ Set.uIcc ρℓ ρr := by
  have hb := subcellRhoL1D_mem_range haL haR ρℓ ρInt ρr
  rw [Set.mem_uIcc] at hInt ⊢
  rcases hInt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨le_trans (le_min le_rfl (le_min h1 (h1.trans h2))) hb.1,
      le_trans hb.2 (max_le (h1.trans h2) (max_le h2 le_rfl))⟩
  · exact Or.inr ⟨le_trans (le_min (h1.trans h2) (le_min h1 le_rfl)) hb.1,
      le_trans hb.2 (max_le le_rfl (max_le h2 (h1.trans h2)))⟩

/-- Right subcell version of `subcellRhoL1D_mem_uIcc`. -/
theorem subcellRhoR1D_mem_uIcc {aMinus aPlus uInt ρℓ ρInt ρr : ℝ}
    (haL : aMinus < uInt) (haR : uInt < aPlus) (hInt : ρInt ∈ Set.uIcc ρℓ ρr) :
    subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr ∈ Set.uIcc ρℓ ρr := by
  have hb := subcellRhoR1D_mem_range haL haR ρℓ ρInt ρr
  rw [Set.mem_uIcc] at hInt ⊢
  rcases hInt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨le_trans (le_min le_rfl (le_min h1 (h1.trans h2))) hb.1,
      le_trans hb.2 (max_le (h1.trans h2) (max_le h2 le_rfl))⟩
  · exact Or.inr ⟨le_trans (le_min (h1.trans h2) (le_min h1 le_rfl)) hb.1,
      le_trans hb.2 (max_le le_rfl (max_le h2 (h1.trans h2)))⟩

private lemma rho_jump_from_conservation {aMinus aPlus uInt ρInt rL rR : ℝ}
    (haL : aMinus < uInt) (haR : uInt < aPlus)
    (hcons : (aPlus - uInt) * rR + (uInt - aMinus) * rL = (aPlus - aMinus) * ρInt) :
    let δ' := (aPlus - uInt) * (rR - ρInt)
    rL = ρInt - δ' / (uInt - aMinus) ∧ rR = ρInt + δ' / (aPlus - uInt) ∧
      rR - rL = δ' * (1 / (aPlus - uInt) + 1 / (uInt - aMinus)) := by
  have huL : uInt - aMinus ≠ 0 := (sub_pos.mpr haL).ne'
  have huR : aPlus - uInt ≠ 0 := (sub_pos.mpr haR).ne'
  have hrL : rL = ρInt - (aPlus - uInt) * (rR - ρInt) / (uInt - aMinus) := by
    field_simp [huL]; linarith
  have hrR : rR = ρInt + (aPlus - uInt) * (rR - ρInt) / (aPlus - uInt) := by
    field_simp [huR]; ring
  refine ⟨hrL, hrR, ?_⟩
  calc rR - rL
      = (ρInt + (aPlus - uInt) * (rR - ρInt) / (aPlus - uInt)) -
          (ρInt - (aPlus - uInt) * (rR - ρInt) / (uInt - aMinus)) := by rw [← hrL, ← hrR]
    _ = (aPlus - uInt) * (rR - ρInt) * (1 / (aPlus - uInt) + 1 / (uInt - aMinus)) := by ring

/-- **Maximal density-jump optimality** (`\S 2.2`, non-decreasing case $\rho_\ell \le \rho_r$):
among all conservative pairs $(r_L, r_R) \in [\rho_\ell, \rho_r]^2$, `subcellRhoR1D - subcellRhoL1D`
achieves the exact maximum signed jump $\bar\rho^{\mathrm{int,R}} - \bar\rho^{\mathrm{int,L}}$. -/
theorem subcellRhoJump_max_of_le {aMinus aPlus uInt ρℓ ρInt ρr rL rR : ℝ}
    (haL : aMinus < uInt) (haR : uInt < aPlus)
    (hLo : ρℓ ≤ ρInt) (hHi : ρInt ≤ ρr)
    (hrL : rL ∈ Set.Icc ρℓ ρr) (hrR : rR ∈ Set.Icc ρℓ ρr)
    (hcons : (aPlus - uInt) * rR + (uInt - aMinus) * rL = (aPlus - aMinus) * ρInt) :
    rR - rL ≤
      subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr -
        subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr := by
  have huL : 0 < uInt - aMinus := sub_pos.mpr haL
  have huR : 0 < aPlus - uInt := sub_pos.mpr haR
  have h1 := rho_jump_from_conservation haL haR hcons
  dsimp only at h1
  set δ' := (aPlus - uInt) * (rR - ρInt)
  have hSm : 0 ≤ subcellSlopeMinus1D aMinus uInt ρℓ ρInt :=
    mul_nonneg huL.le (sub_nonneg.mpr hLo)
  have hSp : 0 ≤ subcellSlopePlus1D aPlus uInt ρInt ρr :=
    mul_nonneg huR.le (sub_nonneg.mpr hHi)
  have hleL : δ' ≤ subcellSlopeMinus1D aMinus uInt ρℓ ρInt := by
    have hrL_eq : rL = ρInt - δ' / (uInt - aMinus) := h1.1
    have hdiv : δ' / (uInt - aMinus) ≤ ρInt - ρℓ := by linarith [hrL.1]
    rw [subcellSlopeMinus1D_def, mul_comm]; exact (div_le_iff₀ huL).mp hdiv
  have hleR : δ' ≤ subcellSlopePlus1D aPlus uInt ρInt ρr := by
    dsimp [δ', subcellSlopePlus1D]; nlinarith [hrR.2]
  have hδ'_le : δ' ≤ subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr := by
    rw [subcellDelta1D_def, minmod_def]
    by_cases hpos : 0 < subcellSlopeMinus1D aMinus uInt ρℓ ρInt ∧
        0 < subcellSlopePlus1D aPlus uInt ρInt ρr
    · rw [ite_eq_left hpos]; exact le_min hleL hleR
    · have hzero : subcellSlopeMinus1D aMinus uInt ρℓ ρInt = 0 ∨
          subcellSlopePlus1D aPlus uInt ρInt ρr = 0 := by
        rw [not_and_or] at hpos
        rcases hpos with h | h
        · exact Or.inl (le_antisymm (not_lt.mp h) hSm)
        · exact Or.inr (le_antisymm (not_lt.mp h) hSp)
      have hmin_le : min (subcellSlopeMinus1D aMinus uInt ρℓ ρInt)
          (subcellSlopePlus1D aPlus uInt ρInt ρr) = 0 := by
        rcases hzero with h | h
        · rw [h, min_eq_left hSp]
        · rw [h, min_eq_right hSm]
      rw [ite_eq_right hpos, ite_eq_right (by rintro ⟨hm, hp⟩; linarith [hSm])]
      linarith [le_min hleL hleR, hmin_le]
  have hsub_eq : subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr -
      subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr =
      subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr * (1 / (aPlus - uInt) + 1 / (uInt - aMinus)) := by
    rw [subcellRhoR1D_def, subcellRhoL1D_def]
    have hneg : aMinus - uInt = -(uInt - aMinus) := by ring
    rw [hneg, div_neg]; ring
  rw [h1.2.2, hsub_eq]
  exact mul_le_mul_of_nonneg_right hδ'_le (add_nonneg (one_div_nonneg.mpr huR.le)
    (one_div_nonneg.mpr huL.le))

/-- **Maximal density-jump optimality** (`\S 2.2`, non-increasing case $\rho_r \le \rho_\ell$):
among all conservative pairs $(r_L, r_R) \in [\rho_r, \rho_\ell]^2$, `subcellRhoL1D - subcellRhoR1D`
achieves the exact maximum jump $\bar\rho^{\mathrm{int,L}} - \bar\rho^{\mathrm{int,R}}$. -/
theorem subcellRhoJump_min_of_ge {aMinus aPlus uInt ρℓ ρInt ρr rL rR : ℝ}
    (haL : aMinus < uInt) (haR : uInt < aPlus)
    (hHi : ρInt ≤ ρℓ) (hLo : ρr ≤ ρInt)
    (hrL : rL ∈ Set.Icc ρr ρℓ) (hrR : rR ∈ Set.Icc ρr ρℓ)
    (hcons : (aPlus - uInt) * rR + (uInt - aMinus) * rL = (aPlus - aMinus) * ρInt) :
    rL - rR ≤
      subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr -
        subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr := by
  have huL : 0 < uInt - aMinus := sub_pos.mpr haL
  have huR : 0 < aPlus - uInt := sub_pos.mpr haR
  have h1 := rho_jump_from_conservation haL haR hcons
  dsimp only at h1
  set δ' := (aPlus - uInt) * (rR - ρInt)
  have hSm : subcellSlopeMinus1D aMinus uInt ρℓ ρInt ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos huL.le (sub_nonpos.mpr hHi)
  have hSp : subcellSlopePlus1D aPlus uInt ρInt ρr ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos huR.le (sub_nonpos.mpr hLo)
  have hgeL : subcellSlopeMinus1D aMinus uInt ρℓ ρInt ≤ δ' := by
    have hrL_eq : rL = ρInt - δ' / (uInt - aMinus) := h1.1
    have hdiv : ρInt - ρℓ ≤ δ' / (uInt - aMinus) := by linarith [hrL.2]
    rw [subcellSlopeMinus1D_def, mul_comm]; exact (le_div_iff₀ huL).mp hdiv
  have hgeR : subcellSlopePlus1D aPlus uInt ρInt ρr ≤ δ' := by
    dsimp [δ', subcellSlopePlus1D]; nlinarith [hrR.1]
  have hδ_le' : subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr ≤ δ' := by
    rw [subcellDelta1D_def, minmod_def]
    by_cases hneg : subcellSlopeMinus1D aMinus uInt ρℓ ρInt < 0 ∧
        subcellSlopePlus1D aPlus uInt ρInt ρr < 0
    · rw [ite_eq_right (by rintro ⟨hm, hp⟩; linarith [hSm]), ite_eq_left hneg]
      exact max_le hgeL hgeR
    · have hzero : subcellSlopeMinus1D aMinus uInt ρℓ ρInt = 0 ∨
          subcellSlopePlus1D aPlus uInt ρInt ρr = 0 := by
        rw [not_and_or] at hneg
        rcases hneg with h | h
        · exact Or.inl (le_antisymm hSm (not_lt.mp h))
        · exact Or.inr (le_antisymm hSp (not_lt.mp h))
      have hmax_ge : 0 ≤ max (subcellSlopeMinus1D aMinus uInt ρℓ ρInt)
          (subcellSlopePlus1D aPlus uInt ρInt ρr) := by
        rcases hzero with h | h
        · rw [h, max_eq_left hSp]
        · rw [h, max_eq_right hSm]
      rw [ite_eq_right (by rintro ⟨hm, hp⟩; linarith [hSm]), ite_eq_right hneg]
      linarith [max_le hgeL hgeR, hmax_ge]
  have hsub_eq : subcellRhoL1D aMinus aPlus uInt ρℓ ρInt ρr -
      subcellRhoR1D aMinus aPlus uInt ρℓ ρInt ρr =
      (-subcellDelta1D aMinus aPlus uInt ρℓ ρInt ρr) *
        (1 / (aPlus - uInt) + 1 / (uInt - aMinus)) := by
    rw [subcellRhoR1D_def, subcellRhoL1D_def]
    have hneg : aMinus - uInt = -(uInt - aMinus) := by ring
    rw [hneg, div_neg]; ring
  rw [show rL - rR = (-δ') * (1 / (aPlus - uInt) + 1 / (uInt - aMinus)) by linarith [h1.2.2],
    hsub_eq]
  exact mul_le_mul_of_nonneg_right (neg_le_neg hδ_le') (add_nonneg (one_div_nonneg.mpr huR.le)
    (one_div_nonneg.mpr huL.le))

/-- Physical invariant-domain preservation on `CompressibleEuler.eulerAdmissibleSet 1`: whenever
the intermediate cell average is admissible, bounding densities are strictly positive, and
$a^- < u^{\mathrm{int}} < a^+$, both `subcellStateL1D` and `subcellStateR1D` belong to
`CompressibleEuler.eulerAdmissibleSet 1`. -/
theorem subcellState1D_admissible {aMinus aPlus ρℓ ρr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ} (hU : UInt ∈ eulerAdmissibleSet 1)
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hρℓ : 0 < ρℓ) (hρr : 0 < ρr) :
    subcellStateL1D aMinus aPlus ρℓ ρr UInt ∈ eulerAdmissibleSet 1 ∧
      subcellStateR1D aMinus aPlus ρℓ ρr UInt ∈ eulerAdmissibleSet 1 := by
  have hρInt : 0 < UInt.1 := hU.1
  have hbL := subcellRhoL1D_mem_range haL haR ρℓ UInt.1 ρr
  have hbR := subcellRhoR1D_mem_range haL haR ρℓ UInt.1 ρr
  have hmin_pos : 0 < min ρℓ (min UInt.1 ρr) := lt_min hρℓ (lt_min hρInt hρr)
  have hρL_pos : 0 < (subcellStateL1D aMinus aPlus ρℓ ρr UInt).1 := hmin_pos.trans_le hbL.1
  have hρR_pos : 0 < (subcellStateR1D aMinus aPlus ρℓ ρr UInt).1 := hmin_pos.trans_le hbR.1
  have hp_eq := subcellState1D_pressure_eq 2 hρInt.ne'
    (aMinus := aMinus) (aPlus := aPlus) (ρℓ := ρℓ) (ρr := ρr)
  have hp_int_pos : 0 < eulerPressureOfCons 2 UInt :=
    eulerPressureOfCons_pos one_lt_two hU
  have hpL_pos : 0 < eulerPressureOfCons 2 (subcellStateL1D aMinus aPlus ρℓ ρr UInt) := by
    rw [hp_eq.1]; exact hp_int_pos
  have hpR_pos : 0 < eulerPressureOfCons 2 (subcellStateR1D aMinus aPlus ρℓ ρr UInt) := by
    rw [hp_eq.2]; exact hp_int_pos
  rw [eulerPressureOfCons_def, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] at hpL_pos hpR_pos
  exact ⟨⟨hρL_pos, hpL_pos⟩, ⟨hρR_pos, hpR_pos⟩⟩

/-- Concrete intended-domain non-vacuity witness on air ($\gamma = 7 / 5$) moving at asymmetric
advection velocity $u^{\mathrm{int}} = 2$ with wave speeds $(a^-, a^+) = (0, 4)$, verifying
admissibility, exact `\label{2.2.7}` conservation, velocity continuity, and pressure invariance. -/
theorem air_asymmetric_contact_subcell_witness :
    let UInt := mkEuler1D (3 / 2 : ℝ) 3 (11 / 2 : ℝ)
    let UL := subcellStateL1D 0 4 1 2 UInt
    let UR := subcellStateR1D 0 4 1 2 UInt
    UInt ∈ eulerAdmissibleSet 1 ∧
      UL ∈ eulerAdmissibleSet 1 ∧
      UR ∈ eulerAdmissibleSet 1 ∧
      (4 - 2 : ℝ) • UR + (2 - 0 : ℝ) • UL = (4 - 0 : ℝ) • UInt ∧
      velocityOfCons UL 0 = 2 ∧
      velocityOfCons UR 0 = 2 ∧
      eulerPressureOfCons (7 / 5 : ℝ) UL = eulerPressureOfCons (7 / 5 : ℝ) UInt ∧
      eulerPressureOfCons (7 / 5 : ℝ) UR = eulerPressureOfCons (7 / 5 : ℝ) UInt := by
  dsimp only
  set UInt := mkEuler1D (3 / 2 : ℝ) 3 (11 / 2 : ℝ)
  set UL := subcellStateL1D 0 4 1 2 UInt
  set UR := subcellStateR1D 0 4 1 2 UInt
  have hU : UInt ∈ eulerAdmissibleSet 1 := by
    rw [mem_eulerAdmissibleSet_1d_iff]; norm_num
  have hu : UInt.2.1 0 / UInt.1 = 2 := by
    change (3 : ℝ) / (3 / 2) = 2; norm_num
  have hadm := subcellState1D_admissible hU (aMinus := 0) (aPlus := 4) (ρℓ := 1) (ρr := 2)
    (by linarith) (by linarith) one_pos two_pos
  have hcons := subcellState1D_conservation (UInt := UInt) (aMinus := 0) (aPlus := 4)
    (by linarith) (by linarith) 1 2
  rw [hu] at hcons
  have hvel := subcellState1D_velocity_eq (aMinus := 0) (aPlus := 4) (ρℓ := 1) (ρr := 2)
    (UInt := UInt) hU.1.ne' hadm.1.1.ne' hadm.2.1.ne'
  rw [hu] at hvel
  have hpres := subcellState1D_pressure_eq (7 / 5 : ℝ) (aMinus := 0) (aPlus := 4)
    (ρℓ := 1) (ρr := 2) (UInt := UInt) hU.1.ne'
  exact ⟨hU, hadm.1, hadm.2, hcons, hvel.1, hvel.2, hpres.1, hpres.2⟩

/-- Strict separation witness between NEW ($\widetilde u = u^{\mathrm{int}} = 2$) and OLD
($\widetilde u = 0$) subcell density reconstructions on an asymmetric contact wave with
$(a^-, a^+, u^{\mathrm{int}}) = (-1, 5, 2)$ and $(\rho_\ell, \bar\rho^{\mathrm{int}}, \rho_r) =
(1, 3/2, 2)$: $\bar\rho^{\mathrm{int,R}}_{\mathrm{NEW}} = 2 \ne 8 / 5 =
\bar\rho^{\mathrm{int,R}}_{\mathrm{OLD}}$. -/
theorem subcellRhoR1D_new_ne_old_air :
    subcellRhoR1D (-1) 5 2 1 (3 / 2) 2 = 2 ∧
      subcellRhoR1D (-1) 5 0 1 (3 / 2) 2 = 8 / 5 ∧
      subcellRhoR1D (-1) 5 2 1 (3 / 2) 2 ≠ subcellRhoR1D (-1) 5 0 1 (3 / 2) 2 := by
  have hnew : subcellRhoR1D (-1) 5 2 1 (3 / 2) 2 = 2 := by
    rw [subcellRhoR1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def,
      minmod_def]
    norm_num
  have hold : subcellRhoR1D (-1) 5 0 1 (3 / 2) 2 = 8 / 5 := by
    rw [subcellRhoR1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def,
      minmod_def]
    norm_num
  exact ⟨hnew, hold, by rw [hnew, hold]; norm_num⟩

end SubcellJump1D

end Papers.arxiv_2405_07620
