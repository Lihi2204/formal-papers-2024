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

public import PaperLib.NumericalAnalysis.FiniteVolume.CartesianGrid
public import Papers.arxiv_2405_07620.Projection1D

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Shifted Subcell Projection for Low-Dissipation Central-Upwind Schemes

Formalization of the two-dimensional foundations and dimension-by-dimension shifted subcell
projection of Sections 1 and 2.3–2.3.1 (up to `L496`) of S. Chu, A. Kurganov, and R. Xin,
*New Low-Dissipation Central-Upwind Schemes. Part II*
(`CKX_Ustar.tex`):

1. **2-D hyperbolic systems of conservation laws and 1-D trace restriction (Eqs. (1.2) and
   (2.20))**:
   classical differential conservation law `Is2DConservationLaw` via `HasDerivAt` with constant,
   planar traveling wave, and non-solution witnesses, exact $y$-independent reduction to
   `Is1DConservationLaw`, and exact 1-D trace restriction along $y = y_k$ (Eq. (2.20)).
2. **Canonical 2-D ideal-gas compressible Euler carrier and $x \leftrightarrow y$ swap symmetry
   (`\S 2.3`)**:
   explicit coordinate constructor `mkEuler2D` into `ℝ × EuclideanSpace ℝ (Fin 2) × ℝ`, exact
   extensionality `eulerState2D_ext`, polytropic pressure `CompressibleEuler.eulerPressureOfCons`,
   admissible domain `CompressibleEuler.eulerAdmissibleSet 2`, directional Euler fluxes
   `eulerFlux2DX` / `eulerFlux2DY`, involutive coordinate transpose `eulerSwapXY` exchanging
   `eulerFlux2DX` and `eulerFlux2DY`, and canonical 1-D embedding `embedEuler1Dto2D`.
3. **Second-order 2-D generalized $\theta$-minmod reconstruction (`\S 2.3`)**:
   directional cell slopes `eulerSlope2DX` and `eulerSlope2DY`, 2-D piecewise-linear interpolant
   `piecewiseLinear2D` over `cellIndex2D`, exact 2-D cell-average preservation
   `cellAverage2DInt_piecewiseLinear2D`, interface edge limits `ldcuLeftX2D`/`ldcuRightX2D` and
   `ldcuLeftY2D`/`ldcuRightY2D`, $x \leftrightarrow y$ transpose laws, and neighbor-range /
   positivity preservation for $\theta \in [0, 2]$.
4. **Dimension-by-dimension 2-D subcell algebraic solver, Jensen shear-kinetic deficit, and
   maximal-jump bounds (`\S 2.3.1`, `L451–496`)**:
   bidirectional equivalence of the 6-equation 2-D subcell system (`L458–473`) with explicit
   subcell momentum and energy formulas, exact continuity of $u$ and $p$ across the shifted
   subcell interface, the nonnegative Jensen shear-kinetic deficit `shearKineticDeficit` relating
   the subcell internal energy to the intermediate cell internal energy, explicit
   `minmod`-limited subcell jumps in both $\rho$ and $\rho v$ (`subcellState2DL`/`subcellState2DR`),
   exact 1-D reduction (`embedEuler1Dto2D`), no-new-extrema and maximal-jump properties for $\rho$
   and $\rho v$, admissibility criterion on `CompressibleEuler.eulerAdmissibleSet 2`, and a
   concrete sheared-air ($\gamma = 7 / 5$) non-vacuity witness with strictly positive shear deficit.

## Main declarations

- `Papers.arxiv_2405_07620`: `Is2DConservationLaw`, `is2DConservationLaw_def`,
  `is2DConservationLaw_iff`, `is2DConservationLaw_const`,
  `is2DConservationLaw_planar_wave`, `not_is2DConservationLaw_mismatch`,
  `is1DConservationLaw_trace_y`, `is2DConservationLaw_of_indep_y`, `mkEuler2D`, `mkEuler2D_def`,
  `mkEuler2D_eta`, `eulerState2D_ext`, `norm_sq_euclideanSpace_fin_two`,
  `eulerPressureOfCons_mkEuler2D`, `eulerPressureOfCons_2d_primitive`,
  `mem_eulerAdmissibleSet_2d_iff`, `eulerFlux2DX`, `eulerFlux2DY`,
  `eulerFlux2DX_mkEuler2D_primitive`, `eulerFlux2DY_mkEuler2D_primitive`, `eulerSwapXY`,
  `eulerFlux2DY_eq_swap`, `eulerFlux2DX_eq_swap`, `embedEuler1Dto2D`, `eulerSlope2DX`,
  `eulerSlope2DY`, `piecewiseLinear2D`, `cellAverage2DInt_piecewiseLinear2D`, `ldcuLeftX2D`,
  `ldcuRightX2D`, `ldcuLeftY2D`, `ldcuRightY2D`, `ldcu2D_density_pos_of_pos`,
  `euler_subcell_system_2d_iff`, `shearKineticDeficit`, `shearKineticDeficit_nonneg`,
  `euler_subcell_2d_pressure_and_internalEnergy`, `subcellMomX2DL`, `subcellMomX2DR`,
  `subcellMomY2DL`, `subcellMomY2DR`, `subcellEnergy2DL`, `subcellEnergy2DR`, `subcellState2DL`,
  `subcellState2DR`, `subcellState2D_conservation`, `subcellState2D_velocityX_eq`,
  `subcellState2D_pressure_eq`, `subcellState2D_internalEnergy_eq`, `subcellState2D_reduce_1d`,
  `subcellRho2DL_mem_uIcc`, `subcellRho2DR_mem_uIcc`, `subcellMomY2DL_mem_uIcc`,
  `subcellMomY2DR_mem_uIcc`, `subcellMomY2DJump_max_of_le`, `subcellMomY2DJump_min_of_ge`,
  `subcellState2D_admissible`, `subcellState2D_admissible_of_constant_velY`,
  `air_sheared_contact_subcell_witness`.

## Source correspondence

- `CKX_Ustar.tex`:
  - Eq. (1.2): `Is2DConservationLaw`.
  - Section 2.3 (`L401–437`): `mkEuler2D`, `eulerFlux2DX`, `eulerFlux2DY`, `eulerSwapXY`,
    `eulerSlope2DX`, `eulerSlope2DY`, `piecewiseLinear2D`, `cellAverage2DInt_piecewiseLinear2D`,
    `ldcuLeftX2D`, `ldcuRightX2D`, `ldcuLeftY2D`, `ldcuRightY2D`.
  - Eq. (2.20): `is1DConservationLaw_trace_y`, `is2DConservationLaw_of_indep_y`.
  - Section 2.3.1 (`L451–496`): `euler_subcell_system_2d_iff`, `shearKineticDeficit`,
    `subcellState2DL`, `subcellState2DR`, `subcellState2D_conservation`,
    `subcellState2D_velocityX_eq`, `subcellState2D_pressure_eq`,
    `subcellState2D_internalEnergy_eq`, `subcellRho2DL_mem_uIcc`, `subcellMomY2DL_mem_uIcc`,
    `subcellMomY2DJump_max_of_le`, `subcellState2D_admissible`.

## Formalization notes

In Section 2.3 (`L432`), the 2-D piecewise-linear reconstruction is written as a formal sum over
$(j, k)$, which `piecewiseLinear2D` realizes cleanly via the half-open uniform partition
`cellIndex2D`. The wave-speed index order in the 2-D energy anti-diffusion terms (`L513–517` and
`L538–542`) is analyzed in `Scheme2D`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_07620

open MeasureTheory NumericalAnalysis.FiniteVolume CompressibleEuler

/-! ### Auxiliary Measure Helper -/

section Helpers

private lemma volume_ae_mem_Ioo_of_le_2d {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x : ℝ, x ∈ Set.uIoc a b → x ∈ Set.Ioo a b := by
  have hae : ∀ᵐ x : ℝ, x ≠ b :=
    MeasureTheory.ae_iff.mpr (by simp [MeasureTheory.measure_singleton])
  filter_upwards [hae] with x hx hmem
  rw [Set.uIoc_of_le hab] at hmem
  exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩

end Helpers

/-! ### 1. Two-Dimensional Hyperbolic Conservation Laws (`\label{1.2}`, `\label{3.17}`) -/

section ConservationLaw2D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Classical two-dimensional hyperbolic conservation law
$\mathbf{U}_t + \mathbf{F}(\mathbf{U})_x + \mathbf{G}(\mathbf{U})_y = \mathbf{0}$ on a
space-time region $S \subseteq \mathbb{R} \times \mathbb{R} \times \mathbb{R}$ (`\label{1.2}`). -/
def Is2DConservationLaw (F G : E → E) (U : ℝ → ℝ → ℝ → E) (S : Set (ℝ × ℝ × ℝ)) : Prop :=
  ∀ x y t : ℝ, (x, y, t) ∈ S →
    ∃ Ut Fx Gy : E,
      HasDerivAt (fun τ ↦ U x y τ) Ut t ∧
        HasDerivAt (fun ξ ↦ F (U ξ y t)) Fx x ∧
        HasDerivAt (fun η ↦ G (U x η t)) Gy y ∧
        Ut + Fx + Gy = 0

/-- Definitional unfolding of `Is2DConservationLaw`. -/
theorem is2DConservationLaw_def (F G : E → E) (U : ℝ → ℝ → ℝ → E) (S : Set (ℝ × ℝ × ℝ)) :
    Is2DConservationLaw F G U S ↔
      ∀ x y t : ℝ, (x, y, t) ∈ S →
        ∃ Ut Fx Gy : E,
          HasDerivAt (fun τ ↦ U x y τ) Ut t ∧
            HasDerivAt (fun ξ ↦ F (U ξ y t)) Fx x ∧
            HasDerivAt (fun η ↦ G (U x η t)) Gy y ∧
            Ut + Fx + Gy = 0 := Iff.rfl

/-- Characterization of `Is2DConservationLaw`. -/
@[simp, grind =]
theorem is2DConservationLaw_iff (F G : E → E) (U : ℝ → ℝ → ℝ → E) (S : Set (ℝ × ℝ × ℝ)) :
    Is2DConservationLaw F G U S ↔
      ∀ x y t : ℝ, (x, y, t) ∈ S →
        ∃ Ut Fx Gy : E,
          HasDerivAt (fun τ ↦ U x y τ) Ut t ∧
            HasDerivAt (fun ξ ↦ F (U ξ y t)) Fx x ∧
            HasDerivAt (fun η ↦ G (U x η t)) Gy y ∧
            Ut + Fx + Gy = 0 := Iff.rfl

/-- Non-vacuity witness: every constant space-time state satisfies `Is2DConservationLaw`. -/
theorem is2DConservationLaw_const (F G : E → E) (U₀ : E) (S : Set (ℝ × ℝ × ℝ)) :
    Is2DConservationLaw F G (fun _ _ _ ↦ U₀) S := fun x y t _ ↦
  ⟨0, 0, 0, hasDerivAt_const t U₀, hasDerivAt_const x (F U₀), hasDerivAt_const y (G U₀),
    by simp⟩

/-- Planar traveling wave witness in 2-D:
$U(x, y, t) = \varphi(k_x x + k_y y - (c_x k_x + c_y k_y) t)$ satisfies `\label{1.2}` for linear
directional fluxes $F(u) = c_x u$ and $G(u) = c_y u$ whenever $\varphi : \mathbb{R} \to E$ is
everywhere differentiable. -/
theorem is2DConservationLaw_planar_wave (cx cy kx ky : ℝ) {φ : ℝ → E}
    (hφ : ∀ s : ℝ, ∃ dφ : E, HasDerivAt φ dφ s) (S : Set (ℝ × ℝ × ℝ)) :
    Is2DConservationLaw (fun u ↦ cx • u) (fun u ↦ cy • u)
      (fun x y t ↦ φ (kx * x + ky * y - (cx * kx + cy * ky) * t)) S := by
  intro x y t _
  rcases hφ (kx * x + ky * y - (cx * kx + cy * ky) * t) with ⟨dφ, hdφ⟩
  refine ⟨(-(cx * kx + cy * ky)) • dφ, (cx * kx) • dφ, (cy * ky) • dφ, ?_, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun τ ↦ kx * x + ky * y - (cx * kx + cy * ky) * τ)
        (-(cx * kx + cy * ky)) t := by
      simpa using ((hasDerivAt_id t).const_mul (cx * kx + cy * ky)).const_sub (kx * x + ky * y)
    exact hdφ.scomp t hlin
  · have hlin : HasDerivAt (fun ξ ↦ kx * ξ + ky * y - (cx * kx + cy * ky) * t) kx x := by
      simpa using (((hasDerivAt_id x).const_mul kx).add_const (ky * y)).sub_const
        ((cx * kx + cy * ky) * t)
    exact (((hdφ.scomp x hlin).const_smul cx).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [smul_smul])
  · have hlin : HasDerivAt (fun η ↦ kx * x + ky * η - (cx * kx + cy * ky) * t) ky y := by
      simpa using (((hasDerivAt_id y).const_mul ky).const_add (kx * x)).sub_const
        ((cx * kx + cy * ky) * t)
    exact (((hdφ.scomp y hlin).const_smul cy).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by rw [smul_smul])
  · rw [← add_smul, ← add_smul, show -(cx * kx + cy * ky) + cx * kx + cy * ky = 0 by ring,
      zero_smul]

/-- Non-tautology witness: $U(x, y, t) = t$ with zero fluxes violates `Is2DConservationLaw`. -/
theorem not_is2DConservationLaw_mismatch :
    ¬ Is2DConservationLaw (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ))
      (fun _ _ t ↦ t) Set.univ := by
  intro h
  rcases h 0 0 0 (Set.mem_univ (0, 0, 0)) with ⟨Ut, Fx, Gy, ht, hx, hy, hsum⟩
  have hut : Ut = 1 := ht.unique (hasDerivAt_id (0 : ℝ))
  have hfx : Fx = 0 := hx.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hgy : Gy = 0 := hy.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  linarith

/-- Linewise 1-D trace restriction (`\label{3.17}`): along a horizontal line $y = y_k$ where the
transverse flux derivative $\mathbf{G}(\mathbf{U}(x, \cdot, t))_y$ vanishes, any 2-D solution of
`\label{1.2}` satisfies the 1-D conservation law `\label{1.1}`. -/
theorem is1DConservationLaw_trace_y {F G : E → E} {U : ℝ → ℝ → ℝ → E}
    {S : Set (ℝ × ℝ × ℝ)} (h2d : Is2DConservationLaw F G U S) (yk : ℝ)
    {Sy : Set (ℝ × ℝ)} (hSy : ∀ x t : ℝ, (x, t) ∈ Sy → (x, yk, t) ∈ S)
    (hGy : ∀ x t : ℝ, (x, t) ∈ Sy → HasDerivAt (fun η ↦ G (U x η t)) 0 yk) :
    Is1DConservationLaw F (fun x t ↦ U x yk t) Sy := by
  intro x t hxt
  rcases h2d x yk t (hSy x t hxt) with ⟨Ut, Fx, Gy, ht, hx, hy, hsum⟩
  have hGy0 : Gy = 0 := hy.unique (hGy x t hxt)
  rw [hGy0, add_zero] at hsum
  exact ⟨Ut, Fx, ht, hx, hsum⟩

/-- Exact $y$-independent lifting: any 1-D conservation law solution extends to a 2-D solution
independent of $y$ for any $y$-flux $G$. -/
theorem is2DConservationLaw_of_indep_y {F : E → E} (G : E → E) {U1 : ℝ → ℝ → E}
    {S1 : Set (ℝ × ℝ)} (h1d : Is1DConservationLaw F U1 S1) :
    Is2DConservationLaw F G (fun x _ t ↦ U1 x t)
      {p : ℝ × ℝ × ℝ | (p.1, p.2.2) ∈ S1} := by
  intro x y t hmem
  rcases h1d x t hmem with ⟨Ut, Fx, ht, hx, hsum⟩
  exact ⟨Ut, Fx, 0, ht, hx, hasDerivAt_const y (G (U1 x t)), by simpa using hsum⟩

end ConservationLaw2D

/-! ### 2. Canonical 2-D Ideal-Gas Compressible Euler Carrier (`\S 2.3`) -/

section EulerCarrier2D

/-- Canonical constructor for 2-D conservative Euler states $(\rho, m_x, m_y, E)$ in
`ℝ × EuclideanSpace ℝ (Fin 2) × ℝ`. -/
def mkEuler2D (ρ mx my E : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (ρ, WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then mx else my), E)

/-- Definitional unfolding of `mkEuler2D`. -/
theorem mkEuler2D_def (ρ mx my E : ℝ) :
    mkEuler2D ρ mx my E =
      (ρ, WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then mx else my), E) := rfl

@[simp, grind =] theorem mkEuler2D_fst (ρ mx my E : ℝ) : (mkEuler2D ρ mx my E).1 = ρ := rfl
@[simp, grind =] theorem mkEuler2D_momentum_zero (ρ mx my E : ℝ) :
    (mkEuler2D ρ mx my E).2.1 0 = mx := rfl
@[simp, grind =] theorem mkEuler2D_momentum_one (ρ mx my E : ℝ) :
    (mkEuler2D ρ mx my E).2.1 1 = my := rfl
@[simp, grind =] theorem mkEuler2D_energy (ρ mx my E : ℝ) : (mkEuler2D ρ mx my E).2.2 = E := rfl

/-- Eta expansion for 2-D conservative Euler states via `mkEuler2D`. -/
theorem mkEuler2D_eta (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    mkEuler2D U.1 (U.2.1 0) (U.2.1 1) U.2.2 = U := by
  rcases U with ⟨ρ, m, E⟩
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  ext i; fin_cases i <;> rfl

/-- Extensionality for 2-D conservative Euler states in `ℝ × EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem eulerState2D_ext {U V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (h1 : U.1 = V.1) (hx : U.2.1 0 = V.2.1 0) (hy : U.2.1 1 = V.2.1 1)
    (h2 : U.2.2 = V.2.2) : U = V := by
  rw [← mkEuler2D_eta U, ← mkEuler2D_eta V, h1, hx, hy, h2]

@[simp, grind =]
theorem mkEuler2D_add (ρ₁ mx₁ my₁ E₁ ρ₂ mx₂ my₂ E₂ : ℝ) :
    mkEuler2D ρ₁ mx₁ my₁ E₁ + mkEuler2D ρ₂ mx₂ my₂ E₂ =
      mkEuler2D (ρ₁ + ρ₂) (mx₁ + mx₂) (my₁ + my₂) (E₁ + E₂) :=
  eulerState2D_ext rfl rfl rfl rfl

@[simp, grind =]
theorem mkEuler2D_smul (c ρ mx my E : ℝ) :
    c • mkEuler2D ρ mx my E = mkEuler2D (c * ρ) (c * mx) (c * my) (c * E) :=
  eulerState2D_ext rfl rfl rfl rfl

/-- Squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)` equals the sum of squared components. -/
theorem norm_sq_euclideanSpace_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- Polytropic pressure of `mkEuler2D ρ mx my E`. -/
theorem eulerPressureOfCons_mkEuler2D (γ ρ mx my E : ℝ) :
    eulerPressureOfCons γ (mkEuler2D ρ mx my E) =
      (γ - 1) * (E - (mx ^ 2 + my ^ 2) / (2 * ρ)) := by
  rw [eulerPressureOfCons_def, mkEuler2D_fst, mkEuler2D_energy,
    norm_sq_euclideanSpace_fin_two, mkEuler2D_momentum_zero, mkEuler2D_momentum_one]

/-- Primitive-variable form $p = (\gamma - 1)\bigl[E - \frac{\rho}{2}(u^2 + v^2)\bigr]$ of 2-D
pressure when $\rho \ne 0$. -/
theorem eulerPressureOfCons_2d_primitive (γ : ℝ) {ρ u v E : ℝ} (hρ : ρ ≠ 0) :
    eulerPressureOfCons γ (mkEuler2D ρ (ρ * u) (ρ * v) E) =
      (γ - 1) * (E - ρ / 2 * (u ^ 2 + v ^ 2)) := by
  rw [eulerPressureOfCons_mkEuler2D]
  have hkin : ((ρ * u) ^ 2 + (ρ * v) ^ 2) / (2 * ρ) = ρ / 2 * (u ^ 2 + v ^ 2) := by
    field_simp [hρ]
  rw [hkin]

/-- Equivalence characterization for physical admissibility
`mkEuler2D ρ mx my E ∈ eulerAdmissibleSet 2`. -/
theorem mem_eulerAdmissibleSet_2d_iff (ρ mx my E : ℝ) :
    mkEuler2D ρ mx my E ∈ eulerAdmissibleSet 2 ↔
      0 < ρ ∧ 0 < E - (mx ^ 2 + my ^ 2) / (2 * ρ) := by
  rw [mem_eulerAdmissibleSet_iff, mkEuler2D_fst, mkEuler2D_energy,
    norm_sq_euclideanSpace_fin_two, mkEuler2D_momentum_zero, mkEuler2D_momentum_one]

/-- Canonical 2-D Euler $x$-flux $\mathbf{F}(\mathbf{U})$ (`\S 2.3`) as the `d = 2`,
direction `0` specialization of `CompressibleEuler.eulerFlux`. -/
def eulerFlux2DX (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  eulerFlux γ 0 U

/-- Canonical 2-D Euler $y$-flux $\mathbf{G}(\mathbf{U})$ (`\S 2.3`) as the `d = 2`,
direction `1` specialization of `CompressibleEuler.eulerFlux`. -/
def eulerFlux2DY (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  eulerFlux γ 1 U

theorem eulerFlux2DX_def (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerFlux2DX γ U = eulerFlux γ 0 U := rfl

theorem eulerFlux2DY_def (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerFlux2DY γ U = eulerFlux γ 1 U := rfl

@[simp, grind =] theorem eulerFlux2DX_fst (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ U).1 = U.2.1 0 := eulerFlux_fst γ 0 U

@[simp, grind =] theorem eulerFlux2DX_momentum_zero (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ U).2.1 0 = (U.2.1 0) ^ 2 / U.1 + eulerPressureOfCons γ U := by
  rw [eulerFlux2DX_def, eulerFlux_momentum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
  ring

@[simp, grind =] theorem eulerFlux2DX_momentum_one (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ U).2.1 1 = U.2.1 0 * U.2.1 1 / U.1 := by
  rw [eulerFlux2DX_def, eulerFlux_momentum]
  simp; ring

@[simp, grind =] theorem eulerFlux2DX_energy (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DX γ U).2.2 = (U.2.2 + eulerPressureOfCons γ U) * (U.2.1 0 / U.1) :=
  eulerFlux_energy γ 0 U

@[simp, grind =] theorem eulerFlux2DY_fst (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ U).1 = U.2.1 1 := eulerFlux_fst γ 1 U

@[simp, grind =] theorem eulerFlux2DY_momentum_zero (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ U).2.1 0 = U.2.1 0 * U.2.1 1 / U.1 := by
  rw [eulerFlux2DY_def, eulerFlux_momentum]
  simp; ring

@[simp, grind =] theorem eulerFlux2DY_momentum_one (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ U).2.1 1 = (U.2.1 1) ^ 2 / U.1 + eulerPressureOfCons γ U := by
  rw [eulerFlux2DY_def, eulerFlux_momentum]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
  ring

@[simp, grind =] theorem eulerFlux2DY_energy (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerFlux2DY γ U).2.2 = (U.2.2 + eulerPressureOfCons γ U) * (U.2.1 1 / U.1) :=
  eulerFlux_energy γ 1 U

/-- Primitive-variable form $\mathbf{F}(\rho, \rho u, \rho v, E) =
(\rho u, \rho u^2 + p, \rho u v, u(E + p))^\top$ (`\S 2.3`) whenever $\rho \ne 0$. -/
theorem eulerFlux2DX_mkEuler2D_primitive (γ : ℝ) {ρ u v E : ℝ} (hρ : ρ ≠ 0) :
    eulerFlux2DX γ (mkEuler2D ρ (ρ * u) (ρ * v) E) =
      mkEuler2D (ρ * u)
        (ρ * u ^ 2 + eulerPressureOfCons γ (mkEuler2D ρ (ρ * u) (ρ * v) E))
        (ρ * u * v)
        (u * (E + eulerPressureOfCons γ (mkEuler2D ρ (ρ * u) (ρ * v) E))) := by
  refine eulerState2D_ext rfl ?_ ?_ ?_
  · rw [eulerFlux2DX_momentum_zero, mkEuler2D_fst, mkEuler2D_momentum_zero, mkEuler2D_momentum_zero]
    field_simp [hρ]
  · rw [eulerFlux2DX_momentum_one, mkEuler2D_fst, mkEuler2D_momentum_zero, mkEuler2D_momentum_one,
      mkEuler2D_momentum_one]
    field_simp [hρ]
  · rw [eulerFlux2DX_energy, mkEuler2D_energy, mkEuler2D_fst, mkEuler2D_momentum_zero,
      mkEuler2D_energy]
    field_simp [hρ]

/-- Primitive-variable form $\mathbf{G}(\rho, \rho u, \rho v, E) =
(\rho v, \rho u v, \rho v^2 + p, v(E + p))^\top$ (`\S 2.3`) whenever $\rho \ne 0$. -/
theorem eulerFlux2DY_mkEuler2D_primitive (γ : ℝ) {ρ u v E : ℝ} (hρ : ρ ≠ 0) :
    eulerFlux2DY γ (mkEuler2D ρ (ρ * u) (ρ * v) E) =
      mkEuler2D (ρ * v)
        (ρ * u * v)
        (ρ * v ^ 2 + eulerPressureOfCons γ (mkEuler2D ρ (ρ * u) (ρ * v) E))
        (v * (E + eulerPressureOfCons γ (mkEuler2D ρ (ρ * u) (ρ * v) E))) := by
  refine eulerState2D_ext rfl ?_ ?_ ?_
  · rw [eulerFlux2DY_momentum_zero, mkEuler2D_fst, mkEuler2D_momentum_zero,
      mkEuler2D_momentum_one, mkEuler2D_momentum_zero]
    field_simp [hρ]
  · rw [eulerFlux2DY_momentum_one, mkEuler2D_fst, mkEuler2D_momentum_one, mkEuler2D_momentum_one]
    field_simp [hρ]
  · rw [eulerFlux2DY_energy, mkEuler2D_energy, mkEuler2D_fst, mkEuler2D_momentum_one,
      mkEuler2D_energy]
    field_simp [hρ]

/-- Coordinate-transpose involution $x \leftrightarrow y$ exchanging $x$- and $y$-momenta on 2-D
conservative Euler states. -/
def eulerSwapXY (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D U.1 (U.2.1 1) (U.2.1 0) U.2.2

theorem eulerSwapXY_def (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerSwapXY U = mkEuler2D U.1 (U.2.1 1) (U.2.1 0) U.2.2 := rfl

@[simp, grind =] theorem eulerSwapXY_fst (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerSwapXY U).1 = U.1 := rfl
@[simp, grind =] theorem eulerSwapXY_momentum_zero (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerSwapXY U).2.1 0 = U.2.1 1 := rfl
@[simp, grind =] theorem eulerSwapXY_momentum_one (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerSwapXY U).2.1 1 = U.2.1 0 := rfl
@[simp, grind =] theorem eulerSwapXY_energy (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (eulerSwapXY U).2.2 = U.2.2 := rfl

@[simp, grind =] theorem eulerSwapXY_involutive (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerSwapXY (eulerSwapXY U) = U :=
  eulerState2D_ext rfl rfl rfl rfl

theorem eulerSwapXY_add (U V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerSwapXY (U + V) = eulerSwapXY U + eulerSwapXY V :=
  eulerState2D_ext rfl rfl rfl rfl

theorem eulerSwapXY_smul (c : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerSwapXY (c • U) = c • eulerSwapXY U :=
  eulerState2D_ext rfl rfl rfl rfl

/-- Pressure invariance under the $x \leftrightarrow y$ momentum transpose `eulerSwapXY`. -/
@[simp, grind =]
theorem eulerPressureOfCons_eulerSwapXY (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerPressureOfCons γ (eulerSwapXY U) = eulerPressureOfCons γ U := by
  rw [eulerPressureOfCons_def, eulerPressureOfCons_def, eulerSwapXY_fst, eulerSwapXY_energy,
    norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two, eulerSwapXY_momentum_zero,
    eulerSwapXY_momentum_one, add_comm]

/-- Physical admissibility equivalence under `eulerSwapXY`. -/
theorem eulerSwapXY_mem_eulerAdmissibleSet_iff (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerSwapXY U ∈ eulerAdmissibleSet 2 ↔ U ∈ eulerAdmissibleSet 2 := by
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, eulerSwapXY_fst, eulerSwapXY_energy,
    norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two, eulerSwapXY_momentum_zero,
    eulerSwapXY_momentum_one, add_comm]

/-- Exact $x \leftrightarrow y$ symmetry: $\mathbf{G}(\mathbf{U}) =
\mathrm{swap}(\mathbf{F}(\mathrm{swap}(\mathbf{U})))$. -/
theorem eulerFlux2DY_eq_swap (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerFlux2DY γ U = eulerSwapXY (eulerFlux2DX γ (eulerSwapXY U)) := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]

/-- Dual $x \leftrightarrow y$ symmetry: $\mathbf{F}(\mathbf{U}) =
\mathrm{swap}(\mathbf{G}(\mathrm{swap}(\mathbf{U})))$. -/
theorem eulerFlux2DX_eq_swap (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    eulerFlux2DX γ U = eulerSwapXY (eulerFlux2DY γ (eulerSwapXY U)) := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp [mul_comm]

/-- Canonical 1-D-to-2-D embedding $(\rho, m, E) \mapsto (\rho, m, 0, E)$. -/
def embedEuler1Dto2D (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D U.1 (U.2.1 0) 0 U.2.2

theorem embedEuler1Dto2D_def (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    embedEuler1Dto2D U = mkEuler2D U.1 (U.2.1 0) 0 U.2.2 := rfl

@[simp, grind =] theorem embedEuler1Dto2D_fst (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (embedEuler1Dto2D U).1 = U.1 := rfl
@[simp, grind =] theorem embedEuler1Dto2D_momentum_zero (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (embedEuler1Dto2D U).2.1 0 = U.2.1 0 := rfl
@[simp, grind =] theorem embedEuler1Dto2D_momentum_one (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (embedEuler1Dto2D U).2.1 1 = 0 := rfl
@[simp, grind =] theorem embedEuler1Dto2D_energy (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    (embedEuler1Dto2D U).2.2 = U.2.2 := rfl

theorem embedEuler1Dto2D_add (U V : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    embedEuler1Dto2D (U + V) = embedEuler1Dto2D U + embedEuler1Dto2D V :=
  eulerState2D_ext rfl rfl (by simp) rfl

theorem embedEuler1Dto2D_smul (c : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    embedEuler1Dto2D (c • U) = c • embedEuler1Dto2D U :=
  eulerState2D_ext rfl rfl (by simp) rfl

/-- Pressure preservation under `embedEuler1Dto2D`. -/
@[simp, grind =]
theorem eulerPressureOfCons_embedEuler1Dto2D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    eulerPressureOfCons γ (embedEuler1Dto2D U) = eulerPressureOfCons γ U := by
  rw [eulerPressureOfCons_def, eulerPressureOfCons_def, embedEuler1Dto2D_fst,
    embedEuler1Dto2D_energy, norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_one,
    embedEuler1Dto2D_momentum_zero, embedEuler1Dto2D_momentum_one]
  ring

/-- Physical admissibility equivalence under `embedEuler1Dto2D`. -/
theorem embedEuler1Dto2D_mem_eulerAdmissibleSet_iff (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    embedEuler1Dto2D U ∈ eulerAdmissibleSet 2 ↔ U ∈ eulerAdmissibleSet 1 := by
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, embedEuler1Dto2D_fst,
    embedEuler1Dto2D_energy, norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_one,
    embedEuler1Dto2D_momentum_zero, embedEuler1Dto2D_momentum_one]
  simp

/-- Exact 1-D-to-2-D flux compatibility: `eulerFlux2DX` commutes with `embedEuler1Dto2D`. -/
theorem eulerFlux2DX_embedEuler1Dto2D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    eulerFlux2DX γ (embedEuler1Dto2D U) = embedEuler1Dto2D (eulerFlux1D γ U) := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp

/-- Exact 1-D-to-2-D $y$-flux reduction: along zero $y$-velocity states `embedEuler1Dto2D U`,
$\mathbf{G}$ has zero mass, $x$-momentum, and energy components and equals
$(0, 0, p(\mathbf{U}), 0)^\top$. -/
theorem eulerFlux2DY_embedEuler1Dto2D (γ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    eulerFlux2DY γ (embedEuler1Dto2D U) =
      mkEuler2D 0 0 (eulerPressureOfCons γ U) 0 := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> simp

end EulerCarrier2D

/-! ### 3. Second-Order 2-D Generalized $\theta$-Minmod Reconstruction (`\S 2.3`) -/

section Reconstruction2D

/-- Componentwise $x$-slope $(\mathbf{U}_x)_{j,k}$ via generalized $\theta$-minmod (`\S 2.3`). -/
def eulerSlope2DX (θ dx : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (genMinmodSlope θ dx (U (j - 1) k).1 (U j k).1 (U (j + 1) k).1)
    (genMinmodSlope θ dx ((U (j - 1) k).2.1 0) ((U j k).2.1 0) ((U (j + 1) k).2.1 0))
    (genMinmodSlope θ dx ((U (j - 1) k).2.1 1) ((U j k).2.1 1) ((U (j + 1) k).2.1 1))
    (genMinmodSlope θ dx (U (j - 1) k).2.2 (U j k).2.2 (U (j + 1) k).2.2)

/-- Componentwise $y$-slope $(\mathbf{U}_y)_{j,k}$ via generalized $\theta$-minmod (`\S 2.3`). -/
def eulerSlope2DY (θ dy : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (genMinmodSlope θ dy (U j (k - 1)).1 (U j k).1 (U j (k + 1)).1)
    (genMinmodSlope θ dy ((U j (k - 1)).2.1 0) ((U j k).2.1 0) ((U j (k + 1)).2.1 0))
    (genMinmodSlope θ dy ((U j (k - 1)).2.1 1) ((U j k).2.1 1) ((U j (k + 1)).2.1 1))
    (genMinmodSlope θ dy (U j (k - 1)).2.2 (U j k).2.2 (U j (k + 1)).2.2)

theorem eulerSlope2DX_def (θ dx : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    eulerSlope2DX θ dx U j k =
      mkEuler2D
        (genMinmodSlope θ dx (U (j - 1) k).1 (U j k).1 (U (j + 1) k).1)
        (genMinmodSlope θ dx ((U (j - 1) k).2.1 0) ((U j k).2.1 0) ((U (j + 1) k).2.1 0))
        (genMinmodSlope θ dx ((U (j - 1) k).2.1 1) ((U j k).2.1 1) ((U (j + 1) k).2.1 1))
        (genMinmodSlope θ dx (U (j - 1) k).2.2 (U j k).2.2 (U (j + 1) k).2.2) := rfl

theorem eulerSlope2DY_def (θ dy : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    eulerSlope2DY θ dy U j k =
      mkEuler2D
        (genMinmodSlope θ dy (U j (k - 1)).1 (U j k).1 (U j (k + 1)).1)
        (genMinmodSlope θ dy ((U j (k - 1)).2.1 0) ((U j k).2.1 0) ((U j (k + 1)).2.1 0))
        (genMinmodSlope θ dy ((U j (k - 1)).2.1 1) ((U j k).2.1 1) ((U j (k + 1)).2.1 1))
        (genMinmodSlope θ dy (U j (k - 1)).2.2 (U j k).2.2 (U j (k + 1)).2.2) := rfl

/-- Second-order 2-D piecewise-linear interpolant
$\sum_{j,k} [\bar{\mathbf{U}}_{j,k} + (\mathbf{U}_x)_{j,k}(x - x_j) +
(\mathbf{U}_y)_{j,k}(y - y_k)] \mathcal{X}_{C_{j,k}}(x, y)$ (`\S 2.3`). -/
def piecewiseLinear2D (dx dy θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (x y : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  U (cellIndex2D dx dy (x, y)).1 (cellIndex2D dx dy (x, y)).2 +
    (x - cellCenter dx (cellIndex2D dx dy (x, y)).1) •
      eulerSlope2DX θ dx U (cellIndex2D dx dy (x, y)).1 (cellIndex2D dx dy (x, y)).2 +
    (y - cellCenter dy (cellIndex2D dx dy (x, y)).2) •
      eulerSlope2DY θ dy U (cellIndex2D dx dy (x, y)).1 (cellIndex2D dx dy (x, y)).2

theorem piecewiseLinear2D_def (dx dy θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (x y : ℝ) :
    piecewiseLinear2D dx dy θ U x y =
      U (cellIndex2D dx dy (x, y)).1 (cellIndex2D dx dy (x, y)).2 +
        (x - cellCenter dx (cellIndex2D dx dy (x, y)).1) •
          eulerSlope2DX θ dx U (cellIndex2D dx dy (x, y)).1 (cellIndex2D dx dy (x, y)).2 +
        (y - cellCenter dy (cellIndex2D dx dy (x, y)).2) •
          eulerSlope2DY θ dy U (cellIndex2D dx dy (x, y)).1 (cellIndex2D dx dy (x, y)).2 := rfl

/-- On any uniform mesh $\Delta x, \Delta y > 0$, `piecewiseLinear2D` preserves every cell average
$\bar{\mathbf{U}}_{j,k}$ under `cellAverage2DInt`. -/
theorem cellAverage2DInt_piecewiseLinear2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    cellAverage2DInt dx dy (piecewiseLinear2D dx dy θ U) j k = U j k := by
  have heq : ∀ x ∈ Set.Ioo (cellLeftEdge dx j) (cellRightEdge dx j),
      ∀ y ∈ Set.Ioo (cellLeftEdge dy k) (cellRightEdge dy k),
        piecewiseLinear2D dx dy θ U x y =
          U j k + (x - cellCenter dx j) • eulerSlope2DX θ dx U j k +
            (y - cellCenter dy k) • eulerSlope2DY θ dy U j k := by
    intro x hx y hy
    have hidx : (j, k) = cellIndex2D dx dy (x, y) :=
      eq_cellIndex2D_of_isCellIndex2D hdx hdy
        ((isCellIndex2D_iff dx dy (x, y) j k).mpr ⟨⟨hx.1.le, hx.2⟩, ⟨hy.1.le, hy.2⟩⟩)
    have h1 : (cellIndex2D dx dy (x, y)).1 = j := congrArg Prod.fst hidx.symm
    have h2 : (cellIndex2D dx dy (x, y)).2 = k := congrArg Prod.snd hidx.symm
    rw [piecewiseLinear2D_def, h1, h2]
  have hlex : cellLeftEdge dx j ≤ cellRightEdge dx j := (cellLeftEdge_lt_cellRightEdge hdx j).le
  have hley : cellLeftEdge dy k ≤ cellRightEdge dy k := (cellLeftEdge_lt_cellRightEdge hdy k).le
  have houter :
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
          ∫ y in cellLeftEdge dy k..cellRightEdge dy k, piecewiseLinear2D dx dy θ U x y =
        ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
          ∫ y in cellLeftEdge dy k..cellRightEdge dy k,
            (U j k + (x - cellCenter dx j) • eulerSlope2DX θ dx U j k +
              (y - cellCenter dy k) • eulerSlope2DY θ dy U j k) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume_ae_mem_Ioo_of_le_2d hlex] with x hx hmemx
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume_ae_mem_Ioo_of_le_2d hley] with y hy hmemy
    exact heq x (hx hmemx) y (hy hmemy)
  rw [cellAverage2DInt_def, houter]
  exact cellAverage2DInt_bilinear_centered hdx.ne' hdy.ne' (U j k)
    (eulerSlope2DX θ dx U j k) (eulerSlope2DY θ dy U j k) j k

/-- Reconstructed edge limit $\mathbf{U}_{j+1/2,k}^-$ from cell $C_{j,k}$. -/
def ldcuLeftX2D (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (genMusclRightMinus θ (U (j - 1) k).1 (U j k).1 (U (j + 1) k).1)
    (genMusclRightMinus θ ((U (j - 1) k).2.1 0) ((U j k).2.1 0) ((U (j + 1) k).2.1 0))
    (genMusclRightMinus θ ((U (j - 1) k).2.1 1) ((U j k).2.1 1) ((U (j + 1) k).2.1 1))
    (genMusclRightMinus θ (U (j - 1) k).2.2 (U j k).2.2 (U (j + 1) k).2.2)

/-- Reconstructed edge limit $\mathbf{U}_{j+1/2,k}^+$ from cell $C_{j+1,k}$. -/
def ldcuRightX2D (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (genMusclLeftPlus θ (U j k).1 (U (j + 1) k).1 (U (j + 2) k).1)
    (genMusclLeftPlus θ ((U j k).2.1 0) ((U (j + 1) k).2.1 0) ((U (j + 2) k).2.1 0))
    (genMusclLeftPlus θ ((U j k).2.1 1) ((U (j + 1) k).2.1 1) ((U (j + 2) k).2.1 1))
    (genMusclLeftPlus θ (U j k).2.2 (U (j + 1) k).2.2 (U (j + 2) k).2.2)

/-- Reconstructed edge limit $\mathbf{U}_{j,k+1/2}^-$ from cell $C_{j,k}$. -/
def ldcuLeftY2D (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (genMusclRightMinus θ (U j (k - 1)).1 (U j k).1 (U j (k + 1)).1)
    (genMusclRightMinus θ ((U j (k - 1)).2.1 0) ((U j k).2.1 0) ((U j (k + 1)).2.1 0))
    (genMusclRightMinus θ ((U j (k - 1)).2.1 1) ((U j k).2.1 1) ((U j (k + 1)).2.1 1))
    (genMusclRightMinus θ (U j (k - 1)).2.2 (U j k).2.2 (U j (k + 1)).2.2)

/-- Reconstructed edge limit $\mathbf{U}_{j,k+1/2}^+$ from cell $C_{j,k+1}$. -/
def ldcuRightY2D (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (genMusclLeftPlus θ (U j k).1 (U j (k + 1)).1 (U j (k + 2)).1)
    (genMusclLeftPlus θ ((U j k).2.1 0) ((U j (k + 1)).2.1 0) ((U j (k + 2)).2.1 0))
    (genMusclLeftPlus θ ((U j k).2.1 1) ((U j (k + 1)).2.1 1) ((U j (k + 2)).2.1 1))
    (genMusclLeftPlus θ (U j k).2.2 (U j (k + 1)).2.2 (U j (k + 2)).2.2)

theorem ldcuLeftX2D_def (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuLeftX2D θ U j k =
      mkEuler2D
        (genMusclRightMinus θ (U (j - 1) k).1 (U j k).1 (U (j + 1) k).1)
        (genMusclRightMinus θ ((U (j - 1) k).2.1 0) ((U j k).2.1 0) ((U (j + 1) k).2.1 0))
        (genMusclRightMinus θ ((U (j - 1) k).2.1 1) ((U j k).2.1 1) ((U (j + 1) k).2.1 1))
        (genMusclRightMinus θ (U (j - 1) k).2.2 (U j k).2.2 (U (j + 1) k).2.2) := rfl

theorem ldcuRightX2D_def (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuRightX2D θ U j k =
      mkEuler2D
        (genMusclLeftPlus θ (U j k).1 (U (j + 1) k).1 (U (j + 2) k).1)
        (genMusclLeftPlus θ ((U j k).2.1 0) ((U (j + 1) k).2.1 0) ((U (j + 2) k).2.1 0))
        (genMusclLeftPlus θ ((U j k).2.1 1) ((U (j + 1) k).2.1 1) ((U (j + 2) k).2.1 1))
        (genMusclLeftPlus θ (U j k).2.2 (U (j + 1) k).2.2 (U (j + 2) k).2.2) := rfl

theorem ldcuLeftY2D_def (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuLeftY2D θ U j k =
      mkEuler2D
        (genMusclRightMinus θ (U j (k - 1)).1 (U j k).1 (U j (k + 1)).1)
        (genMusclRightMinus θ ((U j (k - 1)).2.1 0) ((U j k).2.1 0) ((U j (k + 1)).2.1 0))
        (genMusclRightMinus θ ((U j (k - 1)).2.1 1) ((U j k).2.1 1) ((U j (k + 1)).2.1 1))
        (genMusclRightMinus θ (U j (k - 1)).2.2 (U j k).2.2 (U j (k + 1)).2.2) := rfl

theorem ldcuRightY2D_def (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuRightY2D θ U j k =
      mkEuler2D
        (genMusclLeftPlus θ (U j k).1 (U j (k + 1)).1 (U j (k + 2)).1)
        (genMusclLeftPlus θ ((U j k).2.1 0) ((U j (k + 1)).2.1 0) ((U j (k + 2)).2.1 0))
        (genMusclLeftPlus θ ((U j k).2.1 1) ((U j (k + 1)).2.1 1) ((U j (k + 2)).2.1 1))
        (genMusclLeftPlus θ (U j k).2.2 (U j (k + 1)).2.2 (U j (k + 2)).2.2) := rfl

private lemma musclL_eq {dx : ℝ} (hdx : 0 < dx) (θ a b c : ℝ) :
    genMusclLeftPlus θ a b c = b - (dx / 2) * genMinmodSlope θ dx a b c := by
  rw [genMusclLeftPlus_def, ← dx_mul_genMinmodSlope hdx]; ring

private lemma musclR_eq {dx : ℝ} (hdx : 0 < dx) (θ a b c : ℝ) :
    genMusclRightMinus θ a b c = b + (dx / 2) * genMinmodSlope θ dx a b c := by
  rw [genMusclRightMinus_def, ← dx_mul_genMinmodSlope hdx]; ring

/-- `ldcuLeftX2D` agrees with $\bar{\mathbf{U}}_{j,k} + \frac{\Delta x}{2}(\mathbf{U}_x)_{j,k}$. -/
theorem ldcuLeftX2D_eq_linear {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuLeftX2D θ U j k = U j k + (dx / 2) • eulerSlope2DX θ dx U j k := by
  rw [ldcuLeftX2D_def, eulerSlope2DX_def]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> exact musclR_eq hdx _ _ _ _

/-- `ldcuRightX2D` agrees with
$\bar{\mathbf{U}}_{j+1,k} - \frac{\Delta x}{2}(\mathbf{U}_x)_{j+1,k}$. -/
theorem ldcuRightX2D_eq_linear {dx : ℝ} (hdx : 0 < dx) (θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuRightX2D θ U j k = U (j + 1) k - (dx / 2) • eulerSlope2DX θ dx U (j + 1) k := by
  rw [ldcuRightX2D_def, eulerSlope2DX_def, add_sub_cancel_right,
    show (j + 1 + 1 : ℤ) = j + 2 by ring]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> exact musclL_eq hdx _ _ _ _

/-- $x \leftrightarrow y$ symmetry: `ldcuLeftY2D` equals `eulerSwapXY` of `ldcuLeftX2D` on
transposed data. -/
theorem ldcuLeftY2D_eq_swap (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuLeftY2D θ U j k =
      eulerSwapXY (ldcuLeftX2D θ (fun k' j' ↦ eulerSwapXY (U j' k')) k j) := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> rfl

/-- $x \leftrightarrow y$ symmetry: `ldcuRightY2D` equals `eulerSwapXY` of `ldcuRightX2D` on
transposed data. -/
theorem ldcuRightY2D_eq_swap (θ : ℝ) (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuRightY2D θ U j k =
      eulerSwapXY (ldcuRightX2D θ (fun k' j' ↦ eulerSwapXY (U j' k')) k j) := by
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> rfl

/-- `ldcuLeftY2D` agrees with $\bar{\mathbf{U}}_{j,k} + \frac{\Delta y}{2}(\mathbf{U}_y)_{j,k}$. -/
theorem ldcuLeftY2D_eq_linear {dy : ℝ} (hdy : 0 < dy) (θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuLeftY2D θ U j k = U j k + (dy / 2) • eulerSlope2DY θ dy U j k := by
  rw [ldcuLeftY2D_def, eulerSlope2DY_def]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> exact musclR_eq hdy _ _ _ _

/-- `ldcuRightY2D` agrees with
$\bar{\mathbf{U}}_{j,k+1} - \frac{\Delta y}{2}(\mathbf{U}_y)_{j,k+1}$. -/
theorem ldcuRightY2D_eq_linear {dy : ℝ} (hdy : 0 < dy) (θ : ℝ)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    ldcuRightY2D θ U j k = U j (k + 1) - (dy / 2) • eulerSlope2DY θ dy U j (k + 1) := by
  rw [ldcuRightY2D_def, eulerSlope2DY_def, add_sub_cancel_right,
    show (k + 1 + 1 : ℤ) = k + 2 by ring]
  refine eulerState2D_ext ?_ ?_ ?_ ?_ <;> exact musclL_eq hdy _ _ _ _

private lemma mem_uIcc_of_min_max {x a b : ℝ} (hlo : min a b ≤ x) (hhi : x ≤ max a b) :
    x ∈ Set.uIcc a b := by
  rw [Set.mem_uIcc]
  rcases le_total a b with h | h
  · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; exact Or.inl ⟨hlo, hhi⟩
  · rw [min_eq_right h] at hlo; rw [max_eq_left h] at hhi; exact Or.inr ⟨hlo, hhi⟩

/-- Neighbor-range preservation for reconstructed $x$-face density (`ldcuLeftX2D`) when
$\theta \in [0, 2]$. -/
theorem ldcuLeftX2D_fst_mem_uIcc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    (ldcuLeftX2D θ U j k).1 ∈ Set.uIcc (U j k).1 (U (j + 1) k).1 := by
  have hm := genMusclRightMinus_mem_Icc hθ0 hθ2 (U (j - 1) k).1 (U j k).1 (U (j + 1) k).1
  rw [ldcuLeftX2D_def, mkEuler2D_fst]
  exact mem_uIcc_of_min_max hm.1 hm.2

/-- Neighbor-range preservation for reconstructed $x$-face density (`ldcuRightX2D`) when
$\theta \in [0, 2]$. -/
theorem ldcuRightX2D_fst_mem_uIcc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    (ldcuRightX2D θ U j k).1 ∈ Set.uIcc (U j k).1 (U (j + 1) k).1 := by
  have hm := genMusclLeftPlus_mem_Icc hθ0 hθ2 (U j k).1 (U (j + 1) k).1 (U (j + 2) k).1
  rw [ldcuRightX2D_def, mkEuler2D_fst]
  exact mem_uIcc_of_min_max hm.1 hm.2

/-- Neighbor-range preservation for reconstructed $y$-face density (`ldcuLeftY2D`) when
$\theta \in [0, 2]$. -/
theorem ldcuLeftY2D_fst_mem_uIcc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    (ldcuLeftY2D θ U j k).1 ∈ Set.uIcc (U j k).1 (U j (k + 1)).1 := by
  rw [ldcuLeftY2D_eq_swap, eulerSwapXY_fst]
  exact ldcuLeftX2D_fst_mem_uIcc hθ0 hθ2 (fun k' j' ↦ eulerSwapXY (U j' k')) k j

/-- Neighbor-range preservation for reconstructed $y$-face density (`ldcuRightY2D`) when
$\theta \in [0, 2]$. -/
theorem ldcuRightY2D_fst_mem_uIcc {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (j k : ℤ) :
    (ldcuRightY2D θ U j k).1 ∈ Set.uIcc (U j k).1 (U j (k + 1)).1 := by
  rw [ldcuRightY2D_eq_swap, eulerSwapXY_fst]
  exact ldcuRightX2D_fst_mem_uIcc hθ0 hθ2 (fun k' j' ↦ eulerSwapXY (U j' k')) k j

/-- Positivity of all four 2-D interface densities at $\theta = \mathrm{ldcuTheta} = 13 / 10$. -/
theorem ldcu2D_density_pos_of_pos (U : ℤ → ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (hpos : ∀ j' k' : ℤ, 0 < (U j' k').1) (j k : ℤ) :
    0 < (ldcuLeftX2D ldcuTheta U j k).1 ∧ 0 < (ldcuRightX2D ldcuTheta U j k).1 ∧
      0 < (ldcuLeftY2D ldcuTheta U j k).1 ∧ 0 < (ldcuRightY2D ldcuTheta U j k).1 := by
  have hxL := ldcuLeftX2D_fst_mem_uIcc zero_le_ldcuTheta ldcuTheta_le_two U j k
  have hxR := ldcuRightX2D_fst_mem_uIcc zero_le_ldcuTheta ldcuTheta_le_two U j k
  have hyL := ldcuLeftY2D_fst_mem_uIcc zero_le_ldcuTheta ldcuTheta_le_two U j k
  have hyR := ldcuRightY2D_fst_mem_uIcc zero_le_ldcuTheta ldcuTheta_le_two U j k
  rw [Set.mem_uIcc] at hxL hxR hyL hyR
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hxL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hpos _ _).trans_le h1
  · rcases hxR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hpos _ _).trans_le h1
  · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hpos _ _).trans_le h1
  · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hpos _ _).trans_le h1

end Reconstruction2D

/-! ### 4. 2-D Shifted Subcell Solver & Jensen Shear Deficit (`\S 2.3.1`, `L451–496`) -/

section SubcellSolver2D

private lemma subcellEnergy2D_comb {aMinus aPlus : ℝ} (ha0 : aPlus - aMinus ≠ 0)
    (uTilde u ρInt E ρL ρR KyL KyR : ℝ)
    (hmass : (aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL = (aPlus - aMinus) * ρInt) :
    (aPlus - uTilde) * (E + (uTilde - aMinus) / (aPlus - aMinus) * (KyR - KyL) +
        (ρR - ρInt) / 2 * u ^ 2) +
      (uTilde - aMinus) * (E + (aPlus - uTilde) / (aPlus - aMinus) * (KyL - KyR) +
        (ρL - ρInt) / 2 * u ^ 2) =
      (aPlus - aMinus) * E := by
  calc (aPlus - uTilde) * (E + (uTilde - aMinus) / (aPlus - aMinus) * (KyR - KyL) +
          (ρR - ρInt) / 2 * u ^ 2) +
        (uTilde - aMinus) * (E + (aPlus - uTilde) / (aPlus - aMinus) * (KyL - KyR) +
          (ρL - ρInt) / 2 * u ^ 2)
      = (aPlus - aMinus) * E +
          ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL - (aPlus - aMinus) * ρInt) /
            2 * u ^ 2 := by
        field_simp [ha0]; ring
    _ = (aPlus - aMinus) * E := by rw [hmass, sub_self, zero_div, zero_mul, add_zero]

/-- Exact equivalence between the 2-D subcell interface-continuity and conservation system along
$y = y_k$ (`L458`–`L473`) and the explicit subcell $x$-momentum and total-energy formulas (given
mass conservation and free subcell pairs $(\rho_L, \rho_R)$ and $(m_{y,L}, m_{y,R})$). -/
theorem euler_subcell_system_2d_iff
    {aMinus aPlus uTilde ρInt mxInt EInt ρL mxL myL EL ρR mxR myR ER : ℝ}
    (ha : aMinus ≠ aPlus) (hρInt : ρInt ≠ 0) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (hmass : (aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL = (aPlus - aMinus) * ρInt) :
    (mxL / ρL = mxR / ρR ∧
        EL - (mxL ^ 2 + myL ^ 2) / (2 * ρL) = ER - (mxR ^ 2 + myR ^ 2) / (2 * ρR) ∧
        (aPlus - uTilde) * mxR + (uTilde - aMinus) * mxL = (aPlus - aMinus) * mxInt ∧
        (aPlus - uTilde) * ER + (uTilde - aMinus) * EL = (aPlus - aMinus) * EInt) ↔
      (mxL = ρL * (mxInt / ρInt) ∧
        mxR = ρR * (mxInt / ρInt) ∧
        EL = EInt + (aPlus - uTilde) / (aPlus - aMinus) *
          (myL ^ 2 / (2 * ρL) - myR ^ 2 / (2 * ρR)) +
          (ρL - ρInt) / 2 * (mxInt / ρInt) ^ 2 ∧
        ER = EInt + (uTilde - aMinus) / (aPlus - aMinus) *
          (myR ^ 2 / (2 * ρR) - myL ^ 2 / (2 * ρL)) +
          (ρR - ρInt) / 2 * (mxInt / ρInt) ^ 2) := by
  have ha0 : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr ha.symm
  constructor
  · rintro ⟨hu, hp, hmom, hene⟩
    have hum : mxL = ρL * (mxInt / ρInt) ∧ mxR = ρR * (mxInt / ρInt) := by
      have hmxL_eq : mxL = ρL * (mxR / ρR) := by
        calc mxL = mxL / ρL * ρL := (div_mul_cancel₀ mxL hρL).symm
          _ = ρL * (mxR / ρR) := by rw [hu, mul_comm]
      have hfactor : (aPlus - aMinus) * ρInt * (mxR / ρR) = (aPlus - aMinus) * mxInt := by
        rw [← hmass]
        calc ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) * (mxR / ρR)
            = (aPlus - uTilde) * mxR + (uTilde - aMinus) * mxL := by
                rw [hmxL_eq]; field_simp [hρR]
          _ = (aPlus - aMinus) * mxInt := hmom
      have hsub_u : mxR / ρR = mxInt / ρInt := by
        apply mul_left_cancel₀ ha0; apply mul_left_cancel₀ hρInt
        calc ρInt * ((aPlus - aMinus) * (mxR / ρR)) = (aPlus - aMinus) * ρInt * (mxR / ρR) := by
                ring
          _ = (aPlus - aMinus) * mxInt := hfactor
          _ = ρInt * ((aPlus - aMinus) * (mxInt / ρInt)) := by field_simp [hρInt]
      exact ⟨by rw [hmxL_eq, hsub_u], by rw [← hsub_u, mul_div_cancel₀ _ hρR]⟩
    refine ⟨hum.1, hum.2, ?_⟩
    set u := mxInt / ρInt
    set KyL := myL ^ 2 / (2 * ρL)
    set KyR := myR ^ 2 / (2 * ρR)
    have hIL_eq : EL - ρL / 2 * u ^ 2 - KyL = ER - ρR / 2 * u ^ 2 - KyR := by
      have h1 : (mxL ^ 2 + myL ^ 2) / (2 * ρL) = ρL / 2 * u ^ 2 + KyL := by
        rw [hum.1]; dsimp [KyL]; field_simp [hρL]
      have h2 : (mxR ^ 2 + myR ^ 2) / (2 * ρR) = ρR / 2 * u ^ 2 + KyR := by
        rw [hum.2]; dsimp [KyR]; field_simp [hρR]
      linarith [hp]
    have hEL : EL = EInt + (aPlus - uTilde) / (aPlus - aMinus) * (KyL - KyR) +
        (ρL - ρInt) / 2 * u ^ 2 := by
      apply mul_left_cancel₀ ha0
      calc (aPlus - aMinus) * EL = (uTilde - aMinus) * EL + (aPlus - uTilde) * EL := by ring
        _ = (uTilde - aMinus) * EL + (aPlus - uTilde) *
              (ER + (ρL - ρR) / 2 * u ^ 2 + (KyL - KyR)) := by congr 2; linarith
        _ = ((aPlus - uTilde) * ER + (uTilde - aMinus) * EL) +
              (aPlus - uTilde) * (KyL - KyR) +
              ((aPlus - uTilde) * ρL - (aPlus - uTilde) * ρR) / 2 * u ^ 2 := by ring
        _ = (aPlus - aMinus) * EInt + (aPlus - uTilde) * (KyL - KyR) +
              ((aPlus - aMinus) * ρL - ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL)) /
                2 * u ^ 2 := by rw [hene]; ring
        _ = (aPlus - aMinus) * EInt + (aPlus - uTilde) * (KyL - KyR) +
              (aPlus - aMinus) * ((ρL - ρInt) / 2 * u ^ 2) := by rw [hmass]; ring
        _ = _ := by field_simp [ha0]
    refine ⟨hEL, ?_⟩
    apply mul_left_cancel₀ ha0
    have hdiff : EL - ER = (ρL - ρR) / 2 * u ^ 2 + (KyL - KyR) := by linarith [hIL_eq]
    calc (aPlus - aMinus) * ER
        = ((aPlus - uTilde) * ER + (uTilde - aMinus) * EL) - (uTilde - aMinus) * (EL - ER) := by
            ring
      _ = (aPlus - aMinus) * EInt -
            (uTilde - aMinus) * ((ρL - ρR) / 2 * u ^ 2 + (KyL - KyR)) := by rw [hene, hdiff]
      _ = (aPlus - aMinus) * EInt - (uTilde - aMinus) * (KyL - KyR) +
            ((aPlus - aMinus) * ρR - ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL)) /
              2 * u ^ 2 := by ring
      _ = (aPlus - aMinus) * EInt - (uTilde - aMinus) * (KyL - KyR) +
            (aPlus - aMinus) * ((ρR - ρInt) / 2 * u ^ 2) := by rw [hmass]; ring
      _ = _ := by field_simp [ha0]; ring
  · rintro ⟨hmL, hmR, hEL, hER⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmL, hmR, mul_div_cancel_left₀ _ hρL, mul_div_cancel_left₀ _ hρR]
    · rw [hmL, hmR, hEL, hER]; field_simp [hρInt, hρL, hρR, ha0]; ring
    · rw [hmL, hmR]
      calc (aPlus - uTilde) * (ρR * (mxInt / ρInt)) + (uTilde - aMinus) * (ρL * (mxInt / ρInt))
          = ((aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL) * (mxInt / ρInt) := by ring
        _ = (aPlus - aMinus) * mxInt := by rw [hmass]; field_simp [hρInt]
    · rw [hEL, hER]
      exact subcellEnergy2D_comb ha0 uTilde (mxInt / ρInt) ρInt EInt ρL ρR
        (myL ^ 2 / (2 * ρL)) (myR ^ 2 / (2 * ρR)) hmass

/-- Nonnegative Jensen shear-kinetic deficit
$D_y = \frac{(\widetilde u - a^-)(a^+ - \widetilde u)(\rho_R m_{y,L} - \rho_L m_{y,R})^2}
{2 (a^+ - a^-)^2 \rho_L \rho_R \rho_{\mathrm{int}}}$ arising in the 2-D shifted subcell projection
when the $y$-velocity varies across the subcell interface. -/
def shearKineticDeficit (aMinus aPlus uTilde ρInt ρL myL ρR myR : ℝ) : ℝ :=
  (uTilde - aMinus) * (aPlus - uTilde) * (ρR * myL - ρL * myR) ^ 2 /
    (2 * (aPlus - aMinus) ^ 2 * ρL * ρR * ρInt)

theorem shearKineticDeficit_def (aMinus aPlus uTilde ρInt ρL myL ρR myR : ℝ) :
    shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR =
      (uTilde - aMinus) * (aPlus - uTilde) * (ρR * myL - ρL * myR) ^ 2 /
        (2 * (aPlus - aMinus) ^ 2 * ρL * ρR * ρInt) := rfl

/-- Nonnegativity of `shearKineticDeficit` whenever $a^- \le \widetilde u \le a^+$ and
$\rho_{\mathrm{int}}, \rho_L, \rho_R \ge 0$. -/
theorem shearKineticDeficit_nonneg {aMinus aPlus uTilde ρInt ρL myL ρR myR : ℝ}
    (haL : aMinus ≤ uTilde) (haR : uTilde ≤ aPlus)
    (hρInt : 0 ≤ ρInt) (hρL : 0 ≤ ρL) (hρR : 0 ≤ ρR) :
    0 ≤ shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR := by
  rw [shearKineticDeficit_def]
  have h1 : 0 ≤ uTilde - aMinus := sub_nonneg.mpr haL
  have h2 : 0 ≤ aPlus - uTilde := sub_nonneg.mpr haR
  positivity

/-- Vanishing of `shearKineticDeficit` whenever the subcell $y$-velocities match
($\rho_R m_{y,L} = \rho_L m_{y,R}$). -/
theorem shearKineticDeficit_eq_zero_of_cross_eq (aMinus aPlus uTilde ρInt : ℝ)
    {ρL myL ρR myR : ℝ} (hcross : ρR * myL = ρL * myR) :
    shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR = 0 := by
  rw [shearKineticDeficit_def, hcross, sub_self, sq, mul_zero, mul_zero, zero_div]

/-- Exact 2-D subcell internal-energy and pressure identity: solving the 2-D subcell system
alongside $y$-momentum conservation yields equal subcell pressures and internal energies equal to
the intermediate internal energy diminished by `shearKineticDeficit` (times $\gamma - 1$ for
pressure). -/
theorem euler_subcell_2d_pressure_and_internalEnergy (γ : ℝ)
    {aMinus aPlus uTilde ρInt mxInt myInt EInt ρL mxL myL EL ρR mxR myR ER : ℝ}
    (ha : aMinus ≠ aPlus) (hρInt : ρInt ≠ 0) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (hmass : (aPlus - uTilde) * ρR + (uTilde - aMinus) * ρL = (aPlus - aMinus) * ρInt)
    (hmy : (aPlus - uTilde) * myR + (uTilde - aMinus) * myL = (aPlus - aMinus) * myInt)
    (hmL : mxL = ρL * (mxInt / ρInt)) (hmR : mxR = ρR * (mxInt / ρInt))
    (hEL : EL = EInt + (aPlus - uTilde) / (aPlus - aMinus) *
      (myL ^ 2 / (2 * ρL) - myR ^ 2 / (2 * ρR)) +
      (ρL - ρInt) / 2 * (mxInt / ρInt) ^ 2)
    (hER : ER = EInt + (uTilde - aMinus) / (aPlus - aMinus) *
      (myR ^ 2 / (2 * ρR) - myL ^ 2 / (2 * ρL)) +
      (ρR - ρInt) / 2 * (mxInt / ρInt) ^ 2) :
    EL - (mxL ^ 2 + myL ^ 2) / (2 * ρL) =
        EInt - (mxInt ^ 2 + myInt ^ 2) / (2 * ρInt) -
          shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR ∧
      ER - (mxR ^ 2 + myR ^ 2) / (2 * ρR) =
        EInt - (mxInt ^ 2 + myInt ^ 2) / (2 * ρInt) -
          shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR ∧
      eulerPressureOfCons γ (mkEuler2D ρL mxL myL EL) =
        eulerPressureOfCons γ (mkEuler2D ρInt mxInt myInt EInt) -
          (γ - 1) * shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR ∧
      eulerPressureOfCons γ (mkEuler2D ρR mxR myR ER) =
        eulerPressureOfCons γ (mkEuler2D ρInt mxInt myInt EInt) -
          (γ - 1) * shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR := by
  have ha0 : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr ha.symm
  have hIL : EL - (mxL ^ 2 + myL ^ 2) / (2 * ρL) =
      EInt - (mxInt ^ 2 + myInt ^ 2) / (2 * ρInt) -
        shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR := by
    rw [hmL, hEL, shearKineticDeficit_def]
    have hmy_sq : myInt ^ 2 * (aPlus - aMinus) ^ 2 =
        ((aPlus - uTilde) * myR + (uTilde - aMinus) * myL) ^ 2 := by
      rw [show myInt ^ 2 * (aPlus - aMinus) ^ 2 = ((aPlus - aMinus) * myInt) ^ 2 by ring, ← hmy]
    set lhs : ℝ := EInt + (aPlus - uTilde) / (aPlus - aMinus) *
      (myL ^ 2 / (2 * ρL) - myR ^ 2 / (2 * ρR)) +
      (ρL - ρInt) / 2 * (mxInt / ρInt) ^ 2 -
      ((ρL * (mxInt / ρInt)) ^ 2 + myL ^ 2) / (2 * ρL)
    set rhs : ℝ := EInt - (mxInt ^ 2 + myInt ^ 2) / (2 * ρInt) -
      (uTilde - aMinus) * (aPlus - uTilde) * (ρR * myL - ρL * myR) ^ 2 /
        (2 * (aPlus - aMinus) ^ 2 * ρL * ρR * ρInt)
    have hclear : 2 * (aPlus - aMinus) ^ 2 * ρL * ρR * ρInt * (lhs - rhs) =
        (ρL * ρR) * (myInt ^ 2 * (aPlus - aMinus) ^ 2) -
          ((uTilde - aMinus) * (myL ^ 2 * ρR) + (aPlus - uTilde) * (myR ^ 2 * ρL)) *
            ((aPlus - aMinus) * ρInt) +
          (uTilde - aMinus) * (aPlus - uTilde) * (ρR * myL - ρL * myR) ^ 2 := by
      dsimp only [lhs, rhs]; field_simp [ha0, hρInt, hρL, hρR]; ring
    have hid : 2 * (aPlus - aMinus) ^ 2 * ρL * ρR * ρInt * (lhs - rhs) = 0 := by
      rw [hclear, hmy_sq, ← hmass]; ring
    have hden : 2 * (aPlus - aMinus) ^ 2 * ρL * ρR * ρInt ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ha0))
        hρL) hρR) hρInt
    linarith [eq_zero_of_ne_zero_of_mul_left_eq_zero hden hid]
  have hIR : ER - (mxR ^ 2 + myR ^ 2) / (2 * ρR) =
      EInt - (mxInt ^ 2 + myInt ^ 2) / (2 * ρInt) -
        shearKineticDeficit aMinus aPlus uTilde ρInt ρL myL ρR myR := by
    have hEq : EL - (mxL ^ 2 + myL ^ 2) / (2 * ρL) = ER - (mxR ^ 2 + myR ^ 2) / (2 * ρR) := by
      rw [hmL, hmR, hEL, hER]; field_simp [hρInt, hρL, hρR, ha0]; ring
    linarith [hEq, hIL]
  refine ⟨hIL, hIR, ?_, ?_⟩
  · rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D, hIL]; ring
  · rw [eulerPressureOfCons_mkEuler2D, eulerPressureOfCons_mkEuler2D, hIR]; ring

/-- Left subcell $x$-momentum $(\overline{\rho u})^{\mathrm{int,L}}_{j+1/2,k}$. -/
def subcellMomX2DL (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.1 0 + subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr / (aMinus - uInt) * uInt

/-- Right subcell $x$-momentum $(\overline{\rho u})^{\mathrm{int,R}}_{j+1/2,k}$. -/
def subcellMomX2DR (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.1 0 + subcellDelta1D aMinus aPlus uInt ρℓ UInt.1 ρr / (aPlus - uInt) * uInt

/-- Left subcell $y$-momentum $(\overline{\rho v})^{\mathrm{int,L}}_{j+1/2,k}$ (`L480`). -/
def subcellMomY2DL (aMinus aPlus myℓ myr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.1 1 + subcellDelta1D aMinus aPlus uInt myℓ (UInt.2.1 1) myr / (aMinus - uInt)

/-- Right subcell $y$-momentum $(\overline{\rho v})^{\mathrm{int,R}}_{j+1/2,k}$ (`L481`). -/
def subcellMomY2DR (aMinus aPlus myℓ myr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  UInt.2.1 1 + subcellDelta1D aMinus aPlus uInt myℓ (UInt.2.1 1) myr / (aPlus - uInt)

/-- Left subcell total energy $\bar E^{\mathrm{int,L}}_{j+1/2,k}$ solving `(458)`–`(473)`. -/
def subcellEnergy2DL (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  let ρL := subcellRhoL1D aMinus aPlus uInt ρℓ UInt.1 ρr
  let ρR := subcellRhoR1D aMinus aPlus uInt ρℓ UInt.1 ρr
  let myL := subcellMomY2DL aMinus aPlus myℓ myr UInt
  let myR := subcellMomY2DR aMinus aPlus myℓ myr UInt
  UInt.2.2 + (aPlus - uInt) / (aPlus - aMinus) * (myL ^ 2 / (2 * ρL) - myR ^ 2 / (2 * ρR)) +
    (ρL - UInt.1) / 2 * uInt ^ 2

/-- Right subcell total energy $\bar E^{\mathrm{int,R}}_{j+1/2,k}$ solving `(458)`–`(473)`. -/
def subcellEnergy2DR (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  let uInt := UInt.2.1 0 / UInt.1
  let ρL := subcellRhoL1D aMinus aPlus uInt ρℓ UInt.1 ρr
  let ρR := subcellRhoR1D aMinus aPlus uInt ρℓ UInt.1 ρr
  let myL := subcellMomY2DL aMinus aPlus myℓ myr UInt
  let myR := subcellMomY2DR aMinus aPlus myℓ myr UInt
  UInt.2.2 + (uInt - aMinus) / (aPlus - aMinus) * (myR ^ 2 / (2 * ρR) - myL ^ 2 / (2 * ρL)) +
    (ρR - UInt.1) / 2 * uInt ^ 2

theorem subcellMomX2DL_def (aMinus aPlus ρℓ ρr : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellMomX2DL aMinus aPlus ρℓ ρr U = U.2.1 0 +
      subcellDelta1D aMinus aPlus (U.2.1 0 / U.1) ρℓ U.1 ρr /
        (aMinus - U.2.1 0 / U.1) * (U.2.1 0 / U.1) := rfl

theorem subcellMomX2DR_def (aMinus aPlus ρℓ ρr : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellMomX2DR aMinus aPlus ρℓ ρr U = U.2.1 0 +
      subcellDelta1D aMinus aPlus (U.2.1 0 / U.1) ρℓ U.1 ρr /
        (aPlus - U.2.1 0 / U.1) * (U.2.1 0 / U.1) := rfl

theorem subcellMomY2DL_def (aMinus aPlus myℓ myr : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellMomY2DL aMinus aPlus myℓ myr U = U.2.1 1 +
      subcellDelta1D aMinus aPlus (U.2.1 0 / U.1) myℓ (U.2.1 1) myr /
        (aMinus - U.2.1 0 / U.1) := rfl

theorem subcellMomY2DR_def (aMinus aPlus myℓ myr : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellMomY2DR aMinus aPlus myℓ myr U = U.2.1 1 +
      subcellDelta1D aMinus aPlus (U.2.1 0 / U.1) myℓ (U.2.1 1) myr /
        (aPlus - U.2.1 0 / U.1) := rfl

theorem subcellEnergy2DL_def (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellEnergy2DL aMinus aPlus ρℓ ρr myℓ myr U =
      let u := U.2.1 0 / U.1
      U.2.2 + (aPlus - u) / (aPlus - aMinus) *
        (subcellMomY2DL aMinus aPlus myℓ myr U ^ 2 /
            (2 * subcellRhoL1D aMinus aPlus u ρℓ U.1 ρr) -
          subcellMomY2DR aMinus aPlus myℓ myr U ^ 2 /
            (2 * subcellRhoR1D aMinus aPlus u ρℓ U.1 ρr)) +
        (subcellRhoL1D aMinus aPlus u ρℓ U.1 ρr - U.1) / 2 * u ^ 2 := rfl

theorem subcellEnergy2DR_def (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellEnergy2DR aMinus aPlus ρℓ ρr myℓ myr U =
      let u := U.2.1 0 / U.1
      U.2.2 + (u - aMinus) / (aPlus - aMinus) *
        (subcellMomY2DR aMinus aPlus myℓ myr U ^ 2 /
            (2 * subcellRhoR1D aMinus aPlus u ρℓ U.1 ρr) -
          subcellMomY2DL aMinus aPlus myℓ myr U ^ 2 /
            (2 * subcellRhoL1D aMinus aPlus u ρℓ U.1 ρr)) +
        (subcellRhoR1D aMinus aPlus u ρℓ U.1 ρr - U.1) / 2 * u ^ 2 := rfl

/-- Left subcell 2-D conservative Euler state $\bar{\mathbf{U}}^{\mathrm{int,L}}_{j+1/2,k}$
(`\S 2.3.1`). -/
def subcellState2DL (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (subcellRhoL1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
    (subcellMomX2DL aMinus aPlus ρℓ ρr UInt)
    (subcellMomY2DL aMinus aPlus myℓ myr UInt)
    (subcellEnergy2DL aMinus aPlus ρℓ ρr myℓ myr UInt)

/-- Right subcell 2-D conservative Euler state $\bar{\mathbf{U}}^{\mathrm{int,R}}_{j+1/2,k}$
(`\S 2.3.1`). -/
def subcellState2DR (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  mkEuler2D
    (subcellRhoR1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr)
    (subcellMomX2DR aMinus aPlus ρℓ ρr UInt)
    (subcellMomY2DR aMinus aPlus myℓ myr UInt)
    (subcellEnergy2DR aMinus aPlus ρℓ ρr myℓ myr UInt)

theorem subcellState2DL_def (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellState2DL aMinus aPlus ρℓ ρr myℓ myr U = mkEuler2D
      (subcellRhoL1D aMinus aPlus (U.2.1 0 / U.1) ρℓ U.1 ρr) (subcellMomX2DL aMinus aPlus ρℓ ρr U)
      (subcellMomY2DL aMinus aPlus myℓ myr U) (subcellEnergy2DL aMinus aPlus ρℓ ρr myℓ myr U) := rfl

theorem subcellState2DR_def (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    subcellState2DR aMinus aPlus ρℓ ρr myℓ myr U = mkEuler2D
      (subcellRhoR1D aMinus aPlus (U.2.1 0 / U.1) ρℓ U.1 ρr) (subcellMomX2DR aMinus aPlus ρℓ ρr U)
      (subcellMomY2DR aMinus aPlus myℓ myr U) (subcellEnergy2DR aMinus aPlus ρℓ ρr myℓ myr U) := rfl

@[simp, grind =] theorem subcellState2DL_fst (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr U).1 =
      subcellRhoL1D aMinus aPlus (U.2.1 0 / U.1) ρℓ U.1 ρr := rfl

@[simp, grind =] theorem subcellState2DR_fst (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr U).1 =
      subcellRhoR1D aMinus aPlus (U.2.1 0 / U.1) ρℓ U.1 ρr := rfl

@[simp, grind =] theorem subcellState2DL_momentum_zero (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr U).2.1 0 =
      subcellMomX2DL aMinus aPlus ρℓ ρr U := rfl

@[simp, grind =] theorem subcellState2DR_momentum_zero (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr U).2.1 0 =
      subcellMomX2DR aMinus aPlus ρℓ ρr U := rfl

@[simp, grind =] theorem subcellState2DL_momentum_one (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr U).2.1 1 =
      subcellMomY2DL aMinus aPlus myℓ myr U := rfl

@[simp, grind =] theorem subcellState2DR_momentum_one (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr U).2.1 1 =
      subcellMomY2DR aMinus aPlus myℓ myr U := rfl

@[simp, grind =] theorem subcellState2DL_energy (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr U).2.2 =
      subcellEnergy2DL aMinus aPlus ρℓ ρr myℓ myr U := rfl

@[simp, grind =] theorem subcellState2DR_energy (aMinus aPlus ρℓ ρr myℓ myr : ℝ)
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr U).2.2 =
      subcellEnergy2DR aMinus aPlus ρℓ ρr myℓ myr U := rfl

private theorem subcellMomX2D_eq_rho_mul {aMinus aPlus ρℓ ρr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρInt : UInt.1 ≠ 0) :
    let uInt := UInt.2.1 0 / UInt.1
    subcellMomX2DL aMinus aPlus ρℓ ρr UInt =
        subcellRhoL1D aMinus aPlus uInt ρℓ UInt.1 ρr * uInt ∧
      subcellMomX2DR aMinus aPlus ρℓ ρr UInt =
        subcellRhoR1D aMinus aPlus uInt ρℓ UInt.1 ρr * uInt := by
  dsimp only
  have hm : UInt.2.1 0 = UInt.1 * (UInt.2.1 0 / UInt.1) := (mul_div_cancel₀ _ hρInt).symm
  rw [subcellMomX2DL_def, subcellMomX2DR_def, subcellRhoL1D_def, subcellRhoR1D_def]
  exact ⟨by nth_rw 1 [hm]; ring, by nth_rw 1 [hm]; ring⟩

/-- Full 4-component subcell conservation (`L458`–`L461`) for `subcellState2DL` and
`subcellState2DR` at $\widetilde u = u^{\mathrm{int}}$. -/
theorem subcellState2D_conservation {aMinus aPlus : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (ha : aMinus ≠ aPlus)
    (haL : aMinus ≠ UInt.2.1 0 / UInt.1) (haR : aPlus ≠ UInt.2.1 0 / UInt.1)
    (ρℓ ρr myℓ myr : ℝ) :
    let uInt := UInt.2.1 0 / UInt.1
    (aPlus - uInt) • subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt +
        (uInt - aMinus) • subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt =
      (aPlus - aMinus) • UInt := by
  dsimp only
  have ha0 : aPlus - aMinus ≠ 0 := sub_ne_zero.mpr ha.symm
  have hcL : aMinus - UInt.2.1 0 / UInt.1 ≠ 0 := sub_ne_zero.mpr haL
  have hcR : aPlus - UInt.2.1 0 / UInt.1 ≠ 0 := sub_ne_zero.mpr haR
  rw [subcellState2DR_def, subcellState2DL_def, mkEuler2D_smul, mkEuler2D_smul, mkEuler2D_add]
  conv_rhs => rw [← mkEuler2D_eta UInt, mkEuler2D_smul]
  refine eulerState2D_ext ?_ ?_ ?_ ?_
  · rw [mkEuler2D_fst, mkEuler2D_fst]
    exact subcellRho1D_conservation haL haR ρℓ UInt.1 ρr
  · rw [mkEuler2D_momentum_zero, mkEuler2D_momentum_zero, subcellMomX2DR_def, subcellMomX2DL_def]
    field_simp [hcL, hcR]; ring
  · rw [mkEuler2D_momentum_one, mkEuler2D_momentum_one, subcellMomY2DR_def, subcellMomY2DL_def]
    field_simp [hcL, hcR]; ring
  · rw [mkEuler2D_energy, mkEuler2D_energy, subcellEnergy2DR_def, subcellEnergy2DL_def]
    exact subcellEnergy2D_comb ha0 (UInt.2.1 0 / UInt.1) (UInt.2.1 0 / UInt.1) UInt.1 UInt.2.2
      _ _ _ _ (subcellRho1D_conservation haL haR ρℓ UInt.1 ρr)

/-- Exact 2-D subcell $x$-velocity invariance (`L466`–`L467`): both subcell states inherit
$x$-velocity $u^{\mathrm{int}}$ whenever intermediate and subcell densities are nonzero. -/
theorem subcellState2D_velocityX_eq {aMinus aPlus ρℓ ρr myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρInt : UInt.1 ≠ 0)
    (hρL : (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1 ≠ 0)
    (hρR : (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1 ≠ 0) :
    velocityOfCons (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt) 0 = UInt.2.1 0 / UInt.1 ∧
      velocityOfCons (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt) 0 =
        UInt.2.1 0 / UInt.1 := by
  have hm := subcellMomX2D_eq_rho_mul (aMinus := aMinus) (aPlus := aPlus) (ρℓ := ρℓ) (ρr := ρr)
    hρInt
  dsimp only at hm
  rw [velocityOfCons_apply, velocityOfCons_apply, subcellState2DL_fst, subcellState2DR_fst,
    subcellState2DL_momentum_zero, subcellState2DR_momentum_zero, hm.1, hm.2]
  rw [subcellState2DL_fst] at hρL
  rw [subcellState2DR_fst] at hρR
  exact ⟨mul_div_cancel_left₀ _ hρL, mul_div_cancel_left₀ _ hρR⟩

/-- Exact 2-D subcell internal-energy equality and Jensen shear-kinetic deficit (`L468`–`L472`):
both subcell states have identical internal energy equal to $I_{\mathrm{int}} - D_y$. -/
theorem subcellState2D_internalEnergy_eq {aMinus aPlus ρℓ ρr myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (ha : aMinus ≠ aPlus) (hρInt : UInt.1 ≠ 0)
    (haL : aMinus ≠ UInt.2.1 0 / UInt.1) (haR : aPlus ≠ UInt.2.1 0 / UInt.1)
    (hρL : (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1 ≠ 0)
    (hρR : (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1 ≠ 0) :
    let uInt := UInt.2.1 0 / UInt.1
    let ρL := (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1
    let ρR := (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1
    let myL := (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 1
    let myR := (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 1
    (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).2.2 -
        ((subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 0 ^ 2 + myL ^ 2) / (2 * ρL) =
      UInt.2.2 - (UInt.2.1 0 ^ 2 + UInt.2.1 1 ^ 2) / (2 * UInt.1) -
        shearKineticDeficit aMinus aPlus uInt UInt.1 ρL myL ρR myR ∧
    (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).2.2 -
        ((subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 0 ^ 2 + myR ^ 2) / (2 * ρR) =
      UInt.2.2 - (UInt.2.1 0 ^ 2 + UInt.2.1 1 ^ 2) / (2 * UInt.1) -
        shearKineticDeficit aMinus aPlus uInt UInt.1 ρL myL ρR myR := by
  have hm := subcellMomX2D_eq_rho_mul (aMinus := aMinus) (aPlus := aPlus) (ρℓ := ρℓ) (ρr := ρr)
    hρInt
  have hcons := subcellState2D_conservation ha haL haR ρℓ ρr myℓ myr
  have hmass := congrArg Prod.fst hcons
  have hmy := congrArg (fun z ↦ z.2.1 1) hcons
  have h2 := euler_subcell_2d_pressure_and_internalEnergy 2 ha hρInt hρL hρR hmass hmy hm.1 hm.2
    (subcellEnergy2DL_def aMinus aPlus ρℓ ρr myℓ myr UInt)
    (subcellEnergy2DR_def aMinus aPlus ρℓ ρr myℓ myr UInt)
  exact ⟨h2.1, h2.2.1⟩

/-- Exact 2-D subcell pressure continuity (`L468`–`L472`) and Jensen shear-kinetic pressure
relation $p^{\mathrm{int},L} = p^{\mathrm{int},R} = p^{\mathrm{int}} - (\gamma - 1) D_y$. -/
theorem subcellState2D_pressure_eq (γ : ℝ) {aMinus aPlus ρℓ ρr myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (ha : aMinus ≠ aPlus) (hρInt : UInt.1 ≠ 0)
    (haL : aMinus ≠ UInt.2.1 0 / UInt.1) (haR : aPlus ≠ UInt.2.1 0 / UInt.1)
    (hρL : (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1 ≠ 0)
    (hρR : (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1 ≠ 0) :
    let uInt := UInt.2.1 0 / UInt.1
    let ρL := (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1
    let ρR := (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1
    let myL := (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 1
    let myR := (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 1
    eulerPressureOfCons γ (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt) =
        eulerPressureOfCons γ (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt) ∧
      eulerPressureOfCons γ (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt) =
        eulerPressureOfCons γ UInt -
          (γ - 1) * shearKineticDeficit aMinus aPlus uInt UInt.1 ρL myL ρR myR ∧
      eulerPressureOfCons γ (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt) =
        eulerPressureOfCons γ UInt -
          (γ - 1) * shearKineticDeficit aMinus aPlus uInt UInt.1 ρL myL ρR myR := by
  have hI := subcellState2D_internalEnergy_eq ha hρInt haL haR hρL hρR
  dsimp only at hI ⊢
  rw [eulerPressureOfCons_def, eulerPressureOfCons_def, eulerPressureOfCons_def,
    norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two, norm_sq_euclideanSpace_fin_two,
    hI.1, hI.2]
  refine ⟨rfl, ?_, ?_⟩ <;> ring

/-- Exact 1-D reduction of `subcellState2DL` and `subcellState2DR` under `embedEuler1Dto2D` with
zero $y$-momentum. -/
theorem subcellState2D_reduce_1d (aMinus aPlus ρℓ ρr : ℝ)
    (UInt : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) :
    subcellState2DL aMinus aPlus ρℓ ρr 0 0 (embedEuler1Dto2D UInt) =
        embedEuler1Dto2D (subcellStateL1D aMinus aPlus ρℓ ρr UInt) ∧
      subcellState2DR aMinus aPlus ρℓ ρr 0 0 (embedEuler1Dto2D UInt) =
        embedEuler1Dto2D (subcellStateR1D aMinus aPlus ρℓ ρr UInt) := by
  have hδy : ∀ u : ℝ, subcellDelta1D aMinus aPlus u 0 0 0 = 0 := fun u ↦ by
    rw [subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def]; simp
  refine ⟨eulerState2D_ext rfl rfl ?_ ?_, eulerState2D_ext rfl rfl ?_ ?_⟩
  · simp [subcellMomY2DL_def, hδy]
  · simp only [subcellState2DL_energy, embedEuler1Dto2D_energy, subcellEnergy2DL_def,
      subcellMomY2DL_def, subcellMomY2DR_def, embedEuler1Dto2D_fst, embedEuler1Dto2D_momentum_zero,
      embedEuler1Dto2D_momentum_one, hδy, subcellStateL1D_energy, subcellEnergyL1D_def,
      subcellRhoL1D_def, zero_div, add_zero, zero_pow two_ne_zero, sub_self, mul_zero,
      add_sub_cancel_left]
    rw [div_div, mul_comm _ 2]
  · simp [subcellMomY2DR_def, hδy]
  · simp only [subcellState2DR_energy, embedEuler1Dto2D_energy, subcellEnergy2DR_def,
      subcellMomY2DL_def, subcellMomY2DR_def, embedEuler1Dto2D_fst, embedEuler1Dto2D_momentum_zero,
      embedEuler1Dto2D_momentum_one, hδy, subcellStateR1D_energy, subcellEnergyR1D_def,
      subcellRhoR1D_def, zero_div, add_zero, zero_pow two_ne_zero, sub_self, mul_zero,
      add_sub_cancel_left]
    rw [div_div, mul_comm _ 2]

/-- No-new-extrema property for left subcell density `(subcellState2DL ...).1`. -/
theorem subcellRho2DL_mem_uIcc {aMinus aPlus ρℓ ρr myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hInt : UInt.1 ∈ Set.uIcc ρℓ ρr) :
    (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1 ∈ Set.uIcc ρℓ ρr :=
  subcellRhoL1D_mem_uIcc haL haR hInt

/-- No-new-extrema property for right subcell density `(subcellState2DR ...).1`. -/
theorem subcellRho2DR_mem_uIcc {aMinus aPlus ρℓ ρr myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hInt : UInt.1 ∈ Set.uIcc ρℓ ρr) :
    (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1 ∈ Set.uIcc ρℓ ρr :=
  subcellRhoR1D_mem_uIcc haL haR hInt

/-- No-new-extrema property for left subcell $y$-momentum `subcellMomY2DL`. -/
theorem subcellMomY2DL_mem_uIcc {aMinus aPlus myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hInt : UInt.2.1 1 ∈ Set.uIcc myℓ myr) :
    subcellMomY2DL aMinus aPlus myℓ myr UInt ∈ Set.uIcc myℓ myr :=
  subcellRhoL1D_mem_uIcc haL haR hInt

/-- No-new-extrema property for right subcell $y$-momentum `subcellMomY2DR`. -/
theorem subcellMomY2DR_mem_uIcc {aMinus aPlus myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hInt : UInt.2.1 1 ∈ Set.uIcc myℓ myr) :
    subcellMomY2DR aMinus aPlus myℓ myr UInt ∈ Set.uIcc myℓ myr :=
  subcellRhoR1D_mem_uIcc haL haR hInt

/-- **Maximal $y$-momentum-jump optimality** (`\S 2.3.1`, case $(\rho v)_\ell \le (\rho v)_r$):
among conservative pairs in $[(\rho v)_\ell, (\rho v)_r]^2$, `subcellMomY2DR - subcellMomY2DL`
achieves the exact maximum signed jump. -/
theorem subcellMomY2DJump_max_of_le {aMinus aPlus myℓ myr mL mR : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hLo : myℓ ≤ UInt.2.1 1) (hHi : UInt.2.1 1 ≤ myr)
    (hmL : mL ∈ Set.Icc myℓ myr) (hmR : mR ∈ Set.Icc myℓ myr)
    (hcons : (aPlus - UInt.2.1 0 / UInt.1) * mR + (UInt.2.1 0 / UInt.1 - aMinus) * mL =
      (aPlus - aMinus) * UInt.2.1 1) :
    mR - mL ≤ subcellMomY2DR aMinus aPlus myℓ myr UInt -
      subcellMomY2DL aMinus aPlus myℓ myr UInt :=
  subcellRhoJump_max_of_le haL haR hLo hHi hmL hmR hcons

/-- **Maximal $y$-momentum-jump optimality** (`\S 2.3.1`, case $(\rho v)_r \le (\rho v)_\ell$):
among conservative pairs in $[(\rho v)_r, (\rho v)_\ell]^2$, `subcellMomY2DL - subcellMomY2DR`
achieves the exact maximum signed jump. -/
theorem subcellMomY2DJump_min_of_ge {aMinus aPlus myℓ myr mL mR : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hHi : UInt.2.1 1 ≤ myℓ) (hLo : myr ≤ UInt.2.1 1)
    (hmL : mL ∈ Set.Icc myr myℓ) (hmR : mR ∈ Set.Icc myr myℓ)
    (hcons : (aPlus - UInt.2.1 0 / UInt.1) * mR + (UInt.2.1 0 / UInt.1 - aMinus) * mL =
      (aPlus - aMinus) * UInt.2.1 1) :
    mL - mR ≤ subcellMomY2DL aMinus aPlus myℓ myr UInt -
      subcellMomY2DR aMinus aPlus myℓ myr UInt :=
  subcellRhoJump_min_of_ge haL haR hHi hLo hmL hmR hcons

/-- Physical invariant-domain criterion on `CompressibleEuler.eulerAdmissibleSet 2`: when
$\bar\rho^{\mathrm{int}}, \rho_\ell, \rho_r > 0$, $a^- < u^{\mathrm{int}} < a^+$, and the
intermediate internal energy strictly dominates `shearKineticDeficit`, both `subcellState2DL` and
`subcellState2DR` belong to `CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem subcellState2D_admissible {aMinus aPlus ρℓ ρr myℓ myr : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hρInt : 0 < UInt.1) (haL : aMinus < UInt.2.1 0 / UInt.1)
    (haR : UInt.2.1 0 / UInt.1 < aPlus) (hρℓ : 0 < ρℓ) (hρr : 0 < ρr)
    (hDef : shearKineticDeficit aMinus aPlus (UInt.2.1 0 / UInt.1) UInt.1
        (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1
        ((subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 1)
        (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1
        ((subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).2.1 1) <
      UInt.2.2 - (UInt.2.1 0 ^ 2 + UInt.2.1 1 ^ 2) / (2 * UInt.1)) :
    subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt ∈ eulerAdmissibleSet 2 ∧
      subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt ∈ eulerAdmissibleSet 2 := by
  have hbL := subcellRhoL1D_mem_range haL haR ρℓ UInt.1 ρr
  have hbR := subcellRhoR1D_mem_range haL haR ρℓ UInt.1 ρr
  have hmin_pos : 0 < min ρℓ (min UInt.1 ρr) := lt_min hρℓ (lt_min hρInt hρr)
  have hρL_pos : 0 < (subcellState2DL aMinus aPlus ρℓ ρr myℓ myr UInt).1 := hmin_pos.trans_le hbL.1
  have hρR_pos : 0 < (subcellState2DR aMinus aPlus ρℓ ρr myℓ myr UInt).1 := hmin_pos.trans_le hbR.1
  have hI := subcellState2D_internalEnergy_eq (haL.trans haR).ne hρInt.ne' haL.ne haR.ne.symm
    hρL_pos.ne' hρR_pos.ne'
  dsimp only at hI
  rw [mem_eulerAdmissibleSet_iff, mem_eulerAdmissibleSet_iff, norm_sq_euclideanSpace_fin_two,
    norm_sq_euclideanSpace_fin_two]
  exact ⟨⟨hρL_pos, by rw [hI.1]; exact sub_pos.mpr hDef⟩,
    ⟨hρR_pos, by rw [hI.2]; exact sub_pos.mpr hDef⟩⟩

private lemma minmod_mul_right (c a b : ℝ) : minmod (c * a) (c * b) = c * minmod a b := by
  rcases le_total 0 c with hc | hc
  · exact minmod_mul_of_nonneg hc a b
  · rw [show c * a = -((-c) * a) by ring, show c * b = -((-c) * b) by ring,
      minmod_neg, minmod_mul_of_nonneg (neg_nonneg.mpr hc)]
    ring

/-- Constant transverse velocity admissibility: when bounding and intermediate states share a
common $y$-velocity $v$ ($(\rho v)_\ell = v\rho_\ell$, $m_{y,\mathrm{int}} = v\rho_{\mathrm{int}}$,
$(\rho v)_r = v\rho_r$), `shearKineticDeficit` vanishes identically and admissibility transfers
from `UInt ∈ eulerAdmissibleSet 2`. -/
theorem subcellState2D_admissible_of_constant_velY {aMinus aPlus ρℓ ρr v : ℝ}
    {UInt : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : UInt ∈ eulerAdmissibleSet 2)
    (haL : aMinus < UInt.2.1 0 / UInt.1) (haR : UInt.2.1 0 / UInt.1 < aPlus)
    (hρℓ : 0 < ρℓ) (hρr : 0 < ρr) (hmy : UInt.2.1 1 = v * UInt.1) :
    subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt ∈ eulerAdmissibleSet 2 ∧
      subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt ∈ eulerAdmissibleSet 2 := by
  have hδ : subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) (v * ρℓ) (UInt.2.1 1) (v * ρr) =
      v * subcellDelta1D aMinus aPlus (UInt.2.1 0 / UInt.1) ρℓ UInt.1 ρr := by
    rw [subcellDelta1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def, subcellSlopePlus1D_def,
      subcellSlopeMinus1D_def, subcellSlopePlus1D_def, hmy]
    rw [show (UInt.2.1 0 / UInt.1 - aMinus) * (v * UInt.1 - v * ρℓ) =
        v * ((UInt.2.1 0 / UInt.1 - aMinus) * (UInt.1 - ρℓ)) by ring,
      show (aPlus - UInt.2.1 0 / UInt.1) * (v * ρr - v * UInt.1) =
        v * ((aPlus - UInt.2.1 0 / UInt.1) * (ρr - UInt.1)) by ring]
    exact minmod_mul_right v _ _
  have hmyL : (subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).2.1 1 =
      v * (subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).1 := by
    rw [subcellState2DL_momentum_one, subcellState2DL_fst, subcellMomY2DL_def, subcellRhoL1D_def,
      hδ, hmy]; ring
  have hmyR : (subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).2.1 1 =
      v * (subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).1 := by
    rw [subcellState2DR_momentum_one, subcellState2DR_fst, subcellMomY2DR_def, subcellRhoR1D_def,
      hδ, hmy]; ring
  have hcross : (subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).1 *
        (subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).2.1 1 =
      (subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).1 *
        (subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).2.1 1 := by
    rw [hmyL, hmyR]; ring
  have hdef0 : shearKineticDeficit aMinus aPlus (UInt.2.1 0 / UInt.1) UInt.1
      (subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).1
      ((subcellState2DL aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).2.1 1)
      (subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).1
      ((subcellState2DR aMinus aPlus ρℓ ρr (v * ρℓ) (v * ρr) UInt).2.1 1) = 0 :=
    shearKineticDeficit_eq_zero_of_cross_eq _ _ _ _ hcross
  have hI_pos : 0 < UInt.2.2 - (UInt.2.1 0 ^ 2 + UInt.2.1 1 ^ 2) / (2 * UInt.1) := by
    have h2 := hU.2; rwa [norm_sq_euclideanSpace_fin_two] at h2
  exact subcellState2D_admissible hU.1 haL haR hρℓ hρr (by rw [hdef0]; exact hI_pos)

/-- Concrete intended-domain sheared-air ($\gamma = 7 / 5$) non-vacuity witness with strictly
positive Jensen shear-kinetic deficit $D_y = 3 / 8 > 0$, verifying admissibility, exact 4-component
conservation, $x$-velocity continuity, and the exact pressure/internal-energy deficit formula. -/
theorem air_sheared_contact_subcell_witness :
    let UInt := mkEuler2D (3 / 2 : ℝ) 3 (3 / 2 : ℝ) 6
    let UL := subcellState2DL 0 4 1 2 0 3 UInt
    let UR := subcellState2DR 0 4 1 2 0 3 UInt
    UInt ∈ eulerAdmissibleSet 2 ∧ UL ∈ eulerAdmissibleSet 2 ∧ UR ∈ eulerAdmissibleSet 2 ∧
      (4 - 2 : ℝ) • UR + (2 - 0 : ℝ) • UL = (4 - 0 : ℝ) • UInt ∧
      velocityOfCons UL 0 = 2 ∧ velocityOfCons UR 0 = 2 ∧
      shearKineticDeficit 0 4 2 UInt.1 UL.1 (UL.2.1 1) UR.1 (UR.2.1 1) = 3 / 8 ∧
      eulerPressureOfCons (7 / 5 : ℝ) UL = eulerPressureOfCons (7 / 5 : ℝ) UR ∧
      eulerPressureOfCons (7 / 5 : ℝ) UL =
        eulerPressureOfCons (7 / 5 : ℝ) UInt - (7 / 5 - 1 : ℝ) * (3 / 8 : ℝ) := by
  dsimp only
  set UInt := mkEuler2D (3 / 2 : ℝ) 3 (3 / 2 : ℝ) 6
  set UL := subcellState2DL 0 4 1 2 0 3 UInt
  set UR := subcellState2DR 0 4 1 2 0 3 UInt
  have hU : UInt ∈ eulerAdmissibleSet 2 := by rw [mem_eulerAdmissibleSet_2d_iff]; norm_num
  have hu : UInt.2.1 0 / UInt.1 = 2 := by change (3 : ℝ) / (3 / 2) = 2; norm_num
  have hρL : UL.1 = 1 := by
    rw [subcellState2DL_fst, subcellRhoL1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def,
      subcellSlopePlus1D_def, hu, minmod_def]; dsimp [UInt]; norm_num
  have hρR : UR.1 = 2 := by
    rw [subcellState2DR_fst, subcellRhoR1D_def, subcellDelta1D_def, subcellSlopeMinus1D_def,
      subcellSlopePlus1D_def, hu, minmod_def]; dsimp [UInt]; norm_num
  have hmyL : UL.2.1 1 = 0 := by
    rw [subcellState2DL_momentum_one, subcellMomY2DL_def, subcellDelta1D_def,
      subcellSlopeMinus1D_def, subcellSlopePlus1D_def, hu, minmod_def]; dsimp [UInt]; norm_num
  have hmyR : UR.2.1 1 = 3 := by
    rw [subcellState2DR_momentum_one, subcellMomY2DR_def, subcellDelta1D_def,
      subcellSlopeMinus1D_def, subcellSlopePlus1D_def, hu, minmod_def]; dsimp [UInt]; norm_num
  have hdef : shearKineticDeficit 0 4 2 UInt.1 UL.1 (UL.2.1 1) UR.1 (UR.2.1 1) = 3 / 8 := by
    rw [shearKineticDeficit_def, hρL, hρR, hmyL, hmyR]; dsimp [UInt]; norm_num
  have hadm := subcellState2D_admissible (aMinus := 0) (aPlus := 4) (ρℓ := 1) (ρr := 2)
    (myℓ := 0) (myr := 3) (UInt := UInt) hU.1 (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    one_pos two_pos (by
      rw [hu, hdef]; change (3 / 8 : ℝ) < 6 - (3 ^ 2 + (3 / 2) ^ 2) / (2 * (3 / 2)); norm_num)
  have hcons := subcellState2D_conservation (UInt := UInt) (aMinus := 0) (aPlus := 4)
    (by norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num) 1 2 0 3
  rw [hu] at hcons
  have hvel := subcellState2D_velocityX_eq (aMinus := 0) (aPlus := 4) (ρℓ := 1) (ρr := 2)
    (myℓ := 0) (myr := 3) (UInt := UInt) hU.1.ne' hadm.1.1.ne' hadm.2.1.ne'
  rw [hu] at hvel
  have hpres := subcellState2D_pressure_eq (7 / 5 : ℝ) (aMinus := 0) (aPlus := 4)
    (ρℓ := 1) (ρr := 2) (myℓ := 0) (myr := 3) (UInt := UInt) (by norm_num) hU.1.ne'
    (by rw [hu]; norm_num) (by rw [hu]; norm_num) hadm.1.1.ne' hadm.2.1.ne'
  dsimp only at hpres
  rw [hu, hdef] at hpres
  exact ⟨hU, hadm.1, hadm.2, hcons, hvel.1, hvel.2, hdef, hpres.1, hpres.2.1⟩

end SubcellSolver2D

end Papers.arxiv_2405_07620
