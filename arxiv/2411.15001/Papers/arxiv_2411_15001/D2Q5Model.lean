module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Yongle Liu, Rémi Abgrall,
   "A Positive- And Bound-Preserving Vectorial Lattice Boltzmann Method in Two Dimensions",
   arXiv:2411.15001, https://arxiv.org/abs/2411.15001, DOI: https://doi.org/10.1137/24m1712412.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.15001/README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.GQL
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# D2Q5 Vectorial Lattice Boltzmann Model and First-Order Convex-Preserving Scheme

Formalizes Sections 1–2.1 and Propositions 1–4 of Wissocq, Liu, and Abgrall
(*A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions*), built
directly on the shared `CompressibleEuler` (`GQL`, `Entropy`, `EntropyPair`) and
`NumericalAnalysis.FiniteVolume` (`LaxFriedrichs`) carriers:

1. **Hyperbolic system and kinetic Maxwellian consistency** (`\label{eq:hyperbolic_PDE}`,
   `\label{eq:convex_G}`, `\label{eq:kinetic}`, `\label{eq:conditions_maxwellian}`, Bouchut):
   `IsConsistentMaxwellian`, `HasBouchutMonotonicity`, and bridges from 2D Euler
   (`CompressibleEuler.eulerAdmissibleSet 2`, `eulerFlux`, `eulerPressureOfCons`,
   `eulerMathEntropy`) to Eq. (`\label{eq:convex_G}`).
2. **Five-wave (D2Q5) kinetic model and Bouchut subcharacteristic criterion**
   (`\label{ex:D2Q5}`, `\label{eq:Bouchut_D2Q5}`):
   lattice shifts `d2q5ShiftX`/`d2q5ShiftY`, kinetic velocities `d2q5VelX`/`d2q5VelY`,
   Maxwellian functions `d2q5Maxwellian`, consistency `isConsistentMaxwellian_d2q5`, general
   real-diagonalizable Bouchut criterion `hasBouchutMonotonicity_d2q5`, specialization to 2D
   compressible Euler `hasBouchutMonotonicity_d2q5_euler`, scalar monotonicity
   `monotone_d2q5Maxwellian_scalar`, and necessity witness
   `not_hasBouchutMonotonicity_d2q5_subcharacteristic`.
3. **First-order explicit variable change and scheme** (`\label{eq:order1_implicit}`,
   `\label{eq:variable_change_O1}`, `\label{eq:order1_explicit}`, `\label{eq:1st-order_kinetic}`,
   `\label{ex:D2Q5_O1}`):
   `d2q5FirstOrderVarChange`, moment conservation `sum_d2q5FirstOrderVarChange`, implicit/explicit
   equivalence `d2q5FirstOrder_implicit_iff_explicit`, vanishing-relaxation limit
   `tendsto_d2q5FirstOrderVarUpdate_zero`, and `d2q5FirstOrderStep` / `d2q5FirstOrderMacroStep`.
4. **Scalar monotonicity, convex invariant-domain preservation, and Lax–Friedrichs FV equivalence**
   (Propositions 2–4, `\label{prop:convex_preservation_O1}`, `\label{eq:1st-order_FV}`,
   `\label{eq:1st-order_flux}`):
   `d2q5FirstOrderMacroStep_mono`, intermediate states `d2q5IntermState` (matching
   `eulerRusanovState`), exact convex decompositions (`d2q5FirstOrderMacroStep_eq_interm_convex`,
   `d2q5FirstOrderMacroStep_eq_wave_convex`), 2D Euler convex preservation and CFL `≤ 1 / 4`
   (`d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet`), finite-volume flux `d2q5FirstOrderFlux`
   (matching `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`), 2D discrete conservation
   `sum_Icc_d2q5FirstOrderMacroStep`, constant-state preservation, and sharpness/errata
   counterexamples (`d2q5FirstOrder_sub_bouchut_counterexample`,
   `intermConvex_alpha_lt_half_counterexample`).

## Main declarations

- `VectorialLBM.IsConsistentMaxwellian`, `VectorialLBM.HasBouchutMonotonicity`
- `VectorialLBM.d2q5ShiftX`, `VectorialLBM.d2q5ShiftY`, `VectorialLBM.d2q5VelX`,
  `VectorialLBM.d2q5VelY`, `VectorialLBM.d2q5Maxwellian`,
  `VectorialLBM.isConsistentMaxwellian_d2q5`, `VectorialLBM.hasBouchutMonotonicity_d2q5`,
  `VectorialLBM.hasBouchutMonotonicity_d2q5_euler`, `VectorialLBM.monotone_d2q5Maxwellian_scalar`
- `VectorialLBM.d2q5FirstOrderVarChange`, `VectorialLBM.sum_d2q5FirstOrderVarChange`,
  `VectorialLBM.d2q5FirstOrder_implicit_iff_explicit`, `VectorialLBM.d2q5FirstOrderStep`,
  `VectorialLBM.d2q5FirstOrderMacroStep`, `VectorialLBM.d2q5FirstOrderMacroStep_mono`
- `VectorialLBM.d2q5IntermState`, `VectorialLBM.d2q5FirstOrderMacroStep_eq_interm_convex`,
  `VectorialLBM.d2q5FirstOrderMacroStep_eq_wave_convex`,
  `VectorialLBM.d2q5FirstOrderMacroStep_mem_convex`,
  `VectorialLBM.d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet`,
  `VectorialLBM.d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet_general`,
  `VectorialLBM.d2q5FirstOrderFlux`, `VectorialLBM.d2q5FirstOrderFlux_eq_laxFriedrichsFlux`,
  `VectorialLBM.d2q5FirstOrderMacroStep_eq_fv`, `VectorialLBM.sum_Icc_d2q5FirstOrderMacroStep`
- `VectorialLBM.d2q5FirstOrder_admissible_witness`,
  `VectorialLBM.d2q5FirstOrder_sub_bouchut_counterexample`,
  `VectorialLBM.intermConvex_alpha_lt_half_counterexample`

## Source correspondence

Corresponds to `main.tex` Sections 1–2.1:
- `\label{eq:hyperbolic_PDE}`, `\label{eq:convex_G}`: `eulerAdmissibleSet_two_iff_velocity`,
  `eulerPressureOfCons_two_eq`, `eulerFlux_zero_eq`, `eulerFlux_one_eq`, `eulerMathEntropy_two_eq`.
- `\label{eq:conditions_maxwellian}`, Bouchut definition: `IsConsistentMaxwellian`,
  `HasBouchutMonotonicity`.
- `\label{ex:D2Q5}`, `\label{eq:Bouchut_D2Q5}` (Prop 1): `d2q5ShiftX`, `d2q5ShiftY`, `d2q5VelX`,
  `d2q5VelY`, `d2q5Maxwellian`, `isConsistentMaxwellian_d2q5`, `hasBouchutMonotonicity_d2q5`,
  `hasBouchutMonotonicity_d2q5_euler`.
- `\label{eq:order1_implicit}`–`\label{ex:D2Q5_O1}`: `d2q5FirstOrderVarChange`,
  `sum_d2q5FirstOrderVarChange`, `d2q5FirstOrder_implicit_iff_explicit`,
  `tendsto_d2q5FirstOrderVarUpdate_zero`, `d2q5FirstOrderStep`, `d2q5FirstOrderMacroStep`.
- Prop 2: `d2q5FirstOrderMacroStep_mono`.
- `\label{prop:convex_preservation_O1}` (Prop 3): `d2q5IntermState`,
  `d2q5FirstOrderMacroStep_eq_interm_convex`, `d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet`,
  `d2q5FirstOrderMacroStep_cfl_le_quarter`.
- `\label{eq:1st-order_FV}`, `\label{eq:1st-order_flux}` (Prop 4): `d2q5FirstOrderFlux`,
  `d2q5FirstOrderFlux_eq_laxFriedrichsFlux`, `d2q5FirstOrderMacroStep_eq_fv`,
  `sum_Icc_d2q5FirstOrderMacroStep`. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped BigOperators CompressibleEuler Filter Matrix

noncomputable section

namespace Papers.arxiv_2411_15001.VectorialLBM

open PaperLib

/-! ### 1. Hyperbolic Consistency, Bouchut Criterion, and 2D Euler Bridges -/

section KineticConsistency

/-- Compatibility of a `Q`-velocity set of kinetic Maxwellians `M k : E → E` with physical
fluxes `(f, g)` and discrete velocities `(ex, ey)`: zeroth moment equals identity and first
moments equal `(f, g)`. -/
def IsConsistentMaxwellian {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ex ey : Fin Q → ℝ) (M : Fin Q → E → E) (f g : E → E) : Prop :=
  ∀ u : E, (∑ k : Fin Q, M k u = u) ∧ (∑ k : Fin Q, ex k • M k u = f u) ∧
    (∑ k : Fin Q, ey k • M k u = g u)

/-- Definitional unfolding of `IsConsistentMaxwellian`. -/
theorem isConsistentMaxwellian_def {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ex ey : Fin Q → ℝ) (M : Fin Q → E → E) (f g : E → E) :
    IsConsistentMaxwellian ex ey M f g =
      (∀ u : E, (∑ k : Fin Q, M k u = u) ∧ (∑ k : Fin Q, ex k • M k u = f u) ∧
        (∑ k : Fin Q, ey k • M k u = g u)) := rfl

@[simp, grind =]
theorem isConsistentMaxwellian_iff {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ex ey : Fin Q → ℝ} {M : Fin Q → E → E} {f g : E → E} :
    IsConsistentMaxwellian ex ey M f g ↔
      ∀ u : E, (∑ k : Fin Q, M k u = u) ∧ (∑ k : Fin Q, ex k • M k u = f u) ∧
        (∑ k : Fin Q, ey k • M k u = g u) := Iff.rfl

theorem IsConsistentMaxwellian.sum_eq {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ex ey : Fin Q → ℝ} {M : Fin Q → E → E} {f g : E → E}
    (h : IsConsistentMaxwellian ex ey M f g) (u : E) : ∑ k : Fin Q, M k u = u := (h u).1

theorem IsConsistentMaxwellian.sum_velX_smul {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ex ey : Fin Q → ℝ} {M : Fin Q → E → E} {f g : E → E}
    (h : IsConsistentMaxwellian ex ey M f g) (u : E) : ∑ k : Fin Q, ex k • M k u = f u :=
  (h u).2.1

theorem IsConsistentMaxwellian.sum_velY_smul {Q : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ex ey : Fin Q → ℝ} {M : Fin Q → E → E} {f g : E → E}
    (h : IsConsistentMaxwellian ex ey M f g) (u : E) : ∑ k : Fin Q, ey k • M k u = g u :=
  (h u).2.2

/-- **Bouchut monotonicity criterion**: at state `u : Fin p → ℝ`, every Maxwellian `M k` is
Fréchet differentiable with Jacobian matrix real-diagonalizable having nonnegative eigenvalues. -/
def HasBouchutMonotonicity {Q p : ℕ} (M : Fin Q → (Fin p → ℝ) → (Fin p → ℝ))
    (u : Fin p → ℝ) : Prop :=
  ∀ k : Fin Q, ∃ (DM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) (P : Matrix (Fin p) (Fin p) ℝ)
      (d : Fin p → ℝ), HasFDerivAt (M k) DM u ∧ IsUnit P.det ∧
        P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧ ∀ i : Fin p, 0 ≤ d i

/-- Definitional unfolding of `HasBouchutMonotonicity`. -/
theorem hasBouchutMonotonicity_def {Q p : ℕ} (M : Fin Q → (Fin p → ℝ) → (Fin p → ℝ))
    (u : Fin p → ℝ) :
    HasBouchutMonotonicity M u =
      (∀ k : Fin Q, ∃ (DM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) (P : Matrix (Fin p) (Fin p) ℝ)
        (d : Fin p → ℝ), HasFDerivAt (M k) DM u ∧ IsUnit P.det ∧
          P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧
          ∀ i : Fin p, 0 ≤ d i) := rfl

@[simp, grind =]
theorem hasBouchutMonotonicity_iff {Q p : ℕ} {M : Fin Q → (Fin p → ℝ) → (Fin p → ℝ)}
    {u : Fin p → ℝ} :
    HasBouchutMonotonicity M u ↔
      ∀ k : Fin Q, ∃ (DM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) (P : Matrix (Fin p) (Fin p) ℝ)
        (d : Fin p → ℝ), HasFDerivAt (M k) DM u ∧ IsUnit P.det ∧
          P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧
          ∀ i : Fin p, 0 ≤ d i := Iff.rfl

/-- Every Maxwellian Jacobian satisfying `HasBouchutMonotonicity` is
`Matrix.IsRealDiagonalizable`. -/
theorem HasBouchutMonotonicity.isRealDiagonalizable {Q p : ℕ}
    {M : Fin Q → (Fin p → ℝ) → (Fin p → ℝ)} {u : Fin p → ℝ} (h : HasBouchutMonotonicity M u)
    (k : Fin Q) :
    ∃ DM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ),
      HasFDerivAt (M k) DM u ∧
        Matrix.IsRealDiagonalizable (LinearMap.toMatrix' DM.toLinearMap) := by
  obtain ⟨DM, P, d, hDM, hP, hdiag, _⟩ := h k
  exact ⟨DM, hDM, P, d, hP, hdiag⟩

end KineticConsistency

section EulerBridges

/-- Explicit 2D component characterization of `CompressibleEuler.eulerAdmissibleSet 2` in terms of
velocities `v₁ = m₁ / ρ`, `v₂ = m₂ / ρ`. -/
theorem eulerAdmissibleSet_two_iff_velocity (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    U ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔
      0 < U.1 ∧ 0 < U.2.2 - (1 / 2 : ℝ) * U.1 * ((U.2.1 0 / U.1) ^ 2 + (U.2.1 1 / U.1) ^ 2) := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
  have hnorm : ‖U.2.1‖ ^ 2 = U.2.1 0 ^ 2 + U.2.1 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq]
  rw [hnorm]
  constructor
  · rintro ⟨hρ, hI⟩
    refine ⟨hρ, ?_⟩
    have hid : (1 / 2 : ℝ) * U.1 * ((U.2.1 0 / U.1) ^ 2 + (U.2.1 1 / U.1) ^ 2) =
        (U.2.1 0 ^ 2 + U.2.1 1 ^ 2) / (2 * U.1) := by
      field_simp [hρ.ne']
    linarith
  · rintro ⟨hρ, hI⟩
    refine ⟨hρ, ?_⟩
    have hid : (1 / 2 : ℝ) * U.1 * ((U.2.1 0 / U.1) ^ 2 + (U.2.1 1 / U.1) ^ 2) =
        (U.2.1 0 ^ 2 + U.2.1 1 ^ 2) / (2 * U.1) := by
      field_simp [hρ.ne']
    linarith

/-- Explicit 2D formula for polytropic pressure `p = (γ - 1) (E - ½ ρ (v₁² + v₂²))` when
`ρ ≠ 0`. -/
theorem eulerPressureOfCons_two_eq {γ : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hρ : U.1 ≠ 0) :
    CompressibleEuler.eulerPressureOfCons γ U =
      (γ - 1) * (U.2.2 - (1 / 2 : ℝ) * U.1 * ((U.2.1 0 / U.1) ^ 2 + (U.2.1 1 / U.1) ^ 2)) := by
  rw [CompressibleEuler.eulerPressureOfCons_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  field_simp [hρ]

/-- Explicit 2D $x$-flux components `(ρ v₁, ρ v₁² + p, ρ v₁ v₂, (E + p) v₁)` when `ρ ≠ 0`. -/
theorem eulerFlux_zero_eq {γ : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρ : U.1 ≠ 0) :
    let v1 := U.2.1 0 / U.1
    let v2 := U.2.1 1 / U.1
    let p := CompressibleEuler.eulerPressureOfCons γ U
    (CompressibleEuler.eulerFlux γ 0 U).1 = U.1 * v1 ∧
      (CompressibleEuler.eulerFlux γ 0 U).2.1 0 = U.1 * v1 ^ 2 + p ∧
      (CompressibleEuler.eulerFlux γ 0 U).2.1 1 = U.1 * v1 * v2 ∧
      (CompressibleEuler.eulerFlux γ 0 U).2.2 = (U.2.2 + p) * v1 := by
  have hs0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
  have hs1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
  simp only [CompressibleEuler.eulerFlux_fst, CompressibleEuler.eulerFlux_momentum,
    CompressibleEuler.eulerFlux_energy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, hs1]
  refine ⟨?_, ?_, ?_, trivial⟩
  · field_simp [hρ]
  · simp only [mul_one]; field_simp [hρ]
  · simp only [mul_zero, add_zero]; field_simp [hρ]

/-- Explicit 2D $y$-flux components `(ρ v₂, ρ v₁ v₂, ρ v₂² + p, (E + p) v₂)` when `ρ ≠ 0`. -/
theorem eulerFlux_one_eq {γ : ℝ} {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρ : U.1 ≠ 0) :
    let v1 := U.2.1 0 / U.1
    let v2 := U.2.1 1 / U.1
    let p := CompressibleEuler.eulerPressureOfCons γ U
    (CompressibleEuler.eulerFlux γ 1 U).1 = U.1 * v2 ∧
      (CompressibleEuler.eulerFlux γ 1 U).2.1 0 = U.1 * v1 * v2 ∧
      (CompressibleEuler.eulerFlux γ 1 U).2.1 1 = U.1 * v2 ^ 2 + p ∧
      (CompressibleEuler.eulerFlux γ 1 U).2.2 = (U.2.2 + p) * v2 := by
  have hs0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
  have hs1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp
  simp only [CompressibleEuler.eulerFlux_fst, CompressibleEuler.eulerFlux_momentum,
    CompressibleEuler.eulerFlux_energy, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, hs1]
  refine ⟨?_, ?_, ?_, trivial⟩
  · field_simp [hρ]
  · simp only [mul_zero, add_zero]; field_simp [hρ]
  · simp only [mul_one]; field_simp [hρ]

/-- Exact relationship between `CompressibleEuler.eulerMathEntropy` and
`-ρ * (log p - γ * log ρ)` on `CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem eulerMathEntropy_two_eq {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    let p := CompressibleEuler.eulerPressureOfCons γ U
    CompressibleEuler.eulerMathEntropy γ U =
      -U.1 * (Real.log p - γ * Real.log U.1) + U.1 * Real.log (γ - 1) := by
  rw [CompressibleEuler.eulerMathEntropy_def,
    CompressibleEuler.idealGasEntropy_eq_log_decomp hγ hU.1
      (CompressibleEuler.eulerPressureOfCons_pos hγ hU)]
  ring

end EulerBridges

/-! ### 2. The Five-Wave (D2Q5) Kinetic Model and Bouchut Criterion (Prop 1) -/

section D2Q5Definition

/-- Discrete $x$-direction integer stencil shifts `![1, -1, 0, 0, 0]` for D2Q5. -/
def d2q5ShiftX : Fin 5 → ℤ := ![1, -1, 0, 0, 0]

/-- Discrete $y$-direction integer stencil shifts `![0, 0, 1, -1, 0]` for D2Q5. -/
def d2q5ShiftY : Fin 5 → ℤ := ![0, 0, 1, -1, 0]

theorem d2q5ShiftX_def : d2q5ShiftX = ![1, -1, 0, 0, 0] := rfl
theorem d2q5ShiftY_def : d2q5ShiftY = ![0, 0, 1, -1, 0] := rfl

@[simp, grind =] theorem d2q5ShiftX_zero : d2q5ShiftX 0 = 1 := rfl
@[simp, grind =] theorem d2q5ShiftX_one : d2q5ShiftX 1 = -1 := rfl
@[simp, grind =] theorem d2q5ShiftX_two : d2q5ShiftX 2 = 0 := rfl
@[simp, grind =] theorem d2q5ShiftX_three : d2q5ShiftX 3 = 0 := rfl
@[simp, grind =] theorem d2q5ShiftX_four : d2q5ShiftX 4 = 0 := rfl

@[simp, grind =] theorem d2q5ShiftY_zero : d2q5ShiftY 0 = 0 := rfl
@[simp, grind =] theorem d2q5ShiftY_one : d2q5ShiftY 1 = 0 := rfl
@[simp, grind =] theorem d2q5ShiftY_two : d2q5ShiftY 2 = 1 := rfl
@[simp, grind =] theorem d2q5ShiftY_three : d2q5ShiftY 3 = -1 := rfl
@[simp, grind =] theorem d2q5ShiftY_four : d2q5ShiftY 4 = 0 := rfl

/-- Discrete $x$-direction kinetic velocities `(a, -a, 0, 0, 0)` for D2Q5. -/
def d2q5VelX (a : ℝ) : Fin 5 → ℝ := fun k ↦ (d2q5ShiftX k : ℝ) * a

/-- Discrete $y$-direction kinetic velocities `(0, 0, a, -a, 0)` for D2Q5. -/
def d2q5VelY (a : ℝ) : Fin 5 → ℝ := fun k ↦ (d2q5ShiftY k : ℝ) * a

theorem d2q5VelX_def (a : ℝ) : d2q5VelX a = fun k ↦ (d2q5ShiftX k : ℝ) * a := rfl
theorem d2q5VelY_def (a : ℝ) : d2q5VelY a = fun k ↦ (d2q5ShiftY k : ℝ) * a := rfl

@[simp, grind =] theorem d2q5VelX_zero (a : ℝ) : d2q5VelX a 0 = a := by
  simp [d2q5VelX_def]

@[simp, grind =] theorem d2q5VelX_one (a : ℝ) : d2q5VelX a 1 = -a := by
  simp [d2q5VelX_def]

@[simp, grind =] theorem d2q5VelX_two (a : ℝ) : d2q5VelX a 2 = 0 := by
  simp [d2q5VelX_def]

@[simp, grind =] theorem d2q5VelX_three (a : ℝ) : d2q5VelX a 3 = 0 := by
  simp [d2q5VelX_def]

@[simp, grind =] theorem d2q5VelX_four (a : ℝ) : d2q5VelX a 4 = 0 := by
  simp [d2q5VelX_def]

@[simp, grind =] theorem d2q5VelY_zero (a : ℝ) : d2q5VelY a 0 = 0 := by
  simp [d2q5VelY_def]

@[simp, grind =] theorem d2q5VelY_one (a : ℝ) : d2q5VelY a 1 = 0 := by
  simp [d2q5VelY_def]

@[simp, grind =] theorem d2q5VelY_two (a : ℝ) : d2q5VelY a 2 = a := by
  simp [d2q5VelY_def]

@[simp, grind =] theorem d2q5VelY_three (a : ℝ) : d2q5VelY a 3 = -a := by
  simp [d2q5VelY_def]

@[simp, grind =] theorem d2q5VelY_four (a : ℝ) : d2q5VelY a 4 = 0 := by
  simp [d2q5VelY_def]

/-- Maxwellian equilibrium distributions `M₁, …, M₅` (indexed `0..4`) for the D2Q5 model with
rest-weight parameter `α` and kinetic speed `a`. -/
def d2q5Maxwellian {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (k : Fin 5) (u : E) : E :=
  match k with
  | 0 => ((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • f u
  | 1 => ((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • f u
  | 2 => ((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • g u
  | 3 => ((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • g u
  | 4 => α • u

theorem d2q5Maxwellian_def {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E)
    (α a : ℝ) (k : Fin 5) (u : E) :
    d2q5Maxwellian f g α a k u =
      match k with
      | 0 => ((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • f u
      | 1 => ((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • f u
      | 2 => ((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • g u
      | 3 => ((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • g u
      | 4 => α • u := rfl

@[simp, grind =]
theorem d2q5Maxwellian_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (u : E) :
    d2q5Maxwellian f g α a 0 u = ((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • f u := rfl

@[simp, grind =]
theorem d2q5Maxwellian_one {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (u : E) :
    d2q5Maxwellian f g α a 1 u = ((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • f u := rfl

@[simp, grind =]
theorem d2q5Maxwellian_two {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (u : E) :
    d2q5Maxwellian f g α a 2 u = ((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • g u := rfl

@[simp, grind =]
theorem d2q5Maxwellian_three {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (u : E) :
    d2q5Maxwellian f g α a 3 u = ((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • g u := rfl

@[simp, grind =]
theorem d2q5Maxwellian_four {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (u : E) :
    d2q5Maxwellian f g α a 4 u = α • u := rfl

/-- Zeroth-moment sum of D2Q5 Maxwellians recovers `u` identically for any `α, a`. -/
@[simp]
theorem d2q5Maxwellian_sum {E : Type*} [AddCommGroup E] [Module ℝ E] (f g : E → E) (α a : ℝ)
    (u : E) :
    ∑ k : Fin 5, d2q5Maxwellian f g α a k u = u := by
  rw [Fin.sum_univ_five]
  simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
    d2q5Maxwellian_four]
  module

/-- Moment consistency of `d2q5Maxwellian` for every nonzero kinetic speed `a ≠ 0` and any
`α : ℝ`. -/
theorem isConsistentMaxwellian_d2q5 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a : ℝ} (ha : a ≠ 0) :
    IsConsistentMaxwellian (d2q5VelX a) (d2q5VelY a) (d2q5Maxwellian f g α a) f g := by
  intro u
  refine ⟨d2q5Maxwellian_sum f g α a u, ?_, ?_⟩
  · rw [Fin.sum_univ_five]
    simp only [d2q5VelX_zero, d2q5VelX_one, d2q5VelX_two, d2q5VelX_three, d2q5VelX_four,
      d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
      d2q5Maxwellian_four, zero_smul, add_zero, neg_smul]
    have ha2 : a * (2 * a)⁻¹ + a * (2 * a)⁻¹ = 1 := by
      field_simp [ha]
      norm_num
    calc
      a • (((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • f u) +
          -(a • (((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • f u))
          = (a * (2 * a)⁻¹ + a * (2 * a)⁻¹) • f u := by module
      _ = f u := by rw [ha2, one_smul]
  · rw [Fin.sum_univ_five]
    simp only [d2q5VelY_zero, d2q5VelY_one, d2q5VelY_two, d2q5VelY_three, d2q5VelY_four,
      d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
      d2q5Maxwellian_four, zero_smul, zero_add, add_zero, neg_smul]
    have ha2 : a * (2 * a)⁻¹ + a * (2 * a)⁻¹ = 1 := by
      field_simp [ha]
      norm_num
    calc
      a • (((1 - α) / 4 : ℝ) • u + (2 * a)⁻¹ • g u) +
          -(a • (((1 - α) / 4 : ℝ) • u - (2 * a)⁻¹ • g u))
          = (a * (2 * a)⁻¹ + a * (2 * a)⁻¹) • g u := by module
      _ = g u := by rw [ha2, one_smul]

end D2Q5Definition

section BouchutD2Q5

private lemma bouchut_linearComb_aux {p : ℕ}
    {h : (Fin p → ℝ) → (Fin p → ℝ)} {Dh : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)}
    {u : Fin p → ℝ} (hh : HasFDerivAt h Dh u)
    {P : Matrix (Fin p) (Fin p) ℝ} {lam : Fin p → ℝ}
    (hP : IsUnit P.det)
    (hdiag : P⁻¹ * LinearMap.toMatrix' Dh.toLinearMap * P = Matrix.diagonal lam)
    (c0 c1 : ℝ) (hbound : ∀ i : Fin p, |c1 * lam i| ≤ c0) :
    ∃ (DM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)) (Q : Matrix (Fin p) (Fin p) ℝ)
      (d : Fin p → ℝ),
      HasFDerivAt (fun x ↦ c0 • x + c1 • h x) DM u ∧ IsUnit Q.det ∧
        Q⁻¹ * LinearMap.toMatrix' DM.toLinearMap * Q = Matrix.diagonal d ∧
        ∀ i : Fin p, 0 ≤ d i := by
  let DM : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ) :=
    c0 • ContinuousLinearMap.id ℝ (Fin p → ℝ) + c1 • Dh
  have hDM : HasFDerivAt (fun x ↦ c0 • x + c1 • h x) DM u :=
    ((hasFDerivAt_id u).const_smul c0).add (hh.const_smul c1)
  have hmat : LinearMap.toMatrix' DM.toLinearMap =
      c0 • 1 + c1 • LinearMap.toMatrix' Dh.toLinearMap := by
    ext i j
    simp [DM, LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  refine ⟨DM, P, fun i ↦ c0 + c1 * lam i, hDM, hP, ?_, fun i ↦ ?_⟩
  · rw [hmat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hP, Matrix.mul_smul, Matrix.smul_mul, hdiag]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · have hlo : -c0 ≤ c1 * lam i := (abs_le.mp (hbound i)).1
    linarith

/-- **Bouchut monotonicity criterion for the D2Q5 Maxwellians** (Proposition 1):
if `f` and `g` are Fréchet differentiable at `u` with real-diagonalizable Jacobian matrices having
spectral bounds `∀ i, |λ_f i| ≤ ρmax` and `∀ i, |λ_g i| ≤ ρmax`, then for `0 ≤ α < 1` and
subcharacteristic speed `2 * ρmax / (1 - α) ≤ a` (`0 < a`), all five D2Q5 Maxwellians satisfy
`HasBouchutMonotonicity`. -/
theorem hasBouchutMonotonicity_d2q5 {p : ℕ}
    {f g : (Fin p → ℝ) → (Fin p → ℝ)}
    {Df Dg : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)} {u : Fin p → ℝ}
    (hf : HasFDerivAt f Df u) (hg : HasFDerivAt g Dg u)
    {Pf Pg : Matrix (Fin p) (Fin p) ℝ} {lf lg : Fin p → ℝ}
    (hPf : IsUnit Pf.det)
    (hdiagf : Pf⁻¹ * LinearMap.toMatrix' Df.toLinearMap * Pf = Matrix.diagonal lf)
    (hPg : IsUnit Pg.det)
    (hdiagg : Pg⁻¹ * LinearMap.toMatrix' Dg.toLinearMap * Pg = Matrix.diagonal lg)
    {α a ρmax : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 < a)
    (hlf : ∀ i : Fin p, |lf i| ≤ ρmax) (hlg : ∀ i : Fin p, |lg i| ≤ ρmax)
    (hsub : 2 * ρmax / (1 - α) ≤ a) :
    HasBouchutMonotonicity (d2q5Maxwellian f g α a) u := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have ha2 : 0 < 2 * a := by positivity
  have hbound : 2 * ρmax ≤ (1 - α) * a := by linarith [(div_le_iff₀ h1α).mp hsub]
  have hdiv : ρmax / (2 * a) ≤ (1 - α) / 4 := (div_le_iff₀ ha2).mpr (by linarith)
  intro k
  fin_cases k
  · change ∃ DM P d, HasFDerivAt (d2q5Maxwellian f g α a 0) DM u ∧ IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧ ∀ i : Fin p, 0 ≤ d i
    have hM : d2q5Maxwellian f g α a 0 = fun x ↦ ((1 - α) / 4) • x + (2 * a)⁻¹ • f x := by
      ext x i; simp [d2q5Maxwellian_zero]
    rw [hM]
    refine bouchut_linearComb_aux hf hPf hdiagf ((1 - α) / 4) (2 * a)⁻¹ fun i ↦ ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha2), inv_mul_eq_div]
    exact le_trans (div_le_div_of_nonneg_right (hlf i) ha2.le) hdiv
  · change ∃ DM P d, HasFDerivAt (d2q5Maxwellian f g α a 1) DM u ∧ IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧ ∀ i : Fin p, 0 ≤ d i
    have hM : d2q5Maxwellian f g α a 1 = fun x ↦ ((1 - α) / 4) • x + (-(2 * a)⁻¹) • f x := by
      ext x i; simp [d2q5Maxwellian_one, sub_eq_add_neg, neg_smul]
    rw [hM]
    refine bouchut_linearComb_aux hf hPf hdiagf ((1 - α) / 4) (-(2 * a)⁻¹) fun i ↦ ?_
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha2), inv_mul_eq_div]
    exact le_trans (div_le_div_of_nonneg_right (hlf i) ha2.le) hdiv
  · change ∃ DM P d, HasFDerivAt (d2q5Maxwellian f g α a 2) DM u ∧ IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧ ∀ i : Fin p, 0 ≤ d i
    have hM : d2q5Maxwellian f g α a 2 = fun x ↦ ((1 - α) / 4) • x + (2 * a)⁻¹ • g x := by
      ext x i; simp [d2q5Maxwellian_two]
    rw [hM]
    refine bouchut_linearComb_aux hg hPg hdiagg ((1 - α) / 4) (2 * a)⁻¹ fun i ↦ ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha2), inv_mul_eq_div]
    exact le_trans (div_le_div_of_nonneg_right (hlg i) ha2.le) hdiv
  · change ∃ DM P d, HasFDerivAt (d2q5Maxwellian f g α a 3) DM u ∧ IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧ ∀ i : Fin p, 0 ≤ d i
    have hM : d2q5Maxwellian f g α a 3 = fun x ↦ ((1 - α) / 4) • x + (-(2 * a)⁻¹) • g x := by
      ext x i; simp [d2q5Maxwellian_three, sub_eq_add_neg, neg_smul]
    rw [hM]
    refine bouchut_linearComb_aux hg hPg hdiagg ((1 - α) / 4) (-(2 * a)⁻¹) fun i ↦ ?_
    rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr ha2), inv_mul_eq_div]
    exact le_trans (div_le_div_of_nonneg_right (hlg i) ha2.le) hdiv
  · change ∃ DM P d, HasFDerivAt (d2q5Maxwellian f g α a 4) DM u ∧ IsUnit P.det ∧
      P⁻¹ * LinearMap.toMatrix' DM.toLinearMap * P = Matrix.diagonal d ∧ ∀ i : Fin p, 0 ≤ d i
    have hM : d2q5Maxwellian f g α a 4 = fun x ↦ α • x := by
      ext x i; simp [d2q5Maxwellian_four]
    rw [hM]
    refine ⟨α • ContinuousLinearMap.id ℝ (Fin p → ℝ), 1, fun _ ↦ α,
      (hasFDerivAt_id u).const_smul α, by simp, ?_, fun _ ↦ hα0⟩
    rw [inv_one, Matrix.one_mul, Matrix.mul_one]
    ext i j
    simp [LinearMap.toMatrix'_apply, Pi.single_apply, Matrix.diagonal_apply]

private theorem hasFDerivAt_eulerFlux_fin {d : ℕ} (γ : ℝ) (j : Fin d)
    {v : Fin (d + 2) → ℝ} (hv0 : (CompressibleEuler.finToCons v).1 ≠ 0) :
    ∃ DF : (Fin (d + 2) → ℝ) →L[ℝ] (Fin (d + 2) → ℝ),
      HasFDerivAt (fun x ↦ CompressibleEuler.consToFin
          (CompressibleEuler.eulerFlux γ j (CompressibleEuler.finToCons x))) DF v ∧
        LinearMap.toMatrix' DF.toLinearMap =
          CompressibleEuler.eulerFluxJacMatrix γ j (CompressibleEuler.finToCons v) := by
  let U := CompressibleEuler.finToCons v
  obtain ⟨DU, hDU, hDU_eq⟩ := CompressibleEuler.hasFDerivAt_eulerFlux_eq_linearMap γ j hv0
  let E1 := (CompressibleEuler.consToFin (d := d)).toLinearMap.toContinuousLinearMap
  let E2 := (CompressibleEuler.finToCons (d := d)).toLinearMap.toContinuousLinearMap
  have h2 : HasFDerivAt (CompressibleEuler.finToCons (d := d)) E2 v := E2.hasFDerivAt
  have h1 : HasFDerivAt (CompressibleEuler.consToFin (d := d)) E1
      (CompressibleEuler.eulerFlux γ j U) :=
    E1.hasFDerivAt
  have hcomp : HasFDerivAt (fun x ↦ CompressibleEuler.consToFin
      (CompressibleEuler.eulerFlux γ j (CompressibleEuler.finToCons x)))
      (E1.comp (DU.comp E2)) v :=
    h1.comp v (hDU.comp v h2)
  refine ⟨E1.comp (DU.comp E2), hcomp, ?_⟩
  rw [CompressibleEuler.eulerFluxJacMatrix_def]
  congr 1
  refine LinearMap.ext fun x ↦ ?_
  change CompressibleEuler.consToFin (DU (CompressibleEuler.finToCons x)) =
    CompressibleEuler.consToFin (CompressibleEuler.eulerFluxJac γ j U
      (CompressibleEuler.finToCons x))
  have hDUx : DU (CompressibleEuler.finToCons x) =
      CompressibleEuler.eulerFluxJac γ j U (CompressibleEuler.finToCons x) := by
    rw [← ContinuousLinearMap.coe_coe, hDU_eq]
  rw [hDUx]

/-- **2D Compressible Euler specialization of Bouchut's criterion** (Prop 1 on
`eulerAdmissibleSet 2`): for `γ > 1`, `v` representing an admissible state in
`eulerAdmissibleSet 2`, `0 ≤ α < 1`, and `a ≥ 2 * λ / (1 - α)` where `λ` bounds both characteristic
speeds `‖velocityOfCons U‖ + c` (or componentwise `|u_j| + c`), all five D2Q5 Maxwellians on
`Fin 4 → ℝ` satisfy `HasBouchutMonotonicity`. -/
theorem hasBouchutMonotonicity_d2q5_euler {γ : ℝ} (hγ : 1 < γ)
    {v : Fin 4 → ℝ} (hv : CompressibleEuler.finToCons v ∈ CompressibleEuler.eulerAdmissibleSet 2)
    {α a lam : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hlam0 : |CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons v) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (CompressibleEuler.finToCons v).1
        (CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons v))) ≤ lam)
    (hlam1 : |CompressibleEuler.velocityOfCons (CompressibleEuler.finToCons v) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (CompressibleEuler.finToCons v).1
        (CompressibleEuler.eulerPressureOfCons γ (CompressibleEuler.finToCons v))) ≤ lam)
    (ha : 2 * lam / (1 - α) ≤ a) :
    HasBouchutMonotonicity
      (d2q5Maxwellian
        (fun x ↦ CompressibleEuler.consToFin
          (CompressibleEuler.eulerFlux γ 0 (CompressibleEuler.finToCons x)))
        (fun x ↦ CompressibleEuler.consToFin
          (CompressibleEuler.eulerFlux γ 1 (CompressibleEuler.finToCons x))) α a) v := by
  let U := CompressibleEuler.finToCons v
  have hρ : U.1 ≠ 0 := hv.1.ne'
  obtain ⟨Df, hf, hDf⟩ := hasFDerivAt_eulerFlux_fin γ 0 hρ
  obtain ⟨Dg, hg, hDg⟩ := hasFDerivAt_eulerFlux_fin γ 1 hρ
  have hc_pos : 0 < Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ U.1
      (CompressibleEuler.eulerPressureOfCons γ U)) := by
    rw [Real.sqrt_pos, CompressibleEuler.polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (CompressibleEuler.eulerPressureOfCons_pos hγ hv)) hv.1
  have hlam_pos : 0 < lam := by
    linarith [abs_nonneg (CompressibleEuler.velocityOfCons U 0)]
  have ha_pos : 0 < a := lt_of_lt_of_le
    (div_pos (mul_pos two_pos hlam_pos) (sub_pos.mpr hα1)) ha
  have hPf := CompressibleEuler.isUnit_eulerFluxJacEigvecMatrix_det hγ 0 hv
  have hPg := CompressibleEuler.isUnit_eulerFluxJacEigvecMatrix_det hγ 1 hv
  have hdiagf := CompressibleEuler.eulerFluxJacMatrix_conj_eigvec hγ 0 hv
  have hdiagg := CompressibleEuler.eulerFluxJacMatrix_conj_eigvec hγ 1 hv
  rw [← hDf] at hdiagf
  rw [← hDg] at hdiagg
  refine hasBouchutMonotonicity_d2q5 hf hg hPf hdiagf hPg hdiagg hα0 hα1 ha_pos
    (ρmax := lam) ?_ ?_ ha
  · intro i
    have hroot : (CompressibleEuler.eulerFluxJacMatrix γ 0 U).charpoly.IsRoot
        (CompressibleEuler.eulerFluxJacEigvals γ 0 U i) := by
      rw [CompressibleEuler.isRoot_charpoly_eulerFluxJacMatrix_iff hγ 0 hv]
      fin_cases i
      · exact Or.inl (CompressibleEuler.eulerFluxJacEigvals_zero γ 0 U)
      · exact Or.inr (Or.inl (CompressibleEuler.eulerFluxJacEigvals_momentum γ 0 0 U))
      · exact Or.inr (Or.inl (CompressibleEuler.eulerFluxJacEigvals_momentum γ 0 1 U))
      · exact Or.inr (Or.inr (CompressibleEuler.eulerFluxJacEigvals_last γ 0 U))
    exact (CompressibleEuler.abs_eigenvalue_le_eulerFluxJac hγ 0 hv hroot).2.1.trans hlam0
  · intro i
    have hroot : (CompressibleEuler.eulerFluxJacMatrix γ 1 U).charpoly.IsRoot
        (CompressibleEuler.eulerFluxJacEigvals γ 1 U i) := by
      rw [CompressibleEuler.isRoot_charpoly_eulerFluxJacMatrix_iff hγ 1 hv]
      fin_cases i
      · exact Or.inl (CompressibleEuler.eulerFluxJacEigvals_zero γ 1 U)
      · exact Or.inr (Or.inl (CompressibleEuler.eulerFluxJacEigvals_momentum γ 1 0 U))
      · exact Or.inr (Or.inl (CompressibleEuler.eulerFluxJacEigvals_momentum γ 1 1 U))
      · exact Or.inr (Or.inr (CompressibleEuler.eulerFluxJacEigvals_last γ 1 U))
    exact (CompressibleEuler.abs_eigenvalue_le_eulerFluxJac hγ 1 hv hroot).2.1.trans hlam1

/-- Scalar non-decreasing monotonicity (`Monotone`) of each D2Q5 Maxwellian `ℝ → ℝ` under
Proposition 1's global derivative bound. -/
theorem monotone_d2q5Maxwellian_scalar {f g f' g' : ℝ → ℝ}
    (hf : ∀ x : ℝ, HasDerivAt f (f' x) x) (hg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    {α a ρmax : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : 0 < a)
    (hf' : ∀ x : ℝ, |f' x| ≤ ρmax) (hg' : ∀ x : ℝ, |g' x| ≤ ρmax)
    (hsub : 2 * ρmax / (1 - α) ≤ a) (k : Fin 5) :
    Monotone (d2q5Maxwellian f g α a k) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have ha2 : 0 < 2 * a := by positivity
  have hbound : 2 * ρmax ≤ (1 - α) * a := by linarith [(div_le_iff₀ h1α).mp hsub]
  have hdiv : ρmax / (2 * a) ≤ (1 - α) / 4 := (div_le_iff₀ ha2).mpr (by linarith)
  fin_cases k
  · change Monotone (d2q5Maxwellian f g α a 0)
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ d2q5Maxwellian f g α a 0 y)
        ((1 - α) / 4 + (2 * a)⁻¹ * f' x) x := fun x ↦ by
      simpa only [mul_one] using
        (((hasDerivAt_id x).const_mul ((1 - α) / 4)).add
          ((hf x).const_mul (2 * a)⁻¹)).congr_of_eventuallyEq
            (f₁ := fun y ↦ d2q5Maxwellian f g α a 0 y)
            (Filter.Eventually.of_forall fun y ↦ by simp [d2q5Maxwellian_zero])
    refine monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
    rw [(hd x).deriv]
    have hle : |f' x| / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (hf' x) ha2.le).trans hdiv
    have habs : (-f' x) / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (neg_le_abs (f' x)) ha2.le).trans hle
    linarith [show (2 * a)⁻¹ * f' x = -((-f' x) / (2 * a)) by ring]
  · change Monotone (d2q5Maxwellian f g α a 1)
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ d2q5Maxwellian f g α a 1 y)
        ((1 - α) / 4 - (2 * a)⁻¹ * f' x) x := fun x ↦ by
      simpa only [mul_one] using
        (((hasDerivAt_id x).const_mul ((1 - α) / 4)).sub
          ((hf x).const_mul (2 * a)⁻¹)).congr_of_eventuallyEq
            (f₁ := fun y ↦ d2q5Maxwellian f g α a 1 y)
            (Filter.Eventually.of_forall fun y ↦ by simp [d2q5Maxwellian_one])
    refine monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
    rw [(hd x).deriv]
    have hle : |f' x| / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (hf' x) ha2.le).trans hdiv
    have habs : f' x / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (le_abs_self (f' x)) ha2.le).trans hle
    linarith [show (2 * a)⁻¹ * f' x = f' x / (2 * a) by ring]
  · change Monotone (d2q5Maxwellian f g α a 2)
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ d2q5Maxwellian f g α a 2 y)
        ((1 - α) / 4 + (2 * a)⁻¹ * g' x) x := fun x ↦ by
      simpa only [mul_one] using
        (((hasDerivAt_id x).const_mul ((1 - α) / 4)).add
          ((hg x).const_mul (2 * a)⁻¹)).congr_of_eventuallyEq
            (f₁ := fun y ↦ d2q5Maxwellian f g α a 2 y)
            (Filter.Eventually.of_forall fun y ↦ by simp [d2q5Maxwellian_two])
    refine monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
    rw [(hd x).deriv]
    have hle : |g' x| / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (hg' x) ha2.le).trans hdiv
    have habs : (-g' x) / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (neg_le_abs (g' x)) ha2.le).trans hle
    linarith [show (2 * a)⁻¹ * g' x = -((-g' x) / (2 * a)) by ring]
  · change Monotone (d2q5Maxwellian f g α a 3)
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ d2q5Maxwellian f g α a 3 y)
        ((1 - α) / 4 - (2 * a)⁻¹ * g' x) x := fun x ↦ by
      simpa only [mul_one] using
        (((hasDerivAt_id x).const_mul ((1 - α) / 4)).sub
          ((hg x).const_mul (2 * a)⁻¹)).congr_of_eventuallyEq
            (f₁ := fun y ↦ d2q5Maxwellian f g α a 3 y)
            (Filter.Eventually.of_forall fun y ↦ by simp [d2q5Maxwellian_three])
    refine monotone_of_deriv_nonneg (fun x ↦ (hd x).differentiableAt) fun x ↦ ?_
    rw [(hd x).deriv]
    have hle : |g' x| / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (hg' x) ha2.le).trans hdiv
    have habs : g' x / (2 * a) ≤ (1 - α) / 4 :=
      (div_le_div_of_nonneg_right (le_abs_self (g' x)) ha2.le).trans hle
    linarith [show (2 * a)⁻¹ * g' x = g' x / (2 * a) by ring]
  · change Monotone (d2q5Maxwellian f g α a 4)
    intro x y hxy
    simp only [d2q5Maxwellian_four, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hxy hα0

/-- **Sharpness witness for Bouchut's criterion**: for linear scalar transport `f(u) = u`,
`g(u) = 0` at `α = 1 / 2` and `a = 2 < 2 / (1 - α) = 4`, `d2q5Maxwellian f g α a 1` has
eigenvalue `-1 / 8 < 0` and fails `HasBouchutMonotonicity`. -/
theorem not_hasBouchutMonotonicity_d2q5_subcharacteristic :
    ¬ HasBouchutMonotonicity
      (d2q5Maxwellian (fun u : Fin 1 → ℝ ↦ u) (fun _ : Fin 1 → ℝ ↦ 0) (1 / 2) 2) 0 := by
  intro h
  obtain ⟨DM, P, d, hDM, hP, hdiag, hnonneg⟩ := h 1
  have hM1 : HasFDerivAt (d2q5Maxwellian (fun u : Fin 1 → ℝ ↦ u) (fun _ ↦ 0) (1 / 2) 2 1)
      ((-(1 / 8 : ℝ)) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) 0 := by
    have heq : d2q5Maxwellian (fun u : Fin 1 → ℝ ↦ u) (fun _ ↦ 0) (1 / 2) 2 1 =
        fun x : Fin 1 → ℝ ↦ (-(1 / 8 : ℝ)) • x := by
      ext x i
      simp only [d2q5Maxwellian_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact (hasFDerivAt_id 0).const_smul (-(1 / 8 : ℝ))
  have huniq := hDM.unique hM1
  have hmat : LinearMap.toMatrix' DM.toLinearMap =
      (-(1 / 8 : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [huniq]
    simp [map_smul, LinearMap.toMatrix'_id]
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.nonsing_inv_mul _ hP] at hdiag
  have h00 := congrFun (congrFun hdiag 0) 0
  simp at h00
  linarith [hnonneg 0]

end BouchutD2Q5

/-! ### 3. First-Order Implicit/Explicit Scheme and Relaxation Limit -/

section FirstOrderScheme

/-- First-order explicit variable change (`\label{eq:variable_change_O1}`):
$\overline{u}_{k,i,j}^{\varepsilon} = u_{k,i,j}^{\varepsilon} - \frac{\Delta t}{\varepsilon}
(M_k(u_{i,j}^{\varepsilon}) - u_{k,i,j}^{\varepsilon})$. -/
def d2q5FirstOrderVarChange {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Fin 5 → E → E) (dt eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) : E :=
  uDist k (i, j) - (dt / eps) • (M k (∑ l : Fin 5, uDist l (i, j)) - uDist k (i, j))

theorem d2q5FirstOrderVarChange_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : Fin 5 → E → E) (dt eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5FirstOrderVarChange M dt eps uDist k i j =
      uDist k (i, j) - (dt / eps) • (M k (∑ l : Fin 5, uDist l (i, j)) - uDist k (i, j)) := rfl

/-- Zeroth-moment preservation under `d2q5FirstOrderVarChange`:
$\sum_k \overline{u}_{k,i,j}^{\varepsilon} = \sum_k u_{k,i,j}^{\varepsilon}$ whenever
$\sum_k M_k(u) = u$. -/
theorem sum_d2q5FirstOrderVarChange {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Fin 5 → E → E} (hM : ∀ u : E, ∑ k : Fin 5, M k u = u) (dt eps : ℝ)
    (uDist : Fin 5 → ℤ × ℤ → E) (i j : ℤ) :
    ∑ k : Fin 5, d2q5FirstOrderVarChange M dt eps uDist k i j = ∑ k : Fin 5, uDist k (i, j) := by
  simp_rw [d2q5FirstOrderVarChange_def]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib,
    hM (∑ l : Fin 5, uDist l (i, j)), sub_self, smul_zero, sub_zero]

/-- Explicit/implicit equivalence (`\label{eq:order1_implicit}` ↔ `\label{eq:order1_explicit}`):
for `0 < eps`, `0 ≤ dt`, and consistent zeroth moment `∑ k, M k u = u`, the implicit Euler
relaxation step along exact characteristics holds iff the explicit `d2q5FirstOrderVarChange` update
holds. -/
theorem d2q5FirstOrder_implicit_iff_explicit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : Fin 5 → E → E} (hM : ∀ u : E, ∑ k : Fin 5, M k u = u) {dt eps : ℝ}
    (heps : 0 < eps) (hdt : 0 ≤ dt) (uDist uDistNext : Fin 5 → ℤ × ℤ → E) :
    (∀ (k : Fin 5) (i j : ℤ),
      uDistNext k (i + d2q5ShiftX k, j + d2q5ShiftY k) - uDist k (i, j) =
        (dt / eps) • (M k (∑ l : Fin 5, uDistNext l (i + d2q5ShiftX k, j + d2q5ShiftY k)) -
          uDistNext k (i + d2q5ShiftX k, j + d2q5ShiftY k))) ↔
    (∀ (k : Fin 5) (i j : ℤ),
      d2q5FirstOrderVarChange M dt eps uDistNext k (i + d2q5ShiftX k) (j + d2q5ShiftY k) =
        d2q5FirstOrderVarChange M dt eps uDist k i j +
          (dt / (eps + dt)) •
            (M k (∑ l : Fin 5, d2q5FirstOrderVarChange M dt eps uDist l i j) -
              d2q5FirstOrderVarChange M dt eps uDist k i j)) := by
  have heps_ne : eps ≠ 0 := heps.ne'
  have hsum_pos : 0 < eps + dt := by linarith
  have hsum_ne : eps + dt ≠ 0 := hsum_pos.ne'
  have hinverse : ∀ (k : Fin 5) (u0 uk : E),
      let ub := uk - (dt / eps) • (M k u0 - uk)
      (1 : ℝ) • uk - (ub + (dt / (eps + dt)) • (M k u0 - ub)) = 0 := by
    intro k u0 uk
    dsimp only
    have hc1 : 1 - (1 + dt / eps) * (1 - dt / (eps + dt)) = 0 := by
      field_simp [heps_ne, hsum_ne]; ring
    have hc2 : dt / eps * (1 - dt / (eps + dt)) - dt / (eps + dt) = 0 := by
      field_simp [heps_ne, hsum_ne]; ring
    calc
      (1 : ℝ) • uk - (uk - (dt / eps) • (M k u0 - uk) +
          (dt / (eps + dt)) • (M k u0 - (uk - (dt / eps) • (M k u0 - uk))))
          = (1 - (1 + dt / eps) * (1 - dt / (eps + dt))) • uk +
              (dt / eps * (1 - dt / (eps + dt)) - dt / (eps + dt)) • M k u0 := by module
      _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]
  simp_rw [sum_d2q5FirstOrderVarChange hM dt eps uDist]
  constructor
  · intro h k i j
    have h0 := h k i j
    have hvar : d2q5FirstOrderVarChange M dt eps uDistNext k (i + d2q5ShiftX k) (j + d2q5ShiftY k) =
        uDist k (i, j) := by
      rw [d2q5FirstOrderVarChange_def, sub_eq_iff_eq_add', ← h0]
      module
    rw [hvar]
    have hid := hinverse k (∑ l : Fin 5, uDist l (i, j)) (uDist k (i, j))
    dsimp only at hid
    rw [one_smul] at hid
    rw [d2q5FirstOrderVarChange_def]
    exact sub_eq_zero.mp hid
  · intro h k i j
    have h0 := h k i j
    have hid := hinverse k (∑ l : Fin 5, uDist l (i, j)) (uDist k (i, j))
    dsimp only at hid
    rw [one_smul, sub_eq_zero] at hid
    change _ = d2q5FirstOrderVarChange M dt eps uDist k i j +
      (dt / (eps + dt)) • (M k (∑ l : Fin 5, uDist l (i, j)) -
        d2q5FirstOrderVarChange M dt eps uDist k i j) at hid
    rw [← h0, d2q5FirstOrderVarChange_def] at hid
    rw [hid]
    module

/-- Vanishing-relaxation limit (`\varepsilon \to 0^+`) of the first-order explicit collision
step yields `M_k(u)`. -/
theorem tendsto_d2q5FirstOrderVarUpdate_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ub Mk : E) {dt : ℝ} (hdt : 0 < dt) :
    Filter.Tendsto (fun eps : ℝ ↦ ub + (dt / (eps + dt)) • (Mk - ub))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Mk) := by
  have hfrac : Filter.Tendsto (fun eps : ℝ ↦ dt / (eps + dt))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have hcont : ContinuousAt (fun eps : ℝ ↦ dt / (eps + dt)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by simpa using hdt.ne')
    simpa [div_self hdt.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun eps : ℝ ↦ ub + (dt / (eps + dt)) • (Mk - ub))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (ub + (1 : ℝ) • (Mk - ub))) :=
    tendsto_const_nhds.add (hfrac.smul tendsto_const_nhds)
  simpa [one_smul, add_sub_cancel] using hlim

/-- First-order D2Q5 kinetic distribution update (`\label{eq:1st-order_kinetic}`,
`\label{ex:D2Q5_O1}`): $u_{k, i, j}^{n+1} = M_k(u_{i - \alpha_k, j - \beta_k}^n)$. -/
def d2q5FirstOrderStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) : E :=
  d2q5Maxwellian f g α a k (u (i - d2q5ShiftX k, j - d2q5ShiftY k))

theorem d2q5FirstOrderStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (k : Fin 5) (i j : ℤ) :
    d2q5FirstOrderStep f g α a u k i j =
      d2q5Maxwellian f g α a k (u (i - d2q5ShiftX k, j - d2q5ShiftY k)) := rfl

@[simp, grind =]
theorem d2q5FirstOrderStep_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderStep f g α a u 0 i j = d2q5Maxwellian f g α a 0 (u (i - 1, j)) := by
  simp [d2q5FirstOrderStep_def]

@[simp, grind =]
theorem d2q5FirstOrderStep_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderStep f g α a u 1 i j = d2q5Maxwellian f g α a 1 (u (i + 1, j)) := by
  simp [d2q5FirstOrderStep_def, sub_neg_eq_add]

@[simp, grind =]
theorem d2q5FirstOrderStep_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderStep f g α a u 2 i j = d2q5Maxwellian f g α a 2 (u (i, j - 1)) := by
  simp [d2q5FirstOrderStep_def]

@[simp, grind =]
theorem d2q5FirstOrderStep_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderStep f g α a u 3 i j = d2q5Maxwellian f g α a 3 (u (i, j + 1)) := by
  simp [d2q5FirstOrderStep_def, sub_neg_eq_add]

@[simp, grind =]
theorem d2q5FirstOrderStep_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderStep f g α a u 4 i j = d2q5Maxwellian f g α a 4 (u (i, j)) := by
  simp [d2q5FirstOrderStep_def]

/-- First-order D2Q5 macroscopic conserved-variable update
$u_{i,j}^{n+1} = \sum_{k=1}^5 M_k(u_{i - \alpha_k, j - \beta_k}^n)$. -/
def d2q5FirstOrderMacroStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) : E :=
  ∑ k : Fin 5, d2q5FirstOrderStep f g α a u k i j

theorem d2q5FirstOrderMacroStep_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderMacroStep f g α a u i j =
      ∑ k : Fin 5, d2q5FirstOrderStep f g α a u k i j := rfl

theorem d2q5FirstOrderMacroStep_eq_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderMacroStep f g α a u i j =
      d2q5Maxwellian f g α a 0 (u (i - 1, j)) + d2q5Maxwellian f g α a 1 (u (i + 1, j)) +
        d2q5Maxwellian f g α a 2 (u (i, j - 1)) + d2q5Maxwellian f g α a 3 (u (i, j + 1)) +
        d2q5Maxwellian f g α a 4 (u (i, j)) := by
  rw [d2q5FirstOrderMacroStep_def, Fin.sum_univ_five]
  simp only [d2q5FirstOrderStep_zero, d2q5FirstOrderStep_one, d2q5FirstOrderStep_two,
    d2q5FirstOrderStep_three, d2q5FirstOrderStep_four]

/-- Constant discrete states are preserved by `d2q5FirstOrderMacroStep`. -/
@[simp]
theorem d2q5FirstOrderMacroStep_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α a : ℝ) (c : E) (i j : ℤ) :
    d2q5FirstOrderMacroStep f g α a (fun _ ↦ c) i j = c := by
  rw [d2q5FirstOrderMacroStep_def]
  simp_rw [d2q5FirstOrderStep_def]
  exact d2q5Maxwellian_sum f g α a c

end FirstOrderScheme

/-! ### 4. Scalar Monotonicity, Convex Preservation, and Finite-Volume Form (Props 2–4) -/

section Prop2Prop3Prop4

/-- **Proposition 2 (Scalar monotonicity)**: if every D2Q5 Maxwellian `ℝ → ℝ` is monotone
nondecreasing, then `d2q5FirstOrderMacroStep` is monotone with respect to all five stencil
inputs. -/
theorem d2q5FirstOrderMacroStep_mono {f g : ℝ → ℝ} {α a : ℝ}
    (hM : ∀ k : Fin 5, Monotone (d2q5Maxwellian f g α a k))
    {u v : ℤ × ℤ → ℝ} {i j : ℤ}
    (h1 : u (i - 1, j) ≤ v (i - 1, j)) (h2 : u (i + 1, j) ≤ v (i + 1, j))
    (h3 : u (i, j - 1) ≤ v (i, j - 1)) (h4 : u (i, j + 1) ≤ v (i, j + 1))
    (h5 : u (i, j) ≤ v (i, j)) :
    d2q5FirstOrderMacroStep f g α a u i j ≤ d2q5FirstOrderMacroStep f g α a v i j := by
  rw [d2q5FirstOrderMacroStep_eq_sum, d2q5FirstOrderMacroStep_eq_sum]
  exact add_le_add (add_le_add (add_le_add (add_le_add (hM 0 h1) (hM 1 h2)) (hM 2 h3)) (hM 3 h4))
    (hM 4 h5)

/-- Intermediate 1D Riemann/Rusanov interface state (`\label{eq:D2Q5_convexproof_3}`):
$u^*_{LR} = \frac{1}{2}(u_L + u_R) - \frac{1}{2 c}(f(u_R) - f(u_L))$. -/
def d2q5IntermState {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (c : ℝ) (uL uR : E) : E :=
  (1 / 2 : ℝ) • (uL + uR) - (1 / (2 * c)) • (f uR - f uL)

theorem d2q5IntermState_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (c : ℝ) (uL uR : E) :
    d2q5IntermState f c uL uR = (1 / 2 : ℝ) • (uL + uR) - (1 / (2 * c)) • (f uR - f uL) := rfl

@[simp, grind =]
theorem d2q5IntermState_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (c : ℝ) (u : E) :
    d2q5IntermState f c u u = u := by
  rw [d2q5IntermState_def, sub_self, smul_zero, sub_zero, ← two_smul ℝ u, smul_smul]
  norm_num

/-- Exact bridge between `d2q5IntermState` for `CompressibleEuler.eulerFlux` and the shared
`CompressibleEuler.eulerRusanovState`. -/
@[simp, grind =]
theorem d2q5IntermState_eulerFlux_eq_eulerRusanovState {d : ℕ} (γ c : ℝ) (j : Fin d)
    (UL UR : ℝ × EuclideanSpace ℝ (Fin d) × ℝ) :
    d2q5IntermState (CompressibleEuler.eulerFlux γ j) c UL UR =
      CompressibleEuler.eulerRusanovState γ c j UL UR :=
  rfl

/-- Exact algebraic convex decomposition via four interface intermediate states
(`\label{eq:D2Q5_convexproof_2}`): for any `a ≠ 0` and `α ≠ 1`,
$u_{i,j}^{n+1} = (2\alpha - 1) u_{i,j} + \frac{1-\alpha}{2} (u^*_{i+1/2,j} + u^*_{i-1/2,j} +
u^*_{i,j+1/2} + u^*_{i,j-1/2})$ with $c = a(1-\alpha)/2$. -/
theorem d2q5FirstOrderMacroStep_eq_interm_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) {α a : ℝ} (hα1 : α ≠ 1) (ha : a ≠ 0) (u : ℤ × ℤ → E) (i j : ℤ) :
    let c := a * (1 - α) / 2
    d2q5FirstOrderMacroStep f g α a u i j =
      (2 * α - 1) • u (i, j) + ((1 - α) / 2 : ℝ) •
        (d2q5IntermState f c (u (i, j)) (u (i + 1, j)) +
          d2q5IntermState f c (u (i - 1, j)) (u (i, j)) +
          d2q5IntermState g c (u (i, j)) (u (i, j + 1)) +
          d2q5IntermState g c (u (i, j - 1)) (u (i, j))) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hflux : ((1 - α) / 2 : ℝ) * (1 / (2 * (a * (1 - α) / 2))) = (2 * a)⁻¹ := by
    field_simp [h1α, ha]
  rw [d2q5FirstOrderMacroStep_eq_sum]
  simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
    d2q5Maxwellian_four, d2q5IntermState_def, smul_add, smul_sub, smul_smul, hflux]
  module

/-- Exact single-state wave-shifted decomposition (`\label{eq:D2Q5_convexproof_1}`): for `a ≠ 0`
and `α ≠ 1` with `c = a (1 - α) / 2`,
$u_{i,j}^{n+1} = \alpha u_{i,j} + \frac{1-\alpha}{4} [(u_{i-1,j} + c^{-1} f(u_{i-1,j})) +
(u_{i+1,j} - c^{-1} f(u_{i+1,j})) + (u_{i,j-1} + c^{-1} g(u_{i,j-1})) +
(u_{i,j+1} - c^{-1} g(u_{i,j+1}))]$. -/
theorem d2q5FirstOrderMacroStep_eq_wave_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) {α a : ℝ} (hα1 : α ≠ 1) (ha : a ≠ 0) (u : ℤ × ℤ → E) (i j : ℤ) :
    let c := a * (1 - α) / 2
    d2q5FirstOrderMacroStep f g α a u i j =
      α • u (i, j) + ((1 - α) / 4 : ℝ) •
        ((u (i - 1, j) + c⁻¹ • f (u (i - 1, j))) +
          (u (i + 1, j) - c⁻¹ • f (u (i + 1, j))) +
          (u (i, j - 1) + c⁻¹ • g (u (i, j - 1))) +
          (u (i, j + 1) - c⁻¹ • g (u (i, j + 1)))) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hwave : ((1 - α) / 4 : ℝ) * (a * (1 - α) / 2)⁻¹ = (2 * a)⁻¹ := by
    field_simp [h1α, ha]
    norm_num
  rw [d2q5FirstOrderMacroStep_eq_sum]
  simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
    d2q5Maxwellian_four, smul_add, smul_sub, smul_smul, hwave]
  module

/-- Relaxation interpolation identity for `d2q5IntermState` when `a = 2 * β * lam / (1 - α)` with
`β ≠ 0`: $u^* = \beta^{-1} \overline{u}_{\lambda} + \frac{\beta - 1}{2\beta}(u_L + u_R)$. -/
theorem d2q5IntermState_eq_relaxed_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) {β lam : ℝ} (hβ : β ≠ 0) (hlam : lam ≠ 0) (uL uR : E) :
    d2q5IntermState f (β * lam) uL uR =
      β⁻¹ • d2q5IntermState f lam uL uR + ((β - 1) / (2 * β) : ℝ) • (uL + uR) := by
  have h1 : β⁻¹ * (1 / 2 : ℝ) + (β - 1) / (2 * β) = 1 / 2 := by
    field_simp [hβ]; ring
  have h2 : β⁻¹ * (1 / (2 * lam)) = 1 / (2 * (β * lam)) := by
    field_simp [hβ, hlam]
  simp only [d2q5IntermState_def, smul_add, smul_sub, smul_smul]
  conv_lhs => rw [← h1, ← h2]
  module

/-- Auxiliary 4-point convex combination lemma. -/
private lemma four_avg_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {x1 x2 x3 x4 : E}
    (h1 : x1 ∈ S) (h2 : x2 ∈ S) (h3 : x3 ∈ S) (h4 : x4 ∈ S) :
    (1 / 4 : ℝ) • (x1 + x2 + x3 + x4) ∈ S := by
  have h12 : (1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2 ∈ S :=
    hS h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have h34 : (1 / 2 : ℝ) • x3 + (1 / 2 : ℝ) • x4 ∈ S :=
    hS h3 h4 (by norm_num) (by norm_num) (by norm_num)
  have h1234 : (1 / 2 : ℝ) • ((1 / 2 : ℝ) • x1 + (1 / 2 : ℝ) • x2) +
      (1 / 2 : ℝ) • ((1 / 2 : ℝ) • x3 + (1 / 2 : ℝ) • x4) ∈ S :=
    hS h12 h34 (by norm_num) (by norm_num) (by norm_num)
  convert h1234 using 1
  module

/-- **General convex-set preservation** via intermediate Riemann states (`1 / 2 ≤ α < 1`):
whenever `u (i, j) ∈ S` and all four interface intermediate states lie in convex `S`, so does
`d2q5FirstOrderMacroStep f g α a u i j`. -/
theorem d2q5FirstOrderMacroStep_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (f g : E → E) {α a : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (ha : a ≠ 0) {u : ℤ × ℤ → E} {i j : ℤ}
    (hc : u (i, j) ∈ S)
    (hxR : d2q5IntermState f (a * (1 - α) / 2) (u (i, j)) (u (i + 1, j)) ∈ S)
    (hxL : d2q5IntermState f (a * (1 - α) / 2) (u (i - 1, j)) (u (i, j)) ∈ S)
    (hyU : d2q5IntermState g (a * (1 - α) / 2) (u (i, j)) (u (i, j + 1)) ∈ S)
    (hyD : d2q5IntermState g (a * (1 - α) / 2) (u (i, j - 1)) (u (i, j)) ∈ S) :
    d2q5FirstOrderMacroStep f g α a u i j ∈ S := by
  rw [d2q5FirstOrderMacroStep_eq_interm_convex f g hαhi.ne ha u i j]
  have havg : (1 / 4 : ℝ) •
      (d2q5IntermState f (a * (1 - α) / 2) (u (i, j)) (u (i + 1, j)) +
        d2q5IntermState f (a * (1 - α) / 2) (u (i - 1, j)) (u (i, j)) +
        d2q5IntermState g (a * (1 - α) / 2) (u (i, j)) (u (i, j + 1)) +
        d2q5IntermState g (a * (1 - α) / 2) (u (i, j - 1)) (u (i, j))) ∈ S :=
    four_avg_mem_convex hS hxR hxL hyU hyD
  have hcomb := hS hc havg (by linarith : 0 ≤ 2 * α - 1) (by linarith : 0 ≤ 2 * (1 - α))
    (by ring)
  convert hcomb using 1
  module

/-- **Proposition 3 (`\label{prop:convex_preservation_O1}`)** for 2D compressible Euler:
when `γ > 1`, `1 / 2 ≤ α < 1`, `1 ≤ β`, `a = 2 * β * lam / (1 - α)` satisfies Bouchut's criterion
with `lam` bounding the five stencil wave speeds `|v_d| + c`, and all five stencil states belong to
`eulerAdmissibleSet 2`, both the four interface intermediate states and the updated state
`d2q5FirstOrderMacroStep` belong to `eulerAdmissibleSet 2`. -/
theorem d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet {γ α β lam : ℝ}
    (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β)
    {u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : u (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : u (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : u (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : u (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : u (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwCx : |CompressibleEuler.velocityOfCons (u (i, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j)))) ≤ lam)
    (hwCy : |CompressibleEuler.velocityOfCons (u (i, j)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j)))) ≤ lam)
    (hwLx : |CompressibleEuler.velocityOfCons (u (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (u (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (u (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (u (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j + 1)))) ≤ lam) :
    let a := 2 * β * lam / (1 - α)
    let c := a * (1 - α) / 2
    d2q5IntermState (CompressibleEuler.eulerFlux γ 0) c (u (i, j)) (u (i + 1, j)) ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5IntermState (CompressibleEuler.eulerFlux γ 0) c (u (i - 1, j)) (u (i, j)) ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5IntermState (CompressibleEuler.eulerFlux γ 1) c (u (i, j)) (u (i, j + 1)) ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5IntermState (CompressibleEuler.eulerFlux γ 1) c (u (i, j - 1)) (u (i, j)) ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
        α a u i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  have hc_pos : 0 < Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j)).1
      (CompressibleEuler.eulerPressureOfCons γ (u (i, j)))) := by
    rw [Real.sqrt_pos, CompressibleEuler.polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (CompressibleEuler.eulerPressureOfCons_pos hγ hC)) hC.1
  have hlam_pos : 0 < lam := by
    linarith [abs_nonneg (CompressibleEuler.velocityOfCons (u (i, j)) 0)]
  have h1α : 0 < 1 - α := sub_pos.mpr hαhi
  have hβ_pos : 0 < β := by linarith
  have ha_ne : 2 * β * lam / (1 - α) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hβ_pos.ne') hlam_pos.ne') h1α.ne'
  have hc_eq : (2 * β * lam / (1 - α)) * (1 - α) / 2 = β * lam := by
    field_simp [h1α.ne']
  have hr : ∀ {jdir : Fin 2} {UL UR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ},
      UL ∈ CompressibleEuler.eulerAdmissibleSet 2 →
      UR ∈ CompressibleEuler.eulerAdmissibleSet 2 →
      |CompressibleEuler.velocityOfCons UL jdir| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ UL.1
          (CompressibleEuler.eulerPressureOfCons γ UL)) ≤ lam →
      |CompressibleEuler.velocityOfCons UR jdir| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ UR.1
          (CompressibleEuler.eulerPressureOfCons γ UR)) ≤ lam →
      d2q5IntermState (CompressibleEuler.eulerFlux γ jdir) (β * lam) UL UR ∈
        CompressibleEuler.eulerAdmissibleSet 2 := by
    intro jdir UL UR hUL hUR hwL hwR
    have h1 : |CompressibleEuler.velocityOfCons UL jdir| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ UL.1
          (CompressibleEuler.eulerPressureOfCons γ UL)) ≤ β * lam :=
      hwL.trans (le_mul_of_one_le_left hlam_pos.le hβ)
    have h2 : |CompressibleEuler.velocityOfCons UR jdir| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ UR.1
          (CompressibleEuler.eulerPressureOfCons γ UR)) ≤ β * lam :=
      hwR.trans (le_mul_of_one_le_left hlam_pos.le hβ)
    rw [d2q5IntermState_eulerFlux_eq_eulerRusanovState]
    exact CompressibleEuler.eulerRusanovState_mem_eulerAdmissibleSet hγ hUL hUR h1 h2
  have hxR := hr (jdir := 0) hC hR hwCx hwRx
  have hxL := hr (jdir := 0) hL hC hwLx hwCx
  have hyU := hr (jdir := 1) hC hU hwCy hwUy
  have hyD := hr (jdir := 1) hD hC hwDy hwCy
  rw [← hc_eq] at hxR hxL hyU hyD
  refine ⟨hxR, hxL, hyU, hyD, ?_⟩
  exact d2q5FirstOrderMacroStep_mem_convex (CompressibleEuler.convex_eulerAdmissibleSet 2)
    (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
    hαlo hαhi ha_ne hC hxR hxL hyU hyD

/-- **Generalized Proposition 3 for the unblended first-order scheme**:
via the single-state wave-shifted decomposition `d2q5FirstOrderMacroStep_eq_wave_convex`, the
first-order scheme preserves `CompressibleEuler.eulerAdmissibleSet 2` for ALL `0 ≤ α < 1` under
Bouchut's criterion `a = 2 * β * lam / (1 - α)` (`1 ≤ β`), with CFL `(1 - α) / (2 * β) ≤ 1 / 2`. -/
theorem d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet_general {γ α β lam : ℝ}
    (hγ : 1 < γ) (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ : 1 ≤ β)
    {u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : u (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : u (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : u (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : u (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : u (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwLx : |CompressibleEuler.velocityOfCons (u (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (u (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (u (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (u (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (u (i, j + 1)))) ≤ lam) :
    let a := 2 * β * lam / (1 - α)
    d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α a u i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  intro a
  have hc_pos : 0 < Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (u (i - 1, j)).1
      (CompressibleEuler.eulerPressureOfCons γ (u (i - 1, j)))) := by
    rw [Real.sqrt_pos, CompressibleEuler.polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (CompressibleEuler.eulerPressureOfCons_pos hγ hL)) hL.1
  have hlam_pos : 0 < lam := by
    linarith [abs_nonneg (CompressibleEuler.velocityOfCons (u (i - 1, j)) 0)]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hβ_pos : 0 < β := by linarith
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hβ_pos.ne') hlam_pos.ne') h1α.ne'
  have hc_eq : a * (1 - α) / 2 = β * lam := by
    dsimp only [a]; field_simp [h1α.ne']
  rw [d2q5FirstOrderMacroStep_eq_wave_convex _ _ hα1.ne ha_ne u i j, hc_eq]
  have h1 : u (i - 1, j) + (β * lam)⁻¹ • CompressibleEuler.eulerFlux γ 0 (u (i - 1, j)) ∈
      CompressibleEuler.eulerAdmissibleSet 2 :=
    CompressibleEuler.add_inv_smul_eulerFlux_mem_eulerAdmissibleSet hγ hL
      (hwLx.trans (le_mul_of_one_le_left hlam_pos.le hβ))
  have h2 : u (i + 1, j) - (β * lam)⁻¹ • CompressibleEuler.eulerFlux γ 0 (u (i + 1, j)) ∈
      CompressibleEuler.eulerAdmissibleSet 2 :=
    CompressibleEuler.sub_inv_smul_eulerFlux_mem_eulerAdmissibleSet hγ hR
      (hwRx.trans (le_mul_of_one_le_left hlam_pos.le hβ))
  have h3 : u (i, j - 1) + (β * lam)⁻¹ • CompressibleEuler.eulerFlux γ 1 (u (i, j - 1)) ∈
      CompressibleEuler.eulerAdmissibleSet 2 :=
    CompressibleEuler.add_inv_smul_eulerFlux_mem_eulerAdmissibleSet hγ hD
      (hwDy.trans (le_mul_of_one_le_left hlam_pos.le hβ))
  have h4 : u (i, j + 1) - (β * lam)⁻¹ • CompressibleEuler.eulerFlux γ 1 (u (i, j + 1)) ∈
      CompressibleEuler.eulerAdmissibleSet 2 :=
    CompressibleEuler.sub_inv_smul_eulerFlux_mem_eulerAdmissibleSet hγ hU
      (hwUy.trans (le_mul_of_one_le_left hlam_pos.le hβ))
  have havg := four_avg_mem_convex (CompressibleEuler.convex_eulerAdmissibleSet 2) h1 h2 h3 h4
  have hcomb := CompressibleEuler.convex_eulerAdmissibleSet 2 hC havg
    hα0 h1α.le (by ring)
  convert hcomb using 1
  module

/-- Maximal CFL condition derived in Proposition 3: under `a * dt = dx`,
`a = 2 * β * lam / (1 - α)`, `1 / 2 ≤ α < 1`, and `1 ≤ β`, we obtain
`lam * dt / dx = (1 - α) / (2 * β) ≤ 1 / 4`. -/
theorem d2q5FirstOrderMacroStep_cfl_le_quarter {α β lam dt dx : ℝ}
    (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β) (hdx : 0 < dx) (hlam : 0 < lam)
    (hstream : (2 * β * lam / (1 - α)) * dt = dx) :
    lam * dt / dx = (1 - α) / (2 * β) ∧ lam * dt / dx ≤ 1 / 4 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hαhi
  have hβ_pos : 0 < β := by linarith
  have hdt : dt ≠ 0 := fun h ↦ hdx.ne' (by simpa [h] using hstream.symm)
  have hcfl : lam * dt / dx = (1 - α) / (2 * β) := by
    rw [← hstream]
    field_simp [h1α.ne', hβ_pos.ne', hlam.ne', hdt]
  refine ⟨hcfl, hcfl.le.trans ?_⟩
  have hnum : (1 - α) / (2 * β) ≤ (1 / 2 : ℝ) / (2 * β) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hden : (1 / 2 : ℝ) / (2 * β) ≤ (1 / 2 : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  linarith

private def supersonicStencil (p : ℤ × ℤ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  if p = (0, 0) then (1, 0, 1)
  else if p = (-1, 0) then (1, WithLp.toLp 2 ![-2, 0], 29 / 10)
  else if p = (1, 0) then (1, WithLp.toLp 2 ![2, 0], 29 / 10)
  else if p = (0, -1) then (1, WithLp.toLp 2 ![0, -2], 29 / 10)
  else if p = (0, 1) then (1, WithLp.toLp 2 ![0, 2], 29 / 10)
  else (1, 0, 1)

private lemma supersonicStencil_admissible :
    supersonicStencil (0, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      supersonicStencil (-1, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      supersonicStencil (1, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      supersonicStencil (0, -1) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      supersonicStencil (0, 1) ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  refine ⟨by simp [supersonicStencil, CompressibleEuler.mem_eulerAdmissibleSet_iff], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [supersonicStencil]

/-- **Proposition 3 (Erratum 1 counterexample)**: retaining `u^n ∈ G` (`eulerAdmissibleSet 2`) and
`α = 1 / 2 ∈ [1 / 2, 1)`, but dropping Bouchut's criterion `a ≥ 2 * λ / (1 - α)` (with positive
kinetic speed `a = 2`), the first-order D2Q5 step exits `eulerAdmissibleSet 2` with negative
density `-1 < 0`. -/
theorem d2q5FirstOrder_sub_bouchut_counterexample :
    let γ : ℝ := 5 / 3
    let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
    let uL : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![-2, 0], 29 / 10)
    let uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![2, 0], 29 / 10)
    let uD : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![0, -2], 29 / 10)
    let uU : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![0, 2], 29 / 10)
    let u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦
      if p = (0, 0) then u0
      else if p = (-1, 0) then uL
      else if p = (1, 0) then uR
      else if p = (0, -1) then uD
      else if p = (0, 1) then uU
      else u0
    u (0, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      u (-1, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      u (1, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      u (0, -1) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      u (0, 1) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      (d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 2 u 0 0).1 = -1 ∧
      d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 2 u 0 0 ∉
        CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only
  change supersonicStencil (0, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
    supersonicStencil (-1, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
    supersonicStencil (1, 0) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
    supersonicStencil (0, -1) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
    supersonicStencil (0, 1) ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
    (d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 2 supersonicStencil 0 0).1 = -1 ∧
    d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 2 supersonicStencil 0 0 ∉
      CompressibleEuler.eulerAdmissibleSet 2
  obtain ⟨hu0, huL, huR, huD, huU⟩ := supersonicStencil_admissible
  have hrho : (d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 2 supersonicStencil 0 0).1 = -1 := by
    rw [d2q5FirstOrderMacroStep_eq_sum]
    simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
      d2q5Maxwellian_four, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul,
      CompressibleEuler.eulerFlux_fst, supersonicStencil]
    norm_num
  refine ⟨hu0, huL, huR, huD, huU, hrho, ?_⟩
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, hrho]
  norm_num

/-- **Sharpness of `1 / 2 ≤ α < 1` in `eq:D2Q5_convexproof_2`**: for `α = 0`, the interface-Riemann
combination `(2 * α - 1) u₀ + ((1 - α) / 2) (u₁ + u₂ + u₃ + u₄)` can leave `eulerAdmissibleSet 2`
even when all five states belong to `eulerAdmissibleSet 2`. -/
theorem intermConvex_alpha_lt_half_counterexample :
    let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
    let u1 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1 / 4, 0, 1 / 4)
    u0 ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      u1 ∈ CompressibleEuler.eulerAdmissibleSet 2 ∧
      (((2 * (0 : ℝ) - 1) • u0 + ((1 - (0 : ℝ)) / 2) • (u1 + u1 + u1 + u1)).1 = -1 / 2) ∧
      ((2 * (0 : ℝ) - 1) • u0 + ((1 - (0 : ℝ)) / 2) • (u1 + u1 + u1 + u1)) ∉
        CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only
  refine ⟨by simp [CompressibleEuler.mem_eulerAdmissibleSet_iff],
    by simp [CompressibleEuler.mem_eulerAdmissibleSet_iff], by norm_num, ?_⟩
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
  norm_num

/-- **Active admissible witness for Proposition 3**: on the same supersonic 5-point stencil
with `γ = 5 / 3`, `α = 1 / 2`, `lam = 3`, `β = 1`, and Bouchut speed `a = 2 * β * lam / (1 - α)
= 12`, all four intermediate states and the updated state belong to `eulerAdmissibleSet 2`. -/
theorem d2q5FirstOrder_admissible_witness :
    let γ : ℝ := 5 / 3
    let u0 : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, 0, 1)
    let uL : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![-2, 0], 29 / 10)
    let uR : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![2, 0], 29 / 10)
    let uD : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![0, -2], 29 / 10)
    let uU : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![0, 2], 29 / 10)
    let u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun p ↦
      if p = (0, 0) then u0
      else if p = (-1, 0) then uL
      else if p = (1, 0) then uR
      else if p = (0, -1) then uD
      else if p = (0, 1) then uU
      else u0
    d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux γ 0)
        (CompressibleEuler.eulerFlux γ 1) (1 / 2) 12 u 0 0 ∈
      CompressibleEuler.eulerAdmissibleSet 2 := by
  dsimp only
  change d2q5FirstOrderMacroStep (CompressibleEuler.eulerFlux (5 / 3) 0)
      (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 supersonicStencil 0 0 ∈
    CompressibleEuler.eulerAdmissibleSet 2
  obtain ⟨hu0, huL, huR, huD, huU⟩ := supersonicStencil_admissible
  have hwC : ∀ d : Fin 2, |CompressibleEuler.velocityOfCons (supersonicStencil (0, 0)) d| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3) (supersonicStencil (0, 0)).1
        (CompressibleEuler.eulerPressureOfCons (5 / 3) (supersonicStencil (0, 0)))) ≤ 3 :=
    fun d ↦ by
      have hv : CompressibleEuler.velocityOfCons (supersonicStencil (0, 0)) d = 0 := by
        simp [CompressibleEuler.velocityOfCons_def, supersonicStencil]
      have hp : CompressibleEuler.polytropicSoundSpeedSq (5 / 3) (supersonicStencil (0, 0)).1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) (supersonicStencil (0, 0))) = 10 / 9 := by
        rw [CompressibleEuler.polytropicSoundSpeedSq_def, CompressibleEuler.eulerPressureOfCons_def]
        norm_num [supersonicStencil]
      rw [hv, abs_zero, zero_add, hp]
      calc Real.sqrt (10 / 9) ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 3 := Real.sqrt_sq (by norm_num)
  have hw_side : ∀ (d : Fin 2) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ),
      U.1 = 1 → |U.2.1 d| = 2 → U.2.1 0 ^ 2 + U.2.1 1 ^ 2 = 4 → U.2.2 = 29 / 10 →
      |CompressibleEuler.velocityOfCons U d| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3) U.1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) U)) ≤ 3 := fun d U h1 hv hnorm hE ↦ by
    have hv' : |CompressibleEuler.velocityOfCons U d| = 2 := by
      rw [CompressibleEuler.velocityOfCons_apply, h1, div_one, hv]
    have hp : CompressibleEuler.polytropicSoundSpeedSq (5 / 3) U.1
        (CompressibleEuler.eulerPressureOfCons (5 / 3) U) = 1 := by
      rw [CompressibleEuler.polytropicSoundSpeedSq_def, CompressibleEuler.eulerPressureOfCons_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, h1, hnorm, hE, div_one]
      norm_num
    rw [hv', hp, Real.sqrt_one]
    norm_num
  have hwLx := hw_side 0 (supersonicStencil (-1, 0)) rfl (by simp [supersonicStencil])
    (by simp [supersonicStencil]; norm_num) rfl
  have hwRx := hw_side 0 (supersonicStencil (1, 0)) rfl (by simp [supersonicStencil])
    (by simp [supersonicStencil]; norm_num) rfl
  have hwDy := hw_side 1 (supersonicStencil (0, -1)) rfl (by simp [supersonicStencil])
    (by simp [supersonicStencil]; norm_num) rfl
  have hwUy := hw_side 1 (supersonicStencil (0, 1)) rfl (by simp [supersonicStencil])
    (by simp [supersonicStencil]; norm_num) rfl
  have hmain := (d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet (γ := 5 / 3) (α := 1 / 2)
    (β := 1) (lam := 3) (by norm_num) (le_refl _) (by norm_num) (le_refl _)
    hu0 huL huR huD huU (hwC 0) (hwC 1) hwLx hwRx hwDy hwUy).2.2.2.2
  have ha12 : (2 * (1 : ℝ) * 3 / (1 - 1 / 2)) = 12 := by norm_num
  simpa only [ha12] using hmain


/-- First-order D2Q5 numerical flux (`\label{eq:1st-order_flux}`):
$F^{(1)}_{LR} = \frac{1}{2}(f(u_L) + f(u_R)) - a \frac{1-\alpha}{4} (u_R - u_L)$. -/
def d2q5FirstOrderFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uL uR : E) : E :=
  (1 / 2 : ℝ) • (f uL + f uR) - (a * (1 - α) / 4 : ℝ) • (uR - uL)

theorem d2q5FirstOrderFlux_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uL uR : E) :
    d2q5FirstOrderFlux f α a uL uR =
      (1 / 2 : ℝ) • (f uL + f uR) - (a * (1 - α) / 4 : ℝ) • (uR - uL) := rfl

@[simp, grind =]
theorem d2q5FirstOrderFlux_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (u : E) :
    d2q5FirstOrderFlux f α a u u = f u := by
  rw [d2q5FirstOrderFlux_def, sub_self, smul_zero, sub_zero, ← two_smul ℝ (f u), smul_smul]
  norm_num

/-- Exact bridge between `d2q5FirstOrderFlux` and the shared global Lax–Friedrichs flux
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` with viscosity coefficient `a * (1 - α) / 2`. -/
theorem d2q5FirstOrderFlux_eq_laxFriedrichsFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α a : ℝ) (uL uR : E) :
    d2q5FirstOrderFlux f α a uL uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f (a * (1 - α) / 2) uL uR := by
  rw [d2q5FirstOrderFlux_def, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  module

/-- Under the strict subcharacteristic speed `a = 2 * lam / (1 - α)` (`α ≠ 1`), `d2q5FirstOrderFlux`
reduces exactly to `laxFriedrichsFlux f lam uL uR`. -/
theorem d2q5FirstOrderFlux_strictSubchar_eq_laxFriedrichsFlux {E : Type*} [AddCommGroup E]
    [Module ℝ E] (f : E → E) {α : ℝ} (hα : α ≠ 1) (lam : ℝ) (uL uR : E) :
    d2q5FirstOrderFlux f α (2 * lam / (1 - α)) uL uR =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux f lam uL uR := by
  rw [d2q5FirstOrderFlux_eq_laxFriedrichsFlux]
  congr 1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  field_simp [h1α]

/-- **Proposition 4 (`\label{eq:1st-order_FV}`)**: under exact streaming `dt * a = dx` (`dx ≠ 0`,
`a ≠ 0`), `d2q5FirstOrderMacroStep` equals the conservative 2D finite-volume update with fluxes
`d2q5FirstOrderFlux`. -/
theorem d2q5FirstOrderMacroStep_eq_fv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a = dx)
    (u : ℤ × ℤ → E) (i j : ℤ) :
    d2q5FirstOrderMacroStep f g α a u i j =
      u (i, j) - (dt / dx) •
        ((d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j)) -
            d2q5FirstOrderFlux f α a (u (i - 1, j)) (u (i, j))) +
          (d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1)) -
            d2q5FirstOrderFlux g α a (u (i, j - 1)) (u (i, j)))) := by
  have hdt_dx : dt / dx = a⁻¹ := by
    rw [← hstream, div_mul_cancel_left₀]
    intro h0
    rw [h0, zero_mul] at hstream
    exact hdx hstream.symm
  have ha2 : a⁻¹ * (1 / 2 : ℝ) = (2 * a)⁻¹ := by field_simp [ha]
  have hdiff : a⁻¹ * (a * (1 - α) / 4) = (1 - α) / 4 := by field_simp [ha]
  rw [hdt_dx, d2q5FirstOrderMacroStep_eq_sum]
  simp only [d2q5Maxwellian_zero, d2q5Maxwellian_one, d2q5Maxwellian_two, d2q5Maxwellian_three,
    d2q5Maxwellian_four, d2q5FirstOrderFlux_def, smul_add, smul_sub, smul_smul, ha2, hdiff]
  module

/-- **Exact 2D discrete conservation law** over any finite rectangle
`Icc iMin iMax ×ˢ Icc jMin jMax` (`iMin ≤ iMax`, `jMin ≤ jMax`) for the first-order D2Q5 finite
volume scheme: interior fluxes telescope to boundary flux differences. -/
theorem sum_Icc_d2q5FirstOrderMacroStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g : E → E) (α : ℝ) {a dt dx : ℝ} (ha : a ≠ 0) (hdx : dx ≠ 0) (hstream : dt * a = dx)
    (u : ℤ × ℤ → E) {iMin iMax jMin jMax : ℤ} (hi : iMin ≤ iMax) (hj : jMin ≤ jMax) :
    ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        d2q5FirstOrderMacroStep f g α a u i j =
      (∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax, u (i, j)) - (dt / dx) •
        ((∑ j ∈ Finset.Icc jMin jMax,
            (d2q5FirstOrderFlux f α a (u (iMax, j)) (u (iMax + 1, j)) -
              d2q5FirstOrderFlux f α a (u (iMin - 1, j)) (u (iMin, j)))) +
          (∑ i ∈ Finset.Icc iMin iMax,
            (d2q5FirstOrderFlux g α a (u (i, jMax)) (u (i, jMax + 1)) -
              d2q5FirstOrderFlux g α a (u (i, jMin - 1)) (u (i, jMin))))) := by
  have hpt : ∀ i j : ℤ, d2q5FirstOrderMacroStep f g α a u i j =
      u (i, j) - (dt / dx) •
        ((d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j)) -
            d2q5FirstOrderFlux f α a (u (i - 1, j)) (u (i, j))) +
          (d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1)) -
            d2q5FirstOrderFlux g α a (u (i, j - 1)) (u (i, j)))) :=
    d2q5FirstOrderMacroStep_eq_fv f g α ha hdx hstream u
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib]
  have hx : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j)) -
          d2q5FirstOrderFlux f α a (u (i - 1, j)) (u (i, j))) =
      ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5FirstOrderFlux f α a (u (iMax, j)) (u (iMax + 1, j)) -
          d2q5FirstOrderFlux f α a (u (iMin - 1, j)) (u (iMin, j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [sub_add_cancel] using NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
      (fun i ↦ d2q5FirstOrderFlux f α a (u (i, j)) (u (i + 1, j))) hi
  have hy : ∑ i ∈ Finset.Icc iMin iMax, ∑ j ∈ Finset.Icc jMin jMax,
        (d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1)) -
          d2q5FirstOrderFlux g α a (u (i, j - 1)) (u (i, j))) =
      ∑ i ∈ Finset.Icc iMin iMax,
        (d2q5FirstOrderFlux g α a (u (i, jMax)) (u (i, jMax + 1)) -
          d2q5FirstOrderFlux g α a (u (i, jMin - 1)) (u (i, jMin))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa [sub_add_cancel] using NumericalAnalysis.FiniteVolume.sum_Icc_sub_pred_int
      (fun j ↦ d2q5FirstOrderFlux g α a (u (i, j)) (u (i, j + 1))) hj
  rw [hx, hy]
  simp only [Finset.sum_sub_distrib]

end Prop2Prop3Prop4

end Papers.arxiv_2411_15001.VectorialLBM
