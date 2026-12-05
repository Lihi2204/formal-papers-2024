module

public import PaperLib.Analysis.Matrix.BorderedPencil
public import Papers.arxiv_2411_15001.BlendedScheme

/-!
# Pressure Positivity GQL Characterization and Bordered-Pencil Flux Limiter

Formalizes Section 3.4 (`\label{sec:theta_p}`, lines 644–705) of Wissocq, Liu, and Abgrall
(*A positive- and bound-preserving vectorial lattice Boltzmann method in two dimensions*), built on
`PaperLib.Analysis.Matrix.BorderedPencil` and `Papers.«arxiv-2411.15001».BlendedScheme`:

1. **2D Geometric Quasi-Linearization (GQL) characterization** (`\label{eq:GQL}`):
   2D GQL test vector `d2q5GqlVec`, bridge `d2q5GqlVec_eq_gqlTestState` to
   `CompressibleEuler.gqlTestState`, exact pressure-kinetic expansion `consInner_d2q5GqlVec_eq`,
   2D admissible-state equivalence `mem_eulerAdmissibleSet_two_iff_forall_d2q5GqlVec`, pressure
   positivity equivalence `eulerPressureOfCons_pos_iff_forall_d2q5GqlVec`, and vacuum-boundary
   separation witness `d2q5GqlVec_pos_not_mem_eulerAdmissibleSet_witness` at `(0, 0, 1)`.
2. **Symmetric block-bordered pencil matrices**:
   `d2q5EulerBorderMat` via `Matrix.scalarBlockBorder`, bridge
   `d2q5EulerBorderMat_eq_eulerStateBorderMatrix` to `CompressibleEuler.eulerStateBorderMatrix`,
   positive-definiteness equivalence `d2q5EulerBorderMat_posDef_iff`, linearity (`add_smul`,
   `sub_smul`), and quadratic-form / homogeneity identities
   `dotProduct_d2q5EulerBorderMat_mulVec_elim` and `dotProduct_d2q5EulerBorderMat_mulVec_homog`.
3. **Closed-form bordered-pencil invariants and Rayleigh-quotient minimization**:
   `d2q5PencilGamma0`, `d2q5PencilGamma1`, `d2q5PencilDiscrim`, and `d2q5PencilSpectralRadius`,
   exact algebraic identities matching the closed-form formulas, `d2q5PencilGamma0_eq_neg_det_div`,
   `d2q5PencilGamma0_neg`, `d2q5PencilDiscrim_nonneg`, Rayleigh-quotient upper bound
   `abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul`, attainment witness
   `exists_ne_zero_abs_dotProduct_d2q5EulerBorderMat_eq_spectralRadius_mul`, and variational
   inverse minimum `inv_d2q5PencilSpectralRadius_le_phi`.
4. **Pressure positivity limiters and invariant-domain preservation**:
   interface limiters `d2q5PressureLimiterX` and `d2q5PressureLimiterY`, nonnegativity, sub-state
   admissibility (`d2q5BlendedSubStateX1_mem_eulerAdmissibleSet_of_le_pressureLimiter`,
   `d2q5BlendedSubStateX2_mem_eulerAdmissibleSet_of_le_pressureLimiter`, and Y3/Y4 counterparts),
   macro-step preservation `d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter` under
   the Bouchut subcharacteristic CFL condition, and active 2D compressible Euler witness
   `d2q5PressureGQL_euler_admissible_witness`.

## Main declarations

- **2D GQL test states & characterization**: `Papers.«arxiv-2411.15001».d2q5GqlVec`,
  `Papers.«arxiv-2411.15001».d2q5GqlVec_eq_gqlTestState`,
  `Papers.«arxiv-2411.15001».gqlTestState_two_eq_d2q5GqlVec`,
  `Papers.«arxiv-2411.15001».consInner_d2q5GqlVec`,
  `Papers.«arxiv-2411.15001».consInner_d2q5GqlVec_eq`,
  `Papers.«arxiv-2411.15001».mem_eulerAdmissibleSet_two_iff_forall_d2q5GqlVec`,
  `Papers.«arxiv-2411.15001».eulerPressureOfCons_pos_iff_forall_d2q5GqlVec`,
  `Papers.«arxiv-2411.15001».d2q5GqlVec_pos_not_mem_eulerAdmissibleSet_witness`.
- **Block-bordered pencil matrices**: `Papers.«arxiv-2411.15001».d2q5EulerBorderMat`,
  `Papers.«arxiv-2411.15001».d2q5EulerBorderMat_eq_eulerStateBorderMatrix`,
  `Papers.«arxiv-2411.15001».d2q5EulerBorderMat_posDef_iff`,
  `Papers.«arxiv-2411.15001».d2q5EulerBorderMat_add_smul`,
  `Papers.«arxiv-2411.15001».d2q5EulerBorderMat_sub_smul`,
  `Papers.«arxiv-2411.15001».dotProduct_d2q5EulerBorderMat_mulVec_elim`,
  `Papers.«arxiv-2411.15001».dotProduct_d2q5EulerBorderMat_mulVec_one`,
  `Papers.«arxiv-2411.15001».dotProduct_d2q5EulerBorderMat_mulVec_homog`,
  `Papers.«arxiv-2411.15001».d2q5Gql_ratio_eq_bordered_ratio`.
- **Closed-form pencil invariants & Rayleigh minimization**:
  `Papers.«arxiv-2411.15001».d2q5PencilGamma0`,
  `Papers.«arxiv-2411.15001».d2q5PencilGamma0_eq`,
  `Papers.«arxiv-2411.15001».d2q5PencilGamma1`,
  `Papers.«arxiv-2411.15001».d2q5PencilGamma1_eq`,
  `Papers.«arxiv-2411.15001».d2q5PencilDiscrim`,
  `Papers.«arxiv-2411.15001».d2q5PencilDiscrim_eq`,
  `Papers.«arxiv-2411.15001».d2q5PencilSpectralRadius`,
  `Papers.«arxiv-2411.15001».d2q5PencilSpectralRadius_eq`,
  `Papers.«arxiv-2411.15001».det_d2q5EulerBorderMat`,
  `Papers.«arxiv-2411.15001».d2q5PencilGamma0_eq_neg_det_div`,
  `Papers.«arxiv-2411.15001».d2q5PencilGamma0_neg`,
  `Papers.«arxiv-2411.15001».d2q5PencilDiscrim_nonneg`,
  `Papers.«arxiv-2411.15001».abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul`,
  `Papers.«arxiv-2411.15001».exists_ne_zero_abs_dotProduct_d2q5EulerBorderMat_eq`,
  `Papers.«arxiv-2411.15001».rayleigh_div_le_d2q5PencilSpectralRadius`,
  `Papers.«arxiv-2411.15001».inv_d2q5PencilSpectralRadius_le_phi`,
  `Papers.«arxiv-2411.15001».abs_consInner_d2q5GqlVec_le_spectralRadius_mul`.
- **Pressure positivity limiters & invariant-domain preservation**:
  `Papers.«arxiv-2411.15001».d2q5PressureLimiterX`,
  `Papers.«arxiv-2411.15001».d2q5PressureLimiterY`,
  `Papers.«arxiv-2411.15001».d2q5PressureLimiterX_nonneg`,
  `Papers.«arxiv-2411.15001».d2q5PressureLimiterY_nonneg`,
  `Papers.«arxiv-2411.15001».d2q5BlendedSubStateX1_mem_eulerAdmissibleSet_of_le_pressureLimiter`,
  `Papers.«arxiv-2411.15001».d2q5BlendedSubStateX2_mem_eulerAdmissibleSet_of_le_pressureLimiter`,
  `Papers.«arxiv-2411.15001».d2q5BlendedSubStateY3_mem_eulerAdmissibleSet_of_le_pressureLimiter`,
  `Papers.«arxiv-2411.15001».d2q5BlendedSubStateY4_mem_eulerAdmissibleSet_of_le_pressureLimiter`,
  `Papers.«arxiv-2411.15001».d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter`,
  `Papers.«arxiv-2411.15001».d2q5PressureGQL_euler_admissible_witness`.

## Source correspondence

Corresponds to `main.tex` Section 3.4 (`\label{sec:theta_p}`,
lines 644–705):
- Line 649 (`\label{eq:GQL}`) and line 654: `d2q5GqlVec`, `d2q5GqlVec_eq_gqlTestState`,
  `consInner_d2q5GqlVec_eq`, `mem_eulerAdmissibleSet_two_iff_forall_d2q5GqlVec`,
  `eulerPressureOfCons_pos_iff_forall_d2q5GqlVec`.
- Lines 662–682: `d2q5EulerBorderMat`, `d2q5EulerBorderMat_eq_eulerStateBorderMatrix`,
  `d2q5EulerBorderMat_posDef_iff`, `dotProduct_d2q5EulerBorderMat_mulVec_elim`,
  `dotProduct_d2q5EulerBorderMat_mulVec_one`, `dotProduct_d2q5EulerBorderMat_mulVec_homog`.
- Lines 684–699: `d2q5PencilGamma0`, `d2q5PencilGamma1`, `d2q5PencilDiscrim`,
  `d2q5PencilSpectralRadius`, `d2q5PencilGamma0_eq_neg_det_div`, `d2q5PencilGamma0_neg`,
  `d2q5PencilDiscrim_nonneg`, `abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul`,
  `exists_ne_zero_abs_dotProduct_d2q5EulerBorderMat_eq`.
- Lines 702–704: `d2q5PressureLimiterX`, `d2q5PressureLimiterY`, sub-state admissibility, and
  `d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter`.

## Formalization notes

1. Line 662 writes `+\Delta F^E` instead of `+2\Delta F^E` in the denominator of
   `\varphi(w_1, w_2)`, whereas `2(\Delta\mathbf{F} \cdot \mathbf{w})` and the `(3,3)` entry
   `2\Delta F^E` of `\mathbf{A}` in line 674 carry the factor `2`
   (`dotProduct_d2q5EulerBorderMat_mulVec_one`, `dotProduct_d2q5EulerBorderMat_mulVec_elim`).
2. Line 683 writes `\langle \mathbf{z}, \mathbf{B}\mathbf{z}\rangle = z_3^2 \mathbf{u}^* \cdot
   (\mathbf{z} / z_3^2)`, omitting the factor `2` and conflating `\mathbf{z} \in \mathbb{R}^3`
   with `\mathbf{w}(z_1 / z_3, z_2 / z_3) \in \mathbb{R}^4` for `z_3 \neq 0`
   (`dotProduct_d2q5EulerBorderMat_mulVec_homog`).
3. Line 649 (`\label{eq:GQL}`) requires `\rho > 0` alongside `\mathbf{u} \cdot \mathbf{w} > 0`
   to characterize `\mathcal{G}_2`, as `\mathbf{u}_{\mathrm{vac}} = (0, 0, 1)` satisfies
   `\mathbf{u}_{\mathrm{vac}} \cdot \mathbf{w} = 1 > 0` for all `w_1, w_2 \in \mathbb{R}` while
   lying outside `\mathcal{G}_2` (`d2q5GqlVec_pos_not_mem_eulerAdmissibleSet_witness`).
-/

@[expose] public section

open scoped BigOperators CompressibleEuler Matrix

noncomputable section

namespace Papers.arxiv_2411_15001

open PaperLib VectorialLBM

/-! ### 1. 2D GQL Test Vector and Pressure Positivity Characterization -/

section GQL2D

/-- Two-dimensional Geometric Quasi-Linearization (GQL) test vector
$\mathbf{w} = [(w_1^2 + w_2^2) / 2, -w_1, -w_2, 1]^T$ parametrized by
$(w_1, w_2) \in \mathbb{R}^2$. -/
def d2q5GqlVec (w₁ w₂ : ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  ((w₁ ^ 2 + w₂ ^ 2) / 2, WithLp.toLp 2 ![-w₁, -w₂], 1)

/-- Definitional unfolding of `d2q5GqlVec`. -/
theorem d2q5GqlVec_def (w₁ w₂ : ℝ) :
    d2q5GqlVec w₁ w₂ = ((w₁ ^ 2 + w₂ ^ 2) / 2, WithLp.toLp 2 ![-w₁, -w₂], 1) := rfl

@[simp, grind =]
theorem d2q5GqlVec_fst (w₁ w₂ : ℝ) :
    (d2q5GqlVec w₁ w₂).1 = (w₁ ^ 2 + w₂ ^ 2) / 2 := rfl

@[simp, grind =]
theorem d2q5GqlVec_momentum (w₁ w₂ : ℝ) :
    (d2q5GqlVec w₁ w₂).2.1 = WithLp.toLp 2 ![-w₁, -w₂] := rfl

@[simp, grind =]
theorem d2q5GqlVec_energy (w₁ w₂ : ℝ) :
    (d2q5GqlVec w₁ w₂).2.2 = 1 := rfl

@[simp, grind =]
theorem d2q5GqlVec_zero :
    d2q5GqlVec 0 0 = (0, 0, 1) := by
  rw [d2q5GqlVec_def]
  refine Prod.ext (by norm_num) (Prod.ext ?_ rfl)
  ext i
  fin_cases i <;> simp

/-- Exact bridge between `d2q5GqlVec w₁ w₂` and `CompressibleEuler.gqlTestState`. -/
theorem d2q5GqlVec_eq_gqlTestState (w₁ w₂ : ℝ) :
    d2q5GqlVec w₁ w₂ = CompressibleEuler.gqlTestState (WithLp.toLp 2 ![w₁, w₂]) := by
  rw [d2q5GqlVec_def, CompressibleEuler.gqlTestState_def]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq]
    ring
  · ext i
    fin_cases i <;> simp

/-- Every 2D `CompressibleEuler.gqlTestState v` coincides with `d2q5GqlVec (v 0) (v 1)`. -/
theorem gqlTestState_two_eq_d2q5GqlVec (v : EuclideanSpace ℝ (Fin 2)) :
    CompressibleEuler.gqlTestState v = d2q5GqlVec (v 0) (v 1) := by
  rw [d2q5GqlVec_eq_gqlTestState]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Explicit component expansion of $\mathbf{u} \cdot \mathbf{w}(w_1, w_2)$ for an arbitrary
conservative 2D state $\mathbf{u} = (\rho, (m_1, m_2), E)$. -/
theorem consInner_d2q5GqlVec (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (w₁ w₂ : ℝ) :
    CompressibleEuler.consInner U (d2q5GqlVec w₁ w₂) =
      U.1 * ((w₁ ^ 2 + w₂ ^ 2) / 2) - U.2.1 0 * w₁ - U.2.1 1 * w₂ + U.2.2 := by
  rw [d2q5GqlVec_eq_gqlTestState, CompressibleEuler.consInner_gqlTestState,
    EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp [Fin.sum_univ_two, sq]
  ring

/-- **Exact pressure-kinetic identity** for the 2D GQL pairing: when $\gamma \ne 1$ and
$\rho \ne 0$,
$\mathbf{u} \cdot \mathbf{w}(w_1, w_2) = \frac{p}{\gamma - 1} +
\frac{1}{2}\rho\left[(v_1 - w_1)^2 + (v_2 - w_2)^2\right]$. -/
theorem consInner_d2q5GqlVec_eq {γ : ℝ} (hγ : γ ≠ 1)
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρ : U.1 ≠ 0) (w₁ w₂ : ℝ) :
    CompressibleEuler.consInner U (d2q5GqlVec w₁ w₂) =
      CompressibleEuler.eulerPressureOfCons γ U / (γ - 1) +
        (1 / 2 : ℝ) * U.1 *
          ((CompressibleEuler.velocityOfCons U 0 - w₁) ^ 2 +
            (CompressibleEuler.velocityOfCons U 1 - w₂) ^ 2) := by
  rw [d2q5GqlVec_eq_gqlTestState,
    CompressibleEuler.consInner_gqlTestState_eq_internalEnergy hρ,
    CompressibleEuler.eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr hγ),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq]

/-- **2D GQL equivalence for admissible Euler states**: $\mathbf{u} \in \mathcal{G}_2$ iff
$\rho > 0$ and $\mathbf{u} \cdot \mathbf{w}(w_1, w_2) > 0$ for all $w_1, w_2 \in \mathbb{R}$. -/
theorem mem_eulerAdmissibleSet_two_iff_forall_d2q5GqlVec
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    U ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔
      0 < U.1 ∧ ∀ w₁ w₂ : ℝ, 0 < CompressibleEuler.consInner U (d2q5GqlVec w₁ w₂) := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff_forall_gqlTestState]
  refine and_congr_right fun _ ↦ ⟨fun hv w₁ w₂ ↦ ?_, fun hw v ↦ ?_⟩
  · rw [d2q5GqlVec_eq_gqlTestState]
    exact hv _
  · rw [gqlTestState_two_eq_d2q5GqlVec]
    exact hw _ _

/-- Under positive density ($\rho > 0$) and $\gamma > 1$, strict positivity of the polytropic
pressure $p(\mathbf{u}) > 0$ is equivalent to $\mathbf{u} \cdot \mathbf{w}(w_1, w_2) > 0$ for all
$w_1, w_2 \in \mathbb{R}$. -/
theorem eulerPressureOfCons_pos_iff_forall_d2q5GqlVec {γ : ℝ} (hγ : 1 < γ)
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρ : 0 < U.1) :
    0 < CompressibleEuler.eulerPressureOfCons γ U ↔
      ∀ w₁ w₂ : ℝ, 0 < CompressibleEuler.consInner U (d2q5GqlVec w₁ w₂) := by
  rw [CompressibleEuler.eulerPressureOfCons_eq_mul_internalEnergyOfCons,
    mul_pos_iff_of_pos_left (sub_pos.mpr hγ),
    CompressibleEuler.internalEnergyOfCons_def, CompressibleEuler.kineticEnergyOfCons_def]
  have hadm : U ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔
      0 < U.2.2 - ‖U.2.1‖ ^ 2 / (2 * U.1) := by
    rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
    exact and_iff_right hρ
  rw [← hadm, mem_eulerAdmissibleSet_two_iff_forall_d2q5GqlVec]
  exact and_iff_right hρ

/-- **Vacuum-boundary separation witness**: at $\mathbf{u}_{\mathrm{vac}} = (0, (0, 0), 1)$,
$\mathbf{u}_{\mathrm{vac}} \cdot \mathbf{w}(w_1, w_2) = 1 > 0$ for every
$(w_1, w_2) \in \mathbb{R}^2$, yet $\mathbf{u}_{\mathrm{vac}} \notin \mathcal{G}_2$
because $\rho = 0$. -/
theorem d2q5GqlVec_pos_not_mem_eulerAdmissibleSet_witness :
    let Uvac : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (0, 0, 1)
    (∀ w₁ w₂ : ℝ, 0 < CompressibleEuler.consInner Uvac (d2q5GqlVec w₁ w₂)) ∧
      Uvac ∉ CompressibleEuler.eulerAdmissibleSet 2 := by
  intro Uvac
  refine ⟨fun w₁ w₂ ↦ ?_, ?_⟩
  · rw [consInner_d2q5GqlVec]
    simp [Uvac]
  · rw [CompressibleEuler.mem_eulerAdmissibleSet_iff]
    simp [Uvac]

end GQL2D

/-! ### 2. Symmetric Block-Bordered Pencil Matrices -/

section EulerBorderMat

/-- Symmetric $3 \times 3$ isotropic block-bordered matrix
$\begin{pmatrix} \rho & 0 & -m_1 \\ 0 & \rho & -m_2 \\ -m_1 & -m_2 & 2E \end{pmatrix}$
on `(Fin 2 ⊕ Unit) × (Fin 2 ⊕ Unit)` representing the quadratic GQL form of a 2D conservative
vector $\mathbf{U} = (\rho, (m_1, m_2), E)$. -/
def d2q5EulerBorderMat (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ :=
  Matrix.scalarBlockBorder U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2)

/-- Definitional unfolding of `d2q5EulerBorderMat`. -/
theorem d2q5EulerBorderMat_def (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5EulerBorderMat U =
      Matrix.scalarBlockBorder U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2) := rfl

@[simp, grind =]
theorem d2q5EulerBorderMat_apply_inl_inl (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : Fin 2) :
    d2q5EulerBorderMat U (Sum.inl i) (Sum.inl j) = if i = j then U.1 else 0 := by
  rw [d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_apply_inl_inl]

@[simp, grind =]
theorem d2q5EulerBorderMat_apply_inl_inr (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i : Fin 2)
    (u : Unit) :
    d2q5EulerBorderMat U (Sum.inl i) (Sum.inr u) = -U.2.1 i := by
  rw [d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_apply_inl_inr]

@[simp, grind =]
theorem d2q5EulerBorderMat_apply_inr_inl (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (u : Unit)
    (j : Fin 2) :
    d2q5EulerBorderMat U (Sum.inr u) (Sum.inl j) = -U.2.1 j := by
  rw [d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_apply_inr_inl]

@[simp, grind =]
theorem d2q5EulerBorderMat_apply_inr_inr (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (u v : Unit) :
    d2q5EulerBorderMat U (Sum.inr u) (Sum.inr v) = 2 * U.2.2 := by
  rw [d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_apply_inr_inr]

@[simp]
theorem isSymm_d2q5EulerBorderMat (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (d2q5EulerBorderMat U).IsSymm := by
  rw [d2q5EulerBorderMat_def]
  exact Matrix.isSymm_scalarBlockBorder _ _ _

/-- Exact bridge between `d2q5EulerBorderMat U` and
`CompressibleEuler.eulerStateBorderMatrix U`. -/
theorem d2q5EulerBorderMat_eq_eulerStateBorderMatrix
    (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5EulerBorderMat U = CompressibleEuler.eulerStateBorderMatrix U := by
  rw [d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_def,
    CompressibleEuler.eulerStateBorderMatrix_def]

/-- Positive definiteness of `d2q5EulerBorderMat U` is equivalent to membership of `U` in
`CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem d2q5EulerBorderMat_posDef_iff (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (d2q5EulerBorderMat U).PosDef ↔ U ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [d2q5EulerBorderMat_eq_eulerStateBorderMatrix,
    CompressibleEuler.mem_eulerAdmissibleSet_iff_posDef_eulerStateBorderMatrix]

/-- Positive definiteness of `d2q5EulerBorderMat U` for any admissible state
$\mathbf{U} \in \mathcal{G}_2$. -/
theorem d2q5EulerBorderMat_posDef_of_mem {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    (d2q5EulerBorderMat U).PosDef :=
  (d2q5EulerBorderMat_posDef_iff U).mpr hU

@[simp]
theorem d2q5EulerBorderMat_zero :
    d2q5EulerBorderMat 0 = 0 := by
  rw [d2q5EulerBorderMat_def]
  convert Matrix.scalarBlockBorder_zero (m := Fin 2) (R := ℝ) using 1
  congr 1
  · ext i; simp
  · simp

@[simp]
theorem d2q5EulerBorderMat_add (U V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5EulerBorderMat (U + V) = d2q5EulerBorderMat U + d2q5EulerBorderMat V := by
  rw [d2q5EulerBorderMat_def, d2q5EulerBorderMat_def, d2q5EulerBorderMat_def,
    Matrix.scalarBlockBorder_add]
  congr 1
  · ext i; simp; ring
  · simp; ring

@[simp]
theorem d2q5EulerBorderMat_neg (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5EulerBorderMat (-U) = -d2q5EulerBorderMat U := by
  rw [d2q5EulerBorderMat_def, d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_neg]
  congr 1
  simp

@[simp]
theorem d2q5EulerBorderMat_sub (U V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5EulerBorderMat (U - V) = d2q5EulerBorderMat U - d2q5EulerBorderMat V := by
  rw [sub_eq_add_neg, d2q5EulerBorderMat_add, d2q5EulerBorderMat_neg, ← sub_eq_add_neg]

@[simp]
theorem d2q5EulerBorderMat_smul (c : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5EulerBorderMat (c • U) = c • d2q5EulerBorderMat U := by
  rw [d2q5EulerBorderMat_def, d2q5EulerBorderMat_def, Matrix.scalarBlockBorder_smul]
  congr 1
  · ext i; simp [smul_eq_mul]
  · simp [smul_eq_mul]; ring

/-- Linear combination identity `d2q5EulerBorderMat (U + s • V)`. -/
theorem d2q5EulerBorderMat_add_smul (U V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (s : ℝ) :
    d2q5EulerBorderMat (U + s • V) = d2q5EulerBorderMat U + s • d2q5EulerBorderMat V := by
  rw [d2q5EulerBorderMat_add, d2q5EulerBorderMat_smul]

/-- Linear difference identity `d2q5EulerBorderMat (U - s • V)`. -/
theorem d2q5EulerBorderMat_sub_smul (U V : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (s : ℝ) :
    d2q5EulerBorderMat (U - s • V) = d2q5EulerBorderMat U - s • d2q5EulerBorderMat V := by
  rw [d2q5EulerBorderMat_sub, d2q5EulerBorderMat_smul]

/-- Exact quadratic form of `d2q5EulerBorderMat U` on `Sum.elim z (fun _ ↦ z₃)`:
$\langle \mathbf{z}, \mathbf{M}(\mathbf{U}) \mathbf{z}\rangle =
\rho(z_1^2 + z_2^2) - 2 z_1 z_3 m_1 - 2 z_2 z_3 m_2 + 2 z_3^2 E$. -/
theorem dotProduct_d2q5EulerBorderMat_mulVec_elim (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (z : Fin 2 → ℝ) (z₃ : ℝ) :
    (Sum.elim z (fun _ ↦ z₃)) ⬝ᵥ (d2q5EulerBorderMat U *ᵥ Sum.elim z (fun _ ↦ z₃)) =
      U.1 * (z 0 ^ 2 + z 1 ^ 2) - 2 * z 0 * z₃ * U.2.1 0 - 2 * z 1 * z₃ * U.2.1 1 +
        2 * z₃ ^ 2 * U.2.2 := by
  rw [d2q5EulerBorderMat_def, Matrix.dotProduct_scalarBlockBorder_mulVec]
  simp [dotProduct, Fin.sum_univ_two, sq]
  ring

/-- Affine slice ($z_3 = 1$) of `dotProduct_d2q5EulerBorderMat_mulVec_elim`:
$\langle [w_1, w_2, 1]^T, \mathbf{M}(\mathbf{U}) [w_1, w_2, 1]^T\rangle =
2\, \mathbf{U} \cdot \mathbf{w}(w_1, w_2)$, exhibiting the factor of $2$ on $2\Delta F^E$ in the
$(3, 3)$ entry of $\mathbf{A}$. -/
theorem dotProduct_d2q5EulerBorderMat_mulVec_one (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (w₁ w₂ : ℝ) :
    (Sum.elim ![w₁, w₂] (fun _ ↦ 1)) ⬝ᵥ
        (d2q5EulerBorderMat U *ᵥ Sum.elim ![w₁, w₂] (fun _ ↦ 1)) =
      2 * CompressibleEuler.consInner U (d2q5GqlVec w₁ w₂) := by
  rw [dotProduct_d2q5EulerBorderMat_mulVec_elim, consInner_d2q5GqlVec]
  simp
  ring

/-- **Homogeneity identity** for `d2q5EulerBorderMat U` when $z_3 \ne 0$:
$\langle \mathbf{z}, \mathbf{M}(\mathbf{U}) \mathbf{z}\rangle =
2 z_3^2\, \mathbf{U} \cdot \mathbf{w}(z_1 / z_3, z_2 / z_3)$. -/
theorem dotProduct_d2q5EulerBorderMat_mulVec_homog (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (z : Fin 2 → ℝ) {z₃ : ℝ} (hz₃ : z₃ ≠ 0) :
    (Sum.elim z (fun _ ↦ z₃)) ⬝ᵥ (d2q5EulerBorderMat U *ᵥ Sum.elim z (fun _ ↦ z₃)) =
      2 * z₃ ^ 2 * CompressibleEuler.consInner U (d2q5GqlVec (z 0 / z₃) (z 1 / z₃)) := by
  rw [dotProduct_d2q5EulerBorderMat_mulVec_elim, consInner_d2q5GqlVec]
  field_simp [hz₃]

/-- General quadratic scaling `(c • v) ⬝ᵥ (d2q5EulerBorderMat U *ᵥ (c • v))`. -/
theorem dotProduct_d2q5EulerBorderMat_mulVec_smul (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (c : ℝ) (v : Fin 2 ⊕ Unit → ℝ) :
    (c • v) ⬝ᵥ (d2q5EulerBorderMat U *ᵥ (c • v)) =
      c ^ 2 * (v ⬝ᵥ (d2q5EulerBorderMat U *ᵥ v)) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- Exact GQL ratio equivalence on the homogeneous slice $z_3 \ne 0$:
$\frac{\langle \mathbf{z}, \mathbf{B}\mathbf{z}\rangle}
{|\langle \mathbf{z}, \mathbf{A}\mathbf{z}\rangle|}
= \frac{\mathbf{u}^* \cdot \mathbf{w}(z_1 / z_3, z_2 / z_3)}
{|\Delta\mathbf{F} \cdot \mathbf{w}(z_1 / z_3, z_2 / z_3)|}$. -/
theorem d2q5Gql_ratio_eq_bordered_ratio (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (z : Fin 2 → ℝ) {z₃ : ℝ} (hz₃ : z₃ ≠ 0) :
    ((Sum.elim z (fun _ ↦ z₃)) ⬝ᵥ (d2q5EulerBorderMat U *ᵥ Sum.elim z (fun _ ↦ z₃))) /
        |(Sum.elim z (fun _ ↦ z₃)) ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ Sum.elim z (fun _ ↦ z₃))| =
      CompressibleEuler.consInner U (d2q5GqlVec (z 0 / z₃) (z 1 / z₃)) /
        |CompressibleEuler.consInner dF (d2q5GqlVec (z 0 / z₃) (z 1 / z₃))| := by
  rw [dotProduct_d2q5EulerBorderMat_mulVec_homog U z hz₃,
    dotProduct_d2q5EulerBorderMat_mulVec_homog dF z hz₃,
    abs_mul, abs_of_pos (mul_pos two_pos (sq_pos_of_ne_zero hz₃)),
    mul_div_mul_left _ _ (mul_pos two_pos (sq_pos_of_ne_zero hz₃)).ne']

end EulerBorderMat

/-! ### 3. Closed-Form Pencil Invariants and Rayleigh-Quotient Minimization -/

section PencilSpectralRadius

/-- Leading quadratic coefficient $\gamma_0 = (m_1^*)^2 + (m_2^*)^2 - 2\rho^* E^*$ of the
2D Euler bordered matrix pencil. -/
def d2q5PencilGamma0 (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Matrix.borderedPencilCoeff0 U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2)

/-- Definitional unfolding of `d2q5PencilGamma0`. -/
theorem d2q5PencilGamma0_def (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilGamma0 U =
      Matrix.borderedPencilCoeff0 U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2) := rfl

/-- Closed-form component formula $\gamma_0 = (m_1^*)^2 + (m_2^*)^2 - 2\rho^* E^*$. -/
theorem d2q5PencilGamma0_eq (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilGamma0 U = U.2.1 0 ^ 2 + U.2.1 1 ^ 2 - 2 * U.1 * U.2.2 := by
  rw [d2q5PencilGamma0_def, Matrix.borderedPencilCoeff0_def]
  simp [dotProduct, Fin.sum_univ_two, sq]
  ring

/-- Linear quadratic coefficient
$\gamma_1 = 2(\Delta F^\rho E^* + \Delta F^E \rho^* - \Delta F^{m_1} m_1^* - \Delta F^{m_2} m_2^*)$
of the 2D Euler bordered matrix pencil. -/
def d2q5PencilGamma1 (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Matrix.borderedPencilCoeff1 dF.1 (2 * dF.2.2) (fun i : Fin 2 ↦ -dF.2.1 i)
    U.1 (2 * U.2.2) (fun i : Fin 2 ↦ -U.2.1 i)

/-- Definitional unfolding of `d2q5PencilGamma1`. -/
theorem d2q5PencilGamma1_def (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilGamma1 U dF =
      Matrix.borderedPencilCoeff1 dF.1 (2 * dF.2.2) (fun i : Fin 2 ↦ -dF.2.1 i)
        U.1 (2 * U.2.2) (fun i : Fin 2 ↦ -U.2.1 i) := rfl

/-- Closed-form component formula for `d2q5PencilGamma1`. -/
theorem d2q5PencilGamma1_eq (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilGamma1 U dF =
      2 * (dF.1 * U.2.2 + dF.2.2 * U.1 - dF.2.1 0 * U.2.1 0 - dF.2.1 1 * U.2.1 1) := by
  rw [d2q5PencilGamma1_def, Matrix.borderedPencilCoeff1_def]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Quadratic discriminant
$\Delta = \gamma_1^2 - 4\gamma_0[(\Delta F^{m_1})^2 + (\Delta F^{m_2})^2 -
2\Delta F^\rho \Delta F^E]$ of the 2D Euler bordered matrix pencil. -/
def d2q5PencilDiscrim (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Matrix.borderedPencilDiscriminant dF.1 (fun i : Fin 2 ↦ -dF.2.1 i) (2 * dF.2.2)
    U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2)

/-- Definitional unfolding of `d2q5PencilDiscrim`. -/
theorem d2q5PencilDiscrim_def (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilDiscrim U dF =
      Matrix.borderedPencilDiscriminant dF.1 (fun i : Fin 2 ↦ -dF.2.1 i) (2 * dF.2.2)
        U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2) := rfl

/-- Closed-form component formula for `d2q5PencilDiscrim`. -/
theorem d2q5PencilDiscrim_eq (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilDiscrim U dF =
      d2q5PencilGamma1 U dF ^ 2 -
        4 * d2q5PencilGamma0 U * (dF.2.1 0 ^ 2 + dF.2.1 1 ^ 2 - 2 * dF.1 * dF.2.2) := by
  rw [d2q5PencilDiscrim_def, Matrix.borderedPencilDiscriminant_def, d2q5PencilGamma1_def,
    d2q5PencilGamma0_def, Matrix.borderedPencilCoeff2_def]
  simp only [dotProduct, Fin.sum_univ_two, neg_mul, mul_neg, neg_neg]
  ring

/-- Expression of `d2q5PencilDiscrim U dF` in terms of `d2q5PencilGamma0 dF`. -/
theorem d2q5PencilDiscrim_eq_gamma0 (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilDiscrim U dF =
      d2q5PencilGamma1 U dF ^ 2 - 4 * d2q5PencilGamma0 U * d2q5PencilGamma0 dF := by
  rw [d2q5PencilDiscrim_eq, d2q5PencilGamma0_eq dF]

/-- Generalized spectral radius
$\rho(\mathbf{B}^{-1/2} \mathbf{A} \mathbf{B}^{-1/2}) =
\max\left(\frac{|\Delta F^\rho|}{\rho^*}, \frac{|\gamma_1| + \sqrt{\Delta}}{-2\gamma_0}\right)$
of the 2D Euler bordered matrix pencil. -/
def d2q5PencilSpectralRadius (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  Matrix.borderedPencilSpectralRadius dF.1 (fun i : Fin 2 ↦ -dF.2.1 i) (2 * dF.2.2)
    U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2)

/-- Definitional unfolding of `d2q5PencilSpectralRadius`. -/
theorem d2q5PencilSpectralRadius_def (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilSpectralRadius U dF =
      Matrix.borderedPencilSpectralRadius dF.1 (fun i : Fin 2 ↦ -dF.2.1 i) (2 * dF.2.2)
        U.1 (fun i : Fin 2 ↦ -U.2.1 i) (2 * U.2.2) := rfl

/-- Exact closed-form formula for `d2q5PencilSpectralRadius`. -/
theorem d2q5PencilSpectralRadius_eq (U dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilSpectralRadius U dF =
      max (|dF.1| / U.1)
        ((|d2q5PencilGamma1 U dF| + Real.sqrt (d2q5PencilDiscrim U dF)) /
          (-2 * d2q5PencilGamma0 U)) := by
  rw [d2q5PencilSpectralRadius_def, Matrix.borderedPencilSpectralRadius_def,
    d2q5PencilGamma1_def, d2q5PencilDiscrim_def, d2q5PencilGamma0_def]

/-- Quadratic-branch simplification of `d2q5PencilSpectralRadius` on $\mathcal{G}_2$. -/
theorem d2q5PencilSpectralRadius_eq_quad_of_mem {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilSpectralRadius U dF =
      (|d2q5PencilGamma1 U dF| + Real.sqrt (d2q5PencilDiscrim U dF)) /
        (-2 * d2q5PencilGamma0 U) := by
  rw [d2q5PencilSpectralRadius_def,
    Matrix.borderedPencilSpectralRadius_eq_of_posDef _ _ _
      (by simpa only [d2q5EulerBorderMat_def] using d2q5EulerBorderMat_posDef_of_mem hU),
    d2q5PencilGamma1_def, d2q5PencilDiscrim_def, d2q5PencilGamma0_def]

/-- Nonnegativity of `d2q5PencilSpectralRadius` when $\rho^* > 0$. -/
theorem d2q5PencilSpectralRadius_nonneg {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hρ : 0 < U.1) (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    0 ≤ d2q5PencilSpectralRadius U dF := by
  rw [d2q5PencilSpectralRadius_def]
  exact Matrix.borderedPencilSpectralRadius_nonneg _ _ _ hρ _ _

/-- Nonnegativity of `d2q5PencilSpectralRadius` on $\mathcal{G}_2$. -/
theorem d2q5PencilSpectralRadius_nonneg_of_mem {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    0 ≤ d2q5PencilSpectralRadius U dF :=
  d2q5PencilSpectralRadius_nonneg hU.1 dF

/-- Vanishing of `d2q5PencilSpectralRadius` when the flux jump $\Delta\mathbf{F} = \mathbf{0}$. -/
@[simp]
theorem d2q5PencilSpectralRadius_zero_right (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    d2q5PencilSpectralRadius U 0 = 0 := by
  rw [d2q5PencilSpectralRadius_eq, d2q5PencilGamma1_eq, d2q5PencilDiscrim_eq]
  simp only [Prod.fst_zero, abs_zero, zero_div, Prod.snd_zero, PiLp.zero_apply, zero_mul,
    sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    max_eq_left_iff]
  simp [d2q5PencilGamma1_eq]

/-- Exact determinant formula $\det(\mathbf{B}) = -\rho^* \gamma_0$. -/
theorem det_d2q5EulerBorderMat (U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    (d2q5EulerBorderMat U).det = -U.1 * d2q5PencilGamma0 U := by
  rw [d2q5EulerBorderMat_def, Matrix.det_scalarBlockBorder, d2q5PencilGamma0_def,
    Matrix.borderedPencilCoeff0_def]
  simp
  ring

/-- Determinant relation $\gamma_0 = -\det(\mathbf{B}) / \rho^*$ when $\rho^* \ne 0$. -/
theorem d2q5PencilGamma0_eq_neg_det_div {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hρ : U.1 ≠ 0) :
    d2q5PencilGamma0 U = -(d2q5EulerBorderMat U).det / U.1 := by
  rw [det_d2q5EulerBorderMat]
  field_simp [hρ]

/-- Strict negativity $\gamma_0 < 0$ for every admissible state $\mathbf{U} \in \mathcal{G}_2$. -/
theorem d2q5PencilGamma0_neg {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2) :
    d2q5PencilGamma0 U < 0 := by
  rw [d2q5PencilGamma0_def]
  exact Matrix.borderedPencilCoeff0_neg_of_posDef
    (by simpa only [d2q5EulerBorderMat_def] using d2q5EulerBorderMat_posDef_of_mem hU)

/-- Nonnegativity $0 \le \Delta$ of the pencil discriminant for every admissible state
$\mathbf{U} \in \mathcal{G}_2$. -/
theorem d2q5PencilDiscrim_nonneg {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    0 ≤ d2q5PencilDiscrim U dF := by
  rw [d2q5PencilDiscrim_def]
  exact Matrix.borderedPencilDiscriminant_nonneg_of_posDef _ _ _
    (by simpa only [d2q5EulerBorderMat_def] using d2q5EulerBorderMat_posDef_of_mem hU)

/-- **Rayleigh-quotient upper bound**: for every admissible state $\mathbf{u}^* \in \mathcal{G}_2$,
every flux jump $\Delta\mathbf{F}$, and every $\mathbf{z} \in \mathbb{R}^2 \oplus \mathbb{R}$,
$|\langle \mathbf{z}, \mathbf{A} \mathbf{z}\rangle| \le
\rho(\mathbf{B}^{-1/2} \mathbf{A} \mathbf{B}^{-1/2})
\langle \mathbf{z}, \mathbf{B} \mathbf{z}\rangle$. -/
theorem abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (z : Fin 2 ⊕ Unit → ℝ) :
    |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| ≤
      d2q5PencilSpectralRadius U dF * (z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z)) := by
  have hB : (d2q5EulerBorderMat U).PosDef := d2q5EulerBorderMat_posDef_of_mem hU
  have hA : (d2q5EulerBorderMat dF).IsSymm := isSymm_d2q5EulerBorderMat dF
  obtain ⟨V, d, hVd, hV_unit⟩ := hB.exists_isPencilEigenbasis hA
  have hV_det : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV_unit
  let c : Fin 2 ⊕ Unit → ℝ := V⁻¹ *ᵥ z
  have hz : V *ᵥ c = z := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_det, Matrix.one_mulVec]
  have hquad : ∀ M : Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℝ,
      z ⬝ᵥ (M *ᵥ z) = c ⬝ᵥ ((Vᵀ * M * V) *ᵥ c) := fun M ↦ by
    symm
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, hz]
  have hzB : z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z) = ∑ j : Fin 2 ⊕ Unit, c j ^ 2 := by
    rw [hquad, (Matrix.isPencilEigenbasis_iff.mp hVd).1, Matrix.one_mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (c j)).symm
  have hzA : z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z) = ∑ j : Fin 2 ⊕ Unit, d j * c j ^ 2 := by
    rw [hquad, (Matrix.isPencilEigenbasis_iff.mp hVd).2, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_diagonal]
    ring
  have heig : ∀ j : Fin 2 ⊕ Unit, |d j| ≤ d2q5PencilSpectralRadius U dF := fun j ↦ by
    rw [d2q5PencilSpectralRadius_def]
    exact Matrix.abs_le_borderedPencilSpectralRadius_of_isPencilEigenpair
      (by simpa only [d2q5EulerBorderMat_def] using hB)
      (by simpa only [d2q5EulerBorderMat_def] using hVd.isPencilEigenpair j)
  rw [hzA, hzB, Finset.mul_sum]
  calc |∑ j : Fin 2 ⊕ Unit, d j * c j ^ 2|
      ≤ ∑ j : Fin 2 ⊕ Unit, |d j * c j ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 2 ⊕ Unit, |d j| * c j ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg (c j))]
    _ ≤ ∑ j : Fin 2 ⊕ Unit, d2q5PencilSpectralRadius U dF * c j ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (heig j) (sq_nonneg (c j))

/-- **Rayleigh-quotient attainment witness**: there exists a nonzero vector
$\mathbf{z} \in \mathbb{R}^2 \oplus \mathbb{R}$ achieving equality
$|\langle \mathbf{z}, \mathbf{A} \mathbf{z}\rangle| =
\rho(\mathbf{B}^{-1/2} \mathbf{A} \mathbf{B}^{-1/2})
\langle \mathbf{z}, \mathbf{B} \mathbf{z}\rangle$. -/
theorem exists_ne_zero_abs_dotProduct_d2q5EulerBorderMat_eq
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) :
    ∃ z : Fin 2 ⊕ Unit → ℝ, z ≠ 0 ∧
      |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| =
        d2q5PencilSpectralRadius U dF * (z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z)) := by
  have hB : (d2q5EulerBorderMat U).PosDef := d2q5EulerBorderMat_posDef_of_mem hU
  rw [d2q5PencilSpectralRadius_def]
  obtain ⟨μ, z, hz_eig, hμ⟩ :=
    Matrix.exists_isPencilEigenpair_abs_eq_borderedPencilSpectralRadius
      dF.1 (fun i : Fin 2 ↦ -dF.2.1 i) (2 * dF.2.2)
      (by simpa only [d2q5EulerBorderMat_def] using hB)
  refine ⟨z, hz_eig.ne_zero, ?_⟩
  have hzB_pos : 0 < z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hz_eig.ne_zero
  rw [d2q5EulerBorderMat_def dF, hz_eig.mulVec_eq, ← d2q5EulerBorderMat_def U,
    dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos hzB_pos, hμ]

/-- Generalized Rayleigh quotient bound $|\langle \mathbf{z}, \mathbf{A}\mathbf{z}\rangle| /
\langle \mathbf{z}, \mathbf{B}\mathbf{z}\rangle \le
\rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2})$ for all $\mathbf{z} \ne \mathbf{0}$. -/
theorem rayleigh_div_le_d2q5PencilSpectralRadius
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) {z : Fin 2 ⊕ Unit → ℝ} (hz : z ≠ 0) :
    |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| / (z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z)) ≤
      d2q5PencilSpectralRadius U dF := by
  have hB : (d2q5EulerBorderMat U).PosDef := d2q5EulerBorderMat_posDef_of_mem hU
  have hzB_pos : 0 < z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hz
  exact (div_le_iff₀ hzB_pos).mpr
    (abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul hU dF z)

/-- Variational lower bound
$\left(\rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2})\right)^{-1} \le
\frac{\langle \mathbf{z}, \mathbf{B}\mathbf{z}\rangle}
{|\langle \mathbf{z}, \mathbf{A}\mathbf{z}\rangle|}$
whenever $\langle \mathbf{z}, \mathbf{A}\mathbf{z}\rangle \ne 0$. -/
theorem inv_d2q5PencilSpectralRadius_le_phi
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) {z : Fin 2 ⊕ Unit → ℝ}
    (hzA : z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z) ≠ 0) :
    (d2q5PencilSpectralRadius U dF)⁻¹ ≤
      (z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z)) / |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| := by
  have hz_ne : z ≠ 0 := fun h0 ↦ hzA (by simp [h0])
  have hB : (d2q5EulerBorderMat U).PosDef := d2q5EulerBorderMat_posDef_of_mem hU
  have hzB_pos : 0 < z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hz_ne
  have hbound := abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul hU dF z
  have hR_pos : 0 < d2q5PencilSpectralRadius U dF := by
    have habs_pos : 0 < |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| := abs_pos.mpr hzA
    exact pos_of_mul_pos_left (habs_pos.trans_le hbound) hzB_pos.le
  rw [inv_eq_one_div, div_le_div_iff₀ hR_pos (abs_pos.mpr hzA)]
  linarith

/-- Attainment of the variational inverse minimum
$\frac{\langle \mathbf{z}, \mathbf{B}\mathbf{z}\rangle}
{|\langle \mathbf{z}, \mathbf{A}\mathbf{z}\rangle|}
= \left(\rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2})\right)^{-1}$ when
$\rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2}) > 0$. -/
theorem exists_ne_zero_phi_eq_inv_d2q5PencilSpectralRadius
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    {dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hR : 0 < d2q5PencilSpectralRadius U dF) :
    ∃ z : Fin 2 ⊕ Unit → ℝ, z ≠ 0 ∧ z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z) ≠ 0 ∧
      (z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z)) / |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| =
        (d2q5PencilSpectralRadius U dF)⁻¹ := by
  obtain ⟨z, hz_ne, heq⟩ :=
    exists_ne_zero_abs_dotProduct_d2q5EulerBorderMat_eq hU dF
  have hB : (d2q5EulerBorderMat U).PosDef := d2q5EulerBorderMat_posDef_of_mem hU
  have hzB_pos : 0 < z ⬝ᵥ (d2q5EulerBorderMat U *ᵥ z) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hz_ne
  have habs_pos : 0 < |z ⬝ᵥ (d2q5EulerBorderMat dF *ᵥ z)| := by
    rw [heq]; exact mul_pos hR hzB_pos
  refine ⟨z, hz_ne, abs_pos.mp habs_pos, ?_⟩
  rw [heq]
  field_simp [hR.ne', hzB_pos.ne']

/-- Pointwise GQL test-vector bound
$|\Delta\mathbf{F} \cdot \mathbf{w}(w_1, w_2)| \le
\rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2})\, (\mathbf{u}^* \cdot \mathbf{w}(w_1, w_2))$
for all $w_1, w_2 \in \mathbb{R}$. -/
theorem abs_consInner_d2q5GqlVec_le_spectralRadius_mul
    {U : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} (hU : U ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (w₁ w₂ : ℝ) :
    |CompressibleEuler.consInner dF (d2q5GqlVec w₁ w₂)| ≤
      d2q5PencilSpectralRadius U dF * CompressibleEuler.consInner U (d2q5GqlVec w₁ w₂) := by
  have h := abs_dotProduct_d2q5EulerBorderMat_le_spectralRadius_mul hU dF
    (Sum.elim ![w₁, w₂] (fun _ ↦ 1))
  rw [dotProduct_d2q5EulerBorderMat_mulVec_one, dotProduct_d2q5EulerBorderMat_mulVec_one,
    abs_mul, abs_of_pos two_pos] at h
  linarith

end PencilSpectralRadius

/-! ### 4. Pressure Positivity Limiters and Invariant-Domain Preservation -/

section PressureLimiter

/-- Pressure positivity blending parameter $\theta_{i+1/2,j}^{p,n}$ on $x$-interfaces,
returning $1$ when the bordered pencil spectral radius vanishes. -/
def d2q5PressureLimiterX
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  let uStar := d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j
  let dF := d2q5SecondOrderDeltaFluxX f α a uDist i j
  let R := d2q5PencilSpectralRadius uStar dF
  if R = 0 then 1 else max 0 (d2q5Kappa α a / R - eps)

/-- Pressure positivity blending parameter $\theta_{i,j+1/2}^{p,n}$ on $y$-interfaces,
returning $1$ when the bordered pencil spectral radius vanishes. -/
def d2q5PressureLimiterY
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) : ℝ :=
  let uStar := d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j
  let dG := d2q5SecondOrderDeltaFluxY g α a uDist i j
  let R := d2q5PencilSpectralRadius uStar dG
  if R = 0 then 1 else max 0 (d2q5Kappa α a / R - eps)

/-- Definitional unfolding of `d2q5PressureLimiterX`. -/
theorem d2q5PressureLimiterX_def
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) :
    d2q5PressureLimiterX f α a eps uDist i j =
      let uStar := d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j
      let dF := d2q5SecondOrderDeltaFluxX f α a uDist i j
      let R := d2q5PencilSpectralRadius uStar dF
      if R = 0 then 1 else max 0 (d2q5Kappa α a / R - eps) := rfl

/-- Definitional unfolding of `d2q5PressureLimiterY`. -/
theorem d2q5PressureLimiterY_def
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) :
    d2q5PressureLimiterY g α a eps uDist i j =
      let uStar := d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j
      let dG := d2q5SecondOrderDeltaFluxY g α a uDist i j
      let R := d2q5PencilSpectralRadius uStar dG
      if R = 0 then 1 else max 0 (d2q5Kappa α a / R - eps) := rfl

/-- Nonnegativity of `d2q5PressureLimiterX`. -/
theorem d2q5PressureLimiterX_nonneg
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) :
    0 ≤ d2q5PressureLimiterX f α a eps uDist i j := by
  rw [d2q5PressureLimiterX_def]
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact le_max_left 0 _

/-- Nonnegativity of `d2q5PressureLimiterY`. -/
theorem d2q5PressureLimiterY_nonneg
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ)
    (i j : ℤ) :
    0 ≤ d2q5PressureLimiterY g α a eps uDist i j := by
  rw [d2q5PressureLimiterY_def]
  dsimp only
  split_ifs
  · exact zero_le_one
  · exact le_max_left 0 _

/-- At equilibrium distributions, `d2q5PressureLimiterX` equals `1`. -/
@[simp]
theorem d2q5PressureLimiterX_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5PressureLimiterX f α a eps (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5PressureLimiterX_def]
  dsimp only
  rw [d2q5SecondOrderDeltaFluxX_of_eq_maxwellian f g α a u i j,
    d2q5PencilSpectralRadius_zero_right]
  simp

/-- At equilibrium distributions, `d2q5PressureLimiterY` equals `1`. -/
@[simp]
theorem d2q5PressureLimiterY_of_eq_maxwellian
    (f g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    (α a eps : ℝ) (u : ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) (i j : ℤ) :
    d2q5PressureLimiterY g α a eps (fun k p ↦ d2q5Maxwellian f g α a k (u p)) i j = 1 := by
  rw [d2q5PressureLimiterY_def]
  dsimp only
  rw [d2q5SecondOrderDeltaFluxY_of_eq_maxwellian f g α a u i j,
    d2q5PencilSpectralRadius_zero_right]
  simp

private lemma abs_div_mul_spectralRadius_lt_one_of_le_limiter {R κ eps θ : ℝ}
    (hR : 0 ≤ R) (hκ : 0 < κ) (heps : 0 < eps) (hθ0 : 0 ≤ θ)
    (hθle : θ ≤ if R = 0 then 1 else max 0 (κ / R - eps)) :
    |θ / κ| * R < 1 := by
  rw [abs_of_nonneg (div_nonneg hθ0 hκ.le)]
  by_cases hR0 : R = 0
  · simp [hR0]
  · simp only [hR0, ↓reduceIte] at hθle
    have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
    by_cases hbranch : κ / R - eps ≤ 0
    · rw [max_eq_left hbranch] at hθle
      have hθz : θ = 0 := le_antisymm hθle hθ0
      simp [hθz]
    · push Not at hbranch
      rw [max_eq_right hbranch.le] at hθle
      have hθlt : θ < κ / R := by linarith
      calc (θ / κ) * R
          < ((κ / R) / κ) * R :=
            mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hθlt hκ) hRpos
        _ = 1 := by field_simp [hκ.ne', hRpos.ne']

/-- Admissibility preservation under subtracting `s • dF` when
$|s| \cdot \rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2}) < 1$. -/
theorem sub_smul_mem_eulerAdmissibleSet_of_mul_spectralRadius_lt_one
    {uStar dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hStar : uStar ∈ CompressibleEuler.eulerAdmissibleSet 2) {s : ℝ}
    (hs : |s| * d2q5PencilSpectralRadius uStar dF < 1) :
    uStar - s • dF ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [← d2q5EulerBorderMat_posDef_iff, d2q5EulerBorderMat_sub_smul,
    d2q5EulerBorderMat_def, d2q5EulerBorderMat_def]
  rw [d2q5PencilSpectralRadius_def] at hs
  exact Matrix.posDef_sub_smul_scalarBlockBorder
    (by simpa only [d2q5EulerBorderMat_def] using d2q5EulerBorderMat_posDef_of_mem hStar) hs

/-- Admissibility preservation under adding `s • dF` when
$|s| \cdot \rho(\mathbf{B}^{-1/2}\mathbf{A}\mathbf{B}^{-1/2}) < 1$. -/
theorem add_smul_mem_eulerAdmissibleSet_of_mul_spectralRadius_lt_one
    {uStar dF : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    (hStar : uStar ∈ CompressibleEuler.eulerAdmissibleSet 2) {s : ℝ}
    (hs : |s| * d2q5PencilSpectralRadius uStar dF < 1) :
    uStar + s • dF ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [← d2q5EulerBorderMat_posDef_iff, d2q5EulerBorderMat_add_smul,
    d2q5EulerBorderMat_def, d2q5EulerBorderMat_def]
  rw [d2q5PencilSpectralRadius_def] at hs
  exact Matrix.posDef_add_smul_scalarBlockBorder
    (by simpa only [d2q5EulerBorderMat_def] using d2q5EulerBorderMat_posDef_of_mem hStar) hs

/-- Admissibility of the right $x$-interface sub-state $\mathbf{u}_{i+1/2,j}^{(1)}$ whenever
$0 \le \theta_{i+1/2,j} \le \theta_{i+1/2,j}^{p,n}$. -/
theorem d2q5BlendedSubStateX1_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a eps : ℝ} (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps)
    {θx : ℤ × ℤ → ℝ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    {i j : ℤ}
    (hStar : d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j ∈
      CompressibleEuler.eulerAdmissibleSet 2)
    (hθ0 : 0 ≤ θx (i, j))
    (hθle : θx (i, j) ≤ d2q5PressureLimiterX f α a eps uDist i j) :
    d2q5BlendedSubStateX1 f α a θx uDist i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [d2q5BlendedSubStateX1_def]
  refine sub_smul_mem_eulerAdmissibleSet_of_mul_spectralRadius_lt_one hStar ?_
  exact abs_div_mul_spectralRadius_lt_one_of_le_limiter
    (d2q5PencilSpectralRadius_nonneg_of_mem hStar _) hκ heps hθ0
    (by simpa only [d2q5PressureLimiterX_def] using hθle)

/-- Admissibility of the left $x$-interface sub-state $\mathbf{u}_{i+1/2,j}^{(2)}$ whenever
$0 \le \theta_{i+1/2,j} \le \theta_{i+1/2,j}^{p,n}$. -/
theorem d2q5BlendedSubStateX2_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (f : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a eps : ℝ} (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps)
    {θx : ℤ × ℤ → ℝ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    {i j : ℤ}
    (hStar : d2q5StarStateX f α a (d2q5MacroOfDist uDist) i j ∈
      CompressibleEuler.eulerAdmissibleSet 2)
    (hθ0 : 0 ≤ θx (i, j))
    (hθle : θx (i, j) ≤ d2q5PressureLimiterX f α a eps uDist i j) :
    d2q5BlendedSubStateX2 f α a θx uDist i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [d2q5BlendedSubStateX2_def]
  refine add_smul_mem_eulerAdmissibleSet_of_mul_spectralRadius_lt_one hStar ?_
  exact abs_div_mul_spectralRadius_lt_one_of_le_limiter
    (d2q5PencilSpectralRadius_nonneg_of_mem hStar _) hκ heps hθ0
    (by simpa only [d2q5PressureLimiterX_def] using hθle)

/-- Admissibility of the top $y$-interface sub-state $\mathbf{u}_{i,j+1/2}^{(3)}$ whenever
$0 \le \theta_{i,j+1/2} \le \theta_{i,j+1/2}^{p,n}$. -/
theorem d2q5BlendedSubStateY3_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a eps : ℝ} (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps)
    {θy : ℤ × ℤ → ℝ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    {i j : ℤ}
    (hStar : d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j ∈
      CompressibleEuler.eulerAdmissibleSet 2)
    (hθ0 : 0 ≤ θy (i, j))
    (hθle : θy (i, j) ≤ d2q5PressureLimiterY g α a eps uDist i j) :
    d2q5BlendedSubStateY3 g α a θy uDist i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [d2q5BlendedSubStateY3_def]
  refine sub_smul_mem_eulerAdmissibleSet_of_mul_spectralRadius_lt_one hStar ?_
  exact abs_div_mul_spectralRadius_lt_one_of_le_limiter
    (d2q5PencilSpectralRadius_nonneg_of_mem hStar _) hκ heps hθ0
    (by simpa only [d2q5PressureLimiterY_def] using hθle)

/-- Admissibility of the bottom $y$-interface sub-state $\mathbf{u}_{i,j+1/2}^{(4)}$ whenever
$0 \le \theta_{i,j+1/2} \le \theta_{i,j+1/2}^{p,n}$. -/
theorem d2q5BlendedSubStateY4_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (g : (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ) → (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ))
    {α a eps : ℝ} (hκ : 0 < d2q5Kappa α a) (heps : 0 < eps)
    {θy : ℤ × ℤ → ℝ} {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ}
    {i j : ℤ}
    (hStar : d2q5StarStateY g α a (d2q5MacroOfDist uDist) i j ∈
      CompressibleEuler.eulerAdmissibleSet 2)
    (hθ0 : 0 ≤ θy (i, j))
    (hθle : θy (i, j) ≤ d2q5PressureLimiterY g α a eps uDist i j) :
    d2q5BlendedSubStateY4 g α a θy uDist i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [d2q5BlendedSubStateY4_def]
  refine add_smul_mem_eulerAdmissibleSet_of_mul_spectralRadius_lt_one hStar ?_
  exact abs_div_mul_spectralRadius_lt_one_of_le_limiter
    (d2q5PencilSpectralRadius_nonneg_of_mem hStar _) hκ heps hθ0
    (by simpa only [d2q5PressureLimiterY_def] using hθle)

/-- **Macro-step invariant-domain preservation under the pressure positivity limiter**:
under the Bouchut subcharacteristic wave speed $a = 2\beta\lambda / (1 - \alpha)$ ($\beta \ge 1$,
$1/2 \le \alpha < 1$, $\gamma > 1$, $\epsilon > 0$), if the five stencil macroscopic states lie in
$\mathcal{G}_2$ with wave speeds bounded by $\lambda$, and the interface blending parameters satisfy
$0 \le \theta \le \theta^p$, then the updated macroscopic state `d2q5BlendedMacroStep` belongs to
$\mathcal{G}_2$. -/
theorem d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter
    {γ α β lam eps : ℝ} (hγ : 1 < γ) (hαlo : 1 / 2 ≤ α) (hαhi : α < 1) (hβ : 1 ≤ β)
    (heps : 0 < eps) {θx θy : ℤ × ℤ → ℝ}
    {uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ} {i j : ℤ}
    (hC : d2q5MacroOfDist uDist (i, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hL : d2q5MacroOfDist uDist (i - 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hR : d2q5MacroOfDist uDist (i + 1, j) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hD : d2q5MacroOfDist uDist (i, j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hU : d2q5MacroOfDist uDist (i, j + 1) ∈ CompressibleEuler.eulerAdmissibleSet 2)
    (hwCx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwCy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ (d2q5MacroOfDist uDist (i, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) ≤ lam)
    (hwLx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i - 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i - 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i - 1, j)))) ≤ lam)
    (hwRx : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i + 1, j)) 0| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i + 1, j)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i + 1, j)))) ≤ lam)
    (hwDy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j - 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j - 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j - 1)))) ≤ lam)
    (hwUy : |CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j + 1)) 1| +
      Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
        (d2q5MacroOfDist uDist (i, j + 1)).1
        (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j + 1)))) ≤ lam)
    (hθxR : 0 ≤ θx (i, j) ∧
      θx (i, j) ≤ d2q5PressureLimiterX (CompressibleEuler.eulerFlux γ 0)
        α (2 * β * lam / (1 - α)) eps uDist i j)
    (hθxL : 0 ≤ θx (i - 1, j) ∧
      θx (i - 1, j) ≤ d2q5PressureLimiterX (CompressibleEuler.eulerFlux γ 0)
        α (2 * β * lam / (1 - α)) eps uDist (i - 1) j)
    (hθyU : 0 ≤ θy (i, j) ∧
      θy (i, j) ≤ d2q5PressureLimiterY (CompressibleEuler.eulerFlux γ 1)
        α (2 * β * lam / (1 - α)) eps uDist i j)
    (hθyD : 0 ≤ θy (i, j - 1) ∧
      θy (i, j - 1) ≤ d2q5PressureLimiterY (CompressibleEuler.eulerFlux γ 1)
        α (2 * β * lam / (1 - α)) eps uDist i (j - 1)) :
    let a := 2 * β * lam / (1 - α)
    d2q5BlendedMacroStep (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
      α a θx θy uDist i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  intro a
  have hc_pos : 0 < Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq γ
      (d2q5MacroOfDist uDist (i, j)).1
      (CompressibleEuler.eulerPressureOfCons γ (d2q5MacroOfDist uDist (i, j)))) := by
    rw [Real.sqrt_pos, CompressibleEuler.polytropicSoundSpeedSq_def]
    exact div_pos (mul_pos (by linarith) (CompressibleEuler.eulerPressureOfCons_pos hγ hC)) hC.1
  have hlam_pos : 0 < lam := by
    linarith [abs_nonneg (CompressibleEuler.velocityOfCons (d2q5MacroOfDist uDist (i, j)) 0)]
  have h1α : 0 < 1 - α := sub_pos.mpr hαhi
  have hβ_pos : 0 < β := by linarith
  have ha_pos : 0 < a := by
    dsimp only [a]
    positivity
  have hκ_pos : 0 < d2q5Kappa α a := d2q5Kappa_pos ha_pos hαhi
  have hinterm := d2q5FirstOrderMacroStep_mem_eulerAdmissibleSet hγ hαlo hαhi hβ
    hC hL hR hD hU hwCx hwCy hwLx hwRx hwDy hwUy
  rcases hinterm with ⟨hxR_i, hxL_i, hyU_i, hyD_i, _⟩
  have hxR_star : d2q5StarStateX (CompressibleEuler.eulerFlux γ 0) α a
      (d2q5MacroOfDist uDist) i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateX_eq_d2q5IntermState]
    exact hxR_i
  have hxL_star : d2q5StarStateX (CompressibleEuler.eulerFlux γ 0) α a
      (d2q5MacroOfDist uDist) (i - 1) j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateX_eq_d2q5IntermState, sub_add_cancel]
    exact hxL_i
  have hyU_star : d2q5StarStateY (CompressibleEuler.eulerFlux γ 1) α a
      (d2q5MacroOfDist uDist) i j ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateY_eq_d2q5IntermState]
    exact hyU_i
  have hyD_star : d2q5StarStateY (CompressibleEuler.eulerFlux γ 1) α a
      (d2q5MacroOfDist uDist) i (j - 1) ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [d2q5StarStateY_eq_d2q5IntermState, sub_add_cancel]
    exact hyD_i
  have hxR := d2q5BlendedSubStateX1_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (CompressibleEuler.eulerFlux γ 0) hκ_pos heps hxR_star hθxR.1 hθxR.2
  have hxL := d2q5BlendedSubStateX2_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (CompressibleEuler.eulerFlux γ 0) hκ_pos heps hxL_star hθxL.1 hθxL.2
  have hyU := d2q5BlendedSubStateY3_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (CompressibleEuler.eulerFlux γ 1) hκ_pos heps hyU_star hθyU.1 hθyU.2
  have hyD := d2q5BlendedSubStateY4_mem_eulerAdmissibleSet_of_le_pressureLimiter
    (CompressibleEuler.eulerFlux γ 1) hκ_pos heps hyD_star hθyD.1 hθyD.2
  exact d2q5BlendedMacroStep_mem_convex (CompressibleEuler.convex_eulerAdmissibleSet 2)
    (CompressibleEuler.eulerFlux γ 0) (CompressibleEuler.eulerFlux γ 1)
    hαlo hαhi ha_pos.ne' θx θy hC hxR hxL hyU hyD

end PressureLimiter

/-! ### 5. Active 2D Compressible Euler Non-Vacuity Witness -/

section PressureWitness

private def pressureWitnessBase : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![1, 0], 2)

private def pressureWitnessPerturb : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, WithLp.toLp 2 ![1, 0], -2)

private def pressureWitnessDist (k : Fin 5) (p : ℤ × ℤ) :
    ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  let F0 := CompressibleEuler.eulerFlux (5 / 3) 0
  let F1 := CompressibleEuler.eulerFlux (5 / 3) 1
  if p = (0, 0) then
    if k = 0 then
      d2q5Maxwellian F0 F1 (1 / 2) 12 0 pressureWitnessBase - pressureWitnessPerturb
    else if k = 1 then
      d2q5Maxwellian F0 F1 (1 / 2) 12 1 pressureWitnessBase + pressureWitnessPerturb
    else d2q5Maxwellian F0 F1 (1 / 2) 12 k pressureWitnessBase
  else d2q5Maxwellian F0 F1 (1 / 2) 12 k pressureWitnessBase

private lemma pressureWitnessBase_norm_sq :
    ‖pressureWitnessBase.2.1‖ ^ 2 = 1 := by
  rw [pressureWitnessBase, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [sq]

private lemma pressureWitnessBase_mem :
    pressureWitnessBase ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, pressureWitnessBase_norm_sq]
  change 0 < (1 : ℝ) ∧ 0 < (2 : ℝ) - 1 / (2 * 1)
  norm_num

private lemma pressureWitnessBase_wave_le :
    (|CompressibleEuler.velocityOfCons pressureWitnessBase 0| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3) pressureWitnessBase.1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) pressureWitnessBase)) ≤ 3) ∧
      (|CompressibleEuler.velocityOfCons pressureWitnessBase 1| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3) pressureWitnessBase.1
          (CompressibleEuler.eulerPressureOfCons (5 / 3) pressureWitnessBase)) ≤ 3) := by
  have hp : CompressibleEuler.eulerPressureOfCons (5 / 3) pressureWitnessBase = 1 := by
    rw [CompressibleEuler.eulerPressureOfCons_def, pressureWitnessBase_norm_sq]
    change (5 / 3 - 1) * ((2 : ℝ) - 1 / (2 * 1)) = 1
    norm_num
  have hcsq : CompressibleEuler.polytropicSoundSpeedSq (5 / 3) pressureWitnessBase.1
      (CompressibleEuler.eulerPressureOfCons (5 / 3) pressureWitnessBase) = 5 / 3 := by
    rw [CompressibleEuler.polytropicSoundSpeedSq_def, hp]
    change (5 / 3 : ℝ) * 1 / 1 = 5 / 3
    norm_num
  have hsqrt : Real.sqrt (5 / 3 : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hv0 : CompressibleEuler.velocityOfCons pressureWitnessBase 0 = 1 := by
    rw [CompressibleEuler.velocityOfCons_apply]
    change (![1, 0] : Fin 2 → ℝ) 0 / 1 = 1
    norm_num
  have hv1 : CompressibleEuler.velocityOfCons pressureWitnessBase 1 = 0 := by
    rw [CompressibleEuler.velocityOfCons_apply]
    change (![1, 0] : Fin 2 → ℝ) 1 / 1 = 0
    norm_num
  rw [hcsq, hv0, hv1]
  refine ⟨?_, ?_⟩
  · rw [abs_one]; linarith
  · rw [abs_zero, zero_add]; linarith

private lemma pressureWitnessDist_macro (p : ℤ × ℤ) :
    d2q5MacroOfDist pressureWitnessDist p = pressureWitnessBase := by
  let F0 := CompressibleEuler.eulerFlux (5 / 3) (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux (5 / 3) (1 : Fin 2)
  rw [d2q5MacroOfDist_def]
  by_cases hp : p = (0, 0)
  · subst hp
    rw [Fin.sum_univ_five]
    have hsum := d2q5Maxwellian_sum F0 F1 (1 / 2) 12 pressureWitnessBase
    rw [Fin.sum_univ_five] at hsum
    have h0 : pressureWitnessDist 0 (0, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 0 pressureWitnessBase - pressureWitnessPerturb := by
      simp [pressureWitnessDist, F0, F1]
    have h1 : pressureWitnessDist 1 (0, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 1 pressureWitnessBase + pressureWitnessPerturb := by
      simp [pressureWitnessDist, F0, F1]
    have h2 : pressureWitnessDist 2 (0, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 2 pressureWitnessBase := by
      simp [pressureWitnessDist, F0, F1]
    have h3 : pressureWitnessDist 3 (0, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 3 pressureWitnessBase := by
      simp [pressureWitnessDist, F0, F1]
    have h4 : pressureWitnessDist 4 (0, 0) =
        d2q5Maxwellian F0 F1 (1 / 2) 12 4 pressureWitnessBase := by
      simp [pressureWitnessDist, F0, F1]
    rw [h0, h1, h2, h3, h4]
    conv_rhs => rw [← hsum]
    abel
  · simp only [pressureWitnessDist, hp, ↓reduceIte]
    exact d2q5Maxwellian_sum F0 F1 (1 / 2) 12 pressureWitnessBase

private lemma pressureWitness_deltaFluxX_zero :
    d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux (5 / 3) 0) (1 / 2) 12
      pressureWitnessDist 0 0 = (12 : ℝ) • pressureWitnessPerturb := by
  rw [d2q5SecondOrderDeltaFluxX_def, funext pressureWitnessDist_macro]
  have h00 : pressureWitnessDist 0 (0, 0) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 0 pressureWitnessBase -
        pressureWitnessPerturb := by
    simp [pressureWitnessDist]
  have h10 : pressureWitnessDist 1 ((0 : ℤ) + 1, 0) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 1 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have hm0 : d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0) 0 (1 / 2) 12 0
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 0 pressureWitnessBase := by
    simp
  have hm1 : d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0) 0 (1 / 2) 12 1
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 1 pressureWitnessBase := by
    simp
  rw [h00, h10, hm0, hm1]
  congr 1
  module

private lemma pressureWitness_deltaFluxX_one :
    d2q5SecondOrderDeltaFluxX (CompressibleEuler.eulerFlux (5 / 3) 0) (1 / 2) 12
      pressureWitnessDist 1 0 = 0 := by
  rw [d2q5SecondOrderDeltaFluxX_def, funext pressureWitnessDist_macro]
  have h10 : pressureWitnessDist 0 (1, 0) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 0 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have h20 : pressureWitnessDist 1 ((1 : ℤ) + 1, 0) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 1 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have hm0 : d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0) 0 (1 / 2) 12 0
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 0 pressureWitnessBase := by
    simp
  have hm1 : d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0) 0 (1 / 2) 12 1
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 1 pressureWitnessBase := by
    simp
  rw [h10, h20, hm0, hm1]
  simp

private lemma pressureWitness_deltaFluxY_zero :
    d2q5SecondOrderDeltaFluxY (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12
      pressureWitnessDist 1 0 = 0 := by
  rw [d2q5SecondOrderDeltaFluxY_def, funext pressureWitnessDist_macro]
  have h10 : pressureWitnessDist 2 (1, 0) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 2 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have h11 : pressureWitnessDist 3 (1, (0 : ℤ) + 1) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 3 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have hm2 : d2q5Maxwellian 0 (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 2
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 2 pressureWitnessBase := by
    simp
  have hm3 : d2q5Maxwellian 0 (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 3
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 3 pressureWitnessBase := by
    simp
  rw [h10, h11, hm2, hm3]
  simp

private lemma pressureWitness_deltaFluxY_neg_one :
    d2q5SecondOrderDeltaFluxY (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12
      pressureWitnessDist 1 (-1) = 0 := by
  rw [d2q5SecondOrderDeltaFluxY_def, funext pressureWitnessDist_macro]
  have h1m1 : pressureWitnessDist 2 (1, -1) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 2 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have h10 : pressureWitnessDist 3 (1, (-1 : ℤ) + 1) =
      d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 3 pressureWitnessBase := by
    simp [pressureWitnessDist]
  have hm2 : d2q5Maxwellian 0 (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 2
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 2 pressureWitnessBase := by
    simp
  have hm3 : d2q5Maxwellian 0 (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 3
      pressureWitnessBase = d2q5Maxwellian (CompressibleEuler.eulerFlux (5 / 3) 0)
        (CompressibleEuler.eulerFlux (5 / 3) 1) (1 / 2) 12 3 pressureWitnessBase := by
    simp
  rw [h1m1, h10, hm2, hm3]
  simp

private lemma pressureWitness_spectralRadius_eq :
    d2q5PencilSpectralRadius pressureWitnessBase ((12 : ℝ) • pressureWitnessPerturb) = 20 := by
  have hg0 : d2q5PencilGamma0 pressureWitnessBase = -3 := by
    rw [d2q5PencilGamma0_eq]
    change (![1, 0] : Fin 2 → ℝ) 0 ^ 2 + (![1, 0] : Fin 2 → ℝ) 1 ^ 2 - 2 * 1 * 2 = -3
    norm_num
  have hg1 : d2q5PencilGamma1 pressureWitnessBase ((12 : ℝ) • pressureWitnessPerturb) = -24 := by
    rw [d2q5PencilGamma1_eq]
    change 2 * ((12 * 1) * 2 + (12 * (-2)) * 1 -
      (12 * (![1, 0] : Fin 2 → ℝ) 0) * (![1, 0] : Fin 2 → ℝ) 0 -
      (12 * (![1, 0] : Fin 2 → ℝ) 1) * (![1, 0] : Fin 2 → ℝ) 1) = -24
    norm_num
  have hdisc :
      d2q5PencilDiscrim pressureWitnessBase ((12 : ℝ) • pressureWitnessPerturb) = 9216 := by
    rw [d2q5PencilDiscrim_eq, hg1, hg0]
    change (-24) ^ 2 - 4 * (-3) * ((12 * (![1, 0] : Fin 2 → ℝ) 0) ^ 2 +
      (12 * (![1, 0] : Fin 2 → ℝ) 1) ^ 2 - 2 * (12 * 1) * (12 * (-2))) = 9216
    norm_num
  have hsqrt :
      Real.sqrt (d2q5PencilDiscrim pressureWitnessBase ((12 : ℝ) • pressureWitnessPerturb)) =
        96 := by
    rw [hdisc, show (9216 : ℝ) = 96 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [d2q5PencilSpectralRadius_eq, hg0, hg1, hsqrt]
  change max (|(12 : ℝ) * 1| / 1) ((|-24| + 96) / (-2 * (-3))) = 20
  norm_num

/-- **Active 2D compressible Euler non-vacuity witness**: for $\gamma = 5 / 3$, $\alpha = 1 / 2$,
$\beta = 1$, $\lambda = 3$, $a = 2\beta\lambda / (1 - \alpha) = 12$, and $\epsilon = 1 / 20$:
1. The bordered pencil spectral radius at interface $(0, 0)$ is $R = 20 > 0$, giving an active
   pressure limiter $\theta_{1/2,0}^p = 1 / 10 \in (0, 1)$.
2. At cell $(1, 0)$, the unblended second-order update ($\theta_x = \theta_y = 1$) retains
   strictly positive density $\rho = 2 > 0$ yet produces negative pressure $p = -2 / 3 < 0$,
   exiting $\mathcal{G}_2$.
3. Choosing $\theta_x = \theta_x^p$ and $\theta_y = \theta_y^p$ satisfies all hypotheses of
   `d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter` and preserves both
   $\mathbf{u}_{1,0}^{n+1} \in \mathcal{G}_2$ and $p(\mathbf{u}_{1,0}^{n+1}) > 0$. -/
theorem d2q5PressureGQL_euler_admissible_witness :
    let γ : ℝ := 5 / 3
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    let lam : ℝ := 3
    let a : ℝ := 2 * β * lam / (1 - α)
    let eps : ℝ := 1 / 20
    let F0 := CompressibleEuler.eulerFlux γ (0 : Fin 2)
    let F1 := CompressibleEuler.eulerFlux γ (1 : Fin 2)
    let base : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![1, 0], 2)
    let perturb : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := (1, WithLp.toLp 2 ![1, 0], -2)
    let uDist : Fin 5 → ℤ × ℤ → ℝ × EuclideanSpace ℝ (Fin 2) × ℝ := fun k p ↦
      if p = (0, 0) then
        if k = 0 then d2q5Maxwellian F0 F1 α a 0 base - perturb
        else if k = 1 then d2q5Maxwellian F0 F1 α a 1 base + perturb
        else d2q5Maxwellian F0 F1 α a k base
      else d2q5Maxwellian F0 F1 α a k base
    let θx : ℤ × ℤ → ℝ := fun q ↦ d2q5PressureLimiterX F0 α a eps uDist q.1 q.2
    let θy : ℤ × ℤ → ℝ := fun q ↦ d2q5PressureLimiterY F1 α a eps uDist q.1 q.2
    d2q5PencilSpectralRadius
        (d2q5StarStateX F0 α a (d2q5MacroOfDist uDist) 0 0)
        (d2q5SecondOrderDeltaFluxX F0 α a uDist 0 0) = 20 ∧
      θx (0, 0) = 1 / 10 ∧
      0 < θx (0, 0) ∧ θx (0, 0) < 1 ∧
      (d2q5BlendedMacroStep F0 F1 α a 1 1 uDist 1 0).1 = 2 ∧
      CompressibleEuler.eulerPressureOfCons γ
        (d2q5BlendedMacroStep F0 F1 α a 1 1 uDist 1 0) = -2 / 3 ∧
      d2q5BlendedMacroStep F0 F1 α a 1 1 uDist 1 0 ∉
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      d2q5BlendedMacroStep F0 F1 α a θx θy uDist 1 0 ∈
        CompressibleEuler.eulerAdmissibleSet 2 ∧
      0 < CompressibleEuler.eulerPressureOfCons γ
        (d2q5BlendedMacroStep F0 F1 α a θx θy uDist 1 0) := by
  dsimp only
  have ha : (2 * (1 : ℝ) * 3 / (1 - 1 / 2) : ℝ) = 12 := by norm_num
  have hκ : d2q5Kappa (1 / 2) 12 = 3 := by rw [d2q5Kappa_def]; norm_num
  rw [ha]
  let F0 := CompressibleEuler.eulerFlux (5 / 3) (0 : Fin 2)
  let F1 := CompressibleEuler.eulerFlux (5 / 3) (1 : Fin 2)
  let θx : ℤ × ℤ → ℝ :=
    fun q ↦ d2q5PressureLimiterX F0 (1 / 2) 12 (1 / 20) pressureWitnessDist q.1 q.2
  let θy : ℤ × ℤ → ℝ :=
    fun q ↦ d2q5PressureLimiterY F1 (1 / 2) 12 (1 / 20) pressureWitnessDist q.1 q.2
  change d2q5PencilSpectralRadius
      (d2q5StarStateX F0 (1 / 2) 12 (d2q5MacroOfDist pressureWitnessDist) 0 0)
      (d2q5SecondOrderDeltaFluxX F0 (1 / 2) 12 pressureWitnessDist 0 0) = 20 ∧
    θx (0, 0) = 1 / 10 ∧
    0 < θx (0, 0) ∧ θx (0, 0) < 1 ∧
    (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0).1 = 2 ∧
    CompressibleEuler.eulerPressureOfCons (5 / 3)
      (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0) = -2 / 3 ∧
    d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0 ∉
      CompressibleEuler.eulerAdmissibleSet 2 ∧
    d2q5BlendedMacroStep F0 F1 (1 / 2) 12 θx θy pressureWitnessDist 1 0 ∈
      CompressibleEuler.eulerAdmissibleSet 2 ∧
    0 < CompressibleEuler.eulerPressureOfCons (5 / 3)
      (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 θx θy pressureWitnessDist 1 0)
  have hstar00 : d2q5StarStateX F0 (1 / 2) 12 (d2q5MacroOfDist pressureWitnessDist) 0 0 =
      pressureWitnessBase := by
    rw [funext pressureWitnessDist_macro, d2q5StarStateX_self]
  have hR00 : d2q5PencilSpectralRadius
      (d2q5StarStateX F0 (1 / 2) 12 (d2q5MacroOfDist pressureWitnessDist) 0 0)
      (d2q5SecondOrderDeltaFluxX F0 (1 / 2) 12 pressureWitnessDist 0 0) = 20 := by
    rw [hstar00, pressureWitness_deltaFluxX_zero, pressureWitness_spectralRadius_eq]
  have hθ00 : θx (0, 0) = 1 / 10 := by
    change d2q5PressureLimiterX F0 (1 / 2) 12 (1 / 20) pressureWitnessDist 0 0 = 1 / 10
    rw [d2q5PressureLimiterX_def]
    dsimp only
    rw [hR00, hκ]
    norm_num
  have hunblended :
      d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0 =
        (2, WithLp.toLp 2 ![2, 0], 0) := by
    rw [d2q5BlendedMacroStep_eq_convex_decomposition F0 F1 (by norm_num) (by norm_num)
      1 1 pressureWitnessDist 1 0,
      funext pressureWitnessDist_macro,
      d2q5BlendedSubStateX1_def, d2q5BlendedSubStateX2_def,
      d2q5BlendedSubStateY3_def, d2q5BlendedSubStateY4_def,
      funext pressureWitnessDist_macro,
      d2q5StarStateX_self, d2q5StarStateX_self, d2q5StarStateY_self, d2q5StarStateY_self,
      show (1 : ℤ) - 1 = 0 by norm_num, show (0 : ℤ) - 1 = -1 by norm_num,
      pressureWitness_deltaFluxX_one, pressureWitness_deltaFluxX_zero,
      pressureWitness_deltaFluxY_zero, pressureWitness_deltaFluxY_neg_one, hκ,
      pressureWitnessBase, pressureWitnessPerturb]
    simp only [Pi.one_apply, smul_zero, sub_zero, add_zero, one_div, smul_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp; norm_num
    · ext k
      fin_cases k
      · simp; norm_num
      · simp
    · simp; norm_num
  have hρ_unb : (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0).1 = 2 := by
    rw [hunblended]
  have hp_unb : CompressibleEuler.eulerPressureOfCons (5 / 3)
      (d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0) = -2 / 3 := by
    rw [hunblended, CompressibleEuler.eulerPressureOfCons_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    change (5 / 3 - 1) * (0 - (‖(![2, 0] : Fin 2 → ℝ) 0‖ ^ 2 +
      ‖(![2, 0] : Fin 2 → ℝ) 1‖ ^ 2) / (2 * 2)) = -2 / 3
    norm_num
  have hnot_unb : d2q5BlendedMacroStep F0 F1 (1 / 2) 12 1 1 pressureWitnessDist 1 0 ∉
      CompressibleEuler.eulerAdmissibleSet 2 := by
    rw [hunblended, CompressibleEuler.mem_eulerAdmissibleSet_iff, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    rintro ⟨_, hI⟩
    change 0 < (0 : ℝ) - (‖(![2, 0] : Fin 2 → ℝ) 0‖ ^ 2 +
      ‖(![2, 0] : Fin 2 → ℝ) 1‖ ^ 2) / (2 * 2) at hI
    norm_num at hI
  have hmacro_mem : ∀ q : ℤ × ℤ,
      d2q5MacroOfDist pressureWitnessDist q ∈ CompressibleEuler.eulerAdmissibleSet 2 := fun q ↦ by
    rw [pressureWitnessDist_macro]; exact pressureWitnessBase_mem
  have hwx : ∀ q : ℤ × ℤ,
      |CompressibleEuler.velocityOfCons (d2q5MacroOfDist pressureWitnessDist q) 0| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3)
          (d2q5MacroOfDist pressureWitnessDist q).1
          (CompressibleEuler.eulerPressureOfCons (5 / 3)
            (d2q5MacroOfDist pressureWitnessDist q))) ≤ 3 := fun q ↦ by
    rw [pressureWitnessDist_macro]; exact pressureWitnessBase_wave_le.1
  have hwy : ∀ q : ℤ × ℤ,
      |CompressibleEuler.velocityOfCons (d2q5MacroOfDist pressureWitnessDist q) 1| +
        Real.sqrt (CompressibleEuler.polytropicSoundSpeedSq (5 / 3)
          (d2q5MacroOfDist pressureWitnessDist q).1
          (CompressibleEuler.eulerPressureOfCons (5 / 3)
            (d2q5MacroOfDist pressureWitnessDist q))) ≤ 3 := fun q ↦ by
    rw [pressureWitnessDist_macro]; exact pressureWitnessBase_wave_le.2
  have hadm := d2q5BlendedMacroStep_mem_eulerAdmissibleSet_of_pressureLimiter
    (γ := 5 / 3) (α := 1 / 2) (β := 1) (lam := 3) (eps := 1 / 20)
    (by norm_num) (le_refl _) (by norm_num) (le_refl _) (by norm_num)
    (θx := θx) (θy := θy) (uDist := pressureWitnessDist) (i := 1) (j := 0)
    (hmacro_mem _) (hmacro_mem _) (hmacro_mem _) (hmacro_mem _) (hmacro_mem _)
    (hwx _) (hwy _) (hwx _) (hwx _) (hwy _) (hwy _)
    ⟨d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _, by simp only [θx, ha]; exact le_refl _⟩
    ⟨d2q5PressureLimiterX_nonneg _ _ _ _ _ _ _, by simp only [θx, ha]; exact le_refl _⟩
    ⟨d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _, by simp only [θy, ha]; exact le_refl _⟩
    ⟨d2q5PressureLimiterY_nonneg _ _ _ _ _ _ _, by simp only [θy, ha]; exact le_refl _⟩
  dsimp only at hadm
  rw [ha] at hadm
  exact ⟨hR00, hθ00, by rw [hθ00]; norm_num, by rw [hθ00]; norm_num,
    hρ_unb, hp_unb, hnot_unb, hadm,
    CompressibleEuler.eulerPressureOfCons_pos (by norm_num) hadm⟩

end PressureWitness

end Papers.arxiv_2411_15001
