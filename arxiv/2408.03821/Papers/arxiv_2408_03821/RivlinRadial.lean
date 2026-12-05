module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Franz Gmeineder,
   Sebastian Holthausen, Robert J. Martin, Patrizio Neff, "The Biot stress -- right stretch
   relation for the compressible Neo-Hooke-Ciarlet-Geymonat model and Rivlin's cube problem",
   arXiv:2408.03821v1, https://arxiv.org/abs/2408.03821. Original paper Copyright © 2024
   Ionel-Dumitrel Ghiba, Franz Gmeineder, Sebastian Holthausen, Robert J. Martin, Patrizio Neff,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IsotropicTensor
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2408_03821.CiarletGeymonat
public import Papers.arxiv_2408_03821.GeneralNeoHooke

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Radial Solutions in Rivlin's Cube Problem for the Ciarlet-Geymonat Model

Formalization of the radial branch analysis in Section 6.1 of `arXiv:2408.03821v1` together
with the structural bridges connecting the compressible Neo-Hooke-Ciarlet-Geymonat model to
general compressible Neo-Hooke hyperelasticity, isotropic spectral tensor functions, and the
homogeneous dead-load Rivlin cube variational problem:

1. **Cross-module bridges and Rivlin cube reductions**:
   identification of `cgEnergy` and `cgBiotStress` with `neoHookeNormalizedEnergy` and
   `neoHookeBiotStress` (`cgEnergy_eq_neoHookeNormalizedEnergy`, `cgEnergy_mul_eq_neoHookeEnergy`,
   `cgBiotStress_eq_neoHookeBiotStress`), canonical spectral representation
   `cgBiotStress M U = Elasticity.isotropicTensorFun (cgPrincipalBiot M) U` on symmetric positive
   definite stretches (`cgBiotStress_eq_isotropicTensorFun`), equivalence between coordinate-face
   dead-load traction equations and `cgBiotStress M U = α • 1`
   (`cgBiotStress_deadLoad_normals_iff`), unit-cube homogeneous dead-load energy integration
   (`integral_unitCube_deadLoadEnergy`), and spectral reduction to the principal-stretch algebraic
   system (`cgBiotStress_eq_smul_one_iff`).
2. **Radial volumetric Biot map and statement discrepancy witness**:
   exact algebraic evaluation, derivative positivity, and boundary limits (`0⁺` and `+∞`) of
   `radialBiotFun 1 (hCGNormalized M)` for `M > 2 / 3`, together with a concrete witness at
   `M = 1, x = 1` distinguishing the exact vanishing value from the intermediate display formula.
3. **Unique radial stretch branch (`fBiot`, `radialStretchSol`, `critLoad`)**:
   strict monotonicity, continuity, limits, and surjectivity of `fBiot M` on `(0, ∞)`, existence
   and uniqueness of radial solutions `cgBiotStress M (β • 1) = α • 1` for every load `α ∈ ℝ`,
   and strict monotonicity, continuity, and sign characterization of `radialStretchSol M`, along
   with the critical bifurcation load `critLoad M > 0`.

## Main declarations

- Cross-module & Rivlin problem bridges:
  `Papers.«arxiv-2408.03821».cgEnergy_eq_neoHookeNormalizedEnergy`,
  `Papers.«arxiv-2408.03821».cgEnergy_mul_eq_neoHookeEnergy`,
  `Papers.«arxiv-2408.03821».cgBiotStress_eq_neoHookeBiotStress`,
  `Papers.«arxiv-2408.03821».isPermSymmVec_cgPrincipalBiot`,
  `Papers.«arxiv-2408.03821».cgBiotStress_eq_isotropicTensorFun`,
  `Papers.«arxiv-2408.03821».cgBiotStress_deadLoad_normals_iff`,
  `Papers.«arxiv-2408.03821».unitCube`,
  `Papers.«arxiv-2408.03821».integral_unitCube_deadLoadEnergy`,
  `Papers.«arxiv-2408.03821».cgBiotStress_eq_smul_one_iff`.
- Radial volumetric Biot map:
  `Papers.«arxiv-2408.03821».radialBiotFun_hCGNormalized`,
  `Papers.«arxiv-2408.03821».hasDerivAt_radialBiotFun_hCGNormalized`,
  `Papers.«arxiv-2408.03821».deriv_radialBiotFun_hCGNormalized_pos`,
  `Papers.«arxiv-2408.03821».tendsto_radialBiotFun_hCGNormalized_zero`,
  `Papers.«arxiv-2408.03821».tendsto_radialBiotFun_hCGNormalized_atTop`,
  `Papers.«arxiv-2408.03821».radialBiotFun_hCGNormalized_discrepancy_at_one`.
- Radial stretch stress & solution branch:
  `Papers.«arxiv-2408.03821».fBiot`, `Papers.«arxiv-2408.03821».fBiot_eq_cgPrincipalBiot`,
  `Papers.«arxiv-2408.03821».strictMonoOn_fBiot`, `Papers.«arxiv-2408.03821».continuousOn_fBiot`,
  `Papers.«arxiv-2408.03821».tendsto_fBiot_zero`, `Papers.«arxiv-2408.03821».tendsto_fBiot_atTop`,
  `Papers.«arxiv-2408.03821».surjOn_fBiot`,
  `Papers.«arxiv-2408.03821».existsUnique_radial_cgBiotStress`,
  `Papers.«arxiv-2408.03821».radialStretchSol`,
  `Papers.«arxiv-2408.03821».strictMono_radialStretchSol`,
  `Papers.«arxiv-2408.03821».continuous_radialStretchSol`, `Papers.«arxiv-2408.03821».critLoad`,
  `Papers.«arxiv-2408.03821».critLoad_pos`, `Papers.«arxiv-2408.03821».radialStretchSol_critLoad`.

## Source correspondence

- `main-file2.tex` (`arXiv:2408.03821v1`):
  - Section 2 (`\label{totale}`, `\label{Tbiot11}`, `\label{Tbiot1}`): dead-load total energy on
    the unit cube and equivalence between face-normal traction equations and `T_Biot(U) = α • 1`.
  - Section 5 (`\label{Tbiot12}`): spectral reduction of `T_Biot(U) = α • 1`.
  - Section 6 & Section 6.1 (`\label{pbs1}`, `\label{proplogneo2}`, Proposition 6.1,
    `\label{eqNHcl1}`, `\label{losti1}`): radial Biot stress `f_Biot` and unique radial solution
    branch `β^+(α)`.

## Formalization notes

- In `arXiv:2408.03821v1`, Section 6.1 (lines 1784 and 1788, display `\eqref{proplogneo2}` and the
  limit display immediately following), the intermediate algebraic expressions in the volume
  variable `x = (β^+)^3` write `((3 M - 2) * x ^ (2/3) * (x ^ 2 - 7)) / (72 * x) + x ^ (1/3)` and
  its derivative `((3 M - 2) * (5 * x ^ 2 + 7)) / (216 * x * x ^ (1/3)) + 1 / (3 * x ^ (2/3))`.
  Direct substitution of `(h_CG^M)'(x) = ((3 M - 2) * x ^ 2 - (3 M + 4)) / (6 * x)` yields
  `((3 M - 2) * x ^ 2 - (3 M + 4)) * x ^ (2/3) / (6 * x) + x ^ (1/3)` and derivative
  `((3 M - 2) * 5 * x ^ 2 + (3 M + 4)) / (18 * x * x ^ (1/3)) + 1 / (3 * x ^ (2/3))` (at `M = 1,
  x = 1`, the exact `radialBiotFun` vanishes whereas the display evaluates to `11 / 12`). For all
  `M > 2 / 3`, the exact derivative remains strictly positive on `(0, ∞)` and the `0⁺` / `+∞`
  limits remain `-∞` / `+∞`, so the radial uniqueness conclusion holds unchanged.
-/

@[expose] public section

namespace Papers.arxiv_2408_03821

open Filter Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Section 1: Cross-Module Bridges and Rivlin Cube Problem Reductions -/

section BridgesAndReductions

/-- Normalized Ciarlet-Geymonat stored energy equals `neoHookeNormalizedEnergy 1 (hCGNormalized M)`.
-/
theorem cgEnergy_eq_neoHookeNormalizedEnergy (M : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    cgEnergy M F = neoHookeNormalizedEnergy 1 (hCGNormalized M) F := by
  rw [cgEnergy_def, neoHookeNormalizedEnergy_apply, div_one, one_mul]

/-- Scaling identity connecting `cgEnergy M` to the two-parameter `neoHookeEnergy μ (hCG μ lam)`
when `μ ≠ 0` and `M = (lam + 2 * μ / 3) / μ`. -/
theorem cgEnergy_mul_eq_neoHookeEnergy {μ lam M : ℝ} (hμ : μ ≠ 0)
    (hM : M = (lam + 2 * μ / 3) / μ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    μ * cgEnergy M F = neoHookeEnergy μ (hCG μ lam) F := by
  rw [cgEnergy_def, hCGNormalized_eq_div hμ hM F.det, neoHookeEnergy_apply]
  field_simp [hμ]

/-- On any matrix `U` with `0 < U.det` (in particular for `U.PosDef`), `cgBiotStress M U` agrees
with `neoHookeBiotStress 1 (hCGNormalized M) U`. -/
theorem cgBiotStress_eq_neoHookeBiotStress_of_det_pos (M : ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 < U.det) :
    cgBiotStress M U = neoHookeBiotStress 1 (hCGNormalized M) U := by
  rw [cgBiotStress_def, neoHookeBiotStress_def, deriv_hCGNormalized M hdet, div_one, one_mul]

/-- For symmetric positive definite `U`, `cgBiotStress M U` agrees with
`neoHookeBiotStress 1 (hCGNormalized M) U`. -/
theorem cgBiotStress_eq_neoHookeBiotStress (M : ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U.PosDef) :
    cgBiotStress M U = neoHookeBiotStress 1 (hCGNormalized M) U :=
  cgBiotStress_eq_neoHookeBiotStress_of_det_pos M hU.det_pos

/-- Permutation symmetry of `cgPrincipalBiot M` on `PosOrthant 3`. -/
theorem isPermSymmVec_cgPrincipalBiot (M : ℝ) :
    Elasticity.IsPermSymmVec (cgPrincipalBiot M) (Elasticity.PosOrthant 3) :=
  fun σ v _ ↦ cgPrincipalBiot_permSymm M v σ

/-- Spectral representation `IsSpectralTensorFun` for `cgBiotStress M` on `PosDefMatrix 3`. -/
theorem isSpectralTensorFun_cgBiotStress (M : ℝ) :
    Elasticity.IsSpectralTensorFun (cgPrincipalBiot M) (cgBiotStress M)
      (Elasticity.PosDefMatrix 3) := by
  rw [Elasticity.isSpectralTensorFun_iff]
  intro Q v hQ hmem
  rw [Elasticity.mem_posDefMatrix_iff] at hmem
  have hv_pos : ∀ i : Fin 3, 0 < v i := by
    have hQ_t : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
    have hdiag : Matrix.diagonal v = Q * (Qᵀ * Matrix.diagonal v * Q) * Qᵀ := by
      calc Matrix.diagonal v
          = (Q * Qᵀ) * Matrix.diagonal v * (Q * Qᵀ) := by rw [hQ_t, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * Matrix.diagonal v * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    have hpd_diag : (Matrix.diagonal v).PosDef := by
      let uQ : (Matrix (Fin 3) (Fin 3) ℝ)ˣ :=
        ⟨Qᵀ, Q, (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ, hQ_t⟩
      have hu : IsUnit Qᵀ := ⟨uQ, rfl⟩
      rw [hdiag, show Q * (Qᵀ * Matrix.diagonal v * Q) * Qᵀ =
          star Qᵀ * (Qᵀ * Matrix.diagonal v * Q) * Qᵀ by
        simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]]
      exact hu.posDef_star_left_conjugate_iff.mpr hmem
    exact Matrix.posDef_diagonal_iff.mp hpd_diag
  have hpd_v : (Matrix.diagonal v).PosDef := Matrix.posDef_diagonal_iff.mpr hv_pos
  rw [cgBiotStress_conj_orthogonal M hQ hpd_v, cgBiotStress_diagonal_eq M hv_pos]

/-- On symmetric positive definite stretches `U`, `cgBiotStress M U` coincides with the canonical
isotropic spectral tensor function `Elasticity.isotropicTensorFun (cgPrincipalBiot M) U`. -/
theorem cgBiotStress_eq_isotropicTensorFun (M : ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ}
    (hU : U.PosDef) :
    cgBiotStress M U = Elasticity.isotropicTensorFun (cgPrincipalBiot M) U :=
  Elasticity.eq_isotropicTensorFun_of_isSpectralTensorFun
    (isPermSymmVec_cgPrincipalBiot M)
    (fun σ _v hv i ↦ hv (σ i))
    (isSpectralTensorFun_cgBiotStress M)
    hU hU.isHermitian (fun i ↦ hU.eigenvalues_pos i)

/-- Equivalence between the dead-load coordinate-normal boundary conditions
`T_Biot(U) N_i = α N_i` (`i = 1, 2, 3`) and the matrix equation `T_Biot(U) = α • 1`. -/
theorem deadLoad_normals_iff (T : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) :
    (∀ i : Fin 3, T *ᵥ Pi.single i (1 : ℝ) = α • Pi.single i (1 : ℝ)) ↔
      T = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro h
    ext j i
    have hi := congrFun (h i) j
    simpa only [mulVec_single, Pi.smul_apply, Matrix.col_apply, Matrix.smul_apply,
      Matrix.one_apply, Pi.single_apply, smul_eq_mul, op_smul_eq_mul, mul_one, eq_comm] using
      hi.symm
  · rintro rfl i
    ext j
    simp only [smul_mulVec, one_mulVec, Pi.smul_apply]

/-- Specialization of the dead-load face-normal equivalence to `cgBiotStress M U`. -/
theorem cgBiotStress_deadLoad_normals_iff (M : ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ) (α : ℝ) :
    (∀ i : Fin 3, cgBiotStress M U *ᵥ Pi.single i (1 : ℝ) = α • Pi.single i (1 : ℝ)) ↔
      cgBiotStress M U = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  deadLoad_normals_iff (cgBiotStress M U) α

/-- The reference unit cube `[0, 1]³ ⊂ ℝ³` in Rivlin's dead-load problem. -/
def unitCube : Set (Fin 3 → ℝ) := Set.Icc 0 1

theorem unitCube_def : unitCube = Set.Icc (0 : Fin 3 → ℝ) 1 := rfl

@[simp, grind =]
theorem mem_unitCube_iff {x : Fin 3 → ℝ} :
    x ∈ unitCube ↔ ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 := by
  rw [unitCube_def, Set.mem_Icc, Pi.le_def, Pi.le_def]
  exact ⟨fun ⟨h0, h1⟩ i ↦ ⟨h0 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- The Lebesgue real volume of `unitCube` is `1`. -/
@[simp, grind =]
theorem volume_real_unitCube : MeasureTheory.volume.real unitCube = 1 := by
  rw [MeasureTheory.measureReal_def, unitCube_def, Pi.zero_def, Pi.one_def,
    Real.volume_Icc_pi_toReal (fun _ ↦ zero_le_one)]
  simp

/-- For a homogeneous deformation `φ(x) = F *ᵥ x` with constant gradient `F` on `unitCube`, the
total dead-load energy integral `∫ x in unitCube, (cgEnergy M F - α * F.trace)` equals the
pointwise density `cgEnergy M F - α * F.trace`. -/
theorem integral_unitCube_deadLoadEnergy (M α : ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ) :
    (∫ _ in unitCube, (cgEnergy M F - α * F.trace)) = cgEnergy M F - α * F.trace := by
  rw [MeasureTheory.setIntegral_const, volume_real_unitCube, one_smul]

/-- **Spectral reduction of Rivlin's cube problem**: for symmetric positive definite `U` with
eigenvalues `hU.isHermitian.eigenvalues`, `cgBiotStress M U = α • 1` holds if and only if every
principal Biot stress component equals `α`. -/
theorem cgBiotStress_eq_smul_one_iff (M : ℝ) {U : Matrix (Fin 3) (Fin 3) ℝ} (hU : U.PosDef)
    (α : ℝ) :
    cgBiotStress M U = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
      ∀ i : Fin 3, cgPrincipalBiot M hU.isHermitian.eigenvalues i = α := by
  set hUH := hU.isHermitian
  let Q : Matrix (Fin 3) (Fin 3) ℝ := (hUH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
  have hQ_R : Q * Qᵀ = 1 := by
    dsimp [Q]
    rw [transpose_transpose]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hUH.eigenvectorUnitary.prop
  have hQ_L : Qᵀ * Q = 1 := by
    dsimp [Q]
    rw [transpose_transpose]
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hUH.eigenvectorUnitary.prop
  have hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    (Matrix.mem_orthogonalGroup_iff _ _).mpr hQ_R
  have hU_spec : U = Qᵀ * Matrix.diagonal hUH.eigenvalues * Q := by
    simpa only [Q, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, transpose_transpose, RCLike.ofReal_real_eq_id,
      Function.id_comp] using hUH.spectral_theorem
  have hv_pos : ∀ i : Fin 3, 0 < hUH.eigenvalues i := fun i ↦ hU.eigenvalues_pos i
  have hTU : cgBiotStress M U =
      Qᵀ * Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues) * Q := by
    conv_lhs => rw [hU_spec]
    exact isSpectralTensorFun_cgBiotStress M Q hUH.eigenvalues hQ (hU_spec ▸ hU)
  rw [hTU]
  constructor
  · intro heq i
    have hdiag : Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues) =
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      calc Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues)
          = Q * (Qᵀ * Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues) * Q) * Qᵀ := by
            calc Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues)
                = (Q * Qᵀ) * Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues) * (Q * Qᵀ) := by
                  rw [hQ_R, Matrix.one_mul, Matrix.mul_one]
              _ = Q * (Qᵀ * Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues) * Q) * Qᵀ := by
                  simp only [Matrix.mul_assoc]
        _ = Q * (α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Qᵀ := by rw [heq]
        _ = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_R]
    simpa only [diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] using congrFun (congrFun hdiag i) i
  · intro hi
    have hdiag : Matrix.diagonal (cgPrincipalBiot M hUH.eigenvalues) =
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hi i]
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_L]

/-- Orthogonal spectral reduction of `cgBiotStress M (Qᵀ * diagonal v * Q) = α • 1` for `Q ∈ O(3)`
and positive stretches `v`. -/
theorem cgBiotStress_conj_diagonal_eq_smul_one_iff (M : ℝ) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {v : Fin 3 → ℝ} (hv : ∀ i, 0 < v i) (α : ℝ) :
    cgBiotStress M (Qᵀ * Matrix.diagonal v * Q) = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
      ∀ i : Fin 3, cgPrincipalBiot M v i = α := by
  have hQ_R : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ
  have hQ_L : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  rw [cgBiotStress_conj_orthogonal M hQ (Matrix.posDef_diagonal_iff.mpr hv),
    cgBiotStress_diagonal_eq M hv]
  constructor
  · intro heq i
    have hdiag : Matrix.diagonal (cgPrincipalBiot M v) = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      calc Matrix.diagonal (cgPrincipalBiot M v)
          = (Q * Qᵀ) * Matrix.diagonal (cgPrincipalBiot M v) * (Q * Qᵀ) := by
            rw [hQ_R, Matrix.one_mul, Matrix.mul_one]
        _ = Q * (Qᵀ * Matrix.diagonal (cgPrincipalBiot M v) * Q) * Qᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q * (α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * Qᵀ := by rw [heq]
        _ = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_R]
    simpa only [diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] using congrFun (congrFun hdiag i) i
  · intro hi
    have hdiag : Matrix.diagonal (cgPrincipalBiot M v) = α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hi i]
      · simp [diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ_L]

end BridgesAndReductions

/-! ### Section 2: Volumetric Radial Biot Function for `hCGNormalized M` -/

section VolumetricRadialBiot

/-- Exact formula for `radialBiotFun 1 (hCGNormalized M) x` at `x > 0` in fractional powers of `x`:
`x ^ (1/3) + ((3 * M - 2) / 6) * x ^ (5/3) - ((3 * M + 4) / 6) * x ^ (-1/3)`. -/
theorem radialBiotFun_hCGNormalized_rpow (M : ℝ) {x : ℝ} (hx : 0 < x) :
    radialBiotFun 1 (hCGNormalized M) x =
      x ^ ((1 : ℝ) / 3) + ((3 * M - 2) / 6) * x ^ ((5 : ℝ) / 3) -
        ((3 * M + 4) / 6) * x ^ (-(1 : ℝ) / 3) := by
  rw [radialBiotFun_apply, deriv_hCGNormalized M hx, div_one, one_mul]
  have hpos : x * x ^ ((2 : ℝ) / 3) = x ^ ((5 : ℝ) / 3) := by
    simpa only [Real.rpow_one, show (1 : ℝ) + 2 / 3 = 5 / 3 by norm_num] using
      (Real.rpow_add hx 1 ((2 : ℝ) / 3)).symm
  have hneg : x⁻¹ * x ^ ((2 : ℝ) / 3) = x ^ (-(1 : ℝ) / 3) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]; norm_num
  calc x ^ ((1 : ℝ) / 3) + ((M / 2 - 1 / 3) * (x - 1 / x) - 1 / x) * x ^ ((2 : ℝ) / 3)
      = x ^ ((1 : ℝ) / 3) + ((3 * M - 2) / 6) * (x * x ^ ((2 : ℝ) / 3)) -
          ((3 * M + 4) / 6) * (x⁻¹ * x ^ ((2 : ℝ) / 3)) := by
        rw [one_div]; ring
    _ = x ^ ((1 : ℝ) / 3) + ((3 * M - 2) / 6) * x ^ ((5 : ℝ) / 3) -
          ((3 * M + 4) / 6) * x ^ (-(1 : ℝ) / 3) := by rw [hpos, hneg]

/-- Exact quotient formula for `radialBiotFun 1 (hCGNormalized M) x` at `x > 0`, repairing the
`(x^2 - 7) / (72 * x)` display typo in Section 6.1. -/
theorem radialBiotFun_hCGNormalized (M : ℝ) {x : ℝ} (hx : 0 < x) :
    radialBiotFun 1 (hCGNormalized M) x =
      ((3 * M - 2) * x ^ 2 - (3 * M + 4)) * x ^ ((2 : ℝ) / 3) / (6 * x) + x ^ ((1 : ℝ) / 3) := by
  rw [radialBiotFun_apply, deriv_hCGNormalized M hx, div_one, one_mul]
  field_simp [hx.ne']
  ring

/-- Exact derivative of `radialBiotFun 1 (hCGNormalized M)` on `(0, ∞)`. -/
theorem hasDerivAt_radialBiotFun_hCGNormalized (M : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (radialBiotFun 1 (hCGNormalized M))
      (((3 * M - 2) * (5 * x ^ 2) + (3 * M + 4)) / (18 * x * x ^ ((1 : ℝ) / 3)) +
        1 / (3 * x ^ ((2 : ℝ) / 3))) x := by
  have hev : radialBiotFun 1 (hCGNormalized M) =ᶠ[𝓝 x]
      fun t : ℝ ↦ t ^ ((1 : ℝ) / 3) + ((3 * M - 2) / 6) * t ^ ((5 : ℝ) / 3) -
        ((3 * M + 4) / 6) * t ^ (-(1 : ℝ) / 3) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht using radialBiotFun_hCGNormalized_rpow M ht
  have h1 := HasDerivAt.rpow_const (p := (1 : ℝ) / 3) (hasDerivAt_id x) (Or.inl hx.ne')
  have h2 := (HasDerivAt.rpow_const (p := (5 : ℝ) / 3) (hasDerivAt_id x)
    (Or.inl hx.ne')).const_mul ((3 * M - 2) / 6)
  have h3 := (HasDerivAt.rpow_const (p := -(1 : ℝ) / 3) (hasDerivAt_id x)
    (Or.inl hx.ne')).const_mul ((3 * M + 4) / 6)
  refine (((h1.add h2).sub h3).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show (1 : ℝ) / 3 - 1 = -(2 : ℝ) / 3 by norm_num,
    show (5 : ℝ) / 3 - 1 = (2 : ℝ) / 3 by norm_num,
    show -(1 : ℝ) / 3 - 1 = -(4 : ℝ) / 3 by norm_num]
  have hr1 : x ^ (-(2 : ℝ) / 3) = (x ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hx.le]
  have hr2 : x ^ (-(4 : ℝ) / 3) = (x * x ^ ((1 : ℝ) / 3))⁻¹ := by
    have h43 : x * x ^ ((1 : ℝ) / 3) = x ^ ((4 : ℝ) / 3) := by
      simpa only [Real.rpow_one, show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] using
        (Real.rpow_add hx 1 ((1 : ℝ) / 3)).symm
    rw [h43, show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg hx.le]
  have hr3 : x ^ ((2 : ℝ) / 3) * (x * x ^ ((1 : ℝ) / 3)) = x ^ 2 := by
    calc x ^ ((2 : ℝ) / 3) * (x * x ^ ((1 : ℝ) / 3))
        = x * (x ^ ((2 : ℝ) / 3) * x ^ ((1 : ℝ) / 3)) := by ring
      _ = x * x ^ ((1 : ℝ)) := by
          rw [← Real.rpow_add hx]; norm_num
      _ = x ^ 2 := by rw [Real.rpow_one, sq]
  have hx13_ne : (x ^ ((1 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hx23_ne : (x ^ ((2 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  simp only [id_eq, one_mul]
  rw [hr1, hr2]
  field_simp [hx.ne', hx13_ne, hx23_ne]
  rw [← hr3]
  ring

/-- For `M > 2 / 3`, `radialBiotFun 1 (hCGNormalized M)` is differentiable on `(0, ∞)`. -/
theorem differentiableOn_radialBiotFun_hCGNormalized (M : ℝ) :
    DifferentiableOn ℝ (radialBiotFun 1 (hCGNormalized M)) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_radialBiotFun_hCGNormalized M hx).differentiableAt.differentiableWithinAt

/-- For `M > 2 / 3` and `x > 0`, `0 < deriv (radialBiotFun 1 (hCGNormalized M)) x`. -/
theorem deriv_radialBiotFun_hCGNormalized_pos {M : ℝ} (hM : 2 / 3 < M) {x : ℝ} (hx : 0 < x) :
    0 < deriv (radialBiotFun 1 (hCGNormalized M)) x := by
  rw [(hasDerivAt_radialBiotFun_hCGNormalized M hx).deriv]
  have h3M : 0 < 3 * M - 2 := by linarith
  have h3M4 : 0 < 3 * M + 4 := by linarith
  have hx13 : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx _
  have hx23 : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx _
  positivity

/-- As `x → 0⁺`, `radialBiotFun 1 (hCGNormalized M) x → -∞` when `M > 2 / 3`. -/
theorem tendsto_radialBiotFun_hCGNormalized_zero {M : ℝ} (hM : 2 / 3 < M) :
    Tendsto (radialBiotFun 1 (hCGNormalized M)) (𝓝[>] 0) atBot := by
  have h3M : 0 < 3 * M - 2 := by linarith
  have h3M4 : 0 < (3 * M + 4) / 6 := by linarith
  have hsub : Tendsto (fun x : ℝ ↦ (x ^ ((1 : ℝ) / 3))⁻¹) (𝓝[>] (0 : ℝ)) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ Real.rpow_pos_of_pos hx _⟩)
    simpa only [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3)
        (Or.inr (by norm_num))).continuousWithinAt.tendsto
  have hlt_inv : Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ) / 3)) (𝓝[>] (0 : ℝ)) atTop := by
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← Real.rpow_neg hx.le]; congr 1; ring
  refine Filter.tendsto_atBot.mpr fun b ↦ ?_
  set K := (1 + (3 * M - 2) / 6 - b) / ((3 * M + 4) / 6)
  filter_upwards [hlt_inv.eventually (Filter.eventually_ge_atTop K),
    Ioo_mem_nhdsGT zero_lt_one] with x hx_ge ⟨hx_pos, hx_lt⟩
  rw [radialBiotFun_hCGNormalized_rpow M hx_pos]
  have h1 : x ^ ((1 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hx_pos.le hx_lt.le (by norm_num)
  have h2 : x ^ ((5 : ℝ) / 3) ≤ 1 := Real.rpow_le_one hx_pos.le hx_lt.le (by norm_num)
  have hmul : 1 + (3 * M - 2) / 6 - b ≤ ((3 * M + 4) / 6) * x ^ (-(1 : ℝ) / 3) := by
    have := mul_le_mul_of_nonneg_left hx_ge h3M4.le
    rwa [mul_div_cancel₀ _ h3M4.ne'] at this
  nlinarith

/-- As `x → +∞`, `radialBiotFun 1 (hCGNormalized M) x → +∞` when `M > 2 / 3`. -/
theorem tendsto_radialBiotFun_hCGNormalized_atTop {M : ℝ} (hM : 2 / 3 < M) :
    Tendsto (radialBiotFun 1 (hCGNormalized M)) atTop atTop := by
  have h3M : 0 < (3 * M - 2) / 6 := by linarith
  have h3M4 : 0 < (3 * M + 4) / 6 := by linarith
  refine Filter.tendsto_atTop.mpr fun b ↦ ?_
  set K := (b + (3 * M + 4) / 6) / ((3 * M - 2) / 6)
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 3)).eventually
    (Filter.eventually_ge_atTop K), Filter.eventually_ge_atTop (1 : ℝ)] with x hx_ge hx_one
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_one
  rw [radialBiotFun_hCGNormalized_rpow M hx_pos]
  have h1 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx_pos.le _
  have h2 : x ^ (-(1 : ℝ) / 3) ≤ 1 := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hx_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hx_one (by norm_num))
  have hmul : b + (3 * M + 4) / 6 ≤ ((3 * M - 2) / 6) * x ^ ((5 : ℝ) / 3) := by
    have := mul_le_mul_of_nonneg_left hx_ge h3M.le
    rwa [mul_div_cancel₀ _ h3M.ne'] at this
  nlinarith

/-- Concrete benchmark witness at `M = 1, x = 1` distinguishing the exact vanishing value
`radialBiotFun 1 (hCGNormalized 1) 1 = 0` from the intermediate display formula in Section 6.1,
which evaluates to `11 / 12 ≠ 0`. -/
theorem radialBiotFun_hCGNormalized_discrepancy_at_one :
    radialBiotFun 1 (hCGNormalized 1) 1 = 0 ∧
      ((3 * (1 : ℝ) - 2) * (1 : ℝ) ^ ((2 : ℝ) / 3) * ((1 : ℝ) ^ 2 - 7)) / (72 * (1 : ℝ)) +
        (1 : ℝ) ^ ((1 : ℝ) / 3) = 11 / 12 := by
  rw [radialBiotFun_hCGNormalized 1 zero_lt_one]
  norm_num

end VolumetricRadialBiot

/-! ### Section 3: Radial Biot Stress Function `fBiot` and Unique Radial Solution Branch -/

section RadialBranch

/-- Radial Biot stress function `f_Biot(β) = ((3 M - 2) β^6 + 6 β^2 - 4 - 3 M) / (6 β)` in the
principal stretch `β > 0`. -/
noncomputable def fBiot (M β : ℝ) : ℝ :=
  ((3 * M - 2) * β ^ 6 + 6 * β ^ 2 - 4 - 3 * M) / (6 * β)

theorem fBiot_def (M β : ℝ) :
    fBiot M β = ((3 * M - 2) * β ^ 6 + 6 * β ^ 2 - 4 - 3 * M) / (6 * β) := rfl

@[grind =]
theorem fBiot_apply (M β : ℝ) :
    fBiot M β = ((3 * M - 2) * β ^ 6 + 6 * β ^ 2 - 4 - 3 * M) / (6 * β) := rfl

/-- At `β = 1`, `fBiot M 1 = 0` (stress-free reference configuration). -/
@[simp, grind =]
theorem fBiot_one (M : ℝ) : fBiot M 1 = 0 := by
  rw [fBiot_def]; ring

/-- For `β ≠ 0`, `fBiot M β` equals every component of `cgPrincipalBiot M ![β, β, β]`. -/
theorem fBiot_eq_cgPrincipalBiot_of_ne_zero (M : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    fBiot M β = cgPrincipalBiot M ![β, β, β] 0 := by
  rw [fBiot_def, cgPrincipalBiot_apply_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hβ]
  ring

/-- For `β > 0`, `fBiot M β = cgPrincipalBiot M ![β, β, β] 0`. -/
theorem fBiot_eq_cgPrincipalBiot (M : ℝ) {β : ℝ} (hβ : 0 < β) :
    fBiot M β = cgPrincipalBiot M ![β, β, β] 0 :=
  fBiot_eq_cgPrincipalBiot_of_ne_zero M hβ.ne'

/-- For `β > 0`, `fBiot M β` agrees with `radialStretchBiot 1 (hCGNormalized M) β` and
`radialBiotFun 1 (hCGNormalized M) (β ^ 3)`. -/
theorem fBiot_eq_radialStretchBiot (M : ℝ) {β : ℝ} (hβ : 0 < β) :
    fBiot M β = radialStretchBiot 1 (hCGNormalized M) β := by
  rw [fBiot_def, radialStretchBiot_apply, deriv_hCGNormalized M (pow_pos hβ 3), div_one, one_mul]
  field_simp [hβ.ne']
  ring

/-- Evaluation of `cgBiotStress M` on a positive radial stretch `β • 1`:
`cgBiotStress M (β • 1) = fBiot M β • 1`. -/
theorem cgBiotStress_smul_one (M : ℝ) {β : ℝ} (hβ : 0 < β) :
    cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      fBiot M β • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hpd : (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
    rw [show β • (1 : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal ![β, β, β] by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    exact Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> exact hβ
  rw [cgBiotStress_eq_neoHookeBiotStress M hpd, neoHookeBiotStress_smul_one 1 _ hβ,
    ← radialStretchBiot_apply, ← fBiot_eq_radialStretchBiot M hβ]

/-- Characterization of `cgBiotStress M (β • 1) = α • 1` via `fBiot M β = α` for `β > 0`. -/
theorem cgBiotStress_radial_iff (M : ℝ) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔ fBiot M β = α := by
  rw [cgBiotStress_smul_one M hβ]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
    congrFun (congrFun heq 0) 0

/-- Exact derivative of `fBiot M` at `β ≠ 0`:
`f_Biot'(β) = (5 * (3 M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 M) / (6 * β ^ 2)`. -/
theorem hasDerivAt_fBiot (M : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    HasDerivAt (fBiot M)
      ((5 * (3 * M - 2) * β ^ 6 + 6 * β ^ 2 + 4 + 3 * M) / (6 * β ^ 2)) β := by
  have hrew : ∀ t : ℝ, t ≠ 0 →
      fBiot M t = ((3 * M - 2) / 6) * t ^ 5 + t - ((4 + 3 * M) / 6) * t⁻¹ := fun t ht ↦ by
    rw [fBiot_def]; field_simp [ht]; ring
  have hev : fBiot M =ᶠ[𝓝 β]
      fun t : ℝ ↦ ((3 * M - 2) / 6) * t ^ 5 + t - ((4 + 3 * M) / 6) * t⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hβ] with t ht using hrew t ht
  have hd := ((((hasDerivAt_pow 5 β).const_mul ((3 * M - 2) / 6)).add (hasDerivAt_id β)).sub
    ((hasDerivAt_inv hβ).const_mul ((4 + 3 * M) / 6))).congr_of_eventuallyEq hev
  refine hd.congr_deriv ?_
  norm_num
  field_simp [hβ]
  ring

/-- For `M > 2 / 3`, `fBiot M` is continuous on `(0, ∞)`. -/
theorem continuousOn_fBiot (M : ℝ) : ContinuousOn (fBiot M) (Set.Ioi 0) :=
  fun _ hβ ↦ (hasDerivAt_fBiot M hβ.ne').continuousAt.continuousWithinAt

/-- For `M > 2 / 3`, `fBiot M` is strictly monotone increasing on `(0, ∞)`. -/
theorem strictMonoOn_fBiot {M : ℝ} (hM : 2 / 3 < M) :
    StrictMonoOn (fBiot M) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_fBiot M) fun β hβ ↦ ?_
  rw [interior_Ioi] at hβ
  have hβ_pos : 0 < β := hβ
  rw [(hasDerivAt_fBiot M hβ_pos.ne').deriv]
  have h3M : 0 < 3 * M - 2 := by linarith
  have h3M4 : 0 < 4 + 3 * M := by linarith
  positivity

/-- As `β → 0⁺`, `fBiot M β → -∞` when `M > 2 / 3`. -/
theorem tendsto_fBiot_zero {M : ℝ} (hM : 2 / 3 < M) :
    Tendsto (fBiot M) (𝓝[>] 0) atBot := by
  have hcube : Tendsto (fun β : ℝ ↦ β ^ 3) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Filter.eventually_of_mem self_mem_nhdsWithin fun β hβ ↦ pow_pos hβ 3⟩
    simpa using ((continuous_pow 3).continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
  refine ((tendsto_radialBiotFun_hCGNormalized_zero hM).comp hcube).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact (radialStretchBiot_eq_radialBiotFun_cube 1 (hCGNormalized M) hβ).symm.trans
    (fBiot_eq_radialStretchBiot M hβ).symm

/-- As `β → +∞`, `fBiot M β → +∞` when `M > 2 / 3`. -/
theorem tendsto_fBiot_atTop {M : ℝ} (hM : 2 / 3 < M) :
    Tendsto (fBiot M) atTop atTop := by
  have hcube : Tendsto (fun β : ℝ ↦ β ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
  refine ((tendsto_radialBiotFun_hCGNormalized_atTop hM).comp hcube).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (radialStretchBiot_eq_radialBiotFun_cube 1 (hCGNormalized M) hβ).symm.trans
    (fBiot_eq_radialStretchBiot M hβ).symm

/-- Sign characterizations of `fBiot M β` around the stress-free stretch `β = 1` for `M > 2 / 3`
and `β > 0`. -/
theorem fBiot_nonneg_iff {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) :
    0 ≤ fBiot M β ↔ 1 ≤ β := by
  rw [← fBiot_one M]
  exact (strictMonoOn_fBiot hM).le_iff_le zero_lt_one hβ

theorem fBiot_pos_iff {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) :
    0 < fBiot M β ↔ 1 < β := by
  rw [← fBiot_one M]
  exact (strictMonoOn_fBiot hM).lt_iff_lt zero_lt_one hβ

theorem fBiot_neg_iff {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) :
    fBiot M β < 0 ↔ β < 1 := by
  rw [← fBiot_one M]
  exact (strictMonoOn_fBiot hM).lt_iff_lt hβ zero_lt_one

/-- **Unique radial solution theorem (Proposition 6.1)**: for `M > 2 / 3` and every load `α ∈ ℝ`,
the radial Rivlin cube equation `cgBiotStress M (β • 1) = α • 1` has a unique positive stretch
solution `β > 0`. -/
theorem existsUnique_radial_cgBiotStress {M : ℝ} (hM : 2 / 3 < M) (α : ℝ) :
    ∃! β : ℝ, 0 < β ∧
      cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
        α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨_, _, hex⟩ := existsUnique_radial_of_deriv_pos
    (differentiableOn_radialBiotFun_hCGNormalized M)
    (fun _ hx ↦ deriv_radialBiotFun_hCGNormalized_pos hM hx)
    (tendsto_radialBiotFun_hCGNormalized_zero hM)
    (tendsto_radialBiotFun_hCGNormalized_atTop hM)
  obtain ⟨β, ⟨hβ, hβ_eq⟩, hβ_uniq⟩ := hex α
  have hconv : ∀ γ : ℝ, 0 < γ →
      (cgBiotStress M (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
          α • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
        neoHookeBiotStress 1 (hCGNormalized M) (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
          α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun γ hγ ↦ by
    have hdet : 0 < (γ • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det := by
      rw [det_smul, Fintype.card_fin, det_one, mul_one]; positivity
    rw [cgBiotStress_eq_neoHookeBiotStress_of_det_pos M hdet]
  exact ⟨β, ⟨hβ, (hconv β hβ).mpr hβ_eq⟩, fun γ ⟨hγ, hγ_eq⟩ ↦
    hβ_uniq γ ⟨hγ, (hconv γ hγ).mp hγ_eq⟩⟩

/-- For `M > 2 / 3`, `fBiot M` maps `(0, ∞)` surjectively onto `ℝ`. -/
theorem surjOn_fBiot {M : ℝ} (hM : 2 / 3 < M) :
    Set.SurjOn (fBiot M) (Set.Ioi 0) Set.univ := by
  intro α _
  obtain ⟨β, ⟨hβ, hβ_eq⟩, _⟩ := existsUnique_radial_cgBiotStress hM α
  exact ⟨β, hβ, (cgBiotStress_radial_iff M hβ α).mp hβ_eq⟩

/-- Unique positive radial stretch solution `β^+(α)` to `cgBiotStress M (β • 1) = α • 1` for
`M > 2 / 3`, defaulted to `1` for `M ≤ 2 / 3`. -/
noncomputable def radialStretchSol (M α : ℝ) : ℝ :=
  if hM : 2 / 3 < M then (existsUnique_radial_cgBiotStress hM α).exists.choose else 1

theorem radialStretchSol_def (M α : ℝ) :
    radialStretchSol M α =
      if hM : 2 / 3 < M then (existsUnique_radial_cgBiotStress hM α).exists.choose else 1 := rfl

/-- `radialStretchSol M α` is strictly positive for all `M` and `α`. -/
theorem radialStretchSol_pos (M α : ℝ) : 0 < radialStretchSol M α := by
  rw [radialStretchSol_def]; split_ifs with hM
  · exact (existsUnique_radial_cgBiotStress hM α).exists.choose_spec.1
  · exact zero_lt_one

/-- For `M > 2 / 3`, `cgBiotStress M (radialStretchSol M α • 1) = α • 1`. -/
theorem cgBiotStress_radialStretchSol {M : ℝ} (hM : 2 / 3 < M) (α : ℝ) :
    cgBiotStress M (radialStretchSol M α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      α • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [radialStretchSol_def, dite_eq_left hM]
  exact (existsUnique_radial_cgBiotStress hM α).exists.choose_spec.2

/-- For `M > 2 / 3`, `fBiot M (radialStretchSol M α) = α`. -/
@[simp, grind =]
theorem fBiot_radialStretchSol {M : ℝ} (hM : 2 / 3 < M) (α : ℝ) :
    fBiot M (radialStretchSol M α) = α :=
  (cgBiotStress_radial_iff M (radialStretchSol_pos M α) α).mp (cgBiotStress_radialStretchSol hM α)

/-- Uniqueness of `radialStretchSol M α`: for `M > 2 / 3` and `β > 0`, `fBiot M β = α` iff
`β = radialStretchSol M α`. -/
theorem radialStretchSol_eq_iff {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    radialStretchSol M α = β ↔ fBiot M β = α := by
  refine ⟨fun h ↦ h ▸ fBiot_radialStretchSol hM α, fun h ↦ ?_⟩
  exact (strictMonoOn_fBiot hM).injOn (radialStretchSol_pos M α) hβ
    ((fBiot_radialStretchSol hM α).trans h.symm)

/-- Left-inverse identity `radialStretchSol M (fBiot M β) = β` for `M > 2 / 3` and `β > 0`. -/
@[simp, grind =]
theorem radialStretchSol_fBiot {M : ℝ} (hM : 2 / 3 < M) {β : ℝ} (hβ : 0 < β) :
    radialStretchSol M (fBiot M β) = β :=
  (radialStretchSol_eq_iff hM hβ (fBiot M β)).mpr rfl

/-- Uniqueness on the matrix radial equation: if `β > 0` and `cgBiotStress M (β • 1) = α • 1`,
then `β = radialStretchSol M α`. -/
theorem radialStretchSol_unique {M : ℝ} (hM : 2 / 3 < M) {β α : ℝ} (hβ : 0 < β)
    (heq : cgBiotStress M (β • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      α • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    β = radialStretchSol M α :=
  ((radialStretchSol_eq_iff hM hβ α).mpr ((cgBiotStress_radial_iff M hβ α).mp heq)).symm

/-- At zero dead load `α = 0`, `radialStretchSol M 0 = 1`. -/
@[simp, grind =]
theorem radialStretchSol_zero (M : ℝ) : radialStretchSol M 0 = 1 := by
  by_cases hM : 2 / 3 < M
  · exact (radialStretchSol_eq_iff hM zero_lt_one 0).mpr (fBiot_one M)
  · simp [radialStretchSol_def, hM]

/-- For `M > 2 / 3`, `α ↦ radialStretchSol M α` is strictly monotone increasing on `ℝ`. -/
theorem strictMono_radialStretchSol {M : ℝ} (hM : 2 / 3 < M) :
    StrictMono (radialStretchSol M) := by
  intro α₁ α₂ hlt
  by_contra hge
  push Not at hge
  have hle : fBiot M (radialStretchSol M α₂) ≤ fBiot M (radialStretchSol M α₁) :=
    (strictMonoOn_fBiot hM).monotoneOn (radialStretchSol_pos M α₂) (radialStretchSol_pos M α₁) hge
  rw [fBiot_radialStretchSol hM, fBiot_radialStretchSol hM] at hle
  linarith

/-- For `M > 2 / 3`, `α ↦ radialStretchSol M α` is continuous on `ℝ`. -/
theorem continuous_radialStretchSol {M : ℝ} (hM : 2 / 3 < M) :
    Continuous (radialStretchSol M) := by
  rw [continuous_iff_continuousAt]
  intro α
  refine ((strictMono_radialStretchSol hM).strictMonoOn Set.univ).continuousAt_of_exists_between
    Filter.univ_mem ?_ ?_
  · intro b hb
    by_cases hb0 : b ≤ 0
    · set c := radialStretchSol M α / 2
      have hc : 0 < c := half_pos (radialStretchSol_pos M α)
      have hc_lt : c < radialStretchSol M α := half_lt_self (radialStretchSol_pos M α)
      refine ⟨fBiot M c, trivial, ?_, ?_⟩
      · rw [radialStretchSol_fBiot hM hc]; linarith
      · rw [radialStretchSol_fBiot hM hc]; exact hc_lt
    · push Not at hb0
      refine ⟨fBiot M b, trivial, ?_, ?_⟩
      · rw [radialStretchSol_fBiot hM hb0]
      · rw [radialStretchSol_fBiot hM hb0]; exact hb
  · intro b hb
    have hb0 : 0 < b := (radialStretchSol_pos M α).trans hb
    refine ⟨fBiot M b, trivial, ?_, ?_⟩
    · rw [radialStretchSol_fBiot hM hb0]; exact hb
    · rw [radialStretchSol_fBiot hM hb0]

/-- Extension characterization: for `M > 2 / 3`, `1 ≤ radialStretchSol M α ↔ 0 ≤ α`. -/
theorem one_le_radialStretchSol_iff {M : ℝ} (hM : 2 / 3 < M) (α : ℝ) :
    1 ≤ radialStretchSol M α ↔ 0 ≤ α := by
  rw [← radialStretchSol_zero M]
  exact (strictMono_radialStretchSol hM).le_iff_le

/-- Critical dead load `α*(M) = fBiot M (critRadialStretch M)` at the radial bifurcation stretch. -/
noncomputable def critLoad (M : ℝ) : ℝ := fBiot M (critRadialStretch M)

theorem critLoad_def (M : ℝ) : critLoad M = fBiot M (critRadialStretch M) := rfl

/-- Exact simplified formula `critLoad M = 2 * critRadialStretch M` at the radial bifurcation
stretch. -/
theorem critLoad_eq_two_mul_critRadialStretch {M : ℝ} (hM : 2 / 3 < M) :
    critLoad M = 2 * critRadialStretch M := by
  rw [critLoad_def, fBiot_def]
  set r := critRadialStretch M
  have hr : 0 < r := critRadialStretch_pos M
  have hcrit : critPoly M (r ^ 2) = 0 := critPoly_critRadialStretch_sq hM
  rw [critPoly_def] at hcrit
  field_simp [hr.ne']
  linarith [show (r ^ 2) ^ 3 = r ^ 6 by ring]

/-- For `M > 2 / 3`, `2 < critLoad M` and in particular `0 < critLoad M`. -/
theorem critLoad_pos {M : ℝ} (hM : 2 / 3 < M) : 0 < critLoad M := by
  rw [critLoad_eq_two_mul_critRadialStretch hM]
  linarith [one_lt_critRadialStretch hM]

/-- At `critLoad M`, the unique radial stretch solution is `critRadialStretch M`. -/
@[simp, grind =]
theorem radialStretchSol_critLoad {M : ℝ} (hM : 2 / 3 < M) :
    radialStretchSol M (critLoad M) = critRadialStretch M :=
  radialStretchSol_fBiot hM (critRadialStretch_pos M)

/-- Subcritical load equivalence: for `M > 2 / 3`, `radialStretchSol M α < critRadialStretch M ↔
α < critLoad M`. -/
theorem radialStretchSol_lt_critRadialStretch_iff {M : ℝ} (hM : 2 / 3 < M) (α : ℝ) :
    radialStretchSol M α < critRadialStretch M ↔ α < critLoad M := by
  conv_lhs => rw [← radialStretchSol_critLoad hM]
  exact (strictMono_radialStretchSol hM).lt_iff_lt

end RadialBranch

end Papers.arxiv_2408_03821
