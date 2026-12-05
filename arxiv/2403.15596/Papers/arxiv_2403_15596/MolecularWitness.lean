module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Karnamohit
   Ranka, Christine M. Isborn, "Incorporating memory into propagation of 1-electron reduced
   density matrices", arXiv:2403.15596, https://arxiv.org/abs/2403.15596, DOI:
   https://doi.org/10.1063/5.0223327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2403_15596.HermitianBasis
public import Papers.arxiv_2403_15596.OneElectron
public import Papers.arxiv_2403_15596.ReducedDensity
public import Papers.arxiv_2403_15596.SlaterOrbitals
public import Papers.arxiv_2403_15596.SuperoperatorSchur
public import Papers.arxiv_2403_15596.TdciPropagation
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete 3D Gaussian–Hermite Two-Electron Molecular Witness

This module constructs a non-degenerate two-electron (`N = 2`), two-orbital (`K = 2`), four-state
(`N_C = 4`) TDCI molecular system on the genuine spatial domain `EuclideanSpace ℝ (Fin 3)` with
Lebesgue measure `volume` and spin space `(Fin 2, Measure.count)`, jointly satisfying the full
stack of hypotheses in `SlaterOrbitals`, `ReducedDensity`, `HermitianBasis`, `TdciPropagation`,
`SuperoperatorSchur`, and `OneElectron`, proved under standard Lean axioms:

1. **Spatial 3D Gaussian–Hermite orbitals (`IsOrthonormalL2` on `EuclideanSpace ℝ (Fin 3)`)**:
   3D separable Hermite atomic orbitals `hermiteOrbital3D`, rotated by a non-identity unitary MO
   matrix `witnessMOUnit` (`!![3/5, 4/5; -4/5, 3/5]`), plus orthonormal spin functions on
   `(Fin 2, Measure.count)`.
2. **Two-electron paired CI basis (`N_C = 4`)**:
   non-identity unitary CI coefficient matrix `witnessCIUnit` mixing configurations `0` and `3`,
   yielding `IsOrthonormalL2` of `ciBasisFn`, exact `rdmMatrix = rdmOfP` evaluation, and constant
   trace `= 2`.
3. **Time-dependent symmetry-preserving TDCI propagation (`tdciHamiltonian`)**:
   with diagonal `witnessH0`, non-commuting dipole matrix `witnessMdip`, cosine external field
   `witnessField`, and time step `Δt = π / 2`, state `1` remains identically zero (`a_1(s) = 0`),
   the reduced matrix `M''` at `t = 2, l = 2, k = 1` achieves full column rank
   `8 = 4 * 4 - 1 - 7`, and `qpropsymm_exact`, `qpropsymmAffineMap_preserves_constraints`,
   `tdciDelayOrbit_eq_of_qpropsymm`, `rdmRMSE_tdciDelayOrbit_eq_zero`, and
   `rdmMAE_tdciDelayOrbit_eq_zero` instantiate jointly with concrete zero error.
4. **Non-unitary 1RDM spectral obstruction & memoryless 1-electron specialization**:
   `(witnessQTrue 1).charpoly ≠ (witnessQTrue 0).charpoly` (no LvN generator exists between
   `witnessQTrue 0` and `witnessQTrue 1`), together with concrete instantiation of
   `oneElectron_qprop_memoryless_sto3g` on the 3D spatial orbitals.

## Main declarations

- `Papers.arxiv_2403_15596.hermiteOrbital3D`,
  `Papers.arxiv_2403_15596.hermiteOrbital3D_isOrthonormalL2`
- `Papers.arxiv_2403_15596.witnessMOUnit`,
  `Papers.arxiv_2403_15596.witnessSpinAlpha`,
  `Papers.arxiv_2403_15596.witnessSpinBeta`,
  `Papers.arxiv_2403_15596.witnessCIUnit`,
  `Papers.arxiv_2403_15596.witnessCI_isOrthonormalL2`,
  `Papers.arxiv_2403_15596.witness_rdmMatrix_trace_eq`
- `Papers.arxiv_2403_15596.witnessH0`, `Papers.arxiv_2403_15596.witnessMdip`,
  `Papers.arxiv_2403_15596.witnessField`, `Papers.arxiv_2403_15596.witnessZeroPattern`,
  `Papers.arxiv_2403_15596.witnessZeroReducedMatrix_rank`,
  `Papers.arxiv_2403_15596.molecular_witness_joint_qpropsymm`
- `Papers.arxiv_2403_15596.witness_rdm_spectral_obstruction`,
  `Papers.arxiv_2403_15596.witness_oneElectron_memoryless`

## Source correspondence

- Joint non-vacuity instantiation of Definitions 1–6 (`defn:spinorbitals`, `eqn:slater`,
  `eqn:CIbasis`, `eqn:rdmdef`), Theorem 1 (`constanttrace`), Proposition 5–6 (`identzero`,
  `Qpropsymm`), Section 5 (`eqn:RMSE`, `eqn:MAE`, `fig:heh+_sto-3g_td_coeffs`), Section 1.2
  (`eqn:lvn0`), and Appendix C (`eqn:memorylessprop`), using the repaired `p₀ ∉ pat.zeroDiag` and
  conjugate-paired `HermitianZeroPattern` from Proposition 5.
-/

public section

open MeasureTheory
open scoped Matrix ComplexOrder Kronecker

namespace Papers.arxiv_2403_15596

/-! ### 1. Genuine 3D Spatial Orbitals, Spin Basis, and Two-Electron CI Basis -/

section SpatialAndCI

/-- Separable 3D spatial Gaussian–Hermite atomic orbital indexed by `idx : ι → Fin 3 → ℕ` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def hermiteOrbital3D {ι : Type*} (idx : ι → Fin 3 → ℕ) (k : ι)
    (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∏ i : Fin 3, (TauCeti.hermiteFunction (idx k i) (r i) : ℂ)

theorem hermiteOrbital3D_def {ι : Type*} (idx : ι → Fin 3 → ℕ) (k : ι)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hermiteOrbital3D idx k r = ∏ i : Fin 3, (TauCeti.hermiteFunction (idx k i) (r i) : ℂ) := by
  rfl

@[simp, grind =] theorem hermiteOrbital3D_apply {ι : Type*} (idx : ι → Fin 3 → ℕ) (k : ι)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hermiteOrbital3D idx k r = ∏ i : Fin 3, (TauCeti.hermiteFunction (idx k i) (r i) : ℂ) := by
  rfl

private lemma memLp_hermite_complex (n : ℕ) :
    MemLp (fun x : ℝ ↦ (TauCeti.hermiteFunction n x : ℂ)) 2 (volume : Measure ℝ) := by
  have h := TauCeti.memLp_two_algebraMap_hermiteFunction (𝕜 := ℂ) n
  rwa [Complex.coe_algebraMap] at h

private lemma memLp_hermiteProd_pi (m : Fin 3 → ℕ) :
    MemLp (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (TauCeti.hermiteFunction (m i) (x i) : ℂ))
      2 (volume : Measure (Fin 3 → ℝ)) := by
  have hae : ∀ i : Fin 3, AEStronglyMeasurable
      (fun x : Fin 3 → ℝ ↦ (TauCeti.hermiteFunction (m i) (x i) : ℂ)) volume := fun i ↦ by
    have hcont : Continuous fun x : Fin 3 → ℝ ↦ (TauCeti.hermiteFunction (m i) (x i) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((TauCeti.continuous_hermiteFunction (m i)).comp (continuous_apply i))
    exact hcont.aestronglyMeasurable
  have hprod_ae' : AEStronglyMeasurable
      (∏ i : Fin 3, fun x : Fin 3 → ℝ ↦ (TauCeti.hermiteFunction (m i) (x i) : ℂ)) volume :=
    Finset.aestronglyMeasurable_prod Finset.univ fun i _ ↦ hae i
  have hprod_ae : AEStronglyMeasurable
      (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (TauCeti.hermiteFunction (m i) (x i) : ℂ)) volume := by
    convert hprod_ae' using 1; ext x; simp
  rw [memLp_two_iff_integrable_sq_norm hprod_ae]
  have hnorm : (fun x : Fin 3 → ℝ ↦
      ‖∏ i : Fin 3, (TauCeti.hermiteFunction (m i) (x i) : ℂ)‖ ^ 2) =
      fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, ‖(TauCeti.hermiteFunction (m i) (x i) : ℂ)‖ ^ 2 := by
    ext x; rw [norm_prod, ← Finset.prod_pow]
  rw [hnorm, MeasureTheory.volume_pi]
  exact Integrable.fintype_prod (f := fun i x ↦ ‖(TauCeti.hermiteFunction (m i) x : ℂ)‖ ^ 2)
    fun i ↦ (memLp_two_iff_integrable_sq_norm
      (memLp_hermite_complex (m i)).aestronglyMeasurable).mp (memLp_hermite_complex (m i))

/-- Any collection of 3D Gaussian–Hermite atomic orbitals with injective multi-indices is
$L^2$-orthonormal on `(EuclideanSpace ℝ (Fin 3), volume)`. -/
theorem hermiteOrbital3D_isOrthonormalL2 {ι : Type*} [DecidableEq ι]
    {idx : ι → Fin 3 → ℕ} (hidx : Function.Injective idx) :
    IsOrthonormalL2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (hermiteOrbital3D idx) := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [isOrthonormalL2_iff]
  refine ⟨fun k ↦ ?_, fun k l ↦ ?_⟩
  · have hcomp : hermiteOrbital3D idx k =
        (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, (TauCeti.hermiteFunction (idx k i) (x i) : ℂ)) ∘
          ⇑(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm := by
      ext r; rfl
    rw [hcomp]
    exact (memLp_hermiteProd_pi (idx k)).comp_measurePreserving hmp
  · have hfn : (fun r : EuclideanSpace ℝ (Fin 3) ↦
        star (hermiteOrbital3D idx k r) * hermiteOrbital3D idx l r) =
        fun r ↦ (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3,
          ((TauCeti.hermiteFunction (idx k i) (x i) *
            TauCeti.hermiteFunction (idx l i) (x i) : ℝ) : ℂ))
          ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm r) := by
      ext r
      simp only [hermiteOrbital3D_apply, star_prod, Complex.star_def,
        Complex.conj_ofReal, ← Finset.prod_mul_distrib, Complex.ofReal_mul]
      rfl
    rw [hfn, hmp.integral_comp'
        (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3,
          ((TauCeti.hermiteFunction (idx k i) (x i) *
            TauCeti.hermiteFunction (idx l i) (x i) : ℝ) : ℂ)),
      MeasureTheory.integral_fintype_prod_volume_eq_prod (𝕜 := ℂ) (E := fun _ ↦ ℝ)
        (fun i x ↦ ((TauCeti.hermiteFunction (idx k i) x *
          TauCeti.hermiteFunction (idx l i) x : ℝ) : ℂ))]
    have hcoord : ∀ i : Fin 3,
        (∫ x : ℝ, ((TauCeti.hermiteFunction (idx k i) x *
          TauCeti.hermiteFunction (idx l i) x : ℝ) : ℂ)) =
          if idx k i = idx l i then 1 else 0 := fun i ↦ by
      rw [integral_complex_ofReal, TauCeti.integral_hermiteFunction_mul_hermiteFunction]
      split_ifs <;> simp
    simp_rw [hcoord]
    by_cases hkl : k = l
    · subst hkl; simp
    · have hne : ∃ i : Fin 3, idx k i ≠ idx l i := by
        by_contra h
        push Not at h
        exact hkl (hidx (funext h))
      obtain ⟨i₀, hi₀⟩ := hne
      rw [ite_eq_right_iff.mpr (fun heq ↦ (hkl heq).elim)]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Standard 2-orbital quantum-number map on `Fin 2`: `(0, 0, 0)` and `(1, 0, 0)`. -/
def witnessOrbitalIdx : Fin 2 → Fin 3 → ℕ
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]

theorem witnessOrbitalIdx_injective : Function.Injective witnessOrbitalIdx := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [witnessOrbitalIdx] at h ⊢

/-- Atomic orbitals `f₀, f₁` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def witnessAtomicOrbitals : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℂ :=
  hermiteOrbital3D witnessOrbitalIdx

theorem witnessAtomicOrbitals_isOrthonormalL2 :
    IsOrthonormalL2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) witnessAtomicOrbitals :=
  hermiteOrbital3D_isOrthonormalL2 witnessOrbitalIdx_injective

/-- Non-identity orthogonal MO coefficient matrix `Y = !![3/5, 4/5; -4/5, 3/5]`. -/
noncomputable def witnessMOUnit : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 / 5 : ℂ), 4 / 5; -4 / 5, 3 / 5]

theorem witnessMOUnit_mem_unitaryGroup : witnessMOUnit ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessMOUnit, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_neg, map_ofNat] <;>
    norm_num

/-- Non-trivial molecular orbitals `φ = molecularOrbital 2 witnessMOUnit witnessAtomicOrbitals`. -/
noncomputable def witnessMolecularOrbitals : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℂ :=
  molecularOrbital 2 witnessMOUnit witnessAtomicOrbitals

theorem witnessMolecularOrbitals_isOrthonormalL2 :
    IsOrthonormalL2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) witnessMolecularOrbitals :=
  molecularOrbital_isOrthonormalL2_of_unitary witnessMOUnit
    witnessAtomicOrbitals_isOrthonormalL2 witnessMOUnit_mem_unitaryGroup

/-- Spin-up function `α(0) = 1, α(1) = 0` on `(Fin 2, Measure.count)`. -/
def witnessSpinAlpha : Fin 2 → ℂ
  | 0 => 1
  | 1 => 0

/-- Spin-down function `β(0) = 0, β(1) = 1` on `(Fin 2, Measure.count)`. -/
def witnessSpinBeta : Fin 2 → ℂ
  | 0 => 0
  | 1 => 1

theorem witnessSpinBasis : IsSpinBasis (Measure.count : Measure (Fin 2)) witnessSpinAlpha
    witnessSpinBeta := by
  have hml : ∀ g : Fin 2 → ℂ, MemLp g 2 (Measure.count : Measure (Fin 2)) := fun _ ↦
    (memLp_two_iff_integrable_sq_norm StronglyMeasurable.of_discrete.aestronglyMeasurable).mpr
      Integrable.of_finite
  rw [isSpinBasis_iff]
  refine ⟨hml _, hml _, ?_, ?_, ?_, ?_⟩ <;>
    rw [integral_count, Fin.sum_univ_two] <;> simp [witnessSpinAlpha, witnessSpinBeta]

/-- Paired opposite-spin Slater embeddings `ι q` for `q : Fin 4`. -/
def witnessSlaterEmb : Fin 4 → (Fin 2 ↪ Fin (2 * 2)) :=
  fun q ↦ pairedDetEmb ((pairedDetIdx 2).symm q)

theorem witnessSlaterEmb_range_ne {q q' : Fin 4} (hqq' : q ≠ q') :
    Set.range (witnessSlaterEmb q) ≠ Set.range (witnessSlaterEmb q') :=
  pairedDetEmb_flat_range_ne hqq'

/-- Non-identity orthogonal CI matrix mixing determinants `0` and `3`. -/
noncomputable def witnessCIUnit : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(3 / 5 : ℂ), 0, 0, 4 / 5;
     0, 1, 0, 0;
     0, 0, 1, 0;
     -4 / 5, 0, 0, 3 / 5]

theorem witnessCIUnit_mem_unitaryGroup : witnessCIUnit ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessCIUnit, Matrix.mul_apply, Fin.sum_univ_four, map_div₀, map_neg, map_ofNat] <;>
    norm_num

/-- Resulting two-electron CI basis wave functions on `Fin 2 → EuclideanSpace ℝ (Fin 3) × Fin 2`. -/
noncomputable def witnessCIBasis :
    Fin 4 → (Fin 2 → EuclideanSpace ℝ (Fin 3) × Fin 2) → ℂ :=
  ciBasisFn (spinOrbital witnessMolecularOrbitals witnessSpinAlpha witnessSpinBeta)
    witnessSlaterEmb witnessCIUnit

theorem witnessCI_isOrthonormalL2 :
    IsOrthonormalL2 (elecProdMeasure (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (Measure.count : Measure (Fin 2)) 2) witnessCIBasis := by
  have hY : witnessMOUnit * witnessMOUnitᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp witnessMOUnit_mem_unitaryGroup
  exact ciBasisFn_spinOrbital_molecularOrbital_isOrthonormalL2
    witnessAtomicOrbitals_isOrthonormalL2 hY
    witnessSpinBasis (fun _ _ h ↦ witnessSlaterEmb_range_ne h) witnessCIUnit_mem_unitaryGroup

/-- Joint instantiation of `rdmMatrix_eq_rdmOfP_ciBasisFn` and `rdmMatrix_trace_eq` (`= 2`) on the
3D Gaussian–Hermite two-electron system. -/
theorem witness_rdmMatrix_trace_eq {a : Fin 4 → ℂ} (ha : star a ⬝ᵥ a = 1) :
    let μR : Measure (EuclideanSpace ℝ (Fin 3)) := volume
    let μS : Measure (Fin 2) := Measure.count
    let B := bTensor μR μS witnessCIBasis witnessMolecularOrbitals
    rdmMatrix μR μS (ciWavefn witnessCIBasis a) witnessMolecularOrbitals =
        rdmOfP B (fullDensityMatrix a) ∧
      (rdmMatrix μR μS (ciWavefn witnessCIBasis a) witnessMolecularOrbitals).trace = 2 := by
  refine ⟨?_, ?_⟩
  · simpa only [witnessCIBasis, fullDensityMatrix_def] using
      rdmMatrix_eq_rdmOfP_ciBasisFn witnessMolecularOrbitals_isOrthonormalL2 witnessSpinBasis
        witnessSlaterEmb witnessCIUnit a
  · exact rdmMatrix_trace_eq witnessMolecularOrbitals_isOrthonormalL2 witnessSpinBasis
      (fun _ _ h ↦ witnessSlaterEmb_range_ne h) witnessCIUnit_mem_unitaryGroup ha

end SpatialAndCI

/-! ### 2. Explicit TDCI Dynamics, Zero Pattern, and Full Column Rank of `M''` -/

section WitnessDynamics

/-- Diagonal core Hamiltonian `H₀ = diag(0, 0, 1, 2)` (Section 5.1). -/
def witnessH0 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(0 : ℂ), 0, 1, 2]

/-- Symmetric orthogonal eigenvector matrix `V₃` on CI subspace `{0, 2, 3}` leaving state `1`
invariant. -/
noncomputable def witnessV3 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(2 / 3 : ℂ), 0, 2 / 3, -1 / 3;
     0, 1, 0, 0;
     2 / 3, 0, -1 / 3, 2 / 3;
     -1 / 3, 0, 2 / 3, 2 / 3]

private noncomputable def witnessH1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(11 / 9 : ℂ), 0, -10 / 9, 2 / 9;
     0, 0, 0, 0;
     -10 / 9, 0, 14 / 9, 8 / 9;
     2 / 9, 0, 8 / 9, 20 / 9]

/-- Hermitian dipole moment matrix `M_dip = 2 (H₁ - H₀)` leaving state `1` decoupled. -/
noncomputable def witnessMdip : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(22 / 9 : ℂ), 0, -20 / 9, 4 / 9;
     0, 0, 0, 0;
     -20 / 9, 0, 10 / 9, 16 / 9;
     4 / 9, 0, 16 / 9, 4 / 9]

/-- External cosine pulse field `f(t) = (1 / 2) cos t`, matching Section 5 with `A = 1/2, ω = 1`. -/
noncomputable def witnessField (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.cos t

/-- Discrete TDCI Hamiltonian `H(s) = witnessH0 + witnessField (s * π / 2) • witnessMdip`. -/
noncomputable def witnessHam (s : ℕ) : Matrix (Fin 4) (Fin 4) ℂ :=
  tdciHamiltonian witnessH0 witnessMdip witnessField ((s : ℝ) * (Real.pi / 2))

theorem witnessH0_isHermitian : witnessH0.IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext i; fin_cases i <;> simp

theorem witnessMdip_isHermitian : witnessMdip.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [witnessMdip, Matrix.conjTranspose_apply]

theorem witnessHam_isHermitian (s : ℕ) : (witnessHam s).IsHermitian :=
  tdciHamiltonian_isHermitian witnessH0_isHermitian witnessMdip_isHermitian _ _

private lemma witnessV3_sq : witnessV3 * witnessV3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessV3, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witnessV3_hermitian : witnessV3ᴴ = witnessV3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessV3, Matrix.conjTranspose_apply]

private lemma witnessV3_isUnit : IsUnit witnessV3 :=
  ⟨⟨witnessV3, witnessV3, witnessV3_sq, witnessV3_sq⟩, rfl⟩

private lemma witnessH1_eq_conj :
    witnessH1 = witnessV3 * Matrix.diagonal ![(0 : ℂ), 0, 2, 3] * witnessV3⁻¹ := by
  have hinv : witnessV3⁻¹ = witnessV3 := Matrix.inv_eq_right_inv witnessV3_sq
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessH1, witnessV3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    norm_num

private lemma witnessHam_zero : witnessHam 0 = witnessH1 := by
  simp only [witnessHam, tdciHamiltonian_def, witnessField, Nat.cast_zero, zero_mul,
    Real.cos_zero, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessH0, witnessMdip, witnessH1] <;> norm_num

private lemma witnessHam_one : witnessHam 1 = witnessH0 := by
  simp only [witnessHam, tdciHamiltonian_def, witnessField, Nat.cast_one, one_mul,
    Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, zero_smul, add_zero]

private lemma witnessHam_row_one (s : ℕ) (j : Fin 4) : witnessHam s 1 j = 0 := by
  fin_cases j <;> simp [witnessHam, tdciHamiltonian_apply, witnessH0, witnessMdip]

private lemma exp_diag_witnessH0 :
    NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessH0) =
      Matrix.diagonal ![(1 : ℂ), 1, -Complex.I, -1] := by
  have hsm : (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessH0 =
      Matrix.diagonal ![0, 0, -↑Real.pi / 2 * Complex.I, -(↑Real.pi * Complex.I)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessH0] <;> ring
  rw [hsm, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_zero, Complex.exp_neg_pi_div_two_mul_I, Complex.exp_neg_pi_mul_I]

private lemma exp_witnessH1 :
    NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessH1) =
      witnessV3 * Matrix.diagonal ![(1 : ℂ), 1, -1, Complex.I] * witnessV3 := by
  have hinv : witnessV3⁻¹ = witnessV3 := Matrix.inv_eq_right_inv witnessV3_sq
  have hsm : (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessH1 =
      witnessV3 * Matrix.diagonal ![0, 0, -(↑Real.pi * Complex.I),
        -(↑Real.pi * Complex.I) + (-↑Real.pi / 2 * Complex.I)] * witnessV3⁻¹ := by
    rw [witnessH1_eq_conj, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [hsm, Matrix.exp_conj witnessV3 _ witnessV3_isUnit, Matrix.exp_diagonal, hinv]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, ← Complex.exp_eq_exp_ℂ,
    Complex.exp_zero, Complex.exp_neg_pi_mul_I, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]

private lemma exp_neg_I_witnessHam_zero_row_one :
    ∀ s : ℕ, ∀ j : Fin 4,
      (NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s)) 1 j =
        if j = 1 then 1 else 0 := by
  intro s
  have hpow : ∀ k : ℕ, ∀ j : Fin 4,
      (((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s) ^ k) 1 j =
        if j = 1 then if k = 0 then 1 else 0 else 0 := by
    intro k
    induction k with
    | zero => intro j; fin_cases j <;> simp
    | succ k _ =>
      intro j
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_four]
      simp only [Matrix.smul_apply, smul_eq_mul, witnessHam_row_one, mul_zero, zero_mul, add_zero]
      fin_cases j <;> simp
  intro j
  have hdiag : (NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s)) 1 j =
      (NormedSpace.exp (0 : Matrix (Fin 4) (Fin 4) ℂ)) 1 j := by
    refine Matrix.exp_apply_eq_of_forall_pow_apply_eq _ 0 1 j 1 j fun k ↦ ?_
    rw [hpow k j]
    cases k with
    | zero => fin_cases j <;> simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [hdiag, NormedSpace.exp_zero]
  fin_cases j <;> simp [Matrix.one_apply]

/-- Explicit TDCI coefficient trajectory initialized at `a(0) = e₀` (Hartree–Fock state) and
propagated with `Δt = π / 2` under `witnessHam`. -/
noncomputable def witnessWavefnCoeffs : ℕ → Fin 4 → ℂ
  | 0 => ![1, 0, 0, 0]
  | s + 1 =>
    NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s) *ᵥ
      witnessWavefnCoeffs s

@[simp] theorem witnessWavefnCoeffs_zero : witnessWavefnCoeffs 0 = ![1, 0, 0, 0] := by rfl

theorem witnessWavefnCoeffs_succ (s : ℕ) :
    witnessWavefnCoeffs (s + 1) =
      NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s) *ᵥ
        witnessWavefnCoeffs s := by rfl

/-- Matching Figure 1 (`fig:heh+_sto-3g_td_coeffs`), coefficient `a₁(s)` vanishes identically at
every discrete time step `s`. -/
theorem witnessWavefnCoeffs_one_eq_zero (s : ℕ) : witnessWavefnCoeffs s 1 = 0 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [witnessWavefnCoeffs_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    simp_rw [exp_neg_I_witnessHam_zero_row_one s]
    simp [ih]

/-- Zero pattern encoding `P_{1,j} = P_{j,1} = 0` for all `j` (`a₁ ≡ 0`, Section 4.4). -/
def witnessZeroPattern : HermitianZeroPattern 4 where
  zeroDiag := {1}
  zeroOff := {⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩}

theorem witnessZeroPattern_numZeroEntries : witnessZeroPattern.numZeroEntries = 7 := by
  rw [HermitianZeroPattern.numZeroEntries_def]
  have h1 : ({(1 : Fin 4)} : Finset (Fin 4)).card = 1 := Finset.card_singleton 1
  have h2 : ({⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩} :
      Finset (UpperTriPair 4)).card = 3 := by decide
  change ({(1 : Fin 4)} : Finset (Fin 4)).card +
      2 * ({⟨(0, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩} :
        Finset (UpperTriPair 4)).card = 7
  rw [h1, h2]

theorem witnessZeroPattern_satisfied (s : ℕ) :
    witnessZeroPattern.Satisfied (fullDensityMatrix (witnessWavefnCoeffs s)) := by
  rw [HermitianZeroPattern.satisfied_def]
  refine ⟨fun i hi ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hi]
    simp [witnessWavefnCoeffs_one_eq_zero s]
  · simp only [witnessZeroPattern, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> simp [witnessWavefnCoeffs_one_eq_zero s]

theorem witnessWavefnCoeffs_normSq (s : ℕ) :
    star (witnessWavefnCoeffs s) ⬝ᵥ witnessWavefnCoeffs s = 1 := by
  induction s with
  | zero => simp [dotProduct, Fin.sum_univ_four]
  | succ s ih =>
    let U := NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s)
    have hU : U ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      have hEq : (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam s =
          (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) • witnessHam s := by
        push_cast; ring_nf
      simpa only [U, hEq] using
        exp_I_smul_mem_unitaryGroup (witnessHam_isHermitian s) (-(Real.pi / 2))
    have hUHU : Uᴴ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [witnessWavefnCoeffs_succ]
    change star (U *ᵥ witnessWavefnCoeffs s) ⬝ᵥ (U *ᵥ witnessWavefnCoeffs s) = 1
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUHU,
      Matrix.vecMul_one, ih]

private noncomputable def witnessU0 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![(1 : ℂ), 1, -Complex.I, -1]

private noncomputable def witnessU1 : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(1 / 9 : ℂ) * Complex.I, 0, 2 / 3 - 2 / 9 * Complex.I, -2 / 3 - 2 / 9 * Complex.I;
     0, 1, 0, 0;
     2 / 3 - 2 / 9 * Complex.I, 0, 1 / 3 + 4 / 9 * Complex.I, 4 / 9 * Complex.I;
     -2 / 3 - 2 / 9 * Complex.I, 0, 4 / 9 * Complex.I, -1 / 3 + 4 / 9 * Complex.I]

private lemma exp_witnessHam_zero :
    NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam 0) = witnessU1 := by
  rw [witnessHam_zero, exp_witnessH1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [witnessU1, witnessV3, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;>
    norm_num

private lemma exp_witnessHam_one :
    NormedSpace.exp ((-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam 1) = witnessU0 := by
  rw [witnessHam_one, exp_diag_witnessH0]; rfl

/-- Ground-truth CI `B` tensor for the concrete 3D Gaussian–Hermite system. -/
noncomputable def witnessBTensor : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℂ :=
  bTensor (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Measure.count : Measure (Fin 2))
    witnessCIBasis witnessMolecularOrbitals

/-- Algebraic form of `witnessBTensor` (independent of spatial integral details). -/
private noncomputable def witnessBAlg : Fin 4 → Fin 4 → Fin 2 → Fin 2 → ℂ :=
  fun k l b c ↦ ∑ q : Fin 4, ∑ q' : Fin 4,
    witnessCIUnit k q * star (witnessCIUnit l q') *
      pairedScriptBTensor 2 ((pairedDetIdx 2).symm q) ((pairedDetIdx 2).symm q') b c

private lemma witnessBTensor_eq_alg : witnessBTensor = witnessBAlg := by
  ext k l b c
  rw [witnessBTensor, witnessCIBasis,
    bTensor_eq_sum_slater witnessMolecularOrbitals_isOrthonormalL2 witnessSpinBasis
      witnessSlaterEmb witnessCIUnit k l b c]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [pairedScriptBTensor_apply]
  simp [witnessSlaterEmb, slaterMarginalCoeff_pairedDetEmb]

private lemma strictMono_eq_of_image_eq {α : Type*} [LinearOrder α] {n : ℕ}
    {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : f = g := by
  have haux : ∀ i : ℕ, (hi : i < n) → f ⟨i, hi⟩ = g ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hfm : f ⟨i, hi⟩ ∈ Finset.univ.image g := by
        rw [← him]; exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hfm
      have hgm : g ⟨i, hi⟩ ∈ Finset.univ.image f := by
        rw [him]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hgm
      have hji : i ≤ j.val := by
        by_contra hlt
        have hlt' : j.val < i := Nat.lt_of_not_ge hlt
        have heq := ih j.val hlt' j.isLt
        have hltf : f ⟨j.val, j.isLt⟩ < f ⟨i, hi⟩ := hf (Fin.lt_def.mpr hlt')
        rw [heq] at hltf
        exact lt_irrefl _ (hj ▸ hltf)
      have hki : i ≤ k.val := by
        by_contra hlt
        have hlt' : k.val < i := Nat.lt_of_not_ge hlt
        have heq := ih k.val hlt' k.isLt
        have hltg : g ⟨k.val, k.isLt⟩ < g ⟨i, hi⟩ := hg (Fin.lt_def.mpr hlt')
        rw [← heq] at hltg
        exact lt_irrefl _ (hk ▸ hltg)
      rcases eq_or_lt_of_le hji with hje | hjl
      · exact hj.symm.trans (congrArg g (Fin.ext hje.symm))
      · exfalso
        rcases eq_or_lt_of_le hki with hke | hkl
        · have hgk : g ⟨i, hi⟩ = f ⟨i, hi⟩ := hk.symm.trans (congrArg f (Fin.ext hke.symm))
          have h1 : g ⟨i, hi⟩ < g j := hg (Fin.lt_def.mpr hjl)
          rw [hj, ← hgk] at h1; exact lt_irrefl _ h1
        · have h1 : f ⟨i, hi⟩ < g ⟨i, hi⟩ := by
            rw [← hk]; exact hf (Fin.lt_def.mpr hkl)
          have h2 : g ⟨i, hi⟩ < f ⟨i, hi⟩ := by
            rw [← hj]; exact hg (Fin.lt_def.mpr hjl)
          exact lt_asymm h1 h2
  ext i; exact congrArg id (haux i.val i.isLt)

private lemma upperTriEquiv_four_symm :
    ∀ k : Fin 6, ((upperTriEquiv 4).symm k).1 =
      ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] k := by
  let g : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  have hg : StrictMono (fun k : Fin 6 ↦ toLex (g k)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp at hab <;> decide
  have hf := toLex_upperTriEquiv_symm_strictMono 4
  have him : Finset.univ.image (fun k : Fin 6 ↦ toLex ((upperTriEquiv 4).symm k).1) =
      Finset.univ.image (fun k : Fin 6 ↦ toLex (g k)) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      have hlt : ((upperTriEquiv 4).symm k).1.1 < ((upperTriEquiv 4).symm k).1.2 :=
        ((upperTriEquiv 4).symm k).2
      generalize ((upperTriEquiv 4).symm k).1 = p at hlt ⊢
      rcases p with ⟨a, b⟩; revert hlt; fin_cases a <;> fin_cases b <;> decide
    · have hinj : Function.Injective (fun k : Fin 6 ↦ toLex ((upperTriEquiv 4).symm k).1) :=
        hf.injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      decide
  intro k
  exact congrArg ofLex (congrFun (strictMono_eq_of_image_eq hf hg him) k)

private lemma upperTriEquiv_four_apply :
    (upperTriEquiv 4) ⟨(0, 1), by decide⟩ = 0 ∧
    (upperTriEquiv 4) ⟨(0, 2), by decide⟩ = 1 ∧
    (upperTriEquiv 4) ⟨(0, 3), by decide⟩ = 2 ∧
    (upperTriEquiv 4) ⟨(1, 2), by decide⟩ = 3 ∧
    (upperTriEquiv 4) ⟨(1, 3), by decide⟩ = 4 ∧
    (upperTriEquiv 4) ⟨(2, 3), by decide⟩ = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (upperTriEquiv 4).eq_symm_apply.mp (Subtype.ext (upperTriEquiv_four_symm 0).symm)
  · exact (upperTriEquiv 4).eq_symm_apply.mp (Subtype.ext (upperTriEquiv_four_symm 1).symm)
  · exact (upperTriEquiv 4).eq_symm_apply.mp (Subtype.ext (upperTriEquiv_four_symm 2).symm)
  · exact (upperTriEquiv 4).eq_symm_apply.mp (Subtype.ext (upperTriEquiv_four_symm 3).symm)
  · exact (upperTriEquiv 4).eq_symm_apply.mp (Subtype.ext (upperTriEquiv_four_symm 4).symm)
  · exact (upperTriEquiv 4).eq_symm_apply.mp (Subtype.ext (upperTriEquiv_four_symm 5).symm)

private lemma keptCoordIndex_witness_equiv :
    ∃ e : Fin 8 ≃ Fin (4 * 4 - 1 - witnessZeroPattern.numZeroEntries),
      ∀ m : Fin 8, keptCoordIndex witnessZeroPattern 0 (e m) = ![2, 3, 5, 6, 9, 11, 12, 15] m := by
  have h01 := upperTriEquiv_four_apply.1
  have h12 := upperTriEquiv_four_apply.2.2.2.1
  have h13 := upperTriEquiv_four_apply.2.2.2.2.1
  have hr01 : realOffIdx 4 ⟨(0, 1), by decide⟩ = 4 := Fin.ext (by simp [realOffIdx_val, h01])
  have hr12 : realOffIdx 4 ⟨(1, 2), by decide⟩ = 7 := Fin.ext (by simp [realOffIdx_val, h12])
  have hr13 : realOffIdx 4 ⟨(1, 3), by decide⟩ = 8 := Fin.ext (by simp [realOffIdx_val, h13])
  have hi01 : imagOffIdx 4 ⟨(0, 1), by decide⟩ = 10 := Fin.ext (by simp [imagOffIdx_val, h01])
  have hi12 : imagOffIdx 4 ⟨(1, 2), by decide⟩ = 13 := Fin.ext (by simp [imagOffIdx_val, h12])
  have hi13 : imagOffIdx 4 ⟨(1, 3), by decide⟩ = 14 := Fin.ext (by simp [imagOffIdx_val, h13])
  have hd0 : diagIdx 4 0 = 0 := Fin.ext (by simp [diagIdx_val])
  have hd1 : diagIdx 4 1 = 1 := Fin.ext (by simp [diagIdx_val])
  have hp0 : (0 : Fin 4) ∉ witnessZeroPattern.zeroDiag := by decide
  have hz_sub : ({1, 4, 7, 8, 10, 13, 14} : Finset (Fin 16)) ⊆
      zeroBasisCoords witnessZeroPattern := by
    intro k hk
    rw [mem_zeroBasisCoords_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨1, by decide, hd1.symm⟩
    · exact Or.inr (Or.inl ⟨⟨(0, 1), by decide⟩, by decide, hr01.symm⟩)
    · exact Or.inr (Or.inl ⟨⟨(1, 2), by decide⟩, by decide, hr12.symm⟩)
    · exact Or.inr (Or.inl ⟨⟨(1, 3), by decide⟩, by decide, hr13.symm⟩)
    · exact Or.inr (Or.inr ⟨⟨(0, 1), by decide⟩, by decide, hi01.symm⟩)
    · exact Or.inr (Or.inr ⟨⟨(1, 2), by decide⟩, by decide, hi12.symm⟩)
    · exact Or.inr (Or.inr ⟨⟨(1, 3), by decide⟩, by decide, hi13.symm⟩)
  let x1 : Fin (4 * 4 - 1 - witnessZeroPattern.numZeroEntries) → ℝ := fun _ ↦ 1
  let f : Fin 8 → Fin 16 := fun j ↦
    keptCoordIndex witnessZeroPattern 0 (j.cast (by rw [witnessZeroPattern_numZeroEntries]))
  have hf_inj : Function.Injective f := fun a b hab ↦
    Fin.ext (by
      have := congrArg Fin.val (keptCoordIndex_injective witnessZeroPattern 0 hab)
      simpa using this)
  have hf_mem : ∀ j : Fin 8, f j ∈ ({2, 3, 5, 6, 9, 11, 12, 15} : Finset (Fin 16)) := by
    intro j
    have hval1 : zeroLiftAffine witnessZeroPattern 0 x1 (f j) = 1 :=
      zeroLiftAffine_keptCoordIndex witnessZeroPattern 0 x1 _
    have hne0 : f j ≠ diagIdx 4 0 :=
      keptCoordIndex_ne_diagIdx witnessZeroPattern 0 _
    have hnez : ∀ k ∈ ({1, 4, 7, 8, 10, 13, 14} : Finset (Fin 16)), f j ≠ k := by
      intro k hk heq
      have h0 : zeroLiftAffine witnessZeroPattern 0 x1 (f j) = 0 := by
        rw [heq]
        exact zeroLiftAffine_of_mem_zeroBasisCoords witnessZeroPattern 0 hp0 x1 (hz_sub hk)
      linarith
    have h0' : f j ≠ 0 := hd0 ▸ hne0
    have h1' : f j ≠ 1 := hnez 1 (by decide)
    have h4' : f j ≠ 4 := hnez 4 (by decide)
    have h7' : f j ≠ 7 := hnez 7 (by decide)
    have h8' : f j ≠ 8 := hnez 8 (by decide)
    have h10' : f j ≠ 10 := hnez 10 (by decide)
    have h13' : f j ≠ 13 := hnez 13 (by decide)
    have h14' : f j ≠ 14 := hnez 14 (by decide)
    rcases hfj : f j with ⟨v, hv⟩
    interval_cases v
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h0'
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h1'
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h4'
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h7'
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h8'
    · simp [Fin.ext_iff]
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h10'
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h13'
    · exact absurd (hfj.symm ▸ Fin.ext rfl) h14'
    · simp [Fin.ext_iff]
  have hrange : Finset.univ.image f = {2, 3, 5, 6, 9, 11, 12, 15} := by
    refine Finset.eq_of_subset_of_card_le (fun k hk ↦ ?_) ?_
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; exact hf_mem j
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
      decide
  let v : Fin 8 → Fin 16 := ![2, 3, 5, 6, 9, 11, 12, 15]
  have hv_mem : ∀ m : Fin 8, v m ∈ Finset.univ.image f := fun m ↦ by
    rw [hrange]; fin_cases m <;> decide
  let g : Fin 8 → Fin 8 := fun m ↦ Classical.choose (Finset.mem_image.mp (hv_mem m))
  have hg_spec : ∀ m : Fin 8, f (g m) = v m := fun m ↦
    (Classical.choose_spec (Finset.mem_image.mp (hv_mem m))).2
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hv_eq : v a = v b := by rw [← hg_spec a, ← hg_spec b, hab]
    fin_cases a <;> fin_cases b <;> simp [v] at hv_eq <;> rfl
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let eg : Fin 8 ≃ Fin 8 := Equiv.ofBijective g hg_bij
  refine ⟨eg.trans (finCongr (by rw [witnessZeroPattern_numZeroEntries])), fun m ↦ ?_⟩
  simpa [eg, f, v] using hg_spec m

private noncomputable def witnessColEquiv :
    Fin 8 ≃ Fin (4 * 4 - 1 - witnessZeroPattern.numZeroEntries) :=
  Classical.choose keptCoordIndex_witness_equiv

private lemma keptCoordIndex_witness (col : Fin 8) :
    keptCoordIndex witnessZeroPattern 0 (witnessColEquiv col) =
      ![2, 3, 5, 6, 9, 11, 12, 15] col :=
  Classical.choose_spec keptCoordIndex_witness_equiv col

private noncomputable def witnessM2Explicit : Matrix (Fin 3 × (Fin 2 × Fin 2)) (Fin 8) ℂ :=
  Matrix.of fun row col ↦
    let entries : Fin 12 → Fin 8 → ℂ := ![
      ![7/25, 14/25, 0, -48/25, 0, 0, 0, 0],
      ![0, 0, 7/5, 0, -1/5, 1/5 * Complex.I, 0, -7/5 * Complex.I],
      ![0, 0, 7/5, 0, -1/5, -1/5 * Complex.I, 0, 7/5 * Complex.I],
      ![-7/25, -14/25, 0, 48/25, 0, 0, 0, 0],
      ![7/25, 14/25, 0, 48/25, 0, 0, 0, 0],
      ![0, 0, -1/5 * Complex.I, 0, 7/5 * Complex.I, 7/5, 0, -1/5],
      ![0, 0, 1/5 * Complex.I, 0, -7/5 * Complex.I, 7/5, 0, -1/5],
      ![-7/25, -14/25, 0, -48/25, 0, 0, 0, 0],
      ![-17/225, -106/225, -52/75, 24/25, -56/75, 28/45, -8/25, 256/225],
      ![4/45 - 8/15 * Complex.I, -2/9 - 2/3 * Complex.I, -1/15 + 2/5 * Complex.I,
        2/5 + 2/3 * Complex.I, 2/3 - 1/5 * Complex.I, 38/45 - 11/15 * Complex.I,
        -2/5 - 2/5 * Complex.I, -29/45 - 2/5 * Complex.I],
      ![4/45 + 8/15 * Complex.I, -2/9 + 2/3 * Complex.I, -1/15 - 2/5 * Complex.I,
        2/5 - 2/3 * Complex.I, 2/3 + 1/5 * Complex.I, 38/45 + 11/15 * Complex.I,
        -2/5 + 2/5 * Complex.I, -29/45 + 2/5 * Complex.I],
      ![17/225, 106/225, 52/75, -24/25, 56/75, -28/45, 8/25, -256/225]]
    let r : Fin 12 := ⟨row.1.val * 4 + row.2.1.val * 2 + row.2.2.val, by omega⟩
    entries r col

private noncomputable def witnessRedM2 : Matrix (Fin 3 × (Fin 2 × Fin 2)) (Fin 8) ℂ :=
  (zeroReducedMatrix (tdciDelayMatrix (bMatrix witnessBAlg) witnessHam (Real.pi / 2) 2 1 2)
    witnessZeroPattern 0).reindex (Equiv.refl _) witnessColEquiv.symm

private lemma witnessRedM2_col_action (j : Fin 3) (b c : Fin 2)
    (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (tdciDelayMatrix (bMatrix witnessBAlg) witnessHam (Real.pi / 2) 2 1 2 *ᵥ vecCol P)
      (j, (b, c)) =
      let U : Matrix (Fin 4) (Fin 4) ℂ := match j.val with
        | 0 => 1
        | 1 => witnessU0
        | _ => witnessU0 * witnessU1
      let Pback := Uᴴ * P * U
      ∑ k : Fin 4, ∑ l : Fin 4, Pback k l * witnessBAlg k l c b := by
  have hmul : (tdciDelayMatrix (bMatrix witnessBAlg) witnessHam (Real.pi / 2) 2 1 2 *ᵥ
      vecCol P) (j, (b, c)) =
      ((bMatrix witnessBAlg * (((tdciCProd witnessHam (Real.pi / 2) 2 j.val)ᵀ ⊗ₖ
        tdciAProd witnessHam (Real.pi / 2) 2 j.val))) *ᵥ vecCol P) (b, c) := by
    simp only [Matrix.mulVec, dotProduct, tdciDelayMatrix_apply, tdciDBlock_def,
      Fintype.sum_prod_type, Matrix.mul_apply, mul_one]
  rw [hmul, ← Matrix.mulVec_mulVec]
  have hprod : tdciCProd witnessHam (Real.pi / 2) 2 j.val =
      match j.val with | 0 => 1 | 1 => witnessU0 | _ => witnessU0 * witnessU1 := by
    fin_cases j <;> dsimp
    · rw [tdciCProd_zero]; rfl
    · rw [tdciCProd_one, show (2 - 1 : ℕ) = 1 by rfl, exp_witnessHam_one]; rfl
    · rw [tdciCProd_succ, tdciCProd_one, show (2 - 1 : ℕ) = 1 by rfl,
        show (2 - (1 + 1) : ℕ) = 0 by rfl, exp_witnessHam_one, exp_witnessHam_zero]; rfl
  have haprod : tdciAProd witnessHam (Real.pi / 2) 2 j.val =
      (tdciCProd witnessHam (Real.pi / 2) 2 j.val)ᴴ :=
    tdciAProd_eq_conjTranspose_tdciCProd (Real.pi / 2) (by omega) fun s _ _ ↦
      witnessHam_isHermitian s
  rw [haprod, hprod, ← vecCol_mul_mul]
  let U : Matrix (Fin 4) (Fin 4) ℂ := match j.val with
    | 0 => 1
    | 1 => witnessU0
    | _ => witnessU0 * witnessU1
  change (bMatrix witnessBAlg *ᵥ vecCol (Uᴴ * P * U)) (b, c) = _
  have hbv : (bMatrix witnessBAlg *ᵥ vecCol (Uᴴ * P * U)) (b, c) =
      rdmOfP witnessBAlg (Uᴴ * P * U) c b := by
    simpa [vecCol_def] using bMatrix_mulVec_entry witnessBAlg (Uᴴ * P * U) b c
  rw [hbv, rdmOfP_apply]

private lemma hermitianBasisElem_four (k : Fin 16) :
    hermitianBasisElem 4 k =
      let tbl : Fin 16 → Matrix (Fin 4) (Fin 4) ℂ := ![
        Matrix.single 0 0 1,
        Matrix.single 1 1 1,
        Matrix.single 2 2 1,
        Matrix.single 3 3 1,
        Matrix.single 0 1 1 + Matrix.single 1 0 1,
        Matrix.single 0 2 1 + Matrix.single 2 0 1,
        Matrix.single 0 3 1 + Matrix.single 3 0 1,
        Matrix.single 1 2 1 + Matrix.single 2 1 1,
        Matrix.single 1 3 1 + Matrix.single 3 1 1,
        Matrix.single 2 3 1 + Matrix.single 3 2 1,
        Matrix.single 0 1 Complex.I + Matrix.single 1 0 (-Complex.I),
        Matrix.single 0 2 Complex.I + Matrix.single 2 0 (-Complex.I),
        Matrix.single 0 3 Complex.I + Matrix.single 3 0 (-Complex.I),
        Matrix.single 1 2 Complex.I + Matrix.single 2 1 (-Complex.I),
        Matrix.single 1 3 Complex.I + Matrix.single 3 1 (-Complex.I),
        Matrix.single 2 3 Complex.I + Matrix.single 3 2 (-Complex.I)]
      tbl k := by
  have h01 := upperTriEquiv_four_apply.1
  have h02 := upperTriEquiv_four_apply.2.1
  have h03 := upperTriEquiv_four_apply.2.2.1
  have h12 := upperTriEquiv_four_apply.2.2.2.1
  have h13 := upperTriEquiv_four_apply.2.2.2.2.1
  have h23 := upperTriEquiv_four_apply.2.2.2.2.2
  have hd (i : Fin 4) :
      hermitianBasisElem 4 (⟨i.val, by omega⟩ : Fin 16) = Matrix.single i i 1 := by
    rw [show (⟨i.val, by omega⟩ : Fin 16) = diagIdx 4 i from Fin.ext (by simp [diagIdx_val]),
      hermitianBasisElem_diagIdx]
  have hre (k : Fin 16) (p : UpperTriPair 4) (h : k = realOffIdx 4 p) :
      hermitianBasisElem 4 k = Matrix.single p.1.1 p.1.2 1 + Matrix.single p.1.2 p.1.1 1 := by
    rw [h, hermitianBasisElem_realOffIdx]
  have him (k : Fin 16) (p : UpperTriPair 4) (h : k = imagOffIdx 4 p) :
      hermitianBasisElem 4 k =
        Matrix.single p.1.1 p.1.2 Complex.I + Matrix.single p.1.2 p.1.1 (-Complex.I) := by
    rw [h, hermitianBasisElem_imagOffIdx]
  fin_cases k
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact hd 3
  · exact hre 4 ⟨(0, 1), by decide⟩ (Fin.ext (by simp [realOffIdx_val, h01]))
  · exact hre 5 ⟨(0, 2), by decide⟩ (Fin.ext (by simp [realOffIdx_val, h02]))
  · exact hre 6 ⟨(0, 3), by decide⟩ (Fin.ext (by simp [realOffIdx_val, h03]))
  · exact hre 7 ⟨(1, 2), by decide⟩ (Fin.ext (by simp [realOffIdx_val, h12]))
  · exact hre 8 ⟨(1, 3), by decide⟩ (Fin.ext (by simp [realOffIdx_val, h13]))
  · exact hre 9 ⟨(2, 3), by decide⟩ (Fin.ext (by simp [realOffIdx_val, h23]))
  · exact him 10 ⟨(0, 1), by decide⟩ (Fin.ext (by simp [imagOffIdx_val, h01]))
  · exact him 11 ⟨(0, 2), by decide⟩ (Fin.ext (by simp [imagOffIdx_val, h02]))
  · exact him 12 ⟨(0, 3), by decide⟩ (Fin.ext (by simp [imagOffIdx_val, h03]))
  · exact him 13 ⟨(1, 2), by decide⟩ (Fin.ext (by simp [imagOffIdx_val, h12]))
  · exact him 14 ⟨(1, 3), by decide⟩ (Fin.ext (by simp [imagOffIdx_val, h13]))
  · exact him 15 ⟨(2, 3), by decide⟩ (Fin.ext (by simp [imagOffIdx_val, h23]))

private lemma pairedDetIdx_two_symm :
    ∀ q : Fin 4, (pairedDetIdx 2).symm q = ![(0, 0), (0, 1), (1, 0), (1, 1)] q := by
  intro q
  have h0 : pairedDetIdx 2 (0, 0) = 0 := by rw [pairedDetIdx_def]; rfl
  have h1 : pairedDetIdx 2 (0, 1) = 1 := by rw [pairedDetIdx_def]; rfl
  have h2 : pairedDetIdx 2 (1, 0) = 2 := by rw [pairedDetIdx_def]; rfl
  have h3 : pairedDetIdx 2 (1, 1) = 3 := by rw [pairedDetIdx_def]; rfl
  fin_cases q
  · exact (pairedDetIdx 2).symm_apply_eq.mpr h0.symm
  · exact (pairedDetIdx 2).symm_apply_eq.mpr h1.symm
  · exact (pairedDetIdx 2).symm_apply_eq.mpr h2.symm
  · exact (pairedDetIdx 2).symm_apply_eq.mpr h3.symm

private noncomputable def witnessU2 : Matrix (Fin 4) (Fin 4) ℂ :=
  witnessU0 * witnessU1

private lemma witnessU2_eq :
    witnessU2 =
      !![(1 / 9 : ℂ) * Complex.I, 0, 2 / 3 - 2 / 9 * Complex.I, -2 / 3 - 2 / 9 * Complex.I;
         0, 1, 0, 0;
         -2 / 9 - 2 / 3 * Complex.I, 0, 4 / 9 - 1 / 3 * Complex.I, 4 / 9;
         2 / 3 + 2 / 9 * Complex.I, 0, -4 / 9 * Complex.I, 1 / 3 - 4 / 9 * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witnessU2, witnessU0, witnessU1, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private noncomputable def witnessBMat (b c : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  match b.val, c.val with
  | 0, 0 => !![(18/25 : ℂ), 0, 0, -24/25; 0, 1, 0, 0; 0, 0, 1, 0; -24/25, 0, 0, 32/25]
  | 0, _ => !![(0 : ℂ), 3/5, 3/5, 0; 4/5, 0, 0, 3/5; 4/5, 0, 0, 3/5; 0, -4/5, -4/5, 0]
  | _, 0 => !![(0 : ℂ), 4/5, 4/5, 0; 3/5, 0, 0, -4/5; 3/5, 0, 0, -4/5; 0, 3/5, 3/5, 0]
  | _, _ => !![(32/25 : ℂ), 0, 0, 24/25; 0, 1, 0, 0; 0, 0, 1, 0; 24/25, 0, 0, 18/25]

private lemma witnessBAlg_eval (k l : Fin 4) (b c : Fin 2) :
    witnessBAlg k l b c = witnessBMat b c k l := by
  dsimp only [witnessBAlg]
  simp_rw [Fin.sum_univ_four, pairedDetIdx_two_symm, pairedScriptBTensor_apply]
  fin_cases b <;> fin_cases c <;> fin_cases k <;> fin_cases l <;>
    simp [witnessCIUnit, witnessBMat] <;> norm_num

private noncomputable def witnessW0 (b c : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  (witnessBMat c b)ᵀ

private noncomputable def witnessW1 (b c : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  witnessU0 * (witnessBMat c b)ᵀ * witnessU0ᴴ

private noncomputable def witnessW2 (b c : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  witnessU2 * (witnessBMat c b)ᵀ * witnessU2ᴴ

private lemma witnessW1_eq :
    witnessW1 0 0 = !![(18/25 : ℂ), 0, 0, 24/25; 0, 1, 0, 0; 0, 0, 1, 0; 24/25, 0, 0, 32/25] ∧
    witnessW1 0 1 = !![(0 : ℂ), 3/5, 3/5 * Complex.I, 0; 4/5, 0, 0, -3/5;
      -4/5 * Complex.I, 0, 0, 3/5 * Complex.I; 0, 4/5, 4/5 * Complex.I, 0] ∧
    witnessW1 1 0 = !![(0 : ℂ), 4/5, 4/5 * Complex.I, 0; 3/5, 0, 0, 4/5;
      -3/5 * Complex.I, 0, 0, -4/5 * Complex.I; 0, -3/5, -3/5 * Complex.I, 0] ∧
    witnessW1 1 1 = !![(32/25 : ℂ), 0, 0, -24/25; 0, 1, 0, 0; 0, 0, 1, 0; -24/25, 0, 0, 18/25] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [witnessW1, witnessU0, witnessBMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witnessU2_mul_BMat00 :
    witnessU2 * (witnessBMat 0 0)ᵀ =
      !![(16 / 25 + 22 / 75 * Complex.I : ℂ), 0, 2 / 3 - 2 / 9 * Complex.I,
          -64 / 75 - 88 / 225 * Complex.I;
         0, 1, 0, 0;
         -44 / 75 - 12 / 25 * Complex.I, 0, 4 / 9 - 1 / 3 * Complex.I,
          176 / 225 + 16 / 25 * Complex.I;
         4 / 25 + 44 / 75 * Complex.I, 0, -4 / 9 * Complex.I,
          -16 / 75 - 176 / 225 * Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witnessU2_eq, witnessBMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witnessW2_00_eq :
    witnessW2 0 0 =
      !![(266/225 : ℂ), 0, -26/75 + 14/45 * Complex.I, 12/25 - 4/25 * Complex.I;
         0, 1, 0, 0;
         -26/75 - 14/45 * Complex.I, 0, 83/75, -28/75 + 128/225 * Complex.I;
         12/25 + 4/25 * Complex.I, 0, -28/75 - 128/225 * Complex.I, 32/45] := by
  rw [witnessW2, witnessU2_mul_BMat00]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witnessU2_eq, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num

private lemma witnessU2_mul_BMat10T :
    witnessU2 * (witnessBMat 1 0)ᵀ =
      !![(8 / 15 - 8 / 45 * Complex.I : ℂ), 8 / 15 + 11 / 45 * Complex.I,
          8 / 15 + 11 / 45 * Complex.I, 2 / 5 - 2 / 15 * Complex.I;
         4 / 5, 0, 0, 3 / 5;
         16 / 45 - 4 / 15 * Complex.I, -22 / 45 - 2 / 5 * Complex.I,
          -22 / 45 - 2 / 5 * Complex.I, 4 / 15 - 1 / 5 * Complex.I;
         -16 / 45 * Complex.I, 2 / 15 + 22 / 45 * Complex.I,
          2 / 15 + 22 / 45 * Complex.I, -4 / 15 * Complex.I] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witnessU2_eq, witnessBMat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma witnessW2_01_eq :
    witnessW2 0 1 =
      !![(2/45 + 2/5 * Complex.I : ℂ), 8/15 + 11/45 * Complex.I, 1/3 + 28/45 * Complex.I,
          2/5 + 2/15 * Complex.I;
         -2/5 + 2/45 * Complex.I, 0, 4/45 + 8/15 * Complex.I, 11/15 + 4/45 * Complex.I;
         -2/5 - 2/9 * Complex.I, -22/45 - 2/5 * Complex.I, 2/15 - 2/15 * Complex.I,
          8/15 - 19/45 * Complex.I;
         8/15 * Complex.I, 2/15 + 22/45 * Complex.I, 2/15 + 2/9 * Complex.I,
          -8/45 - 4/15 * Complex.I] := by
  rw [witnessW2, witnessU2_mul_BMat10T]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [witnessU2_eq, Matrix.mul_apply, Fin.sum_univ_four, map_ofNat] <;> norm_num

private lemma witnessW2_10_eq :
    witnessW2 1 0 =
      !![(2/45 - 2/5 * Complex.I : ℂ), -2/5 - 2/45 * Complex.I, -2/5 + 2/9 * Complex.I,
          -8/15 * Complex.I;
         8/15 - 11/45 * Complex.I, 0, -22/45 + 2/5 * Complex.I, 2/15 - 22/45 * Complex.I;
         1/3 - 28/45 * Complex.I, 4/45 - 8/15 * Complex.I, 2/15 + 2/15 * Complex.I,
          2/15 - 2/9 * Complex.I;
         2/5 - 2/15 * Complex.I, 11/15 - 4/45 * Complex.I, 8/15 + 19/45 * Complex.I,
          -8/45 + 4/15 * Complex.I] := by
  have hconj : witnessW2 1 0 = (witnessW2 0 1)ᴴ := by
    have hB : (witnessBMat 0 1)ᵀ = ((witnessBMat 1 0)ᵀ)ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessBMat]
    rw [witnessW2, witnessW2, hB, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hconj, witnessW2_01_eq]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [Matrix.conjTranspose_apply]; norm_num

private lemma witnessU2_mul_conjTranspose : witnessU2 * witnessU2ᴴ = 1 := by
  have hU0 : witnessU0 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessU0, Matrix.mul_apply, Fin.sum_univ_four]
  have hU1 : witnessU1 ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [← exp_witnessHam_zero]
    have hEq : (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) • witnessHam 0 =
        (Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ)) • witnessHam 0 := by
      push_cast; ring_nf
    simpa only [hEq] using exp_I_smul_mem_unitaryGroup (witnessHam_isHermitian 0) (-(Real.pi / 2))
  have hU2 : witnessU2 ∈ Matrix.unitaryGroup (Fin 4) ℂ := Submonoid.mul_mem _ hU0 hU1
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU2

private lemma witnessW2_11_eq :
    witnessW2 1 1 =
      !![(184/225 : ℂ), 0, 26/75 - 14/45 * Complex.I, -12/25 + 4/25 * Complex.I;
         0, 1, 0, 0;
         26/75 + 14/45 * Complex.I, 0, 67/75, 28/75 - 128/225 * Complex.I;
         -12/25 - 4/25 * Complex.I, 0, 28/75 + 128/225 * Complex.I, 58/45] := by
  have hsum : witnessW2 0 0 + witnessW2 1 1 = (2 : ℂ) • 1 := by
    have hB : (witnessBMat 0 0)ᵀ + (witnessBMat 1 1)ᵀ = (2 : ℂ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessBMat] <;> norm_num
    calc witnessW2 0 0 + witnessW2 1 1
        = witnessU2 * ((witnessBMat 0 0)ᵀ + (witnessBMat 1 1)ᵀ) * witnessU2ᴴ := by
          simp only [witnessW2, Matrix.mul_add, Matrix.add_mul]
      _ = (2 : ℂ) • (witnessU2 * witnessU2ᴴ) := by
          rw [hB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = (2 : ℂ) • 1 := by rw [witnessU2_mul_conjTranspose]
  rw [eq_sub_of_add_eq' hsum, witnessW2_00_eq]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> norm_num

private lemma trace_prod_eq_sum (P W : Matrix (Fin 4) (Fin 4) ℂ) :
    (P * W).trace = ∑ i : Fin 4, ∑ l : Fin 4, P i l * W l i := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private lemma witnessRedM2_trace_formula (row : Fin 3 × (Fin 2 × Fin 2)) (col : Fin 8) :
    witnessRedM2 row col =
      let k := ![2, 3, 5, 6, 9, 11, 12, 15] col
      let Pcol := if k.val < 4 then hermitianBasisElem 4 k - hermitianBasisElem 4 0
        else hermitianBasisElem 4 k
      let W := match row.1.val with
        | 0 => witnessW0 row.2.1 row.2.2
        | 1 => witnessW1 row.2.1 row.2.2
        | _ => witnessW2 row.2.1 row.2.2
      (Pcol * W).trace := by
  dsimp only [witnessRedM2]
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm]
  rw [zeroReducedMatrix_apply, keptCoordIndex_witness col]
  have hd0 : diagIdx 4 0 = (0 : Fin 16) := Fin.ext (by simp [diagIdx_val])
  rw [hd0]
  have hmul : ∀ m : Fin 16,
      (tdciDelayMatrix (bMatrix witnessBAlg) witnessHam (Real.pi / 2) 2 1 2 *
          hermitianBasisMatrix 4) row m =
        (tdciDelayMatrix (bMatrix witnessBAlg) witnessHam (Real.pi / 2) 2 1 2 *ᵥ
          vecCol (hermitianBasisElem 4 m)) row := fun m ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hermitianBasisMatrix_apply]
  simp_rw [hmul]
  rcases row with ⟨j, ⟨b, c⟩⟩
  rw [witnessRedM2_col_action j b c (hermitianBasisElem 4 _)]
  have htr : ∀ P : Matrix (Fin 4) (Fin 4) ℂ, ∀ U : Matrix (Fin 4) (Fin 4) ℂ,
      (∑ i : Fin 4, ∑ l : Fin 4, (Uᴴ * P * U) i l * witnessBAlg i l c b) =
        (P * (U * (witnessBMat c b)ᵀ * Uᴴ)).trace := fun P U ↦ by
    have h1 : (∑ i : Fin 4, ∑ l : Fin 4, (Uᴴ * P * U) i l * witnessBAlg i l c b) =
        ((Uᴴ * P * U) * (witnessBMat c b)ᵀ).trace := by
      rw [trace_prod_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [witnessBAlg_eval i l c b, Matrix.transpose_apply]
    rw [h1, show Uᴴ * P * U * (witnessBMat c b)ᵀ = Uᴴ * (P * (U * (witnessBMat c b)ᵀ)) by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm Uᴴ _, show P * (U * (witnessBMat c b)ᵀ) * Uᴴ =
        P * (U * (witnessBMat c b)ᵀ * Uᴴ) by simp only [Matrix.mul_assoc]]
  have hW : ∀ P : Matrix (Fin 4) (Fin 4) ℂ,
      (P * ((match j.val with
        | 0 => (1 : Matrix (Fin 4) (Fin 4) ℂ)
        | 1 => witnessU0
        | _ => witnessU0 * witnessU1) * (witnessBMat c b)ᵀ *
        (match j.val with
          | 0 => (1 : Matrix (Fin 4) (Fin 4) ℂ)
          | 1 => witnessU0
          | _ => witnessU0 * witnessU1)ᴴ)).trace =
      (P * (match j.val with
        | 0 => witnessW0 b c
        | 1 => witnessW1 b c
        | _ => witnessW2 b c)).trace := fun P ↦ by
    fin_cases j <;> simp [witnessW0, witnessW1, witnessW2, witnessU2]
  split_ifs
  · rw [witnessRedM2_col_action j b c (hermitianBasisElem 4 0), htr, htr, hW, hW,
      ← Matrix.trace_sub, ← Matrix.sub_mul]
  · rw [htr, hW]

private lemma trace_basis_eval (W : Matrix (Fin 4) (Fin 4) ℂ) :
    ((hermitianBasisElem 4 2 - hermitianBasisElem 4 0) * W).trace = W 2 2 - W 0 0 ∧
    ((hermitianBasisElem 4 3 - hermitianBasisElem 4 0) * W).trace = W 3 3 - W 0 0 ∧
    (hermitianBasisElem 4 5 * W).trace = W 2 0 + W 0 2 ∧
    (hermitianBasisElem 4 6 * W).trace = W 3 0 + W 0 3 ∧
    (hermitianBasisElem 4 9 * W).trace = W 3 2 + W 2 3 ∧
    (hermitianBasisElem 4 11 * W).trace = Complex.I * W 2 0 - Complex.I * W 0 2 ∧
    (hermitianBasisElem 4 12 * W).trace = Complex.I * W 3 0 - Complex.I * W 0 3 ∧
    (hermitianBasisElem 4 15 * W).trace = Complex.I * W 3 2 - Complex.I * W 2 3 := by
  have h2 : (hermitianBasisElem 4 2 * W).trace = W 2 2 := by
    rw [hermitianBasisElem_four]; simp [Matrix.trace_single_mul]
  have h3 : (hermitianBasisElem 4 3 * W).trace = W 3 3 := by
    rw [hermitianBasisElem_four]; simp [Matrix.trace_single_mul]
  have h0 : (hermitianBasisElem 4 0 * W).trace = W 0 0 := by
    rw [hermitianBasisElem_four]; simp [Matrix.trace_single_mul]
  have h5 : (hermitianBasisElem 4 5 * W).trace = W 2 0 + W 0 2 := by
    rw [hermitianBasisElem_four]; simp [Matrix.add_mul, Matrix.trace_single_mul]
  have h6 : (hermitianBasisElem 4 6 * W).trace = W 3 0 + W 0 3 := by
    rw [hermitianBasisElem_four]; simp [Matrix.add_mul, Matrix.trace_single_mul]
  have h9 : (hermitianBasisElem 4 9 * W).trace = W 3 2 + W 2 3 := by
    rw [hermitianBasisElem_four]; simp [Matrix.add_mul, Matrix.trace_single_mul]
  have h11 : (hermitianBasisElem 4 11 * W).trace = Complex.I * W 2 0 - Complex.I * W 0 2 := by
    rw [hermitianBasisElem_four]; simp [Matrix.add_mul, Matrix.trace_single_mul]; ring
  have h12 : (hermitianBasisElem 4 12 * W).trace = Complex.I * W 3 0 - Complex.I * W 0 3 := by
    rw [hermitianBasisElem_four]; simp [Matrix.add_mul, Matrix.trace_single_mul]; ring
  have h15 : (hermitianBasisElem 4 15 * W).trace = Complex.I * W 3 2 - Complex.I * W 2 3 := by
    rw [hermitianBasisElem_four]; simp [Matrix.add_mul, Matrix.trace_single_mul]; ring
  refine ⟨?_, ?_, h5, h6, h9, h11, h12, h15⟩
  · rw [Matrix.sub_mul, Matrix.trace_sub, h2, h0]
  · rw [Matrix.sub_mul, Matrix.trace_sub, h3, h0]

private lemma witnessColIdx_eval (col : Fin 8) :
    (![2, 3, 5, 6, 9, 11, 12, 15] col : Fin 16) =
      match col.val with
      | 0 => 2
      | 1 => 3
      | 2 => 5
      | 3 => 6
      | 4 => 9
      | 5 => 11
      | 6 => 12
      | _ => 15 := by
  fin_cases col <;> rfl

private lemma witnessRedM2_trace_val (j : Fin 3) (b c : Fin 2) (col : Fin 8) :
    witnessRedM2 (j, (b, c)) col =
      let W := match j.val with
        | 0 => witnessW0 b c
        | 1 => witnessW1 b c
        | _ => witnessW2 b c
      match col.val with
      | 0 => W 2 2 - W 0 0
      | 1 => W 3 3 - W 0 0
      | 2 => W 2 0 + W 0 2
      | 3 => W 3 0 + W 0 3
      | 4 => W 3 2 + W 2 3
      | 5 => Complex.I * W 2 0 - Complex.I * W 0 2
      | 6 => Complex.I * W 3 0 - Complex.I * W 0 3
      | _ => Complex.I * W 3 2 - Complex.I * W 2 3 := by
  rw [witnessRedM2_trace_formula]; dsimp only; rw [witnessColIdx_eval col]
  fin_cases col <;> dsimp only <;> split_ifs with hlt <;>
    first
    | exact False.elim (by revert hlt; decide)
    | simp only [trace_basis_eval]

private lemma witnessRedM2_row_j0 (b c : Fin 2) (col : Fin 8) :
    witnessRedM2 (0, (b, c)) col = witnessM2Explicit (0, (b, c)) col := by
  rw [witnessRedM2_trace_val]
  dsimp only [witnessW0, witnessBMat]
  fin_cases b <;> fin_cases c <;> fin_cases col <;>
    apply Complex.ext <;> simp [witnessM2Explicit] <;> norm_num

private lemma witnessRedM2_row_j1 (b c : Fin 2) (col : Fin 8) :
    witnessRedM2 (1, (b, c)) col = witnessM2Explicit (1, (b, c)) col := by
  rw [witnessRedM2_trace_val]
  dsimp only
  fin_cases b <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, witnessW1_eq] <;>
    fin_cases col <;>
    apply Complex.ext <;> simp [witnessM2Explicit] <;> norm_num

private lemma witnessRedM2_row_j2 (b c : Fin 2) (col : Fin 8) :
    witnessRedM2 (2, (b, c)) col = witnessM2Explicit (2, (b, c)) col := by
  rw [witnessRedM2_trace_val]
  dsimp only
  fin_cases b <;> fin_cases c
  · simp only [Fin.zero_eta, witnessW2_00_eq]
    fin_cases col <;> apply Complex.ext <;> simp [witnessM2Explicit] <;> norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, witnessW2_01_eq]
    fin_cases col <;> apply Complex.ext <;> simp [witnessM2Explicit] <;> norm_num
  · simp only [Fin.zero_eta, Fin.mk_one, witnessW2_10_eq]
    fin_cases col <;> apply Complex.ext <;> simp [witnessM2Explicit] <;> norm_num
  · simp only [Fin.mk_one, witnessW2_11_eq]
    fin_cases col <;> apply Complex.ext <;> simp [witnessM2Explicit] <;> norm_num

private lemma witnessRedM2_eq : witnessRedM2 = witnessM2Explicit := by
  ext ⟨j, ⟨b, c⟩⟩ col
  fin_cases j
  · exact witnessRedM2_row_j0 b c col
  · exact witnessRedM2_row_j1 b c col
  · exact witnessRedM2_row_j2 b c col

private lemma witnessM2Explicit_apply (j : Fin 3) (b c : Fin 2) (col : Fin 8) :
    witnessM2Explicit (j, (b, c)) col =
      ![
        ![7/25, 14/25, 0, -48/25, 0, 0, 0, 0],
        ![0, 0, 7/5, 0, -1/5, 1/5 * Complex.I, 0, -7/5 * Complex.I],
        ![0, 0, 7/5, 0, -1/5, -1/5 * Complex.I, 0, 7/5 * Complex.I],
        ![-7/25, -14/25, 0, 48/25, 0, 0, 0, 0],
        ![7/25, 14/25, 0, 48/25, 0, 0, 0, 0],
        ![0, 0, -1/5 * Complex.I, 0, 7/5 * Complex.I, 7/5, 0, -1/5],
        ![0, 0, 1/5 * Complex.I, 0, -7/5 * Complex.I, 7/5, 0, -1/5],
        ![-7/25, -14/25, 0, -48/25, 0, 0, 0, 0],
        ![-17/225, -106/225, -52/75, 24/25, -56/75, 28/45, -8/25, 256/225],
        ![4/45 - 8/15 * Complex.I, -2/9 - 2/3 * Complex.I, -1/15 + 2/5 * Complex.I,
          2/5 + 2/3 * Complex.I, 2/3 - 1/5 * Complex.I, 38/45 - 11/15 * Complex.I,
          -2/5 - 2/5 * Complex.I, -29/45 - 2/5 * Complex.I],
        ![4/45 + 8/15 * Complex.I, -2/9 + 2/3 * Complex.I, -1/15 - 2/5 * Complex.I,
          2/5 - 2/3 * Complex.I, 2/3 + 1/5 * Complex.I, 38/45 + 11/15 * Complex.I,
          -2/5 + 2/5 * Complex.I, -29/45 + 2/5 * Complex.I],
        ![17/225, 106/225, 52/75, -24/25, 56/75, -28/45, 8/25, -256/225]]
        ⟨j.val * 4 + b.val * 2 + c.val, by omega⟩ col := rfl

theorem witnessZeroReducedMatrix_rank :
    (zeroReducedMatrix
      (tdciDelayMatrix (bMatrix witnessBTensor) witnessHam (Real.pi / 2) 2 1 2)
      witnessZeroPattern 0).rank = 4 * 4 - 1 - witnessZeroPattern.numZeroEntries := by
  have hsub : (zeroReducedMatrix
      (tdciDelayMatrix (bMatrix witnessBTensor) witnessHam (Real.pi / 2) 2 1 2)
      witnessZeroPattern 0).rank = witnessM2Explicit.rank := by
    rw [← witnessRedM2_eq, witnessRedM2, witnessBTensor_eq_alg]
    exact (Matrix.rank_reindex _ _ _).symm
  rw [hsub, witnessZeroPattern_numZeroEntries]
  change witnessM2Explicit.rank = Fintype.card (Fin 8)
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro v₁ v₂ hv
  have hz : witnessM2Explicit *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  set x := v₁ - v₂
  have hx : ∀ r : Fin 3 × (Fin 2 × Fin 2), (witnessM2Explicit *ᵥ x) r = 0 := fun r ↦ by
    rw [hz]; rfl
  have e0 : (witnessM2Explicit *ᵥ x) (0, (0, 0)) = 0 := hx (0, (0, 0))
  have e1 : (witnessM2Explicit *ᵥ x) (0, (0, 1)) = 0 := hx (0, (0, 1))
  have e2 : (witnessM2Explicit *ᵥ x) (0, (1, 0)) = 0 := hx (0, (1, 0))
  have e4 : (witnessM2Explicit *ᵥ x) (1, (0, 0)) = 0 := hx (1, (0, 0))
  have e5 : (witnessM2Explicit *ᵥ x) (1, (0, 1)) = 0 := hx (1, (0, 1))
  have e6 : (witnessM2Explicit *ᵥ x) (1, (1, 0)) = 0 := hx (1, (1, 0))
  have e8 : (witnessM2Explicit *ᵥ x) (2, (0, 0)) = 0 := hx (2, (0, 0))
  have e9 : (witnessM2Explicit *ᵥ x) (2, (0, 1)) = 0 := hx (2, (0, 1))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, witnessM2Explicit_apply]
    at e0 e1 e2 e4 e5 e6 e8 e9
  norm_num at e0 e1 e2 e4 e5 e6 e8 e9
  have h3 : x 3 = 0 := by linear_combination (-25 / 96 : ℂ) * e0 + (25 / 96 : ℂ) * e4
  have h01 : x 0 + 2 * x 1 = 0 := by linear_combination (25 / 14 : ℂ) * e0 + (25 / 14 : ℂ) * e4
  have h24 : 7 * x 2 - x 4 = 0 := by linear_combination (5 / 2 : ℂ) * e1 + (5 / 2 : ℂ) * e2
  have h57 : x 5 - 7 * x 7 = 0 := by
    linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
      (-5 / 2 * Complex.I) * e1 + (5 / 2 * Complex.I) * e2
  have h24b : -x 2 + 7 * x 4 = 0 := by
    linear_combination (norm := (ring_nf; simp [Complex.I_sq]))
      (-5 / 2 * Complex.I) * e5 + (5 / 2 * Complex.I) * e6
  have h57b : 7 * x 5 - x 7 = 0 := by linear_combination (5 / 2 : ℂ) * e5 + (5 / 2 : ℂ) * e6
  have h2 : x 2 = 0 := by linear_combination (7 / 48 : ℂ) * h24 + (1 / 48 : ℂ) * h24b
  have h4 : x 4 = 0 := by linear_combination (1 / 48 : ℂ) * h24 + (7 / 48 : ℂ) * h24b
  have h5 : x 5 = 0 := by linear_combination (-1 / 48 : ℂ) * h57 + (7 / 48 : ℂ) * h57b
  have h7 : x 7 = 0 := by linear_combination (-7 / 48 : ℂ) * h57 + (1 / 48 : ℂ) * h57b
  have h16a : -8 / 25 * x 1 - 8 / 25 * x 6 = 0 := by
    rw [h3, h2, h4, h5, h7, show x 0 = -2 * x 1 by linear_combination h01] at e8
    linear_combination e8
  have h16b : (-2 / 5 + 2 / 5 * Complex.I) * x 1 + (-2 / 5 - 2 / 5 * Complex.I) * x 6 = 0 := by
    rw [h3, h2, h4, h5, h7, show x 0 = -2 * x 1 by linear_combination h01] at e9
    linear_combination e9
  have h1 : x 1 = 0 := by
    have h1_aux : Complex.I * x 1 = 0 := by
      have hlin : Complex.I * x 1 =
          ((-25 / 16 * Complex.I - 25 / 16 : ℂ) * (-8 / 25 * x 1 - 8 / 25 * x 6) +
            (5 / 4 : ℂ) *
              ((-2 / 5 + 2 / 5 * Complex.I) * x 1 + (-2 / 5 - 2 / 5 * Complex.I) * x 6)) := by
        apply Complex.ext <;> simp <;> ring
      rw [h16a, h16b, mul_zero, mul_zero, add_zero] at hlin
      exact hlin
    exact (mul_eq_zero.mp h1_aux).resolve_left Complex.I_ne_zero
  have h6 : x 6 = 0 := by linear_combination (-25 / 8 : ℂ) * h16a - h1
  have h0 : x 0 = 0 := by linear_combination h01 - 2 * h1
  ext m
  have hxm : x m = 0 := by fin_cases m <;> assumption
  exact sub_eq_zero.mp hxm

end WitnessDynamics

/-! ### 3. Joint Non-Vacuity Theorem, Spectral Obstruction, and One-Electron Link -/

section JointNonVacuity

/-- Ground-truth 1RDM trajectory `Q_true s` computed from the 3D CI wave function. -/
noncomputable def witnessQTrue (s : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rdmMatrix (volume : Measure (EuclideanSpace ℝ (Fin 3))) (Measure.count : Measure (Fin 2))
    (ciWavefn witnessCIBasis (witnessWavefnCoeffs s)) witnessMolecularOrbitals

private lemma witnessQTrue_eq_rdmOfP (s : ℕ) :
    witnessQTrue s = rdmOfP witnessBTensor (fullDensityMatrix (witnessWavefnCoeffs s)) := by
  simpa only [witnessQTrue, witnessBTensor, witnessCIBasis, fullDensityMatrix_def] using
    rdmMatrix_eq_rdmOfP_ciBasisFn witnessMolecularOrbitals_isOrthonormalL2 witnessSpinBasis
      witnessSlaterEmb witnessCIUnit (witnessWavefnCoeffs s)

/-- Joint instantiation of `qpropsymm_exact`, `qpropsymmAffineMap_preserves_constraints`,
`tdciDelayOrbit_eq_of_qpropsymm`, `rdmRMSE_tdciDelayOrbit_eq_zero`, and
`rdmMAE_tdciDelayOrbit_eq_zero` on the concrete 3D two-electron system
(`nSteps = 3, l = 2, k = 1`). -/
theorem molecular_witness_joint_qpropsymm :
    let B := witnessBTensor
    let H := witnessHam
    let Δt := Real.pi / 2
    let pat := witnessZeroPattern
    let p₀ : Fin 4 := 0
    let G : ℕ → Matrix (Fin (4 * 4 - 1 - pat.numZeroEntries))
        (Fin 3 × (Fin 2 × Fin 2)) ℂ :=
      fun t ↦ (zeroReducedMatrix (tdciDelayMatrix (bMatrix B) H Δt 2 1 t) pat p₀).pinv
    let Q_model := tdciDelayOrbit B H Δt 2 1 pat p₀ G witnessQTrue
    p₀ ∉ pat.zeroDiag ∧
      (∀ s ≤ 3, (witnessQTrue s).IsHermitian ∧ (witnessQTrue s).trace = 2) ∧
      (∀ s ≤ 3, Q_model s = witnessQTrue s) ∧
      rdmRMSE Q_model witnessQTrue 2 3 = 0 ∧
      (∀ s ≤ 3, rdmMAE (Q_model s) (witnessQTrue s) = 0) := by
  intro B H Δt pat p₀ G Q_model
  have hp₀ : p₀ ∉ pat.zeroDiag := by decide
  have hHermP : ∀ s, (fullDensityMatrix (witnessWavefnCoeffs s)).IsHermitian := fun s ↦
    fullDensityMatrix_isHermitian _
  have hTrP : ∀ s, (fullDensityMatrix (witnessWavefnCoeffs s)).trace = 1 := fun s ↦ by
    simpa only [fullDensityMatrix_def, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
      dotProduct, Pi.star_apply, mul_comm] using witnessWavefnCoeffs_normSq s
  have hPstep : ∀ s, vecCol (fullDensityMatrix (witnessWavefnCoeffs (s + 1))) =
      tdciStepPropagator H Δt s *ᵥ vecCol (fullDensityMatrix (witnessWavefnCoeffs s)) := fun s ↦
    vecCol_fullDensityMatrix_step_of_schrodinger (witnessHam_isHermitian s)
      (witnessWavefnCoeffs_succ s)
  have hOrb : ∀ s ≤ 3, Q_model s = witnessQTrue s :=
    tdciDelayOrbit_eq_of_qpropsymm (l := 2) (k := 1) (nSteps := 3)
      (P := fun s ↦ fullDensityMatrix (witnessWavefnCoeffs s)) hp₀
      (fun s _ ↦ witnessHam_isHermitian s) (fun s _ ↦ hPstep s)
      (fun s _ ↦ witnessQTrue_eq_rdmOfP s) (fun t _ _ ↦ hHermP t) (fun t _ _ ↦ hTrP t)
      (fun t _ _ ↦ witnessZeroPattern_satisfied t)
      (fun t h1 h2 ↦ by
        obtain rfl : t = 2 := by omega
        exact witnessZeroReducedMatrix_rank)
      (fun _ _ _ ↦ rfl)
  refine ⟨hp₀, fun s _ ↦ ?_, hOrb, ?_, fun s hs ↦ ?_⟩
  · rw [witnessQTrue_eq_rdmOfP s]
    exact ⟨rdmOfP_isHermitian
      (bTensor_conj_swap witnessMolecularOrbitals_isOrthonormalL2 witnessSpinBasis
        witnessSlaterEmb witnessCIUnit) (hHermP s),
      rdmOfP_trace_eq witnessMolecularOrbitals_isOrthonormalL2 witnessSpinBasis
        (fun _ _ h ↦ witnessSlaterEmb_range_ne h) witnessCIUnit_mem_unitaryGroup (hTrP s)⟩
  · exact rdmRMSE_tdciDelayOrbit_eq_zero (l := 2) (k := 1) (nSteps := 3)
      (P := fun s ↦ fullDensityMatrix (witnessWavefnCoeffs s)) hp₀
      (fun s _ ↦ witnessHam_isHermitian s) (fun s _ ↦ hPstep s)
      (fun s _ ↦ witnessQTrue_eq_rdmOfP s) (fun t _ _ ↦ hHermP t) (fun t _ _ ↦ hTrP t)
      (fun t _ _ ↦ witnessZeroPattern_satisfied t)
      (fun t h1 h2 ↦ by
        obtain rfl : t = 2 := by omega
        exact witnessZeroReducedMatrix_rank)
      (fun _ _ _ ↦ rfl)
  · rw [hOrb s hs, rdmMAE_def]; simp

/-- Concrete LvN spectral obstruction: `witnessQTrue 0` and `witnessQTrue 1` have distinct
characteristic polynomials (`det = 576 / 625 ≠ 40744 / 50625`), so no Hermitian Hamiltonian
satisfies the Liouville–von Neumann equation along any trajectory connecting them. -/
theorem witness_rdm_spectral_obstruction :
    let Q_interp : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s ↦ ((1 - s : ℝ) : ℂ) • witnessQTrue 0 + (s : ℂ) • witnessQTrue 1
    (witnessQTrue 1).charpoly ≠ (witnessQTrue 0).charpoly ∧
      ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧
        ∀ s : ℝ, HasDerivAt Q_interp (-Complex.I • (H * Q_interp s - Q_interp s * H)) s := by
  intro Q_interp
  have hQ0 : witnessQTrue 0 = !![(18 / 25 : ℂ), 0; 0, 32 / 25] := by
    rw [witnessQTrue_eq_rdmOfP 0, witnessBTensor_eq_alg]
    ext b c
    simp only [rdmOfP_apply, fullDensityMatrix_apply, witnessWavefnCoeffs_zero,
      Fin.sum_univ_four]
    fin_cases b <;> fin_cases c <;>
      simp [witnessBAlg_eval, witnessBMat]
  have hQ1 : witnessQTrue 1 =
      !![(266 / 225 : ℂ), 2 / 45 + 2 / 5 * Complex.I;
         2 / 45 - 2 / 5 * Complex.I, 184 / 225] := by
    have hcoeff1 : witnessWavefnCoeffs 1 =
        ![1 / 9 * Complex.I, 0, 2 / 3 - 2 / 9 * Complex.I, -2 / 3 - 2 / 9 * Complex.I] := by
      rw [witnessWavefnCoeffs_succ 0, witnessWavefnCoeffs_zero, exp_witnessHam_zero]
      ext i
      fin_cases i <;>
        simp [witnessU1, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [witnessQTrue_eq_rdmOfP 1, witnessBTensor_eq_alg]
    ext b c
    simp only [rdmOfP_apply, fullDensityMatrix_apply, hcoeff1, Fin.sum_univ_four]
    fin_cases b <;> fin_cases c <;> apply Complex.ext <;>
      simp [witnessBAlg_eval, witnessBMat] <;> norm_num
  have hdet0 : (witnessQTrue 0).det = 576 / 625 := by
    rw [hQ0, Matrix.det_fin_two]; norm_num
  have hdet1 : (witnessQTrue 1).det = 40744 / 50625 := by
    rw [hQ1, Matrix.det_fin_two]; apply Complex.ext <;> simp <;> norm_num
  have hcp : (witnessQTrue 1).charpoly ≠ (witnessQTrue 0).charpoly := by
    intro h
    have hev := congrArg (Polynomial.eval 0) h
    simp only [Matrix.charpoly_fin_two, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_sub, neg_zero, zero_add] at hev
    rw [hdet1, hdet0] at hev
    norm_num at hev
  have hQ0eq : Q_interp 0 = witnessQTrue 0 := by simp [Q_interp]
  have hQ1eq : Q_interp 1 = witnessQTrue 1 := by simp [Q_interp]
  refine ⟨hcp, not_lvn_const_of_charpoly_ne (t := (1 : ℝ)) (by rwa [hQ1eq, hQ0eq])⟩

/-- Instantiation of `oneElectron_qprop_memoryless_sto3g` on the 3D Gaussian–Hermite spatial
orbitals and spin basis. -/
theorem witness_oneElectron_memoryless
    (h1 : Matrix (Fin 2) (Fin 2) ℂ) (Δt : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℂ) :
    let Btilde := pairedBMatrix (volume : Measure (EuclideanSpace ℝ (Fin 3)))
      (Measure.count : Measure (Fin 2)) witnessMolecularOrbitals witnessSpinAlpha
      witnessSpinBeta (witnessCIUnit.reindex (pairedDetIdx 2).symm (pairedDetIdx 2).symm)
    let H := oneElectronFullHam
      (witnessCIUnit.reindex (pairedDetIdx 2).symm (pairedDetIdx 2).symm) h1
    (Btilde * (NormedSpace.exp ((Complex.I * (Δt : ℂ)) • Hᵀ) ⊗ₖ
        NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • H)) * Btilde.pinv) *ᵥ vecCol Q =
      vecCol (NormedSpace.exp ((-Complex.I * (Δt : ℂ)) • h1) * Q *
        NormedSpace.exp ((Complex.I * (Δt : ℂ)) • h1)) := by
  have hC : witnessCIUnit.reindex (pairedDetIdx 2).symm (pairedDetIdx 2).symm ∈
      Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have h4 : witnessCIUnitᴴ * witnessCIUnit = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp witnessCIUnit_mem_unitaryGroup
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Matrix.one_apply]
    have hsum : (∑ j : Fin 2 × Fin 2,
        star (witnessCIUnit (pairedDetIdx 2 j) (pairedDetIdx 2 (a, b))) *
          witnessCIUnit (pairedDetIdx 2 j) (pairedDetIdx 2 (c, d))) =
        ∑ q : Fin 4, star (witnessCIUnit q (pairedDetIdx 2 (a, b))) *
          witnessCIUnit q (pairedDetIdx 2 (c, d)) :=
      (pairedDetIdx 2).sum_comp fun q ↦
        star (witnessCIUnit q (pairedDetIdx 2 (a, b))) * witnessCIUnit q (pairedDetIdx 2 (c, d))
    rw [hsum]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun h4 (pairedDetIdx 2 (a, b))) (pairedDetIdx 2 (c, d))
  exact oneElectron_qprop_memoryless_sto3g witnessMolecularOrbitals_isOrthonormalL2
    witnessSpinBasis hC h1 Δt Q

end JointNonVacuity

end Papers.arxiv_2403_15596
