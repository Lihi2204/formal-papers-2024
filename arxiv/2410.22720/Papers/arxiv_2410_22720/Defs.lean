module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# APFC Lattices, Differential Operators, and Energy Functionals

Core carriers, reciprocal-lattice constructions, envelope differential operators, variational
potentials, and concrete two-dimensional triangular and three-dimensional body-centered cubic (BCC)
lattice symmetries for the Amplitude Expansion Phase Field Crystal (APFC) model of
`arXiv:2410.22720v3`.

## Main declarations

- `Papers.arxiv_2410_22720.bravaisVec`, `reciprocalBasisVec`, `reciprocalVec`,
  `planeWaveExpansion`: Bravais and reciprocal lattice vectors in `EuclideanSpace ℝ (Fin d)`,
  biorthogonality `inner_basis_reciprocalBasisVec`, integer phase pairing
  `inner_reciprocalVec_bravaisVec`, `exp_I_inner_reciprocalVec_bravaisVec`, and Bravais translation
  invariance `planeWave_periodic_bravaisVec`.
- `Papers.arxiv_2410_22720.PfcCoefficients`, `benchmarkPfc`, `pfcEnergy`, `pfcChemPotential`:
  Phase Field Crystal (PFC) free-energy parameters, benchmark choice, Swift-Hohenberg free-energy
  functional, and chemical potential.
- `Papers.arxiv_2410_22720.apfcDensity`, `amplitudeSq`, `amplitudeSqField`, `apfcSigmaOp`,
  `apfcLinOp`: APFC plane-wave density reconstruction, total squared-amplitude order parameter, and
  envelope operators `ς_j = Δ + 2i k_j · ∇` and `L_j = ς_j - ‖k_j‖²`.
- `Papers.arxiv_2410_22720.CrystalSymmetry`, `apfcEnergy`, `apfcVarDeriv`, `apfcRhs`,
  `IsApfcSolutionOn`: general `M`-mode crystal symmetry carrier, APFC free-energy functional,
  variational derivative, evolution right-hand side, and classical PDE solution predicate.
- `Papers.arxiv_2410_22720.triWavevec`, `triCrystalSymmetry`, `bccWavevec`, `bccUnitWavevec`,
  `bccSymmetryPotential`, `bccLiteralPrintedPotential`, `bccCrystalSymmetry`: concrete 2D
  triangular (`M = 3`) and 3D BCC (`M = 6`) reciprocal wavevectors and symmetry potentials.

## Source correspondence

- `sec:Reciprocal Lattice` (`template.tex`, lines 846-893; `eqn:wave expansion`,
  `eqn:invariant under lattice translation`): `bravaisVec`, `reciprocalBasisVec`, `reciprocalVec`,
  `inner_basis_reciprocalBasisVec`, `inner_reciprocalVec_bravaisVec`,
  `exp_I_inner_reciprocalVec_bravaisVec`, `planeWaveExpansion`, `planeWave_periodic_bravaisVec`.
- `sec:APFC Model` (`template.tex`, lines 157-256; `eqn:energyfunctional`, `eqn:apfcdensity`,
  `eqn:pfcdynamics`, `eqn:apfc origin`, `eqn:apfcdynamics`, `eqn:apfcdynamics-rightterm`,
  `eqn:energyfunctionalineta`, `eqn:A2`): `PfcCoefficients`, `pfcEnergy`, `pfcChemPotential`,
  `apfcDensity`, `amplitudeSq`, `amplitudeSqField`, `apfcSigmaOp`, `apfcLinOp`, `CrystalSymmetry`,
  `apfcEnergy`, `apfcVarDeriv`, `apfcRhs`, `IsApfcSolutionOn`.
- `ex` and `sec:sub:apd` (`template.tex`, lines 284-321, 546, 944-1029; `eqn:fs123`, `eqn:fs456`):
  `benchmarkPfc`, `triWavevec`, `triCrystalSymmetry`, `bccWavevec`, `bccUnitWavevec`,
  `bccSymmetryPotential`, `bccLiteralPrintedPotential`, `bccCrystalSymmetry`.

## Formalization Notes

- In `ex` (`template.tex`, line 309) and Appendix B.1.1 (`template.tex`, line 985), the first cubic
  monomial of `f^s_bcc` is printed as `η₁* η₂ η₃` (for which `k₂ + k₃ - k₁ = (0, 0, 2) ≠ 0`),
  whereas the variational-derivative calculation on lines 995 and 1001 (`eqn:fs123`) differentiates
  the resonant triad `η₁* η₂ η₄` (`k₂ + k₄ - k₁ = 0`). Both `bccSymmetryPotential` (the resonant
  potential matching all six printed derivatives in `eqn:fs123`-`eqn:fs456`) and
  `bccLiteralPrintedPotential` are recorded here.
- In Appendix B.1.1 (`template.tex`, lines 978-979), the BCC reciprocal vectors `bccWavevec` have
  Euclidean norm `√2`, while the normalized family `bccUnitWavevec` has unit norm.
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian
open MeasureTheory

/-! ### Appendix A: Bravais and Reciprocal Lattices -/

/-- Bravais lattice vector `R_n = ∑ i, n_i b_i` associated with a real basis `b` of `ℝ^d` and
integer coordinates `n : Fin d → ℤ`. -/
noncomputable def bravaisVec {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, (n i : ℝ) • b i

theorem bravaisVec_def {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (n : Fin d → ℤ) :
    bravaisVec b n = ∑ i : Fin d, (n i : ℝ) • b i := by
  rfl

@[simp]
theorem bravaisVec_zero {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    bravaisVec b 0 = 0 := by
  simp [bravaisVec]

theorem bravaisVec_add {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (m n : Fin d → ℤ) :
    bravaisVec b (m + n) = bravaisVec b m + bravaisVec b n := by
  simp [bravaisVec, add_smul, Finset.sum_add_distrib]

theorem bravaisVec_neg {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (n : Fin d → ℤ) :
    bravaisVec b (-n) = -bravaisVec b n := by
  simp [bravaisVec, neg_smul, Finset.sum_neg_distrib]

/-- Primitive reciprocal lattice basis vector `b*_j ∈ ℝ^d` satisfying `⟪b_i, b*_j⟫ = 2π δ_{ij}`,
constructed via Riesz duality from the `j`-th coordinate functional of `b`. -/
noncomputable def reciprocalBasisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  (2 * Real.pi) •
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
      (LinearMap.toContinuousLinearMap (b.coord j))

theorem reciprocalBasisVec_def {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (j : Fin d) :
    reciprocalBasisVec b j =
      (2 * Real.pi) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
          (LinearMap.toContinuousLinearMap (b.coord j)) := by
  rfl

/-- Biorthogonality relation `b_i · b*_j = 2π δ_{ij}` between primitive Bravais and reciprocal
basis vectors. -/
@[simp]
theorem inner_basis_reciprocalBasisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (i j : Fin d) :
    ⟪b i, reciprocalBasisVec b j⟫_ℝ = if i = j then 2 * Real.pi else 0 := by
  rw [reciprocalBasisVec, real_inner_smul_right, real_inner_comm,
    InnerProductSpace.toDual_symm_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> ring

@[simp]
theorem inner_reciprocalBasisVec_basis {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (j i : Fin d) :
    ⟪reciprocalBasisVec b j, b i⟫_ℝ = if j = i then 2 * Real.pi else 0 := by
  rw [real_inner_comm, inner_basis_reciprocalBasisVec]
  simp_rw [eq_comm]

/-- The primitive reciprocal basis vectors are linearly independent over `ℝ`. -/
theorem linearIndependent_reciprocalBasisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    LinearIndependent ℝ (reciprocalBasisVec b) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : ⟪b i, ∑ j : Fin d, c j • reciprocalBasisVec b j⟫_ℝ = 0 := by
    rw [hc, inner_zero_right]
  rw [inner_sum] at h0
  simp only [real_inner_smul_right, inner_basis_reciprocalBasisVec, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
  exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero)

/-- Reciprocal lattice vector `G_m = ∑ j, m_j b*_j` with integer coefficients `m : Fin d → ℤ`. -/
noncomputable def reciprocalVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, (m j : ℝ) • reciprocalBasisVec b j

theorem reciprocalVec_def {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m : Fin d → ℤ) :
    reciprocalVec b m = ∑ j : Fin d, (m j : ℝ) • reciprocalBasisVec b j := by
  rfl

@[simp]
theorem reciprocalVec_zero {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    reciprocalVec b 0 = 0 := by
  simp [reciprocalVec]

theorem reciprocalVec_add {d : ℕ} (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (m₁ m₂ : Fin d → ℤ) :
    reciprocalVec b (m₁ + m₂) = reciprocalVec b m₁ + reciprocalVec b m₂ := by
  simp [reciprocalVec, add_smul, Finset.sum_add_distrib]

/-- Pairing identity `G_m · R_n = 2π ∑ i, m_i n_i` between reciprocal and Bravais lattice
vectors. -/
theorem inner_reciprocalVec_bravaisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m n : Fin d → ℤ) :
    ⟪reciprocalVec b m, bravaisVec b n⟫_ℝ = 2 * Real.pi * ∑ i : Fin d, (m i * n i : ℝ) := by
  simp only [reciprocalVec, bravaisVec, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, inner_reciprocalBasisVec_basis]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Every reciprocal-Bravais inner product `G_m · R_n` is an integer multiple `2π N` (`N ∈ ℤ`). -/
theorem inner_reciprocalVec_bravaisVec_int {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m n : Fin d → ℤ) :
    ⟪reciprocalVec b m, bravaisVec b n⟫_ℝ =
      2 * Real.pi * ((∑ i : Fin d, m i * n i : ℤ) : ℝ) := by
  rw [inner_reciprocalVec_bravaisVec]
  push_cast
  rfl

/-- Unit complex exponential identity `exp(i G_m · R_n) = 1` for all `m, n : Fin d → ℤ`. -/
@[simp]
theorem exp_I_inner_reciprocalVec_bravaisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (m n : Fin d → ℤ) :
    Complex.exp (Complex.I * (⟪reciprocalVec b m, bravaisVec b n⟫_ℝ : ℂ)) = 1 := by
  rw [inner_reciprocalVec_bravaisVec_int, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  have h :
      Complex.I * (2 * (Real.pi : ℂ) * ((∑ i : Fin d, m i * n i : ℤ) : ℂ)) =
        ((∑ i : Fin d, m i * n i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- Reciprocal-lattice plane-wave series `f(r) = ∑' m, c_m exp(i G_m · r)`. -/
noncomputable def planeWaveExpansion {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' m : Fin d → ℤ, c m * Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ))

theorem planeWaveExpansion_def {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (c : (Fin d → ℤ) → ℂ) :
    planeWaveExpansion b c =
      fun r ↦ ∑' m : Fin d → ℤ, c m * Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ)) := by
  rfl

theorem planeWaveExpansion_apply {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    planeWaveExpansion b c r =
      ∑' m : Fin d → ℤ, c m * Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ)) := by
  rfl

/-- Summability of the reciprocal plane-wave terms at `r` is equivalent to summability of `c`. -/
theorem summable_planeWaveTerm_iff {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    Summable (fun m ↦ c m * Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ))) ↔
      Summable c := by
  have hnorm :
      (fun m ↦ ‖c m * Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ))‖) =
        fun m ↦ ‖c m‖ := by
    ext m
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [← summable_norm_iff, hnorm, summable_norm_iff]

/-- Any function represented by a reciprocal-lattice plane-wave series is invariant under
translation by every Bravais lattice vector `R_n`. -/
theorem planeWave_periodic_bravaisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {c : (Fin d → ℤ) → ℂ}
    (hf : ∀ r, f r =
      ∑' m : Fin d → ℤ, c m * Complex.exp (Complex.I * (⟪reciprocalVec b m, r⟫_ℝ : ℂ)))
    (r : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    f (r + bravaisVec b n) = f r := by
  rw [hf (r + bravaisVec b n), hf r]
  refine tsum_congr fun m ↦ ?_
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add,
    exp_I_inner_reciprocalVec_bravaisVec, mul_one]

@[simp]
theorem planeWaveExpansion_add_bravaisVec {d : ℕ}
    (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (c : (Fin d → ℤ) → ℂ) (r : EuclideanSpace ℝ (Fin d)) (n : Fin d → ℤ) :
    planeWaveExpansion b c (r + bravaisVec b n) = planeWaveExpansion b c r :=
  planeWave_periodic_bravaisVec b (fun _ ↦ by rfl) r n

/-! ### Section 2: PFC and APFC Carriers, Operators, and Energy Functionals -/

/-- Physical parameters `(B₀, Bₓ, γ, v)` of the Phase Field Crystal (PFC) and Amplitude
Expansion PFC (APFC) free-energy functionals. -/
@[ext]
structure PfcCoefficients where
  /-- Homogeneous quadratic coupling parameter `B₀`. -/
  bZero : ℝ
  /-- Elastic gradient coupling parameter `Bₓ`. -/
  bX : ℝ
  /-- Cubic symmetry-breaking parameter `γ`. -/
  gamma : ℝ
  /-- Quartic stabilization parameter `v`. -/
  coeffV : ℝ

/-- Benchmark PFC parameter values `(B₀, Bₓ, γ, v) = (0.02, 0.98, 1/3, 1/3)` used in the 2D
triangular and 3D BCC dislocation simulations. -/
noncomputable def benchmarkPfc : PfcCoefficients :=
  ⟨0.02, 0.98, 1 / 3, 1 / 3⟩

theorem benchmarkPfc_def : benchmarkPfc = ⟨0.02, 0.98, 1 / 3, 1 / 3⟩ := by rfl
@[simp] theorem benchmarkPfc_bZero : benchmarkPfc.bZero = 0.02 := by rfl
@[simp] theorem benchmarkPfc_bX : benchmarkPfc.bX = 0.98 := by rfl
@[simp] theorem benchmarkPfc_gamma : benchmarkPfc.gamma = 1 / 3 := by rfl
@[simp] theorem benchmarkPfc_coeffV : benchmarkPfc.coeffV = 1 / 3 := by rfl

/-- Dimensionless PFC free-energy functional
`F_n = |Ω|⁻¹ ∫_Ω [B₀/2 u² + Bₓ/2 u (1 + Δ)² u - γ/3 u³ + v/4 u⁴] dr`. -/
noncomputable def pfcEnergy (p : PfcCoefficients) {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (volume.real Ω)⁻¹ * ∫ r in Ω,
    (p.bZero / 2 * u r ^ 2 + p.bX / 2 * u r * (u r + 2 * Δ u r + Δ (Δ u) r) -
      p.gamma / 3 * u r ^ 3 + p.coeffV / 4 * u r ^ 4)

theorem pfcEnergy_def (p : PfcCoefficients) {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    pfcEnergy p Ω = fun (u : EuclideanSpace ℝ (Fin d) → ℝ) ↦ (volume.real Ω)⁻¹ * ∫ r in Ω,
      (p.bZero / 2 * u r ^ 2 + p.bX / 2 * u r * (u r + 2 * Δ u r + Δ (Δ u) r) -
        p.gamma / 3 * u r ^ 3 + p.coeffV / 4 * u r ^ 4) := by
  rfl

@[simp]
theorem pfcEnergy_apply (p : PfcCoefficients) {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pfcEnergy p Ω u = (volume.real Ω)⁻¹ * ∫ r in Ω,
      (p.bZero / 2 * u r ^ 2 + p.bX / 2 * u r * (u r + 2 * Δ u r + Δ (Δ u) r) -
        p.gamma / 3 * u r ^ 3 + p.coeffV / 4 * u r ^ 4) := by
  rfl

/-- Pointwise PFC chemical potential `δF_n / δn = B₀ u + Bₓ (1 + Δ)² u - γ u² + v u³`. -/
noncomputable def pfcChemPotential (p : PfcCoefficients) {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.bZero * u r + p.bX * (u r + 2 * Δ u r + Δ (Δ u) r) -
    p.gamma * u r ^ 2 + p.coeffV * u r ^ 3

theorem pfcChemPotential_def (p : PfcCoefficients) {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    pfcChemPotential p u = fun r ↦
      p.bZero * u r + p.bX * (u r + 2 * Δ u r + Δ (Δ u) r) -
        p.gamma * u r ^ 2 + p.coeffV * u r ^ 3 := by
  rfl

@[simp]
theorem pfcChemPotential_apply (p : PfcCoefficients) {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    pfcChemPotential p u r =
      p.bZero * u r + p.bX * (u r + 2 * Δ u r + Δ (Δ u) r) -
        p.gamma * u r ^ 2 + p.coeffV * u r ^ 3 := by
  rfl

/-- APFC plane-wave atomic density expansion
`n(r) = n₀(r) + ∑ j, Re(η_j(r) e^{i k_j · r} + conj(η_j(r)) e^{-i k_j · r})`. -/
noncomputable def apfcDensity {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  nZero r + ∑ j : Fin M,
    (η j r * Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) +
      starRingEnd ℂ (η j r) * Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ))).re

theorem apfcDensity_def {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) :
    apfcDensity k nZero η = fun r ↦ nZero r + ∑ j : Fin M,
      (η j r * Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) +
        starRingEnd ℂ (η j r) * Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ))).re := by
  rfl

@[simp]
theorem apfcDensity_apply {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcDensity k nZero η r = nZero r + ∑ j : Fin M,
      (η j r * Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) +
        starRingEnd ℂ (η j r) * Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ))).re := by
  rfl

private lemma conj_planeWave_term (z : ℂ) (θ : ℝ) :
    starRingEnd ℂ (z * Complex.exp (Complex.I * (θ : ℂ))) =
      starRingEnd ℂ z * Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp

/-- The complex plane-wave sum `n₀(r) + ∑ j, (η_j e^{i k_j · r} + η_j* e^{-i k_j · r})` is
purely real (its imaginary part vanishes identically). -/
theorem apfcDensity_complex_im_eq_zero {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    ((nZero r : ℂ) + ∑ j : Fin M,
      (η j r * Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) +
        starRingEnd ℂ (η j r) * Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)))).im = 0 := by
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← conj_planeWave_term]
  simp
  ring

/-- Coercing `apfcDensity` to `ℂ` recovers the exact unprojected complex plane-wave sum. -/
theorem apfcDensity_coe_complex {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    (apfcDensity k nZero η r : ℂ) = (nZero r : ℂ) + ∑ j : Fin M,
      (η j r * Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) +
        starRingEnd ℂ (η j r) * Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ))) := by
  apply Complex.ext
  · simp [Complex.re_sum]
  · rw [Complex.ofReal_im, apfcDensity_complex_im_eq_zero]

/-- Real-part identity `apfcDensity k nZero η r = nZero r + 2 ∑ j, Re(η_j(r) e^{i k_j · r})`. -/
theorem apfcDensity_eq_two_mul_re {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcDensity k nZero η r =
      nZero r + 2 * ∑ j : Fin M, (η j r * Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ))).re := by
  rw [apfcDensity_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← conj_planeWave_term, Complex.add_conj]
  simp [two_mul]

/-- Total squared-amplitude order parameter `A²(z) = 2 ∑ j, ‖z_j‖²`. -/
noncomputable def amplitudeSq {M : ℕ} (z : Fin M → ℂ) : ℝ :=
  2 * ∑ j : Fin M, ‖z j‖ ^ 2

theorem amplitudeSq_def {M : ℕ} : (@amplitudeSq M) = fun z ↦ 2 * ∑ j : Fin M, ‖z j‖ ^ 2 := by rfl

@[simp]
theorem amplitudeSq_apply {M : ℕ} (z : Fin M → ℂ) : amplitudeSq z = 2 * ∑ j : Fin M, ‖z j‖ ^ 2 := by
  rfl

theorem amplitudeSq_nonneg {M : ℕ} (z : Fin M → ℂ) : 0 ≤ amplitudeSq z :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Spatial field `A²(r) = 2 ∑ j, ‖η_j(r)‖²` measuring crystalline order across defects. -/
noncomputable def amplitudeSqField {d M : ℕ}
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  amplitudeSq (fun j ↦ η j r)

theorem amplitudeSqField_def {d M : ℕ} (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) :
    amplitudeSqField η = fun r ↦ amplitudeSq (fun j ↦ η j r) := by
  rfl

@[simp]
theorem amplitudeSqField_apply {d M : ℕ} (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (r : EuclideanSpace ℝ (Fin d)) :
    amplitudeSqField η r = amplitudeSq (fun j ↦ η j r) := by
  rfl

/-- Second-order APFC covariant envelope operator `ς_k u(r) = Δ u(r) + 2 i Df(r)(k)`. -/
noncomputable def apfcSigmaOp {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Δ u r + 2 * Complex.I * fderiv ℝ u r k

theorem apfcSigmaOp_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    apfcSigmaOp k u = fun r ↦ Δ u r + 2 * Complex.I * fderiv ℝ u r k := by
  rfl

@[simp]
theorem apfcSigmaOp_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k u r = Δ u r + 2 * Complex.I * fderiv ℝ u r k := by
  rfl

/-- Shifted envelope Laplacian `L_k u(r) = (Δ + 2 i k · ∇ - ‖k‖²) u(r)`. -/
noncomputable def apfcLinOp {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  apfcSigmaOp k u r - (‖k‖ ^ 2 : ℂ) * u r

theorem apfcLinOp_def {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) :
    apfcLinOp k u = fun r ↦ apfcSigmaOp k u r - (‖k‖ ^ 2 : ℂ) * u r := by
  rfl

@[simp]
theorem apfcLinOp_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcLinOp k u r = apfcSigmaOp k u r - (‖k‖ ^ 2 : ℂ) * u r := by
  rfl

/-- Lattice symmetry configuration for an `M`-mode APFC model in `ℝ^d`, packaging the active
reciprocal wavevectors `k_j`, the real symmetry-adapted polynomial potential `f^s(η, η*)`, and
its Wirtinger variational derivatives `δf^s / δη_j*`. -/
@[ext]
structure CrystalSymmetry (d M : ℕ) where
  /-- Active reciprocal-lattice wavevectors `k_1, ..., k_M`. -/
  wavevec : Fin M → EuclideanSpace ℝ (Fin d)
  /-- Real symmetry-adapted polynomial potential density `f^s(η, η*)`. -/
  symPotential : PfcCoefficients → (Fin M → ℂ) → ℝ
  /-- Pointwise Wirtinger derivative `δf^s / δη_j*` with respect to `conj (η_j)`. -/
  symVarDeriv : PfcCoefficients → Fin M → (Fin M → ℂ) → ℂ

/-- APFC free-energy functional
`F = |Ω|⁻¹ ∫_Ω [B₀/2 A² + 3v/4 A⁴ + ∑ j (Bₓ ‖ς_j η_j‖² - 3v/2 ‖η_j‖⁴) + f^s(η, η*)] dr`. -/
noncomputable def apfcEnergy (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) : ℝ :=
  (volume.real Ω)⁻¹ * ∫ r in Ω,
    (p.bZero / 2 * amplitudeSq (fun j ↦ η j r) +
      3 * p.coeffV / 4 * amplitudeSq (fun j ↦ η j r) ^ 2 +
      ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (η j) r‖ ^ 2 -
        3 * p.coeffV / 2 * ‖η j r‖ ^ 4) +
      S.symPotential p (fun j ↦ η j r))

theorem apfcEnergy_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    apfcEnergy p S Ω = fun η ↦ (volume.real Ω)⁻¹ * ∫ r in Ω,
      (p.bZero / 2 * amplitudeSq (fun j ↦ η j r) +
        3 * p.coeffV / 4 * amplitudeSq (fun j ↦ η j r) ^ 2 +
        ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (η j) r‖ ^ 2 -
          3 * p.coeffV / 2 * ‖η j r‖ ^ 4) +
        S.symPotential p (fun j ↦ η j r)) := by
  rfl

@[simp]
theorem apfcEnergy_apply (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) :
    apfcEnergy p S Ω η = (volume.real Ω)⁻¹ * ∫ r in Ω,
      (p.bZero / 2 * amplitudeSq (fun j ↦ η j r) +
        3 * p.coeffV / 4 * amplitudeSq (fun j ↦ η j r) ^ 2 +
        ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (η j) r‖ ^ 2 -
          3 * p.coeffV / 2 * ‖η j r‖ ^ 4) +
        S.symPotential p (fun j ↦ η j r)) := by
  rfl

/-- Pointwise variational derivative `δF / δη_j*` of the APFC free energy:
`[B₀ + Bₓ ς_j² + 3v (A² - ‖η_j‖²)] η_j + δf^s / δη_j*`. -/
noncomputable def apfcVarDeriv (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M)
    (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (p.bZero : ℂ) * η j r +
    (p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (apfcSigmaOp (S.wavevec j) (η j)) r +
    (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
    S.symVarDeriv p j (fun l ↦ η l r)

theorem apfcVarDeriv_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) :
    apfcVarDeriv p S η j = fun r ↦
      (p.bZero : ℂ) * η j r +
        (p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (apfcSigmaOp (S.wavevec j) (η j)) r +
        (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
        S.symVarDeriv p j (fun l ↦ η l r) := by
  rfl

@[simp]
theorem apfcVarDeriv_apply (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcVarDeriv p S η j r =
      (p.bZero : ℂ) * η j r +
        (p.bX : ℂ) * apfcSigmaOp (S.wavevec j) (apfcSigmaOp (S.wavevec j) (η j)) r +
        (3 * p.coeffV * (amplitudeSq (fun l ↦ η l r) - ‖η j r‖ ^ 2) : ℂ) * η j r +
        S.symVarDeriv p j (fun l ↦ η l r) := by
  rfl

/-- Long-wavelength APFC evolution right-hand side `-‖k_j‖² (δF / δη_j*)`. -/
noncomputable def apfcRhs (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M)
    (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) * apfcVarDeriv p S η j r

theorem apfcRhs_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M) :
    apfcRhs p S η j = fun r ↦ -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) * apfcVarDeriv p S η j r := by
  rfl

@[simp]
theorem apfcRhs_apply (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (j : Fin M)
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcRhs p S η j r = -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) * apfcVarDeriv p S η j r := by
  rfl

/-- Classical solution predicate for the fourth-order parabolic APFC system
`∂_t η_j = -‖k_j‖² (δF / δη_j*)` on spatial domain `U ⊆ ℝ^d` and time set `I ⊆ ℝ`. -/
def IsApfcSolutionOn (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) : Prop :=
  ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 4 (fun r ↦ η j r t) U) ∧
    (∀ r ∈ U, ∀ t ∈ I,
      HasDerivWithinAt (fun s ↦ η j r s) (apfcRhs p S (fun l x ↦ η l x t) j r) I t)

theorem isApfcSolutionOn_def (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    IsApfcSolutionOn p S U I η =
      (∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 4 (fun r ↦ η j r t) U) ∧
        (∀ r ∈ U, ∀ t ∈ I,
          HasDerivWithinAt (fun s ↦ η j r s) (apfcRhs p S (fun l x ↦ η l x t) j r) I t)) := by
  rfl

@[simp]
theorem isApfcSolutionOn_iff (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (U : Set (EuclideanSpace ℝ (Fin d))) (I : Set ℝ)
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ) :
    IsApfcSolutionOn p S U I η ↔
      ∀ j : Fin M, (∀ t ∈ I, ContDiffOn ℝ 4 (fun r ↦ η j r t) U) ∧
        (∀ r ∈ U, ∀ t ∈ I,
          HasDerivWithinAt (fun s ↦ η j r s) (apfcRhs p S (fun l x ↦ η l x t) j r) I t) := by
  rfl

/-! ### Example 1: 2D Triangular Lattice (`d = 2`, `M = 3`) -/

/-- Reciprocal-space unit wavevectors `k₁ = (-√3/2, -1/2)`, `k₂ = (0, 1)`, `k₃ = (√3/2, -1/2)`
of the two-dimensional triangular lattice (`M = 3`). -/
noncomputable def triWavevec : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2]
  | 1 => WithLp.toLp 2 ![0, 1]
  | 2 => WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2]

theorem triWavevec_def :
    triWavevec = fun j : Fin 3 ↦ match j with
      | 0 => WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2]
      | 1 => WithLp.toLp 2 ![0, 1]
      | 2 => WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2] := by
  ext j i
  fin_cases j <;> rfl

@[simp]
theorem triWavevec_zero : triWavevec 0 = WithLp.toLp 2 ![-Real.sqrt 3 / 2, -1 / 2] := by rfl

@[simp]
theorem triWavevec_one : triWavevec 1 = WithLp.toLp 2 ![0, 1] := by rfl

@[simp]
theorem triWavevec_two : triWavevec 2 = WithLp.toLp 2 ![Real.sqrt 3 / 2, -1 / 2] := by rfl

/-- Each triangular-lattice reciprocal wavevector has unit Euclidean norm. -/
@[simp]
theorem norm_triWavevec (j : Fin 3) : ‖triWavevec j‖ = 1 := by
  have hsq : ‖triWavevec j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    fin_cases j <;> simp [triWavevec] <;> nlinarith
  nlinarith [norm_nonneg (triWavevec j)]

/-- Resonant triad closure `k₁ + k₂ + k₃ = 0` of the triangular-lattice wavevectors. -/
theorem sum_triWavevec : ∑ j : Fin 3, triWavevec j = 0 := by
  ext i
  rw [WithLp.ofLp_sum, WithLp.ofLp_zero, Fin.sum_univ_three]
  fin_cases i <;> simp [triWavevec] <;> ring

/-- Symmetry configuration of the 2D triangular lattice (`d = 2`, `M = 3`), with cubic resonant
potential `f^s_tri = -2γ Re(z₀ z₁ z₂ + conj(z₀ z₁ z₂))` and Wirtinger derivatives
`-2γ ∏_{i ≠ j} conj(z_i)`. -/
noncomputable def triCrystalSymmetry : CrystalSymmetry 2 3 where
  wavevec := triWavevec
  symPotential p z :=
    -2 * p.gamma * (z 0 * z 1 * z 2 + starRingEnd ℂ (z 0 * z 1 * z 2)).re
  symVarDeriv p j z :=
    -2 * (p.gamma : ℂ) * ∏ i ∈ Finset.univ.erase j, starRingEnd ℂ (z i)

theorem triCrystalSymmetry_def :
    triCrystalSymmetry =
      { wavevec := triWavevec
        symPotential := fun p z ↦
          -2 * p.gamma * (z 0 * z 1 * z 2 + starRingEnd ℂ (z 0 * z 1 * z 2)).re
        symVarDeriv := fun p j z ↦
          -2 * (p.gamma : ℂ) * ∏ i ∈ Finset.univ.erase j, starRingEnd ℂ (z i) } := by
  rfl

@[simp] theorem triCrystalSymmetry_wavevec : triCrystalSymmetry.wavevec = triWavevec := by rfl

@[simp]
theorem triCrystalSymmetry_symPotential (p : PfcCoefficients) (z : Fin 3 → ℂ) :
    triCrystalSymmetry.symPotential p z =
      -2 * p.gamma * (z 0 * z 1 * z 2 + starRingEnd ℂ (z 0 * z 1 * z 2)).re := by
  rfl

@[simp]
theorem triCrystalSymmetry_symVarDeriv (p : PfcCoefficients) (j : Fin 3) (z : Fin 3 → ℂ) :
    triCrystalSymmetry.symVarDeriv p j z =
      -2 * (p.gamma : ℂ) * ∏ i ∈ Finset.univ.erase j, starRingEnd ℂ (z i) := by
  rfl

/-! ### Example 1: 3D Body-Centered Cubic Lattice (`d = 3`, `M = 6`) -/

/-- Unnormalized `{110}` reciprocal-space wavevectors of the 3D BCC lattice (`M = 6`):
`k₁ = (1,1,0)`, `k₂ = (1,0,1)`, `k₃ = (0,1,1)`, `k₄ = (0,1,-1)`, `k₅ = (1,-1,0)`,
`k₆ = (-1,0,1)`. -/
noncomputable def bccWavevec : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![1, 1, 0]
  | 1 => WithLp.toLp 2 ![1, 0, 1]
  | 2 => WithLp.toLp 2 ![0, 1, 1]
  | 3 => WithLp.toLp 2 ![0, 1, -1]
  | 4 => WithLp.toLp 2 ![1, -1, 0]
  | 5 => WithLp.toLp 2 ![-1, 0, 1]

theorem bccWavevec_def :
    bccWavevec = fun j : Fin 6 ↦ match j with
      | 0 => WithLp.toLp 2 ![1, 1, 0]
      | 1 => WithLp.toLp 2 ![1, 0, 1]
      | 2 => WithLp.toLp 2 ![0, 1, 1]
      | 3 => WithLp.toLp 2 ![0, 1, -1]
      | 4 => WithLp.toLp 2 ![1, -1, 0]
      | 5 => WithLp.toLp 2 ![-1, 0, 1] := by
  ext j i
  fin_cases j <;> rfl

@[simp] theorem bccWavevec_zero : bccWavevec 0 = WithLp.toLp 2 ![1, 1, 0] := by rfl
@[simp] theorem bccWavevec_one : bccWavevec 1 = WithLp.toLp 2 ![1, 0, 1] := by rfl
@[simp] theorem bccWavevec_two : bccWavevec 2 = WithLp.toLp 2 ![0, 1, 1] := by rfl
@[simp] theorem bccWavevec_three : bccWavevec 3 = WithLp.toLp 2 ![0, 1, -1] := by rfl
@[simp] theorem bccWavevec_four : bccWavevec 4 = WithLp.toLp 2 ![1, -1, 0] := by rfl
@[simp] theorem bccWavevec_five : bccWavevec 5 = WithLp.toLp 2 ![-1, 0, 1] := by rfl

/-- Squared Euclidean norm `‖bccWavevec j‖² = 2` of each unnormalized BCC reciprocal vector. -/
theorem norm_sq_bccWavevec (j : Fin 6) : ‖bccWavevec j‖ ^ 2 = 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  fin_cases j <;> simp [bccWavevec] <;> norm_num

/-- Euclidean norm `‖bccWavevec j‖ = √2` of each unnormalized BCC reciprocal vector. -/
@[simp]
theorem norm_bccWavevec (j : Fin 6) : ‖bccWavevec j‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_bccWavevec]

/-- Unit-normalized 3D BCC reciprocal-space wavevectors `k̂_j = 2^{-1/2} bccWavevec j`. -/
noncomputable def bccUnitWavevec (j : Fin 6) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt 2)⁻¹ • bccWavevec j

theorem bccUnitWavevec_def (j : Fin 6) :
    bccUnitWavevec j = (Real.sqrt 2)⁻¹ • bccWavevec j := by
  rfl

/-- Each unit-normalized BCC reciprocal wavevector has unit Euclidean norm. -/
@[simp]
theorem norm_bccUnitWavevec (j : Fin 6) : ‖bccUnitWavevec j‖ = 1 := by
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [bccUnitWavevec, norm_smul, Real.norm_eq_abs, norm_bccWavevec,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))), inv_mul_cancel₀ h2]

private noncomputable def bccResonantCubicSum (z : Fin 6 → ℂ) : ℂ :=
  let c := starRingEnd ℂ
  c (z 0) * z 1 * z 3 + c (z 1) * z 2 * z 4 + c (z 2) * z 0 * z 5 + c (z 3) * c (z 4) * c (z 5)

private noncomputable def bccPrintedCubicSum (z : Fin 6 → ℂ) : ℂ :=
  let c := starRingEnd ℂ
  c (z 0) * z 1 * z 2 + c (z 1) * z 2 * z 4 + c (z 2) * z 0 * z 5 + c (z 3) * c (z 4) * c (z 5)

private noncomputable def bccResonantQuarticSum (z : Fin 6 → ℂ) : ℂ :=
  let c := starRingEnd ℂ
  z 0 * c (z 2) * c (z 3) * c (z 4) +
    z 1 * c (z 0) * c (z 4) * c (z 5) +
    z 2 * c (z 1) * c (z 5) * c (z 3)

/-- Resonant 3D BCC symmetry potential `f^s_bcc(z)` with resonant cubic triads
`conj(z₀) z₁ z₃ + conj(z₁) z₂ z₄ + conj(z₂) z₀ z₅ + conj(z₃ z₄ z₅)` and resonant quartets
`z₀ conj(z₂ z₃ z₄) + z₁ conj(z₀ z₄ z₅) + z₂ conj(z₁ z₅ z₃)`. -/
noncomputable def bccSymmetryPotential (p : PfcCoefficients) (z : Fin 6 → ℂ) : ℝ :=
  -2 * p.gamma * (bccResonantCubicSum z + starRingEnd ℂ (bccResonantCubicSum z)).re +
    6 * p.coeffV * (bccResonantQuarticSum z + starRingEnd ℂ (bccResonantQuarticSum z)).re

theorem bccSymmetryPotential_def (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryPotential p z =
      (let c := starRingEnd ℂ;
       let w3 := c (z 0) * z 1 * z 3 + c (z 1) * z 2 * z 4 + c (z 2) * z 0 * z 5 +
         c (z 3) * c (z 4) * c (z 5);
       let w4 := z 0 * c (z 2) * c (z 3) * c (z 4) + z 1 * c (z 0) * c (z 4) * c (z 5) +
         z 2 * c (z 1) * c (z 5) * c (z 3);
       -2 * p.gamma * (w3 + c w3).re + 6 * p.coeffV * (w4 + c w4).re) := by
  rfl

@[simp]
theorem bccSymmetryPotential_apply (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryPotential p z =
      (let c := starRingEnd ℂ;
       let w3 := c (z 0) * z 1 * z 3 + c (z 1) * z 2 * z 4 + c (z 2) * z 0 * z 5 +
         c (z 3) * c (z 4) * c (z 5);
       let w4 := z 0 * c (z 2) * c (z 3) * c (z 4) + z 1 * c (z 0) * c (z 4) * c (z 5) +
         z 2 * c (z 1) * c (z 5) * c (z 3);
       -2 * p.gamma * (w3 + c w3).re + 6 * p.coeffV * (w4 + c w4).re) := by
  rfl

/-- Literal printed BCC polynomial expression containing the non-resonant typographical monomial
`conj(z₀) z₁ z₂` in place of the resonant triad `conj(z₀) z₁ z₃`. -/
noncomputable def bccLiteralPrintedPotential (p : PfcCoefficients) (z : Fin 6 → ℂ) : ℝ :=
  -2 * p.gamma * (bccPrintedCubicSum z + starRingEnd ℂ (bccPrintedCubicSum z)).re +
    6 * p.coeffV * (bccResonantQuarticSum z + starRingEnd ℂ (bccResonantQuarticSum z)).re

theorem bccLiteralPrintedPotential_def (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccLiteralPrintedPotential p z =
      (let c := starRingEnd ℂ;
       let w3 := c (z 0) * z 1 * z 2 + c (z 1) * z 2 * z 4 + c (z 2) * z 0 * z 5 +
         c (z 3) * c (z 4) * c (z 5);
       let w4 := z 0 * c (z 2) * c (z 3) * c (z 4) + z 1 * c (z 0) * c (z 4) * c (z 5) +
         z 2 * c (z 1) * c (z 5) * c (z 3);
       -2 * p.gamma * (w3 + c w3).re + 6 * p.coeffV * (w4 + c w4).re) := by
  rfl

@[simp]
theorem bccLiteralPrintedPotential_apply (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccLiteralPrintedPotential p z =
      (let c := starRingEnd ℂ;
       let w3 := c (z 0) * z 1 * z 2 + c (z 1) * z 2 * z 4 + c (z 2) * z 0 * z 5 +
         c (z 3) * c (z 4) * c (z 5);
       let w4 := z 0 * c (z 2) * c (z 3) * c (z 4) + z 1 * c (z 0) * c (z 4) * c (z 5) +
         z 2 * c (z 1) * c (z 5) * c (z 3);
       -2 * p.gamma * (w3 + c w3).re + 6 * p.coeffV * (w4 + c w4).re) := by
  rfl

/-- Pointwise Wirtinger derivatives `δf^s_bcc / δη_j*` (`j = 0, ..., 5`) of the resonant 3D BCC
symmetry potential under cyclic permutations of `(0,1,2)` and `(3,4,5)`. -/
noncomputable def bccSymmetryVarDeriv (p : PfcCoefficients) (j : Fin 6) (z : Fin 6 → ℂ) : ℂ :=
  let c := starRingEnd ℂ
  match j with
  | 0 => -2 * (p.gamma : ℂ) * (z 2 * c (z 5) + z 1 * z 3) +
      6 * (p.coeffV : ℂ) * (z 2 * z 3 * z 4 + z 1 * c (z 4) * c (z 5))
  | 1 => -2 * (p.gamma : ℂ) * (z 0 * c (z 3) + z 2 * z 4) +
      6 * (p.coeffV : ℂ) * (z 0 * z 4 * z 5 + z 2 * c (z 5) * c (z 3))
  | 2 => -2 * (p.gamma : ℂ) * (z 1 * c (z 4) + z 0 * z 5) +
      6 * (p.coeffV : ℂ) * (z 1 * z 5 * z 3 + z 0 * c (z 3) * c (z 4))
  | 3 => -2 * (p.gamma : ℂ) * (c (z 4) * c (z 5) + z 0 * c (z 1)) +
      6 * (p.coeffV : ℂ) * (z 0 * c (z 2) * c (z 4) + z 2 * c (z 1) * c (z 5))
  | 4 => -2 * (p.gamma : ℂ) * (c (z 5) * c (z 3) + z 1 * c (z 2)) +
      6 * (p.coeffV : ℂ) * (z 1 * c (z 0) * c (z 5) + z 0 * c (z 2) * c (z 3))
  | 5 => -2 * (p.gamma : ℂ) * (c (z 3) * c (z 4) + z 2 * c (z 0)) +
      6 * (p.coeffV : ℂ) * (z 2 * c (z 1) * c (z 3) + z 1 * c (z 0) * c (z 4))

theorem bccSymmetryVarDeriv_def (p : PfcCoefficients) (j : Fin 6) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p j z =
      (let c := starRingEnd ℂ;
       match j with
       | 0 => -2 * (p.gamma : ℂ) * (z 2 * c (z 5) + z 1 * z 3) +
           6 * (p.coeffV : ℂ) * (z 2 * z 3 * z 4 + z 1 * c (z 4) * c (z 5))
       | 1 => -2 * (p.gamma : ℂ) * (z 0 * c (z 3) + z 2 * z 4) +
           6 * (p.coeffV : ℂ) * (z 0 * z 4 * z 5 + z 2 * c (z 5) * c (z 3))
       | 2 => -2 * (p.gamma : ℂ) * (z 1 * c (z 4) + z 0 * z 5) +
           6 * (p.coeffV : ℂ) * (z 1 * z 5 * z 3 + z 0 * c (z 3) * c (z 4))
       | 3 => -2 * (p.gamma : ℂ) * (c (z 4) * c (z 5) + z 0 * c (z 1)) +
           6 * (p.coeffV : ℂ) * (z 0 * c (z 2) * c (z 4) + z 2 * c (z 1) * c (z 5))
       | 4 => -2 * (p.gamma : ℂ) * (c (z 5) * c (z 3) + z 1 * c (z 2)) +
           6 * (p.coeffV : ℂ) * (z 1 * c (z 0) * c (z 5) + z 0 * c (z 2) * c (z 3))
       | 5 => -2 * (p.gamma : ℂ) * (c (z 3) * c (z 4) + z 2 * c (z 0)) +
           6 * (p.coeffV : ℂ) * (z 2 * c (z 1) * c (z 3) + z 1 * c (z 0) * c (z 4))) := by
  rfl

@[simp]
theorem bccSymmetryVarDeriv_zero (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p 0 z =
      -2 * (p.gamma : ℂ) * (z 2 * starRingEnd ℂ (z 5) + z 1 * z 3) +
        6 * (p.coeffV : ℂ) *
          (z 2 * z 3 * z 4 + z 1 * starRingEnd ℂ (z 4) * starRingEnd ℂ (z 5)) := by
  rfl

@[simp]
theorem bccSymmetryVarDeriv_one (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p 1 z =
      -2 * (p.gamma : ℂ) * (z 0 * starRingEnd ℂ (z 3) + z 2 * z 4) +
        6 * (p.coeffV : ℂ) *
          (z 0 * z 4 * z 5 + z 2 * starRingEnd ℂ (z 5) * starRingEnd ℂ (z 3)) := by
  rfl

@[simp]
theorem bccSymmetryVarDeriv_two (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p 2 z =
      -2 * (p.gamma : ℂ) * (z 1 * starRingEnd ℂ (z 4) + z 0 * z 5) +
        6 * (p.coeffV : ℂ) *
          (z 1 * z 5 * z 3 + z 0 * starRingEnd ℂ (z 3) * starRingEnd ℂ (z 4)) := by
  rfl

@[simp]
theorem bccSymmetryVarDeriv_three (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p 3 z =
      -2 * (p.gamma : ℂ) * (starRingEnd ℂ (z 4) * starRingEnd ℂ (z 5) + z 0 * starRingEnd ℂ (z 1)) +
        6 * (p.coeffV : ℂ) *
          (z 0 * starRingEnd ℂ (z 2) * starRingEnd ℂ (z 4) +
            z 2 * starRingEnd ℂ (z 1) * starRingEnd ℂ (z 5)) := by
  rfl

@[simp]
theorem bccSymmetryVarDeriv_four (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p 4 z =
      -2 * (p.gamma : ℂ) * (starRingEnd ℂ (z 5) * starRingEnd ℂ (z 3) + z 1 * starRingEnd ℂ (z 2)) +
        6 * (p.coeffV : ℂ) *
          (z 1 * starRingEnd ℂ (z 0) * starRingEnd ℂ (z 5) +
            z 0 * starRingEnd ℂ (z 2) * starRingEnd ℂ (z 3)) := by
  rfl

@[simp]
theorem bccSymmetryVarDeriv_five (p : PfcCoefficients) (z : Fin 6 → ℂ) :
    bccSymmetryVarDeriv p 5 z =
      -2 * (p.gamma : ℂ) * (starRingEnd ℂ (z 3) * starRingEnd ℂ (z 4) + z 2 * starRingEnd ℂ (z 0)) +
        6 * (p.coeffV : ℂ) *
          (z 2 * starRingEnd ℂ (z 1) * starRingEnd ℂ (z 3) +
            z 1 * starRingEnd ℂ (z 0) * starRingEnd ℂ (z 4)) := by
  rfl

/-- Symmetry configuration of the 3D body-centered cubic lattice (`d = 3`, `M = 6`). -/
noncomputable def bccCrystalSymmetry : CrystalSymmetry 3 6 where
  wavevec := bccWavevec
  symPotential := bccSymmetryPotential
  symVarDeriv := bccSymmetryVarDeriv

theorem bccCrystalSymmetry_def :
    bccCrystalSymmetry =
      { wavevec := bccWavevec
        symPotential := bccSymmetryPotential
        symVarDeriv := bccSymmetryVarDeriv } := by
  rfl

@[simp] theorem bccCrystalSymmetry_wavevec : bccCrystalSymmetry.wavevec = bccWavevec := by rfl
@[simp] theorem bccCrystalSymmetry_symPotential :
    bccCrystalSymmetry.symPotential = bccSymmetryPotential := by rfl
@[simp] theorem bccCrystalSymmetry_symVarDeriv :
    bccCrystalSymmetry.symVarDeriv = bccSymmetryVarDeriv := by rfl

/-- Resonant wavevector-sum identity `k₂ + k₄ - k₁ = 0` for the first BCC cubic triad, contrasted
with `k₂ + k₃ - k₁ ≠ 0` for the literal printed monomial. -/
theorem bccWavevec_resonant_triad_zero :
    bccWavevec 1 + bccWavevec 3 - bccWavevec 0 = 0 ∧
      bccWavevec 1 + bccWavevec 2 - bccWavevec 0 ≠ 0 := by
  constructor
  · ext i
    fin_cases i <;> simp [bccWavevec]
  · intro h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [bccWavevec] at h2

end Papers.arxiv_2410_22720
