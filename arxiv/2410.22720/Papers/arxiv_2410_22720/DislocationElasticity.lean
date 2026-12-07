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

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2410_22720.Defs
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Dislocation Phase Reconstruction, Linearized Strain, and Continuum Elasticity

Displacement-modulated APFC density identities, Moore-Penrose least-squares displacement
reconstruction for 2D triangular and 3D BCC lattices, phase-gradient and linearized strain
formulas, and core-regularized continuum dislocation elasticity with sharp `O(r⁻¹)` far-field
decay for `arXiv:2410.22720v3`.

## Main declarations

- `Papers.arxiv_2410_22720.displacedAmplitude`, `apfcDensity_displacedAmplitude_exp`,
  `apfcDensity_displacedAmplitude_cos`: elastic displacement modulation
  `η_j(r) = ϕ_j e^{i k_j · u(r)}` and deformed plane-wave density reconstruction.
- `Papers.arxiv_2410_22720.phaseMap`, `norm_sub_phaseMap_moorePenroseInverse_sq_le`,
  `norm_sub_phaseMap_moorePenroseInverse_sq_eq_iff`: linear phase projection `u ↦ (⟪k_j, u⟫)_j` and
  Moore-Penrose least-squares optimality and uniqueness.
- `Papers.arxiv_2410_22720.moorePenroseInverse_phaseMap_triWavevec`,
  `moorePenroseInverse_phaseMap_bccUnitWavevec`, `moorePenroseInverse_phaseMap_bccWavevec`,
  `bccPrintedDisplacement_ne_single`: explicit 2D triangular and 3D BCC Moore-Penrose displacement
  inversions and normalization counterexample.
- `Papers.arxiv_2410_22720.linearizedStrain`, `fderiv_phase_polar_eq`, `fderiv_arctan_im_div_re`,
  `tri_strain_xx`, `tri_strain_yy`, `tri_strain_xy`, `triPrintedShearStrain_ne_linearizedStrain`,
  `bcc_strain_yz`, `bccPrintedShearStrain_ne_linearizedStrain`: polar/arctangent phase-gradient
  formulas, 2D triangular and 3D BCC strain components, and discrepancy counterexamples.
- `Papers.arxiv_2410_22720.regDislocationPrefactor`, `regDislocationStress2D`,
  `regDislocationStress2D_div_free`, `regDislocationPrintedStress_not_div_free`,
  `planeStressHooke`, `hookeStrain2D`, `isotropicHooke3D`, `contDiff_hookeStrain2D`,
  `hookeStrain2D_far_field_decay`, `hookeStrain2D_ray_lower_bound`: core-regularized dislocation
  stress and Hooke strain fields, elastostatic divergence-free equilibrium, global `C^∞`
  smoothness for `ζ ≠ 0`, and sharp `O(r⁻¹)` decay.

## Source correspondence

- `sec: Implementation of Fourier pseudospectral method` (`template.tex`, lines 393-404;
  `amplitude`): `displacedAmplitude`, `apfcDensity_displacedAmplitude_exp`,
  `apfcDensity_displacedAmplitude_cos`.
- `sec:sub:strain_field_2D` (`template.tex`, lines 568-652, 676-685; `eqn:strain`, `N-eqs`,
  `varphi by eta`, `u2D`, `derivation`): `phaseMap`,
  `norm_sub_phaseMap_moorePenroseInverse_sq_le`, `moorePenroseInverse_phaseMap_triWavevec`,
  `linearizedStrain`, `fderiv_phase_polar_eq`, `fderiv_arctan_im_div_re`, `tri_strain_xx`,
  `tri_strain_yy`, `tri_strain_xy`, `regDislocationStress2D`, `regDislocationStress2D_div_free`,
  `planeStressHooke`, `hookeStrain2D`, `planeStressHooke_entries`, `contDiff_hookeStrain2D`,
  `hookeStrain2D_far_field_decay`.
- `sec:sub:strain_field_3D` (`template.tex`, lines 763-825; `u3D`):
  `moorePenroseInverse_phaseMap_bccUnitWavevec`, `moorePenroseInverse_phaseMap_bccWavevec`,
  `bcc_strain_yz`, `isotropicHooke3D_yz`.

## Formalization Notes

- In `u3D` (`template.tex`, lines 768-775), the prefactor `√2 / 4` corresponds to the
  unit-normalized BCC reciprocal vectors `bccUnitWavevec`; for the unnormalized `bccWavevec` of
  Appendix B.1.1 (`‖k_j‖ = √2`), the exact Moore-Penrose prefactor is `1 / 4`
  (`bccPrintedDisplacement_ne_single`).
- In `sec:sub:strain_field_2D` (`template.tex`, line 605), the printed shear strain `ε_xy` omits
  the factor `1 / 2` from `eqn:strain` (`triPrintedShearStrain_ne_linearizedStrain`).
- In `sec:sub:strain_field_2D` (`template.tex`, line 631), `σ_yy / σ₀` is printed as
  `x (ζ² + x² - y²)` (repeated from `σ_xy / σ₀`), which violates elastostatic equilibrium
  `∂_x σ_yx + ∂_y σ_yy = 0` (`regDislocationPrintedStress_not_div_free`), whereas the Cai (2006)
  normal component `y (x² - y² - ζ²)` is identically divergence-free
  (`regDislocationStress2D_div_free`).
- In `sec:sub:strain_field_3D` (`template.tex`, line 782), the printed expression for `ε_yz`
  differentiates the `u_y` combination with respect to `y` and the `u_z` combination with respect
  to `z` (producing `(ε_yy + ε_zz) / 2`), rather than differentiating `u_y` with respect to `z`
  and `u_z` with respect to `y` (`bccPrintedShearStrain_ne_linearizedStrain`).
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Matrix.Norms.Elementwise

/-! ### 1. Displacement-Modulated APFC Density Identity -/

/-- Elastic-displacement modulated amplitude `η_j(r) = ϕ_j exp(i k_j · u(r))` with real relaxed
amplitude `ϕ_j` and displacement field `u : ℝ^d → ℝ^d`. -/
noncomputable def displacedAmplitude {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (ϕ : Fin M → ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (ϕ j : ℂ) * Complex.exp (Complex.I * (⟪k j, u r⟫_ℝ : ℂ))

theorem displacedAmplitude_def {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (ϕ : Fin M → ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    displacedAmplitude k ϕ u j =
      fun r ↦ (ϕ j : ℂ) * Complex.exp (Complex.I * (⟪k j, u r⟫_ℝ : ℂ)) := by
  rfl

@[simp]
theorem displacedAmplitude_apply {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (ϕ : Fin M → ℝ) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (j : Fin M) (r : EuclideanSpace ℝ (Fin d)) :
    displacedAmplitude k ϕ u j r =
      (ϕ j : ℂ) * Complex.exp (Complex.I * (⟪k j, u r⟫_ℝ : ℂ)) := by
  rfl

/-- Substituting `η_j(r) = ϕ_j exp(i k_j · u(r))` into `apfcDensity` yields the deformed complex
plane-wave sum `n₀(r) + ∑ j, (ϕ_j e^{i k_j · (r + u(r))} + ϕ_j e^{-i k_j · (r + u(r))})`. -/
theorem apfcDensity_displacedAmplitude_exp {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (ϕ : Fin M → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    (apfcDensity k nZero (displacedAmplitude k ϕ u) r : ℂ) =
      (nZero r : ℂ) + ∑ j : Fin M,
        ((ϕ j : ℂ) * Complex.exp (Complex.I * (⟪k j, r + u r⟫_ℝ : ℂ)) +
          (ϕ j : ℂ) * Complex.exp (-Complex.I * (⟪k j, r + u r⟫_ℝ : ℂ))) := by
  rw [apfcDensity_coe_complex]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [displacedAmplitude_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj :
      starRingEnd ℂ (Complex.I * (⟪k j, u r⟫_ℝ : ℂ)) = -Complex.I * (⟪k j, u r⟫_ℝ : ℂ) := by
    simp
  rw [hconj, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, inner_add_right,
    Complex.ofReal_add]
  congr 2 <;> congr 1 <;> ring

/-- Substituting `η_j(r) = ϕ_j exp(i k_j · u(r))` (`ϕ_j ∈ ℝ`) into `apfcDensity` yields the real
cosine expansion `n₀(r) + ∑ j, 2 ϕ_j cos ⟪k_j, r + u(r)⟫`. -/
theorem apfcDensity_displacedAmplitude_cos {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (nZero : EuclideanSpace ℝ (Fin d) → ℝ) (ϕ : Fin M → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    apfcDensity k nZero (displacedAmplitude k ϕ u) r =
      nZero r + ∑ j : Fin M, 2 * ϕ j * Real.cos ⟪k j, r + u r⟫_ℝ := by
  have hc := congrArg Complex.re (apfcDensity_displacedAmplitude_exp k nZero ϕ u r)
  simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hc
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpos :
      Complex.exp (Complex.I * (⟪k j, r + u r⟫_ℝ : ℂ)) =
        Complex.exp ((⟪k j, r + u r⟫_ℝ : ℂ) * Complex.I) := by
    rw [mul_comm]
  have hneg :
      Complex.exp (-Complex.I * (⟪k j, r + u r⟫_ℝ : ℂ)) =
        Complex.exp (((-⟪k j, r + u r⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
  rw [hpos, hneg]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

/-! ### 2. Moore-Penrose Least-Squares Displacement Reconstruction -/

/-- Linear phase-projection operator `u ↦ (⟪k_j, u⟫)_j` mapping a displacement vector
`u ∈ ℝ^d` to the mode-phase vector `φ ∈ ℝ^M`. -/
noncomputable def phaseMap {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun u := WithLp.toLp 2 fun j ↦ ⟪k j, u⟫_ℝ
  map_add' u v := by
    ext j
    simp [inner_add_right]
  map_smul' c u := by
    ext j
    simp [real_inner_smul_right]

theorem phaseMap_def {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) :
    phaseMap k u = WithLp.toLp 2 fun j ↦ ⟪k j, u⟫_ℝ := by
  rfl

@[simp]
theorem phaseMap_apply {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin d)) (j : Fin M) :
    phaseMap k u j = ⟪k j, u⟫_ℝ := by
  rfl

/-- Explicit adjoint `(phaseMap k)† φ = ∑ j, φ_j • k_j` on `EuclideanSpace`. -/
theorem phaseMap_adjoint_apply {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin M)) :
    (phaseMap k).adjoint φ = ∑ j : Fin M, φ j • k j := by
  apply ext_inner_left ℝ
  intro u
  rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [phaseMap_apply, real_inner_smul_right, RCLike.inner_apply, conj_trivial, real_inner_comm]

/-- When `phaseMap k` is injective, its Moore-Penrose inverse is an exact left inverse. -/
theorem phaseMap_moorePenroseInverse_comp_of_injective {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d)) (hInj : Function.Injective (phaseMap k)) :
    (phaseMap k).moorePenroseInverse ∘ₗ phaseMap k = LinearMap.id :=
  (phaseMap k).moorePenroseInverse_comp_of_injective hInj

/-- Orthogonal decomposition of the least-squares residual `‖φ - phaseMap k v‖²` around the
Moore-Penrose reconstruction `u₀ = (phaseMap k)⁺ φ`. -/
theorem norm_sub_phaseMap_moorePenroseInverse_sq_add {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin M)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖φ - phaseMap k v‖ ^ 2 =
      ‖φ - phaseMap k ((phaseMap k).moorePenroseInverse φ)‖ ^ 2 +
        ‖phaseMap k ((phaseMap k).moorePenroseInverse φ - v)‖ ^ 2 := by
  set A := phaseMap k
  set u₀ := A.moorePenroseInverse φ
  have hMP := A.isMoorePenroseInverse_moorePenroseInverse
  have horth : ⟪φ - A u₀, A (u₀ - v)⟫_ℝ = 0 := by
    rw [inner_sub_left]
    have hsym := hMP.isSymmetric_comp φ (A (u₀ - v))
    simp only [LinearMap.comp_apply] at hsym
    have hcomp := hMP.apply_apply_apply (u₀ - v)
    rw [hsym, hcomp, sub_self]
  have hsplit : φ - A v = (φ - A u₀) + A (u₀ - v) := by
    rw [map_sub]
    abel
  rw [hsplit, norm_add_sq_real, horth]
  ring

/-- Least-squares optimality of `(phaseMap k).moorePenroseInverse`: for every phase vector `φ`
and candidate displacement `v`, `‖φ - phaseMap k ((phaseMap k)⁺ φ)‖² ≤ ‖φ - phaseMap k v‖²`. -/
theorem norm_sub_phaseMap_moorePenroseInverse_sq_le {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin M)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖φ - phaseMap k ((phaseMap k).moorePenroseInverse φ)‖ ^ 2 ≤ ‖φ - phaseMap k v‖ ^ 2 := by
  rw [norm_sub_phaseMap_moorePenroseInverse_sq_add k φ v]
  linarith [sq_nonneg ‖phaseMap k ((phaseMap k).moorePenroseInverse φ - v)‖]

/-- When `phaseMap k` is injective, `(phaseMap k).moorePenroseInverse φ` is the unique global
minimizer of the squared phase residual `v ↦ ‖φ - phaseMap k v‖²`. -/
theorem norm_sub_phaseMap_moorePenroseInverse_sq_eq_iff {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d)) (hInj : Function.Injective (phaseMap k))
    (φ : EuclideanSpace ℝ (Fin M)) (v : EuclideanSpace ℝ (Fin d)) :
    ‖φ - phaseMap k v‖ ^ 2 = ‖φ - phaseMap k ((phaseMap k).moorePenroseInverse φ)‖ ^ 2 ↔
      v = (phaseMap k).moorePenroseInverse φ := by
  rw [norm_sub_phaseMap_moorePenroseInverse_sq_add k φ v]
  constructor
  · intro h
    have hsq : ‖phaseMap k ((phaseMap k).moorePenroseInverse φ - v)‖ ^ 2 = 0 := by linarith
    have hzero : phaseMap k ((phaseMap k).moorePenroseInverse φ - v) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsub : (phaseMap k).moorePenroseInverse φ - v = 0 :=
      hInj (by rw [hzero, map_zero])
    exact (sub_eq_zero.mp hsub).symm
  · rintro rfl
    simp

private lemma moorePenroseInverse_of_adjoint_comp_eq_smul_id {d M : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin M))
    {c : ℝ} (hc : c ≠ 0) (hAA : A.adjoint ∘ₗ A = c • LinearMap.id) :
    Function.Injective A ∧ A.moorePenroseInverse = c⁻¹ • A.adjoint := by
  have hleft : (c⁻¹ • A.adjoint) ∘ₗ A = LinearMap.id := by
    rw [LinearMap.smul_comp, hAA, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hinj : Function.Injective A := by
    intro x y hxy
    have hx := congrArg (fun z ↦ (c⁻¹ • A.adjoint) z) hxy
    simpa [← LinearMap.comp_apply, hleft] using hx
  have hmp : A.IsMoorePenroseInverse (c⁻¹ • A.adjoint) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro v
      simpa using congrArg A (LinearMap.congr_fun hleft v)
    · apply LinearMap.ext
      intro v
      exact LinearMap.congr_fun hleft ((c⁻¹ • A.adjoint) v)
    · intro x y
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, real_inner_smul_left,
        real_inner_smul_right]
      congr 1
      rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
    · rw [hleft]
      intro x y
      rfl
  exact ⟨hinj, ((A.isMoorePenroseInverse_iff_eq_moorePenroseInverse).mp hmp).symm⟩

/-! #### 2D Triangular Lattice Moore-Penrose Formula -/

/-- Tight-frame Gram identity `(phaseMap triWavevec)† ∘ (phaseMap triWavevec) = (3/2) id`. -/
theorem phaseMap_triWavevec_adjoint_comp :
    (phaseMap triWavevec).adjoint ∘ₗ phaseMap triWavevec = (3 / 2 : ℝ) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext i
  simp only [LinearMap.comp_apply, phaseMap_adjoint_apply, LinearMap.smul_apply,
    LinearMap.id_apply, WithLp.ofLp_smul, phaseMap_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, Fin.sum_univ_two]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i
  · simp; ring_nf; rw [h3]; ring
  · simp; ring

/-- The 2D triangular-lattice phase projection `phaseMap triWavevec` is injective. -/
theorem injective_phaseMap_triWavevec : Function.Injective (phaseMap triWavevec) :=
  (moorePenroseInverse_of_adjoint_comp_eq_smul_id (phaseMap triWavevec) (by norm_num)
    phaseMap_triWavevec_adjoint_comp).1

/-- Explicit Moore-Penrose displacement reconstruction on the 2D triangular lattice:
`u_x = -(√3/3) φ₀ + (√3/3) φ₂` and `u_y = -(1/3) φ₀ + (2/3) φ₁ - (1/3) φ₂`. -/
theorem moorePenroseInverse_phaseMap_triWavevec (φ : EuclideanSpace ℝ (Fin 3)) :
    (phaseMap triWavevec).moorePenroseInverse φ 0 =
        -(Real.sqrt 3 / 3) * φ 0 + (Real.sqrt 3 / 3) * φ 2 ∧
      (phaseMap triWavevec).moorePenroseInverse φ 1 =
        -(1 / 3 : ℝ) * φ 0 + (2 / 3 : ℝ) * φ 1 - (1 / 3 : ℝ) * φ 2 := by
  have hmp := (moorePenroseInverse_of_adjoint_comp_eq_smul_id (phaseMap triWavevec) (by norm_num)
    phaseMap_triWavevec_adjoint_comp).2
  rw [hmp]
  simp only [LinearMap.smul_apply, phaseMap_adjoint_apply, WithLp.ofLp_smul,
    Fin.sum_univ_three, triWavevec_zero, triWavevec_one, triWavevec_two]
  constructor <;> simp <;> ring

/-! #### 3D BCC Lattice Moore-Penrose Formulas and Normalization Discrepancy -/

/-- Tight-frame Gram identity `(phaseMap bccWavevec)† ∘ (phaseMap bccWavevec) = 4 id` for the
unnormalized `{110}` BCC wavevectors of Euclidean norm `√2`. -/
theorem phaseMap_bccWavevec_adjoint_comp :
    (phaseMap bccWavevec).adjoint ∘ₗ phaseMap bccWavevec = (4 : ℝ) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  ext i
  simp only [LinearMap.comp_apply, phaseMap_adjoint_apply, LinearMap.smul_apply,
    LinearMap.id_apply, WithLp.ofLp_smul, phaseMap_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_six, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

/-- Tight-frame Gram identity `(phaseMap bccUnitWavevec)† ∘ (phaseMap bccUnitWavevec) = 2 id` for
the unit-normalized BCC wavevectors `bccUnitWavevec`. -/
theorem phaseMap_bccUnitWavevec_adjoint_comp :
    (phaseMap bccUnitWavevec).adjoint ∘ₗ phaseMap bccUnitWavevec = (2 : ℝ) • LinearMap.id := by
  have hscale : phaseMap bccUnitWavevec = (Real.sqrt 2)⁻¹ • phaseMap bccWavevec := by
    ext u j
    simp [bccUnitWavevec_def, real_inner_smul_left]
  rw [hscale, map_smulₛₗ, conj_trivial, LinearMap.smul_comp, LinearMap.comp_smul,
    phaseMap_bccWavevec_adjoint_comp, smul_smul, smul_smul]
  congr 1
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  linarith

/-- Both the unnormalized and unit-normalized 3D BCC phase projections are injective. -/
theorem injective_phaseMap_bccWavevec : Function.Injective (phaseMap bccWavevec) :=
  (moorePenroseInverse_of_adjoint_comp_eq_smul_id (phaseMap bccWavevec) (by norm_num)
    phaseMap_bccWavevec_adjoint_comp).1

theorem injective_phaseMap_bccUnitWavevec : Function.Injective (phaseMap bccUnitWavevec) :=
  (moorePenroseInverse_of_adjoint_comp_eq_smul_id (phaseMap bccUnitWavevec) (by norm_num)
    phaseMap_bccUnitWavevec_adjoint_comp).1

/-- Explicit Moore-Penrose displacement reconstruction for unit-normalized 3D BCC wavevectors,
with prefactor `√2 / 4`. -/
theorem moorePenroseInverse_phaseMap_bccUnitWavevec (φ : EuclideanSpace ℝ (Fin 6)) :
    (phaseMap bccUnitWavevec).moorePenroseInverse φ 0 =
        (Real.sqrt 2 / 4) * (φ 0 + φ 1 + φ 4 - φ 5) ∧
      (phaseMap bccUnitWavevec).moorePenroseInverse φ 1 =
        (Real.sqrt 2 / 4) * (φ 0 + φ 2 + φ 3 - φ 4) ∧
      (phaseMap bccUnitWavevec).moorePenroseInverse φ 2 =
        (Real.sqrt 2 / 4) * (φ 1 + φ 2 - φ 3 + φ 5) := by
  have hmp := (moorePenroseInverse_of_adjoint_comp_eq_smul_id (phaseMap bccUnitWavevec)
    (by norm_num) phaseMap_bccUnitWavevec_adjoint_comp).2
  have h2 : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
    linarith
  rw [hmp]
  simp only [LinearMap.smul_apply, phaseMap_adjoint_apply, bccUnitWavevec_def, h2,
    WithLp.ofLp_smul, Fin.sum_univ_six, bccWavevec_zero,
    bccWavevec_one, bccWavevec_two, bccWavevec_three, bccWavevec_four, bccWavevec_five]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- Explicit Moore-Penrose displacement reconstruction for the unnormalized `{110}` BCC
wavevectors `bccWavevec` (`‖k_j‖ = √2`), with exact prefactor `1 / 4`. -/
theorem moorePenroseInverse_phaseMap_bccWavevec (φ : EuclideanSpace ℝ (Fin 6)) :
    (phaseMap bccWavevec).moorePenroseInverse φ 0 =
        (1 / 4 : ℝ) * (φ 0 + φ 1 + φ 4 - φ 5) ∧
      (phaseMap bccWavevec).moorePenroseInverse φ 1 =
        (1 / 4 : ℝ) * (φ 0 + φ 2 + φ 3 - φ 4) ∧
      (phaseMap bccWavevec).moorePenroseInverse φ 2 =
        (1 / 4 : ℝ) * (φ 1 + φ 2 - φ 3 + φ 5) := by
  have hmp := (moorePenroseInverse_of_adjoint_comp_eq_smul_id (phaseMap bccWavevec) (by norm_num)
    phaseMap_bccWavevec_adjoint_comp).2
  rw [hmp]
  simp only [LinearMap.smul_apply, phaseMap_adjoint_apply, WithLp.ofLp_smul, Fin.sum_univ_six,
    bccWavevec_zero, bccWavevec_one, bccWavevec_two, bccWavevec_three, bccWavevec_four,
    bccWavevec_five]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

/-- Literal printed 3D BCC displacement expression carrying the `√2 / 4` prefactor. -/
noncomputable def bccPrintedDisplacement (φ : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(Real.sqrt 2 / 4) * (φ 0 + φ 1 + φ 4 - φ 5),
      (Real.sqrt 2 / 4) * (φ 0 + φ 2 + φ 3 - φ 4),
      (Real.sqrt 2 / 4) * (φ 1 + φ 2 - φ 3 + φ 5)]

theorem bccPrintedDisplacement_def (φ : EuclideanSpace ℝ (Fin 6)) :
    bccPrintedDisplacement φ =
      WithLp.toLp 2
        ![(Real.sqrt 2 / 4) * (φ 0 + φ 1 + φ 4 - φ 5),
          (Real.sqrt 2 / 4) * (φ 0 + φ 2 + φ 3 - φ 4),
          (Real.sqrt 2 / 4) * (φ 1 + φ 2 - φ 3 + φ 5)] := by
  rfl

/-- Applying the `√2 / 4` displacement formula to the unnormalized `bccWavevec` phases of
`u = e₀ = (1, 0, 0)` yields `(√2, 0, 0) ≠ u`, whereas `(phaseMap bccWavevec)⁺` recovers `u`. -/
theorem bccPrintedDisplacement_ne_single :
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    (phaseMap bccWavevec).moorePenroseInverse (phaseMap bccWavevec u) = u ∧
      bccPrintedDisplacement (phaseMap bccWavevec u) 0 = Real.sqrt 2 ∧
      bccPrintedDisplacement (phaseMap bccWavevec u) ≠ u := by
  intro u
  have hrec : (phaseMap bccWavevec).moorePenroseInverse (phaseMap bccWavevec u) = u := by
    have hcomp := phaseMap_moorePenroseInverse_comp_of_injective bccWavevec
      injective_phaseMap_bccWavevec
    simpa using LinearMap.congr_fun hcomp u
  have h0 : bccPrintedDisplacement (phaseMap bccWavevec u) 0 = Real.sqrt 2 := by
    simp only [bccPrintedDisplacement, phaseMap_apply, u, EuclideanSpace.inner_single_right,
      one_mul, conj_trivial, bccWavevec_zero, bccWavevec_one, bccWavevec_four, bccWavevec_five]
    simp
    ring
  refine ⟨hrec, h0, fun hEq ↦ ?_⟩
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hEq
  rw [h0] at hcoord
  simp [u] at hcoord

/-! ### 3. Phase-Gradient Formula and Linearized Strain Components -/

/-- Infinitesimal (linearized) symmetric strain tensor
`ε_{ij}(r) = (1/2) (∂_j u_i(r) + ∂_i u_j(r))`. -/
noncomputable def linearizedStrain {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (1 / 2 : ℝ) *
      (fderiv ℝ (fun x ↦ u x i) r (EuclideanSpace.single j 1) +
        fderiv ℝ (fun x ↦ u x j) r (EuclideanSpace.single i 1))

theorem linearizedStrain_def {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    linearizedStrain u r =
      Matrix.of fun i j ↦
        (1 / 2 : ℝ) *
          (fderiv ℝ (fun x ↦ u x i) r (EuclideanSpace.single j 1) +
            fderiv ℝ (fun x ↦ u x j) r (EuclideanSpace.single i 1)) := by
  rfl

@[simp]
theorem linearizedStrain_apply {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    linearizedStrain u r i j =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fun x ↦ u x i) r (EuclideanSpace.single j 1) +
          fderiv ℝ (fun x ↦ u x j) r (EuclideanSpace.single i 1)) := by
  rfl

@[simp]
theorem linearizedStrain_transpose {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (r : EuclideanSpace ℝ (Fin d)) :
    (linearizedStrain u r).transpose = linearizedStrain u r := by
  ext i j
  simp [add_comm]

/-- Polar-representation phase-gradient identity: if `η(x) = ρ(x) exp(i φ(x))` with real `ρ, φ`
differentiable at `r` and `η(r) ≠ 0`, then
`Dφ(r)(ξ) = ‖η(r)‖⁻² (D(Im η)(r)(ξ) Re η(r) - D(Re η)(r)(ξ) Im η(r))`. -/
theorem fderiv_phase_polar_eq {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℂ} {ρ φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : EuclideanSpace ℝ (Fin d)}
    (hη : ∀ x, η x = (ρ x : ℂ) * Complex.exp (Complex.I * (φ x : ℂ)))
    (hρ : DifferentiableAt ℝ ρ r) (hφ : DifferentiableAt ℝ φ r) (hne : η r ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ r ξ =
      (‖η r‖ ^ 2)⁻¹ *
        (fderiv ℝ (fun x ↦ (η x).im) r ξ * (η r).re -
          fderiv ℝ (fun x ↦ (η x).re) r ξ * (η r).im) := by
  have hre_fn : (fun x ↦ (η x).re) = fun x ↦ ρ x * Real.cos (φ x) := by
    ext x
    rw [hη x, mul_comm Complex.I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re]
    ring
  have him_fn : (fun x ↦ (η x).im) = fun x ↦ ρ x * Real.sin (φ x) := by
    ext x
    rw [hη x, mul_comm Complex.I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hd_cos : HasFDerivAt (fun x ↦ Real.cos (φ x))
      ((-Real.sin (φ r)) • fderiv ℝ φ r) r :=
    (Real.hasDerivAt_cos (φ r)).comp_hasFDerivAt r hφ.hasFDerivAt
  have hd_sin : HasFDerivAt (fun x ↦ Real.sin (φ x))
      (Real.cos (φ r) • fderiv ℝ φ r) r :=
    (Real.hasDerivAt_sin (φ r)).comp_hasFDerivAt r hφ.hasFDerivAt
  have hd_re : HasFDerivAt (fun x ↦ (η x).re)
      (ρ r • ((-Real.sin (φ r)) • fderiv ℝ φ r) + Real.cos (φ r) • fderiv ℝ ρ r) r := by
    rw [hre_fn]
    exact hρ.hasFDerivAt.mul hd_cos
  have hd_im : HasFDerivAt (fun x ↦ (η x).im)
      (ρ r • (Real.cos (φ r) • fderiv ℝ φ r) + Real.sin (φ r) • fderiv ℝ ρ r) r := by
    rw [him_fn]
    exact hρ.hasFDerivAt.mul hd_sin
  have hnorm : ‖η r‖ ^ 2 = ρ r ^ 2 := by
    rw [hη r, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_ne : ‖η r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hrho2_ne : ρ r ^ 2 ≠ 0 := hnorm ▸ hnorm_ne
  rw [hd_re.fderiv, hd_im.fderiv, congrFun hre_fn r, congrFun him_fn r, hnorm]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcs : Real.cos (φ r) ^ 2 + Real.sin (φ r) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ r)
  have hnum :
      (ρ r * (Real.cos (φ r) * fderiv ℝ φ r ξ) + Real.sin (φ r) * fderiv ℝ ρ r ξ) *
          (ρ r * Real.cos (φ r)) -
        (ρ r * (-Real.sin (φ r) * fderiv ℝ φ r ξ) + Real.cos (φ r) * fderiv ℝ ρ r ξ) *
          (ρ r * Real.sin (φ r)) =
        ρ r ^ 2 * fderiv ℝ φ r ξ := by
    linear_combination (ρ r) ^ 2 * (fderiv ℝ φ r ξ) * hcs
  rw [hnum, inv_mul_cancel_left₀ hrho2_ne]

/-- Principal-branch arctangent phase-gradient identity: when `η` is `ℝ`-differentiable at `r`
with `(η r).re ≠ 0` and `φ(x) = arctan (Im η(x) / Re η(x))`,
`Dφ(r)(ξ) = ‖η(r)‖⁻² (D(Im η)(r)(ξ) Re η(r) - D(Re η)(r)(ξ) Im η(r))`. -/
theorem fderiv_arctan_im_div_re {d : ℕ}
    {η : EuclideanSpace ℝ (Fin d) → ℂ} {r : EuclideanSpace ℝ (Fin d)}
    (hη : DifferentiableAt ℝ η r) (hre : (η r).re ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ Real.arctan ((η x).im / (η x).re)) r ξ =
      (‖η r‖ ^ 2)⁻¹ *
        (fderiv ℝ (fun x ↦ (η x).im) r ξ * (η r).re -
          fderiv ℝ (fun x ↦ (η x).re) r ξ * (η r).im) := by
  have hd_im : DifferentiableAt ℝ (fun x ↦ (η x).im) r :=
    Complex.imCLM.differentiableAt.comp r hη
  have hd_re : DifferentiableAt ℝ (fun x ↦ (η x).re) r :=
    Complex.reCLM.differentiableAt.comp r hη
  have hd_inv := (hasDerivAt_inv hre).comp_hasFDerivAt r hd_re.hasFDerivAt
  have hd_prod := hd_im.hasFDerivAt.mul hd_inv
  have hd_arc :=
    (Real.hasDerivAt_arctan ((η r).im * ((η r).re)⁻¹)).comp_hasFDerivAt r hd_prod
  have hfn : (fun x ↦ Real.arctan ((η x).im / (η x).re)) =
      (Real.arctan ∘ ((fun x ↦ (η x).im) * ((fun y : ℝ ↦ y⁻¹) ∘ fun x ↦ (η x).re))) := by
    ext x
    simp [div_eq_mul_inv]
  have hnorm : ‖η r‖ ^ 2 = (η r).re ^ 2 + (η r).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpos : 0 < (η r).re ^ 2 + (η r).im ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hre) (sq_nonneg _)
  rw [hfn, hd_arc.fderiv, hnorm]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Function.comp_apply, smul_eq_mul, div_eq_mul_inv]
  field_simp [hre, ne_of_gt hpos]
  ring

private lemma fderiv_linear_comp_phase {d M : ℕ}
    (L : EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ} {r : EuclideanSpace ℝ (Fin d)}
    (hφ : ∀ j, DifferentiableAt ℝ (φ j) r) (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ L (WithLp.toLp 2 fun j ↦ φ j x) i) r ξ =
      L (WithLp.toLp 2 fun j ↦ fderiv ℝ (φ j) r ξ) i := by
  have hlin : ∀ x : EuclideanSpace ℝ (Fin d),
      L (WithLp.toLp 2 fun j ↦ φ j x) i =
        ∑ j : Fin M, φ j x * L (EuclideanSpace.single j 1) i := by
    intro x
    have hexp :
        (WithLp.toLp 2 fun j ↦ φ j x) = ∑ j : Fin M, φ j x • EuclideanSpace.single j 1 := by
      ext j
      simp [WithLp.ofLp_sum, Pi.single_apply]
    rw [hexp, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hd : HasFDerivAt (fun x ↦ ∑ j : Fin M, φ j x * L (EuclideanSpace.single j 1) i)
      (∑ j : Fin M, L (EuclideanSpace.single j 1) i • fderiv ℝ (φ j) r) r := by
    simpa [Finset.sum_fn] using HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ by
      simpa [mul_comm] using (hφ j).hasFDerivAt.mul_const (L (EuclideanSpace.single j 1) i)
  have hfn : (fun x ↦ L (WithLp.toLp 2 fun j ↦ φ j x) i) =
      fun x ↦ ∑ j : Fin M, φ j x * L (EuclideanSpace.single j 1) i :=
    funext hlin
  rw [hfn, hd.fderiv]
  have hexp' :
      (WithLp.toLp 2 fun j ↦ fderiv ℝ (φ j) r ξ) =
        ∑ j : Fin M, fderiv ℝ (φ j) r ξ • EuclideanSpace.single j 1 := by
    ext j
    simp [WithLp.ofLp_sum, Pi.single_apply]
  rw [hexp', map_sum, WithLp.ofLp_sum, Finset.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm]

/-- Reconstructed displacement field `u(x) = (phaseMap k)⁺ (φ(x))` from mode phases `φ_j(x)`. -/
noncomputable def reconstructedDisplacement {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (phaseMap k).moorePenroseInverse (WithLp.toLp 2 fun j ↦ φ j x)

theorem reconstructedDisplacement_def {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reconstructedDisplacement k φ x =
      (phaseMap k).moorePenroseInverse (WithLp.toLp 2 fun j ↦ φ j x) := by
  rfl

@[simp]
theorem reconstructedDisplacement_apply {d M : ℕ}
    (k : Fin M → EuclideanSpace ℝ (Fin d))
    (φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    reconstructedDisplacement k φ x =
      (phaseMap k).moorePenroseInverse (WithLp.toLp 2 fun j ↦ φ j x) := by
  rfl

/-- Normal strain `ε_xx` on the 2D triangular lattice in terms of mode-phase `x`-derivatives. -/
theorem tri_strain_xx {φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hφ : ∀ j, DifferentiableAt ℝ (φ j) r) :
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    linearizedStrain (reconstructedDisplacement triWavevec φ) r 0 0 =
      -(Real.sqrt 3 / 3) * fderiv ℝ (φ 0) r ex + (Real.sqrt 3 / 3) * fderiv ℝ (φ 2) r ex := by
  intro ex
  rw [linearizedStrain_apply]
  have hx := fderiv_linear_comp_phase (phaseMap triWavevec).moorePenroseInverse hφ 0 ex
  simp only [reconstructedDisplacement_apply]
  rw [hx, (moorePenroseInverse_phaseMap_triWavevec _).1]
  simp only [ex]
  ring

/-- Normal strain `ε_yy` on the 2D triangular lattice in terms of mode-phase `y`-derivatives. -/
theorem tri_strain_yy {φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hφ : ∀ j, DifferentiableAt ℝ (φ j) r) :
    let ey : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    linearizedStrain (reconstructedDisplacement triWavevec φ) r 1 1 =
      -(1 / 3 : ℝ) * fderiv ℝ (φ 0) r ey + (2 / 3 : ℝ) * fderiv ℝ (φ 1) r ey -
        (1 / 3 : ℝ) * fderiv ℝ (φ 2) r ey := by
  intro ey
  rw [linearizedStrain_apply]
  have hy := fderiv_linear_comp_phase (phaseMap triWavevec).moorePenroseInverse hφ 1 ey
  simp only [reconstructedDisplacement_apply]
  rw [hy, (moorePenroseInverse_phaseMap_triWavevec _).2]
  simp only [ey]
  ring

/-- Repaired shear strain `ε_xy` on the 2D triangular lattice carrying the factor `1 / 2` from the
symmetric gradient `(∂_y u_x + ∂_x u_y) / 2`. -/
theorem tri_strain_xy {φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hφ : ∀ j, DifferentiableAt ℝ (φ j) r) :
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ey : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    linearizedStrain (reconstructedDisplacement triWavevec φ) r 0 1 =
      (1 / 2 : ℝ) *
        (-(Real.sqrt 3 / 3) * fderiv ℝ (φ 0) r ey + (Real.sqrt 3 / 3) * fderiv ℝ (φ 2) r ey -
          (1 / 3 : ℝ) * fderiv ℝ (φ 0) r ex + (2 / 3 : ℝ) * fderiv ℝ (φ 1) r ex -
          (1 / 3 : ℝ) * fderiv ℝ (φ 2) r ex) := by
  intro ex ey
  rw [linearizedStrain_apply]
  have hxy := fderiv_linear_comp_phase (phaseMap triWavevec).moorePenroseInverse hφ 0 ey
  have hyx := fderiv_linear_comp_phase (phaseMap triWavevec).moorePenroseInverse hφ 1 ex
  simp only [reconstructedDisplacement_apply]
  rw [hxy, hyx, (moorePenroseInverse_phaseMap_triWavevec _).1,
    (moorePenroseInverse_phaseMap_triWavevec _).2]
  simp only [ex, ey]
  ring

/-- For the simple shear `u(x, y) = (y, 0)` on `ℝ²`, the true linearized shear strain is `1 / 2`,
whereas the unhalved printed expression for `ε_xy` evaluates to `1 ≠ 1 / 2`. -/
theorem triPrintedShearStrain_ne_linearizedStrain (r : EuclideanSpace ℝ (Fin 2)) :
    let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 1, 0]
    let φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j x ↦ ⟪triWavevec j, u x⟫_ℝ
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ey : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let printed :=
      -(Real.sqrt 3 / 3) * fderiv ℝ (φ 0) r ey + (Real.sqrt 3 / 3) * fderiv ℝ (φ 2) r ey -
        (1 / 3 : ℝ) * fderiv ℝ (φ 0) r ex + (2 / 3 : ℝ) * fderiv ℝ (φ 1) r ex -
        (1 / 3 : ℝ) * fderiv ℝ (φ 2) r ex
    linearizedStrain u r 0 1 = 1 / 2 ∧ printed = 1 ∧ printed ≠ linearizedStrain u r 0 1 := by
  intro u φ ex ey printed
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hu0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ u x 0) = p1 := by
    ext x; rfl
  have hu1 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ u x 1) = fun _ ↦ (0 : ℝ) := by
    ext x; rfl
  have hstrain : linearizedStrain u r 0 1 = 1 / 2 := by
    rw [linearizedStrain_apply, hu0, hu1, p1.fderiv, fderiv_const_apply]
    simp [p1]
  have hrec : reconstructedDisplacement triWavevec φ = u := by
    ext x i
    have hcomp := phaseMap_moorePenroseInverse_comp_of_injective triWavevec
      injective_phaseMap_triWavevec
    have hx := LinearMap.congr_fun hcomp (u x)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hx
  have hdiff_u : DifferentiableAt ℝ u r := by
    have hclm : ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        ∀ x, L x = u x := by
      refine ⟨LinearMap.toContinuousLinearMap
        { toFun := u
          map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [u]
          map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp [u] }, fun _ ↦ rfl⟩
    rcases hclm with ⟨L, hL⟩
    simpa [funext hL] using L.differentiableAt
  have hφ : ∀ j, DifferentiableAt ℝ (φ j) r := fun j ↦ by
    have hinner : φ j = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (triWavevec j)) (u x) := by
      ext x
      simp [φ]
    rw [hinner]
    exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
      (triWavevec j)).differentiableAt).comp r hdiff_u
  have hxy := tri_strain_xy hφ
  rw [hrec, hstrain] at hxy
  have hprinted : printed = 1 := by
    dsimp only [printed]
    linarith
  exact ⟨hstrain, hprinted, by rw [hprinted, hstrain]; norm_num⟩

/-- Repaired 3D BCC shear strain `ε_yz = (∂_z u_y + ∂_y u_z) / 2` for the unit-wavevector
Moore-Penrose reconstruction, with prefactor `√2 / 8`. -/
theorem bcc_strain_yz {φ : Fin 6 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hφ : ∀ j, DifferentiableAt ℝ (φ j) r) :
    let ey : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    linearizedStrain (reconstructedDisplacement bccUnitWavevec φ) r 1 2 =
      (Real.sqrt 2 / 8) *
        ((fderiv ℝ (φ 0) r ez + fderiv ℝ (φ 2) r ez + fderiv ℝ (φ 3) r ez -
            fderiv ℝ (φ 4) r ez) +
          (fderiv ℝ (φ 1) r ey + fderiv ℝ (φ 2) r ey - fderiv ℝ (φ 3) r ey +
            fderiv ℝ (φ 5) r ey)) := by
  intro ey ez
  rw [linearizedStrain_apply]
  have hyz := fderiv_linear_comp_phase (phaseMap bccUnitWavevec).moorePenroseInverse hφ 1 ez
  have hzy := fderiv_linear_comp_phase (phaseMap bccUnitWavevec).moorePenroseInverse hφ 2 ey
  simp only [reconstructedDisplacement_apply]
  rw [hyz, hzy, (moorePenroseInverse_phaseMap_bccUnitWavevec _).2.1,
    (moorePenroseInverse_phaseMap_bccUnitWavevec _).2.2]
  simp only [ey, ez]
  ring

/-- For the pure shear `u(x, y, z) = (0, z, 0)` on `ℝ³`, the true shear strain is `ε_yz = 1 / 2`,
whereas the literal printed expression (which swaps `∂_y` and `∂_z` to form `(ε_yy + ε_zz) / 2`)
evaluates to `0 ≠ 1 / 2`. -/
theorem bccPrintedShearStrain_ne_linearizedStrain (r : EuclideanSpace ℝ (Fin 3)) :
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x ↦ WithLp.toLp 2 ![0, x 2, 0]
    let φ : Fin 6 → EuclideanSpace ℝ (Fin 3) → ℝ := fun j x ↦ ⟪bccUnitWavevec j, u x⟫_ℝ
    let ey : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let ez : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let printed :=
      (Real.sqrt 2 / 8) *
        ((fderiv ℝ (φ 0) r ey + fderiv ℝ (φ 2) r ey + fderiv ℝ (φ 3) r ey -
            fderiv ℝ (φ 4) r ey) +
          (fderiv ℝ (φ 1) r ez + fderiv ℝ (φ 2) r ez - fderiv ℝ (φ 3) r ez +
            fderiv ℝ (φ 5) r ez))
    linearizedStrain u r 1 2 = 1 / 2 ∧ printed = 0 ∧ printed ≠ linearizedStrain u r 1 2 := by
  intro u φ ey ez printed
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hu1 : (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x 1) = p2 := by
    ext x; rfl
  have hu2 : (fun x : EuclideanSpace ℝ (Fin 3) ↦ u x 2) = fun _ ↦ (0 : ℝ) := by
    ext x; rfl
  have hstrain : linearizedStrain u r 1 2 = 1 / 2 := by
    rw [linearizedStrain_apply, hu1, hu2, p2.fderiv, fderiv_const_apply]
    simp [p2]
  have hφ_eq : ∀ j : Fin 6, φ j = fun x ↦ (bccUnitWavevec j 1) * p2 x := by
    intro j
    ext x
    simp [φ, u, p2, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hderiv : ∀ j : Fin 6, ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (φ j) r v = bccUnitWavevec j 1 * v 2 := by
    intro j v
    rw [hφ_eq j]
    have hd := (p2.hasFDerivAt (x := r)).const_mul (bccUnitWavevec j 1)
    rw [hd.fderiv]
    simp [p2]
  have hprinted : printed = 0 := by
    dsimp only [printed]
    simp only [hderiv, ey, ez, PiLp.single_apply]
    simp [bccUnitWavevec_def, bccWavevec_zero, bccWavevec_one, bccWavevec_two, bccWavevec_three,
      bccWavevec_four, bccWavevec_five]
  exact ⟨hstrain, hprinted, by rw [hprinted, hstrain]; norm_num⟩

/-! ### 4. Continuum Dislocation Elasticity and Sharp `O(r⁻¹)` Far-Field Decay -/

/-- Core-regularized edge-dislocation stress prefactor
`σ₀(E, ν, b, ζ, x, y) = E b / (2π (1 - ν²) (ζ² + x² + y²)²)`. -/
noncomputable def regDislocationPrefactor (E ν b ζ x y : ℝ) : ℝ :=
  E * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2)

theorem regDislocationPrefactor_def (E ν b ζ x y : ℝ) :
    regDislocationPrefactor E ν b ζ x y =
      E * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) := by
  rfl

@[simp]
theorem regDislocationPrefactor_apply (E ν b ζ x y : ℝ) :
    regDislocationPrefactor E ν b ζ x y =
      E * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) := by
  rfl

/-- Core-regularized 2D continuum edge-dislocation stress tensor `σ(x, y)` centered at `(0, 0)`
with core radius `ζ` and Burgers magnitude `b` (Cai et al., *J. Mech. Phys. Solids* 54 (2006),
561–587), using the elastostatically divergence-free normal component
`σ_yy / σ₀ = y (x² - y² - ζ²)` in place of the copy-paste typo `x (ζ² + x² - y²)` on line 631. -/
noncomputable def regDislocationStress2D (E ν b ζ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let σ₀ := regDislocationPrefactor E ν b ζ x y
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => σ₀ * (-y * (3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2))
    | 0, 1 => σ₀ * (x * (ζ ^ 2 + x ^ 2 - y ^ 2))
    | 1, 0 => σ₀ * (x * (ζ ^ 2 + x ^ 2 - y ^ 2))
    | 1, 1 => σ₀ * (y * (x ^ 2 - y ^ 2 - ζ ^ 2))

theorem regDislocationStress2D_def (E ν b ζ x y : ℝ) :
    regDislocationStress2D E ν b ζ x y =
      (let σ₀ := regDislocationPrefactor E ν b ζ x y;
       Matrix.of fun i j ↦
         match i, j with
         | 0, 0 => σ₀ * (-y * (3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2))
         | 0, 1 => σ₀ * (x * (ζ ^ 2 + x ^ 2 - y ^ 2))
         | 1, 0 => σ₀ * (x * (ζ ^ 2 + x ^ 2 - y ^ 2))
         | 1, 1 => σ₀ * (y * (x ^ 2 - y ^ 2 - ζ ^ 2))) := by
  rfl

@[simp]
theorem regDislocationStress2D_zero_zero (E ν b ζ x y : ℝ) :
    regDislocationStress2D E ν b ζ x y 0 0 =
      regDislocationPrefactor E ν b ζ x y * (-y * (3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2)) := by
  rfl

@[simp]
theorem regDislocationStress2D_zero_one (E ν b ζ x y : ℝ) :
    regDislocationStress2D E ν b ζ x y 0 1 =
      regDislocationPrefactor E ν b ζ x y * (x * (ζ ^ 2 + x ^ 2 - y ^ 2)) := by
  rfl

@[simp]
theorem regDislocationStress2D_one_zero (E ν b ζ x y : ℝ) :
    regDislocationStress2D E ν b ζ x y 1 0 =
      regDislocationPrefactor E ν b ζ x y * (x * (ζ ^ 2 + x ^ 2 - y ^ 2)) := by
  rfl

@[simp]
theorem regDislocationStress2D_one_one (E ν b ζ x y : ℝ) :
    regDislocationStress2D E ν b ζ x y 1 1 =
      regDislocationPrefactor E ν b ζ x y * (y * (x ^ 2 - y ^ 2 - ζ ^ 2)) := by
  rfl

@[simp]
theorem regDislocationStress2D_transpose (E ν b ζ x y : ℝ) :
    (regDislocationStress2D E ν b ζ x y).transpose = regDislocationStress2D E ν b ζ x y := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Elastostatic equilibrium (`∇ · σ = 0`) of the Cai (2006) core-regularized stress tensor
`regDislocationStress2D`: for `ζ ≠ 0` and all `(x, y) ∈ ℝ²`, both
`∂_x σ_xx + ∂_y σ_xy = 0` and `∂_x σ_yx + ∂_y σ_yy = 0` hold identically. -/
theorem regDislocationStress2D_div_free (E ν b : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (x y : ℝ) :
    deriv (fun x' ↦ regDislocationStress2D E ν b ζ x' y 0 0) x +
        deriv (fun y' ↦ regDislocationStress2D E ν b ζ x y' 0 1) y = 0 ∧
      deriv (fun x' ↦ regDislocationStress2D E ν b ζ x' y 1 0) x +
        deriv (fun y' ↦ regDislocationStress2D E ν b ζ x y' 1 1) y = 0 := by
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    have hm := (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
    simpa only [sq, one_mul, mul_one, two_mul] using hm
  have hsq2 : ∀ {g : ℝ → ℝ} {g' t : ℝ}, HasDerivAt g g' t →
      HasDerivAt (fun s ↦ g s ^ 2) (2 * g t * g') t := fun {g g' t} hg ↦ by
    have hm := hg.fun_mul hg
    have hval : g' * g t + g t * g' = 2 * g t * g' := by ring
    simpa only [sq, hval] using hm
  have hR : ζ ^ 2 + x ^ 2 + y ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hζ) (sq_nonneg _)) (sq_nonneg _))
  have hR2 : (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hR
  let c := E * b / (2 * Real.pi * (1 - ν ^ 2))
  have hpref : ∀ x' y' N : ℝ,
      regDislocationPrefactor E ν b ζ x' y' * N =
        c * (N / (ζ ^ 2 + x' ^ 2 + y' ^ 2) ^ 2) := fun x' y' N ↦ by
    simp only [regDislocationPrefactor_apply, c, div_mul_eq_div_div]
    ring
  have hRx_in : HasDerivAt (fun x' ↦ ζ ^ 2 + x' ^ 2 + y ^ 2) (2 * x) x := by
    have h1 := ((hasDerivAt_const x (ζ ^ 2)).fun_add (hsq x)).fun_add (hasDerivAt_const x (y ^ 2))
    simpa only [zero_add, add_zero] using h1
  have hRx : HasDerivAt (fun x' ↦ (ζ ^ 2 + x' ^ 2 + y ^ 2) ^ 2)
      (2 * (ζ ^ 2 + x ^ 2 + y ^ 2) * (2 * x)) x := hsq2 hRx_in
  have hRy_in : HasDerivAt (fun y' ↦ ζ ^ 2 + x ^ 2 + y' ^ 2) (2 * y) y := by
    have h1 := (hasDerivAt_const y (ζ ^ 2 + x ^ 2)).fun_add (hsq y)
    simpa only [zero_add] using h1
  have hRy : HasDerivAt (fun y' ↦ (ζ ^ 2 + x ^ 2 + y' ^ 2) ^ 2)
      (2 * (ζ ^ 2 + x ^ 2 + y ^ 2) * (2 * y)) y := hsq2 hRy_in
  have hd00 : HasDerivAt (fun x' ↦ regDislocationStress2D E ν b ζ x' y 0 0)
      (c * ((-y * (3 * (2 * x)) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 -
        (-y * (3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2)) * (2 * (ζ ^ 2 + x ^ 2 + y ^ 2) * (2 * x))) /
        ((ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) ^ 2)) x := by
    have hnum : HasDerivAt (fun x' ↦ -y * (3 * ζ ^ 2 + 3 * x' ^ 2 + y ^ 2))
        (-y * (3 * (2 * x))) x := by
      have h1 := (((hasDerivAt_const x (3 * ζ ^ 2)).fun_add
        ((hsq x).const_mul 3)).fun_add (hasDerivAt_const x (y ^ 2))).const_mul (-y)
      simpa only [zero_add, add_zero] using h1
    have hfn : (fun x' ↦ regDislocationStress2D E ν b ζ x' y 0 0) =
        fun x' ↦ c * ((-y * (3 * ζ ^ 2 + 3 * x' ^ 2 + y ^ 2)) / (ζ ^ 2 + x' ^ 2 + y ^ 2) ^ 2) :=
      funext fun x' ↦ hpref x' y _
    rw [hfn]
    exact (hnum.fun_div hRx hR2).const_mul c
  have hd01 : HasDerivAt (fun y' ↦ regDislocationStress2D E ν b ζ x y' 0 1)
      (c * ((x * (-(2 * y)) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 -
        (x * (ζ ^ 2 + x ^ 2 - y ^ 2)) * (2 * (ζ ^ 2 + x ^ 2 + y ^ 2) * (2 * y))) /
        ((ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) ^ 2)) y := by
    have hnum : HasDerivAt (fun y' ↦ x * (ζ ^ 2 + x ^ 2 - y' ^ 2)) (x * (-(2 * y))) y := by
      have h1 := ((hasDerivAt_const y (ζ ^ 2 + x ^ 2)).fun_sub (hsq y)).const_mul x
      simpa only [zero_sub] using h1
    have hfn : (fun y' ↦ regDislocationStress2D E ν b ζ x y' 0 1) =
        fun y' ↦ c * ((x * (ζ ^ 2 + x ^ 2 - y' ^ 2)) / (ζ ^ 2 + x ^ 2 + y' ^ 2) ^ 2) :=
      funext fun y' ↦ hpref x y' _
    rw [hfn]
    exact (hnum.fun_div hRy hR2).const_mul c
  have hd10 : HasDerivAt (fun x' ↦ regDislocationStress2D E ν b ζ x' y 1 0)
      (c * ((((ζ ^ 2 + x ^ 2 - y ^ 2) + x * (2 * x)) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 -
        (x * (ζ ^ 2 + x ^ 2 - y ^ 2)) * (2 * (ζ ^ 2 + x ^ 2 + y ^ 2) * (2 * x))) /
        ((ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) ^ 2)) x := by
    have hnum : HasDerivAt (fun x' ↦ x' * (ζ ^ 2 + x' ^ 2 - y ^ 2))
        ((ζ ^ 2 + x ^ 2 - y ^ 2) + x * (2 * x)) x := by
      have h1 := (hasDerivAt_id' x).fun_mul
        (((hasDerivAt_const x (ζ ^ 2)).fun_add (hsq x)).fun_sub (hasDerivAt_const x (y ^ 2)))
      simpa only [one_mul, zero_add, sub_zero] using h1
    have hfn : (fun x' ↦ regDislocationStress2D E ν b ζ x' y 1 0) =
        fun x' ↦ c * ((x' * (ζ ^ 2 + x' ^ 2 - y ^ 2)) / (ζ ^ 2 + x' ^ 2 + y ^ 2) ^ 2) :=
      funext fun x' ↦ hpref x' y _
    rw [hfn]
    exact (hnum.fun_div hRx hR2).const_mul c
  have hd11 : HasDerivAt (fun y' ↦ regDislocationStress2D E ν b ζ x y' 1 1)
      (c * ((((x ^ 2 - y ^ 2 - ζ ^ 2) + y * (-(2 * y))) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 -
        (y * (x ^ 2 - y ^ 2 - ζ ^ 2)) * (2 * (ζ ^ 2 + x ^ 2 + y ^ 2) * (2 * y))) /
        ((ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) ^ 2)) y := by
    have hnum : HasDerivAt (fun y' ↦ y' * (x ^ 2 - y' ^ 2 - ζ ^ 2))
        ((x ^ 2 - y ^ 2 - ζ ^ 2) + y * (-(2 * y))) y := by
      have h1 := (hasDerivAt_id' y).fun_mul
        (((hasDerivAt_const y (x ^ 2)).fun_sub (hsq y)).fun_sub (hasDerivAt_const y (ζ ^ 2)))
      simpa only [one_mul, zero_sub, sub_zero] using h1
    have hfn : (fun y' ↦ regDislocationStress2D E ν b ζ x y' 1 1) =
        fun y' ↦ c * ((y' * (x ^ 2 - y' ^ 2 - ζ ^ 2)) / (ζ ^ 2 + x ^ 2 + y' ^ 2) ^ 2) :=
      funext fun y' ↦ hpref x y' _
    rw [hfn]
    exact (hnum.fun_div hRy hR2).const_mul c
  rw [hd00.deriv, hd01.deriv, hd10.deriv, hd11.deriv]
  refine ⟨?_, ?_⟩ <;> { field_simp [hR2]; ring }

/-- Erratum counterexample for Section 4.1.2 (line 631 of `template.tex`): the literal printed
normal stress `σ_yy^printed(x, y) = σ₀ x (ζ² + x² - y²)` (copy-pasted from `σ_xy`) violates
elastostatic equilibrium `∂_x σ_yx + ∂_y σ_yy = 0` at `(x, y) = (2, 0)` for `E = 2π`, `ν = 0`,
`b = 1`, `ζ = 1`. -/
theorem regDislocationPrintedStress_not_div_free :
    let σyyPrinted := fun x y : ℝ ↦
      regDislocationPrefactor (2 * Real.pi) 0 1 1 x y * (x * (1 ^ 2 + x ^ 2 - y ^ 2))
    deriv (fun x' ↦ regDislocationStress2D (2 * Real.pi) 0 1 1 x' 0 1 0) 2 +
      deriv (fun y' ↦ σyyPrinted 2 y') 0 ≠ 0 := by
  intro σyyPrinted
  have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := fun t ↦ by
    have hm := (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
    simpa only [sq, one_mul, mul_one, two_mul] using hm
  have h10_fn : (fun x' : ℝ ↦ regDislocationStress2D (2 * Real.pi) 0 1 1 x' 0 1 0) =
      fun x' : ℝ ↦ x' / (1 + x' ^ 2) := by
    ext x'
    simp only [regDislocationStress2D_one_zero, regDislocationPrefactor_apply]
    have hpos : (1 : ℝ) + x' ^ 2 ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hpos]
    ring
  have hd10 : HasDerivAt (fun x' : ℝ ↦ x' / (1 + x' ^ 2))
      ((1 * (1 + 2 ^ 2) - 2 * (2 * 2)) / (1 + 2 ^ 2) ^ 2) 2 := by
    have hden2 : HasDerivAt (fun x' : ℝ ↦ 1 + x' ^ 2) (2 * 2) 2 := by
      simpa only [zero_add] using (hasDerivAt_const (2 : ℝ) (1 : ℝ)).fun_add (hsq 2)
    exact (hasDerivAt_id' (2 : ℝ)).fun_div hden2 (by norm_num)
  have hyy_fn : (fun y' : ℝ ↦ σyyPrinted 2 y') =
      fun y' : ℝ ↦ (10 - 2 * y' ^ 2) / (5 + y' ^ 2) ^ 2 := by
    ext y'
    dsimp only [σyyPrinted]
    simp only [regDislocationPrefactor_apply]
    field_simp [Real.pi_ne_zero]
    ring
  have hdyy : HasDerivAt (fun y' : ℝ ↦ (10 - 2 * y' ^ 2) / (5 + y' ^ 2) ^ 2)
      (((-(2 * (2 * (0 : ℝ)))) * (5 + (0 : ℝ) ^ 2) ^ 2 -
        (10 - 2 * (0 : ℝ) ^ 2) * (2 * (5 + (0 : ℝ) ^ 2) * (2 * (0 : ℝ)))) /
        ((5 + (0 : ℝ) ^ 2) ^ 2) ^ 2) 0 := by
    have hnum : HasDerivAt (fun y' : ℝ ↦ 10 - 2 * y' ^ 2) (-(2 * (2 * (0 : ℝ)))) 0 := by
      simpa only [zero_sub] using
        (hasDerivAt_const (0 : ℝ) (10 : ℝ)).fun_sub ((hsq 0).const_mul 2)
    have hden_inner : HasDerivAt (fun y' : ℝ ↦ 5 + y' ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) (5 : ℝ)).fun_add (hsq 0)
    have hden : HasDerivAt (fun y' : ℝ ↦ (5 + y' ^ 2) ^ 2)
        (2 * (5 + (0 : ℝ) ^ 2) * (2 * (0 : ℝ))) 0 := by
      have hm := hden_inner.fun_mul hden_inner
      have hval : (2 * (0 : ℝ)) * (5 + (0 : ℝ) ^ 2) + (5 + (0 : ℝ) ^ 2) * (2 * (0 : ℝ)) =
          2 * (5 + (0 : ℝ) ^ 2) * (2 * (0 : ℝ)) := by ring
      rw [← hval]
      simpa only [sq] using hm
    exact hnum.fun_div hden (by norm_num)
  rw [h10_fn, hd10.deriv, hyy_fn, hdyy.deriv]
  norm_num

/-- Plane-stress isotropic Hooke constitutive map
`ε^{CE}(σ) = ((1 + ν) / E) σ - (ν / E) tr(σ) I₂`. -/
noncomputable def planeStressHooke (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 + ν) / E) • σ - (ν / E * Matrix.trace σ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem planeStressHooke_def (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStressHooke E ν σ =
      ((1 + ν) / E) • σ - (ν / E * Matrix.trace σ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rfl

/-- Exact equivalence between the tensorial plane-stress Hooke law and its directional component
formulas `ε_xx = (σ_xx - ν σ_yy) / E`, `ε_yy = (σ_yy - ν σ_xx) / E`, and
`ε_xy = ((1 + ν) / E) σ_xy`. -/
theorem planeStressHooke_entries (E ν : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStressHooke E ν σ 0 0 = (σ 0 0 - ν * σ 1 1) / E ∧
      planeStressHooke E ν σ 1 1 = (σ 1 1 - ν * σ 0 0) / E ∧
      planeStressHooke E ν σ 0 1 = (1 + ν) / E * σ 0 1 ∧
      planeStressHooke E ν σ 1 0 = (1 + ν) / E * σ 1 0 := by
  simp only [planeStressHooke, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.trace_fin_two, Matrix.one_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

/-- Three-dimensional isotropic Hooke constitutive map
`ε^{CE}(σ) = ((1 + ν) / E) σ - (ν / E) tr(σ) I₃`. -/
noncomputable def isotropicHooke3D (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 + ν) / E) • σ - (ν / E * Matrix.trace σ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem isotropicHooke3D_def (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicHooke3D E ν σ =
      ((1 + ν) / E) • σ - (ν / E * Matrix.trace σ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

/-- Three-dimensional shear Hooke relation `ε_yz = ((1 + ν) / E) σ_yz`. -/
theorem isotropicHooke3D_yz (E ν : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicHooke3D E ν σ 1 2 = (1 + ν) / E * σ 1 2 := by
  simp [isotropicHooke3D]

/-- Regularized 2D continuum edge-dislocation strain field `ε^{CE}(x, y)`. -/
noncomputable def hookeStrain2D (E ν b ζ x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  planeStressHooke E ν (regDislocationStress2D E ν b ζ x y)

theorem hookeStrain2D_def (E ν b ζ x y : ℝ) :
    hookeStrain2D E ν b ζ x y = planeStressHooke E ν (regDislocationStress2D E ν b ζ x y) := by
  rfl

@[simp]
theorem hookeStrain2D_apply (E ν b ζ x y : ℝ) (i j : Fin 2) :
    hookeStrain2D E ν b ζ x y i j =
      planeStressHooke E ν (regDislocationStress2D E ν b ζ x y) i j := by
  rfl

/-- When the core-regularization radius satisfies `ζ ≠ 0`, the denominator `(ζ² + x² + y²)²` is
strictly positive everywhere on `ℝ²` (including at the dislocation core `(0, 0)`), and every
component of `regDislocationStress2D` and `hookeStrain2D` is `C^∞` on `ℝ²`. -/
theorem contDiff_hookeStrain2D (E ν b : ℝ) {ζ : ℝ} (hζ : ζ ≠ 0) (i j : Fin 2) :
    (∀ p : EuclideanSpace ℝ (Fin 2), 0 < (ζ ^ 2 + p 0 ^ 2 + p 1 ^ 2) ^ 2) ∧
      ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ regDislocationStress2D E ν b ζ (p 0) (p 1) i j) ∧
      ContDiff ℝ ⊤
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ hookeStrain2D E ν b ζ (p 0) (p 1) i j) := by
  have hden_pos : ∀ p : EuclideanSpace ℝ (Fin 2), 0 < (ζ ^ 2 + p 0 ^ 2 + p 1 ^ 2) ^ 2 := fun p ↦
    pow_pos (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hζ) (sq_nonneg _)) (sq_nonneg _)) 2
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hx : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := proj0.contDiff
  have hy : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := proj1.contDiff
  have hpre_cd : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ regDislocationPrefactor E ν b ζ (p 0) (p 1)) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ regDislocationPrefactor E ν b ζ (p 0) (p 1)) =
        fun p ↦ (E * b / (2 * Real.pi * (1 - ν ^ 2))) *
          ((ζ ^ 2 + p 0 ^ 2 + p 1 ^ 2) ^ 2)⁻¹ := by
      ext p
      simp only [regDislocationPrefactor_apply, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [heq]
    exact contDiff_const.mul
      ((((contDiff_const.add (hx.pow 2)).add (hy.pow 2)).pow 2).inv fun p ↦
        ne_of_gt (hden_pos p))
  have hstress_cd : ∀ a c : Fin 2, ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ regDislocationStress2D E ν b ζ (p 0) (p 1) a c) := by
    intro a c
    fin_cases a <;> fin_cases c
    · simpa using hpre_cd.mul
        (hy.neg.mul ((contDiff_const.add (contDiff_const.mul (hx.pow 2))).add (hy.pow 2)))
    · simpa using hpre_cd.mul (hx.mul ((contDiff_const.add (hx.pow 2)).sub (hy.pow 2)))
    · simpa using hpre_cd.mul (hx.mul ((contDiff_const.add (hx.pow 2)).sub (hy.pow 2)))
    · simpa using hpre_cd.mul (hy.mul (((hx.pow 2).sub (hy.pow 2)).sub contDiff_const))
  have hstrain_cd : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ hookeStrain2D E ν b ζ (p 0) (p 1) i j) := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ hookeStrain2D E ν b ζ (p 0) (p 1) 0 0) =
          fun p ↦ (regDislocationStress2D E ν b ζ (p 0) (p 1) 0 0 -
            ν * regDislocationStress2D E ν b ζ (p 0) (p 1) 1 1) * E⁻¹ := by
        ext p
        rw [hookeStrain2D_apply, (planeStressHooke_entries _ _ _).1, div_eq_mul_inv]
      rw [heq]
      exact ((hstress_cd 0 0).sub (contDiff_const.mul (hstress_cd 1 1))).mul contDiff_const
    · have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ hookeStrain2D E ν b ζ (p 0) (p 1) 0 1) =
          fun p ↦ ((1 + ν) / E) * regDislocationStress2D E ν b ζ (p 0) (p 1) 0 1 := by
        ext p
        rw [hookeStrain2D_apply, (planeStressHooke_entries _ _ _).2.2.1]
      rw [heq]
      exact contDiff_const.mul (hstress_cd 0 1)
    · have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ hookeStrain2D E ν b ζ (p 0) (p 1) 1 0) =
          fun p ↦ ((1 + ν) / E) * regDislocationStress2D E ν b ζ (p 0) (p 1) 1 0 := by
        ext p
        rw [hookeStrain2D_apply, (planeStressHooke_entries _ _ _).2.2.2]
      rw [heq]
      exact contDiff_const.mul (hstress_cd 1 0)
    · have heq : (fun p : EuclideanSpace ℝ (Fin 2) ↦ hookeStrain2D E ν b ζ (p 0) (p 1) 1 1) =
          fun p ↦ (regDislocationStress2D E ν b ζ (p 0) (p 1) 1 1 -
            ν * regDislocationStress2D E ν b ζ (p 0) (p 1) 0 0) * E⁻¹ := by
        ext p
        rw [hookeStrain2D_apply, (planeStressHooke_entries _ _ _).2.1, div_eq_mul_inv]
      rw [heq]
      exact ((hstress_cd 1 1).sub (contDiff_const.mul (hstress_cd 0 0))).mul contDiff_const
  exact ⟨hden_pos, hstress_cd i j, hstrain_cd⟩

/-- Far-field `O(r⁻¹)` decay of the regularized continuum dislocation strain tensor: for physical
parameters `0 < E`, `|ν| < 1`, `0 < b`, and any core radius `ζ`, there exists an explicit `C > 0`
such that `‖hookeStrain2D E ν b ζ x y‖ ≤ C / √(x² + y²)` whenever `x² + y² ≥ 1`. -/
theorem hookeStrain2D_far_field_decay {E ν b : ℝ} (hE : 0 < E) (hν : |ν| < 1) (hb : 0 < b)
    (ζ : ℝ) :
    ∃ C > 0, ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 1 →
      ‖hookeStrain2D E ν b ζ x y‖ ≤ C / Real.sqrt (x ^ 2 + y ^ 2) := by
  have hν_sq : 0 < 1 - ν ^ 2 := by
    have habs : ν ^ 2 < 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ν]
    linarith
  let K := (1 + |ν|) * (b * (3 * ζ ^ 2 + 3)) / (2 * Real.pi * (1 - ν ^ 2))
  have hK_pos : 0 < K := by
    refine div_pos ?_ (mul_pos (mul_pos two_pos Real.pi_pos) hν_sq)
    exact mul_pos (by linarith [abs_nonneg ν])
      (mul_pos hb (by nlinarith [sq_nonneg ζ]))
  refine ⟨K, hK_pos, fun x y hr2 ↦ ?_⟩
  set r := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by linarith)
  have hx_le : |x| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg y])
  have hy_le : |y| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])
  have hden_ge : r ^ 4 ≤ (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 := by
    have hbase : r ^ 2 ≤ ζ ^ 2 + x ^ 2 + y ^ 2 := by linarith [sq_nonneg ζ, hr_sq]
    have hpow : (r ^ 2) ^ 2 ≤ (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg r) hbase 2
    linarith
  have hnum1 : |-y * (3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2)| ≤ (3 * ζ ^ 2 + 3) * r ^ 3 := by
    rw [abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2)]
    have hpoly : 3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2 ≤ (3 * ζ ^ 2 + 3) * r ^ 2 := by
      nlinarith [sq_nonneg ζ, sq_nonneg x, sq_nonneg y, hr_sq, hr2]
    calc |y| * (3 * ζ ^ 2 + 3 * x ^ 2 + y ^ 2)
      _ ≤ r * ((3 * ζ ^ 2 + 3) * r ^ 2) :=
          mul_le_mul hy_le hpoly (by positivity) (le_of_lt hr_pos)
      _ = (3 * ζ ^ 2 + 3) * r ^ 3 := by ring
  have hnum2 : |x * (ζ ^ 2 + x ^ 2 - y ^ 2)| ≤ (3 * ζ ^ 2 + 3) * r ^ 3 := by
    rw [abs_mul]
    have hpoly : |ζ ^ 2 + x ^ 2 - y ^ 2| ≤ (3 * ζ ^ 2 + 3) * r ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ζ, sq_nonneg x, sq_nonneg y, hr_sq, hr2]
    calc |x| * |ζ ^ 2 + x ^ 2 - y ^ 2|
      _ ≤ r * ((3 * ζ ^ 2 + 3) * r ^ 2) :=
          mul_le_mul hx_le hpoly (abs_nonneg _) (le_of_lt hr_pos)
      _ = (3 * ζ ^ 2 + 3) * r ^ 3 := by ring
  have hnum3 : |y * (x ^ 2 - y ^ 2 - ζ ^ 2)| ≤ (3 * ζ ^ 2 + 3) * r ^ 3 := by
    rw [abs_mul]
    have hpoly : |x ^ 2 - y ^ 2 - ζ ^ 2| ≤ (3 * ζ ^ 2 + 3) * r ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ζ, sq_nonneg x, sq_nonneg y, hr_sq, hr2]
    calc |y| * |x ^ 2 - y ^ 2 - ζ ^ 2|
      _ ≤ r * ((3 * ζ ^ 2 + 3) * r ^ 2) :=
          mul_le_mul hy_le hpoly (abs_nonneg _) (le_of_lt hr_pos)
      _ = (3 * ζ ^ 2 + 3) * r ^ 3 := by ring
  have hfrac : ∀ N : ℝ, |N| ≤ (3 * ζ ^ 2 + 3) * r ^ 3 →
      |regDislocationPrefactor E ν b ζ x y * N| / E ≤
        (b * (3 * ζ ^ 2 + 3)) / (2 * Real.pi * (1 - ν ^ 2)) / r := by
    intro N hN
    have hden_pos : 0 < 2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 :=
      mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hν_sq)
        (by nlinarith [hden_ge, pow_pos hr_pos 4])
    have hpre_nonneg : 0 ≤ regDislocationPrefactor E ν b ζ x y := by
      rw [regDislocationPrefactor_apply]
      exact div_nonneg (mul_nonneg (le_of_lt hE) (le_of_lt hb)) (le_of_lt hden_pos)
    rw [abs_mul, abs_of_nonneg hpre_nonneg, regDislocationPrefactor_apply]
    have hsimp :
        E * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) * |N| / E =
          (b / (2 * Real.pi * (1 - ν ^ 2))) * (|N| / (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2) := by
      field_simp [ne_of_gt hE]
    rw [hsimp]
    have hq : |N| / (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2 ≤ (3 * ζ ^ 2 + 3) / r := by
      have hr4_pos : 0 < r ^ 4 := pow_pos hr_pos 4
      calc |N| / (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2
        _ ≤ |N| / r ^ 4 :=
            div_le_div_of_nonneg_left (abs_nonneg N) hr4_pos hden_ge
        _ ≤ ((3 * ζ ^ 2 + 3) * r ^ 3) / r ^ 4 :=
            div_le_div_of_nonneg_right hN (le_of_lt hr4_pos)
        _ = (3 * ζ ^ 2 + 3) / r := by
            field_simp [ne_of_gt hr_pos]
    calc (b / (2 * Real.pi * (1 - ν ^ 2))) * (|N| / (ζ ^ 2 + x ^ 2 + y ^ 2) ^ 2)
      _ ≤ (b / (2 * Real.pi * (1 - ν ^ 2))) * ((3 * ζ ^ 2 + 3) / r) :=
          mul_le_mul_of_nonneg_left hq
            (div_nonneg (le_of_lt hb) (le_of_lt (mul_pos (mul_pos two_pos Real.pi_pos) hν_sq)))
      _ = (b * (3 * ζ ^ 2 + 3)) / (2 * Real.pi * (1 - ν ^ 2)) / r := by ring
  let B := (b * (3 * ζ ^ 2 + 3)) / (2 * Real.pi * (1 - ν ^ 2)) / r
  have hs00 : |regDislocationStress2D E ν b ζ x y 0 0| / E ≤ B := by
    rw [regDislocationStress2D_zero_zero]; exact hfrac _ hnum1
  have hs01 : |regDislocationStress2D E ν b ζ x y 0 1| / E ≤ B := by
    rw [regDislocationStress2D_zero_one]; exact hfrac _ hnum2
  have hs10 : |regDislocationStress2D E ν b ζ x y 1 0| / E ≤ B := by
    rw [regDislocationStress2D_one_zero]; exact hfrac _ hnum2
  have hs11 : |regDislocationStress2D E ν b ζ x y 1 1| / E ≤ B := by
    rw [regDislocationStress2D_one_one]; exact hfrac _ hnum3
  have hlin_comb : ∀ a c : ℝ, a / E ≤ B → c / E ≤ B → 0 ≤ c →
      (a + |ν| * c) / E ≤ K / r := by
    intro a c ha hc _
    have hrew : (a + |ν| * c) / E = a / E + |ν| * (c / E) := by ring
    have hKR : K / r = (1 + |ν|) * B := by dsimp only [K, B]; ring
    have hm := mul_le_mul_of_nonneg_left hc (abs_nonneg ν)
    rw [hrew, hKR]
    linarith
  rw [Matrix.norm_le_iff (div_nonneg (le_of_lt hK_pos) (le_of_lt hr_pos))]
  intro i j
  rw [Real.norm_eq_abs, hookeStrain2D_apply]
  have h1ν : |1 + ν| ≤ 1 + |ν| := by
    simpa using abs_add_le (1 : ℝ) ν
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [(planeStressHooke_entries _ _ _).1, abs_div, abs_of_pos hE]
    have hsub := abs_sub (regDislocationStress2D E ν b ζ x y 0 0)
      (ν * regDislocationStress2D E ν b ζ x y 1 1)
    rw [abs_mul] at hsub
    exact (div_le_div_of_nonneg_right hsub (le_of_lt hE)).trans
      (hlin_comb _ _ hs00 hs11 (abs_nonneg _))
  · rw [(planeStressHooke_entries _ _ _).2.2.1, abs_mul, abs_div, abs_of_pos hE]
    have hrew : |1 + ν| / E * |regDislocationStress2D E ν b ζ x y 0 1| =
        |1 + ν| * (|regDislocationStress2D E ν b ζ x y 0 1| / E) := by ring
    rw [hrew]
    calc |1 + ν| * (|regDislocationStress2D E ν b ζ x y 0 1| / E)
      _ ≤ (1 + |ν|) * B :=
          mul_le_mul h1ν hs01 (div_nonneg (abs_nonneg _) (le_of_lt hE))
            (by linarith [abs_nonneg ν])
      _ = K / r := by dsimp only [K, B]; ring
  · rw [(planeStressHooke_entries _ _ _).2.2.2, abs_mul, abs_div, abs_of_pos hE]
    have hrew : |1 + ν| / E * |regDislocationStress2D E ν b ζ x y 1 0| =
        |1 + ν| * (|regDislocationStress2D E ν b ζ x y 1 0| / E) := by ring
    rw [hrew]
    calc |1 + ν| * (|regDislocationStress2D E ν b ζ x y 1 0| / E)
      _ ≤ (1 + |ν|) * B :=
          mul_le_mul h1ν hs10 (div_nonneg (abs_nonneg _) (le_of_lt hE))
            (by linarith [abs_nonneg ν])
      _ = K / r := by dsimp only [K, B]; ring
  · rw [(planeStressHooke_entries _ _ _).2.1, abs_div, abs_of_pos hE]
    have hsub := abs_sub (regDislocationStress2D E ν b ζ x y 1 1)
      (ν * regDislocationStress2D E ν b ζ x y 0 0)
    rw [abs_mul] at hsub
    exact (div_le_div_of_nonneg_right hsub (le_of_lt hE)).trans
      (hlin_comb _ _ hs11 hs00 (abs_nonneg _))

/-- Sharpness of the `O(r⁻¹)` decay rate: along the positive `y`-ray `(0, y)` (`y ≥ 1`),
`|ε_xx^{CE}(0, y)|` is bounded below by `c / y` with `c > 0`, confirming genuine `Θ(r⁻¹)`
behavior. -/
theorem hookeStrain2D_ray_lower_bound {E ν b : ℝ} (hE : 0 < E) (hν : |ν| < 1) (hb : 0 < b)
    (ζ : ℝ) :
    ∃ c > 0, ∀ y : ℝ, 1 ≤ y →
      c / y ≤ |hookeStrain2D E ν b ζ 0 y 0 0| := by
  have h1mν : 0 < 1 - ν := by linarith [(abs_lt.mp hν).2]
  have h1pν : 0 < 1 + ν := by linarith [(abs_lt.mp hν).1]
  have hν_sq : 0 < 1 - ν ^ 2 := by nlinarith
  let c := (1 - ν) * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + 1) ^ 2)
  have hc_pos : 0 < c :=
    div_pos (mul_pos h1mν hb) (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hν_sq)
      (pow_pos (by linarith [sq_nonneg ζ]) 2))
  refine ⟨c, hc_pos, fun y hy ↦ ?_⟩
  rw [hookeStrain2D_apply, (planeStressHooke_entries _ _ _).1, regDislocationStress2D_zero_zero,
    regDislocationStress2D_one_one, regDislocationPrefactor_apply]
  have hsimp :
      (E * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + 0 ^ 2 + y ^ 2) ^ 2) *
          (-y * (3 * ζ ^ 2 + 3 * 0 ^ 2 + y ^ 2)) -
        ν * (E * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + 0 ^ 2 + y ^ 2) ^ 2) *
          (y * (0 ^ 2 - y ^ 2 - ζ ^ 2)))) / E =
        -(b * y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2) /
          (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + y ^ 2) ^ 2)) := by
    field_simp [ne_of_gt hE]
    ring
  rw [hsimp, abs_neg]
  have h3mν : 0 < 3 - ν := by linarith
  have hpos_rhs : 0 ≤ b * y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2) /
      (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + y ^ 2) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hb) (by linarith))
      (add_nonneg (mul_nonneg (le_of_lt h3mν) (sq_nonneg ζ))
        (mul_nonneg (le_of_lt h1mν) (sq_nonneg y))))
      (le_of_lt (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hν_sq)
        (pow_pos (by nlinarith [sq_nonneg ζ]) 2)))
  rw [abs_of_nonneg hpos_rhs]
  have hden_le : (ζ ^ 2 + y ^ 2) ^ 2 ≤ (ζ ^ 2 + 1) ^ 2 * y ^ 4 := by
    have hbase : ζ ^ 2 + y ^ 2 ≤ (ζ ^ 2 + 1) * y ^ 2 := by
      have hy2 : 1 ≤ y ^ 2 := by nlinarith
      nlinarith [sq_nonneg ζ]
    have hpow := pow_le_pow_left₀ (by nlinarith [sq_nonneg ζ]) hbase 2
    linarith [show ((ζ ^ 2 + 1) * y ^ 2) ^ 2 = (ζ ^ 2 + 1) ^ 2 * y ^ 4 by ring]
  have hnum_ge : (1 - ν) * y ^ 3 ≤ y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2) := by
    have hnn : 0 ≤ y * (3 - ν) * ζ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (le_of_lt h3mν)) (sq_nonneg ζ)
    linarith [show y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2) =
      y * (3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 3 by ring]
  have hy_pos : 0 < y := by linarith
  have hratio : (1 - ν) / ((ζ ^ 2 + 1) ^ 2 * y) ≤
      (y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2)) / (ζ ^ 2 + y ^ 2) ^ 2 := by
    calc (1 - ν) / ((ζ ^ 2 + 1) ^ 2 * y)
      _ = ((1 - ν) * y ^ 3) / ((ζ ^ 2 + 1) ^ 2 * y ^ 4) := by
          field_simp [ne_of_gt hy_pos]
      _ ≤ (y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2)) / ((ζ ^ 2 + 1) ^ 2 * y ^ 4) :=
          div_le_div_of_nonneg_right hnum_ge
            (mul_nonneg (sq_nonneg _) (by positivity))
      _ ≤ (y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2)) / (ζ ^ 2 + y ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (le_of_lt h3mν) (sq_nonneg ζ))
              (mul_nonneg (le_of_lt h1mν) (sq_nonneg y))))
            (pow_pos (by nlinarith [sq_nonneg ζ]) 2) hden_le
  have hfac_pos : 0 ≤ b / (2 * Real.pi * (1 - ν ^ 2)) :=
    div_nonneg (le_of_lt hb) (le_of_lt (mul_pos (mul_pos two_pos Real.pi_pos) hν_sq))
  have hm := mul_le_mul_of_nonneg_left hratio hfac_pos
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hz1_ne : (ζ ^ 2 + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith [sq_nonneg ζ])
  have hzy_ne : (ζ ^ 2 + y ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by nlinarith [sq_nonneg ζ])
  dsimp only [c]
  calc (1 - ν) * b / (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + 1) ^ 2) / y
    _ = (b / (2 * Real.pi * (1 - ν ^ 2))) * ((1 - ν) / ((ζ ^ 2 + 1) ^ 2 * y)) := by
          field_simp [h2pi_ne, ne_of_gt hν_sq, hz1_ne, ne_of_gt hy_pos]
    _ ≤ (b / (2 * Real.pi * (1 - ν ^ 2))) *
          ((y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2)) / (ζ ^ 2 + y ^ 2) ^ 2) := hm
    _ = b * y * ((3 - ν) * ζ ^ 2 + (1 - ν) * y ^ 2) /
          (2 * Real.pi * (1 - ν ^ 2) * (ζ ^ 2 + y ^ 2) ^ 2) := by
          field_simp [h2pi_ne, ne_of_gt hν_sq, hzy_ne]

end Papers.arxiv_2410_22720
