module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Tarable, Laura Dossi, Giuseppe
   Virone, Alessandro Nordio, "IRS Configuration Techniques for Ultra Wideband Signals and THz
   Communications", arXiv:2401.05164 (v1), https://arxiv.org/abs/2401.05164v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05164.SystemModel
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Topology.Order.Compact

/-!
# Sub-Optimal IRS Configuration Techniques and Narrowband Optimality Conditions

This module formalizes Sections IV-B, IV-C, IV-C1, and Appendices B and C of Alberto Tarable,
Laura Dossi, Giuseppe Virone, and Alessandro Nordio, *IRS Configuration Techniques for Ultra
Wideband Signals and THz Communications* (`arXiv:2401.05164v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_05164.maxEigPhaseHeuristic`,
  `Papers.arxiv_2401_05164.isUnimodular_maxEigPhaseHeuristic`,
  `Papers.arxiv_2401_05164.sphere_relaxation_achieved`, and
  `Papers.arxiv_2401_05164.hermitian_quadForm_re_le_of_sphere`: dominant-eigenvector phase
  extraction heuristic $\gamma_\ell^\star = e^{j \arg(\widetilde{\gamma}_\ell)}$ (`eq:eig`) and
  spherical relaxation $\boldsymbol{\gamma}^{\mathsf{H}}\boldsymbol{\gamma} = L$ analysis for the
  multipath-free Unimodular-Constraint Quadratic Problem (UCQP, `eq:UCQP_no_mpath`).
* `Papers.arxiv_2401_05164.narrowbandConfig`,
  `Papers.arxiv_2401_05164.isUnimodular_narrowbandConfig`, and
  `Papers.arxiv_2401_05164.smallArrayPathMatrix`: narrowband configuration family
  $\gamma_\ell^{\mathrm{NB}}(f_0) = e^{j 2\pi f_0 \tau_\ell}$ (`eq:NB`) and small-array IRS path
  model $\mathbf{H}_\ell(f) = K_\ell \mathbf{A}(f) e^{-j 2\pi f \tau_\ell}$ (`eq:hyp1`).
* `Papers.arxiv_2401_05164.monochromaticCorrelationMatrix` and
  `Papers.arxiv_2401_05164.proposition_3_monochromatic_nb_optimal`: rank-1 correlation matrix
  factorization $\mathbf{T} = M_0 \mathbf{z}\mathbf{z}^{\mathsf{H}}$ and global optimality of
  $\boldsymbol{\gamma}^{\mathrm{NB}}(f_0)$ for monochromatic signals (`prop:2`, Appendix B).
* `Papers.arxiv_2401_05164.delaySpread`, `Papers.arxiv_2401_05164.widebandKernelMatrix`,
  `Papers.arxiv_2401_05164.irsCorrelationMatrix_smallArray_wideband`,
  `Papers.arxiv_2401_05164.proposition_4_wideband_nb_optimal`,
  `Papers.arxiv_2401_05164.delaySpread_linearArray`,
  `Papers.arxiv_2401_05164.bandwidth_delaySpread_cond_linearArray`, and
  `Papers.arxiv_2401_05164.normalized_bandwidth_cond_halfWavelength`: wideband Hadamard
  factorization $\mathbf{T}^{\mathsf{T}} = \widetilde{\mathbf{T}} \odot
  \boldsymbol{\gamma}^{\mathrm{NB}}(f_0)(\boldsymbol{\gamma}^{\mathrm{NB}}(f_0))^{\mathsf{H}}$
  (equivalently $[\mathbf{T}]_{\ell,\ell'} = [\widetilde{\mathbf{T}}]_{\ell,\ell'}
  (\gamma_\ell^{\mathrm{NB}}(f_0))^* \gamma_{\ell'}^{\mathrm{NB}}(f_0)$), global optimality under
  the delay-spread bandwidth condition $B_w \le 1 / (2 T_{\mathrm{DS}})$ (`prop:3`, `eq:f_cond`,
  Appendix C), and 2D far-field linear-array corollaries (`eq:f_cond_1`, `eq:f_cond_2`).

## Source correspondence

* Section IV-B, Equations `eq:UCQP_no_mpath`, `eq:eig` (lines 795–821): `maxEigPhaseHeuristic`,
  `isUnimodular_maxEigPhaseHeuristic`, `sphere_relaxation_achieved`,
  `hermitian_quadForm_re_le_of_sphere`.
* Section IV-C, Equation `eq:NB` (lines 824–852): `narrowbandConfig`,
  `isUnimodular_narrowbandConfig`, `narrowbandConfig_eq_phaseShiftVector`.
* Section IV-C1, Equation `eq:hyp1` (lines 854–899): `smallArrayPathMatrix`,
  `trace_smallArrayPathMatrix_mul_conjTranspose`.
* Section IV-C1, Proposition `prop:2` & Appendix B (lines 901–907, 1774–1800):
  `monochromaticCorrelationMatrix`, `monochromaticCorrelationMatrix_eq_smul_vecMulVec`,
  `ucqpObjective_monochromatic`, `proposition_3_monochromatic_nb_optimal`.
* Section IV-C1, Proposition `prop:3`, Equations `eq:f_cond`, `eq:f_cond_1`, `eq:f_cond_2`, &
  Appendix C (lines 910–957, 1801–1827): `delaySpread`, `widebandKernelMatrix`,
  `widebandKernelMatrix_nonneg`, `widebandKernelMatrix_pos`,
  `irsCorrelationMatrix_smallArray_wideband`, `proposition_4_wideband_nb_optimal`,
  `delaySpread_linearArray`, `bandwidth_delaySpread_cond_linearArray`,
  `normalized_bandwidth_cond_halfWavelength`.

## Formalization Notes

See `README.md#formalization-notes` for the Appendix C Hadamard transpose discrepancy, the
unimodular vs. spherical constraint in `prop:2` and `prop:3`, and the worst-case angle typo in
Section IV-C1 (`eq:f_cond_2`).
-/

public section

namespace Papers.arxiv_2401_05164

open MeasureTheory Matrix Complex Filter Topology
open scoped Matrix ComplexOrder

private theorem norm_exp_neg_I_mul_real (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have hEq : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hEq, Complex.norm_exp_ofReal_mul_I]

private theorem integrableOn_finset_sum_aux {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {B : Set ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) B) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section IV-B: Eigenvalue-Based Phase Heuristic and Spherical Relaxation -/

/-- Dominant-eigenvector phase extraction heuristic
$\gamma_\ell^\star = e^{j \arg(u_\ell)}$ projecting an arbitrary vector
$\mathbf{u} \in \mathbb{C}^L$ (in particular $\widetilde{\boldsymbol{\gamma}} =
\sqrt{L}\mathbf{u}^{\max}$) onto the unimodular torus $|\gamma_\ell^\star| = 1$. -/
@[expose] noncomputable def maxEigPhaseHeuristic {L : ℕ} (u : Fin L → ℂ) : Fin L → ℂ :=
  fun ℓ ↦ Complex.exp (Complex.I * (Complex.arg (u ℓ) : ℂ))

theorem maxEigPhaseHeuristic_def {L : ℕ} (u : Fin L → ℂ) :
    maxEigPhaseHeuristic u = fun ℓ ↦ Complex.exp (Complex.I * (Complex.arg (u ℓ) : ℂ)) := rfl

@[simp, grind =]
theorem maxEigPhaseHeuristic_apply {L : ℕ} (u : Fin L → ℂ) (ℓ : Fin L) :
    maxEigPhaseHeuristic u ℓ = Complex.exp (Complex.I * (Complex.arg (u ℓ) : ℂ)) := rfl

/-- `maxEigPhaseHeuristic u` coincides with `phaseShiftVector` evaluated at the componentwise
complex arguments $\theta_\ell = \arg(u_\ell)$. -/
theorem maxEigPhaseHeuristic_eq_phaseShiftVector {L : ℕ} (u : Fin L → ℂ) :
    maxEigPhaseHeuristic u = phaseShiftVector (fun ℓ ↦ Complex.arg (u ℓ)) := rfl

/-- The phase-extracted heuristic vector $\boldsymbol{\gamma}^\star$ always satisfies the
unimodular constraint $|\gamma_\ell^\star| = 1$ for all $\ell$. -/
theorem isUnimodular_maxEigPhaseHeuristic {L : ℕ} (u : Fin L → ℂ) :
    IsUnimodular (maxEigPhaseHeuristic u) :=
  isUnimodular_phaseShiftVector (fun ℓ ↦ Complex.arg (u ℓ))

/-- Scaling a unit-norm eigenvector $\mathbf{u}$ ($\mathbf{T}\mathbf{u} = \lambda \mathbf{u}$,
$\mathbf{u}^{\mathsf{H}}\mathbf{u} = 1$) by $\sqrt{L}$ produces
$\widetilde{\boldsymbol{\gamma}} = \sqrt{L}\mathbf{u}$ satisfying the spherical constraint
$\widetilde{\boldsymbol{\gamma}}^{\mathsf{H}}\widetilde{\boldsymbol{\gamma}} = L$ and achieving
quadratic objective $\mathrm{Re}\{\widetilde{\boldsymbol{\gamma}}^{\mathsf{H}}\mathbf{T}
\widetilde{\boldsymbol{\gamma}}\} = L \lambda$. -/
theorem sphere_relaxation_achieved {L : ℕ} (T : Matrix (Fin L) (Fin L) ℂ) (lam : ℝ)
    (u : Fin L → ℂ) (hu : T *ᵥ u = (lam : ℂ) • u) (hNorm : star u ⬝ᵥ u = 1) :
    let γTilde : Fin L → ℂ := ((Real.sqrt (L : ℝ) : ℝ) : ℂ) • u
    star γTilde ⬝ᵥ γTilde = (L : ℂ) ∧
      (star γTilde ⬝ᵥ (T *ᵥ γTilde)).re = (L : ℝ) * lam := by
  intro γTilde
  have hSq :
      star ((Real.sqrt (L : ℝ) : ℝ) : ℂ) * ((Real.sqrt (L : ℝ) : ℝ) : ℂ) = (L : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg L), Complex.ofReal_natCast]
  have hSphere : star γTilde ⬝ᵥ γTilde = (L : ℂ) := by
    have h1 : star γTilde ⬝ᵥ γTilde =
        (star ((Real.sqrt (L : ℝ) : ℝ) : ℂ) * ((Real.sqrt (L : ℝ) : ℝ) : ℂ)) *
          (star u ⬝ᵥ u) := by
      simp [γTilde, dotProduct, Pi.star_apply, Finset.mul_sum]; ring
    rw [h1, hSq, hNorm, mul_one]
  have hEig : T *ᵥ γTilde = (lam : ℂ) • γTilde := by
    have h1 : T *ᵥ γTilde = ((Real.sqrt (L : ℝ) : ℝ) : ℂ) • (T *ᵥ u) := by
      ext i; simp [γTilde, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [h1, hu]; simp [γTilde, smul_smul, mul_comm]
  have hQuad : star γTilde ⬝ᵥ (T *ᵥ γTilde) = (((L : ℝ) * lam : ℝ) : ℂ) := by
    have h1 : star γTilde ⬝ᵥ (T *ᵥ γTilde) = (lam : ℂ) * (star γTilde ⬝ᵥ γTilde) := by
      simp [hEig, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [h1, hSphere]; push_cast; ring
  exact ⟨hSphere, by rw [hQuad, Complex.ofReal_re]⟩

/-- For any Hermitian matrix $\mathbf{T} \in \mathbb{C}^{L \times L}$ whose eigenvalues satisfy
$\lambda_i(\mathbf{T}) \le \lambda_{\max}$ and any vector $\boldsymbol{\gamma} \in \mathbb{C}^L$
on the sphere $\boldsymbol{\gamma}^{\mathsf{H}}\boldsymbol{\gamma} = L$, the quadratic form obeys
$\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}\mathbf{T}\boldsymbol{\gamma}\} \le
L \lambda_{\max}$. -/
theorem hermitian_quadForm_re_le_of_sphere {L : ℕ} {T : Matrix (Fin L) (Fin L) ℂ}
    (hT : T.IsHermitian) {lamMax : ℝ} (hEig : ∀ i : Fin L, hT.eigenvalues i ≤ lamMax)
    {γ : Fin L → ℂ} (hSphere : star γ ⬝ᵥ γ = (L : ℂ)) :
    (star γ ⬝ᵥ (T *ᵥ γ)).re ≤ (L : ℝ) * lamMax := by
  let U : Matrix (Fin L) (Fin L) ℂ := (hT.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℂ)
  let D : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.diagonal (fun i : Fin L ↦ (hT.eigenvalues i : ℂ))
  have hSpec : T = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hT.spectral_theorem
  let w : Fin L → ℂ := star U *ᵥ γ
  have hStarU : (star U)ᴴ = U := star_star U
  have hwNorm : (∑ i : Fin L, ‖w i‖ ^ 2) = (L : ℝ) := by
    have hUnit : U * star U = 1 := Unitary.coe_mul_star_self hT.eigenvectorUnitary
    have hwDot : star w ⬝ᵥ w = (L : ℂ) := by
      calc
        star w ⬝ᵥ w
          = star (star U *ᵥ γ) ⬝ᵥ (star U *ᵥ γ) := rfl
        _ = (star γ ᵥ* U) ⬝ᵥ (star U *ᵥ γ) := by rw [Matrix.star_mulVec, hStarU]
        _ = star γ ⬝ᵥ (U *ᵥ (star U *ᵥ γ)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star γ ⬝ᵥ ((U * star U) *ᵥ γ) := by rw [Matrix.mulVec_mulVec]
        _ = star γ ⬝ᵥ γ := by rw [hUnit, Matrix.one_mulVec]
        _ = (L : ℂ) := hSphere
    have hReal : ((∑ i : Fin L, ‖w i‖ ^ 2 : ℝ) : ℂ) = (L : ℂ) := by
      rw [Complex.ofReal_sum, ← hwDot, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    exact Complex.ofReal_injective hReal
  have hQuad : (star γ ⬝ᵥ (T *ᵥ γ)).re = ∑ i : Fin L, hT.eigenvalues i * ‖w i‖ ^ 2 := by
    have hAlg : star γ ⬝ᵥ (T *ᵥ γ) = ∑ i : Fin L, (hT.eigenvalues i : ℂ) * (star (w i) * w i) := by
      calc
        star γ ⬝ᵥ (T *ᵥ γ)
          = star γ ⬝ᵥ ((U * D * star U) *ᵥ γ) := by rw [hSpec]
        _ = star γ ⬝ᵥ (U *ᵥ (D *ᵥ (star U *ᵥ γ))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (star γ ᵥ* U) ⬝ᵥ (D *ᵥ w) := by rw [Matrix.dotProduct_mulVec]
        _ = star (star U *ᵥ γ) ⬝ᵥ (D *ᵥ w) := by rw [Matrix.star_mulVec, hStarU]
        _ = star w ⬝ᵥ (D *ᵥ w) := rfl
        _ = ∑ i : Fin L, (hT.eigenvalues i : ℂ) * (star (w i) * w i) := by
            simp only [dotProduct, D, mulVec_diagonal, Pi.star_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
    rw [hAlg, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  calc
    (star γ ⬝ᵥ (T *ᵥ γ)).re = ∑ i : Fin L, hT.eigenvalues i * ‖w i‖ ^ 2 := hQuad
    _ ≤ ∑ i : Fin L, lamMax * ‖w i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hEig i) (sq_nonneg _)
    _ = lamMax * ∑ i : Fin L, ‖w i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = (L : ℝ) * lamMax := by rw [hwNorm, mul_comm]

/-! ### Section IV-C: Narrowband Configuration Family and Small-Array Channel Model -/

/-- Narrowband (NB) IRS phase-shift configuration vector
$\gamma_\ell^{\mathrm{NB}}(f_0) = e^{j 2\pi f_0 \tau_\ell}$ tuned to reference frequency $f_0$ and
element delays $\tau_\ell$. -/
@[expose] noncomputable def narrowbandConfig {L : ℕ} (τ : Fin L → ℝ) (f0 : ℝ) : Fin L → ℂ :=
  fun ℓ ↦ Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ))

theorem narrowbandConfig_def {L : ℕ} (τ : Fin L → ℝ) (f0 : ℝ) :
    narrowbandConfig τ f0 = fun ℓ ↦ Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ)) := rfl

@[simp, grind =]
theorem narrowbandConfig_apply {L : ℕ} (τ : Fin L → ℝ) (f0 : ℝ) (ℓ : Fin L) :
    narrowbandConfig τ f0 ℓ = Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ)) := rfl

/-- `narrowbandConfig τ f0` equals `phaseShiftVector (fun ℓ ↦ 2 * Real.pi * f0 * τ ℓ)`. -/
theorem narrowbandConfig_eq_phaseShiftVector {L : ℕ} (τ : Fin L → ℝ) (f0 : ℝ) :
    narrowbandConfig τ f0 = phaseShiftVector (fun ℓ ↦ 2 * Real.pi * f0 * τ ℓ) := by
  ext ℓ; simp [narrowbandConfig_apply, phaseShiftVector_apply]

/-- Every narrowband configuration vector $\boldsymbol{\gamma}^{\mathrm{NB}}(f_0)$ satisfies the
unimodular constraint $|\gamma_\ell^{\mathrm{NB}}(f_0)| = 1$. -/
theorem isUnimodular_narrowbandConfig {L : ℕ} (τ : Fin L → ℝ) (f0 : ℝ) :
    IsUnimodular (narrowbandConfig τ f0) := by
  rw [narrowbandConfig_eq_phaseShiftVector]; exact isUnimodular_phaseShiftVector _

theorem star_narrowbandConfig_apply {L : ℕ} (τ : Fin L → ℝ) (f0 : ℝ) (ℓ : Fin L) :
    star (narrowbandConfig τ f0 ℓ) = Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ)) := by
  simpa [narrowbandConfig_apply, phaseShiftVector_apply] using
    star_phaseShiftVector_apply (fun ℓ ↦ 2 * Real.pi * f0 * τ ℓ) ℓ

/-- Small-array IRS path channel matrix
$\mathbf{H}_\ell(f) = K_\ell \mathbf{A}(f) e^{-j 2\pi f \tau_\ell}$ when the BS and UE arrays
subtend small angles from the IRS and molecular absorption across the band is negligible. -/
@[expose] noncomputable def smallArrayPathMatrix {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (τ : Fin L → ℝ) (ℓ : Fin L) (f : ℝ) :
    Matrix (Fin M₂) (Fin M₁) ℂ :=
  ((K ℓ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * f * τ ℓ))) • A f

theorem smallArrayPathMatrix_def {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (τ : Fin L → ℝ) (ℓ : Fin L) (f : ℝ) :
    smallArrayPathMatrix K A τ ℓ f =
      ((K ℓ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * f * τ ℓ))) • A f := rfl

@[simp, grind =]
theorem smallArrayPathMatrix_apply {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (τ : Fin L → ℝ) (ℓ : Fin L) (f : ℝ)
    (j : Fin M₂) (i : Fin M₁) :
    smallArrayPathMatrix K A τ ℓ f j i =
      (K ℓ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * f * τ ℓ)) * A f j i := by
  simp [smallArrayPathMatrix_def, mul_assoc]

/-- Pairwise trace identity for small-array IRS path matrices:
$\mathrm{tr}\{\mathbf{H}_\ell(f)\mathbf{G}\mathbf{H}_{\ell'}^{\mathsf{H}}(f)\} =
K_\ell K_{\ell'} \mathrm{tr}\{\mathbf{A}(f)\mathbf{G}\mathbf{A}^{\mathsf{H}}(f)\}
e^{j 2\pi f (\tau_{\ell'} - \tau_\ell)}$. -/
theorem trace_smallArrayPathMatrix_mul_conjTranspose {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (ℓ ℓ' : Fin L) (f : ℝ) :
    (smallArrayPathMatrix K A τ ℓ f * G * (smallArrayPathMatrix K A τ ℓ' f)ᴴ).trace =
      ((K ℓ * K ℓ' : ℝ) : ℂ) * (A f * G * (A f)ᴴ).trace *
        Complex.exp (Complex.I * (2 * Real.pi * f * (τ ℓ' - τ ℓ))) := by
  rw [smallArrayPathMatrix_def, smallArrayPathMatrix_def, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul]
  have hStar :
      star ((K ℓ' : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * f * τ ℓ'))) =
        (K ℓ' : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * f * τ ℓ')) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hExp :
      Complex.exp (-Complex.I * (2 * Real.pi * f * τ ℓ)) *
          Complex.exp (Complex.I * (2 * Real.pi * f * τ ℓ')) =
        Complex.exp (Complex.I * (2 * Real.pi * f * (τ ℓ' - τ ℓ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hStar, Complex.ofReal_mul, ← hExp]; ring

/-! ### Section IV-C1 & Appendix B: Proposition 3 (Monochromatic Narrowband Optimality) -/

/-- Monochromatic IRS spatial correlation matrix
$[\mathbf{T}]_{\ell,\ell'} = K_\ell K_{\ell'} \mathrm{tr}\{\mathbf{A}(f_0)\mathbf{G}_0
\mathbf{A}^{\mathsf{H}}(f_0)\} e^{j 2\pi f_0 (\tau_{\ell'} - \tau_\ell)}$ induced by a
monochromatic transmit PSD $\mathbf{G}(f) = \mathbf{G}_0 \delta(f - f_0)$. -/
@[expose] noncomputable def monochromaticCorrelationMatrix {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G0 : Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun ℓ ℓ' ↦
    ((K ℓ * K ℓ' : ℝ) : ℂ) * (A f0 * G0 * (A f0)ᴴ).trace *
      Complex.exp (Complex.I * (2 * Real.pi * f0 * (τ ℓ' - τ ℓ)))

theorem monochromaticCorrelationMatrix_def {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G0 : Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 : ℝ) :
    monochromaticCorrelationMatrix K A G0 τ f0 =
      Matrix.of fun ℓ ℓ' ↦
        ((K ℓ * K ℓ' : ℝ) : ℂ) * (A f0 * G0 * (A f0)ᴴ).trace *
          Complex.exp (Complex.I * (2 * Real.pi * f0 * (τ ℓ' - τ ℓ))) := rfl

@[simp, grind =]
theorem monochromaticCorrelationMatrix_apply {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G0 : Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 : ℝ) (ℓ ℓ' : Fin L) :
    monochromaticCorrelationMatrix K A G0 τ f0 ℓ ℓ' =
      ((K ℓ * K ℓ' : ℝ) : ℂ) * (A f0 * G0 * (A f0)ᴴ).trace *
        Complex.exp (Complex.I * (2 * Real.pi * f0 * (τ ℓ' - τ ℓ))) := rfl

/-- Rank-$1$ outer-product factorization $\mathbf{T} = M_0 \mathbf{z}\mathbf{z}^{\mathsf{H}}$ of
the monochromatic correlation matrix, where $M_0 = \mathrm{Re}\,\mathrm{tr}\{\mathbf{A}(f_0)
\mathbf{G}_0\mathbf{A}^{\mathsf{H}}(f_0)\}$ and $z_\ell = K_\ell e^{-j 2\pi f_0 \tau_\ell}$. -/
theorem monochromaticCorrelationMatrix_eq_smul_vecMulVec {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) {G0 : Matrix (Fin M₁) (Fin M₁) ℂ}
    (hG0 : G0.PosSemidef) (τ : Fin L → ℝ) (f0 : ℝ) :
    let M0 : ℝ := (A f0 * G0 * (A f0)ᴴ).trace.re
    let z : Fin L → ℂ := fun ℓ ↦ (K ℓ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ))
    monochromaticCorrelationMatrix K A G0 τ f0 = (M0 : ℂ) • Matrix.vecMulVec z (star z) := by
  intro M0 z
  have hPsd : (A f0 * G0 * (A f0)ᴴ).PosSemidef := posSemidef_receivedCovariance (A f0) hG0
  have hTrace : (A f0 * G0 * (A f0)ᴴ).trace = (M0 : ℂ) :=
    Complex.ext rfl (trace_im_eq_zero_of_posSemidef hPsd)
  ext ℓ ℓ'
  rw [monochromaticCorrelationMatrix_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, hTrace]
  have hStar :
      star (z ℓ') = (K ℓ' : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ')) := by
    simp only [z, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    ring
  have hExp :
      Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ)) *
          Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ')) =
        Complex.exp (Complex.I * (2 * Real.pi * f0 * (τ ℓ' - τ ℓ))) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hStar, Complex.ofReal_mul, ← hExp]; simp only [z]; ring

/-- Closed-form quadratic objective for the monochromatic correlation matrix:
$\mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}\mathbf{T}^{\mathsf{T}}\boldsymbol{\gamma}\} =
M_0 \left|\sum_{\ell=1}^L K_\ell \gamma_\ell e^{-j 2\pi f_0 \tau_\ell}\right|^2$. -/
theorem ucqpObjective_monochromatic {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) {G0 : Matrix (Fin M₁) (Fin M₁) ℂ}
    (hG0 : G0.PosSemidef) (τ : Fin L → ℝ) (f0 : ℝ) (γ : Fin L → ℂ) :
    let M0 : ℝ := (A f0 * G0 * (A f0)ᴴ).trace.re
    ucqpObjective (monochromaticCorrelationMatrix K A G0 τ f0)ᵀ 0 0 γ =
      M0 * ‖∑ ℓ : Fin L,
        (K ℓ : ℂ) * γ ℓ * Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ))‖ ^ 2 := by
  intro M0
  let z : Fin L → ℂ := fun ℓ ↦ (K ℓ : ℂ) * Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ))
  have hFac := monochromaticCorrelationMatrix_eq_smul_vecMulVec K A hG0 τ f0
  dsimp only at hFac
  rw [ucqpObjective_zero_multipath, hFac]
  let S : ℂ := ∑ ℓ : Fin L, γ ℓ * z ℓ
  have hAlg :
      star γ ⬝ᵥ (((M0 : ℂ) • Matrix.vecMulVec z (star z))ᵀ *ᵥ γ) = (M0 : ℂ) * (S * star S) := by
    simp only [S, dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul']
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hNormSq : S * star S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hSEq :
      S = ∑ ℓ : Fin L, (K ℓ : ℂ) * γ ℓ * Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ)) :=
    Finset.sum_congr rfl fun ℓ _ ↦ by simp only [z]; ring
  rw [hAlg, hNormSq, Complex.re_ofReal_mul, Complex.ofReal_re, hSEq]

/-- Value achieved by the narrowband configuration $\boldsymbol{\gamma}^{\mathrm{NB}}(f_0)$ on
the monochromatic correlation matrix: $M_0 \left(\sum_{\ell=1}^L K_\ell\right)^2$. -/
theorem ucqpObjective_monochromatic_narrowbandConfig {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) {G0 : Matrix (Fin M₁) (Fin M₁) ℂ}
    (hG0 : G0.PosSemidef) (τ : Fin L → ℝ) (f0 : ℝ) :
    let M0 : ℝ := (A f0 * G0 * (A f0)ᴴ).trace.re
    ucqpObjective (monochromaticCorrelationMatrix K A G0 τ f0)ᵀ 0 0 (narrowbandConfig τ f0) =
      M0 * (∑ ℓ : Fin L, K ℓ) ^ 2 := by
  intro M0
  rw [ucqpObjective_monochromatic K A hG0 τ f0 (narrowbandConfig τ f0)]
  congr 1
  have hSum :
      (∑ ℓ : Fin L, (K ℓ : ℂ) * narrowbandConfig τ f0 ℓ *
        Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ))) =
        ((∑ ℓ : Fin L, K ℓ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [narrowbandConfig_apply]
    have hCancel :
        Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ)) *
          Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ)) = 1 := by
      rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
    rw [mul_assoc, hCancel, mul_one]
  rw [hSum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Proposition 3** (`prop:2`, Appendix B): For a monochromatic signal at frequency $f_0$ and
small-array IRS channel $\mathbf{H}_\ell(f) = K_\ell\mathbf{A}(f)e^{-j 2\pi f \tau_\ell}$ with
$K_\ell \ge 0$ and $\mathbf{G}_0 \succeq \mathbf{0}$, the narrowband configuration
$\boldsymbol{\gamma}^{\mathrm{NB}}(f_0)$ globally maximizes received power over all unimodular
phase-shift vectors $\boldsymbol{\gamma}$. -/
theorem proposition_3_monochromatic_nb_optimal {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (hK : ∀ ℓ : Fin L, 0 ≤ K ℓ) (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    {G0 : Matrix (Fin M₁) (Fin M₁) ℂ} (hG0 : G0.PosSemidef) (τ : Fin L → ℝ) (f0 : ℝ)
    {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    let T := monochromaticCorrelationMatrix K A G0 τ f0
    ucqpObjective Tᵀ 0 0 γ ≤ ucqpObjective Tᵀ 0 0 (narrowbandConfig τ f0) ∧
      ucqpObjective T 0 0 γ ≤ ucqpObjective T 0 0 (star (narrowbandConfig τ f0)) := by
  intro T
  have hM0 : 0 ≤ (A f0 * G0 * (A f0)ᴴ).trace.re :=
    trace_receivedCovariance_re_nonneg (A f0) hG0
  have hBound : ∀ η : Fin L → ℂ, IsUnimodular η →
      ucqpObjective Tᵀ 0 0 η ≤ ucqpObjective Tᵀ 0 0 (narrowbandConfig τ f0) := by
    intro η hη
    rw [ucqpObjective_monochromatic K A hG0 τ f0 η,
      ucqpObjective_monochromatic_narrowbandConfig K A hG0 τ f0]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    have hTri :
        ‖∑ ℓ : Fin L, (K ℓ : ℂ) * η ℓ *
          Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ))‖ ≤ ∑ ℓ : Fin L, K ℓ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      have hNormExp : ‖Complex.exp (-Complex.I * (2 * ↑Real.pi * ↑f0 * ↑(τ ℓ)))‖ = 1 := by
        simpa using norm_exp_neg_I_mul_real (2 * Real.pi * f0 * τ ℓ)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hK ℓ), hη ℓ, hNormExp,
        mul_one, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hTri 2
  have hConjEq : ∀ η : Fin L → ℂ, ucqpObjective T 0 0 η = ucqpObjective Tᵀ 0 0 (star η) := by
    intro η
    simp only [ucqpObjective_zero_multipath, dotProduct, Pi.star_apply, star_star, Matrix.mulVec,
      Matrix.transpose_apply, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hBound γ hγ, ?_⟩
  rw [hConjEq γ, hConjEq (star (narrowbandConfig τ f0)), star_star]
  exact hBound (star γ) hγ.star

/-! ### Section IV-C1 & Appendix C: Proposition 4 (Wideband Narrowband Optimality) -/

/-- Delay spread $T_{\mathrm{DS}} = \max_{\ell, \ell' \in \{1, \dots, L\}}
|\tau_\ell - \tau_{\ell'}|$ across the $L$ IRS paths ($L \ge 1$). -/
@[expose] noncomputable def delaySpread {L : ℕ} [NeZero L] (τ : Fin L → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin L × Fin L)).sup' Finset.univ_nonempty fun p ↦ |τ p.1 - τ p.2|

theorem delaySpread_def {L : ℕ} [NeZero L] (τ : Fin L → ℝ) :
    delaySpread τ =
      (Finset.univ : Finset (Fin L × Fin L)).sup' Finset.univ_nonempty fun p ↦ |τ p.1 - τ p.2| :=
  rfl

theorem abs_sub_le_delaySpread {L : ℕ} [NeZero L] (τ : Fin L → ℝ) (ℓ ℓ' : Fin L) :
    |τ ℓ' - τ ℓ| ≤ delaySpread τ :=
  Finset.le_sup' (f := fun p : Fin L × Fin L ↦ |τ p.1 - τ p.2|) (Finset.mem_univ (ℓ', ℓ))

theorem delaySpread_nonneg {L : ℕ} [NeZero L] (τ : Fin L → ℝ) : 0 ≤ delaySpread τ :=
  (abs_nonneg _).trans (abs_sub_le_delaySpread τ ⟨0, NeZero.pos L⟩ ⟨0, NeZero.pos L⟩)

/-- Real Hadamard kernel matrix
$[\widetilde{\mathbf{T}}]_{\ell,\ell'} = K_\ell K_{\ell'} \int_{-B_w/2}^{B_w/2}
M(u)\cos(2\pi u (\tau_{\ell'} - \tau_\ell))\,\mathrm{d}u$ in the wideband decomposition
$\mathbf{T}^{\mathsf{T}} = \widetilde{\mathbf{T}} \odot \boldsymbol{\gamma}^{\mathrm{NB}}(f_0)
(\boldsymbol{\gamma}^{\mathrm{NB}}(f_0))^{\mathsf{H}}$ (equivalently
$[\mathbf{T}]_{\ell,\ell'} = [\widetilde{\mathbf{T}}]_{\ell,\ell'}
(\gamma_\ell^{\mathrm{NB}}(f_0))^* \gamma_{\ell'}^{\mathrm{NB}}(f_0)$). -/
@[expose] noncomputable def widebandKernelMatrix {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 Bw : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun ℓ ℓ' ↦
    K ℓ * K ℓ' *
      ∫ u in (-Bw / 2)..(Bw / 2),
        (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re *
          Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ))

theorem widebandKernelMatrix_def {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 Bw : ℝ) :
    widebandKernelMatrix K A G τ f0 Bw =
      Matrix.of fun ℓ ℓ' ↦
        K ℓ * K ℓ' *
          ∫ u in (-Bw / 2)..(Bw / 2),
            (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re *
              Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ)) := rfl

@[simp, grind =]
theorem widebandKernelMatrix_apply {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 Bw : ℝ) (ℓ ℓ' : Fin L) :
    widebandKernelMatrix K A G τ f0 Bw ℓ ℓ' =
      K ℓ * K ℓ' *
        ∫ u in (-Bw / 2)..(Bw / 2),
          (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re *
            Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ)) := rfl

private theorem two_pi_mul_abs_le_pi_div_two {L : ℕ} [NeZero L] {τ : Fin L → ℝ} {Bw u : ℝ}
    (hBw : 0 < Bw) (hCond : Bw * delaySpread τ ≤ 1 / 2)
    (hu : u ∈ Set.Icc (-Bw / 2) (Bw / 2)) (ℓ ℓ' : Fin L) :
    |2 * Real.pi * u * (τ ℓ' - τ ℓ)| ≤ Real.pi / 2 := by
  have huAbs : |u| ≤ Bw / 2 := abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  have hPi : 0 ≤ 2 * Real.pi := by positivity
  calc
    |2 * Real.pi * u * (τ ℓ' - τ ℓ)| = (2 * Real.pi) * |u| * |τ ℓ' - τ ℓ| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hPi]
    _ ≤ (2 * Real.pi) * (Bw / 2) * delaySpread τ :=
      mul_le_mul (mul_le_mul_of_nonneg_left huAbs hPi) (abs_sub_le_delaySpread τ ℓ ℓ')
        (abs_nonneg _) (by positivity)
    _ = Real.pi * (Bw * delaySpread τ) := by ring
    _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hCond Real.pi_pos.le
    _ = Real.pi / 2 := by ring

/-- Under the delay-spread bandwidth condition $B_w T_{\mathrm{DS}} \le 1/2$, every entry of the
wideband Hadamard kernel matrix $\widetilde{\mathbf{T}}$ is nonnegative. -/
theorem widebandKernelMatrix_nonneg {M₁ M₂ L : ℕ} [NeZero L] (K : Fin L → ℝ)
    (hK : ∀ ℓ : Fin L, 0 ≤ K ℓ) (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ) (f0 Bw : ℝ)
    (hBw : 0 < Bw) (hG : ∀ f ∈ Set.Icc (f0 - Bw / 2) (f0 + Bw / 2), (G f).PosSemidef)
    (hCond : Bw * delaySpread τ ≤ 1 / 2) (ℓ ℓ' : Fin L) :
    0 ≤ widebandKernelMatrix K A G τ f0 Bw ℓ ℓ' := by
  rw [widebandKernelMatrix_apply]
  refine mul_nonneg (mul_nonneg (hK ℓ) (hK ℓ'))
    (intervalIntegral.integral_nonneg (by linarith) fun u hu ↦ ?_)
  exact mul_nonneg
    (trace_receivedCovariance_re_nonneg (A (f0 + u))
      (hG (f0 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    (Real.cos_nonneg_of_mem_Icc (abs_le.mp (two_pi_mul_abs_le_pi_div_two hBw hCond hu ℓ ℓ')))

/-- When $K_\ell > 0$, $B_w T_{\mathrm{DS}} \le 1/2$, and
$\int_{-B_w/2}^{B_w/2} M(u)\,\mathrm{d}u > 0$, every entry of $\widetilde{\mathbf{T}}$ is strictly
positive. -/
theorem widebandKernelMatrix_pos {M₁ M₂ L : ℕ} [NeZero L] (K : Fin L → ℝ)
    (hK : ∀ ℓ : Fin L, 0 < K ℓ) (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ) (f0 Bw : ℝ)
    (hBw : 0 < Bw) (hG : ∀ f ∈ Set.Icc (f0 - Bw / 2) (f0 + Bw / 2), (G f).PosSemidef)
    (hInt : IntervalIntegrable (fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
      volume (-Bw / 2) (Bw / 2))
    (hPosInt : 0 < ∫ u in (-Bw / 2)..(Bw / 2),
      (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
    (hCond : Bw * delaySpread τ ≤ 1 / 2) (ℓ ℓ' : Fin L) :
    0 < widebandKernelMatrix K A G τ f0 Bw ℓ ℓ' := by
  let M : ℝ → ℝ := fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re
  let g : ℝ → ℝ := fun u ↦ M u * Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ))
  have hgInt : IntervalIntegrable g volume (-Bw / 2) (Bw / 2) :=
    hInt.mul_continuousOn
      (by fun_prop : Continuous fun u : ℝ ↦
        Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ))).continuousOn
  have hgNonneg : ∀ u ∈ Set.Icc (-Bw / 2) (Bw / 2), 0 ≤ g u := fun u hu ↦
    mul_nonneg
      (trace_receivedCovariance_re_nonneg (A (f0 + u))
        (hG (f0 + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩))
      (Real.cos_nonneg_of_mem_Icc (abs_le.mp (two_pi_mul_abs_le_pi_div_two hBw hCond hu ℓ ℓ')))
  have hIntPos : 0 < ∫ u in (-Bw / 2)..(Bw / 2), g u := by
    by_contra hNotPos
    have hSetZero : (∫ u in Set.Ioc (-Bw / 2) (Bw / 2), g u) = 0 := by
      rw [← intervalIntegral.integral_of_le (by linarith)]
      exact le_antisymm (not_lt.mp hNotPos)
        (intervalIntegral.integral_nonneg (by linarith) hgNonneg)
    have hNonnegAe : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc (-Bw / 2) (Bw / 2))] g := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun u hu ↦ hgNonneg u (Set.Ioc_subset_Icc_self hu)
    have hAeZero := (integral_eq_zero_iff_of_nonneg_ae hNonnegAe hgInt.1).mp hSetZero
    have hNotTop : ∀ᵐ u ∂(volume.restrict (Set.Ioc (-Bw / 2) (Bw / 2))), u ≠ Bw / 2 := by
      rw [ae_iff]
      have hSub : {u : ℝ | ¬ u ≠ Bw / 2} = {Bw / 2} := by ext x; simp
      rw [hSub, Measure.restrict_apply (measurableSet_singleton (Bw / 2))]
      exact measure_mono_null Set.inter_subset_left (measure_singleton _)
    have hMAeZero : ∀ᵐ u ∂(volume.restrict (Set.Ioc (-Bw / 2) (Bw / 2))), M u = 0 := by
      filter_upwards [hAeZero, hNotTop, ae_restrict_mem measurableSet_Ioc] with u hgu hne hioc
      have huAbsLt : |u| < Bw / 2 := abs_lt.mpr ⟨by linarith [hioc.1], lt_of_le_of_ne hioc.2 hne⟩
      have hArgLt : |2 * Real.pi * u * (τ ℓ' - τ ℓ)| < Real.pi / 2 := by
        by_cases hDS : delaySpread τ = 0
        · have hLe := abs_sub_le_delaySpread τ ℓ ℓ'; rw [hDS] at hLe
          have hZero : τ ℓ' - τ ℓ = 0 := abs_eq_zero.mp (le_antisymm hLe (abs_nonneg _))
          simp [hZero, Real.pi_pos]
        · have hDSPos : 0 < delaySpread τ := lt_of_le_of_ne (delaySpread_nonneg τ) (Ne.symm hDS)
          have hPi : 0 < 2 * Real.pi := by positivity
          calc
            |2 * Real.pi * u * (τ ℓ' - τ ℓ)| = (2 * Real.pi) * |u| * |τ ℓ' - τ ℓ| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hPi.le]
            _ ≤ (2 * Real.pi) * |u| * delaySpread τ :=
              mul_le_mul_of_nonneg_left (abs_sub_le_delaySpread τ ℓ ℓ') (by positivity)
            _ < (2 * Real.pi) * (Bw / 2) * delaySpread τ :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left huAbsLt hPi) hDSPos
            _ = Real.pi * (Bw * delaySpread τ) := by ring
            _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hCond Real.pi_pos.le
            _ = Real.pi / 2 := by ring
      exact (mul_eq_zero.mp hgu).resolve_right
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp hArgLt)).ne'
    have hMZero : (∫ u in (-Bw / 2)..(Bw / 2), M u) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact integral_eq_zero_of_ae hMAeZero
    linarith
  rw [widebandKernelMatrix_apply]
  exact mul_pos (mul_pos (hK ℓ) (hK ℓ')) hIntPos

/-- Wideband Hadamard decomposition (Appendix C): under even symmetry $M(-u) = M(u)$ of the
projected PSD trace $M(u) = \mathrm{Re}\,\mathrm{tr}\{\mathbf{A}(f_0+u)\mathbf{G}(f_0+u)
\mathbf{A}^{\mathsf{H}}(f_0+u)\}$ around $f_0$, the IRS spatial-frequency correlation matrix
entries over $\mathcal{B} = [f_0 - B_w/2, f_0 + B_w/2]$ factor as
$[\mathbf{T}]_{\ell,\ell'} = [\widetilde{\mathbf{T}}]_{\ell,\ell'}
(\gamma_\ell^{\mathrm{NB}}(f_0))^* \gamma_{\ell'}^{\mathrm{NB}}(f_0)$. -/
theorem irsCorrelationMatrix_smallArray_wideband {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 Bw : ℝ) (hBw : 0 < Bw)
    (hG : ∀ f ∈ Set.Icc (f0 - Bw / 2) (f0 + Bw / 2), (G f).PosSemidef)
    (hEven : ∀ u ∈ Set.Icc (-Bw / 2) (Bw / 2),
      (A (f0 + (-u)) * G (f0 + (-u)) * (A (f0 + (-u)))ᴴ).trace.re =
        (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
    (hInt : IntervalIntegrable (fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
      volume (-Bw / 2) (Bw / 2))
    (ℓ ℓ' : Fin L) :
    irsCorrelationMatrix (Set.Icc (f0 - Bw / 2) (f0 + Bw / 2))
        (smallArrayPathMatrix K A τ) G ℓ ℓ' =
      (widebandKernelMatrix K A G τ f0 Bw ℓ ℓ' : ℂ) *
        star (narrowbandConfig τ f0 ℓ) * narrowbandConfig τ f0 ℓ' := by
  let B : Set ℝ := Set.Icc (f0 - Bw / 2) (f0 + Bw / 2)
  let M : ℝ → ℝ := fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re
  have hIoc :
      (∫ f in B, (smallArrayPathMatrix K A τ ℓ f * G f *
        (smallArrayPathMatrix K A τ ℓ' f)ᴴ).trace) =
        ∫ f in (f0 - Bw / 2)..(f0 + Bw / 2),
          (smallArrayPathMatrix K A τ ℓ f * G f *
            (smallArrayPathMatrix K A τ ℓ' f)ᴴ).trace := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  rw [irsCorrelationMatrix_apply, hIoc]
  have hCongr1 :
      (∫ f in (f0 - Bw / 2)..(f0 + Bw / 2),
        (smallArrayPathMatrix K A τ ℓ f * G f *
          (smallArrayPathMatrix K A τ ℓ' f)ᴴ).trace) =
        ∫ f in (f0 - Bw / 2)..(f0 + Bw / 2),
          ((K ℓ * K ℓ' : ℝ) : ℂ) * ((A f * G f * (A f)ᴴ).trace.re : ℂ) *
            Complex.exp (Complex.I * (2 * Real.pi * f * (τ ℓ' - τ ℓ))) := by
    refine intervalIntegral.integral_congr fun f hf ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hf
    rw [trace_smallArrayPathMatrix_mul_conjTranspose]
    have hTr : (A f * G f * (A f)ᴴ).trace = ((A f * G f * (A f)ᴴ).trace.re : ℂ) :=
      Complex.ext rfl
        (trace_im_eq_zero_of_posSemidef (posSemidef_receivedCovariance (A f) (hG f hf)))
    conv_lhs => rw [hTr]
  rw [hCongr1]
  have hShift :
      (∫ f in (f0 - Bw / 2)..(f0 + Bw / 2),
        ((K ℓ * K ℓ' : ℝ) : ℂ) * ((A f * G f * (A f)ᴴ).trace.re : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * f * (τ ℓ' - τ ℓ)))) =
        ∫ u in (-Bw / 2)..(Bw / 2),
          ((K ℓ * K ℓ' : ℝ) : ℂ) * (M u : ℂ) *
            Complex.exp (Complex.I * (2 * Real.pi * (f0 + u) * (τ ℓ' - τ ℓ))) := by
    have hSub := intervalIntegral.integral_comp_add_right
      (f := fun f ↦ ((K ℓ * K ℓ' : ℝ) : ℂ) * ((A f * G f * (A f)ᴴ).trace.re : ℂ) *
        Complex.exp (Complex.I * (2 * Real.pi * f * (τ ℓ' - τ ℓ))))
      (a := -Bw / 2) (b := Bw / 2) f0
    have ha : -Bw / 2 + f0 = f0 - Bw / 2 := by ring
    have hb : Bw / 2 + f0 = f0 + Bw / 2 := by ring
    rw [ha, hb] at hSub
    rw [← hSub]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hAdd : u + f0 = f0 + u := add_comm u f0
    simp only [M, hAdd, Complex.ofReal_add]
  rw [hShift]
  let c0 : ℂ := ((K ℓ * K ℓ' : ℝ) : ℂ) *
    star (narrowbandConfig τ f0 ℓ) * narrowbandConfig τ f0 ℓ'
  have hFactor :
      (∫ u in (-Bw / 2)..(Bw / 2),
        ((K ℓ * K ℓ' : ℝ) : ℂ) * (M u : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * (f0 + u) * (τ ℓ' - τ ℓ)))) =
        c0 * ∫ u in (-Bw / 2)..(Bw / 2),
          (M u : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u * (τ ℓ' - τ ℓ))) := by
    have hPoint : ∀ u : ℝ,
        ((K ℓ * K ℓ' : ℝ) : ℂ) * (M u : ℂ) *
          Complex.exp (Complex.I * (2 * Real.pi * (f0 + u) * (τ ℓ' - τ ℓ))) =
        c0 * ((M u : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u * (τ ℓ' - τ ℓ)))) := by
      intro u
      dsimp only [c0]
      rw [star_narrowbandConfig_apply, narrowbandConfig_apply]
      have hExp :
          Complex.exp (Complex.I * (2 * Real.pi * (f0 + u) * (τ ℓ' - τ ℓ))) =
            Complex.exp (-Complex.I * (2 * Real.pi * f0 * τ ℓ)) *
              Complex.exp (Complex.I * (2 * Real.pi * f0 * τ ℓ')) *
              Complex.exp (Complex.I * (2 * Real.pi * u * (τ ℓ' - τ ℓ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      rw [hExp]; ring
    simp_rw [hPoint]
    exact intervalIntegral.integral_const_mul _ _
  rw [hFactor]
  let rePart : ℝ → ℝ := fun u ↦ M u * Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ))
  let imPart : ℝ → ℝ := fun u ↦ M u * Real.sin (2 * Real.pi * u * (τ ℓ' - τ ℓ))
  have hReInt : IntervalIntegrable rePart volume (-Bw / 2) (Bw / 2) :=
    hInt.mul_continuousOn
      (by fun_prop : Continuous fun u : ℝ ↦
        Real.cos (2 * Real.pi * u * (τ ℓ' - τ ℓ))).continuousOn
  have hImInt : IntervalIntegrable imPart volume (-Bw / 2) (Bw / 2) :=
    hInt.mul_continuousOn
      (by fun_prop : Continuous fun u : ℝ ↦
        Real.sin (2 * Real.pi * u * (τ ℓ' - τ ℓ))).continuousOn
  have hSplit :
      (∫ u in (-Bw / 2)..(Bw / 2),
        (M u : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u * (τ ℓ' - τ ℓ)))) =
        ((∫ u in (-Bw / 2)..(Bw / 2), rePart u : ℝ) : ℂ) +
          ((∫ u in (-Bw / 2)..(Bw / 2), imPart u : ℝ) : ℂ) * Complex.I := by
    have hPoint : ∀ u : ℝ,
        (M u : ℂ) * Complex.exp (Complex.I * (2 * Real.pi * u * (τ ℓ' - τ ℓ))) =
          (rePart u : ℂ) + (imPart u : ℂ) * Complex.I := by
      intro u
      have hArg : Complex.I * (2 * ↑Real.pi * ↑u * (↑(τ ℓ') - ↑(τ ℓ))) =
          ((2 * Real.pi * u * (τ ℓ' - τ ℓ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hArg, Complex.exp_mul_I]
      simp only [rePart, imPart, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin,
        Complex.ofReal_sub]
      ring
    simp_rw [hPoint]
    have hReC : IntervalIntegrable (fun u ↦ (rePart u : ℂ)) volume (-Bw / 2) (Bw / 2) :=
      ⟨hReInt.1.ofReal, hReInt.2.ofReal⟩
    have hImC : IntervalIntegrable (fun u ↦ (imPart u : ℂ)) volume (-Bw / 2) (Bw / 2) :=
      ⟨hImInt.1.ofReal, hImInt.2.ofReal⟩
    rw [intervalIntegral.integral_add hReC (hImC.mul_const Complex.I),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
  have hImZero : (∫ u in (-Bw / 2)..(Bw / 2), imPart u) = 0 := by
    have hNeg := intervalIntegral.integral_comp_neg (f := imPart) (a := -Bw / 2) (b := Bw / 2)
    have ha : -(-Bw / 2) = Bw / 2 := by ring
    have hb : -(Bw / 2) = -Bw / 2 := by ring
    rw [ha, hb] at hNeg
    have hOdd :
        (∫ u in (-Bw / 2)..(Bw / 2), imPart (-u)) =
          -(∫ u in (-Bw / 2)..(Bw / 2), imPart u) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      simp only [imPart, M, hEven u hu]
      have hSin : Real.sin (2 * Real.pi * (-u) * (τ ℓ' - τ ℓ)) =
          -Real.sin (2 * Real.pi * u * (τ ℓ' - τ ℓ)) := by
        have hArg : 2 * Real.pi * (-u) * (τ ℓ' - τ ℓ) = -(2 * Real.pi * u * (τ ℓ' - τ ℓ)) := by ring
        rw [hArg, Real.sin_neg]
      rw [hSin]; ring
    linarith
  rw [hSplit, hImZero, Complex.ofReal_zero, zero_mul, add_zero, widebandKernelMatrix_apply]
  simp only [c0, rePart, M, Complex.ofReal_mul]; ring

/-- Quadratic expansion of multipath-free received power
$P^{\mathrm{rx}}(\boldsymbol{\gamma}) = \mathrm{Re}\{\boldsymbol{\gamma}^{\mathsf{H}}
\mathbf{T}^{\mathsf{T}}\boldsymbol{\gamma}\}$ for the small-array wideband channel model. -/
theorem receivedPowerFromGamma_smallArray_eq_ucqp {M₁ M₂ L : ℕ} (K : Fin L → ℝ)
    (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ) (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ)
    (τ : Fin L → ℝ) (f0 Bw : ℝ) (hBw : 0 < Bw)
    (hG : ∀ f ∈ Set.Icc (f0 - Bw / 2) (f0 + Bw / 2), (G f).PosSemidef)
    (hInt : IntervalIntegrable (fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
      volume (-Bw / 2) (Bw / 2))
    (γ : Fin L → ℂ) :
    let B := Set.Icc (f0 - Bw / 2) (f0 + Bw / 2)
    let H := smallArrayPathMatrix K A τ
    receivedPowerFromGamma B H 0 G γ =
      ucqpObjective (irsCorrelationMatrix B H G)ᵀ 0 0 γ := by
  intro B H
  let M : ℝ → ℝ := fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re
  have hPairInt : ∀ ℓ ℓ' : Fin L,
      IntegrableOn (fun f ↦ (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B := by
    intro ℓ ℓ'
    have hMShift : IntegrableOn (fun f ↦ M (f - f0)) B := by
      have hSub := hInt.comp_sub_right f0
      have ha : -Bw / 2 + f0 = f0 - Bw / 2 := by ring
      have hb : Bw / 2 + f0 = f0 + Bw / 2 := by ring
      rw [ha, hb] at hSub
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hSub
    let φ : ℝ → ℂ := fun f ↦ ((K ℓ * K ℓ' : ℝ) : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * f * (τ ℓ' - τ ℓ)))
    have hProdInt : IntegrableOn (fun f ↦ φ f * (M (f - f0) : ℂ)) B :=
      hMShift.ofReal.continuousOn_mul (by fun_prop : Continuous φ).continuousOn isCompact_Icc
    refine hProdInt.congr_fun (fun f hf ↦ ?_) measurableSet_Icc
    simp only [H, φ, M, trace_smallArrayPathMatrix_mul_conjTranspose, add_sub_cancel]
    have hTr : (A f * G f * (A f)ᴴ).trace = ((A f * G f * (A f)ᴴ).trace.re : ℂ) :=
      Complex.ext rfl
        (trace_im_eq_zero_of_posSemidef (posSemidef_receivedCovariance (A f) (hG f hf)))
    conv_rhs => rw [hTr]
    ring
  rw [receivedPowerFromGamma_def, ucqpObjective_zero_multipath]
  have hExpand : ∀ f : ℝ,
      (receivedCovariance (channelMatrixFromGamma H 0 f γ) (G f)).trace =
        ∑ ℓ : Fin L, ∑ ℓ' : Fin L, γ ℓ * star (γ ℓ') * (H ℓ f * G f * (H ℓ' f)ᴴ).trace := by
    intro f
    simp only [receivedCovariance_def, channelMatrixFromGamma_zero_multipath,
      Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hSumInt :
      IntegrableOn
        (fun f ↦ ∑ ℓ : Fin L, ∑ ℓ' : Fin L,
          γ ℓ * star (γ ℓ') * (H ℓ f * G f * (H ℓ' f)ᴴ).trace) B :=
    integrableOn_finset_sum_aux Finset.univ fun ℓ _ ↦
      integrableOn_finset_sum_aux Finset.univ fun ℓ' _ ↦ (hPairInt ℓ ℓ').const_mul _
  have hIntRe :
      (∫ f in B, (receivedCovariance (channelMatrixFromGamma H 0 f γ) (G f)).trace.re) =
        (∫ f in B, (receivedCovariance (channelMatrixFromGamma H 0 f γ) (G f)).trace).re := by
    rw [← RCLike.re_eq_complex_re, integral_re]
    exact hSumInt.congr_fun (fun f _ ↦ (hExpand f).symm) measurableSet_Icc
  rw [hIntRe]
  congr 1
  simp_rw [hExpand]
  rw [integral_finsetSum Finset.univ fun ℓ _ ↦
    integrableOn_finset_sum_aux Finset.univ fun ℓ' _ ↦ (hPairInt ℓ ℓ').const_mul _]
  have hPush :
      (∑ ℓ : Fin L, ∫ f in B, ∑ ℓ' : Fin L,
        γ ℓ * star (γ ℓ') * (H ℓ f * G f * (H ℓ' f)ᴴ).trace) =
        ∑ ℓ : Fin L, ∑ ℓ' : Fin L,
          γ ℓ * star (γ ℓ') * ∫ f in B, (H ℓ f * G f * (H ℓ' f)ᴴ).trace := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun ℓ' _ ↦ (hPairInt ℓ ℓ').const_mul _]
    exact Finset.sum_congr rfl fun ℓ' _ ↦ integral_const_mul _ _
  rw [hPush]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.transpose_apply,
    irsCorrelationMatrix_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Proposition 4** (`prop:3`, `eq:f_cond`, Appendix C): Under the small-array channel model
$\mathbf{H}_\ell(f) = K_\ell\mathbf{A}(f)e^{-j 2\pi f \tau_\ell}$ ($K_\ell \ge 0$), even symmetry
of the projected PSD trace around $f_0$, and the delay-spread bandwidth condition
$B_w T_{\mathrm{DS}} \le 1/2$, the narrowband configuration
$\boldsymbol{\gamma}^{\mathrm{NB}}(f_0)$ globally maximizes total received power over all
unimodular configurations $\boldsymbol{\gamma}$. -/
theorem proposition_4_wideband_nb_optimal {M₁ M₂ L : ℕ} [NeZero L] (K : Fin L → ℝ)
    (hK : ∀ ℓ : Fin L, 0 ≤ K ℓ) (A : ℝ → Matrix (Fin M₂) (Fin M₁) ℂ)
    (G : ℝ → Matrix (Fin M₁) (Fin M₁) ℂ) (τ : Fin L → ℝ) (f0 Bw : ℝ) (hBw : 0 < Bw)
    (hG : ∀ f ∈ Set.Icc (f0 - Bw / 2) (f0 + Bw / 2), (G f).PosSemidef)
    (hEven : ∀ u ∈ Set.Icc (-Bw / 2) (Bw / 2),
      (A (f0 + (-u)) * G (f0 + (-u)) * (A (f0 + (-u)))ᴴ).trace.re =
        (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
    (hInt : IntervalIntegrable (fun u ↦ (A (f0 + u) * G (f0 + u) * (A (f0 + u))ᴴ).trace.re)
      volume (-Bw / 2) (Bw / 2))
    (hCond : Bw * delaySpread τ ≤ 1 / 2) {γ : Fin L → ℂ} (hγ : IsUnimodular γ) :
    let B := Set.Icc (f0 - Bw / 2) (f0 + Bw / 2)
    let H := smallArrayPathMatrix K A τ
    receivedPowerFromGamma B H 0 G γ ≤
      receivedPowerFromGamma B H 0 G (narrowbandConfig τ f0) := by
  intro B H
  rw [receivedPowerFromGamma_smallArray_eq_ucqp K A G τ f0 Bw hBw hG hInt γ,
    receivedPowerFromGamma_smallArray_eq_ucqp K A G τ f0 Bw hBw hG hInt (narrowbandConfig τ f0),
    ucqpObjective_zero_multipath, ucqpObjective_zero_multipath]
  let TTilde := widebandKernelMatrix K A G τ f0 Bw
  let γ0 := narrowbandConfig τ f0
  have hγ0 : IsUnimodular γ0 := isUnimodular_narrowbandConfig τ f0
  have hTerm : ∀ (η : Fin L → ℂ) (ℓ ℓ' : Fin L),
      (star (η ℓ') * (irsCorrelationMatrix B H G ℓ ℓ' * η ℓ)).re =
        TTilde ℓ ℓ' * ((η ℓ * star (γ0 ℓ)) * star (η ℓ' * star (γ0 ℓ'))).re := by
    intro η ℓ ℓ'
    rw [irsCorrelationMatrix_smallArray_wideband K A G τ f0 Bw hBw hG hEven hInt ℓ ℓ']
    have hAlg :
        star (η ℓ') * (((TTilde ℓ ℓ' : ℂ) * star (γ0 ℓ) * γ0 ℓ') * η ℓ) =
          (TTilde ℓ ℓ' : ℂ) * ((η ℓ * star (γ0 ℓ)) * star (η ℓ' * star (γ0 ℓ'))) := by
      simp only [star_mul', star_star]; ring
    rw [hAlg, Complex.re_ofReal_mul]
  have hExpand : ∀ η : Fin L → ℂ,
      (star η ⬝ᵥ ((irsCorrelationMatrix B H G)ᵀ *ᵥ η)).re =
        ∑ ℓ' : Fin L, ∑ ℓ : Fin L,
          TTilde ℓ ℓ' * ((η ℓ * star (γ0 ℓ)) * star (η ℓ' * star (γ0 ℓ'))).re := by
    intro η
    simp only [dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.transpose_apply,
      Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ hTerm η _ _
  rw [hExpand γ, hExpand γ0]
  refine Finset.sum_le_sum fun ℓ' _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hLeOne : ((γ ℓ * star (γ0 ℓ)) * star (γ ℓ' * star (γ0 ℓ'))).re ≤ 1 := by
    calc
      ((γ ℓ * star (γ0 ℓ)) * star (γ ℓ' * star (γ0 ℓ'))).re
        ≤ ‖(γ ℓ * star (γ0 ℓ)) * star (γ ℓ' * star (γ0 ℓ'))‖ := Complex.re_le_norm _
      _ = ‖γ ℓ‖ * ‖γ0 ℓ‖ * (‖γ ℓ'‖ * ‖γ0 ℓ'‖) := by simp only [norm_mul, norm_star]
      _ = 1 := by rw [hγ ℓ, hγ0 ℓ, hγ ℓ', hγ0 ℓ']; ring
  have hAtZero : ((γ0 ℓ * star (γ0 ℓ)) * star (γ0 ℓ' * star (γ0 ℓ'))).re = 1 := by
    rw [hγ0.mul_star_self ℓ, hγ0.mul_star_self ℓ', star_one, mul_one, Complex.one_re]
  rw [hAtZero, mul_one]
  exact (mul_le_mul_of_nonneg_left hLeOne
    (widebandKernelMatrix_nonneg K hK A G τ f0 Bw hBw hG hCond ℓ ℓ')).trans_eq (mul_one _)

/-- Exact delay spread $T_{\mathrm{DS}} = (L - 1)|\tau_0|$ of a 2D far-field linear IRS with
affine element delays $\tau_\ell = C + \ell \tau_0$ ($\ell \in \{0, \dots, L-1\}$, $L \ge 1$). -/
theorem delaySpread_linearArray {L : ℕ} [NeZero L] (C tau0 : ℝ) :
    delaySpread (fun ℓ : Fin L ↦ C + (ℓ.val : ℝ) * tau0) = ((L - 1 : ℕ) : ℝ) * |tau0| := by
  let τ : Fin L → ℝ := fun ℓ ↦ C + (ℓ.val : ℝ) * tau0
  have hPos : 1 ≤ L := NeZero.pos L
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    have hDiff : τ p.1 - τ p.2 = ((p.1.val : ℝ) - (p.2.val : ℝ)) * tau0 := by simp only [τ]; ring
    rw [hDiff, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg tau0)
    have h1 : (p.1.val : ℝ) ≤ ((L - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_sub_one_of_lt p.1.isLt)
    have h2 : (p.2.val : ℝ) ≤ ((L - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_sub_one_of_lt p.2.isLt)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · let pMax : Fin L × Fin L := (⟨L - 1, Nat.sub_lt hPos zero_lt_one⟩, ⟨0, hPos⟩)
    have hVal : |τ pMax.1 - τ pMax.2| = ((L - 1 : ℕ) : ℝ) * |tau0| := by
      simp only [τ, pMax, Nat.cast_zero, zero_mul, add_zero, add_sub_cancel_left]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hVal.symm.trans_le (abs_sub_le_delaySpread τ pMax.2 pMax.1)

/-- 2D far-field linear-array bandwidth condition (`eq:f_cond_1`): for
$\tau_\ell = C + \ell \frac{\Delta (\sin\phi_{\mathrm{BS}} - \sin\phi_{\mathrm{UE}})}{c}$
with $c > 0$ and $\Delta > 0$, the delay-spread condition $B_w T_{\mathrm{DS}} \le 1/2$ is
equivalent to $2 (L - 1) B_w \Delta |\sin\phi_{\mathrm{BS}} - \sin\phi_{\mathrm{UE}}| \le c$. -/
theorem bandwidth_delaySpread_cond_linearArray {L : ℕ} [NeZero L]
    (C Δ c φBS φUE Bw : ℝ) (hc : 0 < c) (hΔ : 0 < Δ) :
    let tau0 := Δ * (Real.sin φBS - Real.sin φUE) / c
    Bw * delaySpread (fun ℓ : Fin L ↦ C + (ℓ.val : ℝ) * tau0) ≤ 1 / 2 ↔
      Bw * (2 * ((L - 1 : ℕ) : ℝ) * Δ * |Real.sin φBS - Real.sin φUE|) ≤ c := by
  intro tau0
  rw [delaySpread_linearArray]
  have hAbs : |tau0| = Δ * |Real.sin φBS - Real.sin φUE| / c := by
    simp only [tau0, abs_div, abs_mul, abs_of_pos hΔ, abs_of_pos hc]
  have hAlg :
      Bw * (((L - 1 : ℕ) : ℝ) * (Δ * |Real.sin φBS - Real.sin φUE| / c)) =
        (Bw * (2 * ((L - 1 : ℕ) : ℝ) * Δ * |Real.sin φBS - Real.sin φUE|)) / (2 * c) := by
    field_simp
  rw [hAbs, hAlg, div_le_div_iff₀ (by positivity) zero_lt_two]
  constructor <;> intro h <;> linarith

/-- Half-wavelength linear-array normalized bandwidth condition (`eq:f_cond_2`): when
$\Delta = c / (2 f_0)$ ($c > 0, f_0 > 0$) and $2 (L - 1) (B_w / f_0) \le 1$, the far-field
delay-spread condition $B_w T_{\mathrm{DS}} \le 1/2$ holds uniformly over all BS and UE angles
$\phi_{\mathrm{BS}}, \phi_{\mathrm{UE}} \in \mathbb{R}$. -/
theorem normalized_bandwidth_cond_halfWavelength {L : ℕ} [NeZero L]
    (C c f0 φBS φUE Bw : ℝ) (hc : 0 < c) (hf0 : 0 < f0) (hBw : 0 ≤ Bw)
    (hNorm : (Bw / f0) * (2 * ((L - 1 : ℕ) : ℝ)) ≤ 1) :
    let Δ := c / (2 * f0)
    let tau0 := Δ * (Real.sin φBS - Real.sin φUE) / c
    Bw * delaySpread (fun ℓ : Fin L ↦ C + (ℓ.val : ℝ) * tau0) ≤ 1 / 2 := by
  intro Δ tau0
  have hΔ : 0 < Δ := by positivity
  have hEq := bandwidth_delaySpread_cond_linearArray (L := L) C Δ c φBS φUE Bw hc hΔ
  dsimp only at hEq
  rw [hEq]
  have hSinBound : |Real.sin φBS - Real.sin φUE| ≤ 2 := by
    have h1 := abs_sub (Real.sin φBS) (Real.sin φUE)
    have h2 := Real.abs_sin_le_one φBS
    have h3 := Real.abs_sin_le_one φUE
    linarith
  calc
    Bw * (2 * ((L - 1 : ℕ) : ℝ) * Δ * |Real.sin φBS - Real.sin φUE|)
      = (Bw * (2 * ((L - 1 : ℕ) : ℝ) * Δ)) * |Real.sin φBS - Real.sin φUE| := by ring
    _ ≤ (Bw * (2 * ((L - 1 : ℕ) : ℝ) * Δ)) * 2 :=
      mul_le_mul_of_nonneg_left hSinBound (by positivity)
    _ = c * ((Bw / f0) * (2 * ((L - 1 : ℕ) : ℝ))) := by simp only [Δ]; field_simp
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left hNorm hc.le
    _ = c := mul_one c

end Papers.arxiv_2401_05164
