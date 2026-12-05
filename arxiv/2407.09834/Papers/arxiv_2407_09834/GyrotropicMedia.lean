module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09834.IsotropicLossy
public import Papers.arxiv_2407_09834.MaxwellProblems
public import Papers.arxiv_2407_09834.ScalarAndNormalFields

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Gyrotropic, Magnetized Ferrite, and Cold-Plasma Electromagnetic Media

This module formalizes Section 5.3 of Ciarlet and Modave (arXiv:2407.09834) on gyrotropic
time-harmonic electromagnetic media, proved in Lean with standard axioms: general normal
gyrotropic tensors with explicit unitary diagonalization, real Hermitian positive-definiteness
criteria, magnetized ferrite permeability tensors and their ellipticity characterization, and
multi-species collisional cold-plasma permittivity tensors with directional coercivity and Hadamard
well-posedness for the Dirichlet and Neumann Maxwell formulations.

## Main declarations

* General gyrotropic tensors: `gyroTensor`, `gyroUnitary`, `gyroUnitary_mem_unitaryGroup`,
  `gyroTensor_unitary_diagonal`, `gyroTensor_isStarNormal`, and `gyroTensor_hermitian_pos_iff`.
* Magnetized ferrite media: `ferriteTensor`, `ferriteTensor_hermitian_pos_iff`, and
  `ferriteTensor_elliptic_iff`.
* Collisional cold-plasma media: `coldPlasmaEpsTensor`, `coldPlasmaEpsTensor_eigenvalues_im_pos`,
  `coldPlasma_dirichlet_neumann_coercive`, and `coldPlasma_unitBall_witness`.

## Source correspondence

Corresponds to Section 5.3 (`5_applications.tex` lines 353–405):
* General gyrotropic matrices, eigenvalues, and Hermitian positive-definiteness criteria
  (`5_applications.tex` lines 353–375): `gyroTensor`, `gyroUnitary`,
  `gyroUnitary_mem_unitaryGroup`, `gyroTensor_unitary_diagonal`, `gyroTensor_isStarNormal`, and
  `gyroTensor_hermitian_pos_iff`.
* Magnetized ferrite permeability tensor and ellipticity (`5_applications.tex` lines 377–388):
  `ferriteTensor`, `ferriteTensor_hermitian_pos_iff`, and `ferriteTensor_elliptic_iff`.
* Multi-species collisional cold plasma and Dirichlet/Neumann well-posedness (`5_applications.tex`
  lines 390–405): `coldPlasmaEpsTensor`, `coldPlasmaEpsTensor_eigenvalues_im_pos`,
  `coldPlasma_dirichlet_neumann_coercive`, and `coldPlasma_unitBall_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology
open scoped ComplexOrder

section GyrotropicMedia

private lemma restrict_ne_zero_of_open_nonempty {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) : volume.restrict Ω ≠ 0 := by
  rw [ne_eq, Measure.restrict_eq_zero]; exact (hopen.measure_pos volume hne).ne'

/-- Constant gyrotropic $3 \times 3$ complex matrix
$s_0 \begin{bmatrix} s_1 & i s_2 & 0 \\ -i s_2 & s_1 & 0 \\ 0 & 0 & s_3 \end{bmatrix}$. -/
def gyroTensor (s₀ s₁ s₂ s₃ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  s₀ • Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => s₁
    | 0, 1 => Complex.I * s₂
    | 1, 0 => -Complex.I * s₂
    | 1, 1 => s₁
    | 2, 2 => s₃
    | _, _ => 0

lemma gyroTensor_def (s₀ s₁ s₂ s₃ : ℂ) :
    gyroTensor s₀ s₁ s₂ s₃ =
      s₀ • Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => s₁
        | 0, 1 => Complex.I * s₂
        | 1, 0 => -Complex.I * s₂
        | 1, 1 => s₁
        | 2, 2 => s₃
        | _, _ => 0 := rfl

@[simp, grind =] lemma gyroTensor_apply (s₀ s₁ s₂ s₃ : ℂ) (i j : Fin 3) :
    gyroTensor s₀ s₁ s₂ s₃ i j =
      s₀ * (match i, j with
        | 0, 0 => s₁
        | 0, 1 => Complex.I * s₂
        | 1, 0 => -Complex.I * s₂
        | 1, 1 => s₁
        | 2, 2 => s₃
        | _, _ => 0) := rfl

/-- Constant $3 \times 3$ unitary matrix diagonalizing every gyrotropic tensor. -/
def gyroUnitary : Matrix (Fin 3) (Fin 3) ℂ :=
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => c
    | 0, 1 => c
    | 1, 0 => -Complex.I * c
    | 1, 1 => Complex.I * c
    | 2, 2 => 1
    | _, _ => 0

lemma gyroUnitary_def :
    gyroUnitary =
      let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
      Matrix.of fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => c
        | 0, 1 => c
        | 1, 0 => -Complex.I * c
        | 1, 1 => Complex.I * c
        | 2, 2 => 1
        | _, _ => 0 := rfl

@[simp, grind =] lemma gyroUnitary_apply (i j : Fin 3) :
    gyroUnitary i j =
      match i, j with
      | 0, 0 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | 0, 1 => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | 1, 0 => -Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | 1, 1 => Complex.I * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      | 2, 2 => 1
      | _, _ => 0 := rfl

private lemma fin3_iff {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma gyro_unitary_core (c : ℂ) (hsc : starRingEnd ℂ c = c) (hc2 : c ^ 2 = 1 / 2)
    (s₀ s₁ s₂ s₃ : ℂ) :
    let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => c | 0, 1 => c | 0, 2 => 0
      | 1, 0 => -Complex.I * c | 1, 1 => Complex.I * c | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1)
    let G : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => s₀ * s₁ | 0, 1 => s₀ * (Complex.I * s₂) | 0, 2 => 0
      | 1, 0 => s₀ * (-Complex.I * s₂) | 1, 1 => s₀ * s₁ | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => s₀ * s₃)
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => s₀ * (s₁ + s₂) | 1, 1 => s₀ * (s₁ - s₂) | 2, 2 => s₀ * s₃ | _, _ => 0)
    let I3 : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0)
    star U * U = I3 ∧ star U * G * U = D := by
  intro U G D I3
  let Us : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => c | 0, 1 => Complex.I * c | 0, 2 => 0
    | 1, 0 => c | 1, 1 => -Complex.I * c | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1)
  have hUs : star U = Us := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Us, hsc]
  rw [hUs]
  constructor
  · ext i j
    simp only [Us, U, I3, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    revert i j; simp only [fin3_iff]; repeat' constructor
    all_goals
      first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; ring1)
      | (ring_nf; rw [Complex.I_sq]; ring_nf; rw [hc2]; ring1)
  · ext i j
    simp only [Us, U, G, D, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]
    revert i j; simp only [fin3_iff]; repeat' constructor
    all_goals
      first
      | ring1
      | (ring_nf; rw [Complex.I_sq]; ring1)
      | (ring_nf; rw [Complex.I_sq]; ring_nf; rw [hc2]; ring1)

private lemma gyroUnitary_eq_match :
    let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    gyroUnitary = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => c | 0, 1 => c | 0, 2 => 0
      | 1, 0 => -Complex.I * c | 1, 1 => Complex.I * c | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gyroUnitary_apply]

/-- The constant gyrotropic change-of-basis matrix `gyroUnitary` belongs to the unitary group
$\mathrm{U}(3)$. -/
theorem gyroUnitary_mem_unitaryGroup : gyroUnitary ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  refine (Matrix.mem_unitaryGroup_iff').mpr ?_
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsc : starRingEnd ℂ c = c := by
    dsimp only [c]; rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1 | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [gyroUnitary_eq_match, h1]
  exact (gyro_unitary_core c hsc hc2 1 1 0 1).1

/-- Unitary diagonalization of `gyroTensor s₀ s₁ s₂ s₃` by `gyroUnitary`, exhibiting the
eigenvalues $s_0 (s_1 + s_2)$, $s_0 (s_1 - s_2)$, and $s_0 s_3$. -/
theorem gyroTensor_unitary_diagonal (s₀ s₁ s₂ s₃ : ℂ) :
    star gyroUnitary * gyroTensor s₀ s₁ s₂ s₃ * gyroUnitary =
      Matrix.diagonal ![s₀ * (s₁ + s₂), s₀ * (s₁ - s₂), s₀ * s₃] := by
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hc2 : c ^ 2 = 1 / 2 := by
    dsimp only [c]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsc : starRingEnd ℂ c = c := by
    dsimp only [c]; rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have hG : gyroTensor s₀ s₁ s₂ s₃ = Matrix.of (fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => s₀ * s₁ | 0, 1 => s₀ * (Complex.I * s₂) | 0, 2 => 0
      | 1, 0 => s₀ * (-Complex.I * s₂) | 1, 1 => s₀ * s₁ | 1, 2 => 0
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => s₀ * s₃) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gyroTensor_apply]
  have hD : Matrix.diagonal ![s₀ * (s₁ + s₂), s₀ * (s₁ - s₂), s₀ * s₃] =
      Matrix.of (fun i j : Fin 3 ↦ match i, j with
        | 0, 0 => s₀ * (s₁ + s₂) | 1, 1 => s₀ * (s₁ - s₂) | 2, 2 => s₀ * s₃ | _, _ => 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [gyroUnitary_eq_match, hG, hD]
  exact (gyro_unitary_core c hsc hc2 s₀ s₁ s₂ s₃).2

/-- Every complex gyrotropic matrix `gyroTensor s₀ s₁ s₂ s₃` is normal (`IsStarNormal`). -/
theorem gyroTensor_isStarNormal (s₀ s₁ s₂ s₃ : ℂ) :
    IsStarNormal (gyroTensor s₀ s₁ s₂ s₃) := by
  have hU1 : gyroUnitary * star gyroUnitary = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp gyroUnitary_mem_unitaryGroup
  have hU2 : star gyroUnitary * gyroUnitary = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp gyroUnitary_mem_unitaryGroup
  let D := Matrix.diagonal ![s₀ * (s₁ + s₂), s₀ * (s₁ - s₂), s₀ * s₃]
  have hA : gyroTensor s₀ s₁ s₂ s₃ = gyroUnitary * D * star gyroUnitary := by
    calc gyroTensor s₀ s₁ s₂ s₃
      _ = (gyroUnitary * star gyroUnitary) * gyroTensor s₀ s₁ s₂ s₃ *
            (gyroUnitary * star gyroUnitary) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = gyroUnitary * (star gyroUnitary * gyroTensor s₀ s₁ s₂ s₃ * gyroUnitary) *
            star gyroUnitary := by simp only [Matrix.mul_assoc]
      _ = gyroUnitary * D * star gyroUnitary := by rw [gyroTensor_unitary_diagonal]
  have hstarA : star (gyroTensor s₀ s₁ s₂ s₃) = gyroUnitary * star D * star gyroUnitary := by
    rw [hA]; simp only [star_mul, star_star, Matrix.mul_assoc]
  have hD_comm : D * star D = star D * D := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, mul_comm]
  refine ⟨?_⟩
  change star (gyroTensor s₀ s₁ s₂ s₃) * gyroTensor s₀ s₁ s₂ s₃ =
    gyroTensor s₀ s₁ s₂ s₃ * star (gyroTensor s₀ s₁ s₂ s₃)
  calc star (gyroTensor s₀ s₁ s₂ s₃) * gyroTensor s₀ s₁ s₂ s₃
    _ = (gyroUnitary * star D * star gyroUnitary) * (gyroUnitary * D * star gyroUnitary) := by
        rw [hstarA, hA]
    _ = gyroUnitary * (star D * (star gyroUnitary * gyroUnitary) * D) * star gyroUnitary := by
        simp only [Matrix.mul_assoc]
    _ = gyroUnitary * (star D * D) * star gyroUnitary := by rw [hU2, Matrix.mul_one]
    _ = gyroUnitary * (D * star D) * star gyroUnitary := by rw [← hD_comm]
    _ = gyroUnitary * (D * (star gyroUnitary * gyroUnitary) * star D) * star gyroUnitary := by
        rw [hU2, Matrix.mul_one]
    _ = (gyroUnitary * D * star gyroUnitary) * (gyroUnitary * star D * star gyroUnitary) := by
        simp only [Matrix.mul_assoc]
    _ = gyroTensor s₀ s₁ s₂ s₃ * star (gyroTensor s₀ s₁ s₂ s₃) := by rw [← hA, ← hstarA]

private lemma gyroTensor_isHermitian_of_real (s₀ s₁ s₂ s₃ : ℝ) :
    (gyroTensor (s₀ : ℂ) (s₁ : ℂ) (s₂ : ℂ) (s₃ : ℂ)).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, gyroTensor_apply]

private lemma gyro_quad_form (s₀ s₁ s₂ s₃ : ℂ) (θ : ℝ) (z : Vec3C) :
    let w : Vec3C := toVecC (star gyroUnitary *ᵥ z.ofLp)
    ‖w‖ = ‖z‖ ∧
      Complex.re (Complex.exp (Complex.I * θ) *
        ⟪z, toVecC (gyroTensor s₀ s₁ s₂ s₃ *ᵥ z.ofLp)⟫_ℂ) =
      ∑ i : Fin 3, ‖w i‖ ^ 2 *
        Complex.re (Complex.exp (Complex.I * θ) *
          ![s₀ * (s₁ + s₂), s₀ * (s₁ - s₂), s₀ * s₃] i) :=
  re_exp_mul_inner_mulVec_of_unitary_diagonal gyroUnitary_mem_unitaryGroup
    (gyroTensor_unitary_diagonal s₀ s₁ s₂ s₃) θ z

private lemma norm_toVecC_gyroUnitary_mulVec (v : Vec3C) :
    ‖toVecC (gyroUnitary *ᵥ v.ofLp)‖ = ‖v‖ := by
  let z : Vec3C := toVecC (gyroUnitary *ᵥ v.ofLp)
  have h1 : star gyroUnitary * 1 * gyroUnitary = Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
    rw [Matrix.mul_one, (Matrix.mem_unitaryGroup_iff').mp gyroUnitary_mem_unitaryGroup]
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hnorm := (re_exp_mul_inner_mulVec_of_unitary_diagonal gyroUnitary_mem_unitaryGroup h1 0 z).1
  have hinv : toVecC (star gyroUnitary *ᵥ z.ofLp) = v := by
    apply WithLp.ofLp_injective
    rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec,
      (Matrix.mem_unitaryGroup_iff').mp gyroUnitary_mem_unitaryGroup, Matrix.one_mulVec]
  rw [hinv] at hnorm
  exact hnorm.symm

/-- For real parameters with $s_0 > 0$, `gyroTensor s₀ s₁ s₂ s₃` is Hermitian, and both strict
positivity of its quadratic form and matrix positive definiteness (`Matrix.PosDef`) hold if and
only if $|s_2| < s_1$ and $s_3 > 0$. -/
theorem gyroTensor_hermitian_pos_iff {s₀ s₁ s₂ s₃ : ℝ} (hs₀ : 0 < s₀) :
    let M := gyroTensor (s₀ : ℂ) (s₁ : ℂ) (s₂ : ℂ) (s₃ : ℂ)
    M.IsHermitian ∧
      ((∀ z : Vec3C, z ≠ 0 → 0 < Complex.re ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ) ↔
        (|s₂| < s₁ ∧ 0 < s₃)) ∧
      (M.PosDef ↔ (|s₂| < s₁ ∧ 0 < s₃)) := by
  intro M
  have hherm : M.IsHermitian := gyroTensor_isHermitian_of_real s₀ s₁ s₂ s₃
  have hpos_iff : (∀ z : Vec3C, z ≠ 0 → 0 < Complex.re ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ) ↔
      (|s₂| < s₁ ∧ 0 < s₃) := by
    constructor
    · intro hz
      have hvec : ∀ j : Fin 3, 0 < Complex.re
          (![(s₀ : ℂ) * ((s₁ : ℂ) + (s₂ : ℂ)), (s₀ : ℂ) * ((s₁ : ℂ) - (s₂ : ℂ)),
            (s₀ : ℂ) * (s₃ : ℂ)] j) := fun j ↦ by
        let z : Vec3C := toVecC (gyroUnitary *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp)
        have hzn : ‖z‖ = 1 := by rw [norm_toVecC_gyroUnitary_mulVec]; simp
        have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hq := (gyro_quad_form (s₀ : ℂ) (s₁ : ℂ) (s₂ : ℂ) (s₃ : ℂ) 0 z).2
        have hw : toVecC (star gyroUnitary *ᵥ z.ofLp) = EuclideanSpace.single j 1 := by
          apply WithLp.ofLp_injective
          rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec,
            (Matrix.mem_unitaryGroup_iff').mp gyroUnitary_mem_unitaryGroup, Matrix.one_mulVec]
        rw [hw] at hq
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)] at hq
        simp only [PiLp.single_apply, ↓reduceIte, norm_one, one_pow, one_mul, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero] at hq
        have h0 := hz z hzne
        exact hq ▸ h0
      have h0 : 0 < s₀ * (s₁ + s₂) := by simpa using hvec 0
      have h1 : 0 < s₀ * (s₁ - s₂) := by simpa using hvec 1
      have h2 : 0 < s₀ * s₃ := by simpa using hvec 2
      have hs1p : 0 < s₁ + s₂ := (mul_pos_iff_of_pos_left hs₀).mp h0
      have hs1m : 0 < s₁ - s₂ := (mul_pos_iff_of_pos_left hs₀).mp h1
      exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, (mul_pos_iff_of_pos_left hs₀).mp h2⟩
    · rintro ⟨habs, hs3⟩ z hz_ne
      obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
      have he0 : 0 < s₀ * (s₁ + s₂) := mul_pos hs₀ (by linarith)
      have he1 : 0 < s₀ * (s₁ - s₂) := mul_pos hs₀ (by linarith)
      have he2 : 0 < s₀ * s₃ := mul_pos hs₀ hs3
      obtain ⟨hw_norm, hq⟩ := gyro_quad_form (s₀ : ℂ) (s₁ : ℂ) (s₂ : ℂ) (s₃ : ℂ) 0 z
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hq
      set w := toVecC (star gyroUnitary *ᵥ z.ofLp)
      have hw_sum : 0 < ∑ i : Fin 3, ‖w i‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq w, hw_norm]
        exact sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
      let c_min := min (s₀ * (s₁ + s₂)) (min (s₀ * (s₁ - s₂)) (s₀ * s₃))
      have hc_pos : 0 < c_min := lt_min he0 (lt_min he1 he2)
      have hterm : ∀ i : Fin 3, c_min * ‖w i‖ ^ 2 ≤ ‖w i‖ ^ 2 *
          Complex.re (![(s₀ : ℂ) * ((s₁ : ℂ) + (s₂ : ℂ)),
            (s₀ : ℂ) * ((s₁ : ℂ) - (s₂ : ℂ)), (s₀ : ℂ) * (s₃ : ℂ)] i) := fun i ↦ by
        rw [mul_comm c_min]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        fin_cases i
        · exact (min_le_left _ _).trans_eq (by simp)
        · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by simp)
        · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by simp)
      have hsum_le : c_min * ∑ i : Fin 3, ‖w i‖ ^ 2 ≤ Complex.re ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ := by
        rw [hq, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hterm i
      exact (mul_pos hc_pos hw_sum).trans_le hsum_le
  refine ⟨hherm, hpos_iff, ?_⟩
  constructor
  · intro hpd
    refine hpos_iff.mp fun z hz_ne ↦ ?_
    have hz_of : z.ofLp ≠ 0 := fun h0 ↦ hz_ne (WithLp.ofLp_injective (p := 2) h0)
    have hst := hpd.dotProduct_mulVec_pos hz_of
    have heq : ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ = star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    rw [heq]; exact hst.1
  · intro hcond
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
    have hre : 0 < Complex.re (star v ⬝ᵥ (M *ᵥ v)) := by
      let z : Vec3C := toVecC v
      have hzne : z ≠ 0 := fun h0 ↦ hv (congrArg (WithLp.ofLp (p := 2)) h0)
      have heq : ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ = star v ⬝ᵥ (M *ᵥ v) := by
        rw [PiLp.inner_apply]; simp [z, dotProduct, mul_comm]
      rw [← heq]; exact hpos_iff.mpr hcond z hzne
    have him : (star v ⬝ᵥ (M *ᵥ v)).im = 0 := by
      have hst : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (M *ᵥ v) := by
        calc star (star v ⬝ᵥ (M *ᵥ v))
          _ = star (M *ᵥ v) ⬝ᵥ v := (Matrix.star_dotProduct (M *ᵥ v) v).symm
          _ = (star v ᵥ* Mᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
          _ = (star v ᵥ* M) ⬝ᵥ v := by rw [hherm.eq]
          _ = star v ⬝ᵥ (M *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
      exact Complex.conj_eq_iff_im.mp (by simpa using hst)
    exact Complex.lt_def.mpr ⟨hre, him.symm⟩

/-- Magnetized ferrite permeability tensor $\boldsymbol{\mu}(\omega)$ in a rectangular frame. -/
def ferriteTensor (μ₀ ω ω₀ ω_M : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d : ℝ := ω ^ 2 - ω₀ ^ 2
  let μ₁ : ℝ := 1 - (ω₀ * ω_M) / d
  let μ₂ : ℝ := (ω * ω_M) / d
  gyroTensor (μ₀ : ℂ) (μ₁ : ℂ) (μ₂ : ℂ) 1

lemma ferriteTensor_def (μ₀ ω ω₀ ω_M : ℝ) :
    ferriteTensor μ₀ ω ω₀ ω_M =
      let d : ℝ := ω ^ 2 - ω₀ ^ 2
      let μ₁ : ℝ := 1 - (ω₀ * ω_M) / d
      let μ₂ : ℝ := (ω * ω_M) / d
      gyroTensor (μ₀ : ℂ) (μ₁ : ℂ) (μ₂ : ℂ) 1 := rfl

private lemma ferrite_eigenvalues_algebra {ω ω₀ : ℝ} (ω_M : ℝ) (hω : ω ^ 2 ≠ ω₀ ^ 2) :
    let d : ℝ := ω ^ 2 - ω₀ ^ 2
    let μ₁ : ℝ := 1 - (ω₀ * ω_M) / d
    let μ₂ : ℝ := (ω * ω_M) / d
    μ₁ + μ₂ = 1 + ω_M / (ω₀ + ω) ∧ μ₁ - μ₂ = 1 + ω_M / (ω₀ - ω) := by
  intro d μ₁ μ₂
  have hd : d ≠ 0 := sub_ne_zero.mpr hω
  have hp : ω₀ + ω ≠ 0 := fun h0 ↦ hω (by linear_combination (ω - ω₀) * h0)
  have hm : ω₀ - ω ≠ 0 := fun h0 ↦ hω (by linear_combination -(ω + ω₀) * h0)
  dsimp [μ₁, μ₂, d]
  constructor <;> field_simp [hd, hp, hm] <;> ring

/-- Away from resonance ($\omega^2 \neq \omega_0^2$) and for $\mu_0 > 0$, the magnetized
ferrite permeability tensor `ferriteTensor μ₀ ω ω₀ ω_M` is Hermitian, and strict positivity of its
quadratic form as well as positive definiteness hold if and only if
$1 + \omega_M / (\omega_0 \pm \omega) > 0$. -/
theorem ferriteTensor_hermitian_pos_iff {μ₀ ω ω₀ ω_M : ℝ} (hμ₀ : 0 < μ₀)
    (hω : ω ^ 2 ≠ ω₀ ^ 2) :
    let M := ferriteTensor μ₀ ω ω₀ ω_M
    M.IsHermitian ∧
      ((∀ z : Vec3C, z ≠ 0 → 0 < Complex.re ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ) ↔
        (0 < 1 + ω_M / (ω₀ + ω) ∧ 0 < 1 + ω_M / (ω₀ - ω))) ∧
      (M.PosDef ↔ (0 < 1 + ω_M / (ω₀ + ω) ∧ 0 < 1 + ω_M / (ω₀ - ω))) := by
  intro M
  obtain ⟨hsum, hdiff⟩ := ferrite_eigenvalues_algebra ω_M hω
  obtain ⟨hherm, hquad_iff, hpd_iff⟩ := gyroTensor_hermitian_pos_iff (s₁ := 1 - (ω₀ * ω_M) /
    (ω ^ 2 - ω₀ ^ 2)) (s₂ := (ω * ω_M) / (ω ^ 2 - ω₀ ^ 2)) (s₃ := 1) hμ₀
  have hcond_iff : (|((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2))| < 1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) ∧
      (0 : ℝ) < 1) ↔ (0 < 1 + ω_M / (ω₀ + ω) ∧ 0 < 1 + ω_M / (ω₀ - ω)) := by
    rw [abs_lt]
    constructor
    · rintro ⟨⟨h1, h2⟩, _⟩
      exact ⟨by linarith [hsum], by linarith [hdiff]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith [hdiff], by linarith [hsum]⟩, zero_lt_one⟩
  exact ⟨hherm, hquad_iff.trans hcond_iff, hpd_iff.trans hcond_iff⟩

/-- On a nonempty open domain $\Omega \subset \mathbb{R}^3$, away from resonance
($\omega^2 \neq \omega_0^2$) and with $\mu_0 > 0$, the constant magnetized ferrite tensor field
is elliptic (`IsEllipticTensor`) if and only if $1 + \omega_M / (\omega_0 \pm \omega) > 0$. -/
theorem ferriteTensor_elliptic_iff {Ω : Set Euclid3} (hopen : IsOpen Ω) (hne : Ω.Nonempty)
    {μ₀ ω ω₀ ω_M : ℝ} (hμ₀ : 0 < μ₀) (hω : ω ^ 2 ≠ ω₀ ^ 2) :
    IsEllipticTensor Ω (fun _ ↦ ferriteTensor μ₀ ω ω₀ ω_M) ↔
      (0 < 1 + ω_M / (ω₀ + ω) ∧ 0 < 1 + ω_M / (ω₀ - ω)) := by
  let M := ferriteTensor μ₀ ω ω₀ ω_M
  obtain ⟨hsum, hdiff⟩ := ferrite_eigenvalues_algebra ω_M hω
  constructor
  · rintro ⟨_, θ, c, hc_pos, hae⟩
    have hmeas : volume.restrict Ω Ω ≠ 0 := by
      rw [Measure.restrict_apply hopen.measurableSet, Set.inter_self]
      exact (hopen.measure_pos volume hne).ne'
    have hex : ∃ x ∈ Ω, ∀ z : Vec3C, c * ‖z‖ ^ 2 ≤
        Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (M *ᵥ z.ofLp)⟫_ℂ) := by
      by_contra hno; push Not at hno
      exact hmeas (measure_mono_null (fun x hx ↦ by simpa using hno x hx) (ae_iff.mp hae))
    obtain ⟨x, _, hxz⟩ := hex
    have hvec : ∀ j : Fin 3, c ≤ Complex.re (Complex.exp (Complex.I * θ) *
        ![(μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) +
            (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)),
          (μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) -
            (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)),
          (μ₀ : ℂ) * 1] j) := fun j ↦ by
      let z : Vec3C := toVecC (gyroUnitary *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp)
      have hzn : ‖z‖ = 1 := by rw [norm_toVecC_gyroUnitary_mulVec]; simp
      have hq := (gyro_quad_form (μ₀ : ℂ) (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ))
        (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) 1 θ z).2
      have hw : toVecC (star gyroUnitary *ᵥ z.ofLp) = EuclideanSpace.single j 1 := by
        apply WithLp.ofLp_injective
        rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec,
          (Matrix.mem_unitaryGroup_iff').mp gyroUnitary_mem_unitaryGroup, Matrix.one_mulVec]
      rw [hw] at hq
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)] at hq
      simp only [PiLp.single_apply, ↓reduceIte, norm_one, one_pow, one_mul] at hq
      have h0 : c * ‖z‖ ^ 2 ≤ Complex.re (Complex.exp (Complex.I * θ) *
          ⟪z, toVecC (gyroTensor (μ₀ : ℂ) (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ))
            (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) 1 *ᵥ z.ofLp)⟫_ℂ) := hxz z
      rw [hzn, one_pow, mul_one, hq] at h0
      exact h0
    have hre_mul : ∀ r : ℝ, Complex.re (Complex.exp (Complex.I * θ) * (r : ℂ)) =
        Real.cos θ * r := fun r ↦ by
      rw [mul_comm (Complex.exp _) _, Complex.re_ofReal_mul, mul_comm Complex.I (θ : ℂ),
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have h2 : c ≤ Real.cos θ * μ₀ := by simpa [hre_mul] using hvec 2
    have hcos_pos : 0 < Real.cos θ := by nlinarith
    have h0 : c ≤ Real.cos θ * (μ₀ * (1 + ω_M / (ω₀ + ω))) := by
      have hv := hvec 0
      simp only [Matrix.cons_val_zero, ← Complex.ofReal_add, ← Complex.ofReal_mul, hre_mul] at hv
      rwa [hsum] at hv
    have h1 : c ≤ Real.cos θ * (μ₀ * (1 + ω_M / (ω₀ - ω))) := by
      have hv := hvec 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, hre_mul] at hv
      rwa [hdiff] at hv
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hp, hm⟩
    let c := μ₀ * min 1 (min (1 + ω_M / (ω₀ + ω)) (1 + ω_M / (ω₀ - ω)))
    have hc_pos : 0 < c := mul_pos hμ₀ (lt_min zero_lt_one (lt_min hp hm))
    refine ⟨memTensorLInfOn_const _ _, 0, c, hc_pos, ae_of_all _ fun x z ↦ ?_⟩
    obtain ⟨hw_norm, hq⟩ := gyro_quad_form (μ₀ : ℂ)
      (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ))
      (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) 1 0 z
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hq
    let w := toVecC (star gyroUnitary *ᵥ z.ofLp)
    change c * ‖z‖ ^ 2 ≤ Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
      ⟪z, toVecC (gyroTensor (μ₀ : ℂ) (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ))
        (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) 1 *ᵥ z.ofLp)⟫_ℂ)
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hq]
    calc c * ‖z‖ ^ 2
      _ = ∑ i : Fin 3, ‖w i‖ ^ 2 * c := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq w, hw_norm, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          fin_cases i
          · have he0 : Complex.re (![(μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) +
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)),
                (μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) -
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)), (μ₀ : ℂ) * 1] 0) =
                μ₀ * (1 + ω_M / (ω₀ + ω)) := by
              simp only [Matrix.cons_val_zero, ← Complex.ofReal_add, ← Complex.ofReal_mul, hsum,
                Complex.ofReal_re]
            change c ≤ Complex.re (![(μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) +
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)),
                (μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) -
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)), (μ₀ : ℂ) * 1] 0)
            rw [he0]
            exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hμ₀.le
          · have he1 : Complex.re (![(μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) +
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)),
                (μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) -
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)), (μ₀ : ℂ) * 1] 1) =
                μ₀ * (1 + ω_M / (ω₀ - ω)) := by
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← Complex.ofReal_sub,
                ← Complex.ofReal_mul, hdiff, Complex.ofReal_re]
            change c ≤ Complex.re (![(μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) +
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)),
                (μ₀ : ℂ) * (((1 - (ω₀ * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ) -
                (((ω * ω_M) / (ω ^ 2 - ω₀ ^ 2) : ℝ) : ℂ)), (μ₀ : ℂ) * 1] 1)
            rw [he1]
            exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hμ₀.le
          · change c ≤ Complex.re ((μ₀ : ℂ) * 1)
            simp only [mul_one, Complex.ofReal_re]
            rw [← mul_one μ₀]
            exact mul_le_mul_of_nonneg_left (min_le_left _ _) hμ₀.le) (sq_nonneg _)

/-- Dielectric permittivity tensor $\boldsymbol{\varepsilon}$ of a multi-species collisional
cold plasma with static magnetic field. -/
def coldPlasmaEpsTensor {ι : Type*} [Fintype ι] (ε₀ ω ν : ℝ) (ωp ωc : ι → ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  let α : ℂ := (ω : ℂ) + Complex.I * (ν : ℂ)
  let ε₁ : ℂ := 1 + ∑ s : ι, (α / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
  let ε₂ : ℂ := ∑ s : ι, ((ωc s : ℂ) / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
  let ε₃ : ℂ := 1 - ∑ s : ι, ((ωp s : ℂ) ^ 2) / ((ω : ℂ) * α)
  gyroTensor (ε₀ : ℂ) ε₁ ε₂ ε₃

lemma coldPlasmaEpsTensor_def {ι : Type*} [Fintype ι] (ε₀ ω ν : ℝ) (ωp ωc : ι → ℝ) :
    coldPlasmaEpsTensor ε₀ ω ν ωp ωc =
      let α : ℂ := (ω : ℂ) + Complex.I * (ν : ℂ)
      let ε₁ : ℂ := 1 + ∑ s : ι, (α / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
      let ε₂ : ℂ :=
        ∑ s : ι, ((ωc s : ℂ) / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
      let ε₃ : ℂ := 1 - ∑ s : ι, ((ωp s : ℂ) ^ 2) / ((ω : ℂ) * α)
      gyroTensor (ε₀ : ℂ) ε₁ ε₂ ε₃ := rfl

private lemma neg_inv_add_I_im {Δ ν : ℝ} (hν : 0 < ν) :
    (-(((Δ : ℂ) + Complex.I * (ν : ℂ))⁻¹)).im = ν / (Δ ^ 2 + ν ^ 2) := by
  have hden : (0 : ℝ) < Δ ^ 2 + ν ^ 2 := by positivity
  have hne : (Δ : ℂ) + Complex.I * (ν : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this; linarith
  have hinv : -(((Δ : ℂ) + Complex.I * (ν : ℂ))⁻¹) =
      (((-Δ / (Δ ^ 2 + ν ^ 2) : ℝ) : ℂ) + Complex.I * ((ν / (Δ ^ 2 + ν ^ 2) : ℝ) : ℂ)) := by
    rw [inv_eq_one_div, ← neg_div, div_eq_iff hne]
    apply Complex.ext <;>
      · simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, zero_add]
        field_simp [hden.ne']; ring
  rw [hinv]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Unitary diagonalization of `coldPlasmaEpsTensor` and positivity of the imaginary parts of all
three eigenvalues whenever $\varepsilon_0, \omega, \nu > 0$ and at least one species has nonzero
plasma frequency ($\omega_{p,s} \neq 0$). -/
theorem coldPlasmaEpsTensor_eigenvalues_im_pos {ι : Type*} [Fintype ι] {ε₀ ω ν : ℝ}
    (hε₀ : 0 < ε₀) (hω : 0 < ω) (hν : 0 < ν) {ωp ωc : ι → ℝ} (hωp : ∃ s : ι, ωp s ≠ 0) :
    let α : ℂ := (ω : ℂ) + Complex.I * (ν : ℂ)
    let ε₁ : ℂ := 1 + ∑ s : ι, (α / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
    let ε₂ : ℂ :=
      ∑ s : ι, ((ωc s : ℂ) / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
    let ε₃ : ℂ := 1 - ∑ s : ι, ((ωp s : ℂ) ^ 2) / ((ω : ℂ) * α)
    let eig : Fin 3 → ℂ := ![(ε₀ : ℂ) * (ε₁ + ε₂), (ε₀ : ℂ) * (ε₁ - ε₂), (ε₀ : ℂ) * ε₃]
    star gyroUnitary * coldPlasmaEpsTensor ε₀ ω ν ωp ωc * gyroUnitary = Matrix.diagonal eig ∧
      ∀ j : Fin 3, 0 < (eig j).im := by
  intro α ε₁ ε₂ ε₃ eig
  refine ⟨gyroTensor_unitary_diagonal (ε₀ : ℂ) ε₁ ε₂ ε₃, fun j ↦ ?_⟩
  have hne_m : ∀ s : ι, α - (ωc s : ℂ) ≠ 0 := fun s h0 ↦ by
    have := congrArg Complex.im h0; simp [α] at this; linarith
  have hne_p : ∀ s : ι, α + (ωc s : ℂ) ≠ 0 := fun s h0 ↦ by
    have := congrArg Complex.im h0; simp [α] at this; linarith
  have hne_sq : ∀ s : ι, (ωc s : ℂ) ^ 2 - α ^ 2 ≠ 0 := fun s h0 ↦ by
    have hfac : (ωc s : ℂ) ^ 2 - α ^ 2 = -((α - (ωc s : ℂ)) * (α + (ωc s : ℂ))) := by ring
    rw [hfac, neg_eq_zero, mul_eq_zero] at h0
    rcases h0 with h | h
    · exact hne_m s h
    · exact hne_p s h
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have him_sum_pos : ∀ c : ι → ℝ,
      0 < (∑ s : ι, ((ωp s : ℂ) ^ 2 / (ω : ℂ)) * (-((((ω - c s : ℝ) : ℂ) +
        Complex.I * (ν : ℂ))⁻¹))).im := by
    intro c
    rw [Complex.im_sum]
    have hterm_nn : ∀ s : ι, 0 ≤ (((ωp s : ℂ) ^ 2 / (ω : ℂ)) *
        (-((((ω - c s : ℝ) : ℂ) + Complex.I * (ν : ℂ))⁻¹))).im := fun s ↦ by
      have hreal : (ωp s : ℂ) ^ 2 / (ω : ℂ) = (((ωp s ^ 2 / ω : ℝ) : ℂ)) := by push_cast; rfl
      rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        neg_inv_add_I_im hν]
      positivity
    obtain ⟨s₀, hs₀⟩ := hωp
    have hterm_pos : 0 < (((ωp s₀ : ℂ) ^ 2 / (ω : ℂ)) *
        (-((((ω - c s₀ : ℝ) : ℂ) + Complex.I * (ν : ℂ))⁻¹))).im := by
      have hreal : (ωp s₀ : ℂ) ^ 2 / (ω : ℂ) = (((ωp s₀ ^ 2 / ω : ℝ) : ℂ)) := by push_cast; rfl
      rw [hreal, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        neg_inv_add_I_im hν]
      exact mul_pos (div_pos (sq_pos_iff.mpr hs₀) hω) (by positivity)
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun s _ ↦ hterm_nn s) (Finset.mem_univ s₀))
  have him_eq : ∀ z : ℂ, 0 < z.im → 0 < ((ε₀ : ℂ) * z).im := fun z hz ↦ by
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_pos hε₀ hz
  fin_cases j
  · refine him_eq _ ?_
    have heq : ε₁ + ε₂ = 1 + ∑ s : ι, ((ωp s : ℂ) ^ 2 / (ω : ℂ)) *
        (-((((ω - ωc s : ℝ) : ℂ) + Complex.I * (ν : ℂ))⁻¹)) := by
      dsimp only [ε₁, ε₂]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : α + (ωc s : ℂ) ≠ 0 := hne_p s
      have h2 : α - (ωc s : ℂ) ≠ 0 := hne_m s
      have h3 : (ωc s : ℂ) ^ 2 - α ^ 2 ≠ 0 := hne_sq s
      have h4 : (((ω - ωc s : ℝ) : ℂ) + Complex.I * (ν : ℂ)) = α - (ωc s : ℂ) := by
        dsimp [α]; push_cast; ring
      rw [h4]
      field_simp [hω_ne, h1, h2, h3]; ring
    rw [heq, Complex.add_im, Complex.one_im, zero_add]
    exact him_sum_pos ωc
  · refine him_eq _ ?_
    have heq : ε₁ - ε₂ = 1 + ∑ s : ι, ((ωp s : ℂ) ^ 2 / (ω : ℂ)) *
        (-((((ω - (-ωc s) : ℝ) : ℂ) + Complex.I * (ν : ℂ))⁻¹)) := by
      dsimp only [ε₁, ε₂]
      rw [add_sub_assoc, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h1 : α + (ωc s : ℂ) ≠ 0 := hne_p s
      have h2 : α - (ωc s : ℂ) ≠ 0 := hne_m s
      have h3 : (ωc s : ℂ) ^ 2 - α ^ 2 ≠ 0 := hne_sq s
      have h4 : (((ω - (-ωc s) : ℝ) : ℂ) + Complex.I * (ν : ℂ)) = α + (ωc s : ℂ) := by
        dsimp [α]; push_cast; ring
      rw [h4]
      field_simp [hω_ne, h1, h2, h3]; ring
    rw [heq, Complex.add_im, Complex.one_im, zero_add]
    exact him_sum_pos (fun s ↦ -ωc s)
  · refine him_eq _ ?_
    have heq : ε₃ = 1 + ∑ s : ι, ((ωp s : ℂ) ^ 2 / (ω : ℂ)) *
        (-((((ω - 0 : ℝ) : ℂ) + Complex.I * (ν : ℂ))⁻¹)) := by
      dsimp only [ε₃]; rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h4 : (((ω - 0 : ℝ) : ℂ) + Complex.I * (ν : ℂ)) = α := by dsimp [α]; push_cast; ring
      rw [h4]
      have hα : α ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp [α] at this; linarith
      field_simp [hω_ne, hα]
    rw [heq, Complex.add_im, Complex.one_im, zero_add]
    exact him_sum_pos (fun _ ↦ 0)

/-- On any bounded nonempty open domain $\Omega \subset \mathbb{R}^3$, the multi-species
collisional cold-plasma permittivity tensor ($\varepsilon_0, \omega, \nu > 0$ with some
$\omega_{p,s} \neq 0$) and isotropic permeability $\mu_0 I_3$ ($\mu_0 > 0$) are simultaneously
elliptic, yielding directional coercivity and Hadamard well-posedness for both the Dirichlet and
Neumann Maxwell variational problems. -/
theorem coldPlasma_dirichlet_neumann_coercive {Ω : Set Euclid3} (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) {ι : Type*} [Fintype ι]
    {ε₀ μ₀ ω ν : ℝ} (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hω : 0 < ω) (hν : 0 < ν)
    {ωp ωc : ι → ℝ} (hωp : ∃ s : ι, ωp s ≠ 0) :
    let ε := fun _ : Euclid3 ↦ coldPlasmaEpsTensor ε₀ ω ν ωp ωc
    let μ := isoTensor (d := 3) (fun _ : Euclid3 ↦ (μ₀ : ℂ))
    let hεT : MemTensorLInf Ω ε := memTensorLInfOn_const _ _
    let hμinvT : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹) :=
      memTensorLInfOn_const (volume.restrict Ω) ((μ₀ : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹
    ∃ θ : ℝ, ∃ C_dir > 0,
      θ ∈ thetaSet Ω ε ∩ thetaSet Ω (fun x ↦ -(μ x)⁻¹) ∧
      IsEllipticTensor Ω ε ∧ IsEllipticTensor Ω μ ∧
      IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹) ∧
      IsSesqCoerciveDir θ C_dir (dirichletForm hbdd ω ε μ hεT hμinvT) ∧
      IsSesqCoerciveDir θ C_dir (neumannForm Ω ω ε μ hεT hμinvT) ∧
      IsHadamardWellPosed (dirichletForm hbdd ω ε μ hεT hμinvT) ∧
      IsHadamardWellPosed (neumannForm Ω ω ε μ hεT hμinvT) := by
  intro ε μ hεT hμinvT
  have hvol := restrict_ne_zero_of_open_nonempty hopen hne
  let α : ℂ := (ω : ℂ) + Complex.I * (ν : ℂ)
  let ε₁ : ℂ := 1 + ∑ s : ι, (α / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
  let ε₂ : ℂ := ∑ s : ι, ((ωc s : ℂ) / (ω : ℂ)) * (((ωp s : ℂ) ^ 2) / ((ωc s : ℂ) ^ 2 - α ^ 2))
  let ε₃ : ℂ := 1 - ∑ s : ι, ((ωp s : ℂ) ^ 2) / ((ω : ℂ) * α)
  let eig : Fin 3 → ℂ := ![(ε₀ : ℂ) * (ε₁ + ε₂), (ε₀ : ℂ) * (ε₁ - ε₂), (ε₀ : ℂ) * ε₃]
  obtain ⟨hdiag_cp, him_pos⟩ := coldPlasmaEpsTensor_eigenvalues_im_pos hε₀ hω hν hωp
  let b_min : ℝ := min (eig 0).im (min (eig 1).im (eig 2).im)
  let a_max : ℝ := max |(eig 0).re| (max |(eig 1).re| |(eig 2).re|) + 1
  have hb_pos : 0 < b_min := lt_min (him_pos 0) (lt_min (him_pos 1) (him_pos 2))
  have ha_pos : 0 < a_max := by
    have : 0 ≤ max |(eig 0).re| (max |(eig 1).re| |(eig 2).re|) :=
      le_max_of_le_left (abs_nonneg _)
    linarith
  let δ : ℝ := Real.arctan (b_min / (2 * a_max))
  have hδ_pos : 0 < δ := Real.arctan_pos.mpr (div_pos hb_pos (by positivity))
  have hδ_lt : δ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hcosδ_pos : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ_lt⟩
  have hsinδ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (hδ_lt.trans (by linarith [Real.pi_pos]))
  have htan : Real.sin δ / Real.cos δ = b_min / (2 * a_max) := by
    rw [← Real.tan_eq_sin_div_cos]; exact Real.tan_arctan _
  let θ : ℝ := -Real.pi / 2 - δ
  have hcosθ : Real.cos θ = -Real.sin δ := by
    rw [show θ = -(δ + Real.pi / 2) by dsimp [θ]; ring, Real.cos_neg,
      Real.cos_add_pi_div_two]
  have hsinθ : Real.sin θ = -Real.cos δ := by
    rw [show θ = -(δ + Real.pi / 2) by dsimp [θ]; ring, Real.sin_neg,
      Real.sin_add_pi_div_two]
  let c_ε : ℝ := (1 / 2) * b_min * Real.cos δ
  have hcε_pos : 0 < c_ε := by positivity
  have hε_dir : IsEllipticityDirectionWith Ω ε θ c_ε := by
    refine ⟨hcε_pos, ae_of_all _ fun x z ↦ ?_⟩
    obtain ⟨hw_norm, hq⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal
      gyroUnitary_mem_unitaryGroup hdiag_cp θ z
    let w := toVecC (star gyroUnitary *ᵥ z.ofLp)
    have hre_eig : ∀ i : Fin 3, c_ε ≤ Complex.re (Complex.exp (Complex.I * θ) * eig i) := by
      intro i
      have hre_eq : Complex.re (Complex.exp (Complex.I * θ) * eig i) =
          Real.cos θ * (eig i).re - Real.sin θ * (eig i).im := by
        rw [← Complex.re_add_im (eig i), mul_comm _ Complex.I, mul_comm Complex.I (θ : ℂ),
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hre_le : |(eig i).re| ≤ a_max := by
        have hle1 : |(eig i).re| ≤ max |(eig 0).re| (max |(eig 1).re| |(eig 2).re|) := by
          fin_cases i
          · exact le_max_left _ _
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have him_ge : b_min ≤ (eig i).im := by
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      have hsin_mul : a_max * Real.sin δ = (1 / 2) * b_min * Real.cos δ := by
        have := congrArg (fun t ↦ a_max * Real.cos δ * t) htan
        field_simp [hcosδ_pos.ne', ha_pos.ne'] at this ⊢; linarith
      have h1 : -a_max * Real.sin δ ≤ -Real.sin δ * (eig i).re := by
        rw [neg_mul, neg_mul, neg_le_neg_iff, mul_comm a_max]
        exact mul_le_mul_of_nonneg_left (abs_le.mp hre_le).2 hsinδ_pos.le
      have h2 : Real.cos δ * b_min ≤ Real.cos δ * (eig i).im :=
        mul_le_mul_of_nonneg_left him_ge hcosδ_pos.le
      rw [hre_eq, hcosθ, hsinθ]
      dsimp only [c_ε]
      linarith
    rw [hq]
    calc c_ε * ‖z‖ ^ 2
      _ = ∑ i : Fin 3, ‖w i‖ ^ 2 * c_ε := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq w, hw_norm, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hre_eig i) (sq_nonneg _)
  have hε_ell : IsEllipticTensor Ω ε := ⟨hεT, θ, c_ε, hε_dir⟩
  have hμT : MemTensorLInf Ω μ := memTensorLInfOn_const _ _
  have hμ_scalar : MemScalarLInf Ω (fun _ : Euclid3 ↦ (μ₀ : ℂ)) :=
    (memTensorLInfOn_isoTensor_iff (d := 3) (by norm_num) _).mp hμT
  have hμ_ell : IsEllipticTensor Ω μ :=
    (isEllipticTensorOn_isoTensor_iff (d := 3) (by norm_num) _).mpr
      ⟨hμ_scalar, 0, μ₀, hμ₀, ae_of_all _ fun _ ↦ by simp⟩
  have hμ_dir : IsEllipticityDirectionWith Ω μ (Real.pi - θ) (μ₀ * Real.sin δ) := by
    refine (isEllipticityDirectionWithOn_isoTensor_iff (d := 3) (by norm_num) _ _ _).mpr
      ⟨mul_pos hμ₀ hsinδ_pos, ae_of_all _ fun _ ↦ ?_⟩
    have hre : Complex.re (Complex.exp (Complex.I * ((Real.pi - θ : ℝ) : ℂ)) * (μ₀ : ℂ)) =
        μ₀ * Real.sin δ := by
      rw [mul_comm _ (μ₀ : ℂ), mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_pi_sub, hcosθ]
      ring
    exact le_of_eq hre.symm
  have hθ_ε : θ ∈ thetaSet Ω ε := ⟨⟨by dsimp [θ]; linarith [Real.pi_pos, hδ_lt, hδ_pos],
    by dsimp [θ]; linarith [Real.pi_pos, hδ_lt, hδ_pos]⟩, c_ε, hε_dir⟩
  have hθ_μ : θ ∈ thetaSet Ω (fun x ↦ -(μ x)⁻¹) := by
    have heq : thetaSet Ω (fun x ↦ -(μ x)⁻¹) =
        Set.Ico (-Real.pi) (-Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi :=
      thetaSetOn_neg_inv_isoTensor_pos hvol (d := 3) (by norm_num) hμ_scalar
        ⟨μ₀, hμ₀, ae_of_all _ fun _ ↦ le_rfl⟩
    rw [heq]; exact Or.inl ⟨by dsimp [θ]; linarith [Real.pi_pos, hδ_lt, hδ_pos],
      by dsimp [θ]; linarith [Real.pi_pos, hδ_lt, hδ_pos]⟩
  have hsim : IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹) :=
    ⟨hε_ell, isEllipticTensorOn_neg_inv hvol (by norm_num) hμ_ell, θ, hθ_ε, hθ_μ⟩
  have hcd := isSesqCoerciveDir_dirichletForm_of_ellipticityDirectionWith hopen hne hbdd ω
    hω.ne' hεT hμT hμinvT hε_dir hμ_dir
  have hcn := isSesqCoerciveDir_neumannForm_of_ellipticityDirectionWith hopen hne ω
    hω.ne' hεT hμT hμinvT hε_dir hμ_dir
  exact ⟨θ, _, hcd.1, ⟨hθ_ε, hθ_μ⟩, hε_ell, hμ_ell, hsim, hcd, hcn,
    hadamardWellPosed_of_isSesqCoerciveDir hcd,
    hadamardWellPosed_of_isSesqCoerciveDir hcn⟩

/-- Active two-species cold-plasma witness on $B(0, 1)$ (ions with $\omega_{c,0} > 0$ and electrons
with $\omega_{c,1} < 0$), confirming simultaneous ellipticity and Hadamard well-posedness. -/
theorem coldPlasma_unitBall_witness :
    let Ω : Set Euclid3 := Metric.ball 0 1
    let hbdd : Bornology.IsBounded Ω := isBounded_ball
    let ωp : Fin 2 → ℝ := ![1, 2]
    let ωc : Fin 2 → ℝ := ![1, -3]
    let ε := fun _ : Euclid3 ↦ coldPlasmaEpsTensor 1 2 1 ωp ωc
    let μ := isoTensor (d := 3) (fun _ : Euclid3 ↦ (1 : ℂ))
    let hεT : MemTensorLInf Ω ε := memTensorLInfOn_const _ _
    let hμinvT : MemTensorLInf Ω (fun x ↦ (μ x)⁻¹) :=
      memTensorLInfOn_const (volume.restrict Ω) ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))⁻¹
    ωc 1 < 0 ∧ ¬ (ε 0).IsHermitian ∧
      IsSimultaneouslyElliptic Ω ε (fun x ↦ -(μ x)⁻¹) ∧
      IsHadamardWellPosed (dirichletForm hbdd 2 ε μ hεT hμinvT) ∧
      IsHadamardWellPosed (neumannForm Ω 2 ε μ hεT hμinvT) := by
  intro Ω hbdd ωp ωc ε μ hεT hμinvT
  obtain ⟨_, _, _, _, _, _, hsim, _, _, hd_wp, hn_wp⟩ :=
    coldPlasma_dirichlet_neumann_coercive isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩ hbdd
      zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one
      (ωp := ωp) (ωc := ωc) ⟨0, by simp [ωp]⟩
  have hnot_herm : ¬ (ε 0).IsHermitian := by
    intro hh
    have hD_herm : (star gyroUnitary * ε 0 * gyroUnitary).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
        ← Matrix.star_eq_conjTranspose, star_star, show star (ε 0) = ε 0 from hh.eq]
      simp only [Matrix.mul_assoc]
    obtain ⟨hdiag_eq, him_pos⟩ := coldPlasmaEpsTensor_eigenvalues_im_pos
      (ε₀ := 1) (ω := 2) (ν := 1) (ωp := ωp) (ωc := ωc)
      zero_lt_one (by norm_num) zero_lt_one ⟨0, by simp [ωp]⟩
    rw [show ε 0 = coldPlasmaEpsTensor 1 2 1 ωp ωc from rfl, hdiag_eq] at hD_herm
    have him2 := congrArg (fun z : ℂ ↦ z.im) (Matrix.isHermitian_diagonal_iff.mp hD_herm 2)
    simp only [Complex.star_def, Complex.conj_im] at him2
    linarith [him_pos 2]
  exact ⟨by norm_num [ωc], hnot_herm, hsim, hd_wp, hn_wp⟩

end GyrotropicMedia

end Papers.arxiv_2407_09834

end
