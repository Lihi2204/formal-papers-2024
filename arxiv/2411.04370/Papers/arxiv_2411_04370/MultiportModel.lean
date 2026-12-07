module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Bruno Clerckx, "Non-Reciprocal
   Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in Full-Duplex
   Systems", arXiv:2411.04370 (v2), https://arxiv.org/abs/2411.04370v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Multiport Network Model and General RIS-Aided Full-Duplex Channel (`arXiv:2411.04370v2`)

This module formalizes Sections I–III.A of Hongyu Li and Bruno Clerckx,
*Non-Reciprocal Beyond Diagonal RIS: Multiport Network Models and Performance Benefits in
Full-Duplex Systems* (`arXiv:2411.04370v2`):

1. **Impedance–scattering relation (`scatteringOfImpedance`)**:
   $\mathbf{S} = (\mathbf{Z} + Z_0 \mathbf{I}_N)^{-1}(\mathbf{Z} - Z_0 \mathbf{I}_N)$,
   the port voltage/current/wave derivation (`scattering_mulVec_of_impedance`,
   `ris_scattering_of_impedance`), reciprocity preservation (`isSymm_scatteringOfImpedance`),
   diagonal RIS characterization (`isDiag_scatteringOfImpedance`), and the repaired lossless
   unitarity equivalence `Zᴴ = -Z` (`scatteringOfImpedance_mem_unitaryGroup_iff`).
2. **RIS classification (`Principle 1`, `Principle 2`, `Remark 1`)**:
   diagonal RIS as a strict special case of reciprocal BD-RIS, and non-reciprocal BD-RIS as a
   strictly broader unitary class for `N_I ≥ 2`.
3. **General multiport full-duplex channel (`generalChannel`, `generalChannel_mulVec_eq`)**:
   3-block (`T ⊕ (I ⊕ R)`) multiport network assembly and elimination of internal waves yielding
   $\mathbf{H} = (\mathbf{\Gamma}_R + \mathbf{I})\mathbf{T}_{RT}
   (\mathbf{I} + \mathbf{\Gamma}_T\mathbf{T}_{TT} + \mathbf{T}_{TT})^{-1}$.

## Source correspondence

- `FINAL_VERSION.tex` Eq. (1): `scatteringOfImpedance`.
- `FINAL_VERSION.tex` Eqs. (2)–(6): `scattering_mulVec_of_impedance`,
  `ris_scattering_of_impedance`.
- `FINAL_VERSION.tex` Sec. II.B, Principles 1–2, Remark 1: `isDiag_scatteringOfImpedance`,
  `isSymm_scatteringOfImpedance`, `scatteringOfImpedance_mem_unitaryGroup_iff`,
  `exists_symm_unitary_not_isDiag`, `exists_unitary_not_isSymm`.
- `FINAL_VERSION.tex` Sec. III.A, Eqs. (7)–(10b):
  `blockMatrix3`, `gammaBlock`, `transferMatrix`, `transferTT`, `transferRT`, `generalChannel`,
  `generalChannel_mulVec_eq`.

## Formalization Notes

- In `FINAL_VERSION.tex` line 190, losslessness of a general (possibly non-reciprocal) RIS
  impedance matrix $\mathbf{Z}_I$ is described as $\Re\{\mathbf{Z}_I\} = \mathbf{0}$. For
  non-reciprocal networks, $\mathbf{\Theta} \in U(N_I)$ is equivalent to skew-Hermiticity
  $\mathbf{Z}_I^\mathsf{H} = -\mathbf{Z}_I$ (which reduces to $\Re\{\mathbf{Z}_I\} = \mathbf{0}$
  under reciprocity $\mathbf{Z}_I = \mathbf{Z}_I^\mathsf{T}$); formalized in
  `scatteringOfImpedance_mem_unitaryGroup_iff` and
  `scatteringOfImpedance_mem_unitaryGroup_of_isSymm_iff` (counterexamples in `Errata.lean`).
-/

public section

namespace Papers.arxiv_2411_04370

/-! ### 1. Impedance-to-Scattering Transformation and Lossless / Reciprocity Laws -/

section ScatteringImpedance

open Matrix
open scoped InnerProductSpace

/-- The $N$-port scattering matrix $\mathbf{S} = (\mathbf{Z} + Z_0 \mathbf{I}_N)^{-1}
(\mathbf{Z} - Z_0 \mathbf{I}_N)$ corresponding to impedance matrix `Z` and reference impedance
`Z₀`. -/
noncomputable def scatteringOfImpedance {n : Type*} [Fintype n] [DecidableEq n]
    (Z₀ : ℝ) (Z : Matrix n n ℂ) : Matrix n n ℂ :=
  (Z + (Z₀ : ℂ) • 1)⁻¹ * (Z - (Z₀ : ℂ) • 1)

/-- Definitional unfolding lemma for `scatteringOfImpedance`. -/
theorem scatteringOfImpedance_def {n : Type*} [Fintype n] [DecidableEq n]
    (Z₀ : ℝ) (Z : Matrix n n ℂ) :
    scatteringOfImpedance Z₀ Z = (Z + (Z₀ : ℂ) • 1)⁻¹ * (Z - (Z₀ : ℂ) • 1) := by
  rfl

private lemma commute_add_smul_one_sub_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (Z : Matrix n n ℂ) :
    Commute (Z + c • (1 : Matrix n n ℂ)) (Z - c • (1 : Matrix n n ℂ)) := by
  rw [Commute, SemiconjBy, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  abel

/-- Alternate commuting order for `scatteringOfImpedance` when `Z + Z₀ • 1` is invertible. -/
theorem scatteringOfImpedance_eq_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} {Z : Matrix n n ℂ} (hdet : IsUnit (Z + (Z₀ : ℂ) • 1).det) :
    scatteringOfImpedance Z₀ Z = (Z - (Z₀ : ℂ) • 1) * (Z + (Z₀ : ℂ) • 1)⁻¹ := by
  rw [scatteringOfImpedance_def]
  calc
    (Z + (Z₀ : ℂ) • 1)⁻¹ * (Z - (Z₀ : ℂ) • 1)
      = (Z + (Z₀ : ℂ) • 1)⁻¹ * ((Z - (Z₀ : ℂ) • 1) * ((Z + (Z₀ : ℂ) • 1) *
          (Z + (Z₀ : ℂ) • 1)⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (Z + (Z₀ : ℂ) • 1)⁻¹ * (((Z - (Z₀ : ℂ) • 1) * (Z + (Z₀ : ℂ) • 1)) *
          (Z + (Z₀ : ℂ) • 1)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = (Z + (Z₀ : ℂ) • 1)⁻¹ * ((Z + (Z₀ : ℂ) • 1) * (Z - (Z₀ : ℂ) • 1)) *
          (Z + (Z₀ : ℂ) • 1)⁻¹ := by
          rw [← (commute_add_smul_one_sub_smul_one (Z₀ : ℂ) Z).eq]
          simp only [Matrix.mul_assoc]
    _ = (Z - (Z₀ : ℂ) • 1) * (Z + (Z₀ : ℂ) • 1)⁻¹ := by
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]

/-- Derivation of `b = S *ᵥ a` from the multiport port equations `v = Z *ᵥ i`,
`v = a + b`, and `i = Z₀⁻¹ • (a - b)`. -/
theorem scattering_mulVec_of_impedance {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z : Matrix n n ℂ} (hdet : IsUnit (Z + (Z₀ : ℂ) • 1).det)
    {v i a b : n → ℂ} (hv : v = Z *ᵥ i) (hvab : v = a + b)
    (hiab : i = ((Z₀ : ℂ)⁻¹) • (a - b)) :
    b = scatteringOfImpedance Z₀ Z *ᵥ a := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀
  have hlin : (Z + (Z₀ : ℂ) • 1) *ᵥ b = (Z - (Z₀ : ℂ) • 1) *ᵥ a := by
    have hmul := congrArg ((Z₀ : ℂ) • ·)
      (by rw [← hvab, hv, hiab] : a + b = Z *ᵥ (((Z₀ : ℂ)⁻¹) • (a - b)))
    rw [Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hZ₀c, one_smul, smul_add] at hmul
    rw [Matrix.mulVec_sub] at hmul
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext k
    have hk := congrFun hmul k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linear_combination hk
  have hres := congrArg ((Z + (Z₀ : ℂ) • 1)⁻¹ *ᵥ ·) hlin
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, ← scatteringOfImpedance_def] at hres
  exact hres

/-- Derivation of the RIS reflection law `a_I = Θ *ᵥ b_I` with
`Θ = scatteringOfImpedance Z₀ Z_I` from `v_I = -(Z_I *ᵥ i_I)`, `v_I = a_I + b_I`, and
`i_I = Z₀⁻¹ • (a_I - b_I)`. -/
theorem ris_scattering_of_impedance {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : Z₀ ≠ 0) {Z_I : Matrix n n ℂ} (hdet : IsUnit (Z_I + (Z₀ : ℂ) • 1).det)
    {v_I i_I a_I b_I : n → ℂ} (hv : v_I = -(Z_I *ᵥ i_I)) (hvab : v_I = a_I + b_I)
    (hiab : i_I = ((Z₀ : ℂ)⁻¹) • (a_I - b_I)) :
    a_I = scatteringOfImpedance Z₀ Z_I *ᵥ b_I := by
  refine scattering_mulVec_of_impedance hZ₀ hdet (v := v_I) (i := -i_I)
    (a := b_I) (b := a_I) ?_ ?_ ?_
  · rw [hv, Matrix.mulVec_neg]
  · rw [hvab, add_comm]
  · rw [hiab, ← smul_neg, neg_sub]

/-- Principle 2 (Reciprocity): a symmetric impedance matrix `Zᵀ = Z` produces a symmetric
scattering matrix `Sᵀ = S`. -/
theorem isSymm_scatteringOfImpedance {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} {Z : Matrix n n ℂ} (hdet : IsUnit (Z + (Z₀ : ℂ) • 1).det) (hZ : Z.IsSymm) :
    (scatteringOfImpedance Z₀ Z).IsSymm := by
  rw [Matrix.IsSymm, scatteringOfImpedance_def, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, hZ.eq, Matrix.transpose_nonsing_inv,
    Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hZ.eq,
    ← scatteringOfImpedance_def, scatteringOfImpedance_eq_mul_inv hdet]

/-- Principle 1 (Diagonal RIS): a diagonal impedance matrix produces a diagonal scattering
matrix. -/
theorem isDiag_scatteringOfImpedance {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} {Z : Matrix n n ℂ} (hZ : Z.IsDiag) :
    (scatteringOfImpedance Z₀ Z).IsDiag := by
  rw [scatteringOfImpedance_def]
  have hadd : (Z + (Z₀ : ℂ) • 1).IsDiag := hZ.add (isDiag_one.smul (Z₀ : ℂ))
  have hsub : (Z - (Z₀ : ℂ) • 1).IsDiag := by
    simpa only [sub_eq_add_neg, ← neg_smul] using hZ.add (isDiag_one.smul (-(Z₀ : ℂ)))
  by_cases hdet : IsUnit (Z + (Z₀ : ℂ) • 1).det
  · have hinv : (Z + (Z₀ : ℂ) • 1)⁻¹ =
        Matrix.diagonal (fun k ↦ ((Z + (Z₀ : ℂ) • 1) k k)⁻¹) := by
      have hne : ∀ k, (Z + (Z₀ : ℂ) • 1) k k ≠ 0 := by
        intro k
        have hkk := congrFun (congrFun (Matrix.mul_nonsing_inv _ hdet) k) k
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at hkk
        have hsum : (∑ j : n, (Z + (Z₀ : ℂ) • 1) k j *
            (Z + (Z₀ : ℂ) • 1)⁻¹ j k) =
            (Z + (Z₀ : ℂ) • 1) k k * (Z + (Z₀ : ℂ) • 1)⁻¹ k k :=
          Finset.sum_eq_single k (fun j _ hjk ↦ by rw [hadd hjk.symm, zero_mul])
            (fun hk ↦ absurd (Finset.mem_univ k) hk)
        rw [hsum] at hkk
        exact left_ne_zero_of_mul_eq_one hkk
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      rw [Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq]
        have hsum : (∑ k : n, (Z + (Z₀ : ℂ) • 1) i k *
            Matrix.diagonal (fun m ↦ ((Z + (Z₀ : ℂ) • 1) m m)⁻¹) k i) =
            (Z + (Z₀ : ℂ) • 1) i i * ((Z + (Z₀ : ℂ) • 1) i i)⁻¹ := by
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
            (fun k _ hki ↦ by rw [Matrix.diagonal_apply_ne _ hki, mul_zero]),
            Matrix.diagonal_apply_eq]
        rw [hsum, mul_inv_cancel₀ (hne i)]
      · rw [Matrix.one_apply_ne hij]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj; rw [hadd hij, zero_mul]
        · rw [Matrix.diagonal_apply_ne _ hkj, mul_zero]
    rw [hinv]
    intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; rw [hsub hij, mul_zero]
    · rw [Matrix.diagonal_apply_ne _ hik, zero_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mul]
    exact isDiag_zero

/-- For a skew-Hermitian impedance matrix `Zᴴ = -Z` and `Z₀ > 0`, `Z + Z₀ • 1` is invertible. -/
theorem isUnit_det_add_smul_one_of_skewHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : 0 < Z₀) {Z : Matrix n n ℂ} (hZ : Zᴴ = -Z) :
    IsUnit (Z + (Z₀ : ℂ) • 1).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv_ne
  have hv' : Z *ᵥ v = (-(Z₀ : ℂ)) • v := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    exact (eq_neg_of_add_eq_zero_left hv).trans (neg_smul _ _).symm
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have h2 : ⟪x, WithLp.toLp 2 (Z *ᵥ v)⟫_ℂ = -⟪WithLp.toLp 2 (Z *ᵥ v), x⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', x]
    calc ∑ i : n, (starRingEnd ℂ) (v i) * (Z *ᵥ v) i
        = ∑ i : n, ∑ j : n, (starRingEnd ℂ) (v i) * Z i j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ j : n, ∑ i : n, -((starRingEnd ℂ) (Z j i * v i)) * v j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hij := congrFun (congrFun hZ i) j
          simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at hij
          rw [map_mul, hij]
          ring
      _ = -∑ j : n, (starRingEnd ℂ) ((Z *ᵥ v) j) * v j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, map_sum, Finset.sum_mul, Finset.sum_neg_distrib,
            neg_mul]
  have hre1 : Complex.re ⟪x, WithLp.toLp 2 (Z *ᵥ v)⟫_ℂ = -Z₀ * ‖x‖ ^ 2 := by
    have h1 : ⟪x, WithLp.toLp 2 (Z *ᵥ v)⟫_ℂ = (-(Z₀ : ℂ)) * ⟪x, x⟫_ℂ := by
      have : WithLp.toLp 2 (Z *ᵥ v) = (-(Z₀ : ℂ)) • x := by
        ext i; simp [x, hv']
      rw [this, inner_smul_right]
    have hxx : Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]
      simp [← Complex.ofReal_pow]
    have hxx_im : Complex.im ⟪x, x⟫_ℂ = 0 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x]
      simp [← Complex.ofReal_pow]
    rw [h1, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, hxx, hxx_im]
    ring
  have hre2 : Complex.re ⟪x, WithLp.toLp 2 (Z *ᵥ v)⟫_ℂ = 0 := by
    have hconj := congrArg Complex.re h2
    have hs := inner_re_symm (𝕜 := ℂ) (WithLp.toLp 2 (Z *ᵥ v)) x
    simp only [Complex.neg_re, RCLike.re_to_complex] at hconj hs
    linarith
  have hnorm : ‖x‖ = 0 := by
    have hmul : Z₀ * ‖x‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hz | hx
    · exact absurd hz hZ₀.ne'
    · exact sq_eq_zero_iff.mp hx
  ext i
  have := congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hnorm)) i
  simpa [x] using this

/-- Exact equivalence for a unitary scattering matrix when `0 < Z₀` and `IsUnit (Z + Z₀ • 1).det`:
`scatteringOfImpedance Z₀ Z ∈ unitaryGroup n ℂ ↔ Zᴴ = -Z`. -/
theorem scatteringOfImpedance_mem_unitaryGroup_iff {n : Type*} [Fintype n] [DecidableEq n]
    {Z₀ : ℝ} (hZ₀ : 0 < Z₀) {Z : Matrix n n ℂ} (hdet : IsUnit (Z + (Z₀ : ℂ) • 1).det) :
    scatteringOfImpedance Z₀ Z ∈ Matrix.unitaryGroup n ℂ ↔ Zᴴ = -Z := by
  have hZ₀c : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀.ne'
  let A : Matrix n n ℂ := Z + (Z₀ : ℂ) • 1
  let B : Matrix n n ℂ := Z - (Z₀ : ℂ) • 1
  have hS : scatteringOfImpedance Z₀ Z = B * A⁻¹ := scatteringOfImpedance_eq_mul_inv hdet
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : Aᴴ * A - Bᴴ * B = (2 * (Z₀ : ℂ)) • (Zᴴ + Z) := by
    simp only [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [Matrix.mem_unitaryGroup_iff']
  change (scatteringOfImpedance Z₀ Z)ᴴ * scatteringOfImpedance Z₀ Z = 1 ↔ Zᴴ = -Z
  rw [hS, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B A⁻¹]
  constructor
  · intro hU
    have hconj : Aᴴ * ((A⁻¹)ᴴ * (Bᴴ * B * A⁻¹)) * A = Aᴴ * 1 * A := by
      rw [hU]
    have hA_conj_inv : Aᴴ * (A⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinvA, Matrix.conjTranspose_one]
    have hmid : Bᴴ * B = Aᴴ * A := by
      calc Bᴴ * B
          = (Aᴴ * (A⁻¹)ᴴ) * (Bᴴ * B) * (A⁻¹ * A) := by
              rw [hA_conj_inv, hinvA, Matrix.one_mul, Matrix.mul_one]
        _ = Aᴴ * ((A⁻¹)ᴴ * (Bᴴ * B * A⁻¹)) * A := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * 1 * A := hconj
        _ = Aᴴ * A := by rw [Matrix.mul_one]
    have hzero : (2 * (Z₀ : ℂ)) • (Zᴴ + Z) = 0 := by
      rw [← hAB, hmid, sub_self]
    have h2Z₀ : (2 * (Z₀ : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hZ₀c
    have hsum : Zᴴ + Z = 0 := (smul_eq_zero.mp hzero).resolve_left h2Z₀
    exact eq_neg_of_add_eq_zero_left hsum
  · intro hskew
    have hsum : Zᴴ + Z = 0 := by rw [hskew, neg_add_cancel]
    have hmid : Bᴴ * B = Aᴴ * A := by
      have hdiff : Aᴴ * A - Bᴴ * B = 0 := by rw [hAB, hsum, smul_zero]
      exact (sub_eq_zero.mp hdiff).symm
    have hinv_conj : (A⁻¹)ᴴ * Aᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hAinv, Matrix.conjTranspose_one]
    calc (A⁻¹)ᴴ * (Bᴴ * B * A⁻¹)
        = (A⁻¹)ᴴ * ((Aᴴ * A) * A⁻¹) := by rw [hmid]
      _ = ((A⁻¹)ᴴ * Aᴴ) * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_conj, hAinv, Matrix.one_mul]

/-- Any skew-Hermitian impedance matrix `Zᴴ = -Z` with `Z₀ > 0` gives a unitary scattering
matrix. -/
theorem scatteringOfImpedance_mem_unitaryGroup_of_skewHermitian
    {n : Type*} [Fintype n] [DecidableEq n] {Z₀ : ℝ} (hZ₀ : 0 < Z₀)
    {Z : Matrix n n ℂ} (hZ : Zᴴ = -Z) :
    scatteringOfImpedance Z₀ Z ∈ Matrix.unitaryGroup n ℂ :=
  (scatteringOfImpedance_mem_unitaryGroup_iff hZ₀
    (isUnit_det_add_smul_one_of_skewHermitian hZ₀ hZ)).mpr hZ

/-- In the reciprocal case `Z.IsSymm`, unitarity of `scatteringOfImpedance Z₀ Z` is equivalent
to `Z.map Complex.re = 0` (matching the reciprocal lossless condition `Re{Z_I} = 0`). -/
theorem scatteringOfImpedance_mem_unitaryGroup_of_isSymm_iff
    {n : Type*} [Fintype n] [DecidableEq n] {Z₀ : ℝ} (hZ₀ : 0 < Z₀) {Z : Matrix n n ℂ}
    (hdet : IsUnit (Z + (Z₀ : ℂ) • 1).det) (hZ : Z.IsSymm) :
    scatteringOfImpedance Z₀ Z ∈ Matrix.unitaryGroup n ℂ ↔ Z.map Complex.re = 0 := by
  rw [scatteringOfImpedance_mem_unitaryGroup_iff hZ₀ hdet]
  have hconj : Zᴴ = Z.map (starRingEnd ℂ) := by
    ext i j
    have hij := congrFun (congrFun hZ.eq i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def] using
      congrArg (starRingEnd ℂ) hij
  rw [hconj]
  constructor
  · intro h
    ext i j
    have hij := congrArg Complex.re (congrFun (congrFun h i) j)
    simp only [Matrix.map_apply, Complex.conj_re, Matrix.neg_apply, Complex.neg_re] at hij
    simp only [Matrix.map_apply, Matrix.zero_apply]
    linarith
  · intro h
    ext i j
    have hre : (Z i j).re = 0 := by
      simpa using congrFun (congrFun h i) j
    apply Complex.ext
    · simp [hre]
    · simp

/-- Remark 1 / Principle 1 separation: for `n ≥ 2`, there exists a reciprocal (symmetric) unitary
BD-RIS scattering matrix that is not diagonal. -/
theorem exists_symm_unitary_not_isDiag {n : ℕ} (hn : 2 ≤ n) :
    ∃ Θ : Matrix (Fin n) (Fin n) ℂ,
      Θ ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Θ.IsSymm ∧ ¬ Θ.IsDiag := by
  let Θ₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let Θ_blk : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ :=
    Matrix.fromBlocks Θ₂ 0 0 (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ)
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n))
  let Θ : Matrix (Fin n) (Fin n) ℂ := Θ_blk.submatrix e.symm e.symm
  have hΘ₂ : Θ₂ᴴ * Θ₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Θ₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hblk_unit : Θ_blk ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin (n - 2)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [star_eq_conjTranspose, Θ_blk, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hΘ₂,
      Matrix.fromBlocks_one]
  have hunit : Θ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    (Matrix.submatrix_equiv_mem_unitary (A := Θ_blk) (e₁ := e.symm) (e₂ := e.symm)).mpr hblk_unit
  have hsym : Θ.IsSymm := by
    ext i j
    simp only [Θ, Matrix.transpose_apply, Matrix.submatrix_apply]
    rcases e.symm i with a | a <;> rcases e.symm j with b | b <;>
      simp [Θ_blk, Θ₂, Matrix.one_apply, eq_comm]
  refine ⟨Θ, hunit, hsym, fun hdiag ↦ ?_⟩
  have h01 : e (Sum.inl 0) ≠ e (Sum.inl 1) := by
    intro h
    have := e.injective h
    simp at this
  have hzero := hdiag h01
  simp only [Θ, Matrix.submatrix_apply, Equiv.symm_apply_apply, Θ_blk,
    Matrix.fromBlocks_apply₁₁, Θ₂, Matrix.of_apply, ne_eq, Fin.zero_eq_one_iff,
    OfNat.ofNat_ne_one, not_false_eq_true, ↓reduceIte] at hzero
  exact one_ne_zero hzero

/-- Remark 1 / Principle 2 separation: for `n ≥ 2`, there exists a non-reciprocal (non-symmetric)
unitary BD-RIS scattering matrix. -/
theorem exists_unitary_not_isSymm {n : ℕ} (hn : 2 ≤ n) :
    ∃ Θ : Matrix (Fin n) (Fin n) ℂ,
      Θ ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ¬ Θ.IsSymm := by
  let Θ₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let Θ_blk : Matrix (Fin 2 ⊕ Fin (n - 2)) (Fin 2 ⊕ Fin (n - 2)) ℂ :=
    Matrix.fromBlocks Θ₂ 0 0 (1 : Matrix (Fin (n - 2)) (Fin (n - 2)) ℂ)
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 2 + (n - 2) = n))
  let Θ : Matrix (Fin n) (Fin n) ℂ := Θ_blk.submatrix e.symm e.symm
  have hΘ₂ : Θ₂ᴴ * Θ₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Θ₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hblk_unit : Θ_blk ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin (n - 2)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [star_eq_conjTranspose, Θ_blk, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.fromBlocks_multiply,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, hΘ₂,
      Matrix.fromBlocks_one]
  have hunit : Θ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    (Matrix.submatrix_equiv_mem_unitary (A := Θ_blk) (e₁ := e.symm) (e₂ := e.symm)).mpr hblk_unit
  refine ⟨Θ, hunit, fun hsym ↦ ?_⟩
  have h01 := congrFun (congrFun hsym.eq (e (Sum.inl 0))) (e (Sum.inl 1))
  simp only [Θ, Matrix.transpose_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Θ_blk, Matrix.fromBlocks_apply₁₁, Θ₂, Matrix.of_apply] at h01
  norm_num at h01

end ScatteringImpedance

/-! ### 2. General Multiport Full-Duplex Channel (Section III.A) -/

section GeneralChannel

open Matrix

/-- Block assembly of a $3 \times 3$ partitioned matrix over `T ⊕ (I ⊕ R)`. -/
noncomputable def blockMatrix3 {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) :
    Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) α :=
  Matrix.fromBlocks M_TT (Matrix.fromCols M_TI M_TR) (Matrix.fromRows M_IT M_RT)
    (Matrix.fromBlocks M_II M_IR M_RI M_RR)

/-- Definitional unfolding of `blockMatrix3`. -/
theorem blockMatrix3_def {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR =
      Matrix.fromBlocks M_TT (Matrix.fromCols M_TI M_TR) (Matrix.fromRows M_IT M_RT)
        (Matrix.fromBlocks M_II M_IR M_RI M_RR) := by
  rfl

/-- Top-left block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inl_inl {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (t t' : T) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR (Sum.inl t) (Sum.inl t') =
      M_TT t t' := by
  rfl

/-- Top-middle block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inl_inr_inl {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (t : T) (i : I) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inl t) (Sum.inr (Sum.inl i)) = M_TI t i := by
  rfl

/-- Top-right block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inl_inr_inr {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (t : T) (r : R) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inl t) (Sum.inr (Sum.inr r)) = M_TR t r := by
  rfl

/-- Middle-left block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inr_inl_inl {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (i : I) (t : T) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inr (Sum.inl i)) (Sum.inl t) = M_IT i t := by
  rfl

/-- Middle-middle block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inr_inl_inr_inl {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (i i' : I) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl i')) = M_II i i' := by
  rfl

/-- Middle-right block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inr_inl_inr_inr {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (i : I) (r : R) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr r)) = M_IR i r := by
  rfl

/-- Bottom-left block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inr_inr_inl {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (r : R) (t : T) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inr (Sum.inr r)) (Sum.inl t) = M_RT r t := by
  rfl

/-- Bottom-middle block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inr_inr_inr_inl {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (r : R) (i : I) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inl i)) = M_RI r i := by
  rfl

/-- Bottom-right block entry of `blockMatrix3`. -/
@[simp, grind =]
theorem blockMatrix3_apply_inr_inr_inr_inr {T I R α : Type*}
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α) (r r' : R) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR
      (Sum.inr (Sum.inr r)) (Sum.inr (Sum.inr r')) = M_RR r r' := by
  rfl

/-- Action of `blockMatrix3` on a partitioned vector `Sum.elim x_T (Sum.elim x_I x_R)`. -/
@[simp]
theorem blockMatrix3_mulVec {T I R α : Type*} [Fintype T] [Fintype I] [Fintype R] [Semiring α]
    (M_TT : Matrix T T α) (M_TI : Matrix T I α) (M_TR : Matrix T R α)
    (M_IT : Matrix I T α) (M_II : Matrix I I α) (M_IR : Matrix I R α)
    (M_RT : Matrix R T α) (M_RI : Matrix R I α) (M_RR : Matrix R R α)
    (x_T : T → α) (x_I : I → α) (x_R : R → α) :
    blockMatrix3 M_TT M_TI M_TR M_IT M_II M_IR M_RT M_RI M_RR *ᵥ
        Sum.elim x_T (Sum.elim x_I x_R) =
      Sum.elim (M_TT *ᵥ x_T + M_TI *ᵥ x_I + M_TR *ᵥ x_R)
        (Sum.elim (M_IT *ᵥ x_T + M_II *ᵥ x_I + M_IR *ᵥ x_R)
          (M_RT *ᵥ x_T + M_RI *ᵥ x_I + M_RR *ᵥ x_R)) := by
  rw [blockMatrix3_def]
  ext p
  rcases p with t | (i | r) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]

/-- Block-diagonal termination reflection matrix $\mathbf{\Gamma} =
\mathsf{blkdiag}(\mathbf{\Gamma}_T, \mathbf{\Theta}, \mathbf{\Gamma}_R)$ over `T ⊕ (I ⊕ R)`. -/
noncomputable def gammaBlock {T I R α : Type*} [Zero α]
    (Γ_T : Matrix T T α) (Θ : Matrix I I α) (Γ_R : Matrix R R α) :
    Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) α :=
  Matrix.fromBlocks Γ_T 0 0 (Matrix.fromBlocks Θ 0 0 Γ_R)

/-- Definitional unfolding of `gammaBlock`. -/
theorem gammaBlock_def {T I R α : Type*} [Zero α]
    (Γ_T : Matrix T T α) (Θ : Matrix I I α) (Γ_R : Matrix R R α) :
    gammaBlock Γ_T Θ Γ_R = Matrix.fromBlocks Γ_T 0 0 (Matrix.fromBlocks Θ 0 0 Γ_R) := by
  rfl

/-- Action of `gammaBlock` on a partitioned vector `Sum.elim x_T (Sum.elim x_I x_R)`. -/
@[simp]
theorem gammaBlock_mulVec {T I R α : Type*} [Fintype T] [Fintype I] [Fintype R] [Semiring α]
    (Γ_T : Matrix T T α) (Θ : Matrix I I α) (Γ_R : Matrix R R α)
    (x_T : T → α) (x_I : I → α) (x_R : R → α) :
    gammaBlock Γ_T Θ Γ_R *ᵥ Sum.elim x_T (Sum.elim x_I x_R) =
      Sum.elim (Γ_T *ᵥ x_T) (Sum.elim (Θ *ᵥ x_I) (Γ_R *ᵥ x_R)) := by
  rw [gammaBlock_def]
  ext p
  rcases p with t | (i | r) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Coupled scattering transfer matrix $\mathbf{T} = \mathbf{S}(\mathbf{I} -
\mathbf{\Gamma}\mathbf{S})^{-1}$ used in Eqs. (10a)–(10b). -/
noncomputable def transferMatrix {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) :
    Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ :=
  S * (1 - gammaBlock Γ_T Θ Γ_R * S)⁻¹

/-- Definitional unfolding of `transferMatrix`. -/
theorem transferMatrix_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) :
    transferMatrix Γ_T Θ Γ_R S = S * (1 - gammaBlock Γ_T Θ Γ_R * S)⁻¹ := by
  rfl

/-- Top-left block $\mathbf{T}_{TT}$ of `transferMatrix` (`[\mathbf{S}(\mathbf{I} -
\mathbf{\Gamma}\mathbf{S})^{-1}]_{1:N_T, 1:N_T}`). -/
noncomputable def transferTT {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) : Matrix T T ℂ :=
  (transferMatrix Γ_T Θ Γ_R S).toBlocks₁₁

/-- Bottom-left receiver-to-transmitter block $\mathbf{T}_{RT}$ of `transferMatrix`
(`[\mathbf{S}(\mathbf{I} - \mathbf{\Gamma}\mathbf{S})^{-1}]_{N_T+N_I+1:N, 1:N_T}`). -/
noncomputable def transferRT {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) : Matrix R T ℂ :=
  fun r t ↦ transferMatrix Γ_T Θ Γ_R S (Sum.inr (Sum.inr r)) (Sum.inl t)

/-- Definitional unfolding of `transferTT`. -/
theorem transferTT_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) :
    transferTT Γ_T Θ Γ_R S = (transferMatrix Γ_T Θ Γ_R S).toBlocks₁₁ := by
  rfl

/-- Definitional unfolding of `transferRT`. -/
theorem transferRT_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) :
    transferRT Γ_T Θ Γ_R S =
      fun r t ↦ transferMatrix Γ_T Θ Γ_R S (Sum.inr (Sum.inr r)) (Sum.inl t) := by
  rfl

/-- General RIS-aided full-duplex channel matrix from Eq. (9):
$\mathbf{H} = (\mathbf{\Gamma}_R + \mathbf{I}_{N_R})\mathbf{T}_{RT}
(\mathbf{I}_{N_T} + \mathbf{\Gamma}_T\mathbf{T}_{TT} + \mathbf{T}_{TT})^{-1}$. -/
noncomputable def generalChannel {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) : Matrix R T ℂ :=
  (Γ_R + 1) * transferRT Γ_T Θ Γ_R S *
    (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S)⁻¹

/-- Definitional unfolding of `generalChannel`. -/
theorem generalChannel_def {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    (Γ_T : Matrix T T ℂ) (Θ : Matrix I I ℂ) (Γ_R : Matrix R R ℂ)
    (S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ) :
    generalChannel Γ_T Θ Γ_R S =
      (Γ_R + 1) * transferRT Γ_T Θ Γ_R S *
        (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S)⁻¹ := by
  rfl

/-- Multiport derivation of Eqs. (7) and (9): solving the port wave equation `b = S *ᵥ a` coupled
with transmitter, RIS, and receiver boundary equations `a_T = b_ST + Γ_T *ᵥ b_T`, `a_I = Θ *ᵥ b_I`,
`a_R = Γ_R *ᵥ b_R` and `v = a + b` yields `v_R = generalChannel Γ_T Θ Γ_R S *ᵥ v_T`. -/
theorem generalChannel_mulVec_eq {T I R : Type*} [Fintype T] [Fintype I] [Fintype R]
    [DecidableEq T] [DecidableEq I] [DecidableEq R]
    {Γ_T : Matrix T T ℂ} {Θ : Matrix I I ℂ} {Γ_R : Matrix R R ℂ}
    {S : Matrix (T ⊕ (I ⊕ R)) (T ⊕ (I ⊕ R)) ℂ}
    (hLoop : IsUnit (1 - gammaBlock Γ_T Θ Γ_R * S).det)
    (hTx : IsUnit (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S).det)
    {a_T b_T b_ST v_T : T → ℂ} {a_I b_I : I → ℂ} {a_R b_R v_R : R → ℂ}
    (hb : Sum.elim b_T (Sum.elim b_I b_R) = S *ᵥ Sum.elim a_T (Sum.elim a_I a_R))
    (ha_T : a_T = b_ST + Γ_T *ᵥ b_T)
    (ha_I : a_I = Θ *ᵥ b_I)
    (ha_R : a_R = Γ_R *ᵥ b_R)
    (hv_T : v_T = a_T + b_T)
    (hv_R : v_R = a_R + b_R) :
    v_R = generalChannel Γ_T Θ Γ_R S *ᵥ v_T := by
  let a : T ⊕ (I ⊕ R) → ℂ := Sum.elim a_T (Sum.elim a_I a_R)
  let b : T ⊕ (I ⊕ R) → ℂ := Sum.elim b_T (Sum.elim b_I b_R)
  let b_S : T ⊕ (I ⊕ R) → ℂ := Sum.elim b_ST (Sum.elim 0 0)
  have ha_eq : a = b_S + gammaBlock Γ_T Θ Γ_R *ᵥ b := by
    rw [gammaBlock_def]
    ext p
    rcases p with t | (i | r)
    · simp [a, b_S, b, ha_T, Matrix.fromBlocks_mulVec]
    · simp [a, b_S, b, ha_I, Matrix.fromBlocks_mulVec]
    · simp [a, b_S, b, ha_R, Matrix.fromBlocks_mulVec]
  have ha_lin : (1 - gammaBlock Γ_T Θ Γ_R * S) *ᵥ a = b_S := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← hb, ha_eq]
    abel
  have ha_sol : a = (1 - gammaBlock Γ_T Θ Γ_R * S)⁻¹ *ᵥ b_S := by
    have hmul := congrArg ((1 - gammaBlock Γ_T Θ Γ_R * S)⁻¹ *ᵥ ·) ha_lin
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hLoop, Matrix.one_mulVec] at hmul
    exact hmul
  have hb_sol : b = transferMatrix Γ_T Θ Γ_R S *ᵥ b_S := by
    rw [transferMatrix_def, ← Matrix.mulVec_mulVec, ← ha_sol, ← hb]
  have hb_T_eq : b_T = transferTT Γ_T Θ Γ_R S *ᵥ b_ST := by
    ext t
    have ht := congrFun hb_sol (Sum.inl t)
    simp only [b, Sum.elim_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, b_S,
      Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, transferTT_def,
      Matrix.toBlocks₁₁] at ht ⊢
    exact ht
  have hb_R_eq : b_R = transferRT Γ_T Θ Γ_R S *ᵥ b_ST := by
    ext r
    have hr := congrFun hb_sol (Sum.inr (Sum.inr r))
    simp only [b, Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, b_S,
      Sum.elim_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, transferRT_def]
      at hr ⊢
    exact hr
  have hv_T_eq : v_T = (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S) *ᵥ b_ST := by
    rw [hv_T, ha_T, add_assoc, hb_T_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec]
    abel
  have hb_ST_eq :
      b_ST = (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S)⁻¹ *ᵥ v_T := by
    have hmul :=
      congrArg ((1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S)⁻¹ *ᵥ ·) hv_T_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hTx, Matrix.one_mulVec] at hmul
    exact hmul.symm
  calc v_R
      = Γ_R *ᵥ b_R + b_R := by rw [hv_R, ha_R]
    _ = (Γ_R + 1) *ᵥ b_R := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
    _ = (Γ_R + 1) *ᵥ (transferRT Γ_T Θ Γ_R S *ᵥ b_ST) := by rw [hb_R_eq]
    _ = ((Γ_R + 1) * transferRT Γ_T Θ Γ_R S *
          (1 + Γ_T * transferTT Γ_T Θ Γ_R S + transferTT Γ_T Θ Γ_R S)⁻¹) *ᵥ v_T := by
        rw [hb_ST_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = generalChannel Γ_T Θ Γ_R S *ᵥ v_T := by rw [generalChannel_def]

end GeneralChannel

end Papers.arxiv_2411_04370
