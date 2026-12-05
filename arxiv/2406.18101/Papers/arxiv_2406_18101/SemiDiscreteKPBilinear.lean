module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-juan Tian, Abdselam Silem, "Cauchy
   matrix approach to novel extended semi-discrete KP-type systems", arXiv:2406.18101 (v1),
   https://arxiv.org/abs/2406.18101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2406_18101.CauchyKernel
public import Papers.arxiv_2406_18101.SemiDiscreteKP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# Semi-Discrete pmKP, SKP, and Bilinear KP Systems (Section 2.1)

Formalization of the modified, Schwarzian, and bilinear semi-discrete KP systems from Section 2.1
of `arXiv:2406.18101v1`:

1. **D\Delta^2 pmKP equations (`\eqref{2pmKP-1}`)**: Both the `v = 1 - S^{(-1,0)}` and
   `w = 1 - S^{(0,-1)}` modified semi-discrete KP equations.
2. **D\Delta^2 SKP equation (`\eqref{2SKP}`)**: Schwarzian semi-discrete KP equation for
   `z = S^{(-1,-1)} - n / p - m / q - h / r`.
3. **Bilinear D\Delta^2 KP system (`\eqref{B-DKP-1}`, `\eqref{B-DKP}`)**: Tau-function identities
   for `\tau = \det(I + M)` and Hirota bilinear equations (with missing `(p - q)\widetilde{\tau}
   \widehat{\tau}` term restored and recorded in `README.md#formalization-notes`).

## Main declarations

* `semiDiscretePMKP_v_eq`, `semiDiscretePMKP_w_eq`: D\Delta^2 pmKP equations.
* `semiDiscreteSKP_eq`: D\Delta^2 SKP equation.
* `cauchyTau`, `cauchyTau_def`, `cauchyY`, `cauchyY_def`, `cauchyV`, `cauchyV_def`,
  `shiftN_cauchyTau_div`, `shiftM_cauchyTau_div`, `hasDerivAt_cauchyTau`,
  `bilinearSemiDiscreteKP_eq`, `bilinearSemiDiscreteKP_normalized_eq`,
  `bilinearSemiDiscreteKP_gaugeNormalized_eq`: Bilinear D\Delta^2 KP system.

## Source correspondence

Corresponds to Section 2.1 (`\eqref{2pmKP-1}`–`\eqref{B-DKP}`) of `arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Determinant rank-one update helpers and tau/Y/V definitions -/

section TauAndDeterminant

private theorem vecMulVec_eq_replicateCol_mul_replicateRow {N : ℕ} (u v : Fin N → ℂ) :
    vecMulVec u v = replicateCol Unit u * replicateRow Unit v := by
  ext i j
  simp [vecMulVec_apply, Matrix.mul_apply]

private theorem det_one_add_vecMulVec {N : ℕ} (u v : Fin N → ℂ) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [vecMulVec_eq_replicateCol_mul_replicateRow, Matrix.det_one_add_replicateCol_mul_replicateRow]

private theorem det_add_vecMulVec_of_isUnit {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (u v : Fin N → ℂ) (hA : IsUnit A) :
    (A + vecMulVec u v).det = A.det * (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hfac : A + vecMulVec u v = A * (1 + vecMulVec (A⁻¹ *ᵥ u) v) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec]
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]

private theorem dotProduct_smul_left'' {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem dotProduct_smul_right''' {N : ℕ} (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem trace_vecMulVec {N : ℕ} (u v : Fin N → ℂ) :
    (vecMulVec u v).trace = v ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

/-- Tau function `\tau(n, m, x) = \det(I + M(n, m, x))`. -/
noncomputable def cauchyTau {N : ℕ} (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (n m : ℤ) (x : ℝ) : ℂ :=
  (1 + M n m x).det

/-- Definitional expansion of `cauchyTau`. -/
theorem cauchyTau_def {N : ℕ} (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (n m : ℤ) (x : ℝ) :
    cauchyTau M n m x = (1 + M n m x).det :=
  rfl

/-- Auxiliary scalar function `Y(a) = 1 - s^T (a I + L)^{-1} u^{(0)}`. -/
noncomputable def cauchyY {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (a : ℂ) (n m : ℤ) (x : ℝ) : ℂ :=
  1 - (s n m x ᵥ* (a • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹) ⬝ᵥ
    cauchyAuxU K M r 0 n m x

/-- Definitional expansion of `cauchyY`. -/
theorem cauchyY_def {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (a : ℂ) (n m : ℤ) (x : ℝ) :
    cauchyY K L M r s a n m x =
      1 - (s n m x ᵥ* (a • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹) ⬝ᵥ
        cauchyAuxU K M r 0 n m x :=
  rfl

/-- Auxiliary scalar function `V(a) = 1 - w^{(0)} (a I + K)^{-1} r`. -/
noncomputable def cauchyV {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (a : ℂ) (n m : ℤ) (x : ℝ) : ℂ :=
  1 - cauchyAuxW L M s 0 n m x ⬝ᵥ
    ((a • (1 : Matrix (Fin N) (Fin N) ℂ) + K)⁻¹ *ᵥ r n m x)

/-- Definitional expansion of `cauchyV`. -/
theorem cauchyV_def {N : ℕ} (K L : Matrix (Fin N) (Fin N) ℂ)
    (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ) (r s : ℤ → ℤ → ℝ → Fin N → ℂ)
    (a : ℂ) (n m : ℤ) (x : ℝ) :
    cauchyV K L M r s a n m x =
      1 - cauchyAuxW L M s 0 n m x ⬝ᵥ
        ((a • (1 : Matrix (Fin N) (Fin N) ℂ) + K)⁻¹ *ᵥ r n m x) :=
  rfl

end TauAndDeterminant

/-! ### 2. D\Delta^2 pmKP and D\Delta^2 SKP equations -/

section SemiDiscretePMKPAndSKP

private theorem semiDiscretePMKP_v_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    HasDerivAt (fun t ↦ v n m t)
      (-cauchyScalar K L M r s (-1) 1 n m x - u n m x * v n m x) x := by
  intro u v
  have hKm1 : (-1 : ℤ) + 1 = 0 := rfl
  have hS := hasDerivAt_cauchyScalar_base (i := -1) (j := 0) hKL hSylv hrx hsx
    (Or.inr hK) (Or.inl le_rfl) hM
  rw [hKm1] at hS
  refine ((hasDerivAt_const x (1 : ℂ)).sub hS).congr_deriv ?_
  dsimp [u, v]
  ring

private theorem semiDiscretePMKP_v_aux {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    cauchyScalar K L M r s (-1) 1 (n + 1) m x =
      p * (v n m x - shiftN v n m x) - shiftN v n m x * u n m x ∧
    cauchyScalar K L M r s (-1) 1 n (m + 1) x =
      q * (v n m x - shiftM v n m x) - shiftM v n m x * u n m x ∧
    p * shiftM v n m x - q * shiftN v n m x =
      (p - q + shiftM u n m x - shiftN u n m x) * shiftNM v n m x := by
  intro u v
  have hKm1 : (-1 : ℤ) + 1 = 0 := rfl
  have hn_m1 : cauchyScalar K L M r s (-1) 1 (n + 1) m x =
      p * (v n m x - shiftN v n m x) - shiftN v n m x * u n m x := by
    have hS := shiftN_cauchyScalar_base (i := -1) (j := 0) hKL hSylv hrn hsn
      (Or.inr hK) (Or.inl le_rfl) hM hMn
    rw [hKm1] at hS
    dsimp [u, v] at hS ⊢
    linear_combination -hS
  have hm_m1 : cauchyScalar K L M r s (-1) 1 n (m + 1) x =
      q * (v n m x - shiftM v n m x) - shiftM v n m x * u n m x := by
    have hS := shiftM_cauchyScalar_base (i := -1) (j := 0) hKL hSylv hrm hsm
      (Or.inr hK) (Or.inl le_rfl) hM hMm
    rw [hKm1] at hS
    dsimp [u, v] at hS ⊢
    linear_combination -hS
  have hnm1 : cauchyScalar K L M r s (-1) 1 (n + 1) (m + 1) x =
      p * (shiftM v n m x - shiftNM v n m x) - shiftNM v n m x * shiftM u n m x := by
    have hS := shiftN_cauchyScalar_base (i := -1) (j := 0) (n := n) (m := m + 1)
      hKL hSylv hrn hsn (Or.inr hK) (Or.inl le_rfl) hMm hMnm
    rw [hKm1] at hS
    dsimp [u, v] at hS ⊢
    linear_combination -hS
  have hnm2 : cauchyScalar K L M r s (-1) 1 (n + 1) (m + 1) x =
      q * (shiftN v n m x - shiftNM v n m x) - shiftNM v n m x * shiftN u n m x := by
    have hS := shiftM_cauchyScalar_base (i := -1) (j := 0) (n := n + 1) (m := m)
      hKL hSylv hrm hsm (Or.inr hK) (Or.inl le_rfl) hMn hMnm
    rw [hKm1] at hS
    dsimp [u, v] at hS ⊢
    linear_combination -hS
  refine ⟨hn_m1, hm_m1, ?_⟩
  linear_combination -hnm1 + hnm2

/-- **D\Delta^2 pmKP equation (`\eqref{2pmKP-1}`, first form in `v = 1 - S^{(-1,0)}`)**:
`\frac{p \widehat{v} - q \widetilde{v}}{\widehat{\widetilde{v}}} -
\frac{\widetilde{v}_x + p v}{\widetilde{v}} + \frac{\widehat{v}_x + q v}{\widehat{v}} = 0`. -/
theorem semiDiscretePMKP_v_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x))
    (hvn : shiftN (fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t) n m x ≠ 0)
    (hvm : shiftM (fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t) n m x ≠ 0)
    (hvnm : shiftNM (fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t) n m x ≠ 0) :
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    (p * shiftM v n m x - q * shiftN v n m x) / shiftNM v n m x -
      (deriv (fun t ↦ shiftN v n m t) x + p * v n m x) / shiftN v n m x +
      (deriv (fun t ↦ shiftM v n m t) x + q * v n m x) / shiftM v n m x = 0 := by
  intro v
  set u := cauchyScalar K L M r s 0 0
  obtain ⟨hbn, hbm, hbnm⟩ :=
    semiDiscretePMKP_v_aux hKL hK hSylv hrn hrm hsn hsm hM hMn hMm hMnm
  have hn1 := semiDiscretePMKP_v_hasDerivAt (n := n + 1) (m := m) hKL hK hSylv hrx hsx hMn
  have hm1 := semiDiscretePMKP_v_hasDerivAt (n := n) (m := m + 1) hKL hK hSylv hrx hsx hMm
  have hdn : deriv (fun t ↦ shiftN v n m t) x =
      -cauchyScalar K L M r s (-1) 1 (n + 1) m x - u (n + 1) m x * v (n + 1) m x := hn1.deriv
  have hdm : deriv (fun t ↦ shiftM v n m t) x =
      -cauchyScalar K L M r s (-1) 1 n (m + 1) x - u n (m + 1) x * v n (m + 1) x := hm1.deriv
  have hvn_eq : deriv (fun t ↦ shiftN v n m t) x + p * v n m x =
      shiftN v n m x * (p + u n m x - shiftN u n m x) := by
    rw [hdn, hbn]
    dsimp [u, v]
    ring
  have hvm_eq : deriv (fun t ↦ shiftM v n m t) x + q * v n m x =
      shiftM v n m x * (q + u n m x - shiftM u n m x) := by
    rw [hdm, hbm]
    dsimp [u, v]
    ring
  have hvnm_eq : p * shiftM v n m x - q * shiftN v n m x =
      shiftNM v n m x * (p - q + shiftM u n m x - shiftN u n m x) := by
    rw [hbnm]
    ring
  rw [hvnm_eq, hvn_eq, hvm_eq, mul_div_cancel_left₀ _ hvnm, mul_div_cancel_left₀ _ hvn,
    mul_div_cancel_left₀ _ hvm]
  ring

private theorem semiDiscretePMKP_w_hasDerivAt_n {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hL : IsUnit L)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    let w : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t
    HasDerivAt (fun t ↦ w n m t)
      (p * (shiftN w n m x - w n m x) + w n m x * (shiftN u n m x - u n m x)) x := by
  intro u w
  have hLm1 : (-1 : ℤ) + 1 = 0 := rfl
  have h01 : (0 : ℤ) + 1 = 1 := rfl
  have hSx := hasDerivAt_cauchyScalar_base (i := 0) (j := -1) hKL hSylv hrx hsx
    (Or.inl le_rfl) (Or.inr hL) hM
  have hSn := shiftN_cauchyScalar_base (i := 0) (j := -1) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inr hL) hM hMn
  rw [hLm1, h01] at hSx hSn
  rw [shiftN_apply, shiftN_apply] at hSn
  have hwn_eq : -cauchyScalar K L M r s 1 (-1) n m x -
      (1 - cauchyScalar K L M r s 0 (-1) n m x) * cauchyScalar K L M r s 0 0 n m x =
      p * ((1 - cauchyScalar K L M r s 0 (-1) (n + 1) m x) -
          (1 - cauchyScalar K L M r s 0 (-1) n m x)) +
        (1 - cauchyScalar K L M r s 0 (-1) n m x) *
          (cauchyScalar K L M r s 0 0 (n + 1) m x - cauchyScalar K L M r s 0 0 n m x) := by
    linear_combination hSn
  refine ((hasDerivAt_const x (1 : ℂ)).sub hSx).congr_deriv ?_
  dsimp [u, w]
  linear_combination hwn_eq

private theorem semiDiscretePMKP_w_hasDerivAt_m {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hL : IsUnit L)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) (hMm : IsUnit (1 + shiftM M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    let w : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t
    HasDerivAt (fun t ↦ w n m t)
      (q * (shiftM w n m x - w n m x) + w n m x * (shiftM u n m x - u n m x)) x := by
  intro u w
  have hLm1 : (-1 : ℤ) + 1 = 0 := rfl
  have h01 : (0 : ℤ) + 1 = 1 := rfl
  have hSx := hasDerivAt_cauchyScalar_base (i := 0) (j := -1) hKL hSylv hrx hsx
    (Or.inl le_rfl) (Or.inr hL) hM
  have hSm := shiftM_cauchyScalar_base (i := 0) (j := -1) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inr hL) hM hMm
  rw [hLm1, h01] at hSx hSm
  rw [shiftM_apply, shiftM_apply] at hSm
  have hwm_eq : -cauchyScalar K L M r s 1 (-1) n m x -
      (1 - cauchyScalar K L M r s 0 (-1) n m x) * cauchyScalar K L M r s 0 0 n m x =
      q * ((1 - cauchyScalar K L M r s 0 (-1) n (m + 1) x) -
          (1 - cauchyScalar K L M r s 0 (-1) n m x)) +
        (1 - cauchyScalar K L M r s 0 (-1) n m x) *
          (cauchyScalar K L M r s 0 0 n (m + 1) x - cauchyScalar K L M r s 0 0 n m x) := by
    linear_combination hSm
  refine ((hasDerivAt_const x (1 : ℂ)).sub hSx).congr_deriv ?_
  dsimp [u, w]
  linear_combination hwm_eq

/-- **D\Delta^2 pmKP equation (`\eqref{2pmKP-1}`, second form in `w = 1 - S^{(0,-1)}`)**:
`\frac{\widehat{w}_x}{\widehat{w}} - \frac{p \widetilde{w}_x - q \widehat{w}_x}
{p \widetilde{w} - q \widehat{w}} + p\Bigl(\frac{\widetilde{w}}{w} -
\frac{\widehat{\widetilde{w}}}{\widehat{w}}\Bigr) = 0`. -/
theorem semiDiscretePMKP_w_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hL : IsUnit L)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x))
    (hwm : shiftM (fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t) n m x ≠ 0)
    (hpq : p * shiftN (fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t) n m x -
      q * shiftM (fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t) n m x ≠ 0) :
    let w : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t
    deriv (fun t ↦ shiftM w n m t) x / shiftM w n m x -
      (p * deriv (fun t ↦ shiftN w n m t) x - q * deriv (fun t ↦ shiftM w n m t) x) /
        (p * shiftN w n m x - q * shiftM w n m x) +
      p * (shiftN w n m x / w n m x - shiftNM w n m x / shiftM w n m x) = 0 := by
  intro w
  set u := cauchyScalar K L M r s 0 0
  have hwn0 := semiDiscretePMKP_w_hasDerivAt_n hKL hL hSylv hrn hrx hsn hsx hM hMn
  have hwm0 := semiDiscretePMKP_w_hasDerivAt_m hKL hL hSylv hrm hrx hsm hsx hM hMm
  have hbrel : p * shiftN w n m x - q * shiftM w n m x =
      (p - q + shiftM u n m x - shiftN u n m x) * w n m x := by
    have heq := hwn0.unique hwm0
    linear_combination heq
  have hn2 := semiDiscretePMKP_w_hasDerivAt_m (n := n + 1) (m := m)
    hKL hL hSylv hrm hrx hsm hsx hMn (by simpa using hMnm)
  have hm1 := semiDiscretePMKP_w_hasDerivAt_n (n := n) (m := m + 1)
    hKL hL hSylv hrn hrx hsn hsx hMm (by simpa using hMnm)
  have hdwn : deriv (fun t ↦ shiftN w n m t) x =
      q * (shiftNM w n m x - shiftN w n m x) +
        shiftN w n m x * (shiftNM u n m x - shiftN u n m x) := hn2.deriv
  have hdwm : deriv (fun t ↦ shiftM w n m t) x =
      p * (shiftNM w n m x - shiftM w n m x) +
        shiftM w n m x * (shiftNM u n m x - shiftM u n m x) := hm1.deriv
  have hw0 : w n m x ≠ 0 := by
    intro hzero
    apply hpq
    change p * shiftN w n m x - q * shiftM w n m x = 0
    rw [hbrel, hzero, mul_zero]
  have hpq_fac : p - q + shiftM u n m x - shiftN u n m x ≠ 0 := by
    intro hzero
    apply hpq
    change p * shiftN w n m x - q * shiftM w n m x = 0
    rw [hbrel, hzero, zero_mul]
  have hnum2 : p * deriv (fun t ↦ shiftN w n m t) x - q * deriv (fun t ↦ shiftM w n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (p * shiftN w n m x + w n m x * (shiftNM u n m x - shiftM u n m x - p)) := by
    rw [hdwn, hdwm]
    calc p * (q * (shiftNM w n m x - shiftN w n m x) +
            shiftN w n m x * (shiftNM u n m x - shiftN u n m x)) -
          q * (p * (shiftNM w n m x - shiftM w n m x) +
            shiftM w n m x * (shiftNM u n m x - shiftM u n m x))
        = p * (p - q + shiftM u n m x - shiftN u n m x) * shiftN w n m x +
            (p * shiftN w n m x - q * shiftM w n m x) *
              (shiftNM u n m x - shiftM u n m x - p) := by
          ring
      _ = (p - q + shiftM u n m x - shiftN u n m x) *
            (p * shiftN w n m x + w n m x * (shiftNM u n m x - shiftM u n m x - p)) := by
          rw [hbrel]
          ring
  rw [hnum2, hbrel, mul_div_mul_left _ _ hpq_fac, hdwm]
  have hwm' : shiftM w n m x ≠ 0 := hwm
  field_simp [hwm', hw0]
  ring

/-- **D\Delta^2 SKP equation (`\eqref{2SKP}`)**: for
`z(n, m, x) = S^{(-1,-1)}(n, m, x) - n / p - m / q - h / r`,
`\frac{1 - \widehat{z}_x}{1 - \widetilde{z}_x} =
\frac{(z - \widehat{z})(\widehat{z} - \widehat{\widetilde{z}})}
{(z - \widetilde{z})(\widetilde{z} - \widehat{\widetilde{z}})}`. -/
theorem semiDiscreteSKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q h₀ r₀ : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K) (hL : IsUnit L)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x))
    (hvn : 1 - cauchyScalar K L M r s (-1) 0 (n + 1) m x ≠ 0)
    (hvnm : 1 - cauchyScalar K L M r s (-1) 0 (n + 1) (m + 1) x ≠ 0)
    (hw0 : 1 - cauchyScalar K L M r s 0 (-1) n m x ≠ 0)
    (hwn : 1 - cauchyScalar K L M r s 0 (-1) (n + 1) m x ≠ 0) :
    let z : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s (-1) (-1) a b t - (a : ℂ) / p - (b : ℂ) / q - h₀ / r₀
    (1 - deriv (fun t ↦ shiftM z n m t) x) / (1 - deriv (fun t ↦ shiftN z n m t) x) =
      ((z n m x - shiftM z n m x) * (shiftM z n m x - shiftNM z n m x)) /
        ((z n m x - shiftN z n m x) * (shiftN z n m x - shiftNM z n m x)) := by
  intro z
  set v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
  set w : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t
  have hKm1 : (-1 : ℤ) + 1 = 0 := rfl
  have hzx : ∀ a b, IsUnit (1 + M a b x) →
      1 - deriv (fun t ↦ z a b t) x = v a b x * w a b x := by
    intro a b hMab
    have hS := hasDerivAt_cauchyScalar_base (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrx hsx (Or.inr hK) (Or.inr hL) hMab
    rw [hKm1] at hS
    have hz_deriv : HasDerivAt (fun t ↦ z a b t)
        (cauchyScalar K L M r s (-1) 0 a b x + cauchyScalar K L M r s 0 (-1) a b x -
          cauchyScalar K L M r s 0 (-1) a b x * cauchyScalar K L M r s (-1) 0 a b x) x := by
      simpa [z] using ((hS.sub_const ((a : ℂ) / p)).sub_const ((b : ℂ) / q)).sub_const (h₀ / r₀)
    rw [hz_deriv.deriv]
    dsimp [v, w]
    ring
  have hpz : ∀ a b, IsUnit (1 + M a b x) → IsUnit (1 + shiftN M a b x) →
      p * (z a b x - shiftN z a b x) = shiftN v a b x * w a b x := by
    intro a b hMab hMnab
    have hS := shiftN_cauchyScalar_base (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrn hsn (Or.inr hK) (Or.inr hL) hMab hMnab
    rw [hKm1] at hS
    rw [shiftN_apply, shiftN_apply] at hS
    have hzdiff : z a b x - shiftN z a b x =
        cauchyScalar K L M r s (-1) (-1) a b x -
          cauchyScalar K L M r s (-1) (-1) (a + 1) b x + 1 / p := by
      simp only [z, shiftN_apply, Int.cast_add, Int.cast_one]
      ring
    have hprod : p * (cauchyScalar K L M r s (-1) (-1) a b x -
          cauchyScalar K L M r s (-1) (-1) (a + 1) b x) + 1 =
        (1 - cauchyScalar K L M r s (-1) 0 (a + 1) b x) *
          (1 - cauchyScalar K L M r s 0 (-1) a b x) := by
      linear_combination -hS
    rw [hzdiff, mul_add, mul_one_div_cancel hp]
    exact hprod
  have hqz : ∀ a b, IsUnit (1 + M a b x) → IsUnit (1 + shiftM M a b x) →
      q * (z a b x - shiftM z a b x) = shiftM v a b x * w a b x := by
    intro a b hMab hMmab
    have hS := shiftM_cauchyScalar_base (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrm hsm (Or.inr hK) (Or.inr hL) hMab hMmab
    rw [hKm1] at hS
    rw [shiftM_apply, shiftM_apply] at hS
    have hzdiff : z a b x - shiftM z a b x =
        cauchyScalar K L M r s (-1) (-1) a b x -
          cauchyScalar K L M r s (-1) (-1) a (b + 1) x + 1 / q := by
      simp only [z, shiftM_apply, Int.cast_add, Int.cast_one]
      ring
    have hprod : q * (cauchyScalar K L M r s (-1) (-1) a b x -
          cauchyScalar K L M r s (-1) (-1) a (b + 1) x) + 1 =
        (1 - cauchyScalar K L M r s (-1) 0 a (b + 1) x) *
          (1 - cauchyScalar K L M r s 0 (-1) a b x) := by
      linear_combination -hS
    rw [hzdiff, mul_add, mul_one_div_cancel hq]
    exact hprod
  have hzm_deriv : 1 - deriv (fun t ↦ shiftM z n m t) x = shiftM v n m x * shiftM w n m x :=
    hzx n (m + 1) hMm
  have hzn_deriv : 1 - deriv (fun t ↦ shiftN z n m t) x = shiftN v n m x * shiftN w n m x :=
    hzx (n + 1) m hMn
  have hq0 : q * (z n m x - shiftM z n m x) = shiftM v n m x * w n m x := hqz n m hM hMm
  have hpm : p * (shiftM z n m x - shiftNM z n m x) = shiftNM v n m x * shiftM w n m x :=
    hpz n (m + 1) hMm (by simpa only [shiftN_apply, shiftNM_apply] using hMnm)
  have hp0 : p * (z n m x - shiftN z n m x) = shiftN v n m x * w n m x := hpz n m hM hMn
  have hqn : q * (shiftN z n m x - shiftNM z n m x) = shiftNM v n m x * shiftN w n m x :=
    hqz (n + 1) m hMn (by simpa only [shiftM_apply, shiftNM_apply] using hMnm)
  have hpq0 : p * q ≠ 0 := mul_ne_zero hp hq
  rw [hzm_deriv, hzn_deriv]
  calc (shiftM v n m x * shiftM w n m x) / (shiftN v n m x * shiftN w n m x)
      = ((shiftM v n m x * w n m x) * (shiftNM v n m x * shiftM w n m x)) /
          ((shiftN v n m x * w n m x) * (shiftNM v n m x * shiftN w n m x)) := by
        dsimp [v, w]
        field_simp [hvn, hvnm, hw0, hwn]
    _ = ((q * (z n m x - shiftM z n m x)) * (p * (shiftM z n m x - shiftNM z n m x))) /
          ((p * (z n m x - shiftN z n m x)) * (q * (shiftN z n m x - shiftNM z n m x))) := by
        rw [hq0, hpm, hp0, hqn]
    _ = (p * q * ((z n m x - shiftM z n m x) * (shiftM z n m x - shiftNM z n m x))) /
          (p * q * ((z n m x - shiftN z n m x) * (shiftN z n m x - shiftNM z n m x))) := by
        ring
    _ = ((z n m x - shiftM z n m x) * (shiftM z n m x - shiftNM z n m x)) /
          ((z n m x - shiftN z n m x) * (shiftN z n m x - shiftNM z n m x)) :=
        mul_div_mul_left _ _ hpq0

end SemiDiscretePMKPAndSKP

/-! ### 3. Bilinear D\Delta^2 KP system (`\eqref{B-DKP-1}`, `\eqref{B-DKP}`) -/

section BilinearSemiDiscreteKP

private theorem shift_cauchyTau_prod {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {n m n' m' : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x)) :
    cauchyTau M n' m' x =
      cauchyTau M n m x * (1 + s n' m' x ⬝ᵥ cauchyAuxU K M r 0 n m x) := by
  rw [cauchyTau_def, cauchyTau_def, hMshift, ← add_assoc, det_add_vecMulVec_of_isUnit _ _ hM,
    cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]

private theorem shift_cauchyTau_V_prod {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    {n m n' m' : ℤ} {x : ℝ}
    (hM' : IsUnit (1 + M n' m' x))
    (hKp : IsUnit (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x))
    (hrshift : r n' m' x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x) :
    cauchyTau M n m x = cauchyTau M n' m' x * cauchyV K L M r s p n' m' x := by
  have hKpdet : IsUnit (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hKp
  have hsplit : 1 + M n m x = (1 + M n' m' x) + vecMulVec (-r n m x) (s n' m' x) := by
    ext i j
    simp [hMshift]
    ring
  have hr_inv : r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K)⁻¹ *ᵥ r n' m' x := by
    rw [hrshift, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hKpdet, Matrix.one_mulVec]
  have hw0 : s n' m' x ᵥ* (1 + M n' m' x)⁻¹ = cauchyAuxW L M s 0 n' m' x := by
    rw [cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]
  rw [cauchyTau_def, cauchyTau_def, hsplit, det_add_vecMulVec_of_isUnit _ _ hM',
    Matrix.mulVec_neg, dotProduct_neg, ← sub_eq_add_neg, Matrix.dotProduct_mulVec,
    hw0, hr_inv, ← cauchyV_def]

/-- Forward `n`-shift tau identity:
`\widetilde{\tau} / \tau = Y(-p) = 1 / \widetilde{V}(p)`. -/
theorem shiftN_cauchyTau_div {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hLp : IsUnit ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L))
    (hKp : IsUnit (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K)) :
    shiftN (cauchyTau M) n m x / cauchyTau M n m x = cauchyY K L M r s (-p) n m x ∧
      cauchyY K L M r s (-p) n m x = (shiftN (cauchyV K L M r s p) n m x)⁻¹ := by
  have hMshift := shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x
  have htau0 : cauchyTau M n m x ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hM).ne_zero
  have hLpdet : IsUnit ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hLp
  have hsn_inv : shiftN s n m x =
      -(s n m x ᵥ* ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹) := by
    have hneg : p • (1 : Matrix (Fin N) (Fin N) ℂ) - L =
        -((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L) := by
      rw [neg_add, ← neg_smul, neg_neg, sub_eq_add_neg]
    have h1 : -(shiftN s n m x ᵥ* ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)) = s n m x := by
      rw [← hsn n m x, hneg, Matrix.vecMul_neg]
    have h2 : shiftN s n m x ᵥ* ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L) = -s n m x :=
      neg_eq_iff_eq_neg.mp h1
    calc shiftN s n m x
        = (shiftN s n m x ᵥ* ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)) ᵥ*
            ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hLpdet, Matrix.vecMul_one]
      _ = (-s n m x) ᵥ* ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹ := by rw [h2]
      _ = -(s n m x ᵥ* ((-p) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹) := Matrix.neg_vecMul _ _
  have hprod1 : shiftN (cauchyTau M) n m x =
      cauchyTau M n m x * cauchyY K L M r s (-p) n m x := by
    have h0 := shift_cauchyTau_prod (K := K) hM hMshift
    change shiftN (cauchyTau M) n m x =
      cauchyTau M n m x * (1 + shiftN s n m x ⬝ᵥ cauchyAuxU K M r 0 n m x) at h0
    rw [hsn_inv, neg_dotProduct, ← sub_eq_add_neg, ← cauchyY_def] at h0
    exact h0
  have hprod2 : cauchyTau M n m x =
      shiftN (cauchyTau M) n m x * shiftN (cauchyV K L M r s p) n m x :=
    shift_cauchyTau_V_prod hMn hKp hMshift (hrn n m x)
  have hYeq : cauchyTau M n m x =
      cauchyTau M n m x * (cauchyY K L M r s (-p) n m x * shiftN (cauchyV K L M r s p) n m x) := by
    calc cauchyTau M n m x
        = shiftN (cauchyTau M) n m x * shiftN (cauchyV K L M r s p) n m x := hprod2
      _ = (cauchyTau M n m x * cauchyY K L M r s (-p) n m x) *
            shiftN (cauchyV K L M r s p) n m x := by rw [hprod1]
      _ = cauchyTau M n m x *
            (cauchyY K L M r s (-p) n m x * shiftN (cauchyV K L M r s p) n m x) := by ring
  have hYV1 : cauchyY K L M r s (-p) n m x * shiftN (cauchyV K L M r s p) n m x = 1 :=
    mul_left_cancel₀ htau0 (hYeq.symm.trans (mul_one _).symm)
  refine ⟨?_, eq_inv_of_mul_eq_one_left hYV1⟩
  rw [hprod1, mul_div_cancel_left₀ _ htau0]

/-- Forward `m`-shift tau identity:
`\widehat{\tau} / \tau = Y(-q) = 1 / \widehat{V}(q)`. -/
theorem shiftM_cauchyTau_div {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMm : IsUnit (1 + shiftM M n m x))
    (hLq : IsUnit ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L))
    (hKq : IsUnit (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K)) :
    shiftM (cauchyTau M) n m x / cauchyTau M n m x = cauchyY K L M r s (-q) n m x ∧
      cauchyY K L M r s (-q) n m x = (shiftM (cauchyV K L M r s q) n m x)⁻¹ := by
  have hMshift := shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x
  have htau0 : cauchyTau M n m x ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hM).ne_zero
  have hLqdet : IsUnit ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hLq
  have hsm_inv : shiftM s n m x =
      -(s n m x ᵥ* ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹) := by
    have hneg : q • (1 : Matrix (Fin N) (Fin N) ℂ) - L =
        -((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L) := by
      rw [neg_add, ← neg_smul, neg_neg, sub_eq_add_neg]
    have h1 : -(shiftM s n m x ᵥ* ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)) = s n m x := by
      rw [← hsm n m x, hneg, Matrix.vecMul_neg]
    have h2 : shiftM s n m x ᵥ* ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L) = -s n m x :=
      neg_eq_iff_eq_neg.mp h1
    calc shiftM s n m x
        = (shiftM s n m x ᵥ* ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)) ᵥ*
            ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hLqdet, Matrix.vecMul_one]
      _ = (-s n m x) ᵥ* ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹ := by rw [h2]
      _ = -(s n m x ᵥ* ((-q) • (1 : Matrix (Fin N) (Fin N) ℂ) + L)⁻¹) := Matrix.neg_vecMul _ _
  have hprod1 : shiftM (cauchyTau M) n m x =
      cauchyTau M n m x * cauchyY K L M r s (-q) n m x := by
    have h0 := shift_cauchyTau_prod (K := K) hM hMshift
    change shiftM (cauchyTau M) n m x =
      cauchyTau M n m x * (1 + shiftM s n m x ⬝ᵥ cauchyAuxU K M r 0 n m x) at h0
    rw [hsm_inv, neg_dotProduct, ← sub_eq_add_neg, ← cauchyY_def] at h0
    exact h0
  have hprod2 : cauchyTau M n m x =
      shiftM (cauchyTau M) n m x * shiftM (cauchyV K L M r s q) n m x :=
    shift_cauchyTau_V_prod hMm hKq hMshift (hrm n m x)
  have hYeq : cauchyTau M n m x =
      cauchyTau M n m x * (cauchyY K L M r s (-q) n m x * shiftM (cauchyV K L M r s q) n m x) := by
    calc cauchyTau M n m x
        = shiftM (cauchyTau M) n m x * shiftM (cauchyV K L M r s q) n m x := hprod2
      _ = (cauchyTau M n m x * cauchyY K L M r s (-q) n m x) *
            shiftM (cauchyV K L M r s q) n m x := by rw [hprod1]
      _ = cauchyTau M n m x *
            (cauchyY K L M r s (-q) n m x * shiftM (cauchyV K L M r s q) n m x) := by ring
  have hYV1 : cauchyY K L M r s (-q) n m x * shiftM (cauchyV K L M r s q) n m x = 1 :=
    mul_left_cancel₀ htau0 (hYeq.symm.trans (mul_one _).symm)
  refine ⟨?_, eq_inv_of_mul_eq_one_left hYV1⟩
  rw [hprod1, mul_div_cancel_left₀ _ htau0]

/-- Continuous `x`-derivative of `\tau`: `\tau_x = \tau u`. -/
theorem hasDerivAt_cauchyTau {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) :
    HasDerivAt (fun t ↦ cauchyTau M n m t)
      (cauchyTau M n m x * cauchyScalar K L M r s 0 0 n m x) x := by
  have h1M : ∀ a b, HasDerivAt (fun t ↦ (1 + M n m t) a b)
      (vecMulVec (r n m x) (s n m x) a b) x := by
    intro a b
    exact ((hasDerivAt_const x ((1 : Matrix (Fin N) (Fin N) ℂ) a b)).add
      (hasDerivAt_cauchyMatrix_base hKL hSylv hrx hsx n m x a b)).congr_deriv (zero_add _)
  have hdet := hasDerivAt_matrix_det_of_isUnit h1M hM
  refine hdet.congr_deriv ?_
  rw [Matrix.mul_vecMulVec, trace_vecMulVec, cauchyTau_def, cauchyScalar_def,
    zpow_zero, zpow_zero, Matrix.vecMul_one, Matrix.one_mulVec]

/-- **Bilinear D\Delta^2 KP equation (`\eqref{B-DKP-1}`, repaired)**:
`(p - q)(\widehat{\widetilde{\tau}} \tau - \widetilde{\tau} \widehat{\tau}) +
\widehat{\tau} \widetilde{\tau}_x - \widetilde{\tau} \widehat{\tau}_x = 0`. -/
theorem bilinearSemiDiscreteKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) :
    let tau := cauchyTau M
    (p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x = 0 := by
  intro tau
  set u := cauchyScalar K L M r s 0 0
  set u0 := cauchyAuxU K M r 0
  have hdtn := (hasDerivAt_cauchyTau (n := n + 1) (m := m) hKL hSylv hrx hsx hMn).deriv
  have hdtm := (hasDerivAt_cauchyTau (n := n) (m := m + 1) hKL hSylv hrx hsx hMm).deriv
  have hMn_shift := shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x
  have hMm_shift := shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x
  have hMnm_shift : shiftNM M n m x =
      shiftM M n m x + vecMulVec (shiftM r n m x) (shiftNM s n m x) := by
    simpa only [shiftNM_apply, shiftN_apply, shiftM_apply] using
      shiftN_cauchyMatrix_base hKL hSylv hrn hsn n (m + 1) x
  have htn : shiftN tau n m x = tau n m x * (1 + shiftN s n m x ⬝ᵥ u0 n m x) :=
    shift_cauchyTau_prod hM hMn_shift
  have htm : shiftM tau n m x = tau n m x * (1 + shiftM s n m x ⬝ᵥ u0 n m x) :=
    shift_cauchyTau_prod hM hMm_shift
  have htnm : shiftNM tau n m x =
      shiftM tau n m x * (1 + shiftNM s n m x ⬝ᵥ shiftM u0 n m x) :=
    shift_cauchyTau_prod hMm hMnm_shift
  have hpq_s : (p - q) • shiftNM s n m x = shiftM s n m x - shiftN s n m x := by
    have hs1 : p • shiftNM s n m x - shiftNM s n m x ᵥ* L = shiftM s n m x := by
      have h0 := hsn n (m + 1) x
      simpa only [shiftNM_apply, shiftN_apply, shiftM_apply, Matrix.vecMul_sub,
        Matrix.vecMul_smul, Matrix.vecMul_one] using h0
    have hs2 : q • shiftNM s n m x - shiftNM s n m x ᵥ* L = shiftN s n m x := by
      have h0 := hsm (n + 1) m x
      simpa only [shiftNM_apply, shiftN_apply, shiftM_apply, Matrix.vecMul_sub,
        Matrix.vecMul_smul, Matrix.vecMul_one] using h0
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination hs1 - hs2)
  have hun : shiftN u0 n m x =
      p • u0 n m x + cauchyAuxU K M r 1 n m x - shiftN u n m x • u0 n m x :=
    shiftN_cauchyAuxU_base (i := 0) hKL hSylv hrn hsn (Or.inl le_rfl) hM hMn
  have hum : shiftM u0 n m x =
      q • u0 n m x + cauchyAuxU K M r 1 n m x - shiftM u n m x • u0 n m x :=
    shiftM_cauchyAuxU_base (i := 0) hKL hSylv hrm hsm (Or.inl le_rfl) hM hMm
  have hum_sub : shiftM u0 n m x =
      shiftN u0 n m x + (q - p + shiftN u n m x - shiftM u n m x) • u0 n m x := by
    rw [hum, hun]
    ext a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsu_n : shiftN s n m x ⬝ᵥ shiftN u0 n m x = shiftN u n m x := by
    simpa only [u, u0, shiftN_apply] using (cauchyScalar_zero_right K L M r s 0 (n + 1) m x).symm
  have hsu_m : shiftM s n m x ⬝ᵥ shiftM u0 n m x = shiftM u n m x := by
    simpa only [u, u0, shiftM_apply] using (cauchyScalar_zero_right K L M r s 0 n (m + 1) x).symm
  have hpq_tau : (p - q) * shiftNM tau n m x * tau n m x =
      (p - q) * shiftN tau n m x * shiftM tau n m x +
        (shiftM u n m x - shiftN u n m x) * shiftN tau n m x * shiftM tau n m x := by
    calc (p - q) * shiftNM tau n m x * tau n m x
        = shiftM tau n m x * tau n m x *
            ((p - q) + ((p - q) • shiftNM s n m x) ⬝ᵥ shiftM u0 n m x) := by
          rw [htnm, dotProduct_smul_left'']
          ring
      _ = shiftM tau n m x * tau n m x *
            ((p - q) + (shiftM s n m x - shiftN s n m x) ⬝ᵥ shiftM u0 n m x) := by
          rw [hpq_s]
      _ = shiftM tau n m x * tau n m x *
            ((p - q) + shiftM u n m x - shiftN s n m x ⬝ᵥ
              (shiftN u0 n m x + (q - p + shiftN u n m x - shiftM u n m x) • u0 n m x)) := by
          rw [sub_dotProduct, hsu_m, hum_sub]
          ring
      _ = shiftM tau n m x * (p - q + shiftM u n m x - shiftN u n m x) *
            (tau n m x * (1 + shiftN s n m x ⬝ᵥ u0 n m x)) := by
          rw [dotProduct_add, hsu_n, dotProduct_smul_right''']
          ring
      _ = shiftM tau n m x * (p - q + shiftM u n m x - shiftN u n m x) * shiftN tau n m x := by
          rw [← htn]
      _ = (p - q) * shiftN tau n m x * shiftM tau n m x +
            (shiftM u n m x - shiftN u n m x) * shiftN tau n m x * shiftM tau n m x := by
          ring
  change (p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
    shiftM tau n m x * deriv (fun t ↦ tau (n + 1) m t) x -
    shiftN tau n m x * deriv (fun t ↦ tau n (m + 1) t) x = 0
  rw [hdtn, hdtm]
  dsimp [tau, u] at hpq_tau ⊢
  linear_combination hpq_tau

/-- **Normalized Bilinear D\Delta^2 KP equation (`\eqref{B-DKP}`, repaired under polynomial
gauge)**: under `\tau_{\mathrm{norm}}(n, m, x) = (p - q)^{m n + m + n} \tau(n, m, x)` (`p \neq q`),
`\widehat{\widetilde{\tau}}_{\mathrm{norm}} \tau_{\mathrm{norm}} -
(p - q) \widetilde{\tau}_{\mathrm{norm}} \widehat{\tau}_{\mathrm{norm}} +
\widehat{\tau}_{\mathrm{norm}} \widetilde{\tau}_{\mathrm{norm},x} -
\widetilde{\tau}_{\mathrm{norm}} \widehat{\tau}_{\mathrm{norm},x} = 0`. -/
theorem bilinearSemiDiscreteKP_normalized_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ} (hpq : p ≠ q)
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) :
    let tauNorm : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      (p - q) ^ (b * a + b + a) * cauchyTau M a b t
    shiftNM tauNorm n m x * tauNorm n m x -
      (p - q) * shiftN tauNorm n m x * shiftM tauNorm n m x +
      shiftM tauNorm n m x * deriv (fun t ↦ shiftN tauNorm n m t) x -
      shiftN tauNorm n m x * deriv (fun t ↦ shiftM tauNorm n m t) x = 0 := by
  intro tauNorm
  have hpq0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hbilin := bilinearSemiDiscreteKP_eq hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm
  have hdtn := hasDerivAt_cauchyTau (n := n + 1) (m := m) hKL hSylv hrx hsx hMn
  have hdtm := hasDerivAt_cauchyTau (n := n) (m := m + 1) hKL hSylv hrx hsx hMm
  have hdn_norm : deriv (fun t ↦ shiftN tauNorm n m t) x =
      (p - q) ^ (m * (n + 1) + m + (n + 1)) * deriv (fun t ↦ shiftN (cauchyTau M) n m t) x := by
    change deriv (fun t ↦ (p - q) ^ (m * (n + 1) + m + (n + 1)) * cauchyTau M (n + 1) m t) x = _
    rw [deriv_const_mul _ hdtn.differentiableAt]
    rfl
  have hdm_norm : deriv (fun t ↦ shiftM tauNorm n m t) x =
      (p - q) ^ ((m + 1) * n + (m + 1) + n) * deriv (fun t ↦ shiftM (cauchyTau M) n m t) x := by
    change deriv (fun t ↦ (p - q) ^ ((m + 1) * n + (m + 1) + n) * cauchyTau M n (m + 1) t) x = _
    rw [deriv_const_mul _ hdtm.differentiableAt]
    rfl
  have hexp1 : (p - q) ^ ((m + 1) * (n + 1) + (m + 1) + (n + 1)) *
      (p - q) ^ (m * n + m + n) =
      (p - q) * ((p - q) ^ (m * (n + 1) + m + (n + 1)) *
        (p - q) ^ ((m + 1) * n + (m + 1) + n)) := by
    rw [← zpow_add₀ hpq0, ← zpow_add₀ hpq0, ← zpow_one_add₀ hpq0]
    congr 1
    ring
  dsimp [tauNorm] at hdn_norm hdm_norm ⊢
  rw [hdn_norm, hdm_norm]
  calc (p - q) ^ ((m + 1) * (n + 1) + (m + 1) + (n + 1)) *
        cauchyTau M (n + 1) (m + 1) x * ((p - q) ^ (m * n + m + n) * cauchyTau M n m x) -
      (p - q) * ((p - q) ^ (m * (n + 1) + m + (n + 1)) * cauchyTau M (n + 1) m x) *
        ((p - q) ^ ((m + 1) * n + (m + 1) + n) * cauchyTau M n (m + 1) x) +
      (p - q) ^ ((m + 1) * n + (m + 1) + n) * cauchyTau M n (m + 1) x *
        ((p - q) ^ (m * (n + 1) + m + (n + 1)) *
          deriv (fun t ↦ cauchyTau M (n + 1) m t) x) -
      (p - q) ^ (m * (n + 1) + m + (n + 1)) * cauchyTau M (n + 1) m x *
        ((p - q) ^ ((m + 1) * n + (m + 1) + n) *
          deriv (fun t ↦ cauchyTau M n (m + 1) t) x)
      = ((p - q) ^ (m * (n + 1) + m + (n + 1)) *
          (p - q) ^ ((m + 1) * n + (m + 1) + n)) *
        ((p - q) * (shiftNM (cauchyTau M) n m x * cauchyTau M n m x -
          shiftN (cauchyTau M) n m x * shiftM (cauchyTau M) n m x) +
          shiftM (cauchyTau M) n m x * deriv (fun t ↦ shiftN (cauchyTau M) n m t) x -
          shiftN (cauchyTau M) n m x * deriv (fun t ↦ shiftM (cauchyTau M) n m t) x) := by
        rw [mul_mul_mul_comm _ (cauchyTau M (n + 1) (m + 1) x), hexp1]
        simp only [shiftNM_apply, shiftN_apply, shiftM_apply]
        ring
    _ = 0 := by rw [hbilin, mul_zero]

/-- **Gauge-Normalized Bilinear D\Delta^2 KP equation (`\eqref{B-DKP}`)**: under
`\tau_{\mathrm{gauge}}(n, m, x) = \exp((m - n)(p - q) x / 2) (p - q)^{m n + m + n} \tau(n, m, x)`,
`\widehat{\widetilde{\tau}}_{\mathrm{gauge}} \tau_{\mathrm{gauge}} +
\widehat{\tau}_{\mathrm{gauge}} \widetilde{\tau}_{\mathrm{gauge},x} -
\widetilde{\tau}_{\mathrm{gauge}} \widehat{\tau}_{\mathrm{gauge},x} = 0`. -/
theorem bilinearSemiDiscreteKP_gaugeNormalized_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ} (hpq : p ≠ q)
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) :
    let tauGauge : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      Complex.exp (((b : ℂ) - (a : ℂ)) * (p - q) / 2 * (t : ℂ)) *
        ((p - q) ^ (b * a + b + a) * cauchyTau M a b t)
    shiftNM tauGauge n m x * tauGauge n m x +
      shiftM tauGauge n m x * deriv (fun t ↦ shiftN tauGauge n m t) x -
      shiftN tauGauge n m x * deriv (fun t ↦ shiftM tauGauge n m t) x = 0 := by
  intro tauGauge
  set tauNorm : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
    (p - q) ^ (b * a + b + a) * cauchyTau M a b t
  have hnorm := bilinearSemiDiscreteKP_normalized_eq hpq hKL hSylv hrn hrm hrx hsn hsm hsx
    hM hMn hMm
  have hdtn := (hasDerivAt_cauchyTau (n := n + 1) (m := m) hKL hSylv hrx hsx hMn).const_mul
    ((p - q) ^ (m * (n + 1) + m + (n + 1)))
  have hdtm := (hasDerivAt_cauchyTau (n := n) (m := m + 1) hKL hSylv hrx hsx hMm).const_mul
    ((p - q) ^ ((m + 1) * n + (m + 1) + n))
  have hexp_deriv : ∀ c : ℂ, HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)))
      (Complex.exp (c * (x : ℂ)) * c) x := fun c ↦
    (Complex.hasDerivAt_exp (c * (x : ℂ))).comp x
      (((hasDerivAt_id x).ofReal_comp.const_mul c).congr_deriv (mul_one c))
  set cn : ℂ := ((m : ℂ) - ((n + 1 : ℤ) : ℂ)) * (p - q) / 2
  set cm : ℂ := (((m + 1 : ℤ) : ℂ) - (n : ℂ)) * (p - q) / 2
  have hdn_gauge : deriv (fun t ↦ shiftN tauGauge n m t) x =
      Complex.exp (cn * (x : ℂ)) *
        (deriv (fun t ↦ shiftN tauNorm n m t) x + cn * shiftN tauNorm n m x) := by
    have hprod : HasDerivAt (fun t ↦ shiftN tauGauge n m t)
        (Complex.exp (cn * (x : ℂ)) * cn *
          ((p - q) ^ (m * (n + 1) + m + (n + 1)) * cauchyTau M (n + 1) m x) +
          Complex.exp (cn * (x : ℂ)) *
            ((p - q) ^ (m * (n + 1) + m + (n + 1)) *
              (cauchyTau M (n + 1) m x * cauchyScalar K L M r s 0 0 (n + 1) m x))) x :=
      (hexp_deriv cn).mul hdtn
    have hdtn_eq : deriv (fun t ↦ shiftN tauNorm n m t) x =
        (p - q) ^ (m * (n + 1) + m + (n + 1)) *
          (cauchyTau M (n + 1) m x * cauchyScalar K L M r s 0 0 (n + 1) m x) := hdtn.deriv
    rw [hprod.deriv, hdtn_eq]
    change Complex.exp (cn * (x : ℂ)) * cn * shiftN tauNorm n m x +
      Complex.exp (cn * (x : ℂ)) * _ = _
    ring
  have hdm_gauge : deriv (fun t ↦ shiftM tauGauge n m t) x =
      Complex.exp (cm * (x : ℂ)) *
        (deriv (fun t ↦ shiftM tauNorm n m t) x + cm * shiftM tauNorm n m x) := by
    have hprod : HasDerivAt (fun t ↦ shiftM tauGauge n m t)
        (Complex.exp (cm * (x : ℂ)) * cm *
          ((p - q) ^ ((m + 1) * n + (m + 1) + n) * cauchyTau M n (m + 1) x) +
          Complex.exp (cm * (x : ℂ)) *
            ((p - q) ^ ((m + 1) * n + (m + 1) + n) *
              (cauchyTau M n (m + 1) x * cauchyScalar K L M r s 0 0 n (m + 1) x))) x :=
      (hexp_deriv cm).mul hdtm
    have hdtm_eq : deriv (fun t ↦ shiftM tauNorm n m t) x =
        (p - q) ^ ((m + 1) * n + (m + 1) + n) *
          (cauchyTau M n (m + 1) x * cauchyScalar K L M r s 0 0 n (m + 1) x) := hdtm.deriv
    rw [hprod.deriv, hdtm_eq]
    change Complex.exp (cm * (x : ℂ)) * cm * shiftM tauNorm n m x +
      Complex.exp (cm * (x : ℂ)) * _ = _
    ring
  have hexp_eq : Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) * (p - q) / 2 * (x : ℂ)) *
      Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ)) =
      Complex.exp (cm * (x : ℂ)) * Complex.exp (cn * (x : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [cn, cm, Int.cast_add, Int.cast_one]
    ring
  have hcnm : cm - cn = p - q := by
    simp only [cn, cm, Int.cast_add, Int.cast_one]
    ring
  have hg1 : shiftNM tauGauge n m x * tauGauge n m x =
      Complex.exp (cm * (x : ℂ)) * Complex.exp (cn * (x : ℂ)) *
        (shiftNM tauNorm n m x * tauNorm n m x) := by
    change Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) * (p - q) / 2 * (x : ℂ)) *
        shiftNM tauNorm n m x *
        (Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ)) * tauNorm n m x) = _
    calc Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) * (p - q) / 2 * (x : ℂ)) *
          shiftNM tauNorm n m x *
          (Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ)) * tauNorm n m x)
        = (Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) * (p - q) / 2 * (x : ℂ)) *
            Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ))) *
            (shiftNM tauNorm n m x * tauNorm n m x) := by ring
      _ = Complex.exp (cm * (x : ℂ)) * Complex.exp (cn * (x : ℂ)) *
            (shiftNM tauNorm n m x * tauNorm n m x) := by rw [hexp_eq]
  have hg2 : shiftM tauGauge n m x * deriv (fun t ↦ shiftN tauGauge n m t) x -
      shiftN tauGauge n m x * deriv (fun t ↦ shiftM tauGauge n m t) x =
      Complex.exp (cm * (x : ℂ)) * Complex.exp (cn * (x : ℂ)) *
        (shiftM tauNorm n m x * deriv (fun t ↦ shiftN tauNorm n m t) x -
          shiftN tauNorm n m x * deriv (fun t ↦ shiftM tauNorm n m t) x -
          (cm - cn) * shiftN tauNorm n m x * shiftM tauNorm n m x) := by
    rw [hdn_gauge, hdm_gauge]
    change Complex.exp (cm * (x : ℂ)) * shiftM tauNorm n m x *
        (Complex.exp (cn * (x : ℂ)) *
          (deriv (fun t ↦ shiftN tauNorm n m t) x + cn * shiftN tauNorm n m x)) -
      Complex.exp (cn * (x : ℂ)) * shiftN tauNorm n m x *
        (Complex.exp (cm * (x : ℂ)) *
          (deriv (fun t ↦ shiftM tauNorm n m t) x + cm * shiftM tauNorm n m x)) = _
    ring
  rw [add_sub_assoc, hg1, hg2, hcnm, ← mul_add]
  have hsum : shiftNM tauNorm n m x * tauNorm n m x +
      (shiftM tauNorm n m x * deriv (fun t ↦ shiftN tauNorm n m t) x -
        shiftN tauNorm n m x * deriv (fun t ↦ shiftM tauNorm n m t) x -
        (p - q) * shiftN tauNorm n m x * shiftM tauNorm n m x) = 0 := by
    dsimp [tauNorm] at hnorm ⊢
    linear_combination hnorm
  rw [hsum, mul_zero]

end BilinearSemiDiscreteKP

end Papers.arxiv_2406_18101
