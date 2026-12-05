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
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2406_18101.CauchyKernel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-!
# Semi-Discrete KP-Type Systems: Recurrences, pKP, and KP (Section 2.1)

Formalization of Proposition 2.1 and the D\Delta^2 pKP, potential D\Delta^2 KP, and
D\Delta^2 KP equations from Section 2.1 of `arXiv:2406.18101v1`:

1. **Proposition 2.1 (`\label{2pKP-cm-1}`)**: Shift and `x`-derivative relations for the Sylvester
   solution `M`, auxiliary vectors `u^{(i)}`, `w^{(j)}`, and scalar entries `S^{(i,j)}`.
2. **D\Delta^2 pKP and potential D\Delta^2 KP equations (`\eqref{2pKP-1}`, `\eqref{2dkp-1}`)**:
   Closed equations for `u = S^{(0,0)}` and `u_pot = u - p n - q m`.
3. **D\Delta^2 KP equation (`\eqref{2dkp-1==1}`)**: Logarithmic derivative identity for
   `Q = \widehat{u_pot} - \widetilde{u_pot}` (with sign correction recorded in
   `README.md#formalization-notes`).

## Main declarations

* `shiftN_cauchyMatrix_base`, `shiftM_cauchyMatrix_base`, `hasDerivAt_cauchyMatrix_base`:
  shift and derivative laws for `M`.
* `hasDerivAt_cauchyAuxU_base`, `hasDerivAt_cauchyAuxW_base`, `shiftN_cauchyAuxU_base`,
  `shiftN_cauchyAuxW_base`, `shiftM_cauchyAuxU_base`, `shiftM_cauchyAuxW_base`: auxiliary vector
  recurrence relations.
* `hasDerivAt_cauchyScalar_base`, `shiftN_cauchyScalar_base`, `shiftM_cauchyScalar_base`:
  Proposition 2.1 scalar recurrence relations.
* `semiDiscretePKP_hasDerivAt`, `semiDiscretePKP_eq`, `potentialSemiDiscreteKP_hasDerivAt`,
  `potentialSemiDiscreteKP_eq`: D\Delta^2 pKP and potential D\Delta^2 KP equations.
* `semiDiscreteKP_log_hasDerivAt`, `semiDiscreteKP_logDeriv_eq`: D\Delta^2 KP equation.

## Source correspondence

Corresponds to Section `\label{sec-1}` (`\eqref{2dkp-1}`) and Section 2.1 (`\label{2pKP-cm-1}`,
`\eqref{2pKP-r-s}`–`\eqref{2dkp-1==1}`) of `arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Vector algebra helpers -/

section Helpers

private theorem mulVec_vecMulVec_eq' {M N : ℕ} (r : Fin M → ℂ) (s v : Fin N → ℂ) :
    vecMulVec r s *ᵥ v = (s ⬝ᵥ v) • r := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem vecMul_vecMulVec_eq' {M N : ℕ} (w r : Fin M → ℂ) (s : Fin N → ℂ) :
    w ᵥ* vecMulVec r s = (w ⬝ᵥ r) • s := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem dotProduct_smul_left' {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem dotProduct_smul_right'' {N : ℕ} (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem hasDerivAt_const_mulVec' {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {v : ℝ → Fin N → ℂ} {v' : Fin N → ℂ} {x : ℝ}
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' j) x) (i : Fin M) :
    HasDerivAt (fun t ↦ (A *ᵥ v t) i) ((A *ᵥ v') i) x := by
  simp_rw [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hv j).const_mul (A i j)

private theorem hasDerivAt_vecMul_const' {M N : ℕ} {w : ℝ → Fin M → ℂ} {w' : Fin M → ℂ}
    (A : Matrix (Fin M) (Fin N) ℂ) {x : ℝ}
    (hw : ∀ i, HasDerivAt (fun t ↦ w t i) (w' i) x) (j : Fin N) :
    HasDerivAt (fun t ↦ (w t ᵥ* A) j) ((w' ᵥ* A) j) x := by
  simp_rw [vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun i _ ↦ (hw i).mul_const (A i j)

end Helpers

/-! ### 2. Proposition 2.1 (`\label{2pKP-cm-1}`): Sylvester & dispersion relations -/

section Proposition21

private theorem shift_cauchyMatrix_aux {N : ℕ} {K L M M' : Matrix (Fin N) (Fin N) ℂ}
    {r r' s s' : Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : K * M + M * L = vecMulVec r s)
    (hSylv' : K * M' + M' * L = vecMulVec r' s')
    (hr : r' = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r)
    (hs : s' ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s) :
    M' = M + vecMulVec r s' := by
  refine sylvester_unique hKL ?_
  have hKr : K *ᵥ r = r' - p • r := by
    rw [hr, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  have hsL : s' ᵥ* L = p • s' - s := by
    have h1 : p • s' - s' ᵥ* L = s := by
      simpa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] using hs
    calc s' ᵥ* L
        = p • s' - (p • s' - s' ᵥ* L) := (sub_sub_cancel _ _).symm
      _ = p • s' - s := by rw [h1]
  calc K * M' + M' * L
      = vecMulVec r' s' := hSylv'
    _ = vecMulVec r s + vecMulVec (r' - p • r) s' + vecMulVec r (p • s' - s) := by
        ext i j
        simp only [Matrix.add_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ = (K * M + M * L) + K * vecMulVec r s' + vecMulVec r s' * L := by
        rw [hSylv, ← hKr, ← hsL, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    _ = K * (M + vecMulVec r s') + (M + vecMulVec r s') * L := by
        simp only [Matrix.mul_add, Matrix.add_mul]
        abel

/-- Forward `n`-shift of `M` under Proposition 2.1: `\widetilde{M} = M + r \widetilde{s}^T`. -/
theorem shiftN_cauchyMatrix_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (n m : ℤ) (x : ℝ) :
    shiftN M n m x = M n m x + vecMulVec (r n m x) (shiftN s n m x) :=
  shift_cauchyMatrix_aux hKL (hSylv n m x) (hSylv (n + 1) m x) (hrn n m x) (hsn n m x)

/-- Forward `m`-shift of `M` under Proposition 2.1: `\widehat{M} = M + r \widehat{s}^T`. -/
theorem shiftM_cauchyMatrix_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (n m : ℤ) (x : ℝ) :
    shiftM M n m x = M n m x + vecMulVec (r n m x) (shiftM s n m x) :=
  shift_cauchyMatrix_aux hKL (hSylv n m x) (hSylv n (m + 1) x) (hrm n m x) (hsm n m x)

/-- Continuous `x`-derivative of `M` under Proposition 2.1: `M_x = r s^T`. -/
theorem hasDerivAt_cauchyMatrix_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    (n m : ℤ) (x : ℝ) (a b : Fin N) :
    HasDerivAt (fun t ↦ M n m t a b) (vecMulVec (r n m x) (s n m x) a b) x := by
  refine sylvester_hasDerivAt
    (R' := K * vecMulVec (r n m x) (s n m x) + vecMulVec (r n m x) (s n m x) * L)
    hKL (fun t ↦ hSylv n m t) ?_ rfl a b
  intro i j
  refine (hasDerivAt_vecMulVec_entry (u' := fun _ ↦ K *ᵥ r n m x)
    (v' := fun _ ↦ s n m x ᵥ* L) (hrx n m x) (hsx n m x) i j).congr_deriv ?_
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.add_apply]

private theorem hasDerivAt_one_add_cauchyMatrix {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    (n m : ℤ) (x : ℝ) (c d : Fin N) :
    HasDerivAt (fun t ↦ (1 + M n m t) c d) (vecMulVec (r n m x) (s n m x) c d) x := by
  have h1 := (hasDerivAt_const x ((1 : Matrix (Fin N) (Fin N) ℂ) c d)).add
    (hasDerivAt_cauchyMatrix_base hKL hSylv hrx hsx n m x c d)
  exact h1.congr_deriv (zero_add _)

/-- Continuous `x`-derivative of `u^{(i)}` under Proposition 2.1:
`u^{(i)}_x = u^{(i+1)} - S^{(i,0)} u^{(0)}`. -/
theorem hasDerivAt_cauchyAuxU_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K) (hM : IsUnit (1 + M n m x))
    (a : Fin N) :
    HasDerivAt (fun t ↦ cauchyAuxU K M r i n m t a)
      ((cauchyAuxU K M r (i + 1) n m x -
        cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x) a) x := by
  have hInv : ∀ c d, HasDerivAt (fun t ↦ (1 + M n m t)⁻¹ c d)
      ((-(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹) c d) x :=
    fun c d ↦ hasDerivAt_matrix_inv_entry
      (hasDerivAt_one_add_cauchyMatrix hKL hSylv hrx hsx n m x) hM c d
  have hKr : ∀ d, HasDerivAt (fun t ↦ (K ^ i *ᵥ r n m t) d)
      ((K ^ (i + 1) *ᵥ r n m x) d) x := by
    intro d
    refine (hasDerivAt_const_mulVec' (K ^ i) (hrx n m x) d).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, ← zpow_add_one_of_nonneg_or_isUnit hi]
  have hu := hasDerivAt_mulVec_entry
    (A' := fun _ ↦ -(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹)
    (v' := fun _ ↦ K ^ (i + 1) *ᵥ r n m x) hInv hKr a
  have hneg : -(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹ =
      -vecMulVec ((1 + M n m x)⁻¹ *ᵥ r n m x) (s n m x ᵥ* (1 + M n m x)⁻¹) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hu0 : (1 + M n m x)⁻¹ *ᵥ r n m x = cauchyAuxU K M r 0 n m x := by
    rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  have hS0 : (s n m x ᵥ* (1 + M n m x)⁻¹) ⬝ᵥ (K ^ i *ᵥ r n m x) =
      cauchyScalar K L M r s i 0 n m x := by
    rw [cauchyScalar_def, zpow_zero, Matrix.vecMul_one]
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  have hterm1 : (-(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹) *ᵥ
      (K ^ i *ᵥ r n m x) =
      -(cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x) := by
    rw [hneg, Matrix.neg_mulVec, mulVec_vecMulVec_eq', hu0, hS0]
  have hterm2 : (1 + M n m x)⁻¹ *ᵥ (K ^ (i + 1) *ᵥ r n m x) =
      cauchyAuxU K M r (i + 1) n m x := rfl
  have hsum : (-(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹) *ᵥ
      (K ^ i *ᵥ r n m x) + (1 + M n m x)⁻¹ *ᵥ (K ^ (i + 1) *ᵥ r n m x) =
      cauchyAuxU K M r (i + 1) n m x -
        cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x := by
    rw [hterm1, hterm2, neg_add_eq_sub]
  exact hu.congr_deriv (congrFun hsum a)

/-- Continuous `x`-derivative of `w^{(j)}` under Proposition 2.1:
`w^{(j)}_x = w^{(j+1)} - S^{(0,j)} w^{(0)}`. -/
theorem hasDerivAt_cauchyAuxW_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L) (hM : IsUnit (1 + M n m x))
    (b : Fin N) :
    HasDerivAt (fun t ↦ cauchyAuxW L M s j n m t b)
      ((cauchyAuxW L M s (j + 1) n m x -
        cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x) b) x := by
  have hInv : ∀ c d, HasDerivAt (fun t ↦ (1 + M n m t)⁻¹ c d)
      ((-(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹) c d) x :=
    fun c d ↦ hasDerivAt_matrix_inv_entry
      (hasDerivAt_one_add_cauchyMatrix hKL hSylv hrx hsx n m x) hM c d
  have hsL : ∀ c, HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) c)
      ((s n m x ᵥ* L ^ (j + 1)) c) x := by
    intro c
    refine (hasDerivAt_vecMul_const' (L ^ j) (hsx n m x) c).congr_deriv ?_
    rw [Matrix.vecMul_vecMul, ← zpow_one_add_of_nonneg_or_isUnit hj]
  have hw := hasDerivAt_vecMul_entry
    (w' := fun _ ↦ s n m x ᵥ* L ^ (j + 1))
    (A' := fun _ ↦ -(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹)
    hsL hInv b
  have hneg : -(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹ =
      -vecMulVec ((1 + M n m x)⁻¹ *ᵥ r n m x) (s n m x ᵥ* (1 + M n m x)⁻¹) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hw0 : s n m x ᵥ* (1 + M n m x)⁻¹ = cauchyAuxW L M s 0 n m x := by
    rw [cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]
  have hS0 : (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ r n m x) =
      cauchyScalar K L M r s 0 j n m x := by
    rw [cauchyScalar_def, zpow_zero, Matrix.one_mulVec]
  have hterm1 : (s n m x ᵥ* L ^ (j + 1)) ᵥ* (1 + M n m x)⁻¹ =
      cauchyAuxW L M s (j + 1) n m x := rfl
  have hterm2 : (s n m x ᵥ* L ^ j) ᵥ*
      (-(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹) =
      -(cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x) := by
    rw [hneg, Matrix.vecMul_neg, vecMul_vecMulVec_eq', hw0, hS0]
  have hsum : (s n m x ᵥ* L ^ (j + 1)) ᵥ* (1 + M n m x)⁻¹ +
      (s n m x ᵥ* L ^ j) ᵥ*
        (-(1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x) * (1 + M n m x)⁻¹) =
      cauchyAuxW L M s (j + 1) n m x -
        cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x := by
    rw [hterm1, hterm2, ← sub_eq_add_neg]
  exact hw.congr_deriv (congrFun hsum b)

private theorem shift_cauchyAuxU_aux {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    {i n m n' m' : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + M n m x)) (hM' : IsUnit (1 + M n' m' x))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x))
    (hrshift : r n' m' x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x) :
    cauchyAuxU K M r i n' m' x =
      p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x -
        cauchyScalar K L M r s i 0 n' m' x • cauchyAuxU K M r 0 n m x := by
  have hMdet : IsUnit (1 + M n m x).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hKr_shift : K ^ i *ᵥ r n' m' x = p • (K ^ i *ᵥ r n m x) + K ^ (i + 1) *ᵥ r n m x := by
    rw [hrshift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← zpow_add_one_of_nonneg_or_isUnit hi]
  have h1 : (1 + M n' m' x) *ᵥ cauchyAuxU K M r i n' m' x =
      (1 + M n m x) *ᵥ (p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x) := by
    rw [one_add_mulVec_auxU K r hM', Matrix.mulVec_add, Matrix.mulVec_smul,
      one_add_mulVec_auxU K r hM, one_add_mulVec_auxU K r hM, hKr_shift]
  have h2 : (1 + M n m x) *ᵥ cauchyAuxU K M r i n' m' x =
      (1 + M n m x) *ᵥ (p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x) -
        cauchyScalar K L M r s i 0 n' m' x • r n m x := by
    have hsplit : 1 + M n' m' x = (1 + M n m x) + vecMulVec (r n m x) (s n' m' x) := by
      rw [hMshift, add_assoc]
    have h3 : (1 + M n m x) *ᵥ cauchyAuxU K M r i n' m' x +
        vecMulVec (r n m x) (s n' m' x) *ᵥ cauchyAuxU K M r i n' m' x =
        (1 + M n m x) *ᵥ (p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x) := by
      rw [← Matrix.add_mulVec, ← hsplit, h1]
    rw [mulVec_vecMulVec_eq', ← cauchyScalar_zero_right K L M r s i n' m' x] at h3
    exact eq_sub_of_add_eq h3
  have hu0 : (1 + M n m x)⁻¹ *ᵥ r n m x = cauchyAuxU K M r 0 n m x := by
    rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  calc cauchyAuxU K M r i n' m' x
      = (1 + M n m x)⁻¹ *ᵥ ((1 + M n m x) *ᵥ cauchyAuxU K M r i n' m' x) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec]
    _ = (1 + M n m x)⁻¹ *ᵥ
          ((1 + M n m x) *ᵥ (p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x) -
            cauchyScalar K L M r s i 0 n' m' x • r n m x) := by rw [h2]
    _ = (1 + M n m x)⁻¹ *ᵥ
          ((1 + M n m x) *ᵥ (p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x)) -
          (1 + M n m x)⁻¹ *ᵥ (cauchyScalar K L M r s i 0 n' m' x • r n m x) :=
        Matrix.mulVec_sub _ _ _
    _ = p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x -
          cauchyScalar K L M r s i 0 n' m' x • cauchyAuxU K M r 0 n m x := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec,
          Matrix.mulVec_smul, hu0]

private theorem shift_cauchyAuxW_aux {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    {j n m n' m' : ℤ} {x : ℝ}
    (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + M n m x)) (hM' : IsUnit (1 + M n' m' x))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x))
    (hsshift : s n' m' x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x) :
    cauchyAuxW L M s j n m x =
      p • cauchyAuxW L M s j n' m' x - cauchyAuxW L M s (j + 1) n' m' x +
        cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n' m' x := by
  have hMdet : IsUnit (1 + M n m x).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hsplit : 1 + M n' m' x = (1 + M n m x) + vecMulVec (r n m x) (s n' m' x) := by
    rw [hMshift, add_assoc]
  have hsL : p • (s n' m' x ᵥ* L ^ j) - s n' m' x ᵥ* L ^ (j + 1) = s n m x ᵥ* L ^ j := by
    have hpow : L ^ (j + 1) = L * L ^ j := zpow_one_add_of_nonneg_or_isUnit hj
    calc p • (s n' m' x ᵥ* L ^ j) - s n' m' x ᵥ* L ^ (j + 1)
        = p • (s n' m' x ᵥ* L ^ j) - (s n' m' x ᵥ* L) ᵥ* L ^ j := by
          rw [hpow, Matrix.vecMul_vecMul]
      _ = (p • s n' m' x - s n' m' x ᵥ* L) ᵥ* L ^ j := by
          rw [Matrix.sub_vecMul, Matrix.smul_vecMul]
      _ = s n m x ᵥ* L ^ j := by
          have h0 : p • s n' m' x - s n' m' x ᵥ* L = s n m x := by
            simpa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] using hsshift
          rw [h0]
  let wcomb := p • cauchyAuxW L M s j n' m' x - cauchyAuxW L M s (j + 1) n' m' x
  have h1 : wcomb ᵥ* (1 + M n' m' x) = s n m x ᵥ* L ^ j := by
    dsimp [wcomb]
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, auxW_vecMul_one_add L s hM',
      auxW_vecMul_one_add L s hM', hsL]
  have h2 : wcomb ᵥ* (1 + M n m x) =
      s n m x ᵥ* L ^ j - (wcomb ⬝ᵥ r n m x) • s n' m' x := by
    have h3 : wcomb ᵥ* (1 + M n m x) + wcomb ᵥ* vecMulVec (r n m x) (s n' m' x) =
        s n m x ᵥ* L ^ j := by
      rw [← Matrix.vecMul_add, ← hsplit, h1]
    rw [vecMul_vecMulVec_eq'] at h3
    exact eq_sub_of_add_eq h3
  have hdot : wcomb ⬝ᵥ r n m x =
      (1 - cauchyAuxW L M s 0 n' m' x ⬝ᵥ r n m x) * cauchyScalar K L M r s 0 j n m x := by
    have hinvr : (1 + M n' m' x)⁻¹ *ᵥ r n m x =
        (1 - (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x) •
          ((1 + M n m x)⁻¹ *ᵥ r n m x) := by
      simpa [hsplit] using rankOne_inv_mulVec_factor hM (hsplit ▸ hM')
    calc wcomb ⬝ᵥ r n m x
        = (p • ((s n' m' x ᵥ* L ^ j) ᵥ* (1 + M n' m' x)⁻¹) -
            (s n' m' x ᵥ* L ^ (j + 1)) ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x := rfl
      _ = ((s n m x ᵥ* L ^ j) ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x := by
          rw [← Matrix.smul_vecMul, ← Matrix.sub_vecMul, hsL]
      _ = (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n' m' x)⁻¹ *ᵥ r n m x) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 - cauchyAuxW L M s 0 n' m' x ⬝ᵥ r n m x) •
            ((1 + M n m x)⁻¹ *ᵥ r n m x)) := by
          rw [hinvr, cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]
      _ = (1 - cauchyAuxW L M s 0 n' m' x ⬝ᵥ r n m x) *
            ((s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ r n m x)) :=
          dotProduct_smul_right'' _ _ _
      _ = (1 - cauchyAuxW L M s 0 n' m' x ⬝ᵥ r n m x) * cauchyScalar K L M r s 0 j n m x := by
          rw [cauchyScalar_def, zpow_zero, Matrix.one_mulVec]
  have hrk : ((1 - cauchyAuxW L M s 0 n' m' x ⬝ᵥ r n m x) • s n' m' x) ᵥ* (1 + M n m x)⁻¹ =
      cauchyAuxW L M s 0 n' m' x := by
    have hrk0 : ((s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ᵥ* (1 + M n m x)) =
        (1 - (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x) • s n' m' x := by
      simpa [hsplit] using rankOne_vecMul_inv_mul (1 + M n m x) (hsplit ▸ hM')
    have hw0' : s n' m' x ᵥ* (1 + M n' m' x)⁻¹ = cauchyAuxW L M s 0 n' m' x := by
      rw [cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]
    rw [hw0'] at hrk0
    rw [← hrk0, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMdet, Matrix.vecMul_one]
  calc cauchyAuxW L M s j n m x
      = (s n m x ᵥ* L ^ j) ᵥ* (1 + M n m x)⁻¹ := rfl
    _ = (wcomb ᵥ* (1 + M n m x) + (wcomb ⬝ᵥ r n m x) • s n' m' x) ᵥ* (1 + M n m x)⁻¹ := by
        rw [h2, sub_add_cancel]
    _ = (wcomb ᵥ* (1 + M n m x)) ᵥ* (1 + M n m x)⁻¹ +
          ((wcomb ⬝ᵥ r n m x) • s n' m' x) ᵥ* (1 + M n m x)⁻¹ := Matrix.add_vecMul _ _ _
    _ = wcomb + cauchyScalar K L M r s 0 j n m x •
          (((1 - cauchyAuxW L M s 0 n' m' x ⬝ᵥ r n m x) • s n' m' x) ᵥ* (1 + M n m x)⁻¹) := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMdet, Matrix.vecMul_one, hdot,
          mul_comm, ← smul_smul, Matrix.smul_vecMul]
    _ = wcomb + cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n' m' x := by
        rw [hrk]

/-- Forward `n`-shift of `u^{(i)}`:
`\widetilde{u}^{(i)} = p u^{(i)} + u^{(i+1)} - \widetilde{S}^{(i,0)} u^{(0)}`. -/
theorem shiftN_cauchyAuxU_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x)) :
    shiftN (cauchyAuxU K M r i) n m x =
      p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x -
        shiftN (cauchyScalar K L M r s i 0) n m x • cauchyAuxU K M r 0 n m x :=
  shift_cauchyAuxU_aux hi hM hMn (shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x) (hrn n m x)

/-- Forward `n`-shift identity for `w^{(j)}`:
`w^{(j)} = p \widetilde{w}^{(j)} - \widetilde{w}^{(j+1)} + S^{(0,j)} \widetilde{w}^{(0)}`. -/
theorem shiftN_cauchyAuxW_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x)) :
    cauchyAuxW L M s j n m x =
      p • shiftN (cauchyAuxW L M s j) n m x - shiftN (cauchyAuxW L M s (j + 1)) n m x +
        cauchyScalar K L M r s 0 j n m x • shiftN (cauchyAuxW L M s 0) n m x :=
  shift_cauchyAuxW_aux hj hM hMn (shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x) (hsn n m x)

/-- Forward `m`-shift of `u^{(i)}`:
`\widehat{u}^{(i)} = q u^{(i)} + u^{(i+1)} - \widehat{S}^{(i,0)} u^{(0)}`. -/
theorem shiftM_cauchyAuxU_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + M n m x)) (hMm : IsUnit (1 + shiftM M n m x)) :
    shiftM (cauchyAuxU K M r i) n m x =
      q • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x -
        shiftM (cauchyScalar K L M r s i 0) n m x • cauchyAuxU K M r 0 n m x :=
  shift_cauchyAuxU_aux hi hM hMm (shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x) (hrm n m x)

/-- Forward `m`-shift identity for `w^{(j)}`:
`w^{(j)} = q \widehat{w}^{(j)} - \widehat{w}^{(j+1)} + S^{(0,j)} \widehat{w}^{(0)}`. -/
theorem shiftM_cauchyAuxW_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + M n m x)) (hMm : IsUnit (1 + shiftM M n m x)) :
    cauchyAuxW L M s j n m x =
      q • shiftM (cauchyAuxW L M s j) n m x - shiftM (cauchyAuxW L M s (j + 1)) n m x +
        cauchyScalar K L M r s 0 j n m x • shiftM (cauchyAuxW L M s 0) n m x :=
  shift_cauchyAuxW_aux hj hM hMm (shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x) (hsm n m x)

/-- **Proposition 2.1 (`\eqref{2pKP-S-x}`)**: Continuous `x`-evolution of `S^{(i,j)}`:
`S^{(i,j)}_x = S^{(i,j+1)} + S^{(i+1,j)} - S^{(0,j)} S^{(i,0)}`. -/
theorem hasDerivAt_cauchyScalar_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {i j n m : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L) (hM : IsUnit (1 + M n m x)) :
    HasDerivAt (fun t ↦ cauchyScalar K L M r s i j n m t)
      (cauchyScalar K L M r s i (j + 1) n m x + cauchyScalar K L M r s (i + 1) j n m x -
        cauchyScalar K L M r s 0 j n m x * cauchyScalar K L M r s i 0 n m x) x := by
  have hsL : ∀ b, HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) b) ((s n m x ᵥ* L ^ (j + 1)) b) x := by
    intro b
    refine (hasDerivAt_vecMul_const' (L ^ j) (hsx n m x) b).congr_deriv ?_
    rw [Matrix.vecMul_vecMul, ← zpow_one_add_of_nonneg_or_isUnit hj]
  have hu := hasDerivAt_cauchyAuxU_base hKL hSylv hrx hsx hi hM
  have hS : HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r i n m t)
      ((s n m x ᵥ* L ^ (j + 1)) ⬝ᵥ cauchyAuxU K M r i n m x +
        (s n m x ᵥ* L ^ j) ⬝ᵥ (cauchyAuxU K M r (i + 1) n m x -
          cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x)) x :=
    hasDerivAt_dotProduct
      (u' := fun _ ↦ s n m x ᵥ* L ^ (j + 1))
      (v' := fun _ ↦ cauchyAuxU K M r (i + 1) n m x -
        cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x)
      hsL hu
  have hfun : (fun t ↦ (s n m t ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r i n m t) =
      fun t ↦ cauchyScalar K L M r s i j n m t := rfl
  rw [hfun] at hS
  refine hS.congr_deriv ?_
  have h1 : (s n m x ᵥ* L ^ (j + 1)) ⬝ᵥ cauchyAuxU K M r i n m x =
      cauchyScalar K L M r s i (j + 1) n m x := rfl
  have h2 : (s n m x ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r (i + 1) n m x =
      cauchyScalar K L M r s (i + 1) j n m x := rfl
  have h3 : (s n m x ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r 0 n m x =
      cauchyScalar K L M r s 0 j n m x := rfl
  rw [dotProduct_sub, dotProduct_smul_right'', h1, h2, h3]
  ring

private theorem shift_cauchyScalar_aux {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    {i j n m n' m' : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + M n m x)) (hM' : IsUnit (1 + M n' m' x))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x))
    (hrshift : r n' m' x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsshift : s n' m' x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x) :
    p * cauchyScalar K L M r s i j n' m' x =
      cauchyScalar K L M r s i (j + 1) n' m' x + p * cauchyScalar K L M r s i j n m x +
        cauchyScalar K L M r s (i + 1) j n m x -
        cauchyScalar K L M r s i 0 n' m' x * cauchyScalar K L M r s 0 j n m x := by
  have hu' := shift_cauchyAuxU_aux (K := K) (L := L) (M := M) (r := r) (s := s)
    hi hM hM' hMshift hrshift
  have hsL : p • (s n' m' x ᵥ* L ^ j) - s n' m' x ᵥ* L ^ (j + 1) = s n m x ᵥ* L ^ j := by
    have hpow : L ^ (j + 1) = L * L ^ j := zpow_one_add_of_nonneg_or_isUnit hj
    calc p • (s n' m' x ᵥ* L ^ j) - s n' m' x ᵥ* L ^ (j + 1)
        = p • (s n' m' x ᵥ* L ^ j) - (s n' m' x ᵥ* L) ᵥ* L ^ j := by
          rw [hpow, Matrix.vecMul_vecMul]
      _ = (p • s n' m' x - s n' m' x ᵥ* L) ᵥ* L ^ j := by
          rw [Matrix.sub_vecMul, Matrix.smul_vecMul]
      _ = s n m x ᵥ* L ^ j := by
          have h0 : p • s n' m' x - s n' m' x ᵥ* L = s n m x := by
            simpa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] using hsshift
          rw [h0]
  have hdiff : p * cauchyScalar K L M r s i j n' m' x -
      cauchyScalar K L M r s i (j + 1) n' m' x =
      p * cauchyScalar K L M r s i j n m x + cauchyScalar K L M r s (i + 1) j n m x -
        cauchyScalar K L M r s i 0 n' m' x * cauchyScalar K L M r s 0 j n m x := by
    calc p * cauchyScalar K L M r s i j n' m' x -
          cauchyScalar K L M r s i (j + 1) n' m' x
        = (p • (s n' m' x ᵥ* L ^ j) - s n' m' x ᵥ* L ^ (j + 1)) ⬝ᵥ
            cauchyAuxU K M r i n' m' x := by
          rw [cauchyScalar_eq_dotProduct_auxU, cauchyScalar_eq_dotProduct_auxU,
            sub_dotProduct, dotProduct_smul_left']
      _ = (s n m x ᵥ* L ^ j) ⬝ᵥ
            (p • cauchyAuxU K M r i n m x + cauchyAuxU K M r (i + 1) n m x -
              cauchyScalar K L M r s i 0 n' m' x • cauchyAuxU K M r 0 n m x) := by
          rw [hsL, hu']
      _ = p * cauchyScalar K L M r s i j n m x + cauchyScalar K L M r s (i + 1) j n m x -
            cauchyScalar K L M r s i 0 n' m' x * cauchyScalar K L M r s 0 j n m x := by
          rw [dotProduct_sub, dotProduct_add, dotProduct_smul_right'', dotProduct_smul_right'']
          have h1 : (s n m x ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r i n m x =
              cauchyScalar K L M r s i j n m x := rfl
          have h2 : (s n m x ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r (i + 1) n m x =
              cauchyScalar K L M r s (i + 1) j n m x := rfl
          have h3 : (s n m x ᵥ* L ^ j) ⬝ᵥ cauchyAuxU K M r 0 n m x =
              cauchyScalar K L M r s 0 j n m x := rfl
          rw [h1, h2, h3]
  have hadd := sub_eq_iff_eq_add.mp hdiff
  rw [hadd]
  ring

/-- **Proposition 2.1 (`\eqref{2pKP-S-n}`)**: Forward `n`-shift relation for `S^{(i,j)}`:
`p \widetilde{S}^{(i,j)} = \widetilde{S}^{(i,j+1)} + p S^{(i,j)} + S^{(i+1,j)} -
\widetilde{S}^{(i,0)} S^{(0,j)}`. -/
theorem shiftN_cauchyScalar_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i j n m : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x)) :
    p * shiftN (cauchyScalar K L M r s i j) n m x =
      shiftN (cauchyScalar K L M r s i (j + 1)) n m x +
        p * cauchyScalar K L M r s i j n m x +
        cauchyScalar K L M r s (i + 1) j n m x -
        shiftN (cauchyScalar K L M r s i 0) n m x * cauchyScalar K L M r s 0 j n m x :=
  shift_cauchyScalar_aux hi hj hM hMn (shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x)
    (hrn n m x) (hsn n m x)

/-- **Proposition 2.1 (`\eqref{2pKP-S-m}`)**: Forward `m`-shift relation for `S^{(i,j)}`:
`q \widehat{S}^{(i,j)} = \widehat{S}^{(i,j+1)} + q S^{(i,j)} + S^{(i+1,j)} -
\widehat{S}^{(i,0)} S^{(0,j)}`. -/
theorem shiftM_cauchyScalar_base {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i j n m : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + M n m x)) (hMm : IsUnit (1 + shiftM M n m x)) :
    q * shiftM (cauchyScalar K L M r s i j) n m x =
      shiftM (cauchyScalar K L M r s i (j + 1)) n m x +
        q * cauchyScalar K L M r s i j n m x +
        cauchyScalar K L M r s (i + 1) j n m x -
        shiftM (cauchyScalar K L M r s i 0) n m x * cauchyScalar K L M r s 0 j n m x :=
  shift_cauchyScalar_aux hi hj hM hMm (shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x)
    (hrm n m x) (hsm n m x)

end Proposition21

/-! ### 3. D\Delta^2 pKP, potential D\Delta^2 KP, and D\Delta^2 KP equations -/

section SemiDiscretePKPAndKP

/-- **D\Delta^2 pKP equation (`\eqref{2pKP-1}`)** (`HasDerivAt` form): for `u = S^{(0,0)}`,
`\partial_x(\widehat{u} - \widetilde{u}) = (p - q + \widehat{u} - \widetilde{u})
(u + \widehat{\widetilde{u}} - \widehat{u} - \widetilde{u})`. -/
theorem semiDiscretePKP_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    HasDerivAt (fun t ↦ shiftM u n m t - shiftN u n m t)
      ((p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x)) x := by
  intro u
  have hum := hasDerivAt_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrx hsx
    (Or.inl le_rfl) (Or.inl le_rfl) hMm
  have hun := hasDerivAt_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrx hsx
    (Or.inl le_rfl) (Or.inl le_rfl) hMn
  have hn0 := shiftN_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inl le_rfl) hM hMn
  have hm0 := shiftM_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inl le_rfl) hM hMm
  have hnm_n := shiftN_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inl le_rfl) hMm hMnm
  have hnm_m := shiftM_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inl le_rfl) hMn hMnm
  refine (hum.sub hun).congr_deriv ?_
  dsimp [u] at hn0 hm0 hnm_n hnm_m ⊢
  have hS01 : cauchyScalar K L M r s 0 1 n (m + 1) x -
      cauchyScalar K L M r s 0 1 (n + 1) m x =
      q * (cauchyScalar K L M r s 0 0 n (m + 1) x - cauchyScalar K L M r s 0 0 n m x) -
        p * (cauchyScalar K L M r s 0 0 (n + 1) m x - cauchyScalar K L M r s 0 0 n m x) +
        cauchyScalar K L M r s 0 0 n m x *
          (cauchyScalar K L M r s 0 0 n (m + 1) x - cauchyScalar K L M r s 0 0 (n + 1) m x) := by
    linear_combination -hm0 + hn0
  have hS10 : cauchyScalar K L M r s 1 0 n (m + 1) x -
      cauchyScalar K L M r s 1 0 (n + 1) m x =
      p * (cauchyScalar K L M r s 0 0 (n + 1) (m + 1) x -
          cauchyScalar K L M r s 0 0 n (m + 1) x) -
        q * (cauchyScalar K L M r s 0 0 (n + 1) (m + 1) x -
          cauchyScalar K L M r s 0 0 (n + 1) m x) +
        cauchyScalar K L M r s 0 0 (n + 1) (m + 1) x *
          (cauchyScalar K L M r s 0 0 n (m + 1) x - cauchyScalar K L M r s 0 0 (n + 1) m x) := by
    linear_combination -hnm_n + hnm_m
  linear_combination hS01 + hS10

/-- **D\Delta^2 pKP equation (`\eqref{2pKP-1}`)** (`deriv` form). -/
theorem semiDiscretePKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) :=
  (semiDiscretePKP_hasDerivAt hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm).deriv

/-- **Potential D\Delta^2 KP equation (`\eqref{2dkp-1}`)** (`HasDerivAt` form): under
`u_pot(n, m, x) = u(n, m, x) - p n - q m`,
`\partial_x(\widehat{u_pot} - \widetilde{u_pot}) = (\widehat{u_pot} - \widetilde{u_pot})
(u_pot + \widehat{\widetilde{u_pot}} - \widehat{u_pot} - \widetilde{u_pot})`. -/
theorem potentialSemiDiscreteKP_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s 0 0 a b t - p * (a : ℂ) - q * (b : ℂ)
    HasDerivAt (fun t ↦ shiftM upot n m t - shiftN upot n m t)
      ((shiftM upot n m x - shiftN upot n m x) *
        (upot n m x + shiftNM upot n m x - shiftM upot n m x - shiftN upot n m x)) x := by
  intro upot
  have hpkp := semiDiscretePKP_hasDerivAt hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm
  have hfun : (fun t ↦ shiftM upot n m t - shiftN upot n m t) =
      fun t ↦ (shiftM (cauchyScalar K L M r s 0 0) n m t -
        shiftN (cauchyScalar K L M r s 0 0) n m t) + (p - q) := by
    funext t
    simp only [upot, shiftM_apply, shiftN_apply, Int.cast_add, Int.cast_one]
    ring
  rw [hfun]
  refine (hpkp.add_const (p - q)).congr_deriv ?_
  simp only [upot, shiftM_apply, shiftN_apply, shiftNM_apply, Int.cast_add, Int.cast_one]
  ring

/-- **Potential D\Delta^2 KP equation (`\eqref{2dkp-1}`)** (`deriv` form). -/
theorem potentialSemiDiscreteKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s 0 0 a b t - p * (a : ℂ) - q * (b : ℂ)
    deriv (fun t ↦ shiftM upot n m t - shiftN upot n m t) x =
      (shiftM upot n m x - shiftN upot n m x) *
        (upot n m x + shiftNM upot n m x - shiftM upot n m x - shiftN upot n m x) :=
  (potentialSemiDiscreteKP_hasDerivAt hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm).deriv

/-- **D\Delta^2 KP equation (`\eqref{2dkp-1==1}`)** (`Complex.log` form, repaired sign):
for `Q = \widehat{u_pot} - \widetilde{u_pot}`,
`\partial_x(\ln \widetilde{Q} - \ln \widehat{Q}) =
-(\widehat{\widetilde{Q}} - \widetilde{Q} - \widehat{Q} + Q)`. -/
theorem semiDiscreteKP_log_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMn : IsUnit (1 + M (n + 1) m x)) (hMnn : IsUnit (1 + M (n + 2) m x))
    (hMnm : IsUnit (1 + M (n + 1) (m + 1) x)) (hMnnm : IsUnit (1 + M (n + 2) (m + 1) x))
    (hMm : IsUnit (1 + M n (m + 1) x)) (hMmm : IsUnit (1 + M n (m + 2) x))
    (hMnmm : IsUnit (1 + M (n + 1) (m + 2) x))
    (hQn : shiftN (fun a b t ↦
      (cauchyScalar K L M r s 0 0 a (b + 1) t - p * (a : ℂ) - q * ((b + 1 : ℤ) : ℂ)) -
      (cauchyScalar K L M r s 0 0 (a + 1) b t - p * ((a + 1 : ℤ) : ℂ) - q * (b : ℂ)))
      n m x ∈ Complex.slitPlane)
    (hQm : shiftM (fun a b t ↦
      (cauchyScalar K L M r s 0 0 a (b + 1) t - p * (a : ℂ) - q * ((b + 1 : ℤ) : ℂ)) -
      (cauchyScalar K L M r s 0 0 (a + 1) b t - p * ((a + 1 : ℤ) : ℂ) - q * (b : ℂ)))
      n m x ∈ Complex.slitPlane) :
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s 0 0 a b t - p * (a : ℂ) - q * (b : ℂ)
    let Q : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ shiftM upot a b t - shiftN upot a b t
    HasDerivAt (fun t ↦ Complex.log (shiftN Q n m t) - Complex.log (shiftM Q n m t))
      (-(shiftNM Q n m x - shiftN Q n m x - shiftM Q n m x + Q n m x)) x := by
  intro upot Q
  have hdQn := potentialSemiDiscreteKP_hasDerivAt (n := n + 1) (m := m)
    hKL hSylv hrn hrm hrx hsn hsm hsx hMn
    (by simpa [add_assoc] using hMnn)
    (by simpa using hMnm)
    (by simpa [add_assoc] using hMnnm)
  have hdQm := potentialSemiDiscreteKP_hasDerivAt (n := n) (m := m + 1)
    hKL hSylv hrn hrm hrx hsn hsm hsx hMm
    (by simpa using hMnm)
    (by simpa [add_assoc] using hMmm)
    (by simpa [add_assoc] using hMnmm)
  have hQn0 : shiftN Q n m x ≠ 0 := Complex.slitPlane_ne_zero hQn
  have hQm0 : shiftM Q n m x ≠ 0 := Complex.slitPlane_ne_zero hQm
  have hdQn' : HasDerivAt (fun t ↦ shiftN Q n m t)
      (shiftN Q n m x * (upot (n + 1) m x + shiftNM upot (n + 1) m x -
        shiftM upot (n + 1) m x - shiftN upot (n + 1) m x)) x := hdQn
  have hdQm' : HasDerivAt (fun t ↦ shiftM Q n m t)
      (shiftM Q n m x * (upot n (m + 1) x + shiftNM upot n (m + 1) x -
        shiftM upot n (m + 1) x - shiftN upot n (m + 1) x)) x := hdQm
  have hlogN : HasDerivAt (fun t ↦ Complex.log (shiftN Q n m t))
      ((shiftN Q n m x)⁻¹ * (shiftN Q n m x * (upot (n + 1) m x + shiftNM upot (n + 1) m x -
        shiftM upot (n + 1) m x - shiftN upot (n + 1) m x))) x :=
    (Complex.hasDerivAt_log hQn).comp x hdQn'
  have hlogM : HasDerivAt (fun t ↦ Complex.log (shiftM Q n m t))
      ((shiftM Q n m x)⁻¹ * (shiftM Q n m x * (upot n (m + 1) x + shiftNM upot n (m + 1) x -
        shiftM upot n (m + 1) x - shiftN upot n (m + 1) x))) x :=
    (Complex.hasDerivAt_log hQm).comp x hdQm'
  refine (hlogN.sub hlogM).congr_deriv ?_
  rw [inv_mul_cancel_left₀ hQn0, inv_mul_cancel_left₀ hQm0]
  simp only [Q, shiftNM_apply, shiftN_apply, shiftM_apply, add_assoc]
  ring

/-- **D\Delta^2 KP equation (`\eqref{2dkp-1==1}`)** (algebraic logarithmic-derivative form,
repaired sign): `Q_x(n+1,m) / Q(n+1,m) - Q_x(n,m+1) / Q(n,m+1) =
-(\widehat{\widetilde{Q}} - \widetilde{Q} - \widehat{Q} + Q)`. -/
theorem semiDiscreteKP_logDeriv_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMn : IsUnit (1 + M (n + 1) m x)) (hMnn : IsUnit (1 + M (n + 2) m x))
    (hMnm : IsUnit (1 + M (n + 1) (m + 1) x)) (hMnnm : IsUnit (1 + M (n + 2) (m + 1) x))
    (hMm : IsUnit (1 + M n (m + 1) x)) (hMmm : IsUnit (1 + M n (m + 2) x))
    (hMnmm : IsUnit (1 + M (n + 1) (m + 2) x))
    (hQn : shiftN (fun a b t ↦
      (cauchyScalar K L M r s 0 0 a (b + 1) t - p * (a : ℂ) - q * ((b + 1 : ℤ) : ℂ)) -
      (cauchyScalar K L M r s 0 0 (a + 1) b t - p * ((a + 1 : ℤ) : ℂ) - q * (b : ℂ)))
      n m x ≠ 0)
    (hQm : shiftM (fun a b t ↦
      (cauchyScalar K L M r s 0 0 a (b + 1) t - p * (a : ℂ) - q * ((b + 1 : ℤ) : ℂ)) -
      (cauchyScalar K L M r s 0 0 (a + 1) b t - p * ((a + 1 : ℤ) : ℂ) - q * (b : ℂ)))
      n m x ≠ 0) :
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s 0 0 a b t - p * (a : ℂ) - q * (b : ℂ)
    let Q : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ shiftM upot a b t - shiftN upot a b t
    deriv (fun t ↦ shiftN Q n m t) x / shiftN Q n m x -
      deriv (fun t ↦ shiftM Q n m t) x / shiftM Q n m x =
      -(shiftNM Q n m x - shiftN Q n m x - shiftM Q n m x + Q n m x) := by
  intro upot Q
  have hdQn := (potentialSemiDiscreteKP_hasDerivAt (n := n + 1) (m := m)
    hKL hSylv hrn hrm hrx hsn hsm hsx hMn
    (by simpa [add_assoc] using hMnn)
    (by simpa using hMnm)
    (by simpa [add_assoc] using hMnnm)).deriv
  have hdQm := (potentialSemiDiscreteKP_hasDerivAt (n := n) (m := m + 1)
    hKL hSylv hrn hrm hrx hsn hsm hsx hMm
    (by simpa using hMnm)
    (by simpa [add_assoc] using hMmm)
    (by simpa [add_assoc] using hMnmm)).deriv
  change deriv (fun t ↦ shiftM upot (n + 1) m t - shiftN upot (n + 1) m t) x / shiftN Q n m x -
    deriv (fun t ↦ shiftM upot n (m + 1) t - shiftN upot n (m + 1) t) x / shiftM Q n m x = _
  rw [hdQn, hdQm]
  have hQn0 : shiftN Q n m x ≠ 0 := hQn
  have hQm0 : shiftM Q n m x ≠ 0 := hQm
  change (shiftN Q n m x * (upot (n + 1) m x + shiftNM upot (n + 1) m x -
      shiftM upot (n + 1) m x - shiftN upot (n + 1) m x)) / shiftN Q n m x -
    (shiftM Q n m x * (upot n (m + 1) x + shiftNM upot n (m + 1) x -
      shiftM upot n (m + 1) x - shiftN upot n (m + 1) x)) / shiftM Q n m x =
    -(shiftNM Q n m x - shiftN Q n m x - shiftM Q n m x + Q n m x)
  rw [mul_div_cancel_left₀ _ hQn0, mul_div_cancel_left₀ _ hQm0]
  simp only [Q, shiftNM_apply, shiftN_apply, shiftM_apply, add_assoc]
  ring

end SemiDiscretePKPAndKP

end Papers.arxiv_2406_18101
