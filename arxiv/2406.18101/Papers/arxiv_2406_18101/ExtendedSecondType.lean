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
import Mathlib.Tactic.Ring

/-!
# Dressed Cauchy Kernel and Second-Type Recurrences (Section 2.3)

Formalization of the dressed Cauchy kernel `M^+ = M + C(m)` and its shift and continuous
evolution laws (`\label{2pKP-cm-5}`, `\eqref{2dpKP-U+}`, `\eqref{2pKP-M+}`) from Section 2.3 of
`arXiv:2406.18101v1`:

1. **Dressed Cauchy kernel (`dressedCauchyMatrix`)**: `M^+(n, m, x) = M(n, m, x) + C(m)`, with
   forward discrete shifts `\widetilde{M}^+ = M^+ + r \widetilde{s}^T` and
   `\widehat{M}^+ = M^+ + r \widehat{s}^T + C(m + 1) - C(m)` and `x`-derivative
   `M^+_x = r s^T` (valid for arbitrary `C : ℤ → Matrix (Fin N) (Fin N) ℂ`, generalizing
   the source's commutation assumption `C(m) K = K C(m)` and `C(m) L = L C(m)`).
2. **Dressed auxiliary vectors (`\eqref{2pKP-M+}`)**: Continuous `x`-derivatives and forward
   `(n, m)`-shift laws for `u_\alpha = (I + M^+)^{-1} K^\alpha r` and
   `w_\beta = s^T L^\beta (I + M^+)^{-1}`.
3. **Dressed scalar entries (`\eqref{2dpKP-U+}`)**: Recurrence relations for
   `U_{\alpha,\beta} = s^T L^\beta (I + M^+)^{-1} K^\alpha r`.

## Main declarations

* `dressedCauchyMatrix`, `dressedCauchyMatrix_def`, `dressedCauchyMatrix_apply`: dressed Cauchy
  kernel `M(n, m, x) + C(m)` and its definitional/evaluation lemmas.
* `shiftN_dressedCauchyMatrix`, `shiftM_dressedCauchyMatrix`, `hasDerivAt_dressedCauchyMatrix`:
  discrete shifts and `x`-derivative of `dressedCauchyMatrix`.
* `hasDerivAt_dressedAuxU`, `hasDerivAt_dressedAuxW`, `shiftN_dressedAuxU`,
  `shiftN_dressedAuxW`, `shiftM_dressedAuxU`: recurrence relations for dressed auxiliary vectors.
* `hasDerivAt_dressedScalar`, `shiftN_dressedScalar`, `shiftM_dressedScalar`: recurrence
  relations for dressed scalar entries `U_{\alpha,\beta}`.

## Source correspondence

Corresponds to Section 2.3 (`\label{2pKP-cm-5}`, `\eqref{2dpKP-U+}`, `\eqref{2pKP-M+}`) of
`arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Dressed Cauchy kernel and recurrence relations -/

section DressedCauchyKernel

/-- Dressed Cauchy kernel `M^+(n, m, x) = M(n, m, x) + C(m)` obtained by adding an
`(n, x)`-independent matrix `C(m)` to the Cauchy matrix `M(n, m, x)`. -/
def dressedCauchyMatrix {N : ℕ} (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ) (n m : ℤ) (x : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  M n m x + C m

/-- Definitional expansion of `dressedCauchyMatrix`. -/
theorem dressedCauchyMatrix_def {N : ℕ} (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ) :
    dressedCauchyMatrix M C = fun n m x ↦ M n m x + C m :=
  rfl

/-- Pointwise evaluation of `dressedCauchyMatrix M C` at `(n, m, x)`. -/
@[simp, grind =]
theorem dressedCauchyMatrix_apply {N : ℕ} (M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ)
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ) (n m : ℤ) (x : ℝ) :
    dressedCauchyMatrix M C n m x = M n m x + C m :=
  rfl

private theorem mulVec_vecMulVec_eq'' {M N : ℕ} (r : Fin M → ℂ) (s v : Fin N → ℂ) :
    vecMulVec r s *ᵥ v = (s ⬝ᵥ v) • r := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem vecMul_vecMulVec_eq'' {M N : ℕ} (w r : Fin M → ℂ) (s : Fin N → ℂ) :
    w ᵥ* vecMulVec r s = (w ⬝ᵥ r) • s := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_smul_left''' {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_smul_right'''' {N : ℕ} (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem hasDerivAt_const_mulVec'' {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {v : ℝ → Fin N → ℂ} {v' : Fin N → ℂ} {x : ℝ}
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' j) x) (i : Fin M) :
    HasDerivAt (fun t ↦ (A *ᵥ v t) i) ((A *ᵥ v') i) x := by
  simp_rw [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hv j).const_mul (A i j)

private theorem hasDerivAt_vecMul_const'' {M N : ℕ} {w : ℝ → Fin M → ℂ} {w' : Fin M → ℂ}
    (A : Matrix (Fin M) (Fin N) ℂ) {x : ℝ}
    (hw : ∀ i, HasDerivAt (fun t ↦ w t i) (w' i) x) (j : Fin N) :
    HasDerivAt (fun t ↦ (w t ᵥ* A) j) ((w' ᵥ* A) j) x := by
  simp_rw [vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun i _ ↦ (hw i).mul_const (A i j)

private theorem shift_vecMul_zpow_sub {N : ℕ} {L : Matrix (Fin N) (Fin N) ℂ}
    {s' s : Fin N → ℂ} {p : ℂ} {j : ℤ}
    (hj : 0 ≤ j ∨ IsUnit L)
    (hs : s' ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s) :
    p • (s' ᵥ* L ^ j) - s' ᵥ* L ^ (j + 1) = s ᵥ* L ^ j := by
  have hpow : L ^ (j + 1) = L * L ^ j := zpow_one_add_of_nonneg_or_isUnit hj
  calc p • (s' ᵥ* L ^ j) - s' ᵥ* L ^ (j + 1)
      = p • (s' ᵥ* L ^ j) - (s' ᵥ* L) ᵥ* L ^ j := by rw [hpow, Matrix.vecMul_vecMul]
    _ = (p • s' - s' ᵥ* L) ᵥ* L ^ j := by rw [Matrix.sub_vecMul, Matrix.smul_vecMul]
    _ = s ᵥ* L ^ j := by
        have h0 : p • s' - s' ᵥ* L = s := by
          simpa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one] using hs
        rw [h0]

/-- Forward `n`-shift of the dressed Cauchy kernel:
`\widetilde{M}^+ = M^+ + r \widetilde{s}^T`. -/
theorem shiftN_dressedCauchyMatrix {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (n m : ℤ) (x : ℝ) :
    shiftN (dressedCauchyMatrix M C) n m x =
      dressedCauchyMatrix M C n m x + vecMulVec (r n m x) (shiftN s n m x) := by
  rw [shiftN_apply, dressedCauchyMatrix_apply, dressedCauchyMatrix_apply,
    ← shiftN_apply M n m, shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x]
  abel

/-- Forward `m`-shift of the dressed Cauchy kernel:
`\widehat{M}^+ = M^+ + r \widehat{s}^T + C(m + 1) - C(m)`. -/
theorem shiftM_dressedCauchyMatrix {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (n m : ℤ) (x : ℝ) :
    shiftM (dressedCauchyMatrix M C) n m x =
      dressedCauchyMatrix M C n m x + vecMulVec (r n m x) (shiftM s n m x) +
        (C (m + 1) - C m) := by
  rw [shiftM_apply, dressedCauchyMatrix_apply, dressedCauchyMatrix_apply,
    ← shiftM_apply M n m, shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x]
  abel

/-- Entrywise continuous `x`-derivative of the dressed Cauchy kernel: `M^+_x = r s^T`. -/
theorem hasDerivAt_dressedCauchyMatrix {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    (n m : ℤ) (x : ℝ) (a b : Fin N) :
    HasDerivAt (fun t ↦ dressedCauchyMatrix M C n m t a b)
      (vecMulVec (r n m x) (s n m x) a b) x := by
  simp_rw [dressedCauchyMatrix_apply, Matrix.add_apply]
  exact (hasDerivAt_cauchyMatrix_base hKL hSylv hrx hsx n m x a b).add_const (C m a b)

private theorem hasDerivAt_one_add_dressed {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    (n m : ℤ) (x : ℝ) (c d : Fin N) :
    HasDerivAt (fun t ↦ (1 + dressedCauchyMatrix M C n m t) c d)
      (vecMulVec (r n m x) (s n m x) c d) x :=
  ((hasDerivAt_const x ((1 : Matrix (Fin N) (Fin N) ℂ) c d)).add
    (hasDerivAt_dressedCauchyMatrix C hKL hSylv hrx hsx n m x c d)).congr_deriv (zero_add _)

/-- Continuous `x`-derivative of the dressed auxiliary column vector `u^{(i)}`:
`u^{(i)}_x = u^{(i+1)} - U^{(i,0)} u^{(0)}`. -/
theorem hasDerivAt_dressedAuxU {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x)) (a : Fin N) :
    HasDerivAt (fun t ↦ cauchyAuxU K (dressedCauchyMatrix M C) r i n m t a)
      ((cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
        cauchyScalar K L (dressedCauchyMatrix M C) r s i 0 n m x •
          cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x) a) x := by
  have hInv : ∀ c d, HasDerivAt (fun t ↦ (1 + dressedCauchyMatrix M C n m t)⁻¹ c d)
      ((-(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
        (1 + dressedCauchyMatrix M C n m x)⁻¹) c d) x :=
    fun c d ↦ hasDerivAt_matrix_inv_entry
      (hasDerivAt_one_add_dressed C hKL hSylv hrx hsx n m x) hM c d
  have hKr : ∀ d, HasDerivAt (fun t ↦ (K ^ i *ᵥ r n m t) d)
      ((K ^ (i + 1) *ᵥ r n m x) d) x := by
    intro d
    refine (hasDerivAt_const_mulVec'' (K ^ i) (hrx n m x) d).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, ← zpow_add_one_of_nonneg_or_isUnit hi]
  have hu := hasDerivAt_mulVec_entry
    (A' := fun _ ↦ -(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
      (1 + dressedCauchyMatrix M C n m x)⁻¹)
    (v' := fun _ ↦ K ^ (i + 1) *ᵥ r n m x) hInv hKr a
  have hneg : -(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
      (1 + dressedCauchyMatrix M C n m x)⁻¹ =
      -vecMulVec ((1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x)
        (s n m x ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hu0 : (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x =
      cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x := by
    rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  have hS0 : (s n m x ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹) ⬝ᵥ (K ^ i *ᵥ r n m x) =
      cauchyScalar K L (dressedCauchyMatrix M C) r s i 0 n m x := by
    rw [cauchyScalar_def, zpow_zero, Matrix.vecMul_one]
    exact (Matrix.dotProduct_mulVec _ _ _).symm
  have hsum : (-(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
      (1 + dressedCauchyMatrix M C n m x)⁻¹) *ᵥ (K ^ i *ᵥ r n m x) +
      (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ (K ^ (i + 1) *ᵥ r n m x) =
      cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
        cauchyScalar K L (dressedCauchyMatrix M C) r s i 0 n m x •
          cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x := by
    rw [hneg, Matrix.neg_mulVec, mulVec_vecMulVec_eq'', hu0, hS0]
    exact neg_add_eq_sub _ _
  exact hu.congr_deriv (congrFun hsum a)

/-- Continuous `x`-derivative of the dressed auxiliary row vector `w^{(j)}`:
`w^{(j)}_x = w^{(j+1)} - U^{(0,j)} w^{(0)}`. -/
theorem hasDerivAt_dressedAuxW {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x)) (b : Fin N) :
    HasDerivAt (fun t ↦ cauchyAuxW L (dressedCauchyMatrix M C) s j n m t b)
      ((cauchyAuxW L (dressedCauchyMatrix M C) s (j + 1) n m x -
        cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x •
          cauchyAuxW L (dressedCauchyMatrix M C) s 0 n m x) b) x := by
  have hInv : ∀ c d, HasDerivAt (fun t ↦ (1 + dressedCauchyMatrix M C n m t)⁻¹ c d)
      ((-(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
        (1 + dressedCauchyMatrix M C n m x)⁻¹) c d) x :=
    fun c d ↦ hasDerivAt_matrix_inv_entry
      (hasDerivAt_one_add_dressed C hKL hSylv hrx hsx n m x) hM c d
  have hsL : ∀ c, HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) c)
      ((s n m x ᵥ* L ^ (j + 1)) c) x := by
    intro c
    refine (hasDerivAt_vecMul_const'' (L ^ j) (hsx n m x) c).congr_deriv ?_
    rw [Matrix.vecMul_vecMul, ← zpow_one_add_of_nonneg_or_isUnit hj]
  have hw := hasDerivAt_vecMul_entry
    (w' := fun _ ↦ s n m x ᵥ* L ^ (j + 1))
    (A' := fun _ ↦ -(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
      (1 + dressedCauchyMatrix M C n m x)⁻¹)
    hsL hInv b
  have hneg : -(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
      (1 + dressedCauchyMatrix M C n m x)⁻¹ =
      -vecMulVec ((1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x)
        (s n m x ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹) := by
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hw0 : s n m x ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹ =
      cauchyAuxW L (dressedCauchyMatrix M C) s 0 n m x := by
    rw [cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]
  have hS0 : (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x) =
      cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x := by
    rw [cauchyScalar_def, zpow_zero, Matrix.one_mulVec]
  have hsum : (s n m x ᵥ* L ^ (j + 1)) ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹ +
      (s n m x ᵥ* L ^ j) ᵥ*
        (-(1 + dressedCauchyMatrix M C n m x)⁻¹ * vecMulVec (r n m x) (s n m x) *
          (1 + dressedCauchyMatrix M C n m x)⁻¹) =
      cauchyAuxW L (dressedCauchyMatrix M C) s (j + 1) n m x -
        cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x •
          cauchyAuxW L (dressedCauchyMatrix M C) s 0 n m x := by
    rw [hneg, Matrix.vecMul_neg, vecMul_vecMulVec_eq'', hw0, hS0, ← sub_eq_add_neg]
    rfl
  exact hw.congr_deriv (congrFun hsum b)

/-- Forward `n`-shift of the dressed auxiliary column vector `u^{(i)}`:
`\widetilde{u}^{(i)} = p u^{(i)} + u^{(i+1)} - \widetilde{U}^{(i,0)} u^{(0)}`. -/
theorem shiftN_dressedAuxU {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M C) n m x)) :
    shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
      p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
        cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
        shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x •
          cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x := by
  have hMdet : IsUnit (1 + dressedCauchyMatrix M C n m x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hMn' : IsUnit (1 + dressedCauchyMatrix M C (n + 1) m x) := hMn
  have hKr_shift : K ^ i *ᵥ shiftN r n m x =
      p • (K ^ i *ᵥ r n m x) + K ^ (i + 1) *ᵥ r n m x := by
    rw [hrn n m x, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← zpow_add_one_of_nonneg_or_isUnit hi]
  have h1 : (1 + shiftN (dressedCauchyMatrix M C) n m x) *ᵥ
      shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
      (1 + dressedCauchyMatrix M C n m x) *ᵥ
        (p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
          cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) := by
    rw [shiftN_apply, shiftN_apply, one_add_mulVec_auxU K r hMn', Matrix.mulVec_add,
      Matrix.mulVec_smul, one_add_mulVec_auxU K r hM, one_add_mulVec_auxU K r hM]
    exact hKr_shift
  have hsplit : 1 + shiftN (dressedCauchyMatrix M C) n m x =
      (1 + dressedCauchyMatrix M C n m x) + vecMulVec (r n m x) (shiftN s n m x) := by
    rw [shiftN_dressedCauchyMatrix C hKL hSylv hrn hsn n m x, add_assoc]
  have h2 : (1 + dressedCauchyMatrix M C n m x) *ᵥ
      shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
      (1 + dressedCauchyMatrix M C n m x) *ᵥ
        (p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
          cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) -
        shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x • r n m x := by
    have h3 : (1 + dressedCauchyMatrix M C n m x) *ᵥ
          shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x +
        vecMulVec (r n m x) (shiftN s n m x) *ᵥ
          shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
        (1 + dressedCauchyMatrix M C n m x) *ᵥ
          (p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
            cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) := by
      rw [← Matrix.add_mulVec, ← hsplit, h1]
    rw [mulVec_vecMulVec_eq'', shiftN_apply, shiftN_apply,
      ← cauchyScalar_zero_right K L (dressedCauchyMatrix M C) r s i (n + 1) m x] at h3
    exact eq_sub_of_add_eq h3
  have hu0 : (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x =
      cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x := by
    rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  calc shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x
      = (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
          ((1 + dressedCauchyMatrix M C n m x) *ᵥ
            shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec]
    _ = (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
          ((1 + dressedCauchyMatrix M C n m x) *ᵥ
            (p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
              cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) -
            shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x • r n m x) := by
        rw [h2]
    _ = p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
          cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
          shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x •
            cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet,
          Matrix.one_mulVec, Matrix.mulVec_smul, hu0]

/-- Forward `n`-shift identity for the dressed auxiliary row vector `w^{(j)}`:
`w^{(j)} = p \widetilde{w}^{(j)} - \widetilde{w}^{(j+1)} + U^{(0,j)} \widetilde{w}^{(0)}`. -/
theorem shiftN_dressedAuxW {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M C) n m x)) :
    cauchyAuxW L (dressedCauchyMatrix M C) s j n m x =
      p • shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s j) n m x -
        shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s (j + 1)) n m x +
        cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x •
          shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x := by
  have hMdet : IsUnit (1 + dressedCauchyMatrix M C n m x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hMn' : IsUnit (1 + dressedCauchyMatrix M C (n + 1) m x) := hMn
  have hsplit : 1 + shiftN (dressedCauchyMatrix M C) n m x =
      (1 + dressedCauchyMatrix M C n m x) + vecMulVec (r n m x) (shiftN s n m x) := by
    rw [shiftN_dressedCauchyMatrix C hKL hSylv hrn hsn n m x, add_assoc]
  have hsL := shift_vecMul_zpow_sub hj (hsn n m x)
  let wcomb := p • shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s j) n m x -
    shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s (j + 1)) n m x
  have h1 : wcomb ᵥ* (1 + shiftN (dressedCauchyMatrix M C) n m x) = s n m x ᵥ* L ^ j := by
    change (p • cauchyAuxW L (dressedCauchyMatrix M C) s j (n + 1) m x -
      cauchyAuxW L (dressedCauchyMatrix M C) s (j + 1) (n + 1) m x) ᵥ*
        (1 + dressedCauchyMatrix M C (n + 1) m x) = s n m x ᵥ* L ^ j
    rw [Matrix.sub_vecMul, Matrix.smul_vecMul, auxW_vecMul_one_add L s hMn',
      auxW_vecMul_one_add L s hMn']
    exact hsL
  have h2 : wcomb ᵥ* (1 + dressedCauchyMatrix M C n m x) =
      s n m x ᵥ* L ^ j - (wcomb ⬝ᵥ r n m x) • shiftN s n m x := by
    have h3 : wcomb ᵥ* (1 + dressedCauchyMatrix M C n m x) +
        wcomb ᵥ* vecMulVec (r n m x) (shiftN s n m x) = s n m x ᵥ* L ^ j := by
      rw [← Matrix.vecMul_add, ← hsplit, h1]
    rw [vecMul_vecMulVec_eq''] at h3
    exact eq_sub_of_add_eq h3
  have hw0' : shiftN s n m x ᵥ* (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹ =
      shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x := by
    change s (n + 1) m x ᵥ* (1 + dressedCauchyMatrix M C (n + 1) m x)⁻¹ =
      (s (n + 1) m x ᵥ* L ^ (0 : ℤ)) ᵥ* (1 + dressedCauchyMatrix M C (n + 1) m x)⁻¹
    rw [zpow_zero, Matrix.vecMul_one]
  have hdot : wcomb ⬝ᵥ r n m x =
      (1 - shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x ⬝ᵥ r n m x) *
        cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x := by
    have hinvr : (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹ *ᵥ r n m x =
        (1 - (shiftN s n m x ᵥ*
          (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹) ⬝ᵥ r n m x) •
          ((1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x) := by
      have hMn'' : IsUnit ((1 + dressedCauchyMatrix M C n m x) +
          vecMulVec (r n m x) (shiftN s n m x)) := hsplit ▸ hMn
      have hrf := rankOne_inv_mulVec_factor hM hMn''
      rwa [← hsplit] at hrf
    calc wcomb ⬝ᵥ r n m x
        = (p • ((shiftN s n m x ᵥ* L ^ j) ᵥ*
            (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹) -
            (shiftN s n m x ᵥ* L ^ (j + 1)) ᵥ*
            (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹) ⬝ᵥ r n m x := rfl
      _ = ((s n m x ᵥ* L ^ j) ᵥ*
            (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹) ⬝ᵥ r n m x := by
          rw [← Matrix.smul_vecMul, ← Matrix.sub_vecMul, hsL]
      _ = (s n m x ᵥ* L ^ j) ⬝ᵥ
            ((1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹ *ᵥ r n m x) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = (s n m x ᵥ* L ^ j) ⬝ᵥ
            ((1 - shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x ⬝ᵥ r n m x) •
              ((1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x)) := by
          rw [hinvr, hw0']
      _ = (1 - shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x ⬝ᵥ r n m x) *
            cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x := by
          rw [dotProduct_smul_right'''', cauchyScalar_def, zpow_zero, Matrix.one_mulVec]
  have hrk : ((1 - shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x ⬝ᵥ r n m x) •
      shiftN s n m x) ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹ =
      shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x := by
    have hrk0 : ((shiftN s n m x ᵥ*
        (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹) ᵥ*
        (1 + dressedCauchyMatrix M C n m x)) =
        (1 - (shiftN s n m x ᵥ*
          (1 + shiftN (dressedCauchyMatrix M C) n m x)⁻¹) ⬝ᵥ r n m x) •
          shiftN s n m x := by
      have hMn'' : IsUnit ((1 + dressedCauchyMatrix M C n m x) +
          vecMulVec (r n m x) (shiftN s n m x)) := hsplit ▸ hMn
      have hrf := rankOne_vecMul_inv_mul (1 + dressedCauchyMatrix M C n m x) hMn''
      rwa [← hsplit] at hrf
    rw [hw0'] at hrk0
    rw [← hrk0, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMdet, Matrix.vecMul_one]
  calc cauchyAuxW L (dressedCauchyMatrix M C) s j n m x
      = (s n m x ᵥ* L ^ j) ᵥ* (1 + dressedCauchyMatrix M C n m x)⁻¹ := rfl
    _ = (wcomb ᵥ* (1 + dressedCauchyMatrix M C n m x) +
          (wcomb ⬝ᵥ r n m x) • shiftN s n m x) ᵥ*
          (1 + dressedCauchyMatrix M C n m x)⁻¹ := by
        rw [h2, sub_add_cancel]
    _ = wcomb + cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x •
          shiftN (cauchyAuxW L (dressedCauchyMatrix M C) s 0) n m x := by
        rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hMdet,
          Matrix.vecMul_one, hdot, mul_comm, ← smul_smul, Matrix.smul_vecMul, hrk]

/-- Forward `m`-shift of the dressed auxiliary column vector `u^{(i)}`:
`\widehat{u}^{(i)} = q u^{(i)} + u^{(i+1)} - \widehat{U}^{(i,0)} u^{(0)} -
(I + M^+)^{-1} (C(m + 1) - C(m)) \widehat{u}^{(i)}`. -/
theorem shiftM_dressedAuxU {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M C) n m x)) :
    shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
      q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
        cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
        shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x •
          cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x -
        (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
          ((C (m + 1) - C m) *ᵥ
            shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
  have hMdet : IsUnit (1 + dressedCauchyMatrix M C n m x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hMm' : IsUnit (1 + dressedCauchyMatrix M C n (m + 1) x) := hMm
  have hKr_shift : K ^ i *ᵥ shiftM r n m x =
      q • (K ^ i *ᵥ r n m x) + K ^ (i + 1) *ᵥ r n m x := by
    rw [hrm n m x, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← zpow_add_one_of_nonneg_or_isUnit hi]
  have h1 : (1 + shiftM (dressedCauchyMatrix M C) n m x) *ᵥ
      shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
      (1 + dressedCauchyMatrix M C n m x) *ᵥ
        (q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
          cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) := by
    rw [shiftM_apply, shiftM_apply, one_add_mulVec_auxU K r hMm', Matrix.mulVec_add,
      Matrix.mulVec_smul, one_add_mulVec_auxU K r hM, one_add_mulVec_auxU K r hM]
    exact hKr_shift
  have hsplit : 1 + shiftM (dressedCauchyMatrix M C) n m x =
      (1 + dressedCauchyMatrix M C n m x) + vecMulVec (r n m x) (shiftM s n m x) +
        (C (m + 1) - C m) := by
    rw [shiftM_dressedCauchyMatrix C hKL hSylv hrm hsm n m x]
    abel
  have h2 : (1 + dressedCauchyMatrix M C n m x) *ᵥ
      shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
      (1 + dressedCauchyMatrix M C n m x) *ᵥ
        (q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
          cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) -
        shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x • r n m x -
        (C (m + 1) - C m) *ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x := by
    have h3 : (1 + dressedCauchyMatrix M C n m x) *ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x +
        vecMulVec (r n m x) (shiftM s n m x) *ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x +
        (C (m + 1) - C m) *ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x =
        (1 + dressedCauchyMatrix M C n m x) *ᵥ
          (q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
            cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) := by
      rw [← Matrix.add_mulVec, ← Matrix.add_mulVec, ← hsplit, h1]
    rw [mulVec_vecMulVec_eq'', shiftM_apply, shiftM_apply,
      ← cauchyScalar_zero_right K L (dressedCauchyMatrix M C) r s i n (m + 1) x] at h3
    rw [← shiftM_apply (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m,
      ← shiftM_apply (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m,
      add_right_comm] at h3
    exact eq_sub_of_add_eq (eq_sub_of_add_eq h3)
  have hu0 : (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ r n m x =
      cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x := by
    rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  calc shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x
      = (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
          ((1 + dressedCauchyMatrix M C n m x) *ᵥ
            shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec]
    _ = (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
          ((1 + dressedCauchyMatrix M C n m x) *ᵥ
            (q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
              cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x) -
            shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x • r n m x -
            (C (m + 1) - C m) *ᵥ
              shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by rw [h2]
    _ = q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
          cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
          shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x •
            cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x -
          (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
            ((C (m + 1) - C m) *ᵥ
              shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ hMdet, Matrix.one_mulVec, Matrix.mulVec_smul, hu0]

/-- Continuous `x`-evolution of the dressed scalar entry `U^{(i,j)}`:
`U^{(i,j)}_x = U^{(i,j+1)} + U^{(i+1,j)} - U^{(0,j)} U^{(i,0)}`. -/
theorem hasDerivAt_dressedScalar {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {i j n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x)) :
    HasDerivAt (fun t ↦ cauchyScalar K L (dressedCauchyMatrix M C) r s i j n m t)
      (cauchyScalar K L (dressedCauchyMatrix M C) r s i (j + 1) n m x +
        cauchyScalar K L (dressedCauchyMatrix M C) r s (i + 1) j n m x -
        cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x *
          cauchyScalar K L (dressedCauchyMatrix M C) r s i 0 n m x) x := by
  have hsL : ∀ b, HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) b)
      ((s n m x ᵥ* L ^ (j + 1)) b) x := by
    intro b
    refine (hasDerivAt_vecMul_const'' (L ^ j) (hsx n m x) b).congr_deriv ?_
    rw [Matrix.vecMul_vecMul, ← zpow_one_add_of_nonneg_or_isUnit hj]
  have hu := hasDerivAt_dressedAuxU C hKL hSylv hrx hsx hi hM
  have hS := hasDerivAt_dotProduct
    (u' := fun _ ↦ s n m x ᵥ* L ^ (j + 1))
    (v' := fun _ ↦ cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
      cauchyScalar K L (dressedCauchyMatrix M C) r s i 0 n m x •
        cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x) hsL hu
  refine hS.congr_deriv ?_
  rw [dotProduct_sub, dotProduct_smul_right'''', ← cauchyScalar_eq_dotProduct_auxU,
    ← cauchyScalar_eq_dotProduct_auxU, ← cauchyScalar_eq_dotProduct_auxU]
  ring

/-- Forward `n`-shift relation for the dressed scalar entry `U^{(i,j)}`:
`p \widetilde{U}^{(i,j)} = \widetilde{U}^{(i,j+1)} + p U^{(i,j)} + U^{(i+1,j)} -
\widetilde{U}^{(i,0)} U^{(0,j)}`. -/
theorem shiftN_dressedScalar {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i j n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M C) n m x)) :
    p * shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i j) n m x =
      shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i (j + 1)) n m x +
        p * cauchyScalar K L (dressedCauchyMatrix M C) r s i j n m x +
        cauchyScalar K L (dressedCauchyMatrix M C) r s (i + 1) j n m x -
        shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x *
          cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x := by
  have hu' := shiftN_dressedAuxU C hKL hSylv hrn hsn hi hM hMn
  have hsL := shift_vecMul_zpow_sub hj (hsn n m x)
  have hdiff := calc
    p * shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i j) n m x -
        shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i (j + 1)) n m x
      = (p • (shiftN s n m x ᵥ* L ^ j) - shiftN s n m x ᵥ* L ^ (j + 1)) ⬝ᵥ
          shiftN (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x := by
        rw [shiftN_apply, shiftN_apply, cauchyScalar_eq_dotProduct_auxU,
          cauchyScalar_eq_dotProduct_auxU, sub_dotProduct, dotProduct_smul_left''']
        rfl
    _ = (s n m x ᵥ* L ^ j) ⬝ᵥ
          (p • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
            cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
            shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x •
              cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x) := by
        rw [← hu', hsL]
    _ = p * cauchyScalar K L (dressedCauchyMatrix M C) r s i j n m x +
          cauchyScalar K L (dressedCauchyMatrix M C) r s (i + 1) j n m x -
          shiftN (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x *
            cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x := by
        rw [dotProduct_sub, dotProduct_add, dotProduct_smul_right'''',
          dotProduct_smul_right'''', ← cauchyScalar_eq_dotProduct_auxU,
          ← cauchyScalar_eq_dotProduct_auxU, ← cauchyScalar_eq_dotProduct_auxU]
  linear_combination hdiff

/-- Forward `m`-shift relation for the dressed scalar entry `U^{(i,j)}`:
`q \widehat{U}^{(i,j)} = \widehat{U}^{(i,j+1)} + q U^{(i,j)} + U^{(i+1,j)} -
\widehat{U}^{(i,0)} U^{(0,j)} - w^{(j)} \cdot ((C(m + 1) - C(m)) \widehat{u}^{(i)})`. -/
theorem shiftM_dressedScalar {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {q : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {i j n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M C) n m x)) :
    q * shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i j) n m x =
      shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i (j + 1)) n m x +
        q * cauchyScalar K L (dressedCauchyMatrix M C) r s i j n m x +
        cauchyScalar K L (dressedCauchyMatrix M C) r s (i + 1) j n m x -
        shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x *
          cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x -
        cauchyAuxW L (dressedCauchyMatrix M C) s j n m x ⬝ᵥ
          ((C (m + 1) - C m) *ᵥ
            shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
  have hu' := shiftM_dressedAuxU C hKL hSylv hrm hsm hi hM hMm
  have hsL := shift_vecMul_zpow_sub hj (hsm n m x)
  have hwdot : (s n m x ᵥ* L ^ j) ⬝ᵥ
      ((1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
        ((C (m + 1) - C m) *ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x)) =
      cauchyAuxW L (dressedCauchyMatrix M C) s j n m x ⬝ᵥ
        ((C (m + 1) - C m) *ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
    rw [Matrix.dotProduct_mulVec, cauchyAuxW_def]
  have hdiff := calc
    q * shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i j) n m x -
        shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i (j + 1)) n m x
      = (q • (shiftM s n m x ᵥ* L ^ j) - shiftM s n m x ᵥ* L ^ (j + 1)) ⬝ᵥ
          shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x := by
        rw [shiftM_apply, shiftM_apply, cauchyScalar_eq_dotProduct_auxU,
          cauchyScalar_eq_dotProduct_auxU, sub_dotProduct, dotProduct_smul_left''']
        rfl
    _ = (s n m x ᵥ* L ^ j) ⬝ᵥ
          (q • cauchyAuxU K (dressedCauchyMatrix M C) r i n m x +
            cauchyAuxU K (dressedCauchyMatrix M C) r (i + 1) n m x -
            shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x •
              cauchyAuxU K (dressedCauchyMatrix M C) r 0 n m x -
            (1 + dressedCauchyMatrix M C n m x)⁻¹ *ᵥ
              ((C (m + 1) - C m) *ᵥ
                shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x)) := by
        rw [← hu', hsL]
    _ = q * cauchyScalar K L (dressedCauchyMatrix M C) r s i j n m x +
          cauchyScalar K L (dressedCauchyMatrix M C) r s (i + 1) j n m x -
          shiftM (cauchyScalar K L (dressedCauchyMatrix M C) r s i 0) n m x *
            cauchyScalar K L (dressedCauchyMatrix M C) r s 0 j n m x -
          cauchyAuxW L (dressedCauchyMatrix M C) s j n m x ⬝ᵥ
            ((C (m + 1) - C m) *ᵥ
              shiftM (cauchyAuxU K (dressedCauchyMatrix M C) r i) n m x) := by
        rw [dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_smul_right'''',
          dotProduct_smul_right'''', hwdot, ← cauchyScalar_eq_dotProduct_auxU,
          ← cauchyScalar_eq_dotProduct_auxU, ← cauchyScalar_eq_dotProduct_auxU]
  linear_combination hdiff

end DressedCauchyKernel

end Papers.arxiv_2406_18101
