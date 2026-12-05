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
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2406_18101.CauchyKernel
public import Papers.arxiv_2406_18101.SemiDiscreteKP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Ring

/-!
# First-Type Extended Cauchy Recurrences and D\Delta^2 pKP System (Section 2.2)

Formalization of Proposition 2.2 (`\eqref{2dpKP-t+}`, `\eqref{2pKP+11}`) and the first-type
extended D\Delta^2 pKP / potential D\Delta^2 KP systems (`\eqref{2pKP+SCS1}`, `\eqref{2pKP=1}`)
from Section 2.2 of `arXiv:2406.18101v1`:

1. **Proposition 2.2 (`\eqref{2dpKP-t+}`, `\eqref{2pKP+11}`)**: Continuous `x`-derivatives of the
   Cauchy matrix `M`, auxiliary vectors `u^{(i)}`, `w^{(j)}`, and scalar entries `S^{(i,j)}`
   under `r_x = K r + C(x) r`, `s_x^T = s^T L + s^T C(x)` with `C(x) K = K C(x)` and
   `C(x) L = L C(x)`.
2. **First-type extended D\Delta^2 pKP system (`\eqref{2pKP+SCS1}`, `\eqref{2pKP=1}`)**:
   Coupled differential-difference equations for `u = S^{(0,0)}` (and potential `u_{\mathrm{pot}}
   = u - p n - q m`) with squared-eigenfunction source fields
   `\psi_a = \sqrt{2 c_a(x)} [u^{(0)}]_a`, `\phi_a = \sqrt{2 c_a(x)} [w^{(0)}]_a` when
   `C(x) = \mathrm{diag}(c_1(x), \dots, c_N(x))`.

## Main declarations

* `hasDerivAt_cauchyMatrix_ext1`, `hasDerivAt_cauchyAuxU_ext1`, `hasDerivAt_cauchyAuxW_ext1`,
  `hasDerivAt_cauchyScalar_ext1`, `hasDerivAt_cauchyScalar_ext1_transpose`: Proposition 2.2
  evolution laws.
* `extFirst_pKP_hasDerivAt`, `extFirst_pKP_eq`, `extFirst_potentialKP_hasDerivAt`,
  `extFirst_potentialKP_eq`: First-type extended D\Delta^2 pKP and potential D\Delta^2 KP systems.

## Source correspondence

Corresponds to Section 2.2 (`\eqref{2dpKP-t+}`–`\eqref{2pKP=1}`) of `arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Matrix, vector, and complex square-root helpers -/

section Ext1Helpers

private theorem complex_sqrt_mul_self (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
  rw [Complex.sqrt]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [← Complex.cpow_add _ _ hz]; norm_num

private theorem commute_zpow_of_commute {N : ℕ} {C K : Matrix (Fin N) (Fin N) ℂ} {i : ℤ}
    (hCK : C * K = K * C) (hi : 0 ≤ i ∨ IsUnit K) : C * K ^ i = K ^ i * C := by
  have hcomm : Commute C K := hCK
  rcases hi with hi | hK
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    rw [zpow_natCast]; exact (hcomm.pow_right k).eq
  · have hKdet : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hK
    have hinv : ∀ {A : Matrix (Fin N) (Fin N) ℂ}, C * A = A * C → IsUnit A.det →
        C * A⁻¹ = A⁻¹ * C := fun {A} hCA hAdet ↦ by
      calc C * A⁻¹
          = A⁻¹ * (A * C) * A⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mul]
        _ = A⁻¹ * C * (A * A⁻¹) := by rw [← hCA]; simp only [Matrix.mul_assoc]
        _ = A⁻¹ * C := by rw [Matrix.mul_nonsing_inv _ hAdet, Matrix.mul_one]
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
    · rw [zpow_natCast]; exact (hcomm.pow_right k).eq
    · rw [Matrix.zpow_neg hKdet k, zpow_natCast]
      exact hinv (hcomm.pow_right k).eq (by rw [Matrix.det_pow]; exact hKdet.pow k)

private theorem mulVec_vecMulVec_ext1 {M N : ℕ} (r : Fin M → ℂ) (s v : Fin N → ℂ) :
    vecMulVec r s *ᵥ v = (s ⬝ᵥ v) • r := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem vecMul_vecMulVec_ext1 {M N : ℕ} (w r : Fin M → ℂ) (s : Fin N → ℂ) :
    w ᵥ* vecMulVec r s = (w ⬝ᵥ r) • s := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_smul_right_ext1 {N : ℕ} (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem hasDerivAt_const_mulVec_ext1 {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {v : ℝ → Fin N → ℂ} {v' : Fin N → ℂ} {x : ℝ}
    (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' j) x) (i : Fin M) :
    HasDerivAt (fun t ↦ (A *ᵥ v t) i) ((A *ᵥ v') i) x := by
  simp_rw [mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hv j).const_mul (A i j)

private theorem hasDerivAt_vecMul_const_ext1 {M N : ℕ} {w : ℝ → Fin M → ℂ} {w' : Fin M → ℂ}
    (A : Matrix (Fin M) (Fin N) ℂ) {x : ℝ}
    (hw : ∀ i, HasDerivAt (fun t ↦ w t i) (w' i) x) (j : Fin N) :
    HasDerivAt (fun t ↦ (w t ᵥ* A) j) ((w' ᵥ* A) j) x := by
  simp_rw [vecMul, dotProduct]
  exact HasDerivAt.fun_sum fun i _ ↦ (hw i).mul_const (A i j)

private theorem diagonal_dotProduct_two_smul {N : ℕ} (c : Fin N → ℂ) (w u : Fin N → ℂ) :
    (fun a ↦ Complex.sqrt (2 * c a) * w a) ⬝ᵥ (fun a ↦ Complex.sqrt (2 * c a) * u a) =
      w ⬝ᵥ ((2 : ℂ) • (Matrix.diagonal c *ᵥ u)) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc (Complex.sqrt (2 * c a) * w a) * (Complex.sqrt (2 * c a) * u a)
      = (Complex.sqrt (2 * c a) * Complex.sqrt (2 * c a)) * (w a * u a) := by ring
    _ = w a * (2 * (c a * u a)) := by rw [complex_sqrt_mul_self (2 * c a)]; ring

end Ext1Helpers

/-! ### 2. Proposition 2.2 (`\eqref{2dpKP-t+}`, `\eqref{2pKP+11}`) -/

section Proposition22

/-- Continuous `x`-derivative of `M` under the first-type extended dispersion relations:
`M_x = r s^T + C(x) M + M C(x)`. -/
theorem hasDerivAt_cauchyMatrix_ext1 {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, C x * K = K * C x) (hCL : ∀ x, C x * L = L * C x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x + C x *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L + s n m x ᵥ* C x) b) x)
    (n m : ℤ) (x : ℝ) (a b : Fin N) :
    HasDerivAt (fun t ↦ M n m t a b)
      ((vecMulVec (r n m x) (s n m x) + C x * M n m x + M n m x * C x) a b) x := by
  let M' := vecMulVec (r n m x) (s n m x) + C x * M n m x + M n m x * C x
  let R' := vecMulVec (K *ᵥ r n m x + C x *ᵥ r n m x) (s n m x) +
    vecMulVec (r n m x) (s n m x ᵥ* L + s n m x ᵥ* C x)
  have hM' : K * M' + M' * L = R' := by
    have h1 : K * C x * M n m x = C x * (K * M n m x) := by rw [← hCK x, Matrix.mul_assoc]
    have h2 : M n m x * C x * L = (M n m x * L) * C x := by
      rw [Matrix.mul_assoc, hCL x, ← Matrix.mul_assoc]
    calc K * M' + M' * L
        = vecMulVec (K *ᵥ r n m x) (s n m x) + vecMulVec (r n m x) (s n m x ᵥ* L) +
            C x * (K * M n m x + M n m x * L) + (K * M n m x + M n m x * L) * C x := by
          dsimp [M']
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
          rw [← Matrix.mul_assoc K (C x), h1, h2]
          simp only [Matrix.mul_assoc]
          abel
      _ = R' := by
          rw [hSylv n m x]
          dsimp [R']
          rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_add,
            Matrix.add_vecMulVec]
          abel
  exact sylvester_hasDerivAt (R' := R') hKL (fun t ↦ hSylv n m t)
    (hasDerivAt_vecMulVec_entry (u' := fun _ ↦ K *ᵥ r n m x + C x *ᵥ r n m x)
      (v' := fun _ ↦ s n m x ᵥ* L + s n m x ᵥ* C x) (hrx n m x) (hsx n m x)) hM' a b

private theorem hasDerivAt_one_add_cauchyMatrix_ext1 {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, C x * K = K * C x) (hCL : ∀ x, C x * L = L * C x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x + C x *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L + s n m x ᵥ* C x) b) x)
    (n m : ℤ) (x : ℝ) (c d : Fin N) :
    HasDerivAt (fun t ↦ (1 + M n m t) c d)
      ((vecMulVec (r n m x) (s n m x) + C x * M n m x + M n m x * C x) c d) x :=
  ((hasDerivAt_const x ((1 : Matrix (Fin N) (Fin N) ℂ) c d)).add
    (hasDerivAt_cauchyMatrix_ext1 hKL hSylv hCK hCL hrx hsx n m x c d)).congr_deriv
    (zero_add _)

/-- Continuous `x`-derivative of `u^{(i)}` under the first-type extended dispersion relations. -/
theorem hasDerivAt_cauchyAuxU_ext1 {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, C x * K = K * C x) (hCL : ∀ x, C x * L = L * C x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x + C x *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L + s n m x ᵥ* C x) b) x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K) (hM : IsUnit (1 + M n m x))
    (a : Fin N) :
    HasDerivAt (fun t ↦ cauchyAuxU K M r i n m t a)
      (((cauchyAuxU K M r (i + 1) n m x -
        cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x +
        (1 + M n m x)⁻¹ *ᵥ (C x *ᵥ cauchyAuxU K M r i n m x -
          M n m x *ᵥ (C x *ᵥ cauchyAuxU K M r i n m x))) : Fin N → ℂ) a) x := by
  let M' := vecMulVec (r n m x) (s n m x) + C x * M n m x + M n m x * C x
  have hInv : ∀ c d, HasDerivAt (fun t ↦ (1 + M n m t)⁻¹ c d)
      ((-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) c d) x :=
    fun c d ↦ hasDerivAt_matrix_inv_entry
      (hasDerivAt_one_add_cauchyMatrix_ext1 hKL hSylv hCK hCL hrx hsx n m x) hM c d
  have hcomm : C x * K ^ i = K ^ i * C x := commute_zpow_of_commute (hCK x) hi
  have hKr : ∀ d, HasDerivAt (fun t ↦ (K ^ i *ᵥ r n m t) d)
      ((K ^ (i + 1) *ᵥ r n m x + C x *ᵥ (K ^ i *ᵥ r n m x)) d) x := by
    intro d
    refine (hasDerivAt_const_mulVec_ext1 (K ^ i) (hrx n m x) d).congr_deriv ?_
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← zpow_add_one_of_nonneg_or_isUnit hi,
      Pi.add_apply]
    congr 1
    calc (K ^ i *ᵥ (C x *ᵥ r n m x)) d
        = ((K ^ i * C x) *ᵥ r n m x) d := by rw [Matrix.mulVec_mulVec]
      _ = (C x *ᵥ (K ^ i *ᵥ r n m x)) d := by rw [← hcomm, ← Matrix.mulVec_mulVec]
  have hu := hasDerivAt_mulVec_entry
    (A' := fun _ ↦ -(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹)
    (v' := fun _ ↦ K ^ (i + 1) *ᵥ r n m x + C x *ᵥ (K ^ i *ᵥ r n m x)) hInv hKr a
  set ui := cauchyAuxU K M r i n m x
  have hui_eq : K ^ i *ᵥ r n m x = (1 + M n m x) *ᵥ ui := (one_add_mulVec_auxU K r hM).symm
  have hu0 : (1 + M n m x)⁻¹ *ᵥ r n m x = cauchyAuxU K M r 0 n m x := by
    rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  have hS0 : s n m x ⬝ᵥ ui = cauchyScalar K L M r s i 0 n m x :=
    (cauchyScalar_zero_right K L M r s i n m x).symm
  have hterm1 : (-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) *ᵥ (K ^ i *ᵥ r n m x) =
      -(cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x) -
        (1 + M n m x)⁻¹ *ᵥ (C x *ᵥ (M n m x *ᵥ ui) + M n m x *ᵥ (C x *ᵥ ui)) := by
    have hM'ui : M' *ᵥ ui = cauchyScalar K L M r s i 0 n m x • r n m x +
        (C x *ᵥ (M n m x *ᵥ ui) + M n m x *ᵥ (C x *ᵥ ui)) := by
      dsimp [M']
      rw [Matrix.add_mulVec, Matrix.add_mulVec, mulVec_vecMulVec_ext1, hS0,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, add_assoc]
    calc (-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) *ᵥ (K ^ i *ᵥ r n m x)
        = -((1 + M n m x)⁻¹ *ᵥ (M' *ᵥ ui)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
          rfl
      _ = -(cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x) -
            (1 + M n m x)⁻¹ *ᵥ (C x *ᵥ (M n m x *ᵥ ui) + M n m x *ᵥ (C x *ᵥ ui)) := by
          rw [hM'ui, Matrix.mulVec_add, Matrix.mulVec_smul, hu0, neg_add, sub_eq_add_neg]
  have hterm2 : (1 + M n m x)⁻¹ *ᵥ (K ^ (i + 1) *ᵥ r n m x + C x *ᵥ (K ^ i *ᵥ r n m x)) =
      cauchyAuxU K M r (i + 1) n m x +
        (1 + M n m x)⁻¹ *ᵥ (C x *ᵥ ui + C x *ᵥ (M n m x *ᵥ ui)) := by
    rw [hui_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_add]
    rfl
  have hsum : (-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) *ᵥ (K ^ i *ᵥ r n m x) +
      (1 + M n m x)⁻¹ *ᵥ (K ^ (i + 1) *ᵥ r n m x + C x *ᵥ (K ^ i *ᵥ r n m x)) =
      cauchyAuxU K M r (i + 1) n m x -
        cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x +
        (1 + M n m x)⁻¹ *ᵥ (C x *ᵥ ui - M n m x *ᵥ (C x *ᵥ ui)) := by
    rw [hterm1, hterm2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub]
    abel
  exact hu.congr_deriv (congrFun hsum a)

/-- Continuous `x`-derivative of `w^{(j)}` under the first-type extended dispersion relations. -/
theorem hasDerivAt_cauchyAuxW_ext1 {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, C x * K = K * C x) (hCL : ∀ x, C x * L = L * C x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x + C x *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L + s n m x ᵥ* C x) b) x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L) (hM : IsUnit (1 + M n m x))
    (b : Fin N) :
    HasDerivAt (fun t ↦ cauchyAuxW L M s j n m t b)
      (((cauchyAuxW L M s (j + 1) n m x -
        cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x +
        (cauchyAuxW L M s j n m x ᵥ* C x -
          (cauchyAuxW L M s j n m x ᵥ* C x) ᵥ* M n m x) ᵥ* (1 + M n m x)⁻¹) : Fin N → ℂ) b) x := by
  let M' := vecMulVec (r n m x) (s n m x) + C x * M n m x + M n m x * C x
  have hInv : ∀ c d, HasDerivAt (fun t ↦ (1 + M n m t)⁻¹ c d)
      ((-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) c d) x :=
    fun c d ↦ hasDerivAt_matrix_inv_entry
      (hasDerivAt_one_add_cauchyMatrix_ext1 hKL hSylv hCK hCL hrx hsx n m x) hM c d
  have hcomm : C x * L ^ j = L ^ j * C x := commute_zpow_of_commute (hCL x) hj
  have hsL : ∀ c, HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) c)
      ((s n m x ᵥ* L ^ (j + 1) + (s n m x ᵥ* L ^ j) ᵥ* C x) c) x := by
    intro c
    refine (hasDerivAt_vecMul_const_ext1 (L ^ j) (hsx n m x) c).congr_deriv ?_
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, ← zpow_one_add_of_nonneg_or_isUnit hj,
      Matrix.vecMul_vecMul (s n m x) (C x) (L ^ j), hcomm,
      ← Matrix.vecMul_vecMul (s n m x) (L ^ j) (C x), Pi.add_apply]
  have hw := hasDerivAt_vecMul_entry
    (w' := fun _ ↦ s n m x ᵥ* L ^ (j + 1) + (s n m x ᵥ* L ^ j) ᵥ* C x)
    (A' := fun _ ↦ -(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) hsL hInv b
  set wj := cauchyAuxW L M s j n m x
  have hwj_eq : s n m x ᵥ* L ^ j = wj ᵥ* (1 + M n m x) := (auxW_vecMul_one_add L s hM).symm
  have hw0 : s n m x ᵥ* (1 + M n m x)⁻¹ = cauchyAuxW L M s 0 n m x := by
    rw [cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]
  have hS0 : wj ⬝ᵥ r n m x = cauchyScalar K L M r s 0 j n m x :=
    (cauchyScalar_zero_left K L M r s j n m x).symm
  have hterm1 : (s n m x ᵥ* L ^ (j + 1) + (s n m x ᵥ* L ^ j) ᵥ* C x) ᵥ* (1 + M n m x)⁻¹ =
      cauchyAuxW L M s (j + 1) n m x +
        (wj ᵥ* C x + (wj ᵥ* M n m x) ᵥ* C x) ᵥ* (1 + M n m x)⁻¹ := by
    rw [hwj_eq, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.add_vecMul, Matrix.add_vecMul]
    rfl
  have hterm2 : (s n m x ᵥ* L ^ j) ᵥ* (-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) =
      -(cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x) -
        ((wj ᵥ* C x) ᵥ* M n m x + (wj ᵥ* M n m x) ᵥ* C x) ᵥ* (1 + M n m x)⁻¹ := by
    have hwjM' : wj ᵥ* M' = cauchyScalar K L M r s 0 j n m x • s n m x +
        ((wj ᵥ* C x) ᵥ* M n m x + (wj ᵥ* M n m x) ᵥ* C x) := by
      dsimp [M']
      rw [Matrix.vecMul_add, Matrix.vecMul_add, vecMul_vecMulVec_ext1, hS0,
        ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, add_assoc]
    calc (s n m x ᵥ* L ^ j) ᵥ* (-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹)
        = -((wj ᵥ* M') ᵥ* (1 + M n m x)⁻¹) := by
          rw [← Matrix.vecMul_vecMul (s n m x ᵥ* L ^ j), Matrix.neg_mul, Matrix.vecMul_neg,
            ← Matrix.vecMul_vecMul (s n m x ᵥ* L ^ j), Matrix.neg_vecMul]
          rfl
      _ = -(cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x) -
            ((wj ᵥ* C x) ᵥ* M n m x + (wj ᵥ* M n m x) ᵥ* C x) ᵥ* (1 + M n m x)⁻¹ := by
          rw [hwjM', Matrix.add_vecMul, Matrix.smul_vecMul, hw0, neg_add, sub_eq_add_neg]
  have hsum : (s n m x ᵥ* L ^ (j + 1) + (s n m x ᵥ* L ^ j) ᵥ* C x) ᵥ* (1 + M n m x)⁻¹ +
      (s n m x ᵥ* L ^ j) ᵥ* (-(1 + M n m x)⁻¹ * M' * (1 + M n m x)⁻¹) =
      cauchyAuxW L M s (j + 1) n m x -
        cauchyScalar K L M r s 0 j n m x • cauchyAuxW L M s 0 n m x +
        (wj ᵥ* C x - (wj ᵥ* C x) ᵥ* M n m x) ᵥ* (1 + M n m x)⁻¹ := by
    rw [hterm1, hterm2, Matrix.add_vecMul, Matrix.add_vecMul, Matrix.sub_vecMul]
    abel
  exact hw.congr_deriv (congrFun hsum b)

/-- **Proposition 2.2 (`\eqref{2pKP+11}`)**: Continuous `x`-evolution of `S^{(i,j)}` under the
first-type extended dispersion relations:
`S^{(i,j)}_x = S^{(i,j+1)} + S^{(i+1,j)} - S^{(0,j)} S^{(i,0)} + w^{(j)} (2 C(x) u^{(i)})`. -/
theorem hasDerivAt_cauchyScalar_ext1 {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, C x * K = K * C x) (hCL : ∀ x, C x * L = L * C x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x + C x *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L + s n m x ᵥ* C x) b) x)
    {i j n m : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L) (hM : IsUnit (1 + M n m x)) :
    HasDerivAt (fun t ↦ cauchyScalar K L M r s i j n m t)
      (cauchyScalar K L M r s i (j + 1) n m x + cauchyScalar K L M r s (i + 1) j n m x -
        cauchyScalar K L M r s 0 j n m x * cauchyScalar K L M r s i 0 n m x +
        cauchyAuxW L M s j n m x ⬝ᵥ ((2 : ℂ) • (C x *ᵥ cauchyAuxU K M r i n m x))) x := by
  have hcomm : C x * L ^ j = L ^ j * C x := commute_zpow_of_commute (hCL x) hj
  have hsL : ∀ b, HasDerivAt (fun t ↦ (s n m t ᵥ* L ^ j) b)
      ((s n m x ᵥ* L ^ (j + 1) + (s n m x ᵥ* L ^ j) ᵥ* C x) b) x := by
    intro b
    refine (hasDerivAt_vecMul_const_ext1 (L ^ j) (hsx n m x) b).congr_deriv ?_
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, ← zpow_one_add_of_nonneg_or_isUnit hj,
      Matrix.vecMul_vecMul (s n m x) (C x) (L ^ j), hcomm,
      ← Matrix.vecMul_vecMul (s n m x) (L ^ j) (C x), Pi.add_apply]
  have hu := hasDerivAt_cauchyAuxU_ext1 hKL hSylv hCK hCL hrx hsx hi hM
  have hdot := hasDerivAt_dotProduct
    (u' := fun _ ↦ s n m x ᵥ* L ^ (j + 1) + (s n m x ᵥ* L ^ j) ᵥ* C x)
    (v' := fun _ ↦ cauchyAuxU K M r (i + 1) n m x -
      cauchyScalar K L M r s i 0 n m x • cauchyAuxU K M r 0 n m x +
      (1 + M n m x)⁻¹ *ᵥ (C x *ᵥ cauchyAuxU K M r i n m x -
        M n m x *ᵥ (C x *ᵥ cauchyAuxU K M r i n m x)))
    hsL hu
  refine hdot.congr_deriv ?_
  set ui := cauchyAuxU K M r i n m x
  set wj := cauchyAuxW L M s j n m x
  have hwj_eq : s n m x ᵥ* L ^ j = wj ᵥ* (1 + M n m x) := (auxW_vecMul_one_add L s hM).symm
  have hC1 : ((s n m x ᵥ* L ^ j) ᵥ* C x) ⬝ᵥ ui =
      wj ⬝ᵥ (C x *ᵥ ui) + wj ⬝ᵥ (M n m x *ᵥ (C x *ᵥ ui)) := by
    rw [hwj_eq, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.add_vecMul, add_dotProduct,
      Matrix.dotProduct_mulVec wj (C x) ui,
      Matrix.dotProduct_mulVec wj (M n m x) (C x *ᵥ ui),
      Matrix.dotProduct_mulVec (wj ᵥ* M n m x) (C x) ui]
  have hC2 : (s n m x ᵥ* L ^ j) ⬝ᵥ
      ((1 + M n m x)⁻¹ *ᵥ (C x *ᵥ ui - M n m x *ᵥ (C x *ᵥ ui))) =
      wj ⬝ᵥ (C x *ᵥ ui) - wj ⬝ᵥ (M n m x *ᵥ (C x *ᵥ ui)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, ← cauchyAuxW_def, dotProduct_sub]
    change wj ⬝ᵥ (C x *ᵥ ui) - wj ⬝ᵥ (M n m x *ᵥ (C x *ᵥ ui)) = _
    rw [Matrix.dotProduct_mulVec wj (C x) ui]
  have hCsum : ((s n m x ᵥ* L ^ j) ᵥ* C x) ⬝ᵥ ui +
      (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ (C x *ᵥ ui - M n m x *ᵥ (C x *ᵥ ui))) =
      wj ⬝ᵥ ((2 : ℂ) • (C x *ᵥ ui)) := by
    rw [hC1, hC2, dotProduct_smul_right_ext1]
    ring
  rw [add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul_right_ext1]
  change cauchyScalar K L M r s i (j + 1) n m x +
      ((s n m x ᵥ* L ^ j) ᵥ* C x) ⬝ᵥ ui +
      (cauchyScalar K L M r s (i + 1) j n m x -
        cauchyScalar K L M r s i 0 n m x * cauchyScalar K L M r s 0 j n m x +
        (s n m x ᵥ* L ^ j) ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ (C x *ᵥ ui - M n m x *ᵥ (C x *ᵥ ui)))) = _
  linear_combination hCsum

/-- Column-vector transpose variant of Proposition 2.2 matching
`r_x = (K + C(x)) r` and `s_x = (L + C(x))^T s` (`\eqref{2dpKP-t+}`). -/
theorem hasDerivAt_cauchyScalar_ext1_transpose {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, Commute (C x) K) (hCL : ∀ x, Commute (C x) L)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) (((K + C x) *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) (((L + C x)ᵀ *ᵥ s n m x) b) x)
    {i j n m : ℤ} {x : ℝ}
    (hi : 0 ≤ i ∨ IsUnit K) (hj : 0 ≤ j ∨ IsUnit L) (hM : IsUnit (1 + M n m x)) :
    HasDerivAt (fun t ↦ cauchyScalar K L M r s i j n m t)
      (cauchyScalar K L M r s i (j + 1) n m x + cauchyScalar K L M r s (i + 1) j n m x -
        cauchyScalar K L M r s 0 j n m x * cauchyScalar K L M r s i 0 n m x +
        cauchyAuxW L M s j n m x ⬝ᵥ ((2 : ℂ) • (C x *ᵥ cauchyAuxU K M r i n m x))) x := by
  refine hasDerivAt_cauchyScalar_ext1 hKL hSylv (fun x ↦ (hCK x).eq) (fun x ↦ (hCL x).eq)
    (fun n m x a ↦ by simpa [Matrix.add_mulVec] using hrx n m x a)
    (fun n m x b ↦ by
      simpa [Matrix.transpose_add, Matrix.add_mulVec, Matrix.mulVec_transpose] using hsx n m x b)
    hi hj hM

end Proposition22

/-! ### 3. First-type extended D\Delta^2 pKP and potential D\Delta^2 KP systems -/

section ExtendedFirstPKP

/-- Forward shift relation `\widetilde{\psi}_a - \widehat{\psi}_a =
(p - q - \widetilde{u} + \widehat{u}) \psi_a` for first-type squared eigenfunctions. -/
theorem extFirst_psi0_shift_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (a : Fin N) :
    let u := cauchyScalar K L M r s 0 0
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      Complex.sqrt (2 * c i t) * cauchyAuxU K M r 0 a b t i
    shiftN (psi a) n m x - shiftM (psi a) n m x =
      (p - q - shiftN u n m x + shiftM u n m x) * psi a n m x := by
  intro u psi
  have hna := congrFun (shiftN_cauchyAuxU_base (i := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) hM hMn) a
  have hma := congrFun (shiftM_cauchyAuxU_base (i := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) hM hMm) a
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    shiftN_apply, shiftM_apply] at hna hma
  dsimp only [u, psi]
  simp only [shiftN_apply, shiftM_apply]
  linear_combination Complex.sqrt (2 * c a x) * (hna - hma)

/-- Forward shift relation `\widehat{\phi}_a - \widetilde{\phi}_a =
(p - q - \widetilde{u} + \widehat{u}) \widehat{\widetilde{\phi}}_a` for first-type dual
squared eigenfunctions. -/
theorem extFirst_phi0_shift_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hMn : IsUnit (1 + shiftN M n m x)) (hMm : IsUnit (1 + shiftM M n m x))
    (hMnm : IsUnit (1 + shiftNM M n m x)) (a : Fin N) :
    let u := cauchyScalar K L M r s 0 0
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      Complex.sqrt (2 * c i t) * cauchyAuxW L M s 0 a b t i
    shiftM (phi a) n m x - shiftN (phi a) n m x =
      (p - q - shiftN u n m x + shiftM u n m x) * shiftNM (phi a) n m x := by
  intro u phi
  have hma := congrFun (shiftN_cauchyAuxW_base (j := 0) (n := n) (m := m + 1)
    hKL hSylv hrn hsn (Or.inl le_rfl) hMm hMnm) a
  have hna := congrFun (shiftM_cauchyAuxW_base (j := 0) (n := n + 1) (m := m)
    hKL hSylv hrm hsm (Or.inl le_rfl) hMn hMnm) a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    shiftN_apply, shiftM_apply] at hma hna
  dsimp only [u, phi]
  simp only [shiftN_apply, shiftM_apply, shiftNM_apply]
  linear_combination Complex.sqrt (2 * c a x) * (hma - hna)

/-- **First-type extended D\Delta^2 pKP system (`\eqref{2pKP+SCS1}`)** (`HasDerivAt` form). -/
theorem extFirst_pKP_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ t, Matrix.diagonal (fun a ↦ c a t) * K =
      K * Matrix.diagonal (fun a ↦ c a t))
    (hCL : ∀ t, Matrix.diagonal (fun a ↦ c a t) * L =
      L * Matrix.diagonal (fun a ↦ c a t))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a)
      ((K *ᵥ r n m x + Matrix.diagonal (fun i ↦ c i x) *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b)
      ((s n m x ᵥ* L + s n m x ᵥ* Matrix.diagonal (fun i ↦ c i x)) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n m x a
    HasDerivAt (fun t ↦ shiftM u n m t - shiftN u n m t)
      ((p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) +
        ((fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x))) x ∧
      (∀ a, shiftN (psi a) n m x - shiftM (psi a) n m x =
        (p - q - shiftN u n m x + shiftM u n m x) * psi a n m x) ∧
      (∀ a, shiftM (phi a) n m x - shiftN (phi a) n m x =
        (p - q - shiftN u n m x + shiftM u n m x) * shiftNM (phi a) n m x) := by
  intro u psi phi
  let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Matrix.diagonal (fun a ↦ c a t)
  have hum := hasDerivAt_cauchyScalar_ext1 (C := C) (i := 0) (j := 0)
    hKL hSylv hCK hCL hrx hsx (Or.inl le_rfl) (Or.inl le_rfl) hMm
  have hun := hasDerivAt_cauchyScalar_ext1 (C := C) (i := 0) (j := 0)
    hKL hSylv hCK hCL hrx hsx (Or.inl le_rfl) (Or.inl le_rfl) hMn
  have hn0 := shiftN_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inl le_rfl) hM hMn
  have hm0 := shiftM_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inl le_rfl) hM hMm
  have hnm_n := shiftN_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inl le_rfl) hMm hMnm
  have hnm_m := shiftM_cauchyScalar_base (i := 0) (j := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inl le_rfl) hMn hMnm
  refine ⟨(hum.sub hun).congr_deriv ?_,
    extFirst_psi0_shift_eq hKL hSylv hrn hrm hsn hsm hM hMn hMm,
    extFirst_phi0_shift_eq hKL hSylv hrn hrm hsn hsm hMn hMm hMnm⟩
  dsimp only [u, psi, phi] at hn0 hm0 hnm_n hnm_m ⊢
  simp only [shiftM_apply, shiftN_apply, shiftNM_apply, zero_add] at hn0 hm0 hnm_n hnm_m ⊢
  rw [diagonal_dotProduct_two_smul (fun a ↦ c a x)
      (cauchyAuxW L M s 0 n (m + 1) x) (cauchyAuxU K M r 0 n (m + 1) x),
    diagonal_dotProduct_two_smul (fun a ↦ c a x)
      (cauchyAuxW L M s 0 (n + 1) m x) (cauchyAuxU K M r 0 (n + 1) m x)]
  linear_combination -hm0 + hn0 - hnm_n + hnm_m

/-- **First-type extended D\Delta^2 pKP system (`\eqref{2pKP+SCS1}`)** (`deriv` form). -/
theorem extFirst_pKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ t, Matrix.diagonal (fun a ↦ c a t) * K =
      K * Matrix.diagonal (fun a ↦ c a t))
    (hCL : ∀ t, Matrix.diagonal (fun a ↦ c a t) * L =
      L * Matrix.diagonal (fun a ↦ c a t))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a)
      ((K *ᵥ r n m x + Matrix.diagonal (fun i ↦ c i x) *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b)
      ((s n m x ᵥ* L + s n m x ᵥ* Matrix.diagonal (fun i ↦ c i x)) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let u := cauchyScalar K L M r s 0 0
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n m x a
    deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) +
        ((fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x)) ∧
      (∀ a, shiftN (psi a) n m x - shiftM (psi a) n m x =
        (p - q - shiftN u n m x + shiftM u n m x) * psi a n m x) ∧
      (∀ a, shiftM (phi a) n m x - shiftN (phi a) n m x =
        (p - q - shiftN u n m x + shiftM u n m x) * shiftNM (phi a) n m x) :=
  have h := extFirst_pKP_hasDerivAt hKL hSylv hCK hCL hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm
  ⟨h.1.deriv, h.2.1, h.2.2⟩

/-- **First-type extended potential D\Delta^2 KP system (`\eqref{2pKP=1}`)** (`HasDerivAt` form). -/
theorem extFirst_potentialKP_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ t, Matrix.diagonal (fun a ↦ c a t) * K =
      K * Matrix.diagonal (fun a ↦ c a t))
    (hCL : ∀ t, Matrix.diagonal (fun a ↦ c a t) * L =
      L * Matrix.diagonal (fun a ↦ c a t))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a)
      ((K *ᵥ r n m x + Matrix.diagonal (fun i ↦ c i x) *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b)
      ((s n m x ᵥ* L + s n m x ᵥ* Matrix.diagonal (fun i ↦ c i x)) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s 0 0 a b t - p * (a : ℂ) - q * (b : ℂ)
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n m x a
    HasDerivAt (fun t ↦ shiftM upot n m t - shiftN upot n m t)
      ((shiftM upot n m x - shiftN upot n m x) *
        (upot n m x + shiftNM upot n m x - shiftM upot n m x - shiftN upot n m x) +
        ((fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x))) x ∧
      (∀ a, shiftN (psi a) n m x - shiftM (psi a) n m x =
        (shiftM upot n m x - shiftN upot n m x) * psi a n m x) ∧
      (∀ a, shiftM (phi a) n m x - shiftN (phi a) n m x =
        (shiftM upot n m x - shiftN upot n m x) * shiftNM (phi a) n m x) := by
  intro upot psi phi
  obtain ⟨h1, h2, h3⟩ :=
    extFirst_pKP_hasDerivAt hKL hSylv hCK hCL hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm
  have hdiff : shiftM upot n m x - shiftN upot n m x =
      p - q - shiftN (cauchyScalar K L M r s 0 0) n m x +
        shiftM (cauchyScalar K L M r s 0 0) n m x := by
    simp only [upot, shiftM_apply, shiftN_apply, Int.cast_add, Int.cast_one]
    ring
  refine ⟨?_, fun a ↦ by rw [h2 a, hdiff], fun a ↦ by rw [h3 a, hdiff]⟩
  rw [show (fun t ↦ shiftM upot n m t - shiftN upot n m t) =
      fun t ↦ (shiftM (cauchyScalar K L M r s 0 0) n m t -
        shiftN (cauchyScalar K L M r s 0 0) n m t) + (p - q) from by
    funext t; simp only [upot, shiftM_apply, shiftN_apply, Int.cast_add, Int.cast_one]; ring]
  refine (h1.add_const (p - q)).congr_deriv ?_
  simp only [upot, shiftM_apply, shiftN_apply, shiftNM_apply, Int.cast_add, Int.cast_one]
  ring

/-- **First-type extended potential D\Delta^2 KP system (`\eqref{2pKP=1}`)** (`deriv` form). -/
theorem extFirst_potentialKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ t, Matrix.diagonal (fun a ↦ c a t) * K =
      K * Matrix.diagonal (fun a ↦ c a t))
    (hCL : ∀ t, Matrix.diagonal (fun a ↦ c a t) * L =
      L * Matrix.diagonal (fun a ↦ c a t))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a)
      ((K *ᵥ r n m x + Matrix.diagonal (fun i ↦ c i x) *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b)
      ((s n m x ᵥ* L + s n m x ᵥ* Matrix.diagonal (fun i ↦ c i x)) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x)) :
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s 0 0 a b t - p * (a : ℂ) - q * (b : ℂ)
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n m x a
    deriv (fun t ↦ shiftM upot n m t - shiftN upot n m t) x =
      (shiftM upot n m x - shiftN upot n m x) *
        (upot n m x + shiftNM upot n m x - shiftM upot n m x - shiftN upot n m x) +
        ((fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x)) ∧
      (∀ a, shiftN (psi a) n m x - shiftM (psi a) n m x =
        (shiftM upot n m x - shiftN upot n m x) * psi a n m x) ∧
      (∀ a, shiftM (phi a) n m x - shiftN (phi a) n m x =
        (shiftM upot n m x - shiftN upot n m x) * shiftNM (phi a) n m x) :=
  have h := extFirst_potentialKP_hasDerivAt hKL hSylv hCK hCL hrn hrm hrx hsn hsm hsx
    hM hMn hMm hMnm
  ⟨h.1.deriv, h.2.1, h.2.2⟩

end ExtendedFirstPKP

end Papers.arxiv_2406_18101
