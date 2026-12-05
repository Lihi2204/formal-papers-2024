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
public import Papers.arxiv_2406_18101.ExtendedFirstType
public import Papers.arxiv_2406_18101.SemiDiscreteKP
public import Papers.arxiv_2406_18101.SemiDiscreteKPBilinear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Ring

/-!
# First-Type Extended pmKP, SKP, and Bilinear KP Systems (Section 2.2)

Formalization of the first-type extended D\Delta^2 pmKP (`\eqref{2pmKP-1+scs}`), D\Delta^2 SKP
(`\eqref{2SKP+scs=1}`), and extended bilinear D\Delta^2 KP (`\eqref{2dpKP-tt-1}`,
`\eqref{2dkpscs-1}`–`\eqref{2dkpscs}`) systems in Section 2.2 of `arXiv:2406.18101v1`:

1. **First-type extended D\Delta^2 pmKP system (`\eqref{2pmKP-1+scs}`)**: Extended modified
   system for `v = 1 - S^{(-1,0)}` with `\psi_a = \sqrt{2 c_a(x)} [u^{(-1)}]_a` and
   `\phi_a = \sqrt{2 c_a(x)} [w^{(0)}]_a`.
2. **First-type extended D\Delta^2 SKP system (`\eqref{2SKP+scs=1}`)**: Extended Schwarzian
   system for `z = S^{(-1,-1)} - n / p - m / q - h_0 / r_0` with repaired cross-multiplication
   factors `p, q` in the second equation.
3. **Extended bilinear D\Delta^2 KP system (`\eqref{2dpKP-tt-1}`, `\eqref{2dkpscs-1}`,
   `\eqref{2kpscs-C1}`, `\eqref{2kpscs-C2}`, `\eqref{2dkpscs}`)**: Tau-function derivative
   `\tau_x = \tau (u + 2 \mathrm{tr}(C(x) M (I + M)^{-1}))`, bilinear equations for
   `(\tau, \sigma, \rho^*)`, and the gauge-normalized bilinear system.

## Main declarations

* `extFirst_pmKP_eq`: First-type extended D\Delta^2 pmKP system.
* `extFirst_SKP_eq`: First-type extended D\Delta^2 SKP system.
* `hasDerivAt_cauchyTau_ext1`, `extFirst_bilinear_sigma_eq`, `extFirst_bilinear_rhoStar_eq`,
  `extFirst_bilinear_tau_eq`, `extFirst_bilinear_gaugeNormalized_eq`: Extended bilinear
  D\Delta^2 KP system.

## Source correspondence

Corresponds to Section 2.2 (`\eqref{2pmKP-1+scs}`–`\eqref{2dkpscs}`) of `arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

section Helpers

private theorem complex_sqrt_sq_ext1 (z : ℂ) : Complex.sqrt z * Complex.sqrt z = z := by
  rw [Complex.sqrt]
  by_cases hz : z = 0
  · subst hz; simp
  · rw [← Complex.cpow_add _ _ hz]; norm_num

private theorem dotProduct_smul_left_sys {N : ℕ} (c : ℂ) (u v : Fin N → ℂ) :
    (c • u) ⬝ᵥ v = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem dotProduct_smul_right_sys {N : ℕ} (u : Fin N → ℂ) (c : ℂ) (v : Fin N → ℂ) :
    u ⬝ᵥ (c • v) = c * (u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem vecMul_vecMulVec_sys {M N : ℕ} (w r : Fin M → ℂ) (s : Fin N → ℂ) :
    w ᵥ* vecMulVec r s = (w ⬝ᵥ r) • s := by
  ext j
  simp only [vecMul, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private theorem diagonal_dotProduct_two_sys {N : ℕ} (c : Fin N → ℂ) (w u : Fin N → ℂ) :
    (fun a ↦ Complex.sqrt (2 * c a) * w a) ⬝ᵥ (fun a ↦ Complex.sqrt (2 * c a) * u a) =
      w ⬝ᵥ ((2 : ℂ) • (Matrix.diagonal c *ᵥ u)) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc (Complex.sqrt (2 * c a) * w a) * (Complex.sqrt (2 * c a) * u a)
      = (Complex.sqrt (2 * c a) * Complex.sqrt (2 * c a)) * (w a * u a) := by ring
    _ = w a * (2 * (c a * u a)) := by rw [complex_sqrt_sq_ext1 (2 * c a)]; ring

end Helpers

/-! ### 1. First-type extended D\Delta^2 pmKP system (`\eqref{2pmKP-1+scs}`) -/

section ExtendedFirstPMKP

private theorem extFirst_v_shift_aux {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
  have hn_m1 : cauchyScalar K L M r s (-1) 1 (n + 1) m x =
      p * (v n m x - shiftN v n m x) - shiftN v n m x * u n m x := by
    have hS := shiftN_cauchyScalar_base (i := -1) (j := 0) hKL hSylv hrn hsn
      (Or.inr hK) (Or.inl le_rfl) hM hMn
    rw [show (-1 : ℤ) + 1 = 0 from rfl, zero_add] at hS
    dsimp only [u, v] at hS ⊢
    simp only [shiftN_apply] at hS ⊢
    linear_combination -hS
  have hm_m1 : cauchyScalar K L M r s (-1) 1 n (m + 1) x =
      q * (v n m x - shiftM v n m x) - shiftM v n m x * u n m x := by
    have hS := shiftM_cauchyScalar_base (i := -1) (j := 0) hKL hSylv hrm hsm
      (Or.inr hK) (Or.inl le_rfl) hM hMm
    rw [show (-1 : ℤ) + 1 = 0 from rfl, zero_add] at hS
    dsimp only [u, v] at hS ⊢
    simp only [shiftM_apply] at hS ⊢
    linear_combination -hS
  have hnm1 : cauchyScalar K L M r s (-1) 1 (n + 1) (m + 1) x =
      p * (shiftM v n m x - shiftNM v n m x) - shiftNM v n m x * shiftM u n m x := by
    have hS := shiftN_cauchyScalar_base (i := -1) (j := 0) (n := n) (m := m + 1)
      hKL hSylv hrn hsn (Or.inr hK) (Or.inl le_rfl) hMm hMnm
    rw [show (-1 : ℤ) + 1 = 0 from rfl, zero_add] at hS
    dsimp only [u, v] at hS ⊢
    simp only [shiftN_apply, shiftM_apply, shiftNM_apply] at hS ⊢
    linear_combination -hS
  have hnm2 : cauchyScalar K L M r s (-1) 1 (n + 1) (m + 1) x =
      q * (shiftN v n m x - shiftNM v n m x) - shiftNM v n m x * shiftN u n m x := by
    have hS := shiftM_cauchyScalar_base (i := -1) (j := 0) (n := n + 1) (m := m)
      hKL hSylv hrm hsm (Or.inr hK) (Or.inl le_rfl) hMn hMnm
    rw [show (-1 : ℤ) + 1 = 0 from rfl, zero_add] at hS
    dsimp only [u, v] at hS ⊢
    simp only [shiftN_apply, shiftM_apply, shiftNM_apply] at hS ⊢
    linear_combination -hS
  exact ⟨hn_m1, hm_m1, by linear_combination -hnm1 + hnm2⟩

private theorem extFirst_psim1_shift_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) :
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r (-1) n m x a
    (∀ a, shiftN (psi a) n m x = p * psi a n m x +
      shiftN v n m x * (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a)) ∧
    (∀ a, shiftM (psi a) n m x = q * psi a n m x +
      shiftM v n m x * (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a)) := by
  intro v psi
  have hun := shiftN_cauchyAuxU_base (i := -1) hKL hSylv hrn hsn (Or.inr hK) hM hMn
  have hum := shiftM_cauchyAuxU_base (i := -1) hKL hSylv hrm hsm (Or.inr hK) hM hMm
  refine ⟨fun a ↦ ?_, fun a ↦ ?_⟩
  · have hna := congrFun hun a
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftN_apply] at hna ⊢
    rw [show (-1 : ℤ) + 1 = 0 from rfl] at hna
    dsimp only [v, psi]
    linear_combination Complex.sqrt (2 * c a x) * hna
  · have hma := congrFun hum a
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftM_apply] at hma ⊢
    rw [show (-1 : ℤ) + 1 = 0 from rfl] at hma
    dsimp only [v, psi]
    linear_combination Complex.sqrt (2 * c a x) * hma

/-- **First-type extended D\Delta^2 pmKP system (`\eqref{2pmKP-1+scs}`)**:
all three coupled differential-difference equations for `v = 1 - S^{(-1,0)}`, `\psi`, `\phi`. -/
theorem extFirst_pmKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x))
    (hvn : shiftN (fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t) n m x ≠ 0)
    (hvm : shiftM (fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t) n m x ≠ 0)
    (hvnm : shiftNM (fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t) n m x ≠ 0) :
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r (-1) n m x a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n m x a
    ((p * shiftM v n m x - q * shiftN v n m x) / shiftNM v n m x -
      (deriv (fun t ↦ shiftN v n m t) x + p * v n m x) / shiftN v n m x +
      (deriv (fun t ↦ shiftM v n m t) x + q * v n m x) / shiftM v n m x =
      ((fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x)) / shiftN v n m x -
        ((fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x)) / shiftM v n m x) ∧
    (∀ a, (shiftM (phi a) n m x - shiftN (phi a) n m x) * shiftNM v n m x =
      shiftNM (phi a) n m x * (p * shiftM v n m x - q * shiftN v n m x)) ∧
    (∀ a, shiftN (psi a) n m x * shiftM v n m x - shiftM (psi a) n m x * shiftN v n m x =
      psi a n m x * (p * shiftM v n m x - q * shiftN v n m x)) := by
  intro v psi phi
  let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Matrix.diagonal (fun a ↦ c a t)
  set u := cauchyScalar K L M r s 0 0
  obtain ⟨hbn, hbm, hbnm⟩ :=
    extFirst_v_shift_aux hKL hK hSylv hrn hrm hsn hsm hM hMn hMm hMnm
  have hv_deriv : ∀ a b, IsUnit (1 + M a b x) →
      deriv (fun t ↦ v a b t) x =
        -cauchyScalar K L M r s (-1) 1 a b x - u a b x * v a b x -
          (fun i ↦ phi i a b x) ⬝ᵥ (fun i ↦ psi i a b x) := by
    intro a b hMab
    have hS := hasDerivAt_cauchyScalar_ext1 (C := C) (i := -1) (j := 0) (n := a) (m := b)
      hKL hSylv hCK hCL hrx hsx (Or.inr hK) (Or.inl le_rfl) hMab
    have hdot := diagonal_dotProduct_two_sys (fun i ↦ c i x)
      (cauchyAuxW L M s 0 a b x) (cauchyAuxU K M r (-1) a b x)
    exact ((hasDerivAt_const x (1 : ℂ)).sub hS).congr_deriv
      (by rw [show (-1 : ℤ) + 1 = 0 from rfl, zero_add, hdot]
          dsimp only [C, u, v, phi, psi]; ring) |>.deriv
  have hvn_eq : deriv (fun t ↦ shiftN v n m t) x + p * v n m x =
      shiftN v n m x * (p + u n m x - shiftN u n m x) -
        (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x) := by
    have hdn : deriv (fun t ↦ shiftN v n m t) x = deriv (fun t ↦ v (n + 1) m t) x := rfl
    rw [hdn, hv_deriv (n + 1) m hMn, hbn]
    dsimp only [u, v]; simp only [shiftN_apply]; ring
  have hvm_eq : deriv (fun t ↦ shiftM v n m t) x + q * v n m x =
      shiftM v n m x * (q + u n m x - shiftM u n m x) -
        (fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) := by
    have hdm : deriv (fun t ↦ shiftM v n m t) x = deriv (fun t ↦ v n (m + 1) t) x := rfl
    rw [hdm, hv_deriv n (m + 1) hMm, hbm]
    dsimp only [u, v]; simp only [shiftM_apply]; ring
  have hvnm_eq : p * shiftM v n m x - q * shiftN v n m x =
      shiftNM v n m x * (p - q + shiftM u n m x - shiftN u n m x) := by rw [hbnm]; ring
  have hphi_shift := extFirst_phi0_shift_eq (c := c) hKL hSylv hrn hrm hsn hsm hMn hMm hMnm
  obtain ⟨hpsin, hpsim⟩ :=
    extFirst_psim1_shift_eq (c := c) hKL hK hSylv hrn hrm hsn hsm hM hMn hMm
  refine ⟨?_, fun a ↦ ?_, fun a ↦ by rw [hpsin a, hpsim a]; ring⟩
  · rw [hvnm_eq, hvn_eq, hvm_eq, mul_div_cancel_left₀ _ hvnm, sub_div, sub_div,
      mul_div_cancel_left₀ _ hvn, mul_div_cancel_left₀ _ hvm]; ring
  · rw [hphi_shift a, hbnm]; ring

end ExtendedFirstPMKP

/-! ### 2. First-type extended D\Delta^2 SKP system (`\eqref{2SKP+scs=1}`) -/

section ExtendedFirstSKP

/-- **First-type extended D\Delta^2 SKP system (`\eqref{2SKP+scs=1}`)**:
all three coupled differential-difference equations for
`z = S^{(-1,-1)} - n / p - m / q - h_0 / r_0`, `\psi`, `\phi`
(with repaired cross-multiplication factors `p, q` in the second equation). -/
theorem extFirst_SKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q h₀ r₀ : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K) (hL : IsUnit L)
    (hp : p ≠ 0) (hq : q ≠ 0)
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x))
    (hvn : 1 - cauchyScalar K L M r s (-1) 0 (n + 1) m x ≠ 0)
    (hvnm : 1 - cauchyScalar K L M r s (-1) 0 (n + 1) (m + 1) x ≠ 0)
    (hw0 : 1 - cauchyScalar K L M r s 0 (-1) n m x ≠ 0)
    (hwn : 1 - cauchyScalar K L M r s 0 (-1) (n + 1) m x ≠ 0) :
    let z : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L M r s (-1) (-1) a b t - (a : ℂ) / p - (b : ℂ) / q - h₀ / r₀
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxU K M r (-1) n m x a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a n m x ↦
      Complex.sqrt (2 * c a x) * cauchyAuxW L M s (-1) n m x a
    ((1 - deriv (fun t ↦ shiftM z n m t) x +
        (fun a ↦ shiftM (phi a) n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x)) /
      (1 - deriv (fun t ↦ shiftN z n m t) x +
        (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftN (psi a) n m x)) =
      ((z n m x - shiftM z n m x) * (shiftM z n m x - shiftNM z n m x)) /
        ((z n m x - shiftN z n m x) * (shiftN z n m x - shiftNM z n m x))) ∧
    (∀ a, q * (shiftN z n m x - shiftNM z n m x) *
        (shiftM (phi a) n m x - p * shiftNM (phi a) n m x) =
      p * (shiftM z n m x - shiftNM z n m x) *
        (shiftN (phi a) n m x - q * shiftNM (phi a) n m x)) ∧
    (∀ a, (shiftM (psi a) n m x - q * psi a n m x) * (p * (z n m x - shiftN z n m x)) =
      q * (z n m x - shiftM z n m x) * (shiftN (psi a) n m x - p * psi a n m x)) := by
  intro z psi phi
  let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Matrix.diagonal (fun a ↦ c a t)
  set v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s (-1) 0 a b t
  set w : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L M r s 0 (-1) a b t
  have hzx : ∀ a b, IsUnit (1 + M a b x) →
      1 - deriv (fun t ↦ z a b t) x + (fun i ↦ phi i a b x) ⬝ᵥ (fun i ↦ psi i a b x) =
        v a b x * w a b x := by
    intro a b hMab
    have hS := hasDerivAt_cauchyScalar_ext1 (C := C) (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hCK hCL hrx hsx (Or.inr hK) (Or.inr hL) hMab
    have hdot := diagonal_dotProduct_two_sys (fun i ↦ c i x)
      (cauchyAuxW L M s (-1) a b x) (cauchyAuxU K M r (-1) a b x)
    have hz := (((hS.sub_const ((a : ℂ) / p)).sub_const ((b : ℂ) / q)).sub_const
      (h₀ / r₀)).congr_deriv (by rw [show (-1 : ℤ) + 1 = 0 from rfl])
    rw [hz.deriv]
    dsimp only [C, phi, psi, v, w]
    rw [hdot]; ring
  have hpz : ∀ a b, IsUnit (1 + M a b x) → IsUnit (1 + shiftN M a b x) →
      p * (z a b x - shiftN z a b x) = shiftN v a b x * w a b x := by
    intro a b hMab hMnab
    have hS := shiftN_cauchyScalar_base (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrn hsn (Or.inr hK) (Or.inr hL) hMab hMnab
    rw [show (-1 : ℤ) + 1 = 0 from rfl, shiftN_apply, shiftN_apply] at hS
    rw [show z a b x - shiftN z a b x = cauchyScalar K L M r s (-1) (-1) a b x -
        cauchyScalar K L M r s (-1) (-1) (a + 1) b x + 1 / p from by
      simp only [z, shiftN_apply, Int.cast_add, Int.cast_one]; ring,
      mul_add, mul_one_div_cancel hp]
    dsimp only [v, w]; simp only [shiftN_apply]; linear_combination -hS
  have hqz : ∀ a b, IsUnit (1 + M a b x) → IsUnit (1 + shiftM M a b x) →
      q * (z a b x - shiftM z a b x) = shiftM v a b x * w a b x := by
    intro a b hMab hMmab
    have hS := shiftM_cauchyScalar_base (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrm hsm (Or.inr hK) (Or.inr hL) hMab hMmab
    rw [show (-1 : ℤ) + 1 = 0 from rfl, shiftM_apply, shiftM_apply] at hS
    rw [show z a b x - shiftM z a b x = cauchyScalar K L M r s (-1) (-1) a b x -
        cauchyScalar K L M r s (-1) (-1) a (b + 1) x + 1 / q from by
      simp only [z, shiftM_apply, Int.cast_add, Int.cast_one]; ring,
      mul_add, mul_one_div_cancel hq]
    dsimp only [v, w]; simp only [shiftM_apply]; linear_combination -hS
  have hq0 := hqz n m hM hMm
  have hpm := hpz n (m + 1) hMm hMnm
  have hp0 := hpz n m hM hMn
  have hqn := hqz (n + 1) m hMn hMnm
  simp only [shiftM_apply, shiftN_apply] at hq0 hpm hp0 hqn
  have hwm_n := shiftN_cauchyAuxW_base (j := -1) (n := n) (m := m + 1)
    hKL hSylv hrn hsn (Or.inr hL) hMm hMnm
  have hwn_m := shiftM_cauchyAuxW_base (j := -1) (n := n + 1) (m := m)
    hKL hSylv hrm hsm (Or.inr hL) hMn hMnm
  have hphim : ∀ a, shiftM (phi a) n m x - p * shiftNM (phi a) n m x =
      -shiftM w n m x * (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) (m + 1) x a) := by
    intro a
    have hma := congrFun hwm_n a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shiftN_apply] at hma
    rw [show (-1 : ℤ) + 1 = 0 from rfl] at hma
    dsimp only [phi, w]; simp only [shiftM_apply, shiftNM_apply]
    linear_combination Complex.sqrt (2 * c a x) * hma
  have hphin : ∀ a, shiftN (phi a) n m x - q * shiftNM (phi a) n m x =
      -shiftN w n m x * (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) (m + 1) x a) := by
    intro a
    have hna := congrFun hwn_m a
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, shiftM_apply] at hna
    rw [show (-1 : ℤ) + 1 = 0 from rfl] at hna
    dsimp only [phi, w]; simp only [shiftN_apply, shiftNM_apply]
    linear_combination Complex.sqrt (2 * c a x) * hna
  obtain ⟨hpsin, hpsim⟩ :=
    extFirst_psim1_shift_eq (c := c) hKL hK hSylv hrn hrm hsn hsm hM hMn hMm
  refine ⟨?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · have hpq0 : p * q ≠ 0 := mul_ne_zero hp hq
    simp only [shiftM_apply, shiftN_apply]
    rw [hzx n (m + 1) hMm, hzx (n + 1) m hMn]
    have hvw : (v n (m + 1) x * w n (m + 1) x) / (v (n + 1) m x * w (n + 1) m x) =
        ((shiftM v n m x * w n m x) * (shiftNM v n m x * shiftM w n m x)) /
          ((shiftN v n m x * w n m x) * (shiftNM v n m x * shiftN w n m x)) := by
      dsimp only [v, w]; simp only [shiftM_apply, shiftN_apply, shiftNM_apply]
      field_simp [hvn, hvnm, hw0, hwn]
    rw [hvw]
    simp only [shiftM_apply, shiftN_apply, shiftNM_apply]
    rw [← hq0, ← hpm, ← hp0, ← hqn]
    calc ((q * (z n m x - z n (m + 1) x)) * (p * (z n (m + 1) x - z (n + 1) (m + 1) x))) /
          ((p * (z n m x - z (n + 1) m x)) * (q * (z (n + 1) m x - z (n + 1) (m + 1) x)))
        = (p * q * ((z n m x - z n (m + 1) x) * (z n (m + 1) x - z (n + 1) (m + 1) x))) /
            (p * q * ((z n m x - z (n + 1) m x) * (z (n + 1) m x - z (n + 1) (m + 1) x))) := by
          ring
      _ = _ := mul_div_mul_left _ _ hpq0
  · simp only [shiftM_apply, shiftN_apply, shiftNM_apply] at hqn hpm hphim hphin ⊢
    rw [hqn, hphim a, hpm, hphin a]; ring
  · have hm1 : shiftM (psi a) n m x - q * psi a n m x =
        shiftM v n m x * (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a) :=
      sub_eq_iff_eq_add.mpr (by linear_combination hpsim a)
    have hn1 : shiftN (psi a) n m x - p * psi a n m x =
        shiftN v n m x * (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a) :=
      sub_eq_iff_eq_add.mpr (by linear_combination hpsin a)
    simp only [shiftM_apply, shiftN_apply] at hm1 hn1 ⊢
    rw [hm1, hp0, hq0, hn1]; ring

end ExtendedFirstSKP

/-! ### 3. Extended bilinear D\Delta^2 KP system (`\eqref{2dpKP-tt-1}`–`\eqref{2dkpscs}`) -/

section ExtendedFirstBilinear

private theorem trace_vecMulVec_sys {N : ℕ} (u v : Fin N → ℂ) :
    (vecMulVec u v).trace = v ⬝ᵥ u := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (u i) (v i)

private theorem det_one_add_vecMulVec_sys {N : ℕ} (u v : Fin N → ℂ) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  rw [show vecMulVec u v = replicateCol Unit u * replicateRow Unit v from by
    ext i j; simp [vecMulVec_apply, Matrix.mul_apply]]
  exact Matrix.det_one_add_replicateCol_mul_replicateRow u v

private theorem shift_cauchyTau_prod_ext1 {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {n m n' m' : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x)) :
    cauchyTau M n' m' x =
      cauchyTau M n m x * (1 + s n' m' x ⬝ᵥ cauchyAuxU K M r 0 n m x) := by
  have hAdet : IsUnit (1 + M n m x).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hfac : 1 + M n m x + vecMulVec (r n m x) (s n' m' x) =
      (1 + M n m x) * (1 + vecMulVec ((1 + M n m x)⁻¹ *ᵥ r n m x) (s n' m' x)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec]
  rw [cauchyTau_def, cauchyTau_def, hMshift, ← add_assoc, hfac, Matrix.det_mul,
    det_one_add_vecMulVec_sys, cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]

private theorem mul_inv_one_add_ext1 {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : IsUnit (1 + M)) : M * (1 + M)⁻¹ = 1 - (1 + M)⁻¹ := by
  have hAdet : IsUnit (1 + M).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  calc M * (1 + M)⁻¹
      = ((1 + M) - 1) * (1 + M)⁻¹ := by simp
    _ = (1 + M) * (1 + M)⁻¹ - 1 * (1 + M)⁻¹ := Matrix.sub_mul _ _ _
    _ = 1 - (1 + M)⁻¹ := by rw [Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mul]

private theorem shiftNM_s_sub_ext1 {N : ℕ} {L : Matrix (Fin N) (Fin N) ℂ}
    {s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ}
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (n m : ℤ) (x : ℝ) :
    (p - q) • shiftNM s n m x = shiftM s n m x - shiftN s n m x := by
  have hs1 : p • shiftNM s n m x - shiftNM s n m x ᵥ* L = shiftM s n m x := by
    simpa only [shiftNM_apply, shiftN_apply, shiftM_apply, Matrix.vecMul_sub,
      Matrix.vecMul_smul, Matrix.vecMul_one] using hsn n (m + 1) x
  have hs2 : q • shiftNM s n m x - shiftNM s n m x ᵥ* L = shiftN s n m x := by
    simpa only [shiftNM_apply, shiftN_apply, shiftM_apply, Matrix.vecMul_sub,
      Matrix.vecMul_smul, Matrix.vecMul_one] using hsm (n + 1) m x
  rw [sub_smul]
  exact sub_eq_sub_iff_add_eq_add.mpr (by linear_combination hs1 - hs2)

/-- Continuous `x`-derivative of `\tau` under the first-type extended dispersion relations
(`\eqref{2dpKP-tt-1}`, repaired):
`\tau_x = \tau (u + 2 \mathrm{tr}(C(x) M (I + M)^{-1}))`. -/
theorem hasDerivAt_cauchyTau_ext1 {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {C : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hCK : ∀ x, C x * K = K * C x) (hCL : ∀ x, C x * L = L * C x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x + C x *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L + s n m x ᵥ* C x) b) x)
    {n m : ℤ} {x : ℝ} (hM : IsUnit (1 + M n m x)) :
    HasDerivAt (fun t ↦ cauchyTau M n m t)
      (cauchyTau M n m x * (cauchyScalar K L M r s 0 0 n m x +
        2 * (C x * M n m x * (1 + M n m x)⁻¹).trace)) x := by
  have hOneM : ∀ c d, HasDerivAt (fun t ↦ (1 + M n m t) c d)
      ((vecMulVec (r n m x) (s n m x) + C x * M n m x + M n m x * C x) c d) x := fun c d ↦
    ((hasDerivAt_const x ((1 : Matrix (Fin N) (Fin N) ℂ) c d)).add
      (hasDerivAt_cauchyMatrix_ext1 hKL hSylv hCK hCL hrx hsx n m x c d)).congr_deriv
      (zero_add _)
  refine (hasDerivAt_matrix_det_of_isUnit hOneM hM).congr_deriv ?_
  have hMA : M n m x * (1 + M n m x)⁻¹ = 1 - (1 + M n m x)⁻¹ := mul_inv_one_add_ext1 hM
  have hAM : (1 + M n m x)⁻¹ * M n m x = 1 - (1 + M n m x)⁻¹ := by
    rw [inv_one_add_mul_self_eq hM, hMA]
  have htr1 : ((1 + M n m x)⁻¹ * vecMulVec (r n m x) (s n m x)).trace =
      cauchyScalar K L M r s 0 0 n m x := by
    rw [Matrix.mul_vecMulVec, trace_vecMulVec_sys, cauchyScalar_def, zpow_zero, zpow_zero,
      Matrix.vecMul_one, Matrix.one_mulVec]
  have htr2 : ((1 + M n m x)⁻¹ * (C x * M n m x)).trace =
      (C x).trace - (C x * (1 + M n m x)⁻¹).trace := by
    rw [← Matrix.mul_assoc]; exact trace_inv_one_add_mul_eq hM
  have htr3 : ((1 + M n m x)⁻¹ * (M n m x * C x)).trace =
      (C x).trace - (C x * (1 + M n m x)⁻¹).trace := by
    rw [← Matrix.mul_assoc, hAM, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_mul_comm (1 + M n m x)⁻¹ (C x)]
  have htrC : (C x * M n m x * (1 + M n m x)⁻¹).trace =
      (C x).trace - (C x * (1 + M n m x)⁻¹).trace := by
    rw [Matrix.mul_assoc, hMA, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, htr1, htr2, htr3, htrC,
    cauchyTau_def]
  ring

private theorem bilinear_tau_u_shift_aux {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p q : ℂ}
    (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hMn : IsUnit (1 + shiftN M n m x))
    (hMm : IsUnit (1 + shiftM M n m x)) :
    let tau := cauchyTau M
    let u := cauchyScalar K L M r s 0 0
    (p - q) * shiftNM tau n m x * tau n m x =
      (p - q - shiftN u n m x + shiftM u n m x) * shiftN tau n m x * shiftM tau n m x := by
  intro tau u
  set u0 := cauchyAuxU K M r 0
  have htn :=
    shift_cauchyTau_prod_ext1 (K := K) hM (shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x)
  have htm :=
    shift_cauchyTau_prod_ext1 (K := K) hM (shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x)
  have hMnm_s : shiftNM M n m x =
      shiftM M n m x + vecMulVec (shiftM r n m x) (shiftNM s n m x) := by
    simpa only [shiftNM_apply, shiftN_apply, shiftM_apply] using
      shiftN_cauchyMatrix_base hKL hSylv hrn hsn n (m + 1) x
  have htnm := shift_cauchyTau_prod_ext1 (K := K) (n := n) (m := m + 1)
    (n' := n + 1) (m' := m + 1) hMm hMnm_s
  have hpq_s := shiftNM_s_sub_ext1 hsn hsm n m x
  have hun := shiftN_cauchyAuxU_base (i := 0) hKL hSylv hrn hsn (Or.inl le_rfl) hM hMn
  have hum := shiftM_cauchyAuxU_base (i := 0) hKL hSylv hrm hsm (Or.inl le_rfl) hM hMm
  have hum_sub : shiftM u0 n m x =
      shiftN u0 n m x + (q - p + shiftN u n m x - shiftM u n m x) • u0 n m x := by
    rw [hum, hun]; ext a; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hsu_n : shiftN s n m x ⬝ᵥ shiftN u0 n m x = shiftN u n m x :=
    (cauchyScalar_zero_right K L M r s 0 (n + 1) m x).symm
  have hsu_m : shiftM s n m x ⬝ᵥ shiftM u0 n m x = shiftM u n m x :=
    (cauchyScalar_zero_right K L M r s 0 n (m + 1) x).symm
  calc (p - q) * shiftNM tau n m x * tau n m x
      = shiftM tau n m x * tau n m x *
          ((p - q) + ((p - q) • shiftNM s n m x) ⬝ᵥ shiftM u0 n m x) := by
        dsimp only [tau, u0, shiftNM_apply, shiftN_apply, shiftM_apply]
        rw [htnm, dotProduct_smul_left_sys]; ring
    _ = shiftM tau n m x * tau n m x *
          ((p - q) + (shiftM s n m x - shiftN s n m x) ⬝ᵥ shiftM u0 n m x) := by
        rw [hpq_s]
    _ = shiftM tau n m x * (p - q + shiftM u n m x - shiftN u n m x) *
          (tau n m x * (1 + shiftN s n m x ⬝ᵥ u0 n m x)) := by
        rw [sub_dotProduct, hsu_m, hum_sub, dotProduct_add, hsu_n, dotProduct_smul_right_sys]
        ring
    _ = (p - q - shiftN u n m x + shiftM u n m x) * shiftN tau n m x * shiftM tau n m x := by
        dsimp only [tau, u0, shiftNM_apply, shiftN_apply, shiftM_apply]
        rw [← htn]; ring

/-- **Extended bilinear D\Delta^2 KP equation (`\eqref{2kpscs-C1}`)**:
`\widehat{\tau} \widetilde{\sigma} - \widetilde{\tau} \widehat{\sigma} =
(p - q) \widehat{\widetilde{\tau}} \sigma`. -/
theorem extFirst_bilinear_sigma_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    let tau := cauchyTau M
    let sigma : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      tau a b t * (Complex.sqrt (2 * c i t) * cauchyAuxU K M r 0 a b t i)
    shiftM tau n m x * shiftN (sigma a) n m x -
      shiftN tau n m x * shiftM (sigma a) n m x =
      (p - q) * shiftNM tau n m x * sigma a n m x := by
  intro tau sigma
  have htau := bilinear_tau_u_shift_aux hKL hSylv hrn hrm hsn hsm hM hMn hMm
  have hpsi := extFirst_psi0_shift_eq (c := c) hKL hSylv hrn hrm hsn hsm hM hMn hMm a
  dsimp only [tau, sigma] at htau hpsi ⊢
  simp only [shiftNM_apply, shiftN_apply, shiftM_apply] at htau hpsi ⊢
  calc cauchyTau M n (m + 1) x *
        (cauchyTau M (n + 1) m x *
          (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 (n + 1) m x a)) -
      cauchyTau M (n + 1) m x *
        (cauchyTau M n (m + 1) x *
          (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n (m + 1) x a))
      = cauchyTau M (n + 1) m x * cauchyTau M n (m + 1) x *
          (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 (n + 1) m x a -
            Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n (m + 1) x a) := by ring
    _ = (p - q) * cauchyTau M (n + 1) (m + 1) x *
          (cauchyTau M n m x * (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a)) := by
        rw [hpsi]; linear_combination
          -(Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a) * htau

/-- **Extended bilinear D\Delta^2 KP equation (`\eqref{2kpscs-C2}`)**:
`\widetilde{\tau} \widehat{\rho}^* - \widehat{\tau} \widetilde{\rho}^* =
(p - q) \tau \widehat{\widetilde{\rho}}^*`. -/
theorem extFirst_bilinear_rhoStar_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    (hMm : IsUnit (1 + shiftM M n m x)) (hMnm : IsUnit (1 + shiftNM M n m x))
    (a : Fin N) :
    let tau := cauchyTau M
    let rhoStar : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      tau a b t * (Complex.sqrt (2 * c i t) * cauchyAuxW L M s 0 a b t i)
    shiftN tau n m x * shiftM (rhoStar a) n m x -
      shiftM tau n m x * shiftN (rhoStar a) n m x =
      (p - q) * tau n m x * shiftNM (rhoStar a) n m x := by
  intro tau rhoStar
  have htau := bilinear_tau_u_shift_aux hKL hSylv hrn hrm hsn hsm hM hMn hMm
  have hphi := extFirst_phi0_shift_eq (c := c) hKL hSylv hrn hrm hsn hsm hMn hMm hMnm a
  dsimp only [tau, rhoStar] at htau hphi ⊢
  simp only [shiftNM_apply, shiftN_apply, shiftM_apply] at htau hphi ⊢
  calc cauchyTau M (n + 1) m x *
        (cauchyTau M n (m + 1) x *
          (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n (m + 1) x a)) -
      cauchyTau M n (m + 1) x *
        (cauchyTau M (n + 1) m x *
          (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) m x a))
      = cauchyTau M (n + 1) m x * cauchyTau M n (m + 1) x *
          (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 n (m + 1) x a -
            Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) m x a) := by ring
    _ = (p - q) * cauchyTau M n m x *
          (cauchyTau M (n + 1) (m + 1) x *
            (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) (m + 1) x a)) := by
        rw [hphi]; linear_combination
          -(Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) (m + 1) x a) * htau

private theorem rankOne_tau_vecMul_inv {N : ℕ} {K : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {n m n' m' : ℤ} {x : ℝ}
    (hM : IsUnit (1 + M n m x)) (hM' : IsUnit (1 + M n' m' x))
    (hMshift : M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x)) :
    cauchyTau M n' m' x • (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) =
      cauchyTau M n m x • (s n' m' x ᵥ* (1 + M n m x)⁻¹) := by
  have hAdet : IsUnit (1 + M n m x).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hsplit : 1 + M n' m' x = (1 + M n m x) + vecMulVec (r n m x) (s n' m' x) := by
    rw [hMshift, add_assoc]
  have hrank : (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ᵥ* (1 + M n m x) =
      (1 - (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x) • s n' m' x := by
    rw [hsplit]; exact rankOne_vecMul_inv_mul (1 + M n m x) (hsplit ▸ hM')
  have hk_eq : (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x =
      (1 - (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x) *
        (s n' m' x ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ r n m x)) := by
    have h1 := congrArg (· ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ r n m x)) hrank
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet,
      Matrix.one_mulVec, dotProduct_smul_left_sys] at h1
    exact h1
  have hprod : (1 + s n' m' x ⬝ᵥ ((1 + M n m x)⁻¹ *ᵥ r n m x)) *
      (1 - (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x) = 1 := by
    linear_combination -hk_eq
  have htau' := shift_cauchyTau_prod_ext1 (K := K) hM hMshift
  rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec] at htau'
  have hvec : s n' m' x ᵥ* (1 + M n' m' x)⁻¹ =
      (1 - (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ⬝ᵥ r n m x) • (s n' m' x ᵥ* (1 + M n m x)⁻¹) := by
    calc s n' m' x ᵥ* (1 + M n' m' x)⁻¹
        = ((s n' m' x ᵥ* (1 + M n' m' x)⁻¹) ᵥ* (1 + M n m x)) ᵥ* (1 + M n m x)⁻¹ := by
          rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hAdet, Matrix.vecMul_one]
      _ = _ := by rw [hrank, Matrix.smul_vecMul]
  rw [htau', hvec, smul_smul, mul_assoc, hprod, mul_one]

/-- **Extended bilinear D\Delta^2 KP equation (`\eqref{2dkpscs-1}`, repaired)**:
both the source bilinear form in `(\tau, \sigma, \rho^*)` and the explicit matrix-vector form. -/
theorem extFirst_bilinear_tau_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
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
    let tau := cauchyTau M
    let sigma : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      tau a b t * (Complex.sqrt (2 * c i t) * cauchyAuxU K M r 0 a b t i)
    let rhoStar : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      tau a b t * (Complex.sqrt (2 * c i t) * cauchyAuxW L M s 0 a b t i)
    ((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x =
      -(p - q) * ((fun a ↦ shiftNM (rhoStar a) n m x) ⬝ᵥ (fun a ↦ sigma a n m x))) ∧
    ((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x =
      ((shiftM tau n m x • shiftN s n m x - shiftN tau n m x • shiftM s n m x) ᵥ*
        (1 + M n m x)⁻¹ ⬝ᵥ
        ((2 : ℂ) • (Matrix.diagonal (fun a ↦ c a x) *ᵥ cauchyAuxU K M r 0 n m x))) *
        tau n m x) := by
  intro tau sigma rhoStar
  let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Matrix.diagonal (fun a ↦ c a t)
  set u := cauchyScalar K L M r s 0 0
  set u0 := cauchyAuxU K M r 0 n m x
  have hu0_def : (1 + M n m x)⁻¹ *ᵥ r n m x = u0 := by
    dsimp only [u0]; rw [cauchyAuxU_def, zpow_zero, Matrix.one_mulVec]
  have hdtn := (hasDerivAt_cauchyTau_ext1 (C := C) (n := n + 1) (m := m)
    hKL hSylv hCK hCL hrx hsx hMn).deriv
  have hdtm := (hasDerivAt_cauchyTau_ext1 (C := C) (n := n) (m := m + 1)
    hKL hSylv hCK hCL hrx hsx hMm).deriv
  have htau_u := bilinear_tau_u_shift_aux hKL hSylv hrn hrm hsn hsm hM hMn hMm
  have hMn_shift := shiftN_cauchyMatrix_base hKL hSylv hrn hsn n m x
  have hMm_shift := shiftM_cauchyMatrix_base hKL hSylv hrm hsm n m x
  have hMnm_shift : shiftNM M n m x =
      shiftN M n m x + vecMulVec (shiftN r n m x) (shiftNM s n m x) :=
    shiftM_cauchyMatrix_base hKL hSylv hrm hsm (n + 1) m x
  have htrace_diff : ∀ {n' m' : ℤ}, IsUnit (1 + M n' m' x) →
      M n' m' x = M n m x + vecMulVec (r n m x) (s n' m' x) →
      tau n' m' x * ((C x * M n' m' x * (1 + M n' m' x)⁻¹).trace -
          (C x * M n m x * (1 + M n m x)⁻¹).trace) =
        tau n m x * ((s n' m' x ᵥ* (1 + M n m x)⁻¹) ⬝ᵥ (C x *ᵥ u0)) := by
    intro n' m' hM' hMs
    have hsplit : 1 + M n' m' x = (1 + M n m x) + vecMulVec (r n m x) (s n' m' x) := by
      rw [hMs, add_assoc]
    have hinv_sub : (1 + M n m x)⁻¹ - (1 + M n' m' x)⁻¹ =
        vecMulVec u0 (s n' m' x ᵥ* (1 + M n' m' x)⁻¹) := by
      have h0 := inv_sub_inv_add_vecMulVec hM (hsplit ▸ hM')
      rw [← hsplit, hu0_def] at h0; exact h0
    have hmat_sub : (1 - (1 + M n' m' x)⁻¹) - (1 - (1 + M n m x)⁻¹) =
        (1 + M n m x)⁻¹ - (1 + M n' m' x)⁻¹ := by abel
    rw [Matrix.mul_assoc, mul_inv_one_add_ext1 hM', Matrix.mul_assoc, mul_inv_one_add_ext1 hM,
      ← Matrix.trace_sub, ← Matrix.mul_sub, hmat_sub, hinv_sub, Matrix.mul_vecMulVec,
      trace_vecMulVec_sys, ← dotProduct_smul_left_sys,
      rankOne_tau_vecMul_inv (K := K) hM hM' hMs, dotProduct_smul_left_sys]
  have hform2 : (p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
      shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
      shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x =
      ((shiftM tau n m x • shiftN s n m x - shiftN tau n m x • shiftM s n m x) ᵥ*
        (1 + M n m x)⁻¹ ⬝ᵥ
        ((2 : ℂ) • (Matrix.diagonal (fun a ↦ c a x) *ᵥ cauchyAuxU K M r 0 n m x))) *
        tau n m x := by
    have hdot_eq : ((shiftM tau n m x • shiftN s n m x - shiftN tau n m x • shiftM s n m x) ᵥ*
          (1 + M n m x)⁻¹ ⬝ᵥ
          ((2 : ℂ) • (Matrix.diagonal (fun a ↦ c a x) *ᵥ cauchyAuxU K M r 0 n m x))) *
          tau n m x =
        2 * shiftM tau n m x * (tau n m x * ((s (n + 1) m x ᵥ* (1 + M n m x)⁻¹) ⬝ᵥ
          (C x *ᵥ u0))) -
        2 * shiftN tau n m x * (tau n m x * ((s n (m + 1) x ᵥ* (1 + M n m x)⁻¹) ⬝ᵥ
          (C x *ᵥ u0))) := by
      rw [Matrix.sub_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, sub_dotProduct,
        dotProduct_smul_left_sys, dotProduct_smul_left_sys, dotProduct_smul_right_sys,
        dotProduct_smul_right_sys]
      dsimp only [C, u0, shiftN_apply, shiftM_apply]; ring
    rw [hdot_eq, ← htrace_diff hMn hMn_shift, ← htrace_diff hMm hMm_shift]
    dsimp only [tau, u, shiftNM_apply, shiftN_apply, shiftM_apply] at htau_u ⊢
    rw [hdtn, hdtm]; linear_combination htau_u
  refine ⟨?_, hform2⟩
  rw [hform2]
  have htn_prod := shift_cauchyTau_prod_ext1 (K := K) hM hMn_shift
  have htm_prod := shift_cauchyTau_prod_ext1 (K := K) hM hMm_shift
  have hpq_s := shiftNM_s_sub_ext1 hsn hsm n m x
  have hnm_vec : shiftNM tau n m x • cauchyAuxW L M s 0 (n + 1) (m + 1) x =
      shiftN tau n m x • (shiftNM s n m x ᵥ* (1 + shiftN M n m x)⁻¹) := by
    have h0 := rankOne_tau_vecMul_inv (K := K) (n := n + 1) (m := m) (n' := n + 1) (m' := m + 1)
      hMn hMnm hMnm_shift
    rw [cauchyAuxW_def, zpow_zero, Matrix.vecMul_one]; exact h0
  have hsplit_n : 1 + shiftN M n m x =
      (1 + M n m x) + vecMulVec (r n m x) (shiftN s n m x) := by rw [hMn_shift, add_assoc]
  have hinv_n : (1 + shiftN M n m x)⁻¹ =
      (1 + M n m x)⁻¹ - vecMulVec u0 (shiftN s n m x ᵥ* (1 + shiftN M n m x)⁻¹) := by
    have h0 := inv_sub_inv_add_vecMulVec hM (hsplit_n ▸ hMn)
    rw [← hsplit_n, hu0_def] at h0
    rw [← h0]; abel
  have hvec_n := rankOne_tau_vecMul_inv (K := K) hM hMn hMn_shift
  have hW_eq : -(p - q) • (shiftNM tau n m x • cauchyAuxW L M s 0 (n + 1) (m + 1) x) =
      (shiftM tau n m x • shiftN s n m x - shiftN tau n m x • shiftM s n m x) ᵥ*
        (1 + M n m x)⁻¹ := by
    have h1 : -(p - q) • shiftNM s n m x = shiftN s n m x - shiftM s n m x := by
      rw [neg_smul, hpq_s, neg_sub]
    calc -(p - q) • (shiftNM tau n m x • cauchyAuxW L M s 0 (n + 1) (m + 1) x)
        = shiftN tau n m x • ((-(p - q) • shiftNM s n m x) ᵥ* (1 + shiftN M n m x)⁻¹) := by
          rw [hnm_vec, smul_comm, Matrix.smul_vecMul]
      _ = shiftN tau n m x • ((shiftN s n m x - shiftM s n m x) ᵥ* (1 + M n m x)⁻¹) -
            ((shiftN s n m x - shiftM s n m x) ⬝ᵥ u0) •
              (tau n m x • (shiftN s n m x ᵥ* (1 + M n m x)⁻¹)) := by
          rw [h1]; conv_lhs => rw [hinv_n]
          rw [Matrix.vecMul_sub, vecMul_vecMulVec_sys, smul_sub, smul_comm]
          dsimp only [tau, shiftN_apply] at hvec_n ⊢; rw [hvec_n]
      _ = (shiftM tau n m x • shiftN s n m x - shiftN tau n m x • shiftM s n m x) ᵥ*
            (1 + M n m x)⁻¹ := by
          have hscalar : ((shiftN s n m x - shiftM s n m x) ⬝ᵥ u0) * tau n m x =
              shiftN tau n m x - shiftM tau n m x := by
            dsimp only [tau, u0]
            rw [sub_dotProduct]; simp only [shiftN_apply, shiftM_apply] at htn_prod htm_prod ⊢
            linear_combination -htn_prod + htm_prod
          rw [smul_smul, hscalar, Matrix.sub_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul,
            Matrix.smul_vecMul]
          ext a; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hrho_sigma : (fun a ↦ shiftNM (rhoStar a) n m x) ⬝ᵥ (fun a ↦ sigma a n m x) =
      tau n m x * ((shiftNM tau n m x • cauchyAuxW L M s 0 (n + 1) (m + 1) x) ⬝ᵥ
        ((2 : ℂ) • (C x *ᵥ u0))) := by
    have hdot := diagonal_dotProduct_two_sys (fun a ↦ c a x)
      (shiftNM tau n m x • cauchyAuxW L M s 0 (n + 1) (m + 1) x) (tau n m x • u0)
    have hlhs : (fun a ↦ Complex.sqrt (2 * c a x) *
          (shiftNM tau n m x • cauchyAuxW L M s 0 (n + 1) (m + 1) x) a) ⬝ᵥ
        (fun a ↦ Complex.sqrt (2 * c a x) * (tau n m x • u0) a) =
        (fun a ↦ shiftNM (rhoStar a) n m x) ⬝ᵥ (fun a ↦ sigma a n m x) := by
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul, rhoStar, sigma, shiftNM_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [← hlhs, hdot, Matrix.mulVec_smul, smul_comm, dotProduct_smul_right_sys]
  rw [hrho_sigma, ← hW_eq, dotProduct_smul_left_sys]; ring

/-- **Gauge-normalized extended bilinear D\Delta^2 KP system (`\eqref{2dkpscs}`, repaired)**:
all three gauge-normalized bilinear equations for `(\tau, \sigma, \rho^*)`. -/
theorem extFirst_bilinear_gaugeNormalized_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ}
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {c : Fin N → ℝ → ℂ} {p q : ℂ} (hpq : p ≠ q)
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
    let tauGauge : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      Complex.exp (((b : ℂ) - (a : ℂ)) * (p - q) / 2 * (t : ℂ)) *
        ((p - q) ^ (b * a + b + a) * cauchyTau M a b t)
    let sigmaGauge : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      tauGauge a b t * (Complex.sqrt (2 * c i t) * cauchyAuxU K M r 0 a b t i)
    let rhoStarGauge : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
      tauGauge a b t * (Complex.sqrt (2 * c i t) * cauchyAuxW L M s 0 a b t i)
    (shiftNM tauGauge n m x * tauGauge n m x +
      shiftM tauGauge n m x * deriv (fun t ↦ shiftN tauGauge n m t) x -
      shiftN tauGauge n m x * deriv (fun t ↦ shiftM tauGauge n m t) x =
      -((fun a ↦ shiftNM (rhoStarGauge a) n m x) ⬝ᵥ (fun a ↦ sigmaGauge a n m x))) ∧
    (∀ a, shiftM tauGauge n m x * shiftN (sigmaGauge a) n m x -
      shiftN tauGauge n m x * shiftM (sigmaGauge a) n m x =
      shiftNM tauGauge n m x * sigmaGauge a n m x) ∧
    (∀ a, shiftN tauGauge n m x * shiftM (rhoStarGauge a) n m x -
      shiftM tauGauge n m x * shiftN (rhoStarGauge a) n m x =
      tauGauge n m x * shiftNM (rhoStarGauge a) n m x) := by
  intro tauGauge sigmaGauge rhoStarGauge
  let C : ℝ → Matrix (Fin N) (Fin N) ℂ := fun t ↦ Matrix.diagonal (fun a ↦ c a t)
  set tau := cauchyTau M
  set sigma : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
    tau a b t * (Complex.sqrt (2 * c i t) * cauchyAuxU K M r 0 a b t i)
  set rhoStar : Fin N → ℤ → ℤ → ℝ → ℂ := fun i a b t ↦
    tau a b t * (Complex.sqrt (2 * c i t) * cauchyAuxW L M s 0 a b t i)
  have hpq0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have htau_eq :=
    (extFirst_bilinear_tau_eq hKL hSylv hCK hCL hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm).1
  have hsigma_eq :=
    extFirst_bilinear_sigma_eq (c := c) hKL hSylv hrn hrm hsn hsm hM hMn hMm
  have hrho_eq :=
    extFirst_bilinear_rhoStar_eq (c := c) hKL hSylv hrn hrm hsn hsm hM hMn hMm hMnm
  have hderiv_shift : ∀ (γ : ℂ) (k a b : ℤ), IsUnit (1 + M a b x) →
      deriv (fun t : ℝ ↦ Complex.exp (γ * (t : ℂ)) * ((p - q) ^ k * tau a b t)) x =
        Complex.exp (γ * (x : ℂ)) *
          ((p - q) ^ k * deriv (fun t : ℝ ↦ tau a b t) x + γ * ((p - q) ^ k * tau a b x)) := by
    intro γ k a b hMab
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (γ * (t : ℂ)))
        (Complex.exp (γ * (x : ℂ)) * γ) x :=
      (Complex.hasDerivAt_exp (γ * (x : ℂ))).comp x
        (((hasDerivAt_id x).ofReal_comp.const_mul γ).congr_deriv (mul_one γ))
    have hdt := hasDerivAt_cauchyTau_ext1 (C := C) (n := a) (m := b)
      hKL hSylv hCK hCL hrx hsx hMab
    have hfun : (fun t : ℝ ↦ Complex.exp (γ * (t : ℂ)) * ((p - q) ^ k * tau a b t)) =
        (fun t : ℝ ↦ Complex.exp (γ * (t : ℂ))) * (fun t : ℝ ↦ (p - q) ^ k * tau a b t) := rfl
    rw [hfun, (hexp.mul (hdt.const_mul ((p - q) ^ k))).deriv]
    dsimp only [tau]; rw [hdt.deriv]; ring
  set cn : ℂ := ((m : ℂ) - ((n + 1 : ℤ) : ℂ)) * (p - q) / 2
  set cm : ℂ := (((m + 1 : ℤ) : ℂ) - (n : ℂ)) * (p - q) / 2
  have hdn_gauge : deriv (fun t ↦ shiftN tauGauge n m t) x =
      Complex.exp (cn * (x : ℂ)) *
        ((p - q) ^ (m * (n + 1) + m + (n + 1)) * deriv (fun t ↦ shiftN tau n m t) x +
          cn * ((p - q) ^ (m * (n + 1) + m + (n + 1)) * shiftN tau n m x)) :=
    hderiv_shift cn (m * (n + 1) + m + (n + 1)) (n + 1) m hMn
  have hdm_gauge : deriv (fun t ↦ shiftM tauGauge n m t) x =
      Complex.exp (cm * (x : ℂ)) *
        ((p - q) ^ ((m + 1) * n + (m + 1) + n) * deriv (fun t ↦ shiftM tau n m t) x +
          cm * ((p - q) ^ ((m + 1) * n + (m + 1) + n) * shiftM tau n m x)) :=
    hderiv_shift cm ((m + 1) * n + (m + 1) + n) n (m + 1) hMm
  have hexp_nm0 : Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) *
        (p - q) / 2 * (x : ℂ)) *
      Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ)) =
      Complex.exp (cm * (x : ℂ)) * Complex.exp (cn * (x : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [cn, cm, Int.cast_add, Int.cast_one]; ring
  have hpow_sum : (p - q) ^ ((m + 1) * (n + 1) + (m + 1) + (n + 1)) *
      (p - q) ^ (m * n + m + n) =
      (p - q) * ((p - q) ^ (m * (n + 1) + m + (n + 1)) *
        (p - q) ^ ((m + 1) * n + (m + 1) + n)) := by
    rw [← zpow_add₀ hpq0, ← zpow_add₀ hpq0, ← zpow_one_add₀ hpq0]; congr 1; ring
  have hcnm : cm - cn = p - q := by simp only [cn, cm, Int.cast_add, Int.cast_one]; ring
  set G : ℂ := Complex.exp (cm * (x : ℂ)) * Complex.exp (cn * (x : ℂ)) *
    ((p - q) ^ (m * (n + 1) + m + (n + 1)) * (p - q) ^ ((m + 1) * n + (m + 1) + n))
  have hG_eq : (Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) *
        (p - q) / 2 * (x : ℂ)) *
      (p - q) ^ ((m + 1) * (n + 1) + (m + 1) + (n + 1))) *
    (Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ)) *
      (p - q) ^ (m * n + m + n)) = G * (p - q) := by
    calc _ = (Complex.exp ((((m + 1 : ℤ) : ℂ) - ((n + 1 : ℤ) : ℂ)) *
                (p - q) / 2 * (x : ℂ)) *
              Complex.exp (((m : ℂ) - (n : ℂ)) * (p - q) / 2 * (x : ℂ))) *
            ((p - q) ^ ((m + 1) * (n + 1) + (m + 1) + (n + 1)) *
              (p - q) ^ (m * n + m + n)) := by ring
      _ = G * (p - q) := by rw [hexp_nm0, hpow_sum]; dsimp only [G]; ring
  refine ⟨?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · have hlhs : shiftNM tauGauge n m x * tauGauge n m x +
        shiftM tauGauge n m x * deriv (fun t ↦ shiftN tauGauge n m t) x -
        shiftN tauGauge n m x * deriv (fun t ↦ shiftM tauGauge n m t) x =
        G * ((p - q) * (shiftNM tau n m x * tau n m x - shiftN tau n m x * shiftM tau n m x) +
          shiftM tau n m x * deriv (fun t ↦ shiftN tau n m t) x -
          shiftN tau n m x * deriv (fun t ↦ shiftM tau n m t) x) := by
      rw [hdn_gauge, hdm_gauge]
      dsimp only [tauGauge, shiftNM_apply, shiftN_apply, shiftM_apply, tau]
      linear_combination (cauchyTau M (n + 1) (m + 1) x * cauchyTau M n m x) * hG_eq -
        G * cauchyTau M (n + 1) m x * cauchyTau M n (m + 1) x * hcnm
    have hrhs : -((fun a ↦ shiftNM (rhoStarGauge a) n m x) ⬝ᵥ
          (fun a ↦ sigmaGauge a n m x)) =
        G * (-(p - q) * ((fun a ↦ shiftNM (rhoStar a) n m x) ⬝ᵥ (fun a ↦ sigma a n m x))) := by
      have hdot : (fun a ↦ shiftNM (rhoStarGauge a) n m x) ⬝ᵥ
            (fun a ↦ sigmaGauge a n m x) =
          G * (p - q) * ((fun a ↦ shiftNM (rhoStar a) n m x) ⬝ᵥ (fun a ↦ sigma a n m x)) := by
        simp only [dotProduct, Finset.mul_sum, rhoStarGauge, sigmaGauge, tauGauge, rhoStar, sigma,
          shiftNM_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        linear_combination (cauchyTau M (n + 1) (m + 1) x *
          (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) (m + 1) x a) *
          (cauchyTau M n m x *
            (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a))) * hG_eq
      rw [hdot]; ring
    rw [hlhs, hrhs, htau_eq]
  · have hlhs : shiftM tauGauge n m x * shiftN (sigmaGauge a) n m x -
        shiftN tauGauge n m x * shiftM (sigmaGauge a) n m x =
        G * (shiftM tau n m x * shiftN (sigma a) n m x -
          shiftN tau n m x * shiftM (sigma a) n m x) := by
      dsimp only [tauGauge, sigmaGauge, shiftM_apply, shiftN_apply, tau, sigma, G]; ring
    have hrhs : shiftNM tauGauge n m x * sigmaGauge a n m x =
        G * ((p - q) * shiftNM tau n m x * sigma a n m x) := by
      dsimp only [tauGauge, sigmaGauge, shiftNM_apply, tau, sigma]
      linear_combination (cauchyTau M (n + 1) (m + 1) x * cauchyTau M n m x *
        (Complex.sqrt (2 * c a x) * cauchyAuxU K M r 0 n m x a)) * hG_eq
    rw [hlhs, hrhs, hsigma_eq a]
  · have hlhs : shiftN tauGauge n m x * shiftM (rhoStarGauge a) n m x -
        shiftM tauGauge n m x * shiftN (rhoStarGauge a) n m x =
        G * (shiftN tau n m x * shiftM (rhoStar a) n m x -
          shiftM tau n m x * shiftN (rhoStar a) n m x) := by
      dsimp only [tauGauge, rhoStarGauge, shiftN_apply, shiftM_apply, tau, rhoStar, G]; ring
    have hrhs : tauGauge n m x * shiftNM (rhoStarGauge a) n m x =
        G * ((p - q) * tau n m x * shiftNM (rhoStar a) n m x) := by
      dsimp only [tauGauge, rhoStarGauge, shiftNM_apply, tau, rhoStar]
      linear_combination (cauchyTau M n m x * cauchyTau M (n + 1) (m + 1) x *
        (Complex.sqrt (2 * c a x) * cauchyAuxW L M s 0 (n + 1) (m + 1) x a)) * hG_eq
    rw [hlhs, hrhs, hrho_eq a]

end ExtendedFirstBilinear

end Papers.arxiv_2406_18101
