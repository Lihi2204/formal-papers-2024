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
public import Papers.arxiv_2406_18101.ExtendedSecondType
public import Papers.arxiv_2406_18101.SemiDiscreteKP

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# Second-Type Extended pKP, pmKP, and SKP Systems (Section 2.3)

Formalization of the second-type extended semi-discrete KP-type systems with squared-eigenfunction
sources in Section 2.3 of `arXiv:2406.18101v1`:

1. **Second-type extended D\Delta^2 pKP and potential D\Delta^2 KP systems (`\eqref{2pKP+SCS2}`,
   `\eqref{2pKP=2}`)**: Specializing `C(m) = \mathrm{diag}(c_1(m), \dots, c_N(m))`, coupled
   equations for `u = U_{0,0}` (and `u_{\mathrm{pot}} = u - p n - q m`) with source vectors
   `\psi_a = [u_0]_a` and `\phi_a = (c_a(m + 1) - c_a(m)) [w_0]_a`.
2. **Second-type extended D\Delta^2 pmKP system (`\eqref{scs-2mkp-2}`)**: Coupled modified
   semi-discrete KP system for `v = 1 - U_{-1,0}`, `\psi_a = [u_{-1}]_a`, and
   `\phi_a = (c_a(m + 1) - c_a(m)) [w_0]_a` (with repaired RHS shift and sign).
3. **Second-type extended D\Delta^2 SKP system (`\eqref{2SKP-2+scs=1}`)**: Coupled Schwarzian
   semi-discrete KP system for `z = U_{-1,-1} - n / p - m / q - h_0 / r_0`,
   `\psi_a = [u_{-1}]_a`, and `\phi_a = (c_a(m + 1) - c_a(m)) [w_{-1}]_a` (with repaired source
   signs and shifted `\phi`-derivative).

## Main declarations

* `extSecond_pKP_hasDerivAt`, `extSecond_pKP_eq`, `extSecond_potentialKP_hasDerivAt`,
  `extSecond_potentialKP_eq`: second-type extended D\Delta^2 pKP and potential KP systems.
* `extSecond_pmKP_eq`: second-type extended D\Delta^2 pmKP system.
* `extSecond_SKP_eq`: second-type extended D\Delta^2 SKP system.

## Source correspondence

Corresponds to Section 2.3 (`\eqref{2pKP+SCS2}`–`\eqref{2SKP-2+scs=1}`) of `arXiv:2406.18101v1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_18101

open Matrix

/-! ### 1. Diagonal dressing and squared-eigenfunction helpers -/

section SquaredEigenfunctionHelpers

private theorem dotProduct_diagonal_sub_mulVec {N : ℕ} (c : Fin N → ℤ → ℂ) (m : ℤ)
    (w u : Fin N → ℂ) :
    w ⬝ᵥ ((Matrix.diagonal (fun a ↦ c a (m + 1)) -
      Matrix.diagonal (fun a ↦ c a m)) *ᵥ u) =
      (fun a ↦ (c a (m + 1) - c a m) * w a) ⬝ᵥ u := by
  simp only [dotProduct, Matrix.sub_mulVec, Matrix.mulVec_diagonal, Pi.sub_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private theorem dressedAuxU_eq_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {i n m : ℤ} {x : ℝ} (hi : 0 ≤ i ∨ IsUnit K)
    (hM : IsUnit (1 + dressedCauchyMatrix M C n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M C) n m x)) (a : Fin N) :
    let dressedM := dressedCauchyMatrix M C
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun k b d t ↦ cauchyAuxU K dressedM r i b d t k
    HasDerivAt (fun t ↦ psi a n m t)
      (shiftN (psi a) n m x -
        (p + cauchyScalar K L dressedM r s i 0 n m x -
          shiftN (cauchyScalar K L dressedM r s i 0) n m x) *
          cauchyAuxU K dressedM r 0 n m x a -
        p * (psi a n m x - cauchyAuxU K dressedM r 0 n m x a)) x := by
  intro dressedM psi
  have hdx := hasDerivAt_dressedAuxU C hKL hSylv hrx hsx hi hM a
  have hsn_a := congrFun (shiftN_dressedAuxU C hKL hSylv hrn hsn hi hM hMn) a
  simp only [shiftN_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsn_a
  refine hdx.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change cauchyAuxU K dressedM r (i + 1) n m x a -
    cauchyScalar K L dressedM r s i 0 n m x * cauchyAuxU K dressedM r 0 n m x a =
    cauchyAuxU K dressedM r i (n + 1) m x a -
      (p + cauchyScalar K L dressedM r s i 0 n m x -
        cauchyScalar K L dressedM r s i 0 (n + 1) m x) *
        cauchyAuxU K dressedM r 0 n m x a -
      p * (cauchyAuxU K dressedM r i n m x a - cauchyAuxU K dressedM r 0 n m x a)
  linear_combination -hsn_a

private theorem dressedAuxW_shiftN_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (c : Fin N → ℤ → ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} {p : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {j n m : ℤ} {x : ℝ} (hj : 0 ≤ j ∨ IsUnit L)
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ Matrix.diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M
      (fun k ↦ Matrix.diagonal (fun a ↦ c a k))) n m x)) (a : Fin N) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun i ↦ c i k)
    let dressedM := dressedCauchyMatrix M C
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun i b d t ↦
      (c i (d + 1) - c i d) * cauchyAuxW L dressedM s j b d t i
    HasDerivAt (fun t ↦ shiftN (phi a) n m t)
      ((p * shiftN (phi a) n m x - phi a n m x) +
        (c a (m + 1) - c a m) *
          (cauchyScalar K L dressedM r s 0 j n m x -
            shiftN (cauchyScalar K L dressedM r s 0 j) n m x) *
          shiftN (cauchyAuxW L dressedM s 0) n m x a) x := by
  intro C dressedM phi
  have hdx := (hasDerivAt_dressedAuxW C hKL hSylv hrx hsx hj hMn a).const_mul
    (c a (m + 1) - c a m)
  have hsn_a := congrFun (shiftN_dressedAuxW C hKL hSylv hrn hsn hj hM hMn) a
  simp only [shiftN_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsn_a
  refine hdx.congr_deriv ?_
  change (c a (m + 1) - c a m) *
    (cauchyAuxW L dressedM s (j + 1) (n + 1) m x a -
      cauchyScalar K L dressedM r s 0 j (n + 1) m x *
        cauchyAuxW L dressedM s 0 (n + 1) m x a) =
    (p * ((c a (m + 1) - c a m) * cauchyAuxW L dressedM s j (n + 1) m x a) -
      (c a (m + 1) - c a m) * cauchyAuxW L dressedM s j n m x a) +
      (c a (m + 1) - c a m) *
        (cauchyScalar K L dressedM r s 0 j n m x -
          cauchyScalar K L dressedM r s 0 j (n + 1) m x) *
        cauchyAuxW L dressedM s 0 (n + 1) m x a
  rw [hsn_a]
  ring

end SquaredEigenfunctionHelpers

/-! ### 2. Second-type extended D\Delta^2 pKP and potential D\Delta^2 KP systems -/

section ExtendedSecondPKP

/-- **Second-type extended D\Delta^2 pKP system (`\eqref{2pKP+SCS2}`)** (`HasDerivAt` form):
for `C(m) = \mathrm{diag}(c_1(m), \dots, c_N(m))`, `u = U_{0,0}`, `\psi_a = [u_0]_a`, and
`\phi_a = (c_a(m + 1) - c_a(m)) [w_0]_a`:
1) `\partial_x(\widehat{u} - \widetilde{u}) = (p - q + \widehat{u} - \widetilde{u})
(u + \widehat{\widetilde{u}} - \widehat{u} - \widetilde{u}) +
\Phi \cdot \widehat{\Psi} - \widetilde{\Phi} \cdot \widehat{\widetilde{\Psi}}`,
2) `\widetilde{\Psi} - \Psi_x = (p + u - \widetilde{u}) \Psi`,
3) `\Phi + \widetilde{\Phi}_x = (p + u - \widetilde{u}) \widetilde{\Phi}`. -/
theorem extSecond_pKP_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {c : Fin N → ℤ → ℂ} {p q : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x)) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun a ↦ c a k)
    let dressedM := dressedCauchyMatrix M C
    let u := cauchyScalar K L dressedM r s 0 0
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦ cauchyAuxU K dressedM r 0 b d t a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦
      (c a (d + 1) - c a d) * cauchyAuxW L dressedM s 0 b d t a
    HasDerivAt (fun t ↦ shiftM u n m t - shiftN u n m t)
      ((p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) +
        ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x))) x ∧
    (∀ a, HasDerivAt (fun t ↦ psi a n m t)
      (shiftN (psi a) n m x - (p + u n m x - shiftN u n m x) * psi a n m x) x) ∧
    (∀ a, HasDerivAt (fun t ↦ shiftN (phi a) n m t)
      ((p + u n m x - shiftN u n m x) * shiftN (phi a) n m x - phi a n m x) x) := by
  intro C dressedM u psi phi
  have hum := hasDerivAt_dressedScalar C (i := 0) (j := 0) hKL hSylv hrx hsx
    (Or.inl le_rfl) (Or.inl le_rfl) hMm
  have hun := hasDerivAt_dressedScalar C (i := 0) (j := 0) hKL hSylv hrx hsx
    (Or.inl le_rfl) (Or.inl le_rfl) hMn
  have hn0 := shiftN_dressedScalar C (i := 0) (j := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inl le_rfl) hM hMn
  have hm0 := shiftM_dressedScalar C (i := 0) (j := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inl le_rfl) hM hMm
  have hnm_n := shiftN_dressedScalar C (i := 0) (j := 0) hKL hSylv hrn hsn
    (Or.inl le_rfl) (Or.inl le_rfl) hMm hMnm
  have hnm_m := shiftM_dressedScalar C (i := 0) (j := 0) hKL hSylv hrm hsm
    (Or.inl le_rfl) (Or.inl le_rfl) hMn hMnm
  have hdot0 : cauchyAuxW L dressedM s 0 n m x ⬝ᵥ
      ((C (m + 1) - C m) *ᵥ shiftM (cauchyAuxU K dressedM r 0) n m x) =
      (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) :=
    dotProduct_diagonal_sub_mulVec c m
      (cauchyAuxW L dressedM s 0 n m x) (shiftM (cauchyAuxU K dressedM r 0) n m x)
  have hdotn : cauchyAuxW L dressedM s 0 (n + 1) m x ⬝ᵥ
      ((C (m + 1) - C m) *ᵥ shiftM (cauchyAuxU K dressedM r 0) (n + 1) m x) =
      (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x) :=
    dotProduct_diagonal_sub_mulVec c m
      (cauchyAuxW L dressedM s 0 (n + 1) m x) (shiftM (cauchyAuxU K dressedM r 0) (n + 1) m x)
  rw [hdot0] at hm0
  rw [hdotn] at hnm_m
  have h01 : (0 : ℤ) + 1 = 1 := rfl
  rw [h01] at hum hun hn0 hm0 hnm_n hnm_m
  rw [shiftN_apply, shiftN_apply] at hn0 hnm_n
  rw [shiftM_apply, shiftM_apply] at hm0 hnm_m
  refine ⟨(hum.sub hun).congr_deriv ?_, ?_, ?_⟩
  · have hS01 : cauchyScalar K L dressedM r s 0 1 n (m + 1) x -
        cauchyScalar K L dressedM r s 0 1 (n + 1) m x =
        q * (shiftM u n m x - u n m x) - p * (shiftN u n m x - u n m x) +
          u n m x * (shiftM u n m x - shiftN u n m x) +
          (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) := by
      dsimp only [dressedM, u]
      rw [shiftM_apply, shiftN_apply]
      linear_combination -hm0 + hn0
    have hS10 : cauchyScalar K L dressedM r s 1 0 n (m + 1) x -
        cauchyScalar K L dressedM r s 1 0 (n + 1) m x =
        p * (shiftNM u n m x - shiftM u n m x) - q * (shiftNM u n m x - shiftN u n m x) +
          shiftNM u n m x * (shiftM u n m x - shiftN u n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x) := by
      dsimp only [dressedM, u]
      rw [shiftNM_apply, shiftM_apply, shiftN_apply]
      linear_combination -hnm_n + hnm_m
    dsimp only [dressedM, u] at hS01 hS10 ⊢
    simp only [shiftM_apply, shiftN_apply, shiftNM_apply] at hS01 hS10 ⊢
    linear_combination hS01 + hS10
  · intro a
    refine (dressedAuxU_eq_hasDerivAt C (i := 0) hKL hSylv hrn hrx hsn hsx
      (Or.inl le_rfl) hM hMn a).congr_deriv ?_
    ring
  · intro a
    refine (dressedAuxW_shiftN_hasDerivAt c (j := 0) hKL hSylv hrn hrx hsn hsx
      (Or.inl le_rfl) hM hMn a).congr_deriv ?_
    have hshift_phi : shiftN (phi a) n m x =
        (c a (m + 1) - c a m) * shiftN (cauchyAuxW L dressedM s 0) n m x a := rfl
    rw [hshift_phi]
    ring

/-- **Second-type extended D\Delta^2 pKP system (`\eqref{2pKP+SCS2}`)** (`deriv` form). -/
theorem extSecond_pKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {c : Fin N → ℤ → ℂ} {p q : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x)) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun a ↦ c a k)
    let dressedM := dressedCauchyMatrix M C
    let u := cauchyScalar K L dressedM r s 0 0
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦ cauchyAuxU K dressedM r 0 b d t a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦
      (c a (d + 1) - c a d) * cauchyAuxW L dressedM s 0 b d t a
    deriv (fun t ↦ shiftM u n m t - shiftN u n m t) x =
      (p - q + shiftM u n m x - shiftN u n m x) *
        (u n m x + shiftNM u n m x - shiftM u n m x - shiftN u n m x) +
        ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) ∧
    (∀ a, shiftN (psi a) n m x - deriv (fun t ↦ psi a n m t) x =
      (p + u n m x - shiftN u n m x) * psi a n m x) ∧
    (∀ a, phi a n m x + deriv (fun t ↦ shiftN (phi a) n m t) x =
      (p + u n m x - shiftN u n m x) * shiftN (phi a) n m x) := by
  intro C dressedM u psi phi
  obtain ⟨h1, h2, h3⟩ :=
    extSecond_pKP_hasDerivAt hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm
  exact ⟨h1.deriv, fun a ↦ by have h2a := (h2 a).deriv; linear_combination -h2a,
    fun a ↦ by have h3a := (h3 a).deriv; linear_combination h3a⟩

/-- **Second-type extended potential D\Delta^2 KP system (`\eqref{2pKP=2}`)**
(`HasDerivAt` form): under `u_{\mathrm{pot}}(n, m, x) = u(n, m, x) - p n - q m`:
1) `\partial_x(\widehat{u}_{\mathrm{pot}} - \widetilde{u}_{\mathrm{pot}}) =
(\widehat{u}_{\mathrm{pot}} - \widetilde{u}_{\mathrm{pot}})
(u_{\mathrm{pot}} + \widehat{\widetilde{u}}_{\mathrm{pot}} -
\widehat{u}_{\mathrm{pot}} - \widetilde{u}_{\mathrm{pot}}) +
\Phi \cdot \widehat{\Psi} - \widetilde{\Phi} \cdot \widehat{\widetilde{\Psi}}`,
2) `\widetilde{\Psi} - \Psi_x = (u_{\mathrm{pot}} - \widetilde{u}_{\mathrm{pot}}) \Psi`,
3) `\Phi + \widetilde{\Phi}_x = (u_{\mathrm{pot}} - \widetilde{u}_{\mathrm{pot}})
\widetilde{\Phi}`. -/
theorem extSecond_potentialKP_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {c : Fin N → ℤ → ℂ} {p q : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x)) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun a ↦ c a k)
    let dressedM := dressedCauchyMatrix M C
    let u := cauchyScalar K L dressedM r s 0 0
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ u a b t - p * (a : ℂ) - q * (b : ℂ)
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦ cauchyAuxU K dressedM r 0 b d t a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦
      (c a (d + 1) - c a d) * cauchyAuxW L dressedM s 0 b d t a
    HasDerivAt (fun t ↦ shiftM upot n m t - shiftN upot n m t)
      ((shiftM upot n m x - shiftN upot n m x) *
        (upot n m x + shiftNM upot n m x - shiftM upot n m x - shiftN upot n m x) +
        ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x))) x ∧
    (∀ a, HasDerivAt (fun t ↦ psi a n m t)
      (shiftN (psi a) n m x - (upot n m x - shiftN upot n m x) * psi a n m x) x) ∧
    (∀ a, HasDerivAt (fun t ↦ shiftN (phi a) n m t)
      ((upot n m x - shiftN upot n m x) * shiftN (phi a) n m x - phi a n m x) x) := by
  intro C dressedM u upot psi phi
  obtain ⟨h1, h2, h3⟩ :=
    extSecond_pKP_hasDerivAt hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm
  have hdiff_eq : ∀ t, shiftM upot n m t - shiftN upot n m t =
      (shiftM u n m t - shiftN u n m t) + (p - q) := by
    intro t
    simp only [upot, shiftM_apply, shiftN_apply, Int.cast_add, Int.cast_one]
    ring
  have hpot_eq : upot n m x - shiftN upot n m x = p + u n m x - shiftN u n m x := by
    simp only [upot, shiftN_apply, Int.cast_add, Int.cast_one]
    ring
  refine ⟨?_, fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [funext hdiff_eq]
    refine (h1.add_const (p - q)).congr_deriv ?_
    simp only [upot, shiftM_apply, shiftN_apply, shiftNM_apply, Int.cast_add, Int.cast_one]
    ring
  · rw [hpot_eq]
    exact h2 a
  · rw [hpot_eq]
    exact h3 a

/-- **Second-type extended potential D\Delta^2 KP system (`\eqref{2pKP=2}`)** (`deriv` form). -/
theorem extSecond_potentialKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {c : Fin N → ℤ → ℂ} {p q : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x)) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun a ↦ c a k)
    let dressedM := dressedCauchyMatrix M C
    let u := cauchyScalar K L dressedM r s 0 0
    let upot : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ u a b t - p * (a : ℂ) - q * (b : ℂ)
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦ cauchyAuxU K dressedM r 0 b d t a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦
      (c a (d + 1) - c a d) * cauchyAuxW L dressedM s 0 b d t a
    deriv (fun t ↦ shiftM upot n m t - shiftN upot n m t) x =
      (shiftM upot n m x - shiftN upot n m x) *
        (upot n m x + shiftNM upot n m x - shiftM upot n m x - shiftN upot n m x) +
        ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) ∧
    (∀ a, shiftN (psi a) n m x - deriv (fun t ↦ psi a n m t) x =
      (upot n m x - shiftN upot n m x) * psi a n m x) ∧
    (∀ a, phi a n m x + deriv (fun t ↦ shiftN (phi a) n m t) x =
      (upot n m x - shiftN upot n m x) * shiftN (phi a) n m x) := by
  intro C dressedM u upot psi phi
  obtain ⟨h1, h2, h3⟩ :=
    extSecond_potentialKP_hasDerivAt hKL hSylv hrn hrm hrx hsn hsm hsx hM hMn hMm hMnm
  exact ⟨h1.deriv, fun a ↦ by have h2a := (h2 a).deriv; linear_combination -h2a,
    fun a ↦ by have h3a := (h3 a).deriv; linear_combination h3a⟩

end ExtendedSecondPKP

/-! ### 3. Second-type extended D\Delta^2 pmKP system -/

section ExtendedSecondPMKP

private theorem dressedPMKP_v_hasDerivAt {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} (C : ℤ → Matrix (Fin N) (Fin N) ℂ)
    {r s : ℤ → ℤ → ℝ → Fin N → ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ} (hM : IsUnit (1 + dressedCauchyMatrix M C n m x)) :
    let dressedM := dressedCauchyMatrix M C
    let u := cauchyScalar K L dressedM r s 0 0
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L dressedM r s (-1) 0 a b t
    HasDerivAt (fun t ↦ v n m t)
      (-cauchyScalar K L dressedM r s (-1) 1 n m x - u n m x * v n m x) x := by
  intro dressedM u v
  have hKm1 : (-1 : ℤ) + 1 = 0 := rfl
  have h01 : (0 : ℤ) + 1 = 1 := rfl
  have hS := hasDerivAt_dressedScalar C (i := -1) (j := 0) hKL hSylv hrx hsx
    (Or.inr hK) (Or.inl le_rfl) hM
  rw [hKm1, h01] at hS
  refine ((hasDerivAt_const x (1 : ℂ)).sub hS).congr_deriv ?_
  dsimp only [dressedM, u, v]
  ring

/-- **Second-type extended D\Delta^2 pmKP system (`\eqref{scs-2mkp-2}`, repaired)**:
for `C(m) = \mathrm{diag}(c_1(m), \dots, c_N(m))`, `v = 1 - U_{-1,0}`, `\psi_a = [u_{-1}]_a`,
and `\phi_a = (c_a(m + 1) - c_a(m)) [w_0]_a`:
1) `p (\frac{\widehat{v}}{\widehat{\widetilde{v}}} - \frac{v}{\widetilde{v}}) +
q (\frac{v}{\widehat{v}} - \frac{\widetilde{v}}{\widehat{\widetilde{v}}}) +
(\frac{\widehat{v}_x}{\widehat{v}} - \frac{\widetilde{v}_x}{\widetilde{v}}) =
\frac{\widetilde{\Phi} \cdot \widehat{\widetilde{\Psi}}}{\widehat{\widetilde{v}}} -
\frac{\Phi \cdot \widehat{\Psi}}{\widehat{v}}`,
2) `(\Phi + \widetilde{\Phi}_x) \widetilde{v} = \widetilde{\Phi} (\widetilde{v}_x + p v)`,
3) `\Psi_x \widetilde{v} = (\widetilde{\Psi} - p \Psi) v`. -/
theorem extSecond_pmKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {c : Fin N → ℤ → ℂ} {p q : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly) (hK : IsUnit K)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hvn : shiftN (fun a b t ↦ 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun i ↦ c i k))) r s (-1) 0 a b t) n m x ≠ 0)
    (hvm : shiftM (fun a b t ↦ 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun i ↦ c i k))) r s (-1) 0 a b t) n m x ≠ 0)
    (hvnm : shiftNM (fun a b t ↦ 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun i ↦ c i k))) r s (-1) 0 a b t) n m x ≠ 0) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun a ↦ c a k)
    let dressedM := dressedCauchyMatrix M C
    let v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L dressedM r s (-1) 0 a b t
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦ cauchyAuxU K dressedM r (-1) b d t a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦
      (c a (d + 1) - c a d) * cauchyAuxW L dressedM s 0 b d t a
    (p * (shiftM v n m x / shiftNM v n m x - v n m x / shiftN v n m x) +
      q * (v n m x / shiftM v n m x - shiftN v n m x / shiftNM v n m x) +
      (deriv (fun t ↦ shiftM v n m t) x / shiftM v n m x -
        deriv (fun t ↦ shiftN v n m t) x / shiftN v n m x) =
      ((fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) /
          shiftNM v n m x -
        ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x)) / shiftM v n m x) ∧
    (∀ a, (phi a n m x + deriv (fun t ↦ shiftN (phi a) n m t) x) * shiftN v n m x =
      shiftN (phi a) n m x * (deriv (fun t ↦ shiftN v n m t) x + p * v n m x)) ∧
    (∀ a, deriv (fun t ↦ psi a n m t) x * shiftN v n m x =
      (shiftN (psi a) n m x - p * psi a n m x) * v n m x) := by
  intro C dressedM v psi phi
  set u := cauchyScalar K L dressedM r s 0 0
  have hKm1 : (-1 : ℤ) + 1 = 0 := rfl
  have h01 : (0 : ℤ) + 1 = 1 := rfl
  have hSn0 := shiftN_dressedScalar C (i := -1) (j := 0) hKL hSylv hrn hsn
    (Or.inr hK) (Or.inl le_rfl) hM hMn
  have hSm0 := shiftM_dressedScalar C (i := -1) (j := 0) hKL hSylv hrm hsm
    (Or.inr hK) (Or.inl le_rfl) hM hMm
  have hSnm1 := shiftN_dressedScalar C (i := -1) (j := 0) (n := n) (m := m + 1)
    hKL hSylv hrn hsn (Or.inr hK) (Or.inl le_rfl) hMm hMnm
  have hSnm2 := shiftM_dressedScalar C (i := -1) (j := 0) (n := n + 1) (m := m)
    hKL hSylv hrm hsm (Or.inr hK) (Or.inl le_rfl) hMn hMnm
  rw [hKm1, h01] at hSn0 hSm0 hSnm1 hSnm2
  have hdot0 : cauchyAuxW L dressedM s 0 n m x ⬝ᵥ
      ((C (m + 1) - C m) *ᵥ shiftM (cauchyAuxU K dressedM r (-1)) n m x) =
      (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) :=
    dotProduct_diagonal_sub_mulVec c m
      (cauchyAuxW L dressedM s 0 n m x) (shiftM (cauchyAuxU K dressedM r (-1)) n m x)
  have hdotn : cauchyAuxW L dressedM s 0 (n + 1) m x ⬝ᵥ
      ((C (m + 1) - C m) *ᵥ shiftM (cauchyAuxU K dressedM r (-1)) (n + 1) m x) =
      (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x) :=
    dotProduct_diagonal_sub_mulVec c m
      (cauchyAuxW L dressedM s 0 (n + 1) m x)
      (shiftM (cauchyAuxU K dressedM r (-1)) (n + 1) m x)
  rw [hdot0] at hSm0
  rw [hdotn] at hSnm2
  rw [shiftN_apply, shiftN_apply] at hSn0 hSnm1
  rw [shiftM_apply, shiftM_apply] at hSm0 hSnm2
  have hbn : cauchyScalar K L dressedM r s (-1) 1 (n + 1) m x =
      p * (v n m x - shiftN v n m x) - shiftN v n m x * u n m x := by
    dsimp only [dressedM, u, v]
    rw [shiftN_apply]
    linear_combination -hSn0
  have hbm : cauchyScalar K L dressedM r s (-1) 1 n (m + 1) x =
      q * (v n m x - shiftM v n m x) - shiftM v n m x * u n m x +
      (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) := by
    dsimp only [dressedM, u, v]
    rw [shiftM_apply]
    linear_combination -hSm0
  have hbnm : p * shiftM v n m x - q * shiftN v n m x =
      (p - q + shiftM u n m x - shiftN u n m x) * shiftNM v n m x +
      (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x) := by
    dsimp only [dressedM, u, v]
    rw [shiftM_apply, shiftN_apply, shiftNM_apply, shiftM_apply, shiftN_apply]
    linear_combination hSnm1 - hSnm2
  have hdn : deriv (fun t ↦ shiftN v n m t) x =
      -cauchyScalar K L dressedM r s (-1) 1 (n + 1) m x - u (n + 1) m x * v (n + 1) m x :=
    (dressedPMKP_v_hasDerivAt C (n := n + 1) (m := m) hKL hK hSylv hrx hsx hMn).deriv
  have hdm : deriv (fun t ↦ shiftM v n m t) x =
      -cauchyScalar K L dressedM r s (-1) 1 n (m + 1) x - u n (m + 1) x * v n (m + 1) x :=
    (dressedPMKP_v_hasDerivAt C (n := n) (m := m + 1) hKL hK hSylv hrx hsx hMm).deriv
  have hvn_eq : deriv (fun t ↦ shiftN v n m t) x + p * v n m x =
      shiftN v n m x * (p + u n m x - shiftN u n m x) := by
    rw [hdn, hbn]; dsimp only [dressedM, u, v]; simp only [shiftN_apply]; ring
  have hvm_eq : deriv (fun t ↦ shiftM v n m t) x + q * v n m x =
      shiftM v n m x * (q + u n m x - shiftM u n m x) -
        (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x) := by
    rw [hdm, hbm]; dsimp only [dressedM, u, v]; simp only [shiftM_apply]; ring
  have hvn' : shiftN v n m x ≠ 0 := hvn
  have hvm' : shiftM v n m x ≠ 0 := hvm
  have hvnm' : shiftNM v n m x ≠ 0 := hvnm
  refine ⟨?_, ?_, ?_⟩
  · calc p * (shiftM v n m x / shiftNM v n m x - v n m x / shiftN v n m x) +
          q * (v n m x / shiftM v n m x - shiftN v n m x / shiftNM v n m x) +
          (deriv (fun t ↦ shiftM v n m t) x / shiftM v n m x -
            deriv (fun t ↦ shiftN v n m t) x / shiftN v n m x)
        = (p * shiftM v n m x - q * shiftN v n m x) / shiftNM v n m x -
            (deriv (fun t ↦ shiftN v n m t) x + p * v n m x) / shiftN v n m x +
            (deriv (fun t ↦ shiftM v n m t) x + q * v n m x) / shiftM v n m x := by ring
      _ = ((p - q + shiftM u n m x - shiftN u n m x) +
            ((fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) /
              shiftNM v n m x) -
            (p + u n m x - shiftN u n m x) +
            ((q + u n m x - shiftM u n m x) -
              ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x)) / shiftM v n m x) := by
          rw [hbnm, hvn_eq, hvm_eq, add_div, sub_div, mul_div_cancel_right₀ _ hvnm',
            mul_div_cancel_left₀ _ hvn', mul_div_cancel_left₀ _ hvm']
      _ = ((fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) /
              shiftNM v n m x -
            ((fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x)) / shiftM v n m x := by ring
  · intro a
    have hphi := (dressedAuxW_shiftN_hasDerivAt c (j := 0) hKL hSylv hrn hrx hsn hsx
      (Or.inl le_rfl) hM hMn a).deriv
    have hphi_eq : phi a n m x + deriv (fun t ↦ shiftN (phi a) n m t) x =
        (p + u n m x - shiftN u n m x) * shiftN (phi a) n m x := by
      rw [hphi]
      have hshift_phi : shiftN (phi a) n m x =
          (c a (m + 1) - c a m) * shiftN (cauchyAuxW L dressedM s 0) n m x a := rfl
      rw [hshift_phi]
      ring
    rw [hphi_eq, hvn_eq]
    ring
  · intro a
    have hpsi := (dressedAuxU_eq_hasDerivAt C (i := -1) hKL hSylv hrn hrx hsn hsx
      (Or.inr hK) hM hMn a).deriv
    rw [hpsi]
    have hsn_a := congrFun
      (shiftN_dressedAuxU C (i := -1) hKL hSylv hrn hsn (Or.inr hK) hM hMn) a
    rw [hKm1] at hsn_a
    simp only [shiftN_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsn_a
    have h1 : shiftN (psi a) n m x = cauchyAuxU K dressedM r (-1) (n + 1) m x a := rfl
    have h2 : psi a n m x = cauchyAuxU K dressedM r (-1) n m x a := rfl
    have h3 : shiftN (cauchyScalar K L dressedM r s (-1) 0) n m x =
        cauchyScalar K L dressedM r s (-1) 0 (n + 1) m x := rfl
    have h4 : shiftN v n m x = 1 - cauchyScalar K L dressedM r s (-1) 0 (n + 1) m x := rfl
    dsimp only [dressedM, v]
    rw [h1, h2, h3, h4, hsn_a]
    ring

end ExtendedSecondPMKP

/-! ### 4. Second-type extended D\Delta^2 SKP system -/

section ExtendedSecondSKP

/-- **Second-type extended D\Delta^2 SKP system (`\eqref{2SKP-2+scs=1}`, repaired)**:
for `C(m) = \mathrm{diag}(c_1(m), \dots, c_N(m))`,
`z(n, m, x) = U_{-1,-1}(n, m, x) - n / p - m / q - h_0 / r_0`, `\psi_a = [u_{-1}]_a`, and
`\phi_a = (c_a(m + 1) - c_a(m)) [w_{-1}]_a`:
1) `\frac{1 - \widehat{z}_x}{1 - \widetilde{z}_x} =
\frac{(\widehat{z} - \widehat{\widetilde{z}}) (q (z - \widehat{z}) - \Phi \cdot \widehat{\Psi})}
{(z - \widetilde{z}) (q (\widetilde{z} - \widehat{\widetilde{z}}) -
\widetilde{\Phi} \cdot \widehat{\widetilde{\Psi}})}`,
2) `\partial_x \widetilde{\Phi} = (p \widetilde{\Phi} - \Phi)
\frac{1 - \widetilde{z}_x}{p (z - \widetilde{z})}`,
3) `\partial_x \Psi = (\widetilde{\Psi} - p \Psi)
\frac{1 - z_x}{p (z - \widetilde{z})}`. -/
theorem extSecond_SKP_eq {N : ℕ} {K L : Matrix (Fin N) (Fin N) ℂ}
    {M : ℤ → ℤ → ℝ → Matrix (Fin N) (Fin N) ℂ} {r s : ℤ → ℤ → ℝ → Fin N → ℂ}
    {c : Fin N → ℤ → ℂ} {p q h₀ r₀ : ℂ} (hKL : IsCoprime K.charpoly (-L).charpoly)
    (hK : IsUnit K) (hL : IsUnit L) (hp : p ≠ 0) (hq : q ≠ 0)
    (hSylv : ∀ n m x, K * M n m x + M n m x * L = vecMulVec (r n m x) (s n m x))
    (hrn : ∀ n m x, shiftN r n m x = (p • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrm : ∀ n m x, shiftM r n m x = (q • (1 : Matrix (Fin N) (Fin N) ℂ) + K) *ᵥ r n m x)
    (hrx : ∀ n m x a, HasDerivAt (fun t ↦ r n m t a) ((K *ᵥ r n m x) a) x)
    (hsn : ∀ n m x, shiftN s n m x ᵥ* (p • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsm : ∀ n m x, shiftM s n m x ᵥ* (q • (1 : Matrix (Fin N) (Fin N) ℂ) - L) = s n m x)
    (hsx : ∀ n m x b, HasDerivAt (fun t ↦ s n m t b) ((s n m x ᵥ* L) b) x)
    {n m : ℤ} {x : ℝ}
    (hM : IsUnit (1 + dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k)) n m x))
    (hMn : IsUnit (1 + shiftN (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMm : IsUnit (1 + shiftM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hMnm : IsUnit (1 + shiftNM (dressedCauchyMatrix M (fun k ↦ diagonal (fun a ↦ c a k))) n m x))
    (hvn : 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun a ↦ c a k))) r s (-1) 0 (n + 1) m x ≠ 0)
    (hvnm : 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun a ↦ c a k))) r s (-1) 0 (n + 1) (m + 1) x ≠ 0)
    (hw0 : 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun a ↦ c a k))) r s 0 (-1) n m x ≠ 0)
    (hwn : 1 - cauchyScalar K L (dressedCauchyMatrix M
      (fun k ↦ diagonal (fun a ↦ c a k))) r s 0 (-1) (n + 1) m x ≠ 0) :
    let C : ℤ → Matrix (Fin N) (Fin N) ℂ := fun k ↦ Matrix.diagonal (fun a ↦ c a k)
    let dressedM := dressedCauchyMatrix M C
    let z : ℤ → ℤ → ℝ → ℂ := fun a b t ↦
      cauchyScalar K L dressedM r s (-1) (-1) a b t - (a : ℂ) / p - (b : ℂ) / q - h₀ / r₀
    let psi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦ cauchyAuxU K dressedM r (-1) b d t a
    let phi : Fin N → ℤ → ℤ → ℝ → ℂ := fun a b d t ↦
      (c a (d + 1) - c a d) * cauchyAuxW L dressedM s (-1) b d t a
    ((1 - deriv (fun t ↦ shiftM z n m t) x) / (1 - deriv (fun t ↦ shiftN z n m t) x) =
      ((shiftM z n m x - shiftNM z n m x) *
        (q * (z n m x - shiftM z n m x) -
          (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x))) /
        ((z n m x - shiftN z n m x) *
          (q * (shiftN z n m x - shiftNM z n m x) -
            (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)))) ∧
    (∀ a, deriv (fun t ↦ shiftN (phi a) n m t) x =
      (p * shiftN (phi a) n m x - phi a n m x) *
        ((1 - deriv (fun t ↦ shiftN z n m t) x) / (p * (z n m x - shiftN z n m x)))) ∧
    (∀ a, deriv (fun t ↦ psi a n m t) x =
      (shiftN (psi a) n m x - p * psi a n m x) *
        ((1 - deriv (fun t ↦ z n m t) x) / (p * (z n m x - shiftN z n m x)))) := by
  intro C dressedM z psi phi
  set v : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L dressedM r s (-1) 0 a b t
  set w : ℤ → ℤ → ℝ → ℂ := fun a b t ↦ 1 - cauchyScalar K L dressedM r s 0 (-1) a b t
  have hKm1 : (-1 : ℤ) + 1 = 0 := rfl
  have hzx : ∀ a b, IsUnit (1 + dressedM a b x) →
      1 - deriv (fun t ↦ z a b t) x = v a b x * w a b x := by
    intro a b hMab
    have hS := hasDerivAt_dressedScalar C (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrx hsx (Or.inr hK) (Or.inr hL) hMab
    rw [hKm1] at hS
    have hz_deriv : HasDerivAt (fun t ↦ z a b t)
        (cauchyScalar K L dressedM r s (-1) 0 a b x +
          cauchyScalar K L dressedM r s 0 (-1) a b x -
          cauchyScalar K L dressedM r s 0 (-1) a b x *
            cauchyScalar K L dressedM r s (-1) 0 a b x) x :=
      ((hS.sub_const ((a : ℂ) / p)).sub_const ((b : ℂ) / q)).sub_const (h₀ / r₀)
    rw [hz_deriv.deriv]
    dsimp only [v, w]
    ring
  have hpz : ∀ a b, IsUnit (1 + dressedM a b x) → IsUnit (1 + shiftN dressedM a b x) →
      p * (z a b x - shiftN z a b x) = shiftN v a b x * w a b x := by
    intro a b hMab hMnab
    have hS := shiftN_dressedScalar C (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrn hsn (Or.inr hK) (Or.inr hL) hMab hMnab
    rw [hKm1, shiftN_apply, shiftN_apply] at hS
    have hzdiff : z a b x - shiftN z a b x =
        cauchyScalar K L dressedM r s (-1) (-1) a b x -
          cauchyScalar K L dressedM r s (-1) (-1) (a + 1) b x + 1 / p := by
      simp only [z, shiftN_apply, Int.cast_add, Int.cast_one]
      ring
    have hprod : p * (cauchyScalar K L dressedM r s (-1) (-1) a b x -
          cauchyScalar K L dressedM r s (-1) (-1) (a + 1) b x) + 1 =
        (1 - cauchyScalar K L dressedM r s (-1) 0 (a + 1) b x) *
          (1 - cauchyScalar K L dressedM r s 0 (-1) a b x) := by
      linear_combination -hS
    rw [hzdiff, mul_add, mul_one_div_cancel hp]
    exact hprod
  have hqz : ∀ a b, IsUnit (1 + dressedM a b x) → IsUnit (1 + shiftM dressedM a b x) →
      q * (z a b x - shiftM z a b x) -
        (fun i ↦ phi i a b x) ⬝ᵥ (fun i ↦ shiftM (psi i) a b x) =
        shiftM v a b x * w a b x := by
    intro a b hMab hMmab
    have hS := shiftM_dressedScalar C (i := -1) (j := -1) (n := a) (m := b)
      hKL hSylv hrm hsm (Or.inr hK) (Or.inr hL) hMab hMmab
    rw [hKm1, shiftM_apply, shiftM_apply] at hS
    have hdot : cauchyAuxW L dressedM s (-1) a b x ⬝ᵥ
        ((C (b + 1) - C b) *ᵥ shiftM (cauchyAuxU K dressedM r (-1)) a b x) =
        (fun i ↦ phi i a b x) ⬝ᵥ (fun i ↦ shiftM (psi i) a b x) :=
      dotProduct_diagonal_sub_mulVec c b
        (cauchyAuxW L dressedM s (-1) a b x) (shiftM (cauchyAuxU K dressedM r (-1)) a b x)
    rw [hdot] at hS
    have hzdiff : z a b x - shiftM z a b x =
        cauchyScalar K L dressedM r s (-1) (-1) a b x -
          cauchyScalar K L dressedM r s (-1) (-1) a (b + 1) x + 1 / q := by
      simp only [z, shiftM_apply, Int.cast_add, Int.cast_one]
      ring
    have hprod : q * (cauchyScalar K L dressedM r s (-1) (-1) a b x -
          cauchyScalar K L dressedM r s (-1) (-1) a (b + 1) x) + 1 -
          (fun i ↦ phi i a b x) ⬝ᵥ (fun i ↦ shiftM (psi i) a b x) =
        (1 - cauchyScalar K L dressedM r s (-1) 0 a (b + 1) x) *
          (1 - cauchyScalar K L dressedM r s 0 (-1) a b x) := by
      linear_combination -hS
    rw [hzdiff, mul_add, mul_one_div_cancel hq]
    exact hprod
  have hz0_deriv : 1 - deriv (fun t ↦ z n m t) x = v n m x * w n m x := hzx n m hM
  have hzm_deriv : 1 - deriv (fun t ↦ shiftM z n m t) x = shiftM v n m x * shiftM w n m x :=
    hzx n (m + 1) hMm
  have hzn_deriv : 1 - deriv (fun t ↦ shiftN z n m t) x = shiftN v n m x * shiftN w n m x :=
    hzx (n + 1) m hMn
  have hq0 := hqz n m hM hMm
  have hpm : p * (shiftM z n m x - shiftNM z n m x) = shiftNM v n m x * shiftM w n m x :=
    hpz n (m + 1) hMm (by simpa only [shiftN_apply, shiftNM_apply] using hMnm)
  have hp0 : p * (z n m x - shiftN z n m x) = shiftN v n m x * w n m x := hpz n m hM hMn
  have hqn : q * (shiftN z n m x - shiftNM z n m x) -
      (fun i ↦ shiftN (phi i) n m x) ⬝ᵥ (fun i ↦ shiftNM (psi i) n m x) =
      shiftNM v n m x * shiftN w n m x :=
    hqz (n + 1) m hMn (by simpa only [shiftM_apply, shiftNM_apply] using hMnm)
  have hvn' : shiftN v n m x ≠ 0 := hvn
  have hvnm' : shiftNM v n m x ≠ 0 := hvnm
  have hw0' : w n m x ≠ 0 := hw0
  have hwn' : shiftN w n m x ≠ 0 := hwn
  refine ⟨?_, ?_, ?_⟩
  · rw [hzm_deriv, hzn_deriv]
    have hden1 : shiftN v n m x * shiftN w n m x ≠ 0 := mul_ne_zero hvn' hwn'
    have hden2 : (z n m x - shiftN z n m x) *
        (q * (shiftN z n m x - shiftNM z n m x) -
          (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) ≠ 0 := by
      intro hzero
      have hprod_ne : (shiftN v n m x * w n m x) * (shiftNM v n m x * shiftN w n m x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hvn' hw0') (mul_ne_zero hvnm' hwn')
      apply hprod_ne
      calc (shiftN v n m x * w n m x) * (shiftNM v n m x * shiftN w n m x)
          = (p * (z n m x - shiftN z n m x)) *
              (q * (shiftN z n m x - shiftNM z n m x) -
                (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x)) := by
            rw [← hp0, ← hqn]
        _ = p * ((z n m x - shiftN z n m x) *
              (q * (shiftN z n m x - shiftNM z n m x) -
                (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x))) := by ring
        _ = 0 := by rw [hzero, mul_zero]
    rw [div_eq_div_iff hden1 hden2]
    apply mul_left_cancel₀ hp
    calc p * ((shiftM v n m x * shiftM w n m x) *
          ((z n m x - shiftN z n m x) *
            (q * (shiftN z n m x - shiftNM z n m x) -
              (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x))))
        = (shiftM v n m x * shiftM w n m x) *
            ((p * (z n m x - shiftN z n m x)) *
              (q * (shiftN z n m x - shiftNM z n m x) -
                (fun a ↦ shiftN (phi a) n m x) ⬝ᵥ (fun a ↦ shiftNM (psi a) n m x))) := by ring
      _ = ((shiftNM v n m x * shiftM w n m x) * (shiftM v n m x * w n m x)) *
            (shiftN v n m x * shiftN w n m x) := by rw [hp0, hqn]; ring
      _ = p * (((shiftM z n m x - shiftNM z n m x) *
            (q * (z n m x - shiftM z n m x) -
              (fun a ↦ phi a n m x) ⬝ᵥ (fun a ↦ shiftM (psi a) n m x))) *
            (shiftN v n m x * shiftN w n m x)) := by rw [← hpm, ← hq0]; ring
  · intro a
    have hphi := (dressedAuxW_shiftN_hasDerivAt c (j := -1) hKL hSylv hrn hrx hsn hsx
      (Or.inr hL) hM hMn a).deriv
    rw [hphi, hzn_deriv, hp0]
    have hsn_a := congrFun
      (shiftN_dressedAuxW C (j := -1) hKL hSylv hrn hsn (Or.inr hL) hM hMn) a
    rw [hKm1] at hsn_a
    simp only [shiftN_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsn_a
    have hw_rel : p * shiftN (phi a) n m x - phi a n m x =
        (c a (m + 1) - c a m) * w n m x * shiftN (cauchyAuxW L dressedM s 0) n m x a := by
      have h1 : shiftN (phi a) n m x =
          (c a (m + 1) - c a m) * cauchyAuxW L dressedM s (-1) (n + 1) m x a := rfl
      have h2 : phi a n m x =
          (c a (m + 1) - c a m) * cauchyAuxW L dressedM s (-1) n m x a := rfl
      have h3 : shiftN (cauchyAuxW L dressedM s 0) n m x a =
          cauchyAuxW L dressedM s 0 (n + 1) m x a := rfl
      rw [h1, h2, h3, hsn_a]; dsimp only [w]; ring
    rw [hw_rel, mul_div_mul_left _ _ hvn']
    have hdiv : ((c a (m + 1) - c a m) * w n m x * shiftN (cauchyAuxW L dressedM s 0) n m x a) *
        (shiftN w n m x / w n m x) =
        (c a (m + 1) - c a m) * shiftN w n m x * shiftN (cauchyAuxW L dressedM s 0) n m x a := by
      rw [mul_assoc _ (w n m x), mul_comm (w n m x), ← mul_assoc, mul_assoc _ (w n m x),
        mul_div_cancel₀ _ hw0']; ring
    rw [hdiv]
    dsimp only [dressedM, w]; simp only [shiftN_apply]; ring
  · intro a
    have hpsi := (dressedAuxU_eq_hasDerivAt C (i := -1) hKL hSylv hrn hrx hsn hsx
      (Or.inr hK) hM hMn a).deriv
    rw [hpsi, hz0_deriv, hp0]
    have hsn_a := congrFun
      (shiftN_dressedAuxU C (i := -1) hKL hSylv hrn hsn (Or.inr hK) hM hMn) a
    rw [hKm1] at hsn_a
    simp only [shiftN_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsn_a
    have h1 : shiftN (psi a) n m x = cauchyAuxU K dressedM r (-1) (n + 1) m x a := rfl
    have h2 : psi a n m x = cauchyAuxU K dressedM r (-1) n m x a := rfl
    have h3 : shiftN v n m x = 1 - cauchyScalar K L dressedM r s (-1) 0 (n + 1) m x := rfl
    have h4 : shiftN (cauchyScalar K L dressedM r s (-1) 0) n m x =
        cauchyScalar K L dressedM r s (-1) 0 (n + 1) m x := rfl
    have hv_rel : shiftN (psi a) n m x - p * psi a n m x =
        shiftN v n m x * cauchyAuxU K dressedM r 0 n m x a := by
      rw [h1, h2, h3, hsn_a]; ring
    rw [hv_rel, mul_div_mul_right _ _ hw0']
    have hdiv : (shiftN v n m x * cauchyAuxU K dressedM r 0 n m x a) *
        (v n m x / shiftN v n m x) = v n m x * cauchyAuxU K dressedM r 0 n m x a := by
      rw [mul_comm (shiftN v n m x), mul_assoc, mul_div_cancel₀ _ hvn', mul_comm]
    rw [hdiv]
    change shiftN (psi a) n m x -
      (p + cauchyScalar K L dressedM r s (-1) 0 n m x -
        shiftN (cauchyScalar K L dressedM r s (-1) 0) n m x) *
        cauchyAuxU K dressedM r 0 n m x a -
      p * (psi a n m x - cauchyAuxU K dressedM r 0 n m x a) =
      v n m x * cauchyAuxU K dressedM r 0 n m x a
    dsimp only [v]; rw [h1, h2, h4, hsn_a]; ring

end ExtendedSecondSKP

end Papers.arxiv_2406_18101
