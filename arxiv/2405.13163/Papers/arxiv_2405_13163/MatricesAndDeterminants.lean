module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehra İşbilir, Işıl Arda Kösal, Murat
   Tosun, "Padovan and Perrin Hyperbolic Spinors", arXiv:2405.13163 (v1),
   https://arxiv.org/abs/2405.13163. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import «Papers».arxiv_2405_13163.ConjugationIdentities

/-!
# Matrix Equations, Summation Formulas, and Determinant Representations

This module formalizes Theorems 17 through 21 of Section 3 in İşbilir, Kösal, and Tosun
(*Padovan and Perrin Hyperbolic Spinors*, `arXiv:2405.13163v1`):

* **Theorem 17 (Padovan $Q$-Matrix Equations, Equations (33)–(34))**: Power equations
  $Q^n [\psi_0, \psi_1, \psi_2]^t = [\psi_n, \psi_{n+1}, \psi_{n+2}]^t$ and
  $Q^n [\phi_0, \phi_1, \phi_2]^t = [\phi_n, \phi_{n+1}, \phi_{n+2}]^t$.
* **Theorem 18 (Summation Formulas, Equations (35)–(37))**: Partial sums of $\psi_n, \phi_n$
  (`sum_padovanSpinor`, `sum_perrinSpinor`), even-indexed $\psi_{2n}, \phi_{2n}$
  (`sum_even_padovanSpinor`, `sum_even_perrinSpinor`), and odd-indexed $\psi_{2n+1}, \phi_{2n+1}$
  (`sum_odd_padovanSpinor`, `sum_odd_perrinSpinor`).
* **Theorem 19 (Padovan–Perrin Hyperbolic Spinor Relations, Equations (38)–(39))**:
  $\phi_n = 3 \psi_{n-5} + 2 \psi_{n-4}$ and
  $23 \psi_{n-1} = \phi_{n-3} + 8 \phi_{n-2} + 10 \phi_{n-1}$
  (`twentyThree_smul_padovanSpinorZ_eq_perrin`,
   `padovanSpinorZ_eq_inv_twentyThree_perrin`).
* **Theorem 20 (`specialdeterminatequalities`, Equations (40)–(41))**: $(n+1) \times (n+1)$
  Hessenberg determinant formulas for $\psi_n$ and $\phi_n$.
* **Theorem 21 (`ss`, `sss`, Equations (42)–(43))**: $(n+1) \times (n+1)$ reciprocal-Hessenberg
  determinant representation under the invertibility hypothesis $x_0 u = 1$.
-/

public section

namespace Papers.arxiv_2405_13163

open Matrix Finset

/-! ### 1. Padovan $Q$-Matrix Equations (Theorem 17) -/

section PadovanQMatrix

variable (R : Type*) [CommRing R]

/-- The $3 \times 3$ Padovan $Q$-matrix $\begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 1 & 1 & 0
\end{bmatrix}$ over `SplitComplex R`. -/
def padovanQMat : Matrix (Fin 3) (Fin 3) (SplitComplex R) :=
  !![0, 1, 0; 0, 0, 1; 1, 1, 0]

private lemma padovanQMat_mulVec_triple {u : ℕ → SplitComplex R}
    (hu : ∀ k : ℕ, u (k + 3) = u (k + 1) + u k) (n : ℕ) :
    (padovanQMat R).mulVec ![u n, u (n + 1), u (n + 2)] =
      ![u (n + 1), u (n + 2), u (n + 3)] := by
  funext j; fin_cases j
  · simp [padovanQMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [padovanQMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [padovanQMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hu n, add_comm]

private lemma padovanQMat_pow_mulVec_triple {u : ℕ → SplitComplex R}
    (hu : ∀ k : ℕ, u (k + 3) = u (k + 1) + u k) (n : ℕ) :
    ((padovanQMat R) ^ n).mulVec ![u 0, u 1, u 2] =
      ![u n, u (n + 1), u (n + 2)] := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, padovanQMat_mulVec_triple R hu m]

/-- Theorem 17 (a) (Equation (33)): $Q^n [\psi_0, \psi_1, \psi_2]^t =
[\psi_n, \psi_{n+1}, \psi_{n+2}]^t$ (evaluated componentwise for $i \in \{0, 1\}$). -/
theorem padovanQMat_pow_mulVec_padovanSpinor (n : ℕ) (i : Fin 2) :
    ((padovanQMat R) ^ n).mulVec ![padovanSpinor R 0 i, padovanSpinor R 1 i, padovanSpinor R 2 i] =
      ![padovanSpinor R n i, padovanSpinor R (n + 1) i, padovanSpinor R (n + 2) i] :=
  padovanQMat_pow_mulVec_triple R (u := fun k => padovanSpinor R k i)
    (fun k => congrFun (padovanSpinor_recurrence R k) i) n

/-- Theorem 17 (b) (Equation (34)): $Q^n [\phi_0, \phi_1, \phi_2]^t =
[\phi_n, \phi_{n+1}, \phi_{n+2}]^t$ (evaluated componentwise for $i \in \{0, 1\}$). -/
theorem padovanQMat_pow_mulVec_perrinSpinor (n : ℕ) (i : Fin 2) :
    ((padovanQMat R) ^ n).mulVec ![perrinSpinor R 0 i, perrinSpinor R 1 i, perrinSpinor R 2 i] =
      ![perrinSpinor R n i, perrinSpinor R (n + 1) i, perrinSpinor R (n + 2) i] :=
  padovanQMat_pow_mulVec_triple R (u := fun k => perrinSpinor R k i)
    (fun k => congrFun (perrinSpinor_recurrence R k) i) n

end PadovanQMatrix

/-! ### 2. Summation Formulas (Theorem 18) -/

section SummationFormulas

variable (R : Type*) [CommRing R]

private lemma spinor_step_sum_all {u : ℕ → HyperbolicSpinor R}
    (hu : ∀ k : ℕ, u (k + 3) = u (k + 1) + u k) (k : ℕ) :
    u (k + 6) - u (k + 5) = u (k + 1) := by
  have h1 := hu (k + 3)
  have h2 := hu (k + 2)
  have h3 := hu (k + 1)
  have e6 : k + 3 + 3 = k + 6 := by omega
  have e4 : k + 3 + 1 = k + 4 := by omega
  have e5 : k + 2 + 3 = k + 5 := by omega
  have e3 : k + 2 + 1 = k + 3 := by omega
  have e4' : k + 1 + 3 = k + 4 := by omega
  have e2 : k + 1 + 1 = k + 2 := by omega
  rw [e6, e4] at h1
  rw [e5, e3] at h2
  rw [e4', e2] at h3
  rw [h1, h2, h3]
  abel

private lemma sum_range_succ_of_rec {u : ℕ → HyperbolicSpinor R}
    (hu : ∀ k : ℕ, u (k + 3) = u (k + 1) + u k) (m : ℕ) :
    ∑ n ∈ range (m + 1), u n = u (m + 5) - u 4 := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton]
    have h1 := hu 2
    have h2 := hu 1
    have h3 := hu 0
    rw [h1, h2, h3]
    abel
  | succ k ih =>
    rw [sum_range_succ, ih]
    have hstep := spinor_step_sum_all R hu k
    have e6 : k + 1 + 5 = k + 6 := by omega
    rw [e6]
    calc
      u (k + 5) - u 4 + u (k + 1)
        = u (k + 5) - u 4 + (u (k + 6) - u (k + 5)) := by rw [hstep]
      _ = u (k + 6) - u 4 := by abel

private lemma sum_even_range_succ_of_rec {u : ℕ → HyperbolicSpinor R}
    (hu : ∀ k : ℕ, u (k + 3) = u (k + 1) + u k) (m : ℕ) :
    ∑ n ∈ range (m + 1), u (2 * n) = u (2 * m + 3) - u 1 := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, mul_zero]
    have h := hu 0
    rw [h]
    abel
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h := hu (2 * k + 2)
    have e5 : 2 * (k + 1) + 3 = 2 * k + 2 + 3 := by omega
    have e3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
    have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e5, e2, h, e3]
    abel

private lemma sum_odd_range_succ_of_rec {u : ℕ → HyperbolicSpinor R}
    (hu : ∀ k : ℕ, u (k + 3) = u (k + 1) + u k) (m : ℕ) :
    ∑ n ∈ range (m + 1), u (2 * n + 1) = u (2 * m + 4) - u 2 := by
  induction m with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, mul_zero, zero_add]
    have h := hu 1
    rw [h]
    abel
  | succ k ih =>
    rw [sum_range_succ, ih]
    have h := hu (2 * k + 3)
    have e6 : 2 * (k + 1) + 4 = 2 * k + 3 + 3 := by omega
    have e4 : 2 * k + 3 + 1 = 2 * k + 4 := by omega
    have e3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [e6, e3, h, e4]
    abel

private lemma padovanSpinor_four :
    padovanSpinor R 4 = mkSpinor (mkHyp 2 5) (mkHyp (-3) 4) := by
  have h := padovanSpinor_recurrence R 1
  have h1 : (1 : ℕ) + 3 = 4 := rfl
  have h2 : (1 : ℕ) + 1 = 2 := rfl
  rw [h1, h2, padovanSpinor_two, padovanSpinor_one, mkSpinor_add, mkHyp_add, mkHyp_add] at h
  rw [h]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

private lemma perrinSpinor_four :
    perrinSpinor R 4 = mkSpinor (mkHyp 2 7) (mkHyp (-5) 5) := by
  have h := perrinSpinor_recurrence R 1
  have h1 : (1 : ℕ) + 3 = 4 := rfl
  have h2 : (1 : ℕ) + 1 = 2 := rfl
  rw [h1, h2, perrinSpinor_two, perrinSpinor_one, mkSpinor_add, mkHyp_add, mkHyp_add] at h
  rw [h]
  exact mkSpinor_ext (mkHyp_ext (by ring) (by ring)) (mkHyp_ext (by ring) (by ring))

/-- Theorem 18 (a) (Equation (35)): $\sum_{n=0}^{m} \psi_n = \psi_{m+5} - \psi_4$ and
$\sum_{n=0}^{m} \phi_n = \phi_{m+5} - \phi_4$. -/
theorem sum_padovanSpinor (m : ℕ) :
    ∑ n ∈ range (m + 1), padovanSpinor R n =
      padovanSpinor R (m + 5) - mkSpinor (mkHyp 2 5) (mkHyp (-3) 4) := by
  rw [sum_range_succ_of_rec R (padovanSpinor_recurrence R) m, padovanSpinor_four]

theorem sum_perrinSpinor (m : ℕ) :
    ∑ n ∈ range (m + 1), perrinSpinor R n =
      perrinSpinor R (m + 5) - mkSpinor (mkHyp 2 7) (mkHyp (-5) 5) := by
  rw [sum_range_succ_of_rec R (perrinSpinor_recurrence R) m, perrinSpinor_four]

/-- Theorem 18 (b) (Equation (36)): $\sum_{n=0}^{m} \psi_{2n} = \psi_{2m+3} - \psi_1$ and
$\sum_{n=0}^{m} \phi_{2n} = \phi_{2m+3} - \phi_1$. -/
theorem sum_even_padovanSpinor (m : ℕ) :
    ∑ n ∈ range (m + 1), padovanSpinor R (2 * n) =
      padovanSpinor R (2 * m + 3) - mkSpinor (mkHyp 1 2) (mkHyp (-1) 2) := by
  rw [sum_even_range_succ_of_rec R (padovanSpinor_recurrence R) m, padovanSpinor_one]

theorem sum_even_perrinSpinor (m : ℕ) :
    ∑ n ∈ range (m + 1), perrinSpinor R (2 * n) =
      perrinSpinor R (2 * m + 3) - mkSpinor (mkHyp 0 2) (mkHyp (-2) 3) := by
  rw [sum_even_range_succ_of_rec R (perrinSpinor_recurrence R) m, perrinSpinor_one]

/-- Theorem 18 (c) (Equation (37)): $\sum_{n=0}^{m} \psi_{2n+1} = \psi_{2m+4} - \psi_2$ and
$\sum_{n=0}^{m} \phi_{2n+1} = \phi_{2m+4} - \phi_2$. -/
theorem sum_odd_padovanSpinor (m : ℕ) :
    ∑ n ∈ range (m + 1), padovanSpinor R (2 * n + 1) =
      padovanSpinor R (2 * m + 4) - mkSpinor (mkHyp 1 3) (mkHyp (-2) 2) := by
  rw [sum_odd_range_succ_of_rec R (padovanSpinor_recurrence R) m, padovanSpinor_two]

theorem sum_odd_perrinSpinor (m : ℕ) :
    ∑ n ∈ range (m + 1), perrinSpinor R (2 * n + 1) =
      perrinSpinor R (2 * m + 4) - mkSpinor (mkHyp 2 5) (mkHyp (-3) 2) := by
  rw [sum_odd_range_succ_of_rec R (perrinSpinor_recurrence R) m, perrinSpinor_two]

end SummationFormulas

/-! ### 3. Linear Relations Between Padovan and Perrin Hyperbolic Spinors (Theorem 19) -/

section PadovanPerrinRelations

variable (R : Type*) [CommRing R]

/-- Theorem 19 (a) (Equation (38)): $\phi_n = 3 \psi_{n-5} + 2 \psi_{n-4}$ for all
$n \in \mathbb{Z}$. -/
theorem perrinSpinorZ_eq_three_padovan_add_two_padovan (n : ℤ) :
    perrinSpinorZ R n =
      (3 : R) • padovanSpinorZ R (n - 5) + (2 : R) • padovanSpinorZ R (n - 4) := by
  rw [perrinSpinorZ_eq, padovanSpinorZ_eq, padovanSpinorZ_eq, rsmul_mkSpinor, rsmul_mkSpinor,
    rsmul_mkHyp, rsmul_mkHyp, rsmul_mkHyp, rsmul_mkHyp, mkSpinor_add, mkHyp_add, mkHyp_add]
  refine mkSpinor_ext (mkHyp_ext ?_ ?_) (mkHyp_ext ?_ ?_)
  · have h := congrArg (Int.cast : ℤ → R) (perrinZ_eq_padovanZ n)
    push_cast at h; exact h
  · have h := congrArg (Int.cast : ℤ → R) (perrinZ_eq_padovanZ (n + 3))
    have e1 : n + 3 - 5 = n - 5 + 3 := by omega
    have e2 : n + 3 - 4 = n - 4 + 3 := by omega
    rw [e1, e2] at h; push_cast at h; exact h
  · have h := congrArg (Int.cast : ℤ → R) (perrinZ_eq_padovanZ (n + 1))
    have e1 : n + 1 - 5 = n - 5 + 1 := by omega
    have e2 : n + 1 - 4 = n - 4 + 1 := by omega
    rw [e1, e2] at h; push_cast at h; linear_combination -h
  · have h := congrArg (Int.cast : ℤ → R) (perrinZ_eq_padovanZ (n + 2))
    have e1 : n + 2 - 5 = n - 5 + 2 := by omega
    have e2 : n + 2 - 4 = n - 4 + 2 := by omega
    rw [e1, e2] at h; push_cast at h; exact h

/-- Theorem 19 (b) (Equation (39)) in cleared-denominator form:
$23 \psi_{n-1} = \phi_{n-3} + 8 \phi_{n-2} + 10 \phi_{n-1}$ for all $n \in \mathbb{Z}$. -/
theorem twentyThree_smul_padovanSpinorZ_eq_perrin (n : ℤ) :
    (23 : R) • padovanSpinorZ R (n - 1) =
      perrinSpinorZ R (n - 3) + (8 : R) • perrinSpinorZ R (n - 2) +
        (10 : R) • perrinSpinorZ R (n - 1) := by
  rw [padovanSpinorZ_eq, perrinSpinorZ_eq, perrinSpinorZ_eq, perrinSpinorZ_eq, rsmul_mkSpinor,
    rsmul_mkSpinor, rsmul_mkSpinor, rsmul_mkHyp, rsmul_mkHyp, rsmul_mkHyp, rsmul_mkHyp,
    rsmul_mkHyp, rsmul_mkHyp, mkSpinor_add, mkSpinor_add, mkHyp_add, mkHyp_add, mkHyp_add,
    mkHyp_add]
  refine mkSpinor_ext (mkHyp_ext ?_ ?_) (mkHyp_ext ?_ ?_)
  · have h := congrArg (Int.cast : ℤ → R) (twentyThree_mul_padovanZ_eq_perrinZ n)
    push_cast at h; exact h
  · have h := congrArg (Int.cast : ℤ → R) (twentyThree_mul_padovanZ_eq_perrinZ (n + 3))
    have e1 : n + 3 - 1 = n - 1 + 3 := by omega
    have e2 : n + 3 - 3 = n - 3 + 3 := by omega
    have e3 : n + 3 - 2 = n - 2 + 3 := by omega
    rw [e1, e2, e3] at h; push_cast at h; exact h
  · have h := congrArg (Int.cast : ℤ → R) (twentyThree_mul_padovanZ_eq_perrinZ (n + 1))
    have e1 : n + 1 - 1 = n - 1 + 1 := by omega
    have e2 : n + 1 - 3 = n - 3 + 1 := by omega
    have e3 : n + 1 - 2 = n - 2 + 1 := by omega
    rw [e1, e2, e3] at h; push_cast at h; linear_combination -h
  · have h := congrArg (Int.cast : ℤ → R) (twentyThree_mul_padovanZ_eq_perrinZ (n + 2))
    have e1 : n + 2 - 1 = n - 1 + 2 := by omega
    have e2 : n + 2 - 3 = n - 3 + 2 := by omega
    have e3 : n + 2 - 2 = n - 2 + 2 := by omega
    rw [e1, e2, e3] at h; push_cast at h; exact h

/-- Theorem 19 (b) (Equation (39)) over a field $K$ with $\mathrm{char}(K) \neq 23$:
$\psi_{n-1} = \frac{1}{23} (\phi_{n-3} + 8 \phi_{n-2} + 10 \phi_{n-1})$. -/
theorem padovanSpinorZ_eq_inv_twentyThree_perrin {K : Type*} [Field K]
    (h23 : (23 : K) ≠ 0) (n : ℤ) :
    padovanSpinorZ K (n - 1) =
      ((23 : K)⁻¹) • (perrinSpinorZ K (n - 3) + (8 : K) • perrinSpinorZ K (n - 2) +
        (10 : K) • perrinSpinorZ K (n - 1)) := by
  rw [← twentyThree_smul_padovanSpinorZ_eq_perrin K n, smul_smul, inv_mul_cancel₀ h23, one_smul]

end PadovanPerrinRelations

/-! ### 4. Determinant Representations (Theorems 20 & 21) -/

section Determinants

variable {A : Type*} [CommRing A]

/-- Pure `ℕ × ℕ` entry function for the Hessenberg matrix of Theorem 20. -/
private def padovanHessenbergEntry (x₀ x₁ x₂ : A) (r c : ℕ) : A :=
  if c = 0 then
    if r = 0 then x₀
    else if r = 1 then x₁
    else if r = 2 then x₂
    else 0
  else if c = r + 1 then -1
  else if 3 ≤ r then
    if r = c + 1 then 1
    else if r = c + 2 then 1
    else 0
  else 0

/-- The $(n+1) \times (n+1)$ Hessenberg matrix of Theorem 20 (Equations (40)–(41)) with
initial column $(x_0, x_1, x_2, 0, \dots, 0)^t$, superdiagonal $-1$, and subdiagonals
$(1, 1)$ starting at row $3$. -/
def padovanHessenbergMat (x₀ x₁ x₂ : A) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  Matrix.of fun i j => padovanHessenbergEntry x₀ x₁ x₂ i.1 j.1

private lemma padovanHessenbergEntry_superdiag (x₀ x₁ x₂ : A) (r : ℕ) :
    padovanHessenbergEntry x₀ x₁ x₂ r (r + 1) = -1 := by
  rcases r with _ | _ | _ | r <;> simp [padovanHessenbergEntry]

private lemma padovanHessenbergEntry_eq_zero_of_lt (x₀ x₁ x₂ : A) {r c : ℕ} (h : r + 1 < c) :
    padovanHessenbergEntry x₀ x₁ x₂ r c = 0 := by
  simp only [padovanHessenbergEntry]
  split_ifs <;> first | rfl | omega

private lemma padovanHessenbergEntry_row_ge_three (x₀ x₁ x₂ : A) {m c : ℕ}
    (hm : 2 ≤ m) (hc : c ≤ m) :
    padovanHessenbergEntry x₀ x₁ x₂ (m + 1) c = if c = m ∨ c + 1 = m then 1 else 0 := by
  by_cases hcm : c = m
  · subst hcm
    rcases c with _ | _ | c
    · omega
    · omega
    · simp [padovanHessenbergEntry]
  · by_cases hc1 : c + 1 = m
    · have hm' : m = c + 1 := hc1.symm
      subst hm'
      rcases c with _ | c
      · omega
      · simp [padovanHessenbergEntry]
    · by_cases hc0 : c = 0
      · subst hc0
        simp [padovanHessenbergEntry, show m ≠ 0 by omega, show m ≠ 1 by omega,
          show (0 : ℕ) ≠ m by omega, show (1 : ℕ) ≠ m by omega]
      · simp [padovanHessenbergEntry, hcm, hc1, hc0, show c ≠ m + 2 by omega,
          show 3 ≤ m + 1 by omega, show m ≠ c by omega, show m ≠ c + 1 by omega]

private lemma padovanHessenbergMat_submatrix_last_col (x₀ x₁ x₂ : A) (m : ℕ) :
    (padovanHessenbergMat x₀ x₁ x₂ (m + 1)).submatrix
      (Fin.succAbove ⟨m, by omega⟩) Fin.castSucc =
    Matrix.of fun (i j : Fin (m + 1)) =>
      if i.1 < m then padovanHessenbergEntry x₀ x₁ x₂ i.1 j.1
      else if m = 0 then (if j.1 = 0 then x₁ else 0)
      else if m = 1 then (if j.1 = 0 then x₂ else 0)
      else if j.1 = m ∨ j.1 + 1 = m then 1
      else 0 := by
  ext i j
  simp only [Matrix.submatrix_apply, padovanHessenbergMat, Matrix.of_apply, Fin.val_castSucc]
  by_cases him : i.1 < m
  · have hlt : Fin.castSucc i < (⟨m, by omega⟩ : Fin (m + 2)) := him
    have hsucc : (Fin.succAbove ⟨m, by omega⟩ i).1 = i.1 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
    simp only [him, ↓reduceIte, hsucc]
  · have hige : (⟨m, by omega⟩ : Fin (m + 2)) ≤ Fin.castSucc i := by
      change m ≤ i.1; omega
    have hsucc : (Fin.succAbove ⟨m, by omega⟩ i).1 = i.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hige, Fin.val_succ]
    have hieq : i.1 = m := by omega
    rw [hsucc, hieq]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rcases m with _ | _ | m
    · simp [padovanHessenbergEntry]
    · have hj1 : j.1 ≤ 1 := by omega
      interval_cases j.1 <;> simp [padovanHessenbergEntry]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact padovanHessenbergEntry_row_ge_three x₀ x₁ x₂ (by omega) (by omega)

private lemma det_padovanHessenbergMat_aux (x₀ x₁ x₂ : A) (k : ℕ) :
    (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).det =
      (padovanHessenbergMat x₀ x₁ x₂ (k + 1)).det +
        (padovanHessenbergMat x₀ x₁ x₂ k).det := by
  let M₃ := padovanHessenbergMat x₀ x₁ x₂ (k + 3)
  change M₃.det = _
  rw [Matrix.det_succ_column (A := M₃) (Fin.last (k + 3))]
  have hcol : ∀ i : Fin (k + 4), i ≠ ⟨k + 2, by omega⟩ → M₃ i (Fin.last (k + 3)) = 0 := by
    rintro ⟨i, hi4⟩ hi
    have hne : i ≠ k + 2 := fun h => hi (by subst h; rfl)
    simp only [M₃, padovanHessenbergMat, Matrix.of_apply, Fin.val_last]
    by_cases hlt : i < k + 2
    · exact padovanHessenbergEntry_eq_zero_of_lt x₀ x₁ x₂ (by omega)
    · have hi3 : i = k + 3 := by omega
      subst hi3
      simp [padovanHessenbergEntry]
  rw [Finset.sum_eq_single ⟨k + 2, by omega⟩
    (fun i _ hi => by rw [hcol i hi, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hentry : M₃ ⟨k + 2, by omega⟩ (Fin.last (k + 3)) = -1 :=
    padovanHessenbergEntry_superdiag x₀ x₁ x₂ (k + 2)
  rw [hentry]
  have hsign1 :
      (-1 : A) ^ ((⟨k + 2, by omega⟩ : Fin (k + 4)).1 + (Fin.last (k + 3)).1) * (-1) = 1 := by
    simp only [Fin.val_last]
    have hexp : k + 2 + (k + 3) = 2 * (k + 2) + 1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  rw [hsign1, one_mul]
  let B := M₃.submatrix (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc
  have hB := padovanHessenbergMat_submatrix_last_col x₀ x₁ x₂ (k + 2)
  have hB_eq : M₃.submatrix (Fin.succAbove ⟨k + 2, by omega⟩) (Fin.last (k + 3)).succAbove = B := by
    rw [Fin.succAbove_last]
  rw [hB_eq]
  rw [Matrix.det_succ_row (A := B) (Fin.last (k + 2))]
  have hrow : ∀ j : Fin (k + 3),
      j ≠ ⟨k + 1, by omega⟩ → j ≠ ⟨k + 2, by omega⟩ → B (Fin.last (k + 2)) j = 0 := by
    rintro ⟨j, hj3⟩ hj1 hj2
    have hne1 : j ≠ k + 1 := fun h => hj1 (by subst h; rfl)
    have hne2 : j ≠ k + 2 := fun h => hj2 (by subst h; rfl)
    change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
      (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc (Fin.last (k + 2)) ⟨j, hj3⟩ = 0
    rw [hB]
    simp only [Matrix.of_apply, Fin.val_last]
    have hlt : ¬ (k + 2 < k + 2) := Nat.lt_irrefl _
    have hk0 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    simp only [hlt, hk0, hk1, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  have hsum2 :
      ∑ j : Fin (k + 3),
        (-1 : A) ^ ((Fin.last (k + 2)).1 + j.1) * B (Fin.last (k + 2)) j *
          (B.submatrix (Fin.last (k + 2)).succAbove j.succAbove).det =
      (-1 : A) ^ ((Fin.last (k + 2)).1 + (⟨k + 1, by omega⟩ : Fin (k + 3)).1) *
        B (Fin.last (k + 2)) ⟨k + 1, by omega⟩ *
        (B.submatrix (Fin.last (k + 2)).succAbove
          (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove).det +
      (-1 : A) ^ ((Fin.last (k + 2)).1 + (⟨k + 2, by omega⟩ : Fin (k + 3)).1) *
        B (Fin.last (k + 2)) ⟨k + 2, by omega⟩ *
        (B.submatrix (Fin.last (k + 2)).succAbove
          (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove).det := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k + 1, by omega⟩ : Fin (k + 3)))]
    congr 1
    rw [Finset.sum_eq_single (⟨k + 2, by omega⟩ : Fin (k + 3))]
    · intro j hj hne
      have hne1 : j ≠ ⟨k + 1, by omega⟩ := (Finset.mem_erase.mp hj).1
      rw [hrow j hne1 hne, mul_zero, zero_mul]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
  rw [hsum2]
  have hB_k1 : B (Fin.last (k + 2)) ⟨k + 1, by omega⟩ = 1 := by
    change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
      (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc (Fin.last (k + 2)) ⟨k + 1, by omega⟩ = 1
    rw [hB]
    simp only [Matrix.of_apply, Fin.val_last]
    have hk1 : k + 2 ≠ 1 := by omega
    simp [hk1]
  have hB_k2 : B (Fin.last (k + 2)) ⟨k + 2, by omega⟩ = 1 := by
    change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
      (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc (Fin.last (k + 2)) ⟨k + 2, by omega⟩ = 1
    rw [hB]
    simp only [Matrix.of_apply, Fin.val_last]
    have hk1 : k + 2 ≠ 1 := by omega
    simp [hk1]
  have hsign_k1 :
      (-1 : A) ^ ((Fin.last (k + 2)).1 + (⟨k + 1, by omega⟩ : Fin (k + 3)).1) * 1 = -1 := by
    simp only [Fin.val_last, mul_one]
    have hexp : k + 2 + (k + 1) = 2 * (k + 1) + 1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hsign_k2 :
      (-1 : A) ^ ((Fin.last (k + 2)).1 + (⟨k + 2, by omega⟩ : Fin (k + 3)).1) * 1 = 1 := by
    simp only [Fin.val_last, mul_one]
    have hexp : k + 2 + (k + 2) = 2 * (k + 2) := by omega
    rw [hexp, pow_mul]
    norm_num
  rw [hB_k1, hB_k2, hsign_k1, hsign_k2, neg_one_mul, one_mul]
  have hsub_k2 :
      B.submatrix (Fin.last (k + 2)).succAbove (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove =
        padovanHessenbergMat x₀ x₁ x₂ (k + 1) := by
    ext i j
    change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
      (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc
      ((Fin.last (k + 2)).succAbove i) ((⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove j) =
      padovanHessenbergMat x₀ x₁ x₂ (k + 1) i j
    rw [hB]
    have hj : (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove j = Fin.castSucc j :=
      Fin.succAbove_of_castSucc_lt _ _ j.2
    rw [Fin.succAbove_last, hj]
    simp only [Matrix.of_apply, Fin.val_castSucc, i.2, ↓reduceIte, padovanHessenbergMat]
  let C := B.submatrix (Fin.last (k + 2)).succAbove (⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove
  have hC_det : C.det = -(padovanHessenbergMat x₀ x₁ x₂ k).det := by
    rw [Matrix.det_succ_column (A := C) (Fin.last (k + 1))]
    have hCcol : ∀ i : Fin (k + 2), i ≠ Fin.last (k + 1) → C i (Fin.last (k + 1)) = 0 := by
      intro i hi
      have hne : i.1 ≠ k + 1 := fun h => hi (Fin.ext h)
      change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
        (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc
        ((Fin.last (k + 2)).succAbove i)
        ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove (Fin.last (k + 1))) = 0
      rw [hB]
      have hi' : ((Fin.last (k + 2)).succAbove i).1 = i.1 := by
        rw [Fin.succAbove_last]; rfl
      have hj' : ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove (Fin.last (k + 1))).1 = k + 2 := by
        have hle : (⟨k + 1, by omega⟩ : Fin (k + 3)) ≤ Fin.castSucc (Fin.last (k + 1)) := by
          change k + 1 ≤ k + 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp
      simp only [Matrix.of_apply, hi', hj', i.2, ↓reduceIte]
      have hlt : i.1 + 1 < k + 2 := by omega
      exact padovanHessenbergEntry_eq_zero_of_lt x₀ x₁ x₂ hlt
    rw [Finset.sum_eq_single (Fin.last (k + 1))
      (fun i _ hi => by rw [hCcol i hi, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hCentry : C (Fin.last (k + 1)) (Fin.last (k + 1)) = -1 := by
      change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
        (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc
        ((Fin.last (k + 2)).succAbove (Fin.last (k + 1)))
        ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove (Fin.last (k + 1))) = -1
      rw [hB]
      have hi' : ((Fin.last (k + 2)).succAbove (Fin.last (k + 1))).1 = k + 1 := by
        rw [Fin.succAbove_last]; rfl
      have hj' : ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove (Fin.last (k + 1))).1 = k + 2 := by
        have hle : (⟨k + 1, by omega⟩ : Fin (k + 3)) ≤ Fin.castSucc (Fin.last (k + 1)) := by
          change k + 1 ≤ k + 1; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp
      simp only [Matrix.of_apply, hi', hj', Nat.lt_succ_self, ↓reduceIte]
      exact padovanHessenbergEntry_superdiag x₀ x₁ x₂ (k + 1)
    have hCsub :
        C.submatrix (Fin.last (k + 1)).succAbove (Fin.last (k + 1)).succAbove =
          padovanHessenbergMat x₀ x₁ x₂ k := by
      ext i j
      change (padovanHessenbergMat x₀ x₁ x₂ (k + 3)).submatrix
        (Fin.succAbove ⟨k + 2, by omega⟩) Fin.castSucc
        ((Fin.last (k + 2)).succAbove ((Fin.last (k + 1)).succAbove i))
        ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove ((Fin.last (k + 1)).succAbove j)) =
        padovanHessenbergMat x₀ x₁ x₂ k i j
      rw [hB]
      have hi' : ((Fin.last (k + 2)).succAbove ((Fin.last (k + 1)).succAbove i)).1 = i.1 := by
        rw [Fin.succAbove_last, Fin.succAbove_last]; rfl
      have hj' : ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove ((Fin.last (k + 1)).succAbove j)).1 =
          j.1 := by
        rw [Fin.succAbove_last]
        change ((⟨k + 1, by omega⟩ : Fin (k + 3)).succAbove (Fin.castSucc j)).1 = j.1
        have hlt : Fin.castSucc (Fin.castSucc j) < (⟨k + 1, by omega⟩ : Fin (k + 3)) := j.2
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      have hilt : i.1 < k + 2 := by omega
      simp only [Matrix.of_apply, hi', hilt, ↓reduceIte, padovanHessenbergMat, hj']
    rw [hCentry, hCsub]
    have hCsign : (-1 : A) ^ ((Fin.last (k + 1)).1 + (Fin.last (k + 1)).1) * (-1) = -1 := by
      simp only [Fin.val_last, ← two_mul, pow_mul]
      norm_num
    rw [hCsign, neg_one_mul]
  change -(C.det) + (B.submatrix (Fin.last (k + 2)).succAbove
    (⟨k + 2, by omega⟩ : Fin (k + 3)).succAbove).det =
    (padovanHessenbergMat x₀ x₁ x₂ (k + 1)).det + (padovanHessenbergMat x₀ x₁ x₂ k).det
  rw [hC_det, hsub_k2]
  ring

/-- General determinant theorem for any Padovan-type third-order linear recurrence
$x_{n+3} = x_{n+1} + x_n$ over a commutative ring $A$. -/
theorem det_padovanHessenbergMat_of_rec {x : ℕ → A}
    (hx : ∀ k : ℕ, x (k + 3) = x (k + 1) + x k) (n : ℕ) :
    (padovanHessenbergMat (x 0) (x 1) (x 2) n).det = x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Matrix.det_fin_one]
      simp [padovanHessenbergMat, padovanHessenbergEntry]
    | 1 =>
      rw [Matrix.det_fin_two]
      simp [padovanHessenbergMat, padovanHessenbergEntry]
    | 2 =>
      rw [Matrix.det_fin_three]
      simp [padovanHessenbergMat, padovanHessenbergEntry]
    | m + 3 =>
      rw [det_padovanHessenbergMat_aux, ih (m + 1) (by omega), ih m (by omega), hx m]

/-- Theorem 20 (a) (Equation (40)): Hessenberg determinant formula for Padovan hyperbolic
spinors $\psi_n$. -/
theorem det_padovanHessenbergMat_padovanSpinor (R : Type*) [CommRing R] (n : ℕ) (i : Fin 2) :
    (padovanHessenbergMat (padovanSpinor R 0 i) (padovanSpinor R 1 i)
      (padovanSpinor R 2 i) n).det = padovanSpinor R n i :=
  det_padovanHessenbergMat_of_rec (x := fun k => padovanSpinor R k i)
    (fun k => congrFun (padovanSpinor_recurrence R k) i) n

/-- Theorem 20 (b) (Equation (41)): Hessenberg determinant formula for Perrin hyperbolic
spinors $\phi_n$. -/
theorem det_padovanHessenbergMat_perrinSpinor (R : Type*) [CommRing R] (n : ℕ) (i : Fin 2) :
    (padovanHessenbergMat (perrinSpinor R 0 i) (perrinSpinor R 1 i)
      (perrinSpinor R 2 i) n).det = perrinSpinor R n i :=
  det_padovanHessenbergMat_of_rec (x := fun k => perrinSpinor R k i)
    (fun k => congrFun (perrinSpinor_recurrence R k) i) n

/-- Pure `ℕ × ℕ` entry function for the reciprocal-Hessenberg matrix of Theorem 21. -/
private def padovanRecipEntry (x₀ x₁ x₂ u : A) (r c : ℕ) : A :=
  if r = 0 then
    if c = 0 then x₀ else if c = 1 then 1 else 0
  else if r = 1 then
    if c = 0 then -x₁ else if c = 2 then u else 0
  else if r = 2 then
    if c = 1 then -x₂ else if c = 3 then 1 else 0
  else if r = 3 then
    if c = 1 then x₀ else if c = 2 then -1 else if c = 4 then 1 else 0
  else if c = r + 1 then 1
  else if r = c + 1 then -1
  else if r = c + 2 then 1
  else 0

/-- The $(n+1) \times (n+1)$ reciprocal-Hessenberg matrix of Theorem 21 (Equations (42)–(43))
with parameter $u$ in position $(1, 2)$ representing $x_0^{-1}$ when $x_0$ is invertible. -/
def padovanRecipMat (x₀ x₁ x₂ u : A) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
  Matrix.of fun i j => padovanRecipEntry x₀ x₁ x₂ u i.1 j.1

private lemma padovanRecipEntry_superdiag (x₀ x₁ x₂ u : A) {r : ℕ} (hr : 2 ≤ r) :
    padovanRecipEntry x₀ x₁ x₂ u r (r + 1) = 1 := by
  simp only [padovanRecipEntry]
  split_ifs <;> first | rfl | omega

private lemma padovanRecipEntry_eq_zero_of_lt (x₀ x₁ x₂ u : A) {r c : ℕ}
    (hc : 3 ≤ c) (h : r + 1 < c) :
    padovanRecipEntry x₀ x₁ x₂ u r c = 0 := by
  simp only [padovanRecipEntry]
  split_ifs <;> first | rfl | omega

private lemma padovanRecipEntry_row_ge_four (x₀ x₁ x₂ u : A) {m c : ℕ} (hm : 3 ≤ m) (hc : c ≤ m) :
    padovanRecipEntry x₀ x₁ x₂ u (m + 1) c =
      if c = m then -1 else if c + 1 = m then 1 else 0 := by
  by_cases hcm : c = m
  · subst hcm
    rcases c with _ | _ | _ | c
    · omega
    · omega
    · omega
    · simp [padovanRecipEntry]
  · by_cases hc1 : c + 1 = m
    · have hm' : m = c + 1 := hc1.symm
      subst hm'
      rcases c with _ | _ | c
      · omega
      · omega
      · simp [padovanRecipEntry]
    · simp [padovanRecipEntry, hcm, hc1, show m ≠ 0 by omega, show m + 1 ≠ 2 by omega,
        show m + 1 ≠ 3 by omega, show c ≠ m + 2 by omega, show m ≠ c by omega,
        show m ≠ c + 1 by omega]

private lemma padovanRecipMat_submatrix_last_col (x₀ x₁ x₂ u : A) (m : ℕ) :
    (padovanRecipMat x₀ x₁ x₂ u (m + 1)).submatrix
      (Fin.succAbove ⟨m, by omega⟩) Fin.castSucc =
    Matrix.of fun (i j : Fin (m + 1)) =>
      if i.1 < m then padovanRecipEntry x₀ x₁ x₂ u i.1 j.1
      else if m = 0 then (if j.1 = 0 then -x₁ else 0)
      else if m = 1 then (if j.1 = 1 then -x₂ else 0)
      else if m = 2 then (if j.1 = 1 then x₀ else if j.1 = 2 then -1 else 0)
      else if j.1 = m then -1
      else if j.1 + 1 = m then 1
      else 0 := by
  ext i j
  simp only [Matrix.submatrix_apply, padovanRecipMat, Matrix.of_apply, Fin.val_castSucc]
  by_cases him : i.1 < m
  · have hlt : Fin.castSucc i < (⟨m, by omega⟩ : Fin (m + 2)) := him
    have hsucc : (Fin.succAbove ⟨m, by omega⟩ i).1 = i.1 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
    simp only [him, ↓reduceIte, hsucc]
  · have hige : (⟨m, by omega⟩ : Fin (m + 2)) ≤ Fin.castSucc i := by
      change m ≤ i.1; omega
    have hsucc : (Fin.succAbove ⟨m, by omega⟩ i).1 = i.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hige, Fin.val_succ]
    have hieq : i.1 = m := by omega
    rw [hsucc, hieq]
    simp only [Nat.lt_irrefl, ↓reduceIte]
    rcases m with _ | _ | _ | m
    · simp [padovanRecipEntry]
    · have hj1 : j.1 ≤ 1 := by omega
      interval_cases j.1 <;> simp [padovanRecipEntry]
    · have hj2 : j.1 ≤ 2 := by omega
      interval_cases j.1 <;> simp [padovanRecipEntry]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact padovanRecipEntry_row_ge_four x₀ x₁ x₂ u (by omega) (by omega)

private lemma det_padovanRecipMat_aux (x₀ x₁ x₂ u : A) (k : ℕ) :
    (padovanRecipMat x₀ x₁ x₂ u (k + 4)).det =
      (padovanRecipMat x₀ x₁ x₂ u (k + 2)).det +
        (padovanRecipMat x₀ x₁ x₂ u (k + 1)).det := by
  let M₄ := padovanRecipMat x₀ x₁ x₂ u (k + 4)
  change M₄.det = _
  rw [Matrix.det_succ_column (A := M₄) (Fin.last (k + 4))]
  have hcol : ∀ i : Fin (k + 5), i ≠ ⟨k + 3, by omega⟩ → M₄ i (Fin.last (k + 4)) = 0 := by
    rintro ⟨i, hi5⟩ hi
    have hne : i ≠ k + 3 := fun h => hi (by subst h; rfl)
    simp only [M₄, padovanRecipMat, Matrix.of_apply, Fin.val_last]
    by_cases hlt : i < k + 3
    · exact padovanRecipEntry_eq_zero_of_lt x₀ x₁ x₂ u (by omega) (by omega)
    · have hi4 : i = k + 4 := by omega
      subst hi4
      simp [padovanRecipEntry]
  rw [Finset.sum_eq_single ⟨k + 3, by omega⟩
    (fun i _ hi => by rw [hcol i hi, mul_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  have hentry : M₄ ⟨k + 3, by omega⟩ (Fin.last (k + 4)) = 1 :=
    padovanRecipEntry_superdiag x₀ x₁ x₂ u (r := k + 3) (by omega)
  rw [hentry]
  have hsign1 :
      (-1 : A) ^ ((⟨k + 3, by omega⟩ : Fin (k + 5)).1 + (Fin.last (k + 4)).1) * 1 = -1 := by
    simp only [Fin.val_last, mul_one]
    have hexp : k + 3 + (k + 4) = 2 * (k + 3) + 1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  rw [hsign1, neg_one_mul]
  let B := M₄.submatrix (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc
  have hB := padovanRecipMat_submatrix_last_col x₀ x₁ x₂ u (k + 3)
  have hB_eq : M₄.submatrix (Fin.succAbove ⟨k + 3, by omega⟩) (Fin.last (k + 4)).succAbove = B := by
    rw [Fin.succAbove_last]
  rw [hB_eq]
  rw [Matrix.det_succ_row (A := B) (Fin.last (k + 3))]
  have hrow : ∀ j : Fin (k + 4),
      j ≠ ⟨k + 2, by omega⟩ → j ≠ ⟨k + 3, by omega⟩ → B (Fin.last (k + 3)) j = 0 := by
    rintro ⟨j, hj4⟩ hj2 hj3
    have hne2 : j ≠ k + 2 := fun h => hj2 (by subst h; rfl)
    have hne3 : j ≠ k + 3 := fun h => hj3 (by subst h; rfl)
    change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
      (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc (Fin.last (k + 3)) ⟨j, hj4⟩ = 0
    rw [hB]
    simp only [Matrix.of_apply, Fin.val_last]
    have hlt : ¬ (k + 3 < k + 3) := Nat.lt_irrefl _
    have hk0 : k + 3 ≠ 0 := by omega
    have hk1 : k + 3 ≠ 1 := by omega
    have hk2 : k + 3 ≠ 2 := by omega
    simp only [hlt, hk0, hk1, hk2, ↓reduceIte]
    split_ifs <;> first | rfl | omega
  have hsum2 :
      ∑ j : Fin (k + 4),
        (-1 : A) ^ ((Fin.last (k + 3)).1 + j.1) * B (Fin.last (k + 3)) j *
          (B.submatrix (Fin.last (k + 3)).succAbove j.succAbove).det =
      (-1 : A) ^ ((Fin.last (k + 3)).1 + (⟨k + 2, by omega⟩ : Fin (k + 4)).1) *
        B (Fin.last (k + 3)) ⟨k + 2, by omega⟩ *
        (B.submatrix (Fin.last (k + 3)).succAbove
          (⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove).det +
      (-1 : A) ^ ((Fin.last (k + 3)).1 + (⟨k + 3, by omega⟩ : Fin (k + 4)).1) *
        B (Fin.last (k + 3)) ⟨k + 3, by omega⟩ *
        (B.submatrix (Fin.last (k + 3)).succAbove
          (⟨k + 3, by omega⟩ : Fin (k + 4)).succAbove).det := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k + 2, by omega⟩ : Fin (k + 4)))]
    congr 1
    rw [Finset.sum_eq_single (⟨k + 3, by omega⟩ : Fin (k + 4))]
    · intro j hj hne
      have hne2 : j ≠ ⟨k + 2, by omega⟩ := (Finset.mem_erase.mp hj).1
      rw [hrow j hne2 hne, mul_zero, zero_mul]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
  rw [hsum2]
  have hB_k2 : B (Fin.last (k + 3)) ⟨k + 2, by omega⟩ = 1 := by
    change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
      (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc (Fin.last (k + 3)) ⟨k + 2, by omega⟩ = 1
    rw [hB]
    simp only [Matrix.of_apply, Fin.val_last]
    have hk1 : k + 3 ≠ 1 := by omega
    have hk2 : k + 3 ≠ 2 := by omega
    simp [hk1, hk2]
  have hB_k3 : B (Fin.last (k + 3)) ⟨k + 3, by omega⟩ = -1 := by
    change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
      (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc (Fin.last (k + 3)) ⟨k + 3, by omega⟩ = -1
    rw [hB]
    simp only [Matrix.of_apply, Fin.val_last]
    have hk1 : k + 3 ≠ 1 := by omega
    have hk2 : k + 3 ≠ 2 := by omega
    simp [hk1, hk2]
  have hsign_k2 :
      (-1 : A) ^ ((Fin.last (k + 3)).1 + (⟨k + 2, by omega⟩ : Fin (k + 4)).1) * 1 = -1 := by
    simp only [Fin.val_last, mul_one]
    have hexp : k + 3 + (k + 2) = 2 * (k + 2) + 1 := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hsign_k3 :
      (-1 : A) ^ ((Fin.last (k + 3)).1 + (⟨k + 3, by omega⟩ : Fin (k + 4)).1) * (-1) = -1 := by
    simp only [Fin.val_last]
    have hexp : k + 3 + (k + 3) = 2 * (k + 3) := by omega
    rw [hexp, pow_mul]
    norm_num
  rw [hB_k2, hB_k3, hsign_k2, hsign_k3, neg_one_mul, neg_one_mul]
  have hsub_k3 :
      B.submatrix (Fin.last (k + 3)).succAbove (⟨k + 3, by omega⟩ : Fin (k + 4)).succAbove =
        padovanRecipMat x₀ x₁ x₂ u (k + 2) := by
    ext i j
    change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
      (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc
      ((Fin.last (k + 3)).succAbove i) ((⟨k + 3, by omega⟩ : Fin (k + 4)).succAbove j) =
      padovanRecipMat x₀ x₁ x₂ u (k + 2) i j
    rw [hB]
    have hj : (⟨k + 3, by omega⟩ : Fin (k + 4)).succAbove j = Fin.castSucc j :=
      Fin.succAbove_of_castSucc_lt _ _ j.2
    rw [Fin.succAbove_last, hj]
    simp only [Matrix.of_apply, Fin.val_castSucc, i.2, ↓reduceIte, padovanRecipMat]
  let C := B.submatrix (Fin.last (k + 3)).succAbove (⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove
  have hC_det : C.det = (padovanRecipMat x₀ x₁ x₂ u (k + 1)).det := by
    rw [Matrix.det_succ_column (A := C) (Fin.last (k + 2))]
    have hCcol : ∀ i : Fin (k + 3), i ≠ Fin.last (k + 2) → C i (Fin.last (k + 2)) = 0 := by
      intro i hi
      have hne : i.1 ≠ k + 2 := fun h => hi (Fin.ext h)
      change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
        (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc
        ((Fin.last (k + 3)).succAbove i)
        ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove (Fin.last (k + 2))) = 0
      rw [hB]
      have hi' : ((Fin.last (k + 3)).succAbove i).1 = i.1 := by
        rw [Fin.succAbove_last]; rfl
      have hj' : ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove (Fin.last (k + 2))).1 = k + 3 := by
        have hle : (⟨k + 2, by omega⟩ : Fin (k + 4)) ≤ Fin.castSucc (Fin.last (k + 2)) := by
          change k + 2 ≤ k + 2; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp
      simp only [Matrix.of_apply, hi', hj', i.2, ↓reduceIte]
      have hlt : i.1 + 1 < k + 3 := by omega
      exact padovanRecipEntry_eq_zero_of_lt x₀ x₁ x₂ u (by omega) hlt
    rw [Finset.sum_eq_single (Fin.last (k + 2))
      (fun i _ hi => by rw [hCcol i hi, mul_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    have hCentry : C (Fin.last (k + 2)) (Fin.last (k + 2)) = 1 := by
      change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
        (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc
        ((Fin.last (k + 3)).succAbove (Fin.last (k + 2)))
        ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove (Fin.last (k + 2))) = 1
      rw [hB]
      have hi' : ((Fin.last (k + 3)).succAbove (Fin.last (k + 2))).1 = k + 2 := by
        rw [Fin.succAbove_last]; rfl
      have hj' : ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove (Fin.last (k + 2))).1 = k + 3 := by
        have hle : (⟨k + 2, by omega⟩ : Fin (k + 4)) ≤ Fin.castSucc (Fin.last (k + 2)) := by
          change k + 2 ≤ k + 2; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]; simp
      simp only [Matrix.of_apply, hi', hj', Nat.lt_succ_self, ↓reduceIte]
      exact padovanRecipEntry_superdiag x₀ x₁ x₂ u (by omega)
    have hCsub :
        C.submatrix (Fin.last (k + 2)).succAbove (Fin.last (k + 2)).succAbove =
          padovanRecipMat x₀ x₁ x₂ u (k + 1) := by
      ext i j
      change (padovanRecipMat x₀ x₁ x₂ u (k + 4)).submatrix
        (Fin.succAbove ⟨k + 3, by omega⟩) Fin.castSucc
        ((Fin.last (k + 3)).succAbove ((Fin.last (k + 2)).succAbove i))
        ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove ((Fin.last (k + 2)).succAbove j)) =
        padovanRecipMat x₀ x₁ x₂ u (k + 1) i j
      rw [hB]
      have hi' : ((Fin.last (k + 3)).succAbove ((Fin.last (k + 2)).succAbove i)).1 = i.1 := by
        rw [Fin.succAbove_last, Fin.succAbove_last]; rfl
      have hj' : ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove ((Fin.last (k + 2)).succAbove j)).1 =
          j.1 := by
        rw [Fin.succAbove_last]
        change ((⟨k + 2, by omega⟩ : Fin (k + 4)).succAbove (Fin.castSucc j)).1 = j.1
        have hlt : Fin.castSucc (Fin.castSucc j) < (⟨k + 2, by omega⟩ : Fin (k + 4)) := j.2
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      have hilt : i.1 < k + 3 := by omega
      simp only [Matrix.of_apply, hi', hilt, ↓reduceIte, padovanRecipMat, hj']
    rw [hCentry, hCsub]
    have hCsign : (-1 : A) ^ ((Fin.last (k + 2)).1 + (Fin.last (k + 2)).1) * 1 = 1 := by
      simp only [Fin.val_last, mul_one, ← two_mul, pow_mul]
      norm_num
    rw [hCsign, one_mul]
  change -(-C.det + -(B.submatrix (Fin.last (k + 3)).succAbove
    (⟨k + 3, by omega⟩ : Fin (k + 4)).succAbove).det) =
    (padovanRecipMat x₀ x₁ x₂ u (k + 2)).det + (padovanRecipMat x₀ x₁ x₂ u (k + 1)).det
  rw [hC_det, hsub_k3]
  ring

/-- Theorem 21 (Equations (42)–(43)) under the exact invertibility hypothesis $x_0 u = 1$:
for any sequence $x_{n+3} = x_{n+1} + x_n$, $\det(\mathrm{padovanRecipMat}(x_0, x_1, x_2, u, n)) =
x_n$. -/
theorem det_padovanRecipMat_of_rec {x : ℕ → A} {u : A} (hu : x 0 * u = 1)
    (hx : ∀ k : ℕ, x (k + 3) = x (k + 1) + x k) (n : ℕ) :
    (padovanRecipMat (x 0) (x 1) (x 2) u n).det = x n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      rw [Matrix.det_fin_one]
      simp [padovanRecipMat, padovanRecipEntry]
    | 1 =>
      rw [Matrix.det_fin_two]
      simp [padovanRecipMat, padovanRecipEntry]
    | 2 =>
      rw [Matrix.det_fin_three]
      simp only [padovanRecipMat, padovanRecipEntry, Matrix.of_apply, Fin.isValue]
      norm_num
      calc
        x 0 * u * x 2 = 1 * x 2 := by rw [hu]
        _ = x 2 := one_mul _
    | 3 =>
      rw [Matrix.det_succ_column (A := padovanRecipMat (x 0) (x 1) (x 2) u 3) (Fin.last 3)]
      have hcol : ∀ i : Fin 4, i ≠ 2 →
          padovanRecipMat (x 0) (x 1) (x 2) u 3 i (Fin.last 3) = 0 := by
        intro i hi
        fin_cases i
        · simp [padovanRecipMat, padovanRecipEntry]
        · simp [padovanRecipMat, padovanRecipEntry]
        · exact absurd rfl hi
        · simp [padovanRecipMat, padovanRecipEntry]
      rw [Finset.sum_eq_single 2
        (fun i _ hi => by rw [hcol i hi, mul_zero, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)]
      let S : Matrix (Fin 3) (Fin 3) A :=
        (padovanRecipMat (x 0) (x 1) (x 2) u 3).submatrix
          (2 : Fin 4).succAbove (Fin.last 3).succAbove
      have hS_eq : S = Matrix.of ![![x 0, 1, 0], ![-x 1, 0, u], ![0, x 0, -1]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [S, padovanRecipMat, padovanRecipEntry, Fin.succAbove]
      have hsub3 : S.det = -(x 1 + x 0) := by
        rw [hS_eq, Matrix.det_fin_three]
        simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        calc
          x 0 * 0 * -1 - x 0 * u * x 0 - 1 * -x 1 * -1 +
              1 * u * 0 + 0 * -x 1 * x 0 - 0 * 0 * 0
            = -(x 0 * u) * x 0 - x 1 := by ring
          _ = -(1) * x 0 - x 1 := by rw [hu]
          _ = -(x 1 + x 0) := by ring
      have he3 : padovanRecipMat (x 0) (x 1) (x 2) u 3 2 (Fin.last 3) = 1 := by
        simp [padovanRecipMat, padovanRecipEntry]
      change (-1 : A) ^ ((2 : Fin 4).1 + (Fin.last 3).1) *
        padovanRecipMat (x 0) (x 1) (x 2) u 3 2 (Fin.last 3) * S.det = x 3
      rw [he3, hsub3, hx 0]
      simp only [Fin.val_last, Fin.isValue, mul_one]
      have hsign : (-1 : A) ^ ((2 : Fin 4).1 + 3) = -1 := by norm_num
      rw [hsign]
      ring
    | m + 4 =>
      rw [det_padovanRecipMat_aux, ih (m + 2) (by omega), ih (m + 1) (by omega), hx (m + 1)]

/-- Explicit inverse of the first component $\psi_{0,0} = 1 + 2j$ over a field $K$ with
$\mathrm{char}(K) \neq 3$. -/
lemma padovanSpinor_zero_fst_mul_inv {K : Type*} [Field K] (h3 : (3 : K) ≠ 0) :
    padovanSpinor K 0 0 * mkHyp (-(3 : K)⁻¹) (2 * (3 : K)⁻¹) = 1 := by
  have h0 : padovanSpinor K 0 0 = mkHyp (1 : K) 2 := by simp [padovanSpinor_zero]
  rw [h0]
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [QuadraticAlgebra.re_mul, mkHyp_re, mkHyp_im, QuadraticAlgebra.re_one]
    field_simp
    norm_num
  · simp only [QuadraticAlgebra.im_mul, mkHyp_re, mkHyp_im, QuadraticAlgebra.im_one]
    field_simp
    norm_num

/-- Theorem 21 (a) (Equation (42)) specialized to the invertible first component $\psi_{n,0}$
over any field $K$ with $\mathrm{char}(K) \neq 3$ (e.g. $\mathbb{Q}$, $\mathbb{R}$,
$\mathbb{C}$). -/
theorem det_padovanRecipMat_padovanSpinor_fst {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (n : ℕ) :
    (padovanRecipMat (padovanSpinor K 0 0) (padovanSpinor K 1 0) (padovanSpinor K 2 0)
      (mkHyp (-(3 : K)⁻¹) (2 * (3 : K)⁻¹)) n).det = padovanSpinor K n 0 :=
  det_padovanRecipMat_of_rec (x := fun k => padovanSpinor K k 0)
    (padovanSpinor_zero_fst_mul_inv h3)
    (fun k => congrFun (padovanSpinor_recurrence K k) 0) n

/-- Explicit inverse of the second component $\phi_{0,1} = 2j$ over a field $K$ with
$\mathrm{char}(K) \neq 2$. -/
lemma perrinSpinor_zero_snd_mul_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    perrinSpinor K 0 1 * mkHyp 0 ((2 : K)⁻¹) = 1 := by
  have h0 : perrinSpinor K 0 1 = mkHyp (0 : K) 2 := by simp [perrinSpinor_zero]
  rw [h0]
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [QuadraticAlgebra.re_mul, mkHyp_re, mkHyp_im, QuadraticAlgebra.re_one]
    field_simp
    norm_num
  · simp only [QuadraticAlgebra.im_mul, mkHyp_re, mkHyp_im, QuadraticAlgebra.im_one]
    simp

/-- Theorem 21 (b) (Equation (43)) specialized to the invertible second component $\phi_{n,1}$
over any field $K$ with $\mathrm{char}(K) \neq 2$ (e.g. $\mathbb{Q}$, $\mathbb{R}$,
$\mathbb{C}$). -/
theorem det_padovanRecipMat_perrinSpinor_snd {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (n : ℕ) :
    (padovanRecipMat (perrinSpinor K 0 1) (perrinSpinor K 1 1) (perrinSpinor K 2 1)
      (mkHyp 0 ((2 : K)⁻¹)) n).det = perrinSpinor K n 1 :=
  det_padovanRecipMat_of_rec (x := fun k => perrinSpinor K k 1)
    (perrinSpinor_zero_snd_mul_inv h2)
    (fun k => congrFun (perrinSpinor_recurrence K k) 1) n

end Determinants

end Papers.arxiv_2405_13163
