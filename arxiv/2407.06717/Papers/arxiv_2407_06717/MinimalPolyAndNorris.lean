module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Itin, "Acoustic axes conditions
   revised", arXiv:2407.06717 (v1), https://arxiv.org/abs/2407.06717. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2407_06717.Defs

import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Norris Tensor and Minimal Polynomial Conditions for Acoustic Axes

This module formalizes the Norris tensor condition and the minimal polynomial approach to
acoustic axes from Yakov Itin, *Acoustic axes conditions revised* (`arXiv:2407.06717v1`),
under standard Lean axioms.

## Main declarations

- `tripleProd`, `norrisTensor`, `tripleProd_shift_invariant`, `norrisTensor_reducedChristoffel`,
  `tripleProd_eq_norrisTensor`, `norrisTensor_symm`, `norrisTensor_traceless`,
  `tripleProd_diagonal`, `norrisTensor_diagonal_012`, `norrisTensor_eq_zero_iff_tripleProd_zero`:
  scalar triple product and third-order Norris tensor theory.
- `minpoly_eq_charpoly_of_distinct_eigenvalues`, `natDegree_minpoly_of_distinct_eigenvalues`,
  `minpoly_eq_quadratic_of_acousticAxis_ne_zero`, `natDegree_minpoly_of_acousticAxis_ne_zero`,
  `minpoly_zero`, `natDegree_minpoly_zero`, `isAcousticAxis_iff_natDegree_minpoly_le_two`,
  `isAcousticAxis_iff_minpoly_eq`, `sq_eq_sixth_trace_sq_of_minpoly_eq`,
  `eq_speedParam_of_minpoly_eq`: minimal polynomial characterizations of acoustic axes
  (degree $3$ for generic directions, degree $2$ for double axes, degree $1$ for spherical axes).
- `minpoly_eq_iff_adjoint_eq`, `adjoint_eq_mul_self_steps`: equivalence between minimal polynomial
  and adjoint equations.
- `minpoly_eq_iff_components`, `minpoly_eq_iff_components_traceless`,
  `minpoly_eq_of_offDiag_system`, `minpoly_exists_iff_khatkevich_frac`,
  `minpoly_eq_iff_of_offDiag_zero`, `minpoly_exists_iff_of_two_offDiag_zero_01`,
  `minpoly_exists_iff_of_two_offDiag_zero_12`, `minpoly_exists_iff_of_two_offDiag_zero_02`,
  `minpoly_one_offDiag_zero_imp`: component-wise analysis in generic and exceptional cases.
- `isAcousticAxis_iff_norrisTensor_eq_zero`, `norrisTensor_eq_zero_iff_minpoly`: equivalence
  between the Norris tensor and minimal polynomial conditions.

## Source correspondence

Section 3.4 (`Nor1`–`Nor6`, `Nor3aa`–`Nor5aa`) and Sections 4.1–4.4 (Propositions 4 and 5,
`min1-0`–`min1-6`, `min-vs1`–`min-vs5`, `min-comp-0`–`min-comp-6`, `Nor2aaa`, `Nor3`) of
`arXiv:2407.06717v1`.

## Formalization Notes

Equation `Nor5` (line 494) omits the symmetrization factor $1/6$ in the diagonal Norris tensor
component $\phi_{123}$; `norrisTensor_diagonal_012` proves the exact identity with factor $1/6$
(see `Counterexamples.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_06717

open Matrix Polynomial

/-! ### 1. Scalar Triple Product and Norris Tensor -/

/-- The scalar triple product $[a, b, c] = a \cdot (b \times c)$ in $\mathbb{R}^3$. -/
def tripleProd (a b c : Fin 3 → ℝ) : ℝ :=
  dotProduct a (crossProduct b c)

theorem tripleProd_def (a b c : Fin 3 → ℝ) :
    tripleProd a b c = dotProduct a (crossProduct b c) := rfl

/-- The scalar triple product equals the determinant of the matrix with rows `a`, `b`, `c`. -/
theorem tripleProd_eq_det (a b c : Fin 3 → ℝ) :
    tripleProd a b c = Matrix.det (Matrix.of ![a, b, c]) :=
  triple_product_eq_det a b c

/-- Expansion of the scalar triple product via the 3D Levi-Civita symbol `Matrix.leviCivita3`. -/
theorem tripleProd_eq_sum_leviCivita3 (a b c : Fin 3 → ℝ) :
    tripleProd a b c =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, Matrix.leviCivita3 i j k * a i * b j * c k := by
  rw [tripleProd_eq_det, Matrix.det_fin_three_eq_leviCivita3]
  rfl

/-- Explicit 6-term expansion of a sum over `Equiv.Perm (Fin 3)`. -/
private lemma sum_perm_fin_three (f : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j k : Fin 3) :
    (∑ π : Equiv.Perm (Fin 3),
        f (![i, j, k] (π 0)) (![i, j, k] (π 1)) (![i, j, k] (π 2))) =
      f i j k + f i k j + f j i k + f j k i + f k i j + f k j i := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2} := by
    decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Equiv.Perm.one_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.isValue,
    ↓reduceIte, Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The third-order Norris tensor $\phi^{ijk} = \mathrm{sym}_{(i,j,k)}(\varepsilon^{irs} A_r{}^j
(A^2)_s{}^k)$ associated with a $3 \times 3$ real matrix `A`. -/
noncomputable def norrisTensor (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) : ℝ :=
  (1 / 6 : ℝ) * ∑ π : Equiv.Perm (Fin 3),
    ∑ r : Fin 3, ∑ s : Fin 3,
      Matrix.leviCivita3 (![i, j, k] (π 0)) r s *
        A r (![i, j, k] (π 1)) * (A ^ 2) s (![i, j, k] (π 2))

theorem norrisTensor_def (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :
    norrisTensor A i j k =
      (1 / 6 : ℝ) * ∑ π : Equiv.Perm (Fin 3),
        ∑ r : Fin 3, ∑ s : Fin 3,
          Matrix.leviCivita3 (![i, j, k] (π 0)) r s *
            A r (![i, j, k] (π 1)) * (A ^ 2) s (![i, j, k] (π 2)) := rfl

/-- Adding a scalar multiple of the identity leaves $[m, A m, A^2 m]$ unchanged. -/
theorem tripleProd_add_smul_one (A : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (m : Fin 3 → ℝ) :
    tripleProd m ((A + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ m)
        (((A + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2) *ᵥ m) =
      tripleProd m (A *ᵥ m) ((A ^ 2) *ᵥ m) := by
  have h1 : (A + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ m = A *ᵥ m + c • m := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsq : (A + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 =
      A ^ 2 + (2 * c) • A + (c ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← sq, ← sq,
      two_mul, add_smul]
    abel
  have h2 : ((A + c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2) *ᵥ m =
      (A ^ 2) *ᵥ m + (2 * c) • (A *ᵥ m) + (c ^ 2) • m := by
    rw [hsq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  rw [h1, h2, tripleProd_def, tripleProd_def]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self, smul_eq_mul,
    mul_zero, zero_add]

/-- The triple product $[m, \Gamma m, \Gamma^2 m]$ is invariant under replacing $\Gamma$ by the
reduced Christoffel tensor $\mathbf{Y} = \Gamma - \gamma \mathbf{I}$. -/
theorem tripleProd_shift_invariant (Γ : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) :
    tripleProd m (Γ *ᵥ m) ((Γ ^ 2) *ᵥ m) =
      tripleProd m (reducedChristoffel Γ *ᵥ m) ((reducedChristoffel Γ ^ 2) *ᵥ m) := by
  conv_lhs => rw [christoffel_eq_reduced_add_traceParam Γ]
  exact tripleProd_add_smul_one (reducedChristoffel Γ) (traceParam Γ) m

/-- Cubic contraction representation of the triple product via the Norris tensor:
$[m, A m, A^2 m] = \sum_{i,j,k} \phi^{ijk} m_i m_j m_k$. -/
theorem tripleProd_eq_norrisTensor (A : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) :
    tripleProd m (A *ᵥ m) ((A ^ 2) *ᵥ m) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, norrisTensor A i j k * m i * m j * m k := by
  let R : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c ↦
    ∑ r : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 a r s * A r b * (A ^ 2) s c
  have hraw : tripleProd m (A *ᵥ m) ((A ^ 2) *ᵥ m) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i j k * m i * m j * m k := by
    rw [tripleProd_eq_sum_leviCivita3]
    simp only [R, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_rhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hperm : ∀ i j k : Fin 3,
      norrisTensor A i j k =
        (1 / 6 : ℝ) * (R i j k + R i k j + R j i k + R j k i + R k i j + R k j i) := by
    intro i j k
    rw [norrisTensor_def]
    congr 1
    exact sum_perm_fin_three R i j k
  simp_rw [hperm]
  have h1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i k j * m i * m j * m k) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i j k * m i * m j * m k := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R j i k * m i * m j * m k) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i j k * m i * m j * m k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have h3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R j k i * m i * m j * m k) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i j k * m i * m j * m k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have h4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R k i j * m i * m j * m k) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i j k * m i * m j * m k := by
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have h5 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R k j i * m i * m j * m k) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, R i j k * m i * m j * m k := by
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hdist : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        (1 / 6 : ℝ) * (R i j k + R i k j + R j i k + R j k i + R k i j + R k j i) *
          m i * m j * m k) =
      (1 / 6 : ℝ) *
        ((∑ i, ∑ j, ∑ k, R i j k * m i * m j * m k) +
          (∑ i, ∑ j, ∑ k, R i k j * m i * m j * m k) +
          (∑ i, ∑ j, ∑ k, R j i k * m i * m j * m k) +
          (∑ i, ∑ j, ∑ k, R j k i * m i * m j * m k) +
          (∑ i, ∑ j, ∑ k, R k i j * m i * m j * m k) +
          (∑ i, ∑ j, ∑ k, R k j i * m i * m j * m k)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hraw, hdist, h1, h2, h3, h4, h5]
  ring

/-- The Norris tensor is fully symmetric under all permutations of its three indices. -/
theorem norrisTensor_symm (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3)
    (σ : Equiv.Perm (Fin 3)) :
    norrisTensor A (![i, j, k] (σ 0)) (![i, j, k] (σ 1)) (![i, j, k] (σ 2)) =
      norrisTensor A i j k := by
  rw [norrisTensor_def, norrisTensor_def]
  congr 1
  have hcomp : ∀ t : Fin 3,
      ![![i, j, k] (σ 0), ![i, j, k] (σ 1), ![i, j, k] (σ 2)] t = ![i, j, k] (σ t) := by
    intro t
    fin_cases t <;> rfl
  simp_rw [hcomp]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π ↦ by
    simp [Equiv.Perm.mul_apply]

/-- Swapping the first two indices leaves the Norris tensor unchanged. -/
theorem norrisTensor_swap_left (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :
    norrisTensor A j i k = norrisTensor A i j k := by
  simpa [Equiv.swap_apply_def] using norrisTensor_symm A i j k (Equiv.swap 0 1)

/-- Swapping the last two indices leaves the Norris tensor unchanged. -/
theorem norrisTensor_swap_right (A : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :
    norrisTensor A i k j = norrisTensor A i j k := by
  simpa [Equiv.swap_apply_def] using norrisTensor_symm A i j k (Equiv.swap 1 2)

/-- Cubic polarization: two fully symmetric third-order tensors on $\mathbb{R}^3$ with identical
associated homogeneous cubic forms are equal. -/
private lemma symm_tensor3_ext_of_cubic_eq {φ ψ : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hφ1 : ∀ i j k, φ j i k = φ i j k) (hφ2 : ∀ i j k, φ i k j = φ i j k)
    (hψ1 : ∀ i j k, ψ j i k = ψ i j k) (hψ2 : ∀ i j k, ψ i k j = ψ i j k)
    (hcubic : ∀ m : Fin 3 → ℝ,
      (∑ i, ∑ j, ∑ k, φ i j k * m i * m j * m k) =
        ∑ i, ∑ j, ∑ k, ψ i j k * m i * m j * m k) :
    φ = ψ := by
  let δ : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k ↦ φ i j k - ψ i j k
  have hδ1 : ∀ i j k, δ j i k = δ i j k := fun i j k ↦ by simp [δ, hφ1, hψ1]
  have hδ2 : ∀ i j k, δ i k j = δ i j k := fun i j k ↦ by simp [δ, hφ2, hψ2]
  have hF : ∀ m : Fin 3 → ℝ, ∑ i, ∑ j, ∑ k, δ i j k * m i * m j * m k = 0 := by
    intro m
    have hsub : (∑ i, ∑ j, ∑ k, δ i j k * m i * m j * m k) =
        (∑ i, ∑ j, ∑ k, φ i j k * m i * m j * m k) -
          ∑ i, ∑ j, ∑ k, ψ i j k * m i * m j * m k := by
      simp only [δ, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hcubic m, sub_self]
  have hpol : ∀ u v w : Fin 3 → ℝ, ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k = 0 := by
    intro u v w
    let F : (Fin 3 → ℝ) → ℝ := fun m ↦ ∑ i, ∑ j, ∑ k, δ i j k * m i * m j * m k
    have hcomb : F (u + v + w) - F (u + v) - F (u + w) - F (v + w) + F u + F v + F w = 0 := by
      simp [F, hF]
    have hident : F (u + v + w) - F (u + v) - F (u + w) - F (v + w) + F u + F v + F w =
        ∑ i, ∑ j, ∑ k, δ i j k *
          (u i * v j * w k + u i * w j * v k + v i * u j * w k +
            v i * w j * u k + w i * u j * v k + w i * v j * u k) := by
      simp only [F, Pi.add_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun k _ ↦ by ring
    have h6 : (∑ i, ∑ j, ∑ k, δ i j k *
          (u i * v j * w k + u i * w j * v k + v i * u j * w k +
            v i * w j * u k + w i * u j * v k + w i * v j * u k)) =
        6 * ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k := by
      have ha : (∑ i, ∑ j, ∑ k, δ i j k * u i * w j * v k) =
          ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [hδ2]; ring
      have hb : (∑ i, ∑ j, ∑ k, δ i j k * v i * u j * w k) =
          ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by rw [hδ1]; ring
      have hc : (∑ i, ∑ j, ∑ k, δ i j k * v i * w j * u k) =
          ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k := by
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [← hδ2 i j k, ← hδ1 i k j]; ring
      have hd : (∑ i, ∑ j, ∑ k, δ i j k * w i * u j * v k) =
          ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [← hδ1 i j k, ← hδ2 j i k]; ring
      have he : (∑ i, ∑ j, ∑ k, δ i j k * w i * v j * u k) =
          ∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k := by
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [← hδ1 i j k, ← hδ2 j i k, ← hδ1 j k i]; ring
      have hsplit : (∑ i, ∑ j, ∑ k, δ i j k *
            (u i * v j * w k + u i * w j * v k + v i * u j * w k +
              v i * w j * u k + w i * u j * v k + w i * v j * u k)) =
          (∑ i, ∑ j, ∑ k, δ i j k * u i * v j * w k) +
            (∑ i, ∑ j, ∑ k, δ i j k * u i * w j * v k) +
            (∑ i, ∑ j, ∑ k, δ i j k * v i * u j * w k) +
            (∑ i, ∑ j, ∑ k, δ i j k * v i * w j * u k) +
            (∑ i, ∑ j, ∑ k, δ i j k * w i * u j * v k) +
            (∑ i, ∑ j, ∑ k, δ i j k * w i * v j * u k) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit, ha, hb, hc, hd, he]
      ring
    linarith
  funext a b c
  let ea : Fin 3 → ℝ := Pi.single a (1 : ℝ)
  let eb : Fin 3 → ℝ := Pi.single b (1 : ℝ)
  let ec : Fin 3 → ℝ := Pi.single c (1 : ℝ)
  have hsingle := hpol ea eb ec
  have heval : (∑ i, ∑ j, ∑ k, δ i j k * ea i * eb j * ec k) = δ a b c := by
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single c]
        · simp [ea, eb, ec]
        · intro k _ hk; simp [ec, Pi.single_eq_of_ne hk]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro j _ hj; simp [eb, Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro i _ hi; simp [ea, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [heval] at hsingle
  exact sub_eq_zero.mp hsingle

/-- The Norris tensor is invariant under passing from the Christoffel tensor to the reduced
Christoffel tensor. -/
theorem norrisTensor_reducedChristoffel (Γ : Matrix (Fin 3) (Fin 3) ℝ) :
    norrisTensor (reducedChristoffel Γ) = norrisTensor Γ := by
  refine symm_tensor3_ext_of_cubic_eq
    (norrisTensor_swap_left _) (norrisTensor_swap_right _)
    (norrisTensor_swap_left _) (norrisTensor_swap_right _) fun m ↦ ?_
  rw [← tripleProd_eq_norrisTensor, ← tripleProd_eq_norrisTensor, ← tripleProd_shift_invariant]

/-- Vanishing of the Norris tensor is equivalent to vanishing of $[m, A m, A^2 m]$ for all
vectors $m \in \mathbb{R}^3$. -/
theorem norrisTensor_eq_zero_iff_tripleProd_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    norrisTensor A = 0 ↔ ∀ m : Fin 3 → ℝ, tripleProd m (A *ᵥ m) ((A ^ 2) *ᵥ m) = 0 := by
  constructor
  · intro h m
    rw [tripleProd_eq_norrisTensor, h]
    simp
  · intro h
    refine symm_tensor3_ext_of_cubic_eq
      (norrisTensor_swap_left _) (norrisTensor_swap_right _)
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) fun m ↦ ?_
    rw [← tripleProd_eq_norrisTensor, h m]
    simp

/-- Contracting the antisymmetric Levi-Civita symbol against any symmetric matrix yields zero. -/
private lemma sum_leviCivita3_mul_symm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) (i : Fin 3) :
    ∑ r : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 i r s * M r s = 0 := by
  have hneg : (∑ r : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 i r s * M r s) =
      -(∑ r : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 i r s * M r s) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsr : M s r = M r s := congrFun (congrFun hM.eq r) s
    have hlc : Matrix.leviCivita3 i s r = -Matrix.leviCivita3 i r s := by
      fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [Matrix.leviCivita3_def]
    rw [hlc, hsr]
    ring
  linarith

/-- For any symmetric $3 \times 3$ matrix `A`, the Norris tensor is traceless:
$\sum_{j} \phi^{ijj} = 0$. -/
theorem norrisTensor_traceless {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) (i : Fin 3) :
    ∑ j : Fin 3, norrisTensor A i j j = 0 := by
  let R : Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c ↦
    ∑ r : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 a r s * A r b * (A ^ 2) s c
  have hA2 : (A ^ 2).IsSymm := by
    rw [Matrix.IsSymm, sq, Matrix.transpose_mul, hA.eq]
  have hA3 : (A ^ 3).IsSymm := by
    rw [Matrix.IsSymm, pow_succ, Matrix.transpose_mul, hA.eq, hA2.eq, sq, Matrix.mul_assoc]
  have hR1 : ∑ j : Fin 3, R i j j = 0 := by
    have h1 : (∑ j : Fin 3, R i j j) =
        ∑ r : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 i r s * (A ^ 3) r s := by
      simp only [R]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_rhs => rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjs : (A ^ 2) j s = (A ^ 2) s j := congrFun (congrFun hA2.eq s) j
      rw [hjs]
      ring
    rw [h1]
    exact sum_leviCivita3_mul_symm hA3 i
  have hR2 : ∑ j : Fin 3, R j i j = 0 := by
    have h2 : (∑ j : Fin 3, R j i j) =
        ∑ r : Fin 3, A r i *
          (∑ j : Fin 3, ∑ s : Fin 3, Matrix.leviCivita3 r s j * (A ^ 2) s j) := by
      simp only [R, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun s _ ↦ ?_
      have hcyc : Matrix.leviCivita3 j r s = Matrix.leviCivita3 r s j :=
        (Matrix.leviCivita3_cyclic j r s).symm
      rw [hcyc]
      ring
    rw [h2]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Finset.sum_comm, sum_leviCivita3_mul_symm hA2 r, mul_zero]
  have hR3 : ∑ j : Fin 3, R j j i = 0 := by
    have h3 : (∑ j : Fin 3, R j j i) =
        ∑ s : Fin 3, (A ^ 2) s i *
          (∑ j : Fin 3, ∑ r : Fin 3, Matrix.leviCivita3 s j r * A r j) := by
      simp only [R, Finset.mul_sum]
      conv_lhs =>
        arg 2; ext j
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun r _ ↦ ?_
      have hcyc : Matrix.leviCivita3 j r s = Matrix.leviCivita3 s j r := by
        rw [Matrix.leviCivita3_cyclic, Matrix.leviCivita3_cyclic]
      rw [hcyc]
      ring
    rw [h3]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hsym : ∑ j : Fin 3, ∑ r : Fin 3, Matrix.leviCivita3 s j r * A r j = 0 := by
      have : ∀ j r : Fin 3, Matrix.leviCivita3 s j r * A r j =
          Matrix.leviCivita3 s j r * A j r := fun j r ↦ by
        have hrj : A r j = A j r := congrFun (congrFun hA.eq j) r
        rw [hrj]
      simp_rw [this]
      exact sum_leviCivita3_mul_symm hA s
    rw [hsym, mul_zero]
  have hexp : ∀ j : Fin 3,
      norrisTensor A i j j = (1 / 6 : ℝ) * (2 * R i j j + 2 * R j i j + 2 * R j j i) := by
    intro j
    rw [norrisTensor_def, sum_perm_fin_three R i j j]
    ring
  simp_rw [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hR1, hR2, hR3]
  ring

/-- Triple product formula for a diagonal matrix:
$[m, D m, D^2 m] = m_0 m_1 m_2 (d_0 - d_1)(d_1 - d_2)(d_2 - d_0)$. -/
theorem tripleProd_diagonal (d m : Fin 3 → ℝ) :
    tripleProd m (Matrix.diagonal d *ᵥ m) ((Matrix.diagonal d ^ 2) *ᵥ m) =
      m 0 * m 1 * m 2 * (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) := by
  rw [tripleProd_eq_det, Matrix.det_fin_three]
  simp only [Matrix.of_apply, sq, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The off-diagonal component $\phi_{012}$ of the Norris tensor of a diagonal matrix equals
$\frac{1}{6}(d_0 - d_1)(d_1 - d_2)(d_2 - d_0)$. -/
theorem norrisTensor_diagonal_012 (d : Fin 3 → ℝ) :
    norrisTensor (Matrix.diagonal d) 0 1 2 =
      (1 / 6 : ℝ) * (d 0 - d 1) * (d 1 - d 2) * (d 2 - d 0) := by
  rw [norrisTensor_def]
  rw [sum_perm_fin_three (fun a b c ↦
    ∑ r : Fin 3, ∑ s : Fin 3,
      Matrix.leviCivita3 a r s * Matrix.diagonal d r b * (Matrix.diagonal d ^ 2) s c) 0 1 2]
  simp only [sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Fin.sum_univ_three,
    Matrix.leviCivita3_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add]
  ring

/-! ### 2. Minimal Polynomial Characterizations -/

/-- Orthogonal conjugation as an $\mathbb{R}$-algebra automorphism of $3 \times 3$ matrices. -/
private def orthConjAlgEquiv {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ ≃ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun B := Q * B * Qᵀ
  invFun B := Qᵀ * B * Q
  left_inv B := by
    have h1 : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
    calc
      Qᵀ * (Q * B * Qᵀ) * Q = (Qᵀ * Q) * B * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  right_inv B := by
    have h1 : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
    calc
      Q * (Qᵀ * B * Q) * Qᵀ = (Q * Qᵀ) * B * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
      _ = B := by rw [h1, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    have h1 : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
    calc
      Q * (A * B) * Qᵀ = Q * A * 1 * B * Qᵀ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * A * (Qᵀ * Q) * B * Qᵀ := by rw [h1]
      _ = Q * A * Qᵀ * (Q * B * Qᵀ) := by simp only [Matrix.mul_assoc]
  map_add' A B := by
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    have h1 : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

/-- Polynomial evaluation on a diagonal matrix evaluates entrywise on the diagonal. -/
private lemma aeval_diagonal_fin_three (d : Fin 3 → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Polynomial.eval_add]
    · simp [hij]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Polynomial.eval_monomial]
    rw [Matrix.diagonal_pow, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [smul_eq_mul]
    · simp [hij]

/-- A polynomial annihilates a diagonal matrix iff it vanishes at every diagonal entry. -/
private lemma aeval_diagonal_eq_zero_iff (d : Fin 3 → ℝ) (p : ℝ[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = 0 ↔ ∀ i : Fin 3, p.eval (d i) = 0 := by
  rw [aeval_diagonal_fin_three]
  constructor
  · intro h i
    simpa using congrFun (congrFun h i) i
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij; simp [h i]
    · simp [hij]

/-- Orthogonal conjugation preserves the minimal polynomial. -/
private lemma minpoly_conj_orthogonal {A Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    minpoly ℝ (Q * A * Qᵀ) = minpoly ℝ A :=
  minpoly.algEquiv_eq (orthConjAlgEquiv hQ) A

/-- A nonzero polynomial with $2$ distinct roots has degree at least $2$. -/
private lemma two_le_natDegree_of_two_roots {p : ℝ[X]} (hp : p ≠ 0) {a b : ℝ} (hab : a ≠ b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) : 2 ≤ p.natDegree := by
  have hdvd1 : X - C a ∣ p := Polynomial.dvd_iff_isRoot.mpr ha
  obtain ⟨q, hq⟩ := hdvd1
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hp (by simp [hq])
  have hqb : q.eval b = 0 := by
    have := congrArg (Polynomial.eval b) hq
    simp only [hb, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hab.symm)
  have hdvd2 : X - C b ∣ q := Polynomial.dvd_iff_isRoot.mpr hqb
  obtain ⟨r, hr⟩ := hdvd2
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hq0 (by simp [hr])
  have hfac : p = (X - C a) * (X - C b) * r := by rw [hq, hr, mul_assoc]
  have hmon : ((X - C a) * (X - C b)).Monic := (Polynomial.monic_X_sub_C a).mul
    (Polynomial.monic_X_sub_C b)
  have hdeg := hmon.natDegree_mul' hr0
  have hdeg2 : ((X - C a) * (X - C b)).natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C a).natDegree_mul' (Polynomial.X_sub_C_ne_zero b),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  rw [hfac, hdeg, hdeg2]
  omega

/-- A nonzero polynomial with three pairwise distinct roots has degree at least $3$. -/
private lemma three_le_natDegree_of_three_roots {p : ℝ[X]} (hp : p ≠ 0) {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : p.eval a = 0) (hb : p.eval b = 0) (hc : p.eval c = 0) : 3 ≤ p.natDegree := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hp (by simp [hq])
  have hqb : q.eval b = 0 := by
    have := congrArg (Polynomial.eval b) hq
    simp only [hb, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hab.symm)
  have hqc : q.eval c = 0 := by
    have := congrArg (Polynomial.eval c) hq
    simp only [hc, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (sub_ne_zero.mpr hac.symm)
  have hqdeg : 2 ≤ q.natDegree := two_le_natDegree_of_two_roots hq0 hbc hqb hqc
  rw [hq, (Polynomial.monic_X_sub_C a).natDegree_mul' hq0, Polynomial.natDegree_X_sub_C]
  omega

/-- For a symmetric $3 \times 3$ real matrix with three pairwise distinct eigenvalues, the minimal
polynomial coincides with the characteristic polynomial. -/
theorem minpoly_eq_charpoly_of_distinct_eigenvalues {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm)
    (hdist : ∀ i j : Fin 3, i ≠ j →
      (isHermitian_of_isSymm hY).eigenvalues i ≠ (isHermitian_of_isSymm hY).eigenvalues j) :
    minpoly ℝ Y = Y.charpoly := by
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diagonal_of_isSymm hY
  let e := (isHermitian_of_isSymm hY).eigenvalues
  symm
  refine minpoly.unique' ℝ Y (Matrix.charpoly_monic Y) (Matrix.aeval_self_charpoly Y) ?_
  intro q hlt
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · refine Or.inr fun hq ↦ ?_
    have hqD : Polynomial.aeval (Matrix.diagonal e) q = 0 := by
      have h1 : Polynomial.aeval (orthConjAlgEquiv hQ (Matrix.diagonal e)) q = 0 := by
        change Polynomial.aeval (Q * Matrix.diagonal e * Qᵀ) q = 0
        rw [← hdiag]
        exact hq
      rw [Polynomial.aeval_algHom_apply] at h1
      exact (orthConjAlgEquiv hQ).injective (by simpa using h1)
    have hroots := (aeval_diagonal_eq_zero_iff e q).mp hqD
    have h3 : 3 ≤ q.natDegree := three_le_natDegree_of_three_roots hq0
      (hdist 0 1 (by decide)) (hdist 0 2 (by decide)) (hdist 1 2 (by decide))
      (hroots 0) (hroots 1) (hroots 2)
    have hdegY : Y.charpoly.natDegree = 3 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hlt' : q.natDegree < Y.charpoly.natDegree :=
      (Polynomial.natDegree_lt_natDegree_iff hq0).mpr hlt
    omega

/-- For a symmetric $3 \times 3$ real matrix with three pairwise distinct eigenvalues, the minimal
polynomial has degree $3$. -/
theorem natDegree_minpoly_of_distinct_eigenvalues {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm)
    (hdist : ∀ i j : Fin 3, i ≠ j →
      (isHermitian_of_isSymm hY).eigenvalues i ≠ (isHermitian_of_isSymm hY).eigenvalues j) :
    (minpoly ℝ Y).natDegree = 3 := by
  rw [minpoly_eq_charpoly_of_distinct_eigenvalues hY hdist, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- For a symmetric $3 \times 3$ matrix with characteristic polynomial
$(X - \sigma)^2 (X + 2\sigma)$ and $\sigma \ne 0$, the minimal polynomial is
$(X - \sigma)(X + 2\sigma)$. -/
theorem minpoly_eq_quadratic_of_acousticAxis_ne_zero {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) {σ : ℝ} (hchar : Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ)))
    (hσ : σ ≠ 0) :
    minpoly ℝ Y = (X - C σ) * (X + C (2 * σ)) := by
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diag_acousticAxis hY hchar
  rw [hdiag, minpoly_conj_orthogonal hQ]
  let p : ℝ[X] := (X - C σ) * (X + C (2 * σ))
  have hmon : p.Monic := (Polynomial.monic_X_sub_C σ).mul (Polynomial.monic_X_add_C (2 * σ))
  have hp0 : Polynomial.aeval (Matrix.diagonal ![σ, σ, -2 * σ]) p = 0 := by
    rw [aeval_diagonal_eq_zero_iff]
    intro i
    fin_cases i <;> simp [p]
  have hdegp : p.natDegree = 2 := by
    rw [(Polynomial.monic_X_sub_C σ).natDegree_mul' (Polynomial.monic_X_add_C (2 * σ)).ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]
  symm
  refine minpoly.unique' ℝ _ hmon hp0 fun q hlt ↦ ?_
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  · refine Or.inr fun hq ↦ ?_
    have hroots := (aeval_diagonal_eq_zero_iff ![σ, σ, -2 * σ] q).mp hq
    have hne : σ ≠ -2 * σ := fun h ↦ hσ (by linarith)
    have h2 : 2 ≤ q.natDegree := two_le_natDegree_of_two_roots hq0 hne (hroots 0) (hroots 2)
    have hlt' : q.natDegree < p.natDegree :=
      (Polynomial.natDegree_lt_natDegree_iff hq0).mpr hlt
    omega

/-- For a symmetric $3 \times 3$ matrix with characteristic polynomial
$(X - \sigma)^2 (X + 2\sigma)$ and $\sigma \ne 0$, the minimal polynomial has degree $2$. -/
theorem natDegree_minpoly_of_acousticAxis_ne_zero {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) {σ : ℝ} (hchar : Y.charpoly = (X - C σ) ^ 2 * (X + C (2 * σ)))
    (hσ : σ ≠ 0) :
    (minpoly ℝ Y).natDegree = 2 := by
  rw [minpoly_eq_quadratic_of_acousticAxis_ne_zero hY hchar hσ,
    (Polynomial.monic_X_sub_C σ).natDegree_mul' (Polynomial.monic_X_add_C (2 * σ)).ne_zero,
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]

/-- The minimal polynomial of the zero $3 \times 3$ matrix is $X$. -/
theorem minpoly_zero : minpoly ℝ (0 : Matrix (Fin 3) (Fin 3) ℝ) = X := by
  have h0 : (0 : Matrix (Fin 3) (Fin 3) ℝ) = algebraMap ℝ (Matrix (Fin 3) (Fin 3) ℝ) 0 := by simp
  rw [h0, minpoly.eq_X_sub_C_of_algebraMap_inj 0 (algebraMap ℝ _).injective]
  simp

/-- The minimal polynomial of the zero $3 \times 3$ matrix has degree $1$. -/
theorem natDegree_minpoly_zero : (minpoly ℝ (0 : Matrix (Fin 3) (Fin 3) ℝ)).natDegree = 1 := by
  rw [minpoly_zero, Polynomial.natDegree_X]

/-- A real symmetric $3 \times 3$ matrix represents an acoustic axis if and only if its minimal
polynomial has degree at most $2$. -/
theorem isAcousticAxis_iff_natDegree_minpoly_le_two {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) :
    IsAcousticAxis Y ↔ (minpoly ℝ Y).natDegree ≤ 2 := by
  constructor
  · rintro ⟨a, b, hchar⟩
    obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diagonal_of_isSymm hY
    let e := (isHermitian_of_isSymm hY).eigenvalues
    have hchar_e : Y.charpoly = (X - C (e 0)) * (X - C (e 1)) * (X - C (e 2)) :=
      charpoly_eq_prod_eigenvalues_fin_three hY
    let p : ℝ[X] := (X - C a) * (X - C b)
    have hmon : p.Monic := (Polynomial.monic_X_sub_C a).mul (Polynomial.monic_X_sub_C b)
    have hpD : Polynomial.aeval (Matrix.diagonal e) p = 0 := by
      rw [aeval_diagonal_eq_zero_iff]
      intro i
      have hroot : Y.charpoly.eval (e i) = 0 := by
        rw [hchar_e]
        fin_cases i <;> simp [Polynomial.eval_mul, Polynomial.eval_sub]
      rw [hchar] at hroot
      simp only [p, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff] at hroot ⊢
      exact hroot
    have hdegp : p.natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C a).natDegree_mul' (Polynomial.X_sub_C_ne_zero b),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    rw [hdiag, minpoly_conj_orthogonal hQ]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℝ _ hmon hpD)).trans hdegp.le
  · intro hle
    by_contra hnot
    have hdist : ∀ i j : Fin 3, i ≠ j →
        (isHermitian_of_isSymm hY).eigenvalues i ≠ (isHermitian_of_isSymm hY).eigenvalues j := by
      rw [isAcousticAxis_iff_exists_eq_eigenvalues hY] at hnot
      push Not at hnot
      exact hnot
    have hdeg3 := natDegree_minpoly_of_distinct_eigenvalues hY hdist
    omega

/-- Minimal polynomial characterization of acoustic axes: a symmetric traceless $3 \times 3$ matrix
represents an acoustic axis if and only if $\mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I}
= 0$ for some scalar $\sigma \in \mathbb{R}$. -/
theorem isAcousticAxis_iff_minpoly_eq {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) :
    IsAcousticAxis Y ↔
      ∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  constructor
  · intro hax
    obtain ⟨σ, hchar⟩ := (isAcousticAxis_traceless_iff htr).mp hax
    obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diag_acousticAxis hY hchar
    refine ⟨σ, ?_⟩
    let D := Matrix.diagonal ![σ, σ, -2 * σ]
    have hD : D ^ 2 + σ • D - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [D, sq, Matrix.diagonal_mul_diagonal] <;> ring
    have h1 : orthConjAlgEquiv hQ (D ^ 2 + σ • D - (2 * σ ^ 2) • 1) = 0 := by
      rw [hD, map_zero]
    rw [map_sub, map_add, map_pow, map_smul, map_smul, map_one] at h1
    have hfD : orthConjAlgEquiv hQ D = Y := hdiag.symm
    rw [hfD] at h1
    exact h1
  · rintro ⟨σ, hmin⟩
    rw [isAcousticAxis_iff_natDegree_minpoly_le_two hY]
    let p : ℝ[X] := (X - C σ) * (X + C (2 * σ))
    have hmon : p.Monic := (Polynomial.monic_X_sub_C σ).mul (Polynomial.monic_X_add_C (2 * σ))
    have hp : Polynomial.aeval Y p = 0 := by
      have hexp : p = X ^ 2 + C σ * X - C (2 * σ ^ 2) := by
        simp only [p, map_mul, map_pow, map_ofNat]
        ring
      rw [hexp, map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C, aeval_C,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact hmin
    have hdegp : p.natDegree = 2 := by
      rw [(Polynomial.monic_X_sub_C σ).natDegree_mul' (Polynomial.monic_X_add_C (2 * σ)).ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℝ Y hmon hp)).trans hdegp.le

/-- Any solution $\sigma$ of $\mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I} = 0$ for a
traceless $3 \times 3$ matrix satisfies $\sigma^2 = \frac{1}{6}\,\mathrm{tr}(\mathbf{Y}^2)$. -/
theorem sq_eq_sixth_trace_sq_of_minpoly_eq {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0)
    {σ : ℝ} (hmin : Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) :
    σ ^ 2 = (1 / 6 : ℝ) * (Y ^ 2).trace := by
  have htr0 := congrArg Matrix.trace hmin
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr, mul_zero,
    add_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.trace_zero] at htr0
  linarith

/-- For a nonzero symmetric traceless $3 \times 3$ matrix satisfying $\mathbf{Y}^2 + \sigma
\mathbf{Y} - 2\sigma^2 \mathbf{I} = 0$, the scalar $\sigma$ equals `speedParam Y`. -/
theorem eq_speedParam_of_minpoly_eq {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm)
    (htr : Y.trace = 0) (hY0 : Y ≠ 0) {σ : ℝ}
    (hmin : Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) :
    σ = speedParam Y := by
  have hmul : Y * (Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    rw [hmin, Matrix.mul_zero]
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    ← sq, ← pow_succ'] at hmul
  have htr3 := congrArg Matrix.trace hmul
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr, mul_zero,
    sub_zero, Matrix.trace_zero, trace_cube_eq_three_mul_det htr] at htr3
  have htr2_ne : (Y ^ 2).trace ≠ 0 := mt (trace_sq_eq_zero_iff hY).mp hY0
  rw [speedParam_def, eq_div_iff htr2_ne]
  linarith

/-! ### 3. Minimal Polynomial vs Adjoint Condition -/

/-- Multiplication chain from the adjoint equation $\mathrm{adj}\,\mathbf{Y} + \sigma \mathbf{Y}
+ \sigma^2 \mathbf{I} = 0$ for a traceless $3 \times 3$ matrix: multiplying by $\mathbf{Y}$ yields
$\sigma \mathbf{Y}^2 + \sigma^2 \mathbf{Y} + (\det \mathbf{Y}) \mathbf{I} = 0$,
$\det \mathbf{Y} = -2\sigma^3$, and $\sigma (\mathbf{Y}^2 + \sigma \mathbf{Y} -
2\sigma^2 \mathbf{I}) = 0$. -/
theorem adjoint_eq_mul_self_steps {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) {σ : ℝ}
    (hadj : Y.adjugate + σ • Y + (σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) :
    Y * Y.adjugate + σ • Y ^ 2 + (σ ^ 2) • Y = 0 ∧
      σ • Y ^ 2 + (σ ^ 2) • Y + Y.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ∧
      Y.det = -2 * σ ^ 3 ∧
      σ • (Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  have h1 : Y * Y.adjugate + σ • Y ^ 2 + (σ ^ 2) • Y = 0 := by
    have hmul : Y * (Y.adjugate + σ • Y + (σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
      rw [hadj, Matrix.mul_zero]
    simpa [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, sq] using hmul
  have h2 : σ • Y ^ 2 + (σ ^ 2) • Y + Y.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
    have h1' := h1
    rw [Matrix.mul_adjugate] at h1'
    calc
      σ • Y ^ 2 + (σ ^ 2) • Y + Y.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          = Y.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) + σ • Y ^ 2 + (σ ^ 2) • Y := by abel
      _ = 0 := h1'
  have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by
    have ht := congrArg Matrix.trace hadj
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_adjugate_traceless htr, htr,
      mul_zero, add_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.trace_zero] at ht
    linarith
  have hdet : Y.det = -2 * σ ^ 3 := by
    have ht := congrArg Matrix.trace h2
    simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htr2, htr, mul_zero, add_zero,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Matrix.trace_zero] at ht
    linarith
  have h5 : σ • (Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    ext i j
    have hij := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul, hdet] at hij ⊢
    linear_combination hij
  exact ⟨h1, h2, hdet, h5⟩

/-- For any traceless $3 \times 3$ real matrix and any scalar $\sigma$, the minimal polynomial
equation is equivalent to the adjoint equation. -/
theorem minpoly_eq_iff_adjoint_eq {Y : Matrix (Fin 3) (Fin 3) ℝ} (htr : Y.trace = 0) (σ : ℝ) :
    Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ↔
      Y.adjugate + σ • Y + (σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  constructor
  · intro hmin
    have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by
      linarith [sq_eq_sixth_trace_sq_of_minpoly_eq htr hmin]
    rw [adjugate_traceless_eq htr, htr2]
    ext i j
    have hij := congrFun (congrFun hmin i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij ⊢
    linarith
  · intro hadj
    have htr2 : (Y ^ 2).trace = 6 * σ ^ 2 := by
      have ht := congrArg Matrix.trace hadj
      simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_adjugate_traceless htr,
        htr, mul_zero, add_zero, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
        Matrix.trace_zero] at ht
      linarith
    rw [adjugate_traceless_eq htr, htr2] at hadj
    ext i j
    have hij := congrFun (congrFun hadj i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at hij ⊢
    linarith

/-! ### 4. Component-wise Representation -/

/-- Entrywise expansion of the minimal polynomial equation into its three diagonal and three
off-diagonal scalar equations for a symmetric $3 \times 3$ matrix. -/
theorem minpoly_eq_iff_components {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : Y.IsSymm) (σ : ℝ) :
    Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ↔
      (Y 0 0 ^ 2 + Y 0 1 ^ 2 + Y 0 2 ^ 2 + σ * Y 0 0 - 2 * σ ^ 2 = 0 ∧
        Y 1 1 ^ 2 + Y 0 1 ^ 2 + Y 1 2 ^ 2 + σ * Y 1 1 - 2 * σ ^ 2 = 0 ∧
        Y 2 2 ^ 2 + Y 0 2 ^ 2 + Y 1 2 ^ 2 + σ * Y 2 2 - 2 * σ ^ 2 = 0) ∧
      (Y 0 0 * Y 0 1 + Y 0 1 * Y 1 1 + Y 0 2 * Y 1 2 + σ * Y 0 1 = 0 ∧
        Y 0 0 * Y 0 2 + Y 0 1 * Y 1 2 + Y 0 2 * Y 2 2 + σ * Y 0 2 = 0 ∧
        Y 0 1 * Y 0 2 + Y 1 1 * Y 1 2 + Y 1 2 * Y 2 2 + σ * Y 1 2 = 0) := by
  have h10 : Y 1 0 = Y 0 1 := congrFun (congrFun hY.eq 0) 1
  have h20 : Y 2 0 = Y 0 2 := congrFun (congrFun hY.eq 0) 2
  have h21 : Y 2 1 = Y 1 2 := congrFun (congrFun hY.eq 1) 2
  constructor
  · intro h
    have he : ∀ i j : Fin 3,
        (Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j = 0 :=
      fun i j ↦ congrFun (congrFun h i) j
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simpa [sq, Matrix.mul_apply, Fin.sum_univ_three, h10, h20] using he 0 0
    · have := he 1 1
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sq,
        Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul, ↓reduceIte, mul_one, h10, h21] at this
      linarith
    · have := he 2 2
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sq,
        Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul, ↓reduceIte, mul_one, h20, h21] at this
      linarith
    · have := he 0 1
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sq,
        Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero,
        sub_zero, h21] at this
      linarith
    · have := he 0 2
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sq,
        Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero,
        sub_zero] at this
      linarith
    · have := he 1 2
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, sq,
        Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul, Fin.reduceEq, ↓reduceIte, mul_zero,
        sub_zero, h10] at this
      linarith
  · rintro ⟨⟨hd0, hd1, hd2⟩, ⟨ho01, ho02, ho12⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, sq, Matrix.mul_apply,
        Fin.sum_univ_three, smul_eq_mul, Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one,
        mul_zero, sub_zero, h10, h20, h21] <;>
      linarith

/-- Component-wise representation of the minimal polynomial equation for a symmetric traceless
matrix, with the off-diagonal block rewritten using $Y_{00} + Y_{11} + Y_{22} = 0$. -/
theorem minpoly_eq_iff_components_traceless {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) (σ : ℝ) :
    Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ↔
      (Y 0 0 ^ 2 + Y 0 1 ^ 2 + Y 0 2 ^ 2 + σ * Y 0 0 - 2 * σ ^ 2 = 0 ∧
        Y 1 1 ^ 2 + Y 0 1 ^ 2 + Y 1 2 ^ 2 + σ * Y 1 1 - 2 * σ ^ 2 = 0 ∧
        Y 2 2 ^ 2 + Y 0 2 ^ 2 + Y 1 2 ^ 2 + σ * Y 2 2 - 2 * σ ^ 2 = 0) ∧
      (Y 0 2 * Y 1 2 = Y 0 1 * (Y 2 2 - σ) ∧
        Y 0 1 * Y 1 2 = Y 0 2 * (Y 1 1 - σ) ∧
        Y 0 1 * Y 0 2 = Y 1 2 * (Y 0 0 - σ)) := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  rw [minpoly_eq_iff_components hY σ]
  constructor
  · rintro ⟨hd, ho1, ho2, ho3⟩
    refine ⟨hd, ?_, ?_, ?_⟩
    · linear_combination ho1 - Y 0 1 * htr'
    · linear_combination ho2 - Y 0 2 * htr'
    · linear_combination ho3 - Y 1 2 * htr'
  · rintro ⟨hd, ho1, ho2, ho3⟩
    refine ⟨hd, ?_, ?_, ?_⟩
    · linear_combination ho1 + Y 0 1 * htr'
    · linear_combination ho2 + Y 0 2 * htr'
    · linear_combination ho3 + Y 1 2 * htr'

/-- In the non-exceptional case $Y_{01} Y_{02} Y_{12} \ne 0$, pairwise multiplication of the
off-diagonal system expresses each squared off-diagonal entry as a product of shifted diagonal
entries. -/
theorem minpoly_offDiag_implies_sq_eq {Y : Matrix (Fin 3) (Fin 3) ℝ} {σ : ℝ}
    (hne : Y 0 1 * Y 0 2 * Y 1 2 ≠ 0)
    (h1 : Y 0 2 * Y 1 2 = Y 0 1 * (Y 2 2 - σ))
    (h2 : Y 0 1 * Y 1 2 = Y 0 2 * (Y 1 1 - σ))
    (h3 : Y 0 1 * Y 0 2 = Y 1 2 * (Y 0 0 - σ)) :
    Y 0 1 ^ 2 = (Y 0 0 - σ) * (Y 1 1 - σ) ∧
      Y 0 2 ^ 2 = (Y 0 0 - σ) * (Y 2 2 - σ) ∧
      Y 1 2 ^ 2 = (Y 1 1 - σ) * (Y 2 2 - σ) := by
  have h01 : Y 0 1 ≠ 0 := fun h ↦ hne (by simp [h])
  have h02 : Y 0 2 ≠ 0 := fun h ↦ hne (by simp [h])
  have h12 : Y 1 2 ≠ 0 := fun h ↦ hne (by simp [h])
  refine ⟨?_, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero h02 h12)
    linear_combination (Y 0 1 * Y 0 2) * h2 + (Y 0 2 * (Y 1 1 - σ)) * h3
  · apply mul_left_cancel₀ (mul_ne_zero h01 h12)
    linear_combination (Y 0 1 * Y 0 2) * h1 + (Y 0 1 * (Y 2 2 - σ)) * h3
  · apply mul_left_cancel₀ (mul_ne_zero h01 h02)
    linear_combination (Y 0 1 * Y 1 2) * h1 + (Y 0 1 * (Y 2 2 - σ)) * h2

/-- In the non-exceptional case $Y_{01} Y_{02} Y_{12} \ne 0$, the three off-diagonal equations
imply the diagonal equations and therefore the full minimal polynomial matrix equation. -/
theorem minpoly_eq_of_offDiag_system {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) {σ : ℝ}
    (hne : Y 0 1 * Y 0 2 * Y 1 2 ≠ 0)
    (h1 : Y 0 2 * Y 1 2 = Y 0 1 * (Y 2 2 - σ))
    (h2 : Y 0 1 * Y 1 2 = Y 0 2 * (Y 1 1 - σ))
    (h3 : Y 0 1 * Y 0 2 = Y 1 2 * (Y 0 0 - σ)) :
    Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  obtain ⟨hs01, hs02, hs12⟩ := minpoly_offDiag_implies_sq_eq hne h1 h2 h3
  rw [minpoly_eq_iff_components_traceless hY htr σ]
  refine ⟨⟨?_, ?_, ?_⟩, h1, h2, h3⟩
  · linear_combination hs01 + hs02 + (Y 0 0 - σ) * htr'
  · linear_combination hs01 + hs12 + (Y 1 1 - σ) * htr'
  · linear_combination hs02 + hs12 + (Y 2 2 - σ) * htr'

/-- Eliminating $\sigma$ in the non-exceptional case $Y_{01} Y_{02} Y_{12} \ne 0$ recovers the
two-equation fraction relations equivalent to Khatkevich's system. -/
theorem minpoly_exists_iff_khatkevich_frac {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) (hne : Y 0 1 * Y 0 2 * Y 1 2 ≠ 0) :
    (∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) ↔
      Y 0 2 * Y 1 2 / Y 0 1 - Y 2 2 = Y 0 1 * Y 1 2 / Y 0 2 - Y 1 1 ∧
        Y 0 1 * Y 1 2 / Y 0 2 - Y 1 1 = Y 0 1 * Y 0 2 / Y 1 2 - Y 0 0 := by
  have h01 : Y 0 1 ≠ 0 := fun h ↦ hne (by simp [h])
  have h02 : Y 0 2 ≠ 0 := fun h ↦ hne (by simp [h])
  have h12 : Y 1 2 ≠ 0 := fun h ↦ hne (by simp [h])
  constructor
  · rintro ⟨σ, hmin⟩
    obtain ⟨_, h1, h2, h3⟩ := (minpoly_eq_iff_components_traceless hY htr σ).mp hmin
    have hf1 : Y 0 2 * Y 1 2 / Y 0 1 - Y 2 2 = -σ := by
      rw [h1, mul_div_cancel_left₀ _ h01]; ring
    have hf2 : Y 0 1 * Y 1 2 / Y 0 2 - Y 1 1 = -σ := by
      rw [h2, mul_div_cancel_left₀ _ h02]; ring
    have hf3 : Y 0 1 * Y 0 2 / Y 1 2 - Y 0 0 = -σ := by
      rw [h3, mul_div_cancel_left₀ _ h12]; ring
    exact ⟨hf1.trans hf2.symm, hf2.trans hf3.symm⟩
  · rintro ⟨heq1, heq2⟩
    refine ⟨-(Y 0 2 * Y 1 2 / Y 0 1 - Y 2 2), minpoly_eq_of_offDiag_system hY htr hne ?_ ?_ ?_⟩
    · field_simp
      ring
    · rw [heq1]
      field_simp
      ring
    · rw [heq1, heq2]
      field_simp
      ring

/-- Exceptional case with all three off-diagonal entries zero: the minimal polynomial equation
reduces to the three traceless diagonal forms $\sigma\,\mathrm{diag}(-2,1,1)$,
$\sigma\,\mathrm{diag}(1,-2,1)$, and $\sigma\,\mathrm{diag}(1,1,-2)$. -/
theorem minpoly_eq_iff_of_offDiag_zero {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0)
    (h01 : Y 0 1 = 0) (h02 : Y 0 2 = 0) (h12 : Y 1 2 = 0) (σ : ℝ) :
    Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ↔
      Y = σ • Matrix.diagonal ![-2, 1, 1] ∨
        Y = σ • Matrix.diagonal ![1, -2, 1] ∨
        Y = σ • Matrix.diagonal ![1, 1, -2] := by
  have h10 : Y 1 0 = 0 := by rw [← h01]; exact congrFun (congrFun hY.eq 0) 1
  have h20 : Y 2 0 = 0 := by rw [← h02]; exact congrFun (congrFun hY.eq 0) 2
  have h21 : Y 2 1 = 0 := by rw [← h12]; exact congrFun (congrFun hY.eq 1) 2
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  constructor
  · intro hmin
    obtain ⟨⟨hd0, hd1, hd2⟩, _⟩ := (minpoly_eq_iff_components hY σ).mp hmin
    have hf0 : (Y 0 0 + 2 * σ) * (Y 0 0 - σ) = 0 := by
      rw [h01, h02] at hd0; linarith
    have hf1 : (Y 1 1 + 2 * σ) * (Y 1 1 - σ) = 0 := by
      rw [h01, h12] at hd1; linarith
    have hf2 : (Y 2 2 + 2 * σ) * (Y 2 2 - σ) = 0 := by
      rw [h02, h12] at hd2; linarith
    rcases mul_eq_zero.mp hf0 with ha0 | hb0 <;>
      rcases mul_eq_zero.mp hf1 with ha1 | hb1 <;>
      rcases mul_eq_zero.mp hf2 with ha2 | hb2
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21] <;>
        linarith
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21] <;>
        linarith
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21] <;>
        linarith
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21] <;>
        linarith
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21] <;>
        linarith
    · right; left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h12, h10, h20, h21] <;> linarith
    · right; right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h12, h10, h20, h21] <;> linarith
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h02, h12, h10, h20, h21] <;>
        linarith
  · rintro (rfl | rfl | rfl) <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [sq] <;> ring)

/-- Exceptional case with $Y_{02} = Y_{12} = 0$ and $Y_{01} \ne 0$: the minimal polynomial
condition holds for some $\sigma$ iff $(Y_{22} - Y_{00})(Y_{22} - Y_{11}) = Y_{01}^2$. -/
theorem minpoly_exists_iff_of_two_offDiag_zero_01 {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0)
    (h02 : Y 0 2 = 0) (h12 : Y 1 2 = 0) (h01 : Y 0 1 ≠ 0) :
    (∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) ↔
      (Y 2 2 - Y 0 0) * (Y 2 2 - Y 1 1) = Y 0 1 ^ 2 := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  constructor
  · rintro ⟨σ, hmin⟩
    obtain ⟨⟨hd0, _, _⟩, ho1, _, _⟩ := (minpoly_eq_iff_components_traceless hY htr σ).mp hmin
    rw [h02, h12, zero_mul] at ho1
    have hσ : σ = Y 2 2 := by
      have := (mul_eq_zero.mp ho1.symm).resolve_left h01
      linarith
    rw [h02, hσ] at hd0
    linear_combination -hd0 - (Y 2 2 - Y 0 0) * htr'
  · intro heq
    refine ⟨Y 2 2, (minpoly_eq_iff_components_traceless hY htr (Y 2 2)).mpr ?_⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h02]; linear_combination -heq - (Y 2 2 - Y 0 0) * htr'
    · rw [h12]; linear_combination -heq - (Y 2 2 - Y 1 1) * htr'
    · rw [h02, h12]; ring
    · rw [h02, h12]; ring
    · rw [h02, h12]; ring
    · rw [h02, h12]; ring

/-- Exceptional case with $Y_{01} = Y_{02} = 0$ and $Y_{12} \ne 0$: the minimal polynomial
condition holds for some $\sigma$ iff $(Y_{00} - Y_{11})(Y_{00} - Y_{22}) = Y_{12}^2$. -/
theorem minpoly_exists_iff_of_two_offDiag_zero_12 {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0)
    (h01 : Y 0 1 = 0) (h02 : Y 0 2 = 0) (h12 : Y 1 2 ≠ 0) :
    (∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) ↔
      (Y 0 0 - Y 1 1) * (Y 0 0 - Y 2 2) = Y 1 2 ^ 2 := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  constructor
  · rintro ⟨σ, hmin⟩
    obtain ⟨⟨_, hd1, _⟩, _, _, ho3⟩ := (minpoly_eq_iff_components_traceless hY htr σ).mp hmin
    rw [h01, h02, zero_mul] at ho3
    have hσ : σ = Y 0 0 := by
      have := (mul_eq_zero.mp ho3.symm).resolve_left h12
      linarith
    rw [h01, hσ] at hd1
    linear_combination -hd1 - (Y 0 0 - Y 1 1) * htr'
  · intro heq
    refine ⟨Y 0 0, (minpoly_eq_iff_components_traceless hY htr (Y 0 0)).mpr ?_⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h01, h02]; ring
    · rw [h01]; linear_combination -heq - (Y 0 0 - Y 1 1) * htr'
    · rw [h02]; linear_combination -heq - (Y 0 0 - Y 2 2) * htr'
    · rw [h01, h02]; ring
    · rw [h01, h02]; ring
    · rw [h01, h02]; ring

/-- Exceptional case with $Y_{01} = Y_{12} = 0$ and $Y_{02} \ne 0$: the minimal polynomial
condition holds for some $\sigma$ iff $(Y_{11} - Y_{00})(Y_{11} - Y_{22}) = Y_{02}^2$. -/
theorem minpoly_exists_iff_of_two_offDiag_zero_02 {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0)
    (h01 : Y 0 1 = 0) (h12 : Y 1 2 = 0) (h02 : Y 0 2 ≠ 0) :
    (∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) ↔
      (Y 1 1 - Y 0 0) * (Y 1 1 - Y 2 2) = Y 0 2 ^ 2 := by
  have htr' : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using htr
  constructor
  · rintro ⟨σ, hmin⟩
    obtain ⟨⟨hd0, _, _⟩, _, ho2, _⟩ := (minpoly_eq_iff_components_traceless hY htr σ).mp hmin
    rw [h01, h12, zero_mul] at ho2
    have hσ : σ = Y 1 1 := by
      have := (mul_eq_zero.mp ho2.symm).resolve_left h02
      linarith
    rw [h01, hσ] at hd0
    linear_combination -hd0 - (Y 1 1 - Y 0 0) * htr'
  · intro heq
    refine ⟨Y 1 1, (minpoly_eq_iff_components_traceless hY htr (Y 1 1)).mpr ?_⟩
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h01]; linear_combination -heq - (Y 1 1 - Y 0 0) * htr'
    · rw [h01, h12]; ring
    · rw [h12]; linear_combination -heq - (Y 1 1 - Y 2 2) * htr'
    · rw [h01, h12]; ring
    · rw [h01, h12]; ring
    · rw [h01, h12]; ring

/-- Exceptional case with exactly one vanishing off-diagonal entry is impossible: if
$\mathbf{Y}^2 + \sigma \mathbf{Y} - 2\sigma^2 \mathbf{I} = 0$ and $Y_{12} = 0$, then
$Y_{01} = 0$ or $Y_{02} = 0$ (and analogously for any other single zero off-diagonal entry). -/
theorem minpoly_one_offDiag_zero_imp {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) {σ : ℝ}
    (hmin : Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0) :
    (Y 1 2 = 0 → Y 0 1 = 0 ∨ Y 0 2 = 0) ∧
      (Y 0 2 = 0 → Y 0 1 = 0 ∨ Y 1 2 = 0) ∧
      (Y 0 1 = 0 → Y 0 2 = 0 ∨ Y 1 2 = 0) := by
  obtain ⟨_, h1, h2, h3⟩ := (minpoly_eq_iff_components_traceless hY htr σ).mp hmin
  refine ⟨fun h ↦ mul_eq_zero.mp (by rw [h3, h, zero_mul]),
    fun h ↦ mul_eq_zero.mp (by rw [h2, h, zero_mul]),
    fun h ↦ mul_eq_zero.mp (by rw [h1, h, zero_mul])⟩

/-! ### 5. Norris Tensor vs Minimal Polynomial -/

/-- The triple product scales by $\det Q$ under a linear transformation $Q$. -/
private lemma tripleProd_mulVec (Q : Matrix (Fin 3) (Fin 3) ℝ) (a b c : Fin 3 → ℝ) :
    tripleProd (Q *ᵥ a) (Q *ᵥ b) (Q *ᵥ c) = Q.det * tripleProd a b c := by
  have hmat : Matrix.of ![Q *ᵥ a, Q *ᵥ b, Q *ᵥ c] = Matrix.of ![a, b, c] * Qᵀ := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [tripleProd_eq_det, tripleProd_eq_det, hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-- A real symmetric $3 \times 3$ matrix represents an acoustic axis if and only if its Norris
tensor vanishes identically. -/
theorem isAcousticAxis_iff_norrisTensor_eq_zero {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    IsAcousticAxis A ↔ norrisTensor A = 0 := by
  rw [norrisTensor_eq_zero_iff_tripleProd_zero, isAcousticAxis_iff_exists_eq_eigenvalues hA]
  obtain ⟨Q, hQ, hdiag⟩ := exists_orthogonal_diagonal_of_isSymm hA
  let e := (isHermitian_of_isSymm hA).eigenvalues
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  have hQQt : Q * Qᵀ = 1 := by rwa [Matrix.mem_orthogonalGroup_iff] at hQ
  have hQdet : Q.det ≠ 0 := by
    have hsq : Q.det * Q.det = 1 := by
      simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQQt
    intro h0
    rw [h0, zero_mul] at hsq
    exact zero_ne_one hsq
  have hconj : ∀ u : Fin 3 → ℝ,
      tripleProd (Q *ᵥ u) (A *ᵥ (Q *ᵥ u)) ((A ^ 2) *ᵥ (Q *ᵥ u)) =
        Q.det * (u 0 * u 1 * u 2 * (e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0)) := by
    intro u
    have hAu : A *ᵥ (Q *ᵥ u) = Q *ᵥ (Matrix.diagonal e *ᵥ u) := by
      calc
        A *ᵥ (Q *ᵥ u) = (Q * Matrix.diagonal e * Qᵀ) *ᵥ (Q *ᵥ u) := by rw [hdiag]
        _ = (Q * (Matrix.diagonal e * (Qᵀ * Q))) *ᵥ u := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ (Matrix.diagonal e *ᵥ u) := by
          rw [hQtQ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hA2 : A ^ 2 = Q * Matrix.diagonal e ^ 2 * Qᵀ := by
      rw [hdiag, sq, sq]
      calc
        Q * Matrix.diagonal e * Qᵀ * (Q * Matrix.diagonal e * Qᵀ)
            = Q * Matrix.diagonal e * (Qᵀ * Q) * Matrix.diagonal e * Qᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal e * Matrix.diagonal e) * Qᵀ := by
              rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hA2u : (A ^ 2) *ᵥ (Q *ᵥ u) = Q *ᵥ ((Matrix.diagonal e ^ 2) *ᵥ u) := by
      calc
        (A ^ 2) *ᵥ (Q *ᵥ u) = (Q * Matrix.diagonal e ^ 2 * Qᵀ) *ᵥ (Q *ᵥ u) := by rw [hA2]
        _ = (Q * (Matrix.diagonal e ^ 2 * (Qᵀ * Q))) *ᵥ u := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q *ᵥ ((Matrix.diagonal e ^ 2) *ᵥ u) := by
          rw [hQtQ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    rw [hAu, hA2u, tripleProd_mulVec, tripleProd_diagonal]
  constructor
  · rintro ⟨i, j, hij, heq⟩ m
    have hm : Q *ᵥ (Qᵀ *ᵥ m) = m := by rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    rw [← hm, hconj]
    have hprod : (e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0) = 0 := by
      change e i = e j at heq
      fin_cases i <;> fin_cases j <;> simp_all
    linear_combination Q.det * ((Qᵀ *ᵥ m) 0 * (Qᵀ *ᵥ m) 1 * (Qᵀ *ᵥ m) 2) * hprod
  · intro hzero
    have h111 := hconj ![1, 1, 1]
    rw [hzero (Q *ᵥ ![1, 1, 1])] at h111
    have h111' : (0 : ℝ) = Q.det * ((e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0)) := by
      simpa using h111
    have hprod : (e 0 - e 1) * (e 1 - e 2) * (e 2 - e 0) = 0 :=
      (mul_eq_zero.mp h111'.symm).resolve_left hQdet
    rcases mul_eq_zero.mp hprod with h12 | h20
    · rcases mul_eq_zero.mp h12 with h01 | h12'
      · exact ⟨0, 1, by decide, sub_eq_zero.mp h01⟩
      · exact ⟨1, 2, by decide, sub_eq_zero.mp h12'⟩
    · exact ⟨2, 0, by decide, sub_eq_zero.mp h20⟩

/-- Equivalence between the Norris tensor condition and the minimal polynomial condition for a
symmetric traceless $3 \times 3$ matrix. -/
theorem norrisTensor_eq_zero_iff_minpoly {Y : Matrix (Fin 3) (Fin 3) ℝ}
    (hY : Y.IsSymm) (htr : Y.trace = 0) :
    norrisTensor Y = 0 ↔
      ∃ σ : ℝ, Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  constructor
  · intro hN
    exact (isAcousticAxis_iff_minpoly_eq hY htr).mp
      ((isAcousticAxis_iff_norrisTensor_eq_zero hY).mpr hN)
  · rintro ⟨σ, hmin⟩
    rw [norrisTensor_eq_zero_iff_tripleProd_zero]
    intro m
    have hlin : (Y ^ 2) *ᵥ m = (-σ) • (Y *ᵥ m) + (2 * σ ^ 2) • m := by
      have hvec : (Y ^ 2 + σ • Y - (2 * σ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ m = 0 := by
        rw [hmin, Matrix.zero_mulVec]
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hvec
      ext i
      have hi := congrFun hvec i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    rw [hlin, tripleProd_def]
    simp only [map_add, map_smul, cross_self, smul_zero, zero_add, dotProduct_smul, dot_cross_self,
      smul_eq_mul, mul_zero]

end Papers.arxiv_2407_06717
