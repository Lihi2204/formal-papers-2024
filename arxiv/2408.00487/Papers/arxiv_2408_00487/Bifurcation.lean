module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed Algebraic
Structure", arXiv:2408.00487 (staged source dated 2024-08-01), https://arxiv.org/abs/2408.00487v1.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_00487/README.md. -/

public import Papers.arxiv_2408_00487.ProductExpansion
public import Papers.arxiv_2408_00487.Perturbation
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

/-!
# Eigenvalue Bifurcations and Signature Transitions

This module formalizes Section 2.2 (`\label{sec:bif}`, `sections/definitions.tex`) of Riccardo
Bonetto and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic
Structure* (`arXiv:2408.00487`).

## Main declarations

* `mixedDetPoly`, `eval_mixedDetPoly`, `coeff_mixedDetPoly`, `coeff_mixedDetPoly_zero`:
  determinant polynomial $\det(L_{\mathcal{G}} + X A_{\mathcal{H}}) \in \mathbb{R}[X]$,
  Appendix A expansion (`ProductExpansion`), and vanishing constant term.
* `natDegree_mixedDetPoly_le`, `card_singular_pos_params_le`,
  `signature_transitions_le_of_regular_grid`: Proposition 4 (`\label{prop:transitions}`, Eq.
  `\label{eq:upperbound}`) degree bound, singular-parameter count bound (when `mixedDetPoly G H ≠
  0`), and signature-transition bound along regular parameter grids.
* `negEigenCount_mixedMatrix_le`, `signature_adjMatrix_le_mixedMatrix`,
  `signature_mixedMatrix_ge_sub_dim_ker`: global bounds $N_-(M(\epsilon)) \le n -
  \dim(\ker(A_{\mathcal{H}}))$ and $s(M(\epsilon)) \ge s(A_{\mathcal{H}}) \ge s(A_{\mathcal{H}})
  - \dim(\ker(A_{\mathcal{H}}))$ for $\epsilon > 0$.
* `natDegree_mixedDetPoly_eq_witness`, `mixedDetPoly_eq_zero_witness`: `Fin 3` degree-sharpness
  witness with degenerate $A_{\mathcal{H}}$ and `Fin 4` zero-determinant-polynomial witness.

## Source correspondence

- `arXiv:2408.00487`, Section 2.2 (`\label{sec:bif}`, `sections/definitions.tex`):
  - Proposition 4 (`\label{prop:transitions}`, Eq. `\label{eq:upperbound}`):
    `natDegree_mixedDetPoly_le`, `card_singular_pos_params_le`,
    `signature_transitions_le_of_regular_grid`.

## Formalization Notes

In `sections/definitions.tex`, Proposition 4 bounds signature
transitions of $M(\epsilon)$ on $(0, \infty)$ by $n - \dim(\ker(A_{\mathcal{H}}))$ via the
polynomial degree of $\det(M(\epsilon))$ without explicitly assuming $\det(M(\epsilon)) \not\equiv
0$. Along any increasing regular parameter grid (`IsUnit (mixedMatrix G H (ε k))`), invertibility
at `ε 0` forces `mixedDetPoly G H ≠ 0`, so the transition bound holds without `hne`
(`signature_transitions_le_of_regular_grid`). By contrast, `card_singular_pos_params_le` requires
`mixedDetPoly G H ≠ 0`: when `mixedDetPoly G H = 0` (`mixedDetPoly_eq_zero_witness`), every
$\epsilon > 0$ is singular and the singular parameter set equals $(0, \infty)$ (infinite).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2408_00487

section Bifurcation

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def affineMatrixDetPoly (B D : Matrix V V ℝ) : ℝ[X] :=
  ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℝ[X]) *
    ∏ i : V, (Polynomial.C (B i (σ i)) + Polynomial.C (D i (σ i)) * Polynomial.X)

private lemma eval_affineMatrixDetPoly (B D : Matrix V V ℝ) (ε : ℝ) :
    (affineMatrixDetPoly B D).eval ε = (B + ε • D).det := by
  rw [affineMatrixDetPoly, ← Matrix.det_transpose, Matrix.det_apply,
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_mul, map_intCast, Polynomial.coe_evalRingHom, Polynomial.eval_prod,
    Units.smul_def, zsmul_eq_mul]
  refine congr_arg _ (Finset.prod_congr (M := ℝ) rfl fun i _ ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma prod_C_add_C_mul_X_eq_sum_fintype (x y : V → ℝ) :
    (∏ i : V, (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)) =
      ∑ r ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (fintypeProdExpansionCoeff r x y) * Polynomial.X ^ r := by
  have hcomm : (∏ i : V, (Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X)) =
      ∏ i : V, (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm (Polynomial.C (y i)) Polynomial.X]
  rw [hcomm, prod_add_mul_eq_sum_fintypeProdExpansionCoeff]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← fintypeProdExpansionCoeff_map (Polynomial.C : ℝ →+* ℝ[X]), mul_comm]

/-- The determinant polynomial $P_{\mathcal{G},\mathcal{H}}(X) = \det(L_{\mathcal{G}} + X
A_{\mathcal{H}}) \in \mathbb{R}[X]$ expanded via Leibniz's permutation formula. -/
noncomputable def mixedDetPoly
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] : ℝ[X] :=
  affineMatrixDetPoly (G.lapMatrix ℝ) (H.adjMatrix ℝ)

/-- Evaluating `mixedDetPoly G H` at `ε : ℝ` recovers `(mixedMatrix G H ε).det`. -/
theorem eval_mixedDetPoly
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) :
    (mixedDetPoly G H).eval ε = (mixedMatrix G H ε).det := by
  rw [mixedDetPoly, eval_affineMatrixDetPoly, mixedMatrix_def]

/-- Coefficient expansion of `mixedDetPoly G H` in terms of the Appendix A symmetric product
coefficients `fintypeProdExpansionCoeff`. -/
theorem coeff_mixedDetPoly
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (r : ℕ) :
    (mixedDetPoly G H).coeff r =
      ∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℝ) *
        fintypeProdExpansionCoeff r (fun i ↦ G.lapMatrix ℝ i (σ i))
          (fun i ↦ H.adjMatrix ℝ i (σ i)) := by
  rw [mixedDetPoly, affineMatrixDetPoly, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [prod_C_add_C_mul_X_eq_sum_fintype, Finset.mul_sum, map_sum]
  simp only [Polynomial.lcoeff_apply, ← zsmul_eq_mul, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkr; simp [Ne.symm hkr]
  · intro hmem
    simp [fintypeProdExpansionCoeff_of_lt _ _ (by simpa [Finset.mem_range] using hmem)]

/-- The constant term of `mixedDetPoly G H` vanishes whenever `V` is nonempty, since
`G.lapMatrix ℝ` is singular. -/
theorem coeff_mixedDetPoly_zero
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] [Nonempty V] :
    (mixedDetPoly G H).coeff 0 = 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_mixedDetPoly, mixedMatrix_zero]
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun h v₀), ?_⟩
  rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]; intro _ _ _; rfl

private lemma natDegree_affineMatrixDetPoly_diagonal_le (B : Matrix V V ℝ) (d : V → ℝ) :
    (affineMatrixDetPoly B (Matrix.diagonal d)).natDegree ≤
      (Finset.univ.filter fun i : V ↦ d i ≠ 0).card := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ (Polynomial.natDegree_mul_le).trans ?_⟩
  rw [Polynomial.natDegree_intCast, zero_add, prod_C_add_C_mul_X_eq_sum_fintype]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_; rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun r _ ↦ ?_⟩
  by_cases hr : (Finset.univ.filter fun i : V ↦ d i ≠ 0).card < r
  · have hcoeff0 : fintypeProdExpansionCoeff r (fun i ↦ B i (σ i))
        (fun i ↦ Matrix.diagonal d i (σ i)) = 0 := by
      rw [fintypeProdExpansionCoeff_def]; refine Finset.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨i₀, hi₀s, hi₀not⟩ := Finset.not_subset.mp fun hsub ↦
        not_le.mpr hr ((Finset.mem_powersetCard.mp hs).2 ▸ Finset.card_le_card hsub)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi₀not
      have hzero : (∏ i ∈ s, Matrix.diagonal d i (σ i)) = 0 :=
        Finset.prod_eq_zero hi₀s (by
          by_cases hσ : i₀ = σ i₀
          · rw [← hσ, Matrix.diagonal_apply_eq, hi₀not]
          · simp [hσ])
      rw [hzero, mul_zero]
    simp [hcoeff0]
  · exact (Polynomial.natDegree_le_of_degree_le
      (Polynomial.degree_C_mul_X_pow_le r _)).trans (not_lt.mp hr)

/-- Proposition 4 (polynomial degree bound,
Eq. `\label{eq:upperbound}`): the degree in `ε` of `det(L_G + ε A_H)` is at most
`Fintype.card V - dim(ker(A_H))`. -/
theorem natDegree_mixedDetPoly_le
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (mixedDetPoly G H).natDegree ≤
      Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) := by
  let hH := H.isHermitian_adjMatrix ℝ
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  have hU_diag : Uᵀ * H.adjMatrix ℝ * U = Matrix.diagonal hH.eigenvalues := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      using hH.conjStarAlgAut_star_eigenvectorUnitary
  have hUU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hdetU : Uᵀ.det * U.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
  let B : Matrix V V ℝ := Uᵀ * G.lapMatrix ℝ * U
  have hpoly_eq : mixedDetPoly G H = affineMatrixDetPoly B (Matrix.diagonal hH.eigenvalues) := by
    refine Polynomial.funext fun ε ↦ ?_
    rw [eval_mixedDetPoly, eval_affineMatrixDetPoly]
    have hconj : Uᵀ * mixedMatrix G H ε * U = B + ε • Matrix.diagonal hH.eigenvalues := by
      rw [mixedMatrix_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, hU_diag]
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul]
  rw [hpoly_eq]
  refine (natDegree_affineMatrixDetPoly_diagonal_le B hH.eigenvalues).trans ?_
  have hcomp := Finset.card_filter_add_card_filter_not
    (p := fun i : V ↦ hH.eigenvalues i ≠ 0) (s := (Finset.univ : Finset V))
  have hc : (Finset.univ : Finset V).filter (fun i ↦ ¬hH.eigenvalues i ≠ 0) =
      Finset.univ.filter (fun i ↦ hH.eigenvalues i = 0) := by ext i; simp
  rw [hc, Finset.card_univ, ← zeroEigenCount_def] at hcomp; omega

/-- Proposition 4 (singular parameter count, Eq.
`\label{eq:upperbound}`): whenever `mixedDetPoly G H ≠ 0`, the set of positive parameters `ε > 0`
at which `mixedMatrix G H ε` is singular is finite and has cardinality at most
`n - dim(ker(A_H))`. -/
theorem card_singular_pos_params_le
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hne : mixedDetPoly G H ≠ 0) :
    {ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)}.Finite ∧
      {ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)}.ncard ≤
        Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) := by
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)}
  let R : Finset ℝ := (mixedDetPoly G H).roots.toFinset
  have hsub : S ⊆ (R : Set ℝ) := fun ε hε ↦ by
    simp only [S, Set.mem_ofPred_eq, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_not, ← eval_mixedDetPoly] at hε
    simp only [R, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
      Polynomial.IsRoot, hε.2]
  refine ⟨R.finite_toSet.subset hsub, ?_⟩
  calc S.ncard ≤ (R : Set ℝ).ncard := Set.ncard_le_ncard hsub R.finite_toSet
    _ = R.card := Set.ncard_coe_finset R
    _ ≤ Multiset.card (mixedDetPoly G H).roots := Multiset.toFinset_card_le _
    _ ≤ (mixedDetPoly G H).natDegree := Polynomial.card_roots' _
    _ ≤ Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) :=
          natDegree_mixedDetPoly_le G H

/-- Unconditional negative-eigenvalue bound: for every `ε : ℝ`, `mixedMatrix G H ε` has at most
`n - dim(ker(A_H))` strictly negative eigenvalues, since `L_G ≥ 0` forces `xᵀ M(ε) x ≥ 0` on
`ker(A_H)`. -/
theorem negEigenCount_mixedMatrix_le
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (ε : ℝ) :
    negEigenCount (isHermitian_mixedMatrix G H ε) ≤
      Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) := by
  let hH := H.isHermitian_adjMatrix ℝ
  let W := eigenCoordSubmodule hH fun i ↦ hH.eigenvalues i = 0
  have hnonneg : ∀ x ∈ W, 0 ≤ x ⬝ᵥ (mixedMatrix G H ε *ᵥ x) := fun x hx ↦ by
    have hAx : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = 0 := by
      rw [quadraticForm_eigenCoordSubmodule hH _ hx]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, zero_mul]
    have hLx : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
      simpa [star_trivial] using (SimpleGraph.posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg x
    rw [mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, hAx, mul_zero, add_zero]; exact hLx
  have hbound := negEigenCount_add_finrank_le_of_nonneg (isHermitian_mixedMatrix G H ε) W hnonneg
  rw [finrank_eigenCoordSubmodule, ← zeroEigenCount_def] at hbound; omega

/-- Sharp global signature inequality relative to `A_H`: since `L_G ≥ 0`, for every `ε > 0`,
`(H.isHermitian_adjMatrix ℝ).signature ≤ (isHermitian_mixedMatrix G H ε).signature`. -/
theorem signature_adjMatrix_le_mixedMatrix
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {ε : ℝ} (hε : 0 < ε) :
    (H.isHermitian_adjMatrix ℝ).signature ≤ (isHermitian_mixedMatrix G H ε).signature := by
  let hH := H.isHermitian_adjMatrix ℝ
  have hLx : ∀ x : V → ℝ, 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := fun x ↦ by
    simpa [star_trivial] using (SimpleGraph.posSemidef_lapMatrix ℝ G).dotProduct_mulVec_nonneg x
  have hM : ∀ x : V → ℝ, x ⬝ᵥ (mixedMatrix G H ε *ᵥ x) =
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + ε * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) := fun x ↦ by
    rw [mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  let Wpos := eigenCoordSubmodule hH fun i ↦ 0 < hH.eigenvalues i
  have hpos_ge : posEigenCount hH ≤ posEigenCount (isHermitian_mixedMatrix G H ε) := by
    have hrank := posEigenCount_ge_finrank_of_pos (isHermitian_mixedMatrix G H ε) Wpos
      fun x hx hne ↦ by
        have hAx : 0 < x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) := by
          rw [quadraticForm_eigenCoordSubmodule hH _ hx]
          refine Finset.sum_pos' (fun i hi ↦
            mul_nonneg (Finset.mem_filter.mp hi).2.le (sq_nonneg _)) ?_
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp fun h ↦
            hne ((eigenvectorUnitary_transpose_mulVec_eq_zero_iff hH x).mp h)
          have hi₀_pos : 0 < hH.eigenvalues i₀ := by
            by_contra hle; exact hi₀ (mem_eigenCoordSubmodule_iff.mp hx i₀ hle)
          exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_pos⟩,
            mul_pos hi₀_pos (sq_pos_of_ne_zero hi₀)⟩
        linarith [hLx x, mul_pos hε hAx, hM x]
    rwa [finrank_eigenCoordSubmodule, ← posEigenCount_def] at hrank
  let Wnonneg := eigenCoordSubmodule hH fun i ↦ 0 ≤ hH.eigenvalues i
  have hneg_le : negEigenCount (isHermitian_mixedMatrix G H ε) ≤ negEigenCount hH := by
    have hbound := negEigenCount_add_finrank_le_of_nonneg (isHermitian_mixedMatrix G H ε)
      Wnonneg fun x hx ↦ by
        have hAx : 0 ≤ x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) := by
          rw [quadraticForm_eigenCoordSubmodule hH _ hx]
          exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
        linarith [hLx x, mul_nonneg hε.le hAx, hM x]
    rw [finrank_eigenCoordSubmodule] at hbound
    have hsplit := Finset.card_filter_add_card_filter_not
      (p := fun i : V ↦ hH.eigenvalues i < 0) (s := (Finset.univ : Finset V))
    have hc : (Finset.univ : Finset V).filter (fun i ↦ ¬hH.eigenvalues i < 0) =
        Finset.univ.filter (fun i ↦ 0 ≤ hH.eigenvalues i) := by ext i; simp
    rw [hc, Finset.card_univ, ← negEigenCount_def] at hsplit; omega
  rw [signature_eq_posEigenCount_sub_negEigenCount, signature_eq_posEigenCount_sub_negEigenCount]
  omega

/-- Unconditional global lower bound on `(isHermitian_mixedMatrix G H ε).signature` for all
`ε > 0`: `s(M(ε)) ≥ s(A_H) ≥ s(A_H) - dim(ker(A_H))`. -/
theorem signature_mixedMatrix_ge_sub_dim_ker
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {ε : ℝ} (hε : 0 < ε) :
    (H.isHermitian_adjMatrix ℝ).signature -
        (zeroEigenCount (H.isHermitian_adjMatrix ℝ) : ℤ) ≤
      (isHermitian_mixedMatrix G H ε).signature := by
  have hle := signature_adjMatrix_le_mixedMatrix G H hε; omega

private lemma exists_pos_eigenspace_lower_bound_hermitian
    {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    ∃ (c : ℝ) (W : Submodule ℝ (V → ℝ)), 0 < c ∧ Module.finrank ℝ W = posEigenCount hQ ∧
      ∀ x ∈ W, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x) := by
  let W := eigenCoordSubmodule hQ fun i ↦ 0 < hQ.eigenvalues i
  have hrank : Module.finrank ℝ W = posEigenCount hQ := by
    rw [finrank_eigenCoordSubmodule, ← posEigenCount_def]
  by_cases hemp : (Finset.univ.filter fun i : V ↦ 0 < hQ.eigenvalues i) = ∅
  · refine ⟨1, W, zero_lt_one, hrank, fun x hxW ↦ ?_⟩
    rw [dotProduct_self_eigenCoordSubmodule hQ _ hxW, quadraticForm_eigenCoordSubmodule hQ _ hxW,
      hemp]; simp
  · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
    set c := (Finset.univ.filter fun i : V ↦ 0 < hQ.eigenvalues i).inf' hne hQ.eigenvalues
    refine ⟨c, W, (Finset.lt_inf'_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2,
      hrank, fun x hxW ↦ ?_⟩
    rw [dotProduct_self_eigenCoordSubmodule hQ _ hxW, quadraticForm_eigenCoordSubmodule hQ _ hxW,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le hQ.eigenvalues hi) (sq_nonneg _)

private lemma exists_neg_eigenspace_lower_bound_hermitian
    {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) :
    ∃ (c : ℝ) (W : Submodule ℝ (V → ℝ)), 0 < c ∧ Module.finrank ℝ W = negEigenCount hQ ∧
      ∀ x ∈ W, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((-Q) *ᵥ x) := by
  let W := eigenCoordSubmodule hQ fun i ↦ hQ.eigenvalues i < 0
  have hrank : Module.finrank ℝ W = negEigenCount hQ := by
    rw [finrank_eigenCoordSubmodule, ← negEigenCount_def]
  by_cases hemp : (Finset.univ.filter fun i : V ↦ hQ.eigenvalues i < 0) = ∅
  · refine ⟨1, W, zero_lt_one, hrank, fun x hxW ↦ ?_⟩
    rw [dotProduct_self_eigenCoordSubmodule hQ _ hxW, Matrix.neg_mulVec, dotProduct_neg,
      quadraticForm_eigenCoordSubmodule hQ _ hxW, hemp]; simp
  · have hne := Finset.nonempty_iff_ne_empty.mpr hemp
    set c := (Finset.univ.filter fun i : V ↦ hQ.eigenvalues i < 0).inf' hne
      fun i ↦ -hQ.eigenvalues i
    refine ⟨c, W, (Finset.lt_inf'_iff hne).mpr fun i hi ↦ neg_pos.mpr (Finset.mem_filter.mp hi).2,
      hrank, fun x hxW ↦ ?_⟩
    rw [dotProduct_self_eigenCoordSubmodule hQ _ hxW, Matrix.neg_mulVec, dotProduct_neg,
      quadraticForm_eigenCoordSubmodule hQ _ hxW, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    calc c * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2
        ≤ (-hQ.eigenvalues i) * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 :=
          mul_le_mul_of_nonneg_right (Finset.inf'_le (fun j ↦ -hQ.eigenvalues j) hi) (sq_nonneg _)
      _ = -(hQ.eigenvalues i * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2) := by ring

private lemma negEigenCount_ge_finrank_of_neg {Q : Matrix V V ℝ} (hQ : Q.IsHermitian)
    (W : Submodule ℝ (V → ℝ)) (hneg : ∀ x ∈ W, x ≠ 0 → x ⬝ᵥ (Q *ᵥ x) < 0) :
    Module.finrank ℝ W ≤ negEigenCount hQ := by
  let Wnonneg := eigenCoordSubmodule hQ fun i ↦ 0 ≤ hQ.eigenvalues i
  have hdisj : Disjoint W Wnonneg := by
    rw [Submodule.disjoint_def]; intro x hxW hxN; by_contra hx0
    have hlt := hneg x hxW hx0
    have hge : 0 ≤ x ⬝ᵥ (Q *ᵥ x) := by
      rw [quadraticForm_eigenCoordSubmodule hQ _ hxN]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
    linarith
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wnonneg
  have htop : Module.finrank ℝ ↥(W ⊔ Wnonneg) ≤ Fintype.card V :=
    (Submodule.finrank_le (W ⊔ Wnonneg)).trans_eq (Module.finrank_pi (R := ℝ))
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_eigenCoordSubmodule] at hsup
  have hcard := Finset.card_filter_add_card_filter_not
    (p := fun i : V ↦ hQ.eigenvalues i < 0) (s := (Finset.univ : Finset V))
  have hc : (Finset.univ : Finset V).filter (fun i ↦ ¬hQ.eigenvalues i < 0) =
      Finset.univ.filter (fun i ↦ 0 ≤ hQ.eigenvalues i) := by ext i; simp
  rw [hc, Finset.card_univ, ← negEigenCount_def] at hcard; omega

omit [DecidableEq V] in
private lemma abs_sub_quad_mixedMatrix_lt (H : SimpleGraph V) [DecidableRel H.Adj] {c t t₀ : ℝ}
    (ht : |t - t₀| < c / ((Fintype.card V : ℝ) + 1)) {x : V → ℝ} (hx0 : x ≠ 0) :
    |(t - t₀) * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x))| < c * (x ⬝ᵥ x) := by
  have h2 : |t - t₀| * (Fintype.card V : ℝ) < c := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) ((lt_div_iff₀ (by positivity)).mp ht)
  calc |(t - t₀) * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x))|
      = |t - t₀| * |x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)| := abs_mul _ _
    _ ≤ |t - t₀| * ((Fintype.card V : ℝ) * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left (abs_dotProduct_adjMatrix_mulVec_le H x) (abs_nonneg _)
    _ = (|t - t₀| * (Fintype.card V : ℝ)) * (x ⬝ᵥ x) := by ring
    _ < c * (x ⬝ᵥ x) := mul_lt_mul_of_pos_right h2 (dotProduct_self_pos hx0)

private lemma signature_mixedMatrix_locally_const_of_isUnit
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {t₀ : ℝ} (hunit : IsUnit (mixedMatrix G H t₀)) :
    ∃ δ > 0, ∀ t : ℝ, |t - t₀| < δ →
      (isHermitian_mixedMatrix G H t).signature = (isHermitian_mixedMatrix G H t₀).signature := by
  let hM₀ := isHermitian_mixedMatrix G H t₀
  have hz₀ : zeroEigenCount hM₀ = 0 := (zeroEigenCount_eq_zero_iff_isUnit hM₀).mpr hunit
  obtain ⟨cPos, Wpos, hcPos, hrankPos, hlowPos⟩ := exists_pos_eigenspace_lower_bound_hermitian hM₀
  obtain ⟨cNeg, Wneg, hcNeg, hrankNeg, hlowNeg⟩ := exists_neg_eigenspace_lower_bound_hermitian hM₀
  refine ⟨min cPos cNeg / ((Fintype.card V : ℝ) + 1), by positivity, fun t ht ↦ ?_⟩
  let hMt := isHermitian_mixedMatrix G H t
  have hm : mixedMatrix G H t = mixedMatrix G H t₀ + (t - t₀) • H.adjMatrix ℝ := by
    simp [mixedMatrix_def, sub_smul]
  have hpos_ge : posEigenCount hM₀ ≤ posEigenCount hMt := by
    rw [← hrankPos]; refine posEigenCount_ge_finrank_of_pos hMt Wpos fun x hxW hx0 ↦ ?_
    have htPos := ht.trans_le (div_le_div_of_nonneg_right (min_le_left cPos cNeg) (by positivity))
    have hdiff : x ⬝ᵥ (mixedMatrix G H t *ᵥ x) =
        x ⬝ᵥ (mixedMatrix G H t₀ *ᵥ x) + (t - t₀) * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) := by
      rw [hm, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [hlowPos x hxW, (abs_lt.mp (abs_sub_quad_mixedMatrix_lt H htPos hx0)).1]
  have hneg_ge : negEigenCount hM₀ ≤ negEigenCount hMt := by
    rw [← hrankNeg]; refine negEigenCount_ge_finrank_of_neg hMt Wneg fun x hxW hx0 ↦ ?_
    have htNeg := ht.trans_le
      (div_le_div_of_nonneg_right (min_le_right cPos cNeg) (by positivity))
    have hdiff : -(x ⬝ᵥ (mixedMatrix G H t *ᵥ x)) =
        x ⬝ᵥ ((-mixedMatrix G H t₀) *ᵥ x) - (t - t₀) * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) := by
      have hm' : -mixedMatrix G H t = -mixedMatrix G H t₀ - (t - t₀) • H.adjMatrix ℝ := by
        rw [hm]; abel
      rw [← dotProduct_neg, ← Matrix.neg_mulVec, hm', Matrix.sub_mulVec, dotProduct_sub,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith [hlowNeg x hxW, (abs_lt.mp (abs_sub_quad_mixedMatrix_lt H htNeg hx0)).2]
  have hsum₀ := negEigenCount_add_zeroEigenCount_add_posEigenCount hM₀
  have hsumt := negEigenCount_add_zeroEigenCount_add_posEigenCount hMt
  rw [hz₀] at hsum₀
  rw [signature_eq_posEigenCount_sub_negEigenCount, signature_eq_posEigenCount_sub_negEigenCount]
  omega

private lemma signature_mixedMatrix_eq_of_isUnit_on_Icc
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {a b : ℝ} (hab : a ≤ b) (hreg : ∀ t ∈ Set.Icc a b, IsUnit (mixedMatrix G H t)) :
    (isHermitian_mixedMatrix G H b).signature = (isHermitian_mixedMatrix G H a).signature := by
  let E : Set ℝ := {t | t ∈ Set.Icc a b ∧ ∀ s ∈ Set.Icc a t,
    (isHermitian_mixedMatrix G H s).signature = (isHermitian_mixedMatrix G H a).signature}
  have haE : a ∈ E := ⟨⟨le_rfl, hab⟩, fun s hs ↦ by rw [le_antisymm hs.2 hs.1]⟩
  have hbdd : BddAbove E := ⟨b, fun t ht ↦ ht.1.2⟩
  set c := sSup E
  have hac : a ≤ c := le_csSup hbdd haE
  have hcb : c ≤ b := csSup_le ⟨a, haE⟩ fun t ht ↦ ht.1.2
  obtain ⟨δ, hδpos, hδloc⟩ :=
    signature_mixedMatrix_locally_const_of_isUnit G H (hreg c ⟨hac, hcb⟩)
  have hcE : c ∈ E := by
    obtain ⟨t₀, ht₀E, ht₀gt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩ (sub_lt_self c hδpos)
    have hct₀ : |c - t₀| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_csSup hbdd ht₀E))]; linarith
    have hsigc := (hδloc t₀ (by simpa [abs_sub_comm] using hct₀)).symm.trans
      (ht₀E.2 t₀ ⟨ht₀E.1.1, le_rfl⟩)
    refine ⟨⟨hac, hcb⟩, fun s hs ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hslt; · exact hsigc
    by_cases hst₀ : s ≤ t₀; · exact ht₀E.2 s ⟨hs.1, hst₀⟩
    have hst₀' : |s - c| < δ := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hslt)]; linarith [not_le.mp hst₀]
    exact (hδloc s hst₀').trans hsigc
  by_contra hne_sig
  have hclt : c < b := lt_of_le_of_ne hcb fun hceq ↦ hne_sig (hceq ▸ hcE.2 c ⟨hac, le_rfl⟩)
  let c' := min b (c + δ / 2); have hcc' : c < c' := lt_min hclt (by linarith)
  have hc'E : c' ∈ E := by
    refine ⟨⟨hac.trans hcc'.le, min_le_left _ _⟩, fun s hs ↦ ?_⟩
    by_cases hsc : s ≤ c; · exact hcE.2 s ⟨hs.1, hsc⟩
    have habs : |s - c| < δ := by
      rw [abs_of_pos (sub_pos.mpr (not_le.mp hsc))]
      linarith [hs.2.trans (min_le_right b (c + δ / 2))]
    exact (hδloc s habs).trans (hcE.2 c ⟨hac, le_rfl⟩)
  exact not_lt.mpr (le_csSup hbdd hc'E) hcc'

/-- Proposition 4 (signature-transition count, Eq.
`\label{eq:upperbound}`): along any strictly increasing grid `0 < ε 0 < ε 1 < ... < ε m` of
regular parameters (`IsUnit (mixedMatrix G H (ε k))`), the number of consecutive intervals on
which `signature` changes is at most `Fintype.card V - dim(ker(A_H))`. -/
theorem signature_transitions_le_of_regular_grid
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {m : ℕ} (ε : Fin (m + 1) → ℝ) (hmono : StrictMono ε)
    (hpos : ∀ k : Fin (m + 1), 0 < ε k)
    (hreg : ∀ k : Fin (m + 1), IsUnit (mixedMatrix G H (ε k))) :
    (Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card ≤
      Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) := by
  have hne : mixedDetPoly G H ≠ 0 := by
    have hdet : (mixedMatrix G H (ε 0)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hreg 0))
    intro hzero; rw [← eval_mixedDetPoly, hzero, Polynomial.eval_zero] at hdet; exact hdet rfl
  let S : Set ℝ := {t : ℝ | 0 < t ∧ ¬IsUnit (mixedMatrix G H t)}
  have hJump : ∀ j : Fin m,
      (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
        (isHermitian_mixedMatrix G H (ε j.succ)).signature →
      ∃ τ ∈ Set.Ioo (ε j.castSucc) (ε j.succ), τ ∈ S := by
    intro j hj; have hlt := hmono (Fin.castSucc_lt_succ (i := j)); by_contra! hall
    refine hj (signature_mixedMatrix_eq_of_isUnit_on_Icc G H hlt.le fun t ht ↦ ?_).symm
    rcases eq_or_lt_of_le ht.1 with rfl | hgt; · exact hreg j.castSucc
    rcases eq_or_lt_of_le ht.2 with rfl | hlt'; · exact hreg j.succ
    exact by_contra fun hnot ↦ hall t ⟨hgt, hlt'⟩ ⟨(hpos j.castSucc).trans hgt, hnot⟩
  let J := {j : Fin m //
    (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
      (isHermitian_mixedMatrix G H (ε j.succ)).signature}
  let f : J → ℝ := fun j ↦ Classical.choose (hJump j.1 j.2)
  have hf_spec : ∀ j : J, f j ∈ Set.Ioo (ε j.1.castSucc) (ε j.1.succ) ∧ f j ∈ S :=
    fun j ↦ Classical.choose_spec (hJump j.1 j.2)
  have hinj : Function.Injective f := by
    intro j₁ j₂ heq; by_contra hne_j
    have hdisj : Disjoint (Set.Ioo (ε j₁.1.castSucc) (ε j₁.1.succ))
        (Set.Ioo (ε j₂.1.castSucc) (ε j₂.1.succ)) := by
      rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq_val | hgt
      · rw [Set.Ioo_disjoint_Ioo]; simp [hmono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
      · exact absurd (Subtype.ext heq_val) hne_j
      · rw [Set.Ioo_disjoint_Ioo]; simp [hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]
    exact Set.disjoint_left.mp hdisj (hf_spec j₁).1 (heq ▸ (hf_spec j₂).1)
  have hS := card_singular_pos_params_le G H hne
  calc (Finset.univ.filter fun j : Fin m ↦
        (isHermitian_mixedMatrix G H (ε j.castSucc)).signature ≠
          (isHermitian_mixedMatrix G H (ε j.succ)).signature).card
      = Fintype.card J := (Fintype.card_subtype _).symm
    _ = Nat.card J := Fintype.card_eq_nat_card
    _ = (Set.range f).ncard := (Set.ncard_range_of_injective hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by rintro _ ⟨j, rfl⟩; exact (hf_spec j).2) hS.1
    _ ≤ Fintype.card V - zeroEigenCount (H.isHermitian_adjMatrix ℝ) := hS.2

end Bifurcation

section Witnesses

private def singleEdgeGraph {V : Type*} (u v : V) (hne : u ≠ v) : SimpleGraph V where
  Adj i j := (i = u ∧ j = v) ∨ (i = v ∧ j = u)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)⟩
  loopless := ⟨fun _ h ↦ hne (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩

private lemma singleEdgeGraph_ne_bot {V : Type*} {u v : V} (hne : u ≠ v) :
    singleEdgeGraph u v hne ≠ ⊥ := by
  intro h; have hadj : (singleEdgeGraph u v hne).Adj u v := Or.inl ⟨rfl, rfl⟩
  rw [h] at hadj; exact hadj

private lemma singleEdgeGraph_disjoint {V : Type*} {u₁ v₁ u₂ v₂ : V}
    (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) (hs : (s(u₁, v₁) : Sym2 V) ≠ s(u₂, v₂)) :
    Disjoint (singleEdgeGraph u₁ v₁ h₁) (singleEdgeGraph u₂ v₂ h₂) := by
  rw [disjoint_iff, SimpleGraph.ext_iff]; funext i j
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, eq_iff_iff, iff_false, not_and]
  intro ha hb; apply hs
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]

/-- Sharpness witness for Proposition 4's polynomial degree bound: on `Fin 3`, taking `G` with
edge `{0, 1}` and `H` with edge `{1, 2}` gives non-trivial edge-disjoint graphs with degenerate
`A_H` (`zeroEigenCount = 1`) achieving `(mixedDetPoly G H).natDegree = 2 = 3 - 1`. -/
theorem natDegree_mixedDetPoly_eq_witness :
    ∃ (G H : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧
        zeroEigenCount (H.isHermitian_adjMatrix ℝ) = 1 ∧
        (mixedDetPoly G H).natDegree = 2 ∧
        (mixedDetPoly G H).natDegree =
          Fintype.card (Fin 3) - zeroEigenCount (H.isHermitian_adjMatrix ℝ) := by
  let G := singleEdgeGraph (0 : Fin 3) 1 (by decide)
  let H := singleEdgeGraph (1 : Fin 3) 2 (by decide)
  let dG : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))
  let dH : DecidableRel H.Adj := fun i j ↦
    inferInstanceAs (Decidable ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))
  have hzero : zeroEigenCount (H.isHermitian_adjMatrix ℝ) = 1 := by
    rw [zeroEigenCount_eq_finrank_ker]
    have hker_iff : ∀ x : Fin 3 → ℝ, H.adjMatrix ℝ *ᵥ x = 0 ↔ x 1 = 0 ∧ x 2 = 0 := by
      intro x; constructor
      · intro hx
        have hx1 := congr_fun hx 1; have hx2 := congr_fun hx 2
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix,
          Matrix.of_apply, H, singleEdgeGraph] at hx1 hx2
        norm_num at hx1 hx2; exact ⟨hx2, hx1⟩
      · rintro ⟨hx1, hx2⟩; ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix,
          H, singleEdgeGraph, hx1, hx2]
    let e : LinearMap.ker (Matrix.toLin' (H.adjMatrix ℝ)) ≃ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ (x : Fin 3 → ℝ) 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨![c, 0, 0], by
          rw [LinearMap.mem_ker, Matrix.toLin'_apply, hker_iff]; simp⟩
        left_inv := fun x ↦ by
          apply Subtype.ext; ext i
          have hx := (hker_iff (x : Fin 3 → ℝ)).mp
            ((Matrix.toLin'_apply (H.adjMatrix ℝ) (x : Fin 3 → ℝ)).symm.trans
              (LinearMap.mem_ker.mp x.2))
          fin_cases i <;> simp [hx]
        right_inv := fun _ ↦ rfl }
    rw [LinearEquiv.finrank_eq e, Module.finrank_self]
  have hf0 : G.neighborFinset 0 = {1} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> simp [G, singleEdgeGraph]
  have hf1 : G.neighborFinset 1 = {0} := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    fin_cases b <;> simp [G, singleEdgeGraph]
  have hf2 : G.neighborFinset 2 = ∅ := by
    ext b; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
    fin_cases b <;> simp [G, singleEdgeGraph]
  have hpoly : mixedDetPoly G H = -(Polynomial.X ^ 2) := by
    refine Polynomial.funext fun ε ↦ ?_
    rw [eval_mixedDetPoly, Matrix.det_fin_three]
    simp only [mixedMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, Matrix.of_apply, SimpleGraph.degree, hf0, hf1, hf2,
      Finset.card_singleton, Finset.card_empty]
    simp only [G, H, singleEdgeGraph]; simp; ring
  have hdeg : (mixedDetPoly G H).natDegree = 2 := by
    rw [hpoly, Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
  refine ⟨G, H, dG, dH, singleEdgeGraph_ne_bot (by decide : (0 : Fin 3) ≠ 1),
    singleEdgeGraph_ne_bot (by decide : (1 : Fin 3) ≠ 2),
    singleEdgeGraph_disjoint (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (s(0, 1) : Sym2 (Fin 3)) ≠ s(1, 2)), hzero, hdeg, by
    rw [hdeg, hzero, Fintype.card_fin]⟩

/-- Zero-determinant-polynomial witness for Proposition 4: on `Fin 4`, taking `G` with edge
`{0, 1}` and `H` with edge `{2, 3}` gives non-trivial edge-disjoint graphs in which every vertex
has degree at least `1` in `G ⊔ H`, yet `mixedDetPoly G H = 0`, so every `ε > 0` is singular and
the singular parameter set is `Set.Ioi 0` (infinite). -/
theorem mixedDetPoly_eq_zero_witness :
    ∃ (G H : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      G ≠ ⊥ ∧ H ≠ ⊥ ∧ Disjoint G H ∧
        (∀ v : Fin 4, 1 ≤ (G ⊔ H).degree v) ∧
        mixedDetPoly G H = 0 ∧
        (∀ ε : ℝ, 0 < ε → ¬IsUnit (mixedMatrix G H ε)) ∧
        {ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)} = Set.Ioi 0 ∧
        {ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)}.Infinite := by
  let G := singleEdgeGraph (0 : Fin 4) 1 (by decide)
  let H := singleEdgeGraph (2 : Fin 4) 3 (by decide)
  let dG : DecidableRel G.Adj := fun i j ↦
    inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)))
  let dH : DecidableRel H.Adj := fun i j ↦
    inferInstanceAs (Decidable ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))
  have hdeg_ge : ∀ v : Fin 4, 1 ≤ (G ⊔ H).degree v := by
    intro v; fin_cases v
    · exact Finset.card_pos.mpr
        ⟨1, (SimpleGraph.mem_neighborFinset (G ⊔ H) 0 1).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Finset.card_pos.mpr
        ⟨0, (SimpleGraph.mem_neighborFinset (G ⊔ H) 1 0).mpr (Or.inl (Or.inr ⟨rfl, rfl⟩))⟩
    · exact Finset.card_pos.mpr
        ⟨3, (SimpleGraph.mem_neighborFinset (G ⊔ H) 2 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact Finset.card_pos.mpr
        ⟨2, (SimpleGraph.mem_neighborFinset (G ⊔ H) 3 2).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  let x : Fin 4 → ℝ := ![1, 1, 0, 0]
  have hx_ne : x ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x] using congr_fun h 0)
  have hx_L : G.lapMatrix ℝ *ᵥ x = 0 := by
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_reachable]; rintro i j ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ ih =>
      have hstep : ∀ a b : Fin 4, G.Adj a b → x a = x b := fun a b hab ↦ by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [x]
      exact (hstep _ _ hadj).trans ih
  have hx_A : H.adjMatrix ℝ *ᵥ x = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix, H,
      singleEdgeGraph, x]
  have hpoly0 : mixedDetPoly G H = 0 := by
    refine Polynomial.funext fun ε ↦ ?_; rw [eval_mixedDetPoly, Polynomial.eval_zero]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx_ne, ?_⟩
    rw [mixedMatrix_def, Matrix.add_mulVec, hx_L, zero_add, Matrix.smul_mulVec, hx_A, smul_zero]
  have hsing : ∀ ε : ℝ, 0 < ε → ¬IsUnit (mixedMatrix G H ε) := fun ε _ hunit ↦
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit))
      (by rw [← eval_mixedDetPoly, hpoly0, Polynomial.eval_zero])
  have hset : {ε : ℝ | 0 < ε ∧ ¬IsUnit (mixedMatrix G H ε)} = Set.Ioi 0 := by
    ext ε; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsing ε h⟩⟩
  refine ⟨G, H, dG, dH, singleEdgeGraph_ne_bot (by decide : (0 : Fin 4) ≠ 1),
    singleEdgeGraph_ne_bot (by decide : (2 : Fin 4) ≠ 3),
    singleEdgeGraph_disjoint (by decide : (0 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)
      (by decide : (s(0, 1) : Sym2 (Fin 4)) ≠ s(2, 3)),
    hdeg_ge, hpoly0, hsing, hset, by rw [hset]; exact Set.Ioi_infinite 0⟩

end Witnesses

end Papers.arxiv_2408_00487
