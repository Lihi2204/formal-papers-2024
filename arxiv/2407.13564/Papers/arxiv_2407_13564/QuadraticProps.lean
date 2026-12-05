module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2407_13564.Algorithms

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Convex Quadratic Local Costs, Lemma 3.4, and Aggregate Strong-Convexity Bridges

Formalizes Lemma 3.4 and the convex quadratic local-cost properties and
aggregate strong-convexity bridges from Section 3 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- **Lemma 3.4**: for symmetric PSD $A \in \mathbb{R}^{d \times d}$ and
  $\alpha \ge 0$ with $\alpha \lambda_i \le 2$, $\|(I_d - \alpha A) x\| \le \|x\|$
  (`symm_posSemidef_sub_mul_contraction`), with equality iff $A x = 0$ when $\alpha > 0$ and
  $\alpha \lambda_i < 2$ (`symm_posSemidef_sub_mul_eq_iff`).
- Smoothness constant `quadHessianMaxEig`, stepsize bound `quadStepBound`, quadratic cost
  `quadCost` and gradient `quadGrad`, with `hasFDerivAt_quadCost` and
  `convexOn_and_hasLipschitzGrad_quadCost`.
- Aggregate strong convexity implies `(∑ k, A k).PosDef`
  (`sum_posDef_of_strongConvexOn_quadCost`), average smoothness
  `hasLipschitzGrad_avg_quadCost`, the $O(1/L)$ bound `quadStepBound_ge_div_L`, and for $n \ge 2$
  the aggregate step bound `quadStepBound_div_n_le_avg`.

## Main declarations

- `Papers.arxiv_2407_13564.symm_posSemidef_sub_mul_contraction`,
  `Papers.arxiv_2407_13564.symm_posSemidef_sub_mul_eq_iff` (Lemma `\label{lem-3-4}`)
- `Papers.arxiv_2407_13564.quadHessianMaxEig`, `Papers.arxiv_2407_13564.quadStepBound`,
  `Papers.arxiv_2407_13564.quadGrad`, `Papers.arxiv_2407_13564.quadCost`
- `Papers.arxiv_2407_13564.hasFDerivAt_quadCost`,
  `Papers.arxiv_2407_13564.convexOn_and_hasLipschitzGrad_quadCost`
- `Papers.arxiv_2407_13564.sum_posDef_of_strongConvexOn_quadCost`,
  `Papers.arxiv_2407_13564.hasLipschitzGrad_avg_quadCost`,
  `Papers.arxiv_2407_13564.quadStepBound_ge_div_L`,
  `Papers.arxiv_2407_13564.quadStepBound_div_n_le_avg`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2 (`\label{thm-2-3}` Case 2 definitions).
- Section 3 (`\label{lem-3-4}` and Case 2 quadratic properties).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section QuadraticLemmas

variable {d : ℕ}

/-- Spectral expansion of `‖x - α • A x‖^2` for a symmetric matrix `A`. -/
private lemma norm_sq_sub_smul_mulVec_eq {A : Matrix (Fin d) (Fin d) ℝ}
    (hHerm : A.IsHermitian) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - α • (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x)‖ ^ 2 =
      ∑ i : Fin d, (1 - α * hHerm.eigenvalues i) ^ 2 *
        ⟪hHerm.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let eigB := hHerm.eigenvectorBasis
  have hx_eq : x = ∑ i : Fin d, ⟪eigB i, x⟫_ℝ • eigB i := (eigB.sum_repr' x).symm
  have hAx_eq : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) =
      ∑ i : Fin d, (hHerm.eigenvalues i * ⟪eigB i, x⟫_ℝ) • eigB i := by
    have hlin : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) =
        Matrix.toEuclideanLin A x := rfl
    have hmap : Matrix.toEuclideanLin A x =
        ∑ i : Fin d, ⟪eigB i, x⟫_ℝ • Matrix.toEuclideanLin A (eigB i) := by
      conv_lhs => rw [hx_eq]
      simp [map_sum, map_smul]
    rw [hlin, hmap]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : Matrix.toEuclideanLin A (eigB i) = (hHerm.eigenvalues i) • eigB i := by
      ext m
      simpa [eigB] using congrFun (hHerm.mulVec_eigenvectorBasis i) m
    rw [heig, smul_smul, mul_comm]
  have hdiff_eq : x - α • (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) =
      ∑ i : Fin d, ((1 - α * hHerm.eigenvalues i) * ⟪eigB i, x⟫_ℝ) • eigB i := by
    rw [hAx_eq]
    conv_lhs => arg 1; rw [hx_eq]
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  rw [hdiff_eq, ← eigB.sum_sq_inner_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner_i : ⟪eigB i, ∑ j : Fin d,
      ((1 - α * hHerm.eigenvalues j) * ⟪eigB j, x⟫_ℝ) • eigB j⟫_ℝ =
      (1 - α * hHerm.eigenvalues i) * ⟪eigB i, x⟫_ℝ := by
    rw [inner_sum, Finset.sum_eq_single i]
    · simp [real_inner_smul_right]
    · intro j _ hji
      simp [real_inner_smul_right, Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner_i, mul_pow]

/-- Symmetric positive semidefinite contraction: let `A ∈ ℝ^{d × d}` be symmetric and positive
semidefinite, and let `0 ≤ α` satisfy `α * ev_i ≤ 2` for all eigenvalues `ev_i` of `A` (in
particular for `0 ≤ α ≤ 2 / max λ(A)`). Then `‖(I_d - α A) x‖ ≤ ‖x‖` for all `x`. -/
theorem symm_posSemidef_sub_mul_contraction {A : Matrix (Fin d) (Fin d) ℝ}
    (hApsd : A.PosSemidef) {α : ℝ} (hα0 : 0 ≤ α)
    (hα_eig : ∀ i : Fin d, α * hApsd.isHermitian.eigenvalues i ≤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - α • (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x)‖ ≤ ‖x‖ := by
  let hHerm := hApsd.isHermitian
  let eigB := hHerm.eigenvectorBasis
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_sub_smul_mulVec_eq hHerm α x,
    ← eigB.sum_sq_inner_right x]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hev_nn : 0 ≤ hHerm.eigenvalues i := hApsd.eigenvalues_nonneg i
  have h1 : -1 ≤ 1 - α * hHerm.eigenvalues i := by linarith [hα_eig i]
  have h2 : 1 - α * hHerm.eigenvalues i ≤ 1 := by linarith [mul_nonneg hα0 hev_nn]
  have hsq : (1 - α * hHerm.eigenvalues i) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ⟪eigB i, x⟫_ℝ]

/-- Equality characterization for symmetric PSD matrices: for a symmetric positive semidefinite
matrix `A ∈ ℝ^{d × d}` and `α > 0` with `α * ev_i < 2` for every eigenvalue `ev_i` of `A`,
`‖(I_d - α A) x‖ = ‖x‖` if and only if `A *ᵥ x = 0`. -/
theorem symm_posSemidef_sub_mul_eq_iff {A : Matrix (Fin d) (Fin d) ℝ}
    (hApsd : A.PosSemidef) {α : ℝ} (hα0 : 0 < α)
    (hα_eig : ∀ i : Fin d, α * hApsd.isHermitian.eigenvalues i < 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - α • (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x)‖ = ‖x‖ ↔ A *ᵥ x = 0 := by
  let hHerm := hApsd.isHermitian
  let eigB := hHerm.eigenvectorBasis
  constructor
  · intro heq
    have hsq_eq : ‖x - α • (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [heq]
    rw [norm_sq_sub_smul_mulVec_eq hHerm α x, ← eigB.sum_sq_inner_right x] at hsq_eq
    have hdiff0 : ∑ i : Fin d,
        (1 - (1 - α * hHerm.eigenvalues i) ^ 2) * ⟪eigB i, x⟫_ℝ ^ 2 = 0 := by
      dsimp only [eigB]
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
      rw [hsq_eq, sub_self]
    have hterm_nn : ∀ i : Fin d,
        0 ≤ (1 - (1 - α * hHerm.eigenvalues i) ^ 2) * ⟪eigB i, x⟫_ℝ ^ 2 := by
      intro i
      have hev_nn : 0 ≤ hHerm.eigenvalues i := hApsd.eigenvalues_nonneg i
      have h1 : 0 ≤ 2 - α * hHerm.eigenvalues i := by linarith [hα_eig i]
      have h2 : 0 ≤ α * hHerm.eigenvalues i := mul_nonneg hα0.le hev_nn
      have h3 : 0 ≤ 1 - (1 - α * hHerm.eigenvalues i) ^ 2 := by
        nlinarith [show 1 - (1 - α * hHerm.eigenvalues i) ^ 2 =
          α * hHerm.eigenvalues i * (2 - α * hHerm.eigenvalues i) by ring]
      exact mul_nonneg h3 (sq_nonneg _)
    have hzero_term : ∀ i : Fin d, hHerm.eigenvalues i * ⟪eigB i, x⟫_ℝ = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hdiff0 i
        (Finset.mem_univ i)
      have hfac : (1 - (1 - α * hHerm.eigenvalues i) ^ 2) =
          α * (2 - α * hHerm.eigenvalues i) * hHerm.eigenvalues i := by ring
      rw [hfac] at hi
      have hpos : 0 < α * (2 - α * hHerm.eigenvalues i) :=
        mul_pos hα0 (sub_pos.mpr (hα_eig i))
      rcases mul_eq_zero.mp hi with hA | hx0
      · have hev0 : hHerm.eigenvalues i = 0 := (mul_eq_zero.mp hA).resolve_left hpos.ne'
        rw [hev0, zero_mul]
      · rw [sq_eq_zero_iff.mp hx0, mul_zero]
    have hAx_vec : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) = 0 := by
      have hx_eq : x = ∑ i : Fin d, ⟪eigB i, x⟫_ℝ • eigB i := (eigB.sum_repr' x).symm
      have hlin : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) =
          Matrix.toEuclideanLin A x := rfl
      rw [hlin]
      calc Matrix.toEuclideanLin A x
          = ∑ i : Fin d, ⟪eigB i, x⟫_ℝ • Matrix.toEuclideanLin A (eigB i) := by
              conv_lhs => rw [hx_eq]; simp [map_sum, map_smul]
        _ = ∑ i : Fin d, (hHerm.eigenvalues i * ⟪eigB i, x⟫_ℝ) • eigB i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have heig : Matrix.toEuclideanLin A (eigB i) = (hHerm.eigenvalues i) • eigB i := by
                ext m
                simpa [eigB] using congrFun (hHerm.mulVec_eigenvectorBasis i) m
              rw [heig, smul_smul, mul_comm]
        _ = 0 := by simp [hzero_term]
    exact congrArg (EuclideanSpace.equiv (Fin d) ℝ) hAx_vec
  · intro hAx
    have hsym : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) = 0 := by
      ext i
      exact congrFun hAx i
    rw [hsym, smul_zero, sub_zero]

/-- Smoothness constant $L_k = \max \lambda(A_k)$ for a symmetric PSD quadratic matrix
$A_k \in \mathbb{R}^{d \times d}$ (with `0` when $d = 0$). -/
noncomputable def quadHessianMaxEig (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) : ℝ :=
  if hd : 0 < d then
    Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.isHermitian.eigenvalues
  else 0

/-- Definitional unfolding of `quadHessianMaxEig`. -/
theorem quadHessianMaxEig_def (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) :
    quadHessianMaxEig A hA =
      if hd : 0 < d then
        Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hA.isHermitian.eigenvalues
      else 0 := rfl

/-- Nonnegativity of `quadHessianMaxEig` for a PSD matrix. -/
theorem quadHessianMaxEig_nonneg {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) :
    0 ≤ quadHessianMaxEig A hA := by
  rw [quadHessianMaxEig_def]
  split_ifs with hd
  · exact le_trans (hA.eigenvalues_nonneg ⟨0, hd⟩)
      (Finset.le_sup' hA.isHermitian.eigenvalues (Finset.mem_univ ⟨0, hd⟩))
  · exact le_rfl

/-- Every eigenvalue of `A` is bounded above by `quadHessianMaxEig A hA`. -/
theorem eigenvalue_le_quadHessianMaxEig {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (i : Fin d) : hA.isHermitian.eigenvalues i ≤ quadHessianMaxEig A hA := by
  rw [quadHessianMaxEig_def]
  split_ifs with hd
  · exact Finset.le_sup' hA.isHermitian.eigenvalues (Finset.mem_univ i)
  · exact absurd (Fin.pos i) hd

/-- Step-size upper bound $\alpha_0 = \min_{1 \le k \le n} \frac{2 n \pi_k}{L_k + \epsilon}$
for convex quadratic local costs, where $L_k = \max \lambda(A_k)$. -/
noncomputable def quadStepBound {n : ℕ} [NeZero n] (π : Fin n → ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k, (A k).PosSemidef) (ε : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun k ↦ 2 * ((n : ℝ) * π k) / (quadHessianMaxEig (A k) (hA k) + ε))

/-- Definitional unfolding of `quadStepBound`. -/
theorem quadStepBound_def {n : ℕ} [NeZero n] (π : Fin n → ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k, (A k).PosSemidef) (ε : ℝ) :
    quadStepBound π A hA ε =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ 2 * ((n : ℝ) * π k) / (quadHessianMaxEig (A k) (hA k) + ε)) := rfl

/-- Strict positivity of `quadStepBound` when `π > 0` and `ε > 0`. -/
theorem quadStepBound_pos {n : ℕ} [NeZero n] {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ k, (A k).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) :
    0 < quadStepBound π A hA ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [quadStepBound_def]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦
    div_pos (mul_pos two_pos (mul_pos hn_pos (hπ k)))
      (add_pos_of_nonneg_of_pos (quadHessianMaxEig_nonneg (hA k)) hε)

/-- Gradient field $\nabla f_k(x) = A_k x + b_k$ of the quadratic local cost. -/
noncomputable def quadGrad (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) + b

/-- Definitional unfolding of `quadGrad`. -/
theorem quadGrad_def (A : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    quadGrad A b x = (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x) + b := rfl

/-- Evaluation of `quadGrad` at zero. -/
@[simp, grind =]
theorem quadGrad_zero (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    quadGrad A b 0 = b := by
  simp [quadGrad_def]

/-- Convex quadratic local cost
$f_k(x) = \frac{1}{2} \langle x, A_k x \rangle + \langle b_k, x \rangle$. -/
noncomputable def quadCost (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x)⟫_ℝ + ⟪b, x⟫_ℝ

/-- Definitional unfolding of `quadCost`. -/
theorem quadCost_def (A : Matrix (Fin d) (Fin d) ℝ) (b x : EuclideanSpace ℝ (Fin d)) :
    quadCost A b x =
      (1 / 2 : ℝ) * ⟪x, (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ x)⟫_ℝ + ⟪b, x⟫_ℝ := rfl

/-- Evaluation of `quadCost` at zero. -/
@[simp, grind =]
theorem quadCost_zero (A : Matrix (Fin d) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin d)) :
    quadCost A b 0 = 0 := by
  simp [quadCost_def]

/-- The Fréchet derivative of `quadCost A b` at `x` is `innerSL ℝ (quadGrad A b x)` when `A` is
symmetric. -/
theorem hasFDerivAt_quadCost {A : Matrix (Fin d) (Fin d) ℝ} (hAsymm : A.IsSymm)
    (b x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quadCost A b) (innerSL ℝ (quadGrad A b x)) x := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL_apply : ∀ y, L y = (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ y) := fun _ ↦ rfl
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin d), ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := by
    intro u v
    simp only [hL_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm.eq,
      dotProduct_comm]
  have hquad :=
    ((innerSL ℝ).hasFDerivAt_of_bilinear (hasFDerivAt_id x) L.hasFDerivAt).const_mul (1 / 2 : ℝ)
  have hlin : HasFDerivAt (fun y ↦ ⟪b, y⟫_ℝ) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  have hcomb : HasFDerivAt (quadCost A b) _ x := hquad.add hlin
  refine hcomb.congr_fderiv ?_
  ext v
  change (1 / 2 : ℝ) * (⟪x, L v⟫_ℝ + ⟪v, L x⟫_ℝ) + ⟪b, v⟫_ℝ = ⟪L x + b, v⟫_ℝ
  rw [inner_add_left, hsym x v, real_inner_comm v (L x)]
  ring

/-- Every symmetric PSD quadratic cost `quadCost A b` is convex and
`(quadHessianMaxEig A hA)`-smooth with gradient `quadGrad A b`. -/
theorem convexOn_and_hasLipschitzGrad_quadCost {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (quadCost A b) ∧
      TauCeti.HasLipschitzGrad (quadHessianMaxEig A hA) (quadCost A b) (quadGrad A b) := by
  have hAsymm : A.IsSymm := hA.isHermitian
  have hder : ∀ x, HasFDerivAt (quadCost A b) (innerSL ℝ (quadGrad A b x)) x :=
    fun x ↦ hasFDerivAt_quadCost hAsymm b x
  have hconv : ConvexOn ℝ Set.univ (quadCost A b) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
    let L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ z)
    have hL_add : ∀ u v, L (u + v) = L u + L v := fun u v ↦ by
      ext k; simp [L, Matrix.mulVec_add]
    have hL_sub : ∀ u v, L (u - v) = L u - L v := fun u v ↦ by
      ext k; simp [L, Matrix.mulVec_sub]
    have hL_smul : ∀ (c : ℝ) u, L (c • u) = c • L u := fun c u ↦ by
      ext k
      change (A *ᵥ (c • u.ofLp)) k = c * (A *ᵥ u.ofLp) k
      rw [Matrix.mulVec_smul]
      rfl
    have hL_sym : ∀ u v, ⟪u, L v⟫_ℝ = ⟪L u, v⟫_ℝ := fun u v ↦ by
      simp only [L, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (A *ᵥ v.ofLp) ⬝ᵥ u.ofLp = v.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm.eq,
        dotProduct_comm]
    have hquad_id : a * quadCost A b x + b' * quadCost A b y - quadCost A b (a • x + b' • y) =
        (1 / 2 : ℝ) * a * b' * ⟪x - y, L (x - y)⟫_ℝ := by
      change a * ((1 / 2 : ℝ) * ⟪x, L x⟫_ℝ + ⟪b, x⟫_ℝ) +
          b' * ((1 / 2 : ℝ) * ⟪y, L y⟫_ℝ + ⟪b, y⟫_ℝ) -
          ((1 / 2 : ℝ) * ⟪a • x + b' • y, L (a • x + b' • y)⟫_ℝ + ⟪b, a • x + b' • y⟫_ℝ) =
        (1 / 2 : ℝ) * a * b' * ⟪x - y, L (x - y)⟫_ℝ
      rw [hL_add, hL_smul, hL_smul, hL_sub]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_sub_right, conj_trivial]
      have hxy : ⟪y, L x⟫_ℝ = ⟪x, L y⟫_ℝ := by
        rw [hL_sym y x, real_inner_comm]
      have hb_eq : b' = 1 - a := by linarith
      rw [hxy, hb_eq]
      ring
    have hpsd : 0 ≤ ⟪x - y, L (x - y)⟫_ℝ := by
      simp only [L, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [show ((EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ (x - y).ofLp)).ofLp ⬝ᵥ
          (x - y).ofLp = (x - y).ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp) from dotProduct_comm _ _]
      exact hA.dotProduct_mulVec_nonneg (x - y).ofLp
    have hdiff_nn : 0 ≤ a * quadCost A b x + b' * quadCost A b y - quadCost A b (a • x + b' • y) :=
      hquad_id ▸ mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) hb') hpsd
    simpa [smul_eq_mul] using sub_nonneg.mp hdiff_nn
  have hlip : ∀ x y, ‖quadGrad A b x - quadGrad A b y‖ ≤ quadHessianMaxEig A hA * ‖x - y‖ := by
    intro x y
    have hdiff : quadGrad A b x - quadGrad A b y =
        (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ (x - y)) := by
      simp only [quadGrad_def, add_sub_add_right_eq_sub]
      ext k
      simp [Matrix.mulVec_sub]
    rw [hdiff]
    let hHerm := hA.isHermitian
    let basis := hHerm.eigenvectorBasis
    rw [← sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (quadHessianMaxEig_nonneg hA) (norm_nonneg _)), mul_pow]
    have hlin : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ (x - y)) =
        ∑ i : Fin d, (hHerm.eigenvalues i * ⟪basis i, x - y⟫_ℝ) • basis i := by
      have hx_eq : x - y = ∑ i : Fin d, ⟪basis i, x - y⟫_ℝ • basis i :=
        (basis.sum_repr' (x - y)).symm
      have h1 : (EuclideanSpace.equiv (Fin d) ℝ).symm (A *ᵥ (x - y)) =
          Matrix.toEuclideanLin A (x - y) := rfl
      rw [h1]
      conv_lhs => rw [hx_eq]; simp [map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heig : Matrix.toEuclideanLin A (basis i) = (hHerm.eigenvalues i) • basis i := by
        ext m
        simpa [basis] using congrFun (hHerm.mulVec_eigenvectorBasis i) m
      rw [heig, smul_smul, mul_comm]
    rw [hlin, ← basis.sum_sq_inner_right, ← basis.sum_sq_inner_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinner_i : ⟪basis i,
        ∑ j : Fin d, (hHerm.eigenvalues j * ⟪basis j, x - y⟫_ℝ) • basis j⟫_ℝ =
        hHerm.eigenvalues i * ⟪basis i, x - y⟫_ℝ := by
      rw [inner_sum, Finset.sum_eq_single i]
      · simp [real_inner_smul_right]
      · intro j _ hji
        simp [real_inner_smul_right, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hinner_i, mul_pow]
    have hev_nn : 0 ≤ hHerm.eigenvalues i := hA.eigenvalues_nonneg i
    have hev_le : hHerm.eigenvalues i ≤ quadHessianMaxEig A hA :=
      eigenvalue_le_quadHessianMaxEig hA i
    have hev_sq : hHerm.eigenvalues i ^ 2 ≤ quadHessianMaxEig A hA ^ 2 :=
      pow_le_pow_left₀ hev_nn hev_le 2
    exact mul_le_mul_of_nonneg_right hev_sq (sq_nonneg _)
  exact ⟨hconv, ⟨quadHessianMaxEig_nonneg hA, hder, hlip⟩⟩

/-- Strong convexity of the average quadratic cost `(n⁻¹) ∑ k quadCost (A k) (b k)` implies
positive definiteness of the aggregate Hessian `∑ k, A k`. -/
theorem sum_posDef_of_strongConvexOn_quadCost {n : ℕ} [NeZero n]
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hAsymm : ∀ k, (A k).IsSymm)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x)) :
    (∑ k : Fin n, A k).PosDef := by
  have hHerm : (∑ k : Fin n, A k).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, star_trivial]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact congrFun (congrFun (hAsymm k).eq i) j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let fAvg : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) z
  let gAvg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ((n : ℝ)⁻¹) • ∑ k : Fin n, quadGrad (A k) (b k) z
  have hder : ∀ z, HasFDerivAt fAvg (innerSL ℝ (gAvg z)) z := by
    intro z
    have hsum_der : HasFDerivAt (fun y ↦ ∑ k : Fin n, quadCost (A k) (b k) y)
        (∑ k : Fin n, innerSL ℝ (quadGrad (A k) (b k) z)) z :=
      HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_quadCost (hAsymm k) (b k) z
    refine (hsum_der.const_mul ((n : ℝ)⁻¹)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, innerSL_apply_apply, gAvg, smul_eq_mul, inner_smul_left,
      sum_inner, RCLike.conj_to_real]
  let u : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm x
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hx
    ext k
    exact congrFun (congrArg (fun v ↦ v.ofLp) hu0) k
  have hsc := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf_sc hder u 0
  have hterm : ∀ k : Fin n, quadGrad (A k) (b k) u - quadGrad (A k) (b k) 0 =
      (EuclideanSpace.equiv (Fin d) ℝ).symm (A k *ᵥ x) := fun k ↦ by
    ext m
    simp [quadGrad_def, u]
  have hg_diff : gAvg u - gAvg 0 =
      ((n : ℝ)⁻¹) • (EuclideanSpace.equiv (Fin d) ℝ).symm ((∑ k : Fin n, A k) *ᵥ x) := by
    calc gAvg u - gAvg 0
        = ((n : ℝ)⁻¹) • ∑ k : Fin n, (quadGrad (A k) (b k) u - quadGrad (A k) (b k) 0) := by
          simp only [gAvg, ← smul_sub, ← Finset.sum_sub_distrib]
      _ = ((n : ℝ)⁻¹) • ∑ k : Fin n, (EuclideanSpace.equiv (Fin d) ℝ).symm (A k *ᵥ x) := by
          simp_rw [hterm]
      _ = ((n : ℝ)⁻¹) • (EuclideanSpace.equiv (Fin d) ℝ).symm ((∑ k : Fin n, A k) *ᵥ x) := by
          congr 1
          ext m
          change (∑ k : Fin n, (EuclideanSpace.equiv (Fin d) ℝ).symm (A k *ᵥ x)).ofLp m =
            ((∑ k : Fin n, A k) *ᵥ x) m
          rw [Matrix.sum_mulVec]
          simp [Finset.sum_apply]
  rw [sub_zero, hg_diff, real_inner_smul_left] at hsc
  have hdot_eq : ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm ((∑ k : Fin n, A k) *ᵥ x), u⟫_ℝ =
      star x ⬝ᵥ ((∑ k : Fin n, A k) *ᵥ x) := by
    simp only [u, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rfl
  rw [hdot_eq] at hsc
  have hpos_lhs : 0 < μ * ‖u‖ ^ 2 := mul_pos hμ (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))
  have hpos_scaled : 0 < (n : ℝ)⁻¹ * (star x ⬝ᵥ (∑ k : Fin n, A k) *ᵥ x) := hpos_lhs.trans_le hsc
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hn_pos)).mp hpos_scaled

/-- Average smoothness of convex quadratic costs:
`fAvg(x) = (n⁻¹) ∑ k quadCost (A k) (b k) x` has `Lbar`-Lipschitz gradient
`gAvg(x) = (n⁻¹) • ∑ k quadGrad (A k) (b k) x`, where
`Lbar = (n⁻¹) * ∑ k, quadHessianMaxEig (A k) (hA k)`. -/
theorem hasLipschitzGrad_avg_quadCost {n : ℕ} [NeZero n]
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad
      (((n : ℝ)⁻¹) * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k))
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x)
      (fun x ↦ ((n : ℝ)⁻¹) • ∑ k : Fin n, quadGrad (A k) (b k) x) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsm_k : ∀ k, TauCeti.HasLipschitzGrad (quadHessianMaxEig (A k) (hA k))
      (quadCost (A k) (b k)) (quadGrad (A k) (b k)) :=
    fun k ↦ (convexOn_and_hasLipschitzGrad_quadCost (hA k) (b k)).2
  refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le)
    (Finset.sum_nonneg fun k _ ↦ quadHessianMaxEig_nonneg (hA k)), fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum_der : HasFDerivAt (fun z ↦ ∑ k : Fin n, quadCost (A k) (b k) z)
        (∑ k : Fin n, innerSL ℝ (quadGrad (A k) (b k) x)) x :=
      HasFDerivAt.fun_sum fun k _ ↦ (hsm_k k).hasFDerivAt x
    refine (hsum_der.const_mul ((n : ℝ)⁻¹)).congr_fderiv ?_
    ext v
    simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, inner_smul_left, sum_inner,
      RCLike.conj_to_real]
  · calc ‖((n : ℝ)⁻¹) • ∑ k : Fin n, quadGrad (A k) (b k) x -
          ((n : ℝ)⁻¹) • ∑ k : Fin n, quadGrad (A k) (b k) y‖
        = (n : ℝ)⁻¹ * ‖∑ k : Fin n, (quadGrad (A k) (b k) x - quadGrad (A k) (b k) y)‖ := by
            rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, ‖quadGrad (A k) (b k) x - quadGrad (A k) (b k) y‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k) * ‖x - y‖ := by
            gcongr with k _
            exact (hsm_k k).lipschitz x y
      _ = (((n : ℝ)⁻¹) * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)) * ‖x - y‖ := by
            rw [← Finset.sum_mul]
            ring

/-- $O(1/L)$ lower bound for `quadStepBound`: when `πmin ≤ π k` (`0 < πmin`),
`quadHessianMaxEig (A k) (hA k) ≤ Lmax`, and `0 < ε`, we have
`2 * (n * πmin) / (Lmax + ε) ≤ quadStepBound π A hA ε`. -/
theorem quadStepBound_ge_div_L {n : ℕ} [NeZero n] {π : Fin n → ℝ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    {πmin Lmax ε : ℝ} (hπmin : 0 < πmin) (hπ_ge : ∀ k, πmin ≤ π k)
    (hL_le : ∀ k, quadHessianMaxEig (A k) (hA k) ≤ Lmax)
    (hε : 0 < ε) :
    2 * ((n : ℝ) * πmin) / (Lmax + ε) ≤ quadStepBound π A hA ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [quadStepBound_def, Finset.le_inf'_iff]
  intro k _
  have hnum_le : 2 * ((n : ℝ) * πmin) ≤ 2 * ((n : ℝ) * π k) := by
    gcongr; exact hπ_ge k
  have hnum_nn : 0 ≤ 2 * ((n : ℝ) * π k) :=
    mul_nonneg two_pos.le (mul_nonneg hn_pos.le (hπmin.le.trans (hπ_ge k)))
  have hden_pos : 0 < quadHessianMaxEig (A k) (hA k) + ε :=
    add_pos_of_nonneg_of_pos (quadHessianMaxEig_nonneg (hA k)) hε
  have hden_le : quadHessianMaxEig (A k) (hA k) + ε ≤ Lmax + ε := by linarith [hL_le k]
  exact div_le_div₀ hnum_nn hnum_le hden_pos hden_le

/-- Aggregate step-size bound for Case 2 when `2 ≤ n`: whenever `∑ k, π k = 1`, `ε > 0`,
`fAvg` is `μ`-strongly convex (`μ > 0`), and `α ≤ quadStepBound π A hA ε`, we automatically obtain
`α / n ≤ 2 / (μ + Lbar)` where `Lbar = (n⁻¹) ∑ k quadHessianMaxEig (A k) (hA k)`. -/
theorem quadStepBound_div_n_le_avg {n : ℕ} [NeZero n] [NeZero d]
    {π : Fin n → ℝ} (hsum : ∑ k : Fin n, π k = 1)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) (hn2 : 2 ≤ n)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    {α : ℝ} (hα : α ≤ quadStepBound π A hA ε) :
    α / (n : ℝ) ≤
      2 / (μ + ((n : ℝ)⁻¹) * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let Lbar : ℝ := ((n : ℝ)⁻¹) * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k)
  have havg_sm := hasLipschitzGrad_avg_quadCost hA b
  have hμ_le_Lbar : μ ≤ Lbar := hf_sc.le_of_hasLipschitzGrad havg_sm
  have hLbar_pos : 0 < Lbar := hμ.trans_le hμ_le_Lbar
  by_cases hα0 : α ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hα0 hn_pos.le).trans
      (div_nonneg zero_le_two (add_pos hμ hLbar_pos).le)
  · have hα_pos : 0 < α := lt_of_not_ge hα0
    have hk_bd : ∀ k : Fin n, α * quadHessianMaxEig (A k) (hA k) ≤ 2 * ((n : ℝ) * π k) := by
      intro k
      rw [quadStepBound_def] at hα
      have hk := hα.trans (Finset.inf'_le
        (fun j ↦ 2 * ((n : ℝ) * π j) / (quadHessianMaxEig (A j) (hA j) + ε)) (Finset.mem_univ k))
      have hden_pos : 0 < quadHessianMaxEig (A k) (hA k) + ε :=
        add_pos_of_nonneg_of_pos (quadHessianMaxEig_nonneg (hA k)) hε
      have hmul := (le_div_iff₀ hden_pos).mp hk
      nlinarith
    have hsum_le : α * Lbar ≤ 2 := by
      have h1 : α * ∑ k : Fin n, quadHessianMaxEig (A k) (hA k) ≤ 2 * (n : ℝ) := by
        rw [Finset.mul_sum]
        calc ∑ k : Fin n, α * quadHessianMaxEig (A k) (hA k)
            ≤ ∑ k : Fin n, 2 * ((n : ℝ) * π k) := Finset.sum_le_sum fun k _ ↦ hk_bd k
          _ = 2 * (n : ℝ) * ∑ k : Fin n, π k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 2 * (n : ℝ) := by rw [hsum, mul_one]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
      refine h2.trans_eq' ?_ |>.trans (by field_simp [hn_pos.ne']; rfl)
      dsimp only [Lbar]
      ring
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hmul_le : α * (μ + Lbar) ≤ 2 * (n : ℝ) := by
      have hsum_bd : μ + Lbar ≤ 2 * Lbar := by linarith
      have h1 : α * (μ + Lbar) ≤ α * (2 * Lbar) := mul_le_mul_of_nonneg_left hsum_bd hα_pos.le
      have h2 : α * (2 * Lbar) = 2 * (α * Lbar) := by ring
      nlinarith
    rw [div_le_div_iff₀ hn_pos (add_pos hμ hLbar_pos)]
    exact hmul_le

end QuadraticLemmas

end Papers.arxiv_2407_13564
