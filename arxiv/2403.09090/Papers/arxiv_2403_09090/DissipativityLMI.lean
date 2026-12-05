module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Zheng, Nicolas Loizou, Pengcheng
   You, Enrique Mallada, "Dissipative Gradient Descent Ascent Method: A Control Theory Inspired
   Algorithm for Min-max Optimization", arXiv:2403.09090, https://arxiv.org/abs/2403.09090.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09090.StronglyMonotone

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Section 5.2 Quadratic Problem and Appendix C Dissipativity LMI Theorem

Formalization of the Section 5.2 strongly convex–strongly concave quadratic min-max problem
(`eq: Numerical Str`) and the Appendix C dissipativity Linear Matrix Inequality framework
(`thm: Dissipative`, Hu–Lessard 2017 Theorem 2) of Zheng, Loizou, You, and Mallada
(`arXiv:2403.09090`).

## Main declarations

- **Section 5.2 quadratic problem & intended-domain witnesses**: `scscQuadObj`, `scscQuadGradX`,
  `scscQuadGradY`, `isStronglyConvexConcaveSmooth_scscQuadObj`, `scscQuadObj_twoDim_witness`,
  `scscQuadObj_twoDim_dgda_witness`.
- **Appendix C dissipativity LMI theorem (Theorem 3)**: `quadStorage`,
  `quadStorage_nonneg_of_posSemidef`, `dissipativityLmiMat`, `dissipativity_lmi_step`,
  `dissipativity_lmi_linear_rate`.

## Source correspondence

- Section 5.2: `scscQuadObj`, `scscQuadGradX`, `scscQuadGradY`,
  `isStronglyConvexConcaveSmooth_scscQuadObj`, `scscQuadObj_twoDim_witness`,
  `scscQuadObj_twoDim_dgda_witness`.
- Theorem 3 (`\label{thm: Dissipative}`, Hu–Lessard 2017 Theorem 2) and `\label{eq: Dis LMI}`:
  `quadStorage`, `quadStorage_nonneg_of_posSemidef`, `dissipativityLmiMat`,
  `dissipativity_lmi_step`, `dissipativity_lmi_linear_rate`.
-/

public section

open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2403_09090

section Section5QuadraticWitness

variable {m n : ℕ}

/-- **Section 5.2 quadratic min-max problem**:
`f(x, y) = (1/2) ⟪x, A x⟫ - (1/2) ⟪y, B y⟫ + ⟪x, C y⟫`
for symmetric matrices `A ∈ ℝ^{n×n}`, `B ∈ ℝ^{m×m}`, and coupling matrix `C ∈ ℝ^{n×m}`. -/
noncomputable def scscQuadObj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - (1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ +
    ⟪x, C.toEuclideanLin y⟫_ℝ

/-- Definitional unfolding of `scscQuadObj`. -/
theorem scscQuadObj_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scscQuadObj A B C x y =
      (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ - (1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ +
        ⟪x, C.toEuclideanLin y⟫_ℝ := by
  unfold scscQuadObj; rfl

/-- Primal gradient `∇_x f(x, y) = A x + C y` of `scscQuadObj`. -/
noncomputable def scscQuadGradX (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin x + C.toEuclideanLin y

/-- Definitional unfolding of `scscQuadGradX`. -/
theorem scscQuadGradX_def (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scscQuadGradX A C x y = A.toEuclideanLin x + C.toEuclideanLin y := by
  unfold scscQuadGradX; rfl

/-- Evaluation of `scscQuadGradX`. -/
@[simp]
theorem scscQuadGradX_apply (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scscQuadGradX A C x y = A.toEuclideanLin x + C.toEuclideanLin y := by
  unfold scscQuadGradX; rfl

/-- Dual gradient `∇_y f(x, y) = -B y + Cᵀ x` of `scscQuadObj`. -/
noncomputable def scscQuadGradY (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -B.toEuclideanLin y + C.transpose.toEuclideanLin x

/-- Definitional unfolding of `scscQuadGradY`. -/
theorem scscQuadGradY_def (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scscQuadGradY B C x y = -B.toEuclideanLin y + C.transpose.toEuclideanLin x := by
  unfold scscQuadGradY; rfl

/-- Evaluation of `scscQuadGradY`. -/
@[simp]
theorem scscQuadGradY_apply (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    scscQuadGradY B C x y = -B.toEuclideanLin y + C.transpose.toEuclideanLin x := by
  unfold scscQuadGradY; rfl

private lemma inner_symm_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u v : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin u, v⟫_ℝ := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  conv_rhs => rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.isSymm.eq, dotProduct_comm]

private lemma inner_toEuclideanLin_mul_self_le {k₁ k₂ : Type*} [Fintype k₁]
    [Fintype k₂] [DecidableEq k₂] (M : Matrix k₁ k₂ ℝ) (v : EuclideanSpace ℝ k₂) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  classical
  exact Matrix.l2_opNorm_mulVec M v

private lemma strongConvexOn_quad_add_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ : ℝ} (hM : M.IsHermitian) (hμM : μ • (1 : Matrix ι ι ℝ) ≤ M)
    (b : EuclideanSpace ℝ ι) :
    StrongConvexOn Set.univ μ
      (fun v ↦ (1 / 2 : ℝ) * ⟪v, M.toEuclideanLin v⟫_ℝ + ⟪b, v⟫_ℝ) := by
  rw [strongConvex_firstOrder_iff
    (f := fun v ↦ (1 / 2 : ℝ) * ⟪v, M.toEuclideanLin v⟫_ℝ + ⟪b, v⟫_ℝ)
    (g := fun v ↦ M.toEuclideanLin v + b) (fun v ↦ by
      let Mclm := Matrix.toEuclideanCLM (𝕜 := ℝ) M
      have h1 := ((hasFDerivAt_id v).inner ℝ Mclm.hasFDerivAt).const_mul (1 / 2 : ℝ)
      have h2 := (innerSL ℝ b).hasFDerivAt (x := v)
      have hsum := h1.add h2
      have heq_f : (fun v' ↦ (1 / 2 : ℝ) * ⟪v', M.toEuclideanLin v'⟫_ℝ + ⟪b, v'⟫_ℝ) =
          fun v' ↦ (1 / 2 : ℝ) * ⟪id v', Mclm v'⟫_ℝ + (innerSL ℝ b) v' := by
        ext v'; simp [Mclm, Matrix.toEuclideanCLM_apply]
      have heq_d : innerSL ℝ (M.toEuclideanLin v + b) =
          (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id v, Mclm v)).comp
            ((ContinuousLinearMap.id ℝ _).prod Mclm)) + innerSL ℝ b := by
        ext d
        have hsymm := inner_symm_toEuclideanLin hM v d
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
          smul_eq_mul, Mclm, Matrix.toEuclideanCLM_apply, inner_add_left, id_eq]
        rw [hsymm, real_inner_comm d (M.toEuclideanLin v)]; ring
      rw [heq_f, heq_d]
      exact hsum)]
  intro w w'
  have hpsd : (M - μ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hμM
  have hnn : 0 ≤ ⟪w - w', (M - μ • (1 : Matrix ι ι ℝ)).toEuclideanLin (w - w')⟫_ℝ := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (w - w').ofLp
  have hsub_lin : (M - μ • (1 : Matrix ι ι ℝ)).toEuclideanLin (w - w') =
      M.toEuclideanLin (w - w') - μ • (w - w') := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  rw [hsub_lin, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hnn
  have hexp : ⟪w, M.toEuclideanLin w⟫_ℝ - ⟪w', M.toEuclideanLin w'⟫_ℝ -
      (2 * ⟪M.toEuclideanLin w', w⟫_ℝ - 2 * ⟪M.toEuclideanLin w', w'⟫_ℝ) =
      ⟪w - w', M.toEuclideanLin (w - w')⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    have hcomm : ⟪w', M.toEuclideanLin w⟫_ℝ = ⟪M.toEuclideanLin w', w⟫_ℝ :=
      inner_symm_toEuclideanLin hM w' w
    have hcomm2 : ⟪w, M.toEuclideanLin w'⟫_ℝ = ⟪M.toEuclideanLin w', w⟫_ℝ := by
      rw [real_inner_comm]
    have hcomm3 : ⟪w', M.toEuclideanLin w'⟫_ℝ = ⟪M.toEuclideanLin w', w'⟫_ℝ :=
      inner_symm_toEuclideanLin hM w' w'
    linarith
  simp only [inner_add_left, inner_sub_right]
  linarith [hnn, hexp]

private lemma strongConvexOn_sub_const {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E' → ℝ} {μ : ℝ} (hf : StrongConvexOn Set.univ μ f) (c : ℝ) :
    StrongConvexOn Set.univ μ (fun z ↦ f z - c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  dsimp only at h ⊢
  calc
    f (a • x + b • y) - c ≤
        (a • f x + b • f y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) - c := sub_le_sub_right h c
    _ = a • (f x - c) + b • (f y - c) - a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
        simp only [smul_eq_mul]
        linear_combination c * hab

private lemma norm_toEuclideanLin_le_of_interval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {μ L_M : ℝ} (hM : M.IsHermitian) (hμ_nn : 0 ≤ μ)
    (hμM : μ • (1 : Matrix ι ι ℝ) ≤ M) (hML : M ≤ L_M • (1 : Matrix ι ι ℝ)) (hLM : 0 ≤ L_M)
    (v : EuclideanSpace ℝ ι) :
    ‖M.toEuclideanLin v‖ ≤ L_M * ‖v‖ := by
  let b := hM.eigenvectorBasis
  let lam := hM.eigenvalues
  have h1_id : ∀ u : EuclideanSpace ℝ ι, (1 : Matrix ι ι ℝ).toEuclideanLin u = u := fun u ↦ by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
  have hlam_bounds : ∀ j : ι, 0 ≤ lam j ∧ lam j ≤ L_M := fun j ↦ by
    have heig : M.toEuclideanLin (b j) = lam j • b j := by
      simp [lam, b, RCLike.ofReal_real_eq_id, id_eq]
    have hpsd1 : (M - μ • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.le_iff.mp hμM
    have hq1 : 0 ≤ ⟪b j, (M - μ • (1 : Matrix ι ι ℝ)).toEuclideanLin (b j)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simpa only [star_trivial] using hpsd1.dotProduct_mulVec_nonneg (b j).ofLp
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_id, heig,
      inner_sub_right, real_inner_smul_right] at hq1
    have hpsd2 : (L_M • (1 : Matrix ι ι ℝ) - M).PosSemidef := Matrix.le_iff.mp hML
    have hq2 : 0 ≤ ⟪b j, (L_M • (1 : Matrix ι ι ℝ) - M).toEuclideanLin (b j)⟫_ℝ := by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
      simpa only [star_trivial] using hpsd2.dotProduct_mulVec_nonneg (b j).ofLp
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1_id, heig,
      inner_sub_right, real_inner_smul_right] at hq2
    have hbj : ⟪b j, b j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [hbj, mul_one, mul_one] at hq1 hq2
    exact ⟨by linarith, by linarith⟩
  have hv_exp : v = ∑ j : ι, ⟪b j, v⟫_ℝ • b j := (b.sum_repr' v).symm
  have hMv_exp : M.toEuclideanLin v = ∑ j : ι, (lam j * ⟪b j, v⟫_ℝ) • b j := by
    conv_lhs => rw [hv_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig : M.toEuclideanLin (b j) = lam j • b j := by
      simp [lam, b, RCLike.ofReal_real_eq_id, id_eq]
    rw [map_smul, heig, smul_smul, mul_comm]
  have horth_sq : ∀ c : ι → ℝ, ‖∑ j : ι, c j • b j‖ ^ 2 = ∑ j : ι, c j ^ 2 := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sum]
    have horth_j : ∀ i : ι, ⟪b j, c i • b i⟫_ℝ = if i = j then c j else 0 := fun i ↦ by
      rw [real_inner_smul_right]
      by_cases hij : i = j
      · subst hij; simp [b.orthonormal.1 i]
      · simp [b.orthonormal.2 (Ne.symm hij), hij]
    simp [horth_j, sq]
  have hMv_sq : ‖M.toEuclideanLin v‖ ^ 2 ≤ (L_M * ‖v‖) ^ 2 := by
    rw [hMv_exp, horth_sq, mul_pow]
    have hv_norm_sq : ‖v‖ ^ 2 = ∑ j : ι, ⟪b j, v⟫_ℝ ^ 2 := by
      conv_lhs => rw [hv_exp, horth_sq]
    rw [hv_norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_pow]
    have hlam_sq : lam j ^ 2 ≤ L_M ^ 2 :=
      pow_le_pow_left₀ (hlam_bounds j).1 (hlam_bounds j).2 2
    exact mul_le_mul_of_nonneg_right hlam_sq (sq_nonneg _)
  have hsqrt := Real.sqrt_le_sqrt hMv_sq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg hLM (norm_nonneg _))] at hsqrt

/-- Whenever `A, B` are Hermitian with `0 ≤ μ • 1 ≤ A ≤ L_A • 1`, `0 ≤ μ • 1 ≤ B ≤ L_B • 1`, and
`‖C‖ ≤ L_C`, `scscQuadObj A B C` satisfies Assumption 1 (`IsStronglyConvexConcaveSmooth`) with
parameters `μ` and `L = max L_A L_B + L_C` (and hence provides a genuine non-degenerate
intended-domain witness for Theorem 2). -/
theorem isStronglyConvexConcaveSmooth_scscQuadObj
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin m) ℝ}
    {C : Matrix (Fin n) (Fin m) ℝ} {μ L_A L_B L_C : ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hμ_nn : 0 ≤ μ)
    (hμA : μ • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ A) (hAL : A ≤ L_A • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hμB : μ • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ B) (hBL : B ≤ L_B • (1 : Matrix (Fin m) (Fin m) ℝ))
    (hCL : ‖C‖ ≤ L_C) (hLA : 0 ≤ L_A) (hLB : 0 ≤ L_B) (hLC : 0 ≤ L_C) :
    IsStronglyConvexConcaveSmooth (scscQuadObj A B C)
      (scscQuadGradX A C) (scscQuadGradY B C) μ (max L_A L_B + L_C) := by
  have hf_left : ∀ x y, HasFDerivAt (fun x' ↦ scscQuadObj A B C x' y)
      (innerSL ℝ (scscQuadGradX A C x y)) x := fun x y ↦ by
    let Aclm := Matrix.toEuclideanCLM (𝕜 := ℝ) A
    have hquad : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * ⟪id x', Aclm x'⟫_ℝ)
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id x, Aclm x)).comp
          ((ContinuousLinearMap.id ℝ _).prod Aclm))) x :=
      ((hasFDerivAt_id x).inner ℝ Aclm.hasFDerivAt).const_mul (1 / 2 : ℝ)
    have hlin : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin n) ↦
        ⟪x', C.toEuclideanLin y⟫_ℝ)
        (innerSL ℝ (C.toEuclideanLin y)) x := by
      have heq : (fun x' : EuclideanSpace ℝ (Fin n) ↦ ⟪x', C.toEuclideanLin y⟫_ℝ) =
          ⇑(innerSL ℝ (C.toEuclideanLin y)) := by
        ext x'; simp [real_inner_comm]
      rw [heq]; exact (innerSL ℝ (C.toEuclideanLin y)).hasFDerivAt
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦
        -((1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ))
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
      hasFDerivAt_const (𝕜 := ℝ) (-((1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ)) x
    have hsum := (hquad.add hconst).add hlin
    have heq_f : (fun x' ↦ scscQuadObj A B C x' y) = fun x' ↦
        ((1 / 2 : ℝ) * ⟪id x', Aclm x'⟫_ℝ + -((1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ)) +
          ⟪x', C.toEuclideanLin y⟫_ℝ := by
      ext x'; simp only [scscQuadObj, Aclm, Matrix.toEuclideanCLM_apply, id_eq]; ring
    have heq_d : innerSL ℝ (scscQuadGradX A C x y) =
        ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id x, Aclm x)).comp
          ((ContinuousLinearMap.id ℝ _).prod Aclm)) + 0) +
          innerSL ℝ (C.toEuclideanLin y) := by
      ext d
      have hsymm := inner_symm_toEuclideanLin hA x d
      simp only [scscQuadGradX, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        innerSL_apply_apply, smul_eq_mul, add_zero, Aclm, Matrix.toEuclideanCLM_apply,
        inner_add_left, id_eq]
      rw [hsymm, real_inner_comm d (A.toEuclideanLin x)]
      ring
    rw [heq_f, heq_d]
    exact hsum
  have hf_right : ∀ x y, HasFDerivAt (fun y' ↦ scscQuadObj A B C x y')
      (innerSL ℝ (scscQuadGradY B C x y)) y := fun x y ↦ by
    let Bclm := Matrix.toEuclideanCLM (𝕜 := ℝ) B
    have hquad : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin m) ↦
        -((1 / 2 : ℝ) * ⟪id y', Bclm y'⟫_ℝ))
        (-((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id y, Bclm y)).comp
          ((ContinuousLinearMap.id ℝ _).prod Bclm)))) y :=
      (((hasFDerivAt_id y).inner ℝ Bclm.hasFDerivAt).const_mul (1 / 2 : ℝ)).neg
    have hlin : HasFDerivAt (fun y' : EuclideanSpace ℝ (Fin m) ↦
        ⟪C.transpose.toEuclideanLin x, y'⟫_ℝ)
        (innerSL ℝ (C.transpose.toEuclideanLin x)) y :=
      (innerSL ℝ (C.transpose.toEuclideanLin x)).hasFDerivAt
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin m) ↦
        (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ)
        (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) y :=
      hasFDerivAt_const (𝕜 := ℝ) ((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ) y
    have hsum := (hconst.add hquad).add hlin
    have heq_f : (fun y' ↦ scscQuadObj A B C x y') = fun y' ↦
        ((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ + -((1 / 2 : ℝ) * ⟪id y', Bclm y'⟫_ℝ)) +
          ⟪C.transpose.toEuclideanLin x, y'⟫_ℝ := by
      ext y'
      have hadj : ⟪x, C.toEuclideanLin y'⟫_ℝ = ⟪C.transpose.toEuclideanLin x, y'⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
      simp only [scscQuadObj, Bclm, Matrix.toEuclideanCLM_apply, hadj, id_eq]; ring
    have heq_d : innerSL ℝ (scscQuadGradY B C x y) =
        (0 + -((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (id y, Bclm y)).comp
          ((ContinuousLinearMap.id ℝ _).prod Bclm)))) +
          innerSL ℝ (C.transpose.toEuclideanLin x) := by
      ext d
      have hsymm := inner_symm_toEuclideanLin hB y d
      simp only [scscQuadGradY, add_apply, neg_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
        smul_eq_mul, zero_add, Bclm, Matrix.toEuclideanCLM_apply, inner_add_left, inner_neg_left,
        id_eq]
      rw [hsymm, real_inner_comm d (B.toEuclideanLin y)]
      ring
    rw [heq_f, heq_d]
    exact hsum
  refine ⟨hf_left, hf_right, fun y ↦ ?_, fun x ↦ ?_, ?_⟩
  · have heq : (fun x ↦ scscQuadObj A B C x y) = fun x ↦
        ((1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪C.toEuclideanLin y, x⟫_ℝ) -
          (1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ := by
      ext x; simp only [scscQuadObj, real_inner_comm (C.toEuclideanLin y) x]; ring
    rw [heq]
    exact strongConvexOn_sub_const (strongConvexOn_quad_add_inner hA hμA (C.toEuclideanLin y)) _
  · rw [Optimization.strongConcaveOn_iff_strongConvexOn_neg]
    have heq : -(fun y ↦ scscQuadObj A B C x y) = fun y ↦
        ((1 / 2 : ℝ) * ⟪y, B.toEuclideanLin y⟫_ℝ + ⟪-C.transpose.toEuclideanLin x, y⟫_ℝ) -
          (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ := by
      ext y
      have hadj : ⟪x, C.toEuclideanLin y⟫_ℝ = ⟪C.transpose.toEuclideanLin x, y⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
      simp only [Pi.neg_apply, scscQuadObj, hadj, inner_neg_left]
      ring
    rw [heq]
    exact strongConvexOn_sub_const
      (strongConvexOn_quad_add_inner hB hμB (-C.transpose.toEuclideanLin x)) _
  · have hCT_norm : ∀ dx : EuclideanSpace ℝ (Fin n),
        ‖C.transpose.toEuclideanLin dx‖ ≤ L_C * ‖dx‖ := fun dx ↦ by
      set w := C.transpose.toEuclideanLin dx
      by_cases hw : w = 0
      · rw [hw, norm_zero]; exact mul_nonneg hLC (norm_nonneg _)
      · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hadj : ⟪w, w⟫_ℝ = ⟪dx, C.toEuclideanLin w⟫_ℝ := by
          dsimp only [w]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply]
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.transpose_transpose]
        have h1 : ‖w‖ ^ 2 ≤ ‖dx‖ * (L_C * ‖w‖) := by
          rw [← real_inner_self_eq_norm_sq, hadj]
          have hcs := real_inner_le_norm dx (C.toEuclideanLin w)
          have hCw := (inner_toEuclideanLin_mul_self_le C w).trans
            (mul_le_mul_of_nonneg_right hCL (norm_nonneg w))
          nlinarith [norm_nonneg dx]
        nlinarith
    rw [isLipschitzOp_def]
    intro z z'
    set dx := z.fst - z'.fst
    set dy := z.snd - z'.snd
    have hFx : (MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z -
        MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z').fst =
        A.toEuclideanLin dx + C.toEuclideanLin dy := by
      change (MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z).fst -
        (MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z').fst = _
      simp only [MonotoneEquation.saddleOperator_fst, scscQuadGradX, dx, dy, map_sub]
      module
    have hFy : (MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z -
        MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z').snd =
        B.toEuclideanLin dy - C.transpose.toEuclideanLin dx := by
      change (MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z).snd -
        (MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z').snd = _
      simp only [MonotoneEquation.saddleOperator_snd, scscQuadGradY, dx, dy, map_sub]
      module
    set L := max L_A L_B
    have hL_nn : 0 ≤ L := le_max_of_le_left hLA
    have hnx : ‖A.toEuclideanLin dx + C.toEuclideanLin dy‖ ≤ L * ‖dx‖ + L_C * ‖dy‖ := by
      have h1 := norm_add_le (A.toEuclideanLin dx) (C.toEuclideanLin dy)
      have h2 := (norm_toEuclideanLin_le_of_interval hA hμ_nn hμA hAL hLA dx).trans
        (mul_le_mul_of_nonneg_right (le_max_left L_A L_B) (norm_nonneg dx))
      have h3 := (inner_toEuclideanLin_mul_self_le C dy).trans
        (mul_le_mul_of_nonneg_right hCL (norm_nonneg dy))
      linarith
    have hny : ‖B.toEuclideanLin dy - C.transpose.toEuclideanLin dx‖ ≤ L * ‖dy‖ + L_C * ‖dx‖ := by
      have h1 := norm_sub_le (B.toEuclideanLin dy) (C.transpose.toEuclideanLin dx)
      have h2 := (norm_toEuclideanLin_le_of_interval hB hμ_nn hμB hBL hLB dy).trans
        (mul_le_mul_of_nonneg_right (le_max_right L_A L_B) (norm_nonneg dy))
      have h3 := hCT_norm dx
      linarith
    have hsq_all : ‖MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z -
        MonotoneEquation.saddleOperator (scscQuadGradX A C) (scscQuadGradY B C) z'‖ ^ 2 ≤
        ((L + L_C) * ‖z - z'‖) ^ 2 := by
      have hz_sub : ‖z - z'‖ ^ 2 = ‖dx‖ ^ 2 + ‖dy‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
      rw [WithLp.prod_norm_sq_eq_of_L2, hFx, hFy, mul_pow, hz_sub]
      set a := ‖dx‖
      set b := ‖dy‖
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      have hsq1 : ‖A.toEuclideanLin dx + C.toEuclideanLin dy‖ ^ 2 ≤ (L * a + L_C * b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnx 2
      have hsq2 : ‖B.toEuclideanLin dy - C.transpose.toEuclideanLin dx‖ ^ 2 ≤
          (L * b + L_C * a) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hny 2
      have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      have hmix : 4 * L * L_C * (a * b) ≤ 2 * L * L_C * (a ^ 2 + b ^ 2) := by
        have hLLC : 0 ≤ 2 * L * L_C := by positivity
        nlinarith
      nlinarith [hsq1, hsq2, hmix]
    have hsqrt := Real.sqrt_le_sqrt hsq_all
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (by linarith) (norm_nonneg _))] at hsqrt

/-- **Intended-domain witness for Assumption 1 (`IsStronglyConvexConcaveSmooth`)**:
the `2 × 2` symmetric quadratic problem with `A = 2 • I`, `B = 3 • I`, `C = I` satisfies
`IsStronglyConvexConcaveSmooth` with `μ = 1` and `L = 4`, and admits `(0, 0)` as a saddle
point. -/
theorem scscQuadObj_twoDim_witness :
    IsStronglyConvexConcaveSmooth
      (scscQuadObj ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (scscQuadGradX ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (scscQuadGradY ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      1 4 ∧
      IsSaddlePoint
        (scscQuadObj ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
        0 0 := by
  have hA : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hB : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hμA : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff]
    have heq : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by module
    rw [heq]
    exact Matrix.PosSemidef.one
  have hAL : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := le_rfl
  have hμB : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff]
    have heq : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by module
    rw [heq]
    exact Matrix.PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 2)
  have hBL : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := le_rfl
  have hCL : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by simp
  have hf0 := isStronglyConvexConcaveSmooth_scscQuadObj hA hB zero_le_one hμA hAL hμB hBL hCL
    (by norm_num) (by norm_num) (by norm_num)
  have hf : IsStronglyConvexConcaveSmooth
      (scscQuadObj ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (scscQuadGradX ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (scscQuadGradY ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Matrix (Fin 2) (Fin 2) ℝ))
      1 4 := by
    simpa [show max (2 : ℝ) 3 + 1 = 4 by norm_num] using hf0
  refine ⟨hf, ?_⟩
  rw [isSaddlePoint_iff_grad_eq_zero hf.hasFDeriv_left hf.hasFDeriv_right
    (fun y ↦ (hf.strongConvex_left y).convexOn (fun _ ↦ by positivity))
    (fun x ↦ ⟨(hf.strongConcave_right x).1, fun y₁ _ y₂ _ a b ha hb hab ↦ by
      have h := (hf.strongConcave_right x).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
      dsimp only at h ⊢
      have hnn : 0 ≤ a * b * ((1 : ℝ) / 2 * ‖y₁ - y₂‖ ^ 2) := by positivity
      linarith⟩)
    0 0]
  simp [scscQuadGradX, scscQuadGradY]

/-- **Joint intended-domain witness for Theorem 2 (`dgdaIter_scsc_linear_rate`)**: on the `2 × 2`
quadratic saddle problem `scscQuadObj (2 • I) (3 • I) I` (`μ = 1`, `L = 4`, saddle `(0, 0)`),
DGDA with `ρ = 1 / 2` and `η = 1 / 5` satisfies `dgdaScscRate 1 4 < 1` and geometric decay
`V_k ≤ 30 * (dgdaScscRate 1 4)^k * V_0` from every initial state `(x₀, xhat₀, y₀, yhat₀)`. -/
theorem scscQuadObj_twoDim_dgda_witness
    (x₀ xhat₀ y₀ yhat₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    dgdaScscRate 1 4 ∈ Set.Ico (0 : ℝ) 1 ∧
      dgdaLyapunov
          (dgdaIter
            (scscQuadGradX ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (scscQuadGradY ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
              (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (1 / (4 + 1 : ℝ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ k) 0 0 ≤
        30 * (dgdaScscRate 1 4) ^ k * dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) 0 0 := by
  rcases scscQuadObj_twoDim_witness with ⟨hf, hsp⟩
  exact ⟨dgdaScscRate_mem_Ico (by norm_num) (by norm_num),
    dgdaIter_scsc_linear_rate (by norm_num) (by norm_num) hf x₀ xhat₀ 0 y₀ yhat₀ 0 hsp k⟩

end Section5QuadraticWitness

section AppendixCDissipativityLMI

/-- Quadratic storage / supply form `vᵀ M v` on finite real coordinate vectors. -/
def quadStorage {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (v : κ → ℝ) : ℝ :=
  star v ⬝ᵥ M.mulVec v

/-- Definitional unfolding of `quadStorage`. -/
theorem quadStorage_def {κ : Type*} [Fintype κ] (M : Matrix κ κ ℝ) (v : κ → ℝ) :
    quadStorage M v = star v ⬝ᵥ M.mulVec v := by
  unfold quadStorage; rfl

/-- If `P` is positive semidefinite, then the quadratic storage `quadStorage P ξ` is nonnegative
for every state vector `ξ`. -/
theorem quadStorage_nonneg_of_posSemidef {κ : Type*} [Fintype κ] {P : Matrix κ κ ℝ}
    (hP : P.PosSemidef) (ξ : κ → ℝ) :
    0 ≤ quadStorage P ξ := by
  simpa only [quadStorage] using hP.dotProduct_mulVec_nonneg ξ

/-- Dissipativity LMI matrix (`eq: Dis LMI`, Appendix C):
`[[Aᵀ P A - α² P, Aᵀ P B], [Bᵀ P A, Bᵀ P B]] - X`. -/
def dissipativityLmiMat {ι₁ ι₂ : Type*} [Fintype ι₁]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (P : Matrix ι₁ ι₁ ℝ)
    (X : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (αSq : ℝ) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ :=
  Matrix.fromBlocks (A.transpose * P * A - αSq • P) (A.transpose * P * B)
    (B.transpose * P * A) (B.transpose * P * B) - X

/-- Definitional unfolding of `dissipativityLmiMat`. -/
theorem dissipativityLmiMat_def {ι₁ ι₂ : Type*} [Fintype ι₁]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (P : Matrix ι₁ ι₁ ℝ)
    (X : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) (αSq : ℝ) :
    dissipativityLmiMat A B P X αSq =
      Matrix.fromBlocks (A.transpose * P * A - αSq • P) (A.transpose * P * B)
        (B.transpose * P * A) (B.transpose * P * B) - X := by
  unfold dissipativityLmiMat; rfl

/-- **Theorem 3 (`\label{thm: Dissipative}`, Hu–Lessard 2017 Theorem 2, one-step dissipation)**:
if `-(dissipativityLmiMat A B P X αSq)` is positive semidefinite, then along any transition
`ξNext = A ξ + B w`, `V(ξNext) - α² V(ξ) ≤ S(ξ, w)`. -/
theorem dissipativity_lmi_step {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₁ ι₂ ℝ} {P : Matrix ι₁ ι₁ ℝ}
    {X : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {αSq : ℝ}
    (hLmi : (-dissipativityLmiMat A B P X αSq).PosSemidef)
    (ξ : ι₁ → ℝ) (w : ι₂ → ℝ) :
    quadStorage P (A.mulVec ξ + B.mulVec w) - αSq * quadStorage P ξ ≤
      quadStorage X (Sum.elim ξ w) := by
  let vw : ι₁ ⊕ ι₂ → ℝ := Sum.elim ξ w
  have hpsd := hLmi.dotProduct_mulVec_nonneg vw
  have hblock : quadStorage (Matrix.fromBlocks (A.transpose * P * A - αSq • P)
      (A.transpose * P * B) (B.transpose * P * A) (B.transpose * P * B)) vw =
      quadStorage P (A.mulVec ξ + B.mulVec w) - αSq * quadStorage P ξ := by
    have hadj : ∀ (M : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℝ) (z : ι₂ → ℝ),
        ∑ i, u i * (M.mulVec z) i = ∑ j, z j * (M.transpose.mulVec u) j := fun M u z ↦ by
      have h1 : u ⬝ᵥ M.mulVec z = z ⬝ᵥ M.transpose.mulVec u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
      simpa [dotProduct] using h1
    have hadjA : ∀ (u z : ι₁ → ℝ),
        ∑ i, u i * (A.transpose.mulVec z) i = ∑ i, z i * (A.mulVec u) i := fun u z ↦ by
      have h1 : u ⬝ᵥ A.transpose.mulVec z = z ⬝ᵥ A.mulVec u := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
      simpa [dotProduct] using h1
    have h11 : ∑ i, ξ i * ((A.transpose * P * A).mulVec ξ) i =
        ∑ i, (A.mulVec ξ) i * (P.mulVec (A.mulVec ξ)) i := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simpa [mul_comm] using hadjA ξ (P.mulVec (A.mulVec ξ))
    have h12 : ∑ i, ξ i * ((A.transpose * P * B).mulVec w) i =
        ∑ i, (A.mulVec ξ) i * (P.mulVec (B.mulVec w)) i := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simpa [mul_comm] using hadjA ξ (P.mulVec (B.mulVec w))
    have h21 : ∑ j, w j * ((B.transpose * P * A).mulVec ξ) j =
        ∑ i, (B.mulVec w) i * (P.mulVec (A.mulVec ξ)) i := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simpa [mul_comm] using (hadj B (P.mulVec (A.mulVec ξ)) w).symm
    have h22 : ∑ j, w j * ((B.transpose * P * B).mulVec w) j =
        ∑ i, (B.mulVec w) i * (P.mulVec (B.mulVec w)) i := by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      simpa [mul_comm] using (hadj B (P.mulVec (B.mulVec w)) w).symm
    have hlhs : quadStorage (Matrix.fromBlocks (A.transpose * P * A - αSq • P)
        (A.transpose * P * B) (B.transpose * P * A) (B.transpose * P * B)) vw =
        ∑ i, (A.mulVec ξ) i * (P.mulVec (A.mulVec ξ)) i +
        ∑ i, (A.mulVec ξ) i * (P.mulVec (B.mulVec w)) i +
        ∑ i, (B.mulVec w) i * (P.mulVec (A.mulVec ξ)) i +
        ∑ i, (B.mulVec w) i * (P.mulVec (B.mulVec w)) i -
        ∑ i, ξ i * (αSq * (P.mulVec ξ) i) := by
      dsimp only [quadStorage, vw]
      simp only [star_trivial, Fintype.sum_sum_type, dotProduct, Matrix.fromBlocks_mulVec,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Pi.add_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
      linarith [h11, h12, h21, h22]
    have hrhs : quadStorage P (A.mulVec ξ + B.mulVec w) - αSq * quadStorage P ξ =
        ∑ i, (A.mulVec ξ) i * (P.mulVec (A.mulVec ξ)) i +
        ∑ i, (A.mulVec ξ) i * (P.mulVec (B.mulVec w)) i +
        ∑ i, (B.mulVec w) i * (P.mulVec (A.mulVec ξ)) i +
        ∑ i, (B.mulVec w) i * (P.mulVec (B.mulVec w)) i -
        ∑ i, ξ i * (αSq * (P.mulVec ξ) i) := by
      dsimp only [quadStorage]
      simp only [star_trivial, dotProduct, Matrix.mulVec_add, Pi.add_apply, mul_add, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum]
      have hsc : ∀ i, αSq * (ξ i * (P.mulVec ξ) i) = ξ i * (αSq * (P.mulVec ξ) i) :=
        fun i ↦ by ring
      simp only [hsc]
      ring
    linarith [hlhs, hrhs]
  have hsub : star vw ⬝ᵥ (-dissipativityLmiMat A B P X αSq).mulVec vw =
      quadStorage X vw -
        quadStorage (Matrix.fromBlocks (A.transpose * P * A - αSq • P)
          (A.transpose * P * B) (B.transpose * P * A) (B.transpose * P * B)) vw := by
    dsimp only [dissipativityLmiMat, quadStorage]
    simp only [star_trivial, neg_sub, Matrix.sub_mulVec, dotProduct_sub]
  linarith [hpsd, hsub, hblock]

/-- **Theorem 3 (`\label{thm: Dissipative}`, linear convergence rate)**:
if `0 ≤ αSq`, the dissipativity LMI holds, and `S(ξ_k, w_k) ≤ 0` for all `k`, then
`V(ξ_k) ≤ (α²)ᵏ V(ξ_0)` for all `k : ℕ`. -/
theorem dissipativity_lmi_linear_rate {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {A : Matrix ι₁ ι₁ ℝ} {B : Matrix ι₁ ι₂ ℝ} {P : Matrix ι₁ ι₁ ℝ}
    {X : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ} {αSq : ℝ}
    (hα : 0 ≤ αSq) (hLmi : (-dissipativityLmiMat A B P X αSq).PosSemidef)
    (ξSeq : ℕ → ι₁ → ℝ) (wSeq : ℕ → ι₂ → ℝ)
    (hdyn : ∀ k, ξSeq (k + 1) = A.mulVec (ξSeq k) + B.mulVec (wSeq k))
    (hsup : ∀ k, quadStorage X (Sum.elim (ξSeq k) (wSeq k)) ≤ 0) (k : ℕ) :
    quadStorage P (ξSeq k) ≤ αSq ^ k * quadStorage P (ξSeq 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := dissipativity_lmi_step hLmi (ξSeq k) (wSeq k)
    rw [← hdyn k] at hstep
    have hle : quadStorage P (ξSeq (k + 1)) ≤ αSq * quadStorage P (ξSeq k) :=
      by linarith [hsup k]
    rw [pow_succ']
    exact (hle.trans (mul_le_mul_of_nonneg_left ih hα)).trans_eq (mul_assoc _ _ _).symm

end AppendixCDissipativityLMI

end Papers.arxiv_2403_09090
