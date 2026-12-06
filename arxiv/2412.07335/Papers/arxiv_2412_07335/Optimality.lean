module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Qu, Lingchen Kong, Linglong Kong,
   Bei Jiang, "Fast Online $L_0$ Elastic Net Subspace Clustering via A Novel Dictionary Update
   Strategy", arXiv:2412.07335, https://arxiv.org/abs/2412.07335, DOI:
   https://doi.org/10.1016/j.patcog.2025.112829. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07335.BlockDiagonal
public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Tactic

/-!
# Optimality Conditions for $\ell_0$ Elastic Net Subspace Clustering

This module formalizes Section 2.2 and Appendix A.2 of Qu, Kong, Kong, and Jiang
(`arXiv:2412.07335`), establishing the optimality theory of the split $\ell_0$-ENSC problem:
- the split formulation Eq. (3) (`oenscSplitObj`) and its diagonal equivalence to
  `oenscObj` (`oenscSplitObj_diag_eq`),
- the smooth quadratic term `hSmooth`, its gradient `gradHSmooth`, its exact quadratic expansion
  (`hSmooth_expand`), the repaired quadratic upper bound (`hSmooth_descent_le`, replacing
  $\frac{1}{r}$ in Eq. (4) with $\frac{r}{2}$), and a $1 \times 1$ counterexample
  (`erratum2_smooth_inv_r_counterexample`),
- the Lagrangian (`lagrangian`), the $\ell_0$ subdifferential (`InL0Subdiff`), KKT points
  Eq. (6) (`IsKKTPoint`), entrywise hard thresholding Eq. (9)
  (`hardThresholdMat`, `hardThresholdVec`), and P-stationary points Eq. (7)
  (`IsPStationary`),
- Proposition 2.1 (`isPStationary_entry_bound`), Theorem 2.2 (`localMin_isKKT_and_isPStationary`)
  together with a counterexample showing $\alpha_1^*$ can have zero denominator
  (`erratum3_alpha1_zero_denom_counterexample`), and Theorem 2.3 (`isPStationary_isKKT`,
  `isPStationary_isLocalMin`, `isPStationary_isStrictLocalMin`) together with a counterexample
  showing non-uniqueness when $\lambda_2 = 0$ (`erratum4_non_unique_local_min_when_lam2_zero`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_07335

open scoped Matrix

section SplitAndSmooth

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]

/-- Smooth quadratic component $h(X) = \frac{1}{2}\|Z - D X\|_F^2 + \frac{\lambda_2}{2}\|X\|_F^2$
of the $\ell_0$-ENSC objective. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hSmooth (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam2 : ℝ)
    (X : Matrix m n ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq (Z - D * X) + (lam2 / 2) * frobNormSq X

/-- Definitional equation for `hSmooth`. -/
theorem hSmooth_def (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam2 : ℝ) (X : Matrix m n ℝ) :
    hSmooth Z D lam2 X = (1 / 2 : ℝ) * frobNormSq (Z - D * X) + (lam2 / 2) * frobNormSq X := rfl

/-- Split $\ell_0$-ENSC objective $f(Y, X) = h(X) + \lambda_1 \|Y\|_0$ from Eq. (3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def oenscSplitObj (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (Y X : Matrix m n ℝ) : ℝ :=
  hSmooth Z D lam2 X + lam1 * (l0Norm Y : ℝ)

/-- Definitional equation for `oenscSplitObj`. -/
theorem oenscSplitObj_def (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (Y X : Matrix m n ℝ) :
    oenscSplitObj Z D lam1 lam2 Y X = hSmooth Z D lam2 X + lam1 * (l0Norm Y : ℝ) := rfl

/-- On the constraint diagonal $Y = X$, `oenscSplitObj` equals `oenscObj`. -/
theorem oenscSplitObj_diag_eq (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (X : Matrix m n ℝ) :
    oenscSplitObj Z D lam1 lam2 X X = oenscObj Z D lam1 lam2 X := by
  simp only [oenscSplitObj_def, hSmooth_def, oenscObj_def, elasticNetPenalty_def]
  ring

/-- Gradient $\nabla h(X) = (D^\top D + \lambda_2 I) X - D^\top Z$ of the smooth quadratic part. -/
@[expose, nolint defsWithUnderscore]
noncomputable def gradHSmooth [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam2 : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * X - Dᵀ * Z

omit [Fintype n] in
/-- Definitional equation for `gradHSmooth`. -/
theorem gradHSmooth_def [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam2 : ℝ) (X : Matrix m n ℝ) :
    gradHSmooth Z D lam2 X = (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * X - Dᵀ * Z := rfl

/-- Explicit Lipschitz gradient constant $r = \|D^\top D\|_2 + \lambda_2$ for $\nabla h$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def smoothConst [DecidableEq m] (D : Matrix p m ℝ) (lam2 : ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in ‖Dᵀ * D‖ + lam2

/-- Definitional equation for `smoothConst`. -/
theorem smoothConst_def [DecidableEq m] (D : Matrix p m ℝ) (lam2 : ℝ) :
    smoothConst D lam2 = (open scoped Matrix.Norms.L2Operator in ‖Dᵀ * D‖) + lam2 := rfl

/-- `smoothConst D lam2` is nonnegative whenever `0 ≤ lam2`. -/
theorem smoothConst_nonneg [DecidableEq m] (D : Matrix p m ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2) :
    0 ≤ smoothConst D lam2 :=
  open scoped Matrix.Norms.L2Operator in add_nonneg (norm_nonneg _) hlam2

/-- `smoothConst D lam2` is strictly positive whenever `0 < lam2`. -/
theorem smoothConst_pos [DecidableEq m] (D : Matrix p m ℝ) {lam2 : ℝ} (hlam2 : 0 < lam2) :
    0 < smoothConst D lam2 :=
  open scoped Matrix.Norms.L2Operator in add_pos_of_nonneg_of_pos (norm_nonneg _) hlam2

/-- Minimum eigenvalue $\gamma = \lambda_{\min}(D^\top D)$ of the Gram matrix $D^\top D$
(totalized to `0` when the atom index type `m` is empty). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gramMinEig [DecidableEq m] (D : Matrix p m ℝ) : ℝ :=
  @dite _ (Nonempty m) (Classical.propDecidable _)
    (fun _ => (Matrix.posSemidef_transpose_mul_self D).isHermitian.eigenvalues₀
      ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (fun _ => 0)

/-- `gramMinEig D` is always nonnegative because $D^\top D$ is positive semidefinite. -/
theorem gramMinEig_nonneg [DecidableEq m] (D : Matrix p m ℝ) : 0 ≤ gramMinEig D := by
  unfold gramMinEig
  split_ifs
  · exact (Matrix.posSemidef_transpose_mul_self D).eigenvalues₀_nonneg _
  · exact le_rfl

/-- Rayleigh-quotient lower bound for `gramMinEig D`:
$\gamma \|\mathbf{v}\|_2^2 \le \langle D^\top D \mathbf{v}, \mathbf{v} \rangle$. -/
theorem gramMinEig_mul_sum_sq_le [DecidableEq m] (D : Matrix p m ℝ) (v : m → ℝ) :
    gramMinEig D * ∑ i : m, (v i) ^ 2 ≤ ∑ i : m, ((Dᵀ * D) *ᵥ v) i * v i := by
  unfold gramMinEig
  split_ifs with hm
  · open scoped InnerProductSpace in
    have hray :=
      (Matrix.posSemidef_transpose_mul_self
        D).isHermitian.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 v)
    have hnorm : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ m)‖ ^ 2 = ∑ i : m, (v i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    have hinner : ⟪(WithLp.toLp 2 v : EuclideanSpace ℝ m),
        (Dᵀ * D).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ =
        ∑ i : m, ((Dᵀ * D) *ᵥ v) i * v i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    rw [hnorm, hinner] at hray; exact hray
  · have hemp : IsEmpty m := not_nonempty_iff.mp hm
    simp

private lemma frobInner_add_left (A B C : Matrix m n ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma frobInner_sub_left (A B C : Matrix m n ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma frobInner_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma frobInner_symm (A B : Matrix m n ℝ) : frobInner A B = frobInner B A := by
  simp only [frobInner_def, mul_comm]

private lemma frobInner_hessian_eq [DecidableEq m] (D : Matrix p m ℝ) (lam2 : ℝ)
    (V : Matrix m n ℝ) :
    frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * V) V =
      frobNormSq (D * V) + lam2 * frobNormSq V := by
  rw [Matrix.add_mul, frobInner_add_left, Matrix.mul_assoc, frobInner_symm,
    ← frobInner_mul_left, frobInner_self_eq_frobNormSq, Matrix.smul_mul, Matrix.one_mul,
    frobInner_smul_left, frobInner_self_eq_frobNormSq]

/-- Exact quadratic Taylor expansion of `hSmooth` around `Y`. -/
theorem hSmooth_expand [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam2 : ℝ)
    (X Y : Matrix m n ℝ) :
    hSmooth Z D lam2 X =
      hSmooth Z D lam2 Y + frobInner (gradHSmooth Z D lam2 Y) (X - Y) +
        (1 / 2) * frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * (X - Y)) (X - Y) := by
  set V : Matrix m n ℝ := X - Y
  have hX : X = Y + V := by simp [V]
  have hres : Z - D * (Y + V) = (Z - D * Y) - D * V := by
    rw [Matrix.mul_add]; abel
  have hY : Y + V = Y - (-V) := by abel
  have hneg : frobNormSq (-V) = frobNormSq V := by
    simp [frobNormSq_def]
  have hneg_in : frobInner Y (-V) = -frobInner Y V := by
    simp [frobInner_def, Finset.sum_neg_distrib]
  have hgrad_in : frobInner (gradHSmooth Z D lam2 Y) V =
      frobInner ((Dᵀ * D) * Y) V + lam2 * frobInner Y V - frobInner (Dᵀ * Z) V := by
    rw [gradHSmooth_def, frobInner_sub_left, Matrix.add_mul, frobInner_add_left,
      Matrix.smul_mul, Matrix.one_mul, frobInner_smul_left]
  have hDZ : frobInner (Z - D * Y) (D * V) = frobInner (Dᵀ * Z) V - frobInner ((Dᵀ * D) * Y) V := by
    rw [frobInner_sub_left, frobInner_symm Z (D * V), frobInner_mul_left,
      frobInner_symm (D * Y) (D * V), frobInner_mul_left,
      frobInner_symm V (Dᵀ * Z), frobInner_symm V (Dᵀ * (D * Y)), Matrix.mul_assoc]
  rw [hX, hSmooth_def, hSmooth_def, hres, frobNormSq_sub_expand (Z - D * Y) (D * V),
    hY, frobNormSq_sub_expand Y (-V), hneg, hneg_in, hgrad_in, hDZ, frobInner_hessian_eq]
  ring

/-- Spectral-norm curvature bound for `smoothConst D lam2`. -/
theorem frobInner_hessian_le_smoothConst [DecidableEq m] (D : Matrix p m ℝ) {lam2 : ℝ}
    (_hlam2 : 0 ≤ lam2) (V : Matrix m n ℝ) :
    frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * V) V ≤
      smoothConst D lam2 * frobNormSq V := by
  open scoped InnerProductSpace Matrix.Norms.L2Operator in
  rw [Matrix.add_mul, frobInner_add_left, Matrix.smul_mul, Matrix.one_mul, frobInner_smul_left,
    frobInner_self_eq_frobNormSq, smoothConst_def, add_mul]
  open scoped InnerProductSpace Matrix.Norms.L2Operator in
  gcongr
  open scoped InnerProductSpace Matrix.Norms.L2Operator in
  set A : Matrix m m ℝ := Dᵀ * D
  open scoped InnerProductSpace Matrix.Norms.L2Operator in
  have hcol : ∀ j : n,
      (∑ i : m, (A * V) i j * V i j) ≤ ‖A‖ * ∑ i : m, (V i j) ^ 2 := by
    intro j
    let v : m → ℝ := fun i => V i j
    let x : EuclideanSpace ℝ m := WithLp.toLp 2 v
    have hinner : (∑ i : m, (A * V) i j * V i j) =
        ⟪(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m), x⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.mul_apply, Matrix.mulVec, x, v, mul_comm]
    have hnorm_x : ‖x‖ ^ 2 = ∑ i : m, (V i j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [x, v]
    have hnorm_Ax : ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m)‖ ≤ ‖A‖ * ‖x‖ := by
      simpa [x] using A.l2_opNorm_mulVec x
    calc (∑ i : m, (A * V) i j * V i j)
        = ⟪(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m), x⟫_ℝ := hinner
      _ ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℝ m)‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hnorm_Ax (norm_nonneg _)
      _ = ‖A‖ * ‖x‖ ^ 2 := by ring
      _ = ‖A‖ * ∑ i : m, (V i j) ^ 2 := by rw [hnorm_x]
  open scoped InnerProductSpace Matrix.Norms.L2Operator in
  calc frobInner (A * V) V
      = ∑ j : n, ∑ i : m, (A * V) i j * V i j := by
        rw [frobInner_def, Finset.sum_comm]
    _ ≤ ∑ j : n, ‖A‖ * ∑ i : m, (V i j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = ‖A‖ * frobNormSq V := by
        rw [← Finset.mul_sum, frobNormSq_eq_sum_col_normSq]

omit [Fintype n] [Fintype m] in
/-- For $\lambda_2 > 0$, the Hessian matrix $D^\top D + \lambda_2 I$ is positive definite. -/
theorem hessian_posDef [Finite m] [DecidableEq m] (D : Matrix p m ℝ) {lam2 : ℝ}
    (hlam2 : 0 < lam2) :
    (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  have hsymm : (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, star_trivial, smul_eq_mul, mul_comm, eq_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv => ?_
  have h1 : 0 ≤ (D *ᵥ v) ⬝ᵥ (D *ᵥ v) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 : 0 < v ⬝ᵥ v := by
    simp only [dotProduct]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hid : star v ⬝ᵥ ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) *ᵥ v) =
      (D *ᵥ v) ⬝ᵥ (D *ᵥ v) + lam2 * (v ⬝ᵥ v) := by
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hid]
  linarith [mul_pos hlam2 h2]

omit [Fintype n] in
/-- When $\lambda_2 > 0$, the Hessian equation $(D^\top D + \lambda_2 I) x = D^\top z$ has a
solution. -/
theorem hessian_exists_min [DecidableEq m] (z : p → ℝ) (D : Matrix p m ℝ) {lam2 : ℝ}
    (hlam2 : 0 < lam2) :
    ∃ xMin : m → ℝ, (Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) *ᵥ xMin = Dᵀ *ᵥ z := by
  set H : Matrix m m ℝ := Dᵀ * D + lam2 • (1 : Matrix m m ℝ)
  have hunit : IsUnit H := (hessian_posDef D hlam2).isUnit
  refine ⟨H⁻¹ *ᵥ (Dᵀ *ᵥ z), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit),
    Matrix.one_mulVec]

section
open scoped InnerProductSpace

omit [Fintype n] in
/-- Spectral orthonormal-basis decomposition of $H = D^\top D + \lambda_2 I$ for $\lambda_2 > 0$
with eigenvalues bounded in $[\lambda_2, \|D^\top D\|_2 + \lambda_2]$. -/
theorem hessian_spectral_decomp [DecidableEq m] (D : Matrix p m ℝ)
    {lam2 : ℝ} (hlam2 : 0 < lam2) :
    let H : Matrix m m ℝ := Dᵀ * D + lam2 • (1 : Matrix m m ℝ)
    ∃ (mu : Fin (Fintype.card m) → ℝ)
      (b : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)),
      (∀ j, lam2 ≤ mu j ∧ mu j ≤ smoothConst D lam2) ∧
      (∀ v : EuclideanSpace ℝ m,
        ⟪v, H.toEuclideanLin v⟫_ℝ = ∑ j, mu j * (b.repr v j) ^ 2) ∧
      (∀ v : EuclideanSpace ℝ m,
        ‖H.toEuclideanLin v‖ ^ 2 = ∑ j, (mu j) ^ 2 * (b.repr v j) ^ 2) ∧
      (∀ v : EuclideanSpace ℝ m, ∀ j,
        b.repr (H.toEuclideanLin v) j = mu j * b.repr v j) := by
  intro H
  have hpd : H.PosDef := hessian_posDef D hlam2
  have hherm : H.IsHermitian := hpd.isHermitian
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hherm
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let mu := hherm.eigenvalues₀
  refine ⟨mu, b, fun j => ?_, fun v => ?_, fun v => ?_, fun v j => ?_⟩
  · have hnorm : ‖b j‖ = 1 := b.orthonormal.norm_eq_one j
    have heig : H.toEuclideanLin (b j) = mu j • b j :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace j
    have hquad : ⟪b j, H.toEuclideanLin (b j)⟫_ℝ = mu j := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; norm_num
    let V : Matrix m (Fin 1) ℝ := Matrix.of fun i _ => (b j).ofLp i
    have h1 : ⟪b j, H.toEuclideanLin (b j)⟫_ℝ = frobInner (H * V) V := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [frobInner_def, V, dotProduct, Matrix.mul_apply, Matrix.mulVec, mul_comm]
    have h2 : frobNormSq V = 1 := by
      have := EuclideanSpace.norm_sq_eq (b j)
      rw [hnorm, one_pow] at this
      simpa [frobNormSq_def, V] using this.symm
    have hlow : lam2 ≤ frobInner (H * V) V := by
      rw [show H = Dᵀ * D + lam2 • (1 : Matrix m m ℝ) from rfl, frobInner_hessian_eq, h2, mul_one]
      linarith [frobNormSq_nonneg (D * V)]
    have hup : frobInner (H * V) V ≤ smoothConst D lam2 := by
      have hbd := frobInner_hessian_le_smoothConst D hlam2.le V
      have hmul : smoothConst D lam2 * frobNormSq V = smoothConst D lam2 := by rw [h2, mul_one]
      linarith [hbd, hmul]
    exact ⟨by linarith, by linarith⟩
  · rw [real_inner_comm]
    have h := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace v
    simpa only [RCLike.re_to_real, Real.norm_eq_abs, sq_abs, mu,
      Matrix.IsHermitian.eigenvalues₀] using h
  · have h := LinearMap.sq_norm_apply_eq_sum_of_eigenbasis H.toEuclideanLin b
      (hT.apply_eigenvectorBasis finrank_euclideanSpace) v
    simpa only [RCLike.norm_ofReal, sq_abs, Real.norm_eq_abs, mu,
      Matrix.IsHermitian.eigenvalues₀] using h
  · have heig : H.toEuclideanLin (b j) = mu j • b j :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace j
    calc b.repr (H.toEuclideanLin v) j
        = ⟪b j, H.toEuclideanLin v⟫_ℝ := b.repr_apply_apply (H.toEuclideanLin v) j
      _ = ⟪H.toEuclideanLin (b j), v⟫_ℝ := (hT (b j) v).symm
      _ = ⟪mu j • b j, v⟫_ℝ := by rw [heig]
      _ = mu j * ⟪b j, v⟫_ℝ := inner_smul_left _ _ _
      _ = mu j * b.repr v j := by rw [b.repr_apply_apply]

end

/-- Quadratic descent upper bound for `hSmooth` under any curvature bound `r`. -/
theorem hSmooth_descent_le_of_bound [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam2 r : ℝ)
    (hr : ∀ V : Matrix m n ℝ,
      frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * V) V ≤ r * frobNormSq V)
    (X Y : Matrix m n ℝ) :
    hSmooth Z D lam2 X ≤
      hSmooth Z D lam2 Y + frobInner (gradHSmooth Z D lam2 Y) (X - Y) +
        (r / 2) * frobNormSq (X - Y) := by
  rw [hSmooth_expand Z D lam2 X Y]
  linarith [hr (X - Y)]

/-- Repaired quadratic descent upper bound Eq. (4) with coefficient `r / 2`. -/
theorem hSmooth_descent_le [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam2 : ℝ} (hlam2 : 0 ≤ lam2) (X Y : Matrix m n ℝ) :
    hSmooth Z D lam2 X ≤
      hSmooth Z D lam2 Y + frobInner (gradHSmooth Z D lam2 Y) (X - Y) +
        (smoothConst D lam2 / 2) * frobNormSq (X - Y) :=
  hSmooth_descent_le_of_bound Z D lam2 (smoothConst D lam2)
    (frobInner_hessian_le_smoothConst D hlam2) X Y

/-- Closed-form evaluation of `smoothConst` on $1 \times 1$ matrices. -/
theorem smoothConst_fin1 (a lam2 : ℝ) :
    smoothConst !![a] lam2 = a ^ 2 + lam2 := by
  open scoped Matrix.Norms.L2Operator in
  have hDD : (!![a] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * !![a] =
      (a ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
  have h1 : (open scoped Matrix.Norms.L2Operator in ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖) = 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    have hid : (Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℝ) 1) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
      ext x i; simp
    rw [hid, ContinuousLinearMap.norm_id]
  simp only [smoothConst_def, hDD, norm_smul, Real.norm_eq_abs, abs_sq, h1, mul_one]

/-- Counterexample showing Eq. (4) fails with `1 / r` instead of `r / 2`: for
$1 \times 1$ matrices $D = [2]$, $\lambda_2 = 0$, $Z = [0]$, $r = 4$, $Y = [0]$, and $X = [1]$,
we have $h(X) = 2 > \frac{1}{4} =
h(Y) + \langle \nabla h(Y), X - Y \rangle_F + \frac{1}{r}\|X - Y\|_F^2$. -/
theorem erratum2_smooth_inv_r_counterexample :
    let Z : Matrix (Fin 1) (Fin 1) ℝ := !![(0 : ℝ)]
    let D : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let Y : Matrix (Fin 1) (Fin 1) ℝ := 0
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let r : ℝ := smoothConst D 0
    r = 4 ∧
      hSmooth Z D 0 Y + frobInner (gradHSmooth Z D 0 Y) (X - Y) +
        (1 / r) * frobNormSq (X - Y) < hSmooth Z D 0 X := by
  intro Z D Y X r
  have hr : r = 4 := by
    dsimp only [r, D]; rw [smoothConst_fin1]; norm_num
  have hY : hSmooth Z D 0 Y = 0 := by
    simp [Z, Y, hSmooth_def, frobNormSq_def]
  have hgrad : frobInner (gradHSmooth Z D 0 Y) (X - Y) = 0 := by
    simp [Z, D, Y, gradHSmooth_def, frobInner_def, Matrix.mul_apply]
  have hX : hSmooth Z D 0 X = 2 := by
    simp [Z, D, X, hSmooth_def, frobNormSq_def]; norm_num
  have hnorm : frobNormSq (X - Y) = 1 := by
    simp [X, Y, frobNormSq_def]
  refine ⟨hr, ?_⟩
  rw [hr, hY, hgrad, hX, hnorm]
  norm_num

end SplitAndSmooth

section KKTAndPStationary

section LagrangianDef

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]

/-- Lagrangian function
$\mathcal{L}(Y, X, U) = h(X) + \lambda_1 \|Y\|_0 + \langle U, X - Y \rangle_F$
of the split problem Eq. (3). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lagrangian (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (Y X U : Matrix m n ℝ) : ℝ :=
  hSmooth Z D lam2 X + lam1 * (l0Norm Y : ℝ) + frobInner U (X - Y)

/-- Definitional equation for `lagrangian`. -/
theorem lagrangian_def (Z : Matrix p n ℝ) (D : Matrix p m ℝ) (lam1 lam2 : ℝ)
    (Y X U : Matrix m n ℝ) :
    lagrangian Z D lam1 lam2 Y X U =
      hSmooth Z D lam2 X + lam1 * (l0Norm Y : ℝ) + frobInner U (X - Y) := rfl

end LagrangianDef

section PointwiseStationarity

variable {p m n : Type*}

/-- Membership $V \in \partial\|Y\|_0$, meaning $V_{ij} = 0$ on the support of $Y$. -/
@[nolint defsWithUnderscore]
def InL0Subdiff (Y V : Matrix m n ℝ) : Prop :=
  ∀ i j, Y i j ≠ 0 → V i j = 0

/-- Equivalence characterization for `InL0Subdiff`. -/
theorem inL0Subdiff_iff (Y V : Matrix m n ℝ) :
    InL0Subdiff Y V ↔ ∀ i j, Y i j ≠ 0 → V i j = 0 := Iff.rfl

/-- KKT stationarity condition Eq. (6) ($0 \in \lambda_1 \partial\|Y\|_0 - U$,
$0 = \nabla h(X) + U$, $Y = X$) for Eq. (3). -/
@[nolint defsWithUnderscore]
def IsKKTPoint [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 : ℝ) (Y X U : Matrix m n ℝ) : Prop :=
  (∃ V : Matrix m n ℝ, InL0Subdiff Y V ∧ U = lam1 • V) ∧
    gradHSmooth Z D lam2 X + U = 0 ∧ Y = X

/-- Equivalence characterization for `IsKKTPoint`. -/
theorem isKKTPoint_iff [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ)
    (D : Matrix p m ℝ) (lam1 lam2 : ℝ) (Y X U : Matrix m n ℝ) :
    IsKKTPoint Z D lam1 lam2 Y X U ↔
      (∃ V : Matrix m n ℝ, InL0Subdiff Y V ∧ U = lam1 • V) ∧
        gradHSmooth Z D lam2 X + U = 0 ∧ Y = X := Iff.rfl

/-- When $\lambda_1 \neq 0$, `IsKKTPoint` simplifies directly to `InL0Subdiff Y U`. -/
theorem isKKTPoint_iff_inL0Subdiff [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ)
    (D : Matrix p m ℝ) {lam1 : ℝ} (hlam1 : lam1 ≠ 0) (lam2 : ℝ) (Y X U : Matrix m n ℝ) :
    IsKKTPoint Z D lam1 lam2 Y X U ↔
      InL0Subdiff Y U ∧ gradHSmooth Z D lam2 X + U = 0 ∧ Y = X := by
  rw [isKKTPoint_iff]
  refine ⟨fun ⟨⟨V, hV, hU⟩, hgrad, hYX⟩ => ⟨fun i j hYij => ?_, hgrad, hYX⟩,
    fun ⟨hU, hgrad, hYX⟩ => ⟨⟨lam1⁻¹ • U, fun i j hYij => ?_, ?_⟩, hgrad, hYX⟩⟩
  · simp [hU, hV i j hYij]
  · simp [hU i j hYij]
  · ext i j; simp [mul_inv_cancel_left₀ hlam1]

/-- Entrywise hard-thresholding operator $\mathrm{Prox}_{t\|\cdot\|_0}(A)$ from
Eq. (9), zeroing entries with $\frac{1}{2} A_{ij}^2 \le t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hardThresholdMat (t : ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j =>
    @ite _ ((1 / 2 : ℝ) * (A i j) ^ 2 ≤ t) (Classical.propDecidable _) 0 (A i j)

/-- Definitional equation for `hardThresholdMat`. -/
theorem hardThresholdMat_def (t : ℝ) (A : Matrix m n ℝ) :
    hardThresholdMat t A =
      Matrix.of fun i j =>
        @ite _ ((1 / 2 : ℝ) * (A i j) ^ 2 ≤ t) (Classical.propDecidable _) 0 (A i j) := rfl

/-- Entrywise evaluation of `hardThresholdMat`. -/
@[simp] theorem hardThresholdMat_apply (t : ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    hardThresholdMat t A i j =
      @ite _ ((2⁻¹ : ℝ) * A i j ^ 2 ≤ t) (Classical.propDecidable _) 0 (A i j) := by
  simp [hardThresholdMat_def]

/-- Vector entrywise hard-thresholding operator zeroing entries with $|a_i| \le t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def hardThresholdVec (t : ℝ) (a : m → ℝ) : m → ℝ :=
  fun i => @ite _ (|a i| ≤ t) (Classical.propDecidable _) 0 (a i)

/-- Definitional equation for `hardThresholdVec`. -/
theorem hardThresholdVec_def (t : ℝ) (a : m → ℝ) :
    hardThresholdVec t a =
      fun i => @ite _ (|a i| ≤ t) (Classical.propDecidable _) 0 (a i) := rfl

/-- Entrywise evaluation of `hardThresholdVec`. -/
@[simp] theorem hardThresholdVec_apply (t : ℝ) (a : m → ℝ) (i : m) :
    hardThresholdVec t a i =
      @ite _ (|a i| ≤ t) (Classical.propDecidable _) 0 (a i) := rfl

/-- P-stationarity condition Eq. (7) with step size $\alpha > 0$. -/
@[nolint defsWithUnderscore]
def IsPStationary [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 alpha : ℝ) (Y X U : Matrix m n ℝ) : Prop :=
  Y = hardThresholdMat (alpha * lam1) (Y + alpha • U) ∧
    gradHSmooth Z D lam2 X + U = 0 ∧ Y = X

/-- Equivalence characterization for `IsPStationary`. -/
theorem isPStationary_iff [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ)
    (D : Matrix p m ℝ) (lam1 lam2 alpha : ℝ) (Y X U : Matrix m n ℝ) :
    IsPStationary Z D lam1 lam2 alpha Y X U ↔
      Y = hardThresholdMat (alpha * lam1) (Y + alpha • U) ∧
        gradHSmooth Z D lam2 X + U = 0 ∧ Y = X := Iff.rfl

/-- Proposition 2.1: every nonzero entry of a P-stationary point $(Y^*, X^*, U^*)$
has magnitude strictly exceeding $\sqrt{2\alpha\lambda_1}$. -/
theorem isPStationary_entry_bound [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ)
    (D : Matrix p m ℝ) {lam1 lam2 alpha : ℝ} (halpha : 0 < alpha) (hlam1 : 0 ≤ lam1)
    {Y X U : Matrix m n ℝ} (hP : IsPStationary Z D lam1 lam2 alpha Y X U) :
    ∀ i j, (Real.sqrt (2 * alpha * lam1) < |Y i j| ∨ Y i j = 0) ∧
      (Real.sqrt (2 * alpha * lam1) < |X i j| ∨ X i j = 0) := by
  rcases hP with ⟨hY, _, hYX⟩
  intro i j
  have hYij : (Real.sqrt (2 * alpha * lam1) < |Y i j| ∨ Y i j = 0) := by
    have heq := congr_fun (congr_fun hY i) j
    simp only [hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at heq
    by_cases hle : (2⁻¹ : ℝ) * (Y i j + alpha * U i j) ^ 2 ≤ alpha * lam1
    · simp only [hle, ↓reduceIte] at heq
      exact Or.inr heq
    · simp only [hle, ↓reduceIte] at heq
      left
      push Not at hle
      rw [← heq] at hle
      have hsq : 2 * alpha * lam1 < |Y i j| ^ 2 := by
        rw [sq_abs]; linarith
      calc
        Real.sqrt (2 * alpha * lam1) < Real.sqrt (|Y i j| ^ 2) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
        _ = |Y i j| := Real.sqrt_sq (abs_nonneg _)
  exact ⟨hYij, hYX ▸ hYij⟩

/-- Theorem 2.3 part 1: every P-stationary point $(Y^*, X^*, U^*)$ with
$\alpha > 0$ is a KKT point of Eq. (3). -/
theorem isPStationary_isKKT [Fintype p] [Fintype m] [DecidableEq m] (Z : Matrix p n ℝ)
    (D : Matrix p m ℝ) {lam1 lam2 alpha : ℝ} (halpha : 0 < alpha)
    {YStar XStar UStar : Matrix m n ℝ}
    (hP : IsPStationary Z D lam1 lam2 alpha YStar XStar UStar) :
    IsKKTPoint Z D lam1 lam2 YStar XStar UStar := by
  rcases hP with ⟨hY, hgrad, hYX⟩
  by_cases hlam1 : lam1 = 0
  · have hU0 : UStar = 0 := by
      ext i j
      have heq := congr_fun (congr_fun hY i) j
      simp only [hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        hlam1, mul_zero] at heq
      by_cases hle : (2⁻¹ : ℝ) * (YStar i j + alpha * UStar i j) ^ 2 ≤ 0
      · simp only [hle, ↓reduceIte] at heq
        have hsq0 : (YStar i j + alpha * UStar i j) ^ 2 ≤ 0 := by linarith
        have hsum0 : YStar i j + alpha * UStar i j = 0 :=
          sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
        rw [heq, zero_add] at hsum0
        exact (mul_eq_zero.mp hsum0).resolve_left halpha.ne'
      · simp only [hle, ↓reduceIte] at heq
        have hmul : alpha * UStar i j = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left halpha.ne'
    exact ⟨⟨0, fun _ _ _ => rfl, by simp [hU0]⟩, hgrad, hYX⟩
  · refine (isKKTPoint_iff_inL0Subdiff Z D hlam1 _ _ _ _).mpr ⟨?_, hgrad, hYX⟩
    intro i j hYij
    have heq := congr_fun (congr_fun hY i) j
    simp only [hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at heq
    by_cases hle : (2⁻¹ : ℝ) * (YStar i j + alpha * UStar i j) ^ 2 ≤ alpha * lam1
    · simp only [hle, ↓reduceIte] at heq
      exact False.elim (hYij heq)
    · simp only [hle, ↓reduceIte] at heq
      have hmul : alpha * UStar i j = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left halpha.ne'

end PointwiseStationarity

end KKTAndPStationary

section NecessaryAndSufficient

open scoped Matrix.Norms.Elementwise

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n] [DecidableEq m]

private lemma dist_add_single_le [DecidableEq n] (X : Matrix m n ℝ) (i : m) (j : n) (t : ℝ) :
    dist (X + Matrix.single i j t) X ≤ |t| := by
  rw [dist_eq_norm, add_sub_cancel_left]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr fun i' => ?_
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg t)).mpr fun j' => ?_
  rw [Real.norm_eq_abs, Matrix.single_apply]
  split_ifs
  · exact le_rfl
  · simp

private lemma l0Norm_add_single_eq [DecidableEq n] {X : Matrix m n ℝ} {i : m} {j : n}
    (hXij : X i j ≠ 0) {t : ℝ} (ht : |t| < |X i j|) :
    l0Norm (X + Matrix.single i j t) = l0Norm X := by
  simp only [l0Norm_def]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  by_cases hij : i = i' ∧ j = j'
  · rcases hij with ⟨rfl, rfl⟩
    have h1 : Matrix.single i j t i j = t := by simp
    have hne : X i j + t ≠ 0 := by
      intro h0
      have h2 : t = -X i j := eq_neg_of_add_eq_zero_right h0
      rw [h2, abs_neg] at ht
      exact lt_irrefl _ ht
    simp only [Matrix.add_apply, h1, hne, hXij, ne_eq, not_false_eq_true, ↓reduceIte]
  · have h0 : Matrix.single i j t i' j' = 0 := by
      rw [Matrix.single_apply]
      simp [hij]
    simp only [Matrix.add_apply, h0, add_zero]
    congr 1

omit [DecidableEq m] in
private lemma eventually_nhds_matrix_ball {YStar : Matrix m n ℝ} {p : Matrix m n ℝ → Prop}
    (hp : ∀ᶠ X in nhds YStar, p X) :
    ∃ delta > 0, ∀ X : Matrix m n ℝ, dist X YStar < delta → p X := by
  classical
  have hp' : ∀ᶠ f : m → n → ℝ in nhds (fun i j => YStar i j), p (Matrix.of f) := hp
  rw [nhds_pi, Filter.eventually_iff, Filter.mem_pi] at hp'
  obtain ⟨_, _, U, hU_mem, hU_sub⟩ := hp'
  have hcoord : ∀ i : m, ∃ d > 0, ∀ x : n → ℝ, dist x (YStar i) < d → x ∈ U i := by
    intro i
    have hi := hU_mem i
    rw [nhds_pi, Filter.mem_pi] at hi
    obtain ⟨_, _, V, hV_mem, hV_sub⟩ := hi
    have hV_ball : ∀ j : n, ∃ r > 0, ∀ y : ℝ, dist y (YStar i j) < r → y ∈ V j := fun j =>
      Metric.eventually_nhds_iff.mp (hV_mem j)
    choose r hr_pos hr_imp using hV_ball
    by_cases hne : Nonempty n
    · have hd_pos : 0 < Finset.univ.inf' Finset.univ_nonempty r :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hr_pos j
      refine ⟨Finset.univ.inf' Finset.univ_nonempty r, hd_pos, fun x hx => hV_sub fun j _ => ?_⟩
      have hj := ((pi_norm_lt_iff hd_pos).mp (dist_eq_norm x (YStar i) ▸ hx)) j
      exact hr_imp j _ (lt_of_lt_of_le hj (Finset.inf'_le r (Finset.mem_univ j)))
    · rw [not_nonempty_iff] at hne
      exact ⟨1, zero_lt_one, fun _ _ => hV_sub fun j _ => False.elim (hne.false j)⟩
  choose d hd_pos hd_imp using hcoord
  by_cases hne : Nonempty m
  · have hdel_pos : 0 < Finset.univ.inf' Finset.univ_nonempty d :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hd_pos i
    refine ⟨Finset.univ.inf' Finset.univ_nonempty d, hdel_pos, fun X hX => ?_⟩
    exact hU_sub fun i _ => hd_imp i _ <| by
      have hi := ((pi_norm_lt_iff hdel_pos).mp (dist_eq_norm X YStar ▸ hX)) i
      exact lt_of_lt_of_le hi (Finset.inf'_le d (Finset.mem_univ i))
  · rw [not_nonempty_iff] at hne
    exact ⟨1, zero_lt_one, fun _ _ => hU_sub fun i _ => False.elim (hne.false i)⟩

omit [DecidableEq m] in
private lemma matrix_ball_eventually_nhds (YStar : Matrix m n ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    ∀ᶠ X in nhds YStar, dist X YStar < delta := by
  have hcont : ∀ (i : m) (j : n), Continuous fun X : Matrix m n ℝ => X i j :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  have hcoord : ∀ (i : m) (j : n),
      ∀ᶠ X : Matrix m n ℝ in nhds YStar, dist (X i j) (YStar i j) < delta :=
    fun i j => Metric.tendsto_nhds.mp (hcont i j).continuousAt delta hdelta
  have hall : ∀ᶠ X : Matrix m n ℝ in nhds YStar,
      ∀ (i : m) (j : n), dist (X i j) (YStar i j) < delta :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hcoord i j
  refine hall.mono fun X hX => ?_
  rw [dist_eq_norm]
  refine (pi_norm_lt_iff hdelta).mpr fun i => (pi_norm_lt_iff hdelta).mpr fun j => ?_
  rw [Matrix.sub_apply, Real.norm_eq_abs]
  exact hX i j

private lemma localMin_grad_eq_zero_along_single [DecidableEq n] (Z : Matrix p n ℝ)
    (D : Matrix p m ℝ) {lam1 lam2 : ℝ} {YStar XStar : Matrix m n ℝ} (hfeas : YStar = XStar)
    (hloc : IsLocalMinOn
      (fun q : Matrix m n ℝ × Matrix m n ℝ => oenscSplitObj Z D lam1 lam2 q.1 q.2)
      {q : Matrix m n ℝ × Matrix m n ℝ | q.1 = q.2} (YStar, XStar))
    {i : m} {j : n}
    (hpen : ∃ eta > 0, ∀ t : ℝ, |t| < eta →
      lam1 * (l0Norm (XStar + Matrix.single i j t) : ℝ) = lam1 * (l0Norm XStar : ℝ)) :
    gradHSmooth Z D lam2 XStar i j = 0 := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, nhds_prod_eq,
    Filter.eventually_prod_iff] at hloc
  obtain ⟨p₁, hp₁, p₂, hp₂, hball⟩ := hloc
  obtain ⟨delta₁, hdelta₁, hball₁⟩ := eventually_nhds_matrix_ball hp₁
  obtain ⟨delta₂, hdelta₂, hball₂⟩ := eventually_nhds_matrix_ball hp₂
  let delta : ℝ := min delta₁ delta₂
  have hdelta : 0 < delta := lt_min hdelta₁ hdelta₂
  obtain ⟨eta, heta, hpen_eq⟩ := hpen
  let E : Matrix m n ℝ := Matrix.single i j (1 : ℝ)
  let c : ℝ := (1 / 2 : ℝ) * frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * E) E
  let g : ℝ := gradHSmooth Z D lam2 XStar i j
  have hquad : ∀ t : ℝ, |t| < min delta eta → 0 ≤ t * g + t ^ 2 * c := by
    intro t ht
    have htd : |t| < delta := lt_of_lt_of_le ht (min_le_left _ _)
    have hte : |t| < eta := lt_of_lt_of_le ht (min_le_right _ _)
    have hsingle : Matrix.single i j t = t • E := by
      ext i' j'
      simp only [E, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    have hd : dist (XStar + Matrix.single i j t) XStar < delta :=
      lt_of_le_of_lt (dist_add_single_le XStar i j t) htd
    have hdY : dist (XStar + Matrix.single i j t) YStar < delta := by rwa [hfeas]
    have hle := hball (hball₁ _ (lt_of_lt_of_le hdY (min_le_left _ _)))
      (hball₂ _ (lt_of_lt_of_le hd (min_le_right _ _))) rfl
    rw [hfeas] at hle
    simp only [oenscSplitObj_diag_eq, oenscObj_def, elasticNetPenalty_def] at hle
    have hp := hpen_eq t hte
    have hhs : hSmooth Z D lam2 XStar ≤ hSmooth Z D lam2 (XStar + Matrix.single i j t) := by
      simp only [hSmooth_def] at hle ⊢; linarith
    rw [hSmooth_expand Z D lam2 (XStar + Matrix.single i j t) XStar,
      add_sub_cancel_left, hsingle] at hhs
    have h1 : frobInner (gradHSmooth Z D lam2 XStar) (t • E) = t * g := by
      rw [frobInner_symm, frobInner_smul_left, frobInner_symm]
      simp [g, E, frobInner_def, Matrix.single_apply, ite_and]
    have h2 : (1 / 2 : ℝ) * frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * (t • E)) (t • E) =
        t ^ 2 * c := by
      rw [Matrix.mul_smul, frobInner_smul_left, frobInner_symm, frobInner_smul_left,
        frobInner_symm]
      simp only [c]; ring
    linarith
  by_contra hg
  let r0 : ℝ := min (min delta eta) (|g| / (|c| + 1)) / 2
  have hg_pos : 0 < |g| := abs_pos.mpr hg
  have hr0_pos : 0 < r0 := by positivity
  have hr0_lt : r0 < min delta eta := by
    dsimp only [r0]
    have hm : 0 < min (min delta eta) (|g| / (|c| + 1)) := by positivity
    linarith [min_le_left (min delta eta) (|g| / (|c| + 1))]
  have hr0_bound : r0 * |c| < |g| := by
    have hm : r0 < |g| / (|c| + 1) := by
      dsimp only [r0]
      have hpos : 0 < min (min delta eta) (|g| / (|c| + 1)) := by positivity
      linarith [min_le_right (min delta eta) (|g| / (|c| + 1))]
    have hc1 : 0 < |c| + 1 := by positivity
    have hmul : r0 * (|c| + 1) < |g| := (lt_div_iff₀ hc1).mp hm
    nlinarith [abs_nonneg c]
  rcases lt_or_gt_of_ne hg with hneg | hpos
  · have hq := hquad r0 (by rw [abs_of_pos hr0_pos]; exact hr0_lt)
    have habs_g : |g| = -g := abs_of_neg hneg
    have hc_le : c ≤ |c| := le_abs_self c
    nlinarith
  · have hq := hquad (-r0) (by rw [abs_neg, abs_of_pos hr0_pos]; exact hr0_lt)
    have habs_g : |g| = g := abs_of_pos hpos
    have hc_le : c ≤ |c| := le_abs_self c
    nlinarith

/-- Theorem 2.2: any feasible local minimizer $(Y^*, X^*)$ of Eq. (3)
yields a KKT point $(Y^*, X^*, U^*)$ with $U^* = -\nabla h(X^*)$ and an explicit threshold
$\alpha_* > 0$ such that $(Y^*, X^*, U^*)$ is P-stationary for all $0 < \alpha < \alpha_*$. -/
theorem localMin_isKKT_and_isPStationary (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) {YStar XStar : Matrix m n ℝ} (hfeas : YStar = XStar)
    (hloc : IsLocalMinOn
      (fun q : Matrix m n ℝ × Matrix m n ℝ => oenscSplitObj Z D lam1 lam2 q.1 q.2)
      {q : Matrix m n ℝ × Matrix m n ℝ | q.1 = q.2} (YStar, XStar)) :
    let UStar := -gradHSmooth Z D lam2 XStar
    IsKKTPoint Z D lam1 lam2 YStar XStar UStar ∧
      ∃ alphaStar > 0, ∀ alpha, 0 < alpha → alpha < alphaStar →
        IsPStationary Z D lam1 lam2 alpha YStar XStar UStar := by
  classical
  intro UStar
  have hgradU : gradHSmooth Z D lam2 XStar + UStar = 0 := by simp [UStar]
  have hsub : InL0Subdiff YStar UStar := by
    intro i j hYij
    have hXij : XStar i j ≠ 0 := (congr_fun (congr_fun hfeas i) j).symm.trans_ne hYij
    simp only [UStar, Matrix.neg_apply, neg_eq_zero]
    exact localMin_grad_eq_zero_along_single Z D hfeas hloc
      ⟨|XStar i j|, abs_pos.mpr hXij, fun t ht => by rw [l0Norm_add_single_eq hXij ht]⟩
  rcases eq_or_lt_of_le hlam1 with rfl | hlam1_pos
  · have hU_all : UStar = 0 := by
      ext i j
      simp only [UStar, Matrix.neg_apply, Matrix.zero_apply, neg_eq_zero]
      exact localMin_grad_eq_zero_along_single Z D hfeas hloc
        ⟨1, zero_lt_one, fun _ _ => by simp⟩
    refine ⟨⟨⟨0, fun _ _ _ => rfl, by simp [hU_all]⟩, hgradU, hfeas⟩,
      1, zero_lt_one, fun alpha _ _ => ⟨?_, hgradU, hfeas⟩⟩
    ext i j
    simp only [hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hU_all, Matrix.zero_apply, mul_zero, add_zero]
    split_ifs with hle
    · have hsq0 : YStar i j ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    · rfl
  · refine ⟨(isKKTPoint_iff_inL0Subdiff Z D hlam1_pos.ne' _ _ _ _).mpr ⟨hsub, hgradU, hfeas⟩, ?_⟩
    let entryBound : m × n → ℝ := fun idx =>
      if YStar idx.1 idx.2 = 0 then 2 * lam1 / (frobNormSq UStar + 1)
      else (YStar idx.1 idx.2) ^ 2 / (2 * lam1)
    have hbound_pos : ∀ idx : m × n, 0 < entryBound idx := by
      intro idx
      dsimp only [entryBound]
      split_ifs with h0
      · have hden : 0 < frobNormSq UStar + 1 := by linarith [frobNormSq_nonneg UStar]
        positivity
      · have hsq : 0 < (YStar idx.1 idx.2) ^ 2 := sq_pos_of_ne_zero h0
        positivity
    by_cases hne : Nonempty (m × n)
    · have huniv : (Finset.univ : Finset (m × n)).Nonempty := Finset.univ_nonempty
      refine ⟨Finset.univ.inf' huniv entryBound,
        (Finset.lt_inf'_iff huniv).mpr fun idx _ => hbound_pos idx, ?_⟩
      intro alpha halpha halpha_lt
      refine ⟨?_, hgradU, hfeas⟩
      ext i j
      have hlt_ij : alpha < entryBound (i, j) :=
        lt_of_lt_of_le halpha_lt (Finset.inf'_le entryBound (Finset.mem_univ (i, j)))
      simp only [hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hY0 : YStar i j = 0
      · simp only [entryBound, hY0, ↓reduceIte] at hlt_ij
        have hden : 0 < frobNormSq UStar + 1 := by linarith [frobNormSq_nonneg UStar]
        have hUsq : (UStar i j) ^ 2 ≤ frobNormSq UStar + 1 := by
          have hle1 : (UStar i j) ^ 2 ≤ frobNormSq UStar :=
            le_trans (Finset.single_le_sum (fun j' _ => sq_nonneg (UStar i j')) (Finset.mem_univ j))
              (Finset.single_le_sum
                (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg (UStar i' j'))
                (Finset.mem_univ i))
          linarith
        have hcond : (2⁻¹ : ℝ) * (YStar i j + alpha * UStar i j) ^ 2 ≤ alpha * lam1 := by
          rw [hY0, zero_add]
          have h1 : alpha * (frobNormSq UStar + 1) < 2 * lam1 := (lt_div_iff₀ hden).mp hlt_ij
          have h2 : alpha * (UStar i j) ^ 2 ≤ alpha * (frobNormSq UStar + 1) :=
            mul_le_mul_of_nonneg_left hUsq halpha.le
          nlinarith [sq_nonneg alpha]
        have hite : @ite ℝ ((2⁻¹ : ℝ) * (YStar i j + alpha * UStar i j) ^ 2 ≤ alpha * lam1)
            (Classical.propDecidable _) 0 (YStar i j + alpha * UStar i j) = 0 := by
          simp only [hcond, ↓reduceIte]
        exact hY0.trans hite.symm
      · simp only [entryBound, hY0, ↓reduceIte] at hlt_ij
        have hU0 : UStar i j = 0 := hsub i j hY0
        have h1 : alpha * (2 * lam1) < (YStar i j) ^ 2 := (lt_div_iff₀ (by positivity)).mp hlt_ij
        have hnot : ¬ ((2⁻¹ : ℝ) * (YStar i j + alpha * UStar i j) ^ 2 ≤ alpha * lam1) := by
          rw [hU0, mul_zero, add_zero]; linarith
        have hite : @ite ℝ ((2⁻¹ : ℝ) * (YStar i j + alpha * UStar i j) ^ 2 ≤ alpha * lam1)
            (Classical.propDecidable _) 0 (YStar i j + alpha * UStar i j) =
            YStar i j + alpha * UStar i j := by
          simp only [hnot, ↓reduceIte]
        exact (by simp [hU0] : YStar i j = YStar i j + alpha * UStar i j).trans hite.symm
    · rw [not_nonempty_iff] at hne
      refine ⟨1, zero_lt_one, fun alpha _ _ => ⟨?_, hgradU, hfeas⟩⟩
      ext i j
      exact False.elim (hne.false (i, j))

/-- Formula for $\alpha_1^*$ written in Theorem 2.2 of the paper. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperAlpha1Star (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 eps : ℝ) (YStar XStar : Matrix m n ℝ) : ℝ :=
  eps / (2 * lam1 * (l0Norm YStar : ℝ) +
    2 * Real.sqrt (lam1 ^ 2 * (l0Norm YStar : ℝ) ^ 2 +
      eps * frobNormSq (gradHSmooth Z D lam2 XStar)))

/-- Definitional equation for `paperAlpha1Star`. -/
theorem paperAlpha1Star_def (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    (lam1 lam2 eps : ℝ) (YStar XStar : Matrix m n ℝ) :
    paperAlpha1Star Z D lam1 lam2 eps YStar XStar =
      eps / (2 * lam1 * (l0Norm YStar : ℝ) +
        2 * Real.sqrt (lam1 ^ 2 * (l0Norm YStar : ℝ) ^ 2 +
          eps * frobNormSq (gradHSmooth Z D lam2 XStar))) := rfl

/-- Counterexample showing `paperAlpha1Star` has zero denominator (and evaluates to `0` in Lean)
at the unique global minimizer $Y^* = X^* = 0$ when $Z = 0$ and $D = 0$. -/
theorem erratum3_alpha1_zero_denom_counterexample :
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let YStar : Matrix (Fin 1) (Fin 1) ℝ := 0
    let XStar : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsMinOn (fun q : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ =>
        oenscSplitObj Z D 1 1 q.1 q.2)
      {q : Matrix (Fin 1) (Fin 1) ℝ × Matrix (Fin 1) (Fin 1) ℝ | q.1 = q.2} (YStar, XStar) ∧
      ∀ eps : ℝ, paperAlpha1Star Z D 1 1 eps YStar XStar = 0 := by
  intro Z D YStar XStar
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, X⟩ hYX
    change Y = X at hYX
    subst hYX
    change oenscSplitObj Z D 1 1 YStar XStar ≤ oenscSplitObj Z D 1 1 Y Y
    have h0 : oenscSplitObj Z D 1 1 YStar XStar = 0 := by
      simp [oenscSplitObj_diag_eq, oenscObj_def, elasticNetPenalty_def, YStar, XStar, Z, D]
    have hval : oenscSplitObj Z D 1 1 Y Y =
        (1 : ℝ) * (l0Norm Y : ℝ) + ((1 : ℝ) / 2) * frobNormSq Y := by
      simp [oenscSplitObj_diag_eq, oenscObj_def, elasticNetPenalty_def, Z, D]
    rw [h0, hval]
    have h1 : 0 ≤ (1 : ℝ) * (l0Norm Y : ℝ) := by positivity
    have h2 : 0 ≤ ((1 : ℝ) / 2) * frobNormSq Y := mul_nonneg (by norm_num) (frobNormSq_nonneg Y)
    linarith
  · intro eps
    have hgrad : gradHSmooth Z D 1 XStar = 0 := by
      simp [Z, D, XStar, gradHSmooth_def]
    simp [paperAlpha1Star_def, YStar, hgrad]

private lemma isPStationary_local_diff_bound (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 alpha : ℝ} (halpha : 0 < alpha) (hlam1 : 0 ≤ lam1)
    {YStar XStar UStar : Matrix m n ℝ}
    (hP : IsPStationary Z D lam1 lam2 alpha YStar XStar UStar) :
    ∃ delta > 0, ∀ X : Matrix m n ℝ, dist X XStar < delta →
      (1 / 2 : ℝ) * frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * (X - XStar)) (X - XStar) ≤
        oenscObj Z D lam1 lam2 X - oenscObj Z D lam1 lam2 XStar := by
  classical
  have hKKT := isPStationary_isKKT Z D halpha hP
  rcases hKKT with ⟨⟨V, hV, hUV⟩, hgrad, hYX⟩
  have hsub : InL0Subdiff YStar UStar := fun i j hYij => by simp [hUV, hV i j hYij]
  rcases hP with ⟨hY, _, _⟩
  let entryDelta : m × n → ℝ := fun idx =>
    if XStar idx.1 idx.2 = 0 then
      if lam1 = 0 then 1 else lam1 / (|UStar idx.1 idx.2| + 1)
    else |XStar idx.1 idx.2|
  have hpos : ∀ idx : m × n, 0 < entryDelta idx := by
    intro idx
    dsimp only [entryDelta]
    split_ifs with hX0 hlam0
    · exact zero_lt_one
    · have hl : 0 < lam1 := lt_of_le_of_ne hlam1 (Ne.symm hlam0)
      positivity
    · exact abs_pos.mpr hX0
  let delta : ℝ :=
    if hne : Nonempty (m × n) then
      Finset.univ.inf' Finset.univ_nonempty entryDelta
    else 1
  have hdelta_pos : 0 < delta := by
    dsimp only [delta]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun idx _ => hpos idx
    · exact zero_lt_one
  refine ⟨delta, hdelta_pos, fun X hdist => ?_⟩
  have hcoord : ∀ i j, |X i j - XStar i j| < entryDelta (i, j) := by
    intro i j
    have hlt : dist X XStar < entryDelta (i, j) := by
      refine lt_of_lt_of_le hdist ?_
      dsimp only [delta]
      split_ifs with hne
      · exact Finset.inf'_le entryDelta (Finset.mem_univ (i, j))
      · exact False.elim (hne ⟨(i, j)⟩)
    rw [dist_eq_norm] at hlt
    have hi := ((pi_norm_lt_iff (hpos (i, j))).mp hlt) i
    have hj := ((pi_norm_lt_iff (hpos (i, j))).mp hi) j
    rwa [Real.norm_eq_abs] at hj
  have hU_eq : UStar = -gradHSmooth Z D lam2 XStar := eq_neg_of_add_eq_zero_right hgrad
  have hsum_nonneg : 0 ≤ ∑ i : m, ∑ j : n,
      (lam1 * (@ite ℝ (X i j ≠ 0) (Classical.propDecidable _) 1 0 -
        @ite ℝ (XStar i j ≠ 0) (Classical.propDecidable _) 1 0) -
        UStar i j * (X i j - XStar i j)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have hc := hcoord i j
    by_cases hX0 : XStar i j = 0
    · simp only [entryDelta, hX0, ↓reduceIte] at hc
      have hU_le : (2⁻¹ : ℝ) * (alpha * UStar i j) ^ 2 ≤ alpha * lam1 := by
        have heq := congr_fun (congr_fun hY i) j
        have hY0 : YStar i j = 0 := (congr_fun (congr_fun hYX i) j).trans hX0
        simp only [hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          hY0, zero_add] at heq
        by_cases hle : (2⁻¹ : ℝ) * (alpha * UStar i j) ^ 2 ≤ alpha * lam1
        · exact hle
        · simp only [hle, ite_false] at heq
          have hU0 : UStar i j = 0 := (mul_eq_zero.mp heq.symm).resolve_left halpha.ne'
          exfalso
          apply hle
          rw [hU0, mul_zero]
          linarith [mul_nonneg halpha.le hlam1]
      by_cases hXij0 : X i j = 0
      · simp [hX0, hXij0]
      · by_cases hlam0 : lam1 = 0
        · simp only [hlam0, ↓reduceIte] at hc
          have hU0 : UStar i j = 0 := by
            rw [hlam0, mul_zero] at hU_le
            have hsq0 : (alpha * UStar i j) ^ 2 ≤ 0 := by linarith
            have hau0 : alpha * UStar i j = 0 :=
              sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
            exact (mul_eq_zero.mp hau0).resolve_left halpha.ne'
          simp [hX0, hXij0, hlam0, hU0]
        · simp only [hlam0, ↓reduceIte] at hc
          have hU1 : 0 < |UStar i j| + 1 := by positivity
          rw [sub_zero] at hc
          have hmul : |X i j| * (|UStar i j| + 1) < lam1 := (lt_div_iff₀ hU1).mp hc
          have habs_lt : UStar i j * X i j ≤ |UStar i j| * |X i j| := by
            rw [← abs_mul]; exact le_abs_self _
          have hlin : |UStar i j| * |X i j| < lam1 := by nlinarith [abs_nonneg (X i j)]
          simp only [hX0, hXij0, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, sub_zero]
          linarith
    · simp only [entryDelta, hX0, ↓reduceIte] at hc
      have hYne : YStar i j ≠ 0 := fun h0 => hX0 ((congr_fun (congr_fun hYX i) j).symm.trans h0)
      have hU0 : UStar i j = 0 := hsub i j hYne
      have hXne : X i j ≠ 0 := by
        intro h0
        rw [h0, zero_sub, abs_neg] at hc
        exact lt_irrefl _ hc
      simp [hX0, hXne, hU0]
  have hobj_diff : oenscObj Z D lam1 lam2 X - oenscObj Z D lam1 lam2 XStar =
      (∑ i : m, ∑ j : n,
        (lam1 * (@ite ℝ (X i j ≠ 0) (Classical.propDecidable _) 1 0 -
          @ite ℝ (XStar i j ≠ 0) (Classical.propDecidable _) 1 0) -
          UStar i j * (X i j - XStar i j))) +
        (1 / 2 : ℝ) *
          frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * (X - XStar)) (X - XStar) := by
    rw [oenscObj_def, oenscObj_def, elasticNetPenalty_def, elasticNetPenalty_def]
    have hsplit : (1 / 2 : ℝ) * frobNormSq (Z - D * X) +
          (lam1 * (l0Norm X : ℝ) + (lam2 / 2) * frobNormSq X) -
          ((1 / 2 : ℝ) * frobNormSq (Z - D * XStar) +
            (lam1 * (l0Norm XStar : ℝ) + (lam2 / 2) * frobNormSq XStar)) =
        (lam1 * (l0Norm X : ℝ) - lam1 * (l0Norm XStar : ℝ)) +
          (hSmooth Z D lam2 X - hSmooth Z D lam2 XStar) := by
      simp only [hSmooth_def]; ring
    rw [hsplit, hSmooth_expand Z D lam2 X XStar]
    have hlin : (lam1 * (l0Norm X : ℝ) - lam1 * (l0Norm XStar : ℝ)) +
        frobInner (gradHSmooth Z D lam2 XStar) (X - XStar) =
        ∑ i : m, ∑ j : n,
          (lam1 * (@ite ℝ (X i j ≠ 0) (Classical.propDecidable _) 1 0 -
            @ite ℝ (XStar i j ≠ 0) (Classical.propDecidable _) 1 0) -
            UStar i j * (X i j - XStar i j)) := by
      rw [hU_eq]
      simp only [l0Norm_def, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        frobInner_def, Matrix.neg_apply, Matrix.sub_apply, neg_mul, sub_neg_eq_add,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, mul_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc, add_comm]
      congr 1
      · congr 2
      · congr 1
        congr 3
    linarith
  linarith

/-- Theorem 2.3 part 2a: for $\alpha > 0$, $\lambda_1 \ge 0$, and
$\lambda_2 \ge 0$, every P-stationary point $(Y^*, X^*, U^*)$ is a local minimizer of
Eq. (3). -/
theorem isPStationary_isLocalMin (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 alpha : ℝ} (halpha : 0 < alpha) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {YStar XStar UStar : Matrix m n ℝ}
    (hP : IsPStationary Z D lam1 lam2 alpha YStar XStar UStar) :
    IsLocalMinOn
      (fun q : Matrix m n ℝ × Matrix m n ℝ => oenscSplitObj Z D lam1 lam2 q.1 q.2)
      {q : Matrix m n ℝ × Matrix m n ℝ | q.1 = q.2} (YStar, XStar) := by
  obtain ⟨delta, hdelta, hbound⟩ := isPStationary_local_diff_bound Z D halpha hlam1 hP
  rcases hP with ⟨_, _, hYX⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, nhds_prod_eq,
    Filter.eventually_prod_iff]
  refine ⟨fun Y => dist Y YStar < delta, matrix_ball_eventually_nhds YStar hdelta,
    fun X => dist X XStar < delta, matrix_ball_eventually_nhds XStar hdelta,
    fun _hx X hy hqeq => ?_⟩
  change _ = X at hqeq
  have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) *
      frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * (X - XStar)) (X - XStar) := by
    rw [frobInner_hessian_eq]
    have h1 := frobNormSq_nonneg (D * (X - XStar))
    have h2 := mul_nonneg hlam2 (frobNormSq_nonneg (X - XStar))
    linarith
  have hdiff := hbound X hy
  have hobj_le : oenscObj Z D lam1 lam2 XStar ≤ oenscObj Z D lam1 lam2 X := by linarith
  have hlhs : oenscSplitObj Z D lam1 lam2 YStar XStar = oenscObj Z D lam1 lam2 XStar := by
    rw [hYX, oenscSplitObj_diag_eq]
  change oenscSplitObj Z D lam1 lam2 YStar XStar ≤ oenscSplitObj Z D lam1 lam2 _ X
  rw [hqeq, oenscSplitObj_diag_eq, hlhs]
  exact hobj_le

/-- Theorem 2.3 part 2b: when $D^\top D + \lambda_2 I$ is positive definite,
every P-stationary point $(Y^*, X^*, U^*)$ is a strict (uniquely) local minimizer of
Eq. (3). -/
theorem isPStationary_isStrictLocalMin (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 alpha : ℝ} (halpha : 0 < alpha) (hlam1 : 0 ≤ lam1)
    (hpd : ∀ V : Matrix m n ℝ, V ≠ 0 →
      0 < frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * V) V)
    {YStar XStar UStar : Matrix m n ℝ}
    (hP : IsPStationary Z D lam1 lam2 alpha YStar XStar UStar) :
    ∃ delta > 0, ∀ X : Matrix m n ℝ,
      (∀ i j, |X i j - XStar i j| < delta) → 0 < frobNormSq (X - XStar) →
      oenscSplitObj Z D lam1 lam2 YStar XStar < oenscSplitObj Z D lam1 lam2 X X := by
  obtain ⟨delta, hdelta, hbound⟩ := isPStationary_local_diff_bound Z D halpha hlam1 hP
  rcases hP with ⟨_, _, hYX⟩
  refine ⟨delta, hdelta, fun X hcoord hne_sq => ?_⟩
  have hd : dist X XStar < delta := by
    rw [dist_eq_norm]
    refine (pi_norm_lt_iff hdelta).mpr fun i => (pi_norm_lt_iff hdelta).mpr fun j => ?_
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    exact hcoord i j
  have hne : X - XStar ≠ 0 := by
    intro h0
    rw [h0, frobNormSq_zero] at hne_sq
    exact lt_irrefl _ hne_sq
  have hquad_pos : 0 < (1 / 2 : ℝ) *
      frobInner ((Dᵀ * D + lam2 • (1 : Matrix m m ℝ)) * (X - XStar)) (X - XStar) :=
    mul_pos (by norm_num) (hpd (X - XStar) hne)
  have hdiff := hbound X hd
  rw [hYX, oenscSplitObj_diag_eq, oenscSplitObj_diag_eq]
  linarith

/-- Corollary of Theorem 2.3: whenever $\lambda_2 > 0$, every P-stationary point is a strict
local minimizer without any rank assumption on $D$. -/
theorem isPStationary_isStrictLocalMin_of_pos_lam2 (Z : Matrix p n ℝ) (D : Matrix p m ℝ)
    {lam1 lam2 alpha : ℝ} (halpha : 0 < alpha) (hlam1 : 0 ≤ lam1) (hlam2 : 0 < lam2)
    {YStar XStar UStar : Matrix m n ℝ}
    (hP : IsPStationary Z D lam1 lam2 alpha YStar XStar UStar) :
    ∃ delta > 0, ∀ X : Matrix m n ℝ,
      (∀ i j, |X i j - XStar i j| < delta) → 0 < frobNormSq (X - XStar) →
      oenscSplitObj Z D lam1 lam2 YStar XStar < oenscSplitObj Z D lam1 lam2 X X := by
  refine isPStationary_isStrictLocalMin Z D halpha hlam1 (fun V hV => ?_) hP
  rw [frobInner_hessian_eq]
  have h1 := frobNormSq_nonneg (D * V)
  have h2 : 0 < frobNormSq V :=
    lt_of_le_of_ne (frobNormSq_nonneg V) (Ne.symm ((frobNormSq_eq_zero_iff V).not.mpr hV))
  have h3 := mul_pos hlam2 h2
  linarith

/-- Counterexample showing Theorem 2.3 fails to yield a unique local minimizer when $\lambda_2 = 0$
and $D$ is singular: for $D = [0]$, $Z = [0]$, $\lambda_1 = 1$, $\lambda_2 = 0$, $\alpha = 1$,
the point $Y^* = X^* = [2], U^* = [0]$ is P-stationary, yet every neighborhood contains distinct
feasible points with identical objective value `1`. -/
theorem erratum4_non_unique_local_min_when_lam2_zero :
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 0
    let YStar : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let XStar : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let UStar : Matrix (Fin 1) (Fin 1) ℝ := 0
    IsPStationary Z D 1 0 1 YStar XStar UStar ∧
      ∀ eps > 0, ∃ X : Matrix (Fin 1) (Fin 1) ℝ,
        X ≠ XStar ∧ (∀ i j, |X i j - XStar i j| < eps) ∧
          oenscSplitObj Z D 1 0 X X = oenscSplitObj Z D 1 0 YStar XStar := by
  intro Z D YStar XStar UStar
  refine ⟨⟨?_, ?_, rfl⟩, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp only [YStar, UStar, hardThresholdMat_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.zero_apply, mul_zero, add_zero, one_mul]
    split_ifs with hle
    · norm_num at hle
    · rfl
  · simp [Z, D, XStar, UStar, gradHSmooth_def]
  · intro eps heps
    let t : ℝ := 2 + min (eps / 2) 1
    let X : Matrix (Fin 1) (Fin 1) ℝ := !![t]
    have ht_pos : 0 < min (eps / 2) 1 := lt_min (half_pos heps) (zero_lt_one : (0 : ℝ) < 1)
    have ht_ne2 : t ≠ 2 := by linarith
    have ht_ne0 : t ≠ 0 := by linarith
    refine ⟨X, ?_, ?_, ?_⟩
    · intro hEq
      have h00 := congr_fun (congr_fun hEq 0) 0
      simp only [X, XStar, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one] at h00
      exact ht_ne2 h00
    · intro i j
      fin_cases i; fin_cases j
      simp only [X, XStar, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      have hsub : t - 2 = min (eps / 2) 1 := by simp [t]
      rw [hsub, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self heps)
    · have hlX : l0Norm X = 1 := by
        simp [X, l0Norm_def, ht_ne0]
      have hlXS : l0Norm YStar = 1 := by
        simp [YStar, l0Norm_def]
      rw [oenscSplitObj_diag_eq, oenscSplitObj_diag_eq, oenscObj_zero_right, oenscObj_zero_right]
      simp [Z, D, hlX, hlXS]

end NecessaryAndSufficient

end Papers.arxiv_2412_07335
