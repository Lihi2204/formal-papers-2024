module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Garay, Hannah Mohr, Daniel
   Peterseim, Christoph Zimmer, "Hierarchical Super-Localized Orthogonal Decomposition Method",
   arXiv:2407.18671v1, https://arxiv.org/abs/2407.18671v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_18671.SLODBasis
public import Papers.arxiv_2407_18671.StiffnessConditioning
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.Perturbation

/-!
# SLOD Least-Squares Formulation, Truncated-SVD Stabilization, and Condition-Number Continuity

Formalizes the second half of Section 3.1 (`Stable-SLOD-subsection`) and Appendix A
(`Appendix-SLOD-Stability`) of `arXiv:2407.18671`: the weakened boundary least-squares problem and
its normal equations, truncated-SVD stabilization (both cutoff and rank forms), and continuity of
the SLOD stiffness matrix and its condition number $\kappa(\mathbb{A}^{\mathrm{SLOD},\ell})$ as
$\delta_s \to 0$.

## Main declarations

* `traceMatrix`, `traceMatrix_apply_eq`, `lodCoeffMatrix`, `slodBoundaryResidual`,
  `sum_sq_conormal_eq_norm_sq_mulVec`, `slod_least_squares_normal_eq`,
  `slod_least_squares_unique_of_posDef`: weakened boundary condition and least-squares equivalence.
* `slodTruncSvdCoeff`, `slodTruncSvdCoeff_eq_zero_of_forall_lt`, `exists_slod_stabilizing_tol`,
  `slodRankSvdCoeff`, `slodRankSvdCoeff_zero`, `slodTruncSvdCoeff_eq_slodRankSvdCoeff`,
  `exists_slod_stabilizing_rank`: truncated-SVD stabilization and existence of stabilizing cutoffs
  and truncation ranks.
* `energyNorm_slodNormalized_sub_lodNormalized_le`, `tendsto_slodNormalized_to_lodNormalized`,
  `lodNormalized`, `lodStiffness`, `slodStiffness`, `slodPerturbConst`,
  `abs_slodStiffness_sub_lodStiffness_le`, `tendsto_l2CondNumber_slodStiffness`,
  `tendsto_l2CondNumber_slodStiffness_of_linfty`: Appendix A continuity of the SLOD stiffness
  matrix and its condition number as $\delta_s \to 0$.

## Source correspondence

Formalizes Section 3.1 (`Weekened-boundary-condition`, `Bmatrix-TraceCondition`,
`linear-system-solved-by-least-squares`, `c-lsq-solution`, `svd-computation`,
`stable_c_computation`) and Appendix A (`Appendix-SLOD-Stability`, `SLOD_basis_def_apdx`) of
`arXiv:2407.18671`.
-/

public section

open scoped Real InnerProductSpace ENNReal Matrix
open MeasureTheory Metric Set TopologicalSpace TauCeti

namespace Papers.arxiv_2407_18671

/-! ### Generic algebraic helpers -/

private lemma smul_sub_smul_split {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : ℝ) (u v : V) :
    a • u - b • v = b • (u - v) + (a - b) • u := by rw [smul_sub, sub_smul]; abel

private lemma generic_add_sub_cancel_left {V : Type*} [AddCommGroup V] (a b : V) :
    (a + b) - a = b := add_sub_cancel_left a b

private lemma generic_div_mul_assoc_of_eq {a b d : ℝ} (h : b = d) :
    2 * a / b = (2 / d) * a := by rw [h]; ring

private lemma generic_unit_quad_bound {f11 f12 f21 n1 n2 u2 v1 : ℝ}
    (h11 : f11 = f12 + f21) (h12 : |f12| ≤ n1 * u2) (h21 : |f21| ≤ v1 * n2)
    (hu2 : u2 = 1) (hv1 : v1 = 1) :
    |f11| ≤ n1 + n2 := by
  rw [h11]
  calc |f12 + f21| ≤ |f12| + |f21| := abs_add_le _ _
    _ ≤ n1 * u2 + v1 * n2 := add_le_add h12 h21
    _ = n1 + n2 := by rw [hu2, hv1, mul_one, one_mul]

private lemma mul_le_mul_left_real (a b c : ℝ) (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c :=
  mul_le_mul_of_nonneg_left hbc ha

private lemma linear_eval_sum_smul {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V → ℝ) (h0 : L 0 = 0) (hadd : ∀ x y, L (x + y) = L x + L y)
    (hsmul : ∀ (a : ℝ) x, L (a • x) = a * L x) (s : Finset κ) (c : κ → ℝ) (u : κ → V) :
    L (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i * L (u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, hadd, hsmul, ih, Finset.sum_insert ha]

private lemma sum_abs_mul_le_mul_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ) (w : κ → ℝ) {δ : ℝ}
    (hc : ∀ i ∈ s, |c i| ≤ δ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, |c i| * w i ≤ δ * ∑ i ∈ s, w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hc i hi) (hw i hi)

/-! ### Weakened boundary condition and least-squares equivalence -/

section SLODLeastSquares

variable {n : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : CartesianMesh E.domain H ι) (S : Finset ι)
  (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
  (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))

/-- The trace matrix $\mathbf{B} \in \mathbb{R}^{n_b \times n_e}$ with entries
$\mathbf{B}_{i,K} = \langle \gamma_{\mathcal{A}_{h,\widetilde{\omega}}^{-1}\chi_K},
\mathrm{tr}_\Sigma \phi_i \rangle$. -/
noncomputable def traceMatrix {nb : ℕ} (φ : Fin nb → Vtilde) :
    Matrix (Fin nb) {K : ι // K ∈ S} ℝ :=
  Matrix.of fun i K ↦
    E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
      (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)) (traceMap Vtilde (φ i))

theorem traceMatrix_def {nb : ℕ} (φ : Fin nb → Vtilde) :
    traceMatrix E M S Vtilde hclosed φ =
      Matrix.of fun i K ↦
        E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
          (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)) (traceMap Vtilde (φ i)) :=
  by rfl

@[simp] theorem traceMatrix_apply {nb : ℕ} (φ : Fin nb → Vtilde) (i : Fin nb)
    (K : {K : ι // K ∈ S}) :
    traceMatrix E M S Vtilde hclosed φ i K =
      E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
        (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1)) (traceMap Vtilde (φ i)) := by
  rfl

/-- Explicit variational formula for $\mathbf{B}_{i,K}$:
$\mathbf{B}_{i,K} = a_{\widetilde{\omega}}(\mathcal{A}_{h,\widetilde{\omega}}^{-1}\chi_K, \phi_i)
- (\chi_K, \phi_i)_{L^2(\widetilde{\omega})}$. -/
theorem traceMatrix_apply_eq {nb : ℕ} (φ : Fin nb → Vtilde) (i : Fin nb) (K : {K : ι // K ∈ S}) :
    traceMatrix E M S Vtilde hclosed φ i K =
      (E.restrict (M.patchDomain S) (M.patchDomain_le_dom S)).energyForm
          (E.localSolOp (M.patchDomain_le_dom S) Vtilde hclosed
            (E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1))).1 (φ i).1 -
        ⟪E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator K.1), W1p.value (φ i).1⟫_ℝ :=
  E.conormalFunctional_apply_traceMap (M.patchDomain_le_dom S) Vtilde hclosed _ (φ i)

/-- The LOD companion coefficient matrix $\mathbf{D} \in \mathbb{R}^{n_e \times (n_e - 1)}$ whose
$K$-th column ($K \in S \setminus \{T\}$) is $\mathbf{d}^{(K)}$. -/
noncomputable def lodCoeffMatrix (T : {K : ι // K ∈ S}) :
    Matrix {K : ι // K ∈ S} {K : {K : ι // K ∈ S} // K ≠ T} ℝ :=
  Matrix.of fun K L ↦ lodCoeff E M S Vtilde hclosed L.1 K

theorem lodCoeffMatrix_def (T : {K : ι // K ∈ S}) :
    lodCoeffMatrix E M S Vtilde hclosed T =
      Matrix.of fun K L ↦ lodCoeff E M S Vtilde hclosed L.1 K := by rfl

@[simp] theorem lodCoeffMatrix_apply (T : {K : ι // K ∈ S}) (K : {K : ι // K ∈ S})
    (L : {K : {K : ι // K ∈ S} // K ≠ T}) :
    lodCoeffMatrix E M S Vtilde hclosed T K L = lodCoeff E M S Vtilde hclosed L.1 K := by rfl

/-- The squared weakened boundary residual for a choice of SLOD correction coefficients
$\mathbf{c}$. -/
noncomputable def slodBoundaryResidual {nb : ℕ} (φ : Fin nb → Vtilde)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) : ℝ :=
  ∑ i : Fin nb,
    (E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
      (lodCompanion E M S Vtilde hclosed T +
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
          c K • lodCompanion E M S Vtilde hclosed K.1)
      (traceMap Vtilde (φ i))) ^ 2

theorem slodBoundaryResidual_def {nb : ℕ} (φ : Fin nb → Vtilde)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    slodBoundaryResidual E M S Vtilde hclosed φ T c =
      ∑ i : Fin nb,
        (E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
          (lodCompanion E M S Vtilde hclosed T +
            ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
              c K • lodCompanion E M S Vtilde hclosed K.1)
          (traceMap Vtilde (φ i))) ^ 2 := by rfl

private lemma conormal_eval_add (g₁ g₂ : Lp ℝ 2 (volume.restrict
    (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TraceSpace (M.patchDomain S) Vtilde) :
    E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed (g₁ + g₂) w =
      E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed g₁ w +
        E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed g₂ w :=
  congrFun (congrArg DFunLike.coe
    (E.conormalFunctional_add (M.patchDomain_le_dom S) Vtilde hclosed g₁ g₂)) w

private lemma conormal_eval_smul (a : ℝ) (g : Lp ℝ 2 (volume.restrict
    (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TraceSpace (M.patchDomain S) Vtilde) :
    E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed (a • g) w =
      a * E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed g w :=
  congrFun (congrArg DFunLike.coe
    (E.conormalFunctional_smul (M.patchDomain_le_dom S) Vtilde hclosed a g)) w

private lemma conormal_eval_zero (w : TraceSpace (M.patchDomain S) Vtilde) :
    E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed 0 w = 0 :=
  congrFun (congrArg DFunLike.coe
    (E.conormalFunctional_zero (M.patchDomain_le_dom S) Vtilde hclosed)) w

private lemma conormal_eval_sum_smul {κ : Type} (s : Finset κ) (a : κ → ℝ)
    (g : κ → Lp ℝ 2 (volume.restrict (M.patchDomain S : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (w : TraceSpace (M.patchDomain S) Vtilde) :
    E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed (∑ j ∈ s, a j • g j) w =
      ∑ j ∈ s, a j * E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed (g j) w :=
  linear_eval_sum_smul
    (fun x ↦ E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed x w)
    (conormal_eval_zero E M S Vtilde hclosed w)
    (fun x y ↦ conormal_eval_add E M S Vtilde hclosed x y w)
    (fun r x ↦ conormal_eval_smul E M S Vtilde hclosed r x w) s a g

private lemma norm_sq_toEuclideanLin_mulVec_add {nb : ℕ} {I₁ I₂ : Type*}
    [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    (M₁ : Matrix (Fin nb) I₁ ℝ) (M₂ : Matrix (Fin nb) I₂ ℝ)
    (v₁ : I₁ → ℝ) (v₂ : I₂ → ℝ) (f : Fin nb → ℝ)
    (hf : ∀ i : Fin nb, f i = (M₂ *ᵥ v₂) i + (M₁ *ᵥ v₁) i) :
    ∑ i : Fin nb, (f i) ^ 2 =
      ‖M₁.toEuclideanLin (WithLp.toLp 2 v₁) + M₂.toEuclideanLin (WithLp.toLp 2 v₂)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : f i = (M₁.toEuclideanLin (WithLp.toLp 2 v₁) +
      M₂.toEuclideanLin (WithLp.toLp 2 v₂)).ofLp i := by
    rw [hf i]
    change (M₂ *ᵥ v₂) i + (M₁ *ᵥ v₁) i = (M₁ *ᵥ v₁) i + (M₂ *ᵥ v₂) i
    ring
  rw [hi, Real.norm_eq_abs, sq_abs]

/-- Exact equivalence between the weakened boundary residual and the Euclidean least-squares
residual:
$\sum_i \langle \gamma_{\bar{\psi}^{\mathrm{LOD}}_{T,\ell} + \Psi_{\mathbf{c}}^{(T)}},
\mathrm{tr}_\Sigma \phi_i \rangle^2 = \|\mathbf{B}\mathbf{D}\mathbf{c} +
\mathbf{B}\mathbf{d}^{(T)}\|_2^2$. -/
theorem sum_sq_conormal_eq_norm_sq_mulVec {nb : ℕ} (φ : Fin nb → Vtilde)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    let B := traceMatrix E M S Vtilde hclosed φ
    let D := lodCoeffMatrix E M S Vtilde hclosed T
    ∑ i : Fin nb,
      (E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
        (lodCompanion E M S Vtilde hclosed T +
          ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
            c K • lodCompanion E M S Vtilde hclosed K.1)
        (traceMap Vtilde (φ i))) ^ 2 =
      ‖(B * D).toEuclideanLin (WithLp.toLp 2 c) +
        B.toEuclideanLin (WithLp.toLp 2 (lodCoeff E M S Vtilde hclosed T))‖ ^ 2 := by
  intro B D
  let γ := E.conormalFunctional (M.patchDomain_le_dom S) Vtilde hclosed
  let gT := lodCompanion E M S Vtilde hclosed T
  let gSum := ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
    c K • lodCompanion E M S Vtilde hclosed K.1
  have hcomp : ∀ (τ : {K : ι // K ∈ S}) (i : Fin nb),
      γ (lodCompanion E M S Vtilde hclosed τ) (traceMap Vtilde (φ i)) =
      (B *ᵥ lodCoeff E M S Vtilde hclosed τ) i := by
    intro τ i
    have h1 := (congrArg (fun g ↦ γ g (traceMap Vtilde (φ i)))
        (lodCompanion_def E M S Vtilde hclosed τ)).trans
      (conormal_eval_sum_smul E M S Vtilde hclosed Finset.univ
        (lodCoeff E M S Vtilde hclosed τ)
        (fun L : {K : ι // K ∈ S} ↦ E.restrictL2 (M.patchDomain_le_dom S) (M.cellIndicator L.1))
        (traceMap Vtilde (φ i)))
    refine h1.trans ?_
    simp only [Matrix.mulVec, dotProduct, B, traceMatrix_apply]
    exact Finset.sum_congr rfl fun L _ ↦ mul_comm _ _
  have hterm : ∀ i : Fin nb,
      γ (gT + gSum) (traceMap Vtilde (φ i)) =
      (B *ᵥ lodCoeff E M S Vtilde hclosed T) i + ((B * D) *ᵥ c) i := by
    intro i
    have hadd := conormal_eval_add E M S Vtilde hclosed gT gSum (traceMap Vtilde (φ i))
    have hsum1 := conormal_eval_sum_smul E M S Vtilde hclosed Finset.univ c
      (fun K : {K : {K : ι // K ∈ S} // K ≠ T} ↦ lodCompanion E M S Vtilde hclosed K.1)
      (traceMap Vtilde (φ i))
    have hsum2 :
        (∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
          c K * γ (lodCompanion E M S Vtilde hclosed K.1) (traceMap Vtilde (φ i))) =
        ((B * D) *ᵥ c) i := by
      calc (∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
              c K * γ (lodCompanion E M S Vtilde hclosed K.1) (traceMap Vtilde (φ i)))
          = ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
              c K * (B *ᵥ lodCoeff E M S Vtilde hclosed K.1) i :=
              Finset.sum_congr rfl fun K _ ↦ congrArg (c K * ·) (hcomp K.1 i)
        _ = ((B * D) *ᵥ c) i := by
              simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, D, lodCoeffMatrix_apply]
              exact Finset.sum_congr rfl fun K _ ↦ by ring
    exact hadd.trans (congrArg₂ (· + ·) (hcomp T i) (hsum1.trans hsum2))
  exact norm_sq_toEuclideanLin_mulVec_add (B * D) B c
    (lodCoeff E M S Vtilde hclosed T)
    (fun i ↦ γ (gT + gSum) (traceMap Vtilde (φ i))) hterm

/-- **Normal-equation characterization of the SLOD least-squares problem**: $\mathbf{c}$ minimizes
the weakened boundary residual if and only if
$(\mathbf{B}\mathbf{D})^T (\mathbf{B}\mathbf{D}) \mathbf{c} = -(\mathbf{B}\mathbf{D})^T
\mathbf{B}\mathbf{d}^{(T)}$. -/
theorem slod_least_squares_normal_eq {nb : ℕ} (φ : Fin nb → Vtilde)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    let B := traceMatrix E M S Vtilde hclosed φ
    let D := lodCoeffMatrix E M S Vtilde hclosed T
    (∀ c' : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ,
      slodBoundaryResidual E M S Vtilde hclosed φ T c ≤
        slodBoundaryResidual E M S Vtilde hclosed φ T c') ↔
    ((B * D)ᵀ * (B * D)) *ᵥ c =
      -(((B * D)ᵀ * B) *ᵥ lodCoeff E M S Vtilde hclosed T) := by
  intro B D
  let rhs : EuclideanSpace ℝ (Fin nb) :=
    -(B.toEuclideanLin (WithLp.toLp 2 (lodCoeff E M S Vtilde hclosed T)))
  have hres : ∀ x : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ,
      slodBoundaryResidual E M S Vtilde hclosed φ T x =
        ‖(B * D).toEuclideanLin (WithLp.toLp 2 x) - rhs‖ ^ 2 := by
    intro x
    have hx := sum_sq_conormal_eq_norm_sq_mulVec E M S Vtilde hclosed φ T x
    dsimp only at hx
    have h1 := (slodBoundaryResidual_def E M S Vtilde hclosed φ T x).trans hx
    simpa only [rhs, sub_neg_eq_add] using h1
  have hmin_iff :
      (∀ c' : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ,
        slodBoundaryResidual E M S Vtilde hclosed φ T c ≤
          slodBoundaryResidual E M S Vtilde hclosed φ T c') ↔
      (B * D).IsLeastSquaresSol rhs (WithLp.toLp 2 c) := by
    rw [Matrix.isLeastSquaresSol_iff]
    constructor
    · intro h y
      have hy := h y.ofLp
      rw [hres c, hres y.ofLp] at hy
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hy
    · intro h c'
      rw [hres c, hres c']
      exact pow_le_pow_left₀ (norm_nonneg _) (h (WithLp.toLp 2 c')) 2
  rw [hmin_iff, Matrix.isLeastSquaresSol_iff_normal_mulVec]
  have hrhs_ofLp : rhs.ofLp = -(B *ᵥ lodCoeff E M S Vtilde hclosed T) := rfl
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,
    WithLp.ofLp_toLp, hrhs_ofLp, Matrix.mulVec_neg, Matrix.mulVec_mulVec]

/-- **Unique closed-form least-squares minimizer**: when
$(\mathbf{B}\mathbf{D})^T (\mathbf{B}\mathbf{D})$ is positive definite (full column rank),
$\bar{\mathbf{c}} = -((\mathbf{B}\mathbf{D})^T (\mathbf{B}\mathbf{D}))^{-1}
(\mathbf{B}\mathbf{D})^T \mathbf{B}\mathbf{d}^{(T)}$ is the unique minimizer of the weakened
boundary residual. -/
theorem slod_least_squares_unique_of_posDef {nb : ℕ} (φ : Fin nb → Vtilde)
    (T : {K : ι // K ∈ S})
    (hBD :
      ((traceMatrix E M S Vtilde hclosed φ * lodCoeffMatrix E M S Vtilde hclosed T)ᵀ *
        (traceMatrix E M S Vtilde hclosed φ * lodCoeffMatrix E M S Vtilde hclosed T)).PosDef)
    (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    let B := traceMatrix E M S Vtilde hclosed φ
    let D := lodCoeffMatrix E M S Vtilde hclosed T
    (∀ c' : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ,
      slodBoundaryResidual E M S Vtilde hclosed φ T c ≤
        slodBoundaryResidual E M S Vtilde hclosed φ T c') ↔
    c = -(((B * D)ᵀ * (B * D))⁻¹ *ᵥ (((B * D)ᵀ * B) *ᵥ lodCoeff E M S Vtilde hclosed T)) := by
  intro B D
  have hnorm := slod_least_squares_normal_eq E M S Vtilde hclosed φ T c
  dsimp only at hnorm
  rw [hnorm]
  have hunit : IsUnit ((B * D)ᵀ * (B * D)).det := isUnit_iff_ne_zero.mpr hBD.det_pos.ne'
  have hmul_inv : ((B * D)ᵀ * (B * D)) * ((B * D)ᵀ * (B * D))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hinv_mul : ((B * D)ᵀ * (B * D))⁻¹ * ((B * D)ᵀ * (B * D)) = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  constructor
  · intro h
    calc c = (1 : Matrix _ _ ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (((B * D)ᵀ * (B * D))⁻¹ * ((B * D)ᵀ * (B * D))) *ᵥ c := by rw [hinv_mul]
      _ = ((B * D)ᵀ * (B * D))⁻¹ *ᵥ (((B * D)ᵀ * (B * D)) *ᵥ c) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = -(((B * D)ᵀ * (B * D))⁻¹ *ᵥ (((B * D)ᵀ * B) *ᵥ lodCoeff E M S Vtilde hclosed T)) := by
            rw [h, Matrix.mulVec_neg]
  · rintro rfl
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]

end SLODLeastSquares

/-! ### Truncated-SVD stabilization -/

section TruncatedSVDStabilization

/-- Truncated-SVD stabilized SLOD coefficient vector with singular-value cutoff `tol`:
$\bar{\mathbf{c}}_s = -((A^T A)^+_{\mathrm{tol}}) A^T \mathrm{rhs}$. -/
noncomputable def slodTruncSvdCoeff {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℝ) (rhs : m → ℝ) (tol : ℝ) : k → ℝ :=
  -((Aᵀ * A).truncSvdPinv tol *ᵥ (Aᵀ *ᵥ rhs))

theorem slodTruncSvdCoeff_def {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (A : Matrix m k ℝ) (rhs : m → ℝ) (tol : ℝ) :
    slodTruncSvdCoeff A rhs tol = -((Aᵀ * A).truncSvdPinv tol *ᵥ (Aᵀ *ᵥ rhs)) := by rfl

/-- When `tol` strictly exceeds every positive singular value of $A^T A$ ($r_s = 0$), the
truncated-SVD coefficient vanishes and recovers the pure LOD basis. -/
theorem slodTruncSvdCoeff_eq_zero_of_forall_lt {m k : Type*} [Fintype m] [Fintype k]
    [DecidableEq k] (A : Matrix m k ℝ) (rhs : m → ℝ) {tol : ℝ}
    (htol : ∀ s ∈ (Aᵀ * A).posSingularValueSet, s < tol) :
    slodTruncSvdCoeff A rhs tol = 0 := by
  rw [slodTruncSvdCoeff_def, Matrix.truncSvdPinv_eq_zero_of_forall_lt htol, Matrix.zero_mulVec,
    neg_zero]

private lemma lt_l2_opNorm_add_one_of_mem_posSingularValueSet {k : Type*} [Fintype k]
    [DecidableEq k] (M : Matrix k k ℝ) {s : ℝ} (hs : s ∈ M.posSingularValueSet) :
    open Matrix.Norms.L2Operator in s < ‖M‖ + 1 := by
  open Matrix.Norms.L2Operator in
  have hs_pos : 0 < s := (Matrix.mem_posSingularValueSet_iff.mp hs).1
  have hspec : s ^ 2 ∈ spectrum ℝ (Mᴴ * M) :=
    (Matrix.mem_posSingularValueSet_iff_sq_mem_spectrum M hs_pos).mp hs
  have hdet : ((algebraMap ℝ (Matrix k k ℝ) (s ^ 2)) - Mᴴ * M).det = 0 := by
    rw [spectrum.mem_iff] at hspec
    by_contra hne
    exact hspec (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨x, hx_ne, hxe⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have heig : (Mᴴ * M) *ᵥ x = (s ^ 2) • x := by
    have h1 : (s ^ 2) • x - (Mᴴ * M) *ᵥ x = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec] using hxe
    exact (sub_eq_zero.mp h1).symm
  have hnorm_pos : 0 < ‖WithLp.toLp 2 x‖ :=
    norm_pos_iff.mpr fun h0 ↦ hx_ne (congrArg WithLp.ofLp h0)
  have hsq : s ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ (‖M‖ * ‖WithLp.toLp 2 x‖) ^ 2 := by
    have hlhs : ‖M.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 = s ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
      have hdot : x ⬝ᵥ x = ‖WithLp.toLp 2 x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      rw [EuclideanSpace.norm_sq_eq]
      have hMx : ∑ i : k, ‖(M.toEuclideanLin (WithLp.toLp 2 x)).ofLp i‖ ^ 2 =
          x ⬝ᵥ (Mᴴ * M) *ᵥ x := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        change ∑ i : k, ‖(M *ᵥ x) i‖ ^ 2 = (M *ᵥ x) ⬝ᵥ (M *ᵥ x)
        simp [dotProduct, Real.norm_eq_abs, sq]
      rw [hMx, heig, dotProduct_smul, smul_eq_mul, hdot]
    rw [← hlhs]
    have hle : ‖M.toEuclideanLin (WithLp.toLp 2 x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) (WithLp.toLp 2 x)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hs_le : s ≤ ‖M‖ := by
    have hsq' : s ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [mul_pow] at hsq; exact le_of_mul_le_mul_right hsq (sq_pos_of_pos hnorm_pos)
    nlinarith [hs_pos.le, norm_nonneg M]
  linarith

/-- **Existence of a stabilizing SVD cutoff**: for every stability tolerance $\delta_s \ge 0$,
there exists a cutoff `tol` such that the truncated-SVD SLOD basis satisfies the $L^\infty$
stability condition with parameter $\delta_s$. -/
theorem exists_slod_stabilizing_tol {n nb : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : CartesianMesh E.domain H ι) (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (φ : Fin nb → Vtilde) (T : {K : ι // K ∈ S}) {δs : ℝ} (hδs : 0 ≤ δs) :
    let B := traceMatrix E M S Vtilde hclosed φ
    let D := lodCoeffMatrix E M S Vtilde hclosed T
    ∃ tol : ℝ,
      let c := slodTruncSvdCoeff (B * D) (B *ᵥ lodCoeff E M S Vtilde hclosed T) tol
      eLpNorm
          ((slodStabilityWeight E M S Vtilde hclosed T c)⁻¹ •
              M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c :
                W1p volume E.domain 2)) -
            M.cellIndicator T.1) ⊤ (volume.restrict E.domSet) ≤ ENNReal.ofReal δs := by
  intro B D
  open Matrix.Norms.L2Operator in
  refine ⟨‖(B * D)ᵀ * (B * D)‖ + 1, ?_⟩
  have hc0 :
      slodTruncSvdCoeff (B * D) (B *ᵥ lodCoeff E M S Vtilde hclosed T)
        (‖(B * D)ᵀ * (B * D)‖ + 1) = 0 :=
    slodTruncSvdCoeff_eq_zero_of_forall_lt (B * D) (B *ᵥ lodCoeff E M S Vtilde hclosed T)
      fun s hs ↦ lt_l2_opNorm_add_one_of_mem_posSingularValueSet ((B * D)ᵀ * (B * D)) hs
  dsimp only
  rw [hc0, slod_stability_linfty_iff E M S Vtilde hclosed hD T 0 hδs]
  intro K; simpa using hδs

/-- Explicit rank-$r_s$ truncated-SVD SLOD coefficient vector:
$\bar{\mathbf{c}}_s = -\bigl(\sum_{i < r_s} \sigma_i^{-1} v_i u_i^T\bigr) A^T \mathrm{rhs}$
given an orthonormal SVD $A^T A = U \mathrm{diag}(\sigma) V^T$. -/
noncomputable def slodRankSvdCoeff {m k : Type*} {r : ℕ} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (U V : Matrix k (Fin r) ℝ) (σ : Fin r → ℝ) (rhs : m → ℝ) (rs : ℕ) :
    k → ℝ :=
  -((V * Matrix.diagonal (fun i : Fin r ↦ if (i : ℕ) < rs ∧ 0 < σ i then (σ i)⁻¹ else 0) * Uᵀ) *ᵥ
    (Aᵀ *ᵥ rhs))

theorem slodRankSvdCoeff_def {m k : Type*} {r : ℕ} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (U V : Matrix k (Fin r) ℝ) (σ : Fin r → ℝ) (rhs : m → ℝ) (rs : ℕ) :
    slodRankSvdCoeff A U V σ rhs rs =
      -((V * Matrix.diagonal (fun i : Fin r ↦ if (i : ℕ) < rs ∧ 0 < σ i then (σ i)⁻¹ else 0) *
          Uᵀ) *ᵥ (Aᵀ *ᵥ rhs)) := by rfl

/-- Retaining $r_s = 0$ singular values yields $\bar{\mathbf{c}}_s = \mathbf{0}$ (recovering the
pure LOD basis). -/
@[simp] theorem slodRankSvdCoeff_zero {m k : Type*} {r : ℕ} [Fintype m] [Fintype k]
    (A : Matrix m k ℝ) (U V : Matrix k (Fin r) ℝ) (σ : Fin r → ℝ) (rhs : m → ℝ) :
    slodRankSvdCoeff A U V σ rhs 0 = 0 := by
  rw [slodRankSvdCoeff_def]
  have hdiag :
      Matrix.diagonal (fun i : Fin r ↦ if (i : ℕ) < 0 ∧ 0 < σ i then (σ i)⁻¹ else 0) = 0 := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hdiag, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec, neg_zero]

/-- **Equivalence between cutoff and rank-$r_s$ SVD truncation**: for any compact orthonormal SVD
$A^T A = U \mathrm{diag}(\sigma) V^T$ with $\sigma \ge 0$, whenever `tol` separates the first $r_s$
positive singular values from the rest, `slodTruncSvdCoeff A rhs tol` matches `slodRankSvdCoeff`.
-/
theorem slodTruncSvdCoeff_eq_slodRankSvdCoeff {m k : Type*} {r : ℕ} [Fintype m] [Fintype k]
    [DecidableEq k] {A : Matrix m k ℝ} {U V : Matrix k (Fin r) ℝ} {σ : Fin r → ℝ}
    (hSVD : Aᵀ * A = U * Matrix.diagonal σ * Vᵀ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hσ : ∀ i : Fin r, 0 ≤ σ i)
    (rhs : m → ℝ) {rs : ℕ} {tol : ℝ}
    (hlo : ∀ i : Fin r, (i : ℕ) < rs → 0 < σ i → tol ≤ σ i)
    (hhi : ∀ i : Fin r, rs ≤ (i : ℕ) → σ i < tol) :
    slodTruncSvdCoeff A rhs tol = slodRankSvdCoeff A U V σ rhs rs := by
  rw [slodTruncSvdCoeff_def, slodRankSvdCoeff_def]
  have hSVD' : Aᵀ * A = U * Matrix.diagonal (fun i : Fin r ↦ (σ i : ℝ)) * Vᴴ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSVD
  have hU' : Uᴴ * U = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hV' : Vᴴ * V = 1 := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV
  have hpinv := Matrix.truncSvdPinv_eq_of_svd hSVD' hU' hV' hσ tol
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hpinv
  have hdiag :
      Matrix.diagonal (fun i : Fin r ↦ if 0 < σ i ∧ tol ≤ σ i then (σ i)⁻¹ else 0) =
        Matrix.diagonal (fun i : Fin r ↦ if (i : ℕ) < rs ∧ 0 < σ i then (σ i)⁻¹ else 0) := by
    congr 1; funext i
    by_cases hi : (i : ℕ) < rs
    · by_cases hpos : 0 < σ i
      · simp [hi, hpos, hlo i hi hpos]
      · simp [hpos]
    · have hnot : ¬ (tol ≤ σ i) := not_le.mpr (hhi i (Nat.le_of_not_lt hi))
      simp [hi, hnot]
  rw [hpinv, Matrix.conjTranspose_eq_transpose_of_trivial, hdiag]

/-- **Existence of a stabilizing truncation rank $r_s$**: for any compact SVD of
$(\mathbf{B}\mathbf{D})^T (\mathbf{B}\mathbf{D})$ and any $\delta_s \ge 0$, there exists
$r_s \le r$ whose stabilized SLOD basis satisfies the $L^\infty$ stability condition with parameter
$\delta_s$. -/
theorem exists_slod_stabilizing_rank {n nb r : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : CartesianMesh E.domain H ι) (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (φ : Fin nb → Vtilde) (T : {K : ι // K ∈ S})
    (U V : Matrix {K : {K : ι // K ∈ S} // K ≠ T} (Fin r) ℝ) (σ : Fin r → ℝ)
    {δs : ℝ} (hδs : 0 ≤ δs) :
    let B := traceMatrix E M S Vtilde hclosed φ
    let D := lodCoeffMatrix E M S Vtilde hclosed T
    ∃ rs : ℕ, rs ≤ r ∧
      let c := slodRankSvdCoeff (B * D) U V σ (B *ᵥ lodCoeff E M S Vtilde hclosed T) rs
      eLpNorm
          ((slodStabilityWeight E M S Vtilde hclosed T c)⁻¹ •
              M.l2Proj (W1p.value (slodNormalized E M S Vtilde hclosed T c :
                W1p volume E.domain 2)) -
            M.cellIndicator T.1) ⊤ (volume.restrict E.domSet) ≤ ENNReal.ofReal δs := by
  intro B D
  refine ⟨0, Nat.zero_le r, ?_⟩
  dsimp only
  rw [slodRankSvdCoeff_zero, slod_stability_linfty_iff E M S Vtilde hclosed hD T 0 hδs]
  intro K; simpa using hδs

end TruncatedSVDStabilization

/-! ### Condition-number continuity of the SLOD stiffness matrix -/

section AppendixSLODStability

variable {n : ℕ} (E : EllipticCoefficient n) {H : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : CartesianMesh E.domain H ι)

private lemma abs_energyNorm_sub_le (u v : W1p volume E.domain 2) :
    |E.energyNorm u - E.energyNorm v| ≤ E.energyNorm (u - v) := by
  rw [abs_le]
  constructor
  · have h := E.energyNorm_sub_le v u 0
    simp only [sub_zero] at h
    rw [E.energyNorm_sub_comm] at h; linarith
  · have h := E.energyNorm_sub_le u v 0
    simp only [sub_zero] at h; linarith

private lemma energyNorm_normalize_sub_le {u v : W1p volume E.domain 2}
    (hu : 0 < E.energyNorm u) (hv : 0 < E.energyNorm v) :
    E.energyNorm ((E.energyNorm u)⁻¹ • u - (E.energyNorm v)⁻¹ • v) ≤
      2 * E.energyNorm (u - v) / E.energyNorm v := by
  have hsplit : (E.energyNorm u)⁻¹ • u - (E.energyNorm v)⁻¹ • v =
      (E.energyNorm v)⁻¹ • (u - v) + ((E.energyNorm u)⁻¹ - (E.energyNorm v)⁻¹) • u :=
    smul_sub_smul_split (E.energyNorm u)⁻¹ (E.energyNorm v)⁻¹ u v
  have h1 := E.energyNorm_add_le ((E.energyNorm v)⁻¹ • (u - v))
    (((E.energyNorm u)⁻¹ - (E.energyNorm v)⁻¹) • u)
  have hsm1 : E.energyNorm ((E.energyNorm v)⁻¹ • (u - v)) =
      (E.energyNorm v)⁻¹ * E.energyNorm (u - v) := by
    rw [E.energyNorm_smul, abs_of_pos (inv_pos.mpr hv)]
  have hsm2 : E.energyNorm (((E.energyNorm u)⁻¹ - (E.energyNorm v)⁻¹) • u) =
      |E.energyNorm u - E.energyNorm v| / E.energyNorm v := by
    rw [E.energyNorm_smul]
    have hsub : (E.energyNorm u)⁻¹ - (E.energyNorm v)⁻¹ =
        (E.energyNorm v - E.energyNorm u) / (E.energyNorm u * E.energyNorm v) := by
      field_simp [hu.ne', hv.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hu hv), abs_sub_comm]
    field_simp [hu.ne', hv.ne']
  calc E.energyNorm ((E.energyNorm u)⁻¹ • u - (E.energyNorm v)⁻¹ • v)
      = E.energyNorm ((E.energyNorm v)⁻¹ • (u - v) +
          ((E.energyNorm u)⁻¹ - (E.energyNorm v)⁻¹) • u) := congrArg E.energyNorm hsplit
    _ ≤ E.energyNorm ((E.energyNorm v)⁻¹ • (u - v)) +
          E.energyNorm (((E.energyNorm u)⁻¹ - (E.energyNorm v)⁻¹) • u) := h1
    _ = (E.energyNorm v)⁻¹ * E.energyNorm (u - v) +
          |E.energyNorm u - E.energyNorm v| / E.energyNorm v := by rw [hsm1, hsm2]
    _ ≤ E.energyNorm (u - v) / E.energyNorm v + E.energyNorm (u - v) / E.energyNorm v := by
          rw [inv_mul_eq_div]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_energyNorm_sub_le E u v) hv.le)
    _ = 2 * E.energyNorm (u - v) / E.energyNorm v := by ring

private lemma mul_mul_assoc_comm (a b c : ℝ) : a * (b * c) = (a * c) * b := by ring

private lemma coe_slodUnnorm_sub_zero (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) -
        (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2) =
      ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, c K •
        ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) := by
  have hc := coe_slodUnnorm_eq E M S Vtilde hclosed T c
  have h0 :
      (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2) =
        ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) :=
    congrArg Subtype.val (slodUnnorm_zero E M S Vtilde hclosed T)
  exact (congrArg₂ (· - ·) hc h0).trans (generic_add_sub_cancel_left _ _)

private lemma energyNorm_slodUnnorm_sub_zero_le (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    E.energyNorm ((slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) -
        (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2)) ≤
      ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
        |c K| * E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) := by
  have h1 := congrArg E.energyNorm (coe_slodUnnorm_sub_zero E M S Vtilde hclosed T c)
  have h2 := E.energyNorm_sum_le Finset.univ
    (fun K : {K : {K : ι // K ∈ S} // K ≠ T} ↦ c K •
      ((E.extendW1p0 (M.patchDomain_le_dom S)
          (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
        W1p volume E.domain 2))
  have h3 :
      (∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
        E.energyNorm (c K • ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2))) =
      ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
        |c K| * E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
            (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
          W1p volume E.domain 2) :=
    Finset.sum_congr rfl fun K _ ↦ E.energyNorm_smul (c K) _
  exact h1.le.trans (h2.trans_eq h3)

private lemma energyNorm_smul_sub_smul_le_of_eq {u v w : W1p volume E.domain 2}
    {nu nv : ℝ} (hu : E.energyNorm u = nu) (hv : E.energyNorm v = nv)
    (hu_pos : 0 < nu) (hv_pos : 0 < nv)
    (hw : w = nu⁻¹ • u - nv⁻¹ • v) :
    E.energyNorm w ≤ 2 * E.energyNorm (u - v) / nv := by
  subst hw hu hv
  exact energyNorm_normalize_sub_le E hu_pos hv_pos

private lemma coe_slodNormalized_sub_zero (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    (slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) -
        (slodNormalized E M S Vtilde hclosed T 0 : W1p volume E.domain 2) =
      (E.energyNorm (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2))⁻¹ •
          (slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) -
        (E.energyNorm (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2))⁻¹ •
          (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2) :=
  congrArg₂ (· - ·) (coe_slodNormalized E M S Vtilde hclosed T c)
    (coe_slodNormalized E M S Vtilde hclosed T 0)

/-- Quantitative perturbation bound for the normalized SLOD basis function relative to the
normalized LOD basis function:
$\|\hat{\theta}^{\mathrm{SLOD}}_{T,\ell}(\mathbf{c}) - \hat{\theta}^{\mathrm{LOD}}_{T,\ell}\|_a
\le \frac{2}{\|\bar{\psi}^{\mathrm{LOD}}_{T,\ell}\|_{a_{\widetilde{\omega}}}}
\sum_{K \in S \setminus \{T\}} |c_K|
\|\bar{\psi}^{\mathrm{LOD}}_{K,\ell}\|_{a_{\widetilde{\omega}}}$. -/
theorem energyNorm_slodNormalized_sub_lodNormalized_le (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef)
    (T : {K : ι // K ∈ S}) (c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ) :
    E.energyNorm ((slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) -
        (slodNormalized E M S Vtilde hclosed T 0 : W1p volume E.domain 2)) ≤
      (2 / E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
          (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
        W1p volume E.domain 2)) *
        ∑ K : {K : {K : ι // K ∈ S} // K ≠ T},
          |c K| * E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
              (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
            W1p volume E.domain 2) := by
  have hu := energyNorm_slodUnnorm_pos E M S Vtilde hclosed hD T c
  have hv := energyNorm_slodUnnorm_pos E M S Vtilde hclosed hD T 0
  have hnorm1 := energyNorm_smul_sub_smul_le_of_eq E rfl rfl hu hv
    (coe_slodNormalized_sub_zero E M S Vtilde hclosed T c)
  have hden : E.energyNorm (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2) =
      E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
          (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
        W1p volume E.domain 2) :=
    congrArg E.energyNorm (congrArg Subtype.val (slodUnnorm_zero E M S Vtilde hclosed T))
  have hdiv := generic_div_mul_assoc_of_eq (a :=
    E.energyNorm ((slodUnnorm E M S Vtilde hclosed T c : W1p volume E.domain 2) -
      (slodUnnorm E M S Vtilde hclosed T 0 : W1p volume E.domain 2))) hden
  have hsum := mul_le_mul_left_real
    (2 / E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
        (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2))
    _ _
    (div_nonneg zero_le_two (E.energyNorm_nonneg ((E.extendW1p0 (M.patchDomain_le_dom S)
      (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)))
    (energyNorm_slodUnnorm_sub_zero_le E M S Vtilde hclosed T c)
  exact le_trans hnorm1 (le_trans (le_of_eq hdiv) hsum)

/-- Continuity of $\mathbf{c} \mapsto \hat{\theta}^{\mathrm{SLOD}}_{T,\ell}(\mathbf{c})$ at
$\mathbf{c} = \mathbf{0}$ in the energy norm. -/
theorem tendsto_slodNormalized_to_lodNormalized (S : Finset ι)
    (Vtilde : Submodule ℝ (W1p volume (M.patchDomain S) 2))
    (hclosed : IsClosed (Vtilde : Set (W1p volume (M.patchDomain S) 2)))
    (hD : (lodSchurMatrix E M S Vtilde hclosed).PosDef) (T : {K : ι // K ∈ S}) :
    ∀ ε > 0, ∃ δ > 0, ∀ c : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ,
      (∀ K, |c K| ≤ δ) →
      E.energyNorm ((slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) -
        (slodNormalized E M S Vtilde hclosed T 0 : W1p volume E.domain 2)) < ε := by
  intro ε hε
  let w : {K : {K : ι // K ∈ S} // K ≠ T} → ℝ := fun K ↦
    E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
        (lodBasisLocal E M S Vtilde hclosed K.1) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)
  let a : ℝ :=
    2 / E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom S)
        (lodBasisLocal E M S Vtilde hclosed T) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)
  let C : ℝ := a * ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, w K
  have ha_nn : 0 ≤ a := div_nonneg (by positivity) (E.energyNorm_nonneg _)
  have hw_nn : ∀ K, 0 ≤ w K := fun _ ↦ E.energyNorm_nonneg _
  have hC_nn : 0 ≤ C := mul_nonneg ha_nn (Finset.sum_nonneg fun K _ ↦ hw_nn K)
  have hC1_pos : 0 < C + 1 := by linarith
  refine ⟨ε / (C + 1), div_pos hε hC1_pos, fun c hc ↦ ?_⟩
  have h1 := energyNorm_slodNormalized_sub_lodNormalized_le E M S Vtilde hclosed hD T c
  have hsum_le : (∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, |c K| * w K) ≤
      (ε / (C + 1)) * ∑ K : {K : {K : ι // K ∈ S} // K ≠ T}, w K :=
    sum_abs_mul_le_mul_sum Finset.univ c w (fun K _ ↦ hc K) (fun K _ ↦ hw_nn K)
  have h2 : E.energyNorm ((slodNormalized E M S Vtilde hclosed T c : W1p volume E.domain 2) -
      (slodNormalized E M S Vtilde hclosed T 0 : W1p volume E.domain 2)) ≤ C * (ε / (C + 1)) :=
    h1.trans ((mul_le_mul_of_nonneg_left hsum_le ha_nn).trans_eq
      (mul_mul_assoc_comm a (ε / (C + 1)) _))
  have hlt : C * (ε / (C + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ hC1_pos]; nlinarith
  exact lt_of_le_of_lt h2 hlt

section PatchFamily

variable (S : ι → Finset ι) (hmem : ∀ T : ι, T ∈ S T)
  (Vtilde : ∀ T : ι, Submodule ℝ (W1p volume (M.patchDomain (S T)) 2))
  (hclosed : ∀ T : ι, IsClosed (Vtilde T : Set (W1p volume (M.patchDomain (S T)) 2)))

/-- The energy-normalized LOD basis function at cell $T \in \mathcal{T}_\ell$. -/
noncomputable def lodNormalized (T : ι) : W1p0 volume E.domain 2 :=
  slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ 0

theorem lodNormalized_def (T : ι) :
    lodNormalized E M S hmem Vtilde hclosed T =
      slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ 0 := by rfl

/-- The normalized LOD stiffness matrix $\mathbb{A}^{\mathrm{LOD},\ell}$. -/
noncomputable def lodStiffness : Matrix ι ι ℝ :=
  stiffnessMatrix E (lodNormalized E M S hmem Vtilde hclosed)

theorem lodStiffness_def :
    lodStiffness E M S hmem Vtilde hclosed =
      stiffnessMatrix E (lodNormalized E M S hmem Vtilde hclosed) := by rfl

/-- The normalized SLOD stiffness matrix $\mathbb{A}^{\mathrm{SLOD},\ell}(\mathbf{c})$ for a
family of per-patch correction vectors $\mathbf{c}$. -/
noncomputable def slodStiffness
    (c : ∀ T : ι, {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ) : Matrix ι ι ℝ :=
  stiffnessMatrix E fun T ↦ slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ (c T)

theorem slodStiffness_def
    (c : ∀ T : ι, {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ) :
    slodStiffness E M S hmem Vtilde hclosed c =
      stiffnessMatrix E fun T ↦
        slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ (c T) := by rfl

/-- Per-patch Lipschitz constant for the energy-norm perturbation of the normalized SLOD basis. -/
noncomputable def slodPerturbConst (T : ι) : ℝ :=
  (2 / E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom (S T))
      (lodBasisLocal E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩) : W1p0 volume E.domain 2) :
    W1p volume E.domain 2)) *
  ∑ K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩},
    E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom (S T))
        (lodBasisLocal E M (S T) (Vtilde T) (hclosed T) K.1) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)

private lemma slodPerturbConst_nonneg (T : ι) :
    0 ≤ slodPerturbConst E M S hmem Vtilde hclosed T :=
  mul_nonneg (div_nonneg (by positivity) (E.energyNorm_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ E.energyNorm_nonneg _)

private lemma abs_energyForm_sub_le_of_unit (u₁ u₂ v₁ v₂ : W1p volume E.domain 2)
    (hu₂ : E.energyNorm u₂ = 1) (hv₁ : E.energyNorm v₁ = 1) :
    |E.energyForm u₁ u₂ - E.energyForm v₁ v₂| ≤
      E.energyNorm (u₁ - v₁) + E.energyNorm (u₂ - v₂) := by
  have htele : E.energyForm u₁ u₂ - E.energyForm v₁ v₂ =
      E.energyForm (u₁ - v₁) u₂ + E.energyForm v₁ (u₂ - v₂) := by
    have h1 := E.energyForm_sub_left u₁ v₁ u₂
    have h2 := E.energyForm_sub_right v₁ u₂ v₂
    linarith
  exact generic_unit_quad_bound htele
    (E.abs_energyForm_le_energyNorm_mul (u₁ - v₁) u₂)
    (E.abs_energyForm_le_energyNorm_mul v₁ (u₂ - v₂)) hu₂ hv₁

private lemma energyNorm_slod_sub_lod_le_const_mul (T : ι)
    (hDT : (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef)
    {δ : ℝ} (cT : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ)
    (hcT : ∀ K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}, |cT K| ≤ δ) :
    E.energyNorm ((slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ cT :
        W1p volume E.domain 2) -
      (lodNormalized E M S hmem Vtilde hclosed T : W1p volume E.domain 2)) ≤
      slodPerturbConst E M S hmem Vtilde hclosed T * δ := by
  have hnorm_eq :
      (slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ cT :
          W1p volume E.domain 2) -
        (lodNormalized E M S hmem Vtilde hclosed T : W1p volume E.domain 2) =
      (slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ cT :
          W1p volume E.domain 2) -
        (slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ 0 :
          W1p volume E.domain 2) :=
    congrArg (fun x : W1p0 volume E.domain 2 ↦
      (slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ cT :
        W1p volume E.domain 2) - (x : W1p volume E.domain 2))
      (lodNormalized_def E M S hmem Vtilde hclosed T)
  have h1 :
      E.energyNorm ((slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ cT :
          W1p volume E.domain 2) -
        (lodNormalized E M S hmem Vtilde hclosed T : W1p volume E.domain 2)) =
      E.energyNorm ((slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ cT :
          W1p volume E.domain 2) -
        (slodNormalized E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ 0 :
          W1p volume E.domain 2)) :=
    congrArg E.energyNorm hnorm_eq
  have h2 := energyNorm_slodNormalized_sub_lodNormalized_le E M (S T) (Vtilde T)
    (hclosed T) hDT ⟨T, hmem T⟩ cT
  let aT : ℝ :=
    2 / E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom (S T))
        (lodBasisLocal E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)
  let wT : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ := fun K ↦
    E.energyNorm ((E.extendW1p0 (M.patchDomain_le_dom (S T))
        (lodBasisLocal E M (S T) (Vtilde T) (hclosed T) K.1) : W1p0 volume E.domain 2) :
      W1p volume E.domain 2)
  have haT_nn : 0 ≤ aT := div_nonneg zero_le_two (E.energyNorm_nonneg _)
  have hsum : (∑ K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}, |cT K| * wT K) ≤
      δ * ∑ K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}, wT K :=
    sum_abs_mul_le_mul_sum Finset.univ cT wT (fun K _ ↦ hcT K)
      (fun _ _ ↦ E.energyNorm_nonneg _)
  have h3 := mul_le_mul_left_real aT
    (∑ K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}, |cT K| * wT K)
    (δ * ∑ K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}, wT K) haT_nn hsum
  exact le_trans (le_of_eq h1) (le_trans h2 (le_trans h3 (le_of_eq (mul_mul_assoc_comm aT δ _))))

/-- **Entrywise quantitative perturbation bound** for the SLOD stiffness matrix:
if $|c^{(T)}_K| \le \delta$ for all $T, K$, then
$|\mathbb{A}^{\mathrm{SLOD},\ell}_{T_1 T_2} - \mathbb{A}^{\mathrm{LOD},\ell}_{T_1 T_2}| \le
(C_{T_1} + C_{T_2}) \delta$. -/
theorem abs_slodStiffness_sub_lodStiffness_le
    (hD : ∀ T : ι, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef)
    {δ : ℝ} (c : ∀ T : ι, {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ)
    (hc : ∀ (T : ι) (K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}), |c T K| ≤ δ)
    (T₁ T₂ : ι) :
    |slodStiffness E M S hmem Vtilde hclosed c T₁ T₂ -
        lodStiffness E M S hmem Vtilde hclosed T₁ T₂| ≤
      (slodPerturbConst E M S hmem Vtilde hclosed T₁ +
        slodPerturbConst E M S hmem Vtilde hclosed T₂) * δ := by
  have hu₂_norm :
      E.energyNorm (slodNormalized E M (S T₂) (Vtilde T₂) (hclosed T₂) ⟨T₂, hmem T₂⟩ (c T₂) :
        W1p volume E.domain 2) = 1 :=
    energyNorm_slodNormalized E M (S T₂) (Vtilde T₂) (hclosed T₂) (hD T₂) ⟨T₂, hmem T₂⟩ (c T₂)
  have hv₁_norm :
      E.energyNorm (lodNormalized E M S hmem Vtilde hclosed T₁ : W1p volume E.domain 2) = 1 :=
    (congrArg (fun x : W1p0 volume E.domain 2 ↦ E.energyNorm (x : W1p volume E.domain 2))
      (lodNormalized_def E M S hmem Vtilde hclosed T₁)).trans
      (energyNorm_slodNormalized E M (S T₁) (Vtilde T₁) (hclosed T₁) (hD T₁) ⟨T₁, hmem T₁⟩ 0)
  rw [slodStiffness_def, lodStiffness_def, stiffnessMatrix_apply, stiffnessMatrix_apply]
  refine (abs_energyForm_sub_le_of_unit E _ _ _ _ hu₂_norm hv₁_norm).trans ?_
  have h1 :=
    energyNorm_slod_sub_lod_le_const_mul E M S hmem Vtilde hclosed T₁ (hD T₁) (c T₁) (hc T₁)
  have h2 :=
    energyNorm_slod_sub_lod_le_const_mul E M S hmem Vtilde hclosed T₂ (hD T₂) (c T₂) (hc T₂)
  exact (add_le_add h1 h2).trans_eq (add_mul _ _ δ).symm

/-- **Condition-number continuity of the SLOD stiffness matrix**: assuming the local Schur matrices
are SPD and $\mathbb{A}^{\mathrm{LOD},\ell}$ is positive definite, for every $\varepsilon > 0$
there exists $\delta > 0$ such that whenever $|c^{(T)}_K| \le \delta$ for all $T, K$,
$\mathbb{A}^{\mathrm{SLOD},\ell}$ is positive definite and satisfies
$|\kappa(\mathbb{A}^{\mathrm{SLOD},\ell}) - \kappa(\mathbb{A}^{\mathrm{LOD},\ell})| <
\varepsilon$. -/
theorem tendsto_l2CondNumber_slodStiffness [Nonempty ι]
    (hD : ∀ T : ι, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef)
    (hA : (lodStiffness E M S hmem Vtilde hclosed).PosDef) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ c : ∀ T : ι, {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ,
        (∀ (T : ι) (K : {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩}), |c T K| ≤ δ) →
        (slodStiffness E M S hmem Vtilde hclosed c).PosDef ∧
          |(slodStiffness E M S hmem Vtilde hclosed c).l2CondNumber -
            (lodStiffness E M S hmem Vtilde hclosed).l2CondNumber| < ε := by
  open Matrix.Norms.L2Operator in
  intro ε hε
  let A₀ := lodStiffness E M S hmem Vtilde hclosed
  let lmin : ℝ := hA.isHermitian.minEigenvalue
  let lmax : ℝ := hA.isHermitian.maxEigenvalue
  have hlmin_pos : 0 < lmin := hA.minEigenvalue_pos
  have hlmax_pos : 0 < lmax :=
    lt_of_lt_of_le hlmin_pos hA.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsum_pos : 0 < lmin + lmax := add_pos hlmin_pos hlmax_pos
  let r : ℝ := min (lmin / 2) (ε * lmin ^ 2 / (4 * (lmin + lmax)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_half : r ≤ lmin / 2 := min_le_left _ _
  have hr_le_eps : r ≤ ε * lmin ^ 2 / (4 * (lmin + lmax)) := min_le_right _ _
  let Cmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun T : ι ↦ slodPerturbConst E M S hmem Vtilde hclosed T)
  have hCmax_nn : 0 ≤ Cmax := by
    obtain ⟨T₀⟩ := ‹Nonempty ι›
    exact (slodPerturbConst_nonneg E M S hmem Vtilde hclosed T₀).trans
      (Finset.le_sup' (fun T : ι ↦ slodPerturbConst E M S hmem Vtilde hclosed T)
        (Finset.mem_univ T₀))
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < (Fintype.card ι : ℝ) * (2 * Cmax + 1) := by positivity
  let δ : ℝ := r / ((Fintype.card ι : ℝ) * (2 * Cmax + 1))
  refine ⟨δ, div_pos hr_pos hden_pos, fun c hc ↦ ?_⟩
  let Ac := slodStiffness E M S hmem Vtilde hclosed c
  have hAc_herm : Ac.IsHermitian := by
    dsimp only [Ac]; rw [slodStiffness_def]; exact stiffnessMatrix_isHermitian E _
  have hentry : ∀ T₁ T₂ : ι, ‖(Ac - A₀) T₁ T₂‖ ≤ 2 * Cmax * δ := by
    intro T₁ T₂
    rw [Matrix.sub_apply, Real.norm_eq_abs]
    have h1 := abs_slodStiffness_sub_lodStiffness_le E M S hmem Vtilde hclosed hD c hc T₁ T₂
    have hT₁ : slodPerturbConst E M S hmem Vtilde hclosed T₁ ≤ Cmax :=
      Finset.le_sup' (fun T : ι ↦ slodPerturbConst E M S hmem Vtilde hclosed T) (Finset.mem_univ T₁)
    have hT₂ : slodPerturbConst E M S hmem Vtilde hclosed T₂ ≤ Cmax :=
      Finset.le_sup' (fun T : ι ↦ slodPerturbConst E M S hmem Vtilde hclosed T) (Finset.mem_univ T₂)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (div_pos hr_pos hden_pos).le)
  have hnorm_sub : ‖Ac - A₀‖ ≤ r := by
    have h1 : ‖Ac - A₀‖ ≤ (Fintype.card ι : ℝ) * (2 * Cmax * δ) :=
      Matrix.l2_opNorm_le_card_mul_of_entry_le (by positivity) hentry
    refine h1.trans ?_
    have hle : (Fintype.card ι : ℝ) * (2 * Cmax * δ) ≤
        (Fintype.card ι : ℝ) * ((2 * Cmax + 1) * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith)
        (div_pos hr_pos hden_pos).le) hcard_pos.le
    refine hle.trans_eq ?_
    dsimp only [δ]
    field_simp [hcard_pos.ne', (show (0 : ℝ) < 2 * Cmax + 1 by linarith).ne']
  have hnorm_sub' : ‖A₀ - Ac‖ ≤ (1 / 2 : ℝ) * lmin := by
    rw [norm_sub_rev]; exact hnorm_sub.trans (by linarith)
  have hAc_pd : Ac.PosDef :=
    hA.posDef_of_l2_opNorm_sub_le hAc_herm (by norm_num : (1 / 2 : ℝ) < 1) hnorm_sub'
  refine ⟨hAc_pd, ?_⟩
  have hlmin_c_ge : (1 / 2 : ℝ) * lmin ≤ hAc_pd.isHermitian.minEigenvalue := by
    have h1 := hA.one_sub_mul_minEigenvalue_le hAc_herm hnorm_sub'
    simpa [lmin] using (by linarith : (1 / 2 : ℝ) * lmin ≤ (1 - 1 / 2) * lmin).trans h1
  have hlmin_c_pos : 0 < hAc_pd.isHermitian.minEigenvalue := hAc_pd.minEigenvalue_pos
  have hmin_diff : |hAc_pd.isHermitian.minEigenvalue - lmin| ≤ r :=
    (hAc_pd.isHermitian.abs_minEigenvalue_sub_le_l2_opNorm hA.isHermitian).trans hnorm_sub
  have hmax_diff : |hAc_pd.isHermitian.maxEigenvalue - lmax| ≤ r :=
    (hAc_pd.isHermitian.abs_maxEigenvalue_sub_le_l2_opNorm hA.isHermitian).trans hnorm_sub
  rw [l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hAc_pd,
    l2CondNumber_eq_maxEigenvalue_div_minEigenvalue hA]
  have hcond_eq :
      hAc_pd.isHermitian.maxEigenvalue / hAc_pd.isHermitian.minEigenvalue - lmax / lmin =
        ((hAc_pd.isHermitian.maxEigenvalue - lmax) * lmin +
          lmax * (lmin - hAc_pd.isHermitian.minEigenvalue)) /
        (hAc_pd.isHermitian.minEigenvalue * lmin) := by
    field_simp [hlmin_c_pos.ne', hlmin_pos.ne']; ring
  rw [hcond_eq, abs_div, abs_of_pos (mul_pos hlmin_c_pos hlmin_pos)]
  have hnum_le :
      |(hAc_pd.isHermitian.maxEigenvalue - lmax) * lmin +
        lmax * (lmin - hAc_pd.isHermitian.minEigenvalue)| ≤ (lmin + lmax) * r := by
    calc |(hAc_pd.isHermitian.maxEigenvalue - lmax) * lmin +
            lmax * (lmin - hAc_pd.isHermitian.minEigenvalue)|
        ≤ |(hAc_pd.isHermitian.maxEigenvalue - lmax) * lmin| +
            |lmax * (lmin - hAc_pd.isHermitian.minEigenvalue)| := abs_add_le _ _
      _ = |hAc_pd.isHermitian.maxEigenvalue - lmax| * lmin +
            lmax * |hAc_pd.isHermitian.minEigenvalue - lmin| := by
            rw [abs_mul, abs_mul, abs_of_pos hlmin_pos, abs_of_pos hlmax_pos, abs_sub_comm lmin]
      _ ≤ r * lmin + lmax * r :=
            add_le_add (mul_le_mul_of_nonneg_right hmax_diff hlmin_pos.le)
              (mul_le_mul_of_nonneg_left hmin_diff hlmax_pos.le)
      _ = (lmin + lmax) * r := by ring
  have hden_ge : (1 / 2 : ℝ) * lmin ^ 2 ≤ hAc_pd.isHermitian.minEigenvalue * lmin := by nlinarith
  have hquot_le :
      |(hAc_pd.isHermitian.maxEigenvalue - lmax) * lmin +
          lmax * (lmin - hAc_pd.isHermitian.minEigenvalue)| /
        (hAc_pd.isHermitian.minEigenvalue * lmin) ≤
      ((lmin + lmax) * r) / ((1 / 2 : ℝ) * lmin ^ 2) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
  have hfinal : ((lmin + lmax) * r) / ((1 / 2 : ℝ) * lmin ^ 2) ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hr_le_eps hsum_pos.le
    have hsimp : (lmin + lmax) * (ε * lmin ^ 2 / (4 * (lmin + lmax))) =
        ε / 2 * (1 / 2 * lmin ^ 2) := by field_simp [hsum_pos.ne']; ring
    linarith
  linarith

/-- **Condition-number continuity stated directly via the $L^\infty$ stability condition**: as
$\max_{T \in \mathcal{T}_\ell} \|z_T^{-1} \Pi_\ell \hat{\theta}^{\mathrm{SLOD}}_{T,\ell} -
\chi_T\|_{L^\infty(\Omega)} \to 0$, $\mathbb{A}^{\mathrm{SLOD},\ell}$ remains positive definite
and $\kappa(\mathbb{A}^{\mathrm{SLOD},\ell}) \to \kappa(\mathbb{A}^{\mathrm{LOD},\ell})$. -/
theorem tendsto_l2CondNumber_slodStiffness_of_linfty [Nonempty ι]
    (hD : ∀ T : ι, (lodSchurMatrix E M (S T) (Vtilde T) (hclosed T)).PosDef)
    (hA : (lodStiffness E M S hmem Vtilde hclosed).PosDef) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ c : ∀ T : ι, {K : {K : ι // K ∈ S T} // K ≠ ⟨T, hmem T⟩} → ℝ,
        (∀ T : ι,
          eLpNorm
            ((slodStabilityWeight E M (S T) (Vtilde T) (hclosed T) ⟨T, hmem T⟩ (c T))⁻¹ •
                M.l2Proj (W1p.value (slodNormalized E M (S T) (Vtilde T) (hclosed T)
                  ⟨T, hmem T⟩ (c T) : W1p volume E.domain 2)) -
              M.cellIndicator T) ⊤ (volume.restrict E.domSet) ≤ ENNReal.ofReal δ) →
        (slodStiffness E M S hmem Vtilde hclosed c).PosDef ∧
          |(slodStiffness E M S hmem Vtilde hclosed c).l2CondNumber -
            (lodStiffness E M S hmem Vtilde hclosed).l2CondNumber| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    tendsto_l2CondNumber_slodStiffness E M S hmem Vtilde hclosed hD hA ε hε
  refine ⟨δ, hδ_pos, fun c hlinf ↦ hδ c fun T K ↦ ?_⟩
  exact (slod_stability_linfty_iff E M (S T) (Vtilde T) (hclosed T) (hD T) ⟨T, hmem T⟩ (c T)
    hδ_pos.le).mp (hlinf T) K

end PatchFamily

end AppendixSLODStability

end Papers.arxiv_2407_18671
