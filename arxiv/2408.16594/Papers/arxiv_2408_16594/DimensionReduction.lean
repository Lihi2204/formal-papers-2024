module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Flock, Y Dong, F Uribe, O Zahm,
   "Continuous Gaussian mixture solution for linear Bayesian inversion with application to
   Laplace priors", arXiv:2408.16594, https://arxiv.org/abs/2408.16594, DOI:
   https://doi.org/10.1088/1361-6420/add6cf. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.ExponentialPoincare
public import PaperLib.Statistics.Bayesian.MixtureHellinger
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Papers.arxiv_2408_16594.LaplaceCalculus

import PaperLib.Optimization.Conic.SymmetricKronecker

/-!
# Coordinate Splitting, CCS Mixing Approximation & Log-Coordinate Schur Reduction

This module formalizes Section 3.2.1 (Equations `(19)`--`(25)` and `Algorithm 2`) and Appendix C.3
(`\label{proof:CCS_pos_mixing_lap}`, Equation `(36)`) of Flock, Dong, Uribe, and Zahm
(`arXiv:2408.16594v7`) under standard Lean axioms:

1. **Coordinate splitting & permutation decomposition (`Section 3.2.1`, Equation `(19)`)**:
   `coordSplitEquiv`, `coordSplitPerm`, `selectRows`, `unselectRows`, orthogonality, and
   coordinate reconstruction (`Algorithm 2` and `Algorithm 3`).
2. **CCS-approximated posterior mixing density & certified Hellinger bound (`Section 3.2.1`,
   Equations `(20)`--`(25)`)**:
   `optimalReducedLike`, `ccsMarginalMixingDensity`, `ccsJointMixingDensity`,
   `ccsApproxPosteriorDensity`, `ccsDiagnostic`, `ccsMCDiagnostic`, `ccsHellingerBound`, and the
   certified Hellinger error bounds `ccs_mixing_densityHellingerSq_le` and
   `ccs_posterior_densityHellingerSq_le`.
3. **Log-coordinate transform & Schur complement reduction (`Appendix C.3`, Equations `(24)`,
   `(36)`)**:
   `logCoordTransform`, `logPosteriorMixingLogCoord`, `gradLogPosteriorMixingLogCoord`, and
   `ccsSchurComplement`, with the Jacobian identity, coordinate partial derivative formula, and
   $r \times r$ block determinant and inverse formulas.
-/

public section

noncomputable section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_16594

/-! ### Section 3.2.1 (Equation `(19)`): Coordinate Splitting & Permutation Decomposition -/

section CoordinateSplitting

variable {d : Type*} [DecidableEq d]

/-- Canonical coordinate-splitting equivalence `{i // i ∈ I} ⊕ {j // j ∉ I} ≃ d`
(`Section 3.2.1`, Equation `(19)`). -/
def coordSplitEquiv (I : Finset d) : {i // i ∈ I} ⊕ {j // j ∉ I} ≃ d where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun k := if hk : k ∈ I then Sum.inl ⟨k, hk⟩ else Sum.inr ⟨k, hk⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · simp [hi]
    · simp [hj]
  right_inv k := by by_cases hk : k ∈ I <;> simp [hk]

/-- Evaluation of `coordSplitEquiv` on `Sum.inl`. -/
@[simp] theorem coordSplitEquiv_apply_inl (I : Finset d) (i : {i // i ∈ I}) :
    coordSplitEquiv I (Sum.inl i) = i.1 := by unfold coordSplitEquiv; rfl

/-- Evaluation of `coordSplitEquiv` on `Sum.inr`. -/
@[simp] theorem coordSplitEquiv_apply_inr (I : Finset d) (j : {j // j ∉ I}) :
    coordSplitEquiv I (Sum.inr j) = j.1 := by unfold coordSplitEquiv; rfl

/-- Evaluation of `(coordSplitEquiv I).symm`. -/
theorem coordSplitEquiv_symm_apply (I : Finset d) (k : d) :
    (coordSplitEquiv I).symm k = if hk : k ∈ I then Sum.inl ⟨k, hk⟩ else Sum.inr ⟨k, hk⟩ := by
  unfold coordSplitEquiv; rfl

/-- Coordinate-splitting permutation matrix $P \in \mathbb{R}^{(\mathcal{I} \oplus \mathcal{J})
\times d}$ (`Section 3.2.1`, Equation `(19)`). -/
def coordSplitPerm (I : Finset d) : Matrix ({i // i ∈ I} ⊕ {j // j ∉ I}) d ℝ :=
  Matrix.of fun u k ↦ if coordSplitEquiv I u = k then 1 else 0

/-- Entrywise evaluation of `coordSplitPerm`. -/
@[simp] theorem coordSplitPerm_apply (I : Finset d) (u : {i // i ∈ I} ⊕ {j // j ∉ I}) (k : d) :
    coordSplitPerm I u k = if coordSplitEquiv I u = k then 1 else 0 := by
  unfold coordSplitPerm; rfl

/-- Selected-coordinate row selector $P_{\mathcal{I}} \in \mathbb{R}^{r \times d}$
(`Appendix C.2`, line 1255). -/
def selectRows (I : Finset d) : Matrix {i // i ∈ I} d ℝ :=
  Matrix.of fun i k ↦ if i.1 = k then 1 else 0

/-- Entrywise evaluation of `selectRows`. -/
@[simp] theorem selectRows_apply (I : Finset d) (i : {i // i ∈ I}) (k : d) :
    selectRows I i k = if i.1 = k then 1 else 0 := by unfold selectRows; rfl

/-- Unselected-coordinate row selector $P_{\mathcal{J}} \in \mathbb{R}^{(d - r) \times d}$
(`Appendix C.2`, line 1255). -/
def unselectRows (I : Finset d) : Matrix {j // j ∉ I} d ℝ :=
  Matrix.of fun j k ↦ if j.1 = k then 1 else 0

/-- Entrywise evaluation of `unselectRows`. -/
@[simp] theorem unselectRows_apply (I : Finset d) (j : {j // j ∉ I}) (k : d) :
    unselectRows I j k = if j.1 = k then 1 else 0 := by unfold unselectRows; rfl

variable [Fintype d]

private lemma rowSelector_mul_transpose_apply {α β : Type*} (f : α → d) (g : β → d)
    (a : α) (b : β) :
    ((Matrix.of fun x k ↦ if f x = k then (1 : ℝ) else 0) *
      (Matrix.of fun y k ↦ if g y = k then (1 : ℝ) else 0)ᵀ) a b =
      if f a = g b then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (f a)]; simp [eq_comm]

/-- Right orthogonality $P P^\top = I$ of `coordSplitPerm I`. -/
theorem coordSplitPerm_mul_transpose (I : Finset d) :
    coordSplitPerm I * (coordSplitPerm I)ᵀ = 1 := by
  ext u₁ u₂; unfold coordSplitPerm; rw [rowSelector_mul_transpose_apply]
  simp only [Matrix.one_apply, (coordSplitEquiv I).injective.eq_iff]

/-- Left orthogonality $P^\top P = I$ of `coordSplitPerm I`. -/
theorem coordSplitPerm_transpose_mul (I : Finset d) :
    (coordSplitPerm I)ᵀ * coordSplitPerm I = 1 := by
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, Matrix.one_apply]
  rw [Fintype.sum_equiv (coordSplitEquiv I) _
    (fun x ↦ (if x = k₁ then (1 : ℝ) else 0) * if x = k₂ then 1 else 0) (fun _ ↦ rfl)]
  simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' Finset.univ k₁]; simp

/-- Orthogonality of `coordSplitPerm I`: both $P P^\top = I$ and $P^\top P = I$. -/
theorem coordSplitPerm_orthogonal (I : Finset d) :
    coordSplitPerm I * (coordSplitPerm I)ᵀ = 1 ∧ (coordSplitPerm I)ᵀ * coordSplitPerm I = 1 :=
  ⟨coordSplitPerm_mul_transpose I, coordSplitPerm_transpose_mul I⟩

/-- Forward action $P w = [w_{\mathcal{I}}; w_{\mathcal{J}}]$ (`Section 3.2.1`, Equation `(19)`).
-/
theorem coordSplitPerm_mulVec (I : Finset d) (w : d → ℝ) :
    coordSplitPerm I *ᵥ w =
      Sum.elim (fun i : {i // i ∈ I} ↦ w i.1) (fun j : {j // j ∉ I} ↦ w j.1) := by
  ext u; simp only [mulVec, dotProduct, coordSplitPerm_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ (coordSplitEquiv I u)]; rcases u with i | j <;> simp

/-- Action of the selected-coordinate selector $P_{\mathcal{I}} w = w_{\mathcal{I}}$. -/
theorem selectRows_mulVec (I : Finset d) (w : d → ℝ) :
    selectRows I *ᵥ w = fun i : {i // i ∈ I} ↦ w i.1 := by
  ext i; simp only [mulVec, dotProduct, selectRows_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ i.1]; simp

/-- Action of the unselected-coordinate selector $P_{\mathcal{J}} w = w_{\mathcal{J}}$. -/
theorem unselectRows_mulVec (I : Finset d) (w : d → ℝ) :
    unselectRows I *ᵥ w = fun j : {j // j ∉ I} ↦ w j.1 := by
  ext j; simp only [mulVec, dotProduct, unselectRows_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ j.1]; simp

/-- Coordinate reconstruction $P^\top [w_{\mathcal{I}}; w_{\mathcal{J}}]$ (`Algorithm 2`, line 626;
`Algorithm 3`, line 687). -/
theorem coordSplitPerm_transpose_mulVec (I : Finset d) (w_I : {i // i ∈ I} → ℝ)
    (w_J : {j // j ∉ I} → ℝ) (k : d) :
    ((coordSplitPerm I)ᵀ *ᵥ Sum.elim w_I w_J) k =
      if hk : k ∈ I then w_I ⟨k, hk⟩ else w_J ⟨k, hk⟩ := by
  simp only [mulVec, dotProduct, Matrix.transpose_apply, coordSplitPerm_apply]
  rw [Fintype.sum_equiv (coordSplitEquiv I) _
    (fun x ↦ (if x = k then (1 : ℝ) else 0) * Sum.elim w_I w_J ((coordSplitEquiv I).symm x))
    (fun u ↦ by simp)]
  simp only [ite_mul, one_mul, zero_mul]; rw [Finset.sum_ite_eq' Finset.univ k]
  simp only [Finset.mem_univ, ↓reduceIte, coordSplitEquiv_symm_apply]
  by_cases hk : k ∈ I <;> simp [hk]

/-- Re-combining restricted blocks $(w_{\mathcal{I}}, w_{\mathcal{J}})$ via
$P^\top [w_{\mathcal{I}}; w_{\mathcal{J}}]$ recovers $w$. -/
theorem coordSplitPerm_transpose_mulVec_restrict (I : Finset d) (w : d → ℝ) :
    (coordSplitPerm I)ᵀ *ᵥ
      Sum.elim (fun i : {i // i ∈ I} ↦ w i.1) (fun j : {j // j ∉ I} ↦ w j.1) = w := by
  ext k; rw [coordSplitPerm_transpose_mulVec]; by_cases hk : k ∈ I <;> simp [hk]

/-- Selected rows are orthonormal: $P_{\mathcal{I}} P_{\mathcal{I}}^\top = I_r$. -/
theorem selectRows_mul_transpose (I : Finset d) : selectRows I * (selectRows I)ᵀ = 1 := by
  ext i₁ i₂; unfold selectRows; rw [rowSelector_mul_transpose_apply]
  simp only [Matrix.one_apply, Subtype.ext_iff]

/-- Unselected rows are orthonormal: $P_{\mathcal{J}} P_{\mathcal{J}}^\top = I_{d-r}$. -/
theorem unselectRows_mul_transpose (I : Finset d) : unselectRows I * (unselectRows I)ᵀ = 1 := by
  ext j₁ j₂; unfold unselectRows; rw [rowSelector_mul_transpose_apply]
  simp only [Matrix.one_apply, Subtype.ext_iff]

/-- Selected and unselected rows are orthogonal: $P_{\mathcal{I}} P_{\mathcal{J}}^\top = 0$. -/
theorem selectRows_mul_unselectRows_transpose (I : Finset d) :
    selectRows I * (unselectRows I)ᵀ = 0 := by
  ext i j; unfold selectRows unselectRows; rw [rowSelector_mul_transpose_apply]
  simp [show i.1 ≠ j.1 from fun h ↦ j.2 (h ▸ i.2)]

/-- Unselected and selected rows are orthogonal: $P_{\mathcal{J}} P_{\mathcal{I}}^\top = 0$. -/
theorem unselectRows_mul_selectRows_transpose (I : Finset d) :
    unselectRows I * (selectRows I)ᵀ = 0 := by
  ext j i; unfold unselectRows selectRows; rw [rowSelector_mul_transpose_apply]
  simp [show j.1 ≠ i.1 from fun h ↦ j.2 (h ▸ i.2)]

private lemma coordSplitPerm_conj_apply (I : Finset d) (M : Matrix d d ℝ)
    (u₁ u₂ : {i // i ∈ I} ⊕ {j // j ∉ I}) :
    (coordSplitPerm I * M * (coordSplitPerm I)ᵀ) u₁ u₂ =
      M (coordSplitEquiv I u₁) (coordSplitEquiv I u₂) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, ite_mul, mul_ite,
    one_mul, zero_mul, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ (coordSplitEquiv I u₂)]; simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_ite_eq Finset.univ (coordSplitEquiv I u₁)]; simp

private lemma det_coordSplitPerm_conj (I : Finset d) (M : Matrix d d ℝ) :
    (coordSplitPerm I * M * (coordSplitPerm I)ᵀ).det = M.det := by
  rw [show coordSplitPerm I * M * (coordSplitPerm I)ᵀ =
      M.reindex (coordSplitEquiv I).symm (coordSplitEquiv I).symm from
    Matrix.ext fun u₁ u₂ ↦ by simp [coordSplitPerm_conj_apply], Matrix.det_reindex_self]

private lemma inv_coordSplitPerm_conj (I : Finset d) (M : Matrix d d ℝ)
    (B : Matrix ({i // i ∈ I} ⊕ {j // j ∉ I}) ({i // i ∈ I} ⊕ {j // j ∉ I}) ℝ)
    (hB : IsUnit B) (hconj : coordSplitPerm I * M * (coordSplitPerm I)ᵀ = B) :
    M⁻¹ = (coordSplitPerm I)ᵀ * B⁻¹ * coordSplitPerm I := by
  have hB_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)
  have hM_eq : M = (coordSplitPerm I)ᵀ * B * coordSplitPerm I := by
    rw [← hconj]; simp only [← Matrix.mul_assoc, coordSplitPerm_transpose_mul, Matrix.one_mul]
    simp only [Matrix.mul_assoc, coordSplitPerm_transpose_mul, Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  calc M * ((coordSplitPerm I)ᵀ * B⁻¹ * coordSplitPerm I)
      = (coordSplitPerm I)ᵀ * (B * (coordSplitPerm I * (coordSplitPerm I)ᵀ) * B⁻¹) *
          coordSplitPerm I := by rw [hM_eq]; simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [coordSplitPerm_mul_transpose, Matrix.mul_one, hB_inv, Matrix.mul_one,
          coordSplitPerm_transpose_mul]

end CoordinateSplitting

/-! ### Section 3.2.1 (Equations `(20)`--`(25)`): CCS Mixing Density & Certified Hellinger Bound -/

section CCSDiagnostics

/-- CCS coordinate sensitivity diagnostic
$h_i = \frac{1}{\lambda_i^2} \int \left(\frac{\partial \log \pi(y \mid w)}{\partial w_i}\right)^2
\pi(w \mid y)\,\mathrm{d}\psi_0(w)$ (`Section 3.2.1`, Equation `(25)`). -/
def ccsDiagnostic {W : Type*} [MeasurableSpace W] {d : Type*} (ψ₀ : Measure W) (lam : d → ℝ)
    (dLogLikeW : d → W → ℝ) (πW_post : W → ℝ) (i : d) : ℝ :=
  (1 / (lam i) ^ 2) * ∫ w, (dLogLikeW i w) ^ 2 * πW_post w ∂ψ₀

/-- Nonnegativity of `ccsDiagnostic` whenever the posterior mixing density is nonnegative. -/
theorem ccsDiagnostic_nonneg {W : Type*} [MeasurableSpace W] {d : Type*} (ψ₀ : Measure W)
    (lam : d → ℝ) (dLogLikeW : d → W → ℝ) {πW_post : W → ℝ} (hπ : ∀ w, 0 ≤ πW_post w) (i : d) :
    0 ≤ ccsDiagnostic ψ₀ lam dLogLikeW πW_post i :=
  mul_nonneg (by positivity) (integral_nonneg fun w ↦ mul_nonneg (sq_nonneg _) (hπ w))

/-- Monte Carlo diagnostic estimator $\tilde h_i$ (`Section 3.2.1`, line 588). -/
def ccsMCDiagnostic {W : Type*} {d : Type*} (lam : d → ℝ) (dLogLikeW : d → W → ℝ) (N : ℕ)
    (samples : Fin N → W) (i : d) : ℝ :=
  (1 / ((N : ℝ) * (lam i) ^ 2)) * ∑ j : Fin N, (dLogLikeW i (samples j)) ^ 2

/-- Nonnegativity of `ccsMCDiagnostic`. -/
theorem ccsMCDiagnostic_nonneg {W : Type*} {d : Type*} (lam : d → ℝ) (dLogLikeW : d → W → ℝ) (N : ℕ)
    (samples : Fin N → W) (i : d) : 0 ≤ ccsMCDiagnostic lam dLogLikeW N samples i :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end CCSDiagnostics

section CCSApproximation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Optimal reduced mixing likelihood $\tilde\pi_r(y \mid w_{\mathcal{I}}) =
\left(\int \sqrt{\pi(y \mid w_{\mathcal{I}}, w_{\mathcal{J}})}
\,\mathrm{d}\psi_{\mathcal{J}}(w_{\mathcal{J}})\right)^2$ (`Section 3.2.1`, Equation `(22)`). -/
def optimalReducedLike (I : Finset d) (lam : d → ℝ) (likeW : (d → ℝ) → ℝ)
    (w_I : {i // i ∈ I} → ℝ) : ℝ :=
  (∫ w_J : {j // j ∉ I} → ℝ, Real.sqrt (likeW ((coordSplitPerm I)ᵀ *ᵥ Sum.elim w_I w_J))
    ∂(Measure.pi fun j : {j // j ∉ I} ↦ ProbabilityTheory.expMeasure (lam j.1))) ^ 2

/-- `optimalReducedLike` is everywhere nonnegative. -/
theorem optimalReducedLike_nonneg (I : Finset d) (lam : d → ℝ) (likeW : (d → ℝ) → ℝ)
    (w_I : {i // i ∈ I} → ℝ) : 0 ≤ optimalReducedLike I lam likeW w_I := sq_nonneg _

/-- CCS approximate marginal posterior mixing density $\tilde\pi_r^{\mathrm{CCS}}(w_{\mathcal{I}}
\mid y)$ with respect to $\psi_{\mathcal{I}}$ (`Section 3.2.1`, Equation `(21)`). -/
def ccsMarginalMixingDensity (I : Finset d) (lam : d → ℝ) (likeW : (d → ℝ) → ℝ)
    (w_I : {i // i ∈ I} → ℝ) : ℝ :=
  optimalReducedLike I lam likeW w_I /
    ∫ u_I : {i // i ∈ I} → ℝ, optimalReducedLike I lam likeW u_I
      ∂(Measure.pi fun i : {i // i ∈ I} ↦ ProbabilityTheory.expMeasure (lam i.1))

/-- CCS approximate joint posterior mixing density $\tilde\pi_r^{\mathrm{CCS}}(w \mid y)$
with respect to $\psi_0$ (`Section 3.2.1`, Equation `(20)`). -/
def ccsJointMixingDensity (I : Finset d) (lam : d → ℝ) (likeW : (d → ℝ) → ℝ) (w : d → ℝ) : ℝ :=
  ccsMarginalMixingDensity I lam likeW (fun i : {i // i ∈ I} ↦ w i.1)

/-- CCS-approximated posterior density $\tilde\pi_r^{\mathrm{CCS}}(x \mid y)$
(`Section 3.2.1`, Equation `(23)`). -/
def ccsApproxPosteriorDensity {X : Type*} (ψ₀ : Measure (d → ℝ)) (I : Finset d)
    (lam : d → ℝ) (likeW : (d → ℝ) → ℝ) (πX_WY : (d → ℝ) → X → ℝ) (x : X) : ℝ :=
  ∫ w, πX_WY w x * ccsJointMixingDensity I lam likeW w ∂ψ₀

/-- Certified CCS squared Hellinger error bound $\varepsilon(r) = 2 \sum_{j \notin \mathcal{I}} h_j$
(`Section 3.2.1`, Equation `(24)`). -/
def ccsHellingerBound (I : Finset d) (h : d → ℝ) : ℝ :=
  2 * ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I), h j

/-- Nonnegativity of `ccsHellingerBound` when `0 ≤ h j` for `j ∉ I`. -/
theorem ccsHellingerBound_nonneg (I : Finset d) {h : d → ℝ} (hh : ∀ j ∉ I, 0 ≤ h j) :
    0 ≤ ccsHellingerBound I h :=
  mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj ↦ hh j (Finset.mem_filter.mp hj).2)

private lemma integral_pos_of_pos_on_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf_int : Integrable f μ) (hf_pos : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂μ := by
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ (hf_pos x).le) (Ne.symm fun hzero ↦ ?_)
  obtain ⟨x, hx⟩ :=
    ((integral_eq_zero_iff_of_nonneg (fun x ↦ (hf_pos x).le) hf_int).mp hzero).exists
  exact (hf_pos x).ne' hx

private lemma coordSplit_merge_update (I : Finset d) (w_I : {i // i ∈ I} → ℝ)
    (w_J : {j // j ∉ I} → ℝ) (j : {j // j ∉ I}) (t : ℝ) :
    (coordSplitPerm I)ᵀ *ᵥ Sum.elim w_I (Function.update w_J j t) =
      Function.update ((coordSplitPerm I)ᵀ *ᵥ Sum.elim w_I w_J) j.1 t := by
  ext k; rw [coordSplitPerm_transpose_mulVec, Function.update_apply]
  by_cases hk : k ∈ I
  · have hne : k ≠ j.1 := fun h ↦ j.2 (h ▸ hk); simp [hk, hne, coordSplitPerm_transpose_mulVec]
  · by_cases hkj : k = j.1
    · subst hkj; simp [hk]
    · have hsub : (⟨k, hk⟩ : {j // j ∉ I}) ≠ j := fun h ↦ hkj (congrArg Subtype.val h)
      simp [hk, hkj, hsub, coordSplitPerm_transpose_mulVec]

private lemma ccs_mixing_core (I : Finset d) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i)
    {logLikeW : (d → ℝ) → ℝ} {dLogLikeW : d → (d → ℝ) → ℝ}
    (hlog_meas : Measurable logLikeW) (hdlog_meas : ∀ i, Measurable (dLogLikeW i))
    (hlog_cont : ∀ (i : d) (w : d → ℝ),
      ContinuousOn (fun t ↦ logLikeW (Function.update w i t)) (Set.Ici 0))
    (hlog_deriv : ∀ (i : d) (w : d → ℝ) (t : ℝ), 0 < t →
      HasDerivAt (fun s ↦ logLikeW (Function.update w i s))
        (dLogLikeW i (Function.update w i t)) t)
    (hlike_int : Integrable (fun w ↦ Real.exp (logLikeW w))
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)))
    (hdlog_int : ∀ j, Integrable (fun w ↦ (dLogLikeW j w) ^ 2 * Real.exp (logLikeW w))
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i))) :
    let ψ₀ := Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)
    let likeW : (d → ℝ) → ℝ := fun w ↦ Real.exp (logLikeW w)
    let πW_post : (d → ℝ) → ℝ := fun w ↦ likeW w / ∫ u, likeW u ∂ψ₀
    Measurable πW_post ∧ Measurable (ccsJointMixingDensity I lam likeW) ∧
      (∀ w, 0 ≤ πW_post w) ∧ (∀ w, 0 ≤ ccsJointMixingDensity I lam likeW w) ∧
      (∫ w, πW_post w ∂ψ₀ = 1) ∧ (∫ w, ccsJointMixingDensity I lam likeW w ∂ψ₀ = 1) ∧
      ProbabilityTheory.densityHellingerSq ψ₀ πW_post (ccsJointMixingDensity I lam likeW) ≤
        ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I),
          ccsDiagnostic ψ₀ lam dLogLikeW πW_post j := by
  intro ψ₀ likeW πW_post
  let Z := ∫ u, likeW u ∂ψ₀
  let μ : d → Measure ℝ := fun i ↦ ProbabilityTheory.expMeasure (lam i)
  have _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ isProbabilityMeasure_expMeasure (hlam i)
  have _ : IsProbabilityMeasure ψ₀ := inferInstance
  let ψ_I : Measure ({i // i ∈ I} → ℝ) :=
    Measure.pi fun i : {i // i ∈ I} ↦ ProbabilityTheory.expMeasure (lam i.1)
  let ψ_J : Measure ({j // j ∉ I} → ℝ) :=
    Measure.pi fun j : {j // j ∉ I} ↦ ProbabilityTheory.expMeasure (lam j.1)
  have _ : IsProbabilityMeasure ψ_I := inferInstance
  have _ : IsProbabilityMeasure ψ_J := inferInstance
  let merge : ({i // i ∈ I} → ℝ) → ({j // j ∉ I} → ℝ) → (d → ℝ) :=
    fun w_I w_J ↦ (coordSplitPerm I)ᵀ *ᵥ Sum.elim w_I w_J
  have hmerge_meas : Measurable (Function.uncurry merge) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    simp only [Function.uncurry, merge, coordSplitPerm_transpose_mulVec]
    by_cases hk : k ∈ I
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, hk⟩ : {i // i ∈ I})).comp measurable_fst
    · simp only [hk, ↓reduceDIte]
      exact (measurable_pi_apply (⟨k, hk⟩ : {j // j ∉ I})).comp measurable_snd
  have hZ_pos : 0 < Z := integral_pos_of_pos_on_prob hlike_int fun w ↦ Real.exp_pos (logLikeW w)
  let mp := MeasureTheory.measurePreserving_piEquivPiSubtypeProd μ (fun k ↦ k ∈ I)
  have hmp_map : Measure.map (Function.uncurry merge) (ψ_I.prod ψ_J) = ψ₀ := by
    have hprod_eq : ψ_I.prod ψ_J =
        Measure.map (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : d ↦ ℝ) (fun k ↦ k ∈ I)) ψ₀ := by
      convert mp.map_eq.symm
    rw [hprod_eq, Measure.map_map hmerge_meas mp.measurable,
      show (Function.uncurry merge ∘
          MeasurableEquiv.piEquivPiSubtypeProd (fun _ : d ↦ ℝ) (fun k ↦ k ∈ I)) = id from
        funext fun w ↦ funext fun k ↦ by
          dsimp only [Function.comp_apply, Function.uncurry, id_eq, merge,
            MeasurableEquiv.piEquivPiSubtypeProd_apply]
          rw [coordSplitPerm_transpose_mulVec]; by_cases hk : k ∈ I <;> simp [hk], Measure.map_id]
  have hlike_prod :
      Integrable (fun q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ) ↦ likeW (merge q.1 q.2))
        (ψ_I.prod ψ_J) :=
    (integrable_map_measure (Real.continuous_exp.measurable.comp hlog_meas).aestronglyMeasurable
      hmerge_meas.aemeasurable).mp (hmp_map.symm ▸ hlike_int)
  have hdlog_prod : ∀ j : d, Integrable
      (fun q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ) ↦
        (dLogLikeW j (merge q.1 q.2)) ^ 2 * likeW (merge q.1 q.2)) (ψ_I.prod ψ_J) := fun j ↦
    (integrable_map_measure (((hdlog_meas j).pow_const 2).mul
      (Real.continuous_exp.measurable.comp hlog_meas)).aestronglyMeasurable
      hmerge_meas.aemeasurable).mp (hmp_map.symm ▸ hdlog_int j)
  have hpoincare_ae : ∀ᵐ w_I ∂ψ_I,
      optimalReducedLike I lam likeW w_I ≤ (∫ w_J, likeW (merge w_I w_J) ∂ψ_J) ∧
        (∫ w_J, likeW (merge w_I w_J) ∂ψ_J) - optimalReducedLike I lam likeW w_I ≤
          ∑ j : {j // j ∉ I}, (1 / (lam j.1) ^ 2) *
            ∫ w_J, (dLogLikeW j.1 (merge w_I w_J)) ^ 2 * likeW (merge w_I w_J) ∂ψ_J := by
    filter_upwards [hlike_prod.prod_right_ae,
      ae_all_iff.mpr fun j : {j // j ∉ I} ↦ (hdlog_prod j.1).prod_right_ae] with w_I hL_int hdL_int
    let g : ({j // j ∉ I} → ℝ) → ℝ := fun w_J ↦ Real.sqrt (likeW (merge w_I w_J))
    let dg : {j // j ∉ I} → ({j // j ∉ I} → ℝ) → ℝ :=
      fun j w_J ↦ (1 / 2 : ℝ) * dLogLikeW j.1 (merge w_I w_J) * g w_J
    have hmerge_I : Measurable (merge w_I) :=
      hmerge_meas.comp (measurable_const.prodMk measurable_id)
    have hg_meas : Measurable g :=
      Real.continuous_sqrt.measurable.comp
        ((Real.continuous_exp.measurable.comp hlog_meas).comp hmerge_I)
    have hg_sq : (fun w_J ↦ g w_J ^ 2) = fun w_J ↦ likeW (merge w_I w_J) :=
      funext fun _ ↦ Real.sq_sqrt (Real.exp_nonneg _)
    have hg_mem : MemLp g 2 ψ_J :=
      (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr (hg_sq ▸ hL_int)
    have hdg_sq : ∀ j : {j // j ∉ I}, (fun w_J ↦ (dg j w_J) ^ 2) =
        fun w_J ↦ (1 / 4 : ℝ) * ((dLogLikeW j.1 (merge w_I w_J)) ^ 2 * likeW (merge w_I w_J)) :=
      fun j ↦ funext fun w_J ↦ by
        dsimp only [dg, g]; rw [mul_pow, mul_pow, Real.sq_sqrt (Real.exp_nonneg _)]; ring
    have hupd_eq : ∀ (j : {j // j ∉ I}) (w_J : {j // j ∉ I} → ℝ) (t : ℝ),
        g (Function.update w_J j t) =
          Real.exp (logLikeW (Function.update (merge w_I w_J) j.1 t) / 2) := fun j w_J t ↦ by
      dsimp only [g, merge, likeW]
      rw [coordSplit_merge_update, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    have hvar_le := MeasureTheory.Measure.variance_pi_expMeasure_le
      (df := dg) (fun j : {j // j ∉ I} ↦ hlam j.1) hg_meas
      (fun j w_J ↦ by
        rw [funext (hupd_eq j w_J)]
        exact Real.continuous_exp.comp_continuousOn ((hlog_cont j.1 (merge w_I w_J)).div_const 2))
      (fun j w_J t ht ↦ by
        rw [funext (hupd_eq j w_J)]
        convert ((hlog_deriv j.1 (merge w_I w_J) t ht).div_const 2).exp using 1
        dsimp only [dg, g, merge, likeW]
        rw [coordSplit_merge_update, Real.sqrt_eq_rpow, ← Real.exp_mul, div_eq_mul_inv]; ring_nf)
      hg_mem (fun j ↦ (memLp_two_iff_integrable_sq
        ((measurable_const.mul ((hdlog_meas j.1).comp hmerge_I)).mul
          hg_meas).aestronglyMeasurable).mpr (by
            simpa only [Pi.mul_apply, Function.comp_apply, dg, mul_pow, Real.sq_sqrt
              (Real.exp_nonneg _), ← hdg_sq j] using (hdL_int j).const_mul (1 / 4 : ℝ)))
    have hvar_eq : variance g ψ_J =
        (∫ w_J, likeW (merge w_I w_J) ∂ψ_J) - optimalReducedLike I lam likeW w_I := by
      rw [variance_eq_sub hg_mem]; simp only [Pi.pow_apply, hg_sq, optimalReducedLike]; rfl
    have hvar_nn : 0 ≤ variance g ψ_J := variance_nonneg g ψ_J
    rw [hvar_eq] at hvar_le hvar_nn
    refine ⟨sub_nonneg.mp hvar_nn, hvar_le.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)⟩
    simp_rw [hdg_sq j]; rw [integral_const_mul]; ring
  have hred_meas : Measurable (optimalReducedLike I lam likeW) := by
    rw [show optimalReducedLike I lam likeW = fun w_I ↦
        (∫ w_J, Real.sqrt (likeW (merge w_I w_J)) ∂ψ_J) ^ 2 from funext fun _ ↦ rfl]
    have hmeas_uncurry :
        Measurable (Function.uncurry fun w_I w_J ↦ Real.sqrt (likeW (merge w_I w_J))) :=
      Real.continuous_sqrt.measurable.comp
        ((Real.continuous_exp.measurable.comp hlog_meas).comp hmerge_meas)
    exact (StronglyMeasurable.integral_prod_right
      hmeas_uncurry.stronglyMeasurable).measurable.pow_const 2
  have hred_int : Integrable (optimalReducedLike I lam likeW) ψ_I := by
    refine hlike_prod.integral_prod_left.mono' hred_meas.aestronglyMeasurable ?_
    filter_upwards [hpoincare_ae] with w_I hw_I
    rw [Real.norm_of_nonneg (optimalReducedLike_nonneg I lam likeW w_I)]; exact hw_I.1
  let Z_tilde : ℝ := ∫ w_I, optimalReducedLike I lam likeW w_I ∂ψ_I
  have hZtilde_pos : 0 < Z_tilde := by
    have hred_pos_ae : ∀ᵐ w_I ∂ψ_I, 0 < optimalReducedLike I lam likeW w_I := by
      filter_upwards [hlike_prod.prod_right_ae] with w_I hL_int
      have hsqrt_int : Integrable (fun w_J ↦ Real.sqrt (likeW (merge w_I w_J))) ψ_J := by
        refine (hL_int.add (integrable_const (1 : ℝ))).mono' (Real.continuous_sqrt.measurable.comp
          ((Real.continuous_exp.measurable.comp hlog_meas).comp
            (hmerge_meas.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable ?_
        filter_upwards with w_J; rw [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hsq := sq_nonneg (Real.sqrt (likeW (merge w_I w_J)) - 1)
        have hsq' := Real.sq_sqrt (Real.exp_nonneg (logLikeW (merge w_I w_J)))
        nlinarith
      exact sq_pos_of_pos
        (integral_pos_of_pos_on_prob hsqrt_int fun w_J ↦ Real.sqrt_pos.mpr (Real.exp_pos _))
    refine lt_of_le_of_ne
      (integral_nonneg fun w_I ↦ optimalReducedLike_nonneg I lam likeW w_I) (Ne.symm fun hzero ↦ ?_)
    obtain ⟨w_I, hw1, hw2⟩ := (((integral_eq_zero_iff_of_nonneg
      (fun w_I ↦ optimalReducedLike_nonneg I lam likeW w_I) hred_int).mp hzero).and
      hred_pos_ae).exists
    exact hw2.ne' hw1
  have hlike_meas : Measurable likeW := Real.continuous_exp.measurable.comp hlog_meas
  have hZ_eq_iter : Z = ∫ w_I, ∫ w_J, likeW (merge w_I w_J) ∂ψ_J ∂ψ_I := by
    dsimp only [Z]
    rw [← hmp_map, integral_map hmerge_meas.aemeasurable
      (hmp_map.symm ▸ hlike_meas.aestronglyMeasurable)]
    exact integral_prod (fun q ↦ likeW (merge q.1 q.2)) hlike_prod
  have hZtilde_le_Z : Z_tilde ≤ Z := by
    rw [hZ_eq_iter]; exact integral_mono_ae hred_int hlike_prod.integral_prod_left
      (hpoincare_ae.mono fun _ hw_I ↦ hw_I.1)
  have hp_meas : Measurable πW_post := (Real.continuous_exp.measurable.comp hlog_meas).div_const Z
  have hccs_meas : Measurable (ccsJointMixingDensity I lam likeW) :=
    (hred_meas.div_const Z_tilde).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
  have hp_nn : ∀ w, 0 ≤ πW_post w := fun _ ↦ div_nonneg (Real.exp_nonneg _) hZ_pos.le
  have hccs_nn : ∀ w, 0 ≤ ccsJointMixingDensity I lam likeW w := fun _ ↦
    div_nonneg (optimalReducedLike_nonneg I lam likeW _) hZtilde_pos.le
  have hp_int_one : ∫ w, πW_post w ∂ψ₀ = 1 := by
    dsimp only [πW_post]; rw [integral_div, div_self hZ_pos.ne']
  have hccs_int_one : ∫ w, ccsJointMixingDensity I lam likeW w ∂ψ₀ = 1 := by
    have hcongr : ∀ q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ),
        ccsJointMixingDensity I lam likeW (Function.uncurry merge q) =
          optimalReducedLike I lam likeW q.1 / Z_tilde := fun ⟨w_I, w_J⟩ ↦ by
      simp only [Function.uncurry_apply_pair, ccsJointMixingDensity, ccsMarginalMixingDensity,
        merge, coordSplitPerm_transpose_mulVec]
      congr 2; ext ⟨i, hi⟩; simp [hi]
    rw [← hmp_map,
      integral_map hmerge_meas.aemeasurable (hmp_map.symm ▸ hccs_meas.aestronglyMeasurable),
      integral_congr_ae (Filter.Eventually.of_forall hcongr),
      integral_prod _ ((hred_int.div_const Z_tilde).comp_fst ψ_J)]
    simp only [integral_const, probReal_univ, one_smul]; rw [integral_div, div_self hZtilde_pos.ne']
  have haff : (∫ w, Real.sqrt (πW_post w * ccsJointMixingDensity I lam likeW w) ∂ψ₀) =
      Real.sqrt (Z_tilde / Z) := by
    have hcongr : ∀ q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ),
        Real.sqrt (πW_post (Function.uncurry merge q) *
          ccsJointMixingDensity I lam likeW (Function.uncurry merge q)) =
        (1 / Real.sqrt (Z * Z_tilde)) *
          (Real.sqrt (optimalReducedLike I lam likeW q.1) *
            Real.sqrt (likeW (merge q.1 q.2))) := by
      intro ⟨w_I, w_J⟩
      have hmerge_I : (fun i : {i // i ∈ I} ↦ merge w_I w_J i.1) = w_I := by
        ext ⟨i, hi⟩; simp [merge, coordSplitPerm_transpose_mulVec, hi]
      dsimp only [Function.uncurry_apply_pair, πW_post, ccsJointMixingDensity,
        ccsMarginalMixingDensity]
      rw [hmerge_I,
        show (likeW (merge w_I w_J) / Z) * (optimalReducedLike I lam likeW w_I / Z_tilde) =
          (1 / (Z * Z_tilde)) * (optimalReducedLike I lam likeW w_I * likeW (merge w_I w_J)) by
          ring,
        Real.sqrt_mul (by positivity),
        Real.sqrt_mul (optimalReducedLike_nonneg I lam likeW w_I), one_div, Real.sqrt_inv, one_div]
    have hint_outer : Integrable (fun q : ({i // i ∈ I} → ℝ) × ({j // j ∉ I} → ℝ) ↦
        (1 / Real.sqrt (Z * Z_tilde)) *
          (Real.sqrt (optimalReducedLike I lam likeW q.1) *
            Real.sqrt (likeW (merge q.1 q.2)))) (ψ_I.prod ψ_J) := by
      refine (((hred_int.comp_fst ψ_J).add hlike_prod).div_const 2 |>.const_mul
        (1 / Real.sqrt (Z * Z_tilde))).mono'
        (measurable_const.mul ((Real.continuous_sqrt.measurable.comp
          (hred_meas.comp measurable_fst)).mul (Real.continuous_sqrt.measurable.comp
            ((Real.continuous_exp.measurable.comp hlog_meas).comp
              hmerge_meas)))).aestronglyMeasurable ?_
      filter_upwards with q
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
      simp only [Pi.add_apply]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsq := sq_nonneg (Real.sqrt (optimalReducedLike I lam likeW q.1) -
        Real.sqrt (likeW (merge q.1 q.2)))
      rw [sub_sq, Real.sq_sqrt (optimalReducedLike_nonneg I lam likeW q.1),
        Real.sq_sqrt (Real.exp_nonneg _)] at hsq
      linarith
    have hinner : ∀ w_I, (∫ w_J, (1 / Real.sqrt (Z * Z_tilde)) *
        (Real.sqrt (optimalReducedLike I lam likeW w_I) *
          Real.sqrt (likeW (merge w_I w_J))) ∂ψ_J) =
        (1 / Real.sqrt (Z * Z_tilde)) * optimalReducedLike I lam likeW w_I := fun w_I ↦ by
      rw [integral_const_mul, integral_const_mul, optimalReducedLike,
        Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _), sq]
    have hsqrt_prod_meas : AEStronglyMeasurable
        (fun w ↦ Real.sqrt (πW_post w * ccsJointMixingDensity I lam likeW w)) ψ₀ :=
      (Real.continuous_sqrt.measurable.comp (hp_meas.mul hccs_meas)).aestronglyMeasurable
    rw [← hmp_map, integral_map hmerge_meas.aemeasurable (hmp_map.symm ▸ hsqrt_prod_meas),
      integral_congr_ae (Filter.Eventually.of_forall hcongr), integral_prod _ hint_outer]
    simp_rw [hinner, integral_const_mul]
    change (1 / Real.sqrt (Z * Z_tilde)) * Z_tilde = Real.sqrt (Z_tilde / Z)
    rw [Real.sqrt_mul hZ_pos.le, Real.sqrt_div hZtilde_pos.le]
    nth_rw 2 [(Real.mul_self_sqrt hZtilde_pos.le).symm]
    field_simp [(Real.sqrt_pos.mpr hZ_pos).ne', (Real.sqrt_pos.mpr hZtilde_pos).ne']
  have hsqrt_ge : Z_tilde / Z ≤ Real.sqrt (Z_tilde / Z) := by
    calc Z_tilde / Z = Real.sqrt (Z_tilde / Z) * Real.sqrt (Z_tilde / Z) :=
          (Real.mul_self_sqrt (div_nonneg hZtilde_pos.le hZ_pos.le)).symm
      _ ≤ Real.sqrt (Z_tilde / Z) * 1 := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_one.mpr ((div_le_one hZ_pos).mpr hZtilde_le_Z)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Z_tilde / Z) := mul_one _
  have hZ_diff_le : Z - Z_tilde ≤ Z * ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I),
      ccsDiagnostic ψ₀ lam dLogLikeW πW_post j := by
    rw [show Z - Z_tilde =
        ∫ w_I, ((∫ w_J, likeW (merge w_I w_J) ∂ψ_J) - optimalReducedLike I lam likeW w_I) ∂ψ_I by
      rw [integral_sub hlike_prod.integral_prod_left hred_int, ← hZ_eq_iter]]
    let term : {j // j ∉ I} → ({i // i ∈ I} → ℝ) → ℝ := fun j w_I ↦
      (1 / (lam j.1) ^ 2) * ∫ w_J, (dLogLikeW j.1 (merge w_I w_J)) ^ 2 * likeW (merge w_I w_J) ∂ψ_J
    have hterm_int : ∀ j : {j // j ∉ I}, Integrable (term j) ψ_I := fun j ↦
      ((hdlog_prod j.1).integral_prod_left).const_mul _
    have hsum_int_and_eq : ∀ s : Finset {j // j ∉ I},
        Integrable (fun w_I ↦ ∑ j ∈ s, term j w_I) ψ_I ∧
          (∫ w_I, ∑ j ∈ s, term j w_I ∂ψ_I) = ∑ j ∈ s, ∫ w_I, term j w_I ∂ψ_I := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [show (fun w_I ↦ ∑ j ∈ insert a s, term j w_I) =
            fun w_I ↦ term a w_I + ∑ j ∈ s, term j w_I from funext fun _ ↦ Finset.sum_insert ha]
        exact ⟨(hterm_int a).add ih.1, by
          rw [integral_add (hterm_int a) ih.1, ih.2, Finset.sum_insert ha]⟩
    calc (∫ w_I, ((∫ w_J, likeW (merge w_I w_J) ∂ψ_J) - optimalReducedLike I lam likeW w_I) ∂ψ_I)
        ≤ ∫ w_I, ∑ j : {j // j ∉ I}, term j w_I ∂ψ_I :=
          integral_mono_ae (hlike_prod.integral_prod_left.sub hred_int)
            (hsum_int_and_eq Finset.univ).1 (hpoincare_ae.mono fun _ hw_I ↦ hw_I.2)
      _ = ∑ j : {j // j ∉ I}, (1 / (lam j.1) ^ 2) * ∫ w, (dLogLikeW j.1 w) ^ 2 * likeW w ∂ψ₀ := by
          rw [(hsum_int_and_eq Finset.univ).2]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [term]
          have hdlog_m : AEStronglyMeasurable (fun w ↦ (dLogLikeW j.1 w) ^ 2 * likeW w) ψ₀ :=
            (((hdlog_meas j.1).pow_const 2).mul
              (Real.continuous_exp.measurable.comp hlog_meas)).aestronglyMeasurable
          rw [integral_const_mul, ← integral_prod _ (hdlog_prod j.1), ← hmp_map,
            integral_map hmerge_meas.aemeasurable (hmp_map.symm ▸ hdlog_m)]; rfl
      _ = Z * ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I),
            ccsDiagnostic ψ₀ lam dLogLikeW πW_post j := by
          rw [← Finset.sum_subtype (Finset.univ.filter (fun k ↦ k ∉ I))
            (fun _ ↦ by simp) (fun k ↦ (1 / (lam k) ^ 2) * ∫ w, (dLogLikeW k w) ^ 2 * likeW w ∂ψ₀),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [ccsDiagnostic, πW_post]
          rw [show (fun w ↦ (dLogLikeW k w) ^ 2 * (likeW w / Z)) =
              fun w ↦ ((dLogLikeW k w) ^ 2 * likeW w) / Z from funext fun _ ↦ by ring,
            integral_div]; field_simp [hZ_pos.ne']
  have hmain : ProbabilityTheory.densityHellingerSq ψ₀ πW_post (ccsJointMixingDensity I lam likeW) ≤
      ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I), ccsDiagnostic ψ₀ lam dLogLikeW πW_post j := by
    rw [ProbabilityTheory.densityHellingerSq_eq_one_sub_integral_sqrt_mul
      (ae_of_all _ hp_nn) (ae_of_all _ hccs_nn) hp_int_one hccs_int_one, haff]
    have hsub : 1 - Z_tilde / Z = (Z - Z_tilde) / Z := by field_simp [hZ_pos.ne']
    exact (by linarith : 1 - Real.sqrt (Z_tilde / Z) ≤ (Z - Z_tilde) / Z).trans
      ((div_le_iff₀ hZ_pos).mpr (by linarith))
  exact ⟨hp_meas, hccs_meas, hp_nn, hccs_nn, hp_int_one, hccs_int_one, hmain⟩

/-- **Certified Hellinger error bound for the CCS-approximated posterior mixing density**
(`Section 3.2.1`, Equation `(24)`, line 573). -/
theorem ccs_mixing_densityHellingerSq_le (I : Finset d) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i)
    {logLikeW : (d → ℝ) → ℝ} {dLogLikeW : d → (d → ℝ) → ℝ}
    (hlog_meas : Measurable logLikeW) (hdlog_meas : ∀ i, Measurable (dLogLikeW i))
    (hlog_cont : ∀ (i : d) (w : d → ℝ),
      ContinuousOn (fun t ↦ logLikeW (Function.update w i t)) (Set.Ici 0))
    (hlog_deriv : ∀ (i : d) (w : d → ℝ) (t : ℝ), 0 < t →
      HasDerivAt (fun s ↦ logLikeW (Function.update w i s))
        (dLogLikeW i (Function.update w i t)) t)
    (hlike_int : Integrable (fun w ↦ Real.exp (logLikeW w))
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)))
    (hdlog_int : ∀ j, Integrable (fun w ↦ (dLogLikeW j w) ^ 2 * Real.exp (logLikeW w))
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i))) :
    let ψ₀ := Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)
    let πW_post : (d → ℝ) → ℝ := fun w ↦ Real.exp (logLikeW w) / ∫ u, Real.exp (logLikeW u) ∂ψ₀
    let h := ccsDiagnostic ψ₀ lam dLogLikeW πW_post
    ProbabilityTheory.densityHellingerSq ψ₀ πW_post
        (ccsJointMixingDensity I lam fun w ↦ Real.exp (logLikeW w)) ≤
      ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I), h j ∧
    ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I), h j ≤ ccsHellingerBound I h := by
  dsimp only
  obtain ⟨_, _, hp_nn, _, _, _, hmain⟩ :=
    ccs_mixing_core I hlam hlog_meas hdlog_meas hlog_cont hlog_deriv hlike_int hdlog_int
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I),
      ccsDiagnostic (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)) lam dLogLikeW _ j :=
    Finset.sum_nonneg fun j _ ↦ ccsDiagnostic_nonneg _ lam dLogLikeW hp_nn j
  exact ⟨hmain, by unfold ccsHellingerBound; linarith⟩

/-- **Certified Hellinger error bound for the CCS-approximated posterior density**
(`Section 3.2.1`, line 582). -/
theorem ccs_posterior_densityHellingerSq_le {X : Type*} [MeasurableSpace X]
    {μ₀ : Measure X} [SigmaFinite μ₀] (I : Finset d) {lam : d → ℝ} (hlam : ∀ i, 0 < lam i)
    {logLikeW : (d → ℝ) → ℝ} {dLogLikeW : d → (d → ℝ) → ℝ}
    (hlog_meas : Measurable logLikeW) (hdlog_meas : ∀ i, Measurable (dLogLikeW i))
    (hlog_cont : ∀ (i : d) (w : d → ℝ),
      ContinuousOn (fun t ↦ logLikeW (Function.update w i t)) (Set.Ici 0))
    (hlog_deriv : ∀ (i : d) (w : d → ℝ) (t : ℝ), 0 < t →
      HasDerivAt (fun s ↦ logLikeW (Function.update w i s))
        (dLogLikeW i (Function.update w i t)) t)
    (hlike_int : Integrable (fun w ↦ Real.exp (logLikeW w))
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)))
    (hdlog_int : ∀ j, Integrable (fun w ↦ (dLogLikeW j w) ^ 2 * Real.exp (logLikeW w))
      (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)))
    {πX_WY : (d → ℝ) → X → ℝ}
    (hk_meas : Measurable πX_WY.uncurry) (hk_nn : ∀ w x, 0 ≤ πX_WY w x)
    (hk_int_one : ∀ w, ∫ x, πX_WY w x ∂μ₀ = 1) :
    let ψ₀ := Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)
    let πW_post : (d → ℝ) → ℝ := fun w ↦ Real.exp (logLikeW w) / ∫ u, Real.exp (logLikeW u) ∂ψ₀
    ProbabilityTheory.densityHellingerSq μ₀
        (fun x ↦ ∫ w, πX_WY w x * πW_post w ∂ψ₀)
        (ccsApproxPosteriorDensity ψ₀ I lam (fun w ↦ Real.exp (logLikeW w)) πX_WY) ≤
      ccsHellingerBound I (ccsDiagnostic ψ₀ lam dLogLikeW πW_post) := by
  dsimp only
  have _ : ∀ i, IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam i)) :=
    fun i ↦ isProbabilityMeasure_expMeasure (hlam i)
  have _ : IsProbabilityMeasure (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)) :=
    inferInstance
  obtain ⟨hp_meas, hq_meas, hp_nn, hq_nn, hp_int_one, hq_int_one, hmain⟩ :=
    ccs_mixing_core I hlam hlog_meas hdlog_meas hlog_cont hlog_deriv hlike_int hdlog_int
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun k ↦ k ∉ I),
      ccsDiagnostic (Measure.pi fun i ↦ ProbabilityTheory.expMeasure (lam i)) lam dLogLikeW _ j :=
    Finset.sum_nonneg fun j _ ↦ ccsDiagnostic_nonneg _ lam dLogLikeW hp_nn j
  unfold ccsApproxPosteriorDensity ccsHellingerBound
  exact (ProbabilityTheory.densityHellingerSq_mixture_le
    hk_meas hk_nn hk_int_one hp_meas hq_meas hp_nn hq_nn hp_int_one hq_int_one).trans
    (by linarith)

end CCSApproximation

/-! ### Appendix C.3: Log-Coordinate Transform & Schur Complement Reduction -/

section LogCoordAndSchur

/-- Elementwise logarithmic coordinate transform $v_i = \log(w_i)$
(`Section 3.2.1`, Equation `(24)`; `Appendix C.3`, line 1271). -/
def logCoordTransform {d : Type*} (w : d → ℝ) (i : d) : ℝ := Real.log (w i)

/-- Coordinate evaluation of `logCoordTransform`. -/
@[simp] theorem logCoordTransform_apply {d : Type*} (w : d → ℝ) (i : d) :
    logCoordTransform w i = Real.log (w i) := by unfold logCoordTransform; rfl

/-- `logCoordTransform` is left-inverse to coordinatewise exponentiation. -/
theorem logCoordTransform_exp {d : Type*} (v : d → ℝ) :
    logCoordTransform (fun i ↦ Real.exp (v i)) = v := by ext i; simp

/-- Coordinatewise exponentiation is left-inverse to `logCoordTransform` on $\mathbb{R}_{>0}^d$. -/
theorem exp_logCoordTransform {d : Type*} {w : d → ℝ} (hw : ∀ i, 0 < w i) :
    (fun i ↦ Real.exp (logCoordTransform w i)) = w := by ext i; simp [Real.exp_log (hw i)]

section LogCoordDensityAndGrad

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Unnormalized log posterior mixing density in logarithmic coordinates $v = \log(w)$,
including the log-Jacobian $+\sum_{i=1}^d v_i$ of $w_i = \exp(v_i)$
(`Appendix C.3`, lines 1279--1285). -/
def logPosteriorMixingLogCoord (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (v : d → ℝ) : ℝ :=
  logPosteriorMixingUnnorm A Sigma_obs y lam (fun i ↦ Real.exp (v i)) + ∑ i, v i

/-- Unfolding lemma for `logPosteriorMixingLogCoord`. -/
theorem logPosteriorMixingLogCoord_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (v : d → ℝ) :
    logPosteriorMixingLogCoord A Sigma_obs y lam v =
      logPosteriorMixingUnnorm A Sigma_obs y lam (fun i ↦ Real.exp (v i)) + ∑ i, v i := by
  unfold logPosteriorMixingLogCoord; rfl

/-- **Jacobian-absorbed log posterior mixing density in logarithmic coordinates**
(`Appendix C.3`, lines 1284--1285): rewriting
$-\frac{1}{2}\log\det(\Lambda_{\exp v}^{1/2}\hat{A}\Lambda_{\exp v}^{1/2} + I_d)
+ \sum_{i=1}^d v_i$ via $\det(\Lambda_{\exp v}^{1/2}\hat{A}\Lambda_{\exp v}^{1/2} + I_d)
= \det(\Lambda_{\exp v})\det(\hat{A} + \Lambda_{\exp v}^{-1})$ leaves
$+\frac{1}{2}\sum_{i=1}^d v_i$. -/
theorem logPosteriorMixingLogCoord_eq_jacobian_form (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hSigma : Sigma_obs.PosDef) (y : m → ℝ) (lam : d → ℝ) (v : d → ℝ) :
    logPosteriorMixingLogCoord A Sigma_obs y lam v =
      -∑ i, lam i * Real.exp (v i) -
        (1 / 2 : ℝ) *
          Real.log (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (Real.exp (v i))⁻¹)).det +
        (1 / 2 : ℝ) * ((projObs A Sigma_obs y) ⬝ᵥ
          ((gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (Real.exp (v i))⁻¹))⁻¹ *ᵥ
            projObs A Sigma_obs y)) +
        (1 / 2 : ℝ) * ∑ i, v i := by
  have hw : ∀ i, 0 < Real.exp (v i) := fun i ↦ Real.exp_pos (v i)
  have heq := posteriorPrecision_det_and_quad_eq_whitenedGram A hSigma y hw
  have hQ_pos : 0 < (gramObs A Sigma_obs + Matrix.diagonal (fun i ↦ (Real.exp (v i))⁻¹)).det :=
    ((Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (hw i)).posSemidef_add
      (gramObs_posSemidef A hSigma)).det_pos
  rw [logPosteriorMixingLogCoord_def, logPosteriorMixingUnnorm_def, ← heq.1, ← heq.2,
    Matrix.det_diagonal, ← Real.exp_sum, Real.log_mul hQ_pos.ne' (Real.exp_pos _).ne',
    Real.log_exp]; ring

/-- Coordinate partial derivative of `logPosteriorMixingLogCoord`
(`Appendix C.3`, lines 1293--1294). -/
def gradLogPosteriorMixingLogCoord (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (y : m → ℝ)
    (lam : d → ℝ) (v : d → ℝ) (i : d) : ℝ :=
  -lam i * Real.exp (v i) +
    (posteriorCov A Sigma_obs (fun k ↦ Real.exp (v k)) i i +
      (posteriorMean A Sigma_obs y (fun k ↦ Real.exp (v k)) i) ^ 2) / (2 * Real.exp (v i)) +
    1 / 2

/-- Unfolding lemma for `gradLogPosteriorMixingLogCoord`. -/
theorem gradLogPosteriorMixingLogCoord_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ)
    (y : m → ℝ) (lam : d → ℝ) (v : d → ℝ) (i : d) :
    gradLogPosteriorMixingLogCoord A Sigma_obs y lam v i =
      -lam i * Real.exp (v i) +
        (posteriorCov A Sigma_obs (fun k ↦ Real.exp (v k)) i i +
          (posteriorMean A Sigma_obs y (fun k ↦ Real.exp (v k)) i) ^ 2) /
          (2 * Real.exp (v i)) +
        1 / 2 := by unfold gradLogPosteriorMixingLogCoord; rfl

/-- Exact algebraic equivalence between `gradLogPosteriorMixingLogCoord` and the matrix-product
form of `Appendix C.3` (lines 1293--1294). -/
theorem gradLogPosteriorMixingLogCoord_eq_matrix_form (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hSigma : Sigma_obs.PosDef) (y : m → ℝ) (lam : d → ℝ)
    (v : d → ℝ) (i : d) :
    gradLogPosteriorMixingLogCoord A Sigma_obs y lam v i =
      -lam i * Real.exp (v i) -
        (1 / 2 : ℝ) *
          (posteriorCov A Sigma_obs (fun k ↦ Real.exp (v k)) * gramObs A Sigma_obs) i i +
        (1 / 2 : ℝ) *
          ((posteriorMean A Sigma_obs y (fun k ↦ Real.exp (v k)) i) ^ 2 / Real.exp (v i)) +
        1 := by
  let w : d → ℝ := fun k ↦ Real.exp (v k)
  have hQ : (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹)).PosDef :=
    (Matrix.PosDef.diagonal fun k ↦ inv_pos.mpr (Real.exp_pos _)).posSemidef_add
      (gramObs_posSemidef A hSigma)
  have h1 : (posteriorCov A Sigma_obs w *
      (gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (w k)⁻¹))) i i = 1 := by
    rw [posteriorCov_def, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'),
      Matrix.one_apply_eq]
  rw [Matrix.mul_add, Matrix.add_apply, Matrix.mul_diagonal] at h1
  have hdiag : (posteriorCov A Sigma_obs w * gramObs A Sigma_obs) i i =
      1 - posteriorCov A Sigma_obs w i i / Real.exp (v i) := by
    dsimp only [w] at h1; rw [div_eq_mul_inv]; linarith
  rw [gradLogPosteriorMixingLogCoord_def, hdiag]; field_simp [(Real.exp_pos (v i)).ne']; ring

/-- **Coordinate partial derivative of $\log \pi(v \mid y)$ in logarithmic coordinates**
(`Appendix C.3`, lines 1293--1294). -/
theorem hasDerivAt_logPosteriorMixingLogCoord_coord (A : Matrix m d ℝ)
    {Sigma_obs : Matrix m m ℝ} (hSigma : Sigma_obs.PosDef) (y : m → ℝ) (lam : d → ℝ)
    (v : d → ℝ) (i : d) :
    HasDerivAt (fun s ↦ logPosteriorMixingLogCoord A Sigma_obs y lam (Function.update v i s))
      (gradLogPosteriorMixingLogCoord A Sigma_obs y lam v i) (v i) := by
  let w : d → ℝ := fun k ↦ Real.exp (v k)
  have h1 := (hasDerivAt_logPosteriorMixingUnnorm_coord_general A hSigma y lam
    (fun _ ↦ Real.exp_pos _) i).comp (v i) (Real.hasDerivAt_exp (v i))
  dsimp only [Function.comp_def] at h1
  rw [show (fun s ↦ logPosteriorMixingUnnorm A Sigma_obs y lam (Function.update w i (Real.exp s))) =
      fun s ↦ logPosteriorMixingUnnorm A Sigma_obs y lam
        (fun k ↦ Real.exp (Function.update v i s k)) from funext fun s ↦ by
    congr 1; ext k; by_cases hk : k = i <;> simp [w, hk]] at h1
  have h2 : HasDerivAt (fun s ↦ ∑ k, Function.update v i s k) 1 (v i) := by
    rw [show (fun s ↦ ∑ k, Function.update v i s k) =
        fun s ↦ (∑ k ∈ Finset.univ.erase i, v k) + s from funext fun s ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _]
    simpa using (hasDerivAt_id (v i)).const_add (∑ k ∈ Finset.univ.erase i, v k)
  convert h1.add h2 using 1
  · ext s; simp [logPosteriorMixingLogCoord_def, Pi.add_apply]
  · rw [gradLogPosteriorMixingLogCoord_def, gradLogPosteriorMixingUnnormGeneral_def]
    have hpow : Real.exp (v i) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_pos (v i)).ne'
    have hmul : Real.exp (v i) ≠ 0 := (Real.exp_pos (v i)).ne'
    field_simp [hmul, hpow]; ring

end LogCoordDensityAndGrad

section PriorPlugInVector

variable {d : Type*} [DecidableEq d]

/-- Prior-mean plug-in vector in log coordinates setting $v_{\mathcal{J}, j} = -\log \lambda_j$
(`Section 3.2.1`, line 611; `Appendix C.3`, Equation `(36)`). -/
def ccsPriorPlugInV (lam : d → ℝ) (I : Finset d) (v_I : {i // i ∈ I} → ℝ) (k : d) : ℝ :=
  if hk : k ∈ I then v_I ⟨k, hk⟩ else -Real.log (lam k)

/-- Evaluation of `ccsPriorPlugInV` on a selected coordinate $k \in \mathcal{I}$. -/
@[simp] theorem ccsPriorPlugInV_of_mem (lam : d → ℝ) (I : Finset d) (v_I : {i // i ∈ I} → ℝ)
    {k : d} (hk : k ∈ I) : ccsPriorPlugInV lam I v_I k = v_I ⟨k, hk⟩ := by
  unfold ccsPriorPlugInV; simp [hk]

/-- Evaluation of `ccsPriorPlugInV` on an unselected coordinate $k \notin \mathcal{I}$. -/
@[simp] theorem ccsPriorPlugInV_of_notMem (lam : d → ℝ) (I : Finset d) (v_I : {i // i ∈ I} → ℝ)
    {k : d} (hk : k ∉ I) : ccsPriorPlugInV lam I v_I k = -Real.log (lam k) := by
  unfold ccsPriorPlugInV; simp [hk]

end PriorPlugInVector

section GramObsSymm

private lemma gramObs_transpose_of_symm {m d : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hS : Sigma_obsᵀ = Sigma_obs) : (gramObs A Sigma_obs)ᵀ = gramObs A Sigma_obs := by
  rw [gramObs_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, hS, Matrix.mul_assoc]

end GramObsSymm

section SchurComplementReduction

variable {m d : Type*} [Fintype m] [Fintype d] [DecidableEq m] [DecidableEq d]

/-- Selected-selected block $B = \hat{A}_{\mathcal{I}, \mathcal{I}} =
P_{\mathcal{I}} \hat{A} P_{\mathcal{I}}^\top$ (`Appendix C.3`, line 1312). -/
def gramObsII (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d) :
    Matrix {i // i ∈ I} {i // i ∈ I} ℝ := selectRows I * gramObs A Sigma_obs * (selectRows I)ᵀ

/-- Entrywise evaluation of `gramObsII`. -/
@[simp] theorem gramObsII_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d)
    (i₁ i₂ : {i // i ∈ I}) : gramObsII A Sigma_obs I i₁ i₂ = gramObs A Sigma_obs i₁.1 i₂.1 := by
  unfold gramObsII
  rw [← coordSplitEquiv_apply_inl I i₁, ← coordSplitEquiv_apply_inl I i₂,
    ← coordSplitPerm_conj_apply I (gramObs A Sigma_obs)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, selectRows_apply,
    coordSplitEquiv_apply_inl]

/-- Selected-unselected cross block $C = \hat{A}_{\mathcal{I}, \mathcal{J}} =
P_{\mathcal{I}} \hat{A} P_{\mathcal{J}}^\top$ (`Appendix C.3`, line 1312). -/
def gramObsIJ (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d) :
    Matrix {i // i ∈ I} {j // j ∉ I} ℝ := selectRows I * gramObs A Sigma_obs * (unselectRows I)ᵀ

/-- Entrywise evaluation of `gramObsIJ`. -/
@[simp] theorem gramObsIJ_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d)
    (i : {i // i ∈ I}) (j : {j // j ∉ I}) :
    gramObsIJ A Sigma_obs I i j = gramObs A Sigma_obs i.1 j.1 := by
  unfold gramObsIJ
  rw [← coordSplitEquiv_apply_inl I i, ← coordSplitEquiv_apply_inr I j,
    ← coordSplitPerm_conj_apply I (gramObs A Sigma_obs)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, selectRows_apply,
    unselectRows_apply, coordSplitEquiv_apply_inl, coordSplitEquiv_apply_inr]

/-- Unselected-unselected block $\hat{A}_{\mathcal{J}, \mathcal{J}} =
P_{\mathcal{J}} \hat{A} P_{\mathcal{J}}^\top$ (`Appendix C.3`, line 1312). -/
def gramObsJJ (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d) :
    Matrix {j // j ∉ I} {j // j ∉ I} ℝ := unselectRows I * gramObs A Sigma_obs * (unselectRows I)ᵀ

/-- Entrywise evaluation of `gramObsJJ`. -/
@[simp] theorem gramObsJJ_apply (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (I : Finset d)
    (j₁ j₂ : {j // j ∉ I}) : gramObsJJ A Sigma_obs I j₁ j₂ = gramObs A Sigma_obs j₁.1 j₂.1 := by
  unfold gramObsJJ
  rw [← coordSplitEquiv_apply_inr I j₁, ← coordSplitEquiv_apply_inr I j₂,
    ← coordSplitPerm_conj_apply I (gramObs A Sigma_obs)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coordSplitPerm_apply, unselectRows_apply,
    coordSplitEquiv_apply_inr]

/-- Constant lower-right block $D = \hat{A}_{\mathcal{J}, \mathcal{J}} +
\Lambda_{\lambda_{\mathcal{J}}}$ under prior-mean plug-in (`Appendix C.3`, line 1312). -/
def ccsPlugInBlockD (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (lam : d → ℝ) (I : Finset d) :
    Matrix {j // j ∉ I} {j // j ∉ I} ℝ :=
  gramObsJJ A Sigma_obs I + Matrix.diagonal (fun j : {j // j ∉ I} ↦ lam j.1)

/-- Unfolding lemma for `ccsPlugInBlockD`. -/
theorem ccsPlugInBlockD_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (lam : d → ℝ)
    (I : Finset d) :
    ccsPlugInBlockD A Sigma_obs lam I =
      gramObsJJ A Sigma_obs I + Matrix.diagonal (fun j : {j // j ∉ I} ↦ lam j.1) := by
  unfold ccsPlugInBlockD; rfl

/-- When $\Sigma_{\mathrm{obs}} \succ 0$ and $\lambda_j > 0$ for $j \notin \mathcal{I}$, the
constant lower-right block $D$ is positive definite. -/
theorem ccsPlugInBlockD_posDef (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {I : Finset d} {lam : d → ℝ} (hlam_J : ∀ j ∉ I, 0 < lam j) :
    (ccsPlugInBlockD A Sigma_obs lam I).PosDef := by
  rw [ccsPlugInBlockD_def]; unfold gramObsJJ
  have hsem : (unselectRows I * gramObs A Sigma_obs * (unselectRows I)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (gramObs_posSemidef A hSigma).mul_mul_conjTranspose_same (unselectRows I)
  exact (Matrix.PosDef.diagonal fun j : {j // j ∉ I} ↦ hlam_J j.1 j.2).posSemidef_add hsem

/-- Reduced $r \times r$ Schur complement
$Z_{v_{\mathcal{I}}} = \Lambda_{\exp(v_{\mathcal{I}})}^{-1} + B - C D^{-1} C^\top$
(`Appendix C.3`, line 1315). -/
def ccsSchurComplement (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (lam : d → ℝ)
    (I : Finset d) (v_I : {i // i ∈ I} → ℝ) : Matrix {i // i ∈ I} {i // i ∈ I} ℝ :=
  Matrix.diagonal (fun i : {i // i ∈ I} ↦ (Real.exp (v_I i))⁻¹) + gramObsII A Sigma_obs I -
    gramObsIJ A Sigma_obs I * (ccsPlugInBlockD A Sigma_obs lam I)⁻¹ * (gramObsIJ A Sigma_obs I)ᵀ

/-- Unfolding lemma for `ccsSchurComplement`. -/
theorem ccsSchurComplement_def (A : Matrix m d ℝ) (Sigma_obs : Matrix m m ℝ) (lam : d → ℝ)
    (I : Finset d) (v_I : {i // i ∈ I} → ℝ) :
    ccsSchurComplement A Sigma_obs lam I v_I =
      Matrix.diagonal (fun i : {i // i ∈ I} ↦ (Real.exp (v_I i))⁻¹) + gramObsII A Sigma_obs I -
        gramObsIJ A Sigma_obs I * (ccsPlugInBlockD A Sigma_obs lam I)⁻¹ *
          (gramObsIJ A Sigma_obs I)ᵀ := by unfold ccsSchurComplement; rfl

/-- Block permutation identity for $\hat{A} + \Lambda_{\exp(v)}^{-1}$ under prior-mean plug-in
(`Appendix C.3`, lines 1306--1311). -/
theorem coordSplitPerm_plugInPrecision_conj (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {I : Finset d} {lam : d → ℝ} (hlam_J : ∀ j ∉ I, 0 < lam j)
    (v_I : {i // i ∈ I} → ℝ) :
    coordSplitPerm I *
        (gramObs A Sigma_obs +
          Matrix.diagonal (fun k ↦ (Real.exp (ccsPriorPlugInV lam I v_I k))⁻¹)) *
        (coordSplitPerm I)ᵀ =
      Matrix.fromBlocks
        (gramObsII A Sigma_obs I + Matrix.diagonal (fun i : {i // i ∈ I} ↦ (Real.exp (v_I i))⁻¹))
        (gramObsIJ A Sigma_obs I) (gramObsIJ A Sigma_obs I)ᵀ
        (ccsPlugInBlockD A Sigma_obs lam I) := by
  have hS_symm : Sigma_obsᵀ = Sigma_obs := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSigma.isHermitian.eq
  have hAhat_symm := gramObs_transpose_of_symm A hS_symm
  ext (i₁ | j₁) (i₂ | j₂)
  · simp only [coordSplitPerm_conj_apply, coordSplitEquiv_apply_inl, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.fromBlocks_apply₁₁, gramObsII_apply,
      ccsPriorPlugInV_of_mem lam I v_I i₁.2, Subtype.ext_iff]
  · simp [coordSplitPerm_conj_apply, show i₁.1 ≠ j₂.1 from fun h ↦ j₂.2 (h ▸ i₁.2)]
  · simp only [coordSplitPerm_conj_apply, coordSplitEquiv_apply_inr, coordSplitEquiv_apply_inl,
      Matrix.add_apply, Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply,
      gramObsIJ_apply, show j₁.1 ≠ i₂.1 from fun h ↦ j₁.2 (h ▸ i₂.2)]
    simp only [↓reduceIte, add_zero]
    exact congrFun (congrFun hAhat_symm i₂.1) j₁.1
  · simp only [coordSplitPerm_conj_apply, coordSplitEquiv_apply_inr, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.fromBlocks_apply₂₂, ccsPlugInBlockD_def, gramObsJJ_apply,
      ccsPriorPlugInV_of_notMem lam I v_I j₁.2, Subtype.ext_iff]
    split_ifs
    · rw [Real.exp_neg, Real.exp_log (hlam_J j₁.1 j₁.2), inv_inv]
    · rfl

/-- **Schur complement determinant identity in log coordinates** (`Appendix C.3`, line 1320):
$\det[\hat{A} + \Lambda_{\exp(v)}^{-1}] = \det(D)\,\det(Z_{v_{\mathcal{I}}})$. -/
theorem schur_det_logCoord (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {lam : d → ℝ} (I : Finset d) (hlam_J : ∀ j ∉ I, 0 < lam j)
    (v_I : {i // i ∈ I} → ℝ) :
    (gramObs A Sigma_obs +
        Matrix.diagonal (fun k ↦ (Real.exp (ccsPriorPlugInV lam I v_I k))⁻¹)).det =
      (ccsPlugInBlockD A Sigma_obs lam I).det * (ccsSchurComplement A Sigma_obs lam I v_I).det := by
  cases (ccsPlugInBlockD_posDef A hSigma hlam_J).isUnit.nonempty_invertible
  rw [← det_coordSplitPerm_conj I, coordSplitPerm_plugInPrecision_conj A hSigma hlam_J v_I,
    Matrix.det_fromBlocks₂₂, invOf_eq_nonsing_inv, ccsSchurComplement_def,
    add_comm (gramObsII A Sigma_obs I)]

/-- Invertibility of the reduced Schur complement $Z_{v_{\mathcal{I}}}$ when
$\Sigma_{\mathrm{obs}} \succ 0$ and $\lambda_j > 0$ for $j \notin \mathcal{I}$. -/
theorem ccsSchurComplement_isUnit (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {lam : d → ℝ} (I : Finset d) (hlam_J : ∀ j ∉ I, 0 < lam j)
    (v_I : {i // i ∈ I} → ℝ) : IsUnit (ccsSchurComplement A Sigma_obs lam I v_I) := by
  have hQ : (gramObs A Sigma_obs +
      Matrix.diagonal (fun k ↦ (Real.exp (ccsPriorPlugInV lam I v_I k))⁻¹)).PosDef :=
    (Matrix.PosDef.diagonal fun k ↦ inv_pos.mpr (Real.exp_pos _)).posSemidef_add
      (gramObs_posSemidef A hSigma)
  have hne : (ccsSchurComplement A Sigma_obs lam I v_I).det ≠ 0 := fun h0 ↦ by
    have hpos := hQ.det_pos
    rw [schur_det_logCoord A hSigma I hlam_J v_I, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)

/-- **Schur complement block inverse formula in log coordinates** (`Appendix C.3`, lines
1321--1324): reduces inverting $\hat{A} + \Lambda_{\exp(v)}^{-1}$ to $Z_{v_{\mathcal{I}}}^{-1}$. -/
theorem schur_inv_logCoord (A : Matrix m d ℝ) {Sigma_obs : Matrix m m ℝ}
    (hSigma : Sigma_obs.PosDef) {lam : d → ℝ} (I : Finset d) (hlam_J : ∀ j ∉ I, 0 < lam j)
    (v_I : {i // i ∈ I} → ℝ) :
    let Z := ccsSchurComplement A Sigma_obs lam I v_I
    let D := ccsPlugInBlockD A Sigma_obs lam I
    let C := gramObsIJ A Sigma_obs I
    (gramObs A Sigma_obs +
        Matrix.diagonal (fun k ↦ (Real.exp (ccsPriorPlugInV lam I v_I k))⁻¹))⁻¹ =
      (coordSplitPerm I)ᵀ * Matrix.fromBlocks Z⁻¹ (-(Z⁻¹ * C * D⁻¹)) (-(D⁻¹ * Cᵀ * Z⁻¹))
        (D⁻¹ + D⁻¹ * Cᵀ * Z⁻¹ * C * D⁻¹) * coordSplitPerm I := by
  intro Z D C
  let Q : Matrix d d ℝ :=
    gramObs A Sigma_obs + Matrix.diagonal (fun k ↦ (Real.exp (ccsPriorPlugInV lam I v_I k))⁻¹)
  let Bblk : Matrix ({i // i ∈ I} ⊕ {j // j ∉ I}) ({i // i ∈ I} ⊕ {j // j ∉ I}) ℝ :=
    Matrix.fromBlocks
      (gramObsII A Sigma_obs I + Matrix.diagonal (fun i : {i // i ∈ I} ↦ (Real.exp (v_I i))⁻¹))
      C Cᵀ D
  have hQ_pos : Q.PosDef :=
    (Matrix.PosDef.diagonal fun k ↦ inv_pos.mpr (Real.exp_pos _)).posSemidef_add
      (gramObs_posSemidef A hSigma)
  have hconj := coordSplitPerm_plugInPrecision_conj A hSigma hlam_J v_I
  have hB_unit : IsUnit Bblk := (Matrix.isUnit_iff_isUnit_det Bblk).mpr (isUnit_iff_ne_zero.mpr
    (by dsimp only [Bblk]; rw [← hconj, det_coordSplitPerm_conj]; exact hQ_pos.det_pos.ne'))
  have hS_unit' : IsUnit ((gramObsII A Sigma_obs I +
      Matrix.diagonal (fun i : {i // i ∈ I} ↦ (Real.exp (v_I i))⁻¹)) - C * D⁻¹ * Cᵀ) := by
    have hs := ccsSchurComplement_isUnit A hSigma I hlam_J v_I
    rwa [add_comm (gramObsII A Sigma_obs I), ← ccsSchurComplement_def]
  have hB_inv : Bblk⁻¹ = Matrix.fromBlocks Z⁻¹ (-(Z⁻¹ * C * D⁻¹)) (-(D⁻¹ * Cᵀ * Z⁻¹))
      (D⁻¹ + D⁻¹ * Cᵀ * Z⁻¹ * C * D⁻¹) := by
    have hinv := Matrix.inv_fromBlocks₂₂_eq (ccsPlugInBlockD_posDef A hSigma hlam_J).isUnit hS_unit'
    rwa [show (gramObsII A Sigma_obs I +
        Matrix.diagonal fun i : {i // i ∈ I} ↦ (Real.exp (v_I i))⁻¹) -
      C * D⁻¹ * Cᵀ = Z by rw [add_comm, ← ccsSchurComplement_def]] at hinv
  rw [← hB_inv]; exact inv_coordSplitPerm_conj I Q Bblk hB_unit hconj

end SchurComplementReduction

end LogCoordAndSchur

end Papers.arxiv_2408_16594
