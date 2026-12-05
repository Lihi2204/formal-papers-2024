module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris. J. Oates, Toni Karvonen, Aretha L.
   Teckentrup, Marina Strocchi, Steven A. Niederer, "Probabilistic Richardson Extrapolation",
   arXiv:2401.07562 (v1), https://arxiv.org/abs/2401.07562v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2401_07562.ObjectivePriorSpace

/-!
# Maximum Log-Quasi-Likelihood Convergence-Order Estimation

This module formalizes the Gauss–Richardson log-quasi (marginal) likelihood, determinant Gram
factorization, statement-discrepancy counterexamples, and sharp consistency theorems for unknown
convergence-order estimation from Section 2.8 (Proposition 12) and Appendix B.9 of Oates, Karvonen,
Teckentrup, Strocchi, and Niederer, *Probabilistic Richardson Extrapolation* (`arXiv:2401.07562v1`),
proved under standard Lean axioms.

## Source correspondence & main declarations

* **Section 2.8 & Appendix B.9 (Proposition 12)**:
  `greQuadResidual`, `greLogQuasiLikelihood`, `scaledErrorGram_eq_diagonal_mul`,
  `det_scaledErrorGram`, `log_det_scaledErrorGram_sub`, `greLogQuasiLikelihood_sub_le`,
  `IsInfMonotonicallyParametrised`, `IsSupMonotonicallyParametrised`,
  `exists_infMonotone_quasiLikelihood_counterexample`,
  `exists_multivariate_quasiLikelihood_counterexample`,
  `exists_interior_multivariate_quasiLikelihood_counterexample`,
  `quasiLikelihood_scalar_consistency`, `quasiLikelihood_vector_subbox_exclusion`,
  `quasiLikelihood_vector_componentwise_consistency`,
  `exists_powerLaw_quasiLikelihood_consistency_witness`,
  `exists_vector_powerLaw_quasiLikelihood_consistency_witness`.

## Formalization Notes

Two statement discrepancies in Section 2.8 (Proposition 12) and Appendix B.9 of
`arXiv:2401.07562v1` are verified with explicit counterexamples and sharp repaired theorems:

1. **Quantifier in monotonic parametrisation (`document.tex`, line 663)**: The definition writes
   $\inf_{\mathbf{r} \le \mathbf{r}_1} \lim_{\mathbf{x} \to \mathbf{0}} b_{\mathbf{r}_2}(\mathbf{x})
   / b_{\mathbf{r}}(\mathbf{x}) = 0$, whereas the proof (`document.tex`, line 1947) requires uniform
   ratio decay (`TendstoUniformlyOn`) over $\mathbf{r} \le \mathbf{r}_1$.
   `exists_infMonotone_quasiLikelihood_counterexample` exhibits a 1D piecewise power-law family
   satisfying the $\inf$ condition while admitting global maximisers $\hat{r}_h \le 1 < 2 = r_0$
   for all $h \in (0, 1/2]$.
2. **Multivariate parameter consistency (`document.tex`, lines 666, 679, 1947–1948)**: Uniform
   exclusion of sub-boxes $[\mathbf{0}, \mathbf{r}_0 - \bm{\epsilon}]$ does not exclude maximisers
   with one coordinate below $r_{0,k}$ and another above $r_{0,j}$ when $p \ge 2$.
   `exists_multivariate_quasiLikelihood_counterexample` (additive power-law family on $[0, 1]^2$)
   and `exists_interior_multivariate_quasiLikelihood_counterexample` (multiplicative power-law
   family on $\{0\} \cup (0, 1]^2$ with strictly interior nodes in $(0, 1]^2$) exhibit designs
   satisfying uniform ratio decay yet admitting global maximisers with
   $\hat{r}_{h,0} = 0 < 1 = r_{0,0}$ for all $h \in (0, 1/2]$. Sharp repairs of Proposition 12 are
   given in `quasiLikelihood_scalar_consistency`, `quasiLikelihood_vector_subbox_exclusion`, and
   `quasiLikelihood_vector_componentwise_consistency`, instantiated non-vacuously in
   `exists_powerLaw_quasiLikelihood_consistency_witness` (interior design $x_0 = 1/4, x_1 = 1/2$
   with explicit nonzero RKHS truth and global maximisers $\hat{r}_h \ge 0$ over $h \in (0, 1]$)
   and `exists_vector_powerLaw_quasiLikelihood_consistency_witness` (interior design
   $x_0 = (1/4, 1/4), x_1 = (1/2, 1/2)$ with explicit nonzero RKHS truth and diagonal global
   maximisers $\hat{\mathbf{r}}_h \ge \mathbf{0}$ over $h \in (0, 1]$).
-/

public section

open Set Filter Function Matrix ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped Matrix Real Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2401_07562

/-! ### 4. Log-Quasi-Likelihood, Counterexamples, and Repaired Proposition 12 -/
section QuasiLikelihood
section QuasiLikelihoodCore
variable {α ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The quadratic residual $Q_n(y) = y^\top \mathbf{K}_b^{-1} y - (\mathbf{1}^\top \mathbf{K}_b^{-1}
y)^2 / (\mathbf{1}^\top \mathbf{K}_b^{-1} \mathbf{1}) = n \sigma_n^2[y]$. -/
noncomputable def greQuadResidual (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) : ℝ :=
  dotProduct y ((scaledErrorGram b ke x)⁻¹ *ᵥ y) -
    (dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ y)) ^ 2 /
      dotProduct (fun _ ↦ 1) ((scaledErrorGram b ke x)⁻¹ *ᵥ fun _ ↦ 1)
/-- The Gauss–Richardson log-quasi (marginal) likelihood $-Q_n(y) - \log \det \mathbf{K}_b$. -/
noncomputable def greLogQuasiLikelihood (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) (y : ι → ℝ) :
    ℝ := -greQuadResidual b ke x y - Real.log (scaledErrorGram b ke x).det
/-- Relation $Q_n(y) = n \sigma_n^2[y]$ for positive definite $\mathbf{K}_b$. -/
theorem greQuadResidual_eq_card_mul_greSigmaSq [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ}
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) :
    greQuadResidual b ke x y = (Fintype.card ι : ℝ) * greSigmaSq b ke x y := by
  rw [greSigmaSq_eq hKb y, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    greQuadResidual]
/-- Nonnegativity of `greQuadResidual b ke x y` for positive definite $\mathbf{K}_b$. -/
theorem greQuadResidual_nonneg [Nonempty ι] {b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : ι → ℝ) : 0 ≤ greQuadResidual b ke x y := by
  rw [greQuadResidual_eq_card_mul_greSigmaSq hKb y]
  exact mul_nonneg (Nat.cast_nonneg _) (greSigmaSq_nonneg hKb y)
/-- Minimal-norm upper bound $Q_n(\mu + g|_X) \le \|g\|^2$. -/
theorem greQuadResidual_const_add_le_norm_sq [Nonempty ι] (Hb : Type*) [NormedAddCommGroup Hb]
    [InnerProductSpace ℝ Hb] [CompleteSpace Hb] [RKHS ℝ Hb α ℝ] {b : α → ℝ} {ke : α → α → ℝ}
    (hker : ∀ u v, RKHS.kernel Hb u v 1 = scaledErrorKernel b ke u v)
    {x : ι → α} (hKb : (scaledErrorGram b ke x).PosDef) (μ : ℝ) (g : Hb) :
    greQuadResidual b ke x (fun i ↦ μ + g (x i)) ≤ ‖g‖ ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [greQuadResidual_eq_card_mul_greSigmaSq hKb]
  calc (Fintype.card ι : ℝ) * greSigmaSq b ke x (fun i ↦ μ + g (x i))
      ≤ (Fintype.card ι : ℝ) * ((1 / (Fintype.card ι : ℝ)) * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (greSigmaSq_const_add_le_norm_sq Hb hker hKb μ g) hcard_pos.le
    _ = ‖g‖ ^ 2 := by field_simp [hcard_pos.ne']
/-- Diagonal Gram factorization $\mathbf{K}_b = \mathbf{B} \mathbf{K}_e \mathbf{B}$. -/
theorem scaledErrorGram_eq_diagonal_mul (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) :
    scaledErrorGram b ke x =
      Matrix.diagonal (b ∘ x) * Matrix.of (fun i j ↦ ke (x i) (x j)) *
        Matrix.diagonal (b ∘ x) := by
  ext i j
  simp only [scaledErrorGram_apply, scaledErrorKernel_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply, Function.comp_apply]
  ring
/-- Determinant factorization $\det \mathbf{K}_b = (\prod_i b(x_i))^2 \det \mathbf{K}_e$. -/
theorem det_scaledErrorGram (b : α → ℝ) (ke : α → α → ℝ) (x : ι → α) :
    (scaledErrorGram b ke x).det =
      (∏ i, b (x i)) ^ 2 * (Matrix.of fun i j ↦ ke (x i) (x j)).det := by
  rw [scaledErrorGram_eq_diagonal_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  simp only [Function.comp_apply]; ring
/-- Log-determinant difference $\log \det \mathbf{K}_{b_0} - \log \det \mathbf{K}_b =
2 \sum_i \log(b_0(x_i) / b(x_i))$. -/
theorem log_det_scaledErrorGram_sub {b₀ b : α → ℝ} {ke : α → α → ℝ} {x : ι → α}
    (hKe : (Matrix.of fun i j ↦ ke (x i) (x j)).PosDef)
    (hb₀ : ∀ i, 0 < b₀ (x i)) (hb : ∀ i, 0 < b (x i)) :
    Real.log (scaledErrorGram b₀ ke x).det - Real.log (scaledErrorGram b ke x).det =
      2 * ∑ i, Real.log (b₀ (x i) / b (x i)) := by
  have hdet_pos : 0 < (Matrix.of fun i j ↦ ke (x i) (x j)).det := hKe.det_pos
  have hp₀ : 0 < ∏ i, b₀ (x i) := Finset.prod_pos fun i _ ↦ hb₀ i
  have hp : 0 < ∏ i, b (x i) := Finset.prod_pos fun i _ ↦ hb i
  rw [det_scaledErrorGram b₀, det_scaledErrorGram b,
    Real.log_mul (pow_pos hp₀ 2).ne' hdet_pos.ne', Real.log_mul (pow_pos hp 2).ne' hdet_pos.ne',
    Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  have hdiff : (2 * Real.log (∏ i, b₀ (x i)) + Real.log (Matrix.of fun i j ↦ ke (x i) (x j)).det) -
      (2 * Real.log (∏ i, b (x i)) + Real.log (Matrix.of fun i j ↦ ke (x i) (x j)).det) =
      2 * (Real.log (∏ i, b₀ (x i)) - Real.log (∏ i, b (x i))) := by ring
  rw [hdiff, Real.log_prod fun i _ ↦ (hb₀ i).ne', Real.log_prod fun i _ ↦ (hb i).ne',
    ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ (Real.log_div (hb₀ i).ne' (hb i).ne').symm
omit [Fintype ι] [DecidableEq ι] in
private lemma posDef_scaledErrorGram_of_posDef [Finite ι] {c : α → ℝ} {ke : α → α → ℝ}
    {x : ι → α} (hKe : (Matrix.of fun i j ↦ ke (x i) (x j)).PosDef) (hc : ∀ i, 0 < c (x i)) :
    (scaledErrorGram c ke x).PosDef := by
  have := Fintype.ofFinite ι
  refine (Matrix.posDef_iff_dotProduct_mulVec).mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ ?_, fun v hv ↦ ?_⟩
  · have hsym : ke (x j) (x i) = ke (x i) (x j) := hKe.isHermitian.apply i j
    simp [scaledErrorGram_apply, scaledErrorKernel_def, hsym, mul_comm (c (x j))]
  · let w : ι → ℝ := fun i ↦ c (x i) * v i
    have hw : w ≠ 0 := fun h0 ↦ hv <| funext fun i ↦
      (mul_eq_zero.mp (congrFun h0 i)).resolve_left (hc i).ne'
    refine ((Matrix.posDef_iff_dotProduct_mulVec.mp hKe).2 hw).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, scaledErrorGram_apply,
      scaledErrorKernel_def, Matrix.of_apply, w, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Fundamental log-quasi-likelihood difference upper bound**:
$\mathcal{L}_n(b) - \mathcal{L}_n(b_0) \le 2 \sum_i \log(b_0(x_i) / b(x_i)) + \|g\|^2$. -/
theorem greLogQuasiLikelihood_sub_le [Nonempty ι] (Hb₀ : Type*) [NormedAddCommGroup Hb₀]
    [InnerProductSpace ℝ Hb₀] [CompleteSpace Hb₀] [RKHS ℝ Hb₀ α ℝ]
    {b₀ b : α → ℝ} {ke : α → α → ℝ}
    (hker₀ : ∀ u v, RKHS.kernel Hb₀ u v 1 = scaledErrorKernel b₀ ke u v)
    {x : ι → α} (hKe : (Matrix.of fun i j ↦ ke (x i) (x j)).PosDef)
    (hb₀ : ∀ i, 0 < b₀ (x i)) (hb : ∀ i, 0 < b (x i))
    {f : α → ℝ} (μ : ℝ) (g : Hb₀) (hf : ∀ z, f z = μ + g z) :
    greLogQuasiLikelihood b ke x (fun i ↦ f (x i)) -
        greLogQuasiLikelihood b₀ ke x (fun i ↦ f (x i)) ≤
      2 * ∑ i, Real.log (b₀ (x i) / b (x i)) + ‖g‖ ^ 2 := by
  have hKb₀ := posDef_scaledErrorGram_of_posDef hKe hb₀
  have hKb := posDef_scaledErrorGram_of_posDef hKe hb
  have hQ₀ : greQuadResidual b₀ ke x (fun i ↦ f (x i)) ≤ ‖g‖ ^ 2 := by
    rw [show (fun i ↦ f (x i)) = fun i ↦ μ + g (x i) from funext fun i ↦ hf (x i)]
    exact greQuadResidual_const_add_le_norm_sq Hb₀ hker₀ hKb₀ μ g
  have hQ : 0 ≤ greQuadResidual b ke x (fun i ↦ f (x i)) := greQuadResidual_nonneg hKb _
  have hlog := log_det_scaledErrorGram_sub hKe hb₀ hb
  rw [greLogQuasiLikelihood, greLogQuasiLikelihood]; linarith
end QuasiLikelihoodCore

section MonotonicParametrisation
variable {α R : Type*} [TopologicalSpace α] [Zero α] [LE R] [LT R] [Zero R]
/-- Infimum-form monotonic parametrisation requiring
$\inf_{0 \le r \le r_1} \lim_{x \to 0} (b_{r_2}(x) / b_r(x)) = 0$ whenever $0 \le r_1 < r_2$. -/
def IsInfMonotonicallyParametrised (X : Set α) (b : R → α → ℝ) : Prop :=
  ∀ r₁ r₂ : R, 0 ≤ r₁ → r₁ < r₂ →
    sInf {l : ℝ | ∃ r : R, 0 ≤ r ∧ r ≤ r₁ ∧
      Tendsto (fun x ↦ b r₂ x / b r x) (𝓝[X \ {0}] 0) (𝓝 l)} = 0
/-- Uniform monotonic parametrisation requiring $b_{r_2}(x) / b_r(x) \to 0$ as $x \to 0$ in
$X \setminus \{0\}$ uniformly over $r \in [0, r_1]$ whenever $0 \le r_1 < r_2$. -/
def IsSupMonotonicallyParametrised (X : Set α) (b : R → α → ℝ) : Prop :=
  ∀ r₁ r₂ : R, 0 ≤ r₁ → r₁ < r₂ →
    TendstoUniformlyOn (fun x r ↦ b r₂ x / b r x) 0 (𝓝[X \ {0}] 0) {r : R | 0 ≤ r ∧ r ≤ r₁}
end MonotonicParametrisation

private lemma tendstoUniformlyOn_zero_iff {ι β : Type*} {F : ι → β → ℝ} {l : Filter ι}
    {s : Set β} :
    TendstoUniformlyOn F 0 l s ↔ ∀ ε > 0, ∀ᶠ x in l, ∀ r ∈ s, |F x r| < ε := by
  simp [Metric.tendstoUniformlyOn_iff, dist_zero_left, Real.norm_eq_abs]

private lemma tendstoUniformlyOn_zero_of_bound {ι β : Type*} {F : ι → β → ℝ} {g : ι → ℝ}
    {l : Filter ι} {s : Set β} (hg : Tendsto g l (𝓝 0))
    (hbound : ∀ᶠ x in l, ∀ r ∈ s, 0 ≤ F x r ∧ F x r ≤ g x) :
    TendstoUniformlyOn F 0 l s := by
  rw [tendstoUniformlyOn_zero_iff]
  intro ε hε
  filter_upwards [hbound, hg.eventually (gt_mem_nhds hε)] with x hx hgx r hr
  rw [abs_of_nonneg (hx r hr).1]
  exact (hx r hr).2.trans_lt hgx

section ClosedFormTwoNode
private lemma greQuadResidual_fin2 {α : Type*} {b : α → ℝ} {ke : α → α → ℝ} {x : Fin 2 → α}
    (hKb : (scaledErrorGram b ke x).PosDef) (y : Fin 2 → ℝ) :
    greQuadResidual b ke x y =
      (y 0 - y 1) ^ 2 /
        (scaledErrorGram b ke x 0 0 - 2 * scaledErrorGram b ke x 0 1 +
          scaledErrorGram b ke x 1 1) := by
  set K := scaledErrorGram b ke x
  have hsym : K 1 0 = K 0 1 := hKb.isHermitian.apply 0 1
  have hdet : K.det = K 0 0 * K 1 1 - K 0 1 ^ 2 := by rw [Matrix.det_fin_two, hsym]; ring
  have hdet_pos : 0 < K.det := hKb.det_pos
  have hden_pos : 0 < K 0 0 - 2 * K 0 1 + K 1 1 := by
    have hv : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
    have hq := hKb.dotProduct_mulVec_pos hv
    have hq' : star (![1, -1] : Fin 2 → ℝ) ⬝ᵥ K *ᵥ ![1, -1] = K 0 0 - 2 * K 0 1 + K 1 1 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hsym]; ring
    linarith
  have hinv : K⁻¹ = K.det⁻¹ • Matrix.of ![![K 1 1, -K 0 1], ![-K 0 1, K 0 0]] := by
    apply Matrix.inv_eq_right_inv; ext i j
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · change K.det⁻¹ * (K 0 0 * K 1 1 + K 0 1 * -K 0 1) = 1
      rw [show K 0 0 * K 1 1 + K 0 1 * -K 0 1 = K.det by rw [hdet]; ring,
        inv_mul_cancel₀ hdet_pos.ne']
    · change K.det⁻¹ * (K 0 0 * -K 0 1 + K 0 1 * K 0 0) = 0; ring
    · change K.det⁻¹ * (K 1 0 * K 1 1 + K 1 1 * -K 0 1) = 0; rw [hsym]; ring
    · change K.det⁻¹ * (K 1 0 * -K 0 1 + K 1 1 * K 0 0) = 1
      rw [show K 1 0 * -K 0 1 + K 1 1 * K 0 0 = K.det by rw [hsym, hdet]; ring,
        inv_mul_cancel₀ hdet_pos.ne']
  have h1 : dotProduct y (K⁻¹ *ᵥ y) =
      K.det⁻¹ * (K 1 1 * y 0 ^ 2 - 2 * K 0 1 * y 0 * y 1 + K 0 0 * y 1 ^ 2) := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h2 : dotProduct (fun _ ↦ 1) (K⁻¹ *ᵥ y) =
      K.det⁻¹ * ((K 1 1 - K 0 1) * y 0 + (K 0 0 - K 0 1) * y 1) := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  have h3 : dotProduct (fun _ ↦ 1) (K⁻¹ *ᵥ fun _ ↦ 1) = K.det⁻¹ * (K 0 0 - 2 * K 0 1 + K 1 1) := by
    rw [hinv]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [greQuadResidual, h1, h2, h3]; field_simp [hdet_pos.ne', hden_pos.ne']; rw [hdet]; ring

private lemma twoNode_den_pos {u v k00 k01 k11 : ℝ} (hv : 0 < v) (hk00 : 0 < k00)
    (hdetK : 0 < k00 * k11 - k01 ^ 2) : 0 < u ^ 2 * k00 - 2 * (u * v) * k01 + v ^ 2 * k11 := by
  have h1 : k00 * (u ^ 2 * k00 - 2 * (u * v) * k01 + v ^ 2 * k11) =
      (u * k00 - v * k01) ^ 2 + v ^ 2 * (k00 * k11 - k01 ^ 2) := by ring
  exact pos_of_mul_pos_right (by rw [h1]; positivity) hk00.le
private noncomputable def twoNodePowObj (y : Fin 2 → ℝ) (a b k00 k01 k11 r : ℝ) : ℝ :=
  -(y 0 - y 1) ^ 2 / ((a ^ (1 + r)) ^ 2 * k00 -
      2 * (a ^ (1 + r) * b ^ (1 + r)) * k01 + (b ^ (1 + r)) ^ 2 * k11) -
    Real.log ((a ^ (1 + r) * b ^ (1 + r)) ^ 2 * (k00 * k11 - k01 ^ 2))
private lemma continuous_twoNodePowObj {y : Fin 2 → ℝ} {a b k00 k01 k11 : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hk00 : 0 < k00) (hdetK : 0 < k00 * k11 - k01 ^ 2) :
    Continuous (twoNodePowObj y a b k00 k01 k11) := by
  have h1 : Continuous (fun r : ℝ ↦ a ^ (1 + r)) :=
    continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl ha0.ne'
  have h2 : Continuous (fun r : ℝ ↦ b ^ (1 + r)) :=
    continuous_const.rpow (continuous_const.add continuous_id) fun _ ↦ Or.inl hb0.ne'
  exact (continuous_const.div
    ((((h1.pow 2).mul continuous_const).sub
      ((continuous_const.mul (h1.mul h2)).mul continuous_const)).add
        ((h2.pow 2).mul continuous_const))
    fun _ ↦ (twoNode_den_pos (Real.rpow_pos_of_pos hb0 _) hk00 hdetK).ne').sub
    (Real.continuousOn_log.comp_continuous (((h1.mul h2).pow 2).mul continuous_const) fun _ ↦
      (mul_pos (pow_pos (mul_pos (Real.rpow_pos_of_pos ha0 _)
        (Real.rpow_pos_of_pos hb0 _)) 2) hdetK).ne')
private lemma exists_maxOn_Ici_twoNode_pow {y : Fin 2 → ℝ} {a b : ℝ} (ha0 : 0 < a)
    (hab : a ≤ b) (hb_half : b ≤ 1 / 2) (hy : y 0 ≠ y 1) (k00 k01 k11 : ℝ) (hk00 : 0 < k00)
    (hk11 : 0 < k11) (hdetK : 0 < k00 * k11 - k01 ^ 2) :
    ∃ r_star ∈ Set.Ici (0 : ℝ), IsMaxOn (twoNodePowObj y a b k00 k01 k11) (Set.Ici 0) r_star := by
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  let L := twoNodePowObj y a b k00 k01 k11
  have hden_pos : ∀ r : ℝ, 0 < (a ^ (1 + r)) ^ 2 * k00 - 2 * (a ^ (1 + r) * b ^ (1 + r)) * k01 +
      (b ^ (1 + r)) ^ 2 * k11 := fun _ ↦ twoNode_den_pos (Real.rpow_pos_of_pos hb0 _) hk00 hdetK
  have hden_le : ∀ r : ℝ, 0 ≤ r → (a ^ (1 + r)) ^ 2 * k00 - 2 * (a ^ (1 + r) * b ^ (1 + r)) * k01 +
      (b ^ (1 + r)) ^ 2 * k11 ≤ (2 * (k00 + k11)) * (b ^ (1 + r)) ^ 2 := fun r hr ↦ by
    have hab_r : a ^ (1 + r) ≤ b ^ (1 + r) :=
      Real.rpow_le_rpow ha0.le hab (by linarith)
    have habs : |k01| ≤ √k00 * √k11 := by
      rw [← Real.sqrt_mul hk00.le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    have hmul := mul_le_mul_of_nonneg_left ((neg_le_abs k01).trans habs)
      (show 0 ≤ 2 * (a ^ (1 + r) * b ^ (1 + r)) by positivity)
    have hsq := pow_le_pow_left₀ (Real.rpow_nonneg ha0.le _) hab_r 2
    nlinarith [Real.sq_sqrt hk00.le, Real.sq_sqrt hk11.le,
      sq_nonneg (a ^ (1 + r) * √k00 - b ^ (1 + r) * √k11)]
  have htend : Tendsto L atTop atBot := by
    let c₀ : ℝ := (y 0 - y 1) ^ 2 / (2 * (k00 + k11))
    have hc₀ : 0 < c₀ := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hy)) (by positivity)
    let c : ℝ := Real.log 4; have hc : 0 < c := Real.log_pos (by norm_num)
    let B : ℝ := 2 * (-Real.log a - Real.log b)
    let C : ℝ := 2 * (-Real.log a - Real.log b) - Real.log (k00 * k11 - k01 ^ 2)
    have hupper : ∀ r : ℝ, 0 ≤ r → L r ≤ -c₀ * (4 : ℝ) ^ r + B * r + C := fun r hr ↦ by
      have hq : c₀ / (b ^ (1 + r)) ^ 2 ≤ (y 0 - y 1) ^ 2 /
          ((a ^ (1 + r)) ^ 2 * k00 - 2 * (a ^ (1 + r) * b ^ (1 + r)) * k01 +
            (b ^ (1 + r)) ^ 2 * k11) := by
        have := mul_le_mul_of_nonneg_left (inv_anti₀ (hden_pos r) (hden_le r hr))
          (sq_nonneg (y 0 - y 1))
        convert this using 1
        · dsimp [c₀]; field_simp [(by positivity : (2 * (k00 + k11)) ≠ 0),
            (pow_pos (Real.rpow_pos_of_pos hb0 (1 + r)) 2).ne']
        · rw [div_eq_mul_inv]
      have h4 : (4 : ℝ) ^ r ≤ ((b ^ (1 + r)) ^ 2)⁻¹ := by
        have hsq : (b ^ (1 + r)) ^ 2 = (b ^ 2) ^ (1 + r) := by
          rw [← Real.rpow_natCast (b ^ (1 + r)) 2, ← Real.rpow_mul hb0.le,
            ← Real.rpow_natCast b 2, ← Real.rpow_mul hb0.le, mul_comm]
        rw [hsq, ← Real.rpow_neg (sq_nonneg b)]
        have hbase : (4 : ℝ) ≤ (b ^ 2)⁻¹ := by
          rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos hb0)]; nlinarith
        have h2 := Real.rpow_le_rpow (by norm_num) hbase (show (0 : ℝ) ≤ 1 + r by linarith)
        rw [Real.inv_rpow (sq_nonneg b), ← Real.rpow_neg (sq_nonneg b)] at h2
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h2
      have hmul4 : c₀ * (4 : ℝ) ^ r ≤ c₀ / (b ^ (1 + r)) ^ 2 := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h4 hc₀.le
      have hterm2 : -Real.log ((a ^ (1 + r) * b ^ (1 + r)) ^ 2 * (k00 * k11 - k01 ^ 2)) =
          B * r + C := by
        rw [Real.log_mul (pow_pos (mul_pos (Real.rpow_pos_of_pos ha0 _)
            (Real.rpow_pos_of_pos hb0 _)) 2).ne' hdetK.ne',
          Real.log_pow, Real.log_mul (Real.rpow_pos_of_pos ha0 _).ne'
            (Real.rpow_pos_of_pos hb0 _).ne',
          Real.log_rpow ha0, Real.log_rpow hb0, Nat.cast_ofNat]
        dsimp [B, C]; ring
      dsimp only [L, twoNodePowObj]; rw [neg_div]; linarith
    have h4_lb : ∀ r : ℝ, 0 ≤ r → 1 + c * r + (c * r) ^ 2 / 2 ≤ (4 : ℝ) ^ r := fun r hr ↦ by
      have hsq := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hr) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsq
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]; dsimp [c]; linarith
    have hquad_bot : Tendsto (fun r : ℝ ↦ -c₀ * (1 + c * r + (c * r) ^ 2 / 2) + B * r + C)
        atTop atBot := by
      have htop : Tendsto (fun r : ℝ ↦ r * ((c₀ * c ^ 2 / 2) * r + (c₀ * c - B)) + (c₀ - C))
          atTop atTop :=
        (Tendsto.atTop_mul_atTop₀ tendsto_id
          ((Tendsto.const_mul_atTop (by positivity) tendsto_id).atTop_add
            tendsto_const_nhds)).atTop_add tendsto_const_nhds
      exact (tendsto_neg_atTop_atBot.comp htop).congr fun r ↦ by dsimp; ring
    refine tendsto_atBot_mono' atTop ?_ hquad_bot
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with r hr
    exact (hupper r hr).trans (by nlinarith [h4_lb r hr])
  obtain ⟨R, hR⟩ := (tendsto_atBot.mp htend (L 0)).exists_forall_of_atTop
  obtain ⟨r_star, hr_mem, hr_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_max_right R 0⟩
    (continuous_twoNodePowObj ha0 hb0 hk00 hdetK).continuousOn
  refine ⟨r_star, hr_mem.1, fun r hr ↦ ?_⟩
  by_cases hle : r ≤ max R 0
  · exact hr_max ⟨hr, hle⟩
  · exact (hR r ((le_max_left R 0).trans (le_of_not_ge hle))).trans
      (hr_max ⟨le_rfl, le_max_right R 0⟩)
private lemma greLogQuasiLikelihood_fin2_vals {α : Type*} {b_fn : α → ℝ} {ke : α → α → ℝ}
    {xh : Fin 2 → α} (hKe : (Matrix.of fun i j ↦ ke (xh i) (xh j)).PosDef)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hb0 : b_fn (xh 0) = u) (hb1 : b_fn (xh 1) = v)
    (y : Fin 2 → ℝ) :
    greLogQuasiLikelihood b_fn ke xh y =
      -(y 0 - y 1) ^ 2 / (u ^ 2 * ke (xh 0) (xh 0) - 2 * (u * v) * ke (xh 0) (xh 1) +
          v ^ 2 * ke (xh 1) (xh 1)) -
        Real.log ((u * v) ^ 2 * (ke (xh 0) (xh 0) * ke (xh 1) (xh 1) -
          ke (xh 0) (xh 1) ^ 2)) := by
  have hbr_pos : ∀ i : Fin 2, 0 < b_fn (xh i) := fun i ↦ by
    fin_cases i
    · change 0 < b_fn (xh 0); rwa [hb0]
    · change 0 < b_fn (xh 1); rwa [hb1]
  have hKb := posDef_scaledErrorGram_of_posDef hKe hbr_pos
  have hsym : ke (xh 1) (xh 0) = ke (xh 0) (xh 1) := by simpa using hKe.isHermitian.apply 0 1
  rw [greLogQuasiLikelihood, greQuadResidual_fin2 hKb, det_scaledErrorGram, Matrix.det_fin_two,
    Fin.prod_univ_two]
  simp only [scaledErrorGram_apply, scaledErrorKernel_def, hb0, hb1, Matrix.of_apply, hsym, sq]
  congr 1; ring
end ClosedFormTwoNode
section Counterexamples
private lemma greLogQuasiLikelihood_fin2_pow {d : ℕ} {b_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {xh : Fin 2 → EuclideanSpace ℝ (Fin d)} (hxh_inj : Function.Injective xh)
    {a b r : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (hb0_val : b_fn (xh 0) = a ^ (1 + r))
    (hb1_val : b_fn (xh 1) = b ^ (1 + r)) (y : Fin 2 → ℝ) :
    let ke := paperGaussianKernel (d := d) 1
    greLogQuasiLikelihood b_fn ke xh y =
      twoNodePowObj y a b (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1)) (ke (xh 1) (xh 1)) r := by
  intro ke
  have hKe := (isStrictlyPosDefKernel_paperGaussianKernel (d := d)
    fun _ ↦ zero_lt_one).posDef_of_injective hxh_inj
  exact greLogQuasiLikelihood_fin2_vals hKe (Real.rpow_pos_of_pos ha0 _)
    (Real.rpow_pos_of_pos hb0 _) hb0_val hb1_val y

/-- **Counterexample to infimum-form monotonic parametrisation**: on $[0, 1]$ with
$b_r(x) = x^{1+r}$ for $r < 1$ and $b_r(x) = x^2$ for $r \ge 1$, the family satisfies
`IsInfMonotonicallyParametrised`, yet for $r_0 = 2$, `paperGaussianKernel 1`, nodes
$x_0 = 1/2, x_1 = 1$, and $g \in \mathcal{H}_{k_{b_{r_0}}}$, every $h \in (0, 1/2]$ admits a
global maximiser $\hat{r}_h \in [0, \infty)$ with $\hat{r}_h \le 1 < 2 = r_0$. -/
theorem exists_infMonotone_quasiLikelihood_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc 0 1}
    let b : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun r x ↦
      if r < 1 then (x 0) ^ (1 + r) else (x 0) ^ 2
    let ke : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := paperGaussianKernel 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 2], WithLp.toLp 2 ![1]]
    let r₀ : ℝ := 2
    let hke : Matrix.PosSemidef ke :=
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 1) fun _ ↦ zero_lt_one).posSemidef
    let hkb₀ : Matrix.PosSemidef (scaledErrorKernel (b r₀) ke) :=
      posSemidef_scaledErrorKernel (b r₀) hke
    let : RKHS ℝ hkb₀.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hkb₀.rkhs
    IsInfMonotonicallyParametrised X b ∧
      ∃ g : hkb₀.KolmogorovSpace,
        ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2),
          ∃ r_hat ∈ Set.Ici (0 : ℝ),
            IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
              (fun i ↦ g (h • x i))) (Set.Ici 0) r_hat ∧ r_hat ≤ 1 ∧ r_hat < r₀ := by
  intro X b ke x r₀ hke hkb₀ _
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ hr₁ hr₁₂
    let S := {l : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ r₁ ∧
      Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ b r₂ z / b r z) (𝓝[X \ {0}] 0) (𝓝 l)}
    have hb_nn : ∀ s : ℝ, ∀ z ∈ X \ {0}, 0 ≤ b s z := fun s z hz ↦ by
      dsimp [b]; split_ifs
      · exact Real.rpow_nonneg hz.1.1 _
      · exact sq_nonneg _
    have hzero_mem : (0 : ℝ) ∈ S := by
      refine ⟨0, le_rfl, hr₁, ?_⟩
      have hq_pos : 0 < min (1 + r₂) 2 - 1 := sub_pos.mpr (lt_min (by linarith) one_lt_two)
      have hproj : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (𝓝[X \ {0}] 0) (𝓝 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.tendsto 0).mono_left
          nhdsWithin_le_nhds
      have ht0 : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ (min (1 + r₂) 2 - 1))
          (𝓝[X \ {0}] 0) (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hq_pos.ne'] using
          (Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp hproj
      refine squeeze_zero' ?_ ?_ ht0
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact div_nonneg (hb_nn r₂ z hz) (hb_nn 0 z hz)
      · filter_upwards [self_mem_nhdsWithin] with z hz
        have hz0_pos : 0 < z 0 :=
          lt_of_le_of_ne hz.1.1 (fun h0 ↦ hz.2 (by ext i; fin_cases i; exact h0.symm))
        have hb0 : b 0 z = z 0 := by simp [b, Real.rpow_one]
        rw [hb0, ← show (z 0) ^ (min (1 + r₂) 2) / z 0 = (z 0) ^ (min (1 + r₂) 2 - 1) by
          rw [Real.rpow_sub hz0_pos, Real.rpow_one]]
        refine div_le_div_of_nonneg_right ?_ hz0_pos.le
        dsimp [b]; split_ifs
        · exact Real.rpow_le_rpow_of_exponent_ge hz0_pos hz.1.2 (min_le_left _ _)
        · rw [← Real.rpow_natCast (z 0) 2, Nat.cast_ofNat]
          exact Real.rpow_le_rpow_of_exponent_ge hz0_pos hz.1.2 (min_le_right _ _)
    have hnonneg : ∀ l ∈ S, 0 ≤ l := by
      rintro l ⟨r, _, _, hl⟩
      have hne : (𝓝[X \ {0}] (0 : EuclideanSpace ℝ (Fin 1))).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
        intro ε hε
        let δ := min (ε / 2) 1
        have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
        refine ⟨WithLp.toLp 2 ![δ], ⟨⟨hδ_pos.le, min_le_right _ _⟩, fun h0 ↦ ?_⟩, ?_⟩
        · have : δ = 0 := by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
          linarith
        · rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_one]
          have hnorm : √(‖(WithLp.toLp 2 ![δ] : EuclideanSpace ℝ (Fin 1)) 0‖ ^ 2) = δ := by
            simp [Real.norm_of_nonneg hδ_pos.le, Real.sqrt_sq hδ_pos.le]
          rw [hnorm]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
      refine ge_of_tendsto hl ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact div_nonneg (hb_nn r₂ z hz) (hb_nn r z hz)
    exact le_antisymm (csInf_le ⟨0, hnonneg⟩ hzero_mem) (le_csInf ⟨0, hzero_mem⟩ hnonneg)
  · refine ⟨hkb₀.kolmogorovFeature (WithLp.toLp 2 ![1]), fun h hh ↦ ?_⟩
    have hh0 : 0 < h := hh.1
    let xh : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ h • x i
    have hxh0 : (xh 0) 0 = h / 2 := by simp [xh, x]; ring
    have hxh1 : (xh 1) 0 = h := by simp [xh, x]
    have hxh_inj : Function.Injective xh := fun i j hij ↦ by
      have h0 : (xh i) 0 = (xh j) 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; dsimp at h0; linarith)
    have hKe : (Matrix.of fun i j ↦ ke (xh i) (xh j)).PosDef :=
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 1)
        fun _ ↦ zero_lt_one).posDef_of_injective hxh_inj
    have hk00 : 0 < ke (xh 0) (xh 0) := by simp [ke, paperGaussianKernel_def]
    have hdetK : 0 < ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - ke (xh 0) (xh 1) ^ 2 := by
      have hsym : ke (xh 1) (xh 0) = ke (xh 0) (xh 1) := by simpa using hKe.isHermitian.apply 0 1
      have hdet := hKe.det_pos; rw [Matrix.det_fin_two] at hdet; simpa [hsym, sq] using hdet
    let y : Fin 2 → ℝ := fun i ↦ hkb₀.kolmogorovFeature (WithLp.toLp 2 ![1]) (xh i)
    have hbr_eq : ∀ r s : ℝ, (if r < 1 then s ^ (1 + r) else s ^ 2) = s ^ (1 + min r 1) :=
      fun r s ↦ by
        split_ifs with hr
        · rw [min_eq_left hr.le]
        · rw [min_eq_right (le_of_not_gt hr)]; norm_num
    have hL_eq : ∀ r : ℝ, greLogQuasiLikelihood (b r) ke xh y =
        twoNodePowObj y (h / 2) h (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
          (ke (xh 1) (xh 1)) (min r 1) :=
      fun r ↦ greLogQuasiLikelihood_fin2_pow hxh_inj (by positivity) hh0
        (by dsimp [b]; rw [hxh0, hbr_eq]) (by dsimp [b]; rw [hxh1, hbr_eq]) y
    obtain ⟨r_hat, hr_hat_mem, hr_hat_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, le_rfl, zero_le_one⟩
        (continuous_twoNodePowObj (y := y) (show 0 < h / 2 by positivity)
          hh0 hk00 hdetK).continuousOn
    refine ⟨r_hat, hr_hat_mem.1, fun r hr ↦ ?_, hr_hat_mem.2, by linarith [hr_hat_mem.2]⟩
    change greLogQuasiLikelihood (b r) ke xh y ≤ greLogQuasiLikelihood (b r_hat) ke xh y
    rw [hL_eq r, hL_eq r_hat, min_eq_left hr_hat_mem.2]
    exact hr_hat_max ⟨le_min hr zero_le_one, min_le_right r 1⟩

/-- **Counterexample to componentwise multivariate consistency**: on $[0, 1]^2$ with
$b_{\mathbf{r}}(\mathbf{x}) = x_0^{1+r_0} + x_1^{1+r_1}$, uniform ratio decay holds under strict
componentwise order, yet for $\mathbf{r}_0 = (1, 1)$, `paperGaussianKernel 1`, and axis nodes
$x_0 = (0, 1/2), x_1 = (0, 1)$, every $h \in (0, 1/2]$ admits a global maximiser
$\hat{\mathbf{r}}_h \ge 0$ with $\hat{r}_{h,0} = 0 < 1 = r_{0,0}$. -/
theorem exists_multivariate_quasiLikelihood_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc 0 1}
    let b : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun r x ↦
      (x 0) ^ (1 + r 0) + (x 1) ^ (1 + r 1)
    let ke : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := paperGaussianKernel 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![0, 1]]
    let r₀ : Fin 2 → ℝ := ![1, 1]
    let hke : Matrix.PosSemidef ke :=
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 2) fun _ ↦ zero_lt_one).posSemidef
    let hkb₀ : Matrix.PosSemidef (scaledErrorKernel (b r₀) ke) :=
      posSemidef_scaledErrorKernel (b r₀) hke
    let : RKHS ℝ hkb₀.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hkb₀.rkhs
    (∀ r₁ r₂ : Fin 2 → ℝ, (∀ k, 0 ≤ r₁ k) → (∀ k, r₁ k < r₂ k) →
      TendstoUniformlyOn (fun z r ↦ b r₂ z / b r z) 0 (𝓝[X \ {0}] 0)
        {r : Fin 2 → ℝ | 0 ≤ r ∧ r ≤ r₁}) ∧
      ∃ g : hkb₀.KolmogorovSpace,
        ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2),
          ∃ r_hat : Fin 2 → ℝ, 0 ≤ r_hat ∧
            IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
              (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} r_hat ∧
            r_hat 0 = 0 ∧ r_hat 0 < r₀ 0 := by
  intro X b ke x r₀ hke hkb₀ _
  refine ⟨?_, ?_⟩
  · intro r₁ r₂ hr₁ hr₁₂
    let δ : ℝ := min (r₂ 0 - r₁ 0) (r₂ 1 - r₁ 1)
    have hδ : 0 < δ := lt_min (sub_pos.mpr (hr₁₂ 0)) (sub_pos.mpr (hr₁₂ 1))
    have hmaj : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ (max (z 0) (z 1)) ^ δ)
        (𝓝[X \ {0}] 0) (𝓝 0) := by
      have hp : ∀ k : Fin 2, Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k)
          (𝓝[X \ {0}] 0) (𝓝 0) := fun k ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
      have hmax0 : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ max (z 0) (z 1)) (𝓝[X \ {0}] 0)
          (𝓝 0) := by simpa using (hp 0).max (hp 1)
      simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using
        (Real.continuous_rpow_const hδ.le).continuousAt.tendsto.comp hmax0
    refine tendstoUniformlyOn_zero_of_bound hmaj ?_
    filter_upwards [self_mem_nhdsWithin] with z hz r ⟨hr0, hrr₁⟩
    refine ⟨div_nonneg
      (add_nonneg (Real.rpow_nonneg (hz.1 0).1 _) (Real.rpow_nonneg (hz.1 1).1 _))
      (add_nonneg (Real.rpow_nonneg (hz.1 0).1 _) (Real.rpow_nonneg (hz.1 1).1 _)), ?_⟩
    have hterm : ∀ k : Fin 2, (z k) ^ (1 + r₂ k) ≤ (max (z 0) (z 1)) ^ δ * (z k) ^ (1 + r k) := by
      intro k
      have hzk0 : 0 ≤ z k := (hz.1 k).1
      have hzk_m : z k ≤ max (z 0) (z 1) := by fin_cases k <;> simp
      by_cases hzk : z k = 0
      · have hr0k : 0 ≤ r k := hr0 k
        rw [hzk, Real.zero_rpow (by linarith [hr₁ k, hr₁₂ k]),
          Real.zero_rpow (by linarith), mul_zero]
      · have hzk_pos : 0 < z k := lt_of_le_of_ne hzk0 (Ne.symm hzk)
        have hδ_k : δ ≤ r₂ k - r₁ k := by
          fin_cases k <;> [exact min_le_left _ _; exact min_le_right _ _]
        calc (z k) ^ (1 + r₂ k) ≤ (z k) ^ (δ + (1 + r k)) :=
              Real.rpow_le_rpow_of_exponent_ge hzk_pos (hz.1 k).2 (by linarith [hrr₁ k])
          _ = (z k) ^ δ * (z k) ^ (1 + r k) := Real.rpow_add hzk_pos _ _
          _ ≤ (max (z 0) (z 1)) ^ δ * (z k) ^ (1 + r k) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hzk0 hzk_m hδ.le)
                (Real.rpow_nonneg hzk0 _)
    have hden_pos : 0 < b r z := by
      have hnz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hz.2 (by ext i; fin_cases i <;> [exact hboth.1; exact hboth.2])
      rcases hnz with h0 | h1
      · exact add_pos_of_pos_of_nonneg
          (Real.rpow_pos_of_pos (lt_of_le_of_ne (hz.1 0).1 (Ne.symm h0)) _)
          (Real.rpow_nonneg (hz.1 1).1 _)
      · exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (hz.1 0).1 _)
          (Real.rpow_pos_of_pos (lt_of_le_of_ne (hz.1 1).1 (Ne.symm h1)) _)
    rw [div_le_iff₀ hden_pos]; dsimp only [b]; linarith [hterm 0, hterm 1]
  · let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    refine ⟨hkb₀.kolmogorovFeature z₁, fun h hh ↦ ?_⟩
    have hh0 : 0 < h := hh.1; have hh1 : h ≤ 1 / 2 := hh.2
    let xh : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ h • x i
    have hxh00 : (xh 0) 0 = 0 := by simp [xh, x]
    have hxh01 : (xh 0) 1 = h / 2 := by simp [xh, x]; ring
    have hxh10 : (xh 1) 0 = 0 := by simp [xh, x]
    have hxh11 : (xh 1) 1 = h := by simp [xh, x]
    have hxh_inj : Function.Injective xh := fun i j hij ↦ by
      have h1 : (xh i) 1 = (xh j) 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; dsimp at h1; linarith)
    have hKe : (Matrix.of fun i j ↦ ke (xh i) (xh j)).PosDef :=
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 2)
        fun _ ↦ zero_lt_one).posDef_of_injective hxh_inj
    have hk00 : 0 < ke (xh 0) (xh 0) := by simp [ke, paperGaussianKernel_def]
    have hk11 : 0 < ke (xh 1) (xh 1) := by simp [ke, paperGaussianKernel_def]
    have hdetK : 0 < ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - ke (xh 0) (xh 1) ^ 2 := by
      have hsym : ke (xh 1) (xh 0) = ke (xh 0) (xh 1) := by simpa using hKe.isHermitian.apply 0 1
      have hdet := hKe.det_pos; rw [Matrix.det_fin_two] at hdet; simpa [hsym, sq] using hdet
    let y : Fin 2 → ℝ := fun i ↦ hkb₀.kolmogorovFeature z₁ (xh i)
    have hy01 : y 0 ≠ y 1 := by
      have hb1 : b r₀ z₁ = 1 := by simp [b, r₀, z₁]
      have h0 : y 0 = (h / 2) ^ 2 * Real.exp (-(h / 2 - 1) ^ 2) := by
        change hkb₀.kolmogorovFeature z₁ (xh 0) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb0 : b r₀ (xh 0) = (h / 2) ^ 2 := by dsimp [b, r₀]; rw [hxh00, hxh01]; norm_num
        have hke0 : ke (xh 0) z₁ = Real.exp (-(h / 2 - 1) ^ 2) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
          simp [hxh00, hxh01, z₁]
        rw [hb0, hb1, hke0]; ring
      have h1 : y 1 = h ^ 2 * Real.exp (-(h - 1) ^ 2) := by
        change hkb₀.kolmogorovFeature z₁ (xh 1) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb1' : b r₀ (xh 1) = h ^ 2 := by dsimp [b, r₀]; rw [hxh10, hxh11]; norm_num
        have hke1 : ke (xh 1) z₁ = Real.exp (-(h - 1) ^ 2) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
          simp [hxh10, hxh11, z₁]
        rw [hb1', hb1, hke1]; ring
      have hexp_lt : Real.exp (-(h / 2 - 1) ^ 2) < Real.exp (-(h - 1) ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hlt : y 0 < y 1 := by
        rw [h0, h1]
        exact mul_lt_mul (by nlinarith) hexp_lt.le (Real.exp_pos _) (sq_nonneg h)
      exact hlt.ne
    have hL_eq : ∀ r : Fin 2 → ℝ, 0 ≤ r → greLogQuasiLikelihood (b r) ke xh y =
        twoNodePowObj y (h / 2) h (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
          (ke (xh 1) (xh 1)) (r 1) :=
      fun r hr ↦ by
        have hr0 : 0 ≤ r 0 := hr 0
        exact greLogQuasiLikelihood_fin2_pow hxh_inj (by positivity) hh0
          (by dsimp [b]; rw [hxh00, hxh01, Real.zero_rpow (by linarith), zero_add])
          (by dsimp [b]; rw [hxh10, hxh11, Real.zero_rpow (by linarith), zero_add]) y
    obtain ⟨r₁_star, hr₁_ge, hr₁_max⟩ := exists_maxOn_Ici_twoNode_pow (by positivity)
      (by linarith : h / 2 ≤ h) hh1 hy01 (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
      (ke (xh 1) (xh 1)) hk00 hk11 hdetK
    have hr_hat_ge : (0 : Fin 2 → ℝ) ≤ ![0, r₁_star] :=
      fun k ↦ by fin_cases k <;> [exact le_rfl; exact hr₁_ge]
    refine ⟨![0, r₁_star], hr_hat_ge, fun r hr ↦ ?_, rfl, by simp [r₀]⟩
    change greLogQuasiLikelihood (b r) ke xh y ≤
      greLogQuasiLikelihood (b ![0, r₁_star]) ke xh y
    rw [hL_eq r hr, hL_eq ![0, r₁_star] hr_hat_ge]; exact hr₁_max (hr 1)

/-- **Strictly interior $(0, 1]^2$ counterexample to componentwise multivariate consistency**: on
$X = \{0\} \cup (0, 1]^2$ with the multiplicative power-law family
$b_{\mathbf{r}}(\mathbf{x}) = x_0^{1/2+r_0} x_1^{1/2+r_1}$, $b_{\mathbf{r}}(z) = 0 \iff z = 0$ on
$X$ and uniform ratio decay holds under strict componentwise order, yet for
$\mathbf{r}_0 = (1, 1)$, `paperGaussianKernel 1`, and strictly positive nodes $x_0 = (1/2, 1/2),
x_1 = (1, 1) \in (0, 1]^2$, every $h \in (0, 1/2]$ admits a global maximiser
$\hat{\mathbf{r}}_h \ge 0$ with $\hat{r}_{h,0} = 0 < 1 = r_{0,0}$. -/
theorem exists_interior_multivariate_quasiLikelihood_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 2)) :=
      {0} ∪ {x | ∀ i : Fin 2, x i ∈ Set.Ioc (0 : ℝ) 1}
    let b : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun r x ↦
      (x 0) ^ ((1 / 2 : ℝ) + r 0) * (x 1) ^ ((1 / 2 : ℝ) + r 1)
    let ke : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := paperGaussianKernel 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 1 / 2], WithLp.toLp 2 ![1, 1]]
    let r₀ : Fin 2 → ℝ := ![1, 1]
    let hkb₀ : Matrix.PosSemidef (scaledErrorKernel (b r₀) ke) :=
      posSemidef_scaledErrorKernel (b r₀)
        (isStrictlyPosDefKernel_paperGaussianKernel (d := 2) fun _ ↦ zero_lt_one).posSemidef
    let : RKHS ℝ hkb₀.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hkb₀.rkhs
    ((0 : EuclideanSpace ℝ (Fin 2)) ∈ X ∧ (∀ i k, x i k ∈ Set.Ioc (0 : ℝ) 1) ∧
      ∀ r : Fin 2 → ℝ, 0 ≤ r → ∀ z ∈ X, (0 ≤ b r z ∧ (b r z = 0 ↔ z = 0))) ∧
    (∀ r₁ r₂ : Fin 2 → ℝ, (∀ k, 0 ≤ r₁ k) → (∀ k, r₁ k < r₂ k) →
      TendstoUniformlyOn (fun z r ↦ b r₂ z / b r z) 0 (𝓝[X \ {0}] 0)
        {r : Fin 2 → ℝ | 0 ≤ r ∧ r ≤ r₁}) ∧
      ∃ g : hkb₀.KolmogorovSpace,
        ∀ h ∈ Set.Ioc (0 : ℝ) (1 / 2),
          ∃ r_hat : Fin 2 → ℝ, 0 ≤ r_hat ∧
            IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
              (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} r_hat ∧
            r_hat 0 = 0 ∧ r_hat 0 < r₀ 0 := by
  intro X b ke x r₀ hkb₀ _
  have hXdiff : X \ {0} = {z : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, z i ∈ Set.Ioc 0 1} := by
    ext z; simp only [X, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne, fun hz ↦ ⟨Or.inr hz, fun h0 ↦ ?_⟩⟩
    have := hz 0; rw [h0] at this; exact lt_irrefl (0 : ℝ) this.1
  refine ⟨⟨Or.inl rfl, fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [x] <;> norm_num,
      fun r hr z hz ↦ ?_⟩, ?_, ?_⟩
  · rcases hz with rfl | hz_pos
    · have h0 : b r 0 = 0 := by
        have hr0 : 0 ≤ r 0 := hr 0
        dsimp [b]; rw [Real.zero_rpow (by linarith), zero_mul]
      exact ⟨h0.ge, ⟨fun _ ↦ rfl, fun _ ↦ h0⟩⟩
    · have hp : 0 < b r z := mul_pos (Real.rpow_pos_of_pos (hz_pos 0).1 _)
        (Real.rpow_pos_of_pos (hz_pos 1).1 _)
      refine ⟨hp.le, ⟨fun h0 ↦ (hp.ne' h0).elim, fun h0 ↦ ?_⟩⟩
      exfalso; have := hz_pos 0; rw [h0] at this; exact lt_irrefl (0 : ℝ) this.1
  · intro r₁ r₂ hr₁ hr₁₂
    let δ : ℝ := r₂ 0 - r₁ 0
    have hδ : 0 < δ := sub_pos.mpr (hr₁₂ 0)
    have hp0 : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ δ) (𝓝[X \ {0}] 0) (𝓝 0) := by
      have hc : Tendsto (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (𝓝[X \ {0}] 0) (𝓝 0) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.tendsto 0).mono_left
          nhdsWithin_le_nhds
      simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using
        (Real.continuous_rpow_const hδ.le).continuousAt.tendsto.comp hc
    refine tendstoUniformlyOn_zero_of_bound hp0 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz r ⟨_, hrr₁⟩
    rw [hXdiff] at hz
    have hz0 := hz 0; have hz1 := hz 1
    refine ⟨div_nonneg (mul_nonneg (Real.rpow_nonneg hz0.1.le _) (Real.rpow_nonneg hz1.1.le _))
      (mul_nonneg (Real.rpow_nonneg hz0.1.le _) (Real.rpow_nonneg hz1.1.le _)), ?_⟩
    have hfac : b r₂ z / b r z =
        (z 0) ^ (r₂ 0 - r 0) * (z 1) ^ (r₂ 1 - r 1) := by
      dsimp [b]; rw [mul_div_mul_comm, ← Real.rpow_sub hz0.1, ← Real.rpow_sub hz1.1]
      congr 2 <;> ring
    rw [hfac]
    calc (z 0) ^ (r₂ 0 - r 0) * (z 1) ^ (r₂ 1 - r 1)
        ≤ (z 0) ^ δ * 1 := mul_le_mul
          (Real.rpow_le_rpow_of_exponent_ge hz0.1 hz0.2 (by
            have hrr0 : r 0 ≤ r₁ 0 := hrr₁ 0; dsimp [δ]; linarith))
          (Real.rpow_le_one hz1.1.le hz1.2 (by
            have hrr1 : r 1 ≤ r₁ 1 := hrr₁ 1; linarith [hr₁₂ 1]))
          (Real.rpow_nonneg hz1.1.le _) (Real.rpow_nonneg hz0.1.le _)
      _ = (z 0) ^ δ := mul_one _
  · let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    refine ⟨hkb₀.kolmogorovFeature z₁, fun h hh ↦ ?_⟩
    have hh0 : 0 < h := hh.1; have hh1 : h ≤ 1 / 2 := hh.2
    let xh : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ h • x i
    have hxh0 : ∀ k : Fin 2, (xh 0) k = h / 2 := fun k ↦ by fin_cases k <;> simp [xh, x] <;> ring
    have hxh1 : ∀ k : Fin 2, (xh 1) k = h := fun k ↦ by fin_cases k <;> simp [xh, x]
    have hxh_inj : Function.Injective xh := fun i j hij ↦ by
      have hx_eq : x i = x j := smul_right_injective _ hh0.ne' hij
      have h0 : x i 0 = x j 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx_eq
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [x] at h0)
    have hKe : (Matrix.of fun i j ↦ ke (xh i) (xh j)).PosDef :=
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 2)
        fun _ ↦ zero_lt_one).posDef_of_injective hxh_inj
    have hk00 : 0 < ke (xh 0) (xh 0) := by simp [ke, paperGaussianKernel_def]
    have hk11 : 0 < ke (xh 1) (xh 1) := by simp [ke, paperGaussianKernel_def]
    have hdetK : 0 < ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - ke (xh 0) (xh 1) ^ 2 := by
      have hsym : ke (xh 1) (xh 0) = ke (xh 0) (xh 1) := by simpa using hKe.isHermitian.apply 0 1
      have hdet := hKe.det_pos; rw [Matrix.det_fin_two] at hdet; simpa [hsym, sq] using hdet
    let y : Fin 2 → ℝ := fun i ↦ hkb₀.kolmogorovFeature z₁ (xh i)
    have hy01 : y 0 ≠ y 1 := by
      have hb1 : b r₀ z₁ = 1 := by simp [b, r₀, z₁]
      have h0 : y 0 = (h / 2) ^ 3 * Real.exp (-(2 * (h / 2 - 1) ^ 2)) := by
        change hkb₀.kolmogorovFeature z₁ (xh 0) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb0 : b r₀ (xh 0) = (h / 2) ^ 3 := by
          dsimp [b, r₀]; rw [hxh0 0, hxh0 1, ← Real.rpow_add (by positivity)]
          norm_num
        have hke0 : ke (xh 0) z₁ = Real.exp (-(2 * (h / 2 - 1) ^ 2)) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
          simp [hxh0 0, hxh0 1, z₁]; ring
        rw [hb0, hb1, hke0]; ring
      have h1 : y 1 = h ^ 3 * Real.exp (-(2 * (h - 1) ^ 2)) := by
        change hkb₀.kolmogorovFeature z₁ (xh 1) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb1' : b r₀ (xh 1) = h ^ 3 := by
          dsimp [b, r₀]; rw [hxh1 0, hxh1 1, ← Real.rpow_add hh0]; norm_num
        have hke1 : ke (xh 1) z₁ = Real.exp (-(2 * (h - 1) ^ 2)) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
          simp [hxh1 0, hxh1 1, z₁]; ring
        rw [hb1', hb1, hke1]; ring
      rw [h0, h1]
      have hexp_lt : Real.exp (-(2 * (h / 2 - 1) ^ 2)) < Real.exp (-(2 * (h - 1) ^ 2)) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hpow_lt : (h / 2) ^ 3 < h ^ 3 := by nlinarith [sq_pos_of_pos hh0]
      exact (mul_lt_mul hpow_lt hexp_lt.le (Real.exp_pos _) (by positivity)).ne
    have hL_eq : ∀ r : Fin 2 → ℝ, greLogQuasiLikelihood (b r) ke xh y =
        twoNodePowObj y (h / 2) h (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
          (ke (xh 1) (xh 1)) (r 0 + r 1) :=
      fun r ↦ greLogQuasiLikelihood_fin2_pow hxh_inj (by positivity) hh0
        (by dsimp [b]; rw [hxh0 0, hxh0 1, ← Real.rpow_add (by positivity)]; congr 1; ring)
        (by dsimp [b]; rw [hxh1 0, hxh1 1, ← Real.rpow_add hh0]; congr 1; ring) y
    obtain ⟨s_star, hs_ge, hs_max⟩ := exists_maxOn_Ici_twoNode_pow (by positivity)
      (by linarith : h / 2 ≤ h) hh1 hy01 (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
      (ke (xh 1) (xh 1)) hk00 hk11 hdetK
    have hr_hat_ge : (0 : Fin 2 → ℝ) ≤ ![0, s_star] :=
      fun k ↦ by fin_cases k <;> [exact le_rfl; exact hs_ge]
    refine ⟨![0, s_star], hr_hat_ge, fun r hr ↦ ?_, rfl, by simp [r₀]⟩
    change greLogQuasiLikelihood (b r) ke xh y ≤ greLogQuasiLikelihood (b ![0, s_star]) ke xh y
    rw [hL_eq r, hL_eq ![0, s_star]]
    simpa using hs_max (add_nonneg (hr 0) (hr 1))
end Counterexamples

section RepairedProposition12
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma ereal_le_liminf_of_forall_eventually {u : ℝ → ℝ} {a : ℝ}
    (hu : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), a - ε ≤ u h) :
    (a : EReal) ≤ Filter.liminf (fun h ↦ (u h : EReal)) (𝓝[>] 0) := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨t, hct, hta⟩ := exists_between hc
  have ht_eq : (t.toReal : EReal) = t := EReal.coe_toReal (ne_top_of_lt hta) (ne_bot_of_gt hct)
  have hra : t.toReal < a := EReal.coe_lt_coe_iff.mp (ht_eq.symm ▸ hta)
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), t ≤ (u h : EReal) := by
    filter_upwards [hu (a - t.toReal) (sub_pos.mpr hra)] with h hh
    rw [← ht_eq, EReal.coe_le_coe_iff]; linarith
  exact hct.trans_le (Filter.le_liminf_of_le (by isBoundedDefault) hev)

private lemma tendsto_smul_nhdsWithin_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {v : E} (hv : ∀ h ∈ Set.Ioc (0 : ℝ) 1, h • v ∈ X \ {0}) :
    Tendsto (fun h : ℝ ↦ h • v) (𝓝[>] (0 : ℝ)) (𝓝[X \ {0}] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left nhdsWithin_le_nhds
  exact ⟨by simpa using hid.smul_const v,
    by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh using hv h hh⟩
omit [DecidableEq ι] in
private lemma log_sum_lt_bound {a : ι → ℝ} {C : ℝ}
    (ha : ∀ i, a i < C / (2 * (Fintype.card ι : ℝ)) - 1) : 2 * ∑ i, a i < C := by
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ha i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (Fintype.card ι : ℝ) * (C / (2 * (Fintype.card ι : ℝ)) - 1) =
      C / 2 - (Fintype.card ι : ℝ) := by field_simp [hcard.ne']
  linarith

/-- **Scalar convergence-order ($p = 1$) quasi-likelihood consistency**: under
`IsSupMonotonicallyParametrised`, any family of global maximisers $\hat{r}_h \in [0, \infty)$
satisfies $\forall \varepsilon > 0$, $\hat{r}_h > r_0 - \varepsilon$ eventually as $h \to 0^+$,
and $(r_0 : \mathrm{EReal}) \le \liminf_{h \to 0^+} \hat{r}_h$. -/
theorem quasiLikelihood_scalar_consistency {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Hb₀ : Type*) [NormedAddCommGroup Hb₀] [InnerProductSpace ℝ Hb₀] [CompleteSpace Hb₀]
    [RKHS ℝ Hb₀ E ℝ] {X : Set E} {b : ℝ → E → ℝ} {ke : E → E → ℝ} {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hker₀ : ∀ u v, RKHS.kernel Hb₀ u v 1 = scaledErrorKernel (b r₀) ke u v)
    (hmono : IsSupMonotonicallyParametrised X b) {x : ι → E}
    (hx_mem : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, h • x i ∈ X \ {0})
    (hKe : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (Matrix.of fun i j ↦ ke (h • x i) (h • x j)).PosDef)
    (hb_pos : ∀ r ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 < b r (h • x i))
    {f : E → ℝ} (μ : ℝ) (g : Hb₀) (hf : ∀ z, f z = μ + g z) {r_hat : ℝ → ℝ}
    (hmax : ∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
      IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)))
        (Set.Ici 0) (r_hat h)) :
    (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ - ε < r_hat h) ∧
      (r₀ : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h : EReal)) (𝓝[>] 0) := by
  have hmain : ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ - ε < r_hat h := by
    intro ε hε
    by_cases hneg : r₀ - ε < 0
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with h hh; linarith [(hmax h hh).1]
    · push Not at hneg
      have hr1_lt : r₀ - ε < r₀ := by linarith
      let δ : ℝ := Real.exp (-‖g‖ ^ 2 / (2 * (Fintype.card ι : ℝ)) - 1)
      have hev_z := (tendstoUniformlyOn_zero_iff.mp (hmono (r₀ - ε) r₀ hneg hr1_lt)) δ
        (Real.exp_pos _)
      have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i,
          ∀ r ∈ {r : ℝ | 0 ≤ r ∧ r ≤ r₀ - ε}, |b r₀ (h • x i) / b r (h • x i)| < δ :=
        Filter.eventually_all.mpr fun i ↦
          (tendsto_smul_nhdsWithin_zero fun h hh ↦ hx_mem h hh i).eventually hev_z
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hev_all] with h hh hM_lt
      by_contra hle; push Not at hle
      have hsum_lt : 2 * ∑ i : ι, Real.log (b r₀ (h • x i) / b (r_hat h) (h • x i)) < -‖g‖ ^ 2 :=
        log_sum_lt_bound fun i ↦
          (Real.log_lt_log (div_pos (hb_pos r₀ hr₀ h hh i) (hb_pos (r_hat h) (hmax h hh).1 h hh i))
            ((le_abs_self _).trans_lt (hM_lt i (r_hat h) ⟨(hmax h hh).1, hle⟩))).trans_eq
            (Real.log_exp _)
      have hbound := greLogQuasiLikelihood_sub_le Hb₀ hker₀ (hKe h hh)
        (hb_pos r₀ hr₀ h hh) (hb_pos (r_hat h) (hmax h hh).1 h hh) μ g hf
      have hge0 : 0 ≤ greLogQuasiLikelihood (b (r_hat h)) ke (fun i ↦ h • x i)
          (fun i ↦ f (h • x i)) -
          greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) :=
        sub_nonneg.mpr ((hmax h hh).2 hr₀)
      linarith
  exact ⟨hmain, ereal_le_liminf_of_forall_eventually fun ε hε ↦ (hmain ε hε).mono fun _ h ↦ h.le⟩

/-- **Vector convergence-order ($p \ge 1$) sub-box exclusion**: under uniform componentwise ratio
decay on $[0, r_0 - \varepsilon]$, $\sup_{r \in [0, r_0 - \varepsilon]}
(\mathcal{L}_n^h(r) - \mathcal{L}_n^h(r_0)) \to -\infty$ as $h \to 0^+$, excluding all maximisers
from $[0, r_0 - \varepsilon]$. -/
theorem quasiLikelihood_vector_subbox_exclusion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} (Hb₀ : Type*) [NormedAddCommGroup Hb₀] [InnerProductSpace ℝ Hb₀]
    [CompleteSpace Hb₀] [RKHS ℝ Hb₀ E ℝ] {X : Set E} {b : (Fin p → ℝ) → E → ℝ} {ke : E → E → ℝ}
    {r₀ : Fin p → ℝ} (hr₀ : 0 ≤ r₀)
    (hker₀ : ∀ u v, RKHS.kernel Hb₀ u v 1 = scaledErrorKernel (b r₀) ke u v)
    (hmono : ∀ r₁ r₂ : Fin p → ℝ, 0 ≤ r₁ → (∀ k, r₁ k < r₂ k) →
      TendstoUniformlyOn (fun z r ↦ b r₂ z / b r z) 0 (𝓝[X \ {0}] 0)
        {r : Fin p → ℝ | 0 ≤ r ∧ r ≤ r₁})
    {x : ι → E} (hx_mem : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, h • x i ∈ X \ {0})
    (hKe : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (Matrix.of fun i j ↦ ke (h • x i) (h • x j)).PosDef)
    (hb_pos : ∀ r : Fin p → ℝ, 0 ≤ r → ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 < b r (h • x i))
    {f : E → ℝ} (μ : ℝ) (g : Hb₀) (hf : ∀ z, f z = μ + g z)
    {ε : Fin p → ℝ} (hε : ∀ k, 0 < ε k) (hr₁_nonneg : 0 ≤ r₀ - ε) :
    let box := {r : Fin p → ℝ | 0 ≤ r ∧ ∀ k, r k ≤ r₀ k - ε k}
    Tendsto (fun h : ℝ ↦ sSup ((fun r ↦
        greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) -
        greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i))) '' box))
      (𝓝[>] (0 : ℝ)) atBot ∧
    ∀ r_hat : ℝ → Fin p → ℝ,
      (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
        IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)))
          {r : Fin p → ℝ | 0 ≤ r} (r_hat h)) →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ¬ (∀ k, r_hat h k ≤ r₀ k - ε k) := by
  intro box
  have hbox_ne : box.Nonempty := ⟨0, le_rfl, fun k ↦ hr₁_nonneg k⟩
  have hbot : Tendsto (fun h : ℝ ↦ sSup ((fun r ↦
      greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) -
      greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i))) '' box))
      (𝓝[>] (0 : ℝ)) atBot := by
    rw [tendsto_atBot]; intro B
    let δ : ℝ := Real.exp ((B - ‖g‖ ^ 2) / (2 * (Fintype.card ι : ℝ)) - 1)
    have hev_z := (tendstoUniformlyOn_zero_iff.mp
      (hmono (r₀ - ε) r₀ hr₁_nonneg fun k ↦ sub_lt_self (r₀ k) (hε k))) δ (Real.exp_pos _)
    have hev_all : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ i,
        ∀ r ∈ {r : Fin p → ℝ | 0 ≤ r ∧ r ≤ r₀ - ε}, |b r₀ (h • x i) / b r (h • x i)| < δ :=
      Filter.eventually_all.mpr fun i ↦
        (tendsto_smul_nhdsWithin_zero fun h hh ↦ hx_mem h hh i).eventually hev_z
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one), hev_all] with h hh hM_lt
    refine csSup_le (hbox_ne.image _) ?_; rintro _ ⟨r, hr, rfl⟩
    have hsum_lt : 2 * ∑ i : ι, Real.log (b r₀ (h • x i) / b r (h • x i)) < B - ‖g‖ ^ 2 :=
      log_sum_lt_bound fun i ↦
        (Real.log_lt_log (div_pos (hb_pos r₀ hr₀ h hh i) (hb_pos r hr.1 h hh i))
          ((le_abs_self _).trans_lt (hM_lt i r ⟨hr.1, fun k ↦ hr.2 k⟩))).trans_eq (Real.log_exp _)
    have hbound := greLogQuasiLikelihood_sub_le Hb₀ hker₀ (hKe h hh)
      (hb_pos r₀ hr₀ h hh) (hb_pos r hr.1 h hh) μ g hf
    linarith
  refine ⟨hbot, fun r_hat hmax ↦ ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
    tendsto_atBot.mp hbot (-1)] with h hh hsup
  intro hbox_mem
  have hge0 : 0 ≤ greLogQuasiLikelihood (b (r_hat h)) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) -
      greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) :=
    sub_nonneg.mpr ((hmax h hh).2 hr₀)
  have hbdd_J : BddAbove ((fun r ↦
      greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) -
      greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i))) '' box) :=
    ⟨greLogQuasiLikelihood (b (r_hat h)) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) -
      greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)), by
      rintro _ ⟨r, hr, rfl⟩; exact sub_le_sub_right ((hmax h hh).2 hr.1) _⟩
  linarith [le_csSup hbdd_J ⟨r_hat h, ⟨(hmax h hh).1, hbox_mem⟩, rfl⟩]

/-- **Vector convergence-order ($p \ge 1$) componentwise consistency under uniform slice
determinant-ratio decay**: when for each coordinate $k$ and $\varepsilon > 0$,
$\prod_i (b_{r_0}(h x_i) / b_r(h x_i)) \to 0$ as $h \to 0^+$ uniformly over
$\{r \ge 0 \mid r_k \le r_{0,k} - \varepsilon\}$, every maximiser family satisfies
$(r_{0,k} : \mathrm{EReal}) \le \liminf_{h \to 0^+} \hat{r}_{h,k}$. -/
theorem quasiLikelihood_vector_componentwise_consistency {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} (Hb₀ : Type*) [NormedAddCommGroup Hb₀] [InnerProductSpace ℝ Hb₀]
    [CompleteSpace Hb₀] [RKHS ℝ Hb₀ E ℝ] {b : (Fin p → ℝ) → E → ℝ} {ke : E → E → ℝ}
    {r₀ : Fin p → ℝ} (hr₀ : 0 ≤ r₀)
    (hker₀ : ∀ u v, RKHS.kernel Hb₀ u v 1 = scaledErrorKernel (b r₀) ke u v) {x : ι → E}
    (hKe : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (Matrix.of fun i j ↦ ke (h • x i) (h • x j)).PosDef)
    (hb_pos : ∀ r : Fin p → ℝ, 0 ≤ r → ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 < b r (h • x i))
    (hslice : ∀ k : Fin p, ∀ ε > 0,
      TendstoUniformlyOn (fun (h : ℝ) r ↦ ∏ i, (b r₀ (h • x i) / b r (h • x i))) 0
        (𝓝[>] (0 : ℝ)) {r : Fin p → ℝ | 0 ≤ r ∧ r k ≤ r₀ k - ε})
    {f : E → ℝ} (μ : ℝ) (g : Hb₀) (hf : ∀ z, f z = μ + g z) {r_hat : ℝ → Fin p → ℝ}
    (hmax : ∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
      IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)))
        {r : Fin p → ℝ | 0 ≤ r} (r_hat h)) :
    (∀ k : Fin p, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ k - ε ≤ r_hat h k) ∧
      ∀ k : Fin p, (r₀ k : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h k : EReal)) (𝓝[>] 0) := by
  have hcomp : ∀ k : Fin p, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ k - ε ≤ r_hat h k := by
    intro k ε hε
    let δ : ℝ := Real.exp (-‖g‖ ^ 2 / 2 - 1)
    have hev_s := (tendstoUniformlyOn_zero_iff.mp (hslice k ε hε)) δ (Real.exp_pos _)
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one), hev_s] with h hh hlt
    by_contra hnot; push Not at hnot
    have hprod_pos : 0 < ∏ i, (b r₀ (h • x i) / b (r_hat h) (h • x i)) :=
      Finset.prod_pos fun i _ ↦
        div_pos (hb_pos r₀ hr₀ h hh i) (hb_pos (r_hat h) (hmax h hh).1 h hh i)
    have hprod_lt : ∏ i, (b r₀ (h • x i) / b (r_hat h) (h • x i)) < δ :=
      (le_abs_self _).trans_lt (hlt (r_hat h) ⟨(hmax h hh).1, hnot.le⟩)
    have hsum_eq : ∑ i, Real.log (b r₀ (h • x i) / b (r_hat h) (h • x i)) =
        Real.log (∏ i, (b r₀ (h • x i) / b (r_hat h) (h • x i))) :=
      (Real.log_prod fun i _ ↦
        (div_pos (hb_pos r₀ hr₀ h hh i) (hb_pos (r_hat h) (hmax h hh).1 h hh i)).ne').symm
    have hlog_lt : Real.log (∏ i, (b r₀ (h • x i) / b (r_hat h) (h • x i))) < -‖g‖ ^ 2 / 2 - 1 :=
      (Real.log_lt_log hprod_pos hprod_lt).trans_eq (Real.log_exp _)
    have hbound := greLogQuasiLikelihood_sub_le Hb₀ hker₀ (hKe h hh)
      (hb_pos r₀ hr₀ h hh) (hb_pos (r_hat h) (hmax h hh).1 h hh) μ g hf
    have hge0 : 0 ≤ greLogQuasiLikelihood (b (r_hat h)) ke (fun i ↦ h • x i)
        (fun i ↦ f (h • x i)) -
        greLogQuasiLikelihood (b r₀) ke (fun i ↦ h • x i) (fun i ↦ f (h • x i)) :=
      sub_nonneg.mpr ((hmax h hh).2 hr₀)
    linarith
  exact ⟨hcomp, fun k ↦ ereal_le_liminf_of_forall_eventually (hcomp k)⟩

/-- **Scalar power-law quasi-likelihood consistency witness**: on the closed unit ball with
$b_r(x) = \|x\|^{1+r}$, `paperGaussianKernel 1`, and interior nodes $x_0 = 1/4, x_1 = 1/2$, all
hypotheses of `quasiLikelihood_scalar_consistency` hold jointly with an explicit nonzero RKHS
truth and global maximisers $\hat{r}_h \ge 0$ over $h \in (0, 1]$. -/
theorem exists_powerLaw_quasiLikelihood_consistency_witness (r₀ : ℝ) (hr₀ : 0 ≤ r₀) :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let b : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun r x ↦ ‖x‖ ^ (1 + r)
    let ke : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := paperGaussianKernel 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![1 / 2]]
    let hke : Matrix.PosSemidef ke :=
      (isStrictlyPosDefKernel_paperGaussianKernel (d := 1) fun _ ↦ zero_lt_one).posSemidef
    let hkb₀ : Matrix.PosSemidef (scaledErrorKernel (b r₀) ke) :=
      posSemidef_scaledErrorKernel (b r₀) hke
    let : RKHS ℝ hkb₀.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hkb₀.rkhs
    IsSupMonotonicallyParametrised X b ∧
      (∃ (g : hkb₀.KolmogorovSpace) (r_hat : ℝ → ℝ),
        g ≠ 0 ∧
        (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
          IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
            (fun i ↦ g (h • x i))) (Set.Ici 0) (r_hat h)) ∧
        (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ - ε < r_hat h) ∧
        (r₀ : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h : EReal)) (𝓝[>] 0)) ∧
      (∀ (g : hkb₀.KolmogorovSpace) (r_hat : ℝ → ℝ),
        (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
          IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
            (fun i ↦ g (h • x i))) (Set.Ici 0) (r_hat h)) →
        (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ - ε < r_hat h) ∧
          (r₀ : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h : EReal)) (𝓝[>] 0)) := by
  classical
  intro X b ke x hke hkb₀ _
  have hmono : IsSupMonotonicallyParametrised X b := by
    intro r₁ r₂ _ hr₁₂
    have hδ : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
    have hn : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖) (𝓝[X \ {0}] 0) (𝓝 0) :=
      (by simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 1)) :
        Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    have ht0 : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ (r₂ - r₁)) (𝓝[X \ {0}] 0)
        (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow hδ.ne'] using
        (Real.continuous_rpow_const hδ.le).continuousAt.tendsto.comp hn
    refine tendstoUniformlyOn_zero_of_bound ht0 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz r ⟨_, hrr₁⟩
    have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz.2
    have hnle : ‖z‖ ≤ 1 := by simpa [X] using hz.1
    refine ⟨div_nonneg (Real.rpow_nonneg (norm_nonneg z) _)
      (Real.rpow_nonneg (norm_nonneg z) _), ?_⟩
    dsimp only [b]; rw [← Real.rpow_sub hnpos, show 1 + r₂ - (1 + r) = r₂ - r by ring]
    exact Real.rpow_le_rpow_of_exponent_ge hnpos hnle (by linarith)
  have hx_norm0 : ‖x 0‖ = 1 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [x]
  have hx_norm1 : ‖x 1‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [x]
  have hx_norm : ∀ i : Fin 2, 0 < ‖x i‖ ∧ ‖x i‖ ≤ 1 := fun i ↦ by
    fin_cases i
    · change 0 < ‖x 0‖ ∧ ‖x 0‖ ≤ 1; rw [hx_norm0]; norm_num
    · change 0 < ‖x 1‖ ∧ ‖x 1‖ ≤ 1; rw [hx_norm1]; norm_num
  have hx_mem : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, h • x i ∈ X \ {0} := fun h hh i ↦
    ⟨by simp only [X, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg hh.1.le]; nlinarith [(hx_norm i).1, (hx_norm i).2, hh.1, hh.2],
      smul_ne_zero hh.1.ne' (norm_pos_iff.mp (hx_norm i).1)⟩
  have hKe : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (Matrix.of fun i j ↦ ke (h • x i) (h • x j)).PosDef :=
    fun h hh ↦ (isStrictlyPosDefKernel_paperGaussianKernel (d := 1)
      fun _ ↦ zero_lt_one).posDef_of_injective fun i j hij ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [x] at h0; linarith [hh.1])
  have hb_pos : ∀ r ≥ 0, ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 < b r (h • x i) := fun _ _ h hh i ↦
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (hx_mem h hh i).2) _
  have hgen : ∀ (g : hkb₀.KolmogorovSpace) (r_hat : ℝ → ℝ),
      (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
        IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
          (fun i ↦ g (h • x i))) (Set.Ici 0) (r_hat h)) →
      (∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ - ε < r_hat h) ∧
        (r₀ : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h : EReal)) (𝓝[>] 0) :=
    fun g r_hat hmax ↦ quasiLikelihood_scalar_consistency hkb₀.KolmogorovSpace hr₀
      hkb₀.rkhs_kernel_one hmono hx_mem hKe hb_pos 0 g (fun _ ↦ by simp) hmax
  refine ⟨hmono, ?_, hgen⟩
  let z₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let g : hkb₀.KolmogorovSpace := hkb₀.kolmogorovFeature z₁
  have hz₁_norm : ‖z₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [z₁]
  have hbz₁ : b r₀ z₁ = 1 := by simp [b, hz₁_norm]
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hnorm : ‖g‖ ^ 2 = 1 := by
      dsimp only [g]
      rw [hkb₀.norm_kolmogorovFeature_sq, scaledErrorKernel_def, hbz₁]
      simp [ke, paperGaussianKernel_def]
    rw [hg0, norm_zero, zero_pow two_ne_zero] at hnorm
    norm_num at hnorm
  have hex : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∃ r_star : ℝ, 0 ≤ r_star ∧
      IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
        (fun i ↦ g (h • x i))) (Set.Ici 0) r_star := by
    intro h hh
    have hh0 : 0 < h := hh.1
    have hh1 : h ≤ 1 := hh.2
    let xh : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ h • x i
    have hxh_inj : Function.Injective xh := fun i j hij ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [xh, x] at h0; linarith)
    have hxh0_norm : ‖xh 0‖ = h / 4 := by
      simp [xh, norm_smul, Real.norm_of_nonneg hh0.le, hx_norm0]; ring
    have hxh1_norm : ‖xh 1‖ = h / 2 := by
      simp [xh, norm_smul, Real.norm_of_nonneg hh0.le, hx_norm1]; ring
    have hk00 : 0 < ke (xh 0) (xh 0) := by simp [ke, paperGaussianKernel_def]
    have hk11 : 0 < ke (xh 1) (xh 1) := by simp [ke, paperGaussianKernel_def]
    have hKe_h := hKe h hh
    have hdetK : 0 < ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - ke (xh 0) (xh 1) ^ 2 := by
      have hsym : ke (xh 1) (xh 0) = ke (xh 0) (xh 1) := by simpa using hKe_h.isHermitian.apply 0 1
      have hdet := hKe_h.det_pos; rw [Matrix.det_fin_two] at hdet; simpa [xh, hsym, sq] using hdet
    let y : Fin 2 → ℝ := fun i ↦ g (xh i)
    have hy01 : y 0 ≠ y 1 := by
      have h0 : y 0 = (h / 4) ^ (1 + r₀) * Real.exp (-(h / 4 - 1) ^ 2) := by
        change hkb₀.kolmogorovFeature z₁ (xh 0) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb0' : b r₀ (xh 0) = (h / 4) ^ (1 + r₀) := by dsimp [b]; rw [hxh0_norm]
        have hke0 : ke (xh 0) z₁ = Real.exp (-(h / 4 - 1) ^ 2) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_one]
          simp [xh, x, z₁]; ring
        rw [hb0', hbz₁, hke0]; ring
      have h1 : y 1 = (h / 2) ^ (1 + r₀) * Real.exp (-(h / 2 - 1) ^ 2) := by
        change hkb₀.kolmogorovFeature z₁ (xh 1) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb1' : b r₀ (xh 1) = (h / 2) ^ (1 + r₀) := by dsimp [b]; rw [hxh1_norm]
        have hke1 : ke (xh 1) z₁ = Real.exp (-(h / 2 - 1) ^ 2) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_one]
          simp [xh, x, z₁]; ring
        rw [hb1', hbz₁, hke1]; ring
      rw [h0, h1]
      have hpow_lt : (h / 4) ^ (1 + r₀) < (h / 2) ^ (1 + r₀) :=
        Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith)
      have hexp_lt : Real.exp (-(h / 4 - 1) ^ 2) < Real.exp (-(h / 2 - 1) ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact (mul_lt_mul hpow_lt hexp_lt.le (Real.exp_pos _) (by positivity)).ne
    have hL_eq : ∀ r : ℝ, greLogQuasiLikelihood (b r) ke xh y =
        twoNodePowObj y (h / 4) (h / 2) (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
          (ke (xh 1) (xh 1)) r :=
      fun r ↦ greLogQuasiLikelihood_fin2_pow hxh_inj (by positivity) (by positivity)
        (by dsimp [b]; rw [hxh0_norm]) (by dsimp [b]; rw [hxh1_norm]) y
    obtain ⟨r_star, hr_ge, hr_max⟩ := exists_maxOn_Ici_twoNode_pow (by positivity)
      (by linarith : h / 4 ≤ h / 2) (by linarith : h / 2 ≤ 1 / 2) hy01
      (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1)) (ke (xh 1) (xh 1)) hk00 hk11 hdetK
    refine ⟨r_star, hr_ge, fun r hr ↦ ?_⟩
    change greLogQuasiLikelihood (b r) ke xh y ≤ greLogQuasiLikelihood (b r_star) ke xh y
    rw [hL_eq r, hL_eq r_star]; exact hr_max hr
  let r_hat : ℝ → ℝ := fun h ↦ if hh : h ∈ Set.Ioc (0 : ℝ) 1 then (hex h hh).choose else 0
  have hmax_w : ∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
      IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
        (fun i ↦ g (h • x i))) (Set.Ici 0) (r_hat h) := fun h hh ↦ by
    simp only [r_hat, dite_eq_left hh]
    exact (hex h hh).choose_spec
  exact ⟨g, r_hat, hg_ne, hmax_w, hgen g r_hat hmax_w⟩

private lemma rpow_bernoulli_ge {p u : ℝ} (hp : 1 ≤ p) (hu : 0 < u) :
    1 + p * (u - 1) ≤ u ^ p := by
  by_cases hv : 1 + p * (u - 1) ≤ 0
  · exact hv.trans (Real.rpow_pos_of_pos hu p).le
  · push Not at hv
    set v : ℝ := 1 + p * (u - 1)
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have h1p : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hv hu)) (by positivity : (0 : ℝ) ≤ 1 / p)
    have h2 := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos one_pos hu)) h1p
    have hrhs : (1 / p) * (v / u - 1) + (1 - 1 / p) * (1 / u - 1) = 0 := by
      dsimp only [v]; field_simp [hp0.ne', hu.ne']; ring
    have hlhs : (1 / p) * Real.log (v / u) + (1 - 1 / p) * Real.log (1 / u) =
        (1 / p) * Real.log v - Real.log u := by
      rw [Real.log_div hv.ne' hu.ne', Real.log_div one_ne_zero hu.ne', Real.log_one, zero_sub]
      ring
    have hlog_le : Real.log v ≤ p * Real.log u := by
      have hadd : (1 / p) * Real.log v - Real.log u ≤ 0 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hadd hp0.le
      rw [mul_zero, mul_sub, ← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at hmul
      linarith
    calc v = Real.exp (Real.log v) := (Real.exp_log hv).symm
      _ ≤ Real.exp (Real.log u * p) := Real.exp_le_exp.mpr (by linarith)
      _ = u ^ p := (Real.rpow_def_of_pos hu p).symm

private lemma rpow_midpoint_le {p s₀ s₁ : ℝ} (hp : 1 ≤ p) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    ((s₀ + s₁) / 2) ^ p ≤ (s₀ ^ p + s₁ ^ p) / 2 := by
  set m : ℝ := (s₀ + s₁) / 2
  have hm0 : 0 < m := by positivity
  have hb0 := rpow_bernoulli_ge hp (div_pos hs₀ hm0)
  have hb1 := rpow_bernoulli_ge hp (div_pos hs₁ hm0)
  have hsum_u : 1 + p * (s₀ / m - 1) + (1 + p * (s₁ / m - 1)) = 2 := by
    have hs : s₀ / m + s₁ / m = 2 := by dsimp [m]; field_simp [hm0.ne']
    calc 1 + p * (s₀ / m - 1) + (1 + p * (s₁ / m - 1))
        = 2 + p * (s₀ / m + s₁ / m - 2) := by ring
      _ = 2 := by rw [hs]; ring
  have hdiv_rpow : 2 ≤ s₀ ^ p / m ^ p + s₁ ^ p / m ^ p := by
    rw [← Real.div_rpow hs₀.le hm0.le, ← Real.div_rpow hs₁.le hm0.le]
    linarith
  have hm_pow : 0 < m ^ p := Real.rpow_pos_of_pos hm0 p
  have hmul := mul_le_mul_of_nonneg_right hdiv_rpow hm_pow.le
  rw [add_mul, div_mul_cancel₀ _ hm_pow.ne', div_mul_cancel₀ _ hm_pow.ne'] at hmul
  linarith

/-- **Bivariate ($p = 2$) additive power-law quasi-likelihood consistency witness**: on
$\mathbb{R}^2$ with $b_{\mathbf{r}}(z) = |z_0|^{1+r_0} + |z_1|^{1+r_1}$, $\mathbf{r}_0 = (1, 1)$,
`paperGaussianKernel 1`, and interior nodes $x_0 = (1/4, 1/4), x_1 = (1/2, 1/2) \in (0, 1]^2$,
all hypotheses of `quasiLikelihood_vector_componentwise_consistency` hold jointly over
$[0, \infty)^2$ with an explicit nonzero RKHS truth and global maximisers $\hat{\mathbf{r}}_h$
over $h \in (0, 1]$. -/
theorem exists_vector_powerLaw_quasiLikelihood_consistency_witness :
    let b : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun r z ↦ |z 0| ^ (1 + r 0) + |z 1| ^ (1 + r 1)
    let ke : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := paperGaussianKernel 1
    let x : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 4, 1 / 4], WithLp.toLp 2 ![1 / 2, 1 / 2]]
    let r₀ : Fin 2 → ℝ := ![1, 1]
    let hkb₀ : Matrix.PosSemidef (scaledErrorKernel (b r₀) ke) :=
      posSemidef_scaledErrorKernel (b r₀)
        (isStrictlyPosDefKernel_paperGaussianKernel (d := 2) fun _ ↦ zero_lt_one).posSemidef
    let : RKHS ℝ hkb₀.KolmogorovSpace (EuclideanSpace ℝ (Fin 2)) ℝ := hkb₀.rkhs
    (∀ i k, x i k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∃ (g : hkb₀.KolmogorovSpace) (r_hat : ℝ → Fin 2 → ℝ),
        g ≠ 0 ∧
        (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
          IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
            (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} (r_hat h)) ∧
        (∀ k : Fin 2, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ k - ε ≤ r_hat h k) ∧
        ∀ k : Fin 2, (r₀ k : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h k : EReal)) (𝓝[>] 0)) ∧
      (∀ (g : hkb₀.KolmogorovSpace) (r_hat : ℝ → Fin 2 → ℝ),
        (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
          IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
            (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} (r_hat h)) →
        (∀ k : Fin 2, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ k - ε ≤ r_hat h k) ∧
          ∀ k : Fin 2, (r₀ k : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h k : EReal)) (𝓝[>] 0)) := by
  classical
  intro b ke x r₀ hkb₀ _
  have hx_ioc : ∀ i k : Fin 2, x i k ∈ Set.Ioc (0 : ℝ) 1 := fun i k ↦ by
    fin_cases i <;> fin_cases k <;> simp [x] <;> norm_num
  have hr₀ : (0 : Fin 2 → ℝ) ≤ r₀ := fun k ↦ by fin_cases k <;> simp [r₀]
  have hKe : ∀ h ∈ Set.Ioc (0 : ℝ) 1, (Matrix.of fun i j ↦ ke (h • x i) (h • x j)).PosDef :=
    fun h hh ↦ (isStrictlyPosDefKernel_paperGaussianKernel (d := 2)
      fun _ ↦ zero_lt_one).posDef_of_injective fun i j hij ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [x] at h0; linarith [hh.1])
  have hb_pos : ∀ r : Fin 2 → ℝ, 0 ≤ r → ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ i, 0 < b r (h • x i) :=
    fun r _ h hh i ↦ by
      have ha : 0 < |(h • x i) 0| := abs_pos.mpr (by
        change h * x i 0 ≠ 0; exact mul_ne_zero hh.1.ne' (hx_ioc i 0).1.ne')
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos ha _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hslice : ∀ k : Fin 2, ∀ ε > 0,
      TendstoUniformlyOn (fun (h : ℝ) r ↦ ∏ i, (b r₀ (h • x i) / b r (h • x i))) 0
        (𝓝[>] (0 : ℝ)) {r : Fin 2 → ℝ | 0 ≤ r ∧ r k ≤ r₀ k - ε} := by
    intro k ε hε
    have hr₀k : r₀ k = 1 := by fin_cases k <;> rfl
    rw [hr₀k]
    by_cases hneg : 1 - ε < 0
    · have hempty : {r : Fin 2 → ℝ | 0 ≤ r ∧ r k ≤ 1 - ε} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hr, hle⟩; have hrk0 : 0 ≤ r k := hr k; linarith
      rw [hempty]; exact tendstoUniformlyOn_empty
    · push Not at hneg
      have hfac_le : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ r : Fin 2 → ℝ, 0 ≤ r → r k ≤ 1 - ε →
          ∀ i : Fin 2, b r₀ (h • x i) / b r (h • x i) ≤ 2 * h ^ ε := by
        intro h hh r hr hrk i
        have hxi_eq : x i 0 = x i 1 := by fin_cases i <;> simp [x]
        have ha_pos : 0 < h * x i k := mul_pos hh.1 (hx_ioc i k).1
        have ha_le_h : h * x i k ≤ h := mul_le_of_le_one_right hh.1.le (hx_ioc i k).2
        have ha_le_one : h * x i k ≤ 1 := ha_le_h.trans hh.2
        have hnum : b r₀ (h • x i) = 2 * (h * x i k) ^ (2 : ℝ) := by
          change |h * x i 0| ^ (1 + r₀ 0) + |h * x i 1| ^ (1 + r₀ 1) = 2 * (h * x i k) ^ (2 : ℝ)
          have h0 : |h * x i 0| = h * x i k := by
            rw [abs_of_pos (mul_pos hh.1 (hx_ioc i 0).1)]; fin_cases k <;> simp [hxi_eq]
          have h1 : |h * x i 1| = h * x i k := by
            rw [abs_of_pos (mul_pos hh.1 (hx_ioc i 1).1)]; fin_cases k <;> simp [hxi_eq]
          rw [h0, h1]; dsimp [r₀]; norm_num; ring
        have hden : (h * x i k) ^ (2 - ε) ≤ b r (h • x i) := by
          have hk_term : |(h • x i) k| ^ (1 + r k) ≤ b r (h • x i) := by
            dsimp [b]; fin_cases k
            · exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
            · exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
          have habs : |(h • x i) k| = h * x i k := abs_of_pos ha_pos
          rw [habs] at hk_term
          exact (Real.rpow_le_rpow_of_exponent_ge ha_pos ha_le_one (by linarith)).trans hk_term
        calc b r₀ (h • x i) / b r (h • x i)
            ≤ (2 * (h * x i k) ^ (2 : ℝ)) / (h * x i k) ^ (2 - ε) := by
              rw [hnum]
              exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ha_pos _) hden
          _ = 2 * (h * x i k) ^ ε := by
              rw [mul_div_assoc, ← Real.rpow_sub ha_pos, show (2 : ℝ) - (2 - ε) = ε by ring]
          _ ≤ 2 * h ^ ε :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le ha_le_h hε.le) zero_le_two
      have hprod_le : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∀ r : Fin 2 → ℝ, 0 ≤ r → r k ≤ 1 - ε →
          (∏ i, (b r₀ (h • x i) / b r (h • x i))) ≤ (2 * h ^ ε) ^ 2 := by
        intro h hh r hr hrk
        rw [Fin.prod_univ_two, sq]
        exact mul_le_mul (hfac_le h hh r hr hrk 0) (hfac_le h hh r hr hrk 1)
          (div_pos (hb_pos r₀ hr₀ h hh 1) (hb_pos r hr h hh 1)).le
          (mul_nonneg zero_le_two (Real.rpow_nonneg hh.1.le _))
      have hmaj : Tendsto (fun h : ℝ ↦ (2 * h ^ ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hrp : Tendsto (fun h : ℝ ↦ h ^ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa [Real.zero_rpow hε.ne'] using
            ((Real.continuous_rpow_const hε.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa using (hrp.const_mul 2).pow 2
      refine tendstoUniformlyOn_zero_of_bound hmaj ?_
      filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with h hh r ⟨hr, hrk⟩
      exact ⟨Finset.prod_nonneg fun i _ ↦
        (div_pos (hb_pos r₀ hr₀ h hh i) (hb_pos r hr h hh i)).le, hprod_le h hh r hr hrk⟩
  have hgen : ∀ (g : hkb₀.KolmogorovSpace) (r_hat : ℝ → Fin 2 → ℝ),
      (∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
        IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
          (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} (r_hat h)) →
      (∀ k : Fin 2, ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), r₀ k - ε ≤ r_hat h k) ∧
        ∀ k : Fin 2, (r₀ k : EReal) ≤ Filter.liminf (fun h ↦ (r_hat h k : EReal)) (𝓝[>] 0) :=
    fun g r_hat hmax ↦ quasiLikelihood_vector_componentwise_consistency hkb₀.KolmogorovSpace hr₀
      hkb₀.rkhs_kernel_one hKe hb_pos hslice 0 g (fun _ ↦ by simp) hmax
  refine ⟨hx_ioc, ?_, hgen⟩
  let z₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let g : hkb₀.KolmogorovSpace := hkb₀.kolmogorovFeature z₁
  have hbz₁ : b r₀ z₁ = 2 := by simp [b, r₀, z₁]; norm_num
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hnorm : ‖g‖ ^ 2 = 4 := by
      dsimp only [g]
      rw [hkb₀.norm_kolmogorovFeature_sq, scaledErrorKernel_def, hbz₁]
      simp [ke, paperGaussianKernel_def]; norm_num
    rw [hg0, norm_zero, zero_pow two_ne_zero] at hnorm
    norm_num at hnorm
  have hex : ∀ h ∈ Set.Ioc (0 : ℝ) 1, ∃ r_hat : Fin 2 → ℝ, 0 ≤ r_hat ∧
      IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
        (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} r_hat := by
    intro h hh
    have hh0 : 0 < h := hh.1; have hh1 : h ≤ 1 := hh.2
    let a : ℝ := h / 4; let c : ℝ := h / 2
    have ha0 : 0 < a := by positivity
    have hc0 : 0 < c := by positivity
    have hac : a < c := by dsimp [a, c]; linarith
    have hc_half : c ≤ 1 / 2 := by dsimp [c]; linarith
    have hc1 : c < 1 := by linarith
    let xh : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ h • x i
    have hxh0 : ∀ k : Fin 2, (xh 0) k = a := fun k ↦ by fin_cases k <;> simp [xh, x, a] <;> ring
    have hxh1 : ∀ k : Fin 2, (xh 1) k = c := fun k ↦ by fin_cases k <;> simp [xh, x, c] <;> ring
    have hKe_h := hKe h hh
    have hk00_val : ke (xh 0) (xh 0) = 1 := by simp [ke, paperGaussianKernel_def]
    have hk11_val : ke (xh 1) (xh 1) = 1 := by simp [ke, paperGaussianKernel_def]
    have hk00 : 0 < ke (xh 0) (xh 0) := by simp [hk00_val]
    have hk11 : 0 < ke (xh 1) (xh 1) := by simp [hk11_val]
    have hdetK : 0 < ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - ke (xh 0) (xh 1) ^ 2 := by
      have hsym : ke (xh 1) (xh 0) = ke (xh 0) (xh 1) := by simpa using hKe_h.isHermitian.apply 0 1
      have hdet := hKe_h.det_pos; rw [Matrix.det_fin_two] at hdet; simpa [xh, hsym, sq] using hdet
    have hk01_val : ke (xh 0) (xh 1) = Real.exp (-h ^ 2 / 8) := by
      dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
      simp [hxh0 0, hxh0 1, hxh1 0, hxh1 1, a, c]; ring
    have hk01_gt : 1 / 2 < ke (xh 0) (xh 1) := by
      have hexp_ge := Real.add_one_le_exp (-h ^ 2 / 8)
      have hh_sq : h ^ 2 ≤ 1 := pow_le_one₀ hh0.le hh1
      rw [hk01_val]; linarith
    let y : Fin 2 → ℝ := fun i ↦ g (xh i)
    have hy01_half : y 0 / 2 ≠ y 1 / 2 := by
      have h0 : y 0 = 4 * a ^ 2 * Real.exp (-(2 * (a - 1) ^ 2)) := by
        change hkb₀.kolmogorovFeature z₁ (xh 0) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb0' : b r₀ (xh 0) = 2 * a ^ 2 := by
          dsimp [b, r₀]; rw [hxh0 0, hxh0 1, abs_of_pos ha0]; norm_num; ring
        have hke0 : ke (xh 0) z₁ = Real.exp (-(2 * (a - 1) ^ 2)) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
          simp [hxh0 0, hxh0 1, z₁]; ring
        rw [hb0', hbz₁, hke0]; ring
      have h1 : y 1 = 4 * c ^ 2 * Real.exp (-(2 * (c - 1) ^ 2)) := by
        change hkb₀.kolmogorovFeature z₁ (xh 1) = _
        rw [hkb₀.rkhs_apply, hkb₀.inner_kolmogorovFeature, scaledErrorKernel_def]
        have hb1' : b r₀ (xh 1) = 2 * c ^ 2 := by
          dsimp [b, r₀]; rw [hxh1 0, hxh1 1, abs_of_pos hc0]; norm_num; ring
        have hke1 : ke (xh 1) z₁ = Real.exp (-(2 * (c - 1) ^ 2)) := by
          dsimp only [ke]; rw [paperGaussianKernel_def, Fin.sum_univ_two]
          simp [hxh1 0, hxh1 1, z₁]; ring
        rw [hb1', hbz₁, hke1]; ring
      have hlt : y 0 < y 1 := by
        rw [h0, h1]
        have hexp_lt : Real.exp (-(2 * (a - 1) ^ 2)) < Real.exp (-(2 * (c - 1) ^ 2)) :=
          Real.exp_lt_exp.mpr (by nlinarith only [ha0, hac, hc_half])
        have hsq_lt : 4 * a ^ 2 < 4 * c ^ 2 := by nlinarith only [ha0, hac]
        exact mul_lt_mul hsq_lt hexp_lt.le (Real.exp_pos _) (by positivity)
      exact (div_lt_div_of_pos_right hlt zero_lt_two).ne
    have hdiag_eq : ∀ s : ℝ, greLogQuasiLikelihood (b ![s, s]) ke xh y =
        twoNodePowObj (fun i ↦ y i / 2) a c (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1))
          (ke (xh 1) (xh 1)) s - Real.log 16 := fun s ↦ by
      have hb0_s : b ![s, s] (xh 0) = 2 * a ^ (1 + s) := by
        dsimp [b]; rw [hxh0 0, hxh0 1, abs_of_pos ha0]
        change a ^ (1 + s) + a ^ (1 + s) = 2 * a ^ (1 + s); ring
      have hb1_s : b ![s, s] (xh 1) = 2 * c ^ (1 + s) := by
        dsimp [b]; rw [hxh1 0, hxh1 1, abs_of_pos hc0]
        change c ^ (1 + s) + c ^ (1 + s) = 2 * c ^ (1 + s); ring
      rw [greLogQuasiLikelihood_fin2_vals hKe_h
        (mul_pos zero_lt_two (Real.rpow_pos_of_pos ha0 _))
        (mul_pos zero_lt_two (Real.rpow_pos_of_pos hc0 _)) hb0_s hb1_s y]
      set k00 := ke (xh 0) (xh 0); set k01 := ke (xh 0) (xh 1); set k11 := ke (xh 1) (xh 1)
      have hden_s : 0 < (a ^ (1 + s)) ^ 2 * k00 - 2 * (a ^ (1 + s) * c ^ (1 + s)) * k01 +
          (c ^ (1 + s)) ^ 2 * k11 :=
        twoNode_den_pos (Real.rpow_pos_of_pos hc0 _) hk00 hdetK
      have hfrac : -(y 0 - y 1) ^ 2 / ((2 * a ^ (1 + s)) ^ 2 * k00 -
            2 * (2 * a ^ (1 + s) * (2 * c ^ (1 + s))) * k01 + (2 * c ^ (1 + s)) ^ 2 * k11) =
          -(y 0 / 2 - y 1 / 2) ^ 2 / ((a ^ (1 + s)) ^ 2 * k00 -
            2 * (a ^ (1 + s) * c ^ (1 + s)) * k01 + (c ^ (1 + s)) ^ 2 * k11) := by
        have hden4 : (2 * a ^ (1 + s)) ^ 2 * k00 -
              2 * (2 * a ^ (1 + s) * (2 * c ^ (1 + s))) * k01 + (2 * c ^ (1 + s)) ^ 2 * k11 =
            4 * ((a ^ (1 + s)) ^ 2 * k00 - 2 * (a ^ (1 + s) * c ^ (1 + s)) * k01 +
              (c ^ (1 + s)) ^ 2 * k11) := by ring
        rw [hden4]; field_simp [hden_s.ne']; ring
      have hP : 0 < (a ^ (1 + s) * c ^ (1 + s)) ^ 2 * (k00 * k11 - k01 ^ 2) :=
        mul_pos (pow_pos (mul_pos (Real.rpow_pos_of_pos ha0 _)
          (Real.rpow_pos_of_pos hc0 _)) 2) hdetK
      have hlog : Real.log ((2 * a ^ (1 + s) * (2 * c ^ (1 + s))) ^ 2 * (k00 * k11 - k01 ^ 2)) =
          Real.log 16 + Real.log ((a ^ (1 + s) * c ^ (1 + s)) ^ 2 * (k00 * k11 - k01 ^ 2)) := by
        rw [show (2 * a ^ (1 + s) * (2 * c ^ (1 + s))) ^ 2 * (k00 * k11 - k01 ^ 2) =
            16 * ((a ^ (1 + s) * c ^ (1 + s)) ^ 2 * (k00 * k11 - k01 ^ 2)) by ring,
          Real.log_mul (by norm_num) hP.ne']
      dsimp only [twoNodePowObj]; rw [hfrac, hlog]; ring
    have hdiag_dom : ∀ r : Fin 2 → ℝ, 0 ≤ r → ∃ r_tilde : ℝ, 0 ≤ r_tilde ∧
        greLogQuasiLikelihood (b r) ke xh y ≤
          greLogQuasiLikelihood (b ![r_tilde, r_tilde]) ke xh y := by
      intro r hr
      have hr0 : 0 ≤ r 0 := hr 0; have hr1 : 0 ≤ r 1 := hr 1
      let s₀ : ℝ := c ^ (1 + r 0); let s₁ : ℝ := c ^ (1 + r 1)
      have hs0_pos : 0 < s₀ := Real.rpow_pos_of_pos hc0 _
      have hs1_pos : 0 < s₁ := Real.rpow_pos_of_pos hc0 _
      have hs0_le : s₀ ≤ c := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by linarith : (1 : ℝ) ≤ 1 + r 0)
      have hs1_le : s₁ ≤ c := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hc0 hc1.le (by linarith : (1 : ℝ) ≤ 1 + r 1)
      have havg_pos : 0 < (s₀ + s₁) / 2 := by positivity
      have havg_le : (s₀ + s₁) / 2 ≤ c := by linarith
      have hlogc_neg : Real.log c < 0 := Real.log_neg hc0 hc1
      let r_tilde : ℝ := Real.log ((s₀ + s₁) / 2) / Real.log c - 1
      have hr_tilde_ge : 0 ≤ r_tilde := by
        have hlog_le : Real.log ((s₀ + s₁) / 2) ≤ Real.log c := Real.log_le_log havg_pos havg_le
        have hdiv : 1 ≤ Real.log ((s₀ + s₁) / 2) / Real.log c := by
          rw [le_div_iff_of_neg hlogc_neg]; linarith
        dsimp [r_tilde]; linarith
      have hc_rt : c ^ (1 + r_tilde) = (s₀ + s₁) / 2 := by
        rw [show 1 + r_tilde = Real.log ((s₀ + s₁) / 2) / Real.log c by dsimp [r_tilde]; ring,
          Real.rpow_def_of_pos hc0, mul_div_cancel₀ _ hlogc_neg.ne, Real.exp_log havg_pos]
      let p : ℝ := Real.log a / Real.log c
      have hp_gt : 1 < p := by
        have hlog_lt : Real.log a < Real.log c := Real.log_lt_log ha0 hac
        dsimp [p]; rw [lt_div_iff_of_neg hlogc_neg]; linarith
      have hcp : c ^ p = a := by
        rw [Real.rpow_def_of_pos hc0, show Real.log c * p = Real.log a by
          dsimp [p]; field_simp [hlogc_neg.ne], Real.exp_log ha0]
      have harpow : ∀ t : ℝ, a ^ (1 + t) = (c ^ (1 + t)) ^ p := fun t ↦ by
        rw [← Real.rpow_mul hc0.le, mul_comm, Real.rpow_mul hc0.le, hcp]
      have havg_rpow := rpow_midpoint_le hp_gt.le hs0_pos hs1_pos
      let u₀' : ℝ := b ![r_tilde, r_tilde] (xh 0)
      let u₀ : ℝ := b r (xh 0)
      let u₁ : ℝ := b r (xh 1)
      have hu0'_eq : u₀' = 2 * a ^ (1 + r_tilde) := by
        dsimp [u₀', b]; rw [hxh0 0, hxh0 1, abs_of_pos ha0]
        change a ^ (1 + r_tilde) + a ^ (1 + r_tilde) = 2 * a ^ (1 + r_tilde); ring
      have hu0_eq : u₀ = a ^ (1 + r 0) + a ^ (1 + r 1) := by
        dsimp [u₀, b]; rw [hxh0 0, hxh0 1, abs_of_pos ha0]
      have hu1_eq : u₁ = s₀ + s₁ := by
        dsimp [u₁, b, s₀, s₁]; rw [hxh1 0, hxh1 1, abs_of_pos hc0]
      have hu1_rt : b ![r_tilde, r_tilde] (xh 1) = u₁ := by
        dsimp [b]; rw [hxh1 0, hxh1 1, abs_of_pos hc0]
        change c ^ (1 + r_tilde) + c ^ (1 + r_tilde) = u₁
        rw [hc_rt, hu1_eq]; ring
      have hu0'_pos : 0 < u₀' := by rw [hu0'_eq]; positivity
      have hu0_pos : 0 < u₀ := by rw [hu0_eq]; positivity
      have hu1_pos : 0 < u₁ := by rw [hu1_eq]; positivity
      have hu_le : u₀' ≤ u₀ := by
        rw [hu0'_eq, hu0_eq, harpow r_tilde, harpow (r 0), harpow (r 1), hc_rt]
        change 2 * ((s₀ + s₁) / 2) ^ p ≤ s₀ ^ p + s₁ ^ p; linarith
      have hu_half : u₀ ≤ u₁ / 2 := by
        have hhalf_le : ∀ t : ℝ, 0 ≤ t → a ^ (1 + t) ≤ c ^ (1 + t) / 2 := fun t ht ↦ by
          have ha_eq : a = (1 / 2) * c := by dsimp [a, c]; ring
          rw [ha_eq, Real.mul_rpow (by positivity) hc0.le]
          have hpow : (1 / 2 : ℝ) ^ (1 + t) ≤ 1 / 2 := by
            have hle : (1 / 2 : ℝ) ^ (1 + t) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
            simpa using hle
          exact (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hc0.le _)).trans_eq (by ring)
        rw [hu0_eq, hu1_eq]
        exact (add_le_add (hhalf_le (r 0) hr0) (hhalf_le (r 1) hr1)).trans_eq (by ring)
      refine ⟨r_tilde, hr_tilde_ge, ?_⟩
      rw [greLogQuasiLikelihood_fin2_vals hKe_h hu0_pos hu1_pos rfl rfl y,
        greLogQuasiLikelihood_fin2_vals hKe_h hu0'_pos hu1_pos rfl hu1_rt y]
      set k01 := ke (xh 0) (xh 1)
      have hdet1 : 0 < 1 - k01 ^ 2 := by simpa [hk00_val, hk11_val] using hdetK
      have hlog_le : Real.log ((u₀' * u₁) ^ 2 * (ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - k01 ^ 2)) ≤
          Real.log ((u₀ * u₁) ^ 2 * (ke (xh 0) (xh 0) * ke (xh 1) (xh 1) - k01 ^ 2)) := by
        rw [hk00_val, hk11_val, one_mul]
        exact Real.log_le_log (mul_pos (pow_pos (mul_pos hu0'_pos hu1_pos) 2) hdet1)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hu0'_pos hu1_pos).le
            (mul_le_mul_of_nonneg_right hu_le hu1_pos.le) 2) hdet1.le)
      have hden_r_pos : 0 < u₀ ^ 2 * ke (xh 0) (xh 0) - 2 * (u₀ * u₁) * k01 +
          u₁ ^ 2 * ke (xh 1) (xh 1) := twoNode_den_pos hu1_pos hk00 hdetK
      have hden_le : u₀ ^ 2 * ke (xh 0) (xh 0) - 2 * (u₀ * u₁) * k01 +
          u₁ ^ 2 * ke (xh 1) (xh 1) ≤
          u₀' ^ 2 * ke (xh 0) (xh 0) - 2 * (u₀' * u₁) * k01 + u₁ ^ 2 * ke (xh 1) (xh 1) := by
        rw [hk00_val, hk11_val, mul_one, mul_one, mul_one]
        have h2k : u₁ < 2 * u₁ * k01 := by
          rw [mul_comm 2 u₁, mul_assoc]
          exact lt_mul_of_one_lt_right hu1_pos (by linarith [hk01_gt])
        have hdiff_nn : 0 ≤ (u₀ - u₀') * (2 * u₁ * k01 - (u₀ + u₀')) :=
          mul_nonneg (sub_nonneg.mpr hu_le) (by linarith)
        linarith
      have hquad_le : -(y 0 - y 1) ^ 2 / (u₀ ^ 2 * ke (xh 0) (xh 0) - 2 * (u₀ * u₁) * k01 +
            u₁ ^ 2 * ke (xh 1) (xh 1)) ≤
          -(y 0 - y 1) ^ 2 / (u₀' ^ 2 * ke (xh 0) (xh 0) - 2 * (u₀' * u₁) * k01 +
            u₁ ^ 2 * ke (xh 1) (xh 1)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden_r_pos hden_le
      linarith
    obtain ⟨s_star, hs_ge, hs_max⟩ := exists_maxOn_Ici_twoNode_pow
      (y := fun i ↦ y i / 2) ha0 hac.le hc_half hy01_half
      (ke (xh 0) (xh 0)) (ke (xh 0) (xh 1)) (ke (xh 1) (xh 1)) hk00 hk11 hdetK
    have hr_hat_ge : (0 : Fin 2 → ℝ) ≤ ![s_star, s_star] :=
      fun k ↦ by fin_cases k <;> exact hs_ge
    refine ⟨![s_star, s_star], hr_hat_ge, fun r hr ↦ ?_⟩
    obtain ⟨r_tilde, hrt_ge, hrt_le⟩ := hdiag_dom r hr
    change greLogQuasiLikelihood (b r) ke xh y ≤
      greLogQuasiLikelihood (b ![s_star, s_star]) ke xh y
    refine hrt_le.trans ?_
    rw [hdiag_eq r_tilde, hdiag_eq s_star]
    exact sub_le_sub_right (hs_max hrt_ge) _
  let r_hat : ℝ → Fin 2 → ℝ := fun h ↦
    if hh : h ∈ Set.Ioc (0 : ℝ) 1 then (hex h hh).choose else 0
  have hmax_w : ∀ h ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ r_hat h ∧
      IsMaxOn (fun r ↦ greLogQuasiLikelihood (b r) ke (fun i ↦ h • x i)
        (fun i ↦ g (h • x i))) {r : Fin 2 → ℝ | 0 ≤ r} (r_hat h) := fun h hh ↦ by
    simp only [r_hat, dite_eq_left hh]
    exact (hex h hh).choose_spec
  exact ⟨g, r_hat, hg_ne, hmax_w, hgen g r_hat hmax_w⟩
end RepairedProposition12
end QuasiLikelihood
end Papers.arxiv_2401_07562
