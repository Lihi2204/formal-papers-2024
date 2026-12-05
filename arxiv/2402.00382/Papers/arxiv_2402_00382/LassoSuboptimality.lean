module

public import Papers.arxiv_2402_00382.LassoLowerBounds

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Design-Dependent Suboptimality of the Penalized Lasso

Non-asymptotic $\ell_2^2$ estimation risk lower bounds demonstrating the design-dependent
minimax suboptimality of the $\ell_1$-penalized Lasso estimator—even under an instance-optimal
oracle choice of regularization parameter $\lambda > 0$ or arbitrary measurable data-dependent
penalty selection—over minimum-singular-value design classes $\mathcal{X}_{n, d}(B)$ on weak- and
hard-sparsity $\ell_p$ parameter balls ($p \in [0, 1]$).

## Main declarations

- **Soft-thresholding representation of Lasso on $X_\alpha$**:
  `Papers.«arxiv-2402.00382».lassoEstimate_lassoLowerDesign_apply`,
  `Papers.«arxiv-2402.00382».norm_lassoEstimate_lassoLowerDesign_sub_sq`.
- **Pointwise auxiliary term bounds**:
  `Papers.«arxiv-2402.00382».min_lassoTermOne_lassoTermTwo_le_oracleLassoSqErr`,
  `Papers.«arxiv-2402.00382».lassoAuxZ_mul_le_lassoTermOne`,
  `Papers.«arxiv-2402.00382».sum_lassoAuxW_le_lassoTermTwo`.
- **Instance-optimal & data-dependent Lasso suboptimality**:
  `Papers.«arxiv-2402.00382».exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse`,
  `Papers.«arxiv-2402.00382».exists_mem_lpQuasiBall_zero_lasso_suboptimal_hard_sparse`,
  `Papers.«arxiv-2402.00382».integrable_lassoEstimate_dataDependent_sub_sq`,
  `Papers.«arxiv-2402.00382».integral_oracleLassoSqErr_le_dataDependent`,
  `Papers.«arxiv-2402.00382».exists_mem_lpQuasiBall_dataDependent_lasso_suboptimal_weak_sparse`,
  `exists_mem_lpQuasiBall_zero_dataDependent_lasso_suboptimal_hard_sparse`.
- **Design-class suprema, `BddAbove` guards, and polynomial separation at $d = n, B = \sqrt{n}$**:
  `Papers.«arxiv-2402.00382».integral_oracleLassoSqErr_le`,
  `Papers.«arxiv-2402.00382».bddAbove_integral_oracleLassoSqErr_image`,
  `Papers.«arxiv-2402.00382».bddAbove_sSup_oracleLassoSqErr_designClass`,
  `Papers.«arxiv-2402.00382».sSup_oracleLassoSqErr_hard_sparse_ge`,
  `Papers.«arxiv-2402.00382».sSup_oracleLassoSqErr_weak_sparse_ge`,
  `Papers.«arxiv-2402.00382».lasso_suboptimal_example_weak_sparse`,
  `Papers.«arxiv-2402.00382».lasso_suboptimal_example_hard_sparse`,
  `Papers.«arxiv-2402.00382».exists_pos_const_lasso_suboptimal_example`.

## Source correspondence

Adapted from Reese Pathak and Cong Ma, *On the design-dependent suboptimality of the Lasso*
(`arXiv:2402.00382v1`, `https://arxiv.org/abs/2402.00382`, CC0 1.0 Universal public-domain
dedication `https://creativecommons.org/publicdomain/zero/1.0/`), file
`lasso_suboptimality.tex`:
- Section 1.4, Corollary 1 (and data-dependent penalty discussion, lines 426–434):
  `lasso_suboptimal_example_weak_sparse`, `lasso_suboptimal_example_hard_sparse`,
  `exists_pos_const_lasso_suboptimal_example`, `integrable_lassoEstimate_dataDependent_sub_sq`,
  `integral_oracleLassoSqErr_le_dataDependent`,
  `exists_mem_lpQuasiBall_dataDependent_lasso_suboptimal_weak_sparse`,
  `exists_mem_lpQuasiBall_zero_dataDependent_lasso_suboptimal_hard_sparse`.
- Section 2, Theorem 3 (and condition-maximized displays in Proof of Corollary 1, lines 633–737):
  `exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse`,
  `exists_mem_lpQuasiBall_zero_lasso_suboptimal_hard_sparse`, `integral_oracleLassoSqErr_le`,
  `sSup_oracleLassoSqErr_hard_sparse_ge`, `sSup_oracleLassoSqErr_weak_sparse_ge`.
- Section 3.3, Eq. (13) and Lemma 3 (lines 1195–1219): `lassoEstimate_lassoLowerDesign_apply`,
  `norm_lassoEstimate_lassoLowerDesign_sub_sq`.
- Section 3.3, Eq. (14): `min_lassoTermOne_lassoTermTwo_le_oracleLassoSqErr`.
- Section 3.3, Lemma 4: `lassoAuxZ_mul_le_lassoTermOne`.
- Section 3.3, Lemma 5 (Eq. (17)): `sum_lassoAuxW_le_lassoTermTwo`.

## Formalization notes

- **Section 2, Proof of Corollary 1 (lines 709–722) — moderate-SNR lower bound in the
  condition-maximized weak-sparse display**: Choosing
  $\alpha^\star(p) = (\tau_n^2 d^{2 / p})^{p / (4 - p)} \ge 1$ in
  `sSup_oracleLassoSqErr_weak_sparse_ge` requires $d^{-2 / p} \le \tau_n^2 = \sigma^2 B / (R^2 n)$
  (`hsnr`); Theorem 3(a) and Corollary 1(a) hold unconditionally. See
  `Papers/arxiv-2402.00382/README.md`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix RealInnerProductSpace NNReal ENNReal Topology

namespace Papers.arxiv_2402_00382

private lemma ofLp_toEuclideanLin_eq {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : (X.toEuclideanLin v).ofLp = X *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) X v

private lemma norm_toEuclideanLin_sq_eq_dot_gram {n d : ℕ} (X : Matrix (Fin n) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖X.toEuclideanLin v‖ ^ 2 = v.ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← gramMatrix_def, dotProduct_gramMatrix_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) (congrFun (ofLp_toEuclideanLin_eq X v) i)

private def secondHalfEmb' (d : ℕ) : Fin (d / 2) ↪ Fin d :=
  ⟨fun j ↦ ⟨d / 2 + j.1, by omega⟩, fun _ _ heq ↦ Fin.ext (by
    have hv : _ = _ := congrArg Fin.val heq; dsimp at hv; omega)⟩

/-! ### 1. Exact Soft-Thresholding Representation of Lasso on $X_\alpha$ -/

section LassoSoftThresholdDecomposition

private lemma norm_toEuclideanLin_sub_sq_eq_add_ols {n d : ℕ} {X : Matrix (Fin n) (Fin d) ℝ}
    (hX : (Xᵀ * X).PosDef) (y : EuclideanSpace ℝ (Fin n)) (ϑ : EuclideanSpace ℝ (Fin d)) :
    ‖X.toEuclideanLin ϑ - y‖ ^ 2 =
      ‖X.toEuclideanLin (ϑ - olsEstimate X y)‖ ^ 2 +
        ‖X.toEuclideanLin (olsEstimate X y) - y‖ ^ 2 := by
  set z := olsEstimate X y
  have hunit : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det (Xᵀ * X)).mp hX.isUnit
  have horth : ⟪X.toEuclideanLin (ϑ - z), X.toEuclideanLin z - y⟫ = 0 := by
    rw [PiLp.inner_apply]
    have hvec : Xᵀ *ᵥ ((X.toEuclideanLin z - y).ofLp) = 0 := by
      rw [WithLp.ofLp_sub, ofLp_toEuclideanLin_eq, ofLp_olsEstimate, multipleOlsEstimate_def,
        gramMatrix_def, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec, sub_self]
    have hdot : ((ϑ - z).ofLp) ⬝ᵥ (Xᵀ *ᵥ ((X.toEuclideanLin z - y).ofLp)) =
        ∑ i : Fin n, ((X.toEuclideanLin z - y) i) * (X.toEuclideanLin (ϑ - z) i) := by
      rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, dotProduct_comm,
        ← Matrix.dotProduct_mulVec]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((X.toEuclideanLin z - y).ofLp i) * ((X *ᵥ (ϑ - z).ofLp) i) =
        ((X.toEuclideanLin z - y).ofLp i) * ((X.toEuclideanLin (ϑ - z)).ofLp i)
      rw [ofLp_toEuclideanLin_eq]
    have hzero : ((ϑ - z).ofLp) ⬝ᵥ (Xᵀ *ᵥ ((X.toEuclideanLin z - y).ofLp)) = 0 := by
      rw [hvec, dotProduct_zero]
    simpa only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, hdot] using hzero
  rw [show X.toEuclideanLin ϑ - y = X.toEuclideanLin (ϑ - z) + (X.toEuclideanLin z - y) by
    rw [map_sub]; abel, norm_add_sq_real, horth, mul_zero, add_zero]

private lemma lassoObj_lassoLowerDesign_eq {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {B α : ℝ}
    (hB : 0 < B) (hα : 1 ≤ α) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    lassoObj n lam (lassoLowerDesign n d B α) y ϑ =
      (1 / (n : ℝ)) * ‖(lassoLowerDesign n d B α).toEuclideanLin
          (olsEstimate (lassoLowerDesign n d B α) y) - y‖ ^ 2 +
        ∑ i : Fin d, ((if i.1 < d / 2 then α / B else 1 / B) *
          (olsEstimate (lassoLowerDesign n d B α) y i - ϑ i) ^ 2 + 2 * lam * |ϑ i|) := by
  set X := lassoLowerDesign n d B α; set z := olsEstimate X y
  have hgram : (1 / (n : ℝ)) * ‖X.toEuclideanLin (ϑ - z)‖ ^ 2 =
      ∑ i : Fin d, (if i.1 < d / 2 then α / B else 1 / B) * (z i - ϑ i) ^ 2 := by
    rw [norm_toEuclideanLin_sq_eq_dot_gram,
      show (1 / (n : ℝ)) * ((ϑ - z).ofLp ⬝ᵥ ((Xᵀ * X) *ᵥ (ϑ - z).ofLp)) =
        (ϑ - z).ofLp ⬝ᵥ (((1 / (n : ℝ)) • (Xᵀ * X)) *ᵥ (ϑ - z).ofLp) by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul],
      one_div_smul_lassoLowerDesign_gram hdn hB (by linarith), dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_diagonal]; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
  rw [lassoObj_def, norm_toEuclideanLin_sub_sq_eq_add_ols
    (posDef_gram_lassoLowerDesign hn hdn hB hα) y ϑ]
  change (1 / (n : ℝ)) * (‖X.toEuclideanLin (ϑ - z)‖ ^ 2 + ‖X.toEuclideanLin z - y‖ ^ 2) +
    2 * lam * (∑ i : Fin d, |ϑ i|) = _
  rw [mul_add, hgram, Finset.mul_sum]
  linarith [(Finset.sum_add_distrib (s := Finset.univ)
    (f := fun i : Fin d ↦ (if i.1 < d / 2 then α / B else 1 / B) * (z i - ϑ i) ^ 2)
    (g := fun i : Fin d ↦ 2 * lam * |ϑ i|)).symm]

/-- Coordinatewise soft-thresholding formula for the penalized Lasso on `lassoLowerDesign n d B α`:
for $1 \le n$, $d \le n$, $0 < B$, $1 \le \alpha$, and $0 \le \lambda$, coordinate $i$ equals
$S_{\lambda B / \alpha}(\hat{\theta}^{\mathsf{OLS}}_i)$ when $i < \lfloor d / 2 \rfloor$ and
$S_{\lambda B}(\hat{\theta}^{\mathsf{OLS}}_i)$ when $\lfloor d / 2 \rfloor \le i$. -/
theorem lassoEstimate_lassoLowerDesign_apply {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) {B α lam : ℝ}
    (hB : 0 < B) (hα : 1 ≤ α) (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n)) (i : Fin d) :
    (lassoEstimate lam (lassoLowerDesign n d B α) y) i =
      if i.1 < d / 2 then
        Real.softThreshold (lam * B / α) (olsEstimate (lassoLowerDesign n d B α) y i)
      else Real.softThreshold (lam * B) (olsEstimate (lassoLowerDesign n d B α) y i) := by
  set X := lassoLowerDesign n d B α; set z := olsEstimate X y; have hα_pos : 0 < α := by linarith
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j : Fin d ↦
    if j.1 < d / 2 then Real.softThreshold (lam * B / α) (z j)
    else Real.softThreshold (lam * B) (z j)
  suffices hu : u = lassoEstimate lam X y by simp only [← hu, u]
  rw [lassoEstimate_eq_iff hn (posDef_gram_lassoLowerDesign hn hdn hB hα) hlam y u]; intro ϑ
  rw [lassoObj_lassoLowerDesign_eq hn hdn hB hα lam y u,
    lassoObj_lassoLowerDesign_eq hn hdn hB hα lam y ϑ]
  refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  by_cases hj : j.1 < d / 2
  · simp only [hj, ↓reduceIte, show u j = Real.softThreshold (lam * B / α) (z j) by simp [u, hj]]
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.proximal_le_forall_iff_eq_softThreshold (by positivity) (z j)
        (Real.softThreshold (lam * B / α) (z j))).mpr rfl (ϑ j))
      (show 0 ≤ 2 * (α / B) by positivity)
    linarith [show 2 * (α / B) * ((1 / 2) * (z j - Real.softThreshold (lam * B / α) (z j)) ^ 2 +
        lam * B / α * |Real.softThreshold (lam * B / α) (z j)|) =
        α / B * (z j - Real.softThreshold (lam * B / α) (z j)) ^ 2 +
          2 * lam * |Real.softThreshold (lam * B / α) (z j)| by field_simp [hB.ne', hα_pos.ne'],
      show 2 * (α / B) * ((1 / 2) * (z j - ϑ j) ^ 2 + lam * B / α * |ϑ j|) =
        α / B * (z j - ϑ j) ^ 2 + 2 * lam * |ϑ j| by field_simp [hB.ne', hα_pos.ne']]
  · simp only [hj, ↓reduceIte, show u j = Real.softThreshold (lam * B) (z j) by simp [u, hj]]
    have hmul := mul_le_mul_of_nonneg_left
      ((Real.proximal_le_forall_iff_eq_softThreshold (by positivity) (z j)
        (Real.softThreshold (lam * B) (z j))).mpr rfl (ϑ j))
      (show 0 ≤ 2 * (1 / B) by positivity)
    linarith [show 2 * (1 / B) * ((1 / 2) * (z j - Real.softThreshold (lam * B) (z j)) ^ 2 +
        lam * B * |Real.softThreshold (lam * B) (z j)|) =
        1 / B * (z j - Real.softThreshold (lam * B) (z j)) ^ 2 +
          2 * lam * |Real.softThreshold (lam * B) (z j)| by field_simp [hB.ne'],
      show 2 * (1 / B) * ((1 / 2) * (z j - ϑ j) ^ 2 + lam * B * |ϑ j|) =
        1 / B * (z j - ϑ j) ^ 2 + 2 * lam * |ϑ j| by field_simp [hB.ne']]

/-- Squared Euclidean error decomposition of `lassoEstimate` on `lassoLowerDesign n d B α` into
its high-SNR block ($i < \lfloor d / 2 \rfloor$) and low-SNR block
($\lfloor d / 2 \rfloor \le i$). -/
theorem norm_lassoEstimate_lassoLowerDesign_sub_sq {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {B α lam : ℝ} (hB : 0 < B) (hα : 1 ≤ α) (hlam : 0 ≤ lam)
    (θstar : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖lassoEstimate lam (lassoLowerDesign n d B α) y - θstar‖ ^ 2 =
      (∑ i : Fin d with i.1 < d / 2,
          (Real.softThreshold (lam * B / α)
              (olsEstimate (lassoLowerDesign n d B α) y i) - θstar i) ^ 2) +
        (∑ i : Fin d with d / 2 ≤ i.1,
          (Real.softThreshold (lam * B)
              (olsEstimate (lassoLowerDesign n d B α) y i) - θstar i) ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i.1 < d / 2)]
  congr 1
  · exact Finset.sum_congr rfl fun i hi ↦ by
      simp [lassoEstimate_lassoLowerDesign_apply hn hdn hB hα hlam y i, (Finset.mem_filter.mp hi).2]
  · rw [show Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < d / 2) =
        Finset.univ.filter (fun i : Fin d ↦ d / 2 ≤ i.1) by ext i; simp]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simp [lassoEstimate_lassoLowerDesign_apply hn hdn hB hα hlam y i,
        not_lt.mpr (Finset.mem_filter.mp hi).2]

end LassoSoftThresholdDecomposition

/-! ### 2. Pointwise Auxiliary Bounds for $T_1, T_2, Z, W_i$ -/

section PointwiseLowerBounds

/-- Pointwise regime-splitting lower bound on `oracleLassoSqErr` for `lassoLowerDesign n d B α`
and `lassoLowerParam η`:
$\min(T_1, T_2(\eta)) \le \inf_{\lambda > 0} \|\hat{\theta}_\lambda(X_\alpha, y) -
\theta^\star(\eta)\|_2^2$. -/
theorem min_lassoTermOne_lassoTermTwo_le_oracleLassoSqErr {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n)
    {B α : ℝ} (hB : 0 < B) (hα : 1 ≤ α) (σ : ℝ) (η : EuclideanSpace ℝ (Fin (d / 2)))
    (y : EuclideanSpace ℝ (Fin n)) :
    min (lassoTermOne n d σ B α y) (lassoTermTwo n d σ B α η y) ≤
      oracleLassoSqErr (lassoLowerDesign n d B α) (lassoLowerParam η) y := by
  have _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  rw [oracleLassoSqErr_def]; refine le_ciInf fun lam ↦ ?_
  rw [norm_lassoEstimate_lassoLowerDesign_sub_sq hn hdn hB hα lam.2.le (lassoLowerParam η) y]
  rcases le_or_gt lam.1 (lassoLowerThresh n σ B α) with hle | hgt
  · refine (min_le_left _ _).trans ?_
    rw [lassoTermOne_def]
    refine (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ ⟨lam.1, lam.2, hle⟩).trans ?_
    let emb1 : Fin (d / 2) ↪ Fin d :=
      ⟨fun j ↦ ⟨j.1, j.2.trans_le (Nat.div_le_self d 2)⟩,
       fun _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)⟩
    have hfil : Finset.univ.filter (fun i : Fin d ↦ i.1 < d / 2) = Finset.univ.map emb1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb1]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hfil, Finset.sum_map]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.trans_eq' ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : (emb1 j).1 < d / 2 := j.2
    rw [lassoLowerParam_apply_of_lt η hj_lt, sub_zero]; rfl
  · refine (min_le_right _ _).trans ?_
    rw [lassoTermTwo_def]
    refine (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩ ⟨lam.1, hgt.le⟩).trans ?_
    have hsub : Finset.univ.map (secondHalfEmb' d) ⊆
        Finset.univ.filter (fun i : Fin d ↦ d / 2 ≤ i.1) := by
      intro i hi; rcases Finset.mem_map.mp hi with ⟨j, _, rfl⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change d / 2 ≤ d / 2 + j.1; omega
    have hsum2 :
        (∑ j : Fin (d / 2),
            (Real.softThreshold (lam.1 * B)
              (olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + j.1, by omega⟩) - η j) ^ 2) =
          ∑ i ∈ Finset.univ.map (secondHalfEmb' d),
            (Real.softThreshold (lam.1 * B)
              (olsEstimate (lassoLowerDesign n d B α) y i) - lassoLowerParam η i) ^ 2 := by
      rw [Finset.sum_map]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = (Real.softThreshold _ (olsEstimate _ y ⟨d / 2 + j.1, _⟩) -
        lassoLowerParam η ⟨d / 2 + j.1, _⟩) ^ 2
      rw [lassoLowerParam_apply_add]
    rw [hsum2]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Pointwise lower bound on $T_1$: for $1 \le n$, $0 < \sigma$, $0 < B$, and $1 \le \alpha$,
$\frac{1}{4} \frac{\sigma^2 B}{n \alpha} Z \le T_1$. -/
theorem lassoAuxZ_mul_le_lassoTermOne {n : ℕ} (hn : 1 ≤ n) (d : ℕ) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (y : EuclideanSpace ℝ (Fin n)) :
    (1 / 4 : ℝ) * (σ ^ 2 * B / ((n : ℝ) * α)) * (lassoAuxZ n d σ B α y : ℝ) ≤
      lassoTermOne n d σ B α y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have hα_pos : 0 < α := by linarith
  have hthresh_pos : 0 < lassoLowerThresh n σ B α := by
    rw [lassoLowerThresh_def]; exact Real.sqrt_pos.mpr (by positivity)
  have _ : Nonempty (Set.Ioc 0 (lassoLowerThresh n σ B α)) :=
    ⟨⟨lassoLowerThresh n σ B α, hthresh_pos, le_rfl⟩⟩
  set s : ℝ := Real.sqrt (σ ^ 2 * B / ((n : ℝ) * α))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hthresh_eq : lassoLowerThresh n σ B α * B / α = s := by
    rw [lassoLowerThresh_def]; refine (sq_eq_sq₀ (by positivity) hs_pos.le).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hn_pos.ne', hB.ne', hα_pos.ne']
  rw [lassoTermOne_def]; refine le_ciInf fun lam ↦ ?_
  rw [lassoAuxZ_def, Nat.cast_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  set z_i : ℝ := olsEstimate (lassoLowerDesign n d B α) y ⟨i.1, by omega⟩
  have hlam_nn : 0 ≤ lam.1 * B / α := by have := lam.2.1; positivity
  have hlam_le : lam.1 * B / α ≤ s :=
    hthresh_eq ▸ div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lam.2.2 hB.le) hα_pos.le
  by_cases hz : 3 / 2 ≤ |z_i| / s
  · rw [Set.indicator_of_mem hz, Pi.one_apply, Nat.cast_one, mul_one]
    have hz_ge : (3 / 2 : ℝ) * s ≤ |z_i| := (le_div_iff₀ hs_pos).mp hz
    have habs_ge : (1 / 2 : ℝ) * s ≤ |Real.softThreshold (lam.1 * B / α) z_i| := by
      rw [Real.abs_softThreshold hlam_nn]; exact le_trans (by linarith) (le_max_left _ 0)
    have hsq := pow_le_pow_left₀ (by positivity) habs_ge 2
    rwa [sq_abs, mul_pow, Real.sq_sqrt (by positivity), show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      at hsq
  · rw [Set.indicator_of_notMem hz, Nat.cast_zero, mul_zero]; exact sq_nonneg _

/-- Pointwise lower bound on $T_2(\eta)$: if $0 < B$, $0 \le \alpha$, and
$0 \le \eta_i \le 2 \sqrt{\sigma^2 B \alpha / n}$ for every $i \in \{0, \dots,
\lfloor d / 2 \rfloor - 1\}$, then $\frac{1}{4} \sum_i \eta_i^2 W_i \le T_2(\eta)$. -/
theorem sum_lassoAuxW_le_lassoTermTwo (n d : ℕ) (σ : ℝ) {B α : ℝ} (hB : 0 < B) (hα : 0 ≤ α)
    {η : EuclideanSpace ℝ (Fin (d / 2))}
    (hη : ∀ i : Fin (d / 2), 0 ≤ η i ∧ η i ≤ 2 * Real.sqrt (σ ^ 2 * B * α / n))
    (y : EuclideanSpace ℝ (Fin n)) :
    (1 / 4 : ℝ) * (∑ i : Fin (d / 2), η i ^ 2 * (lassoAuxW n d B α η y i : ℝ)) ≤
      lassoTermTwo n d σ B α η y := by
  have _ : Nonempty (Set.Ici (lassoLowerThresh n σ B α)) :=
    ⟨⟨lassoLowerThresh n σ B α, le_rfl⟩⟩
  have hthresh_mul : lassoLowerThresh n σ B α * B = Real.sqrt (σ ^ 2 * B * α / n) := by
    rw [lassoLowerThresh_def]
    refine (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hB.le) (Real.sqrt_nonneg _)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hB.ne']
  rw [lassoTermTwo_def]; refine le_ciInf fun lam ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  set z_i : ℝ := olsEstimate (lassoLowerDesign n d B α) y ⟨d / 2 + i.1, by omega⟩
  have hlamB_ge : Real.sqrt (σ ^ 2 * B * α / n) ≤ lam.1 * B :=
    hthresh_mul ▸ mul_le_mul_of_nonneg_right lam.2 hB.le
  have hlamB_nn : 0 ≤ lam.1 * B := (Real.sqrt_nonneg _).trans hlamB_ge
  obtain ⟨hη0, hη_hi⟩ := hη i
  by_cases hz : z_i ≤ η i
  · rw [lassoAuxW_def, Set.indicator_of_mem hz, Pi.one_apply, Nat.cast_one, mul_one]
    have hst_le : Real.softThreshold (lam.1 * B) z_i ≤ (1 / 2) * η i :=
      (Real.monotone_softThreshold (lam.1 * B) (by linarith : z_i ≤ (1 / 2) * η i + lam.1 * B))
        |>.trans_eq (by rw [Real.softThreshold_of_ge hlamB_nn (by linarith)]; ring)
    have hsq := pow_le_pow_left₀ (by positivity)
      (by linarith : (1 / 2) * η i ≤ η i - Real.softThreshold (lam.1 * B) z_i) 2
    linarith [show (η i - Real.softThreshold (lam.1 * B) z_i) ^ 2 =
        (Real.softThreshold (lam.1 * B) z_i - η i) ^ 2 by ring,
      show ((1 / 2) * η i) ^ 2 = (1 / 4) * η i ^ 2 by ring]
  · rw [lassoAuxW_def, Set.indicator_of_notMem hz, Nat.cast_zero, mul_zero, mul_zero]
    exact sq_nonneg _

end PointwiseLowerBounds

/-! ### 3. Instance-Optimal and Data-Dependent Penalized Lasso Suboptimality -/

section SuboptimalityTheorems

private lemma joint_event_integral_lasso_ge {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n) {σ B α : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α) (η : EuclideanSpace ℝ (Fin (d / 2)))
    {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ d / 2) {M : ℝ} (hM : 0 ≤ M)
    (hM_T1 : M ≤ σ ^ 2 * B * d / ((n : ℝ) * α))
    (hT2_ge : ∀ y : EuclideanSpace ℝ (Fin n),
      (ℓ : ℝ) / 2 ≤ ∑ i : Fin (d / 2) with i.1 < ℓ, (lassoAuxW n d B α η y i : ℝ) →
        lassoTailProb / 16 * M ≤ lassoTermTwo n d σ B α η y) :
    (9 / 20000 : ℝ) * M ≤
      ∫ y, oracleLassoSqErr (lassoLowerDesign n d B α) (lassoLowerParam η) y
        ∂linearRegMeasure (lassoLowerDesign n d B α) (lassoLowerParam η) σ := by
  have hn : 1 ≤ n := by omega
  set X := lassoLowerDesign n d B α; set θstar := lassoLowerParam η
  set P := linearRegMeasure X θstar σ
  have hPos : (Xᵀ * X).PosDef := posDef_gram_lassoLowerDesign hn hdn hB hα
  have hq_nn : 0 ≤ lassoTailProb := (by norm_num : (0 : ℝ) ≤ 3 / 25).trans lassoTailProb_mem_Icc.1
  have hk_ge : (d : ℝ) / 4 ≤ ((d / 2 : ℕ) : ℝ) := by
    have hcast : (d : ℝ) ≤ 4 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 4 * (d / 2))
    linarith
  have hT1_ge : lassoTailProb / 16 * M ≤
      (1 / 4 : ℝ) * (σ ^ 2 * B / ((n : ℝ) * α)) * (((d / 2 : ℕ) : ℝ) * lassoTailProb) := by
    calc
      lassoTailProb / 16 * M ≤ lassoTailProb / 16 * (σ ^ 2 * B * d / ((n : ℝ) * α)) :=
        mul_le_mul_of_nonneg_left hM_T1 (by positivity)
      _ = (1 / 4 : ℝ) * (σ ^ 2 * B / ((n : ℝ) * α)) * ((d : ℝ) / 4 * lassoTailProb) := by ring
      _ ≤ (1 / 4 : ℝ) * (σ ^ 2 * B / ((n : ℝ) * α)) * (((d / 2 : ℕ) : ℝ) * lassoTailProb) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_ge hq_nn) (by positivity)
  let S : Finset (Fin (d / 2)) := Finset.univ.filter (fun i : Fin (d / 2) ↦ i.1 < ℓ)
  let AZ : Set ℕ := {m : ℕ | ((d / 2 : ℕ) : ℝ) * lassoTailProb ≤ (m : ℝ)}
  let AW : Set ℕ := {m : ℕ | (ℓ : ℝ) / 2 ≤ (m : ℝ)}
  let E : Set (EuclideanSpace ℝ (Fin n)) :=
    (lassoAuxZ n d σ B α ⁻¹' AZ) ∩ ((fun y ↦ ∑ i ∈ S, lassoAuxW n d B α η y i) ⁻¹' AW)
  have hZ_meas : Measurable (lassoAuxZ n d σ B α) := by
    rw [show lassoAuxZ n d σ B α = _ from funext (lassoAuxZ_def n d σ B α)]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator
        (measurableSet_Ici.preimage (continuous_abs.div_const _).measurable)).comp
        ((continuous_apply _).measurable.comp
          ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_olsEstimate X)))
  have hW_meas : Measurable (fun y ↦ ∑ i ∈ S, lassoAuxW n d B α η y i) := by
    simp_rw [lassoAuxW_def]
    exact Finset.measurable_sum S fun i _ ↦
      (measurable_const.indicator measurableSet_Iic).comp
        ((continuous_apply _).measurable.comp
          ((PiLp.continuous_ofLp 2 _).measurable.comp (measurable_olsEstimate X)))
  have hE_meas : MeasurableSet E :=
    (MeasurableSet.of_discrete.preimage hZ_meas).inter (MeasurableSet.of_discrete.preimage hW_meas)
  have hAW_eq : (fun y ↦ ∑ i ∈ S, lassoAuxW n d B α η y i) ⁻¹' AW =
      {y | (ℓ : ℝ) / 2 ≤ ∑ i ∈ S, (lassoAuxW n d B α η y i : ℝ)} := by
    ext y; simp [AW, Nat.cast_sum]
  have hP_E : P.real E = lassoConstC2 n d σ B α η *
      P.real {y | (ℓ : ℝ) / 2 ≤ ∑ i ∈ S, (lassoAuxW n d B α η y i : ℝ)} := by
    rw [lassoConstC2_def]
    dsimp only [E]
    rw [measureReal_def,
      (indepFun_lassoAuxZ_sum_lassoAuxW hn hdn hB hα σ η S).measure_inter_preimage_eq_mul
        AZ AW .of_discrete .of_discrete,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, hAW_eq]; rfl
  let ℓ_sub : Finset.Icc 1 (d / 2) := ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ1, hℓk⟩⟩
  have hW_ge_c1 : lassoConstC1 n d σ B α η ≤
      P.real {y | (ℓ : ℝ) / 2 ≤ ∑ i ∈ S, (lassoAuxW n d B α η y i : ℝ)} := by
    dsimp only [P, X, θstar]; rw [lassoConstC1_def]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ measureReal_nonneg⟩ ℓ_sub
  have hP_E_ge : lassoConstC1 n d σ B α η * lassoConstC2 n d σ B α η ≤ P.real E := by
    rw [hP_E, mul_comm]
    refine mul_le_mul_of_nonneg_left hW_ge_c1 ?_
    rw [lassoConstC2_def]; exact measureReal_nonneg
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n),
      E.indicator (fun _ ↦ lassoTailProb / 16 * M) y ≤ oracleLassoSqErr X θstar y := fun y ↦ by
    by_cases hy : y ∈ E
    · rw [Set.indicator_of_mem hy]; obtain ⟨hyZ, hyW⟩ := hy
      simp only [Set.mem_preimage, AZ, AW, Set.mem_ofPred_eq] at hyZ hyW; rw [Nat.cast_sum] at hyW
      refine (le_min ?_ (hT2_ge y hyW)).trans
        (min_lassoTermOne_lassoTermTwo_le_oracleLassoSqErr hn hdn hB hα σ η y)
      exact (hT1_ge.trans (mul_le_mul_of_nonneg_left hyZ (by positivity))).trans
        (lassoAuxZ_mul_le_lassoTermOne hn d hσ hB hα y)
    · rw [Set.indicator_of_notMem hy]; exact oracleLassoSqErr_nonneg X θstar y
  have hint_le := integral_mono ((integrable_const _).indicator hE_meas)
    (integrable_oracleLassoSqErr hn hPos θstar σ) hpt
  rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul] at hint_le
  calc
    (9 / 20000 : ℝ) * M
        ≤ (lassoConstC1 n d σ B α η * lassoConstC2 n d σ B α η * lassoTailProb / 16) * M :=
          mul_le_mul_of_nonneg_right (lasso_lower_constant_ge hd hdn hσ hB hα η) hM
    _ = (lassoConstC1 n d σ B α η * lassoConstC2 n d σ B α η) * (lassoTailProb / 16 * M) := by
          ring
    _ ≤ P.real E * (lassoTailProb / 16 * M) :=
          mul_le_mul_of_nonneg_right hP_E_ge (by positivity)
    _ ≤ ∫ y, oracleLassoSqErr X θstar y ∂P := hint_le

private noncomputable def prefixSignal (k ℓ : ℕ) (a : ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i : Fin k ↦ if i.1 < ℓ then a else 0

private lemma prefixSignal_lassoTermTwo_ge {n d ℓ : ℕ} (σ : ℝ) {B α a : ℝ} (hB : 0 < B)
    (hα : 0 ≤ α) (ha0 : 0 ≤ a) (ha_le : a ≤ 2 * Real.sqrt (σ ^ 2 * B * α / n))
    (y : EuclideanSpace ℝ (Fin n))
    (hyW : (ℓ : ℝ) / 2 ≤
      ∑ i : Fin (d / 2) with i.1 < ℓ, (lassoAuxW n d B α (prefixSignal (d / 2) ℓ a) y i : ℝ)) :
    (1 / 8 : ℝ) * a ^ 2 * (ℓ : ℝ) ≤ lassoTermTwo n d σ B α (prefixSignal (d / 2) ℓ a) y := by
  let η := prefixSignal (d / 2) ℓ a
  have hη_cond : ∀ i : Fin (d / 2), 0 ≤ η i ∧ η i ≤ 2 * Real.sqrt (σ ^ 2 * B * α / n) :=
    fun i ↦ by dsimp [η, prefixSignal]; split_ifs; exacts [⟨ha0, ha_le⟩, ⟨le_rfl, by positivity⟩]
  have hsub : (∑ i : Fin (d / 2) with i.1 < ℓ, a ^ 2 * (lassoAuxW n d B α η y i : ℝ)) ≤
      ∑ i : Fin (d / 2), η i ^ 2 * (lassoAuxW n d B α η y i : ℝ) := by
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity)
    simp [η, prefixSignal, (Finset.mem_filter.mp hi).2]
  rw [← Finset.mul_sum] at hsub
  refine (le_trans ?_ (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 1 / 4))).trans
    (sum_lassoAuxW_le_lassoTermTwo n d σ hB hα hη_cond y)
  nlinarith [sq_nonneg a]

/-- Weak-sparsity ($p \in (0, 1]$) suboptimality of the instance-optimal penalized Lasso on
`lassoLowerDesign n d B α`: for $2 \le d \le n$, $0 < \sigma$, $0 < B$, $1 \le \alpha$,
$p \in (0, 1]$, and $0 < R$, there exists $\theta^\star \in B_p(R)$ whose expected oracle Lasso
squared error is at least
$\frac{9}{20000} \min\bigl(\frac{\sigma^2 B d}{n \alpha},
  \min\bigl(R^2 (\frac{\sigma^2 B}{R^2 n} \alpha)^{1 - p / 2}, R^2\bigr)\bigr)$. -/
theorem exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse {n d : ℕ} (hd : 2 ≤ d)
    (hdn : d ≤ n) {σ B α p R : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α)
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) :
    ∃ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      (9 / 20000 : ℝ) * min (σ ^ 2 * B * d / (n * α))
        (min (R ^ 2 * (σ ^ 2 * B / (R ^ 2 * n) * α) ^ (1 - p / 2)) (R ^ 2)) ≤
        ∫ y, oracleLassoSqErr (lassoLowerDesign n d B α) θstar y
          ∂linearRegMeasure (lassoLowerDesign n d B α) θstar σ := by
  obtain ⟨hp0, hp1⟩ := hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 1 ≤ n)
  have hα_pos : 0 < α := by linarith
  have hk_ge_quarter : (d : ℝ) / 4 ≤ ((d / 2 : ℕ) : ℝ) := by
    have hcast : (d : ℝ) ≤ 4 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ 4 * (d / 2))
    linarith
  set τ2 : ℝ := σ ^ 2 * B / (R ^ 2 * n)
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; positivity
  set M : ℝ := min (σ ^ 2 * B * d / (n * α)) (min (R ^ 2 * (τ2 * α) ^ (1 - p / 2)) (R ^ 2))
  have hM_nn : 0 ≤ M := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hq_le_one : lassoTailProb ≤ 1 := lassoTailProb_mem_Icc.2.trans (by norm_num)
  rcases le_or_gt (4 * τ2 * α) 1 with hsmall | hlarge
  · set δ : ℝ := 2 * Real.sqrt (τ2 * α)
    have hδ_pos : 0 < δ :=
      by dsimp [δ]; exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (by positivity))
    have hδ_sq : δ ^ 2 = 4 * τ2 * α := by
      dsimp [δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hδ_negp_ge_one : 1 ≤ δ ^ (-p) := by
      rw [Real.rpow_neg hδ_pos.le, one_le_inv₀ (Real.rpow_pos_of_pos hδ_pos p)]
      exact Real.rpow_le_one hδ_pos.le (by nlinarith [hδ_sq, hδ_pos]) hp0.le
    set m : ℕ := ⌊δ ^ (-p)⌋₊
    have hm1 : 1 ≤ m := (Nat.one_le_floor_iff _).mpr hδ_negp_ge_one
    set ℓ : ℕ := min (d / 2) m
    have hℓ1 : 1 ≤ ℓ := le_min (by omega) hm1; have hℓk : ℓ ≤ d / 2 := min_le_left _ _
    have hℓm : (ℓ : ℝ) ≤ δ ^ (-p) :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    let η := prefixSignal (d / 2) ℓ (R * δ)
    have hη_ball : lassoLowerParam η ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R := by
      rw [EuclideanSpace.mem_lpQuasiBall, lpQuasiNorm_lassoLowerParam hp0.le,
        ← EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.mem_lpQuasiBall_iff_sum_rpow_le hp0 hR.le,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (d / 2) ↦ i.1 < ℓ)]
      have h2 : ∑ i : Fin (d / 2) with ¬ i.1 < ℓ, |η i| ^ p = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [η, prefixSignal, (Finset.mem_filter.mp hi).2, Real.zero_rpow hp0.ne']
      have h1 : ∑ i : Fin (d / 2) with i.1 < ℓ, |η i| ^ p = (ℓ : ℝ) * (R * δ) ^ p := by
        have hc : ∑ i : Fin (d / 2) with i.1 < ℓ, |η i| ^ p =
            ∑ _i : Fin (d / 2) with _i.1 < ℓ, (R * δ) ^ p :=
          Finset.sum_congr rfl fun i hi ↦ by
            simp [η, prefixSignal, (Finset.mem_filter.mp hi).2, abs_of_pos (mul_pos hR hδ_pos)]
        rw [hc, Finset.sum_const, card_filter_lt_eq hℓk, nsmul_eq_mul]
      rw [h1, h2, add_zero, Real.mul_rpow hR.le hδ_pos.le]
      calc
        (ℓ : ℝ) * (R ^ p * δ ^ p) ≤ δ ^ (-p) * (R ^ p * δ ^ p) :=
          mul_le_mul_of_nonneg_right hℓm (by positivity)
        _ = R ^ p * (δ ^ (-p) * δ ^ p) := by ring
        _ = R ^ p := by rw [← Real.rpow_add hδ_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hRδ_eq : R * δ = 2 * Real.sqrt (σ ^ 2 * B * α / n) := by
      refine (sq_eq_sq₀ (mul_pos hR hδ_pos).le (by positivity)).mp ?_
      rw [mul_pow, hδ_sq, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp [τ2]; field_simp [hR.ne', hn_pos.ne']; norm_num
    refine ⟨lassoLowerParam η, hη_ball,
      joint_event_integral_lasso_ge hd hdn hσ hB hα η hℓ1 hℓk hM_nn (min_le_left _ _)
        fun y hyW ↦ (le_trans ?_ (prefixSignal_lassoTermTwo_ge σ hB hα_pos.le
          (mul_pos hR hδ_pos).le hRδ_eq.le y hyW))⟩
    rcases le_or_gt m (d / 2) with hmk | hkm
    · have hℓ_ge : (1 / 2 : ℝ) * δ ^ (-p) ≤ (ℓ : ℝ) := by
        rw [show ℓ = m from min_eq_right hmk]
        linarith [Nat.lt_floor_add_one (δ ^ (-p)), (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
      have hδ_pow : (τ2 * α) ^ (1 - p / 2) ≤ δ ^ (2 - p) := by
        rw [show (τ2 * α) ^ (1 - p / 2) = (Real.sqrt (τ2 * α)) ^ (2 - p) by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring]
        exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
          (by dsimp [δ]; linarith [Real.sqrt_pos.mpr (mul_pos hτ2_pos hα_pos)]) (by linarith)
      have hM2 : M ≤ R ^ 2 * (τ2 * α) ^ (1 - p / 2) := (min_le_right _ _).trans (min_le_left _ _)
      have hcomb : δ ^ 2 * δ ^ (-p) = δ ^ (2 - p) := by
        rw [← Real.rpow_two δ, ← Real.rpow_add hδ_pos, sub_eq_add_neg]
      have hmid : (1 / 16 : ℝ) * (R ^ 2 * δ ^ (2 - p)) =
          (1 / 8 : ℝ) * (R * δ) ^ 2 * ((1 / 2 : ℝ) * δ ^ (-p)) := by
        rw [mul_pow, show (1 / 8 : ℝ) * (R ^ 2 * δ ^ 2) * ((1 / 2 : ℝ) * δ ^ (-p)) =
          (1 / 16 : ℝ) * (R ^ 2 * (δ ^ 2 * δ ^ (-p))) by ring, hcomb]
      calc
        lassoTailProb / 16 * M ≤ (1 / 16 : ℝ) * (R ^ 2 * (τ2 * α) ^ (1 - p / 2)) := by
          nlinarith [hq_le_one, hM_nn]
        _ ≤ (1 / 16 : ℝ) * (R ^ 2 * δ ^ (2 - p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_pow (sq_nonneg R)) (by norm_num)
        _ = (1 / 8 : ℝ) * (R * δ) ^ 2 * ((1 / 2 : ℝ) * δ ^ (-p)) := hmid
        _ ≤ (1 / 8 : ℝ) * (R * δ) ^ 2 * (ℓ : ℝ) := by gcongr
    · have hℓ_eq : ℓ = d / 2 := min_eq_left hkm.le
      have hRδ2 : (R * δ) ^ 2 = 4 * (σ ^ 2 * B * α / n) := by
        rw [hRδ_eq, mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hα_inv : 1 / α ≤ α := by rw [div_le_iff₀ hα_pos]; nlinarith
      have hM1 : M ≤ σ ^ 2 * B * d / ((n : ℝ) * α) := min_le_left _ _
      calc
        lassoTailProb / 16 * M ≤ (1 / 8 : ℝ) * (σ ^ 2 * B * d / ((n : ℝ) * α)) := by
          nlinarith [hq_le_one, hM_nn]
        _ = (1 / 8 : ℝ) * (σ ^ 2 * B * d / n) * (1 / α) := by ring
        _ ≤ (1 / 8 : ℝ) * (σ ^ 2 * B * d / n) * α :=
          mul_le_mul_of_nonneg_left hα_inv (by positivity)
        _ = (1 / 2 : ℝ) * (σ ^ 2 * B * α / n) * ((d : ℝ) / 4) := by ring
        _ ≤ (1 / 2 : ℝ) * (σ ^ 2 * B * α / n) * (ℓ : ℝ) := by
          rw [hℓ_eq]; exact mul_le_mul_of_nonneg_left hk_ge_quarter (by positivity)
        _ = (1 / 8 : ℝ) * (R * δ) ^ 2 * (ℓ : ℝ) := by rw [hRδ2]; ring
  · have hk1 : 1 ≤ d / 2 := by omega
    let η' := prefixSignal (d / 2) 1 R
    have hη'_ball : lassoLowerParam η' ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R := by
      rw [EuclideanSpace.mem_lpQuasiBall, lpQuasiNorm_lassoLowerParam hp0.le,
        ← EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.mem_lpQuasiBall_iff_sum_rpow_le hp0 hR.le]
      rw [Finset.sum_eq_single ⟨0, hk1⟩]
      · simp [η', prefixSignal, abs_of_pos hR]
      · intro i _ hi
        have hi0 : i.1 ≠ 0 := fun hv ↦ hi (Fin.ext hv)
        have hnot : ¬ i.1 < 1 := by omega
        change |if i.1 < 1 then R else 0| ^ p = 0
        have hzero : (if i.1 < 1 then R else 0) = 0 :=
          ite_eq_right_iff.mpr fun hc ↦ False.elim (hnot hc)
        rw [hzero, abs_zero, Real.zero_rpow hp0.ne']
      · exact fun h ↦ False.elim (h (Finset.mem_univ _))
    have hR_le : R ≤ 2 * Real.sqrt (σ ^ 2 * B * α / n) := by
      refine ((sq_lt_sq₀ hR.le (by positivity)).mp ?_).le
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : R ^ 2 * (4 * τ2 * α) = 4 * (σ ^ 2 * B * α / n) := by
        dsimp [τ2]; field_simp [hR.ne', hn_pos.ne']
      nlinarith [sq_pos_of_pos hR]
    have hM3 : M ≤ R ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨lassoLowerParam η', hη'_ball,
      joint_event_integral_lasso_ge hd hdn hσ hB hα η' le_rfl hk1 hM_nn (min_le_left _ _)
        fun y hyW ↦ ?_⟩
    exact (by nlinarith [hq_le_one, hM_nn] : lassoTailProb / 16 * M ≤ (1 / 8 : ℝ) * R ^ 2 * (1 : ℕ))
      |>.trans (prefixSignal_lassoTermTwo_ge σ hB hα_pos.le hR.le hR_le y hyW)

/-- Hard-sparsity ($p = 0$) suboptimality of the instance-optimal penalized Lasso on
`lassoLowerDesign n d B α`: for $2 \le d \le n$, $s \in \{1, \dots, d\}$, $0 < \sigma$, $0 < B$,
and $1 \le \alpha$, there exists an $s$-sparse vector $\theta^\star \in B_0(s)$ whose expected
oracle Lasso squared error is at least
$\frac{9}{20000} \min\bigl(\frac{\sigma^2 B d}{n \alpha}, \frac{\sigma^2 B s}{n} \alpha\bigr)$. -/
theorem exists_mem_lpQuasiBall_zero_lasso_suboptimal_hard_sparse {n d s : ℕ} (hd : 2 ≤ d)
    (hdn : d ≤ n) (hs : s ∈ Finset.Icc 1 d) {σ B α : ℝ} (hσ : 0 < σ) (hB : 0 < B)
    (hα : 1 ≤ α) :
    ∃ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s,
      (9 / 20000 : ℝ) * min (σ ^ 2 * B * d / (n * α)) (σ ^ 2 * B * s / n * α) ≤
        ∫ y, oracleLassoSqErr (lassoLowerDesign n d B α) θstar y
          ∂linearRegMeasure (lassoLowerDesign n d B α) θstar σ := by
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs; have hα_pos : 0 < α := by linarith
  set s' : ℕ := min s (d / 2)
  have hs'1 : 1 ≤ s' := le_min hs1 (by omega); have hs'k : s' ≤ d / 2 := min_le_right _ _
  have hs'_ge_quarter : (s : ℝ) / 4 ≤ (s' : ℝ) := by
    have hcast : (s : ℝ) ≤ 4 * (s' : ℝ) := by exact_mod_cast (by omega : s ≤ 4 * min s (d / 2))
    linarith
  set M : ℝ := min (σ ^ 2 * B * d / (n * α)) (σ ^ 2 * B * s / n * α)
  have hM_nn : 0 ≤ M := le_min (by positivity) (by positivity)
  have hq_le_one : lassoTailProb ≤ 1 := lassoTailProb_mem_Icc.2.trans (by norm_num)
  set a : ℝ := 2 * Real.sqrt (σ ^ 2 * B * α / n)
  let η := prefixSignal (d / 2) s' a
  have hη_ball : lassoLowerParam η ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s := by
    classical
    rw [EuclideanSpace.mem_lpQuasiBall, lpQuasiNorm_lassoLowerParam le_rfl,
      EuclideanSpace.lpQuasiNorm_zero_eq_card_filter]
    have hsub : Finset.univ.filter (fun i : Fin (d / 2) ↦ η i ≠ 0) ⊆
        Finset.univ.filter (fun i : Fin (d / 2) ↦ i.1 < s') := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by by_contra hnot; exact hi.2 (by simp [η, prefixSignal, hnot])⟩
    exact_mod_cast ((Finset.card_le_card hsub).trans_eq (card_filter_lt_eq hs'k)).trans
      (min_le_left s (d / 2))
  refine ⟨lassoLowerParam η, hη_ball,
    joint_event_integral_lasso_ge hd hdn hσ hB hα η hs'1 hs'k hM_nn (min_le_left _ _)
      fun y hyW ↦ ?_⟩
  have ha2 : a ^ 2 = 4 * (σ ^ 2 * B * α / n) := by
    dsimp [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hM2 : M ≤ σ ^ 2 * B * s / n * α := min_le_right _ _
  calc
    lassoTailProb / 16 * M ≤ (1 / 8 : ℝ) * (σ ^ 2 * B * s / n * α) := by
      nlinarith [hq_le_one, hM_nn]
    _ = (1 / 2 : ℝ) * (σ ^ 2 * B * α / n) * ((s : ℝ) / 4) := by ring
    _ ≤ (1 / 2 : ℝ) * (σ ^ 2 * B * α / n) * (s' : ℝ) :=
      mul_le_mul_of_nonneg_left hs'_ge_quarter (by positivity)
    _ = (1 / 8 : ℝ) * a ^ 2 * (s' : ℝ) := by rw [ha2]; ring
    _ ≤ lassoTermTwo n d σ B α η y :=
      prefixSignal_lassoTermTwo_ge σ hB hα_pos.le (by positivity) le_rfl y hyW

/-- For $1 \le n$, $X^{\mathsf{T}} X \succ 0$, and any measurable nonnegative data-dependent
regularization rule `lamHat`, the squared Euclidean error
`y ↦ ‖lassoEstimate (lamHat y) X y - θstar‖ ^ 2` is integrable under `linearRegMeasure X θstar σ`.
-/
theorem integrable_lassoEstimate_dataDependent_sub_sq {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef)
    {lamHat : EuclideanSpace ℝ (Fin n) → ℝ} (hmeas : Measurable lamHat)
    (hnn : ∀ y, 0 ≤ lamHat y) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    Integrable (fun y ↦ ‖lassoEstimate (lamHat y) X y - θstar‖ ^ 2)
      (linearRegMeasure X θstar σ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let S : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Set.Ici (0 : ℝ) ×ˢ Set.univ
  let g : EuclideanSpace ℝ (Fin n) → S := fun y ↦ ⟨(lamHat y, y), ⟨hnn y, trivial⟩⟩
  have hmeas_est : Measurable (fun y ↦ lassoEstimate (lamHat y) X y) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_lassoEstimate hn hX)).measurable.comp
      (Measurable.subtype_mk (hmeas.prodMk measurable_id) : Measurable g)
  let M : ℝ := 2 * (‖olsCLM X‖ + 1)
  have hdom : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
      2 * M ^ 2 * ‖y‖ ^ 2 + 2 * ‖θstar‖ ^ 2) (linearRegMeasure X θstar σ) :=
    ((IsGaussian.memLp_two_id (μ := linearRegMeasure X θstar σ)).integrable_norm_pow'.const_mul
      (2 * M ^ 2)).add (integrable_const _)
  refine hdom.mono' (((hmeas_est.sub measurable_const).norm.pow_const 2).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; set ϑHat := lassoEstimate (lamHat y) X y
  have hopt := lassoObj_lassoEstimate_le hn hX (hnn y) y 0
  rw [lassoObj_def, lassoObj_def] at hopt
  simp only [map_zero, zero_sub, norm_neg, PiLp.zero_apply, abs_zero, Finset.sum_const_zero,
    mul_zero, add_zero] at hopt
  have hpen_nn : 0 ≤ 2 * lamHat y * ∑ i : Fin d, |ϑHat i| :=
    mul_nonneg (mul_nonneg zero_le_two (hnn y)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hres : ‖X.toEuclideanLin ϑHat - y‖ ≤ ‖y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (le_of_mul_le_mul_left (by linarith) (one_div_pos.mpr hn_pos))
  have htri : ‖X.toEuclideanLin ϑHat‖ ≤ 2 * ‖y‖ := by
    have h1 := norm_add_le (X.toEuclideanLin ϑHat - y) y; rw [sub_add_cancel] at h1; linarith
  have hϑ_le : ‖ϑHat‖ ≤ M * ‖y‖ := calc
    ‖ϑHat‖ = ‖olsCLM X (X.toEuclideanLin ϑHat)‖ := by
      rw [olsCLM_apply, olsEstimate_toEuclideanLin hX]
    _ ≤ (‖olsCLM X‖ + 1) * ‖X.toEuclideanLin ϑHat‖ :=
      ((olsCLM X).le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ ≤ (‖olsCLM X‖ + 1) * (2 * ‖y‖) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = M * ‖y‖ := by dsimp [M]; ring
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le ϑHat θstar).trans (add_le_add_left hϑ_le _)) 2
  nlinarith [sq_nonneg (M * ‖y‖ - ‖θstar‖)]

/-- For $1 \le n$, $X^{\mathsf{T}} X \succ 0$, and any measurable positive data-dependent penalty
rule `lamHat`, the expected oracle Lasso squared error bounds the expected squared error of
`lassoEstimate (lamHat ·) X` from below. -/
theorem integral_oracleLassoSqErr_le_dataDependent {n d : ℕ} (hn : 1 ≤ n)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : (Xᵀ * X).PosDef)
    {lamHat : EuclideanSpace ℝ (Fin n) → ℝ} (hmeas : Measurable lamHat)
    (hpos : ∀ y, 0 < lamHat y) (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) ≤
      ∫ y, ‖lassoEstimate (lamHat y) X y - θstar‖ ^ 2 ∂linearRegMeasure X θstar σ :=
  integral_mono (integrable_oracleLassoSqErr hn hX θstar σ)
    (integrable_lassoEstimate_dataDependent_sub_sq hn hX hmeas (fun y ↦ (hpos y).le) θstar σ)
    fun y ↦ oracleLassoSqErr_le X θstar y (hpos y)

/-- Weak-sparsity ($p \in (0, 1]$) suboptimality for every measurable positive data-dependent
regularization rule `lamHat` on `lassoLowerDesign n d B α`. -/
theorem exists_mem_lpQuasiBall_dataDependent_lasso_suboptimal_weak_sparse {n d : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) {σ B α p R : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hα : 1 ≤ α)
    (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R) {lamHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : Measurable lamHat) (hpos : ∀ y, 0 < lamHat y) :
    ∃ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) p R,
      (9 / 20000 : ℝ) * min (σ ^ 2 * B * d / (n * α))
        (min (R ^ 2 * (σ ^ 2 * B / (R ^ 2 * n) * α) ^ (1 - p / 2)) (R ^ 2)) ≤
        ∫ y, ‖lassoEstimate (lamHat y) (lassoLowerDesign n d B α) y - θstar‖ ^ 2
          ∂linearRegMeasure (lassoLowerDesign n d B α) θstar σ := by
  obtain ⟨θstar, hθ, hbound⟩ :=
    exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse hd hdn hσ hB hα hp hR
  exact ⟨θstar, hθ, hbound.trans (integral_oracleLassoSqErr_le_dataDependent (by omega)
    (posDef_gram_lassoLowerDesign (by omega) hdn hB hα) hmeas hpos θstar σ)⟩

/-- Hard-sparsity ($p = 0$) suboptimality for every measurable positive data-dependent
regularization rule `lamHat` on `lassoLowerDesign n d B α`. -/
theorem exists_mem_lpQuasiBall_zero_dataDependent_lasso_suboptimal_hard_sparse {n d s : ℕ}
    (hd : 2 ≤ d) (hdn : d ≤ n) (hs : s ∈ Finset.Icc 1 d) {σ B α : ℝ} (hσ : 0 < σ)
    (hB : 0 < B) (hα : 1 ≤ α) {lamHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmeas : Measurable lamHat) (hpos : ∀ y, 0 < lamHat y) :
    ∃ θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s,
      (9 / 20000 : ℝ) * min (σ ^ 2 * B * d / (n * α)) (σ ^ 2 * B * s / n * α) ≤
        ∫ y, ‖lassoEstimate (lamHat y) (lassoLowerDesign n d B α) y - θstar‖ ^ 2
          ∂linearRegMeasure (lassoLowerDesign n d B α) θstar σ := by
  obtain ⟨θstar, hθ, hbound⟩ :=
    exists_mem_lpQuasiBall_zero_lasso_suboptimal_hard_sparse hd hdn hs hσ hB hα
  exact ⟨θstar, hθ, hbound.trans (integral_oracleLassoSqErr_le_dataDependent (by omega)
    (posDef_gram_lassoLowerDesign (by omega) hdn hB hα) hmeas hpos θstar σ)⟩

end SuboptimalityTheorems

/-! ### 4. Design-Class `BddAbove` Guards, Condition-Maximized Lower Bounds, and $d = n$ Separation
-/

section DesignClassSupremaAndExample

private lemma sSup_image_le_of_forall_le {α : Type*} {s : Set α} {f : α → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ s, f x ≤ M) : sSup (f '' s) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hM
  · refine csSup_le (hne.image f) ?_; rintro _ ⟨x, hx, rfl⟩; exact hf x hx

private lemma inv_smul_matrix_of_ne_zero {d : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin d) (Fin d) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · exact Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul, Matrix.nonsing_inv_mul _ hA])
  · have hcA : ¬ IsUnit (c • A).det := fun hdet ↦ hA <| by
      rw [show A = c⁻¹ • (c • A) by rw [smul_smul, inv_mul_cancel₀ hc, one_smul], Matrix.det_smul]
      exact (IsUnit.pow _ (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))).mul hdet
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

/-- Uniform OLS risk upper bound on `oracleLassoSqErr` across `designClass n d B`: for $1 \le n$,
$0 < B$, $X \in \mathcal{X}_{n, d}(B)$, $\theta^\star \in \mathbb{R}^d$, and
$\sigma \in \mathbb{R}$,
$\mathbb{E}[\inf_{\lambda > 0} \|\hat{\theta}_\lambda(X, y) - \theta^\star\|_2^2] \le
\sigma^2 B d / n$. -/
theorem integral_oracleLassoSqErr_le {n d : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B)
    (θstar : EuclideanSpace ℝ (Fin d)) (σ : ℝ) :
    (∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) ≤ σ ^ 2 * B * d / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPos : (Xᵀ * X).PosDef := posDef_gram_of_mem_designClass hn hB hX
  have hdiag := (mem_diagDesignClass_iff.mp (designClass_subset_diagDesignClass hn hB hX)).2
  refine (integral_mono (integrable_oracleLassoSqErr hn hPos θstar σ)
    (integrable_olsEstimate_sub_sq X θstar σ) (oracleLassoSqErr_le_ols hn hPos θstar)).trans ?_
  have hint_coord : ∀ i : Fin d,
      Integrable (fun y ↦ ((olsEstimate X y) i - θstar i) ^ 2) (linearRegMeasure X θstar σ) :=
    fun i ↦ (integrable_olsEstimate_sub_sq X θstar σ).mono'
      (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_olsEstimate X))
        |>.sub continuous_const |>.pow 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (f := fun j : Fin d ↦ ((olsEstimate X y) j - θstar j) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  rw [show (fun y ↦ ‖olsEstimate X y - θstar‖ ^ 2) =
      fun y ↦ ∑ i : Fin d, ((olsEstimate X y) i - θstar i) ^ 2 by
    ext y; exact EuclideanSpace.real_norm_sq_eq _,
    integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ σ ^ 2 * B / n) fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  have hmeas_i : Measurable (fun y ↦ (olsEstimate X y) i) :=
    ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp (continuous_olsEstimate X))).measurable
  have hmap := map_olsEstimate_apply_linearRegMeasure hPos θstar σ i
  set v : ℝ≥0 := ⟨σ ^ 2 * (Xᵀ * X)⁻¹ i i,
    mul_nonneg (sq_nonneg σ) (Matrix.posDef_inv_iff.mpr hPos).posSemidef.diag_nonneg⟩
  have hshift : (gaussianReal (θstar i) v).map (fun u : ℝ ↦ u - θstar i) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := θstar i) (v := v) (θstar i)
  have hmeas_sub : Measurable (fun u : ℝ ↦ u - θstar i) := measurable_id.sub measurable_const
  have hint_id : (∫ y, ((olsEstimate X y) i - θstar i) ^ 2 ∂linearRegMeasure X θstar σ) =
      (v : ℝ) := calc
    _ = ∫ u, (u - θstar i) ^ 2 ∂(linearRegMeasure X θstar σ).map (fun y ↦ olsEstimate X y i) :=
        (integral_map hmeas_i.aemeasurable (by fun_prop)).symm
    _ = ∫ u, (u - θstar i) ^ 2 ∂gaussianReal (θstar i) v := by rw [hmap]
    _ = ∫ z, z ^ 2 ∂(gaussianReal (θstar i) v).map (fun u : ℝ ↦ u - θstar i) :=
        (integral_map hmeas_sub.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    _ = (v : ℝ) := by rw [hshift, TauCeti.Probability.integral_sq_gaussianReal 0 v]; simp
  rw [hint_id]; have hd_i := hdiag i
  rw [inv_smul_matrix_of_ne_zero (one_div_ne_zero hn_pos.ne'), one_div, inv_inv,
    Matrix.smul_apply, smul_eq_mul] at hd_i
  exact (mul_le_mul_of_nonneg_left ((le_div_iff₀' hn_pos).mpr hd_i) (sq_nonneg σ)).trans_eq
    (by ring)

/-- For $1 \le n$, $0 < B$, $X \in \mathcal{X}_{n, d}(B)$, and any parameter subset
$\Theta \subseteq \mathbb{R}^d$, the image of $\Theta$ under expected `oracleLassoSqErr` is bounded
above in $\mathbb{R}$. -/
theorem bddAbove_integral_oracleLassoSqErr_image {n d : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B) (σ : ℝ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove ((fun θstar ↦ ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) '' Θ) :=
  ⟨σ ^ 2 * B * d / n, by
    rintro _ ⟨θstar, _, rfl⟩; exact integral_oracleLassoSqErr_le hn hB hX θstar σ⟩

/-- For $1 \le n$, $0 < B$, and any parameter subset $\Theta \subseteq \mathbb{R}^d$, the outer
design-class image of worst-case expected `oracleLassoSqErr` over $\mathcal{X}_{n, d}(B)$ is
bounded above in $\mathbb{R}$. -/
theorem bddAbove_sSup_oracleLassoSqErr_designClass {n d : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    (σ : ℝ) (Θ : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove ((fun X ↦ sSup ((fun θstar ↦
        ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) '' Θ)) ''
      designClass n d B) :=
  ⟨σ ^ 2 * B * d / n, by
    rintro _ ⟨X, hX, rfl⟩
    exact sSup_image_le_of_forall_le (by positivity) fun θstar _ ↦
      integral_oracleLassoSqErr_le hn hB hX θstar σ⟩

private lemma le_sSup_designClass_of_mem {n d : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B)
    {X : Matrix (Fin n) (Fin d) ℝ} (hX : X ∈ designClass n d B)
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θstar : EuclideanSpace ℝ (Fin d)} (hθ : θstar ∈ Θ)
    (σ : ℝ) :
    (∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) ≤
      sSup ((fun X' ↦ sSup ((fun θ ↦
          ∫ y, oracleLassoSqErr X' θ y ∂linearRegMeasure X' θ σ) '' Θ)) '' designClass n d B) :=
  (le_csSup (bddAbove_integral_oracleLassoSqErr_image hn hB hX σ Θ) ⟨θstar, hθ, rfl⟩).trans
    (le_csSup (bddAbove_sSup_oracleLassoSqErr_designClass hn hB σ Θ) ⟨X, hX, rfl⟩)

/-- Hard-sparsity ($p = 0$) worst-case expected oracle Lasso risk lower bound over
`designClass n d B`, obtained by optimizing the condition number at $\alpha = \sqrt{d / s}$:
for $2 \le d \le n$, $s \in \{1, \dots, d\}$, $0 < \sigma$, and $0 < B$, the supremum is at least
$\frac{9}{20000} \frac{\sigma^2 B}{n} \sqrt{s d}$. -/
theorem sSup_oracleLassoSqErr_hard_sparse_ge {n d s : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    (hs : s ∈ Finset.Icc 1 d) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    (9 / 20000 : ℝ) * (σ ^ 2 * B / n * Real.sqrt ((s : ℝ) * d)) ≤
      sSup ((fun X ↦ sSup ((fun θstar ↦
          ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) ''
        EuclideanSpace.lpQuasiBall (ι := Fin d) 0 s)) '' designClass n d B) := by
  obtain ⟨hs1, hsd⟩ := Finset.mem_Icc.mp hs
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs1
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set α : ℝ := Real.sqrt ((d : ℝ) / s)
  have hα : 1 ≤ α := Real.le_sqrt_of_sq_le
    (by rw [one_pow, le_div_iff₀ hs_pos]; linarith [show (s : ℝ) ≤ d from Nat.cast_le.mpr hsd])
  have hα_pos : 0 < α := by linarith
  obtain ⟨θstar, hθ, hbound⟩ :=
    exists_mem_lpQuasiBall_zero_lasso_suboptimal_hard_sparse hd hdn hs hσ hB hα
  have hdiv : (d : ℝ) / α = Real.sqrt ((s : ℝ) * d) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      dsimp [α]; rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hs_pos.ne', hd_pos.ne'])
  have hmul : (s : ℝ) * α = Real.sqrt ((s : ℝ) * d) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      dsimp [α]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hs_pos.ne'])
  rw [show σ ^ 2 * B * d / ((n : ℝ) * α) = σ ^ 2 * B / n * ((d : ℝ) / α) by ring, hdiv,
    show σ ^ 2 * B * s / n * α = σ ^ 2 * B / n * ((s : ℝ) * α) by ring, hmul, min_self] at hbound
  exact hbound.trans (le_sSup_designClass_of_mem (by omega) hB
    (lassoLowerDesign_mem_designClass hdn hB hα) hθ σ)

/-- Weak-sparsity ($p \in (0, 1]$) worst-case expected oracle Lasso risk lower bound over
`designClass n d B` in the moderate-SNR regime $d^{-2 / p} \le \frac{\sigma^2 B}{R^2 n}$,
obtained by optimizing the condition number at
$\alpha = (\frac{\sigma^2 B}{R^2 n} d^{2 / p})^{p / (4 - p)}$. -/
theorem sSup_oracleLassoSqErr_weak_sparse_ge {n d : ℕ} (hd : 2 ≤ d) (hdn : d ≤ n)
    {σ B p R : ℝ} (hσ : 0 < σ) (hB : 0 < B) (hp : p ∈ Set.Ioc 0 1) (hR : 0 < R)
    (hsnr : 1 / (d : ℝ) ^ (2 / p) ≤ σ ^ 2 * B / (R ^ 2 * n)) :
    (9 / 20000 : ℝ) * R ^ 2 *
        min ((σ ^ 2 * B * Real.sqrt d / (R ^ 2 * n)) ^ ((4 - 2 * p) / (4 - p))) 1 ≤
      sSup ((fun X ↦ sSup ((fun θstar ↦
          ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar σ) ''
        EuclideanSpace.lpQuasiBall (ι := Fin d) p R)) '' designClass n d B) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 1 ≤ n)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h4p_pos : 0 < 4 - p := by linarith
  set τ2 : ℝ := σ ^ 2 * B / (R ^ 2 * n)
  have hτ2_pos : 0 < τ2 := by dsimp [τ2]; positivity
  have hbase_ge_one : 1 ≤ τ2 * (d : ℝ) ^ (2 / p) := by
    have hd_rpow_pos : 0 < (d : ℝ) ^ (2 / p) := Real.rpow_pos_of_pos hd_pos _
    have hm := mul_le_mul_of_nonneg_right hsnr hd_rpow_pos.le
    rwa [one_div, inv_mul_cancel₀ hd_rpow_pos.ne'] at hm
  set α : ℝ := (τ2 * (d : ℝ) ^ (2 / p)) ^ (p / (4 - p))
  have hα : 1 ≤ α := Real.one_le_rpow hbase_ge_one (by positivity)
  have hα_pos : 0 < α := by linarith
  obtain ⟨θstar, hθ, hbound⟩ :=
    exists_mem_lpQuasiBall_lasso_suboptimal_weak_sparse hd hdn hσ hB hα ⟨hp0, hp1⟩ hR
  set target : ℝ := (σ ^ 2 * B * Real.sqrt d / (R ^ 2 * n)) ^ ((4 - 2 * p) / (4 - p))
  have htarget_eq : target = τ2 ^ ((4 - 2 * p) / (4 - p)) * (d : ℝ) ^ ((2 - p) / (4 - p)) := calc
    target = (τ2 * Real.sqrt d) ^ ((4 - 2 * p) / (4 - p)) := by dsimp [target, τ2]; ring_nf
    _ = τ2 ^ ((4 - 2 * p) / (4 - p)) * (Real.sqrt d) ^ ((4 - 2 * p) / (4 - p)) :=
        Real.mul_rpow hτ2_pos.le (Real.sqrt_nonneg d)
    _ = τ2 ^ ((4 - 2 * p) / (4 - p)) * (d : ℝ) ^ ((2 - p) / (4 - p)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_pos.le,
          show (1 / 2 : ℝ) * ((4 - 2 * p) / (4 - p)) = (2 - p) / (4 - p) by ring]
  have hα_split : α = τ2 ^ (p / (4 - p)) * (d : ℝ) ^ (2 / (4 - p)) := by
    dsimp only [α]
    rw [Real.mul_rpow hτ2_pos.le (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le,
      show 2 / p * (p / (4 - p)) = 2 / (4 - p) by field_simp [hp0.ne', h4p_pos.ne']]
  have ht1 : σ ^ 2 * B * d / ((n : ℝ) * α) = R ^ 2 * target := by
    rw [show σ ^ 2 * B * d / ((n : ℝ) * α) = R ^ 2 * (τ2 * (d : ℝ) / α) by
      dsimp [τ2]; field_simp [hR.ne', hn_pos.ne', hα_pos.ne'], htarget_eq, hα_split]
    congr 1
    rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hτ2_pos.le, ← Real.rpow_neg hd_pos.le,
      show τ2 * (d : ℝ) * (τ2 ^ (-(p / (4 - p))) * (d : ℝ) ^ (-(2 / (4 - p)))) =
        (τ2 ^ (1 : ℝ) * τ2 ^ (-(p / (4 - p)))) * ((d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (-(2 / (4 - p))))
        by simp [Real.rpow_one]; ring,
      ← Real.rpow_add hτ2_pos, ← Real.rpow_add hd_pos,
      show (1 : ℝ) + -(p / (4 - p)) = (4 - 2 * p) / (4 - p) by field_simp [h4p_pos.ne']; ring,
      show (1 : ℝ) + -(2 / (4 - p)) = (2 - p) / (4 - p) by field_simp [h4p_pos.ne']; ring]
  have ht2 : R ^ 2 * (τ2 * α) ^ (1 - p / 2) = R ^ 2 * target := by
    rw [htarget_eq, hα_split]; congr 1
    rw [show τ2 * (τ2 ^ (p / (4 - p)) * (d : ℝ) ^ (2 / (4 - p))) =
        (τ2 ^ (1 : ℝ) * τ2 ^ (p / (4 - p))) * (d : ℝ) ^ (2 / (4 - p)) by
        simp [Real.rpow_one]; ring, ← Real.rpow_add hτ2_pos,
      Real.mul_rpow (Real.rpow_nonneg hτ2_pos.le _) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hτ2_pos.le, ← Real.rpow_mul hd_pos.le,
      show (1 + p / (4 - p)) * (1 - p / 2) = (4 - 2 * p) / (4 - p) by
        field_simp [h4p_pos.ne']; ring,
      show 2 / (4 - p) * (1 - p / 2) = (2 - p) / (4 - p) by field_simp [h4p_pos.ne']]
  have hmin_eq : min (σ ^ 2 * B * d / ((n : ℝ) * α))
      (min (R ^ 2 * (τ2 * α) ^ (1 - p / 2)) (R ^ 2)) = R ^ 2 * min target 1 := by
    rw [ht1, ht2]
    calc
      min (R ^ 2 * target) (min (R ^ 2 * target) (R ^ 2))
          = min (min (R ^ 2 * target) (R ^ 2 * target)) (R ^ 2) := (min_assoc _ _ _).symm
      _ = min (R ^ 2 * target) (R ^ 2 * 1) := by rw [min_self, mul_one]
      _ = R ^ 2 * min target 1 := (mul_min_of_nonneg target 1 (sq_nonneg R)).symm
  rw [hmin_eq, ← mul_assoc] at hbound
  exact hbound.trans (le_sSup_designClass_of_mem (by omega) hB
    (lassoLowerDesign_mem_designClass hdn hB hα) hθ σ)

private lemma n_eq_one_oracleLassoSqErr_ge :
    ∃ θstar : EuclideanSpace ℝ (Fin 1),
      (∀ p ∈ Set.Ioc (0 : ℝ) 1, θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin 1) p 1) ∧
      θstar ∈ EuclideanSpace.lpQuasiBall (ι := Fin 1) 0 1 ∧
      (9 / 20000 : ℝ) ≤
        ∫ y, oracleLassoSqErr (lassoLowerDesign 1 1 1 1) θstar y
          ∂linearRegMeasure (lassoLowerDesign 1 1 1 1) θstar 1 := by
  let X := lassoLowerDesign 1 1 1 1
  let θstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ 1
  have hPos : (Xᵀ * X).PosDef := posDef_gram_lassoLowerDesign le_rfl le_rfl one_pos le_rfl
  refine ⟨θstar, fun p hp ↦ ?_, ?_, ?_⟩
  · rw [EuclideanSpace.mem_lpQuasiBall_iff_sum_rpow_le hp.1 zero_le_one, Finset.univ_unique,
      Finset.sum_singleton]; simp [θstar]
  · classical
    rw [EuclideanSpace.mem_lpQuasiBall, EuclideanSpace.lpQuasiNorm_zero_eq_card_filter]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin 1)
  · have hmeas0 : Measurable (fun y ↦ olsEstimate X y 0) :=
      ((continuous_apply 0).comp
        ((PiLp.continuous_ofLp 2 _).comp (continuous_olsEstimate X))).measurable
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {y | olsEstimate X y 0 ≤ 0}
    have hE_meas : MeasurableSet E := measurableSet_Iic.preimage hmeas0
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 1), E.indicator (fun _ ↦ (1 : ℝ)) y ≤
        oracleLassoSqErr X θstar y := fun y ↦ by
      by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy, oracleLassoSqErr_def]
        have _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
        refine le_ciInf fun lam ↦ ?_
        rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]
        change 1 ≤ ((lassoEstimate lam.1 X y) 0 - θstar 0) ^ 2
        have happ := lassoEstimate_lassoLowerDesign_apply le_rfl le_rfl one_pos le_rfl lam.2.le y 0
        have hnot : ¬ (0 : Fin 1).1 < 1 / 2 := by decide
        simp only [hnot, ↓reduceIte, mul_one] at happ
        rw [happ, show θstar 0 = 1 from rfl]
        have hst_le : Real.softThreshold lam.1 (olsEstimate X y 0) ≤ 0 :=
          (Real.monotone_softThreshold lam.1 hy).trans_eq
            (Real.softThreshold_zero_right_of_nonneg lam.2.le)
        nlinarith
      · rw [Set.indicator_of_notMem hy]; exact oracleLassoSqErr_nonneg X θstar y
    have hint_le := integral_mono ((integrable_const 1).indicator hE_meas)
      (integrable_oracleLassoSqErr le_rfl hPos θstar 1) hpt
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one] at hint_le
    have hmap := map_olsEstimate_apply_linearRegMeasure hPos θstar 1 0
    have hinv0 : (Xᵀ * X)⁻¹ 0 0 = 1 := by
      rw [inv_gram_lassoLowerDesign le_rfl le_rfl one_pos le_rfl, Matrix.diagonal_apply_eq]; simp
    have hv_eq : (⟨(1 : ℝ) ^ 2 * (Xᵀ * X)⁻¹ 0 0,
        mul_nonneg (sq_nonneg 1) (Matrix.posDef_inv_iff.mpr hPos).posSemidef.diag_nonneg⟩ : ℝ≥0) =
        1 := by ext; simp [hinv0]
    rw [show θstar 0 = 1 from rfl, hv_eq] at hmap
    have hprob : (linearRegMeasure X θstar 1).real E = cdf (gaussianReal 0 1) (-1) := by
      have h1 : (linearRegMeasure X θstar 1).real E = (gaussianReal 1 1).real (Set.Iic 0) := by
        rw [show E = (fun y ↦ olsEstimate X y 0) ⁻¹' Set.Iic 0 from rfl,
          ← map_measureReal_apply hmeas0 measurableSet_Iic, hmap]; rfl
      rw [h1, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 1 one_ne_zero 0]
      simp
    have hmono := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
      (show (-3 / 2 : ℝ) ≤ -1 by norm_num)
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at hmono
    have htail := lassoTailProb_mem_Icc.1
    rw [lassoTailProb_eq_two_mul_one_sub_cdf] at htail
    linarith

/-- Polynomial minimax suboptimality of the Lasso under weak sparsity at $d = n$, $B = \sqrt{n}$,
$\sigma = R = 1$: for every $1 \le n$ and $p \in (0, 1]$, the worst-case expected oracle Lasso
squared error over $\mathcal{X}_{n, n}(\sqrt{n})$ and $B_p(1)$ is bounded below by the positive
universal constant $9 / 20000$. -/
theorem lasso_suboptimal_example_weak_sparse {n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    (9 / 20000 : ℝ) ≤
      sSup ((fun X ↦ sSup ((fun θstar ↦
          ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar 1) ''
        EuclideanSpace.lpQuasiBall (ι := Fin n) p 1)) '' designClass n n (Real.sqrt n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, Real.sqrt_one]
    obtain ⟨θstar, hθp, _, hbound⟩ := n_eq_one_oracleLassoSqErr_ge
    exact hbound.trans (le_sSup_designClass_of_mem le_rfl one_pos
      (lassoLowerDesign_mem_designClass le_rfl one_pos le_rfl) (hθp p hp) 1)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hB : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsnr : 1 / (n : ℝ) ^ (2 / p) ≤ 1 ^ 2 * Real.sqrt n / (1 ^ 2 * n) := by
      have h1 : 1 ^ 2 * Real.sqrt n / (1 ^ 2 * (n : ℝ)) = 1 / Real.sqrt n := by
        rw [one_pow, one_mul, one_mul, div_eq_div_iff hn_pos.ne' hB.ne', one_mul,
          Real.mul_self_sqrt hn_pos.le]
      rw [h1]; refine one_div_le_one_div_of_le hB ?_
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (by rw [le_div_iff₀ hp.1]; linarith [hp.2])
    have hge := sSup_oracleLassoSqErr_weak_sparse_ge (by omega : 2 ≤ n) le_rfl one_pos hB hp
      one_pos hsnr
    rwa [show 1 ^ 2 * Real.sqrt n * Real.sqrt n / (1 ^ 2 * (n : ℝ)) = 1 by
      rw [one_pow, one_mul, one_mul, Real.mul_self_sqrt hn_pos.le, div_self hn_pos.ne'],
      Real.one_rpow, min_self, one_pow, mul_one, mul_one] at hge

/-- Polynomial minimax suboptimality of the Lasso under hard sparsity at $d = n$, $B = \sqrt{n}$,
$\sigma = 1$, $s = 1$: for every $1 \le n$, the worst-case expected oracle Lasso squared error
over $\mathcal{X}_{n, n}(\sqrt{n})$ and $B_0(1)$ is bounded below by $9 / 20000$. -/
theorem lasso_suboptimal_example_hard_sparse {n : ℕ} (hn : 1 ≤ n) :
    (9 / 20000 : ℝ) ≤
      sSup ((fun X ↦ sSup ((fun θstar ↦
          ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar 1) ''
        EuclideanSpace.lpQuasiBall (ι := Fin n) 0 1)) '' designClass n n (Real.sqrt n)) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [Nat.cast_one, Real.sqrt_one]
    obtain ⟨θstar, _, hθ0, hbound⟩ := n_eq_one_oracleLassoSqErr_ge
    exact hbound.trans (le_sSup_designClass_of_mem le_rfl one_pos
      (lassoLowerDesign_mem_designClass le_rfl one_pos le_rfl) (by simpa using hθ0) 1)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hB : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hge := sSup_oracleLassoSqErr_hard_sparse_ge (by omega : 2 ≤ n) le_rfl
      (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) one_pos hB
    rw [show 1 ^ 2 * Real.sqrt n / (n : ℝ) * Real.sqrt ((1 : ℕ) * (n : ℝ)) = 1 by
      rw [Nat.cast_one, one_mul, one_pow, one_mul, div_mul_eq_mul_div,
        Real.mul_self_sqrt hn_pos.le, div_self hn_pos.ne'], mul_one] at hge
    simpa only [Nat.cast_one] using hge

/-- Universal positive lower bound witnessing order-$1$ worst-case risk of the instance-optimal
Lasso across all $1 \le n$ and $p \in [0, 1]$ at $d = n$, $B = \sqrt{n}$, $\sigma = 1$. -/
theorem exists_pos_const_lasso_suboptimal_example :
    ∃ c > 0,
      (∀ n : ℕ, 1 ≤ n → ∀ p ∈ Set.Ioc 0 1,
        c ≤ sSup ((fun X ↦ sSup ((fun θstar ↦
            ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar 1) ''
          EuclideanSpace.lpQuasiBall (ι := Fin n) p 1)) '' designClass n n (Real.sqrt n))) ∧
      (∀ n : ℕ, 1 ≤ n →
        c ≤ sSup ((fun X ↦ sSup ((fun θstar ↦
            ∫ y, oracleLassoSqErr X θstar y ∂linearRegMeasure X θstar 1) ''
          EuclideanSpace.lpQuasiBall (ι := Fin n) 0 1)) '' designClass n n (Real.sqrt n))) :=
  ⟨9 / 20000, by norm_num, fun _ hn _ hp ↦ lasso_suboptimal_example_weak_sparse hn hp,
    fun _ hn ↦ lasso_suboptimal_example_hard_sparse hn⟩

end DesignClassSupremaAndExample

end Papers.arxiv_2402_00382

