module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zexi Cai, Wenbo Fei, Doudou Zhou, "MATES:
   Multi-view Aggregated Two-Sample Test", arXiv:2412.16684 (v1),
   https://arxiv.org/abs/2412.16684v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TwoSampleTest.GraphDecomposition
public import Papers.arxiv_2412_16684.Method

/-!
# MATES Section 4: Moments, Interleaved Equivalence, Orthogonal Decomposition, and Positivity

Formalization of the finite-sample theory in Section 4 and Supplement
S.2.1–S.2.3 of *MATES: Multi-view Aggregated Two-Sample Test* by Zexi Cai, Wenbo Fei, and Doudou
Zhou (`arXiv:2412.16684v1`) under standard Lean axioms:
1. **Theorem 1**: closed-form permutation expectations $\mu_x^{(s)}$,
   $\mu_y^{(s)}$, covariances $\mathrm{Cov}(U_x^{(s)}, U_x^{(s')})$,
   $\mathrm{Cov}(U_y^{(s)}, U_y^{(s')})$, $\mathrm{Cov}(U_x^{(s)}, U_y^{(s')})$, and entrywise
   covariance identity `theorem1_multiViewCovMatrix_entry` across all blocks of
   $\boldsymbol{\Sigma}_S = \mathrm{Cov}(\mathbf{v}_S)$.
2. **Interleaved equivalence and Theorem 2**: canonical bijection
   `interleavedEquiv`, interleaved carriers `matesInterleavedVec` and `matesInterleavedCov`,
   Mahalanobis invariance `matesTestStat_eq_interleaved_mahalanobisForm`, orthogonality
   $\mathrm{Cov}(\mathbf{v}_w, \mathbf{v}_{\mathrm{diff}}) = \mathbf{0}$, closed-form covariance
   entries $(\boldsymbol{\Sigma}_w)_{ss'}$ and $(\boldsymbol{\Sigma}_{\mathrm{diff}})_{ss'}$,
   orthogonal decomposition $T_S = T_w + T_{\mathrm{diff}}$, and single-view ($S = 1$)
   standardized decomposition.
3. **Theorem 3**: linear-independence characterizations of
   $\boldsymbol{\Sigma}_w \succ 0$, $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$, and
   $\boldsymbol{\Sigma}_S \succ 0$ under the sharp sample-size repairs $m, n \ge 2$ (and
   $m, n \ge 1$), plus Frobenius and squared Euclidean norm variance formulas.
4. **Intended-domain non-vacuity witnesses**: $S = 1, N = 4$ witness
   `mates_nonvacuity_witness_fin4` and genuine $S = 2, N = 6$ ($m = 3, n = 3, d = 1$) Euclidean
   multi-view pipeline witness `mates_two_view_euclidean_witness_fin6`.
5. **Theorem 3 boundary counterexamples**: `graphDoubleCenteredMatrix_fin_three_eq_zero`,
   `theorem3_counterexample_m1_n3_fin4`, and `theorem3_counterexample_m0_n3_fin3`.

## Source correspondence

Corresponds to `arXiv:2412.16684v1`, Section 2 and Section 4.

## Formalization Notes

Theorem 3 (Section 4, `arxiv.tex:787–790`) states its positive-definiteness
equivalences under only $N \ge \max\{3, S\}$. Without $2 \le m, 2 \le n$ for
$\boldsymbol{\Sigma}_w$ and $T_S$ (or $1 \le m, 1 \le n$ for $\boldsymbol{\Sigma}_{\mathrm{diff}}$),
those equivalences fail, as proved under standard Lean axioms in
`theorem3_counterexample_m1_n3_fin4`, `theorem3_counterexample_m0_n3_fin3`, and
`graphDoubleCenteredMatrix_fin_three_eq_zero`. On `arxiv.tex:793`,
$\mathrm{Cov}(U_{\mathrm{diff}}^{(s)}) \propto \|\mathbf{W}_v^{(s)}\|_2^2$ is printed without
the square exponent. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability WithLp
open scoped BigOperators ENNReal Finset MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_16684

/-! ### 1. Theorem 1: Exact Permutation Expectations and Covariances -/

section Theorem1
variable {N S : ℕ}

/-- Under the uniform permutation null distribution on $\mathfrak{S}_N$,
$\mathbb{E}[U_x^{(s)}] = \frac{m(m - 1)}{N(N - 1)} W_1^{(s)}$. -/
theorem theorem1_mean_x {m : ℕ} (hm : m ≤ N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ s : Fin S, IsHollowMatrix (W s)) (s : Fin S) :
    ∫ σ, graphStatX m (W s) σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanX N m (W s) :=
  integral_graphStatX_uniformMeasure hm (hW s)

/-- Under the uniform permutation null distribution on $\mathfrak{S}_N$,
$\mathbb{E}[U_y^{(s)}] = \frac{n(n - 1)}{N(N - 1)} W_1^{(s)}$. -/
theorem theorem1_mean_y {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW : ∀ s : Fin S, IsHollowMatrix (W s)) (s : Fin S) :
    ∫ σ, graphStatY m (W s) σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanY N n (W s) :=
  integral_graphStatY_uniformMeasure hmn (hW s)

/-- Under the uniform permutation null distribution on $\mathfrak{S}_N$,
$\mathrm{Cov}(U_x^{(s)}, U_x^{(s')}) =
C (m - 1)\bigl((n - 1)\widetilde{W}_2^{(s,s')} + 2(m - 2)\widetilde{W}_3^{(s,s')}\bigr)$. -/
theorem theorem1_cov_xx {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    cov[graphStatX m (W s), graphStatX m (W s'); Equiv.Perm.uniformMeasure (Fin N)] =
      graphCovXX N m n (W s) (W s') := by
  have hm : m ≤ N := by omega
  rw [covariance, integral_graphStatX_uniformMeasure hm (hW s),
    integral_graphStatX_uniformMeasure hm (hW s')]
  exact cov_graphStatX_graphStatX_uniformMeasure hmn hN (hW_symm s) (hW_symm s') (hW s) (hW s')

/-- Under the uniform permutation null distribution on $\mathfrak{S}_N$,
$\mathrm{Cov}(U_y^{(s)}, U_y^{(s')}) =
C (n - 1)\bigl((m - 1)\widetilde{W}_2^{(s,s')} + 2(n - 2)\widetilde{W}_3^{(s,s')}\bigr)$. -/
theorem theorem1_cov_yy {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    cov[graphStatY m (W s), graphStatY m (W s'); Equiv.Perm.uniformMeasure (Fin N)] =
      graphCovYY N m n (W s) (W s') := by
  rw [covariance, integral_graphStatY_uniformMeasure hmn (hW s),
    integral_graphStatY_uniformMeasure hmn (hW s')]
  exact cov_graphStatY_graphStatY_uniformMeasure hmn hN (hW_symm s) (hW_symm s') (hW s) (hW s')

/-- Under the uniform permutation null distribution on $\mathfrak{S}_N$,
$\mathrm{Cov}(U_x^{(s)}, U_y^{(s')}) =
C (m - 1)(n - 1)\bigl(\widetilde{W}_2^{(s,s')} - 2\widetilde{W}_3^{(s,s')}\bigr)$. -/
theorem theorem1_cov_xy {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    cov[graphStatX m (W s), graphStatY m (W s'); Equiv.Perm.uniformMeasure (Fin N)] =
      graphCovXY N m n (W s) (W s') := by
  have hm : m ≤ N := by omega
  rw [covariance, integral_graphStatX_uniformMeasure hm (hW s),
    integral_graphStatY_uniformMeasure hmn (hW s')]
  exact cov_graphStatX_graphStatY_uniformMeasure hmn hN (hW_symm s) (hW_symm s') (hW s) (hW s')

/-- Joint closed-form package of the permutation expectations $\mu_x^{(s)}$, $\mu_y^{(s)}$ and the
covariance entries $\mathrm{Cov}(U_x^{(s)}, U_x^{(s')})$, $\mathrm{Cov}(U_y^{(s)}, U_y^{(s')})$,
and $\mathrm{Cov}(U_x^{(s)}, U_y^{(s')})$. -/
theorem theorem1_mean_and_covariance {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    (∫ σ, graphStatX m (W s) σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanX N m (W s)) ∧
      (∫ σ, graphStatY m (W s) σ ∂Equiv.Perm.uniformMeasure (Fin N) = graphMeanY N n (W s)) ∧
      (cov[graphStatX m (W s), graphStatX m (W s'); Equiv.Perm.uniformMeasure (Fin N)] =
        graphCovXX N m n (W s) (W s')) ∧
      (cov[graphStatY m (W s), graphStatY m (W s'); Equiv.Perm.uniformMeasure (Fin N)] =
        graphCovYY N m n (W s) (W s')) ∧
      (cov[graphStatX m (W s), graphStatY m (W s'); Equiv.Perm.uniformMeasure (Fin N)] =
        graphCovXY N m n (W s) (W s')) :=
  ⟨theorem1_mean_x (by omega) hW s, theorem1_mean_y hmn hW s,
    theorem1_cov_xx hmn hN hW_symm hW s s', theorem1_cov_yy hmn hN hW_symm hW s s',
    theorem1_cov_xy hmn hN hW_symm hW s s'⟩

private lemma cov_sub_const_uniformMeasure (N : ℕ)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (f g : Equiv.Perm (Fin N) → ℝ) (c₁ c₂ : ℝ) :
    cov[fun σ ↦ f σ - c₁, fun σ ↦ g σ - c₂; Equiv.Perm.uniformMeasure (Fin N)] =
      cov[f, g; Equiv.Perm.uniformMeasure (Fin N)] := by
  let μ := Equiv.Perm.uniformMeasure (Fin N)
  have hsub (h : Equiv.Perm (Fin N) → ℝ) (c : ℝ) :
      (∫ σ, (h σ - c) ∂μ) = (∫ σ, h σ ∂μ) - c := by
    rw [integral_sub (Equiv.Perm.integrable_uniformMeasure h) (integrable_const c),
      integral_const, probReal_univ, one_smul]
  rw [covariance, covariance, hsub f c₁, hsub g c₂]; congr 1; ext σ; ring

/-- Entrywise identification of `multiViewCovMatrix N m n W` as the exact permutation covariance
matrix $\boldsymbol{\Sigma}_S = \mathrm{Cov}(\mathbf{v}_S)$ across all four blocks of
`Fin S ⊕ Fin S`. -/
theorem theorem1_multiViewCovMatrix_entry {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (u v : Fin S ⊕ Fin S) :
    cov[fun σ ↦ multiViewCenteredVec N m n W σ u,
        fun σ ↦ multiViewCenteredVec N m n W σ v;
        Equiv.Perm.uniformMeasure (Fin N)] =
      multiViewCovMatrix N m n W u v := by
  rcases u with s | s <;> rcases v with t | t
  · simp only [multiViewCenteredVec_inl, multiViewCovMatrix_def, Matrix.fromBlocks_apply₁₁,
      Matrix.of_apply]
    rw [cov_sub_const_uniformMeasure]; exact theorem1_cov_xx hmn hN hW_symm hW s t
  · simp only [multiViewCenteredVec_inl, multiViewCenteredVec_inr, multiViewCovMatrix_def,
      Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
    rw [cov_sub_const_uniformMeasure]; exact theorem1_cov_xy hmn hN hW_symm hW s t
  · simp only [multiViewCenteredVec_inr, multiViewCenteredVec_inl, multiViewCovMatrix_def,
      Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
    rw [cov_sub_const_uniformMeasure, covariance_comm, graphCovXY_comm]
    exact theorem1_cov_xy hmn hN hW_symm hW t s
  · simp only [multiViewCenteredVec_inr, multiViewCovMatrix_def, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply]
    rw [cov_sub_const_uniformMeasure]; exact theorem1_cov_yy hmn hN hW_symm hW s t

end Theorem1

/-! ### 2. Interleaved View Ordering and Theorem 2 -/

section Theorem2
variable {N S : ℕ}

/-- Canonical bijection between the interleaved coordinate order `Fin S × Fin 2` and the
block-stacked order `Fin S ⊕ Fin S`. -/
def interleavedEquiv (S : ℕ) : Fin S × Fin 2 ≃ Fin S ⊕ Fin S where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun s ↦ (s, 0)) (fun s ↦ (s, 1))
  left_inv := fun ⟨_, b⟩ ↦ by fin_cases b <;> rfl
  right_inv := fun u ↦ by cases u <;> rfl

/-- Definitional unfolding of `interleavedEquiv`. -/
theorem interleavedEquiv_def (S : ℕ) (p : Fin S × Fin 2) :
    interleavedEquiv S p = if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1 := by rfl

@[simp] theorem interleavedEquiv_zero (s : Fin S) : interleavedEquiv S (s, 0) = Sum.inl s := by rfl
@[simp] theorem interleavedEquiv_one (s : Fin S) : interleavedEquiv S (s, 1) = Sum.inr s := by rfl
@[simp] theorem interleavedEquiv_symm_inl (s : Fin S) :
    (interleavedEquiv S).symm (Sum.inl s) = (s, 0) := by rfl
@[simp] theorem interleavedEquiv_symm_inr (s : Fin S) :
    (interleavedEquiv S).symm (Sum.inr s) = (s, 1) := by rfl

/-- Interleaved centered multi-view statistic vector
$\mathbf{v}_S = (U_x^{(1)} - \mu_x^{(1)}, U_y^{(1)} - \mu_y^{(1)}, \dots,
U_x^{(S)} - \mu_x^{(S)}, U_y^{(S)} - \mu_y^{(S)})^{\mathsf{T}}$. -/
def matesInterleavedVec (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) : EuclideanSpace ℝ (Fin S × Fin 2) :=
  WithLp.toLp 2 fun p : Fin S × Fin 2 ↦ multiViewCenteredVec N m n W σ (interleavedEquiv S p)
/-- Definitional unfolding of `matesInterleavedVec`. -/
theorem matesInterleavedVec_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) :
    matesInterleavedVec N m n W σ =
      WithLp.toLp 2 fun p : Fin S × Fin 2 ↦
        multiViewCenteredVec N m n W σ (interleavedEquiv S p) := by rfl
@[simp, grind =]
theorem matesInterleavedVec_apply (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (σ : Equiv.Perm (Fin N)) (p : Fin S × Fin 2) :
    matesInterleavedVec N m n W σ p =
      multiViewCenteredVec N m n W σ (interleavedEquiv S p) := by rfl

/-- Interleaved $2S \times 2S$ permutation covariance matrix $\boldsymbol{\Sigma}_S$ indexed by
`Fin S × Fin 2`. -/
def matesInterleavedCov (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin S × Fin 2) (Fin S × Fin 2) ℝ :=
  Matrix.reindex (interleavedEquiv S).symm (interleavedEquiv S).symm (multiViewCovMatrix N m n W)
/-- Definitional unfolding of `matesInterleavedCov`. -/
theorem matesInterleavedCov_def (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    matesInterleavedCov N m n W =
      Matrix.reindex (interleavedEquiv S).symm (interleavedEquiv S).symm
        (multiViewCovMatrix N m n W) := by rfl
@[simp, grind =]
theorem matesInterleavedCov_apply (N m n : ℕ) (W : Fin S → Matrix (Fin N) (Fin N) ℝ)
    (p q : Fin S × Fin 2) :
    matesInterleavedCov N m n W p q =
      multiViewCovMatrix N m n W (interleavedEquiv S p) (interleavedEquiv S q) := by rfl

/-- Coordinate-reindexing invariance of the MATES test statistic: `matesTestStat` equals the
Mahalanobis quadratic form in the interleaved coordinate order `Fin S × Fin 2`. -/
theorem matesTestStat_eq_interleaved_mahalanobisForm (N m n : ℕ)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (σ : Equiv.Perm (Fin N)) :
    matesTestStat N m n W σ =
      mahalanobisForm (matesInterleavedCov N m n W) (matesInterleavedVec N m n W σ) := by
  have hcov : matesInterleavedCov N m n W =
      (multiViewCovMatrix N m n W).submatrix (interleavedEquiv S) (interleavedEquiv S) := rfl
  rw [matesTestStat_def, multiViewTestStat_def, hcov, mahalanobisForm_def, mahalanobisForm_def,
    Matrix.inv_submatrix_equiv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
    matesInterleavedVec_apply]
  have hinner (p : Fin S × Fin 2) :
      (∑ q : Fin S × Fin 2, (multiViewCovMatrix N m n W)⁻¹ (interleavedEquiv S p)
          (interleavedEquiv S q) * (multiViewCenteredVec N m n W σ).ofLp (interleavedEquiv S q)) =
        ∑ w : Fin S ⊕ Fin S, (multiViewCovMatrix N m n W)⁻¹ (interleavedEquiv S p) w *
          (multiViewCenteredVec N m n W σ).ofLp w :=
    Equiv.sum_comp (interleavedEquiv S) fun w ↦
      (multiViewCovMatrix N m n W)⁻¹ (interleavedEquiv S p) w *
        (multiViewCenteredVec N m n W σ).ofLp w
  simp_rw [hinner]
  exact (Equiv.sum_comp (interleavedEquiv S) fun u ↦
    (∑ w : Fin S ⊕ Fin S, (multiViewCovMatrix N m n W)⁻¹ u w *
      (multiViewCenteredVec N m n W σ).ofLp w) * (multiViewCenteredVec N m n W σ).ofLp u).symm

/-- Exact permutation orthogonality $\mathrm{Cov}(U_w^{(s)}, U_{\mathrm{diff}}^{(s')}) = 0$ for
all views $s, s' \in \{1, \dots, S\}$. -/
theorem theorem2_cov_w_diff_eq_zero {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 3 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    cov[graphStatW N m n (W s), graphStatDiff m (W s');
        Equiv.Perm.uniformMeasure (Fin N)] = 0 := by
  rw [covariance, integral_graphStatW_uniformMeasure hmn (hW s),
    integral_graphStatDiff_uniformMeasure hmn (hW s')]
  exact cov_graphStatW_graphStatDiff_uniformMeasure_eq_zero hmn hN (hW_symm s) (hW_symm s') (hW s)
    (hW s')

/-- Closed-form entries of $\boldsymbol{\Sigma}_w = \mathrm{Cov}(\mathbf{v}_w)$. -/
theorem theorem2_cov_w_entry {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 4 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    cov[graphStatW N m n (W s), graphStatW N m n (W s');
        Equiv.Perm.uniformMeasure (Fin N)] = multiViewCovW N m n W s s' := by
  rw [covariance, integral_graphStatW_uniformMeasure hmn (hW s),
    integral_graphStatW_uniformMeasure hmn (hW s'), multiViewCovW_apply]
  exact cov_graphStatW_graphStatW_uniformMeasure hmn (by omega) (hW_symm s) (hW_symm s') (hW s)
    (hW s')

/-- Closed-form entries of $\boldsymbol{\Sigma}_{\mathrm{diff}} =
\mathrm{Cov}(\mathbf{v}_{\mathrm{diff}})$. -/
theorem theorem2_cov_diff_entry {m n : ℕ} (hmn : m + n = N)
    [MeasurableSpace (Equiv.Perm (Fin N))] [MeasurableSingletonClass (Equiv.Perm (Fin N))]
    (hN : 3 ≤ N) {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s))
    (s s' : Fin S) :
    cov[graphStatDiff m (W s), graphStatDiff m (W s');
        Equiv.Perm.uniformMeasure (Fin N)] = multiViewCovDiff N m n W s s' := by
  rw [covariance, integral_graphStatDiff_uniformMeasure hmn (hW s),
    integral_graphStatDiff_uniformMeasure hmn (hW s'), multiViewCovDiff_apply]
  exact cov_graphStatDiff_graphStatDiff_uniformMeasure hmn hN (hW_symm s) (hW_symm s') (hW s)
    (hW s')

/-- Orthogonal Mahalanobis decomposition of $T_S$ when $\boldsymbol{\Sigma}_S \succ 0$. -/
theorem theorem2_orthogonal_decomposition {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ} (hPos : (multiViewCovMatrix N m n W).PosDef)
    (σ : Equiv.Perm (Fin N)) :
    matesTestStat N m n W σ =
      mahalanobisForm (multiViewCovW N m n W) (multiViewCenteredW N m n W σ) +
        mahalanobisForm (multiViewCovDiff N m n W) (multiViewCenteredDiff N m n W σ) := by
  rw [matesTestStat_def]
  exact multiViewTestStat_eq_add_mahalanobisForm_of_posDef hmn hN hPos σ

/-- Single-view ($S = 1$) squared-standardized decomposition
$T_1 = (Z_w^{(1)})^2 + (Z_{\mathrm{diff}}^{(1)})^2$. -/
theorem theorem2_single_view_decomposition {m n : ℕ} (hmn : m + n = N) (hN : 4 ≤ N)
    (W : Fin 1 → Matrix (Fin N) (Fin N) ℝ)
    (hW0 : graphCovWW N m n (W 0) (W 0) ≠ 0) (hDiff0 : graphCovDiff N m n (W 0) (W 0) ≠ 0)
    (σ : Equiv.Perm (Fin N)) :
    matesTestStat N m n W σ =
      (graphStatW N m n (W 0) σ - graphMeanW N m n (W 0)) ^ 2 /
          graphCovWW N m n (W 0) (W 0) +
        (graphStatDiff m (W 0) σ - graphMeanDiff N m n (W 0)) ^ 2 /
          graphCovDiff N m n (W 0) (W 0) := by
  rw [matesTestStat_def]
  exact multiViewTestStat_fin_one_eq_add_sq hmn hN W (iff_of_true hW0 hDiff0) σ

end Theorem2

/-! ### 3. Theorem 3: Positive-Definiteness Conditions -/

section Theorem3
variable {N S : ℕ}

/-- For $m + n = N$ with $m, n \ge 2$ and symmetric hollow weight matrices,
$\boldsymbol{\Sigma}_w \succ 0$ iff $(\widehat{\mathbf{W}}^{(s)})_{s=1}^S$ are linearly
independent. -/
theorem theorem3_posDef_covW_iff {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s)) :
    (multiViewCovW N m n W).PosDef ↔
      LinearIndependent ℝ (fun s : Fin S ↦ graphDoubleCenteredMatrix (W s)) :=
  posDef_multiViewCovW_iff_linearIndependent hmn hm hn hW_symm hW

/-- For $m + n = N$ with $m, n \ge 1$, $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$ iff
$(\mathbf{W}_v^{(s)})_{s=1}^S$ are linearly independent. -/
theorem theorem3_posDef_covDiff_iff {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) :
    (multiViewCovDiff N m n W).PosDef ↔
      LinearIndependent ℝ (fun s : Fin S ↦ graphCenteredRowVec (W s)) :=
  posDef_multiViewCovDiff_iff_linearIndependent hmn hm hn W

/-- For $m + n = N$ with $m, n \ge 2$ and symmetric hollow views, $\boldsymbol{\Sigma}_S \succ 0$
iff both $(\widehat{\mathbf{W}}^{(s)})_{s=1}^S$ and $(\mathbf{W}_v^{(s)})_{s=1}^S$ are linearly
independent. -/
theorem theorem3_wellDefined_iff {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s)) :
    (multiViewCovMatrix N m n W).PosDef ↔
      LinearIndependent ℝ (fun s : Fin S ↦ graphDoubleCenteredMatrix (W s)) ∧
        LinearIndependent ℝ (fun s : Fin S ↦ graphCenteredRowVec (W s)) := by
  rw [posDef_multiViewCovMatrix_iff hmn (by omega) W,
    theorem3_posDef_covW_iff hmn hm hn hW_symm hW,
    theorem3_posDef_covDiff_iff hmn (by omega) (by omega) W]

/-- Frobenius norm-square formula for $\mathrm{Var}(U_w^{(s)})$ and zero-variance
characterization. -/
theorem theorem3_var_w_characterization {m n : ℕ} (hmn : m + n = N) (hm : 2 ≤ m) (hn : 2 ≤ n)
    {W : Fin S → Matrix (Fin N) (Fin N) ℝ}
    (hW_symm : ∀ s : Fin S, (W s).IsSymm) (hW : ∀ s : Fin S, IsHollowMatrix (W s)) (s : Fin S) :
    graphCovWW N m n (W s) (W s) =
        (2 * (m : ℝ) * (n : ℝ) * ((m : ℝ) - 1) * ((n : ℝ) - 1) /
          ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))) *
        ∑ i : Fin N, ∑ j : Fin N, (graphDoubleCenteredMatrix (W s) i j) ^ 2 ∧
      (graphCovWW N m n (W s) (W s) = 0 ↔ graphDoubleCenteredMatrix (W s) = 0) :=
  ⟨graphCovWW_self_eq_mul_sum_sq (by omega) m n (hW_symm s) (hW s),
    graphCovWW_self_eq_zero_iff hmn hm hn (hW_symm s) (hW s)⟩

/-- Euclidean norm-square formula for $\mathrm{Var}(U_{\mathrm{diff}}^{(s)})$ and constant-row-sum
zero-variance characterization. -/
theorem theorem3_var_diff_characterization {m n : ℕ} (hmn : m + n = N) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (W : Fin S → Matrix (Fin N) (Fin N) ℝ) (s : Fin S) :
    graphCovDiff N m n (W s) (W s) =
        (4 * (m : ℝ) * (n : ℝ) / ((N : ℝ) * ((N : ℝ) - 1))) *
        ∑ i : Fin N, (graphCenteredRowVec (W s) i) ^ 2 ∧
      (graphCovDiff N m n (W s) (W s) = 0 ↔
        ∀ i j : Fin N, graphRowSum (W s) i = graphRowSum (W s) j) := by
  have hN1 : 1 ≤ N := by omega
  rw [← graphCenteredRowVec_eq_zero_iff_rowSum_eq hN1 (W s)]
  exact ⟨graphCovDiff_self_eq_mul_sum_sq hN1 m n (W s),
    graphCovDiff_self_eq_zero_iff hmn hm hn (W s)⟩

end Theorem3

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses ($S = 1, N = 4$ and $S = 2, N = 6$) -/

section NonVacuityWitness

/-- Single-edge similarity graph on $N = 4$ vertices with unit weight on edge $\{0, 1\}$. -/
def singleEdgeGraphFin4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Definitional unfolding of `singleEdgeGraphFin4`. -/
theorem singleEdgeGraphFin4_def :
    singleEdgeGraphFin4 =
      Matrix.of fun i j : Fin 4 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by rfl

/-- `singleEdgeGraphFin4` is symmetric. -/
theorem isSymm_singleEdgeGraphFin4 : singleEdgeGraphFin4.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `singleEdgeGraphFin4` is hollow. -/
theorem isHollowMatrix_singleEdgeGraphFin4 : IsHollowMatrix singleEdgeGraphFin4 := by
  intro i; fin_cases i <;> rfl

/-- On $N = 4$ vertices, `singleEdgeGraphFin4` has nonzero centered row-sum vector and nonzero
double-centered weight matrix. -/
theorem singleEdgeGraphFin4_nondegenerate :
    graphCenteredRowVec singleEdgeGraphFin4 ≠ 0 ∧
      graphDoubleCenteredMatrix singleEdgeGraphFin4 ≠ 0 := by
  have hW1 : graphWeightSum1 singleEdgeGraphFin4 = 2 := by
    rw [graphWeightSum1_def, Fin.sum_univ_four]; simp [singleEdgeGraphFin4]; norm_num
  have hvec0 : graphCenteredRowVec singleEdgeGraphFin4 0 = 1 / 2 := by
    rw [graphCenteredRowVec_apply, graphRowSum_apply, hW1]; simp [singleEdgeGraphFin4]; norm_num
  have hvec1 : graphCenteredRowVec singleEdgeGraphFin4 1 = 1 / 2 := by
    rw [graphCenteredRowVec_apply, graphRowSum_apply, hW1]; simp [singleEdgeGraphFin4]; norm_num
  have hdc01 : graphDoubleCenteredMatrix singleEdgeGraphFin4 0 1 = 1 / 3 := by
    rw [graphDoubleCenteredMatrix_apply_of_ne _ (by decide),
      (show singleEdgeGraphFin4 0 1 = 1 from rfl), hW1, hvec0, hvec1]; norm_num
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : graphCenteredRowVec singleEdgeGraphFin4 0 = 0 := congrFun h 0; linarith
  · have h01 : graphDoubleCenteredMatrix singleEdgeGraphFin4 0 1 = 0 :=
      congrFun (congrFun h 0) 1
    linarith

/-- Single-view ($S = 1, N = 4, m = 2, n = 2$) non-vacuity witness satisfying
$\boldsymbol{\Sigma}_w \succ 0$, $\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$,
$\boldsymbol{\Sigma}_S \succ 0$, and $T_1 > 0$. -/
theorem mates_nonvacuity_witness_fin4 :
    let W : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ singleEdgeGraphFin4
    (multiViewCovW 4 2 2 W).PosDef ∧
      (multiViewCovDiff 4 2 2 W).PosDef ∧
      (multiViewCovMatrix 4 2 2 W).PosDef ∧
      0 < matesTestStat 4 2 2 W (1 : Equiv.Perm (Fin 4)) := by
  intro W
  obtain ⟨hvec_ne, hdc_ne⟩ := singleEdgeGraphFin4_nondegenerate
  have hLI_w : LinearIndependent ℝ (fun s : Fin 1 ↦ graphDoubleCenteredMatrix (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      fin_cases s; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hdc_ne
  have hLI_diff : LinearIndependent ℝ (fun s : Fin 1 ↦ graphCenteredRowVec (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      fin_cases s; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hvec_ne
  have hPosW : (multiViewCovW 4 2 2 W).PosDef :=
    (theorem3_posDef_covW_iff (by rfl) (by decide) (by decide)
      (fun _ ↦ isSymm_singleEdgeGraphFin4)
      (fun _ ↦ isHollowMatrix_singleEdgeGraphFin4)).mpr hLI_w
  have hPosDiff : (multiViewCovDiff 4 2 2 W).PosDef :=
    (theorem3_posDef_covDiff_iff (by rfl) (by decide) (by decide) W).mpr hLI_diff
  have hPosS : (multiViewCovMatrix 4 2 2 W).PosDef :=
    (posDef_multiViewCovMatrix_iff (by rfl) (by decide) W).mpr ⟨hPosW, hPosDiff⟩
  refine ⟨hPosW, hPosDiff, hPosS, ?_⟩
  rw [matesTestStat_def, multiViewTestStat_def]
  refine mahalanobisForm_pos_of_ne_zero hPosS fun hv ↦ ?_
  have hv0 : multiViewCenteredVec 4 2 2 W 1 (Sum.inl 0) = 0 := by rw [hv]; rfl
  rw [multiViewCenteredVec_inl] at hv0
  have hUx : graphStatX 2 singleEdgeGraphFin4 1 = 2 := by
    rw [graphStatX_def, graphSampleX_def]; simp only [Finset.sum_filter]
    rw [Fin.sum_univ_four]; simp [Fin.sum_univ_four, singleEdgeGraphFin4]; norm_num
  have hW1 : graphWeightSum1 singleEdgeGraphFin4 = 2 := by
    rw [graphWeightSum1_def, Fin.sum_univ_four]; simp [singleEdgeGraphFin4]; norm_num
  have hMeanX : graphMeanX 4 2 singleEdgeGraphFin4 = 1 / 3 := by
    rw [graphMeanX_def, hW1]; norm_num
  change graphStatX 2 singleEdgeGraphFin4 1 - graphMeanX 4 2 singleEdgeGraphFin4 = 0 at hv0
  linarith

/-- First Euclidean sample $\mathbf{X} = (-2, 0, 2)$ of size $m = 3$ in $\mathbb{R}^1$. -/
def twoViewSampleX : Fin 3 → Fin 1 → ℝ :=
  fun i _ ↦ match i with | 0 => -2 | 1 => 0 | 2 => 2

/-- Definitional unfolding of `twoViewSampleX`. -/
theorem twoViewSampleX_def :
    twoViewSampleX = fun i (_ : Fin 1) ↦ match i with | 0 => -2 | 1 => 0 | 2 => 2 := by rfl

/-- Second Euclidean sample $\mathbf{Y} = (1, 3, 4)$ of size $n = 3$ in $\mathbb{R}^1$. -/
def twoViewSampleY : Fin 3 → Fin 1 → ℝ :=
  fun i _ ↦ match i with | 0 => 1 | 1 => 3 | 2 => 4

/-- Definitional unfolding of `twoViewSampleY`. -/
theorem twoViewSampleY_def :
    twoViewSampleY = fun i (_ : Fin 1) ↦ match i with | 0 => 1 | 1 => 3 | 2 => 4 := by rfl

/-- Pooled sample $\mathbf{Z} = (-2, 0, 2, 1, 3, 4)$ of size $N = 6$ in $\mathbb{R}^1$. -/
def twoViewPooledZ : Fin 6 → Fin 1 → ℝ :=
  pooledSample (by rfl : 3 + 3 = 6) twoViewSampleX twoViewSampleY

/-- Definitional unfolding of `twoViewPooledZ`. -/
theorem twoViewPooledZ_def :
    twoViewPooledZ = pooledSample (by rfl : 3 + 3 = 6) twoViewSampleX twoViewSampleY := by rfl

/-- Two-view ($S = 2$) similarity weight matrices on `twoViewPooledZ` built from first- and
second-moment Manhattan dissimilarities on their $2$-NNG graphs (`kNNGAdjacency 2`). -/
def twoViewWeights (s : Fin 2) : Matrix (Fin 6) (Fin 6) ℝ :=
  let D := momentManhattanDissimilarity (s.val + 1) twoViewPooledZ
  similarityWeights D (kNNGAdjacency 2 D)

/-- Definitional unfolding of `twoViewWeights`. -/
theorem twoViewWeights_def (s : Fin 2) :
    twoViewWeights s =
      let D := momentManhattanDissimilarity (s.val + 1) twoViewPooledZ
      similarityWeights D (kNNGAdjacency 2 D) := by rfl

private def twoViewZInt : Fin 6 → ℤ :=
  fun i ↦ match i with | 0 => -2 | 1 => 0 | 2 => 2 | 3 => 1 | 4 => 3 | 5 => 4

private lemma twoViewPooledZ_eq (i : Fin 6) : twoViewPooledZ i 0 = (twoViewZInt i : ℝ) := by
  fin_cases i <;>
    simp [twoViewPooledZ_def, twoViewSampleX_def, twoViewSampleY_def, twoViewZInt]

private def twoViewDInt (s : ℕ) (i j : Fin 6) : ℤ :=
  |(twoViewZInt i) ^ s - (twoViewZInt j) ^ s|

private lemma momentManhattan_twoView_eq (s : ℕ) (i j : Fin 6) :
    momentManhattanDissimilarity s twoViewPooledZ i j = (twoViewDInt s i j : ℝ) := by
  rw [momentManhattanDissimilarity_apply, Fin.sum_univ_one, twoViewPooledZ_eq, twoViewPooledZ_eq,
    twoViewDInt]; push_cast; rfl

private def twoViewMaxInt (s : Fin 2) : ℤ := if s = 0 then 6 else 16

private lemma maxDissimilarity_twoView_eq (s : Fin 2) :
    maxDissimilarity (momentManhattanDissimilarity (s.val + 1) twoViewPooledZ) =
      (twoViewMaxInt s : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [maxDissimilarity_eq_sup' (by decide)
      (momentManhattanDissimilarity_nonneg _ twoViewPooledZ)]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [momentManhattan_twoView_eq]
    exact_mod_cast (show ∀ (q : Fin 2) (r : Fin 6 × Fin 6),
      twoViewDInt (q.val + 1) r.1 r.2 ≤ twoViewMaxInt q by decide) s p
  · fin_cases s
    · have h := apply_le_maxDissimilarity (momentManhattanDissimilarity 1 twoViewPooledZ) 0 5
      rw [momentManhattan_twoView_eq] at h
      have hval : (twoViewDInt 1 0 5 : ℝ) = 6 := by norm_cast
      dsimp [twoViewMaxInt]; push_cast; linarith
    · have h := apply_le_maxDissimilarity (momentManhattanDissimilarity 2 twoViewPooledZ) 1 5
      rw [momentManhattan_twoView_eq] at h
      have hval : (twoViewDInt 2 1 5 : ℝ) = 16 := by norm_cast
      dsimp [twoViewMaxInt]; push_cast; linarith

private def twoViewRk (s : ℕ) (i j : Fin 6) : ℕ :=
  if i = j then 0
  else 1 + #{r ∈ Finset.univ.erase i |
    twoViewDInt s i r < twoViewDInt s i j ∨ (twoViewDInt s i r = twoViewDInt s i j ∧ r < j)}

private lemma neighborRank_twoView_eq (s : ℕ) (i j : Fin 6) :
    neighborRank (momentManhattanDissimilarity s twoViewPooledZ) i j = twoViewRk s i j := by
  rw [neighborRank_def, twoViewRk]; split_ifs
  · rfl
  · congr 2; ext r
    simp only [Finset.mem_filter, momentManhattan_twoView_eq, Int.cast_lt, Int.cast_inj]

private def twoViewRawInt (s : Fin 2) (i j : Fin 6) : ℤ :=
  if i ≠ j ∧ twoViewRk (s.val + 1) i j ≤ 2 then twoViewMaxInt s - twoViewDInt (s.val + 1) i j
  else 0

private def twoViewW2Int (s : Fin 2) (i j : Fin 6) : ℤ :=
  twoViewRawInt s i j + twoViewRawInt s j i

private lemma twoViewWeights_eq (s : Fin 2) (i j : Fin 6) :
    twoViewWeights s i j = (twoViewW2Int s i j : ℝ) / 2 := by
  have hraw (u v : Fin 6) :
      rawSimilarityWeights (momentManhattanDissimilarity (s.val + 1) twoViewPooledZ)
        (kNNGAdjacency 2 (momentManhattanDissimilarity (s.val + 1) twoViewPooledZ)) u v =
        (twoViewRawInt s u v : ℝ) := by
    rw [rawSimilarityWeights_apply, kNNGAdjacency_apply, neighborRank_twoView_eq,
      maxDissimilarity_twoView_eq, momentManhattan_twoView_eq, twoViewRawInt]
    by_cases h : u ≠ v ∧ twoViewRk (s.val + 1) u v ≤ 2 <;> simp [h]
  rw [twoViewWeights, similarityWeights_def, graphSymmetrize_apply, hraw i j, hraw j i,
    twoViewW2Int]; push_cast; ring

private def twoViewWv12Int (s : Fin 2) (i : Fin 6) : ℤ :=
  6 * (∑ j : Fin 6, twoViewW2Int s i j) - ∑ u : Fin 6, ∑ v : Fin 6, twoViewW2Int s u v

private lemma graphCenteredRowVec_twoView_eq (s : Fin 2) (i : Fin 6) :
    graphCenteredRowVec (twoViewWeights s) i = (twoViewWv12Int s i : ℝ) / 12 := by
  rw [graphCenteredRowVec_apply, graphRowSum_apply, graphWeightSum1_def]
  simp_rw [twoViewWeights_eq, ← Finset.sum_div, ← Int.cast_sum]
  rw [twoViewWv12Int]; push_cast; ring

private def twoViewDc240Int (s : Fin 2) (i j : Fin 6) : ℤ :=
  120 * twoViewW2Int s i j - 4 * (∑ u : Fin 6, ∑ v : Fin 6, twoViewW2Int s u v) -
    5 * (twoViewWv12Int s i + twoViewWv12Int s j)

private lemma graphDoubleCenteredMatrix_twoView_eq (s : Fin 2) {i j : Fin 6} (hij : i ≠ j) :
    graphDoubleCenteredMatrix (twoViewWeights s) i j = (twoViewDc240Int s i j : ℝ) / 240 := by
  rw [graphDoubleCenteredMatrix_apply_of_ne _ hij, twoViewWeights_eq, graphWeightSum1_def,
    graphCenteredRowVec_twoView_eq, graphCenteredRowVec_twoView_eq]
  simp_rw [twoViewWeights_eq, ← Finset.sum_div, ← Int.cast_sum]
  rw [twoViewDc240Int]; push_cast; ring

/-- Multi-view ($S = 2, N = 6, m = 3, n = 3, d = 1$) Euclidean-data non-vacuity witness built
end-to-end through `pooledSample`, `momentManhattanDissimilarity` ($s = 1, 2$), `kNNGAdjacency 2`,
and `similarityWeights`, simultaneously satisfying $\boldsymbol{\Sigma}_w \succ 0$,
$\boldsymbol{\Sigma}_{\mathrm{diff}} \succ 0$, $\boldsymbol{\Sigma}_S \succ 0$, and $T_2 > 0$. -/
theorem mates_two_view_euclidean_witness_fin6 :
    (multiViewCovW 6 3 3 twoViewWeights).PosDef ∧
      (multiViewCovDiff 6 3 3 twoViewWeights).PosDef ∧
      (multiViewCovMatrix 6 3 3 twoViewWeights).PosDef ∧
      0 < matesTestStat 6 3 3 twoViewWeights (1 : Equiv.Perm (Fin 6)) := by
  have hSymm (s : Fin 2) : (twoViewWeights s).IsSymm := isSymm_similarityWeights _ _
  have hHollow (s : Fin 2) : IsHollowMatrix (twoViewWeights s) :=
    isHollowMatrix_similarityWeights _ (isHollowMatrix_kNNGAdjacency 2 _)
  have hLI_diff : LinearIndependent ℝ (fun s : Fin 2 ↦ graphCenteredRowVec (twoViewWeights s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      rw [Fin.sum_univ_two] at hg
      have h0 : g 0 * graphCenteredRowVec (twoViewWeights 0) 0 +
          g 1 * graphCenteredRowVec (twoViewWeights 1) 0 = 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 0
      have h1 : g 0 * graphCenteredRowVec (twoViewWeights 0) 1 +
          g 1 * graphCenteredRowVec (twoViewWeights 1) 1 = 0 := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hg 1
      rw [graphCenteredRowVec_twoView_eq, graphCenteredRowVec_twoView_eq,
        (show twoViewWv12Int 0 0 = -44 by decide),
        (show twoViewWv12Int 1 0 = 214 by decide)] at h0
      rw [graphCenteredRowVec_twoView_eq, graphCenteredRowVec_twoView_eq,
        (show twoViewWv12Int 0 1 = -2 by decide),
        (show twoViewWv12Int 1 1 = -44 by decide)] at h1
      fin_cases s <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hLI_w :
      LinearIndependent ℝ (fun s : Fin 2 ↦ graphDoubleCenteredMatrix (twoViewWeights s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      rw [Fin.sum_univ_two] at hg
      have h01 : g 0 * graphDoubleCenteredMatrix (twoViewWeights 0) 0 1 +
          g 1 * graphDoubleCenteredMatrix (twoViewWeights 1) 0 1 = 0 := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun hg 0) 1
      have h02 : g 0 * graphDoubleCenteredMatrix (twoViewWeights 0) 0 2 +
          g 1 * graphDoubleCenteredMatrix (twoViewWeights 1) 0 2 = 0 := by
        simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
          congrFun (congrFun hg 0) 2
      rw [graphDoubleCenteredMatrix_twoView_eq 0 (by decide),
        graphDoubleCenteredMatrix_twoView_eq 1 (by decide),
        (show twoViewDc240Int 0 0 1 = 750 by decide),
        (show twoViewDc240Int 1 0 1 = -594 by decide)] at h01
      rw [graphDoubleCenteredMatrix_twoView_eq 0 (by decide),
        graphDoubleCenteredMatrix_twoView_eq 1 (by decide),
        (show twoViewDc240Int 0 0 2 = -390 by decide),
        (show twoViewDc240Int 1 0 2 = 1386 by decide)] at h02
      fin_cases s <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
  have hPosW : (multiViewCovW 6 3 3 twoViewWeights).PosDef :=
    (theorem3_posDef_covW_iff (by rfl) (by decide) (by decide) hSymm hHollow).mpr hLI_w
  have hPosDiff : (multiViewCovDiff 6 3 3 twoViewWeights).PosDef :=
    (theorem3_posDef_covDiff_iff (by rfl) (by decide) (by decide) twoViewWeights).mpr hLI_diff
  have hPosS : (multiViewCovMatrix 6 3 3 twoViewWeights).PosDef :=
    (posDef_multiViewCovMatrix_iff (by rfl) (by decide) twoViewWeights).mpr ⟨hPosW, hPosDiff⟩
  refine ⟨hPosW, hPosDiff, hPosS, ?_⟩
  rw [matesTestStat_def, multiViewTestStat_def]
  refine mahalanobisForm_pos_of_ne_zero hPosS fun hv ↦ ?_
  have hv0 : multiViewCenteredVec 6 3 3 twoViewWeights 1 (Sum.inl 0) = 0 := by rw [hv]; rfl
  rw [multiViewCenteredVec_inl] at hv0
  have hUx : graphStatX 3 (twoViewWeights 0) 1 = 8 := by
    rw [graphStatX_def]
    simp_rw [Equiv.Perm.one_apply, twoViewWeights_eq, ← Finset.sum_div, ← Int.cast_sum]
    have hsum : (∑ i ∈ graphSampleX 6 3, ∑ j ∈ graphSampleX 6 3, twoViewW2Int 0 i j) = 16 := by
      rw [graphSampleX_def]; decide
    rw [hsum]; norm_num
  have hMeanX : graphMeanX 6 3 (twoViewWeights 0) = 11 := by
    rw [graphMeanX_def, graphWeightSum1_def]
    simp_rw [twoViewWeights_eq, ← Finset.sum_div, ← Int.cast_sum]
    rw [(show (∑ u : Fin 6, ∑ v : Fin 6, twoViewW2Int 0 u v) = 110 by decide)]; norm_num
  change graphStatX 3 (twoViewWeights 0) 1 - graphMeanX 6 3 (twoViewWeights 0) = 0 at hv0
  linarith

end NonVacuityWitness

/-! ### 5. Theorem 3 Boundary Counterexamples -/

section Theorem3Counterexamples

/-- Single-edge similarity graph on $N = 3$ vertices with unit weight on edge $\{0, 1\}$. -/
def singleEdgeGraphFin3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

/-- Definitional unfolding of `singleEdgeGraphFin3`. -/
theorem singleEdgeGraphFin3_def :
    singleEdgeGraphFin3 =
      Matrix.of fun i j : Fin 3 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0 := by rfl

/-- `singleEdgeGraphFin3` is symmetric. -/
theorem isSymm_singleEdgeGraphFin3 : singleEdgeGraphFin3.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `singleEdgeGraphFin3` is hollow. -/
theorem isHollowMatrix_singleEdgeGraphFin3 : IsHollowMatrix singleEdgeGraphFin3 := by
  intro i; fin_cases i <;> rfl

/-- Every entry of `singleEdgeGraphFin3` is nonnegative. -/
theorem singleEdgeGraphFin3_nonneg (i j : Fin 3) : 0 ≤ singleEdgeGraphFin3 i j := by
  rw [singleEdgeGraphFin3_def, Matrix.of_apply]; split_ifs <;> norm_num

/-- Every entry of `singleEdgeGraphFin4` is nonnegative. -/
theorem singleEdgeGraphFin4_nonneg (i j : Fin 4) : 0 ≤ singleEdgeGraphFin4 i j := by
  rw [singleEdgeGraphFin4, Matrix.of_apply]; split_ifs <;> norm_num

/-- On $N = 3$ vertices, every symmetric hollow weight matrix `A` has identically zero
double-centered residual matrix `graphDoubleCenteredMatrix A = 0`. -/
theorem graphDoubleCenteredMatrix_fin_three_eq_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA_symm : A.IsSymm) (hA_hollow : IsHollowMatrix A) :
    graphDoubleCenteredMatrix A = 0 := by
  have h00 : A 0 0 = 0 := hA_hollow 0
  have h11 : A 1 1 = 0 := hA_hollow 1
  have h22 : A 2 2 = 0 := hA_hollow 2
  have h10 : A 1 0 = A 0 1 := hA_symm.apply 0 1
  have h20 : A 2 0 = A 0 2 := hA_symm.apply 0 2
  have h21 : A 2 1 = A 1 2 := hA_symm.apply 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [graphDoubleCenteredMatrix_apply, graphCenteredRowVec_apply, graphRowSum_apply,
      graphWeightSum1_def, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21] <;>
    ring

/-- Counterexample to the unamended $N \ge \max\{3, S\}$ statement of Theorem 3
(Section 4, `arxiv.tex:787–790`) with nonempty samples $m = 1, n = 3$ and $N = 4$:
`singleEdgeGraphFin4` is symmetric, hollow, and nonnegative, and has linearly independent
$\widehat{\mathbf{W}}^{(0)}$ and $\mathbf{W}_v^{(0)}$, yet $\boldsymbol{\Sigma}_w = \mathbf{0}$ and
neither $\boldsymbol{\Sigma}_w$ nor $\boldsymbol{\Sigma}_S$ is positive definite. -/
theorem theorem3_counterexample_m1_n3_fin4 :
    let W : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ singleEdgeGraphFin4
    (∀ s, (W s).IsSymm ∧ IsHollowMatrix (W s) ∧ ∀ i j, 0 ≤ W s i j) ∧
      LinearIndependent ℝ (fun s : Fin 1 ↦ graphDoubleCenteredMatrix (W s)) ∧
      LinearIndependent ℝ (fun s : Fin 1 ↦ graphCenteredRowVec (W s)) ∧
      multiViewCovW 4 1 3 W = 0 ∧
      ¬ (multiViewCovW 4 1 3 W).PosDef ∧
      ¬ (multiViewCovMatrix 4 1 3 W).PosDef := by
  intro W
  obtain ⟨hvec_ne, hdc_ne⟩ := singleEdgeGraphFin4_nondegenerate
  have hLI_w : LinearIndependent ℝ (fun s : Fin 1 ↦ graphDoubleCenteredMatrix (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      fin_cases s; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hdc_ne
  have hLI_diff : LinearIndependent ℝ (fun s : Fin 1 ↦ graphCenteredRowVec (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      fin_cases s; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hvec_ne
  have hCovW0 : multiViewCovW 4 1 3 W = 0 := by
    ext s t; fin_cases s; fin_cases t; simp [multiViewCovW_apply, graphCovWW_def]
  refine ⟨fun _ ↦ ⟨isSymm_singleEdgeGraphFin4, isHollowMatrix_singleEdgeGraphFin4,
    singleEdgeGraphFin4_nonneg⟩, hLI_w, hLI_diff, hCovW0, fun hPos ↦ ?_, fun hPos ↦ ?_⟩
  · have hd := hPos.diag_pos (i := 0)
    rw [hCovW0] at hd
    exact lt_irrefl 0 hd
  · have hd := hPos.diag_pos (i := Sum.inl 0)
    simp [multiViewCovMatrix_def, graphCovXX_def] at hd

/-- Counterexample to the unamended $N \ge \max\{3, S\}$ statement of Theorem 3
(Section 4, `arxiv.tex:787–790`) at $N = 3, m = 0, n = 3$: `singleEdgeGraphFin3` is
symmetric, hollow, and nonnegative with linearly independent $\mathbf{W}_v^{(0)}$, yet
$\boldsymbol{\Sigma}_{\mathrm{diff}} = \mathbf{0}$ and neither $\boldsymbol{\Sigma}_{\mathrm{diff}}$
nor $\boldsymbol{\Sigma}_S$ is positive definite. -/
theorem theorem3_counterexample_m0_n3_fin3 :
    let W : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ singleEdgeGraphFin3
    (∀ s, (W s).IsSymm ∧ IsHollowMatrix (W s) ∧ ∀ i j, 0 ≤ W s i j) ∧
      LinearIndependent ℝ (fun s : Fin 1 ↦ graphCenteredRowVec (W s)) ∧
      multiViewCovDiff 3 0 3 W = 0 ∧
      ¬ (multiViewCovDiff 3 0 3 W).PosDef ∧
      ¬ (multiViewCovMatrix 3 0 3 W).PosDef := by
  intro W
  have hW1 : graphWeightSum1 singleEdgeGraphFin3 = 2 := by
    rw [graphWeightSum1_def, Fin.sum_univ_three]
    simp [singleEdgeGraphFin3_def]; norm_num
  have hv0 : graphCenteredRowVec singleEdgeGraphFin3 0 = 1 / 3 := by
    rw [graphCenteredRowVec_apply, graphRowSum_apply, hW1]
    simp [singleEdgeGraphFin3_def]; norm_num
  have hvec_ne : graphCenteredRowVec singleEdgeGraphFin3 ≠ 0 := fun h ↦ by
    have h0 : graphCenteredRowVec singleEdgeGraphFin3 0 = 0 := congrFun h 0
    linarith
  have hLI_diff : LinearIndependent ℝ (fun s : Fin 1 ↦ graphCenteredRowVec (W s)) :=
    Fintype.linearIndependent_iff.mpr fun g hg s ↦ by
      fin_cases s; rw [Fin.sum_univ_one] at hg; exact (smul_eq_zero.mp hg).resolve_right hvec_ne
  have hCovD0 : multiViewCovDiff 3 0 3 W = 0 := by
    ext s t; fin_cases s; fin_cases t; simp [multiViewCovDiff_apply, graphCovDiff_def]
  refine ⟨fun _ ↦ ⟨isSymm_singleEdgeGraphFin3, isHollowMatrix_singleEdgeGraphFin3,
    singleEdgeGraphFin3_nonneg⟩, hLI_diff, hCovD0, fun hPos ↦ ?_, fun hPos ↦ ?_⟩
  · have hd := hPos.diag_pos (i := 0)
    rw [hCovD0] at hd
    exact lt_irrefl 0 hd
  · have hd := hPos.diag_pos (i := Sum.inl 0)
    simp [multiViewCovMatrix_def, graphCovXX_def, graphScaleC_def] at hd

end Theorem3Counterexamples

end Papers.arxiv_2412_16684

end
