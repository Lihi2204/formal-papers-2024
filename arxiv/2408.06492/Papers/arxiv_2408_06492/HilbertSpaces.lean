module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Laplacian

/-!
# Hilbert-Space Contractions, Weighted Measure Spaces, and Finite-Codimension Density

Hilbert-space and weighted sequence-space foundations from Section 3.1, Section 3.3, and the
Section 3.9 Appendix of Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups*
(`arXiv:2408.06492v1`):

1. **Self-adjoint contraction criterion from dense power decay**: elementary proof under standard
   Lean axioms that any symmetric or self-adjoint continuous linear operator $T$ with $T^N v \to 0$
   on a dense subset satisfies $\|T\| \le 1$, plus the rescaled invariant-subspace bound
   $\|T|_W\| \le \lambda^{-1}$ on any closed $T$-invariant subspace $W$.
2. **Weighted measure and function spaces**: $L^1(V)$, $L^2(V, \mu)$, $L^2(V, \mu)^*$, the Riesz
   linear isometry equivalence $f \mapsto \mu f$, the orthonormal Hilbert basis of positive unit
   point-mass measures $1_v$, and the continuous linear contraction $L^2(V, \mu)^* \hookrightarrow
   L^1(V)$ when $\mu$ is a probability distribution.
3. **Density of finitely supported vectors in closed finite-codimension subspaces**: proof that
   finitely supported vectors in a closed finite-codimension subspace $W \le \ell^2_\omega(V)$ are
   dense in $W$, paired with an unclosed codimension-$1$ counterexample whenever $V$ is infinite.

## Main declarations

* **Spectral contraction input**:
  `Papers.arxiv_2408_06492.norm_apply_lt_of_isSymmetric_tendsto_pow_zero`,
  `Papers.arxiv_2408_06492.opNorm_le_one_of_isSymmetric_tendsto_pow_zero`,
  `Papers.arxiv_2408_06492.opNorm_le_one_of_isSelfAdjoint_tendsto_pow_zero`,
  `Papers.arxiv_2408_06492.norm_restrict_le_inv_of_isSelfAdjoint_tendsto`.
* **Measure and function spaces**:
  `Papers.arxiv_2408_06492.MeasureL1`,
  `Papers.arxiv_2408_06492.measureL1_norm_eq_tsum`,
  `Papers.arxiv_2408_06492.measureL1OfFun`,
  `Papers.arxiv_2408_06492.finsuppToMeasureL1`,
  `Papers.arxiv_2408_06492.FuncL2`,
  `Papers.arxiv_2408_06492.DualMeasureL2`,
  `Papers.arxiv_2408_06492.finsuppToDualMeasureL2`,
  `Papers.arxiv_2408_06492.funcL2_inner_eq_tsum`,
  `Papers.arxiv_2408_06492.dualMeasureL2_inner_eq_tsum`,
  `Papers.arxiv_2408_06492.dualMeasureL2_norm_sq_eq_tsum`,
  `Papers.arxiv_2408_06492.funcToDualMeasureL2`,
  `Papers.arxiv_2408_06492.unitPointMeasure`,
  `Papers.arxiv_2408_06492.orthonormal_unitPointMeasure`,
  `Papers.arxiv_2408_06492.unitPointMeasureBasis`,
  `Papers.arxiv_2408_06492.dualMeasureL2ToL1CLM`.
* **Finite-codimension density and sharpness**:
  `Papers.arxiv_2408_06492.dense_finsupp_inter_of_isClosed_finite_codim`,
  `Papers.arxiv_2408_06492.dense_subtype_finsupp_of_isClosed_finite_codim`,
  `Papers.arxiv_2408_06492.exists_finite_codim_not_dense_finsupp_inter`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`:
* `\label{thm:spectralinput}` and `\label{lem:hilbert:appendix}` —
  `opNorm_le_one_of_isSymmetric_tendsto_pow_zero`,
  `opNorm_le_one_of_isSelfAdjoint_tendsto_pow_zero`,
  `norm_restrict_le_inv_of_isSelfAdjoint_tendsto`.
* `\label{sec:lone}`, and Section 3.1
  Hilbert-space dictionary — `MeasureL1`, `FuncL2`, `DualMeasureL2`, `funcToDualMeasureL2`,
  `unitPointMeasure`, `unitPointMeasureBasis`, `dualMeasureL2ToL1CLM`.
* `\label{lem:density}` — `dense_finsupp_inter_of_isClosed_finite_codim`,
  `dense_subtype_finsupp_of_isClosed_finite_codim`, `exists_finite_codim_not_dense_finsupp_inter`.

## Formalization Notes

* In `arXiv:2408.06492v1`, Section 3.9, the statement that finitely
  supported functions are dense in a finite-codimension linear subspace $W$ of $L^2(X_0, \mu_0)$
  omits the hypothesis that $W$ is closed. Whenever the index set is infinite, an unclosed
  codimension-$1$ subspace can fail to contain a dense subset of finitely supported vectors
  (`exists_finite_codim_not_dense_finsupp_inter`), whereas in the paper's application
  $W = \mathcal{H}_\lambda$ is an orthogonal complement and hence closed
  (`dense_finsupp_inter_of_isClosed_finite_codim`).
-/

public section

namespace Papers.arxiv_2408_06492

open Filter Set
open scoped InnerProduct InnerProductSpace Topology ENNReal

/-! ### 1. Contraction Criterion from Dense Power Decay -/

section SpectralContraction

private lemma norm_pow_succ_sq_le_of_isSymmetric {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) (v : H) (k : ℕ) :
    ‖(T ^ (k + 1)) v‖ ^ 2 ≤ ‖(T ^ k) v‖ * ‖(T ^ (k + 2)) v‖ := by
  have h1 : (T ^ (k + 1)) v = T ((T ^ k) v) := by rw [pow_succ']; rfl
  have h2 : (T ^ (k + 2)) v = T ((T ^ (k + 1)) v) := by rw [pow_succ']; rfl
  calc
    ‖(T ^ (k + 1)) v‖ ^ 2 = ⟪(T ^ (k + 1)) v, (T ^ (k + 1)) v⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ⟪T ((T ^ k) v), (T ^ (k + 1)) v⟫_ℝ := by rw [h1]
    _ = ⟪(T ^ k) v, T ((T ^ (k + 1)) v)⟫_ℝ := hT.apply_clm ((T ^ k) v) ((T ^ (k + 1)) v)
    _ = ⟪(T ^ k) v, (T ^ (k + 2)) v⟫_ℝ := by rw [h2]
    _ ≤ ‖(T ^ k) v‖ * ‖(T ^ (k + 2)) v‖ := real_inner_le_norm _ _

/-- For a symmetric continuous linear operator $T$ on a real inner product space, every nonzero
vector $v$ whose iterates $T^N v$ converge to $0$ satisfies $\|T v\| < \|v\|$. -/
theorem norm_apply_lt_of_isSymmetric_tendsto_pow_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {v : H} (hv : v ≠ 0)
    (hlim : Tendsto (fun N : ℕ ↦ (T ^ N) v) atTop (nhds 0)) :
    ‖T v‖ < ‖v‖ := by
  by_contra! hge
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hstep : ∀ k : ℕ, ‖(T ^ k) v‖ ≤ ‖(T ^ (k + 1)) v‖ ∧ 0 < ‖(T ^ k) v‖ := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, zero_add, pow_one]
      exact ⟨hge, hv_pos⟩
    | succ k ih =>
      have hk1_pos : 0 < ‖(T ^ (k + 1)) v‖ := lt_of_lt_of_le ih.2 ih.1
      refine ⟨le_of_mul_le_mul_right ?_ ih.2, hk1_pos⟩
      calc
        ‖(T ^ (k + 1)) v‖ * ‖(T ^ k) v‖ ≤ ‖(T ^ (k + 1)) v‖ * ‖(T ^ (k + 1)) v‖ :=
          mul_le_mul_of_nonneg_left ih.1 hk1_pos.le
        _ = ‖(T ^ (k + 1)) v‖ ^ 2 := (sq _).symm
        _ ≤ ‖(T ^ k) v‖ * ‖(T ^ (k + 2)) v‖ := norm_pow_succ_sq_le_of_isSymmetric T hT v k
        _ = ‖(T ^ (k + 2)) v‖ * ‖(T ^ k) v‖ := mul_comm _ _
  have hmono : ∀ N : ℕ, ‖v‖ ≤ ‖(T ^ N) v‖ := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => exact ih.trans (hstep N).1
  have hnorm_lim : Tendsto (fun N : ℕ ↦ ‖(T ^ N) v‖) atTop (nhds 0) := by
    simpa only [norm_zero] using hlim.norm
  exact hv_pos.not_ge (ge_of_tendsto' hnorm_lim hmono)

/-- If $T$ is a symmetric continuous linear operator on a real inner product space whose iterates
$T^N v$ converge to $0$ for all $v$ in a dense subset $D$, then $\|T\| \le 1$. -/
theorem opNorm_le_one_of_isSymmetric_tendsto_pow_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H)
    (hT : (T : H →ₗ[ℝ] H).IsSymmetric) {D : Set H} (hD : Dense D)
    (hlim : ∀ v ∈ D, Tendsto (fun N : ℕ ↦ (T ^ N) v) atTop (nhds 0)) :
    ‖T‖ ≤ 1 := by
  have hD_le : D ⊆ {x : H | ‖T x‖ ≤ ‖x‖} := fun v hv ↦ by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (norm_apply_lt_of_isSymmetric_tendsto_pow_zero T hT hv0 (hlim v hv)).le
  have hall : closure D ⊆ {x : H | ‖T x‖ ≤ ‖x‖} :=
    closure_minimal hD_le (isClosed_le (continuous_norm.comp T.continuous) continuous_norm)
  refine T.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul]
  exact hall (by rw [hD.closure_eq]; exact mem_univ x)

/-- If $T$ is a bounded self-adjoint operator on a real Hilbert space $H$ whose iterates $T^N v$
converge to $0$ for every $v$ in a dense subset $D \subseteq H$, then $\|T\| \le 1$. -/
theorem opNorm_le_one_of_isSelfAdjoint_tendsto_pow_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (T : H →L[ℝ] H)
    (hT : IsSelfAdjoint T) {D : Set H} (hD : Dense D)
    (hlim : ∀ v ∈ D, Tendsto (fun N : ℕ ↦ (T ^ N) v) atTop (nhds 0)) :
    ‖T‖ ≤ 1 :=
  opNorm_le_one_of_isSymmetric_tendsto_pow_zero T hT.isSymmetric hD hlim

/-- Rescaled invariant-subspace contraction bound: if $T$ is a bounded self-adjoint operator on a
real Hilbert space $H$, $W \le H$ is a closed $T$-invariant subspace, $\lambda > 0$, and
$\lambda^N T^N v \to 0$ for all $v$ in a dense subset $D_W \subseteq W$, then $\|T w\| \le
\lambda^{-1} \|w\|$ for all $w \in W$ and $\|T|_W\| \le \lambda^{-1}$. -/
theorem norm_restrict_le_inv_of_isSelfAdjoint_tendsto {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hT : IsSelfAdjoint T) (W : Submodule ℝ H)
    (hW_closed : IsClosed (W : Set H)) (hTW : ∀ w ∈ W, T w ∈ W)
    {lam : ℝ} (hlam : 0 < lam) {D_W : Set W} (hDW : Dense D_W)
    (hlim : ∀ v ∈ D_W, Tendsto (fun N : ℕ ↦ (lam ^ N) • (T ^ N) (v : H)) atTop (nhds 0)) :
    (∀ w ∈ W, ‖T w‖ ≤ lam⁻¹ * ‖w‖) ∧ ‖T.restrict hTW‖ ≤ lam⁻¹ := by
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let S : W →L[ℝ] W := lam • T.restrict hTW
  have hS_symm : (S : W →ₗ[ℝ] W).IsSymmetric := fun x y ↦ by
    change ⟪lam • T (x : H), (y : H)⟫_ℝ = ⟪(x : H), lam • T (y : H)⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right, hT.isSymmetric.apply_clm (x : H) (y : H)]
  have hS_pow : ∀ (v : W) (N : ℕ), ((S ^ N) v : H) = (lam ^ N) • (T ^ N) (v : H) := fun v N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep : ((S ^ (N + 1)) v : H) = lam • T (((S ^ N) v : H)) := by rw [pow_succ']; rfl
      have hstepT : (T ^ (N + 1)) (v : H) = T ((T ^ N) (v : H)) := by rw [pow_succ']; rfl
      rw [hstep, ih, map_smul, smul_smul, mul_comm lam (lam ^ N), ← pow_succ, hstepT]
  have hS_lim : ∀ v ∈ D_W, Tendsto (fun N : ℕ ↦ (S ^ N) v) atTop (nhds 0) := fun v hv ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun N : ℕ ↦ ‖(S ^ N) v‖) = fun N : ℕ ↦ ‖(lam ^ N) • (T ^ N) (v : H)‖ := by
      ext N; rw [← Submodule.norm_coe, hS_pow v N]
    rw [hnorm]
    exact tendsto_zero_iff_norm_tendsto_zero.mp (hlim v hv)
  have hS_norm : ‖S‖ ≤ 1 :=
    opNorm_le_one_of_isSelfAdjoint_tendsto_pow_zero S hS_symm.isSelfAdjoint hDW hS_lim
  have hpw : ∀ w : W, ‖T.restrict hTW w‖ ≤ lam⁻¹ * ‖w‖ := fun w ↦ by
    have hSw : ‖S w‖ ≤ ‖w‖ := by
      simpa only [one_mul] using (S.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg w))
    rw [show S w = lam • T.restrict hTW w from rfl, norm_smul,
      Real.norm_of_nonneg hlam.le] at hSw
    exact (le_inv_mul_iff₀ hlam).mpr hSw
  exact ⟨fun w hw ↦ hpw ⟨w, hw⟩,
    (T.restrict hTW).opNorm_le_bound (inv_nonneg.mpr hlam.le) hpw⟩

end SpectralContraction

/-! ### 2. Measure Spaces $L^1(V)$, $L^2(V, \mu)$, and $L^2(V, \mu)^*$ -/

section MeasureSpaces

/-- The discrete measure space $L^1(V) = \ell^1(V; \mathbb{R})$ with norm
$\|\nu\| = \sum_{v \in V} |\nu(v)|$. -/
abbrev MeasureL1 (V : Type*) : Type _ := lp (fun _ : V ↦ ℝ) 1

/-- Every $\nu \in L^1(V)$ has summable absolute values $\sum_{v \in V} |\nu(v)| < \infty$. -/
theorem measureL1_summable_abs {V : Type*} (ν : MeasureL1 V) :
    Summable (fun v : V ↦ |ν v|) :=
  ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp ν.2).congr fun _ ↦ by
    simp [Real.norm_eq_abs]

/-- Every $\nu \in L^1(V)$ is summable over $V$. -/
theorem measureL1_summable {V : Type*} (ν : MeasureL1 V) :
    Summable (fun v : V ↦ ν v) :=
  (measureL1_summable_abs ν).of_abs

/-- The norm on `MeasureL1 V` equals $\sum_{v \in V} |\nu(v)|$. -/
theorem measureL1_norm_eq_tsum {V : Type*} (ν : MeasureL1 V) :
    ‖ν‖ = ∑' v : V, |ν v| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) ν]
  simp [Real.norm_eq_abs]

/-- Construct an element of `MeasureL1 V` from $\nu : V \to \mathbb{R}$ with
$\sum_{v \in V} |\nu(v)| < \infty$. -/
noncomputable def measureL1OfFun {V : Type*} (ν : V → ℝ)
    (hν : Summable (fun v : V ↦ |ν v|)) : MeasureL1 V :=
  ⟨ν, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mpr
    (hν.congr fun _ ↦ by simp [Real.norm_eq_abs])⟩

lemma measureL1OfFun_def {V : Type*} (ν : V → ℝ) (hν : Summable (fun v : V ↦ |ν v|)) :
    (measureL1OfFun ν hν : V → ℝ) = ν := by rfl

@[simp, grind =]
lemma measureL1OfFun_apply {V : Type*} (ν : V → ℝ) (hν : Summable (fun v : V ↦ |ν v|)) (v : V) :
    measureL1OfFun ν hν v = ν v := by rfl

/-- Linear embedding of finitely supported signed measures `V →₀ ℝ` into `MeasureL1 V`. -/
noncomputable def finsuppToMeasureL1 (V : Type*) : (V →₀ ℝ) →ₗ[ℝ] MeasureL1 V where
  toFun φ := measureL1OfFun φ <|
    summable_of_ne_finset_zero (s := φ.support) fun v hv ↦ by
      rw [Finsupp.notMem_support_iff.mp hv, abs_zero]
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

@[simp, grind =]
lemma finsuppToMeasureL1_apply {V : Type*} (φ : V →₀ ℝ) (v : V) :
    finsuppToMeasureL1 V φ v = φ v := by rfl

/-- The weighted function space $L^2(V, \mu)$ of functions $f : V \to \mathbb{R}$ with inner
product $\langle f_1, f_2 \rangle = \sum_{v \in V} \mu(v) f_1(v) f_2(v)$. -/
abbrev FuncL2 {V : Type*} (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) : Type _ :=
  SimpleGraph.WeightedL2 (fun v ↦ Real.sqrt (μ v)) (fun v ↦ Real.sqrt_pos.mpr (hμ v))

/-- The dual weighted measure space $L^2(V, \mu)^*$ of measures $\nu : V \to \mathbb{R}$ with
inner product $\langle \nu_1, \nu_2 \rangle = \sum_{v \in V} \nu_1(v) \nu_2(v) / \mu(v)$. -/
abbrev DualMeasureL2 {V : Type*} (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) : Type _ :=
  SimpleGraph.WeightedL2 (fun v ↦ (Real.sqrt (μ v))⁻¹)
    (fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ v)))

variable {V : Type*} {μ : V → ℝ} {hμ : ∀ v, 0 < μ v}

/-- Canonical linear embedding of finitely supported signed measures `V →₀ ℝ` into
`DualMeasureL2 μ hμ`. -/
noncomputable abbrev finsuppToDualMeasureL2 (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) :
    (V →₀ ℝ) →ₗ[ℝ] DualMeasureL2 μ hμ :=
  SimpleGraph.finsuppToWeightedL2 (fun v ↦ (Real.sqrt (μ v))⁻¹)
    (fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ v)))

/-- The inner product on `FuncL2 μ hμ` equals $\sum_{v \in V} \mu(v) f_1(v) f_2(v)$. -/
theorem funcL2_inner_eq_tsum (f₁ f₂ : FuncL2 μ hμ) :
    ⟪f₁, f₂⟫_ℝ = ∑' v : V, μ v * f₁ v * f₂ v := by
  rw [SimpleGraph.weightedL2_inner_eq_tsum]
  exact tsum_congr fun v ↦ by rw [Real.sq_sqrt (hμ v).le]

/-- The squared norm on `FuncL2 μ hμ` equals $\sum_{v \in V} \mu(v) f(v)^2$. -/
theorem funcL2_norm_sq_eq_tsum (f : FuncL2 μ hμ) :
    ‖f‖ ^ 2 = ∑' v : V, μ v * (f v) ^ 2 := by
  rw [SimpleGraph.weightedL2_norm_sq_eq_tsum]
  exact tsum_congr fun v ↦ by rw [Real.sq_sqrt (hμ v).le]

/-- Every $\nu \in L^2(V, \mu)^*$ satisfies $\sum_{v \in V} \nu(v)^2 / \mu(v) < \infty$. -/
theorem dualMeasureL2_summable_sq_div (ν : DualMeasureL2 μ hμ) :
    Summable (fun v : V ↦ (ν v) ^ 2 / μ v) :=
  (SimpleGraph.weightedL2_summable_sq_mul_sq ν).congr fun v ↦ by
    rw [inv_pow, Real.sq_sqrt (hμ v).le, inv_mul_eq_div]

/-- Construct an element of `DualMeasureL2 μ hμ` from $\nu : V \to \mathbb{R}$ with
$\sum_{v \in V} \nu(v)^2 / \mu(v) < \infty$. -/
noncomputable def dualMeasureL2OfFun (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (ν : V → ℝ)
    (hν : Summable (fun v : V ↦ (ν v) ^ 2 / μ v)) : DualMeasureL2 μ hμ :=
  SimpleGraph.weightedL2OfFun (fun v ↦ (Real.sqrt (μ v))⁻¹)
    (fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ v))) ν
    (hν.congr fun v ↦ by rw [inv_pow, Real.sq_sqrt (hμ v).le, inv_mul_eq_div])

lemma dualMeasureL2OfFun_def (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (ν : V → ℝ)
    (hν : Summable (fun v : V ↦ (ν v) ^ 2 / μ v)) :
    dualMeasureL2OfFun μ hμ ν hν =
      SimpleGraph.weightedL2OfFun (fun v ↦ (Real.sqrt (μ v))⁻¹)
        (fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ v))) ν
        (hν.congr fun v ↦ by rw [inv_pow, Real.sq_sqrt (hμ v).le, inv_mul_eq_div]) := by rfl

@[simp, grind =]
lemma dualMeasureL2OfFun_apply (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (ν : V → ℝ)
    (hν : Summable (fun v : V ↦ (ν v) ^ 2 / μ v)) (v : V) :
    dualMeasureL2OfFun μ hμ ν hν v = ν v := by
  exact SimpleGraph.weightedL2OfFun_apply _ _ _ _ v

/-- The inner product on `DualMeasureL2 μ hμ` equals
$\sum_{v \in V} \nu_1(v) \nu_2(v) / \mu(v)$. -/
theorem dualMeasureL2_inner_eq_tsum (ν₁ ν₂ : DualMeasureL2 μ hμ) :
    ⟪ν₁, ν₂⟫_ℝ = ∑' v : V, ν₁ v * ν₂ v / μ v := by
  rw [SimpleGraph.weightedL2_inner_eq_tsum]
  exact tsum_congr fun v ↦ by rw [inv_pow, Real.sq_sqrt (hμ v).le]; ring

/-- The squared norm on `DualMeasureL2 μ hμ` equals $\sum_{v \in V} \nu(v)^2 / \mu(v)$. -/
theorem dualMeasureL2_norm_sq_eq_tsum (ν : DualMeasureL2 μ hμ) :
    ‖ν‖ ^ 2 = ∑' v : V, (ν v) ^ 2 / μ v := by
  rw [← real_inner_self_eq_norm_sq, dualMeasureL2_inner_eq_tsum]
  exact tsum_congr fun _ ↦ by rw [sq]

/-- The canonical Riesz linear isometry equivalence $L^2(V, \mu) \simeq_{\mathrm{li}} L^2(V, \mu)^*$
sending $f \mapsto \mu \cdot f$, with inverse $\nu \mapsto \nu / \mu$. -/
noncomputable def funcToDualMeasureL2 (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) :
    FuncL2 μ hμ ≃ₗᵢ[ℝ] DualMeasureL2 μ hμ :=
  (SimpleGraph.weightedL2Equiv (fun v ↦ Real.sqrt (μ v))
    (fun v ↦ Real.sqrt_pos.mpr (hμ v))).trans
    (SimpleGraph.weightedL2Equiv (fun v ↦ (Real.sqrt (μ v))⁻¹)
      (fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ v)))).symm

lemma funcToDualMeasureL2_def (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) :
    funcToDualMeasureL2 μ hμ =
      (SimpleGraph.weightedL2Equiv (fun v ↦ Real.sqrt (μ v))
        (fun v ↦ Real.sqrt_pos.mpr (hμ v))).trans
        (SimpleGraph.weightedL2Equiv (fun v ↦ (Real.sqrt (μ v))⁻¹)
          (fun v ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ v)))).symm := by rfl

@[simp, grind =]
lemma funcToDualMeasureL2_apply (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (f : FuncL2 μ hμ) (v : V) :
    funcToDualMeasureL2 μ hμ f v = μ v * f v := by
  simp only [funcToDualMeasureL2_def, LinearIsometryEquiv.trans_apply,
    SimpleGraph.weightedL2Equiv_symm_apply, SimpleGraph.weightedL2Equiv_apply, div_inv_eq_mul]
  rw [mul_right_comm, ← sq, Real.sq_sqrt (hμ v).le]

@[simp, grind =]
lemma funcToDualMeasureL2_symm_apply (μ : V → ℝ) (hμ : ∀ v, 0 < μ v)
    (ν : DualMeasureL2 μ hμ) (v : V) :
    (funcToDualMeasureL2 μ hμ).symm ν v = ν v / μ v := by
  simp only [funcToDualMeasureL2_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.trans_apply,
    SimpleGraph.weightedL2Equiv_symm_apply, SimpleGraph.weightedL2Equiv_apply]
  rw [inv_mul_eq_div, div_div, ← sq, Real.sq_sqrt (hμ v).le]

/-- The positive unit-norm point-mass measure $1_v \in L^2(V, \mu)^*$ supported on $v \in V$,
taking value $\sqrt{\mu(v)}$ at $v$ and $0$ elsewhere. -/
noncomputable def unitPointMeasure (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (v : V) :
    DualMeasureL2 μ hμ :=
  SimpleGraph.finsuppToWeightedL2 (fun x ↦ (Real.sqrt (μ x))⁻¹)
    (fun x ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ x)))
    (Finsupp.single v (Real.sqrt (μ v)))

lemma unitPointMeasure_def (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (v : V) :
    unitPointMeasure μ hμ v =
      SimpleGraph.finsuppToWeightedL2 (fun x ↦ (Real.sqrt (μ x))⁻¹)
        (fun x ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hμ x)))
        (Finsupp.single v (Real.sqrt (μ v))) := by rfl

@[simp, grind =]
lemma unitPointMeasure_apply_self (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (v : V) :
    unitPointMeasure μ hμ v v = Real.sqrt (μ v) := by simp [unitPointMeasure_def]

lemma unitPointMeasure_apply_of_ne (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) {v v' : V} (h : v' ≠ v) :
    unitPointMeasure μ hμ v v' = 0 := by
  rw [unitPointMeasure_def, SimpleGraph.finsuppToWeightedL2_apply, Finsupp.single_eq_of_ne h]

@[grind =]
lemma unitPointMeasure_apply (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (v v' : V) [Decidable (v' = v)] :
    unitPointMeasure μ hμ v v' = if v' = v then Real.sqrt (μ v) else 0 := by
  split_ifs with h
  · subst h; simp
  · exact unitPointMeasure_apply_of_ne μ hμ h

/-- Inner product of `unitPointMeasure μ hμ v` with $\nu \in L^2(V, \mu)^*$. -/
@[simp, grind =]
lemma inner_unitPointMeasure_left (v : V) (ν : DualMeasureL2 μ hμ) :
    ⟪unitPointMeasure μ hμ v, ν⟫_ℝ = ν v / Real.sqrt (μ v) := by
  have hs0 : Real.sqrt (μ v) ≠ 0 := (Real.sqrt_pos.mpr (hμ v)).ne'
  rw [unitPointMeasure_def, SimpleGraph.inner_finsuppToWeightedL2_eq_sum,
    Finsupp.support_single v hs0, Finset.sum_singleton, Finsupp.single_eq_same]
  field_simp [hs0]

/-- The family `unitPointMeasure μ hμ` is orthonormal in `DualMeasureL2 μ hμ`. -/
theorem orthonormal_unitPointMeasure (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) :
    Orthonormal ℝ (unitPointMeasure μ hμ) := by
  classical
  rw [orthonormal_iff_ite]
  intro v v'
  rw [inner_unitPointMeasure_left]
  split_ifs with h
  · subst h; rw [unitPointMeasure_apply_self, div_self (Real.sqrt_pos.mpr (hμ v)).ne']
  · rw [unitPointMeasure_apply_of_ne μ hμ h, zero_div]

@[simp, grind =]
lemma norm_unitPointMeasure (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (v : V) :
    ‖unitPointMeasure μ hμ v‖ = 1 :=
  (orthonormal_unitPointMeasure μ hμ).1 v

/-- The canonical Hilbert basis of `DualMeasureL2 μ hμ` formed by the positive unit point-mass
measures `unitPointMeasure μ hμ`. -/
noncomputable def unitPointMeasureBasis (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) :
    HilbertBasis V ℝ (DualMeasureL2 μ hμ) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_unitPointMeasure μ hμ) <| by
    rw [Submodule.eq_bot_iff]
    intro ν hν
    ext v
    have hv : ⟪unitPointMeasure μ hμ v, ν⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hν _ (Submodule.subset_span ⟨v, rfl⟩)
    rw [inner_unitPointMeasure_left, div_eq_zero_iff] at hv
    simp only [SimpleGraph.weightedL2_apply_zero]
    exact hv.resolve_right (Real.sqrt_pos.mpr (hμ v)).ne'

@[simp, grind =]
lemma coe_unitPointMeasureBasis (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) :
    ⇑(unitPointMeasureBasis μ hμ) = unitPointMeasure μ hμ := by
  exact HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- When $\sum_{v \in V} \mu(v) = 1$, every $\nu \in L^2(V, \mu)^*$ belongs to $L^1(V)$ with
$\sum_{v \in V} |\nu(v)| \le \|\nu\|$. -/
theorem dualMeasureL2_summable_abs_of_hasSum_one (hμ_sum : HasSum μ 1)
    (ν : DualMeasureL2 μ hμ) :
    Summable (fun v : V ↦ |ν v|) ∧ (∑' v : V, |ν v|) ≤ ‖ν‖ := by
  have hsumm : Summable (fun v : V ↦ |ν v|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun v ↦ ?_)
      (((dualMeasureL2_summable_sq_div ν).add hμ_sum.summable).div_const 2)
    have hsq : 0 ≤ (|ν v| / Real.sqrt (μ v) - Real.sqrt (μ v)) ^ 2 := sq_nonneg _
    have hs_ne : Real.sqrt (μ v) ≠ 0 := (Real.sqrt_pos.mpr (hμ v)).ne'
    have h1 : (|ν v| / Real.sqrt (μ v)) ^ 2 = (ν v) ^ 2 / μ v := by
      rw [div_pow, sq_abs, Real.sq_sqrt (hμ v).le]
    have h2 : (|ν v| / Real.sqrt (μ v)) * Real.sqrt (μ v) = |ν v| := div_mul_cancel₀ _ hs_ne
    have h3 : (Real.sqrt (μ v)) ^ 2 = μ v := Real.sq_sqrt (hμ v).le
    nlinarith
  refine ⟨hsumm, Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) fun s ↦ ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun v ↦ |ν v| / Real.sqrt (μ v)) (fun v ↦ Real.sqrt (μ v))
  have hlhs : ∑ v ∈ s, (|ν v| / Real.sqrt (μ v)) * Real.sqrt (μ v) = ∑ v ∈ s, |ν v| :=
    Finset.sum_congr rfl fun v _ ↦ div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hμ v)).ne'
  have hr1 : ∑ v ∈ s, (|ν v| / Real.sqrt (μ v)) ^ 2 ≤ ‖ν‖ ^ 2 := by
    have heq : ∑ v ∈ s, (|ν v| / Real.sqrt (μ v)) ^ 2 = ∑ v ∈ s, (ν v) ^ 2 / μ v :=
      Finset.sum_congr rfl fun v _ ↦ by rw [div_pow, sq_abs, Real.sq_sqrt (hμ v).le]
    rw [heq, dualMeasureL2_norm_sq_eq_tsum]
    exact (dualMeasureL2_summable_sq_div ν).sum_le_tsum s fun v _ ↦
      div_nonneg (sq_nonneg _) (hμ v).le
  have hr2 : ∑ v ∈ s, (Real.sqrt (μ v)) ^ 2 ≤ 1 := by
    have heq : ∑ v ∈ s, (Real.sqrt (μ v)) ^ 2 = ∑ v ∈ s, μ v :=
      Finset.sum_congr rfl fun v _ ↦ Real.sq_sqrt (hμ v).le
    rw [heq, ← hμ_sum.tsum_eq]
    exact hμ_sum.summable.sum_le_tsum s fun v _ ↦ (hμ v).le
  rw [hlhs] at hcs
  have hsq_le : (∑ v ∈ s, |ν v|) ^ 2 ≤ ‖ν‖ ^ 2 :=
    hcs.trans ((mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sq_nonneg _)).trans_eq (mul_one _))
  exact le_of_sq_le_sq hsq_le (norm_nonneg ν)

/-- Continuous linear contraction embedding $L^2(V, \mu)^* \hookrightarrow L^1(V)$ when $\mu$ is a
probability measure ($\sum_{v \in V} \mu(v) = 1$). -/
noncomputable def dualMeasureL2ToL1CLM (μ : V → ℝ) (hμ : ∀ v, 0 < μ v)
    (hμ_sum : HasSum μ 1) : DualMeasureL2 μ hμ →L[ℝ] MeasureL1 V :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦ measureL1OfFun ν (dualMeasureL2_summable_abs_of_hasSum_one hμ_sum ν).1
      map_add' := fun _ _ ↦ by ext v; simp
      map_smul' := fun _ _ ↦ by ext v; simp }
    1 fun (ν : DualMeasureL2 μ hμ) ↦ by
      change ‖measureL1OfFun ν (dualMeasureL2_summable_abs_of_hasSum_one hμ_sum ν).1‖ ≤ 1 * ‖ν‖
      rw [one_mul, measureL1_norm_eq_tsum]
      exact (dualMeasureL2_summable_abs_of_hasSum_one hμ_sum ν).2

@[simp, grind =]
lemma dualMeasureL2ToL1CLM_apply (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (hμ_sum : HasSum μ 1)
    (ν : DualMeasureL2 μ hμ) (v : V) :
    dualMeasureL2ToL1CLM μ hμ hμ_sum ν v = ν v := by rfl

lemma dualMeasureL2ToL1CLM_def (μ : V → ℝ) (hμ : ∀ v, 0 < μ v) (hμ_sum : HasSum μ 1)
    (ν : DualMeasureL2 μ hμ) :
    (dualMeasureL2ToL1CLM μ hμ hμ_sum ν : V → ℝ) = ν :=
  funext fun v ↦ dualMeasureL2ToL1CLM_apply μ hμ hμ_sum ν v

/-- The embedding `dualMeasureL2ToL1CLM` has operator norm at most $1$. -/
theorem opNorm_dualMeasureL2ToL1CLM_le_one (μ : V → ℝ) (hμ : ∀ v, 0 < μ v)
    (hμ_sum : HasSum μ 1) : ‖dualMeasureL2ToL1CLM μ hμ hμ_sum‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end MeasureSpaces

/-! ### 3. Density of Finitely Supported Vectors in Closed Finite-Codimension Subspaces -/

section FiniteCodimensionDensity

/-- In any weighted $\ell^2$ space `SimpleGraph.WeightedL2 ω hω`, if $W$ is a **closed** linear
subspace of finite codimension, then the finitely supported elements lying in $W$ are dense in
$W$. -/
theorem dense_finsupp_inter_of_isClosed_finite_codim {V : Type*} (ω : V → ℝ) (hω : ∀ v, 0 < ω v)
    (W : Submodule ℝ (SimpleGraph.WeightedL2 ω hω))
    (hW : IsClosed (W : Set (SimpleGraph.WeightedL2 ω hω)))
    [Module.Finite ℝ (SimpleGraph.WeightedL2 ω hω ⧸ W)] :
    closure ((W : Set (SimpleGraph.WeightedL2 ω hω)) ∩
      Set.range (SimpleGraph.finsuppToWeightedL2 ω hω)) =
        (W : Set (SimpleGraph.WeightedL2 ω hω)) := by
  let E := SimpleGraph.WeightedL2 ω hω
  let F : Submodule ℝ E := LinearMap.range (SimpleGraph.finsuppToWeightedL2 ω hω)
  have : CompleteSpace W := hW.completeSpace_coe
  have : CompleteSpace ↥Wᗮ := (Submodule.isClosed_orthogonal W).completeSpace_coe
  have : Module.Finite ℝ ↥Wᗮ := Module.Finite.equiv W.quotientEquivOrthogonal.toLinearEquiv
  let q : E →L[ℝ] ↥Wᗮ :=
    Wᗮ.starProjection.codRestrict Wᗮ fun x ↦ Submodule.starProjection_apply_mem Wᗮ x
  have hq_surj : Function.Surjective q := fun z ↦ ⟨(z : E), Subtype.ext <|
    Submodule.eq_starProjection_of_mem_orthogonal z.2 (by simp)⟩
  have hq_ker : ∀ x : E, q x = 0 ↔ x ∈ W := fun x ↦ by
    rw [Subtype.ext_iff]
    change Wᗮ.starProjection x = 0 ↔ x ∈ W
    rw [W.starProjection_orthogonal_val, sub_eq_zero]
    exact ⟨fun hx ↦ hx ▸ Submodule.starProjection_apply_mem W x,
      fun hx ↦ (Submodule.eq_starProjection_of_mem_orthogonal hx (by simp)).symm⟩
  let S : Submodule ℝ ↥Wᗮ := F.map q.toLinearMap
  have hS_dense : Dense (S : Set ↥Wᗮ) := by
    rw [Submodule.map_coe]
    exact hq_surj.denseRange.dense_image q.continuous
      (SimpleGraph.dense_finsuppToWeightedL2_range ω hω)
  have hS_top : S = ⊤ := by
    rw [← Submodule.coe_eq_univ, ← S.isClosed_of_finiteDimensional.closure_eq,
      hS_dense.closure_eq]
  let b := Module.finBasis ℝ ↥Wᗮ
  have hb : ∀ i, ∃ f : E, f ∈ F ∧ q f = b i := fun i ↦
    Submodule.mem_map.mp (show b i ∈ S from hS_top ▸ Submodule.mem_top)
  let R_F : ↥Wᗮ →ₗ[ℝ] F :=
    b.constr ℝ fun i ↦ (⟨Classical.choose (hb i), (Classical.choose_spec (hb i)).1⟩ : F)
  let R₀ : ↥Wᗮ →ₗ[ℝ] E := F.subtype.comp R_F
  have hqR₀ : ∀ z : ↥Wᗮ, q (R₀ z) = z := by
    have heq : q.toLinearMap.comp R₀ = LinearMap.id := b.ext fun i ↦ by
      change q (F.subtype (R_F (b i))) = b i
      rw [b.constr_basis]
      exact (Classical.choose_spec (hb i)).2
    exact fun z ↦ LinearMap.congr_fun heq z
  let g : E → E := fun x ↦ x - R₀ (q x)
  have hg_cont : Continuous g :=
    continuous_id.sub (R₀.continuous_of_finiteDimensional.comp q.continuous)
  have hg_F : g '' (F : Set E) ⊆ (W : Set E) ∩ (F : Set E) := by
    rintro _ ⟨f, hf, rfl⟩
    refine ⟨(hq_ker (f - R₀ (q f))).mp ?_, F.sub_mem hf (R_F (q f)).2⟩
    rw [map_sub, hqR₀, sub_self]
  refine Subset.antisymm (closure_minimal inter_subset_left hW) fun w hw ↦ ?_
  have hw_im : w ∈ g '' closure (F : Set E) := ⟨w, by
    rw [(SimpleGraph.dense_finsuppToWeightedL2_range ω hω).closure_eq]; exact mem_univ w, by
    simp only [g, (hq_ker w).mpr hw, map_zero, sub_zero]⟩
  exact ((image_closure_subset_closure_image hg_cont).trans (closure_mono hg_F)) hw_im

/-- Subspace-topology formulation of `dense_finsupp_inter_of_isClosed_finite_codim`: for a closed
finite-codimension subspace $W \le \ell^2_\omega(V)$, the subtype of finitely supported elements in
$W$ is dense in $W$. -/
theorem dense_subtype_finsupp_of_isClosed_finite_codim {V : Type*} (ω : V → ℝ) (hω : ∀ v, 0 < ω v)
    (W : Submodule ℝ (SimpleGraph.WeightedL2 ω hω))
    (hW : IsClosed (W : Set (SimpleGraph.WeightedL2 ω hω)))
    [Module.Finite ℝ (SimpleGraph.WeightedL2 ω hω ⧸ W)] :
    Dense {w : W | (w : SimpleGraph.WeightedL2 ω hω) ∈
      Set.range (SimpleGraph.finsuppToWeightedL2 ω hω)} := by
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro w₀
  have hw₀ : (w₀ : SimpleGraph.WeightedL2 ω hω) ∈
      closure ((W : Set (SimpleGraph.WeightedL2 ω hω)) ∩
        Set.range (SimpleGraph.finsuppToWeightedL2 ω hω)) := by
    rw [dense_finsupp_inter_of_isClosed_finite_codim ω hω W hW]
    exact w₀.2
  refine closure_mono ?_ hw₀
  rintro x ⟨hxW, hxF⟩
  exact ⟨⟨x, hxW⟩, hxF, rfl⟩

/-- Whenever $V$ is infinite, there exists an unclosed linear subspace $W \le \ell^2_\omega(V)$ of
codimension $1$ whose finitely supported elements are **not** dense in $W$, showing that the
closedness hypothesis in `dense_finsupp_inter_of_isClosed_finite_codim` cannot be omitted. -/
theorem exists_finite_codim_not_dense_finsupp_inter {V : Type*} [Infinite V]
    (ω : V → ℝ) (hω : ∀ v, 0 < ω v) :
    ∃ W : Submodule ℝ (SimpleGraph.WeightedL2 ω hω),
      Module.Finite ℝ (SimpleGraph.WeightedL2 ω hω ⧸ W) ∧
      Module.finrank ℝ (SimpleGraph.WeightedL2 ω hω ⧸ W) = 1 ∧
      ¬ Dense {w : W | (w : SimpleGraph.WeightedL2 ω hω) ∈
        Set.range (SimpleGraph.finsuppToWeightedL2 ω hω)} ∧
      ¬ ((W : Set (SimpleGraph.WeightedL2 ω hω)) ⊆
        closure ((W : Set (SimpleGraph.WeightedL2 ω hω)) ∩
          Set.range (SimpleGraph.finsuppToWeightedL2 ω hω))) := by
  classical
  let E := SimpleGraph.WeightedL2 ω hω
  let F : Submodule ℝ E := LinearMap.range (SimpleGraph.finsuppToWeightedL2 ω hω)
  let seq : ℕ ↪ V := Infinite.natEmbedding V
  let uFun : V → ℝ := Function.extend seq (fun n : ℕ ↦ ((2 : ℝ) ^ n * ω (seq n))⁻¹) 0
  have huFun_seq : ∀ n : ℕ, uFun (seq n) = ((2 : ℝ) ^ n * ω (seq n))⁻¹ := fun n ↦
    seq.injective.extend_apply _ _ n
  have huFun_summ : Summable (fun v : V ↦ (ω v) ^ 2 * (uFun v) ^ 2) := by
    have hgeom : Summable (fun n : ℕ ↦ ((1 / 4 : ℝ)) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine summable_of_sum_le (c := ∑' n : ℕ, ((1 / 4 : ℝ)) ^ n)
      (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun s ↦ ?_
    let t : Finset ℕ := s.preimage seq seq.injective.injOn
    have hsub_ts : t.image seq ⊆ s := fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨n, hn, rfl⟩
      exact Finset.mem_preimage.mp hn
    have hsum_eq : ∑ v ∈ s, (ω v) ^ 2 * (uFun v) ^ 2 =
        ∑ v ∈ t.image seq, (ω v) ^ 2 * (uFun v) ^ 2 := by
      refine (Finset.sum_subset hsub_ts fun v hvs hvt ↦ ?_).symm
      have hv_not : ¬ ∃ n : ℕ, seq n = v := fun ⟨n, hn⟩ ↦
        hvt (Finset.mem_image.mpr ⟨n, Finset.mem_preimage.mpr (hn ▸ hvs), hn⟩)
      have hu0 : uFun v = 0 := Function.extend_apply' _ _ _ hv_not
      rw [hu0, zero_pow two_ne_zero, mul_zero]
    have hterm : ∑ n ∈ t, (ω (seq n)) ^ 2 * (uFun (seq n)) ^ 2 =
        ∑ n ∈ t, ((1 / 4 : ℝ)) ^ n := Finset.sum_congr rfl fun n _ ↦ by
      have h1 : ω (seq n) * ((2 : ℝ) ^ n * ω (seq n))⁻¹ = ((2 : ℝ)⁻¹) ^ n := by
        rw [inv_pow]
        have hne : ω (seq n) ≠ 0 := (hω (seq n)).ne'
        have h2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
        field_simp [hne, h2ne]
      rw [huFun_seq n, ← mul_pow, h1, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    rw [hsum_eq, Finset.sum_image fun _ _ _ _ h ↦ seq.injective h, hterm]
    exact hgeom.sum_le_tsum t fun _ _ ↦ by positivity
  let u : E := SimpleGraph.weightedL2OfFun ω hω uFun huFun_summ
  have hu_seq : ∀ n : ℕ, u (seq n) = ((2 : ℝ) ^ n * ω (seq n))⁻¹ := fun n ↦ by
    rw [SimpleGraph.weightedL2OfFun_apply, huFun_seq]
  have hu_notMem : u ∉ F := by
    rintro ⟨φ, hφ⟩
    have hsub : Set.range seq ⊆ (φ.support : Set V) := by
      rintro _ ⟨n, rfl⟩
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      have hval : φ (seq n) = u (seq n) := by
        rw [← SimpleGraph.finsuppToWeightedL2_apply ω hω φ (seq n), hφ]
      rw [hval, hu_seq n]
      exact inv_ne_zero (mul_ne_zero (pow_ne_zero n two_ne_zero) (hω (seq n)).ne')
    exact (Set.infinite_range_of_injective seq.injective) (φ.support.finite_toSet.subset hsub)
  let eval0 : E →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x (seq 0)
      map_add' := fun x y ↦ SimpleGraph.weightedL2_apply_add x y (seq 0)
      map_smul' := fun c x ↦ SimpleGraph.weightedL2_apply_smul c x (seq 0) }
  obtain ⟨φ, hφ_ext, hφ_u⟩ :=
    LinearMap.exists_extend_of_notMem (eval0.comp F.subtype) hu_notMem (0 : ℝ)
  let W : Submodule ℝ E := LinearMap.ker φ
  have hφ_on_F : ∀ y ∈ F, φ y = y (seq 0) := fun y hy ↦
    congr_arg (fun f : F →ₗ[ℝ] ℝ ↦ f ⟨y, hy⟩) hφ_ext
  have hφ_surj : Function.Surjective φ := fun r ↦
    ⟨SimpleGraph.finsuppToWeightedL2 ω hω (Finsupp.single (seq 0) r), by
      rw [hφ_on_F _ ⟨Finsupp.single (seq 0) r, rfl⟩, SimpleGraph.finsuppToWeightedL2_apply,
        Finsupp.single_eq_same]⟩
  let equivQuot : (E ⧸ W) ≃ₗ[ℝ] ℝ := φ.quotKerEquivOfSurjective hφ_surj
  have huW : u ∈ (W : Set E) := hφ_u
  have hdist_ge : ∀ y ∈ (W : Set E) ∩ Set.range (SimpleGraph.finsuppToWeightedL2 ω hω),
      1 ≤ dist u y := by
    rintro y ⟨hyW, hyF⟩
    have hy0 : y (seq 0) = 0 := (hφ_on_F y hyF).symm.trans hyW
    rw [dist_eq_norm, ← (SimpleGraph.weightedL2Equiv ω hω).norm_map]
    have hlp :=
      lp.norm_apply_le_norm two_ne_zero (SimpleGraph.weightedL2Equiv ω hω (u - y)) (seq 0)
    rwa [SimpleGraph.weightedL2Equiv_apply, SimpleGraph.weightedL2_apply_sub,
      hu_seq 0, pow_zero, one_mul, hy0, sub_zero, mul_inv_cancel₀ (hω (seq 0)).ne',
      norm_one] at hlp
  refine ⟨W, Module.Finite.equiv equivQuot.symm, by
    rw [equivQuot.finrank_eq, Module.finrank_self], fun hdense ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨⟨y, hyW⟩, hyF, hdist⟩ :=
      Metric.mem_closure_iff.mp (hdense ⟨u, huW⟩) (1 / 2) (by norm_num)
    have hge := hdist_ge y ⟨hyW, hyF⟩
    have hlt : dist u y < 1 / 2 := hdist
    linarith
  · obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (hsub huW) (1 / 2) (by norm_num)
    linarith [hdist_ge y hy]

end FiniteCodimensionDensity

end Papers.arxiv_2408_06492
