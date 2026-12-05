module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingcheng Luo, Joshua Chen, Peng Chen, Omar
   Ghattas, "Gaussian mixture Taylor approximations of risk measures constrained by PDEs with
   Gaussian random field inputs", arXiv:2408.06615 (v1), https://arxiv.org/abs/2408.06615.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06615.DirectionDecomposition
public import Papers.arxiv_2408_06615.HilbertTaylorMoments
public import Papers.arxiv_2408_06615.MultivariateMixtureTV
public import Papers.arxiv_2408_06615.RiskErrorBounds
public import Papers.arxiv_2408_06615.TaylorMoments
public import Papers.arxiv_2408_06615.UnivariateConvergence

/-!
# End-to-End Synthesis for Gaussian Mixture Taylor Approximations

End-to-end theorems connecting constructive one-dimensional midpoint Gaussian mixture convergence
(`UnivariateConvergence`), Euclidean and separable Hilbert-space directional mixture decompositions
(`DirectionDecomposition`), dimension-independent and tensor-product multivariate total-variation
identities/bounds (`MultivariateMixtureTV`), analytic Taylor expectation formulas and
third-derivative truncation bounds (`TaylorMoments`, `HilbertTaylorMoments`), and expectation/CVaR
risk-measure error estimates (`RiskErrorBounds`) for `arXiv:2408.06615v1`.

## Main declarations

* `Papers.«arxiv-2408.06615».exists_dirDecompMixturePhi_unifGrid_probTvDist_le`,
  `Papers.«arxiv-2408.06615».exists_dirDecompMixturePsi_unifGrid_probTvDist_le`:
  constructive dimension-independent total-variation convergence of the explicit midpoint-grid
  directional Gaussian mixture along any unit white-noise direction $\|\varphi\| = 1$ or nonzero
  alignment direction $\psi \neq 0$.
* `Papers.«arxiv-2408.06615».exists_kleTensorMixture_unifGrid_probTvDist_le`:
  constructive total-variation convergence of the multi-direction Karhunen–Loève tensor-product
  Gaussian mixture `kleTensorMixture` for any number of orthonormal eigenmodes $r_K$.
* `Papers.«arxiv-2408.06615».probTvDist_hilbertDirDecomp_of_apply_eq`,
  `Papers.«arxiv-2408.06615».probTvDist_hilbertDirDecomp_eigenvector_eq`,
  `Papers.«arxiv-2408.06615».exists_hilbertDirDecomp_unifGrid_probTvDist_le`,
  `Papers.«arxiv-2408.06615».exists_hilbertDirDecomp_eigenvector_unifGrid_probTvDist_le`:
  infinite-dimensional separable Hilbert-space (`hilbertGaussian`) single-direction total-variation
  identities and constructive midpoint-grid convergence.
* `Papers.«arxiv-2408.06615».abs_integral_sub_quadMixtureMean_dirDecompPsi_le`,
  `Papers.«arxiv-2408.06615».abs_integral_sub_quadMixtureMean_hilbertDirDecomp_le`:
  end-to-end error bounds for the closed-form quadratic Gaussian mixture Taylor expectation
  estimator on both Euclidean and separable Hilbert spaces.
* `Papers.«arxiv-2408.06615».quadMixtureMean_dirDecompEigenvector_bound_reduction_ge`,
  `Papers.«arxiv-2408.06615».quadMixtureMean_hilbertDirDecompEigenvector_bound_reduction_ge`:
  end-to-end error-bound reduction along a unit Karhunen–Loève eigenvector $\varphi_1$ with
  eigenvalue $\lambda_1$ on both Euclidean and separable Hilbert spaces.
* `Papers.«arxiv-2408.06615».abs_rvExpectedShortfall_sub_quadMixtureTaylorCVaR_dirDecompPsi_le`,
  `Papers.«arxiv-2408.06615».abs_rvExpectedShortfall_sub_quadMixtureTaylorCVaR_hilbertDirDecomp_le`:
  end-to-end error bounds for the quadratic Gaussian mixture Taylor CVaR estimator at confidence
  level $\alpha \in (0, 1)$ on both Euclidean and separable Hilbert spaces.

## Source correspondence

* Constructive 1D + dimension-independent & multi-direction TV synthesis:
  `taylorgm_main.tex` `\label{thm:gm_1d}` (lines 607–616), `\label{thm:gm}` (lines 620–629), and
  multi-mode KLE proposition (lines 766–772, repaired with `≤`).
* Pre-asymptotic quadratic mixture Taylor expectation error & dominant KLE trace reduction:
  `taylorgm_main.tex` `\label{eq:mean_mix_bound}` and lines 810–838.
* Pre-asymptotic quadratic mixture Taylor CVaR error:
  `taylorgm_main.tex` `\label{eq:cvar_mix_bound}` (lines 842–857) combined with lines 171–177 and
  `\label{thm:gm}`.

## Formalization notes

See `Papers/arxiv-2408.06615/README.md` (`## Formalization Notes`) (multi-mode KLE tensor-product
bound `≤` vs `=` for $r_K \ge 2$).
-/

public section

noncomputable section

namespace Papers.arxiv_2408_06615

open Complex Convexity MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

section ConstructiveMultivariateConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constructive dimension-independent total-variation convergence along any unit white-noise
direction $\|\varphi\| = 1$: given $p \in (0, 1)$ and $\varepsilon > 0$, there exist $L > 0$ and
$N^* > 0$ such that for every $N \ge N^*$, the explicit $N$-component midpoint-grid directional
Gaussian mixture approximates $\mathcal{N}(\bar{m}, \mathcal{C})$ within total-variation distance
$\varepsilon$, uniformly over all ambient dimensions, means $\bar{m}$, and positive-definite
covariances $\mathcal{C}$. -/
theorem exists_dirDecompMixturePhi_unifGrid_probTvDist_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ N_star : ℕ, ∃ hN_pos : 0 < N_star, ∀ (N : ℕ) (hN : N_star ≤ N),
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
      ∀ (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}, C.PosDef →
        ∀ {φ : EuclideanSpace ℝ ι}, ‖φ‖ = 1 →
          probTvDist (multivariateGaussian mBar C)
            (dirDecompMixturePhi mBar C φ (unifGridWeights L N) (unifGridMean L N)
              (fun _ ↦ unifGridStdDev p N)) ≤ ε := by
  obtain ⟨L, hL, N_star, hN_pos, hN_tv⟩ := exists_unifGridMixture_probTvDist_le hp hε
  refine ⟨L, hL, N_star, hN_pos, fun N hN ↦ ?_⟩
  dsimp only
  intro mBar C hC φ hφ
  rw [probTvDist_dirDecompMixturePhi_eq mBar hC hφ]
  have hvar : (fun _ : Fin N ↦ (⟨(unifGridStdDev p N) ^ 2, sq_nonneg _⟩ : ℝ≥0)) =
      fun _ ↦ unifGridVar p N := funext fun _ ↦ (unifGridVar_def p N).symm
  rw [hvar, ← unifGridMixture_def]
  exact hN_tv N hN

/-- Constructive dimension-independent total-variation convergence in physical $(\psi)$-coordinates
along any nonzero alignment direction $\psi \neq 0$: for $p \in (0, 1)$ and $\varepsilon > 0$,
there exist $L > 0$ and $N^* > 0$ such that for every $N \ge N^*$, the $(\psi)$-parameterized
Gaussian mixture with midpoint means, normalized Gaussian weights, and uniform component scale
$\sigma_N = N^{-p}$ approximates $\mathcal{N}(\bar{m}, \mathcal{C})$ within total-variation
distance $\varepsilon$. -/
theorem exists_dirDecompMixturePsi_unifGrid_probTvDist_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ N_star : ℕ, ∃ hN_pos : 0 < N_star, ∀ (N : ℕ) (hN : N_star ≤ N),
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
      ∀ (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}, C.PosDef →
        ∀ {ψ : EuclideanSpace ℝ ι}, ψ ≠ 0 →
          probTvDist (multivariateGaussian mBar C)
            (multivariateGaussianMixtureMeasure (unifGridWeights L N)
              (fun i ↦ dirDecompMeanPsi mBar C ψ (unifGridMean L N i))
              (fun _ ↦ dirDecompCovPsi C ψ (unifGridStdDev p N))) ≤ ε := by
  obtain ⟨L, hL, N_star, hN_pos, hN_tv⟩ := exists_dirDecompMixturePhi_unifGrid_probTvDist_le
    (ι := ι) hp hε
  refine ⟨L, hL, N_star, hN_pos, fun N hN ↦ ?_⟩
  dsimp only
  intro mBar C hC ψ hψ
  rw [← dirDecompMixturePhi_whiteNoiseDirection mBar hC hψ]
  exact hN_tv N hN mBar hC (norm_whiteNoiseDirection hC hψ)

/-- Constructive multi-direction Karhunen–Loève tensor-product total-variation convergence: for any
number of orthonormal eigenmodes $r_K$, $p \in (0, 1)$, and $\varepsilon > 0$, there exist $L > 0$
and $N^* > 0$ such that for all $N \ge N^*$, the $N^{r_K}$-component tensor-product mixture
`kleTensorMixture` approximates $\mathcal{N}(\bar{m}, \mathcal{C})$ within total-variation distance
$\varepsilon$. -/
theorem exists_kleTensorMixture_unifGrid_probTvDist_le (rK : ℕ)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ N_star : ℕ, ∃ hN_pos : 0 < N_star, ∀ (N : ℕ) (hN : N_star ≤ N),
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
      ∀ (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ}, C.PosDef →
        ∀ {lam : Fin rK → ℝ}, (∀ k, 0 < lam k) →
          ∀ {φ : Fin rK → EuclideanSpace ℝ ι}, Orthonormal ℝ φ →
            (∀ k, Matrix.toEuclideanLin C (φ k) = lam k • φ k) →
              probTvDist (multivariateGaussian mBar C)
                (kleTensorMixture mBar C lam φ (fun _ ↦ unifGridWeights L N)
                  (fun _ ↦ unifGridMean L N) (fun _ _ ↦ unifGridStdDev p N)) ≤ ε := by
  rcases Nat.eq_zero_or_pos rK with rfl | hrK_pos
  · refine ⟨1, one_pos, 1, one_pos, fun N hN ↦ ?_⟩
    dsimp only
    intro mBar C hC lam hlam φ hφ heig
    exact (probTvDist_kleTensorMixture_le mBar hC hlam hφ heig _ _ _).trans (by simp [hε.le])
  · have hε_div : 0 < ε / (rK : ℝ) := by positivity
    obtain ⟨L, hL, N_star, hN_pos, hN_tv⟩ := exists_unifGridMixture_probTvDist_le hp hε_div
    refine ⟨L, hL, N_star, hN_pos, fun N hN ↦ ?_⟩
    dsimp only
    intro mBar C hC lam hlam φ hφ heig
    have hvar : (fun _ : Fin N ↦ (⟨(unifGridStdDev p N) ^ 2, sq_nonneg _⟩ : ℝ≥0)) =
        fun _ ↦ unifGridVar p N := funext fun _ ↦ (unifGridVar_def p N).symm
    refine (probTvDist_kleTensorMixture_le mBar hC hlam hφ heig _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin rK ↦ ε / (rK : ℝ)) fun k _ ↦ ?_).trans_eq ?_
    · rw [hvar, ← unifGridMixture_def]
      exact hN_tv N hN
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hrK_pos.ne')]

end ConstructiveMultivariateConvergence

section HilbertDirectionalTV

private lemma finset_sum_smul_prod_hilbert {α β J : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype J] {c : J → ℝ≥0∞} (hc : ∀ j, c j ≠ ∞) (μ : J → Measure α)
    [hμ : ∀ j, IsProbabilityMeasure (μ j)] (γ : Measure β) [IsProbabilityMeasure γ] :
    (∑ j : J, c j • μ j).prod γ = ∑ j : J, c j • (μ j).prod γ := by
  have hfin : IsFiniteMeasure (∑ j : J, c j • μ j) := ⟨by
    rw [_root_.sum_apply]
    refine ENNReal.sum_lt_top.mpr fun j _ ↦ ?_
    rw [_root_.smul_apply, smul_eq_mul, @measure_univ _ _ _ (hμ j), mul_one]
    exact (hc j).lt_top⟩
  refine Measure.prod_eq (μ := ∑ j : J, c j • μ j) (ν := γ) fun s t _ _ ↦ ?_
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul, Measure.prod_prod, Finset.sum_mul,
    mul_assoc]

private lemma finset_sum_smul_map_hilbert {α β J : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Fintype J] (c : J → ℝ≥0∞) (μ : J → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ j : J, c j • μ j).map f = ∑ j : J, c j • (μ j).map f := by
  ext B hB; simp only [Measure.map_apply hf hB, _root_.sum_apply, _root_.smul_apply]

section ProjHelpers

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

private lemma mem_orthogonal_span_singleton_sub {u ψ x : M} (hinner : ⟪u, ψ⟫ = 1) :
    x - ⟪u, x⟫ • ψ ∈ (Submodule.span ℝ ({u} : Set M))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction (p := fun v _ ↦ ⟪v, x - ⟪u, x⟫ • ψ⟫ = 0)
    (fun _ hmem ↦ by
      rw [Set.mem_singleton_iff.mp hmem, inner_sub_right, inner_smul_right, hinner, mul_one,
        sub_self])
    (by simp) (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun c a _ ha ↦ by rw [inner_smul_left, RCLike.conj_to_real, ha, mul_zero]) hv

private def hilbertDirProj {u ψ : M} (lam : ℝ) (hinner : lam * ⟪u, ψ⟫ = 1) (x : M) :
    ↥(Submodule.span ℝ ({u} : Set M))ᗮ :=
  ⟨x - (lam * ⟪u, x⟫) • ψ, by
    simpa [smul_smul, mul_comm lam] using
      mem_orthogonal_span_singleton_sub (x := x) (ψ := lam • ψ)
        (by rw [inner_smul_right, hinner])⟩

private lemma continuous_hilbertDirProj {u ψ : M} (lam : ℝ) (hinner : lam * ⟪u, ψ⟫ = 1) :
    Continuous (hilbertDirProj lam hinner) :=
  Continuous.subtype_mk
    (continuous_id.sub ((continuous_const.mul (continuous_const.inner continuous_id)).smul
      continuous_const)) _

private def hilbertDirSplitEquiv [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (mBar : M) {u ψ : M} {lam : ℝ} (hlam : 0 < lam) (hinner : lam * ⟪u, ψ⟫ = 1) :
    (ℝ × ↥(Submodule.span ℝ ({u} : Set M))ᗮ) ≃ᵐ M :=
  let S : Submodule ℝ M := Submodule.span ℝ ({u} : Set M)
  have hcont_proj := continuous_hilbertDirProj lam hinner
  ({ toFun := fun p ↦ mBar + (p.1 * √lam) • ψ + (p.2 : M)
     invFun := fun x ↦ (√lam * ⟪u, x - mBar⟫, hilbertDirProj lam hinner (x - mBar))
     left_inv := fun ⟨r, y⟩ ↦ by
       have hy_orth : ⟪u, (y : M)⟫ = 0 :=
         (S.mem_orthogonal y.1).mp y.2 u (Submodule.subset_span rfl)
       have h1 : √lam * ⟪u, (mBar + (r * √lam) • ψ + (y : M)) - mBar⟫ = r := by
         rw [add_assoc, add_sub_cancel_left, inner_add_right, hy_orth, add_zero,
           inner_smul_right]
         calc √lam * ((r * √lam) * ⟪u, ψ⟫)
             = r * ((√lam * √lam) * ⟪u, ψ⟫) := by ring
           _ = r * (lam * ⟪u, ψ⟫) := by rw [Real.mul_self_sqrt hlam.le]
           _ = r := by rw [hinner, mul_one]
       refine Prod.ext h1 (Subtype.ext ?_)
       dsimp only [hilbertDirProj]
       rw [add_assoc, add_sub_cancel_left, inner_add_right, hy_orth, add_zero, inner_smul_right]
       have hcoeff : lam * (r * √lam * ⟪u, ψ⟫) = r * √lam := by
         calc lam * (r * √lam * ⟪u, ψ⟫)
             = (r * √lam) * (lam * ⟪u, ψ⟫) := by ring
           _ = r * √lam := by rw [hinner, mul_one]
       rw [hcoeff, add_sub_cancel_left]
     right_inv := fun x ↦ by
       dsimp only [hilbertDirProj]
       have hcoeff : √lam * ⟪u, x - mBar⟫ * √lam = lam * ⟪u, x - mBar⟫ := by
         calc √lam * ⟪u, x - mBar⟫ * √lam
             = (√lam * √lam) * ⟪u, x - mBar⟫ := by ring
           _ = lam * ⟪u, x - mBar⟫ := by rw [Real.mul_self_sqrt hlam.le]
       rw [hcoeff, add_assoc, add_sub_cancel, add_sub_cancel]
     continuous_toFun := by fun_prop
     continuous_invFun := Continuous.prodMk
       (continuous_const.mul (continuous_const.inner (continuous_id.sub continuous_const)))
       (hcont_proj.comp (continuous_id.sub continuous_const)) } :
    (ℝ × ↥Sᗮ) ≃ₜ M).toMeasurableEquiv

end ProjHelpers

variable {κ M : Type*} [Fintype κ] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

private lemma map_hilbertDirSplitEquiv_gaussian
    (mBar : M) {C : M →L[ℝ] M} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {u ψ : M} (hψ : ψ = C u) (hu : 0 < ⟪C u, u⟫) {lam : ℝ} (hlam : lam = (⟪C u, u⟫)⁻¹)
    (μ_i σ_i : ℝ) :
    let hlam_pos : 0 < lam := hlam ▸ inv_pos.mpr hu
    let hinner : lam * ⟪u, ψ⟫ = 1 := by
      simpa [hlam, hψ, real_inner_comm] using inv_mul_cancel₀ hu.ne'
    let F := hilbertDirSplitEquiv mBar hlam_pos hinner
    let γ := (hilbertGaussian (0 : M) C).map (hilbertDirProj lam hinner)
    ((gaussianReal μ_i ⟨σ_i ^ 2, sq_nonneg σ_i⟩).prod γ).map F =
      hilbertGaussian (hilbertDirDecompMean mBar ψ lam μ_i)
        (hilbertDirDecompCov C ψ lam σ_i) := by
  intro hlam_pos hinner F γ
  have hCmix_pos : (hilbertDirDecompCov C ψ lam σ_i).IsPositive :=
    isPositive_hilbertDirDecompCov_of_apply_eq hC_pos hψ hu hlam σ_i
  have hCmix_tc : hilbertDirDecompCov C ψ lam σ_i ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    hilbertDirDecompCov_mem_traceClass hC_tc ψ lam σ_i
  have hproj_meas : Measurable (hilbertDirProj lam hinner) :=
    (continuous_hilbertDirProj lam hinner).measurable
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
  let v_i : ℝ≥0 := ⟨σ_i ^ 2, sq_nonneg σ_i⟩
  have hmap_prob : IsProbabilityMeasure (((gaussianReal μ_i v_i).prod γ).map F) :=
    (Measure.isProbabilityMeasure_map_iff F.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map F.measurable.aemeasurable (by fun_prop),
    charFun_hilbertGaussian _ hCmix_pos hCmix_tc t]
  have hinnerF (p : ℝ × ↥(Submodule.span ℝ ({u} : Set M))ᗮ) :
      ⟪F p, t⟫ = ⟪mBar, t⟫ + (√lam * ⟪ψ, t⟫) * p.1 + ⟪(p.2 : M), t⟫ := by
    change ⟪mBar + (p.1 * √lam) • ψ + (p.2 : M), t⟫ = _
    rw [inner_add_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hfactor (p : ℝ × ↥(Submodule.span ℝ ({u} : Set M))ᗮ) :
      cexp (↑⟪F p, t⟫ * I) = cexp (↑⟪mBar, t⟫ * I) *
        (cexp (↑((√lam * ⟪ψ, t⟫) * p.1) * I) * cexp (↑⟪(p.2 : M), t⟫ * I)) := by
    rw [hinnerF p, ofReal_add, ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add]
    ring
  simp_rw [hfactor]
  rw [integral_const_mul,
    integral_prod_mul (μ := gaussianReal μ_i v_i) (ν := γ)
      (fun r : ℝ ↦ cexp (↑((√lam * ⟪ψ, t⟫) * r) * I))
      (fun y : ↥(Submodule.span ℝ ({u} : Set M))ᗮ ↦ cexp (↑⟪(y : M), t⟫ * I))]
  have hfac1 : (∫ r : ℝ, cexp (↑((√lam * ⟪ψ, t⟫) * r) * I) ∂gaussianReal μ_i v_i) =
      cexp (↑(√lam * ⟪ψ, t⟫ * μ_i) * I - ↑(v_i : ℝ) * ↑(√lam * ⟪ψ, t⟫) ^ 2 / 2) := by
    have hcf : (∫ r : ℝ, cexp (↑((√lam * ⟪ψ, t⟫) * r) * I) ∂gaussianReal μ_i v_i) =
        charFun (gaussianReal μ_i v_i) (√lam * ⟪ψ, t⟫) := by
      rw [charFun_apply_real]; simp_rw [ofReal_mul]
    rw [hcf, charFun_gaussianReal]
    push_cast
    rfl
  let s : M := t - (lam * ⟪ψ, t⟫) • u
  have hfac2 : (∫ y : ↥(Submodule.span ℝ ({u} : Set M))ᗮ, cexp (↑⟪(y : M), t⟫ * I) ∂γ) =
      cexp (-(↑⟪C s, s⟫ / 2)) := by
    have hcont_y : Continuous (fun y : ↥(Submodule.span ℝ ({u} : Set M))ᗮ ↦
        cexp (↑⟪(y : M), t⟫ * I)) := by fun_prop
    rw [show γ = (hilbertGaussian (0 : M) C).map (hilbertDirProj lam hinner) from rfl,
      integral_map hproj_meas.aemeasurable hcont_y.aestronglyMeasurable]
    have hsub (z : M) : ⟪(hilbertDirProj lam hinner z : M), t⟫ = ⟪z, s⟫ := by
      dsimp only [hilbertDirProj, s]
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, real_inner_comm u z]
      ring
    simp_rw [hsub]
    rw [← charFun_apply, charFun_hilbertGaussian 0 hC_pos hC_tc s]
    simp
  have hCss : ⟪C s, s⟫ = ⟪C t, t⟫ - lam * ⟪ψ, t⟫ ^ 2 := by
    have hCu : C u = ψ := hψ.symm
    have hsym : ⟪C t, u⟫ = ⟪ψ, t⟫ := by
      simpa [hCu, real_inner_comm] using hC_pos.isSymmetric t u
    have hψu : lam * ⟪ψ, u⟫ = 1 := by rwa [real_inner_comm] at hinner
    dsimp only [s]
    rw [map_sub, map_smul, hCu, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      RCLike.conj_to_real, hsym]
    calc ⟪C t, t⟫ - lam * ⟪ψ, t⟫ * ⟪ψ, t⟫ -
          (lam * ⟪ψ, t⟫ * ⟪ψ, t⟫ - lam * ⟪ψ, t⟫ * (lam * ⟪ψ, t⟫ * ⟪ψ, u⟫))
        = ⟪C t, t⟫ - 2 * lam * ⟪ψ, t⟫ ^ 2 + lam * ⟪ψ, t⟫ ^ 2 * (lam * ⟪ψ, u⟫) := by ring
      _ = ⟪C t, t⟫ - lam * ⟪ψ, t⟫ ^ 2 := by rw [hψu]; ring
  rw [hfac1, hfac2, hCss, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have him : ⟪t, hilbertDirDecompMean mBar ψ lam μ_i⟫ = ⟪mBar, t⟫ + √lam * ⟪ψ, t⟫ * μ_i := by
    rw [hilbertDirDecompMean_apply, inner_add_right, inner_smul_right, real_inner_comm t mBar,
      real_inner_comm t ψ]
    ring
  have hre : ⟪hilbertDirDecompCov C ψ lam σ_i t, t⟫ =
      ⟪C t, t⟫ + (σ_i ^ 2 - 1) * lam * ⟪ψ, t⟫ ^ 2 := by
    rw [hilbertDirDecompCov_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm t ψ]
    ring
  have hv_mul : (v_i : ℝ) * (√lam * ⟪ψ, t⟫) ^ 2 = σ_i ^ 2 * lam * ⟪ψ, t⟫ ^ 2 := by
    change σ_i ^ 2 * (√lam * ⟪ψ, t⟫) ^ 2 = σ_i ^ 2 * lam * ⟪ψ, t⟫ ^ 2
    rw [mul_pow, Real.sq_sqrt hlam_pos.le]; ring
  have hpush : (↑(v_i : ℝ) : ℂ) * (↑(√lam * ⟪ψ, t⟫) : ℂ) ^ 2 =
      ↑(σ_i ^ 2 * lam * ⟪ψ, t⟫ ^ 2) := by
    exact_mod_cast hv_mul
  rw [him, hre, hpush]
  push_cast
  ring

/-- **Infinite-dimensional Hilbert-space single-direction total-variation identity** in the
range-of-$\mathcal{C}$ parameterization ($\psi = \mathcal{C}u$, $\lambda = \langle \mathcal{C}u,
u \rangle^{-1}$):
$$d_{\mathrm{TV}}\!\left(\mathcal{N}(\bar{m}, \mathcal{C}),
  \sum_{i=1}^N w_i\,\mathcal{N}(\bar{m}_i, \mathcal{C}_i)\right) =
d_{\mathrm{TV}}\!\left(\mathcal{N}(0, 1),
  \sum_{i=1}^N w_i\,\mathcal{N}(\mu_i, \sigma_i^2)\right).$$ -/
theorem probTvDist_hilbertDirDecomp_of_apply_eq
    (mBar : M) {C : M →L[ℝ] M} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {u ψ : M} (hψ : ψ = C u) (hu : 0 < ⟪C u, u⟫) {lam : ℝ} (hlam : lam = (⟪C u, u⟫)⁻¹)
    (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    probTvDist (hilbertGaussian mBar C)
        (finiteMixtureMeasure w fun i ↦
          hilbertGaussian (hilbertDirDecompMean mBar ψ lam (μ i))
            (hilbertDirDecompCov C ψ lam (σ i))) =
      probTvDist (gaussianReal 0 1)
        (TauCeti.Probability.gaussianMixtureMeasure w μ
          (fun i ↦ ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)) := by
  have hlam_pos : 0 < lam := hlam ▸ inv_pos.mpr hu
  have hinner : lam * ⟪u, ψ⟫ = 1 := by
    simpa [hlam, hψ, real_inner_comm] using inv_mul_cancel₀ hu.ne'
  let F := hilbertDirSplitEquiv mBar hlam_pos hinner
  let γ := (hilbertGaussian (0 : M) C).map (hilbertDirProj lam hinner)
  have hproj_meas : Measurable (hilbertDirProj lam hinner) :=
    (continuous_hilbertDirProj lam hinner).measurable
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hproj_meas.aemeasurable).mpr inferInstance
  have href : ((gaussianReal 0 1).prod γ).map F = hilbertGaussian mBar C := by
    have h0 := map_hilbertDirSplitEquiv_gaussian mBar hC_pos hC_tc hψ hu hlam 0 1
    have hcov1 : hilbertDirDecompCov C ψ lam 1 = C := by ext x; simp
    have hmean0 : hilbertDirDecompMean mBar ψ lam 0 = mBar := by simp
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg (1 : ℝ)⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [hv1, hmean0, hcov1] at h0
    exact h0
  let v : κ → ℝ≥0 := fun i ↦ ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩
  have hmix : ((gaussianMixtureMeasure w μ v).prod γ).map F =
      finiteMixtureMeasure w fun i ↦
        hilbertGaussian (hilbertDirDecompMean mBar ψ lam (μ i))
          (hilbertDirDecompCov C ψ lam (σ i)) := by
    rw [gaussianMixtureMeasure_def, finset_sum_smul_prod_hilbert (fun _ ↦ ENNReal.coe_ne_top),
      finset_sum_smul_map_hilbert _ _ F.measurable, finiteMixtureMeasure_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    exact map_hilbertDirSplitEquiv_gaussian mBar hC_pos hC_tc hψ hu hlam (μ i) (σ i)
  have hmix_prob : IsProbabilityMeasure (gaussianMixtureMeasure w μ v) :=
    TauCeti.Probability.isProbabilityMeasure_gaussianMixtureMeasure w μ v
  rw [← href, ← hmix, probTvDist_map_eq_of_measurableEquiv F, probTvDist_prod_right]

/-- **Infinite-dimensional Hilbert-space single-direction total-variation identity** along a unit
eigenvector $\psi$ with $\mathcal{C}\psi = \lambda \psi$, $\|\psi\| = 1$, and $\lambda > 0$:
$$d_{\mathrm{TV}}\!\left(\mathcal{N}(\bar{m}, \mathcal{C}),
  \sum_{i=1}^N w_i\,\mathcal{N}(\bar{m}_i, \mathcal{C}_i)\right) =
d_{\mathrm{TV}}\!\left(\mathcal{N}(0, 1),
  \sum_{i=1}^N w_i\,\mathcal{N}(\mu_i, \sigma_i^2)\right).$$ -/
theorem probTvDist_hilbertDirDecomp_eigenvector_eq
    (mBar : M) {C : M →L[ℝ] M} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {ψ : M} (hψ : ‖ψ‖ = 1) {lam : ℝ} (hlam : 0 < lam) (heig : C ψ = lam • ψ)
    (w : StdSimplex ℝ≥0 κ) (μ σ : κ → ℝ) :
    probTvDist (hilbertGaussian mBar C)
        (finiteMixtureMeasure w fun i ↦
          hilbertGaussian (hilbertDirDecompMean mBar ψ lam (μ i))
            (hilbertDirDecompCov C ψ lam (σ i))) =
      probTvDist (gaussianReal 0 1)
        (TauCeti.Probability.gaussianMixtureMeasure w μ
          (fun i ↦ ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩)) := by
  refine probTvDist_hilbertDirDecomp_of_apply_eq mBar hC_pos hC_tc (u := lam⁻¹ • ψ) ?_ ?_ ?_ w μ σ
  · rw [map_smul, heig, inv_smul_smul₀ hlam.ne']
  · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hψ, one_pow, mul_one]
    exact inv_pos.mpr hlam
  · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hψ, one_pow, mul_one, inv_inv]

/-- Constructive infinite-dimensional Hilbert-space directional total-variation convergence in the
range-of-$\mathcal{C}$ parameterization. -/
theorem exists_hilbertDirDecomp_unifGrid_probTvDist_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ N_star : ℕ, ∃ hN_pos : 0 < N_star, ∀ (N : ℕ) (hN : N_star ≤ N),
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
      ∀ (mBar : M) {C : M →L[ℝ] M}, C.IsPositive →
        C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule →
        ∀ {u ψ : M}, ψ = C u → 0 < ⟪C u, u⟫ → ∀ {lam : ℝ}, lam = (⟪C u, u⟫)⁻¹ →
          probTvDist (hilbertGaussian mBar C)
            (finiteMixtureMeasure (unifGridWeights L N) fun i ↦
              hilbertGaussian (hilbertDirDecompMean mBar ψ lam (unifGridMean L N i))
                (hilbertDirDecompCov C ψ lam (unifGridStdDev p N))) ≤ ε := by
  obtain ⟨L, hL, N_star, hN_pos, hN_tv⟩ := exists_unifGridMixture_probTvDist_le hp hε
  refine ⟨L, hL, N_star, hN_pos, fun N hN ↦ ?_⟩
  dsimp only
  intro mBar C hC_pos hC_tc u ψ hψ hu lam hlam
  rw [probTvDist_hilbertDirDecomp_of_apply_eq mBar hC_pos hC_tc hψ hu hlam]
  have hvar : (fun _ : Fin N ↦ (⟨(unifGridStdDev p N) ^ 2, sq_nonneg _⟩ : ℝ≥0)) =
      fun _ ↦ unifGridVar p N := funext fun _ ↦ (unifGridVar_def p N).symm
  rw [hvar, ← unifGridMixture_def]
  exact hN_tv N hN

/-- Constructive infinite-dimensional Hilbert-space directional total-variation convergence along
any unit eigenvector $\psi$ of positive trace-class $\mathcal{C}$ with positive eigenvalue
$\lambda > 0$. -/
theorem exists_hilbertDirDecomp_eigenvector_unifGrid_probTvDist_le
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L > 0, ∃ N_star : ℕ, ∃ hN_pos : 0 < N_star, ∀ (N : ℕ) (hN : N_star ≤ N),
      let _ : NeZero N := ⟨Nat.ne_of_gt (lt_of_lt_of_le hN_pos hN)⟩
      ∀ (mBar : M) {C : M →L[ℝ] M}, C.IsPositive →
        C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule →
        ∀ {ψ : M}, ‖ψ‖ = 1 → ∀ {lam : ℝ}, 0 < lam → C ψ = lam • ψ →
          probTvDist (hilbertGaussian mBar C)
            (finiteMixtureMeasure (unifGridWeights L N) fun i ↦
              hilbertGaussian (hilbertDirDecompMean mBar ψ lam (unifGridMean L N i))
                (hilbertDirDecompCov C ψ lam (unifGridStdDev p N))) ≤ ε := by
  obtain ⟨L, hL, N_star, hN_pos, hN_tv⟩ :=
    exists_hilbertDirDecomp_unifGrid_probTvDist_le (M := M) hp hε
  refine ⟨L, hL, N_star, hN_pos, fun N hN ↦ ?_⟩
  dsimp only
  intro mBar C hC_pos hC_tc ψ hψ lam hlam heig
  refine hN_tv N hN mBar hC_pos hC_tc (u := lam⁻¹ • ψ) ?_ ?_ ?_
  · rw [map_smul, heig, inv_smul_smul₀ hlam.ne']
  · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hψ, one_pow, mul_one]
    exact inv_pos.mpr hlam
  · rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hψ, one_pow, mul_one, inv_inv]

end HilbertDirectionalTV

section EndToEndRiskBounds

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

private lemma finiteMixture_dirDecompPsi_eq_multivariateGaussianMixture
    (mBar : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) (ψ : EuclideanSpace ℝ ι)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) (σ : ℝ) :
    finiteMixtureMeasure w
        (fun i ↦ multivariateGaussian (dirDecompMeanPsi mBar C ψ (μ i))
          (dirDecompCovPsi C ψ σ)) =
      multivariateGaussianMixtureMeasure w
        (fun i ↦ dirDecompMeanPsi mBar C ψ (μ i))
        (fun _ ↦ dirDecompCovPsi C ψ σ) := by
  rw [multivariateGaussianMixtureMeasure_def, finiteMixtureMeasure_def]

private lemma probTvDist_dirDecompPsi_uniformStdDev_eq
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0) (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) (σ : ℝ) :
    probTvDist (multivariateGaussian mBar C)
        (multivariateGaussianMixtureMeasure w
          (fun i ↦ dirDecompMeanPsi mBar C ψ (μ i))
          (fun _ ↦ dirDecompCovPsi C ψ σ)) =
      probTvDist (gaussianReal 0 1)
        (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩)) := by
  rw [← dirDecompMixturePhi_whiteNoiseDirection mBar hC hψ w μ (fun _ ↦ σ),
    probTvDist_dirDecompMixturePhi_eq mBar hC (norm_whiteNoiseDirection hC hψ)]

/-- **End-to-end single-direction quadratic Gaussian mixture Taylor expectation error bound:**
for a non-degenerate target Gaussian $\nu = \mathcal{N}(\bar{m}, \mathcal{C})$, nonzero alignment
direction $\psi \neq 0$, 1D mixture parameters $(w, \mu)$ with uniform component standard deviation
$\sigma \neq 0$, and $C^3$ quantity of interest $Q$ with $\sup_m \|D^3 Q(m)\| \le K$, the
closed-form analytic quadratic mixture Taylor estimator $\widehat{Q}_{\mathrm{quad},\mathrm{GM}}$
satisfies
$$|\mathbb{E}_\nu[Q] - \widehat{Q}_{\mathrm{quad},\mathrm{GM}}| \le
  2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_{\nu_{\mathrm{mix}}}[Q^2])^{1/2}
    d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})^{1/2}
  + \sqrt{3}\,K\,\Bigl(\mathrm{Tr}(\mathcal{C}) +
    (\sigma^2 - 1)\frac{\|\psi\|^2}{\langle \psi, \mathcal{C}^{-1}\psi\rangle}\Bigr)^{3/2}.$$ -/
theorem abs_integral_sub_quadMixtureMean_dirDecompPsi_le
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ_diff : ContDiff ℝ 3 Q)
    {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (dirDecompMeanPsi mBar C ψ (μ i))
      (dirDecompCovPsi C ψ σ))) :
    let mBar_i := fun i ↦ dirDecompMeanPsi mBar C ψ (μ i)
    let C_mix := dirDecompCovPsi C ψ σ
    let ν₀ := multivariateGaussian mBar C
    let νMix := multivariateGaussianMixtureMeasure w mBar_i (fun _ ↦ C_mix)
    let H2_mat := fun i ↦ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
      (TauCeti.hessianOperator Q (mBar_i i))
    |∫ m, Q m ∂ν₀ -
        quadMixtureMean w Q mBar_i (fun i ↦ (matrixPrecondHessian C_mix (H2_mat i)).trace)| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) *
        √(probTvDist (gaussianReal 0 1)
          (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩))) +
        √3 * K *
          (C.trace + (σ ^ 2 - 1) * (‖ψ‖ ^ 2 / ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫)) ^
            ((3 : ℝ) / 2) := by
  intro mBar_i C_mix ν₀ νMix H2_mat
  let ν : κ → Measure (EuclideanSpace ℝ ι) := fun i ↦ multivariateGaussian (mBar_i i) C_mix
  let Qs : κ → EuclideanSpace ℝ ι → ℝ := fun i ↦
    quadTaylorApprox Q (mBar_i i) (gradient Q (mBar_i i)) (TauCeti.hessianOperator Q (mBar_i i))
  have hC_mix_pd : C_mix.PosDef := posDef_dirDecompCovPsi hC hψ hσ
  have hH2 (i : κ) : Matrix.toEuclideanCLM (𝕜 := ℝ) (H2_mat i) =
      TauCeti.hessianOperator Q (mBar_i i) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).apply_symm_apply _
  have hmean_eq : quadMixtureMean w Q mBar_i
      (fun i ↦ (matrixPrecondHessian C_mix (H2_mat i)).trace) = mixtureTaylorMean w ν Qs := by
    rw [← mixtureTaylorMean_quadTaylorApprox_eq w Q mBar_i
      (fun i ↦ gradient Q (mBar_i i)) (fun _ ↦ C_mix) H2_mat]
    simp_rw [hH2]; rfl
  have hQs_int (i : κ) : Integrable (Qs i) (ν i) :=
    integrable_quadTaylorApprox_of_isGaussian (ν i) Q (mBar_i i) (gradient Q (mBar_i i))
      (TauCeti.hessianOperator Q (mBar_i i))
  have hcomp (i : κ) : |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| ≤
      √3 * K * C_mix.trace ^ ((3 : ℝ) / 2) := by
    rw [← integral_sub ((hQ i).integrable one_le_two) (hQs_int i)]
    exact abs_integral_le_integral_abs.trans
      (integral_abs_sub_quadTaylorApprox_gradient_hessian_le hQ_diff hK (mBar_i i)
        hC_mix_pd.posSemidef)
  rw [hmean_eq]
  have hbd := abs_integral_sub_mixtureTaylorMean_le_trace_three_halves ν₀ w ν hQ₀ hQ hQs_int hcomp
  rwa [finiteMixture_dirDecompPsi_eq_multivariateGaussianMixture,
    probTvDist_dirDecompPsi_uniformStdDev_eq mBar hC hψ w μ σ,
    trace_dirDecompCovPsi C ψ σ] at hbd

/-- **End-to-end error-bound reduction along a dominant Karhunen–Loève mode:**
if $\varphi_1$ is a unit eigenvector of positive-definite $\mathcal{C}$ with eigenvalue
$\lambda_1$ and $\sigma \in (0, 1]$, then compared to the single-Gaussian quadratic Taylor upper
bound $\sqrt{3}\,K\,\mathrm{Tr}(\mathcal{C})^{3/2}$, the directional quadratic mixture Taylor
estimator reduces the guaranteed error bound by at least
$$(1 - \sigma^2)\sqrt{3}\,K\,\lambda_1^{3/2} -
  2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_{\nu_{\mathrm{mix}}}[Q^2])^{1/2}
    d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})^{1/2}.$$ -/
theorem quadMixtureMean_dirDecompEigenvector_bound_reduction_ge
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {φ₁ : EuclideanSpace ℝ ι} (hφ₁ : ‖φ₁‖ = 1) {lam₁ : ℝ}
    (heig : Matrix.toEuclideanLin C φ₁ = lam₁ • φ₁)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) {σ : ℝ} (hσ : σ ∈ Set.Ioc (0 : ℝ) 1)
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ_diff : ContDiff ℝ 3 Q)
    {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (dirDecompMeanPsi mBar C φ₁ (μ i))
      (dirDecompCovPsi C φ₁ σ))) :
    let mBar_i := fun i ↦ dirDecompMeanPsi mBar C φ₁ (μ i)
    let C_mix := dirDecompCovPsi C φ₁ σ
    let ν₀ := multivariateGaussian mBar C
    let νMix := multivariateGaussianMixtureMeasure w mBar_i (fun _ ↦ C_mix)
    let H2_mat := fun i ↦ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).symm
      (TauCeti.hessianOperator Q (mBar_i i))
    (1 - σ ^ 2) * √3 * K * lam₁ ^ ((3 : ℝ) / 2) -
        2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) *
          √(probTvDist (gaussianReal 0 1)
            (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩))) ≤
      √3 * K * C.trace ^ ((3 : ℝ) / 2) -
        |∫ m, Q m ∂ν₀ -
          quadMixtureMean w Q mBar_i (fun i ↦ (matrixPrecondHessian C_mix (H2_mat i)).trace)| := by
  intro mBar_i C_mix ν₀ νMix H2_mat
  have hφ_ne : φ₁ ≠ 0 := fun h0 ↦ by simp [h0] at hφ₁
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK mBar)
  have hlam_pos : 0 < lam₁ :=
    pseudoEigenvalue_of_eigenvector hC hφ₁ heig ▸ pseudoEigenvalue_pos hC hφ_ne
  let rem : ℝ := C.trace - lam₁
  have hrem_nn : 0 ≤ rem := by
    have hC0 : (dirDecompCovPsi C φ₁ 0).PosSemidef := by
      rw [← dirDecompCovPhi_whiteNoiseDirection hC hφ_ne 0]
      exact posSemidef_dirDecompCovPhi C (norm_whiteNoiseDirection hC hφ_ne) 0
    have htr0 : 0 ≤ (dirDecompCovPsi C φ₁ 0).trace := by
      rw [show (dirDecompCovPsi C φ₁ 0).trace = ∑ i, hC0.isHermitian.eigenvalues i from
        hC0.isHermitian.trace_eq_sum_eigenvalues]
      exact Finset.sum_nonneg fun i _ ↦ hC0.eigenvalues_nonneg i
    rw [trace_dirDecompCovPsi, norm_sq_div_inner_toEuclideanLin_inv_eq_of_eigenvector hC hφ₁ heig]
      at htr0
    dsimp [rem]; linarith
  have hbd := abs_integral_sub_quadMixtureMean_dirDecompPsi_le mBar hC hφ_ne w μ hσ.1.ne'
    hQ_diff hK hQ₀ hQ
  rw [norm_sq_div_inner_toEuclideanLin_inv_eq_of_eigenvector hC hφ₁ heig,
    show C.trace + (σ ^ 2 - 1) * lam₁ = σ ^ 2 * lam₁ + rem by dsimp [rem]; ring] at hbd
  have hred := mul_le_mul_of_nonneg_left
    (one_sub_sq_mul_rpow_three_halves_le_sub hlam_pos.le hrem_nn ⟨hσ.1.le, hσ.2⟩)
    (mul_nonneg (Real.sqrt_nonneg 3) hK0)
  rw [show lam₁ + rem = C.trace by dsimp [rem]; ring] at hred
  linarith

/-- **End-to-end single-direction quadratic Gaussian mixture Taylor CVaR error bound:**
for $\alpha \in (0, 1)$, non-degenerate target Gaussian $\nu = \mathcal{N}(\bar{m}, \mathcal{C})$,
nonzero alignment direction $\psi \neq 0$, 1D mixture $(w, \mu, \sigma)$ with $\sigma \neq 0$, and
$C^3$ quantity of interest $Q$ with $\sup_m \|D^3 Q(m)\| \le K$, the quadratic mixture Taylor CVaR
estimator satisfies
$$|\mathrm{CVaR}_\alpha[Q] - (\widehat{C}_\alpha)_{\mathrm{quad},\mathrm{GM}}| \le
  \frac{1}{1 - \alpha}\left(
    2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_{\nu_{\mathrm{mix}}}[Q^2])^{1/2}
      d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})^{1/2}
    + \sqrt{3}\,K\,\Bigl(\mathrm{Tr}(\mathcal{C}) +
      (\sigma^2 - 1)\frac{\|\psi\|^2}{\langle \psi, \mathcal{C}^{-1}\psi\rangle}\Bigr)^{3/2}
  \right).$$ -/
theorem abs_rvExpectedShortfall_sub_quadMixtureTaylorCVaR_dirDecompPsi_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (mBar : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {ψ : EuclideanSpace ℝ ι} (hψ : ψ ≠ 0)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {Q : EuclideanSpace ℝ ι → ℝ} (hQ_diff : ContDiff ℝ 3 Q)
    {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (hQ₀ : MemLp Q 2 (multivariateGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (multivariateGaussian (dirDecompMeanPsi mBar C ψ (μ i))
      (dirDecompCovPsi C ψ σ))) :
    let mBar_i := fun i ↦ dirDecompMeanPsi mBar C ψ (μ i)
    let C_mix := dirDecompCovPsi C ψ σ
    let ν₀ := multivariateGaussian mBar C
    let ν := fun i ↦ multivariateGaussian (mBar_i i) C_mix
    let νMix := multivariateGaussianMixtureMeasure w mBar_i (fun _ ↦ C_mix)
    let Qs := fun i ↦ quadTaylorApprox Q (mBar_i i) (gradient Q (mBar_i i))
      (TauCeti.hessianOperator Q (mBar_i i))
    |rvExpectedShortfall ν₀ α Q - mixtureTaylorCVaR α w ν Qs| ≤
      (1 - α)⁻¹ *
        (2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) *
          √(probTvDist (gaussianReal 0 1)
            (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩))) +
          √3 * K *
            (C.trace + (σ ^ 2 - 1) * (‖ψ‖ ^ 2 / ⟪ψ, Matrix.toEuclideanLin C⁻¹ ψ⟫)) ^
              ((3 : ℝ) / 2)) := by
  intro mBar_i C_mix ν₀ ν νMix Qs
  have hC_mix_pd : C_mix.PosDef := posDef_dirDecompCovPsi hC hψ hσ
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)
  have hbd := abs_rvExpectedShortfall_multivariateGaussian_sub_quadTaylorCVaR_le hα mBar C w
    mBar_i (fun _ ↦ C_mix) (fun i ↦ gradient Q (mBar_i i))
    (fun i ↦ TauCeti.hessianOperator Q (mBar_i i)) hQ₀ hQ
  rw [probTvDist_dirDecompPsi_uniformStdDev_eq mBar hC hψ w μ σ] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) h1α)
  have hsum_le : (∑ i : κ, (w.weights i : ℝ) * ∫ m, |Q m - Qs i m| ∂ν i) ≤
      ∑ i : κ, (w.weights i : ℝ) * (√3 * K * C_mix.trace ^ ((3 : ℝ) / 2)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (integral_abs_sub_quadTaylorApprox_gradient_hessian_le hQ_diff hK (mBar_i i)
        hC_mix_pd.posSemidef)
      (NNReal.coe_nonneg _)
  have hw_one : ∑ i : κ, (w.weights i : ℝ) = 1 := by
    simpa [smul_eq_mul] using (integral_finiteMixtureMeasure (p := w)
      (K := fun _ : κ ↦ Measure.dirac ()) (f := fun _ : Unit ↦ (1 : ℝ)) (integrable_const 1)).symm
  refine hsum_le.trans_eq ?_
  rw [← Finset.sum_mul, hw_one, one_mul, trace_dirDecompCovPsi C ψ σ]

end EndToEndRiskBounds

section HilbertEndToEndRiskBounds

variable {κ M : Type*} [Fintype κ] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [CompleteSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **Infinite-dimensional Hilbert-space end-to-end single-direction quadratic Gaussian mixture
Taylor expectation error bound:** for a target Hilbert-space Gaussian $\nu = \mathcal{N}(\bar{m},
\mathcal{C})$ with positive trace-class covariance operator $\mathcal{C}$, direction $\psi =
\mathcal{C} u$ with $\langle \mathcal{C} u, u \rangle > 0$ and $\lambda = \langle \mathcal{C} u,
u \rangle^{-1}$, 1D mixture parameters $(w, \mu)$ with uniform scale $\sigma$, and $C^3$ quantity
of interest $Q$ with $\sup_m \|D^3 Q(m)\| \le K$, the closed-form analytic quadratic mixture Taylor
estimator $\widehat{Q}_{\mathrm{quad},\mathrm{GM}}$ satisfies
$$|\mathbb{E}_\nu[Q] - \widehat{Q}_{\mathrm{quad},\mathrm{GM}}| \le
  2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_{\nu_{\mathrm{mix}}}[Q^2])^{1/2}
    d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})^{1/2}
  + \sqrt{3}\,K\,\bigl(\mathrm{Tr}(\mathcal{C}) +
    (\sigma^2 - 1)\lambda\|\psi\|^2\bigr)^{3/2}.$$ -/
theorem abs_integral_sub_quadMixtureMean_hilbertDirDecomp_le
    (mBar : M) {C : M →L[ℝ] M} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {u ψ : M} (hψ : ψ = C u) (hu : 0 < ⟪C u, u⟫) {lam : ℝ} (hlam : lam = (⟪C u, u⟫)⁻¹)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) (σ : ℝ)
    {Q : M → ℝ} (hQ_diff : ContDiff ℝ 3 Q) {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (hilbertDirDecompMean mBar ψ lam (μ i))
      (hilbertDirDecompCov C ψ lam σ))) :
    let mBar_i := fun i ↦ hilbertDirDecompMean mBar ψ lam (μ i)
    let C_mix := hilbertDirDecompCov C ψ lam σ
    let ν₀ := hilbertGaussian mBar C
    let ν := fun i ↦ hilbertGaussian (mBar_i i) C_mix
    let νMix := finiteMixtureMeasure w ν
    |∫ m, Q m ∂ν₀ -
        quadMixtureMean w Q mBar_i
          (fun i ↦ (TauCeti.hessianOperator Q (mBar_i i) ∘L C_mix).operatorTrace)| ≤
      2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) *
        √(probTvDist (gaussianReal 0 1)
          (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩))) +
        √3 * K * (C.operatorTrace + (σ ^ 2 - 1) * lam * ‖ψ‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  intro mBar_i C_mix ν₀ ν νMix
  let Qs : κ → M → ℝ := fun i ↦
    quadTaylorApprox Q (mBar_i i) (gradient Q (mBar_i i)) (TauCeti.hessianOperator Q (mBar_i i))
  have hCmix_pos : C_mix.IsPositive :=
    isPositive_hilbertDirDecompCov_of_apply_eq hC_pos hψ hu hlam σ
  have hCmix_tc : C_mix ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    hilbertDirDecompCov_mem_traceClass hC_tc ψ lam σ
  have hmean_eq : quadMixtureMean w Q mBar_i
      (fun i ↦ (TauCeti.hessianOperator Q (mBar_i i) ∘L C_mix).operatorTrace) =
      mixtureTaylorMean w ν Qs :=
    (mixtureTaylorMean_quadTaylorApprox_hilbertGaussian_eq w Q mBar_i
      (fun i ↦ gradient Q (mBar_i i)) (fun _ _ ↦ hCmix_pos) (fun _ _ ↦ hCmix_tc)).symm
  have hQs_int (i : κ) : Integrable (Qs i) (ν i) :=
    integrable_quadTaylorApprox_of_isGaussian (ν i) Q (mBar_i i) (gradient Q (mBar_i i))
      (TauCeti.hessianOperator Q (mBar_i i))
  have hcomp (i : κ) : |∫ m, Q m ∂ν i - ∫ m, Qs i m ∂ν i| ≤
      √3 * K * C_mix.operatorTrace ^ ((3 : ℝ) / 2) := by
    rw [← integral_sub ((hQ i).integrable one_le_two) (hQs_int i)]
    exact abs_integral_le_integral_abs.trans
      (integral_abs_sub_quadTaylorApprox_hilbertGaussian_grad_hess_le hQ_diff hK (mBar_i i)
        hCmix_pos hCmix_tc)
  rw [hmean_eq]
  have hbd := abs_integral_sub_mixtureTaylorMean_le_trace_three_halves ν₀ w ν hQ₀ hQ hQs_int hcomp
  rwa [probTvDist_hilbertDirDecomp_of_apply_eq mBar hC_pos hC_tc hψ hu hlam w μ (fun _ ↦ σ),
    operatorTrace_hilbertDirDecompCov hC_tc ψ lam σ] at hbd

/-- **Infinite-dimensional Hilbert-space error-bound reduction along a dominant Karhunen–Loève
mode:** if $\varphi_1$ is a unit eigenvector of positive trace-class $\mathcal{C}$ with
$\mathcal{C}\varphi_1 = \lambda_1 \varphi_1$, $\lambda_1 > 0$, and $\sigma \in [0, 1]$, then
compared to the single-Gaussian quadratic Taylor upper bound $\sqrt{3}\,K\,\mathrm{Tr}(
\mathcal{C})^{3/2}$, the directional quadratic mixture Taylor estimator reduces the error bound by
at least
$$(1 - \sigma^2)\sqrt{3}\,K\,\lambda_1^{3/2} -
  2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_{\nu_{\mathrm{mix}}}[Q^2])^{1/2}
    d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})^{1/2}.$$ -/
theorem quadMixtureMean_hilbertDirDecompEigenvector_bound_reduction_ge
    (mBar : M) {C : M →L[ℝ] M} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {φ₁ : M} (hφ₁ : ‖φ₁‖ = 1) {lam₁ : ℝ} (hlam₁ : 0 < lam₁) (heig : C φ₁ = lam₁ • φ₁)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    {Q : M → ℝ} (hQ_diff : ContDiff ℝ 3 Q) {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (hilbertDirDecompMean mBar φ₁ lam₁ (μ i))
      (hilbertDirDecompCov C φ₁ lam₁ σ))) :
    let mBar_i := fun i ↦ hilbertDirDecompMean mBar φ₁ lam₁ (μ i)
    let C_mix := hilbertDirDecompCov C φ₁ lam₁ σ
    let ν₀ := hilbertGaussian mBar C
    let νMix := finiteMixtureMeasure w (fun i ↦ hilbertGaussian (mBar_i i) C_mix)
    (1 - σ ^ 2) * √3 * K * lam₁ ^ ((3 : ℝ) / 2) -
        2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) *
          √(probTvDist (gaussianReal 0 1)
            (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩))) ≤
      √3 * K * C.operatorTrace ^ ((3 : ℝ) / 2) -
        |∫ m, Q m ∂ν₀ -
          quadMixtureMean w Q mBar_i
            (fun i ↦ (TauCeti.hessianOperator Q (mBar_i i) ∘L C_mix).operatorTrace)| := by
  intro mBar_i C_mix ν₀ νMix
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK mBar)
  let rem : ℝ := C.operatorTrace - lam₁
  have hrem_nn : 0 ≤ rem := by
    have hC0_pos : (hilbertDirDecompCov C φ₁ lam₁ 0).IsPositive :=
      isPositive_hilbertDirDecompCov_of_eigenvector hC_pos hφ₁ heig 0
    have hC0_tc : hilbertDirDecompCov C φ₁ lam₁ 0 ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
      hilbertDirDecompCov_mem_traceClass hC_tc φ₁ lam₁ 0
    have htr0 : 0 ≤ (hilbertDirDecompCov C φ₁ lam₁ 0).operatorTrace := by
      let e := (exists_hilbertBasis ℝ M).choose_spec.choose
      rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hC0_tc e]
      exact tsum_nonneg fun i ↦ by
        simpa [real_inner_comm] using hC0_pos.re_inner_nonneg_left (e i)
    rw [operatorTrace_hilbertDirDecompCov hC_tc φ₁ lam₁ 0, hφ₁] at htr0
    dsimp [rem]
    linarith
  have hφ_eq : φ₁ = C (lam₁⁻¹ • φ₁) := by rw [map_smul, heig, inv_smul_smul₀ hlam₁.ne']
  have hCu_pos : 0 < ⟪C (lam₁⁻¹ • φ₁), lam₁⁻¹ • φ₁⟫ := by
    rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam₁.ne', one_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hφ₁, one_pow, mul_one]
    exact inv_pos.mpr hlam₁
  have hlam_eq : lam₁ = (⟪C (lam₁⁻¹ • φ₁), lam₁⁻¹ • φ₁⟫)⁻¹ := by
    rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam₁.ne', one_smul, inner_smul_right,
      real_inner_self_eq_norm_sq, hφ₁, one_pow, mul_one, inv_inv]
  have hbd := abs_integral_sub_quadMixtureMean_hilbertDirDecomp_le mBar hC_pos hC_tc hφ_eq hCu_pos
    hlam_eq w μ σ hQ_diff hK hQ₀ hQ
  rw [hφ₁, show C.operatorTrace + (σ ^ 2 - 1) * lam₁ * (1 : ℝ) ^ 2 = σ ^ 2 * lam₁ + rem by
    dsimp [rem]; ring] at hbd
  have hred := mul_le_mul_of_nonneg_left
    (one_sub_sq_mul_rpow_three_halves_le_sub hlam₁.le hrem_nn hσ)
    (mul_nonneg (Real.sqrt_nonneg 3) hK0)
  rw [show lam₁ + rem = C.operatorTrace by dsimp [rem]; ring] at hred
  linarith

/-- **Infinite-dimensional Hilbert-space end-to-end single-direction quadratic Gaussian mixture
Taylor CVaR error bound:** for $\alpha \in (0, 1)$, target Hilbert-space Gaussian
$\nu = \mathcal{N}(\bar{m}, \mathcal{C})$ with positive trace-class $\mathcal{C}$, direction
$\psi = \mathcal{C} u$ with $\langle \mathcal{C} u, u \rangle > 0$ and $\lambda = \langle
\mathcal{C} u, u \rangle^{-1}$, 1D mixture $(w, \mu, \sigma)$, and $C^3$ quantity of interest $Q$
with $\sup_m \|D^3 Q(m)\| \le K$, the quadratic mixture Taylor CVaR estimator satisfies
$$|\mathrm{CVaR}_\alpha[Q] - (\widehat{C}_\alpha)_{\mathrm{quad},\mathrm{GM}}| \le
  \frac{1}{1 - \alpha}\left(
    2(\mathbb{E}_\nu[Q^2] + \mathbb{E}_{\nu_{\mathrm{mix}}}[Q^2])^{1/2}
      d_{\mathrm{TV}}(\mathcal{N}(0, 1), \nu_{0,\mathrm{mix}})^{1/2}
    + \sqrt{3}\,K\,\bigl(\mathrm{Tr}(\mathcal{C}) +
      (\sigma^2 - 1)\lambda\|\psi\|^2\bigr)^{3/2}
  \right).$$ -/
theorem abs_rvExpectedShortfall_sub_quadMixtureTaylorCVaR_hilbertDirDecomp_le
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (mBar : M) {C : M →L[ℝ] M} (hC_pos : C.IsPositive)
    (hC_tc : C ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {u ψ : M} (hψ : ψ = C u) (hu : 0 < ⟪C u, u⟫) {lam : ℝ} (hlam : lam = (⟪C u, u⟫)⁻¹)
    (w : StdSimplex ℝ≥0 κ) (μ : κ → ℝ) (σ : ℝ)
    {Q : M → ℝ} (hQ_diff : ContDiff ℝ 3 Q) {K : ℝ} (hK : ∀ m, ‖iteratedFDeriv ℝ 3 Q m‖ ≤ K)
    (hQ₀ : MemLp Q 2 (hilbertGaussian mBar C))
    (hQ : ∀ i, MemLp Q 2 (hilbertGaussian (hilbertDirDecompMean mBar ψ lam (μ i))
      (hilbertDirDecompCov C ψ lam σ))) :
    let mBar_i := fun i ↦ hilbertDirDecompMean mBar ψ lam (μ i)
    let C_mix := hilbertDirDecompCov C ψ lam σ
    let ν₀ := hilbertGaussian mBar C
    let ν := fun i ↦ hilbertGaussian (mBar_i i) C_mix
    let νMix := finiteMixtureMeasure w ν
    let Qs := fun i ↦ quadTaylorApprox Q (mBar_i i) (gradient Q (mBar_i i))
      (TauCeti.hessianOperator Q (mBar_i i))
    |rvExpectedShortfall ν₀ α Q - mixtureTaylorCVaR α w ν Qs| ≤
      (1 - α)⁻¹ *
        (2 * √((∫ m, Q m ^ 2 ∂ν₀) + ∫ m, Q m ^ 2 ∂νMix) *
          √(probTvDist (gaussianReal 0 1)
            (gaussianMixtureMeasure w μ (fun _ ↦ ⟨σ ^ 2, sq_nonneg σ⟩))) +
          √3 * K * (C.operatorTrace + (σ ^ 2 - 1) * lam * ‖ψ‖ ^ 2) ^ ((3 : ℝ) / 2)) := by
  intro mBar_i C_mix ν₀ ν νMix Qs
  have hCmix_pos : C_mix.IsPositive :=
    isPositive_hilbertDirDecompCov_of_apply_eq hC_pos hψ hu hlam σ
  have hCmix_tc : C_mix ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    hilbertDirDecompCov_mem_traceClass hC_tc ψ lam σ
  have h1α : 0 ≤ (1 - α)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hα.2.le)
  have hbd := abs_rvExpectedShortfall_hilbertGaussian_sub_quadTaylorCVaR_le hα mBar C w
    mBar_i (fun _ ↦ C_mix) (fun i ↦ gradient Q (mBar_i i))
    (fun i ↦ TauCeti.hessianOperator Q (mBar_i i)) hQ₀ hQ
  dsimp only at hbd
  rw [probTvDist_hilbertDirDecomp_of_apply_eq mBar hC_pos hC_tc hψ hu hlam w μ (fun _ ↦ σ)] at hbd
  refine hbd.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) h1α)
  have hsum_le : (∑ i : κ, (w.weights i : ℝ) * ∫ m, |Q m - Qs i m| ∂ν i) ≤
      ∑ i : κ, (w.weights i : ℝ) * (√3 * K * C_mix.operatorTrace ^ ((3 : ℝ) / 2)) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (integral_abs_sub_quadTaylorApprox_hilbertGaussian_grad_hess_le hQ_diff hK (mBar_i i)
        hCmix_pos hCmix_tc)
      (NNReal.coe_nonneg _)
  have hw_one : ∑ i : κ, (w.weights i : ℝ) = 1 := by
    simpa [smul_eq_mul] using (integral_finiteMixtureMeasure (p := w)
      (K := fun _ : κ ↦ Measure.dirac ()) (f := fun _ : Unit ↦ (1 : ℝ)) (integrable_const 1)).symm
  refine hsum_le.trans_eq ?_
  rw [← Finset.sum_mul, hw_one, one_mul, operatorTrace_hilbertDirDecompCov hC_tc ψ lam σ]

end HilbertEndToEndRiskBounds

end Papers.arxiv_2408_06615
