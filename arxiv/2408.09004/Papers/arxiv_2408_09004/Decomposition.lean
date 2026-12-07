module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Unique Subedi, Ambuj Tewari, "Controlling
   Statistical, Discretization, and Truncation Errors in Learning Fourier Linear Operators",
   arXiv:2408.09004 (v2), https://arxiv.org/abs/2408.09004v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09004.Estimator
public import Mathlib.Data.Matrix.Mul

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Spectral Decompositions of Fourier Linear Operators and $L^2$-Ball Excess Risk Lower Bound

This module formalizes the operator decomposition results and the $L^2$-unit-ball non-vanishing
excess risk lower bound of `arXiv:2408.09004v2`:

* rank-one singular-value series decomposition of scalar Fourier linear operators
  $\mathcal{F}^{-1}(\lambda \mathcal{F}(\cdot)) = \sum_{m \in \mathbb{Z}^d} \lambda_m
  (\varphi_m \otimes \varphi_{-m})$ in operator norm, in $L^2(\mathbb{T}^d, \mathbb{C})$, and
  uniformly in $C(\mathbb{T}^d, \mathbb{C})$ for $\lambda \in \ell^1(\mathbb{Z}^d)$, plus the
  inclusion of the $\ell^1$-constrained class into $\mathcal{T}$;
* Mercer-type Fourier kernel decomposition of matrix-valued integral operators on
  $L^2(\mathbb{T}^d, \mathbb{C}^p) \to L^2(\mathbb{T}^d, \mathbb{C}^q)$, kernel eigenfunction
  identities, and single-layer Fourier Neural Operator (FNO) equivalence;
* the high-frequency dyadic hard distribution showing that on the unit ball of
  $L^2(\mathbb{T}^d, \mathbb{R})$, every $K$-truncated estimator incurs population risk $1$ and
  expected excess risk $1 \le \mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)$ for all $n, N$.

## Main declarations

* `Papers.arxiv_2408_09004.l1FourierOpClass`, `Papers.arxiv_2408_09004.prop_svd_hasSum_L2`,
  `Papers.arxiv_2408_09004.prop_svd_hasSum_uniform`,
  `Papers.arxiv_2408_09004.l1FourierOpClass_subset_fourierOpClass`.
* `Papers.arxiv_2408_09004.mercerFourierKernel`, `Papers.arxiv_2408_09004.kernelIntegralOp`,
  `Papers.arxiv_2408_09004.matrixFourierMultiplierOp`,
  `Papers.arxiv_2408_09004.prop_mercer_fourier_decomp`,
  `Papers.arxiv_2408_09004.integral_mercerFourierKernel_mul_mFourier`,
  `Papers.arxiv_2408_09004.fnoKernelLayer`, `Papers.arxiv_2408_09004.fnoSpectralLayer`,
  `Papers.arxiv_2408_09004.fnoKernelLayer_mercerFourierKernel_eq`.
* `Papers.arxiv_2408_09004.dyadicHighModes`, `Papers.arxiv_2408_09004.l2BallHardMeasure`,
  `Papers.arxiv_2408_09004.sobolevHardMeasureL2UnitBall`,
  `Papers.arxiv_2408_09004.one_le_l2ExcessRisk_l2BallHardMeasure`,
  `Papers.arxiv_2408_09004.one_le_excessRisk_sobolevHardMeasureL2UnitBall`.

## Source correspondence

* `main.tex` (`arXiv:2408.09004v2`): Sections 1.1–1.2
  (`main.tex:132-166`), Section 3 (`\label{thm:SVD}`, `main.tex:288-303`), Section 3.3
  (`\label{sec:error}`, `main.tex:378-395`), Appendix A (`\label{thm:decomp}`, `main.tex:523-610`),
  and Appendix B (`\label{proof:prop2}`, `main.tex:614-631`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09004

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace Real

/-! ### 1. Rank-One Series Decomposition of Scalar Fourier Linear Operators -/

private theorem toLp_mFourier_eq_fourierModeL2 {d : ℕ} (m : Fin d → ℤ) :
    ContinuousMap.toLp 2 volume ℂ (mFourier m) = fourierModeL2 m := by
  apply UnitAddTorus.eq_of_mFourierCoeff_eq; intro k
  rw [mFourierCoeff_congr_ae_vol (ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) _),
    TauCeti.UnitAddTorus.mFourierCoeff_mFourier, mFourierCoeff_fourierModeL2]
  simp [Pi.single_apply, eq_comm]

private theorem inner_fourierModeL2_eq_mFourierCoeff {d : ℕ} (k : Fin d → ℤ)
    (f : L2ComplexTorus d) : ⟪fourierModeL2 k, f⟫_ℂ = mFourierCoeff f k := by
  rw [← toLp_mFourier_eq_fourierModeL2, L2.inner_def,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae
    ((ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) (mFourier k)).mono fun x hx ↦ ?_)
  have hx' : (ContinuousMap.toLp 2 volume ℂ (mFourier k) : UnitAddTorus (Fin d) → ℂ) x =
      mFourier k x := hx
  dsimp only; rw [RCLike.inner_apply, hx', ← mFourier_neg, smul_eq_mul, mul_comm]

/-- Every term of $\lambda \in \ell^1(\mathbb{Z}^d)$ satisfies
$\|\lambda_m\| \le \sum_{k \in \mathbb{Z}^d} \|\lambda_k\|$. -/
theorem norm_le_tsum_of_summable_norm {d : ℕ} {lam : (Fin d → ℤ) → ℂ}
    (h1 : Summable fun m : Fin d → ℤ ↦ ‖lam m‖) (m : Fin d → ℤ) :
    ‖lam m‖ ≤ ∑' k : Fin d → ℤ, ‖lam k‖ :=
  h1.le_tsum m fun _ _ ↦ norm_nonneg _

/-- An absolutely summable multiplier sequence $\lambda \in \ell^1(\mathbb{Z}^d)$ is uniformly
bounded on $\mathbb{Z}^d$. -/
theorem exists_norm_le_of_summable_norm {d : ℕ} {lam : (Fin d → ℤ) → ℂ}
    (h1 : Summable fun m : Fin d → ℤ ↦ ‖lam m‖) :
    ∃ M : ℝ, ∀ m : Fin d → ℤ, ‖lam m‖ ≤ M :=
  ⟨∑' k : Fin d → ℤ, ‖lam k‖, norm_le_tsum_of_summable_norm h1⟩

/-- Rank-one Fourier operators $\varphi_m \otimes \varphi_{-m}$ have operator norm at most $1$. -/
theorem norm_fourierRankOne_le {d : ℕ} (m : Fin d → ℤ) : ‖fourierRankOne m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [fourierRankOne_apply, norm_smul, norm_fourierModeL2, mul_one, one_mul]
  exact norm_realFourierCoeff_le u m

/-- **Operator-norm and $L^2$ rank-one decomposition** (`main.tex:288-295`, `614-631`): whenever
$\lambda \in \ell^1(\mathbb{Z}^d)$, $\sum_{m \in \mathbb{Z}^d} \lambda_m
(\varphi_m \otimes \varphi_{-m})$ converges in operator norm on `FourierOp d` to
`fourierLinearOp lam _`, and $\sum_{m \in \mathbb{Z}^d} \lambda_m (\varphi_m \otimes \varphi_{-m})u$
converges in $L^2(\mathbb{T}^d, \mathbb{C})$ to `fourierLinearOp lam _ u` for all $u$. -/
theorem prop_svd_hasSum_L2 {d : ℕ} {lam : (Fin d → ℤ) → ℂ}
    (h1 : Summable fun m : Fin d → ℤ ↦ ‖lam m‖) :
    HasSum (fun m : Fin d → ℤ ↦
        ((lam m • ContinuousLinearMap.id ℂ (L2ComplexTorus d)).restrictScalars ℝ).comp
          (fourierRankOne m))
      (fourierLinearOp lam (exists_norm_le_of_summable_norm h1)) ∧
    ∀ u : L2RealTorus d,
      HasSum (fun m : Fin d → ℤ ↦ lam m • fourierRankOne m u)
        (fourierLinearOp lam (exists_norm_le_of_summable_norm h1) u) := by
  let term (m : Fin d → ℤ) : FourierOp d :=
    ((lam m • ContinuousLinearMap.id ℂ (L2ComplexTorus d)).restrictScalars ℝ).comp
      (fourierRankOne m)
  have hsum_op : Summable term := by
    refine Summable.of_norm_bounded h1 fun m ↦
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (lam m)) fun u ↦ ?_
    change ‖lam m • fourierRankOne m u‖ ≤ ‖lam m‖ * ‖u‖
    rw [fourierRankOne_apply, smul_smul, norm_smul, norm_mul, norm_fourierModeL2, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_realFourierCoeff_le u m) (norm_nonneg (lam m))
  obtain ⟨S_op, hS_op⟩ := hsum_op
  have hS_eval (u : L2RealTorus d) :
      HasSum (fun m : Fin d → ℤ ↦ lam m • fourierRankOne m u) (S_op u) :=
    ((ContinuousLinearMap.apply ℝ (L2ComplexTorus d) u).hasSum hS_op).congr_fun fun _ ↦ rfl
  have hS_eq : S_op = fourierLinearOp lam (exists_norm_le_of_summable_norm h1) := by
    apply eq_of_mFourierCoeff_fourierOp_eq; intro u k
    have hk_sum : HasSum (fun m : Fin d → ℤ ↦ mFourierCoeff (lam m • fourierRankOne m u) k)
        (mFourierCoeff (S_op u) k) := by
      rw [← inner_fourierModeL2_eq_mFourierCoeff k (S_op u)]
      exact ((innerSL ℂ (fourierModeL2 k)).hasSum (hS_eval u)).congr_fun fun m ↦
        (inner_fourierModeL2_eq_mFourierCoeff k (lam m • fourierRankOne m u)).symm
    have hk_ite : HasSum (fun m : Fin d → ℤ ↦ mFourierCoeff (lam m • fourierRankOne m u) k)
        (lam k * realFourierCoeff u k) := by
      refine (hasSum_ite_eq k (lam k * realFourierCoeff u k)).congr_fun fun m ↦ ?_
      rw [mFourierCoeff_congr_ae_vol (Lp.coeFn_smul (lam m) (fourierRankOne m u)),
        mFourierCoeff_smul, mFourierCoeff_fourierRankOne, smul_eq_mul]
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk, Ne.symm hmk]
    rw [hk_sum.unique hk_ite, mFourierCoeff_fourierLinearOp]
  subst hS_eq
  exact ⟨hS_op, hS_eval⟩

/-- **Uniform Fourier series convergence** (`main.tex:296-297`, `620-628`): whenever
$\lambda \in \ell^1(\mathbb{Z}^d)$ and $u \in L^2(\mathbb{T}^d, \mathbb{R})$, the series
$\sum_{m \in \mathbb{Z}^d} \lambda_m (\mathcal{F}u)(m) \varphi_m$ is summable in
$C(\mathbb{T}^d, \mathbb{C})$, projects to `fourierLinearOp lam _ u` in $L^2$, and converges
pointwise at every $x \in \mathbb{T}^d$. -/
theorem prop_svd_hasSum_uniform {d : ℕ} {lam : (Fin d → ℤ) → ℂ}
    (h1 : Summable fun m : Fin d → ℤ ↦ ‖lam m‖) (u : L2RealTorus d) :
    Summable (fun m : Fin d → ℤ ↦ (lam m * realFourierCoeff u m) • mFourier m) ∧
    ContinuousMap.toLp 2 volume ℂ
        (∑' m : Fin d → ℤ, (lam m * realFourierCoeff u m) • mFourier m) =
      fourierLinearOp lam (exists_norm_le_of_summable_norm h1) u ∧
    ∀ x : UnitAddTorus (Fin d),
      HasSum (fun m : Fin d → ℤ ↦ lam m * realFourierCoeff u m * mFourier m x)
        ((∑' m : Fin d → ℤ, (lam m * realFourierCoeff u m) • mFourier m) x) := by
  have hsum_c : Summable (fun m : Fin d → ℤ ↦ (lam m * realFourierCoeff u m) • mFourier m) := by
    refine Summable.of_norm_bounded (h1.mul_right ‖u‖) fun m ↦ ?_
    rw [norm_smul, mFourier_norm, mul_one, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_realFourierCoeff_le u m) (norm_nonneg (lam m))
  let toLpCLM : C(UnitAddTorus (Fin d), ℂ) →L[ℂ] L2ComplexTorus d :=
    ContinuousMap.toLp 2 volume ℂ
  have hlp_sum : HasSum (fun m : Fin d → ℤ ↦ lam m • fourierRankOne m u)
      (toLpCLM (∑' m : Fin d → ℤ, (lam m * realFourierCoeff u m) • mFourier m)) := by
    refine (toLpCLM.hasSum hsum_c.hasSum).congr_fun fun m ↦ ?_
    change _ = ContinuousMap.toLp 2 volume ℂ ((lam m * realFourierCoeff u m) • mFourier m)
    rw [map_smul, toLp_mFourier_eq_fourierModeL2, fourierRankOne_apply, mul_smul]
  refine ⟨hsum_c, hlp_sum.unique ((prop_svd_hasSum_L2 h1).2 u), fun x ↦ ?_⟩
  exact ((ContinuousMap.evalCLM ℂ x).hasSum hsum_c.hasSum).congr_fun fun _ ↦ by simp [smul_eq_mul]

/-- The $\ell^1$-constrained Fourier linear operator class
$\{v \mapsto \mathcal{F}^{-1}(\lambda \mathcal{F}(v)) : |\lambda|_{\ell^1} \le C\}$
(`main.tex:284-285`, `302-303`). -/
def l1FourierOpClass (d : ℕ) (C : ℝ) : Set (FourierOp d) :=
  {T : FourierOp d | ∃ (lam : (Fin d → ℤ) → ℂ) (h1 : Summable fun m : Fin d → ℤ ↦ ‖lam m‖),
    (∑' m : Fin d → ℤ, ‖lam m‖) ≤ C ∧ T = fourierLinearOp lam (exists_norm_le_of_summable_norm h1)}

theorem mem_l1FourierOpClass_iff {d : ℕ} {C : ℝ} {T : FourierOp d} :
    T ∈ l1FourierOpClass d C ↔
      ∃ (lam : (Fin d → ℤ) → ℂ) (h1 : Summable fun m : Fin d → ℤ ↦ ‖lam m‖),
        (∑' m : Fin d → ℤ, ‖lam m‖) ≤ C ∧
          T = fourierLinearOp lam (exists_norm_le_of_summable_norm h1) := by rfl

/-- Inclusion of the $\ell^1$-constrained Fourier linear operator class into the
$\ell^\infty$-constrained class $\mathcal{T}$ (`main.tex:302-303`). -/
theorem l1FourierOpClass_subset_fourierOpClass (d : ℕ) (C : ℝ) :
    l1FourierOpClass d C ⊆ fourierOpClass d C := by
  rintro T ⟨lam, h1, hsum_le, rfl⟩; rw [mem_fourierOpClass_iff]
  exact ⟨lam, exists_norm_le_of_summable_norm h1,
    fun m ↦ (norm_le_tsum_of_summable_norm h1 m).trans hsum_le, rfl⟩

/-! ### 2. Mercer-Fourier Kernel Decomposition and Single-Layer FNO Equivalence -/

/-- Matrix-valued periodic kernel $[k_\theta(y, x)]_{ij} = \sum_{m \in \mathbb{Z}^d}
[\Lambda(m)]_{ij} \varphi_m(y) \varphi_{-m}(x)$ (`main.tex:558`). -/
def mercerFourierKernel {d q p : ℕ} (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (y x : UnitAddTorus (Fin d)) : Matrix (Fin q) (Fin p) ℂ :=
  Matrix.of fun i j ↦ ∑' m : Fin d → ℤ, Λ m i j * mFourier m y * mFourier (-m) x

@[simp]
theorem mercerFourierKernel_apply {d q p : ℕ} (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (y x : UnitAddTorus (Fin d)) (i : Fin q) (j : Fin p) :
    mercerFourierKernel Λ y x i j =
      ∑' m : Fin d → ℤ, Λ m i j * mFourier m y * mFourier (-m) x := by rfl

/-- Joint continuity of `mercerFourierKernel Λ` on $\mathbb{T}^d \times \mathbb{T}^d$ when
$\Lambda \in \ell^1(\mathbb{Z}^d)$. -/
theorem continuous_mercerFourierKernel {d q p : ℕ} {Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ}
    (hΛ : ∀ i j, Summable fun m : Fin d → ℤ ↦ ‖Λ m i j‖) (i : Fin q) (j : Fin p) :
    Continuous fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      mercerFourierKernel Λ z.1 z.2 i j := by
  let termMap (m : Fin d → ℤ) : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℂ) :=
    ⟨fun z ↦ Λ m i j * mFourier m z.1 * mFourier (-m) z.2,
      (continuous_const.mul ((mFourier m).continuous.comp continuous_fst)).mul
        ((mFourier (-m)).continuous.comp continuous_snd)⟩
  have hsum : Summable termMap := by
    refine Summable.of_norm_bounded (hΛ i j) fun m ↦
      (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun z ↦ ?_
    change ‖Λ m i j * mFourier m z.1 * mFourier (-m) z.2‖ ≤ ‖Λ m i j‖
    rw [norm_mul, norm_mul, norm_mFourier_apply, norm_mFourier_apply, mul_one, mul_one]
  let F : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℂ) := ∑' m : Fin d → ℤ, termMap m
  have hF_eq : (fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦
      mercerFourierKernel Λ z.1 z.2 i j) = ⇑F :=
    funext fun z ↦ ((ContinuousMap.evalCLM ℂ z).hasSum hsum.hasSum).tsum_eq
  exact hF_eq ▸ F.continuous

private theorem continuous_parametric_torus_integral {d : ℕ}
    {k : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → ℂ}
    (hk : Continuous fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ k z.1 z.2)
    (g : L2ComplexTorus d) :
    Continuous fun y : UnitAddTorus (Fin d) ↦ ∫ x : UnitAddTorus (Fin d), k y x * g x := by
  have hg : Integrable g volume := (Lp.memLp g).integrable one_le_two
  let kMap : C(UnitAddTorus (Fin d) × UnitAddTorus (Fin d), ℂ) := ⟨fun z ↦ k z.1 z.2, hk⟩
  refine continuous_iff_continuousAt.2 fun y₀ ↦
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖kMap‖ * ‖g x‖) ?_ ?_ (hg.norm.const_mul ‖kMap‖) ?_
  · exact Eventually.of_forall fun y ↦
      (hk.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
  · exact Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (kMap.norm_coe_le_norm (y, x)) (norm_nonneg _)
  · exact Eventually.of_forall fun x ↦
      (hk.comp (continuous_id.prodMk continuous_const)).continuousAt.mul continuousAt_const

/-- Continuous representative $y \mapsto \sum_{j=1}^p \int_{\mathbb{T}^d} [K(y, x)]_{ij} v_j(x)\,dx$
of the $i$-th output channel of a continuous matrix integral operator (`main.tex:135`, `594`). -/
def kernelIntegralCont {d q p : ℕ}
    (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → Matrix (Fin q) (Fin p) ℂ)
    (hK : ∀ i j, Continuous fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ K z.1 z.2 i j)
    (v : Fin p → L2ComplexTorus d) (i : Fin q) : C(UnitAddTorus (Fin d), ℂ) :=
  ⟨fun y ↦ ∑ j : Fin p, ∫ x : UnitAddTorus (Fin d), K y x i j * v j x, by
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin p)) continuous_const fun j _ hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    exact (continuous_parametric_torus_integral (hK i j) (v j)).add ih⟩

@[simp]
theorem kernelIntegralCont_apply {d q p : ℕ}
    (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → Matrix (Fin q) (Fin p) ℂ)
    (hK : ∀ i j, Continuous fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ K z.1 z.2 i j)
    (v : Fin p → L2ComplexTorus d) (i : Fin q) (y : UnitAddTorus (Fin d)) :
    kernelIntegralCont K hK v i y =
      ∑ j : Fin p, ∫ x : UnitAddTorus (Fin d), K y x i j * v j x := by rfl

/-- Integral kernel operator $\mathcal{K} : L^2(\mathbb{T}^d, \mathbb{C}^p) \to
L^2(\mathbb{T}^d, \mathbb{C}^q)$ induced by a continuous periodic matrix kernel $K$
(`main.tex:135`, `559`). -/
def kernelIntegralOp {d q p : ℕ}
    (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → Matrix (Fin q) (Fin p) ℂ)
    (hK : ∀ i j, Continuous fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ K z.1 z.2 i j)
    (v : Fin p → L2ComplexTorus d) : Fin q → L2ComplexTorus d :=
  fun i ↦ ContinuousMap.toLp 2 volume ℂ (kernelIntegralCont K hK v i)

theorem kernelIntegralOp_apply {d q p : ℕ}
    (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → Matrix (Fin q) (Fin p) ℂ)
    (hK : ∀ i j, Continuous fun z : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ K z.1 z.2 i j)
    (v : Fin p → L2ComplexTorus d) (i : Fin q) :
    kernelIntegralOp K hK v i = ContinuousMap.toLp 2 volume ℂ (kernelIntegralCont K hK v i) := by
  rfl

/-- Matrix-valued Fourier multiplier operator $v \mapsto \mathcal{F}^{-1}(\Lambda \mathcal{F}(v))$
mapping $L^2(\mathbb{T}^d, \mathbb{C}^p)$ to $L^2(\mathbb{T}^d, \mathbb{C}^q)$
(`main.tex:537-539`). -/
def matrixFourierMultiplierOp {d q p : ℕ} (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (hΛ : ∀ i j, ∃ M : ℝ, ∀ m : Fin d → ℤ, ‖Λ m i j‖ ≤ M)
    (v : Fin p → L2ComplexTorus d) : Fin q → L2ComplexTorus d :=
  fun i ↦ ∑ j : Fin p, UnitAddTorus.scalarMultiplierCLM (fun m ↦ Λ m i j) (hΛ i j) (v j)

@[simp]
theorem mFourierCoeff_matrixFourierMultiplierOp {d q p : ℕ}
    (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (hΛ : ∀ i j, ∃ M : ℝ, ∀ m : Fin d → ℤ, ‖Λ m i j‖ ≤ M)
    (v : Fin p → L2ComplexTorus d) (i : Fin q) (m : Fin d → ℤ) :
    mFourierCoeff (matrixFourierMultiplierOp Λ hΛ v i) m =
      ∑ j : Fin p, Λ m i j * mFourierCoeff (v j) m := by
  suffices ∀ s : Finset (Fin p),
      mFourierCoeff (⇑(∑ j ∈ s, UnitAddTorus.scalarMultiplierCLM (fun k ↦ Λ k i j) (hΛ i j) (v j) :
        L2ComplexTorus d)) m = ∑ j ∈ s, Λ m i j * mFourierCoeff (v j) m from this Finset.univ
  intro s; induction s using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      mFourierCoeff_congr_ae_vol (Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))]
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    set f1 := UnitAddTorus.scalarMultiplierCLM (fun k ↦ Λ k i a) (hΛ i a) (v a)
    set f2 := ∑ j ∈ s, UnitAddTorus.scalarMultiplierCLM (fun k ↦ Λ k i j) (hΛ i j) (v j)
    rw [mFourierCoeff_congr_ae_vol (Lp.coeFn_add f1 f2),
      mFourierCoeff_add ((Lp.memLp f1).integrable one_le_two)
        ((Lp.memLp f2).integrable one_le_two), ih, UnitAddTorus.mFourierCoeff_scalarMultiplierCLM]

private theorem hasSum_integral_mercerFourierKernel_entry {d q p : ℕ}
    {Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ}
    (hΛ : ∀ i j, Summable fun m : Fin d → ℤ ↦ ‖Λ m i j‖)
    {g : UnitAddTorus (Fin d) → ℂ} (hg : Integrable g volume)
    (y : UnitAddTorus (Fin d)) (i : Fin q) (j : Fin p) :
    HasSum (fun m : Fin d → ℤ ↦ Λ m i j * mFourier m y * mFourierCoeff g m)
      (∫ x : UnitAddTorus (Fin d), mercerFourierKernel Λ y x i j * g x) := by
  let F : (Fin d → ℤ) → UnitAddTorus (Fin d) → ℂ :=
    fun m x ↦ (Λ m i j * mFourier m y) * (mFourier (-m) x * g x)
  have hF_int (m : Fin d → ℤ) : Integrable (F m) volume :=
    (hg.bdd_smul 1 (mFourier (-m)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (-m) x).le)).const_mul _
  have hF_sum : Summable (fun m : Fin d → ℤ ↦ ∫ x : UnitAddTorus (Fin d), ‖F m x‖) := by
    refine ((hΛ i j).mul_right (∫ x : UnitAddTorus (Fin d), ‖g x‖)).congr fun m ↦ ?_
    have hpt : (fun x : UnitAddTorus (Fin d) ↦ ‖F m x‖) = fun x ↦ ‖Λ m i j‖ * ‖g x‖ :=
      funext fun x ↦ by simp only [F, norm_mul, norm_mFourier_apply, mul_one, one_mul]
    rw [hpt, integral_const_mul]
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : (∫ x : UnitAddTorus (Fin d), ∑' m : Fin d → ℤ, F m x) =
      ∫ x : UnitAddTorus (Fin d), mercerFourierKernel Λ y x i j * g x := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [F]; rw [mercerFourierKernel_apply, ← tsum_mul_right]
    exact tsum_congr fun _ ↦ by ring
  rw [htsum_eq] at hswap
  refine hswap.congr_fun fun m ↦ ?_
  dsimp only [F]
  rw [integral_const_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [smul_eq_mul]

/-- **Mercer-Fourier kernel decomposition** (`\label{thm:decomp}`, `main.tex:556-561`, `588-610`):
for $\Lambda \in \ell^1(\mathbb{Z}^d, \mathbb{C}^{q \times p})$ and every
$v \in L^2(\mathbb{T}^d, \mathbb{C}^p)$, `kernelIntegralOp (mercerFourierKernel Λ)` equals
`matrixFourierMultiplierOp Λ`, and its continuous representative expands pointwise as
$\sum_{m \in \mathbb{Z}^d} \varphi_m(y) \sum_{j=1}^p [\Lambda(m)]_{ij} (\mathcal{F}v_j)(m)$. -/
theorem prop_mercer_fourier_decomp {d q p : ℕ}
    (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (hΛ : ∀ i j, Summable fun m : Fin d → ℤ ↦ ‖Λ m i j‖)
    (v : Fin p → L2ComplexTorus d) :
    kernelIntegralOp (mercerFourierKernel Λ) (continuous_mercerFourierKernel hΛ) v =
      matrixFourierMultiplierOp Λ (fun i j ↦ exists_norm_le_of_summable_norm (hΛ i j)) v ∧
    ∀ (i : Fin q) (y : UnitAddTorus (Fin d)),
      HasSum (fun m : Fin d → ℤ ↦
          mFourier m y * ∑ j : Fin p, Λ m i j * mFourierCoeff (v j) m)
        (kernelIntegralCont (mercerFourierKernel Λ) (continuous_mercerFourierKernel hΛ) v i y) := by
  have hpt (i : Fin q) (y : UnitAddTorus (Fin d)) :
      HasSum (fun m : Fin d → ℤ ↦
          mFourier m y * ∑ j : Fin p, Λ m i j * mFourierCoeff (v j) m)
        (kernelIntegralCont (mercerFourierKernel Λ) (continuous_mercerFourierKernel hΛ) v i y) := by
    rw [kernelIntegralCont_apply]
    refine (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
      hasSum_integral_mercerFourierKernel_entry hΛ
        ((Lp.memLp (v j)).integrable one_le_two) y i j).congr_fun fun m ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, hpt⟩
  ext i : 1; apply UnitAddTorus.eq_of_mFourierCoeff_eq; intro k
  rw [mFourierCoeff_matrixFourierMultiplierOp, kernelIntegralOp_apply]
  let cMap := kernelIntegralCont (mercerFourierKernel Λ) (continuous_mercerFourierKernel hΛ) v i
  have hae := ContinuousMap.coeFn_toLp (p := 2) (μ := volume) (𝕜 := ℂ) cMap
  have hdom : Summable (fun m : Fin d → ℤ ↦ ∑ j : Fin p, ‖Λ m i j‖ * ‖v j‖) :=
    summable_sum fun j _ ↦ (hΛ i j).mul_right ‖v j‖
  have hsum_coeff : Summable (fun m : Fin d → ℤ ↦
      ‖∑ j : Fin p, Λ m i j * mFourierCoeff (v j) m‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdom
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul]
    have hsq : ‖mFourierCoeff (v j) m‖ ^ 2 ≤ ‖v j‖ ^ 2 := by
      rw [← (hasSum_norm_sq_mFourierCoeff (v j)).tsum_eq]
      exact (hasSum_norm_sq_mFourierCoeff (v j)).summable.le_tsum m fun _ _ ↦ sq_nonneg _
    have hvj : ‖mFourierCoeff (v j) m‖ ≤ ‖v j‖ := by
      nlinarith [norm_nonneg (mFourierCoeff (v j) m), norm_nonneg (v j)]
    exact mul_le_mul_of_nonneg_left hvj (norm_nonneg (Λ m i j))
  have hcongr : mFourierCoeff (ContinuousMap.toLp 2 volume ℂ cMap) k =
      mFourierCoeff (fun y ↦ ∑' m : Fin d → ℤ,
        (∑ j : Fin p, Λ m i j * mFourierCoeff (v j) m) • mFourier m y) k := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    have hy' : (ContinuousMap.toLp 2 volume ℂ cMap : UnitAddTorus (Fin d) → ℂ) y = cMap y := hy
    dsimp only; rw [hy', ← (hpt i y).tsum_eq]
    congr 1; exact tsum_congr fun _ ↦ by simp [smul_eq_mul, mul_comm]
  rw [hcongr, TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier hsum_coeff k]

/-- **Mercer-Fourier kernel eigenfunction identity** (`main.tex:566`): each Fourier character
$\varphi_m$ is an eigenfunction of every entry $[k_\theta(y, x)]_{ij}$ of `mercerFourierKernel Λ`
with eigenvalue $[\Lambda(m)]_{ij}$. -/
theorem integral_mercerFourierKernel_mul_mFourier {d q p : ℕ}
    (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (hΛ : ∀ i j, Summable fun m : Fin d → ℤ ↦ ‖Λ m i j‖)
    (i : Fin q) (j : Fin p) (m : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    ∫ x : UnitAddTorus (Fin d), mercerFourierKernel Λ y x i j * mFourier m x =
      Λ m i j * mFourier m y := by
  have hm_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ mFourier m x) volume :=
    (mFourier m).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 := hasSum_integral_mercerFourierKernel_entry hΛ hm_int y i j
  have h2 : HasSum (fun k : Fin d → ℤ ↦ Λ k i j * mFourier k y * mFourierCoeff (mFourier m) k)
      (Λ m i j * mFourier m y) := by
    refine (hasSum_ite_eq m (Λ m i j * mFourier m y)).congr_fun fun k ↦ ?_
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm]
  exact h1.unique h2

/-- Scalar Mercer-Fourier kernel $k_\theta(y, x) = \sum_{m \in \mathbb{Z}^d} \lambda_m \varphi_m(y)
\varphi_{-m}(x)$ (`main.tex:566`, $p = q = 1$). -/
def scalarMercerKernel {d : ℕ} (lam : (Fin d → ℤ) → ℂ) (y x : UnitAddTorus (Fin d)) : ℂ :=
  mercerFourierKernel (fun m ↦ Matrix.of fun (_ _ : Fin 1) ↦ lam m) y x 0 0

/-- Scalar eigenfunction identity $\int_{\mathbb{T}^d} k_\theta(y, x) \varphi_m(x)\,dx =
\lambda_m \varphi_m(y)$ (`main.tex:566`). -/
theorem integral_scalarMercerKernel_mul_mFourier {d : ℕ} {lam : (Fin d → ℤ) → ℂ}
    (hlam : Summable fun m : Fin d → ℤ ↦ ‖lam m‖) (m : Fin d → ℤ) (y : UnitAddTorus (Fin d)) :
    ∫ x : UnitAddTorus (Fin d), scalarMercerKernel lam y x * mFourier m x =
      lam m * mFourier m y :=
  integral_mercerFourierKernel_mul_mFourier (fun k ↦ Matrix.of fun (_ _ : Fin 1) ↦ lam k)
    (fun _ _ ↦ hlam) 0 0 m y

/-- Single-layer Neural Operator / FNO map in spatial integral form
$\mathcal{L}_\ell(v)(y) = \sigma(W v(y) + b(y) + (\mathcal{K}v)(y))$ (`main.tex:134`, `543`). -/
def fnoKernelLayer {d q p : ℕ} (σ : (Fin q → ℂ) → (Fin q → ℂ)) (W : Matrix (Fin q) (Fin p) ℂ)
    (b : UnitAddTorus (Fin d) → Fin q → ℂ)
    (K : UnitAddTorus (Fin d) → UnitAddTorus (Fin d) → Matrix (Fin q) (Fin p) ℂ)
    (v : Fin p → C(UnitAddTorus (Fin d), ℂ)) (y : UnitAddTorus (Fin d)) : Fin q → ℂ :=
  σ fun i ↦ W.mulVec (fun j ↦ v j y) i + b y i +
    ∑ j : Fin p, ∫ x : UnitAddTorus (Fin d), K y x i j * v j x

/-- Single-layer Fourier Neural Operator (FNO) map in spectral multiplier form
$\mathcal{L}_\ell(v)(y) = \sigma(W v(y) + b(y) + \sum_{m \in \mathbb{Z}^d} \varphi_m(y) \Lambda(m)
(\mathcal{F}v)(m))$ (`main.tex:134`, `164`, `543`). -/
def fnoSpectralLayer {d q p : ℕ} (σ : (Fin q → ℂ) → (Fin q → ℂ)) (W : Matrix (Fin q) (Fin p) ℂ)
    (b : UnitAddTorus (Fin d) → Fin q → ℂ) (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (v : Fin p → C(UnitAddTorus (Fin d), ℂ)) (y : UnitAddTorus (Fin d)) : Fin q → ℂ :=
  σ fun i ↦ W.mulVec (fun j ↦ v j y) i + b y i +
    ∑' m : Fin d → ℤ, mFourier m y * ∑ j : Fin p, Λ m i j * mFourierCoeff (v j) m

/-- Equivalence of the spatial Mercer-Fourier kernel layer and the spectral FNO layer for every
$\Lambda \in \ell^1(\mathbb{Z}^d, \mathbb{C}^{q \times p})$ (`main.tex:134`, `543`, `559`). -/
theorem fnoKernelLayer_mercerFourierKernel_eq {d q p : ℕ}
    (σ : (Fin q → ℂ) → (Fin q → ℂ)) (W : Matrix (Fin q) (Fin p) ℂ)
    (b : UnitAddTorus (Fin d) → Fin q → ℂ) (Λ : (Fin d → ℤ) → Matrix (Fin q) (Fin p) ℂ)
    (hΛ : ∀ i j, Summable fun m : Fin d → ℤ ↦ ‖Λ m i j‖)
    (v : Fin p → C(UnitAddTorus (Fin d), ℂ)) (y : UnitAddTorus (Fin d)) :
    fnoKernelLayer σ W b (mercerFourierKernel Λ) v y = fnoSpectralLayer σ W b Λ v y := by
  unfold fnoKernelLayer fnoSpectralLayer; congr 1; ext i; congr 1
  refine ((hasSum_sum fun j (_ : j ∈ Finset.univ) ↦
    hasSum_integral_mercerFourierKernel_entry hΛ
      ((v j).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) y i j).congr_fun
    fun m ↦ ?_).tsum_eq.symm
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 3. Non-Vanishing Excess Risk Lower Bound on the $L^2(\mathbb{T}^d, \mathbb{R})$ Unit Ball -/

/-- Finite dyadic high-frequency shell $\{m \in \mathbb{Z}^d : 2^K < |m|_\infty < 2^{K+1}\}$
(`main.tex:382`). -/
def dyadicHighModes (d K : ℕ) : Finset (Fin d → ℤ) :=
  (modesLe d (2 ^ (K + 1) - 1)).filter fun m ↦ 2 ^ K < maxNormInt m ∧ maxNormInt m < 2 ^ (K + 1)

@[simp]
theorem mem_dyadicHighModes_iff {d K : ℕ} {m : Fin d → ℤ} :
    m ∈ dyadicHighModes d K ↔ 2 ^ K < maxNormInt m ∧ maxNormInt m < 2 ^ (K + 1) := by
  simp only [dyadicHighModes, Finset.mem_filter, mem_modesLe_iff]
  have hpos : 0 < 2 ^ (K + 1) := by positivity
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

/-- Whenever $d > 0$ and $K \ge 1$, the dyadic shell `dyadicHighModes d K` is nonempty. -/
theorem dyadicHighModes_nonempty {d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) :
    (dyadicHighModes d K).Nonempty := by
  let a : ℕ := 2 ^ K + 1
  let m₀ : Fin d → ℤ := fun i ↦ if i.1 = 0 then (a : ℤ) else 0
  refine ⟨m₀, mem_dyadicHighModes_iff.2 ?_⟩
  have hm_le : maxNormInt m₀ ≤ a := by
    rw [maxNormInt_le_iff]; intro i; dsimp only [m₀]; split_ifs <;> simp
  have hm_ge : a ≤ maxNormInt m₀ := by
    let i₀ : Fin d := ⟨0, hd⟩
    have hi₀ : (m₀ i₀).natAbs = a := by simp [m₀, i₀]
    exact hi₀ ▸ natAbs_le_maxNormInt m₀ i₀
  have hm_eq : maxNormInt m₀ = 2 ^ K + 1 := le_antisymm hm_le hm_ge
  have h2K : 2 ≤ 2 ^ K := (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) hK
  rw [hm_eq, pow_succ]; omega

/-- Every mode $m$ in `dyadicHighModes d K` is nonzero and satisfies $|m|_\infty > K$. -/
theorem gt_and_ne_zero_of_mem_dyadicHighModes {d K : ℕ} {m : Fin d → ℤ}
    (hm : m ∈ dyadicHighModes d K) : K < maxNormInt m ∧ m ≠ 0 := by
  have h := (mem_dyadicHighModes_iff.1 hm).1
  exact ⟨Nat.lt_two_pow_self.trans h, maxNormInt_pos_iff.1 (Nat.zero_lt_of_lt h)⟩

/-- Every $K$-truncated Fourier operator annihilates `symmFourierL2 m` for all
$m \in \mathrm{dyadicHighModes}(d, K)$ (`main.tex:386`). -/
theorem apply_symmFourierL2_eq_zero_of_mem_truncatedFourierOpClass {d K : ℕ} {C : ℝ}
    {T : FourierOp d} (hT : T ∈ truncatedFourierOpClass d K C) {m : Fin d → ℤ}
    (hm : m ∈ dyadicHighModes d K) : T (symmFourierL2 m) = 0 := by
  rw [mem_truncatedFourierOpClass_iff] at hT
  rcases hT with ⟨lam, -, rfl⟩
  obtain ⟨hgt, hm0⟩ := gt_and_ne_zero_of_mem_dyadicHighModes hm
  apply UnitAddTorus.eq_of_mFourierCoeff_eq; intro k
  rw [mFourierCoeff_truncatedFourierOp,
    mFourierCoeff_congr_ae_vol (Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))]
  have h0 : mFourierCoeff (0 : UnitAddTorus (Fin d) → ℂ) k = 0 := by
    simp [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  rw [h0]; split_ifs with hk
  · rw [mem_modesLe_iff] at hk
    have hkm : k ≠ m := fun heq ↦ by subst heq; omega
    have hknm : k ≠ -m := fun heq ↦ by subst heq; rw [maxNormInt_neg] at hk; omega
    rw [realFourierCoeff_symmFourierL2]; simp [hm0, hkm, hknm]
  · rfl

/-- Identity multiplier operator
$T^\star = \sum_{m \in \mathbb{Z}^d} \varphi_m \otimes \varphi_{-m}$ (`main.tex:390`). -/
def idFourierOp (d : ℕ) : FourierOp d :=
  fourierLinearOp (fun _ : Fin d → ℤ ↦ (1 : ℂ)) ⟨1, fun _ ↦ by simp⟩

@[simp]
theorem idFourierOp_apply {d : ℕ} (u : L2RealTorus d) :
    idFourierOp d u = realToComplexL2 u := by
  apply UnitAddTorus.eq_of_mFourierCoeff_eq; intro m
  rw [idFourierOp, mFourierCoeff_fourierLinearOp, one_mul, realFourierCoeff_def]

theorem idFourierOp_mem_fourierOpClass_one (d : ℕ) : idFourierOp d ∈ fourierOpClass d 1 := by
  rw [mem_fourierOpClass_iff]
  exact ⟨fun _ ↦ 1, ⟨1, fun _ ↦ by simp⟩, fun _ ↦ by simp, rfl⟩

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (t : Set α) :
    (∑ m ∈ s, ν m) t = ∑ m ∈ s, ν m t := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private theorem isProbabilityMeasure_uniform_dirac {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} (hs : s.Nonempty) (pt : ι → α) :
    IsProbabilityMeasure (((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, Measure.dirac (pt m)) := by
  rw [MeasureTheory.isProbabilityMeasure_iff]
  have hne0 : (s.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne'
  simp [ENNReal.inv_mul_cancel hne0 (ENNReal.natCast_ne_top s.card)]

private theorem ae_uniform_dirac_of_forall {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset ι} (pt : ι → α) {P : α → Prop}
    (hP : ∀ m ∈ s, P (pt m)) :
    ∀ᵐ z ∂(((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, Measure.dirac (pt m)), P z := by
  classical
  let supp : Finset α := s.image pt
  have hmeas : MeasurableSet {z : α | z ∉ supp} := supp.measurableSet.compl
  have hae_mem : ∀ᵐ z ∂(((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, Measure.dirac (pt m)), z ∈ supp := by
    rw [ae_iff, smul_apply, finset_sum_measure_apply, smul_eq_mul]
    have hsum0 : (∑ m ∈ s, Measure.dirac (pt m) {z : α | z ∉ supp}) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [Measure.dirac_apply' _ hmeas]
        exact Set.indicator_of_notMem
          (fun hnot ↦ (Set.mem_ofPred.1 hnot) (Finset.mem_image_of_mem pt hm)) _
    rw [hsum0, mul_zero]
  refine hae_mem.mono fun z hz ↦ ?_
  rcases Finset.mem_image.1 hz with ⟨m, hm, rfl⟩
  exact hP m hm

private theorem integral_uniform_dirac_const {α ι : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Finset ι} (hs : s.Nonempty) (pt : ι → α) (f : α → ℝ)
    {val : ℝ} (hval : ∀ m ∈ s, f (pt m) = val) :
    ∫ z, f z ∂(((s.card : ℝ≥0∞)⁻¹) • ∑ m ∈ s, Measure.dirac (pt m)) = val := by
  have hsum : Integrable f (∑ m ∈ s, Measure.dirac (pt m)) ∧
      ∫ z, f z ∂(∑ m ∈ s, Measure.dirac (pt m)) = ∑ m ∈ s, f (pt m) := by
    clear hs hval
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have hd : Integrable f (Measure.dirac (pt a)) := integrable_dirac (by simp : ‖f (pt a)‖ₑ < ⊤)
      exact ⟨hd.add_measure ih.1, by rw [integral_add_measure hd ih.1, integral_dirac, ih.2]⟩
  have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hs)
  rw [integral_smul_measure, hsum.2, Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_cancel_left₀ hcard_pos.ne']

/-- Uniform probability distribution $\mu = \mathrm{Uniform}(\{(\psi_m, \psi_m) :
2^K < |m|_\infty < 2^{K+1}\})$ on $L^2(\mathbb{T}^d, \mathbb{R}) \times
L^2(\mathbb{T}^d, \mathbb{R})$ (`main.tex:382`). -/
def l2BallHardMeasure (d K : ℕ) : Measure (L2RealTorus d × L2RealTorus d) :=
  (((dyadicHighModes d K).card : ℝ≥0∞)⁻¹) •
    ∑ m ∈ dyadicHighModes d K, Measure.dirac (symmFourierL2 m, symmFourierL2 m)

/-- Uniform probability distribution $\mathrm{Uniform}(\{(\psi_m, \psi_m) :
2^K < |m|_\infty < 2^{K+1}\})$ carried on $\mathcal{H}^s(\mathbb{T}^d, \mathbb{R}) \times
\mathcal{H}^s(\mathbb{T}^d, \mathbb{R})$ (`main.tex:382`). -/
def sobolevHardMeasureL2UnitBall (d s K : ℕ) : Measure (SobolevTorus d s × SobolevTorus d s) :=
  (((dyadicHighModes d K).card : ℝ≥0∞)⁻¹) •
    ∑ m ∈ dyadicHighModes d K, Measure.dirac (symmFourierSobolev s m, symmFourierSobolev s m)

/-- `l2BallHardMeasure d K` is a probability measure whenever $d > 0$ and $K \ge 1$. -/
theorem isProbabilityMeasure_l2BallHardMeasure {d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) :
    IsProbabilityMeasure (l2BallHardMeasure d K) :=
  isProbabilityMeasure_uniform_dirac (dyadicHighModes_nonempty hd hK) _

/-- `sobolevHardMeasureL2UnitBall d s K` is a probability measure whenever $d > 0$ and $K \ge 1$. -/
theorem isProbabilityMeasure_sobolevHardMeasureL2UnitBall {d s K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) :
    IsProbabilityMeasure (sobolevHardMeasureL2UnitBall d s K) :=
  isProbabilityMeasure_uniform_dirac (dyadicHighModes_nonempty hd hK) _

/-- Under `l2BallHardMeasure d K`, $(v, w)$ lies in the unit ball of
$L^2(\mathbb{T}^d, \mathbb{R}) \times L^2(\mathbb{T}^d, \mathbb{R})$ almost surely
(`main.tex:379`, `387`). -/
theorem ae_norm_le_one_l2BallHardMeasure (d K : ℕ) :
    ∀ᵐ p ∂l2BallHardMeasure d K, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 :=
  ae_uniform_dirac_of_forall _ fun _ _ ↦ by simp

/-- Under `sobolevHardMeasureL2UnitBall d s K`, $(v, w)$ has unit $L^2$ norms almost surely
(`main.tex:387`). -/
theorem ae_toL2_norm_le_one_sobolevHardMeasureL2UnitBall (d s K : ℕ) :
    ∀ᵐ p ∂sobolevHardMeasureL2UnitBall d s K, ‖p.1.toL2‖ ≤ 1 ∧ ‖p.2.toL2‖ ≤ 1 :=
  ae_uniform_dirac_of_forall _ fun _ _ ↦ by simp

theorem l2PopRisk_nonneg {d : ℕ} (μ : Measure (L2RealTorus d × L2RealTorus d)) (T : FourierOp d) :
    0 ≤ l2PopRisk μ T := by rw [l2PopRisk_def]; exact integral_nonneg fun _ ↦ sq_nonneg _

theorem bddBelow_image_l2PopRisk {d : ℕ} (μ : Measure (L2RealTorus d × L2RealTorus d))
    (U : Set (FourierOp d)) : BddBelow (l2PopRisk μ '' U) :=
  ⟨0, by rintro _ ⟨T, -, rfl⟩; exact l2PopRisk_nonneg μ T⟩

/-- The identity Fourier operator $T^\star \in \mathcal{T}$ ($C = 1$) achieves zero population risk
under `l2BallHardMeasure d K`, so $\inf_{T \in \mathcal{T}} r(T) = 0$ (`main.tex:390-391`). -/
theorem sInf_l2PopRisk_l2BallHardMeasure_eq_zero {d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) :
    l2PopRisk (l2BallHardMeasure d K) (idFourierOp d) = 0 ∧
      sInf (l2PopRisk (l2BallHardMeasure d K) '' fourierOpClass d 1) = 0 := by
  have hr0 : l2PopRisk (l2BallHardMeasure d K) (idFourierOp d) = 0 := by
    rw [l2PopRisk_def]
    exact integral_uniform_dirac_const (dyadicHighModes_nonempty hd hK) _ _ fun _ _ ↦ by simp
  refine ⟨hr0, le_antisymm
    (csInf_le (bddBelow_image_l2PopRisk _ _)
      ⟨idFourierOp d, idFourierOp_mem_fourierOpClass_one d, hr0⟩)
    (le_csInf ⟨0, idFourierOp d, idFourierOp_mem_fourierOpClass_one d, hr0⟩
      (by rintro _ ⟨T, -, rfl⟩; exact l2PopRisk_nonneg _ T))⟩

/-- Every operator $T \in \mathcal{T}_K$ incurs population risk $1$ under `l2BallHardMeasure d K`
(`main.tex:386-387`). -/
theorem l2PopRisk_l2BallHardMeasure_eq_one {d K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) {C : ℝ}
    {T : FourierOp d} (hT : T ∈ truncatedFourierOpClass d K C) :
    l2PopRisk (l2BallHardMeasure d K) T = 1 := by
  rw [l2PopRisk_def]
  refine integral_uniform_dirac_const (dyadicHighModes_nonempty hd hK) _ _ fun m hm ↦ ?_
  dsimp only
  rw [apply_symmFourierL2_eq_zero_of_mem_truncatedFourierOpClass hT hm, zero_sub, norm_neg,
    realToComplexL2.norm_map, norm_symmFourierL2, one_pow]

/-- **Non-vanishing $L^2$-unit-ball excess risk lower bound** (`main.tex:382-394`): for $d > 0$,
$K \ge 1$, every sample size $n \in \mathbb{N}$, and **every** sample-based estimator `est` taking
values in $\mathcal{T}_K$ ($C = 1$), `l2ExcessRisk 1 (l2BallHardMeasure d K) est = 1`. -/
theorem l2ExcessRisk_l2BallHardMeasure_eq_one {d : ℕ} (n K : ℕ) (hd : 0 < d) (hK : 1 ≤ K)
    (est : (Fin n → L2RealTorus d × L2RealTorus d) → FourierOp d)
    (hest : ∀ S, est S ∈ truncatedFourierOpClass d K 1) :
    l2ExcessRisk 1 (l2BallHardMeasure d K) est = 1 := by
  let _ : IsProbabilityMeasure (l2BallHardMeasure d K) :=
    isProbabilityMeasure_l2BallHardMeasure hd hK
  rw [l2ExcessRisk_def, (sInf_l2PopRisk_l2BallHardMeasure_eq_zero hd hK).2]
  have hconst : (fun S : Fin n → L2RealTorus d × L2RealTorus d ↦
      l2PopRisk (l2BallHardMeasure d K) (est S) - 0) = fun _ ↦ (1 : ℝ) :=
    funext fun S ↦ by rw [sub_zero, l2PopRisk_l2BallHardMeasure_eq_one hd hK (hest S)]
  rw [hconst, integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Inequality form $1 \le \mathcal{E}_n(\widehat{T}, \mathcal{T}, \mu)$ on
$L^2(\mathbb{T}^d, \mathbb{R}) \times L^2(\mathbb{T}^d, \mathbb{R})$ (`main.tex:393`). -/
theorem one_le_l2ExcessRisk_l2BallHardMeasure {d : ℕ} (n K : ℕ) (hd : 0 < d) (hK : 1 ≤ K)
    (est : (Fin n → L2RealTorus d × L2RealTorus d) → FourierOp d)
    (hest : ∀ S, est S ∈ truncatedFourierOpClass d K 1) :
    1 ≤ l2ExcessRisk 1 (l2BallHardMeasure d K) est :=
  (l2ExcessRisk_l2BallHardMeasure_eq_one n K hd hK est hest).ge

/-- Optimal population risk $\inf_{T \in \mathcal{T}} r(T) = 0$ and truncated population risk
$r(T) = 1$ under `sobolevHardMeasureL2UnitBall d s K` (`main.tex:386-391`). -/
theorem popRisk_sobolevHardMeasureL2UnitBall {d s K : ℕ} (hd : 0 < d) (hK : 1 ≤ K) :
    popRisk (sobolevHardMeasureL2UnitBall d s K) (idFourierOp d) = 0 ∧
      sInf (popRisk (sobolevHardMeasureL2UnitBall d s K) '' fourierOpClass d 1) = 0 ∧
      ∀ {C : ℝ} {T : FourierOp d}, T ∈ truncatedFourierOpClass d K C →
        popRisk (sobolevHardMeasureL2UnitBall d s K) T = 1 := by
  have hr0 : popRisk (sobolevHardMeasureL2UnitBall d s K) (idFourierOp d) = 0 := by
    rw [popRisk_def]
    exact integral_uniform_dirac_const (dyadicHighModes_nonempty hd hK) _ _ fun _ _ ↦ by simp
  have hinf : sInf (popRisk (sobolevHardMeasureL2UnitBall d s K) '' fourierOpClass d 1) = 0 :=
    le_antisymm
      (csInf_le (bddBelow_image_popRisk _ _)
        ⟨idFourierOp d, idFourierOp_mem_fourierOpClass_one d, hr0⟩)
      (le_csInf ⟨0, idFourierOp d, idFourierOp_mem_fourierOpClass_one d, hr0⟩
        (by rintro _ ⟨T, -, rfl⟩; exact popRisk_nonneg _ T))
  refine ⟨hr0, hinf, fun {C T} hT ↦ ?_⟩
  rw [popRisk_def]
  refine integral_uniform_dirac_const (dyadicHighModes_nonempty hd hK) _ _ fun m hm ↦ ?_
  dsimp only
  rw [symmFourierSobolev_toL2,
    apply_symmFourierL2_eq_zero_of_mem_truncatedFourierOpClass hT hm, zero_sub, norm_neg,
    realToComplexL2.norm_map, norm_symmFourierL2, one_pow]

/-- **Non-vanishing excess risk of the DFT least-squares estimator $\widehat{T}_K^N$** on the
unit-$L^2$-norm hard distribution (`main.tex:382-394`): for all $d > 0$, $K \ge 1$, smoothness
index $s \in \mathbb{N}$, sample size $n \in \mathbb{N}$, and grid resolution $N \in \mathbb{N}$,
`excessRisk n K N 1 (sobolevHardMeasureL2UnitBall d s K) = 1`. -/
theorem excessRisk_sobolevHardMeasureL2UnitBall_eq_one {d s : ℕ} (n K N : ℕ) (hd : 0 < d)
    (hK : 1 ≤ K) :
    excessRisk n K N 1 (sobolevHardMeasureL2UnitBall d s K) = 1 := by
  let _ : IsProbabilityMeasure (sobolevHardMeasureL2UnitBall d s K) :=
    isProbabilityMeasure_sobolevHardMeasureL2UnitBall hd hK
  obtain ⟨-, hinf, htrunc⟩ := popRisk_sobolevHardMeasureL2UnitBall (s := s) hd hK
  rw [excessRisk_def, hinf]
  have hconst : (fun S : Fin n → SobolevTorus d s × SobolevTorus d s ↦
      popRisk (sobolevHardMeasureL2UnitBall d s K) (dftLeastSquaresEstimator K N 1 S) - 0) =
      fun _ ↦ (1 : ℝ) :=
    funext fun S ↦ by
      rw [sub_zero, htrunc (dftLeastSquaresEstimator_mem_truncatedFourierOpClass K N zero_le_one S)]
  rw [hconst, integral_const, MeasureTheory.probReal_univ, one_smul]

/-- Inequality form $1 \le \mathcal{E}_n(\widehat{T}_K^N, \mathcal{T}, \mu)$ (`main.tex:393`). -/
theorem one_le_excessRisk_sobolevHardMeasureL2UnitBall {d s : ℕ} (n K N : ℕ) (hd : 0 < d)
    (hK : 1 ≤ K) :
    1 ≤ excessRisk n K N 1 (sobolevHardMeasureL2UnitBall d s K) :=
  (excessRisk_sobolevHardMeasureL2UnitBall_eq_one n K N hd hK).ge

end Papers.arxiv_2408_09004
