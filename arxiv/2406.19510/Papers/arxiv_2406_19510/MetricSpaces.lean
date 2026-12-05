module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Papers.arxiv_2406_19510.Defs

/-!
# Metric-Space Laplacian Approximation and Monte Carlo Central Limit Theorems

General metric-space approximation estimates, fixed-point Monte Carlo central limit theorems,
measure-theoretic equipartition approximations on connected metric measure spaces, and
well-spaced cell approximations on self-similar sets from Akwei et al.,
*Convergence, optimization and stability of singular eigenmaps* (`arXiv:2406.19510v2`).

## Main declarations

- **Two-step triangle inequality**: `abs_laplacian_sub_graphLaplacian_scalar_le`,
  `abs_laplacian_sub_graphLaplacian_le`.
- **Monte Carlo central limit theorem**: `kernelAverageLaplacian`,
  `tendstoInDistribution_kernelAverage_standardized`,
  `tendstoInDistribution_kernelAverage_sub_expectation`.
- **Discrete-to-averaging Laplacian bound**:
  `abs_discreteGraphLaplacian_sub_averagingLaplacian_le`.
- **Measure-theoretic equipartitions**: `AdmitsEquipartitionOfDiam`,
  `AdmitsArbitrarilySmallEquipartitions`, `admitsEquipartitionOfDiam_iff_type0`,
  `admitsArbitrarilySmallEquipartitions_iff_forall_pos`,
  `admitsArbitrarilySmallEquipartitions_volume`, `not_admitsEquipartitionOfDiam_zero`,
  `exists_averaging_and_graphLaplacian_approx_of_connected`.
- **Self-similar cell approximations without connectedness**: `two_le_card_of_isHyperbolicIFSWith`,
  `exists_averaging_and_graphLaplacian_approx_of_disjointCells`,
  `measure_ifsCell_inter_eq_zero_of_nullOverlap`,
  `exists_averaging_and_graphLaplacian_approx_of_selfSimilar_nullOverlap`,
  `exists_averaging_and_graphLaplacian_approx_of_selfSimilar`.

## Source correspondence

- `\label{eqn:triangleest}` (L176–178): `abs_laplacian_sub_graphLaplacian_scalar_le`,
  `abs_laplacian_sub_graphLaplacian_le`.
- `\label{thm-monte-carlo}` (L323–335): `kernelAverageLaplacian`,
  `tendstoInDistribution_kernelAverage_standardized`,
  `tendstoInDistribution_kernelAverage_sub_expectation`.
- `\label{thm:discretelapbound}` (L394–416):
  `abs_discreteGraphLaplacian_sub_averagingLaplacian_le`.
- Measure-theoretic equipartitions (L420): `AdmitsEquipartitionOfDiam`,
  `AdmitsArbitrarilySmallEquipartitions`.
- `\label{cor:graphlapapproxavlapifmeasurethpartitions}` (L422–438):
  `exists_averaging_and_graphLaplacian_approx_of_connected`.
- `\label{prop:selfsimilarwellspacedpts}` (L891–903): `two_le_card_of_isHyperbolicIFSWith`,
  `exists_averaging_and_graphLaplacian_approx_of_disjointCells`,
  `measure_ifsCell_inter_eq_zero_of_nullOverlap`,
  `exists_averaging_and_graphLaplacian_approx_of_selfSimilar_nullOverlap`,
  `exists_averaging_and_graphLaplacian_approx_of_selfSimilar`.

## Source proof notes

- In `\label{thm-monte-carlo}` (L326), the displayed variance formula writes `(f(x) - f(y))`,
  whereas L330 and L334 use `K(x, X_j) (f(X_j) - f(x))` with the same orientation as
  `averagingLaplacianKernel`; we formalize the consistent L330/L334 orientation.
- In `\label{thm:discretelapbound}` (L412), the integral integrand is written `|f(x) - f(y)|`,
  whereas L401 and L413 require `|f(x_j) - f(y)|`.
- In `\label{cor:graphlapapproxavlapifmeasurethpartitions}` (L433–435), taking distances up to
  `\epsilon` can produce a union `N(x)` of diameter up to `2\epsilon` and requires `\epsilon < 1`;
  choosing an intermediate radius `r = \min(\epsilon / 3, 1 / 3)` and partition diameter
  `\sigma = r / (2n)` yields `N(x)` of diameter at most `\epsilon` for every `\epsilon > 0`.
- In `\label{prop:selfsimilarwellspacedpts}` (L891–903), the proof cites the connected-space
  corollary even though self-similar sets may be disconnected; subdividing a single small cell
  containing `x` into `n` distinct subcells avoids connectedness completely and applies to any
  self-similar measure with null overlap set `V₀` (including non-p.c.f. fractals such as the
  Sierpiński carpet) and any measure with uniform-mass disjoint cells.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Two-Step Triangle Inequality for Rescaled Graph Laplacians -/

section TriangleEstimate

open MeasureTheory

/-- Scalar two-step triangle inequality for rescaled approximation at scale `ε > 0` and exponent
`β : ℝ`: `|Lf - ε ^ (-β) * Lεn| ≤ |Lf - ε ^ (-β) * Lε| + ε ^ (-β) * |Lε - Lεn|`. -/
theorem abs_laplacian_sub_graphLaplacian_scalar_le
    (Lf Lε Lεn ε β : ℝ) (hε : 0 < ε) :
    |Lf - ε ^ (-β) * Lεn| ≤ |Lf - ε ^ (-β) * Lε| + ε ^ (-β) * |Lε - Lεn| := by
  have hrpow : 0 ≤ ε ^ (-β) := Real.rpow_nonneg hε.le (-β)
  calc
    |Lf - ε ^ (-β) * Lεn|
        ≤ |Lf - ε ^ (-β) * Lε| + |ε ^ (-β) * Lε - ε ^ (-β) * Lεn| :=
          abs_sub_le Lf (ε ^ (-β) * Lε) (ε ^ (-β) * Lεn)
    _ = |Lf - ε ^ (-β) * Lε| + ε ^ (-β) * |Lε - Lεn| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hrpow]

/-- Operator two-step triangle inequality splitting the error between a reference operator `L` and
the rescaled graph Laplacian `ε ^ (-β) * graphLaplacianEps S ε` through the averaging Laplacian
`averagingLaplacianSet μ N`. -/
theorem abs_laplacian_sub_graphLaplacian_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (L : (X → ℝ) → X → ℝ) (N : X → Set X) {n : ℕ} (S : Fin n → X)
    (ε β : ℝ) (hε : 0 < ε) (f : X → ℝ) (x : X) :
    |L f x - ε ^ (-β) * graphLaplacianEps S ε f x| ≤
      |L f x - ε ^ (-β) * averagingLaplacianSet μ N f x| +
        ε ^ (-β) * |averagingLaplacianSet μ N f x - graphLaplacianEps S ε f x| :=
  abs_laplacian_sub_graphLaplacian_scalar_le
    (L f x) (averagingLaplacianSet μ N f x) (graphLaplacianEps S ε f x) ε β hε

end TriangleEstimate

/-! ### 2. Fixed-Point Monte Carlo Central Limit Theorem -/

section MonteCarloCLT

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- Empirical kernel-average Laplacian
`L_{K,n} f(x, ω) = n⁻¹ ∑_{j < n} K(x, X_j(ω)) (f(X_j(ω)) - f(x))`, guarded by `0` at `n = 0`. -/
def kernelAverageLaplacian {Ω E : Type*} (K : E → E → ℝ) (X : ℕ → Ω → E)
    (n : ℕ) (f : E → ℝ) (x : E) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K x (X j ω) * (f (X j ω) - f x)

lemma kernelAverageLaplacian_def {Ω E : Type*} (K : E → E → ℝ) (X : ℕ → Ω → E)
    (n : ℕ) (f : E → ℝ) (x : E) (ω : Ω) :
    kernelAverageLaplacian K X n f x ω =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K x (X j ω) * (f (X j ω) - f x) := rfl

@[simp, grind =]
lemma kernelAverageLaplacian_apply {Ω E : Type*} (K : E → E → ℝ) (X : ℕ → Ω → E)
    (n : ℕ) (f : E → ℝ) (x : E) (ω : Ω) :
    kernelAverageLaplacian K X n f x ω =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K x (X j ω) * (f (X j ω) - f x) := rfl

private lemma memLp_kernel_mul_sub {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {K : E → E → ℝ} {f : E → ℝ} {x : E}
    (hK_meas : Measurable (K x)) (hK_bdd : ∃ M : ℝ, ∀ y : E, |K x y| ≤ M)
    (hf : MemLp f 2 μ) :
    MemLp (fun y ↦ K x y * (f y - f x)) 2 μ := by
  obtain ⟨M, hM⟩ := hK_bdd
  have hsub : MemLp (fun y ↦ f y - f x) 2 μ := hf.sub (memLp_const (f x))
  have hmeas : AEStronglyMeasurable (fun y ↦ K x y * (f y - f x)) μ :=
    hK_meas.aestronglyMeasurable.mul hsub.aestronglyMeasurable
  refine hsub.of_le_mul (c := M) hmeas (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)

/-- **Standardized fixed-point Monte Carlo CLT**: for i.i.d. samples `X j` with law `μ`,
a bounded measurable kernel `K x`, `f ∈ L²(μ)`, and positive summand variance,
`√n (L_{K,n} f(x) - E[K(x, X₀)(f(X₀) - f(x))]) / √Var[K(x, X₀)(f(X₀) - f(x))]` converges
in distribution to a standard Gaussian `Z ~ N(0, 1)`. -/
theorem tendstoInDistribution_kernelAverage_standardized
    {E Ω Ω' : Type*} {mE : MeasurableSpace E} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure E} [IsProbabilityMeasure μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : E → E → ℝ} {f : E → ℝ} {X : ℕ → Ω → E} {Z : Ω' → ℝ} {x : E}
    (hK_meas : Measurable (K x)) (hK_bdd : ∃ M : ℝ, ∀ y : E, |K x y| ≤ M)
    (hf : MemLp f 2 μ) (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) μ P)
    (hvar_pos : 0 < Var[fun ω ↦ K x (X 0 ω) * (f (X 0 ω) - f x); P])
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (kernelAverageLaplacian K X n f x ω -
          ∫ ω', K x (X 0 ω') * (f (X 0 ω') - f x) ∂P) /
          √Var[fun ω' ↦ K x (X 0 ω') * (f (X 0 ω') - f x); P])
      atTop Z (fun _ ↦ P) P' := by
  let g : E → ℝ := fun y ↦ K x y * (f y - f x)
  have hg_mem : MemLp g 2 μ := memLp_kernel_mul_sub hK_meas hK_bdd hf
  let Y : ℕ → Ω → ℝ := fun j ω ↦ g (X j ω)
  have hY_mem : ∀ j : ℕ, MemLp (Y j) 2 P := fun j ↦ (hX_law j).memLp_comp hg_mem
  have hY0_int : Integrable (Y 0) P := (hY_mem 0).integrable one_le_two
  let m₀ : ℝ := ∫ ω', Y 0 ω' ∂P
  let σ : ℝ := √Var[Y 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  let W : ℕ → Ω → ℝ := fun j ω ↦ (Y j ω - m₀) / σ
  have hW_mean : ∫ ω, W 0 ω ∂P = 0 := by
    change ∫ ω, (Y 0 ω - m₀) / σ ∂P = 0
    rw [integral_div, integral_sub hY0_int (integrable_const m₀), integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self, zero_div]
  have hW_sq : ∫ ω, W 0 ω ^ 2 ∂P = 1 := by
    have hvar_int : Var[Y 0; P] = ∫ ω, (Y 0 ω - m₀) ^ 2 ∂P :=
      variance_eq_integral (hY_mem 0).aemeasurable
    have hrew : (fun ω ↦ W 0 ω ^ 2) = fun ω ↦ (Y 0 ω - m₀) ^ 2 / σ ^ 2 := by
      ext ω; exact div_pow _ _ 2
    rw [hrew, integral_div, ← hvar_int, Real.sq_sqrt hvar_pos.le, div_self hvar_pos.ne']
  have hY_indep : iIndepFun Y P :=
    hindep.comp₀ (fun _ ↦ g) (fun j ↦ (hX_law j).aemeasurable)
      (fun j ↦ (hX_law j).map_eq ▸ hg_mem.aemeasurable)
  have hW_indep : iIndepFun W P :=
    hY_indep.comp (fun _ y ↦ (y - m₀) / σ) (fun _ ↦ by fun_prop)
  have hX_ident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(hX_law j).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law j).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hY_ident : ∀ j : ℕ, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (hX_ident j).comp_of_aemeasurable (u := g) ((hX_law j).map_eq ▸ hg_mem.aemeasurable)
  have hW_ident : ∀ j : ℕ, IdentDistrib (W j) (W 0) P P := fun j ↦
    (hY_ident j).comp (u := fun y ↦ (y - m₀) / σ) (by fun_prop)
  have hc_sq : Tendsto (fun n : ℕ ↦ ∑ _j ∈ Finset.range n, ((√(n : ℝ))⁻¹) ^ 2)
      atTop (𝓝 ((1 : NNReal) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_pow, Real.sq_sqrt hn_pos.le,
      mul_inv_cancel₀ hn_pos.ne', NNReal.coe_one]
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ j < n, |(√(n : ℝ))⁻¹| ≤ ε := by
    intro ε hε
    filter_upwards [eventually_gt_atTop ⌊ε⁻¹ ^ 2⌋₊] with n hn _ _
    have hgt : ε⁻¹ ^ 2 < (n : ℝ) := by
      have hfl : (⌊ε⁻¹ ^ 2⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
      linarith [Nat.lt_floor_add_one (ε⁻¹ ^ 2)]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hn_pos : (0 : ℝ) < n := (by positivity : (0 : ℝ) ≤ ε⁻¹ ^ 2).trans_lt hgt
    refine ((inv_lt_comm₀ hε (Real.sqrt_pos.mpr hn_pos)).mp ?_).le
    rw [← Real.sqrt_sq (inv_nonneg.mpr hε.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  have hclt := tendstoInDistribution_sum_mul_of_identDistrib (k := fun n ↦ n)
    (c := fun n _ ↦ (√(n : ℝ))⁻¹) hW_mean hW_sq hW_indep hW_ident hc_sq hc_max hZ
  have hfun_eq :
      (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range n, (√(n : ℝ))⁻¹ * W j ω) =
        fun (n : ℕ) ω ↦
          √(n : ℝ) * (kernelAverageLaplacian K X n f x ω - m₀) / σ := by
    ext n ω
    by_cases hn : n = 0
    · subst hn; simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsum_sub :
          (∑ j ∈ Finset.range n, W j ω) = ((∑ j ∈ Finset.range n, Y j ω) - n * m₀) / σ := by
        simp only [W, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      rw [← Finset.mul_sum, hsum_sub, kernelAverageLaplacian_apply]
      have hinv : (√(n : ℝ))⁻¹ = √(n : ℝ) * (n : ℝ)⁻¹ := by
        rw [inv_eq_iff_eq_inv]
        field_simp [hsqrt_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      calc
        (√(n : ℝ))⁻¹ * (((∑ j ∈ Finset.range n, Y j ω) - (n : ℝ) * m₀) / σ)
            = (√(n : ℝ) * (n : ℝ)⁻¹) *
                (((∑ j ∈ Finset.range n, Y j ω) - (n : ℝ) * m₀) / σ) := by rw [hinv]
        _ = √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y j ω - m₀) / σ := by
              field_simp [hn_pos.ne', hσ_ne]
  exact hfun_eq ▸ hclt

/-- **Unnormalized fixed-point Monte Carlo CLT**: for i.i.d. samples `X j` with law `μ`,
a bounded measurable kernel `K x`, and `f ∈ L²(μ)`,
`√n (L_{K,n} f(x) - E[K(x, X₀)(f(X₀) - f(x))])` converges in distribution to `σ * Z`, where
`Z ~ N(0, 1)` and `σ = √Var[K(x, X₀)(f(X₀) - f(x))]`, covering both `σ = 0` and `σ > 0`. -/
theorem tendstoInDistribution_kernelAverage_sub_expectation
    {E Ω Ω' : Type*} {mE : MeasurableSpace E} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure E} [IsProbabilityMeasure μ]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {K : E → E → ℝ} {f : E → ℝ} {X : ℕ → Ω → E} {Z : Ω' → ℝ} {x : E}
    (hK_meas : Measurable (K x)) (hK_bdd : ∃ M : ℝ, ∀ y : E, |K x y| ≤ M)
    (hf : MemLp f 2 μ) (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) μ P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (kernelAverageLaplacian K X n f x ω -
          ∫ ω', K x (X 0 ω') * (f (X 0 ω') - f x) ∂P))
      atTop
      (fun ω' ↦ √Var[fun ω ↦ K x (X 0 ω) * (f (X 0 ω) - f x); P] * Z ω')
      (fun _ ↦ P) P' := by
  let g : E → ℝ := fun y ↦ K x y * (f y - f x)
  have hg_mem : MemLp g 2 μ := memLp_kernel_mul_sub hK_meas hK_bdd hf
  let Y : ℕ → Ω → ℝ := fun j ω ↦ g (X j ω)
  let v : ℝ := Var[Y 0; P]
  let σ : ℝ := √v
  by_cases hv : v = 0
  · have hσ : σ = 0 := by simp [σ, hv]
    have hY_mem : ∀ j : ℕ, MemLp (Y j) 2 P := fun j ↦ (hX_law j).memLp_comp hg_mem
    have hX_ident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
      ⟨(hX_law j).aemeasurable, (hX_law 0).aemeasurable,
        (hX_law j).map_eq.trans (hX_law 0).map_eq.symm⟩
    have hY_ident : ∀ j : ℕ, IdentDistrib (Y j) (Y 0) P P := fun j ↦
      (hX_ident j).comp_of_aemeasurable (u := g) ((hX_law j).map_eq ▸ hg_mem.aemeasurable)
    have hae : ∀ᵐ ω ∂P, ∀ j : ℕ, Y j ω = ∫ ω', Y 0 ω' ∂P := by
      refine ae_all_iff.mpr fun j ↦ ?_
      have hvar_j : Var[Y j; P] = 0 := (hY_ident j).variance_eq.trans hv
      have hint_j : ∫ ω', Y j ω' ∂P = ∫ ω', Y 0 ω' ∂P := (hY_ident j).integral_eq
      exact hint_j ▸ ae_eq_integral_of_variance_eq_zero (hY_mem j) hvar_j
    let T : ℕ → Ω → ℝ := fun n ω ↦
      √(n : ℝ) * (kernelAverageLaplacian K X n f x ω - ∫ ω', Y 0 ω' ∂P)
    have hT_zero : ∀ n : ℕ, T n =ᵐ[P] fun _ ↦ (0 : ℝ) := fun n ↦ by
      filter_upwards [hae] with ω hω
      dsimp only [T]
      by_cases hn : n = 0
      · subst hn; simp
      · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hsum : ∑ j ∈ Finset.range n, Y j ω = (n : ℝ) * ∫ ω', Y 0 ω' ∂P := by
          rw [Finset.sum_congr rfl fun j _ ↦ hω j, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        change √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, Y j ω - ∫ ω', Y 0 ω' ∂P) = 0
        rw [hsum, inv_mul_cancel_left₀ hn_ne, sub_self, mul_zero]
    have hT_meas : ∀ n : ℕ, AEMeasurable (T n) P := fun n ↦
      aemeasurable_const.congr (hT_zero n).symm
    have hT_map : ∀ n : ℕ, P.map (T n) = Measure.dirac 0 := fun n ↦ by
      rw [Measure.map_congr (hT_zero n), Measure.map_const, measure_univ, one_smul]
    refine tendstoInDistribution_of_identDistrib 0
      (fun n ↦ ⟨hT_meas 0, hT_meas n, (hT_map 0).trans (hT_map n).symm⟩) ?_
    have hlim_zero : (fun ω' ↦ σ * Z ω') = fun _ ↦ (0 : ℝ) := by ext ω'; simp [hσ]
    refine ⟨hT_meas 0, by rw [hlim_zero]; exact aemeasurable_const, ?_⟩
    rw [hT_map 0, hlim_zero, Measure.map_const, measure_univ, one_smul]
  · have hv_pos : 0 < v := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv)
    have hσ_ne : σ ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    have hstd :=
      (tendstoInDistribution_kernelAverage_standardized hK_meas hK_bdd hf hindep hX_law hv_pos hZ)
        |>.continuous_comp (g := fun t : ℝ ↦ σ * t) (by fun_prop)
    have heq :
        (fun (n : ℕ) ↦ (fun t : ℝ ↦ σ * t) ∘ fun ω ↦
          √(n : ℝ) * (kernelAverageLaplacian K X n f x ω -
            ∫ ω', K x (X 0 ω') * (f (X 0 ω') - f x) ∂P) / σ) =
          fun (n : ℕ) ω ↦
            √(n : ℝ) * (kernelAverageLaplacian K X n f x ω -
              ∫ ω', K x (X 0 ω') * (f (X 0 ω') - f x) ∂P) := by
      ext n ω; exact mul_div_cancel₀ _ hσ_ne
    exact heq ▸ hstd

end MonteCarloCLT

/-! ### 3. Discrete-to-Averaging Bound and Equipartitions on Metric Measure Spaces -/

section DiscreteToAveraging

open Filter MeasureTheory
open scoped Topology ENNReal

/-- **Discrete-to-averaging Laplacian bound**: if `N_union x` is partitioned up to measure zero
into `n ≥ 1` measurable pieces `N x j` of equal measure, `0 < μ (N_union x) < ⊤`,
`f` is integrable on `N_union x`, and each cell oscillation around `x_j j` is bounded above, then
the difference between the uniform discrete graph Laplacian at `x_j` and
`averagingLaplacianSet μ N_union f x` is bounded by the supremum over `j : Fin n` of
the cell oscillations `sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j)`. -/
theorem abs_discreteGraphLaplacian_sub_averagingLaplacian_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {N_union : X → Set X} {n : ℕ} (hn : 1 ≤ n) (N : X → Fin n → Set X)
    (x_j : Fin n → X) (f : X → ℝ) (x : X)
    (hN_union : N_union x = ⋃ j : Fin n, N x j)
    (hN_meas : ∀ j : Fin n, MeasurableSet (N x j))
    (hN_disj : Pairwise fun j k ↦ μ (N x j ∩ N x k) = 0)
    (hN_eq : ∀ j k : Fin n, μ (N x j) = μ (N x k))
    (hμ_pos : 0 < μ (N_union x)) (hμ_top : μ (N_union x) ≠ ⊤)
    (hf_int : IntegrableOn f (N_union x) μ)
    (hf_bdd : ∀ j : Fin n, BddAbove ((fun y ↦ |f (x_j j) - f y|) '' N x j)) :
    |((n : ℝ)⁻¹ * ∑ j : Fin n, (f (x_j j) - f x)) - averagingLaplacianSet μ N_union f x| ≤
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun j ↦ sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j) := by
  have hdisj_ae : Pairwise (Function.onFun (AEDisjoint μ) (N x)) := fun j k hjk ↦ hN_disj hjk
  have hμ_sum : μ (N_union x) = ∑ j : Fin n, μ (N x j) := by
    have hrest := Measure.restrict_iUnion_apply_ae hdisj_ae (fun j ↦ (hN_meas j).nullMeasurableSet)
      MeasurableSet.univ
    simpa [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, hN_union] using hrest
  have hμ_cell : ∀ j : Fin n, μ (N_union x) = (n : ℝ≥0∞) * μ (N x j) := fun j ↦ by
    rw [hμ_sum, Finset.sum_congr rfl fun k _ ↦ hN_eq k j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hcell_pos : ∀ j : Fin n, 0 < μ (N x j) := fun j ↦ by
    by_contra hle
    have hzero : μ (N x j) = 0 := le_antisymm (not_lt.mp hle) (bot_le : (0 : ℝ≥0∞) ≤ _)
    have htop0 := hμ_cell j
    rw [hzero, mul_zero] at htop0
    exact hμ_pos.ne' htop0
  have hcell_top : ∀ j : Fin n, μ (N x j) ≠ ⊤ := fun j ↦
    ne_top_of_le_ne_top hμ_top (hN_union ▸ measure_mono (Set.subset_iUnion _ j))
  have hreal_cell_pos : ∀ j : Fin n, 0 < μ.real (N x j) := fun j ↦ by
    rw [Measure.real]
    exact ENNReal.toReal_pos (hcell_pos j).ne' (hcell_top j)
  have hreal_union : ∀ j : Fin n, μ.real (N_union x) = (n : ℝ) * μ.real (N x j) := fun j ↦ by
    rw [Measure.real, hμ_cell j, ENNReal.toReal_mul, ENNReal.toReal_natCast, Measure.real]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_av : averagingLaplacianSet μ N_union f x =
      (μ.real (N_union x))⁻¹ * (∫ y in N_union x, f y ∂μ) - f x :=
    averagingLaplacianSet_eq_sub hμ_pos.ne' hμ_top hf_int
  have h_disc : (n : ℝ)⁻¹ * ∑ j : Fin n, (f (x_j j) - f x) =
      ((n : ℝ)⁻¹ * ∑ j : Fin n, f (x_j j)) - f x := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn_pos.ne']
  have hint_union : ∫ y in N_union x, f y ∂μ = ∑ j : Fin n, ∫ y in N x j, f y ∂μ := by
    have hsum := hasSum_integral_iUnion_ae (fun j ↦ (hN_meas j).nullMeasurableSet)
      hdisj_ae (hN_union ▸ hf_int)
    rw [← hN_union] at hsum
    exact hsum.tsum_eq.symm.trans (tsum_fintype _)
  have hint_cell : ∀ j : Fin n, IntegrableOn f (N x j) μ := fun j ↦
    hf_int.mono_set (hN_union ▸ Set.subset_iUnion _ j)
  have hterm_diff :
      ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (x_j j) - f x)) - averagingLaplacianSet μ N_union f x =
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          (μ.real (N x j))⁻¹ * ∫ y in N x j, (f (x_j j) - f y) ∂μ := by
    rw [h_disc, h_av, sub_sub_sub_cancel_right, hint_union]
    have hconst_term : ∀ j : Fin n,
        f (x_j j) = (μ.real (N x j))⁻¹ * ∫ _y in N x j, f (x_j j) ∂μ := fun j ↦ by
      rw [setIntegral_const, smul_eq_mul, inv_mul_cancel_left₀ (hreal_cell_pos j).ne']
    have havg_term : (μ.real (N_union x))⁻¹ * ∑ j : Fin n, ∫ y in N x j, f y ∂μ =
        (n : ℝ)⁻¹ * ∑ j : Fin n, (μ.real (N x j))⁻¹ * ∫ y in N x j, f y ∂μ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hreal_union j, mul_inv, mul_assoc]
    rw [havg_term, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [hconst_term j]
    rw [← mul_sub, ← integral_sub (integrableOn_const (C := f (x_j j)) (hcell_top j))
      (hint_cell j)]
  rw [hterm_diff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  let M : ℝ :=
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
      fun j ↦ sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j)
  have hcell_bound : ∀ j : Fin n,
      |(μ.real (N x j))⁻¹ * ∫ y in N x j, (f (x_j j) - f y) ∂μ| ≤ M := fun j ↦ by
    have h_int_abs : IntegrableOn (fun y ↦ |f (x_j j) - f y|) (N x j) μ :=
      ((integrableOn_const (C := f (x_j j)) (hcell_top j)).sub (hint_cell j)).norm
    have h_int_le :
        ∫ y in N x j, |f (x_j j) - f y| ∂μ ≤
          μ.real (N x j) * sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j) := by
      have hmono := setIntegral_mono_on h_int_abs
        (integrableOn_const (C := sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j)) (hcell_top j))
        (hN_meas j) fun y hy ↦ le_csSup (hf_bdd j) ⟨y, hy, rfl⟩
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using hmono
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (hreal_cell_pos j).le)]
    calc
      (μ.real (N x j))⁻¹ * |∫ y in N x j, (f (x_j j) - f y) ∂μ|
          ≤ (μ.real (N x j))⁻¹ * ∫ y in N x j, |f (x_j j) - f y| ∂μ := by
              gcongr
              exact abs_integral_le_integral_abs
      _ ≤ (μ.real (N x j))⁻¹ *
            (μ.real (N x j) * sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j)) := by
              gcongr
      _ = sSup ((fun y ↦ |f (x_j j) - f y|) '' N x j) :=
            inv_mul_cancel_left₀ (hreal_cell_pos j).ne' _
      _ ≤ M := Finset.le_sup' (fun k ↦ sSup ((fun y ↦ |f (x_j k) - f y|) '' N x k))
            (Finset.mem_univ j)
  calc
    (n : ℝ)⁻¹ * |∑ j : Fin n, (μ.real (N x j))⁻¹ * ∫ y in N x j, (f (x_j j) - f y) ∂μ|
        ≤ (n : ℝ)⁻¹ * ∑ j : Fin n,
            |(μ.real (N x j))⁻¹ * ∫ y in N x j, (f (x_j j) - f y) ∂μ| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, M :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hcell_bound j)
            (inv_nonneg.mpr hn_pos.le)
    _ = M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hn_pos.ne']

/-- A metric measure space `(X, μ)` admits a measure-theoretic equipartition of diameter at most
`σ` if there exists a countable nonempty family `(P η)_{η ∈ ι}` of measurable subsets covering `X`,
each of diameter at most `σ` and equal finite positive measure, with pairwise null intersections. -/
def AdmitsEquipartitionOfDiam.{u, v} {X : Type v} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (σ : ℝ) : Prop :=
  ∃ (ι : Type u) (_ : Countable ι) (_ : Nonempty ι) (P : ι → Set X),
    (∀ η, MeasurableSet (P η)) ∧ (⋃ η, P η) = Set.univ ∧
      (∀ η, Metric.ediam (P η) ≤ ENNReal.ofReal σ) ∧
      (∀ η, 0 < μ (P η) ∧ μ (P η) < ⊤) ∧
      (∀ η η', μ (P η) = μ (P η')) ∧ Pairwise fun η η' ↦ μ (P η ∩ P η') = 0

lemma admitsEquipartitionOfDiam_def.{u, v} {X : Type v} [PseudoEMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (σ : ℝ) :
    AdmitsEquipartitionOfDiam.{u} μ σ =
      (∃ (ι : Type u) (_ : Countable ι) (_ : Nonempty ι) (P : ι → Set X),
        (∀ η, MeasurableSet (P η)) ∧ (⋃ η, P η) = Set.univ ∧
          (∀ η, Metric.ediam (P η) ≤ ENNReal.ofReal σ) ∧
          (∀ η, 0 < μ (P η) ∧ μ (P η) < ⊤) ∧
          (∀ η η', μ (P η) = μ (P η')) ∧ Pairwise fun η η' ↦ μ (P η ∩ P η') = 0) := rfl

@[simp, grind =]
lemma admitsEquipartitionOfDiam_iff.{u, v} {X : Type v} [PseudoEMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {σ : ℝ} :
    AdmitsEquipartitionOfDiam.{u} μ σ ↔
      ∃ (ι : Type u) (_ : Countable ι) (_ : Nonempty ι) (P : ι → Set X),
        (∀ η, MeasurableSet (P η)) ∧ (⋃ η, P η) = Set.univ ∧
          (∀ η, Metric.ediam (P η) ≤ ENNReal.ofReal σ) ∧
          (∀ η, 0 < μ (P η) ∧ μ (P η) < ⊤) ∧
          (∀ η η', μ (P η) = μ (P η')) ∧ Pairwise fun η η' ↦ μ (P η ∩ P η') = 0 := Iff.rfl

/-- Monotonicity of `AdmitsEquipartitionOfDiam` in the diameter bound `σ`. -/
lemma AdmitsEquipartitionOfDiam.mono.{u, v} {X : Type v} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    (h : AdmitsEquipartitionOfDiam.{u} μ σ₁) : AdmitsEquipartitionOfDiam.{u} μ σ₂ := by
  rcases h with ⟨ι, hcnt, hne, P, hm, hcov, hdiam, hpos, heq, hdisj⟩
  exact ⟨ι, hcnt, hne, P, hm, hcov, fun η ↦ (hdiam η).trans (ENNReal.ofReal_le_ofReal hσ),
    hpos, heq, hdisj⟩

/-- Equivalence between `AdmitsEquipartitionOfDiam` in any universe `u` and in
`Type 0`. -/
theorem admitsEquipartitionOfDiam_iff_type0.{u, v} {X : Type v} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (σ : ℝ) :
    AdmitsEquipartitionOfDiam.{u} μ σ ↔ AdmitsEquipartitionOfDiam.{0} μ σ := by
  constructor
  · rintro ⟨ι, hcnt, hne, P, hm, hcov, hdiam, hpos, heq, hdisj⟩
    rcases Countable.exists_injective_nat ι with ⟨e, he⟩
    let ι₀ : Type 0 := Set.range e
    let q : ι → ι₀ := fun η ↦ ⟨e η, Set.mem_range_self η⟩
    have hq_bij : Function.Bijective q :=
      ⟨fun a b hab ↦ he (congrArg Subtype.val hab),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
    let eqv : ι₀ ≃ ι := (Equiv.ofBijective q hq_bij).symm
    refine ⟨ι₀, inferInstance, ⟨q hne.some⟩, P ∘ eqv, fun η ↦ hm (eqv η), ?_,
      fun η ↦ hdiam (eqv η), fun η ↦ hpos (eqv η), fun η η' ↦ heq (eqv η) (eqv η'),
      fun η η' hne' ↦ hdisj (eqv.injective.ne hne')⟩
    ext x
    simp only [Set.mem_iUnion, Function.comp_apply, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x) with ⟨η, hη⟩
    exact ⟨eqv.symm η, by simpa using hη⟩
  · rintro ⟨ι, hcnt, hne, P, hm, hcov, hdiam, hpos, heq, hdisj⟩
    refine ⟨ULift.{u, 0} ι, inferInstance, ⟨ULift.up hne.some⟩, fun η ↦ P η.down,
      fun η ↦ hm η.down, ?_, fun η ↦ hdiam η.down, fun η ↦ hpos η.down,
      fun η η' ↦ heq η.down η'.down, fun η η' hne' ↦ hdisj (fun h ↦ hne' (congrArg ULift.up h))⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x) with ⟨η, hη⟩
    exact ⟨ULift.up η, hη⟩

/-- A metric measure space `(X, μ)` admits measure-theoretic equipartitions of arbitrarily small
diameter if there is a sequence of positive diameters `σ j → 0` such that `(X, μ)` admits an
equipartition of diameter at most `σ j` for each `j`. -/
def AdmitsArbitrarilySmallEquipartitions.{u, v} {X : Type v} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∃ σ : ℕ → ℝ, (∀ j, 0 < σ j) ∧ Tendsto σ atTop (𝓝 0) ∧
    ∀ j, AdmitsEquipartitionOfDiam.{u} μ (σ j)

lemma admitsArbitrarilySmallEquipartitions_def.{u, v} {X : Type v} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    AdmitsArbitrarilySmallEquipartitions.{u} μ =
      (∃ σ : ℕ → ℝ, (∀ j, 0 < σ j) ∧ Tendsto σ atTop (𝓝 0) ∧
        ∀ j, AdmitsEquipartitionOfDiam.{u} μ (σ j)) := rfl

@[simp, grind =]
lemma admitsArbitrarilySmallEquipartitions_iff.{u, v} {X : Type v} [PseudoEMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} :
    AdmitsArbitrarilySmallEquipartitions.{u} μ ↔
      ∃ σ : ℕ → ℝ, (∀ j, 0 < σ j) ∧ Tendsto σ atTop (𝓝 0) ∧
        ∀ j, AdmitsEquipartitionOfDiam.{u} μ (σ j) := Iff.rfl

/-- Extracting an equipartition of diameter at most any prescribed `ε > 0`. -/
lemma AdmitsArbitrarilySmallEquipartitions.admitsEquipartitionOfDiam.{u, v}
    {X : Type v} [PseudoEMetricSpace X] [MeasurableSpace X] {μ : Measure X}
    (h : AdmitsArbitrarilySmallEquipartitions.{u} μ) {ε : ℝ} (hε : 0 < ε) :
    AdmitsEquipartitionOfDiam.{u} μ ε := by
  rcases h with ⟨σ, _, htend, hpart⟩
  rcases ((tendsto_order.mp htend).2 ε hε).exists with ⟨j, hj⟩
  exact (hpart j).mono hj.le

/-- Equivalence between `AdmitsArbitrarilySmallEquipartitions` and admitting an
equipartition for every `ε > 0`. -/
theorem admitsArbitrarilySmallEquipartitions_iff_forall_pos.{u, v} {X : Type v}
    [PseudoEMetricSpace X] [MeasurableSpace X] (μ : Measure X) :
    AdmitsArbitrarilySmallEquipartitions.{u} μ ↔
      ∀ ε : ℝ, 0 < ε → AdmitsEquipartitionOfDiam.{u} μ ε := by
  refine ⟨fun h _ hε ↦ h.admitsEquipartitionOfDiam hε, fun h ↦ ?_⟩
  refine ⟨fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹, fun j ↦ by positivity, ?_, fun j ↦ h _ (by positivity)⟩
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Positive witness: Lebesgue measure on `ℝ` admits arbitrarily small equipartitions. -/
theorem admitsArbitrarilySmallEquipartitions_volume :
    AdmitsArbitrarilySmallEquipartitions.{0} (volume : Measure ℝ) := by
  rw [admitsArbitrarilySmallEquipartitions_iff_forall_pos]
  intro ε hε
  refine ⟨ℤ, inferInstance, ⟨0⟩, fun k : ℤ ↦ Set.Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε),
    fun _ ↦ measurableSet_Ico, ?_, fun k ↦ ?_, fun k ↦ ?_, fun k k' ↦ ?_, fun k k' hne ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    refine ⟨⌊x / ε⌋, ?_, ?_⟩
    · exact (le_div_iff₀ hε).mp (Int.floor_le (x / ε))
    · exact (div_lt_iff₀ hε).mp (Int.lt_floor_add_one (x / ε))
  · refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [Real.volume_Ico]
    have hdiff : ((k : ℝ) + 1) * ε - (k : ℝ) * ε = ε := by ring
    rw [hdiff]
    exact ⟨ENNReal.ofReal_pos.mpr hε, ENNReal.ofReal_lt_top⟩
  · rw [Real.volume_Ico, Real.volume_Ico]
    have hdiff : ∀ m : ℤ, ((m : ℝ) + 1) * ε - (m : ℝ) * ε = ε := fun m ↦ by ring
    rw [hdiff k, hdiff k']
  · change volume (Set.Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩
        Set.Ico ((k' : ℝ) * ε) (((k' : ℝ) + 1) * ε)) = 0
    have hinter : Set.Ico ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩
        Set.Ico ((k' : ℝ) * ε) (((k' : ℝ) + 1) * ε) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨hxk0, hxk1⟩ hxk'0 hxk'1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (k : ℝ) + 1 ≤ k' := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have hmul : ((k : ℝ) + 1) * ε ≤ (k' : ℝ) * ε := mul_le_mul_of_nonneg_right hle hε.le
        linarith
      · have hle : (k' : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have hmul : ((k' : ℝ) + 1) * ε ≤ (k : ℝ) * ε := mul_le_mul_of_nonneg_right hle hε.le
        linarith
    rw [hinter, measure_empty]

/-- Negative witness: the zero measure on `ℝ` does not admit any equipartition. -/
theorem not_admitsEquipartitionOfDiam_zero (σ : ℝ) :
    ¬ AdmitsEquipartitionOfDiam.{0} (0 : Measure ℝ) σ := by
  rintro ⟨ι, _, ⟨η₀⟩, P, _, _, _, hpos, _⟩
  have h0 := (hpos η₀).1
  simp at h0

private lemma exists_dist_eq_of_preconnected {X : Type*} [MetricSpace X] [PreconnectedSpace X]
    (hdiam : 1 ≤ Metric.ediam (Set.univ : Set X)) (x : X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / 2) :
    ∃ y : X, dist x y = t := by
  have hfar : ∃ z : X, t ≤ dist x z := by
    by_contra hnone
    push Not at hnone
    have hdiam_le : Metric.ediam (Set.univ : Set X) ≤ ENNReal.ofReal (2 * t) := by
      refine Metric.ediam_le_of_forall_dist_le fun a _ b _ ↦ ?_
      have ha : dist a x ≤ t := by rw [dist_comm]; exact (hnone a).le
      have hb : dist x b ≤ t := (hnone b).le
      linarith [dist_triangle a x b]
    have hlt : Metric.ediam (Set.univ : Set X) < 1 :=
      hdiam_le.trans_lt (ENNReal.ofReal_lt_one.mpr (by linarith))
    exact hlt.not_ge hdiam
  exact intermediate_value_univ x hfar.choose (continuous_const.dist continuous_id)
    ⟨by simpa using ht0, hfar.choose_spec⟩

private lemma exists_mem_diff_iUnion_of_measure_pos {X ι : Type*} [MeasurableSpace X]
    [Countable ι] {μ : Measure X} {P : ι → Set X}
    (hpos : ∀ η, 0 < μ (P η)) (hdisj : Pairwise fun η η' ↦ μ (P η ∩ P η') = 0) (η : ι) :
    (P η \ ⋃ (η' : ι) (_ : η' ≠ η), P η').Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  have hle : μ (P η) ≤ ∑' (η' : ι), μ (P η ∩ ⋃ (_ : η' ≠ η), P η') := by
    calc
      μ (P η) ≤ μ (⋃ (η' : ι) (_ : η' ≠ η), P η ∩ P η') := by
          refine measure_mono fun y hy ↦ ?_
          rcases Set.mem_iUnion₂.mp (hempty hy) with ⟨η', hne, hy'⟩
          exact Set.mem_iUnion₂.mpr ⟨η', hne, hy, hy'⟩
      _ ≤ ∑' η' : ι, μ (⋃ (_ : η' ≠ η), P η ∩ P η') := measure_iUnion_le _
      _ = ∑' η' : ι, μ (P η ∩ ⋃ (_ : η' ≠ η), P η') := by
          congr 1; ext η'; rw [Set.inter_iUnion]
  have hzero : ∀ η' : ι, μ (P η ∩ ⋃ (_ : η' ≠ η), P η') = 0 := fun η' ↦ by
    by_cases hne : η' = η
    · subst hne; simp
    · simpa [hne] using hdisj (Ne.symm hne)
  simp_rw [hzero, tsum_zero] at hle
  exact (hpos η).not_ge hle

private lemma sSup_cell_osc_le {X : Type*} [PseudoMetricSpace X] {n : ℕ} (hn : 1 ≤ n)
    (N_cells : X → Fin n → Set X) (S : X → Fin n → X) (f : X → ℝ) (x : X)
    {δ : ℝ} (hS_mem : ∀ j : Fin n, S x j ∈ N_cells x j)
    (h_sub : ∀ (j : Fin n) {y : X}, y ∈ N_cells x j →
      |f (S x j) - f y| ∈ {r : ℝ | ∃ a b : X, dist a b < δ ∧ r = |f a - f b|})
    (hbdd : BddAbove {r : ℝ | ∃ a b : X, dist a b < δ ∧ r = |f a - f b|}) :
    (∀ j : Fin n, BddAbove ((fun y ↦ |f (S x j) - f y|) '' N_cells x j)) ∧
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        (fun j ↦ sSup ((fun y ↦ |f (S x j) - f y|) '' N_cells x j)) ≤
          sSup {r : ℝ | ∃ a b : X, dist a b < δ ∧ r = |f a - f b|} := by
  have hbdd_j : ∀ j : Fin n, BddAbove ((fun y ↦ |f (S x j) - f y|) '' N_cells x j) :=
    fun j ↦ hbdd.mono fun _ ⟨y, hy, hr⟩ ↦ hr ▸ h_sub j hy
  refine ⟨hbdd_j, Finset.sup'_le _ _ fun j _ ↦ ?_⟩
  refine csSup_le ⟨|f (S x j) - f (S x j)|, S x j, hS_mem j, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact le_csSup hbdd (h_sub j hy)

private lemma holder_sSup_le {X : Type*} [PseudoMetricSpace X] (K : Set X) (x₀ : X) (hx₀ : x₀ ∈ K)
    (f : X → ℝ) {C α δ : ℝ} (hC : 0 ≤ C) (hα : 0 ≤ α) (hδ : 0 < δ)
    (hhold : ∀ a ∈ K, ∀ b ∈ K, |f a - f b| ≤ C * dist a b ^ α) :
    BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < δ ∧ r = |f a - f b|} ∧
      sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < δ ∧ r = |f a - f b|} ≤ C * δ ^ α := by
  have hbdd : BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < δ ∧ r = |f a - f b|} := by
    refine ⟨C * δ ^ α, ?_⟩
    rintro _ ⟨a, haK, b, hbK, hab, rfl⟩
    exact (hhold a haK b hbK).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hab.le hα) hC)
  have hne : {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < δ ∧ r = |f a - f b|}.Nonempty :=
    ⟨|f x₀ - f x₀|, x₀, hx₀, x₀, hx₀, by simpa using hδ, rfl⟩
  refine ⟨hbdd, csSup_le hne ?_⟩
  rintro _ ⟨a, haK, b, hbK, hab, rfl⟩
  exact (hhold a haK b hbK).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hab.le hα) hC)

/-- **Connected metric-measure approximation theorem**: on a connected metric space `X` with
Borel measure `μ`, `1 ≤ Metric.ediam Set.univ`, and
`AdmitsArbitrarilySmallEquipartitions μ`, for every `ε > 0` and `n ≥ 1`, there exist
finite-measure neighborhoods `N : X → Set X` (`x ∈ N x`, `Metric.ediam (N x) ≤ ENNReal.ofReal ε`,
`0 < μ (N x) < ⊤`) and injective sample maps `S : X → Fin n → X` inside `Metric.ball x ε`
achieving the `sSup` oscillation bound over `ε / n`-balls and its Hölder corollary
`C * (ε / n) ^ α`. -/
theorem exists_averaging_and_graphLaplacian_approx_of_connected.{u, v}
    {X : Type v} [MetricSpace X] [MeasurableSpace X] [PreconnectedSpace X]
    {μ : Measure X} (hdiam : 1 ≤ Metric.ediam (Set.univ : Set X))
    (hpart : AdmitsArbitrarilySmallEquipartitions.{u} μ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : X → Set X) (S : X → Fin n → X),
      (∀ x : X, x ∈ N x) ∧
      (∀ x : X, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x : X, 0 < μ (N x) ∧ μ (N x) < ⊤) ∧
      (∀ (x : X) (j : Fin n), dist x (S x j) < ε) ∧
      (∀ x : X, Function.Injective (S x)) ∧
      (∀ (f : X → ℝ) (x : X), IntegrableOn f (N x) μ →
        BddAbove {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : X → ℝ) (C α : ℝ) (x : X), 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) μ →
        (∀ a b : X, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          C * (ε / n) ^ α) := by
  let r : ℝ := min (ε / 3) (1 / 3)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_le_eps : r ≤ ε / 3 := min_le_left _ _
  have hr_le_third : r ≤ 1 / 3 := min_le_right _ _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let σ : ℝ := r / (2 * n)
  have hσ_pos : 0 < σ := by positivity
  have hσ_lt_rn : σ < r / n := by
    rw [show σ = (r / n) / 2 by ring]
    exact half_lt_self (div_pos hr_pos hn_pos)
  have hσ_le_half_r : σ ≤ r / 2 := by
    rw [show σ = (r / 2) / n by ring]
    exact div_le_self (by positivity) (by exact_mod_cast hn)
  have hσ_lt_epsn : σ < ε / n := hσ_lt_rn.trans_le (div_le_div_of_nonneg_right
    (hr_le_eps.trans (by linarith)) hn_pos.le)
  rcases hpart.admitsEquipartitionOfDiam hσ_pos with
    ⟨ι, hcnt, _, P, hP_meas, hP_cov, hP_diam, hP_pos, hP_eq, hP_disj⟩
  have hrep : ∀ η : ι, ∃ z : X, z ∈ P η \ ⋃ (η' : ι) (_ : η' ≠ η), P η' :=
    fun η ↦ exists_mem_diff_iUnion_of_measure_pos (fun a ↦ (hP_pos a).1) hP_disj η
  choose rep hrep_mem hrep_notMem using hrep
  have hrep_inj : Function.Injective rep := by
    intro a b hab
    by_contra hne
    have hmem : rep b ∈ P a := hab ▸ hrep_mem a
    exact hrep_notMem b (Set.mem_iUnion₂.mpr ⟨a, hne, hmem⟩)
  have hP_dist : ∀ (η : ι) {a b : X}, a ∈ P η → b ∈ P η → dist a b ≤ σ := fun η a b ha hb ↦ by
    have hed : edist a b ≤ ENNReal.ofReal σ :=
      (Metric.edist_le_ediam_of_mem ha hb).trans (hP_diam η)
    rw [edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff hσ_pos.le).mp hed
  have hpt : ∀ (x : X) (j : Fin n), ∃ y : X, dist x y = (j : ℝ) * (r / n) := fun x j ↦ by
    refine exists_dist_eq_of_preconnected hdiam x (by positivity) ?_
    have hj_lt : (j : ℝ) < n := Nat.cast_lt.mpr j.isLt
    have hmul : (j : ℝ) * (r / n) < n * (r / n) :=
      mul_lt_mul_of_pos_right hj_lt (div_pos hr_pos hn_pos)
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  choose y hy_dist using hpt
  have hη : ∀ (x : X) (j : Fin n), ∃ η : ι, y x j ∈ P η := fun x j ↦
    Set.mem_iUnion.mp (hP_cov.symm ▸ Set.mem_univ (y x j))
  choose η hη_mem using hη
  have hη_inj : ∀ x : X, Function.Injective (η x) := by
    intro x j k hjk
    by_contra hne
    have hmem_k : y x k ∈ P (η x j) := hjk ▸ hη_mem x k
    have hdist_jk : dist (y x j) (y x k) ≤ σ := hP_dist (η x j) (hη_mem x j) hmem_k
    have htri : |dist (y x j) x - dist (y x k) x| ≤ dist (y x j) (y x k) :=
      abs_dist_sub_le (y x j) (y x k) x
    rw [dist_comm (y x j) x, dist_comm (y x k) x, hy_dist x j, hy_dist x k,
      ← sub_mul, abs_mul, abs_of_pos (div_pos hr_pos hn_pos)] at htri
    have hdiff_ge : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| := by
      have hj_ne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hle : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hcontra : r / n ≤ σ := (le_mul_of_one_le_left (div_pos hr_pos hn_pos).le hdiff_ge).trans
      (htri.trans hdist_jk)
    exact hσ_lt_rn.not_ge hcontra
  let N_cells : X → Fin n → Set X := fun x j ↦ P (η x j)
  let N : X → Set X := fun x ↦ ⋃ j : Fin n, N_cells x j
  let S : X → Fin n → X := fun x j ↦ rep (η x j)
  have hN_half : ∀ (x : X) {z : X}, z ∈ N x → dist x z < ε / 2 := by
    intro x z hz
    rcases Set.mem_iUnion.mp hz with ⟨j, hj⟩
    have hj_dist : dist (y x j) z ≤ σ := hP_dist (η x j) (hη_mem x j) hj
    have hyx : dist x (y x j) < r := by
      rw [hy_dist x j]
      calc
        (j : ℝ) * (r / n) < n * (r / n) :=
          mul_lt_mul_of_pos_right (Nat.cast_lt.mpr j.isLt) (div_pos hr_pos hn_pos)
        _ = r := mul_div_cancel₀ _ hn_pos.ne'
    calc
      dist x z ≤ dist x (y x j) + dist (y x j) z := dist_triangle x (y x j) z
      _ < r + σ := add_lt_add_of_lt_of_le hyx hj_dist
      _ ≤ r + r / 2 := add_le_add_right hσ_le_half_r r
      _ ≤ ε / 3 + (ε / 3) / 2 := by linarith
      _ = ε / 2 := by ring
  have hN_mem : ∀ x : X, x ∈ N x := fun x ↦ by
    let j₀ : Fin n := ⟨0, hn⟩
    refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
    have hy0 : y x j₀ = x := (dist_eq_zero.mp (by simpa [j₀] using hy_dist x j₀)).symm
    change x ∈ P (η x j₀)
    have hm := hη_mem x j₀
    rw [hy0] at hm
    exact hm
  have hN_diam : ∀ x : X, Metric.ediam (N x) ≤ ENNReal.ofReal ε := fun x ↦ by
    refine Metric.ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
    have hax : dist a x < ε / 2 := by rw [dist_comm]; exact hN_half x ha
    have hxb : dist x b < ε / 2 := hN_half x hb
    linarith [dist_triangle a x b]
  have hN_meas_pos : ∀ x : X, 0 < μ (N x) ∧ μ (N x) < ⊤ := fun x ↦ by
    let j₀ : Fin n := ⟨0, hn⟩
    have hpos_x : 0 < μ (N x) :=
      (hP_pos (η x j₀)).1.trans_le (measure_mono (Set.subset_iUnion (N_cells x) j₀))
    have htop_x : μ (N x) < ⊤ := by
      have hbi : N x = ⋃ j ∈ (Finset.univ : Finset (Fin n)), N_cells x j := by
        ext z; simp [N]
      rw [hbi]
      exact measure_biUnion_lt_top (Finset.finite_toSet _) fun j _ ↦ (hP_pos (η x j)).2
    exact ⟨hpos_x, htop_x⟩
  have hS_mem_cell : ∀ (x : X) (j : Fin n), S x j ∈ N_cells x j := fun x j ↦
    hrep_mem (η x j)
  have hS_ball : ∀ (x : X) (j : Fin n), dist x (S x j) < ε := fun x j ↦
    (hN_half x (Set.mem_iUnion.mpr ⟨j, hS_mem_cell x j⟩)).trans (half_lt_self hε)
  have hS_inj : ∀ x : X, Function.Injective (S x) := fun x ↦ hrep_inj.comp (hη_inj x)
  have hbound : ∀ (f : X → ℝ) (x : X), IntegrableOn f (N x) μ →
      BddAbove {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|} →
      |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
        sSup {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|} := by
    intro f x hf_int hbdd
    have hsub : ∀ (j : Fin n) {z : X}, z ∈ N_cells x j →
        |f (S x j) - f z| ∈ {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|} :=
      fun j z hz ↦ ⟨S x j, z, (hP_dist (η x j) (hS_mem_cell x j) hz).trans_lt hσ_lt_epsn, rfl⟩
    obtain ⟨hbdd_j, hsup_le⟩ := sSup_cell_osc_le hn N_cells S f x (hS_mem_cell x) hsub hbdd
    have hdisc := abs_discreteGraphLaplacian_sub_averagingLaplacian_le hn N_cells (S x) f x rfl
      (fun j ↦ hP_meas (η x j)) (fun j k hjk ↦ hP_disj ((hη_inj x).ne hjk))
      (fun j k ↦ hP_eq (η x j) (η x k)) (hN_meas_pos x).1 (hN_meas_pos x).2.ne hf_int hbdd_j
    rw [abs_sub_comm] at hdisc
    exact hdisc.trans hsup_le
  refine ⟨N, S, hN_mem, hN_diam, hN_meas_pos, hS_ball, hS_inj, hbound, ?_⟩
  intro f C α x hC hα hf_int hhold
  obtain ⟨hbdd, hsup⟩ := holder_sSup_le Set.univ x trivial f hC hα (div_pos hε hn_pos)
    fun a _ b _ ↦ hhold a b
  have hbdd' : BddAbove {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|} := by
    simpa only [Set.mem_univ, true_and] using hbdd
  have hsup' : sSup {r : ℝ | ∃ a b : X, dist a b < ε / n ∧ r = |f a - f b|} ≤ C * (ε / n) ^ α := by
    simpa only [Set.mem_univ, true_and] using hsup
  exact (hbound f x hf_int hbdd').trans hsup'

end DiscreteToAveraging

/-! ### 4. Self-Similar Cell Approximations Without Connectedness -/

section SelfSimilarApproximation

open Dynamics MeasureTheory Filter
open scoped Topology ENNReal NNReal

/-- Any hyperbolic IFS with a symbolic coding map onto a compact set `K` of extended diameter at
least `1` over a finite nonempty alphabet `Sigma` has `2 ≤ Fintype.card Sigma`. -/
theorem two_le_card_of_isHyperbolicIFSWith {Sigma X : Type*} [MetricSpace X] [Fintype Sigma]
    [Nonempty Sigma] {r : ℝ≥0} {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X}
    (hr : IsHyperbolicIFSWith r F) (hπ : IsCodingMap F K π) (hK_comp : IsCompact K)
    (hdiam : 1 ≤ Metric.ediam K) : 2 ≤ Fintype.card Sigma := by
  by_contra hlt
  have hcard_le : Fintype.card Sigma ≤ 1 := Nat.lt_succ_iff.mp (not_le.mp hlt)
  have hsub : Subsingleton Sigma := Fintype.card_le_one_iff_subsingleton.mp hcard_le
  obtain ⟨i₀⟩ := ‹Nonempty Sigma›
  have hK_eq : K = F i₀ '' K := by
    conv_lhs => rw [hπ.attractor_eq_iUnion]
    ext y
    simp only [Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨i, z, hzK, hiz⟩ ↦ ⟨z, hzK, hsub.elim i i₀ ▸ hiz⟩,
      fun ⟨z, hzK, hiz⟩ ↦ ⟨i₀, z, hzK, hiz⟩⟩
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hdiam_le : Metric.diam K ≤ (r : ℝ) * Metric.diam K := by
    conv_lhs => rw [hK_eq]
    exact (hr.lipschitzWith i₀).diam_image_le K hK_bdd
  have hdiam_zero : Metric.diam K = 0 := by
    nlinarith [Metric.diam_nonneg (s := K), NNReal.coe_lt_one.mpr hr.lt_one]
  have hediam_zero : Metric.ediam K = 0 := by
    rw [← ENNReal.ofReal_toReal hK_bdd.ediam_ne_top, ← Metric.diam, hdiam_zero, ENNReal.ofReal_zero]
  rw [hediam_zero] at hdiam
  exact one_pos.not_ge hdiam

private lemma exists_pow_ge_of_two_le (c : ℕ) (hc : 2 ≤ c) (n : ℕ) : ∃ k : ℕ, n ≤ c ^ k := by
  refine ⟨n, ?_⟩
  have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  exact h2.trans (Nat.pow_le_pow_left hc n)

private lemma exists_mem_ifsCell_sdiff_other {Sigma X : Type*}
    [MeasurableSpace X] [Fintype Sigma] [Nonempty Sigma]
    {F : Sigma → X → X} {K : Set X} {μ : Measure X}
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    {m : ℕ} (w : Word Sigma) (hw : w ∈ wordsOfLengthFinset Sigma m) :
    (ifsCell F K w \
      ⋃ (w' ∈ wordsOfLengthFinset Sigma m) (_ : w' ≠ w), ifsCell F K w').Nonempty := by
  have hpos : 0 < μ (ifsCell F K w) := by
    have hreal : 0 < μ.real (ifsCell F K w) := by
      rw [hcell w]
      exact pow_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _
    rw [Measure.real] at hreal
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
  have hle : μ (ifsCell F K w) ≤
      ∑ w' ∈ wordsOfLengthFinset Sigma m,
        μ (ifsCell F K w ∩ ⋃ (_ : w' ≠ w), ifsCell F K w') := by
    have hsub : ifsCell F K w ⊆
        ⋃ w' ∈ wordsOfLengthFinset Sigma m,
          ifsCell F K w ∩ ⋃ (_ : w' ≠ w), ifsCell F K w' := fun y hy ↦ by
      rcases Set.mem_iUnion₂.mp (hempty hy) with ⟨w', hw', h⟩
      rcases Set.mem_iUnion.mp h with ⟨hne, hy'⟩
      exact Set.mem_iUnion₂.mpr ⟨w', hw', hy, Set.mem_iUnion.mpr ⟨hne, hy'⟩⟩
    exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hzero : ∀ w' ∈ wordsOfLengthFinset Sigma m,
      μ (ifsCell F K w ∩ ⋃ (_ : w' ≠ w), ifsCell F K w') = 0 := fun w' hw' ↦ by
    by_cases hne : w' = w
    · subst hne; simp
    · have hlen : w.length = w'.length := by
        rw [mem_wordsOfLengthFinset_iff.mp hw, mem_wordsOfLengthFinset_iff.mp hw']
      simpa [hne] using hdisj w w' hlen (Ne.symm hne)
  simp only [Finset.sum_eq_zero hzero] at hle
  exact hpos.not_ge hle

/-- **Disjoint-cell metric-measure approximation without connectedness**: for any hyperbolic
injective IFS on a compact set `K` of extended diameter at least `1` and any probability measure
`μ` supported on `K` giving every `m`-cell mass `|Sigma|⁻¹ ^ m` with measure-zero overlaps
between distinct equal-length cells, for every `ε > 0` and `n ≥ 1`, there exist cell-union
neighborhoods `N` and injective sample maps `S` achieving the oscillation and Hölder bounds
without any connectedness assumption on `K`. -/
theorem exists_averaging_and_graphLaplacian_approx_of_disjointCells
    {Sigma X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype Sigma] [Nonempty Sigma]
    {r : ℝ≥0} {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X} {μ : Measure X}
    (hr : IsHyperbolicIFSWith r F) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hπ : IsCodingMap F K π) (hK_comp : IsCompact K)
    (hdiam : 1 ≤ Metric.ediam K)
    (hprob : IsProbabilityMeasure μ) (hcompl : μ Kᶜ = 0)
    (hcell : ∀ w : Word Sigma, μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length)
    (hdisj : ∀ w₁ w₂ : Word Sigma, w₁.length = w₂.length → w₁ ≠ w₂ →
      μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : X → Set X) (S : X → Fin n → X),
      (∀ x ∈ K, x ∈ N x) ∧
      (∀ x ∈ K, N x ⊆ Metric.ball x ε) ∧
      (∀ x : X, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x : X, 0 < μ (N x) ∧ μ (N x) < ⊤) ∧
      (∀ (x : X) (j : Fin n), S x j ∈ K) ∧
      (∀ x ∈ K, ∀ j : Fin n, dist x (S x j) < ε) ∧
      (∀ x : X, Function.Injective (S x)) ∧
      (∀ (f : X → ℝ) (x : X), x ∈ K → IntegrableOn f (N x) μ →
        BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : X → ℝ) (C α : ℝ) (x : X), x ∈ K → 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) μ →
        (∀ a ∈ K, ∀ b ∈ K, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          C * (ε / n) ^ α) := by
  classical
  have hcard2 : 2 ≤ Fintype.card Sigma := two_le_card_of_isHyperbolicIFSWith hr hπ hK_comp hdiam
  obtain ⟨k, hk⟩ := exists_pow_ge_of_two_le (Fintype.card Sigma) hcard2 n
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_ne : K.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty Sigma›
    exact ⟨π (fun _ ↦ i₀), hπ.mem_attractor _⟩
  let δ : ℝ := min (ε / 2) (ε / n)
  have hδ_pos : 0 < δ := lt_min (by positivity) (div_pos hε (Nat.cast_pos.mpr hn))
  have htend : Tendsto (fun m : ℕ ↦ (r : ℝ) ^ m * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r.coe_nonneg
      (NNReal.coe_lt_one.mpr hr.lt_one)).mul_const (Metric.diam K)
  obtain ⟨m, hm_lt⟩ := ((tendsto_order.mp htend).2 δ hδ_pos).exists
  have hm_diam : (r : ℝ) ^ m * Metric.diam K < δ := hm_lt
  have hcell_diam_lt : ∀ w : Word Sigma, w.length = m + k →
      Metric.diam (ifsCell F K w) < δ := fun w hw ↦ by
    have hpow : (r : ℝ) ^ (m + k) ≤ (r : ℝ) ^ m :=
      pow_le_pow_of_le_one r.coe_nonneg (NNReal.coe_lt_one.mpr hr.lt_one).le (Nat.le_add_right m k)
    calc
      Metric.diam (ifsCell F K w) ≤ (r : ℝ) ^ w.length * Metric.diam K :=
        diam_ifsCell_le hr hK_bdd w
      _ = (r : ℝ) ^ (m + k) * Metric.diam K := by rw [hw]
      _ ≤ (r : ℝ) ^ m * Metric.diam K :=
        mul_le_mul_of_nonneg_right hpow Metric.diam_nonneg
      _ < δ := hm_diam
  have hbig_diam_lt : ∀ w : Word Sigma, w.length = m →
      Metric.diam (ifsCell F K w) < ε / 2 := fun w hw ↦
    (diam_ifsCell_le hr hK_bdd w).trans_lt (hw ▸ hm_diam.trans_le (min_le_left _ _))
  have hk_card : n ≤ (wordsOfLengthFinset Sigma k).card := by
    simpa [card_wordsOfLengthFinset] using hk
  have hcov_m : K = ⋃ w ∈ wordsOfLength Sigma m, ifsCell F K w :=
    attractor_eq_iUnion_ifsCell hπ.attractor_eq_iUnion m
  have hw₀ : ∀ x : X, ∃ w : Word Sigma, w.length = m ∧ (x ∈ K → x ∈ ifsCell F K w) := fun x ↦ by
    by_cases hxK : x ∈ K
    · rcases Set.mem_iUnion₂.mp (hcov_m ▸ hxK) with ⟨w, hw, hxw⟩
      exact ⟨w, mem_wordsOfLength_iff.mp hw, fun _ ↦ hxw⟩
    · refine ⟨List.replicate m (Classical.arbitrary Sigma), List.length_replicate,
        fun hx ↦ (hxK hx).elim⟩
  choose w₀ hw₀_len hw₀_mem using hw₀
  have hux : ∀ x : X, ∃ u : Word Sigma, u.length = k ∧
      (x ∈ K → x ∈ ifsCell F K (w₀ x ++ u)) := fun x ↦ by
    by_cases hxK : x ∈ K
    · rcases hw₀_mem x hxK with ⟨z, hzK, hxz⟩
      have hcov_k : K = ⋃ u ∈ wordsOfLength Sigma k, ifsCell F K u :=
        attractor_eq_iUnion_ifsCell hπ.attractor_eq_iUnion k
      rcases Set.mem_iUnion₂.mp (hcov_k ▸ hzK) with ⟨u, hu, hzu⟩
      refine ⟨u, mem_wordsOfLength_iff.mp hu, fun _ ↦ ?_⟩
      rw [ifsCell_append]
      exact ⟨z, hzu, hxz⟩
    · refine ⟨List.replicate k (Classical.arbitrary Sigma), List.length_replicate,
        fun hx ↦ (hxK hx).elim⟩
  choose ux hux_len hux_mem using hux
  have hux_fin : ∀ x : X, ux x ∈ wordsOfLengthFinset Sigma k := fun x ↦
    mem_wordsOfLengthFinset_iff.mpr (hux_len x)
  have hcard_erase : ∀ x : X,
      n - 1 ≤ ((wordsOfLengthFinset Sigma k).erase (ux x)).card := fun x ↦ by
    rw [Finset.card_erase_of_mem (hux_fin x)]
    exact Nat.sub_le_sub_right hk_card 1
  let restEqv : ∀ x : X,
      Fin ((wordsOfLengthFinset Sigma k).erase (ux x)).card ≃
        ((wordsOfLengthFinset Sigma k).erase (ux x)) :=
    fun x ↦ (Finset.equivFin ((wordsOfLengthFinset Sigma k).erase (ux x))).symm
  let subWord : X → Fin n → Word Sigma := fun x j ↦
    if hj : j.1 = 0 then ux x
    else (restEqv x ⟨j.1 - 1, lt_of_lt_of_le (by have := j.isLt; omega) (hcard_erase x)⟩).1
  have hsubWord_mem : ∀ (x : X) (j : Fin n), subWord x j ∈ wordsOfLengthFinset Sigma k :=
    fun x j ↦ by
    dsimp only [subWord]; split_ifs with hj
    · exact hux_fin x
    · exact Finset.erase_subset _ _ (restEqv x _).2
  have hsubWord_len : ∀ (x : X) (j : Fin n), (subWord x j).length = k := fun x j ↦
    mem_wordsOfLengthFinset_iff.mp (hsubWord_mem x j)
  have hsubWord_inj : ∀ x : X, Function.Injective (subWord x) := by
    intro x a b hab
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (ha0.trans hb0.symm)
    · exfalso; simp only [subWord, ha0, hb0, ↓reduceDIte] at hab
      have hm := (restEqv x ⟨b.1 - 1, lt_of_lt_of_le (by have := b.isLt; omega) (hcard_erase x)⟩).2
      rw [← hab] at hm; exact Finset.notMem_erase _ _ hm
    · exfalso; simp only [subWord, ha0, hb0, ↓reduceDIte] at hab
      have hm := (restEqv x ⟨a.1 - 1, lt_of_lt_of_le (by have := a.isLt; omega) (hcard_erase x)⟩).2
      rw [hab] at hm; exact Finset.notMem_erase _ _ hm
    · simp only [subWord, ha0, hb0, ↓reduceDIte] at hab
      have hval := congrArg Fin.val ((restEqv x).injective (Subtype.ext hab))
      dsimp only at hval; exact Fin.ext (by omega)
  have hrep : ∀ w : wordsOfLengthFinset Sigma (m + k),
      ∃ z : X, z ∈ ifsCell F K w.1 \
        ⋃ (w' ∈ wordsOfLengthFinset Sigma (m + k)) (_ : w' ≠ w.1), ifsCell F K w' :=
    fun w ↦ exists_mem_ifsCell_sdiff_other hcell hdisj w.1 w.2
  choose rep hrep_mem hrep_notMem using hrep
  have hrep_inj : Function.Injective rep := by
    intro a b hab; by_contra hne
    exact hrep_notMem b (Set.mem_iUnion₂.mpr
      ⟨a.1, a.2, Set.mem_iUnion.mpr ⟨fun h ↦ hne (Subtype.ext h), hab ▸ hrep_mem a⟩⟩)
  let W : X → Fin n → Word Sigma := fun x j ↦ w₀ x ++ subWord x j
  have hW_len : ∀ (x : X) (j : Fin n), (W x j).length = m + k := fun x j ↦ by
    simp [W, hw₀_len x, hsubWord_len x j]
  have hW_mem : ∀ (x : X) (j : Fin n), W x j ∈ wordsOfLengthFinset Sigma (m + k) := fun x j ↦
    mem_wordsOfLengthFinset_iff.mpr (hW_len x j)
  have hW_inj : ∀ x : X, Function.Injective (W x) := fun x a b hab ↦
    hsubWord_inj x (List.append_cancel_left hab)
  let N_cells : X → Fin n → Set X := fun x j ↦ ifsCell F K (W x j)
  let N : X → Set X := fun x ↦ ⋃ j : Fin n, N_cells x j
  let S : X → Fin n → X := fun x j ↦ rep ⟨W x j, hW_mem x j⟩
  have hN_sub_union : ∀ x : X, N x ⊆ ifsCell F K (w₀ x) := fun x ↦
    Set.iUnion_subset fun j y hy ↦ by
      change y ∈ ifsCell F K (w₀ x ++ subWord x j) at hy
      rw [ifsCell_append, ifsCell_def] at hy; rw [ifsCell_def]
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨z, ifsCell_subset_of_mapsTo hπ.image_subset (subWord x j) hz, rfl⟩
  have hN_sub_K : ∀ x : X, N x ⊆ K := fun x ↦
    (hN_sub_union x).trans (ifsCell_subset_of_mapsTo hπ.image_subset (w₀ x))
  have hN_mem_K : ∀ x ∈ K, x ∈ N x := fun x hxK ↦ by
    let j₀ : Fin n := ⟨0, hn⟩
    refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
    change x ∈ ifsCell F K (w₀ x ++ subWord x j₀)
    have hj₀ : subWord x j₀ = ux x := by simp [subWord, j₀]
    rw [hj₀]; exact hux_mem x hxK
  have hN_ball_K : ∀ x ∈ K, N x ⊆ Metric.ball x ε := fun x hxK y hy ↦ by
    rw [Metric.mem_ball]
    exact (Metric.dist_le_diam_of_mem (isCompact_ifsCell hF_cont hK_comp (w₀ x)).isBounded
      (hN_sub_union x hy) (hw₀_mem x hxK)).trans_lt
      ((hbig_diam_lt (w₀ x) (hw₀_len x)).trans (half_lt_self hε))
  have hN_diam : ∀ x : X, Metric.ediam (N x) ≤ ENNReal.ofReal ε := fun x ↦ by
    refine (Metric.ediam_mono (hN_sub_union x)).trans ?_
    have hbig_bdd := (isCompact_ifsCell hF_cont hK_comp (w₀ x)).isBounded
    rw [← ENNReal.ofReal_toReal hbig_bdd.ediam_ne_top, ← Metric.diam]
    exact ENNReal.ofReal_le_ofReal ((hbig_diam_lt (w₀ x) (hw₀_len x)).le.trans (half_le_self hε.le))
  have hN_meas : ∀ (x : X) (j : Fin n), MeasurableSet (N_cells x j) := fun x j ↦
    (isCompact_ifsCell hF_cont hK_comp (W x j)).isClosed.measurableSet
  have hN_eq : ∀ (x : X) (j l : Fin n), μ (N_cells x j) = μ (N_cells x l) := fun x j l ↦ by
    have hr1 := hcell (W x j); have hr2 := hcell (W x l)
    rw [hW_len x j] at hr1; rw [hW_len x l] at hr2
    rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top μ _),
      hr1, hr2]
  have hN_disj : ∀ x : X, Pairwise fun j l ↦ μ (N_cells x j ∩ N_cells x l) = 0 := fun x j l hjl ↦
    hdisj (W x j) (W x l) ((hW_len x j).trans (hW_len x l).symm) ((hW_inj x).ne hjl)
  have hN_meas_pos : ∀ x : X, 0 < μ (N x) ∧ μ (N x) < ⊤ := fun x ↦ by
    let j₀ : Fin n := ⟨0, hn⟩
    have hcell_pos : 0 < μ (N_cells x j₀) := by
      have hreal : 0 < μ.real (N_cells x j₀) := by
        rw [hcell (W x j₀)]
        exact pow_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) _
      rw [Measure.real] at hreal; exact (ENNReal.toReal_pos_iff.mp hreal).1
    have hμK_top : μ K < ⊤ := by
      have hadd := measure_add_measure_compl (μ := μ) hK_comp.isClosed.measurableSet
      rw [hcompl, add_zero, measure_univ] at hadd
      exact hadd ▸ ENNReal.one_lt_top
    exact ⟨hcell_pos.trans_le (measure_mono (Set.subset_iUnion (N_cells x) j₀)),
      (measure_mono (hN_sub_K x)).trans_lt hμK_top⟩
  have hS_mem_cell : ∀ (x : X) (j : Fin n), S x j ∈ N_cells x j := fun x j ↦
    hrep_mem ⟨W x j, hW_mem x j⟩
  have hS_mem_K : ∀ (x : X) (j : Fin n), S x j ∈ K := fun x j ↦
    hN_sub_K x (Set.mem_iUnion.mpr ⟨j, hS_mem_cell x j⟩)
  have hS_ball_K : ∀ x ∈ K, ∀ j : Fin n, dist x (S x j) < ε := fun x hxK j ↦
    Metric.mem_ball'.mp (hN_ball_K x hxK (Set.mem_iUnion.mpr ⟨j, hS_mem_cell x j⟩))
  have hS_inj : ∀ x : X, Function.Injective (S x) := fun x a b hab ↦
    hW_inj x (congrArg Subtype.val (hrep_inj hab))
  have hbound : ∀ (f : X → ℝ) (x : X), x ∈ K → IntegrableOn f (N x) μ →
      BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} →
      |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
        sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} := by
    intro f x _ hf_int hbdd
    have hsub : ∀ (j : Fin n) {z : X}, z ∈ N_cells x j →
        |f (S x j) - f z| ∈ {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} :=
      fun j z hz ↦ ⟨S x j, hS_mem_K x j, z, hN_sub_K x (Set.mem_iUnion.mpr ⟨j, hz⟩),
        (Metric.dist_le_diam_of_mem (isCompact_ifsCell hF_cont hK_comp (W x j)).isBounded
          (hS_mem_cell x j) hz).trans_lt
          ((hcell_diam_lt (W x j) (hW_len x j)).trans_le (min_le_right _ _)), rfl⟩
    have hbdd_j : ∀ j : Fin n, BddAbove ((fun y ↦ |f (S x j) - f y|) '' N_cells x j) :=
      fun j ↦ hbdd.mono fun _ ⟨y, hy, hr'⟩ ↦ hr' ▸ hsub j hy
    have hsup_le :
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
          (fun j ↦ sSup ((fun y ↦ |f (S x j) - f y|) '' N_cells x j)) ≤
            sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} :=
      Finset.sup'_le _ _ fun j _ ↦ csSup_le ⟨|f (S x j) - f (S x j)|, S x j, hS_mem_cell x j, rfl⟩
        fun _ ⟨y, hy, hr'⟩ ↦ hr' ▸ le_csSup hbdd (hsub j hy)
    have hdisc := abs_discreteGraphLaplacian_sub_averagingLaplacian_le hn N_cells (S x) f x rfl
      (hN_meas x) (hN_disj x) (hN_eq x) (hN_meas_pos x).1 (hN_meas_pos x).2.ne hf_int hbdd_j
    rw [abs_sub_comm] at hdisc
    exact hdisc.trans hsup_le
  refine ⟨N, S, hN_mem_K, hN_ball_K, hN_diam, hN_meas_pos, hS_mem_K, hS_ball_K, hS_inj, hbound, ?_⟩
  intro f C α x hxK hC hα hf_int hhold
  obtain ⟨hbdd, hsup⟩ := holder_sSup_le K x hxK f hC hα (div_pos hε (Nat.cast_pos.mpr hn)) hhold
  exact (hbound f x hxK hf_int hbdd).trans hsup

private lemma measure_image_eq_of_nullOverlap {Sigma X : Type*} [MeasurableSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {weights : Sigma → ℝ} {μ : Measure X}
    (hinj : IsInjectiveIFS F)
    (hV₀ : ∀ i j : Sigma, i ≠ j → F i '' K ∩ F j '' K ⊆ F i '' V₀)
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ)
    (i : Sigma) {s : Set X} (hsK : s ⊆ K) (hmeas : MeasurableSet (F i '' s)) :
    μ (F i '' s) = ENNReal.ofReal (weights i) * μ s := by
  classical
  rw [hμ.measure_eq_sum hmeas, Finset.sum_eq_single i]
  · rw [Set.preimage_image_eq s (hinj i)]
  · intro j _ hji
    have hsub : F j ⁻¹' (F i '' s) ⊆ Kᶜ ∪ V₀ := fun y hy ↦ by
      by_cases hyK : y ∈ K
      · right; rcases hy with ⟨z, hzs, hfz⟩
        rcases hV₀ j i hji ⟨⟨y, hyK, rfl⟩, ⟨z, hsK hzs, hfz⟩⟩ with ⟨v, hv, hfv⟩
        exact hinj j hfv ▸ hv
      · exact Or.inl hyK
    have hzero : μ (F j ⁻¹' (F i '' s)) = 0 :=
      le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans
        (by rw [hμ.measure_compl, hμ.measure_boundary, add_zero]))) zero_le
    rw [hzero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma measureReal_ifsCell_of_uniform_nullOverlap
    {Sigma X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {π : (ℕ → Sigma) → X} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K)
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hV₀ : ∀ i j : Sigma, i ≠ j → F i '' K ∩ F j '' K ⊆ F i '' V₀)
    (hμ : IsSelfSimilarMeasure F K V₀ (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    (w : Word Sigma) :
    μ.real (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length := by
  have := hμ.isProbabilityMeasure
  have hword : ∀ u : Word Sigma,
      μ (wordMap F u '' K) = ENNReal.ofReal ((Fintype.card Sigma : ℝ)⁻¹ ^ u.length) * μ K := by
    intro u
    induction u with
    | nil => simp
    | cons i u ih =>
      have hi_meas : MeasurableSet (F i '' (wordMap F u '' K)) :=
        ((hK_comp.image (continuous_wordMap hF_cont u)).image (hF_cont i)).isClosed.measurableSet
      rw [wordMap_cons, Set.image_comp,
        measure_image_eq_of_nullOverlap hinj hV₀ hμ i
          (ifsCell_def F K u ▸ ifsCell_subset_of_mapsTo hπ.image_subset u) hi_meas,
        ih, List.length_cons, pow_succ', ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hμK : μ K = 1 := by
    have hadd := measure_add_measure_compl (μ := μ) hK_comp.isClosed.measurableSet
    rw [hμ.measure_compl, add_zero, measure_univ] at hadd; exact hadd
  rw [Measure.real, ifsCell_def, hword w, hμK, mul_one, ENNReal.toReal_ofReal (by positivity)]

/-- Equal-length distinct IFS cells intersect in measure zero whenever pairwise branch overlaps
`F i '' K ∩ F j '' K` lie in `F i '' V₀` for a `μ`-null set `V₀` (including non-p.c.f. fractals
with infinite overlap sets `V₀` such as the Sierpiński carpet). -/
theorem measure_ifsCell_inter_eq_zero_of_nullOverlap
    {Sigma X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [Fintype Sigma]
    {F : Sigma → X → X} {K V₀ : Set X} {π : (ℕ → Sigma) → X}
    {weights : Sigma → ℝ} {μ : Measure X}
    (hF_cont : ∀ i : Sigma, Continuous (F i)) (hK_comp : IsCompact K)
    (hπ : IsCodingMap F K π) (hinj : IsInjectiveIFS F)
    (hV₀ : ∀ i j : Sigma, i ≠ j → F i '' K ∩ F j '' K ⊆ F i '' V₀)
    (hμ : IsSelfSimilarMeasure F K V₀ weights μ)
    {w₁ w₂ : Word Sigma} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    μ (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0 := by
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => exact (hne rfl).elim | cons _ _ => simp at hlen
  | cons a u₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b u₂ =>
      have hulen : u₁.length = u₂.length := Nat.succ.inj hlen
      by_cases hab : a = b
      · subst hab
        have h_eq : ifsCell F K (a :: u₁) ∩ ifsCell F K (a :: u₂) =
            F a '' (ifsCell F K u₁ ∩ ifsCell F K u₂) := by
          rw [ifsCell_cons, ifsCell_cons, Set.image_inter (hinj a)]
        have hmeas_img : MeasurableSet (F a '' (ifsCell F K u₁ ∩ ifsCell F K u₂)) :=
          (((isCompact_ifsCell hF_cont hK_comp u₁).inter
            (isCompact_ifsCell hF_cont hK_comp u₂)).image (hF_cont a)).isClosed.measurableSet
        rw [h_eq, measure_image_eq_of_nullOverlap hinj hV₀ hμ a
            (Set.inter_subset_left.trans (ifsCell_subset_of_mapsTo hπ.image_subset u₁)) hmeas_img,
          ih hulen (fun h ↦ hne (congr_arg (a :: ·) h)), mul_zero]
      · have hsub : ifsCell F K (a :: u₁) ∩ ifsCell F K (b :: u₂) ⊆ F a '' K ∩ F b '' K :=
          Set.inter_subset_inter
            (ifsCell_cons F K a u₁ ▸ Set.image_mono (ifsCell_subset_of_mapsTo hπ.image_subset u₁))
            (ifsCell_cons F K b u₂ ▸ Set.image_mono (ifsCell_subset_of_mapsTo hπ.image_subset u₂))
        have hmeas : MeasurableSet (F a '' K ∩ F b '' K) :=
          ((hK_comp.image (hF_cont a)).inter (hK_comp.image (hF_cont b))).isClosed.measurableSet
        have hzero_top : μ (F a '' K ∩ F b '' K) = 0 := by
          rw [hμ.measure_eq_sum hmeas]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hsub_i : F i ⁻¹' (F a '' K ∩ F b '' K) ⊆ Kᶜ ∪ V₀ := fun y hy ↦ by
            by_cases hyK : y ∈ K
            · right; by_cases hia : i = a
              · subst hia; rcases hV₀ i b hab hy with ⟨v, hv, hfv⟩; exact hinj i hfv ▸ hv
              · rcases hV₀ i a hia ⟨⟨y, hyK, rfl⟩, hy.1⟩ with ⟨v, hv, hfv⟩; exact hinj i hfv ▸ hv
            · exact Set.mem_union_left _ hyK
          have hi_zero : μ (F i ⁻¹' (F a '' K ∩ F b '' K)) = 0 :=
            le_antisymm ((measure_mono hsub_i).trans ((measure_union_le _ _).trans
              (by rw [hμ.measure_compl, hμ.measure_boundary, add_zero]))) bot_le
          rw [hi_zero, mul_zero]
        exact le_antisymm ((measure_mono hsub).trans hzero_top.le) bot_le

/-- **Self-similar approximation theorem with arbitrary null overlap set `V₀`**: extends
`exists_averaging_and_graphLaplacian_approx_of_selfSimilar` to any `V₀ : Set X` satisfying
`F i '' K ∩ F j '' K ⊆ F i '' V₀` for `i ≠ j` and `μ V₀ = 0`, covering non-p.c.f. fractals
with infinite overlap sets `V₀` (such as the Sierpiński carpet with `V₀ = ∂([0, 1]²)`). -/
theorem exists_averaging_and_graphLaplacian_approx_of_selfSimilar_nullOverlap
    {Sigma X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype Sigma] [Nonempty Sigma]
    {r : ℝ≥0} {F : Sigma → X → X} {K V₀ : Set X} {π : (ℕ → Sigma) → X} {μ : Measure X}
    (hr : IsHyperbolicIFSWith r F) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hinj : IsInjectiveIFS F) (hπ : IsCodingMap F K π) (hK_comp : IsCompact K)
    (hdiam : 1 ≤ Metric.ediam K)
    (hV₀ : ∀ i j : Sigma, i ≠ j → F i '' K ∩ F j '' K ⊆ F i '' V₀)
    (hμ : IsSelfSimilarMeasure F K V₀ (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : X → Set X) (S : X → Fin n → X),
      (∀ x ∈ K, x ∈ N x) ∧
      (∀ x ∈ K, N x ⊆ Metric.ball x ε) ∧
      (∀ x : X, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x : X, 0 < μ (N x) ∧ μ (N x) < ⊤) ∧
      (∀ (x : X) (j : Fin n), S x j ∈ K) ∧
      (∀ x ∈ K, ∀ j : Fin n, dist x (S x j) < ε) ∧
      (∀ x : X, Function.Injective (S x)) ∧
      (∀ (f : X → ℝ) (x : X), x ∈ K → IntegrableOn f (N x) μ →
        BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : X → ℝ) (C α : ℝ) (x : X), x ∈ K → 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) μ →
        (∀ a ∈ K, ∀ b ∈ K, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          C * (ε / n) ^ α) :=
  exists_averaging_and_graphLaplacian_approx_of_disjointCells hr hF_cont hπ hK_comp hdiam
    hμ.isProbabilityMeasure hμ.measure_compl
    (measureReal_ifsCell_of_uniform_nullOverlap hF_cont hK_comp hπ hinj hV₀ hμ)
    (fun _ _ hlen hne ↦
      measure_ifsCell_inter_eq_zero_of_nullOverlap hF_cont hK_comp hπ hinj hV₀ hμ hlen hne)
    hε hn

/-- **Self-similar approximation theorem without connectedness**: under `IsHyperbolicIFSWith r F`,
`IsInjectiveIFS F`, `IsCodingMap F K π`, `IsCompact K`, `1 ≤ Metric.ediam K`, and uniform
`IsSelfSimilarMeasure` on `(K, ifsBoundary F K π)` with continuous branch maps,
`2 ≤ Fintype.card Sigma` and for every `ε > 0` and `n ≥ 1`, there exist cell-union neighborhoods
`N : X → Set X` (`x ∈ N x` for `x ∈ K`, `N x ⊆ Metric.ball x ε` for `x ∈ K`,
`Metric.ediam (N x) ≤ ENNReal.ofReal ε`, `0 < μ (N x) < ⊤`) and injective sample maps
`S : X → Fin n → X` (`S x j ∈ K` and `dist x (S x j) < ε` for `x ∈ K`) giving the oscillation
bound over `K` and its Hölder corollary `C * (ε / n) ^ α` without any connectedness assumption on
`K`. -/
theorem exists_averaging_and_graphLaplacian_approx_of_selfSimilar
    {Sigma X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype Sigma] [Nonempty Sigma]
    {r : ℝ≥0} {F : Sigma → X → X} {K : Set X} {π : (ℕ → Sigma) → X} {μ : Measure X}
    (hr : IsHyperbolicIFSWith r F) (hF_cont : ∀ i : Sigma, Continuous (F i))
    (hinj : IsInjectiveIFS F) (hπ : IsCodingMap F K π) (hK_comp : IsCompact K)
    (hdiam : 1 ≤ Metric.ediam K)
    (hμ : IsSelfSimilarMeasure F K (ifsBoundary F K π) (fun _ ↦ (Fintype.card Sigma : ℝ)⁻¹) μ)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : X → Set X) (S : X → Fin n → X),
      (∀ x ∈ K, x ∈ N x) ∧
      (∀ x ∈ K, N x ⊆ Metric.ball x ε) ∧
      (∀ x : X, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x : X, 0 < μ (N x) ∧ μ (N x) < ⊤) ∧
      (∀ (x : X) (j : Fin n), S x j ∈ K) ∧
      (∀ x ∈ K, ∀ j : Fin n, dist x (S x j) < ε) ∧
      (∀ x : X, Function.Injective (S x)) ∧
      (∀ (f : X → ℝ) (x : X), x ∈ K → IntegrableOn f (N x) μ →
        BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : X → ℝ) (C α : ℝ) (x : X), x ∈ K → 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) μ →
        (∀ a ∈ K, ∀ b ∈ K, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          C * (ε / n) ^ α) :=
  exists_averaging_and_graphLaplacian_approx_of_selfSimilar_nullOverlap hr hF_cont hinj hπ hK_comp
    hdiam
    (fun i j hij ↦ by
      have h1 := ifsCell_inter_ifsCell_eq_of_ne hπ hinj (w₁ := [i]) (w₂ := [j]) rfl
        (fun h ↦ hij (List.cons.inj h).1)
      simpa [ifsCell_singleton, wordMap_singleton] using h1.trans_subset Set.inter_subset_left)
    hμ hε hn

end SelfSimilarApproximation

end Papers.arxiv_2406_19510

end
