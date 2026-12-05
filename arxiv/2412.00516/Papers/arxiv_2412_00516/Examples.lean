module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00516.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Papers.arxiv_2412_00516.BeckmannDuality
import Papers.arxiv_2412_00516.MainTheorems
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Exact Solutions for Ordered Measures and Basic First-Order Distributional Loads

Subsections 4.1 and 4.4 of *Kantorovich-Rubinstein duality theory for the Hessian*
(`arXiv:2412.00516v3`) by Karol Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Ordered probability measures ($\mu \preceq_c \nu$)**: quadratic half-norm potential
   `quadHalfPotential`, lifted martingale equilibrium plan `orderedThreePlan`, joint optimality and
   half-variance-gap energy formulas, uniqueness of the minimal-variance convex-order dominant
   $\rho = \nu$, positive-semidefinite characterization of optimal Beckmann matrix measures, and
   the four-corner square example exhibiting a unique optimal equilibrium three-plan alongside
   distinct optimal positive semidefinite Beckmann measures.
2. **Basic first-order distributional loads ($f^{x,y,z}$)**: positive/negative semidefiniteness of
   endpoint two-bar measures (`z = y` and `z = x`), optimality of `twoBarMeasure x y z` and exact
   equality `hessianKRValue (basicPointLoad x y z) = cost3 x y z` for $z \in B\bigl(\frac{x+y}{2},
   \frac{\|x-y\|}{2}\bigr)$, and outside the diameter ball: exact value
   `hessianKRValue (basicPointLoad x y z) = ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖ < cost3 x y z`,
   strict suboptimality of `twoBarMeasure x y z` off the affine line `affineSpan ℝ {x, y}`, and
   collinear-extension cancellation optimality when $z \in \mathrm{aff}\{x, y\}$.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 4.1 (lines 1308–1372), Eq. `(4.1)` `\label{optichoice}`, Proposition 4.1
  `\label{positive}`, and Remark 4.1: `quadHalfPotential`, `orderedThreePlan`,
  `isOptimal_quadHalfPotential_and_orderedThreePlan`,
  `hessianKRValue_eq_half_variance_sub_of_convexOrder`,
  `ot3Value_eq_half_variance_sub_of_convexOrder`,
  `measureVariance_eq_minVarValue_iff_eq_of_convexOrder`,
  `beckmannEnergy_eq_beckmannValue_iff_isPSDMatrixMeasure_of_convexOrder`,
  `ae_trd_eq_snd_of_optimal_threePlan_convexOrder`,
  `existsUnique_optimal_threePlan_dirac`, `squareCornerMeasure`,
  `existsUnique_optimal_threePlan_squareCorner`,
  `exists_two_distinct_optimal_psd_beckmann_squareCorner`.
* Subsection 4.4 (lines 1664–1694), Proposition 4.4 `\label{optibasic}`, and Remark 4.5:
  `isPSDMatrixMeasure_twoBarMeasure_right`, `isPSDMatrixMeasure_neg_twoBarMeasure_left`,
  `exists_hasOneLipGrad_eval_basicPointLoad_eq_cost3`,
  `twoBarMeasure_optimal_and_hessianKRValue_eq_cost3`,
  `hessianKRValue_basicPointLoad_of_notMem_diameterBall`,
  `twoBarMeasure_strict_suboptimal_of_notMem_diameterBall_notMem_affineSpan`,
  `twoBarMeasure_optimal_of_notMem_diameterBall_mem_affineSpan`,
  `beckmannEnergy_twoBarMeasure_eq_beckmannValue_iff_of_notMem_diameterBall`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Quadratic Potential and Positive Semidefinite Matrix-Measure Helpers -/

section QuadHalfPotentialAndPSDHelpers

/-- Canonical isotropic quadratic potential $u(x) = \frac{1}{2}\|x\|^2$ on $\mathbb{R}^d$. -/
noncomputable def quadHalfPotential {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x‖ ^ 2 / 2

/-- Definitional unfolding of `quadHalfPotential`. -/
lemma quadHalfPotential_def {d : ℕ} :
    (quadHalfPotential : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ ‖x‖ ^ 2 / 2 := by rfl

/-- Pointwise evaluation of `quadHalfPotential`. -/
@[simp, grind =]
lemma quadHalfPotential_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    quadHalfPotential x = ‖x‖ ^ 2 / 2 := by rfl

/-- Smoothness of `quadHalfPotential`. -/
theorem contDiff_quadHalfPotential {d : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (quadHalfPotential : EuclideanSpace ℝ (Fin d) → ℝ) :=
  (contDiff_norm_sq ℝ).div_const 2

private lemma hasGradientAt_of_hasFDerivAt {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {u v : EuclideanSpace ℝ (Fin d)}
    (hf : HasFDerivAt f (toDual ℝ (EuclideanSpace ℝ (Fin d)) u) v) :
    HasGradientAt f u v :=
  hasGradientAt_iff_hasFDerivAt.mpr hf

private lemma hasFDerivAt_quadHalfPotential {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt quadHalfPotential (toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
    convert (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv _ using 1
    · ext y; exact (real_inner_self_eq_norm_sq y).symm
    · ext v; simp [real_inner_comm x v]; ring
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ)⁻¹ * ‖y‖ ^ 2)
      ((2 : ℝ)⁻¹ • ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x :=
    hsq.const_mul (2 : ℝ)⁻¹
  have hdiv' : HasFDerivAt quadHalfPotential
      ((2 : ℝ)⁻¹ • ((2 : ℝ) • toDual ℝ (EuclideanSpace ℝ (Fin d)) x)) x :=
    hdiv.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by rw [quadHalfPotential_apply]; ring)
  exact hdiv'.congr_fderiv (by ext v; simp [smul_smul])

/-- The Euclidean gradient of `quadHalfPotential` is the identity map $\nabla u(x) = x$. -/
@[simp]
theorem gradient_quadHalfPotential {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient quadHalfPotential x = x :=
  HasGradientAt.gradient (hasGradientAt_of_hasFDerivAt (hasFDerivAt_quadHalfPotential x))

/-- The gradient of `quadHalfPotential` is $1$-Lipschitz. -/
theorem lipschitzWith_gradient_quadHalfPotential {d : ℕ} :
    LipschitzWith 1 (gradient (quadHalfPotential : EuclideanSpace ℝ (Fin d) → ℝ)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simp [gradient_quadHalfPotential]

/-- `quadHalfPotential` satisfies `MeasureTheory.HasOneLipGrad`. -/
theorem hasOneLipGrad_quadHalfPotential {d : ℕ} :
    MeasureTheory.HasOneLipGrad (quadHalfPotential : EuclideanSpace ℝ (Fin d) → ℝ) :=
  MeasureTheory.hasOneLipGrad_iff.mpr
    ⟨contDiff_quadHalfPotential, lipschitzWith_gradient_quadHalfPotential⟩

/-- The classical Hessian matrix of `quadHalfPotential` is the $d \times d$ identity matrix
everywhere. -/
@[simp]
theorem hessianMatrix_quadHalfPotential {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix quadHalfPotential x = 1 := by
  let E := EuclideanSpace ℝ (Fin d)
  ext i j
  rw [hessianMatrix_apply]
  have h1 : (fun y : E ↦ fderiv ℝ quadHalfPotential y (EuclideanSpace.single i 1)) =
      fun y : E ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i y := by
    funext y
    rw [(hasFDerivAt_quadHalfPotential y).fderiv, toDual_apply_apply,
      EuclideanSpace.inner_single_right]
    simp
  rw [h1, (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d ↦ ℝ) i).fderiv]
  simp [Matrix.one_apply]

/-- Bregman identity for `quadHalfPotential`:
$u(y) - (u(x) + \langle \nabla u(x), y - x \rangle) = \frac{1}{2}\|y - x\|^2$. -/
theorem quadHalfPotential_bregman_eq {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    quadHalfPotential y -
      (quadHalfPotential x + ⟪gradient quadHalfPotential x, y - x⟫) = ‖y - x‖ ^ 2 / 2 := by
  rw [quadHalfPotential_apply, quadHalfPotential_apply, gradient_quadHalfPotential,
    norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

private lemma pairMatrix_one_eq_trace_univ {d : ℕ}
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    pairMatrix (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) σ = (σ Set.univ).trace := by
  rw [pairMatrix_def]
  simp_rw [pairSigned_const, Matrix.one_apply, VectorMeasure.matrixEntry_apply]
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * σ Set.univ i j) = σ Set.univ i i := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [hrow]
  rfl

/-- Closure of `IsPSDMatrixMeasure` under addition. -/
theorem IsPSDMatrixMeasure.add {d : ℕ}
    {σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (h₁ : IsPSDMatrixMeasure σ₁) (h₂ : IsPSDMatrixMeasure σ₂) :
    IsPSDMatrixMeasure (σ₁ + σ₂) := by
  rw [isPSDMatrixMeasure_iff] at h₁ h₂ ⊢
  intro s hs
  rw [add_apply]
  exact (h₁ s hs).add (h₂ s hs)

/-- Closure of `IsPSDMatrixMeasure` under nonnegative scalar multiplication. -/
theorem IsPSDMatrixMeasure.smul_of_nonneg {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hσ : IsPSDMatrixMeasure σ) :
    IsPSDMatrixMeasure (c • σ) := by
  rw [isPSDMatrixMeasure_iff] at hσ ⊢
  intro s hs
  rw [smul_apply]
  exact (hσ s hs).smul hc

/-- At the right endpoint `z = y`, `twoBarMeasure x y y` is positive semidefinite. -/
theorem isPSDMatrixMeasure_twoBarMeasure_right {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    IsPSDMatrixMeasure (twoBarMeasure x y y) := by
  rw [isPSDMatrixMeasure_iff]
  intro s hs
  rw [twoBarMeasure_apply x y y hs]
  simp only [↓reduceIte, sub_zero]
  by_cases hyx : y = x
  · simp [hyx, Matrix.PosSemidef.zero]
  · simp only [hyx, ↓reduceIte]
    exact (posSemidef_rankOneSymm _).smul (setIntegral_nonneg (hs.inter
      (TauCeti.isCompact_segment ℝ y x).measurableSet) fun ξ _ ↦ norm_nonneg _)

/-- At the left endpoint `z = x`, `-twoBarMeasure x y x` is positive semidefinite (equivalently,
`twoBarMeasure x y x` is negative semidefinite). -/
theorem isPSDMatrixMeasure_neg_twoBarMeasure_left {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    IsPSDMatrixMeasure (-twoBarMeasure x y x) := by
  rw [isPSDMatrixMeasure_iff]
  intro s hs
  rw [neg_apply, twoBarMeasure_apply x y x hs]
  simp only [↓reduceIte, zero_sub, neg_neg]
  by_cases hxy : x = y
  · simp [hxy, Matrix.PosSemidef.zero]
  · simp only [hxy, ↓reduceIte]
    exact (posSemidef_rankOneSymm _).smul (setIntegral_nonneg (hs.inter
      (TauCeti.isCompact_segment ℝ x y).measurableSet) fun ξ _ ↦ norm_nonneg _)

end QuadHalfPotentialAndPSDHelpers

/-! ### 2. Ordered Measures ($\mu \preceq_c \nu$) and Positive Semidefinite Beckmann Optimality -/

section OrderedMeasures

/-- Equilibrium three-plan $\pi(dx\,dy\,dz) = \gamma(dx\,dy) \otimes \delta_y(dz)$ induced by a
two-marginal plan $\gamma$ via the map $(x, y) \mapsto (x, y, y)$. -/
noncomputable def orderedThreePlan {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  γ.map (fun q ↦ (q.1, q.2, q.2))

/-- Definitional unfolding of `orderedThreePlan`. -/
lemma orderedThreePlan_def {d : ℕ}
    (γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    orderedThreePlan γ = γ.map (fun q ↦ (q.1, q.2, q.2)) := by rfl

/-- For any martingale coupling $\gamma \in \mathrm{MT}(\mu, \nu)$ between second-moment
probability measures, `orderedThreePlan γ` belongs to $\Sigma(\mu, \nu)$ with third marginal
$\nu$. -/
theorem isEquilibriumThreePlan_orderedThreePlan {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : ProbabilityTheory.IsMartingaleCouplingMeasure γ μ ν) :
    MeasureTheory.IsEquilibriumThreePlan (orderedThreePlan γ) μ ν ∧
      (orderedThreePlan γ).map (fun p ↦ p.2.2) = ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let T : E × E → E × E × E := fun q ↦ (q.1, q.2, q.2)
  have hT_cont : Continuous T := by fun_prop
  have hT_meas : Measurable T := hT_cont.measurable
  have : IsProbabilityMeasure γ := hγ.isCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure (orderedThreePlan γ) :=
    (Measure.isProbabilityMeasure_map_iff hT_meas.aemeasurable).mpr inferInstance
  have hfst_lp : MemLp (Prod.fst : E × E → E) 2 γ :=
    hμ.comp_measurePreserving hγ.isCoupling.measurePreserving_fst
  have hsnd_lp : MemLp (Prod.snd : E × E → E) 2 γ :=
    hν.comp_measurePreserving hγ.isCoupling.measurePreserving_snd
  have hπ_lp : MemLp (id : (E × E × E) → (E × E × E)) 2 (orderedThreePlan γ) := by
    refine (memLp_map_measure_iff continuous_id.aestronglyMeasurable hT_meas.aemeasurable).mpr ?_
    rw [Function.id_comp]
    refine (hfst_lp.norm.add hsnd_lp.norm).mono' hT_cont.aestronglyMeasurable
      (ae_of_all γ fun q ↦ ?_)
    simp only [T, Pi.add_apply, Prod.norm_def, max_self]
    rcases le_total ‖q.1‖ ‖q.2‖ with h | h
    · rw [max_eq_right h]; linarith [norm_nonneg q.1]
    · rw [max_eq_left h]; linarith [norm_nonneg q.2]
  have htrd : (orderedThreePlan γ).map (fun p ↦ p.2.2) = ν := by
    rw [orderedThreePlan_def, Measure.map_map (by fun_prop) hT_meas]
    exact hγ.isCoupling.measurePreserving_snd.map_eq
  have hm13 : (orderedThreePlan γ).map (fun p ↦ (p.1, p.2.2)) = γ := by
    rw [orderedThreePlan_def, Measure.map_map (by fun_prop) hT_meas]
    exact Measure.map_id
  have hm23 : (orderedThreePlan γ).map (fun p ↦ (p.2.1, p.2.2)) =
      ν.diagonalCoupling := by
    rw [orderedThreePlan_def, Measure.map_map (by fun_prop) hT_meas]
    change γ.map ((fun x : E ↦ (x, x)) ∘ Prod.snd) = ν.diagonalCoupling
    rw [← Measure.map_map (by fun_prop) measurable_snd,
      hγ.isCoupling.measurePreserving_snd.map_eq, ν.measurePreserving_diagonal.map_eq]
  refine ⟨(isEquilibriumThreePlan_iff_martingale_marginals hπ_lp htrd).mpr ⟨?_, ?_⟩, htrd⟩
  · rwa [hm13]
  · rw [hm23]
    exact ProbabilityTheory.isMartingaleCouplingMeasure_diagonalCoupling
      (hν.integrable one_le_two)

/-- The three-point cost of `orderedThreePlan γ` equals $\frac{1}{2}(\mathrm{Var}(\nu) -
\mathrm{Var}(\mu))$ for every martingale coupling $\gamma \in \mathrm{MT}(\mu, \nu)$. -/
theorem threePointCost_orderedThreePlan {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : ProbabilityTheory.IsMartingaleCouplingMeasure γ μ ν) :
    MeasureTheory.threePointCost (orderedThreePlan γ) =
      (measureVariance ν - measureVariance μ) / 2 := by
  obtain ⟨hπ, htrd⟩ := isEquilibriumThreePlan_orderedThreePlan hμ hν hγ
  rw [MeasureTheory.threePointCost_eq_variance_sub hπ, htrd]
  ring

/-- Evaluation of `FirstOrderLoad.ofMeasure μ ν` on `quadHalfPotential` for equal-barycentre
probability measures equals $\frac{1}{2}(\mathrm{Var}(\nu) - \mathrm{Var}(\mu))$. -/
theorem eval_ofMeasure_quadHalfPotential {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (FirstOrderLoad.ofMeasure μ ν).eval quadHalfPotential =
      (measureVariance ν - measureVariance μ) / 2 := by
  have hu := hasOneLipGrad_quadHalfPotential (d := d)
  rw [FirstOrderLoad.eval_ofMeasure (hu.integrable hμ) (hu.integrable hν)]
  simp only [quadHalfPotential_apply, integral_div]
  rw [measureVariance_eq_integral_norm_sq_sub μ hμ,
    measureVariance_eq_integral_norm_sq_sub ν hν, hmean]
  ring

/-- **Joint primal-dual optimality for convexly ordered measures**: when $\mu \preceq_c \nu$ in
$\mathcal{P}_2(\mathbb{R}^d)$ and $\gamma \in \mathrm{MT}(\mu, \nu)$, `quadHalfPotential` and
`orderedThreePlan γ` jointly solve the Kantorovich–Rubinstein Hessian problem and the
three-marginal equilibrium optimal transport problem. -/
theorem isOptimal_quadHalfPotential_and_orderedThreePlan {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : ProbabilityTheory.IsMartingaleCouplingMeasure γ μ ν) :
    (FirstOrderLoad.ofMeasure μ ν).eval quadHalfPotential =
        hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
      MeasureTheory.threePointCost (orderedThreePlan γ) = ot3Value μ ν := by
  let E := EuclideanSpace ℝ (Fin d)
  let T : E × E → E × E × E := fun q ↦ (q.1, q.2, q.2)
  have hT_meas : Measurable T := by fun_prop
  obtain ⟨hπ, _⟩ := isEquilibriumThreePlan_orderedThreePlan hμ hν hγ
  refine (isOptimal_hasOneLipGrad_and_threePlan_iff hasOneLipGrad_quadHalfPotential hπ).mpr ?_
  let A : Set (E × E × E) := { p | p.2.2 = p.2.1 }
  have hA_meas : MeasurableSet A := isClosed_eq (by fun_prop) (by fun_prop) |>.measurableSet
  have hA_compl_zero : orderedThreePlan γ Aᶜ = 0 := by
    rw [orderedThreePlan_def, Measure.map_apply hT_meas hA_meas.compl]
    have hpre : T ⁻¹' Aᶜ = ∅ := by ext q; simp [T, A]
    simp [hpre]
  have hae : ∀ᵐ p ∂orderedThreePlan γ, p ∈ A := ae_iff.mpr hA_compl_zero
  refine hae.mono fun p hp ↦ ?_
  change p.2.2 = p.2.1 at hp
  rw [hp, sub_self, inner_zero_right, add_zero, quadHalfPotential_bregman_eq, cost3_apply,
    sub_self, norm_zero, zero_pow two_ne_zero, add_zero]

/-- **Kantorovich–Rubinstein Hessian value for convexly ordered measures**: when
$\mu \preceq_c \nu$ in $\mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{I}(\nu - \mu) = \frac{1}{2}(\mathrm{Var}(\nu) - \mathrm{Var}(\mu))$. -/
theorem hessianKRValue_eq_half_variance_sub_of_convexOrder {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hcx : ProbabilityTheory.ConvexOrder μ ν) :
    hessianKRValue (FirstOrderLoad.ofMeasure μ ν) =
      (measureVariance ν - measureVariance μ) / 2 := by
  obtain ⟨γ, hγ⟩ := (convexOrder_iff_exists_martingaleCoupling (μ := μ) (ν := ν)).mp hcx
  rw [← (isOptimal_quadHalfPotential_and_orderedThreePlan hμ hν hγ).1]
  exact eval_ofMeasure_quadHalfPotential hμ hν (measureMean_eq_of_convexOrder hcx)

/-- **Three-marginal optimal transport value for convexly ordered measures**: when
$\mu \preceq_c \nu$ in $\mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{J}(\mu, \nu) = \frac{1}{2}(\mathrm{Var}(\nu) - \mathrm{Var}(\mu))$. -/
theorem ot3Value_eq_half_variance_sub_of_convexOrder {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hcx : ProbabilityTheory.ConvexOrder μ ν) :
    ot3Value μ ν = (measureVariance ν - measureVariance μ) / 2 := by
  rw [← hessianKRValue_ofMeasure_eq_ot3Value hμ hν (measureMean_eq_of_convexOrder hcx)]
  exact hessianKRValue_eq_half_variance_sub_of_convexOrder hμ hν hcx

/-- When $\mu \preceq_c \nu$ in $\mathcal{P}_2(\mathbb{R}^d)$, $\nu$ belongs to
`ConvexDominantSet μ ν` and `minVarValue μ ν = measureVariance ν`. -/
theorem minVarValue_eq_measureVariance_of_convexOrder {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hcx : ProbabilityTheory.ConvexOrder μ ν) :
    ν ∈ ConvexDominantSet μ ν ∧ minVarValue μ ν = measureVariance ν := by
  have hν_int : ProbabilityTheory.HasFiniteFirstMoment ν :=
    ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν.integrable one_le_two⟩
  have hmem : ν ∈ ConvexDominantSet μ ν :=
    mem_convexDominantSet_iff.mpr ⟨inferInstance, hν, hcx,
      ProbabilityTheory.ConvexOrder.refl hν_int⟩
  have h1 := hessianKRValue_eq_minVarValue_sub hμ hν (measureMean_eq_of_convexOrder hcx)
  have h2 := hessianKRValue_eq_half_variance_sub_of_convexOrder hμ hν hcx
  exact ⟨hmem, by linarith⟩

/-- **Unique minimal-variance convex dominant for ordered measures**: when $\mu \preceq_c \nu$ in
$\mathcal{P}_2(\mathbb{R}^d)$, an admissible dominant $\rho \in \mathcal{A}(\mu, \nu)$ attains
`minVarValue μ ν` if and only if $\rho = \nu$. -/
theorem measureVariance_eq_minVarValue_iff_eq_of_convexOrder {d : ℕ}
    {μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hcx : ProbabilityTheory.ConvexOrder μ ν) (hρ : ρ ∈ ConvexDominantSet μ ν) :
    measureVariance ρ = minVarValue μ ν ↔ ρ = ν := by
  obtain ⟨_, hmv⟩ := minVarValue_eq_measureVariance_of_convexOrder hμ hν hcx
  obtain ⟨_, hρ_lp, _, hνρ⟩ := mem_convexDominantSet_iff.mp hρ
  rw [hmv, eq_comm, measureVariance_eq_iff_eq_of_convexOrder hνρ hν hρ_lp, eq_comm]

/-- **Positive-semidefinite optimality criterion for the second-order Beckmann problem**: when
$\mu \preceq_c \nu$ in $\mathcal{P}_2(\mathbb{R}^d)$, any matrix-valued Borel measure $\sigma$
satisfying $\mathrm{div}^2 \sigma = \nu - \mu$ minimizes `beckmannEnergy` if and only if $\sigma$
is positive semidefinite (`IsPSDMatrixMeasure σ`). -/
theorem beckmannEnergy_eq_beckmannValue_iff_isPSDMatrixMeasure_of_convexOrder {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hcx : ProbabilityTheory.ConvexOrder μ ν)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hdiv : HasDiv2 σ (FirstOrderLoad.ofMeasure μ ν)) :
    beckmannEnergy σ = beckmannValue (FirstOrderLoad.ofMeasure μ ν) ↔ IsPSDMatrixMeasure σ := by
  let f := FirstOrderLoad.ofMeasure μ ν
  have hadm : f.IsAdmissible := FirstOrderLoad.isAdmissible_ofMeasure hμ hν
  have hmean : measureMean μ = measureMean ν := measureMean_eq_of_convexOrder hcx
  have hbal : f.IsBalanced := (FirstOrderLoad.isBalanced_ofMeasure_iff hμ hν).mpr hmean
  have hibp := integration_by_parts_Rd hadm hbal hdiv contDiff_quadHalfPotential
    lipschitzWith_gradient_quadHalfPotential
  rw [funext hessianMatrix_quadHalfPotential, pairMatrix_one_eq_trace_univ] at hibp
  obtain ⟨γ, hγ⟩ := (convexOrder_iff_exists_martingaleCoupling (μ := μ) (ν := ν)).mp hcx
  have hopt := (isOptimal_quadHalfPotential_and_orderedThreePlan hμ hν hγ).1
  have hbeck := hessianKRValue_eq_beckmannValue hadm hbal
  have htr : (σ Set.univ).trace = beckmannValue f := hibp.trans (hopt.trans hbeck)
  rw [← htr, eq_comm]
  exact trace_apply_univ_eq_beckmannEnergy_iff_isPSDMatrixMeasure (hasDiv2_iff.mp hdiv).1

/-- For $\mu \preceq_c \nu$ in $\mathcal{P}_2(\mathbb{R}^d)$, every optimal equilibrium three-plan
$\pi \in \Sigma(\mu, \nu)$ concentrates on $\{z = y\}$ and coincides with `orderedThreePlan` of its
$(1, 2)$-marginal. -/
theorem ae_trd_eq_snd_of_optimal_threePlan_convexOrder {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hcx : ProbabilityTheory.ConvexOrder μ ν)
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ : MeasureTheory.IsEquilibriumThreePlan π μ ν)
    (hopt : MeasureTheory.threePointCost π = ot3Value μ ν) :
    (∀ᵐ p ∂π, p.2.2 = p.2.1) ∧ π = orderedThreePlan (π.map fun p ↦ (p.1, p.2.1)) := by
  obtain ⟨γ₀, hγ₀⟩ := (convexOrder_iff_exists_martingaleCoupling (μ := μ) (ν := ν)).mp hcx
  have hu_opt := (isOptimal_quadHalfPotential_and_orderedThreePlan hμ hν hγ₀).1
  have hae_3pt := (isOptimal_hasOneLipGrad_and_threePlan_iff hasOneLipGrad_quadHalfPotential
    hπ).mp ⟨hu_opt, hopt⟩
  have hae_eq : ∀ᵐ p ∂π, p.2.2 = p.2.1 := hae_3pt.mono fun p hp ↦ by
    simp only [quadHalfPotential_apply, gradient_quadHalfPotential, cost3_apply] at hp
    have hid : ∀ a z : EuclideanSpace ℝ (Fin d),
        ‖a‖ ^ 2 / 2 + ⟪a, z - a⟫ = ‖z‖ ^ 2 / 2 - ‖z - a‖ ^ 2 / 2 := fun a z ↦ by
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm a z]; ring
    have hsq : ‖p.2.2 - p.2.1‖ ^ 2 = 0 := by linarith [hid p.2.1 p.2.2, hid p.1 p.2.2]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  refine ⟨hae_eq, ?_⟩
  rw [orderedThreePlan_def, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (Measure.map_id (μ := π)).symm.trans
    (Measure.map_congr (hae_eq.mono fun p hp ↦ by ext <;> simp [hp]))

end OrderedMeasures

/-! ### 3. Non-Uniqueness of Optimal Beckmann Measures on the Four-Corner Square -/

section SquareCornerNonUniqueness

private lemma eq_dirac_prod_of_marginals {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] {γ : Measure (α × β)} {a : α} {ν : Measure β}
    [IsProbabilityMeasure ν] (h1 : γ.map Prod.fst = Measure.dirac a)
    (h2 : γ.map Prod.snd = ν) :
    γ = (Measure.dirac a).prod ν := by
  classical
  have eval_eq : ∀ {η : Measure (α × β)}, η.map Prod.fst = Measure.dirac a →
      η.map Prod.snd = ν → ∀ S : Set (α × β), MeasurableSet S →
      η S = ν (Prod.mk a ⁻¹' S) := fun {η} hf hs S hS ↦ by
    let B : Set β := Prod.mk a ⁻¹' S
    have hB : MeasurableSet B := hS.preimage (measurable_const.prodMk measurable_id)
    let N : Set (α × β) := Prod.fst ⁻¹' {a}ᶜ
    have hN : η N = 0 := by
      rw [← Measure.map_apply measurable_fst (measurableSet_singleton a).compl, hf]
      simp [Measure.dirac_apply' _ (measurableSet_singleton a).compl]
    have hsub1 : S ⊆ (Set.univ ×ˢ B) ∪ N := fun ⟨x, y⟩ hxy ↦
      if hxa : x = a then Or.inl ⟨ trivial, hxa ▸ hxy ⟩ else Or.inr hxa
    have hsub2 : Set.univ ×ˢ B ⊆ S ∪ N := fun ⟨x, y⟩ ⟨_, hy⟩ ↦
      if hxa : x = a then Or.inl (hxa.symm ▸ hy) else Or.inr hxa
    have heq_prod : η (Set.univ ×ˢ B) = ν B := by
      rw [show (Set.univ ×ˢ B : Set (α × β)) = Prod.snd ⁻¹' B by ext; simp,
        ← Measure.map_apply measurable_snd hB, hs]
    rw [← heq_prod]
    exact le_antisymm
      ((measure_mono hsub1).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero])))
      ((measure_mono hsub2).trans ((measure_union_le _ _).trans_eq (by rw [hN, add_zero])))
  ext S hS
  exact (eval_eq h1 h2 S hS).trans (eval_eq Measure.fst_prod Measure.snd_prod S hS).symm

/-- When $\mu = \delta_a$ and $\nu \in \mathcal{P}_2(\mathbb{R}^d)$ has barycentre $a$, there is a
unique optimal equilibrium three-plan $\pi \in \Sigma(\delta_a, \nu)$, namely
`orderedThreePlan ((Measure.dirac a).prod ν)`. -/
theorem existsUnique_optimal_threePlan_dirac {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (ha : measureMean ν = a) :
    ∃! π, MeasureTheory.IsEquilibriumThreePlan π (Measure.dirac a) ν ∧
      MeasureTheory.threePointCost π = ot3Value (Measure.dirac a) ν := by
  let E := EuclideanSpace ℝ (Fin d)
  have hμ : MemLp (id : E → E) 2 (Measure.dirac a) := memLp_dirac (by simp)
  have hcx : ProbabilityTheory.ConvexOrder (Measure.dirac a) ν := by
    rw [← ha]
    exact convexOrder_dirac_measureMean_of_integrable (hν.integrable one_le_two)
  obtain ⟨γ₀, hγ₀⟩ :=
    (convexOrder_iff_exists_martingaleCoupling (μ := Measure.dirac a) (ν := ν)).mp hcx
  have hγ₀_eq : γ₀ = (Measure.dirac a).prod ν :=
    eq_dirac_prod_of_marginals hγ₀.isCoupling.measurePreserving_fst.map_eq
      hγ₀.isCoupling.measurePreserving_snd.map_eq
  rw [hγ₀_eq] at hγ₀
  obtain ⟨hπ₀, _⟩ := isEquilibriumThreePlan_orderedThreePlan hμ hν hγ₀
  have hopt₀ := (isOptimal_quadHalfPotential_and_orderedThreePlan hμ hν hγ₀).2
  refine ⟨orderedThreePlan ((Measure.dirac a).prod ν), ⟨hπ₀, hopt₀⟩, fun π ⟨hπ, hopt⟩ ↦ ?_⟩
  obtain ⟨_, hπ_ord⟩ := ae_trd_eq_snd_of_optimal_threePlan_convexOrder hμ hν hcx hπ hopt
  have h12_fst : (π.map fun p : E × E × E ↦ (p.1, p.2.1)).map Prod.fst = Measure.dirac a := by
    rw [Measure.map_map measurable_fst (by fun_prop)]; exact hπ.map_fst
  have h12_snd : (π.map fun p : E × E × E ↦ (p.1, p.2.1)).map Prod.snd = ν := by
    rw [Measure.map_map measurable_snd (by fun_prop)]; exact hπ.map_snd_fst
  rw [hπ_ord, eq_dirac_prod_of_marginals h12_fst h12_snd]

/-- The four corners $(\pm 1, \pm 1)$ of the centred square in $\mathbb{R}^2$, indexed by
`Fin 4`. -/
noncomputable def squareCorner (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  match k with
  | 0 => e₀ + e₁
  | 1 => e₀ - e₁
  | 2 => -e₀ + e₁
  | 3 => -e₀ - e₁

/-- Definitional unfolding of `squareCorner`. -/
lemma squareCorner_def (k : Fin 4) :
    squareCorner k =
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
      match k with
      | 0 => e₀ + e₁
      | 1 => e₀ - e₁
      | 2 => -e₀ + e₁
      | 3 => -e₀ - e₁ := by rfl

/-- Uniform probability measure $\nu = \frac{1}{4}\sum_{k=0}^3 \delta_{y_k}$ on the four corners
$(\pm 1, \pm 1)$ of the centred square in $\mathbb{R}^2$. -/
noncomputable def squareCornerMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ k : Fin 4, (4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner k)

/-- Definitional unfolding of `squareCornerMeasure`. -/
lemma squareCornerMeasure_def :
    squareCornerMeasure = ∑ k : Fin 4, (4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner k) := by rfl

/-- `squareCornerMeasure` is a Borel probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_squareCornerMeasure :
    IsProbabilityMeasure squareCornerMeasure := by
  constructor
  rw [squareCornerMeasure_def, Fin.sum_univ_four]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.toReal_eq_one_iff]
  simp [ENNReal.toReal_add]
  norm_num

private lemma memLp_and_mean_squareCornerMeasure :
    MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 squareCornerMeasure ∧
      measureMean squareCornerMeasure = 0 ∧
      ProbabilityTheory.ConvexOrder (Measure.dirac 0) squareCornerMeasure := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hsum4 : squareCornerMeasure =
      ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 0) +
        (4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 1)) +
      ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 2) +
        (4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 3)) := by
    rw [squareCornerMeasure_def, Fin.sum_univ_four, add_assoc]
  have hd : ∀ k : Fin 4, MemLp (id : E → E) 2 ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner k)) :=
    fun k ↦ (memLp_dirac (by simp)).smul_measure (by norm_num)
  have hlp : MemLp (id : E → E) 2 squareCornerMeasure := by
    rw [hsum4]; exact ((hd 0).add_measure (hd 1)).add_measure ((hd 2).add_measure (hd 3))
  have hi : ∀ k : Fin 4,
      Integrable (fun x : E ↦ x) ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner k)) :=
    fun k ↦ (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hm : measureMean squareCornerMeasure = 0 := by
    rw [measureMean_def, hsum4,
      integral_add_measure ((hi 0).add_measure (hi 1)) ((hi 2).add_measure (hi 3)),
      integral_add_measure (hi 0) (hi 1), integral_add_measure (hi 2) (hi 3)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    dsimp [squareCorner]
    module
  have hcx : ProbabilityTheory.ConvexOrder (Measure.dirac 0) squareCornerMeasure := by
    have hc := convexOrder_dirac_measureMean_of_integrable (hlp.integrable one_le_two)
    rwa [hm] at hc
  exact ⟨hlp, hm, hcx⟩

/-- For $\mu = \delta_0$ and `ν = squareCornerMeasure`, $\mu \preceq_c \nu$ holds and there is a
unique optimal equilibrium three-plan $\pi \in \Sigma(\delta_0, \nu)$. -/
theorem existsUnique_optimal_threePlan_squareCorner :
    ProbabilityTheory.ConvexOrder (Measure.dirac 0) squareCornerMeasure ∧
      ∃! π, MeasureTheory.IsEquilibriumThreePlan π (Measure.dirac 0) squareCornerMeasure ∧
        MeasureTheory.threePointCost π = ot3Value (Measure.dirac 0) squareCornerMeasure := by
  obtain ⟨hlp, hm, hcx⟩ := memLp_and_mean_squareCornerMeasure
  exact ⟨hcx, existsUnique_optimal_threePlan_dirac 0 hlp hm⟩

private lemma pairMatrix_add_of_bddContinuous {d : ℕ}
    {ζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcont : ∀ i j : Fin d, Continuous (fun x ↦ ζ x i j))
    (hbdd : ∃ B : ℝ, ∀ x i j, ‖ζ x i j‖ ≤ B)
    (σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    pairMatrix ζ (σ₁ + σ₂) = pairMatrix ζ σ₁ + pairMatrix ζ σ₂ := by
  obtain ⟨B, hB⟩ := hbdd
  rw [pairMatrix_def, pairMatrix_def, pairMatrix_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [VectorMeasure.matrixEntry_add]
  have hint : ∀ s : SignedMeasure (EuclideanSpace ℝ (Fin d)),
      Integrable (fun x ↦ ζ x i j) s.totalVariation := fun s ↦
    (integrable_const (max B 0)).mono' (hcont i j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hB x i j).trans (le_max_left B 0))
  have hi1 : (σ₁.matrixEntry i j).Integrable (fun x ↦ ζ x i j) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]; exact hint _
  have hi2 : (σ₂.matrixEntry i j).Integrable (fun x ↦ ζ x i j) := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]; exact hint _
  rw [pairSigned_eq_vectorMeasure_integral (hint _),
    VectorMeasure.integral_add_vectorMeasure hi1 hi2,
    ← pairSigned_eq_vectorMeasure_integral (hint _),
    ← pairSigned_eq_vectorMeasure_integral (hint _)]

private lemma pairMatrix_smul_of_bddContinuous {d : ℕ}
    {ζ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcont : ∀ i j : Fin d, Continuous (fun x ↦ ζ x i j))
    (hbdd : ∃ B : ℝ, ∀ x i j, ‖ζ x i j‖ ≤ B) (c : ℝ)
    (σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)) :
    pairMatrix ζ (c • σ) = c * pairMatrix ζ σ := by
  obtain ⟨B, hB⟩ := hbdd
  rw [pairMatrix_def, pairMatrix_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [VectorMeasure.matrixEntry_smul]
  have hint : ∀ s : SignedMeasure (EuclideanSpace ℝ (Fin d)),
      Integrable (fun x ↦ ζ x i j) s.totalVariation := fun s ↦
    (integrable_const (max B 0)).mono' (hcont i j).aestronglyMeasurable
      (ae_of_all _ fun x ↦ (hB x i j).trans (le_max_left B 0))
  rw [pairSigned_eq_vectorMeasure_integral (hint _),
    VectorMeasure.integral_smul_vectorMeasure, smul_eq_mul,
    ← pairSigned_eq_vectorMeasure_integral (hint _)]

private lemma bddContinuous_hessianMatrix_of_compactSupport {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∀ i j : Fin d, Continuous (fun x ↦ hessianMatrix φ x i j)) ∧
      ∃ B : ℝ, ∀ x i j, ‖hessianMatrix φ x i j‖ ≤ B := by
  have hc2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hcont : ∀ i j : Fin d, Continuous (fun x ↦ hessianMatrix φ x i j) :=
    fun i j ↦ continuous_hessianMatrix_apply hc2 i j
  have hcs_ij : ∀ i j : Fin d, HasCompactSupport (fun x ↦ hessianMatrix φ x i j) := fun i j ↦ by
    refine HasCompactSupport.intro hcs fun x hx ↦ ?_
    have hev : φ =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (hcs.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        Function.notMem_support.mp fun hys ↦ hy (subset_tsupport φ hys)
    have hfd0 : fderiv ℝ φ =ᶠ[𝓝 x] 0 := hev.fderiv.trans (by simp)
    have hfdi : (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] 0 :=
      hfd0.mono fun y hy ↦ by simp [hy]
    rw [hessianMatrix_apply, hfdi.fderiv.eq_of_nhds]; simp
  choose B hB using fun p : Fin d × Fin d ↦
    (hcs_ij p.1 p.2).exists_bound_of_continuous (hcont p.1 p.2)
  refine ⟨hcont, ∑ p : Fin d × Fin d, max (B p) 0, fun x i j ↦ ?_⟩
  exact (hB (i, j) x).trans ((le_max_left _ 0).trans
    (Finset.single_le_sum (fun p _ ↦ le_max_right (B p) 0) (Finset.mem_univ (i, j))))

private noncomputable def symmDipoleBar {d : ℕ} (a u : EuclideanSpace ℝ (Fin d)) :
    VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ) :=
  (1 / 2 : ℝ) • twoBarMeasure a (a + u) (a + u) + (1 / 2 : ℝ) • twoBarMeasure a (a - u) (a - u)

private lemma isPSD_and_pairMatrix_symmDipoleBar {d : ℕ} (a u : EuclideanSpace ℝ (Fin d)) :
    IsPSDMatrixMeasure (symmDipoleBar a u) ∧
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        pairMatrix (hessianMatrix φ) (symmDipoleBar a u) =
          (1 / 2 : ℝ) * φ (a + u) + (1 / 2 : ℝ) * φ (a - u) - φ a := by
  have hpsd : IsPSDMatrixMeasure (symmDipoleBar a u) :=
    ((isPSDMatrixMeasure_twoBarMeasure_right a (a + u)).smul_of_nonneg (by positivity)).add
      ((isPSDMatrixMeasure_twoBarMeasure_right a (a - u)).smul_of_nonneg (by positivity))
  refine ⟨hpsd, fun φ hφ hcs ↦ ?_⟩
  obtain ⟨hc, hb⟩ := bddContinuous_hessianMatrix_of_compactSupport hφ hcs
  dsimp [symmDipoleBar]
  rw [pairMatrix_add_of_bddContinuous hc hb,
    pairMatrix_smul_of_bddContinuous hc hb, pairMatrix_smul_of_bddContinuous hc hb,
    (hasDiv2_iff.mp (hasDiv2_twoBarMeasure a (a + u) (a + u))).2 φ hφ hcs,
    (hasDiv2_iff.mp (hasDiv2_twoBarMeasure a (a - u) (a - u))).2 φ hφ hcs,
    basicPointLoad_eval, basicPointLoad_eval]
  simp only [sub_self, inner_zero_right, add_zero, add_sub_cancel_left, sub_sub_cancel_left,
    inner_neg_right]
  ring

/-- **Non-uniqueness of optimal Beckmann matrix measures despite a unique optimal three-plan**:
for $\mu = \delta_0$ and `ν = squareCornerMeasure` on $\mathbb{R}^2$, although the optimal
equilibrium three-plan $\pi \in \Sigma(\delta_0, \nu)$ is unique, there exist at least two distinct
positive semidefinite matrix measures $\sigma_1 \ne \sigma_2$ solving the second-order Beckmann
problem for $\nu - \delta_0$ (radial X-bars vs. axis-aligned H-bars). -/
theorem exists_two_distinct_optimal_psd_beckmann_squareCorner :
    ∃ σ₁ σ₂ : VectorMeasure (EuclideanSpace ℝ (Fin 2)) (Matrix (Fin 2) (Fin 2) ℝ),
      σ₁ ≠ σ₂ ∧
      IsPSDMatrixMeasure σ₁ ∧ IsPSDMatrixMeasure σ₂ ∧
      HasDiv2 σ₁ (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure) ∧
      HasDiv2 σ₂ (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure) ∧
      beckmannEnergy σ₁ =
        beckmannValue (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure) ∧
      beckmannEnergy σ₂ =
        beckmannValue (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  obtain ⟨hν_lp, _, hcx⟩ := memLp_and_mean_squareCornerMeasure
  have hμ_lp : MemLp (id : E → E) 2 (Measure.dirac 0) := memLp_dirac (by simp)
  let σ₁ : VectorMeasure E (Matrix (Fin 2) (Fin 2) ℝ) :=
    (1 / 2 : ℝ) • symmDipoleBar 0 (e₀ + e₁) + (1 / 2 : ℝ) • symmDipoleBar 0 (e₀ - e₁)
  let σ₂ : VectorMeasure E (Matrix (Fin 2) (Fin 2) ℝ) :=
    symmDipoleBar 0 e₀ + ((1 / 2 : ℝ) • symmDipoleBar e₀ e₁ +
      (1 / 2 : ℝ) • symmDipoleBar (-e₀) e₁)
  obtain ⟨hpsd_d1, hp_d1⟩ := isPSD_and_pairMatrix_symmDipoleBar 0 (e₀ + e₁)
  obtain ⟨hpsd_d2, hp_d2⟩ := isPSD_and_pairMatrix_symmDipoleBar 0 (e₀ - e₁)
  obtain ⟨hpsd_h0, hp_h0⟩ := isPSD_and_pairMatrix_symmDipoleBar 0 e₀
  obtain ⟨hpsd_h1, hp_h1⟩ := isPSD_and_pairMatrix_symmDipoleBar e₀ e₁
  obtain ⟨hpsd_h2, hp_h2⟩ := isPSD_and_pairMatrix_symmDipoleBar (-e₀) e₁
  have hσ₁_psd : IsPSDMatrixMeasure σ₁ :=
    (hpsd_d1.smul_of_nonneg (by positivity)).add (hpsd_d2.smul_of_nonneg (by positivity))
  have hσ₂_psd : IsPSDMatrixMeasure σ₂ :=
    hpsd_h0.add ((hpsd_h1.smul_of_nonneg (by positivity)).add
      (hpsd_h2.smul_of_nonneg (by positivity)))
  have heval_load : ∀ φ : E → ℝ, Continuous φ →
      (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure).eval φ =
        (1 / 4 : ℝ) * (φ (e₀ + e₁) + φ (e₀ - e₁) + φ (-e₀ + e₁) + φ (-e₀ - e₁)) - φ 0 := by
    intro φ _
    have hsum4 : squareCornerMeasure =
        ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 0) +
          (4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 1)) +
        ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 2) +
          (4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner 3)) := by
      rw [squareCornerMeasure_def, Fin.sum_univ_four, add_assoc]
    have hi : ∀ k : Fin 4,
        Integrable φ ((4 : ℝ≥0∞)⁻¹ • Measure.dirac (squareCorner k)) :=
      fun k ↦ (integrable_dirac (by simp)).smul_measure (by norm_num)
    have hν_int : Integrable φ squareCornerMeasure := by
      rw [hsum4]; exact ((hi 0).add_measure (hi 1)).add_measure ((hi 2).add_measure (hi 3))
    rw [FirstOrderLoad.eval_ofMeasure (integrable_dirac (by simp)) hν_int, integral_dirac, hsum4,
      integral_add_measure ((hi 0).add_measure (hi 1)) ((hi 2).add_measure (hi 3)),
      integral_add_measure (hi 0) (hi 1), integral_add_measure (hi 2) (hi 3)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hc0 : squareCorner 0 = e₀ + e₁ := rfl
    have hc1 : squareCorner 1 = e₀ - e₁ := rfl
    have hc2 : squareCorner 2 = -e₀ + e₁ := rfl
    have hc3 : squareCorner 3 = -e₀ - e₁ := rfl
    rw [hc0, hc1, hc2, hc3]; ring
  have hσ₁_div : HasDiv2 σ₁ (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure) := by
    refine hasDiv2_iff.mpr ⟨hσ₁_psd.isSymmMatrixMeasure, fun φ hφ hcs ↦ ?_⟩
    obtain ⟨hc, hb⟩ := bddContinuous_hessianMatrix_of_compactSupport hφ hcs
    dsimp [σ₁]
    rw [pairMatrix_add_of_bddContinuous hc hb,
      pairMatrix_smul_of_bddContinuous hc hb, pairMatrix_smul_of_bddContinuous hc hb,
      hp_d1 φ hφ hcs, hp_d2 φ hφ hcs, heval_load φ hφ.continuous]
    simp only [zero_add, zero_sub]
    rw [show -(e₀ + e₁) = -e₀ - e₁ by abel, show -(e₀ - e₁) = -e₀ + e₁ by abel]
    ring
  have hσ₂_div : HasDiv2 σ₂ (FirstOrderLoad.ofMeasure (Measure.dirac 0) squareCornerMeasure) := by
    refine hasDiv2_iff.mpr ⟨hσ₂_psd.isSymmMatrixMeasure, fun φ hφ hcs ↦ ?_⟩
    obtain ⟨hc, hb⟩ := bddContinuous_hessianMatrix_of_compactSupport hφ hcs
    dsimp [σ₂]
    rw [pairMatrix_add_of_bddContinuous hc hb, pairMatrix_add_of_bddContinuous hc hb,
      pairMatrix_smul_of_bddContinuous hc hb, pairMatrix_smul_of_bddContinuous hc hb,
      hp_h0 φ hφ hcs, hp_h1 φ hφ hcs, hp_h2 φ hφ hcs, heval_load φ hφ.continuous]
    simp only [zero_add, zero_sub]
    ring
  have hσ₁_opt := (beckmannEnergy_eq_beckmannValue_iff_isPSDMatrixMeasure_of_convexOrder
    hμ_lp hν_lp hcx hσ₁_div).mpr hσ₁_psd
  have hσ₂_opt := (beckmannEnergy_eq_beckmannValue_iff_isPSDMatrixMeasure_of_convexOrder
    hμ_lp hν_lp hcx hσ₂_div).mpr hσ₂_psd
  have hne : σ₁ ≠ σ₂ := fun heq ↦ by
    let U : Set E := { ξ | 0 < ξ 0 ∧ ξ 0 < 1 }
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous))
        |>.inter
        (isOpen_lt ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).continuous)
          continuous_const)
    have hU_meas : MeasurableSet U := hU_open.measurableSet
    have he00 : e₀ 0 = 1 := by simp [e₀]
    have he01 : e₀ 1 = 0 := by simp [e₀]
    have he10 : e₁ 0 = 0 := by simp [e₁]
    have he11 : e₁ 1 = 1 := by simp [e₁]
    have hσ₂_zero : σ₂ U 1 1 = 0 := by
      have hh0 : symmDipoleBar 0 e₀ U 1 1 = 0 := by
        dsimp [symmDipoleBar]
        rw [add_apply, smul_apply, smul_apply,
          twoBarMeasure_apply 0 (0 + e₀) (0 + e₀) hU_meas,
          twoBarMeasure_apply 0 (0 - e₀) (0 - e₀) hU_meas]
        simp [rankOneSymm_apply, e₀]
      have hseg_empty : ∀ {p q : E} (c : ℝ),
          p 0 = c → q 0 = c → (c ≤ 0 ∨ 1 ≤ c) → U ∩ segment ℝ p q = ∅ := by
        intro p q c hp hq hc
        ext ξ; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        rintro ⟨h0, h1⟩ ⟨a, b, _, _, hab, rfl⟩
        have hx0 : (a • p + b • q) 0 = c := by
          change a * p 0 + b * q 0 = c; rw [hp, hq, ← add_mul, hab, one_mul]
        rcases hc with hc | hc <;> linarith
      have hvert1 : symmDipoleBar e₀ e₁ U 1 1 = 0 := by
        dsimp [symmDipoleBar]
        rw [add_apply, smul_apply, smul_apply,
          twoBarMeasure_apply e₀ (e₀ + e₁) (e₀ + e₁) hU_meas,
          twoBarMeasure_apply e₀ (e₀ - e₁) (e₀ - e₁) hU_meas]
        simp only [↓reduceIte, sub_zero]
        rw [hseg_empty 1 (by change e₀ 0 + e₁ 0 = 1; rw [he00, he10]; ring) he00 (Or.inr le_rfl),
          hseg_empty 1 (by change e₀ 0 - e₁ 0 = 1; rw [he00, he10]; ring) he00 (Or.inr le_rfl)]
        simp
      have hvert2 : symmDipoleBar (-e₀) e₁ U 1 1 = 0 := by
        dsimp [symmDipoleBar]
        rw [add_apply, smul_apply, smul_apply,
          twoBarMeasure_apply (-e₀) (-e₀ + e₁) (-e₀ + e₁) hU_meas,
          twoBarMeasure_apply (-e₀) (-e₀ - e₁) (-e₀ - e₁) hU_meas]
        simp only [↓reduceIte, sub_zero]
        rw [hseg_empty (-1) (by change -(e₀ 0) + e₁ 0 = -1; rw [he00, he10]; ring)
            (by change -(e₀ 0) = -1; rw [he00]) (Or.inl (by norm_num)),
          hseg_empty (-1) (by change -(e₀ 0) - e₁ 0 = -1; rw [he00, he10]; ring)
            (by change -(e₀ 0) = -1; rw [he00]) (Or.inl (by norm_num))]
        simp
      dsimp [σ₂]
      simp [hh0, hvert1, hvert2]
    have hpsd_diag_nonneg : ∀ {A : Matrix (Fin 2) (Fin 2) ℝ}, A.PosSemidef → 0 ≤ A 1 1 :=
      fun {A} hA ↦ by
        simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
          hA.dotProduct_mulVec_nonneg (Pi.single 1 (1 : ℝ))
    have hy0_ne : e₀ + e₁ ≠ 0 := fun h ↦ by
      have h0 : (e₀ + e₁) 0 = 0 := by rw [h]; rfl
      change e₀ 0 + e₁ 0 = 0 at h0; linarith
    have hy0_norm_sq : ‖(0 : E) - (e₀ + e₁)‖ ^ 2 = 2 := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Real.sq_sqrt (by positivity)]
      change ‖e₀ 0 + e₁ 0‖ ^ 2 + ‖e₀ 1 + e₁ 1‖ ^ 2 = 2; rw [he00, he01, he10, he11]; norm_num
    have hy0_norm_gt1 : 1 < ‖(0 : E) - (e₀ + e₁)‖ := by
      nlinarith [norm_nonneg ((0 : E) - (e₀ + e₁)), hy0_norm_sq]
    have hbar_pos : 0 < twoBarMeasure 0 (e₀ + e₁) (e₀ + e₁) U 1 1 := by
      rw [twoBarMeasure_apply 0 (e₀ + e₁) (e₀ + e₁) hU_meas]
      simp only [hy0_ne, ↓reduceIte, sub_zero, Matrix.smul_apply, smul_eq_mul]
      have hr_pos : 0 < rankOneSymm (‖(0 : E) - (e₀ + e₁)‖⁻¹ • ((0 : E) - (e₀ + e₁))) 1 1 := by
        rw [rankOneSymm_apply]; refine mul_self_pos.mpr ?_
        have hpos : 0 < ‖(0 : E) - (e₀ + e₁)‖⁻¹ := inv_pos.mpr (by linarith)
        change ‖(0 : E) - (e₀ + e₁)‖⁻¹ * (0 - (e₀ 1 + e₁ 1)) ≠ 0
        rw [he01, he11]; exact mul_ne_zero hpos.ne' (by norm_num)
      refine mul_pos ?_ hr_pos
      let L : ℝ := ‖(0 : E) - (e₀ + e₁)‖
      have hL_gt1 : 1 < L := hy0_norm_gt1
      have hL_pos : 0 < L := by linarith
      let γ : ℝ → E := fun s ↦ (e₀ + e₁) + s • (L⁻¹ • ((0 : E) - (e₀ + e₁)))
      rw [← Measure.restrict_restrict hU_meas,
        hausdorffMeasure_restrict_segment_eq_map hy0_ne,
        Measure.restrict_map (by fun_prop : Continuous γ).measurable hU_meas,
        integral_map (by fun_prop : Continuous γ).aemeasurable (by fun_prop),
        Measure.restrict_restrict (hU_meas.preimage (by fun_prop))]
      have hγ0 : ∀ s : ℝ, (γ s) 0 = 1 - s * L⁻¹ := fun s ↦ by
        change (e₀ 0 + e₁ 0) + s * (L⁻¹ * (0 - (e₀ 0 + e₁ 0))) = 1 - s * L⁻¹
        rw [he00, he10]; ring
      have hsub_Icc : Set.Icc (1 / 4 : ℝ) 1 ⊆ γ ⁻¹' U ∩ Set.Icc 0 L := fun s ⟨hs1, hs2⟩ ↦ by
        refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
        · rw [hγ0, sub_pos, mul_inv_lt_iff₀ hL_pos]; linarith
        · rw [hγ0]; linarith [mul_pos (by linarith : (0 : ℝ) < s) (inv_pos.mpr hL_pos)]
      have hint_on : IntegrableOn (fun x : ℝ ↦ ‖γ x - (e₀ + e₁)‖)
          (γ ⁻¹' U ∩ Set.Icc 0 L) volume := by
        have hfin : volume (γ ⁻¹' U ∩ Set.Icc 0 L) < ⊤ :=
          (measure_mono inter_subset_right).trans_lt (by simp)
        have : Fact (volume (γ ⁻¹' U ∩ Set.Icc 0 L) < ⊤) := ⟨hfin⟩
        have hc : Continuous (fun x : ℝ ↦ ‖γ x - (e₀ + e₁)‖) := by fun_prop
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc.continuousOn.mono ( Subset.refl (Set.Icc 0 L) ))
        exact (integrable_const C).mono' hc.aestronglyMeasurable
          ((ae_restrict_mem (hU_meas.preimage (by fun_prop) |>.inter measurableSet_Icc)).mono
            fun x hx ↦ hC x hx.2)
      have hlow : ∫ x in Set.Icc (1 / 4 : ℝ) 1, (1 / 4 : ℝ) ≤
          ∫ x in Set.Icc (1 / 4 : ℝ) 1, ‖γ x - (e₀ + e₁)‖ := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hint_on.mono_set hsub_Icc) measurableSet_Icc fun s hs ↦ ?_
        have he_norm : ‖L⁻¹ • ((0 : E) - (e₀ + e₁))‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
            inv_mul_cancel₀ hL_pos.ne']
        dsimp [γ]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith [hs.1]),
          he_norm, mul_one]
        exact hs.1
      have hconst_pos : (0 : ℝ) < ∫ x in Set.Icc (1 / 4 : ℝ) 1, (1 / 4 : ℝ) := by
        simp; norm_num
      exact hconst_pos.trans_le (hlow.trans
        (setIntegral_mono_set hint_on (ae_of_all _ fun _ ↦ norm_nonneg _)
          hsub_Icc.eventuallySubset))
    have hσ₁_pos : 0 < σ₁ U 1 1 := by
      have h1 := hpsd_diag_nonneg (isPSDMatrixMeasure_iff.mp
        (isPSDMatrixMeasure_twoBarMeasure_right 0 (0 - (e₀ + e₁))) U hU_meas)
      have h2 := hpsd_diag_nonneg (isPSDMatrixMeasure_iff.mp hpsd_d2 U hU_meas)
      dsimp [σ₁, symmDipoleBar] at h2 ⊢
      simp only [zero_add] at hbar_pos h1 h2 ⊢
      simp only [add_apply, smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] at h2 ⊢
      linarith
    have heq_val : σ₁ U 1 1 = σ₂ U 1 1 := by rw [heq]
    linarith
  exact ⟨σ₁, σ₂, hne, hσ₁_psd, hσ₂_psd, hσ₁_div, hσ₂_div, hσ₁_opt, hσ₂_opt⟩

end SquareCornerNonUniqueness

/-! ### 4. Basic First-Order Distributional Loads ($f^{x,y,z}$) -/

section BasicFirstOrderLoads

/-- Weak duality specialization for `spectralSymmNorm`: for any admissible balanced load `f`,
`MeasureTheory.HasOneLipGrad u`, and `HasDiv2 σ f`, `f.eval u ≤ beckmannEnergy σ`. -/
private lemma eval_le_beckmannEnergy_of_hasOneLipGrad {d : ℕ} {f : FirstOrderLoad d}
    (hadm : f.IsAdmissible) (hbal : f.IsBalanced)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MeasureTheory.HasOneLipGrad u)
    {σ : VectorMeasure (EuclideanSpace ℝ (Fin d)) (Matrix (Fin d) (Fin d) ℝ)}
    (hdiv : HasDiv2 σ f) :
    f.eval u ≤ beckmannEnergy σ := by
  rw [← goffmanSerrinIntegral_symmPolarNorm_spectralSymmNorm]
  exact eval_le_goffmanSerrinIntegral (isSymmMatrixNorm_spectralSymmNorm d) hadm hbal
    (hasBoundedHessianNorm_spectralSymmNorm_iff.mpr hu) hdiv

/-- Whenever $z \in B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$, there exists a $C^{1,1}$
potential $u$ with `MeasureTheory.HasOneLipGrad u` attaining
`(basicPointLoad x y z).eval u = cost3 x y z`. -/
theorem exists_hasOneLipGrad_eval_basicPointLoad_eq_cost3 {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ diameterBall x y) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MeasureTheory.HasOneLipGrad u ∧ (basicPointLoad x y z).eval u = cost3 x y z := by
  let a : EuclideanSpace ℝ (Fin d) := x - z
  let b : EuclideanSpace ℝ (Fin d) := y - z
  have hab : ⟪a, b⟫ ≤ 0 := mem_diameterBall_iff_inner_nonpos.mp hz
  let φ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ max 0 (2 * ⟪b, v⟫ - ‖b‖ ^ 2)
  let ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ max 0 (2 * ⟪a, v⟫ - ‖a‖ ^ 2)
  have haff_conv : ∀ w : EuclideanSpace ℝ (Fin d),
      ConvexOn ℝ Set.univ (fun v : EuclideanSpace ℝ (Fin d) ↦ 2 * ⟪w, v⟫ - ‖w‖ ^ 2) := fun w ↦ by
    refine ⟨convex_univ, fun v₁ _ v₂ _ α β _ _ hαβ ↦ ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination (‖w‖ ^ 2) * hαβ
  have hφ₀_conv : ConvexOn ℝ Set.univ φ₀ := (convexOn_const 0 convex_univ).sup (haff_conv b)
  have hψ₀_conv : ConvexOn ℝ Set.univ ψ₀ := (convexOn_const 0 convex_univ).sup (haff_conv a)
  have hsum : ∀ v : EuclideanSpace ℝ (Fin d), φ₀ v + ψ₀ v ≤ ‖v‖ ^ 2 := fun v ↦ by
    dsimp [φ₀, ψ₀]
    have hvb : 2 * ⟪b, v⟫ - ‖b‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h := sq_nonneg ‖v - b‖
      rw [norm_sub_sq_real, real_inner_comm b v] at h; linarith
    have hva : 2 * ⟪a, v⟫ - ‖a‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h := sq_nonneg ‖v - a‖
      rw [norm_sub_sq_real, real_inner_comm a v] at h; linarith
    have hvab : (2 * ⟪b, v⟫ - ‖b‖ ^ 2) + (2 * ⟪a, v⟫ - ‖a‖ ^ 2) ≤ ‖v‖ ^ 2 := by
      have h := sq_nonneg ‖v - (a + b)‖
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, real_inner_comm a v,
        real_inner_comm b v] at h
      linarith
    rcases le_total 0 (2 * ⟪b, v⟫ - ‖b‖ ^ 2) with hb0 | hb0 <;>
      rcases le_total 0 (2 * ⟪a, v⟫ - ‖a‖ ^ 2) with ha0 | ha0
    · rw [max_eq_right hb0, max_eq_right ha0]; exact hvab
    · rw [max_eq_right hb0, max_eq_left ha0]; linarith
    · rw [max_eq_left hb0, max_eq_right ha0]; linarith
    · rw [max_eq_left hb0, max_eq_left ha0]; linarith [sq_nonneg ‖v‖]
  have hφ₀_G : MemMinorantClassG φ₀ := memMinorantClassG_iff_quad_bound.mpr
    ⟨by dsimp [φ₀]; fun_prop, 0, 0, le_rfl, fun v ↦ by
      have h0 : 0 ≤ ψ₀ v := le_max_left 0 _
      simpa using (le_add_of_nonneg_right h0).trans (hsum v)⟩
  obtain ⟨hL_eq, hL_c11, hu₀_lip⟩ := isConvexC11_transformL_and_hasOneLipGrad hφ₀_G hφ₀_conv
  let φ_hat : EuclideanSpace ℝ (Fin d) → ℝ := transformL φ₀
  let g : EuclideanSpace ℝ (Fin d) → ℝ := MeasureTheory.convexHullQuadSub φ₀
  let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖v‖ ^ 2 / 2 - φ_hat v
  have hφ_hat_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ φ_hat v := fun v ↦
    (le_max_left 0 _).trans (le_transformL hφ₀_G v)
  have hg_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ g v := fun v ↦
    (le_max_left 0 _).trans (MeasureTheory.le_convexHullQuadSub hψ₀_conv hsum v)
  have hφ_hat_a : φ_hat a = 0 := by
    refine le_antisymm ?_ (hφ_hat_nn a)
    have hψa : ψ₀ a = ‖a‖ ^ 2 := by
      dsimp [ψ₀]
      rw [real_inner_self_eq_norm_sq, show 2 * ‖a‖ ^ 2 - ‖a‖ ^ 2 = ‖a‖ ^ 2 by ring]
      exact max_eq_right (sq_nonneg _)
    have hga : ψ₀ a ≤ g a := MeasureTheory.le_convexHullQuadSub hψ₀_conv hsum a
    have hLa : φ_hat a = ‖a‖ ^ 2 - g a := hL_eq a
    linarith
  have hg_b : g b = 0 := by
    refine le_antisymm ?_ (hg_nn b)
    have hφb : φ₀ b = ‖b‖ ^ 2 := by
      dsimp [φ₀]
      rw [real_inner_self_eq_norm_sq, show 2 * ‖b‖ ^ 2 - ‖b‖ ^ 2 = ‖b‖ ^ 2 by ring]
      exact max_eq_right (sq_nonneg _)
    have hLb : φ₀ b ≤ φ_hat b := le_transformL hφ₀_G b
    have hLbe : φ_hat b = ‖b‖ ^ 2 - g b := hL_eq b
    linarith
  have hφ_hat_diff : Differentiable ℝ φ_hat :=
    (isConvexC11_iff.mp hL_c11).2.1.differentiable one_ne_zero
  have hg_eq : g = fun v ↦ ‖v‖ ^ 2 - φ_hat v := funext fun v ↦ by linarith [hL_eq v]
  have hg_diff : Differentiable ℝ g := by
    rw [hg_eq]
    exact ((contDiff_norm_sq (n := 1) ℝ).differentiable one_ne_zero).sub hφ_hat_diff
  have hgrad_zero_of_min : ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)},
      Differentiable ℝ f → f w = 0 → (∀ v, 0 ≤ f v) → gradient f w = 0 :=
    fun {f w} _ hfw hnn ↦ by
      have hmin : IsLocalMin f w := Filter.Eventually.of_forall fun v ↦ by rw [hfw]; exact hnn v
      apply (toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
      rw [toDual_gradient, hmin.fderiv_eq_zero, map_zero]
  have hgrad_φ_hat_a : gradient φ_hat a = 0 := hgrad_zero_of_min hφ_hat_diff hφ_hat_a hφ_hat_nn
  have hgrad_g_b : gradient g b = 0 := hgrad_zero_of_min hg_diff hg_b hg_nn
  have hgrad_u₀_a : gradient u₀ a = a := by
    have h1 := hasFDerivAt_quadHalfPotential a
    have h2 := (hφ_hat_diff a).hasGradientAt.hasFDerivAt
    rw [hgrad_φ_hat_a, map_zero] at h2
    have hsub : HasFDerivAt (fun v ↦ quadHalfPotential v - φ_hat v)
        (toDual ℝ (EuclideanSpace ℝ (Fin d)) a - 0) a := h1.sub h2
    have hfd : HasFDerivAt u₀ (toDual ℝ (EuclideanSpace ℝ (Fin d)) a) a :=
      (hsub.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by
        simp [u₀, quadHalfPotential_apply])).congr_fderiv (by simp)
    exact HasGradientAt.gradient (hasGradientAt_of_hasFDerivAt hfd)
  have hgrad_u₀_b : gradient u₀ b = -b := by
    have hu₀_g : u₀ = fun v ↦ g v - quadHalfPotential v := funext fun v ↦ by
      dsimp [u₀]; rw [hg_eq, quadHalfPotential_apply]; ring
    have h1 := (hg_diff b).hasGradientAt.hasFDerivAt
    rw [hgrad_g_b, map_zero] at h1
    have h2 := hasFDerivAt_quadHalfPotential b
    have hfd : HasFDerivAt u₀ (toDual ℝ (EuclideanSpace ℝ (Fin d)) (-b)) b := by
      rw [hu₀_g]; convert h1.sub h2 using 1; simp
    exact HasGradientAt.gradient (hasGradientAt_of_hasFDerivAt hfd)
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ u₀ (ξ - z)
  have hu_lip : MeasureTheory.HasOneLipGrad u := by
    have hu₀_eq : u₀ = fun x ↦ ‖x‖ ^ 2 / 2 - transformL φ₀ x := rfl
    change MeasureTheory.HasOneLipGrad (fun ξ ↦ u₀ (ξ + -z))
    rw [hu₀_eq]
    exact hu₀_lip.comp_add_const (-z)
  have hu₀_diff : Differentiable ℝ u₀ :=
    (MeasureTheory.hasOneLipGrad_iff.mp hu₀_lip).1.differentiable one_ne_zero
  have hgrad_u : ∀ ξ : EuclideanSpace ℝ (Fin d), gradient u ξ = gradient u₀ (ξ - z) := fun ξ ↦ by
    have h1 := (hu₀_diff (ξ - z)).hasGradientAt.hasFDerivAt
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w - z)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) ξ :=
      (hasFDerivAt_id ξ).sub_const z
    have hcomp := h1.comp ξ h2
    have hfd : HasFDerivAt u (toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient u₀ (ξ - z))) ξ :=
      (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (by ext v; simp)
    exact HasGradientAt.gradient (hasGradientAt_of_hasFDerivAt hfd)
  refine ⟨u, hu_lip, ?_⟩
  rw [basicPointLoad_eval, hgrad_u y, hgrad_u x]
  change (u₀ b + ⟪gradient u₀ b, z - y⟫) - (u₀ a + ⟪gradient u₀ a, z - x⟫) = cost3 x y z
  have hu₀_a : u₀ a = ‖a‖ ^ 2 / 2 := by dsimp [u₀]; rw [hφ_hat_a, sub_zero]
  have hu₀_b : u₀ b = -(‖b‖ ^ 2 / 2) := by
    have hgb0 : convexHullQuadSub φ₀ b = 0 := hg_b
    dsimp [u₀, φ_hat]
    rw [hL_eq b, hgb0, sub_zero]
    ring
  rw [hu₀_b, hgrad_u₀_b, hu₀_a, hgrad_u₀_a, show z - y = -b by dsimp [b]; abel,
    show z - x = -a by dsimp [a]; abel, inner_neg_left, inner_neg_right, inner_neg_right,
    neg_neg, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, cost3_apply,
    norm_sub_rev z x, norm_sub_rev z y]
  ring

/-- **Optimality of the elementary two-bar measure on the diameter ball**: whenever
$z \in B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$, `twoBarMeasure x y z` solves the
second-order Beckmann problem for `basicPointLoad x y z`, and both `hessianKRValue` and
`beckmannValue` equal `cost3 x y z`. -/
theorem twoBarMeasure_optimal_and_hessianKRValue_eq_cost3 {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ diameterBall x y) :
    HasDiv2 (twoBarMeasure x y z) (basicPointLoad x y z) ∧
      beckmannEnergy (twoBarMeasure x y z) = beckmannValue (basicPointLoad x y z) ∧
      hessianKRValue (basicPointLoad x y z) = cost3 x y z ∧
      beckmannValue (basicPointLoad x y z) = cost3 x y z := by
  let f := basicPointLoad x y z
  have hadm := basicPointLoad_isAdmissible x y z
  have hbal := basicPointLoad_isBalanced x y z
  have hdiv := hasDiv2_twoBarMeasure x y z
  have hen := beckmannEnergy_twoBarMeasure_eq_of_mem_diameterBall hz
  obtain ⟨u, hu, heval⟩ := exists_hasOneLipGrad_eval_basicPointLoad_eq_cost3 hz
  have hkr_le : hessianKRValue f ≤ cost3 x y z := by
    rw [hessianKRValue_def]
    have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = fun _ ↦ 0 :=
      funext fun w ↦ HasGradientAt.gradient
        (hasGradientAt_of_hasFDerivAt (by simpa using hasFDerivAt_const (0 : ℝ) w))
    refine csSup_le ⟨0, fun _ ↦ 0,
      hasBoundedHessianNorm_spectralSymmNorm_iff.mp
        (hasBoundedHessianNorm_iff.mpr ⟨contDiff_const,
          ⟨0, by rw [hg0]; exact LipschitzWith.const 0⟩,
          Eventually.of_forall fun w ↦ by
            have h0 : hessianMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) w = 0 := by
              ext i j; simp [hessianMatrix_apply]
            rw [h0, (isSymmMatrixNorm_spectralSymmNorm d).map_zero]; norm_num⟩),
      by simp [FirstOrderLoad.eval_apply, pairVector_def]⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (eval_le_beckmannEnergy_of_hasOneLipGrad hadm hbal hw hdiv).trans_eq hen
  have hbdd : BddAbove { r : ℝ | ∃ w, MeasureTheory.HasOneLipGrad w ∧ r = f.eval w } :=
    ⟨cost3 x y z, by
      rintro _ ⟨w, hw, rfl⟩
      exact (eval_le_beckmannEnergy_of_hasOneLipGrad hadm hbal hw hdiv).trans_eq hen⟩
  have hcost_le : cost3 x y z ≤ hessianKRValue f := by
    rw [← heval, hessianKRValue_def]
    exact le_csSup hbdd ⟨u, hu, rfl⟩
  have hkr_eq : hessianKRValue f = cost3 x y z := le_antisymm hkr_le hcost_le
  have hbeck_eq : beckmannValue f = cost3 x y z :=
    (hessianKRValue_eq_beckmannValue hadm hbal).symm.trans hkr_eq
  exact ⟨hdiv, hen.trans hbeck_eq.symm, hkr_eq, hbeck_eq⟩

/-- Endpoint potential attainment: `quadHalfPotential` attains `cost3 x y y` on
`basicPointLoad x y y`, and `-quadHalfPotential` attains `cost3 x y x` on
`basicPointLoad x y x`. -/
theorem eval_quadHalfPotential_basicPointLoad_endpoints {d : ℕ}
    (x y : EuclideanSpace ℝ (Fin d)) :
    (basicPointLoad x y y).eval quadHalfPotential = cost3 x y y ∧
      (basicPointLoad x y x).eval (fun ξ ↦ -quadHalfPotential ξ) = cost3 x y x := by
  have hneg_grad : ∀ ξ : EuclideanSpace ℝ (Fin d),
      gradient (fun w ↦ -quadHalfPotential w) ξ = -ξ := fun ξ ↦
    HasGradientAt.gradient (hasGradientAt_of_hasFDerivAt
      (by convert (hasFDerivAt_quadHalfPotential ξ).neg using 1; simp))
  refine ⟨?_, ?_⟩
  · rw [basicPointLoad_eval, sub_self, inner_zero_right, add_zero, quadHalfPotential_bregman_eq,
      cost3_apply, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
  · rw [basicPointLoad_eval, hneg_grad y, hneg_grad x, sub_self, inner_zero_right, add_zero,
      quadHalfPotential_apply, quadHalfPotential_apply, inner_neg_left, cost3_apply,
      sub_self, norm_zero, zero_pow two_ne_zero, zero_add, norm_sub_sq_real,
      inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm y x]
    ring

/-- **Exact exterior Kantorovich–Rubinstein value and strict suboptimality of `twoBarMeasure`**:
whenever $z \notin B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$,
`hessianKRValue (basicPointLoad x y z) = ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖` and this value is
strictly smaller than `cost3 x y z`. -/
theorem hessianKRValue_basicPointLoad_of_notMem_diameterBall {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ diameterBall x y) :
    hessianKRValue (basicPointLoad x y z) = ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖ ∧
      ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖ < cost3 x y z := by
  let E := EuclideanSpace ℝ (Fin d)
  let m : E := (2 : ℝ)⁻¹ • (x + y)
  have hlt : ‖x - y‖ / 2 < ‖z - m‖ := by
    rw [diameterBall_def, Metric.mem_closedBall, dist_eq_norm] at hz
    exact lt_of_not_ge hz
  have hzm_pos : 0 < ‖z - m‖ := lt_of_le_of_lt (by positivity) hlt
  have hcost_eq : ∀ p : E, cost3 x y p = ‖p - m‖ ^ 2 + (‖x - y‖ / 2) ^ 2 := fun p ↦ by
    let h : E := (2 : ℝ)⁻¹ • (y - x)
    have hpx : p - x = (p - m) + h := by dsimp [m, h]; module
    have hpy : p - y = (p - m) - h := by dsimp [m, h]; module
    have hhn : ‖h‖ = ‖x - y‖ / 2 := by
      dsimp [h]; rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]; ring
    rw [cost3_apply, hpx, hpy, norm_add_sq_real (p - m) h, norm_sub_sq_real (p - m) h, hhn]
    ring
  have hstrict : ‖z - m‖ * ‖x - y‖ < cost3 x y z := by
    have hdiff : cost3 x y z - ‖z - m‖ * ‖x - y‖ = (‖z - m‖ - ‖x - y‖ / 2) ^ 2 := by
      rw [hcost_eq z]; ring
    linarith [sq_pos_of_pos (sub_pos.mpr hlt), hdiff]
  refine ⟨?_, hstrict⟩
  by_cases hxy : x = y
  · subst hxy
    have h0_eval : ∀ u : E → ℝ, (basicPointLoad x x z).eval u = 0 := fun u ↦ by
      rw [basicPointLoad_eval]; ring
    rw [sub_self, norm_zero, mul_zero, hessianKRValue_def]
    refine le_antisymm
      (csSup_le ⟨0, quadHalfPotential, hasOneLipGrad_quadHalfPotential, (h0_eval _).symm⟩ ?_)
      (le_csSup ⟨0, by rintro _ ⟨u, _, rfl⟩; rw [h0_eval]⟩
        ⟨quadHalfPotential, hasOneLipGrad_quadHalfPotential, (h0_eval _).symm⟩)
    rintro _ ⟨u, _, rfl⟩; rw [h0_eval]
  · have hyx_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
    have hupper : ∀ u : E → ℝ, MeasureTheory.HasOneLipGrad u →
        (basicPointLoad x y z).eval u ≤ ‖z - m‖ * ‖x - y‖ := fun u hu ↦ by
      let t : ℝ := ‖x - y‖ / (2 * ‖z - m‖)
      have ht_pos : 0 < t := by dsimp [t]; rw [norm_sub_rev]; positivity
      have ht_lt1 : t < 1 := by
        dsimp [t]; rw [div_lt_one (by positivity)]; linarith
      let w : E := m + t • (z - m)
      have h3pt : (u y + ⟪gradient u y, w - y⟫) - (u x + ⟪gradient u x, w - x⟫) ≤ cost3 x y w := by
        rw [cost3_apply]
        exact (MeasureTheory.hasOneLipGrad_iff_threePoint
          ((MeasureTheory.hasOneLipGrad_iff.mp hu).1.differentiable one_ne_zero)).mp hu x y w
      have hdecomp : (basicPointLoad x y z).eval u =
          ((u y + ⟪gradient u y, w - y⟫) - (u x + ⟪gradient u x, w - x⟫)) +
            ⟪gradient u y - gradient u x, z - w⟫ := by
        rw [basicPointLoad_eval]
        have h1 : ⟪gradient u y, z - y⟫ = ⟪gradient u y, w - y⟫ + ⟪gradient u y, z - w⟫ := by
          rw [← inner_add_right, show (w - y) + (z - w) = z - y by abel]
        have h2 : ⟪gradient u x, z - x⟫ = ⟪gradient u x, w - x⟫ + ⟪gradient u x, z - w⟫ := by
          rw [← inner_add_right, show (w - x) + (z - w) = z - x by abel]
        rw [h1, h2, inner_sub_left]; ring
      have hcs : ⟪gradient u y - gradient u x, z - w⟫ ≤ ‖x - y‖ * ‖z - w‖ :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right (hu.norm_gradient_sub_le y x) (norm_nonneg _)).trans_eq
            (by rw [norm_sub_rev])))
      have hwm : ‖w - m‖ = ‖x - y‖ / 2 := by
        dsimp [w]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        dsimp [t]; rw [norm_sub_rev x y]; field_simp [hzm_pos.ne']
      have hzw : ‖z - w‖ = ‖z - m‖ - ‖x - y‖ / 2 := by
        have hsub : z - w = (1 - t) • (z - m) := by
          dsimp [w]; rw [sub_smul, one_smul]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (sub_pos.mpr ht_lt1).le]
        dsimp [t]; rw [norm_sub_rev x y]; field_simp [hzm_pos.ne']
      have hcw : cost3 x y w = ‖x - y‖ ^ 2 / 2 := by rw [hcost_eq w, hwm]; ring
      calc (basicPointLoad x y z).eval u
          = ((u y + ⟪gradient u y, w - y⟫) - (u x + ⟪gradient u x, w - x⟫)) +
              ⟪gradient u y - gradient u x, z - w⟫ := hdecomp
        _ ≤ cost3 x y w + ‖x - y‖ * ‖z - w‖ := add_le_add h3pt hcs
        _ = ‖x - y‖ ^ 2 / 2 + ‖x - y‖ * (‖z - m‖ - ‖x - y‖ / 2) := by rw [hcw, hzw]
        _ = ‖z - m‖ * ‖x - y‖ := by ring
    let e₁ : E := ‖y - x‖⁻¹ • (y - x)
    let e₂ : E := ‖z - m‖⁻¹ • (z - m)
    have hunit : ∀ {w : E}, 0 < ‖w‖ → ‖‖w‖⁻¹ • w‖ = 1 := fun {w} hw ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne']
    have he₁ : ‖e₁‖ = 1 := hunit hyx_pos
    have he₂ : ‖e₂‖ = 1 := hunit hzm_pos
    have hex_T : ∃ T : E →L[ℝ] E, (∀ a b, ⟪T a, b⟫ = ⟪a, T b⟫) ∧
        (∀ v, ‖T v‖ ≤ ‖v‖) ∧ T e₁ = e₂ := by
      by_cases hs0 : e₁ + e₂ = 0
      · refine ⟨-ContinuousLinearMap.id ℝ E, fun a b ↦ by simp, fun v ↦ by simp, ?_⟩
        simp only [neg_apply, ContinuousLinearMap.id_apply]
        exact (eq_neg_of_add_eq_zero_right hs0).symm
      · let s : E := e₁ + e₂
        have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
        let us : E := ‖s‖⁻¹ • s
        have hus : ‖us‖ = 1 := hunit hs_pos
        let T : E →L[ℝ] E :=
          ((2 : ℝ) • innerSL ℝ us).smulRight us - ContinuousLinearMap.id ℝ E
        have hT_app : ∀ v : E, T v = (2 * ⟪us, v⟫) • us - v := fun v ↦ by simp [T]
        refine ⟨T, fun a b ↦ ?_, fun v ↦ ?_, ?_⟩
        · rw [hT_app a, hT_app b, inner_sub_left, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_comm a us]; ring
        · have hsq : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := by
            rw [hT_app v, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hus,
              one_pow, mul_one, real_inner_smul_left us v (2 * ⟪us, v⟫)]; ring
          nlinarith [norm_nonneg (T v), norm_nonneg v]
        · rw [hT_app e₁]
          have hss : ‖s‖ ^ 2 = 2 * ⟪s, e₁⟫ := by
            dsimp [s]; rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
              he₁, he₂, real_inner_comm e₂ e₁]; ring
          have hcoef : (2 * ⟪us, e₁⟫) • us = e₁ + e₂ := by
            dsimp [us]; rw [real_inner_smul_left, smul_smul,
              show 2 * (‖s‖⁻¹ * ⟪s, e₁⟫) * ‖s‖⁻¹ = (2 * ⟪s, e₁⟫) / ‖s‖ ^ 2 by ring,
              ← hss, div_self (sq_pos_of_pos hs_pos).ne', one_smul]
          rw [hcoef, add_sub_cancel_left]
    obtain ⟨T, hTsym, hTnorm, hTe₁⟩ := hex_T
    let u_opt : E → ℝ := fun ξ ↦ (2 : ℝ)⁻¹ * ⟪ξ, T ξ⟫
    have hfd_opt : ∀ ξ : E, HasFDerivAt u_opt (toDual ℝ E (T ξ)) ξ := fun ξ ↦ by
      have h1 : HasFDerivAt (fun w : E ↦ ⟪w, T w⟫)
          (fderivInnerCLM ℝ (ξ, T ξ) ∘SL (ContinuousLinearMap.id ℝ E).prod T) ξ :=
        HasFDerivAt.inner ℝ (hasFDerivAt_id ξ) (T.hasFDerivAt (x := ξ))
      have h2 := h1.const_mul (2 : ℝ)⁻¹
      refine h2.congr_fderiv ?_
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        toDual_apply_apply, smul_eq_mul]
      rw [← hTsym ξ v, real_inner_comm v (T ξ)]
      ring
    have hgrad_opt : ∀ ξ : E, gradient u_opt ξ = T ξ := fun ξ ↦
      HasGradientAt.gradient (hasGradientAt_of_hasFDerivAt (hfd_opt ξ))
    have hu_opt_c1 : ContDiff ℝ 1 u_opt := by
      dsimp [u_opt]
      exact contDiff_const.mul (ContDiff.inner ℝ contDiff_id T.contDiff)
    have hu_opt_lip : MeasureTheory.HasOneLipGrad u_opt :=
      MeasureTheory.hasOneLipGrad_iff.mpr ⟨hu_opt_c1,
        LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ by
          rw [hgrad_opt, hgrad_opt, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
            ← map_sub]
          exact hTnorm (ξ₁ - ξ₂)⟩
    have heval_opt : (basicPointLoad x y z).eval u_opt = ‖z - m‖ * ‖x - y‖ := by
      rw [basicPointLoad_eval, hgrad_opt y, hgrad_opt x]; dsimp [u_opt]
      have hquad : ((2 : ℝ)⁻¹ * ⟪y, T y⟫ + ⟪T y, z - y⟫) -
          ((2 : ℝ)⁻¹ * ⟪x, T x⟫ + ⟪T x, z - x⟫) = ⟪T (y - x), z - m⟫ := by
        dsimp [m]
        rw [map_sub, inner_sub_left, inner_sub_right (T y) z y, inner_sub_right (T x) z x,
          inner_sub_right (T y), inner_sub_right (T x), real_inner_smul_right,
          real_inner_smul_right, inner_add_right, inner_add_right, real_inner_comm y (T y),
          real_inner_comm x (T x), real_inner_comm x (T y), hTsym x y]
        ring
      have hTyx : T (y - x) = ‖y - x‖ • e₂ := by
        conv_lhs => rw [show y - x = ‖y - x‖ • e₁ by
          dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hyx_pos.ne', one_smul]]
        rw [map_smul, hTe₁]
      have hzm_eq : z - m = ‖z - m‖ • e₂ := by
        dsimp [e₂]; rw [smul_smul, mul_inv_cancel₀ hzm_pos.ne', one_smul]
      rw [hquad]; conv_lhs => rw [hTyx, hzm_eq]
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₂,
        one_pow, mul_one, norm_sub_rev x y, mul_comm]
    have hbdd : BddAbove
        { r : ℝ | ∃ u, MeasureTheory.HasOneLipGrad u ∧ r = (basicPointLoad x y z).eval u } :=
      ⟨‖z - m‖ * ‖x - y‖, by rintro _ ⟨u, hu, rfl⟩; exact hupper u hu⟩
    rw [hessianKRValue_def]
    exact le_antisymm
      (csSup_le ⟨_, u_opt, hu_opt_lip, rfl⟩ fun _ ⟨u, hu, hr⟩ ↦ hr ▸ hupper u hu)
      (heval_opt ▸ le_csSup hbdd ⟨u_opt, hu_opt_lip, rfl⟩)

/-- **Remark 4.5 (strict suboptimality of `twoBarMeasure` off the affine line)**: whenever
$x \ne y$, $z \notin B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$, and
$z \notin \mathrm{aff}\{x, y\}$, the open arms `(z, x)` and `(z, y)` are disjoint, so
`beckmannEnergy (twoBarMeasure x y z) = cost3 x y z` and `twoBarMeasure x y z` is strictly
suboptimal for `beckmannValue (basicPointLoad x y z)`. -/
theorem twoBarMeasure_strict_suboptimal_of_notMem_diameterBall_notMem_affineSpan
    {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y)
    (hz : z ∉ diameterBall x y)
    (hcol : z ∉ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin d)))) :
    beckmannEnergy (twoBarMeasure x y z) = cost3 x y z ∧
      beckmannValue (basicPointLoad x y z) < beckmannEnergy (twoBarMeasure x y z) := by
  have hdisj : Disjoint (openSegment ℝ z x) (openSegment ℝ z y) := by
    refine Set.disjoint_left.mpr ?_
    rintro ξ ⟨a₁, b₁, _, hb₁, hab₁, hξ₁⟩ ⟨a₂, b₂, _, hb₂, hab₂, hξ₂⟩
    by_cases hb : b₁ = b₂
    · exact hxy (smul_right_injective _ hb₁.ne'
        (add_left_cancel (a := a₁ • z) (by rw [hξ₁, ← hξ₂, show a₁ = a₂ by linarith, hb])))
    · have hba : b₂ - b₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      have hz_lm : z = AffineMap.lineMap x y (b₂ / (b₂ - b₁)) := by
        refine smul_right_injective _ hba ?_; dsimp only
        have heq : (1 - b₁) • z + b₁ • x = (1 - b₂) • z + b₂ • y := by
          rw [show (1 - b₁ : ℝ) = a₁ by linarith, show (1 - b₂ : ℝ) = a₂ by linarith]
          exact hξ₁.trans hξ₂.symm
        rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hba,
          show (b₂ - b₁) * (1 - b₂ / (b₂ - b₁)) = -b₁ by field_simp [hba]; ring]
        calc (b₂ - b₁) • z
            = ((1 - b₁) • z + b₁ • x) - ((1 - b₂) • z + b₂ • y) + (b₂ • y - b₁ • x) := by module
          _ = -b₁ • x + b₂ • y := by rw [heq, sub_self, zero_add]; module
      exact hcol (hz_lm ▸ AffineMap.lineMap_mem_affineSpan_pair _ x y)
  have hen := beckmannEnergy_twoBarMeasure_eq_of_disjoint_openSegment hdisj
  obtain ⟨_, hlt⟩ := hessianKRValue_basicPointLoad_of_notMem_diameterBall hz
  have hgap := hessianKRValue_eq_beckmannValue
    (basicPointLoad_isAdmissible x y z) (basicPointLoad_isBalanced x y z)
  exact ⟨hen, by linarith⟩

private lemma twoBarMeasure_neg_swap {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    twoBarMeasure x y z = -twoBarMeasure y x z := by
  refine VectorMeasure.ext fun s hs ↦ ?_
  rw [neg_apply, twoBarMeasure_apply x y z hs, twoBarMeasure_apply y x z hs, neg_sub]

open scoped Matrix.Norms.Frobenius in
private lemma beckmannEnergy_twoBarMeasure_of_line_lt_zero {d : ℕ}
    {x y z : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) {t : ℝ} (ht : t < 0)
    (hz : z = x + t • (y - x)) :
    beckmannEnergy (twoBarMeasure x y z) = ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖ := by
  let E := EuclideanSpace ℝ (Fin d); let L : ℝ := ‖y - x‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  let e : E := L⁻¹ • (y - x)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e, L]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le),
      inv_mul_cancel₀ hL_pos.ne']
  have hLe : L • e = y - x := by
    dsimp [e, L]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
  let a : ℝ := (-t) * L
  have hray : ∀ {w : E} {c : ℝ}, 0 < c → w - z = c • e →
      z ≠ w ∧ ‖w - z‖ = c ∧ ‖w - z‖⁻¹ • (w - z) = e := fun {w c} hc hwz ↦ by
    have hnw : ‖w - z‖ = c := by rw [hwz, norm_smul, Real.norm_of_nonneg hc.le, he_norm, mul_one]
    exact ⟨fun h ↦ by rw [h, sub_self, norm_zero] at hnw; exact hc.ne' hnw.symm,
      hnw, by rw [hnw, hwz, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  have hxz_vec : x - z = a • e := by rw [hz, ← hLe]; dsimp [a]; module
  have hyz_vec : y - z = (a + L) • e := by
    rw [show y - z = (1 - t) • (y - x) by rw [hz]; module, ← hLe, smul_smul]
    dsimp [a]; rw [show (1 - t) * L = -t * L + L by ring]
  obtain ⟨hzx, hxz_norm, he_zx⟩ := hray (mul_pos (neg_pos.mpr ht) hL_pos) hxz_vec
  obtain ⟨hzy, hyz_norm, he_zy⟩ :=
    hray (by have := mul_pos (neg_pos.mpr ht) hL_pos; positivity) hyz_vec
  let γ : ℝ → E := fun u ↦ z + u • e; let γxy : ℝ → E := fun v ↦ x + v • e
  have hγxy_eq : ∀ v : ℝ, γxy v = γ (a + v) := fun v ↦ by
    have hxa : x = z + a • e := by rw [← hxz_vec]; abel
    dsimp [γxy, γ]; rw [hxa, add_smul]; abel
  let μH1 : Measure E := μH[1]; let θxy : Measure E := μH1.restrict (segment ℝ x y)
  have := isFiniteMeasure_hausdorffMeasure_restrict_segment x y
  let M : E → Matrix (Fin d) (Fin d) ℝ := fun ξ ↦ (-‖ξ - z‖) • rankOneSymm e
  have hM_eq : beckmannEnergy (twoBarMeasure x y z) = ∫ ξ, Matrix.nuclearNorm (M ξ) ∂θxy := by
    have hK := TauCeti.isCompact_segment ℝ x y
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (by fun_prop : Continuous fun ξ : E ↦ -‖ξ - z‖).continuousOn
    have hM_int : Integrable M θxy :=
      ((integrable_const C).mono' (by fun_prop)
        ((ae_restrict_mem hK.measurableSet).mono hC)).smul_const _
    have heq_σ : twoBarMeasure x y z = θxy.withDensityᵥ M := by
      refine VectorMeasure.ext fun s hs ↦
        Eq.trans ?_ (by convert (withDensityᵥ_apply hM_int hs).symm)
      have hseg_eq : ∀ {p q : E} (hpq : p ≠ q), (∫ ξ in s ∩ segment ℝ p q, ‖ξ - z‖ ∂μH1) =
          ∫ u in (0 : ℝ)..‖q - p‖,
            s.indicator (fun ξ ↦ ‖ξ - z‖) (p + u • (‖q - p‖⁻¹ • (q - p))) := fun {p q} hpq ↦ by
        let α : ℝ → E := fun u ↦ p + u • (‖q - p‖⁻¹ • (q - p))
        rw [← Measure.restrict_restrict hs, ← integral_indicator hs,
          hausdorffMeasure_restrict_segment_eq_map hpq,
          integral_map (by fun_prop : Continuous α).aemeasurable
            ((by fun_prop : Continuous fun ξ : E ↦ ‖ξ - z‖).measurable.indicator
              hs).aestronglyMeasurable,
          ← restrict_Ioc_eq_restrict_Icc,
          ← intervalIntegral.integral_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)).le]
      have hint_ii : ∀ u₀ u₁ : ℝ,
          IntervalIntegrable (fun u : ℝ ↦ s.indicator (fun ξ ↦ ‖ξ - z‖) (γ u)) volume u₀ u₁ :=
        fun u₀ u₁ ↦ ((by fun_prop : Continuous fun u ↦ ‖γ u - z‖).intervalIntegrable u₀ u₁).mono_fun
          ((((by fun_prop : Continuous fun ξ : E ↦ ‖ξ - z‖).measurable.indicator hs).comp
            (by fun_prop : Continuous γ).measurable).aestronglyMeasurable.restrict)
          (ae_of_all _ fun u ↦ by by_cases hm : γ u ∈ s <;> simp [hm])
      rw [twoBarMeasure_apply x y z hs]; simp only [hzx, hzy, ↓reduceIte, he_zx, he_zy]
      rw [← sub_smul, show (∫ ξ in s, M ξ ∂θxy) =
          (-(∫ ξ in s ∩ segment ℝ x y, ‖ξ - z‖ ∂μH1)) • rankOneSymm e from by
        rw [show (fun ξ : E ↦ M ξ) = fun ξ ↦ (-‖ξ - z‖) • rankOneSymm e from rfl,
          integral_smul_const, integral_neg, Measure.restrict_restrict hs]]
      congr 1
      have h1 := hseg_eq hzx; have h2 := hseg_eq hzy; have h3 := hseg_eq hxy
      rw [he_zx, hxz_norm] at h1; rw [he_zy, hyz_norm] at h2
      have h3' : (∫ ξ in s ∩ segment ℝ x y, ‖ξ - z‖ ∂μH1) =
          ∫ u in a..a + L, s.indicator (fun ξ ↦ ‖ξ - z‖) (γ u) := by
        rw [h3]; change (∫ v in (0 : ℝ)..L, s.indicator (fun ξ ↦ ‖ξ - z‖) (γxy v)) = _
        simp_rw [hγxy_eq]
        simpa using intervalIntegral.integral_comp_add_left
          (fun u : ℝ ↦ s.indicator (fun ξ ↦ ‖ξ - z‖) (γ u)) a (a := 0) (b := L)
      rw [h1, h2, h3']
      linarith [intervalIntegral.integral_add_adjacent_intervals (hint_ii 0 a) (hint_ii a (a + L))]
    rw [heq_σ]; convert beckmannEnergy_withDensityᵥ hM_int
      (Eventually.of_forall fun _ ↦ (isSymm_rankOneSymm e).smul _)
  have hval : (fun ξ : E ↦ Matrix.nuclearNorm (M ξ)) = fun ξ ↦ ‖ξ - z‖ := funext fun ξ ↦ by
    dsimp [M]; rw [Matrix.nuclearNorm_smul, abs_neg, abs_of_nonneg (norm_nonneg _),
      nuclearNorm_rankOneSymm, he_norm, one_pow, mul_one]
  rw [hM_eq, hval]; change ∫ ξ : E, ‖ξ - z‖ ∂(μH1.restrict (segment ℝ x y)) = _
  rw [hausdorffMeasure_restrict_segment_eq_map hxy,
    integral_map (by fun_prop : Continuous γxy).aemeasurable (by fun_prop),
    ← restrict_Ioc_eq_restrict_Icc, ← intervalIntegral.integral_of_le hL_pos.le]
  have hcongr : (∫ v in (0 : ℝ)..L, ‖γxy v - z‖) = ∫ v in (0 : ℝ)..L, (a + v) := by
    refine intervalIntegral.integral_congr ?_; rw [Set.uIcc_of_le hL_pos.le]; intro v hv
    dsimp only; rw [hγxy_eq v]; dsimp [γ]
    rw [add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith [hv.1, mul_pos (neg_pos.mpr ht) hL_pos]), he_norm, mul_one]
  rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, smul_eq_mul,
    integral_id, show ‖z - (2 : ℝ)⁻¹ • (x + y)‖ = (1 / 2 - t) * L by
      rw [show z - (2 : ℝ)⁻¹ • (x + y) = (t - 1 / 2) • (y - x) by rw [hz]; module,
        norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub],
    norm_sub_rev x y]
  dsimp [a, L]; ring

/-- **Remark 4.5 (collinear-extension cancellation optimality)**: whenever
$z \in \mathrm{aff}\{x, y\}$ and $z \notin B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$,
cancellation between the overlapping positive and negative arms reduces the Beckmann energy of
`twoBarMeasure x y z` to $\|z - \frac{x+y}{2}\| \|x - y\|$, making `twoBarMeasure x y z`
optimal for `basicPointLoad x y z`. -/
theorem twoBarMeasure_optimal_of_notMem_diameterBall_mem_affineSpan
    {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} (hz : z ∉ diameterBall x y)
    (hcol : z ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin d)))) :
    beckmannEnergy (twoBarMeasure x y z) = ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖ ∧
      beckmannEnergy (twoBarMeasure x y z) = beckmannValue (basicPointLoad x y z) ∧
      HasDiv2 (twoBarMeasure x y z) (basicPointLoad x y z) := by
  have hkr := (hessianKRValue_basicPointLoad_of_notMem_diameterBall hz).1
  have hgap := hessianKRValue_eq_beckmannValue
    (basicPointLoad_isAdmissible x y z) (basicPointLoad_isBalanced x y z)
  suffices hen : beckmannEnergy (twoBarMeasure x y z) =
      ‖z - (2 : ℝ)⁻¹ • (x + y)‖ * ‖x - y‖ from ⟨hen, by linarith, hasDiv2_twoBarMeasure x y z⟩
  by_cases hxy : x = y
  · subst hxy
    have h0 : twoBarMeasure x x z = 0 := VectorMeasure.ext fun s hs ↦ by
      simp [twoBarMeasure_apply x x z hs]
    rw [h0, beckmannEnergy_zero, sub_self, norm_zero, mul_zero]
  · obtain ⟨t, ht_eq⟩ := vadd_left_mem_affineSpan_pair.mp
      (show (z - x) +ᵥ x ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin d))) by
        simpa [vadd_eq_add] using hcol)
    have hz_eq : z = x + t • (y - x) := by
      have h : z - x = t • (y - x) := by simpa [vsub_eq_sub] using ht_eq.symm
      rw [← h]; abel
    have hlt : ‖x - y‖ / 2 < ‖z - (2 : ℝ)⁻¹ • (x + y)‖ := by
      rw [diameterBall_def, Metric.mem_closedBall, dist_eq_norm] at hz; exact lt_of_not_ge hz
    have hzm_eq : ‖z - (2 : ℝ)⁻¹ • (x + y)‖ = |t - 1 / 2| * ‖x - y‖ := by
      rw [show z - (2 : ℝ)⁻¹ • (x + y) = (t - 1 / 2) • (y - x) by rw [hz_eq]; module,
        norm_smul, Real.norm_eq_abs, norm_sub_rev y x]
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have habs : 1 / 2 < |t - 1 / 2| := by rw [hzm_eq] at hlt; nlinarith
    rcases lt_or_gt_of_ne (show t - 1 / 2 ≠ 0 by
        intro h0; rw [h0, abs_zero] at habs; norm_num at habs) with hneg | hpos
    · rw [abs_of_neg hneg] at habs
      exact beckmannEnergy_twoBarMeasure_of_line_lt_zero hxy (by linarith) hz_eq
    · rw [abs_of_pos hpos] at habs
      have hz_swap : z = y + (1 - t) • (x - y) := by rw [hz_eq]; module
      rw [twoBarMeasure_neg_swap, beckmannEnergy_neg,
        beckmannEnergy_twoBarMeasure_of_line_lt_zero (Ne.symm hxy) (by linarith) hz_swap,
        add_comm y x, norm_sub_rev y x]

/-- **Remark 4.5 dichotomy**: for $x \ne y$ and
$z \notin B\bigl(\frac{x+y}{2}, \frac{\|x-y\|}{2}\bigr)$, `twoBarMeasure x y z` is optimal for
`beckmannValue (basicPointLoad x y z)` if and only if $z \in \mathrm{aff}\{x, y\}$. -/
theorem beckmannEnergy_twoBarMeasure_eq_beckmannValue_iff_of_notMem_diameterBall
    {d : ℕ} {x y z : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y)
    (hz : z ∉ diameterBall x y) :
    beckmannEnergy (twoBarMeasure x y z) = beckmannValue (basicPointLoad x y z) ↔
      z ∈ affineSpan ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨fun heq ↦ by
    by_contra hnot
    exact (twoBarMeasure_strict_suboptimal_of_notMem_diameterBall_notMem_affineSpan
      hxy hz hnot).2.ne' heq,
    fun hmem ↦ (twoBarMeasure_optimal_of_notMem_diameterBall_mem_affineSpan hz hmem).2.1⟩

end BasicFirstOrderLoads

end Papers.arxiv_2412_00516
