module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Ioan Bot, Dang-Khoa Nguyen, "Tikhonov
   regularization of monotone operator flows not only ensures strong convergence of the
   trajectories but also speeds up the vanishing of the residuals", arXiv:2406.00852,
   https://arxiv.org/abs/2406.00852, DOI: https://doi.org/10.1016/j.jco.2026.102029. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import PaperLib.Optimization.MonotoneEquation.HilbertACOpial
public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tikhonov Regularization of Monotone Operator Flows: Core Definitions and Foundational API

Core definitions, projection and demiclosedness interfaces, trajectory solution predicates,
regularity and Cauchy–Lipschitz global existence/uniqueness upgrades, Lyapunov energy functionals,
and extended-real rate indices for Radu Ioan Boț and Dang-Khoa Nguyen, *Tikhonov regularization of
monotone operator flows not only ensures strong convergence of the trajectories but also speeds up
the vanishing of the residuals* (`arXiv:2406.00852`, `main.tex`).
Discrete-time operator and iteration definitions live in `Papers.«arxiv-2406.00852».DiscreteDefs`.

All Hilbert-space results are formulated on arbitrary infinite-dimensional real Hilbert spaces
`{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` with zero
finite-dimensionality or separability restrictions.

## Main declarations

- **Shifted operator, nearest-point projections, and weak-strong demiclosedness**:
  `shiftedOp`, `isMonotoneOperator_shiftedOp`, `continuous_shiftedOp`, `lipschitzWith_shiftedOp`,
  `mem_zeroSet_shiftedOp_iff`, `nonempty_zeroSet_shiftedOp_iff`, `nearestPointProj_zeroSet_mem`,
  `inner_sub_nearestPointProj_zeroSet_le_zero`, `nearestPointProj_zeroSet_shiftedOp_zero`,
  `nearestPointProj_fixedPoints_mem`, `inner_sub_nearestPointProj_fixedPoints_le_zero`,
  `mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_norm_zero`.
- **Strong global solution and regularization predicates**:
  `IsMonotoneFlowSol`, `IsTikhonovFlowSol`, `IsTikhonovReg`, `IsTikhonovReg.not_integrableOn_Ici`,
  `isTikhonovReg_iff_not_integrableOn`, `IsRescaledTikhonovSol`, `IsRescaledTikhonovReg`,
  `IsAnchoredTikhonovSol`, `IsSecondOrderDampedSol`, `IsFastOGDASol`, `isTikhonovFlowSol_zero`,
  `eq_exp_neg_integral_of_isTikhonovFlowSol_zero`,
  `tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero`,
  `tendsto_zero_iff_not_integrableOn_of_isTikhonovFlowSol_zero`,
  `forall_tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero`,
  `forall_tendsto_zero_iff_not_integrableOn_of_isTikhonovFlowSol_zero`,
  `tikhonovFlowSol_zero_init_zero_counterexample`,
  `existsUnique_isAnchoredTikhonovSol_of_lipschitzWith`,
  `existsUnique_isRescaledTikhonovSol_of_lipschitzWith`,
  `existsUnique_isTikhonovFlowSol_of_lipschitzWith`,
  `existsUnique_isMonotoneFlowSol_of_lipschitzWith`.
- **Auxiliary energies, distance bounds, and `EReal` rate indices**:
  `tikhonovGamma`, `tikhonovPhi`, `tikhonovPsi`, `initAnchorBound`, `maxInfDistBound`,
  `infAnchorBound`, `epsInfIndex`, `epsSupIndex`, `deltaInfIndex`, `deltaSupIndex`,
  `betaInfIndex`, `betaSupIndex`, `sInf_coe_image_Ici_le_sSup`,
  `exists_gt_forall_ge_of_coe_lt_sInf_Ici`, `exists_lt_forall_le_of_sSup_Ici_lt_coe`,
  `exists_nonneg_lt_one_forall_abs_le_of_sInf_sSup_Ici`, `sInf_eq_coe_and_sSup_eq_coe_Ici_iff`.

## Source correspondence

Anchored to `main.tex`:

- `\label{sec1}`, `\label{Halpern:Au}`, `\label{sec41}`: `shiftedOp`, projections on
  `MonotoneEquation.zeroSet M` and `Function.fixedPoints T`, and
  `mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_norm_zero`.
- `\label{ds:simp}`, `\label{ds:Tikhonov}`, `\label{cond:eps}`, `\label{remark21}`,
  `\label{remark21:M0}`, `\label{ds:rescaling}`, `\label{cond:beta-delta}`, `\label{ds:anchor}`,
  `\label{ds:second-order}`, `\label{ds:fast-OGDA}`: continuous-time flow solution and
  regularization predicates, everywhere-differentiability upgrades, zero-operator explicit
  trajectory and convergence characterization, and global Cauchy–Lipschitz existence/uniqueness.
- `\label{defi:gamma}`, `\label{gamma:der}`, `\label{gamma:second}`, `\label{defi:phi}`,
  `\label{defi:g}`, `\label{defi:D0}`, `\label{sec2}`, `\label{sec23}`, `\label{sec3}`:
  `tikhonovGamma`, `tikhonovPhi`, `tikhonovPsi`, `initAnchorBound`, `maxInfDistBound`,
  `infAnchorBound`, `epsInfIndex`, `epsSupIndex`, `deltaInfIndex`, `deltaSupIndex`,
  `betaInfIndex`, `betaSupIndex`, and `EReal` infimum/supremum extraction on `Set.Ici a`.

See `README.md#formalization-notes` for notes on Remark 2.1(ii)
(`tikhonovFlowSol_zero_init_zero_counterexample`) and `infAnchorBound` vs. `maxInfDistBound`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00852

open Filter Finset Function MeasureTheory MonotoneEquation Set
open scoped Topology InnerProductSpace NNReal

/-! ### Section 1: Shifted Operator, Nearest-Point Projections, and Demiclosedness -/

section ShiftedOpAlgebra

/-- The anchor-shifted operator $M^v(z) = M(z + v)$ translating the argument by $v$. -/
def shiftedOp {H : Type*} [Add H] (M : H → H) (v : H) : H → H := fun z ↦ M (z + v)

theorem shiftedOp_def {H : Type*} [Add H] (M : H → H) (v : H) :
    shiftedOp M v = fun z ↦ M (z + v) := rfl

@[simp, grind =]
theorem shiftedOp_apply {H : Type*} [Add H] (M : H → H) (v z : H) :
    shiftedOp M v z = M (z + v) := rfl

@[simp, grind =]
theorem shiftedOp_zero {H : Type*} [AddZeroClass H] (M : H → H) : shiftedOp M 0 = M := by
  funext z; simp

@[grind =]
theorem mem_zeroSet_shiftedOp_iff {H : Type*} [Add H] [Zero H] {M : H → H} {v z : H} :
    z ∈ MonotoneEquation.zeroSet (shiftedOp M v) ↔ z + v ∈ MonotoneEquation.zeroSet M := by
  simp [MonotoneEquation.mem_zeroSet_iff]

@[simp, grind =]
theorem nonempty_zeroSet_shiftedOp_iff {H : Type*} [AddGroup H] {M : H → H} {v : H} :
    (MonotoneEquation.zeroSet (shiftedOp M v)).Nonempty ↔
      (MonotoneEquation.zeroSet M).Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z + v, mem_zeroSet_shiftedOp_iff.mp hz⟩,
    fun ⟨w, hw⟩ ↦ ⟨w - v, mem_zeroSet_shiftedOp_iff.mpr (by simpa using hw)⟩⟩

/-- Translating a continuous operator on a normed additive group preserves continuity. -/
theorem continuous_shiftedOp {H : Type*} [NormedAddCommGroup H] {M : H → H}
    (hM : Continuous M) (v : H) : Continuous (shiftedOp M v) :=
  hM.comp (continuous_id.add continuous_const)

/-- Translating a $K$-Lipschitz operator preserves its Lipschitz constant $K$. -/
theorem lipschitzWith_shiftedOp {H : Type*} [SeminormedAddCommGroup H] {K : ℝ≥0} {M : H → H}
    (hM : LipschitzWith K M) (v : H) : LipschitzWith K (shiftedOp M v) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [shiftedOp_apply, dist_eq_norm, add_sub_add_right_eq_sub] using
      hM.dist_le_mul (x + v) (y + v)

/-- Translating a monotone operator on a real inner product space preserves monotonicity. -/
theorem isMonotoneOperator_shiftedOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : H → H} (hM : IsMonotoneOperator M) (v : H) : IsMonotoneOperator (shiftedOp M v) := by
  rw [isMonotoneOperator_iff] at hM ⊢
  intro x y
  simpa only [shiftedOp_apply, add_sub_add_right_eq_sub] using hM (x + v) (y + v)

end ShiftedOpAlgebra

section ProjectionsAndDemiclosedness

/-- **Sequential weak-strong demiclosedness at zero**: if $M : H \to H$ is monotone and continuous
on a real inner product space, $u_n \rightharpoonup \widehat{x}$ weakly, and $\|M(u_n)\| \to 0$,
then $\widehat{x} \in \mathrm{zer}\,M$. -/
theorem mem_zeroSet_of_tendsto_toWeakSpace_of_tendsto_norm_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {M : H → H}
    (hM : IsMonotoneOperator M) (hcont : Continuous M) {u : ℕ → H} {x_hat : H}
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H x_hat)))
    (hnorm : Tendsto (fun n ↦ ‖M (u n)‖) atTop (𝓝 0)) :
    x_hat ∈ MonotoneEquation.zeroSet M := by
  have hmax := MonotoneOperator.isMaximalMonotone_ofFun_of_continuous hM hcont
  have hMu : Tendsto (fun n ↦ M (u n)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hmem := hmax.mem_of_tendsto_toWeakSpace_of_tendsto hw hMu fun _ ↦
    MonotoneOperator.mem_ofFun_iff.mpr rfl
  exact MonotoneEquation.mem_zeroSet_iff.mpr (MonotoneOperator.mem_ofFun_iff.mp hmem).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a continuous monotone operator $M : H \to H$ on a real Hilbert space with nonempty zero set,
the nearest-point projection $\pi_{\mathrm{zer}\,M}(v)$ belongs to $\mathrm{zer}\,M$. -/
theorem nearestPointProj_zeroSet_mem {M : H → H} (hM : IsMonotoneOperator M) (hcont : Continuous M)
    (hne : (MonotoneEquation.zeroSet M).Nonempty) (v : H) :
    Metric.nearestPointProj (MonotoneEquation.zeroSet M) v ∈ MonotoneEquation.zeroSet M := by
  refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hne
    (MonotoneEquation.isClosed_zeroSet hcont) (MonotoneEquation.convex_zeroSet hM hcont)]
  exact mem_univ v

/-- Variational characterization of the nearest-point projection onto $\mathrm{zer}\,M$:
$\langle \xi - \pi_{\mathrm{zer}\,M}(v), v - \pi_{\mathrm{zer}\,M}(v) \rangle \le 0$ for every
$\xi \in \mathrm{zer}\,M$. -/
theorem inner_sub_nearestPointProj_zeroSet_le_zero {M : H → H} (hM : IsMonotoneOperator M)
    (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty) (v : H)
    {ξ : H} (hξ : ξ ∈ MonotoneEquation.zeroSet M) :
    ⟪ξ - Metric.nearestPointProj (MonotoneEquation.zeroSet M) v,
      v - Metric.nearestPointProj (MonotoneEquation.zeroSet M) v⟫_ℝ ≤ 0 := by
  rw [real_inner_comm]
  exact (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne
    (MonotoneEquation.isClosed_zeroSet hcont)
    (MonotoneEquation.convex_zeroSet hM hcont) v).2 ξ hξ

/-- Translation identity for the minimum-norm zero of the shifted operator $M^v$:
$\pi_{\mathrm{zer}\,M^v}(0) = \pi_{\mathrm{zer}\,M}(v) - v$. -/
theorem nearestPointProj_zeroSet_shiftedOp_zero {M : H → H} (hM : IsMonotoneOperator M)
    (hcont : Continuous M) (hne : (MonotoneEquation.zeroSet M).Nonempty) (v : H) :
    Metric.nearestPointProj (MonotoneEquation.zeroSet (shiftedOp M v)) 0 =
      Metric.nearestPointProj (MonotoneEquation.zeroSet M) v - v := by
  have hM_sh := isMonotoneOperator_shiftedOp hM v
  have hcont_sh := continuous_shiftedOp hcont v
  have hne_sh : (MonotoneEquation.zeroSet (shiftedOp M v)).Nonempty :=
    nonempty_zeroSet_shiftedOp_iff.mpr hne
  have hconv_sh := MonotoneEquation.convex_zeroSet hM_sh hcont_sh
  have hunp : (0 : H) ∈ Metric.unpSet (MonotoneEquation.zeroSet (shiftedOp M v)) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne_sh
      (MonotoneEquation.isClosed_zeroSet hcont_sh) hconv_sh]
    exact mem_univ 0
  symm
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero hconv_sh]
  refine ⟨mem_zeroSet_shiftedOp_iff.mpr (by
      simpa using nearestPointProj_zeroSet_mem hM hcont hne v), fun q hq ↦ ?_⟩
  have hvi := inner_sub_nearestPointProj_zeroSet_le_zero hM hcont hne v
    (mem_zeroSet_shiftedOp_iff.mp hq)
  rw [real_inner_comm] at hvi
  have h0 : (0 : H) - (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v - v) =
      v - Metric.nearestPointProj (MonotoneEquation.zeroSet M) v := by abel
  have hq_eq : q - (Metric.nearestPointProj (MonotoneEquation.zeroSet M) v - v) =
      q + v - Metric.nearestPointProj (MonotoneEquation.zeroSet M) v := by abel
  rwa [h0, hq_eq]

/-- For a $1$-Lipschitz operator $T : H \to H$ on a real Hilbert space with nonempty fixed-point
set, the nearest-point projection $\pi_{\mathrm{Fix}\,T}(v)$ is a fixed point of $T$. -/
theorem nearestPointProj_fixedPoints_mem {T : H → H} (hT : LipschitzWith 1 T)
    (hne : (Function.fixedPoints T).Nonempty) (v : H) :
    Metric.nearestPointProj (Function.fixedPoints T) v ∈ Function.fixedPoints T := by
  refine Metric.nearestPointProj_mem_of_mem_unpSet ?_
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hne
    (MonotoneOperator.isClosed_fixedPoints_of_lipschitzWith_one hT)
    (MonotoneOperator.convex_fixedPoints_of_lipschitzWith_one hT)]
  exact mem_univ v

/-- Variational characterization of the nearest-point projection onto $\mathrm{Fix}\,T$ for a
$1$-Lipschitz operator $T : H \to H$:
$\langle \xi - \pi_{\mathrm{Fix}\,T}(v), v - \pi_{\mathrm{Fix}\,T}(v) \rangle \le 0$ for every
$\xi \in \mathrm{Fix}\,T$. -/
theorem inner_sub_nearestPointProj_fixedPoints_le_zero {T : H → H} (hT : LipschitzWith 1 T)
    (hne : (Function.fixedPoints T).Nonempty) (v : H) {ξ : H} (hξ : ξ ∈ Function.fixedPoints T) :
    ⟪ξ - Metric.nearestPointProj (Function.fixedPoints T) v,
      v - Metric.nearestPointProj (Function.fixedPoints T) v⟫_ℝ ≤ 0 := by
  rw [real_inner_comm]
  exact (VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj hne
    (MonotoneOperator.isClosed_fixedPoints_of_lipschitzWith_one hT)
    (MonotoneOperator.convex_fixedPoints_of_lipschitzWith_one hT) v).2 ξ hξ

end ProjectionsAndDemiclosedness

/-! ### Section 2: Strong Global Solution and Regularization Predicates -/

section FlowPredicates

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Strong global solution predicate on $[t_0, +\infty)$ for $\dot{x}(t) + M(x(t)) = 0$ with
$x(t_0) = x_0$. -/
def IsMonotoneFlowSol (M : H → H) (t₀ : ℝ) (x₀ : H) (x : ℝ → H) : Prop :=
  x t₀ = x₀ ∧ (∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T) ∧
    (∀ T ≥ t₀, AbsolutelyContinuousOnInterval (fun t ↦ M (x t)) t₀ T) ∧
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀), deriv x t + M (x t) = 0

@[simp, grind =]
theorem isMonotoneFlowSol_iff {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H} :
    IsMonotoneFlowSol M t₀ x₀ x ↔
      x t₀ = x₀ ∧ (∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T) ∧
        (∀ T ≥ t₀, AbsolutelyContinuousOnInterval (fun t ↦ M (x t)) t₀ T) ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀), deriv x t + M (x t) = 0 := Iff.rfl

/-- Strong global solution predicate on $[t_0, +\infty)$ for
$\dot{x}(t) + M(x(t)) + \varepsilon(t) x(t) = 0$ with $x(t_0) = x_0$. -/
def IsTikhonovFlowSol (M : H → H) (ε : ℝ → ℝ) (t₀ : ℝ) (x₀ : H) (x : ℝ → H) : Prop :=
  x t₀ = x₀ ∧ (∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T) ∧
    (∀ T ≥ t₀, AbsolutelyContinuousOnInterval (fun t ↦ M (x t)) t₀ T) ∧
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀), deriv x t + M (x t) + ε t • x t = 0

@[simp, grind =]
theorem isTikhonovFlowSol_iff {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H} :
    IsTikhonovFlowSol M ε t₀ x₀ x ↔
      x t₀ = x₀ ∧ (∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T) ∧
        (∀ T ≥ t₀, AbsolutelyContinuousOnInterval (fun t ↦ M (x t)) t₀ T) ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ici t₀),
          deriv x t + M (x t) + ε t • x t = 0 := Iff.rfl

/-- Standing regularity and asymptotic conditions on a Tikhonov regularization function
$\varepsilon : [t_0, +\infty) \to (0, +\infty)$. -/
def IsTikhonovReg (t₀ : ℝ) (ε : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ε (Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 < ε t) ∧
    Tendsto ε atTop (𝓝 0) ∧ Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop

@[simp, grind =]
theorem isTikhonovReg_iff {t₀ : ℝ} {ε : ℝ → ℝ} :
    IsTikhonovReg t₀ ε ↔
      ContDiffOn ℝ 1 ε (Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 < ε t) ∧
        Tendsto ε atTop (𝓝 0) ∧ Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop := Iff.rfl

/-- Characterization of `IsTikhonovReg` via `¬ IntegrableOn ε (Set.Ici t₀) volume`. -/
theorem isTikhonovReg_iff_not_integrableOn {t₀ : ℝ} {ε : ℝ → ℝ} :
    IsTikhonovReg t₀ ε ↔
      ContDiffOn ℝ 1 ε (Set.Ici t₀) ∧ (∀ t ≥ t₀, 0 < ε t) ∧
        Tendsto ε atTop (𝓝 0) ∧ ¬ IntegrableOn ε (Set.Ici t₀) MeasureTheory.volume := by
  rw [isTikhonovReg_iff]
  refine and_congr_right fun hcd ↦ and_congr_right fun hpos ↦ and_congr_right fun _ ↦ ?_
  exact MonotoneEquation.tendsto_integral_atTop_iff_not_integrableOn_Ici
    (fun t ht ↦ (hpos t ht).le)
    (fun T hT ↦ (hcd.continuousOn.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)
      ).intervalIntegrable)

/-- A Tikhonov regularization function is not integrable on $[t_0, +\infty)$. -/
theorem IsTikhonovReg.not_integrableOn_Ici {t₀ : ℝ} {ε : ℝ → ℝ} (hε : IsTikhonovReg t₀ ε) :
    ¬ IntegrableOn ε (Set.Ici t₀) MeasureTheory.volume :=
  (isTikhonovReg_iff_not_integrableOn.mp hε).2.2.2

/-- Strong global solution predicate on $[s_0, +\infty)$ for
$\dot{z}(s) + \beta(s) M(z(s)) + \delta(s) z(s) = 0$ with $z(s_0) = z_0$. -/
def IsRescaledTikhonovSol (M : H → H) (β δ : ℝ → ℝ) (s₀ : ℝ) (z₀ : H) (z : ℝ → H) : Prop :=
  z s₀ = z₀ ∧ (∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S) ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (z s)) s₀ S) ∧
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
      deriv z s + β s • M (z s) + δ s • z s = 0

@[simp, grind =]
theorem isRescaledTikhonovSol_iff {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H} {z : ℝ → H} :
    IsRescaledTikhonovSol M β δ s₀ z₀ z ↔
      z s₀ = z₀ ∧ (∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S) ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (z s)) s₀ S) ∧
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
          deriv z s + β s • M (z s) + δ s • z s = 0 := Iff.rfl

/-- Standing regularity and asymptotic hypotheses on the time-rescaling function $\beta$ and
regularization function $\delta$ on $[s_0, +\infty)$. -/
def IsRescaledTikhonovReg (s₀ : ℝ) (β δ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 β (Set.Ici s₀) ∧ ContDiffOn ℝ 1 δ (Set.Ici s₀) ∧
    (∀ s ≥ s₀, 0 < β s) ∧ (∀ s ≥ s₀, 0 < δ s) ∧
    Tendsto (fun s ↦ δ s / β s) atTop (𝓝 0) ∧
    Tendsto (fun s ↦ ∫ u in s₀..s, δ u) atTop atTop ∧
    Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop

@[simp, grind =]
theorem isRescaledTikhonovReg_iff {s₀ : ℝ} {β δ : ℝ → ℝ} :
    IsRescaledTikhonovReg s₀ β δ ↔
      ContDiffOn ℝ 1 β (Set.Ici s₀) ∧ ContDiffOn ℝ 1 δ (Set.Ici s₀) ∧
        (∀ s ≥ s₀, 0 < β s) ∧ (∀ s ≥ s₀, 0 < δ s) ∧
        Tendsto (fun s ↦ δ s / β s) atTop (𝓝 0) ∧
        Tendsto (fun s ↦ ∫ u in s₀..s, δ u) atTop atTop ∧
        Tendsto (fun s ↦ ∫ u in s₀..s, β u) atTop atTop := Iff.rfl

/-- Strong global solution predicate on $[s_0, +\infty)$ for
$\dot{y}(s) + \beta(s) M(y(s)) + \delta(s)(y(s) - v) = 0$ with $y(s_0) = y_0$. -/
def IsAnchoredTikhonovSol (M : H → H) (β δ : ℝ → ℝ) (v : H) (s₀ : ℝ) (y₀ : H) (y : ℝ → H) :
    Prop :=
  y s₀ = y₀ ∧ (∀ S ≥ s₀, AbsolutelyContinuousOnInterval y s₀ S) ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (y s)) s₀ S) ∧
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
      deriv y s + β s • M (y s) + δ s • (y s - v) = 0

@[simp, grind =]
theorem isAnchoredTikhonovSol_iff {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H}
    {y : ℝ → H} :
    IsAnchoredTikhonovSol M β δ v s₀ y₀ y ↔
      y s₀ = y₀ ∧ (∀ S ≥ s₀, AbsolutelyContinuousOnInterval y s₀ S) ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (y s)) s₀ S) ∧
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
          deriv y s + β s • M (y s) + δ s • (y s - v) = 0 := Iff.rfl

/-- Strong global solution predicate on $[s_0, +\infty)$ for the second-order damped system
$\ddot{z}(s) + \frac{\alpha}{s} \dot{z}(s) + \beta(s) \frac{d}{ds} M(z(s)) +
(\dot{\beta}(s) + \frac{\beta(s)}{s}) M(z(s)) = 0$. -/
def IsSecondOrderDampedSol (M : H → H) (α : ℝ) (β : ℝ → ℝ) (s₀ : ℝ) (z₀ z'₀ : H) (z : ℝ → H) :
    Prop :=
  z s₀ = z₀ ∧ derivWithin z (Set.Ici s₀) s₀ = z'₀ ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S) ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (derivWithin z (Set.Ici s₀)) s₀ S) ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (z s)) s₀ S) ∧
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
      deriv (derivWithin z (Set.Ici s₀)) s + (α / s) • derivWithin z (Set.Ici s₀) s +
        β s • deriv (fun u ↦ M (z u)) s +
        (derivWithin β (Set.Ici s₀) s + β s / s) • M (z s) = 0

@[simp, grind =]
theorem isSecondOrderDampedSol_iff {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} {z₀ z'₀ : H}
    {z : ℝ → H} :
    IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z ↔
      z s₀ = z₀ ∧ derivWithin z (Set.Ici s₀) s₀ = z'₀ ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S) ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (derivWithin z (Set.Ici s₀)) s₀ S) ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (z s)) s₀ S) ∧
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
          deriv (derivWithin z (Set.Ici s₀)) s + (α / s) • derivWithin z (Set.Ici s₀) s +
            β s • deriv (fun u ↦ M (z u)) s +
            (derivWithin β (Set.Ici s₀) s + β s / s) • M (z s) = 0 := Iff.rfl

/-- Strong global solution predicate on $[s_0, +\infty)$ for the Fast OGDA system
$\ddot{z}(s) + \frac{\alpha}{s} \dot{z}(s) + \beta(s) \frac{d}{ds} M(z(s)) +
\frac{1}{2}(\dot{\beta}(s) + \frac{\alpha \beta(s)}{s}) M(z(s)) = 0$. -/
def IsFastOGDASol (M : H → H) (α : ℝ) (β : ℝ → ℝ) (s₀ : ℝ) (z₀ z'₀ : H) (z : ℝ → H) : Prop :=
  z s₀ = z₀ ∧ derivWithin z (Set.Ici s₀) s₀ = z'₀ ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S) ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (derivWithin z (Set.Ici s₀)) s₀ S) ∧
    (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (z s)) s₀ S) ∧
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
      deriv (derivWithin z (Set.Ici s₀)) s + (α / s) • derivWithin z (Set.Ici s₀) s +
        β s • deriv (fun u ↦ M (z u)) s +
        ((1 / 2 : ℝ) * (derivWithin β (Set.Ici s₀) s + α * β s / s)) • M (z s) = 0

@[simp, grind =]
theorem isFastOGDASol_iff {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} {z₀ z'₀ : H} {z : ℝ → H} :
    IsFastOGDASol M α β s₀ z₀ z'₀ z ↔
      z s₀ = z₀ ∧ derivWithin z (Set.Ici s₀) s₀ = z'₀ ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval z s₀ S) ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (derivWithin z (Set.Ici s₀)) s₀ S) ∧
        (∀ S ≥ s₀, AbsolutelyContinuousOnInterval (fun s ↦ M (z s)) s₀ S) ∧
        ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ici s₀),
          deriv (derivWithin z (Set.Ici s₀)) s + (α / s) • derivWithin z (Set.Ici s₀) s +
            β s • deriv (fun u ↦ M (z u)) s +
            ((1 / 2 : ℝ) * (derivWithin β (Set.Ici s₀) s + α * β s / s)) • M (z s) = 0 := Iff.rfl

/-- Borderline coincidence of Fast OGDA and the second-order damped system when
$s \dot{\beta}(s) = (\alpha - 2) \beta(s)$ on $[s_0, +\infty)$ with $s_0 > 0$. -/
theorem isFastOGDASol_iff_isSecondOrderDampedSol_of_mul_derivWithin_eq
    {M : H → H} {α : ℝ} {β : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) {z₀ z'₀ : H} {z : ℝ → H}
    (hβ : ∀ s ≥ s₀, s * derivWithin β (Set.Ici s₀) s = (α - 2) * β s) :
    IsFastOGDASol M α β s₀ z₀ z'₀ z ↔ IsSecondOrderDampedSol M α β s₀ z₀ z'₀ z := by
  simp only [isFastOGDASol_iff, isSecondOrderDampedSol_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ Filter.eventually_congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
  have hs_pos : 0 < s := hs₀.trans_le hs
  have hcoef : (1 / 2 : ℝ) * (derivWithin β (Set.Ici s₀) s + α * β s / s) =
      derivWithin β (Set.Ici s₀) s + β s / s := by
    have h1 := hβ s hs; field_simp [hs_pos.ne']; linarith
  rw [hcoef]

/-- Equivalence between `IsMonotoneFlowSol` and `IsTikhonovFlowSol` with zero regularization. -/
theorem isMonotoneFlowSol_iff_isTikhonovFlowSol_zero {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H} :
    IsMonotoneFlowSol M t₀ x₀ x ↔ IsTikhonovFlowSol M (fun _ ↦ 0) t₀ x₀ x := by
  simp [isMonotoneFlowSol_iff, isTikhonovFlowSol_iff]

/-- Equivalence between `IsTikhonovFlowSol` and `IsRescaledTikhonovSol` with $\beta \equiv 1$. -/
theorem isTikhonovFlowSol_iff_isRescaledTikhonovSol {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} :
    IsTikhonovFlowSol M ε t₀ x₀ x ↔ IsRescaledTikhonovSol M (fun _ ↦ 1) ε t₀ x₀ x := by
  simp [isTikhonovFlowSol_iff, isRescaledTikhonovSol_iff]

/-- Equivalence between `IsRescaledTikhonovSol` and `IsAnchoredTikhonovSol` with zero anchor. -/
theorem isRescaledTikhonovSol_iff_isAnchoredTikhonovSol {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ}
    {z₀ : H} {z : ℝ → H} :
    IsRescaledTikhonovSol M β δ s₀ z₀ z ↔ IsAnchoredTikhonovSol M β δ 0 s₀ z₀ z := by
  simp [isRescaledTikhonovSol_iff, isAnchoredTikhonovSol_iff]

/-- Equivalence between `IsTikhonovFlowSol` and `IsAnchoredTikhonovSol` with $\beta \equiv 1$ and
anchor $v = 0$. -/
theorem isTikhonovFlowSol_iff_isAnchoredTikhonovSol {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} :
    IsTikhonovFlowSol M ε t₀ x₀ x ↔ IsAnchoredTikhonovSol M (fun _ ↦ 1) ε 0 t₀ x₀ x := by
  rw [isTikhonovFlowSol_iff_isRescaledTikhonovSol, isRescaledTikhonovSol_iff_isAnchoredTikhonovSol]

/-- Anchor-shift equivalence: $y$ solves the anchored Tikhonov system for $M$ with anchor $v$ iff
$z(s) = y(s) - v$ solves the unanchored rescaled system for $\mathrm{shiftedOp}\,M\,v$. -/
theorem isAnchoredTikhonovSol_iff_isRescaledTikhonovSol_shiftedOp
    {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y : ℝ → H} :
    IsAnchoredTikhonovSol M β δ v s₀ y₀ y ↔
      IsRescaledTikhonovSol (shiftedOp M v) β δ s₀ (y₀ - v) (fun s ↦ y s - v) := by
  simp only [isAnchoredTikhonovSol_iff, isRescaledTikhonovSol_iff, shiftedOp_apply, sub_add_cancel,
    sub_left_inj]
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr_right fun _ ↦ ?_)
  · refine ⟨fun hy S hS ↦ (hy S hS).sub
        ((LipschitzWith.const v).lipschitzOnWith (s := uIcc s₀ S)).absolutelyContinuousOnInterval,
      fun hz S hS ↦ ?_⟩
    have h := (hz S hS).add
      ((LipschitzWith.const v).lipschitzOnWith (s := uIcc s₀ S)).absolutelyContinuousOnInterval
    have heq : ((fun s ↦ y s - v) + fun _ : ℝ ↦ v) = y := funext fun s ↦ sub_add_cancel (y s) v
    rwa [heq] at h
  · exact Filter.eventually_congr (Eventually.of_forall fun s ↦ by rw [deriv_sub_const])

private lemma continuousOn_Ici_of_forall_ac {E : Type*} [SeminormedAddCommGroup E] {u : ℝ → E}
    {t₀ : ℝ} (hu : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval u t₀ T) :
    ContinuousOn u (Set.Ici t₀) := by
  intro t ht
  have hT : t₀ ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hc : ContinuousOn u (Set.Icc t₀ (t + 1)) := by
    simpa only [uIcc_of_le hT] using (hu (t + 1) hT).continuousOn
  have hmem : Set.Icc t₀ (t + 1) ∈ 𝓝[Set.Ici t₀] t :=
    mem_of_superset (inter_mem_nhdsWithin (Set.Ici t₀) (Iio_mem_nhds (by linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact (hc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hmem

theorem IsAnchoredTikhonovSol.continuousOn {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H}
    {y : ℝ → H} (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y) : ContinuousOn y (Set.Ici s₀) :=
  continuousOn_Ici_of_forall_ac hy.2.1

theorem IsAnchoredTikhonovSol.continuousOn_comp {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ}
    {y₀ : H} {y : ℝ → H} (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y) :
    ContinuousOn (fun s ↦ M (y s)) (Set.Ici s₀) :=
  continuousOn_Ici_of_forall_ac hy.2.2.1

theorem IsRescaledTikhonovSol.continuousOn {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H}
    {z : ℝ → H} (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z) : ContinuousOn z (Set.Ici s₀) :=
  continuousOn_Ici_of_forall_ac hz.2.1

theorem IsRescaledTikhonovSol.continuousOn_comp {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ} {z₀ : H}
    {z : ℝ → H} (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z) :
    ContinuousOn (fun s ↦ M (z s)) (Set.Ici s₀) :=
  continuousOn_Ici_of_forall_ac hz.2.2.1

theorem IsTikhonovFlowSol.continuousOn {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsTikhonovFlowSol M ε t₀ x₀ x) : ContinuousOn x (Set.Ici t₀) :=
  continuousOn_Ici_of_forall_ac hx.2.1

theorem IsTikhonovFlowSol.continuousOn_comp {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsTikhonovFlowSol M ε t₀ x₀ x) :
    ContinuousOn (fun t ↦ M (x t)) (Set.Ici t₀) :=
  continuousOn_Ici_of_forall_ac hx.2.2.1

theorem IsMonotoneFlowSol.continuousOn {M : H → H} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsMonotoneFlowSol M t₀ x₀ x) : ContinuousOn x (Set.Ici t₀) :=
  continuousOn_Ici_of_forall_ac hx.2.1

theorem IsMonotoneFlowSol.continuousOn_comp {M : H → H} {t₀ : ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsMonotoneFlowSol M t₀ x₀ x) :
    ContinuousOn (fun t ↦ M (x t)) (Set.Ici t₀) :=
  continuousOn_Ici_of_forall_ac hx.2.2.1

end FlowPredicates

section FlowUpgradesAndCauchyLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Everywhere right-derivative upgrade on $[s_0, +\infty)$ for `IsAnchoredTikhonovSol`. -/
theorem IsAnchoredTikhonovSol.hasDerivWithinAt_Ici {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ}
    {y₀ : H} {y : ℝ → H} (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ ≤ s) :
    HasDerivWithinAt y (-(β s • M (y s) + δ s • (y s - v))) (Set.Ici s₀) s := by
  have hF : ContinuousOn (fun u ↦ -(β u • M (y u) + δ u • (y u - v))) (Set.Ici s₀) :=
    ((hβ.smul hy.continuousOn_comp).add (hδ.smul (hy.continuousOn.sub continuousOn_const))).neg
  have hae : ∀ᵐ u ∂MeasureTheory.volume.restrict (Set.Ici s₀),
      deriv y u = -(β u • M (y u) + δ u • (y u - v)) := by
    filter_upwards [hy.2.2.2] with u hu
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hu)
  exact MonotoneEquation.hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn hy.2.1 hF hae hs

theorem IsAnchoredTikhonovSol.derivWithin_Ici {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ}
    {y₀ : H} {y : ℝ → H} (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ ≤ s) :
    derivWithin y (Set.Ici s₀) s = -(β s • M (y s) + δ s • (y s - v)) :=
  (hy.hasDerivWithinAt_Ici hβ hδ hs).derivWithin (uniqueDiffOn_Ici s₀ s hs)

theorem IsAnchoredTikhonovSol.hasDerivAt {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ}
    {y₀ : H} {y : ℝ → H} (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ < s) :
    HasDerivAt y (-(β s • M (y s) + δ s • (y s - v))) s :=
  (hy.hasDerivWithinAt_Ici hβ hδ hs.le).hasDerivAt (Ici_mem_nhds hs)

theorem IsAnchoredTikhonovSol.deriv_eq {M : H → H} {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ}
    {y₀ : H} {y : ℝ → H} (hy : IsAnchoredTikhonovSol M β δ v s₀ y₀ y)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ < s) :
    deriv y s = -(β s • M (y s) + δ s • (y s - v)) :=
  (hy.hasDerivAt hβ hδ hs).deriv

theorem IsRescaledTikhonovSol.hasDerivWithinAt_Ici {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ}
    {z₀ : H} {z : ℝ → H} (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ ≤ s) :
    HasDerivWithinAt z (-(β s • M (z s) + δ s • z s)) (Set.Ici s₀) s := by
  simpa using (isRescaledTikhonovSol_iff_isAnchoredTikhonovSol.mp hz).hasDerivWithinAt_Ici hβ hδ hs

theorem IsRescaledTikhonovSol.derivWithin_Ici {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ}
    {z₀ : H} {z : ℝ → H} (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ ≤ s) :
    derivWithin z (Set.Ici s₀) s = -(β s • M (z s) + δ s • z s) :=
  (hz.hasDerivWithinAt_Ici hβ hδ hs).derivWithin (uniqueDiffOn_Ici s₀ s hs)

theorem IsRescaledTikhonovSol.hasDerivAt {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ}
    {z₀ : H} {z : ℝ → H} (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ < s) :
    HasDerivAt z (-(β s • M (z s) + δ s • z s)) s :=
  (hz.hasDerivWithinAt_Ici hβ hδ hs.le).hasDerivAt (Ici_mem_nhds hs)

theorem IsRescaledTikhonovSol.deriv_eq {M : H → H} {β δ : ℝ → ℝ} {s₀ : ℝ}
    {z₀ : H} {z : ℝ → H} (hz : IsRescaledTikhonovSol M β δ s₀ z₀ z)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) {s : ℝ} (hs : s₀ < s) :
    deriv z s = -(β s • M (z s) + δ s • z s) :=
  (hz.hasDerivAt hβ hδ hs).deriv

theorem IsTikhonovFlowSol.hasDerivWithinAt_Ici {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ}
    {x₀ : H} {x : ℝ → H} (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (-(M (x t) + ε t • x t)) (Set.Ici t₀) t := by
  simpa using (isTikhonovFlowSol_iff_isRescaledTikhonovSol.mp hx).hasDerivWithinAt_Ici
    continuousOn_const hε ht

theorem IsTikhonovFlowSol.derivWithin_Ici {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ}
    {x₀ : H} {x : ℝ → H} (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin x (Set.Ici t₀) t = -(M (x t) + ε t • x t) :=
  (hx.hasDerivWithinAt_Ici hε ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

theorem IsTikhonovFlowSol.hasDerivAt {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ}
    {x₀ : H} {x : ℝ → H} (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (-(M (x t) + ε t • x t)) t :=
  (hx.hasDerivWithinAt_Ici hε ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsTikhonovFlowSol.deriv_eq {M : H → H} {ε : ℝ → ℝ} {t₀ : ℝ}
    {x₀ : H} {x : ℝ → H} (hx : IsTikhonovFlowSol M ε t₀ x₀ x)
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    deriv x t = -(M (x t) + ε t • x t) :=
  (hx.hasDerivAt hε ht).deriv

theorem IsMonotoneFlowSol.hasDerivWithinAt_Ici {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsMonotoneFlowSol M t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (-M (x t)) (Set.Ici t₀) t := by
  simpa using (isMonotoneFlowSol_iff_isTikhonovFlowSol_zero.mp hx).hasDerivWithinAt_Ici
    continuousOn_const ht

theorem IsMonotoneFlowSol.derivWithin_Ici {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsMonotoneFlowSol M t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin x (Set.Ici t₀) t = -M (x t) :=
  (hx.hasDerivWithinAt_Ici ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

theorem IsMonotoneFlowSol.hasDerivAt {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsMonotoneFlowSol M t₀ x₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (-M (x t)) t :=
  (hx.hasDerivWithinAt_Ici ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem IsMonotoneFlowSol.deriv_eq {M : H → H} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsMonotoneFlowSol M t₀ x₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv x t = -M (x t) :=
  (hx.hasDerivAt ht).deriv

/-- **Global Cauchy–Lipschitz existence and uniqueness on $[s_0, +\infty)$ for the anchored
rescaled Tikhonov system**: if $M : H \to H$ is $K$-Lipschitz and $\beta, \delta$ are continuous on
$[s_0, +\infty)$, then for every anchor $v \in H$ and initial value $y_0 \in H$ there exists a
strong global solution $y$ of `IsAnchoredTikhonovSol M β δ v s₀ y₀`, unique on $[s_0, +\infty)$. -/
theorem existsUnique_isAnchoredTikhonovSol_of_lipschitzWith {K : ℝ≥0} {M : H → H}
    {β δ : ℝ → ℝ} {s₀ : ℝ} (hM : LipschitzWith K M)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) (v y₀ : H) :
    ∃ y : ℝ → H, IsAnchoredTikhonovSol M β δ v s₀ y₀ y ∧
      ∀ y' : ℝ → H, IsAnchoredTikhonovSol M β δ v s₀ y₀ y' → Set.EqOn y' y (Set.Ici s₀) := by
  let shift : ℝ → ℝ := fun u ↦ u + s₀
  have hshift_maps : MapsTo shift (Set.Ici 0) (Set.Ici s₀) := fun _ hu ↦ le_add_of_nonneg_left hu
  have hβ_sh : ContinuousOn (fun u ↦ β (u + s₀)) (Set.Ici 0) :=
    hβ.comp (continuous_id.add continuous_const).continuousOn hshift_maps
  have hδ_sh : ContinuousOn (fun u ↦ δ (u + s₀)) (Set.Ici 0) :=
    hδ.comp (continuous_id.add continuous_const).continuousOn hshift_maps
  let f : ℝ → H → H := fun u w ↦ -(β (u + s₀) • M w + δ (u + s₀) • (w - v))
  let L : ℝ → ℝ := fun u ↦ |β (u + s₀)| * (K : ℝ) + |δ (u + s₀)|
  have hL : ContinuousOn L (Set.Ici 0) :=
    ((continuous_abs.comp_continuousOn hβ_sh).mul continuousOn_const).add
      (continuous_abs.comp_continuousOn hδ_sh)
  have hf_cont : ∀ w : H, ContinuousOn (fun u ↦ f u w) (Set.Ici 0) := fun _ ↦
    ((hβ_sh.smul continuousOn_const).add (hδ_sh.smul continuousOn_const)).neg
  have hf_lip : ∀ u ∈ Set.Ici 0, ∀ w₁ w₂ : H, ‖f u w₁ - f u w₂‖ ≤ L u * ‖w₁ - w₂‖ := by
    intro u _ w₁ w₂
    have hsub : f u w₁ - f u w₂ = -(β (u + s₀) • (M w₁ - M w₂) + δ (u + s₀) • (w₁ - w₂)) := by
      dsimp only [f]; rw [smul_sub, smul_sub, smul_sub, smul_sub]; abel
    rw [hsub, norm_neg]
    calc ‖β (u + s₀) • (M w₁ - M w₂) + δ (u + s₀) • (w₁ - w₂)‖
        ≤ ‖β (u + s₀) • (M w₁ - M w₂)‖ + ‖δ (u + s₀) • (w₁ - w₂)‖ := norm_add_le _ _
      _ = |β (u + s₀)| * ‖M w₁ - M w₂‖ + |δ (u + s₀)| * ‖w₁ - w₂‖ := by
        simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |β (u + s₀)| * ((K : ℝ) * ‖w₁ - w₂‖) + |δ (u + s₀)| * ‖w₁ - w₂‖ := by
        gcongr; simpa [dist_eq_norm] using hM.dist_le_mul w₁ w₂
      _ = L u * ‖w₁ - w₂‖ := by dsimp only [L]; ring
  have toGlobal : ∀ {z : ℝ → H}, IsAnchoredTikhonovSol M β δ v s₀ y₀ z →
      ODE.IsGlobalODESolutionIci f y₀ (fun u ↦ z (u + s₀)) := by
    intro z hz
    rw [ODE.isGlobalODESolutionIci_iff]
    refine ⟨hz.continuousOn.comp (continuous_id.add continuous_const).continuousOn hshift_maps,
      by simpa using hz.1, fun u hu ↦ ?_⟩
    have hd := hz.hasDerivWithinAt_Ici hβ hδ (hshift_maps hu)
    have hg : HasDerivWithinAt shift 1 (Set.Ici 0) u :=
      (HasDerivAt.add_const s₀ (hasDerivAt_id u)).hasDerivWithinAt
    have hcomp := hd.scomp u hg hshift_maps
    rwa [one_smul] at hcomp
  obtain ⟨w, hw, hw_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci hL hf_cont hf_lip y₀
  let y : ℝ → H := fun s ↦ w (s - s₀)
  have hfw_cont : ContinuousOn (fun u ↦ f u (w u)) (Set.Ici 0) :=
    ((hβ_sh.smul (hM.continuous.comp_continuousOn hw.continuousOn)).add
      (hδ_sh.smul (hw.continuousOn.sub continuousOn_const))).neg
  have hy_ac : ∀ S ≥ s₀, AbsolutelyContinuousOnInterval y s₀ S := by
    intro S hS
    let F : ℝ → H := fun τ ↦ -(β τ • M (y τ) + δ τ • (y τ - v))
    have hy_cont : ContinuousOn y (Set.Ici s₀) :=
      hw.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun _ hs ↦ sub_nonneg.mpr hs
    have hF_cont : ContinuousOn F (Set.Ici s₀) :=
      ((hβ.smul (hM.continuous.comp_continuousOn hy_cont)).add
        (hδ.smul (hy_cont.sub continuousOn_const))).neg
    have hF_int : IntervalIntegrable F MeasureTheory.volume s₀ S :=
      (hF_cont.mono (by rw [uIcc_of_le hS]; exact Icc_subset_Ici_self)).intervalIntegrable
    refine (MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq hS).mpr
      ⟨F, hF_int, fun s hs ↦ ?_⟩
    have hpic := hw.eq_add_intervalIntegral hfw_cont (sub_nonneg.mpr hs.1)
    have hchg : ∫ τ in s₀..s, F τ = ∫ u in (0 : ℝ)..(s - s₀), f u (w u) := by
      have hcomp := intervalIntegral.integral_comp_sub_right (fun u ↦ f u (w u)) s₀ (a := s₀)
        (b := s)
      rw [sub_self] at hcomp
      refine (intervalIntegral.integral_congr fun τ _ ↦ ?_).trans hcomp
      dsimp only [F, f, y]; rw [sub_add_cancel]
    change w (s - s₀) = w (s₀ - s₀) + ∫ τ in s₀..s, F τ
    rw [sub_self, hw.apply_zero, hchg, hpic]
  have hy_sol : IsAnchoredTikhonovSol M β δ v s₀ y₀ y := by
    refine ⟨by dsimp only [y]; rw [sub_self, hw.apply_zero], hy_ac,
      fun S hS ↦ hM.comp_absolutelyContinuousOnInterval (hy_ac S hS), ?_⟩
    rw [← MeasureTheory.restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun s (hs : s₀ < s) ↦ ?_
    have hd_y : HasDerivAt y (f (s - s₀) (w (s - s₀))) s := by
      have hc := (hw.hasDerivAt (sub_pos.mpr hs)).scomp s
        (HasDerivAt.sub_const s₀ (hasDerivAt_id s))
      rwa [one_smul] at hc
    rw [hd_y.deriv]; dsimp only [f, y]; rw [sub_add_cancel]; abel
  refine ⟨y, hy_sol, fun y' hy' s (hs : s₀ ≤ s) ↦ ?_⟩
  simpa only [y, sub_add_cancel] using hw_uniq (fun u ↦ y' (u + s₀)) (toGlobal hy')
    (sub_nonneg.mpr hs)

/-- Forward uniqueness on $[s_0, +\infty)$ for `IsAnchoredTikhonovSol` when $M$ is Lipschitz. -/
theorem eqOn_of_isAnchoredTikhonovSol_of_lipschitzWith {K : ℝ≥0} {M : H → H}
    {β δ : ℝ → ℝ} {v : H} {s₀ : ℝ} {y₀ : H} {y₁ y₂ : ℝ → H} (hM : LipschitzWith K M)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀))
    (hy₁ : IsAnchoredTikhonovSol M β δ v s₀ y₀ y₁)
    (hy₂ : IsAnchoredTikhonovSol M β δ v s₀ y₀ y₂) : Set.EqOn y₁ y₂ (Set.Ici s₀) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isAnchoredTikhonovSol_of_lipschitzWith hM hβ hδ v y₀
  exact (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm

/-- Global Cauchy–Lipschitz existence and uniqueness on $[s_0, +\infty)$ for
`IsRescaledTikhonovSol` under Lipschitz continuity of $M$. -/
theorem existsUnique_isRescaledTikhonovSol_of_lipschitzWith {K : ℝ≥0} {M : H → H}
    {β δ : ℝ → ℝ} {s₀ : ℝ} (hM : LipschitzWith K M)
    (hβ : ContinuousOn β (Set.Ici s₀)) (hδ : ContinuousOn δ (Set.Ici s₀)) (z₀ : H) :
    ∃ z : ℝ → H, IsRescaledTikhonovSol M β δ s₀ z₀ z ∧
      ∀ z' : ℝ → H, IsRescaledTikhonovSol M β δ s₀ z₀ z' → Set.EqOn z' z (Set.Ici s₀) := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_isAnchoredTikhonovSol_of_lipschitzWith hM hβ hδ 0 z₀
  exact ⟨z, isRescaledTikhonovSol_iff_isAnchoredTikhonovSol.mpr hz, fun z' hz' ↦
    huniq z' (isRescaledTikhonovSol_iff_isAnchoredTikhonovSol.mp hz')⟩

/-- Global Cauchy–Lipschitz existence and uniqueness on $[t_0, +\infty)$ for `IsTikhonovFlowSol`
under Lipschitz continuity of $M$. -/
theorem existsUnique_isTikhonovFlowSol_of_lipschitzWith {K : ℝ≥0} {M : H → H}
    {ε : ℝ → ℝ} {t₀ : ℝ} (hM : LipschitzWith K M)
    (hε : ContinuousOn ε (Set.Ici t₀)) (x₀ : H) :
    ∃ x : ℝ → H, IsTikhonovFlowSol M ε t₀ x₀ x ∧
      ∀ x' : ℝ → H, IsTikhonovFlowSol M ε t₀ x₀ x' → Set.EqOn x' x (Set.Ici t₀) := by
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_isAnchoredTikhonovSol_of_lipschitzWith hM continuousOn_const hε 0 x₀
  exact ⟨x, isTikhonovFlowSol_iff_isAnchoredTikhonovSol.mpr hx, fun x' hx' ↦
    huniq x' (isTikhonovFlowSol_iff_isAnchoredTikhonovSol.mp hx')⟩

/-- Global Cauchy–Lipschitz existence and uniqueness on $[t_0, +\infty)$ for `IsMonotoneFlowSol`
under Lipschitz continuity of $M$. -/
theorem existsUnique_isMonotoneFlowSol_of_lipschitzWith {K : ℝ≥0} {M : H → H}
    {t₀ : ℝ} (hM : LipschitzWith K M) (x₀ : H) :
    ∃ x : ℝ → H, IsMonotoneFlowSol M t₀ x₀ x ∧
      ∀ x' : ℝ → H, IsMonotoneFlowSol M t₀ x₀ x' → Set.EqOn x' x (Set.Ici t₀) := by
  obtain ⟨x, hx, huniq⟩ :=
    existsUnique_isTikhonovFlowSol_of_lipschitzWith hM (ε := fun _ ↦ 0) continuousOn_const x₀
  exact ⟨x, isMonotoneFlowSol_iff_isTikhonovFlowSol_zero.mpr hx, fun x' hx' ↦
    huniq x' (isMonotoneFlowSol_iff_isTikhonovFlowSol_zero.mp hx')⟩

private lemma hasDerivWithinAt_integral_Ici {ε : ℝ → ℝ} {t₀ t : ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun u ↦ ∫ s in t₀..u, ε s) (ε t) (Set.Ici t₀) t := by
  rcases ht.eq_or_lt with rfl | ht_lt
  · have hmeas : StronglyMeasurableAtFilter ε (𝓝[>] t₀) :=
      (hε.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀
    exact intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl hmeas
      ((hε t₀ le_rfl).mono Ioi_subset_Ici_self)
  · have hint : IntervalIntegrable ε MeasureTheory.volume t₀ t :=
      (hε.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter ε (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hε.mono Ioi_subset_Ici_self) t ht_lt
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hε t ht).continuousAt (Ici_mem_nhds ht_lt))).hasDerivWithinAt

/-- Explicit closed-form solution $x(t) = \exp(-\int_{t_0}^t \varepsilon(u)\,du) x_0$ for the
zero-operator Tikhonov flow $\dot{x}(t) + \varepsilon(t) x(t) = 0$. -/
theorem isTikhonovFlowSol_zero {ε : ℝ → ℝ} {t₀ : ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) (x₀ : H) :
    IsTikhonovFlowSol (fun _ : H ↦ 0) ε t₀ x₀ (fun t ↦ Real.exp (-∫ u in t₀..t, ε u) • x₀) := by
  let c : ℝ → ℝ := fun t ↦ Real.exp (-∫ u in t₀..t, ε u)
  let x : ℝ → H := fun t ↦ c t • x₀
  have hc_deriv : ∀ t ≥ t₀, HasDerivWithinAt c (c t * -ε t) (Set.Ici t₀) t :=
    fun t ht ↦ (hasDerivWithinAt_integral_Ici hε ht).neg.exp
  have hx_deriv : ∀ t > t₀, HasDerivAt x (-(ε t • x t)) t := fun t ht ↦ by
    have hsm := ((hc_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).smul_const x₀
    rwa [mul_comm, neg_mul, neg_smul, mul_smul] at hsm
  have hx_cont : ContinuousOn x (Set.Ici t₀) :=
    fun t ht ↦ (hc_deriv t ht).continuousWithinAt.smul continuousWithinAt_const
  have hx_ac : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T := by
    intro T hT
    let F : ℝ → H := fun t ↦ -(ε t • x t)
    have hF_uIcc : ContinuousOn F (uIcc t₀ T) := by
      rw [uIcc_of_le hT]
      exact ((hε.mono Icc_subset_Ici_self).smul (hx_cont.mono Icc_subset_Ici_self)).neg
    refine (MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq hT).mpr
      ⟨F, hF_uIcc.intervalIntegrable, fun t ht ↦ ?_⟩
    have hF_t : ContinuousOn F (uIcc t₀ t) := by
      rw [uIcc_of_le ht.1]
      exact ((hε.mono Icc_subset_Ici_self).smul (hx_cont.mono Icc_subset_Ici_self)).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by rw [uIcc_of_le ht.1]; exact hx_cont.mono Icc_subset_Ici_self)
      (fun u hu ↦ by rw [min_eq_left ht.1] at hu; exact (hx_deriv u hu.1).hasDerivWithinAt)
      hF_t.intervalIntegrable
    rw [hftc, add_sub_cancel]
  refine ⟨by dsimp only [x, c]; simp, hx_ac, fun S _ ↦ ((LipschitzWith.const (0 : H)
      ).lipschitzOnWith (s := uIcc t₀ S)).absolutelyContinuousOnInterval, ?_⟩
  rw [← MeasureTheory.restrict_Ioi_eq_restrict_Ici, ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun t (ht : t₀ < t) ↦ ?_
  rw [(hx_deriv t ht).deriv]; dsimp only [x, c]; abel

/-- Uniqueness of the explicit exponential trajectory on $[t_0, +\infty)$ for the zero-operator
Tikhonov flow $\dot{x}(t) + \varepsilon(t) x(t) = 0$. -/
theorem eq_exp_neg_integral_of_isTikhonovFlowSol_zero {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hε : ContinuousOn ε (Set.Ici t₀))
    (hx : IsTikhonovFlowSol (fun _ : H ↦ 0) ε t₀ x₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    x t = Real.exp (-∫ u in t₀..t, ε u) • x₀ :=
  eqOn_of_isAnchoredTikhonovSol_of_lipschitzWith (LipschitzWith.const 0) continuousOn_const hε
    (isTikhonovFlowSol_iff_isAnchoredTikhonovSol.mp hx)
    (isTikhonovFlowSol_iff_isAnchoredTikhonovSol.mp (isTikhonovFlowSol_zero hε x₀)) ht

/-- For $x_0 \ne 0$, a solution $x$ of the zero-operator Tikhonov flow converges strongly to $0$
as $t \to +\infty$ iff $\int_{t_0}^t \varepsilon(u)\,du \to +\infty$. -/
theorem tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero
    {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H} (hε : ContinuousOn ε (Set.Ici t₀))
    (hx : IsTikhonovFlowSol (fun _ : H ↦ 0) ε t₀ x₀ x) (hx₀ : x₀ ≠ 0) :
    Tendsto x atTop (𝓝 0) ↔ Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop := by
  have hev : x =ᶠ[atTop] fun t ↦ Real.exp (-∫ u in t₀..t, ε u) • x₀ := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact eq_exp_neg_integral_of_isTikhonovFlowSol_zero hε hx ht
  rw [tendsto_congr' hev]
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  refine ⟨fun hlim ↦ Filter.tendsto_atTop.mpr fun B ↦ ?_, fun hdiv ↦ ?_⟩
  · have hnorm : Tendsto (fun t ↦ Real.exp (-∫ u in t₀..t, ε u) * ‖x₀‖) atTop (𝓝 0) := by
      simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_zero] using hlim.norm
    have hexp : Tendsto (fun t ↦ Real.exp (-∫ u in t₀..t, ε u)) atTop (𝓝 0) := by
      simpa [hx₀_pos.ne'] using hnorm.mul_const ‖x₀‖⁻¹
    filter_upwards [hexp.eventually (gt_mem_nhds (Real.exp_pos (-B)))] with t ht
    linarith [Real.exp_lt_exp.mp ht]
  · simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).smul_const x₀

/-- For $x_0 \ne 0$ and continuous nonnegative $\varepsilon$ on $[t_0, +\infty)$, a solution $x$
of the zero-operator Tikhonov flow converges strongly to $0$ iff $\varepsilon$ is not integrable
on $[t_0, +\infty)$. -/
theorem tendsto_zero_iff_not_integrableOn_of_isTikhonovFlowSol_zero
    {ε : ℝ → ℝ} {t₀ : ℝ} {x₀ : H} {x : ℝ → H}
    (hε : ContinuousOn ε (Set.Ici t₀)) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t)
    (hx : IsTikhonovFlowSol (fun _ : H ↦ 0) ε t₀ x₀ x) (hx₀ : x₀ ≠ 0) :
    Tendsto x atTop (𝓝 0) ↔ ¬ IntegrableOn ε (Set.Ici t₀) MeasureTheory.volume :=
  (tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero hε hx hx₀).trans <|
    MonotoneEquation.tendsto_integral_atTop_iff_not_integrableOn_Ici hε_nn fun T hT ↦
      (hε.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable

/-- In a nontrivial Hilbert space, all zero-operator Tikhonov trajectories converge strongly to $0$
irrespective of the initial datum $x_0 \in H$ iff $\int_{t_0}^t \varepsilon(u)\,du \to +\infty$. -/
theorem forall_tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero
    [Nontrivial H] {ε : ℝ → ℝ} {t₀ : ℝ} (hε : ContinuousOn ε (Set.Ici t₀)) :
    (∀ (x₀ : H) (x : ℝ → H), IsTikhonovFlowSol (fun _ : H ↦ 0) ε t₀ x₀ x →
        Tendsto x atTop (𝓝 0)) ↔
      Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop := by
  refine ⟨fun hfor ↦ ?_, fun hdiv x₀ x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
    have hx := hfor x₀ _ (isTikhonovFlowSol_zero hε x₀)
    exact (tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero hε
      (isTikhonovFlowSol_zero hε x₀) hx₀).mp hx
  · by_cases hx₀ : x₀ = 0
    · subst hx₀
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      symm
      simpa using eq_exp_neg_integral_of_isTikhonovFlowSol_zero hε hx ht
    · exact (tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero hε hx hx₀).mpr hdiv

/-- In a nontrivial Hilbert space, for continuous nonnegative $\varepsilon$, all zero-operator
Tikhonov trajectories converge strongly to $0$ irrespective of $x_0 \in H$ iff $\varepsilon$ is
not integrable on $[t_0, +\infty)$. -/
theorem forall_tendsto_zero_iff_not_integrableOn_of_isTikhonovFlowSol_zero
    [Nontrivial H] {ε : ℝ → ℝ} {t₀ : ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) (hε_nn : ∀ t ≥ t₀, 0 ≤ ε t) :
    (∀ (x₀ : H) (x : ℝ → H), IsTikhonovFlowSol (fun _ : H ↦ 0) ε t₀ x₀ x →
        Tendsto x atTop (𝓝 0)) ↔
      ¬ IntegrableOn ε (Set.Ici t₀) MeasureTheory.volume :=
  (forall_tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero hε).trans <|
    MonotoneEquation.tendsto_integral_atTop_iff_not_integrableOn_Ici hε_nn fun T hT ↦
      (hε.mono (by rw [uIcc_of_le hT]; exact Icc_subset_Ici_self)).intervalIntegrable

/-- Counterexample showing that the pointwise equivalence for $M \equiv 0$ in Remark 2.1(ii) fails
at $x_0 = 0$: on $\mathbb{R}$ with $M \equiv 0$, $t_0 = 0$, $x_0 = 0$, and
$\varepsilon(t) = e^{-t}$, the unique trajectory $x(t) \equiv 0$ converges to $0$ even though
$\varepsilon \in L^1([0, +\infty))$ and $\int_0^t \varepsilon(u)\,du \to 1 < +\infty$. -/
theorem tikhonovFlowSol_zero_init_zero_counterexample :
    let ε : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let x : ℝ → ℝ := fun _ ↦ 0
    ContDiffOn ℝ 1 ε (Set.Ici (0 : ℝ)) ∧
      (∀ t ≥ (0 : ℝ), 0 < ε t) ∧
      Tendsto ε atTop (𝓝 0) ∧
      IsTikhonovFlowSol (fun _ : ℝ ↦ (0 : ℝ)) ε 0 0 x ∧
      Tendsto x atTop (𝓝 0) ∧
      IntegrableOn ε (Set.Ici (0 : ℝ)) MeasureTheory.volume ∧
      Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, ε u) atTop (𝓝 1) ∧
      ¬ Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, ε u) atTop atTop := by
  intro ε x
  have hε_cd : ContDiffOn ℝ 1 ε (Set.Ici (0 : ℝ)) :=
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn
  have hε_pos : ∀ t ≥ (0 : ℝ), 0 < ε t := fun t _ ↦ Real.exp_pos (-t)
  have hε_zero : Tendsto ε atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hx_sol : IsTikhonovFlowSol (fun _ : ℝ ↦ (0 : ℝ)) ε 0 0 x := by
    simpa [x] using isTikhonovFlowSol_zero (H := ℝ) hε_cd.continuousOn (0 : ℝ)
  have hint_eq : ∀ t : ℝ, ∫ u in (0 : ℝ)..t, ε u = 1 - Real.exp (-t) := fun t ↦ by
    have hd : ∀ u ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s ↦ -Real.exp (-s)) (ε u) u := fun u _ ↦ by
      have h : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (-(Real.exp (-u) * (-1))) u :=
        ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).neg
      simpa only [mul_neg, mul_one, neg_neg, ε] using h
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hftc
  have hint_lim : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, ε u) atTop (𝓝 1) := by
    refine Tendsto.congr (fun t ↦ (hint_eq t).symm) ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε_zero
  have hnot_top : ¬ Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, ε u) atTop atTop :=
    fun htop ↦ not_tendsto_nhds_of_tendsto_atTop htop 1 hint_lim
  have hε_int : IntegrableOn ε (Set.Ici (0 : ℝ)) MeasureTheory.volume := by
    by_contra hnot_int
    exact hnot_top ((MonotoneEquation.tendsto_integral_atTop_iff_not_integrableOn_Ici
      (fun t ht ↦ (hε_pos t ht).le) fun T _ ↦
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T).mpr hnot_int)
  exact ⟨hε_cd, hε_pos, hε_zero, hx_sol, tendsto_const_nhds, hε_int, hint_lim, hnot_top⟩

end FlowUpgradesAndCauchyLipschitz

/-! ### Section 3: Auxiliary Energies, Distance Bounds, and `EReal` Rate Indices -/

section TikhonovGamma

/-- Exponential integrating factor $\gamma_\varepsilon(t) = \exp(\int_{t_0}^t \varepsilon(u)\,du)$.
-/
noncomputable def tikhonovGamma (t₀ : ℝ) (ε : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (∫ u in t₀..t, ε u)

@[simp, grind =]
theorem tikhonovGamma_apply (t₀ : ℝ) (ε : ℝ → ℝ) (t : ℝ) :
    tikhonovGamma t₀ ε t = Real.exp (∫ u in t₀..t, ε u) := rfl

@[grind =]
theorem tikhonovGamma_self (t₀ : ℝ) (ε : ℝ → ℝ) : tikhonovGamma t₀ ε t₀ = 1 := by
  simp [tikhonovGamma_apply]

theorem tikhonovGamma_pos (t₀ : ℝ) (ε : ℝ → ℝ) (t : ℝ) : 0 < tikhonovGamma t₀ ε t :=
  Real.exp_pos _

theorem tikhonovGamma_ne_zero (t₀ : ℝ) (ε : ℝ → ℝ) (t : ℝ) : tikhonovGamma t₀ ε t ≠ 0 :=
  (tikhonovGamma_pos t₀ ε t).ne'

theorem one_le_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ} (hε : ∀ u ≥ t₀, 0 ≤ ε u)
    {t : ℝ} (ht : t₀ ≤ t) : 1 ≤ tikhonovGamma t₀ ε t := by
  rw [tikhonovGamma_apply, Real.one_le_exp_iff]
  exact intervalIntegral.integral_nonneg ht fun u hu ↦ hε u hu.1

/-- First right-derivative formula $\dot{\gamma}_\varepsilon(t) = \varepsilon(t)
\gamma_\varepsilon(t)$ within $[t_0, +\infty)$. -/
theorem hasDerivWithinAt_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (tikhonovGamma t₀ ε) (ε t * tikhonovGamma t₀ ε t) (Set.Ici t₀) t := by
  have hd := (hasDerivWithinAt_integral_Ici hε ht).exp; rwa [mul_comm] at hd

theorem derivWithin_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin (tikhonovGamma t₀ ε) (Set.Ici t₀) t = ε t * tikhonovGamma t₀ ε t :=
  (hasDerivWithinAt_tikhonovGamma hε ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

theorem hasDerivAt_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (tikhonovGamma t₀ ε) (ε t * tikhonovGamma t₀ ε t) t :=
  (hasDerivWithinAt_tikhonovGamma hε ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem deriv_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ContinuousOn ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    deriv (tikhonovGamma t₀ ε) t = ε t * tikhonovGamma t₀ ε t :=
  (hasDerivAt_tikhonovGamma hε ht).deriv

/-- Strict monotonicity of $\gamma_\varepsilon$ on $[t_0, +\infty)$ for continuous positive
$\varepsilon$. -/
theorem strictMonoOn_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε_cont : ContinuousOn ε (Set.Ici t₀)) (hε_pos : ∀ u ≥ t₀, 0 < ε u) :
    StrictMonoOn (tikhonovGamma t₀ ε) (Set.Ici t₀) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici t₀)
    (fun t ht ↦ (hasDerivWithinAt_tikhonovGamma hε_cont ht).continuousWithinAt) ?_
  rw [interior_Ici]
  intro t (ht : t₀ < t)
  rw [deriv_tikhonovGamma hε_cont ht]
  exact mul_pos (hε_pos t ht.le) (tikhonovGamma_pos t₀ ε t)

/-- Second right-derivative formula
$\ddot{\gamma}_\varepsilon(t) = (\dot{\varepsilon}(t) + \varepsilon(t)^2) \gamma_\varepsilon(t)$.
-/
theorem hasDerivWithinAt_derivWithin_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (derivWithin (tikhonovGamma t₀ ε) (Set.Ici t₀))
      ((derivWithin ε (Set.Ici t₀) t + ε t ^ 2) * tikhonovGamma t₀ ε t) (Set.Ici t₀) t := by
  have hd_eps := (hε.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  have hd_gam := hasDerivWithinAt_tikhonovGamma hε.continuousOn ht
  have hd_prod : HasDerivWithinAt (fun u ↦ ε u * tikhonovGamma t₀ ε u)
      ((derivWithin ε (Set.Ici t₀) t + ε t ^ 2) * tikhonovGamma t₀ ε t) (Set.Ici t₀) t := by
    convert hd_eps.mul hd_gam using 1; ring
  exact hd_prod.congr (fun u hu ↦ derivWithin_tikhonovGamma hε.continuousOn hu)
    (derivWithin_tikhonovGamma hε.continuousOn ht)

theorem derivWithin_derivWithin_tikhonovGamma {t₀ : ℝ} {ε : ℝ → ℝ}
    (hε : ContDiffOn ℝ 1 ε (Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin (derivWithin (tikhonovGamma t₀ ε) (Set.Ici t₀)) (Set.Ici t₀) t =
      (derivWithin ε (Set.Ici t₀) t + ε t ^ 2) * tikhonovGamma t₀ ε t :=
  (hasDerivWithinAt_derivWithin_tikhonovGamma hε ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

theorem tendsto_tikhonovGamma_atTop {t₀ : ℝ} {ε : ℝ → ℝ}
    (hdiv : Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop) :
    Tendsto (tikhonovGamma t₀ ε) atTop atTop :=
  Real.tendsto_exp_atTop.comp hdiv

end TikhonovGamma

section EnergiesAndDistanceBounds

variable {H : Type*} [SeminormedAddCommGroup H]

/-- Anchor-point Lyapunov distance functional $\varphi_\xi(t) = \frac{1}{2}\|x(t) - \xi\|^2$. -/
noncomputable def tikhonovPhi (x : ℝ → H) (ξ : H) (t : ℝ) : ℝ := ‖x t - ξ‖ ^ 2 / 2

@[simp, grind =]
theorem tikhonovPhi_apply (x : ℝ → H) (ξ : H) (t : ℝ) : tikhonovPhi x ξ t = ‖x t - ξ‖ ^ 2 / 2 :=
  rfl

theorem tikhonovPhi_nonneg (x : ℝ → H) (ξ : H) (t : ℝ) : 0 ≤ tikhonovPhi x ξ t := by
  rw [tikhonovPhi_apply]; positivity

/-- Regularized residual energy functional
$\psi(t) = \frac{1}{2}\|M(x(t)) + \varepsilon(t) x(t)\|^2$. -/
noncomputable def tikhonovPsi [SMul ℝ H] (M : H → H) (ε : ℝ → ℝ) (x : ℝ → H) (t : ℝ) : ℝ :=
  ‖M (x t) + ε t • x t‖ ^ 2 / 2

@[simp, grind =]
theorem tikhonovPsi_apply [SMul ℝ H] (M : H → H) (ε : ℝ → ℝ) (x : ℝ → H) (t : ℝ) :
    tikhonovPsi M ε x t = ‖M (x t) + ε t • x t‖ ^ 2 / 2 := rfl

theorem tikhonovPsi_nonneg [SMul ℝ H] (M : H → H) (ε : ℝ → ℝ) (x : ℝ → H) (t : ℝ) :
    0 ≤ tikhonovPsi M ε x t := by rw [tikhonovPsi_apply]; positivity

/-- Pairwise initial-and-anchor distance bound
$D_0(x_0, v, \xi) = \max\{\|x_0 - \xi\|, \|v - \xi\|\}$. -/
noncomputable def initAnchorBound (x₀ v ξ : H) : ℝ := max ‖x₀ - ξ‖ ‖v - ξ‖

@[simp, grind =]
theorem initAnchorBound_apply (x₀ v ξ : H) : initAnchorBound x₀ v ξ = max ‖x₀ - ξ‖ ‖v - ξ‖ := rfl

theorem initAnchorBound_nonneg (x₀ v ξ : H) : 0 ≤ initAnchorBound x₀ v ξ :=
  le_trans (norm_nonneg _) (le_max_left _ _)

theorem norm_sub_left_le_initAnchorBound (x₀ v ξ : H) : ‖x₀ - ξ‖ ≤ initAnchorBound x₀ v ξ :=
  le_max_left _ _

theorem norm_sub_right_le_initAnchorBound (x₀ v ξ : H) : ‖v - ξ‖ ≤ initAnchorBound x₀ v ξ :=
  le_max_right _ _

/-- Maximum infimal-distance bound
$D_1(x_0, v; S) = \max\{\mathrm{dist}(x_0, S), \mathrm{dist}(v, S)\}$. -/
noncomputable def maxInfDistBound (S : Set H) (x₀ v : H) : ℝ :=
  max (Metric.infDist x₀ S) (Metric.infDist v S)

@[simp, grind =]
theorem maxInfDistBound_apply (S : Set H) (x₀ v : H) :
    maxInfDistBound S x₀ v = max (Metric.infDist x₀ S) (Metric.infDist v S) := rfl

theorem maxInfDistBound_nonneg (S : Set H) (x₀ v : H) : 0 ≤ maxInfDistBound S x₀ v :=
  le_trans Metric.infDist_nonneg (le_max_left _ _)

/-- Infimum over $\xi \in S$ of the pairwise initial-anchor distance bound:
$D_{\inf}(x_0, v; S) = \inf_{\xi \in S} \max\{\|x_0 - \xi\|, \|v - \xi\|\}$. -/
noncomputable def infAnchorBound (S : Set H) (x₀ v : H) : ℝ := ⨅ ξ : S, initAnchorBound x₀ v ξ

@[simp, grind =]
theorem infAnchorBound_apply (S : Set H) (x₀ v : H) :
    infAnchorBound S x₀ v = ⨅ ξ : S, initAnchorBound x₀ v ξ := rfl

theorem infAnchorBound_nonneg (S : Set H) (x₀ v : H) : 0 ≤ infAnchorBound S x₀ v := by
  rw [infAnchorBound_apply]
  rcases isEmpty_or_nonempty S with _ | _
  · simp
  · exact le_ciInf fun ξ ↦ initAnchorBound_nonneg x₀ v ξ.1

theorem infAnchorBound_le_initAnchorBound {S : Set H} (x₀ v : H) {ξ : H} (hξ : ξ ∈ S) :
    infAnchorBound S x₀ v ≤ initAnchorBound x₀ v ξ := by
  rw [infAnchorBound_apply]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun (z : S) ↦ initAnchorBound_nonneg x₀ v z.1⟩
    (⟨ξ, hξ⟩ : S)

/-- When $S$ is nonempty, $D_1(x_0, v; S) \le D_{\inf}(x_0, v; S)$. -/
theorem maxInfDistBound_le_infAnchorBound {S : Set H} (hne : S.Nonempty) (x₀ v : H) :
    maxInfDistBound S x₀ v ≤ infAnchorBound S x₀ v := by
  have : Nonempty S := hne.to_subtype
  rw [maxInfDistBound_apply, infAnchorBound_apply, max_le_iff]
  refine ⟨le_ciInf fun ξ ↦ ?_, le_ciInf fun ξ ↦ ?_⟩
  · exact (Metric.infDist_le_dist_of_mem ξ.2).trans
      (dist_eq_norm x₀ ξ.1 ▸ norm_sub_left_le_initAnchorBound x₀ v ξ.1)
  · exact (Metric.infDist_le_dist_of_mem ξ.2).trans
      (dist_eq_norm v ξ.1 ▸ norm_sub_right_le_initAnchorBound x₀ v ξ.1)

end EnergiesAndDistanceBounds

section ERealRateIndices

/-- Extended-real lower rate index
$\varepsilon_i = \inf_{t \ge t_0} \frac{-\dot{\varepsilon}(t)}{\varepsilon(t)^2}$. -/
noncomputable def epsInfIndex (t₀ : ℝ) (ε : ℝ → ℝ) : EReal :=
  sInf ((fun t ↦ ((-derivWithin ε (Set.Ici t₀) t / ε t ^ 2 : ℝ) : EReal)) '' Set.Ici t₀)

@[grind =]
theorem epsInfIndex_def (t₀ : ℝ) (ε : ℝ → ℝ) :
    epsInfIndex t₀ ε =
      sInf ((fun t ↦ ((-derivWithin ε (Set.Ici t₀) t / ε t ^ 2 : ℝ) : EReal)) '' Set.Ici t₀) := rfl

/-- Extended-real upper rate index
$\varepsilon_s = \sup_{t \ge t_0} \frac{-\dot{\varepsilon}(t)}{\varepsilon(t)^2}$. -/
noncomputable def epsSupIndex (t₀ : ℝ) (ε : ℝ → ℝ) : EReal :=
  sSup ((fun t ↦ ((-derivWithin ε (Set.Ici t₀) t / ε t ^ 2 : ℝ) : EReal)) '' Set.Ici t₀)

@[grind =]
theorem epsSupIndex_def (t₀ : ℝ) (ε : ℝ → ℝ) :
    epsSupIndex t₀ ε =
      sSup ((fun t ↦ ((-derivWithin ε (Set.Ici t₀) t / ε t ^ 2 : ℝ) : EReal)) '' Set.Ici t₀) := rfl

/-- Extended-real lower rescaled rate index
$\delta_i = \inf_{s \ge s_0} \frac{1}{\delta(s)}\bigl(\frac{\dot{\beta}(s)}{\beta(s)} -
\frac{\dot{\delta}(s)}{\delta(s)}\bigr)$. -/
noncomputable def deltaInfIndex (s₀ : ℝ) (β δ : ℝ → ℝ) : EReal :=
  sInf ((fun s ↦ (((derivWithin β (Set.Ici s₀) s / β s -
    derivWithin δ (Set.Ici s₀) s / δ s) / δ s : ℝ) : EReal)) '' Set.Ici s₀)

@[grind =]
theorem deltaInfIndex_def (s₀ : ℝ) (β δ : ℝ → ℝ) :
    deltaInfIndex s₀ β δ =
      sInf ((fun s ↦ (((derivWithin β (Set.Ici s₀) s / β s -
        derivWithin δ (Set.Ici s₀) s / δ s) / δ s : ℝ) : EReal)) '' Set.Ici s₀) := rfl

/-- Extended-real upper rescaled rate index
$\delta_s = \sup_{s \ge s_0} \frac{1}{\delta(s)}\bigl(\frac{\dot{\beta}(s)}{\beta(s)} -
\frac{\dot{\delta}(s)}{\delta(s)}\bigr)$. -/
noncomputable def deltaSupIndex (s₀ : ℝ) (β δ : ℝ → ℝ) : EReal :=
  sSup ((fun s ↦ (((derivWithin β (Set.Ici s₀) s / β s -
    derivWithin δ (Set.Ici s₀) s / δ s) / δ s : ℝ) : EReal)) '' Set.Ici s₀)

@[grind =]
theorem deltaSupIndex_def (s₀ : ℝ) (β δ : ℝ → ℝ) :
    deltaSupIndex s₀ β δ =
      sSup ((fun s ↦ (((derivWithin β (Set.Ici s₀) s / β s -
        derivWithin δ (Set.Ici s₀) s / δ s) / δ s : ℝ) : EReal)) '' Set.Ici s₀) := rfl

/-- Extended-real lower elasticity index
$\beta_i = \inf_{s \ge s_0} \frac{s \dot{\beta}(s)}{\beta(s)}$. -/
noncomputable def betaInfIndex (s₀ : ℝ) (β : ℝ → ℝ) : EReal :=
  sInf ((fun s ↦ ((s * derivWithin β (Set.Ici s₀) s / β s : ℝ) : EReal)) '' Set.Ici s₀)

@[grind =]
theorem betaInfIndex_def (s₀ : ℝ) (β : ℝ → ℝ) :
    betaInfIndex s₀ β =
      sInf ((fun s ↦ ((s * derivWithin β (Set.Ici s₀) s / β s : ℝ) : EReal)) '' Set.Ici s₀) := rfl

/-- Extended-real upper elasticity index
$\beta_s = \sup_{s \ge s_0} \frac{s \dot{\beta}(s)}{\beta(s)}$. -/
noncomputable def betaSupIndex (s₀ : ℝ) (β : ℝ → ℝ) : EReal :=
  sSup ((fun s ↦ ((s * derivWithin β (Set.Ici s₀) s / β s : ℝ) : EReal)) '' Set.Ici s₀)

@[grind =]
theorem betaSupIndex_def (s₀ : ℝ) (β : ℝ → ℝ) :
    betaSupIndex s₀ β =
      sSup ((fun s ↦ ((s * derivWithin β (Set.Ici s₀) s / β s : ℝ) : EReal)) '' Set.Ici s₀) := rfl

theorem sInf_coe_image_Ici_le_sSup (a : ℝ) (f : ℝ → ℝ) :
    sInf ((fun t ↦ (f t : EReal)) '' Set.Ici a) ≤
      sSup ((fun t ↦ (f t : EReal)) '' Set.Ici a) := by
  have hmem : (f a : EReal) ∈ (fun t ↦ (f t : EReal)) '' Set.Ici a := ⟨a, le_rfl, rfl⟩
  exact (sInf_le hmem).trans (le_sSup hmem)

theorem epsInfIndex_le_epsSupIndex (t₀ : ℝ) (ε : ℝ → ℝ) : epsInfIndex t₀ ε ≤ epsSupIndex t₀ ε :=
  sInf_coe_image_Ici_le_sSup t₀ _

theorem deltaInfIndex_le_deltaSupIndex (s₀ : ℝ) (β δ : ℝ → ℝ) :
    deltaInfIndex s₀ β δ ≤ deltaSupIndex s₀ β δ := sInf_coe_image_Ici_le_sSup s₀ _

theorem betaInfIndex_le_betaSupIndex (s₀ : ℝ) (β : ℝ → ℝ) : betaInfIndex s₀ β ≤ betaSupIndex s₀ β :=
  sInf_coe_image_Ici_le_sSup s₀ _

/-- Extraction of a strict real lower bound $r > c$ on $[a, +\infty)$ from
$(c : \overline{\mathbb{R}}) < \inf_{t \ge a} f(t)$. -/
theorem exists_gt_forall_ge_of_coe_lt_sInf_Ici {a c : ℝ} {f : ℝ → ℝ}
    (h : (c : EReal) < sInf ((fun t ↦ (f t : EReal)) '' Set.Ici a)) :
    ∃ r : ℝ, c < r ∧ ∀ t ≥ a, r ≤ f t := by
  set q : EReal := sInf ((fun t ↦ (f t : EReal)) '' Set.Ici a) with hq
  have hne_bot : q ≠ ⊥ := fun hbot ↦ not_lt_bot (hbot ▸ h)
  have hne_top : q ≠ ⊤ := fun htop ↦ by
    have hle : q ≤ (f a : EReal) := hq ▸ sInf_le ⟨a, le_rfl, rfl⟩
    exact not_top_lt ((htop ▸ hle).trans_lt (EReal.coe_lt_top (f a)))
  have hcoe : ((q.toReal : ℝ) : EReal) = q := EReal.coe_toReal hne_top hne_bot
  refine ⟨q.toReal, EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ h), fun t ht ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hq ▸ sInf_le ⟨t, ht, rfl⟩)

/-- Extraction of a strict real upper bound $r < c$ on $[a, +\infty)$ from
$\sup_{t \ge a} f(t) < (c : \overline{\mathbb{R}})$. -/
theorem exists_lt_forall_le_of_sSup_Ici_lt_coe {a c : ℝ} {f : ℝ → ℝ}
    (h : sSup ((fun t ↦ (f t : EReal)) '' Set.Ici a) < (c : EReal)) :
    ∃ r : ℝ, r < c ∧ ∀ t ≥ a, f t ≤ r := by
  set q : EReal := sSup ((fun t ↦ (f t : EReal)) '' Set.Ici a) with hq
  have hne_top : q ≠ ⊤ := fun htop ↦ not_top_lt (htop ▸ h)
  have hne_bot : q ≠ ⊥ := fun hbot ↦ by
    have hle : (f a : EReal) ≤ q := hq ▸ le_sSup ⟨a, le_rfl, rfl⟩
    exact not_lt_bot ((EReal.bot_lt_coe (f a)).trans_le (hbot ▸ hle))
  have hcoe : ((q.toReal : ℝ) : EReal) = q := EReal.coe_toReal hne_top hne_bot
  refine ⟨q.toReal, EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ h), fun t ht ↦ ?_⟩
  exact EReal.coe_le_coe_iff.mp (hcoe.symm ▸ hq ▸ le_sSup ⟨t, ht, rfl⟩)

/-- Extraction of a uniform strict contraction bound $0 \le m < 1$ with $|f(t)| \le m$ for all
$t \ge a$ when $-1 < \inf_{t \ge a} f(t)$ and $\sup_{t \ge a} f(t) < 1$ in `EReal`. -/
theorem exists_nonneg_lt_one_forall_abs_le_of_sInf_sSup_Ici {a : ℝ} {f : ℝ → ℝ}
    (h : (-1 : EReal) < sInf ((fun t ↦ (f t : EReal)) '' Set.Ici a) ∧
      sSup ((fun t ↦ (f t : EReal)) '' Set.Ici a) < (1 : EReal)) :
    ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ t ≥ a, |f t| ≤ m := by
  obtain ⟨r₁, hr₁, hle₁⟩ := exists_gt_forall_ge_of_coe_lt_sInf_Ici (c := -1) (by simpa using h.1)
  obtain ⟨r₂, hr₂, hle₂⟩ := exists_lt_forall_le_of_sSup_Ici_lt_coe (c := 1) (by simpa using h.2)
  have hr₁₂ : r₁ ≤ r₂ := (hle₁ a le_rfl).trans (hle₂ a le_rfl)
  refine ⟨max |r₁| |r₂|, le_trans (abs_nonneg r₁) (le_max_left _ _),
    max_lt (abs_lt.mpr ⟨hr₁, by linarith⟩) (abs_lt.mpr ⟨by linarith, hr₂⟩), fun t ht ↦ ?_⟩
  exact abs_le.mpr ⟨by linarith [hle₁ t ht, le_abs_self (-r₁), abs_neg r₁, le_max_left |r₁| |r₂|],
    (hle₂ t ht).trans ((le_abs_self r₂).trans (le_max_right _ _))⟩

/-- Both `sInf` and `sSup` of `(fun t ↦ (f t : EReal)) '' Set.Ici a` equal `(c : EReal)` iff
`f t = c` for every `t ≥ a`. -/
theorem sInf_eq_coe_and_sSup_eq_coe_Ici_iff {a c : ℝ} {f : ℝ → ℝ} :
    (sInf ((fun t ↦ (f t : EReal)) '' Set.Ici a) = (c : EReal) ∧
      sSup ((fun t ↦ (f t : EReal)) '' Set.Ici a) = (c : EReal)) ↔
      ∀ t ≥ a, f t = c := by
  constructor
  · rintro ⟨hinf, hsup⟩ t ht
    have hmem : (f t : EReal) ∈ (fun u ↦ (f u : EReal)) '' Set.Ici a := ⟨t, ht, rfl⟩
    exact EReal.coe_eq_coe_iff.mp (le_antisymm (hsup ▸ le_sSup hmem) (hinf ▸ sInf_le hmem))
  · intro hall
    have himg : (fun t ↦ (f t : EReal)) '' Set.Ici a = {(c : EReal)} := by
      ext z
      simp only [mem_image, Set.mem_Ici, mem_singleton_iff]
      exact ⟨fun ⟨t, ht, htz⟩ ↦ htz ▸ congrArg (fun x : ℝ ↦ (x : EReal)) (hall t ht),
        fun hz ↦ ⟨a, le_rfl, hz ▸ congrArg (fun x : ℝ ↦ (x : EReal)) (hall a le_rfl)⟩⟩
    rw [himg, sInf_singleton, sSup_singleton]
    exact ⟨rfl, rfl⟩

end ERealRateIndices

end Papers.arxiv_2406_00852
