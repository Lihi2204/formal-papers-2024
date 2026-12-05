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

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert

import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions

/-!
# Core Definitions for Convergence, Optimization, and Stability of Singular Eigenmaps

Core definitions from Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`), isolated in `namespace Papers.arxiv_2406_19510`.

## Main declarations

- **Markovian Laplacians**: `IsMarkovianLaplacian`, `twoPointMarkovianLaplacian`,
  `twoPointHeatSemigroup`, `isMarkovianLaplacian_twoPoint`,
  `not_isMarkovianLaplacian_neg_twoPoint`.
- **Averaging Laplacians**: `averagingLaplacianSet`, `averagingLaplacianKernel`,
  `kernelRescaled`, `averagingLaplacianMetricKernel`,
  `averagingLaplacianMetricKernel_ball_eq_averagingLaplacianSet`.
- **Abstract & concrete graph Laplacians**: `abstractGraphLaplacian`,
  `abstractGraphLaplacian_const`, `abstractGraphLaplacianSelfLoop`,
  `erratum_abstractGraphLaplacianSelfLoop_const_ne_zero`, `graphNeighborFinset`,
  `graphNeighborFinsetLoopless`, `graphLaplacianEps`, `graphLaplacianEpsLoopless`,
  `graphLaplacianKernel`, `graphLaplacianMetricKernel`, `randomGraphLaplacianEps`,
  `randomGraphLaplacianKernel`, `randomGraphLaplacianMetricKernel`.
- **Interval & empirical operators**: `intervalTruncBall`, `intervalAveragingLaplacian`,
  `uniformIntervalGrid`, `intervalApproxRandomLap`, `empiricalDiffOp`, `meanEmpiricalDiffOp`.
- **Sierpiński gasket & cellular semimetric**: `sierpinskiVertex`, `sierpinskiGasketIFS`,
  `isHyperbolicIFSWith_sierpinskiGasketIFS`, `sierpinskiGasket`, `cellularSemimetric`.

## Source correspondence

- `\label{def:lap}` (L251): `IsMarkovianLaplacian`, `twoPointMarkovianLaplacian`,
  `twoPointHeatSemigroup`, `isMarkovianLaplacian_twoPoint`,
  `not_isMarkovianLaplacian_neg_twoPoint`.
- `\label{def:avlap}` (L256–275): `averagingLaplacianSet`, `averagingLaplacianKernel`,
  `kernelRescaled`, `averagingLaplacianMetricKernel`,
  `averagingLaplacianMetricKernel_ball_eq_averagingLaplacianSet`.
- `\label{def:abstractgraphlap}` (L279): `abstractGraphLaplacian`,
  `abstractGraphLaplacian_const`, `abstractGraphLaplacianSelfLoop`,
  `abstractGraphLaplacianSelfLoop_eq_neg_of_diag_eq`,
  `abstractGraphLaplacianSelfLoop_equiv_iff`,
  `erratum_abstractGraphLaplacianSelfLoop_const_ne_zero`.
- `\label{def:graphlaplacians}` (L282–297): `graphNeighborFinset`,
  `graphNeighborFinsetLoopless`, `graphLaplacianEps`, `graphLaplacianEpsLoopless`,
  `graphLaplacianKernel`, `graphLaplacianMetricKernel`.
- `\label{def:randomgraphLap}` (L300–302): `randomGraphLaplacianEps`,
  `randomGraphLaplacianKernel`, `randomGraphLaplacianMetricKernel`.
- Interval testbed (L495–499, L557, L681): `intervalTruncBall`, `intervalAveragingLaplacian`,
  `uniformIntervalGrid`, `intervalApproxRandomLap`.
- Sierpiński gasket & cellular semimetric (L930, L955): `sierpinskiVertex`,
  `sierpinskiGasketIFS`, `isHyperbolicIFSWith_sierpinskiGasketIFS`, `sierpinskiGasket`,
  `sierpinskiVertex_mem_sierpinskiGasket`, `cellularSemimetric`.
- Empirical differential operators (`\label{eqn1}` L1032, `\label{eqn2}` L1036):
  `empiricalDiffOp`, `meanEmpiricalDiffOp`.

## Formalization Notes

- In `\label{def:abstractgraphlap}` (L279), $w_{i,i} = -\sum_{j=1}^n w_{i,j}$ includes $j = i$,
  giving `abstractGraphLaplacianSelfLoop` ($w_{i,i} = -\frac{1}{2}\sum_{j \ne i} w_{i,j}$, which
  fails $L\mathbf{1} = 0$, see `erratum_abstractGraphLaplacianSelfLoop_const_ne_zero`) instead of
  $w_{i,i} = -\sum_{l \ne i} w_{i,l}$ (`abstractGraphLaplacian`) for $L\mathbf{1} = 0$.
- `\label{def:abstractgraphlap}` (L279) uses $L = -[w_{i,j}]$ ($\ge 0$), opposite in sign to
  `\label{def:lap}` (L251) and `\label{def:graphlaplacians}` (L282) ($\le 0$).
- In `\label{def:graphlaplacians}` (L282–297), when $x \in S_n$, treating $S_n \cup \{x_0\}$ as a
  multiset (including the zero-displacement term $f(x_0) - f(x_0) = 0$ in the degree denominator,
  `graphLaplacianEps`) differs from the loopless simple graph on $S_n \cup \{x_0\}$
  (`graphLaplacianEpsLoopless`), whereas the two agree whenever $x \notin S_n$.
- In `\label{def:graphlaplacians}` (L289), $d(x, y) \le \epsilon$ means $d(x_i, x_j) \le \epsilon$.
- In L955, $\min\{2^{-m}\}$ is a minimum for $x \ne y$ in $\mathrm{SG}$ and equals $0$ for $x = y$
  via `sInf`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Markovian Laplacians on L²(μ) -/

section MarkovianLaplacian

open MeasureTheory
open scoped NNReal InnerProductSpace

/-- A Markovian Laplacian on `(X, μ)` is a densely defined, self-adjoint, non-positive operator
`L` on `L²(μ)` that generates a `ContractionSemigroup` preserving `[0, 1]` almost everywhere. -/
def IsMarkovianLaplacian {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) : Prop :=
  Dense (L.domain : Set (Lp ℝ 2 μ)) ∧ IsSelfAdjoint L ∧
    (∀ u : L.domain, ⟪L u, (u : Lp ℝ 2 μ)⟫_ℝ ≤ 0) ∧
    ∃ P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 μ),
      P.toStronglyContinuousSemigroup.generator = L ∧
      ∀ (t : ℝ≥0) (u : Lp ℝ 2 μ),
        (∀ᵐ x ∂μ, u x ∈ Set.Icc (0 : ℝ) 1) → ∀ᵐ x ∂μ, P t u x ∈ Set.Icc (0 : ℝ) 1

lemma isMarkovianLaplacian_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ) :
    IsMarkovianLaplacian μ L =
      (Dense (L.domain : Set (Lp ℝ 2 μ)) ∧ IsSelfAdjoint L ∧
        (∀ u : L.domain, ⟪L u, (u : Lp ℝ 2 μ)⟫_ℝ ≤ 0) ∧
        ∃ P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 μ),
          P.toStronglyContinuousSemigroup.generator = L ∧
          ∀ (t : ℝ≥0) (u : Lp ℝ 2 μ),
            (∀ᵐ x ∂μ, u x ∈ Set.Icc (0 : ℝ) 1) → ∀ᵐ x ∂μ, P t u x ∈ Set.Icc (0 : ℝ) 1) := rfl

@[simp, grind =]
lemma isMarkovianLaplacian_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} :
    IsMarkovianLaplacian μ L ↔
      Dense (L.domain : Set (Lp ℝ 2 μ)) ∧ IsSelfAdjoint L ∧
        (∀ u : L.domain, ⟪L u, (u : Lp ℝ 2 μ)⟫_ℝ ≤ 0) ∧
        ∃ P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 μ),
          P.toStronglyContinuousSemigroup.generator = L ∧
          ∀ (t : ℝ≥0) (u : Lp ℝ 2 μ),
            (∀ᵐ x ∂μ, u x ∈ Set.Icc (0 : ℝ) 1) → ∀ᵐ x ∂μ, P t u x ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

lemma IsMarkovianLaplacian.dense_domain {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} (hL : IsMarkovianLaplacian μ L) :
    Dense (L.domain : Set (Lp ℝ 2 μ)) := hL.1

lemma IsMarkovianLaplacian.isSelfAdjoint {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} (hL : IsMarkovianLaplacian μ L) : IsSelfAdjoint L := hL.2.1

lemma IsMarkovianLaplacian.inner_nonpos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} (hL : IsMarkovianLaplacian μ L) (u : L.domain) :
    ⟪L u, (u : Lp ℝ 2 μ)⟫_ℝ ≤ 0 := hL.2.2.1 u

lemma IsMarkovianLaplacian.isDissipative {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} (hL : IsMarkovianLaplacian μ L) :
    TauCeti.Semigroups.IsDissipative L :=
  (TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos L).mpr hL.inner_nonpos

lemma IsMarkovianLaplacian.exists_contractionSemigroup {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {L : Lp ℝ 2 μ →ₗ.[ℝ] Lp ℝ 2 μ} (hL : IsMarkovianLaplacian μ L) :
    ∃ P : TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 μ),
      P.toStronglyContinuousSemigroup.generator = L ∧
      ∀ (t : ℝ≥0) (u : Lp ℝ 2 μ),
        (∀ᵐ x ∂μ, u x ∈ Set.Icc (0 : ℝ) 1) → ∀ᵐ x ∂μ, P t u x ∈ Set.Icc (0 : ℝ) 1 := hL.2.2.2

section TwoPointWitness

/-- Embeds `f : Fin 2 → ℝ` into `L²(Fin 2, Measure.count)`. -/
def twoPointLpOfFun (f : Fin 2 → ℝ) : Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  MemLp.toLp f (eLpNorm_count_lt_top_of_lt (p := 2) fun _ ↦ eNorm_lt_top)

lemma twoPointLpOfFun_apply (f : Fin 2 → ℝ) (i : Fin 2) : twoPointLpOfFun f i = f i :=
  Measure.ae_count_iff.mp
    (MemLp.coeFn_toLp (f := f) (p := 2) (μ := Measure.count)
      (eLpNorm_count_lt_top_of_lt fun _ ↦ eNorm_lt_top)) i

private lemma twoPoint_inner_eq (u v : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    ⟪u, v⟫_ℝ = ∑ i : Fin 2, u i * v i := by
  rw [L2.inner_def, integral_count]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]; rfl

private lemma twoPoint_norm_sq (u : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    ‖u‖ ^ 2 = ∑ i : Fin 2, (u i) ^ 2 := by
  have hinner : ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := by simp
  rw [hinner, twoPoint_inner_eq]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (u i)).symm

private lemma norm_twoPointSwap (u : Lp ℝ 2 (Measure.count : Measure (Fin 2))) :
    ‖twoPointLpOfFun (fun i ↦ u (1 - i))‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [twoPoint_norm_sq, twoPoint_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [twoPointLpOfFun_apply, add_comm]

/-- Bounded coordinate-swap operator `(J u)(i) = u(1 - i)` on `L²(Fin 2, Measure.count)`. -/
def twoPointSwapOp :
    Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ twoPointLpOfFun (fun i ↦ u (1 - i))
      map_add' := fun u v ↦ by
        ext1; rw [Filter.EventuallyEq, Measure.ae_count_iff]; intro i
        have h1 := Measure.ae_count_iff.mp (Lp.coeFn_add (twoPointLpOfFun fun j ↦ u (1 - j))
          (twoPointLpOfFun fun j ↦ v (1 - j))) i
        have h2 := Measure.ae_count_iff.mp (Lp.coeFn_add u v) (1 - i)
        simp only [Pi.add_apply, twoPointLpOfFun_apply] at h1 h2 ⊢; rw [h1, h2]
      map_smul' := fun c u ↦ by
        ext1; rw [Filter.EventuallyEq, Measure.ae_count_iff]; intro i
        have h1 := Measure.ae_count_iff.mp
          (Lp.coeFn_smul c (twoPointLpOfFun fun j ↦ u (1 - j))) i
        have h2 := Measure.ae_count_iff.mp (Lp.coeFn_smul c u) (1 - i)
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, twoPointLpOfFun_apply] at h1 h2 ⊢
        rw [h1, h2] }
    1 fun u ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_twoPointSwap, le_rfl]

@[simp, grind =]
lemma twoPointSwapOp_apply (u : Lp ℝ 2 (Measure.count : Measure (Fin 2))) (i : Fin 2) :
    twoPointSwapOp u i = u (1 - i) := twoPointLpOfFun_apply (fun j ↦ u (1 - j)) i

private lemma twoPointSwapOp_comp_self :
    twoPointSwapOp.comp twoPointSwapOp =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2))) := by
  ext u : 1; ext1; rw [Filter.EventuallyEq, Measure.ae_count_iff]; intro i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, twoPointSwapOp_apply,
    twoPointSwapOp_apply]
  fin_cases i <;> rfl

/-- Bounded two-point graph Laplacian `(L u)(i) = u(1 - i) - u(i)` on `L²(Fin 2, count)`. -/
def twoPointMarkovianLaplacianOp :
    Lp ℝ 2 (Measure.count : Measure (Fin 2)) →L[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  twoPointSwapOp - ContinuousLinearMap.id ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2)))

lemma twoPointMarkovianLaplacianOp_apply
    (u : Lp ℝ 2 (Measure.count : Measure (Fin 2))) (i : Fin 2) :
    twoPointMarkovianLaplacianOp u i = u (1 - i) - u i := by
  have hsub := Measure.ae_count_iff.mp (Lp.coeFn_sub (twoPointSwapOp u) u) i
  simpa [twoPointMarkovianLaplacianOp, FunLike.coe_sub, ContinuousLinearMap.id_apply,
    twoPointSwapOp_apply] using hsub

/-- Unbounded operator representation of `twoPointMarkovianLaplacianOp` on `⊤`. -/
def twoPointMarkovianLaplacian :
    Lp ℝ 2 (Measure.count : Measure (Fin 2)) →ₗ.[ℝ]
      Lp ℝ 2 (Measure.count : Measure (Fin 2)) :=
  (twoPointMarkovianLaplacianOp : _ →ₗ[ℝ] _).toPMap ⊤

lemma twoPointMarkovianLaplacian_def :
    twoPointMarkovianLaplacian = (twoPointMarkovianLaplacianOp : _ →ₗ[ℝ] _).toPMap ⊤ := rfl

@[simp, grind =]
lemma twoPointMarkovianLaplacian_domain : twoPointMarkovianLaplacian.domain = ⊤ := rfl

lemma twoPointMarkovianLaplacian_apply
    (u : twoPointMarkovianLaplacian.domain) (i : Fin 2) :
    twoPointMarkovianLaplacian u i =
      (u : Lp ℝ 2 Measure.count) (1 - i) - (u : Lp ℝ 2 Measure.count) i :=
  twoPointMarkovianLaplacianOp_apply (u : Lp ℝ 2 Measure.count) i

private lemma twoPointHeat_coeffs (s t : ℝ) :
    ((1 + Real.exp (-2 * s)) / 2) * ((1 + Real.exp (-2 * t)) / 2) +
        ((1 - Real.exp (-2 * s)) / 2) * ((1 - Real.exp (-2 * t)) / 2) =
      (1 + Real.exp (-2 * (s + t))) / 2 ∧
    ((1 + Real.exp (-2 * s)) / 2) * ((1 - Real.exp (-2 * t)) / 2) +
        ((1 - Real.exp (-2 * s)) / 2) * ((1 + Real.exp (-2 * t)) / 2) =
      (1 - Real.exp (-2 * (s + t))) / 2 := by
  have hexp : Real.exp (-2 * s) * Real.exp (-2 * t) = Real.exp (-2 * (s + t)) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor <;> nlinarith

/-- Explicit heat contraction semigroup generated by `twoPointMarkovianLaplacian`. -/
def twoPointHeatSemigroup :
    TauCeti.Semigroups.ContractionSemigroup (Lp ℝ 2 (Measure.count : Measure (Fin 2))) where
  toFun t :=
    ((1 + Real.exp (-2 * (t : ℝ))) / 2) •
        ContinuousLinearMap.id ℝ (Lp ℝ 2 (Measure.count : Measure (Fin 2))) +
      ((1 - Real.exp (-2 * (t : ℝ))) / 2) • twoPointSwapOp
  map_zero' := by ext u : 1; simp
  map_add' s t := by
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_add, FunLike.coe_smul,
      ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul, NNReal.coe_add]
    have hJJ : twoPointSwapOp (twoPointSwapOp u) = u := by
      simpa using DFunLike.congr_fun twoPointSwapOp_comp_self u
    rw [hJJ]
    obtain ⟨hid, hsw⟩ := twoPointHeat_coeffs (s : ℝ) (t : ℝ)
    rw [← hid, ← hsw]; module
  continuousAt_zero' u := by
    have hcont : Continuous fun t : ℝ≥0 ↦
        ((1 + Real.exp (-2 * (t : ℝ))) / 2) • u +
          ((1 - Real.exp (-2 * (t : ℝ))) / 2) • twoPointSwapOp u := by fun_prop
    exact hcont.continuousAt
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
    have hexp_le : Real.exp (-2 * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    have hexp_pos : 0 ≤ Real.exp (-2 * (t : ℝ)) := (Real.exp_pos _).le
    have ha : 0 ≤ (1 + Real.exp (-2 * (t : ℝ))) / 2 := by linarith
    have hb : 0 ≤ (1 - Real.exp (-2 * (t : ℝ))) / 2 := by linarith
    calc ‖((1 + Real.exp (-2 * (t : ℝ))) / 2) • u +
            ((1 - Real.exp (-2 * (t : ℝ))) / 2) • twoPointSwapOp u‖
        ≤ ‖((1 + Real.exp (-2 * (t : ℝ))) / 2) • u‖ +
            ‖((1 - Real.exp (-2 * (t : ℝ))) / 2) • twoPointSwapOp u‖ := norm_add_le _ _
      _ = ((1 + Real.exp (-2 * (t : ℝ))) / 2) * ‖u‖ +
            ((1 - Real.exp (-2 * (t : ℝ))) / 2) * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            show ‖twoPointSwapOp u‖ = ‖u‖ from norm_twoPointSwap u]
      _ = 1 * ‖u‖ := by ring

lemma twoPointHeatSemigroup_apply (t : ℝ≥0)
    (u : Lp ℝ 2 (Measure.count : Measure (Fin 2))) (i : Fin 2) :
    twoPointHeatSemigroup t u i =
      ((1 + Real.exp (-2 * (t : ℝ))) / 2) * u i +
        ((1 - Real.exp (-2 * (t : ℝ))) / 2) * u (1 - i) := by
  change ((((1 + Real.exp (-2 * (t : ℝ))) / 2) • u) +
    (((1 - Real.exp (-2 * (t : ℝ))) / 2) • twoPointSwapOp u)) i = _
  have h1 := Measure.ae_count_iff.mp (Lp.coeFn_add
    (((1 + Real.exp (-2 * (t : ℝ))) / 2) • u)
    (((1 - Real.exp (-2 * (t : ℝ))) / 2) • twoPointSwapOp u)) i
  have h2 := Measure.ae_count_iff.mp (Lp.coeFn_smul ((1 + Real.exp (-2 * (t : ℝ))) / 2) u) i
  have h3 := Measure.ae_count_iff.mp
    (Lp.coeFn_smul ((1 - Real.exp (-2 * (t : ℝ))) / 2) (twoPointSwapOp u)) i
  rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    twoPointSwapOp_apply]

/-- The generator of `twoPointHeatSemigroup` is `twoPointMarkovianLaplacian`. -/
theorem twoPointHeatSemigroup_generator :
    twoPointHeatSemigroup.toStronglyContinuousSemigroup.generator = twoPointMarkovianLaplacian := by
  let S := twoPointHeatSemigroup.toStronglyContinuousSemigroup
  refine (S.generator_eq_toPMap_top_of_forall_tendsto
    (twoPointMarkovianLaplacianOp : _ →ₗ[ℝ] _) fun u ↦ ?_).2
  have hderiv : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 : ℝ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).exp
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (2 * t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
    have ht := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun x (hx : x ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)
    have hscaled : Filter.Tendsto
        (fun t : ℝ ↦ (-1 / 2 : ℝ) * slope (fun s : ℝ ↦ Real.exp (-2 * s)) 0 t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num] using ht.const_mul (-1 / 2 : ℝ)
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
    simp only [slope_def_field, sub_zero, mul_zero, Real.exp_zero]
    field_simp [ht0.ne']; ring
  have hlim := hslope.smul_const (twoPointMarkovianLaplacianOp u)
  rw [one_smul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    twoPointHeatSemigroup.toStronglyContinuousSemigroup_apply]
  change ((1 - Real.exp (-2 * t)) / (2 * t)) • twoPointMarkovianLaplacianOp u =
    (1 / t) • (twoPointHeatSemigroup t.toNNReal u - u)
  have hdiff : twoPointHeatSemigroup t.toNNReal u - u =
      ((1 - Real.exp (-2 * t)) / 2) • twoPointMarkovianLaplacianOp u := by
    change (((1 + Real.exp (-2 * (t.toNNReal : ℝ))) / 2) • u +
        ((1 - Real.exp (-2 * (t.toNNReal : ℝ))) / 2) • twoPointSwapOp u) - u =
      ((1 - Real.exp (-2 * t)) / 2) • (twoPointSwapOp u - u)
    rw [Real.coe_toNNReal t ht0.le]; module
  rw [hdiff, smul_smul]; congr 1; field_simp [ht0.ne']

/-- Positive witness: `twoPointMarkovianLaplacian` is a Markovian Laplacian on
`(Fin 2, Measure.count)`. -/
theorem isMarkovianLaplacian_twoPoint :
    IsMarkovianLaplacian (Measure.count : Measure (Fin 2)) twoPointMarkovianLaplacian := by
  refine ⟨?_, ?_, fun u ↦ ?_, twoPointHeatSemigroup, twoPointHeatSemigroup_generator,
    fun t u hu ↦ ?_⟩
  · rw [twoPointMarkovianLaplacian_domain, Submodule.top_coe]; exact dense_univ
  · have hsym : (twoPointMarkovianLaplacianOp : _ →ₗ[ℝ] _).IsSymmetric := fun u v ↦ by
      change ⟪twoPointMarkovianLaplacianOp u, v⟫_ℝ = ⟪u, twoPointMarkovianLaplacianOp v⟫_ℝ
      rw [twoPoint_inner_eq, twoPoint_inner_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [twoPointMarkovianLaplacianOp_apply, sub_zero, show (1 - 1 : Fin 2) = 0 from rfl]
      ring
    exact LinearPMap.isSelfAdjoint_toPMap_top
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym)
  · rw [twoPoint_inner_eq, Fin.sum_univ_two, twoPointMarkovianLaplacian_apply,
      twoPointMarkovianLaplacian_apply]
    simp only [sub_zero, show (1 - 1 : Fin 2) = 0 from rfl]
    nlinarith [sq_nonneg (u.1 0 - u.1 1)]
  · rw [Measure.ae_count_iff] at hu ⊢; intro i
    rw [twoPointHeatSemigroup_apply]
    have hexp_le : Real.exp (-2 * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    have hexp_pos : 0 ≤ Real.exp (-2 * (t : ℝ)) := (Real.exp_pos _).le
    have ha : 0 ≤ (1 + Real.exp (-2 * (t : ℝ))) / 2 := by linarith
    have hb : 0 ≤ (1 - Real.exp (-2 * (t : ℝ))) / 2 := by linarith
    refine ⟨add_nonneg (mul_nonneg ha (hu i).1) (mul_nonneg hb (hu (1 - i)).1), ?_⟩
    nlinarith [(hu i).2, (hu (1 - i)).2]

/-- Negative witness: `-twoPointMarkovianLaplacian` is not a Markovian Laplacian on
`(Fin 2, Measure.count)`. -/
theorem not_isMarkovianLaplacian_neg_twoPoint :
    ¬ IsMarkovianLaplacian (Measure.count : Measure (Fin 2)) (-twoPointMarkovianLaplacian) := by
  intro hneg
  let u : Lp ℝ 2 (Measure.count : Measure (Fin 2)) := twoPointLpOfFun ![1, 0]
  have hu_dom : u ∈ (-twoPointMarkovianLaplacian).domain := by
    rw [LinearPMap.neg_domain, twoPointMarkovianLaplacian_domain]; trivial
  have hu_dom' : u ∈ twoPointMarkovianLaplacian.domain := by
    rw [twoPointMarkovianLaplacian_domain]; trivial
  have hnonpos := hneg.inner_nonpos ⟨u, hu_dom⟩
  have hneg_apply : (-twoPointMarkovianLaplacian) ⟨u, hu_dom⟩ =
      -(twoPointMarkovianLaplacian ⟨u, hu_dom'⟩) := by rw [LinearPMap.neg_apply]
  rw [hneg_apply, inner_neg_left, neg_nonpos, twoPoint_inner_eq, Fin.sum_univ_two,
    twoPointMarkovianLaplacian_apply, twoPointMarkovianLaplacian_apply] at hnonpos
  have hu0 : u 0 = 1 := twoPointLpOfFun_apply ![1, 0] 0
  have hu1 : u 1 = 0 := twoPointLpOfFun_apply ![1, 0] 1
  simp only [sub_zero, show (1 - 1 : Fin 2) = 0 from rfl, hu0, hu1] at hnonpos
  norm_num at hnonpos

end TwoPointWitness

end MarkovianLaplacian

/-! ### 2. Averaging Laplacians and Interval Definitions -/

section AveragingLaplacians

open MeasureTheory Set

/-- Set-averaging Laplacian `L_ε u(x) = μ(N_x)⁻¹ ∫_{N_x} (u(y) - u(x)) dμ(y)`,
guarded by `0` when `μ(N_x) = 0` or `∞`. -/
def averagingLaplacianSet {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N : X → Set X) (u : X → ℝ) (x : X) : ℝ :=
  (μ.real (N x))⁻¹ * ∫ y in N x, (u y - u x) ∂μ

lemma averagingLaplacianSet_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N : X → Set X) (u : X → ℝ) (x : X) :
    averagingLaplacianSet μ N u x = (μ.real (N x))⁻¹ * ∫ y in N x, (u y - u x) ∂μ := rfl

@[simp, grind =]
lemma averagingLaplacianSet_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N : X → Set X) (u : X → ℝ) (x : X) :
    averagingLaplacianSet μ N u x = (μ.real (N x))⁻¹ * ∫ y in N x, (u y - u x) ∂μ := rfl

/-- Constant functions are annihilated by `averagingLaplacianSet`. -/
lemma averagingLaplacianSet_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (N : X → Set X) (c : ℝ) (x : X) :
    averagingLaplacianSet μ N (fun _ ↦ c) x = 0 := by simp

lemma averagingLaplacianSet_eq_zero_of_measure_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : X → Set X} {u : X → ℝ} {x : X} (h : μ (N x) = 0) :
    averagingLaplacianSet μ N u x = 0 := by simp [Measure.real, h]

lemma averagingLaplacianSet_eq_zero_of_measure_top {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : X → Set X} {u : X → ℝ} {x : X} (h : μ (N x) = ⊤) :
    averagingLaplacianSet μ N u x = 0 := by simp [Measure.real, h]

/-- Decomposition `μ(N_x)⁻¹ ∫_{N_x} u dμ - u(x)` under finite positive measure and
integrability. -/
lemma averagingLaplacianSet_eq_sub {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {N : X → Set X} {u : X → ℝ} {x : X}
    (hpos : μ (N x) ≠ 0) (htop : μ (N x) ≠ ⊤) (hu : IntegrableOn u (N x) μ) :
    averagingLaplacianSet μ N u x = (μ.real (N x))⁻¹ * (∫ y in N x, u y ∂μ) - u x := by
  have hreal_ne : μ.real (N x) ≠ 0 := by
    rw [Measure.real]; exact ENNReal.toReal_ne_zero.mpr ⟨hpos, htop⟩
  have hconst : IntegrableOn (fun _ ↦ u x) (N x) μ := integrableOn_const (C := u x) htop
  rw [averagingLaplacianSet_apply, integral_sub hu hconst, setIntegral_const, smul_eq_mul]
  field_simp [hreal_ne]

/-- Kernel-averaging Laplacian `L_K u(x) = ∫ K(x, y) (u(y) - u(x)) dμ(y)`. -/
def averagingLaplacianKernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, K x y * (u y - u x) ∂μ

lemma averagingLaplacianKernel_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (u : X → ℝ) (x : X) :
    averagingLaplacianKernel μ K u x = ∫ y, K x y * (u y - u x) ∂μ := rfl

@[simp, grind =]
lemma averagingLaplacianKernel_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (u : X → ℝ) (x : X) :
    averagingLaplacianKernel μ K u x = ∫ y, K x y * (u y - u x) ∂μ := rfl

/-- Constant functions are annihilated by `averagingLaplacianKernel`. -/
lemma averagingLaplacianKernel_const {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (c : ℝ) (x : X) :
    averagingLaplacianKernel μ K (fun _ ↦ c) x = 0 := by simp

/-- Normalized rescaled metric kernel
`K_ε(x, y) = k(ε⁻¹ d(x, y)) / ∫ k(ε⁻¹ d(x, z)) dμ(z)` (guarded by `0`). -/
def kernelRescaled {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε : ℝ) (x y : X) : ℝ :=
  k (ε⁻¹ * dist x y) / ∫ z, k (ε⁻¹ * dist x z) ∂μ

lemma kernelRescaled_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε : ℝ) (x y : X) :
    kernelRescaled μ k ε x y = k (ε⁻¹ * dist x y) / ∫ z, k (ε⁻¹ * dist x z) ∂μ := rfl

@[simp, grind =]
lemma kernelRescaled_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε : ℝ) (x y : X) :
    kernelRescaled μ k ε x y = k (ε⁻¹ * dist x y) / ∫ z, k (ε⁻¹ * dist x z) ∂μ := rfl

lemma kernelRescaled_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {k : ℝ → ℝ} (hk : ∀ s : ℝ, 0 ≤ k s) (ε : ℝ) (x y : X) :
    0 ≤ kernelRescaled μ k ε x y := div_nonneg (hk _) (integral_nonneg fun _ ↦ hk _)

lemma integral_kernelRescaled {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {k : ℝ → ℝ} {ε : ℝ} {x : X}
    (hden : ∫ z, k (ε⁻¹ * dist x z) ∂μ ≠ 0) :
    ∫ y, kernelRescaled μ k ε x y ∂μ = 1 := by
  simp_rw [kernelRescaled_apply, integral_div]; exact div_self hden

/-- Metric-kernel averaging Laplacian `L_{K,ε} u(x) = L_{K_ε} u(x)`. -/
def averagingLaplacianMetricKernel {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε : ℝ) (u : X → ℝ) (x : X) : ℝ :=
  averagingLaplacianKernel μ (kernelRescaled μ k ε) u x

lemma averagingLaplacianMetricKernel_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε : ℝ) (u : X → ℝ) (x : X) :
    averagingLaplacianMetricKernel μ k ε u x =
      averagingLaplacianKernel μ (kernelRescaled μ k ε) u x := rfl

@[simp, grind =]
lemma averagingLaplacianMetricKernel_apply {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε : ℝ) (u : X → ℝ) (x : X) :
    averagingLaplacianMetricKernel μ k ε u x =
      ∫ y, (k (ε⁻¹ * dist x y) / ∫ z, k (ε⁻¹ * dist x z) ∂μ) * (u y - u x) ∂μ := rfl

/-- Constant functions are annihilated by `averagingLaplacianMetricKernel`. -/
lemma averagingLaplacianMetricKernel_const {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (k : ℝ → ℝ) (ε c : ℝ) (x : X) :
    averagingLaplacianMetricKernel μ k ε (fun _ ↦ c) x = 0 := by simp

/-- Ball-kernel identification for any nonzero constant multiple `c · 1_{(-∞, 1)}`. -/
theorem averagingLaplacianMetricKernel_ball_const_eq_averagingLaplacianSet
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {c : ℝ} (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε) (u : X → ℝ) (x : X) :
    averagingLaplacianMetricKernel μ (Set.indicator (Set.Iio (1 : ℝ)) (fun _ ↦ c)) ε u x =
      averagingLaplacianSet μ (fun z ↦ Metric.ball z ε) u x := by
  have hind : ∀ y : X, Set.indicator (Set.Iio (1 : ℝ)) (fun _ ↦ c) (ε⁻¹ * dist x y) =
      c * Set.indicator (Metric.ball x ε) 1 y := fun y ↦ by
    by_cases hy : y ∈ Metric.ball x ε
    · have hlt : ε⁻¹ * dist x y < 1 := by
        rw [Metric.mem_ball, dist_comm] at hy; rwa [← div_eq_inv_mul, div_lt_one hε]
      simp [hy, hlt]
    · have hle : 1 ≤ ε⁻¹ * dist x y := by
        rw [Metric.mem_ball, dist_comm, not_lt] at hy; rwa [← div_eq_inv_mul, one_le_div hε]
      simp [hy, not_lt.mpr hle]
  have hden : ∫ z, Set.indicator (Set.Iio (1 : ℝ)) (fun _ ↦ c) (ε⁻¹ * dist x z) ∂μ =
      c * μ.real (Metric.ball x ε) := by
    simp_rw [hind, integral_const_mul]
    rw [integral_indicator_one Metric.isOpen_ball.measurableSet]
  rw [averagingLaplacianMetricKernel_apply, averagingLaplacianSet_apply, hden]
  have hintegrand : ∀ y : X,
      (Set.indicator (Set.Iio (1 : ℝ)) (fun _ ↦ c) (ε⁻¹ * dist x y) /
          (c * μ.real (Metric.ball x ε))) * (u y - u x) =
        (μ.real (Metric.ball x ε))⁻¹ *
          Set.indicator (Metric.ball x ε) (fun z ↦ u z - u x) y := fun y ↦ by
    rw [hind y]
    by_cases hy : y ∈ Metric.ball x ε
    · simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one]; field_simp [hc]
    · simp [hy]
  simp_rw [hintegrand, integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet]

/-- Ball-kernel identification: for `ε > 0`, `averagingLaplacianMetricKernel` with indicator
`1_{(-∞, 1)}` equals `averagingLaplacianSet` over open balls `Metric.ball z ε`. -/
theorem averagingLaplacianMetricKernel_ball_eq_averagingLaplacianSet
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) {ε : ℝ} (hε : 0 < ε) (u : X → ℝ) (x : X) :
    averagingLaplacianMetricKernel μ (Set.indicator (Set.Iio (1 : ℝ)) (fun _ ↦ (1 : ℝ))) ε u x =
      averagingLaplacianSet μ (fun z ↦ Metric.ball z ε) u x :=
  averagingLaplacianMetricKernel_ball_const_eq_averagingLaplacianSet μ one_ne_zero hε u x

end AveragingLaplacians

section IntervalDefinitions

open MeasureTheory

/-- Truncated metric ball `B(x, ε) ∩ [-1, 1]` on `[-1, 1]`. -/
def intervalTruncBall (x ε : ℝ) : Set ℝ := Metric.ball x ε ∩ Set.Icc (-1) 1

lemma intervalTruncBall_def (x ε : ℝ) :
    intervalTruncBall x ε = Metric.ball x ε ∩ Set.Icc (-1) 1 := rfl

@[simp, grind =]
lemma mem_intervalTruncBall_iff {x ε y : ℝ} :
    y ∈ intervalTruncBall x ε ↔ dist y x < ε ∧ y ∈ Set.Icc (-1) 1 := by simp [intervalTruncBall]

lemma intervalTruncBall_eq_Ioo_inter_Icc (x ε : ℝ) :
    intervalTruncBall x ε = Set.Ioo (x - ε) (x + ε) ∩ Set.Icc (-1) 1 := by
  rw [intervalTruncBall_def, Real.ball_eq_Ioo]

lemma intervalTruncBall_eq_ball_of_mem_Icc {x ε : ℝ} (hx : x ∈ Set.Icc (-1 + ε) (1 - ε)) :
    intervalTruncBall x ε = Metric.ball x ε := by
  refine Set.inter_eq_left.mpr fun y hy ↦ ?_
  rw [Real.ball_eq_Ioo, Set.mem_Ioo] at hy
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

/-- Averaging Laplacian on `[-1, 1]` with respect to Lebesgue measure and `intervalTruncBall`. -/
def intervalAveragingLaplacian (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  averagingLaplacianSet volume (fun z ↦ intervalTruncBall z ε) f x

lemma intervalAveragingLaplacian_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalAveragingLaplacian ε f x =
      averagingLaplacianSet volume (fun z ↦ intervalTruncBall z ε) f x := rfl

@[simp, grind =]
lemma intervalAveragingLaplacian_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    intervalAveragingLaplacian ε f x =
      (volume.real (intervalTruncBall x ε))⁻¹ * ∫ y in intervalTruncBall x ε, (f y - f x) ∂volume :=
  rfl

/-- Constant functions are annihilated by `intervalAveragingLaplacian`. -/
lemma intervalAveragingLaplacian_const (ε c x : ℝ) :
    intervalAveragingLaplacian ε (fun _ ↦ c) x = 0 := by simp

/-- Uniformly spaced grid points `x_j = -1 + 2j / (n - 1)` on `[-1, 1]` for `j : Fin n`. -/
def uniformIntervalGrid (n : ℕ) (j : Fin n) : ℝ := -1 + 2 * (j : ℝ) / ((n : ℝ) - 1)

lemma uniformIntervalGrid_def (n : ℕ) (j : Fin n) :
    uniformIntervalGrid n j = -1 + 2 * (j : ℝ) / ((n : ℝ) - 1) := rfl

@[simp, grind =]
lemma uniformIntervalGrid_apply (n : ℕ) (j : Fin n) :
    uniformIntervalGrid n j = -1 + 2 * (j : ℝ) / ((n : ℝ) - 1) := rfl

lemma uniformIntervalGrid_zero (n : ℕ) [NeZero n] : uniformIntervalGrid n 0 = -1 := by simp

lemma uniformIntervalGrid_last {n : ℕ} (hn : 2 ≤ n) :
    uniformIntervalGrid n ⟨n - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [uniformIntervalGrid_apply, Fin.val_mk, Nat.cast_sub (by omega), Nat.cast_one,
    mul_div_cancel_right₀ _ hden]
  norm_num

lemma uniformIntervalGrid_mem_Icc {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    uniformIntervalGrid n j ∈ Set.Icc (-1 : ℝ) 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hj_le : (j : ℝ) ≤ (n : ℝ) - 1 := by
    have hj_r : (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_pred_of_lt j.isLt
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hj_r
  rw [uniformIntervalGrid_apply, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ 2 * (j : ℝ) / ((n : ℝ) - 1) := by positivity
    linarith
  · have hle : 2 * (j : ℝ) / ((n : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ hden_pos]; linarith
    linarith

end IntervalDefinitions

/-! ### 3. Abstract and Concrete Graph Laplacians -/

section GraphLaplacians

/-- Abstract graph Laplacian matrix `L_{i,i} = ∑_{l ≠ i} w_{i,l}` and `L_{i,j} = -w_{i,j}` for
`i ≠ j`, enforcing zero row sums (`L 1 = 0`). -/
def abstractGraphLaplacian {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ l ∈ Finset.univ.erase i, w i l else -w i j

lemma abstractGraphLaplacian_def {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    abstractGraphLaplacian w =
      Matrix.of (fun i j ↦ if i = j then ∑ l ∈ Finset.univ.erase i, w i l else -w i j) := rfl

@[simp, grind =]
lemma abstractGraphLaplacian_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (i : V) :
    abstractGraphLaplacian w i i = ∑ l ∈ Finset.univ.erase i, w i l := by
  simp [abstractGraphLaplacian]

@[simp, grind =]
lemma abstractGraphLaplacian_apply_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    abstractGraphLaplacian w i j = -w i j := by
  simp [abstractGraphLaplacian, hij]

/-- Action of `abstractGraphLaplacian w` on `u : V → ℝ`:
`(L u)_i = ∑_{j ≠ i} w_{i,j} (u_i - u_j)`. -/
lemma abstractGraphLaplacian_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (u : V → ℝ) (i : V) :
    (abstractGraphLaplacian w).mulVec u i = ∑ j ∈ Finset.univ.erase i, w i j * (u i - u j) := by
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    abstractGraphLaplacian_apply_diag, Finset.sum_mul]
  have hoff : ∑ j ∈ Finset.univ.erase i, abstractGraphLaplacian w i j * u j =
      ∑ j ∈ Finset.univ.erase i, -(w i j * u j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [abstractGraphLaplacian_apply_offDiag w (Finset.ne_of_mem_erase hj).symm, neg_mul]
  rw [hoff, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Constant vectors lie in the kernel of `abstractGraphLaplacian w`. -/
theorem abstractGraphLaplacian_const {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    (abstractGraphLaplacian w).mulVec (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i; simp [abstractGraphLaplacian_mulVec]

/-- Literal self-loop graph Laplacian matrix with diagonal `(1 / 2) ∑_{l ≠ i} w_{i,l}` and
off-diagonal `-w_{i,j}`, arising from solving `w_{i,i} = -∑_{j} w_{i,j}`. -/
def abstractGraphLaplacianSelfLoop {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l else -w i j

lemma abstractGraphLaplacianSelfLoop_def {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) :
    abstractGraphLaplacianSelfLoop w = Matrix.of (fun i j ↦
      if i = j then (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l else -w i j) := rfl

@[simp, grind =]
lemma abstractGraphLaplacianSelfLoop_apply_diag {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (i : V) :
    abstractGraphLaplacianSelfLoop w i i = (1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l := by
  simp [abstractGraphLaplacianSelfLoop]

@[simp, grind =]
lemma abstractGraphLaplacianSelfLoop_apply_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    abstractGraphLaplacianSelfLoop w i j = -w i j := by
  simp [abstractGraphLaplacianSelfLoop, hij]

/-- If `w` satisfies the literal full-sum identity `w i i = -∑ j, w i j`, then
`w i i = -(1 / 2) ∑_{l ≠ i} w i l` and `-[w_{i,j}]` equals `abstractGraphLaplacianSelfLoop w`. -/
theorem abstractGraphLaplacianSelfLoop_eq_neg_of_diag_eq {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → V → ℝ} (hdiag : ∀ i : V, w i i = -∑ j : V, w i j) :
    (∀ i : V, w i i = -(1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l) ∧
      Matrix.of (fun i j ↦ -w i j) = abstractGraphLaplacianSelfLoop w := by
  have hval : ∀ i : V, w i i = -(1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l := fun i ↦ by
    have hi := hdiag i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hi; linarith
  refine ⟨hval, ?_⟩
  ext i j; rw [Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rw [abstractGraphLaplacianSelfLoop_apply_diag, hval i]; ring
  · rw [abstractGraphLaplacianSelfLoop_apply_offDiag w hij]

/-- Equivalence characterizing `abstractGraphLaplacianSelfLoop w` via the unique
diagonal modification `w'` solving `w'_{i,i} = -∑_j w'_{i,j}`. -/
theorem abstractGraphLaplacianSelfLoop_equiv_iff {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) (L : Matrix V V ℝ) :
    (∃ wDiag : V → ℝ,
      let w' : V → V → ℝ := fun i j ↦ if i = j then wDiag i else w i j
      (∀ i : V, w' i i = -∑ j : V, w' i j) ∧ L = Matrix.of (fun i j ↦ -w' i j)) ↔
      L = abstractGraphLaplacianSelfLoop w := by
  constructor
  · rintro ⟨wDiag, hw_sum, rfl⟩
    let w' : V → V → ℝ := fun i j ↦ if i = j then wDiag i else w i j
    rw [(abstractGraphLaplacianSelfLoop_eq_neg_of_diag_eq hw_sum).2]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [abstractGraphLaplacianSelfLoop_apply_diag]; congr 1
      exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.ne_of_mem_erase hl).symm]
    · simp [hij]
  · intro hL
    refine ⟨fun i ↦ -(1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l, ?_, ?_⟩
    · intro i; dsimp only
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hsum : ∑ j ∈ Finset.univ.erase i, (if i = j then
          -(1 / 2 : ℝ) * ∑ l ∈ Finset.univ.erase i, w i l else w i j) =
          ∑ j ∈ Finset.univ.erase i, w i j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
      simp only [↓reduceIte, hsum]; ring
    · rw [hL]; ext i j; by_cases hij : i = j
      · subst hij; simp [abstractGraphLaplacianSelfLoop_apply_diag]
      · simp [hij]

/-- **Concrete counterexample to `L 1 = 0` under literal `w_{i,i} = -∑_j w_{i,j}`**:
for the symmetric two-vertex unit-weight matrix `w` with `w 0 1 = w 1 0 = 1` and
`w 0 0 = w 1 1 = 0`, `abstractGraphLaplacianSelfLoop w` maps the constant vector `1` to
`(-1 / 2, -1 / 2) ≠ 0`, whereas `abstractGraphLaplacian w` annihilates `1`. -/
theorem erratum_abstractGraphLaplacianSelfLoop_const_ne_zero :
    let w : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    (abstractGraphLaplacianSelfLoop w).mulVec (fun _ ↦ (1 : ℝ)) 0 = -1 / 2 ∧
      (abstractGraphLaplacianSelfLoop w).mulVec (fun _ ↦ (1 : ℝ)) ≠ 0 ∧
      (abstractGraphLaplacian w).mulVec (fun _ ↦ (1 : ℝ)) = 0 := by
  intro w
  have h0 : (abstractGraphLaplacianSelfLoop w).mulVec (fun _ ↦ (1 : ℝ)) 0 = -1 / 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, abstractGraphLaplacianSelfLoop_apply_diag,
      abstractGraphLaplacianSelfLoop_apply_offDiag w (by decide : (0 : Fin 2) ≠ 1),
      show (Finset.univ.erase (0 : Fin 2)) = ({1} : Finset (Fin 2)) by decide,
      Finset.sum_singleton]
    simp [w]
    norm_num
  refine ⟨h0, fun hne ↦ ?_, abstractGraphLaplacian_const w⟩
  have h0' : (abstractGraphLaplacianSelfLoop w).mulVec (fun _ ↦ (1 : ℝ)) 0 = 0 := by
    rw [hne]; rfl
  linarith

/-- The `ε`-neighborhood indices `{j : Fin n | dist x (S j) ≤ ε}`. -/
def graphNeighborFinset {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (x : X) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ dist x (S j) ≤ ε

lemma graphNeighborFinset_def {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (x : X) :
    (graphNeighborFinset S ε x : Set (Fin n)) = {j : Fin n | dist x (S j) ≤ ε} := by
  classical
  ext j; simp [graphNeighborFinset]

@[simp, grind =]
lemma mem_graphNeighborFinset_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {S : Fin n → X} {ε : ℝ} {x : X} {j : Fin n} :
    j ∈ graphNeighborFinset S ε x ↔ dist x (S j) ≤ ε := by
  classical
  simp [graphNeighborFinset]

/-- The loopless `ε`-neighborhood indices `{j : Fin n | S j ≠ x ∧ dist x (S j) ≤ ε}`. -/
def graphNeighborFinsetLoopless {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (x : X) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j ↦ S j ≠ x ∧ dist x (S j) ≤ ε

lemma graphNeighborFinsetLoopless_def {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (x : X) :
    (graphNeighborFinsetLoopless S ε x : Set (Fin n)) =
      {j : Fin n | S j ≠ x ∧ dist x (S j) ≤ ε} := by
  classical
  ext j; simp [graphNeighborFinsetLoopless]

@[simp, grind =]
lemma mem_graphNeighborFinsetLoopless_iff {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {S : Fin n → X} {ε : ℝ} {x : X} {j : Fin n} :
    j ∈ graphNeighborFinsetLoopless S ε x ↔ S j ≠ x ∧ dist x (S j) ≤ ε := by
  classical
  simp [graphNeighborFinsetLoopless]

lemma graphNeighborFinsetLoopless_subset {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (x : X) :
    graphNeighborFinsetLoopless S ε x ⊆ graphNeighborFinset S ε x := fun _ hj ↦
  mem_graphNeighborFinset_iff.mpr (mem_graphNeighborFinsetLoopless_iff.mp hj).2

lemma graphNeighborFinsetLoopless_eq_of_notMem_range {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {S : Fin n → X} {ε : ℝ} {x : X} (hx : x ∉ Set.range S) :
    graphNeighborFinsetLoopless S ε x = graphNeighborFinset S ε x := by
  ext j
  simp only [mem_graphNeighborFinsetLoopless_iff, mem_graphNeighborFinset_iff,
    and_iff_right_iff_imp]
  intro _ hEq; exact hx ⟨j, hEq⟩

private lemma option_neg_abstractGraphLaplacian_mulVec {X : Type*} {n : ℕ}
    (pt : Option (Fin n) → X) (w : Option (Fin n) → Option (Fin n) → ℝ) (f : X → ℝ) :
    -((abstractGraphLaplacian w).mulVec (f ∘ pt) none) =
      ∑ j : Fin n, w none (some j) * (f (pt (some j)) - f (pt none)) := by
  rw [abstractGraphLaplacian_mulVec]
  have herase : (Finset.univ.erase (none : Option (Fin n))) =
      Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    ext a; cases a <;> simp
  rw [herase, Finset.sum_map, Function.Embedding.coeFn_mk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply]; ring

/-- The `ε`-graph Laplacian `(#E_ε(x))⁻¹ ∑_{j ∈ E_ε(x)} (f(S j) - f(x))`, guarded by `0`. -/
def graphLaplacianEps {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if (graphNeighborFinset S ε x).Nonempty then
    ((graphNeighborFinset S ε x).card : ℝ)⁻¹ *
      ∑ j ∈ graphNeighborFinset S ε x, (f (S j) - f x)
  else 0

lemma graphLaplacianEps_def {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianEps S ε f x = if (graphNeighborFinset S ε x).Nonempty then
      ((graphNeighborFinset S ε x).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinset S ε x, (f (S j) - f x) else 0 := rfl

@[simp, grind =]
lemma graphLaplacianEps_apply {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianEps S ε f x =
      ((graphNeighborFinset S ε x).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinset S ε x, (f (S j) - f x) := by
  by_cases h : (graphNeighborFinset S ε x).Nonempty
  · simp [graphLaplacianEps, h]
  · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [graphLaplacianEps, h]

lemma graphLaplacianEps_const {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε c : ℝ) (x : X) : graphLaplacianEps S ε (fun _ ↦ c) x = 0 := by simp

lemma graphLaplacianEps_eq_zero_of_eq_empty {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {S : Fin n → X} {ε : ℝ} {f : X → ℝ} {x : X} (h : graphNeighborFinset S ε x = ∅) :
    graphLaplacianEps S ε f x = 0 := by simp [h]

/-- Connection between `graphLaplacianEps` and `abstractGraphLaplacian`. -/
theorem graphLaplacianEps_eq_neg_abstractGraphLaplacian {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    let pt : Option (Fin n) → X := fun o ↦ Option.elim o x S
    let w : Option (Fin n) → Option (Fin n) → ℝ := fun a b ↦
      if dist (pt a) (pt b) ≤ ε then ((graphNeighborFinset S ε (pt a)).card : ℝ)⁻¹ else 0
    graphLaplacianEps S ε f x = -((abstractGraphLaplacian w).mulVec (f ∘ pt) none) := by
  intro pt w
  have hs : graphNeighborFinset S ε x = Finset.univ.filter fun j ↦ dist x (S j) ≤ ε := by
    ext j; simp
  rw [option_neg_abstractGraphLaplacian_mulVec, graphLaplacianEps_apply, Finset.mul_sum, hs,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hs]
  by_cases h : dist x (S j) ≤ ε <;> simp [w, pt, h]

/-- The loopless `ε`-graph Laplacian, guarded by `0` when the loopless neighbor set is empty. -/
def graphLaplacianEpsLoopless {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if (graphNeighborFinsetLoopless S ε x).Nonempty then
    ((graphNeighborFinsetLoopless S ε x).card : ℝ)⁻¹ *
      ∑ j ∈ graphNeighborFinsetLoopless S ε x, (f (S j) - f x)
  else 0

lemma graphLaplacianEpsLoopless_def {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianEpsLoopless S ε f x = if (graphNeighborFinsetLoopless S ε x).Nonempty then
      ((graphNeighborFinsetLoopless S ε x).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinsetLoopless S ε x, (f (S j) - f x) else 0 := rfl

@[simp, grind =]
lemma graphLaplacianEpsLoopless_apply {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianEpsLoopless S ε f x =
      ((graphNeighborFinsetLoopless S ε x).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinsetLoopless S ε x, (f (S j) - f x) := by
  by_cases h : (graphNeighborFinsetLoopless S ε x).Nonempty
  · simp [graphLaplacianEpsLoopless, h]
  · rw [Finset.not_nonempty_iff_eq_empty] at h; simp [graphLaplacianEpsLoopless, h]

lemma graphLaplacianEpsLoopless_const {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (ε c : ℝ) (x : X) :
    graphLaplacianEpsLoopless S ε (fun _ ↦ c) x = 0 := by simp

lemma graphLaplacianEpsLoopless_eq_zero_of_eq_empty {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    {S : Fin n → X} {ε : ℝ} {f : X → ℝ} {x : X} (h : graphNeighborFinsetLoopless S ε x = ∅) :
    graphLaplacianEpsLoopless S ε f x = 0 := by simp [h]

/-- Connection between `graphLaplacianEpsLoopless` and `abstractGraphLaplacian`. -/
theorem graphLaplacianEpsLoopless_eq_neg_abstractGraphLaplacian
    {X : Type*} [PseudoMetricSpace X] {n : ℕ} (S : Fin n → X) (ε : ℝ) (f : X → ℝ) (x : X) :
    let pt : Option (Fin n) → X := fun o ↦ Option.elim o x S
    let w : Option (Fin n) → Option (Fin n) → ℝ := fun a b ↦ by
      classical
      exact if pt b ≠ pt a ∧ dist (pt a) (pt b) ≤ ε then
        ((graphNeighborFinsetLoopless S ε (pt a)).card : ℝ)⁻¹ else 0
    graphLaplacianEpsLoopless S ε f x = -((abstractGraphLaplacian w).mulVec (f ∘ pt) none) := by
  classical
  intro pt w
  have hs : graphNeighborFinsetLoopless S ε x =
      Finset.univ.filter fun j ↦ S j ≠ x ∧ dist x (S j) ≤ ε := by
    ext j; simp
  rw [option_neg_abstractGraphLaplacian_mulVec, graphLaplacianEpsLoopless_apply, Finset.mul_sum, hs,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hs]
  by_cases h : S j ≠ x ∧ dist x (S j) ≤ ε <;> simp [w, pt, h]

/-- Kernel graph Laplacian `(∑ l, K x (S l))⁻¹ ∑ j, K x (S j) (f (S j) - f x)`, guarded by `0`
when the kernel sum vanishes. -/
def graphLaplacianKernel {X : Type*} {n : ℕ}
    (S : Fin n → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  if ∑ l : Fin n, K x (S l) = 0 then 0
  else (∑ l : Fin n, K x (S l))⁻¹ * ∑ j : Fin n, K x (S j) * (f (S j) - f x)

lemma graphLaplacianKernel_def {X : Type*} {n : ℕ}
    (S : Fin n → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianKernel S K f x = if ∑ l : Fin n, K x (S l) = 0 then 0
      else (∑ l : Fin n, K x (S l))⁻¹ * ∑ j : Fin n, K x (S j) * (f (S j) - f x) := rfl

@[simp, grind =]
lemma graphLaplacianKernel_apply {X : Type*} {n : ℕ}
    (S : Fin n → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianKernel S K f x =
      (∑ l : Fin n, K x (S l))⁻¹ * ∑ j : Fin n, K x (S j) * (f (S j) - f x) := by
  by_cases h : ∑ l : Fin n, K x (S l) = 0 <;> simp [graphLaplacianKernel, h]

lemma graphLaplacianKernel_const {X : Type*} {n : ℕ}
    (S : Fin n → X) (K : X → X → ℝ) (c : ℝ) (x : X) :
    graphLaplacianKernel S K (fun _ ↦ c) x = 0 := by simp

lemma graphLaplacianKernel_eq_zero_of_sum_eq_zero {X : Type*} {n : ℕ}
    {S : Fin n → X} {K : X → X → ℝ} {f : X → ℝ} {x : X} (h : ∑ l : Fin n, K x (S l) = 0) :
    graphLaplacianKernel S K f x = 0 := by simp [h]

/-- Connection between `graphLaplacianKernel` and `abstractGraphLaplacian`. -/
theorem graphLaplacianKernel_eq_neg_abstractGraphLaplacian {X : Type*} {n : ℕ}
    (S : Fin n → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) :
    let pt : Option (Fin n) → X := fun o ↦ Option.elim o x S
    let w : Option (Fin n) → Option (Fin n) → ℝ := fun a b ↦
      (∑ l : Fin n, K (pt a) (S l))⁻¹ * K (pt a) (pt b)
    graphLaplacianKernel S K f x = -((abstractGraphLaplacian w).mulVec (f ∘ pt) none) := by
  intro pt w
  rw [option_neg_abstractGraphLaplacian_mulVec, graphLaplacianKernel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [w, pt, Option.elim_none, Option.elim_some]; ring

/-- Metric-kernel graph Laplacian `L_{K, ε, n}` defined via `K_ε(a, b) = k(ε⁻¹ d(a, b))`. -/
def graphLaplacianMetricKernel {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) : ℝ :=
  graphLaplacianKernel S (fun a b ↦ k (ε⁻¹ * dist a b)) f x

lemma graphLaplacianMetricKernel_def {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianMetricKernel S k ε f x =
      graphLaplacianKernel S (fun a b ↦ k (ε⁻¹ * dist a b)) f x := rfl

@[simp, grind =]
lemma graphLaplacianMetricKernel_apply {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) :
    graphLaplacianMetricKernel S k ε f x =
      (∑ l : Fin n, k (ε⁻¹ * dist x (S l)))⁻¹ *
        ∑ j : Fin n, k (ε⁻¹ * dist x (S j)) * (f (S j) - f x) :=
  graphLaplacianKernel_apply S (fun a b ↦ k (ε⁻¹ * dist a b)) f x

lemma graphLaplacianMetricKernel_const {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (k : ℝ → ℝ) (ε c : ℝ) (x : X) :
    graphLaplacianMetricKernel S k ε (fun _ ↦ c) x = 0 := by simp

/-- Connection between `graphLaplacianMetricKernel` and `abstractGraphLaplacian`. -/
theorem graphLaplacianMetricKernel_eq_neg_abstractGraphLaplacian
    {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) :
    let pt : Option (Fin n) → X := fun o ↦ Option.elim o x S
    let w : Option (Fin n) → Option (Fin n) → ℝ := fun a b ↦
      (∑ l : Fin n, k (ε⁻¹ * dist (pt a) (S l)))⁻¹ * k (ε⁻¹ * dist (pt a) (pt b))
    graphLaplacianMetricKernel S k ε f x = -((abstractGraphLaplacian w).mulVec (f ∘ pt) none) :=
  graphLaplacianKernel_eq_neg_abstractGraphLaplacian S (fun a b ↦ k (ε⁻¹ * dist a b)) f x

end GraphLaplacians

/-! ### 4. Random Graph Laplacians and Empirical Differential Operators -/

section RandomOperators

/-- Random `ε`-graph Laplacian `L_{ε,n}(ω) f(x)` for a random sample `S : Fin n → Ω → X`. -/
def randomGraphLaplacianEps {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (ε : ℝ) (f : X → ℝ) (x : X) (ω : Ω) : ℝ :=
  graphLaplacianEps (fun j ↦ S j ω) ε f x

lemma randomGraphLaplacianEps_def {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (ε : ℝ) (f : X → ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianEps S ε f x ω = graphLaplacianEps (fun j ↦ S j ω) ε f x := rfl

@[simp, grind =]
lemma randomGraphLaplacianEps_apply {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (ε : ℝ) (f : X → ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianEps S ε f x ω =
      ((graphNeighborFinset (fun j ↦ S j ω) ε x).card : ℝ)⁻¹ *
        ∑ j ∈ graphNeighborFinset (fun j ↦ S j ω) ε x, (f (S j ω) - f x) :=
  graphLaplacianEps_apply (fun j ↦ S j ω) ε f x

lemma randomGraphLaplacianEps_const {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (ε c : ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianEps S ε (fun _ ↦ c) x ω = 0 := by simp

/-- Random kernel graph Laplacian `L_{K,n}(ω) f(x)` for a random sample `S : Fin n → Ω → X`. -/
def randomGraphLaplacianKernel {Ω X : Type*} {n : ℕ}
    (S : Fin n → Ω → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) (ω : Ω) : ℝ :=
  graphLaplacianKernel (fun j ↦ S j ω) K f x

lemma randomGraphLaplacianKernel_def {Ω X : Type*} {n : ℕ}
    (S : Fin n → Ω → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianKernel S K f x ω =
      graphLaplacianKernel (fun j ↦ S j ω) K f x := rfl

@[simp, grind =]
lemma randomGraphLaplacianKernel_apply {Ω X : Type*} {n : ℕ}
    (S : Fin n → Ω → X) (K : X → X → ℝ) (f : X → ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianKernel S K f x ω =
      (∑ l : Fin n, K x (S l ω))⁻¹ * ∑ j : Fin n, K x (S j ω) * (f (S j ω) - f x) :=
  graphLaplacianKernel_apply (fun j ↦ S j ω) K f x

lemma randomGraphLaplacianKernel_const {Ω X : Type*} {n : ℕ}
    (S : Fin n → Ω → X) (K : X → X → ℝ) (c : ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianKernel S K (fun _ ↦ c) x ω = 0 := by simp

/-- Random metric-kernel graph Laplacian `L_{K,ε,n}(ω) f(x)`. -/
def randomGraphLaplacianMetricKernel {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) (ω : Ω) : ℝ :=
  graphLaplacianMetricKernel (fun j ↦ S j ω) k ε f x

lemma randomGraphLaplacianMetricKernel_def {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianMetricKernel S k ε f x ω =
      graphLaplacianMetricKernel (fun j ↦ S j ω) k ε f x := rfl

@[simp, grind =]
lemma randomGraphLaplacianMetricKernel_apply {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (k : ℝ → ℝ) (ε : ℝ) (f : X → ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianMetricKernel S k ε f x ω =
      (∑ l : Fin n, k (ε⁻¹ * dist x (S l ω)))⁻¹ *
        ∑ j : Fin n, k (ε⁻¹ * dist x (S j ω)) * (f (S j ω) - f x) :=
  graphLaplacianMetricKernel_apply (fun j ↦ S j ω) k ε f x

lemma randomGraphLaplacianMetricKernel_const {Ω X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (S : Fin n → Ω → X) (k : ℝ → ℝ) (ε c : ℝ) (x : X) (ω : Ω) :
    randomGraphLaplacianMetricKernel S k ε (fun _ ↦ c) x ω = 0 := by simp

/-- Simplified approximate random graph Laplacian
`(ε n)⁻¹ ∑_{j=1}^n 1_{B(x, ε)}(X_j(ω)) (f(X_j(ω)) - f(x))` on `ℝ`. -/
def intervalApproxRandomLap {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  (ε * (n : ℝ))⁻¹ * ∑ j : Fin n, (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω)

lemma intervalApproxRandomLap_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) (ω : Ω) :
    intervalApproxRandomLap X ε f x ω =
      (ε * (n : ℝ))⁻¹ * ∑ j : Fin n, (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω) :=
  rfl

@[simp, grind =]
lemma intervalApproxRandomLap_apply {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) (ω : Ω) :
    intervalApproxRandomLap X ε f x ω =
      (ε * (n : ℝ))⁻¹ * ∑ j : Fin n, (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω) :=
  rfl

lemma intervalApproxRandomLap_const {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ)
    (ε c x : ℝ) (ω : Ω) :
    intervalApproxRandomLap X ε (fun _ ↦ c) x ω = 0 := by simp

/-- Empirical difference operator
`D_{ε,n} f(p) = (n ε^{d+2})⁻¹ ∑_{j=1}^n K(ε⁻¹ • (p - X_j(ω))) (f(X_j(ω)) - f(p))`. -/
def empiricalDiffOp {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (d : ℕ) (K : E → ℝ) (X : Fin n → Ω → E) (ε : ℝ) (f : E → ℝ) (p : E) (ω : Ω) : ℝ :=
  ((n : ℝ) * ε ^ (d + 2))⁻¹ * ∑ j : Fin n, K (ε⁻¹ • (p - X j ω)) * (f (X j ω) - f p)

lemma empiricalDiffOp_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (d : ℕ) (K : E → ℝ) (X : Fin n → Ω → E) (ε : ℝ) (f : E → ℝ) (p : E) (ω : Ω) :
    empiricalDiffOp d K X ε f p ω =
      ((n : ℝ) * ε ^ (d + 2))⁻¹ * ∑ j : Fin n, K (ε⁻¹ • (p - X j ω)) * (f (X j ω) - f p) := rfl

@[simp, grind =]
lemma empiricalDiffOp_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (d : ℕ) (K : E → ℝ) (X : Fin n → Ω → E) (ε : ℝ) (f : E → ℝ) (p : E) (ω : Ω) :
    empiricalDiffOp d K X ε f p ω =
      ((n : ℝ) * ε ^ (d + 2))⁻¹ * ∑ j : Fin n, K (ε⁻¹ • (p - X j ω)) * (f (X j ω) - f p) := rfl

lemma empiricalDiffOp_const {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (d : ℕ) (K : E → ℝ) (X : Fin n → Ω → E) (ε c : ℝ) (p : E) (ω : Ω) :
    empiricalDiffOp d K X ε (fun _ ↦ c) p ω = 0 := by simp

/-- Mean empirical difference operator
`D_ε f(p) = (ε^{d+2})⁻¹ ∫ K(ε⁻¹ • (p - X(ω))) (f(X(ω)) - f(p)) dP(ω)`. -/
def meanEmpiricalDiffOp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : MeasureTheory.Measure Ω) (d : ℕ) (K : E → ℝ) (X : Ω → E) (ε : ℝ)
    (f : E → ℝ) (p : E) : ℝ :=
  (ε ^ (d + 2))⁻¹ * ∫ ω, K (ε⁻¹ • (p - X ω)) * (f (X ω) - f p) ∂P

lemma meanEmpiricalDiffOp_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : MeasureTheory.Measure Ω) (d : ℕ) (K : E → ℝ) (X : Ω → E) (ε : ℝ)
    (f : E → ℝ) (p : E) :
    meanEmpiricalDiffOp P d K X ε f p =
      (ε ^ (d + 2))⁻¹ * ∫ ω, K (ε⁻¹ • (p - X ω)) * (f (X ω) - f p) ∂P := rfl

@[simp, grind =]
lemma meanEmpiricalDiffOp_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : MeasureTheory.Measure Ω) (d : ℕ) (K : E → ℝ) (X : Ω → E) (ε : ℝ)
    (f : E → ℝ) (p : E) :
    meanEmpiricalDiffOp P d K X ε f p =
      (ε ^ (d + 2))⁻¹ * ∫ ω, K (ε⁻¹ • (p - X ω)) * (f (X ω) - f p) ∂P := rfl

lemma meanEmpiricalDiffOp_const {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : MeasureTheory.Measure Ω) (d : ℕ) (K : E → ℝ) (X : Ω → E)
    (ε c : ℝ) (p : E) :
    meanEmpiricalDiffOp P d K X ε (fun _ ↦ c) p = 0 := by simp

/-- Unbiasedness of `empiricalDiffOp` under integrability and identical
expectations across `j : Fin n`. -/
theorem integral_empiricalDiffOp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} [NeZero n] (P : MeasureTheory.Measure Ω) (d : ℕ) (K : E → ℝ)
    (X : Fin n → Ω → E) (ε : ℝ) (f : E → ℝ) (p : E)
    (hint : ∀ j : Fin n, MeasureTheory.Integrable
      (fun ω ↦ K (ε⁻¹ • (p - X j ω)) * (f (X j ω) - f p)) P)
    (heq : ∀ j : Fin n,
      (∫ ω, K (ε⁻¹ • (p - X j ω)) * (f (X j ω) - f p) ∂P) =
        ∫ ω, K (ε⁻¹ • (p - X 0 ω)) * (f (X 0 ω) - f p) ∂P) :
    ∫ ω, empiricalDiffOp d K X ε f p ω ∂P = meanEmpiricalDiffOp P d K (X 0) ε f p := by
  simp_rw [empiricalDiffOp_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hint j)]
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [meanEmpiricalDiffOp_apply, mul_inv]
  have hrearr : (n : ℝ)⁻¹ * (ε ^ (d + 2))⁻¹ *
      ((n : ℝ) * ∫ ω, K (ε⁻¹ • (p - X 0 ω)) * (f (X 0 ω) - f p) ∂P) =
      (ε ^ (d + 2))⁻¹ * ((n : ℝ)⁻¹ * (n : ℝ) *
        ∫ ω, K (ε⁻¹ • (p - X 0 ω)) * (f (X 0 ω) - f p) ∂P) := by ring
  rw [hrearr, inv_mul_cancel₀ hn, one_mul]

end RandomOperators

/-! ### 5. Sierpiński Gasket and Cellular Semimetric -/

section SierpinskiGasket

open Dynamics Metric Set
open scoped NNReal Topology

/-- Vertices of the standard unit equilateral triangle in `ℝ²`:
`p₀ = (0, 0)`, `p₁ = (1, 0)`, `p₂ = (1/2, √3/2)`. -/
def sierpinskiVertex : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[0, 0]
  | 1 => !₂[1, 0]
  | 2 => !₂[1 / 2, Real.sqrt 3 / 2]

lemma sierpinskiVertex_def :
    sierpinskiVertex = fun i : Fin 3 ↦ match i with
      | 0 => !₂[0, 0]
      | 1 => !₂[1, 0]
      | 2 => !₂[1 / 2, Real.sqrt 3 / 2] := by funext i; fin_cases i <;> rfl

@[simp, grind =] lemma sierpinskiVertex_zero : sierpinskiVertex 0 = !₂[0, 0] := rfl
@[simp, grind =] lemma sierpinskiVertex_one : sierpinskiVertex 1 = !₂[1, 0] := rfl
@[simp, grind =] lemma sierpinskiVertex_two : sierpinskiVertex 2 = !₂[1 / 2, Real.sqrt 3 / 2] := rfl

/-- Any two distinct vertices of `sierpinskiVertex` lie at Euclidean distance `1`. -/
theorem dist_sierpinskiVertex {i j : Fin 3} (hij : i ≠ j) :
    dist (sierpinskiVertex i) (sierpinskiVertex j) = 1 := by
  have hsq : ∀ a b : Fin 3, a ≠ b → dist (sierpinskiVertex a) (sierpinskiVertex b) ^ 2 = 1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first
      | exact (hab rfl).elim
      | norm_num [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, sierpinskiVertex, Real.dist_eq,
          sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← Real.sqrt_sq dist_nonneg, hsq i j hij, Real.sqrt_one]

/-- Iterated function system `F_j(x) = (1/2) (x - p_j) + p_j` generating the Sierpiński gasket. -/
def sierpinskiGasketIFS (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (x - sierpinskiVertex j) + sierpinskiVertex j

lemma sierpinskiGasketIFS_def :
    sierpinskiGasketIFS = fun (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) ↦
      (1 / 2 : ℝ) • (x - sierpinskiVertex j) + sierpinskiVertex j := rfl

@[simp, grind =]
lemma sierpinskiGasketIFS_apply (j : Fin 3) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiGasketIFS j x = (1 / 2 : ℝ) • (x - sierpinskiVertex j) + sierpinskiVertex j := rfl

lemma sierpinskiGasketIFS_self (j : Fin 3) :
    sierpinskiGasketIFS j (sierpinskiVertex j) = sierpinskiVertex j := by simp

lemma dist_sierpinskiGasketIFS (j : Fin 3) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist (sierpinskiGasketIFS j x) (sierpinskiGasketIFS j y) = (1 / 2 : ℝ) * dist x y := by
  have hsub : sierpinskiGasketIFS j x - sierpinskiGasketIFS j y = (1 / 2 : ℝ) • (x - y) := by
    simp only [sierpinskiGasketIFS_apply]; module
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- `sierpinskiGasketIFS` is a hyperbolic IFS with contraction factor `1 / 2`. -/
theorem isHyperbolicIFSWith_sierpinskiGasketIFS :
    IsHyperbolicIFSWith (1 / 2) sierpinskiGasketIFS := by
  refine isHyperbolicIFSWith_of_dist_le (by norm_num) (by norm_num) fun j x y ↦ ?_
  push_cast; rw [dist_sierpinskiGasketIFS]

/-- The Sierpiński gasket `SG ⊆ ℝ²`, the compact attractor of `sierpinskiGasketIFS`. -/
def sierpinskiGasket : Set (EuclideanSpace ℝ (Fin 2)) :=
  (isHyperbolicIFSWith_sierpinskiGasketIFS.attractor : Set (EuclideanSpace ℝ (Fin 2)))

lemma sierpinskiGasket_def :
    sierpinskiGasket =
      (isHyperbolicIFSWith_sierpinskiGasketIFS.attractor : Set (EuclideanSpace ℝ (Fin 2))) := rfl

lemma isCompact_sierpinskiGasket : IsCompact sierpinskiGasket :=
  isHyperbolicIFSWith_sierpinskiGasketIFS.attractor.isCompact

lemma isClosed_sierpinskiGasket : IsClosed sierpinskiGasket := isCompact_sierpinskiGasket.isClosed

lemma nonempty_sierpinskiGasket : sierpinskiGasket.Nonempty :=
  isHyperbolicIFSWith_sierpinskiGasketIFS.attractor.nonempty

/-- Self-similarity of the Sierpiński gasket: `⋃ j, F_j(SG) = SG`. -/
theorem iUnion_image_sierpinskiGasket :
    (⋃ j : Fin 3, sierpinskiGasketIFS j '' sierpinskiGasket) = sierpinskiGasket := by
  rw [sierpinskiGasket_def, isHyperbolicIFSWith_sierpinskiGasketIFS.attractor_eq]
  exact iUnion_image_attractor isHyperbolicIFSWith_sierpinskiGasketIFS.isHyperbolicIFS

lemma image_sierpinskiGasket_subset (j : Fin 3) :
    sierpinskiGasketIFS j '' sierpinskiGasket ⊆ sierpinskiGasket :=
  (subset_iUnion (fun i ↦ sierpinskiGasketIFS i '' sierpinskiGasket) j).trans
    iUnion_image_sierpinskiGasket.subset

/-- Every triangle vertex `sierpinskiVertex j` belongs to `sierpinskiGasket`. -/
theorem sierpinskiVertex_mem_sierpinskiGasket (j : Fin 3) :
    sierpinskiVertex j ∈ sierpinskiGasket := by
  obtain ⟨y, hy⟩ := nonempty_sierpinskiGasket
  have hmem : ∀ n : ℕ, (sierpinskiGasketIFS j)^[n] y ∈ sierpinskiGasket := fun n ↦ by
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [Function.iterate_succ_apply']; exact image_sierpinskiGasket_subset j ⟨_, ih, rfl⟩
  have hcontr := isHyperbolicIFSWith_sierpinskiGasketIFS.contractingWith j
  have htend := hcontr.tendsto_iterate_fixedPoint y
  rw [(hcontr.fixedPoint_unique (sierpinskiGasketIFS_self j)).symm] at htend
  exact isClosed_sierpinskiGasket.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Cellular semimetric on the Sierpiński gasket:
`d_cell(x, y) = inf { 2⁻ᵐ | x and y lie in intersecting m-cells of SG }`. -/
def cellularSemimetric (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {r : ℝ | ∃ m : ℕ, ∃ w₁ ∈ wordsOfLength (Fin 3) m, ∃ w₂ ∈ wordsOfLength (Fin 3) m,
    x ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∧
    y ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₂ ∧
    (ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∩
      ifsCell sierpinskiGasketIFS sierpinskiGasket w₂).Nonempty ∧
    r = (2 : ℝ)⁻¹ ^ m}

lemma cellularSemimetric_def (x y : EuclideanSpace ℝ (Fin 2)) :
    cellularSemimetric x y =
      sInf {r : ℝ | ∃ m : ℕ, ∃ w₁ ∈ wordsOfLength (Fin 3) m, ∃ w₂ ∈ wordsOfLength (Fin 3) m,
        x ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∧
        y ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₂ ∧
        (ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∩
          ifsCell sierpinskiGasketIFS sierpinskiGasket w₂).Nonempty ∧
        r = (2 : ℝ)⁻¹ ^ m} := rfl

private lemma cellularSemimetric_eq_zero_of_notMem {x y : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ (x ∈ sierpinskiGasket ∧ y ∈ sierpinskiGasket)) : cellularSemimetric x y = 0 := by
  rw [cellularSemimetric_def]
  have hempty :
      {r : ℝ | ∃ m : ℕ, ∃ w₁ ∈ wordsOfLength (Fin 3) m, ∃ w₂ ∈ wordsOfLength (Fin 3) m,
        x ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∧
        y ∈ ifsCell sierpinskiGasketIFS sierpinskiGasket w₂ ∧
        (ifsCell sierpinskiGasketIFS sierpinskiGasket w₁ ∩
          ifsCell sierpinskiGasketIFS sierpinskiGasket w₂).Nonempty ∧
        r = (2 : ℝ)⁻¹ ^ m} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨m, w₁, _, w₂, _, hxw, hyw, _⟩
    exact h ⟨ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset w₁ hxw,
      ifsCell_subset_of_mapsTo image_sierpinskiGasket_subset w₂ hyw⟩
  rw [hempty, Real.sInf_empty]

/-- Nonnegativity of `cellularSemimetric`. -/
theorem cellularSemimetric_nonneg (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cellularSemimetric x y := by
  rw [cellularSemimetric_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ by positivity

/-- Symmetry of `cellularSemimetric`. -/
theorem cellularSemimetric_symm (x y : EuclideanSpace ℝ (Fin 2)) :
    cellularSemimetric x y = cellularSemimetric y x := by
  rw [cellularSemimetric_def, cellularSemimetric_def]
  congr 1; ext r; constructor
  · rintro ⟨m, w₁, hw₁, w₂, hw₂, hx, hy, hinter, rfl⟩
    exact ⟨m, w₂, hw₂, w₁, hw₁, hy, hx, Set.inter_comm _ _ ▸ hinter, rfl⟩
  · rintro ⟨m, w₁, hw₁, w₂, hw₂, hy, hx, hinter, rfl⟩
    exact ⟨m, w₂, hw₂, w₁, hw₁, hx, hy, Set.inter_comm _ _ ▸ hinter, rfl⟩

/-- `cellularSemimetric` vanishes on the diagonal `x = y`. -/
theorem cellularSemimetric_self (x : EuclideanSpace ℝ (Fin 2)) :
    cellularSemimetric x x = 0 := by
  by_cases hx : x ∈ sierpinskiGasket
  · rw [cellularSemimetric_def]
    refine le_antisymm ?_ (Real.sInf_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ by positivity)
    have htend : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine ge_of_tendsto' htend fun m ↦ ?_
    have hcov := attractor_eq_iUnion_ifsCell iUnion_image_sierpinskiGasket.symm m
    rcases mem_iUnion₂.mp (hcov ▸ hx) with ⟨w, hw, hxw⟩
    exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ by positivity⟩
      ⟨m, w, hw, w, hw, hxw, hxw, ⟨x, hxw, hxw⟩, rfl⟩
  · exact cellularSemimetric_eq_zero_of_notMem fun h ↦ hx h.1

/-- `cellularSemimetric x y ≤ 1` for all `x, y ∈ ℝ²`. -/
theorem cellularSemimetric_le_one (x y : EuclideanSpace ℝ (Fin 2)) :
    cellularSemimetric x y ≤ 1 := by
  by_cases hxy : x ∈ sierpinskiGasket ∧ y ∈ sierpinskiGasket
  · rw [cellularSemimetric_def]
    refine csInf_le ⟨0, fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ by positivity⟩ ?_
    refine ⟨0, [], mem_wordsOfLength_iff.mpr rfl, [], mem_wordsOfLength_iff.mpr rfl,
      ?_, ?_, ?_, by norm_num⟩
    · simpa [ifsCell_nil] using hxy.1
    · simpa [ifsCell_nil] using hxy.2
    · simpa [ifsCell_nil] using nonempty_sierpinskiGasket
  · rw [cellularSemimetric_eq_zero_of_notMem hxy]; norm_num

end SierpinskiGasket

end Papers.arxiv_2406_19510

end
