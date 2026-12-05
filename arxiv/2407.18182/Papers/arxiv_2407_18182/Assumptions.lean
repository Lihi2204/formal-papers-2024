module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Problem Carriers and Regularity Assumptions for Uncertain Affine-Control ODEs

Canonical Hilbert-space and Euclidean carriers, $L^\infty(0, 1; \mathbb{R}^m)$-balls inside
$L^2(0, 1; \mathbb{R}^m)$, parameterized affine-control Carathéodory ODEs, regularity and
invariance assumptions of Melnikov and Milz (`arXiv:2407.18182v2`, Sections 1–3), properness,
lower semicontinuity, and convexity of the sparsity control regularizer, joint Lipschitz and
linear-growth bounds for the right-hand side (with open-neighborhood repair and counterexample),
global Lipschitz tube construction via Grönwall's inequality, and nontrivial witnesses, formalized
under standard Lean axioms.

## Main declarations

- Spaces & $L^\infty$-balls: `ControlSpace`, `StateSpace`, `ControlMatrix`, `lInftyOpenBall`,
  `lInftyClosedBall`, `convex_lInftyOpenBall`, `convex_lInftyClosedBall`,
  `isClosed_lInftyClosedBall`, `norm_le_of_mem_lInftyClosedBall`,
  `diam_le_of_subset_lInftyClosedBall`, `dense_radial_lInftyOpenBall`,
  `dense_span_radial_lInftyOpenBall`.
- ODE & regularizers: `affineControlRHS`, `IsStateSolution`,
  `isStateSolution_iff_absolutelyContinuousOnInterval`, `IsBoundedControlRegularizer`,
  `sparsityRegularizer`, `isBoundedControlRegularizer_sparsityRegularizer`,
  `isProperPotential_sparsityRegularizer`, `lowerSemicontinuous_sparsityRegularizer`,
  `convexOn_lInftyClosedBall_mul_integral_norm`.
- Tube & dynamical regularity: `HasInvariantCompactTube`, `mem_of_continuousOn_of_ae_mem_Icc`,
  `HasInvariantCompactTube.exists_initial_bound`, `HasDynamicalCostRegularity`,
  `rhsLipschitzConst`, `lt_rhsLipschitzConst`, `lipschitzOnWith_affineControlRHS`,
  `lipschitzOnWith_fderiv_affineControlRHS`,
  `exists_open_nhds_lipschitzOnWith_affineControlRHS_add`, `norm_affineControlRHS_le`,
  `norm_fderiv_affineControlRHS_le`, `hasInvariantCompactTube_of_global_lipschitz`.
- Witnesses & counterexample: `exists_isBoundedControlRegularizer_witness`,
  `exists_not_isBoundedControlRegularizer_witness`, `exists_hasInvariantCompactTube_witness`,
  `exists_not_hasInvariantCompactTube_witness`, `exists_hasDynamicalCostRegularity_witness`,
  `exists_not_hasDynamicalCostRegularity_witness`,
  `not_exists_open_nhds_lipschitzOnWith_rhsLipschitzConst`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`):
`\label{sec:introduction}`, and Section 3 concluding remark.

## Formalization Notes

In `arXiv:2407.18182v2` (Section 3, lines 577–586), the prose states that $f(\cdot,\cdot,\xi)$ and
$D_x f(\cdot,\cdot,\xi)$ are $L_f'$-Lipschitz on $\tilde X_0 \times \{u : \|u\|_2 \le 2 r_\psi\}$
for an open neighborhood $\tilde X_0 \supset X_0$, whereas $\|f_1(x,\xi)\|_2 \le L_f$ and
$\|D_x f_1(x,\xi)\|_2 \le L_f$ are assumed only on $X_0$: exact $L_f'$ holds on $X_0$, $(L_f' +
\varepsilon)$ holds on an open neighborhood for every $\varepsilon > 0$, and exact $L_f'$ on open
neighborhoods fails in general (`not_exists_open_nhds_lipschitzOnWith_rhsLipschitzConst`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Canonical Control & State Spaces and $L^\infty$-Balls in $L^2(0, 1; \mathbb{R}^m)$ -/

/-- The Hilbert control space $L^2(0, 1; \mathbb{R}^m)$ equipped with Lebesgue measure restricted
to $(0, 1)$ and the Euclidean norm on $\mathbb{R}^m$. -/
noncomputable abbrev ControlSpace (m : ℕ) :=
  MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- The Euclidean state space $\mathbb{R}^n$ equipped with the $\ell_2$ norm. -/
abbrev StateSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Space of control matrices $\mathbb{R}^{n \times m}$ represented as continuous linear operators
$\mathbb{R}^m \to \mathbb{R}^n$ equipped with the spectral/operator norm. -/
abbrev ControlMatrix (n m : ℕ) := EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)

section LInftyBalls

private lemma volume_restrict_Ioo_univ : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1 := by
  rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num

private instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨volume_restrict_Ioo_univ⟩

private lemma restrict_Ioo_eq_restrict_Icc :
    volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- Open $L^\infty(0, 1; \mathbb{R}^m)$-ball of radius `r` inside `ControlSpace m`, defined via
`eLpNorm · ⊤ < ENNReal.ofReal r` (automatically empty when `r ≤ 0`). -/
def lInftyOpenBall (m : ℕ) (r : ℝ) : Set (ControlSpace m) := {u : ControlSpace m |
  MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) < ENNReal.ofReal r}
theorem lInftyOpenBall_def (m : ℕ) (r : ℝ) : lInftyOpenBall m r = {u : ControlSpace m |
    MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) <
      ENNReal.ofReal r} := rfl
@[simp, grind =]
theorem mem_lInftyOpenBall_iff {m : ℕ} {r : ℝ} {u : ControlSpace m} : u ∈ lInftyOpenBall m r ↔
    MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) <
      ENNReal.ofReal r := Iff.rfl

/-- Closed $L^\infty(0, 1; \mathbb{R}^m)$-ball of radius `r` inside `ControlSpace m`, guarded by
`0 ≤ r` so that negative radii yield the empty set rather than `{0}`. -/
def lInftyClosedBall (m : ℕ) (r : ℝ) : Set (ControlSpace m) := {u : ControlSpace m |
  0 ≤ r ∧ MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
    ENNReal.ofReal r}
theorem lInftyClosedBall_def (m : ℕ) (r : ℝ) : lInftyClosedBall m r = {u : ControlSpace m |
    0 ≤ r ∧ MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal r} := rfl
@[simp, grind =]
theorem mem_lInftyClosedBall_iff {m : ℕ} {r : ℝ} {u : ControlSpace m} : u ∈ lInftyClosedBall m r ↔
    0 ≤ r ∧ MeasureTheory.eLpNorm u ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal r := Iff.rfl

/-- Membership in `lInftyOpenBall m r` forces `0 < r`. -/
theorem pos_of_mem_lInftyOpenBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyOpenBall m r) : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hu)
/-- Membership in `lInftyClosedBall m r` forces `0 ≤ r`. -/
theorem nonneg_of_mem_lInftyClosedBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyClosedBall m r) : 0 ≤ r := hu.1
/-- Zero belongs to `lInftyOpenBall m r` whenever `0 < r`. -/
theorem zero_mem_lInftyOpenBall {m : ℕ} {r : ℝ} (hr : 0 < r) :
    (0 : ControlSpace m) ∈ lInftyOpenBall m r := by
  rw [mem_lInftyOpenBall_iff, eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
  exact ENNReal.ofReal_pos.mpr hr
/-- Zero belongs to `lInftyClosedBall m r` whenever `0 ≤ r`. -/
theorem zero_mem_lInftyClosedBall {m : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    (0 : ControlSpace m) ∈ lInftyClosedBall m r := by
  rw [mem_lInftyClosedBall_iff, eLpNorm_congr_ae (Lp.coeFn_zero _ _ _), eLpNorm_zero]
  exact ⟨hr, zero_le⟩
/-- Every open $L^\infty$-ball is contained in the closed $L^\infty$-ball of the same radius. -/
theorem lInftyOpenBall_subset_lInftyClosedBall (m : ℕ) (r : ℝ) :
    lInftyOpenBall m r ⊆ lInftyClosedBall m r :=
  fun _ hu ↦ ⟨(pos_of_mem_lInftyOpenBall hu).le, hu.le⟩
/-- Inclusion of a closed $L^\infty$-ball into a strictly larger open $L^\infty$-ball. -/
theorem lInftyClosedBall_subset_lInftyOpenBall {m : ℕ} {r₁ r₂ : ℝ} (h12 : r₁ < r₂) :
    lInftyClosedBall m r₁ ⊆ lInftyOpenBall m r₂ :=
  fun _ hu ↦ hu.2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hu.1.trans_lt h12)).mpr h12)
/-- Monotonicity of `lInftyOpenBall` in the radius. -/
theorem lInftyOpenBall_mono {m : ℕ} {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) :
    lInftyOpenBall m r₁ ⊆ lInftyOpenBall m r₂ :=
  fun _ hu ↦ hu.trans_le (ENNReal.ofReal_le_ofReal h12)
/-- Monotonicity of `lInftyClosedBall` in the radius. -/
theorem lInftyClosedBall_mono {m : ℕ} {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂) :
    lInftyClosedBall m r₁ ⊆ lInftyClosedBall m r₂ :=
  fun _ hu ↦ ⟨hu.1.trans h12, hu.2.trans (ENNReal.ofReal_le_ofReal h12)⟩

/-- Convexity of `lInftyOpenBall m r` in `ControlSpace m`. -/
theorem convex_lInftyOpenBall (m : ℕ) (r : ℝ) : Convex ℝ (lInftyOpenBall m r) := by
  intro u hu v hv a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simpa only [zero_smul, one_smul, zero_add] using hv
  rw [mem_lInftyOpenBall_iff] at hu hv ⊢
  have hae : (a • u + b • v : ControlSpace m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] a • ⇑u + b • ⇑v :=
    (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _) (Lp.coeFn_smul _ _))
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (a • ⇑u + b • ⇑v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))
    _ ≤ eLpNorm (a • ⇑u) ⊤ _ + eLpNorm (b • ⇑v) ⊤ _ := eLpNorm_add_le le_top
    _ = ENNReal.ofReal a * eLpNorm u ⊤ _ + ENNReal.ofReal b * eLpNorm v ⊤ _ := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha,
          Real.eNorm_eq_ofReal hb]
    _ < ENNReal.ofReal a * ENNReal.ofReal r + ENNReal.ofReal b * ENNReal.ofReal r := by
        refine ENNReal.add_lt_add_of_lt_of_le
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.ne_top) ?_ (mul_le_mul_right hv.le _)
        rw [mul_comm, mul_comm (ENNReal.ofReal a)]
        exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr ha_pos).ne' ENNReal.ofReal_ne_top hu
    _ = ENNReal.ofReal r := by
        rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- Convexity of `lInftyClosedBall m r` in `ControlSpace m`. -/
theorem convex_lInftyClosedBall (m : ℕ) (r : ℝ) : Convex ℝ (lInftyClosedBall m r) := by
  intro u hu v hv a b ha hb hab; refine ⟨hu.1, ?_⟩
  have hae : (a • u + b • v : ControlSpace m) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] a • ⇑u + b • ⇑v :=
    (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add (Lp.coeFn_smul _ _) (Lp.coeFn_smul _ _))
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (a • ⇑u + b • ⇑v) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))
    _ ≤ eLpNorm (a • ⇑u) ⊤ _ + eLpNorm (b • ⇑v) ⊤ _ := eLpNorm_add_le le_top
    _ = ENNReal.ofReal a * eLpNorm u ⊤ _ + ENNReal.ofReal b * eLpNorm v ⊤ _ := by
        rw [eLpNorm_const_smul, eLpNorm_const_smul, Real.eNorm_eq_ofReal ha,
          Real.eNorm_eq_ofReal hb]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal r + ENNReal.ofReal b * ENNReal.ofReal r := by
        gcongr; exacts [hu.2, hv.2]
    _ = ENNReal.ofReal r := by
        rw [← add_mul, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- Pointwise almost-everywhere Euclidean norm bound on `(0, 1)` for `u ∈ lInftyOpenBall m r`. -/
theorem ae_norm_le_of_mem_lInftyOpenBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyOpenBall m r) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖u t‖ ≤ r := by
  have hu' : eLpNormEssSup u (volume.restrict (Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal r :=
    eLpNormEssSup_le_eLpNorm_top.trans (mem_lInftyOpenBall_iff.mp hu).le
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (Ioo (0 : ℝ) 1))] with t ht
  have hle : ‖u t‖ₑ ≤ ENNReal.ofReal r := ht.trans hu'
  rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_le_ofReal_iff (pos_of_mem_lInftyOpenBall hu).le] at hle

/-- Pointwise almost-everywhere Euclidean norm bound on `(0, 1)` for `u ∈ lInftyClosedBall m r`. -/
theorem ae_norm_le_of_mem_lInftyClosedBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyClosedBall m r) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖u t‖ ≤ r := by
  have hu' : eLpNormEssSup u (volume.restrict (Ioo (0 : ℝ) 1)) ≤ ENNReal.ofReal r :=
    eLpNormEssSup_le_eLpNorm_top.trans hu.2
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (Ioo (0 : ℝ) 1))] with t ht
  have hle : ‖u t‖ₑ ≤ ENNReal.ofReal r := ht.trans hu'
  rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm,
    ENNReal.ofReal_le_ofReal_iff hu.1] at hle

/-- Pointwise almost-everywhere Euclidean norm bound on `[0, 1]` for `u ∈ lInftyOpenBall m r`. -/
theorem ae_Icc_norm_le_of_mem_lInftyOpenBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyOpenBall m r) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), ‖u t‖ ≤ r := by
  rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_norm_le_of_mem_lInftyOpenBall hu
/-- Pointwise almost-everywhere Euclidean norm bound on `[0, 1]` for `u ∈ lInftyClosedBall m r`. -/
theorem ae_Icc_norm_le_of_mem_lInftyClosedBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyClosedBall m r) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), ‖u t‖ ≤ r := by
  rw [← restrict_Ioo_eq_restrict_Icc]; exact ae_norm_le_of_mem_lInftyClosedBall hu

/-- Closedness of `lInftyClosedBall m r` in the $L^2(0, 1; \mathbb{R}^m)$ norm topology. -/
theorem isClosed_lInftyClosedBall (m : ℕ) (r : ℝ) : IsClosed (lInftyClosedBall m r) := by
  by_cases hr : 0 ≤ r
  · rw [← isSeqClosed_iff_isClosed]; intro seq u hmem htend; refine ⟨hr, ?_⟩
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    obtain ⟨sub, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp htend).exists_seq_tendsto_ae
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hae, ae_all_iff.mpr fun k ↦
      ae_norm_le_of_mem_lInftyClosedBall (hmem (sub k))] with t ht htk
    have hnorm_le : ‖u t‖ ≤ r :=
      le_of_tendsto ((continuous_norm.tendsto _).comp ht) (Eventually.of_forall htk)
    rwa [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hr]
  · convert isClosed_empty; ext u; exact ⟨fun hu ↦ hr hu.1, False.elim⟩

/-- Every $L^2$ control on `(0, 1)` is $L^1$-integrable on `[0, 1]`, with $L^1$ integral bounded by
its $L^2$ norm. -/
theorem integrableOn_Icc_of_control {m : ℕ} (u : ControlSpace m) :
    IntegrableOn u (Set.Icc 0 1) ∧ (∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖) ≤ ‖u‖ := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hint_Icc : IntegrableOn u (Icc (0 : ℝ) 1) := by
    simpa only [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc] using
      memLp_one_iff_integrable.mp ((Lp.memLp u).mono_exponent (by norm_num))
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable u),
    ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable u), Lp.norm_def]
  exact ⟨hint_Icc, ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))⟩

/-- On `(0, 1)` (measure `1`), the $L^2$ norm of `u ∈ lInftyClosedBall m r` is at most `r`. -/
theorem norm_le_of_mem_lInftyClosedBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyClosedBall m r) : ‖u‖ ≤ r := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_le_of_le_ofReal hu.1
    ((eLpNorm_le_eLpNorm_of_exponent_le (f := u) le_top).trans hu.2)
/-- On `(0, 1)` (measure `1`), the $L^2$ norm of `u ∈ lInftyOpenBall m r` is at most `r`. -/
theorem norm_le_of_mem_lInftyOpenBall {m : ℕ} {r : ℝ} {u : ControlSpace m}
    (hu : u ∈ lInftyOpenBall m r) : ‖u‖ ≤ r :=
  norm_le_of_mem_lInftyClosedBall (lInftyOpenBall_subset_lInftyClosedBall m r hu)
/-- Any subset of `lInftyClosedBall m r` (`0 ≤ r`) has $L^2$ metric diameter at most `2 * r`. -/
theorem diam_le_of_subset_lInftyClosedBall {m : ℕ} {r : ℝ} {S : Set (ControlSpace m)}
    (hr : 0 ≤ r) (hS : S ⊆ lInftyClosedBall m r) : Metric.diam S ≤ 2 * r := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_
  rw [dist_eq_norm]; exact (norm_sub_le u v).trans ((add_le_add
    (norm_le_of_mem_lInftyClosedBall (hS hu))
    (norm_le_of_mem_lInftyClosedBall (hS hv))).trans_eq (by ring))

/-- **Dense Radial Directions**: for `0 < rψ` and `u ∈ lInftyClosedBall m rψ`, the radial set
`{h : ControlSpace m | ∃ lam > 0, u + lam • h ∈ lInftyOpenBall m (2 * rψ)}` is dense in
`ControlSpace m`. -/
theorem dense_radial_lInftyOpenBall {m : ℕ} {rψ : ℝ} {u : ControlSpace m}
    (hrψ : 0 < rψ) (hu : u ∈ lInftyClosedBall m rψ) :
    Dense {h : ControlSpace m | ∃ lam > (0 : ℝ), u + lam • h ∈ lInftyOpenBall m (2 * rψ)} := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  refine (Lp.simpleFunc.dense (E := EuclideanSpace ℝ (Fin m)) (p := 2) (μ := μ)
    (by norm_num)).mono fun h hh ↦ ?_
  let f : Lp.simpleFunc (EuclideanSpace ℝ (Fin m)) 2 μ := ⟨h, hh⟩
  let s := Lp.simpleFunc.toSimpleFunc f
  let C : ℝ≥0 := s.range.sup fun y ↦ ‖y‖₊
  have hs_le : eLpNorm h ⊤ μ ≤ C := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable h)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [(Lp.simpleFunc.toSimpleFunc_eq_toFun f).symm] with t ht
    rw [ht, eNorm_eq_nnNorm]; exact mod_cast Finset.le_sup (f := fun y ↦ ‖y‖₊) (s.mem_range_self t)
  let lam : ℝ := rψ / (2 * ((C : ℝ) + 1))
  have hlam : 0 < lam := by positivity
  refine ⟨lam, hlam, ?_⟩; rw [mem_lInftyOpenBall_iff]
  have hae : (u + lam • h : ControlSpace m) =ᵐ[μ] ⇑u + lam • ⇑h :=
    (Lp.coeFn_add _ _).trans (Filter.EventuallyEq.add .rfl (Lp.coeFn_smul _ _))
  rw [eLpNorm_congr_ae hae]
  have hlam_bound : ENNReal.ofReal lam * (C : ℝ≥0∞) ≤ ENNReal.ofReal (rψ / 2) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hlam.le]
    refine ENNReal.ofReal_le_ofReal ?_; dsimp only [lam]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [NNReal.coe_nonneg C]
  calc eLpNorm (⇑u + lam • ⇑h) ⊤ μ
    _ ≤ eLpNorm u ⊤ μ + eLpNorm (lam • ⇑h) ⊤ μ := eLpNorm_add_le le_top
    _ = eLpNorm u ⊤ μ + ENNReal.ofReal lam * eLpNorm h ⊤ μ := by
        rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hlam.le]
    _ ≤ ENNReal.ofReal rψ + ENNReal.ofReal (rψ / 2) :=
        add_le_add hu.2 ((mul_le_mul_right hs_le _).trans hlam_bound)
    _ = ENNReal.ofReal (3 / 2 * rψ) := by
        rw [← ENNReal.ofReal_add hrψ.le (by positivity)]; congr 1; ring
    _ < ENNReal.ofReal (2 * rψ) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- **Dense Radial Span**: for `0 < rψ` and `u ∈ lInftyClosedBall m rψ`, the linear span of the
admissible radial directions into `lInftyOpenBall m (2 * rψ)` is dense in `ControlSpace m`. -/
theorem dense_span_radial_lInftyOpenBall {m : ℕ} {rψ : ℝ} {u : ControlSpace m}
    (hrψ : 0 < rψ) (hu : u ∈ lInftyClosedBall m rψ) :
    Dense (Submodule.span ℝ {h : ControlSpace m |
      ∃ lam > (0 : ℝ), u + lam • h ∈ lInftyOpenBall m (2 * rψ)} : Set (ControlSpace m)) :=
  (dense_radial_lInftyOpenBall hrψ hu).mono Submodule.subset_span

end LInftyBalls

/-! ### 2. Affine-Control ODE Right-Hand Side and Carathéodory State Solutions -/

section AffineControlODE

/-- Parameterized affine-control right-hand side $f(x, u, \xi) = f_0(x, \xi) + f_1(x, \xi) u$. -/
def affineControlRHS {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x : StateSpace n) (u : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) : StateSpace n := f₀ x ξ + f₁ x ξ u
theorem affineControlRHS_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m) :
    affineControlRHS f₀ f₁ = fun x u ξ ↦ f₀ x ξ + f₁ x ξ u := rfl
@[simp, grind =]
theorem affineControlRHS_apply {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x : StateSpace n) (u : EuclideanSpace ℝ (Fin m)) (ξ : Ξ) :
    affineControlRHS f₀ f₁ x u ξ = f₀ x ξ + f₁ x ξ u := rfl

/-- Carathéodory integral solution on `[0, 1]` to the parameterized initial value problem
$\dot{x}(t) = f_0(x(t), \xi) + f_1(x(t), \xi) u(t)$, $x(0) = x_0(\xi)$. -/
def IsStateSolution {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (x : ℝ → StateSpace n) : Prop :=
  ContinuousOn x (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = x₀ ξ + ∫ s in (0 : ℝ)..t, affineControlRHS f₀ f₁ (x s) (u s) ξ
theorem isStateSolution_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (x : ℝ → StateSpace n) :
    IsStateSolution f₀ f₁ x₀ u ξ x = (ContinuousOn x (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x t = x₀ ξ + ∫ s in (0 : ℝ)..t, affineControlRHS f₀ f₁ (x s) (u s) ξ) := rfl
@[simp, grind =]
theorem isStateSolution_iff {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (u : ControlSpace m) (ξ : Ξ) (x : ℝ → StateSpace n) :
    IsStateSolution f₀ f₁ x₀ u ξ x ↔ ContinuousOn x (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x t = x₀ ξ + ∫ s in (0 : ℝ)..t, affineControlRHS f₀ f₁ (x s) (u s) ξ := Iff.rfl
/-- Continuity on `[0, 1]` of any `IsStateSolution`. -/
theorem IsStateSolution.continuousOn {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ} {x : ℝ → StateSpace n}
    (hx : IsStateSolution f₀ f₁ x₀ u ξ x) : ContinuousOn x (Set.Icc 0 1) := hx.1
/-- Integral representation on `[0, 1]` of any `IsStateSolution`. -/
theorem IsStateSolution.eq_add_intervalIntegral {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ} {x : ℝ → StateSpace n}
    (hx : IsStateSolution f₀ f₁ x₀ u ξ x) : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      x t = x₀ ξ + ∫ s in (0 : ℝ)..t, affineControlRHS f₀ f₁ (x s) (u s) ξ := hx.2
/-- Initial condition `x 0 = x₀ ξ` of any `IsStateSolution`. -/
theorem IsStateSolution.initial {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ} {x : ℝ → StateSpace n}
    (hx : IsStateSolution f₀ f₁ x₀ u ξ x) : x 0 = x₀ ξ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hx.2 0 (left_mem_Icc.mpr zero_le_one)

/-- Equivalence on `[0, 1]` between `IsStateSolution` and absolute continuity plus initial condition
and almost-everywhere differentiability on `(0, 1)` when the right-hand side is $L^1$ on `[0, 1]`.
-/
theorem isStateSolution_iff_absolutelyContinuousOnInterval {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {u : ControlSpace m} {ξ : Ξ} {x : ℝ → StateSpace n}
    (hint : IntegrableOn (fun s ↦ affineControlRHS f₀ f₁ (x s) (u s) ξ) (Set.Icc 0 1)) :
    IsStateSolution f₀ f₁ x₀ u ξ x ↔
      AbsolutelyContinuousOnInterval x 0 1 ∧ x 0 = x₀ ξ ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
          HasDerivAt x (affineControlRHS f₀ f₁ (x t) (u t) ξ) t := by
  have hac_iff := ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := x) zero_le_one hint
  rw [← restrict_Ioo_eq_restrict_Icc] at hac_iff
  refine ⟨fun hx ↦ ?_, fun ⟨hac, hx0, hderiv⟩ ↦ ?_⟩
  · obtain ⟨hac, hderiv⟩ := hac_iff.mpr fun t ht ↦ by rw [hx.initial]; exact hx.2 t ht
    exact ⟨hac, hx.initial, hderiv⟩
  · have hc := hac.continuousOn; rw [uIcc_of_le zero_le_one] at hc
    exact ⟨hc, fun t ht ↦ by rw [← hx0]; exact hac_iff.mp ⟨hac, hderiv⟩ t ht⟩

end AffineControlODE

/-! ### 3. Control Regularizer Boundedness & Sparsity Regularizer -/

section ControlRegularizer

/-- Boundedness of the control regularizer's effective domain (`{u | ψ u ≠ ⊤}`): there exists
`0 < rψ` such that every `u` with `ψ u ≠ ⊤` lies in `lInftyClosedBall m rψ`. -/
def IsBoundedControlRegularizer {m : ℕ} (ψ : ControlSpace m → EReal) (rψ : ℝ) : Prop :=
  0 < rψ ∧ ∀ u, ψ u ≠ ⊤ → u ∈ lInftyClosedBall m rψ
theorem isBoundedControlRegularizer_def {m : ℕ} (ψ : ControlSpace m → EReal) (rψ : ℝ) :
    IsBoundedControlRegularizer ψ rψ = (0 < rψ ∧ ∀ u, ψ u ≠ ⊤ → u ∈ lInftyClosedBall m rψ) := rfl
@[simp, grind =]
theorem isBoundedControlRegularizer_iff {m : ℕ} {ψ : ControlSpace m → EReal} {rψ : ℝ} :
    IsBoundedControlRegularizer ψ rψ ↔ 0 < rψ ∧ ∀ u, ψ u ≠ ⊤ → u ∈ lInftyClosedBall m rψ := Iff.rfl
/-- Positivity of `rψ` under `IsBoundedControlRegularizer`. -/
theorem IsBoundedControlRegularizer.rψ_pos {m : ℕ} {ψ : ControlSpace m → EReal} {rψ : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ) : 0 < rψ := hψ.1
/-- Membership in `lInftyClosedBall m rψ` of any control in the effective domain `{u | ψ u ≠ ⊤}`. -/
theorem IsBoundedControlRegularizer.mem_lInftyClosedBall {m : ℕ} {ψ : ControlSpace m → EReal}
    {rψ : ℝ} (hψ : IsBoundedControlRegularizer ψ rψ) {u : ControlSpace m} (hu : ψ u ≠ ⊤) :
    u ∈ lInftyClosedBall m rψ := hψ.2 u hu
/-- Inclusion `{u | ψ u ≠ ⊤} ⊆ lInftyClosedBall m rψ` under `IsBoundedControlRegularizer`. -/
theorem IsBoundedControlRegularizer.setOf_ne_top_subset {m : ℕ} {ψ : ControlSpace m → EReal}
    {rψ : ℝ} (hψ : IsBoundedControlRegularizer ψ rψ) :
    {u | ψ u ≠ ⊤} ⊆ lInftyClosedBall m rψ := hψ.2

/-- The sparsity-promoting $L^2$-$L^1$-$L^\infty$ control regularizer
$\psi(u) = (\alpha / 2) \|u\|_{L^2}^2 + \beta \|u\|_{L^1} + \iota_{\{\|u\|_{L^\infty} \le 1\}}(u)$.
-/
noncomputable def sparsityRegularizer (m : ℕ) (α β : ℝ) (u : ControlSpace m) : EReal :=
  (((α / 2) * ‖u‖ ^ 2 + β * ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖ : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (lInftyClosedBall m 1) u
theorem sparsityRegularizer_def (m : ℕ) (α β : ℝ) (u : ControlSpace m) :
    sparsityRegularizer m α β u =
      (((α / 2) * ‖u‖ ^ 2 + β * ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (lInftyClosedBall m 1) u := rfl
/-- Evaluation of `sparsityRegularizer` on `lInftyClosedBall m 1`. -/
theorem sparsityRegularizer_of_mem {m : ℕ} (α β : ℝ) {u : ControlSpace m}
    (hu : u ∈ lInftyClosedBall m 1) : sparsityRegularizer m α β u =
      (((α / 2) * ‖u‖ ^ 2 + β * ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖ : ℝ) : EReal) := by
  rw [sparsityRegularizer_def, VariationalAnalysis.charIndicator_of_mem hu, add_zero]
/-- Outside `lInftyClosedBall m 1`, `sparsityRegularizer` takes the value `⊤`. -/
theorem sparsityRegularizer_of_notMem {m : ℕ} (α β : ℝ) {u : ControlSpace m}
    (hu : u ∉ lInftyClosedBall m 1) : sparsityRegularizer m α β u = ⊤ := by
  rw [sparsityRegularizer_def, VariationalAnalysis.charIndicator_of_notMem hu, EReal.coe_add_top]
@[simp, grind =]
theorem sparsityRegularizer_ne_top_iff {m : ℕ} {α β : ℝ} {u : ControlSpace m} :
    sparsityRegularizer m α β u ≠ ⊤ ↔ u ∈ lInftyClosedBall m 1 := by
  by_cases hu : u ∈ lInftyClosedBall m 1
  · rw [sparsityRegularizer_of_mem α β hu]; exact ⟨fun _ ↦ hu, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [sparsityRegularizer_of_notMem α β hu]; exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hu⟩
/-- The sparsity-promoting control regularizer satisfies `IsBoundedControlRegularizer` with unit
$L^\infty$ radius `rψ = 1`. -/
theorem isBoundedControlRegularizer_sparsityRegularizer (m : ℕ) (α β : ℝ) :
    IsBoundedControlRegularizer (sparsityRegularizer m α β) 1 :=
  ⟨zero_lt_one, fun _ hu ↦ sparsityRegularizer_ne_top_iff.mp hu⟩

/-- The $L^1(0, 1; \mathbb{R}^m)$ norm functional `u ↦ ∫ t in Ioo 0 1, ‖u t‖` is `1`-Lipschitz on
`ControlSpace m`. -/
theorem lipschitzWith_one_integral_norm_control (m : ℕ) :
    LipschitzWith 1 (fun u : ControlSpace m ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hu := ((integrableOn_Icc_of_control u).1.mono_set Ioo_subset_Icc_self).norm
  have hv := ((integrableOn_Icc_of_control v).1.mono_set Ioo_subset_Icc_self).norm
  have huv := ((integrableOn_Icc_of_control (u - v)).1.mono_set Ioo_subset_Icc_self).norm
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← integral_sub hu hv, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hu.sub hv).norm huv ?_).trans
    (integrableOn_Icc_of_control (u - v)).2)
  filter_upwards [Lp.coeFn_sub u v] with t ht
  rw [Real.norm_eq_abs, ht]; exact abs_norm_sub_norm_le (u t) (v t)

/-- Continuity on `ControlSpace m` of the $L^1(0, 1; \mathbb{R}^m)$ norm functional. -/
theorem continuous_integral_norm_control (m : ℕ) :
    Continuous (fun u : ControlSpace m ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖) :=
  (lipschitzWith_one_integral_norm_control m).continuous

/-- Properness of `sparsityRegularizer m α β` on `ControlSpace m`. -/
theorem isProperPotential_sparsityRegularizer (m : ℕ) (α β : ℝ) :
    VariationalAnalysis.IsProperPotential (sparsityRegularizer m α β) := by
  rw [VariationalAnalysis.isProperPotential_iff]
  refine ⟨fun u ↦ ?_, 0, sparsityRegularizer_ne_top_iff.mpr (zero_mem_lInftyClosedBall zero_le_one)⟩
  by_cases hu : u ∈ lInftyClosedBall m 1
  · rw [sparsityRegularizer_of_mem α β hu]; exact EReal.coe_ne_bot _
  · rw [sparsityRegularizer_of_notMem α β hu]; exact top_ne_bot

/-- Lower semicontinuity of `sparsityRegularizer m α β` on `ControlSpace m`. -/
theorem lowerSemicontinuous_sparsityRegularizer (m : ℕ) (α β : ℝ) :
    LowerSemicontinuous (sparsityRegularizer m α β) := by
  let g : ControlSpace m → ℝ := fun u ↦ (α / 2) * ‖u‖ ^ 2 + β * ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖
  have hg : Continuous g := (continuous_const.mul (continuous_norm.pow 2)).add
    (continuous_const.mul (continuous_integral_norm_control m))
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y; induction y using EReal.rec with
  | bot =>
    have heq : sparsityRegularizer m α β ⁻¹' Iic ⊥ = ∅ := by
      ext u; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      by_cases hu : u ∈ lInftyClosedBall m 1
      · rw [sparsityRegularizer_of_mem α β hu]; exact not_le_of_gt (EReal.bot_lt_coe _)
      · rw [sparsityRegularizer_of_notMem α β hu]; simp
    rw [heq]; exact isClosed_empty
  | top =>
    have heq : sparsityRegularizer m α β ⁻¹' Iic ⊤ = univ := by ext u; simp
    rw [heq]; exact isClosed_univ
  | coe r =>
    have heq : sparsityRegularizer m α β ⁻¹' Iic (r : EReal) =
        lInftyClosedBall m 1 ∩ g ⁻¹' Iic r := by
      ext u; simp only [mem_preimage, mem_Iic, mem_inter_iff]
      by_cases hu : u ∈ lInftyClosedBall m 1
      · rw [sparsityRegularizer_of_mem α β hu, EReal.coe_le_coe_iff]
        exact ⟨fun h ↦ ⟨hu, h⟩, fun h ↦ h.2⟩
      · rw [sparsityRegularizer_of_notMem α β hu, top_le_iff]
        exact ⟨fun h ↦ absurd h (EReal.coe_ne_top r), fun h ↦ absurd h.1 hu⟩
    rw [heq]; exact (isClosed_lInftyClosedBall m 1).inter (isClosed_Iic.preimage hg)

/-- Convexity on `lInftyClosedBall m 1` of the non-quadratic $L^1$ term
`u ↦ β * ∫ t in Ioo 0 1, ‖u t‖` for `0 ≤ β`. -/
theorem convexOn_lInftyClosedBall_mul_integral_norm (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (lInftyClosedBall m 1)
      (fun u : ControlSpace m ↦ β * ∫ t in Set.Ioo (0 : ℝ) 1, ‖u t‖) := by
  refine ⟨convex_lInftyClosedBall m 1, fun u _ v _ a b ha hb _ ↦ ?_⟩
  have hu := ((integrableOn_Icc_of_control u).1.mono_set Ioo_subset_Icc_self).norm
  have hv := ((integrableOn_Icc_of_control v).1.mono_set Ioo_subset_Icc_self).norm
  have hab_u := ((integrableOn_Icc_of_control (a • u + b • v)).1.mono_set Ioo_subset_Icc_self).norm
  have hint_le : (∫ t in Ioo (0 : ℝ) 1, ‖(a • u + b • v : ControlSpace m) t‖) ≤
      a * (∫ t in Ioo (0 : ℝ) 1, ‖u t‖) + b * (∫ t in Ioo (0 : ℝ) 1, ‖v t‖) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hu.const_mul a) (hv.const_mul b)]
    refine integral_mono_ae hab_u ((hu.const_mul a).add (hv.const_mul b)) ?_
    filter_upwards [(Lp.coeFn_add (a • u) (b • v)).trans
      (Filter.EventuallyEq.add (Lp.coeFn_smul a u) (Lp.coeFn_smul b v))] with t ht
    dsimp only [Pi.add_apply, Pi.smul_apply] at ht ⊢
    rw [ht]; exact (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  dsimp only [smul_eq_mul]; exact (mul_le_mul_of_nonneg_left hint_le hβ).trans_eq (by ring)

end ControlRegularizer

/-! ### 4. Invariant Compact State Tube & Initial Value Boundedness -/

section InvariantTube

/-- Existence of a deterministic convex compact tube `X₀ ⊆ ℝ^n` containing `0` such that for every
parameter `ξ : Ξ` and control `u ∈ lInftyOpenBall m (2 * rψ)`, the state ODE admits a solution on
`[0, 1]` taking values in `X₀` almost everywhere. -/
def HasInvariantCompactTube {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (rψ : ℝ) (X₀ : Set (StateSpace n)) : Prop :=
  Convex ℝ X₀ ∧ IsCompact X₀ ∧ (0 : StateSpace n) ∈ X₀ ∧
    ∀ (ξ : Ξ) (u : ControlSpace m), u ∈ lInftyOpenBall m (2 * rψ) →
      ∃ x, IsStateSolution f₀ f₁ x₀ u ξ x ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), x t ∈ X₀
theorem hasInvariantCompactTube_def {n m : ℕ} {Ξ : Type*}
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (x₀ : Ξ → StateSpace n) (rψ : ℝ) (X₀ : Set (StateSpace n)) :
    HasInvariantCompactTube f₀ f₁ x₀ rψ X₀ = (Convex ℝ X₀ ∧ IsCompact X₀ ∧ (0 : StateSpace n) ∈ X₀ ∧
      ∀ (ξ : Ξ) (u : ControlSpace m), u ∈ lInftyOpenBall m (2 * rψ) →
        ∃ x, IsStateSolution f₀ f₁ x₀ u ξ x ∧
          ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), x t ∈ X₀) := rfl
@[simp, grind =]
theorem hasInvariantCompactTube_iff {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {rψ : ℝ} {X₀ : Set (StateSpace n)} :
    HasInvariantCompactTube f₀ f₁ x₀ rψ X₀ ↔ Convex ℝ X₀ ∧ IsCompact X₀ ∧ (0 : StateSpace n) ∈ X₀ ∧
      ∀ (ξ : Ξ) (u : ControlSpace m), u ∈ lInftyOpenBall m (2 * rψ) →
        ∃ x, IsStateSolution f₀ f₁ x₀ u ξ x ∧
          ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), x t ∈ X₀ := Iff.rfl

/-- If a curve `x` is continuous on `[0, 1]`, `X₀` is closed, and `x t ∈ X₀` for Lebesgue-almost
every `t ∈ [0, 1]`, then `x t ∈ X₀` for **every** `t ∈ [0, 1]`. -/
theorem mem_of_continuousOn_of_ae_mem_Icc {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {X₀ : Set E} (hx : ContinuousOn x (Set.Icc 0 1)) (hX₀ : IsClosed X₀)
    (hae : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1), x t ∈ X₀) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ X₀ := by
  intro t ht; by_contra hnot
  obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hx X₀ᶜ hX₀.isOpen_compl
  have htU : t ∈ U := by
    have hmem : t ∈ x ⁻¹' X₀ᶜ ∩ Icc 0 1 := ⟨hnot, ht⟩; rw [hU_eq] at hmem; exact hmem.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open t htU
  let a' : ℝ := max 0 (t - δ / 2); let b' : ℝ := min 1 (t + δ / 2)
  have hab' : a' < b' := max_lt (lt_min zero_lt_one (by linarith [ht.1]))
    (lt_min (by linarith [ht.2]) (by linarith))
  have hsub : Ioo a' b' ⊆ {s | x s ∉ X₀} ∩ Icc (0 : ℝ) 1 := fun s hs ↦ by
    change s ∈ x ⁻¹' X₀ᶜ ∩ Icc 0 1; rw [hU_eq]
    refine ⟨hball ?_, le_trans (le_max_left _ _) hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (t - δ / 2), hs.1],
      by linarith [min_le_right 1 (t + δ / 2), hs.2]⟩
  have hzero : volume ({s | x s ∉ X₀} ∩ Icc (0 : ℝ) 1) = 0 := by
    simpa only [Measure.restrict_apply' measurableSet_Icc, Classical.not_not] using ae_iff.mp hae
  exact absurd (measure_mono_null hsub hzero)
    (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab')).ne'

section TubeAccessors

variable {n m : ℕ} {Ξ : Type*}
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {x₀ : Ξ → StateSpace n} {rψ : ℝ} {X₀ : Set (StateSpace n)}

/-- Convexity of `X₀` from `HasInvariantCompactTube`. -/
theorem HasInvariantCompactTube.convex (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) :
    Convex ℝ X₀ := hX.1
/-- Compactness of `X₀` from `HasInvariantCompactTube`. -/
theorem HasInvariantCompactTube.isCompact (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) :
    IsCompact X₀ := hX.2.1
/-- Closedness of `X₀` from `HasInvariantCompactTube`. -/
theorem HasInvariantCompactTube.isClosed (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) :
    IsClosed X₀ := hX.2.1.isClosed
/-- Membership `(0 : StateSpace n) ∈ X₀` from `HasInvariantCompactTube`. -/
theorem HasInvariantCompactTube.zero_mem (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) :
    (0 : StateSpace n) ∈ X₀ := hX.2.2.1
/-- Nonemptiness of `X₀` from `HasInvariantCompactTube`. -/
theorem HasInvariantCompactTube.nonempty (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) :
    X₀.Nonempty := ⟨0, hX.zero_mem⟩
/-- Upgraded trajectory existence under `HasInvariantCompactTube`: the continuous Carathéodory
solution lies in `X₀` at **every** `t ∈ [0, 1]`. -/
theorem HasInvariantCompactTube.exists_stateSolution_forall_mem
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) (ξ : Ξ) {u : ControlSpace m}
    (hu : u ∈ lInftyOpenBall m (2 * rψ)) :
    ∃ x, IsStateSolution f₀ f₁ x₀ u ξ x ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, x t ∈ X₀ := by
  obtain ⟨x, hx, hae⟩ := hX.2.2.2 ξ u hu
  exact ⟨x, hx, mem_of_continuousOn_of_ae_mem_Icc hx.continuousOn hX.isClosed hae⟩
/-- Under `HasInvariantCompactTube` and `0 < rψ`, every initial state `x₀ ξ` belongs to `X₀`. -/
theorem HasInvariantCompactTube.initial_mem (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hrψ : 0 < rψ) (ξ : Ξ) : x₀ ξ ∈ X₀ := by
  obtain ⟨x, hx, hmem⟩ := hX.exists_stateSolution_forall_mem ξ
    (zero_mem_lInftyOpenBall (by positivity))
  rw [← hx.initial]; exact hmem 0 (left_mem_Icc.mpr zero_le_one)
/-- Uniform boundedness of parameterized initial states: under `HasInvariantCompactTube` and
`0 < rψ`, there exists `V₀ > 0` such that `‖x₀ ξ‖ ≤ V₀` for all `ξ : Ξ`. -/
theorem HasInvariantCompactTube.exists_initial_bound
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀) (hrψ : 0 < rψ) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ ξ : Ξ, ‖x₀ ξ‖ ≤ V₀ := by
  obtain ⟨R, hR⟩ := hX.isCompact.isBounded.exists_norm_le
  exact ⟨max R 1, by positivity, fun ξ ↦ (hR (x₀ ξ) (hX.initial_mem hrψ ξ)).trans (le_max_left R 1)⟩

end TubeAccessors
end InvariantTube

/-! ### 5. Dynamical System & Cost Regularity and Right-Hand Side Estimates -/

section DynamicalCostRegularity

/-- Joint smoothness, measurability, and local Lipschitz regularity of the affine-control vector
fields `f₀, f₁` and terminal cost `F` around the compact state tube `X₀`. -/
def HasDynamicalCostRegularity {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (X₀ : Set (StateSpace n)) (Lf LF' : ℝ) : Prop :=
  (0 < Lf ∧ 0 < LF') ∧
    (∀ ξ, ContDiff ℝ 1 (fun x ↦ f₀ x ξ) ∧ ContDiff ℝ 1 (fun x ↦ f₁ x ξ)) ∧
    (∀ x ∈ X₀, Measurable (fun ξ ↦ f₀ x ξ) ∧ Measurable (fun ξ ↦ f₁ x ξ) ∧
      Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) ∧
      Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x)) ∧
    ((∀ ξ, ∃ U₀ : Set (StateSpace n), IsOpen U₀ ∧ X₀ ⊆ U₀ ∧
        LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₀ x ξ) U₀ ∧
        LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₁ x ξ) U₀ ∧
        LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) U₀ ∧
        LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x) U₀) ∧
      (∀ ξ, ‖f₀ 0 ξ‖ ≤ Lf) ∧ (∀ x ∈ X₀, ∀ ξ, ‖f₁ x ξ‖ ≤ Lf ∧ ‖fderiv ℝ (fun y ↦ f₁ y ξ) x‖ ≤ Lf)) ∧
    ((∀ x ξ, 0 ≤ F x ξ) ∧ (∀ ξ, ContDiff ℝ 1 (fun x ↦ F x ξ)) ∧
      (∀ x ∈ X₀, Measurable (fun ξ ↦ F x ξ) ∧ Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ F y ξ) x))) ∧
    (∀ ξ, ∃ UF : Set (StateSpace n), IsOpen UF ∧ X₀ ⊆ UF ∧
      LipschitzOnWith (Real.toNNReal LF') (fun x ↦ F x ξ) UF ∧
        LipschitzOnWith (Real.toNNReal LF') (fun x ↦ fderiv ℝ (fun y ↦ F y ξ) x) UF)
theorem hasDynamicalCostRegularity_def {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (f₀ : StateSpace n → Ξ → StateSpace n) (f₁ : StateSpace n → Ξ → ControlMatrix n m)
    (F : StateSpace n → Ξ → ℝ) (X₀ : Set (StateSpace n)) (Lf LF' : ℝ) :
    HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF' = ((0 < Lf ∧ 0 < LF') ∧
      (∀ ξ, ContDiff ℝ 1 (fun x ↦ f₀ x ξ) ∧ ContDiff ℝ 1 (fun x ↦ f₁ x ξ)) ∧
      (∀ x ∈ X₀, Measurable (fun ξ ↦ f₀ x ξ) ∧ Measurable (fun ξ ↦ f₁ x ξ) ∧
        Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) ∧
        Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x)) ∧
      ((∀ ξ, ∃ U₀ : Set (StateSpace n), IsOpen U₀ ∧ X₀ ⊆ U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₀ x ξ) U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₁ x ξ) U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x) U₀) ∧
        (∀ ξ, ‖f₀ 0 ξ‖ ≤ Lf) ∧
        (∀ x ∈ X₀, ∀ ξ, ‖f₁ x ξ‖ ≤ Lf ∧ ‖fderiv ℝ (fun y ↦ f₁ y ξ) x‖ ≤ Lf)) ∧
      ((∀ x ξ, 0 ≤ F x ξ) ∧ (∀ ξ, ContDiff ℝ 1 (fun x ↦ F x ξ)) ∧
        (∀ x ∈ X₀, Measurable (fun ξ ↦ F x ξ) ∧ Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ F y ξ) x))) ∧
      (∀ ξ, ∃ UF : Set (StateSpace n), IsOpen UF ∧ X₀ ⊆ UF ∧
        LipschitzOnWith (Real.toNNReal LF') (fun x ↦ F x ξ) UF ∧
          LipschitzOnWith (Real.toNNReal LF') (fun x ↦ fderiv ℝ (fun y ↦ F y ξ) x) UF)) := rfl
@[simp, grind =]
theorem hasDynamicalCostRegularity_iff {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {X₀ : Set (StateSpace n)} {Lf LF' : ℝ} :
    HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF' ↔ (0 < Lf ∧ 0 < LF') ∧
      (∀ ξ, ContDiff ℝ 1 (fun x ↦ f₀ x ξ) ∧ ContDiff ℝ 1 (fun x ↦ f₁ x ξ)) ∧
      (∀ x ∈ X₀, Measurable (fun ξ ↦ f₀ x ξ) ∧ Measurable (fun ξ ↦ f₁ x ξ) ∧
        Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) ∧
        Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x)) ∧
      ((∀ ξ, ∃ U₀ : Set (StateSpace n), IsOpen U₀ ∧ X₀ ⊆ U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₀ x ξ) U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₁ x ξ) U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) U₀ ∧
          LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x) U₀) ∧
        (∀ ξ, ‖f₀ 0 ξ‖ ≤ Lf) ∧
        (∀ x ∈ X₀, ∀ ξ, ‖f₁ x ξ‖ ≤ Lf ∧ ‖fderiv ℝ (fun y ↦ f₁ y ξ) x‖ ≤ Lf)) ∧
      ((∀ x ξ, 0 ≤ F x ξ) ∧ (∀ ξ, ContDiff ℝ 1 (fun x ↦ F x ξ)) ∧
        (∀ x ∈ X₀, Measurable (fun ξ ↦ F x ξ) ∧ Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ F y ξ) x))) ∧
      (∀ ξ, ∃ UF : Set (StateSpace n), IsOpen UF ∧ X₀ ⊆ UF ∧
        LipschitzOnWith (Real.toNNReal LF') (fun x ↦ F x ξ) UF ∧
          LipschitzOnWith (Real.toNNReal LF') (fun x ↦ fderiv ℝ (fun y ↦ F y ξ) x) UF) := Iff.rfl

section RegAccessors

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {X₀ : Set (StateSpace n)} {Lf LF' : ℝ}

/-- Positivity `0 < Lf` from `HasDynamicalCostRegularity`. -/
theorem HasDynamicalCostRegularity.lf_pos (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') :
    0 < Lf := hR.1.1
/-- Positivity `0 < LF'` from `HasDynamicalCostRegularity`. -/
theorem HasDynamicalCostRegularity.lf'_pos (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') :
    0 < LF' := hR.1.2
/-- $C^1$ regularity of `x ↦ f₀ x ξ` from `HasDynamicalCostRegularity`. -/
theorem HasDynamicalCostRegularity.contDiff_f₀
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ContDiff ℝ 1 (fun x ↦ f₀ x ξ) := (hR.2.1 ξ).1
/-- $C^1$ regularity of `x ↦ f₁ x ξ` from `HasDynamicalCostRegularity`. -/
theorem HasDynamicalCostRegularity.contDiff_f₁
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ContDiff ℝ 1 (fun x ↦ f₁ x ξ) := (hR.2.1 ξ).2
/-- Measurability of `ξ ↦ f₀ x ξ` for `x ∈ X₀`. -/
theorem HasDynamicalCostRegularity.measurable_f₀
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) :
    Measurable (fun ξ ↦ f₀ x ξ) := (hR.2.2.1 x hx).1
/-- Measurability of `ξ ↦ f₁ x ξ` for `x ∈ X₀`. -/
theorem HasDynamicalCostRegularity.measurable_f₁
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) :
    Measurable (fun ξ ↦ f₁ x ξ) := (hR.2.2.1 x hx).2.1
/-- Measurability of `ξ ↦ D_x f₀(x, ξ)` for `x ∈ X₀`. -/
theorem HasDynamicalCostRegularity.measurable_fderiv_f₀
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) :
    Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) := (hR.2.2.1 x hx).2.2.1
/-- Measurability of `ξ ↦ D_x f₁(x, ξ)` for `x ∈ X₀`. -/
theorem HasDynamicalCostRegularity.measurable_fderiv_f₁
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) :
    Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x) := (hR.2.2.1 x hx).2.2.2
/-- Open neighborhood `U₀ ⊇ X₀` (for `ξ`) on which `f₀, f₁, D_x f₀, D_x f₁` are `Lf`-Lipschitz. -/
theorem HasDynamicalCostRegularity.exists_open_dyn_lipschitz
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ∃ U₀ : Set (StateSpace n), IsOpen U₀ ∧ X₀ ⊆ U₀ ∧
      LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₀ x ξ) U₀ ∧
      LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₁ x ξ) U₀ ∧
      LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) U₀ ∧
      LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x) U₀ :=
  hR.2.2.2.1.1 ξ
/-- Uniform bound `‖f₀ 0 ξ‖ ≤ Lf` for all `ξ`. -/
theorem HasDynamicalCostRegularity.norm_f₀_zero_le
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) : ‖f₀ 0 ξ‖ ≤ Lf :=
  hR.2.2.2.1.2.1 ξ
/-- Uniform bound `‖f₁ x ξ‖ ≤ Lf` for `x ∈ X₀` and all `ξ`. -/
theorem HasDynamicalCostRegularity.norm_f₁_le
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) (ξ : Ξ) :
    ‖f₁ x ξ‖ ≤ Lf := (hR.2.2.2.1.2.2 x hx ξ).1
/-- Uniform bound `‖D_x f₁(x, ξ)‖ ≤ Lf` for `x ∈ X₀` and all `ξ`. -/
theorem HasDynamicalCostRegularity.norm_fderiv_f₁_le
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) (ξ : Ξ) :
    ‖fderiv ℝ (fun y ↦ f₁ y ξ) x‖ ≤ Lf := (hR.2.2.2.1.2.2 x hx ξ).2
/-- Nonnegativity `0 ≤ F x ξ` everywhere. -/
theorem HasDynamicalCostRegularity.cost_nonneg
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (x : StateSpace n) (ξ : Ξ) :
    0 ≤ F x ξ := hR.2.2.2.2.1.1 x ξ
/-- $C^1$ regularity of `x ↦ F x ξ`. -/
theorem HasDynamicalCostRegularity.contDiff_cost
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ContDiff ℝ 1 (fun x ↦ F x ξ) := hR.2.2.2.2.1.2.1 ξ
/-- Measurability of `ξ ↦ F x ξ` for `x ∈ X₀`. -/
theorem HasDynamicalCostRegularity.measurable_cost
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) :
    Measurable (fun ξ ↦ F x ξ) := (hR.2.2.2.2.1.2.2 x hx).1
/-- Measurability of `ξ ↦ D_x F(x, ξ)` for `x ∈ X₀`. -/
theorem HasDynamicalCostRegularity.measurable_fderiv_cost
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) :
    Measurable (fun ξ ↦ fderiv ℝ (fun y ↦ F y ξ) x) := (hR.2.2.2.2.1.2.2 x hx).2
/-- Open neighborhood `UF ⊇ X₀` (for `ξ`) on which `F` and `D_x F` are `LF'`-Lipschitz. -/
theorem HasDynamicalCostRegularity.exists_open_cost_lipschitz
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    ∃ UF : Set (StateSpace n), IsOpen UF ∧ X₀ ⊆ UF ∧
      LipschitzOnWith (Real.toNNReal LF') (fun x ↦ F x ξ) UF ∧
      LipschitzOnWith (Real.toNNReal LF') (fun x ↦ fderiv ℝ (fun y ↦ F y ξ) x) UF :=
  hR.2.2.2.2.2 ξ
/-- On `X₀`, `Lf`-Lipschitzness of `f₀` on `U₀` bounds `‖D_x f₀(x, ξ)‖ ≤ Lf`. -/
theorem HasDynamicalCostRegularity.norm_fderiv_f₀_le
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) (ξ : Ξ) :
    ‖fderiv ℝ (fun y ↦ f₀ y ξ) x‖ ≤ Lf := by
  obtain ⟨U₀, hU₀_open, hsub, hlip₀, -⟩ := hR.exists_open_dyn_lipschitz ξ
  simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
    norm_fderiv_le_of_lipschitzOn ℝ (hU₀_open.mem_nhds (hsub hx)) hlip₀
/-- On `X₀`, `LF'`-Lipschitzness of `F` on `UF` bounds `‖D_x F(x, ξ)‖ ≤ LF'`. -/
theorem HasDynamicalCostRegularity.norm_fderiv_cost_le
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') {x : StateSpace n} (hx : x ∈ X₀) (ξ : Ξ) :
    ‖fderiv ℝ (fun y ↦ F y ξ) x‖ ≤ LF' := by
  obtain ⟨UF, hUF_open, hsub, hlipF, -⟩ := hR.exists_open_cost_lipschitz ξ
  simpa only [Real.coe_toNNReal _ hR.lf'_pos.le] using
    norm_fderiv_le_of_lipschitzOn ℝ (hUF_open.mem_nhds (hsub hx)) hlipF
/-- `Lf`-Lipschitzness of `f₀(·, ξ)` restricted to `X₀`. -/
theorem HasDynamicalCostRegularity.lipschitzOnWith_f₀
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₀ x ξ) X₀ := by
  obtain ⟨_, -, hsub, hlip₀, -⟩ := hR.exists_open_dyn_lipschitz ξ; exact hlip₀.mono hsub
/-- `Lf`-Lipschitzness of `f₁(·, ξ)` restricted to `X₀`. -/
theorem HasDynamicalCostRegularity.lipschitzOnWith_f₁
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ f₁ x ξ) X₀ := by
  obtain ⟨_, -, hsub, -, hlip₁, -⟩ := hR.exists_open_dyn_lipschitz ξ; exact hlip₁.mono hsub
/-- `Lf`-Lipschitzness of `D_x f₀(·, ξ)` restricted to `X₀`. -/
theorem HasDynamicalCostRegularity.lipschitzOnWith_fderiv_f₀
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₀ y ξ) x) X₀ := by
  obtain ⟨_, -, hsub, -, -, hlipD₀, -⟩ := hR.exists_open_dyn_lipschitz ξ; exact hlipD₀.mono hsub
/-- `Lf`-Lipschitzness of `D_x f₁(·, ξ)` restricted to `X₀`. -/
theorem HasDynamicalCostRegularity.lipschitzOnWith_fderiv_f₁
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal Lf) (fun x ↦ fderiv ℝ (fun y ↦ f₁ y ξ) x) X₀ := by
  obtain ⟨_, -, hsub, -, -, -, hlipD₁⟩ := hR.exists_open_dyn_lipschitz ξ; exact hlipD₁.mono hsub
/-- `LF'`-Lipschitzness of `F(·, ξ)` restricted to `X₀`. -/
theorem HasDynamicalCostRegularity.lipschitzOnWith_cost
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal LF') (fun x ↦ F x ξ) X₀ := by
  obtain ⟨_, -, hsub, hlipF, -⟩ := hR.exists_open_cost_lipschitz ξ; exact hlipF.mono hsub
/-- `LF'`-Lipschitzness of `D_x F(·, ξ)` restricted to `X₀`. -/
theorem HasDynamicalCostRegularity.lipschitzOnWith_fderiv_cost
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal LF') (fun x ↦ fderiv ℝ (fun y ↦ F y ξ) x) X₀ := by
  obtain ⟨_, -, hsub, -, hlipDF⟩ := hR.exists_open_cost_lipschitz ξ; exact hlipDF.mono hsub

end RegAccessors

/-- Combined right-hand side Lipschitz constant $L_f' := L_f \sqrt{(1 + 2 r_\psi)^2 + 1}$. -/
noncomputable def rhsLipschitzConst (Lf rψ : ℝ) : ℝ := Lf * Real.sqrt ((1 + 2 * rψ) ^ 2 + 1)
theorem rhsLipschitzConst_def (Lf rψ : ℝ) :
    rhsLipschitzConst Lf rψ = Lf * Real.sqrt ((1 + 2 * rψ) ^ 2 + 1) := rfl
@[simp, grind =]
theorem rhsLipschitzConst_apply (Lf rψ : ℝ) :
    rhsLipschitzConst Lf rψ = Lf * Real.sqrt ((1 + 2 * rψ) ^ 2 + 1) := rfl
/-- Positivity of `rhsLipschitzConst Lf rψ` whenever `0 < Lf`. -/
theorem rhsLipschitzConst_pos {Lf : ℝ} (hLf : 0 < Lf) (rψ : ℝ) :
    0 < rhsLipschitzConst Lf rψ := by
  rw [rhsLipschitzConst_def]; exact mul_pos hLf (Real.sqrt_pos.mpr (by positivity))
/-- Unconditional dominance `Lf ≤ rhsLipschitzConst Lf rψ` for `0 ≤ Lf`. -/
theorem le_rhsLipschitzConst {Lf : ℝ} (hLf : 0 ≤ Lf) (rψ : ℝ) :
    Lf ≤ rhsLipschitzConst Lf rψ := by
  rw [rhsLipschitzConst_def]
  nlinarith [Real.one_le_sqrt.mpr (by nlinarith : 1 ≤ (1 + 2 * rψ) ^ 2 + 1)]
/-- Dominance `Lf * (1 + 2 * rψ) ≤ rhsLipschitzConst Lf rψ` for `0 ≤ Lf`. -/
theorem mul_one_add_two_le_rhsLipschitzConst {Lf : ℝ} (hLf : 0 ≤ Lf) (rψ : ℝ) :
    Lf * (1 + 2 * rψ) ≤ rhsLipschitzConst Lf rψ := by
  rw [rhsLipschitzConst_def]; refine mul_le_mul_of_nonneg_left ?_ hLf
  exact (le_abs_self _).trans
    ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt (by linarith)))

/-- Strict inequality `Lf < rhsLipschitzConst Lf rψ` when `0 < Lf` and `0 ≤ rψ`. -/
theorem lt_rhsLipschitzConst {Lf rψ : ℝ} (hLf : 0 < Lf) (hrψ : 0 ≤ rψ) :
    Lf < rhsLipschitzConst Lf rψ := by
  rw [rhsLipschitzConst_def]
  have hgt : 1 < Real.sqrt ((1 + 2 * rψ) ^ 2 + 1) := by
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by nlinarith)
  nlinarith

private lemma cauchy_schwarz_two (c a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c * a + b ≤ Real.sqrt (c ^ 2 + 1) * Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ c * a + b), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c * b - a)])

private lemma norm_le_of_sub_le {E : Type*} [SeminormedAddCommGroup E] {a b : E} {c d : ℝ}
    (h1 : ‖a - b‖ ≤ c) (h2 : ‖b‖ ≤ d) : ‖a‖ ≤ c + d := by
  calc ‖a‖ = ‖(a - b) + b‖ := by abel_nf
    _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
    _ ≤ c + d := add_le_add h1 h2

private lemma norm_affine_op_sub_le {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {Lf rψ ε dx : ℝ}
    (hLf : 0 ≤ Lf) (hrψ : 0 ≤ rψ) (hε : 0 ≤ ε) (hdx : 0 ≤ dx)
    {a₁ a₂ : V} {B₁ B₂ : U →L[ℝ] V} {u₁ u₂ : U}
    (ha : ‖a₁ - a₂‖ ≤ Lf * dx) (hB : ‖B₁ - B₂‖ ≤ Lf * dx)
    (hB₂ : ‖B₂‖ ≤ Lf + ε) (hu₁ : ‖u₁‖ ≤ 2 * rψ) :
    ‖(a₁ + B₁ u₁) - (a₂ + B₂ u₂)‖ ≤
      (rhsLipschitzConst Lf rψ + ε) * Real.sqrt (dx ^ 2 + ‖u₁ - u₂‖ ^ 2) := by
  have h1 : ‖(B₁ - B₂) u₁‖ ≤ Lf * (2 * rψ) * dx :=
    ((B₁ - B₂).le_opNorm u₁).trans ((mul_le_mul hB hu₁ (norm_nonneg _)
      (mul_nonneg hLf hdx)).trans_eq (by ring))
  have h2 : ‖B₂ (u₁ - u₂)‖ ≤ (Lf + ε) * ‖u₁ - u₂‖ :=
    (B₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))
  have hcs := mul_le_mul_of_nonneg_left
    (cauchy_schwarz_two (1 + 2 * rψ) dx ‖u₁ - u₂‖ hdx (norm_nonneg _) (by positivity)) hLf
  rw [← mul_assoc, ← rhsLipschitzConst_def] at hcs
  have hu_le : ‖u₁ - u₂‖ ≤ Real.sqrt (dx ^ 2 + ‖u₁ - u₂‖ ^ 2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg dx]))
  have hdec : (a₁ + B₁ u₁) - (a₂ + B₂ u₂) = (a₁ - a₂) + (B₁ - B₂) u₁ + B₂ (u₁ - u₂) := by
    simp only [sub_apply, map_sub]; abel
  rw [hdec]; refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hu_le hε]

private lemma withLp_two_dist_eq {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    (p₁ p₂ : WithLp 2 (α × β)) :
    dist p₁ p₂ = Real.sqrt (‖p₁.fst - p₂.fst‖ ^ 2 + ‖p₁.snd - p₂.snd‖ ^ 2) := by
  rw [dist_eq_norm, WithLp.prod_norm_eq_add (by simp), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, WithLp.sub_fst, WithLp.sub_snd, Real.rpow_two]

/-- Explicit Fréchet derivative of `y ↦ affineControlRHS f₀ f₁ y u ξ` at `x`. -/
theorem hasFDerivAt_affineControlRHS {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x : StateSpace n} {ξ : Ξ} (hf₀ : DifferentiableAt ℝ (fun y ↦ f₀ y ξ) x)
    (hf₁ : DifferentiableAt ℝ (fun y ↦ f₁ y ξ) x) (u : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y ↦ affineControlRHS f₀ f₁ y u ξ)
      (fderiv ℝ (fun y ↦ f₀ y ξ) x + (fderiv ℝ (fun y ↦ f₁ y ξ) x).flip u) x := by
  have happ := hf₁.hasFDerivAt.clm_apply (hasFDerivAt_const u x)
  simp only [ContinuousLinearMap.comp_zero, zero_add] at happ; exact hf₀.hasFDerivAt.add happ

/-- State Fréchet derivative formula
$D_x f(x, u, \xi) = D_x f_0(x, \xi) + (D_x f_1(x, \xi))(\cdot) u$. -/
theorem fderiv_affineControlRHS {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x : StateSpace n} {ξ : Ξ} (hf₀ : DifferentiableAt ℝ (fun y ↦ f₀ y ξ) x)
    (hf₁ : DifferentiableAt ℝ (fun y ↦ f₁ y ξ) x) (u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y u ξ) x =
      fderiv ℝ (fun y ↦ f₀ y ξ) x + (fderiv ℝ (fun y ↦ f₁ y ξ) x).flip u :=
  (hasFDerivAt_affineControlRHS hf₀ hf₁ u).fderiv

private lemma opNorm_flip_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : E →L[ℝ] F →L[ℝ] G) (u : F) : ‖T.flip u‖ ≤ ‖T‖ * ‖u‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    ((T v).le_opNorm u).trans ((mul_le_mul_of_nonneg_right (T.le_opNorm v)
      (norm_nonneg u)).trans_eq (by ring))

section RHSBounds

variable {n m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}

/-- Joint Euclidean-product Lipschitz bound for `(x, u) ↦ affineControlRHS f₀ f₁ x u ξ` on
`X₀ × Metric.closedBall 0 (2 * rψ)` with constant `rhsLipschitzConst Lf rψ`. -/
theorem norm_affineControlRHS_sub_le (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hrψ : 0 ≤ rψ) {x₁ x₂ : StateSpace n} (hx₁ : x₁ ∈ X₀) (hx₂ : x₂ ∈ X₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : ‖u₁‖ ≤ 2 * rψ) (ξ : Ξ) :
    ‖affineControlRHS f₀ f₁ x₁ u₁ ξ - affineControlRHS f₀ f₁ x₂ u₂ ξ‖ ≤
      rhsLipschitzConst Lf rψ * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by
  simpa only [affineControlRHS_apply, add_zero] using norm_affine_op_sub_le hR.lf_pos.le hrψ le_rfl
    (norm_nonneg (x₁ - x₂))
    (by simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
          (hR.lipschitzOnWith_f₀ ξ).norm_sub_le hx₁ hx₂)
    (by simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
          (hR.lipschitzOnWith_f₁ ξ).norm_sub_le hx₁ hx₂)
    ((hR.norm_f₁_le hx₂ ξ).trans_eq (add_zero Lf).symm) hu₁

/-- Joint `LipschitzOnWith` of `(x, u) ↦ affineControlRHS f₀ f₁ x u ξ` on the Hilbert product set
`{p : WithLp 2 (StateSpace n × EuclideanSpace ℝ (Fin m)) | p.fst ∈ X₀ ∧ ‖p.snd‖ ≤ 2 * rψ}`
with constant `rhsLipschitzConst Lf rψ`. -/
theorem lipschitzOnWith_affineControlRHS (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hrψ : 0 ≤ rψ) (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal (rhsLipschitzConst Lf rψ))
      (fun p : WithLp 2 (StateSpace n × EuclideanSpace ℝ (Fin m)) ↦
        affineControlRHS f₀ f₁ p.fst p.snd ξ)
      {p | p.fst ∈ X₀ ∧ p.snd ∈ Metric.closedBall 0 (2 * rψ)} := by
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [dist_eq_norm, withLp_two_dist_eq,
    Real.coe_toNNReal _ (rhsLipschitzConst_pos hR.lf_pos rψ).le]
  exact norm_affineControlRHS_sub_le hR hrψ hp₁.1 hp₂.1 (mem_closedBall_zero_iff.mp hp₁.2) ξ

/-- Joint Euclidean-product Lipschitz bound for `(x, u) ↦ D_x f(x, u, ξ)` on
`X₀ × Metric.closedBall 0 (2 * rψ)` with constant `rhsLipschitzConst Lf rψ`. -/
theorem norm_fderiv_affineControlRHS_sub_le (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (hrψ : 0 ≤ rψ) {x₁ x₂ : StateSpace n} (hx₁ : x₁ ∈ X₀) (hx₂ : x₂ ∈ X₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : ‖u₁‖ ≤ 2 * rψ) (ξ : Ξ) :
    ‖fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y u₁ ξ) x₁ -
      fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y u₂ ξ) x₂‖ ≤
      rhsLipschitzConst Lf rψ * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖u₁ - u₂‖ ^ 2) := by
  have hdf₀ := (hR.contDiff_f₀ ξ).differentiable one_ne_zero
  have hdf₁ := (hR.contDiff_f₁ ξ).differentiable one_ne_zero
  rw [fderiv_affineControlRHS (hdf₀ x₁) (hdf₁ x₁) u₁,
    fderiv_affineControlRHS (hdf₀ x₂) (hdf₁ x₂) u₂]
  let flipLI := ContinuousLinearMap.flipₗᵢ ℝ (StateSpace n) (EuclideanSpace ℝ (Fin m))
    (StateSpace n)
  simpa only [add_zero] using norm_affine_op_sub_le hR.lf_pos.le hrψ le_rfl (norm_nonneg (x₁ - x₂))
    (by simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
          (hR.lipschitzOnWith_fderiv_f₀ ξ).norm_sub_le hx₁ hx₂)
    (by rw [show (fderiv ℝ (fun y ↦ f₁ y ξ) x₁).flip - (fderiv ℝ (fun y ↦ f₁ y ξ) x₂).flip =
            flipLI (fderiv ℝ (fun y ↦ f₁ y ξ) x₁ - fderiv ℝ (fun y ↦ f₁ y ξ) x₂) from rfl,
          LinearIsometryEquiv.norm_map]
        simpa only [Real.coe_toNNReal _ hR.lf_pos.le] using
          (hR.lipschitzOnWith_fderiv_f₁ ξ).norm_sub_le hx₁ hx₂)
    (by rw [show (fderiv ℝ (fun y ↦ f₁ y ξ) x₂).flip =
            flipLI (fderiv ℝ (fun y ↦ f₁ y ξ) x₂) from rfl, LinearIsometryEquiv.norm_map]
        exact (hR.norm_fderiv_f₁_le hx₂ ξ).trans_eq (add_zero Lf).symm) hu₁

/-- Joint `LipschitzOnWith` of `(x, u) ↦ D_x f(x, u, ξ)` on the Hilbert product set
`{p : WithLp 2 (StateSpace n × EuclideanSpace ℝ (Fin m)) | p.fst ∈ X₀ ∧ ‖p.snd‖ ≤ 2 * rψ}`
with constant `rhsLipschitzConst Lf rψ`. -/
theorem lipschitzOnWith_fderiv_affineControlRHS
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 ≤ rψ) (ξ : Ξ) :
    LipschitzOnWith (Real.toNNReal (rhsLipschitzConst Lf rψ))
      (fun p : WithLp 2 (StateSpace n × EuclideanSpace ℝ (Fin m)) ↦
        fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y p.snd ξ) p.fst)
      {p | p.fst ∈ X₀ ∧ p.snd ∈ Metric.closedBall 0 (2 * rψ)} := by
  refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rw [dist_eq_norm, withLp_two_dist_eq,
    Real.coe_toNNReal _ (rhsLipschitzConst_pos hR.lf_pos rψ).le]
  exact norm_fderiv_affineControlRHS_sub_le hR hrψ hp₁.1 hp₂.1 (mem_closedBall_zero_iff.mp hp₁.2) ξ

/-- **Open-neighborhood joint Lipschitz regularity**: for every `ε > 0` and every `ξ : Ξ`, there
exists an open neighborhood `U₁ ⊇ X₀` on which both `(x, u) ↦ affineControlRHS f₀ f₁ x u ξ` and
`(x, u) ↦ D_x f(x, u, ξ)` are `(rhsLipschitzConst Lf rψ + ε)`-Lipschitz on
`U₁ × Metric.closedBall 0 (2 * rψ)`. -/
theorem exists_open_nhds_lipschitzOnWith_affineControlRHS_add
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hrψ : 0 ≤ rψ) {ε : ℝ} (hε : 0 < ε)
    (ξ : Ξ) :
    ∃ U₁ : Set (StateSpace n), IsOpen U₁ ∧ X₀ ⊆ U₁ ∧
      LipschitzOnWith (Real.toNNReal (rhsLipschitzConst Lf rψ + ε))
        (fun p : WithLp 2 (StateSpace n × EuclideanSpace ℝ (Fin m)) ↦
          affineControlRHS f₀ f₁ p.fst p.snd ξ)
        {p | p.fst ∈ U₁ ∧ p.snd ∈ Metric.closedBall 0 (2 * rψ)} ∧
      LipschitzOnWith (Real.toNNReal (rhsLipschitzConst Lf rψ + ε))
        (fun p : WithLp 2 (StateSpace n × EuclideanSpace ℝ (Fin m)) ↦
          fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y p.snd ξ) p.fst)
        {p | p.fst ∈ U₁ ∧ p.snd ∈ Metric.closedBall 0 (2 * rψ)} := by
  obtain ⟨U₀, hU₀_open, hsub, hlip0, hlip1, hlipD0, hlipD1⟩ := hR.exists_open_dyn_lipschitz ξ
  have hLf := hR.lf_pos; have hLf'_pos := rhsLipschitzConst_pos hLf rψ
  let flipLI := ContinuousLinearMap.flipₗᵢ ℝ (StateSpace n) (EuclideanSpace ℝ (Fin m))
    (StateSpace n)
  refine ⟨U₀ ∩ Metric.thickening (ε / Lf) X₀, hU₀_open.inter Metric.isOpen_thickening,
    subset_inter hsub (Metric.self_subset_thickening (div_pos hε hLf) X₀), ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
    rw [dist_eq_norm, withLp_two_dist_eq, Real.coe_toNNReal _ (by positivity)]
    obtain ⟨z, hzX, hxz⟩ := Metric.mem_thickening_iff.mp hp₂.1.2
    have hf1_z : ‖f₁ p₂.fst ξ - f₁ z ξ‖ ≤ ε :=
      (by simpa only [Real.coe_toNNReal _ hLf.le] using
        hlip1.norm_sub_le hp₂.1.1 (hsub hzX) : _ ≤ _).trans
        ((mul_le_mul_of_nonneg_left (dist_eq_norm p₂.fst z ▸ hxz).le hLf.le).trans_eq
          (mul_div_cancel₀ ε hLf.ne'))
    exact norm_affine_op_sub_le hLf.le hrψ hε.le (norm_nonneg (p₁.fst - p₂.fst))
      (by simpa only [Real.coe_toNNReal _ hLf.le] using hlip0.norm_sub_le hp₁.1.1 hp₂.1.1)
      (by simpa only [Real.coe_toNNReal _ hLf.le] using hlip1.norm_sub_le hp₁.1.1 hp₂.1.1)
      ((norm_le_of_sub_le hf1_z (hR.norm_f₁_le hzX ξ)).trans_eq (add_comm _ _))
      (mem_closedBall_zero_iff.mp hp₁.2)
  · refine LipschitzOnWith.of_dist_le_mul fun p₁ hp₁ p₂ hp₂ ↦ ?_
    rw [dist_eq_norm, withLp_two_dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hdf₀ := (hR.contDiff_f₀ ξ).differentiable one_ne_zero
    have hdf₁ := (hR.contDiff_f₁ ξ).differentiable one_ne_zero
    rw [fderiv_affineControlRHS (hdf₀ p₁.fst) (hdf₁ p₁.fst) p₁.snd,
      fderiv_affineControlRHS (hdf₀ p₂.fst) (hdf₁ p₂.fst) p₂.snd]
    obtain ⟨z, hzX, hxz⟩ := Metric.mem_thickening_iff.mp hp₂.1.2
    have hd1_z : ‖fderiv ℝ (fun y ↦ f₁ y ξ) p₂.fst - fderiv ℝ (fun y ↦ f₁ y ξ) z‖ ≤ ε :=
      (by simpa only [Real.coe_toNNReal _ hLf.le] using
        hlipD1.norm_sub_le hp₂.1.1 (hsub hzX) : _ ≤ _).trans
        ((mul_le_mul_of_nonneg_left (dist_eq_norm p₂.fst z ▸ hxz).le hLf.le).trans_eq
          (mul_div_cancel₀ ε hLf.ne'))
    exact norm_affine_op_sub_le hLf.le hrψ hε.le (norm_nonneg (p₁.fst - p₂.fst))
      (by simpa only [Real.coe_toNNReal _ hLf.le] using hlipD0.norm_sub_le hp₁.1.1 hp₂.1.1)
      (by rw [show (fderiv ℝ (fun y ↦ f₁ y ξ) p₁.fst).flip -
              (fderiv ℝ (fun y ↦ f₁ y ξ) p₂.fst).flip =
              flipLI (fderiv ℝ (fun y ↦ f₁ y ξ) p₁.fst - fderiv ℝ (fun y ↦ f₁ y ξ) p₂.fst) from rfl,
            LinearIsometryEquiv.norm_map]
          simpa only [Real.coe_toNNReal _ hLf.le] using hlipD1.norm_sub_le hp₁.1.1 hp₂.1.1)
      (by rw [show (fderiv ℝ (fun y ↦ f₁ y ξ) p₂.fst).flip =
              flipLI (fderiv ℝ (fun y ↦ f₁ y ξ) p₂.fst) from rfl, LinearIsometryEquiv.norm_map]
          exact (norm_le_of_sub_le hd1_z (hR.norm_fderiv_f₁_le hzX ξ)).trans_eq (add_comm _ _))
      (mem_closedBall_zero_iff.mp hp₁.2)

/-- Linear growth estimate `‖f(x, u, ξ)‖ ≤ rhsLipschitzConst Lf rψ * (‖x‖ + 2 * rψ + 1)` on `X₀`
for `0 ∈ X₀` and `‖u‖ ≤ 2 * rψ`. -/
theorem norm_affineControlRHS_le (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    (h0 : (0 : StateSpace n) ∈ X₀) (hrψ : 0 ≤ rψ)
    {x : StateSpace n} (hx : x ∈ X₀) {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 2 * rψ) (ξ : Ξ) :
    ‖affineControlRHS f₀ f₁ x u ξ‖ ≤ rhsLipschitzConst Lf rψ * (‖x‖ + 2 * rψ + 1) := by
  have hf₀_sub : ‖f₀ x ξ - f₀ 0 ξ‖ ≤ Lf * ‖x‖ := by
    simpa only [Real.coe_toNNReal _ hR.lf_pos.le, sub_zero] using
      (hR.lipschitzOnWith_f₀ ξ).norm_sub_le hx h0
  have hf₀_le : ‖f₀ x ξ‖ ≤ Lf * (‖x‖ + 1) :=
    (norm_le_of_sub_le hf₀_sub (hR.norm_f₀_zero_le ξ)).trans_eq (by ring)
  have hf₁_le : ‖f₁ x ξ u‖ ≤ Lf * (2 * rψ) :=
    ((f₁ x ξ).le_opNorm u).trans (mul_le_mul (hR.norm_f₁_le hx ξ) hu (norm_nonneg _) hR.lf_pos.le)
  exact ((norm_add_le (f₀ x ξ) (f₁ x ξ u)).trans
    ((add_le_add hf₀_le hf₁_le).trans_eq (by ring))).trans
    (mul_le_mul_of_nonneg_right (le_rhsLipschitzConst hR.lf_pos.le rψ) (by positivity))

/-- Uniform operator-norm bound `‖D_x f(x, u, ξ)‖ ≤ rhsLipschitzConst Lf rψ` on `X₀` for
`‖u‖ ≤ 2 * rψ`. -/
theorem norm_fderiv_affineControlRHS_le (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF')
    {x : StateSpace n} (hx : x ∈ X₀) {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≤ 2 * rψ) (ξ : Ξ) :
    ‖fderiv ℝ (fun y ↦ affineControlRHS f₀ f₁ y u ξ) x‖ ≤ rhsLipschitzConst Lf rψ := by
  rw [fderiv_affineControlRHS ((hR.contDiff_f₀ ξ).differentiable one_ne_zero x)
    ((hR.contDiff_f₁ ξ).differentiable one_ne_zero x) u]
  calc ‖fderiv ℝ (fun y ↦ f₀ y ξ) x + (fderiv ℝ (fun y ↦ f₁ y ξ) x).flip u‖
    _ ≤ ‖fderiv ℝ (fun y ↦ f₀ y ξ) x‖ + ‖(fderiv ℝ (fun y ↦ f₁ y ξ) x).flip u‖ := norm_add_le _ _
    _ ≤ Lf + ‖fderiv ℝ (fun y ↦ f₁ y ξ) x‖ * ‖u‖ :=
        add_le_add (hR.norm_fderiv_f₀_le hx ξ) (opNorm_flip_le _ _)
    _ ≤ Lf + Lf * (2 * rψ) :=
        add_le_add le_rfl (mul_le_mul (hR.norm_fderiv_f₁_le hx ξ) hu (norm_nonneg _) hR.lf_pos.le)
    _ ≤ rhsLipschitzConst Lf rψ := by
        linarith [mul_one_add_two_le_rhsLipschitzConst hR.lf_pos.le rψ]

end RHSBounds
end DynamicalCostRegularity

/-! ### 6. Global Lipschitz Construction of `HasInvariantCompactTube` -/

section GlobalLipschitzTube

/-- **Global Lipschitz tube construction**: if `f₀(·, ξ)` and `f₁(·, ξ)` are globally
`Lf`-Lipschitz with `‖f₀ 0 ξ‖ ≤ Lf`, `‖f₁ x ξ‖ ≤ Lf`, and `‖x₀ ξ‖ ≤ V₀`, then the closed Euclidean
ball of radius `(1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ)` is an invariant compact
convex state tube satisfying `HasInvariantCompactTube`. -/
theorem hasInvariantCompactTube_of_global_lipschitz {n m : ℕ} {Ξ : Type*}
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {x₀ : Ξ → StateSpace n} {Lf rψ V₀ : ℝ}
    (hLf : 0 < Lf) (hrψ : 0 < rψ) (hV₀ : 0 ≤ V₀)
    (hlip₀ : ∀ ξ, LipschitzWith (Real.toNNReal Lf) (fun x ↦ f₀ x ξ))
    (hlip₁ : ∀ ξ, LipschitzWith (Real.toNNReal Lf) (fun x ↦ f₁ x ξ))
    (hf₀_zero : ∀ ξ, ‖f₀ 0 ξ‖ ≤ Lf) (hf₁_bdd : ∀ x ξ, ‖f₁ x ξ‖ ≤ Lf)
    (hx₀ : ∀ ξ, ‖x₀ ξ‖ ≤ V₀) :
    HasInvariantCompactTube f₀ f₁ x₀ rψ
      (Metric.closedBall (0 : StateSpace n)
        ((1 + 2 * rψ + V₀) * Real.exp (rhsLipschitzConst Lf rψ))) := by
  set Lf' := rhsLipschitzConst Lf rψ
  have hLf' : 0 < Lf' := rhsLipschitzConst_pos hLf rψ
  set R : ℝ := (1 + 2 * rψ + V₀) * Real.exp Lf'
  refine ⟨convex_closedBall 0 R, isCompact_closedBall 0 R,
    Metric.mem_closedBall_self (by positivity), fun ξ u hu ↦ ?_⟩
  let g : ℝ → StateSpace n → StateSpace n := fun t x ↦ affineControlRHS f₀ f₁ x (u t) ξ
  have hu_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ‖u t‖ ≤ 2 * rψ :=
    ae_Icc_norm_le_of_mem_lInftyOpenBall hu
  have hu_asm : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [← restrict_Ioo_eq_restrict_Icc]; exact Lp.aestronglyMeasurable u
  have hg_lip : ODE.IsCaratheodoryLipschitzOn g 0 1 (fun _ ↦ Lf') := by
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ hLf'.le, fun x ↦
        aestronglyMeasurable_const.add ((f₁ x ξ).continuous.comp_aestronglyMeasurable hu_asm),
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
        ((f₁ 0 ξ).integrable_comp (integrableOn_Icc_of_control u).1), ?_⟩
    filter_upwards [hu_ae] with t hut x y
    have h0 : ‖f₀ x ξ - f₀ y ξ‖ ≤ Lf * ‖x - y‖ := by
      simpa only [Real.coe_toNNReal _ hLf.le] using (hlip₀ ξ).norm_sub_le x y
    have hd : ‖f₁ x ξ - f₁ y ξ‖ ≤ Lf * ‖x - y‖ := by
      simpa only [Real.coe_toNNReal _ hLf.le] using (hlip₁ ξ).norm_sub_le x y
    have h1 : ‖(f₁ x ξ - f₁ y ξ) (u t)‖ ≤ Lf * (2 * rψ) * ‖x - y‖ :=
      ((f₁ x ξ - f₁ y ξ).le_opNorm _).trans
        ((mul_le_mul hd hut (norm_nonneg _) (by positivity)).trans_eq (by ring))
    calc ‖g t x - g t y‖
      _ = ‖(f₀ x ξ - f₀ y ξ) + (f₁ x ξ - f₁ y ξ) (u t)‖ := by
          simp only [g, affineControlRHS_apply, sub_apply]; abel_nf
      _ ≤ ‖f₀ x ξ - f₀ y ξ‖ + ‖(f₁ x ξ - f₁ y ξ) (u t)‖ := norm_add_le _ _
      _ ≤ Lf * (1 + 2 * rψ) * ‖x - y‖ := by linarith
      _ ≤ Lf' * ‖x - y‖ := mul_le_mul_of_nonneg_right
          (mul_one_add_two_le_rhsLipschitzConst hLf.le rψ) (norm_nonneg _)
  set x := hg_lip.forwardSol (x₀ ξ)
  have hx_cont : ContinuousOn x (Icc 0 1) := hg_lip.continuousOn_forwardSol (x₀ ξ)
  refine ⟨x, ⟨hx_cont, hg_lip.forwardSol_eq_add_intervalIntegral (x₀ ξ)⟩, ?_⟩
  have hy_cont : ContinuousOn (fun t ↦ ‖x t‖ + 2 * rψ + 1) (Icc 0 1) :=
    (hx_cont.norm.add continuousOn_const).add continuousOn_const
  have hgronwall_hyp : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖x t‖ + 2 * rψ + 1 ≤
        (1 + 2 * rψ + V₀) + ∫ s in (0 : ℝ)..t, Lf' * (‖x s‖ + 2 * rψ + 1) := by
    intro t ht
    have hdom_int : IntervalIntegrable (fun s ↦ Lf' * (‖x s‖ + 2 * rψ + 1)) volume 0 t :=
      ((hy_cont.const_mul Lf').mono
        (uIcc_of_le ht.1 ▸ Icc_subset_Icc_right ht.2)).intervalIntegrable
    have hpt : ∀ᵐ s, s ∈ Ioc (0 : ℝ) t → ‖g s (x s)‖ ≤ Lf' * (‖x s‖ + 2 * rψ + 1) := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hsu hst
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hst.1.le, hst.2.trans ht.2⟩
      have hsub : ‖f₀ (x s) ξ - f₀ 0 ξ‖ ≤ Lf * ‖x s‖ := by
        simpa only [Real.coe_toNNReal _ hLf.le, sub_zero] using (hlip₀ ξ).norm_sub_le (x s) 0
      have hf₀_x : ‖f₀ (x s) ξ‖ ≤ Lf * (‖x s‖ + 1) :=
        (norm_le_of_sub_le hsub (hf₀_zero ξ)).trans_eq (by ring)
      have hf₁_x : ‖f₁ (x s) ξ (u s)‖ ≤ Lf * (2 * rψ) :=
        ((f₁ (x s) ξ).le_opNorm _).trans
          (mul_le_mul (hf₁_bdd (x s) ξ) (hsu hsIcc) (norm_nonneg _) hLf.le)
      exact ((norm_add_le (f₀ (x s) ξ) (f₁ (x s) ξ (u s))).trans
        ((add_le_add hf₀_x hf₁_x).trans_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right (le_rhsLipschitzConst hLf.le rψ) (by positivity))
    have hxt : x t = x₀ ξ + ∫ s in (0 : ℝ)..t, g s (x s) :=
      hg_lip.forwardSol_eq_add_intervalIntegral (x₀ ξ) t ht
    have hnorm_xt : ‖x t‖ ≤ V₀ + ∫ s in (0 : ℝ)..t, Lf' * (‖x s‖ + 2 * rψ + 1) := by
      rw [hxt]
      exact (norm_add_le _ _).trans (add_le_add (hx₀ ξ)
        (intervalIntegral.norm_integral_le_of_norm_le ht.1 hpt hdom_int))
    linarith
  have hgronwall := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hy_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hLf'.le) hgronwall_hyp
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Metric.mem_closedBall, dist_zero_right]
  have hbound := hgronwall t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
  have h1 : ‖x t‖ + 2 * rψ + 1 ≤ R := hbound.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hLf'.le ht.2)) (by positivity))
  linarith

end GlobalLipschitzTube

/-! ### 7. Nontrivial Positive/Negative Witnesses and Open-Neighborhood Counterexample -/

section Witnesses

private abbrev singleState1 (c : ℝ) : StateSpace 1 :=
  PiLp.single 2 (β := fun _ : Fin 1 ↦ ℝ) 0 c

private noncomputable def constControl1 (c : ℝ) : ControlSpace 1 :=
  MemLp.toLp (fun _ : ℝ ↦ singleState1 c)
    (memLp_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (p := 2) (singleState1 c))

private lemma norm_constControl1 (c : ℝ) : ‖constControl1 c‖ = |c| := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hae := MemLp.coeFn_toLp (μ := μ) (memLp_const (p := 2) (singleState1 c))
  rw [Lp.norm_def, show eLpNorm (constControl1 c) 2 μ =
    eLpNorm (fun _ : ℝ ↦ singleState1 c) 2 μ from eLpNorm_congr_ae hae,
    eLpNorm_const (c := singleState1 c) (by norm_num) (by simp [μ])]
  simp [μ, singleState1, PiLp.norm_single]

private lemma lipschitzWith_one_neg_state1 : LipschitzWith 1 (fun x : StateSpace 1 ↦ -x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show -x - -y = -(x - y) by abel, norm_neg]

/-- Nontrivial positive witness for `IsBoundedControlRegularizer` on `ControlSpace 1` with an
active nonzero control in the effective domain. -/
theorem exists_isBoundedControlRegularizer_witness :
    ∃ (ψ : ControlSpace 1 → EReal) (rψ : ℝ),
      IsBoundedControlRegularizer ψ rψ ∧ ∃ u : ControlSpace 1, u ≠ 0 ∧ ψ u ≠ ⊤ := by
  refine ⟨sparsityRegularizer 1 1 1, 1, isBoundedControlRegularizer_sparsityRegularizer 1 1 1,
    constControl1 (1 / 2), fun h0 ↦ ?_, ?_⟩
  · have hn := congrArg norm h0; rw [norm_constControl1, norm_zero] at hn; norm_num at hn
  · rw [sparsityRegularizer_ne_top_iff, mem_lInftyClosedBall_iff]; refine ⟨zero_le_one, ?_⟩
    let μ := volume.restrict (Ioo (0 : ℝ) 1)
    have hae := MemLp.coeFn_toLp (μ := μ) (memLp_const (p := 2) (singleState1 (1 / 2)))
    rw [show eLpNorm (constControl1 (1 / 2)) ⊤ μ =
      eLpNorm (fun _ : ℝ ↦ singleState1 (1 / 2)) ⊤ μ from eLpNorm_congr_ae hae,
      eLpNorm_exponent_top aestronglyMeasurable_const]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun _ ↦ ?_)
    rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, singleState1, PiLp.norm_single]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Nontrivial negative witness for `IsBoundedControlRegularizer` on `ControlSpace 1`: the
identically zero functional fails `IsBoundedControlRegularizer` for every radius `rψ`. -/
theorem exists_not_isBoundedControlRegularizer_witness :
    ∃ ψ : ControlSpace 1 → EReal,
      (∃ u : ControlSpace 1, ψ u ≠ ⊤) ∧ ∀ rψ : ℝ, ¬ IsBoundedControlRegularizer ψ rψ := by
  refine ⟨fun _ ↦ 0, ⟨0, EReal.coe_ne_top 0⟩, fun rψ hψ ↦ ?_⟩
  have hr : 0 < rψ := hψ.rψ_pos
  have hle := norm_le_of_mem_lInftyClosedBall
    (hψ.mem_lInftyClosedBall (u := constControl1 (rψ + 1)) (EReal.coe_ne_top 0))
  rw [norm_constControl1, abs_of_pos (by linarith)] at hle; linarith

/-- Nontrivial positive witness for `HasInvariantCompactTube` on `StateSpace 1` and `Ξ = ℝ`. -/
theorem exists_hasInvariantCompactTube_witness :
    ∃ (f₀ : StateSpace 1 → ℝ → StateSpace 1) (f₁ : StateSpace 1 → ℝ → ControlMatrix 1 1)
      (x₀ : ℝ → StateSpace 1) (X₀ : Set (StateSpace 1)),
      HasInvariantCompactTube f₀ f₁ x₀ 1 X₀ := by
  refine ⟨fun x _ ↦ -x, fun _ _ ↦ ContinuousLinearMap.id ℝ (StateSpace 1), fun _ ↦ 0,
    Metric.closedBall 0 ((1 + 2 * 1 + 0) * Real.exp (rhsLipschitzConst 1 1)), ?_⟩
  exact hasInvariantCompactTube_of_global_lipschitz zero_lt_one zero_lt_one le_rfl
    (fun _ ↦ by simpa only [Real.toNNReal_one] using lipschitzWith_one_neg_state1)
    (fun _ ↦ by simpa only [Real.toNNReal_one] using
      (LipschitzWith.const (ContinuousLinearMap.id ℝ (StateSpace 1))).weaken zero_le_one)
    (fun _ ↦ by simp) (fun _ _ ↦ ContinuousLinearMap.norm_id_le) (fun _ ↦ by simp)

/-- Nontrivial negative witness for `HasInvariantCompactTube` on `StateSpace 1` and `Ξ = ℝ`: an
unbounded parameterized initial state admits no compact invariant tube. -/
theorem exists_not_hasInvariantCompactTube_witness :
    ∃ (f₀ : StateSpace 1 → ℝ → StateSpace 1) (f₁ : StateSpace 1 → ℝ → ControlMatrix 1 1)
      (x₀ : ℝ → StateSpace 1),
      ∀ X₀ : Set (StateSpace 1), ¬ HasInvariantCompactTube f₀ f₁ x₀ 1 X₀ := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, singleState1, fun X₀ hX ↦ ?_⟩
  obtain ⟨V₀, hV₀, hbnd⟩ := hX.exists_initial_bound zero_lt_one
  have hspec := hbnd (V₀ + 1)
  rw [singleState1, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)] at hspec; linarith

/-- Nontrivial positive witness for `HasDynamicalCostRegularity` on `StateSpace 1` and `Ξ = ℝ`. -/
theorem exists_hasDynamicalCostRegularity_witness :
    ∃ (f₀ : StateSpace 1 → ℝ → StateSpace 1) (f₁ : StateSpace 1 → ℝ → ControlMatrix 1 1)
      (F : StateSpace 1 → ℝ → ℝ),
      HasDynamicalCostRegularity f₀ f₁ F (Metric.closedBall 0 1) 1 1 := by
  refine ⟨fun x _ ↦ -x, fun _ _ ↦ ContinuousLinearMap.id ℝ (StateSpace 1), fun _ _ ↦ 1, ?_⟩
  rw [hasDynamicalCostRegularity_iff]
  have hderiv_neg : ∀ x : StateSpace 1,
      fderiv ℝ (fun y : StateSpace 1 ↦ -y) x = -ContinuousLinearMap.id ℝ (StateSpace 1) :=
    fun x ↦ (hasFDerivAt_id x).neg.fderiv
  refine ⟨⟨zero_lt_one, zero_lt_one⟩,
    fun _ ↦ ⟨(-ContinuousLinearMap.id ℝ (StateSpace 1)).contDiff, contDiff_const⟩,
    fun _ _ ↦ ⟨measurable_const, measurable_const, measurable_const, measurable_const⟩,
    ⟨fun _ ↦ ⟨univ, isOpen_univ, subset_univ _, ?_⟩, fun _ ↦ by simp, fun _ _ _ ↦ ?_⟩,
    ⟨fun _ _ ↦ zero_le_one, fun _ ↦ contDiff_const, fun _ _ ↦ ⟨measurable_const, measurable_const⟩⟩,
    fun _ ↦ ⟨univ, isOpen_univ, subset_univ _, ?_⟩⟩
  · refine ⟨by simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
        lipschitzWith_one_neg_state1,
      by simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
        (LipschitzWith.const _).weaken zero_le_one, ?_, ?_⟩
    · rw [show (fun x ↦ fderiv ℝ (fun y : StateSpace 1 ↦ -y) x) =
        fun _ ↦ -ContinuousLinearMap.id ℝ (StateSpace 1) from funext hderiv_neg]
      simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
        (LipschitzWith.const _).weaken zero_le_one
    · simp only [fderiv_const_apply]
      simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
        (LipschitzWith.const _).weaken zero_le_one
  · refine ⟨ContinuousLinearMap.norm_id_le, ?_⟩
    rw [fderiv_const_apply, norm_zero]; exact zero_le_one
  · simp only [fderiv_const_apply]
    exact ⟨by simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
        (LipschitzWith.const (1 : ℝ)).weaken zero_le_one,
      by simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
        (LipschitzWith.const (0 : StateSpace 1 →L[ℝ] ℝ)).weaken zero_le_one⟩

/-- Nontrivial negative witness for `HasDynamicalCostRegularity` on `StateSpace 1` and `Ξ = ℝ`:
an unbounded parameter-dependent drift at `0` violates `HasDynamicalCostRegularity` for all
`Lf, LF'`. -/
theorem exists_not_hasDynamicalCostRegularity_witness :
    ∃ (f₀ : StateSpace 1 → ℝ → StateSpace 1) (f₁ : StateSpace 1 → ℝ → ControlMatrix 1 1)
      (F : StateSpace 1 → ℝ → ℝ),
      ∀ Lf LF' : ℝ, ¬ HasDynamicalCostRegularity f₀ f₁ F (Metric.closedBall 0 1) Lf LF' := by
  refine ⟨fun _ ξ ↦ singleState1 ξ, fun _ _ ↦ 0, fun _ _ ↦ 0, fun Lf LF' hR ↦ ?_⟩
  have hLf := hR.lf_pos; have hb := hR.norm_f₀_zero_le (Lf + 1)
  rw [singleState1, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)] at hb; linarith

private lemma norm_state1_eq_abs (x : StateSpace 1) : ‖x‖ = |x 0| := by
  have hx : x = singleState1 (x 0) := by ext i; rw [Fin.eq_zero i]; simp [singleState1]
  conv_lhs => rw [hx]
  simp [singleState1, PiLp.norm_single]

private lemma norm_singleState1 (a : ℝ) : ‖singleState1 a‖ = |a| := by
  rw [norm_state1_eq_abs]; simp [singleState1]

private lemma norm_singleState1_sub (a b : ℝ) : ‖singleState1 a - singleState1 b‖ = |a - b| := by
  rw [norm_state1_eq_abs]; simp [singleState1]

/-- **Counterexample to exact `rhsLipschitzConst` on open neighborhoods**: there exist genuine 1D
carriers (`n = 1`, `m = 1`, `Ξ = Unit`, `rψ = 1 / 2`, `Lf = 1`, `LF' = 1`) jointly satisfying
`HasInvariantCompactTube` and `HasDynamicalCostRegularity`, yet for **every** open set `U₁ ⊇ X₀`,
`(x, u) ↦ affineControlRHS f₀ f₁ x u ()` fails `LipschitzOnWith` with the exact constant
`rhsLipschitzConst 1 (1 / 2)` on `U₁ × Metric.closedBall 0 (2 * (1 / 2))`. -/
theorem not_exists_open_nhds_lipschitzOnWith_rhsLipschitzConst :
    ∃ (f₀ : StateSpace 1 → Unit → StateSpace 1) (f₁ : StateSpace 1 → Unit → ControlMatrix 1 1)
      (F : StateSpace 1 → Unit → ℝ) (x₀ : Unit → StateSpace 1) (X₀ : Set (StateSpace 1)),
      HasInvariantCompactTube f₀ f₁ x₀ (1 / 2) X₀ ∧ HasDynamicalCostRegularity f₀ f₁ F X₀ 1 1 ∧
      ∀ U₁ : Set (StateSpace 1), IsOpen U₁ → X₀ ⊆ U₁ →
        ¬ LipschitzOnWith (Real.toNNReal (rhsLipschitzConst 1 (1 / 2)))
            (fun p : WithLp 2 (StateSpace 1 × EuclideanSpace ℝ (Fin 1)) ↦
              affineControlRHS f₀ f₁ p.fst p.snd ())
            {p | p.fst ∈ U₁ ∧ p.snd ∈ Metric.closedBall 0 (2 * (1 / 2))} := by
  let e1 : StateSpace 1 := singleState1 1
  let c0 : StateSpace 1 →L[ℝ] ℝ := innerSL ℝ e1
  have hc0 : ∀ x : StateSpace 1, c0 x = x 0 := fun x ↦ by
    simp [c0, e1, singleState1, PiLp.inner_apply]
  let L₁ : StateSpace 1 →L[ℝ] ControlMatrix 1 1 :=
    c0.smulRight (ContinuousLinearMap.id ℝ (StateSpace 1))
  have hL₁_norm : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simpa only [L₁, ContinuousLinearMap.smulRight_apply, norm_smul, hc0, Real.norm_eq_abs,
      ← norm_state1_eq_abs, one_mul] using
      mul_le_of_le_one_right (norm_nonneg v) ContinuousLinearMap.norm_id_le
  let f₀ : StateSpace 1 → Unit → StateSpace 1 := fun x _ ↦ singleState1 (-1) - x
  let f₁ : StateSpace 1 → Unit → ControlMatrix 1 1 :=
    fun x _ ↦ (1 + x 0) • ContinuousLinearMap.id ℝ (StateSpace 1)
  let X₀ : Set (StateSpace 1) := (fun c : ℝ ↦ c • e1) '' Icc (-2) 0
  have hf₁_eq : ∀ x ξ, f₁ x ξ = ContinuousLinearMap.id ℝ (StateSpace 1) + L₁ x := fun x _ ↦ by
    ext v; simp [f₁, L₁, hc0, add_smul]
  have hsmul_e1 : ∀ c : ℝ, c • e1 = singleState1 c := fun c ↦ by
    ext i; rw [Fin.eq_zero i]; simp [e1, singleState1]
  refine ⟨f₀, f₁, fun _ _ ↦ 0, fun _ ↦ singleState1 (-1), X₀, ?_, ?_, ?_⟩
  · refine ⟨(convex_Icc (-2 : ℝ) 0).linear_image ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e1),
      isCompact_Icc.image (continuous_id.smul continuous_const),
      ⟨0, ⟨by norm_num, le_rfl⟩, zero_smul ℝ e1⟩, fun _ u _ ↦ ⟨fun _ ↦ singleState1 (-1),
        ⟨continuousOn_const, fun t _ ↦ by simp [affineControlRHS_apply, f₀, f₁, singleState1]⟩,
        Eventually.of_forall fun _ ↦ ⟨-1, ⟨by norm_num, by norm_num⟩, hsmul_e1 (-1)⟩⟩⟩
  · rw [hasDynamicalCostRegularity_iff]
    have hdf₀ : ∀ x, fderiv ℝ (fun y ↦ f₀ y ()) x = -ContinuousLinearMap.id ℝ (StateSpace 1) :=
      fun x ↦ ((hasFDerivAt_const (singleState1 (-1)) x).sub (hasFDerivAt_id x)).fderiv.trans
        (zero_sub _)
    have hdf₁ : ∀ x, fderiv ℝ (fun y ↦ f₁ y ()) x = L₁ := fun x ↦ by
      simp only [hf₁_eq]; exact ((hasFDerivAt_const _ x).add L₁.hasFDerivAt).fderiv.trans
        (zero_add _)
    refine ⟨⟨zero_lt_one, zero_lt_one⟩, fun _ ↦ ⟨contDiff_one_iff_fderiv.mpr
        ⟨fun x ↦ ((hasFDerivAt_const _ x).sub (hasFDerivAt_id x)).differentiableAt,
          by rw [funext hdf₀]; exact continuous_const⟩,
      contDiff_one_iff_fderiv.mpr ⟨fun x ↦ by
        simp only [hf₁_eq]; exact ((hasFDerivAt_const _ x).add L₁.hasFDerivAt).differentiableAt,
        by rw [funext hdf₁]; exact continuous_const⟩⟩,
      fun _ _ ↦ ⟨Subsingleton.measurable, Subsingleton.measurable,
        Subsingleton.measurable, Subsingleton.measurable⟩,
      ⟨fun _ ↦ ⟨univ, isOpen_univ, subset_univ _, ?_⟩,
        fun _ ↦ by rw [show f₀ 0 () = singleState1 (-1) by simp [f₀], norm_singleState1]; norm_num,
        fun x hx _ ↦ ?_⟩,
      ⟨fun _ _ ↦ le_rfl, fun _ ↦ contDiff_const,
        fun _ _ ↦ ⟨Subsingleton.measurable, Subsingleton.measurable⟩⟩,
      fun _ ↦ ⟨univ, isOpen_univ, subset_univ _, ?_⟩⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Real.toNNReal_one, lipschitzOnWith_univ]
        exact LipschitzWith.of_dist_le_mul fun x y ↦ by
          simp only [f₀, NNReal.coe_one, one_mul, dist_eq_norm,
            show (singleState1 (-1) - x) - (singleState1 (-1) - y) = -(x - y) by abel, norm_neg]
          exact le_rfl
      · rw [Real.toNNReal_one, lipschitzOnWith_univ]
        exact LipschitzWith.of_dist_le_mul fun x y ↦ by
          simp only [hf₁_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_add_left_eq_sub,
            ← map_sub]
          exact (L₁.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hL₁_norm)
      · rw [show (fun x ↦ fderiv ℝ (fun y ↦ f₀ y ()) x) =
          fun _ ↦ -ContinuousLinearMap.id ℝ (StateSpace 1) from funext hdf₀]
        simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
          (LipschitzWith.const _).weaken zero_le_one
      · rw [show (fun x ↦ fderiv ℝ (fun y ↦ f₁ y ()) x) = fun _ ↦ L₁ from funext hdf₁]
        simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
          (LipschitzWith.const _).weaken zero_le_one
    · rcases hx with ⟨t, ht, rfl⟩
      have ht0 : (t • e1) 0 = t := by rw [hsmul_e1]; simp [singleState1]
      refine ⟨?_, by rw [hdf₁]; exact hL₁_norm⟩
      dsimp only [f₁]; rw [ht0, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · simp only [fderiv_const_apply]
      exact ⟨by simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
          (LipschitzWith.const (0 : ℝ)).weaken zero_le_one,
        by simpa only [Real.toNNReal_one, lipschitzOnWith_univ] using
          (LipschitzWith.const (0 : StateSpace 1 →L[ℝ] ℝ)).weaken zero_le_one⟩
  · intro U₁ hU₁_open hX₀_sub hlip
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU₁_open 0
      (hX₀_sub ⟨0, ⟨by norm_num, le_rfl⟩, zero_smul ℝ e1⟩)
    let η : ℝ := min (δ / 4) 1
    have hη_pos : 0 < η := lt_min (by positivity) zero_lt_one
    have hη_le1 : η ≤ 1 := min_le_right _ _
    have hη_ltδ : 3 * η < δ := by linarith [min_le_left (δ / 4) 1]
    let p₁ : WithLp 2 (StateSpace 1 × EuclideanSpace ℝ (Fin 1)) :=
      (WithLp.equiv 2 _).symm (singleState1 (3 * η), singleState1 (-1))
    let p₂ : WithLp 2 (StateSpace 1 × EuclideanSpace ℝ (Fin 1)) :=
      (WithLp.equiv 2 _).symm (singleState1 η, singleState1 (-1 + η))
    have hp₁_mem : p₁ ∈ {p | p.fst ∈ U₁ ∧ p.snd ∈ Metric.closedBall 0 (2 * (1 / 2))} :=
      ⟨hball (by rw [Metric.mem_ball, dist_zero_right, show p₁.fst = singleState1 (3 * η) from rfl,
                   norm_singleState1, abs_of_pos (by positivity)]; exact hη_ltδ),
       by rw [Metric.mem_closedBall, dist_zero_right, show p₁.snd = singleState1 (-1) from rfl,
            norm_singleState1]; norm_num⟩
    have hp₂_mem : p₂ ∈ {p | p.fst ∈ U₁ ∧ p.snd ∈ Metric.closedBall 0 (2 * (1 / 2))} :=
      ⟨hball (by rw [Metric.mem_ball, dist_zero_right, show p₂.fst = singleState1 η from rfl,
                   norm_singleState1, abs_of_pos hη_pos]; linarith),
       by rw [Metric.mem_closedBall, dist_zero_right, show p₂.snd = singleState1 (-1 + η) from rfl,
            norm_singleState1, abs_of_nonpos (by linarith)]; linarith⟩
    have hdist_le := hlip.dist_le_mul p₂ hp₂_mem p₁ hp₁_mem
    rw [dist_eq_norm, withLp_two_dist_eq,
      Real.coe_toNNReal _ (rhsLipschitzConst_pos zero_lt_one (1 / 2)).le,
      show p₁.fst = singleState1 (3 * η) from rfl, show p₁.snd = singleState1 (-1) from rfl,
      show p₂.fst = singleState1 η from rfl, show p₂.snd = singleState1 (-1 + η) from rfl,
      norm_singleState1_sub, norm_singleState1_sub] at hdist_le
    have hlhs : ‖affineControlRHS f₀ f₁ (singleState1 η) (singleState1 (-1 + η)) () -
        affineControlRHS f₀ f₁ (singleState1 (3 * η)) (singleState1 (-1)) ()‖ =
        5 * η + η ^ 2 := by
      rw [norm_state1_eq_abs]
      have hval : (affineControlRHS f₀ f₁ (singleState1 η) (singleState1 (-1 + η)) () -
          affineControlRHS f₀ f₁ (singleState1 (3 * η)) (singleState1 (-1)) ()) 0 =
          5 * η + η ^ 2 := by
        simp only [affineControlRHS_apply, f₀, f₁, PiLp.sub_apply, PiLp.add_apply, smul_apply,
          ContinuousLinearMap.id_apply, PiLp.smul_apply, singleState1, PiLp.single_eq_same,
          smul_eq_mul]; ring
      rw [hval, abs_of_pos (by positivity)]
    rw [hlhs, rhsLipschitzConst_def,
      show |η - 3 * η| = 2 * η by rw [show η - 3 * η = -(2 * η) by ring, abs_neg,
        abs_of_pos (by positivity)],
      show |-1 + η - -1| = η by rw [show -1 + η - -1 = η by ring, abs_of_pos hη_pos],
      show (1 + 2 * (1 / 2 : ℝ)) ^ 2 + 1 = 5 by norm_num, one_mul,
      show (2 * η) ^ 2 + η ^ 2 = 5 * η ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hη_pos.le, ← mul_assoc,
      Real.mul_self_sqrt (by norm_num)] at hdist_le
    nlinarith [sq_pos_of_pos hη_pos]

end Witnesses

end Papers.arxiv_2407_18182
