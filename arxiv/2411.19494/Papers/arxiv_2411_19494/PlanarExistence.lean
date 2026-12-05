module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Differential geometry of
   curves in dual space", arXiv:2411.19494, https://arxiv.org/abs/2411.19494. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Papers.arxiv_2411_19494.FrenetReductions
public import Papers.arxiv_2411_19494.PlanarCurves
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar Existence Theorem for Dual Curves and Benchmark Spiral Construction

Formalizes the planar existence theory in Section 4 (`curves-dual-space.tex`, lines 394–448) of
Rafael López, *Differential geometry of curves in dual space* (`arXiv:2411.19494v1`), proved under
standard Lean axioms:

1. **Constructive planar quadrature (`\eqref{a2}` and `\eqref{b5}`)**: given $C^1$ functions
   $k_1, k_2 : \mathbb{R} \to \mathbb{R}$ on an open interval $I$ with $k_1 > 0$ and a basepoint
   $s_0 \in I$, defines the turning angle `planarAngle`, the unit-speed real part
   `planarRealCurve` (`\eqref{a2}`), the normal-integrated dual part `planarDualCurve`
   (`\eqref{b5}`), and the combined planar dual curve `planarDualSpaceCurve`.
2. **Rigid-motion uniqueness of planar unit-speed curves and Theorem 4.1**:
   `exists_rigidMotion_planar_of_frenetCurvature_eq` establishes uniqueness of unit-speed $C^2$
   planar curves with prescribed positive curvature up to a rigid motion of $\mathbb{R}^2$, and
   `exists_planar_dualCurve_of_dualCurvature_parts` together with
   `exists_planar_dualCurve_of_dualCurvature` prove existence of a $C^3$ arc-length planar dual
   curve $\gamma : I \to \mathbb{D}^2$ with prescribed dual curvature $k_0 : I \to \mathbb{D}$
   ($\mathrm{Re}(k_0) > 0$) and rigid-motion uniqueness of its real part among $C^2$ solutions.
3. **Constant-curvature spiral motivation (Example 6)**: `example6Curve` formalizes the planar
   dual curve with constant dual curvature $1 + \varepsilon$ and verifies its agreement with
   `planarSpiralDualCurve 1 1 c₂` (`\eqref{p2}`).
4. **Source discrepancy counterexamples**: compiling counterexamples on `DualSpace 3` and
`DualSpace 2`
   witnessing the typographical errors in the Section 1 inner-product display and the negated
   quadrature display following `\eqref{b5}`.

## Main declarations

- `Papers.arxiv_2411_19494.planarAngle`, `Papers.arxiv_2411_19494.planarRealCurve`,
  `Papers.arxiv_2411_19494.planarDualCurve`, `Papers.arxiv_2411_19494.planarDualSpaceCurve`.
- `Papers.arxiv_2411_19494.exists_rigidMotion_planar_of_frenetCurvature_eq`,
  `Papers.arxiv_2411_19494.exists_planar_dualCurve_of_dualCurvature_parts`,
  `Papers.arxiv_2411_19494.exists_planar_dualCurve_of_dualCurvature`.
- `Papers.arxiv_2411_19494.example6Curve`,
  `Papers.arxiv_2411_19494.example6Curve_eq_planarSpiralDualCurve`,
  `Papers.arxiv_2411_19494.isArcLengthDualCurveOn_example6Curve`,
  `Papers.arxiv_2411_19494.dualCurvature_example6Curve`.
- `Papers.arxiv_2411_19494.errata_sec1_bilinear_display_counterexample`,
  `Papers.arxiv_2411_19494.errata_sec4_negated_planarDualCurve_counterexample`.

## Source correspondence

- Section 1 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, line 131):
  `errata_sec1_bilinear_display_counterexample`.
- Section 4 (`arXiv:2411.19494v1`, `curves-dual-space.tex`, lines 403–448):
  `example6Curve`, `deriv_dualPartCurve_example6Curve`, `example6Curve_eq_planarSpiralDualCurve`
  (Example 6, lines 410–415), `planarAngle`, `planarRealCurve` (`\eqref{a2}`), `planarDualCurve`
  (`\eqref{b5}`), `planarDualSpaceCurve`, `frenetCurvature_planarRealCurve` (`\eqref{ex}`),
  `deriv_planarDualCurve_eq_smul_principalNormal` (`\eqref{b5}`),
  `inner_deriv2_planarDualCurve_principalNormal` (`\eqref{kb}`, `\eqref{ex}`),
  `exists_planar_dualCurve_of_dualCurvature_parts`, `exists_planar_dualCurve_of_dualCurvature`
  (Theorem 4.1).

## Formalization Notes

1. In `curves-dual-space.tex` line 131 (`arXiv:2411.19494v1`), the display formula for the
   bilinear inner product prints $\langle a_1, b_1\rangle$ instead of $\langle a_1, a_2\rangle$ in
   the real part; `errata_sec1_bilinear_display_counterexample` exhibits unit vectors in
   $\mathbb{R}^3$ where the printed real part vanishes while the bilinear inner product equals $1$.
2. In `curves-dual-space.tex` line 419 (`arXiv:2411.19494v1`), Theorem 4.1 writes
   $k_0 : I \to \mathbb{R}$ with $\mathrm{Re}(k_0) > 0$, a typographical slip for a dual-valued
   prescribed curvature $k_0 : I \to \mathbb{D}$ (written $k_0(s) = k_1(s) + \varepsilon k_2(s)$ on
   lines 403 and 423); `exists_planar_dualCurve_of_dualCurvature` takes `k₀ : ℝ → DualNumber ℝ`.
3. In `curves-dual-space.tex` line 447 (`arXiv:2411.19494v1`), the integrated formula for
   $\beta(s)$ after `\eqref{b5}` inserts an extraneous leading minus sign, which negates the dual
   curvature part from $k_2$ to $-k_2$ as witnessed by
   `errata_sec4_negated_planarDualCurve_counterexample`; `planarDualCurve` integrates `\eqref{b5}`
   directly without the extraneous minus sign.
-/

public section

open EuclideanGeometry Filter InnerProductGeometry Matrix MeasureTheory Set Topology WithLp
open scoped ContDiff DualNumber EuclideanSpace Interval Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_19494

/-! ### 1. Calculus, Coordinate, and Interval Integration Helpers -/

private lemma contDiffOn_nat_succ_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : IsOpen I) {m : ℕ}
    {F g : ℝ → E} (hderiv : ∀ t ∈ I, HasDerivAt F (g t) t) (hg : ContDiffOn ℝ m g I) :
    ContDiffOn ℝ (m + 1 : ℕ) F I := by
  rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen hI]
  refine ⟨fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt,
    fun htop ↦ by simp at htop, hg.congr fun t ht ↦ (hderiv t ht).deriv⟩

private lemma hasDerivAt_intervalIntegral_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {f : ℝ → E} (hf : ContinuousOn f I) {s : ℝ} (hs : s ∈ I) :
    HasDerivAt (fun t ↦ ∫ u in s₀..t, f u) (f s) s := by
  have hIopen : IsOpen I := hI.isOpen
  have hIord : I.OrdConnected := hI.ordConnected
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.mono (hIord.uIcc_subset hs₀ hs)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter hIopen s hs)
    (hf.continuousAt (hIopen.mem_nhds hs))

private lemma contDiffOn_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {m : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ m f I) :
    ContDiffOn ℝ (m + 1 : ℕ) (fun t ↦ ∫ u in s₀..t, f u) I := by
  exact contDiffOn_nat_succ_of_hasDerivAt hI.isOpen
    (fun s hs ↦ hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hf.continuousOn hs) hf

private lemma hasDerivAt_vec2 {f₁ f₂ : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasDerivAt f₁ f₁' t) (h₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2)))
      (toLp 2 ![f₁', f₂']) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (toLp 2 ![f₁', f₂'] : EuclideanSpace ℝ (Fin 2)) =
      ContinuousLinearMap.toSpanSingleton ℝ (![f₁', f₂'] i) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₁
  · exact h₂

private lemma contDiff_vec2 {k : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ}
    (h₁ : ContDiff ℝ k f₁) (h₂ : ContDiff ℝ k f₂) :
    ContDiff ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2))) := by
  rw [contDiff_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂

private lemma contDiffOn_vec2 {k : WithTop ℕ∞} {f₁ f₂ : ℝ → ℝ} {I : Set ℝ}
    (h₁ : ContDiffOn ℝ k f₁ I) (h₂ : ContDiffOn ℝ k f₂ I) :
    ContDiffOn ℝ k (fun s ↦ (toLp 2 ![f₁ s, f₂ s] : EuclideanSpace ℝ (Fin 2))) I := by
  rw [contDiffOn_piLp]; intro i; fin_cases i
  · exact h₁
  · exact h₂

private lemma euclidean_inner_eq_sum {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    ⟪a, b⟫ = ∑ i : Fin n, a.ofLp i * b.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma norm_unit_vec2 (θ : ℝ) :
    ‖(toLp 2 ![Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma norm_normal_vec2 (θ : ℝ) :
    ‖(toLp 2 ![-Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

/-! ### 2. Planar Quadrature Construction and Rigid-Motion Uniqueness -/

/-- Turning angle $\theta(s) = \int_{s_0}^s k_1(u)\,\mathrm{d}u$ of a planar curve with prescribed
curvature $k_1$ anchored at $s_0$. -/
noncomputable def planarAngle (k₁ : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  ∫ u in s₀..s, k₁ u

lemma planarAngle_def (k₁ : ℝ → ℝ) (s₀ s : ℝ) :
    planarAngle k₁ s₀ s = ∫ u in s₀..s, k₁ u := by rfl

@[simp, grind =] theorem planarAngle_self (k₁ : ℝ → ℝ) (s₀ : ℝ) :
    planarAngle k₁ s₀ s₀ = 0 := by
  simp [planarAngle_def]

/-- Unit-speed planar curve
$\alpha(s) = (\int_{s_0}^s \cos\theta(u)\,\mathrm{d}u, \int_{s_0}^s \sin\theta(u)\,\mathrm{d}u)$
in $\mathbb{R}^2$ associated to curvature function $k_1$ and basepoint $s_0$. -/
noncomputable def planarRealCurve (k₁ : ℝ → ℝ) (s₀ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![∫ u in s₀..s, Real.cos (planarAngle k₁ s₀ u),
    ∫ u in s₀..s, Real.sin (planarAngle k₁ s₀ u)]

lemma planarRealCurve_def (k₁ : ℝ → ℝ) (s₀ s : ℝ) :
    planarRealCurve k₁ s₀ s =
      toLp 2 ![∫ u in s₀..s, Real.cos (planarAngle k₁ s₀ u),
        ∫ u in s₀..s, Real.sin (planarAngle k₁ s₀ u)] := by rfl

@[simp, grind =] lemma planarRealCurve_apply_zero (k₁ : ℝ → ℝ) (s₀ s : ℝ) :
    (planarRealCurve k₁ s₀ s).ofLp 0 = ∫ u in s₀..s, Real.cos (planarAngle k₁ s₀ u) := by rfl

@[simp, grind =] lemma planarRealCurve_apply_one (k₁ : ℝ → ℝ) (s₀ s : ℝ) :
    (planarRealCurve k₁ s₀ s).ofLp 1 = ∫ u in s₀..s, Real.sin (planarAngle k₁ s₀ u) := by rfl

/-- Planar dual-part curve
$\beta(s) = (\int_{s_0}^s (\int_{s_0}^u k_2(w)\,\mathrm{d}w)(-\sin\theta(u))\,\mathrm{d}u,
\int_{s_0}^s (\int_{s_0}^u k_2(w)\,\mathrm{d}w)\cos\theta(u)\,\mathrm{d}u)$ in $\mathbb{R}^2$
obtained by integrating along the principal normal of `planarRealCurve`. -/
noncomputable def planarDualCurve (k₁ k₂ : ℝ → ℝ) (s₀ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![∫ u in s₀..s, (∫ w in s₀..u, k₂ w) * (-Real.sin (planarAngle k₁ s₀ u)),
    ∫ u in s₀..s, (∫ w in s₀..u, k₂ w) * Real.cos (planarAngle k₁ s₀ u)]

lemma planarDualCurve_def (k₁ k₂ : ℝ → ℝ) (s₀ s : ℝ) :
    planarDualCurve k₁ k₂ s₀ s =
      toLp 2 ![∫ u in s₀..s, (∫ w in s₀..u, k₂ w) * (-Real.sin (planarAngle k₁ s₀ u)),
        ∫ u in s₀..s, (∫ w in s₀..u, k₂ w) * Real.cos (planarAngle k₁ s₀ u)] := by rfl

@[simp, grind =] lemma planarDualCurve_apply_zero (k₁ k₂ : ℝ → ℝ) (s₀ s : ℝ) :
    (planarDualCurve k₁ k₂ s₀ s).ofLp 0 =
      ∫ u in s₀..s, (∫ w in s₀..u, k₂ w) * (-Real.sin (planarAngle k₁ s₀ u)) := by rfl

@[simp, grind =] lemma planarDualCurve_apply_one (k₁ k₂ : ℝ → ℝ) (s₀ s : ℝ) :
    (planarDualCurve k₁ k₂ s₀ s).ofLp 1 =
      ∫ u in s₀..s, (∫ w in s₀..u, k₂ w) * Real.cos (planarAngle k₁ s₀ u) := by rfl

/-- Constructed planar dual curve $\gamma(s) = \alpha(s) + \varepsilon\beta(s) \in \mathbb{D}^2$
for prescribed dual curvature $k_1 + \varepsilon k_2$ anchored at $s_0$. -/
noncomputable def planarDualSpaceCurve (k₁ k₂ : ℝ → ℝ) (s₀ s : ℝ) : DualSpace 2 :=
  dualVec (planarRealCurve k₁ s₀ s) (planarDualCurve k₁ k₂ s₀ s)

lemma planarDualSpaceCurve_def (k₁ k₂ : ℝ → ℝ) (s₀ s : ℝ) :
    planarDualSpaceCurve k₁ k₂ s₀ s =
      dualVec (planarRealCurve k₁ s₀ s) (planarDualCurve k₁ k₂ s₀ s) := by rfl

@[simp, grind =] theorem realPartCurve_planarDualSpaceCurve (k₁ k₂ : ℝ → ℝ) (s₀ : ℝ) :
    realPartCurve (planarDualSpaceCurve k₁ k₂ s₀) = planarRealCurve k₁ s₀ := by
  funext s; rw [realPartCurve_def, planarDualSpaceCurve_def, realPartVec_dualVec]

@[simp, grind =] theorem dualPartCurve_planarDualSpaceCurve (k₁ k₂ : ℝ → ℝ) (s₀ : ℝ) :
    dualPartCurve (planarDualSpaceCurve k₁ k₂ s₀) = planarDualCurve k₁ k₂ s₀ := by
  funext s; rw [dualPartCurve_def, planarDualSpaceCurve_def, dualPartVec_dualVec]

/-- Any two unit-speed $C^2$ planar curves on an open interval $I$ with equal positive Euclidean
curvature differ by a rigid motion of $\mathbb{R}^2$. -/
theorem exists_rigidMotion_planar_of_frenetCurvature_eq {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {α₁ α₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hα₁ : ContDiffOn ℝ 2 α₁ I) (hα₂ : ContDiffOn ℝ 2 α₂ I)
    (hs₁ : ∀ s ∈ I, ‖deriv α₁ s‖ = 1) (hs₂ : ∀ s ∈ I, ‖deriv α₂ s‖ = 1)
    (hκpos : ∀ s ∈ I, 0 < frenetCurvature α₁ s)
    (hκeq : ∀ s ∈ I, frenetCurvature α₁ s = frenetCurvature α₂ s) :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (p₀ : EuclideanSpace ℝ (Fin 2)),
      ∀ s ∈ I, α₂ s = Q (α₁ s) + p₀ := by
  have hIopen : IsOpen I := hI.isOpen
  have hIord : I.OrdConnected := hI.ordConnected
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  let T₁ : ℝ → EuclideanSpace ℝ (Fin 2) := deriv α₁
  let T₂ : ℝ → EuclideanSpace ℝ (Fin 2) := deriv α₂
  have hT₁_on : ContDiffOn ℝ 1 T₁ I :=
    hα₁.deriv_of_isOpen hIopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hT₂_on : ContDiffOn ℝ 1 T₂ I :=
    hα₂.deriv_of_isOpen hIopen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hT₁_diff : ∀ s ∈ I, DifferentiableAt ℝ T₁ s := fun s hs ↦
    (hT₁_on.differentiableOn one_ne_zero).differentiableAt (hIopen.mem_nhds hs)
  have hT₂_diff : ∀ s ∈ I, DifferentiableAt ℝ T₂ s := fun s hs ↦
    (hT₂_on.differentiableOn one_ne_zero).differentiableAt (hIopen.mem_nhds hs)
  have horth₁ : ∀ s ∈ I, ⟪deriv T₁ s, T₁ s⟫ = 0 := fun s hs ↦
    inner_deriv_deriv_of_unitSpeed (hα₁.contDiffAt (hIopen.mem_nhds hs))
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) hs₁)
  have horth₂ : ∀ s ∈ I, ⟪deriv T₂ s, T₂ s⟫ = 0 := fun s hs ↦
    inner_deriv_deriv_of_unitSpeed (hα₂.contDiffAt (hIopen.mem_nhds hs))
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) hs₂)
  let σ₁ : ℝ → ℝ := fun s ↦ ⟪deriv T₁ s, rot90 (T₁ s)⟫ / frenetCurvature α₁ s
  let σ₂ : ℝ → ℝ := fun s ↦ ⟪deriv T₂ s, rot90 (T₂ s)⟫ / frenetCurvature α₂ s
  have hσ₁_sq : ∀ s ∈ I, σ₁ s ^ 2 = 1 := fun s hs ↦ by
    have hdec := eq_inner_rot90_smul_of_inner_eq_zero (hs₁ s hs) (horth₁ s hs)
    have hnorm : ‖deriv T₁ s‖ = frenetCurvature α₁ s :=
      (frenetCurvature_of_unitSpeed (hα₁.contDiffAt (hIopen.mem_nhds hs))
        (Filter.eventually_of_mem (hIopen.mem_nhds hs) hs₁)).symm
    have hsq : ‖deriv T₁ s‖ ^ 2 = ⟪deriv T₁ s, rot90 (T₁ s)⟫ ^ 2 := by
      conv_lhs => rw [hdec, norm_smul, norm_rot90, hs₁ s hs, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [σ₁]; rw [div_pow, ← hsq, hnorm, div_self (pow_ne_zero 2 (hκpos s hs).ne')]
  have hσ₂_sq : ∀ s ∈ I, σ₂ s ^ 2 = 1 := fun s hs ↦ by
    have hdec := eq_inner_rot90_smul_of_inner_eq_zero (hs₂ s hs) (horth₂ s hs)
    have hnorm : ‖deriv T₂ s‖ = frenetCurvature α₂ s :=
      (frenetCurvature_of_unitSpeed (hα₂.contDiffAt (hIopen.mem_nhds hs))
        (Filter.eventually_of_mem (hIopen.mem_nhds hs) hs₂)).symm
    have hsq : ‖deriv T₂ s‖ ^ 2 = ⟪deriv T₂ s, rot90 (T₂ s)⟫ ^ 2 := by
      conv_lhs => rw [hdec, norm_smul, norm_rot90, hs₂ s hs, mul_one, Real.norm_eq_abs, sq_abs]
    dsimp [σ₂]; rw [div_pow, ← hsq, hnorm,
      div_self (pow_ne_zero 2 ((hκeq s hs ▸ hκpos s hs).ne'))]
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by norm_num
  have hκ₁_cont : ContinuousOn (frenetCurvature α₁) I := by
    refine ((hT₁_on.deriv_of_isOpen hIopen h01).continuousOn.norm).congr fun s hs ↦ ?_
    exact frenetCurvature_of_unitSpeed (hα₁.contDiffAt (hIopen.mem_nhds hs))
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) hs₁)
  have hσ₁_cont : ContinuousOn σ₁ I := by
    refine ((hT₁_on.deriv_of_isOpen hIopen h01).continuousOn.inner
      ((rot90CLM.continuous.comp_continuousOn hT₁_on.continuousOn).congr
        fun _ _ ↦ (rot90CLM_apply _).symm)).div
      hκ₁_cont fun s hs ↦ (hκpos s hs).ne'
  have hσ₂_cont : ContinuousOn σ₂ I := by
    refine ((hT₂_on.deriv_of_isOpen hIopen h01).continuousOn.inner
      ((rot90CLM.continuous.comp_continuousOn hT₂_on.continuousOn).congr
        fun _ _ ↦ (rot90CLM_apply _).symm)).div
      (hκ₁_cont.congr fun s hs ↦ (hκeq s hs).symm)
      fun s hs ↦ (hκeq s hs ▸ hκpos s hs).ne'
  have hconst_pm1 : ∀ f : ℝ → ℝ, ContinuousOn f I → (∀ s ∈ I, f s ^ 2 = 1) →
      ∀ s ∈ I, f s = f s₀ := fun f hf hsq s hs ↦ by
    by_contra hne
    have hcases : ∀ u ∈ I, f u = 1 ∨ f u = -1 := fun u hu ↦ sq_eq_one_iff.mp (hsq u hu)
    have hmid : (0 : ℝ) ∈ uIcc (f s₀) (f s) := by
      rcases hcases s₀ hs₀ with h0 | h0 <;> rcases hcases s hs with h1 | h1
      · exact False.elim (hne (h1.trans h0.symm))
      · rw [h0, h1, uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
      · rw [h0, h1, uIcc_of_le (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
      · exact False.elim (hne (h1.trans h0.symm))
    obtain ⟨c, hc_mem, hc0⟩ := intermediate_value_uIcc (hf.mono (hIord.uIcc_subset hs₀ hs)) hmid
    have h1 := hsq c (hIord.uIcc_subset hs₀ hs hc_mem)
    rw [hc0] at h1; norm_num at h1
  have hσ₁_const : ∀ s ∈ I, σ₁ s = σ₁ s₀ := hconst_pm1 σ₁ hσ₁_cont hσ₁_sq
  have hσ₂_const : ∀ s ∈ I, σ₂ s = σ₂ s₀ := hconst_pm1 σ₂ hσ₂_cont hσ₂_sq
  have hon₁ : Orthonormal ℝ ![T₁ s₀, σ₁ s₀ • rot90 (T₁ s₀)] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [real_inner_self_eq_norm_sq, hs₁ s₀ hs₀, one_pow]
    · rw [real_inner_smul_right, inner_self_rot90, mul_zero]
    · rw [real_inner_smul_left, inner_rot90_self, mul_zero]
    · rw [real_inner_self_eq_norm_sq, norm_smul, norm_rot90, hs₁ s₀ hs₀, mul_one,
        Real.norm_eq_abs, sq_abs]
      exact hσ₁_sq s₀ hs₀
  have hon₂ : Orthonormal ℝ ![T₂ s₀, σ₂ s₀ • rot90 (T₂ s₀)] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · rw [real_inner_self_eq_norm_sq, hs₂ s₀ hs₀, one_pow]
    · rw [real_inner_smul_right, inner_self_rot90, mul_zero]
    · rw [real_inner_smul_left, inner_rot90_self, mul_zero]
    · rw [real_inner_self_eq_norm_sq, norm_smul, norm_rot90, hs₂ s₀ hs₀, mul_one,
        Real.norm_eq_abs, sq_abs]
      exact hσ₂_sq s₀ hs₀
  let b₁ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank hon₁ (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon₁)
  let b₂ : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (basisOfOrthonormalOfCardEqFinrank hon₂ (by simp)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hon₂)
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    b₁.equiv b₂ (Equiv.refl (Fin 2))
  have hQT₀ : Q (T₁ s₀) = T₂ s₀ := by
    have h0 : b₁ 0 = T₁ s₀ := by simp [b₁, coe_basisOfOrthonormalOfCardEqFinrank]
    have h2 : b₂ 0 = T₂ s₀ := by simp [b₂, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [← h0, ← h2]; exact b₁.equiv_apply_basis b₂ (Equiv.refl (Fin 2)) 0
  have hQN₀ : Q (σ₁ s₀ • rot90 (T₁ s₀)) = σ₂ s₀ • rot90 (T₂ s₀) := by
    have h1 : b₁ 1 = σ₁ s₀ • rot90 (T₁ s₀) := by
      simp [b₁, coe_basisOfOrthonormalOfCardEqFinrank]
    have h3 : b₂ 1 = σ₂ s₀ • rot90 (T₂ s₀) := by
      simp [b₂, coe_basisOfOrthonormalOfCardEqFinrank]
    rw [← h1, ← h3]; exact b₁.equiv_apply_basis b₂ (Equiv.refl (Fin 2)) 1
  have hQ_rot_basis0 : Q (rot90 (T₁ s₀)) = (σ₁ s₀ * σ₂ s₀) • rot90 (Q (T₁ s₀)) := by
    have h1 : σ₁ s₀ * σ₁ s₀ = 1 := by linear_combination hσ₁_sq s₀ hs₀
    calc Q (rot90 (T₁ s₀))
        = Q ((σ₁ s₀ * σ₁ s₀) • rot90 (T₁ s₀)) := by rw [h1, one_smul]
      _ = σ₁ s₀ • Q (σ₁ s₀ • rot90 (T₁ s₀)) := by rw [← smul_smul, map_smul]
      _ = (σ₁ s₀ * σ₂ s₀) • rot90 (Q (T₁ s₀)) := by rw [hQN₀, hQT₀, smul_smul]
  have hQ_rot : ∀ v : EuclideanSpace ℝ (Fin 2),
      Q (rot90 v) = (σ₁ s₀ * σ₂ s₀) • rot90 (Q v) := fun v ↦ by
    have hv : b₁.repr v 0 • b₁ 0 + b₁.repr v 1 • b₁ 1 = v := by
      simpa [Fin.sum_univ_two] using b₁.sum_repr v
    have hb0 : b₁ 0 = T₁ s₀ := by simp [b₁, coe_basisOfOrthonormalOfCardEqFinrank]
    have hb1 : b₁ 1 = σ₁ s₀ • rot90 (T₁ s₀) := by
      simp [b₁, coe_basisOfOrthonormalOfCardEqFinrank]
    have h1_sq : σ₁ s₀ ^ 2 = 1 := hσ₁_sq s₀ hs₀
    have h2_sq : σ₂ s₀ ^ 2 = 1 := hσ₂_sq s₀ hs₀
    rw [← hv, hb0, hb1]
    simp only [rot90_add, rot90_smul, map_add, map_smul, rot90_rot90, map_neg, hQ_rot_basis0,
      hQT₀, smul_add, smul_smul, smul_neg]
    congr 1
    · congr 1; ring
    · congr 2
      calc (b₁.repr v).ofLp 1 * σ₁ s₀
          = (b₁.repr v).ofLp 1 * σ₁ s₀ * 1 * 1 := by ring
        _ = (b₁.repr v).ofLp 1 * σ₁ s₀ * σ₁ s₀ ^ 2 * σ₂ s₀ ^ 2 := by rw [h1_sq, h2_sq]
        _ = σ₁ s₀ * σ₂ s₀ * ((b₁.repr v).ofLp 1 * σ₁ s₀ * (σ₁ s₀ * σ₂ s₀)) := by ring
  have hT₁_eq : ∀ s ∈ I, deriv T₁ s = (σ₁ s₀ * frenetCurvature α₁ s) • rot90 (T₁ s) :=
    fun s hs ↦ by
      have hdec := eq_inner_rot90_smul_of_inner_eq_zero (hs₁ s hs) (horth₁ s hs)
      have hσ : σ₁ s₀ * frenetCurvature α₁ s = ⟪deriv T₁ s, rot90 (T₁ s)⟫ := by
        rw [← hσ₁_const s hs]; dsimp [σ₁]; field_simp [(hκpos s hs).ne']
      rw [hσ]; exact hdec
  have hT₂_eq : ∀ s ∈ I, deriv T₂ s = (σ₂ s₀ * frenetCurvature α₁ s) • rot90 (T₂ s) :=
    fun s hs ↦ by
      have hdec := eq_inner_rot90_smul_of_inner_eq_zero (hs₂ s hs) (horth₂ s hs)
      have hκ₂ : 0 < frenetCurvature α₂ s := hκeq s hs ▸ hκpos s hs
      have hσ : σ₂ s₀ * frenetCurvature α₁ s = ⟪deriv T₂ s, rot90 (T₂ s)⟫ := by
        rw [← hσ₂_const s hs, hκeq s hs]; dsimp [σ₂]; field_simp [hκ₂.ne']
      rw [hσ]; exact hdec
  let D : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ T₂ s - Q (T₁ s)
  have hD_has : ∀ s ∈ I,
      HasDerivAt D ((σ₂ s₀ * frenetCurvature α₁ s) • rot90 (D s)) s := fun s hs ↦ by
    have hd2 : HasDerivAt T₂ ((σ₂ s₀ * frenetCurvature α₁ s) • rot90 (T₂ s)) s := by
      rw [← hT₂_eq s hs]; exact (hT₂_diff s hs).hasDerivAt
    have hd1_raw : HasDerivAt (fun u ↦ Q (T₁ u)) (Q (deriv T₁ s)) s := by
      simpa [Function.comp_def] using
        Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hT₁_diff s hs).hasDerivAt
    have h1_sq : σ₁ s₀ * σ₁ s₀ = 1 := by linear_combination hσ₁_sq s₀ hs₀
    have hd1 : HasDerivAt (fun u ↦ Q (T₁ u))
        ((σ₂ s₀ * frenetCurvature α₁ s) • rot90 (Q (T₁ s))) s := by
      refine hd1_raw.congr_deriv ?_
      rw [hT₁_eq s hs, map_smul, hQ_rot, smul_smul]
      congr 1
      calc σ₁ s₀ * frenetCurvature α₁ s * (σ₁ s₀ * σ₂ s₀)
          = (σ₁ s₀ * σ₁ s₀) * (σ₂ s₀ * frenetCurvature α₁ s) := by ring
        _ = σ₂ s₀ * frenetCurvature α₁ s := by rw [h1_sq, one_mul]
    refine (hd2.sub hd1).congr_deriv ?_
    dsimp [D]; rw [rot90_sub, smul_sub]
  have hD_norm_zero : ∀ s ∈ I, ⟪D s, D s⟫ = 0 := fun s hs ↦ by
    have hconst : ⟪D s, D s⟫ = ⟪D s₀, D s₀⟫ := by
      refine openInterval_eq_of_hasDerivAt_zero hI (f := fun u ↦ ⟪D u, D u⟫)
        (fun u hu ↦ ?_) hs hs₀
      refine ((hD_has u hu).inner ℝ (hD_has u hu)).congr_deriv ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_self_rot90, inner_rot90_self]
      ring
    rw [hconst]; simp [D, hQT₀]
  have hT_eq : ∀ s ∈ I, T₂ s = Q (T₁ s) := fun s hs ↦ by
    have h0 := hD_norm_zero s hs
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact sub_eq_zero.mp h0
  let p₀ : EuclideanSpace ℝ (Fin 2) := α₂ s₀ - Q (α₁ s₀)
  refine ⟨Q, p₀, fun s hs ↦ ?_⟩
  have hdiff_has : ∀ u ∈ I, HasDerivAt (fun t ↦ α₂ t - (Q (α₁ t) + p₀)) 0 u := fun u hu ↦ by
    have ha2 :=
      ((hα₂.differentiableOn (by norm_num)).differentiableAt (hIopen.mem_nhds hu)).hasDerivAt
    have ha1 :=
      ((hα₁.differentiableOn (by norm_num)).differentiableAt (hIopen.mem_nhds hu)).hasDerivAt
    have hQa1 : HasDerivAt (fun t ↦ Q (α₁ t) + p₀) (Q (T₁ u)) u := by
      simpa [Function.comp_def, T₁] using
        (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt u ha1).add_const p₀
    refine (ha2.sub hQa1).congr_deriv ?_
    change deriv α₂ u - Q (T₁ u) = 0
    rw [show deriv α₂ u = T₂ u from rfl, hT_eq u hu, sub_self]
  have h0 := openInterval_eq_of_hasDerivAt_zero hI hdiff_has hs hs₀
  have hs₀_eq : α₂ s₀ - (Q (α₁ s₀) + p₀) = 0 := by dsimp [p₀]; abel
  rw [hs₀_eq, sub_eq_zero] at h0
  exact h0

/-! ### 3. Properties of the Constructed Planar Dual Curve and Existence Theorem -/

/-- The real planar curve `planarRealCurve k₁ s₀` is $C^3$, unit-speed, and has Euclidean Frenet
curvature $k_1$ and principal normal $(-\sin\theta(s), \cos\theta(s))$ on $I$. -/
theorem frenetCurvature_planarRealCurve {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {k₁ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s) :
    ContDiffOn ℝ 3 (planarRealCurve k₁ s₀) I ∧
      (∀ s ∈ I, ‖deriv (planarRealCurve k₁ s₀) s‖ = 1) ∧
      (∀ s ∈ I, frenetCurvature (planarRealCurve k₁ s₀) s = k₁ s) ∧
      (∀ s ∈ I, principalNormal (planarRealCurve k₁ s₀) s =
        toLp 2 ![-Real.sin (planarAngle k₁ s₀ s), Real.cos (planarAngle k₁ s₀ s)]) := by
  have hIopen : IsOpen I := hI.isOpen
  let θ : ℝ → ℝ := planarAngle k₁ s₀
  let α : ℝ → EuclideanSpace ℝ (Fin 2) := planarRealCurve k₁ s₀
  have hθ_has : ∀ s ∈ I, HasDerivAt θ (k₁ s) s := fun s hs ↦
    hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hk₁.continuousOn hs
  have hθ_smooth : ContDiffOn ℝ 2 θ I := contDiffOn_intervalIntegral hI hs₀ hk₁
  have hcos_smooth : ContDiffOn ℝ 2 (fun u ↦ Real.cos (θ u)) I :=
    Real.contDiff_cos.comp_contDiffOn hθ_smooth
  have hsin_smooth : ContDiffOn ℝ 2 (fun u ↦ Real.sin (θ u)) I :=
    Real.contDiff_sin.comp_contDiffOn hθ_smooth
  have hα_has : ∀ s ∈ I, HasDerivAt α (toLp 2 ![Real.cos (θ s), Real.sin (θ s)]) s :=
    fun s hs ↦ hasDerivAt_vec2
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hcos_smooth.continuousOn hs)
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hsin_smooth.continuousOn hs)
  have hα_smooth : ContDiffOn ℝ 3 α I :=
    contDiffOn_nat_succ_of_hasDerivAt hIopen hα_has (contDiffOn_vec2 hcos_smooth hsin_smooth)
  have hα_deriv : ∀ s ∈ I, deriv α s = toLp 2 ![Real.cos (θ s), Real.sin (θ s)] :=
    fun s hs ↦ (hα_has s hs).deriv
  have hα'_has : ∀ s ∈ I,
      HasDerivAt (deriv α) (k₁ s • toLp 2 ![-Real.sin (θ s), Real.cos (θ s)]) s := fun s hs ↦ by
    have h0 : HasDerivAt (fun u ↦ Real.cos (θ u)) (-Real.sin (θ s) * k₁ s) s :=
      (Real.hasDerivAt_cos (θ s)).comp s (hθ_has s hs)
    have h1 : HasDerivAt (fun u ↦ Real.sin (θ u)) (Real.cos (θ s) * k₁ s) s :=
      (Real.hasDerivAt_sin (θ s)).comp s (hθ_has s hs)
    have hv := hasDerivAt_vec2 h0 h1
    refine (hv.congr_of_eventuallyEq (Filter.eventually_of_mem (hIopen.mem_nhds hs)
      fun u hu ↦ hα_deriv u hu)).congr_deriv ?_
    ext i; fin_cases i <;> simp <;> ring
  have hα_spd : ∀ s ∈ I, ‖deriv α s‖ = 1 := fun s hs ↦ by
    rw [hα_deriv s hs]; exact norm_unit_vec2 (θ s)
  have hα_curv : ∀ s ∈ I, frenetCurvature α s = k₁ s := fun s hs ↦ by
    rw [frenetCurvature_of_unitSpeed
      ((hα_smooth.of_le (by norm_num)).contDiffAt (hIopen.mem_nhds hs))
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) hα_spd), (hα'_has s hs).deriv,
      norm_smul, norm_normal_vec2, mul_one, Real.norm_of_nonneg (hk₁_pos s hs).le]
  have hα_norm : ∀ s ∈ I, principalNormal α s = toLp 2 ![-Real.sin (θ s), Real.cos (θ s)] :=
    fun s hs ↦ by
      rw [principalNormal_def, curveNormalAccel_of_unitSpeed
        ((hα_smooth.of_le (by norm_num)).contDiffAt (hIopen.mem_nhds hs))
        (Filter.eventually_of_mem (hIopen.mem_nhds hs) hα_spd), (hα'_has s hs).deriv,
        norm_smul, norm_normal_vec2, mul_one, Real.norm_of_nonneg (hk₁_pos s hs).le,
        smul_smul, inv_mul_cancel₀ (hk₁_pos s hs).ne', one_smul]
  exact ⟨hα_smooth, hα_spd, hα_curv, hα_norm⟩

/-- The dual part `planarDualCurve k₁ k₂ s₀` satisfies the normal-direction differential equation
$\beta'(s) = (\int_{s_0}^s k_2(w)\,\mathrm{d}w) N_\alpha(s)$ on $I$. -/
theorem deriv_planarDualCurve_eq_smul_principalNormal {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s)
    (hk₂ : ContinuousOn k₂ I) {s : ℝ} (hs : s ∈ I) :
    deriv (planarDualCurve k₁ k₂ s₀) s =
      (∫ w in s₀..s, k₂ w) • principalNormal (planarRealCurve k₁ s₀) s := by
  let θ : ℝ → ℝ := planarAngle k₁ s₀
  let lam : ℝ → ℝ := fun u ↦ ∫ w in s₀..u, k₂ w
  have hθ_cont : ContinuousOn θ I :=
    (contDiffOn_intervalIntegral hI hs₀ hk₁).continuousOn
  have hlam_cont : ContinuousOn lam I := fun u hu ↦
    (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hk₂ hu).continuousAt.continuousWithinAt
  have hf₀_cont : ContinuousOn (fun u ↦ lam u * (-Real.sin (θ u))) I :=
    hlam_cont.mul (Real.continuous_sin.comp_continuousOn hθ_cont).neg
  have hf₁_cont : ContinuousOn (fun u ↦ lam u * Real.cos (θ u)) I :=
    hlam_cont.mul (Real.continuous_cos.comp_continuousOn hθ_cont)
  have h0 := hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hf₀_cont hs
  have h1 := hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hf₁_cont hs
  have hβ_deriv : deriv (planarDualCurve k₁ k₂ s₀) s =
      lam s • toLp 2 ![-Real.sin (θ s), Real.cos (θ s)] := by
    refine ((hasDerivAt_vec2 h0 h1).congr_deriv ?_).deriv
    ext i; fin_cases i <;> simp
  rw [hβ_deriv, (frenetCurvature_planarRealCurve hI hs₀ hk₁ hk₁_pos).2.2.2 s hs]

/-- The acceleration of `planarDualCurve k₁ k₂ s₀` projects onto the principal normal of
`planarRealCurve k₁ s₀` as $\langle \beta''(s), N_\alpha(s)\rangle = k_2(s)$ on $I$. -/
theorem inner_deriv2_planarDualCurve_principalNormal {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s)
    (hk₂ : ContDiffOn ℝ 1 k₂ I) {s : ℝ} (hs : s ∈ I) :
    ⟪deriv (deriv (planarDualCurve k₁ k₂ s₀)) s,
      principalNormal (planarRealCurve k₁ s₀) s⟫ = k₂ s := by
  have hIopen : IsOpen I := hI.isOpen
  let θ : ℝ → ℝ := planarAngle k₁ s₀
  let lam : ℝ → ℝ := fun u ↦ ∫ w in s₀..u, k₂ w
  let β : ℝ → EuclideanSpace ℝ (Fin 2) := planarDualCurve k₁ k₂ s₀
  have hθ_has : ∀ u ∈ I, HasDerivAt θ (k₁ u) u := fun u hu ↦
    hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hk₁.continuousOn hu
  have hlam_has : ∀ u ∈ I, HasDerivAt lam (k₂ u) u := fun u hu ↦
    hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hk₂.continuousOn hu
  have hα_props := frenetCurvature_planarRealCurve hI hs₀ hk₁ hk₁_pos
  have hβ_deriv : ∀ u ∈ I, deriv β u = lam u • toLp 2 ![-Real.sin (θ u), Real.cos (θ u)] :=
    fun u hu ↦ by
      rw [deriv_planarDualCurve_eq_smul_principalNormal hI hs₀ hk₁ hk₁_pos hk₂.continuousOn hu,
        hα_props.2.2.2 u hu]
  have hsin_neg : HasDerivAt (fun u ↦ -Real.sin (θ u)) (-Real.cos (θ s) * k₁ s) s := by
    refine (((Real.hasDerivAt_sin (θ s)).comp s (hθ_has s hs)).neg).congr_deriv ?_
    change -(Real.cos (θ s) * k₁ s) = _; ring
  have h0 : HasDerivAt (fun u ↦ lam u * (-Real.sin (θ u)))
      (k₂ s * (-Real.sin (θ s)) + lam s * (-Real.cos (θ s) * k₁ s)) s :=
    (hlam_has s hs).mul hsin_neg
  have h1 : HasDerivAt (fun u ↦ lam u * Real.cos (θ u))
      (k₂ s * Real.cos (θ s) + lam s * (-Real.sin (θ s) * k₁ s)) s :=
    (hlam_has s hs).mul ((Real.hasDerivAt_cos (θ s)).comp s (hθ_has s hs))
  have hβ'_has : HasDerivAt (deriv β)
      (k₂ s • toLp 2 ![-Real.sin (θ s), Real.cos (θ s)] +
        (lam s * k₁ s) • toLp 2 ![-Real.cos (θ s), -Real.sin (θ s)]) s := by
    refine ((hasDerivAt_vec2 h0 h1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hIopen.mem_nhds hs) fun u hu ↦ ?_)).congr_deriv ?_
    · rw [hβ_deriv u hu]; ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp <;> ring
  rw [hβ'_has.deriv, hα_props.2.2.2 s hs, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, euclidean_inner_eq_sum, euclidean_inner_eq_sum, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination k₂ s * Real.sin_sq_add_cos_sq (θ s)

/-- Given $C^1$ functions $k_1, k_2 : \mathbb{R} \to \mathbb{R}$ on an open interval $I$ with
$k_1 > 0$ and $s_0 \in I$, the explicit curve `planarDualSpaceCurve k₁ k₂ s₀` is $C^3$ and
parametrized by arc length on $I$ with dual curvature $k_1(s) + \varepsilon k_2(s)$, and the real
part of any $C^2$ arc-length planar dual curve with the same dual curvature differs from its real
part by a rigid motion of $\mathbb{R}^2$. -/
theorem exists_planar_dualCurve_of_dualCurvature_parts {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {s₀ : ℝ} (hs₀ : s₀ ∈ I) {k₁ k₂ : ℝ → ℝ}
    (hk₁ : ContDiffOn ℝ 1 k₁ I) (hk₁_pos : ∀ s ∈ I, 0 < k₁ s) (hk₂ : ContDiffOn ℝ 1 k₂ I) :
    let γ : ℝ → DualSpace 2 := planarDualSpaceCurve k₁ k₂ s₀
    ContDiffOn ℝ 3 γ I ∧
      IsArcLengthDualCurveOn γ I ∧
      (∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl (k₁ s) + TrivSqZeroExt.inr (k₂ s)) ∧
      (∀ γ₂ : ℝ → DualSpace 2, ContDiffOn ℝ 2 γ₂ I → IsArcLengthDualCurveOn γ₂ I →
        (∀ s ∈ I, dualCurvature γ₂ s = TrivSqZeroExt.inl (k₁ s) + TrivSqZeroExt.inr (k₂ s)) →
        ∃ (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
          (p₀ : EuclideanSpace ℝ (Fin 2)),
          ∀ s ∈ I, realPartCurve γ₂ s = Q (realPartCurve γ s) + p₀) := by
  have hIopen : IsOpen I := hI.isOpen
  let θ : ℝ → ℝ := planarAngle k₁ s₀
  let lam : ℝ → ℝ := fun u ↦ ∫ w in s₀..u, k₂ w
  let α : ℝ → EuclideanSpace ℝ (Fin 2) := planarRealCurve k₁ s₀
  let β : ℝ → EuclideanSpace ℝ (Fin 2) := planarDualCurve k₁ k₂ s₀
  let γ : ℝ → DualSpace 2 := planarDualSpaceCurve k₁ k₂ s₀
  obtain ⟨hα_smooth, hα_spd, hα_curv, _⟩ :=
    frenetCurvature_planarRealCurve hI hs₀ hk₁ hk₁_pos
  have hθ_smooth : ContDiffOn ℝ 2 θ I := contDiffOn_intervalIntegral hI hs₀ hk₁
  have hlam_smooth : ContDiffOn ℝ 2 lam I := contDiffOn_intervalIntegral hI hs₀ hk₂
  have hcos_smooth : ContDiffOn ℝ 2 (fun u ↦ Real.cos (θ u)) I :=
    Real.contDiff_cos.comp_contDiffOn hθ_smooth
  have hsin_smooth : ContDiffOn ℝ 2 (fun u ↦ Real.sin (θ u)) I :=
    Real.contDiff_sin.comp_contDiffOn hθ_smooth
  let f₀ : ℝ → ℝ := fun u ↦ lam u * (-Real.sin (θ u))
  let f₁ : ℝ → ℝ := fun u ↦ lam u * Real.cos (θ u)
  have hf₀_smooth : ContDiffOn ℝ 2 f₀ I := hlam_smooth.mul hsin_smooth.neg
  have hf₁_smooth : ContDiffOn ℝ 2 f₁ I := hlam_smooth.mul hcos_smooth
  have hα_deriv : ∀ s ∈ I, deriv α s = toLp 2 ![Real.cos (θ s), Real.sin (θ s)] := fun s hs ↦
    (hasDerivAt_vec2
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hcos_smooth.continuousOn hs)
      (hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hsin_smooth.continuousOn hs)).deriv
  have hβ_has : ∀ s ∈ I,
      HasDerivAt β (lam s • toLp 2 ![-Real.sin (θ s), Real.cos (θ s)]) s := fun s hs ↦ by
    have h0 := hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hf₀_smooth.continuousOn hs
    have h1 := hasDerivAt_intervalIntegral_of_continuousOn hI hs₀ hf₁_smooth.continuousOn hs
    refine (hasDerivAt_vec2 h0 h1).congr_deriv ?_
    ext i; fin_cases i <;> simp [f₀, f₁]
  have hβ_smooth : ContDiffOn ℝ 3 β I := by
    refine contDiffOn_nat_succ_of_hasDerivAt hIopen hβ_has ?_
    refine (contDiffOn_vec2 hf₀_smooth hf₁_smooth).congr fun u _ ↦ ?_
    ext i; fin_cases i <;> simp [f₀, f₁]
  have hγ_smooth : ContDiffOn ℝ 3 γ I :=
    contDiffOn_dualVec_iff.mpr ⟨hα_smooth, hβ_smooth⟩
  have hγ_c2 : ContDiffOn ℝ 2 γ I := hγ_smooth.of_le (by norm_num)
  have harc : IsArcLengthDualCurveOn γ I := by
    rw [isArcLengthDualCurveOn_iff hIopen, realPartCurve_planarDualSpaceCurve,
      dualPartCurve_planarDualSpaceCurve]
    refine ⟨hγ_smooth.of_le (by norm_num), fun s hs ↦ ⟨hα_spd s hs, ?_⟩⟩
    rw [hα_deriv s hs, (hβ_has s hs).deriv, real_inner_smul_right, euclidean_inner_eq_sum,
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hcurv : ∀ s ∈ I, dualCurvature γ s = TrivSqZeroExt.inl (k₁ s) + TrivSqZeroExt.inr (k₂ s) :=
    fun s hs ↦ by
      rw [dualCurvature_eq_frenet hIopen hγ_c2 harc hs
          (by rw [realPartCurve_planarDualSpaceCurve, hα_curv s hs]; exact hk₁_pos s hs),
        realPartCurve_planarDualSpaceCurve, dualPartCurve_planarDualSpaceCurve, hα_curv s hs,
        inner_deriv2_planarDualCurve_principalNormal hI hs₀ hk₁ hk₁_pos hk₂ hs]
  refine ⟨hγ_smooth, harc, hcurv, fun γ₂ hγ₂ harc₂ hcurv₂ ↦ ?_⟩
  rw [realPartCurve_planarDualSpaceCurve]
  have hα₂_smooth : ContDiffOn ℝ 2 (realPartCurve γ₂) I := contDiffOn_realPartCurve hγ₂
  have hα₂_spd : ∀ s ∈ I, ‖deriv (realPartCurve γ₂) s‖ = 1 := fun s hs ↦
    (((isArcLengthDualCurveOn_iff hIopen).mp harc₂).2 s hs).1
  have hα₂_curv : ∀ s ∈ I, frenetCurvature α s = frenetCurvature (realPartCurve γ₂) s :=
    fun s hs ↦ by
      rw [hα_curv s hs, ← fst_dualCurvature hIopen hγ₂ harc₂ hs, hcurv₂ s hs]; simp
  exact exists_rigidMotion_planar_of_frenetCurvature_eq hI (hα_smooth.of_le (by norm_num))
    hα₂_smooth hα_spd hα₂_spd (fun s hs ↦ hα_curv s hs ▸ hk₁_pos s hs) hα₂_curv

/-- Existence of a planar arc-length dual curve with prescribed dual curvature: for every
dual-valued function $k_0 : \mathbb{R} \to \mathbb{D}$ whose real and dual components are $C^1$ on
an open interval $I$ with $\mathrm{Re}(k_0(s)) > 0$ on $I$, there exists a $C^3$ arc-length planar
dual curve $\gamma : \mathbb{R} \to \mathbb{D}^2$ with dual curvature $k_0$ on $I$, and its real
part is unique up to a rigid motion of $\mathbb{R}^2$ among $C^2$ arc-length planar dual curves
with dual curvature $k_0$. -/
theorem exists_planar_dualCurve_of_dualCurvature {I : Set ℝ} (hI : Real.IsOpenInterval I)
    {k₀ : ℝ → DualNumber ℝ}
    (hk₁ : ContDiffOn ℝ 1 (fun s ↦ (k₀ s).fst) I)
    (hk₂ : ContDiffOn ℝ 1 (fun s ↦ (k₀ s).snd) I)
    (hk_pos : ∀ s ∈ I, 0 < (k₀ s).fst) :
    ∃ γ : ℝ → DualSpace 2,
      ContDiffOn ℝ 3 γ I ∧
      IsArcLengthDualCurveOn γ I ∧
      (∀ s ∈ I, dualCurvature γ s = k₀ s) ∧
      (∀ γ₂ : ℝ → DualSpace 2, ContDiffOn ℝ 2 γ₂ I → IsArcLengthDualCurveOn γ₂ I →
        (∀ s ∈ I, dualCurvature γ₂ s = k₀ s) →
        ∃ (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
          (p₀ : EuclideanSpace ℝ (Fin 2)),
          ∀ s ∈ I, realPartCurve γ₂ s = Q (realPartCurve γ s) + p₀) := by
  obtain ⟨s₀, hs₀⟩ := hI.nonempty
  have hdecomp : ∀ s, TrivSqZeroExt.inl (k₀ s).fst + TrivSqZeroExt.inr (k₀ s).snd = k₀ s :=
    fun s ↦ by ext <;> simp
  obtain ⟨hγ_smooth, harc, hcurv, huniq⟩ :=
    exists_planar_dualCurve_of_dualCurvature_parts hI hs₀ hk₁ hk_pos hk₂
  refine ⟨planarDualSpaceCurve (fun s ↦ (k₀ s).fst) (fun s ↦ (k₀ s).snd) s₀,
    hγ_smooth, harc, fun s hs ↦ (hcurv s hs).trans (hdecomp s), fun γ₂ hγ₂ harc₂ hcurv₂ ↦ ?_⟩
  exact huniq γ₂ hγ₂ harc₂ fun s hs ↦ (hcurv₂ s hs).trans (hdecomp s).symm

/-! ### 4. Constant Dual Curvature $1 + \varepsilon$ Spiral Family -/

/-- Planar dual curve $\gamma(s) = (\cos s, \sin s) + \varepsilon (-(s + c_2)\sin s - \cos s,
(s + c_2)\cos s - \sin s) \in \mathbb{D}^2$ with constant dual curvature $1 + \varepsilon$. -/
noncomputable def example6Curve (c₂ s : ℝ) : DualSpace 2 :=
  dualVec (toLp 2 ![Real.cos s, Real.sin s])
    (toLp 2 ![-(s + c₂) * Real.sin s - Real.cos s, (s + c₂) * Real.cos s - Real.sin s])

lemma example6Curve_def (c₂ s : ℝ) :
    example6Curve c₂ s =
      dualVec (toLp 2 ![Real.cos s, Real.sin s])
        (toLp 2 ![-(s + c₂) * Real.sin s - Real.cos s, (s + c₂) * Real.cos s - Real.sin s]) := by
  rfl

@[simp, grind =] theorem realPartCurve_example6Curve (c₂ : ℝ) :
    realPartCurve (example6Curve c₂) = fun s ↦ toLp 2 ![Real.cos s, Real.sin s] := by
  funext s; rw [realPartCurve_def, example6Curve_def, realPartVec_dualVec]

@[simp, grind =] theorem dualPartCurve_example6Curve (c₂ : ℝ) :
    dualPartCurve (example6Curve c₂) = fun s ↦
      toLp 2 ![-(s + c₂) * Real.sin s - Real.cos s, (s + c₂) * Real.cos s - Real.sin s] := by
  funext s; rw [dualPartCurve_def, example6Curve_def, dualPartVec_dualVec]

/-- Identification of `example6Curve c₂` with the constant-curvature spiral model
`planarSpiralDualCurve 1 1 c₂`. -/
theorem example6Curve_eq_planarSpiralDualCurve (c₂ s : ℝ) :
    example6Curve c₂ s = planarSpiralDualCurve 1 1 c₂ s := by
  rw [example6Curve_def, planarSpiralDualCurve_def, dualVec_eq_iff]
  constructor
  · ext i; fin_cases i <;> simp [planarCircleAlpha_def]
  · ext i; fin_cases i <;> simp [planarSpiralBeta_def] <;> ring

theorem contDiff_example6Curve (c₂ : ℝ) : ContDiff ℝ ∞ (example6Curve c₂) := by
  rw [funext (example6Curve_def c₂), contDiff_dualVec_iff]
  refine ⟨contDiff_vec2 Real.contDiff_cos Real.contDiff_sin, contDiff_vec2 ?_ ?_⟩
  · exact ((contDiff_id.add contDiff_const).neg.mul Real.contDiff_sin).sub Real.contDiff_cos
  · exact ((contDiff_id.add contDiff_const).mul Real.contDiff_cos).sub Real.contDiff_sin

private lemma deriv_realPartCurve_example6Curve (c₂ s : ℝ) :
    deriv (realPartCurve (example6Curve c₂)) s = toLp 2 ![-Real.sin s, Real.cos s] := by
  rw [realPartCurve_example6Curve]
  exact (hasDerivAt_vec2 (Real.hasDerivAt_cos s) (Real.hasDerivAt_sin s)).deriv

/-- Velocity $\beta'(s) = (-(s + c_2)\cos s, -(s + c_2)\sin s)$ of the dual part of
`example6Curve c₂`. -/
theorem deriv_dualPartCurve_example6Curve (c₂ s : ℝ) :
    deriv (dualPartCurve (example6Curve c₂)) s =
      toLp 2 ![-(s + c₂) * Real.cos s, -(s + c₂) * Real.sin s] := by
  rw [dualPartCurve_example6Curve]
  have h0 : HasDerivAt (fun t : ℝ ↦ -(t + c₂) * Real.sin t - Real.cos t)
      (-(s + c₂) * Real.cos s) s := by
    refine (((((hasDerivAt_id' s).add_const c₂).neg).mul (Real.hasDerivAt_sin s)).sub
      (Real.hasDerivAt_cos s)).congr_deriv ?_
    dsimp only [Pi.neg_apply]; ring
  have h1 : HasDerivAt (fun t : ℝ ↦ (t + c₂) * Real.cos t - Real.sin t)
      (-(s + c₂) * Real.sin s) s := by
    refine ((((hasDerivAt_id' s).add_const c₂).mul (Real.hasDerivAt_cos s)).sub
      (Real.hasDerivAt_sin s)).congr_deriv ?_
    ring
  exact (hasDerivAt_vec2 h0 h1).deriv

theorem isArcLengthDualCurveOn_example6Curve (c₂ : ℝ) :
    IsArcLengthDualCurveOn (example6Curve c₂) Set.univ := by
  rw [isArcLengthDualCurveOn_iff isOpen_univ]
  refine ⟨(contDiff_example6Curve c₂).contDiffOn.of_le (by simp), fun s _ ↦ ⟨?_, ?_⟩⟩
  · rw [deriv_realPartCurve_example6Curve]; exact norm_normal_vec2 s
  · rw [deriv_realPartCurve_example6Curve, deriv_dualPartCurve_example6Curve,
      euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

theorem dualCurvature_example6Curve (c₂ s : ℝ) :
    dualCurvature (example6Curve c₂) s = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 := by
  have hd2_real : deriv (deriv (realPartCurve (example6Curve c₂))) s =
      toLp 2 ![-Real.cos s, -Real.sin s] := by
    rw [funext (deriv_realPartCurve_example6Curve c₂)]
    exact (hasDerivAt_vec2 (Real.hasDerivAt_sin s).neg (Real.hasDerivAt_cos s)).deriv
  have hd2_dual : deriv (deriv (dualPartCurve (example6Curve c₂))) s =
      toLp 2 ![-Real.cos s + (s + c₂) * Real.sin s, -Real.sin s - (s + c₂) * Real.cos s] := by
    rw [funext (deriv_dualPartCurve_example6Curve c₂)]
    have h0 : HasDerivAt (fun t : ℝ ↦ -(t + c₂) * Real.cos t)
        (-Real.cos s + (s + c₂) * Real.sin s) s := by
      refine ((((hasDerivAt_id' s).add_const c₂).neg).mul (Real.hasDerivAt_cos s)).congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + c₂) * Real.sin t)
        (-Real.sin s - (s + c₂) * Real.cos s) s := by
      refine ((((hasDerivAt_id' s).add_const c₂).neg).mul (Real.hasDerivAt_sin s)).congr_deriv ?_
      dsimp only [Pi.neg_apply]; ring
    exact (hasDerivAt_vec2 h0 h1).deriv
  rw [dualCurvature_def, deriv2_eq_dualVec isOpen_univ
      ((contDiff_example6Curve c₂).contDiffOn.of_le (by simp)) (Set.mem_univ s),
    hd2_real, hd2_dual, dualNorm_dualVec]
  have hnorm : ‖(toLp 2 ![-Real.cos s, -Real.sin s] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hinner : ⟪(toLp 2 ![-Real.cos s, -Real.sin s] : EuclideanSpace ℝ (Fin 2)),
      toLp 2 ![-Real.cos s + (s + c₂) * Real.sin s, -Real.sin s - (s + c₂) * Real.cos s]⟫ = 1 := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination Real.cos_sq_add_sin_sq s
  rw [hnorm, hinner, div_one]

/-! ### 5. Source Discrepancy Counterexamples -/

/-- For the pure real unit vector $e_1 = (1, 0, 0) \in \mathbb{R}^3$ with zero dual part, the real
part of `dualInner` equals $1$, whereas $\langle a_1, b_1\rangle = 0 \neq 1$. -/
theorem errata_sec1_bilinear_display_counterexample :
    let a₁ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![1, 0, 0]
    let a₂ : EuclideanSpace ℝ (Fin 3) := toLp 2 ![1, 0, 0]
    let b₁ : EuclideanSpace ℝ (Fin 3) := 0
    let b₂ : EuclideanSpace ℝ (Fin 3) := 0
    (dualInner (dualVec a₁ b₁) (dualVec a₂ b₂)).fst = 1 ∧
      ⟪a₁, b₁⟫ = 0 ∧
      dualInner (dualVec a₁ b₁) (dualVec a₂ b₂) ≠
        TrivSqZeroExt.inl ⟪a₁, b₁⟫ + TrivSqZeroExt.inr (⟪a₁, b₂⟫ + ⟪b₁, a₂⟫) := by
  dsimp only
  have ha : ‖(toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have hfst_val :
      (dualInner (dualVec (toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0)
        (dualVec (toLp 2 ![1, 0, 0]) 0)).fst = 1 := by
    rw [dualInner_dualVec]
    simp only [inner_zero_right, inner_zero_left, add_zero, TrivSqZeroExt.inr_zero,
      TrivSqZeroExt.fst_inl, real_inner_self_eq_norm_sq, ha]
  refine ⟨hfst_val, inner_zero_right _, fun h ↦ ?_⟩
  have hfst := congrArg TrivSqZeroExt.fst h
  rw [hfst_val, inner_zero_right] at hfst
  simp at hfst

/-- Negating `planarDualCurve` for $k_1 = 1$, $k_2 = 1$, and $s_0 = 0$ produces an arc-length
planar dual curve whose dual curvature is $1 - \varepsilon$ rather than $1 + \varepsilon$. -/
theorem errata_sec4_negated_planarDualCurve_counterexample :
    let k₁ : ℝ → ℝ := fun _ ↦ 1
    let k₂ : ℝ → ℝ := fun _ ↦ 1
    let γ_neg : ℝ → DualSpace 2 :=
      fun s ↦ dualVec (planarRealCurve k₁ 0 s) (-planarDualCurve k₁ k₂ 0 s)
    IsArcLengthDualCurveOn γ_neg Set.univ ∧
      ∀ s : ℝ,
        dualCurvature γ_neg s = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-1) ∧
          dualCurvature γ_neg s ≠ TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr 1 := by
  dsimp only
  have hneg_eq :
      (fun s ↦ dualVec (planarRealCurve (fun _ ↦ 1) 0 s)
        (-planarDualCurve (fun _ ↦ 1) (fun _ ↦ 1) 0 s)) =
      planarDualSpaceCurve (fun _ ↦ 1) (fun _ ↦ -1) 0 := by
    funext s
    rw [planarDualSpaceCurve_def, dualVec_eq_iff]
    refine ⟨rfl, ?_⟩
    have h1 : ∀ u : ℝ, (∫ _ in (0 : ℝ)..u, (-1 : ℝ)) = -(∫ _ in (0 : ℝ)..u, (1 : ℝ)) :=
      fun u ↦ intervalIntegral.integral_neg
    ext i; fin_cases i
    · change -(planarDualCurve (fun _ ↦ 1) (fun _ ↦ 1) 0 s).ofLp 0 =
        (planarDualCurve (fun _ ↦ 1) (fun _ ↦ -1) 0 s).ofLp 0
      rw [planarDualCurve_apply_zero, planarDualCurve_apply_zero]
      simp_rw [h1, neg_mul]
      exact intervalIntegral.integral_neg.symm
    · change -(planarDualCurve (fun _ ↦ 1) (fun _ ↦ 1) 0 s).ofLp 1 =
        (planarDualCurve (fun _ ↦ 1) (fun _ ↦ -1) 0 s).ofLp 1
      rw [planarDualCurve_apply_one, planarDualCurve_apply_one]
      simp_rw [h1, neg_mul]
      exact intervalIntegral.integral_neg.symm
  rw [hneg_eq]
  obtain ⟨_, harc, hcurv, _⟩ :=
    exists_planar_dualCurve_of_dualCurvature_parts Real.isOpenInterval_univ (Set.mem_univ (0 : ℝ))
      (k₁ := fun _ ↦ 1) (k₂ := fun _ ↦ -1) contDiffOn_const (fun _ _ ↦ zero_lt_one)
      contDiffOn_const
  refine ⟨harc, fun s ↦ ⟨hcurv s (Set.mem_univ s), ?_⟩⟩
  rw [hcurv s (Set.mem_univ s)]
  intro h
  have hsnd := congrArg TrivSqZeroExt.snd h
  norm_num at hsnd

end Papers.arxiv_2411_19494
