module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On some global implicit
   function theorems for set-valued inclusions with applications to parametric vector
   optimization", arXiv:2405.01123, https://arxiv.org/abs/2405.01123v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Compactness.Paracompact
public import Papers.arxiv_2405_01123.ConeIncrease
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Unconstrained Parameterized Set-Valued Inclusions and Global Implicit Functions

This module formalizes Section 3.1 of Amos Uderzo, *"On some global implicit function theorems for
set-valued inclusions with applications to parametric vector optimization"* (`arXiv:2405.01123v1`),
in Lean 4 under standard Lean axioms: unconstrained solution mappings and excess merit functions
(`SVI_p`), global solvability and error bounds, Lipschitz lower semicontinuity recovery, compactly
generated operator and matrix fans, closedness and convexity of solution sets, global lower
hemicontinuity, Michael-selection global implicit functions on paracompact `R₁` spaces (with a
3-point non-`R₁` paracompact counterexample), and the nonlinear-plus-fan-plus-matrix family
together with its concrete planar rescaled-rotation specialization.

## Main declarations

- `Papers.arxiv_2405_01123.sviSol`, `Papers.arxiv_2405_01123.sviMerit`,
  `Papers.arxiv_2405_01123.sviSol_eq_zero_sublevel`,
  `Papers.arxiv_2405_01123.globalIncreaseConst`.
- `Papers.arxiv_2405_01123.infEDist_sviSol_le`,
  `Papers.arxiv_2405_01123.global_solvability_svi`,
  `Papers.arxiv_2405_01123.infDist_sviSol_le_of_ne_top`,
  `Papers.arxiv_2405_01123.exists_excess_lt_top_of_isBounded_diff`,
  `Papers.arxiv_2405_01123.exists_lipschitz_lsc_sviSol`.
- `Papers.arxiv_2405_01123.compactFan`, `Papers.arxiv_2405_01123.fanLipConst`,
  `Papers.arxiv_2405_01123.matrixFan`, `Papers.arxiv_2405_01123.isConeConcave_compactFan`,
  `Papers.arxiv_2405_01123.exists_norm_eq_fanLipConst`,
  `Papers.arxiv_2405_01123.isSetLipschitzWith_compactFan`.
- `Papers.arxiv_2405_01123.isClosed_sviSol`, `Papers.arxiv_2405_01123.convex_sviSol`,
  `Papers.arxiv_2405_01123.lowerHemicontinuous_sviSol`,
  `Papers.arxiv_2405_01123.exists_continuous_selection_svi`,
  `Papers.arxiv_2405_01123.UnconstrainedForkP`,
  `Papers.arxiv_2405_01123.exists_nonR1_paracompact_counterexample_svi`.
- `Papers.arxiv_2405_01123.matrixNonlinearFanF`,
  `Papers.arxiv_2405_01123.exists_continuous_selection_matrixNonlinearFan`,
  `Papers.arxiv_2405_01123.planarRotNonlinearFanF`,
  `Papers.arxiv_2405_01123.planarRotSelection`,
  `Papers.arxiv_2405_01123.mem_sviSol_planarRotSelection`,
  `Papers.arxiv_2405_01123.globalIncreaseConst_planarRotNonlinearFan_lt_unperturbed`,
  `Papers.arxiv_2405_01123.half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan`.

## Source correspondence

- `(SVI_p)`, `\label{in:incFmapCX}`: `sviSol`,
  `sviMerit`, `sviSol_eq_zero_sublevel`, `sviSol_eq_nonpos_sublevel`, `globalIncreaseConst`.
- Proposition 3.1, Remark 5, and
  `\label{ne:SmapLiplsc}`, `\label{in:mefcalmab}`: `infEDist_sviSol_le`, `global_solvability_svi`,
  `infDist_sviSol_le_of_ne_top`, `exists_excess_lt_top_of_isBounded_diff`,
  `exists_lipschitz_lsc_sviSol`.
- Example 3.2: `compactFan`, `fanLipConst`,
  `matrixFan`, `nonempty_compactFan`, `isCompact_compactFan`, `convex_compactFan`,
  `compactFan_smul`, `compactFan_convex_comb_subset`, `isConeConcave_compactFan`,
  `exists_norm_eq_fanLipConst`, `isSetLipschitzWith_compactFan`, `isConeConcave_matrixFan`,
  `isSetLipschitzWith_matrixFan`.
- Lemma 3.3: `isClosed_sviSol`, `convex_sviSol`.
- Theorem 3.4: `lowerHemicontinuous_sviSol`,
  `exists_continuous_selection_svi`, `UnconstrainedForkP`,
  `exists_nonR1_paracompact_counterexample_svi`.
- Example 3.5:
  `matrixLinearMinIncrease`, `matrixNonlinearFanF`,
  `exists_continuous_selection_matrixNonlinearFan`, `planarRotNonlinearFanF`, `planarRotSelection`,
  `continuous_planarRotSelection`, `mem_sviSol_planarRotSelection`,
  `exists_continuous_selection_planarRotNonlinearFan`,
  `globalIncreaseConst_planarRotNonlinearFan_lt_unperturbed`,
  `half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan`.

## Formalization Notes

- Theorem 3.4 (`\label{thm:gloimpfun}`, lines 891–920) states unseparated paracompactness
  (`ParacompactSpace P`, lines 878–881), whereas Michael's selection theorem (`[15, Theorem 3.2'']`)
  requires `[R1Space P]` (giving `NormalSpace P`): `exists_nonR1_paracompact_counterexample_svi`
  exhibits a 3-point compact paracompact non-`R₁` space `UnconstrainedForkP` satisfying all standing
  and local hypotheses with no continuous selection, and `exists_continuous_selection_svi` adds
  `[R1Space P]` while `lowerHemicontinuous_sviSol` holds without separation or paracompactness.
- Example 3.5 (line 1069) writes `\alpha_{\mathcal{F}, \mathbb{R}^2_+} = 3 / \sqrt{2} + 1` (the
  unperturbed bound `\sigma_M`); at `p = 0, x = (1/10, 1/10)`, one has
  `\alpha_{\mathcal{F}, \mathbb{R}^2_+} \le 5 / (2\sqrt{2}) + 1 < 3 / \sqrt{2} + 1`
  (`globalIncreaseConst_planarRotNonlinearFan_lt_unperturbed`), while perturbation stability yields
  `1 < (3 / \sqrt{2} + 1) / 2 \le \alpha_{\mathcal{F}, \mathbb{R}^2_+}`
  (`half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan`), preserving all conclusions.
-/

@[expose] public section

namespace Papers.arxiv_2405_01123

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Unconstrained Parameterized Set-Valued Inclusion Data (`SVI_p`) -/

section ProblemData

/-- The *solution mapping*
`\mathcal{S}(p) = \{x \in X : \mathcal{F}(p, x) \subseteq \mathcal{C}(p)\}` of `(SVI_p)`. -/
def sviSol {P X Y : Type*} (C : P → Set Y) (F : P → X → Set Y) (p : P) : Set X :=
  {x | F p x ⊆ C p}

/-- Definitional equation for `sviSol`. -/
theorem sviSol_def {P X Y : Type*} (C : P → Set Y) (F : P → X → Set Y) (p : P) :
    sviSol C F p = {x | F p x ⊆ C p} := rfl

@[simp, grind =]
theorem mem_sviSol_iff {P X Y : Type*} {C : P → Set Y} {F : P → X → Set Y} {p : P} {x : X} :
    x ∈ sviSol C F p ↔ F p x ⊆ C p := Iff.rfl

/-- The *excess merit function* `\nu(p, x) = \mathrm{exc}(\mathcal{F}(p, x); \mathcal{C}(p))`. -/
noncomputable def sviMerit {P X Y : Type*} [PseudoMetricSpace Y]
    (C : P → Set Y) (F : P → X → Set Y) (p : P) (x : X) : ℝ≥0∞ :=
  Metric.hausdorffESemidist (F p x) (C p)

/-- Definitional equation for `sviMerit`. -/
theorem sviMerit_def {P X Y : Type*} [PseudoMetricSpace Y]
    (C : P → Set Y) (F : P → X → Set Y) (p : P) (x : X) :
    sviMerit C F p x = Metric.hausdorffESemidist (F p x) (C p) := rfl

/-- When `C p` is closed, `x ∈ sviSol C F p` if and only if `sviMerit C F p x = 0`. -/
theorem mem_sviSol_iff_sviMerit_eq_zero {P X Y : Type*} [PseudoMetricSpace Y]
    {C : P → Set Y} {F : P → X → Set Y} {p : P} (hC : IsClosed (C p)) {x : X} :
    x ∈ sviSol C F p ↔ sviMerit C F p x = 0 := by
  rw [mem_sviSol_iff, sviMerit_def, hC.hausdorffESemidist_eq_zero_iff]

/-- Zero-sublevel representation `sviSol C F p = {x | sviMerit C F p x = 0}` for closed `C p`. -/
theorem sviSol_eq_zero_sublevel {P X Y : Type*} [PseudoMetricSpace Y]
    {C : P → Set Y} {F : P → X → Set Y} {p : P} (hC : IsClosed (C p)) :
    sviSol C F p = {x | sviMerit C F p x = 0} :=
  Set.ext fun _ ↦ mem_sviSol_iff_sviMerit_eq_zero hC

/-- Nonpositive-sublevel representation `sviSol C F p = {x | sviMerit C F p x ≤ 0}`. -/
theorem sviSol_eq_nonpos_sublevel {P X Y : Type*} [PseudoMetricSpace Y]
    {C : P → Set Y} {F : P → X → Set Y} {p : P} (hC : IsClosed (C p)) :
    sviSol C F p = {x | sviMerit C F p x ≤ 0} := by
  ext x; simp [mem_sviSol_iff_sviMerit_eq_zero hC]

/-- The *global increase constant*
`\alpha_{\mathcal{F}, \mathcal{C}} = \inf \{\mathrm{inc}(\mathcal{F}(p, \cdot); \mathcal{C}(p); x) :
\mathcal{F}(p, x) \not\subseteq \mathcal{C}(p)\}` in `ℝ≥0∞`. -/
noncomputable def globalIncreaseConst {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (C : P → Set Y) (F : P → X → Set Y) : ℝ≥0∞ :=
  ⨅ (p : P) (x : X) (_ : ¬ F p x ⊆ C p), exactConeIncreaseBound (C p) (F p) x

/-- Definitional equation for `globalIncreaseConst`. -/
theorem globalIncreaseConst_def {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (C : P → Set Y) (F : P → X → Set Y) :
    globalIncreaseConst C F =
      ⨅ (p : P) (x : X) (_ : ¬ F p x ⊆ C p), exactConeIncreaseBound (C p) (F p) x := rfl

/-- Pointwise upper bound on `globalIncreaseConst` whenever `¬ F p x ⊆ C p`. -/
theorem globalIncreaseConst_le_of_not_subset {P X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {C : P → Set Y} {F : P → X → Set Y} {p : P} {x : X}
    (h : ¬ F p x ⊆ C p) :
    globalIncreaseConst C F ≤ exactConeIncreaseBound (C p) (F p) x :=
  iInf_le_of_le p (iInf_le_of_le x (iInf_le _ h))

/-- Lower-bound characterization of `globalIncreaseConst`. -/
theorem le_globalIncreaseConst_iff {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {C : P → Set Y} {F : P → X → Set Y} {r : ℝ≥0∞} :
    r ≤ globalIncreaseConst C F ↔
      ∀ (p : P) (x : X), ¬ F p x ⊆ C p → r ≤ exactConeIncreaseBound (C p) (F p) x := by
  simp [globalIncreaseConst_def]

@[simp]
theorem one_le_globalIncreaseConst {P X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (C : P → Set Y) (F : P → X → Set Y) :
    1 ≤ globalIncreaseConst C F :=
  le_globalIncreaseConst_iff.mpr fun _ _ _ ↦ one_le_exactConeIncreaseBound

end ProblemData

/-! ### 2. Global Solvability, Bounded-Difference Criterion, and Quantitative Stability -/

section GlobalSolvability

/-- Core variational existence and distance bound for `(SVI_p)` at a fixed rate `α > 1` below
`globalIncreaseConst C F`. -/
theorem exists_mem_sviSol_and_edist_le {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : P → Set Y} {F : P → X → Set Y}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) (C p) < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : ENNReal.ofReal α < globalIncreaseConst C F) (x₀ : X) (p : P) :
    ∃ x_p ∈ sviSol C F p,
      edist x_p x₀ ≤ Metric.hausdorffESemidist (F p x₀) (C p) / ENNReal.ofReal (α - 1) := by
  let φ : X → ℝ≥0∞ := fun x ↦ Metric.hausdorffESemidist (F p x) (C p)
  have hφ_lsc : LowerSemicontinuous φ :=
    LowerHemicontinuous.lowerSemicontinuous_hausdorffESemidist (hlsc p) _
  obtain ⟨xhat, hxhat⟩ := hfin p
  have hκ_pos : 0 < α - 1 := sub_pos.mpr hα₁
  have hstep : ∀ x : X, 0 < φ x → φ x ≠ ⊤ →
      ∃ u : X, u ≠ x ∧ φ u + ENNReal.ofReal ((α - 1) * dist x u) ≤ φ x := by
    intro x hx_pos hx_top
    have hnot_sub : ¬ F p x ⊆ C p :=
      (hausdorffESemidist_pos_iff_not_subset (hC p).isClosed).mp hx_pos
    obtain ⟨δ_α, hinc_α⟩ := exists_delta_of_lt_exactConeIncreaseBound hα₁
      (lt_of_lt_of_le hα₂ (globalIncreaseConst_le_of_not_subset hnot_sub))
    obtain ⟨δ_s, hδ_s_pos, hball_pos⟩ :=
      Metric.eventually_nhds_iff_ball.mp (lowerSemicontinuousAt_iff.mp (hφ_lsc x) 0 hx_pos)
    set r : ℝ := min (δ_s / 2) δ_α
    have hr_pos : 0 < r := lt_min (half_pos hδ_s_pos) hinc_α.2.1
    obtain ⟨u, hu_cball, hu_sub⟩ := hinc_α.2.2 r hr_pos (min_le_right _ _)
    have hu_ne : u ≠ x :=
      ne_of_isConeIncreasingWithAt_of_not_subset (hC p) hnot_sub hx_top hinc_α hr_pos hu_sub
    have hφu_pos : 0 < φ u := hball_pos u (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hu_cball)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_s_pos))))
    have hφx_add_pos : 0 < Metric.hausdorffESemidist (F p x + C p) (C p) := by
      rwa [(hC p).hausdorffESemidist_add_eq]
    have h_add_r :
        φ u + ENNReal.ofReal ((α - 1) * r) + ENNReal.ofReal r ≤ φ x + ENNReal.ofReal r := by
      calc
        φ u + ENNReal.ofReal ((α - 1) * r) + ENNReal.ofReal r
          = φ u + ENNReal.ofReal (α * r) := by
            rw [add_assoc, ← ENNReal.ofReal_add (mul_nonneg hκ_pos.le hr_pos.le) hr_pos.le]
            congr 2; ring
        _ = Metric.hausdorffESemidist (Metric.cthickening (α * r) (F p u)) (C p) :=
          ((hC p).hausdorffESemidist_cthickening_eq
            (mul_nonneg (zero_lt_one.trans hα₁).le hr_pos.le) hφu_pos).symm
        _ ≤ Metric.hausdorffESemidist (Metric.cthickening r (F p x + C p)) (C p) :=
          Metric.hausdorffESemidist_mono_left hu_sub
        _ = φ x + ENNReal.ofReal r := by
          rw [(hC p).hausdorffESemidist_cthickening_eq hr_pos.le hφx_add_pos,
            (hC p).hausdorffESemidist_add_eq]
    have h_r_le : φ u + ENNReal.ofReal ((α - 1) * r) ≤ φ x :=
      (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_add_r
    have hdist_le : dist x u ≤ r := dist_comm x u ▸ Metric.mem_closedBall.mp hu_cball
    exact ⟨u, hu_ne, (add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hdist_le hκ_pos.le))).trans h_r_le⟩
  obtain ⟨x_p, hx_zero, hx_edist⟩ :=
    exists_eq_zero_and_edist_le_of_forall_lt_top hφ_lsc ⟨xhat, hxhat.ne⟩ hκ_pos hstep x₀
  exact ⟨x_p, (hC p).isClosed.hausdorffESemidist_eq_zero_iff.mp hx_zero, hx_edist⟩

/-- Solution nonemptiness and `Metric.infEDist` error bound at rate
`α ∈ (1, globalIncreaseConst C F)`. -/
theorem infEDist_sviSol_le {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : P → Set Y} {F : P → X → Set Y}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) (C p) < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : ENNReal.ofReal α < globalIncreaseConst C F) (x₀ : X) (p : P) :
    (sviSol C F p).Nonempty ∧
      Metric.infEDist x₀ (sviSol C F p) ≤
        Metric.hausdorffESemidist (F p x₀) (C p) / ENNReal.ofReal (α - 1) := by
  obtain ⟨x_p, hx_mem, hx_edist⟩ := exists_mem_sviSol_and_edist_le hC hfin hlsc hα₁ hα₂ x₀ p
  exact ⟨⟨x_p, hx_mem⟩,
    (Metric.infEDist_le_edist_of_mem hx_mem).trans (edist_comm x₀ x_p ▸ hx_edist)⟩

private theorem exists_real_rate_between_one_and {c : ℝ≥0∞} (hc : 1 < c) :
    ∃ α : ℝ, 1 < α ∧ ENNReal.ofReal α < c := by
  by_cases htop : c = ⊤
  · exact ⟨2, one_lt_two, htop ▸ ENNReal.ofReal_lt_top⟩
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (zero_lt_one.trans hc).ne' htop
    have hc' : ENNReal.ofReal 1 < ENNReal.ofReal c.toReal := by
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal htop]
    have h1_lt : 1 < c.toReal := (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hc'
    refine ⟨(1 + c.toReal) / 2, by linarith, ?_⟩
    exact ((ENNReal.ofReal_lt_ofReal_iff hc_pos).mpr (by linarith)).trans_eq
      (ENNReal.ofReal_toReal htop)

/-- **Global solvability and variational error bound for `(SVI_p)`**: under proper nontrivial
cones `C p`, finite excess at one point per parameter, lower hemicontinuous `F p`, and
`1 < globalIncreaseConst C F`, every `sviSol C F p` is nonempty and satisfies the distance bound
`infEDist x₀ (sviSol C F p) ≤ hausdorffESemidist (F p x₀) (C p) / ofReal (α - 1)`. -/
theorem global_solvability_svi {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : P → Set Y} {F : P → X → Set Y}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) (C p) < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hα_gt : 1 < globalIncreaseConst C F) :
    (∀ p : P, (sviSol C F p).Nonempty) ∧
      ∀ ⦃α : ℝ⦄, 1 < α → ENNReal.ofReal α < globalIncreaseConst C F →
        ∀ (x₀ : X) (p : P),
          Metric.infEDist x₀ (sviSol C F p) ≤
            Metric.hausdorffESemidist (F p x₀) (C p) / ENNReal.ofReal (α - 1) := by
  obtain ⟨α₀, hα₀_gt, hα₀_lt⟩ := exists_real_rate_between_one_and hα_gt
  refine ⟨fun p ↦ ?_, fun _ hα₁ hα₂ x₀ p ↦ (infEDist_sviSol_le hC hfin hlsc hα₁ hα₂ x₀ p).2⟩
  obtain ⟨xhat, _⟩ := hfin p
  exact (infEDist_sviSol_le hC hfin hlsc hα₀_gt hα₀_lt xhat p).1

/-- Real-valued `Metric.infDist` corollary when `Metric.hausdorffESemidist (F p x₀) (C p) ≠ ⊤`. -/
theorem infDist_sviSol_le_of_ne_top {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {C : P → Set Y} {F : P → X → Set Y}
    (hC : ∀ p : P, IsProperNontrivialCone (C p))
    (hfin : ∀ q : P, ∃ xhat : X, Metric.hausdorffESemidist (F q xhat) (C q) < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    {α : ℝ} (hα₁ : 1 < α) (hα₂ : ENNReal.ofReal α < globalIncreaseConst C F)
    {x₀ : X} {p : P} (hx₀ : Metric.hausdorffESemidist (F p x₀) (C p) ≠ ⊤) :
    Metric.infDist x₀ (sviSol C F p) ≤
      (Metric.hausdorffESemidist (F p x₀) (C p)).toReal / (α - 1) := by
  obtain ⟨hne, hed⟩ := infEDist_sviSol_le hC hfin hlsc hα₁ hα₂ x₀ p
  have hκ_pos : 0 < α - 1 := sub_pos.mpr hα₁
  rw [Metric.infDist]
  rw [← ENNReal.ofReal_toReal hx₀, ← ENNReal.ofReal_div_of_pos hκ_pos] at hed
  have hle := (ENNReal.toReal_le_toReal (Metric.infEDist_ne_top hne) ENNReal.ofReal_ne_top).mpr hed
  rwa [ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hκ_pos.le)] at hle

/-- Bounded-difference criterion for the finite-excess hypothesis. -/
theorem exists_excess_lt_top_of_isBounded_diff {P X Y : Type*} [NormedAddCommGroup Y]
    {C : P → Set Y} {F : P → X → Set Y} (hC : ∀ p : P, (C p).Nonempty)
    (hbdd : ∀ p : P, ∃ xhat : X, IsBounded (F p xhat \ C p)) :
    ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) (C p) < ⊤ := fun p ↦ by
  obtain ⟨xhat, hxhat⟩ := hbdd p
  exact ⟨xhat, (hausdorffESemidist_ne_top_of_isBounded_diff (hC p) hxhat).lt_top⟩

/-- Quantitative Lipschitz lower semicontinuity of `sviSol (fun _ ↦ C) F` at `(p₀, x₀)` recovered
from global solvability under Lipschitz upper semicontinuous parameter dependence at `p₀`. -/
theorem exists_lipschitz_lsc_sviSol {P X Y : Type*} [MetricSpace P] [MetricSpace X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC : IsProperNontrivialCone C) {F : P → X → Set Y}
    (hfin : ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) C < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hα_gt : 1 < globalIncreaseConst (fun _ ↦ C) F)
    {p₀ : P} {x₀ : X} (hx₀ : x₀ ∈ sviSol (fun _ ↦ C) F p₀) {ℓ₀ δ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (hδ₀ : 0 < δ₀)
    (husc_lip : ∀ p ∈ Metric.closedBall p₀ δ₀,
      F p x₀ ⊆ Metric.cthickening (ℓ₀ * dist p p₀) (F p₀ x₀)) :
    ∃ ℓ₁ > 0, ∃ δ₁ > 0, ∀ p ∈ Metric.closedBall p₀ δ₁,
      (sviSol (fun _ ↦ C) F p ∩ Metric.closedBall x₀ (ℓ₁ * dist p p₀)).Nonempty := by
  obtain ⟨α, hα₁, hα₂⟩ := exists_real_rate_between_one_and hα_gt
  have hκ_pos : 0 < α - 1 := sub_pos.mpr hα₁
  let ℓ₁ : ℝ := ℓ₀ / (α - 1)
  have hℓ₁_pos : 0 < ℓ₁ := div_pos hℓ₀ hκ_pos
  refine ⟨ℓ₁, hℓ₁_pos, δ₀, hδ₀, fun p hp ↦ ?_⟩
  obtain ⟨x_p, hx_sol, hx_edist⟩ :=
    exists_mem_sviSol_and_edist_le (fun _ ↦ hC) hfin hlsc hα₁ hα₂ x₀ p
  have hex_le : Metric.hausdorffESemidist (F p x₀) C ≤ ENNReal.ofReal (ℓ₀ * dist p p₀) :=
    (Metric.hausdorffESemidist_mono_left (husc_lip p hp)).trans
      ((Metric.hausdorffESemidist_mono_left (Metric.cthickening_subset_of_subset _ hx₀)).trans
        (hausdorffESemidist_cthickening_self_le _ C))
  have hed_le : edist x_p x₀ ≤ ENNReal.ofReal (ℓ₁ * dist p p₀) := by
    calc
      edist x_p x₀ ≤ ENNReal.ofReal (ℓ₀ * dist p p₀) / ENNReal.ofReal (α - 1) :=
        hx_edist.trans (ENNReal.div_le_div_right hex_le _)
      _ = ENNReal.ofReal (ℓ₁ * dist p p₀) := by
        rw [← ENNReal.ofReal_div_of_pos hκ_pos]; dsimp [ℓ₁]; ring_nf
  rw [edist_dist] at hed_le
  exact ⟨x_p, hx_sol, Metric.mem_closedBall.mpr
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hℓ₁_pos.le dist_nonneg)).mp hed_le)⟩

end GlobalSolvability

/-! ### 3. Compactly Generated Continuous-Linear and Matrix Fans -/

section CompactFans

section ModuleFans

variable {X Y : Type*} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
  [TopologicalSpace Y] [AddCommMonoid Y] [Module ℝ Y]

/-- The *fan* `\mathcal{H}_L(x) = \{\Lambda x : \Lambda \in L\}` generated by a subset
`L : Set (X →L[ℝ] Y)` of continuous linear operators. -/
def compactFan (L : Set (X →L[ℝ] Y)) (x : X) : Set Y :=
  (fun Λ : X →L[ℝ] Y ↦ Λ x) '' L

/-- Definitional equation for `compactFan`. -/
theorem compactFan_def (L : Set (X →L[ℝ] Y)) (x : X) :
    compactFan L x = (fun Λ : X →L[ℝ] Y ↦ Λ x) '' L :=
  rfl

/-- Membership characterization for `compactFan`. -/
@[simp, grind =]
theorem mem_compactFan_iff {L : Set (X →L[ℝ] Y)} {x : X} {y : Y} :
    y ∈ compactFan L x ↔ ∃ Λ ∈ L, Λ x = y :=
  Iff.rfl

/-- If `L` is nonempty, `compactFan L x` is nonempty for every `x : X`. -/
theorem nonempty_compactFan {L : Set (X →L[ℝ] Y)} (hL : L.Nonempty) (x : X) :
    (compactFan L x).Nonempty :=
  hL.image _

/-- If `L` is convex, `compactFan L x` is convex for every `x : X`. -/
theorem convex_compactFan [ContinuousAdd Y] [ContinuousSMul ℝ Y]
    {L : Set (X →L[ℝ] Y)} (hL : Convex ℝ L) (x : X) :
    Convex ℝ (compactFan L x) :=
  hL.linear_image { toFun := fun Λ ↦ Λ x, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Real scalar homogeneity `compactFan L (t • x) = t • compactFan L x` (in particular positive
homogeneity for `0 < t`). -/
theorem compactFan_smul (L : Set (X →L[ℝ] Y)) (x : X) (t : ℝ) :
    compactFan L (t • x) = t • compactFan L x := by
  ext y; constructor
  · rintro ⟨Λ, hΛ, rfl⟩; exact ⟨Λ x, ⟨Λ, hΛ, rfl⟩, (Λ.map_smul t x).symm⟩
  · rintro ⟨_, ⟨Λ, hΛ, rfl⟩, rfl⟩; exact ⟨Λ, hΛ, Λ.map_smul t x⟩

/-- Sublinear convex-combination inclusion
`compactFan L (t • x₁ + (1 - t) • x₂) ⊆ t • compactFan L x₁ + (1 - t) • compactFan L x₂`. -/
theorem compactFan_convex_comb_subset (L : Set (X →L[ℝ] Y)) (x₁ x₂ : X) (t : ℝ) :
    compactFan L (t • x₁ + (1 - t) • x₂) ⊆ t • compactFan L x₁ + (1 - t) • compactFan L x₂ := by
  rintro _ ⟨Λ, hΛ, rfl⟩; dsimp only; rw [map_add, map_smul, map_smul]
  exact ⟨t • Λ x₁, ⟨Λ x₁, ⟨Λ, hΛ, rfl⟩, rfl⟩, (1 - t) • Λ x₂, ⟨Λ x₂, ⟨Λ, hΛ, rfl⟩, rfl⟩, rfl⟩

/-- Every fan `compactFan L` is `C`-concave on `X` for any subset `C ⊆ Y` containing `0`. -/
theorem isConeConcave_compactFan (L : Set (X →L[ℝ] Y)) {C : Set Y} (h0 : (0 : Y) ∈ C) :
    IsConeConcave C (compactFan L) :=
  fun x₁ x₂ t _ _ y hy ↦ ⟨y, compactFan_convex_comb_subset L x₁ x₂ t hy, 0, h0, add_zero y⟩

end ModuleFans

section NormedFans

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- On normed spaces, if `L : Set (X →L[ℝ] Y)` is compact, then `compactFan L x` is compact for
every `x : X`. -/
theorem isCompact_compactFan [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Set (X →L[ℝ] Y)} (hL : IsCompact L) (x : X) :
    IsCompact (compactFan L x) :=
  hL.image (ContinuousLinearMap.apply ℝ Y x).continuous

/-- If `L : Set (X →L[ℝ] Y)` is compact in a `T₂` target normed space, `compactFan L x` is closed
for every `x : X`. -/
theorem isClosed_compactFan [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Set (X →L[ℝ] Y)} (hL : IsCompact L) (x : X) :
    IsClosed (compactFan L x) :=
  (isCompact_compactFan hL x).isClosed

/-- Operator-norm supremum `\ell_{\mathcal{H}_L} = \sup_{\Lambda \in L} \|\Lambda\|` of a generator
set `L : Set (X →L[ℝ] Y)`. -/
noncomputable def fanLipConst [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Set (X →L[ℝ] Y)) : ℝ :=
  sSup ((fun Λ : X →L[ℝ] Y ↦ ‖Λ‖) '' L)

/-- Definitional equation for `fanLipConst`. -/
theorem fanLipConst_def [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Set (X →L[ℝ] Y)) :
    fanLipConst L = sSup ((fun Λ : X →L[ℝ] Y ↦ ‖Λ‖) '' L) := rfl

/-- When `L` is nonempty and compact, `fanLipConst L` is attained by some `Λ ∈ L` and bounds every
`‖Λ'‖` for `Λ' ∈ L`. -/
theorem exists_norm_eq_fanLipConst [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Set (X →L[ℝ] Y)} (hL_ne : L.Nonempty) (hL_comp : IsCompact L) :
    (∃ Λ ∈ L, ‖Λ‖ = fanLipConst L) ∧ (∀ Λ ∈ L, ‖Λ‖ ≤ fanLipConst L) ∧ 0 ≤ fanLipConst L := by
  have himg_comp : IsCompact ((fun Λ : X →L[ℝ] Y ↦ ‖Λ‖) '' L) := hL_comp.image continuous_norm
  obtain ⟨Λ₀, hΛ₀, hnorm₀⟩ := himg_comp.sSup_mem (hL_ne.image _)
  refine ⟨⟨Λ₀, hΛ₀, hnorm₀⟩, fun Λ hΛ ↦ le_csSup himg_comp.bddAbove ⟨Λ, hΛ, rfl⟩, ?_⟩
  rw [fanLipConst_def, ← hnorm₀]; exact norm_nonneg Λ₀

/-- If `L : Set (X →L[ℝ] Y)` is nonempty and bounded, `compactFan L` is Hausdorff Lipschitz on `X`
with constant `fanLipConst L`. -/
theorem isSetLipschitzWith_compactFan_of_isBounded [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Set (X →L[ℝ] Y)} (hL_ne : L.Nonempty) (hL_bdd : IsBounded L) :
    IsSetLipschitzWith (fanLipConst L) (compactFan L) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hL_bdd
  have hbdd_sup : BddAbove ((fun Λ : X →L[ℝ] Y ↦ ‖Λ‖) '' L) :=
    ⟨M, by rintro _ ⟨Λ, hΛ, rfl⟩; exact hM Λ hΛ⟩
  have hle_sup : ∀ Λ ∈ L, ‖Λ‖ ≤ fanLipConst L := fun Λ hΛ ↦ le_csSup hbdd_sup ⟨Λ, hΛ, rfl⟩
  obtain ⟨Λ₀, hΛ₀⟩ := hL_ne
  refine ⟨(norm_nonneg Λ₀).trans (hle_sup Λ₀ hΛ₀), fun x₁ x₂ ↦ ?_⟩
  have hone_side : ∀ a b : X, Metric.hausdorffESemidist (compactFan L a) (compactFan L b) ≤
      ENNReal.ofReal (fanLipConst L * dist a b) := fun a b ↦ by
    rw [Metric.hausdorffESemidist_le_iff]
    rintro _ ⟨Λ, hΛ, rfl⟩
    calc
      Metric.infEDist (Λ a) (compactFan L b)
        ≤ edist (Λ a) (Λ b) := Metric.infEDist_le_edist_of_mem ⟨Λ, hΛ, rfl⟩
      _ = ENNReal.ofReal ‖Λ (a - b)‖ := by rw [edist_dist, dist_eq_norm, map_sub]
      _ ≤ ENNReal.ofReal (fanLipConst L * dist a b) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [dist_eq_norm]
        exact (Λ.le_opNorm (a - b)).trans
          (mul_le_mul_of_nonneg_right (hle_sup Λ hΛ) (norm_nonneg _))
  rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist]
  exact max_le (hone_side x₁ x₂) (dist_comm x₁ x₂ ▸ hone_side x₂ x₁)

/-- Specialization of `isSetLipschitzWith_compactFan_of_isBounded` to nonempty compact `L`. -/
theorem isSetLipschitzWith_compactFan [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {L : Set (X →L[ℝ] Y)} (hL_ne : L.Nonempty) (hL_comp : IsCompact L) :
    IsSetLipschitzWith (fanLipConst L) (compactFan L) :=
  isSetLipschitzWith_compactFan_of_isBounded hL_ne hL_comp.isBounded

end NormedFans

/-- The *matrix fan* `\mathcal{H}_L(x) = \{M x : M \in L\}` on Euclidean spaces generated by a set
`L : Set (Matrix (Fin m) (Fin n) ℝ)` of real `m × n` matrices. -/
noncomputable def matrixFan {m n : ℕ} (L : Set (Matrix (Fin m) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  (fun M : Matrix (Fin m) (Fin n) ℝ ↦ matrixToEuclideanCLM M x) '' L

/-- Definitional equation for `matrixFan`. -/
theorem matrixFan_def {m n : ℕ} (L : Set (Matrix (Fin m) (Fin n) ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    matrixFan L x = (fun M : Matrix (Fin m) (Fin n) ℝ ↦ matrixToEuclideanCLM M x) '' L :=
  rfl

/-- Membership characterization for `matrixFan`. -/
@[simp, grind =]
theorem mem_matrixFan_iff {m n : ℕ} {L : Set (Matrix (Fin m) (Fin n) ℝ)}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ matrixFan L x ↔ ∃ M ∈ L, matrixToEuclideanCLM M x = y :=
  Iff.rfl

/-- `matrixFan L` coincides with `compactFan (matrixToEuclideanCLM '' L)`. -/
theorem matrixFan_eq_compactFan_image {m n : ℕ} (L : Set (Matrix (Fin m) (Fin n) ℝ)) :
    matrixFan L = compactFan (matrixToEuclideanCLM '' L) := by
  ext x y; simp [matrixFan_def, compactFan_def]

/-- Continuous linear map `M ↦ matrixToEuclideanCLM M` from `Matrix (Fin m) (Fin n) ℝ` to
`EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)`. -/
noncomputable def matrixToEuclideanCLMLinear (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixToEuclideanCLM
      map_add' := fun _ _ ↦ by ext x i; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun _ _ ↦ by ext x i; simp [Finset.mul_sum, mul_assoc] }

/-- Evaluation of `matrixToEuclideanCLMLinear` agrees with `matrixToEuclideanCLM`. -/
@[simp]
theorem matrixToEuclideanCLMLinear_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixToEuclideanCLMLinear m n M = matrixToEuclideanCLM M :=
  rfl

/-- Continuity of `matrixToEuclideanCLM` on `Matrix (Fin m) (Fin n) ℝ`. -/
theorem continuous_matrixToEuclideanCLM (m n : ℕ) :
    Continuous (matrixToEuclideanCLM :
      Matrix (Fin m) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
  (matrixToEuclideanCLMLinear m n).continuous

/-- If `L : Set (Matrix (Fin m) (Fin n) ℝ)` is nonempty, convex, and compact, `matrixFan L` takes
nonempty, compact, and convex values. -/
theorem properties_matrixFan {m n : ℕ} {L : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hL_ne : L.Nonempty) (hL_conv : Convex ℝ L) (hL_comp : IsCompact L)
    (x : EuclideanSpace ℝ (Fin n)) :
    (matrixFan L x).Nonempty ∧ IsCompact (matrixFan L x) ∧ Convex ℝ (matrixFan L x) := by
  rw [matrixFan_eq_compactFan_image]
  exact ⟨nonempty_compactFan (hL_ne.image _) x,
    isCompact_compactFan (hL_comp.image (continuous_matrixToEuclideanCLM m n)) x,
    convex_compactFan (hL_conv.linear_image (matrixToEuclideanCLMLinear m n).toLinearMap) x⟩

/-- `matrixFan L` is `C`-concave for every subset `C` containing `0`. -/
theorem isConeConcave_matrixFan {m n : ℕ} (L : Set (Matrix (Fin m) (Fin n) ℝ))
    {C : Set (EuclideanSpace ℝ (Fin m))} (h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ C) :
    IsConeConcave C (matrixFan L) := by
  rw [matrixFan_eq_compactFan_image]; exact isConeConcave_compactFan _ h0

/-- When `L : Set (Matrix (Fin m) (Fin n) ℝ)` is nonempty and compact, `matrixFan L` is Hausdorff
Lipschitz on `EuclideanSpace ℝ (Fin n)` with constant `fanLipConst (matrixToEuclideanCLM '' L)`. -/
theorem isSetLipschitzWith_matrixFan {m n : ℕ} {L : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hL_ne : L.Nonempty) (hL_comp : IsCompact L) :
    IsSetLipschitzWith (fanLipConst (matrixToEuclideanCLM '' L)) (matrixFan L) := by
  rw [matrixFan_eq_compactFan_image]
  exact isSetLipschitzWith_compactFan (hL_ne.image _)
    (hL_comp.image (continuous_matrixToEuclideanCLM m n))

end CompactFans

/-! ### 4. Closedness and Convexity of Unconstrained Solution Sets -/

section SolutionSetProperties

/-- If `C p₀` is closed and `F p₀` is lower hemicontinuous on `X`, then `sviSol C F p₀` is closed
in `X`. -/
theorem isClosed_sviSol {P X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {C : P → Set Y} {F : P → X → Set Y} {p₀ : P}
    (hC : IsClosed (C p₀)) (hlsc : LowerHemicontinuous (F p₀)) :
    IsClosed (sviSol C F p₀) := by
  rw [sviSol_eq_nonpos_sublevel hC]
  exact (LowerHemicontinuous.lowerSemicontinuous_hausdorffESemidist hlsc (C p₀)).isClosed_preimage 0

/-- If `C p₀` is a proper nontrivial closed convex cone and `F p₀` is `C p₀`-concave on `X`, then
`sviSol C F p₀` is convex in `X`. -/
theorem convex_sviSol {P X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {p₀ : P}
    (hC : IsProperNontrivialCone (C p₀)) (hconc : IsConeConcave (C p₀) (F p₀)) :
    Convex ℝ (sviSol C F p₀) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  have ha_le : a ≤ 1 := by linarith
  rw [hb_eq]
  intro y hy
  obtain ⟨u, hu, c, hc, rfl⟩ := hconc x₁ x₂ a ha ha_le hy
  obtain ⟨_, ⟨z₁, hz₁, rfl⟩, _, ⟨z₂, hz₂, rfl⟩, rfl⟩ := hu
  have hc₁ : a • z₁ ∈ C p₀ := hC.smul_mem (hx₁ hz₁) ha
  have hc₂ : (1 - a) • z₂ ∈ C p₀ := hC.smul_mem (hx₂ hz₂) (by linarith)
  exact hC.add_mem (hC.add_mem hc₁ hc₂) hc

end SolutionSetProperties

/-! ### 5. Global Implicit Function Theorem and Non-`R₁` Paracompact Counterexample -/

section GlobalImplicitFunction

/-- Global lower hemicontinuity of the unconstrained solution mapping `sviSol (fun _ ↦ C) F` on
any topological space `P` (requiring neither paracompactness nor separation on `P`). -/
theorem lowerHemicontinuous_sviSol {P X Y : Type*} [TopologicalSpace P]
    [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC : IsProperNontrivialCone C) {F : P → X → Set Y}
    (hfin : ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) C < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (husc : ∀ x : X, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x))
    (hα_gt : 1 < globalIncreaseConst (fun _ ↦ C) F) :
    LowerHemicontinuous (sviSol (fun _ ↦ C) F) := by
  obtain ⟨α, hα₁, hα₂⟩ := exists_real_rate_between_one_and hα_gt
  have hκ_pos : 0 < α - 1 := sub_pos.mpr hα₁
  intro p₀; change LowerHemicontinuousAt (sviSol (fun _ ↦ C) F) p₀; rw [lowerHemicontinuousAt_iff]
  intro A hA ⟨x₀, hx₀_sol, hx₀_A⟩
  obtain ⟨r₀, hr₀_pos, hball_sub⟩ := Metric.isOpen_iff.mp hA x₀ hx₀_A
  have hex0 : Metric.hausdorffESemidist (F p₀ x₀) C = 0 :=
    hC.isClosed.hausdorffESemidist_eq_zero_iff.mpr hx₀_sol
  have husc_x₀ := upperSemicontinuousAt_hausdorffESemidist hC (husc x₀ p₀)
  set bound : ℝ≥0∞ := ENNReal.ofReal ((α - 1) * (r₀ / 2))
  have hbound_pos : 0 < bound := ENNReal.ofReal_pos.mpr (mul_pos hκ_pos (half_pos hr₀_pos))
  filter_upwards [upperSemicontinuousAt_iff.mp husc_x₀ bound (hex0 ▸ hbound_pos)] with p hp_lt
  obtain ⟨x_p, hx_p_sol, hx_p_edist⟩ :=
    exists_mem_sviSol_and_edist_le (fun _ ↦ hC) hfin hlsc hα₁ hα₂ x₀ p
  have hed_lt : edist x_p x₀ < ENNReal.ofReal r₀ := by
    calc
      edist x_p x₀ ≤ bound / ENNReal.ofReal (α - 1) :=
        hx_p_edist.trans (ENNReal.div_le_div_right hp_lt.le _)
      _ = ENNReal.ofReal (r₀ / 2) := by
        rw [← ENNReal.ofReal_div_of_pos hκ_pos, mul_div_cancel_left₀ (r₀ / 2) hκ_pos.ne']
      _ < ENNReal.ofReal r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (half_lt_self hr₀_pos)
  rw [edist_dist] at hed_lt
  exact ⟨x_p, hx_p_sol, hball_sub (Metric.mem_ball.mpr
    ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mp hed_lt))⟩

/-- **Global implicit function theorem for unconstrained set-valued inclusions `(SVI_p)`**: on a
paracompact `R₁` space `P` and real Banach space `X`, under proper nontrivial cone `C`, finite
excess at one point per parameter, lower hemicontinuous `C`-concave `F p`, Hausdorff `C`-upper
semicontinuous `p ↦ F p x`, and `1 < globalIncreaseConst (fun _ ↦ C) F`, `sviSol (fun _ ↦ C) F` is
globally nonempty and admits a continuous selection `s : P → X`. -/
theorem exists_continuous_selection_svi {P X Y : Type*}
    [TopologicalSpace P] [ParacompactSpace P] [R1Space P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} (hC : IsProperNontrivialCone C) {F : P → X → Set Y}
    (hfin : ∀ p : P, ∃ xhat : X, Metric.hausdorffESemidist (F p xhat) C < ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p)) (hconc : ∀ p : P, IsConeConcave C (F p))
    (husc : ∀ x : X, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x))
    (hα_gt : 1 < globalIncreaseConst (fun _ ↦ C) F) :
    (∀ p : P, (sviSol (fun _ ↦ C) F p).Nonempty) ∧
      ∃ s : P → X, Continuous s ∧ ∀ p : P, s p ∈ sviSol (fun _ ↦ C) F p := by
  have hne := (global_solvability_svi (fun _ ↦ hC) hfin hlsc hα_gt).1
  exact ⟨hne, (lowerHemicontinuous_sviSol hC hfin hlsc husc hα_gt).exists_continuous_selection hne
    (fun p ↦ convex_sviSol hC (hconc p)) (fun p ↦ isClosed_sviSol hC.isClosed (hlsc p))⟩

/-- Three-point compact paracompact non-`R₁` space `{left, right, apex}` with open sets
`∅, {apex}, {left, apex}, {right, apex}, univ`. -/
inductive UnconstrainedForkP
  /-- Left branch point with solution set `[1, ∞)`. -/
  | left
  /-- Right branch point with solution set `(-∞, -1]`. -/
  | right
  /-- Open focal point `.apex` contained in every nonempty open set. -/
  | apex
  deriving DecidableEq

/-- Explicit `Fintype` instance on `UnconstrainedForkP`. -/
instance instFintypeUnconstrainedForkP : Fintype UnconstrainedForkP where
  elems := {.left, .right, .apex}
  complete x := by cases x <;> simp

/-- Topology on `UnconstrainedForkP` whose nonempty open sets are precisely those containing
`.apex`. -/
instance instTopologicalSpaceUnconstrainedForkP : TopologicalSpace UnconstrainedForkP where
  IsOpen U := ∀ p ∈ U, UnconstrainedForkP.apex ∈ U
  isOpen_univ _ _ := mem_univ _
  isOpen_inter _ _ hs ht p hp := ⟨hs p hp.1, ht p hp.2⟩
  isOpen_sUnion _ hS p := fun ⟨t, htS, hpt⟩ ↦ mem_sUnion_of_mem (hS t htS p hpt) htS

/-- Explicit enumeration of the five open sets of `UnconstrainedForkP`. -/
theorem isOpen_unconstrainedForkP_iff (U : Set UnconstrainedForkP) :
    IsOpen U ↔ U = ∅ ∨ U = {.apex} ∨ U = {.left, .apex} ∨ U = {.right, .apex} ∨ U = univ := by
  change (∀ p ∈ U, UnconstrainedForkP.apex ∈ U) ↔ _; constructor
  · intro hU
    by_cases ha : UnconstrainedForkP.apex ∈ U
    · by_cases hl : UnconstrainedForkP.left ∈ U <;> by_cases hr : UnconstrainedForkP.right ∈ U
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by ext x; cases x <;> simp [ha, hl, hr]))))
      · exact Or.inr (Or.inr (Or.inl (by ext x; cases x <;> simp [ha, hl, hr])))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; cases x <;> simp [ha, hl, hr]))))
      · exact Or.inr (Or.inl (by ext x; cases x <;> simp [ha, hl, hr]))
    · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun x hx ↦ ha (hU x hx))
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> intro p hp <;> simp_all

/-- `UnconstrainedForkP` is paracompact and fails `R1Space`. -/
theorem paracompact_and_not_r1Space_unconstrainedForkP :
    ParacompactSpace UnconstrainedForkP ∧ ¬ R1Space UnconstrainedForkP := by
  refine ⟨inferInstance, fun hR1 ↦ ?_⟩
  have hnot_insep : ¬ Inseparable UnconstrainedForkP.left UnconstrainedForkP.apex := fun hinsep ↦ by
    have hl : UnconstrainedForkP.left ∈ ({UnconstrainedForkP.apex} : Set UnconstrainedForkP) :=
      (inseparable_iff_forall_isOpen.mp hinsep _ (fun _ _ ↦ rfl)).mpr rfl
    simp at hl
  obtain ⟨U, V, hU, _, hlU, haV, hdisj⟩ := @r1_separation _ _ hR1 _ _ hnot_insep
  exact Set.disjoint_left.mp hdisj (hU _ hlU) haV

/-- Scalar function underlying the `UnconstrainedForkP` counterexample multifunction. -/
def unconstrainedForkScalar : UnconstrainedForkP → ℝ → ℝ
  | .left, x => min (2 * (x - 1)) 0
  | .right, x => min (2 * (-x - 1)) 0
  | .apex, _ => 0

/-- Multifunction `F : UnconstrainedForkP → ℝ → Set ℝ` for the non-`R₁` counterexample. -/
def unconstrainedForkF (p : UnconstrainedForkP) (x : ℝ) : Set ℝ := {unconstrainedForkScalar p x}

/-- Definitional equation for `unconstrainedForkF`. -/
theorem unconstrainedForkF_def (p : UnconstrainedForkP) (x : ℝ) :
    unconstrainedForkF p x = {unconstrainedForkScalar p x} := rfl

/-- The closed ray `Set.Ici (0 : ℝ)` is a proper nontrivial closed convex cone in `ℝ`. -/
theorem isProperNontrivialCone_Ici_zero : IsProperNontrivialCone (Set.Ici (0 : ℝ)) :=
  ⟨isClosed_Ici, convex_Ici 0, le_rfl, fun _ hc _ ht ↦ mul_nonneg ht hc,
    ⟨1, zero_le_one, one_ne_zero⟩, ⟨-1, by norm_num⟩⟩

private theorem forkBranch_exactConeIncreaseBound {σ x : ℝ} (hσ : σ ^ 2 = 1)
    (hnot : ¬ ({min (2 * (σ * x - 1)) 0} : Set ℝ) ⊆ Set.Ici 0) :
    (2 : ℝ≥0∞) ≤ exactConeIncreaseBound (Set.Ici 0) (fun z ↦ {min (2 * (σ * z - 1)) 0}) x := by
  have hx_lt : σ * x < 1 := by
    by_contra! hge; apply hnot; intro y hy; rw [mem_singleton_iff.mp hy, min_eq_right (by linarith)]
    exact le_rfl
  have hw : IsConeIncreasingWithAt (Set.Ici 0) (fun z ↦ {min (2 * (σ * z - 1)) 0}) x 2
      (1 - σ * x) := by
    refine ⟨by norm_num, sub_pos.mpr hx_lt, fun r hr0 hrδ ↦ ⟨x + σ * r, ?_, ?_⟩⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_mul]
      have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
      rw [hσ_abs, one_mul, abs_of_pos hr0]
    · intro y hy; dsimp only at hy ⊢
      have hu_val : min (2 * (σ * (x + σ * r) - 1)) 0 = 2 * (σ * x - 1) + 2 * r := by
        have hlin : σ * (x + σ * r) = σ * x + r := by linear_combination r * hσ
        rw [hlin, min_eq_left (by linarith)]; ring
      have hx_val : min (2 * (σ * x - 1)) 0 = 2 * (σ * x - 1) := min_eq_left (by linarith)
      rw [hu_val, Metric.cthickening_singleton _ (by positivity),
        Metric.mem_closedBall, Real.dist_eq] at hy
      have hy_ge : 2 * (σ * x - 1) ≤ y := by linarith [neg_le_of_abs_le hy]
      exact Metric.self_subset_cthickening _ ⟨2 * (σ * x - 1), hx_val.symm,
        y - 2 * (σ * x - 1), sub_nonneg.mpr hy_ge, add_sub_cancel _ _⟩
  simpa using le_exactConeIncreaseBound_of_isConeIncreasingWithAt hw

/-- **Counterexample to unseparated paracompactness in `exists_continuous_selection_svi`**:
`UnconstrainedForkP` is paracompact with `¬ R1Space UnconstrainedForkP`, `ℝ` is a Banach space,
`Set.Ici (0 : ℝ)` is a proper nontrivial closed convex cone, and `unconstrainedForkF` satisfies
nonempty closed values and all qualitative/quantitative hypotheses `(ii)`–`(vi)` of the global
implicit function theorem, yet admits no continuous global selection. -/
theorem exists_nonR1_paracompact_counterexample_svi :
    let C : Set ℝ := Set.Ici 0
    let F := unconstrainedForkF
    ParacompactSpace UnconstrainedForkP ∧ ¬ R1Space UnconstrainedForkP ∧
      IsProperNontrivialCone C ∧
      (∀ (p : UnconstrainedForkP) (x : ℝ), (F p x).Nonempty ∧ IsClosed (F p x)) ∧
      (∀ p : UnconstrainedForkP, ∃ xhat : ℝ, Metric.hausdorffESemidist (F p xhat) C < ⊤) ∧
      (∀ p : UnconstrainedForkP, LowerHemicontinuous (F p)) ∧
      (∀ p : UnconstrainedForkP, IsConeConcave C (F p)) ∧
      (∀ x : ℝ, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x)) ∧
      1 < globalIncreaseConst (fun _ : UnconstrainedForkP ↦ C) F ∧
      (∀ p : UnconstrainedForkP, (sviSol (fun _ ↦ C) F p).Nonempty) ∧
      ¬ ∃ s : UnconstrainedForkP → ℝ,
          Continuous s ∧ ∀ p : UnconstrainedForkP, s p ∈ sviSol (fun _ ↦ C) F p := by
  dsimp only
  let C : Set ℝ := Set.Ici 0
  let F := unconstrainedForkF
  have hpara_notR1 := paracompact_and_not_r1Space_unconstrainedForkP
  have hC : IsProperNontrivialCone C := isProperNontrivialCone_Ici_zero
  have hF_closed : ∀ (p : UnconstrainedForkP) (x : ℝ), (F p x).Nonempty ∧ IsClosed (F p x) :=
    fun p x ↦ ⟨⟨unconstrainedForkScalar p x, rfl⟩, isClosed_singleton⟩
  have hfin : ∀ p : UnconstrainedForkP, ∃ xhat : ℝ,
      Metric.hausdorffESemidist (F p xhat) C < ⊤ := fun p ↦ by
    refine ⟨0, ?_⟩; change Metric.hausdorffESemidist {unconstrainedForkScalar p 0} C < ⊤
    rw [Metric.hausdorffESemidist_singleton_left]
    exact (Metric.infEDist_ne_top hC.nonempty).lt_top
  have hlsc : ∀ p : UnconstrainedForkP, LowerHemicontinuous (F p) := fun p ↦ by
    refine (IsSetLipschitzWith.lowerHemicontinuous (ℓ := 2) ⟨by norm_num, fun x₁ x₂ ↦ ?_⟩)
    change Metric.hausdorffEDist {unconstrainedForkScalar p x₁} {unconstrainedForkScalar p x₂} ≤
      ENNReal.ofReal (2 * dist x₁ x₂)
    rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist,
      Metric.hausdorffESemidist_singleton_left, Metric.hausdorffESemidist_singleton_left,
      Metric.infEDist_singleton, Metric.infEDist_singleton,
      edist_comm (unconstrainedForkScalar p x₂), max_self, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    cases p with
    | left =>
      dsimp [unconstrainedForkScalar]
      rcases le_total (2 * (x₁ - 1)) 0 with h1 | h1 <;>
        rcases le_total (2 * (x₂ - 1)) 0 with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2] <;>
        cases abs_cases (x₁ - x₂) <;> constructor <;> linarith
    | right =>
      dsimp [unconstrainedForkScalar]
      rcases le_total (2 * (-x₁ - 1)) 0 with h1 | h1 <;>
        rcases le_total (2 * (-x₂ - 1)) 0 with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, h1, h2] <;>
        cases abs_cases (x₁ - x₂) <;> constructor <;> linarith
    | apex =>
      simp only [unconstrainedForkScalar, sub_self]
      exact ⟨neg_nonpos.mpr (mul_nonneg (by norm_num) (abs_nonneg _)),
        mul_nonneg (by norm_num) (abs_nonneg _)⟩
  have hconc : ∀ p : UnconstrainedForkP, IsConeConcave C (F p) := by
    intro p x₁ x₂ t ht0 ht1 y hy
    change y = unconstrainedForkScalar p (t * x₁ + (1 - t) * x₂) at hy; subst hy
    have h_ineq : t * unconstrainedForkScalar p x₁ + (1 - t) * unconstrainedForkScalar p x₂ ≤
        unconstrainedForkScalar p (t * x₁ + (1 - t) * x₂) := by
      cases p with
      | left =>
        dsimp [unconstrainedForkScalar]
        exact le_min (by nlinarith [min_le_left (2 * (x₁ - 1)) 0, min_le_left (2 * (x₂ - 1)) 0])
          (by nlinarith [min_le_right (2 * (x₁ - 1)) 0, min_le_right (2 * (x₂ - 1)) 0])
      | right =>
        dsimp [unconstrainedForkScalar]
        exact le_min (by nlinarith [min_le_left (2 * (-x₁ - 1)) 0, min_le_left (2 * (-x₂ - 1)) 0])
          (by nlinarith [min_le_right (2 * (-x₁ - 1)) 0, min_le_right (2 * (-x₂ - 1)) 0])
      | apex => dsimp [unconstrainedForkScalar]; linarith
    exact ⟨t * unconstrainedForkScalar p x₁ + (1 - t) * unconstrainedForkScalar p x₂,
      ⟨t * unconstrainedForkScalar p x₁, ⟨unconstrainedForkScalar p x₁, rfl, rfl⟩,
        (1 - t) * unconstrainedForkScalar p x₂, ⟨unconstrainedForkScalar p x₂, rfl, rfl⟩, rfl⟩,
      _, sub_nonneg.mpr h_ineq, add_sub_cancel _ _⟩
  have husc : ∀ x : ℝ, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x) := fun x p₀ ε _ ↦ by
    have hnonpos : ∀ p : UnconstrainedForkP, unconstrainedForkScalar p x ≤ 0 := by
      intro p; cases p <;> simp [unconstrainedForkScalar]
    have ho : IsOpen ({p₀, UnconstrainedForkP.apex} : Set UnconstrainedForkP) :=
      fun _ _ ↦ Or.inr rfl
    filter_upwards [ho.mem_nhds (Or.inl rfl)] with p hp y hy
    apply Metric.self_subset_cthickening
    rcases hp with rfl | rfl
    · exact ⟨y, hy, 0, le_rfl, add_zero y⟩
    · change y = unconstrainedForkScalar .apex x at hy
      rw [show unconstrainedForkScalar .apex x = 0 from rfl] at hy; subst hy
      exact ⟨unconstrainedForkScalar p₀ x, rfl, -unconstrainedForkScalar p₀ x,
        neg_nonneg.mpr (hnonpos p₀), add_neg_cancel _⟩
  have hα_gt : 1 < globalIncreaseConst (fun _ : UnconstrainedForkP ↦ C) F := by
    refine lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) (le_globalIncreaseConst_iff.mpr ?_)
    intro p x hnot
    cases p with
    | left =>
      have heq : F .left = fun z ↦ {min (2 * (1 * z - 1)) 0} := by
        ext z y; simp [F, unconstrainedForkF_def, unconstrainedForkScalar]
      rw [heq] at hnot ⊢; exact forkBranch_exactConeIncreaseBound (by norm_num) hnot
    | right =>
      have heq : F .right = fun z ↦ {min (2 * ((-1) * z - 1)) 0} := by
        ext z y; simp [F, unconstrainedForkF_def, unconstrainedForkScalar]
      rw [heq] at hnot ⊢; exact forkBranch_exactConeIncreaseBound (by norm_num) hnot
    | apex => exfalso; apply hnot; intro y hy; change y = 0 at hy; rw [hy]; exact le_rfl
  have hne := (global_solvability_svi (fun _ ↦ hC) hfin hlsc hα_gt).1
  refine ⟨hpara_notR1.1, hpara_notR1.2, hC, hF_closed, hfin, hlsc, hconc, husc, hα_gt, hne, ?_⟩
  rintro ⟨s, hs_cont, hs_sol⟩
  have hs_left : 1 ≤ s .left := by
    have hmem : 0 ≤ min (2 * (s .left - 1)) 0 := hs_sol .left rfl
    linarith [hmem.trans (min_le_left _ _)]
  have hs_right : s .right ≤ -1 := by
    have hmem : 0 ≤ min (2 * (-s .right - 1)) 0 := hs_sol .right rfl
    linarith [hmem.trans (min_le_left _ _)]
  have ha_pos : 0 < s .apex :=
    (isOpen_Ioi.preimage hs_cont) .left (show (0 : ℝ) < s .left by linarith)
  have ha_neg : s .apex < 0 :=
    (isOpen_Iio.preimage hs_cont) .right (show s .right < (0 : ℝ) by linarith)
  linarith

end GlobalImplicitFunction

/-! ### 6. Nonlinear + Fan + Matrix Family and Concrete Planar Rotation Example -/

section MatrixNonlinearFan

private theorem isSetLipschitzWith_add {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {ℓ₁ ℓ₂ : ℝ} {G₁ G₂ : X → Set Y}
    (h₁ : IsSetLipschitzWith ℓ₁ G₁) (h₂ : IsSetLipschitzWith ℓ₂ G₂) :
    IsSetLipschitzWith (ℓ₁ + ℓ₂) (fun x ↦ G₁ x + G₂ x) := by
  refine ⟨add_nonneg h₁.1 h₂.1, fun x₁ x₂ ↦ ?_⟩
  have hone : ∀ a b : X, Metric.hausdorffESemidist (G₁ a + G₂ a) (G₁ b + G₂ b) ≤
      ENNReal.ofReal ((ℓ₁ + ℓ₂) * dist a b) := fun a b ↦ by
    rw [Metric.hausdorffESemidist_le_iff]; rintro _ ⟨y₁, hy₁, y₂, hy₂, rfl⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set η : ℝ := (ε : ℝ) / 2
    have hη_pos : 0 < η := half_pos (NNReal.coe_pos.mpr hε)
    have hp₁ : 0 < ℓ₁ * dist a b + η :=
      add_pos_of_nonneg_of_pos (mul_nonneg h₁.1 dist_nonneg) hη_pos
    have hp₂ : 0 < ℓ₂ * dist a b + η :=
      add_pos_of_nonneg_of_pos (mul_nonneg h₂.1 dist_nonneg) hη_pos
    have hlt₁ : Metric.infEDist y₁ (G₁ b) < ENNReal.ofReal (ℓ₁ * dist a b + η) :=
      (Metric.infEDist_le_hausdorffEDist_of_mem hy₁).trans_lt ((h₁.2 a b).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hp₁).mpr (lt_add_of_pos_right _ hη_pos)))
    have hlt₂ : Metric.infEDist y₂ (G₂ b) < ENNReal.ofReal (ℓ₂ * dist a b + η) :=
      (Metric.infEDist_le_hausdorffEDist_of_mem hy₂).trans_lt ((h₂.2 a b).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hp₂).mpr (lt_add_of_pos_right _ hη_pos)))
    obtain ⟨z₁, hz₁, hyz₁⟩ := Metric.infEDist_lt_iff.mp hlt₁
    obtain ⟨z₂, hz₂, hyz₂⟩ := Metric.infEDist_lt_iff.mp hlt₂
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hp₁] at hyz₁
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hp₂] at hyz₂
    have hdist_sum : dist (y₁ + y₂) (z₁ + z₂) ≤ (ℓ₁ + ℓ₂) * dist a b + (ε : ℝ) := by
      have htri : dist (y₁ + y₂) (z₁ + z₂) ≤ dist y₁ z₁ + dist y₂ z₂ := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
        have heq : y₁ + y₂ - (z₁ + z₂) = (y₁ - z₁) + (y₂ - z₂) := by abel
        exact heq ▸ norm_add_le _ _
      dsimp [η] at hyz₁ hyz₂; linarith
    have hmem_sum : z₁ + z₂ ∈ G₁ b + G₂ b := ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    calc
      Metric.infEDist (y₁ + y₂) (G₁ b + G₂ b)
        ≤ ENNReal.ofReal (dist (y₁ + y₂) (z₁ + z₂)) :=
          (Metric.infEDist_le_edist_of_mem hmem_sum).trans_eq (edist_dist _ _)
      _ ≤ ENNReal.ofReal ((ℓ₁ + ℓ₂) * dist a b) + ε := by
        refine (ENNReal.ofReal_le_ofReal hdist_sum).trans_eq ?_
        rw [ENNReal.ofReal_add (mul_nonneg (add_nonneg h₁.1 h₂.1) dist_nonneg)
          (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
  rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist]
  exact max_le (hone x₁ x₂) (dist_comm x₁ x₂ ▸ hone x₂ x₁)

/-- Translation invariance of `exactConeIncreaseBound` for singleton-valued continuous linear maps
`x ↦ {Λ x}` between real normed spaces. -/
theorem exactConeIncreaseBound_linear_singleton_eq_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : Set Y) (Λ : X →L[ℝ] Y) (x₀ : X) :
    exactConeIncreaseBound C (fun x ↦ {Λ x}) x₀ =
      exactConeIncreaseBound C (fun x ↦ {Λ x}) 0 := by
  have hshift : ∀ (x₁ x₂ : X) (α δ : ℝ),
      IsConeIncreasingWithAt C (fun x ↦ {Λ x}) x₁ α δ →
        IsConeIncreasingWithAt C (fun x ↦ {Λ x}) x₂ α δ := by
    intro x₁ x₂ α δ ⟨hα, hδ, hstep⟩
    refine ⟨hα, hδ, fun r hr0 hrδ ↦ ?_⟩
    obtain ⟨u, hu_ball, hu_inc⟩ := hstep r hr0 hrδ
    let u' : X := u - x₁ + x₂
    have hu'_ball : u' ∈ Metric.closedBall x₂ r := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hu_ball ⊢
      have heq : u' - x₂ = u - x₁ := by dsimp [u']; abel
      rwa [heq]
    refine ⟨u', hu'_ball, fun z hz ↦ ?_⟩
    let z' : Y := z - Λ (x₂ - x₁)
    have hz'_mem : z' ∈ Metric.cthickening (α * r) {Λ u} := by
      rw [Metric.cthickening_singleton _ (mul_pos (zero_lt_one.trans hα) hr0).le,
        Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have heq : z' - Λ u = z - Λ u' := by dsimp [z', u']; rw [map_sub, map_add, map_sub]; abel
      rwa [heq]
    have hz'_rhs := hu_inc hz'_mem
    rw [Metric.mem_cthickening_iff] at hz'_rhs ⊢
    refine le_trans (Metric.le_infEDist.mpr ?_) hz'_rhs
    rintro _ ⟨_, rfl, c, hc, rfl⟩
    have hmem₂ : Λ x₂ + c ∈ ({Λ x₂} : Set Y) + C := ⟨Λ x₂, rfl, c, hc, rfl⟩
    refine (Metric.infEDist_le_edist_of_mem hmem₂).trans_eq ?_
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]; congr 2; dsimp [z']; rw [map_sub]; abel
  have hiff : ∀ α δ : ℝ, IsConeIncreasingWithAt C (fun x ↦ {Λ x}) x₀ α δ ↔
      IsConeIncreasingWithAt C (fun x ↦ {Λ x}) 0 α δ :=
    fun α δ ↦ ⟨hshift x₀ 0 α δ, hshift 0 x₀ α δ⟩
  simp_rw [exactConeIncreaseBound_def, hiff]

/-- Uniform linear cone-increase constant
`\sigma_M = \inf_{p \in P} \mathrm{inc}(M(p); \mathbb{R}^m_+; 0)` of a matrix family `M`. -/
noncomputable def matrixLinearMinIncrease {P : Type*} {m n : ℕ}
    (M : P → Matrix (Fin m) (Fin n) ℝ) : ℝ≥0∞ :=
  ⨅ p : P, exactConeIncreaseBound (nonnegOrthant m) (fun x ↦ {matrixToEuclideanCLM (M p) x}) 0

/-- Definitional equation for `matrixLinearMinIncrease`. -/
theorem matrixLinearMinIncrease_def {P : Type*} {m n : ℕ} (M : P → Matrix (Fin m) (Fin n) ℝ) :
    matrixLinearMinIncrease M =
      ⨅ p : P, exactConeIncreaseBound (nonnegOrthant m)
        (fun x ↦ {matrixToEuclideanCLM (M p) x}) 0 := rfl

/-- Parameterized multifunction `\mathcal{F}(p, x) = M(p)x + h(x) + \mathcal{H}_L(x)`. -/
noncomputable def matrixNonlinearFanF {P : Type*} {m n : ℕ}
    (M : P → Matrix (Fin m) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (L : Set (Matrix (Fin m) (Fin n) ℝ)) (p : P) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  ({matrixToEuclideanCLM (M p) x + h x} : Set (EuclideanSpace ℝ (Fin m))) + matrixFan L x

/-- Definitional equation for `matrixNonlinearFanF`. -/
theorem matrixNonlinearFanF_def {P : Type*} {m n : ℕ}
    (M : P → Matrix (Fin m) (Fin n) ℝ) (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (L : Set (Matrix (Fin m) (Fin n) ℝ)) (p : P) (x : EuclideanSpace ℝ (Fin n)) :
    matrixNonlinearFanF M h L p x =
      ({matrixToEuclideanCLM (M p) x + h x} : Set (EuclideanSpace ℝ (Fin m))) + matrixFan L x := rfl

/-- Global increase bound and continuous selection theorem for the class
`\mathcal{F}(p, x) = M(p)x + h(x) + \mathcal{H}_L(x) \subseteq \mathbb{R}^m_+`. -/
theorem exists_continuous_selection_matrixNonlinearFan {P : Type*}
    [TopologicalSpace P] [ParacompactSpace P] [R1Space P] {m n : ℕ} [NeZero m]
    {M : P → Matrix (Fin m) (Fin n) ℝ} (hM_cont : Continuous M)
    (hσ_gt : 1 < matrixLinearMinIncrease M)
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ℓ_h : ℝ}
    (hℓ_h : 0 ≤ ℓ_h) (hh_lip : ∀ x₁ x₂, dist (h x₁) (h x₂) ≤ ℓ_h * dist x₁ x₂)
    (hh_conc : ∀ i : Fin m, ConcaveOn ℝ univ (fun x ↦ h x i))
    {L : Set (Matrix (Fin m) (Fin n) ℝ)}
    (hL_ne : L.Nonempty) (hL_conv : Convex ℝ L) (hL_comp : IsCompact L)
    (hℓ_sum : ENNReal.ofReal (ℓ_h + fanLipConst (matrixToEuclideanCLM '' L)) <
      1 - 1 / matrixLinearMinIncrease M) :
    let C := nonnegOrthant m
    let F := matrixNonlinearFanF M h L
    let ℓ_tot := ℓ_h + fanLipConst (matrixToEuclideanCLM '' L)
    (∀ (p : P) (x : EuclideanSpace ℝ (Fin n)), (F p x).Nonempty ∧ IsClosed (F p x)) ∧
      (∀ p : P, ∃ xhat : EuclideanSpace ℝ (Fin n), Metric.hausdorffESemidist (F p xhat) C < ⊤) ∧
      (∀ p : P, LowerHemicontinuous (F p)) ∧
      (∀ p : P, IsConeConcave C (F p)) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x)) ∧
      ENNReal.ofReal (1 - ℓ_tot) * matrixLinearMinIncrease M ≤
        globalIncreaseConst (fun _ : P ↦ C) F ∧
      1 < globalIncreaseConst (fun _ : P ↦ C) F ∧
      (∀ p : P, (sviSol (fun _ ↦ C) F p).Nonempty) ∧
      ∃ s : P → EuclideanSpace ℝ (Fin n),
        Continuous s ∧ ∀ p : P, s p ∈ sviSol (fun _ ↦ C) F p := by
  dsimp only
  let C := nonnegOrthant m
  let F := matrixNonlinearFanF M h L
  let ℓ_L := fanLipConst (matrixToEuclideanCLM '' L)
  let ℓ_tot := ℓ_h + ℓ_L
  have hC : IsProperNontrivialCone C := isProperNontrivialCone_nonnegOrthant m
  have hF_comp : ∀ (p : P) (x : EuclideanSpace ℝ (Fin n)),
      (F p x).Nonempty ∧ IsCompact (F p x) := fun p x ↦ by
    obtain ⟨hne_L, hcomp_L, _⟩ := properties_matrixFan hL_ne hL_conv hL_comp x
    have heq : F p x = (fun y ↦ matrixToEuclideanCLM (M p) x + h x + y) '' matrixFan L x := by
      ext z; simp [F, matrixNonlinearFanF_def]
    rw [heq]; exact ⟨hne_L.image _, hcomp_L.image (continuous_const.add continuous_id)⟩
  have hF_closed : ∀ (p : P) (x : EuclideanSpace ℝ (Fin n)),
      (F p x).Nonempty ∧ IsClosed (F p x) :=
    fun p x ↦ ⟨(hF_comp p x).1, (hF_comp p x).2.isClosed⟩
  have hfin : ∀ p : P, ∃ xhat : EuclideanSpace ℝ (Fin n),
      Metric.hausdorffESemidist (F p xhat) C < ⊤ :=
    exists_excess_lt_top_of_isBounded_diff (fun _ ↦ hC.nonempty)
      (fun p ↦ ⟨0, (hF_comp p 0).2.isBounded.subset sdiff_subset⟩)
  have hh_set_lip : IsSetLipschitzWith ℓ_h (fun x ↦ ({h x} : Set (EuclideanSpace ℝ (Fin m)))) := by
    refine ⟨hℓ_h, fun x₁ x₂ ↦ ?_⟩
    rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist,
      Metric.hausdorffESemidist_singleton_left, Metric.hausdorffESemidist_singleton_left,
      Metric.infEDist_singleton, Metric.infEDist_singleton, edist_comm (h x₂), max_self, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hh_lip x₁ x₂)
  have hfan_lip : IsSetLipschitzWith ℓ_L (matrixFan L) :=
    isSetLipschitzWith_matrixFan hL_ne hL_comp
  have hH_lip : IsSetLipschitzWith ℓ_tot
      (fun x ↦ ({h x} : Set (EuclideanSpace ℝ (Fin m))) + matrixFan L x) :=
    isSetLipschitzWith_add hh_set_lip hfan_lip
  have hF_split : ∀ (p : P) (x : EuclideanSpace ℝ (Fin n)),
      F p x = ({matrixToEuclideanCLM (M p) x} : Set (EuclideanSpace ℝ (Fin m))) +
        (({h x} : Set (EuclideanSpace ℝ (Fin m))) + matrixFan L x) := by
    intro p x
    rw [show F p x = ({matrixToEuclideanCLM (M p) x + h x} : Set _) + matrixFan L x from rfl,
      ← Set.singleton_add_singleton, add_assoc]
  have hlsc : ∀ p : P, LowerHemicontinuous (F p) := fun p ↦ by
    let Λ := matrixToEuclideanCLM (M p)
    have hΛ_lip : IsSetLipschitzWith ‖Λ‖ (fun x ↦ ({Λ x} : Set (EuclideanSpace ℝ (Fin m)))) := by
      refine ⟨norm_nonneg Λ, fun x₁ x₂ ↦ ?_⟩
      rw [Metric.hausdorffEDist_eq_max_hausdorffESemidist,
        Metric.hausdorffESemidist_singleton_left, Metric.hausdorffESemidist_singleton_left,
        Metric.infEDist_singleton, Metric.infEDist_singleton, edist_comm (Λ x₂), max_self,
        edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ENNReal.ofReal_le_ofReal (Λ.le_opNorm (x₁ - x₂))
    have heq : F p = fun x ↦ ({Λ x} : Set _) + (({h x} : Set _) + matrixFan L x) :=
      funext (hF_split p)
    exact (heq ▸ isSetLipschitzWith_add hΛ_lip hH_lip).lowerHemicontinuous
  have hconc : ∀ p : P, IsConeConcave C (F p) := by
    intro p x₁ x₂ t ht0 ht1
    rintro _ ⟨_, rfl, w, hw, rfl⟩
    have hw_sub : w ∈ t • matrixFan L x₁ + (1 - t) • matrixFan L x₂ := by
      rw [matrixFan_eq_compactFan_image] at hw ⊢
      exact compactFan_convex_comb_subset _ x₁ x₂ t hw
    obtain ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩ := hw_sub
    let g := fun x ↦ matrixToEuclideanCLM (M p) x + h x
    let u₁ := g x₁ + w₁; let u₂ := g x₂ + w₂
    let c := h (t • x₁ + (1 - t) • x₂) - (t • h x₁ + (1 - t) • h x₂)
    have hc_mem : c ∈ C := fun i ↦ by
      have hi := (hh_conc i).2 (mem_univ x₁) (mem_univ x₂) ht0 (sub_nonneg.mpr ht1)
        (add_sub_cancel _ _)
      simp only [c, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    refine ⟨t • u₁ + (1 - t) • u₂, ⟨t • u₁, ⟨u₁, ⟨g x₁, rfl, w₁, hw₁, rfl⟩, rfl⟩,
      (1 - t) • u₂, ⟨u₂, ⟨g x₂, rfl, w₂, hw₂, rfl⟩, rfl⟩, rfl⟩, c, hc_mem, ?_⟩
    simp only [u₁, u₂, g, c, map_add, map_smul, smul_add]; abel
  have husc : ∀ x : EuclideanSpace ℝ (Fin n),
      IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x) := fun x p₀ ε hε ↦ by
    have hcont_eval : Continuous (fun p : P ↦ matrixToEuclideanCLM (M p) x) :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) x).continuous.comp
        ((continuous_matrixToEuclideanCLM m n).comp hM_cont)
    filter_upwards [Metric.tendsto_nhds.mp hcont_eval.continuousAt ε hε] with p hp
    rintro _ ⟨_, rfl, w, hw, rfl⟩
    let y₀ := (matrixToEuclideanCLM (M p₀) x + h x + w) + 0
    have hy₀_mem : y₀ ∈ F p₀ x + C :=
      ⟨matrixToEuclideanCLM (M p₀) x + h x + w,
        ⟨matrixToEuclideanCLM (M p₀) x + h x, rfl, w, hw, rfl⟩, 0, hC.zero_mem, rfl⟩
    refine Metric.mem_cthickening_of_dist_le _ y₀ ε (F p₀ x + C) hy₀_mem ?_
    have heq : dist (matrixToEuclideanCLM (M p) x + h x + w) y₀ =
        dist (matrixToEuclideanCLM (M p) x) (matrixToEuclideanCLM (M p₀) x) := by
      dsimp [y₀]; rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    exact heq ▸ hp.le
  have hinc_bound :
      ENNReal.ofReal (1 - ℓ_tot) * matrixLinearMinIncrease M ≤
        globalIncreaseConst (fun _ : P ↦ C) F := by
    rw [le_globalIncreaseConst_iff]; intro p x _
    let G : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)) :=
      fun y ↦ {matrixToEuclideanCLM (M p) y}
    let H := fun y : EuclideanSpace ℝ (Fin n) ↦
      ({h y} : Set (EuclideanSpace ℝ (Fin m))) + matrixFan L y
    have hσ_le : matrixLinearMinIncrease M ≤ exactConeIncreaseBound C G x := by
      rw [exactConeIncreaseBound_linear_singleton_eq_zero C (matrixToEuclideanCLM (M p)) x]
      exact iInf_le _ p
    have hG_inc : IsConeIncreasingAt C G x :=
      isConeIncreasingAt_of_one_lt_exactConeIncreaseBound ⟨_, rfl⟩ (lt_of_lt_of_le hσ_gt hσ_le)
    have hH_ne : (H x).Nonempty :=
      (Set.singleton_nonempty (h x)).add (properties_matrixFan hL_ne hL_conv hL_comp x).1
    have hℓ_lt_x : ENNReal.ofReal ℓ_tot < 1 - 1 / exactConeIncreaseBound C G x :=
      lt_of_lt_of_le hℓ_sum (tsub_le_tsub_left (ENNReal.div_le_div_left hσ_le 1) 1)
    have hpert :=
      (exactConeIncreaseBound_add_ge_of_isSetLipschitzWith hG_inc hH_ne hH_lip hℓ_lt_x).2
    have hGH_eq : (fun y ↦ G y + H y) = F p := (funext (hF_split p)).symm
    rw [hGH_eq] at hpert
    exact (mul_le_mul_right hσ_le (ENNReal.ofReal (1 - ℓ_tot))).trans hpert
  have hα_gt : 1 < globalIncreaseConst (fun _ : P ↦ C) F := by
    have hℓ_nonneg : 0 ≤ ℓ_tot := add_nonneg hℓ_h hfan_lip.1
    have h1 : ENNReal.ofReal ℓ_tot < ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]; exact lt_of_lt_of_le hℓ_sum tsub_le_self
    have h1ℓ_pos : 0 < 1 - ℓ_tot := sub_pos.mpr ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1)
    have h1_lt_prod : 1 < ENNReal.ofReal (1 - ℓ_tot) * matrixLinearMinIncrease M := by
      by_cases htop : matrixLinearMinIncrease M = ⊤
      · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1ℓ_pos).ne']
        exact ENNReal.one_lt_top
      · have hdiv_le : 1 / matrixLinearMinIncrease M ≤ 1 := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl (zero_lt_one.trans hσ_gt).ne') (Or.inl htop),
            one_mul]
          exact hσ_gt.le
        have hsum_lt : ENNReal.ofReal ℓ_tot + 1 / matrixLinearMinIncrease M <
            ENNReal.ofReal ℓ_tot + ENNReal.ofReal (1 - ℓ_tot) := by
          calc
            ENNReal.ofReal ℓ_tot + 1 / matrixLinearMinIncrease M
              < (1 - 1 / matrixLinearMinIncrease M) + 1 / matrixLinearMinIncrease M :=
                ENNReal.add_lt_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top hdiv_le) hℓ_sum
            _ = 1 := tsub_add_cancel_of_le hdiv_le
            _ = ENNReal.ofReal ℓ_tot + ENNReal.ofReal (1 - ℓ_tot) := by
              rw [← ENNReal.ofReal_add hℓ_nonneg h1ℓ_pos.le, add_sub_cancel, ENNReal.ofReal_one]
        exact (ENNReal.div_lt_iff (Or.inl (zero_lt_one.trans hσ_gt).ne') (Or.inl htop)).mp
          (lt_of_add_lt_add_left hsum_lt)
    exact lt_of_lt_of_le h1_lt_prod hinc_bound
  obtain ⟨hne_sol, hsel⟩ := exists_continuous_selection_svi hC hfin hlsc hconc husc hα_gt
  exact ⟨hF_closed, hfin, hlsc, hconc, husc, hinc_bound, hα_gt, hne_sol, hsel⟩

/-- Concrete planar rescaled-rotation matrix family `M(p) = 3 O_p` on `P = ℝ`. -/
noncomputable def planarRotMatrix (p : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 : ℝ) • rot2Matrix p

/-- Concrete nonlinear componentwise-concave perturbation
`h(x) = (-1 - |x_0| / 4, -1 - |x_1| / 4)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRotNonlinearH (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-1 - |x 0| / 4, -1 - |x 1| / 4]

/-- Concrete compact convex matrix generator
`L = \{\lambda I_2 : \lambda \in [-1/4, 1/4]\}` in `Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def planarRotFanSet : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
  (fun μ : ℝ ↦ μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) '' Set.Icc (-1 / 4) (1 / 4)

/-- Concrete planar parameterized multifunction
`\mathcal{F}(p, x) = 3 O_p x + h(x) + [-1/4, 1/4] x` on `ℝ × EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRotNonlinearFanF :
    ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  matrixNonlinearFanF planarRotMatrix planarRotNonlinearH planarRotFanSet

/-- Explicit continuous global selection `s(p) = (\cos(\pi / 4 - p), \sin(\pi / 4 - p))`. -/
noncomputable def planarRotSelection (p : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (Real.pi / 4 - p), Real.sin (Real.pi / 4 - p)]

/-- Definitional equation for `planarRotSelection`. -/
theorem planarRotSelection_def (p : ℝ) :
    planarRotSelection p =
      WithLp.toLp 2 ![Real.cos (Real.pi / 4 - p), Real.sin (Real.pi / 4 - p)] := rfl

/-- Exact linear increase constant `matrixLinearMinIncrease planarRotMatrix =
ENNReal.ofReal (3 / Real.sqrt 2 + 1)`. -/
theorem matrixLinearMinIncrease_planarRotMatrix_eq :
    matrixLinearMinIncrease planarRotMatrix = ENNReal.ofReal (3 / Real.sqrt 2 + 1) := by
  rw [matrixLinearMinIncrease_def]
  have hpt : ∀ p : ℝ,
      exactConeIncreaseBound (nonnegOrthant 2)
        (fun x ↦ {matrixToEuclideanCLM (planarRotMatrix p) x}) 0 =
        ENNReal.ofReal (3 / Real.sqrt 2 + 1) := fun p ↦ by
    have hmap : matrixToEuclideanCLM (planarRotMatrix p) =
        (3 : ℝ) • matrixToEuclideanCLM (rot2Matrix p) :=
      (matrixToEuclideanCLMLinear 2 2).map_smul 3 (rot2Matrix p)
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦
          ({matrixToEuclideanCLM (planarRotMatrix p) x} : Set (EuclideanSpace ℝ (Fin 2)))) =
        (fun x ↦ {(3 : ℝ) • matrixToEuclideanCLM (rot2Matrix p) x}) := by ext x y; simp [hmap]
    rw [hfun]
    exact (exactConeIncreaseBound_rot2Matrix_eq p (by norm_num : (0 : ℝ) < 3) 0).2
  simp_rw [hpt, ciInf_const]

private theorem fanLipConst_planarRotFanSet_le :
    fanLipConst (matrixToEuclideanCLM '' planarRotFanSet) ≤ 1 / 4 := by
  rw [fanLipConst_def]
  have hne : ((fun Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ ‖Λ‖) ''
      (matrixToEuclideanCLM '' planarRotFanSet)).Nonempty :=
    ⟨‖matrixToEuclideanCLM 0‖, ⟨matrixToEuclideanCLM 0, ⟨0, ⟨0, by norm_num, zero_smul _ _⟩, rfl⟩,
      rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨_, ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩, rfl⟩
  have hmap : matrixToEuclideanCLM (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← matrixToEuclideanCLMLinear_apply, map_smul, matrixToEuclideanCLMLinear_apply,
      matrixToEuclideanCLM_one]
  rw [hmap]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hμ.1], hμ.2⟩) (norm_nonneg x)

/-- Joint verification of all hypotheses of `exists_continuous_selection_svi` and sharp lower bound
`ENNReal.ofReal ((3 / Real.sqrt 2 + 1) / 2) ≤ globalIncreaseConst` on `planarRotNonlinearFanF`. -/
theorem half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan :
    ENNReal.ofReal ((3 / Real.sqrt 2 + 1) / 2) ≤
      globalIncreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) planarRotNonlinearFanF ∧
    1 < globalIncreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) planarRotNonlinearFanF ∧
    (∀ p : ℝ, (sviSol (fun _ ↦ nonnegOrthant 2) planarRotNonlinearFanF p).Nonempty) ∧
    ∃ s : ℝ → EuclideanSpace ℝ (Fin 2),
      Continuous s ∧ ∀ p : ℝ, s p ∈ sviSol (fun _ ↦ nonnegOrthant 2) planarRotNonlinearFanF p := by
  have hM_cont : Continuous planarRotMatrix := by
    refine (continuous_const : Continuous fun _ : ℝ ↦ (3 : ℝ)).smul ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;> dsimp [rot2Matrix_def, Matrix.of_apply] <;> fun_prop
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt2_lt3 : Real.sqrt 2 < 3 := by
    have hsq : (Real.sqrt 2) ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt two_pos.le]; norm_num
    exact (sq_lt_sq₀ hsqrt2_pos.le (by norm_num)).mp hsq
  have hσ_gt : 1 < matrixLinearMinIncrease planarRotMatrix := by
    rw [matrixLinearMinIncrease_planarRotMatrix_eq, ← ENNReal.ofReal_one]
    have hdiv_pos : 0 < 3 / Real.sqrt 2 := div_pos three_pos hsqrt2_pos
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hh_lip : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      dist (planarRotNonlinearH x₁) (planarRotNonlinearH x₂) ≤ (1 / 4 : ℝ) * dist x₁ x₂ := by
    intro x₁ x₂; rw [dist_eq_norm, dist_eq_norm]
    have hcoord_sq : ∀ i : Fin 2, (|x₂ i| - |x₁ i|) ^ 2 ≤ (x₁ i - x₂ i) ^ 2 := fun i ↦ by
      have habs : |(|x₂ i| - |x₁ i|)| ≤ |x₁ i - x₂ i| := by
        rw [abs_sub_comm (x₁ i)]; exact abs_abs_sub_abs_le_abs_sub (x₂ i) (x₁ i)
      simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr habs
    have hsq : ‖planarRotNonlinearH x₁ - planarRotNonlinearH x₂‖ ^ 2 ≤
        ((1 / 4 : ℝ) * ‖x₁ - x₂‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 := hcoord_sq 0; have h1 := hcoord_sq 1
      change ((-1 - |x₁ 0| / 4) - (-1 - |x₂ 0| / 4)) ^ 2 +
          ((-1 - |x₁ 1| / 4) - (-1 - |x₂ 1| / 4)) ^ 2 ≤
        (1 / 4 : ℝ) ^ 2 * ((x₁ 0 - x₂ 0) ^ 2 + (x₁ 1 - x₂ 1) ^ 2)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp hsq
  have hh_conc : ∀ i : Fin 2, ConcaveOn ℝ univ (fun x ↦ planarRotNonlinearH x i) := fun i ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hcoord : ∀ z : EuclideanSpace ℝ (Fin 2), planarRotNonlinearH z i = -1 - |z i| / 4 := by
      intro z; fin_cases i <;> rfl
    dsimp only; rw [hcoord, hcoord, hcoord]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have htri : |a * x i + b * y i| ≤ a * |x i| + b * |y i| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  have hL_ne : planarRotFanSet.Nonempty := ⟨0, ⟨0, by norm_num, zero_smul _ _⟩⟩
  have hL_conv : Convex ℝ planarRotFanSet :=
    (convex_Icc (-1 / 4) (1 / 4)).linear_image
      (LinearMap.toSpanSingleton ℝ (Matrix (Fin 2) (Fin 2) ℝ) 1)
  have hL_comp : IsCompact planarRotFanSet :=
    isCompact_Icc.image (continuous_id.smul continuous_const)
  have hℓ_sum :
      ENNReal.ofReal ((1 / 4 : ℝ) + fanLipConst (matrixToEuclideanCLM '' planarRotFanSet)) <
        1 - 1 / matrixLinearMinIncrease planarRotMatrix := by
    rw [matrixLinearMinIncrease_planarRotMatrix_eq]
    set s₀ : ℝ := 3 / Real.sqrt 2 + 1
    have hs₀_gt2 : 2 < s₀ := by
      have : 1 < 3 / Real.sqrt 2 := (one_lt_div hsqrt2_pos).mpr hsqrt2_lt3
      dsimp [s₀]; linarith
    have hs₀_pos : 0 < s₀ := by linarith
    have hinv_lt : 1 / s₀ < 1 / 2 := one_div_lt_one_div_of_lt two_pos hs₀_gt2
    have hreal_lt : (1 / 4 : ℝ) + fanLipConst (matrixToEuclideanCLM '' planarRotFanSet) <
        1 - 1 / s₀ := by linarith [fanLipConst_planarRotFanSet_le]
    have hrhs_eq : (1 : ℝ≥0∞) - 1 / ENNReal.ofReal s₀ = ENNReal.ofReal (1 - 1 / s₀) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hs₀_pos,
        ENNReal.ofReal_sub 1 (div_nonneg zero_le_one hs₀_pos.le), ENNReal.ofReal_one]
    rw [hrhs_eq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hreal_lt
  obtain ⟨_, _, _, _, _, hinc_ge, hα_gt, hne_sol, hsel⟩ :=
    exists_continuous_selection_matrixNonlinearFan hM_cont hσ_gt (by norm_num) hh_lip hh_conc
      hL_ne hL_conv hL_comp hℓ_sum
  refine ⟨?_, hα_gt, hne_sol, hsel⟩
  rw [matrixLinearMinIncrease_planarRotMatrix_eq] at hinc_ge
  have hhalf_le : ENNReal.ofReal (1 / 2 : ℝ) ≤
      ENNReal.ofReal (1 - ((1 / 4 : ℝ) + fanLipConst (matrixToEuclideanCLM '' planarRotFanSet))) :=
    ENNReal.ofReal_le_ofReal (by linarith [fanLipConst_planarRotFanSet_le])
  calc
    ENNReal.ofReal ((3 / Real.sqrt 2 + 1) / 2)
      = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (3 / Real.sqrt 2 + 1) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
    _ ≤ ENNReal.ofReal (1 - ((1 / 4 : ℝ) + fanLipConst (matrixToEuclideanCLM '' planarRotFanSet))) *
          ENNReal.ofReal (3 / Real.sqrt 2 + 1) :=
        mul_le_mul_of_nonneg_right hhalf_le zero_le
    _ ≤ globalIncreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) planarRotNonlinearFanF := hinc_ge

/-- Non-degenerate intended-domain inhabitation witness packaging the global continuous selection
existence for `planarRotNonlinearFanF`. -/
theorem exists_continuous_selection_planarRotNonlinearFan :
    (∀ p : ℝ, (sviSol (fun _ ↦ nonnegOrthant 2) planarRotNonlinearFanF p).Nonempty) ∧
      ∃ s : ℝ → EuclideanSpace ℝ (Fin 2),
        Continuous s ∧
          ∀ p : ℝ, s p ∈ sviSol (fun _ ↦ nonnegOrthant 2) planarRotNonlinearFanF p :=
  ⟨half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan.2.2.1,
    half_unperturbed_le_globalIncreaseConst_planarRotNonlinearFan.2.2.2⟩

/-- Continuity of the explicit trigonometric map `planarRotSelection`. -/
theorem continuous_planarRotSelection : Continuous planarRotSelection := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop

/-- Explicit verification that `planarRotSelection p` solves `planarRotNonlinearFanF p x ⊆
nonnegOrthant 2` for every `p : ℝ`. -/
theorem mem_sviSol_planarRotSelection (p : ℝ) :
    planarRotSelection p ∈ sviSol (fun _ ↦ nonnegOrthant 2) planarRotNonlinearFanF p := by
  rintro _ ⟨_, rfl, _, ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩, rfl⟩ i
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h3_div_gt : (3 / 2 : ℝ) < 3 / Real.sqrt 2 := by
    have hlt2 : Real.sqrt 2 < 2 := by
      have hsq : (Real.sqrt 2) ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt two_pos.le]; norm_num
      exact (sq_lt_sq₀ hsqrt2_pos.le two_pos.le).mp hsq
    exact (lt_div_iff₀ hsqrt2_pos).mpr (by linarith)
  have h3_sqrt : 3 * (Real.sqrt 2 / 2) = 3 / Real.sqrt 2 := by
    rw [eq_div_iff hsqrt2_pos.ne']
    calc
      3 * (Real.sqrt 2 / 2) * Real.sqrt 2 = 3 * ((Real.sqrt 2) ^ 2) / 2 := by ring
      _ = 3 := by rw [Real.sq_sqrt two_pos.le]; ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hs_eq : planarRotSelection p = matrixToEuclideanCLM (rot2Matrix (Real.pi / 4 - p)) e₀ := by
    ext j; fin_cases j <;> simp [planarRotSelection_def, rot2Matrix_def, e₀, Fin.sum_univ_two]
  have hrot_i : (matrixToEuclideanCLM (planarRotMatrix p) (planarRotSelection p)) i =
      3 / Real.sqrt 2 := by
    have hmul : matrixToEuclideanCLM (planarRotMatrix p) (planarRotSelection p) =
        (3 : ℝ) • matrixToEuclideanCLM (rot2Matrix (Real.pi / 4)) e₀ := by
      have hlin := (matrixToEuclideanCLMLinear 2 2).map_smul 3 (rot2Matrix p)
      change (matrixToEuclideanCLMLinear 2 2 (planarRotMatrix p)) (planarRotSelection p) = _
      rw [planarRotMatrix, hlin, smul_apply, matrixToEuclideanCLMLinear_apply, hs_eq,
        ← ContinuousLinearMap.comp_apply, ← matrixToEuclideanCLM_mul, rot2Matrix_mul,
        add_sub_cancel]
    rw [hmul, PiLp.smul_apply, smul_eq_mul, ← h3_sqrt]; congr 1
    fin_cases i <;>
      simp [rot2Matrix_def, e₀, Fin.sum_univ_two, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have habs_le : |planarRotSelection p i| ≤ 1 := by
    have hnorm : ‖planarRotSelection p‖ = 1 := by
      rw [hs_eq, norm_matrixToEuclideanCLM_of_mem_orthogonalGroup
        (Matrix.mem_specialOrthogonalGroup_iff.mp
          (rot2Matrix_mem_specialOrthogonalGroup _)).1,
        ← Real.sqrt_sq (norm_nonneg e₀), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₀]
    have hnorm_sq : ‖planarRotSelection p‖ ^ 2 = 1 ^ 2 := by rw [hnorm]
    have hsq : (planarRotSelection p i) ^ 2 ≤ 1 ^ 2 := by
      rw [← hnorm_sq, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa [sq_abs] using hsq)
  have hfan_i : (matrixToEuclideanCLM (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (planarRotSelection p)) i = μ * planarRotSelection p i := by
    rw [← matrixToEuclideanCLMLinear_apply, map_smul, matrixToEuclideanCLMLinear_apply,
      matrixToEuclideanCLM_one, smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul]
  have hh_i : (planarRotNonlinearH (planarRotSelection p)) i =
      -1 - |planarRotSelection p i| / 4 := by fin_cases i <;> rfl
  have hμ_ge : -(1 / 4 : ℝ) ≤ μ := by linarith [hμ.1]
  have hμ_le : μ ≤ 1 / 4 := hμ.2
  have hprod : -(|planarRotSelection p i| / 4) ≤ μ * planarRotSelection p i := by
    rcases le_total 0 (planarRotSelection p i) with hs | hs
    · rw [abs_of_nonneg hs]; nlinarith
    · rw [abs_of_nonpos hs]; nlinarith
  simp only [PiLp.add_apply, hrot_i, hh_i, hfan_i]; linarith

/-- **Upper-bound witness on `globalIncreaseConst` for `planarRotNonlinearFanF`**:
at `p = 0` and `x₀ = (1/10, 1/10)`, one has `¬ planarRotNonlinearFanF 0 x₀ ⊆ nonnegOrthant 2` and
`exactConeIncreaseBound (nonnegOrthant 2) (planarRotNonlinearFanF 0) x₀ ≤
ENNReal.ofReal (5 / (2 * Real.sqrt 2) + 1)`, whence
`globalIncreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) planarRotNonlinearFanF <
ENNReal.ofReal (3 / Real.sqrt 2 + 1)`. -/
theorem globalIncreaseConst_planarRotNonlinearFan_lt_unperturbed :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
    ¬ planarRotNonlinearFanF 0 x₀ ⊆ nonnegOrthant 2 ∧
      exactConeIncreaseBound (nonnegOrthant 2) (planarRotNonlinearFanF 0) x₀ ≤
        ENNReal.ofReal (5 / (2 * Real.sqrt 2) + 1) ∧
      globalIncreaseConst (fun _ : ℝ ↦ nonnegOrthant 2) planarRotNonlinearFanF <
        ENNReal.ofReal (3 / Real.sqrt 2 + 1) := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
  have hcoord_eval : ∀ (z : EuclideanSpace ℝ (Fin 2)) (μ : ℝ) (i : Fin 2),
      (matrixToEuclideanCLM (planarRotMatrix 0) z + planarRotNonlinearH z +
        matrixToEuclideanCLM (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) z) i =
        3 * z i + (-1 - |z i| / 4) + μ * z i := by
    intro z μ i; fin_cases i <;>
      simp [planarRotMatrix, rot2Matrix_def, planarRotNonlinearH, Fin.sum_univ_two]
  have hnot_sub : ¬ planarRotNonlinearFanF 0 x₀ ⊆ nonnegOrthant 2 := by
    intro hsub
    let w : EuclideanSpace ℝ (Fin 2) :=
      matrixToEuclideanCLM (planarRotMatrix 0) x₀ + planarRotNonlinearH x₀ +
        matrixToEuclideanCLM ((0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₀
    have hw_mem : w ∈ planarRotNonlinearFanF 0 x₀ :=
      ⟨_, rfl, _, ⟨_, ⟨0, by norm_num, rfl⟩, rfl⟩, rfl⟩
    have h0_nonneg : (0 : ℝ) ≤ w 0 := hsub hw_mem 0
    have hw0 : w 0 = 3 * x₀ 0 + (-1 - |x₀ 0| / 4) + 0 * x₀ 0 := hcoord_eval x₀ 0 0
    have hx₀0 : x₀ 0 = 1 / 10 := rfl
    rw [hw0, hx₀0, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)] at h0_nonneg
    norm_num at h0_nonneg
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hexact_le :
      exactConeIncreaseBound (nonnegOrthant 2) (planarRotNonlinearFanF 0) x₀ ≤
        ENNReal.ofReal (5 / (2 * Real.sqrt 2) + 1) := by
    rw [exactConeIncreaseBound_def]
    refine sup_le ?_ ?_
    · rw [← ENNReal.ofReal_one]
      have hpos5 : 0 < 5 / (2 * Real.sqrt 2) :=
        div_pos (by norm_num) (mul_pos two_pos hsqrt2_pos)
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · simp only [iSup_le_iff]
      rintro α ⟨δ, hα, hδ, hstep⟩
      set r : ℝ := min δ (1 / 20)
      have hr_pos : 0 < r := lt_min hδ (by norm_num)
      have hr_le_20 : r ≤ 1 / 20 := min_le_right _ _
      obtain ⟨u, hu_ball, hu_inc⟩ := hstep r hr_pos (min_le_left _ _)
      rw [Metric.mem_closedBall, dist_eq_norm] at hu_ball
      have hu_pos : ∀ i : Fin 2, 0 < u i := fun i ↦ by
        have hsq : ((u - x₀) i) ^ 2 ≤ ‖u - x₀‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have habs : |u i - x₀ i| ≤ ‖u - x₀‖ :=
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
        have hx₀i : x₀ i = 1 / 10 := by fin_cases i <;> rfl
        linarith [neg_le_of_abs_le habs]
      let wu : EuclideanSpace ℝ (Fin 2) :=
        matrixToEuclideanCLM (planarRotMatrix 0) u + planarRotNonlinearH u +
          matrixToEuclideanCLM ((-1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) u
      have hwu_mem : wu ∈ planarRotNonlinearFanF 0 u :=
        ⟨_, rfl, _, ⟨_, ⟨-1 / 4, by norm_num, rfl⟩, rfl⟩, rfl⟩
      have hwu_coord : ∀ i : Fin 2, wu i = (5 / 2) * u i - 1 := fun i ↦ by
        have hev := hcoord_eval u (-1 / 4) i
        simp only [wu] at hev ⊢; rw [hev, abs_of_pos (hu_pos i)]; ring
      have hcoord_bound : ∀ i : Fin 2, (α - 1) * r ≤ (5 / 2) * (u i - x₀ i) := fun i ↦ by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let b_i : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 i (1 : ℝ)
        let z : EuclideanSpace ℝ (Fin 2) := wu - (α * r) • b_i
        have hz_mem : z ∈ Metric.cthickening (α * r) (planarRotNonlinearFanF 0 u) := by
          refine Metric.mem_cthickening_of_dist_le z wu (α * r) _ hwu_mem ?_
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (mul_pos (zero_lt_one.trans hα) hr_pos).le,
            PiLp.norm_single, norm_one, mul_one]
        have hlt : Metric.infEDist z (planarRotNonlinearFanF 0 x₀ + nonnegOrthant 2) <
            ENNReal.ofReal (r + ε / 3) :=
          lt_of_le_of_lt (hu_inc hz_mem)
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
        obtain ⟨_, ⟨w₀, hw₀, p, hp, rfl⟩, hzp⟩ := Metric.infEDist_lt_iff.mp hlt
        obtain ⟨_, rfl, _, ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩, hw₀_eq⟩ := hw₀
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), dist_eq_norm] at hzp
        have hsq : ((z - (w₀ + p)) i) ^ 2 ≤ ‖z - (w₀ + p)‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        have habs : |(z - (w₀ + p)) i| ≤ ‖z - (w₀ + p)‖ :=
          (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (by simpa [sq_abs] using hsq)
        have hneg : -(r + ε / 3) < (z - (w₀ + p)) i :=
          lt_of_lt_of_le (neg_lt_neg hzp) (neg_le_of_abs_le habs)
        have hx₀i : x₀ i = 1 / 10 := by fin_cases i <;> rfl
        have hw₀i : (5 / 2) * x₀ i - 1 ≤ w₀ i := by
          have hev := hcoord_eval x₀ μ i
          rw [← hw₀_eq]
          change _ ≤ (matrixToEuclideanCLM (planarRotMatrix 0) x₀ + planarRotNonlinearH x₀ +
            matrixToEuclideanCLM (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₀) i
          rw [hev, hx₀i, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
          have hμ1 : -(1 / 4 : ℝ) ≤ μ := by linarith [hμ.1]
          linarith
        have hzi : z i = (5 / 2) * u i - 1 - α * r := by simp [z, b_i, hwu_coord i]
        have hpi : 0 ≤ p i := hp i
        simp only [PiLp.sub_apply, PiLp.add_apply] at hneg; linarith
      have hpos_lhs : 0 ≤ (α - 1) * r := mul_nonneg (by linarith) hr_pos.le
      have hsum_sq : 2 * ((α - 1) * r) ^ 2 ≤ ((5 / 2) * r) ^ 2 := by
        have h0 := (sq_le_sq₀ hpos_lhs (hpos_lhs.trans (hcoord_bound 0))).mpr (hcoord_bound 0)
        have h1 := (sq_le_sq₀ hpos_lhs (hpos_lhs.trans (hcoord_bound 1))).mpr (hcoord_bound 1)
        have hnorm_sq : (u 0 - x₀ 0) ^ 2 + (u 1 - x₀ 1) ^ 2 ≤ r ^ 2 := by
          have := (sq_le_sq₀ (norm_nonneg (u - x₀)) hr_pos.le).mpr hu_ball
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at this; simpa using this
        nlinarith
      have hroot : Real.sqrt 2 * ((α - 1) * r) ≤ (5 / 2) * r := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt two_pos.le]; exact hsum_sq
      have hmul : Real.sqrt 2 * (α - 1) ≤ 5 / 2 :=
        le_of_mul_le_mul_right (by simpa [mul_assoc] using hroot) hr_pos
      have hdiv : α - 1 ≤ (5 / 2) / Real.sqrt 2 := (le_div_iff₀' hsqrt2_pos).mpr hmul
      have heq : (5 / 2) / Real.sqrt 2 = 5 / (2 * Real.sqrt 2) := by ring
      exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hnot_sub, hexact_le, ?_⟩
  have hlt_real : 5 / (2 * Real.sqrt 2) + 1 < 3 / Real.sqrt 2 + 1 := by
    have heq : 3 / Real.sqrt 2 = 6 / (2 * Real.sqrt 2) := by ring
    have hdiv : 5 / (2 * Real.sqrt 2) < 6 / (2 * Real.sqrt 2) :=
      div_lt_div_of_pos_right (by norm_num) (mul_pos two_pos hsqrt2_pos)
    linarith
  exact (globalIncreaseConst_le_of_not_subset hnot_sub).trans_lt
    (hexact_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real))

end MatrixNonlinearFan

end Papers.arxiv_2405_01123
