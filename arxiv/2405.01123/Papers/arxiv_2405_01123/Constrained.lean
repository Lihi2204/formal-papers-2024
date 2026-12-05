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

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Topology.MetricSpace.MengerConvex
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2405_01123.ConeIncrease
import Mathlib.Topology.Semicontinuity.Michael

/-!
# Parameterized Constrained Set-Valued Inclusions: Solvability and Global Implicit Functions

This module formalizes Section 3.2 ("The constrained case") of Amos Uderzo,
*"On some global implicit function theorems for set-valued inclusions with applications to
parametric vector optimization"* (`arXiv:2405.01123v1`), in Lean 4 under standard Lean axioms.

Given a parameter space `P`, a state space `X`, a normed target space `Y`, a cone multifunction
`C : P → Set Y`, an objective multifunction `F : P → X → Set Y`, and a constraint multifunction
`R : P → Set X`, the parameterized constrained set-valued inclusion problem asks for `x ∈ R p`
satisfying `F p x ⊆ C p`, with solution multifunction `csviSol C F R`.

It develops:
1. **Constrained solution sets** (`csviSol`), stated on canonical proximinal constraint sets
   (`NormedSpace.IsProximinal` from `PaperLib.Analysis.Normed.BestApproximation`).
2. **Metric segment distance decrease** (`exists_infDist_eq_sub_dist_of_isProximinal`): in a
   complete Menger-convex metric space, moving from `x ∉ S` along a metric segment toward a metric
   projection `s_x ∈ S` strictly reduces `Metric.infDist · S` by the exact step length `dist u x`.
3. **Constrained global solvability and error bounds** (`constrainedIncreaseConst`,
   `global_solvability_csvi_of_le`, `nonempty_csviSol`, `global_solvability_csvi`,
   `infDist_csviSol_le_of_ne_top`, `infEDist_csviSol_le_of_mem_constraint`), combining the metric
   `C`-increase property inside `R p` with Hausdorff Lipschitz continuity strictly on the
   complement `(R p)ᶜ` and handling both finite and infinite values of `constrainedIncreaseConst`.
4. **Constrained global implicit function theorem** (`isClosed_csviSol`, `convex_csviSol`,
   `lowerHemicontinuous_csviSol`, `exists_continuous_selection_csvi`) via Michael's continuous
   selection theorem, together with a finite non-`R₁` paracompact counterexample
   (`ConstrainedForkP`, `exists_nonR1_paracompact_counterexample_csvi`) and a non-degenerate
   moving-constraint witness (`exists_moving_constraint_csvi_witness`).

## Main declarations

- `Papers.arxiv_2405_01123.csviSol`,
  `Papers.arxiv_2405_01123.exists_infDist_eq_sub_dist_of_isProximinal`.
- `Papers.arxiv_2405_01123.constrainedIncreaseConst`,
  `Papers.arxiv_2405_01123.global_solvability_csvi_of_le`,
  `Papers.arxiv_2405_01123.nonempty_csviSol`,
  `Papers.arxiv_2405_01123.global_solvability_csvi`,
  `Papers.arxiv_2405_01123.infDist_csviSol_le_of_ne_top`,
  `Papers.arxiv_2405_01123.infEDist_csviSol_le_of_mem_constraint`.
- `Papers.arxiv_2405_01123.isClosed_csviSol`,
  `Papers.arxiv_2405_01123.convex_csviSol`,
  `Papers.arxiv_2405_01123.lowerHemicontinuous_csviSol`,
  `Papers.arxiv_2405_01123.exists_continuous_selection_csvi`,
  `Papers.arxiv_2405_01123.ConstrainedForkP`,
  `Papers.arxiv_2405_01123.exists_nonR1_paracompact_counterexample_csvi`,
  `Papers.arxiv_2405_01123.exists_moving_constraint_csvi_witness`.

## Source correspondence

- Problem `(CSVI_p)` and solution mapping `\widetilde{\mathcal{S}}` (Section 1, lines 218–226):
  `csviSol`, `csviSol_def`, `mem_csviSol_iff`.
- Standing assumption `(\mathfrak{A}_3)` and proximinal sets (Section 3.2, lines 1151–1175):
  `Metric.IsMengerConvex`, `NormedSpace.IsProximinal`
  (`PaperLib.Analysis.Normed.BestApproximation`).
- Lemma 3.6 (`\label{lem:metsegprox}`, lines 1176–1211):
  `exists_infDist_eq_sub_dist_of_isProximinal`.
- Constant `\widetilde{\alpha}_{\mathcal{F}, \mathcal{C}, \mathcal{R}}`,
  Proposition 3.7 (`\label{pro:gloconsolv}`, lines 1218–1403), and
  Remark 6 (lines 1405–1432):
  `constrainedIncreaseConst`, `global_solvability_csvi_of_le`, `nonempty_csviSol`,
  `global_solvability_csvi`, `infDist_csviSol_le_of_ne_top`,
  `infEDist_csviSol_le_of_mem_constraint`.
- Theorem 3.8 (`\label{thm:congloimpfun}`, lines 1442–1537):
  `isClosed_csviSol`, `convex_csviSol`, `lowerHemicontinuous_csviSol`,
  `exists_continuous_selection_csvi`, `exists_nonR1_paracompact_counterexample_csvi`,
  `exists_moving_constraint_csvi_witness`.

## Formalization Notes

- In `arXiv:2405.01123v1`, Theorem 3.8 (`\label{thm:congloimpfun}`, lines 1442–1537) invokes
  Michael's continuous selection theorem (`Mich56`, Theorem 3.2'') on a topological parameter space
  `(P, \tau)` assumed paracompact under the cover-refinement definition recalled on lines 877–881
  (every open cover admits a locally finite open refinement, without a separation axiom). Michael's
  theorem includes Hausdorff separation in its definition of paracompactness, and holds more
  generally whenever `[ParacompactSpace P]` is paired with `[R1Space P]` (via Dieudonné's theorem
  `NormalSpace.of_paracompactSpace_r1Space`). Without `[R1Space P]`, the three-point finite space
  `ConstrainedForkP` with open sets `\varnothing, \{\mathrm{apex}\}, \{\mathrm{left},
  \mathrm{apex}\}, \{\mathrm{right}, \mathrm{apex}\}, \mathrm{univ}` is compact—hence paracompact
  under the cover-refinement definition—and satisfies all standing and local hypotheses of
  Theorem 3.8 on `X = Y = \mathbb{R}`, `C = [0, \infty)`, `R(p) = \mathbb{R}`, with `0 < \ell = 1 <
  3 - 1`, yet admits no continuous selection (`exists_nonR1_paracompact_counterexample_csvi`).
  Making `[R1Space P]` explicit yields the sharp global implicit function theorem
  (`exists_continuous_selection_csvi`).
-/

@[expose] public section

namespace Papers.arxiv_2405_01123

open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### 1. Constrained Solution Mapping -/

section ProblemData

/-- Solution set `\widetilde{\mathcal{S}}(p) = \{x \in \mathcal{R}(p) :
\mathcal{F}(p, x) \subseteq \mathcal{C}(p)\}` of the parameterized constrained set-valued inclusion
problem at parameter `p`. -/
def csviSol {P X Y : Type*} (C : P → Set Y) (F : P → X → Set Y) (R : P → Set X) (p : P) :
    Set X :=
  {x ∈ R p | F p x ⊆ C p}

/-- Definitional equation for `csviSol`. -/
theorem csviSol_def {P X Y : Type*} (C : P → Set Y) (F : P → X → Set Y) (R : P → Set X)
    (p : P) :
    csviSol C F R p = {x ∈ R p | F p x ⊆ C p} :=
  rfl

/-- Membership characterization for `csviSol`. -/
@[simp, grind =]
theorem mem_csviSol_iff {P X Y : Type*} {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X}
    {p : P} {x : X} :
    x ∈ csviSol C F R p ↔ x ∈ R p ∧ F p x ⊆ C p :=
  Iff.rfl

end ProblemData

/-! ### 2. Metric Segment Distance-Decrease Lemma -/

section MetricSegmentDecrease

/-- In a complete Menger-convex metric space `X`, for every proximinal subset `S ⊆ X`, every point
`x ∉ S`, and every radius `r ∈ (0, Metric.infDist x S)`, there exists a point
`u ∈ Metric.closedBall x r \ {x}` such that `Metric.infDist u S = Metric.infDist x S - dist u x`. -/
theorem exists_infDist_eq_sub_dist_of_isProximinal {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Metric.IsMengerConvex X] {S : Set X} (hS : NormedSpace.IsProximinal S) {x : X} (hx : x ∉ S)
    {r : ℝ} (hr0 : 0 < r) (hr : r < Metric.infDist x S) :
    ∃ u ∈ Metric.closedBall x r \ {x}, Metric.infDist u S = Metric.infDist x S - dist u x := by
  have : Nonempty X := ⟨x⟩
  obtain ⟨s_x, hs_x, hdist_sx⟩ := NormedSpace.isProximinal_iff.mp hS x
  have hxs_ne : x ≠ s_x := fun heq ↦ hx (heq ▸ hs_x)
  obtain ⟨Seg, hseg⟩ := Metric.exists_isMetricSegmentBetween_of_complete_isMengerConvex hxs_ne
  obtain ⟨-, a, b, hab, γ, hγ, -, hxa, hsb⟩ := Metric.isMetricSegmentBetween_iff.mp hseg
  have hba : b - a = Metric.infDist x S := by
    rw [← hdist_sx, ← hxa, ← hsb, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr0
  have ht_lt_r : t < r := half_lt_self hr0
  have hat_mem : a + t ∈ Icc a b := ⟨by linarith, by linarith⟩
  let u : X := γ ⟨a + t, hat_mem⟩
  have hdist_ux : dist u x = t := by
    rw [← hxa, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos ht_pos]
  have hu_ball : u ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, hdist_ux]
    exact ht_lt_r.le
  have hu_ne : u ≠ x := fun heq ↦ by
    rw [heq, dist_self] at hdist_ux
    linarith
  have hdist_us : dist u s_x = Metric.infDist x S - dist u x := by
    rw [hdist_ux, ← hsb, hγ.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hsub_nonpos : a + t - b ≤ 0 := by linarith
    rw [abs_of_nonpos hsub_nonpos]
    linarith
  refine ⟨u, ⟨hu_ball, hu_ne⟩, le_antisymm ?_ ?_⟩
  · exact (Metric.infDist_le_dist_of_mem hs_x).trans_eq hdist_us
  · rw [Metric.le_infDist hS.nonempty]
    intro s hs
    have h1 : Metric.infDist x S ≤ dist x s := Metric.infDist_le_dist_of_mem hs
    have h2 : dist x s ≤ dist x u + dist u s := dist_triangle x u s
    linarith [dist_comm u x]

end MetricSegmentDecrease

/-! ### 3. Constrained Global Solvability and Error Bounds -/

section ConstrainedGlobalSolvability

/-- Uniform constrained metric cone-increase constant
`\widetilde{\alpha}_{\mathcal{F}, \mathcal{C}, \mathcal{R}}` of a parameterized problem `(CSVI_p)`,
defined in `ℝ≥0∞` as the infimum of `exactConeIncreaseBound (C p) (F p) x` over all `(p, x)` with
`¬ F p x ⊆ C p` and `x ∈ R p` (taking the value `⊤` when `F p x ⊆ C p` holds for all `p` and all
`x ∈ R p`). -/
noncomputable def constrainedIncreaseConst {P X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] (C : P → Set Y) (F : P → X → Set Y) (R : P → Set X) : ℝ≥0∞ :=
  ⨅ (p : P) (x : X) (_ : ¬ F p x ⊆ C p) (_ : x ∈ R p), exactConeIncreaseBound (C p) (F p) x

/-- Definitional equation for `constrainedIncreaseConst`. -/
theorem constrainedIncreaseConst_def {P X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] (C : P → Set Y) (F : P → X → Set Y) (R : P → Set X) :
    constrainedIncreaseConst C F R =
      ⨅ (p : P) (x : X) (_ : ¬ F p x ⊆ C p) (_ : x ∈ R p), exactConeIncreaseBound (C p) (F p) x :=
  rfl

/-- The uniform constrained increase constant is always at least `1`. -/
@[simp]
theorem one_le_constrainedIncreaseConst {P X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} :
    1 ≤ constrainedIncreaseConst C F R :=
  le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ one_le_exactConeIncreaseBound

/-- Pointwise upper bound on `constrainedIncreaseConst` at any feasible non-solution point
`x ∈ R p` with `¬ F p x ⊆ C p`. -/
theorem constrainedIncreaseConst_le_of_mem {P X Y : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup Y] {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X}
    {p : P} {x : X} (hnot : ¬ F p x ⊆ C p) (hx : x ∈ R p) :
    constrainedIncreaseConst C F R ≤ exactConeIncreaseBound (C p) (F p) x :=
  iInf_le_of_le p (iInf_le_of_le x (iInf_le_of_le hnot (iInf_le _ hx)))

/-- Finite-rate extraction helper handling both finite and `⊤` values of an `ℝ≥0∞` threshold `c`:
if `1 < c` and `ENNReal.ofReal ℓ < c - 1`, there exists `β : ℝ` satisfying `ℓ < β - 1` and
`ENNReal.ofReal β ≤ c`. -/
private theorem csvi_exists_finite_rate_le {c : ℝ≥0∞} {ℓ : ℝ}
    (hc_gt : 1 < c) (hlip_lt : ENNReal.ofReal ℓ < c - 1) :
    ∃ β : ℝ, ℓ < β - 1 ∧ ENNReal.ofReal β ≤ c := by
  by_cases hc_top : c = ⊤
  · refine ⟨ℓ + 2, by linarith, ?_⟩
    rw [hc_top]
    exact le_top
  · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos (zero_lt_one.trans hc_gt).ne' hc_top
    have h1_lt_β : 1 < c.toReal := by
      have hgt : ENNReal.ofReal 1 < ENNReal.ofReal c.toReal := by
        rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hc_top]
      exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).mp hgt
    have hc_sub : c - 1 = ENNReal.ofReal (c.toReal - 1) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hc_top, ← ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_sub c.toReal zero_le_one]
    have hℓ_lt_real : ℓ < c.toReal - 1 := by
      rw [hc_sub] at hlip_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr h1_lt_β)).mp hlip_lt
    refine ⟨c.toReal, hℓ_lt_real, ?_⟩
    rw [ENNReal.ofReal_toReal hc_top]

/-- **Constrained global solvability and error bound for a finite rate lower bound `β`**:
on a complete Menger-convex metric space `X` and real normed space `Y`, if each `F p x` is nonempty
and closed, each `C p` is a proper nontrivial closed convex cone, each `F p` admits a point of
finite excess beyond `C p`, `0 ≤ ℓ`, `ℓ < β - 1`,
`ENNReal.ofReal β ≤ constrainedIncreaseConst C F R`, each `F p` is lower hemicontinuous on `X` and
Hausdorff `ℓ`-Lipschitz on `(R p)ᶜ`, and each `R p` is proximinal, then for every
`α ∈ ((β - ℓ + 1) / 2, β - ℓ)`, `x₀ : X`, and `p : P`, the constrained solution set
`csviSol C F R p` is nonempty and satisfies the quantitative `infEDist` error bound with numerator
`Metric.hausdorffESemidist (F p x₀) (C p) + (β - α) * Metric.infDist x₀ (R p)` and denominator
`β - α - ℓ`. -/
theorem global_solvability_csvi_of_le {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Metric.IsMengerConvex X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {β ℓ : ℝ}
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hC : ∀ p, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) (C p) < ⊤)
    (hlip_nonneg : 0 ≤ ℓ) (hlip_lt : ℓ < β - 1)
    (hrate_le : ENNReal.ofReal β ≤ constrainedIncreaseConst C F R)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (hprox : ∀ p : P, NormedSpace.IsProximinal (R p))
    {α : ℝ} (halpha_gt : (β - ℓ + 1) / 2 < α) (halpha_lt : α < β - ℓ)
    (x₀ : X) (p : P) :
    (csviSol C F R p).Nonempty ∧
      Metric.infEDist x₀ (csviSol C F R p) ≤
        (Metric.hausdorffESemidist (F p x₀) (C p) +
          ENNReal.ofReal ((β - α) * Metric.infDist x₀ (R p))) /
          ENNReal.ofReal (β - α - ℓ) := by
  have : Nonempty X := ⟨x₀⟩
  have h1_lt_β : 1 < β := by linarith only [hlip_nonneg, hlip_lt]
  set γ : ℝ := β - α
  set κ : ℝ := β - α - ℓ
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  set rate : ℝ := 2 * (β - α) - ℓ + 1
  have hrate_gt_one : 1 < rate := by dsimp [rate]; linarith
  have hrate_lt_β : rate < β := by dsimp [rate]; linarith
  let ζ : X → ℝ≥0∞ := fun x ↦
    Metric.hausdorffESemidist (F p x) (C p) + ENNReal.ofReal (γ * Metric.infDist x (R p))
  have hζ_lsc : LowerSemicontinuous ζ := by
    have h1 : LowerSemicontinuous (fun x ↦ Metric.hausdorffESemidist (F p x) (C p)) :=
      LowerHemicontinuous.lowerSemicontinuous_hausdorffESemidist (hlsc p) (C p)
    have h2 : Continuous (fun x ↦ ENNReal.ofReal (γ * Metric.infDist x (R p))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.mul (Metric.continuous_infDist_pt (R p)))
    exact h1.add h2.lowerSemicontinuous
  have hdom : ∃ x₁ : X, ζ x₁ ≠ ⊤ := by
    obtain ⟨x₁, hx₁⟩ := hfin p
    exact ⟨x₁, ENNReal.add_ne_top.mpr ⟨hx₁.ne, ENNReal.ofReal_ne_top⟩⟩
  have hζ_zero_iff : ∀ x : X, ζ x = 0 ↔ x ∈ csviSol C F R p := by
    intro x
    simp only [ζ, add_eq_zero, (hC p).isClosed.hausdorffESemidist_eq_zero_iff,
      ENNReal.ofReal_eq_zero, mem_csviSol_iff]
    have hdist_iff : γ * Metric.infDist x (R p) ≤ 0 ↔ x ∈ R p := by
      constructor
      · intro hle
        have hnonneg : 0 ≤ Metric.infDist x (R p) := Metric.infDist_nonneg
        have hzero : Metric.infDist x (R p) = 0 := by nlinarith
        have hmem_cl : x ∈ closure (R p) :=
          (Metric.mem_closure_iff_infDist_zero (hprox p).nonempty).mpr hzero
        rwa [(hprox p).isClosed.closure_eq] at hmem_cl
      · intro hxR
        rw [Metric.infDist_zero_of_mem hxR, mul_zero]
    rw [hdist_iff, and_comm]
  have hstep : ∀ x : X, 0 < ζ x → ζ x ≠ ⊤ →
      ∃ u : X, u ≠ x ∧ ζ u + ENNReal.ofReal (κ * dist x u) ≤ ζ x := by
    intro x hζ_pos hζ_top
    have hex_top : Metric.hausdorffESemidist (F p x) (C p) ≠ ⊤ := (ENNReal.add_ne_top.mp hζ_top).1
    by_cases hxR : x ∈ R p
    · have hd0 : Metric.infDist x (R p) = 0 := Metric.infDist_zero_of_mem hxR
      have hζ_eq : ζ x = Metric.hausdorffESemidist (F p x) (C p) := by simp [ζ, hd0]
      have hex_pos : 0 < Metric.hausdorffESemidist (F p x) (C p) := hζ_eq ▸ hζ_pos
      have hnot : ¬ F p x ⊆ C p :=
        (hausdorffESemidist_pos_iff_not_subset (hC p).isClosed).mp hex_pos
      have hlsc_ex :
          LowerSemicontinuousAt (fun z ↦ Metric.hausdorffESemidist (F p z) (C p)) x :=
        lowerSemicontinuousAt_hausdorffESemidist (hlsc p x) (C p)
      obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
        Metric.eventually_nhds_iff_ball.mp (lowerSemicontinuousAt_iff.mp hlsc_ex 0 hex_pos)
      have hβ_le_inc : ENNReal.ofReal β ≤ exactConeIncreaseBound (C p) (F p) x :=
        hrate_le.trans (constrainedIncreaseConst_le_of_mem hnot hxR)
      have h1_lt_β_enn : (1 : ℝ≥0∞) < ENNReal.ofReal β := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h1_lt_β)).mpr h1_lt_β
      have hinc_at : IsConeIncreasingAt (C p) (F p) x :=
        isConeIncreasingAt_of_one_lt_exactConeIncreaseBound (hF p x).1
          (lt_of_lt_of_le h1_lt_β_enn hβ_le_inc)
      rcases hinc_at with ⟨_, α₀, δ₀, h₀⟩
      have hrate_lt_sup :
          ENNReal.ofReal rate <
            ⨆ (α' : ℝ) (_ : ∃ δ : ℝ, IsConeIncreasingWithAt (C p) (F p) x α' δ),
              ENNReal.ofReal α' := by
        rw [← exactConeIncreaseBound_eq_iSup_of_isConeIncreasingWithAt h₀]
        exact lt_of_lt_of_le
          ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans h1_lt_β)).mpr hrate_lt_β) hβ_le_inc
      simp only [lt_iSup_iff] at hrate_lt_sup
      obtain ⟨α', ⟨δ₂, hα'δ₂⟩, hlt'⟩ := hrate_lt_sup
      have hrate_le_α' : rate ≤ α' :=
        ((ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hα'δ₂.1)).mp hlt').le
      have hrate_δ₂ : IsConeIncreasingWithAt (C p) (F p) x rate δ₂ :=
        hα'δ₂.mono hrate_gt_one hrate_le_α' hα'δ₂.2.1 le_rfl
      let r : ℝ := min (δ₁ / 2) δ₂
      have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) hrate_δ₂.2.1
      have hr_lt_δ₁ : r < δ₁ :=
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁_pos)
      have hr_le_δ₂ : r ≤ δ₂ := min_le_right _ _
      obtain ⟨u, hu_ball, hu_inc⟩ := hrate_δ₂.2.2 r hr_pos hr_le_δ₂
      have hu_ne : u ≠ x :=
        ne_of_isConeIncreasingWithAt_of_not_subset (hC p) hnot hex_top hrate_δ₂ hr_pos hu_inc
      have hu_dist_le : dist u x ≤ r := Metric.mem_closedBall.mp hu_ball
      have hu_ex_pos : 0 < Metric.hausdorffESemidist (F p u) (C p) :=
        hδ₁_ball u (Metric.mem_ball.mpr (lt_of_le_of_lt hu_dist_le hr_lt_δ₁))
      have hex_step :
          Metric.hausdorffESemidist (F p u) (C p) + ENNReal.ofReal ((rate - 1) * r) ≤
            Metric.hausdorffESemidist (F p x) (C p) := by
        have hsplit :
            ENNReal.ofReal ((rate - 1) * r) + ENNReal.ofReal r = ENNReal.ofReal (rate * r) := by
          rw [← ENNReal.ofReal_add (mul_nonneg (sub_pos.mpr hrate_gt_one).le hr_pos.le) hr_pos.le]
          ring_nf
        have hpos_add : 0 < Metric.hausdorffESemidist (F p x + C p) (C p) := by
          rwa [(hC p).hausdorffESemidist_add_eq]
        have hex_r :
            Metric.hausdorffESemidist (F p u) (C p) + ENNReal.ofReal ((rate - 1) * r) +
                ENNReal.ofReal r ≤
              Metric.hausdorffESemidist (F p x) (C p) + ENNReal.ofReal r := by
          calc
            Metric.hausdorffESemidist (F p u) (C p) + ENNReal.ofReal ((rate - 1) * r) +
                ENNReal.ofReal r
              = Metric.hausdorffESemidist (F p u) (C p) + ENNReal.ofReal (rate * r) := by
                rw [add_assoc, hsplit]
            _ = Metric.hausdorffESemidist (Metric.cthickening (rate * r) (F p u)) (C p) :=
              ((hC p).hausdorffESemidist_cthickening_eq (by positivity) hu_ex_pos).symm
            _ ≤ Metric.hausdorffESemidist (Metric.cthickening r (F p x + C p)) (C p) :=
              Metric.hausdorffESemidist_mono_left hu_inc
            _ = Metric.hausdorffESemidist (F p x + C p) (C p) + ENNReal.ofReal r :=
              (hC p).hausdorffESemidist_cthickening_eq hr_pos.le hpos_add
            _ = Metric.hausdorffESemidist (F p x) (C p) + ENNReal.ofReal r := by
              rw [(hC p).hausdorffESemidist_add_eq]
        exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hex_r
      have hreal_bound :
          γ * Metric.infDist u (R p) + κ * dist x u ≤ (rate - 1) * r := by
        have hinf_u : Metric.infDist u (R p) ≤ dist u x := Metric.infDist_le_dist_of_mem hxR
        have hrate_eq : γ + κ = rate - 1 := by dsimp [γ, κ, rate]; ring
        calc
          γ * Metric.infDist u (R p) + κ * dist x u
            ≤ γ * dist u x + κ * dist u x := by
              rw [dist_comm x u]
              exact add_le_add (mul_le_mul_of_nonneg_left hinf_u hγ_pos.le) le_rfl
          _ = (γ + κ) * dist u x := by ring
          _ = (rate - 1) * dist u x := by rw [hrate_eq]
          _ ≤ (rate - 1) * r :=
            mul_le_mul_of_nonneg_left hu_dist_le (sub_pos.mpr hrate_gt_one).le
      refine ⟨u, hu_ne, ?_⟩
      calc
        ζ u + ENNReal.ofReal (κ * dist x u)
          = Metric.hausdorffESemidist (F p u) (C p) +
              (ENNReal.ofReal (γ * Metric.infDist u (R p)) + ENNReal.ofReal (κ * dist x u)) := by
            dsimp [ζ]; ac_rfl
        _ = Metric.hausdorffESemidist (F p u) (C p) +
              ENNReal.ofReal (γ * Metric.infDist u (R p) + κ * dist x u) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hγ_pos.le Metric.infDist_nonneg)
              (mul_nonneg hκ_pos.le dist_nonneg)]
        _ ≤ Metric.hausdorffESemidist (F p u) (C p) + ENNReal.ofReal ((rate - 1) * r) :=
          add_le_add le_rfl (ENNReal.ofReal_le_ofReal hreal_bound)
        _ ≤ Metric.hausdorffESemidist (F p x) (C p) := hex_step
        _ = ζ x := hζ_eq.symm
    · have hx_notMem_cl : x ∉ closure (R p) := by
        rwa [(hprox p).isClosed.closure_eq]
      have hd_pos : 0 < Metric.infDist x (R p) :=
        (Metric.infDist_pos_iff_notMem_closure (hprox p).nonempty).mp hx_notMem_cl
      let r : ℝ := Metric.infDist x (R p) / 2
      have hr0 : 0 < r := half_pos hd_pos
      have hr_lt : r < Metric.infDist x (R p) := half_lt_self hd_pos
      obtain ⟨u, ⟨hu_ball, hu_ne⟩, hu_inf⟩ :=
        exists_infDist_eq_sub_dist_of_isProximinal (hprox p) hxR hr0 hr_lt
      have hu_dist_le : dist u x ≤ r := Metric.mem_closedBall.mp hu_ball
      have hu_notMem : u ∈ (R p)ᶜ := by
        intro huR
        have hzero : Metric.infDist u (R p) = 0 := Metric.infDist_zero_of_mem huR
        dsimp [r] at hu_dist_le
        linarith
      have hex_lip :
          Metric.hausdorffESemidist (F p u) (C p) ≤
            Metric.hausdorffESemidist (F p x) (C p) + ENNReal.ofReal (ℓ * dist u x) :=
        hausdorffESemidist_le_add_of_isSetLipschitzOnWith (hlip p) (C p) hu_notMem hxR
      have halg :
          ℓ * dist u x + γ * Metric.infDist u (R p) + κ * dist x u =
            γ * Metric.infDist x (R p) := by
        rw [hu_inf, dist_comm x u]
        dsimp [γ, κ]
        ring
      refine ⟨u, hu_ne, ?_⟩
      calc
        ζ u + ENNReal.ofReal (κ * dist x u)
          ≤ (Metric.hausdorffESemidist (F p x) (C p) + ENNReal.ofReal (ℓ * dist u x)) +
              ENNReal.ofReal (γ * Metric.infDist u (R p)) + ENNReal.ofReal (κ * dist x u) :=
            add_le_add (add_le_add hex_lip le_rfl) le_rfl
        _ = Metric.hausdorffESemidist (F p x) (C p) +
              (ENNReal.ofReal (ℓ * dist u x) + ENNReal.ofReal (γ * Metric.infDist u (R p)) +
                ENNReal.ofReal (κ * dist x u)) := by ac_rfl
        _ = Metric.hausdorffESemidist (F p x) (C p) +
              ENNReal.ofReal (ℓ * dist u x + γ * Metric.infDist u (R p) + κ * dist x u) := by
            have hℓ_nn : 0 ≤ ℓ * dist u x := mul_nonneg hlip_nonneg dist_nonneg
            have hγ_nn : 0 ≤ γ * Metric.infDist u (R p) :=
              mul_nonneg hγ_pos.le Metric.infDist_nonneg
            have hκ_nn : 0 ≤ κ * dist x u := mul_nonneg hκ_pos.le dist_nonneg
            rw [← ENNReal.ofReal_add hℓ_nn hγ_nn,
              ← ENNReal.ofReal_add (add_nonneg hℓ_nn hγ_nn) hκ_nn]
        _ = ζ x := by simp [ζ, halg]
  obtain ⟨x_κ, hx_zero, hx_edist⟩ :=
    exists_eq_zero_and_edist_le_of_forall_lt_top hζ_lsc hdom hκ_pos hstep x₀
  have hx_mem : x_κ ∈ csviSol C F R p := (hζ_zero_iff x_κ).mp hx_zero
  refine ⟨⟨x_κ, hx_mem⟩, ?_⟩
  calc
    Metric.infEDist x₀ (csviSol C F R p)
      ≤ edist x₀ x_κ := Metric.infEDist_le_edist_of_mem hx_mem
    _ = edist x_κ x₀ := edist_comm x₀ x_κ
    _ ≤ ζ x₀ / ENNReal.ofReal κ := hx_edist

/-- **Global nonemptiness of constrained solution sets** (`\mathrm{dom}\, \widetilde{\mathcal{S}} =
P`), valid unconditionally even when `constrainedIncreaseConst C F R = ⊤`. -/
theorem nonempty_csviSol {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Metric.IsMengerConvex X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {ℓ : ℝ}
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hC : ∀ p, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) (C p) < ⊤)
    (hinc_gt : 1 < constrainedIncreaseConst C F R)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip_nonneg : 0 ≤ ℓ)
    (hlip_lt : ENNReal.ofReal ℓ < constrainedIncreaseConst C F R - 1)
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (hprox : ∀ p : P, NormedSpace.IsProximinal (R p)) :
    ∀ p : P, (csviSol C F R p).Nonempty := by
  obtain ⟨β, hβ_gt, hβ_le⟩ := csvi_exists_finite_rate_le hinc_gt hlip_lt
  let α : ℝ := ((β - ℓ + 1) / 2 + (β - ℓ)) / 2
  have hα_lb : (β - ℓ + 1) / 2 < α := by dsimp [α]; linarith
  have hα_ub : α < β - ℓ := by dsimp [α]; linarith
  intro p
  obtain ⟨x₀, _⟩ := hfin p
  exact (global_solvability_csvi_of_le hF hC hfin hlip_nonneg hβ_gt hβ_le hlsc hlip hprox
    hα_lb hα_ub x₀ p).1

/-- **Constrained global solvability and `.toReal` error bound** when
`constrainedIncreaseConst C F R ≠ ⊤`. -/
theorem global_solvability_csvi {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Metric.IsMengerConvex X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {ℓ : ℝ}
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hC : ∀ p, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) (C p) < ⊤)
    (hinc_gt : 1 < constrainedIncreaseConst C F R)
    (hinc_top : constrainedIncreaseConst C F R ≠ ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip_nonneg : 0 ≤ ℓ)
    (hlip_lt : ENNReal.ofReal ℓ < constrainedIncreaseConst C F R - 1)
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (hprox : ∀ p : P, NormedSpace.IsProximinal (R p))
    {α : ℝ}
    (halpha_lb : ((constrainedIncreaseConst C F R).toReal - ℓ + 1) / 2 < α)
    (halpha_ub : α < (constrainedIncreaseConst C F R).toReal - ℓ)
    (x₀ : X) (p : P) :
    (csviSol C F R p).Nonempty ∧
      Metric.infEDist x₀ (csviSol C F R p) ≤
        (Metric.hausdorffESemidist (F p x₀) (C p) +
          ENNReal.ofReal
            (((constrainedIncreaseConst C F R).toReal - α) * Metric.infDist x₀ (R p))) /
          ENNReal.ofReal ((constrainedIncreaseConst C F R).toReal - α - ℓ) := by
  set β : ℝ := (constrainedIncreaseConst C F R).toReal
  have hβ_pos : 0 < β := ENNReal.toReal_pos (zero_lt_one.trans hinc_gt).ne' hinc_top
  have h1_lt_β : 1 < β := by
    have hgt : ENNReal.ofReal 1 < ENNReal.ofReal β := by
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hinc_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hβ_pos).mp hgt
  have hc_sub : constrainedIncreaseConst C F R - 1 = ENNReal.ofReal (β - 1) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hinc_top, ← ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_sub β zero_le_one]
  have hℓ_lt_β : ℓ < β - 1 := by
    rw [hc_sub] at hlip_lt
    exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr h1_lt_β)).mp hlip_lt
  have hβ_le : ENNReal.ofReal β ≤ constrainedIncreaseConst C F R :=
    (ENNReal.ofReal_toReal hinc_top).le
  exact global_solvability_csvi_of_le hF hC hfin hlip_nonneg hℓ_lt_β hβ_le hlsc hlip hprox
    halpha_lb halpha_ub x₀ p

/-- Real-valued `Metric.infDist` counterpart of `global_solvability_csvi` at any initial point `x₀`
with finite excess `Metric.hausdorffESemidist (F p x₀) (C p) ≠ ⊤`. -/
theorem infDist_csviSol_le_of_ne_top {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Metric.IsMengerConvex X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {ℓ : ℝ}
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hC : ∀ p, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) (C p) < ⊤)
    (hinc_gt : 1 < constrainedIncreaseConst C F R)
    (hinc_top : constrainedIncreaseConst C F R ≠ ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip_nonneg : 0 ≤ ℓ)
    (hlip_lt : ENNReal.ofReal ℓ < constrainedIncreaseConst C F R - 1)
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (hprox : ∀ p : P, NormedSpace.IsProximinal (R p))
    {α : ℝ}
    (halpha_lb : ((constrainedIncreaseConst C F R).toReal - ℓ + 1) / 2 < α)
    (halpha_ub : α < (constrainedIncreaseConst C F R).toReal - ℓ)
    {x₀ : X} {p : P} (hex₀ : Metric.hausdorffESemidist (F p x₀) (C p) ≠ ⊤) :
    (csviSol C F R p).Nonempty ∧
      Metric.infDist x₀ (csviSol C F R p) ≤
        ((Metric.hausdorffESemidist (F p x₀) (C p)).toReal +
          ((constrainedIncreaseConst C F R).toReal - α) * Metric.infDist x₀ (R p)) /
          ((constrainedIncreaseConst C F R).toReal - α - ℓ) := by
  obtain ⟨hne, hedist⟩ := global_solvability_csvi hF hC hfin hinc_gt hinc_top hlsc hlip_nonneg
    hlip_lt hlip hprox halpha_lb halpha_ub x₀ p
  refine ⟨hne, ?_⟩
  set β : ℝ := (constrainedIncreaseConst C F R).toReal
  have hκ_pos : 0 < β - α - ℓ := by linarith
  have hγ_pos : 0 < β - α := by linarith
  have hnum_nn :
      0 ≤ (Metric.hausdorffESemidist (F p x₀) (C p)).toReal + (β - α) * Metric.infDist x₀ (R p) :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg hγ_pos.le Metric.infDist_nonneg)
  have hrhs_eq :
      (Metric.hausdorffESemidist (F p x₀) (C p) +
          ENNReal.ofReal ((β - α) * Metric.infDist x₀ (R p))) /
          ENNReal.ofReal (β - α - ℓ) =
        ENNReal.ofReal
          (((Metric.hausdorffESemidist (F p x₀) (C p)).toReal +
            (β - α) * Metric.infDist x₀ (R p)) / (β - α - ℓ)) := by
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal hex₀,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hγ_pos.le Metric.infDist_nonneg),
        ← ENNReal.ofReal_div_of_pos hκ_pos]
  rw [hrhs_eq] at hedist
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hedist
  rwa [ENNReal.toReal_ofReal (div_nonneg hnum_nn hκ_pos.le), ← Metric.infDist] at htoReal

/-- Feasible-point specialization of `global_solvability_csvi`: whenever `x₀ ∈ R p`, the distance
term `Metric.infDist x₀ (R p)` vanishes and the error bound simplifies to
`Metric.hausdorffESemidist (F p x₀) (C p) /
ENNReal.ofReal ((constrainedIncreaseConst C F R).toReal - α - ℓ)`. -/
theorem infEDist_csviSol_le_of_mem_constraint {P X Y : Type*} [MetricSpace X] [CompleteSpace X]
    [Metric.IsMengerConvex X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {ℓ : ℝ}
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hC : ∀ p, IsProperNontrivialCone (C p))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) (C p) < ⊤)
    (hinc_gt : 1 < constrainedIncreaseConst C F R)
    (hinc_top : constrainedIncreaseConst C F R ≠ ⊤)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip_nonneg : 0 ≤ ℓ)
    (hlip_lt : ENNReal.ofReal ℓ < constrainedIncreaseConst C F R - 1)
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (hprox : ∀ p : P, NormedSpace.IsProximinal (R p))
    {α : ℝ}
    (halpha_lb : ((constrainedIncreaseConst C F R).toReal - ℓ + 1) / 2 < α)
    (halpha_ub : α < (constrainedIncreaseConst C F R).toReal - ℓ)
    {x₀ : X} {p : P} (hx₀ : x₀ ∈ R p) :
    Metric.infEDist x₀ (csviSol C F R p) ≤
      Metric.hausdorffESemidist (F p x₀) (C p) /
        ENNReal.ofReal ((constrainedIncreaseConst C F R).toReal - α - ℓ) := by
  have h := (global_solvability_csvi hF hC hfin hinc_gt hinc_top hlsc hlip_nonneg hlip_lt hlip
    hprox halpha_lb halpha_ub x₀ p).2
  simpa [Metric.infDist_zero_of_mem hx₀] using h

end ConstrainedGlobalSolvability

/-! ### 4. Constrained Global Implicit Function Theorem -/

section ConstrainedGlobalImplicitFunction

/-- Closedness of the constrained solution set `csviSol C F R p` when `C p` and `R p` are closed
and `F p` is lower hemicontinuous. -/
theorem isClosed_csviSol {P X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {p : P}
    (hC : IsClosed (C p)) (hlsc : LowerHemicontinuous (F p)) (hR : IsClosed (R p)) :
    IsClosed (csviSol C F R p) := by
  have heq :
      csviSol C F R p = R p ∩ (fun x ↦ Metric.hausdorffESemidist (F p x) (C p)) ⁻¹' Iic 0 := by
    ext x
    simp only [mem_csviSol_iff, mem_inter_iff, mem_preimage, mem_Iic, nonpos_iff_eq_zero,
      hC.hausdorffESemidist_eq_zero_iff]
  rw [heq]
  exact hR.inter
    ((LowerHemicontinuous.lowerSemicontinuous_hausdorffESemidist hlsc (C p)).isClosed_preimage 0)

/-- Convexity of the constrained solution set `csviSol C F R p` when `C p` is a proper nontrivial
cone, `F p` is `(C p)`-concave, and `R p` is convex. -/
theorem convex_csviSol {P X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set Y} {F : P → X → Set Y} {R : P → Set X} {p : P}
    (hC : IsProperNontrivialCone (C p)) (hconc : IsConeConcave (C p) (F p))
    (hR : Convex ℝ (R p)) :
    Convex ℝ (csviSol C F R p) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_csviSol_iff] at hx₁ hx₂ ⊢
  refine ⟨hR hx₁.1 hx₂.1 ha hb hab, ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have ha_le : a ≤ 1 := by linarith
  rw [hb_eq]
  intro y hy
  have hy_mem := isConeConcave_iff.mp hconc x₁ x₂ a ha ha_le hy
  rcases hy_mem with ⟨_, ⟨_, ⟨y₁, hy₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩, c, hc, rfl⟩
  have hy₁C : a • y₁ ∈ C p := hC.smul_mem (hx₁.2 hy₁) ha
  have hy₂C : (1 - a) • y₂ ∈ C p := hC.smul_mem (hx₂.2 hy₂) (hb_eq ▸ hb)
  exact hC.add_mem (hC.add_mem hy₁C hy₂C) hc

/-- Lower hemicontinuity of the constrained solution mapping `p ↦ csviSol (fun _ ↦ C) F R p` for a
constant proper nontrivial cone `C`, valid even when `constrainedIncreaseConst (fun _ ↦ C) F R = ⊤`.
-/
theorem lowerHemicontinuous_csviSol {P X Y : Type*} [TopologicalSpace P]
    [MetricSpace X] [CompleteSpace X] [Metric.IsMengerConvex X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} {F : P → X → Set Y} {R : P → Set X} {ℓ : ℝ}
    (hC : IsProperNontrivialCone C)
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) C < ⊤)
    (hinc_gt : 1 < constrainedIncreaseConst (fun _ ↦ C) F R)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip_nonneg : 0 ≤ ℓ)
    (hlip_lt : ENNReal.ofReal ℓ < constrainedIncreaseConst (fun _ ↦ C) F R - 1)
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (husc : ∀ x : X, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x))
    (hR_lsc : LowerHemicontinuous R)
    (hR_prox : ∀ p : P, NormedSpace.IsProximinal (R p)) :
    LowerHemicontinuous (csviSol (fun _ ↦ C) F R) := by
  obtain ⟨β, hβ_gt, hβ_le⟩ := csvi_exists_finite_rate_le hinc_gt hlip_lt
  let α : ℝ := ((β - ℓ + 1) / 2 + (β - ℓ)) / 2
  have hα_lb : (β - ℓ + 1) / 2 < α := by dsimp [α]; linarith
  have hα_ub : α < β - ℓ := by dsimp [α]; linarith
  set γ : ℝ := β - α
  set κ : ℝ := β - α - ℓ
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  intro p₀
  change LowerHemicontinuousAt (csviSol (fun _ ↦ C) F R) p₀
  rw [lowerHemicontinuousAt_iff]
  intro A hA ⟨x₀, hx₀_sol, hx₀_A⟩
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hA x₀ hx₀_A
  rw [mem_csviSol_iff] at hx₀_sol
  have hex_p₀ : Metric.hausdorffESemidist (F p₀ x₀) C = 0 :=
    hC.isClosed.hausdorffESemidist_eq_zero_iff.mpr hx₀_sol.2
  have hd_p₀ : Metric.infDist x₀ (R p₀) = 0 := Metric.infDist_zero_of_mem hx₀_sol.1
  have husc_ex : UpperSemicontinuousAt (fun p ↦ Metric.hausdorffESemidist (F p x₀) C) p₀ :=
    upperSemicontinuousAt_hausdorffESemidist hC (husc x₀ p₀)
  have husc_dist : UpperSemicontinuousAt (fun p ↦ Metric.infDist x₀ (R p)) p₀ :=
    upperSemicontinuousAt_infDist_of_lowerHemicontinuousAt (hR_lsc p₀) (hR_prox p₀).nonempty x₀
  have hquarter_pos : 0 < κ * r₀ / 4 := by positivity
  have hex_lt : Metric.hausdorffESemidist (F p₀ x₀) C < ENNReal.ofReal (κ * r₀ / 4) := by
    rw [hex_p₀]
    exact ENNReal.ofReal_pos.mpr hquarter_pos
  have hd_lt : Metric.infDist x₀ (R p₀) < (κ * r₀ / 4) / γ := by
    rw [hd_p₀]
    exact div_pos hquarter_pos hγ_pos
  filter_upwards [upperSemicontinuousAt_iff.mp husc_ex _ hex_lt,
    upperSemicontinuousAt_iff.mp husc_dist _ hd_lt] with p hp_ex hp_d
  have hγd_le : γ * Metric.infDist x₀ (R p) ≤ κ * r₀ / 4 := by
    have hmul := mul_lt_mul_of_pos_left hp_d hγ_pos
    rw [mul_div_cancel₀ _ hγ_pos.ne'] at hmul
    exact hmul.le
  have hnum_le :
      Metric.hausdorffESemidist (F p x₀) C + ENNReal.ofReal (γ * Metric.infDist x₀ (R p)) ≤
        ENNReal.ofReal (κ * (r₀ / 2)) := by
    calc
      Metric.hausdorffESemidist (F p x₀) C + ENNReal.ofReal (γ * Metric.infDist x₀ (R p))
        ≤ ENNReal.ofReal (κ * r₀ / 4) + ENNReal.ofReal (κ * r₀ / 4) :=
          add_le_add hp_ex.le (ENNReal.ofReal_le_ofReal hγd_le)
      _ = ENNReal.ofReal (κ * r₀ / 4 + κ * r₀ / 4) :=
          (ENNReal.ofReal_add hquarter_pos.le hquarter_pos.le).symm
      _ = ENNReal.ofReal (κ * (r₀ / 2)) := by ring_nf
  have herr := (global_solvability_csvi_of_le hF (fun _ ↦ hC) hfin hlip_nonneg hβ_gt hβ_le hlsc
    hlip hR_prox hα_lb hα_ub x₀ p).2
  have hinf_lt : Metric.infEDist x₀ (csviSol (fun _ ↦ C) F R p) < ENNReal.ofReal r₀ := by
    calc
      Metric.infEDist x₀ (csviSol (fun _ ↦ C) F R p)
        ≤ (Metric.hausdorffESemidist (F p x₀) C + ENNReal.ofReal (γ * Metric.infDist x₀ (R p))) /
            ENNReal.ofReal κ := herr
      _ ≤ ENNReal.ofReal (κ * (r₀ / 2)) / ENNReal.ofReal κ :=
          ENNReal.div_le_div_right hnum_le (ENNReal.ofReal κ)
      _ = ENNReal.ofReal ((κ * (r₀ / 2)) / κ) := (ENNReal.ofReal_div_of_pos hκ_pos).symm
      _ = ENNReal.ofReal (r₀ / 2) := by rw [mul_div_cancel_left₀ _ hκ_pos.ne']
      _ < ENNReal.ofReal r₀ :=
          (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr (half_lt_self hr₀_pos)
  obtain ⟨x, hx_sol, hx_edist⟩ := Metric.infEDist_lt_iff.mp hinf_lt
  rw [edist_dist] at hx_edist
  have hx_dist : dist x x₀ < r₀ := by
    rw [dist_comm]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mp hx_edist
  exact ⟨x, hx_sol, hr₀_sub (Metric.mem_ball.mpr hx_dist)⟩

/-- **Constrained global implicit function theorem**:
let `P` be a paracompact `R₁` topological space, `X` be a real Banach space, `Y` be a real normed
space, and `C ⊆ Y` be a proper nontrivial closed convex cone. Suppose `F : P → X → Set Y` has
nonempty closed values, admits a point of finite excess beyond `C` for every `p`, satisfies
`1 < constrainedIncreaseConst (fun _ ↦ C) F R`, is lower hemicontinuous on `X` and Hausdorff
`ℓ`-Lipschitz on `(R p)ᶜ` with `0 ≤ ℓ` and
`ENNReal.ofReal ℓ < constrainedIncreaseConst (fun _ ↦ C) F R - 1`, is `C`-concave in `x`, and is
Hausdorff `C`-upper semicontinuous in `p`, while `R : P → Set X` is lower hemicontinuous with
proximinal convex values. Then `csviSol (fun _ ↦ C) F R p` is nonempty for every `p : P` and admits
a global continuous selection `s : P → X`. -/
theorem exists_continuous_selection_csvi {P X Y : Type*}
    [TopologicalSpace P] [ParacompactSpace P] [R1Space P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : Set Y} {F : P → X → Set Y} {R : P → Set X} {ℓ : ℝ}
    (hC : IsProperNontrivialCone C)
    (hF : ∀ p x, (F p x).Nonempty ∧ IsClosed (F p x))
    (hfin : ∀ p : P, ∃ x₁ : X, Metric.hausdorffESemidist (F p x₁) C < ⊤)
    (hinc_gt : 1 < constrainedIncreaseConst (fun _ ↦ C) F R)
    (hlsc : ∀ p : P, LowerHemicontinuous (F p))
    (hlip_nonneg : 0 ≤ ℓ)
    (hlip_lt : ENNReal.ofReal ℓ < constrainedIncreaseConst (fun _ ↦ C) F R - 1)
    (hlip : ∀ p : P, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ)
    (hconc : ∀ p : P, IsConeConcave C (F p))
    (husc : ∀ x : X, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x))
    (hR_lsc : LowerHemicontinuous R)
    (hR_prox : ∀ p : P, NormedSpace.IsProximinal (R p))
    (hR_conv : ∀ p : P, Convex ℝ (R p)) :
    (∀ p : P, (csviSol (fun _ ↦ C) F R p).Nonempty) ∧
      ∃ s : P → X, Continuous s ∧ ∀ p : P, s p ∈ csviSol (fun _ ↦ C) F R p := by
  have hne : ∀ p : P, (csviSol (fun _ ↦ C) F R p).Nonempty :=
    nonempty_csviSol hF (fun _ ↦ hC) hfin hinc_gt hlsc hlip_nonneg hlip_lt hlip hR_prox
  have hsol_lsc : LowerHemicontinuous (csviSol (fun _ ↦ C) F R) :=
    lowerHemicontinuous_csviSol hC hF hfin hinc_gt hlsc hlip_nonneg hlip_lt hlip husc hR_lsc
      hR_prox
  have hsol_conv : ∀ p : P, Convex ℝ (csviSol (fun _ ↦ C) F R p) :=
    fun p ↦ convex_csviSol hC (hconc p) (hR_conv p)
  have hsol_closed : ∀ p : P, IsClosed (csviSol (fun _ ↦ C) F R p) :=
    fun p ↦ isClosed_csviSol hC.isClosed (hlsc p) (hR_prox p).isClosed
  exact ⟨hne, hsol_lsc.exists_continuous_selection hne hsol_conv hsol_closed⟩

end ConstrainedGlobalImplicitFunction

/-! ### 5. Non-`R₁` Paracompact Separation Counterexample and Moving-Constraint Witness -/

section CounterexampleAndWitness

/-- `Set.Ici (0 : ℝ)` is a proper nontrivial closed convex cone in `ℝ`. -/
private theorem csvi_isProperNontrivialCone_Ici_zero :
    IsProperNontrivialCone (Ici (0 : ℝ)) := by
  rw [isProperNontrivialCone_iff]
  refine ⟨isClosed_Ici, convex_Ici 0, le_rfl, ?_, ⟨1, zero_le_one, one_ne_zero⟩,
    ⟨-1, by simp⟩⟩
  intro c hc t ht
  exact mul_nonneg ht hc

/-- Any continuous single-valued map `g : X → Y` induces a lower hemicontinuous singleton-valued
multifunction `x ↦ {g x}`. -/
private theorem csvi_lowerHemicontinuous_singleton {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {g : X → Y} (hg : Continuous g) :
    LowerHemicontinuous (fun x ↦ ({g x} : Set Y)) := by
  intro x₀
  change LowerHemicontinuousAt (fun x ↦ ({g x} : Set Y)) x₀
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨_, rfl, hgU⟩
  filter_upwards [hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hgU)] with x hx
  exact ⟨g x, rfl, hx⟩

/-- Any concave real-valued function `g : X → ℝ` induces an `Ici 0`-concave singleton-valued
multifunction `x ↦ {g x}`. -/
private theorem csvi_isConeConcave_singleton_of_concaveOn {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {g : X → ℝ} (hg : ConcaveOn ℝ univ g) :
    IsConeConcave (Ici (0 : ℝ)) (fun x ↦ ({g x} : Set ℝ)) := by
  rw [isConeConcave_iff]
  intro x₁ x₂ t ht0 ht1 _ rfl
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hineq : t • g x₁ + (1 - t) • g x₂ ≤ g (t • x₁ + (1 - t) • x₂) :=
    hg.2 (mem_univ x₁) (mem_univ x₂) ht0 h1t (add_sub_cancel t 1)
  refine ⟨t • g x₁ + (1 - t) • g x₂, ⟨t • g x₁, ⟨g x₁, rfl, rfl⟩, (1 - t) • g x₂,
    ⟨g x₂, rfl, rfl⟩, rfl⟩, g (t • x₁ + (1 - t) • x₂) - (t • g x₁ + (1 - t) • g x₂), ?_,
    add_sub_cancel _ _⟩
  exact sub_nonneg.mpr hineq

/-- Pointwise minimum of two affine functions on `ℝ` is concave on `Set.univ`. -/
private theorem csvi_concaveOn_min_affine (a₁ b₁ a₂ b₂ : ℝ) :
    ConcaveOn ℝ univ (fun x : ℝ ↦ min (a₁ * x + b₁) (a₂ * x + b₂)) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, le_min_iff]
  have h1 : a₁ * (u * x + v * y) + b₁ = u * (a₁ * x + b₁) + v * (a₁ * y + b₁) := by
    calc
      a₁ * (u * x + v * y) + b₁ = a₁ * (u * x + v * y) + (u + v) * b₁ := by rw [huv, one_mul]
      _ = u * (a₁ * x + b₁) + v * (a₁ * y + b₁) := by ring
  have h2 : a₂ * (u * x + v * y) + b₂ = u * (a₂ * x + b₂) + v * (a₂ * y + b₂) := by
    calc
      a₂ * (u * x + v * y) + b₂ = a₂ * (u * x + v * y) + (u + v) * b₂ := by rw [huv, one_mul]
      _ = u * (a₂ * x + b₂) + v * (a₂ * y + b₂) := by ring
  constructor
  · rw [h1]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
  · rw [h2]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)

/-- Any continuous single-valued map `h : P → Y` induces a Hausdorff `C`-upper semicontinuous
singleton-valued multifunction whenever `(0 : Y) ∈ C`. -/
private theorem csvi_isHausdorffConeUpperSemicontinuous_singleton {P Y : Type*}
    [TopologicalSpace P] [PseudoMetricSpace Y] [AddMonoid Y] {C : Set Y} (h0 : (0 : Y) ∈ C)
    {h : P → Y} (hh : Continuous h) :
    IsHausdorffConeUpperSemicontinuous C (fun p ↦ ({h p} : Set Y)) := by
  rw [isHausdorffConeUpperSemicontinuous_iff]
  intro p₀
  rw [isHausdorffConeUpperSemicontinuousAt_iff]
  intro ε hε
  have hmem0 : h p₀ ∈ ({h p₀} : Set Y) + C := ⟨h p₀, rfl, 0, h0, add_zero (h p₀)⟩
  have hnhds := hh.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (h p₀) hε)
  filter_upwards [hnhds] with p hp _ rfl
  exact Metric.mem_cthickening_of_dist_le (h p) (h p₀) ε _ hmem0 (Metric.mem_ball.mp hp).le

/-- Helper for scalar enlargements on `ℝ`: if `(w₀ - r : ℝ) ≤ y`, then `y` belongs to
`Metric.cthickening r ({w₀} + Set.Ici 0)`. -/
private theorem csvi_mem_cthickening_singleton_add_Ici_zero {w₀ r y : ℝ} (hr : 0 ≤ r)
    (hy : w₀ - r ≤ y) :
    y ∈ Metric.cthickening r (({w₀} : Set ℝ) + Ici (0 : ℝ)) := by
  let c : ℝ := max 0 (y - w₀)
  have hc_mem : w₀ + c ∈ ({w₀} : Set ℝ) + Ici (0 : ℝ) :=
    ⟨w₀, rfl, c, le_max_left 0 (y - w₀), rfl⟩
  refine Metric.mem_cthickening_of_dist_le y (w₀ + c) r _ hc_mem ?_
  rw [Real.dist_eq]
  rcases le_total w₀ y with hle | hge
  · have hc_eq : c = y - w₀ := max_eq_right (sub_nonneg.mpr hle)
    rw [hc_eq, add_sub_cancel, sub_self, abs_zero]
    exact hr
  · have hc_eq : c = 0 := max_eq_left (sub_nonpos.mpr hge)
    rw [hc_eq, add_zero, abs_of_nonpos (sub_nonpos.mpr hge)]
    linarith

/-- Three-point finite parameter space `{left, right, apex}` used to demonstrate that `[R1Space P]`
cannot be dropped from `exists_continuous_selection_csvi`. -/
inductive ConstrainedForkP
  /-- Left branch point. -/
  | left
  /-- Right branch point. -/
  | right
  /-- Dense open apex point contained in every nonempty open set. -/
  | apex
  deriving DecidableEq

/-- Explicit finite enumeration of `ConstrainedForkP`. -/
instance instFintypeConstrainedForkP : Fintype ConstrainedForkP where
  elems := {.left, .right, .apex}
  complete p := by cases p <;> simp

/-- Topology on `ConstrainedForkP` whose open sets are precisely `∅`, `{.apex}`, `{.left, .apex}`,
`{.right, .apex}`, and `Set.univ` (equivalently, sets `U` satisfying `∀ p ∈ U, .apex ∈ U`). -/
instance instTopologicalSpaceConstrainedForkP : TopologicalSpace ConstrainedForkP where
  IsOpen U := ∀ p ∈ U, ConstrainedForkP.apex ∈ U
  isOpen_univ _ _ := mem_univ _
  isOpen_inter _ _ hs ht p hp := ⟨hs p hp.1, ht p hp.2⟩
  isOpen_sUnion _ hS p := fun ⟨t, htS, hpt⟩ ↦ ⟨t, htS, hS t htS p hpt⟩

/-- Explicit description of open sets in `ConstrainedForkP`: a subset `U` is open if and only if it
is one of `∅`, `{.apex}`, `{.left, .apex}`, `{.right, .apex}`, or `Set.univ`. -/
theorem isOpen_constrainedForkP_iff (U : Set ConstrainedForkP) :
    IsOpen U ↔
      U = ∅ ∨ U = {.apex} ∨ U = {.left, .apex} ∨ U = {.right, .apex} ∨ U = univ := by
  change (∀ p ∈ U, ConstrainedForkP.apex ∈ U) ↔ _
  constructor
  · intro h
    by_cases ha : ConstrainedForkP.apex ∈ U
    · by_cases hl : ConstrainedForkP.left ∈ U <;> by_cases hr : ConstrainedForkP.right ∈ U
      · right; right; right; right
        ext p; cases p <;> simp [hl, hr, ha]
      · right; right; left
        ext p; cases p <;> simp [hl, hr, ha]
      · right; right; right; left
        ext p; cases p <;> simp [hl, hr, ha]
      · right; left
        ext p; cases p <;> simp [hl, hr, ha]
    · left
      ext p
      exact ⟨fun hp ↦ absurd (h p hp) ha, False.elim⟩
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

/-- `ConstrainedForkP` is finite and therefore compact. -/
instance instCompactSpaceConstrainedForkP : CompactSpace ConstrainedForkP :=
  ⟨finite_univ.isCompact⟩

/-- `ConstrainedForkP` is paracompact under the cover-refinement definition (`ParacompactSpace`). -/
instance instParacompactSpaceConstrainedForkP : ParacompactSpace ConstrainedForkP :=
  inferInstance

/-- `ConstrainedForkP` is not an `R₁` space: `.left` neither specializes to `.apex` nor admits a
neighborhood disjoint from `𝓝 .apex`. -/
theorem not_r1Space_constrainedForkP : ¬ R1Space ConstrainedForkP := by
  intro hR1
  rcases hR1.specializes_or_disjoint_nhds .left .apex with hspec | hdisj
  · have hopen_apex : IsOpen ({ConstrainedForkP.apex} : Set ConstrainedForkP) :=
      (isOpen_constrainedForkP_iff _).mpr (Or.inr (Or.inl rfl))
    have hmem := hspec.mem_open hopen_apex (mem_singleton _)
    simp at hmem
  · rw [Filter.disjoint_iff] at hdisj
    obtain ⟨U, hU, V, hV, hUV⟩ := hdisj
    obtain ⟨W, hWU, hW_open, hlW⟩ := mem_nhds_iff.mp hU
    have hapex_U : ConstrainedForkP.apex ∈ U := hWU (hW_open .left hlW)
    have hapex_V : ConstrainedForkP.apex ∈ V := mem_of_mem_nhds hV
    exact Set.disjoint_left.mp hUV hapex_U hapex_V

/-- **Counterexample on a non-`R₁` paracompact parameter space**:
on `P = ConstrainedForkP`, `X = Y = ℝ`, `C = Set.Ici (0 : ℝ)`, `R _ = Set.univ`, and `ℓ = 1`
(`0 < ℓ`), the multifunction `F` defined by `F .left x = {min (2 * (x - 1)) 0}`,
`F .right x = {min (2 * (-x - 1)) 0}`, and `F .apex x = {0}` satisfies `ParacompactSpace P`,
`¬ R1Space P`, and every standing and local hypothesis of `exists_continuous_selection_csvi`
(with `3 ≤ constrainedIncreaseConst (fun _ ↦ C) F R` and `0 < ℓ = 1 < 3 - 1`), yet admits no
continuous selection `s : ConstrainedForkP → ℝ` with `∀ p, s p ∈ csviSol (fun _ ↦ C) F R p`. -/
theorem exists_nonR1_paracompact_counterexample_csvi :
    let C : Set ℝ := Ici (0 : ℝ)
    let R : ConstrainedForkP → Set ℝ := fun _ ↦ univ
    let F : ConstrainedForkP → ℝ → Set ℝ := fun p x ↦
      match p with
      | .left => {min (2 * (x - 1)) 0}
      | .right => {min (2 * (-x - 1)) 0}
      | .apex => {0}
    let ℓ : ℝ := 1
    ParacompactSpace ConstrainedForkP ∧
      ¬ R1Space ConstrainedForkP ∧
      IsProperNontrivialCone C ∧
      (∀ p x, (F p x).Nonempty ∧ IsClosed (F p x)) ∧
      (∀ p, ∃ x₁ : ℝ, Metric.hausdorffESemidist (F p x₁) C < ⊤) ∧
      (3 : ℝ≥0∞) ≤ constrainedIncreaseConst (fun _ ↦ C) F R ∧
      1 < constrainedIncreaseConst (fun _ ↦ C) F R ∧
      (∀ p, LowerHemicontinuous (F p)) ∧
      0 < ℓ ∧
      ENNReal.ofReal ℓ < constrainedIncreaseConst (fun _ ↦ C) F R - 1 ∧
      (∀ p, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ) ∧
      (∀ p, IsConeConcave C (F p)) ∧
      (∀ x : ℝ, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x)) ∧
      LowerHemicontinuous R ∧
      (∀ p, NormedSpace.IsProximinal (R p)) ∧
      (∀ p, Convex ℝ (R p)) ∧
      ¬ ∃ s : ConstrainedForkP → ℝ, Continuous s ∧ ∀ p, s p ∈ csviSol (fun _ ↦ C) F R p := by
  dsimp only
  let C : Set ℝ := Ici (0 : ℝ)
  let R : ConstrainedForkP → Set ℝ := fun _ ↦ univ
  let F : ConstrainedForkP → ℝ → Set ℝ := fun p x ↦
    match p with
    | .left => {min (2 * (x - 1)) 0}
    | .right => {min (2 * (-x - 1)) 0}
    | .apex => {0}
  have hinc3 : (3 : ℝ≥0∞) ≤ constrainedIncreaseConst (fun _ ↦ C) F R := by
    refine le_iInf fun p ↦ le_iInf fun x ↦ le_iInf fun hnot ↦ le_iInf fun _ ↦ ?_
    have heq3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [heq3]
    cases p with
    | left =>
      have hx_lt : x < 1 := by
        by_contra! hge
        apply hnot
        rintro _ rfl
        simp [C, le_min_iff]
        linarith
      refine le_exactConeIncreaseBound_of_isConeIncreasingWithAt (δ := 1 - x) ?_
      rw [isConeIncreasingWithAt_iff]
      refine ⟨by norm_num, sub_pos.mpr hx_lt, fun r hr0 hrδ ↦ ?_⟩
      refine ⟨x + r, ?_, ?_⟩
      · rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr0]
      · intro y hy
        have hu_le : x + r ≤ 1 := by linarith
        have hFu : F .left (x + r) = {2 * (x - 1) + 2 * r} := by
          dsimp [F]
          rw [min_eq_left (by linarith)]
          ring_nf
        have hFx : F .left x = {2 * (x - 1)} := by
          dsimp [F]
          rw [min_eq_left (by linarith)]
        rw [hFu, Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall,
          Real.dist_eq] at hy
        rw [hFx]
        have hy_ge : 2 * (x - 1) - r ≤ y := by linarith [neg_le_of_abs_le hy]
        exact csvi_mem_cthickening_singleton_add_Ici_zero hr0.le hy_ge
    | right =>
      have hx_gt : -1 < x := by
        by_contra! hle
        apply hnot
        rintro _ rfl
        simp [C, le_min_iff]
        linarith
      refine le_exactConeIncreaseBound_of_isConeIncreasingWithAt (δ := x + 1) ?_
      rw [isConeIncreasingWithAt_iff]
      refine ⟨by norm_num, by linarith, fun r hr0 hrδ ↦ ?_⟩
      refine ⟨x - r, ?_, ?_⟩
      · rw [Metric.mem_closedBall, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hr0]
      · intro y hy
        have hu_ge : -1 ≤ x - r := by linarith
        have hFu : F .right (x - r) = {2 * (-x - 1) + 2 * r} := by
          dsimp [F]
          rw [min_eq_left (by linarith)]
          ring_nf
        have hFx : F .right x = {2 * (-x - 1)} := by
          dsimp [F]
          rw [min_eq_left (by linarith)]
        rw [hFu, Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall,
          Real.dist_eq] at hy
        rw [hFx]
        have hy_ge : 2 * (-x - 1) - r ≤ y := by linarith [neg_le_of_abs_le hy]
        exact csvi_mem_cthickening_singleton_add_Ici_zero hr0.le hy_ge
    | apex =>
      exact absurd (fun _ hy ↦ by rw [mem_singleton_iff.mp hy]; exact le_rfl) hnot
  have h1_lt_inc : 1 < constrainedIncreaseConst (fun _ ↦ C) F R :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 3) hinc3
  have hℓ_lt_inc : ENNReal.ofReal 1 < constrainedIncreaseConst (fun _ ↦ C) F R - 1 := by
    rw [ENNReal.ofReal_one]
    have h3_sub : (3 : ℝ≥0∞) - 1 = 2 :=
      ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
    have h2 : (2 : ℝ≥0∞) ≤ constrainedIncreaseConst (fun _ ↦ C) F R - 1 :=
      h3_sub ▸ tsub_le_tsub_right hinc3 1
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) h2
  refine ⟨inferInstance, not_r1Space_constrainedForkP, csvi_isProperNontrivialCone_Ici_zero,
    ?_, ?_, hinc3, h1_lt_inc, ?_, zero_lt_one, hℓ_lt_inc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    cases p <;> exact ⟨singleton_nonempty _, isClosed_singleton⟩
  · intro p
    have hC_ne : C.Nonempty := ⟨0, le_rfl⟩
    refine ⟨0, ?_⟩
    cases p <;>
      exact (Metric.hausdorffESemidist_singleton_left _ C).trans_lt
        (Metric.infEDist_ne_top hC_ne).lt_top
  · intro p
    cases p
    · exact csvi_lowerHemicontinuous_singleton (by fun_prop)
    · exact csvi_lowerHemicontinuous_singleton (by fun_prop)
    · exact csvi_lowerHemicontinuous_singleton continuous_const
  · intro p
    rw [isSetLipschitzOnWith_iff]
    exact ⟨zero_le_one, fun _ hx _ _ ↦ False.elim (by simp at hx)⟩
  · intro p
    cases p
    · have hconc1 : ConcaveOn ℝ univ (fun x : ℝ ↦ min (2 * (x - 1)) 0) := by
        have heq : (fun x : ℝ ↦ min (2 * (x - 1)) 0) =
            (fun x : ℝ ↦ min (2 * x + (-2)) (0 * x + 0)) := by
          ext x; ring_nf
        rw [heq]
        exact csvi_concaveOn_min_affine 2 (-2) 0 0
      exact csvi_isConeConcave_singleton_of_concaveOn hconc1
    · have hconc2 : ConcaveOn ℝ univ (fun x : ℝ ↦ min (2 * (-x - 1)) 0) := by
        have heq : (fun x : ℝ ↦ min (2 * (-x - 1)) 0) =
            (fun x : ℝ ↦ min ((-2) * x + (-2)) (0 * x + 0)) := by
          ext x; ring_nf
        rw [heq]
        exact csvi_concaveOn_min_affine (-2) (-2) 0 0
      exact csvi_isConeConcave_singleton_of_concaveOn hconc2
    · exact csvi_isConeConcave_singleton_of_concaveOn (concaveOn_const 0 convex_univ)
  · intro x
    rw [isHausdorffConeUpperSemicontinuous_iff]
    intro p₀
    rw [isHausdorffConeUpperSemicontinuousAt_iff]
    intro ε _
    cases p₀ with
    | left =>
      have hopen :
          IsOpen ({ConstrainedForkP.left, ConstrainedForkP.apex} : Set ConstrainedForkP) :=
        (isOpen_constrainedForkP_iff _).mpr (Or.inr (Or.inr (Or.inl rfl)))
      filter_upwards [hopen.mem_nhds (by simp)] with p hp y hy
      rcases hp with rfl | hp_apex
      · refine Metric.self_subset_cthickening _ ⟨y, hy, 0, le_rfl, add_zero y⟩
      · rw [mem_singleton_iff.mp hp_apex] at hy
        rw [mem_singleton_iff.mp hy]
        refine Metric.self_subset_cthickening _ ?_
        exact ⟨min (2 * (x - 1)) 0, rfl, -min (2 * (x - 1)) 0,
          neg_nonneg.mpr (min_le_right _ _), add_neg_cancel _⟩
    | right =>
      have hopen :
          IsOpen ({ConstrainedForkP.right, ConstrainedForkP.apex} : Set ConstrainedForkP) :=
        (isOpen_constrainedForkP_iff _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      filter_upwards [hopen.mem_nhds (by simp)] with p hp y hy
      rcases hp with rfl | hp_apex
      · refine Metric.self_subset_cthickening _ ⟨y, hy, 0, le_rfl, add_zero y⟩
      · rw [mem_singleton_iff.mp hp_apex] at hy
        rw [mem_singleton_iff.mp hy]
        refine Metric.self_subset_cthickening _ ?_
        exact ⟨min (2 * (-x - 1)) 0, rfl, -min (2 * (-x - 1)) 0,
          neg_nonneg.mpr (min_le_right _ _), add_neg_cancel _⟩
    | apex =>
      have hopen : IsOpen ({ConstrainedForkP.apex} : Set ConstrainedForkP) :=
        (isOpen_constrainedForkP_iff _).mpr (Or.inr (Or.inl rfl))
      filter_upwards [hopen.mem_nhds (mem_singleton _)] with p hp y hy
      rw [mem_singleton_iff.mp hp] at hy
      exact Metric.self_subset_cthickening _ ⟨y, hy, 0, le_rfl, add_zero y⟩
  · intro p₀
    change LowerHemicontinuousAt R p₀
    rw [lowerHemicontinuousAt_iff]
    intro U _ hne
    exact Eventually.of_forall fun _ ↦ hne
  · intro _
    exact isClosed_univ.isProximinal ⟨0, mem_univ 0⟩
  · intro _
    exact convex_univ
  · rintro ⟨s, hs_cont, hs_mem⟩
    have hleft : 1 ≤ s .left := by
      have hsub := (mem_csviSol_iff.mp (hs_mem .left)).2 (mem_singleton _)
      have hle : 0 ≤ min (2 * (s .left - 1)) 0 := hsub
      linarith [le_min_iff.mp hle]
    have hright : s .right ≤ -1 := by
      have hsub := (mem_csviSol_iff.mp (hs_mem .right)).2 (mem_singleton _)
      have hle : 0 ≤ min (2 * (-s .right - 1)) 0 := hsub
      linarith [le_min_iff.mp hle]
    have hopen_pos : IsOpen (s ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage hs_cont
    have hapex_pos : 0 < s .apex := hopen_pos .left (by simp; linarith)
    have hopen_neg : IsOpen (s ⁻¹' Iio (0 : ℝ)) := isOpen_Iio.preimage hs_cont
    have hapex_neg : s .apex < 0 := hopen_neg .right (by simp; linarith)
    linarith

/-- **Non-degenerate moving-constraint witness for `exists_continuous_selection_csvi`**:
on `P = X = Y = ℝ` with constant ordering cone `C = Set.Ici (0 : ℝ)`, moving half-line constraint
`R p = Set.Iic p` (so both `R p` and `(R p)ᶜ = Set.Ioi p` are nonempty for every `p : ℝ`),
Lipschitz constant `ℓ = 1`, and `F p x = {min (4 * (x - p) + 4) ((x - p) + 4)}`, every hypothesis
of `exists_continuous_selection_csvi` holds simultaneously with
`constrainedIncreaseConst (fun _ ↦ C) F R = 5`, `0 < ℓ = 1 < 5 - 1 = 4`, and explicit solution sets
`csviSol (fun _ ↦ C) F R p = Set.Icc (p - 1) p`. -/
theorem exists_moving_constraint_csvi_witness :
    let C : Set ℝ := Ici (0 : ℝ)
    let R : ℝ → Set ℝ := fun p ↦ Iic p
    let F : ℝ → ℝ → Set ℝ := fun p x ↦ {min (4 * (x - p) + 4) ((x - p) + 4)}
    let ℓ : ℝ := 1
    (∀ p : ℝ, (R p).Nonempty ∧ (R p)ᶜ.Nonempty) ∧
      IsProperNontrivialCone C ∧
      (∀ p x : ℝ, (F p x).Nonempty ∧ IsClosed (F p x)) ∧
      (∀ p : ℝ, ∃ x₁ : ℝ, Metric.hausdorffESemidist (F p x₁) C < ⊤) ∧
      constrainedIncreaseConst (fun _ ↦ C) F R = 5 ∧
      (∀ p : ℝ, LowerHemicontinuous (F p)) ∧
      0 < ℓ ∧
      ENNReal.ofReal ℓ < constrainedIncreaseConst (fun _ ↦ C) F R - 1 ∧
      (∀ p : ℝ, IsSetLipschitzOnWith ℓ (F p) (R p)ᶜ) ∧
      (∀ p : ℝ, IsConeConcave C (F p)) ∧
      (∀ x : ℝ, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x)) ∧
      LowerHemicontinuous R ∧
      (∀ p : ℝ, NormedSpace.IsProximinal (R p)) ∧
      (∀ p : ℝ, Convex ℝ (R p)) ∧
      (∀ p : ℝ, csviSol (fun _ ↦ C) F R p = Icc (p - 1) p) ∧
      ∃ s : ℝ → ℝ, Continuous s ∧ ∀ p : ℝ, s p ∈ csviSol (fun _ ↦ C) F R p := by
  dsimp only
  let C : Set ℝ := Ici (0 : ℝ)
  let R : ℝ → Set ℝ := fun p ↦ Iic p
  let F : ℝ → ℝ → Set ℝ := fun p x ↦ {min (4 * (x - p) + 4) ((x - p) + 4)}
  have hsol_eq : ∀ p : ℝ, csviSol (fun _ : ℝ ↦ C) F R p = Icc (p - 1) p := by
    intro p
    ext x
    simp only [mem_csviSol_iff, R, F, C, singleton_subset_iff, mem_Iic, mem_Ici, le_min_iff,
      mem_Icc]
    constructor
    · rintro ⟨hxp, h1, _⟩
      exact ⟨by linarith, hxp⟩
    · rintro ⟨hge, hxp⟩
      exact ⟨hxp, by linarith, by linarith⟩
  have hinc_eq : constrainedIncreaseConst (fun _ : ℝ ↦ C) F R = 5 := by
    refine le_antisymm ?_ ?_
    · have hnot0 : ¬ F 0 (-2) ⊆ C := by
        intro hsub
        have hle : (0 : ℝ) ≤ min (4 * (-2 - 0) + 4) ((-2 - 0) + 4) := hsub (mem_singleton _)
        norm_num at hle
      have hmem0 : (-2 : ℝ) ∈ R 0 := by simp [R]
      refine (constrainedIncreaseConst_le_of_mem hnot0 hmem0).trans ?_
      rw [exactConeIncreaseBound_def]
      refine sup_le (by norm_num) (iSup₂_le fun α ⟨δ, hαδ⟩ ↦ ?_)
      rw [isConeIncreasingWithAt_iff] at hαδ
      rcases hαδ with ⟨hα1, hδ, hstep⟩
      obtain ⟨u, hu_ball, hu_inc⟩ := hstep δ hδ le_rfl
      have hu_le : u ≤ -2 + δ := by
        rw [Metric.mem_closedBall, Real.dist_eq] at hu_ball
        linarith [le_of_abs_le hu_ball]
      let gu : ℝ := min (4 * (u - 0) + 4) ((u - 0) + 4)
      have hgu_le : gu ≤ 4 * u + 4 := by
        dsimp [gu]; linarith [min_le_left (4 * (u - 0) + 4) ((u - 0) + 4)]
      have hF0 : F 0 (-2) = {-4} := by
        dsimp [F]
        have : min (4 * ((-2 : ℝ) - 0) + 4) ((-2 - 0) + 4) = -4 := by norm_num
        rw [this]
      have hy_mem : gu - α * δ ∈ Metric.cthickening (α * δ) (F 0 u) := by
        dsimp [F]
        rw [Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall, Real.dist_eq]
        change |gu - α * δ - gu| ≤ α * δ
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (mul_pos (zero_lt_one.trans hα1) hδ)]
      have hy_rhs := hu_inc hy_mem
      rw [hF0, Metric.mem_cthickening_iff] at hy_rhs
      have hα_le_5 : α ≤ 5 := by
        by_contra! hgt5
        let ε : ℝ := (α - 5) * δ / 2
        have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) hδ) two_pos
        have hlt : Metric.infEDist (gu - α * δ) (({-4} : Set ℝ) + C) < ENNReal.ofReal (δ + ε) :=
          lt_of_le_of_lt hy_rhs ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
        obtain ⟨_, ⟨_, rfl, c, hc, rfl⟩, hyd⟩ := Metric.infEDist_lt_iff.mp hlt
        rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity), Real.dist_eq] at hyd
        have hc0 : 0 ≤ c := hc
        have hlow : -4 + c - (δ + ε) < gu - α * δ := by
          have habs := neg_lt_of_abs_lt hyd
          change -(δ + ε) < gu - α * δ - (-4 + c) at habs
          linarith
        have hαδ_eq : α * δ = 5 * δ + 2 * ε := by dsimp [ε]; ring
        linarith
      have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
      rw [h5]
      exact ENNReal.ofReal_le_ofReal hα_le_5
    · refine le_iInf fun p ↦ le_iInf fun x ↦ le_iInf fun hnot ↦ le_iInf fun hxR ↦ ?_
      have hx_lt_p1 : x < p - 1 := by
        by_contra! hge
        have hmem_sol : x ∈ csviSol (fun _ : ℝ ↦ C) F R p := by
          rw [hsol_eq]
          exact ⟨hge, hxR⟩
        exact hnot (mem_csviSol_iff.mp hmem_sol).2
      have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
      rw [h5]
      refine le_exactConeIncreaseBound_of_isConeIncreasingWithAt (δ := p - x) ?_
      rw [isConeIncreasingWithAt_iff]
      refine ⟨by norm_num, by linarith, fun r hr0 hrδ ↦ ?_⟩
      refine ⟨x + r, ?_, ?_⟩
      · rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr0]
      · intro y hy
        have hu_le_p : x + r ≤ p := by linarith
        have hFu : F p (x + r) = {4 * (x - p) + 4 + 4 * r} := by
          dsimp [F]
          rw [min_eq_left (by linarith)]
          ring_nf
        have hFx : F p x = {4 * (x - p) + 4} := by
          dsimp [F]
          rw [min_eq_left (by linarith)]
        rw [hFu, Metric.cthickening_singleton _ (by positivity), Metric.mem_closedBall,
          Real.dist_eq] at hy
        rw [hFx]
        have hy_ge : 4 * (x - p) + 4 - r ≤ y := by linarith [neg_le_of_abs_le hy]
        exact csvi_mem_cthickening_singleton_add_Ici_zero hr0.le hy_ge
  have hC : IsProperNontrivialCone C := csvi_isProperNontrivialCone_Ici_zero
  have hF_nc : ∀ p x : ℝ, (F p x).Nonempty ∧ IsClosed (F p x) :=
    fun _ _ ↦ ⟨singleton_nonempty _, isClosed_singleton⟩
  have hfin : ∀ p : ℝ, ∃ x₁ : ℝ, Metric.hausdorffESemidist (F p x₁) C < ⊤ := fun p ↦
    ⟨p, (Metric.hausdorffESemidist_singleton_left _ C).trans_lt
      (Metric.infEDist_ne_top (⟨0, le_rfl⟩ : C.Nonempty)).lt_top⟩
  have hα_gt : 1 < constrainedIncreaseConst (fun _ : ℝ ↦ C) F R := by
    rw [hinc_eq]; norm_num
  have hlsc : ∀ p : ℝ, LowerHemicontinuous (F p) :=
    fun _ ↦ csvi_lowerHemicontinuous_singleton (by fun_prop)
  have hℓ_lt : ENNReal.ofReal 1 < constrainedIncreaseConst (fun _ : ℝ ↦ C) F R - 1 := by
    rw [hinc_eq, ENNReal.ofReal_one]
    have h5_sub : (5 : ℝ≥0∞) - 1 = 4 :=
      ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top (by norm_num)
    rw [h5_sub]
    norm_num
  have hlip : ∀ p : ℝ, IsSetLipschitzOnWith 1 (F p) (R p)ᶜ := by
    intro p
    rw [isSetLipschitzOnWith_iff]
    refine ⟨zero_le_one, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    have hx₁_gt : p < x₁ := not_le.mp hx₁
    have hx₂_gt : p < x₂ := not_le.mp hx₂
    have hF1 : F p x₁ = {(x₁ - p) + 4} := by dsimp [F]; rw [min_eq_right (by linarith)]
    have hF2 : F p x₂ = {(x₂ - p) + 4} := by dsimp [F]; rw [min_eq_right (by linarith)]
    rw [hF1, hF2, Metric.hausdorffEDist_eq_max_hausdorffESemidist,
      Metric.hausdorffESemidist_singleton, Metric.hausdorffESemidist_singleton,
      edist_comm ((x₂ - p) + 4), max_self, edist_dist, Real.dist_eq, Real.dist_eq, one_mul]
    have hsub : (x₁ - p + 4) - (x₂ - p + 4) = x₁ - x₂ := by ring
    rw [hsub]
  have hconc : ∀ p : ℝ, IsConeConcave C (F p) := by
    intro p
    refine csvi_isConeConcave_singleton_of_concaveOn ?_
    have heq : (fun x : ℝ ↦ min (4 * (x - p) + 4) ((x - p) + 4)) =
        (fun x : ℝ ↦ min (4 * x + (4 - 4 * p)) (1 * x + (4 - p))) := by
      ext x; ring_nf
    rw [heq]
    exact csvi_concaveOn_min_affine 4 (4 - 4 * p) 1 (4 - p)
  have husc : ∀ x : ℝ, IsHausdorffConeUpperSemicontinuous C (fun p ↦ F p x) :=
    fun _ ↦ csvi_isHausdorffConeUpperSemicontinuous_singleton le_rfl (by fun_prop)
  have hR_lsc : LowerHemicontinuous R := by
    intro p₀
    change LowerHemicontinuousAt R p₀
    rw [lowerHemicontinuousAt_iff]
    intro U hU ⟨x₀, hx₀_le, hx₀_U⟩
    have hx₀_le' : x₀ ≤ p₀ := hx₀_le
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀_U
    filter_upwards [Metric.ball_mem_nhds p₀ hr_pos] with p hp
    refine ⟨min x₀ p, min_le_right x₀ p, hr_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hp ⊢
    rcases le_total x₀ p with hle | hge
    · rw [min_eq_left hle, sub_self, abs_zero]
      exact hr_pos
    · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge)]
      linarith [neg_lt_of_abs_lt hp, hx₀_le']
  have hR_prox : ∀ p : ℝ, NormedSpace.IsProximinal (R p) :=
    fun p ↦ isClosed_Iic.isProximinal ⟨p, le_rfl⟩
  have hR_conv : ∀ p : ℝ, Convex ℝ (R p) := fun p ↦ convex_Iic p
  have hsel := (exists_continuous_selection_csvi hC hF_nc hfin hα_gt hlsc zero_le_one hℓ_lt
    hlip hconc husc hR_lsc hR_prox hR_conv).2
  refine ⟨?_, hC, hF_nc, hfin, hinc_eq, hlsc, zero_lt_one, hℓ_lt, hlip, hconc, husc, hR_lsc,
    hR_prox, hR_conv, hsol_eq, hsel⟩
  intro p
  exact ⟨⟨p, le_rfl⟩, ⟨p + 1, by simp⟩⟩

end CounterexampleAndWitness

end Papers.arxiv_2405_01123
