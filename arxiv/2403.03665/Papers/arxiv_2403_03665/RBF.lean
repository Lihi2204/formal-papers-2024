module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio Quarteroni, "Robust Radial Basis
Function Interpolation Based on Geodesic Distance for the Numerical Coupling of Multiphysics
Problems", arXiv:2403.03665, https://arxiv.org/abs/2403.03665 (DOI: 10.1137/24m1643888).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements, algorithms, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.Approximation.RelativeLinfError

import Mathlib.Data.List.GetD

/-!
# Localized and Rescaled Localized Radial Basis Function Intergrid Interpolation

Formalization of the radial basis function (RBF), rescaled localized radial basis function
(RL-RBF), and distance-generalized (RL-RBF-G) intergrid transfer operators, support-radius
selection rules, and discrete relative $L^\infty$ error functional from Michele Bucelli, Francesco
Regazzoni, Luca Dede', and Alfio Quarteroni, *Robust radial basis function interpolation based on
geodesic distance for the numerical coupling of multiphysics problems*
(`paper-rbf-geodesic.tex`).

Parameterizing the interpolation and evaluation operators over a general distance kernel
`distToSrc : E → ιSrc → WithTop ℝ` with extended codomain $[0, +\infty]$ simultaneously captures
both standard Euclidean RL-RBF (`euclideanDistToSrc`) and geodesic-thresholded RL-RBF-G where
topologically separated regions receive distance $\top = +\infty$.

## Main declarations

* **Wendland $C^2$ basis function, Note 1 counterexamples, and `WithTop ℝ` extension**:
  * `Papers.«arxiv-2403.03665».wendlandRBF`, `Papers.«arxiv-2403.03665».wendlandRBF_def`,
    `Papers.«arxiv-2403.03665».wendlandRBF_zero_left`,
    `Papers.«arxiv-2403.03665».wendlandRBF_eq_twenty_mul_wendlandPhi31`: compactly supported
    Wendland basis
    function $\phi(t, r) = \max(1 - t / r, 0)^4 (1 + 4 t / r)$ and exact bridge to
    `Wendland.wendlandPhi31`.
  * `Papers.«arxiv-2403.03665».wendlandRBF_eq_zero_of_le`,
    `Papers.«arxiv-2403.03665».wendlandRBF_pos_of_lt`,
    `Papers.«arxiv-2403.03665».wendlandRBF_pos_iff`,
    `Papers.«arxiv-2403.03665».wendlandRBF_eq_zero_iff`,
    `Papers.«arxiv-2403.03665».wendlandRBF_nonneg`, `Papers.«arxiv-2403.03665».wendlandRBF_le_one`,
    `Papers.«arxiv-2403.03665».wendlandRBF_mem_Icc`,
    `Papers.«arxiv-2403.03665».wendlandRBF_antitoneOn`,
    `Papers.«arxiv-2403.03665».contDiff_wendlandRBF_abs`: sharp support, $[0, 1]$ range,
    monotonicity on
    $[0, \infty)$, and $C^2(\mathbb{R})$ regularity of $t \mapsto \phi(|t|, r)$ for $r > 0$.
  * `Papers.«arxiv-2403.03665».wendlandRBF_erratum_neg_arg`,
    `Papers.«arxiv-2403.03665».wendlandRBF_erratum_zero_radius`: counterexamples refuting the stated
    domain
    and codomain $\mathbb{R} \times [0, +\infty) \to [0, 1]$ at $t = -1 < 0$ and at $r = 0$.
  * `Papers.«arxiv-2403.03665».extWendlandRBF`,
    `Papers.«arxiv-2403.03665».extWendlandRBF_eq_zero_of_le`,
    `Papers.«arxiv-2403.03665».extWendlandRBF_pos_of_lt`,
    `Papers.«arxiv-2403.03665».extWendlandRBF_pos_iff`,
    `Papers.«arxiv-2403.03665».extWendlandRBF_eq_zero_iff`,
    `Papers.«arxiv-2403.03665».extWendlandRBF_mem_Icc`,
    `Papers.«arxiv-2403.03665».extWendlandRBF_antitoneOn`: extension to `WithTop ℝ` mapping $\top
    \mapsto 0$.
* **Localized and rescaled localized RBF operators, matrices, and Euclidean witnesses**:
  * `Papers.«arxiv-2403.03665».rbfInterpolant`, `Papers.«arxiv-2403.03665».rbfInterpMatrix`,
    `Papers.«arxiv-2403.03665».rbfEvalMatrix`,
    `Papers.«arxiv-2403.03665».rbfInterpMatrix_mulVec_apply`,
    `Papers.«arxiv-2403.03665».forall_rbfInterpolant_eq_iff_mulVec_eq`,
    `Papers.«arxiv-2403.03665».rbfEvalMatrix_mulVec_apply`,
    `Papers.«arxiv-2403.03665».rbfInterpMatrix_diag_eq_one`,
    `Papers.«arxiv-2403.03665».existsUnique_mulVec_eq_of_isUnit_det`: unrescaled RBF interpolant,
    collocation
    system $\Phi_{\mathrm{int}} \boldsymbol{\gamma} = \mathbf{f}^{\mathrm{src}}$, and evaluation
    product $\mathbf{f}^{\mathrm{dst}} = \Phi_{\mathrm{eval}} \boldsymbol{\gamma}$.
  * `Papers.«arxiv-2403.03665».rescaledRBFInterpolant`,
    `Papers.«arxiv-2403.03665».rescaledRBFEvalVec`,
    `Papers.«arxiv-2403.03665».rescaledRBFInterpolant_node_eq`,
    `Papers.«arxiv-2403.03665».eq_smul_of_mulVec_eq_const`,
    `Papers.«arxiv-2403.03665».rescaledRBFInterpolant_eq_const_of_mulVec_eq_const`,
    `Papers.«arxiv-2403.03665».rescaledRBFInterpolant_eq_const_of_isUnit_det`,
    `Papers.«arxiv-2403.03665».rescaledRBFInterpolant_mem_Icc_of_nonneg`: rescaled RL-RBF / RL-RBF-G
    operator,
    exact nodal interpolation, oscillation-free constant-field reproduction, and convex-hull
    enclosure.
  * `Papers.«arxiv-2403.03665».vecRescaledRBFInterpolant`,
    `Papers.«arxiv-2403.03665».vecRescaledRBFInterpolant_node_eq`,
    `Papers.«arxiv-2403.03665».vecRescaledRBFInterpolant_eq_const_of_mulVec_eq_const`: componentwise
    vector-valued RL-RBF / RL-RBF-G transfer.
  * `Papers.«arxiv-2403.03665».euclideanDistToSrc`,
    `Papers.«arxiv-2403.03665».rbfInterpMatrix_eq_one_of_le_two_mul_separationRadius`,
    `Papers.«arxiv-2403.03665».isUnit_det_rbfInterpMatrix_of_le_two_mul_separationRadius`,
    `Papers.«arxiv-2403.03665».overlappingEuclideanFinTwo_witness`: Euclidean specialization,
    separation-radius
    nonsingularity bridge via `Metric.separationRadius`, and explicit overlapping $2 \times 2$
    witness on `EuclideanSpace ℝ (Fin 2)` demonstrating both nonsingularity and midpoint
    overshoot ($81 / 76 \neq 1$) of unrescaled RBF vs exact reproduction of rescaled RL-RBF.
* **$M$-th nearest-neighbor support radii and mesh-refinement monotonicity**:
  * `Papers.«arxiv-2403.03665».mthNearestDist`,
    `Papers.«arxiv-2403.03665».mthNearestDist_mono_index`,
    `Papers.«arxiv-2403.03665».exists_mem_eq_mthNearestDist`,
    `Papers.«arxiv-2403.03665».mthNearestDist_le_iff`,
    `Papers.«arxiv-2403.03665».mthNearestDist_anti_set`,
    `Papers.«arxiv-2403.03665».mthNearestDist_mono_dist`,
    `Papers.«arxiv-2403.03665».mthNearestDist_zero_of_mem`,
    `Papers.«arxiv-2403.03665».mthNearestDist_succ_eq_erase`,
    `Papers.«arxiv-2403.03665».scaledSupportRadius`,
    `Papers.«arxiv-2403.03665».localizedSupportRadius`,
    `Papers.«arxiv-2403.03665».localizedSupportRadius_anti_set`: order-statistic $M$-th
    nearest-neighbor
    distance, attainment, count characterization, 1-indexed self-exclusion identity, and
    support-radius shrinkage under node-set refinement.
* **Intergrid relative $L^\infty$ error bridge**:
  * `Papers.«arxiv-2403.03665».intergridRelLInfError`,
    `Papers.«arxiv-2403.03665».intergridRelLInfError_exact`,
    `Papers.«arxiv-2403.03665».intergridRelLInfError_eq_sup'_div`,
    `Papers.«arxiv-2403.03665».intergridRelLInfError_eq_zero_iff`,
    `Papers.«arxiv-2403.03665».intergridRelLInfError_const_rescaled_eq_zero`: exact identification
    of the
    paper's destination-mesh relative $L^\infty$ error $e_\infty$ with
    `NumericalAnalysis.relativeLInfError`.

## Source correspondence

`paper-rbf-geodesic.tex`:
* Section 2.1 (`\label{sec:geometry-aware-rbf}`, lines 85–138) and Section 2.2 (lines 183–188):
  * Eq. (1) (`\label{eq:interpolant}`) and Eq. (9) (line 185): `rbfInterpolant`,
    `rbfInterpolant_eq_sum_of_support_subset`.
  * Eq. (2) (lines 101–104): `wendlandRBF`, `wendlandRBF_eq_twenty_mul_wendlandPhi31`,
    `wendlandRBF_mem_Icc`, `contDiff_wendlandRBF_abs`, `extWendlandRBF`.
  * Eq. (3) (`\label{eq:distance-euclidean}`, line 107): `euclideanDistToSrc`,
    `euclideanDistToSrc_eq_norm_sub`.
  * Eqs. (4)–(5) (`\label{eq:rbf-linear-system}`, lines 113–121): `rbfInterpMatrix`,
    `forall_rbfInterpolant_eq_iff_mulVec_eq`,
    `rbfInterpMatrix_eq_one_of_le_two_mul_separationRadius`.
  * Eq. (6) (lines 124–127): `rbfEvalMatrix`, `rbfEvalMatrix_mulVec_apply`.
  * Eq. (7) (lines 131–133) & lines 130–137: `rescaledRBFInterpolant`,
    `rescaledRBFEvalVec`, `rescaledRBFInterpolant_node_eq`,
    `rescaledRBFInterpolant_eq_const_of_mulVec_eq_const`, `overlappingEuclideanFinTwo_witness`,
    `vecRescaledRBFInterpolant`.
* Section 2.1 (line 130), Section 3.1 (lines 238–239 & 263–268), and Section 4.1.1 (lines 434–438):
  * `mthNearestDist`, `mthNearestDist_le_iff`, `mthNearestDist_anti_set`,
    `mthNearestDist_zero_of_mem`, `mthNearestDist_succ_eq_erase`, `scaledSupportRadius`,
    `localizedSupportRadius`, `localizedSupportRadius_anti_set`.
* Section 4.1.1 (`\label{sec:convergence}`, Eq. (16) `\label{eq:error}`, lines 425–429):
  * `intergridRelLInfError`, `intergridRelLInfError_eq_sup'_div`,
    `intergridRelLInfError_eq_zero_iff`.

## Formalization notes

* **Note 1 (`paper-rbf-geodesic.tex`, Section 2.1, lines 101–104)**: The source writes
  $\phi : \mathbb{R} \times [0, +\infty) \to [0, 1]$ and defines
  $\phi(t, r) = \max\{1 - t / r, 0\}^4 (1 + 4 t / r)$ "for $r \ge 0$". Both boundary claims are
  inaccurate:
  1. For negative first arguments $t < 0$, $\phi(t, r)$ neither stays in $[0, 1]$ nor has compact
     support (refuted in `wendlandRBF_erratum_neg_arg`: $\phi(-1, 1) = -48 \notin [0, 1]$).
  2. At $r = 0$, $t / r$ has a division-by-zero singularity with no continuous extension to
     $(0, 0)$ from $r > 0$: $\lim_{r \to 0^+} \phi(0, r) = 1$, whereas
     $\lim_{r \to 0^+} \phi(r, r) = 0$ and $\lim_{r \to 0^+} \phi(1, r) = 0$
     (`wendlandRBF_erratum_zero_radius`).
  The sharp domain for $\phi(t, r) \in [0, 1]$ and compact support $[0, r]$ is $t \ge 0$ and
  $r > 0$ (`wendlandRBF_mem_Icc`, `wendlandRBF_eq_zero_iff`), as already indicated by the inline
  prose "with support radius $r_j > 0$" and $d : \mathbb{R}^n \times \mathbb{R}^n \to [0, +\infty)$.
  Documented in full in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2403_03665

open scoped Topology Matrix

/-! ### 1. Wendland $C^2$ Basis Function, Erratum 1, and Extended Kernel on `WithTop ℝ` -/

section WendlandRBF

/-- Compactly supported $C^2$ Wendland radial basis function profile
$\phi(t, r) = \max(1 - t / r, 0)^4 (1 + 4 (t / r))$ with support radius parameter $r$. -/
noncomputable def wendlandRBF (t r : ℝ) : ℝ :=
  max (1 - t / r) 0 ^ 4 * (1 + 4 * (t / r))

/-- Definitional expansion of `Papers.«arxiv-2403.03665».wendlandRBF`. -/
theorem wendlandRBF_def (t r : ℝ) :
    wendlandRBF t r = max (1 - t / r) 0 ^ 4 * (1 + 4 * (t / r)) := rfl

/-- At zero distance $t = 0$, `wendlandRBF 0 r` evaluates to $1$ for every radius parameter $r$. -/
@[simp, grind =]
theorem wendlandRBF_zero_left (r : ℝ) : wendlandRBF 0 r = 1 := by simp [wendlandRBF]

/-- Exact rescaling identity connecting `wendlandRBF` to the unit-support Wendland profile
`Wendland.wendlandPhi31`: $\phi(t, r) = 20\,\phi_{3,1}(t / r)$. -/
theorem wendlandRBF_eq_twenty_mul_wendlandPhi31 (t r : ℝ) :
    wendlandRBF t r = 20 * Wendland.wendlandPhi31 (t / r) := by
  rw [wendlandRBF_def, Wendland.wendlandPhi31_eq]; ring

/-- For $0 < r \le t$, the Wendland basis function vanishes outside $(-\infty, r)$. -/
theorem wendlandRBF_eq_zero_of_le {t r : ℝ} (hr : 0 < r) (htr : r ≤ t) :
    wendlandRBF t r = 0 := by
  rw [wendlandRBF_eq_twenty_mul_wendlandPhi31,
    Wendland.wendlandPhi31_of_one_le ((one_le_div hr).mpr htr), mul_zero]

/-- On the active radial interval $0 \le t < r$, `wendlandRBF t r` is strictly positive. -/
theorem wendlandRBF_pos_of_lt {t r : ℝ} (ht : 0 ≤ t) (htr : t < r) :
    0 < wendlandRBF t r := by
  have hr : 0 < r := ht.trans_lt htr
  have hdiv_nonneg : 0 ≤ t / r := div_nonneg ht hr.le
  have hsub_pos : 0 < 1 - t / r := sub_pos.mpr ((div_lt_one hr).mpr htr)
  rw [wendlandRBF_def, max_eq_left hsub_pos.le]
  exact mul_pos (pow_pos hsub_pos 4) (by linarith)

/-- For $t \ge 0$ and $r > 0$, `wendlandRBF t r` is strictly positive if and only if $t < r$. -/
theorem wendlandRBF_pos_iff {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    0 < wendlandRBF t r ↔ t < r := by
  refine ⟨fun hpos ↦ ?_, wendlandRBF_pos_of_lt ht⟩
  rcases lt_or_ge t r with hlt | hge
  · exact hlt
  · exact False.elim (lt_irrefl 0 (wendlandRBF_eq_zero_of_le hr hge ▸ hpos))

/-- For $t \ge 0$ and $r > 0$, `wendlandRBF t r = 0` if and only if $r \le t$. -/
theorem wendlandRBF_eq_zero_iff {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    wendlandRBF t r = 0 ↔ r ≤ t := by
  refine ⟨fun hz ↦ ?_, wendlandRBF_eq_zero_of_le hr⟩
  rcases lt_or_ge t r with hlt | hge
  · exact False.elim ((wendlandRBF_pos_of_lt ht hlt).ne' hz)
  · exact hge

/-- For $t \ge 0$ and $r > 0$, `wendlandRBF t r` is nonnegative. -/
theorem wendlandRBF_nonneg {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    0 ≤ wendlandRBF t r := by
  rcases lt_or_ge t r with hlt | hge
  · exact (wendlandRBF_pos_of_lt ht hlt).le
  · exact (wendlandRBF_eq_zero_of_le hr hge).ge

/-- The radial profile $t \mapsto \mathrm{wendlandRBF}(t, r)$ is antitone on $[0, \infty)$ for
every $r > 0$. -/
theorem wendlandRBF_antitoneOn {r : ℝ} (hr : 0 < r) :
    AntitoneOn (fun t ↦ wendlandRBF t r) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  dsimp only
  rcases le_or_gt r t₂ with hge₂ | hlt₂
  · rw [wendlandRBF_eq_zero_of_le hr hge₂]
    exact wendlandRBF_nonneg ht₁ hr
  · have hu₁ : 0 ≤ t₁ / r := div_nonneg ht₁ hr.le
    have hu₂_lt : t₂ / r < 1 := (div_lt_one hr).mpr hlt₂
    have hu_le : t₁ / r ≤ t₂ / r := div_le_div_of_nonneg_right hle hr.le
    set u₁ : ℝ := t₁ / r; set u₂ : ℝ := t₂ / r
    set c : ℝ := 1 - u₂; set d : ℝ := u₂ - u₁
    have hc : 0 ≤ c := sub_nonneg.mpr hu₂_lt.le
    have hd : 0 ≤ d := sub_nonneg.mpr hu_le
    have hmax₁ : max (1 - u₁) 0 = c + d := by
      have h1 : 1 - u₁ = c + d := by grind
      rw [h1, max_eq_left (add_nonneg hc hd)]
    rw [wendlandRBF_def, wendlandRBF_def, hmax₁, max_eq_left hc]
    have hdiff : (c + d) ^ 4 * (1 + 4 * u₁) - c ^ 4 * (1 + 4 * u₂) =
        5 * u₁ * (4 * c ^ 3 * d + 6 * c ^ 2 * d ^ 2 + 4 * c * d ^ 3 + d ^ 4) +
          (10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 5 * c * d ^ 4 + d ^ 5) := by
      have hsum : u₁ + d + c = 1 := by grind
      have hu₂_eq : u₂ = u₁ + d := by grind
      calc (c + d) ^ 4 * (1 + 4 * u₁) - c ^ 4 * (1 + 4 * u₂)
          = (c + d) ^ 4 * ((u₁ + d + c) + 4 * u₁) -
              c ^ 4 * ((u₁ + d + c) + 4 * (u₁ + d)) := by rw [hsum, hu₂_eq]
        _ = 5 * u₁ * (4 * c ^ 3 * d + 6 * c ^ 2 * d ^ 2 + 4 * c * d ^ 3 + d ^ 4) +
              (10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 5 * c * d ^ 4 + d ^ 5) := by ring
    linarith [show 0 ≤ 5 * u₁ * (4 * c ^ 3 * d + 6 * c ^ 2 * d ^ 2 + 4 * c * d ^ 3 + d ^ 4) +
      (10 * c ^ 3 * d ^ 2 + 10 * c ^ 2 * d ^ 3 + 5 * c * d ^ 4 + d ^ 5) by positivity]

/-- For $t \ge 0$ and $r > 0$, `wendlandRBF t r ≤ 1`. -/
theorem wendlandRBF_le_one {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    wendlandRBF t r ≤ 1 := by
  simpa using wendlandRBF_antitoneOn hr (Set.mem_Ici.mpr le_rfl) ht ht

/-- For $t \ge 0$ and $r > 0$, `wendlandRBF t r` lies in the unit interval $[0, 1]$. -/
theorem wendlandRBF_mem_Icc {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) :
    wendlandRBF t r ∈ Set.Icc 0 1 :=
  ⟨wendlandRBF_nonneg ht hr, wendlandRBF_le_one ht hr⟩

/-- For every strictly positive support radius $r > 0$, the symmetrized Wendland profile
$t \mapsto \mathrm{wendlandRBF}(|t|, r)$ belongs to $C^2(\mathbb{R})$. -/
theorem contDiff_wendlandRBF_abs {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (fun t ↦ wendlandRBF |t| r) := by
  have heq : (fun t : ℝ ↦ wendlandRBF |t| r) =
      fun t : ℝ ↦ (20 : ℝ) * Wendland.wendlandPhi31 |t / r| := by
    ext t; rw [wendlandRBF_eq_twenty_mul_wendlandPhi31, abs_div, abs_of_pos hr]
  rw [heq]
  exact contDiff_const.mul (Wendland.contDiff_wendlandPhi31_abs.comp (contDiff_id.div_const r))

/-- Counterexample for negative radial arguments: at $(t, r) = (-1, 1)$ with $r > 0$,
`wendlandRBF (-1) 1 = -48`, refuting $[0, 1]$-valuedness on $\mathbb{R} \times [0, +\infty)$. -/
theorem wendlandRBF_erratum_neg_arg :
    wendlandRBF (-1) 1 = -48 ∧ wendlandRBF (-1) 1 ∉ Set.Icc (0 : ℝ) 1 := by
  rw [wendlandRBF_def]; norm_num

/-- Witness for the zero-radius singularity: along $r \to 0^+$, $\phi(0, r) \to 1$ while
$\phi(r, r) \to 0$ and $\phi(1, r) \to 0$, showing that $r = 0$ is a non-removable singularity of
$(t, r) \mapsto \max(1 - t / r, 0)^4 (1 + 4 t / r)$ with no continuous extension to $(0, 0)$. -/
theorem wendlandRBF_erratum_zero_radius :
    Filter.Tendsto (fun r : ℝ ↦ wendlandRBF 0 r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Filter.Tendsto (fun r : ℝ ↦ wendlandRBF r r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun r : ℝ ↦ wendlandRBF 1 r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [wendlandRBF_zero_left] using tendsto_const_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact (wendlandRBF_eq_zero_of_le hr le_rfl).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact (wendlandRBF_eq_zero_of_le hr.1 hr.2.le).symm

/-- Extended Wendland radial basis function on `WithTop ℝ`, evaluating to $0$ at $\top = +\infty$
so that points separated by geodesic thresholding contribute zero weight. -/
noncomputable def extWendlandRBF (d : WithTop ℝ) (r : ℝ) : ℝ :=
  match d with
  | ⊤ => 0
  | (t : ℝ) => wendlandRBF t r

/-- Definitional expansion of `Papers.«arxiv-2403.03665».extWendlandRBF`. -/
theorem extWendlandRBF_def (d : WithTop ℝ) (r : ℝ) :
    extWendlandRBF d r = match d with | ⊤ => 0 | (t : ℝ) => wendlandRBF t r := rfl

@[simp, grind =]
theorem extWendlandRBF_top (r : ℝ) : extWendlandRBF ⊤ r = 0 := rfl

@[simp, grind =]
theorem extWendlandRBF_coe (t r : ℝ) : extWendlandRBF (t : WithTop ℝ) r = wendlandRBF t r := rfl

@[simp, grind =]
theorem extWendlandRBF_zero_left (r : ℝ) : extWendlandRBF 0 r = 1 := wendlandRBF_zero_left r

/-- `extWendlandRBF d r` vanishes whenever $0 < r$ and $(r : \mathrm{WithTop}\,\mathbb{R}) \le d$
(including $d = \top$). -/
theorem extWendlandRBF_eq_zero_of_le {d : WithTop ℝ} {r : ℝ} (hr : 0 < r)
    (hdr : (r : WithTop ℝ) ≤ d) :
    extWendlandRBF d r = 0 := by
  cases d with
  | top => rfl
  | coe t => exact wendlandRBF_eq_zero_of_le hr (WithTop.coe_le_coe.mp hdr)

/-- `extWendlandRBF d r` is strictly positive on $0 \le d < (r : \mathrm{WithTop}\,\mathbb{R})$. -/
theorem extWendlandRBF_pos_of_lt {d : WithTop ℝ} {r : ℝ} (hd : 0 ≤ d)
    (hdr : d < (r : WithTop ℝ)) :
    0 < extWendlandRBF d r := by
  cases d with
  | top => exact False.elim (not_top_lt hdr)
  | coe t => exact wendlandRBF_pos_of_lt (by exact_mod_cast hd) (WithTop.coe_lt_coe.mp hdr)

/-- For $0 \le d$ and $0 < r$, `0 < extWendlandRBF d r` if and only if
$d < (r : \mathrm{WithTop}\,\mathbb{R})$. -/
theorem extWendlandRBF_pos_iff {d : WithTop ℝ} {r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    0 < extWendlandRBF d r ↔ d < (r : WithTop ℝ) := by
  cases d with
  | top => simp
  | coe t => simpa using wendlandRBF_pos_iff (by exact_mod_cast hd) hr

/-- For $0 \le d$ and $0 < r$, `extWendlandRBF d r = 0` if and only if
$(r : \mathrm{WithTop}\,\mathbb{R}) \le d$. -/
theorem extWendlandRBF_eq_zero_iff {d : WithTop ℝ} {r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    extWendlandRBF d r = 0 ↔ (r : WithTop ℝ) ≤ d := by
  cases d with
  | top => simp
  | coe t => simpa using wendlandRBF_eq_zero_iff (by exact_mod_cast hd) hr

/-- Nonnegativity of `extWendlandRBF d r` for $0 \le d$ and $0 < r$. -/
theorem extWendlandRBF_nonneg {d : WithTop ℝ} {r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    0 ≤ extWendlandRBF d r := by
  cases d with
  | top => simp
  | coe t => exact wendlandRBF_nonneg (by exact_mod_cast hd) hr

/-- Upper bound `extWendlandRBF d r ≤ 1` for $0 \le d$ and $0 < r$. -/
theorem extWendlandRBF_le_one {d : WithTop ℝ} {r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    extWendlandRBF d r ≤ 1 := by
  cases d with
  | top => norm_num
  | coe t => exact wendlandRBF_le_one (by exact_mod_cast hd) hr

/-- For $0 \le d$ and $0 < r$, `extWendlandRBF d r` belongs to $[0, 1]$. -/
theorem extWendlandRBF_mem_Icc {d : WithTop ℝ} {r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    extWendlandRBF d r ∈ Set.Icc 0 1 :=
  ⟨extWendlandRBF_nonneg hd hr, extWendlandRBF_le_one hd hr⟩

/-- Antitonicity of `d ↦ extWendlandRBF d r` on `{d : WithTop ℝ | 0 ≤ d}` for $0 < r$. -/
theorem extWendlandRBF_antitoneOn {r : ℝ} (hr : 0 < r) :
    AntitoneOn (fun d : WithTop ℝ ↦ extWendlandRBF d r) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hle
  dsimp only
  cases d₂ with
  | top => simpa using extWendlandRBF_nonneg (Set.mem_Ici.mp hd₁) hr
  | coe t₂ =>
    cases d₁ with
    | top => simp at hle
    | coe t₁ =>
      exact wendlandRBF_antitoneOn hr (by exact_mod_cast Set.mem_Ici.mp hd₁)
        (by exact_mod_cast Set.mem_Ici.mp hd₂) (WithTop.coe_le_coe.mp hle)

end WendlandRBF

/-! ### 2. Localized and Rescaled Localized RBF Operators, Matrices, and Witnesses -/

section RBFMatrices

variable {ιDst ιSrc E : Type*}

/-- Collocation matrix $\Phi_{\mathrm{int}}$ on `ιSrc × ιSrc` with entries
$(\Phi_{\mathrm{int}})_{ij} = \phi(d(x_i^{\mathrm{src}}, x_j^{\mathrm{src}}), r_j)$. -/
noncomputable def rbfInterpMatrix
    (xSrc : ιSrc → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) :
    Matrix ιSrc ιSrc ℝ :=
  Matrix.of fun i j ↦ extWendlandRBF (distToSrc (xSrc i) j) (r j)

/-- Definitional expansion of `Papers.«arxiv-2403.03665».rbfInterpMatrix`. -/
theorem rbfInterpMatrix_def
    (xSrc : ιSrc → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) :
    rbfInterpMatrix xSrc distToSrc r =
      Matrix.of fun i j ↦ extWendlandRBF (distToSrc (xSrc i) j) (r j) := rfl

@[simp, grind =]
theorem rbfInterpMatrix_apply
    (xSrc : ιSrc → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (i j : ιSrc) :
    rbfInterpMatrix xSrc distToSrc r i j = extWendlandRBF (distToSrc (xSrc i) j) (r j) := rfl

/-- Whenever every source node has zero self-distance, the diagonal entries of `rbfInterpMatrix`
are all equal to $1$. -/
theorem rbfInterpMatrix_diag_eq_one (xSrc : ιSrc → E) {distToSrc : E → ιSrc → WithTop ℝ}
    (hdiag : ∀ i, distToSrc (xSrc i) i = 0) (r : ιSrc → ℝ) (i : ιSrc) :
    rbfInterpMatrix xSrc distToSrc r i i = 1 := by
  rw [rbfInterpMatrix_apply, hdiag i, extWendlandRBF_zero_left]

/-- Intergrid evaluation matrix $\Phi_{\mathrm{eval}}$ on `ιDst × ιSrc` with entries
$(\Phi_{\mathrm{eval}})_{ij} = \phi(d(x_i^{\mathrm{dst}}, x_j^{\mathrm{src}}), r_j)$. -/
noncomputable def rbfEvalMatrix
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) :
    Matrix ιDst ιSrc ℝ :=
  Matrix.of fun i j ↦ extWendlandRBF (distToSrc (xDst i) j) (r j)

/-- Definitional expansion of `Papers.«arxiv-2403.03665».rbfEvalMatrix`. -/
theorem rbfEvalMatrix_def
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) :
    rbfEvalMatrix xDst distToSrc r =
      Matrix.of fun i j ↦ extWendlandRBF (distToSrc (xDst i) j) (r j) := rfl

@[simp, grind =]
theorem rbfEvalMatrix_apply
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (i : ιDst) (j : ιSrc) :
    rbfEvalMatrix xDst distToSrc r i j = extWendlandRBF (distToSrc (xDst i) j) (r j) := rfl

end RBFMatrices

section RBFOperators

variable {ιDst ιSrc E ιComp : Type*} [Fintype ιSrc]

/-- Unrescaled localized radial basis function expansion
$\Pi_f(x) = \sum_{j} \gamma_j\,\phi(d(x, x_j^{\mathrm{src}}), r_j)$ parameterized by an extended
point-to-source distance function `distToSrc : E → ιSrc → WithTop ℝ` and support radii `r`. -/
noncomputable def rbfInterpolant
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γ : ιSrc → ℝ) (x : E) : ℝ :=
  ∑ j : ιSrc, γ j * extWendlandRBF (distToSrc x j) (r j)

/-- Definitional expansion of `Papers.«arxiv-2403.03665».rbfInterpolant`. -/
theorem rbfInterpolant_def
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γ : ιSrc → ℝ) (x : E) :
    rbfInterpolant distToSrc r γ x = ∑ j : ιSrc, γ j * extWendlandRBF (distToSrc x j) (r j) := rfl

@[simp, grind =]
theorem rbfInterpolant_zero
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (x : E) :
    rbfInterpolant distToSrc r 0 x = 0 := by simp [rbfInterpolant]

@[simp, grind =]
theorem rbfInterpolant_add
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γ₁ γ₂ : ιSrc → ℝ) (x : E) :
    rbfInterpolant distToSrc r (γ₁ + γ₂) x =
      rbfInterpolant distToSrc r γ₁ x + rbfInterpolant distToSrc r γ₂ x := by
  simp [rbfInterpolant, add_mul, Finset.sum_add_distrib]

@[simp, grind =]
theorem rbfInterpolant_neg
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γ : ιSrc → ℝ) (x : E) :
    rbfInterpolant distToSrc r (-γ) x = -rbfInterpolant distToSrc r γ x := by
  simp [rbfInterpolant, neg_mul]

@[simp, grind =]
theorem rbfInterpolant_sub
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γ₁ γ₂ : ιSrc → ℝ) (x : E) :
    rbfInterpolant distToSrc r (γ₁ - γ₂) x =
      rbfInterpolant distToSrc r γ₁ x - rbfInterpolant distToSrc r γ₂ x := by
  simp [rbfInterpolant, sub_mul, Finset.sum_sub_distrib]

@[simp, grind =]
theorem rbfInterpolant_smul
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (c : ℝ) (γ : ιSrc → ℝ) (x : E) :
    rbfInterpolant distToSrc r (c • γ) x = c * rbfInterpolant distToSrc r γ x := by
  simp [rbfInterpolant, mul_assoc, ← Finset.mul_sum]

/-- Compact-support localization: `rbfInterpolant` restricts without loss to any candidate subset
`Z : Finset ιSrc` outside which every node has distance at least its positive support radius. -/
theorem rbfInterpolant_eq_sum_of_support_subset
    {distToSrc : E → ιSrc → WithTop ℝ} {r : ιSrc → ℝ} (hr : ∀ j, 0 < r j)
    (γ : ιSrc → ℝ) (x : E) {Z : Finset ιSrc}
    (hZ : ∀ j, j ∉ Z → (r j : WithTop ℝ) ≤ distToSrc x j) :
    rbfInterpolant distToSrc r γ x = ∑ j ∈ Z, γ j * extWendlandRBF (distToSrc x j) (r j) := by
  rw [rbfInterpolant_def]
  refine (Finset.sum_subset (Finset.subset_univ Z) fun j _ hj ↦ ?_).symm
  rw [extWendlandRBF_eq_zero_of_le (hr j) (hZ j hj), mul_zero]

/-- Applying `rbfInterpMatrix` to $\gamma$ evaluates `rbfInterpolant` at the source nodes `xSrc`. -/
@[simp, grind =]
theorem rbfInterpMatrix_mulVec_apply
    (xSrc : ιSrc → E) (distToSrc : E → ιSrc → WithTop ℝ) (r γ : ιSrc → ℝ) (i : ιSrc) :
    (rbfInterpMatrix xSrc distToSrc r *ᵥ γ) i = rbfInterpolant distToSrc r γ (xSrc i) := by
  rw [Matrix.mulVec, dotProduct, rbfInterpolant_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rbfInterpMatrix_apply, mul_comm]

/-- Equivalence between the pointwise nodal interpolation constraints
$\Pi_f(x_i^{\mathrm{src}}) = f_i^{\mathrm{src}}$ and the linear system
$\Phi_{\mathrm{int}} \boldsymbol{\gamma} = \mathbf{f}^{\mathrm{src}}$. -/
theorem forall_rbfInterpolant_eq_iff_mulVec_eq
    (xSrc : ιSrc → E) (distToSrc : E → ιSrc → WithTop ℝ) (r γ fSrc : ιSrc → ℝ) :
    (∀ i, rbfInterpolant distToSrc r γ (xSrc i) = fSrc i) ↔
      rbfInterpMatrix xSrc distToSrc r *ᵥ γ = fSrc := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [rbfInterpMatrix_mulVec_apply]

/-- Applying `rbfEvalMatrix` to $\gamma$ evaluates `rbfInterpolant` at the destination nodes
`xDst`. -/
@[simp, grind =]
theorem rbfEvalMatrix_mulVec_apply
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r γ : ιSrc → ℝ) (i : ιDst) :
    (rbfEvalMatrix xDst distToSrc r *ᵥ γ) i = rbfInterpolant distToSrc r γ (xDst i) := by
  rw [Matrix.mulVec, dotProduct, rbfInterpolant_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rbfEvalMatrix_apply, mul_comm]

/-- Unique solvability of the RBF collocation system $\Phi_{\mathrm{int}} \boldsymbol{\gamma} =
\mathbf{f}^{\mathrm{src}}$ when $\det \Phi_{\mathrm{int}}$ is a unit. -/
theorem existsUnique_mulVec_eq_of_isUnit_det [DecidableEq ιSrc]
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r : ιSrc → ℝ}
    (hdet : IsUnit (rbfInterpMatrix xSrc distToSrc r).det) (fSrc : ιSrc → ℝ) :
    ∃! γ : ιSrc → ℝ, rbfInterpMatrix xSrc distToSrc r *ᵥ γ = fSrc := by
  have hu : IsUnit (rbfInterpMatrix xSrc distToSrc r) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  exact Function.Bijective.existsUnique ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu,
    Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩ fSrc

/-- Rescaled localized radial basis function interpolant
$\Pi_f^{\mathrm{res}}(x) = \Pi_f(x) / \Pi_1(x)$, normalizing the unrescaled RBF expansion by the
RBF interpolant of the constant unit field $g \equiv 1$. -/
noncomputable def rescaledRBFInterpolant
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γf γone : ιSrc → ℝ) (x : E) : ℝ :=
  rbfInterpolant distToSrc r γf x / rbfInterpolant distToSrc r γone x

/-- Definitional expansion of `Papers.«arxiv-2403.03665».rescaledRBFInterpolant`. -/
theorem rescaledRBFInterpolant_def
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γf γone : ιSrc → ℝ) (x : E) :
    rescaledRBFInterpolant distToSrc r γf γone x =
      rbfInterpolant distToSrc r γf x / rbfInterpolant distToSrc r γone x := rfl

@[simp, grind =]
theorem rescaledRBFInterpolant_zero_left
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γone : ιSrc → ℝ) (x : E) :
    rescaledRBFInterpolant distToSrc r 0 γone x = 0 := by simp [rescaledRBFInterpolant]

/-- Additivity of `rescaledRBFInterpolant` in the numerator weight vector. -/
@[simp, grind =]
theorem rescaledRBFInterpolant_add
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (γ₁ γ₂ γone : ιSrc → ℝ) (x : E) :
    rescaledRBFInterpolant distToSrc r (γ₁ + γ₂) γone x =
      rescaledRBFInterpolant distToSrc r γ₁ γone x +
        rescaledRBFInterpolant distToSrc r γ₂ γone x := by
  rw [rescaledRBFInterpolant_def, rescaledRBFInterpolant_def, rescaledRBFInterpolant_def,
    rbfInterpolant_add, add_div]

@[simp, grind =]
theorem rescaledRBFInterpolant_smul
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ) (c : ℝ) (γf γone : ιSrc → ℝ) (x : E) :
    rescaledRBFInterpolant distToSrc r (c • γf) γone x =
      c * rescaledRBFInterpolant distToSrc r γf γone x := by
  rw [rescaledRBFInterpolant_def, rescaledRBFInterpolant_def, rbfInterpolant_smul, mul_div_assoc]

/-- Evaluating `rescaledRBFInterpolant` with identical data and unit weight vectors yields $1$
at every point where the unit interpolant is nonzero. -/
theorem rescaledRBFInterpolant_self
    {distToSrc : E → ιSrc → WithTop ℝ} {r γone : ιSrc → ℝ} {x : E}
    (hne : rbfInterpolant distToSrc r γone x ≠ 0) :
    rescaledRBFInterpolant distToSrc r γone γone x = 1 := div_self hne

/-- Destination-grid evaluation vector of `rescaledRBFInterpolant` on target points `xDst`. -/
noncomputable def rescaledRBFEvalVec
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf γone : ιSrc → ℝ) : ιDst → ℝ :=
  fun i ↦ rescaledRBFInterpolant distToSrc r γf γone (xDst i)

/-- Definitional expansion of `Papers.«arxiv-2403.03665».rescaledRBFEvalVec`. -/
theorem rescaledRBFEvalVec_def
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf γone : ιSrc → ℝ) :
    rescaledRBFEvalVec xDst distToSrc r γf γone =
      fun i ↦ rescaledRBFInterpolant distToSrc r γf γone (xDst i) := rfl

@[simp, grind =]
theorem rescaledRBFEvalVec_apply
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf γone : ιSrc → ℝ) (i : ιDst) :
    rescaledRBFEvalVec xDst distToSrc r γf γone i =
      rescaledRBFInterpolant distToSrc r γf γone (xDst i) := rfl

/-- Matrix-vector quotient representation of `rescaledRBFEvalVec` via `rbfEvalMatrix`. -/
theorem rescaledRBFEvalVec_eq_evalMatrix_div
    (xDst : ιDst → E) (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf γone : ιSrc → ℝ) (i : ιDst) :
    rescaledRBFEvalVec xDst distToSrc r γf γone i =
      (rbfEvalMatrix xDst distToSrc r *ᵥ γf) i /
        (rbfEvalMatrix xDst distToSrc r *ᵥ γone) i := by
  rw [rescaledRBFEvalVec_apply, rescaledRBFInterpolant_def, rbfEvalMatrix_mulVec_apply,
    rbfEvalMatrix_mulVec_apply]

/-- If $\Phi_{\mathrm{int}} \boldsymbol{\gamma}_1 = \mathbf{1}$, then the unit RBF interpolant
evaluates to $1$ at every source node `xSrc i`. -/
theorem rbfInterpolant_node_eq_one_of_mulVec_eq_one
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r γone : ιSrc → ℝ}
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1) (i : ιSrc) :
    rbfInterpolant distToSrc r γone (xSrc i) = 1 :=
  (forall_rbfInterpolant_eq_iff_mulVec_eq xSrc distToSrc r γone (fun _ ↦ 1)).mpr hγone i

/-- Exact nodal interpolation for rescaled RL-RBF / RL-RBF-G: if $\gamma_f$ solves
$\Phi_{\mathrm{int}} \boldsymbol{\gamma}_f = \mathbf{f}^{\mathrm{src}}$ and $\gamma_1$ solves
$\Phi_{\mathrm{int}} \boldsymbol{\gamma}_1 = \mathbf{1}$, then
$\Pi_f^{\mathrm{res}}(x_i^{\mathrm{src}}) = f_i^{\mathrm{src}}$ at every source node. -/
theorem rescaledRBFInterpolant_node_eq
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r γf γone fSrc : ιSrc → ℝ}
    (hγf : rbfInterpMatrix xSrc distToSrc r *ᵥ γf = fSrc)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1) (i : ιSrc) :
    rescaledRBFInterpolant distToSrc r γf γone (xSrc i) = fSrc i := by
  rw [rescaledRBFInterpolant_def,
    (forall_rbfInterpolant_eq_iff_mulVec_eq xSrc distToSrc r γf fSrc).mpr hγf i,
    rbfInterpolant_node_eq_one_of_mulVec_eq_one hγone i, div_one]

/-- When $\Phi_{\mathrm{int}}$ has injective matrix-vector product, the collocation coefficient
vector $\gamma_c$ for any constant field $c$ satisfies $\gamma_c = c \cdot \gamma_1$. -/
theorem eq_smul_of_mulVec_eq_const
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r γone γc : ιSrc → ℝ} {c : ℝ}
    (hinj : Function.Injective (rbfInterpMatrix xSrc distToSrc r).mulVec)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1)
    (hγc : rbfInterpMatrix xSrc distToSrc r *ᵥ γc = fun _ ↦ c) :
    γc = c • γone := by
  apply hinj
  rw [hγc, Matrix.mulVec_smul, hγone]
  ext; simp

/-- Oscillation-free constant-field reproduction: when $\Phi_{\mathrm{int}}$ has injective
matrix-vector product, `rescaledRBFInterpolant` reproduces every constant field $c \in \mathbb{R}$
identically at every point $x$ where $\Pi_1(x) \ne 0$. -/
theorem rescaledRBFInterpolant_eq_const_of_mulVec_eq_const
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r γone γc : ιSrc → ℝ} {c : ℝ}
    (hinj : Function.Injective (rbfInterpMatrix xSrc distToSrc r).mulVec)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1)
    (hγc : rbfInterpMatrix xSrc distToSrc r *ᵥ γc = fun _ ↦ c)
    {x : E} (hne : rbfInterpolant distToSrc r γone x ≠ 0) :
    rescaledRBFInterpolant distToSrc r γc γone x = c := by
  rw [eq_smul_of_mulVec_eq_const hinj hγone hγc, rescaledRBFInterpolant_smul,
    rescaledRBFInterpolant_self hne, mul_one]

/-- Determinant-nonsingularity form of oscillation-free constant reproduction. -/
theorem rescaledRBFInterpolant_eq_const_of_isUnit_det [DecidableEq ιSrc]
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r γone γc : ιSrc → ℝ} {c : ℝ}
    (hdet : IsUnit (rbfInterpMatrix xSrc distToSrc r).det)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1)
    (hγc : rbfInterpMatrix xSrc distToSrc r *ᵥ γc = fun _ ↦ c)
    {x : E} (hne : rbfInterpolant distToSrc r γone x ≠ 0) :
    rescaledRBFInterpolant distToSrc r γc γone x = c :=
  rescaledRBFInterpolant_eq_const_of_mulVec_eq_const
    (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet))
    hγone hγc hne

/-- Partition-of-unity convex-hull enclosure: if all distances at $x$ are nonnegative, all support
radii are positive, $\Pi_1(x) > 0$, and $a\,\gamma_{1,j} \le \gamma_{f,j} \le b\,\gamma_{1,j}$ for
all $j$, then $\Pi_f^{\mathrm{res}}(x) \in [a, b]$. -/
theorem rescaledRBFInterpolant_mem_Icc_of_nonneg
    {distToSrc : E → ιSrc → WithTop ℝ} {r γf γone : ιSrc → ℝ} {x : E} {a b : ℝ}
    (hd : ∀ j, 0 ≤ distToSrc x j) (hr : ∀ j, 0 < r j)
    (hpos : 0 < rbfInterpolant distToSrc r γone x)
    (ha : ∀ j, a * γone j ≤ γf j) (hb : ∀ j, γf j ≤ b * γone j) :
    rescaledRBFInterpolant distToSrc r γf γone x ∈ Set.Icc a b := by
  have hlow : a * rbfInterpolant distToSrc r γone x ≤ rbfInterpolant distToSrc r γf x := by
    rw [rbfInterpolant_def, rbfInterpolant_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha j) (extWendlandRBF_nonneg (hd j) (hr j))
  have hhigh : rbfInterpolant distToSrc r γf x ≤ b * rbfInterpolant distToSrc r γone x := by
    rw [rbfInterpolant_def, rbfInterpolant_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb j) (extWendlandRBF_nonneg (hd j) (hr j))
  rw [rescaledRBFInterpolant_def]
  exact ⟨(le_div_iff₀ hpos).mpr hlow, (div_le_iff₀ hpos).mpr hhigh⟩

/-- Strict positivity of `rbfInterpolant` with nonnegative weights whenever at least one node with
strictly positive weight lies strictly inside its support radius. -/
theorem rbfInterpolant_pos_of_exists_lt
    {distToSrc : E → ιSrc → WithTop ℝ} {r γ : ιSrc → ℝ} {x : E}
    (hd : ∀ j, 0 ≤ distToSrc x j) (hr : ∀ j, 0 < r j) (hγ : ∀ j, 0 ≤ γ j)
    (hex : ∃ j, 0 < γ j ∧ distToSrc x j < (r j : WithTop ℝ)) :
    0 < rbfInterpolant distToSrc r γ x := by
  obtain ⟨j₀, hγ₀, hlt₀⟩ := hex
  rw [rbfInterpolant_def]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hγ j) (extWendlandRBF_nonneg (hd j) (hr j)))
    ⟨j₀, Finset.mem_univ j₀, mul_pos hγ₀ (extWendlandRBF_pos_of_lt (hd j₀) hlt₀)⟩

/-- Componentwise vector-valued rescaled localized RBF interpolant, transferring a multi-component
field by applying `rescaledRBFInterpolant` independently to each component index `c : ιComp` while
sharing the common unit-field denominator `γone`. -/
noncomputable def vecRescaledRBFInterpolant
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf : ιComp → ιSrc → ℝ) (γone : ιSrc → ℝ) (x : E) : ιComp → ℝ :=
  fun c ↦ rescaledRBFInterpolant distToSrc r (γf c) γone x

/-- Definitional expansion of `Papers.«arxiv-2403.03665».vecRescaledRBFInterpolant`. -/
theorem vecRescaledRBFInterpolant_def
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf : ιComp → ιSrc → ℝ) (γone : ιSrc → ℝ) (x : E) :
    vecRescaledRBFInterpolant distToSrc r γf γone x =
      fun c ↦ rescaledRBFInterpolant distToSrc r (γf c) γone x := rfl

@[simp, grind =]
theorem vecRescaledRBFInterpolant_apply
    (distToSrc : E → ιSrc → WithTop ℝ) (r : ιSrc → ℝ)
    (γf : ιComp → ιSrc → ℝ) (γone : ιSrc → ℝ) (x : E) (c : ιComp) :
    vecRescaledRBFInterpolant distToSrc r γf γone x c =
      rescaledRBFInterpolant distToSrc r (γf c) γone x := rfl

/-- Exact nodal interpolation for componentwise vector-valued rescaled RBF transfer. -/
theorem vecRescaledRBFInterpolant_node_eq
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r : ιSrc → ℝ}
    {γf : ιComp → ιSrc → ℝ} {γone : ιSrc → ℝ} {fSrc : ιSrc → ιComp → ℝ}
    (hγf : ∀ c, rbfInterpMatrix xSrc distToSrc r *ᵥ γf c = fun i ↦ fSrc i c)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1) (i : ιSrc) :
    vecRescaledRBFInterpolant distToSrc r γf γone (xSrc i) = fSrc i := by
  ext c; exact rescaledRBFInterpolant_node_eq (hγf c) hγone i

/-- Exact constant-vector reproduction for `vecRescaledRBFInterpolant`. -/
theorem vecRescaledRBFInterpolant_eq_const_of_mulVec_eq_const
    {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ} {r : ιSrc → ℝ}
    {γv : ιComp → ιSrc → ℝ} {γone : ιSrc → ℝ} {v : ιComp → ℝ}
    (hinj : Function.Injective (rbfInterpMatrix xSrc distToSrc r).mulVec)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1)
    (hγv : ∀ c, rbfInterpMatrix xSrc distToSrc r *ᵥ γv c = fun _ ↦ v c)
    {x : E} (hne : rbfInterpolant distToSrc r γone x ≠ 0) :
    vecRescaledRBFInterpolant distToSrc r γv γone x = v := by
  ext c; exact rescaledRBFInterpolant_eq_const_of_mulVec_eq_const hinj hγone (hγv c) hne

end RBFOperators

/-! ### 2B. Euclidean Specialization, Separation-Radius Bridge, and $2 \times 2$ Witness -/

section EuclideanRBF

/-- Standard metric/Euclidean point-to-source distance kernel `x, j ↦ (dist x (xSrc j) : WithTop ℝ)`
underlying classical unthresholded RL-RBF interpolation. -/
noncomputable def euclideanDistToSrc {ιSrc E : Type*} [Dist E]
    (xSrc : ιSrc → E) (x : E) (j : ιSrc) : WithTop ℝ :=
  (dist x (xSrc j) : WithTop ℝ)

/-- Definitional expansion of `Papers.«arxiv-2403.03665».euclideanDistToSrc`. -/
theorem euclideanDistToSrc_def {ιSrc E : Type*} [Dist E]
    (xSrc : ιSrc → E) (x : E) (j : ιSrc) :
    euclideanDistToSrc xSrc x j = (dist x (xSrc j) : WithTop ℝ) := rfl

@[simp, grind =]
theorem euclideanDistToSrc_apply {ιSrc E : Type*} [Dist E]
    (xSrc : ιSrc → E) (x : E) (j : ιSrc) :
    euclideanDistToSrc xSrc x j = (dist x (xSrc j) : WithTop ℝ) := rfl

/-- Norm-difference representation `d(x, x_j^{\mathrm{src}}) = ‖x - x_j^{\mathrm{src}}‖` on any
seminormed additive commutative group. -/
theorem euclideanDistToSrc_eq_norm_sub {ιSrc E : Type*} [SeminormedAddCommGroup E]
    (xSrc : ιSrc → E) (x : E) (j : ιSrc) :
    euclideanDistToSrc xSrc x j = (‖x - xSrc j‖ : WithTop ℝ) := by
  rw [euclideanDistToSrc_apply, dist_eq_norm]

/-- Vanishing self-distance of `euclideanDistToSrc` at every source node in a pseudo-metric
space. -/
theorem euclideanDistToSrc_self {ιSrc E : Type*} [PseudoMetricSpace E]
    (xSrc : ιSrc → E) (i : ιSrc) :
    euclideanDistToSrc xSrc (xSrc i) i = 0 := by simp [euclideanDistToSrc]

/-- Nonnegativity of `euclideanDistToSrc` on any pseudo-metric space. -/
theorem euclideanDistToSrc_nonneg {ιSrc E : Type*} [PseudoMetricSpace E]
    (xSrc : ιSrc → E) (x : E) (j : ιSrc) :
    0 ≤ euclideanDistToSrc xSrc x j := by
  rw [euclideanDistToSrc_apply]; exact_mod_cast dist_nonneg

/-- Unit diagonal entries of the Euclidean RBF collocation matrix on any pseudo-metric space. -/
theorem rbfInterpMatrix_euclidean_diag {ιSrc E : Type*} [PseudoMetricSpace E]
    (xSrc : ιSrc → E) (r : ιSrc → ℝ) (i : ιSrc) :
    rbfInterpMatrix xSrc (euclideanDistToSrc xSrc) r i i = 1 :=
  rbfInterpMatrix_diag_eq_one xSrc (euclideanDistToSrc_self xSrc) r i

/-- Separation-radius identity: for injective nodes `xSrc` and positive support radii bounded by
`2 * Metric.separationRadius (Set.range xSrc)`, no distinct nodes interact and the Euclidean RBF
interpolation matrix reduces to the identity matrix `1`. -/
theorem rbfInterpMatrix_eq_one_of_le_two_mul_separationRadius
    {ιSrc E : Type*} [DecidableEq ιSrc] [PseudoMetricSpace E]
    {xSrc : ιSrc → E} (hx : Function.Injective xSrc) {r : ιSrc → ℝ}
    (hr : ∀ j, 0 < r j ∧ r j ≤ 2 * Metric.separationRadius (Set.range xSrc)) :
    rbfInterpMatrix xSrc (euclideanDistToSrc xSrc) r = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · rw [rbfInterpMatrix_apply, euclideanDistToSrc_apply, extWendlandRBF_coe,
      Matrix.one_apply_ne hij]
    let X : Set E := Set.range xSrc
    have hmem : dist (xSrc i) (xSrc j) ∈
        (fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2} :=
      ⟨(⟨xSrc i, ⟨i, rfl⟩⟩, ⟨xSrc j, ⟨j, rfl⟩⟩),
        fun h ↦ hij (hx (congrArg Subtype.val h)), rfl⟩
    have hbdd : BddBelow ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) := by
      refine ⟨0, ?_⟩; rintro _ ⟨_, -, rfl⟩; exact dist_nonneg
    have hsep : 2 * Metric.separationRadius X ≤ dist (xSrc i) (xSrc j) := by
      rw [Metric.separationRadius_def, ← mul_assoc]; norm_num; exact csInf_le hbdd hmem
    exact wendlandRBF_eq_zero_of_le (hr j).1 ((hr j).2.trans hsep)

/-- Nonsingularity of the Euclidean RBF collocation matrix whenever all positive support radii lie
at or below twice the separation radius of an injective finite node configuration. -/
theorem isUnit_det_rbfInterpMatrix_of_le_two_mul_separationRadius
    {ιSrc E : Type*} [Fintype ιSrc] [DecidableEq ιSrc] [PseudoMetricSpace E]
    {xSrc : ιSrc → E} (hx : Function.Injective xSrc) {r : ιSrc → ℝ}
    (hr : ∀ j, 0 < r j ∧ r j ≤ 2 * Metric.separationRadius (Set.range xSrc)) :
    IsUnit (rbfInterpMatrix xSrc (euclideanDistToSrc xSrc) r).det := by
  rw [rbfInterpMatrix_eq_one_of_le_two_mul_separationRadius hx hr, Matrix.det_one]
  exact isUnit_one

private noncomputable def twoNodeEuclidean (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (if i = 0 then (0 : ℝ) else 1)

private lemma single_zero_eq_smul (a : ℝ) :
    EuclideanSpace.single (0 : Fin 2) a = a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext k; simp [PiLp.single_apply]

private lemma dist_single_zero_twoNode (s : ℝ) (j : Fin 2) :
    dist (EuclideanSpace.single (0 : Fin 2) s) (twoNodeEuclidean j) =
      |s - (if j = 0 then (0 : ℝ) else 1)| := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  rw [twoNodeEuclidean, single_zero_eq_smul s,
    single_zero_eq_smul (if j = 0 then (0 : ℝ) else 1), dist_eq_norm, ← sub_smul, norm_smul,
    Real.norm_eq_abs, hnorm, mul_one]

/-- Explicit overlapping-support $2 \times 2$ witness on `EuclideanSpace ℝ (Fin 2)` with nodes at
distance $1$ and common support radius $r = 2$:
1. The off-diagonal entry is $3 / 16 \in (0, 1)$, so node supports genuinely overlap
   ($\Phi_{\mathrm{int}} \ne I$).
2. $\det \Phi_{\mathrm{int}} = 1 - \phi(1, 2)^2 = 247 / 256 > 0$, so the overlapping linear system
   is uniquely solvable (`IsUnit det`).
3. For constant unit nodal data $\mathbf{1}$, the unique unrescaled RBF interpolant satisfies
   $\Pi_1(x_0) = \Pi_1(x_1) = 1$ at the nodes yet overshoots to
   $\Pi_1(x_{\mathrm{mid}}) = 81 / 76 \ne 1$ at the midpoint, whereas the rescaled RL-RBF
   interpolant satisfies $\Pi_1^{\mathrm{res}}(x_s) = 1$ identically along $s \in [0, 1]$. -/
theorem overlappingEuclideanFinTwo_witness :
    ∃ (xSrc : Fin 2 → EuclideanSpace ℝ (Fin 2)) (γone : Fin 2 → ℝ),
      let r : Fin 2 → ℝ := fun _ ↦ 2
      let d := euclideanDistToSrc xSrc
      let M := rbfInterpMatrix xSrc d r
      Function.Injective xSrc ∧
      dist (xSrc 0) (xSrc 1) = 1 ∧
      M 0 1 = 3 / 16 ∧ 0 < M 0 1 ∧ M 0 1 < 1 ∧
      M.det = 1 - wendlandRBF 1 2 ^ 2 ∧ 0 < M.det ∧ IsUnit M.det ∧
      M *ᵥ γone = (fun _ ↦ 1) ∧
      rbfInterpolant d r γone (EuclideanSpace.single 0 (1 / 2 : ℝ)) = 81 / 76 ∧
      rbfInterpolant d r γone (EuclideanSpace.single 0 (1 / 2 : ℝ)) ≠ 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        rescaledRBFInterpolant d r γone γone (EuclideanSpace.single 0 s) = 1) := by
  refine ⟨twoNodeEuclidean, fun _ ↦ (16 / 19 : ℝ), ?_⟩
  dsimp only
  have hinj : Function.Injective twoNodeEuclidean := by
    intro i j hij
    have hdist : dist (twoNodeEuclidean i) (twoNodeEuclidean j) = 0 := by simp [hij]
    rw [twoNodeEuclidean, dist_single_zero_twoNode] at hdist
    fin_cases i <;> fin_cases j <;> simp at hdist ⊢
  have hdist01 : dist (twoNodeEuclidean 0) (twoNodeEuclidean 1) = 1 := by
    have h0 : twoNodeEuclidean 0 = EuclideanSpace.single 0 0 := by simp [twoNodeEuclidean]
    rw [h0, dist_single_zero_twoNode]; norm_num
  have hw12 : wendlandRBF 1 2 = 3 / 16 := by rw [wendlandRBF_def]; norm_num
  have hM01 : rbfInterpMatrix twoNodeEuclidean (euclideanDistToSrc twoNodeEuclidean)
      (fun _ ↦ 2) 0 1 = 3 / 16 := by
    rw [rbfInterpMatrix_apply, euclideanDistToSrc_apply, hdist01, extWendlandRBF_coe, hw12]
  have hM10 : rbfInterpMatrix twoNodeEuclidean (euclideanDistToSrc twoNodeEuclidean)
      (fun _ ↦ 2) 1 0 = 3 / 16 := by
    rw [rbfInterpMatrix_apply, euclideanDistToSrc_apply, dist_comm, hdist01,
      extWendlandRBF_coe, hw12]
  have hdet : (rbfInterpMatrix twoNodeEuclidean (euclideanDistToSrc twoNodeEuclidean)
      (fun _ ↦ 2)).det = 1 - wendlandRBF 1 2 ^ 2 := by
    rw [Matrix.det_fin_two, rbfInterpMatrix_euclidean_diag, rbfInterpMatrix_euclidean_diag,
      hM01, hM10, hw12]; ring
  have hdet_pos : 0 < (rbfInterpMatrix twoNodeEuclidean (euclideanDistToSrc twoNodeEuclidean)
      (fun _ ↦ 2)).det := by rw [hdet, hw12]; norm_num
  have hmul : rbfInterpMatrix twoNodeEuclidean (euclideanDistToSrc twoNodeEuclidean)
      (fun _ ↦ 2) *ᵥ (fun _ : Fin 2 ↦ (16 / 19 : ℝ)) = fun _ ↦ 1 := by
    rw [funext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rbfInterpMatrix_euclidean_diag, hM01]
      norm_num
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hM10, rbfInterpMatrix_euclidean_diag]
      norm_num
  have hmid : rbfInterpolant (euclideanDistToSrc twoNodeEuclidean) (fun _ ↦ 2)
      (fun _ ↦ (16 / 19 : ℝ)) (EuclideanSpace.single 0 (1 / 2 : ℝ)) = 81 / 76 := by
    rw [rbfInterpolant_def, Fin.sum_univ_two, euclideanDistToSrc_apply, euclideanDistToSrc_apply,
      dist_single_zero_twoNode, dist_single_zero_twoNode, extWendlandRBF_coe, extWendlandRBF_coe,
      wendlandRBF_def, wendlandRBF_def]; norm_num
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      rescaledRBFInterpolant (euclideanDistToSrc twoNodeEuclidean) (fun _ ↦ 2)
        (fun _ ↦ (16 / 19 : ℝ)) (fun _ ↦ (16 / 19 : ℝ)) (EuclideanSpace.single 0 s) = 1 := by
    intro s hs
    refine rescaledRBFInterpolant_self (rbfInterpolant_pos_of_exists_lt
      (euclideanDistToSrc_nonneg twoNodeEuclidean _) (fun _ ↦ by norm_num)
      (fun _ ↦ by norm_num) ⟨0, by norm_num, ?_⟩).ne'
    rw [euclideanDistToSrc_apply, dist_single_zero_twoNode]
    simp only [↓reduceIte, sub_zero, abs_of_nonneg hs.1, WithTop.coe_lt_coe]
    linarith [hs.2]
  exact ⟨hinj, hdist01, hM01, by linarith, by linarith, hdet, hdet_pos,
    isUnit_iff_ne_zero.mpr hdet_pos.ne', hmul, hmid, by linarith, hseg⟩

end EuclideanRBF

/-! ### 3. $M$-th Nearest-Neighbor Distance and Localized Support Radii -/

section NearestNeighborRadius

private noncomputable def sortedDists {α : Type*} (S : Finset α) (d : α → WithTop ℝ) :
    List (WithTop ℝ) :=
  @Multiset.sort (WithTop ℝ) (S.val.map d) (· ≤ ·) (Classical.decRel _)
    inferInstance inferInstance inferInstance

private lemma length_sortedDists {α : Type*} (S : Finset α) (d : α → WithTop ℝ) :
    (sortedDists S d).length = S.card := by
  dsimp [sortedDists]
  rw [Multiset.length_sort, Multiset.card_map, Finset.card_val]

private lemma pairwise_sortedDists {α : Type*} (S : Finset α) (d : α → WithTop ℝ) :
    (sortedDists S d).Pairwise (· ≤ ·) :=
  @Multiset.pairwise_sort (WithTop ℝ) (S.val.map d) (· ≤ ·) (Classical.decRel _)
    inferInstance inferInstance inferInstance

/-- The $0$-indexed $M$-th smallest distance from a finite candidate set `S : Finset α` with
respect to `d : α → WithTop ℝ`, defaulting to $\top$ when `S.card ≤ M`. When a source node
$x_j^{\mathrm{src}} \in S$ has self-distance $0$ at index $0$, index $M \ge 1$ equals the $M$-th
nearest distinct neighbor of $x_j^{\mathrm{src}}$ in $S \setminus \{x_j^{\mathrm{src}}\}$. -/
noncomputable def mthNearestDist {α : Type*} (S : Finset α) (d : α → WithTop ℝ) (M : ℕ) :
    WithTop ℝ := by
  classical
  exact ((S.val.map d).sort (· ≤ ·)).getD M ⊤

/-- Definitional expansion of `Papers.«arxiv-2403.03665».mthNearestDist` via the sorted distance
multiset. -/
theorem mthNearestDist_def {α : Type*} (S : Finset α) (d : α → WithTop ℝ) (M : ℕ) :
    mthNearestDist S d M =
      (@Multiset.sort (WithTop ℝ) (S.val.map d) (· ≤ ·) (Classical.decRel _)
        inferInstance inferInstance inferInstance).getD M ⊤ := by
  classical
  unfold mthNearestDist
  congr!

private lemma mthNearestDist_eq_sortedDists_getD {α : Type*} (S : Finset α) (d : α → WithTop ℝ)
    (M : ℕ) :
    mthNearestDist S d M = (sortedDists S d).getD M ⊤ :=
  mthNearestDist_def S d M

/-- When `S.card ≤ M`, `mthNearestDist S d M` evaluates to $\top$. -/
theorem mthNearestDist_of_card_le {α : Type*} {S : Finset α} (d : α → WithTop ℝ) {M : ℕ}
    (hM : S.card ≤ M) :
    mthNearestDist S d M = ⊤ := by
  rw [mthNearestDist_eq_sortedDists_getD]
  exact List.getD_eq_default _ ⊤ ((length_sortedDists S d).trans_le hM)

@[simp, grind =]
theorem mthNearestDist_empty {α : Type*} (d : α → WithTop ℝ) (M : ℕ) :
    mthNearestDist (∅ : Finset α) d M = ⊤ :=
  mthNearestDist_of_card_le d (Nat.zero_le M)

/-- Monotonicity of `mthNearestDist S d` in the neighbor rank `M`. -/
theorem mthNearestDist_mono_index {α : Type*} (S : Finset α) (d : α → WithTop ℝ) :
    Monotone (mthNearestDist S d) := by
  intro M₁ M₂ hle
  rcases lt_or_ge M₂ S.card with hM₂ | hM₂
  · have h₂ : M₂ < (sortedDists S d).length := (length_sortedDists S d).symm ▸ hM₂
    have h₁ : M₁ < (sortedDists S d).length := lt_of_le_of_lt hle h₂
    rw [mthNearestDist_eq_sortedDists_getD, mthNearestDist_eq_sortedDists_getD,
      List.getD_eq_getElem _ ⊤ h₁, List.getD_eq_getElem _ ⊤ h₂]
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (pairwise_sortedDists S d) M₁ M₂ h₁ h₂ hlt
  · rw [mthNearestDist_of_card_le d hM₂]; exact le_top

/-- Attainment: whenever `M < S.card`, `mthNearestDist S d M` is achieved by some candidate
point `z ∈ S`. -/
theorem exists_mem_eq_mthNearestDist {α : Type*} {S : Finset α} (d : α → WithTop ℝ) {M : ℕ}
    (hM : M < S.card) :
    ∃ z ∈ S, d z = mthNearestDist S d M := by
  have hlt : M < (sortedDists S d).length := (length_sortedDists S d).symm ▸ hM
  rw [mthNearestDist_eq_sortedDists_getD, List.getD_eq_getElem _ ⊤ hlt]
  have hmemMap : (sortedDists S d)[M] ∈ S.val.map d :=
    (@Multiset.mem_sort (WithTop ℝ) ((sortedDists S d)[M]) (S.val.map d) (· ≤ ·)
      (Classical.decRel _) inferInstance inferInstance inferInstance).mp (List.getElem_mem hlt)
  obtain ⟨z, hz, hdz⟩ := Multiset.mem_map.mp hmemMap
  exact ⟨z, hz, hdz⟩

/-- Order-statistic count characterization: for `M < S.card` and any threshold `t : WithTop ℝ`,
`mthNearestDist S d M ≤ t` iff at least `M + 1` elements of `S` lie within distance `t`. -/
theorem mthNearestDist_le_iff {α : Type*} {S : Finset α} {d : α → WithTop ℝ} {M : ℕ}
    (hM : M < S.card) (t : WithTop ℝ) [DecidablePred fun z ↦ d z ≤ t] :
    mthNearestDist S d M ≤ t ↔ M + 1 ≤ (S.filter fun z ↦ d z ≤ t).card := by
  set L := sortedDists S d
  have hlen : L.length = S.card := length_sortedDists S d
  have hlt : M < L.length := hlen ▸ hM
  have hpw : L.Pairwise (· ≤ ·) := pairwise_sortedDists S d
  let p : WithTop ℝ → Bool := fun x ↦ @decide (x ≤ t) (Classical.decRel (· ≤ ·) x t)
  have hcard_eq : (S.filter fun z ↦ d z ≤ t).card = (L.filter p).length := by
    have hsort : (L : Multiset (WithTop ℝ)) = S.val.map d :=
      @Multiset.sort_eq (WithTop ℝ) (S.val.map d) (· ≤ ·) (Classical.decRel _)
        inferInstance inferInstance inferInstance
    let dp : DecidablePred (· ≤ t : WithTop ℝ → Prop) := fun x ↦ Classical.decRel (· ≤ ·) x t
    have h1 : (L.filter p).length =
        Multiset.card (@Multiset.filter (WithTop ℝ) (· ≤ t) dp L) := by
      rw [@Multiset.filter_coe (WithTop ℝ) (· ≤ t) dp L, Multiset.coe_card]
    rw [h1, hsort, Multiset.filter_map, Multiset.card_map, Finset.card_def, Finset.filter_val]
    congr!
  rw [mthNearestDist_eq_sortedDists_getD, List.getD_eq_getElem L ⊤ hlt, hcard_eq]
  refine ⟨fun hle ↦ ?_, fun hcnt ↦ ?_⟩
  · have hsplit : L = L.take (M + 1) ++ L.drop (M + 1) := (List.take_append_drop (M + 1) L).symm
    have htake_all : ∀ x ∈ L.take (M + 1), p x = true := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hk_take : k < M + 1 := by
        simpa [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hlt)] using hk
      have hkL : k < L.length := lt_of_lt_of_le hk_take (Nat.succ_le_of_lt hlt)
      rw [List.getElem_take]
      have hkM : L[k] ≤ L[M] := by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk_take) with rfl | hkm
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpw k M hkL hlt hkm
      simpa [p] using hkM.trans hle
    calc M + 1 = (L.take (M + 1)).length := by
            rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
      _ = ((L.take (M + 1)).filter p).length := by rw [List.filter_eq_self.mpr htake_all]
      _ ≤ ((L.take (M + 1)).filter p).length + ((L.drop (M + 1)).filter p).length :=
            Nat.le_add_right _ _
      _ = (L.filter p).length := by rw [← List.length_append, ← List.filter_append, ← hsplit]
  · by_contra hnot
    have hgt : t < L[M] := lt_of_not_ge hnot
    have hsplit : L = L.take M ++ L.drop M := (List.take_append_drop M L).symm
    have hdrop_none : ∀ x ∈ L.drop M, ¬ (p x = true) := by
      intro x hx hp
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
      have hkL : M + k < L.length := by rw [List.length_drop] at hk; omega
      rw [List.getElem_drop] at hp
      have hMk : L[M] ≤ L[M + k] := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp
        · exact List.pairwise_iff_getElem.mp hpw M (M + k) hlt hkL (Nat.lt_add_of_pos_right hkpos)
      exact (lt_of_le_of_lt (hMk.trans (by simpa [p] using hp)) hgt).false
    have hlen_le : (L.filter p).length ≤ M := by
      calc (L.filter p).length
          = ((L.take M).filter p).length + ((L.drop M).filter p).length := by
              rw [← List.length_append, ← List.filter_append, ← hsplit]
        _ = ((L.take M).filter p).length := by rw [List.filter_eq_nil_iff.mpr hdrop_none]; simp
        _ ≤ (L.take M).length := List.length_filter_le p _
        _ = M := by rw [List.length_take, Nat.min_eq_left hlt.le]
    omega

/-- Antitonicity under candidate-set refinement: enlarging `S₁ ⊆ S₂` never increases the $M$-th
nearest-neighbor distance, formalizing support-radius reduction under mesh refinement. -/
theorem mthNearestDist_anti_set {α : Type*} {S₁ S₂ : Finset α} (hsub : S₁ ⊆ S₂)
    (d : α → WithTop ℝ) (M : ℕ) :
    mthNearestDist S₂ d M ≤ mthNearestDist S₁ d M := by
  classical
  rcases lt_or_ge M S₁.card with hM₁ | hM₁
  · have hM₂ : M < S₂.card := lt_of_lt_of_le hM₁ (Finset.card_le_card hsub)
    set t := mthNearestDist S₁ d M
    exact (mthNearestDist_le_iff hM₂ t).mpr
      (((mthNearestDist_le_iff hM₁ t).mp le_rfl).trans
        (Finset.card_le_card (Finset.filter_subset_filter _ hsub)))
  · rw [mthNearestDist_of_card_le d hM₁]; exact le_top

/-- Monotonicity of `mthNearestDist` with respect to pointwise distance bounds on `S`
(for example replacing Euclidean distance by geodesic or thresholded distance). -/
theorem mthNearestDist_mono_dist {α : Type*} {S : Finset α} {d₁ d₂ : α → WithTop ℝ}
    (hd : ∀ z ∈ S, d₁ z ≤ d₂ z) (M : ℕ) :
    mthNearestDist S d₁ M ≤ mthNearestDist S d₂ M := by
  classical
  rcases lt_or_ge M S.card with hM | hM
  · set t := mthNearestDist S d₂ M
    have hsub : (S.filter fun z ↦ d₂ z ≤ t) ⊆ (S.filter fun z ↦ d₁ z ≤ t) := fun z hz ↦ by
      rw [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, (hd z hz.1).trans hz.2⟩
    exact (mthNearestDist_le_iff hM t).mpr
      (((mthNearestDist_le_iff hM t).mp le_rfl).trans (Finset.card_le_card hsub))
  · rw [mthNearestDist_of_card_le d₂ hM]; exact le_top

/-- When `x₀ ∈ S` has zero distance and all distances on `S` are nonnegative, the `0`-th
nearest-neighbor distance equals `0`. -/
theorem mthNearestDist_zero_of_mem {α : Type*} {S : Finset α} {x₀ : α}
    (hx₀ : x₀ ∈ S) {d : α → WithTop ℝ} (hd₀ : d x₀ = 0) (hd_nonneg : ∀ z ∈ S, 0 ≤ d z) :
    mthNearestDist S d 0 = 0 := by
  classical
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
  obtain ⟨z, hz, hdz⟩ := exists_mem_eq_mthNearestDist d hpos
  refine le_antisymm ?_ (hdz ▸ hd_nonneg z hz)
  rw [mthNearestDist_le_iff hpos 0]
  exact Finset.card_pos.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hd₀.le⟩⟩

/-- When `x₀ ∈ S` has zero distance and all distances on `S` are nonnegative, index `M + 1` on `S`
equals index `M` on `S.erase x₀` (reconciling $0$-indexed self-inclusion with $1$-indexed
distinct-neighbor counting). -/
theorem mthNearestDist_succ_eq_erase {α : Type*} [DecidableEq α] {S : Finset α} {x₀ : α}
    (hx₀ : x₀ ∈ S) {d : α → WithTop ℝ} (hd₀ : d x₀ = 0) (hd_nonneg : ∀ z ∈ S, 0 ≤ d z)
    (M : ℕ) :
    mthNearestDist S d (M + 1) = mthNearestDist (S.erase x₀) d M := by
  classical
  have hcard : S.card = (S.erase x₀).card + 1 := (Finset.card_erase_add_one hx₀).symm
  rcases lt_or_ge M (S.erase x₀).card with hM | hM
  · have hMS : M + 1 < S.card := by omega
    obtain ⟨z₁, hz₁, hdz₁⟩ := exists_mem_eq_mthNearestDist d hMS
    obtain ⟨z₂, hz₂, hdz₂⟩ := exists_mem_eq_mthNearestDist d hM
    have hnn₁ : 0 ≤ mthNearestDist S d (M + 1) := hdz₁ ▸ hd_nonneg z₁ hz₁
    have hnn₂ : 0 ≤ mthNearestDist (S.erase x₀) d M :=
      hdz₂ ▸ hd_nonneg z₂ (Finset.mem_of_mem_erase hz₂)
    have hiff : ∀ {t : WithTop ℝ}, 0 ≤ t →
        (M + 1 + 1 ≤ (S.filter fun z ↦ d z ≤ t).card ↔
          M + 1 ≤ ((S.erase x₀).filter fun z ↦ d z ≤ t).card) := by
      intro t ht
      have hx_filt : x₀ ∈ S.filter fun z ↦ d z ≤ t :=
        Finset.mem_filter.mpr ⟨hx₀, hd₀.symm ▸ ht⟩
      have hfc : (S.filter fun z ↦ d z ≤ t).card =
          ((S.erase x₀).filter fun z ↦ d z ≤ t).card + 1 := by
        rw [Finset.filter_erase, Finset.card_erase_add_one hx_filt]
      omega
    refine le_antisymm ?_ ?_
    · rw [mthNearestDist_le_iff hMS, hiff hnn₂, ← mthNearestDist_le_iff hM]
    · rw [mthNearestDist_le_iff hM, ← hiff hnn₁, ← mthNearestDist_le_iff hMS]
  · rw [mthNearestDist_of_card_le d hM, mthNearestDist_of_card_le d (by omega)]

/-- Magnified localized support radius $r = \alpha\,d_M$ for magnification factor
$\alpha \in \mathbb{R}$ and neighbor distance $d_M \in \mathbb{R}$. -/
def scaledSupportRadius (α dM : ℝ) : ℝ := α * dM

/-- Definitional expansion of `Papers.«arxiv-2403.03665».scaledSupportRadius`. -/
theorem scaledSupportRadius_def (α dM : ℝ) : scaledSupportRadius α dM = α * dM := rfl

@[simp, grind =]
theorem scaledSupportRadius_one_left (dM : ℝ) : scaledSupportRadius 1 dM = dM := one_mul dM

@[simp, grind =]
theorem scaledSupportRadius_zero_right (α : ℝ) : scaledSupportRadius α 0 = 0 := mul_zero α

/-- Increasing $\alpha$ enlarges `scaledSupportRadius α dM` whenever $0 \le d_M$. -/
theorem scaledSupportRadius_mono_left {dM : ℝ} (hd : 0 ≤ dM) :
    Monotone (fun α ↦ scaledSupportRadius α dM) :=
  fun _ _ hle ↦ mul_le_mul_of_nonneg_right hle hd

/-- Increasing $d_M$ enlarges `scaledSupportRadius α dM` whenever $0 \le \alpha$. -/
theorem scaledSupportRadius_mono_right {α : ℝ} (hα : 0 ≤ α) :
    Monotone (scaledSupportRadius α) :=
  fun _ _ hle ↦ mul_le_mul_of_nonneg_left hle hα

/-- For $\alpha \ge 1$ and $d_M \ge 0$, $d_M \le \mathrm{scaledSupportRadius}(\alpha, d_M)$. -/
theorem le_scaledSupportRadius_of_one_le {α dM : ℝ} (hα : 1 ≤ α) (hd : 0 ≤ dM) :
    dM ≤ scaledSupportRadius α dM := by simpa using scaledSupportRadius_mono_left hd hα

/-- Strict positivity of `scaledSupportRadius α dM` for $\alpha \ge 1$ and $d_M > 0$. -/
theorem scaledSupportRadius_pos {α dM : ℝ} (hα : 1 ≤ α) (hd : 0 < dM) :
    0 < scaledSupportRadius α dM := mul_pos (zero_lt_one.trans_le hα) hd

/-- Localized support radius computed from candidate set `S`, extended distance `d`, magnification
factor $\alpha$, and fallback cap `rMax` when the $M$-th neighbor distance is $\top$. -/
noncomputable def localizedSupportRadius {β : Type*}
    (S : Finset β) (d : β → WithTop ℝ) (α rMax : ℝ) (M : ℕ) : ℝ :=
  match mthNearestDist S d M with
  | ⊤ => rMax
  | (t : ℝ) => scaledSupportRadius α t

/-- Definitional expansion of `Papers.«arxiv-2403.03665».localizedSupportRadius`. -/
theorem localizedSupportRadius_def {β : Type*}
    (S : Finset β) (d : β → WithTop ℝ) (α rMax : ℝ) (M : ℕ) :
    localizedSupportRadius S d α rMax M =
      match mthNearestDist S d M with | ⊤ => rMax | (t : ℝ) => scaledSupportRadius α t := rfl

/-- Under candidate-set refinement `S₁ ⊆ S₂` with $0 \le \alpha$ and finite $M$-th neighbor
distance on `S₁`, the localized support radius shrinks monotonically:
`localizedSupportRadius S₂ d α rMax M ≤ localizedSupportRadius S₁ d α rMax M`. -/
theorem localizedSupportRadius_anti_set {β : Type*} {S₁ S₂ : Finset β} (hsub : S₁ ⊆ S₂)
    {d : β → WithTop ℝ} {α : ℝ} (hα : 0 ≤ α) (rMax : ℝ) {M : ℕ}
    (hfin : mthNearestDist S₁ d M ≠ ⊤) :
    localizedSupportRadius S₂ d α rMax M ≤ localizedSupportRadius S₁ d α rMax M := by
  have hle := mthNearestDist_anti_set hsub d M
  rw [localizedSupportRadius_def, localizedSupportRadius_def]
  cases h₁ : mthNearestDist S₁ d M with
  | top => exact False.elim (hfin h₁)
  | coe t₁ =>
    rw [h₁] at hle
    cases h₂ : mthNearestDist S₂ d M with
    | top => rw [h₂] at hle; simp at hle
    | coe t₂ =>
      rw [h₂] at hle
      exact scaledSupportRadius_mono_right hα (WithTop.coe_le_coe.mp hle)

end NearestNeighborRadius

/-! ### 4. Intergrid Relative $L^\infty$ Error Functional -/

section IntergridError

variable {ιDst ιSrc E : Type*} [Fintype ιDst]

/-- Relative discrete $L^\infty$ intergrid transfer error
$e_\infty = (\max_i |f_i^{\mathrm{dst}} - f(x_i^{\mathrm{dst}})|) /
(\max_i |f(x_i^{\mathrm{dst}})|)$ on destination points `xDst : ιDst → E`, defined via
`NumericalAnalysis.relativeLInfError`. -/
noncomputable def intergridRelLInfError
    (xDst : ιDst → E) (f : E → ℝ) (fDst : ιDst → ℝ) : ℝ :=
  NumericalAnalysis.relativeLInfError (fun i ↦ f (xDst i)) fDst

/-- Definitional expansion of `Papers.«arxiv-2403.03665».intergridRelLInfError`. -/
theorem intergridRelLInfError_def
    (xDst : ιDst → E) (f : E → ℝ) (fDst : ιDst → ℝ) :
    intergridRelLInfError xDst f fDst =
      NumericalAnalysis.relativeLInfError (fun i ↦ f (xDst i)) fDst := rfl

/-- Nonnegativity of the intergrid relative $L^\infty$ error. -/
theorem intergridRelLInfError_nonneg
    (xDst : ιDst → E) (f : E → ℝ) (fDst : ιDst → ℝ) :
    0 ≤ intergridRelLInfError xDst f fDst :=
  NumericalAnalysis.relativeLInfError_nonneg _ _

/-- Exact destination-grid samples achieve zero intergrid relative $L^\infty$ error. -/
@[simp, grind =]
theorem intergridRelLInfError_exact (xDst : ιDst → E) (f : E → ℝ) :
    intergridRelLInfError xDst f (fun i ↦ f (xDst i)) = 0 :=
  NumericalAnalysis.relativeLInfError_self _

/-- Explicit `Finset.sup'` quotient formula for `intergridRelLInfError` on a nonempty destination
mesh: $e_\infty = (\max_i |f_i^{\mathrm{dst}} - f(x_i^{\mathrm{dst}})|) /
(\max_i |f(x_i^{\mathrm{dst}})|)$. -/
theorem intergridRelLInfError_eq_sup'_div [Nonempty ιDst]
    (xDst : ιDst → E) (f : E → ℝ) (fDst : ιDst → ℝ) :
    intergridRelLInfError xDst f fDst =
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |fDst i - f (xDst i)|) /
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f (xDst i)|) := by
  rw [intergridRelLInfError_def, NumericalAnalysis.relativeLInfError_eq_sup'_div]
  congr 1
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  exact abs_sub_comm (f (xDst i)) (fDst i)

/-- When $f$ does not vanish identically on the destination grid, `intergridRelLInfError` vanishes
if and only if `fDst` agrees pointwise with `f ∘ xDst`. -/
theorem intergridRelLInfError_eq_zero_iff
    {xDst : ιDst → E} {f : E → ℝ} {fDst : ιDst → ℝ}
    (hf : ∃ i, f (xDst i) ≠ 0) :
    intergridRelLInfError xDst f fDst = 0 ↔ ∀ i, fDst i = f (xDst i) := by
  have hne : (fun i ↦ f (xDst i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hf; intro h0; exact hi (congrFun h0 i)
  rw [intergridRelLInfError_def, NumericalAnalysis.relativeLInfError_eq_zero_iff hne, funext_iff]

/-- Any constant field $f \equiv c$ has zero intergrid relative $L^\infty$ error under rescaled
RL-RBF / RL-RBF-G transfer whenever $\Phi_{\mathrm{int}}$ has injective matrix-vector product and
$\Pi_1$ is nonvanishing at all destination points. -/
theorem intergridRelLInfError_const_rescaled_eq_zero [Fintype ιSrc]
    (xDst : ιDst → E) {xSrc : ιSrc → E} {distToSrc : E → ιSrc → WithTop ℝ}
    {r γone γc : ιSrc → ℝ} {c : ℝ}
    (hinj : Function.Injective (rbfInterpMatrix xSrc distToSrc r).mulVec)
    (hγone : rbfInterpMatrix xSrc distToSrc r *ᵥ γone = fun _ ↦ 1)
    (hγc : rbfInterpMatrix xSrc distToSrc r *ᵥ γc = fun _ ↦ c)
    (hne : ∀ i, rbfInterpolant distToSrc r γone (xDst i) ≠ 0) :
    intergridRelLInfError xDst (fun _ ↦ c)
      (rescaledRBFEvalVec xDst distToSrc r γc γone) = 0 := by
  have heval : rescaledRBFEvalVec xDst distToSrc r γc γone = fun _ ↦ c := by
    ext i
    exact rescaledRBFInterpolant_eq_const_of_mulVec_eq_const hinj hγone hγc (hne i)
  rw [heval, intergridRelLInfError_exact]

end IntergridError

end Papers.arxiv_2403_03665

end
