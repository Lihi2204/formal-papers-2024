module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maede Ramazannejad, "Douglas-Rachford
   splitting algorithm for projected solution of quasi variational inequality with non-self
   constraint map", arXiv:2407.13367, https://arxiv.org/abs/2407.13367. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13367.Algorithm
public import Papers.arxiv_2407_13367.PlanarExamples

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Planar Regularity Bridges, Numerical Benchmark Convergence, and Sharpness Counterexamples

This module formalizes under standard Lean axioms the connection between the abstract
Hilbert-space splitting theory (`Preliminaries.lean`, `Algorithm.lean`) and the concrete planar
constructions (`PlanarExamples.lean`) from Maede Ramazannejad, *Douglas-Rachford splitting
algorithm for projected solution of quasi variational inequality with non-self constraint map*,
`arXiv:2407.13367` (`v1`), together with standing-assumption-compliant planar counterexamples
witnessing the exact domain and parameter hypotheses needed in Proposition 5 and Theorem 1.

1. **Hausdorff-Lipschitz versus projection-Lipschitz regularity on `example1Phi`**:
   `isHausdorffLipschitzOn_example1Phi`, `not_isProjLipschitzOn_example1Phi`, and
   `not_isProjLipschitzOn_one_example1Phi` certify on the abstract predicates
   `IsHausdorffLipschitzOn` and `IsProjLipschitzOn` that the tilted segment map `example1Phi` is
   Hausdorff $1$-Lipschitz on `example1SetC` yet fails projection $l$-Lipschitz continuity for
   every $l > 0$, proving strict irreversibility of `isHausdorffLipschitzOn_of_isProjLipschitzOn`.
2. **Global convergence and eight-iteration $10^{-8}$ accuracy on the benchmark problem**:
   `isProjLipschitzOn_ausselPhi`, `isProjectedQVISolWith_aussel_sol`,
   `isSplittingTriplex_aussel_sol`, `isProjectedQVISol_aussel_iff`,
   `isSplittingTriplex_aussel_iff`, and `aussel_alg1_convergence` instantiate the abstract
   uniqueness and Douglas–Rachford linear convergence theorems on `(ausselSetC, ausselOpT,
   ausselPhi)` at step size $\xi = 1 / L = 4$, proving convergence to
   $z^* = (2^{-7}, 2^{-7})$, $y^* = (0.12 \cdot 2^{-7}, 0)$, and $x^* = (1/2, 1/2)$ from any
   $x_0 \in C$ and $y_0 \in \mathbb{R}^2$. Using the exact closed-form trajectory of the
   iteration once the constraint projection enters its lower-corner clamping regime at $k = 2$,
   `aussel_table1_init1_accuracy`, `aussel_table1_init2_accuracy`, and
   `aussel_table1_init3_accuracy` verify that all three benchmark initializations achieve
   Euclidean error strictly below $10^{-8}$ in $x_8$, $z_8$, and $y_8$ at iteration $k = 8$.
3. **Standing-assumption-compliant planar counterexamples**:
   Using the diagonal planar operator `errataOpT` ($T(p_0, p_1) = (15 p_0, 17 p_1)$, $\mu = 15$,
   $L = 17$, `optimalReflectedModulus (17 / 15) = 1 / 4`), we establish three sharp negative
   results under all standing assumptions `(A1)`–`(A4)`:
   - `counterexample_prop5_outside_C`: when `(A4)` holds on $C$ rather than `Set.univ`, the
     splitting map $\rho$ need not be $\delta$-contractive on unrestricted $H \times H \times H$
     even when `(A2)` holds globally and the weight inequalities `(14)` hold strictly.
   - `counterexample_theorem1_uniqueness_without_param_bounds`: `(A1)`–`(A4)` together with
     $0 < \alpha < 1 - 2 L_{\xi T}$ do not imply uniqueness of the projected QVI solution when the
     coupling inequalities $2 l \le \beta \le \alpha L_{\xi T}$ are omitted.
   - `counterexample_theorem1_convergence_without_param_bounds`: `(A1)`–`(A4)` together with
     $0 < \alpha < 1 - 2 L_{\xi T}$, $x_0 \in C$, and unique existence of both the projected QVI
     solution and the splitting triplex do not imply convergence of `alg1X` or any geometric
     triplex-error bound with factor $\delta = \alpha + 2 L_{\xi T}$ when
     $2 l \le \beta \le \alpha L_{\xi T}$ is omitted.

## Main declarations

- `Papers.arxiv_2407_13367.isHausdorffLipschitzOn_example1Phi`,
  `Papers.arxiv_2407_13367.not_isProjLipschitzOn_example1Phi`,
  `Papers.arxiv_2407_13367.not_isProjLipschitzOn_one_example1Phi`:
  predicate-level regularity bridges for `example1SetC` and `example1Phi`.
- `Papers.arxiv_2407_13367.isProjLipschitzOn_ausselPhi`,
  `Papers.arxiv_2407_13367.isProjLipschitzOn_univ_ausselPhi`,
  `Papers.arxiv_2407_13367.isProjectedQVISolWith_aussel_sol`,
  `Papers.arxiv_2407_13367.isSplittingTriplex_aussel_sol`,
  `Papers.arxiv_2407_13367.isProjectedQVISol_aussel_iff`,
  `Papers.arxiv_2407_13367.isSplittingTriplex_aussel_iff`,
  `Papers.arxiv_2407_13367.aussel_alg1_convergence`:
  uniqueness and global linear convergence for `(ausselSetC, ausselOpT, ausselPhi)`.
- `Papers.arxiv_2407_13367.aussel_table1_init1_accuracy`,
  `Papers.arxiv_2407_13367.aussel_table1_init2_accuracy`,
  `Papers.arxiv_2407_13367.aussel_table1_init3_accuracy`:
  eight-iteration $< 10^{-8}$ accuracy certificates for all three benchmark initializations.
- `Papers.arxiv_2407_13367.errataOpT`,
  `Papers.arxiv_2407_13367.errataOffCPhi`,
  `Papers.arxiv_2407_13367.symSegmentC`,
  `Papers.arxiv_2407_13367.counterexample_prop5_outside_C`,
  `Papers.arxiv_2407_13367.counterexample_theorem1_uniqueness_without_param_bounds`,
  `Papers.arxiv_2407_13367.counterexample_theorem1_convergence_without_param_bounds`:
  standing-assumption-compliant planar counterexamples for domain and parameter sharpness.

## Source correspondence

Anchored to `main.tex` (`arXiv:2407.13367` (`v1`)):

- Section 3, Example 1 (`lines 299–316`, converse failure for Proposition 1 `\label{RelLipA4}`):
  `isHausdorffLipschitzOn_example1Phi`, `not_isProjLipschitzOn_example1Phi`,
  `not_isProjLipschitzOn_one_example1Phi`.
- Section 3.2, Example 2 (`lines 581–600`):
  `isProjLipschitzOn_ausselPhi`, `isProjLipschitzOn_univ_ausselPhi`,
  `isProjectedQVISolWith_aussel_sol`, `isProjectedQVISol_aussel_sol`,
  `isSplittingTriplex_aussel_sol`, `isProjectedQVISol_aussel_iff`,
  `isSplittingTriplex_aussel_iff`, `aussel_alg1_convergence`.
- Section 3.2, Table 1 (`lines 601–620`):
  `aussel_table1_init1_accuracy`, `aussel_table1_init2_accuracy`,
  `aussel_table1_init3_accuracy`.

## Formalization Notes

1. **Proposition 5 (`main.tex` lines 429–479, `arXiv:2407.13367` (`v1`))**:
   Because `(A4)` bounds $\|P_{\Phi(x)}(z) - P_{\Phi(y)}(z)\| \le l \|x - y\|$ only for $x, y \in C$
   (`main.tex` lines 268–270), the contraction inequality `(15)` holds on the
   closed forward-invariant subspace $H \times H \times C$ (`triplexNorm_splittingMap_sub_le` in
   `Algorithm.lean`) rather than unrestricted $H \times H \times H$. The theorem
   `counterexample_prop5_outside_C` exhibits concrete planar data satisfying `(A1)`, `(A2)` on all
   of $\mathbb{R}^2$, `(A3)` with $\mu = 15$ and $L = 17$, `(A4)` on $C$ with $l = 1 / 64$, and
   `(14)` with $\alpha = 1 / 4$ and $\beta = 1 / 32$, for which `(15)` fails at
   $w_1 = (0, 0, (0, 1))$ and $w_2 = (0, 0, (0, 2))$ ($25 \not\le 3 / 128$).
2. **Theorem 1 (`main.tex` lines 557–574, `arXiv:2407.13367` (`v1`))**:
   The statement displays only `(A1)`–`(A4)` and
   $\alpha < 1 - 2 \sqrt{(\gamma - 1) / (\gamma + 1)}$, whereas its proof (`line 573`) invokes
   `(15)` (`\eqref{DifRho}`), which also requires the Proposition 5 parameter bounds
   $2 l \le \beta \le \alpha L_{\xi T}$ (`(14)`) together with the Algorithm 1 initialization
   $x_0 \in C$ (`line 502`). Without $2 l \le \beta \le \alpha L_{\xi T}$:
   - `counterexample_theorem1_uniqueness_without_param_bounds` shows on $C = [0, 1] \times \{0\}$,
     $T(p_0, p_1) = (15 p_0, 17 p_1)$, and $\Phi(p) = \{p\}$ ($l = 1$, $\alpha = 1 / 4 < 1 / 2$)
     that every point of $C$ (in particular both $(0, 0)$ and $(1, 0)$) is a projected QVI solution;
   - `counterexample_theorem1_convergence_without_param_bounds` shows on
     $C = [-1, 1] \times \{0\}$, $T(p_0, p_1) = (15 p_0, 17 p_1)$, and $\Phi(p) = \{-p\}$
     ($l = 1$, $\alpha = 1 / 4 < 1 / 2$) that $(0, 0)$ is the unique projected QVI solution and
     $((0, 0), (0, 0), (0, 0))$ is the unique splitting triplex, yet starting from
     $x_0 = (1, 0) \in C$ and $y_0 = (0, 0)$, the sequence $x_k = ((-1)^k, 0)$ oscillates without
     converging and violates the $\delta^k = (3/4)^k$ triplex-error bound for every $\beta > 0$.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2407_13367

/-! ### Predicate Regularity Bridges for the Tilted-Segment Map -/

/-- The tilted line-segment constraint map `example1Phi` satisfies `IsHausdorffLipschitzOn` with
constant $1$ on `example1SetC`. -/
theorem isHausdorffLipschitzOn_example1Phi :
    IsHausdorffLipschitzOn 1 example1SetC example1Phi :=
  isHausdorffLipschitzOn_iff.mpr hausdorffEDist_example1Phi_le

/-- For every positive constant $l > 0$, `example1Phi` fails `IsProjLipschitzOn l` on
`example1SetC`. -/
theorem not_isProjLipschitzOn_example1Phi {l : ℝ} (hl : 0 < l) :
    ¬ IsProjLipschitzOn l example1SetC example1Phi := by
  rw [isProjLipschitzOn_iff]
  intro h
  obtain ⟨p, hp, q, hq, z, hlt⟩ := not_exists_proj_lipschitz_example1Phi hl
  exact not_le_of_gt hlt (h p hp q hq z)

/-- The tilted line-segment map `example1Phi` fails `IsProjLipschitzOn 1` on `example1SetC`,
showing that the converse of `isHausdorffLipschitzOn_of_isProjLipschitzOn` does not hold even for
nonempty compact convex planar segments. -/
theorem not_isProjLipschitzOn_one_example1Phi :
    ¬ IsProjLipschitzOn 1 example1SetC example1Phi :=
  not_isProjLipschitzOn_example1Phi zero_lt_one

/-! ### Global Uniqueness and Linear Convergence for the Planar Benchmark Problem -/

/-- The shifted-square constraint map `ausselPhi` satisfies `IsProjLipschitzOn (1 / 2 ^ 6)` on
all of $\mathbb{R}^2$. -/
theorem isProjLipschitzOn_univ_ausselPhi :
    IsProjLipschitzOn (1 / 2 ^ 6) Set.univ ausselPhi :=
  isProjLipschitzOn_iff.mpr fun x _ y _ z ↦ norm_nearestPointProj_ausselPhi_sub_le x y z

/-- The shifted-square constraint map `ausselPhi` satisfies `IsProjLipschitzOn (1 / 2 ^ 6)` on
`ausselSetC`. -/
theorem isProjLipschitzOn_ausselPhi :
    IsProjLipschitzOn (1 / 2 ^ 6) ausselSetC ausselPhi :=
  isProjLipschitzOn_iff.mpr fun x _ y _ z ↦ norm_nearestPointProj_ausselPhi_sub_le x y z

/-- The pair $((1/2, 1/2), (2^{-7}, 2^{-7}))$ solves the non-self constraint QVI
`IsProjectedQVISolWith ausselSetC ausselOpT ausselPhi`. -/
theorem isProjectedQVISolWith_aussel_sol :
    IsProjectedQVISolWith ausselSetC ausselOpT ausselPhi
      (vec2 (1 / 2) (1 / 2)) (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)) := by
  rw [isProjectedQVISolWith_iff_proj_eq_of_pos
    (nonempty_ausselPhi _) (isClosed_ausselPhi _) (convex_ausselPhi _) (by norm_num : (0 : ℝ) < 4),
    mem_metricProjSet_iff_eq_nearestPointProj
      nonempty_ausselSetC isClosed_ausselSetC convex_ausselSetC]
  exact ⟨nearestPointProj_ausselSetC_sol.symm,
    (nearestPointProj_ausselPhi_sol 4 (by norm_num)).symm⟩

/-- The point $(1/2, 1/2)$ is a projected solution of the QVI `(ausselSetC, ausselOpT, ausselPhi)`.
-/
theorem isProjectedQVISol_aussel_sol :
    IsProjectedQVISol ausselSetC ausselOpT ausselPhi (vec2 (1 / 2) (1 / 2)) :=
  isProjectedQVISol_iff.mpr ⟨vec2 (1 / 2 ^ 7) (1 / 2 ^ 7), isProjectedQVISolWith_aussel_sol⟩

/-- The triplex $((2^{-7}, 2^{-7}), (0.12 \cdot 2^{-7}, 0), (1/2, 1/2))$ solves the
Douglas–Rachford fixed-point system `IsSplittingTriplex ausselSetC ausselOpT ausselPhi 4`. -/
theorem isSplittingTriplex_aussel_sol :
    IsSplittingTriplex ausselSetC ausselOpT ausselPhi 4
      (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7),
       vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0,
       vec2 (1 / 2) (1 / 2)) := by
  have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun ausselOpT) :=
    isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz
      (by norm_num : (0 : ℝ) < 0.22) (by norm_num : (0 : ℝ) ≤ 0.25)
      isStronglyMonotoneOperator_ausselOpT norm_ausselOpT_sub_le
  have htrip := isSplittingTriplex_of_isProjectedQVISolWith
    nonempty_ausselSetC isClosed_ausselSetC convex_ausselSetC
    (fun x _ ↦ ⟨nonempty_ausselPhi x, isClosed_ausselPhi x, convex_ausselPhi x⟩)
    hmax (by norm_num : (0 : ℝ) < 4) isProjectedQVISolWith_aussel_sol
  rwa [sub_four_smul_ausselOpT_sol] at htrip

private lemma aussel_phi_regularity (p : EuclideanSpace ℝ (Fin 2)) (_ : p ∈ ausselSetC) :
    (ausselPhi p).Nonempty ∧ IsClosed (ausselPhi p) ∧ Convex ℝ (ausselPhi p) :=
  ⟨nonempty_ausselPhi p, isClosed_ausselPhi p, convex_ausselPhi p⟩

private lemma aussel_remark1_params :
    (0 : ℝ) < 0.22 ∧ (0 : ℝ) < 0.25 ∧ (0 : ℝ) < 1 / 2 ^ 6 ∧
      2 * (1 / 2 ^ 6 : ℝ) ≤ 1 / 32 ∧
      (1 / 32 : ℝ) ≤
        optimalReflectedModulus ((0.25 : ℝ) / 0.22) *
          optimalReflectedModulus ((0.25 : ℝ) / 0.22) ∧
      optimalReflectedModulus ((0.25 : ℝ) / 0.22) +
          2 * optimalReflectedModulus ((0.25 : ℝ) / 0.22) < 1 := by
  have hsq : optimalReflectedModulus ((0.25 : ℝ) / 0.22) ^ 2 = 3 / 47 := by
    rw [optimalReflectedModulus_def]
    have hfrac : (((0.25 : ℝ) / 0.22 - 1) / ((0.25 : ℝ) / 0.22 + 1)) = 3 / 47 := by norm_num
    rw [hfrac, Real.sq_sqrt (by norm_num)]
  have hrem := parametersAssums_of_remark1
    (μ := 0.22) (L := 0.25) (l := 1 / 2 ^ 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hsq]; norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith [hrem.2.2.2.1],
    hrem.2.2.2.2⟩

/-- Exact characterization of projected QVI solutions for `(ausselSetC, ausselOpT, ausselPhi)`:
$x \in \mathbb{R}^2$ solves `IsProjectedQVISol ausselSetC ausselOpT ausselPhi x` if and only if
$x = (1/2, 1/2)$. -/
theorem isProjectedQVISol_aussel_iff (x : EuclideanSpace ℝ (Fin 2)) :
    IsProjectedQVISol ausselSetC ausselOpT ausselPhi x ↔ x = vec2 (1 / 2) (1 / 2) := by
  obtain ⟨hμ, hL, hl, hlβ, hβα, hδ_lt⟩ := aussel_remark1_params
  obtain ⟨_, _, hx_uniq⟩ := existsUnique_isProjectedQVISol
    nonempty_ausselSetC isClosed_ausselSetC convex_ausselSetC aussel_phi_regularity
    hμ hL hl isStronglyMonotoneOperator_ausselOpT norm_ausselOpT_sub_le
    isProjLipschitzOn_ausselPhi hlβ hβα hδ_lt
  exact ⟨fun hx ↦ (hx_uniq x hx).trans (hx_uniq _ isProjectedQVISol_aussel_sol).symm,
    fun h ↦ h ▸ isProjectedQVISol_aussel_sol⟩

/-- Exact characterization of splitting fixed-point triplexes for `(ausselSetC, ausselOpT,
ausselPhi)` at step size $\xi = 4$: a triplex $w \in (\mathbb{R}^2)^3$ satisfies
`IsSplittingTriplex ausselSetC ausselOpT ausselPhi 4 w` if and only if
$w = ((2^{-7}, 2^{-7}), (0.12 \cdot 2^{-7}, 0), (1/2, 1/2))$. -/
theorem isSplittingTriplex_aussel_iff
    (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    IsSplittingTriplex ausselSetC ausselOpT ausselPhi 4 w ↔
      w = (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7),
           vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0,
           vec2 (1 / 2) (1 / 2)) := by
  obtain ⟨hμ, hL, hl, hlβ, hβα, hδ_lt⟩ := aussel_remark1_params
  have h4 : (4 : ℝ) = 1 / 0.25 := by norm_num
  obtain ⟨_, _, hw_uniq⟩ := existsUnique_isSplittingTriplex
    nonempty_ausselSetC isClosed_ausselSetC convex_ausselSetC aussel_phi_regularity
    hμ hL hl isStronglyMonotoneOperator_ausselOpT norm_ausselOpT_sub_le
    isProjLipschitzOn_ausselPhi hlβ hβα hδ_lt
  have hsol' : IsSplittingTriplex ausselSetC ausselOpT ausselPhi (1 / 0.25)
      (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7),
       vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0,
       vec2 (1 / 2) (1 / 2)) := h4 ▸ isSplittingTriplex_aussel_sol
  exact ⟨fun hw ↦ (hw_uniq w (h4 ▸ hw)).trans (hw_uniq _ hsol').symm,
    fun h ↦ h ▸ isSplittingTriplex_aussel_sol⟩

/-- Global linear convergence of the Douglas–Rachford splitting iteration on `(ausselSetC,
ausselOpT, ausselPhi)` at step size $\xi = 4$: for every initial $x_0 \in \mathrm{ausselSetC}$ and
$y_0 \in \mathbb{R}^2$, the sequences $z_{k+1}$, $y_k$, and $x_k$ converge to
$(2^{-7}, 2^{-7})$, $(0.12 \cdot 2^{-7}, 0)$, and $(1/2, 1/2)$ with geometric contraction rate
$3 L_{\xi T} = 3 \sqrt{3 / 47} < 1$ under weights $\alpha = \sqrt{3 / 47}$ and $\beta = 1 / 32$. -/
theorem aussel_alg1_convergence {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ ausselSetC)
    (y₀ : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun k ↦ alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1))
        Filter.atTop (nhds (vec2 (1 / 2 ^ 7) (1 / 2 ^ 7))) ∧
      Filter.Tendsto (alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀)
        Filter.atTop (nhds (vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0)) ∧
      Filter.Tendsto (alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀)
        Filter.atTop (nhds (vec2 (1 / 2) (1 / 2))) ∧
      ∀ k : ℕ,
        optimalReflectedModulus ((0.25 : ℝ) / 0.22) *
            ‖alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) -
              vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ +
          ‖alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k -
              vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ +
          (1 / 32 : ℝ) *
            ‖alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k - vec2 (1 / 2) (1 / 2)‖ ≤
          (optimalReflectedModulus ((0.25 : ℝ) / 0.22) +
              2 * optimalReflectedModulus ((0.25 : ℝ) / 0.22)) ^ k *
            (optimalReflectedModulus ((0.25 : ℝ) / 0.22) *
                ‖alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ 1 -
                  vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ +
              ‖y₀ - vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ +
              (1 / 32 : ℝ) * ‖x₀ - vec2 (1 / 2) (1 / 2)‖) := by
  obtain ⟨hμ, hL, hl, hlβ, hβα, hδ_lt⟩ := aussel_remark1_params
  obtain ⟨_, wStar, ⟨hwStar, _, hz_lim, hy_lim, hx_lim, hrate⟩, _⟩ :=
    theorem1_unique_and_convergence
      nonempty_ausselSetC isClosed_ausselSetC convex_ausselSetC aussel_phi_regularity
      hμ hL hl isStronglyMonotoneOperator_ausselOpT norm_ausselOpT_sub_le
      isProjLipschitzOn_ausselPhi hlβ hβα (by linarith) hx₀ y₀
  have h4 : (1 / 0.25 : ℝ) = 4 := by norm_num
  rw [h4] at hwStar hz_lim hy_lim hx_lim hrate
  have hw_eq := (isSplittingTriplex_aussel_iff wStar).mp hwStar
  subst hw_eq
  exact ⟨hz_lim, hy_lim, hx_lim, hrate⟩

/-! ### Closed-Form Clamped Trajectory and Eight-Iteration $< 10^{-8}$ Accuracy Certificates -/

private lemma alg1_aussel_step_ge (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (z0 z1 y0' : ℝ) {a b c d : ℝ}
    (hx : alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k = vec2 a b)
    (hy : alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k = vec2 c d)
    (hz0 : max (a / 2 ^ 6) (min (1 + a / 2 ^ 6) c) = z0)
    (hz1 : max (b / 2 ^ 6) (min (1 + b / 2 ^ 6) d) = z1)
    (hy' : (3 / 47 : ℝ) * (2 * z0 - c) = y0')
    (hz0_mem : z0 ∈ Set.Icc (0 : ℝ) 1) (hz1_mem : z1 ∈ Set.Icc (0 : ℝ) 1)
    (hsum : 1 ≤ z0 + z1) :
    alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 z0 z1 ∧
      alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 z0 z1 ∧
      alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 y0' 0 := by
  have hz : alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 z0 z1 := by
    rw [alg1Z_succ, hx, hy, nearestPointProj_ausselPhi]
    simp only [vec2_zero_apply, vec2_one_apply, hz0, hz1]
  refine ⟨hz, ?_, ?_⟩
  · rw [alg1X_succ, hz]
    exact nearestPointProj_ausselSetC_of_ge
      (by simpa using hz0_mem) (by simpa using hz1_mem) (by simpa using hsum)
  · rw [alg1Y_succ, hz, hy, vec2_smul, vec2_sub, reflectedOp_resolvent_ausselOpT_four]
    simp only [vec2_zero_apply, hy']

private lemma alg1_aussel_step_le (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ)
    (z0 z1 x0' x1' y0' : ℝ) {a b c d : ℝ}
    (hx : alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k = vec2 a b)
    (hy : alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k = vec2 c d)
    (hz0 : max (a / 2 ^ 6) (min (1 + a / 2 ^ 6) c) = z0)
    (hz1 : max (b / 2 ^ 6) (min (1 + b / 2 ^ 6) d) = z1)
    (hx0' : z0 + (1 - (z0 + z1)) / 2 = x0')
    (hx1' : z1 + (1 - (z0 + z1)) / 2 = x1')
    (hy' : (3 / 47 : ℝ) * (2 * z0 - c) = y0')
    (hz0_nn : 0 ≤ z0) (hz1_nn : 0 ≤ z1) (hsum : z0 + z1 ≤ 1) :
    alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 z0 z1 ∧
      alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 x0' x1' ∧
      alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 y0' 0 := by
  have hz : alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) = vec2 z0 z1 := by
    rw [alg1Z_succ, hx, hy, nearestPointProj_ausselPhi]
    simp only [vec2_zero_apply, vec2_one_apply, hz0, hz1]
  refine ⟨hz, ?_, ?_⟩
  · rw [alg1X_succ, hz, nearestPointProj_ausselSetC_of_le
      (by simpa using hz0_nn) (by simpa using hz1_nn) (by simpa using hsum)]
    simp only [vec2_zero_apply, vec2_one_apply, hx0', hx1']
  · rw [alg1Y_succ, hz, hy, vec2_smul, vec2_sub, reflectedOp_resolvent_ausselOpT_four]
    simp only [vec2_zero_apply, hy']

private lemma alg1_aussel_clamped_step (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) {e f : ℝ}
    (hx : alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k = vec2 (1 / 2 + e) (1 / 2 - e))
    (hy : alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k =
      vec2 ((0.12 : ℝ) * (1 / 2 ^ 7) + f) 0)
    (he : |e| ≤ 1 / 8)
    (hf_lo : -((0.12 : ℝ) * (1 / 2 ^ 7)) ≤ f) (hf_hi : f ≤ 1 / 256) :
    alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) =
        vec2 (1 / 2 ^ 7 + e / 64) (1 / 2 ^ 7 - e / 64) ∧
      alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) =
        vec2 (1 / 2 + e / 64) (1 / 2 - e / 64) ∧
      alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k + 1) =
        vec2 ((0.12 : ℝ) * (1 / 2 ^ 7) + ((3 / 1504 : ℝ) * e - (3 / 47 : ℝ) * f)) 0 ∧
      |e / 64| ≤ 1 / 8 ∧
      -((0.12 : ℝ) * (1 / 2 ^ 7)) ≤ (3 / 1504 : ℝ) * e - (3 / 47 : ℝ) * f ∧
      (3 / 1504 : ℝ) * e - (3 / 47 : ℝ) * f ≤ 1 / 256 := by
  obtain ⟨he_lo, he_hi⟩ := abs_le.mp he
  have hz0 : max ((1 / 2 + e) / 2 ^ 6)
      (min (1 + (1 / 2 + e) / 2 ^ 6) ((0.12 : ℝ) * (1 / 2 ^ 7) + f)) = 1 / 2 ^ 7 + e / 64 := by
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  have hz1 : max ((1 / 2 - e) / 2 ^ 6) (min (1 + (1 / 2 - e) / 2 ^ 6) 0) =
      1 / 2 ^ 7 - e / 64 := by
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  obtain ⟨hz_next, hx_next, hy_next⟩ :=
    alg1_aussel_step_le x₀ y₀ k
      (1 / 2 ^ 7 + e / 64) (1 / 2 ^ 7 - e / 64) (1 / 2 + e / 64) (1 / 2 - e / 64)
      ((0.12 : ℝ) * (1 / 2 ^ 7) + ((3 / 1504 : ℝ) * e - (3 / 47 : ℝ) * f))
      hx hy hz0 hz1 (by ring) (by ring) (by ring)
      (by linarith) (by linarith) (by linarith)
  exact ⟨hz_next, hx_next, hy_next, abs_le.mpr ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

private lemma alg1_aussel_clamped_iter (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) (k₀ : ℕ) {e f : ℝ}
    (hx : alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k₀ = vec2 (1 / 2 + e) (1 / 2 - e))
    (hy : alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ k₀ =
      vec2 ((0.12 : ℝ) * (1 / 2 ^ 7) + f) 0)
    (he : |e| ≤ 1 / 8)
    (hf_lo : -((0.12 : ℝ) * (1 / 2 ^ 7)) ≤ f) (hf_hi : f ≤ 1 / 256) :
    ∀ m : ℕ,
      let em := e / (64 : ℝ) ^ m
      let fm := (6 / 239 : ℝ) * em + (f - (6 / 239 : ℝ) * e) * (-3 / 47 : ℝ) ^ m
      alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k₀ + m) =
          vec2 (1 / 2 + em) (1 / 2 - em) ∧
        alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k₀ + m) =
          vec2 ((0.12 : ℝ) * (1 / 2 ^ 7) + fm) 0 ∧
        alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (k₀ + m + 1) =
          vec2 (1 / 2 ^ 7 + em / 64) (1 / 2 ^ 7 - em / 64) ∧
        |em| ≤ 1 / 8 ∧ -((0.12 : ℝ) * (1 / 2 ^ 7)) ≤ fm ∧ fm ≤ 1 / 256 := by
  intro m
  induction m with
  | zero =>
    dsimp only
    obtain ⟨hz1, _, _, _, _, _⟩ := alg1_aussel_clamped_step x₀ y₀ k₀ hx hy he hf_lo hf_hi
    have he0 : e / (64 : ℝ) ^ 0 = e := by ring
    have hf0 : (6 / 239 : ℝ) * (e / (64 : ℝ) ^ 0) +
        (f - (6 / 239 : ℝ) * e) * (-3 / 47 : ℝ) ^ 0 = f := by ring
    rw [Nat.add_zero, hf0, he0]
    exact ⟨hx, hy, hz1, he, hf_lo, hf_hi⟩
  | succ m ih =>
    dsimp only at ih ⊢
    obtain ⟨hxm, hym, _, hem, hfm_lo, hfm_hi⟩ := ih
    obtain ⟨_, hx_next, hy_next, he_next, hf_next_lo, hf_next_hi⟩ :=
      alg1_aussel_clamped_step x₀ y₀ (k₀ + m) hxm hym hem hfm_lo hfm_hi
    have hem_eq : (e / (64 : ℝ) ^ m) / 64 = e / (64 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
    have hfm_eq : (3 / 1504 : ℝ) * (e / (64 : ℝ) ^ m) -
        (3 / 47 : ℝ) * ((6 / 239 : ℝ) * (e / (64 : ℝ) ^ m) +
          (f - (6 / 239 : ℝ) * e) * (-3 / 47 : ℝ) ^ m) =
        (6 / 239 : ℝ) * (e / (64 : ℝ) ^ (m + 1)) +
          (f - (6 / 239 : ℝ) * e) * (-3 / 47 : ℝ) ^ (m + 1) := by
      rw [pow_succ, pow_succ]; ring
    rw [hem_eq] at hx_next he_next
    rw [hfm_eq] at hy_next hf_next_lo hf_next_hi
    rw [Nat.add_assoc k₀ m 1] at hx_next hy_next
    obtain ⟨hz_next2, _, _, _, _, _⟩ :=
      alg1_aussel_clamped_step x₀ y₀ (k₀ + (m + 1)) hx_next hy_next
        he_next hf_next_lo hf_next_hi
    exact ⟨hx_next, hy_next, hz_next2, he_next, hf_next_lo, hf_next_hi⟩

private lemma alg1_aussel_eight_accuracy_of_step2 (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) {e f : ℝ}
    (hx2 : alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ 2 = vec2 (1 / 2 + e) (1 / 2 - e))
    (hy2 : alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ 2 =
      vec2 ((0.12 : ℝ) * (1 / 2 ^ 7) + f) 0)
    (he : |e| ≤ 1 / 8)
    (hf_lo : -((0.12 : ℝ) * (1 / 2 ^ 7)) ≤ f) (hf_hi : f ≤ 1 / 256) :
    ‖alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ 8 - vec2 (1 / 2) (1 / 2)‖ <
        (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ 8 - vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ <
        (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ 8 -
          vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ < (10 : ℝ) ^ (-8 : ℤ) := by
  have h5 := alg1_aussel_clamped_iter x₀ y₀ 2 hx2 hy2 he hf_lo hf_hi 5
  have h6 := alg1_aussel_clamped_iter x₀ y₀ 2 hx2 hy2 he hf_lo hf_hi 6
  dsimp only at h5 h6
  obtain ⟨_, _, hz8, _⟩ := h5
  obtain ⟨hx8, hy8, _, _⟩ := h6
  obtain ⟨he_lo, he_hi⟩ := abs_le.mp he
  have hes_sq : (e / (64 : ℝ) ^ 6) ^ 2 ≤ ((1 / 8 : ℝ) / (64 : ℝ) ^ 6) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 8 : ℝ) / (64 : ℝ) ^ 6)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he56 : (e / (64 : ℝ) ^ 5) / 64 = e / (64 : ℝ) ^ 6 := by norm_num; ring
  refine ⟨?_, ?_, ?_⟩
  · change ‖alg1X ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (2 + 6) - vec2 (1 / 2) (1 / 2)‖ < _
    rw [hx8, vec2_sub, norm_vec2]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hdiff : (1 / 2 + e / (64 : ℝ) ^ 6 - 1 / 2) ^ 2 +
        (1 / 2 - e / (64 : ℝ) ^ 6 - 1 / 2) ^ 2 = 2 * (e / (64 : ℝ) ^ 6) ^ 2 := by ring
    rw [hdiff]
    have hnum : 2 * ((1 / 8 : ℝ) / (64 : ℝ) ^ 6) ^ 2 < ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 := by norm_num
    linarith
  · change ‖alg1Z ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (2 + 5 + 1) -
        vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ < _
    rw [hz8, he56, vec2_sub, norm_vec2]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hdiff : (1 / 2 ^ 7 + e / (64 : ℝ) ^ 6 - 1 / 2 ^ 7) ^ 2 +
        (1 / 2 ^ 7 - e / (64 : ℝ) ^ 6 - 1 / 2 ^ 7) ^ 2 = 2 * (e / (64 : ℝ) ^ 6) ^ 2 := by ring
    rw [hdiff]
    have hnum : 2 * ((1 / 8 : ℝ) / (64 : ℝ) ^ 6) ^ 2 < ((10 : ℝ) ^ (-8 : ℤ)) ^ 2 := by norm_num
    linarith
  · change ‖alg1Y ausselSetC ausselOpT ausselPhi 4 x₀ y₀ (2 + 6) -
        vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ < _
    rw [hy8, vec2_sub, norm_vec2]
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    set fm := (6 / 239 : ℝ) * (e / (64 : ℝ) ^ 6) +
      (f - (6 / 239 : ℝ) * e) * (-3 / 47 : ℝ) ^ 6
    have hsub : ((0.12 : ℝ) * (1 / 2 ^ 7) + fm - (0.12 : ℝ) * (1 / 2 ^ 7)) ^ 2 + (0 - 0) ^ 2 =
        fm ^ 2 := by ring
    rw [hsub]
    have hfm_abs : |fm| < (10 : ℝ) ^ (-8 : ℤ) := by
      dsimp only [fm]
      exact abs_lt.mpr ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩
    exact sq_lt_sq.mpr (by rwa [abs_of_pos (by norm_num : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ))])

/-- Eight-iteration $< 10^{-8}$ accuracy certificate for the Douglas–Rachford splitting iteration
on `(ausselSetC, ausselOpT, ausselPhi)` at step size $\xi = 4$ from initial points $x_0 = (0, 1)$
and $y_0 = (0, 1)$. -/
theorem aussel_table1_init1_accuracy :
    vec2 0 1 ∈ ausselSetC ∧
      ‖alg1X ausselSetC ausselOpT ausselPhi 4 (vec2 0 1) (vec2 0 1) 8 -
          vec2 (1 / 2) (1 / 2)‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Z ausselSetC ausselOpT ausselPhi 4 (vec2 0 1) (vec2 0 1) 8 -
          vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Y ausselSetC ausselOpT ausselPhi 4 (vec2 0 1) (vec2 0 1) 8 -
          vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ < (10 : ℝ) ^ (-8 : ℤ) := by
  refine ⟨by rw [mem_ausselSetC_iff]; simp, ?_⟩
  obtain ⟨_, hx1, hy1⟩ := alg1_aussel_step_ge (vec2 0 1) (vec2 0 1) 0 0 1 0 rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hx2, hy2⟩ := alg1_aussel_step_le (vec2 0 1) (vec2 0 1) 1
    0 (1 / 64) (1 / 2 + (-1 / 128)) (1 / 2 - (-1 / 128))
    ((0.12 : ℝ) * (1 / 2 ^ 7) + (-3 / 3200))
    hx1 hy1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact alg1_aussel_eight_accuracy_of_step2 (vec2 0 1) (vec2 0 1) hx2 hy2
    (by norm_num) (by norm_num) (by norm_num)

/-- Eight-iteration $< 10^{-8}$ accuracy certificate for the Douglas–Rachford splitting iteration
on `(ausselSetC, ausselOpT, ausselPhi)` at step size $\xi = 4$ from initial points $x_0 = (1, 0)$
and $y_0 = (1, 1)$. -/
theorem aussel_table1_init2_accuracy :
    vec2 1 0 ∈ ausselSetC ∧
      ‖alg1X ausselSetC ausselOpT ausselPhi 4 (vec2 1 0) (vec2 1 1) 8 -
          vec2 (1 / 2) (1 / 2)‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Z ausselSetC ausselOpT ausselPhi 4 (vec2 1 0) (vec2 1 1) 8 -
          vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Y ausselSetC ausselOpT ausselPhi 4 (vec2 1 0) (vec2 1 1) 8 -
          vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ < (10 : ℝ) ^ (-8 : ℤ) := by
  refine ⟨by rw [mem_ausselSetC_iff]; simp, ?_⟩
  obtain ⟨_, hx1, hy1⟩ := alg1_aussel_step_ge (vec2 1 0) (vec2 1 1) 0 1 1 (3 / 47) rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hx2, hy2⟩ := alg1_aussel_step_le (vec2 1 0) (vec2 1 1) 1
    (3 / 47) (1 / 64) (1 / 2 + 145 / 6016) (1 / 2 - 145 / 6016)
    ((0.12 : ℝ) * (1 / 2 ^ 7) + 22173 / 7068800)
    hx1 hy1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact alg1_aussel_eight_accuracy_of_step2 (vec2 1 0) (vec2 1 1) hx2 hy2
    (by norm_num) (by norm_num) (by norm_num)

/-- Eight-iteration $< 10^{-8}$ accuracy certificate for the Douglas–Rachford splitting iteration
on `(ausselSetC, ausselOpT, ausselPhi)` at step size $\xi = 4$ from initial points
$x_0 = (0.5, 0.75)$ and $y_0 = (0.5, 1)$. -/
theorem aussel_table1_init3_accuracy :
    vec2 0.5 0.75 ∈ ausselSetC ∧
      ‖alg1X ausselSetC ausselOpT ausselPhi 4 (vec2 0.5 0.75) (vec2 0.5 1) 8 -
          vec2 (1 / 2) (1 / 2)‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Z ausselSetC ausselOpT ausselPhi 4 (vec2 0.5 0.75) (vec2 0.5 1) 8 -
          vec2 (1 / 2 ^ 7) (1 / 2 ^ 7)‖ < (10 : ℝ) ^ (-8 : ℤ) ∧
      ‖alg1Y ausselSetC ausselOpT ausselPhi 4 (vec2 0.5 0.75) (vec2 0.5 1) 8 -
          vec2 ((0.12 : ℝ) * (1 / 2 ^ 7)) 0‖ < (10 : ℝ) ^ (-8 : ℤ) := by
  refine ⟨by rw [mem_ausselSetC_iff]; simp [mem_Icc]; norm_num, ?_⟩
  obtain ⟨_, hx1, hy1⟩ := alg1_aussel_step_ge (vec2 0.5 0.75) (vec2 0.5 1) 0
    (1 / 2) 1 (3 / 94) rfl rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hx2, hy2⟩ := alg1_aussel_step_le (vec2 0.5 0.75) (vec2 0.5 1) 1
    (3 / 94) (1 / 64) (1 / 2 + 49 / 6016) (1 / 2 - 49 / 6016)
    ((0.12 : ℝ) * (1 / 2 ^ 7) + 7773 / 7068800)
    hx1 hy1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact alg1_aussel_eight_accuracy_of_step2 (vec2 0.5 0.75) (vec2 0.5 1) hx2 hy2
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Standing-Assumption-Compliant Planar Counterexamples -/

/-- Diagonal linear operator $T(p_0, p_1) = (15\, p_0, 17\, p_1)$ on $\mathbb{R}^2$, which is
$15$-strongly monotone and $17$-Lipschitz continuous with rational optimal reflected-resolvent
contraction modulus $\sqrt{(17/15 - 1)/(17/15 + 1)} = 1 / 4$. -/
noncomputable def errataOpT (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (15 * p 0) (17 * p 1)

/-- Definitional formula for `errataOpT`. -/
theorem errataOpT_def (p : EuclideanSpace ℝ (Fin 2)) :
    errataOpT p = vec2 (15 * p 0) (17 * p 1) :=
  rfl

/-- First coordinate of `errataOpT p`. -/
@[simp, grind =]
theorem errataOpT_zero_apply (p : EuclideanSpace ℝ (Fin 2)) :
    errataOpT p 0 = 15 * p 0 :=
  rfl

/-- Second coordinate of `errataOpT p`. -/
@[simp, grind =]
theorem errataOpT_one_apply (p : EuclideanSpace ℝ (Fin 2)) :
    errataOpT p 1 = 17 * p 1 :=
  rfl

/-- Non-self constraint map on $\mathbb{R}^2$ equal to $\{0\}$ on `example1SetC` and
$\{100\, p\}$ outside `example1SetC`. -/
noncomputable def errataOffCPhi (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  @ite _ (p ∈ example1SetC) (Classical.propDecidable _) {0} {(100 : ℝ) • p}

/-- Definitional formula for `errataOffCPhi`. -/
theorem errataOffCPhi_def (p : EuclideanSpace ℝ (Fin 2)) :
    errataOffCPhi p =
      @ite _ (p ∈ example1SetC) (Classical.propDecidable _) {0} {(100 : ℝ) • p} :=
  rfl

/-- Value of `errataOffCPhi p` for $p \in \mathrm{example1SetC}$. -/
@[simp]
theorem errataOffCPhi_of_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ example1SetC) :
    errataOffCPhi p = {0} := by
  classical simp [errataOffCPhi, hp]

/-- Value of `errataOffCPhi p` for $p \notin \mathrm{example1SetC}$. -/
@[simp]
theorem errataOffCPhi_of_not_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ example1SetC) :
    errataOffCPhi p = {(100 : ℝ) • p} := by
  classical simp [errataOffCPhi, hp]

/-- Symmetric horizontal segment $[-1, 1] \times \{0\}$ in $\mathbb{R}^2$. -/
def symSegmentC : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 0}

/-- Explicit set-builder formula for `symSegmentC`. -/
theorem symSegmentC_def :
    symSegmentC = {p | p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 0} :=
  rfl

/-- Membership characterization for `symSegmentC`. -/
@[simp, grind =]
theorem mem_symSegmentC_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ symSegmentC ↔ p 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ p 1 = 0 :=
  Iff.rfl

private lemma isStronglyMonotoneOperator_errataOpT :
    IsStronglyMonotoneOperator 15 errataOpT := by
  rw [isStronglyMonotoneOperator_iff]
  intro p q
  have hp : p = vec2 (p 0) (p 1) := (vec2_eta p).symm
  have hq : q = vec2 (q 0) (q 1) := (vec2_eta q).symm
  rw [errataOpT_def, errataOpT_def, vec2_sub]
  conv_lhs => rw [hp, hq, vec2_sub, norm_vec2_sq]
  conv_rhs => rw [hp, hq, vec2_sub, inner_vec2]
  simp only [vec2_zero_apply, vec2_one_apply]
  nlinarith [sq_nonneg (p 1 - q 1)]

private lemma norm_errataOpT_sub_le (p q : EuclideanSpace ℝ (Fin 2)) :
    ‖errataOpT p - errataOpT q‖ ≤ 17 * ‖p - q‖ := by
  have hp : p = vec2 (p 0) (p 1) := (vec2_eta p).symm
  have hq : q = vec2 (q 0) (q 1) := (vec2_eta q).symm
  have hsq : ‖errataOpT p - errataOpT q‖ ^ 2 ≤ (17 * ‖p - q‖) ^ 2 := by
    rw [errataOpT_def, errataOpT_def, vec2_sub, norm_vec2_sq, mul_pow]
    conv_rhs => rw [hp, hq, vec2_sub, norm_vec2_sq]
    nlinarith [sq_nonneg (p 0 - q 0)]
  have hrhs : 0 ≤ 17 * ‖p - q‖ := mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith [norm_nonneg (errataOpT p - errataOpT q)]

private lemma optimalReflectedModulus_seventeen_div_fifteen :
    optimalReflectedModulus (17 / 15) = 1 / 4 := by
  rw [optimalReflectedModulus_def]
  have h : ((17 / 15 : ℝ) - 1) / (17 / 15 + 1) = (1 / 4 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

private lemma nearestPointProj_singleton_eq (q z : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj ({q} : Set (EuclideanSpace ℝ (Fin 2))) z = q := by
  symm
  rw [← mem_metricProjSet_iff_eq_nearestPointProj
      (Set.singleton_nonempty q) isClosed_singleton (convex_singleton q),
    Metric.mem_metricProjSet_iff_inner_le_zero (convex_singleton q)]
  refine ⟨rfl, fun y hy ↦ ?_⟩
  rw [mem_singleton_iff] at hy
  subst hy
  simp

private lemma resolvent_errataOpT_inv_seventeen (u : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.resolvent (MonotoneOperator.ofFun errataOpT) (1 / 17) u =
      vec2 ((17 / 32 : ℝ) * u 0) ((1 / 2 : ℝ) * u 1) := by
  have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun errataOpT) :=
    isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz
      (by norm_num : (0 : ℝ) < 15) (by norm_num : (0 : ℝ) ≤ 17)
      isStronglyMonotoneOperator_errataOpT norm_errataOpT_sub_le
  symm
  rw [hmax.eq_resolvent_iff (by norm_num : (0 : ℝ) < 1 / 17)]
  refine ⟨errataOpT (vec2 ((17 / 32 : ℝ) * u 0) ((1 / 2 : ℝ) * u 1)), rfl, ?_⟩
  rw [errataOpT_def, vec2_smul, vec2_add]
  exact ext_fin_two (by simp; ring) (by simp; ring)

private lemma reflectedOp_resolvent_errataOpT_inv_seventeen (u : EuclideanSpace ℝ (Fin 2)) :
    MonotoneOperator.reflectedOp
        (MonotoneOperator.resolvent (MonotoneOperator.ofFun errataOpT) (1 / 17)) u =
      vec2 ((1 / 16 : ℝ) * u 0) 0 := by
  rw [MonotoneOperator.reflectedOp_apply, resolvent_errataOpT_inv_seventeen, vec2_smul]
  refine ext_fin_two ?_ ?_
  · change (2 : ℝ) * ((17 / 32 : ℝ) * u 0) - u 0 = (1 / 16 : ℝ) * u 0
    ring
  · change (2 : ℝ) * ((1 / 2 : ℝ) * u 1) - u 1 = 0
    ring

private lemma nonempty_symSegmentC : symSegmentC.Nonempty :=
  ⟨0, by simp [mem_symSegmentC_iff]⟩

private lemma isClosed_symSegmentC : IsClosed symSegmentC := by
  rw [symSegmentC_def]
  exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const)

private lemma convex_symSegmentC : Convex ℝ symSegmentC := by
  intro p hp q hq a b ha hb hab
  rw [mem_symSegmentC_iff] at hp hq ⊢
  refine ⟨(convex_Icc (-1 : ℝ) 1) hp.1 hq.1 ha hb hab, ?_⟩
  change a * p 1 + b * q 1 = 0
  rw [hp.2, hq.2]; ring

/-- Planar counterexample showing that when projection Lipschitz continuity of $\Phi$ holds on $C$
rather than on all of $H$, `splittingMap C T Φ (1 / L)` need not be contractive on unrestricted
$H \times H \times H$ even when every $\Phi(p)$ ($p \in H$) is nonempty, closed, and convex, $T$
is $\mu$-strongly monotone and $L$-Lipschitz ($\mu = 15$, $L = 17$), and
$2 l \le \beta \le \alpha L_{\xi T}$ with $\alpha + 2 L_{\xi T} < 1$ holds. -/
theorem counterexample_prop5_outside_C :
    (example1SetC.Nonempty ∧ IsClosed example1SetC ∧ Convex ℝ example1SetC) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        (errataOffCPhi p).Nonempty ∧ IsClosed (errataOffCPhi p) ∧ Convex ℝ (errataOffCPhi p)) ∧
      ((0 : ℝ) < 15 ∧ (0 : ℝ) < 17 ∧ IsStronglyMonotoneOperator 15 errataOpT ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2), ‖errataOpT x - errataOpT y‖ ≤ 17 * ‖x - y‖) ∧
      ((0 : ℝ) < 1 / 64 ∧ IsProjLipschitzOn (1 / 64) example1SetC errataOffCPhi) ∧
      (2 * (1 / 64 : ℝ) ≤ 1 / 32 ∧
        (1 / 32 : ℝ) ≤ (1 / 4) * optimalReflectedModulus (17 / 15) ∧
        (1 / 4 : ℝ) + 2 * optimalReflectedModulus (17 / 15) < 1) ∧
      ¬ (triplexNorm (1 / 4) (1 / 32)
            (splittingMap example1SetC errataOpT errataOffCPhi (1 / 17) (0, 0, vec2 0 1) -
              splittingMap example1SetC errataOpT errataOffCPhi (1 / 17) (0, 0, vec2 0 2)) ≤
          (1 / 4 + 2 * optimalReflectedModulus (17 / 15)) *
            triplexNorm (1 / 4) (1 / 32) ((0, 0, vec2 0 1) - (0, 0, vec2 0 2))) := by
  refine ⟨⟨nonempty_example1SetC, isClosed_example1SetC, convex_example1SetC⟩, ?_,
    ⟨by norm_num, by norm_num, isStronglyMonotoneOperator_errataOpT, norm_errataOpT_sub_le⟩,
    ⟨by norm_num, ?_⟩, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ example1SetC
    · rw [errataOffCPhi_of_mem hp]
      exact ⟨Set.singleton_nonempty 0, isClosed_singleton, convex_singleton 0⟩
    · rw [errataOffCPhi_of_not_mem hp]
      exact ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
  · rw [isProjLipschitzOn_iff]
    intro x hx y hy z
    rw [errataOffCPhi_of_mem hx, errataOffCPhi_of_mem hy, sub_self, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  · rw [optimalReflectedModulus_seventeen_div_fifteen]
    norm_num
  · have hnot1 : vec2 0 1 ∉ example1SetC := by simp [mem_example1SetC_iff]
    have hnot2 : vec2 0 2 ∉ example1SetC := by simp [mem_example1SetC_iff]
    have hJ1 : MonotoneOperator.resolvent
        (VariationalAnalysis.convexNormalCone (errataOffCPhi (vec2 0 1))) (1 / 17) 0 =
        vec2 0 100 := by
      rw [errataOffCPhi_of_not_mem hnot1, vec2_smul,
        MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
          (Set.singleton_nonempty _) isClosed_singleton (convex_singleton _)
          (by norm_num : (0 : ℝ) < 1 / 17),
        nearestPointProj_singleton_eq]
      exact ext_fin_two (by simp) (by simp)
    have hJ2 : MonotoneOperator.resolvent
        (VariationalAnalysis.convexNormalCone (errataOffCPhi (vec2 0 2))) (1 / 17) 0 =
        vec2 0 200 := by
      rw [errataOffCPhi_of_not_mem hnot2, vec2_smul,
        MonotoneOperator.resolvent_convexNormalCone_eq_nearestPointProj
          (Set.singleton_nonempty _) isClosed_singleton (convex_singleton _)
          (by norm_num : (0 : ℝ) < 1 / 17),
        nearestPointProj_singleton_eq]
      exact ext_fin_two (by simp) (by simp; norm_num)
    have hPC0 : Metric.nearestPointProj example1SetC 0 = 0 :=
      Metric.nearestPointProj_of_mem (by rw [← vec2_zero, mem_example1SetC_iff]; simp)
    have hmap1 : splittingMap example1SetC errataOpT errataOffCPhi (1 / 17) (0, 0, vec2 0 1) =
        (vec2 0 100, 0, 0) := by
      rw [splittingMap_def]
      dsimp only
      rw [hJ1, hPC0, sub_zero, vec2_smul, reflectedOp_resolvent_errataOpT_inv_seventeen]
      simp [vec2_zero]
    have hmap2 : splittingMap example1SetC errataOpT errataOffCPhi (1 / 17) (0, 0, vec2 0 2) =
        (vec2 0 200, 0, 0) := by
      rw [splittingMap_def]
      dsimp only
      rw [hJ2, hPC0, sub_zero, vec2_smul, reflectedOp_resolvent_errataOpT_inv_seventeen]
      simp [vec2_zero]
    rw [hmap1, hmap2, optimalReflectedModulus_seventeen_div_fifteen, triplexNorm_def,
      triplexNorm_def]
    dsimp only [Prod.fst_sub, Prod.snd_sub]
    have hn100 : Real.sqrt (0 ^ 2 + (100 - 200 : ℝ) ^ 2) = 100 := by
      have h : (0 ^ 2 + (100 - 200 : ℝ) ^ 2) = 100 ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num)]
    have hn1 : Real.sqrt (0 ^ 2 + (1 - 2 : ℝ) ^ 2) = 1 := by
      have h : (0 ^ 2 + (1 - 2 : ℝ) ^ 2) = 1 ^ 2 := by norm_num
      rw [h, Real.sqrt_sq (by norm_num)]
    rw [vec2_sub, vec2_sub, norm_vec2, norm_vec2]
    simp only [sub_self, norm_zero, hn100, hn1]
    norm_num

/-- Planar counterexample showing that nonempty-closed-convexity of $C$ and every $\Phi(p)$,
$\mu$-strong monotonicity and $L$-Lipschitz continuity of $T$ ($\mu = 15$, $L = 17$), projection
$l$-Lipschitz continuity of $\Phi$ ($l = 1$), and $0 < \alpha < 1 - 2 L_{\xi T}$ ($\alpha = 1 / 4$)
do not imply uniqueness of the projected QVI solution when the coupling bounds
$2 l \le \beta \le \alpha L_{\xi T}$ are omitted. -/
theorem counterexample_theorem1_uniqueness_without_param_bounds :
    (example1SetC.Nonempty ∧ IsClosed example1SetC ∧ Convex ℝ example1SetC) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        ({p} : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
          IsClosed ({p} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          Convex ℝ ({p} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ((0 : ℝ) < 15 ∧ (0 : ℝ) < 17 ∧ IsStronglyMonotoneOperator 15 errataOpT ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2), ‖errataOpT x - errataOpT y‖ ≤ 17 * ‖x - y‖) ∧
      ((0 : ℝ) < 1 ∧ IsProjLipschitzOn 1 example1SetC (fun p ↦ {p}) ∧
        IsProjLipschitzOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun p ↦ {p})) ∧
      ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 - 2 * optimalReflectedModulus (17 / 15)) ∧
      IsProjectedQVISol example1SetC errataOpT (fun p ↦ {p}) (vec2 0 0) ∧
      IsProjectedQVISol example1SetC errataOpT (fun p ↦ {p}) (vec2 1 0) ∧
      vec2 0 0 ≠ vec2 1 0 ∧
      ¬ ∃! x : EuclideanSpace ℝ (Fin 2),
        IsProjectedQVISol example1SetC errataOpT (fun p ↦ {p}) x := by
  have hlip_univ :
      IsProjLipschitzOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun p ↦ {p}) := by
    rw [isProjLipschitzOn_iff]
    intro x _ y _ z
    rw [nearestPointProj_singleton_eq, nearestPointProj_singleton_eq, one_mul]
  have hsol_of_mem : ∀ p ∈ example1SetC,
      IsProjectedQVISol example1SetC errataOpT (fun q ↦ {q}) p := by
    intro p hp
    refine isProjectedQVISol_iff.mpr ⟨p, isProjectedQVISolWith_iff.mpr ?_⟩
    refine ⟨Metric.self_mem_metricProjSet hp, rfl, fun y hy ↦ ?_⟩
    rw [mem_singleton_iff] at hy
    subst hy
    simp
  have h0 : IsProjectedQVISol example1SetC errataOpT (fun q ↦ {q}) (vec2 0 0) :=
    hsol_of_mem (vec2 0 0) (by rw [mem_example1SetC_iff]; simp)
  have h1 : IsProjectedQVISol example1SetC errataOpT (fun q ↦ {q}) (vec2 1 0) :=
    hsol_of_mem (vec2 1 0) (by rw [mem_example1SetC_iff]; simp)
  have hne : vec2 0 0 ≠ vec2 1 0 := by rw [Ne, vec2_eq_iff]; norm_num
  refine ⟨⟨nonempty_example1SetC, isClosed_example1SetC, convex_example1SetC⟩,
    fun p ↦ ⟨Set.singleton_nonempty p, isClosed_singleton, convex_singleton p⟩,
    ⟨by norm_num, by norm_num, isStronglyMonotoneOperator_errataOpT, norm_errataOpT_sub_le⟩,
    ⟨zero_lt_one,
      isProjLipschitzOn_iff.mpr fun x _ y _ z ↦ isProjLipschitzOn_iff.mp hlip_univ x trivial y
        trivial z,
      hlip_univ⟩,
    ⟨by norm_num, by rw [optimalReflectedModulus_seventeen_div_fifteen]; norm_num⟩,
    h0, h1, hne, ?_⟩
  rintro ⟨xStar, _, hx_uniq⟩
  exact hne ((hx_uniq _ h0).trans (hx_uniq _ h1).symm)

/-- Planar counterexample showing that even when $C$ and every $\Phi(p)$ are nonempty, closed, and
convex, $T$ is $\mu$-strongly monotone and $L$-Lipschitz ($\mu = 15$, $L = 17$), $\Phi$ is
projection $l$-Lipschitz on both $C$ and `Set.univ` ($l = 1$), $0 < \alpha < 1 - 2 L_{\xi T}$ holds
($\alpha = 1 / 4$), $x_0 \in C$, and both the projected QVI solution and the splitting fixed-point
triplex exist uniquely, omitting $2 l \le \beta \le \alpha L_{\xi T}$ allows `alg1X` to oscillate
as $((-1)^k, 0)$ without converging and to violate the $\delta^k$ geometric triplex-error bound for
every $\beta > 0$. -/
theorem counterexample_theorem1_convergence_without_param_bounds :
    (symSegmentC.Nonempty ∧ IsClosed symSegmentC ∧ Convex ℝ symSegmentC) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2),
        ({-p} : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
          IsClosed ({-p} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          Convex ℝ ({-p} : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      ((0 : ℝ) < 15 ∧ (0 : ℝ) < 17 ∧ IsStronglyMonotoneOperator 15 errataOpT ∧
        ∀ x y : EuclideanSpace ℝ (Fin 2), ‖errataOpT x - errataOpT y‖ ≤ 17 * ‖x - y‖) ∧
      ((0 : ℝ) < 1 ∧ IsProjLipschitzOn 1 symSegmentC (fun p ↦ {-p}) ∧
        IsProjLipschitzOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun p ↦ {-p})) ∧
      ((0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 - 2 * optimalReflectedModulus (17 / 15)) ∧
      (∃! x : EuclideanSpace ℝ (Fin 2),
        IsProjectedQVISol symSegmentC errataOpT (fun p ↦ {-p}) x) ∧
      IsSplittingTriplex symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (0, 0, 0) ∧
      vec2 1 0 ∈ symSegmentC ∧
      (∀ k : ℕ,
        alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k =
          vec2 ((-1 : ℝ) ^ k) 0) ∧
      (¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
        Filter.Tendsto (alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0)
          Filter.atTop (nhds xStar)) ∧
      ∀ β : ℝ, 0 < β →
        ∃ k : ℕ,
          (1 / 4 + 2 * optimalReflectedModulus (17 / 15)) ^ k *
              ((1 / 4 : ℝ) *
                  ‖alg1Z symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 1 - 0‖ +
                ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ +
                β * ‖vec2 1 0 - 0‖) <
            (1 / 4 : ℝ) *
                ‖alg1Z symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 (k + 1) - 0‖ +
              ‖alg1Y symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k - 0‖ +
              β * ‖alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k - 0‖ := by
  have hlip_univ :
      IsProjLipschitzOn 1 (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun p ↦ {-p}) := by
    rw [isProjLipschitzOn_iff]
    intro x _ y _ z
    rw [nearestPointProj_singleton_eq, nearestPointProj_singleton_eq, neg_sub_neg,
      norm_sub_rev y x, one_mul]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ symSegmentC := by simp [mem_symSegmentC_iff]
  have h0_solWith : IsProjectedQVISolWith symSegmentC errataOpT (fun p ↦ {-p}) 0 0 := by
    refine isProjectedQVISolWith_iff.mpr ⟨Metric.self_mem_metricProjSet h0_mem, by simp, ?_⟩
    intro y hy
    rw [neg_zero, mem_singleton_iff] at hy
    subst hy
    simp
  have huniq_qvi : ∃! x : EuclideanSpace ℝ (Fin 2),
      IsProjectedQVISol symSegmentC errataOpT (fun p ↦ {-p}) x := by
    refine ⟨0, isProjectedQVISol_iff.mpr ⟨0, h0_solWith⟩, ?_⟩
    rintro x ⟨z, hxz⟩
    rw [isProjectedQVISolWith_iff] at hxz
    obtain ⟨hproj, hz_mem, -⟩ := hxz
    rw [mem_singleton_iff] at hz_mem
    subst hz_mem
    have hx_mem : x ∈ symSegmentC := Metric.metricProjSet_subset symSegmentC (-x) hproj
    have hneg_mem : -x ∈ symSegmentC := by
      rw [mem_symSegmentC_iff] at hx_mem ⊢
      exact ⟨⟨by change -1 ≤ -x 0; linarith [hx_mem.1.2],
        by change -x 0 ≤ 1; linarith [hx_mem.1.1]⟩,
        by change -x 1 = 0; linarith [hx_mem.2]⟩
    rw [Metric.metricProjSet_eq_singleton_of_mem hneg_mem, mem_singleton_iff] at hproj
    have htwo : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hproj
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0)
      (htwo.trans (smul_zero (2 : ℝ)).symm)
  have hmax : MonotoneOperator.IsMaximalMonotone (MonotoneOperator.ofFun errataOpT) :=
    isMaximalMonotone_ofFun_of_stronglyMonotone_lipschitz
      (by norm_num : (0 : ℝ) < 15) (by norm_num : (0 : ℝ) ≤ 17)
      isStronglyMonotoneOperator_errataOpT norm_errataOpT_sub_le
  have htrip0 : IsSplittingTriplex symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (0, 0, 0) := by
    have h := isSplittingTriplex_of_isProjectedQVISolWith
      nonempty_symSegmentC isClosed_symSegmentC convex_symSegmentC
      (fun p _ ↦ ⟨Set.singleton_nonempty (-p), isClosed_singleton, convex_singleton (-p)⟩)
      hmax (by norm_num : (0 : ℝ) < 1 / 17) h0_solWith
    have hT0 : (0 : EuclideanSpace ℝ (Fin 2)) - (1 / 17 : ℝ) • errataOpT 0 = 0 := by
      rw [errataOpT_def]; simp [vec2_zero]
    rwa [hT0] at h
  have hx0_mem : vec2 1 0 ∈ symSegmentC := by rw [mem_symSegmentC_iff]; simp
  have hx_iter : ∀ k : ℕ,
      alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k =
        vec2 ((-1 : ℝ) ^ k) 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [alg1X_succ, alg1Z_succ, ih, nearestPointProj_singleton_eq, vec2_neg, neg_zero]
      have hpow : -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      rw [hpow]
      have hmem : vec2 ((-1 : ℝ) ^ (k + 1)) 0 ∈ symSegmentC := by
        rw [mem_symSegmentC_iff]
        refine ⟨?_, rfl⟩
        simp only [vec2_zero_apply, mem_Icc]
        have habs : |(-1 : ℝ) ^ (k + 1)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
        exact abs_le.mp habs.le
      exact Metric.nearestPointProj_of_mem hmem
  have hnot_conv : ¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
      Filter.Tendsto (alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0)
        Filter.atTop (nhds xStar) := by
    rintro ⟨xStar, hx_lim⟩
    have hx_succ : Filter.Tendsto
        (fun k ↦ alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 (k + 1))
        Filter.atTop (nhds xStar) :=
      (tendsto_add_atTop_iff_nat 1).mpr hx_lim
    have hdiff_zero : Filter.Tendsto
        (fun k ↦ ‖alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 (k + 1) -
          alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k‖)
        Filter.atTop (nhds 0) := by
      simpa using (hx_succ.sub hx_lim).norm
    have hnorm_two : ∀ k : ℕ,
        ‖alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 (k + 1) -
          alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k‖ = 2 := by
      intro k
      rw [hx_iter (k + 1), hx_iter k, vec2_sub, norm_vec2]
      have hsq : ((-1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ k) ^ 2 + (0 - 0) ^ 2 = (2 : ℝ) ^ 2 := by
        have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
        rw [pow_succ]
        linear_combination 4 * h1
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop (nhds 0) := by
      rw [← funext hnorm_two]
      exact hdiff_zero
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
    norm_num at h20
  refine ⟨⟨nonempty_symSegmentC, isClosed_symSegmentC, convex_symSegmentC⟩,
    fun p ↦ ⟨Set.singleton_nonempty (-p), isClosed_singleton, convex_singleton (-p)⟩,
    ⟨by norm_num, by norm_num, isStronglyMonotoneOperator_errataOpT, norm_errataOpT_sub_le⟩,
    ⟨zero_lt_one,
      isProjLipschitzOn_iff.mpr fun x _ y _ z ↦ isProjLipschitzOn_iff.mp hlip_univ x trivial y
        trivial z,
      hlip_univ⟩,
    ⟨by norm_num, by rw [optimalReflectedModulus_seventeen_div_fifteen]; norm_num⟩,
    huniq_qvi, htrip0, hx0_mem, hx_iter, hnot_conv, ?_⟩
  intro β hβ
  by_contra h_all
  push Not at h_all
  apply hnot_conv
  refine ⟨0, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  set C₀ : ℝ :=
    (1 / 4 : ℝ) * ‖alg1Z symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 1 - 0‖ +
      ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ + β * ‖vec2 1 0 - 0‖
  have hle : ∀ k : ℕ,
      ‖alg1X symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k - 0‖ ≤
        ((3 / 4 : ℝ) ^ k * C₀) / β := by
    intro k
    refine (le_div_iff₀ hβ).mpr ?_
    have hk := h_all k
    rw [optimalReflectedModulus_seventeen_div_fifteen] at hk
    have h34 : (1 / 4 : ℝ) + 2 * (1 / 4) = 3 / 4 := by norm_num
    rw [h34] at hk
    have hz_nn : 0 ≤ (1 / 4 : ℝ) *
        ‖alg1Z symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 (k + 1) - 0‖ :=
      mul_nonneg (by norm_num) (norm_nonneg _)
    have hy_nn : 0 ≤
        ‖alg1Y symSegmentC errataOpT (fun p ↦ {-p}) (1 / 17) (vec2 1 0) 0 k - 0‖ :=
      norm_nonneg _
    linarith
  have hlim_rhs : Filter.Tendsto (fun k : ℕ ↦ ((3 / 4 : ℝ) ^ k * C₀) / β)
      Filter.atTop (nhds 0) := by
    simpa using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num : (3 / 4 : ℝ) < 1)).mul_const C₀).div_const β
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle hlim_rhs

end Papers.arxiv_2407_13367
