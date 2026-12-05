module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Xu, Bo Jiang, Ya-Feng Liu, Anthony
   Man-Cho So, "A Riemannian Alternating Descent Ascent Algorithmic Framework for
   Nonconvex-Linear Minimax Problems on Riemannian Manifolds", arXiv:2409.19588,
   https://arxiv.org/abs/2409.19588, DOI: https://doi.org/10.1287/moor.2025.1055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2409_19588.Applications
public import Papers.arxiv_2409_19588.Complexity
public import Papers.arxiv_2409_19588.Descent

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Source Discrepancy Counterexamples

This module constructs self-contained counterexamples verifying four discrepancies in Xu, Jiang,
Liu, and So (`arXiv:2409.19588`, *Mathematics of Operations Research*, 2026, compiled source
`RADA-arxiv-2026-version.tex`) under standard Lean axioms, each satisfying all standing
assumptions of the paper.

## Main declarations

* `mkRealIndicatorProblem`, `mkQuadSmoothness`: one-dimensional `MinimaxProblem ℝ ℝ` and
  `SmoothnessAssumptions` builders using `VariationalAnalysis.charIndicator {(1 : ℝ)}`.
* `erratum1Problem`, `erratum1Sequence`, `erratum1_theorem2_zero_KBound`: counterexample showing
  that $K = K_1 + K_2$ can evaluate to $0$ while the clamped threshold $\max\{K, 1\} = 1$ holds.
* `erratum2Bump`, `erratum2Retraction`, `erratum2Problem`, `erratum2Smoothness`,
  `erratum2_lemma5_uncapped_t1`: counterexample with a $C^2$ retraction where an uncapped initial
  step size leaves the retraction ball bundle and violates the one-step descent bound.
* `erratum3Problem`, `erratum3Smoothness`, `erratum3_cLam_missing_c1`: counterexample on a flat
  quadratic problem where omitting the Armijo factor $c_1$ from $c_\lambda$ violates sufficient
  decrease for every $x' \in \mathbb{R}$, whereas restoring $c_1$ makes sufficient decrease hold.
* `erratum4_exists_gamma_ignores_dual`, `erratum4_def1a_exists_gamma_vacuous`: proof that an
  existential $\gamma > 0$ in the $\varepsilon$-RGS definition drops dual stationarity for every
  $\varepsilon > 0$ by compactness of $\mathrm{dom}\,h$, illustrated on `sphereSPCAProblem` at
  the global dual minimizer `(e₂, -e₂)` where universal-$\gamma$ `MinimaxProblem.IsEpsRGS`
  fails for every $\varepsilon < 1$.

## Source correspondence

All references below refer to the compiled manuscript `RADA-arxiv-2026-version.tex`
(`arXiv:2409.19588`):

* **Section 3.2, Theorem 2** (`\label{Theorem complexity minmax}`, eq. `(26)`, lines 605–611;
  proof lines 681–696; Algorithm 1 line 469): `erratum1_theorem2_zero_KBound`.
* **Section 4, Algorithm 3** (`\label{Algorithm multiBB}`, eqs. `(40)`–`(41)`, lines 799 and 819),
  **Section 4.1, Lemma 5** (`\label{lemma RGD 1}`, eq. `(64)`, lines 1064–1096), and
  **Proposition 2** (`\label{lemma RADA-RGD}`, lines 1099–1104): `erratum2_lemma5_uncapped_t1`.
* **Section 4.1, display formula for $c_\lambda$ of Algorithm 3** (line 1115) and **sufficient
  decrease eq. `(13)`**: `erratum3_cLam_missing_c1`.
* **Section 3.2, Definition 1(a)** (`\label{stationarypoint}`, lines 546–549, contrasted with
  Theorem 2 proof line 613): `erratum4_exists_gamma_ignores_dual`,
  `erratum4_def1a_exists_gamma_vacuous`.

## Formalization Notes

1. **Zero complexity bound at $K = 0$** (Section 3.2, Theorem 2, eq. `(26)`, lines 605–611; proof
   lines 681–696; Algorithm 1 line 469): when $\beta_1 = 0$ and
   $\Phi_1(x_1) - \Phi^* + \Upsilon = 0$, the threshold $K = K_1 + K_2$ evaluates to $0$, leaving
   the 1-based range $\{1, \dots, K\}$ empty, while the clamped bound $\max\{K, 1\} = 1$ succeeds
   at $\hat{k} = 1$ (repaired in `Complexity.lean`).
2. **Uncapped initial inner step size at $t = 1$** (Section 4, Algorithm 3, eqs. `(40)`–`(41)`,
   lines 799 and 819; Section 4.1, Lemma 5, eq. `(64)`, lines 1064–1096; Proposition 2, lines
   1099–1104): because Algorithm 3 does not enforce
   $\zeta_{k, 1} \|\mathrm{grad}\,\Phi_k(x_k)\| \le \zeta_{\max}$, the initial trial tangent
   vector at $t = 1$ can leave the retraction ball bundle $\mathcal{V}$, causing backtracking to
   trigger and the resulting step to violate Lemma 5's descent bound `(64)` (repaired in
   `RadaRGD.lean`).
3. **Omitted Armijo factor $c_1$ in $c_\lambda$** (Section 4.1, display formula for $c_\lambda$ of
   Algorithm 3, line 1115; sufficient decrease eq. `(13)`): the
   formula for $c_\lambda$ omits the Armijo factor $c_1 \in (0, 1)$, so even with the flat
   retraction $\mathrm{R}_x(v) = x + v$ and the cap
   $\zeta_{1,1}\|\mathrm{grad}\,\Phi_1(x_1)\| \le \zeta_{\max}$ satisfied, the sufficient
   decrease inequality `(13)` fails without $c_1$ and holds once $c_1$ is restored (repaired in
   `RadaRGD.lean`).
4. **Existential $\gamma > 0$ quantifier in Definition 1(a)** (Section 3.2, Definition 1(a), lines
   546–549): writing "there exists a constant $\gamma > 0$" makes
   the dual proximal residual $\gamma^{-1}\|y - \mathrm{prox}_{\gamma h}(y + \gamma\mathcal{A}(x))\|
   \le 2R / \gamma$ arbitrarily small as $\gamma \to +\infty$, discarding dual stationarity for
   every $\varepsilon > 0$ (repaired in `Defs.lean` and `Complexity.lean` using the universal
   quantifier $\forall \gamma > 0$ actually proved in Theorem 2, line 613).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Common One-Dimensional Ingredients on `ℝ` -/

private theorem isProper_charIndicator_singleton_one :
    TauCeti.IsProper (VariationalAnalysis.charIndicator {(1 : ℝ)}) := by
  rw [TauCeti.isProper_def]
  exact ⟨VariationalAnalysis.charIndicator_ne_bot _, 1, by
    rw [VariationalAnalysis.charIndicator_of_mem (mem_singleton (1 : ℝ))]
    exact EReal.coe_ne_top 0⟩

private theorem convex_epigraph_charIndicator_singleton_one :
    Convex ℝ {p : ℝ × ℝ | VariationalAnalysis.charIndicator {(1 : ℝ)} p.1 ≤ p.2} :=
  VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr (convex_singleton (1 : ℝ))

private theorem lowerSemicontinuous_charIndicator_singleton_one :
    LowerSemicontinuous (VariationalAnalysis.charIndicator {(1 : ℝ)}) :=
  VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr isClosed_singleton

private theorem isCompact_dom_charIndicator_singleton_one :
    IsCompact {y : ℝ | VariationalAnalysis.charIndicator {(1 : ℝ)} y ≠ ⊤} := by
  rw [VariationalAnalysis.setOf_charIndicator_ne_top]
  exact isCompact_singleton

/-- `Set.univ : Set ℝ` is a 1-dimensional `C^∞` embedded submanifold of `ℝ`. -/
theorem isEmbeddedSubmanifold_univ_real :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ) ⊤ 1 (Set.univ : Set ℝ) := by
  simpa only [Module.finrank_self] using
    Manifold.isEmbeddedSubmanifold_univ (I := 𝓘(ℝ, ℝ)) (M := ℝ) ⊤

/-- The embedded tangent subspace of `Set.univ : Set ℝ` at any point is `⊤`. -/
theorem embeddedTangentSubspace_univ_real (x : ℝ) :
    Optimization.embeddedTangentSubspace (Set.univ : Set ℝ) x = ⊤ := by
  rw [eq_top_iff]
  intro v _
  rw [Optimization.mem_embeddedTangentSubspace_iff,
    Manifold.submanifoldTangentSubspace_of_isOpen (I := 𝓘(ℝ, ℝ)) isOpen_univ (mem_univ x)]
  exact Submodule.mem_top

/-- On `Set.univ : Set ℝ`, the Riemannian gradient coincides with the Euclidean gradient. -/
theorem embeddedRGrad_univ_real (φ : ℝ → ℝ) (x : ℝ) :
    Optimization.embeddedRGrad (Set.univ : Set ℝ) φ x = gradient φ x := by
  rw [Optimization.embeddedRGrad_def, embeddedTangentSubspace_univ_real]
  exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top

private theorem hasGradientAt_real_of_hasDerivAt {φ : ℝ → ℝ} {g x : ℝ} (h : HasDerivAt φ g x) :
    HasGradientAt φ g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.hasFDerivAt using 1
  ext
  simp [InnerProductSpace.toDual_apply_apply]

/-- Construct a `MinimaxProblem ℝ ℝ` on `M = Set.univ`, `A = 0`, and
`h = VariationalAnalysis.charIndicator {(1 : ℝ)}` for any `C^1` primal objective `f : ℝ → ℝ`. -/
def mkRealIndicatorProblem (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) : MinimaxProblem ℝ ℝ where
  M := Set.univ
  f := f
  A := fun _ ↦ 0
  h := VariationalAnalysis.charIndicator {(1 : ℝ)}
  contDiff_f := hf
  contDiff_A := contDiff_const
  proper_h := by exact isProper_charIndicator_singleton_one
  convex_h := by exact convex_epigraph_charIndicator_singleton_one
  lsc_h := by exact lowerSemicontinuous_charIndicator_singleton_one
  compact_dom_h := by exact isCompact_dom_charIndicator_singleton_one

/-- Every quadratic map `x ↦ a * x ^ 2` on `ℝ` is `C^1`. -/
theorem contDiff_quad (a : ℝ) : ContDiff ℝ 1 (fun x : ℝ ↦ a * x ^ 2) :=
  contDiff_const.mul (contDiff_id.pow 2)

private theorem gradient_quad (a x : ℝ) :
    gradient (fun u : ℝ ↦ a * u ^ 2) x = 2 * a * x := by
  have hd : HasDerivAt (fun u : ℝ ↦ a * u ^ 2) (2 * a * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul a using 1
    ring
  exact (hasGradientAt_real_of_hasDerivAt hd).gradient

/-- Standing smoothness assumptions (`SmoothnessAssumptions`) for `x ↦ a * x ^ 2` (`a ≥ 0`) on
`mkRealIndicatorProblem`, with `Lf = 2 * a` and `LA0 = LA1 = 0`. -/
def mkQuadSmoothness (a : ℝ) (ha : 0 ≤ a) :
    SmoothnessAssumptions (mkRealIndicatorProblem (fun x ↦ a * x ^ 2) (contDiff_quad a)) where
  Lf := 2 * a
  Lf_nonneg := by linarith
  f_descent := by
    intro x _ x' _
    change a * x' ^ 2 ≤ a * x ^ 2 + ⟪gradient (fun u : ℝ ↦ a * u ^ 2) x, x' - x⟫_ℝ +
      (2 * a / 2) * ‖x' - x‖ ^ 2
    rw [gradient_quad, Real.norm_eq_abs, sq_abs]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith [show a * x' ^ 2 = a * x ^ 2 + (x' - x) * (2 * a * x) + (2 * a / 2) * (x' - x) ^ 2
      by ring]
  LA0 := 0
  LA0_nonneg := le_rfl
  A_lipschitz := fun _ _ _ _ ↦ by change ‖(0 : ℝ) - 0‖ ≤ 0 * _; simp
  LA1 := 0
  LA1_nonneg := le_rfl
  fderiv_A_lipschitz := fun x _ x' _ ↦ by
    change ‖fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x - fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x'‖ ≤ 0 * ‖x - x'‖
    simp
  bddAbove_norm_fderiv_A := ⟨0, by
    rintro _ ⟨x, -, rfl⟩
    change ‖fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x‖ ≤ 0
    simp⟩

private theorem mkRealIndicatorProblem_domH (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (mkRealIndicatorProblem f hf).domH = {1} := by
  rw [MinimaxProblem.domH_def]
  exact VariationalAnalysis.setOf_charIndicator_ne_top {(1 : ℝ)}

private theorem mkRealIndicatorProblem_domRadius (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) :
    (mkRealIndicatorProblem f hf).domRadius = 1 := by
  rw [MinimaxProblem.domRadius_def, mkRealIndicatorProblem_domH]; simp

private theorem mkRealIndicatorProblem_proxH (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {τ : ℝ} (hτ : 0 < τ) (z : ℝ) :
    (mkRealIndicatorProblem f hf).proxH τ z = 1 := by
  have hmem := (mkRealIndicatorProblem f hf).proxH_mem_domH hτ z
  rwa [mkRealIndicatorProblem_domH, mem_singleton_iff] at hmem

private theorem mkRealIndicatorProblem_yUpdate (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {lam beta : ℝ} (hpos : 0 < lam + beta) (yk x : ℝ) :
    (mkRealIndicatorProblem f hf).yUpdate lam beta yk x = 1 := by
  rw [MinimaxProblem.yUpdate_def]
  exact mkRealIndicatorProblem_proxH f hf (inv_pos.mpr hpos) _

private theorem mkRealIndicatorProblem_Phi (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    (mkRealIndicatorProblem f hf).Phi x = f x := by
  rw [MinimaxProblem.Phi_def, mkRealIndicatorProblem_domH, image_singleton, csSup_singleton,
    MinimaxProblem.F_def]
  change f x + ⟪(0 : ℝ), (1 : ℝ)⟫_ℝ -
      (VariationalAnalysis.charIndicator {(1 : ℝ)} 1).toReal = f x
  rw [VariationalAnalysis.charIndicator_of_mem (mem_singleton (1 : ℝ))]
  simp

private theorem mkRealIndicatorProblem_PhiK (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (lam beta x : ℝ) :
    (mkRealIndicatorProblem f hf).PhiK lam beta 1 x = f x - lam / 2 := by
  rw [MinimaxProblem.PhiK_def, mkRealIndicatorProblem_domH, image_singleton, csSup_singleton,
    MinimaxProblem.Fk_def, MinimaxProblem.F_def]
  change f x + ⟪(0 : ℝ), (1 : ℝ)⟫_ℝ -
      (VariationalAnalysis.charIndicator {(1 : ℝ)} 1).toReal -
      (lam / 2) * ‖(1 : ℝ)‖ ^ 2 - (beta / 2) * ‖(1 : ℝ) - 1‖ ^ 2 = f x - lam / 2
  rw [VariationalAnalysis.charIndicator_of_mem (mem_singleton (1 : ℝ))]
  simp

private theorem mkRealIndicatorProblem_rgrad_PhiK (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    {lam beta : ℝ} (hpos : 0 < lam + beta) (yk x : ℝ) :
    Optimization.embeddedRGrad (mkRealIndicatorProblem f hf).M
      ((mkRealIndicatorProblem f hf).PhiK lam beta yk) x = gradient f x := by
  rw [(mkRealIndicatorProblem f hf).rgrad_PhiK hpos yk x, MinimaxProblem.rgradXF_eq]
  change Optimization.embeddedRGrad (Set.univ : Set ℝ) f x +
      (Optimization.embeddedTangentSubspace (Set.univ : Set ℝ) x).starProjection
        ((fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x).adjoint _) = gradient f x
  rw [embeddedRGrad_univ_real]
  simp

private theorem mkQuadSmoothness_rhoA (a : ℝ) (ha : 0 ≤ a) :
    (mkQuadSmoothness a ha).rhoA = 0 := by
  rw [SmoothnessAssumptions.rhoA_def]
  have himg : (fun x : ℝ ↦ ‖fderiv ℝ (mkRealIndicatorProblem (fun u ↦ a * u ^ 2)
      (contDiff_quad a)).A x‖) '' convexHull ℝ (Set.univ : Set ℝ) = {0} := by
    ext r
    simp only [mem_image, mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, -, rfl⟩; change ‖fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) x‖ = 0; simp
    · rintro rfl; exact ⟨0, subset_convexHull ℝ Set.univ (mem_univ 0),
        by change ‖fderiv ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0‖ = 0; simp⟩
  change sSup ((fun x : ℝ ↦ ‖fderiv ℝ (mkRealIndicatorProblem (fun u ↦ a * u ^ 2)
      (contDiff_quad a)).A x‖) '' convexHull ℝ (Set.univ : Set ℝ)) = 0
  rw [himg, csSup_singleton]

private theorem isCompact_levelSet_quad {a x1 upsilon : ℝ} (ha : 0 < a) (hups : 0 ≤ upsilon) :
    IsCompact ((mkRealIndicatorProblem (fun x ↦ a * x ^ 2) (contDiff_quad a)).levelSet x1
      upsilon) := by
  set r : ℝ := Real.sqrt (x1 ^ 2 + upsilon / a)
  have hr_nn : 0 ≤ x1 ^ 2 + upsilon / a := by positivity
  have heq : (mkRealIndicatorProblem (fun x ↦ a * x ^ 2) (contDiff_quad a)).levelSet x1 upsilon =
      Icc (-r) r := by
    ext x
    rw [MinimaxProblem.mem_levelSet_iff, mkRealIndicatorProblem_Phi, mkRealIndicatorProblem_Phi]
    change (x ∈ (Set.univ : Set ℝ) ∧ a * x ^ 2 ≤ a * x1 ^ 2 + upsilon) ↔ x ∈ Icc (-r) r
    simp only [mem_univ, true_and, mem_Icc]
    have hdiv : a * x ^ 2 ≤ a * x1 ^ 2 + upsilon ↔ x ^ 2 ≤ x1 ^ 2 + upsilon / a := by
      have hne : a ≠ 0 := ha.ne'
      rw [show a * x1 ^ 2 + upsilon = a * (x1 ^ 2 + upsilon / a) by field_simp]
      exact mul_le_mul_iff_right₀ ha
    rw [hdiv, ← Real.sq_sqrt hr_nn, sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_le]
  rw [heq]
  exact isCompact_Icc

/-! ### Erratum 1: Theorem 2 (`\label{Theorem complexity minmax}`, Eq. `(26)`) -/

/-- Constant-objective minimax problem on `M = Set.univ` with `f = 0`, `A = 0`, and
`h = VariationalAnalysis.charIndicator {(1 : ℝ)}`. -/
def erratum1Problem : MinimaxProblem ℝ ℝ :=
  mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const

/-- Valid `RADASequence` on `erratum1Problem` with `λ = 1 / 2`, `β_1 = 0`, `ν_k = 0`,
`x_k = 0`, `y_k = 1`. -/
def erratum1Sequence : RADASequence erratum1Problem where
  lam := 1 / 2
  beta1 := 0
  rho := 2
  cLam := 1
  cPrime := 1
  x := fun _ ↦ 0
  y := fun _ ↦ 1
  beta := fun _ ↦ 0
  nu := fun _ ↦ 0
  lam_pos := by norm_num
  beta1_nonneg := le_rfl
  one_lt_rho := by norm_num
  cLam_pos := one_pos
  cPrime_pos := one_pos
  nu_nonneg := fun _ _ ↦ le_rfl
  summable_nu := summable_zero
  x1_mem := mem_univ 0
  y1_mem := by
    change (1 : ℝ) ∈ (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).domH
    rw [mkRealIndicatorProblem_domH]; exact mem_singleton 1
  beta_one := rfl
  x_step_mem := fun _ _ ↦ mem_univ 0
  sufficient_decrease := fun _ _ ↦ by
    change (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).PhiK (1 / 2) 0 1 0 -
      (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).PhiK (1 / 2) 0 1 0 ≤
      -min (1 * ‖Optimization.embeddedRGrad (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).M
        ((mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).PhiK (1 / 2) 0 1) 0‖) 1 *
        ‖Optimization.embeddedRGrad (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).M
          ((mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).PhiK (1 / 2) 0 1) 0‖ + 0
    rw [mkRealIndicatorProblem_rgrad_PhiK (fun _ ↦ 0) contDiff_const (by norm_num)]
    have hg : gradient (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 :=
      (hasGradientAt_real_of_hasDerivAt (hasDerivAt_const (0 : ℝ) (0 : ℝ))).gradient
    simp [hg]
  y_step := fun _ _ ↦ by
    change (1 : ℝ) = (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).yUpdate (1 / 2) 0 1 0
    exact (mkRealIndicatorProblem_yUpdate (fun _ ↦ 0) contDiff_const (by norm_num) 1 0).symm
  beta_step_nonneg := fun _ _ ↦ le_rfl
  beta_step_le := fun _ _ ↦ by simp

/-- On `erratum1Problem` with `erratum1Sequence`, all standing regularity and step-size hypotheses
hold at $\varepsilon = 1$ with $\Phi^* = 0$, $R = 1$, and $\lambda = \varepsilon / (2 R) = 1 / 2$,
yet $K_1(1) = K_2(1) = K(1) = 0$, so no positive index $1 \le \hat{k} \le K(1)$ exists, while the
clamped threshold $\max\{K(1), 1\} = 1$ yields both $1$-RGS and $1$-ROS stationarity at
$\hat{k} = 1$. -/
theorem erratum1_theorem2_zero_KBound :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ) ⊤ 1 erratum1Problem.M ∧
      BddBelow (erratum1Problem.Phi '' erratum1Problem.M) ∧
      erratum1Problem.PhiStar = 0 ∧
      0 < erratum1Problem.domRadius ∧
      erratum1Problem.domRadius = 1 ∧
      erratum1Sequence.lam = 1 / (2 * erratum1Problem.domRadius) ∧
      erratum1Sequence.K1 1 = 0 ∧
      erratum1Sequence.K2 1 = 0 ∧
      erratum1Sequence.KBound 1 = 0 ∧
      (¬ ∃ kHat : ℕ, 1 ≤ kHat ∧ kHat ≤ erratum1Sequence.KBound 1) ∧
      max (erratum1Sequence.KBound 1) 1 = 1 ∧
      erratum1Problem.IsEpsRGS 1 (erratum1Sequence.x 1) (erratum1Sequence.yHalf 1) ∧
      erratum1Problem.IsEpsROS 1 (erratum1Sequence.x 1) := by
  have hR : erratum1Problem.domRadius = 1 :=
    mkRealIndicatorProblem_domRadius (fun _ ↦ 0) contDiff_const
  have himg : erratum1Problem.Phi '' erratum1Problem.M = {0} := by
    ext r; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨x, -, rfl⟩; exact mkRealIndicatorProblem_Phi _ _ x,
      by rintro rfl; exact ⟨0, mem_univ 0, mkRealIndicatorProblem_Phi _ _ 0⟩⟩
  have hlow : BddBelow (erratum1Problem.Phi '' erratum1Problem.M) := himg ▸ bddBelow_singleton
  have hPhiStar : erratum1Problem.PhiStar = 0 := by
    rw [MinimaxProblem.PhiStar_def, himg, csInf_singleton]
  have hlam : erratum1Sequence.lam = 1 / (2 * erratum1Problem.domRadius) := by
    rw [hR]; change (1 / 2 : ℝ) = 1 / (2 * 1); norm_num
  have hK1 : erratum1Sequence.K1 1 = 0 := by
    rw [RADASequence.K1_def]
    change Nat.ceil ((4 * (0 : ℝ) * erratum1Problem.domRadius / 1) ^ (1 / (2 : ℝ))) = 0; simp
  have hphiK1 : erratum1Sequence.phiK 1 (erratum1Sequence.x 1) = -1 / 4 := by
    rw [RADASequence.phiK_def]
    change (mkRealIndicatorProblem (fun _ ↦ 0) contDiff_const).PhiK (1 / 2) 0 1 0 = -1 / 4
    rw [mkRealIndicatorProblem_PhiK]; norm_num
  have hups : erratum1Sequence.upsilon = 1 / 4 := by
    rw [RADASequence.upsilon_def, hR]
    change (1 / 2 : ℝ) * 1 ^ 2 / 2 + ∑' _k : ℕ, ((0 : ℝ) + 2 * 0 * 1 ^ 2) = 1 / 4
    simp only [mul_zero, zero_mul, add_zero, tsum_zero]; norm_num
  have hK2 : erratum1Sequence.K2 1 = 0 := by
    rw [RADASequence.K2_def, hphiK1, hPhiStar, hups,
      show (-1 / 4 : ℝ) - 0 + 1 / 4 = 0 by norm_num, zero_div]
    exact Nat.ceil_zero
  have hKB : erratum1Sequence.KBound 1 = 0 := by rw [RADASequence.KBound_def, hK1, hK2]
  have hno : ¬ ∃ kHat : ℕ, 1 ≤ kHat ∧ kHat ≤ erratum1Sequence.KBound 1 := by
    rw [hKB]; rintro ⟨kHat, h1, h0⟩; omega
  have hRpos : 0 < erratum1Problem.domRadius := by rw [hR]; exact one_pos
  obtain ⟨kHat, hlo, hhi, hrgs, hros⟩ :=
    erratum1Sequence.theorem_complexity_ros hlow one_pos hRpos hlam
  rw [hK1] at hlo
  rw [hKB] at hhi
  have hkEq : kHat = 1 := by omega
  rw [hkEq] at hrgs hros
  exact ⟨isEmbeddedSubmanifold_univ_real, hlow, hPhiStar, hRpos, hR, hlam, hK1, hK2, hKB, hno,
    by rw [hKB]; rfl, hrgs, hros⟩

/-! ### Erratum 2: Algorithm 3, Lemma 5, and Proposition 2 -/

/-- Smooth `C^2` cubic perturbation vanishing for `v ≥ -1`. -/
def erratum2Bump (v : ℝ) : ℝ :=
  if v < -1 then -(10 ^ 9 : ℝ) * (v + 1) ^ 3 else 0

/-- Definitional unfolding of `erratum2Bump`. -/
theorem erratum2Bump_def (v : ℝ) :
    erratum2Bump v = if v < -1 then -(10 ^ 9 : ℝ) * (v + 1) ^ 3 else 0 := rfl

private theorem hasDerivAt_min_add_one_pow (k : ℕ) (v : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (min (u + 1) 0) ^ (k + 2))
      (((k + 2 : ℕ) : ℝ) * (min (v + 1) 0) ^ (k + 1)) v := by
  rcases lt_trichotomy v (-1) with hlt | rfl | hgt
  · have hev : (fun u : ℝ ↦ (min (u + 1) 0) ^ (k + 2)) =ᶠ[𝓝 v]
        (fun u : ℝ ↦ (u + 1) ^ (k + 2)) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
      rw [min_eq_left (by linarith [show u < -1 from hu])]
    have hd : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (v + 1) ^ (k + 1)) v := by
      simpa using ((hasDerivAt_id v).add_const 1).fun_pow (k + 2)
    rw [min_eq_left (by linarith)]
    exact hd.congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (fun u : ℝ ↦ (min (u + 1) 0) ^ (k + 2)) 0 (Iic (-1)) (-1) := by
      have hd : HasDerivAt (fun u : ℝ ↦ (u + 1) ^ (k + 2)) 0 (-1) := by
        simpa using ((hasDerivAt_id (-1 : ℝ)).add_const 1).fun_pow (k + 2)
      refine hd.hasDerivWithinAt.congr (fun u hu ↦ ?_) (by simp)
      rw [min_eq_left (by linarith [show u ≤ -1 from hu])]
    have hright : HasDerivWithinAt (fun u : ℝ ↦ (min (u + 1) 0) ^ (k + 2)) 0 (Ici (-1)) (-1) := by
      refine (hasDerivWithinAt_const (-1 : ℝ) (Ici (-1)) (0 : ℝ)).congr (fun u hu ↦ ?_) (by simp)
      rw [min_eq_right (by linarith [show -1 ≤ u from hu]), zero_pow (Nat.succ_ne_zero _)]
    have htot := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at htot
    simpa using htot
  · have hev : (fun u : ℝ ↦ (min (u + 1) 0) ^ (k + 2)) =ᶠ[𝓝 v] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
      rw [min_eq_right (by linarith [show -1 < u from hu]), zero_pow (Nat.succ_ne_zero _)]
    rw [min_eq_right (by linarith), zero_pow (Nat.succ_ne_zero _), mul_zero]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hev

/-- `erratum2Bump` is globally `C^2` smooth on `ℝ`. -/
theorem contDiff_erratum2Bump : ContDiff ℝ 2 erratum2Bump := by
  have hfun : erratum2Bump = fun u ↦ -(10 ^ 9 : ℝ) * (min (u + 1) 0) ^ 3 := funext fun v ↦ by
    rw [erratum2Bump_def]; split_ifs with h
    · rw [min_eq_left (by linarith)]
    · rw [min_eq_right (by linarith)]; ring
  rw [hfun]
  refine contDiff_const.mul ?_
  have hcd1 : ContDiff ℝ 1 (fun u : ℝ ↦ (min (u + 1) 0) ^ 2) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v ↦ (hasDerivAt_min_add_one_pow 0 v).differentiableAt, fun h ↦ by simp at h, ?_⟩
    have hd : deriv (fun u : ℝ ↦ (min (u + 1) 0) ^ 2) = fun v ↦ 2 * min (v + 1) 0 :=
      funext fun v ↦ by simpa using (hasDerivAt_min_add_one_pow 0 v).deriv
    rw [hd, contDiff_zero]
    exact continuous_const.mul ((continuous_id.add continuous_const).min continuous_const)
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun v ↦ (hasDerivAt_min_add_one_pow 1 v).differentiableAt, fun h ↦ by simp at h, ?_⟩
  have hd : deriv (fun u : ℝ ↦ (min (u + 1) 0) ^ 3) = fun v ↦ 3 * (min (v + 1) 0) ^ 2 :=
    funext fun v ↦ by simpa using (hasDerivAt_min_add_one_pow 1 v).deriv
  rw [hd]
  exact contDiff_const.mul hcd1

/-- Smooth `C^2` retraction `R(x, v) = x + v + erratum2Bump v` on `ℝ`, agreeing identically with
`x + v` whenever `|v| ≤ 1`. -/
def erratum2Retraction (x v : ℝ) : ℝ :=
  x + v + erratum2Bump v

/-- Definitional unfolding of `erratum2Retraction`. -/
theorem erratum2Retraction_def (x v : ℝ) :
    erratum2Retraction x v = x + v + erratum2Bump v := rfl

/-- Quadratic minimax problem on `M = Set.univ` with `f(x) = x ^ 2 / 200`, `A = 0`, and
`h = VariationalAnalysis.charIndicator {(1 : ℝ)}`. -/
def erratum2Problem : MinimaxProblem ℝ ℝ :=
  mkRealIndicatorProblem (fun x ↦ (1 / 200 : ℝ) * x ^ 2) (contDiff_quad (1 / 200))

/-- Smoothness assumptions for `erratum2Problem` with `Lf = 1 / 100`, `LA0 = LA1 = ρ_A = 0`. -/
def erratum2Smoothness : SmoothnessAssumptions erratum2Problem :=
  mkQuadSmoothness (1 / 200) (by norm_num)

/-- On `erratum2Problem` with compact sublevel set $\Omega$, $C^2$ retraction `erratum2Retraction`
satisfying the retraction bounds on the tangent ball bundle of radius $1$ with $\alpha_1 = 1$ and
$\alpha_2 = 10^{-4}$, and uncapped initial step size $\zeta_{1,1} \in (\zeta_{\min}, \zeta_{\max})$,
Armijo backtracking at the first inner step rejects $j = 0$ and accepts $j = 1$, yet the resulting
iterate strictly fails the safeguarded one-step Riemannian gradient descent lower bound. -/
theorem erratum2_lemma5_uncapped_t1 :
    let Ω : Set ℝ := erratum2Problem.levelSet 102 (1 / 2)
    let ζMax : ℝ := 1
    let ζMin : ℝ := 1 / 2
    let ζ11 : ℝ := 99 / 100
    let η : ℝ := 1 / 10
    let c1 : ℝ := 1 / 2
    let g : ℝ := Optimization.embeddedRGrad erratum2Problem.M (erratum2Problem.PhiK 1 0 1) 102
    let xNext : ℝ := erratum2Retraction 102 (-(ζ11 * η) • g)
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ) ⊤ 1 erratum2Problem.M ∧
      BddBelow (erratum2Problem.Phi '' erratum2Problem.M) ∧
      0 < erratum2Problem.domRadius ∧
      IsCompact Ω ∧
      Optimization.IsEmbeddedRetractionOn erratum2Problem.M Ω 1 erratum2Retraction ∧
      (∀ ⦃x v : ℝ⦄, (x, v) ∈ Optimization.tangentBallBundle erratum2Problem.M Ω 1 →
        ‖erratum2Retraction x v - x‖ ≤ 1 * ‖v‖ ∧
          ‖erratum2Retraction x v - x - v‖ ≤ (1 / 10000 : ℝ) * ‖v‖ ^ 2) ∧
      (0 < ζMin ∧ ζMin < ζ11 ∧ ζ11 < ζMax ∧ ζMax ≤ 1 ∧
        0 < η ∧ η < 1 ∧ 0 < c1 ∧ c1 < 1) ∧
      g = 102 / 100 ∧
      erratum2Problem.PhiK 1 0 1 (erratum2Retraction 102 (-ζ11 • g)) -
        erratum2Problem.PhiK 1 0 1 102 > -c1 * ζ11 * ‖g‖ ^ 2 ∧
      erratum2Problem.PhiK 1 0 1 xNext - erratum2Problem.PhiK 1 0 1 102 ≤
        -c1 * (ζ11 * η) * ‖g‖ ^ 2 ∧
      erratum2Problem.PhiK 1 0 1 xNext - erratum2Problem.PhiK 1 0 1 102 >
        -(c1 * min ((erratum2Problem.rhoPhi erratum2Smoothness Ω)⁻¹ * ζMax *
            erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0)
          (min (ζMin * erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0)
            (2 * η * (1 - c1))) /
          erratum2Problem.LK erratum2Smoothness 1 (1 / 10000) 1 0 102) * ‖g‖ ^ 2 := by
  intro Ω ζMax ζMin ζ11 η c1 g xNext
  have hPhi : ∀ x : ℝ, erratum2Problem.Phi x = (1 / 200 : ℝ) * x ^ 2 :=
    mkRealIndicatorProblem_Phi _ _
  have hPhiK : ∀ x : ℝ, erratum2Problem.PhiK 1 0 1 x = (1 / 200 : ℝ) * x ^ 2 - 1 / 2 :=
    mkRealIndicatorProblem_PhiK _ _ 1 0
  have hlow : BddBelow (erratum2Problem.Phi '' erratum2Problem.M) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; rw [hPhi]; positivity⟩
  have hRpos : 0 < erratum2Problem.domRadius := by
    rw [show erratum2Problem.domRadius = 1 from mkRealIndicatorProblem_domRadius _ _]; exact one_pos
  have hΩ_comp : IsCompact Ω := isCompact_levelSet_quad (by norm_num) (by norm_num)
  have hRetr : Optimization.IsEmbeddedRetractionOn erratum2Problem.M Ω 1 erratum2Retraction := by
    refine ⟨fun _ _ _ ↦ mem_univ _, fun x _ ↦ by simp [erratum2Retraction_def, erratum2Bump_def],
      fun x v _ _ ↦ ?_, Set.univ, isOpen_univ, subset_univ _, ?_⟩
    · have hlin : HasDerivAt (fun t : ℝ ↦ x + t * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x
      have hev : (fun t : ℝ ↦ erratum2Retraction x (t • v)) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ ↦ x + t * v) := by
        have hopen : IsOpen {t : ℝ | -1 < t * v} :=
          isOpen_lt continuous_const (continuous_id.mul continuous_const)
        filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) ∈ {t : ℝ | -1 < t * v})] with t ht
        have hnot : ¬ t * v < -1 := not_lt.mpr (le_of_lt ht)
        simp only [erratum2Retraction_def, erratum2Bump_def, smul_eq_mul, hnot, ↓reduceIte,
          add_zero]
      exact hlin.congr_of_eventuallyEq hev
    · exact ((contDiff_fst.add contDiff_snd).add
        (contDiff_erratum2Bump.comp contDiff_snd)).contDiffOn
  have hBds : ∀ ⦃x v : ℝ⦄, (x, v) ∈ Optimization.tangentBallBundle erratum2Problem.M Ω 1 →
      ‖erratum2Retraction x v - x‖ ≤ 1 * ‖v‖ ∧
        ‖erratum2Retraction x v - x - v‖ ≤ (1 / 10000 : ℝ) * ‖v‖ ^ 2 := by
    intro x v hxv
    have hv : ‖v‖ ≤ 1 := hxv.2.2
    rw [Real.norm_eq_abs, abs_le] at hv
    have hnot : ¬ v < -1 := not_lt.mpr hv.1
    have hR : erratum2Retraction x v = x + v := by
      simp [erratum2Retraction_def, erratum2Bump_def, hnot]
    rw [hR]
    exact ⟨by simp, by rw [show x + v - x - v = 0 by ring, norm_zero]; positivity⟩
  have hg : g = 102 / 100 := by
    dsimp only [g]
    rw [show Optimization.embeddedRGrad erratum2Problem.M (erratum2Problem.PhiK 1 0 1) 102 =
        gradient (fun x : ℝ ↦ (1 / 200 : ℝ) * x ^ 2) 102 from
      mkRealIndicatorProblem_rgrad_PhiK _ _ (by norm_num) 1 102, gradient_quad]
    norm_num
  have hArmijo0 : erratum2Problem.PhiK 1 0 1 (erratum2Retraction 102 (-ζ11 • g)) -
      erratum2Problem.PhiK 1 0 1 102 > -c1 * ζ11 * ‖g‖ ^ 2 := by
    rw [hPhiK, hPhiK, erratum2Retraction_def, erratum2Bump_def, hg]
    dsimp only [ζ11, c1]; simp only [Real.norm_eq_abs, smul_eq_mul]; norm_num
  have hArmijo1 : erratum2Problem.PhiK 1 0 1 xNext - erratum2Problem.PhiK 1 0 1 102 ≤
      -c1 * (ζ11 * η) * ‖g‖ ^ 2 := by
    dsimp only [xNext]
    rw [hPhiK, hPhiK, erratum2Retraction_def, erratum2Bump_def, hg]
    dsimp only [ζ11, η, c1]; simp only [Real.norm_eq_abs, smul_eq_mul]; norm_num
  have hrhoA : erratum2Smoothness.rhoA = 0 := mkQuadSmoothness_rhoA (1 / 200) (by norm_num)
  have hLUnder : erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0 = 1 / 100 := by
    rw [MinimaxProblem.LUnder_def, MinimaxProblem.ellK_def, hrhoA]
    change (2 * (1 / 200 : ℝ) + erratum2Problem.domRadius * 0 + 0 * 0 / (1 + 0)) * 1 ^ 2 +
      2 * 0 * erratum2Problem.domRadius * (1 / 10000) = 1 / 100
    norm_num
  have hLK : erratum2Problem.LK erratum2Smoothness 1 (1 / 10000) 1 0 102 = 10204 / 1000000 := by
    rw [MinimaxProblem.LK_def, MinimaxProblem.ellK_def, hrhoA]
    change (2 * (1 / 200 : ℝ) + erratum2Problem.domRadius * 0 + 0 * 0 / (1 + 0)) * 1 ^ 2 +
      2 * (‖gradient (fun x : ℝ ↦ (1 / 200 : ℝ) * x ^ 2) 102‖ + 0 * erratum2Problem.domRadius) *
        (1 / 10000) = 10204 / 1000000
    rw [gradient_quad, Real.norm_eq_abs]; norm_num
  have hrhoPhi_pos : 0 < erratum2Problem.rhoPhi erratum2Smoothness Ω := by
    have h102 : (102 : ℝ) ∈ Ω := erratum2Problem.self_mem_levelSet (mem_univ 102) (by norm_num)
    have hle := erratum2Problem.norm_rgrad_PhiK_le_rhoPhi erratum2Smoothness (lam := 1) (beta := 0)
      (by norm_num) (erratum2Problem.levelSet_subset_M 102 (1 / 2)) hΩ_comp 1 h102
    have hg_norm : (102 / 100 : ℝ) = ‖g‖ := by rw [hg, Real.norm_eq_abs]; norm_num
    linarith [show (0 : ℝ) < 102 / 100 by norm_num]
  have hrhoPhi_le : erratum2Problem.rhoPhi erratum2Smoothness Ω ≤ 2 := by
    rw [MinimaxProblem.rhoPhi_def, hrhoA, zero_mul, add_zero]
    refine csSup_le ⟨‖gradient erratum2Problem.f 102‖,
      mem_image_of_mem _ (erratum2Problem.self_mem_levelSet (mem_univ 102) (by norm_num))⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [MinimaxProblem.mem_levelSet_iff, hPhi, hPhi] at hx
    have hx2 : x ^ 2 ≤ 200 ^ 2 := by linarith [hx.2]
    have hax : |x| ≤ 200 := by nlinarith [abs_nonneg x, sq_abs x]
    change ‖gradient (fun u : ℝ ↦ (1 / 200 : ℝ) * u ^ 2) x‖ ≤ 2
    rw [gradient_quad, Real.norm_eq_abs, abs_mul,
      show |(2 : ℝ) * (1 / 200)| = 1 / 100 by norm_num]
    linarith
  have hmin : min ((erratum2Problem.rhoPhi erratum2Smoothness Ω)⁻¹ * ζMax *
      erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0)
      (min (ζMin * erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0)
        (2 * η * (1 - c1))) = 1 / 200 := by
    rw [hLUnder, show min (ζMin * (1 / 100 : ℝ)) (2 * η * (1 - c1)) = 1 / 200 by
      dsimp only [ζMin, η, c1]; norm_num]
    have hinv : (1 / 2 : ℝ) ≤ (erratum2Problem.rhoPhi erratum2Smoothness Ω)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hrhoPhi_pos hrhoPhi_le
    apply min_eq_right; dsimp only [ζMax]; linarith
  have hViol : erratum2Problem.PhiK 1 0 1 xNext - erratum2Problem.PhiK 1 0 1 102 >
      -(c1 * min ((erratum2Problem.rhoPhi erratum2Smoothness Ω)⁻¹ * ζMax *
          erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0)
        (min (ζMin * erratum2Problem.LUnder erratum2Smoothness 1 (1 / 10000) 1 0)
          (2 * η * (1 - c1))) /
        erratum2Problem.LK erratum2Smoothness 1 (1 / 10000) 1 0 102) * ‖g‖ ^ 2 := by
    rw [hmin, hLK]
    dsimp only [xNext]
    rw [hPhiK, hPhiK, erratum2Retraction_def, erratum2Bump_def, hg]
    dsimp only [ζ11, η, c1]; simp only [Real.norm_eq_abs, smul_eq_mul]; norm_num
  exact ⟨isEmbeddedSubmanifold_univ_real, hlow, hRpos, hΩ_comp, hRetr, hBds,
    by dsimp only [ζMin, ζ11, ζMax, η, c1]; norm_num, hg, hArmijo0, hArmijo1, hViol⟩

/-! ### Erratum 3: Section 4.1 (`c_\lambda` Omitting the Armijo Factor `c_1`) -/

/-- Quadratic minimax problem on `M = Set.univ` with `f(x) = x ^ 2 / 2`, `A = 0`, and
`h = VariationalAnalysis.charIndicator {(1 : ℝ)}`. -/
def erratum3Problem : MinimaxProblem ℝ ℝ :=
  mkRealIndicatorProblem (fun x ↦ (1 / 2 : ℝ) * x ^ 2) (contDiff_quad (1 / 2))

/-- Smoothness assumptions for `erratum3Problem` with `Lf = 1`, `LA0 = LA1 = ρ_A = 0`. -/
def erratum3Smoothness : SmoothnessAssumptions erratum3Problem :=
  mkQuadSmoothness (1 / 2) (by norm_num)

/-- On `erratum3Problem` with $f(x) = \frac{1}{2} x^2$, the flat retraction
$\mathrm{R}_x(v) = x + v$, and backtracking parameters satisfying the step-size safeguard
$\zeta_{1,1}\|\mathrm{grad}\,\Phi_1(x_1)\| \le \zeta_{\max}$, the $j = 0$ Armijo trial step $x_2$
is accepted, yet the sufficient-decrease inequality with the unscaled constants `cLamPaper` and
`cPrimePaper` (omitting the Armijo factor $c_1$) fails for every $x' \in \mathbb{R}$ and in
particular at $x_2$, whereas multiplying by $c_1$ restores sufficient decrease at $x_2$. -/
theorem erratum3_cLam_missing_c1 :
    let Ω : Set ℝ := erratum3Problem.levelSet 1 (1 / 2)
    let R : ℝ → ℝ → ℝ := fun x v ↦ x + v
    let ζMax : ℝ := 10
    let ζMin : ℝ := 9 / 5
    let ζ11 : ℝ := 19 / 10
    let c1 : ℝ := 1 / 100
    let η : ℝ := 9 / 10
    let g : ℝ := Optimization.embeddedRGrad erratum3Problem.M (erratum3Problem.PhiK 1 0 1) 1
    let x2 : ℝ := R 1 (-ζ11 • g)
    let LUnder : ℝ := erratum3Problem.LUnder erratum3Smoothness 1 (1 / 100) 1 0
    let LBar : ℝ := erratum3Problem.LBar erratum3Smoothness Ω 1 (1 / 100) 1
    let cLamPaper : ℝ :=
      min ((erratum3Problem.rhoPhi erratum3Smoothness Ω)⁻¹ * ζMax * LUnder)
        (min (ζMin * LUnder) (2 * η * (1 - c1))) / LBar
    let cPrimePaper : ℝ := cLamPaper * erratum3Problem.rhoPhi erratum3Smoothness Ω
    let cLamRepaired : ℝ := c1 * cLamPaper
    let cPrimeRepaired : ℝ := cLamRepaired * erratum3Problem.rhoPhi erratum3Smoothness Ω
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ) ⊤ 1 erratum3Problem.M ∧
      BddBelow (erratum3Problem.Phi '' erratum3Problem.M) ∧
      0 < erratum3Problem.domRadius ∧
      IsCompact Ω ∧
      Optimization.IsEmbeddedRetractionOn erratum3Problem.M Ω 10 R ∧
      (∀ ⦃x v : ℝ⦄, (x, v) ∈ Optimization.tangentBallBundle erratum3Problem.M Ω 10 →
        ‖R x v - x‖ ≤ 1 * ‖v‖ ∧ ‖R x v - x - v‖ ≤ (1 / 100 : ℝ) * ‖v‖ ^ 2) ∧
      (0 < ζMin ∧ ζMin < ζ11 ∧ ζ11 < ζMax ∧ ζMax ≤ 10 ∧
        0 < η ∧ η < 1 ∧ 0 < c1 ∧ c1 < 1) ∧
      g = 1 ∧
      ζ11 * ‖g‖ ≤ ζMax ∧
      erratum3Problem.PhiK 1 0 1 x2 - erratum3Problem.PhiK 1 0 1 1 ≤ -c1 * ζ11 * ‖g‖ ^ 2 ∧
      (∀ x' : ℝ, erratum3Problem.PhiK 1 0 1 x' - erratum3Problem.PhiK 1 0 1 1 >
        -min (cLamPaper * ‖g‖) cPrimePaper * ‖g‖) ∧
      erratum3Problem.PhiK 1 0 1 x2 - erratum3Problem.PhiK 1 0 1 1 >
        -min (cLamPaper * ‖g‖) cPrimePaper * ‖g‖ ∧
      erratum3Problem.PhiK 1 0 1 x2 - erratum3Problem.PhiK 1 0 1 1 ≤
        -min (cLamRepaired * ‖g‖) cPrimeRepaired * ‖g‖ := by
  intro Ω R ζMax ζMin ζ11 c1 η g x2 LUnder LBar cLamPaper cPrimePaper cLamRepaired cPrimeRepaired
  have hPhi : ∀ x : ℝ, erratum3Problem.Phi x = (1 / 2 : ℝ) * x ^ 2 :=
    mkRealIndicatorProblem_Phi _ _
  have hPhiK : ∀ x : ℝ, erratum3Problem.PhiK 1 0 1 x = (1 / 2 : ℝ) * x ^ 2 - 1 / 2 :=
    mkRealIndicatorProblem_PhiK _ _ 1 0
  have hlow : BddBelow (erratum3Problem.Phi '' erratum3Problem.M) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; rw [hPhi]; positivity⟩
  have hRpos : 0 < erratum3Problem.domRadius := by
    rw [show erratum3Problem.domRadius = 1 from mkRealIndicatorProblem_domRadius _ _]; exact one_pos
  have hΩ_comp : IsCompact Ω := isCompact_levelSet_quad (by norm_num) (by norm_num)
  have hRetr : Optimization.IsEmbeddedRetractionOn erratum3Problem.M Ω 10 R :=
    ⟨fun _ _ _ ↦ mem_univ _, fun x _ ↦ by simp [R],
      fun x v _ _ ↦ by
        simpa [R, smul_eq_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add x,
      Set.univ, isOpen_univ, subset_univ _, (contDiff_fst.add contDiff_snd).contDiffOn⟩
  have hBds : ∀ ⦃x v : ℝ⦄, (x, v) ∈ Optimization.tangentBallBundle erratum3Problem.M Ω 10 →
      ‖R x v - x‖ ≤ 1 * ‖v‖ ∧ ‖R x v - x - v‖ ≤ (1 / 100 : ℝ) * ‖v‖ ^ 2 := fun x v _ ↦
    ⟨by simp [R], by rw [show R x v - x - v = 0 by dsimp only [R]; ring, norm_zero]; positivity⟩
  have hg : g = 1 := by
    dsimp only [g]
    rw [show Optimization.embeddedRGrad erratum3Problem.M (erratum3Problem.PhiK 1 0 1) 1 =
        gradient (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 1 from
      mkRealIndicatorProblem_rgrad_PhiK _ _ (by norm_num) 1 1, gradient_quad]
    norm_num
  have hArmijo0 : erratum3Problem.PhiK 1 0 1 x2 - erratum3Problem.PhiK 1 0 1 1 ≤
      -c1 * ζ11 * ‖g‖ ^ 2 := by
    dsimp only [x2, R]; rw [hPhiK, hPhiK, hg]
    dsimp only [ζ11, c1]; simp only [smul_eq_mul, norm_one]; norm_num
  have hrhoA : erratum3Smoothness.rhoA = 0 := mkQuadSmoothness_rhoA (1 / 2) (by norm_num)
  have hLUnder : LUnder = 1 := by
    dsimp only [LUnder]
    rw [MinimaxProblem.LUnder_def, MinimaxProblem.ellK_def, hrhoA]
    change (2 * (1 / 2 : ℝ) + erratum3Problem.domRadius * 0 + 0 * 0 / (1 + 0)) * 1 ^ 2 +
      2 * 0 * erratum3Problem.domRadius * (1 / 100) = 1
    norm_num
  have hrhoPhi_ge : 1 ≤ erratum3Problem.rhoPhi erratum3Smoothness Ω := by
    have h1 : (1 : ℝ) ∈ Ω := erratum3Problem.self_mem_levelSet (mem_univ 1) (by norm_num)
    have hle := erratum3Problem.norm_rgrad_PhiK_le_rhoPhi erratum3Smoothness (lam := 1) (beta := 0)
      (by norm_num) (erratum3Problem.levelSet_subset_M 1 (1 / 2)) hΩ_comp 1 h1
    have hg_norm : ‖g‖ = 1 := by rw [hg, norm_one]
    linarith
  have hrhoPhi_pos : 0 < erratum3Problem.rhoPhi erratum3Smoothness Ω := by linarith
  have hrhoPhi_le : erratum3Problem.rhoPhi erratum3Smoothness Ω ≤ 3 / 2 := by
    rw [MinimaxProblem.rhoPhi_def, hrhoA, zero_mul, add_zero]
    refine csSup_le ⟨‖gradient erratum3Problem.f 1‖,
      mem_image_of_mem _ (erratum3Problem.self_mem_levelSet (mem_univ 1) (by norm_num))⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [MinimaxProblem.mem_levelSet_iff, hPhi, hPhi] at hx
    have hx2 : x ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by linarith [hx.2]
    have hax : |x| ≤ 3 / 2 := by nlinarith [abs_nonneg x, sq_abs x]
    change ‖gradient (fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ 2) x‖ ≤ 3 / 2
    rw [gradient_quad, Real.norm_eq_abs]; simpa [one_mul] using hax
  have hLBar_eq : LBar = 1 + erratum3Problem.rhoPhi erratum3Smoothness Ω / 50 := by
    dsimp only [LBar]; rw [MinimaxProblem.LBar_def, hrhoA]
    change 1 ^ 2 * (2 * (1 / 2 : ℝ) + erratum3Problem.domRadius * 0 + 0 * 0 / 1) +
      2 * erratum3Problem.rhoPhi erratum3Smoothness Ω * (1 / 100) =
      1 + erratum3Problem.rhoPhi erratum3Smoothness Ω / 50
    ring
  have hLBar_ge : 1 ≤ LBar := by linarith [hLBar_eq, hrhoPhi_ge]
  have hLBar_le : LBar ≤ 103 / 100 := by linarith [hLBar_eq, hrhoPhi_le]
  have hmin : min ((erratum3Problem.rhoPhi erratum3Smoothness Ω)⁻¹ * ζMax * LUnder)
      (min (ζMin * LUnder) (2 * η * (1 - c1))) = 1782 / 1000 := by
    rw [hLUnder, show min (ζMin * 1) (2 * η * (1 - c1)) = 1782 / 1000 by
      dsimp only [ζMin, η, c1]; norm_num]
    have hinv : (2 / 3 : ℝ) ≤ (erratum3Problem.rhoPhi erratum3Smoothness Ω)⁻¹ := by
      rw [show (2 / 3 : ℝ) = ((3 / 2 : ℝ))⁻¹ by norm_num]
      exact inv_anti₀ hrhoPhi_pos hrhoPhi_le
    apply min_eq_right; dsimp only [ζMax]; linarith
  have hcLam_eq : cLamPaper = (1782 / 1000 : ℝ) / LBar := by dsimp only [cLamPaper]; rw [hmin]
  have hcLam_pos : 0 < cLamPaper := hcLam_eq ▸ div_pos (by norm_num) (by linarith)
  have hcLam_gt : (1 : ℝ) < cLamPaper := by rw [hcLam_eq, lt_div_iff₀ (by linarith)]; linarith
  have hcLam_le : cLamPaper ≤ 1782 / 1000 := by rw [hcLam_eq, div_le_iff₀ (by linarith)]; linarith
  have hminPaper : min (cLamPaper * ‖g‖) cPrimePaper = cLamPaper := by
    rw [hg, norm_one, mul_one]; exact min_eq_left (le_mul_of_one_le_right hcLam_pos.le hrhoPhi_ge)
  have hminRep : min (cLamRepaired * ‖g‖) cPrimeRepaired = cLamRepaired := by
    rw [hg, norm_one, mul_one]
    exact min_eq_left (le_mul_of_one_le_right (by dsimp only [cLamRepaired, c1]; positivity)
      hrhoPhi_ge)
  have hFailAll : ∀ x' : ℝ, erratum3Problem.PhiK 1 0 1 x' - erratum3Problem.PhiK 1 0 1 1 >
      -min (cLamPaper * ‖g‖) cPrimePaper * ‖g‖ := fun x' ↦ by
    rw [hPhiK, hPhiK, hminPaper, hg, norm_one, mul_one]
    nlinarith [sq_nonneg x', hcLam_gt]
  have hRepaired : erratum3Problem.PhiK 1 0 1 x2 - erratum3Problem.PhiK 1 0 1 1 ≤
      -min (cLamRepaired * ‖g‖) cPrimeRepaired * ‖g‖ := by
    rw [hminRep, hg, norm_one, mul_one]
    have hx2_val : erratum3Problem.PhiK 1 0 1 x2 - erratum3Problem.PhiK 1 0 1 1 = -19 / 200 := by
      dsimp only [x2, R]; rw [hPhiK, hPhiK, hg]; dsimp only [ζ11]; simp only [smul_eq_mul]; norm_num
    rw [hx2_val]; dsimp only [cLamRepaired, c1]; linarith
  exact ⟨isEmbeddedSubmanifold_univ_real, hlow, hRpos, hΩ_comp, hRetr, hBds,
    by dsimp only [ζMin, ζ11, ζMax, η, c1]; norm_num, hg,
    by rw [hg, norm_one]; dsimp only [ζ11, ζMax]; norm_num,
    hArmijo0, hFailAll, hFailAll x2, hRepaired⟩

/-! ### Erratum 4: Existential $\gamma > 0$ Quantifier in Definition 1(a) -/

/-- General vacuity of an existential $\gamma > 0$ quantifier in the $\varepsilon$-RGS dual
stationarity condition: by compactness of `P.domH`, choosing $\gamma = (2 R + 1) / \varepsilon > 0$
forces $\gamma^{-1} \|y - \mathrm{prox}_{\gamma h}(y + \gamma \mathcal{A}(x))\| \le \varepsilon$
for every `y ∈ P.domH` and every `ε > 0`, so the existential condition ignores dual stationarity
entirely. -/
theorem erratum4_exists_gamma_ignores_dual {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (P : MinimaxProblem E₁ E₂) {ε : ℝ} (hε : 0 < ε) {x : E₁} {y : E₂}
    (hx : x ∈ P.M) (hy : y ∈ P.domH) (hgrad : ‖P.rgradXF x y‖ ≤ ε) :
    x ∈ P.M ∧ y ∈ P.domH ∧
      ∃ γ : ℝ, 0 < γ ∧
        max ‖P.rgradXF x y‖ (γ⁻¹ * ‖y - P.proxH γ (y + γ • P.A x)‖) ≤ ε := by
  have hR : 0 ≤ P.domRadius := P.domRadius_nonneg
  set γ : ℝ := (2 * P.domRadius + 1) / ε
  have hγ : 0 < γ := div_pos (by linarith) hε
  refine ⟨hx, hy, γ, hγ, max_le hgrad ?_⟩
  have hdiff : ‖y - P.proxH γ (y + γ • P.A x)‖ ≤ 2 * P.domRadius :=
    P.norm_sub_le_two_mul_domRadius hy (P.proxH_mem_domH hγ _)
  have hbound : γ⁻¹ * (2 * P.domRadius) ≤ ε := by
    rw [show γ⁻¹ * (2 * P.domRadius) = ε * (2 * P.domRadius / (2 * P.domRadius + 1)) by
      dsimp only [γ]; have h1 : (2 * P.domRadius + 1 : ℝ) ≠ 0 := by linarith
      have h2 : ε ≠ 0 := hε.ne'; field_simp]
    have hfrac : 2 * P.domRadius / (2 * P.domRadius + 1) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hγ.le)).trans hbound

/-- Concrete curved-manifold refutation on `sphereSPCAProblem` over $\mathbb{S}^2 \subset
\mathbb{R}^3$: at `(e₂, -e₂)`, `y = -e₂` is a global dual minimizer of `F(e₂, ·)` on `dom h` with
zero primal Riemannian gradient, yet satisfies the existential-$\gamma$ condition for every
`ε > 0` while failing the universal-$\gamma$ `MinimaxProblem.IsEpsRGS` condition for every
`ε < 1`. -/
theorem erratum4_def1a_exists_gamma_vacuous :
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    e2 ∈ sphereSPCAProblem.M ∧ -e2 ∈ sphereSPCAProblem.domH ∧
      sphereSPCAProblem.rgradXF e2 (-e2) = 0 ∧
      (∀ y ∈ sphereSPCAProblem.domH,
        sphereSPCAProblem.F e2 (-e2) ≤ sphereSPCAProblem.F e2 y) ∧
      sphereSPCAProblem.F e2 (-e2) < sphereSPCAProblem.F e2 e2 ∧
      (∀ {ε : ℝ}, 0 < ε →
        ∃ γ : ℝ, 0 < γ ∧
          max ‖sphereSPCAProblem.rgradXF e2 (-e2)‖
            (γ⁻¹ * ‖-e2 - sphereSPCAProblem.proxH γ (-e2 + γ • sphereSPCAProblem.A e2)‖) ≤ ε) ∧
      (∀ {ε : ℝ}, ε < 1 → ¬ sphereSPCAProblem.IsEpsRGS ε e2 (-e2)) := by
  obtain ⟨he2_mem, hneg_dom, hrgrad, hdual_min, hstrict, hnotRGS⟩ :=
    not_isEpsRGS_sphereSPCA_dualMin
  refine ⟨he2_mem, hneg_dom, hrgrad, hdual_min, hstrict, fun {ε} hε ↦ ?_, hnotRGS⟩
  have hgrad_le : ‖sphereSPCAProblem.rgradXF (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (-EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ ≤ ε := by
    rw [hrgrad, norm_zero]; exact hε.le
  exact (erratum4_exists_gamma_ignores_dual sphereSPCAProblem hε he2_mem hneg_dom hgrad_le).2.2

end Papers.arxiv_2409_19588

end
