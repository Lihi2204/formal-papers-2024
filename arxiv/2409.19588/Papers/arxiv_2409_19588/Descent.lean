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

public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import Papers.arxiv_2409_19588.ValueFunction

/-!
# Regularity Assumptions, Retraction Bounds, Descent Lemmas, and Smoothness Constants

This module formalizes the regularity assumptions, retraction bounds, Euclidean and Riemannian
descent inequalities, and uniform gradient and smoothness bounds of Xu, Jiang, Liu, and So
(`arXiv:2409.19588`, `RADA-arxiv-2026-version.tex`, *Mathematics of Operations Research*, 2026)
under standard Lean axioms.

## Main declarations

* `MinimaxProblem.levelSet`, `MinimaxProblem.levelSet_subset_M`,
  `MinimaxProblem.self_mem_levelSet`: primal sublevel set
  $\Omega_{x_1} := \{x \in \mathcal{M} \mid \Phi(x) \le \Phi(x_1) + \Upsilon\}$ and membership
  properties.
* `SmoothnessAssumptions`, `SmoothnessAssumptions.rhoA`,
  `SmoothnessAssumptions.norm_fderiv_A_le_rhoA`,
  `SmoothnessAssumptions.norm_adjoint_fderiv_A_le_rhoA`, `SmoothnessAssumptions.rhoA_nonneg`:
  Euclidean descent of $f$, Lipschitz regularity of $\mathcal{A}$ and $\nabla \mathcal{A}$ on
  $\mathrm{conv}\,\mathcal{M}$, and the Jacobian norm supremum $\rho_{\mathcal{A}}$.
* `MinimaxProblem.lemma_bound_retraction`: uniform first- and second-order retraction bounds
  $\alpha_1, \alpha_2 > 0$ on the tangent ball bundle over a compact sublevel set.
* `MinimaxProblem.ellK`, `MinimaxProblem.LK`, `MinimaxProblem.rhoPhi`, `MinimaxProblem.LUnder`,
  `MinimaxProblem.LBar`: Euclidean smoothness constant $\ell_k$, point-dependent Riemannian
  smoothness constant $L_k(x)$, gradient bound $\rho_\Phi$, and uniform bounds $\underline{L}$ and
  $\bar{L}$.
* `MinimaxProblem.isLipschitzGradOn_PhiK_sub_f`, `MinimaxProblem.lemma_euclidean_descent_PhiK`,
  `MinimaxProblem.lemma_riemannian_descent_PhiK_of_bounds`,
  `MinimaxProblem.lemma_riemannian_descent_PhiK`: Lipschitz smoothness of $P_k := \Phi_k - f$,
  Euclidean descent of $\Phi_k$ on $\mathcal{M}$, and Riemannian descent of $\Phi_k$ on the
  tangent ball bundle.
* `MinimaxProblem.norm_gradient_PhiK_le`, `MinimaxProblem.norm_gradient_PhiK_le_rhoPhi`,
  `MinimaxProblem.norm_rgrad_PhiK_le_rhoPhi`, `MinimaxProblem.LUnder_le_LK`,
  `MinimaxProblem.LK_le_LBar`, `MinimaxProblem.LUnder_pos_of_ellK_pos_or_rhoA_pos`: uniform
  gradient bounds and two-sided smoothness bounds for $L_k(x)$.

## Source correspondence

All references below refer to the compiled source `RADA-arxiv-2026-version.tex`
(`arXiv:2409.19588`, Section 4.1):

* **Assumption 2** (`\label{assumption: compact level set}`, lines 826–832): primal sublevel set
  $\Omega_{x_1}$ (`MinimaxProblem.levelSet`) and its compactness assumption
  `IsCompact (P.levelSet x1 upsilon)`.
* **Assumption 3** (`\label{assumption1}`, eqs. `(42)`, `(43a)`–`(43b)`, `(44)`, lines 833–853):
  Euclidean descent for $f$ `(42)`, Lipschitz bounds for $\mathcal{A}$ and $\nabla \mathcal{A}$
  `(43a)`–`(43b)`, and bounded Jacobian norm $\rho_{\mathcal{A}}$ `(44)`
  (`SmoothnessAssumptions`, `SmoothnessAssumptions.rhoA`).
* **Assumption 4** (`\label{assmption: retraction well defined}`, lines 855–857): well-defined
  local retraction on the tangent ball bundle $\mathcal{V}$ via
  `Optimization.IsEmbeddedRetractionOn`.
* **Lemma 2** (`\label{lemma Bound retraction}`, lines 859–865): first- and second-order
  retraction bounds $\alpha_1, \alpha_2 > 0$ (`MinimaxProblem.lemma_bound_retraction`).
* **Lemma 3** (`\label{lemma l-smooth E}`, eqs. `(45)`–`(49)`, lines 870–917): Lipschitz gradient
  regularity of $P_k = \Phi_k - f$ and its Euclidean descent `(49)`
  (`MinimaxProblem.isLipschitzGradOn_PhiK_sub_f`), Euclidean descent `(45)` with constant $\ell_k$
  `(46)` (`MinimaxProblem.lemma_euclidean_descent_PhiK`, `MinimaxProblem.ellK`), and Riemannian
  descent `(47)` with constant $L_k(x)$ `(48)` (`MinimaxProblem.lemma_riemannian_descent_PhiK`,
  `MinimaxProblem.lemma_riemannian_descent_PhiK_of_bounds`, `MinimaxProblem.LK`).
* **Smoothness bounds** (`\label{rhoPhi1}`,
  eqs. `(61)`–`(63)`, lines 1048–1062, and $\bar{L}$ at line 1111): constants $\rho_\Phi$ and
  $\underline{L}$ `(61)` (`MinimaxProblem.rhoPhi`, `MinimaxProblem.LUnder`), gradient bounds `(62)`
  (`MinimaxProblem.norm_gradient_PhiK_le_rhoPhi`, `MinimaxProblem.norm_rgrad_PhiK_le_rhoPhi`),
  lower bound `(63)` (`MinimaxProblem.LUnder_le_LK`,
  `MinimaxProblem.LUnder_pos_of_ellK_pos_or_rhoA_pos`), and upper bound $\bar{L}$ at line 1111
  (`MinimaxProblem.LBar`, `MinimaxProblem.LK_le_LBar`).

## Formalization Notes

None.
-/

@[expose] public section

open Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Compact Primal Sublevel Set $\Omega_{x_1}$ -/

namespace MinimaxProblem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

/-- The primal sublevel set
$\Omega_{x_1} := \{x \in \mathcal{M} \mid \Phi(x) \le \Phi(x_1) + \Upsilon\}$ of `P.Phi` over
`P.M` anchored at `x1` with offset `upsilon`. -/
def levelSet (x1 : E₁) (upsilon : ℝ) : Set E₁ :=
  {x ∈ P.M | P.Phi x ≤ P.Phi x1 + upsilon}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (x1 : E₁) (upsilon : ℝ) :
    P.levelSet x1 upsilon = {x ∈ P.M | P.Phi x ≤ P.Phi x1 + upsilon} := rfl

/-- Membership characterization for `levelSet`. -/
@[simp, grind =]
theorem mem_levelSet_iff {x1 : E₁} {upsilon : ℝ} {x : E₁} :
    x ∈ P.levelSet x1 upsilon ↔ x ∈ P.M ∧ P.Phi x ≤ P.Phi x1 + upsilon := Iff.rfl

/-- Every level set `P.levelSet x1 upsilon` is a subset of the constraint manifold `P.M`. -/
theorem levelSet_subset_M (x1 : E₁) (upsilon : ℝ) : P.levelSet x1 upsilon ⊆ P.M :=
  fun _ hx ↦ hx.1

/-- Whenever `x1 ∈ P.M` and `0 ≤ upsilon`, the base point `x1` lies in `P.levelSet x1 upsilon`. -/
theorem self_mem_levelSet {x1 : E₁} {upsilon : ℝ} (hx1 : x1 ∈ P.M) (hups : 0 ≤ upsilon) :
    x1 ∈ P.levelSet x1 upsilon :=
  ⟨hx1, by linarith⟩

end MinimaxProblem

/-! ### Smoothness and Lipschitz Conditions on $f$ and $\mathcal{A}$ -/

/-- Smoothness and Lipschitz regularity hypotheses for a minimax problem: Euclidean quadratic
descent for $f$ on $\mathcal{M}$, Lipschitz continuity of $\mathcal{A}$ and its Fréchet derivative
$\nabla \mathcal{A}$ on $\mathrm{conv}\,\mathcal{M}$, and uniform boundedness of
$\|\nabla \mathcal{A}\|$ on $\mathrm{conv}\,\mathcal{M}$. -/
structure SmoothnessAssumptions {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (P : MinimaxProblem E₁ E₂) where
  /-- Euclidean descent constant $L_f \ge 0$ for $f$ over $\mathcal{M}$. -/
  Lf : ℝ
  /-- Nonnegativity of $L_f$. -/
  Lf_nonneg : 0 ≤ Lf
  /-- Euclidean quadratic upper bound for $f$ over $\mathcal{M}$. -/
  f_descent : ∀ x ∈ P.M, ∀ x' ∈ P.M,
    P.f x' ≤ P.f x + ⟪gradient P.f x, x' - x⟫_ℝ + (Lf / 2) * ‖x' - x‖ ^ 2
  /-- Lipschitz constant $L_{\mathcal{A}}^0 \ge 0$ of $\mathcal{A}$ on
  $\mathrm{conv}\,\mathcal{M}$. -/
  LA0 : ℝ
  /-- Nonnegativity of $L_{\mathcal{A}}^0$. -/
  LA0_nonneg : 0 ≤ LA0
  /-- Lipschitz continuity of $\mathcal{A}$ on $\mathrm{conv}\,\mathcal{M}$. -/
  A_lipschitz : ∀ x ∈ convexHull ℝ P.M, ∀ x' ∈ convexHull ℝ P.M,
    ‖P.A x - P.A x'‖ ≤ LA0 * ‖x - x'‖
  /-- Lipschitz constant $L_{\mathcal{A}}^1 \ge 0$ of $\nabla \mathcal{A}$ on
  $\mathrm{conv}\,\mathcal{M}$. -/
  LA1 : ℝ
  /-- Nonnegativity of $L_{\mathcal{A}}^1$. -/
  LA1_nonneg : 0 ≤ LA1
  /-- Lipschitz continuity of $\nabla \mathcal{A}$ on $\mathrm{conv}\,\mathcal{M}$. -/
  fderiv_A_lipschitz : ∀ x ∈ convexHull ℝ P.M, ∀ x' ∈ convexHull ℝ P.M,
    ‖fderiv ℝ P.A x - fderiv ℝ P.A x'‖ ≤ LA1 * ‖x - x'‖
  /-- Uniform boundedness of $\|\nabla \mathcal{A}(x)\|$ on $\mathrm{conv}\,\mathcal{M}$. -/
  bddAbove_norm_fderiv_A : BddAbove ((fun x ↦ ‖fderiv ℝ P.A x‖) '' convexHull ℝ P.M)

namespace SmoothnessAssumptions

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂}

/-- The supremum Jacobian norm
$\rho_{\mathcal{A}} := \sup_{x \in \mathrm{conv}\,\mathcal{M}} \|\nabla \mathcal{A}(x)\|$. -/
def rhoA (_ : SmoothnessAssumptions P) : ℝ :=
  sSup ((fun x ↦ ‖fderiv ℝ P.A x‖) '' convexHull ℝ P.M)

/-- Definitional unfolding of `rhoA`. -/
theorem rhoA_def (hS : SmoothnessAssumptions P) :
    hS.rhoA = sSup ((fun x ↦ ‖fderiv ℝ P.A x‖) '' convexHull ℝ P.M) := rfl

/-- For every `x ∈ convexHull ℝ P.M`, `‖fderiv ℝ P.A x‖ ≤ hS.rhoA`. -/
theorem norm_fderiv_A_le_rhoA (hS : SmoothnessAssumptions P) {x : E₁}
    (hx : x ∈ convexHull ℝ P.M) :
    ‖fderiv ℝ P.A x‖ ≤ hS.rhoA :=
  le_csSup hS.bddAbove_norm_fderiv_A (mem_image_of_mem _ hx)

/-- For every `x ∈ convexHull ℝ P.M`, the adjoint Jacobian norm also satisfies
`‖(fderiv ℝ P.A x).adjoint‖ ≤ hS.rhoA`. -/
theorem norm_adjoint_fderiv_A_le_rhoA (hS : SmoothnessAssumptions P) {x : E₁}
    (hx : x ∈ convexHull ℝ P.M) :
    ‖(fderiv ℝ P.A x).adjoint‖ ≤ hS.rhoA := by
  rw [LinearIsometryEquiv.norm_map]
  exact hS.norm_fderiv_A_le_rhoA hx

/-- Nonnegativity of `hS.rhoA` whenever `P.M` is nonempty. -/
theorem rhoA_nonneg (hS : SmoothnessAssumptions P) (hM : P.M.Nonempty) : 0 ≤ hS.rhoA := by
  obtain ⟨x, hx⟩ := hM
  exact (norm_nonneg _).trans (hS.norm_fderiv_A_le_rhoA (subset_convexHull ℝ P.M hx))

end SmoothnessAssumptions

/-! ### Retraction Bounds, Smoothness Constants, Descent Inequalities, and Uniform Bounds -/

namespace MinimaxProblem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

/-- On a `C^r` (`1 ≤ r`) embedded submanifold `P.M` with a compact primal sublevel set
`P.levelSet x1 upsilon` and a `C^2` embedded retraction `R` on its tangent ball bundle of radius
`ϱ`, there exist uniform constants $\alpha_1, \alpha_2 > 0$ such that
$\|\mathrm{R}_x(v) - x\| \le \alpha_1 \|v\|$ and $\|\mathrm{R}_x(v) - x - v\| \le \alpha_2 \|v\|^2$
for all `(x, v) ∈ Optimization.tangentBallBundle P.M (P.levelSet x1 upsilon) ϱ`. -/
theorem lemma_bound_retraction {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    {x1 : E₁} {upsilon ϱ : ℝ} (hΩ : IsCompact (P.levelSet x1 upsilon))
    {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M (P.levelSet x1 upsilon) ϱ R) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M (P.levelSet x1 upsilon) ϱ →
        ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2 :=
  hR.exists_retraction_bounds hr hM (P.levelSet_subset_M x1 upsilon) hΩ

/-! #### Smoothness and Gradient-Bound Constants -/

/-- The Euclidean smoothness constant $\ell_k := L_f + R L_{\mathcal{A}}^1 +
\rho_{\mathcal{A}} L_{\mathcal{A}}^0 / (\lambda + \beta)$ of the regularized value function
$\Phi_k$. -/
def ellK (hS : SmoothnessAssumptions P) (lam beta : ℝ) : ℝ :=
  hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / (lam + beta)

/-- Definitional unfolding of `ellK`. -/
theorem ellK_def (hS : SmoothnessAssumptions P) (lam beta : ℝ) :
    P.ellK hS lam beta =
      hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / (lam + beta) := rfl

/-- Nonnegativity of `P.ellK hS lam beta` when `P.M` is nonempty and `0 < lam + beta`. -/
theorem ellK_nonneg (hS : SmoothnessAssumptions P) (hM : P.M.Nonempty)
    {lam beta : ℝ} (hpos : 0 < lam + beta) :
    0 ≤ P.ellK hS lam beta := by
  rw [ellK_def]
  have h1 : 0 ≤ hS.Lf := hS.Lf_nonneg
  have h2 : 0 ≤ P.domRadius := P.domRadius_nonneg
  have h3 : 0 ≤ hS.LA1 := hS.LA1_nonneg
  have h4 : 0 ≤ hS.rhoA := hS.rhoA_nonneg hM
  have h5 : 0 ≤ hS.LA0 := hS.LA0_nonneg
  positivity

/-- The point-dependent Riemannian smoothness constant
$L_k(x) := \ell_k \alpha_1^2 + 2(\|\nabla f(x)\| + \rho_{\mathcal{A}} R)\alpha_2$. -/
def LK (hS : SmoothnessAssumptions P) (α₁ α₂ lam beta : ℝ) (x : E₁) : ℝ :=
  P.ellK hS lam beta * α₁ ^ 2 + 2 * (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * α₂

/-- Definitional unfolding of `LK`. -/
theorem LK_def (hS : SmoothnessAssumptions P) (α₁ α₂ lam beta : ℝ) (x : E₁) :
    P.LK hS α₁ α₂ lam beta x =
      P.ellK hS lam beta * α₁ ^ 2 +
        2 * (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * α₂ := rfl

/-- The uniform gradient upper bound
$\rho_\Phi := \sup_{x \in \Omega} \|\nabla f(x)\| + \rho_{\mathcal{A}} R$ over a subset `Ω`. -/
def rhoPhi (hS : SmoothnessAssumptions P) (Ω : Set E₁) : ℝ :=
  sSup ((fun x ↦ ‖gradient P.f x‖) '' Ω) + hS.rhoA * P.domRadius

/-- Definitional unfolding of `rhoPhi`. -/
theorem rhoPhi_def (hS : SmoothnessAssumptions P) (Ω : Set E₁) :
    P.rhoPhi hS Ω = sSup ((fun x ↦ ‖gradient P.f x‖) '' Ω) + hS.rhoA * P.domRadius := rfl

/-- The uniform lower bound $\underline{L} := \ell_1 \alpha_1^2 + 2 \rho_{\mathcal{A}} R \alpha_2$
on the point-dependent Riemannian smoothness constant $L_k(x)$. -/
def LUnder (hS : SmoothnessAssumptions P) (α₁ α₂ lam beta1 : ℝ) : ℝ :=
  P.ellK hS lam beta1 * α₁ ^ 2 + 2 * hS.rhoA * P.domRadius * α₂

/-- Definitional unfolding of `LUnder`. -/
theorem LUnder_def (hS : SmoothnessAssumptions P) (α₁ α₂ lam beta1 : ℝ) :
    P.LUnder hS α₁ α₂ lam beta1 =
      P.ellK hS lam beta1 * α₁ ^ 2 + 2 * hS.rhoA * P.domRadius * α₂ := rfl

/-- The uniform upper bound
$\bar{L} := \alpha_1^2 \bigl(L_f + R L_{\mathcal{A}}^1 + \rho_{\mathcal{A}} L_{\mathcal{A}}^0 /
\lambda\bigr) + 2 \rho_\Phi \alpha_2$ on the point-dependent Riemannian smoothness constant
$L_k(x)$. -/
def LBar (hS : SmoothnessAssumptions P) (Ω : Set E₁) (α₁ α₂ lam : ℝ) : ℝ :=
  α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / lam) +
    2 * P.rhoPhi hS Ω * α₂

/-- Definitional unfolding of `LBar`. -/
theorem LBar_def (hS : SmoothnessAssumptions P) (Ω : Set E₁) (α₁ α₂ lam : ℝ) :
    P.LBar hS Ω α₁ α₂ lam =
      α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / lam) +
        2 * P.rhoPhi hS Ω * α₂ := rfl

/-! #### Gradient Continuity and Pointwise Gradient Bound -/

/-- Continuity of the Euclidean gradient `gradient P.f` from $C^1$ regularity of `P.f`. -/
theorem continuous_gradient_f : Continuous (gradient P.f) := by
  have hfd : Continuous (fderiv ℝ P.f) := P.contDiff_f.continuous_fderiv one_ne_zero
  exact ((InnerProductSpace.toDual ℝ E₁).symm.continuous).comp hfd

/-- Pointwise Euclidean gradient norm bound for $\Phi_k$ on $\mathrm{conv}\,\mathcal{M}$:
$\|\nabla \Phi_k(x)\| \le \|\nabla f(x)\| + \rho_{\mathcal{A}} R$. -/
theorem norm_gradient_PhiK_le (hS : SmoothnessAssumptions P) {lam beta : ℝ}
    (hpos : 0 < lam + beta) (yk : E₂) {x : E₁} (hx : x ∈ convexHull ℝ P.M) :
    ‖gradient (P.PhiK lam beta yk) x‖ ≤ ‖gradient P.f x‖ + hS.rhoA * P.domRadius := by
  rw [P.gradient_PhiK hpos yk x, gradXF_def]
  have htri : ‖gradient P.f x + (fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x)‖ ≤
      ‖gradient P.f x‖ + ‖(fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x)‖ :=
    norm_add_le _ _
  have hop : ‖(fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x)‖ ≤
      ‖(fderiv ℝ P.A x).adjoint‖ * ‖P.yUpdate lam beta yk x‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have hadj : ‖(fderiv ℝ P.A x).adjoint‖ ≤ hS.rhoA := hS.norm_adjoint_fderiv_A_le_rhoA hx
  have hy : ‖P.yUpdate lam beta yk x‖ ≤ P.domRadius :=
    P.norm_le_domRadius (P.yUpdate_mem_domH hpos yk x)
  have hrhoA : 0 ≤ hS.rhoA := (norm_nonneg _).trans hadj
  have hmul : ‖(fderiv ℝ P.A x).adjoint‖ * ‖P.yUpdate lam beta yk x‖ ≤
      hS.rhoA * P.domRadius :=
    mul_le_mul hadj hy (norm_nonneg _) hrhoA
  linarith

/-! #### Euclidean and Riemannian Descent Properties of $\Phi_k$ -/

/-- Smoothness of the difference $P_k := \Phi_k - f$ on $\mathrm{conv}\,\mathcal{M}$: $P_k$ has
Fréchet gradient $x \mapsto \nabla \mathcal{A}(x)^\top
\mathrm{prox}_{h/(\lambda+\beta)}\bigl((\mathcal{A}(x)+\beta y_k)/(\lambda+\beta)\bigr)$, which is
$(R L_{\mathcal{A}}^1 + \rho_{\mathcal{A}} L_{\mathcal{A}}^0 / (\lambda + \beta))$-Lipschitz on
$\mathrm{conv}\,\mathcal{M}$. -/
theorem isLipschitzGradOn_PhiK_sub_f (hS : SmoothnessAssumptions P) {lam beta : ℝ}
    (hpos : 0 < lam + beta) (yk : E₂) :
    PaperLib.Optimization.IsLipschitzGradOn
      (P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / (lam + beta))
      (fun x ↦ P.PhiK lam beta yk x - P.f x)
      (fun x ↦ (fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x))
      (convexHull ℝ P.M) := by
  have hrhoA_nn : 0 ≤ hS.rhoA := by
    rw [hS.rhoA_def]
    exact Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg _)
  have hL_nn : 0 ≤ P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / (lam + beta) := by
    have hR := P.domRadius_nonneg
    have hLA1 := hS.LA1_nonneg
    have hLA0 := hS.LA0_nonneg
    positivity
  rw [PaperLib.Optimization.isLipschitzGradOn_iff]
  refine ⟨hL_nn, fun x _ ↦ ?_, fun x hx x' hx' ↦ ?_⟩
  · have hPhiK : HasFDerivAt (P.PhiK lam beta yk)
        (InnerProductSpace.toDual ℝ E₁ (P.gradXF x (P.yUpdate lam beta yk x))) x :=
      (P.hasGradientAt_PhiK hpos yk x).hasFDerivAt
    have hf : HasFDerivAt P.f (InnerProductSpace.toDual ℝ E₁ (gradient P.f x)) x :=
      (P.contDiff_f.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    have hsub : HasFDerivAt (fun z ↦ P.PhiK lam beta yk z - P.f z)
        (InnerProductSpace.toDual ℝ E₁ (P.gradXF x (P.yUpdate lam beta yk x)) -
          InnerProductSpace.toDual ℝ E₁ (gradient P.f x)) x :=
      hPhiK.fun_sub hf
    have heq : InnerProductSpace.toDual ℝ E₁ (P.gradXF x (P.yUpdate lam beta yk x)) -
        InnerProductSpace.toDual ℝ E₁ (gradient P.f x) =
        innerSL ℝ ((fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x)) := by
      ext v
      simp only [sub_apply, InnerProductSpace.toDual_apply_apply,
        innerSL_apply_apply, gradXF_def, inner_add_left]
      ring
    rwa [heq] at hsub
  · set Bx : E₂ := P.yUpdate lam beta yk x
    set Bx' : E₂ := P.yUpdate lam beta yk x'
    have hsplit : (fderiv ℝ P.A x).adjoint Bx - (fderiv ℝ P.A x').adjoint Bx' =
        ((fderiv ℝ P.A x).adjoint - (fderiv ℝ P.A x').adjoint) Bx +
          (fderiv ℝ P.A x').adjoint (Bx - Bx') := by
      simp only [sub_apply, map_sub]
      abel
    have htri : ‖(fderiv ℝ P.A x).adjoint Bx - (fderiv ℝ P.A x').adjoint Bx'‖ ≤
        ‖((fderiv ℝ P.A x).adjoint - (fderiv ℝ P.A x').adjoint) Bx‖ +
          ‖(fderiv ℝ P.A x').adjoint (Bx - Bx')‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hterm1 : ‖((fderiv ℝ P.A x).adjoint - (fderiv ℝ P.A x').adjoint) Bx‖ ≤
        P.domRadius * hS.LA1 * ‖x - x'‖ := by
      have hadj_sub : ‖(fderiv ℝ P.A x).adjoint - (fderiv ℝ P.A x').adjoint‖ =
          ‖fderiv ℝ P.A x - fderiv ℝ P.A x'‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      have hBx : ‖Bx‖ ≤ P.domRadius := P.norm_le_domRadius (P.yUpdate_mem_domH hpos yk x)
      calc ‖((fderiv ℝ P.A x).adjoint - (fderiv ℝ P.A x').adjoint) Bx‖
          ≤ ‖(fderiv ℝ P.A x).adjoint - (fderiv ℝ P.A x').adjoint‖ * ‖Bx‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ P.A x - fderiv ℝ P.A x'‖ * ‖Bx‖ := by rw [hadj_sub]
        _ ≤ (hS.LA1 * ‖x - x'‖) * P.domRadius :=
            mul_le_mul (hS.fderiv_A_lipschitz x hx x' hx') hBx (norm_nonneg _)
              (mul_nonneg hS.LA1_nonneg (norm_nonneg _))
        _ = P.domRadius * hS.LA1 * ‖x - x'‖ := by ring
    have hprox_lip : ‖Bx - Bx'‖ ≤ (lam + beta)⁻¹ * (hS.LA0 * ‖x - x'‖) := by
      have hτ : 0 < (lam + beta)⁻¹.toNNReal := Real.toNNReal_pos.mpr (inv_pos.mpr hpos)
      have hlip := TauCeti.lipschitzWith_proximalMap P.proper_h P.convex_h P.lsc_h hτ
      have hdist := hlip.dist_le_mul ((lam + beta)⁻¹ • (P.A x + beta • yk))
        ((lam + beta)⁻¹ • (P.A x' + beta • yk))
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hdist
      have harg : (lam + beta)⁻¹ • (P.A x + beta • yk) -
          (lam + beta)⁻¹ • (P.A x' + beta • yk) = (lam + beta)⁻¹ • (P.A x - P.A x') := by
        rw [← smul_sub, add_sub_add_right_eq_sub]
      rw [harg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)] at hdist
      have hB_eq : ‖Bx - Bx'‖ ≤ (lam + beta)⁻¹ * ‖P.A x - P.A x'‖ := by
        simpa only [Bx, Bx', yUpdate_def, proxH_def] using hdist
      exact hB_eq.trans
        (mul_le_mul_of_nonneg_left (hS.A_lipschitz x hx x' hx') (inv_nonneg.mpr hpos.le))
    have hterm2 : ‖(fderiv ℝ P.A x').adjoint (Bx - Bx')‖ ≤
        hS.rhoA * hS.LA0 / (lam + beta) * ‖x - x'‖ := by
      calc ‖(fderiv ℝ P.A x').adjoint (Bx - Bx')‖
          ≤ ‖(fderiv ℝ P.A x').adjoint‖ * ‖Bx - Bx'‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ hS.rhoA * ((lam + beta)⁻¹ * (hS.LA0 * ‖x - x'‖)) :=
            mul_le_mul (hS.norm_adjoint_fderiv_A_le_rhoA hx') hprox_lip (norm_nonneg _) hrhoA_nn
        _ = hS.rhoA * hS.LA0 / (lam + beta) * ‖x - x'‖ := by ring
    linarith

/-- Euclidean descent inequality for the regularized value function $\Phi_k$: under
`SmoothnessAssumptions P`, for any `x, x' ∈ P.M` and `0 < lam + beta`,
$\Phi_k(x') \le \Phi_k(x) + \langle \nabla \Phi_k(x), x' - x \rangle +
\frac{\ell_k}{2}\|x' - x\|^2$. -/
theorem lemma_euclidean_descent_PhiK (hS : SmoothnessAssumptions P) {lam beta : ℝ}
    (hpos : 0 < lam + beta) (yk : E₂) {x x' : E₁} (hx : x ∈ P.M) (hx' : x' ∈ P.M) :
    P.PhiK lam beta yk x' ≤
      P.PhiK lam beta yk x + ⟪gradient (P.PhiK lam beta yk) x, x' - x⟫_ℝ +
        (P.ellK hS lam beta / 2) * ‖x' - x‖ ^ 2 := by
  have hPk := (P.isLipschitzGradOn_PhiK_sub_f hS hpos yk).apply_le_add_inner_add_div_norm_sq
    (convex_convexHull ℝ P.M) (subset_convexHull ℝ P.M hx) (subset_convexHull ℝ P.M hx')
  have hf := hS.f_descent x hx x' hx'
  have hinner : ⟪gradient (P.PhiK lam beta yk) x, x' - x⟫_ℝ =
      ⟪gradient P.f x, x' - x⟫_ℝ +
        ⟪(fderiv ℝ P.A x).adjoint (P.yUpdate lam beta yk x), x' - x⟫_ℝ := by
    rw [P.gradient_PhiK hpos yk x, gradXF_def, inner_add_left]
  rw [ellK_def, hinner]
  linarith

/-- Parametric Riemannian descent inequality for $\Phi_k$ on a tangent ball bundle
`Optimization.tangentBallBundle P.M Ω ϱ` given explicit first- and second-order retraction bounds
with constants `α₁, α₂`:
$\Phi_k(\mathrm{R}_x(v)) \le \Phi_k(x) + \langle \mathrm{grad}\,\Phi_k(x), v \rangle +
\frac{L_k(x)}{2}\|v\|^2$. -/
theorem lemma_riemannian_descent_PhiK_of_bounds (hS : SmoothnessAssumptions P)
    {lam beta α₁ α₂ ϱ : ℝ} {Ω : Set E₁} {R : E₁ → E₁ → E₁} (hpos : 0 < lam + beta)
    (hΩM : Ω ⊆ P.M)
    (hR_mem : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ → R x v ∈ P.M)
    (hR_bds : ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ →
      ‖R x v - x‖ ≤ α₁ * ‖v‖ ∧ ‖R x v - x - v‖ ≤ α₂ * ‖v‖ ^ 2)
    (yk : E₂) {x v : E₁} (hxv : (x, v) ∈ Optimization.tangentBallBundle P.M Ω ϱ) :
    P.PhiK lam beta yk (R x v) ≤
      P.PhiK lam beta yk x + ⟪Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x, v⟫_ℝ +
        (P.LK hS α₁ α₂ lam beta x / 2) * ‖v‖ ^ 2 := by
  have hxM : x ∈ P.M := hΩM hxv.1
  have hRxvM : R x v ∈ P.M := hR_mem hxv
  have hgrad : HasGradientAt (P.PhiK lam beta yk) (gradient (P.PhiK lam beta yk) x) x := by
    rw [P.gradient_PhiK hpos yk x]
    exact P.hasGradientAt_PhiK hpos yk x
  have hdesc := Optimization.riemannian_descent_le_of_retraction_bounds
    (M := P.M) (φ := P.PhiK lam beta yk) (R := R)
    (P.ellK_nonneg hS ⟨x, hxM⟩ hpos)
    (P.norm_gradient_PhiK_le hS hpos yk (subset_convexHull ℝ P.M hxM))
    hgrad hxv.2.1
    (P.lemma_euclidean_descent_PhiK hS hpos yk hxM hRxvM)
    (hR_bds hxv).1 (hR_bds hxv).2
  simpa only [LK_def] using hdesc

/-- Riemannian descent inequality for $\Phi_k$ on the tangent ball bundle over a compact primal
sublevel set `P.levelSet x1 upsilon`: on a `C^r` (`1 ≤ r`) embedded submanifold `P.M` equipped with
`SmoothnessAssumptions P` and a `C^2` embedded retraction `R` on
`Optimization.tangentBallBundle P.M (P.levelSet x1 upsilon) ϱ`, there exist uniform constants
$\alpha_1, \alpha_2 > 0$ such that
$\Phi_k(\mathrm{R}_x(v)) \le \Phi_k(x) + \langle \mathrm{grad}\,\Phi_k(x), v \rangle +
\frac{L_k(x)}{2}\|v\|^2$ for all `(x, v)` in the tangent ball bundle. -/
theorem lemma_riemannian_descent_PhiK {r : ℕ∞ω} {d : ℕ} (hr : 1 ≤ r)
    (hM : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E₁) r d P.M)
    {x1 : E₁} {upsilon ϱ : ℝ}
    (hΩ : IsCompact (P.levelSet x1 upsilon))
    (hS : SmoothnessAssumptions P)
    {R : E₁ → E₁ → E₁}
    (hR : Optimization.IsEmbeddedRetractionOn P.M (P.levelSet x1 upsilon) ϱ R)
    {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧
      ∀ ⦃x v : E₁⦄, (x, v) ∈ Optimization.tangentBallBundle P.M (P.levelSet x1 upsilon) ϱ →
        P.PhiK lam beta yk (R x v) ≤ P.PhiK lam beta yk x +
          ⟪Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x, v⟫_ℝ +
          (P.LK hS α₁ α₂ lam beta x / 2) * ‖v‖ ^ 2 := by
  obtain ⟨α₁, α₂, hα₁, hα₂, hR_bds⟩ := P.lemma_bound_retraction hr hM hΩ hR
  exact ⟨α₁, α₂, hα₁, hα₂, fun _ _ hxv ↦
    P.lemma_riemannian_descent_PhiK_of_bounds hS hpos (P.levelSet_subset_M x1 upsilon)
      hR.mem_manifold hR_bds yk hxv⟩

/-! #### Uniform Gradient and Smoothness Bounds -/

/-- Uniform Euclidean gradient norm bound on a compact subset `Ω ⊆ P.M`: for every `x ∈ Ω`,
$\|\nabla \Phi_k(x)\| \le \rho_\Phi$. -/
theorem norm_gradient_PhiK_le_rhoPhi (hS : SmoothnessAssumptions P) {lam beta : ℝ}
    (hpos : 0 < lam + beta) {Ω : Set E₁} (hΩM : Ω ⊆ P.M) (hΩ : IsCompact Ω)
    (yk : E₂) {x : E₁} (hx : x ∈ Ω) :
    ‖gradient (P.PhiK lam beta yk) x‖ ≤ P.rhoPhi hS Ω := by
  have h1 := P.norm_gradient_PhiK_le hS hpos yk (subset_convexHull ℝ P.M (hΩM hx))
  have hbdd : BddAbove ((fun z ↦ ‖gradient P.f z‖) '' Ω) :=
    (hΩ.image P.continuous_gradient_f.norm).bddAbove
  have h2 : ‖gradient P.f x‖ ≤ sSup ((fun z ↦ ‖gradient P.f z‖) '' Ω) :=
    le_csSup hbdd (mem_image_of_mem _ hx)
  rw [rhoPhi_def]
  linarith

/-- Uniform Riemannian gradient norm bound on a compact subset `Ω ⊆ P.M`: for every `x ∈ Ω`,
$\|\mathrm{grad}\,\Phi_k(x)\| \le \rho_\Phi$. -/
theorem norm_rgrad_PhiK_le_rhoPhi (hS : SmoothnessAssumptions P) {lam beta : ℝ}
    (hpos : 0 < lam + beta) {Ω : Set E₁} (hΩM : Ω ⊆ P.M) (hΩ : IsCompact Ω)
    (yk : E₂) {x : E₁} (hx : x ∈ Ω) :
    ‖Optimization.embeddedRGrad P.M (P.PhiK lam beta yk) x‖ ≤ P.rhoPhi hS Ω :=
  (Optimization.norm_embeddedRGrad_le P.M (P.PhiK lam beta yk) x).trans
    (P.norm_gradient_PhiK_le_rhoPhi hS hpos hΩM hΩ yk hx)

/-- Nonnegativity of $\rho_\Phi$ for any nonempty `Ω ⊆ P.M`. -/
theorem rhoPhi_nonneg (hS : SmoothnessAssumptions P) {Ω : Set E₁}
    (hΩ : Ω.Nonempty) (hΩM : Ω ⊆ P.M) :
    0 ≤ P.rhoPhi hS Ω := by
  rw [rhoPhi_def]
  have h1 : 0 ≤ sSup ((fun x ↦ ‖gradient P.f x‖) '' Ω) :=
    Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)
  have h2 : 0 ≤ hS.rhoA * P.domRadius :=
    mul_nonneg (hS.rhoA_nonneg (hΩ.mono hΩM)) P.domRadius_nonneg
  linarith

/-- Uniform lower bound on the Riemannian smoothness constant $L_k(x)$: for `0 < lam`,
`0 ≤ beta ≤ beta1`, `0 ≤ α₂`, and `x ∈ P.M`, $\underline{L} \le L_k(x)$. -/
theorem LUnder_le_LK (hS : SmoothnessAssumptions P) {α₁ α₂ lam beta beta1 : ℝ}
    (hlam : 0 < lam) (hbeta : 0 ≤ beta) (hbeta_le : beta ≤ beta1) (hα₂ : 0 ≤ α₂)
    {x : E₁} (hx : x ∈ P.M) :
    P.LUnder hS α₁ α₂ lam beta1 ≤ P.LK hS α₁ α₂ lam beta x := by
  rw [LUnder_def, LK_def]
  have hrhoA : 0 ≤ hS.rhoA := hS.rhoA_nonneg ⟨x, hx⟩
  have hnum : 0 ≤ hS.rhoA * hS.LA0 := mul_nonneg hrhoA hS.LA0_nonneg
  have hpos : 0 < lam + beta := by linarith
  have hden : lam + beta ≤ lam + beta1 := by linarith
  have hell : P.ellK hS lam beta1 ≤ P.ellK hS lam beta := by
    rw [ellK_def, ellK_def]
    gcongr
  have h1 : P.ellK hS lam beta1 * α₁ ^ 2 ≤ P.ellK hS lam beta * α₁ ^ 2 :=
    mul_le_mul_of_nonneg_right hell (sq_nonneg α₁)
  have h2 : 2 * hS.rhoA * P.domRadius * α₂ ≤
      2 * (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * α₂ := by
    have hgrad : 0 ≤ ‖gradient P.f x‖ := norm_nonneg _
    nlinarith
  linarith

/-- Uniform upper bound on the Riemannian smoothness constant $L_k(x)$: for `0 < lam`,
`0 ≤ beta`, `0 ≤ α₂`, compact `Ω ⊆ P.M`, and `x ∈ Ω`, $L_k(x) \le \bar{L}$. -/
theorem LK_le_LBar (hS : SmoothnessAssumptions P) {α₁ α₂ lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 ≤ beta) (hα₂ : 0 ≤ α₂)
    {Ω : Set E₁} (hΩM : Ω ⊆ P.M) (hΩ : IsCompact Ω) {x : E₁} (hx : x ∈ Ω) :
    P.LK hS α₁ α₂ lam beta x ≤ P.LBar hS Ω α₁ α₂ lam := by
  rw [LK_def, LBar_def, ellK_def, rhoPhi_def]
  have hrhoA : 0 ≤ hS.rhoA := hS.rhoA_nonneg ⟨x, hΩM hx⟩
  have hnum : 0 ≤ hS.rhoA * hS.LA0 := mul_nonneg hrhoA hS.LA0_nonneg
  have hdiv : hS.rhoA * hS.LA0 / (lam + beta) ≤ hS.rhoA * hS.LA0 / lam :=
    div_le_div_of_nonneg_left hnum hlam (by linarith)
  have h1 : (hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / (lam + beta)) * α₁ ^ 2 ≤
      α₁ ^ 2 * (hS.Lf + P.domRadius * hS.LA1 + hS.rhoA * hS.LA0 / lam) := by
    rw [mul_comm (α₁ ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg α₁)
  have hbdd : BddAbove ((fun z ↦ ‖gradient P.f z‖) '' Ω) :=
    (hΩ.image P.continuous_gradient_f.norm).bddAbove
  have hgrad : ‖gradient P.f x‖ ≤ sSup ((fun z ↦ ‖gradient P.f z‖) '' Ω) :=
    le_csSup hbdd (mem_image_of_mem _ hx)
  have h2 : 2 * (‖gradient P.f x‖ + hS.rhoA * P.domRadius) * α₂ ≤
      2 * (sSup ((fun z ↦ ‖gradient P.f z‖) '' Ω) + hS.rhoA * P.domRadius) * α₂ := by
    nlinarith
  linarith

/-- Strict positivity of $\underline{L}$: when $\alpha_1 > 0$, $\alpha_2 > 0$, $\lambda > 0$,
$\beta_1 \ge 0$, $\mathcal{M}$ is nonempty, and either $\ell_1 > 0$ or $\rho_{\mathcal{A}} R > 0$,
we have $0 < \underline{L}$. -/
theorem LUnder_pos_of_ellK_pos_or_rhoA_pos (hS : SmoothnessAssumptions P)
    {α₁ α₂ lam beta1 : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hlam : 0 < lam) (hbeta1 : 0 ≤ beta1)
    (hM : P.M.Nonempty) (hpos : 0 < P.ellK hS lam beta1 ∨ 0 < hS.rhoA * P.domRadius) :
    0 < P.LUnder hS α₁ α₂ lam beta1 := by
  rw [LUnder_def]
  have hell : 0 ≤ P.ellK hS lam beta1 := P.ellK_nonneg hS hM (by linarith)
  have hrhoR : 0 ≤ hS.rhoA * P.domRadius := mul_nonneg (hS.rhoA_nonneg hM) P.domRadius_nonneg
  rcases hpos with h1 | h2
  · have hterm1 : 0 < P.ellK hS lam beta1 * α₁ ^ 2 := mul_pos h1 (sq_pos_of_pos hα₁)
    have hterm2 : 0 ≤ 2 * hS.rhoA * P.domRadius * α₂ := by nlinarith
    linarith
  · have hterm1 : 0 ≤ P.ellK hS lam beta1 * α₁ ^ 2 := mul_nonneg hell (sq_nonneg α₁)
    have hterm2 : 0 < 2 * hS.rhoA * P.domRadius * α₂ := by nlinarith
    linarith

end MinimaxProblem

end Papers.arxiv_2409_19588

end
