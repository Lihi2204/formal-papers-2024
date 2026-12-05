module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Daniil Medyakov, Gleb Molodtsov, Aleksandr Beznosikov, "Effective Method with
Compression for Distributed and Federated Cocoercive Variational Inequalities",
arXiv:2412.14935 (arXiv:2412.14935v1), https://arxiv.org/abs/2412.14935v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Compression.Cocoercive
public import PaperLib.Optimization.Compression.Unbiased
public import Mathlib.Probability.ProductMeasure

import TauCeti.Probability.Independence.InfinitePi

/-!
# MARINA for Cocoercive Variational Inequalities: Setup, Examples, and Algorithm

Formalization of the unconstrained distributed variational inequality problem, the convex
minimization and convex-concave saddle-point reductions, cocoercive finite-sum operator properties,
Algorithm 1 (`MARINA` for cocoercive variational inequalities), canonical infinite product
probability spaces, prefix-versus-step and prefix-versus-epoch `MeasurePreserving` splittings, and
$L^2$ (`MemLp 2`) propagation across inner steps and outer epochs.

## Main declarations

- **Finite-sum operator and cocoercivity**: `Optimization.MarinaVI.finiteSumOp`,
  `Optimization.MarinaVI.finiteSumOp_def`, `Optimization.MarinaVI.finiteSumOp_apply`,
  `Optimization.MarinaVI.finiteSumOp_sub`,
  `Optimization.MarinaVI.isVariationalInequalitySol_finiteSumOp_iff`,
  `Optimization.MarinaVI.finiteSumOp_isCocoercive`,
  `Optimization.MarinaVI.IsCocoercive.finiteSumOp`,
  `Optimization.MarinaVI.finiteSumOp_lipschitzWith`,
  `Optimization.MarinaVI.finiteSumOp_continuous`,
  `Optimization.MarinaVI.pos_and_le_of_isStronglyMonotone_finiteSumOp`,
  `Optimization.MarinaVI.pos_of_isStronglyMonotone_finiteSumOp`.
- **Minimization and saddle-point reductions**:
  `Optimization.MarinaVI.example_minimization_vi_iff`,
  `Optimization.MarinaVI.example_minimization_vi_euclidean_iff`,
  `Optimization.MarinaVI.example_saddlePoint_vi_iff`,
  `Optimization.MarinaVI.example_saddlePoint_vi_euclidean_iff`.
- **Algorithm 1 (`MARINA` for cocoercive VIs)**: `Optimization.MarinaVI.marinaStep`,
  `Optimization.MarinaVI.marinaStep_def`, `Optimization.MarinaVI.marinaStep_fst`,
  `Optimization.MarinaVI.marinaStep_snd`, `Optimization.MarinaVI.marinaEpoch`,
  `Optimization.MarinaVI.marinaEpoch_def`, `Optimization.MarinaVI.marinaEpoch_zero`,
  `Optimization.MarinaVI.marinaEpoch_succ`, `Optimization.MarinaVI.marinaEpoch_fst_zero`,
  `Optimization.MarinaVI.marinaEpoch_snd_zero`, `Optimization.MarinaVI.marinaEpoch_fst_succ`,
  `Optimization.MarinaVI.marinaEpoch_snd_succ`, `Optimization.MarinaVI.marinaEpoch_fst_one`,
  `Optimization.MarinaVI.marinaOuter`, `Optimization.MarinaVI.marinaOuter_def`,
  `Optimization.MarinaVI.marinaOuter_zero`, `Optimization.MarinaVI.marinaOuter_succ`.
- **Product probability spaces and `MeasurePreserving` splittings**:
  `Optimization.MarinaVI.marinaEpochMeasure`, `Optimization.MarinaVI.marinaEpochMeasure_def`,
  `Optimization.MarinaVI.instIsProbabilityMeasureMarinaEpochMeasure`,
  `Optimization.MarinaVI.marinaMeasure`, `Optimization.MarinaVI.marinaMeasure_def`,
  `Optimization.MarinaVI.instIsProbabilityMeasureMarinaMeasure`,
  `Optimization.MarinaVI.epochPrefixProj`, `Optimization.MarinaVI.epochPrefixProj_def`,
  `Optimization.MarinaVI.epochPrefixProj_apply`, `Optimization.MarinaVI.measurable_epochPrefixProj`,
  `Optimization.MarinaVI.epochStepProj`, `Optimization.MarinaVI.epochStepProj_def`,
  `Optimization.MarinaVI.epochStepProj_apply`, `Optimization.MarinaVI.measurable_epochStepProj`,
  `Optimization.MarinaVI.epochStepSplit`, `Optimization.MarinaVI.epochStepSplit_def`,
  `Optimization.MarinaVI.epochStepSplit_apply`, `Optimization.MarinaVI.measurable_epochStepSplit`,
  `Optimization.MarinaVI.marinaEpochPrefix`, `Optimization.MarinaVI.marinaEpochPrefix_def`,
  `Optimization.MarinaVI.marinaEpochPrefix_zero`, `Optimization.MarinaVI.marinaEpochPrefix_succ`,
  `Optimization.MarinaVI.marinaEpoch_eq_marinaEpochPrefix`,
  `Optimization.MarinaVI.marinaEpoch_succ_eq_epochStepSplit`,
  `Optimization.MarinaVI.measurePreserving_epochStepSplit`,
  `Optimization.MarinaVI.outerPrefixProj`, `Optimization.MarinaVI.outerPrefixProj_def`,
  `Optimization.MarinaVI.outerPrefixProj_apply`, `Optimization.MarinaVI.measurable_outerPrefixProj`,
  `Optimization.MarinaVI.outerEpochProj`, `Optimization.MarinaVI.outerEpochProj_def`,
  `Optimization.MarinaVI.outerEpochProj_apply`, `Optimization.MarinaVI.measurable_outerEpochProj`,
  `Optimization.MarinaVI.outerEpochSplit`, `Optimization.MarinaVI.outerEpochSplit_def`,
  `Optimization.MarinaVI.outerEpochSplit_apply`, `Optimization.MarinaVI.measurable_outerEpochSplit`,
  `Optimization.MarinaVI.marinaOuterPrefix`, `Optimization.MarinaVI.marinaOuterPrefix_def`,
  `Optimization.MarinaVI.marinaOuterPrefix_zero`, `Optimization.MarinaVI.marinaOuterPrefix_succ`,
  `Optimization.MarinaVI.marinaOuter_eq_marinaOuterPrefix`,
  `Optimization.MarinaVI.marinaOuter_succ_eq_outerEpochSplit`,
  `Optimization.MarinaVI.measurePreserving_outerEpochSplit`.
- **$L^2$ (`MemLp 2`) propagation**:
  `Optimization.MarinaVI.memLp_marinaEpochPrefix_fst`,
  `Optimization.MarinaVI.memLp_marinaEpochPrefix_snd`,
  `Optimization.MarinaVI.memLp_marinaEpochPrefix_apply`,
  `Optimization.MarinaVI.memLp_marinaEpochPrefix_finiteSumOp`,
  `Optimization.MarinaVI.memLp_marinaEpoch_fst`, `Optimization.MarinaVI.memLp_marinaEpoch_snd`,
  `Optimization.MarinaVI.memLp_marinaEpoch_finiteSumOp`,
  `Optimization.MarinaVI.memLp_marinaEpoch_apply`, `Optimization.MarinaVI.memLp_marinaEpoch`,
  `Optimization.MarinaVI.memLp_marinaOuterPrefix`,
  `Optimization.MarinaVI.memLp_marinaOuter_iterate`,
  `Optimization.MarinaVI.memLp_marinaOuter_finiteSumOp`,
  `Optimization.MarinaVI.memLp_marinaOuter_apply`, `Optimization.MarinaVI.memLp_marinaOuter`.

## Source correspondence

Anchored to `arxiv.tex` (`arXiv:2412.14935v1`):

- `\eqref{eq:vi_setup}` (unconstrained variational inequality problem $F(z^*) = 0$):
  `Optimization.MarinaVI.isVariationalInequalitySol_finiteSumOp_iff`.
- `\eqref{eq:finite-sum}` (distributed finite-sum operator $F(z) = \frac{1}{n}\sum_{i=1}^n F_i(z)$):
  `Optimization.MarinaVI.finiteSumOp`, `Optimization.MarinaVI.finiteSumOp_def`,
  `Optimization.MarinaVI.finiteSumOp_apply`, `Optimization.MarinaVI.finiteSumOp_sub`.
- `\label{ex:1}` (Example 1, minimization reduction $F(z) = \nabla f(z)$):
  `Optimization.MarinaVI.example_minimization_vi_iff`,
  `Optimization.MarinaVI.example_minimization_vi_euclidean_iff`.
- `\label{ex:2}` (Example 2, saddle-point reduction
  $F(x, y) = [\nabla_x g(x, y), -\nabla_y g(x, y)]$):
  `Optimization.MarinaVI.example_saddlePoint_vi_iff`,
  `Optimization.MarinaVI.example_saddlePoint_vi_euclidean_iff`.
- `\label{as:coerc}` (Assumption 1, $\ell$-cocoercivity of local operators $F_i$):
  `Optimization.MarinaVI.finiteSumOp_isCocoercive`,
  `Optimization.MarinaVI.IsCocoercive.finiteSumOp`,
  `Optimization.MarinaVI.finiteSumOp_lipschitzWith`,
  `Optimization.MarinaVI.finiteSumOp_continuous`.
- `\label{as:strmon}` (Assumption 2, $\mu$-strong monotonicity of $F$):
  `Optimization.MarinaVI.pos_and_le_of_isStronglyMonotone_finiteSumOp`,
  `Optimization.MarinaVI.pos_of_isStronglyMonotone_finiteSumOp`.
- `\label{as:bias}` (Assumption 3, unbiased $\alpha$-compressor): modeled via
  `Optimization.IsUnbiasedCompressor` and used in `Optimization.MarinaVI.memLp_marinaEpoch` and
  `Optimization.MarinaVI.memLp_marinaOuter`.
- `\label{as:comp}` (Assumption 4, retained information fraction $\delta \in (0, 1]$): modeled
  explicitly in the communication complexity corollary of the main convergence module.
- `\label{alg:marina}` (Algorithm 1, `MARINA` for cocoercive variational inequalities):
  `Optimization.MarinaVI.marinaStep`, `Optimization.MarinaVI.marinaEpoch`,
  `Optimization.MarinaVI.marinaOuter`, `Optimization.MarinaVI.marinaEpochMeasure`,
  `Optimization.MarinaVI.marinaMeasure`, `Optimization.MarinaVI.measurePreserving_epochStepSplit`,
  `Optimization.MarinaVI.measurePreserving_outerEpochSplit`,
  `Optimization.MarinaVI.memLp_marinaEpoch`, `Optimization.MarinaVI.memLp_marinaOuter`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal

namespace Optimization.MarinaVI

/-! ### Finite-Sum Operator and Cocoercivity Properties -/

section FiniteSumDef

variable {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}

/-- Distributed finite-sum operator $F(z) = \frac{1}{n} \sum_{i=1}^n F_i(z)$ over $n$ clients. -/
noncomputable def finiteSumOp (F : Fin n → H → H) (z : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, F i z

/-- Definitional unfolding of `Optimization.MarinaVI.finiteSumOp`. -/
theorem finiteSumOp_def (F : Fin n → H → H) (z : H) :
    finiteSumOp F z = (n : ℝ)⁻¹ • ∑ i : Fin n, F i z :=
  rfl

/-- Evaluation of `Optimization.MarinaVI.finiteSumOp`. -/
@[simp, grind =]
theorem finiteSumOp_apply (F : Fin n → H → H) (z : H) :
    finiteSumOp F z = (n : ℝ)⁻¹ • ∑ i : Fin n, F i z :=
  rfl

end FiniteSumDef

section FiniteSumGroup

/-- Difference of two evaluations of `Optimization.MarinaVI.finiteSumOp`. -/
theorem finiteSumOp_sub {H : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (u v : H) :
    finiteSumOp F u - finiteSumOp F v = (n : ℝ)⁻¹ • ∑ i : Fin n, (F i u - F i v) := by
  rw [finiteSumOp_def, finiteSumOp_def, ← smul_sub, ← Finset.sum_sub_distrib]

end FiniteSumGroup

section FiniteSumInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- An unconstrained variational inequality solution for `finiteSumOp F` on `Set.univ` is
equivalent to a root `finiteSumOp F z = 0`. -/
theorem isVariationalInequalitySol_finiteSumOp_iff (F : Fin n → H → H) (z : H) :
    GameTheory.IsVariationalInequalitySol Set.univ (finiteSumOp F) z ↔ finiteSumOp F z = 0 :=
  GameTheory.isVariationalInequalitySol_univ_iff_eq_zero

/-- If each local operator $F_i$ satisfies
$\|F_i(u) - F_i(v)\|^2 \le \ell \langle F_i(u) - F_i(v), u - v \rangle$ with $\ell > 0$, then
`finiteSumOp F` is $(1 / \ell)$-cocoercive. -/
theorem finiteSumOp_isCocoercive {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Fin n → H → H}
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ) :
    IsCocoercive (1 / ℓ) (finiteSumOp F) := by
  simpa only [Fintype.card_fin, ← finiteSumOp_def] using
    isCocoercive_inv_fintype_avg hℓ hF

/-- If each local operator $F_i$ is $\beta$-cocoercive with $\beta \ge 0$, then `finiteSumOp F` is
$\beta$-cocoercive. -/
theorem IsCocoercive.finiteSumOp {β : ℝ} (hβ : 0 ≤ β) {F : Fin n → H → H}
    (hF : ∀ i : Fin n, IsCocoercive β (F i)) :
    IsCocoercive β (finiteSumOp F) := by
  simpa only [Fintype.card_fin, ← finiteSumOp_def] using IsCocoercive.fintype_avg hβ hF

/-- If each local operator $F_i$ satisfies
$\|F_i(u) - F_i(v)\|^2 \le \ell \langle F_i(u) - F_i(v), u - v \rangle$ with $\ell > 0$, then
`finiteSumOp F` is globally $\ell$-Lipschitz. -/
theorem finiteSumOp_lipschitzWith {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Fin n → H → H}
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ) :
    LipschitzWith (Real.toNNReal ℓ) (finiteSumOp F) := by
  simpa only [one_div, inv_inv] using
    (finiteSumOp_isCocoercive hℓ hF).lipschitzWith (one_div_pos.mpr hℓ)

/-- If each local operator $F_i$ satisfies
$\|F_i(u) - F_i(v)\|^2 \le \ell \langle F_i(u) - F_i(v), u - v \rangle$ with $\ell > 0$, then
`finiteSumOp F` is continuous. -/
theorem finiteSumOp_continuous {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Fin n → H → H}
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ) :
    Continuous (finiteSumOp F) :=
  (finiteSumOp_lipschitzWith hℓ hF).continuous

/-- On a nontrivial real inner product space, if `finiteSumOp F` is $\mu$-strongly monotone with
$\mu > 0$ and each local operator $F_i$ satisfies
$\|F_i(u) - F_i(v)\|^2 \le \ell \langle F_i(u) - F_i(v), u - v \rangle$, then $0 < \ell$ and
$\mu \le \ell$. -/
theorem pos_and_le_of_isStronglyMonotone_finiteSumOp [Nontrivial H] {μ ℓ : ℝ}
    {F : Fin n → H → H} (hμ : 0 < μ) (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F))
    (hF : ∀ i : Fin n, ∀ u v : H, ‖F i u - F i v‖ ^ 2 ≤ ℓ * ⟪F i u - F i v, u - v⟫_ℝ) :
    0 < ℓ ∧ μ ≤ ℓ := by
  refine pos_and_le_of_isStronglyMonotone_of_cocoercive_fintype_avg hμ ?_ hF
  simpa only [Fintype.card_fin, ← finiteSumOp_def] using hstrong

/-- On a nontrivial real inner product space, if `finiteSumOp F` is $\mu$-strongly monotone with
$\mu > 0$, then the number of clients $n$ is strictly positive. -/
theorem pos_of_isStronglyMonotone_finiteSumOp [Nontrivial H] {μ : ℝ} {F : Fin n → H → H}
    (hμ : 0 < μ) (hstrong : IsStronglyMonotoneOperator μ (finiteSumOp F)) : 0 < n := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    nonempty_of_isStronglyMonotoneOperator_finset_avg Finset.univ hμ (by
      simpa only [Finset.card_fin, ← finiteSumOp_def] using hstrong)
  simpa only [Finset.card_univ, Fintype.card_fin] using hne.card_pos

end FiniteSumInnerProduct

/-! ### Minimization and Saddle-Point Reductions -/

section Examples

/-- Minimization reduction on a real Hilbert space: for a globally convex differentiable
objective $f : H \to \mathbb{R}$ with gradient $F$, a point $z^*$ solves the unconstrained
variational inequality `VI(Set.univ, F)` if and only if it globally minimizes $f$. -/
theorem example_minimization_vi_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {F : H → H}
    (hf : ConvexOn ℝ Set.univ f) (hF : ∀ z, HasGradientAt f (F z) z) (zStar : H) :
    GameTheory.IsVariationalInequalitySol Set.univ F zStar ↔ IsMinOn f Set.univ zStar :=
  GameTheory.isVariationalInequalitySol_univ_iff_eq_zero.trans
    (PaperLib.Optimization.FirstOrder.isMinOn_iff_gradient_eq_zero_of_convexOn hf hF zStar).symm

/-- Finite-dimensional Euclidean specialization of `example_minimization_vi_iff` on
$\mathbb{R}^d$. -/
theorem example_minimization_vi_euclidean_iff {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ConvexOn ℝ Set.univ f) (hF : ∀ z, HasGradientAt f (F z) z)
    (zStar : EuclideanSpace ℝ (Fin d)) :
    GameTheory.IsVariationalInequalitySol Set.univ F zStar ↔ IsMinOn f Set.univ zStar :=
  example_minimization_vi_iff hf hF zStar

/-- Saddle-point reduction on real Hilbert spaces: for a globally convex-concave objective
$g : H_1 \to H_2 \to \mathbb{R}$ with partial gradients $g_x$ and $g_y$, `(xStar, yStar)` solves
the unconstrained variational inequality `VI(Set.univ, Optimization.saddleGradOp gx gy)` if and
only if `(xStar, yStar)` is a global saddle point of $g$. -/
theorem example_saddlePoint_vi_iff {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {g : H₁ → H₂ → ℝ} {gx : H₁ → H₂ → H₁} {gy : H₁ → H₂ → H₂}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ g x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ g x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ g x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ g x y') (gy x y) y)
    (xStar : H₁) (yStar : H₂) :
    GameTheory.IsVariationalInequalitySol Set.univ (Optimization.saddleGradOp gx gy)
        (WithLp.toLp 2 (xStar, yStar)) ↔
      IsSaddlePointOn Set.univ Set.univ g xStar yStar :=
  Optimization.isVariationalInequalitySol_univ_saddleGradOp_iff_isSaddlePointOn
    hconv hconc hgx hgy xStar yStar

/-- Finite-dimensional Euclidean specialization of `example_saddlePoint_vi_iff` on
$\mathbb{R}^d \times \mathbb{R}^d$. -/
theorem example_saddlePoint_vi_euclidean_iff {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gx gy : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ g x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ g x y))
    (hgx : ∀ x y, HasGradientAt (fun x' ↦ g x' y) (gx x y) x)
    (hgy : ∀ x y, HasGradientAt (fun y' ↦ g x y') (gy x y) y)
    (xStar yStar : EuclideanSpace ℝ (Fin d)) :
    GameTheory.IsVariationalInequalitySol Set.univ (Optimization.saddleGradOp gx gy)
        (WithLp.toLp 2 (xStar, yStar)) ↔
      IsSaddlePointOn Set.univ Set.univ g xStar yStar :=
  example_saddlePoint_vi_iff hconv hconc hgx hgy xStar yStar

end Examples

/-! ### Algorithm 1: MARINA for Cocoercive Variational Inequalities -/

section AlgorithmDefs

variable {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}

/-- Single inner step of MARINA for cocoercive variational inequalities, updating state `(z, g)`
with stepsize `γ`, client operators `F`, compressor `C`, and per-client randomness `ξ` to
`(z - γ • g, g + n⁻¹ • ∑ i, C (ξ i) (F i (z - γ • g) - F i z))`. -/
noncomputable def marinaStep (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (ξ : Fin n → Ξ)
    (st : H × H) : H × H :=
  let zNext := st.1 - γ • st.2
  (zNext, st.2 + (n : ℝ)⁻¹ • ∑ i : Fin n, C (ξ i) (F i zNext - F i st.1))

/-- Definitional unfolding of `Optimization.MarinaVI.marinaStep`. -/
theorem marinaStep_def (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (ξ : Fin n → Ξ)
    (st : H × H) :
    marinaStep F C γ ξ st =
      let zNext := st.1 - γ • st.2
      (zNext, st.2 + (n : ℝ)⁻¹ • ∑ i : Fin n, C (ξ i) (F i zNext - F i st.1)) :=
  rfl

/-- First coordinate (iterate update) of `Optimization.MarinaVI.marinaStep`. -/
@[simp, grind =]
theorem marinaStep_fst (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (ξ : Fin n → Ξ)
    (st : H × H) :
    (marinaStep F C γ ξ st).1 = st.1 - γ • st.2 :=
  rfl

/-- Second coordinate (compressed estimator update) of `Optimization.MarinaVI.marinaStep`. -/
@[simp, grind =]
theorem marinaStep_snd (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (ξ : Fin n → Ξ)
    (st : H × H) :
    (marinaStep F C γ ξ st).2 =
      st.2 + (n : ℝ)⁻¹ • ∑ i : Fin n, C (ξ i) (F i (st.1 - γ • st.2) - F i st.1) :=
  rfl

/-- Inner epoch of MARINA starting from `z₀` with exact operator evaluation `g⁰ = F(z⁰)` and
iterating `marinaStep` along the step-randomness sequence `ξ`. -/
noncomputable def marinaEpoch (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) : ℕ → H × H
  | 0 => (z₀, finiteSumOp F z₀)
  | k + 1 => marinaStep F C γ (ξ k) (marinaEpoch F C γ z₀ ξ k)

/-- Stepwise definitional equation for `Optimization.MarinaVI.marinaEpoch`. -/
theorem marinaEpoch_def (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) :
    ∀ k : ℕ,
      marinaEpoch F C γ z₀ ξ k =
        match k with
        | 0 => (z₀, finiteSumOp F z₀)
        | j + 1 => marinaStep F C γ (ξ j) (marinaEpoch F C γ z₀ ξ j)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state `(z₀, finiteSumOp F z₀)` of `Optimization.MarinaVI.marinaEpoch`. -/
@[simp, grind =]
theorem marinaEpoch_zero (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) :
    marinaEpoch F C γ z₀ ξ 0 = (z₀, finiteSumOp F z₀) :=
  rfl

/-- Recursive inner step of `Optimization.MarinaVI.marinaEpoch`. -/
@[simp, grind =]
theorem marinaEpoch_succ (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    marinaEpoch F C γ z₀ ξ (k + 1) = marinaStep F C γ (ξ k) (marinaEpoch F C γ z₀ ξ k) :=
  rfl

/-- Initial iterate `z⁰ = z₀` of `Optimization.MarinaVI.marinaEpoch`. -/
theorem marinaEpoch_fst_zero (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) :
    (marinaEpoch F C γ z₀ ξ 0).1 = z₀ :=
  rfl

/-- Initial estimator `g⁰ = finiteSumOp F z₀` of `Optimization.MarinaVI.marinaEpoch`. -/
theorem marinaEpoch_snd_zero (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) :
    (marinaEpoch F C γ z₀ ξ 0).2 = finiteSumOp F z₀ :=
  rfl

/-- Iterate recurrence `z^{k+1} = z^k - γ • g^k` of `Optimization.MarinaVI.marinaEpoch`. -/
theorem marinaEpoch_fst_succ (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    (marinaEpoch F C γ z₀ ξ (k + 1)).1 =
      (marinaEpoch F C γ z₀ ξ k).1 - γ • (marinaEpoch F C γ z₀ ξ k).2 :=
  rfl

/-- Estimator recurrence
`g^{k+1} = g^k + n⁻¹ • ∑ i, C (ξ k i) (F i z^{k+1} - F i z^k)` of `marinaEpoch`. -/
theorem marinaEpoch_snd_succ (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) (k : ℕ) :
    (marinaEpoch F C γ z₀ ξ (k + 1)).2 =
      (marinaEpoch F C γ z₀ ξ k).2 +
        (n : ℝ)⁻¹ •
          ∑ i : Fin n,
            C (ξ k i)
              (F i (marinaEpoch F C γ z₀ ξ (k + 1)).1 - F i (marinaEpoch F C γ z₀ ξ k).1) :=
  rfl

/-- First inner iterate `z¹ = z₀ - γ • finiteSumOp F z₀` of `Optimization.MarinaVI.marinaEpoch`. -/
theorem marinaEpoch_fst_one (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H)
    (ξ : ℕ → Fin n → Ξ) :
    (marinaEpoch F C γ z₀ ξ 1).1 = z₀ - γ • finiteSumOp F z₀ :=
  rfl

/-- Outer epoch sequence `z̃^s` of MARINA with epoch length `K`, initial point `zInit`, and
per-epoch noise arrays `ω s`. -/
noncomputable def marinaOuter (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (ω : ℕ → ℕ → Fin n → Ξ) : ℕ → H
  | 0 => zInit
  | s + 1 => (marinaEpoch F C γ (marinaOuter F C γ K zInit ω s) (ω s) K).1

/-- Stepwise definitional equation for `Optimization.MarinaVI.marinaOuter`. -/
theorem marinaOuter_def (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (ω : ℕ → ℕ → Fin n → Ξ) :
    ∀ s : ℕ,
      marinaOuter F C γ K zInit ω s =
        match s with
        | 0 => zInit
        | j + 1 => (marinaEpoch F C γ (marinaOuter F C γ K zInit ω j) (ω j) K).1
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial outer iterate `z̃⁰ = zInit` of `Optimization.MarinaVI.marinaOuter`. -/
@[simp, grind =]
theorem marinaOuter_zero (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (ω : ℕ → ℕ → Fin n → Ξ) :
    marinaOuter F C γ K zInit ω 0 = zInit :=
  rfl

/-- Recursive outer epoch step `z̃^{s+1} = (marinaEpoch ... (z̃^s) (ω s) K).1` of
`Optimization.MarinaVI.marinaOuter`. -/
@[simp, grind =]
theorem marinaOuter_succ (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (ω : ℕ → ℕ → Fin n → Ξ) (s : ℕ) :
    marinaOuter F C γ K zInit ω (s + 1) =
      (marinaEpoch F C γ (marinaOuter F C γ K zInit ω s) (ω s) K).1 :=
  rfl

end AlgorithmDefs

/-! ### Canonical Product Probability Spaces and `MeasurePreserving` Splittings -/

section ProductSpaces

/-- Canonical infinite product probability measure for one inner epoch of MARINA over all
step-client noise coordinates `ℕ × Fin n`. -/
noncomputable def marinaEpochMeasure {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (n : ℕ) :
    Measure ((ℕ × Fin n) → Ξ) :=
  Measure.infinitePi fun _ : ℕ × Fin n ↦ μ

/-- Definitional unfolding of `Optimization.MarinaVI.marinaEpochMeasure`. -/
theorem marinaEpochMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (n : ℕ) :
    marinaEpochMeasure μ n = Measure.infinitePi fun _ : ℕ × Fin n ↦ μ :=
  rfl

/-- `Optimization.MarinaVI.marinaEpochMeasure` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureMarinaEpochMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (marinaEpochMeasure μ n) := by
  rw [marinaEpochMeasure_def]
  infer_instance

/-- Canonical infinite product probability measure for the full outer-inner MARINA trajectory over
all epoch-step-client noise coordinates `ℕ × ℕ × Fin n`. -/
noncomputable def marinaMeasure {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (n : ℕ) :
    Measure ((ℕ × ℕ × Fin n) → Ξ) :=
  Measure.infinitePi fun _ : ℕ × ℕ × Fin n ↦ μ

/-- Definitional unfolding of `Optimization.MarinaVI.marinaMeasure`. -/
theorem marinaMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (n : ℕ) :
    marinaMeasure μ n = Measure.infinitePi fun _ : ℕ × ℕ × Fin n ↦ μ :=
  rfl

/-- `Optimization.MarinaVI.marinaMeasure` is a probability measure whenever `μ` is. -/
instance instIsProbabilityMeasureMarinaMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (marinaMeasure μ n) := by
  rw [marinaMeasure_def]
  infer_instance

end ProductSpaces

section EpochSplitting

/-- Prefix coordinate projection reading the first `k` inner steps `(Fin k × Fin n)` of an epoch
noise sample. -/
def epochPrefixProj {Ξ : Type*} (k n : ℕ) (ξ : (ℕ × Fin n) → Ξ) : Fin k × Fin n → Ξ :=
  fun p ↦ ξ (p.1.1, p.2)

/-- Definitional unfolding of `Optimization.MarinaVI.epochPrefixProj`. -/
theorem epochPrefixProj_def {Ξ : Type*} (k n : ℕ) (ξ : (ℕ × Fin n) → Ξ) :
    epochPrefixProj k n ξ = fun p ↦ ξ (p.1.1, p.2) :=
  rfl

/-- Coordinate evaluation of `Optimization.MarinaVI.epochPrefixProj`. -/
@[simp, grind =]
theorem epochPrefixProj_apply {Ξ : Type*} (k n : ℕ) (ξ : (ℕ × Fin n) → Ξ) (p : Fin k × Fin n) :
    epochPrefixProj k n ξ p = ξ (p.1.1, p.2) :=
  rfl

/-- Measurability of `Optimization.MarinaVI.epochPrefixProj`. -/
@[fun_prop]
theorem measurable_epochPrefixProj {Ξ : Type*} [MeasurableSpace Ξ] (k n : ℕ) :
    Measurable (epochPrefixProj (Ξ := Ξ) k n) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.1, p.2)

/-- Step coordinate projection reading step `k`'s `Fin n` client noise values from an epoch noise
sample. -/
def epochStepProj {Ξ : Type*} (k n : ℕ) (ξ : (ℕ × Fin n) → Ξ) : Fin n → Ξ :=
  fun i ↦ ξ (k, i)

/-- Definitional unfolding of `Optimization.MarinaVI.epochStepProj`. -/
theorem epochStepProj_def {Ξ : Type*} (k n : ℕ) (ξ : (ℕ × Fin n) → Ξ) :
    epochStepProj k n ξ = fun i ↦ ξ (k, i) :=
  rfl

/-- Coordinate evaluation of `Optimization.MarinaVI.epochStepProj`. -/
@[simp, grind =]
theorem epochStepProj_apply {Ξ : Type*} (k n : ℕ) (ξ : (ℕ × Fin n) → Ξ) (i : Fin n) :
    epochStepProj k n ξ i = ξ (k, i) :=
  rfl

/-- Measurability of `Optimization.MarinaVI.epochStepProj`. -/
@[fun_prop]
theorem measurable_epochStepProj {Ξ : Type*} [MeasurableSpace Ξ] (k n : ℕ) :
    Measurable (epochStepProj (Ξ := Ξ) k n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (k, i)

/-- Splitting map separating an initial state `Ω₀` and an epoch noise sample into the prefix pair
`(ω₀, epochPrefixProj k n ξ)` and the `k`-th step noise `epochStepProj k n ξ`. -/
def epochStepSplit (Ω₀ : Type*) {Ξ : Type*} (k n : ℕ)
    (p : Ω₀ × ((ℕ × Fin n) → Ξ)) : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ) :=
  ((p.1, epochPrefixProj k n p.2), epochStepProj k n p.2)

/-- Definitional unfolding of `Optimization.MarinaVI.epochStepSplit`. -/
theorem epochStepSplit_def (Ω₀ : Type*) {Ξ : Type*} (k n : ℕ)
    (p : Ω₀ × ((ℕ × Fin n) → Ξ)) :
    epochStepSplit Ω₀ k n p = ((p.1, epochPrefixProj k n p.2), epochStepProj k n p.2) :=
  rfl

/-- Evaluation of `Optimization.MarinaVI.epochStepSplit`. -/
@[simp, grind =]
theorem epochStepSplit_apply (Ω₀ : Type*) {Ξ : Type*} (k n : ℕ) (ω₀ : Ω₀)
    (ξ : (ℕ × Fin n) → Ξ) :
    epochStepSplit Ω₀ k n (ω₀, ξ) = ((ω₀, epochPrefixProj k n ξ), epochStepProj k n ξ) :=
  rfl

/-- Measurability of `Optimization.MarinaVI.epochStepSplit`. -/
@[fun_prop]
theorem measurable_epochStepSplit (Ω₀ : Type*) {Ξ : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace Ξ] (k n : ℕ) :
    Measurable (epochStepSplit Ω₀ (Ξ := Ξ) k n) :=
  ((measurable_fst.prodMk ((measurable_epochPrefixProj k n).comp measurable_snd)).prodMk
    ((measurable_epochStepProj k n).comp measurable_snd))

/-- Prefix-indexed inner MARINA recursion taking only the first `k` steps `Fin k × Fin n → Ξ`,
avoiding any `Nonempty Ξ` dummy-extension choice. -/
noncomputable def marinaEpochPrefix {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H) :
    ∀ k : ℕ, (Fin k × Fin n → Ξ) → H × H
  | 0, _ => (z₀, finiteSumOp F z₀)
  | k + 1, η =>
      marinaStep F C γ (fun i ↦ η (Fin.last k, i))
        (marinaEpochPrefix F C γ z₀ k fun p ↦ η (p.1.castSucc, p.2))

/-- Stepwise definitional equation for `Optimization.MarinaVI.marinaEpochPrefix`. -/
theorem marinaEpochPrefix_def {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H) :
    ∀ k : ℕ,
      marinaEpochPrefix F C γ z₀ k =
        match k with
        | 0 => fun _ ↦ (z₀, finiteSumOp F z₀)
        | j + 1 => fun η ↦
            marinaStep F C γ (fun i ↦ η (Fin.last j, i))
              (marinaEpochPrefix F C γ z₀ j fun p ↦ η (p.1.castSucc, p.2))
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state `(z₀, finiteSumOp F z₀)` of `Optimization.MarinaVI.marinaEpochPrefix`. -/
@[simp, grind =]
theorem marinaEpochPrefix_zero {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H) (η : Fin 0 × Fin n → Ξ) :
    marinaEpochPrefix F C γ z₀ 0 η = (z₀, finiteSumOp F z₀) :=
  rfl

/-- Recursive step of `Optimization.MarinaVI.marinaEpochPrefix`. -/
@[simp, grind =]
theorem marinaEpochPrefix_succ {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H) (k : ℕ)
    (η : Fin (k + 1) × Fin n → Ξ) :
    marinaEpochPrefix F C γ z₀ (k + 1) η =
      marinaStep F C γ (fun i ↦ η (Fin.last k, i))
        (marinaEpochPrefix F C γ z₀ k fun p ↦ η (p.1.castSucc, p.2)) :=
  rfl

/-- Agreement between `Optimization.MarinaVI.marinaEpoch` and
`Optimization.MarinaVI.marinaEpochPrefix` evaluated on `epochPrefixProj k n ξ`. -/
theorem marinaEpoch_eq_marinaEpochPrefix {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H) (ξ : (ℕ × Fin n) → Ξ) :
    ∀ k : ℕ,
      marinaEpoch F C γ z₀ (Function.curry ξ) k =
        marinaEpochPrefix F C γ z₀ k (epochPrefixProj k n ξ)
  | 0 => rfl
  | k + 1 => by
      rw [marinaEpoch_succ, marinaEpochPrefix_succ, marinaEpoch_eq_marinaEpochPrefix F C γ z₀ ξ k]
      rfl

/-- Expressing inner step `k + 1` of `marinaEpoch` purely through `epochPrefixProj k n` and
`epochStepProj k n`. -/
theorem marinaEpoch_succ_eq_epochStepSplit {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (z₀ : H) (ξ : (ℕ × Fin n) → Ξ) (k : ℕ) :
    marinaEpoch F C γ z₀ (Function.curry ξ) (k + 1) =
      marinaStep F C γ (epochStepProj k n ξ)
        (marinaEpochPrefix F C γ z₀ k (epochPrefixProj k n ξ)) := by
  rw [marinaEpoch_succ, marinaEpoch_eq_marinaEpochPrefix]
  rfl

/-- **Prefix-versus-step `MeasurePreserving` splitting**: `epochStepSplit Ω₀ k n` pushes
`P₀.prod (marinaEpochMeasure μ n)` forward to the product of the prefix law
`P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))` and the fresh $n$-worker step law
`Measure.pi fun _ ↦ μ`. -/
theorem measurePreserving_epochStepSplit (Ω₀ : Type*) {Ξ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ξ] (P₀ : Measure Ω₀) [SFinite P₀]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (k n : ℕ) :
    MeasurePreserving (epochStepSplit Ω₀ k n) (P₀.prod (marinaEpochMeasure μ n))
      ((P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))).prod
        (Measure.pi fun _ : Fin n ↦ μ)) := by
  have hsplit_right :
      MeasurePreserving (fun ξ : (ℕ × Fin n) → Ξ ↦ (epochPrefixProj k n ξ, epochStepProj k n ξ))
        (marinaEpochMeasure μ n)
        (((marinaEpochMeasure μ n).map (epochPrefixProj k n)).prod
          (Measure.pi fun _ : Fin n ↦ μ)) := by
    refine ⟨(measurable_epochPrefixProj k n).prodMk (measurable_epochStepProj k n), ?_⟩
    let e : Fin k × Fin n → ℕ × Fin n := fun p ↦ (p.1.1, p.2)
    let g : Fin n → ℕ × Fin n := fun i ↦ (k, i)
    have hg : Function.Injective g := fun i₁ i₂ h ↦ (Prod.mk.inj h).2
    have heg : Disjoint (Set.range e) (Set.range g) := by
      rw [Set.disjoint_left]
      rintro x ⟨p, rfl⟩ ⟨i, hi⟩
      have hfst : p.1.1 = k := (Prod.mk.inj hi).1.symm
      exact absurd hfst p.1.isLt.ne
    have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ × Fin n ↦ μ) hg heg
    rw [marinaEpochMeasure_def, ← Measure.infinitePi_eq_pi (fun _ : Fin n ↦ μ)]
    exact hpair
  have hprod :
      MeasurePreserving
        (Prod.map id (fun ξ : (ℕ × Fin n) → Ξ ↦ (epochPrefixProj k n ξ, epochStepProj k n ξ)))
        (P₀.prod (marinaEpochMeasure μ n))
        (P₀.prod (((marinaEpochMeasure μ n).map (epochPrefixProj k n)).prod
          (Measure.pi fun _ : Fin n ↦ μ))) :=
    (MeasurePreserving.id P₀).prod hsplit_right
  have hassoc :
      MeasurePreserving MeasurableEquiv.prodAssoc.symm
        (P₀.prod (((marinaEpochMeasure μ n).map (epochPrefixProj k n)).prod
          (Measure.pi fun _ : Fin n ↦ μ)))
        ((P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))).prod
          (Measure.pi fun _ : Fin n ↦ μ)) :=
    (measurePreserving_prodAssoc P₀ ((marinaEpochMeasure μ n).map (epochPrefixProj k n))
      (Measure.pi fun _ : Fin n ↦ μ)).symm
  exact hassoc.comp hprod

end EpochSplitting

section OuterSplitting

/-- Prefix coordinate projection reading the first `s` outer epochs `(Fin s × ℕ × Fin n)` of a
full MARINA noise sample. -/
def outerPrefixProj {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) :
    Fin s × ℕ × Fin n → Ξ :=
  fun p ↦ ω (p.1.1, p.2.1, p.2.2)

/-- Definitional unfolding of `Optimization.MarinaVI.outerPrefixProj`. -/
theorem outerPrefixProj_def {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) :
    outerPrefixProj s n ω = fun p ↦ ω (p.1.1, p.2.1, p.2.2) :=
  rfl

/-- Coordinate evaluation of `Optimization.MarinaVI.outerPrefixProj`. -/
@[simp, grind =]
theorem outerPrefixProj_apply {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ)
    (p : Fin s × ℕ × Fin n) :
    outerPrefixProj s n ω p = ω (p.1.1, p.2.1, p.2.2) :=
  rfl

/-- Measurability of `Optimization.MarinaVI.outerPrefixProj`. -/
@[fun_prop]
theorem measurable_outerPrefixProj {Ξ : Type*} [MeasurableSpace Ξ] (s n : ℕ) :
    Measurable (outerPrefixProj (Ξ := Ξ) s n) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.1, p.2.1, p.2.2)

/-- Epoch coordinate projection reading the `s`-th inner epoch `(ℕ × Fin n) → Ξ` from a full
MARINA noise sample. -/
def outerEpochProj {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) : (ℕ × Fin n) → Ξ :=
  fun p ↦ ω (s, p.1, p.2)

/-- Definitional unfolding of `Optimization.MarinaVI.outerEpochProj`. -/
theorem outerEpochProj_def {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) :
    outerEpochProj s n ω = fun p ↦ ω (s, p.1, p.2) :=
  rfl

/-- Coordinate evaluation of `Optimization.MarinaVI.outerEpochProj`. -/
@[simp, grind =]
theorem outerEpochProj_apply {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) (p : ℕ × Fin n) :
    outerEpochProj s n ω p = ω (s, p.1, p.2) :=
  rfl

/-- Measurability of `Optimization.MarinaVI.outerEpochProj`. -/
@[fun_prop]
theorem measurable_outerEpochProj {Ξ : Type*} [MeasurableSpace Ξ] (s n : ℕ) :
    Measurable (outerEpochProj (Ξ := Ξ) s n) :=
  Measurable.of_eval fun p ↦ measurable_pi_apply (s, p.1, p.2)

/-- Splitting map separating a full MARINA noise sample into the prefix over the first `s` epochs
`outerPrefixProj s n ω` and the `s`-th epoch noise `outerEpochProj s n ω`. -/
def outerEpochSplit {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) :
    (Fin s × ℕ × Fin n → Ξ) × ((ℕ × Fin n) → Ξ) :=
  (outerPrefixProj s n ω, outerEpochProj s n ω)

/-- Definitional unfolding of `Optimization.MarinaVI.outerEpochSplit`. -/
theorem outerEpochSplit_def {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) :
    outerEpochSplit s n ω = (outerPrefixProj s n ω, outerEpochProj s n ω) :=
  rfl

/-- Evaluation of `Optimization.MarinaVI.outerEpochSplit`. -/
@[simp, grind =]
theorem outerEpochSplit_apply {Ξ : Type*} (s n : ℕ) (ω : (ℕ × ℕ × Fin n) → Ξ) :
    outerEpochSplit s n ω = (outerPrefixProj s n ω, outerEpochProj s n ω) :=
  rfl

/-- Measurability of `Optimization.MarinaVI.outerEpochSplit`. -/
@[fun_prop]
theorem measurable_outerEpochSplit {Ξ : Type*} [MeasurableSpace Ξ] (s n : ℕ) :
    Measurable (outerEpochSplit (Ξ := Ξ) s n) :=
  (measurable_outerPrefixProj s n).prodMk (measurable_outerEpochProj s n)

/-- Prefix-indexed outer MARINA recursion taking only the first `s` epochs
`Fin s × ℕ × Fin n → Ξ`. -/
noncomputable def marinaOuterPrefix {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H) :
    ∀ s : ℕ, (Fin s × ℕ × Fin n → Ξ) → H
  | 0, _ => zInit
  | s + 1, η =>
      (marinaEpoch F C γ (marinaOuterPrefix F C γ K zInit s fun p ↦ η (p.1.castSucc, p.2))
        (fun k i ↦ η (Fin.last s, k, i)) K).1

/-- Stepwise definitional equation for `Optimization.MarinaVI.marinaOuterPrefix`. -/
theorem marinaOuterPrefix_def {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H) :
    ∀ s : ℕ,
      marinaOuterPrefix F C γ K zInit s =
        match s with
        | 0 => fun _ ↦ zInit
        | j + 1 => fun η ↦
            (marinaEpoch F C γ
              (marinaOuterPrefix F C γ K zInit j fun p ↦ η (p.1.castSucc, p.2))
              (fun k i ↦ η (Fin.last j, k, i)) K).1
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial outer value `zInit` of `Optimization.MarinaVI.marinaOuterPrefix`. -/
@[simp, grind =]
theorem marinaOuterPrefix_zero {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (η : Fin 0 × ℕ × Fin n → Ξ) :
    marinaOuterPrefix F C γ K zInit 0 η = zInit :=
  rfl

/-- Recursive outer step of `Optimization.MarinaVI.marinaOuterPrefix`. -/
@[simp, grind =]
theorem marinaOuterPrefix_succ {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H) (s : ℕ)
    (η : Fin (s + 1) × ℕ × Fin n → Ξ) :
    marinaOuterPrefix F C γ K zInit (s + 1) η =
      (marinaEpoch F C γ (marinaOuterPrefix F C γ K zInit s fun p ↦ η (p.1.castSucc, p.2))
        (fun k i ↦ η (Fin.last s, k, i)) K).1 :=
  rfl

/-- Agreement between `Optimization.MarinaVI.marinaOuter` and
`Optimization.MarinaVI.marinaOuterPrefix` evaluated on `outerPrefixProj s n ω`. -/
theorem marinaOuter_eq_marinaOuterPrefix {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (ω : (ℕ × ℕ × Fin n) → Ξ) :
    ∀ s : ℕ,
      marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s =
        marinaOuterPrefix F C γ K zInit s (outerPrefixProj s n ω)
  | 0 => rfl
  | s + 1 => by
      rw [marinaOuter_succ, marinaOuterPrefix_succ,
        marinaOuter_eq_marinaOuterPrefix F C γ K zInit ω s]
      rfl

/-- Expressing outer epoch `s + 1` of `marinaOuter` purely through `outerPrefixProj s n` and
`outerEpochProj s n`. -/
theorem marinaOuter_succ_eq_outerEpochSplit {H Ξ : Type*} [AddCommGroup H] [Module ℝ H] {n : ℕ}
    (F : Fin n → H → H) (C : Ξ → H → H) (γ : ℝ) (K : ℕ) (zInit : H)
    (ω : (ℕ × ℕ × Fin n) → Ξ) (s : ℕ) :
    marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) (s + 1) =
      (marinaEpoch F C γ (marinaOuterPrefix F C γ K zInit s (outerPrefixProj s n ω))
        (Function.curry (outerEpochProj s n ω)) K).1 := by
  rw [marinaOuter_succ, marinaOuter_eq_marinaOuterPrefix]
  rfl

/-- **Prefix-versus-epoch `MeasurePreserving` splitting**: `outerEpochSplit s n` pushes
`marinaMeasure μ n` forward to the product of the outer-prefix law
`(marinaMeasure μ n).map (outerPrefixProj s n)` and the fresh epoch law
`marinaEpochMeasure μ n`. -/
theorem measurePreserving_outerEpochSplit {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (s n : ℕ) :
    MeasurePreserving (outerEpochSplit s n) (marinaMeasure μ n)
      (((marinaMeasure μ n).map (outerPrefixProj s n)).prod (marinaEpochMeasure μ n)) := by
  refine ⟨measurable_outerEpochSplit s n, ?_⟩
  let e : Fin s × ℕ × Fin n → ℕ × ℕ × Fin n := fun p ↦ (p.1.1, p.2.1, p.2.2)
  let g : ℕ × Fin n → ℕ × ℕ × Fin n := fun p ↦ (s, p.1, p.2)
  have hg : Function.Injective g := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
    cases h
    rfl
  have heg : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    have hfst : p.1.1 = s := (Prod.mk.inj hq).1.symm
    exact absurd hfst p.1.isLt.ne
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ × ℕ × Fin n ↦ μ) hg heg
  rw [marinaMeasure_def, marinaEpochMeasure_def]
  exact hpair

end OuterSplitting

/-! ### $L^2$ (`MemLp 2`) Propagation Across Inner Steps and Outer Epochs -/

section MemLpPropagation

private lemma lipschitzWith_of_isCocoercive_inv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ℓ : ℝ} (hℓ : 0 < ℓ) {T : H → H} (hT : IsCocoercive (1 / ℓ) T) :
    LipschitzWith (Real.toNNReal ℓ) T := by
  simpa only [one_div, inv_inv] using hT.lipschitzWith (one_div_pos.mpr hℓ)

private lemma lipschitzWith_finiteSumOp_of_isCocoercive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {F : Fin n → H → H}
    (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i)) :
    LipschitzWith (Real.toNNReal ℓ) (finiteSumOp F) :=
  lipschitzWith_of_isCocoercive_inv hℓ (IsCocoercive.finiteSumOp (one_div_nonneg.mpr hℓ.le) hF)

private lemma memLp_comp_lipschitz {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    {P : Measure α} [IsFiniteMeasure P] {T : H → H} {L : ℝ≥0}
    (hT : LipschitzWith L T) {u : α → H} (hu : MemLp u 2 P) :
    MemLp (fun a ↦ T (u a)) 2 P := by
  have hae : AEStronglyMeasurable (fun a ↦ T (u a)) P :=
    hT.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hbound : MemLp (fun a ↦ (L : ℝ) * ‖u a‖ + ‖T 0‖) 2 P :=
    (hu.norm.const_smul (L : ℝ)).add (memLp_const ‖T 0‖)
  refine hbound.mono' hae (ae_of_all _ fun a ↦ ?_)
  calc ‖T (u a)‖
      ≤ ‖T (u a) - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (L : ℝ) * ‖u a‖ + ‖T 0‖ := by
        gcongr
        simpa [dist_eq_norm] using hT.dist_le_mul (u a) 0

private lemma memLp_sub_comp_lipschitz {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure α} {T : H → H} {L : ℝ≥0}
    (hT : LipschitzWith L T) {u v : α → H} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    MemLp (fun a ↦ T (u a) - T (v a)) 2 P := by
  have hae : AEStronglyMeasurable (fun a ↦ T (u a) - T (v a)) P :=
    (hT.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub
      (hT.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
  refine ((hu.sub hv).const_smul (L : ℝ)).mono hae (ae_of_all _ fun a ↦ ?_)
  rw [Pi.smul_apply, Pi.sub_apply, norm_smul, Real.norm_of_nonneg L.coe_nonneg]
  simpa [dist_eq_norm] using hT.dist_le_mul (u a) (v a)

private lemma measurePreserving_lastStepProj {Ξ Ω₀ : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [SFinite P₀] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (k n : ℕ) :
    MeasurePreserving
      (fun p : Ω₀ × (Fin (k + 1) × Fin n → Ξ) ↦
        ((p.1, fun q : Fin k × Fin n ↦ p.2 (q.1.castSucc, q.2)),
          fun i : Fin n ↦ p.2 (Fin.last k, i)))
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj (k + 1) n)))
      ((P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))).prod
        (Measure.pi fun _ : Fin n ↦ μ)) := by
  let lastStep :
      Ω₀ × (Fin (k + 1) × Fin n → Ξ) → (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ) :=
    fun p ↦ ((p.1, fun q : Fin k × Fin n ↦ p.2 (q.1.castSucc, q.2)),
      fun i : Fin n ↦ p.2 (Fin.last k, i))
  have hlast_meas : Measurable lastStep :=
    (measurable_fst.prodMk
      (Measurable.of_eval fun q ↦ (measurable_pi_apply _).comp measurable_snd)).prodMk
      (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_snd)
  refine ⟨hlast_meas, ?_⟩
  have hpref_map :
      P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj (k + 1) n)) =
        (P₀.prod (marinaEpochMeasure μ n)).map
          (Prod.map id (epochPrefixProj (k + 1) n)) := by
    rw [← Measure.map_prod_map P₀ (marinaEpochMeasure μ n) measurable_id
      (measurable_epochPrefixProj (k + 1) n), Measure.map_id]
  have hcomp :
      lastStep ∘ Prod.map id (epochPrefixProj (k + 1) n) = epochStepSplit Ω₀ k n := by
    funext p
    rfl
  rw [hpref_map,
    Measure.map_map hlast_meas (measurable_id.prodMap (measurable_epochPrefixProj (k + 1) n)),
    hcomp]
  exact (measurePreserving_epochStepSplit Ω₀ P₀ μ k n).map_eq

private lemma measurePreserving_lastEpochProj {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (s n : ℕ) :
    MeasurePreserving
      (fun η : Fin (s + 1) × ℕ × Fin n → Ξ ↦
        ((fun p : Fin s × ℕ × Fin n ↦ η (p.1.castSucc, p.2)),
          fun p : ℕ × Fin n ↦ η (Fin.last s, p.1, p.2)))
      ((marinaMeasure μ n).map (outerPrefixProj (s + 1) n))
      (((marinaMeasure μ n).map (outerPrefixProj s n)).prod (marinaEpochMeasure μ n)) := by
  let lastEpoch :
      (Fin (s + 1) × ℕ × Fin n → Ξ) → (Fin s × ℕ × Fin n → Ξ) × ((ℕ × Fin n) → Ξ) :=
    fun η ↦ (fun p ↦ η (p.1.castSucc, p.2), fun p ↦ η (Fin.last s, p.1, p.2))
  have hlast_meas : Measurable lastEpoch :=
    (Measurable.of_eval fun p ↦ measurable_pi_apply (p.1.castSucc, p.2)).prodMk
      (Measurable.of_eval fun p ↦ measurable_pi_apply (Fin.last s, p.1, p.2))
  refine ⟨hlast_meas, ?_⟩
  have hcomp : lastEpoch ∘ outerPrefixProj (s + 1) n = outerEpochSplit s n := by
    funext ω
    rfl
  rw [Measure.map_map hlast_meas (measurable_outerPrefixProj (s + 1) n), hcomp]
  exact (measurePreserving_outerEpochSplit μ s n).map_eq

section InnerMemLp

variable {Ξ Ω₀ H : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω₀]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μ : Measure Ξ}
  {P₀ : Measure Ω₀} {α ℓ : ℝ}

private lemma memLp_marinaEpochPrefix_pair [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) :
    ∀ k : ℕ,
      MemLp (fun q : Ω₀ × (Fin k × Fin n → Ξ) ↦ (marinaEpochPrefix F C γ (z₀ q.1) k q.2).1) 2
          (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) ∧
        MemLp (fun q : Ω₀ × (Fin k × Fin n → Ξ) ↦ (marinaEpochPrefix F C γ (z₀ q.1) k q.2).2) 2
          (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n)))
  | 0 => by
      have hfst : MemLp (fun q : Ω₀ × (Fin 0 × Fin n → Ξ) ↦ z₀ q.1) 2
          (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj 0 n))) :=
        hz₀.comp_fst _
      exact ⟨hfst, memLp_comp_lipschitz (lipschitzWith_finiteSumOp_of_isCocoercive hℓ hF) hfst⟩
  | k + 1 => by
      obtain ⟨hz_pref, hg_pref⟩ :=
        memLp_marinaEpochPrefix_pair hℓ hF hC hC_meas γ hz₀ k
      let zNext : Ω₀ × (Fin k × Fin n → Ξ) → H := fun q ↦
        (marinaEpochPrefix F C γ (z₀ q.1) k q.2).1 -
          γ • (marinaEpochPrefix F C γ (z₀ q.1) k q.2).2
      have hzNext : MemLp zNext 2 (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
        hz_pref.sub (hg_pref.const_smul γ)
      have hv : ∀ i : Fin n,
          MemLp (fun q ↦
              F i (zNext q) - F i (marinaEpochPrefix F C γ (z₀ q.1) k q.2).1) 2
            (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
        fun i ↦ memLp_sub_comp_lipschitz (lipschitzWith_of_isCocoercive_inv hℓ (hF i))
          hzNext hz_pref
      have hz_split :
          MemLp (fun r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ) ↦ zNext r.1) 2
            ((P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))).prod
              (Measure.pi fun _ : Fin n ↦ μ)) :=
        hzNext.comp_fst _
      have hg_split :
          MemLp (fun r : (Ω₀ × (Fin k × Fin n → Ξ)) × (Fin n → Ξ) ↦
              (marinaEpochPrefix F C γ (z₀ r.1.1) k r.1.2).2 +
                (n : ℝ)⁻¹ • ∑ i : Fin n,
                  C (r.2 i) (F i (zNext r.1) -
                    F i (marinaEpochPrefix F C γ (z₀ r.1.1) k r.1.2).1)) 2
            ((P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))).prod
              (Measure.pi fun _ : Fin n ↦ μ)) :=
        hC.memLp_prod_pi_add_avg hC_meas hg_pref hv
      have hmp := measurePreserving_lastStepProj P₀ μ k n
      refine ⟨?_, ?_⟩
      · exact hz_split.comp_measurePreserving hmp
      · exact hg_split.comp_measurePreserving hmp

/-- Prefix-indexed $L^2$ membership of the inner iterate `(marinaEpochPrefix ... k q.2).1` on
`P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))`. -/
theorem memLp_marinaEpochPrefix_fst [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun q : Ω₀ × (Fin k × Fin n → Ξ) ↦ (marinaEpochPrefix F C γ (z₀ q.1) k q.2).1) 2
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
  (memLp_marinaEpochPrefix_pair hℓ hF hC hC_meas γ hz₀ k).1

/-- Prefix-indexed $L^2$ membership of the compressed estimator `(marinaEpochPrefix ... k q.2).2`
on `P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))`. -/
theorem memLp_marinaEpochPrefix_snd [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun q : Ω₀ × (Fin k × Fin n → Ξ) ↦ (marinaEpochPrefix F C γ (z₀ q.1) k q.2).2) 2
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
  (memLp_marinaEpochPrefix_pair hℓ hF hC hC_meas γ hz₀ k).2

/-- Prefix-indexed $L^2$ membership of each local operator `F i (marinaEpochPrefix ... k q.2).1`
on `P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))`. -/
theorem memLp_marinaEpochPrefix_apply [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) (i : Fin n) :
    MemLp (fun q : Ω₀ × (Fin k × Fin n → Ξ) ↦
        F i (marinaEpochPrefix F C γ (z₀ q.1) k q.2).1) 2
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
  memLp_comp_lipschitz (lipschitzWith_of_isCocoercive_inv hℓ (hF i))
    (memLp_marinaEpochPrefix_fst hℓ hF hC hC_meas γ hz₀ k)

/-- Prefix-indexed $L^2$ membership of `finiteSumOp F (marinaEpochPrefix ... k q.2).1` on
`P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))`. -/
theorem memLp_marinaEpochPrefix_finiteSumOp [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun q : Ω₀ × (Fin k × Fin n → Ξ) ↦
        finiteSumOp F (marinaEpochPrefix F C γ (z₀ q.1) k q.2).1) 2
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
  memLp_comp_lipschitz (lipschitzWith_finiteSumOp_of_isCocoercive hℓ hF)
    (memLp_marinaEpochPrefix_fst hℓ hF hC hC_meas γ hz₀ k)

private lemma measurePreserving_prodMap_epochPrefixProj [SFinite P₀] [IsProbabilityMeasure μ]
    (k n : ℕ) :
    MeasurePreserving (Prod.map (id : Ω₀ → Ω₀) (epochPrefixProj (Ξ := Ξ) k n))
      (P₀.prod (marinaEpochMeasure μ n))
      (P₀.prod ((marinaEpochMeasure μ n).map (epochPrefixProj k n))) :=
  (MeasurePreserving.id P₀).prod ⟨measurable_epochPrefixProj k n, rfl⟩

/-- $L^2$ membership of the inner MARINA iterate `(marinaEpoch ... k).1` on
`P₀.prod (marinaEpochMeasure μ n)`. -/
theorem memLp_marinaEpoch_fst [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
        (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).1) 2
      (P₀.prod (marinaEpochMeasure μ n)) := by
  have hmp := measurePreserving_prodMap_epochPrefixProj (P₀ := P₀) (μ := μ) k n
  have hmem := (memLp_marinaEpochPrefix_fst hℓ hF hC hC_meas γ hz₀ k).comp_measurePreserving hmp
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    ← marinaEpoch_eq_marinaEpochPrefix] using hmem

/-- $L^2$ membership of the inner MARINA estimator `(marinaEpoch ... k).2` on
`P₀.prod (marinaEpochMeasure μ n)`. -/
theorem memLp_marinaEpoch_snd [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
        (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).2) 2
      (P₀.prod (marinaEpochMeasure μ n)) := by
  have hmp := measurePreserving_prodMap_epochPrefixProj (P₀ := P₀) (μ := μ) k n
  have hmem := (memLp_marinaEpochPrefix_snd hℓ hF hC hC_meas γ hz₀ k).comp_measurePreserving hmp
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    ← marinaEpoch_eq_marinaEpochPrefix] using hmem

/-- $L^2$ membership of the full operator `finiteSumOp F (marinaEpoch ... k).1` on
`P₀.prod (marinaEpochMeasure μ n)`. -/
theorem memLp_marinaEpoch_finiteSumOp [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
        finiteSumOp F (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).1) 2
      (P₀.prod (marinaEpochMeasure μ n)) :=
  memLp_comp_lipschitz (lipschitzWith_finiteSumOp_of_isCocoercive hℓ hF)
    (memLp_marinaEpoch_fst hℓ hF hC hC_meas γ hz₀ k)

/-- $L^2$ membership of each local operator `F i (marinaEpoch ... k).1` on
`P₀.prod (marinaEpochMeasure μ n)`. -/
theorem memLp_marinaEpoch_apply [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) (i : Fin n) :
    MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
        F i (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).1) 2
      (P₀.prod (marinaEpochMeasure μ n)) :=
  memLp_comp_lipschitz (lipschitzWith_of_isCocoercive_inv hℓ (hF i))
    (memLp_marinaEpoch_fst hℓ hF hC hC_meas γ hz₀ k)

/-- Combined $L^2$ (`MemLp 2`) propagation across all inner steps `k` of `marinaEpoch` on
`P₀.prod (marinaEpochMeasure μ n)`, covering the iterate, compressed estimator, full operator,
and every local client operator. -/
theorem memLp_marinaEpoch [IsFiniteMeasure P₀] [IsProbabilityMeasure μ]
    (hℓ : 0 < ℓ) (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i))
    (hC : IsUnbiasedCompressor C μ α) (hC_meas : StronglyMeasurable (Function.uncurry C))
    (γ : ℝ) {z₀ : Ω₀ → H} (hz₀ : MemLp z₀ 2 P₀) (k : ℕ) :
    MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
        (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).1) 2
        (P₀.prod (marinaEpochMeasure μ n)) ∧
      MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
          (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).2) 2
        (P₀.prod (marinaEpochMeasure μ n)) ∧
      MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
          finiteSumOp F (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).1) 2
        (P₀.prod (marinaEpochMeasure μ n)) ∧
      ∀ i : Fin n,
        MemLp (fun p : Ω₀ × ((ℕ × Fin n) → Ξ) ↦
            F i (marinaEpoch F C γ (z₀ p.1) (Function.curry p.2) k).1) 2
          (P₀.prod (marinaEpochMeasure μ n)) :=
  ⟨memLp_marinaEpoch_fst hℓ hF hC hC_meas γ hz₀ k,
    memLp_marinaEpoch_snd hℓ hF hC hC_meas γ hz₀ k,
    memLp_marinaEpoch_finiteSumOp hℓ hF hC hC_meas γ hz₀ k,
    fun i ↦ memLp_marinaEpoch_apply hℓ hF hC hC_meas γ hz₀ k i⟩

end InnerMemLp

section OuterMemLp

variable {Ξ H : Type*} [MeasurableSpace Ξ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
  [CompleteSpace H] {n : ℕ} {F : Fin n → H → H} {C : Ξ → H → H} {μ : Measure Ξ} {α ℓ : ℝ}

/-- Prefix-indexed $L^2$ membership of the outer MARINA iterate `marinaOuterPrefix ... s` on
`(marinaMeasure μ n).map (outerPrefixProj s n)`. -/
theorem memLp_marinaOuterPrefix [IsProbabilityMeasure μ] (hℓ : 0 < ℓ)
    (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i)) (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (γ : ℝ) (K : ℕ) (zInit : H) :
    ∀ s : ℕ,
      MemLp (fun η : Fin s × ℕ × Fin n → Ξ ↦ marinaOuterPrefix F C γ K zInit s η) 2
        ((marinaMeasure μ n).map (outerPrefixProj s n))
  | 0 => memLp_const zInit
  | s + 1 => by
      have ih := memLp_marinaOuterPrefix hℓ hF hC hC_meas γ K zInit s
      have hinner := memLp_marinaEpoch_fst hℓ hF hC hC_meas γ ih K
      exact hinner.comp_measurePreserving (measurePreserving_lastEpochProj μ s n)

/-- $L^2$ membership of the outer MARINA iterate `marinaOuter ... s` on `marinaMeasure μ n`. -/
theorem memLp_marinaOuter_iterate [IsProbabilityMeasure μ] (hℓ : 0 < ℓ)
    (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i)) (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (γ : ℝ) (K : ℕ) (zInit : H)
    (s : ℕ) :
    MemLp (fun ω : (ℕ × ℕ × Fin n) → Ξ ↦
        marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s) 2 (marinaMeasure μ n) := by
  have hmp :
      MeasurePreserving (outerPrefixProj (Ξ := Ξ) s n) (marinaMeasure μ n)
        ((marinaMeasure μ n).map (outerPrefixProj s n)) :=
    ⟨measurable_outerPrefixProj s n, rfl⟩
  have hmem := (memLp_marinaOuterPrefix hℓ hF hC hC_meas γ K zInit s).comp_measurePreserving hmp
  simpa only [Function.comp_def, ← marinaOuter_eq_marinaOuterPrefix] using hmem

/-- $L^2$ membership of `finiteSumOp F (marinaOuter ... s)` on `marinaMeasure μ n`. -/
theorem memLp_marinaOuter_finiteSumOp [IsProbabilityMeasure μ] (hℓ : 0 < ℓ)
    (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i)) (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (γ : ℝ) (K : ℕ) (zInit : H)
    (s : ℕ) :
    MemLp (fun ω : (ℕ × ℕ × Fin n) → Ξ ↦
        finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)) 2
      (marinaMeasure μ n) :=
  memLp_comp_lipschitz (lipschitzWith_finiteSumOp_of_isCocoercive hℓ hF)
    (memLp_marinaOuter_iterate hℓ hF hC hC_meas γ K zInit s)

/-- $L^2$ membership of each local operator `F i (marinaOuter ... s)` on `marinaMeasure μ n`. -/
theorem memLp_marinaOuter_apply [IsProbabilityMeasure μ] (hℓ : 0 < ℓ)
    (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i)) (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (γ : ℝ) (K : ℕ) (zInit : H)
    (s : ℕ) (i : Fin n) :
    MemLp (fun ω : (ℕ × ℕ × Fin n) → Ξ ↦
        F i (marinaOuter F C γ K zInit (fun s' k i' ↦ ω (s', k, i')) s)) 2
      (marinaMeasure μ n) :=
  memLp_comp_lipschitz (lipschitzWith_of_isCocoercive_inv hℓ (hF i))
    (memLp_marinaOuter_iterate hℓ hF hC hC_meas γ K zInit s)

/-- Combined $L^2$ (`MemLp 2`) propagation across outer epochs `s` of `marinaOuter` on
`marinaMeasure μ n`, covering the outer iterate, full operator, and every local client
operator. -/
theorem memLp_marinaOuter [IsProbabilityMeasure μ] (hℓ : 0 < ℓ)
    (hF : ∀ i : Fin n, IsCocoercive (1 / ℓ) (F i)) (hC : IsUnbiasedCompressor C μ α)
    (hC_meas : StronglyMeasurable (Function.uncurry C)) (γ : ℝ) (K : ℕ) (zInit : H)
    (s : ℕ) :
    MemLp (fun ω : (ℕ × ℕ × Fin n) → Ξ ↦
          marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s) 2 (marinaMeasure μ n) ∧
      MemLp (fun ω : (ℕ × ℕ × Fin n) → Ξ ↦
          finiteSumOp F (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)) 2
        (marinaMeasure μ n) ∧
      ∀ i : Fin n,
        MemLp (fun ω : (ℕ × ℕ × Fin n) → Ξ ↦
            F i (marinaOuter F C γ K zInit (fun s' k i ↦ ω (s', k, i)) s)) 2
          (marinaMeasure μ n) :=
  ⟨memLp_marinaOuter_iterate hℓ hF hC hC_meas γ K zInit s,
    memLp_marinaOuter_finiteSumOp hℓ hF hC hC_meas γ K zInit s,
    fun i ↦ memLp_marinaOuter_apply hℓ hF hC hC_meas γ K zInit s i⟩

end OuterMemLp

end MemLpPropagation

end Optimization.MarinaVI
