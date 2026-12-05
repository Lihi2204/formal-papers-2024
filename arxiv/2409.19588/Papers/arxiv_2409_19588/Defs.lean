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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.RiemannianGradient.EmbeddedRetraction
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Problem Setup, Preliminaries, Stationarity Definitions, and the RADA Framework

This module formalizes the foundational definitions, Moreau preliminaries, stationarity notions,
and RADA algorithmic framework of Xu, Jiang, Liu, and So (`arXiv:2409.19588`,
`RADA-arxiv-2026-version.tex`, *Mathematics of Operations Research*, 2026) under standard Lean
axioms.

## Main declarations

* `moreau_decomposition_real`, `moreau_envelope_decomposition_real`, `theorem_gradient_of_moreau`:
  real-parameter Moreau identities and gradient/Lipschitz smoothness of the Moreau envelope.
* `MinimaxProblem`, `MinimaxProblem.domH`, `MinimaxProblem.domRadius`, `MinimaxProblem.hConj`,
  `MinimaxProblem.abs_hConj_toReal_sub_le`, `MinimaxProblem.F`, `MinimaxProblem.Fk`,
  `MinimaxProblem.Phi`, `MinimaxProblem.Phi_eq_f_add_hConj`, `MinimaxProblem.PhiK`,
  `MinimaxProblem.yUpdate`, `MinimaxProblem.gradXF`, `MinimaxProblem.rgradXF`: standing problem
  data, effective domain radius, Fenchel conjugate Lipschitz bound, minimax and regularized value
  functions, and Euclidean/Riemannian partial gradients.
* `MinimaxProblem.IsEpsRGS`, `MinimaxProblem.rosGradSet`, `MinimaxProblem.IsEpsROS`:
  $\varepsilon$-Riemannian-game-stationary and $\varepsilon$-Riemannian-optimization-stationary
  notions.
* `RADASequence`, `RADASequence.yHalf`, `RADASequence.phiK`, `RADASequence.upsilon`,
  `adaptiveBetaScale`, `adaptiveBeta`, `primalResidualInf`, `adaptiveBeta_bounds`: the RADA
  algorithmic framework, summable error constant $\Upsilon$, and adaptive $\beta_k$ schedule.

## Source correspondence

All references below refer to the compiled source `RADA-arxiv-2026-version.tex`:

* **Section 1**: Problem `(1)`, composite reformulation `(7)`
  (`\label{prob:Riemannian nonsmooth composite}`, citing Beck 2017, Theorem 4.23 for
  $R$-Lipschitz continuity of $h^*$).
* **Section 2**: Moreau decomposition `(8)`, Moreau envelope
  decomposition `(9)`, and **Theorem 1**
  (`\label{gradient of Moreau}`, eq. `(10)`, citing Beck 2017, Theorems 6.39 and 6.60).
* **Section 3.1**: Value function $\Phi_k$ `(11)`, subproblem `(12)`,
  sufficient decrease `(13)`, dual update `(14)`, **Algorithm 1**, and adaptive
  proximal schedule `(15)`–`(16)`. Outer iterations use
  1-based indexing (`k ≥ 1`), with `k = 0` reserved for $\beta_0 = \beta_1$ and $y_0 = y_1$ in
  `(16)`.
* **Section 3.2**: **Definition 1** (`\label{stationarypoint}`, $\varepsilon$-RGS and
  $\varepsilon$-ROS), regularized objective $F_k$ `(19)`, auxiliary iterate $y_{k+1/2}$ `(20)`,
  value function $\Phi$ `(21)`, domain radius $R$ `(22)`, and constant $\Upsilon$ `(23)`.

## Formalization Notes

**Definition 1(a)** (`\label{stationarypoint}`, lines 546–549) states the dual proximal residual
bound with an existential $\gamma > 0$, which collapses to a vacuous condition for every
$\varepsilon > 0$ by compactness of $\mathrm{dom}\,h$. `MinimaxProblem.IsEpsRGS` uses the
universal quantifier $\forall \gamma > 0$ actually established in the proof of **Theorem 2**
(line 613); see `README.md#formalization-notes` (Erratum 4) and
`Papers/arxiv_2409_19588/Errata.lean`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2409_19588

/-! ### Section 2: Moreau Decomposition and Gradient of the Moreau Envelope -/

section Section2Preliminaries

variable {E₂ : Type*} [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- Real-parameter Moreau decomposition: for proper closed convex `g : E₂ → EReal` and `τ > 0`,
`z = prox_{τ g}(z) + τ • prox_{g* / τ}(τ⁻¹ • z)`. -/
theorem moreau_decomposition_real {g : E₂ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E₂ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {τ : ℝ} (hτ : 0 < τ) (z : E₂) :
    z = TauCeti.proximalMap g τ.toNNReal z +
      τ • TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ E₂) g) (τ⁻¹).toNNReal
        (τ⁻¹ • z) := by
  have hτ_nn : 0 < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  have hinv : (τ.toNNReal)⁻¹ = (τ⁻¹).toNNReal := by
    ext; simp [hτ.le, inv_nonneg.mpr hτ.le]
  have h := TauCeti.eq_proximalMap_add_smul_proximalMap_fenchelConjugate hg hconv hlsc hτ_nn z
  simpa only [Real.coe_toNNReal τ hτ.le, hinv] using h

/-- Real-parameter Moreau envelope decomposition: for proper closed convex `g : E₂ → EReal` and
`τ > 0`, `‖z‖ ^ 2 / (2 * τ) = M_{τ g}(z) + M_{g* / τ}(τ⁻¹ • z)`. -/
theorem moreau_envelope_decomposition_real {g : E₂ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E₂ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {τ : ℝ} (hτ : 0 < τ) (z : E₂) :
    ‖z‖ ^ 2 / (2 * τ) = TauCeti.moreauEnvelope g τ.toNNReal z +
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ E₂) g) (τ⁻¹).toNNReal
        (τ⁻¹ • z) := by
  have hτ_nn : 0 < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  have hinv : (τ.toNNReal)⁻¹ = (τ⁻¹).toNNReal := by
    ext; simp [hτ.le, inv_nonneg.mpr hτ.le]
  have h := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate hg hconv hlsc hτ_nn z
  simpa only [Real.coe_toNNReal τ hτ.le, hinv] using h.symm

/-- Gradient and Lipschitz smoothness of the Moreau envelope: for proper closed convex
`g : E₂ → EReal` and `τ > 0`, the Moreau envelope `M_{τ g}` has Fréchet gradient
`∇ M_{τ g}(z) = τ⁻¹ • (z - prox_{τ g}(z)) = prox_{g* / τ}(τ⁻¹ • z) ∈ ∂g(prox_{τ g}(z))`
and `∇ M_{τ g}` is `τ⁻¹`-Lipschitz continuous. -/
theorem theorem_gradient_of_moreau {g : E₂ → EReal} (hg : TauCeti.IsProper g)
    (hconv : Convex ℝ {p : E₂ × ℝ | g p.1 ≤ p.2}) (hlsc : LowerSemicontinuous g)
    {τ : ℝ} (hτ : 0 < τ) :
    (∀ z : E₂,
      HasGradientAt (TauCeti.moreauEnvelope g τ.toNNReal)
        (τ⁻¹ • (z - TauCeti.proximalMap g τ.toNNReal z)) z ∧
      τ⁻¹ • (z - TauCeti.proximalMap g τ.toNNReal z) =
        TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ E₂) g) (τ⁻¹).toNNReal (τ⁻¹ • z) ∧
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ E₂) g) (τ⁻¹).toNNReal (τ⁻¹ • z) ∈
        TauCeti.subdifferential (innerₗ E₂) g (TauCeti.proximalMap g τ.toNNReal z)) ∧
    LipschitzWith (τ⁻¹).toNNReal (gradient (TauCeti.moreauEnvelope g τ.toNNReal)) := by
  have hτ_nn : 0 < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  have hinv : (τ.toNNReal)⁻¹ = (τ⁻¹).toNNReal := by
    ext; simp [hτ.le, inv_nonneg.mpr hτ.le]
  refine ⟨fun z ↦ ?_, ?_⟩
  · have hgrad := TauCeti.hasGradientAt_moreauEnvelope hg hconv hlsc hτ_nn z
    have hdual := TauCeti.proximalMap_fenchelConjugate_inv_smul hg hconv hlsc hτ_nn z
    have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hg hconv hlsc hτ_nn z
    rw [Real.coe_toNNReal τ hτ.le] at hgrad hdual hsub
    rw [hinv] at hdual
    exact ⟨hgrad, hdual.symm, hdual ▸ hsub⟩
  · have hlip := TauCeti.lipschitzWith_gradient_moreauEnvelope hg hconv hlsc hτ_nn
    rwa [hinv] at hlip

end Section2Preliminaries

/-! ### Section 1: Problem (1) Data, Domain Radius, Conjugate, and Objectives -/

/-- Standing data and assumptions for the Riemannian nonconvex-linear minimax problem:
$$\min_{x \in \mathcal{M}} \max_{y \in \mathcal{E}_2}
  \{F(x, y) := f(x) + \langle \mathcal{A}(x), y \rangle - h(y)\}.$$ -/
structure MinimaxProblem (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] where
  /-- Constraint set / embedded submanifold $\mathcal{M} \subseteq \mathcal{E}_1$. -/
  M : Set E₁
  /-- Smooth primal objective term $f : \mathcal{E}_1 \to \mathbb{R}$. -/
  f : E₁ → ℝ
  /-- Smooth coupling mapping $\mathcal{A} : \mathcal{E}_1 \to \mathcal{E}_2$. -/
  A : E₁ → E₂
  /-- Proper closed convex dual function $h : \mathcal{E}_2 \to (-\infty, +\infty]$. -/
  h : E₂ → EReal
  /-- Continuous differentiability of $f$. -/
  contDiff_f : ContDiff ℝ 1 f
  /-- Continuous differentiability of $\mathcal{A}$. -/
  contDiff_A : ContDiff ℝ 1 A
  /-- Properness of $h$. -/
  proper_h : TauCeti.IsProper h
  /-- Convexity of the real epigraph of $h$. -/
  convex_h : Convex ℝ {p : E₂ × ℝ | h p.1 ≤ p.2}
  /-- Lower semicontinuity (closedness) of $h$. -/
  lsc_h : LowerSemicontinuous h
  /-- Compactness of the effective domain $\mathrm{dom}\, h = \{y \in \mathcal{E}_2 \mid h(y) <
  +\infty\}$. -/
  compact_dom_h : IsCompact {y : E₂ | h y ≠ ⊤}

namespace MinimaxProblem

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  (P : MinimaxProblem E₁ E₂)

/-- The effective domain $\mathrm{dom}\,h := \{y \in \mathcal{E}_2 \mid h(y) \ne \top\}$. -/
def domH : Set E₂ := {y : E₂ | P.h y ≠ ⊤}

/-- Definitional unfolding of `domH`. -/
theorem domH_def : P.domH = {y : E₂ | P.h y ≠ ⊤} := rfl

/-- Membership in `P.domH` means `P.h y ≠ ⊤`. -/
@[simp, grind =]
theorem mem_domH_iff {y : E₂} : y ∈ P.domH ↔ P.h y ≠ ⊤ := Iff.rfl

/-- `P.domH` is nonempty since `P.h` is proper. -/
theorem domH_nonempty : P.domH.Nonempty := P.proper_h.exists_ne_top

/-- `P.domH` is compact by standing assumption. -/
theorem isCompact_domH : IsCompact P.domH := P.compact_dom_h

/-- For `y ∈ P.domH`, `(P.h y).toReal` coerces back to `P.h y`. -/
theorem coe_toReal_h {y : E₂} (hy : y ∈ P.domH) : ((P.h y).toReal : EReal) = P.h y :=
  EReal.coe_toReal hy (P.proper_h.ne_bot y)

/-- The dual domain radius $R := \max_{y \in \mathrm{dom}\,h} \|y\|$. -/
def domRadius : ℝ := sSup (norm '' P.domH)

/-- Definitional unfolding of `domRadius`. -/
theorem domRadius_def : P.domRadius = sSup (norm '' P.domH) := rfl

/-- The maximum defining `domRadius` is attained at some point of `domH`. -/
theorem exists_isMaxOn_domRadius : ∃ y ∈ P.domH, ‖y‖ = P.domRadius := by
  obtain ⟨y₀, hy₀, hmax⟩ :=
    P.isCompact_domH.exists_isMaxOn P.domH_nonempty continuous_norm.continuousOn
  refine ⟨y₀, hy₀, le_antisymm ?_ ?_⟩
  · exact le_csSup (P.isCompact_domH.image continuous_norm).bddAbove (mem_image_of_mem norm hy₀)
  · exact csSup_le (P.domH_nonempty.image norm) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

/-- Every point `y ∈ domH` satisfies `‖y‖ ≤ P.domRadius`. -/
theorem norm_le_domRadius {y : E₂} (hy : y ∈ P.domH) : ‖y‖ ≤ P.domRadius :=
  le_csSup (P.isCompact_domH.image continuous_norm).bddAbove (mem_image_of_mem norm hy)

/-- The domain radius `P.domRadius` is nonnegative. -/
theorem domRadius_nonneg : 0 ≤ P.domRadius := by
  obtain ⟨y₀, hy₀⟩ := P.domH_nonempty
  exact (norm_nonneg y₀).trans (P.norm_le_domRadius hy₀)

/-- `P.domRadius > 0` iff `P.domH` contains a nonzero vector. -/
theorem domRadius_pos_iff : 0 < P.domRadius ↔ ∃ y ∈ P.domH, y ≠ 0 := by
  constructor
  · intro hpos
    obtain ⟨y, hy, hyR⟩ := P.exists_isMaxOn_domRadius
    exact ⟨y, hy, norm_pos_iff.mp (hyR.symm ▸ hpos)⟩
  · rintro ⟨y, hy, hne⟩
    exact (norm_pos_iff.mpr hne).trans_le (P.norm_le_domRadius hy)

/-- Difference of any two points in `domH` has norm at most `2 * P.domRadius`. -/
theorem norm_sub_le_two_mul_domRadius {y₁ y₂ : E₂} (hy₁ : y₁ ∈ P.domH) (hy₂ : y₂ ∈ P.domH) :
    ‖y₁ - y₂‖ ≤ 2 * P.domRadius := by
  calc ‖y₁ - y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_sub_le y₁ y₂
    _ ≤ P.domRadius + P.domRadius := add_le_add (P.norm_le_domRadius hy₁) (P.norm_le_domRadius hy₂)
    _ = 2 * P.domRadius := by ring

/-- The Fenchel conjugate $h^* : \mathcal{E}_2 \to (-\infty, +\infty]$ of `P.h`. -/
def hConj : E₂ → EReal := TauCeti.fenchelConjugate (innerₗ E₂) P.h

/-- Definitional unfolding of `hConj`. -/
theorem hConj_def : P.hConj = TauCeti.fenchelConjugate (innerₗ E₂) P.h := rfl

/-- `P.hConj` is proper. -/
theorem isProper_hConj : TauCeti.IsProper P.hConj :=
  TauCeti.isProper_fenchelConjugate_innerₗ P.proper_h P.convex_h P.lsc_h

/-- `P.hConj` has convex real epigraph. -/
theorem convex_hConj : Convex ℝ {p : E₂ × ℝ | P.hConj p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ E₂) P.h

/-- `P.hConj` is lower semicontinuous. -/
theorem lsc_hConj : LowerSemicontinuous P.hConj :=
  TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ P.h

/-- Fenchel–Moreau biconjugate identity: $(h^*)^* = h$. -/
theorem hConj_biconjugate : TauCeti.fenchelConjugate (innerₗ E₂) P.hConj = P.h :=
  TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ P.convex_h P.lsc_h P.proper_h.ne_bot

/-- `P.hConj z` is never `⊥`. -/
theorem hConj_ne_bot (z : E₂) : P.hConj z ≠ ⊥ := P.isProper_hConj.ne_bot z

/-- Because `domH` is compact and `P.h` is proper closed convex, `P.hConj z` is finite everywhere
(`P.hConj z ≠ ⊤`). -/
theorem hConj_ne_top (z : E₂) : P.hConj z ≠ ⊤ := by
  obtain ⟨y₀, hy₀⟩ := P.domH_nonempty
  have ht : (((P.h y₀).toReal - 1 : ℝ) : EReal) < P.h y₀ :=
    (EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (P.coe_toReal_h hy₀)
  obtain ⟨ℓ, c, hle, -⟩ :=
    TauCeti.exists_affine_le_of_lt P.convex_h P.lsc_h P.proper_h.ne_bot ht
  set v₀ := (InnerProductSpace.toDual ℝ E₂).symm ℓ
  have hv₀ : ∀ y : E₂, ℓ y = ⟪v₀, y⟫_ℝ := fun y ↦ (InnerProductSpace.toDual_symm_apply).symm
  refine ne_top_of_le_ne_top (EReal.coe_ne_top ((‖z‖ + ‖v₀‖) * P.domRadius - c)) ?_
  refine TauCeti.fenchelConjugate_le (innerₗ E₂) fun y ↦ ?_
  by_cases hy : y ∈ P.domH
  · have hhy := hle y
    rw [hv₀ y, ← P.coe_toReal_h hy, EReal.coe_le_coe_iff] at hhy
    rw [innerₗ_apply_apply, ← P.coe_toReal_h hy, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have h1 : ⟪y, z⟫_ℝ ≤ ‖z‖ * P.domRadius := by
      calc ⟪y, z⟫_ℝ = ⟪z, y⟫_ℝ := real_inner_comm _ _
        _ ≤ ‖z‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ ‖z‖ * P.domRadius := mul_le_mul_of_nonneg_left (P.norm_le_domRadius hy) (norm_nonneg _)
    have h2 : -⟪v₀, y⟫_ℝ ≤ ‖v₀‖ * P.domRadius := by
      calc -⟪v₀, y⟫_ℝ = ⟪-v₀, y⟫_ℝ := by rw [inner_neg_left]
        _ ≤ ‖-v₀‖ * ‖y‖ := real_inner_le_norm _ _
        _ = ‖v₀‖ * ‖y‖ := by rw [norm_neg]
        _ ≤ ‖v₀‖ * P.domRadius := mul_le_mul_of_nonneg_left (P.norm_le_domRadius hy) (norm_nonneg _)
    linarith
  · have htop : P.h y = ⊤ := Classical.not_not.mp hy
    rw [htop, sub_eq_add_neg, EReal.neg_top, EReal.add_bot]
    exact bot_le

/-- `P.hConj z` coerces directly from `(P.hConj z).toReal`. -/
theorem coe_toReal_hConj (z : E₂) : ((P.hConj z).toReal : EReal) = P.hConj z :=
  EReal.coe_toReal (P.hConj_ne_top z) (P.hConj_ne_bot z)

/-- Real-valued supremum formula for `P.hConj`:
`(P.hConj z).toReal = sSup ((fun y ↦ ⟪z, y⟫ - (P.h y).toReal) '' P.domH)`. -/
theorem hConj_toReal_eq_sSup (z : E₂) :
    (P.hConj z).toReal = sSup ((fun y ↦ ⟪z, y⟫_ℝ - (P.h y).toReal) '' P.domH) := by
  have hterm : ∀ y ∈ P.domH, ⟪z, y⟫_ℝ - (P.h y).toReal ≤ (P.hConj z).toReal := fun y hy ↦ by
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E₂) P.h y z
    rw [innerₗ_apply_apply, real_inner_comm, ← P.coe_toReal_h hy, ← EReal.coe_sub,
      ← hConj_def, ← P.coe_toReal_hConj z, EReal.coe_le_coe_iff] at hfy
    exact hfy
  have hbdd : BddAbove ((fun y ↦ ⟪z, y⟫_ℝ - (P.h y).toReal) '' P.domH) :=
    ⟨(P.hConj z).toReal, by rintro _ ⟨y, hy, rfl⟩; exact hterm y hy⟩
  refine le_antisymm ?_ ?_
  · set S := sSup ((fun y ↦ ⟪z, y⟫_ℝ - (P.h y).toReal) '' P.domH)
    have hle : P.hConj z ≤ (S : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ E₂) fun y ↦ ?_
      by_cases hy : y ∈ P.domH
      · rw [innerₗ_apply_apply, real_inner_comm, ← P.coe_toReal_h hy, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        exact le_csSup hbdd (mem_image_of_mem _ hy)
      · rw [show P.h y = ⊤ from Classical.not_not.mp hy, sub_eq_add_neg, EReal.neg_top,
          EReal.add_bot]
        exact bot_le
    rwa [← P.coe_toReal_hConj z, EReal.coe_le_coe_iff] at hle
  · refine csSup_le (P.domH_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hterm y hy

/-- Compactness of `dom h` implies that `z ↦ (h*(z)).toReal` is `P.domRadius`-Lipschitz
continuous on `E₂`. -/
theorem abs_hConj_toReal_sub_le (z₁ z₂ : E₂) :
    |(P.hConj z₁).toReal - (P.hConj z₂).toReal| ≤ P.domRadius * ‖z₁ - z₂‖ := by
  have hhalf : ∀ u v : E₂, (P.hConj u).toReal - (P.hConj v).toReal ≤ P.domRadius * ‖u - v‖ := by
    intro u v
    rw [P.hConj_toReal_eq_sSup u, sub_le_iff_le_add]
    refine csSup_le (P.domH_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hv : ⟪v, y⟫_ℝ - (P.h y).toReal ≤ (P.hConj v).toReal := by
      have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E₂) P.h y v
      rwa [innerₗ_apply_apply, real_inner_comm, ← P.coe_toReal_h hy, ← EReal.coe_sub,
        ← hConj_def, ← P.coe_toReal_hConj v, EReal.coe_le_coe_iff] at hfy
    have hdiff : ⟪u, y⟫_ℝ - ⟪v, y⟫_ℝ ≤ P.domRadius * ‖u - v‖ := by
      rw [← inner_sub_left]
      calc ⟪u - v, y⟫_ℝ ≤ ‖u - v‖ * ‖y‖ := real_inner_le_norm _ _
        _ ≤ ‖u - v‖ * P.domRadius := mul_le_mul_of_nonneg_left (P.norm_le_domRadius hy)
            (norm_nonneg _)
        _ = P.domRadius * ‖u - v‖ := mul_comm _ _
    linarith
  have h21 := hhalf z₂ z₁
  rw [norm_sub_rev] at h21
  rw [abs_le]
  exact ⟨by linarith, hhalf z₁ z₂⟩

/-- Proximal mapping $\mathrm{prox}_{\tau h}(z)$ for a real parameter `τ`. -/
def proxH (τ : ℝ) (z : E₂) : E₂ := TauCeti.proximalMap P.h τ.toNNReal z

/-- Definitional unfolding of `proxH`. -/
theorem proxH_def (τ : ℝ) (z : E₂) : P.proxH τ z = TauCeti.proximalMap P.h τ.toNNReal z := rfl

/-- Moreau envelope $M_{\tau h}(z)$ for a real parameter `τ`. -/
def moreauH (τ : ℝ) (z : E₂) : ℝ := TauCeti.moreauEnvelope P.h τ.toNNReal z

/-- Definitional unfolding of `moreauH`. -/
theorem moreauH_def (τ : ℝ) (z : E₂) :
    P.moreauH τ z = TauCeti.moreauEnvelope P.h τ.toNNReal z := rfl

/-- Proximal mapping $\mathrm{prox}_{\tau h^*}(z)$ for a real parameter `τ`. -/
def proxHConj (τ : ℝ) (z : E₂) : E₂ := TauCeti.proximalMap P.hConj τ.toNNReal z

/-- Definitional unfolding of `proxHConj`. -/
theorem proxHConj_def (τ : ℝ) (z : E₂) :
    P.proxHConj τ z = TauCeti.proximalMap P.hConj τ.toNNReal z := rfl

/-- Moreau envelope $M_{\tau h^*}(z)$ for a real parameter `τ`. -/
def moreauHConj (τ : ℝ) (z : E₂) : ℝ := TauCeti.moreauEnvelope P.hConj τ.toNNReal z

/-- Definitional unfolding of `moreauHConj`. -/
theorem moreauHConj_def (τ : ℝ) (z : E₂) :
    P.moreauHConj τ z = TauCeti.moreauEnvelope P.hConj τ.toNNReal z := rfl

/-- For `τ > 0`, `P.proxH τ z` always lies in `P.domH`. -/
theorem proxH_mem_domH {τ : ℝ} (hτ : 0 < τ) (z : E₂) : P.proxH τ z ∈ P.domH :=
  TauCeti.apply_proximalMap_ne_top P.proper_h P.convex_h P.lsc_h (Real.toNNReal_pos.mpr hτ) z

/-- For `τ > 0`, `‖P.proxH τ z‖ ≤ P.domRadius`. -/
theorem norm_proxH_le_domRadius {τ : ℝ} (hτ : 0 < τ) (z : E₂) :
    ‖P.proxH τ z‖ ≤ P.domRadius :=
  P.norm_le_domRadius (P.proxH_mem_domH hτ z)

/-- The minimax objective $F(x, y) := f(x) + \langle \mathcal{A}(x), y \rangle - h(y)$
evaluated on `dom h`. -/
def F (x : E₁) (y : E₂) : ℝ := P.f x + ⟪P.A x, y⟫_ℝ - (P.h y).toReal

/-- Definitional unfolding of `F`. -/
theorem F_def (x : E₁) (y : E₂) : P.F x y = P.f x + ⟪P.A x, y⟫_ℝ - (P.h y).toReal := rfl

/-- The regularized minimax objective
$F_k(x, y) := F(x, y) - \frac{\lambda}{2}\|y\|^2 - \frac{\beta}{2}\|y - y_k\|^2$. -/
def Fk (lam beta : ℝ) (yk : E₂) (x : E₁) (y : E₂) : ℝ :=
  P.F x y - (lam / 2) * ‖y‖ ^ 2 - (beta / 2) * ‖y - yk‖ ^ 2

/-- Definitional unfolding of `Fk`. -/
theorem Fk_def (lam beta : ℝ) (yk : E₂) (x : E₁) (y : E₂) :
    P.Fk lam beta yk x y = P.F x y - (lam / 2) * ‖y‖ ^ 2 - (beta / 2) * ‖y - yk‖ ^ 2 := rfl

/-- The minimax value function $\Phi(x) := \max_{y \in \mathrm{dom}\,h} F(x, y)$. -/
def Phi (x : E₁) : ℝ := sSup ((fun y ↦ P.F x y) '' P.domH)

/-- Definitional unfolding of `Phi`. -/
theorem Phi_def (x : E₁) : P.Phi x = sSup ((fun y ↦ P.F x y) '' P.domH) := rfl

/-- Equivalence between the minimax value function and the nonsmooth composite objective:
$\Phi(x) = f(x) + h^*(\mathcal{A}(x))$. -/
theorem Phi_eq_f_add_hConj (x : E₁) : P.Phi x = P.f x + (P.hConj (P.A x)).toReal := by
  rw [Phi_def, P.hConj_toReal_eq_sSup (P.A x)]
  have hbdd_h : BddAbove ((fun y ↦ ⟪P.A x, y⟫_ℝ - (P.h y).toReal) '' P.domH) := by
    refine ⟨(P.hConj (P.A x)).toReal, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E₂) P.h y (P.A x)
    rwa [innerₗ_apply_apply, real_inner_comm, ← P.coe_toReal_h hy, ← EReal.coe_sub,
      ← hConj_def, ← P.coe_toReal_hConj (P.A x), EReal.coe_le_coe_iff] at hfy
  have hbdd_F : BddAbove ((fun y ↦ P.F x y) '' P.domH) := by
    refine ⟨P.f x + (P.hConj (P.A x)).toReal, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hle : ⟪P.A x, y⟫_ℝ - (P.h y).toReal ≤ (P.hConj (P.A x)).toReal :=
      hbdd_h.choose_spec (mem_image_of_mem _ hy) |> fun _ ↦ by
        have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ E₂) P.h y (P.A x)
        rwa [innerₗ_apply_apply, real_inner_comm, ← P.coe_toReal_h hy, ← EReal.coe_sub,
          ← hConj_def, ← P.coe_toReal_hConj (P.A x), EReal.coe_le_coe_iff] at hfy
    dsimp only; rw [F_def]; linarith
  refine le_antisymm ?_ ?_
  · refine csSup_le (P.domH_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only; rw [F_def, add_sub_assoc]
    linarith [le_csSup hbdd_h (mem_image_of_mem (fun y ↦ ⟪P.A x, y⟫_ℝ - (P.h y).toReal) hy)]
  · rw [add_comm, ← le_sub_iff_add_le]
    refine csSup_le (P.domH_nonempty.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hmem : P.F x y ∈ (fun y ↦ P.F x y) '' P.domH := mem_image_of_mem _ hy
    have hle := le_csSup hbdd_F hmem
    rw [F_def] at hle
    linarith

/-- The regularized value function $\Phi_k(x) := \max_{y \in \mathrm{dom}\,h} F_k(x, y)$. -/
def PhiK (lam beta : ℝ) (yk : E₂) (x : E₁) : ℝ :=
  sSup ((fun y ↦ P.Fk lam beta yk x y) '' P.domH)

/-- Definitional unfolding of `PhiK`. -/
theorem PhiK_def (lam beta : ℝ) (yk : E₂) (x : E₁) :
    P.PhiK lam beta yk x = sSup ((fun y ↦ P.Fk lam beta yk x y) '' P.domH) := rfl

/-- The dual proximal gradient ascent update
$\mathrm{prox}_{h/(\lambda+\beta)}\!\left(\frac{\mathcal{A}(x) + \beta y_k}{\lambda+\beta}\right)$.
-/
def yUpdate (lam beta : ℝ) (yk : E₂) (x : E₁) : E₂ :=
  P.proxH (lam + beta)⁻¹ ((lam + beta)⁻¹ • (P.A x + beta • yk))

/-- Definitional unfolding of `yUpdate`. -/
theorem yUpdate_def (lam beta : ℝ) (yk : E₂) (x : E₁) :
    P.yUpdate lam beta yk x =
      P.proxH (lam + beta)⁻¹ ((lam + beta)⁻¹ • (P.A x + beta • yk)) := rfl

/-- For `0 < lam + beta`, `P.yUpdate lam beta yk x ∈ P.domH`. -/
theorem yUpdate_mem_domH {lam beta : ℝ} (hpos : 0 < lam + beta) (yk : E₂) (x : E₁) :
    P.yUpdate lam beta yk x ∈ P.domH :=
  P.proxH_mem_domH (inv_pos.mpr hpos) _

/-- Euclidean partial gradient $\nabla_x F(x, y) = \nabla f(x) + \nabla \mathcal{A}(x)^\top y$. -/
def gradXF (x : E₁) (y : E₂) : E₁ :=
  gradient P.f x + (fderiv ℝ P.A x).adjoint y

/-- Definitional unfolding of `gradXF`. -/
theorem gradXF_def (x : E₁) (y : E₂) :
    P.gradXF x y = gradient P.f x + (fderiv ℝ P.A x).adjoint y := rfl

/-- `x ↦ P.F x y` has Fréchet gradient `P.gradXF x y` at every `x : E₁`. -/
theorem hasGradientAt_F_fst (x : E₁) (y : E₂) :
    HasGradientAt (fun x' ↦ P.F x' y) (P.gradXF x y) x := by
  have hf : HasFDerivAt P.f (InnerProductSpace.toDual ℝ E₁ (gradient P.f x)) x :=
    (P.contDiff_f.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
  have hA : HasFDerivAt P.A (fderiv ℝ P.A x) x :=
    (P.contDiff_A.differentiable one_ne_zero x).hasFDerivAt
  have hlin : HasFDerivAt (fun x' ↦ ⟪P.A x', y⟫_ℝ)
      (InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint y)) x := by
    have hcomp : HasFDerivAt (fun x' ↦ ⟪y, P.A x'⟫_ℝ) ((innerSL ℝ y).comp (fderiv ℝ P.A x)) x :=
      (innerSL ℝ y).hasFDerivAt.comp x hA
    have heq_fn : (fun x' ↦ ⟪P.A x', y⟫_ℝ) = fun x' ↦ ⟪y, P.A x'⟫_ℝ :=
      funext fun x' ↦ real_inner_comm _ _
    have heq_df : (innerSL ℝ y).comp (fderiv ℝ P.A x) =
        InnerProductSpace.toDual ℝ E₁ ((fderiv ℝ P.A x).adjoint y) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        InnerProductSpace.toDual_apply_apply]
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [heq_fn, ← heq_df]
    exact hcomp
  rw [hasGradientAt_iff_hasFDerivAt, gradXF_def, map_add]
  have hsum := (hf.fun_add hlin).sub_const (P.h y).toReal
  simpa only [F_def] using hsum

/-- `gradient (fun x' ↦ P.F x' y) x = P.gradXF x y`. -/
theorem gradient_F_fst (x : E₁) (y : E₂) :
    gradient (fun x' ↦ P.F x' y) x = P.gradXF x y :=
  (P.hasGradientAt_F_fst x y).gradient

/-- Riemannian partial gradient $\mathrm{grad}_x F(x, y) = \mathrm{proj}_{\mathrm{T}_x\mathcal{M}}
(\nabla_x F(x, y))$. -/
def rgradXF (x : E₁) (y : E₂) : E₁ :=
  Optimization.embeddedRGrad P.M (fun x' ↦ P.F x' y) x

/-- Definitional unfolding of `rgradXF`. -/
theorem rgradXF_def (x : E₁) (y : E₂) :
    P.rgradXF x y = Optimization.embeddedRGrad P.M (fun x' ↦ P.F x' y) x := rfl

/-- Explicit projection formula for `rgradXF`. -/
theorem rgradXF_eq (x : E₁) (y : E₂) :
    P.rgradXF x y =
      Optimization.embeddedRGrad P.M P.f x +
        (Optimization.embeddedTangentSubspace P.M x).starProjection
          ((fderiv ℝ P.A x).adjoint y) := by
  rw [rgradXF_def, Optimization.embeddedRGrad_def, P.gradient_F_fst, gradXF_def, map_add,
    Optimization.embeddedRGrad_def]

/-! ### Section 3.2, Definition 1: $\varepsilon$-RGS and $\varepsilon$-ROS Stationarity -/

/-- A pair `(x, y)` is an $\varepsilon$-Riemannian-game-stationary ($\varepsilon$-RGS) point if
`x ∈ M`, `y ∈ dom h`, and for every `γ > 0`,
`max ‖grad_x F(x, y)‖ (γ⁻¹ * ‖y - prox_{γ h}(y + γ • A(x))‖) ≤ ε`. -/
def IsEpsRGS (ε : ℝ) (x : E₁) (y : E₂) : Prop :=
  x ∈ P.M ∧ y ∈ P.domH ∧
    ∀ γ : ℝ, 0 < γ →
      max ‖P.rgradXF x y‖ (γ⁻¹ * ‖y - P.proxH γ (y + γ • P.A x)‖) ≤ ε

/-- Definitional unfolding of `IsEpsRGS`. -/
theorem isEpsRGS_def (ε : ℝ) (x : E₁) (y : E₂) :
    P.IsEpsRGS ε x y ↔
      x ∈ P.M ∧ y ∈ P.domH ∧
        ∀ γ : ℝ, 0 < γ →
          max ‖P.rgradXF x y‖ (γ⁻¹ * ‖y - P.proxH γ (y + γ • P.A x)‖) ≤ ε := Iff.rfl

/-- The projected composite Riemannian subdifferential set
$\mathrm{grad}\,f(x) + \mathrm{proj}_{\mathrm{T}_x\mathcal{M}}(\nabla\mathcal{A}(x)^\top
\partial h^*(p))$ at `(x, p)`. -/
def rosGradSet (x : E₁) (p : E₂) : Set E₁ :=
  {w : E₁ | ∃ u ∈ TauCeti.subdifferential (innerₗ E₂) P.hConj p,
    w = Optimization.embeddedRGrad P.M P.f x +
      (Optimization.embeddedTangentSubspace P.M x).starProjection
        ((fderiv ℝ P.A x).adjoint u)}

/-- A point `x ∈ M` is an $\varepsilon$-Riemannian-optimization-stationary ($\varepsilon$-ROS)
point if there exists `p ∈ E₂` with `∂h*(p)` nonempty such that
`max (dist(0, grad f(x) + proj_{T_x M}(∇A(x)^⊤ ∂h*(p)))) ‖p - A(x)‖ ≤ ε`. -/
def IsEpsROS (ε : ℝ) (x : E₁) : Prop :=
  x ∈ P.M ∧ ∃ p : E₂,
    (TauCeti.subdifferential (innerₗ E₂) P.hConj p).Nonempty ∧
      max (Metric.infDist (0 : E₁) (P.rosGradSet x p)) ‖p - P.A x‖ ≤ ε

/-- Definitional unfolding of `IsEpsROS`. -/
theorem isEpsROS_def (ε : ℝ) (x : E₁) :
    P.IsEpsROS ε x ↔
      x ∈ P.M ∧ ∃ p : E₂,
        (TauCeti.subdifferential (innerₗ E₂) P.hConj p).Nonempty ∧
          max (Metric.infDist (0 : E₁) (P.rosGradSet x p)) ‖p - P.A x‖ ≤ ε := Iff.rfl

/-- Sufficient witness criterion for `IsEpsROS`: any `u ∈ ∂h*(p)` with both
`‖rgrad f(x) + proj_{T_x M}(∇A(x)^⊤ u)‖ ≤ ε` and `‖p - A(x)‖ ≤ ε` certifies `P.IsEpsROS ε x`. -/
theorem isEpsROS_of_subgradient {ε : ℝ} {x : E₁} {p u : E₂}
    (hx : x ∈ P.M) (hu : u ∈ TauCeti.subdifferential (innerₗ E₂) P.hConj p)
    (hgrad : ‖Optimization.embeddedRGrad P.M P.f x +
      (Optimization.embeddedTangentSubspace P.M x).starProjection
        ((fderiv ℝ P.A x).adjoint u)‖ ≤ ε)
    (hp : ‖p - P.A x‖ ≤ ε) :
    P.IsEpsROS ε x := by
  refine ⟨hx, p, ⟨u, hu⟩, max_le ?_ hp⟩
  set w := Optimization.embeddedRGrad P.M P.f x +
    (Optimization.embeddedTangentSubspace P.M x).starProjection ((fderiv ℝ P.A x).adjoint u)
  have hw : w ∈ P.rosGradSet x p := ⟨u, hu, rfl⟩
  calc Metric.infDist (0 : E₁) (P.rosGradSet x p) ≤ dist (0 : E₁) w :=
        Metric.infDist_le_dist_of_mem hw
    _ = ‖w‖ := by rw [dist_zero_left]
    _ ≤ ε := hgrad

end MinimaxProblem

/-! ### Section 3.1: Algorithm 1 (RADA Framework), $\Upsilon$, and Adaptive $\beta_k$ -/

/-- An iterate sequence generated by the Riemannian Alternating Descent Ascent (RADA) algorithmic
framework, with 1-based outer iteration indexing (`k ≥ 1`). -/
structure RADASequence {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (P : MinimaxProblem E₁ E₂) where
  /-- Regularization parameter $\lambda > 0$. -/
  lam : ℝ
  /-- Initial proximal parameter $\beta_1 \ge 0$. -/
  beta1 : ℝ
  /-- Decay exponent $\rho > 1$. -/
  rho : ℝ
  /-- First sufficient-decrease constant $c_\lambda > 0$. -/
  cLam : ℝ
  /-- Second sufficient-decrease constant $c' > 0$. -/
  cPrime : ℝ
  /-- Primal iterate sequence $\{x_k\}_{k \ge 1}$. -/
  x : ℕ → E₁
  /-- Dual iterate sequence $\{y_k\}_{k \ge 1}$. -/
  y : ℕ → E₂
  /-- Proximal parameter sequence $\{\beta_k\}_{k \ge 1}$. -/
  beta : ℕ → ℝ
  /-- Nonnegative summable slack sequence $\{\nu_k\}_{k \ge 1} \in \mathbb{S}$. -/
  nu : ℕ → ℝ
  /-- Positivity of $\lambda$. -/
  lam_pos : 0 < lam
  /-- Nonnegativity of $\beta_1$. -/
  beta1_nonneg : 0 ≤ beta1
  /-- Decay exponent condition $\rho > 1$. -/
  one_lt_rho : 1 < rho
  /-- Positivity of $c_\lambda$. -/
  cLam_pos : 0 < cLam
  /-- Positivity of $c'$. -/
  cPrime_pos : 0 < cPrime
  /-- Nonnegativity of $\nu_k$ for $k \ge 1$. -/
  nu_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ nu k
  /-- Summability of $\{\nu_k\}_{k \ge 1}$. -/
  summable_nu : Summable (fun k : ℕ ↦ nu (k + 1))
  /-- Initial primal iterate $x_1 \in \mathcal{M}$. -/
  x1_mem : x 1 ∈ P.M
  /-- Initial dual iterate $y_1 \in \mathrm{dom}\,h$. -/
  y1_mem : y 1 ∈ P.domH
  /-- Initial proximal parameter $\beta(1) = \beta_1$. -/
  beta_one : beta 1 = beta1
  /-- Manifold feasibility $x_{k+1} \in \mathcal{M}$ for all $k \ge 1$. -/
  x_step_mem : ∀ k : ℕ, 1 ≤ k → x (k + 1) ∈ P.M
  /-- Sufficient decrease condition on $\Phi_k$ for all $k \ge 1$. -/
  sufficient_decrease : ∀ k : ℕ, 1 ≤ k →
    P.PhiK lam (beta k) (y k) (x (k + 1)) - P.PhiK lam (beta k) (y k) (x k) ≤
      -min (cLam * ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (x k)‖) cPrime *
        ‖Optimization.embeddedRGrad P.M (P.PhiK lam (beta k) (y k)) (x k)‖ + nu k
  /-- Dual proximal gradient ascent update for all $k \ge 1$. -/
  y_step : ∀ k : ℕ, 1 ≤ k → y (k + 1) = P.yUpdate lam (beta k) (y k) (x (k + 1))
  /-- Nonnegativity of $\beta_{k+1}$ for all $k \ge 1$. -/
  beta_step_nonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ beta (k + 1)
  /-- Upper decay bound $\beta_{k+1} \le \beta_1 / (k + 1)^\rho$ for all $k \ge 1$. -/
  beta_step_le : ∀ k : ℕ, 1 ≤ k → beta (k + 1) ≤ beta1 / ((k + 1 : ℝ) ^ rho)

namespace RADASequence

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {P : MinimaxProblem E₁ E₂} (S : RADASequence P)

/-- Primal feasibility $x_k \in \mathcal{M}$ for all $k \ge 1$. -/
theorem mem_M {k : ℕ} (hk : 1 ≤ k) : S.x k ∈ P.M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact S.x1_mem
  | succ m => exact S.x_step_mem (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Nonnegativity $0 \le \beta_k$ for all $k \ge 1$. -/
theorem beta_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ S.beta k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => rw [S.beta_one]; exact S.beta1_nonneg
  | succ m => exact S.beta_step_nonneg (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Positivity $0 < \lambda + \beta_k$ for all $k \ge 1$. -/
theorem lam_add_beta_pos {k : ℕ} (hk : 1 ≤ k) : 0 < S.lam + S.beta k :=
  add_pos_of_pos_of_nonneg S.lam_pos (S.beta_nonneg hk)

/-- Decay bound $\beta_k \le \beta_1 / k^\rho$ for all $k \ge 1$. -/
theorem beta_le {k : ℕ} (hk : 1 ≤ k) : S.beta k ≤ S.beta1 / (k : ℝ) ^ S.rho := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => simp [S.beta_one]
  | succ m =>
    simpa only [Nat.cast_add, Nat.cast_one] using
      S.beta_step_le (m + 1) (Nat.succ_le_succ (Nat.zero_le m))

/-- Bound $\beta_k \le \beta_1$ for all $k \ge 1$. -/
theorem beta_le_beta1 {k : ℕ} (hk : 1 ≤ k) : S.beta k ≤ S.beta1 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpow : (1 : ℝ) ≤ (k : ℝ) ^ S.rho := Real.one_le_rpow hk1 (by linarith [S.one_lt_rho])
  exact (S.beta_le hk).trans (div_le_self S.beta1_nonneg hpow)

/-- Dual feasibility $y_k \in \mathrm{dom}\,h$ for all $k \ge 1$. -/
theorem mem_domH {k : ℕ} (hk : 1 ≤ k) : S.y k ∈ P.domH := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  cases m with
  | zero => exact S.y1_mem
  | succ m =>
    rw [S.y_step (m + 1) (Nat.succ_le_succ (Nat.zero_le m))]
    exact P.yUpdate_mem_domH (S.lam_add_beta_pos (Nat.succ_le_succ (Nat.zero_le m))) _ _

/-- The auxiliary iterate $y_{k + 1/2} := \arg\max_y F_k(x_k, y)
= \mathrm{prox}_{h/(\lambda+\beta_k)}\!\left(\frac{\mathcal{A}(x_k)+\beta_k y_k}{\lambda+\beta_k}
\right)$. -/
def yHalf (k : ℕ) : E₂ := P.yUpdate S.lam (S.beta k) (S.y k) (S.x k)

/-- Definitional unfolding of `yHalf`. -/
theorem yHalf_def (k : ℕ) : S.yHalf k = P.yUpdate S.lam (S.beta k) (S.y k) (S.x k) := rfl

/-- For every $k \ge 1$, $y_{k+1/2} \in \mathrm{dom}\,h$. -/
theorem yHalf_mem_domH {k : ℕ} (hk : 1 ≤ k) : S.yHalf k ∈ P.domH :=
  P.yUpdate_mem_domH (S.lam_add_beta_pos hk) (S.y k) (S.x k)

/-- Shorthand for the $k$-th value function $\Phi_k(x)$. -/
def phiK (k : ℕ) (x : E₁) : ℝ := P.PhiK S.lam (S.beta k) (S.y k) x

/-- Definitional unfolding of `phiK`. -/
theorem phiK_def (k : ℕ) (x : E₁) : S.phiK k x = P.PhiK S.lam (S.beta k) (S.y k) x := rfl

/-- Summability of $\{\beta_k\}_{k \ge 1}$ from $\rho > 1$ and $\beta_k \le \beta_1 / k^\rho$. -/
theorem summable_beta : Summable (fun k : ℕ ↦ S.beta (k + 1)) := by
  have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ S.rho)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr S.one_lt_rho
  have hp_shift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ S.rho)⁻¹) :=
    hp.comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun k ↦ S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k)))
    (fun k ↦ ?_) (hp_shift.mul_left S.beta1)
  have hle := S.beta_le (Nat.succ_le_succ (Nat.zero_le k))
  rwa [div_eq_mul_inv] at hle

/-- Summability of the nonnegative series $\{\nu_k + 2 \beta_k R^2\}_{k \ge 1}$. -/
theorem summable_upsilonTerm :
    Summable (fun k : ℕ ↦ S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) := by
  have h2 : Summable (fun k : ℕ ↦ 2 * S.beta (k + 1) * P.domRadius ^ 2) := by
    have := (S.summable_beta.mul_left (2 : ℝ)).mul_right (P.domRadius ^ 2)
    simpa [mul_assoc] using this
  exact S.summable_nu.add h2

/-- The finite constant
$\Upsilon := \frac{\lambda R^2}{2} + \sum_{k=1}^{+\infty} (\nu_k + 2\beta_k R^2)$. -/
def upsilon : ℝ :=
  S.lam * P.domRadius ^ 2 / 2 +
    ∑' k : ℕ, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2)

/-- Definitional unfolding of `upsilon`. -/
theorem upsilon_def :
    S.upsilon = S.lam * P.domRadius ^ 2 / 2 +
      ∑' k : ℕ, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) := rfl

/-- Every term $\nu_k + 2 \beta_k R^2$ ($k \ge 1$) is nonnegative. -/
theorem upsilonTerm_nonneg (k : ℕ) :
    0 ≤ S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2 := by
  have h1 := S.nu_nonneg (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have h2 := S.beta_nonneg (Nat.succ_le_succ (Nat.zero_le k))
  positivity

/-- Nonnegativity of $\Upsilon$. -/
theorem upsilon_nonneg : 0 ≤ S.upsilon := by
  rw [upsilon_def]
  have hsum : 0 ≤ ∑' k : ℕ, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) :=
    tsum_nonneg S.upsilonTerm_nonneg
  have hlam : 0 ≤ S.lam * P.domRadius ^ 2 / 2 := by
    have := S.lam_pos.le
    positivity
  linarith

/-- Any finite prefix sum $\sum_{k=1}^{N} (\nu_k + 2 \beta_k R^2)$ plus $\frac{\lambda R^2}{2}$
is bounded above by $\Upsilon$. -/
theorem sum_upsilonTerm_le_upsilon (N : ℕ) :
    S.lam * P.domRadius ^ 2 / 2 +
      ∑ k ∈ Finset.range N, (S.nu (k + 1) + 2 * S.beta (k + 1) * P.domRadius ^ 2) ≤ S.upsilon := by
  rw [upsilon_def]
  gcongr
  exact S.summable_upsilonTerm.sum_le_tsum (Finset.range N) (fun k _ ↦ S.upsilonTerm_nonneg k)

end RADASequence

/-! ### Adaptive Proximal Parameter Schedule (Eqs. `(15)`–`(16)`) -/

/-- Recursive adaptive scale factor $\beta_1^{(k)}$ driven by a residual sequence `δ : ℕ → ℝ`,
shrinking by `tau2` whenever `δ (k + 2) ≥ tau1 * δ (k + 1)` (with
`adaptiveBetaScale beta1 tau1 tau2 δ 1 = beta1`). -/
def adaptiveBetaScale (beta1 tau1 tau2 : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => beta1
  | 1 => beta1
  | k + 2 =>
    if δ (k + 2) ≥ tau1 * δ (k + 1) then
      tau2 * adaptiveBetaScale beta1 tau1 tau2 δ (k + 1)
    else
      adaptiveBetaScale beta1 tau1 tau2 δ (k + 1)

/-- Adaptive proximal parameter $\beta_k = \beta_1^{(k)} / k^\rho$ for $k \ge 1$, with
$\beta_0 = \beta_1$. -/
def adaptiveBeta (beta1 tau1 tau2 rho : ℝ) (δ : ℕ → ℝ) : ℕ → ℝ
  | 0 => beta1
  | k + 1 => adaptiveBetaScale beta1 tau1 tau2 δ (k + 1) / ((k + 1 : ℝ) ^ rho)

/-- The $\ell_\infty$ primal residual $\delta_{k+1} := \|(\lambda + \beta_k) y_{k+1} -
\beta_k y_k\|_\infty$ on `EuclideanSpace ℝ ι`. -/
def primalResidualInf {ι : Type*} [Fintype ι] (lam : ℝ) (beta : ℕ → ℝ)
    (y : ℕ → EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  ‖WithLp.toLp ⊤ ((lam + beta k) • y (k + 1) - beta k • y k : ι → ℝ)‖

/-- Monotonicity and nonnegativity of the adaptive scale factor $\beta_1^{(k)}$ for
$\beta_1 \ge 0$ and $\tau_2 \in (0, 1]$. -/
theorem adaptiveBetaScale_bounds {beta1 tau1 tau2 : ℝ} (hβ : 0 ≤ beta1)
    (hτ2_pos : 0 < tau2) (hτ2_le : tau2 ≤ 1) (δ : ℕ → ℝ) (k : ℕ) :
    0 ≤ adaptiveBetaScale beta1 tau1 tau2 δ k ∧
      adaptiveBetaScale beta1 tau1 tau2 δ k ≤ beta1 := by
  induction k with
  | zero => exact ⟨hβ, le_rfl⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨hβ, le_rfl⟩
    | succ m =>
      simp only [adaptiveBetaScale]
      split_ifs
      · exact ⟨mul_nonneg hτ2_pos.le ih.1,
          (mul_le_of_le_one_left ih.1 hτ2_le).trans ih.2⟩
      · exact ih

/-- For $\beta_1 \ge 0$ and $\tau_2 \in (0, 1]$, the adaptive proximal schedule satisfies
$0 \le \beta_k \le \beta_1 / k^\rho$ for all $k \ge 1$. -/
theorem adaptiveBeta_bounds {beta1 tau1 tau2 rho : ℝ} (hβ : 0 ≤ beta1)
    (hτ2_pos : 0 < tau2) (hτ2_le : tau2 ≤ 1) (δ : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ adaptiveBeta beta1 tau1 tau2 rho δ k ∧
      adaptiveBeta beta1 tau1 tau2 rho δ k ≤ beta1 / (k : ℝ) ^ rho := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hb := adaptiveBetaScale_bounds (tau1 := tau1) hβ hτ2_pos hτ2_le δ (m + 1)
  have hpow : (0 : ℝ) < ((m + 1 : ℝ) ^ rho) := Real.rpow_pos_of_pos (by positivity) rho
  simp only [adaptiveBeta, Nat.cast_add, Nat.cast_one]
  exact ⟨div_nonneg hb.1 hpow.le, div_le_div_of_nonneg_right hb.2 hpow.le⟩

end Papers.arxiv_2409_19588

end
