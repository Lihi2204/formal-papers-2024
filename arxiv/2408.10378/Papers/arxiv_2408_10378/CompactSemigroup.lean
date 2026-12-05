module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Sun, Jun Zheng, Guchuan Zhu,
   "Finite-time input-to-state stability for infinite-dimensional systems", arXiv:2408.10378
   (v1), https://arxiv.org/abs/2408.10378. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSemigroup.Regularity
public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Analysis.Semigroups.Semilinear.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.SchauderFixedPoint

import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Topology.Compactness.Normed
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.Ascoli

/-!
# Positive Operators and Compact-Semigroup Semilinear Mild Existence

Formalizes the operator-theoretic setup and compact-semigroup mild existence theory from
Section 2.3 of Sun, Zheng, and Zhu (`arXiv:2408.10378v1`) under standard Lean axioms:

1. **Positive and coercive operators**: self-adjoint positive operators (`IsPositiveOperator`) and
   coercive operators (`IsCoerciveOperator`, `\eqref{P-coervice}`) on a real Hilbert space `X`,
   giving the quadratic Lyapunov equivalence `μ₁ ‖x‖² ≤ ⟨P x, x⟩ ≤ ‖P‖ ‖x‖²` (`\eqref{ong}`).
2. **Global semilinear mild existence under compact semigroups (Pazy, Corollary 6.2.3)**: for an
   immediately compact $C_0$-semigroup `S` on a real Banach space `X` and a continuous
   linearly-bounded nonlinearity `F : ℝ × X → X` (no Lipschitz assumption on `F`), the fixed-point
   operator on `C([0, T], X)` is continuous and compact by Arzelà–Ascoli + Mazur/compact-image
   estimates, yielding finite-horizon mild solutions
   (`SemilinearEvolution.IsSemilinearMildSolution`) via Schauder's fixed-point theorem and global
   mild solutions (`IsSemilinearMildSolution`) on `[0, ∞)`.

## Main declarations

* `Papers.«arxiv-2408.10378».IsPositiveOperator`,
  `Papers.«arxiv-2408.10378».IsCoerciveOperatorWith`,
  `Papers.«arxiv-2408.10378».IsCoerciveOperator`: positive and coercive bounded linear operators on
  a real inner product space, with two-sided quadratic sandwich
  `IsCoerciveOperatorWith.quad_sandwich`.
* `Papers.«arxiv-2408.10378».IsSemilinearMildSolution` and
  `Papers.«arxiv-2408.10378».semilinearMildSolutionOn_glue`: global mild solutions
  `\eqref{mild-sol}` of `ẋ = A x + Ξ(t, x, u)` on `[0, ∞)` (bridging via
  `isSemilinearMildSolution_iff_forall_nonneg` to `SemilinearEvolution.IsSemilinearMildSolution` on
  `[0, T]`).
* `Papers.«arxiv-2408.10378».exists_semilinearMildSolutionOn_of_isImmediatelyCompact`: Pazy's global
  mild existence on `[0, T]` (`SemilinearEvolution.IsSemilinearMildSolution`) for immediately
  compact $C_0$-semigroups under linear growth (proved via Arzelà–Ascoli and Schauder's fixed-point
  theorem).
* `Papers.«arxiv-2408.10378».exists_semilinearMildSolution_of_isImmediatelyCompact`: global mild
  existence on `[0, ∞)` obtained by forward continuation on `[k, k + 1]`.

## Source correspondence

Reference: `ftiss.tex`, Section 2.3 (`\label{4}`, lines 511–622).

* `\eqref{sun}`, **(H4)**, **(H5)** (lines 513–525): `IsSemilinearMildSolution`,
  `StronglyContinuousSemigroup.IsImmediatelyCompact`.
* `\eqref{P-coervice}`, `\eqref{ong}` (lines 530–536, 562–566): `IsPositiveOperator`,
  `IsCoerciveOperator`, `IsCoerciveOperatorWith.quad_sandwich`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal InnerProductSpace

namespace Papers.arxiv_2408_10378

/-! ### 1. Positive and Coercive Operators on a Real Hilbert Space -/

section PositiveCoercive

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- A bounded linear operator `P : X →L[ℝ] X` on a real Hilbert space is *positive* if it is
self-adjoint (`P.adjoint = P`) and satisfies `0 < ⟪P x, x⟫_ℝ` for all `x ≠ 0`. -/
@[expose]
def IsPositiveOperator [CompleteSpace X] (P : X →L[ℝ] X) : Prop :=
  IsSelfAdjoint P ∧ ∀ x : X, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ

/-- Definitional expansion of `IsPositiveOperator`. -/
theorem isPositiveOperator_def [CompleteSpace X] (P : X →L[ℝ] X) :
    IsPositiveOperator P = (IsSelfAdjoint P ∧ ∀ x : X, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ) := by
  rfl

/-- Logical unfolding equivalence for `IsPositiveOperator`. -/
@[simp, grind =]
theorem isPositiveOperator_iff [CompleteSpace X] {P : X →L[ℝ] X} :
    IsPositiveOperator P ↔ IsSelfAdjoint P ∧ ∀ x : X, x ≠ 0 → 0 < ⟪P x, x⟫_ℝ := by
  rfl

/-- A bounded linear operator `P : X →L[ℝ] X` is *coercive* with constant `μ₁ > 0` if
`μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ` for all `x : X`. -/
@[expose]
def IsCoerciveOperatorWith (P : X →L[ℝ] X) (μ₁ : ℝ) : Prop :=
  0 < μ₁ ∧ ∀ x : X, μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ

/-- Definitional expansion of `IsCoerciveOperatorWith`. -/
theorem isCoerciveOperatorWith_def (P : X →L[ℝ] X) (μ₁ : ℝ) :
    IsCoerciveOperatorWith P μ₁ = (0 < μ₁ ∧ ∀ x : X, μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ) := by
  rfl

/-- Logical unfolding equivalence for `IsCoerciveOperatorWith`. -/
@[simp, grind =]
theorem isCoerciveOperatorWith_iff {P : X →L[ℝ] X} {μ₁ : ℝ} :
    IsCoerciveOperatorWith P μ₁ ↔ 0 < μ₁ ∧ ∀ x : X, μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ := by
  rfl

/-- A bounded linear operator `P : X →L[ℝ] X` is *coercive* if there exists `μ₁ > 0` such that
`μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ` for all `x : X`. -/
@[expose]
def IsCoerciveOperator (P : X →L[ℝ] X) : Prop :=
  ∃ μ₁ : ℝ, IsCoerciveOperatorWith P μ₁

/-- Definitional expansion of `IsCoerciveOperator`. -/
theorem isCoerciveOperator_def (P : X →L[ℝ] X) :
    IsCoerciveOperator P = (∃ μ₁ : ℝ, IsCoerciveOperatorWith P μ₁) := by
  rfl

/-- Logical unfolding equivalence for `IsCoerciveOperator`. -/
@[simp, grind =]
theorem isCoerciveOperator_iff {P : X →L[ℝ] X} :
    IsCoerciveOperator P ↔ ∃ μ₁ : ℝ, 0 < μ₁ ∧ ∀ x : X, μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ := by
  rfl

/-- If `P` is self-adjoint and coercive with constant `μ₁ > 0`, then `P` is positive. -/
theorem IsCoerciveOperatorWith.isPositiveOperator [CompleteSpace X] {P : X →L[ℝ] X} {μ₁ : ℝ}
    (hsa : IsSelfAdjoint P) (hco : IsCoerciveOperatorWith P μ₁) : IsPositiveOperator P :=
  ⟨hsa, fun x hx ↦
    lt_of_lt_of_le (mul_pos hco.1 (sq_pos_of_pos (norm_pos_iff.mpr hx))) (hco.2 x)⟩

/-- If `P` is self-adjoint and coercive, then `P` is positive. -/
theorem IsCoerciveOperator.isPositiveOperator [CompleteSpace X] {P : X →L[ℝ] X}
    (hsa : IsSelfAdjoint P) (hco : IsCoerciveOperator P) : IsPositiveOperator P :=
  let ⟨_, hμ⟩ := hco
  hμ.isPositiveOperator hsa

/-- Upper quadratic bound `⟪P x, x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2` for every bounded linear operator `P`. -/
theorem inner_apply_self_le_opNorm_mul_sq (P : X →L[ℝ] X) (x : X) :
    ⟪P x, x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 := by
  calc ⟪P x, x⟫_ℝ
      ≤ ‖P x‖ * ‖x‖ := real_inner_le_norm (P x) x
    _ ≤ (‖P‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (P.le_opNorm x) (norm_nonneg x)
    _ = ‖P‖ * ‖x‖ ^ 2 := by ring

/-- Quadratic sandwich inequality: for a coercive operator `P` with constant `μ₁ > 0`,
`μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2` for all `x : X`. -/
theorem IsCoerciveOperatorWith.quad_sandwich {P : X →L[ℝ] X} {μ₁ : ℝ}
    (hco : IsCoerciveOperatorWith P μ₁) (x : X) :
    μ₁ * ‖x‖ ^ 2 ≤ ⟪P x, x⟫_ℝ ∧ ⟪P x, x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2 :=
  ⟨hco.2 x, inner_apply_self_le_opNorm_mul_sq P x⟩

/-- If `P` is coercive with constant `μ₁ > 0` on a nontrivial space `X`, then `μ₁ ≤ ‖P‖` (in
particular `0 < ‖P‖`). -/
theorem IsCoerciveOperatorWith.le_opNorm [Nontrivial X] {P : X →L[ℝ] X} {μ₁ : ℝ}
    (hco : IsCoerciveOperatorWith P μ₁) : μ₁ ≤ ‖P‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hle : μ₁ * ‖x‖ ^ 2 ≤ ‖P‖ * ‖x‖ ^ 2 := (hco.2 x).trans (inner_apply_self_le_opNorm_mul_sq P x)
  exact le_of_mul_le_mul_right hle hnorm_pos

/-- Continuity of the quadratic functional `x ↦ ⟪P x, x⟫_ℝ`. -/
theorem continuous_inner_self (P : X →L[ℝ] X) : Continuous (fun x : X ↦ ⟪P x, x⟫_ℝ) :=
  (P.continuous.inner continuous_id)

/-- Nonnegativity of `x ↦ ⟪P x, x⟫_ℝ` for a coercive operator `P`. -/
theorem IsCoerciveOperatorWith.inner_nonneg {P : X →L[ℝ] X} {μ₁ : ℝ}
    (hco : IsCoerciveOperatorWith P μ₁) (x : X) : 0 ≤ ⟪P x, x⟫_ℝ :=
  (mul_nonneg hco.1.le (sq_nonneg ‖x‖)).trans (hco.2 x)

/-- Lower norm recovery: if `V(x) = ⟪P x, x⟫_ℝ ≤ ‖P‖ * ‖x‖ ^ 2` and `0 < μ₂` with `‖P‖ ≤ μ₂`,
then `μ₂ ^ (-1 / 2 : ℝ) * ⟪P x, x⟫_ℝ ^ (1 / 2 : ℝ) ≤ ‖x‖`. -/
theorem IsCoerciveOperatorWith.sqrt_inner_le_norm {P : X →L[ℝ] X} {μ₁ μ₂ : ℝ}
    (hco : IsCoerciveOperatorWith P μ₁) (hμ₂ : 0 < μ₂) (hP : ‖P‖ ≤ μ₂) (x : X) :
    μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P x, x⟫_ℝ ^ (1 / 2 : ℝ) ≤ ‖x‖ := by
  have hsq : ⟪P x, x⟫_ℝ ≤ μ₂ * ‖x‖ ^ 2 :=
    (inner_apply_self_le_opNorm_mul_sq P x).trans (mul_le_mul_of_nonneg_right hP (sq_nonneg ‖x‖))
  have hdiv : ⟪P x, x⟫_ℝ / μ₂ ≤ ‖x‖ ^ 2 := (div_le_iff₀' hμ₂).mpr hsq
  have hsqrt : Real.sqrt (⟪P x, x⟫_ℝ / μ₂) ≤ ‖x‖ := by
    calc Real.sqrt (⟪P x, x⟫_ℝ / μ₂)
        ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hdiv
      _ = ‖x‖ := Real.sqrt_sq (norm_nonneg x)
  have hrpow : μ₂ ^ (-(1 / 2 : ℝ)) * ⟪P x, x⟫_ℝ ^ (1 / 2 : ℝ) = Real.sqrt (⟪P x, x⟫_ℝ / μ₂) := by
    rw [Real.sqrt_div (hco.inner_nonneg x), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.rpow_neg hμ₂.le, div_eq_inv_mul]
    ring
  exact hrpow ▸ hsqrt

/-- The identity operator on any real Hilbert space is self-adjoint and positive. -/
theorem isPositiveOperator_id [CompleteSpace X] :
    IsPositiveOperator (ContinuousLinearMap.id ℝ X) :=
  ⟨ContinuousLinearMap.adjoint_id, fun x hx ↦ by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx)⟩

/-- The identity operator on any real inner product space is coercive with constant `1`. -/
theorem isCoerciveOperatorWith_id_one :
    IsCoerciveOperatorWith (ContinuousLinearMap.id ℝ X) 1 :=
  ⟨one_pos, fun x ↦ by rw [ContinuousLinearMap.id_apply, one_mul, real_inner_self_eq_norm_sq]⟩

end PositiveCoercive

/-! ### 2. Semilinear Mild Solutions and Compact-Semigroup Global Existence -/

section SemilinearMild

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Global mild solution of `ẋ(t) = A x(t) + G(t, x(t))` on `[0, ∞)` with initial datum `x₀ : X`:
`X` is complete, `x` is continuous on `[0, ∞)`, and for every `t ≥ 0` the Duhamel integrand
`s ↦ S(t - s) G(s, x(s))` is Bochner integrable on `(0, t]` with
`x(t) = S.duhamel (fun s ↦ G s (x s)) x₀ t`. -/
def IsSemilinearMildSolution (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (G : ℝ → X → X) (x₀ : X) (x : ℝ → X) : Prop :=
  CompleteSpace X ∧ ContinuousOn x (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      IntegrableOn (fun s ↦ S.realOperator (t - s) (G s (x s))) (Ioc 0 t) volume ∧
        x t = S.duhamel (fun s ↦ G s (x s)) x₀ t

/-- Definitional expansion of `IsSemilinearMildSolution`. -/
theorem isSemilinearMildSolution_def (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (G : ℝ → X → X) (x₀ : X) (x : ℝ → X) :
    IsSemilinearMildSolution S G x₀ x =
      (CompleteSpace X ∧ ContinuousOn x (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          IntegrableOn (fun s ↦ S.realOperator (t - s) (G s (x s))) (Ioc 0 t) volume ∧
            x t = S.duhamel (fun s ↦ G s (x s)) x₀ t) := by
  rfl

/-- Logical unfolding equivalence for `IsSemilinearMildSolution`. -/
@[simp, grind =]
theorem isSemilinearMildSolution_iff {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} :
    IsSemilinearMildSolution S G x₀ x ↔
      CompleteSpace X ∧ ContinuousOn x (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          IntegrableOn (fun s ↦ S.realOperator (t - s) (G s (x s))) (Ioc 0 t) volume ∧
            x t = S.duhamel (fun s ↦ G s (x s)) x₀ t := by
  rfl

/-- Extracting `CompleteSpace X` from a global semilinear mild solution witness. -/
theorem IsSemilinearMildSolution.completeSpace
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} (hx : IsSemilinearMildSolution S G x₀ x) :
    CompleteSpace X :=
  hx.1

/-- Extracting continuity of `x` on `[0, ∞)` from a global mild solution witness. -/
theorem IsSemilinearMildSolution.continuousOn
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} (hx : IsSemilinearMildSolution S G x₀ x) :
    ContinuousOn x (Ici 0) :=
  hx.2.1

/-- Extracting integrability of the Duhamel integrand on `(0, t]` for `t ≥ 0`. -/
theorem IsSemilinearMildSolution.integrableOn
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} (hx : IsSemilinearMildSolution S G x₀ x) {t : ℝ}
    (ht : 0 ≤ t) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (G s (x s))) (Ioc 0 t) volume :=
  (hx.2.2 t ht).1

/-- Extracting Duhamel's identity at `t ≥ 0` from a global mild solution witness. -/
theorem IsSemilinearMildSolution.eq_duhamel
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} (hx : IsSemilinearMildSolution S G x₀ x) {t : ℝ}
    (ht : 0 ≤ t) :
    x t = S.duhamel (fun s ↦ G s (x s)) x₀ t :=
  (hx.2.2 t ht).2

/-- Every global mild solution evaluates to `x₀` at `t = 0`. -/
theorem IsSemilinearMildSolution.apply_zero
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} (hx : IsSemilinearMildSolution S G x₀ x) :
    x 0 = x₀ := by
  rw [hx.eq_duhamel le_rfl, S.duhamel_zero_right]

/-- Every global mild solution restricts to a `SemilinearEvolution.IsSemilinearMildSolution` on
`[0, T]` for any `T : ℝ`. -/
theorem IsSemilinearMildSolution.toOn {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} (hx : IsSemilinearMildSolution S G x₀ x) (T : ℝ) :
    SemilinearEvolution.IsSemilinearMildSolution S G T x₀ x :=
  SemilinearEvolution.isSemilinearMildSolution_iff.mpr
    ⟨hx.completeSpace, hx.continuousOn.mono Icc_subset_Ici_self,
      fun _ ht ↦ ⟨hx.integrableOn ht.1, hx.eq_duhamel ht.1⟩⟩

/-- Global mild solutions agree with solutions of `SemilinearEvolution.IsSemilinearMildSolution`
on every finite horizon `[0, T]` (`T ≥ 0`). -/
theorem isSemilinearMildSolution_iff_forall_nonneg
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {G : ℝ → X → X} {x₀ : X} {x : ℝ → X} :
    IsSemilinearMildSolution S G x₀ x ↔
      ∀ T : ℝ, 0 ≤ T → SemilinearEvolution.IsSemilinearMildSolution S G T x₀ x := by
  refine ⟨fun hx T _ ↦ hx.toOn T, fun h ↦ ?_⟩
  have h0 := h 0 le_rfl
  refine ⟨h0.completeSpace, ?_, fun t ht ↦
    ⟨(h t ht).integrableOn (right_mem_Icc.mpr ht), (h t ht).eq_duhamel (right_mem_Icc.mpr ht)⟩⟩
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  rintro ⟨t, (ht : 0 ≤ t)⟩
  have hT := (h (t + 1) (by linarith)).continuousOn t ⟨ht, by linarith⟩
  have hsub : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  exact (continuousWithinAt_iff_continuousAt_domRestrict x _).mp (hT.mono_of_mem_nhdsWithin hsub)

/-- Congruence of global `IsSemilinearMildSolution` under agreement of `G` and `x` on `[0, ∞)`. -/
theorem IsSemilinearMildSolution.congr {S : TauCeti.Semigroups.StronglyContinuousSemigroup X}
    {G₁ G₂ : ℝ → X → X} {x₀ : X} {x₁ x₂ : ℝ → X}
    (hx : IsSemilinearMildSolution S G₁ x₀ x₁)
    (hG : ∀ s ∈ Ici 0, ∀ y : X, G₁ s y = G₂ s y)
    (hx_eq : EqOn x₁ x₂ (Ici 0)) :
    IsSemilinearMildSolution S G₂ x₀ x₂ :=
  isSemilinearMildSolution_iff_forall_nonneg.mpr fun T _ ↦
    (hx.toOn T).congr (fun s hs ↦ hG s hs.1) (hx_eq.mono Icc_subset_Ici_self)

/-- Constructor for global `IsSemilinearMildSolution` from continuous forcing `s ↦ G s (x s)` on
`[0, ∞)`. -/
theorem isSemilinearMildSolution_of_continuousOn [CompleteSpace X]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {G : ℝ → X → X} {x₀ : X} {x : ℝ → X}
    (hx : ContinuousOn x (Ici 0))
    (hG : ContinuousOn (fun s ↦ G s (x s)) (Ici 0))
    (heq : ∀ t : ℝ, 0 ≤ t → x t = S.duhamel (fun s ↦ G s (x s)) x₀ t) :
    IsSemilinearMildSolution S G x₀ x :=
  isSemilinearMildSolution_iff_forall_nonneg.mpr fun _ _ ↦
    SemilinearEvolution.isSemilinearMildSolution_of_continuousOn
      (hx.mono Icc_subset_Ici_self) (hG.mono Icc_subset_Ici_self) fun t ht ↦ heq t ht.1

/-- If `x` is a global mild solution with continuous forcing `t ↦ G t (x t)`, then
`x` is an inhomogeneous mild solution of `x'(t) = A x(t) + G(t, x(t))` in the sense of
`TauCeti.Semigroups.IsInhomogeneousMildSolution`. -/
theorem IsSemilinearMildSolution.isInhomogeneousMildSolution
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {G : ℝ → X → X} {x₀ : X} {x : ℝ → X}
    (hx : IsSemilinearMildSolution S G x₀ x) (hGx : ContinuousOn (fun t ↦ G t (x t)) (Ici 0)) :
    TauCeti.Semigroups.IsInhomogeneousMildSolution S.generator (fun t ↦ G t (x t)) x₀ x := by
  have : CompleteSpace X := hx.completeSpace
  refine (TauCeti.Semigroups.isInhomogeneousMildSolution_iff_eqOn_duhamel (S := S) hGx).mpr
    ⟨hx.continuousOn, fun t ht ↦ hx.eq_duhamel ht⟩

/-- Concatenation (cocycle gluing) of two `SemilinearEvolution.IsSemilinearMildSolution`s on
`[0, T₁]` and `[0, T₂]`: if `u` solves `ẋ = A x + G(t, x)` on `[0, T₁]` from `x₀`, and `v`
solves the shifted equation `ẋ = A x + G(T₁ + t, x)` on `[0, T₂]` from `u T₁`, then the glued
curve is a mild solution on `[0, T₁ + T₂]`. -/
theorem semilinearMildSolutionOn_glue
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup X} {G : ℝ → X → X}
    {x₀ : X} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    {u v : ℝ → X}
    (hu : SemilinearEvolution.IsSemilinearMildSolution S G T₁ x₀ u)
    (hv : SemilinearEvolution.IsSemilinearMildSolution S (fun s y ↦ G (T₁ + s) y) T₂ (u T₁) v)
    (hGu : ContinuousOn (fun s ↦ G s (u s)) (Icc 0 T₁))
    (hGv : ContinuousOn (fun s ↦ G (T₁ + s) (v s)) (Icc 0 T₂)) :
    SemilinearEvolution.IsSemilinearMildSolution S G (T₁ + T₂) x₀
      (fun t ↦ if t ≤ T₁ then u t else v (t - T₁)) := by
  have : CompleteSpace X := hu.completeSpace
  let w : ℝ → X := fun t ↦ if t ≤ T₁ then u t else v (t - T₁)
  have hv0 : v 0 = u T₁ := hv.apply_zero hT₂
  have hw_cont : ContinuousOn w (Icc 0 (T₁ + T₂)) := by
    have hw1 : ContinuousOn w (Icc 0 T₁) := hu.continuousOn.congr fun t (ht : t ∈ Icc 0 T₁) ↦ by
      simp [w, ht.2]
    have hw2 : ContinuousOn w (Icc T₁ (T₁ + T₂)) := by
      refine (hv.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
        fun t (ht : t ∈ Icc T₁ (T₁ + T₂)) ↦
          ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩).congr
        fun t (ht : t ∈ Icc T₁ (T₁ + T₂)) ↦ ?_
      rcases ht.1.eq_or_lt with rfl | hgt
      · simp [w, hv0]
      · simp [w, not_le.mpr hgt]
    have hunion : Icc 0 (T₁ + T₂) ⊆ Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) := fun t ht ↦ by
      rcases le_or_gt t T₁ with hle | hgt
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr ⟨hgt.le, ht.2⟩
    exact (hw1.union_of_isClosed hw2 isClosed_Icc isClosed_Icc).mono hunion
  have hGw_cont : ContinuousOn (fun s ↦ G s (w s)) (Icc 0 (T₁ + T₂)) := by
    have hg1 : ContinuousOn (fun s ↦ G s (w s)) (Icc 0 T₁) :=
      hGu.congr fun s (hs : s ∈ Icc 0 T₁) ↦ by simp [w, hs.2]
    have hg2 : ContinuousOn (fun s ↦ G s (w s)) (Icc T₁ (T₁ + T₂)) := by
      refine (hGv.comp (continuous_id.sub continuous_const).continuousOn
        fun s (hs : s ∈ Icc T₁ (T₁ + T₂)) ↦
          ⟨sub_nonneg.mpr hs.1, sub_le_iff_le_add'.mpr hs.2⟩).congr
        fun s (hs : s ∈ Icc T₁ (T₁ + T₂)) ↦ ?_
      rcases hs.1.eq_or_lt with rfl | hgt
      · simp [w, hv0]
      · simp [w, not_le.mpr hgt, add_sub_cancel]
    have hunion : Icc 0 (T₁ + T₂) ⊆ Icc 0 T₁ ∪ Icc T₁ (T₁ + T₂) := fun t ht ↦ by
      rcases le_or_gt t T₁ with hle | hgt
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr ⟨hgt.le, ht.2⟩
    exact (hg1.union_of_isClosed hg2 isClosed_Icc isClosed_Icc).mono hunion
  refine SemilinearEvolution.isSemilinearMildSolution_of_continuousOn hw_cont hGw_cont
    fun t ht ↦ ?_
  rw [S.duhamel_apply]
  rcases le_or_gt t T₁ with hle | hgt
  · simp only [ite_eq_left_iff.mpr fun h ↦ absurd hle h]
    have hu_t := hu.eq_duhamel ⟨ht.1, hle⟩
    rw [S.duhamel_apply] at hu_t
    rw [hu_t]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Ioc 0 t) ↦ ?_
    simp [ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans hle) h]
  · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]
    have htm_mem : t - T₁ ∈ Icc 0 T₂ := ⟨sub_nonneg.mpr hgt.le, sub_le_iff_le_add'.mpr ht.2⟩
    have hGw_cont1 : ContinuousOn (fun s ↦ S.realOperator (t - s) (G s (w s))) (Icc 0 T₁) :=
      S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
        (hGu.congr fun s (hs : s ∈ Icc 0 T₁) ↦ by simp [w, hs.2])
    have hGw_cont2 : ContinuousOn (fun s ↦ S.realOperator (t - s) (G s (w s))) (Icc T₁ t) := by
      refine S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn ?_
      refine (hGv.comp (continuous_id.sub continuous_const).continuousOn
        fun s (hs : s ∈ Icc T₁ t) ↦ ⟨sub_nonneg.mpr hs.1,
          (sub_le_sub_right hs.2 T₁).trans htm_mem.2⟩).congr fun s (hs : s ∈ Icc T₁ t) ↦ ?_
      rcases hs.1.eq_or_lt with rfl | hs_gt
      · simp [w, hv0]
      · simp [w, not_le.mpr hs_gt, add_sub_cancel]
    have hi1 : IntervalIntegrable (fun s ↦ S.realOperator (t - s) (G s (w s))) volume 0 T₁ :=
      (uIcc_of_le hT₁ ▸ hGw_cont1).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s ↦ S.realOperator (t - s) (G s (w s))) volume T₁ t :=
      (uIcc_of_le hgt.le ▸ hGw_cont2).intervalIntegrable
    have hGu_int : IntervalIntegrable (fun s ↦ S.realOperator (T₁ - s) (G s (u s))) volume 0 T₁ :=
      (uIcc_of_le hT₁ ▸ S.continuousOn_realOperator_apply
        (continuous_const.sub continuous_id).continuousOn hGu).intervalIntegrable
    have hsplit : (∫ s in Ioc 0 t, S.realOperator (t - s) (G s (w s))) =
        (∫ s in (0 : ℝ)..T₁, S.realOperator (t - s) (G s (w s))) +
          ∫ s in T₁..t, S.realOperator (t - s) (G s (w s)) := by
      rw [← intervalIntegral.integral_of_le (hT₁.trans hgt.le),
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft : S.realOperator (t - T₁) (∫ s in Ioc 0 T₁, S.realOperator (T₁ - s) (G s (u s))) =
        ∫ s in (0 : ℝ)..T₁, S.realOperator (t - s) (G s (w s)) := by
      rw [← intervalIntegral.integral_of_le hT₁,
        ← (S.realOperator (t - T₁)).intervalIntegral_comp_comm hGu_int]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs01 : s ∈ Icc 0 T₁ := uIcc_of_le hT₁ ▸ hs
      rw [← S.realOperator_add_apply (t - T₁) (T₁ - s) htm_mem.1 (sub_nonneg.mpr hs01.2)]
      simp [w, hs01.2, show (t - T₁) + (T₁ - s) = t - s by ring]
    have hright : (∫ s in Ioc 0 (t - T₁), S.realOperator (t - T₁ - s) (G (T₁ + s) (v s))) =
        ∫ s in T₁..t, S.realOperator (t - s) (G s (w s)) := by
      rw [← intervalIntegral.integral_of_le htm_mem.1]
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun u ↦ S.realOperator (t - u) (G u (w u))) T₁ (a := 0) (b := t - T₁)
      rw [add_zero, add_sub_cancel] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' : s ∈ Icc 0 (t - T₁) := uIcc_of_le htm_mem.1 ▸ hs
      rcases hs'.1.eq_or_lt with rfl | hs_pos
      · simp [w, hv0]
      · have hnot : ¬ T₁ + s ≤ T₁ := not_le.mpr (lt_add_of_pos_right T₁ hs_pos)
        simp [w, hnot, show t - (T₁ + s) = t - T₁ - s by ring]
    have hv_t := hv.eq_duhamel htm_mem
    have hu_T₁ := hu.eq_duhamel ⟨hT₁, le_rfl⟩
    rw [S.duhamel_apply] at hv_t hu_T₁
    rw [hv_t, hu_T₁, ContinuousLinearMap.map_add,
      ← S.realOperator_add_apply (t - T₁) T₁ htm_mem.1 hT₁ x₀, sub_add_cancel,
      add_assoc, hsplit, hleft, hright]

end SemilinearMild

/-! ### 3. Compact-Semigroup Semilinear Mild Existence (Pazy Corollary 6.2.3) -/

section PazyExistence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma continuousOn_duhamel_icc [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ) (hT : 0 ≤ T)
    (G : ℝ → X → X) (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (Icc 0 T ×ˢ univ))
    (x₀ : X) (u : C(Set.Icc (0 : ℝ) T, X)) :
    ContinuousOn (fun t : ℝ ↦ S.realOperator t x₀ +
      ∫ s in Ioc 0 t, S.realOperator (t - s) (G s (u (projIcc 0 T hT s)))) (Icc 0 T) := by
  let g : ℝ → X := fun s ↦ G (projIcc 0 T hT s) (u (projIcc 0 T hT s))
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun p : ↑(Icc (0 : ℝ) T ×ˢ (univ : Set X)) ↦ G p.1.1 p.1.2) :=
      continuousOn_iff_continuous_domRestrict.mp hG
    have hpair : Continuous (fun s : ℝ ↦
        (⟨((projIcc 0 T hT s : ℝ), u (projIcc 0 T hT s)),
          ⟨(projIcc 0 T hT s).2, trivial⟩⟩ : ↑(Icc (0 : ℝ) T ×ˢ (univ : Set X)))) :=
      ((continuous_subtype_val.comp continuous_projIcc).prodMk
        (u.continuous.comp continuous_projIcc)).subtype_mk _
    exact hmap.comp hpair
  have hdu := S.continuousOn_duhamel hg_cont.continuousOn x₀
  refine (hdu.mono Icc_subset_Ici_self).congr fun t (ht : t ∈ Icc 0 T) ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.duhamel_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s (hs : s ∈ Ioc 0 t) ↦ ?_
  have hsIcc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  simp [g, projIcc_of_mem hT hsIcc]

private noncomputable def pazyFixedPointMap [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ) (hT : 0 < T)
    (G : ℝ → X → X) (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (Icc 0 T ×ˢ univ))
    (x₀ : X) (u : C(Set.Icc (0 : ℝ) T, X)) : C(Set.Icc (0 : ℝ) T, X) where
  toFun t := S.realOperator t.1 x₀ +
    ∫ s in Ioc 0 t.1, S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT.le s)))
  continuous_toFun :=
    continuousOn_iff_continuous_domRestrict.mp (continuousOn_duhamel_icc S T hT.le G hG x₀ u)

private lemma pazyFixedPointMap_apply [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) (T : ℝ) (hT : 0 < T)
    (G : ℝ → X → X) (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (Icc 0 T ×ˢ univ))
    (x₀ : X) (u : C(Set.Icc (0 : ℝ) T, X)) (t : Set.Icc (0 : ℝ) T) :
    pazyFixedPointMap S T hT G hG x₀ u t = S.realOperator t.1 x₀ +
      ∫ s in Ioc 0 t.1, S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT.le s))) := rfl

omit [NormedSpace ℝ X] in
private lemma exists_uniform_delta_continuousOn_prod_univ
    {G : ℝ → X → X} {T : ℝ}
    (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (Icc 0 T ×ˢ univ))
    (u₀ : C(Set.Icc (0 : ℝ) T, X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ s : Set.Icc (0 : ℝ) T, ∀ y : X,
      ‖y - u₀ s‖ < η → ‖G s.1 y - G s.1 (u₀ s)‖ < δ := by
  let K : Set (ℝ × X) := (fun s : Set.Icc (0 : ℝ) T ↦ (s.1, u₀ s)) '' univ
  have hK : IsCompact K := by
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact isCompact_univ.image (continuous_subtype_val.prodMk u₀.continuous)
  have hopen : ∀ p ∈ K, ∃ ηp > (0 : ℝ), ∀ q : ℝ × X,
      q ∈ Icc 0 T ×ˢ univ → dist q p < ηp → dist (G q.1 q.2) (G p.1 p.2) < δ / 2 := by
    intro p hp
    have hp_mem : p ∈ Icc 0 T ×ˢ univ := by
      rcases hp with ⟨s, -, rfl⟩; exact ⟨s.2, trivial⟩
    exact Metric.continuousWithinAt_iff.mp (hG p hp_mem) (δ / 2) (half_pos hδ)
  let U : (p : ℝ × X) → p ∈ K → Set (ℝ × X) :=
    fun p hp ↦ ball p ((hopen p hp).choose / 2)
  have hU_mem : ∀ p (hp : p ∈ K), U p hp ∈ 𝓝 p := fun p hp ↦
    ball_mem_nhds p (half_pos (hopen p hp).choose_spec.1)
  obtain ⟨r, hr_pos, hleb⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma_nhds' hK hU_mem
  have hsub : ∀ p ∈ K, ∃ p₀ : K, ball p r ⊆ ball p₀.1 ((hopen p₀.1 p₀.2).choose / 2) :=
    fun p hp ↦ hleb p hp
  refine ⟨r, hr_pos, fun s y hy ↦ ?_⟩
  let p : ℝ × X := (s.1, u₀ s)
  have hpK : p ∈ K := ⟨s, mem_univ s, rfl⟩
  obtain ⟨⟨p₀, hp₀K⟩, hp₀sub⟩ := hsub p hpK
  let η₀ : ℝ := (hopen p₀ hp₀K).choose
  have hη₀_pos : 0 < η₀ := (hopen p₀ hp₀K).choose_spec.1
  have hp_in_ball : p ∈ ball p r := mem_ball_self hr_pos
  have hp_close : dist p p₀ < η₀ / 2 := hp₀sub hp_in_ball
  have hq_in_ball : (s.1, y) ∈ ball p r := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨by simpa [p] using hr_pos, ?_⟩
    simpa [p, dist_eq_norm] using hy
  have hq_close : dist (s.1, y) p₀ < η₀ / 2 := hp₀sub hq_in_ball
  have hp_dist : dist (G p.1 p.2) (G p₀.1 p₀.2) < δ / 2 :=
    (hopen p₀ hp₀K).choose_spec.2 p ⟨s.2, trivial⟩ (hp_close.trans (half_lt_self hη₀_pos))
  have hq_dist : dist (G s.1 y) (G p₀.1 p₀.2) < δ / 2 :=
    (hopen p₀ hp₀K).choose_spec.2 (s.1, y) ⟨s.2, trivial⟩ (hq_close.trans (half_lt_self hη₀_pos))
  calc ‖G s.1 y - G s.1 (u₀ s)‖
      = dist (G s.1 y) (G p.1 p.2) := (dist_eq_norm _ _).symm
    _ ≤ dist (G s.1 y) (G p₀.1 p₀.2) + dist (G p.1 p.2) (G p₀.1 p₀.2) :=
        dist_triangle_right _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hq_dist hp_dist
    _ = δ := add_halves δ

/-- Local-to-global mild existence on `[0, T]` for compact semigroups without Lipschitz
continuity: if `S` is an immediately compact $C_0$-semigroup on a real Banach space `X`,
`G : ℝ → X → X` is continuous on `[0, T] × X` (`0 ≤ T`), and `G` obeys a linear growth bound
`‖G t x‖ ≤ K₀ + K₁ * ‖x‖` on `[0, T] × X`, then there exists a mild solution `x : ℝ → X` of
`ẋ = A x + G(t, x)`, `x(0) = x₀` on `[0, T]`. -/
theorem exists_semilinearMildSolutionOn_of_isImmediatelyCompact [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hcomp : S.IsImmediatelyCompact)
    {G : ℝ → X → X} {T K₀ K₁ : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (Icc 0 T ×ˢ univ))
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hlin : ∀ t ∈ Icc 0 T, ∀ x : X, ‖G t x‖ ≤ K₀ + K₁ * ‖x‖)
    (x₀ : X) :
    ∃ x : ℝ → X, SemilinearEvolution.IsSemilinearMildSolution S G T x₀ x := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨fun _ ↦ x₀, SemilinearEvolution.isSemilinearMildSolution_of_continuousOn
      continuousOn_const ?_ fun t ht ↦ ?_⟩
    · exact hG.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, trivial⟩
    · have ht0 : t = 0 := le_antisymm ht.2 ht.1
      rw [ht0, S.duhamel_zero_right]
  · obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    let M' : ℝ := M * Real.exp (max ω 0 * T)
    have hM'_pos : 0 < M' := mul_pos (zero_lt_one.trans_le hb.one_le) (Real.exp_pos _)
    let lam : ℝ := max ω 0 + 2 * M' * K₁ + 1
    have hlam_pos : 0 < lam := by positivity
    let B : ℝ := 2 * (M' * ‖x₀‖ + M' * T * K₀ + 1)
    have hB_pos : 0 < B := by positivity
    let Cset : Set C(Set.Icc (0 : ℝ) T, X) :=
      {u : C(Set.Icc (0 : ℝ) T, X) | ∀ t : Set.Icc (0 : ℝ) T, ‖u t‖ ≤ B * Real.exp (lam * t.1)}
    have hC_closed : IsClosed Cset := by
      rw [show Cset = ⋂ t : Set.Icc (0 : ℝ) T,
          (fun u : C(Set.Icc (0 : ℝ) T, X) ↦ u t) ⁻¹' closedBall 0 (B * Real.exp (lam * t.1)) by
        ext u; simp [Cset, mem_closedBall, dist_zero_right]]
      exact isClosed_iInter fun t ↦ isClosed_closedBall.preimage (continuous_eval_const t)
    have hC_conv : Convex ℝ Cset := by
      intro u hu v hv a b ha hb hab t
      calc ‖(a • u + b • v) t‖
          = ‖a • u t + b • v t‖ := rfl
        _ ≤ ‖a • u t‖ + ‖b • v t‖ := norm_add_le _ _
        _ = a * ‖u t‖ + b * ‖v t‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * (B * Real.exp (lam * t.1)) + b * (B * Real.exp (lam * t.1)) := by
            gcongr
            · exact hu t
            · exact hv t
        _ = (a + b) * (B * Real.exp (lam * t.1)) := by ring
        _ = B * Real.exp (lam * t.1) := by rw [hab, one_mul]
    have hC_ne : Cset.Nonempty :=
      ⟨0, fun t ↦ by simp only [ContinuousMap.zero_apply, norm_zero]; positivity⟩
    let Φ := pazyFixedPointMap S T hT_pos G hG x₀
    have hS_bd : ∀ s ∈ Icc (0 : ℝ) T, ‖S.realOperator s‖ ≤ M' := fun s hs ↦
      hb.norm_le_mul_exp_max_zero_mul_of_le hs.1 hs.2
    have hG_comp : ∀ u : C(Set.Icc (0 : ℝ) T, X),
        Continuous (fun s : ℝ ↦ G (projIcc 0 T hT_pos.le s) (u (projIcc 0 T hT_pos.le s))) := by
      intro u
      have hmap : Continuous (fun p : ↑(Icc (0 : ℝ) T ×ˢ (univ : Set X)) ↦ G p.1.1 p.1.2) :=
        continuousOn_iff_continuous_domRestrict.mp hG
      have hpair : Continuous (fun s : ℝ ↦
          (⟨((projIcc 0 T hT_pos.le s : ℝ), u (projIcc 0 T hT_pos.le s)),
            ⟨(projIcc 0 T hT_pos.le s).2, trivial⟩⟩ : ↑(Icc (0 : ℝ) T ×ˢ (univ : Set X)))) :=
        ((continuous_subtype_val.comp continuous_projIcc).prodMk
          (u.continuous.comp continuous_projIcc)).subtype_mk _
      exact hmap.comp hpair
    have hMaps : MapsTo Φ Cset Cset := by
      intro u hu t
      rw [pazyFixedPointMap_apply]
      have h1 : ‖S.realOperator t.1 x₀‖ ≤ M' * ‖x₀‖ :=
        (S.realOperator t.1).le_opNorm x₀ |>.trans
          (mul_le_mul_of_nonneg_right (hS_bd t.1 t.2) (norm_nonneg x₀))
      have hcont_int : ContinuousOn (fun s ↦ S.realOperator (t.1 - s)
          (G s (u (projIcc 0 T hT_pos.le s)))) (Icc 0 t.1) := by
        refine S.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn ?_
        exact (hG_comp u).continuousOn.congr fun s hs ↦ by
          simp [projIcc_of_mem hT_pos.le ⟨hs.1, hs.2.trans t.2.2⟩]
      have hint_norm : IntegrableOn (fun s ↦ ‖S.realOperator (t.1 - s)
          (G s (u (projIcc 0 T hT_pos.le s)))‖) (Ioc 0 t.1) volume :=
        ((hcont_int.norm).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hrhs_cont : ContinuousOn (fun s ↦ M' * (K₀ + K₁ * (B * Real.exp (lam * s))))
          (Icc 0 t.1) := by fun_prop
      have hrhs_int : IntegrableOn (fun s ↦ M' * (K₀ + K₁ * (B * Real.exp (lam * s))))
          (Ioc 0 t.1) volume :=
        (hrhs_cont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have h2 : ‖∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
          (G s (u (projIcc 0 T hT_pos.le s)))‖ ≤
          ∫ s in Ioc 0 t.1, M' * (K₀ + K₁ * (B * Real.exp (lam * s))) := by
        calc ‖∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
                (G s (u (projIcc 0 T hT_pos.le s)))‖
            ≤ ∫ s in Ioc 0 t.1, ‖S.realOperator (t.1 - s)
                (G s (u (projIcc 0 T hT_pos.le s)))‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ s in Ioc 0 t.1, M' * (K₀ + K₁ * (B * Real.exp (lam * s))) := by
              refine setIntegral_mono_on hint_norm hrhs_int measurableSet_Ioc fun s hs ↦ ?_
              have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
              have hts_Icc : t.1 - s ∈ Icc 0 T :=
                ⟨sub_nonneg.mpr hs.2, (sub_le_self t.1 hs.1.le).trans t.2.2⟩
              have hu_s : ‖u (projIcc 0 T hT_pos.le s)‖ ≤ B * Real.exp (lam * s) := by
                have hpt := hu ⟨s, hs_Icc⟩
                simpa [projIcc_of_mem hT_pos.le hs_Icc] using hpt
              calc ‖S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT_pos.le s)))‖
                  ≤ ‖S.realOperator (t.1 - s)‖ * ‖G s (u (projIcc 0 T hT_pos.le s))‖ :=
                    (S.realOperator _).le_opNorm _
                _ ≤ M' * (K₀ + K₁ * ‖u (projIcc 0 T hT_pos.le s)‖) :=
                    mul_le_mul (hS_bd _ hts_Icc) (hlin s hs_Icc _) (norm_nonneg _) hM'_pos.le
                _ ≤ M' * (K₀ + K₁ * (B * Real.exp (lam * s))) := by gcongr
      have hint_eval : ∫ s in Ioc 0 t.1, M' * (K₀ + K₁ * (B * Real.exp (lam * s))) ≤
          M' * T * K₀ + (M' * K₁ * B / lam) * Real.exp (lam * t.1) := by
        have hsum : ∫ s in Ioc 0 t.1, M' * (K₀ + K₁ * (B * Real.exp (lam * s))) =
            (∫ _ in Ioc 0 t.1, M' * K₀) +
              ∫ s in Ioc 0 t.1, (M' * K₁ * B) * Real.exp (lam * s) := by
          have heq : (fun s ↦ M' * (K₀ + K₁ * (B * Real.exp (lam * s)))) =
              fun s ↦ (M' * K₀) + (M' * K₁ * B) * Real.exp (lam * s) := by ext s; ring
          rw [heq]
          exact integral_add ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
            (((continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).continuousOn.integrableOn_Icc).mono_set
                Ioc_subset_Icc_self)
        have hconst_int : ∫ _ in Ioc 0 t.1, M' * K₀ ≤ M' * T * K₀ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le t.2.1, sub_zero, smul_eq_mul]
          calc t.1 * (M' * K₀) ≤ T * (M' * K₀) := by gcongr; exact t.2.2
            _ = M' * T * K₀ := by ring
        have hexp_int : ∫ s in Ioc 0 t.1, (M' * K₁ * B) * Real.exp (lam * s) ≤
            (M' * K₁ * B / lam) * Real.exp (lam * t.1) := by
          rw [integral_const_mul, ← intervalIntegral.integral_of_le t.2.1,
            intervalIntegral.integral_comp_mul_left (fun r ↦ Real.exp r) hlam_pos.ne',
            integral_exp, mul_zero, smul_eq_mul]
          have hexp_sub : Real.exp (lam * t.1) - Real.exp 0 ≤ Real.exp (lam * t.1) := by
            linarith [Real.exp_pos 0]
          calc (M' * K₁ * B) * (lam⁻¹ * (Real.exp (lam * t.1) - Real.exp 0))
              ≤ (M' * K₁ * B) * (lam⁻¹ * Real.exp (lam * t.1)) := by gcongr
            _ = (M' * K₁ * B / lam) * Real.exp (lam * t.1) := by ring
        linarith
      have hlam_half : M' * K₁ / lam ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hlam_pos zero_lt_two]
        dsimp only [lam]
        nlinarith [le_max_right ω 0, mul_nonneg hM'_pos.le hK₁]
      have hexp_ge1 : 1 ≤ Real.exp (lam * t.1) := Real.one_le_exp (mul_nonneg hlam_pos.le t.2.1)
      have hB_half : M' * ‖x₀‖ + M' * T * K₀ ≤ (1 / 2) * B := by
        dsimp only [B]; linarith
      calc ‖S.realOperator t.1 x₀ + ∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
              (G s (u (projIcc 0 T hT_pos.le s)))‖
          ≤ ‖S.realOperator t.1 x₀‖ + ‖∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
              (G s (u (projIcc 0 T hT_pos.le s)))‖ := norm_add_le _ _
        _ ≤ M' * ‖x₀‖ + (M' * T * K₀ + (M' * K₁ * B / lam) * Real.exp (lam * t.1)) := by
            linarith
        _ = (M' * ‖x₀‖ + M' * T * K₀) + (M' * K₁ / lam) * B * Real.exp (lam * t.1) := by ring
        _ ≤ (1 / 2) * B * Real.exp (lam * t.1) + (1 / 2) * B * Real.exp (lam * t.1) := by
            have hleft : M' * ‖x₀‖ + M' * T * K₀ ≤ (1 / 2) * B * Real.exp (lam * t.1) := by
              calc M' * ‖x₀‖ + M' * T * K₀ ≤ (1 / 2) * B := hB_half
                _ ≤ (1 / 2) * B * Real.exp (lam * t.1) :=
                    le_mul_of_one_le_right (by positivity) hexp_ge1
            have hright : (M' * K₁ / lam) * B * Real.exp (lam * t.1) ≤
                (1 / 2) * B * Real.exp (lam * t.1) := by gcongr
            exact add_le_add hleft hright
        _ = B * Real.exp (lam * t.1) := by ring
    let R : ℝ := B * Real.exp (lam * T)
    have hC_unif : ∀ u ∈ Cset, ∀ t : Set.Icc (0 : ℝ) T, ‖u t‖ ≤ R := fun u hu t ↦
      (hu t).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hlam_pos.le)) hB_pos.le)
    let M_G : ℝ := K₀ + K₁ * R
    have hMG_nn : 0 ≤ M_G := by positivity
    have hG_bd : ∀ u ∈ Cset, ∀ s ∈ Icc (0 : ℝ) T, ‖G s (u (projIcc 0 T hT_pos.le s))‖ ≤ M_G :=
      fun u hu s hs ↦ (hlin s hs _).trans (by
        have hproj : ‖u (projIcc 0 T hT_pos.le s)‖ ≤ R := hC_unif u hu _
        exact add_le_add_right (mul_le_mul_of_nonneg_left hproj hK₁) K₀)
    -- Step 1: Continuity of `Φ` on `Cset`
    have hΦ_cont : ContinuousOn Φ Cset := by
      have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
      rw [Metric.continuousOn_iff]
      intro u₀ hu₀ ε hε
      let δ : ℝ := ε / (2 * M' * T)
      have hδ : 0 < δ := by positivity
      obtain ⟨η, hη, hG_uc⟩ := exists_uniform_delta_continuousOn_prod_univ hG u₀ hδ
      refine ⟨η, hη, fun u hu hdist ↦ ?_⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro t
      rw [ContinuousMap.sub_apply, pazyFixedPointMap_apply, pazyFixedPointMap_apply]
      have hc1 : ContinuousOn (fun s ↦ S.realOperator (t.1 - s)
          (G s (u (projIcc 0 T hT_pos.le s)))) (Icc 0 t.1) := by
        refine S.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn ?_
        exact (hG_comp u).continuousOn.congr fun s hs ↦ by
          simp [projIcc_of_mem hT_pos.le ⟨hs.1, hs.2.trans t.2.2⟩]
      have hc2 : ContinuousOn (fun s ↦ S.realOperator (t.1 - s)
          (G s (u₀ (projIcc 0 T hT_pos.le s)))) (Icc 0 t.1) := by
        refine S.continuousOn_realOperator_apply
          (continuous_const.sub continuous_id).continuousOn ?_
        exact (hG_comp u₀).continuousOn.congr fun s hs ↦ by
          simp [projIcc_of_mem hT_pos.le ⟨hs.1, hs.2.trans t.2.2⟩]
      have hint1 : IntegrableOn (fun s ↦ S.realOperator (t.1 - s)
          (G s (u (projIcc 0 T hT_pos.le s)))) (Ioc 0 t.1) volume :=
        (hc1.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hint2 : IntegrableOn (fun s ↦ S.realOperator (t.1 - s)
          (G s (u₀ (projIcc 0 T hT_pos.le s)))) (Ioc 0 t.1) volume :=
        (hc2.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hsub : (S.realOperator t.1 x₀ + ∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
            (G s (u (projIcc 0 T hT_pos.le s)))) -
          (S.realOperator t.1 x₀ + ∫ s in Ioc 0 t.1, S.realOperator (t.1 - s)
            (G s (u₀ (projIcc 0 T hT_pos.le s)))) =
          ∫ s in Ioc 0 t.1, (S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT_pos.le s))) -
            S.realOperator (t.1 - s) (G s (u₀ (projIcc 0 T hT_pos.le s)))) := by
        rw [add_sub_add_left_eq_sub, integral_sub hint1 hint2]
      rw [hsub]
      calc ‖∫ s in Ioc 0 t.1, (S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT_pos.le s))) -
              S.realOperator (t.1 - s) (G s (u₀ (projIcc 0 T hT_pos.le s))))‖
          ≤ ∫ s in Ioc 0 t.1, ‖S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT_pos.le s))) -
              S.realOperator (t.1 - s) (G s (u₀ (projIcc 0 T hT_pos.le s)))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc 0 t.1, (M' * δ) := by
            refine setIntegral_mono_on (((hc1.sub hc2).norm).integrableOn_Icc.mono_set
                Ioc_subset_Icc_self)
              ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
              measurableSet_Ioc fun s hs ↦ ?_
            have hs_Icc : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
            have hts_Icc : t.1 - s ∈ Icc 0 T :=
              ⟨sub_nonneg.mpr hs.2, (sub_le_self t.1 hs.1.le).trans t.2.2⟩
            have hu_diff : ‖u ⟨s, hs_Icc⟩ - u₀ ⟨s, hs_Icc⟩‖ < η := by
              have hd := (u - u₀).norm_coe_le_norm ⟨s, hs_Icc⟩ |>.trans_lt
                (by rwa [← dist_eq_norm])
              exact hd
            have hGs := hG_uc ⟨s, hs_Icc⟩ (u ⟨s, hs_Icc⟩) hu_diff
            rw [← map_sub]
            calc ‖S.realOperator (t.1 - s) (G s (u (projIcc 0 T hT_pos.le s)) -
                    G s (u₀ (projIcc 0 T hT_pos.le s)))‖
                ≤ ‖S.realOperator (t.1 - s)‖ *
                    ‖G s (u (projIcc 0 T hT_pos.le s)) - G s (u₀ (projIcc 0 T hT_pos.le s))‖ :=
                  (S.realOperator _).le_opNorm _
              _ ≤ M' * δ := by
                  have hpr : projIcc 0 T hT_pos.le s = ⟨s, hs_Icc⟩ :=
                    projIcc_of_mem hT_pos.le hs_Icc
                  rw [hpr]
                  exact mul_le_mul (hS_bd _ hts_Icc) hGs.le (norm_nonneg _) hM'_pos.le
        _ = t.1 * (M' * δ) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le t.2.1, sub_zero, smul_eq_mul]
        _ ≤ T * (M' * δ) := by gcongr; exact t.2.2
        _ = ε / 2 := by dsimp only [δ]; field_simp
        _ < ε := half_lt_self hε
    -- Step 2: Compactness of `closure (Φ '' Cset)` via Arzela-Ascoli
    have hΦ_compact : IsCompact (closure (Φ '' Cset)) := by
      have hEqui : Equicontinuous (fun u : Cset ↦ ⇑(Φ u)) := by
        intro t
        have hEquiAt : EquicontinuousAt (fun u : Cset ↦ ⇑(Φ u)) t := by
          rw [Metric.equicontinuousAt_iff]
          intro ε hε
          rcases t.2.1.eq_or_lt with ht0 | ht_pos
          · let h_cut : ℝ := min (ε / (4 * M' * (M_G + 1))) T
            have hh_pos : 0 < h_cut := lt_min (by positivity) hT_pos
            have hS_cont0 : ContinuousAt (fun s : ℝ ↦ S.realOperator s x₀) 0 :=
              (S.continuous_realOperator_apply x₀).continuousAt
            obtain ⟨δ₀, hδ₀, hS₀⟩ := Metric.continuousAt_iff.mp hS_cont0 (ε / 2) (half_pos hε)
            refine ⟨min δ₀ h_cut, lt_min hδ₀ hh_pos, fun s hs u ↦ ?_⟩
            have hs_lt_δ₀ : dist s.1 0 < δ₀ := by
              have hd : dist s t < δ₀ := hs.trans_le (min_le_left _ _)
              simpa [Subtype.dist_eq, ht0] using hd
            have hs_le_cut : s.1 ≤ h_cut := by
              have hd : dist s t < h_cut := hs.trans_le (min_le_right _ _)
              rw [Subtype.dist_eq, ← ht0, Real.dist_eq, sub_zero, abs_of_nonneg s.2.1] at hd
              exact hd.le
            rw [pazyFixedPointMap_apply, pazyFixedPointMap_apply, ← ht0, Ioc_self,
              setIntegral_empty, add_zero, S.realOperator_zero]
            have hint_bd : ‖∫ r in Ioc 0 s.1, S.realOperator (s.1 - r)
                (G r (u.1 (projIcc 0 T hT_pos.le r)))‖ ≤ M' * M_G * s.1 := by
              have hc : ContinuousOn (fun r ↦ S.realOperator (s.1 - r)
                  (G r (u.1 (projIcc 0 T hT_pos.le r)))) (Icc 0 s.1) := by
                refine S.continuousOn_realOperator_apply
                  (continuous_const.sub continuous_id).continuousOn ?_
                exact (hG_comp u.1).continuousOn.congr fun r hr ↦ by
                  simp [projIcc_of_mem hT_pos.le ⟨hr.1, hr.2.trans s.2.2⟩]
              calc ‖∫ r in Ioc 0 s.1, S.realOperator (s.1 - r)
                      (G r (u.1 (projIcc 0 T hT_pos.le r)))‖
                  ≤ ∫ r in Ioc 0 s.1, ‖S.realOperator (s.1 - r)
                      (G r (u.1 (projIcc 0 T hT_pos.le r)))‖ := norm_integral_le_integral_norm _
                _ ≤ ∫ _ in Ioc 0 s.1, M' * M_G := by
                    refine setIntegral_mono_on
                      ((hc.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                      ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                      measurableSet_Ioc fun r hr ↦ ?_
                    have hr_Icc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2.trans s.2.2⟩
                    have hsr_Icc : s.1 - r ∈ Icc 0 T :=
                      ⟨sub_nonneg.mpr hr.2, (sub_le_self s.1 hr.1.le).trans s.2.2⟩
                    calc ‖S.realOperator (s.1 - r) (G r (u.1 (projIcc 0 T hT_pos.le r)))‖
                        ≤ ‖S.realOperator (s.1 - r)‖ * ‖G r (u.1 (projIcc 0 T hT_pos.le r))‖ :=
                          (S.realOperator _).le_opNorm _
                      _ ≤ M' * M_G := mul_le_mul (hS_bd _ hsr_Icc) (hG_bd u.1 u.2 r hr_Icc)
                          (norm_nonneg _) hM'_pos.le
                _ = M' * M_G * s.1 := by
                    rw [setIntegral_const, Real.volume_real_Ioc_of_le s.2.1, sub_zero, smul_eq_mul]
                    ring
            have hint_lt : M' * M_G * s.1 < ε / 2 := by
              calc M' * M_G * s.1 ≤ M' * (M_G + 1) * h_cut := by
                    have hs0 : 0 ≤ s.1 := s.2.1
                    have hle1 : M_G ≤ M_G + 1 := le_add_of_nonneg_right zero_le_one
                    gcongr
                _ ≤ M' * (M_G + 1) * (ε / (4 * M' * (M_G + 1))) := by
                    gcongr; exact min_le_left _ _
                _ = ε / 4 := by field_simp
                _ < ε / 2 := by linarith
            rw [dist_comm]
            calc dist (S.realOperator s.1 x₀ + ∫ r in Ioc 0 s.1,
                    S.realOperator (s.1 - r) (G r (u.1 (projIcc 0 T hT_pos.le r)))) x₀
                ≤ dist (S.realOperator s.1 x₀) x₀ +
                    ‖∫ r in Ioc 0 s.1, S.realOperator (s.1 - r)
                      (G r (u.1 (projIcc 0 T hT_pos.le r)))‖ := by
                  rw [dist_eq_norm, add_sub_right_comm]
                  exact (norm_add_le _ _).trans (by rw [dist_eq_norm])
              _ < ε / 2 + ε / 2 := by
                  have hS0' : dist (S.realOperator s.1 x₀) x₀ < ε / 2 := by
                    simpa [S.realOperator_zero] using hS₀ hs_lt_δ₀
                  exact add_lt_add hS0' (hint_bd.trans_lt hint_lt)
              _ = ε := add_halves ε
          · have hnorm_cont : S.IsImmediatelyNormContinuous := hcomp.isImmediatelyNormContinuous
            let η_tail : ℝ := min (t.1 / 4) (ε / (24 * M' * (M_G + 1)))
            have hη_pos : 0 < η_tail := lt_min (by positivity) (by positivity)
            have hS_cont_t : ContinuousAt (fun s : ℝ ↦ S.realOperator s x₀) t.1 :=
              (S.continuous_realOperator_apply x₀).continuousAt
            obtain ⟨δ₀, hδ₀, hS₀⟩ := Metric.continuousAt_iff.mp hS_cont_t (ε / 4) (by positivity)
            have hS_uc : UniformContinuousOn S.realOperator (Icc η_tail T) := by
              refine isCompact_Icc.uniformContinuousOn_of_continuous ?_
              exact hnorm_cont.continuousOn_Ioi.mono fun r hr ↦ hη_pos.trans_le hr.1
            obtain ⟨δ₁, hδ₁, hS_unif⟩ := Metric.uniformContinuousOn_iff.mp hS_uc
              (ε / (4 * T * (M_G + 1))) (by positivity)
            let δ : ℝ := min δ₀ (min δ₁ η_tail)
            have hδ_pos : 0 < δ := lt_min hδ₀ (lt_min hδ₁ hη_pos)
            refine ⟨δ, hδ_pos, fun s hs u ↦ ?_⟩
            have hst_dist : |s.1 - t.1| < δ := by
              simpa [Subtype.dist_eq, Real.dist_eq] using hs
            have hst_δ₀ : dist s.1 t.1 < δ₀ := (Real.dist_eq s.1 t.1).symm ▸
              hst_dist.trans_le (min_le_left _ _)
            have hst_δ₁ : |s.1 - t.1| < δ₁ :=
              hst_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
            have hst_η : |s.1 - t.1| < η_tail :=
              hst_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
            let t_cut : ℝ := t.1 - 2 * η_tail
            have ht_cut_pos : 0 < t_cut := by
              have h1 : η_tail ≤ t.1 / 4 := min_le_left _ _
              dsimp only [t_cut]; linarith
            have ht_cut_lt : t_cut < min s.1 t.1 := by
              have h2 : t_cut < s.1 := by
                have := (abs_sub_lt_iff.mp hst_η).2
                dsimp only [t_cut]; linarith
              exact lt_min h2 (by dsimp only [t_cut]; linarith)
            let g : ℝ → X := fun r ↦ G r (u.1 (projIcc 0 T hT_pos.le r))
            have hg_cont : ContinuousOn g (Icc 0 T) :=
              (hG_comp u.1).continuousOn.congr fun r hr ↦ by simp [g, projIcc_of_mem hT_pos.le hr]
            have hint_s : IntegrableOn (fun r ↦ S.realOperator (s.1 - r) (g r))
                (Ioc 0 s.1) volume :=
              ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                (hg_cont.mono (Icc_subset_Icc_right s.2.2))).integrableOn_Icc).mono_set
                Ioc_subset_Icc_self
            have hint_t : IntegrableOn (fun r ↦ S.realOperator (t.1 - r) (g r))
                (Ioc 0 t.1) volume :=
              ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                (hg_cont.mono (Icc_subset_Icc_right t.2.2))).integrableOn_Icc).mono_set
                Ioc_subset_Icc_self
            have hs_cut_le : t_cut ≤ s.1 := (ht_cut_lt.trans_le (min_le_left _ _)).le
            have ht_cut_le : t_cut ≤ t.1 := (ht_cut_lt.trans_le (min_le_right _ _)).le
            have hsplit_s : ∫ r in Ioc 0 s.1, S.realOperator (s.1 - r) (g r) =
                (∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) +
                  ∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r) := by
              rw [← intervalIntegral.integral_of_le s.2.1,
                ← intervalIntegral.integral_of_le ht_cut_pos.le,
                ← intervalIntegral.integral_of_le hs_cut_le]
              exact (intervalIntegral.integral_add_adjacent_intervals
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_cut_pos.le).mpr
                  (hint_s.mono_set (Ioc_subset_Ioc_right hs_cut_le)))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs_cut_le).mpr
                  (hint_s.mono_set (Ioc_subset_Ioc_left ht_cut_pos.le)))).symm
            have hsplit_t : ∫ r in Ioc 0 t.1, S.realOperator (t.1 - r) (g r) =
                (∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)) +
                  ∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r) := by
              rw [← intervalIntegral.integral_of_le t.2.1,
                ← intervalIntegral.integral_of_le ht_cut_pos.le,
                ← intervalIntegral.integral_of_le ht_cut_le]
              exact (intervalIntegral.integral_add_adjacent_intervals
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_cut_pos.le).mpr
                  (hint_t.mono_set (Ioc_subset_Ioc_right ht_cut_le)))
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht_cut_le).mpr
                  (hint_t.mono_set (Ioc_subset_Ioc_left ht_cut_pos.le)))).symm
            have hI1 : ‖∫ r in Ioc 0 t_cut,
                (S.realOperator (s.1 - r) (g r) - S.realOperator (t.1 - r) (g r))‖ ≤ ε / 4 := by
              have hmain_cont : ContinuousOn (fun r ↦ S.realOperator (s.1 - r) (g r) -
                  S.realOperator (t.1 - r) (g r)) (Icc 0 t_cut) := by
                refine (S.continuousOn_realOperator_apply
                  (continuous_const.sub continuous_id).continuousOn
                  (hg_cont.mono (Icc_subset_Icc_right (ht_cut_le.trans t.2.2)))).sub
                  (S.continuousOn_realOperator_apply
                    (continuous_const.sub continuous_id).continuousOn
                    (hg_cont.mono (Icc_subset_Icc_right (ht_cut_le.trans t.2.2))))
              calc ‖∫ r in Ioc 0 t_cut, (S.realOperator (s.1 - r) (g r) -
                      S.realOperator (t.1 - r) (g r))‖
                  ≤ ∫ r in Ioc 0 t_cut, ‖S.realOperator (s.1 - r) (g r) -
                      S.realOperator (t.1 - r) (g r)‖ := norm_integral_le_integral_norm _
                _ ≤ ∫ _ in Ioc 0 t_cut, (ε / (4 * T * (M_G + 1)) * (M_G + 1)) := by
                    refine setIntegral_mono_on
                      ((hmain_cont.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                      ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                      measurableSet_Ioc fun r hr ↦ ?_
                    have hr_T : r ∈ Icc 0 T := ⟨hr.1.le, (hr.2.trans ht_cut_le).trans t.2.2⟩
                    have hsr_mem : s.1 - r ∈ Icc η_tail T := by
                      refine ⟨?_, (sub_le_self s.1 hr.1.le).trans s.2.2⟩
                      have := (abs_sub_lt_iff.mp hst_η).2
                      dsimp only [t_cut] at hr
                      linarith [hr.2]
                    have htr_mem : t.1 - r ∈ Icc η_tail T := by
                      refine ⟨?_, (sub_le_self t.1 hr.1.le).trans t.2.2⟩
                      dsimp only [t_cut] at hr; linarith [hr.2]
                    have hdiff_sr_tr : dist (s.1 - r) (t.1 - r) < δ₁ := by
                      rw [Real.dist_eq, show (s.1 - r) - (t.1 - r) = s.1 - t.1 by ring]
                      exact hst_δ₁
                    have hSop : ‖S.realOperator (s.1 - r) - S.realOperator (t.1 - r)‖ <
                        ε / (4 * T * (M_G + 1)) := by
                      simpa [dist_eq_norm] using hS_unif _ hsr_mem _ htr_mem hdiff_sr_tr
                    rw [← sub_apply]
                    calc ‖(S.realOperator (s.1 - r) - S.realOperator (t.1 - r)) (g r)‖
                        ≤ ‖S.realOperator (s.1 - r) - S.realOperator (t.1 - r)‖ * ‖g r‖ :=
                          ContinuousLinearMap.le_opNorm _ _
                      _ ≤ (ε / (4 * T * (M_G + 1))) * (M_G + 1) := by
                          refine mul_le_mul hSop.le ?_ (norm_nonneg _) (by positivity)
                          calc ‖g r‖ ≤ M_G := hG_bd u.1 u.2 r hr_T
                            _ ≤ M_G + 1 := le_add_of_nonneg_right zero_le_one
                _ = t_cut * (ε / (4 * T * (M_G + 1)) * (M_G + 1)) := by
                    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht_cut_pos.le, sub_zero,
                      smul_eq_mul]
                _ ≤ T * (ε / (4 * T * (M_G + 1)) * (M_G + 1)) := by
                    gcongr; exact ht_cut_le.trans t.2.2
                _ = ε / 4 := by field_simp
            have hI2 : ‖∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r)‖ ≤ ε / 4 := by
              have hc : ContinuousOn (fun r ↦ S.realOperator (s.1 - r) (g r)) (Icc t_cut s.1) :=
                S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                  (hg_cont.mono (Icc_subset_Icc ht_cut_pos.le s.2.2))
              calc ‖∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r)‖
                  ≤ ∫ r in Ioc t_cut s.1, ‖S.realOperator (s.1 - r) (g r)‖ :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _ in Ioc t_cut s.1, M' * (M_G + 1) := by
                    refine setIntegral_mono_on
                      ((hc.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                      ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                      measurableSet_Ioc fun r hr ↦ ?_
                    have hr_T : r ∈ Icc 0 T := ⟨ht_cut_pos.le.trans hr.1.le, hr.2.trans s.2.2⟩
                    have hsr_T : s.1 - r ∈ Icc 0 T :=
                      ⟨sub_nonneg.mpr hr.2,
                        (sub_le_self s.1 (ht_cut_pos.le.trans hr.1.le)).trans s.2.2⟩
                    calc ‖S.realOperator (s.1 - r) (g r)‖
                        ≤ ‖S.realOperator (s.1 - r)‖ * ‖g r‖ := (S.realOperator _).le_opNorm _
                      _ ≤ M' * (M_G + 1) := by
                          refine mul_le_mul (hS_bd _ hsr_T) ?_ (norm_nonneg _) hM'_pos.le
                          exact (hG_bd u.1 u.2 r hr_T).trans (le_add_of_nonneg_right zero_le_one)
                _ = (s.1 - t_cut) * (M' * (M_G + 1)) := by
                    rw [setIntegral_const, Real.volume_real_Ioc_of_le hs_cut_le, smul_eq_mul]
                _ ≤ (3 * η_tail) * (M' * (M_G + 1)) := by
                    have hle : s.1 - t_cut ≤ 3 * η_tail := by
                      have := (abs_sub_lt_iff.mp hst_η).1
                      dsimp only [t_cut]; linarith
                    gcongr
                _ ≤ (3 * (ε / (24 * M' * (M_G + 1)))) * (M' * (M_G + 1)) := by
                    gcongr; exact min_le_right _ _
                _ = ε / 8 := by field_simp; ring
                _ ≤ ε / 4 := by linarith
            have hI3 : ‖∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r)‖ ≤ ε / 4 := by
              have hc : ContinuousOn (fun r ↦ S.realOperator (t.1 - r) (g r)) (Icc t_cut t.1) :=
                S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                  (hg_cont.mono (Icc_subset_Icc ht_cut_pos.le t.2.2))
              calc ‖∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r)‖
                  ≤ ∫ r in Ioc t_cut t.1, ‖S.realOperator (t.1 - r) (g r)‖ :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _ in Ioc t_cut t.1, M' * (M_G + 1) := by
                    refine setIntegral_mono_on
                      ((hc.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                      ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                      measurableSet_Ioc fun r hr ↦ ?_
                    have hr_T : r ∈ Icc 0 T := ⟨ht_cut_pos.le.trans hr.1.le, hr.2.trans t.2.2⟩
                    have htr_T : t.1 - r ∈ Icc 0 T :=
                      ⟨sub_nonneg.mpr hr.2,
                        (sub_le_self t.1 (ht_cut_pos.le.trans hr.1.le)).trans t.2.2⟩
                    calc ‖S.realOperator (t.1 - r) (g r)‖
                        ≤ ‖S.realOperator (t.1 - r)‖ * ‖g r‖ := (S.realOperator _).le_opNorm _
                      _ ≤ M' * (M_G + 1) := by
                          refine mul_le_mul (hS_bd _ htr_T) ?_ (norm_nonneg _) hM'_pos.le
                          exact (hG_bd u.1 u.2 r hr_T).trans (le_add_of_nonneg_right zero_le_one)
                _ = (2 * η_tail) * (M' * (M_G + 1)) := by
                    rw [setIntegral_const, Real.volume_real_Ioc_of_le ht_cut_le, smul_eq_mul]
                    have : t.1 - t_cut = 2 * η_tail := by dsimp only [t_cut]; ring
                    rw [this]
                _ ≤ (2 * (ε / (24 * M' * (M_G + 1)))) * (M' * (M_G + 1)) := by
                    gcongr; exact min_le_right _ _
                _ = ε / 12 := by field_simp; ring
                _ ≤ ε / 4 := by linarith
            have hsub_int : (∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                (∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)) =
                ∫ r in Ioc 0 t_cut,
                  (S.realOperator (s.1 - r) (g r) - S.realOperator (t.1 - r) (g r)) :=
              (integral_sub (hint_s.mono_set (Ioc_subset_Ioc_right hs_cut_le))
                (hint_t.mono_set (Ioc_subset_Ioc_right ht_cut_le))).symm
            rw [pazyFixedPointMap_apply, pazyFixedPointMap_apply, hsplit_s, hsplit_t, dist_comm,
              dist_eq_norm]
            have hrearr : (S.realOperator s.1 x₀ +
                ((∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) +
                  ∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r))) -
                (S.realOperator t.1 x₀ +
                ((∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)) +
                  ∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r))) =
                (S.realOperator s.1 x₀ - S.realOperator t.1 x₀) +
                ((∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                  ∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)) +
                (∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r)) -
                (∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r)) := by
              abel
            rw [hrearr]
            have hS0_norm : ‖S.realOperator s.1 x₀ - S.realOperator t.1 x₀‖ < ε / 4 := by
              simpa [dist_eq_norm] using hS₀ hst_δ₀
            calc ‖(S.realOperator s.1 x₀ - S.realOperator t.1 x₀) +
                    ((∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                      ∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)) +
                    (∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r)) -
                    (∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r))‖
                ≤ ‖(S.realOperator s.1 x₀ - S.realOperator t.1 x₀) +
                    ((∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                      ∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)) +
                    (∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r))‖ +
                    ‖∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r)‖ := norm_sub_le _ _
              _ ≤ ‖S.realOperator s.1 x₀ - S.realOperator t.1 x₀‖ +
                    ‖(∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                      ∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)‖ +
                    ‖∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r)‖ +
                    ‖∫ r in Ioc t_cut t.1, S.realOperator (t.1 - r) (g r)‖ := by
                  have h1 := norm_add_le
                    ((S.realOperator s.1 x₀ - S.realOperator t.1 x₀) +
                      ((∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                        ∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r)))
                    (∫ r in Ioc t_cut s.1, S.realOperator (s.1 - r) (g r))
                  have h2 := norm_add_le
                    (S.realOperator s.1 x₀ - S.realOperator t.1 x₀)
                    ((∫ r in Ioc 0 t_cut, S.realOperator (s.1 - r) (g r)) -
                      ∫ r in Ioc 0 t_cut, S.realOperator (t.1 - r) (g r))
                  linarith
              _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by
                  rw [hsub_int]
                  linarith
              _ = ε := by ring
        exact hEquiAt
      -- Pointwise relative compactness of `{Φ u t | u ∈ Cset}` at every `t ∈ [0, T]`.
      have hPtCompact : ∀ t : Set.Icc (0 : ℝ) T,
          ∃ Q : Set X, IsCompact Q ∧ ∀ u : Cset, Φ u.1 t ∈ Q := by
        intro t
        rcases t.2.1.eq_or_lt with ht0 | ht_pos
        · refine ⟨{x₀}, isCompact_singleton, fun u ↦ ?_⟩
          rw [pazyFixedPointMap_apply, ← ht0]
          simp [S.realOperator_zero]
        · have hTB : TotallyBounded {y : X | ∃ u ∈ Cset, Φ u t = y} := by
            rw [Metric.totallyBounded_iff]
            intro ε hε
            let δ : ℝ := min (t.1 / 2) (ε / (4 * M' * (M_G + 1)))
            have hδ_pos : 0 < δ := lt_min (half_pos ht_pos) (by positivity)
            have hδ_lt_t : δ < t.1 := (min_le_left _ _).trans_lt (half_lt_self ht_pos)
            have hSδ_comp : IsCompactOperator (S.realOperator δ : X → X) :=
              TauCeti.Semigroups.StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp
                hcomp δ hδ_pos
            let R₀ : ℝ := M' * ‖x₀‖ + T * M' * (M_G + 1) + 1
            have hR₀_pos : 0 < R₀ := by positivity
            obtain ⟨K_δ, hKδ, hKδ_sub⟩ := hSδ_comp.image_closedBall_subset_compact
              (f := (S.realOperator δ).toLinearMap) R₀
            obtain ⟨F, hF_fin, hF_cover⟩ :=
              (Metric.totallyBounded_iff.mp hKδ.totallyBounded) (ε / 2) (half_pos hε)
            refine ⟨F, hF_fin, ?_⟩
            rintro _ ⟨u, hu, rfl⟩
            let g : ℝ → X := fun r ↦ G r (u (projIcc 0 T hT_pos.le r))
            have hg_cont : ContinuousOn g (Icc 0 T) :=
              (hG_comp u).continuousOn.congr fun r hr ↦ by simp [g, projIcc_of_mem hT_pos.le hr]
            have hint_full : IntegrableOn (fun r ↦ S.realOperator (t.1 - r) (g r))
                (Ioc 0 t.1) volume :=
              ((S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                (hg_cont.mono (Icc_subset_Icc_right t.2.2))).integrableOn_Icc).mono_set
                Ioc_subset_Icc_self
            have hint_head : IntegrableOn (fun r ↦ S.realOperator (t.1 - δ - r) (g r))
                (Ioc 0 (t.1 - δ)) volume := by
              refine ((S.continuousOn_realOperator_apply
                (continuous_const.sub continuous_id).continuousOn
                (hg_cont.mono
                  (Icc_subset_Icc_right (by linarith [t.2.2])))).integrableOn_Icc).mono_set
                Ioc_subset_Icc_self
            have htd_nn : 0 ≤ t.1 - δ := (sub_pos.mpr hδ_lt_t).le
            let z_u : X := S.realOperator (t.1 - δ) x₀ +
              ∫ r in Ioc 0 (t.1 - δ), S.realOperator (t.1 - δ - r) (g r)
            have hz_norm : ‖z_u‖ ≤ R₀ := by
              have hS_td : ‖S.realOperator (t.1 - δ) x₀‖ ≤ M' * ‖x₀‖ :=
                (S.realOperator _).le_opNorm x₀ |>.trans (mul_le_mul_of_nonneg_right
                  (hS_bd _ ⟨htd_nn, (sub_le_self t.1 hδ_pos.le).trans t.2.2⟩) (norm_nonneg x₀))
              have hc : ContinuousOn (fun r ↦ S.realOperator (t.1 - δ - r) (g r))
                  (Icc 0 (t.1 - δ)) :=
                S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                  (hg_cont.mono (Icc_subset_Icc_right (by linarith [t.2.2])))
              have hint_bd : ‖∫ r in Ioc 0 (t.1 - δ), S.realOperator (t.1 - δ - r) (g r)‖ ≤
                  T * M' * (M_G + 1) := by
                calc ‖∫ r in Ioc 0 (t.1 - δ), S.realOperator (t.1 - δ - r) (g r)‖
                    ≤ ∫ r in Ioc 0 (t.1 - δ), ‖S.realOperator (t.1 - δ - r) (g r)‖ :=
                      norm_integral_le_integral_norm _
                  _ ≤ ∫ _ in Ioc 0 (t.1 - δ), M' * (M_G + 1) := by
                      refine setIntegral_mono_on
                        ((hc.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                        ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                        measurableSet_Ioc fun r hr ↦ ?_
                      have hr_T : r ∈ Icc 0 T :=
                        ⟨hr.1.le, (hr.2.trans (sub_le_self t.1 hδ_pos.le)).trans t.2.2⟩
                      have htdr_T : t.1 - δ - r ∈ Icc 0 T :=
                        ⟨sub_nonneg.mpr hr.2, (sub_le_self (t.1 - δ) hr.1.le).trans
                          ((sub_le_self t.1 hδ_pos.le).trans t.2.2)⟩
                      calc ‖S.realOperator (t.1 - δ - r) (g r)‖
                          ≤ ‖S.realOperator (t.1 - δ - r)‖ * ‖g r‖ := (S.realOperator _).le_opNorm _
                        _ ≤ M' * (M_G + 1) := mul_le_mul (hS_bd _ htdr_T)
                            ((hG_bd u hu r hr_T).trans (le_add_of_nonneg_right zero_le_one))
                            (norm_nonneg _) hM'_pos.le
                  _ = (t.1 - δ) * (M' * (M_G + 1)) := by
                      rw [setIntegral_const, Real.volume_real_Ioc_of_le htd_nn, sub_zero,
                        smul_eq_mul]
                  _ ≤ T * (M' * (M_G + 1)) := by
                      gcongr; exact (sub_le_self t.1 hδ_pos.le).trans t.2.2
                  _ = T * M' * (M_G + 1) := by ring
              calc ‖z_u‖ ≤ ‖S.realOperator (t.1 - δ) x₀‖ +
                      ‖∫ r in Ioc 0 (t.1 - δ), S.realOperator (t.1 - δ - r) (g r)‖ :=
                    norm_add_le _ _
                _ ≤ M' * ‖x₀‖ + T * M' * (M_G + 1) := add_le_add hS_td hint_bd
                _ ≤ R₀ := by dsimp only [R₀]; linarith
            have hSδ_mem : S.realOperator δ z_u ∈ K_δ :=
              hKδ_sub ⟨z_u, by simpa [mem_closedBall, dist_zero_right] using hz_norm, rfl⟩
            have hcover_mem := hF_cover hSδ_mem
            rw [mem_iUnion₂] at hcover_mem
            rcases hcover_mem with ⟨y_ctr, hy_ctr, hdist_ctr⟩
            have hΦ_diff : Φ u t - S.realOperator δ z_u =
                ∫ r in Ioc (t.1 - δ) t.1, S.realOperator (t.1 - r) (g r) := by
              rw [pazyFixedPointMap_apply]
              have hS_sem : S.realOperator δ (S.realOperator (t.1 - δ) x₀) =
                  S.realOperator t.1 x₀ := by
                rw [← S.realOperator_add_apply δ (t.1 - δ) hδ_pos.le htd_nn x₀, add_sub_cancel]
              have hS_push : S.realOperator δ (∫ r in Ioc 0 (t.1 - δ),
                  S.realOperator (t.1 - δ - r) (g r)) =
                  ∫ r in Ioc 0 (t.1 - δ), S.realOperator (t.1 - r) (g r) := by
                have hi : IntervalIntegrable (fun r ↦ S.realOperator (t.1 - δ - r) (g r))
                    volume 0 (t.1 - δ) :=
                  (intervalIntegrable_iff_integrableOn_Ioc_of_le htd_nn).mpr hint_head
                rw [← intervalIntegral.integral_of_le htd_nn,
                  ← (S.realOperator δ).intervalIntegral_comp_comm hi,
                  ← intervalIntegral.integral_of_le htd_nn]
                refine intervalIntegral.integral_congr fun r hr ↦ ?_
                have hr' : r ∈ Icc 0 (t.1 - δ) := uIcc_of_le htd_nn ▸ hr
                rw [← S.realOperator_add_apply δ (t.1 - δ - r) hδ_pos.le (sub_nonneg.mpr hr'.2)]
                congr 2; ring
              have hsplit_t : ∫ r in Ioc 0 t.1, S.realOperator (t.1 - r) (g r) =
                  (∫ r in Ioc 0 (t.1 - δ), S.realOperator (t.1 - r) (g r)) +
                    ∫ r in Ioc (t.1 - δ) t.1, S.realOperator (t.1 - r) (g r) := by
                rw [← intervalIntegral.integral_of_le ht_pos.le,
                  ← intervalIntegral.integral_of_le htd_nn,
                  ← intervalIntegral.integral_of_le (sub_le_self t.1 hδ_pos.le)]
                exact (intervalIntegral.integral_add_adjacent_intervals
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le htd_nn).mpr
                    (hint_full.mono_set (Ioc_subset_Ioc_right (sub_le_self t.1 hδ_pos.le))))
                  ((intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_le_self t.1 hδ_pos.le)).mpr
                    (hint_full.mono_set (Ioc_subset_Ioc_left htd_nn)))).symm
              calc Φ u t - S.realOperator δ z_u
                  = (S.realOperator t.1 x₀ + ∫ r in Ioc 0 t.1, S.realOperator (t.1 - r) (g r)) -
                      (S.realOperator δ (S.realOperator (t.1 - δ) x₀) +
                        S.realOperator δ (∫ r in Ioc 0 (t.1 - δ),
                          S.realOperator (t.1 - δ - r) (g r))) := by
                      simp [Φ, pazyFixedPointMap_apply, z_u, map_add, g]
                _ = ∫ r in Ioc (t.1 - δ) t.1, S.realOperator (t.1 - r) (g r) := by
                      rw [hS_sem, hS_push, hsplit_t]; abel
            have htail_norm : ‖Φ u t - S.realOperator δ z_u‖ < ε / 2 := by
              rw [hΦ_diff]
              have hc : ContinuousOn (fun r ↦ S.realOperator (t.1 - r) (g r)) (Icc (t.1 - δ) t.1) :=
                S.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
                  (hg_cont.mono (Icc_subset_Icc htd_nn t.2.2))
              calc ‖∫ r in Ioc (t.1 - δ) t.1, S.realOperator (t.1 - r) (g r)‖
                  ≤ ∫ r in Ioc (t.1 - δ) t.1, ‖S.realOperator (t.1 - r) (g r)‖ :=
                    norm_integral_le_integral_norm _
                _ ≤ ∫ _ in Ioc (t.1 - δ) t.1, M' * (M_G + 1) := by
                    refine setIntegral_mono_on
                      ((hc.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
                      ((continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self)
                      measurableSet_Ioc fun r hr ↦ ?_
                    have hr_T : r ∈ Icc 0 T := ⟨htd_nn.trans hr.1.le, hr.2.trans t.2.2⟩
                    have htr_T : t.1 - r ∈ Icc 0 T :=
                      ⟨sub_nonneg.mpr hr.2, (sub_le_self t.1 (htd_nn.trans hr.1.le)).trans t.2.2⟩
                    calc ‖S.realOperator (t.1 - r) (g r)‖
                        ≤ ‖S.realOperator (t.1 - r)‖ * ‖g r‖ := (S.realOperator _).le_opNorm _
                      _ ≤ M' * (M_G + 1) := mul_le_mul (hS_bd _ htr_T)
                          ((hG_bd u hu r hr_T).trans (le_add_of_nonneg_right zero_le_one))
                          (norm_nonneg _) hM'_pos.le
                _ = δ * (M' * (M_G + 1)) := by
                    rw [setIntegral_const, Real.volume_real_Ioc_of_le (sub_le_self t.1 hδ_pos.le),
                      smul_eq_mul]
                    congr 1; ring
                _ ≤ (ε / (4 * M' * (M_G + 1))) * (M' * (M_G + 1)) := by
                    gcongr; exact min_le_right _ _
                _ = ε / 4 := by field_simp
                _ < ε / 2 := by linarith
            rw [mem_iUnion₂]
            refine ⟨y_ctr, hy_ctr, ?_⟩
            rw [mem_ball]
            calc dist (Φ u t) y_ctr
                ≤ dist (Φ u t) (S.realOperator δ z_u) + dist (S.realOperator δ z_u) y_ctr :=
                  dist_triangle _ _ _
              _ < ε / 2 + ε / 2 := by
                  rw [dist_eq_norm]
                  exact add_lt_add htail_norm (mem_ball.mp hdist_ctr)
              _ = ε := add_halves ε
          exact ⟨closure {y : X | ∃ u ∈ Cset, Φ u t = y},
            (hTB.closure).isCompact_of_isClosed isClosed_closure,
            fun u ↦ subset_closure ⟨u.1, u.2, rfl⟩⟩
      have himg : Φ '' Cset = range (fun u : Cset ↦ Φ u.1) := by
        ext y; simp
      rw [himg]
      exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous hEqui hPtCompact
    obtain ⟨u_fix, -, hu_fix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
      hC_closed hC_conv hC_ne hΦ_cont hMaps hΦ_compact
    let x_sol : ℝ → X := fun t ↦ u_fix (projIcc 0 T hT_pos.le t)
    have hx_cont : ContinuousOn x_sol (Icc 0 T) :=
      (u_fix.continuous.comp continuous_projIcc).continuousOn
    have hGx_cont : ContinuousOn (fun s ↦ G s (x_sol s)) (Icc 0 T) :=
      hG.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, trivial⟩
    refine ⟨x_sol, SemilinearEvolution.isSemilinearMildSolution_of_continuousOn
      hx_cont hGx_cont fun t ht ↦ ?_⟩
    have hproj_t : projIcc 0 T hT_pos.le t = ⟨t, ht⟩ := projIcc_of_mem hT_pos.le ht
    rw [S.duhamel_apply]
    change u_fix (projIcc 0 T hT_pos.le t) = S.realOperator t x₀ +
      ∫ s in Ioc 0 t, S.realOperator (t - s) (G s (u_fix (projIcc 0 T hT_pos.le s)))
    rw [hproj_t]
    have hfix_t := congrArg (fun f : C(Set.Icc (0 : ℝ) T, X) ↦ f ⟨t, ht⟩) hu_fix
    exact hfix_t.symm

/-- Global mild existence on `[0, ∞)` for compact semigroups: if `S` is an immediately compact
$C_0$-semigroup on a real Banach space `X`, `G : ℝ → X → X` is continuous on `[0, ∞) × X`, and on
every finite interval `[0, T]` (`0 ≤ T`) `G` satisfies a linear growth bound
`‖G t x‖ ≤ K₀ T + K₁ T * ‖x‖`, then for every `x₀ : X` there exists a global mild solution
`x : ℝ → X` on `[0, ∞)`. -/
theorem exists_semilinearMildSolution_of_isImmediatelyCompact [CompleteSpace X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hcomp : S.IsImmediatelyCompact)
    {G : ℝ → X → X}
    (hG : ContinuousOn (fun p : ℝ × X ↦ G p.1 p.2) (Ici 0 ×ˢ univ))
    (hlin : ∀ T : ℝ, 0 ≤ T → ∃ K₀ K₁ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧
      ∀ t ∈ Icc 0 T, ∀ x : X, ‖G t x‖ ≤ K₀ + K₁ * ‖x‖)
    (x₀ : X) :
    ∃ x : ℝ → X, IsSemilinearMildSolution S G x₀ x := by
  have step : ∀ (n : ℕ) (y : X), ∃ z : ℝ → X,
      SemilinearEvolution.IsSemilinearMildSolution S (fun s v ↦ G ((n : ℝ) + s) v) 1 y z := by
    intro n y
    obtain ⟨K₀, K₁, hK₀, hK₁, hbd⟩ := hlin ((n : ℝ) + 1) (by positivity)
    have hG_shift : ContinuousOn (fun p : ℝ × X ↦ G ((n : ℝ) + p.1) p.2) (Icc 0 1 ×ˢ univ) := by
      refine hG.comp ((continuousOn_const.add continuous_fst.continuousOn).prodMk
        continuous_snd.continuousOn) ?_
      intro p hp
      have hp0 : 0 ≤ p.1 := hp.1.1
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact ⟨add_nonneg hn0 hp0, trivial⟩
    exact exists_semilinearMildSolutionOn_of_isImmediatelyCompact S hcomp zero_le_one hG_shift
      hK₀ hK₁ (fun s hs v ↦ hbd ((n : ℝ) + s)
        ⟨add_nonneg (Nat.cast_nonneg n) hs.1, by linarith [hs.2]⟩ v) y
  let buildStep (n : ℕ)
      (prev : {x : ℝ → X // SemilinearEvolution.IsSemilinearMildSolution S G n x₀ x}) :
      {x : ℝ → X // SemilinearEvolution.IsSemilinearMildSolution S G (n + 1 : ℕ) x₀ x} :=
    let z := (step n (prev.1 n)).choose
    have hz : SemilinearEvolution.IsSemilinearMildSolution S (fun s v ↦ G ((n : ℝ) + s) v)
        1 (prev.1 n) z := (step n (prev.1 n)).choose_spec
    have hG_prev : ContinuousOn (fun s ↦ G s (prev.1 s)) (Icc 0 (n : ℝ)) := by
      refine hG.comp (continuousOn_id.prodMk prev.2.continuousOn) ?_
      intro s hs; exact ⟨hs.1, trivial⟩
    have hG_z : ContinuousOn (fun s ↦ G ((n : ℝ) + s) (z s)) (Icc 0 1) := by
      refine hG.comp ((continuousOn_const.add continuousOn_id).prodMk hz.continuousOn) ?_
      intro s hs
      exact ⟨add_nonneg (Nat.cast_nonneg n) hs.1, trivial⟩
    have hglued := semilinearMildSolutionOn_glue (Nat.cast_nonneg n) zero_le_one
      prev.2 hz hG_prev hG_z
    ⟨fun t ↦ if t ≤ (n : ℝ) then prev.1 t else z (t - (n : ℝ)),
      by simpa [Nat.cast_add, Nat.cast_one] using hglued⟩
  let build0 :
      {x : ℝ → X // SemilinearEvolution.IsSemilinearMildSolution S G (0 : ℕ) x₀ x} :=
    ⟨fun _ ↦ x₀, SemilinearEvolution.isSemilinearMildSolution_of_continuousOn continuousOn_const
      (hG.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs.1, trivial⟩)
      fun t ht ↦ by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        rw [ht0, S.duhamel_zero_right]⟩
  let build :
      ∀ n : ℕ, {x : ℝ → X // SemilinearEvolution.IsSemilinearMildSolution S G n x₀ x} :=
    Nat.rec build0 buildStep
  have build_succ (k : ℕ) (t : ℝ) (ht : t ≤ (k : ℝ)) :
      (build (k + 1)).1 t = (build k).1 t := by
    change (if t ≤ (k : ℝ) then (build k).1 t else _) = (build k).1 t
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
  have build_agree :
      ∀ (n m : ℕ), n ≤ m → ∀ t : ℝ, t ≤ (n : ℝ) → (build m).1 t = (build n).1 t := by
    intro n m hnm
    induction hnm with
    | refl => intro t _; rfl
    | @step k hk ih =>
        intro t ht
        have hle : t ≤ (k : ℝ) := ht.trans (Nat.cast_le.mpr hk)
        rw [build_succ k t hle]
        exact ih t ht
  let x : ℝ → X := fun t ↦ (build (Nat.floor (max t 0) + 1)).1 t
  have hx_eq : ∀ (N : ℕ) (t : ℝ), t ≤ (N : ℝ) → x t = (build N).1 t := by
    intro N t htN
    let M : ℕ := Nat.floor (max t 0) + 1
    rcases le_total M N with hMN | hNM
    · refine (build_agree M N hMN t ?_).symm
      have hlt : max t 0 < ((Nat.floor (max t 0) + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max t 0)
      exact (le_max_left t 0).trans hlt.le
    · exact build_agree N M hNM t htN
  have hx_cont : ContinuousOn x (Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    rintro ⟨t, ht⟩
    let N : ℕ := Nat.floor t + 2
    have htN : t < (N : ℝ) := by
      have := Nat.lt_floor_add_one t
      dsimp only [N]; push_cast; linarith
    have hcont_at : ContinuousWithinAt (build N).1 (Ici 0) t := by
      have hc : ContinuousWithinAt (build N).1 (Icc 0 (N : ℝ)) t :=
        (build N).2.continuousOn t ⟨ht, htN.le⟩
      have hsub : Icc 0 (N : ℝ) ∈ 𝓝[Ici (0 : ℝ)] t :=
        mem_nhdsWithin.mpr ⟨Iio (N : ℝ), isOpen_Iio, htN, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
      exact hc.mono_of_mem_nhdsWithin hsub
    have hev : (fun s ↦ x s) =ᶠ[𝓝[Ici (0 : ℝ)] t] (build N).1 := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Iio_mem_nhds htN] with s (hs : s < (N : ℝ))
      exact hx_eq N s hs.le
    have hxt : x t = (build N).1 t := hx_eq N t htN.le
    have hx_within : ContinuousWithinAt x (Ici 0) t :=
      hcont_at.congr_of_eventuallyEq hev hxt
    exact (continuousWithinAt_iff_continuousAt_domRestrict x _).mp hx_within
  refine ⟨x, isSemilinearMildSolution_of_continuousOn hx_cont
    (hG.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, trivial⟩) fun t ht ↦ ?_⟩
  let N : ℕ := Nat.floor t + 1
  have htN : t ≤ (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one t).le
  have hbuild := (build N).2.eq_duhamel ⟨ht, htN⟩
  have hx_t : x t = (build N).1 t := hx_eq N t htN
  rw [hx_t, hbuild, S.duhamel_apply, S.duhamel_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [hx_eq N s (hs.2.trans htN)]

end PazyExistence


end Papers.arxiv_2408_10378
