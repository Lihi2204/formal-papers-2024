module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Michel Théra, "Explicit
   Convergence Rate of The Proximal Point Algorithm under R-Continuity", arXiv:2408.09139v1,
   https://arxiv.org/abs/2408.09139v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.Basic
public import PaperLib.Optimization.MonotoneOperator.PairMonotonicity.RContinuity

/-!
# Regularity, Excess, and Monotonicity Definitions for Set-Valued Mappings

Foundational definitions from Sections 1 and 2 of Ba Khiet Le and Michel Théra,
*Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity*
(`arXiv:2408.09139v1`), formulated on canonical `Mathlib` and `PaperLib.Optimization` carriers
(`MonotoneOperator.effectiveDomain`, `MonotoneOperator.operatorRange`, `MonotoneOperator.graph`,
`MonotoneOperator.zeroSet`, `MonotoneOperator.opInv`, `MonotoneOperator.IsRContinuousAt`,
`MonotoneOperator.IsSeqClosedGraphAt`, and `Metric.infEDist`/`Metric.infDist`):

1. **Set excess**: `excess C D` in `ℝ≥0∞` via `⨆ x ∈ C, Metric.infEDist x D`, together with its
   empty-set conventions and bridge between ball-inclusion and excess bounds for $R$-continuity.
2. **$R$-Lipschitz and domain-wide $R$-continuity notions**: `IsRLipschitzAt`,
   `IsGloballyRLipschitzAt`, `IsRContinuous`, `IsRLipschitz`, and `IsGloballyRLipschitz`.
3. **Metric regularity, calmness, and metric subregularity**: `IsMetricallyRegularAt`,
   `IsGloballyMetricallyRegular`, `IsCalmAt`, and `IsMetricallySubregularAt`.
4. **Closed graphs, $\gamma$-coercivity, and Banach-space pair monotonicity**: `HasClosedGraph`,
   `HasClosedGraphAtZero`, `IsSetCoercive`, and `IsBanachSetPairMonotone`.

## Main declarations

- `Papers.arxiv_2408_09139.excess`, `Papers.arxiv_2408_09139.excess_def`,
  `Papers.arxiv_2408_09139.excess_empty_left`,
  `Papers.arxiv_2408_09139.excess_empty_right_of_nonempty`,
  `Papers.arxiv_2408_09139.excess_le_ofReal_iff`,
  `Papers.arxiv_2408_09139.IsRContinuousAt.excess_bound`,
  `Papers.arxiv_2408_09139.isRContinuousAt_iff_excess_of_isClosed`
- `Papers.arxiv_2408_09139.IsRLipschitzAt`,
  `Papers.arxiv_2408_09139.IsRLipschitzAt.isRContinuousAt`,
  `Papers.arxiv_2408_09139.IsGloballyRLipschitzAt`,
  `Papers.arxiv_2408_09139.IsGloballyRLipschitzAt.isRLipschitzAt`,
  `Papers.arxiv_2408_09139.IsGloballyRLipschitzAt.isGloballyRContinuousAt`,
  `Papers.arxiv_2408_09139.IsRContinuous`, `Papers.arxiv_2408_09139.IsRLipschitz`,
  `Papers.arxiv_2408_09139.IsGloballyRLipschitz`
- `Papers.arxiv_2408_09139.IsMetricallyRegularAt`,
  `Papers.arxiv_2408_09139.IsGloballyMetricallyRegular`,
  `Papers.arxiv_2408_09139.IsCalmAt`, `Papers.arxiv_2408_09139.isCalmAt_iff_excess`,
  `Papers.arxiv_2408_09139.IsMetricallySubregularAt`
- `Papers.arxiv_2408_09139.HasClosedGraph`, `Papers.arxiv_2408_09139.HasClosedGraphAtZero`,
  `Papers.arxiv_2408_09139.hasClosedGraphAtZero_iff_isSeqClosedGraphAt`,
  `Papers.arxiv_2408_09139.IsSetCoercive`, `Papers.arxiv_2408_09139.IsBanachSetPairMonotone`

## Source correspondence

- `LT.tex`, Section 1 (Equations (2)–(7), (9)): `excess`, `excess_le_ofReal_iff`,
  `isRContinuousAt_iff_excess_of_isClosed`, `IsMetricallyRegularAt`,
  `IsGloballyMetricallyRegular`, `IsCalmAt`, `isCalmAt_iff_excess`,
  `IsMetricallySubregularAt`.
- `LT.tex`, Section 2 (Definitions 1–4, Equations (12)–(13)): `IsRLipschitzAt`,
  `IsGloballyRLipschitzAt`, `IsRContinuous`, `IsRLipschitz`, `IsGloballyRLipschitz`,
  `HasClosedGraph`, `HasClosedGraphAtZero`, `IsSetCoercive`, `IsBanachSetPairMonotone`.
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2408_09139

open MonotoneOperator
open PaperLib.MonotoneOperator

section Excess

variable {X : Type*} [PseudoEMetricSpace X]

/-- The extended-real excess $\mathrm{ex}(C, D) = \sup_{x \in C} \mathrm{infEDist}(x, D)$ of a set
`C` over a set `D` in an extended pseudometric space, satisfying `excess ∅ D = 0` and
`excess C ∅ = ⊤` for nonempty `C`. -/
@[expose] noncomputable def excess (C D : Set X) : ℝ≥0∞ :=
  ⨆ x ∈ C, Metric.infEDist x D

/-- Definitional unfolding of `excess`. -/
theorem excess_def (C D : Set X) :
    excess C D = ⨆ x ∈ C, Metric.infEDist x D := rfl

/-- The excess of the empty set over any set `D` is `0`. -/
@[simp, grind =]
theorem excess_empty_left (D : Set X) : excess (∅ : Set X) D = 0 := by
  simp [excess_def]

/-- The excess of any nonempty set `C` over the empty set is `⊤`. -/
@[simp, grind =]
theorem excess_empty_right_of_nonempty {C : Set X} (hC : C.Nonempty) :
    excess C (∅ : Set X) = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hC
  apply top_unique
  calc (⊤ : ℝ≥0∞) = Metric.infEDist x₀ (∅ : Set X) := (Metric.infEDist_empty).symm
    _ ≤ ⨆ x ∈ C, Metric.infEDist x (∅ : Set X) :=
      le_iSup₂ (f := fun x (_ : x ∈ C) ↦ Metric.infEDist x (∅ : Set X)) x₀ hx₀

/-- For a nonempty set `D` in a pseudometric space and `0 ≤ r`, `excess C D ≤ ENNReal.ofReal r`
holds if and only if every `x ∈ C` has `Metric.infDist x D ≤ r`. -/
theorem excess_le_ofReal_iff {Y : Type*} [PseudoMetricSpace Y] {C D : Set Y}
    (hD : D.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    excess C D ≤ ENNReal.ofReal r ↔ ∀ x ∈ C, Metric.infDist x D ≤ r := by
  simp only [excess_def, iSup_le_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hle := h x hx
    have hfin : Metric.infEDist x D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
    simpa [Metric.infDist] using (ENNReal.le_ofReal_iff_toReal_le hfin hr).mp hle
  · have hfin : Metric.infEDist x D ≠ ⊤ := by
      obtain ⟨y₀, hy₀⟩ := hD
      exact ne_top_of_le_ne_top (edist_ne_top x y₀) (Metric.infEDist_le_edist_of_mem hy₀)
    exact (ENNReal.le_ofReal_iff_toReal_le hfin hr).mpr (by simpa [Metric.infDist] using h x hx)

end Excess

section RContinuityAndRLipschitz

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- Forward implication from ball-inclusion $R$-continuity (`MonotoneOperator.IsRContinuousAt`)
to the excess inequality $\mathrm{ex}(A(x), A(x_0)) \le \rho(\|x - x_0\|)$ (Equation (3)). -/
theorem IsRContinuousAt.excess_bound {A : X → Set Y} {x₀ : X} (h : IsRContinuousAt A x₀) :
    x₀ ∈ effectiveDomain A ∧
      ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
        MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
        ∀ x ∈ Metric.closedBall x₀ σ,
          excess (A x) (A x₀) ≤ ENNReal.ofReal (ρ ‖x - x₀‖) := by
  rcases h with ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hbound⟩
  refine ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, fun x hx ↦ ?_⟩
  have hρ_nn : 0 ≤ ρ ‖x - x₀‖ := by
    rw [← h0]; exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
  rw [excess_le_ofReal_iff hdom hρ_nn]
  intro y hy
  obtain ⟨y₀, hy₀, hle⟩ := hbound x hx y hy
  exact (Metric.infDist_le_dist_of_mem hy₀).trans (by simpa [dist_eq_norm] using hle)

/-- Equivalence between ball-inclusion $R$-continuity (`MonotoneOperator.IsRContinuousAt`) and
the excess inequality $\mathrm{ex}(A(x), A(x_0)) \le \rho(\|x - x_0\|)$ when `A x₀` is closed
(Equation (3)). -/
theorem isRContinuousAt_iff_excess_of_isClosed {A : X → Set Y} {x₀ : X}
    (hclosed : IsClosed (A x₀)) :
    IsRContinuousAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∃ σ > (0 : ℝ), ∃ ρ : ℝ → ℝ,
          MonotoneOn ρ (Ici 0) ∧ ρ 0 = 0 ∧ Tendsto ρ (𝓝[>] 0) (𝓝 0) ∧
          ∀ x ∈ Metric.closedBall x₀ σ,
            excess (A x) (A x₀) ≤ ENNReal.ofReal (ρ ‖x - x₀‖) := by
  refine ⟨IsRContinuousAt.excess_bound, ?_⟩
  rintro ⟨hdom, σ, hσ, ρ, hmono, h0, hlim, hex⟩
  refine ⟨hdom, σ, hσ, fun r ↦ 2 * ρ r,
    fun r₁ hr₁ r₂ hr₂ hle ↦ mul_le_mul_of_nonneg_left (hmono hr₁ hr₂ hle) zero_le_two,
    by simp [h0], by simpa using hlim.const_mul 2, fun x hx y hy ↦ ?_⟩
  have hρ_nn : 0 ≤ ρ ‖x - x₀‖ := by
    rw [← h0]; exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (norm_nonneg _)) (norm_nonneg _)
  have hdist : Metric.infDist y (A x₀) ≤ ρ ‖x - x₀‖ :=
    ((excess_le_ofReal_iff hdom hρ_nn).mp (hex x hx)) y hy
  rcases eq_or_lt_of_le hρ_nn with hzero | hpos
  · have hdist_eq0 : Metric.infDist y (A x₀) = 0 :=
      le_antisymm (hzero ▸ hdist) Metric.infDist_nonneg
    have hy_mem : y ∈ A x₀ := (hclosed.mem_iff_infDist_zero hdom).mpr hdist_eq0
    exact ⟨y, hy_mem, by simp [← hzero]⟩
  · have hlt : Metric.infDist y (A x₀) < 2 * ρ ‖x - x₀‖ := by linarith
    obtain ⟨y₀, hy₀, hlt_d⟩ := (Metric.infDist_lt_iff hdom).mp hlt
    exact ⟨y₀, hy₀, by simpa [dist_eq_norm] using hlt_d.le⟩

/-- A set-valued mapping `A : X → Set Y` is *$R$-Lipschitz continuous at `x₀`* with modulus `L > 0`
and radius `σ > 0` if `x₀ ∈ effectiveDomain A` and for every `x ∈ closedBall x₀ σ` and `y ∈ A x`,
there exists `y₀ ∈ A x₀` with `‖y - y₀‖ ≤ L * ‖x - x₀‖`. -/
@[expose] def IsRLipschitzAt (A : X → Set Y) (x₀ : X) : Prop :=
  x₀ ∈ effectiveDomain A ∧
    ∃ σ > (0 : ℝ), ∃ L > (0 : ℝ),
      ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖

/-- Definitional unfolding of `IsRLipschitzAt`. -/
theorem isRLipschitzAt_def (A : X → Set Y) (x₀ : X) :
    IsRLipschitzAt A x₀ =
      (x₀ ∈ effectiveDomain A ∧
        ∃ σ > (0 : ℝ), ∃ L > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖) := rfl

/-- Characterization of `IsRLipschitzAt`. -/
@[simp, grind =]
theorem isRLipschitzAt_iff {A : X → Set Y} {x₀ : X} :
    IsRLipschitzAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∃ σ > (0 : ℝ), ∃ L > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ :=
  Iff.rfl

/-- Every $R$-Lipschitz continuous operator at `x₀` is $R$-continuous at `x₀`. -/
theorem IsRLipschitzAt.isRContinuousAt {A : X → Set Y} {x₀ : X} (h : IsRLipschitzAt A x₀) :
    IsRContinuousAt A x₀ := by
  rcases h with ⟨hdom, σ, hσ, L, hL, hbound⟩
  refine ⟨hdom, σ, hσ, fun r ↦ L * r, ?_, by simp, ?_, hbound⟩
  · intro r₁ _ r₂ _ hle; exact mul_le_mul_of_nonneg_left hle hL.le
  · have hcont : Continuous (fun r : ℝ ↦ L * r) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A set-valued mapping `A : X → Set Y` is *globally $R$-Lipschitz continuous at `x₀`* if
`x₀ ∈ effectiveDomain A` and there exists `L > 0` such that for all `x : X` and `y ∈ A x`,
there exists `y₀ ∈ A x₀` with `‖y - y₀‖ ≤ L * ‖x - x₀‖`. -/
@[expose] def IsGloballyRLipschitzAt (A : X → Set Y) (x₀ : X) : Prop :=
  x₀ ∈ effectiveDomain A ∧
    ∃ L > (0 : ℝ), ∀ x : X, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖

/-- Definitional unfolding of `IsGloballyRLipschitzAt`. -/
theorem isGloballyRLipschitzAt_def (A : X → Set Y) (x₀ : X) :
    IsGloballyRLipschitzAt A x₀ =
      (x₀ ∈ effectiveDomain A ∧
        ∃ L > (0 : ℝ), ∀ x : X, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖) := rfl

/-- Characterization of `IsGloballyRLipschitzAt`. -/
@[simp, grind =]
theorem isGloballyRLipschitzAt_iff {A : X → Set Y} {x₀ : X} :
    IsGloballyRLipschitzAt A x₀ ↔
      x₀ ∈ effectiveDomain A ∧
        ∃ L > (0 : ℝ), ∀ x : X, ∀ y ∈ A x, ∃ y₀ ∈ A x₀, ‖y - y₀‖ ≤ L * ‖x - x₀‖ :=
  Iff.rfl

/-- Every globally $R$-Lipschitz continuous operator at `x₀` is $R$-Lipschitz continuous at `x₀`. -/
theorem IsGloballyRLipschitzAt.isRLipschitzAt {A : X → Set Y} {x₀ : X}
    (h : IsGloballyRLipschitzAt A x₀) : IsRLipschitzAt A x₀ := by
  rcases h with ⟨hdom, L, hL, hbound⟩
  exact ⟨hdom, 1, zero_lt_one, L, hL, fun x _ y hy ↦ hbound x y hy⟩

/-- Every globally $R$-Lipschitz continuous operator at `x₀` is globally $R$-continuous at `x₀`. -/
theorem IsGloballyRLipschitzAt.isGloballyRContinuousAt {A : X → Set Y} {x₀ : X}
    (h : IsGloballyRLipschitzAt A x₀) : IsGloballyRContinuousAt A x₀ := by
  rcases h with ⟨hdom, L, hL, hbound⟩
  refine ⟨hdom, fun r ↦ L * r, ?_, by simp, ?_, hbound⟩
  · intro r₁ _ r₂ _ hle; exact mul_le_mul_of_nonneg_left hle hL.le
  · have hcont : Continuous (fun r : ℝ ↦ L * r) := continuous_const.mul continuous_id
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- A set-valued mapping `A : X → Set Y` is *$R$-continuous* if it is $R$-continuous at every point
of its effective domain. -/
@[expose] def IsRContinuous (A : X → Set Y) : Prop :=
  ∀ x₀ ∈ effectiveDomain A, IsRContinuousAt A x₀

/-- Definitional unfolding of `IsRContinuous`. -/
theorem isRContinuous_def (A : X → Set Y) :
    IsRContinuous A = (∀ x₀ ∈ effectiveDomain A, IsRContinuousAt A x₀) := rfl

/-- Characterization of `IsRContinuous`. -/
@[simp, grind =]
theorem isRContinuous_iff {A : X → Set Y} :
    IsRContinuous A ↔ ∀ x₀ ∈ effectiveDomain A, IsRContinuousAt A x₀ := Iff.rfl

/-- A set-valued mapping `A : X → Set Y` is *$R$-Lipschitz continuous* if it is $R$-Lipschitz
continuous at every point of its effective domain. -/
@[expose] def IsRLipschitz (A : X → Set Y) : Prop :=
  ∀ x₀ ∈ effectiveDomain A, IsRLipschitzAt A x₀

/-- Definitional unfolding of `IsRLipschitz`. -/
theorem isRLipschitz_def (A : X → Set Y) :
    IsRLipschitz A = (∀ x₀ ∈ effectiveDomain A, IsRLipschitzAt A x₀) := rfl

/-- Characterization of `IsRLipschitz`. -/
@[simp, grind =]
theorem isRLipschitz_iff {A : X → Set Y} :
    IsRLipschitz A ↔ ∀ x₀ ∈ effectiveDomain A, IsRLipschitzAt A x₀ := Iff.rfl

/-- A set-valued mapping `A : X → Set Y` is *globally $R$-Lipschitz continuous* if it is globally
$R$-Lipschitz continuous at every point of its effective domain. -/
@[expose] def IsGloballyRLipschitz (A : X → Set Y) : Prop :=
  ∀ x₀ ∈ effectiveDomain A, IsGloballyRLipschitzAt A x₀

/-- Definitional unfolding of `IsGloballyRLipschitz`. -/
theorem isGloballyRLipschitz_def (A : X → Set Y) :
    IsGloballyRLipschitz A = (∀ x₀ ∈ effectiveDomain A, IsGloballyRLipschitzAt A x₀) := rfl

/-- Characterization of `IsGloballyRLipschitz`. -/
@[simp, grind =]
theorem isGloballyRLipschitz_iff {A : X → Set Y} :
    IsGloballyRLipschitz A ↔ ∀ x₀ ∈ effectiveDomain A, IsGloballyRLipschitzAt A x₀ := Iff.rfl

end RContinuityAndRLipschitz

section MetricRegularityCalmness

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- `A : X → Set Y` is *metrically regular* near `(x₀, y₀) ∈ graph A` if there exist `κ > 0` and
`δ > 0` such that `Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x)` for
all `x ∈ closedBall x₀ δ` and `y ∈ closedBall y₀ δ` (Equation (5)). -/
@[expose] def IsMetricallyRegularAt (A : X → Set Y) (x₀ : X) (y₀ : Y) : Prop :=
  (x₀, y₀) ∈ graph A ∧
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall x₀ δ, ∀ y ∈ Metric.closedBall y₀ δ,
        Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x)

/-- Definitional unfolding of `IsMetricallyRegularAt`. -/
theorem isMetricallyRegularAt_def (A : X → Set Y) (x₀ : X) (y₀ : Y) :
    IsMetricallyRegularAt A x₀ y₀ =
      ((x₀, y₀) ∈ graph A ∧
        ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ δ, ∀ y ∈ Metric.closedBall y₀ δ,
            Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x)) := rfl

/-- Characterization of `IsMetricallyRegularAt`. -/
@[simp, grind =]
theorem isMetricallyRegularAt_iff {A : X → Set Y} {x₀ : X} {y₀ : Y} :
    IsMetricallyRegularAt A x₀ y₀ ↔
      (x₀, y₀) ∈ graph A ∧
        ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ δ, ∀ y ∈ Metric.closedBall y₀ δ,
            Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x) := Iff.rfl

/-- `A : X → Set Y` is *globally metrically regular* if there exists `κ > 0` such that
`Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x)` for all
`(x, y) : X × Y`. -/
@[expose] def IsGloballyMetricallyRegular (A : X → Set Y) : Prop :=
  ∃ κ > (0 : ℝ), ∀ (x : X) (y : Y),
    Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x)

/-- Definitional unfolding of `IsGloballyMetricallyRegular`. -/
theorem isGloballyMetricallyRegular_def (A : X → Set Y) :
    IsGloballyMetricallyRegular A =
      (∃ κ > (0 : ℝ), ∀ (x : X) (y : Y),
        Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x)) :=
  rfl

/-- Characterization of `IsGloballyMetricallyRegular`. -/
@[simp, grind =]
theorem isGloballyMetricallyRegular_iff {A : X → Set Y} :
    IsGloballyMetricallyRegular A ↔
      ∃ κ > (0 : ℝ), ∀ (x : X) (y : Y),
        Metric.infEDist x (opInv A y) ≤ ENNReal.ofReal κ * Metric.infEDist y (A x) :=
  Iff.rfl

/-- `A : X → Set Y` is *calm* at `(x₀, y₀) ∈ graph A` if there exist `κ > 0`, `ε > 0`, and `σ > 0`
such that for all `x ∈ closedBall x₀ σ` and `y ∈ A x ∩ closedBall y₀ ε`, there exists `y₁ ∈ A x₀`
with `‖y - y₁‖ ≤ κ * ‖x - x₀‖` (Equation (6)). -/
@[expose] def IsCalmAt (A : X → Set Y) (x₀ : X) (y₀ : Y) : Prop :=
  (x₀, y₀) ∈ graph A ∧
    ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ σ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ Metric.closedBall y₀ ε,
        ∃ y₁ ∈ A x₀, ‖y - y₁‖ ≤ κ * ‖x - x₀‖

/-- Definitional unfolding of `IsCalmAt`. -/
theorem isCalmAt_def (A : X → Set Y) (x₀ : X) (y₀ : Y) :
    IsCalmAt A x₀ y₀ =
      ((x₀, y₀) ∈ graph A ∧
        ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ σ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ Metric.closedBall y₀ ε,
            ∃ y₁ ∈ A x₀, ‖y - y₁‖ ≤ κ * ‖x - x₀‖) := rfl

/-- Characterization of `IsCalmAt`. -/
@[simp, grind =]
theorem isCalmAt_iff {A : X → Set Y} {x₀ : X} {y₀ : Y} :
    IsCalmAt A x₀ y₀ ↔
      (x₀, y₀) ∈ graph A ∧
        ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ σ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ σ, ∀ y ∈ A x ∩ Metric.closedBall y₀ ε,
            ∃ y₁ ∈ A x₀, ‖y - y₁‖ ≤ κ * ‖x - x₀‖ := Iff.rfl

/-- `A : X → Set Y` is *metrically subregular* at `(x₀, 0) ∈ graph A` if there exist `κ > 0` and
`δ > 0` such that `Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal κ * Metric.infEDist 0 (A x)` for
all `x ∈ closedBall x₀ δ` (Equation (9)). -/
@[expose] def IsMetricallySubregularAt (A : X → Set Y) (x₀ : X) : Prop :=
  x₀ ∈ zeroSet A ∧
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Metric.closedBall x₀ δ,
        Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal κ * Metric.infEDist 0 (A x)

/-- Definitional unfolding of `IsMetricallySubregularAt`. -/
theorem isMetricallySubregularAt_def (A : X → Set Y) (x₀ : X) :
    IsMetricallySubregularAt A x₀ =
      (x₀ ∈ zeroSet A ∧
        ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ δ,
            Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal κ * Metric.infEDist 0 (A x)) :=
  rfl

/-- Characterization of `IsMetricallySubregularAt`. -/
@[simp, grind =]
theorem isMetricallySubregularAt_iff {A : X → Set Y} {x₀ : X} :
    IsMetricallySubregularAt A x₀ ↔
      x₀ ∈ zeroSet A ∧
        ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ δ,
            Metric.infEDist x (zeroSet A) ≤ ENNReal.ofReal κ * Metric.infEDist 0 (A x) :=
  Iff.rfl

end MetricRegularityCalmness

section CalmExcess

/-- Excess characterization of calmness (Equation (7)). -/
theorem isCalmAt_iff_excess {X Y : Type*} [NormedAddCommGroup X] [SeminormedAddCommGroup Y]
    {A : X → Set Y} {x₀ : X} {y₀ : Y} :
    IsCalmAt A x₀ y₀ ↔
      (x₀, y₀) ∈ graph A ∧
        ∃ κ > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ σ > (0 : ℝ),
          ∀ x ∈ Metric.closedBall x₀ σ,
            excess (A x ∩ Metric.closedBall y₀ ε) (A x₀) ≤ ENNReal.ofReal (κ * ‖x - x₀‖) := by
  constructor
  · rintro ⟨hgr, κ, hκ, ε, hε, σ, hσ, hbound⟩
    refine ⟨hgr, κ, hκ, ε, hε, σ, hσ, fun x hx ↦ ?_⟩
    have hnn : 0 ≤ κ * ‖x - x₀‖ := mul_nonneg hκ.le (norm_nonneg _)
    rw [excess_le_ofReal_iff ⟨y₀, hgr⟩ hnn]
    intro y hy
    obtain ⟨y₁, hy₁, hle⟩ := hbound x hx y hy
    exact (Metric.infDist_le_dist_of_mem hy₁).trans (by simpa [dist_eq_norm] using hle)
  · rintro ⟨hgr, κ, hκ, ε, hε, σ, hσ, hex⟩
    refine ⟨hgr, 2 * κ, by linarith, ε, hε, σ, hσ, fun x hx y hy ↦ ?_⟩
    have hnn : 0 ≤ κ * ‖x - x₀‖ := mul_nonneg hκ.le (norm_nonneg _)
    have hdist : Metric.infDist y (A x₀) ≤ κ * ‖x - x₀‖ :=
      ((excess_le_ofReal_iff ⟨y₀, hgr⟩ hnn).mp (hex x hx)) y hy
    rcases eq_or_lt_of_le (norm_nonneg (x - x₀)) with hzero | hpos
    · have hxeq : x = x₀ := sub_eq_zero.mp (norm_eq_zero.mp hzero.symm)
      subst hxeq
      exact ⟨y, hy.1, by simp⟩
    · have hlt : Metric.infDist y (A x₀) < (2 * κ) * ‖x - x₀‖ := by
        have hpos_mul : 0 < κ * ‖x - x₀‖ := mul_pos hκ hpos
        linarith
      obtain ⟨y₁, hy₁, hlt_d⟩ := (Metric.infDist_lt_iff ⟨y₀, hgr⟩).mp hlt
      exact ⟨y₁, hy₁, by simpa [dist_eq_norm] using hlt_d.le⟩

end CalmExcess

section ClosedGraphCoercivePair

variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- A set-valued mapping `A : X → Set Y` has a *sequentially closed graph* if whenever
`y n ∈ A (x n)`, `x n → x`, and `y n → y`, we have `y ∈ A x`. -/
@[expose] def HasClosedGraph (A : X → Set Y) : Prop :=
  ∀ (x : ℕ → X) (y : ℕ → Y) (x₀ : X) (y₀ : Y),
    (∀ n, y n ∈ A (x n)) → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A x₀

/-- Definitional unfolding of `HasClosedGraph`. -/
theorem hasClosedGraph_def (A : X → Set Y) :
    HasClosedGraph A =
      (∀ (x : ℕ → X) (y : ℕ → Y) (x₀ : X) (y₀ : Y),
        (∀ n, y n ∈ A (x n)) → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A x₀) :=
  rfl

/-- Characterization of `HasClosedGraph`. -/
@[simp, grind =]
theorem hasClosedGraph_iff {A : X → Set Y} :
    HasClosedGraph A ↔
      ∀ (x : ℕ → X) (y : ℕ → Y) (x₀ : X) (y₀ : Y),
        (∀ n, y n ∈ A (x n)) → Tendsto x atTop (𝓝 x₀) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A x₀ :=
  Iff.rfl

/-- A set-valued mapping `A : X → Set Y` has a *closed graph at zero* if whenever `y n ∈ A (x n)`,
`x n → 0`, and `y n → y₀`, we have `y₀ ∈ A 0`. -/
@[expose] def HasClosedGraphAtZero (A : X → Set Y) : Prop :=
  ∀ (x : ℕ → X) (y : ℕ → Y) (y₀ : Y),
    (∀ n, y n ∈ A (x n)) → Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A 0

/-- Definitional unfolding of `HasClosedGraphAtZero`. -/
theorem hasClosedGraphAtZero_def (A : X → Set Y) :
    HasClosedGraphAtZero A =
      (∀ (x : ℕ → X) (y : ℕ → Y) (y₀ : Y),
        (∀ n, y n ∈ A (x n)) → Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A 0) :=
  rfl

/-- Characterization of `HasClosedGraphAtZero`. -/
@[simp, grind =]
theorem hasClosedGraphAtZero_iff {A : X → Set Y} :
    HasClosedGraphAtZero A ↔
      ∀ (x : ℕ → X) (y : ℕ → Y) (y₀ : Y),
        (∀ n, y n ∈ A (x n)) → Tendsto x atTop (𝓝 0) → Tendsto y atTop (𝓝 y₀) → y₀ ∈ A 0 :=
  Iff.rfl

/-- Every mapping with a closed graph has a closed graph at zero. -/
theorem HasClosedGraph.hasClosedGraphAtZero {A : X → Set Y} (h : HasClosedGraph A) :
    HasClosedGraphAtZero A :=
  fun x y y₀ hmem hx hy ↦ h x y 0 y₀ hmem hx hy

/-- On `effectiveDomain A`, `HasClosedGraphAtZero A` coincides with
`MonotoneOperator.IsSeqClosedGraphAt A 0`. -/
theorem hasClosedGraphAtZero_iff_isSeqClosedGraphAt {A : X → Set Y}
    (hdom : (0 : X) ∈ effectiveDomain A) :
    HasClosedGraphAtZero A ↔ IsSeqClosedGraphAt A 0 :=
  ⟨fun h ↦ ⟨hdom, h⟩, fun h ↦ h.2⟩

/-- A set-valued mapping `A : X → Set Y` is *`γ`-coercive* (`γ > 0`) if
`γ * ‖x - y‖ ≤ ‖u - v‖` whenever `u ∈ A x` and `v ∈ A y`. -/
@[expose] def IsSetCoercive (γ : ℝ) (A : X → Set Y) : Prop :=
  0 < γ ∧ ∀ ⦃x y : X⦄ ⦃u v : Y⦄, u ∈ A x → v ∈ A y → γ * ‖x - y‖ ≤ ‖u - v‖

/-- Definitional unfolding of `IsSetCoercive`. -/
theorem isSetCoercive_def (γ : ℝ) (A : X → Set Y) :
    IsSetCoercive γ A =
      (0 < γ ∧ ∀ ⦃x y : X⦄ ⦃u v : Y⦄, u ∈ A x → v ∈ A y → γ * ‖x - y‖ ≤ ‖u - v‖) := rfl

/-- Characterization of `IsSetCoercive`. -/
@[simp, grind =]
theorem isSetCoercive_iff {γ : ℝ} {A : X → Set Y} :
    IsSetCoercive γ A ↔
      0 < γ ∧ ∀ ⦃x y : X⦄ ⦃u v : Y⦄, u ∈ A x → v ∈ A y → γ * ‖x - y‖ ≤ ‖u - v‖ := Iff.rfl

omit [SeminormedAddCommGroup X] in
/-- A pair `(B, C)` of set-valued mappings `B, C : X → Set Y` between normed spaces is *monotone*
if `‖x_b - y_b‖ ^ 2 + ‖x_c - y_c‖ ^ 2 ≤ ‖(x_b - y_b) + (x_c - y_c)‖ ^ 2` whenever `x_b ∈ B x`,
`y_b ∈ B y`, `x_c ∈ C x`, and `y_c ∈ C y` (Equation (13)). -/
@[expose] def IsBanachSetPairMonotone (B C : X → Set Y) : Prop :=
  ∀ ⦃x y : X⦄ ⦃xb yb xc yc : Y⦄,
    xb ∈ B x → yb ∈ B y → xc ∈ C x → yc ∈ C y →
      ‖xb - yb‖ ^ 2 + ‖xc - yc‖ ^ 2 ≤ ‖(xb - yb) + (xc - yc)‖ ^ 2

omit [SeminormedAddCommGroup X] in
/-- Definitional unfolding of `IsBanachSetPairMonotone`. -/
theorem isBanachSetPairMonotone_def (B C : X → Set Y) :
    IsBanachSetPairMonotone B C =
      (∀ ⦃x y : X⦄ ⦃xb yb xc yc : Y⦄,
        xb ∈ B x → yb ∈ B y → xc ∈ C x → yc ∈ C y →
          ‖xb - yb‖ ^ 2 + ‖xc - yc‖ ^ 2 ≤ ‖(xb - yb) + (xc - yc)‖ ^ 2) := rfl

omit [SeminormedAddCommGroup X] in
/-- Characterization of `IsBanachSetPairMonotone`. -/
@[simp, grind =]
theorem isBanachSetPairMonotone_iff {B C : X → Set Y} :
    IsBanachSetPairMonotone B C ↔
      ∀ ⦃x y : X⦄ ⦃xb yb xc yc : Y⦄,
        xb ∈ B x → yb ∈ B y → xc ∈ C x → yc ∈ C y →
          ‖xb - yb‖ ^ 2 + ‖xc - yc‖ ^ 2 ≤ ‖(xb - yb) + (xc - yc)‖ ^ 2 := Iff.rfl

end ClosedGraphCoercivePair

end Papers.arxiv_2408_09139
