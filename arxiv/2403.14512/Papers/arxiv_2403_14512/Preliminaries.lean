module

/- Source paper attribution (adapted work):
   Adapted from: Le Van Hien, "Some Results on the Strict Fréchet Differentiability of the Metric
   Projection Operator in Hilbert Spaces", arXiv:2403.14512 (v1),
   https://arxiv.org/abs/2403.14512. Copyright © 2024 Le Van Hien, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preliminaries on Directional, Fréchet, and Strict Fréchet Differentiability

Foundational definitions and calculus rules for Lipschitz continuity, one-sided Gâteaux directional
differentiability (`t → 0⁺`), Fréchet differentiability, strict Fréchet differentiability, and
continuous differentiability on real normed and Banach spaces, together with the mean-value upgrade
from locally Lipschitz Fréchet derivatives to strict Fréchet differentiability.

## Main declarations

* `Papers.arxiv_2403_14512.IsLipschitzOn`: Lipschitz continuity on a subset `Ω`.
* `Papers.arxiv_2403_14512.HasDirDerivAt`, `Papers.arxiv_2403_14512.DirDifferentiableAt`,
  `Papers.arxiv_2403_14512.DirDifferentiableAtPoint`, `Papers.arxiv_2403_14512.DirDifferentiableOn`,
  `Papers.arxiv_2403_14512.dirDeriv`: one-sided Gâteaux directional differentiability (`t → 0⁺`) and
  equivalence with `Optimization.HasRightDirDerivAt`.
* `StrictDifferentiableAt`, `StrictDifferentiableOn`,
  `Papers.arxiv_2403_14512.ContinuouslyDiffAt`, `Papers.arxiv_2403_14512.ContinuouslyDiffOn`,
  `Papers.arxiv_2403_14512.hasStrictFDerivAt_iff_tendsto_quotient`: strict Fréchet and continuous
  differentiability, and implication chain from strict Fréchet to Fréchet to Gâteaux directional
  differentiability.
* `Papers.arxiv_2403_14512.hasStrictFDerivAt_linearComb`,
  `Papers.arxiv_2403_14512.strictDifferentiableAt_linearComb`,
  `Papers.arxiv_2403_14512.continuouslyDiffAt_linearComb`: linear combinations preserve Fréchet,
  strict Fréchet, and continuous differentiability.
* `Papers.arxiv_2403_14512.strictDifferentiableAt_comp`,
  `Papers.arxiv_2403_14512.continuouslyDiffAt_comp`: chain rule for Fréchet, strict Fréchet, and
  continuous differentiability.
* `Papers.arxiv_2403_14512.hasStrictFDerivAt_of_lipschitzOn_fderiv`,
  `Papers.arxiv_2403_14512.strictDifferentiableAt_of_lipschitzOn_fderiv`: strict Fréchet
  differentiability on an open convex set when the Fréchet derivative is Lipschitz continuous.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.14512v1`):

* Section 2, Definition 2.1 (lines 201–204): `IsLipschitzOn`,
  `isLipschitzOn_iff_exists_lipschitzOnWith`.
* Section 2, Definition 2.2 (lines 206–216): `HasDirDerivAt`, `DirDifferentiableAt`,
  `DirDifferentiableAtPoint`, `DirDifferentiableOn`, `dirDeriv`.
* Section 2, Definition 2.3 (lines 217–231): `StrictDifferentiableAt`,
  `StrictDifferentiableOn`, `ContinuouslyDiffAt`, `ContinuouslyDiffOn`,
  `hasStrictFDerivAt_iff_tendsto_quotient`.
* Section 2, Remark 2.4(i) (lines 232–238): `StrictDifferentiableAt.differentiableAt`,
  `HasFDerivAt.hasDirDerivAt`, `DifferentiableAt.dirDifferentiableAtPoint`,
  `DifferentiableAt.dirDeriv_eq_fderiv`.
* Section 2, Proposition `\label{Pro23}` (lines 244–247): `differentiableAt_linearComb`,
  `fderiv_linearComb`, `hasStrictFDerivAt_linearComb`, `strictDifferentiableAt_linearComb`,
  `continuouslyDiffAt_linearComb`.
* Section 2, Proposition `\label{Pro24}` (lines 249–275): `fderiv_comp_of_differentiableAt`,
  `strictDifferentiableAt_comp`, `continuouslyDiffAt_comp`.
* Section 3, Lemma `\label{Pro31}` (lines 321–349):
  `hasStrictFDerivAt_of_lipschitzOn_fderiv`, `strictDifferentiableAt_of_lipschitzOn_fderiv`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2403_14512

/-! ### Lipschitz continuity on subsets -/

section Lipschitz

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- `f : X → Y` is Lipschitz continuous on `Ω` if there exists `L ≥ 0` such that
`‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖` for all `x₁, x₂ ∈ Ω`. -/
def IsLipschitzOn (f : X → Y) (Ω : Set X) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖

/-- Definitional unfolding of `Papers.arxiv_2403_14512.IsLipschitzOn`. -/
theorem isLipschitzOn_def (f : X → Y) (Ω : Set X) :
    IsLipschitzOn f Ω =
      (∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖) := rfl

/-- Characterization of `Papers.arxiv_2403_14512.IsLipschitzOn`. -/
@[simp, grind =]
theorem isLipschitzOn_iff {f : X → Y} {Ω : Set X} :
    IsLipschitzOn f Ω ↔ ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  Iff.rfl

/-- Equivalence between `Papers.arxiv_2403_14512.IsLipschitzOn` and existence of a Mathlib
`LipschitzOnWith` constant. -/
theorem isLipschitzOn_iff_exists_lipschitzOnWith {f : X → Y} {Ω : Set X} :
    IsLipschitzOn f Ω ↔ ∃ L : ℝ≥0, LipschitzOnWith L f Ω := by
  constructor
  · rintro ⟨L, hL0, hL⟩
    refine ⟨⟨L, hL0⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hL x hx y hy
  · rintro ⟨L, hL⟩
    refine ⟨L, L.coe_nonneg, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
    simpa only [dist_eq_norm] using hL.dist_le_mul x₁ hx₁ x₂ hx₂

end Lipschitz

/-! ### Gâteaux directional differentiability (`t → 0⁺`) -/

section Directional

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `f : X → Y` has one-sided Gâteaux directional derivative `f'` at `x` along direction `w` if
`t⁻¹ • (f (x + t • w) - f x) → f'` as `t → 0⁺`. -/
def HasDirDerivAt (f : X → Y) (f' : Y) (x w : X) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 f')

/-- `f : X → Y` is Gâteaux directionally differentiable at `x` along direction `w`. -/
def DirDifferentiableAt (f : X → Y) (x w : X) : Prop :=
  ∃ f' : Y, HasDirDerivAt f f' x w

/-- `f : X → Y` is Gâteaux directionally differentiable at `x` along every nonzero direction. -/
def DirDifferentiableAtPoint (f : X → Y) (x : X) : Prop :=
  ∀ w : X, w ≠ 0 → DirDifferentiableAt f x w

/-- `f : X → Y` is Gâteaux directionally differentiable on a set `A`. -/
def DirDifferentiableOn (f : X → Y) (A : Set X) : Prop :=
  ∀ x ∈ A, DirDifferentiableAtPoint f x

/-- Selected one-sided Gâteaux directional derivative of `f` at `x` along `w`, defaulting to `0`
when the directional limit does not exist. -/
noncomputable def dirDeriv (f : X → Y) (x w : X) : Y := by
  classical exact if h : DirDifferentiableAt f x w then h.choose else 0

/-- Definitional unfolding of `Papers.arxiv_2403_14512.HasDirDerivAt`. -/
theorem hasDirDerivAt_def (f : X → Y) (f' : Y) (x w : X) :
    HasDirDerivAt f f' x w =
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 f') := rfl

/-- Characterization of `Papers.arxiv_2403_14512.HasDirDerivAt`. -/
@[simp, grind =]
theorem hasDirDerivAt_iff {f : X → Y} {f' : Y} {x w : X} :
    HasDirDerivAt f f' x w ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • w) - f x)) (𝓝[>] (0 : ℝ)) (𝓝 f') := Iff.rfl

/-- Characterization of `Papers.arxiv_2403_14512.DirDifferentiableAt`. -/
@[simp, grind =]
theorem dirDifferentiableAt_iff {f : X → Y} {x w : X} :
    DirDifferentiableAt f x w ↔ ∃ f' : Y, HasDirDerivAt f f' x w := Iff.rfl

/-- Characterization of `Papers.arxiv_2403_14512.DirDifferentiableAtPoint`. -/
@[simp, grind =]
theorem dirDifferentiableAtPoint_iff {f : X → Y} {x : X} :
    DirDifferentiableAtPoint f x ↔ ∀ w : X, w ≠ 0 → DirDifferentiableAt f x w := Iff.rfl

/-- Characterization of `Papers.arxiv_2403_14512.DirDifferentiableOn`. -/
@[simp, grind =]
theorem dirDifferentiableOn_iff {f : X → Y} {A : Set X} :
    DirDifferentiableOn f A ↔ ∀ x ∈ A, DirDifferentiableAtPoint f x := Iff.rfl

/-- Definitional unfolding of `Papers.arxiv_2403_14512.dirDeriv`. -/
theorem dirDeriv_def (f : X → Y) (x w : X) :
    dirDeriv f x w = by classical exact if h : DirDifferentiableAt f x w then h.choose else 0 :=
  rfl

/-- Uniqueness of the one-sided Gâteaux directional derivative. -/
theorem HasDirDerivAt.unique {f : X → Y} {f₀' f₁' : Y} {x w : X}
    (h₀ : HasDirDerivAt f f₀' x w) (h₁ : HasDirDerivAt f f₁' x w) : f₀' = f₁' :=
  tendsto_nhds_unique h₀ h₁

/-- Witness extraction from `HasDirDerivAt`. -/
theorem HasDirDerivAt.dirDifferentiableAt {f : X → Y} {f' : Y} {x w : X}
    (h : HasDirDerivAt f f' x w) : DirDifferentiableAt f x w := ⟨f', h⟩

/-- If `f` is directionally differentiable at `x` along `w`, then `dirDeriv f x w` satisfies
`HasDirDerivAt`. -/
theorem DirDifferentiableAt.hasDirDerivAt {f : X → Y} {x w : X}
    (h : DirDifferentiableAt f x w) : HasDirDerivAt f (dirDeriv f x w) x w := by
  classical rw [dirDeriv_def, dite_eq_left h]; exact h.choose_spec

/-- If `HasDirDerivAt f f' x w`, then `dirDeriv f x w = f'`. -/
theorem HasDirDerivAt.dirDeriv {f : X → Y} {f' : Y} {x w : X}
    (h : HasDirDerivAt f f' x w) : dirDeriv f x w = f' :=
  h.dirDifferentiableAt.hasDirDerivAt.unique h

/-- Along direction `0`, every map has one-sided directional derivative `0`. -/
theorem hasDirDerivAt_zero (f : X → Y) (x : X) : HasDirDerivAt f 0 x 0 := by
  simp [HasDirDerivAt]

/-- Bridge between `Optimization.HasRightDirDerivAt` and pointwise `HasDirDerivAt`. -/
theorem hasRightDirDerivAt_iff_forall_hasDirDerivAt {f D : X → Y} {x : X} :
    Optimization.HasRightDirDerivAt f D x ↔ ∀ w : X, HasDirDerivAt f (D w) x w := by
  rfl

/-- Congruence of `HasDirDerivAt` for maps agreeing on a neighborhood of `x`. -/
theorem HasDirDerivAt.congr_of_eventuallyEq {f g : X → Y} {f' : Y} {x w : X}
    (hf : HasDirDerivAt f f' x w) (heq : g =ᶠ[𝓝 x] f) : HasDirDerivAt g f' x w := by
  have hlim : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Tendsto (fun t : ℝ ↦ x + t • w) (𝓝 (0 : ℝ)) (𝓝 (x + (0 : ℝ) • w)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine hf.congr' ?_
  filter_upwards [hlim.eventually heq] with t ht
  rw [ht, heq.self_of_nhds]

end Directional

/-! ### Fréchet, strict Fréchet, and continuous differentiability -/

section StrictAndContDiff

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- `f : X → Y` is strictly Fréchet differentiable at `x₀` if it admits a continuous linear map
`f' : X →L[ℝ] Y` satisfying `HasStrictFDerivAt f f' x₀`. -/
def StrictDifferentiableAt (f : X → Y) (x₀ : X) : Prop :=
  ∃ f' : X →L[ℝ] Y, HasStrictFDerivAt f f' x₀

/-- Definitional unfolding of `Papers.arxiv_2403_14512.StrictDifferentiableAt`. -/
theorem strictDifferentiableAt_def (f : X → Y) (x₀ : X) :
    StrictDifferentiableAt f x₀ = ∃ f' : X →L[ℝ] Y, HasStrictFDerivAt f f' x₀ := rfl

/-- Characterization of `Papers.arxiv_2403_14512.StrictDifferentiableAt`. -/
@[simp, grind =]
theorem strictDifferentiableAt_iff {f : X → Y} {x₀ : X} :
    StrictDifferentiableAt f x₀ ↔ ∃ f' : X →L[ℝ] Y, HasStrictFDerivAt f f' x₀ := Iff.rfl

/-- `f : X → Y` is continuously differentiable at `x₀` if `f` is Fréchet differentiable on a
neighborhood of `x₀` and `fderiv ℝ f` is continuous at `x₀`. -/
def ContinuouslyDiffAt (f : X → Y) (x₀ : X) : Prop :=
  (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ ContinuousAt (fderiv ℝ f) x₀

/-- Definitional unfolding of `Papers.arxiv_2403_14512.ContinuouslyDiffAt`. -/
theorem continuouslyDiffAt_def (f : X → Y) (x₀ : X) :
    ContinuouslyDiffAt f x₀ =
      ((∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ ContinuousAt (fderiv ℝ f) x₀) := rfl

/-- Characterization of `Papers.arxiv_2403_14512.ContinuouslyDiffAt`. -/
@[simp, grind =]
theorem continuouslyDiffAt_iff {f : X → Y} {x₀ : X} :
    ContinuouslyDiffAt f x₀ ↔
      (∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ f y) ∧ ContinuousAt (fderiv ℝ f) x₀ := Iff.rfl

/-- `f : X → Y` is strictly Fréchet differentiable on a set `A`. -/
def StrictDifferentiableOn (f : X → Y) (A : Set X) : Prop :=
  ∀ x ∈ A, StrictDifferentiableAt f x

/-- Definitional unfolding of `Papers.arxiv_2403_14512.StrictDifferentiableOn`. -/
theorem strictDifferentiableOn_def (f : X → Y) (A : Set X) :
    StrictDifferentiableOn f A = ∀ x ∈ A, StrictDifferentiableAt f x := rfl

/-- Characterization of `Papers.arxiv_2403_14512.StrictDifferentiableOn`. -/
@[simp, grind =]
theorem strictDifferentiableOn_iff {f : X → Y} {A : Set X} :
    StrictDifferentiableOn f A ↔ ∀ x ∈ A, StrictDifferentiableAt f x := Iff.rfl

/-- `f : X → Y` is continuously differentiable on a set `A`. -/
def ContinuouslyDiffOn (f : X → Y) (A : Set X) : Prop :=
  ∀ x ∈ A, ContinuouslyDiffAt f x

/-- Definitional unfolding of `Papers.arxiv_2403_14512.ContinuouslyDiffOn`. -/
theorem continuouslyDiffOn_def (f : X → Y) (A : Set X) :
    ContinuouslyDiffOn f A = ∀ x ∈ A, ContinuouslyDiffAt f x := rfl

/-- Characterization of `Papers.arxiv_2403_14512.ContinuouslyDiffOn`. -/
@[simp, grind =]
theorem continuouslyDiffOn_iff {f : X → Y} {A : Set X} :
    ContinuouslyDiffOn f A ↔ ∀ x ∈ A, ContinuouslyDiffAt f x := Iff.rfl

/-- Equivalence between `HasStrictFDerivAt f f' x₀` and the bivariate difference-quotient limit
`‖f u - f v - f' (u - v)‖ / ‖u - v‖ → 0` as `(u, v) → (x₀, x₀)` off the diagonal `u = v`. -/
theorem hasStrictFDerivAt_iff_tendsto_quotient {f : X → Y} {f' : X →L[ℝ] Y} {x₀ : X} :
    HasStrictFDerivAt f f' x₀ ↔
      Tendsto (fun p : X × X ↦ ‖f p.1 - f p.2 - f' (p.1 - p.2)‖ / ‖p.1 - p.2‖)
        (𝓝[{p : X × X | p.1 ≠ p.2}] (x₀, x₀)) (𝓝 (0 : ℝ)) := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff, Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hev : ∀ᶠ p : X × X in 𝓝[{p : X × X | p.1 ≠ p.2}] (x₀, x₀),
        ‖f p.1 - f p.2 - f' (p.1 - p.2)‖ ≤ (ε / 2) * ‖p.1 - p.2‖ :=
      (h (half_pos hε)).filter_mono nhdsWithin_le_nhds
    refine hev.mono fun p hp ↦ ?_
    rcases eq_or_ne p.1 p.2 with h12 | h12
    · simpa [h12] using hε
    · have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hn.le),
        div_lt_iff₀ hn]
      exact lt_of_le_of_lt hp ((mul_lt_mul_iff_left₀ hn).mpr (by linarith))
  · intro h c hc
    obtain ⟨U, hU, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h (c / 2) (half_pos hc))
    refine Filter.mem_of_superset hU fun p hpU ↦ ?_
    rcases eq_or_ne p.1 p.2 with h12 | h12
    · simp [h12]
    · have hpt : dist (‖f p.1 - f p.2 - f' (p.1 - p.2)‖ / ‖p.1 - p.2‖) 0 < c / 2 :=
        hsub ⟨hpU, h12⟩
      have hn : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hn.le),
        div_lt_iff₀ hn] at hpt
      exact hpt.le.trans (mul_le_mul_of_nonneg_right (half_le_self hc.le) hn.le)

/-- `HasStrictFDerivAt` implies `StrictDifferentiableAt`. -/
theorem HasStrictFDerivAt.strictDifferentiableAt {f : X → Y} {f' : X →L[ℝ] Y} {x₀ : X}
    (h : HasStrictFDerivAt f f' x₀) : StrictDifferentiableAt f x₀ := ⟨f', h⟩

/-- If `f` is strictly Fréchet differentiable at `x₀`, then `fderiv ℝ f x₀` is a strict Fréchet
derivative of `f` at `x₀`. -/
theorem StrictDifferentiableAt.hasStrictFDerivAt_fderiv {f : X → Y} {x₀ : X}
    (h : StrictDifferentiableAt f x₀) : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ := by
  obtain ⟨f', hf'⟩ := h
  rwa [HasStrictFDerivAt.hasFDerivAt hf' |>.fderiv]

/-- Continuous differentiability at `x₀` implies Fréchet differentiability at `x₀`. -/
theorem ContinuouslyDiffAt.differentiableAt {f : X → Y} {x₀ : X} (h : ContinuouslyDiffAt f x₀) :
    DifferentiableAt ℝ f x₀ := h.1.self_of_nhds

/-- Continuous differentiability at `x₀` yields continuity of `fderiv ℝ f` at `x₀`. -/
theorem ContinuouslyDiffAt.continuousAt_fderiv {f : X → Y} {x₀ : X} (h : ContinuouslyDiffAt f x₀) :
    ContinuousAt (fderiv ℝ f) x₀ := h.2

/-- Continuous differentiability at `x₀` implies strict Fréchet differentiability with derivative
`fderiv ℝ f x₀`. -/
theorem ContinuouslyDiffAt.hasStrictFDerivAt {f : X → Y} {x₀ : X} (h : ContinuouslyDiffAt f x₀) :
    HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (h.1.mono fun _ hy ↦ DifferentiableAt.hasFDerivAt hy) h.2

/-- Continuous differentiability at `x₀` implies `StrictDifferentiableAt`. -/
theorem ContinuouslyDiffAt.strictDifferentiableAt {f : X → Y} {x₀ : X}
    (h : ContinuouslyDiffAt f x₀) : StrictDifferentiableAt f x₀ :=
  HasStrictFDerivAt.strictDifferentiableAt h.hasStrictFDerivAt

/-! ### Implication hierarchy (Remark 2.4(i)) -/

/-- Strict Fréchet differentiability implies Fréchet differentiability. -/
theorem StrictDifferentiableAt.differentiableAt {f : X → Y} {x₀ : X}
    (h : StrictDifferentiableAt f x₀) : DifferentiableAt ℝ f x₀ :=
  let ⟨_, hf'⟩ := h; HasStrictFDerivAt.differentiableAt hf'

/-- Fréchet differentiability with derivative `f'` implies one-sided Gâteaux directional
differentiability in every direction `w` with directional derivative `f' w`. -/
theorem HasFDerivAt.hasDirDerivAt {f : X → Y} {f' : X →L[ℝ] Y} {x₀ : X}
    (h : HasFDerivAt f f' x₀) (w : X) : HasDirDerivAt f (f' w) x₀ w :=
  HasFDerivAt.hasRightDirDerivAt h w

/-- Fréchet differentiability at `x₀` implies Gâteaux directional differentiability along every
nonzero direction, with `dirDeriv f x₀ w = fderiv ℝ f x₀ w`. -/
theorem DifferentiableAt.dirDifferentiableAtPoint {f : X → Y} {x₀ : X}
    (h : DifferentiableAt ℝ f x₀) : DirDifferentiableAtPoint f x₀ :=
  fun w _ ↦ (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt h) w).dirDifferentiableAt

/-- For a Fréchet differentiable map `f` at `x₀`, the directional derivative in every direction `w`
agrees with `fderiv ℝ f x₀ w`. -/
theorem DifferentiableAt.dirDeriv_eq_fderiv {f : X → Y} {x₀ : X}
    (h : DifferentiableAt ℝ f x₀) (w : X) : dirDeriv f x₀ w = fderiv ℝ f x₀ w :=
  (HasFDerivAt.hasDirDerivAt (DifferentiableAt.hasFDerivAt h) w).dirDeriv

/-! ### Linearity and chain rule (Propositions 2.5 and 2.6) -/

/-- Linearity of Fréchet differentiability for `α • f + β • g`. -/
theorem differentiableAt_linearComb {f g : X → Y} {x₀ : X} (α β : ℝ)
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀) :
    DifferentiableAt ℝ (fun x ↦ α • f x + β • g x) x₀ :=
  (DifferentiableAt.const_smul hf α).add (DifferentiableAt.const_smul hg β)

/-- Fréchet derivative of a linear combination `α • f + β • g`. -/
theorem fderiv_linearComb {f g : X → Y} {x₀ : X} (α β : ℝ)
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀) :
    fderiv ℝ (fun x ↦ α • f x + β • g x) x₀ = α • fderiv ℝ f x₀ + β • fderiv ℝ g x₀ :=
  (((DifferentiableAt.hasFDerivAt hf).const_smul α).add
    ((DifferentiableAt.hasFDerivAt hg).const_smul β)).fderiv

/-- Strict Fréchet derivative of a linear combination `α • f + β • g`. -/
theorem hasStrictFDerivAt_linearComb {f g : X → Y} {f' g' : X →L[ℝ] Y} {x₀ : X} (α β : ℝ)
    (hf : HasStrictFDerivAt f f' x₀) (hg : HasStrictFDerivAt g g' x₀) :
    HasStrictFDerivAt (fun x ↦ α • f x + β • g x) (α • f' + β • g') x₀ :=
  (HasStrictFDerivAt.const_smul hf α).add (HasStrictFDerivAt.const_smul hg β)

/-- Linear combinations preserve strict Fréchet differentiability. -/
theorem strictDifferentiableAt_linearComb {f g : X → Y} {x₀ : X} (α β : ℝ)
    (hf : StrictDifferentiableAt f x₀) (hg : StrictDifferentiableAt g x₀) :
    StrictDifferentiableAt (fun x ↦ α • f x + β • g x) x₀ :=
  HasStrictFDerivAt.strictDifferentiableAt
    (hasStrictFDerivAt_linearComb α β hf.hasStrictFDerivAt_fderiv hg.hasStrictFDerivAt_fderiv)

/-- Linear combinations preserve continuous differentiability at `x₀`. -/
theorem continuouslyDiffAt_linearComb {f g : X → Y} {x₀ : X} (α β : ℝ)
    (hf : ContinuouslyDiffAt f x₀) (hg : ContinuouslyDiffAt g x₀) :
    ContinuouslyDiffAt (fun x ↦ α • f x + β • g x) x₀ := by
  have hev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (fun y ↦ α • f y + β • g y) x :=
    (hf.1.and hg.1).mono fun x ⟨hfx, hgx⟩ ↦ differentiableAt_linearComb α β hfx hgx
  have hcont : ContinuousAt (fderiv ℝ (fun x ↦ α • f x + β • g x)) x₀ := by
    have hcont_rhs : ContinuousAt (fun x ↦ α • fderiv ℝ f x + β • fderiv ℝ g x) x₀ :=
      (hf.2.const_smul α).add (hg.2.const_smul β)
    refine hcont_rhs.congr ?_
    filter_upwards [hf.1, hg.1] with x hfx hgx
    exact (fderiv_linearComb α β hfx hgx).symm
  exact ⟨hev, hcont⟩

/-- Chain rule for Fréchet derivatives at `x₀`. -/
theorem fderiv_comp_of_differentiableAt {f : X → Y} {g : Y → Z} {x₀ : X}
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g (f x₀)) :
    fderiv ℝ (g ∘ f) x₀ = (fderiv ℝ g (f x₀)).comp (fderiv ℝ f x₀) :=
  ((DifferentiableAt.hasFDerivAt hg).comp x₀ (DifferentiableAt.hasFDerivAt hf)).fderiv

/-- Chain rule for strict Fréchet differentiability. -/
theorem strictDifferentiableAt_comp {f : X → Y} {g : Y → Z} {x₀ : X}
    (hf : StrictDifferentiableAt f x₀) (hg : StrictDifferentiableAt g (f x₀)) :
    StrictDifferentiableAt (g ∘ f) x₀ :=
  ⟨_, HasStrictFDerivAt.comp (g := g) (f := f) x₀
    hg.hasStrictFDerivAt_fderiv hf.hasStrictFDerivAt_fderiv⟩

/-- Chain rule for continuous differentiability at `x₀`. -/
theorem continuouslyDiffAt_comp {f : X → Y} {g : Y → Z} {x₀ : X}
    (hf : ContinuouslyDiffAt f x₀) (hg : ContinuouslyDiffAt g (f x₀)) :
    ContinuouslyDiffAt (g ∘ f) x₀ := by
  have hf_cont : ContinuousAt f x₀ := hf.differentiableAt.continuousAt
  have hcomp_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ (g ∘ f) x := by
    filter_upwards [hf.1, hf_cont.eventually hg.1] with x hfx hgfx
    exact DifferentiableAt.comp x hgfx hfx
  have hcont : ContinuousAt (fderiv ℝ (g ∘ f)) x₀ := by
    have hcomp_cont : ContinuousAt (fun x ↦ (fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x₀ :=
      (hg.2.comp hf_cont).clm_comp hf.2
    refine hcomp_cont.congr ?_
    filter_upwards [hf.1, hf_cont.eventually hg.1] with x hfx hgfx
    exact (fderiv_comp_of_differentiableAt hfx hgfx).symm
  exact ⟨hcomp_diff, hcont⟩

/-! ### Strict Fréchet differentiability from Lipschitz derivative (Lemma 3.1) -/

/-- If `Ω` is open and convex, `f : X → Y` is Fréchet differentiable on `Ω`, and `fderiv ℝ f` is
Lipschitz continuous on `Ω`, then `f` is strictly Fréchet differentiable at every `x₀ ∈ Ω`. -/
theorem hasStrictFDerivAt_of_lipschitzOn_fderiv {f : X → Y} {Ω : Set X}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hf_lip : IsLipschitzOn (fderiv ℝ f) Ω) {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ := by
  obtain ⟨L, hL0, hL⟩ := isLipschitzOn_iff.mp hf_lip
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hΩ_open.mem_nhds hx₀)
  let ρ : ℝ := min δ (ε / (L + 1))
  have hρ_pos : 0 < ρ := lt_min hδ_pos (div_pos hε (by linarith))
  refine Metric.eventually_nhds_iff_ball.mpr ⟨ρ, hρ_pos, ?_⟩
  rintro ⟨u, v⟩ huv
  rw [← ball_prod_same, prodMk_mem_set_prod_eq] at huv
  have hu_mem : u ∈ Ω ∩ ball x₀ ρ :=
    ⟨hball (ball_subset_ball (min_le_left _ _) huv.1), huv.1⟩
  have hv_mem : v ∈ Ω ∩ ball x₀ ρ :=
    ⟨hball (ball_subset_ball (min_le_left _ _) huv.2), huv.2⟩
  have hbound : ∀ z ∈ Ω ∩ ball x₀ ρ, ‖fderiv ℝ f z - fderiv ℝ f x₀‖ ≤ L * ρ := by
    rintro z ⟨hzΩ, hz_ball⟩
    have hzx : ‖z - x₀‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hz_ball).le
    calc ‖fderiv ℝ f z - fderiv ℝ f x₀‖
      _ ≤ L * ‖z - x₀‖ := hL z hzΩ x₀ hx₀
      _ ≤ L * ρ := mul_le_mul_of_nonneg_left hzx hL0
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' (s := Ω ∩ ball x₀ ρ)
    (fun z hz ↦ hf_diff z hz.1) hbound (hΩ_conv.inter (convex_ball x₀ ρ)) hv_mem hu_mem
  have hLρ : L * ρ ≤ ε := by
    calc L * ρ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL0
      _ ≤ (L + 1) * (ε / (L + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by linarith)).le
      _ = ε := mul_div_cancel₀ ε (by linarith)
  exact hmv.trans (mul_le_mul_of_nonneg_right hLρ (norm_nonneg _))

/-- Corollary of `hasStrictFDerivAt_of_lipschitzOn_fderiv` yielding `StrictDifferentiableAt`. -/
theorem strictDifferentiableAt_of_lipschitzOn_fderiv {f : X → Y} {Ω : Set X}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf_diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hf_lip : IsLipschitzOn (fderiv ℝ f) Ω) {x₀ : X} (hx₀ : x₀ ∈ Ω) :
    StrictDifferentiableAt f x₀ :=
  HasStrictFDerivAt.strictDifferentiableAt
    (hasStrictFDerivAt_of_lipschitzOn_fderiv hΩ_open hΩ_conv hf_diff hf_lip hx₀)

end StrictAndContDiff

/-! ### Non-vacuity witness -/

section Witness

/-- Sanity witness: the real squaring map `x ↦ x ^ 2` is continuously differentiable and strictly
Fréchet differentiable everywhere, with one-sided directional derivative `2 * x * w`. -/
theorem sq_continuouslyDiffAt_and_dirDeriv (x w : ℝ) :
    ContinuouslyDiffAt (fun t : ℝ ↦ t ^ 2) x ∧
      StrictDifferentiableAt (fun t : ℝ ↦ t ^ 2) x ∧
      HasDirDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x * w) x w := by
  have hf : ∀ y : ℝ, HasFDerivAt (fun t : ℝ ↦ t ^ 2) ((2 * y) • ContinuousLinearMap.id ℝ ℝ) y := by
    intro y
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hnorm : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hrem : (y + h) ^ 2 - y ^ 2 - ((2 * y) • ContinuousLinearMap.id ℝ ℝ) h = h ^ 2 := by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hrem, norm_pow, sq]
    exact mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg _)
  have hcont : ContinuousAt (fderiv ℝ (fun t : ℝ ↦ t ^ 2)) x := by
    have hfun : (fderiv ℝ (fun t : ℝ ↦ t ^ 2)) =
        fun y ↦ (2 * y) • ContinuousLinearMap.id ℝ ℝ :=
      funext fun y ↦ HasFDerivAt.fderiv (hf y)
    rw [hfun]
    exact ((continuous_const.mul continuous_id).smul continuous_const).continuousAt
  have hcd : ContinuouslyDiffAt (fun t : ℝ ↦ t ^ 2) x :=
    ⟨Eventually.of_forall fun y ↦ HasFDerivAt.differentiableAt (hf y), hcont⟩
  have hdir : HasDirDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x * w) x w := by
    simpa [smul_eq_mul, mul_assoc] using HasFDerivAt.hasDirDerivAt (hf x) w
  exact ⟨hcd, hcd.strictDifferentiableAt, hdir⟩

end Witness

end Papers.arxiv_2403_14512
