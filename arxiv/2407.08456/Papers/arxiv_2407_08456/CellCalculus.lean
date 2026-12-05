module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Touboul, Bruno Lombard, Raphaël
   Assier, Sébastien Guenneau, Richard Craster, "Propagation and non-reciprocity in
   time-modulated diffusion through the lens of high-order homogenization", arXiv:2407.08456
   (v1), https://arxiv.org/abs/2407.08456, DOI: https://doi.org/10.1098/rspa.2024.0513. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.Field

/-!
# Piecewise-Smooth Periodic Unit-Cell Calculus, Flux IBP, and Cell-Problem Solver

Foundational periodic calculus, piecewise integration by parts across material interfaces,
general cell-problem solvability and uniqueness, and weighted variance positivity used
throughout `arXiv:2407.08456v1`.

## Main declarations

* `Papers.arxiv_2407_08456.unitMean`, `Papers.arxiv_2407_08456.cellMean`: unit-cell and
  period-$h$ spatial averages $\langle \cdot \rangle$ and $\langle \cdot \rangle_h$.
* `Papers.arxiv_2407_08456.IsPiecewiseReg`: bounded piecewise-continuous $1$-periodic
  functions with finite interface set $B \subset \mathbb{R}$.
* `Papers.arxiv_2407_08456.IsPiecewiseC1Periodic`: continuous $1$-periodic functions
  differentiable off a finite interface set $B$ with derivative in `IsPiecewiseReg`.
* `Papers.arxiv_2407_08456.IsPositiveLaminate`: strictly uniformly positive piecewise-regular
  material parameter (`σ`, `γ`, or `ρ`).
* `Papers.arxiv_2407_08456.unitMean_deriv_eq_zero`,
  `Papers.arxiv_2407_08456.unitMean_mul_deriv_eq_neg`: periodic piecewise integration by parts.
* `Papers.arxiv_2407_08456.constructCellSol`,
  `Papers.arxiv_2407_08456.exists_cellSol`,
  `Papers.arxiv_2407_08456.cellSol_unique`: existence and uniqueness of zero-mean
  piecewise-$C^1$ periodic solutions to $(\sigma u' + \text{shift})' = \text{rhs}$.
* `Papers.arxiv_2407_08456.unitMean_weighted_sq_sub_sq_eq`,
  `Papers.arxiv_2407_08456.unitMean_weighted_variance_eq_zero_iff`: weighted variance
  positivity and constant-characterization lemma.

## Source correspondence

* `Prsa5-HAL.tex` (`arXiv:2407.08456v1`):
  * Eq. (4) (L206): `cellMean`.
  * Eq. (20) & L384: `unitMean`, `unitMean_deriv_eq_zero`,
    `unitMean_mul_deriv_eq_neg`.
-/

public section

namespace Papers.arxiv_2407_08456

open Filter MeasureTheory Set Topology intervalIntegral

/-! ### 1. Unit-Cell and Period-$h$ Averages -/

section Averages

/-- The unit-cell mean value $\langle g \rangle = \int_0^1 g(y)\,\mathrm{d}y$
(`\eqref{mean_g}`). -/
noncomputable def unitMean (g : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, g y

theorem unitMean_def (g : ℝ → ℝ) :
    unitMean g = ∫ y in (0 : ℝ)..1, g y := by
  unfold unitMean; rfl

/-- The period-$h$ spatial mean value
$\langle \bar g \rangle_h = \frac{1}{h}\int_0^h \bar g(\xi)\,\mathrm{d}\xi$ (`\eqref{mean}`). -/
noncomputable def cellMean (h : ℝ) (g : ℝ → ℝ) : ℝ :=
  h⁻¹ * ∫ ξ in (0 : ℝ)..h, g ξ

theorem cellMean_def (h : ℝ) (g : ℝ → ℝ) :
    cellMean h g = h⁻¹ * ∫ ξ in (0 : ℝ)..h, g ξ := by
  unfold cellMean; rfl

@[simp]
theorem unitMean_zero : unitMean (fun _ ↦ 0) = 0 := by
  simp [unitMean_def]

@[simp]
theorem unitMean_const (c : ℝ) : unitMean (fun _ ↦ c) = c := by
  simp [unitMean_def]

@[simp]
theorem cellMean_const {h : ℝ} (hh : h ≠ 0) (c : ℝ) :
    cellMean h (fun _ ↦ c) = c := by
  simp [cellMean_def, hh]

theorem unitMean_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    unitMean (fun y ↦ f y + g y) = unitMean f + unitMean g := by
  simp only [unitMean_def]
  exact intervalIntegral.integral_add hf hg

theorem unitMean_sub {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    unitMean (fun y ↦ f y - g y) = unitMean f - unitMean g := by
  simp only [unitMean_def]
  exact intervalIntegral.integral_sub hf hg

theorem unitMean_smul (c : ℝ) (f : ℝ → ℝ) :
    unitMean (fun y ↦ c * f y) = c * unitMean f := by
  simp only [unitMean_def]
  exact intervalIntegral.integral_const_mul c f

theorem unitMean_mul_const (f : ℝ → ℝ) (c : ℝ) :
    unitMean (fun y ↦ f y * c) = unitMean f * c := by
  simp only [unitMean_def]
  exact intervalIntegral.integral_mul_const c f

theorem unitMean_neg (f : ℝ → ℝ) :
    unitMean (fun y ↦ -f y) = -unitMean f := by
  simp only [unitMean_def]
  exact intervalIntegral.integral_neg

theorem unitMean_nonneg {f : ℝ → ℝ} (hf : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y) :
    0 ≤ unitMean f := by
  rw [unitMean_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun y hy ↦ hf y hy

theorem unitMean_congr_Ioo {f g : ℝ → ℝ} (h : ∀ y ∈ Ioo (0 : ℝ) 1, f y = g y) :
    unitMean f = unitMean g := by
  rw [unitMean_def, unitMean_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

theorem unitMean_congr_off_finset (B : Finset ℝ) {f g : ℝ → ℝ}
    (h : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → f y = g y) : unitMean f = unitMean g := by
  rw [unitMean_def, unitMean_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  have hB : (B : Set ℝ)ᶜ ∈ ae volume := B.finite_toSet.countable.ae_notMem volume
  have h1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := (Set.countable_singleton 1).ae_notMem volume
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hB, ae_restrict_of_ae h1] with y hy hyB hy1
  exact h y ⟨hy.1, lt_of_le_of_ne hy.2 hy1⟩ hyB

theorem cellMean_eq_unitMean_comp_mul {h : ℝ} (hh : 0 < h) (g : ℝ → ℝ) :
    cellMean h g = unitMean (fun y ↦ g (h * y)) := by
  rw [cellMean_def, unitMean_def]
  have hsub := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 1) hh.ne'
  simp only [mul_zero, mul_one] at hsub
  rw [hsub, smul_eq_mul]

end Averages

/-! ### 2. Piecewise-Regular and Piecewise-$C^1$ $1$-Periodic Functions -/

section PiecewiseSpaces

/-- A $1$-periodic bounded function $g : \mathbb{R} \to \mathbb{R}$ that is interval-integrable
on $[0, 1]$ and continuous at every interior point $y \in (0, 1) \setminus B$. -/
def IsPiecewiseReg (B : Finset ℝ) (g : ℝ → ℝ) : Prop :=
  Function.Periodic g 1 ∧
    IntervalIntegrable g volume 0 1 ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ContinuousAt g y) ∧
        (∃ M : ℝ, ∀ y, |g y| ≤ M)

theorem isPiecewiseReg_def (B : Finset ℝ) (g : ℝ → ℝ) :
    IsPiecewiseReg B g = (Function.Periodic g 1 ∧ IntervalIntegrable g volume 0 1 ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ContinuousAt g y) ∧ (∃ M : ℝ, ∀ y, |g y| ≤ M)) := by
  unfold IsPiecewiseReg; rfl

@[simp]
theorem isPiecewiseReg_iff {B : Finset ℝ} {g : ℝ → ℝ} :
    IsPiecewiseReg B g ↔ Function.Periodic g 1 ∧ IntervalIntegrable g volume 0 1 ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → ContinuousAt g y) ∧ (∃ M : ℝ, ∀ y, |g y| ≤ M) := by
  unfold IsPiecewiseReg; exact Iff.rfl

theorem IsPiecewiseReg.periodic {B : Finset ℝ} {g : ℝ → ℝ} (hg : IsPiecewiseReg B g) :
    Function.Periodic g 1 := hg.1

theorem IsPiecewiseReg.intervalIntegrable {B : Finset ℝ} {g : ℝ → ℝ} (hg : IsPiecewiseReg B g) :
    IntervalIntegrable g volume 0 1 := hg.2.1

theorem IsPiecewiseReg.intervalIntegrable_any {B : Finset ℝ} {g : ℝ → ℝ}
    (hg : IsPiecewiseReg B g) (a b : ℝ) : IntervalIntegrable g volume a b :=
  hg.periodic.intervalIntegrable₀ one_ne_zero hg.intervalIntegrable a b

theorem IsPiecewiseReg.continuousAt_off {B : Finset ℝ} {g : ℝ → ℝ} (hg : IsPiecewiseReg B g)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hyB : y ∉ B) : ContinuousAt g y := hg.2.2.1 y hy hyB

theorem IsPiecewiseReg.bdd {B : Finset ℝ} {g : ℝ → ℝ} (hg : IsPiecewiseReg B g) :
    ∃ M : ℝ, ∀ y, |g y| ≤ M := hg.2.2.2

theorem IsPiecewiseReg.mono {B₁ B₂ : Finset ℝ} {g : ℝ → ℝ} (hsub : B₁ ⊆ B₂)
    (hg : IsPiecewiseReg B₁ g) : IsPiecewiseReg B₂ g :=
  ⟨hg.1, hg.2.1, fun y hy hyB₂ ↦ hg.2.2.1 y hy fun h ↦ hyB₂ (hsub h), hg.2.2.2⟩

theorem isPiecewiseReg_const (B : Finset ℝ) (c : ℝ) :
    IsPiecewiseReg B (fun _ ↦ c) :=
  ⟨fun _ ↦ rfl, intervalIntegrable_const, fun _ _ _ ↦ continuousAt_const,
    ⟨|c|, fun _ ↦ le_rfl⟩⟩

theorem isPiecewiseReg_of_continuous_periodic {B : Finset ℝ} {g : ℝ → ℝ}
    (hper : Function.Periodic g 1) (hc : Continuous g) : IsPiecewiseReg B g := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hper, hc.intervalIntegrable 0 1, fun y _ _ ↦ hc.continuousAt, ⟨M, fun y ↦ ?_⟩⟩
  have hfract : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have hper_eq : g y = g (Int.fract y) := by
    conv_lhs => rw [← Int.floor_add_fract y]
    simpa [add_comm] using (hper.int_mul (Int.floor y) (Int.fract y))
  rw [hper_eq]
  simpa [Real.norm_eq_abs] using hM (Int.fract y) hfract

theorem IsPiecewiseReg.add {B : Finset ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseReg B f) (hg : IsPiecewiseReg B g) :
    IsPiecewiseReg B (fun y ↦ f y + g y) := by
  obtain ⟨Mf, hMf⟩ := hf.bdd
  obtain ⟨Mg, hMg⟩ := hg.bdd
  exact ⟨hf.periodic.add hg.periodic, hf.intervalIntegrable.add hg.intervalIntegrable,
    fun y hy hyB ↦ (hf.continuousAt_off hy hyB).add (hg.continuousAt_off hy hyB),
    ⟨Mf + Mg, fun y ↦ (abs_add_le _ _).trans (add_le_add (hMf y) (hMg y))⟩⟩

theorem IsPiecewiseReg.neg {B : Finset ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseReg B f) :
    IsPiecewiseReg B (fun y ↦ -f y) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨fun y ↦ by simp [hf.periodic y], hf.intervalIntegrable.neg,
    fun y hy hyB ↦ (hf.continuousAt_off hy hyB).neg, ⟨M, fun y ↦ by simpa using hM y⟩⟩

theorem IsPiecewiseReg.sub {B : Finset ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseReg B f) (hg : IsPiecewiseReg B g) :
    IsPiecewiseReg B (fun y ↦ f y - g y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem IsPiecewiseReg.const_mul {B : Finset ℝ} (c : ℝ) {f : ℝ → ℝ}
    (hf : IsPiecewiseReg B f) : IsPiecewiseReg B (fun y ↦ c * f y) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨fun y ↦ by simp [hf.periodic y], hf.intervalIntegrable.const_mul c,
    fun y hy hyB ↦ continuousAt_const.mul (hf.continuousAt_off hy hyB),
    ⟨|c| * M, fun y ↦ ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg c)

theorem IsPiecewiseReg.mul {B : Finset ℝ} {f g : ℝ → ℝ}
    (hf : IsPiecewiseReg B f) (hg : IsPiecewiseReg B g) :
    IsPiecewiseReg B (fun y ↦ f y * g y) := by
  obtain ⟨Mf, hMf⟩ := hf.bdd
  obtain ⟨Mg, hMg⟩ := hg.bdd
  have hint : IntervalIntegrable (fun y ↦ f y * g y) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hf.intervalIntegrable.1.mul_bdd hg.intervalIntegrable.1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hMg y)
  refine ⟨hf.periodic.mul hg.periodic, hint,
    fun y hy hyB ↦ (hf.continuousAt_off hy hyB).mul (hg.continuousAt_off hy hyB),
    ⟨Mf * Mg, fun y ↦ ?_⟩⟩
  rw [abs_mul]
  exact mul_le_mul (hMf y) (hMg y) (abs_nonneg _) (le_trans (abs_nonneg _) (hMf 0))

theorem IsPiecewiseReg.sq {B : Finset ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseReg B f) :
    IsPiecewiseReg B (fun y ↦ f y ^ 2) := by
  have heq : (fun y ↦ f y ^ 2) = fun y ↦ f y * f y := funext fun y ↦ _root_.sq (f y)
  rw [heq]
  exact hf.mul hf

/-- Strictly uniformly positive piecewise-regular $1$-periodic material coefficient. -/
def IsPositiveLaminate (B : Finset ℝ) (σ : ℝ → ℝ) : Prop :=
  IsPiecewiseReg B σ ∧ ∃ m : ℝ, 0 < m ∧ ∀ y, m ≤ σ y

theorem isPositiveLaminate_def (B : Finset ℝ) (σ : ℝ → ℝ) :
    IsPositiveLaminate B σ = (IsPiecewiseReg B σ ∧ ∃ m : ℝ, 0 < m ∧ ∀ y, m ≤ σ y) := by
  unfold IsPositiveLaminate; rfl

@[simp]
theorem isPositiveLaminate_iff {B : Finset ℝ} {σ : ℝ → ℝ} :
    IsPositiveLaminate B σ ↔ IsPiecewiseReg B σ ∧ ∃ m : ℝ, 0 < m ∧ ∀ y, m ≤ σ y := by
  unfold IsPositiveLaminate; exact Iff.rfl

theorem IsPositiveLaminate.reg {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ) :
    IsPiecewiseReg B σ := hσ.1

theorem IsPositiveLaminate.pos {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ)
    (y : ℝ) : 0 < σ y := by
  obtain ⟨_, m, hm, hle⟩ := hσ
  exact lt_of_lt_of_le hm (hle y)

theorem IsPositiveLaminate.ne_zero {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ)
    (y : ℝ) : σ y ≠ 0 := (IsPositiveLaminate.pos hσ y).ne'

theorem IsPositiveLaminate.const_mul {B : Finset ℝ} {c : ℝ} (hc : 0 < c) {σ : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) : IsPositiveLaminate B (fun y ↦ c * σ y) := by
  obtain ⟨hreg, m, hm, hle⟩ := hσ
  exact ⟨hreg.const_mul c, c * m, mul_pos hc hm, fun y ↦ mul_le_mul_of_nonneg_left (hle y) hc.le⟩

theorem isPositiveLaminate_const (B : Finset ℝ) {c : ℝ} (hc : 0 < c) :
    IsPositiveLaminate B (fun _ ↦ c) :=
  ⟨isPiecewiseReg_const B c, c, hc, fun _ ↦ le_rfl⟩

theorem IsPositiveLaminate.inv_reg {B : Finset ℝ} {σ : ℝ → ℝ} (hσ : IsPositiveLaminate B σ) :
    IsPiecewiseReg B (fun y ↦ (σ y)⁻¹) := by
  obtain ⟨hreg, m, hm, hle⟩ := hσ
  have hper : Function.Periodic (fun y ↦ (σ y)⁻¹) 1 := fun y ↦ by simp [hreg.periodic y]
  have hint : IntervalIntegrable (fun y ↦ (σ y)⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hae : AEStronglyMeasurable (fun y ↦ (σ y)⁻¹) (volume.restrict (Ioc 0 1)) :=
      hreg.intervalIntegrable.1.aestronglyMeasurable.inv₀
    have hconst : IntegrableOn (fun _ : ℝ ↦ m⁻¹) (Ioc 0 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' hae (Filter.Eventually.of_forall fun y ↦ ?_)
    have hpos : 0 < σ y := lt_of_lt_of_le hm (hle y)
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    exact inv_anti₀ hm (hle y)
  refine ⟨hper, hint,
    fun y hy hyB ↦
      (hasDerivAt_inv (lt_of_lt_of_le hm (hle y)).ne').continuousAt.comp
        (hreg.continuousAt_off hy hyB),
    ⟨m⁻¹, fun y ↦ ?_⟩⟩
  have hpos : 0 < σ y := lt_of_lt_of_le hm (hle y)
  rw [abs_inv, abs_of_pos hpos]
  exact inv_anti₀ hm (hle y)

theorem IsPositiveLaminate.inv_unitMean_pos {B : Finset ℝ} {σ : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) : 0 < unitMean (fun y ↦ (σ y)⁻¹) := by
  obtain ⟨M, hM⟩ := (IsPositiveLaminate.reg hσ).bdd
  have hMpos : 0 < M :=
    lt_of_lt_of_le (IsPositiveLaminate.pos hσ 0) ((le_abs_self (σ 0)).trans (hM 0))
  have hinv_ge : ∀ y ∈ Icc (0 : ℝ) 1, M⁻¹ ≤ (σ y)⁻¹ := fun y _ ↦
    inv_anti₀ (IsPositiveLaminate.pos hσ y) ((le_abs_self (σ y)).trans (hM y))
  have hle : unitMean (fun _ ↦ M⁻¹) ≤ unitMean (fun y ↦ (σ y)⁻¹) := by
    rw [unitMean_def, unitMean_def]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (IsPositiveLaminate.inv_reg hσ).intervalIntegrable hinv_ge
  rw [unitMean_const] at hle
  exact lt_of_lt_of_le (inv_pos.mpr hMpos) hle

theorem IsPositiveLaminate.unitMean_pos {B : Finset ℝ} {σ : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) : 0 < unitMean σ := by
  have hreg := IsPositiveLaminate.reg hσ
  obtain ⟨_, m, hm, hle⟩ := hσ
  have hle_int : unitMean (fun _ ↦ m) ≤ unitMean σ := by
    rw [unitMean_def, unitMean_def]
    exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      hreg.intervalIntegrable fun y _ ↦ hle y
  rw [unitMean_const] at hle_int
  exact lt_of_lt_of_le hm hle_int

/-- Continuous $1$-periodic function $u : \mathbb{R} \to \mathbb{R}$ differentiable on
$(0, 1) \setminus B$ with derivative $u'$ in `IsPiecewiseReg B`. -/
def IsPiecewiseC1Periodic (B : Finset ℝ) (u u' : ℝ → ℝ) : Prop :=
  Function.Periodic u 1 ∧ Continuous u ∧ IsPiecewiseReg B u' ∧
    ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → HasDerivAt u (u' y) y

theorem isPiecewiseC1Periodic_def (B : Finset ℝ) (u u' : ℝ → ℝ) :
    IsPiecewiseC1Periodic B u u' = (Function.Periodic u 1 ∧ Continuous u ∧
      IsPiecewiseReg B u' ∧ ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → HasDerivAt u (u' y) y) := by
  unfold IsPiecewiseC1Periodic; rfl

@[simp]
theorem isPiecewiseC1Periodic_iff {B : Finset ℝ} {u u' : ℝ → ℝ} :
    IsPiecewiseC1Periodic B u u' ↔ Function.Periodic u 1 ∧ Continuous u ∧
      IsPiecewiseReg B u' ∧ ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → HasDerivAt u (u' y) y := by
  unfold IsPiecewiseC1Periodic; exact Iff.rfl

theorem IsPiecewiseC1Periodic.periodic {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') : Function.Periodic u 1 := hu.1

theorem IsPiecewiseC1Periodic.continuous {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') : Continuous u := hu.2.1

theorem IsPiecewiseC1Periodic.deriv_reg {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') : IsPiecewiseReg B u' := hu.2.2.1

theorem IsPiecewiseC1Periodic.hasDerivAt_off {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hyB : y ∉ B) :
    HasDerivAt u (u' y) y := hu.2.2.2 y hy hyB

theorem IsPiecewiseC1Periodic.toIsPiecewiseReg {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') : IsPiecewiseReg B u :=
  isPiecewiseReg_of_continuous_periodic hu.periodic hu.continuous

theorem IsPiecewiseC1Periodic.mono {B₁ B₂ : Finset ℝ} {u u' : ℝ → ℝ} (hsub : B₁ ⊆ B₂)
    (hu : IsPiecewiseC1Periodic B₁ u u') : IsPiecewiseC1Periodic B₂ u u' :=
  ⟨hu.1, hu.2.1, hu.deriv_reg.mono hsub, fun _ hy hyB₂ ↦ hu.hasDerivAt_off hy fun h ↦ hyB₂ (hsub h)⟩

theorem IsPiecewiseC1Periodic.add {B : Finset ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') (hv : IsPiecewiseC1Periodic B v v') :
    IsPiecewiseC1Periodic B (fun y ↦ u y + v y) (fun y ↦ u' y + v' y) :=
  ⟨hu.periodic.add hv.periodic, hu.continuous.add hv.continuous, hu.deriv_reg.add hv.deriv_reg,
    fun _ hy hyB ↦ (hu.hasDerivAt_off hy hyB).add (hv.hasDerivAt_off hy hyB)⟩

theorem IsPiecewiseC1Periodic.sub {B : Finset ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') (hv : IsPiecewiseC1Periodic B v v') :
    IsPiecewiseC1Periodic B (fun y ↦ u y - v y) (fun y ↦ u' y - v' y) :=
  ⟨hu.periodic.sub hv.periodic, hu.continuous.sub hv.continuous, hu.deriv_reg.sub hv.deriv_reg,
    fun _ hy hyB ↦ (hu.hasDerivAt_off hy hyB).sub (hv.hasDerivAt_off hy hyB)⟩

theorem IsPiecewiseC1Periodic.const_mul {B : Finset ℝ} (c : ℝ) {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') :
    IsPiecewiseC1Periodic B (fun y ↦ c * u y) (fun y ↦ c * u' y) :=
  ⟨fun y ↦ by simp [hu.periodic y], continuous_const.mul hu.continuous,
    hu.deriv_reg.const_mul c, fun _ hy hyB ↦ (hu.hasDerivAt_off hy hyB).const_mul c⟩

theorem IsPiecewiseC1Periodic.mul {B : Finset ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') (hv : IsPiecewiseC1Periodic B v v') :
    IsPiecewiseC1Periodic B (fun y ↦ u y * v y) (fun y ↦ u' y * v y + u y * v' y) :=
  ⟨hu.periodic.mul hv.periodic, hu.continuous.mul hv.continuous,
    (hu.deriv_reg.mul hv.toIsPiecewiseReg).add (hu.toIsPiecewiseReg.mul hv.deriv_reg),
    fun _ hy hyB ↦ (hu.hasDerivAt_off hy hyB).mul (hv.hasDerivAt_off hy hyB)⟩

theorem IsPiecewiseC1Periodic.add_const {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') (c : ℝ) :
    IsPiecewiseC1Periodic B (fun y ↦ u y + c) u' :=
  ⟨fun y ↦ by simp [hu.periodic y], hu.continuous.add continuous_const, hu.deriv_reg,
    fun _ hy hyB ↦ by simpa using (hu.hasDerivAt_off hy hyB).add_const c⟩

theorem isPiecewiseC1Periodic_const (B : Finset ℝ) (c : ℝ) :
    IsPiecewiseC1Periodic B (fun _ ↦ c) (fun _ ↦ 0) :=
  ⟨fun _ ↦ rfl, continuous_const, isPiecewiseReg_const B 0, fun y _ _ ↦ hasDerivAt_const y c⟩

end PiecewiseSpaces

/-! ### 3. Periodic Integration by Parts and Zero-Derivative Rigidity -/

section PeriodicIBP

private lemma piecewise_ftc {f q : ℝ → ℝ} (B : Finset ℝ) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hq : IntervalIntegrable q volume a b)
    (hd : ∀ x ∈ Ioo a b, x ∉ B → HasDerivAt f (q x) x) : ∫ x in a..b, q x = f b - f a := by
  classical
  induction B using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
      (fun x hx ↦ hd x hx (by simp)) hq
  | @insert t B _ ih =>
    by_cases ht : t ∈ Ioo a b
    · have hm : t ∈ uIcc a b := mem_uIcc.mpr (Or.inl ⟨ht.1.le, ht.2.le⟩)
      have hq1 := hq.mono_set (uIcc_subset_uIcc_left hm)
      have hq2 := hq.mono_set (uIcc_subset_uIcc_right hm)
      have h1 := ih ht.1.le (hf.mono (Icc_subset_Icc_right ht.2.le)) hq1
        fun x hx hxB ↦ hd x ⟨hx.1, hx.2.trans ht.2⟩ (by simp [hx.2.ne, hxB])
      have h2 := ih ht.2.le (hf.mono (Icc_subset_Icc_left ht.1.le)) hq2
        fun x hx hxB ↦ hd x ⟨ht.1.trans hx.1, hx.2⟩ (by simp [hx.1.ne', hxB])
      linarith [intervalIntegral.integral_add_adjacent_intervals hq1 hq2]
    · exact ih hab hf hq fun x hx hxB ↦ hd x hx (by simp [show x ≠ t from fun h ↦ ht (h ▸ hx), hxB])

/-- For any piecewise-$C^1$ $1$-periodic function $u$, $\langle u' \rangle = 0$ (L384). -/
theorem unitMean_deriv_eq_zero {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') : unitMean u' = 0 := by
  rw [unitMean_def, piecewise_ftc B zero_le_one
    hu.continuous.continuousOn hu.deriv_reg.intervalIntegrable
    fun _ hy hyB ↦ hu.hasDerivAt_off hy hyB]
  have hper : u 1 = u 0 := by simpa using hu.periodic 0
  linarith

/-- Periodic integration by parts: $\langle u v' \rangle = -\langle u' v \rangle$ (L384). -/
theorem unitMean_mul_deriv_eq_neg {B : Finset ℝ} {u u' v v' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') (hv : IsPiecewiseC1Periodic B v v') :
    unitMean (fun y ↦ u y * v' y) = -unitMean (fun y ↦ u' y * v y) := by
  have huv := unitMean_deriv_eq_zero (hu.mul hv)
  have hi1 : IntervalIntegrable (fun y ↦ u' y * v y) volume 0 1 :=
    (hu.deriv_reg.mul hv.toIsPiecewiseReg).intervalIntegrable
  have hi2 : IntervalIntegrable (fun y ↦ u y * v' y) volume 0 1 :=
    (hu.toIsPiecewiseReg.mul hv.deriv_reg).intervalIntegrable
  rw [unitMean_add hi1 hi2] at huv
  linarith

/-- Flux integration by parts: if $F$ is a continuous $1$-periodic flux with piecewise-regular
derivative $F'$ off $B$ and $w$ is piecewise-$C^1$ $1$-periodic, then
$\langle F w' \rangle = -\langle F' w \rangle$. -/
theorem unitMean_flux_ibp {B : Finset ℝ} {F F' w w' : ℝ → ℝ}
    (hF : IsPiecewiseC1Periodic B F F') (hw : IsPiecewiseC1Periodic B w w') :
    unitMean (fun y ↦ F y * w' y) = -unitMean (fun y ↦ F' y * w y) :=
  unitMean_mul_deriv_eq_neg hF hw

/-- A continuous $1$-periodic function with vanishing derivative on $(0, 1) \setminus B$ is
constant on $\mathbb{R}$. -/
theorem eq_const_of_isPiecewiseC1Periodic_deriv_eq_zero {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u')
    (hzero : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → u' y = 0) :
    ∀ y : ℝ, u y = u 0 := by
  have h01 : ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 := by
    intro x hx
    have hint : IntervalIntegrable u' volume 0 x := hu.deriv_reg.intervalIntegrable_any 0 x
    have hftc := piecewise_ftc B hx.1
      (hu.continuous.continuousOn.mono (Icc_subset_Icc_right hx.2)) hint
      fun y hy hyB ↦ hu.hasDerivAt_off ⟨hy.1, hy.2.trans_le hx.2⟩ hyB
    have hzero_int : ∫ y in (0 : ℝ)..x, u' y = 0 := by
      rw [intervalIntegral.integral_of_le hx.1]
      have hae : u' =ᵐ[volume.restrict (Ioc (0 : ℝ) x)] (0 : ℝ → ℝ) := by
        have hB : (B : Set ℝ)ᶜ ∈ ae volume := B.finite_toSet.countable.ae_notMem volume
        have hxne : ({x} : Set ℝ)ᶜ ∈ ae volume := (Set.countable_singleton x).ae_notMem volume
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae hB, ae_restrict_of_ae hxne] with y hy hyB hyx
        have hy_lt : y < x := lt_of_le_of_ne hy.2 hyx
        exact hzero y ⟨hy.1, hy_lt.trans_le hx.2⟩ hyB
      rw [integral_congr_ae hae]
      simp
    linarith
  intro y
  have hfract : Int.fract y ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
  have hper : u y = u (Int.fract y) := by
    conv_lhs => rw [← Int.floor_add_fract y]
    simpa [add_comm] using hu.periodic.int_mul (Int.floor y) (Int.fract y)
  rw [hper, h01 (Int.fract y) hfract]

/-- A zero-mean piecewise-$C^1$ $1$-periodic function with vanishing derivative off $B$ vanishes
identically on $\mathbb{R}$. -/
theorem eq_zero_of_isPiecewiseC1Periodic_deriv_eq_zero {B : Finset ℝ} {u u' : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u')
    (hzero : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → u' y = 0) (hmean : unitMean u = 0) :
    ∀ y : ℝ, u y = 0 := by
  have hc := eq_const_of_isPiecewiseC1Periodic_deriv_eq_zero hu hzero
  have hu0 : u 0 = 0 := by
    have h1 : unitMean u = u 0 := by
      calc unitMean u = unitMean (fun _ ↦ u 0) := unitMean_congr_Ioo fun y _ ↦ hc y
        _ = u 0 := unitMean_const (u 0)
    linarith
  intro y
  rw [hc y, hu0]

/-- If $(\sigma u')' = 0$ weakly with continuous $1$-periodic flux $\sigma u'$, then $\sigma u'$ is
constant everywhere on $\mathbb{R}$. -/
theorem flux_eq_const_of_deriv_eq_zero {B : Finset ℝ} {F F' : ℝ → ℝ}
    (hF : IsPiecewiseC1Periodic B F F')
    (hzero : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → F' y = 0) :
    ∀ y : ℝ, F y = F 0 :=
  eq_const_of_isPiecewiseC1Periodic_deriv_eq_zero hF hzero

end PeriodicIBP

/-! ### 4. General Flux Cell-Problem Existence and Uniqueness -/

section CellSolver

/-- Antiderivative $y \mapsto \int_0^y f(z)\,\mathrm{d}z$. -/
noncomputable def cellAntideriv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..y, f z

theorem cellAntideriv_def (f : ℝ → ℝ) (y : ℝ) :
    cellAntideriv f y = ∫ z in (0 : ℝ)..y, f z := by
  unfold cellAntideriv; rfl

@[simp]
theorem cellAntideriv_zero (f : ℝ → ℝ) : cellAntideriv f 0 = 0 := by
  simp [cellAntideriv_def]

theorem cellAntideriv_periodic {B : Finset ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseReg B f)
    (hmean : unitMean f = 0) : Function.Periodic (cellAntideriv f) 1 := by
  intro y
  simp only [cellAntideriv_def]
  have h1 : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable
  have h2 : IntervalIntegrable f volume 1 (y + 1) := hf.intervalIntegrable_any 1 (y + 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hmean' : ∫ z in (0 : ℝ)..1, f z = 0 := by simpa [unitMean_def] using hmean
  have hshift : ∫ z in (1 : ℝ)..(y + 1), f z = ∫ z in (0 : ℝ)..y, f z := by
    have hcomp := intervalIntegral.integral_comp_add_right f 1 (a := (0 : ℝ)) (b := y)
    simp only [zero_add] at hcomp
    have hper : (fun x ↦ f (x + 1)) = f := funext hf.periodic
    rw [hper] at hcomp
    exact hcomp.symm
  rw [hmean', zero_add, hshift]

theorem cellAntideriv_continuous {B : Finset ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseReg B f) :
    Continuous (cellAntideriv f) := by
  rw [show cellAntideriv f = fun y ↦ ∫ z in (0 : ℝ)..y, f z from funext (cellAntideriv_def f)]
  exact intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable_any a b) 0

theorem cellAntideriv_hasDerivAt_off {B : Finset ℝ} {f : ℝ → ℝ} (hf : IsPiecewiseReg B f)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hyB : y ∉ B) :
    HasDerivAt (cellAntideriv f) (f y) y := by
  set U : Set ℝ := Ioo (0 : ℝ) 1 \ (B : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.sdiff B.finite_toSet.isClosed
  have hU_cont : ContinuousOn f U :=
    continuousOn_of_forall_continuousAt fun z hz ↦ hf.continuousAt_off hz.1 hz.2
  have hmeas : StronglyMeasurableAtFilter f (𝓝 y) volume :=
    hU_cont.stronglyMeasurableAtFilter hU_open y ⟨hy, hyB⟩
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable_any 0 y) hmeas
    (hf.continuousAt_off hy hyB)
  have heq : cellAntideriv f = fun z ↦ ∫ t in (0 : ℝ)..z, f t := funext (cellAntideriv_def f)
  rwa [heq]

/-- Constant flux integration offset $C$ enforcing $\langle u' \rangle = 0$ for
$\sigma u' + \text{shift} = \int_0^y \text{rhs} + C$. -/
noncomputable def cellFluxConst (σ shift rhs : ℝ → ℝ) : ℝ :=
  -(unitMean (fun y ↦ (σ y)⁻¹))⁻¹ *
    unitMean (fun y ↦ (cellAntideriv rhs y - shift y) * (σ y)⁻¹)

theorem cellFluxConst_def (σ shift rhs : ℝ → ℝ) :
    cellFluxConst σ shift rhs = -(unitMean (fun y ↦ (σ y)⁻¹))⁻¹ *
      unitMean (fun y ↦ (cellAntideriv rhs y - shift y) * (σ y)⁻¹) := by
  unfold cellFluxConst; rfl

/-- Explicit derivative $u'(y) = (\int_0^y \text{rhs} + C - \text{shift}(y)) / \sigma(y)$. -/
noncomputable def cellSolDeriv (σ shift rhs : ℝ → ℝ) (y : ℝ) : ℝ :=
  (cellAntideriv rhs y + cellFluxConst σ shift rhs - shift y) * (σ y)⁻¹

theorem cellSolDeriv_def (σ shift rhs : ℝ → ℝ) (y : ℝ) :
    cellSolDeriv σ shift rhs y =
      (cellAntideriv rhs y + cellFluxConst σ shift rhs - shift y) * (σ y)⁻¹ := by
  unfold cellSolDeriv; rfl

/-- Unshifted primitive $y \mapsto \int_0^y u'(z)\,\mathrm{d}z$. -/
noncomputable def cellSolRaw (σ shift rhs : ℝ → ℝ) (y : ℝ) : ℝ :=
  cellAntideriv (cellSolDeriv σ shift rhs) y

theorem cellSolRaw_def (σ shift rhs : ℝ → ℝ) (y : ℝ) :
    cellSolRaw σ shift rhs y = cellAntideriv (cellSolDeriv σ shift rhs) y := by
  unfold cellSolRaw; rfl

/-- Canonical zero-mean periodic solution to $(\sigma u' + \text{shift})' = \text{rhs}$ on
$[0, 1]$. -/
noncomputable def constructCellSol (σ shift rhs : ℝ → ℝ) (y : ℝ) : ℝ :=
  cellSolRaw σ shift rhs y - unitMean (cellSolRaw σ shift rhs)

theorem constructCellSol_def (σ shift rhs : ℝ → ℝ) (y : ℝ) :
    constructCellSol σ shift rhs y =
      cellSolRaw σ shift rhs y - unitMean (cellSolRaw σ shift rhs) := by
  unfold constructCellSol; rfl

theorem cellSolDeriv_isPiecewiseReg {B : Finset ℝ} {σ shift rhs : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hshift : IsPiecewiseReg B shift)
    (hrhs : IsPiecewiseReg B rhs) (hmean : unitMean rhs = 0) :
    IsPiecewiseReg B (cellSolDeriv σ shift rhs) := by
  have hI : IsPiecewiseReg B (cellAntideriv rhs) :=
    isPiecewiseReg_of_continuous_periodic (cellAntideriv_periodic hrhs hmean)
      (cellAntideriv_continuous hrhs)
  have hnum : IsPiecewiseReg B
      (fun y ↦ cellAntideriv rhs y + cellFluxConst σ shift rhs - shift y) :=
    (hI.add (isPiecewiseReg_const B (cellFluxConst σ shift rhs))).sub hshift
  have heq : cellSolDeriv σ shift rhs =
      fun y ↦ (cellAntideriv rhs y + cellFluxConst σ shift rhs - shift y) * (σ y)⁻¹ :=
    funext (cellSolDeriv_def σ shift rhs)
  rw [heq]
  exact hnum.mul (IsPositiveLaminate.inv_reg hσ)

theorem unitMean_cellSolDeriv_eq_zero {B : Finset ℝ} {σ shift rhs : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hshift : IsPiecewiseReg B shift)
    (hrhs : IsPiecewiseReg B rhs) (hmean : unitMean rhs = 0) :
    unitMean (cellSolDeriv σ shift rhs) = 0 := by
  have hI : IsPiecewiseReg B (cellAntideriv rhs) :=
    isPiecewiseReg_of_continuous_periodic (cellAntideriv_periodic hrhs hmean)
      (cellAntideriv_continuous hrhs)
  have hinv := IsPositiveLaminate.inv_reg hσ
  have h1 : IsPiecewiseReg B (fun y ↦ (cellAntideriv rhs y - shift y) * (σ y)⁻¹) :=
    (hI.sub hshift).mul hinv
  have h2 : IsPiecewiseReg B (fun y ↦ cellFluxConst σ shift rhs * (σ y)⁻¹) :=
    hinv.const_mul (cellFluxConst σ shift rhs)
  have hsplit : cellSolDeriv σ shift rhs =
      fun y ↦ (cellAntideriv rhs y - shift y) * (σ y)⁻¹ +
        cellFluxConst σ shift rhs * (σ y)⁻¹ := by
    ext y
    rw [cellSolDeriv_def]
    ring
  rw [hsplit, unitMean_add h1.intervalIntegrable h2.intervalIntegrable,
    unitMean_smul (cellFluxConst σ shift rhs) (fun y ↦ (σ y)⁻¹), cellFluxConst_def]
  have hpos : unitMean (fun y ↦ (σ y)⁻¹) ≠ 0 := (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
  set A : ℝ := unitMean (fun y ↦ (cellAntideriv rhs y - shift y) * (σ y)⁻¹)
  set D : ℝ := unitMean (fun y ↦ (σ y)⁻¹)
  change A + -D⁻¹ * A * D = 0
  have hD : D ≠ 0 := hpos
  field_simp
  ring

theorem constructCellSol_spec {B : Finset ℝ} {σ shift rhs : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hshift : IsPiecewiseReg B shift)
    (hrhs : IsPiecewiseReg B rhs) (hmean : unitMean rhs = 0) :
    IsPiecewiseC1Periodic B (constructCellSol σ shift rhs) (cellSolDeriv σ shift rhs) ∧
      unitMean (constructCellSol σ shift rhs) = 0 ∧
      IsPiecewiseC1Periodic B
        (fun y ↦ σ y * cellSolDeriv σ shift rhs y + shift y) rhs := by
  have hup := cellSolDeriv_isPiecewiseReg hσ hshift hrhs hmean
  have hup_mean := unitMean_cellSolDeriv_eq_zero hσ hshift hrhs hmean
  have hraw_eq : cellSolRaw σ shift rhs = cellAntideriv (cellSolDeriv σ shift rhs) :=
    funext (cellSolRaw_def σ shift rhs)
  have hraw_per : Function.Periodic (cellSolRaw σ shift rhs) 1 := by
    rw [hraw_eq]; exact cellAntideriv_periodic hup hup_mean
  have hraw_cont : Continuous (cellSolRaw σ shift rhs) := by
    rw [hraw_eq]; exact cellAntideriv_continuous hup
  have hraw_reg : IsPiecewiseReg B (cellSolRaw σ shift rhs) :=
    isPiecewiseReg_of_continuous_periodic hraw_per hraw_cont
  have hsol_eq : constructCellSol σ shift rhs =
      fun y ↦ cellSolRaw σ shift rhs y - unitMean (cellSolRaw σ shift rhs) :=
    funext (constructCellSol_def σ shift rhs)
  have hu_c1 : IsPiecewiseC1Periodic B (constructCellSol σ shift rhs)
      (cellSolDeriv σ shift rhs) := by
    rw [hsol_eq]
    refine ⟨fun y ↦ by simp [hraw_per y],
      hraw_cont.sub continuous_const, hup, fun y hy hyB ↦ ?_⟩
    have hd := (cellAntideriv_hasDerivAt_off hup hy hyB).sub_const
      (unitMean (cellSolRaw σ shift rhs))
    rwa [← hraw_eq] at hd
  have hu_mean : unitMean (constructCellSol σ shift rhs) = 0 := by
    rw [hsol_eq, unitMean_sub hraw_reg.intervalIntegrable intervalIntegrable_const,
      unitMean_const, sub_self]
  have hflux_eq : (fun y ↦ σ y * cellSolDeriv σ shift rhs y + shift y) =
      fun y ↦ cellAntideriv rhs y + cellFluxConst σ shift rhs := by
    ext y
    rw [cellSolDeriv_def]
    have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
    field_simp
    ring
  have hflux_c1 : IsPiecewiseC1Periodic B
      (fun y ↦ σ y * cellSolDeriv σ shift rhs y + shift y) rhs := by
    rw [hflux_eq]
    exact ⟨fun y ↦ by simp [(cellAntideriv_periodic hrhs hmean) y],
      (cellAntideriv_continuous hrhs).add continuous_const, hrhs,
      fun y hy hyB ↦ (cellAntideriv_hasDerivAt_off hrhs hy hyB).add_const _⟩
  exact ⟨hu_c1, hu_mean, hflux_c1⟩

/-- Existence of a zero-mean piecewise-$C^1$ $1$-periodic solution to
$(\sigma u' + \text{shift})' = \text{rhs}$ with continuous $1$-periodic flux. -/
theorem exists_cellSol {B : Finset ℝ} {σ shift rhs : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ) (hshift : IsPiecewiseReg B shift)
    (hrhs : IsPiecewiseReg B rhs) (hmean : unitMean rhs = 0) :
    ∃ u u' : ℝ → ℝ, IsPiecewiseC1Periodic B u u' ∧ unitMean u = 0 ∧
      IsPiecewiseC1Periodic B (fun y ↦ σ y * u' y + shift y) rhs :=
  ⟨constructCellSol σ shift rhs, cellSolDeriv σ shift rhs,
    constructCellSol_spec hσ hshift hrhs hmean⟩

/-- Uniqueness of zero-mean piecewise-$C^1$ $1$-periodic solutions to the cell problem
$(\sigma u' + \text{shift})' = \text{rhs}$. -/
theorem cellSol_unique {B : Finset ℝ} {σ shift rhs u₁ u₁' u₂ u₂' : ℝ → ℝ}
    (hσ : IsPositiveLaminate B σ)
    (hu₁ : IsPiecewiseC1Periodic B u₁ u₁') (hm₁ : unitMean u₁ = 0)
    (hf₁ : IsPiecewiseC1Periodic B (fun y ↦ σ y * u₁' y + shift y) rhs)
    (hu₂ : IsPiecewiseC1Periodic B u₂ u₂') (hm₂ : unitMean u₂ = 0)
    (hf₂ : IsPiecewiseC1Periodic B (fun y ↦ σ y * u₂' y + shift y) rhs) :
    (∀ y : ℝ, u₁ y = u₂ y) ∧ (∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → u₁' y = u₂' y) := by
  have hF_diff : IsPiecewiseC1Periodic B (fun y ↦ σ y * (u₁' y - u₂' y)) (fun _ ↦ 0) := by
    have heq : (fun y ↦ σ y * (u₁' y - u₂' y)) =
        fun y ↦ (σ y * u₁' y + shift y) - (σ y * u₂' y + shift y) := by
      ext y; ring
    have heq0 : (fun _ : ℝ ↦ (0 : ℝ)) = fun y ↦ rhs y - rhs y := by ext y; ring
    rw [heq, heq0]
    exact hf₁.sub hf₂
  have hFc : ∀ y : ℝ, σ y * (u₁' y - u₂' y) = σ 0 * (u₁' 0 - u₂' 0) :=
    flux_eq_const_of_deriv_eq_zero hF_diff fun _ _ _ ↦ rfl
  set C : ℝ := σ 0 * (u₁' 0 - u₂' 0)
  have hdiff_eq : ∀ y : ℝ, u₁' y - u₂' y = C * (σ y)⁻¹ := fun y ↦ by
    have hne : σ y ≠ 0 := IsPositiveLaminate.ne_zero hσ y
    calc u₁' y - u₂' y = (σ y * (u₁' y - u₂' y)) * (σ y)⁻¹ := by field_simp
      _ = C * (σ y)⁻¹ := by rw [hFc y]
  have hmean_diff : unitMean (fun y ↦ u₁' y - u₂' y) = 0 := by
    rw [unitMean_sub hu₁.deriv_reg.intervalIntegrable hu₂.deriv_reg.intervalIntegrable,
      unitMean_deriv_eq_zero hu₁, unitMean_deriv_eq_zero hu₂, sub_zero]
  have hC0 : C = 0 := by
    have heq : unitMean (fun y ↦ u₁' y - u₂' y) = C * unitMean (fun y ↦ (σ y)⁻¹) := by
      simp_rw [hdiff_eq]
      exact unitMean_smul C (fun y ↦ (σ y)⁻¹)
    rw [hmean_diff] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right (IsPositiveLaminate.inv_unitMean_pos hσ).ne'
  have hu_deriv_eq : ∀ y : ℝ, u₁' y = u₂' y := fun y ↦ by
    have h := hdiff_eq y
    rw [hC0, zero_mul, sub_eq_zero] at h
    exact h
  have hu_diff_c1 : IsPiecewiseC1Periodic B (fun y ↦ u₁ y - u₂ y) (fun y ↦ u₁' y - u₂' y) :=
    hu₁.sub hu₂
  have hu_mean_diff : unitMean (fun y ↦ u₁ y - u₂ y) = 0 := by
    rw [unitMean_sub hu₁.toIsPiecewiseReg.intervalIntegrable
      hu₂.toIsPiecewiseReg.intervalIntegrable, hm₁, hm₂, sub_zero]
  have hu_eq : ∀ y : ℝ, u₁ y = u₂ y := fun y ↦
    sub_eq_zero.mp (eq_zero_of_isPiecewiseC1Periodic_deriv_eq_zero hu_diff_c1
      (fun y _ _ ↦ by simp [hu_deriv_eq y]) hu_mean_diff y)
  exact ⟨hu_eq, fun y _ _ ↦ hu_deriv_eq y⟩

end CellSolver

/-! ### 5. Weighted Variance Positivity and Constant Characterization -/

section Variance

/-- Weighted variance identity: when $\langle w \rangle = 1$,
$\langle f^2 w \rangle - \langle f w \rangle^2 = \langle (f - \langle f w \rangle)^2 w \rangle$. -/
theorem unitMean_weighted_sq_sub_sq_eq {B : Finset ℝ} {f w : ℝ → ℝ}
    (hf : IsPiecewiseReg B f) (hw : IsPiecewiseReg B w) (hw_mean : unitMean w = 1) :
    unitMean (fun y ↦ f y ^ 2 * w y) - (unitMean (fun y ↦ f y * w y)) ^ 2 =
      unitMean (fun y ↦ (f y - unitMean (fun z ↦ f z * w z)) ^ 2 * w y) := by
  set c : ℝ := unitMean (fun z ↦ f z * w z)
  have hf2w : IntervalIntegrable (fun y ↦ f y ^ 2 * w y) volume 0 1 :=
    (hf.sq.mul hw).intervalIntegrable
  have hfw : IntervalIntegrable (fun y ↦ f y * w y) volume 0 1 :=
    (hf.mul hw).intervalIntegrable
  have hc2w : IntervalIntegrable (fun y ↦ c ^ 2 * w y) volume 0 1 :=
    (hw.const_mul (c ^ 2)).intervalIntegrable
  have h2cfw : IntervalIntegrable (fun y ↦ 2 * c * (f y * w y)) volume 0 1 :=
    ((hf.mul hw).const_mul (2 * c)).intervalIntegrable
  have hexp : (fun y ↦ (f y - c) ^ 2 * w y) =
      fun y ↦ f y ^ 2 * w y - 2 * c * (f y * w y) + c ^ 2 * w y := by
    ext y; ring
  rw [hexp, unitMean_add (hf2w.sub h2cfw) hc2w, unitMean_sub hf2w h2cfw,
    unitMean_smul (2 * c) (fun y ↦ f y * w y), unitMean_smul (c ^ 2) w, hw_mean]
  change unitMean (fun y ↦ f y ^ 2 * w y) - c ^ 2 =
    unitMean (fun y ↦ f y ^ 2 * w y) - 2 * c * c + c ^ 2 * 1
  ring

/-- Weighted Cauchy–Schwarz inequality on $[0, 1]$ for $\langle w \rangle = 1$, $w \ge 0$. -/
theorem unitMean_sq_weighted_le {B : Finset ℝ} {f w : ℝ → ℝ}
    (hf : IsPiecewiseReg B f) (hw : IsPiecewiseReg B w)
    (hw_nn : ∀ y, 0 ≤ w y) (hw_mean : unitMean w = 1) :
    (unitMean (fun y ↦ f y * w y)) ^ 2 ≤ unitMean (fun y ↦ f y ^ 2 * w y) := by
  have hnn : 0 ≤ unitMean (fun y ↦ (f y - unitMean (fun z ↦ f z * w z)) ^ 2 * w y) :=
    unitMean_nonneg fun y _ ↦ mul_nonneg (sq_nonneg _) (hw_nn y)
  linarith [unitMean_weighted_sq_sub_sq_eq hf hw hw_mean]

/-- Equality in weighted Cauchy–Schwarz characterizes constant continuous $f$. -/
theorem unitMean_weighted_variance_eq_zero_iff {B : Finset ℝ} {f w : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f 1) (hw : IsPositiveLaminate B w)
    (hw_mean : unitMean w = 1) :
    unitMean (fun y ↦ f y ^ 2 * w y) - (unitMean (fun y ↦ f y * w y)) ^ 2 = 0 ↔
      ∀ y : ℝ, f y = unitMean (fun z ↦ f z * w z) := by
  have hf_reg : IsPiecewiseReg B f := isPiecewiseReg_of_continuous_periodic hf_per hf_cont
  have hw_reg : IsPiecewiseReg B w := IsPositiveLaminate.reg hw
  set c : ℝ := unitMean (fun z ↦ f z * w z)
  rw [unitMean_weighted_sq_sub_sq_eq hf_reg hw_reg hw_mean]
  constructor
  · intro hzero
    obtain ⟨_, m, hm, hle⟩ := hw
    have hsq_le : unitMean (fun y ↦ m * (f y - c) ^ 2) ≤
        unitMean (fun y ↦ (f y - c) ^ 2 * w y) := by
      rw [unitMean_def, unitMean_def]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((hf_reg.sub (isPiecewiseReg_const B c)).sq.const_mul m).intervalIntegrable
        ((hf_reg.sub (isPiecewiseReg_const B c)).sq.mul hw_reg).intervalIntegrable
        fun y _ ↦ ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hle y) (sq_nonneg _)
    have hm_nn : 0 ≤ unitMean (fun y ↦ (f y - c) ^ 2) :=
      unitMean_nonneg fun _ _ ↦ sq_nonneg _
    rw [hzero, unitMean_smul] at hsq_le
    have hsq0 : unitMean (fun y ↦ (f y - c) ^ 2) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_le hm) hm_nn
    have hcont_sq : Continuous (fun y ↦ (f y - c) ^ 2) :=
      (hf_cont.sub continuous_const).pow 2
    have hzero_Icc : ∀ y ∈ Icc (0 : ℝ) 1, (f y - c) ^ 2 = 0 := by
      intro y hy
      by_contra hne
      have hpos : 0 < (f y - c) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.continuousAt_iff.mp hcont_sq.continuousAt ((f y - c) ^ 2 / 2) (half_pos hpos)
      set a' : ℝ := max 0 (y - δ / 2)
      set b' : ℝ := min 1 (y + δ / 2)
      have ha : a' < b' :=
        lt_min (max_lt zero_lt_one (by linarith [hy.2, half_pos hδ]))
          (max_lt (by linarith [hy.1, half_pos hδ]) (by linarith [half_pos hδ]))
      have ha0 : 0 ≤ a' := le_max_left 0 (y - δ / 2)
      have hb1 : b' ≤ 1 := min_le_left 1 (y + δ / 2)
      have hlb : ∀ z ∈ Icc a' b', (f y - c) ^ 2 / 2 ≤ (f z - c) ^ 2 := fun z hz ↦ by
        have hdz : dist z y < δ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          have h1 : y - δ / 2 ≤ z := (le_max_right 0 (y - δ / 2)).trans hz.1
          have h2 : z ≤ y + δ / 2 := hz.2.trans (min_le_right 1 (y + δ / 2))
          exact ⟨by linarith, by linarith⟩
        have hdist : dist ((f z - c) ^ 2) ((f y - c) ^ 2) < (f y - c) ^ 2 / 2 := hball hdz
        rw [Real.dist_eq, abs_sub_lt_iff] at hdist
        linarith
      have hsub_int : (b' - a') * ((f y - c) ^ 2 / 2) ≤
          ∫ z in a'..b', (f z - c) ^ 2 := by
        have h1 := intervalIntegral.integral_mono_on ha.le (intervalIntegrable_const (μ := volume))
          (hcont_sq.intervalIntegrable a' b') hlb
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc] using h1
      have hle_full : ∫ z in a'..b', (f z - c) ^ 2 ≤ ∫ z in (0 : ℝ)..1, (f z - c) ^ 2 := by
        have h01 : ∫ z in (0 : ℝ)..1, (f z - c) ^ 2 =
            (∫ z in (0 : ℝ)..a', (f z - c) ^ 2) + (∫ z in a'..b', (f z - c) ^ 2) +
              (∫ z in b'..1, (f z - c) ^ 2) := by
          have hA := intervalIntegral.integral_add_adjacent_intervals
            (hcont_sq.intervalIntegrable (μ := volume) 0 a')
            (hcont_sq.intervalIntegrable (μ := volume) a' b')
          have hB := intervalIntegral.integral_add_adjacent_intervals
            (hcont_sq.intervalIntegrable (μ := volume) 0 b')
            (hcont_sq.intervalIntegrable (μ := volume) b' 1)
          linarith
        have hp1 : 0 ≤ ∫ z in (0 : ℝ)..a', (f z - c) ^ 2 :=
          intervalIntegral.integral_nonneg ha0 fun _ _ ↦ sq_nonneg _
        have hp2 : 0 ≤ ∫ z in b'..1, (f z - c) ^ 2 :=
          intervalIntegral.integral_nonneg hb1 fun _ _ ↦ sq_nonneg _
        linarith
      have hpos_rhs : 0 < (b' - a') * ((f y - c) ^ 2 / 2) :=
        mul_pos (sub_pos.mpr ha) (half_pos hpos)
      rw [unitMean_def] at hsq0
      linarith
    intro y
    have hy := hzero_Icc (Int.fract y) ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩
    have hf_eq : f y = f (Int.fract y) := by
      conv_lhs => rw [← Int.floor_add_fract y]
      simpa [add_comm] using hf_per.int_mul (Int.floor y) (Int.fract y)
    rw [hf_eq]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy)
  · intro hconst
    have hz : (fun y ↦ (f y - c) ^ 2 * w y) = fun _ ↦ 0 := by
      ext y; simp [hconst y]
    rw [hz, unitMean_zero]

/-- An unweighted zero-mean continuous $1$-periodic function has $\langle u^2 \rangle = 0$
if and only if $u \equiv 0$. -/
theorem unitMean_sq_eq_zero_iff {u : ℝ → ℝ} (hu_cont : Continuous u)
    (hu_per : Function.Periodic u 1) (hu_mean : unitMean u = 0) :
    unitMean (fun y ↦ u y ^ 2) = 0 ↔ ∀ y : ℝ, u y = 0 := by
  have h1 := unitMean_weighted_variance_eq_zero_iff (B := ∅) hu_cont hu_per
    (isPositiveLaminate_const ∅ zero_lt_one) (unitMean_const 1)
  simpa [hu_mean] using h1

/-- If $u$ is piecewise-$C^1$ $1$-periodic with $\langle u \rangle = 0$ and its derivative $u'$
equals $g$ on $(0, 1) \setminus B$, then $\langle u^2 \rangle = 0$ implies $g$ vanishes on
$(0, 1) \setminus B$. -/
theorem deriv_eq_zero_of_unitMean_sq_eq_zero {B : Finset ℝ} {u u' g : ℝ → ℝ}
    (hu : IsPiecewiseC1Periodic B u u') (hmean : unitMean u = 0)
    (hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → u' y = g y)
    (hsq : unitMean (fun y ↦ u y ^ 2) = 0) :
    ∀ y ∈ Ioo (0 : ℝ) 1, y ∉ B → g y = 0 := by
  have hu0 : ∀ y : ℝ, u y = 0 := (unitMean_sq_eq_zero_iff hu.continuous hu.periodic hmean).mp hsq
  intro y hy hyB
  have hd : HasDerivAt u (u' y) y := hu.hasDerivAt_off hy hyB
  have hconst : u = fun _ ↦ (0 : ℝ) := funext hu0
  rw [hconst] at hd
  have h0 : u' y = 0 := ((hasDerivAt_const y (0 : ℝ)).unique hd).symm
  rw [← hderiv y hy hyB, h0]

end Variance

end Papers.arxiv_2407_08456
