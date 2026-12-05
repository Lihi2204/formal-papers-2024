module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v1),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03256.GeneralizationPolyhedral

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Excess Regret Bounds for Perturbation Gradient ERM

Expected decision risk, best-in-class excess regret (`ERegret`), tuned bandwidth selection, and
finite-sample expected excess-regret bounds for empirical PGB minimizers over general compact
feasible sets and compact convex polyhedral feasible sets for Michael Huang and Vishal Gupta,
*Decision-Focused Learning with Directional Gradients* (`arXiv:2402.03256v1`).

## Main declarations

* `Papers.«arxiv-2402.03256».expectedDecisionLoss`,
  `Papers.«arxiv-2402.03256».decisionRegret`, and
  `Papers.«arxiv-2402.03256».excessRegret`: expected downstream decision loss
  `E[trueDecisionLoss π (f (X ω)) (Y ω)]`, regret relative to `fStar`, and best-in-class excess
  regret over `ℱ`.
* `Papers.«arxiv-2402.03256».isMinOn_decisionRegret_iff`,
  `Papers.«arxiv-2402.03256».abs_expectedDecisionLoss_le`,
  `Papers.«arxiv-2402.03256».excessRegret_nonneg`,
  `Papers.«arxiv-2402.03256».excessRegret_le_two_mul_B`,
  `Papers.«arxiv-2402.03256».excessRegret_eq_sub_of_isMinOn`,
  `Papers.«arxiv-2402.03256».excessRegret_erm_le_two_mul_sup_of_bdd`, and
  `Papers.«arxiv-2402.03256».excessRegret_erm_le_two_mul_sup`: equivalence between regret
  minimization and expected decision loss minimization, boundedness, nonnegativity,
  oracle-minimizer equality, and ERM uniform-deviation reduction for excess regret.
* `Papers.«arxiv-2402.03256».tunedBandwidthGeneral`: tuned PGB bandwidth `h_n ∈ (0, 1 / L)` for
  the general feasible-set excess-regret theorem.
* `Papers.«arxiv-2402.03256».expected_excessRegret_general`,
  `Papers.«arxiv-2402.03256».expected_excessRegret_general_of_one_le`, and
  `Papers.«arxiv-2402.03256».expected_excessRegret_general_of_envelope`: expected excess-regret
  bound for general compact `Z` (sharp `B √(L ℜ^n(ℱ)) + B / √n` form, `1 ≤ B` corollary, and
  envelope specialization).
* `Papers.«arxiv-2402.03256».expected_excessRegret_polyhedral`: expected excess-regret bound for
  compact convex polyhedral `Z` (`ERegret ≤ C B √(ν log(|Z_∠| + 1) / n)` valid for all
  `ν : ℕ`, including `ν = 0`, and any optimal plug-in policy `π`).

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v1`):

* `\label{eq:TrueLoss}` (`1_Main.tex:175-178`): `decisionRegret`, `isMinOn_decisionRegret_iff`.
* `\label{thm:ExcessRegret}` (`1_Main.tex:641-673, 1579-1670`): `expectedDecisionLoss`,
  `excessRegret`, `tunedBandwidthGeneral`, `expected_excessRegret_general`,
  `expected_excessRegret_general_of_one_le`, `expected_excessRegret_polyhedral`.

## Formalization notes

Two discrepancies in `\label{thm:ExcessRegret}` (`arXiv:2402.03256v1`) are addressed:

1. In `\label{thm:ExcessRegret}` part (i) (`1_Main.tex:664`), substituting the `B^2 / h` factor
   from `\label{thm:gen-bound-all}` gives `√(B^3 L ℜ^n(ℱ))` instead of `B √(L ℜ^n(ℱ))`, which
   under-estimates the true linear-in-`B` scaling as `B → 0+`. We prove the sharp
   `B √(L ℜ^n(ℱ)) + B / √n` bound for all `B > 0`, and recover `√(B^3 L ℜ^n(ℱ)) + B / √n` as
   a corollary under `1 ≤ B`.
2. In `\label{thm:ExcessRegret}` (`1_Main.tex:650-673`), the statement posits an arbitrary fixed
   `h < 1 / L` while the proof tunes `h` as a function of `n` (`h_n ∈ (0, 1 / L)`). Keeping `h`
   fixed independent of `n` can cause non-vanishing excess regret; accordingly,
   `expected_excessRegret_general` and `expected_excessRegret_polyhedral` state the tuned
   bandwidths explicitly (`tunedBandwidthGeneral` and `1 / (2 * L * √n)`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Expected decision loss, excess regret, and ERM reduction -/

section ExcessRegretDefs

/-- Expected downstream true decision loss `E[trueDecisionLoss π (f (X ω)) (Y ω)]`. -/
def expectedDecisionLoss {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : α → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ

/-- Definitional unfolding for `expectedDecisionLoss`. -/
theorem expectedDecisionLoss_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : α → EuclideanSpace ℝ (Fin d)) :
    expectedDecisionLoss μ X Y π f = ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ := rfl

@[simp]
theorem expectedDecisionLoss_apply {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : α → EuclideanSpace ℝ (Fin d)) :
    expectedDecisionLoss μ X Y π f = ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ := rfl

/-- Decision regret of `f` relative to a reference predictor `fStar` (such as `E[Y | X]`):
`expectedDecisionLoss μ X Y π f - expectedDecisionLoss μ X Y π fStar`. -/
def decisionRegret {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar f : α → EuclideanSpace ℝ (Fin d)) : ℝ :=
  expectedDecisionLoss μ X Y π f - expectedDecisionLoss μ X Y π fStar

/-- Definitional unfolding for `decisionRegret`. -/
theorem decisionRegret_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar f : α → EuclideanSpace ℝ (Fin d)) :
    decisionRegret μ X Y π fStar f =
      expectedDecisionLoss μ X Y π f - expectedDecisionLoss μ X Y π fStar := rfl

@[simp]
theorem decisionRegret_apply {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (fStar f : α → EuclideanSpace ℝ (Fin d)) :
    decisionRegret μ X Y π fStar f =
      expectedDecisionLoss μ X Y π f - expectedDecisionLoss μ X Y π fStar := rfl

/-- Minimizing `decisionRegret` over `ℱ` is equivalent to minimizing `expectedDecisionLoss` over
`ℱ` (`\label{eq:TrueLoss}`, `1_Main.tex:175-178`). -/
theorem isMinOn_decisionRegret_iff {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d)))
    (fStar f : α → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (decisionRegret μ X Y π fStar) ℱ f ↔
      IsMinOn (expectedDecisionLoss μ X Y π) ℱ f := by
  simp only [isMinOn_iff, decisionRegret_apply]
  exact ⟨fun h g hg ↦ by linarith [h g hg], fun h g hg ↦ by linarith [h g hg]⟩

/-- Best-in-class excess regret of `f` over `ℱ`:
`expectedDecisionLoss μ X Y π f - sInf (expectedDecisionLoss μ X Y π '' ℱ)`. -/
def excessRegret {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (f : α → EuclideanSpace ℝ (Fin d)) : ℝ :=
  expectedDecisionLoss μ X Y π f - sInf (expectedDecisionLoss μ X Y π '' ℱ)

/-- Definitional unfolding for `excessRegret`. -/
theorem excessRegret_def {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (f : α → EuclideanSpace ℝ (Fin d)) :
    excessRegret μ X Y π ℱ f =
      expectedDecisionLoss μ X Y π f - sInf (expectedDecisionLoss μ X Y π '' ℱ) := rfl

@[simp]
theorem excessRegret_apply {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℱ : Set (α → EuclideanSpace ℝ (Fin d))) (f : α → EuclideanSpace ℝ (Fin d)) :
    excessRegret μ X Y π ℱ f =
      expectedDecisionLoss μ X Y π f - sInf (expectedDecisionLoss μ X Y π '' ℱ) := rfl

/-- Uniform bound `|expectedDecisionLoss μ X Y π f| ≤ B` under bounded `Z`, a.e. unit-bounded
`Y`, and measurability of `X`, `Y`, `π`, and `f`. -/
theorem abs_expectedDecisionLoss_le {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))}
    {B : ℝ} (hZ : HasBoundedFeasibleSet Z B) {X : Ω → α} (hX_meas : Measurable X)
    {Y : Ω → EuclideanSpace ℝ (Fin d)} (hY_meas : Measurable Y)
    (hY_bnd : HasUnitBoundedResponse μ Y)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) {f : α → EuclideanSpace ℝ (Fin d)} (hf_meas : Measurable f) :
    |expectedDecisionLoss μ X Y π f| ≤ B := by
  have hB : 0 ≤ B := hZ.2.2.1.le
  have hloss_meas : AEStronglyMeasurable
      (fun ω ↦ trueDecisionLoss π (f (X ω)) (Y ω)) μ :=
    (continuous_inner.measurable.comp
      (hY_meas.prodMk (hπ_meas.comp (hf_meas.comp hX_meas)))).aestronglyMeasurable
  have hbound_ae : ∀ᵐ ω ∂μ, ‖trueDecisionLoss π (f (X ω)) (Y ω)‖ ≤ B := by
    filter_upwards [hY_bnd] with ω hω
    rw [Real.norm_eq_abs, trueDecisionLoss_apply]
    exact (abs_real_inner_le_norm (Y ω) (π (f (X ω)))).trans
      ((mul_le_mul hω (hZ.2.2.2 _ (hπ (f (X ω))).1) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul B))
  have hloss_int : Integrable (fun ω ↦ trueDecisionLoss π (f (X ω)) (Y ω)) μ :=
    Integrable.of_bound hloss_meas B hbound_ae
  rw [expectedDecisionLoss_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ ω, ‖trueDecisionLoss π (f (X ω)) (Y ω)‖ ∂μ
      ≤ ∫ _ : Ω, B ∂μ := integral_mono_ae hloss_int.norm (integrable_const B) hbound_ae
    _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- When every `g ∈ ℱ` satisfies `-B ≤ expectedDecisionLoss μ X Y π g`, `excessRegret` is
nonnegative on `ℱ`. -/
theorem excessRegret_nonneg {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hbdd : ∀ g ∈ ℱ, -B ≤ expectedDecisionLoss μ X Y π g)
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ) :
    0 ≤ excessRegret μ X Y π ℱ f := by
  have hbd : BddBelow (expectedDecisionLoss μ X Y π '' ℱ) :=
    ⟨-B, fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ hbdd g hg⟩
  rw [excessRegret_apply, sub_nonneg]
  exact csInf_le hbd (mem_image_of_mem _ hf)

/-- When every `g ∈ ℱ` satisfies `|expectedDecisionLoss μ X Y π g| ≤ B`, `excessRegret` on `ℱ`
is bounded above by `2 * B`. -/
theorem excessRegret_le_two_mul_B {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {B : ℝ}
    (hbdd : ∀ g ∈ ℱ, |expectedDecisionLoss μ X Y π g| ≤ B)
    {f : α → EuclideanSpace ℝ (Fin d)} (hf : f ∈ ℱ) :
    excessRegret μ X Y π ℱ f ≤ 2 * B := by
  have hne : ℱ.Nonempty := ⟨f, hf⟩
  have hlo : -B ≤ sInf (expectedDecisionLoss μ X Y π '' ℱ) :=
    le_csInf (hne.image _) fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ (abs_le.mp (hbdd g hg)).1
  have hhi : expectedDecisionLoss μ X Y π f ≤ B := (abs_le.mp (hbdd f hf)).2
  rw [excessRegret_apply]
  linarith

/-- If `fOR ∈ ℱ` minimizes `expectedDecisionLoss μ X Y π` over `ℱ`, then `excessRegret` agrees
with `expectedDecisionLoss μ X Y π f - expectedDecisionLoss μ X Y π fOR`. -/
theorem excessRegret_eq_sub_of_isMinOn {Ω α : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d : ℕ}
    (X : Ω → α) (Y : Ω → EuclideanSpace ℝ (Fin d))
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} {fOR : α → EuclideanSpace ℝ (Fin d)}
    (hfOR_mem : fOR ∈ ℱ) (hfOR_min : IsMinOn (expectedDecisionLoss μ X Y π) ℱ fOR)
    (f : α → EuclideanSpace ℝ (Fin d)) :
    excessRegret μ X Y π ℱ f =
      expectedDecisionLoss μ X Y π f - expectedDecisionLoss μ X Y π fOR := by
  have hleast : IsLeast (expectedDecisionLoss μ X Y π '' ℱ) (expectedDecisionLoss μ X Y π fOR) :=
    ⟨mem_image_of_mem _ hfOR_mem, fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ hfOR_min hg⟩
  rw [excessRegret_apply, hleast.csInf_eq]

/-- Fundamental ERM regret reduction assuming uniform boundedness of `expectedDecisionLoss` on `ℱ`:
any empirical minimizer `fhat ∈ ℱ` of PGB surrogate risk on `ωs` has excess regret at most twice
the uniform discrepancy between empirical PGB risk and expected true decision loss over `ℱ`. -/
theorem excessRegret_erm_le_two_mul_sup_of_bdd {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d n : ℕ} {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} {Y : Ω → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hℱne : ℱ.Nonempty)
    (hloss_bdd : ∀ f ∈ ℱ, |expectedDecisionLoss μ X Y π f| ≤ B)
    {h : ℝ} (hh : 0 < h) (ωs : Fin n → Ω)
    {fhat : α → EuclideanSpace ℝ (Fin d)} (hfhat_mem : fhat ∈ ℱ)
    (hfhat_min : ∀ f ∈ ℱ,
      (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat (X (ωs i))) (Y (ωs i)) ≤
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) :
    excessRegret μ X Y π ℱ fhat ≤
      2 * sSup ((fun f ↦
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          expectedDecisionLoss μ X Y π f|) '' ℱ) := by
  let empPGB (f : α → EuclideanSpace ℝ (Fin d)) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))
  let S : ℝ := sSup ((fun f ↦ |empPGB f - expectedDecisionLoss μ X Y π f|) '' ℱ)
  have hB : 0 ≤ B := hZ.2.2.1.le
  have hbd : BddAbove ((fun f ↦ |empPGB f - expectedDecisionLoss μ X Y π f|) '' ℱ) := by
    refine ⟨(n : ℝ)⁻¹ * ∑ i : Fin n, B * ‖Y (ωs i)‖ + B, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hemp_bd : |empPGB f| ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, B * ‖Y (ωs i)‖ := by
      dsimp only [empPGB]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ abs_pgbLoss_le hZ hh (f (X (ωs i))) (Y (ωs i))))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact (abs_sub _ _).trans (add_le_add hemp_bd (hloss_bdd f hf))
  have h_le : ∀ f ∈ ℱ,
      expectedDecisionLoss μ X Y π fhat - 2 * S ≤ expectedDecisionLoss μ X Y π f := fun f hf ↦ by
    have h1 : expectedDecisionLoss μ X Y π fhat - empPGB fhat ≤ S :=
      ((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans
        (le_csSup hbd (mem_image_of_mem _ hfhat_mem))
    have h2 : empPGB f - expectedDecisionLoss μ X Y π f ≤ S :=
      (le_abs_self _).trans (le_csSup hbd (mem_image_of_mem _ hf))
    have h3 : empPGB fhat ≤ empPGB f := hfhat_min f hf
    linarith
  have hinf : expectedDecisionLoss μ X Y π fhat - 2 * S ≤
      sInf (expectedDecisionLoss μ X Y π '' ℱ) :=
    le_csInf (hℱne.image _) fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ h_le f hf
  rw [excessRegret_apply]
  linarith

/-- Fundamental ERM regret reduction: any empirical minimizer `fhat ∈ ℱ` of PGB surrogate risk on
`ωs` has excess regret at most twice the uniform discrepancy between empirical PGB risk and
expected true decision loss over `ℱ`. -/
theorem excessRegret_erm_le_two_mul_sup {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hℱne : ℱ.Nonempty)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) {h : ℝ} (hh : 0 < h) (ωs : Fin n → Ω)
    {fhat : α → EuclideanSpace ℝ (Fin d)} (hfhat_mem : fhat ∈ ℱ)
    (hfhat_min : ∀ f ∈ ℱ,
      (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat (X (ωs i))) (Y (ωs i)) ≤
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) :
    excessRegret μ X Y π ℱ fhat ≤
      2 * sSup ((fun f ↦
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
          expectedDecisionLoss μ X Y π f|) '' ℱ) :=
  excessRegret_erm_le_two_mul_sup_of_bdd hZ hℱne
    (fun f hf ↦ abs_expectedDecisionLoss_le hZ hX_meas hY_meas hY_bnd hπ hπ_meas
      (hℱ_meas f hf))
    hh ωs hfhat_mem hfhat_min

end ExcessRegretDefs

/-! ### Tuned bandwidth and expected excess-regret bounds -/

section ExcessRegretTheorems

/-- Tuned PGB bandwidth `h_n = min (max √(r / L) (1 / (2 * L * √n))) (1 / (2 * L))` used in the
general feasible-set excess-regret bound. -/
def tunedBandwidthGeneral (L r : ℝ) (n : ℕ) : ℝ :=
  min (max (√(r / L)) (1 / (2 * L * √(n : ℝ)))) (1 / (2 * L))

/-- Definitional unfolding for `tunedBandwidthGeneral`. -/
theorem tunedBandwidthGeneral_def (L r : ℝ) (n : ℕ) :
    tunedBandwidthGeneral L r n =
      min (max (√(r / L)) (1 / (2 * L * √(n : ℝ)))) (1 / (2 * L)) := rfl

/-- Positivity of `tunedBandwidthGeneral L r n` for `0 < L` and `0 < n`. -/
theorem tunedBandwidthGeneral_pos {L : ℝ} (hL : 0 < L) (r : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < tunedBandwidthGeneral L r n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 0 < 1 / (2 * L * √(n : ℝ)) := by positivity
  have h2 : 0 < 1 / (2 * L) := by positivity
  exact lt_min (lt_of_lt_of_le h1 (le_max_right _ _)) h2

/-- Strict upper bound `tunedBandwidthGeneral L r n < 1 / L` for `0 < L`. -/
theorem tunedBandwidthGeneral_lt_inv {L : ℝ} (hL : 0 < L) (r : ℝ) (n : ℕ) :
    tunedBandwidthGeneral L r n < 1 / L := by
  have h1 : tunedBandwidthGeneral L r n ≤ 1 / (2 * L) := min_le_right _ _
  have h2 : 1 / (2 * L) < 1 / L := one_div_lt_one_div_of_lt hL (by linarith)
  exact h1.trans_lt h2

/-- Expected excess-regret bound for general compact feasible sets without an integrable envelope
assumption, with sharp `B * √(L * ℜ^n(ℱ)) + B / √n` scaling valid for all `B > 0`. -/
theorem expected_excessRegret_general {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hℱne : ℱ.Nonempty) {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C)
    (hRad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X))
    {fhat : (Fin n → Ω) → α → EuclideanSpace ℝ (Fin d)}
    (hfhat_mem : ∀ ωs, fhat ωs ∈ ℱ)
    (hfhat_min :
      let h := tunedBandwidthGeneral L
        (multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) n
      ∀ ωs, ∀ f ∈ ℱ,
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (X (ωs i))) (Y (ωs i)) ≤
          (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)))
    (hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat ωs)) (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      24 * (B * √(L * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) +
        B / √(n : ℝ)) := by
  have hB : 0 < B := hZ.2.2.1
  have hL : 0 < L := hcond.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let r : ℝ := multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ
  let h : ℝ := tunedBandwidthGeneral L r n
  have hh : 0 < h := tunedBandwidthGeneral_pos hL r hn
  have hhL : h < 1 / L := tunedBandwidthGeneral_lt_inv hL r n
  have hreg_meas : AEStronglyMeasurable
      (fun ωs ↦ excessRegret μ X Y π ℱ (fhat ωs)) Pn :=
    hfhat_meas.sub aestronglyMeasurable_const
  have hreg_bd : ∀ ωs, |excessRegret μ X Y π ℱ (fhat ωs)| ≤ 2 * B := fun ωs ↦ by
    have hnn := excessRegret_nonneg μ X Y π (fun g hg ↦ (abs_le.mp
      (abs_expectedDecisionLoss_le hZ hX_meas hY_meas hY_bnd hπ hπ_meas (hℱ_meas g hg))).1)
      (hfhat_mem ωs)
    have hle := excessRegret_le_two_mul_B μ X Y π (fun g hg ↦
      abs_expectedDecisionLoss_le hZ hX_meas hY_meas hY_bnd hπ hπ_meas (hℱ_meas g hg))
      (hfhat_mem ωs)
    rw [abs_of_nonneg hnn]
    exact hle
  have hreg_int : Integrable (fun ωs ↦ excessRegret μ X Y π ℱ (fhat ωs)) Pn :=
    Integrable.of_bound hreg_meas (2 * B) (ae_of_all Pn fun ωs ↦
      (Real.norm_eq_abs _).trans_le (hreg_bd ωs))
  have hr_nn : 0 ≤ r := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hpop := populationRademacherComplexity_pgbClip_le hn hZ hX_meas hY_meas hsep hℱ_meas
      hℱ_bdd hRad_int hh
    have hp : 0 ≤ populationRademacherComplexity (Fin n) μ (pgbClip Z h X Y '' ℱ) := by
      rw [populationRademacherComplexity_def]
      refine integral_nonneg fun ωs ↦ empiricalRademacherComplexity_nonneg ⟨B, ?_⟩
      rintro _ ⟨f, _, rfl⟩ i
      exact abs_pgbClip_le hZ hh X Y f (ωs i)
    exact nonneg_of_mul_nonneg_right (hp.trans hpop) (by positivity)
  rcases le_or_gt (1 / (2 * L)) (√(r / L)) with h_large | h_small
  · have h_one_le : 1 ≤ 2 * √(L * r) := by
      have hsq : 1 / (4 * L ^ 2) ≤ r / L := by
        have h1 : (1 / (2 * L)) ^ 2 ≤ (√(r / L)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h_large 2
        rw [Real.sq_sqrt (div_nonneg hr_nn hL.le)] at h1
        linarith [show (1 / (2 * L)) ^ 2 = 1 / (4 * L ^ 2) by ring]
      have hLr : 1 / 4 ≤ L * r := by
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ L ^ 2)
        have h1 : L ^ 2 * (1 / (4 * L ^ 2)) = 1 / 4 := by field_simp [hL.ne']
        have h2 : L ^ 2 * (r / L) = L * r := by field_simp [hL.ne']
        linarith
      have hsq2 : 1 / 2 ≤ √(L * r) := by
        calc (1 / 2 : ℝ) = √((1 / 2) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ √(L * r) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have h_int_le : ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂Pn ≤ 2 * B := by
      have hconst : ∫ _ : Fin n → Ω, (2 * B) ∂Pn = 2 * B := by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact (integral_mono hreg_int (integrable_const (2 * B)) fun ωs ↦
        (le_abs_self _).trans (hreg_bd ωs)).trans_eq hconst
    calc ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂Pn
        ≤ 2 * B := h_int_le
      _ ≤ 2 * B * (2 * √(L * r)) := le_mul_of_one_le_right (by positivity) h_one_le
      _ = 4 * (B * √(L * r)) := by ring
      _ ≤ 24 * (B * √(L * r) + B / √(n : ℝ)) := by
          have h1 : 0 ≤ B * √(L * r) := by positivity
          have h2 : 0 ≤ B / √(n : ℝ) := by positivity
          linarith
  · have hmax_le : max (√(r / L)) (1 / (2 * L * √(n : ℝ))) ≤ 1 / (2 * L) := by
      refine max_le h_small.le ?_
      have hn1 : (1 : ℝ) ≤ √(n : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hh_eq : h = max (√(r / L)) (1 / (2 * L * √(n : ℝ))) :=
      min_eq_left hmax_le
    have hBLh : B * L * h ≤ B * √(L * r) + B / √(n : ℝ) := by
      have hh_sum : h ≤ √(r / L) + 1 / (2 * L * √(n : ℝ)) := by
        rw [hh_eq]
        exact max_le (le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (Real.sqrt_nonneg _))
      have h1 : B * L * √(r / L) = B * √(L * r) := by
        have hsqrt_eq : L * √(r / L) = √(L * r) := by
          calc L * √(r / L) = √(L ^ 2) * √(r / L) := by rw [Real.sqrt_sq hL.le]
            _ = √(L ^ 2 * (r / L)) := (Real.sqrt_mul (sq_nonneg L) (r / L)).symm
            _ = √(L * r) := by congr 1; field_simp [hL.ne']
        rw [mul_assoc, hsqrt_eq]
      have h2 : B * L * (1 / (2 * L * √(n : ℝ))) ≤ B / √(n : ℝ) := by
        have heq : B * L * (1 / (2 * L * √(n : ℝ))) = (1 / 2) * (B / √(n : ℝ)) := by
          field_simp [hL.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        rw [heq]
        linarith [show 0 ≤ B / √(n : ℝ) by positivity]
      calc B * L * h ≤ B * L * (√(r / L) + 1 / (2 * L * √(n : ℝ))) :=
            mul_le_mul_of_nonneg_left hh_sum (by positivity)
        _ = B * L * √(r / L) + B * L * (1 / (2 * L * √(n : ℝ))) := by ring
        _ ≤ B * √(L * r) + B / √(n : ℝ) := add_le_add (le_of_eq h1) h2
    have hBhr : (B / h) * r ≤ B * √(L * r) := by
      rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
      · rw [← hr0, mul_zero, mul_zero, Real.sqrt_zero, mul_zero]
      · have hsqrt_le_h : √(r / L) ≤ h := by
          rw [hh_eq]; exact le_max_left _ _
        have hsqrt_pos : 0 < √(r / L) := Real.sqrt_pos.mpr (div_pos hr_pos hL)
        have hinv : B / h ≤ B / √(r / L) :=
          div_le_div_of_nonneg_left hB.le hsqrt_pos hsqrt_le_h
        have heq : (B / √(r / L)) * r = B * √(L * r) := by
          have hL_ne : √L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
          have hr_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
          rw [Real.sqrt_div hr_nn, Real.sqrt_mul hL.le]
          calc (B / (√r / √L)) * r = B * √L * (r / √r) := by field_simp [hL_ne, hr_ne]
            _ = B * √L * √r := by
                congr 1; rw [div_eq_iff hr_ne, Real.mul_self_sqrt hr_nn]
            _ = B * (√L * √r) := by ring
        exact (mul_le_mul_of_nonneg_right hinv hr_pos.le).trans_eq heq
    let 𝒢 : Set (Ω → ℝ) := pgbClip Z h X Y '' ℱ
    have h𝒢_sep : HasCountablePointwiseDense 𝒢 := hasCountablePointwiseDense_pgbClip hZ hh X Y hsep
    have h𝒢_meas : ∀ g ∈ 𝒢, Measurable g := by
      rintro _ ⟨f, hf, rfl⟩
      exact measurable_pgbClip hZ.1 hZ.2.1 h hX_meas hY_meas (hℱ_meas f hf)
    have h𝒢_bdd : ∀ g ∈ 𝒢, ∀ ω, |g ω| ≤ B := by
      rintro _ ⟨f, _, rfl⟩ ω
      exact abs_pgbClip_le hZ hh X Y f ω
    obtain ⟨hdisc_int, hdisc_exp⟩ := integral_empiricalSupDiscrepancy_le_two_mul_popRad_add
      μ hn h𝒢_sep h𝒢_meas hB h𝒢_bdd
    have hpop := populationRademacherComplexity_pgbClip_le hn hZ hX_meas hY_meas hsep hℱ_meas
      hℱ_bdd hRad_int hh
    have hAe_pi : ∀ᵐ ωs ∂Pn, ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1 := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq.symm ▸ hY_bnd)
    have hpt_ae : ∀ᵐ ωs ∂Pn,
        excessRegret μ X Y π ℱ (fhat ωs) ≤
          2 * (empiricalSupDiscrepancy μ 𝒢 ωs + (Real.exp 1 - 1) * B * L * h) := by
      filter_upwards [hAe_pi] with ωs hY_all
      have herm := excessRegret_erm_le_two_mul_sup hZ hX_meas hY_meas hY_bnd hπ hπ_meas hℱne
        hℱ_meas hh ωs (hfhat_mem ωs) (hfhat_min ωs)
      refine herm.trans (mul_le_mul_of_nonneg_left (csSup_le (hℱne.image _) ?_) zero_le_two)
      rintro _ ⟨f, hf, rfl⟩
      have hemp_eq : ((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) =
          empiricalExpectation ωs (pgbClip Z h X Y f) := by
        rw [empiricalExpectation_def, Fintype.card_fin]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [pgbClip_apply, hY_all i]
      have hint_eq : ∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ =
          ∫ ω, pgbClip Z h X Y f ω ∂μ :=
        (integral_congr_ae (pgbClip_ae_eq Z h X hY_bnd f)).symm
      have hosc_g : ∀ ⦃g⦄, g ∈ 𝒢 → Integrable g μ := by
        rintro _ ⟨g', hg', rfl⟩
        exact Integrable.of_bound (measurable_pgbClip hZ.1 hZ.2.1 h hX_meas hY_meas
          (hℱ_meas g' hg')).aestronglyMeasurable B (ae_of_all μ fun ω ↦
          (Real.norm_eq_abs _).trans_le (abs_pgbClip_le hZ hh X Y g' ω))
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      have hbd_above : BddAbove ((fun g ↦ |empiricalExpectation ωs g - ∫ ω, g ω ∂μ|) '' 𝒢) :=
        bddAbove_empiricalSupDiscrepancy_of_osc μ hosc_g (B := 2 * B) (fun g hg a b ↦ by
          obtain ⟨g', _, rfl⟩ := hg
          linarith [abs_sub (pgbClip Z h X Y g' a) (pgbClip Z h X Y g' b),
            abs_pgbClip_le hZ hh X Y g' a, abs_pgbClip_le hZ hh X Y g' b]) ωs
      have h1 := abs_sub_le_empiricalSupDiscrepancy hbd_above (mem_image_of_mem _ hf)
      have h2 := abs_integral_pgbLoss_sub_trueDecisionLoss_le hZ hX_meas hY_meas hY_bnd hcond hπ
        hπ_meas hf (hℱ_meas f hf) hh hhL
      have htri := abs_add_le
        (empiricalExpectation ωs (pgbClip Z h X Y f) - ∫ ω, pgbClip Z h X Y f ω ∂μ)
        (∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ -
          expectedDecisionLoss μ X Y π f)
      have hsum_eq : (empiricalExpectation ωs (pgbClip Z h X Y f) - ∫ ω, pgbClip Z h X Y f ω ∂μ) +
          (∫ ω, pgbLoss Z h (f (X ω)) (Y ω) ∂μ - expectedDecisionLoss μ X Y π f) =
          ((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
            expectedDecisionLoss μ X Y π f := by
        rw [hemp_eq, hint_eq]; ring
      rw [hsum_eq] at htri
      exact htri.trans (add_le_add h1 h2)
    have h_int_mono : ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂Pn ≤
        2 * (∫ ωs, empiricalSupDiscrepancy μ 𝒢 ωs ∂Pn + (Real.exp 1 - 1) * B * L * h) := by
      have h1 := integral_mono_ae hreg_int ((hdisc_int.add (integrable_const _)).const_mul 2)
        hpt_ae
      simp only [Pi.add_apply] at h1
      rw [integral_const_mul, integral_add hdisc_int (integrable_const _), integral_const,
        probReal_univ, smul_eq_mul, one_mul] at h1
      exact h1
    have hsqrt2 : 4 * √2 ≤ 6 := by
      have hsq : √2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hlog2 : √(2 * Real.log 2) ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hlt := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
      linarith
    have hexp1 : Real.exp 1 - 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
    have htail_bd : B * √(2 * Real.log 2 / (n : ℝ)) ≤ 2 * (B / √(n : ℝ)) := by
      rw [Real.sqrt_div (by positivity)]
      calc B * (√(2 * Real.log 2) / √(n : ℝ)) = √(2 * Real.log 2) * (B / √(n : ℝ)) := by ring
        _ ≤ 2 * (B / √(n : ℝ)) := mul_le_mul_of_nonneg_right hlog2 (by positivity)
    have hrad_bd : 2 * populationRademacherComplexity (Fin n) μ 𝒢 ≤ 6 * (B * √(L * r)) := by
      calc 2 * populationRademacherComplexity (Fin n) μ 𝒢
          ≤ 2 * (2 * √2 * (B / h) * r) := by gcongr
        _ = (4 * √2) * ((B / h) * r) := by ring
        _ ≤ 6 * (B * √(L * r)) := mul_le_mul hsqrt2 hBhr (by positivity) (by norm_num)
    have hbias_bd : (Real.exp 1 - 1) * B * L * h ≤ 6 * (B * √(L * r) + B / √(n : ℝ)) := by
      calc (Real.exp 1 - 1) * B * L * h = (Real.exp 1 - 1) * (B * L * h) := by ring
        _ ≤ 6 * (B * √(L * r) + B / √(n : ℝ)) :=
            mul_le_mul hexp1 hBLh (by positivity) (by norm_num)
    have hcomb := h_int_mono.trans (mul_le_mul_of_nonneg_left
      (add_le_add hdisc_exp le_rfl) zero_le_two)
    linarith [hcomb, hrad_bd, htail_bd, hbias_bd, show 0 ≤ B * √(L * r) by positivity,
      show 0 ≤ B / √(n : ℝ) by positivity]

/-- Corollary of `expected_excessRegret_general` under `1 ≤ B`, yielding the
`√(B ^ 3 * L * ℜ^n(ℱ)) + B / √n` scaling. -/
theorem expected_excessRegret_general_of_one_le {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    (hB1 : 1 ≤ B) {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hℱne : ℱ.Nonempty) {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f)
    (hℱ_bdd : ∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C)
    (hRad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map X))
    {fhat : (Fin n → Ω) → α → EuclideanSpace ℝ (Fin d)}
    (hfhat_mem : ∀ ωs, fhat ωs ∈ ℱ)
    (hfhat_min :
      let h := tunedBandwidthGeneral L
        (multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) n
      ∀ ωs, ∀ f ∈ ℱ,
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (X (ωs i))) (Y (ωs i)) ≤
          (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)))
    (hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat ωs)) (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      24 * (√(B ^ 3 * L * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) +
        B / √(n : ℝ)) := by
  have hgen := expected_excessRegret_general hn hZ hX_meas hY_meas hY_bnd hℱne hcond hπ hπ_meas
    hsep hℱ_meas hℱ_bdd hRad_int hfhat_mem hfhat_min hfhat_meas
  have hB : 0 < B := hZ.2.2.1
  have hL : 0 < L := hcond.1
  let r := multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ
  let h := tunedBandwidthGeneral L r n
  have hh : 0 < h := tunedBandwidthGeneral_pos hL r hn
  have hr_nn : 0 ≤ r := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hpop := populationRademacherComplexity_pgbClip_le hn hZ hX_meas hY_meas hsep hℱ_meas
      hℱ_bdd hRad_int hh
    have hp : 0 ≤ populationRademacherComplexity (Fin n) μ (pgbClip Z h X Y '' ℱ) := by
      rw [populationRademacherComplexity_def]
      refine integral_nonneg fun ωs ↦ empiricalRademacherComplexity_nonneg ⟨B, ?_⟩
      rintro _ ⟨f, _, rfl⟩ i
      exact abs_pgbClip_le hZ hh X Y f (ωs i)
    exact nonneg_of_mul_nonneg_right (hp.trans hpop) (by positivity)
  have hB_le : B * √(L * r) ≤ √(B ^ 3 * L * r) := by
    rw [show B * √(L * r) = √(B ^ 2 * L * r) by
      rw [show B ^ 2 * L * r = B ^ 2 * (L * r) by ring, Real.sqrt_mul (sq_nonneg B),
        Real.sqrt_sq hB.le]]
    refine Real.sqrt_le_sqrt ?_
    have hB23 : B ^ 2 ≤ B ^ 3 := by nlinarith [sq_nonneg B]
    calc B ^ 2 * L * r = B ^ 2 * (L * r) := by ring
      _ ≤ B ^ 3 * (L * r) := mul_le_mul_of_nonneg_right hB23 (mul_nonneg hL.le hr_nn)
      _ = B ^ 3 * L * r := by ring
  exact hgen.trans (mul_le_mul_of_nonneg_left (add_le_add hB_le le_rfl) (by norm_num))

/-- Envelope specialization of `expected_excessRegret_general`. -/
theorem expected_excessRegret_general_of_envelope {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ} (hZ : HasBoundedFeasibleSet Z B)
    {X : Ω → α} (hX_meas : Measurable X) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY_meas : Measurable Y) (hY_bnd : HasUnitBoundedResponse μ Y)
    {ℱ : Set (α → EuclideanSpace ℝ (Fin d))} (hℱne : ℱ.Nonempty) {L : ℝ}
    (hcond : HasLipschitzLogCondDensity μ X Y ℱ L)
    {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hπ : IsPlugInPolicy Z π)
    (hπ_meas : Measurable π) (hsep : HasCountablePointwiseDenseVec ℱ)
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) {E : α → ℝ}
    (hE_int : Integrable (fun ω ↦ E (X ω)) μ) (hℱ_env : ∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a)
    {fhat : (Fin n → Ω) → α → EuclideanSpace ℝ (Fin d)}
    (hfhat_mem : ∀ ωs, fhat ωs ∈ ℱ)
    (hfhat_min :
      let h := tunedBandwidthGeneral L
        (multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) n
      ∀ ωs, ∀ f ∈ ℱ,
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (X (ωs i))) (Y (ωs i)) ≤
          (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)))
    (hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat ωs)) (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
      24 * (B * √(L * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) +
        B / √(n : ℝ)) :=
  expected_excessRegret_general hn hZ hX_meas hY_meas hY_bnd hℱne hcond hπ hπ_meas hsep hℱ_meas
    (fun a ↦ ⟨E a, fun f hf ↦ hℱ_env f hf a⟩)
    (integrable_multivariateEmpiricalRademacherComplexity_of_envelope hX_meas hsep hℱ_meas hE_int
      hℱ_env)
    hfhat_mem hfhat_min hfhat_meas

/-- Expected excess-regret bound for compact convex polyhedral `Z` and any plug-in policy `π`:
with tuned bandwidth `h = 1 / (2 * L * √n) < 1 / L`, for all `ν : ℕ` (including `ν = 0`, where
`excessRegret = 0`), `E[excessRegret (fhat_n)] ≤ C * B * √(ν * log (|Z_∠| + 1) / n)`. -/
theorem expected_excessRegret_polyhedral :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {d n ν : ℕ}, 0 < n →
      ∀ {Z : Set (EuclideanSpace ℝ (Fin d))} {B : ℝ}, HasBoundedFeasibleSet Z B →
      TauCeti.IsConvexPolyhedron Z →
      ∀ {X : Ω → α}, Measurable X → ∀ {Y : Ω → EuclideanSpace ℝ (Fin d)},
      Measurable Y → HasUnitBoundedResponse μ Y →
      ∀ {ℱ : Set (α → EuclideanSpace ℝ (Fin d))}, ℱ.Nonempty → ∀ {L : ℝ},
      HasLipschitzLogCondDensity μ X Y ℱ L → HasBoundedVCLinearSubgraphDim ℱ ν →
      ∀ {π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
      IsPlugInPolicy Z π → HasCountablePointwiseDenseVec ℱ →
      (∀ f ∈ ℱ, Measurable f) →
      ∀ {fhat : (Fin n → Ω) → α → EuclideanSpace ℝ (Fin d)},
      (∀ ωs, fhat ωs ∈ ℱ) →
      (let h := 1 / (2 * L * √(n : ℝ))
        ∀ ωs, ∀ f ∈ ℱ,
          (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (X (ωs i))) (Y (ωs i)) ≤
            (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) →
      AEStronglyMeasurable
        (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat ωs)) (Measure.pi fun _ : Fin n ↦ μ) →
      ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
        C * B * √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hpop⟩ := hu_kallus_mao_polyhedral_population_rademacher_bound
  refine ⟨12 * C₁ + 18, by positivity, ?_⟩
  intro Ω α _ _ μ _ d n ν hn Z B hZ hZ_poly X hX_meas Y hY_meas hY_bnd ℱ hℱne L hcond hvc π hπ
    hsep hℱ_meas fhat hfhat_mem hfhat_min hfhat_meas
  obtain ⟨π₀, K, hK, z, hz_inj, hz_range, rfl⟩ := exists_isVertexTieBreakPolicy hZ_poly hZ.1 hZ.2.1
  have hB : 0 < B := hZ.2.2.1
  have hL : 0 < L := hcond.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Pn : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ μ
  let h : ℝ := 1 / (2 * L * √(n : ℝ))
  have hh : 0 < h := by dsimp [h]; positivity
  have hhL : h < 1 / L := by
    have hn1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have h1 : 1 / (2 * L * √(n : ℝ)) ≤ 1 / (2 * L) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact h1.trans_lt (one_div_lt_one_div_of_lt hL (by linarith))
  have hloss_eq : ∀ f ∈ ℱ,
      expectedDecisionLoss μ X Y π f = expectedDecisionLoss μ X Y (polyhedralPolicy z) f :=
    fun f hf ↦ by
      simp only [expectedDecisionLoss_apply]
      exact integral_trueDecisionLoss_eq_polyhedralPolicy hZ hZ_poly hX_meas hY_meas hcond hπ
        hz_inj hz_range hf (hℱ_meas f hf)
  have hloss_bdd : ∀ g ∈ ℱ, |expectedDecisionLoss μ X Y π g| ≤ B := fun g hg ↦ by
    rw [hloss_eq g hg]
    exact abs_expectedDecisionLoss_le hZ hX_meas hY_meas hY_bnd
      (polyhedralPolicy_isPlugInPolicy hZ.1 hZ.2.1 hz_range) (measurable_polyhedralPolicy z)
      (hℱ_meas g hg)
  rcases Nat.eq_zero_or_pos ν with rfl | hν_pos
  · have hconst_idx : ∀ (f₁ f₂ : α → EuclideanSpace ℝ (Fin d)), f₁ ∈ ℱ → f₂ ∈ ℱ →
        ∀ ω, polyhedralBestIdx z (f₁ (X ω)) = polyhedralBestIdx z (f₂ (X ω)) := by
      intro f₁ f₂ hf₁ hf₂ ω
      by_contra hne
      obtain ⟨k, j, _, hsep_kj⟩ := polyhedralBestIdx_ne_imp z hne
      let Q := (α × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) × ℝ
      let q : Q := ((X ω, Y ω), z k - z j, 0)
      have hshat : ShattersSet (linearSubgraphSets (augmentedPredictorClass ℱ)) ({q} : Set Q) := by
        rw [shattersSet_iff]
        intro T hT
        rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl <;>
          by_cases h1 : ⟪z k - z j, f₁ (X ω)⟫ ≤ 0
        · refine ⟨_, ⟨fun p ↦ f₂ p.1 + (0 : ℝ) • p.2, ⟨f₂, hf₂, 0, rfl⟩, rfl⟩, ?_⟩
          ext p
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl
          simpa [q] using hsep_kj.mp h1
        · refine ⟨_, ⟨fun p ↦ f₁ p.1 + (0 : ℝ) • p.2, ⟨f₁, hf₁, 0, rfl⟩, rfl⟩, ?_⟩
          ext p
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false, not_and]
          rintro rfl
          simpa [q] using h1
        · refine ⟨_, ⟨fun p ↦ f₁ p.1 + (0 : ℝ) • p.2, ⟨f₁, hf₁, 0, rfl⟩, rfl⟩, ?_⟩
          ext p
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            and_iff_left_iff_imp]
          rintro rfl
          simpa [q] using h1
        · refine ⟨_, ⟨fun p ↦ f₂ p.1 + (0 : ℝ) • p.2, ⟨f₂, hf₂, 0, rfl⟩, rfl⟩, ?_⟩
          ext p
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            and_iff_left_iff_imp]
          rintro rfl
          simpa [q] using not_not.mp (mt hsep_kj.mpr h1)
      exact (hasVCDimLe_iff.mp (hasVCLinearSubgraphDimLe_iff.mp hvc)) {q}
        (Finset.card_singleton q) (by simpa using hshat)
    have hconst_loss : ∀ f₁ ∈ ℱ, ∀ f₂ ∈ ℱ,
        expectedDecisionLoss μ X Y π f₁ = expectedDecisionLoss μ X Y π f₂ := fun f₁ hf₁ f₂ hf₂ ↦ by
      rw [hloss_eq f₁ hf₁, hloss_eq f₂ hf₂]
      simp only [expectedDecisionLoss_apply]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      simp only [trueDecisionLoss_apply, polyhedralPolicy_def, hconst_idx f₁ f₂ hf₁ hf₂ ω]
    have hzero : ∀ ωs, excessRegret μ X Y π ℱ (fhat ωs) = 0 := fun ωs ↦ by
      rw [excessRegret_eq_sub_of_isMinOn μ X Y π hℱne.some_mem
        (fun g hg ↦ (hconst_loss g hg hℱne.some hℱne.some_mem).ge),
        hconst_loss (fhat ωs) (hfhat_mem ωs) hℱne.some hℱne.some_mem, sub_self]
    simp only [Nat.cast_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero]
    exact ((integral_congr_ae (ae_of_all Pn fun ωs ↦ hzero ωs)).trans (integral_zero _ _)).le
  · obtain ⟨ℱ₀, hℱ₀_sub, hℱ₀_cnt, hℱ₀_lim⟩ := hsep
    let Y_clip : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ if ‖Y ω‖ ≤ 1 then Y ω else 0
    let 𝒢₀_h : Set (Ω → EuclideanSpace ℝ (Fin d)) :=
      ((fun f ω ↦ f (X ω) + (-h) • Y ω) '' ℱ₀) ∪
        ((fun f ω ↦ f (X ω) + (0 : ℝ) • Y ω) '' ℱ₀)
    let ℱ_loss := polyhedralDecisionLossClass Y_clip z 𝒢₀_h
    have hY_clip_bd : ∀ ω, ‖Y_clip ω‖ ≤ 1 := fun ω ↦ by
      dsimp only [Y_clip]; split_ifs with hω <;> [exact hω; simp]
    have hz_bd : ∀ k, ‖z k‖ ≤ B := fun k ↦
      hZ.2.2.2 _ (extremePoints_subset (hz_range ▸ Set.mem_range_self k))
    have hK_eq : K = (Z.extremePoints ℝ).ncard := by
      rw [← hz_range, Set.ncard_range_of_injective hz_inj, Nat.card_fin]
    have h𝒢₀_sub : 𝒢₀_h ⊆ (fun g ω ↦ g (X ω, Y ω)) '' augmentedPredictorClass ℱ := by
      rintro _ (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact ⟨fun p ↦ f p.1 + (-h) • p.2, ⟨f, hℱ₀_sub hf, -h, rfl⟩, rfl⟩
      · exact ⟨fun p ↦ f p.1 + (0 : ℝ) • p.2, ⟨f, hℱ₀_sub hf, 0, rfl⟩, rfl⟩
    have hvc_Ω : HasVCLinearSubgraphDimLe 𝒢₀_h ν :=
      (hasVCLinearSubgraphDimLe_comp_map (fun ω ↦ (X ω, Y ω)) hvc).mono_left h𝒢₀_sub
    have hℱ_loss_cnt : ℱ_loss.Countable := ((hℱ₀_cnt.image _).union (hℱ₀_cnt.image _)).image _
    have hℱ_loss_sep : HasCountablePointwiseDense ℱ_loss :=
      HasCountablePointwiseDense.of_countable hℱ_loss_cnt
    have hY_clip_meas : Measurable Y_clip :=
      Measurable.ite (measurableSet_le hY_meas.norm measurable_const) hY_meas measurable_const
    have hℱ_loss_meas : ∀ u ∈ ℱ_loss, Measurable u := by
      rintro _ ⟨g, hg, rfl⟩
      have hg_meas : Measurable g := by
        rcases hg with ⟨f', hf', rfl⟩ | ⟨f', hf', rfl⟩
        · exact ((hℱ_meas f' (hℱ₀_sub hf')).comp hX_meas).add (hY_meas.const_smul (-h))
        · exact ((hℱ_meas f' (hℱ₀_sub hf')).comp hX_meas).add (hY_meas.const_smul (0 : ℝ))
      exact continuous_inner.measurable.comp
        (hY_clip_meas.prodMk ((measurable_polyhedralPolicy z).comp hg_meas))
    have hℱ_loss_bdd : ∀ u ∈ ℱ_loss, ∀ ω, |u ω| ≤ B := fun u hu ω ↦
      (abs_le_of_mem_polyhedralDecisionLossClass hY_clip_bd hz_bd hu ω).trans_eq (one_mul B)
    obtain ⟨hdisc_int, hdisc_exp⟩ := integral_empiricalSupDiscrepancy_le_two_mul_popRad_add
      μ hn hℱ_loss_sep hℱ_loss_meas hB hℱ_loss_bdd
    have hpop_ℱ : populationRademacherComplexity (Fin n) μ ℱ_loss ≤
        C₁ * 1 * B * √((ν : ℝ) * Real.log ((K : ℝ) + 1) / (n : ℝ)) :=
      hpop μ hn zero_le_one hB.le hY_clip_bd hz_bd hvc_Ω hℱ_loss_sep hℱ_loss_meas
    have hreg_meas : AEStronglyMeasurable
        (fun ωs ↦ excessRegret μ X Y π ℱ (fhat ωs)) Pn :=
      hfhat_meas.sub aestronglyMeasurable_const
    have hreg_bd : ∀ ωs,
        |excessRegret μ X Y π ℱ (fhat ωs)| ≤ 2 * B := fun ωs ↦ by
      have hnn := excessRegret_nonneg μ X Y π (fun g hg ↦ (abs_le.mp (hloss_bdd g hg)).1)
        (hfhat_mem ωs)
      have hle := excessRegret_le_two_mul_B μ X Y π hloss_bdd (hfhat_mem ωs)
      rw [abs_of_nonneg hnn]
      exact hle
    have hreg_int : Integrable
        (fun ωs ↦ excessRegret μ X Y π ℱ (fhat ωs)) Pn :=
      Integrable.of_bound hreg_meas (2 * B) (ae_of_all Pn fun ωs ↦
        (Real.norm_eq_abs _).trans_le (hreg_bd ωs))
    have hAe_pi : ∀ᵐ ωs ∂Pn, ∀ i : Fin n, ‖Y (ωs i)‖ ≤ 1 := ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq.symm ▸ hY_bnd)
    have hpt_ae : ∀ᵐ ωs ∂Pn,
        excessRegret μ X Y π ℱ (fhat ωs) ≤
          2 * (3 * empiricalSupDiscrepancy μ ℱ_loss ωs + (Real.exp 1 - 1) * B * L * h) := by
      filter_upwards [hAe_pi] with ωs hY_all
      have herm := excessRegret_erm_le_two_mul_sup_of_bdd hZ hℱne hloss_bdd hh ωs
        (hfhat_mem ωs) (hfhat_min ωs)
      refine herm.trans (mul_le_mul_of_nonneg_left (csSup_le (hℱne.image _) ?_) zero_le_two)
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨u, hu, hu_lim⟩ := hℱ₀_lim f hf
      have hemp_tend : Tendsto (fun k ↦
          (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (u k (X (ωs i))) (Y (ωs i))) atTop
          (𝓝 ((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i)))) := by
        refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ ?_)
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        have hpos : 0 < 2 * B / h + 1 := by positivity
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hu_lim (X (ωs i))) (ε / (2 * B / h + 1))
          (div_pos hε hpos)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq]
        have hlip := lipschitz_pgbLoss hZ hh (Y (ωs i)) (u k (X (ωs i))) (f (X (ωs i)))
        have hdist : ‖u k (X (ωs i)) - f (X (ωs i))‖ < ε / (2 * B / h + 1) := by
          simpa only [dist_eq_norm] using hN k hk
        calc |pgbLoss Z h (u k (X (ωs i))) (Y (ωs i)) -
                pgbLoss Z h (f (X (ωs i))) (Y (ωs i))|
            ≤ (2 * B / h) * ‖u k (X (ωs i)) - f (X (ωs i))‖ := hlip
          _ ≤ (2 * B / h + 1) * ‖u k (X (ωs i)) - f (X (ωs i))‖ := by
              gcongr; linarith
          _ < (2 * B / h + 1) * (ε / (2 * B / h + 1)) := by gcongr
          _ = ε := mul_div_cancel₀ ε hpos.ne'
      have hexp_tend : Tendsto (fun k ↦ expectedDecisionLoss μ X Y (polyhedralPolicy z) (u k))
          atTop (𝓝 (expectedDecisionLoss μ X Y (polyhedralPolicy z) f)) := by
        simp only [expectedDecisionLoss_apply]
        exact tendsto_integral_trueDecisionLoss_polyhedralPolicy hZ hX_meas hY_meas hY_bnd
          hcond hz_inj hz_range hf (hℱ_meas f hf) (fun k ↦ hℱ_meas _ (hℱ₀_sub (hu k))) hu_lim
      have hdiff_tend := (hemp_tend.sub hexp_tend).abs
      have hle_poly :
          |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
            expectedDecisionLoss μ X Y (polyhedralPolicy z) f| ≤
            3 * empiricalSupDiscrepancy μ ℱ_loss ωs + (Real.exp 1 - 1) * B * L * h :=
        le_of_tendsto hdiff_tend (Eventually.of_forall fun k ↦ by
          simpa only [expectedDecisionLoss_apply] using
            polyhedral_pgbLoss_pointwise_le hZ hX_meas hY_meas hY_bnd hcond hℱ₀_sub hℱ_meas
              hz_range hh hhL hY_all (hu k))
      dsimp only
      rwa [hloss_eq f hf]
    have h_int_mono :
        ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂Pn ≤
          2 * (3 * ∫ ωs, empiricalSupDiscrepancy μ ℱ_loss ωs ∂Pn +
            (Real.exp 1 - 1) * B * L * h) := by
      have h1 := integral_mono_ae hreg_int
        (((hdisc_int.const_mul 3).add (integrable_const _)).const_mul 2) hpt_ae
      simp only [Pi.add_apply] at h1
      rw [integral_const_mul, integral_add (hdisc_int.const_mul 3) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      exact h1
    have hlog2_gt : 1 / 2 < Real.log 2 := by
      have hlog4 := Real.log_lt_log (Real.exp_pos 1)
        (lt_trans Real.exp_one_lt_d9 (by norm_num : _ < (4 : ℝ)))
      rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog4
      norm_num at hlog4
      linarith
    have hK_real : (K : ℝ) = ((Z.extremePoints ℝ).ncard : ℝ) := by exact_mod_cast hK_eq
    have hK1 : (1 : ℝ) ≤ (Z.extremePoints ℝ).ncard := by
      rw [← hK_eq]; exact_mod_cast NeZero.pos K
    let radPoly : ℝ := √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ))
    have hLK : 1 / 2 < Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) :=
      hlog2_gt.trans_le (Real.log_le_log zero_lt_two (by linarith))
    have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν_pos
    have h1_le_2nuL : 1 ≤ 2 * (ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) := by
      nlinarith
    have h2rad : 2 * radPoly =
        √(4 * ((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1)) / (n : ℝ)) := by
      dsimp only [radPoly]
      calc 2 * √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ))
          = √(2 ^ 2) *
              √((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1) / (n : ℝ)) := by
            rw [Real.sqrt_sq zero_le_two]
        _ = √(4 * ((ν : ℝ) * Real.log (((Z.extremePoints ℝ).ncard : ℝ) + 1)) / (n : ℝ)) := by
            rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hinv_sqrt_le : 1 / √(n : ℝ) ≤ 2 * radPoly := by
      rw [show (1 / √(n : ℝ)) = √(1 / (n : ℝ)) by
        rw [Real.sqrt_div zero_le_one, Real.sqrt_one], h2rad]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    have hlog2_le_rad : √(2 * Real.log 2 / (n : ℝ)) ≤ 2 * radPoly := by
      have hlog2_lt2 : 2 * Real.log 2 ≤ 2 := by
        have hlt := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)
        linarith
      rw [h2rad]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) hn_pos.le)
    have hexp1 : Real.exp 1 - 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hBLh : (Real.exp 1 - 1) * B * L * h ≤ 3 * B * radPoly := by
      have hLh : L * h = (1 / 2) * (1 / √(n : ℝ)) := by
        dsimp [h]; field_simp [hL.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      calc (Real.exp 1 - 1) * B * L * h = (Real.exp 1 - 1) * B * (L * h) := by ring
        _ ≤ 3 * B * ((1 / 2) * (2 * radPoly)) := by
            rw [hLh]
            gcongr
        _ = 3 * B * radPoly := by ring
    have hpop' : populationRademacherComplexity (Fin n) μ ℱ_loss ≤ C₁ * B * radPoly := by
      rw [hK_real, mul_one] at hpop_ℱ
      exact hpop_ℱ
    have hcomb := h_int_mono.trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hdisc_exp (by norm_num)) hBLh) zero_le_two)
    have h6 : 3 * (2 * populationRademacherComplexity (Fin n) μ ℱ_loss +
        B * √(2 * Real.log 2 / (n : ℝ))) ≤ (6 * C₁ + 6) * B * radPoly := by
      have h1 : populationRademacherComplexity (Fin n) μ ℱ_loss ≤ C₁ * B * radPoly := hpop'
      have h2 : B * √(2 * Real.log 2 / (n : ℝ)) ≤ 2 * B * radPoly := by
        calc B * √(2 * Real.log 2 / (n : ℝ)) ≤ B * (2 * radPoly) :=
              mul_le_mul_of_nonneg_left hlog2_le_rad hB.le
          _ = 2 * B * radPoly := by ring
      linarith
    dsimp only [Pn, ℱ_loss, Y_clip, 𝒢₀_h, radPoly] at hcomb h6
    linarith [hcomb, h6]

end ExcessRegretTheorems

end Papers.arxiv_2402_03256

end
