module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06123.Model
public import Papers.arxiv_2405_06123.KolmogorovKernel
public import Papers.arxiv_2405_06123.CanonicalProcess
public import Papers.arxiv_2405_06123.Characteristics
public import Papers.arxiv_2405_06123.GeneratingFunction
public import Papers.arxiv_2405_06123.PGFBranching
public import Papers.arxiv_2405_06123.MixedPGF
public import Papers.arxiv_2405_06123.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Proportional Intensities: PGF, Absorption, Limits, and `X(t)` Moments (`arXiv:2405.06123v1`)

This module formalizes Section 6 and Section 6.1 of Di Crescenzo and Paraggio
(`arXiv:2405.06123v1`) for proportional time-inhomogeneous rates `λ(t) = ρ μ(t)` (`ρ > 0`)
under standard Lean axioms:

1. **Cumulative Inactivity Intensity (`\label{intmu}`)**:
   `cumInact mu t = ∫ τ in (0 : ℝ)..t, mu τ`, continuity, differentiability, and strict
   monotonicity.
2. **Closed-Form PGF, Absorption Probabilities, Example `p_{0,1}`, and Outbreak Limits
   (`\label{probPAprop}`)**:
   Exact PGF `bivariatePGF_prop`, absorption probability `absorptionProb_prop`, single-spreader
   absorption example `stateProb_zero_one_prop`, finite and infinite cumulative-intensity limits
   (including the ballot/Catalan limit `tendsto_stateProb_zero_prop_atTop`), and explicit
   counterexamples to the missing-`ρ` factors in Section 6 and Example 6.1.
3. **Conditional Moments, Dispersion, and Periodic Rates for `X(t)` (Section 6.1,
   `\label{VarXprop}`, `\label{fig:Figure2}`)**:
   Closed forms `meanX_prop`, `varX_prop`, `fanoX_prop`, `cvX_prop`, sharp dispersion regime
   characterization `isUnderdispersed_X_prop`, periodic inactivity rate `periodicInactRate` and
   its integral, and finite/infinite cumulative-intensity limits.

## Source correspondence

* `Paper-MMAS-arXiv.tex`, Section 6 (`\label{Section9}`):
  - Eq. `\label{intmu}`: `cumInact`, `hasDerivWithinAt_cumInact`, `strictMonoOn_cumInact`.
  - Section 6 PGF & `\label{probPAprop}` & Example 6.1: `bivariatePGF_prop`,
    `absorptionProb_prop`, `stateProb_zero_one_prop`, `tendsto_stateProb_zero_prop_atTop`.
  - Section 6.1 (`\label{VarXprop}`, `\label{fig:Figure2}`): `meanX_prop`, `varX_prop`,
    `fanoX_prop`, `cvX_prop`, `isUnderdispersed_X_prop`, `periodicInactRate`.

## Formalization notes

* Missing `ρ` factor in the exponent `exp((ξ₂ - ξ₁) M(t))` of the Section 6 PGF for `ρ ≠ 1`,
  propagating to `exp((ρ - 1) / ρ * M(t))` in `\label{probPAprop}` and its finite-`M` limit,
  and to `exp(-(1 + ρ) / ρ * M(t))` in Example `p_{0,1}(t)`; refuted by explicit canonical-process
  counterexamples at `ρ = 2, μ ≡ 1, j = 1, t = 1`.
-/

public section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2405_06123

/-! ### 1. Cumulative inactivity intensity `\label{intmu}` -/

section CumulativeInactivity

/-- Cumulative inactivity intensity `M(t) = ∫_0^t μ(τ) dτ` (`\label{intmu}`). -/
noncomputable def cumInact (mu : ℝ → ℝ) (t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, mu τ

/-- Unapplied definitional unfolding of `cumInact`. -/
theorem cumInact_def (mu : ℝ → ℝ) :
    cumInact mu = fun t ↦ ∫ τ in (0 : ℝ)..t, mu τ := by rfl

/-- Pointwise evaluation of `cumInact`. -/
theorem cumInact_apply (mu : ℝ → ℝ) (t : ℝ) :
    cumInact mu t = ∫ τ in (0 : ℝ)..t, mu τ := by rfl

/-- Initial value `cumInact mu 0 = 0`. -/
@[simp]
theorem cumInact_zero (mu : ℝ → ℝ) : cumInact mu 0 = 0 := by simp [cumInact_apply]

/-- Derivative of `cumInact mu` within `[0, ∞)`. -/
theorem hasDerivWithinAt_cumInact {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (cumInact mu) (mu t) (Set.Ici 0) t :=
  hasDerivWithinAt_integral_Ici hmu ht

/-- Continuity of `cumInact mu` on `[0, ∞)`. -/
theorem continuousOn_cumInact {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Ici 0)) :
    ContinuousOn (cumInact mu) (Set.Ici 0) := fun _ ht ↦
  (hasDerivWithinAt_cumInact hmu ht).continuousWithinAt

/-- Nonnegativity of `cumInact mu t` for `t ≥ 0` when `μ ≥ 0` on `[0, ∞)`. -/
theorem cumInact_nonneg {mu : ℝ → ℝ} (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cumInact mu t :=
  intervalIntegral.integral_nonneg ht fun τ hτ ↦ hmu_nn τ hτ.1

/-- Monotonicity of `cumInact mu` on `[0, ∞)` when `μ` is continuous and nonnegative. -/
theorem monotoneOn_cumInact {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) :
    MonotoneOn (cumInact mu) (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (continuousOn_cumInact hmu)
    (fun _ ht ↦ (hasDerivWithinAt_cumInact hmu (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hmu_nn t (interior_subset ht))

/-- Strict monotonicity of `cumInact mu` on `[0, ∞)` when `μ` is continuous and positive. -/
theorem strictMonoOn_cumInact {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_pos : ∀ t ≥ 0, 0 < mu t) :
    StrictMonoOn (cumInact mu) (Set.Ici 0) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (continuousOn_cumInact hmu)
    (fun _ ht ↦ (hasDerivWithinAt_cumInact hmu (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hmu_pos t (interior_subset ht))

/-- Strict positivity of `cumInact mu t` for `t > 0` when `μ` is continuous and positive. -/
theorem cumInact_pos {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_pos : ∀ t ≥ 0, 0 < mu t) {t : ℝ} (ht : 0 < t) :
    0 < cumInact mu t := by
  rw [← cumInact_zero mu]
  exact strictMonoOn_cumInact hmu hmu_pos (le_refl 0) ht.le ht

/-- Right-hand limit `cumInact mu t → 0⁺` as `t → 0⁺`. -/
theorem tendsto_cumInact_zero_nhdsWithin {mu : ℝ → ℝ} (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_pos : ∀ t ≥ 0, 0 < mu t) :
    Tendsto (cumInact mu) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Tendsto (cumInact mu) (𝓝[Set.Ici 0] 0) (𝓝 0) := by
      simpa [cumInact_zero] using (continuousOn_cumInact hmu 0 (le_refl 0)).tendsto
    exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact cumInact_pos hmu hmu_pos ht

end CumulativeInactivity

/-! ### 2. Closed-form PGF, absorption, Example `p_{0,1}`, and asymptotics -/

section PGFAndAbsorption

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma eq_on_Icc_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) s) : f b = f a :=
  le_antisymm
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun s hs ↦ (hf s hs).continuousWithinAt)
      (fun s hs ↦ (hf s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun s hs ↦ (hf s hs).continuousWithinAt)
      (fun s hs ↦ (hf s (interior_subset hs)).mono interior_subset) (fun _ _ ↦ le_rfl)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)

private lemma pow_abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (m n : ℕ) :
    |a| ^ m * |b| ^ n ≤ 1 :=
  (mul_le_mul (pow_le_one₀ (abs_nonneg _) ha) (pow_le_one₀ (abs_nonneg _) hb)
    (pow_nonneg (abs_nonneg _) n) zero_le_one).trans_eq (one_mul 1)

private noncomputable def propKolmRHS (P : Measure Ω) (X Y : ℝ → Ω → ℕ)
    (mu : ℝ → ℝ) (rho s : ℝ) (p : ℕ × ℕ) : ℝ :=
  (if 1 ≤ p.1 then ((p.1 - 1 : ℕ) : ℝ) * (rho * mu s) * stateProb P X Y s (p.1 - 1) p.2
     else 0) +
  (if 1 ≤ p.2 then ((p.1 + 1 : ℕ) : ℝ) * mu s * stateProb P X Y s (p.1 + 1) (p.2 - 1)
     else 0) -
  (p.1 : ℝ) * (rho * mu s + mu s) * stateProb P X Y s p.1 p.2

private lemma kolmogorov_prop_bound_on_Icc (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    (j : ℕ) [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ K ≥ 0, ∀ s ∈ Set.Icc 0 T, ∀ p : ℕ × ℕ,
      |propKolmRHS P X Y mu rho s p| ≤ K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
  have hlam : ContinuousOn (fun t ↦ rho * mu t) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ t ≥ 0, 0 ≤ rho * mu t := fun t ht ↦ mul_nonneg hrho.le (hmu_nn t ht)
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩
    (hmu.mono Set.Icc_subset_Ici_self)
  set B : ℝ := max (mu tM) 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨M, hM, hdom⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn j 1 hT
  refine ⟨(9 * rho + 2) * B * M, by positivity, fun s hs p ↦ ?_⟩
  have hmu_s : mu s ≤ B := (htM hs).trans (le_max_left _ _)
  have hmu_p : 0 ≤ mu s := hmu_nn s hs.1
  have hdom_mul : ∀ a b c : ℕ, c ≤ a + b + 1 →
      (c : ℝ) * stateProb P X Y s a b ≤ M * (((a + b + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun a b c hc ↦
    (mul_le_mul_of_nonneg_right (by simpa only [pow_one] using (Nat.cast_le (α := ℝ).mpr hc))
      (stateProb_nonneg P X Y s a b)).trans (hdom s hs (a, b))
  have h1 : |if 1 ≤ p.1 then
      ((p.1 - 1 : ℕ) : ℝ) * (rho * mu s) * stateProb P X Y s (p.1 - 1) p.2 else 0| ≤
      8 * rho * B * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    split_ifs with hn
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlam_nn s hs.1))
        (stateProb_nonneg P X Y s _ _))]
      have h2 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * ((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3 := by
        rw [show p.1 - 1 + p.2 + 1 = p.1 + p.2 by omega, show (8 : ℝ) = 2 ^ 3 by norm_num,
          ← mul_pow]
        gcongr; exact_mod_cast (by omega : p.1 + p.2 + 1 ≤ 2 * (p.1 + p.2))
      have hinv : (((p.1 - 1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤
          8 * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hmid := (hdom_mul (p.1 - 1) p.2 (p.1 - 1) (by omega)).trans
        (mul_le_mul_of_nonneg_left hinv hM)
      have hmid_nn := mul_nonneg (Nat.cast_nonneg (p.1 - 1) : (0 : ℝ) ≤ _)
        (stateProb_nonneg P X Y s (p.1 - 1) p.2)
      rw [mul_comm ((_ : ℝ)) (rho * mu s), mul_assoc]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hmu_s hrho.le) hmid hmid_nn
        (by positivity)).trans_eq (by ring)
    · rw [abs_zero]; positivity
  have h2 : |if 1 ≤ p.2 then
      ((p.1 + 1 : ℕ) : ℝ) * mu s * stateProb P X Y s (p.1 + 1) (p.2 - 1) else 0| ≤
      B * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    split_ifs with hk
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hmu_p)
        (stateProb_nonneg P X Y s _ _))]
      have hmid := hdom_mul (p.1 + 1) (p.2 - 1) (p.1 + 1) (by omega)
      rw [show p.1 + 1 + (p.2 - 1) + 1 = p.1 + p.2 + 1 by omega] at hmid
      have hmid_nn := mul_nonneg (Nat.cast_nonneg (p.1 + 1) : (0 : ℝ) ≤ _)
        (stateProb_nonneg P X Y s (p.1 + 1) (p.2 - 1))
      rw [mul_comm ((_ : ℝ)) (mu s), mul_assoc]
      exact (mul_le_mul hmu_s hmid hmid_nn hB).trans_eq (by ring)
    · rw [abs_zero]; positivity
  have h3 : |(p.1 : ℝ) * (rho * mu s + mu s) * stateProb P X Y s p.1 p.2| ≤
      (rho + 1) * B * M * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hlam_nn s hs.1)
      hmu_p)) (stateProb_nonneg P X Y s _ _))]
    have hmid := hdom_mul p.1 p.2 p.1 (by omega)
    have hmid_nn :=
      mul_nonneg (Nat.cast_nonneg p.1 : (0 : ℝ) ≤ _) (stateProb_nonneg P X Y s p.1 p.2)
    rw [show (p.1 : ℝ) * (rho * mu s + mu s) * stateProb P X Y s p.1 p.2 =
      ((rho + 1) * mu s) * ((p.1 : ℝ) * stateProb P X Y s p.1 p.2) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hmu_s (by positivity)) hmid hmid_nn
      (by positivity)).trans_eq (by ring)
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith [h1, h2, h3])

private lemma bivariatePGF_prop_one (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu 1]
    {z₁ z₂ t : ℝ} (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1)
    (ht : 0 ≤ t) :
    bivariatePGF P X Y z₁ z₂ t = constUnitPGF rho 1 z₁ z₂ (cumInact mu t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [bivariatePGF_zero_time (lam := fun s ↦ rho * mu s) (mu := mu) P X Y 1 z₁ z₂, pow_one,
      cumInact_zero, constUnitPGF_zero_time hrho zero_lt_one hz₁.2.le
        (Set.Ioo_subset_Icc_self hz₂)]
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  let M : ℝ → ℝ := cumInact mu
  let u : ℝ → ℝ := fun s ↦ constUnitPGF rho 1 z₁ z₂ (M t - M s)
  let F : ℝ → ℝ := fun s ↦ bivariatePGF P X Y (u s) z₂ s
  have hu_mem : ∀ s ∈ Set.Icc (0 : ℝ) t, u s ∈ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦
    constUnitPGF_mem_Ioo hrho zero_lt_one hz₁ hz₂
      (sub_nonneg.mpr (monotoneOn_cumInact hmu hmu_nn hs.1 ht hs.2))
  have hu_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt u (mu s * charPoly rho 1 z₂ (u s)) (Set.Icc 0 t) s := fun s hs ↦ by
    have hM_sub : HasDerivWithinAt (fun τ ↦ M t - M τ) (-mu s) (Set.Icc 0 t) s :=
      ((hasDerivWithinAt_cumInact hmu hs.1).mono
        (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)).const_sub (M t)
    have hts : 0 ≤ M t - M s := sub_nonneg.mpr (monotoneOn_cumInact hmu hmu_nn hs.1 ht hs.2)
    exact ((hasDerivAt_constUnitPGF_time hrho zero_lt_one hz₁ hz₂ hts).comp_hasDerivWithinAt
      s hM_sub).congr_deriv (by ring)
  obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩
    (hmu.mono Set.Icc_subset_Ici_self)
  let B : ℝ := max (mu tM) 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨K, hK, hK_bd⟩ := kolmogorov_prop_bound_on_Icc P X Y hrho hmu hmu_nn 1 ht
  obtain ⟨C₁, hC₁, hdom₁⟩ := stateProb_mul_dom P X Y hlam hmu hlam_nn hmu_nn 1 1 ht
  let R : ℝ := K + (2 * rho + 2) * B * C₁
  let g : ℕ × ℕ → ℝ → ℝ := fun p s ↦ stateProb P X Y s p.1 p.2 * u s ^ p.1 * z₂ ^ p.2
  let g' : ℕ × ℕ → ℝ → ℝ := fun p s ↦
    propKolmRHS P X Y mu rho s p * u s ^ p.1 * z₂ ^ p.2 +
      stateProb P X Y s p.1 p.2 *
        ((p.1 : ℝ) * u s ^ (p.1 - 1) * (mu s * charPoly rho 1 z₂ (u s))) * z₂ ^ p.2
  have hg_deriv : ∀ p : ℕ × ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivWithinAt (g p) (g' p s) (Set.Icc 0 t) s := fun p s hs ↦ by
    have hsp := (IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
      (lam := fun τ ↦ rho * mu τ) (mu := mu) (j := 1) s hs.1 p.1 p.2).mono
      (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
    have hup := (hasDerivAt_pow p.1 (u s)).comp_hasDerivWithinAt s (hu_deriv s hs)
    exact ((hsp.mul hup).mul_const (z₂ ^ p.2)).congr_deriv
      (by dsimp only [g', propKolmRHS, Function.comp_def]; ring)
  have hz₂_abs : |z₂| ≤ 1 := abs_le.mpr (Set.Ioo_subset_Icc_self hz₂)
  have hsum_pgf : ∀ v : ℝ, |v| ≤ 1 → ∀ s ≥ 0,
      Summable (fun p : ℕ × ℕ ↦ stateProb P X Y s p.1 p.2 * v ^ p.1 * z₂ ^ p.2) :=
    fun v hv s hs ↦ by
      have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
        (lam := fun τ ↦ rho * mu τ) (mu := mu) (j := 1) s hs
      have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
        (lam := fun τ ↦ rho * mu τ) (mu := mu) (j := 1) s hs
      simpa only [stateProb_def] using (ProbabilityTheory.hasSum_jointPgf_prod (μ := P)
        hX.aemeasurable hY.aemeasurable hv hz₂_abs).summable
  have hg'_bd : ∀ p : ℕ × ℕ, ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖g' p s‖ ≤ R * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := fun p s hs ↦ by
    have hus := abs_le.mpr (Set.Ioo_subset_Icc_self (hu_mem s hs))
    have h1 : |propKolmRHS P X Y mu rho s p * u s ^ p.1 * z₂ ^ p.2| ≤
        K * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
      exact (mul_le_mul (hK_bd s hs p) (pow_abs_mul_le_one hus hz₂_abs p.1 p.2)
        (by positivity) (by positivity)).trans_eq (mul_one _)
    have hchar : |charPoly rho 1 z₂ (u s)| ≤ 2 * rho + 2 := by
      rw [charPoly_apply]
      have h1' : |u s * (rho + 1)| ≤ rho + 1 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < rho + 1)]
        exact mul_le_of_le_one_left (by positivity) hus
      have h3' : |u s ^ 2 * rho| ≤ rho := by
        rw [abs_mul, abs_pow, abs_of_pos hrho]
        exact mul_le_of_le_one_left hrho.le (pow_le_one₀ (abs_nonneg _) hus)
      exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans
        (by linarith [h1', h3', show |z₂ * 1| ≤ 1 by simpa using hz₂_abs])
    have hmu_s : |mu s| ≤ B := by
      rw [abs_of_nonneg (hmu_nn s hs.1)]; exact (htM hs).trans (le_max_left _ _)
    have h2 : |stateProb P X Y s p.1 p.2 *
        ((p.1 : ℝ) * u s ^ (p.1 - 1) * (mu s * charPoly rho 1 z₂ (u s))) * z₂ ^ p.2| ≤
        (2 * rho + 2) * B * C₁ * (((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
      have hsp := stateProb_nonneg P X Y s p.1 p.2
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hsp, Nat.abs_cast,
        abs_pow, abs_pow]
      have hcast : (p.1 : ℝ) ≤ ((p.1 + p.2 + 1 : ℕ) : ℝ) ^ 1 := by
        rw [pow_one]; exact_mod_cast (by omega : p.1 ≤ p.1 + p.2 + 1)
      have hmid := (mul_le_mul_of_nonneg_right hcast hsp).trans (hdom₁ s hs p)
      rw [show stateProb P X Y s p.1 p.2 * ((p.1 : ℝ) * |u s| ^ (p.1 - 1) *
          (|mu s| * |charPoly rho 1 z₂ (u s)|)) * |z₂| ^ p.2 =
          ((p.1 : ℝ) * stateProb P X Y s p.1 p.2) * (|mu s| * |charPoly rho 1 z₂ (u s)|) *
          (|u s| ^ (p.1 - 1) * |z₂| ^ p.2) by ring]
      exact (mul_le_mul (mul_le_mul hmid (mul_le_mul hmu_s hchar (abs_nonneg _) hB)
        (by positivity) (by positivity))
        (pow_abs_mul_le_one hus hz₂_abs (p.1 - 1) p.2) (by positivity) (by positivity)).trans_eq
        (by ring)
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (by linarith [show R = K + (2 * rho + 2) * B * C₁ from rfl])
  have hF_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt F 0 (Set.Icc 0 t) s := fun s hs ↦ by
    have hd_tsum := (hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left R)
      hg_deriv hg'_bd
      (fun τ hτ ↦ hsum_pgf (u τ) (abs_le.mpr (Set.Ioo_subset_Icc_self (hu_mem τ hτ))) τ hτ.1)
      hs).congr
      (fun τ hτ ↦ bivariatePGF_eq_tsum (lam := fun x ↦ rho * mu x) (mu := mu) P X Y 1 hτ.1
        (abs_le.mpr (Set.Ioo_subset_Icc_self (hu_mem τ hτ))) hz₂_abs)
      (bivariatePGF_eq_tsum (lam := fun x ↦ rho * mu x) (mu := mu) P X Y 1 hs.1
        (abs_le.mpr (Set.Ioo_subset_Icc_self (hu_mem s hs))) hz₂_abs)
    let u₀ : ℝ := u s
    have hu₀ : u₀ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self (hu_mem s hs)
    have hu₀_abs : |u₀| ≤ 1 := abs_le.mpr hu₀
    have hz₂_icc : z₂ ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hz₂
    have htau_sum : Summable (fun p : ℕ × ℕ ↦ propKolmRHS P X Y mu rho s p * u₀ ^ p.1 * z₂ ^ p.2) :=
      Summable.of_norm_bounded (summable_inv_cube_prod.mul_left K) fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
        exact (mul_le_mul (hK_bd s hs p) (pow_abs_mul_le_one hu₀_abs hz₂_abs p.1 p.2)
          (by positivity) (by positivity)).trans_eq (mul_one _)
    have htau_deriv : HasDerivWithinAt (fun τ ↦ bivariatePGF P X Y u₀ z₂ τ)
        (∑' p : ℕ × ℕ, propKolmRHS P X Y mu rho s p * u₀ ^ p.1 * z₂ ^ p.2) (Set.Icc 0 t) s :=
      (hasDerivWithinAt_tsum_Icc (summable_inv_cube_prod.mul_left K)
        (fun p τ hτ ↦ (((IsTwoDimBirthDeathProcess.kolmogorov_forward (P := P) (X := X) (Y := Y)
          (lam := fun x ↦ rho * mu x) (mu := mu) (j := 1) τ hτ.1 p.1 p.2).mono
          (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)).mul_const
          (u₀ ^ p.1)).mul_const (z₂ ^ p.2))
        (fun p τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
          exact (mul_le_mul (hK_bd τ hτ p) (pow_abs_mul_le_one hu₀_abs hz₂_abs p.1 p.2)
            (by positivity) (by positivity)).trans_eq (mul_one _))
        (fun τ hτ ↦ hsum_pgf u₀ hu₀_abs τ hτ.1) hs).congr
        (fun τ hτ ↦ bivariatePGF_eq_tsum (lam := fun x ↦ rho * mu x) (mu := mu)
          P X Y 1 hτ.1 hu₀_abs hz₂_abs)
        (bivariatePGF_eq_tsum (lam := fun x ↦ rho * mu x) (mu := mu) P X Y 1 hs.1
          hu₀_abs hz₂_abs)
    have hpde := (hasDerivWithinAt_bivariatePGF_pde P X Y hlam hmu hlam_nn hmu_nn 1
      hu₀ hz₂_icc hs.1).mono (Set.Icc_subset_Ici_self : Set.Icc (0 : ℝ) t ⊆ Set.Ici 0)
    have huniq : (∑' p : ℕ × ℕ, propKolmRHS P X Y mu rho s p * u₀ ^ p.1 * z₂ ^ p.2) =
        (-u₀ * (rho * mu s) * (1 - u₀) + mu s * (z₂ - u₀)) *
          derivWithin (fun u ↦ bivariatePGF P X Y u z₂ s) (Set.Icc (-1) 1) u₀ := by
      rw [← htau_deriv.derivWithin (uniqueDiffOn_Icc ht_pos s hs),
        hpde.derivWithin (uniqueDiffOn_Icc ht_pos s hs)]
    rw [derivWithin_bivariatePGF_z1 P X Y hlam hmu hlam_nn hmu_nn 1 hs.1 hu₀ hz₂_icc] at huniq
    have hz1_sum := summable_deriv_z1_term P X Y hlam hmu hlam_nn hmu_nn 1 hs.1 hu₀_abs hz₂_abs
    let c : ℝ := mu s * charPoly rho 1 z₂ u₀
    have hg'_zero : (∑' p : ℕ × ℕ, g' p s) = 0 := by
      simp_rw [show ∀ p : ℕ × ℕ, g' p s = propKolmRHS P X Y mu rho s p * u₀ ^ p.1 * z₂ ^ p.2 +
        c * (stateProb P X Y s p.1 p.2 * ((p.1 : ℝ) * u₀ ^ (p.1 - 1)) * z₂ ^ p.2) from
        fun p ↦ by simp only [g', u₀, c]; ring]
      rw [htau_sum.tsum_add (hz1_sum.mul_left c), huniq, tsum_mul_left]
      dsimp only [c]; rw [charPoly_apply]; ring
    exact hd_tsum.congr_deriv hg'_zero
  have hFt0 := eq_on_Icc_of_hasDerivWithinAt_zero ht hF_deriv
  have hF0 : F 0 = constUnitPGF rho 1 z₁ z₂ (M t) := by
    simp only [F, u, M, cumInact_zero, sub_zero]
    rw [bivariatePGF_zero_time (lam := fun s ↦ rho * mu s) (mu := mu) P X Y 1 _ z₂, pow_one]
  have hFt : F t = bivariatePGF P X Y z₁ z₂ t := by
    simp only [F, u, M, sub_self,
      constUnitPGF_zero_time hrho zero_lt_one hz₁.2.le (Set.Ioo_subset_Icc_self hz₂)]
  rw [← hFt, hFt0, hF0]

/-- **Section 6 closed-form bivariate PGF**: for proportional intensities `λ(t) = ρ μ(t)`
(`ρ > 0`), `G_j(z₁, z₂, t) = G̃_{ρ, 1}(z₁, z₂, M(t))^j` for all `|z₁| ≤ 1`, `|z₂| ≤ 1`,
`t ≥ 0`. -/
theorem bivariatePGF_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {z₁ z₂ t : ℝ} (ht : 0 ≤ t) (hz₁ : |z₁| ≤ 1) (hz₂ : |z₂| ≤ 1) :
    bivariatePGF P X Y z₁ z₂ t = (constUnitPGF rho 1 z₁ z₂ (cumInact mu t)) ^ j := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  let P₁ := canonicalMeasure (fun s ↦ rho * mu s) mu hlam hmu hlam_nn hmu_nn 1
  have hcan_Icc : ∀ u₁ u₂ : ℝ, |u₁| ≤ 1 → |u₂| ≤ 1 →
      bivariatePGF P₁ canonicalSpreaders canonicalInactives u₁ u₂ t =
        constUnitPGF rho 1 u₁ u₂ (cumInact mu t) := fun u₁ u₂ hu₁ hu₂ ↦ by
    let seq : ℕ → ℝ × ℝ := fun n ↦
      ((1 - 1 / ((n : ℝ) + 2)) * u₁, (1 - 1 / ((n : ℝ) + 2)) * u₂)
    have hseq_mem : ∀ n : ℕ,
        (seq n).1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ (seq n).2 ∈ Set.Ioo (-1 : ℝ) 1 := fun n ↦ by
      have hc_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith
      have hb : ∀ v : ℝ, |v| ≤ 1 → |(1 - 1 / ((n : ℝ) + 2)) * v| < 1 := fun v hv ↦ by
        rw [abs_mul, abs_of_pos hc_pos]
        exact (mul_le_mul_of_nonneg_left hv hc_pos.le).trans_lt
          (by rw [mul_one, sub_lt_self_iff]; positivity)
      exact ⟨abs_lt.mp (hb u₁ hu₁), abs_lt.mp (hb u₂ hu₂)⟩
    have hseq_tend : Tendsto seq atTop (𝓝 (u₁, u₂)) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [sub_zero] at ht0
      simpa [seq, nhds_prod_eq] using (ht0.mul_const u₁).prodMk (ht0.mul_const u₂)
    have hseq_nhds : Tendsto seq atTop (𝓝[Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1] (u₁, u₂)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Filter.Eventually.of_forall fun n ↦
        ⟨Set.Ioo_subset_Icc_self (hseq_mem n).1, Set.Ioo_subset_Icc_self (hseq_mem n).2⟩⟩
    have hlimL := ((continuousOn_bivariatePGF P₁ canonicalSpreaders canonicalInactives
      hlam hmu hlam_nn hmu_nn 1 ht (u₁, u₂) ⟨abs_le.mp hu₁, abs_le.mp hu₂⟩).tendsto).comp
      hseq_nhds
    have hlimR := ((continuousOn_constUnitPGF hrho zero_lt_one (cumInact_nonneg hmu_nn ht)
      (u₁, u₂) ⟨abs_le.mp hu₁, abs_le.mp hu₂⟩).tendsto).comp hseq_nhds
    dsimp only [Function.comp_def] at hlimL hlimR
    rw [show (fun n ↦ bivariatePGF P₁ canonicalSpreaders canonicalInactives (seq n).1 (seq n).2 t) =
        fun n ↦ constUnitPGF rho 1 (seq n).1 (seq n).2 (cumInact mu t) from
      funext fun n ↦ bivariatePGF_prop_one P₁ canonicalSpreaders canonicalInactives hrho hmu
        hmu_nn (hseq_mem n).1 (hseq_mem n).2 ht] at hlimL
    exact tendsto_nhds_unique hlimL hlimR
  rw [bivariatePGF_eq_pow_one P X Y P₁ canonicalSpreaders canonicalInactives
    hlam hmu hlam_nn hmu_nn j ht hz₁ hz₂, hcan_Icc z₁ z₂ hz₁ hz₂]

/-- **Eq. `\label{probPAprop}` (corrected exponent)**: closed-form absorption probability
`p_{A_j}(t)` for proportional rates `λ(t) = ρ μ(t)` (`ρ > 0`), fixing the missing `ρ` factor in
the paper's exponent `(ρ - 1) M(t)`. -/
theorem absorptionProb_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    absorptionProb P X Y j t =
      if rho ≠ 1 then
        ((Real.exp ((rho - 1) * cumInact mu t) - 1) /
          (rho * Real.exp ((rho - 1) * cumInact mu t) - 1)) ^ j
      else
        (cumInact mu t / (1 + cumInact mu t)) ^ j := by
  rw [absorptionProb_eq_bivariatePGF_zero_one (lam := fun s ↦ rho * mu s) (mu := mu) P X Y j ht,
    bivariatePGF_prop P X Y hrho hmu hmu_nn j ht (by norm_num) (by norm_num),
    constUnitPGF_zero_one hrho (cumInact mu t)]
  split_ifs <;> simp only [one_mul]

/-- **Example 6.1 (corrected exponent)**: for `j = 1`, the one-step absorption probability
`p_{0,1}(t) = (1 - exp(-(1 + ρ) M(t))) / (1 + ρ)` for all `ρ > 0` and `t ≥ 0`. -/
theorem stateProb_zero_one_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu 1]
    {t : ℝ} (ht : 0 ≤ t) :
    stateProb P X Y t 0 1 = (1 - Real.exp (-(1 + rho) * cumInact mu t)) / (1 + rho) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  have hd_pgf := hasDerivAt_bivariatePGF_z2 P X Y hlam hmu hlam_nn hmu_nn 1 ht
    (z₁ := 0) (z₂ := 0) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hd_const := hasDerivAt_constUnitPGF_zero_z2 hrho zero_lt_one (t := cumInact mu t)
  have heq : (fun v ↦ bivariatePGF P X Y 0 v t) =ᶠ[𝓝 (0 : ℝ)]
      (fun v ↦ constUnitPGF rho 1 0 v (cumInact mu t)) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with v hv
    rw [bivariatePGF_prop P X Y hrho hmu hmu_nn 1 ht (by norm_num) (abs_le.mpr ⟨hv.1.le, hv.2.le⟩),
      pow_one]
  have huniq := (hd_pgf.congr_of_eventuallyEq heq.symm).unique hd_const
  have hsum : (∑' p : ℕ × ℕ, stateProb P X Y t p.1 p.2 * (0 : ℝ) ^ p.1 *
      ((p.2 : ℝ) * (0 : ℝ) ^ (p.2 - 1))) = stateProb P X Y t 0 1 := by
    rw [tsum_eq_single (0, 1)]
    · simp
    · rintro ⟨n, k⟩ hp
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have hk1 : k ≠ 1 := fun h ↦ hp (by simp [h])
          simp [zero_pow (by omega : k - 1 ≠ 0)]
      · simp [zero_pow hn.ne']
  rw [hsum] at huniq; rw [huniq]; ring_nf

/-- Finite cumulative-intensity limit of the absorption probability when `M(t) → M ∈ [0, ∞)`. -/
theorem tendsto_absorptionProb_prop_of_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho M : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop (𝓝 M)) :
    Tendsto (fun t ↦ absorptionProb P X Y j t) atTop
      (𝓝 (if rho ≠ 1 then
          ((Real.exp ((rho - 1) * M) - 1) / (rho * Real.exp ((rho - 1) * M) - 1)) ^ j
        else
          (M / (1 + M)) ^ j)) := by
  have hM_nn : 0 ≤ M := ge_of_tendsto htend
    (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦ cumInact_nonneg hmu_nn ht)
  have hev : (fun t ↦ absorptionProb P X Y j t) =ᶠ[atTop] fun t ↦ if rho ≠ 1 then
        ((Real.exp ((rho - 1) * cumInact mu t) - 1) /
          (rho * Real.exp ((rho - 1) * cumInact mu t) - 1)) ^ j
      else (cumInact mu t / (1 + cumInact mu t)) ^ j :=
    Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      absorptionProb_prop P X Y hrho hmu hmu_nn j ht
  refine Tendsto.congr' hev.symm ?_
  by_cases hne : rho ≠ 1
  · have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a :=
      ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    have hden0 : rho * Real.exp ((rho - 1) * M) - 1 ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : Real.exp ((rho - 1) * M) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [Real.exp_pos ((rho - 1) * M)]
      · have hge : 1 ≤ Real.exp ((rho - 1) * M) := Real.one_le_exp (by nlinarith)
        nlinarith [Real.exp_pos ((rho - 1) * M)]
    have hexp : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop
        (𝓝 (Real.exp ((rho - 1) * M))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousAt.tendsto.comp htend
    exact ((hexp.sub tendsto_const_nhds).div ((tendsto_const_nhds.mul hexp).sub tendsto_const_nhds)
      hden0).pow j
  · push Not at hne
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    exact (htend.div (tendsto_const_nhds.add htend) (by linarith)).pow j

/-- Infinite cumulative-intensity limit of the absorption probability when `M(t) → +∞`:
`(1 / ρ)^j` if `ρ > 1` and `1` if `0 < ρ ≤ 1`. -/
theorem tendsto_absorptionProb_prop_atTop_infinite (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    Tendsto (fun t ↦ absorptionProb P X Y j t) atTop
      (𝓝 (if 1 < rho then (1 / rho) ^ j else 1)) := by
  have hev : (fun t ↦ absorptionProb P X Y j t) =ᶠ[atTop]
      fun t ↦ (constUnitPGF rho 1 0 1 (cumInact mu t)) ^ j := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [absorptionProb_eq_bivariatePGF_zero_one (lam := fun s ↦ rho * mu s) (mu := mu) P X Y j ht,
      bivariatePGF_prop P X Y hrho hmu hmu_nn j ht (by norm_num) (by norm_num)]
  have hlim : (charRoot1 rho 1 1) ^ j = if 1 < rho then (1 / rho) ^ j else 1 := by
    rw [charRoot1_one hrho]
    by_cases h : 1 < rho
    · rw [ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), min_eq_right ((div_le_one hrho).mpr h.le)]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (h h').elim),
        min_eq_left ((one_le_div hrho).mpr (not_lt.mp h)), one_pow]
  rw [← hlim]
  exact ((tendsto_constUnitPGF_zero_atTop hrho zero_lt_one le_rfl j).comp htend).congr' hev.symm

/-! #### Ballot/Catalan outbreak-size limit (`p_{0,k}(t)` as `M(t) → +∞`) -/

private def ballotDiffProp (k j : ℕ) : ℕ :=
  Nat.choose (2 * k - j - 1) (k - 1) - Nat.choose (2 * k - j - 1) k

private lemma ballotChoose_le (j m : ℕ) (hj : 1 ≤ j) :
    Nat.choose (2 * m + j - 1) (m + j) ≤ Nat.choose (2 * m + j - 1) m := by
  have hsymm : Nat.choose (2 * m + j - 1) m = Nat.choose (2 * m + j - 1) (m + j - 1) := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + j - 1)]; congr 1; omega
  rw [hsymm]
  rcases Nat.lt_or_ge (2 * m + j - 1) (m + j) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt hlt]; exact Nat.zero_le _
  · have hstep := Nat.choose_succ_right_eq (2 * m + j - 1) (m + j - 1)
    rw [show m + j - 1 + 1 = m + j by omega] at hstep
    have hmul : Nat.choose (2 * m + j - 1) (m + j) * (m + j) ≤
        Nat.choose (2 * m + j - 1) (m + j - 1) * (m + j) :=
      hstep.symm ▸ Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma ballotDiffProp_add_zero (j : ℕ) (hj : 1 ≤ j) : ballotDiffProp j j = 1 := by
  rw [ballotDiffProp, show 2 * j - j - 1 = j - 1 by omega,
    Nat.choose_eq_zero_of_lt (by omega : j - 1 < j), Nat.choose_self]

private lemma ballotDiffProp_one (m : ℕ) : ballotDiffProp (m + 1) 1 = catalan m := by
  rw [ballotDiffProp, show 2 * (m + 1) - 1 - 1 = 2 * m by omega, show m + 1 - 1 = m by omega]
  have hcat := succ_mul_catalan_eq_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at hcat
  have hstep := Nat.choose_succ_right_eq (2 * m) m
  rw [show 2 * m - m = m by omega] at hstep
  have hle := ballotChoose_le 1 m le_rfl
  rw [show 2 * m + 1 - 1 = 2 * m by omega] at hle
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (by zify [hle]; linarith)

private lemma ballotDiffProp_rec (j m : ℕ) (hj : 1 ≤ j) (hm : 1 ≤ m) :
    ballotDiffProp (j + 1 + m) (j + 1) =
      ballotDiffProp (j + m) j + ballotDiffProp (j + 2 + (m - 1)) (j + 2) := by
  have hc1 := Nat.choose_succ_succ (2 * m + j - 1) (m - 1)
  have hc2 := Nat.choose_succ_succ (2 * m + j - 1) (m + j)
  simp only [Nat.succ_eq_add_one, show 2 * m + j - 1 + 1 = 2 * m + j by omega,
    show m - 1 + 1 = m by omega] at hc1 hc2
  have hle1 : Nat.choose (2 * m + j) (m + j + 1) ≤ Nat.choose (2 * m + j) m := by
    simpa [show 2 * m + (j + 1) - 1 = 2 * m + j by omega,
      show m + (j + 1) = m + j + 1 by omega] using ballotChoose_le (j + 1) m (by omega)
  have hle2 := ballotChoose_le j m hj
  have hle3 : Nat.choose (2 * m + j - 1) (m + j + 1) ≤ Nat.choose (2 * m + j - 1) (m - 1) := by
    simpa [show 2 * (m - 1) + (j + 2) - 1 = 2 * m + j - 1 by omega,
      show m - 1 + (j + 2) = m + j + 1 by omega] using ballotChoose_le (j + 2) (m - 1) (by omega)
  have hsym (a b : ℕ) (h : b ≤ a) := (Nat.choose_symm h).symm
  rw [hsym (2 * m + j - 1) (m + j) (by omega),
    show 2 * m + j - 1 - (m + j) = m - 1 by omega] at hc2 hle2
  rw [ballotDiffProp, ballotDiffProp, ballotDiffProp,
    show 2 * (j + 1 + m) - (j + 1) - 1 = 2 * m + j by omega,
    show j + 1 + m - 1 = m + j by omega, show j + 1 + m = m + j + 1 by omega,
    show 2 * (j + m) - j - 1 = 2 * m + j - 1 by omega, show j + m - 1 = m + j - 1 by omega,
    show j + m = m + j by omega, show 2 * (j + 2 + (m - 1)) - (j + 2) - 1 = 2 * m + j - 1 by omega,
    show j + 2 + (m - 1) - 1 = m + j by omega, show j + 2 + (m - 1) = m + j + 1 by omega,
    hsym (2 * m + j) (m + j) (by omega), show 2 * m + j - (m + j) = m by omega,
    hsym (2 * m + j - 1) (m + j - 1) (by omega), show 2 * m + j - 1 - (m + j - 1) = m by omega,
    hsym (2 * m + j - 1) (m + j) (by omega), show 2 * m + j - 1 - (m + j) = m - 1 by omega]
  zify [hle1, hle2, hle3]; linarith

private lemma ballotDiffProp_le_two_pow (j m : ℕ) :
    (ballotDiffProp (j + m) j : ℝ) ≤ 2 ^ (2 * m + j) := by
  have hle : ballotDiffProp (j + m) j ≤ 2 ^ (2 * m + j) :=
    (Nat.sub_le _ _).trans ((Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  exact_mod_cast hle

private noncomputable def ballotSeriesProp (j : ℕ) (x : ℝ) : ℝ :=
  ∑' m : ℕ, (ballotDiffProp (j + m) j : ℝ) * x ^ m

private lemma summable_ballotSeriesProp (j : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 4) :
    Summable (fun m : ℕ ↦ (ballotDiffProp (j + m) j : ℝ) * x ^ m) := by
  have hgeo : Summable (fun m : ℕ ↦ (2 : ℝ) ^ j * (4 * x) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m))
    (fun m ↦ ?_) hgeo
  calc (ballotDiffProp (j + m) j : ℝ) * x ^ m
      ≤ 2 ^ (2 * m + j) * x ^ m := by gcongr; exact ballotDiffProp_le_two_pow j m
    _ = (2 : ℝ) ^ j * (4 * x) ^ m := by
        rw [pow_add, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring

private lemma ballotSeriesProp_one_eq {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8) :
    x * ballotSeriesProp 1 x = (1 - Real.sqrt (1 - 4 * x)) / 2 := by
  have hB1_eq : ballotSeriesProp 1 x = ∑' m : ℕ, (catalan m : ℝ) * x ^ m :=
    tsum_congr fun m ↦ by rw [add_comm 1 m, ballotDiffProp_one]
  have hsum_cat : Summable (fun m : ℕ ↦ (catalan m : ℝ) * x ^ m) :=
    (summable_ballotSeriesProp 1 hx0 (by linarith)).congr fun m ↦ by
      rw [add_comm 1 m, ballotDiffProp_one]
  let F : ℕ × ℕ → ℝ := fun p ↦ ((catalan p.1 : ℝ) * x ^ p.1) * ((catalan p.2 : ℝ) * x ^ p.2)
  have hprod : Summable F := Summable.mul_of_nonneg hsum_cat hsum_cat
    (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m))
    (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m))
  have hsq : ballotSeriesProp 1 x ^ 2 = ∑' m : ℕ, (catalan (m + 1) : ℝ) * x ^ m := by
    rw [sq, hB1_eq, hsum_cat.tsum_mul_tsum hsum_cat hprod]
    let e : (Σ n : ℕ, Finset.antidiagonal n) ≃ ℕ × ℕ :=
      ⟨fun ⟨_, p, _⟩ ↦ p, fun p ↦ ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩,
        fun ⟨_, ⟨_, hp⟩⟩ ↦ by simp only [Finset.mem_antidiagonal] at hp; subst hp; rfl,
        fun ⟨_, _⟩ ↦ rfl⟩
    have hsum_e : Summable (fun c : (Σ n : ℕ, Finset.antidiagonal n) ↦ F (e c)) :=
      e.summable_iff.mpr hprod
    rw [← e.tsum_eq F, hsum_e.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype]
    simp_rw [show ∀ b : Finset.antidiagonal n, e ⟨n, b⟩ = b.1 from fun _ ↦ rfl]
    rw [Finset.sum_coe_sort (Finset.antidiagonal n) F, catalan_succ']
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_antidiagonal] at hp; dsimp only [F]; rw [← hp, pow_add]; ring
  have hquad : x * ballotSeriesProp 1 x ^ 2 - ballotSeriesProp 1 x + 1 = 0 := by
    rw [hsq, hB1_eq, ← tsum_mul_left, hsum_cat.tsum_eq_zero_add]
    simp only [catalan_zero, Nat.cast_one, pow_zero, mul_one]
    rw [show (∑' m : ℕ, x * ((catalan (m + 1) : ℝ) * x ^ m)) =
      ∑' m : ℕ, (catalan (m + 1) : ℝ) * x ^ (m + 1) from
      tsum_congr fun m ↦ by rw [pow_succ]; ring]
    ring
  have hsq_id : (1 - 2 * (x * ballotSeriesProp 1 x)) ^ 2 = 1 - 4 * x := by
    linear_combination 4 * x * hquad
  have hB1_le : ballotSeriesProp 1 x ≤ 4 := by
    rw [hB1_eq]
    have hgeo : Summable (fun m : ℕ ↦ (2 : ℝ) * (4 * x) ^ m) :=
      (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left 2
    have hbd := hsum_cat.tsum_le_tsum (fun m ↦ by
      have h0 := ballotDiffProp_le_two_pow 1 m
      rw [add_comm 1 m, ballotDiffProp_one, pow_add, pow_one, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm] at h0
      exact (mul_le_mul_of_nonneg_right h0 (pow_nonneg hx0 m)).trans_eq
        (by rw [mul_pow]; ring)) hgeo
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith)] at hbd
    exact hbd.trans (by rw [mul_inv_le_iff₀ (by linarith)]; linarith)
  have hpos_val : 0 ≤ 1 - 2 * (x * ballotSeriesProp 1 x) := by
    nlinarith [mul_le_mul_of_nonneg_left hB1_le hx0]
  linarith [show 1 - 2 * (x * ballotSeriesProp 1 x) = Real.sqrt (1 - 4 * x) by
    rw [← Real.sqrt_sq hpos_val, hsq_id]]

private lemma ballotSeriesProp_step (j : ℕ) (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1 / 4) :
    ballotSeriesProp (j + 1) x = ballotSeriesProp j x + x * ballotSeriesProp (j + 2) x := by
  have hs1 := summable_ballotSeriesProp (j + 1) hx0 hx
  have hs0 := summable_ballotSeriesProp j hx0 hx
  have hs2 := summable_ballotSeriesProp (j + 2) hx0 hx
  simp only [ballotSeriesProp] at *
  rw [hs1.tsum_eq_zero_add, hs0.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [add_zero, ballotDiffProp_add_zero (j + 1) (by omega),
    ballotDiffProp_add_zero j hj, Nat.cast_one, pow_zero, mul_one]
  rw [add_assoc]; congr 1
  have hs0' : Summable (fun m : ℕ ↦ (ballotDiffProp (j + (m + 1)) j : ℝ) * x ^ (m + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  rw [← hs0'.tsum_add (hs2.mul_left x)]
  refine tsum_congr fun m ↦ ?_
  have hrec := ballotDiffProp_rec j (m + 1) hj (by omega)
  simp only [Nat.add_sub_cancel] at hrec
  have hrec_r : (ballotDiffProp (j + 1 + (m + 1)) (j + 1) : ℝ) =
      (ballotDiffProp (j + (m + 1)) j : ℝ) + (ballotDiffProp (j + 2 + m) (j + 2) : ℝ) := by
    exact_mod_cast hrec
  rw [hrec_r, pow_succ]; ring

private lemma ballotSeriesProp_pow (j : ℕ) (hj : 1 ≤ j) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8) :
    ballotSeriesProp j x = ballotSeriesProp 1 x ^ j := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [ballotSeriesProp]; rw [tsum_eq_single 0, tsum_eq_single 0]
    · simp [ballotDiffProp_add_zero j hj, ballotDiffProp_add_zero 1 le_rfl]
    · intro m hm; simp [zero_pow hm]
    · intro m hm; simp [zero_pow hm]
  have hsq_rel : x * ballotSeriesProp 1 x ^ 2 = ballotSeriesProp 1 x - 1 := by
    have h1 : (1 - 2 * (x * ballotSeriesProp 1 x)) ^ 2 = 1 - 4 * x := by
      rw [ballotSeriesProp_one_eq hx0 hx, mul_div_cancel₀ _ two_ne_zero, sub_sub_cancel,
        Real.sq_sqrt (by linarith)]
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      (4 * x) * (x * ballotSeriesProp 1 x ^ 2 - (ballotSeriesProp 1 x - 1)) = 0)).resolve_left
      (by positivity))
  have hstep1 : ballotSeriesProp 2 x = ballotSeriesProp 1 x ^ 2 := by
    have hs0 := summable_ballotSeriesProp 1 hx0 (by linarith)
    have h12 : x * ballotSeriesProp 2 x = ballotSeriesProp 1 x - 1 := by
      simp only [ballotSeriesProp, ← tsum_mul_left]; rw [hs0.tsum_eq_zero_add]
      simp only [add_zero, ballotDiffProp_add_zero 1 le_rfl, Nat.cast_one, pow_zero, mul_one,
        add_sub_cancel_left]
      refine tsum_congr fun m ↦ ?_
      have hc : ballotDiffProp (2 + m) 2 = ballotDiffProp (1 + (m + 1)) 1 := by
        simp only [ballotDiffProp, show 2 + m = m + 2 by omega, show 1 + (m + 1) = m + 2 by omega]
        rw [show 2 * (m + 2) - 2 - 1 = 2 * m + 1 by omega, show m + 2 - 1 = m + 1 by omega,
          show 2 * (m + 2) - 1 - 1 = 2 * m + 2 by omega]
        have p1 := Nat.choose_succ_succ (2 * m + 1) m
        have p2 := Nat.choose_succ_succ (2 * m + 1) (m + 1)
        simp only [Nat.succ_eq_add_one] at p1 p2
        rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at p1 p2
        rw [show m + 1 + 1 = m + 2 by omega] at p2
        have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]; congr 1; omega
        have hle1 : Nat.choose (2 * m + 2) (m + 2) ≤ Nat.choose (2 * m + 2) (m + 1) := by
          simpa [show 2 * (m + 1) + 1 - 1 = 2 * m + 2 by omega,
            show m + 1 + 1 = m + 2 by omega] using ballotChoose_le 1 (m + 1) le_rfl
        have hle2 : Nat.choose (2 * m + 1) (m + 2) ≤ Nat.choose (2 * m + 1) m := by
          simpa [show 2 * m + 2 - 1 = 2 * m + 1 by omega] using ballotChoose_le 2 m (by omega)
        rw [hsym]; have hsym2 := hsym
        zify [hle1, hle2]; zify at p1 p2 hsym2; linarith
      rw [hc, pow_succ]; ring
    exact mul_left_cancel₀ hx_pos.ne' (by linarith)
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · omega
    · simp
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact hstep1
      · have hstep := ballotSeriesProp_step k hk_pos hx0 (by linarith)
        have hmul : x * ballotSeriesProp (k + 2) x = x * ballotSeriesProp 1 x ^ (k + 2) := by
          rw [show x * ballotSeriesProp (k + 2) x =
              ballotSeriesProp (k + 1) x - ballotSeriesProp k x by linarith,
            ih (k + 1) (by omega) (by omega), ih k (by omega) hk_pos, pow_succ' _ k, pow_add]
          linear_combination -ballotSeriesProp 1 x ^ k * hsq_rel
        exact mul_left_cancel₀ hx_pos.ne' hmul

private lemma tendsto_mul_tsum_pow_nhdsGT_zero {c : ℕ → ℝ} {C : ℝ}
    (hc0 : ∀ r, 0 ≤ c r) (hcC : ∀ r, c r ≤ C) :
    Tendsto (fun z : ℝ ↦ z * ∑' r : ℕ, c r * z ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hC0 : 0 ≤ C := (hc0 0).trans (hcC 0)
  have hlim : Tendsto (fun z : ℝ ↦ 2 * C * z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, id_eq] using ((tendsto_const_nhds (x := 2 * C)).mul
      (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun z hz ↦
      mul_nonneg hz.1.le (tsum_nonneg fun r ↦ mul_nonneg (hc0 r) (pow_nonneg hz.1.le r)))
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun z hz ↦ ?_)
  have hgeo : Summable (fun r : ℕ ↦ C * (1 / 2 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  have hsum : Summable (fun r : ℕ ↦ c r * z ^ r) := Summable.of_nonneg_of_le
    (fun r ↦ mul_nonneg (hc0 r) (pow_nonneg hz.1.le r)) (fun r ↦ mul_le_mul (hcC r)
      (pow_le_pow_left₀ hz.1.le hz.2.le r) (pow_nonneg hz.1.le r) hC0) hgeo
  have hbd := mul_le_mul_of_nonneg_left (hsum.tsum_le_tsum (fun r ↦ mul_le_mul (hcC r)
    (pow_le_pow_left₀ hz.1.le hz.2.le r) (pow_nonneg hz.1.le r) hC0) hgeo) hz.1.le
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hbd
  linarith

private lemma monotoneOn_stateProb_zero (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} (rho : ℝ) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j k : ℕ} (hj : 1 ≤ j) (hk : j ≤ k)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j] :
    MonotoneOn (fun t ↦ stateProb P X Y t 0 k) (Set.Ici 0) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun _ ht ↦ (hasDerivWithinAt_stateProb_absorbing (mu := mu) (fun s ↦ rho * mu s) ht hj
      hk).continuousWithinAt)
    (fun _ ht ↦ (hasDerivWithinAt_stateProb_absorbing (mu := mu) (fun s ↦ rho * mu s)
      (interior_subset ht) hj hk).mono interior_subset)
    (fun t ht ↦ mul_nonneg (stateProb_nonneg P X Y t 1 (k - 1)) (hmu_nn t (interior_subset ht)))

/-- **Ballot/Catalan outbreak-size limit**: when `M(t) → +∞`, for all `1 ≤ j ≤ k`,
`p_{0,k}(t) → (1 + 1/ρ)^j (ρ / (1 + ρ)^2)^k [choose(2k - j - 1, k - 1) - choose(2k - j - 1, k)]`.
-/
theorem tendsto_stateProb_zero_prop_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t)
    {j k : ℕ} (hj : 1 ≤ j) (hk : j ≤ k)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    Tendsto (fun t ↦ stateProb P X Y t 0 k) atTop
      (𝓝 ((1 + 1 / rho) ^ j * (rho / (1 + rho) ^ 2) ^ k *
        ((Nat.choose (2 * k - j - 1) (k - 1) - Nat.choose (2 * k - j - 1) k : ℕ) : ℝ))) := by
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  have hmono_all : ∀ m : ℕ, j ≤ m →
      ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧ Tendsto (fun t ↦ stateProb P X Y t 0 m) atTop (𝓝 L) := fun m hm ↦ by
    have hmono := monotoneOn_stateProb_zero P X Y rho hmu_nn hj hm
    let g : ℝ → ℝ := fun t ↦ stateProb P X Y (max t 0) 0 m
    have hg_bdd : BddAbove (Set.range g) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; dsimp only [g]; rw [stateProb_def]; exact measureReal_le_one⟩
    refine ⟨⨆ t : ℝ, g t, le_trans (stateProb_nonneg P X Y 0 0 m)
        ((le_ciSup hg_bdd 0).trans_eq' (by simp [g])),
      ciSup_le fun t ↦ by dsimp only [g]; rw [stateProb_def]; exact measureReal_le_one,
      (tendsto_atTop_ciSup (fun a b hab ↦ hmono (le_max_right a 0) (le_max_right b 0)
        (max_le_max hab le_rfl)) hg_bdd).congr'
        (hev.mono fun t ht ↦ by simp [max_eq_left ht])⟩
  choose L hL0 hL1 hLtend using fun m : ℕ ↦ by
    by_cases hm : j ≤ m
    · exact hmono_all m hm
    · exact ⟨0, le_rfl, zero_le_one, tendsto_const_nhds.congr' (hev.mono fun t ht ↦
        (stateProb_eq_zero_of_lt (fun s ↦ rho * mu s) mu j ht (by omega)).symm)⟩
  have hsum_eq : ∀ z₂ ∈ Set.Ico (0 : ℝ) 1,
      (∑' m : ℕ, L m * z₂ ^ m) = (charRoot1 rho 1 z₂) ^ j := fun z₂ hz₂ ↦ by
    have hz₂_abs : |z₂| ≤ 1 := abs_le.mpr ⟨by linarith [hz₂.1], hz₂.2.le⟩
    have hpgf_lim := ((tendsto_constUnitPGF_zero_atTop hrho zero_lt_one hz₂.2.le j).comp
      htend).congr' (hev.mono fun t ht ↦
        (bivariatePGF_prop P X Y hrho hmu hmu_nn j ht (by norm_num) hz₂_abs).symm)
    have hconv : Tendsto (fun t ↦ ∑' m : ℕ, stateProb P X Y t 0 m * z₂ ^ m) atTop
        (𝓝 (∑' m : ℕ, L m * z₂ ^ m)) :=
      tendsto_tsum_of_dominated_convergence (summable_geometric_of_lt_one hz₂.1 hz₂.2)
        (fun m ↦ (hLtend m).mul_const _) (hev.mono fun t _ m ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stateProb_nonneg P X Y t 0 m)
            (pow_nonneg hz₂.1 m))]
          exact (mul_le_mul_of_nonneg_right (by rw [stateProb_def]; exact measureReal_le_one)
            (pow_nonneg hz₂.1 m)).trans_eq (one_mul _))
    have htsum_lim : Tendsto (fun t ↦ bivariatePGF P X Y 0 z₂ t) atTop
        (𝓝 (∑' m : ℕ, L m * z₂ ^ m)) := hconv.congr' (hev.mono fun t ht ↦ by
      have hX := IsTwoDimBirthDeathProcess.measurable_X (P := P) (X := X) (Y := Y)
        (lam := fun s ↦ rho * mu s) (mu := mu) (j := j) t ht
      have hY := IsTwoDimBirthDeathProcess.measurable_Y (P := P) (X := X) (Y := Y)
        (lam := fun s ↦ rho * mu s) (mu := mu) (j := j) t ht
      dsimp only
      rw [bivariatePGF_def, ProbabilityTheory.jointPgf_zero_left_eq_tsum (μ := P)
        hX.aemeasurable hY.aemeasurable hz₂_abs]
      exact tsum_congr fun m ↦ by rw [← stateProb_def])
    exact tendsto_nhds_unique htsum_lim hpgf_lim
  let A : ℕ → ℝ := fun m ↦
    (1 + 1 / rho) ^ j * (rho / (1 + rho) ^ 2) ^ (j + m) * (ballotDiffProp (j + m) j : ℝ)
  have hfrac_le : rho / (1 + rho) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (rho - 1)]
  have hchar_eq : ∀ z₂ ∈ Set.Icc (0 : ℝ) (1 / 2),
      (charRoot1 rho 1 z₂) ^ j = ∑' m : ℕ, A m * z₂ ^ (j + m) := fun z₂ hz₂ ↦ by
    let x : ℝ := rho / (1 + rho) ^ 2 * z₂
    have hx0 : 0 ≤ x := mul_nonneg (div_nonneg hrho.le (sq_nonneg _)) hz₂.1
    have hx_le : x ≤ 1 / 8 := (mul_le_mul hfrac_le hz₂.2 hz₂.1 (by norm_num)).trans_eq (by norm_num)
    have hcr : charRoot1 rho 1 z₂ = (1 + 1 / rho) * x * ballotSeriesProp 1 x := by
      rw [mul_assoc (1 + 1 / rho), ballotSeriesProp_one_eq hx0 hx_le, charRoot1_apply,
        charDiscriminant_apply]
      have h1r : 1 + rho ≠ 0 := by positivity
      have hd_eq : (rho + 1) ^ 2 - 4 * z₂ * rho * 1 = (1 + rho) ^ 2 * (1 - 4 * x) := by
        dsimp [x]; field_simp; ring
      rw [hd_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hrho0 : rho ≠ 0 := hrho.ne'
      dsimp [x]; field_simp; ring
    rw [hcr, mul_pow, mul_pow, ← ballotSeriesProp_pow j hj hx0 hx_le, ballotSeriesProp,
      ← tsum_mul_left]
    exact tsum_congr fun m ↦ by simp only [A, x, mul_pow, pow_add]; ring
  have hpeel : ∀ m : ℕ, L (j + m) = A m := fun m ↦ by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have heq_pos : ∀ z₂ ∈ Set.Ioo (0 : ℝ) (1 / 2),
          L (j + m) + z₂ * (∑' r : ℕ, L (r + (j + m + 1)) * z₂ ^ r) =
            A m + z₂ * (∑' r : ℕ, A (r + (m + 1)) * z₂ ^ r) := fun z₂ hz₂ ↦ by
        have hfull := (hsum_eq z₂ ⟨hz₂.1.le, by linarith [hz₂.2]⟩).trans
          (hchar_eq z₂ ⟨hz₂.1.le, hz₂.2.le⟩)
        have hL_sum : Summable (fun n : ℕ ↦ L n * z₂ ^ n) :=
          Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hL0 n) (pow_nonneg hz₂.1.le n))
            (fun n ↦ mul_le_mul_of_nonneg_right (hL1 n) (pow_nonneg hz₂.1.le n))
            (by simpa using summable_geometric_of_lt_one hz₂.1.le (by linarith [hz₂.2]))
        have hx0' : 0 ≤ rho / (1 + rho) ^ 2 * z₂ :=
          mul_nonneg (div_nonneg hrho.le (sq_nonneg _)) hz₂.1.le
        have hx_lt : rho / (1 + rho) ^ 2 * z₂ < 1 / 4 := by
          have := mul_le_mul hfrac_le hz₂.2.le hz₂.1.le (by norm_num); linarith
        have hA_sum : Summable (fun n : ℕ ↦ A n * z₂ ^ (j + n)) :=
          ((summable_ballotSeriesProp j hx0' hx_lt).mul_left
            ((1 + 1 / rho) ^ j * (rho / (1 + rho) ^ 2 * z₂) ^ j)).congr fun n ↦ by
              simp only [A, pow_add, mul_pow]; ring
        have hL_split := (hL_sum.sum_add_tsum_nat_add (j + m + 1)).symm
        have hL_zero : ∑ i ∈ Finset.range (j + m + 1), L i * z₂ ^ i =
            (∑ i ∈ Finset.range m, L (j + i) * z₂ ^ (j + i)) + L (j + m) * z₂ ^ (j + m) := by
          rw [Finset.sum_range_succ, Finset.sum_range_add, Finset.sum_eq_zero fun i hi ↦ by
            have hij : i < j := Finset.mem_range.mp hi
            have hLi : L i = 0 := tendsto_nhds_unique (hLtend i) (tendsto_const_nhds.congr'
              (hev.mono fun t ht ↦
                (stateProb_eq_zero_of_lt (fun s ↦ rho * mu s) mu j ht (by omega)).symm))
            simp [hLi], zero_add]
        have hA_split := (hA_sum.sum_add_tsum_nat_add (m + 1)).symm
        rw [Finset.sum_range_succ] at hA_split
        have hpref : ∑ i ∈ Finset.range m, L (j + i) * z₂ ^ (j + i) =
            ∑ i ∈ Finset.range m, A i * z₂ ^ (j + i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi)]
        have hL_tail : (∑' r : ℕ, L (r + (j + m + 1)) * z₂ ^ (r + (j + m + 1))) =
            z₂ ^ (j + m) * (z₂ * ∑' r : ℕ, L (r + (j + m + 1)) * z₂ ^ r) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun r ↦ by rw [pow_add, pow_succ]; ring
        have hA_tail : (∑' r : ℕ, A (r + (m + 1)) * z₂ ^ (j + (r + (m + 1)))) =
            z₂ ^ (j + m) * (z₂ * ∑' r : ℕ, A (r + (m + 1)) * z₂ ^ r) := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun r ↦ by
            rw [show j + (r + (m + 1)) = (j + m) + (r + 1) by omega, pow_add, pow_succ]; ring
        rw [hL_split, hL_zero, hL_tail, hA_split, hA_tail, hpref] at hfull
        exact mul_left_cancel₀ (pow_ne_zero (j + m) hz₂.1.ne') (by linarith)
      have hL_lim : Tendsto
          (fun z₂ : ℝ ↦ L (j + m) + z₂ * ∑' r : ℕ, L (r + (j + m + 1)) * z₂ ^ r)
          (𝓝[>] 0) (𝓝 (L (j + m) + 0)) :=
        tendsto_const_nhds.add (tendsto_mul_tsum_pow_nhdsGT_zero
          (c := fun r ↦ L (r + (j + m + 1))) (fun r ↦ hL0 _) (fun r ↦ hL1 _))
      have hA_bd : ∀ r, A (r + (m + 1)) ≤ (1 + 1 / rho) ^ j := fun r ↦ by
        simp only [A]
        have h4 : (1 / 4 : ℝ) ^ (j + (r + (m + 1))) * 2 ^ (2 * (r + (m + 1)) + j) =
            (1 / 2) ^ j := by
          calc (1 / 4 : ℝ) ^ (j + (r + (m + 1))) * 2 ^ (2 * (r + (m + 1)) + j)
              = ((1 / 4 : ℝ) * 2) ^ j * ((1 / 4 : ℝ) * 2 ^ 2) ^ (r + (m + 1)) := by
                  rw [pow_add (1 / 4 : ℝ) j, pow_add (2 : ℝ) _ j, pow_mul (2 : ℝ) 2,
                    mul_pow, mul_pow]; ring
            _ = (1 / 2) ^ j := by norm_num
        have hle := mul_le_mul
          (pow_le_pow_left₀ (div_nonneg hrho.le (sq_nonneg _)) hfrac_le (j + (r + (m + 1))))
          (ballotDiffProp_le_two_pow j (r + (m + 1))) (Nat.cast_nonneg _) (by positivity)
        rw [h4] at hle; rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      have hA_lim : Tendsto (fun z₂ : ℝ ↦ A m + z₂ * ∑' r : ℕ, A (r + (m + 1)) * z₂ ^ r)
          (𝓝[>] 0) (𝓝 (A m + 0)) :=
        tendsto_const_nhds.add (tendsto_mul_tsum_pow_nhdsGT_zero (fun r ↦ by dsimp [A]; positivity)
          hA_bd)
      have hev_eq := Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num)) heq_pos
      simpa using tendsto_nhds_unique (hL_lim.congr' hev_eq) hA_lim
  have hLk := hpeel (k - j); rw [Nat.add_sub_of_le hk] at hLk
  have hLt := hLtend k; rw [hLk] at hLt
  simpa only [A, Nat.add_sub_of_le hk, ballotDiffProp] using hLt

/-- Sum of long-time absorption-state limits equals `lim_{t → ∞} p_{A_j}(t)` (`\label{Section9}`).
-/
theorem tsum_stateProb_zero_prop_limit_eq {rho : ℝ} (hrho : 0 < rho) {j : ℕ} (hj : 1 ≤ j) :
    (∑' k : ℕ, (1 + 1 / rho) ^ j * (rho / (1 + rho) ^ 2) ^ (j + k) *
        ((Nat.choose (2 * (j + k) - j - 1) (j + k - 1) -
          Nat.choose (2 * (j + k) - j - 1) (j + k) : ℕ) : ℝ)) =
      if 1 < rho then (1 / rho) ^ j else 1 := by
  let mu : ℝ → ℝ := fun _ ↦ 1
  have hmu : ContinuousOn mu (Set.Ici 0) := continuousOn_const
  have hmu_nn : ∀ t : ℝ, t ≥ 0 → 0 ≤ mu t := fun _ _ ↦ zero_le_one
  have hlam : ContinuousOn (fun t ↦ rho * mu t) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ t : ℝ, t ≥ 0 → 0 ≤ rho * mu t := fun _ _ ↦ mul_nonneg hrho.le zero_le_one
  let P := canonicalMeasure (fun t ↦ rho * mu t) mu hlam hmu hlam_nn hmu_nn j
  have htend : Tendsto (cumInact mu) atTop atTop := by
    rw [show cumInact mu = fun t ↦ t by ext t; simp [cumInact_apply, mu]]; exact tendsto_id
  let L : ℕ → ℝ := fun k ↦ (1 + 1 / rho) ^ j * (rho / (1 + rho) ^ 2) ^ (j + k) *
    ((Nat.choose (2 * (j + k) - j - 1) (j + k - 1) -
      Nat.choose (2 * (j + k) - j - 1) (j + k) : ℕ) : ℝ)
  have hL_tend : ∀ k,
      Tendsto (fun t ↦ stateProb P canonicalSpreaders canonicalInactives t 0 (j + k))
        atTop (𝓝 (L k)) := fun k ↦ tendsto_stateProb_zero_prop_atTop P canonicalSpreaders
    canonicalInactives hrho hmu hmu_nn hj (Nat.le_add_right j k) htend
  have hlimA := tendsto_absorptionProb_prop_atTop_infinite P canonicalSpreaders canonicalInactives
    hrho hmu hmu_nn j htend
  let limA : ℝ := if 1 < rho then (1 / rho) ^ j else 1
  have hsp_sum : ∀ t ≥ 0,
      Summable (fun k : ℕ ↦ stateProb P canonicalSpreaders canonicalInactives t 0 (j + k)) :=
    fun t ht ↦ ((summable_kolmogorovKernel hlam hmu hlam_nn hmu_nn j ht).congr fun p ↦
      (stateProb_eq_kolmogorovKernel P canonicalSpreaders canonicalInactives hlam hmu
        j ht p.1 p.2).symm).comp_injective
        (fun a b (h : ((0, j + a) : ℕ × ℕ) = (0, j + b)) ↦ by simpa using h)
  have hL_fin : ∀ F : Finset ℕ, ∑ k ∈ F, L k ≤ limA := fun F ↦
    le_of_tendsto_of_tendsto (tendsto_finsetSum F fun k _ ↦ hL_tend k) hlimA
      (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        dsimp only
        rw [absorptionProb_eq_tsum (lam := fun s ↦ rho * mu s) (mu := mu) P canonicalSpreaders
          canonicalInactives j ht]
        exact (hsp_sum t ht).sum_le_tsum F fun k _ ↦
          stateProb_nonneg P canonicalSpreaders canonicalInactives t 0 (j + k))
  have hL_sum : Summable L := summable_of_sum_le (fun k ↦ by dsimp [L]; positivity) hL_fin
  have hlimA_le : limA ≤ ∑' k, L k := by
    refine le_of_tendsto hlimA (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    rw [absorptionProb_eq_tsum (lam := fun s ↦ rho * mu s) (mu := mu) P canonicalSpreaders
      canonicalInactives j ht]
    refine (hsp_sum t ht).tsum_le_tsum (fun k ↦ ge_of_tendsto (hL_tend k)
      (Filter.eventually_ge_atTop t |>.mono fun s hs ↦
        monotoneOn_stateProb_zero P canonicalSpreaders canonicalInactives rho hmu_nn hj
          (Nat.le_add_right j k) ht (ht.trans hs) hs)) hL_sum
  exact le_antisymm (hL_sum.tsum_le_of_sum_le hL_fin) hlimA_le

/-! #### Section 6 PGF / Absorption / Example `p_{0,1}` Errata Counterexamples -/

/-- Counterexample refuting the paper's missing-`ρ` PGF formula, `\label{probPAprop}`, and
finite-`M` absorption limit in Section 6 at `ρ = 2, μ ≡ 1, j = 1, t = 1`. -/
theorem erratum_prop_pgf_and_absorption_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun _ ↦ (2 : ℝ) * 1) (fun _ ↦ 1) 1),
      let M := cumInact (fun _ ↦ (1 : ℝ)) 1
      let xi1 := charRoot1 2 1 1
      let xi2 := charRoot2 2 1 1
      bivariatePGF P canonicalSpreaders canonicalInactives 0 1 1 ≠
        ((xi2 * (0 - xi1) - xi1 * (0 - xi2) * Real.exp ((xi2 - xi1) * M)) /
          (0 - xi1 - (0 - xi2) * Real.exp ((xi2 - xi1) * M))) ^ 1 ∧
      absorptionProb P canonicalSpreaders canonicalInactives 1 1 ≠
        ((Real.exp ((2 - 1) / 2 * M) - 1) / (2 * Real.exp ((2 - 1) / 2 * M) - 1)) ^ 1 := by
  let P := canonicalMeasure (fun _ : ℝ ↦ (2 : ℝ) * 1) (fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 1
  refine ⟨P, inferInstance, inferInstance, ?_⟩
  have hM1 : cumInact (fun _ ↦ (1 : ℝ)) 1 = 1 := by simp [cumInact_apply]
  have hpgf : bivariatePGF P canonicalSpreaders canonicalInactives 0 1 1 =
      (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
    rw [bivariatePGF_prop (rho := 2) P canonicalSpreaders canonicalInactives (by norm_num)
      continuousOn_const (fun _ _ ↦ zero_le_one) 1 zero_le_one (by norm_num) (by norm_num),
      pow_one, constUnitPGF_zero_one (by norm_num), hM1]; simp; norm_num
  have habs : absorptionProb P canonicalSpreaders canonicalInactives 1 1 =
      (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
    rw [absorptionProb_eq_bivariatePGF_zero_one (lam := fun _ ↦ (2 : ℝ) * 1) (mu := fun _ ↦ 1) P
      canonicalSpreaders canonicalInactives 1 zero_le_one, hpgf]
  have hxi1 : charRoot1 2 1 1 = 1 / 2 := by rw [charRoot1_one (by norm_num)]; norm_num
  have hxi2 : charRoot2 2 1 1 = 1 := by rw [charRoot2_one (by norm_num)]; norm_num
  have h1 : 1 < Real.exp (1 / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexp_lt : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  have hlt : (Real.exp (1 / 2) - 1) / (2 * Real.exp (1 / 2) - 1) <
      (Real.exp 1 - 1) / (2 * Real.exp 1 - 1) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hden : (0 - (1 / 2 : ℝ) - (0 - 1) * Real.exp ((1 - 1 / 2) * 1)) ≠ 0 := by
    nlinarith [show (1 - 1 / 2 : ℝ) * 1 = 1 / 2 by norm_num]
  dsimp only; rw [hM1, hxi1, hxi2, hpgf, habs]
  exact ⟨by
    rw [show ((1 * (0 - (1 / 2 : ℝ)) - (1 / 2) * (0 - 1) * Real.exp ((1 - 1 / 2) * 1)) /
        (0 - (1 / 2) - (0 - 1) * Real.exp ((1 - 1 / 2) * 1))) ^ 1 =
        (Real.exp (1 / 2) - 1) / (2 * Real.exp (1 / 2) - 1) by field_simp [hden]; ring_nf]
    exact hlt.ne',
    by
    rw [show ((Real.exp ((2 - 1) / 2 * 1) - 1) / (2 * Real.exp ((2 - 1) / 2 * 1) - 1)) ^ 1 =
        (Real.exp (1 / 2) - 1) / (2 * Real.exp (1 / 2) - 1) by norm_num]
    exact hlt.ne'⟩

/-- Counterexample refuting the missing-`ρ` factor in Example `p_{0,1}(t)` (Section 6)
for `ρ = 2, μ ≡ 1, j = 1, t = 1`. -/
theorem erratum_prop_stateProb_zero_one_counterexample :
    ∃ (P : Measure CanonicalSpace) (_ : IsProbabilityMeasure P)
      (_ : IsTwoDimBirthDeathProcess P canonicalSpreaders canonicalInactives
        (fun _ ↦ (2 : ℝ) * 1) (fun _ ↦ 1) 1),
      stateProb P canonicalSpreaders canonicalInactives 1 0 1 ≠
        (1 - Real.exp (-(1 + 2) / 2 * cumInact (fun _ ↦ (1 : ℝ)) 1)) / (1 + 2) := by
  let P := canonicalMeasure (fun _ : ℝ ↦ (2 : ℝ) * 1) (fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ by norm_num) (fun _ _ ↦ zero_le_one) 1
  refine ⟨P, inferInstance, inferInstance, ?_⟩
  rw [stateProb_zero_one_prop (rho := 2) P canonicalSpreaders canonicalInactives (by norm_num)
    continuousOn_const (fun _ _ ↦ zero_le_one) zero_le_one,
    show cumInact (fun _ ↦ (1 : ℝ)) 1 = 1 by simp [cumInact_apply]]
  have hexp : Real.exp (-(1 + 2) * 1) < Real.exp (-(1 + 2) / 2 * 1) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

end PGFAndAbsorption

/-! ### 3. Section 6.1: Conditional moments, dispersion, and periodic rates for `X(t)` -/

section SpreaderMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Closed-form `η(t) = exp((ρ - 1) M(t))` for proportional intensities `λ(t) = ρ μ(t)`. -/
theorem etaFun_prop {mu : ℝ → ℝ} (rho : ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    etaFun (fun s ↦ rho * mu s) mu t = Real.exp ((rho - 1) * cumInact mu t) := by
  have hint : IntervalIntegrable mu volume 0 t :=
    (hmu.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  rw [etaFun_apply, cumInact_apply, intervalIntegral.integral_sub (hint.const_mul rho) hint,
    intervalIntegral.integral_const_mul, ← sub_one_mul]

/-- Closed-form `φ_X(t)` for proportional intensities `λ(t) = ρ μ(t)`. -/
theorem phiXFun_prop {mu : ℝ → ℝ} (rho : ℝ) (hmu : ContinuousOn mu (Set.Ici 0))
    {t : ℝ} (ht : 0 ≤ t) :
    phiXFun (fun s ↦ rho * mu s) mu t =
      if rho ≠ 1 then rho / (rho - 1) * (1 - Real.exp (-((rho - 1) * cumInact mu t)))
      else cumInact mu t := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  by_cases hne : rho ≠ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hne).elim]
    let g : ℝ → ℝ := fun s ↦ phiXFun (fun τ ↦ rho * mu τ) mu s -
      rho / (rho - 1) * (1 - Real.exp (-((rho - 1) * cumInact mu s)))
    have hg_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) s := fun s hs ↦ by
      have h2 := ((hasDerivWithinAt_cumInact hmu hs).const_mul (rho - 1)).fun_neg.exp
      refine ((hasDerivWithinAt_phiXFun hlam hmu hs).sub
        (((hasDerivWithinAt_const s (Set.Ici 0) 1).sub h2).const_mul
          (rho / (rho - 1)))).congr_deriv ?_
      rw [etaFun_prop rho hmu hs, Real.exp_neg]
      have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hexp : Real.exp ((rho - 1) * cumInact mu s) ≠ 0 := Real.exp_ne_zero _
      field_simp; ring
    have hg0 := eq_on_Ici_of_hasDerivWithinAt_zero hg_deriv ht
    have hz : g 0 = 0 := by simp [g]
    linarith
  · push Not at hne; subst hne
    rw [ite_eq_right_iff.mpr (fun h ↦ (h rfl).elim), phiXFun_apply, cumInact_apply]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le ht] at hτ
    rw [etaFun_prop 1 hmu hτ.1, sub_self, zero_mul, Real.exp_zero, div_one, one_mul]

/-- Conditional expected number of spreaders `m_X(t; j) = j exp((ρ - 1) M(t))`. -/
theorem meanX_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    meanX P X t = (j : ℝ) * Real.exp ((rho - 1) * cumInact mu t) := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  rw [meanX_eq P X Y hlam hmu hlam_nn hmu_nn j ht, etaFun_prop rho hmu ht]

/-- **Eq. `\label{VarXprop}`**: closed-form conditional variance `Var_X(t; j)`. -/
theorem varX_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) (j : ℕ)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    varX P X t = if rho ≠ 1 then
        (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp ((rho - 1) * cumInact mu t) *
          (Real.exp ((rho - 1) * cumInact mu t) - 1)
      else 2 * (j : ℝ) * cumInact mu t := by
  have hlam : ContinuousOn (fun s ↦ rho * mu s) (Set.Ici 0) := continuousOn_const.mul hmu
  have hlam_nn : ∀ s ≥ 0, 0 ≤ rho * mu s := fun s hs ↦ mul_nonneg hrho.le (hmu_nn s hs)
  rw [varX_eq P X Y hlam hmu hlam_nn hmu_nn j ht, etaFun_prop rho hmu ht, phiXFun_prop rho hmu ht]
  split_ifs with hne
  · have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hexp : Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := Real.exp_ne_zero _
    rw [Real.exp_neg]; field_simp; ring
  · push Not at hne; subst hne; simp; ring

/-- Closed-form Fano factor (dispersion index) `D_X(t; j)` for `1 ≤ j` and `t ≥ 0`. -/
theorem fanoX_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    fanoX P X t = if rho ≠ 1 then
        (rho + 1) / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1)
      else 2 * cumInact mu t := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fanoX_eq, varX_prop P X Y hrho hmu hmu_nn j ht, meanX_prop P X Y hrho hmu hmu_nn j ht]
  split_ifs with hne
  · have hexp : Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := Real.exp_ne_zero _; field_simp
  · push Not at hne; subst hne; simp; field_simp

/-- Simplified closed-form coefficient of variation `σ_X(t; j)` for `1 ≤ j` and `t ≥ 0`. -/
theorem cvX_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = if rho ≠ 1 then
        Real.sqrt ((rho + 1) / ((j : ℝ) * (rho - 1)) *
          (1 - Real.exp (-((rho - 1) * cumInact mu t))))
      else Real.sqrt (2 * cumInact mu t / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hvar_nn : 0 ≤ varX P X t := by rw [varX_def]; exact ProbabilityTheory.variance_nonneg _ _
  rw [cvX_eq, varX_prop P X Y hrho hmu hmu_nn j ht, meanX_prop P X Y hrho hmu hmu_nn j ht]
  rw [varX_prop P X Y hrho hmu hmu_nn j ht] at hvar_nn
  split_ifs at hvar_nn ⊢ with hne
  · have hden_pos : 0 < (j : ℝ) * Real.exp ((rho - 1) * cumInact mu t) :=
      mul_pos hj_pos (Real.exp_pos _)
    rw [← Real.sqrt_sq hden_pos.le, ← Real.sqrt_div hvar_nn]; congr 1; rw [Real.exp_neg]
    have hexp0 : Real.exp ((rho - 1) * cumInact mu t) ≠ 0 := Real.exp_ne_zero _
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp
  · push Not at hne; subst hne
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
    nth_rw 2 [← Real.sqrt_sq hj_pos.le]
    rw [← Real.sqrt_div hvar_nn]; congr 1; field_simp

/-- Exact paper formula for the coefficient of variation `σ_X(t; j)` (Section 6.1). -/
theorem cvX_prop_paper (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    cvX P X t = if rho ≠ 1 then
        Real.exp (-rho / 2 * cumInact mu t) / (j : ℝ) *
          Real.sqrt ((rho + 1) * (j : ℝ) / (rho - 1) *
            (Real.exp (rho * cumInact mu t) - Real.exp (cumInact mu t)))
      else Real.sqrt (2 * cumInact mu t / (j : ℝ)) := by
  rw [cvX_prop P X Y hrho hmu hmu_nn hj ht]
  split_ifs with hne
  · have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hc_pos : 0 < Real.exp (-rho / 2 * cumInact mu t) / (j : ℝ) :=
      div_pos (Real.exp_pos _) hj_pos
    rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (sq_nonneg _), div_pow, ← Real.exp_nat_mul,
      Nat.cast_ofNat]
    congr 1
    rw [show -((rho - 1) * cumInact mu t) = cumInact mu t - rho * cumInact mu t by ring,
      Real.exp_sub, show 2 * (-rho / 2 * cumInact mu t) = -(rho * cumInact mu t) by ring,
      Real.exp_neg]
    have e1 : Real.exp (rho * cumInact mu t) ≠ 0 := Real.exp_ne_zero _
    have hr1 : rho - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp
  · rfl

/-- **Sharp dispersion characterization for `X(t)`**: for `1 ≤ j`, `ρ > 0`, `t ≥ 0`, `X(t)` is
underdispersed iff `M(t) < log(2ρ / (ρ + 1)) / (ρ - 1)` (`ρ ≠ 1`) or `M(t) < 1 / 2` (`ρ = 1`). -/
theorem isUnderdispersed_X_prop (P : Measure Ω) [IsProbabilityMeasure P] (X Y : ℝ → Ω → ℕ)
    {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho) (hmu : ContinuousOn mu (Set.Ici 0))
    (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsUnderdispersed (fun ω ↦ (X t ω : ℝ)) P ↔
      if rho ≠ 1 then cumInact mu t < Real.log (2 * rho / (rho + 1)) / (rho - 1)
      else cumInact mu t < 1 / 2 := by
  rw [ProbabilityTheory.isUnderdispersed_iff, ← fanoX_def, fanoX_prop P X Y hrho hmu hmu_nn hj ht]
  split_ifs with hne
  · have hr_pos : 0 < 2 * rho / (rho + 1) := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr1_neg : rho - 1 < 0 := sub_neg.mpr hlt
      have h1mr : 0 < 1 - rho := sub_pos.mpr hlt
      rw [show (rho + 1) / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1) =
          (1 - Real.exp ((rho - 1) * cumInact mu t)) * (rho + 1) / (1 - rho) by
          field_simp [hr1_neg.ne, h1mr.ne']; ring,
        div_lt_one h1mr, lt_div_iff_of_neg hr1_neg, Real.log_lt_iff_lt_exp hr_pos,
        div_lt_iff₀ (by positivity), mul_comm (cumInact mu t) (rho - 1)]
      constructor <;> intro h <;> nlinarith
    · have hr1_pos : 0 < rho - 1 := sub_pos.mpr hgt
      rw [show (rho + 1) / (rho - 1) * (Real.exp ((rho - 1) * cumInact mu t) - 1) =
          (Real.exp ((rho - 1) * cumInact mu t) - 1) * (rho + 1) / (rho - 1) by ring,
        div_lt_one hr1_pos, lt_div_iff₀ hr1_pos, Real.lt_log_iff_exp_lt hr_pos,
        lt_div_iff₀ (by positivity), mul_comm (cumInact mu t) (rho - 1)]
      constructor <;> intro h <;> nlinarith
  · push Not at hne; subst hne; constructor <;> intro h <;> linarith

/-- Periodic inactivity rate `μ(t) = μ₀ + α cos(2π t / Q)` (`\label{fig:Figure2}`). -/
noncomputable def periodicInactRate (mu0 alpha Q t : ℝ) : ℝ :=
  mu0 + alpha * Real.cos (2 * Real.pi / Q * t)

/-- Unapplied definitional unfolding of `periodicInactRate`. -/
theorem periodicInactRate_def (mu0 alpha Q : ℝ) :
    periodicInactRate mu0 alpha Q = fun t ↦ mu0 + alpha * Real.cos (2 * Real.pi / Q * t) := by rfl

/-- Pointwise evaluation of `periodicInactRate`. -/
@[simp, grind =]
theorem periodicInactRate_apply (mu0 alpha Q t : ℝ) :
    periodicInactRate mu0 alpha Q t = mu0 + alpha * Real.cos (2 * Real.pi / Q * t) := by rfl

/-- Positivity of `periodicInactRate` when `|α| < μ₀`. -/
theorem periodicInactRate_pos {mu0 alpha Q t : ℝ} (hamp : |alpha| < mu0) :
    0 < periodicInactRate mu0 alpha Q t := by
  rw [periodicInactRate_apply]
  have hcos : |alpha * Real.cos (2 * Real.pi / Q * t)| ≤ |alpha| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq (mul_one _)
  linarith [neg_le_of_abs_le hcos]

/-- Continuity of `periodicInactRate` on `ℝ`. -/
theorem continuous_periodicInactRate (mu0 alpha Q : ℝ) :
    Continuous (periodicInactRate mu0 alpha Q) :=
  continuous_const.add (continuous_const.mul (Real.continuous_cos.comp
    (continuous_const.mul continuous_id)))

/-- Closed-form integral `cumInact (periodicInactRate mu0 alpha Q) t` for `Q ≠ 0`. -/
theorem cumInact_periodicInactRate {mu0 alpha Q : ℝ} (hQ : Q ≠ 0) (t : ℝ) :
    cumInact (periodicInactRate mu0 alpha Q) t =
      mu0 * t + alpha * Q / (2 * Real.pi) * Real.sin (2 * Real.pi / Q * t) := by
  have hc : ∀ s : ℝ, HasDerivAt
      (fun τ ↦ mu0 * τ + alpha * Q / (2 * Real.pi) * Real.sin (2 * Real.pi / Q * τ))
      (periodicInactRate mu0 alpha Q s) s := fun s ↦ by
    have hlin : HasDerivAt (fun τ ↦ 2 * Real.pi / Q * τ) (2 * Real.pi / Q) s :=
      ((hasDerivAt_id s).const_mul (2 * Real.pi / Q)).congr_deriv (mul_one _)
    refine (((hasDerivAt_id s).const_mul mu0).add
      (((Real.hasDerivAt_sin (2 * Real.pi / Q * s)).comp s hlin).const_mul
        (alpha * Q / (2 * Real.pi)))).congr_deriv ?_
    rw [periodicInactRate_apply]
    have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
    field_simp
  rw [cumInact_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hc τ)
    ((continuous_periodicInactRate mu0 alpha Q).intervalIntegrable 0 t)]
  simp

/-- Divergent cumulative intensity `cumInact (periodicInactRate mu0 alpha Q) t → +∞` when
`Q ≠ 0` and `|α| < μ₀`. -/
theorem tendsto_cumInact_periodicInactRate_atTop {mu0 alpha Q : ℝ} (hQ : Q ≠ 0)
    (hamp : |alpha| < mu0) :
    Tendsto (cumInact (periodicInactRate mu0 alpha Q)) atTop atTop := by
  have hlow : ∀ t ≥ 0, (mu0 - |alpha|) * t - |alpha| * |Q| / (2 * Real.pi) ≤
      cumInact (periodicInactRate mu0 alpha Q) t := fun t ht ↦ by
    rw [cumInact_periodicInactRate hQ t]
    have hsin : |alpha * Q / (2 * Real.pi) * Real.sin (2 * Real.pi / Q * t)| ≤
        |alpha| * |Q| / (2 * Real.pi) := by
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)).trans_eq (mul_one _)
    have hlin : |alpha| * t ≥ 0 := mul_nonneg (abs_nonneg _) ht
    linarith [neg_le_of_abs_le hsin]
  exact tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hlow)
    ((Tendsto.const_mul_atTop (sub_pos.mpr hamp) tendsto_id).atTop_add tendsto_const_nhds)

/-- Finite cumulative-intensity limits of `m_X`, `Var_X`, `D_X`, `σ_X` when `M(t) → M ∈ [0, ∞)`. -/
theorem tendsto_X_moments_prop_of_tendsto (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho M : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop (𝓝 M)) :
    Tendsto (meanX P X) atTop (𝓝 ((j : ℝ) * Real.exp ((rho - 1) * M))) ∧
    Tendsto (varX P X) atTop (𝓝 (if rho ≠ 1 then
      (j : ℝ) * (rho + 1) / (rho - 1) * Real.exp ((rho - 1) * M) *
        (Real.exp ((rho - 1) * M) - 1)
      else 2 * (j : ℝ) * M)) ∧
    Tendsto (fanoX P X) atTop (𝓝 (if rho ≠ 1 then
      (rho + 1) / (rho - 1) * (Real.exp ((rho - 1) * M) - 1)
      else 2 * M)) ∧
    Tendsto (cvX P X) atTop (𝓝 (if rho ≠ 1 then
      Real.sqrt ((rho + 1) / ((j : ℝ) * (rho - 1)) * (1 - Real.exp (-((rho - 1) * M))))
      else Real.sqrt (2 * M / (j : ℝ)))) := by
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  have hexp : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop
      (𝓝 (Real.exp ((rho - 1) * M))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.tendsto.comp htend
  have hmX := ((tendsto_const_nhds (x := (j : ℝ))).mul hexp).congr'
    (hev.mono fun t ht ↦ (meanX_prop P X Y hrho hmu hmu_nn j ht).symm)
  by_cases hne : rho ≠ 1
  · have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = a :=
      ite_eq_left_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    have hexp_neg : Tendsto (fun t ↦ Real.exp (-((rho - 1) * cumInact mu t))) atTop
        (𝓝 (Real.exp (-((rho - 1) * M)))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg).continuousAt.tendsto.comp htend
    refine ⟨hmX,
      (((tendsto_const_nhds (x := (j : ℝ) * (rho + 1) / (rho - 1))).mul hexp).mul
        (hexp.sub (tendsto_const_nhds (x := (1 : ℝ))))).congr'
        (hev.mono fun t ht ↦ by rw [varX_prop P X Y hrho hmu hmu_nn j ht, hite]),
      ((tendsto_const_nhds (x := (rho + 1) / (rho - 1))).mul
        (hexp.sub (tendsto_const_nhds (x := (1 : ℝ))))).congr'
        (hev.mono fun t ht ↦ by rw [fanoX_prop P X Y hrho hmu hmu_nn hj ht, hite]),
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (rho + 1) / ((j : ℝ) * (rho - 1)))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_neg))).congr'
        (hev.mono fun t ht ↦ by
          dsimp only [Function.comp_def]; rw [cvX_prop P X Y hrho hmu hmu_nn hj ht, hite])⟩
  · push Not at hne
    have hite (a b : ℝ) : (if rho ≠ 1 then a else b) = b :=
      ite_eq_right_iff.mpr fun h ↦ (h hne).elim
    simp_rw [hite]
    refine ⟨hmX,
      ((tendsto_const_nhds (x := 2 * (j : ℝ))).mul htend).congr'
        (hev.mono fun t ht ↦ by rw [varX_prop P X Y hrho hmu hmu_nn j ht, hite]),
      ((tendsto_const_nhds (x := (2 : ℝ))).mul htend).congr'
        (hev.mono fun t ht ↦ by rw [fanoX_prop P X Y hrho hmu hmu_nn hj ht, hite]),
      (Real.continuous_sqrt.continuousAt.tendsto.comp
        (((tendsto_const_nhds (x := (2 : ℝ))).mul htend).div_const (j : ℝ))).congr'
        (hev.mono fun t ht ↦ by
          dsimp only [Function.comp_def]; rw [cvX_prop P X Y hrho hmu hmu_nn hj ht, hite])⟩

/-- Infinite cumulative-intensity limits of `m_X(t; j)` and `Var_X(t; j)` when `M(t) → +∞`. -/
theorem tendsto_meanX_varX_prop_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    (rho < 1 → Tendsto (meanX P X) atTop (𝓝 0) ∧ Tendsto (varX P X) atTop (𝓝 0)) ∧
    (rho = 1 → Tendsto (meanX P X) atTop (𝓝 (j : ℝ)) ∧ Tendsto (varX P X) atTop atTop) ∧
    (1 < rho → Tendsto (meanX P X) atTop atTop ∧ Tendsto (varX P X) atTop atTop) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hexp0 : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (htend.const_mul_atTop_of_neg (sub_neg.mpr hlt))
    have hm0 : Tendsto (meanX P X) atTop (𝓝 0) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := (j : ℝ))).mul hexp0).congr'
        (hev.mono fun t ht ↦ (meanX_prop P X Y hrho hmu hmu_nn j ht).symm)
    have hv0 : Tendsto (varX P X) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, sub_zero] using
        (((tendsto_const_nhds (x := (j : ℝ) * (rho + 1) / (rho - 1))).mul hexp0).mul
          (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ))))).congr'
        (hev.mono fun t ht ↦ by
          rw [varX_prop P X Y hrho hmu hmu_nn j ht, ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim])
    exact ⟨hm0, hv0⟩
  · subst heq
    exact ⟨tendsto_const_nhds.congr' (hev.mono fun t ht ↦ by
        simp [meanX_prop P X Y hrho hmu hmu_nn j ht]),
      (Tendsto.const_mul_atTop (by positivity : 0 < 2 * (j : ℝ)) htend).congr'
        (hev.mono fun t ht ↦ by
          rw [varX_prop P X Y hrho hmu hmu_nn j ht, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim])⟩
  · have hexp_top : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (sub_pos.mpr hgt) htend)
    exact ⟨(Tendsto.const_mul_atTop hj_pos hexp_top).congr'
        (hev.mono fun t ht ↦ (meanX_prop P X Y hrho hmu hmu_nn j ht).symm),
      (Tendsto.const_mul_atTop (div_pos (mul_pos hj_pos (by positivity : 0 < rho + 1))
          (sub_pos.mpr hgt)) (hexp_top.atTop_mul_atTop₀
            (hexp_top.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))))).congr'
        (hev.mono fun t ht ↦ by
          rw [varX_prop P X Y hrho hmu hmu_nn j ht, ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim]
          ring)⟩

/-- Infinite cumulative-intensity limits of `D_X(t; j)` and `σ_X(t; j)` when `M(t) → +∞`. -/
theorem tendsto_fanoX_cvX_prop_atTop (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ → Ω → ℕ) {mu : ℝ → ℝ} {rho : ℝ} (hrho : 0 < rho)
    (hmu : ContinuousOn mu (Set.Ici 0)) (hmu_nn : ∀ t ≥ 0, 0 ≤ mu t) {j : ℕ} (hj : 1 ≤ j)
    [IsTwoDimBirthDeathProcess P X Y (fun t ↦ rho * mu t) mu j]
    (htend : Tendsto (cumInact mu) atTop atTop) :
    (rho < 1 → Tendsto (fanoX P X) atTop (𝓝 ((rho + 1) / (1 - rho))) ∧
      Tendsto (cvX P X) atTop atTop) ∧
    (rho = 1 → Tendsto (fanoX P X) atTop atTop ∧ Tendsto (cvX P X) atTop atTop) ∧
    (1 < rho → Tendsto (fanoX P X) atTop atTop ∧
      Tendsto (cvX P X) atTop (𝓝 (Real.sqrt ((rho + 1) / ((j : ℝ) * (rho - 1)))))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  let hev := Filter.eventually_ge_atTop (0 : ℝ)
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · have hexp0 : Tendsto (fun t ↦ Real.exp ((rho - 1) * cumInact mu t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (htend.const_mul_atTop_of_neg (sub_neg.mpr hlt))
    have h1 : (rho + 1) / (rho - 1) * (0 - 1) = (rho + 1) / (1 - rho) := by
      have := sub_ne_zero.mpr hlt.ne; have := sub_ne_zero.mpr hlt.ne'; field_simp; ring
    have hpos_neg : Tendsto (fun t ↦ -((rho - 1) * cumInact mu t)) atTop atTop :=
      (Tendsto.const_mul_atTop (sub_pos.mpr hlt) htend).congr'
        (Filter.Eventually.of_forall fun t ↦ by ring)
    have hsub_bot : Tendsto (fun t ↦ 1 - Real.exp (-((rho - 1) * cumInact mu t))) atTop atBot :=
      Filter.tendsto_atBot.mpr fun b ↦
        (Filter.tendsto_atTop.mp (Real.tendsto_exp_atTop.comp hpos_neg) (1 - b)).mono fun _ ht ↦ by
          dsimp only [Function.comp_def] at ht; linarith
    exact ⟨(h1 ▸ tendsto_const_nhds.mul (hexp0.sub (tendsto_const_nhds (x := (1 : ℝ))))).congr'
        (hev.mono fun t ht ↦ by
          rw [fanoX_prop P X Y hrho hmu hmu_nn hj ht, ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim]),
      (Real.tendsto_sqrt_atTop.comp (hsub_bot.const_mul_atBot_of_neg
        (div_neg_of_pos_of_neg (by positivity : 0 < rho + 1)
          (mul_neg_of_pos_of_neg hj_pos (sub_neg.mpr hlt))))).congr'
        (hev.mono fun t ht ↦ by
          dsimp only [Function.comp_def]
          rw [cvX_prop P X Y hrho hmu hmu_nn hj ht, ite_eq_left_iff.mpr fun h ↦ (h hlt.ne).elim])⟩
  · subst heq
    exact ⟨(Tendsto.const_mul_atTop two_pos htend).congr' (hev.mono fun t ht ↦ by
        rw [fanoX_prop P X Y hrho hmu hmu_nn hj ht, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim]),
      (Real.tendsto_sqrt_atTop.comp ((Tendsto.const_mul_atTop (div_pos two_pos hj_pos) htend).congr'
        (Filter.Eventually.of_forall fun t ↦
          show 2 / (j : ℝ) * cumInact mu t = 2 * cumInact mu t / (j : ℝ) by ring))).congr'
        (hev.mono fun t ht ↦ by
          dsimp only [Function.comp_def]
          rw [cvX_prop P X Y hrho hmu hmu_nn hj ht, ite_eq_right_iff.mpr fun h ↦ (h rfl).elim])⟩
  · have htop : Tendsto (fun t ↦ (rho - 1) * cumInact mu t) atTop atTop :=
      Tendsto.const_mul_atTop (sub_pos.mpr hgt) htend
    have hexp_neg0 : Tendsto (fun t ↦ Real.exp (-((rho - 1) * cumInact mu t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp htop)
    have h10 : (rho + 1) / ((j : ℝ) * (rho - 1)) =
        (rho + 1) / ((j : ℝ) * (rho - 1)) * (1 - 0) := by ring
    exact ⟨(Tendsto.const_mul_atTop (div_pos (by positivity : 0 < rho + 1) (sub_pos.mpr hgt))
        ((Real.tendsto_exp_atTop.comp htop).atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr'
        (hev.mono fun t ht ↦ by
          dsimp only [Function.comp_def]
          rw [fanoX_prop P X Y hrho hmu hmu_nn hj ht, ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim]
          ring),
      h10 ▸ (Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_neg0))).congr'
        (hev.mono fun t ht ↦ by
          dsimp only [Function.comp_def]
          rw [cvX_prop P X Y hrho hmu hmu_nn hj ht, ite_eq_left_iff.mpr fun h ↦ (h hgt.ne').elim])⟩

end SpreaderMoments

end Papers.arxiv_2405_06123
