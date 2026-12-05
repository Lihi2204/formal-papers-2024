module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niclas Göring, Florian Hess, Manuel
   Brenner, Zahra Monfared, Daniel Durstewitz, "Out-of-Domain Generalization in Dynamical
   Systems Reconstruction", arXiv:2402.18377 (v1), https://arxiv.org/abs/2402.18377v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18377.Basics
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Why OODG Fails: Risk, SGD Implicit Bias, Minima Volume, and Benchmark Vector Fields

This module formalizes four components of Göring, Hess, Brenner, Monfared, and Durstewitz
(*Out-of-Domain Generalization in Dynamical Systems Reconstruction*, `arXiv:2402.18377v1`):
- **Statistical and DSR empirical risk** (`empiricalRisk`, `dsrEmpiricalRisk`,
  `expectedTestRisk`, `oodgGap`): Sec. 3.1 and Appx. C.1.
- **SGD learnability distribution & implicit bias** (`sgdLearnabilityDistribution`,
  `sgdWeightedLearnabilityDistribution`): Sec. 4.3 and Appx. D.5.
- **Sharpness of minima volume lower bound** (`minimaBallVolumeLog`,
  `minimaVolumeLogEstimate`, `minimaEmpiricalVolumeLogEstimate`): Appx. D.7.
- **Ground-truth benchmark vector fields & invariant curves** (`duffingVF`, `lorenzLikeVF`,
  `polyCycleVF`, `trigPolyCycleVF`, `trigPolyCycleH`): Appx. D.1–D.3.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_18377

section StatisticalOODGRisk

/-- Empirical risk $R^E_{\mathrm{emp}}(\hat{f}) = \frac{1}{|E|}\sum_{e\in E}\frac{1}{n_e}
\sum_{i=1}^{n_e}\ell(\hat{f}(\bm{x}_i^e),\bm{y}_i^e)$. -/
def empiricalRisk {ι X Y : Type*} (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) : ℝ :=
  (E.card : ℝ)⁻¹ * ∑ e ∈ E, (n e : ℝ)⁻¹ * ∑ i : Fin (n e), loss (fHat (x e i)) (y e i)

/-- Definitional equality for `empiricalRisk`. -/
lemma empiricalRisk_def {ι X Y : Type*} (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) :
    empiricalRisk E n x y fHat loss = (E.card : ℝ)⁻¹ *
      ∑ e ∈ E, (n e : ℝ)⁻¹ * ∑ i : Fin (n e), loss (fHat (x e i)) (y e i) := (rfl)

/-- Nonnegativity of `empiricalRisk` for nonnegative loss values. -/
theorem empiricalRisk_nonneg {ι X Y : Type*} (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ)
    (hloss : ∀ e ∈ E, ∀ i : Fin (n e), 0 ≤ loss (fHat (x e i)) (y e i)) :
    0 ≤ empiricalRisk E n x y fHat loss := by
  rw [empiricalRisk_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun e he ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ hloss e he i))

/-- Pointwise loss bound `≤ C` on nonempty `E` with positive counts `n e > 0` bounds
`empiricalRisk` by `C`. -/
theorem empiricalRisk_le_of_forall_le {ι X Y : Type*} (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) (C : ℝ) (hE : E.Nonempty) (hn : ∀ e ∈ E, 0 < n e)
    (hbound : ∀ e ∈ E, ∀ i : Fin (n e), loss (fHat (x e i)) (y e i) ≤ C) :
    empiricalRisk E n x y fHat loss ≤ C := by
  rw [empiricalRisk_def]
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
  have hsum : ∀ e ∈ E, (n e : ℝ)⁻¹ * ∑ i : Fin (n e), loss (fHat (x e i)) (y e i) ≤ C := by
    intro e he
    have hn_pos : (0 : ℝ) < n e := Nat.cast_pos.mpr (hn e he)
    have hinner : ∑ i : Fin (n e), loss (fHat (x e i)) (y e i) ≤ (n e : ℝ) * C :=
      (Finset.sum_le_sum fun i _ ↦ hbound e he i).trans_eq (by simp)
    calc (n e : ℝ)⁻¹ * ∑ i : Fin (n e), loss (fHat (x e i)) (y e i)
        ≤ (n e : ℝ)⁻¹ * ((n e : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hn_pos.le)
      _ = C := by field_simp [hn_pos.ne']
  have houter : ∑ e ∈ E, (n e : ℝ)⁻¹ * ∑ i : Fin (n e), loss (fHat (x e i)) (y e i) ≤
      (E.card : ℝ) * C := (Finset.sum_le_sum hsum).trans_eq (by simp)
  calc (E.card : ℝ)⁻¹ * ∑ e ∈ E, (n e : ℝ)⁻¹ * ∑ i : Fin (n e), loss (fHat (x e i)) (y e i)
      ≤ (E.card : ℝ)⁻¹ * ((E.card : ℝ) * C) :=
        mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hE_pos.le)
    _ = C := by field_simp [hE_pos.ne']

/-- DSR empirical risk $R^E_{\mathrm{emp}}(\Phi_R) = \frac{1}{|E|}\sum_{e\in E}\frac{1}{T_e}
\sum_{t=1}^{T_e}\ell(\Phi_R(t,\bm{x}_0^e),\bm{x}_t^e)$. -/
def dsrEmpiricalRisk {ι State : Type*} [TopologicalSpace State] (ΦR : Flow ℝ State)
    (E : Finset ι) (T : ι → ℕ) (x : (e : ι) → Fin (T e + 1) → State)
    (loss : State → State → ℝ) : ℝ :=
  (E.card : ℝ)⁻¹ * ∑ e ∈ E, (T e : ℝ)⁻¹ *
    ∑ t : Fin (T e), loss (ΦR (((t : ℕ) + 1 : ℕ) : ℝ) (x e 0)) (x e t.succ)

/-- Definitional equality for `dsrEmpiricalRisk`. -/
lemma dsrEmpiricalRisk_def {ι State : Type*} [TopologicalSpace State] (ΦR : Flow ℝ State)
    (E : Finset ι) (T : ι → ℕ) (x : (e : ι) → Fin (T e + 1) → State)
    (loss : State → State → ℝ) :
    dsrEmpiricalRisk ΦR E T x loss = (E.card : ℝ)⁻¹ * ∑ e ∈ E, (T e : ℝ)⁻¹ *
      ∑ t : Fin (T e), loss (ΦR (((t : ℕ) + 1 : ℕ) : ℝ) (x e 0)) (x e t.succ) := (rfl)

/-- `dsrEmpiricalRisk` is a specialization of `empiricalRisk` to `(t, x₀)` pairs. -/
theorem dsrEmpiricalRisk_eq_empiricalRisk {ι State : Type*} [TopologicalSpace State]
    (ΦR : Flow ℝ State) (E : Finset ι) (T : ι → ℕ) (x : (e : ι) → Fin (T e + 1) → State)
    (loss : State → State → ℝ) :
    dsrEmpiricalRisk ΦR E T x loss =
      empiricalRisk E T (fun e t ↦ ((((t : ℕ) + 1 : ℕ) : ℝ), x e 0))
        (fun e t ↦ x e t.succ) (fun p ↦ ΦR p.1 p.2) loss := (rfl)

/-- Nonnegativity of `dsrEmpiricalRisk` for nonnegative loss values. -/
theorem dsrEmpiricalRisk_nonneg {ι State : Type*} [TopologicalSpace State] (ΦR : Flow ℝ State)
    (E : Finset ι) (T : ι → ℕ) (x : (e : ι) → Fin (T e + 1) → State)
    (loss : State → State → ℝ) (hloss : ∀ s₁ s₂ : State, 0 ≤ loss s₁ s₂) :
    0 ≤ dsrEmpiricalRisk ΦR E T x loss := by
  rw [dsrEmpiricalRisk_eq_empiricalRisk]
  exact empiricalRisk_nonneg E T _ _ _ loss fun _ _ _ ↦ hloss _ _

/-- Exact trajectory agreement implies zero `dsrEmpiricalRisk`. -/
theorem dsrEmpiricalRisk_zero_of_exact {ι State : Type*} [TopologicalSpace State]
    (ΦR : Flow ℝ State) (E : Finset ι) (T : ι → ℕ) (x : (e : ι) → Fin (T e + 1) → State)
    (loss : State → State → ℝ) (hdiag : ∀ s : State, loss s s = 0)
    (hexact : ∀ e ∈ E, ∀ t : Fin (T e), ΦR (((t : ℕ) + 1 : ℕ) : ℝ) (x e 0) = x e t.succ) :
    dsrEmpiricalRisk ΦR E T x loss = 0 := by
  rw [dsrEmpiricalRisk_def]
  have hsum : ∀ e ∈ E, ∑ t : Fin (T e),
      loss (ΦR (((t : ℕ) + 1 : ℕ) : ℝ) (x e 0)) (x e t.succ) = 0 := fun e he ↦
    Finset.sum_eq_zero fun t _ ↦ by rw [hexact e he t, hdiag]
  rw [Finset.sum_eq_zero fun e he ↦ by rw [hsum e he, mul_zero], mul_zero]

/-- Expected test risk $R^{e_{\mathrm{test}}}(\hat{f}) =
\int \ell(\hat{f}(\bm{x}),\bm{y})\,d\mu_{\mathrm{test}}$. -/
def expectedTestRisk {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test : Measure (X × Y)) (fHat : X → Y) (loss : Y → Y → ℝ) : ℝ :=
  ∫ z : X × Y, loss (fHat z.1) z.2 ∂μ_test

/-- Definitional equality for `expectedTestRisk`. -/
lemma expectedTestRisk_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test : Measure (X × Y)) (fHat : X → Y) (loss : Y → Y → ℝ) :
    expectedTestRisk μ_test fHat loss = ∫ z : X × Y, loss (fHat z.1) z.2 ∂μ_test := (rfl)

/-- Nonnegativity of `expectedTestRisk` for nonnegative loss values. -/
theorem expectedTestRisk_nonneg {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test : Measure (X × Y)) (fHat : X → Y) (loss : Y → Y → ℝ)
    (hloss : ∀ y₁ y₂ : Y, 0 ≤ loss y₁ y₂) :
    0 ≤ expectedTestRisk μ_test fHat loss :=
  integral_nonneg fun z ↦ hloss (fHat z.1) z.2

/-- Out-of-domain generalization gap
$|R^{e_{\mathrm{test}}}(\hat{f}) - R^E_{\mathrm{emp}}(\hat{f})|$. -/
def oodgGap {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test : Measure (X × Y)) (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) : ℝ :=
  |expectedTestRisk μ_test fHat loss - empiricalRisk E n x y fHat loss|

/-- Definitional equality for `oodgGap`. -/
lemma oodgGap_def {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test : Measure (X × Y)) (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) :
    oodgGap μ_test E n x y fHat loss =
      |expectedTestRisk μ_test fHat loss - empiricalRisk E n x y fHat loss| := (rfl)

/-- Nonnegativity of `oodgGap`. -/
theorem oodgGap_nonneg {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test : Measure (X × Y)) (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) :
    0 ≤ oodgGap μ_test E n x y fHat loss := abs_nonneg _

/-- Triangle inequality decomposing `oodgGap` via an intermediate distribution `μ_train`. -/
theorem oodgGap_triangle {ι X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ_test μ_train : Measure (X × Y)) (E : Finset ι) (n : ι → ℕ)
    (x : (e : ι) → Fin (n e) → X) (y : (e : ι) → Fin (n e) → Y)
    (fHat : X → Y) (loss : Y → Y → ℝ) :
    oodgGap μ_test E n x y fHat loss ≤
      |expectedTestRisk μ_test fHat loss - expectedTestRisk μ_train fHat loss| +
        oodgGap μ_train E n x y fHat loss := by
  rw [oodgGap_def, oodgGap_def]; exact abs_sub_le _ _ _

end StatisticalOODGRisk

section SGDLearnabilityAndImplicitBias

/-- SGD learnability distribution $p_{\mathrm{SGD}}(\varepsilon_{\mathrm{gen}} \mid \mathcal{D})
= \int_{\Theta}\int_{\Theta}\mathbbm{1}[\mathcal{E}_{\mathrm{gen}}(\Phi_{\theta_f}) =
\varepsilon_{\mathrm{gen}}]\,p_{\mathrm{opt}}(\theta_f\mid\theta_i)\,p_{\mathrm{ini}}(\theta_i)\,
d\theta_f\,d\theta_i$ (Sec. 4.3, Eq. (16), ; Appx. D.5, ). -/
def sgdLearnabilityDistribution {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ : Set (EuclideanSpace ℝ (Fin P)))
    (pOpt : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (pIni : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ) : ℝ := by
  classical
  exact ∫ θi in Θ, ∫ θf in Θ,
    (if err (Φ θf) = ε_gen then (1 : ℝ) else 0) * pOpt θf θi * pIni θi

/-- Definitional equality for `sgdLearnabilityDistribution`. -/
lemma sgdLearnabilityDistribution_def {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ : Set (EuclideanSpace ℝ (Fin P)))
    (pOpt : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (pIni : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ) :
    sgdLearnabilityDistribution Φ Θ pOpt pIni err ε_gen = by
      classical
      exact ∫ θi in Θ, ∫ θf in Θ,
        (if err (Φ θf) = ε_gen then (1 : ℝ) else 0) * pOpt θf θi * pIni θi := (rfl)

/-- Nonnegativity of `sgdLearnabilityDistribution` for nonnegative densities on measurable `Θ`. -/
theorem sgdLearnabilityDistribution_nonneg {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ : Set (EuclideanSpace ℝ (Fin P)))
    (pOpt : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (pIni : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ)
    (hΘ : MeasurableSet Θ) (hpOpt : ∀ θf ∈ Θ, ∀ θi ∈ Θ, 0 ≤ pOpt θf θi)
    (hpIni : ∀ θi ∈ Θ, 0 ≤ pIni θi) :
    0 ≤ sgdLearnabilityDistribution Φ Θ pOpt pIni err ε_gen := by
  classical
  rw [sgdLearnabilityDistribution_def]
  refine setIntegral_nonneg hΘ fun θi hθi ↦ setIntegral_nonneg hΘ fun θf hθf ↦ ?_
  refine mul_nonneg (mul_nonneg ?_ (hpOpt θf hθf θi hθi)) (hpIni θi hθi)
  split_ifs <;> norm_num

/-- Implicit-bias weighted SGD learnability distribution $\frac{1}{\mathrm{vol}(\Theta_0)}
\int_{\Theta_0}\mathbbm{1}[\mathcal{E}_{\mathrm{gen}}(\Phi_\theta) = \varepsilon_{\mathrm{gen}}]
\cdot p_{\mathrm{bias}}(\theta)\,d\theta$ (Appx. D.5, ). -/
def sgdWeightedLearnabilityDistribution {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (pBias : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ) : ℝ := by
  classical
  exact (volume.real Θ₀)⁻¹ *
    ∫ θ in Θ₀, (if err (Φ θ) = ε_gen then (1 : ℝ) else 0) * pBias θ

/-- Definitional equality for `sgdWeightedLearnabilityDistribution`. -/
lemma sgdWeightedLearnabilityDistribution_def {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (pBias : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ) :
    sgdWeightedLearnabilityDistribution Φ Θ₀ pBias err ε_gen = by
      classical
      exact (volume.real Θ₀)⁻¹ *
        ∫ θ in Θ₀, (if err (Φ θ) = ε_gen then (1 : ℝ) else 0) * pBias θ := (rfl)

/-- Nonnegativity of `sgdWeightedLearnabilityDistribution` for nonnegative `pBias`. -/
theorem sgdWeightedLearnabilityDistribution_nonneg {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (pBias : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ)
    (hΘ₀ : MeasurableSet Θ₀) (hpBias : ∀ θ ∈ Θ₀, 0 ≤ pBias θ) :
    0 ≤ sgdWeightedLearnabilityDistribution Φ Θ₀ pBias err ε_gen := by
  classical
  rw [sgdWeightedLearnabilityDistribution_def]
  refine mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (setIntegral_nonneg hΘ₀ fun θ hθ ↦ ?_)
  refine mul_nonneg ?_ (hpBias θ hθ)
  split_ifs <;> norm_num

/-- When $p_{\mathrm{bias}} \equiv 1$ on $\Theta_0$, `sgdWeightedLearnabilityDistribution` equals
`learnabilityDistribution`. -/
theorem sgdWeightedLearnabilityDistribution_one_eq_learnabilityDistribution
    {E : Type*} [NormedAddCommGroup E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (pBias : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ)
    (hΘ₀ : MeasurableSet Θ₀) (hpBias : ∀ θ ∈ Θ₀, pBias θ = 1) :
    sgdWeightedLearnabilityDistribution Φ Θ₀ pBias err ε_gen =
      learnabilityDistribution Φ Θ₀ err ε_gen := by
  classical
  rw [sgdWeightedLearnabilityDistribution_def, learnabilityDistribution_def]
  congr 1
  exact setIntegral_congr_fun hΘ₀ fun θ hθ ↦ by rw [hpBias θ hθ, mul_one]

/-- When the marginal final parameter density $\int_\Theta p_{\mathrm{opt}}(\theta_f \mid \theta_i)
\,p_{\mathrm{ini}}(\theta_i)\,d\theta_i$ equals $\mathrm{vol}(\Theta_0)^{-1}
p_{\mathrm{bias}}(\theta_f)\mathbf{1}_{\Theta_0}(\theta_f)$, `sgdLearnabilityDistribution` equals
`sgdWeightedLearnabilityDistribution` (Appx. D.5, ). -/
theorem sgdLearnabilityDistribution_eq_weighted {E : Type*} [TopologicalSpace E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (pOpt : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (pIni pBias : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ)
    (hΘ_meas : MeasurableSet Θ) (hΘ₀_sub : Θ₀ ⊆ Θ) (hΘ₀_meas : MeasurableSet Θ₀)
    (hlevel_meas : MeasurableSet {θ : EuclideanSpace ℝ (Fin P) | err (Φ θ) = ε_gen})
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P) ↦
      pOpt p.2 p.1 * pIni p.1) ((volume.restrict Θ).prod (volume.restrict Θ)))
    (hmarg : ∀ θf ∈ Θ, (∫ θi in Θ, pOpt θf θi * pIni θi) =
      Θ₀.indicator (fun θ ↦ (volume.real Θ₀)⁻¹ * pBias θ) θf) :
    sgdLearnabilityDistribution Φ Θ pOpt pIni err ε_gen =
      sgdWeightedLearnabilityDistribution Φ Θ₀ pBias err ε_gen := by
  classical
  let ind : EuclideanSpace ℝ (Fin P) → ℝ := fun θ ↦ if err (Φ θ) = ε_gen then 1 else 0
  have hind_meas : Measurable (fun p : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P) ↦
      ind p.2) := by
    change Measurable (fun p : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P) ↦
      {θ | err (Φ θ) = ε_gen}.indicator (fun _ ↦ (1 : ℝ)) p.2)
    exact (measurable_const.indicator hlevel_meas).comp measurable_snd
  have hbdd : ∀ᵐ p ∂((volume.restrict Θ).prod (volume.restrict Θ)), ‖ind p.2‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun p ↦ by dsimp only [ind]; split_ifs <;> norm_num
  have hint_prod : Integrable (Function.uncurry fun θi θf ↦
      ind θf * (pOpt θf θi * pIni θi)) ((volume.restrict Θ).prod (volume.restrict Θ)) :=
    hint.bdd_mul hind_meas.aestronglyMeasurable hbdd
  have hswap : (∫ θi in Θ, ∫ θf in Θ, ind θf * pOpt θf θi * pIni θi) =
      ∫ θf in Θ, ∫ θi in Θ, ind θf * (pOpt θf θi * pIni θi) := by
    simpa only [mul_assoc] using integral_integral_swap hint_prod
  rw [sgdLearnabilityDistribution_def, sgdWeightedLearnabilityDistribution_def]
  change (∫ θi in Θ, ∫ θf in Θ, ind θf * pOpt θf θi * pIni θi) =
    (volume.real Θ₀)⁻¹ * ∫ θ in Θ₀, ind θ * pBias θ
  rw [hswap, integral_congr_ae (Eventually.of_forall fun θf ↦ integral_const_mul (ind θf) _)]
  have hcongr : ∀ᵐ θf ∂(volume.restrict Θ),
      ind θf * (∫ θi in Θ, pOpt θf θi * pIni θi) =
        Θ₀.indicator (fun θ ↦ (volume.real Θ₀)⁻¹ * (ind θ * pBias θ)) θf := by
    refine (ae_restrict_iff' hΘ_meas).mpr (Eventually.of_forall fun θf hθf ↦ ?_)
    rw [hmarg θf hθf]
    by_cases hmem : θf ∈ Θ₀
    · simp only [Set.indicator_of_mem hmem]; ring
    · simp only [Set.indicator_of_notMem hmem, mul_zero]
  rw [integral_congr_ae hcongr, integral_indicator hΘ₀_meas,
    Measure.restrict_restrict hΘ₀_meas, Set.inter_eq_left.mpr hΘ₀_sub, integral_const_mul]

/-- Unbiased alignment with `learnabilityDistribution` when $p_{\mathrm{bias}} \equiv 1$. -/
theorem sgdLearnabilityDistribution_eq_learnabilityDistribution
    {E : Type*} [NormedAddCommGroup E] {P : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → Flow ℝ E) (Θ Θ₀ : Set (EuclideanSpace ℝ (Fin P)))
    (pOpt : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) → ℝ)
    (pIni pBias : EuclideanSpace ℝ (Fin P) → ℝ) (err : Flow ℝ E → ℝ) (ε_gen : ℝ)
    (hΘ_meas : MeasurableSet Θ) (hΘ₀_sub : Θ₀ ⊆ Θ) (hΘ₀_meas : MeasurableSet Θ₀)
    (hlevel_meas : MeasurableSet {θ : EuclideanSpace ℝ (Fin P) | err (Φ θ) = ε_gen})
    (hint : Integrable (fun p : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P) ↦
      pOpt p.2 p.1 * pIni p.1) ((volume.restrict Θ).prod (volume.restrict Θ)))
    (hmarg : ∀ θf ∈ Θ, (∫ θi in Θ, pOpt θf θi * pIni θi) =
      Θ₀.indicator (fun θ ↦ (volume.real Θ₀)⁻¹ * pBias θ) θf)
    (hpBias : ∀ θ ∈ Θ₀, pBias θ = 1) :
    sgdLearnabilityDistribution Φ Θ pOpt pIni err ε_gen =
      learnabilityDistribution Φ Θ₀ err ε_gen :=
  (sgdLearnabilityDistribution_eq_weighted Φ Θ Θ₀ pOpt pIni pBias err ε_gen hΘ_meas hΘ₀_sub
    hΘ₀_meas hlevel_meas hint hmarg).trans
    (sgdWeightedLearnabilityDistribution_one_eq_learnabilityDistribution Φ Θ₀ pBias err ε_gen
      hΘ₀_meas hpBias)

end SGDLearnabilityAndImplicitBias

section MinimaVolumeJensenBound

/-- Logarithmic ball-expectation volume $\frac{d}{2}\log\pi - \log\Gamma(\frac{d}{2}+1) +
\log\int r(\omega)^d\,d\mu(\omega)$ (Appx. D.7, ). -/
def minimaBallVolumeLog {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ)
    (r : Ω → ℝ) : ℝ :=
  (d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) +
    Real.log (∫ ω, r ω ^ d ∂μ)

/-- Definitional equality for `minimaBallVolumeLog`. -/
lemma minimaBallVolumeLog_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ)
    (r : Ω → ℝ) :
    minimaBallVolumeLog μ d r = (d : ℝ) / 2 * Real.log Real.pi -
      Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) + Real.log (∫ ω, r ω ^ d ∂μ) := (rfl)

/-- Jensen lower-bound estimate $\frac{d}{2}\log\pi - \log\Gamma(\frac{d}{2}+1) +
\int d \log r(\omega)\,d\mu(\omega)$ (Appx. D.7, ). -/
def minimaVolumeLogEstimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ)
    (r : Ω → ℝ) : ℝ :=
  (d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) +
    ∫ ω, (d : ℝ) * Real.log (r ω) ∂μ

/-- Definitional equality for `minimaVolumeLogEstimate`. -/
lemma minimaVolumeLogEstimate_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (d : ℕ)
    (r : Ω → ℝ) :
    minimaVolumeLogEstimate μ d r = (d : ℝ) / 2 * Real.log Real.pi -
      Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) + ∫ ω, (d : ℝ) * Real.log (r ω) ∂μ := (rfl)

/-- Empirical finite-sample logarithmic volume estimate $\frac{d}{2}\log\pi -
\log\Gamma(\frac{d}{2}+1) + \frac{d}{N}\sum_{i=1}^N\log r_i$ (Appx. D.7,
). -/
def minimaEmpiricalVolumeLogEstimate (d : ℕ) {N : ℕ} (r : Fin N → ℝ) : ℝ :=
  (d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) +
    (d : ℝ) / (N : ℝ) * ∑ i : Fin N, Real.log (r i)

/-- Definitional equality for `minimaEmpiricalVolumeLogEstimate`. -/
lemma minimaEmpiricalVolumeLogEstimate_def (d : ℕ) {N : ℕ} (r : Fin N → ℝ) :
    minimaEmpiricalVolumeLogEstimate d r = (d : ℝ) / 2 * Real.log Real.pi -
      Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) +
      (d : ℝ) / (N : ℝ) * ∑ i : Fin N, Real.log (r i) := (rfl)

/-- Exact Euclidean ball-volume identity for `minimaBallVolumeLog` when $1 \le d$. -/
theorem minimaBallVolumeLog_eq_log_ball_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (hd : 1 ≤ d) (r : Ω → ℝ)
    (hr_pos : ∀ ω, 0 < r ω) (hrd_int : Integrable (fun ω ↦ r ω ^ d) μ) :
    minimaBallVolumeLog μ d r =
      Real.log (∫ ω, volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r ω)) ∂μ) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let c : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hc_pos : 0 < c :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d) (Real.Gamma_pos_of_pos (by positivity))
  have hvol : ∀ ω, volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r ω)) =
      r ω ^ d * c := fun ω ↦ by
    rw [Measure.real_def, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (hr_pos ω).le,
      ENNReal.toReal_ofReal hc_pos.le]
  have hint_pos : 0 < ∫ ω, r ω ^ d ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun ω ↦ r ω ^ d) = Set.univ := by
        ext ω; simp [(pow_pos (hr_pos ω) d).ne']
      rw [hsupp]; simp
    · exact Eventually.of_forall fun ω ↦ (pow_pos (hr_pos ω) d).le
    · exact hrd_int
  have hlog_c : Real.log c =
      (d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) := by
    have hgamma_pos : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.log_div (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d).ne' hgamma_pos.ne',
      Real.log_pow, Real.log_sqrt Real.pi_pos.le]
    ring
  rw [minimaBallVolumeLog_def]
  calc (d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) +
        Real.log (∫ ω, r ω ^ d ∂μ)
      = Real.log (∫ ω, r ω ^ d ∂μ) + Real.log c := by rw [← hlog_c]; ring
    _ = Real.log ((∫ ω, r ω ^ d ∂μ) * c) := (Real.log_mul hint_pos.ne' hc_pos.ne').symm
    _ = Real.log (∫ ω, r ω ^ d * c ∂μ) := by rw [integral_mul_const]
    _ = Real.log (∫ ω, volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r ω)) ∂μ) := by
        simp_rw [hvol]

/-- Jensen lower bound for minima logarithmic volume (Appx. D.7, ). -/
theorem minimaVolumeLogEstimate_le_minimaBallVolumeLog {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d : ℕ) (r : Ω → ℝ)
    (hr_pos : ∀ ω, 0 < r ω) (hrd_int : Integrable (fun ω ↦ r ω ^ d) μ)
    (hrlog_int : Integrable (fun ω ↦ Real.log (r ω)) μ) :
    minimaVolumeLogEstimate μ d r ≤ minimaBallVolumeLog μ d r := by
  have hlog_pow : ∀ ω, (d : ℝ) * Real.log (r ω) = Real.log (r ω ^ d) := fun ω ↦ by
    rw [Real.log_pow]
  have hlog_int : Integrable (fun ω ↦ Real.log (r ω ^ d)) μ :=
    (hrlog_int.const_mul (d : ℝ)).congr (Eventually.of_forall hlog_pow)
  have hmem : ∀ᵐ ω ∂μ, r ω ^ d ∈ Set.Ioi (0 : ℝ) :=
    Eventually.of_forall fun ω ↦ pow_pos (hr_pos ω) d
  have hjensen := PaperLib.ConcaveOn.le_map_integral_real
    strictConcaveOn_log_Ioi.concaveOn hmem hrd_int hlog_int
  rw [minimaVolumeLogEstimate_def, minimaBallVolumeLog_def]
  simp_rw [hlog_pow]
  linarith

/-- Finite-sample Jensen inequality for `minimaEmpiricalVolumeLogEstimate`
(Appx. D.7, ). -/
theorem minimaEmpiricalVolumeLogEstimate_le_ballVolumeLog (d : ℕ) {N : ℕ} (hN : 0 < N)
    (r : Fin N → ℝ) (hr_pos : ∀ i : Fin N, 0 < r i) :
    minimaEmpiricalVolumeLogEstimate d r ≤
      (d : ℝ) / 2 * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1)) +
        Real.log ((N : ℝ)⁻¹ * ∑ i : Fin N, r i ^ d) := by
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin N)), w i = 1 := by
    simp [w, Nat.cast_ne_zero.mpr hN.ne']
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin N)), r i ^ d ∈ Set.Ioi (0 : ℝ) :=
    fun i _ ↦ pow_pos (hr_pos i) d
  have hj := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw0 hw1 hmem
  have hsum_eq : ∑ i : Fin N, w i • Real.log (r i ^ d) =
      (d : ℝ) / (N : ℝ) * ∑ i : Fin N, Real.log (r i) := by
    simp only [w, smul_eq_mul, Real.log_pow, ← Finset.mul_sum]; ring
  have havg_eq : ∑ i : Fin N, w i • (r i ^ d) = (N : ℝ)⁻¹ * ∑ i : Fin N, r i ^ d := by
    simp [w, smul_eq_mul, Finset.mul_sum]
  rw [hsum_eq, havg_eq] at hj
  rw [minimaEmpiricalVolumeLogEstimate_def]
  linarith

end MinimaVolumeJensenBound

section BenchmarkVectorFields

private lemma hasDerivAt_euclideanSpace_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt γ v t ↔ ∀ i : Fin n, HasDerivAt (fun s ↦ γ s i) (v i) t := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
  constructor
  · intro h i; exact (hasDerivAt_pi.mp (e.symm.hasFDerivAt.comp_hasDerivAt t h)) i
  · intro h
    have h2 := e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h)
    have heq : (⇑e ∘ fun s i ↦ γ s i) = γ := funext fun _ ↦ rfl
    rwa [heq] at h2

/-- Unforced Duffing vector field:
$\dot{x} = y$, $\dot{y} = ay - x(b + cx^2)$. -/
def duffingVF (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 1, a * p 1 - p 0 * (b + c * p 0 ^ 2)]

/-- Definitional equality for `duffingVF`. -/
lemma duffingVF_def (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVF a b c p =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p 1, a * p 1 - p 0 * (b + c * p 0 ^ 2)] := (rfl)

/-- Coordinate evaluation of `duffingVF`. -/
@[simp, grind =]
lemma duffingVF_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    duffingVF a b c p i = ![p 1, a * p 1 - p 0 * (b + c * p 0 ^ 2)] i := (rfl)

/-- Complete characterization of equilibria of `duffingVF` in the bistable regime $b < 0 < c$. -/
theorem duffingVF_eq_zero_iff_bistable (a : ℝ) {b c : ℝ} (hb : b < 0) (hc : 0 < c)
    (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVF a b c p = 0 ↔
      (p 0 = 0 ∧ p 1 = 0) ∨ (p 0 = Real.sqrt (-b / c) ∧ p 1 = 0) ∨
        (p 0 = -Real.sqrt (-b / c) ∧ p 1 = 0) := by
  have hbc : 0 < -b / c := div_pos (neg_pos.mpr hb) hc
  constructor
  · intro hp
    have h0 : p 1 = 0 := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hp
    have h1 : a * p 1 - p 0 * (b + c * p 0 ^ 2) = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hp
    rw [h0, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h1
    rcases h1 with hx0 | hsq
    · exact Or.inl ⟨hx0, h0⟩
    · have hsq_eq : p 0 ^ 2 = (Real.sqrt (-b / c)) ^ 2 := by
        rw [Real.sq_sqrt hbc.le]; field_simp [hc.ne']; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
      · exact Or.inr (Or.inl ⟨hpos, h0⟩)
      · exact Or.inr (Or.inr ⟨hneg, h0⟩)
  · intro h
    ext i
    fin_cases i
    · rcases h with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ <;> simp [hy]
    · change a * p 1 - p 0 * (b + c * p 0 ^ 2) = 0
      rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simp [hx, hy]
      · rw [hx, hy, Real.sq_sqrt hbc.le]; field_simp [hc.ne']; ring
      · rw [hx, hy, neg_sq, Real.sq_sqrt hbc.le]; field_simp [hc.ne']; ring

/-- Benchmark Duffing equilibria at $(a, b, c) = (-1/2, -1, 1/10)$. -/
theorem duffingVF_benchmark_eq_zero_iff (p : EuclideanSpace ℝ (Fin 2)) :
    duffingVF (-1 / 2) (-1) (1 / 10) p = 0 ↔
      (p 0 = 0 ∧ p 1 = 0) ∨ (p 0 = Real.sqrt 10 ∧ p 1 = 0) ∨
        (p 0 = -Real.sqrt 10 ∧ p 1 = 0) := by
  have h := duffingVF_eq_zero_iff_bistable (-1 / 2) (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1 / 10) p
  have h10 : -(-1 : ℝ) / (1 / 10 : ℝ) = 10 := by norm_num
  simpa [h10] using h

/-- Pairwise distinctness of the three Duffing equilibrium x-coordinates. -/
theorem duffingVF_benchmark_equilibria_distinct :
    (0 : ℝ) ≠ Real.sqrt 10 ∧ (0 : ℝ) ≠ -Real.sqrt 10 ∧ Real.sqrt 10 ≠ -Real.sqrt 10 := by
  have hs : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  exact ⟨hs.ne, (neg_lt_zero.mpr hs).ne', by linarith⟩

/-- Multistable Lorenz-like vector field (, Lü et al., 2004). -/
def lorenzLikeVF (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![-(a * b / (a + b)) * p 0 - p 1 * p 2 + c, a * p 1 + p 0 * p 2, b * p 2 + p 0 * p 1]

/-- Definitional equality for `lorenzLikeVF`. -/
lemma lorenzLikeVF_def (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLikeVF a b c p = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![-(a * b / (a + b)) * p 0 - p 1 * p 2 + c,
        a * p 1 + p 0 * p 2, b * p 2 + p 0 * p 1] := (rfl)

/-- Coordinate evaluation of `lorenzLikeVF`. -/
@[simp, grind =]
lemma lorenzLikeVF_apply (a b c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    lorenzLikeVF a b c p i = ![-(a * b / (a + b)) * p 0 - p 1 * p 2 + c,
      a * p 1 + p 0 * p 2, b * p 2 + p 0 * p 1] i := (rfl)

/-- Complete equilibrium classification of `lorenzLikeVF` at $(a, b, c) = (-10, -4, 18.1)$:
precisely $(-6.335, 0, 0)$ and the two symmetric equilibria $(\sqrt{40}, \pm y^*, \pm z^*)$. -/
theorem lorenzLikeVF_benchmark_eq_zero_iff (p : EuclideanSpace ℝ (Fin 3)) :
    lorenzLikeVF (-10) (-4) (181 / 10) p = 0 ↔
      (p 0 = -(1267 / 200) ∧ p 1 = 0 ∧ p 2 = 0) ∨
        (p 0 = Real.sqrt 40 ∧ p 1 = Real.sqrt (80 / 7 + (724 / 10) / Real.sqrt 40) ∧
          p 2 = (Real.sqrt 40 / 4) * Real.sqrt (80 / 7 + (724 / 10) / Real.sqrt 40)) ∨
        (p 0 = Real.sqrt 40 ∧ p 1 = -Real.sqrt (80 / 7 + (724 / 10) / Real.sqrt 40) ∧
          p 2 = -(Real.sqrt 40 / 4) * Real.sqrt (80 / 7 + (724 / 10) / Real.sqrt 40)) := by
  let yStar : ℝ := Real.sqrt (80 / 7 + (724 / 10) / Real.sqrt 40)
  have hyStar_sq : yStar ^ 2 = 80 / 7 + (724 / 10) / Real.sqrt 40 := Real.sq_sqrt (by positivity)
  have hsq40 : Real.sqrt 40 ^ 2 = 40 := Real.sq_sqrt (by norm_num)
  have hs40_pos : 0 < Real.sqrt 40 := Real.sqrt_pos.mpr (by norm_num)
  have h40_div : Real.sqrt 40 * (Real.sqrt 40 / 4) = 10 := by
    calc Real.sqrt 40 * (Real.sqrt 40 / 4) = Real.sqrt 40 ^ 2 / 4 := by ring
      _ = 10 := by rw [hsq40]; norm_num
  constructor
  · intro hp
    have hx : (20 / 7 : ℝ) * p 0 - p 1 * p 2 + 181 / 10 = 0 := by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) hp
      simp only [lorenzLikeVF_apply, Matrix.cons_val_zero, PiLp.zero_apply] at h0; linarith
    have hy : -10 * p 1 + p 0 * p 2 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 1) hp
    have hz : -4 * p 2 + p 0 * p 1 = 0 := by
      simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) hp
    have hz_eq : p 2 = (p 0 * p 1) / 4 := by linarith
    rw [hz_eq] at hy hx
    have hfac : p 1 * (p 0 ^ 2 - 40) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hy0 | hsq
    · rw [hy0] at hx; exact Or.inl ⟨by linarith, hy0, by rw [hz_eq, hy0, mul_zero, zero_div]⟩
    · have hp0_sq : p 0 ^ 2 = Real.sqrt 40 ^ 2 := by rw [hsq40]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp0_sq with hpos | hneg
      · have hy_sq : p 1 ^ 2 = yStar ^ 2 := by
          rw [hpos] at hx; rw [hyStar_sq]; field_simp [hs40_pos.ne']
          have : p 1 * (Real.sqrt 40 * p 1) = p 1 ^ 2 * Real.sqrt 40 := by ring
          nlinarith [hsq40]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with hyp | hyn
        · exact Or.inr (Or.inl ⟨hpos, hyp, by rw [hz_eq, hpos, hyp]; ring⟩)
        · exact Or.inr (Or.inr ⟨hpos, hyn, by rw [hz_eq, hpos, hyn]; ring⟩)
      · have hlt : (20 / 7 : ℝ) * Real.sqrt 40 < 181 / 10 := by nlinarith [hsq40]
        have hnonneg : 0 ≤ Real.sqrt 40 * p 1 ^ 2 := mul_nonneg hs40_pos.le (sq_nonneg _)
        rw [hneg] at hx; linarith
  · intro h
    have hcalc : (Real.sqrt 40 / 4) * (yStar * yStar) = (20 / 7) * Real.sqrt 40 + 181 / 10 := by
      rw [← sq, hyStar_sq]; field_simp [hs40_pos.ne']; ring
    ext i
    fin_cases i
    · change -((-10 : ℝ) * -4 / (-10 + -4)) * p 0 - p 1 * p 2 + 181 / 10 = 0
      have hcoef : -((-10 : ℝ) * -4 / (-10 + -4)) = 20 / 7 := by norm_num
      rw [hcoef]
      rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
      · rw [hx, hy, hz]; norm_num
      · rw [hx, hy, hz]
        change (20 / 7 : ℝ) * Real.sqrt 40 - yStar * (Real.sqrt 40 / 4 * yStar) + 181 / 10 = 0
        linarith
      · rw [hx, hy, hz]
        change (20 / 7 : ℝ) * Real.sqrt 40 - (-yStar) * (-(Real.sqrt 40 / 4) * yStar) +
          181 / 10 = 0
        linarith
    · change (-10 : ℝ) * p 1 + p 0 * p 2 = 0
      rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩
      · rw [hx, hy, hz]; ring
      · rw [hx, hy, hz]; change -10 * yStar + Real.sqrt 40 * (Real.sqrt 40 / 4 * yStar) = 0
        calc -10 * yStar + Real.sqrt 40 * (Real.sqrt 40 / 4 * yStar)
            = (-10 + Real.sqrt 40 * (Real.sqrt 40 / 4)) * yStar := by ring
          _ = 0 := by rw [h40_div]; ring
      · rw [hx, hy, hz]; change -10 * (-yStar) + Real.sqrt 40 * (-(Real.sqrt 40 / 4) * yStar) = 0
        calc -10 * (-yStar) + Real.sqrt 40 * (-(Real.sqrt 40 / 4) * yStar)
            = (10 - Real.sqrt 40 * (Real.sqrt 40 / 4)) * yStar := by ring
          _ = 0 := by rw [h40_div]; ring
    · change (-4 : ℝ) * p 2 + p 0 * p 1 = 0
      rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ <;> rw [hx, hy, hz] <;> ring

/-- Polynomial two-cycle SINDy benchmark vector field (, Eq. (34)). -/
def polyCycleVF (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let r2 := p 0 ^ 2 + p 1 ^ 2
  let quad := 4 * p 0 ^ 2 - 4 * p 0 * p 1 + 4 * p 1 ^ 2
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![p 0 + p 0 * (r2 - 1) * quad + r2 * (-2 * p 0 + 2 * p 1 + p 0 ^ 3 + p 0 * p 1 ^ 2),
      p 1 + p 1 * (r2 - 1) * quad + r2 * (-2 * p 0 - 2 * p 1 + p 1 ^ 3 + p 0 ^ 2 * p 1)]

/-- Definitional equality for `polyCycleVF`. -/
lemma polyCycleVF_def (p : EuclideanSpace ℝ (Fin 2)) :
    polyCycleVF p =
      let r2 := p 0 ^ 2 + p 1 ^ 2
      let quad := 4 * p 0 ^ 2 - 4 * p 0 * p 1 + 4 * p 1 ^ 2
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![p 0 + p 0 * (r2 - 1) * quad + r2 * (-2 * p 0 + 2 * p 1 + p 0 ^ 3 + p 0 * p 1 ^ 2),
          p 1 + p 1 * (r2 - 1) * quad + r2 * (-2 * p 0 - 2 * p 1 + p 1 ^ 3 + p 0 ^ 2 * p 1)] :=
  (rfl)

/-- Coordinate evaluation of `polyCycleVF`. -/
@[simp, grind =]
lemma polyCycleVF_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    polyCycleVF p i =
      let r2 := p 0 ^ 2 + p 1 ^ 2
      let quad := 4 * p 0 ^ 2 - 4 * p 0 * p 1 + 4 * p 1 ^ 2
      ![p 0 + p 0 * (r2 - 1) * quad + r2 * (-2 * p 0 + 2 * p 1 + p 0 ^ 3 + p 0 * p 1 ^ 2),
        p 1 + p 1 * (r2 - 1) * quad + r2 * (-2 * p 0 - 2 * p 1 + p 1 ^ 3 + p 0 ^ 2 * p 1)] i :=
  (rfl)

/-- Restriction of `polyCycleVF` to the unit circle $x^2 + y^2 = 1$ equals $(2y, -2x)$. -/
theorem polyCycleVF_on_unitCircle {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ^ 2 + p 1 ^ 2 = 1) :
    polyCycleVF p 0 = 2 * p 1 ∧ polyCycleVF p 1 = -2 * p 0 := by
  simp only [polyCycleVF_apply, hp, sub_self, mul_zero, zero_mul, add_zero, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · have h : p 0 + (-2 * p 0 + 2 * p 1 + p 0 ^ 3 + p 0 * p 1 ^ 2) =
        2 * p 1 + p 0 * (p 0 ^ 2 + p 1 ^ 2 - 1) := by ring
    rw [h, hp]; ring
  · have h : p 1 + (-2 * p 0 - 2 * p 1 + p 1 ^ 3 + p 0 ^ 2 * p 1) =
        -2 * p 0 + p 1 * (p 0 ^ 2 + p 1 ^ 2 - 1) := by ring
    rw [h, hp]; ring

/-- Exact $\pi$-periodic solution $\gamma(t) = (\cos(2t), -\sin(2t))$ of `polyCycleVF` lying on
the algebraic curve $x^2 + y^2 - 1 = 0$. -/
theorem polyCycleVF_periodic_solution :
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (2 * t), -Real.sin (2 * t)]
    (∀ t : ℝ, HasDerivAt γ (polyCycleVF (γ t)) t) ∧
      (∀ t : ℝ, γ (t + Real.pi) = γ t) ∧ (∀ t : ℝ, γ t 0 ^ 2 + γ t 1 ^ 2 - 1 = 0) := by
  intro γ
  have hcirc : ∀ t : ℝ, γ t 0 ^ 2 + γ t 1 ^ 2 = 1 := fun t ↦ by
    change Real.cos (2 * t) ^ 2 + (-Real.sin (2 * t)) ^ 2 = 1
    rw [neg_sq]; exact Real.cos_sq_add_sin_sq (2 * t)
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by rw [hcirc t, sub_self]⟩
  · rw [hasDerivAt_euclideanSpace_iff]
    intro i
    obtain ⟨h0, h1⟩ := polyCycleVF_on_unitCircle (hcirc t)
    have ht : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    fin_cases i
    · change HasDerivAt (fun s ↦ Real.cos (2 * s)) (polyCycleVF (γ t) 0) t
      rw [h0]
      exact ((Real.hasDerivAt_cos (2 * t)).comp t ht).congr_deriv (by
        change -Real.sin (2 * t) * 2 = 2 * (-Real.sin (2 * t)); ring)
    · change HasDerivAt (fun s ↦ -Real.sin (2 * s)) (polyCycleVF (γ t) 1) t
      rw [h1]
      exact (((Real.hasDerivAt_sin (2 * t)).comp t ht).neg).congr_deriv (by
        change -(Real.cos (2 * t) * 2) = -2 * Real.cos (2 * t); ring)
  · ext i
    fin_cases i
    · change Real.cos (2 * (t + Real.pi)) = Real.cos (2 * t)
      rw [mul_add]; exact Real.cos_add_two_pi (2 * t)
    · change -Real.sin (2 * (t + Real.pi)) = -Real.sin (2 * t)
      rw [mul_add, Real.sin_add_two_pi]

/-- Exact radial derivative along trajectories of `polyCycleVF` (unstable outside $r = 1$). -/
theorem polyCycleVF_radial_deriv {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (polyCycleVF (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ γ s 0 ^ 2 + γ s 1 ^ 2)
      (2 * (γ t 0 ^ 2 + γ t 1 ^ 2) * (γ t 0 ^ 2 + γ t 1 ^ 2 - 1) *
        (5 * γ t 0 ^ 2 - 4 * γ t 0 * γ t 1 + 5 * γ t 1 ^ 2 - 1)) t := by
  have hcomp := hasDerivAt_euclideanSpace_iff.mp (hγ t)
  convert ((hcomp 0).pow 2).add ((hcomp 1).pow 2) using 1
  simp only [polyCycleVF_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  ring

/-- Trigonometric-polynomial SINDy cycle vector field (, Eq. (40)):
$\dot{x} = 2y\cos(x)$, $\dot{y} = x^2\sin(x) - 2x\cos(x) + y^2\sin(x) - \sin(x)$. -/
def trigPolyCycleVF (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![2 * p 1 * Real.cos (p 0),
      p 0 ^ 2 * Real.sin (p 0) - 2 * p 0 * Real.cos (p 0) +
        p 1 ^ 2 * Real.sin (p 0) - Real.sin (p 0)]

/-- Definitional equality for `trigPolyCycleVF`. -/
lemma trigPolyCycleVF_def (p : EuclideanSpace ℝ (Fin 2)) :
    trigPolyCycleVF p = (WithLp.equiv 2 (Fin 2 → ℝ)).symm
      ![2 * p 1 * Real.cos (p 0),
        p 0 ^ 2 * Real.sin (p 0) - 2 * p 0 * Real.cos (p 0) +
          p 1 ^ 2 * Real.sin (p 0) - Real.sin (p 0)] := (rfl)

/-- Coordinate evaluation of `trigPolyCycleVF`. -/
@[simp, grind =]
lemma trigPolyCycleVF_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    trigPolyCycleVF p i =
      ![2 * p 1 * Real.cos (p 0),
        p 0 ^ 2 * Real.sin (p 0) - 2 * p 0 * Real.cos (p 0) +
          p 1 ^ 2 * Real.sin (p 0) - Real.sin (p 0)] i := (rfl)

/-- Conserved first integral $H(x, y) = (x^2 + y^2 - 1)\cos(x)$ of `trigPolyCycleVF`. -/
def trigPolyCycleH (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 - 1) * Real.cos (p 0)

/-- Definitional equality for `trigPolyCycleH`. -/
lemma trigPolyCycleH_def :
    trigPolyCycleH = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (p 0 ^ 2 + p 1 ^ 2 - 1) * Real.cos (p 0) := (rfl)

/-- Pointwise evaluation of `trigPolyCycleH`. -/
@[simp, grind =]
lemma trigPolyCycleH_apply (p : EuclideanSpace ℝ (Fin 2)) :
    trigPolyCycleH p = (p 0 ^ 2 + p 1 ^ 2 - 1) * Real.cos (p 0) := (rfl)

/-- At $(0, 1)$, `trigPolyCycleVF` equals $(2, 0)$. -/
theorem trigPolyCycleVF_at_zero_one :
    trigPolyCycleVF ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0] := by
  ext i; fin_cases i <;> simp

/-- Along any solution `γ` of `trigPolyCycleVF`, `trigPolyCycleH (γ t)` has zero derivative. -/
theorem hasDerivAt_trigPolyCycleH {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : HasDerivAt γ (trigPolyCycleVF (γ t)) t) :
    HasDerivAt (fun s ↦ trigPolyCycleH (γ s)) 0 t := by
  have hcomp := hasDerivAt_euclideanSpace_iff.mp hγ
  have hf : HasDerivAt (fun s ↦ γ s 0 ^ 2 + γ s 1 ^ 2 - 1)
      (2 * γ t 0 * trigPolyCycleVF (γ t) 0 + 2 * γ t 1 * trigPolyCycleVF (γ t) 1) t := by
    convert (((hcomp 0).pow 2).add ((hcomp 1).pow 2)).sub_const 1 using 1
    simp only [Nat.cast_ofNat]; ring
  change HasDerivAt (fun s ↦ (γ s 0 ^ 2 + γ s 1 ^ 2 - 1) * Real.cos (γ s 0)) 0 t
  convert hf.mul (hcomp 0).cos using 1
  simp only [trigPolyCycleVF_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `trigPolyCycleH` is constant along every global solution of `trigPolyCycleVF`. -/
theorem trigPolyCycleH_const_of_solution {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (trigPolyCycleVF (γ t)) t) (t : ℝ) :
    trigPolyCycleH (γ t) = trigPolyCycleH (γ 0) :=
  is_const_of_deriv_eq_zero (fun s ↦ (hasDerivAt_trigPolyCycleH (hγ s)).differentiableAt)
    (fun s ↦ (hasDerivAt_trigPolyCycleH (hγ s)).deriv) t 0

/-- Any global solution of `trigPolyCycleVF` starting on the unit circle stays on it for all `t`. -/
theorem trigPolyCycle_unitCircle_invariant {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ∀ t : ℝ, HasDerivAt γ (trigPolyCycleVF (γ t)) t)
    (hinit : γ 0 0 ^ 2 + γ 0 1 ^ 2 = 1) (t : ℝ) :
    γ t 0 ^ 2 + γ t 1 ^ 2 = 1 := by
  let S : Set ℝ := {s : ℝ | γ s 0 ^ 2 + γ s 1 ^ 2 = 1}
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hr_cont : Continuous (fun s : ℝ ↦ γ s 0 ^ 2 + γ s 1 ^ 2) :=
    ((PiLp.continuous_apply 2 _ 0).comp hγ_cont).pow 2 |>.add
      (((PiLp.continuous_apply 2 _ 1).comp hγ_cont).pow 2)
  have hS_closed : IsClosed S := isClosed_eq hr_cont continuous_const
  have hH_zero : ∀ s : ℝ, (γ s 0 ^ 2 + γ s 1 ^ 2 - 1) * Real.cos (γ s 0) = 0 := fun s ↦ by
    have hconst := trigPolyCycleH_const_of_solution hγ s
    simp only [trigPolyCycleH_apply, hinit, sub_self, zero_mul] at hconst; exact hconst
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro s hs
    have hcos_cont : Continuous (fun u : ℝ ↦ Real.cos (γ u 0)) :=
      Real.continuous_cos.comp ((PiLp.continuous_apply 2 _ 0).comp hγ_cont)
    have hcos_pos : 0 < Real.cos (γ s 0) := by
      have hsq : γ s 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (γ s 1), hs.out]
      have habs : |γ s 0| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      exact Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp habs).1, Real.pi_gt_three],
         by linarith [(abs_le.mp habs).2, Real.pi_gt_three]⟩
    have hnhds : ∀ᶠ u in 𝓝 s, Real.cos (γ u 0) ≠ 0 :=
      (hcos_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hcos_pos)).mono fun _ hu ↦ hu.ne'
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    rcases mul_eq_zero.mp (hH_zero u) with hsub | hcos0
    · exact sub_eq_zero.mp hsub
    · exact False.elim (hball hu hcos0)
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, hinit⟩
  have ht : t ∈ S := hS_univ ▸ Set.mem_univ t
  exact ht

/-- Existence of a global solution of `trigPolyCycleVF` initialized at $(0, 1)$ that traverses the
unit circle $x^2 + y^2 - 1 = 0$ with nonzero initial velocity $(2, 0)$. -/
theorem exists_trigPolyCycle_unitCircle_solution :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ 0 = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1] ∧
        (∀ t : ℝ, HasDerivAt γ (trigPolyCycleVF (γ t)) t) ∧
        (∀ t : ℝ, γ t 0 ^ 2 + γ t 1 ^ 2 - 1 = 0) := by
  have hlip : ∀ θ : ℝ, ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (fun φ : ℝ ↦ -2 * Real.cos (Real.cos φ)) (Metric.ball θ r) := by
    intro θ
    have hd : ∀ φ : ℝ, HasDerivAt (fun ψ : ℝ ↦ -2 * Real.cos (Real.cos ψ))
        (-2 * Real.sin (Real.cos φ) * Real.sin φ) φ := fun φ ↦
      ((Real.hasDerivAt_cos φ).cos.const_mul (-2)).congr_deriv (by ring)
    refine ⟨1, one_pos, ⟨2, by norm_num⟩, ?_⟩
    exact convex_ball θ 1 |>.lipschitzOnWith_of_nnNorm_deriv_le (fun φ _ ↦ (hd φ).differentiableAt)
      fun φ _ ↦ by
        rw [(hd φ).deriv]
        change ‖-2 * Real.sin (Real.cos φ) * Real.sin φ‖ ≤ (2 : ℝ)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
        have h1 : |Real.sin (Real.cos φ)| ≤ 1 := Real.abs_sin_le_one _
        have h2 : |Real.sin φ| ≤ 1 := Real.abs_sin_le_one _
        have h10 : 0 ≤ |Real.sin (Real.cos φ)| := abs_nonneg _
        have h20 : 0 ≤ |Real.sin φ| := abs_nonneg _
        nlinarith
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : ℝ, ‖-2 * Real.cos (Real.cos φ)‖ ≤ M :=
    ⟨2, by norm_num, fun φ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
      have hc := Real.abs_cos_le_one (Real.cos φ)
      linarith⟩
  obtain ⟨θ, ⟨hθ0, hθd⟩, _⟩ := ODE.existsUnique_globalSolution_of_locallyLipschitz_bounded hlip
    hbdd (Real.pi / 2)
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos (θ t), Real.sin (θ t)]
  refine ⟨γ, ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · ext i; fin_cases i <;> simp [γ, hθ0]
  · rw [hasDerivAt_euclideanSpace_iff]
    intro i
    fin_cases i
    · change HasDerivAt (fun s ↦ Real.cos (θ s)) (2 * Real.sin (θ t) * Real.cos (Real.cos (θ t))) t
      exact ((Real.hasDerivAt_cos (θ t)).comp t (hθd t)).congr_deriv (by ring)
    · change HasDerivAt (fun s ↦ Real.sin (θ s))
        (Real.cos (θ t) ^ 2 * Real.sin (Real.cos (θ t)) -
          2 * Real.cos (θ t) * Real.cos (Real.cos (θ t)) +
          Real.sin (θ t) ^ 2 * Real.sin (Real.cos (θ t)) - Real.sin (Real.cos (θ t))) t
      refine ((Real.hasDerivAt_sin (θ t)).comp t (hθd t)).congr_deriv ?_
      have halg : Real.cos (θ t) ^ 2 * Real.sin (Real.cos (θ t)) -
          2 * Real.cos (θ t) * Real.cos (Real.cos (θ t)) +
          Real.sin (θ t) ^ 2 * Real.sin (Real.cos (θ t)) - Real.sin (Real.cos (θ t)) =
          Real.cos (θ t) * (-2 * Real.cos (Real.cos (θ t))) +
            (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 - 1) * Real.sin (Real.cos (θ t)) := by ring
      rw [halg, Real.cos_sq_add_sin_sq, sub_self, zero_mul, add_zero]
  · change Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 - 1 = 0
    rw [Real.cos_sq_add_sin_sq, sub_self]

end BenchmarkVectorFields

section WassersteinQuantileAndReservoirLS

open scoped Matrix

private lemma integrableOn_quantile_Ioo_of_compact {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {R : ℝ} (hμ : μ (closedBall 0 R)ᶜ = 0) :
    Integrable (fun t : ℝ ↦ μ.quantile t) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hae_mem : ∀ᵐ x ∂μ, x ∈ Icc (-max R 0) (max R 0) := by
    filter_upwards [ae_iff.mpr hμ] with x hx
    have habs := abs_le.mp (by simpa [mem_closedBall, Real.dist_eq] using hx)
    exact ⟨by linarith [le_max_left R 0], habs.2.trans (le_max_left _ _)⟩
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖μ.quantile t‖ ≤ max R 0 := by
    refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦ ?_)
    have hq := ordConnected_Icc.quantile_mem hae_mem ht.1 ht.2
    rw [Real.norm_eq_abs, abs_le]; exact hq
  exact Integrable.of_bound (μ.measurable_quantile.aestronglyMeasurable) (max R 0) hbound

/-- Appendix C.2, Eq. (25): for compactly supported probability
measures $\mu, \nu$ on $\mathbb{R}$, the 1-Wasserstein distance equals the integral of the
quantile difference $\int_0^1 |F_\mu^{-1}(q) - F_\nu^{-1}(q)| \, dq$. -/
theorem wassersteinOne_eq_intervalIntegral_quantile_sub
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {R : ℝ} (hμ : μ (closedBall 0 R)ᶜ = 0) (hν : ν (closedBall 0 R)ᶜ = 0) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = ∫ q in (0 : ℝ)..1, |μ.quantile q - ν.quantile q| := by
  have hint_sub : Integrable (fun q ↦ |μ.quantile q - ν.quantile q|)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((integrableOn_quantile_Ioo_of_compact hμ).sub
      (integrableOn_quantile_Ioo_of_compact hν)).abs
  have hw := TauCeti.wassersteinEDist_eq_lintegral_rpow_enorm_quantile_sub
    (p := 1) le_rfl ENNReal.one_ne_top μ ν
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one] at hw
  have hofReal : ENNReal.ofReal (∫ q in Ioo (0 : ℝ) 1, |μ.quantile q - ν.quantile q|) =
      ∫⁻ q in Ioo (0 : ℝ) 1, ‖μ.quantile q - ν.quantile q‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sub (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    refine lintegral_congr fun q ↦ ?_; simp [Real.eNorm_eq_ofReal_abs]
  rw [hw, ← hofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- Appendix D.2, Eq. (39): when $\bm{R}\bm{R}^T$ is invertible, the
closed-form readout matrix $\bm{W}_{\mathrm{out}}^* = \bm{X}\bm{R}^T(\bm{R}\bm{R}^T)^{-1}$
satisfies the normal equation $(\bm{W}_{\mathrm{out}}^* \bm{R} - \bm{X})\bm{R}^T = 0$ and globally
minimizes the Frobenius least-squares error $\sum_{i,t} ((\bm{W}\bm{R} - \bm{X})_{i,t})^2$. -/
theorem reservoirReadout_ls_optimal {M N T : ℕ}
    (X : Matrix (Fin N) (Fin T) ℝ) (R : Matrix (Fin M) (Fin T) ℝ)
    (hR : IsUnit (R * Rᵀ)) (Wout : Matrix (Fin N) (Fin M) ℝ) :
    let Wopt : Matrix (Fin N) (Fin M) ℝ := X * Rᵀ * (R * Rᵀ)⁻¹
    (Wopt * R - X) * Rᵀ = 0 ∧
      ∑ i : Fin N, ∑ t : Fin T, (Wopt * R - X) i t ^ 2 ≤
        ∑ i : Fin N, ∑ t : Fin T, (Wout * R - X) i t ^ 2 := by
  intro Wopt
  have hnorm : (Wopt * R - X) * Rᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc Wopt R Rᵀ]
    dsimp only [Wopt]
    rw [Matrix.mul_assoc (X * Rᵀ) (R * Rᵀ)⁻¹ (R * Rᵀ)]
    have hinv : (R * Rᵀ)⁻¹ * (R * Rᵀ) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR)
    rw [hinv, Matrix.mul_one, sub_self]
  refine ⟨hnorm, ?_⟩
  let A : Matrix (Fin N) (Fin T) ℝ := Wopt * R - X
  let Δ : Matrix (Fin N) (Fin M) ℝ := Wout - Wopt
  have hsplit : Wout * R - X = A + Δ * R := by
    dsimp [A, Δ]; rw [Matrix.sub_mul]; abel
  have horth : ∑ i : Fin N, ∑ t : Fin T, A i t * (Δ * R) i t = 0 := by
    have hmul : ∑ i : Fin N, ∑ t : Fin T, A i t * (Δ * R) i t =
        ∑ i : Fin N, ∑ m : Fin M, (A * Rᵀ) i m * Δ i m := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      calc ∑ i : Fin N, ∑ t : Fin T, ∑ m : Fin M, A i t * (Δ i m * R m t)
          = ∑ i : Fin N, ∑ m : Fin M, ∑ t : Fin T, A i t * R m t * Δ i m := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
        _ = ∑ i : Fin N, ∑ m : Fin M, (∑ t : Fin T, A i t * R m t) * Δ i m := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_mul]
    rw [hmul, hnorm]; simp
  calc ∑ i : Fin N, ∑ t : Fin T, (Wopt * R - X) i t ^ 2
      ≤ ∑ i : Fin N, ∑ t : Fin T, (A i t ^ 2 + (Δ * R) i t ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦
          le_add_of_nonneg_right (sq_nonneg _)
    _ = ∑ i : Fin N, ∑ t : Fin T, (A i t ^ 2 + (Δ * R) i t ^ 2) +
          2 * ∑ i : Fin N, ∑ t : Fin T, A i t * (Δ * R) i t := by rw [horth, mul_zero, add_zero]
    _ = ∑ i : Fin N, ∑ t : Fin T, (Wout * R - X) i t ^ 2 := by
        simp only [hsplit, Matrix.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
        ring

end WassersteinQuantileAndReservoirLS

end Papers.arxiv_2402_18377
