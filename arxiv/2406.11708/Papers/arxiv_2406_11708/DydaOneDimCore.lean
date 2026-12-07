module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11708.PolarExpectations

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Core Infrastructure for One-Dimensional Dyda (2012) Integral Identities

Provides the 1D Dyda basis functions `dyda1D₀`..`dyda1D₃`, regularity bounds, 1D hypersingular
integral bridge, Beta-quotient evaluations, `z = y⁻² - 1` substitutions, Möbius automorphisms
of `(-1, 1)`, and asymptotic cancellation / collar decay lemmas used by `DydaOneDim`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

section DydaOneDimCore

/-- 1D Dyda basis function `(1 - t²)_+^{α / 2}`. -/
def dyda1D₀ (α t : ℝ) : ℝ := (max 0 (1 - t ^ 2)) ^ (α / 2)

/-- Definitional expansion of `dyda1D₀`. -/
lemma dyda1D₀_def (α t : ℝ) : dyda1D₀ α t = (max 0 (1 - t ^ 2)) ^ (α / 2) := by
  unfold dyda1D₀; rfl

/-- 1D Dyda basis function `(1 - t²)_+^{α / 2} t`. -/
def dyda1D₁ (α t : ℝ) : ℝ := dyda1D₀ α t * t

/-- Definitional expansion of `dyda1D₁`. -/
lemma dyda1D₁_def (α t : ℝ) : dyda1D₁ α t = dyda1D₀ α t * t := by
  unfold dyda1D₁; rfl

/-- 1D Dyda basis function `(1 - t²)_+^{1 + α / 2}`. -/
def dyda1D₂ (α t : ℝ) : ℝ := (max 0 (1 - t ^ 2)) ^ (1 + α / 2)

/-- Definitional expansion of `dyda1D₂`. -/
lemma dyda1D₂_def (α t : ℝ) : dyda1D₂ α t = (max 0 (1 - t ^ 2)) ^ (1 + α / 2) := by
  unfold dyda1D₂; rfl

/-- 1D Dyda basis function `(1 - t²)_+^{1 + α / 2} t`. -/
def dyda1D₃ (α t : ℝ) : ℝ := dyda1D₂ α t * t

/-- Definitional expansion of `dyda1D₃`. -/
lemma dyda1D₃_def (α t : ℝ) : dyda1D₃ α t = dyda1D₂ α t * t := by
  unfold dyda1D₃; rfl

/-- Vanishing of `dyda1D₀ α` outside `(-1, 1)`. -/
lemma dyda1D₀_eq_zero_of_notMem {α t : ℝ} (hα0 : 0 < α) (ht : t ∉ Ioo (-1 : ℝ) 1) :
    dyda1D₀ α t = 0 := by
  have hle : 1 - t ^ 2 ≤ 0 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht <;> nlinarith
  simp [dyda1D₀, max_eq_left hle, Real.zero_rpow (by linarith : α / 2 ≠ 0)]

/-- Vanishing of `dyda1D₂ α` outside `(-1, 1)`. -/
lemma dyda1D₂_eq_zero_of_notMem {α t : ℝ} (hα0 : 0 < α) (ht : t ∉ Ioo (-1 : ℝ) 1) :
    dyda1D₂ α t = 0 := by
  have hle : 1 - t ^ 2 ≤ 0 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht <;> nlinarith
  simp [dyda1D₂, max_eq_left hle, Real.zero_rpow (by linarith : 1 + α / 2 ≠ 0)]

/-- Range bound `dyda1D₀ α t ∈ [0, 1]`. -/
lemma dyda1D₀_mem_Icc {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    dyda1D₀ α t ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ max (0 : ℝ) (1 - t ^ 2) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - t ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg t])
  exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 (by linarith)⟩

/-- Range bound `dyda1D₂ α t ∈ [0, 1]`. -/
lemma dyda1D₂_mem_Icc {α : ℝ} (hα0 : 0 < α) (t : ℝ) :
    dyda1D₂ α t ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ max (0 : ℝ) (1 - t ^ 2) := le_max_left _ _
  have h1 : max (0 : ℝ) (1 - t ^ 2) ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg t])
  exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 h1 (by linarith)⟩

/-- Continuity of `dyda1D₀ α`. -/
lemma continuous_dyda1D₀ {α : ℝ} (hα0 : 0 < α) : Continuous (dyda1D₀ α) :=
  (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).rpow_const
    fun _ ↦ Or.inr (by linarith)

/-- Continuity of `dyda1D₁ α`. -/
lemma continuous_dyda1D₁ {α : ℝ} (hα0 : 0 < α) : Continuous (dyda1D₁ α) :=
  (continuous_dyda1D₀ hα0).mul continuous_id

/-- Continuity of `dyda1D₂ α`. -/
lemma continuous_dyda1D₂ {α : ℝ} (hα0 : 0 < α) : Continuous (dyda1D₂ α) :=
  (continuous_const.max (continuous_const.sub (continuous_id.pow 2))).rpow_const
    fun _ ↦ Or.inr (by linarith)

/-- Continuity of `dyda1D₃ α`. -/
lemma continuous_dyda1D₃ {α : ℝ} (hα0 : 0 < α) : Continuous (dyda1D₃ α) :=
  (continuous_dyda1D₂ hα0).mul continuous_id

/-- Global boundedness of `dyda1D₀ α`. -/
lemma isBounded_range_dyda1D₀ {α : ℝ} (hα0 : 0 < α) :
    Bornology.IsBounded (Set.range (dyda1D₀ α)) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (dyda1D₀_mem_Icc hα0 t).2⟩
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (dyda1D₀_mem_Icc hα0 t).1⟩

/-- Global boundedness of `dyda1D₁ α`. -/
lemma isBounded_range_dyda1D₁ {α : ℝ} (hα0 : 0 < α) :
    Bornology.IsBounded (Set.range (dyda1D₁ α)) := by
  refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨1, ?_⟩ ⟨-1, ?_⟩
  · rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have h0 := dyda1D₀_mem_Icc hα0 t
      have habs : |dyda1D₁ α t| ≤ 1 := by
        rw [dyda1D₁, abs_mul, abs_of_nonneg h0.1]
        simpa only [mul_one] using
          mul_le_mul h0.2 (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) zero_le_one
      exact (abs_le.mp habs).2
    · simp [dyda1D₁, dyda1D₀_eq_zero_of_notMem hα0 ht]
  · rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have h0 := dyda1D₀_mem_Icc hα0 t
      have habs : |dyda1D₁ α t| ≤ 1 := by
        rw [dyda1D₁, abs_mul, abs_of_nonneg h0.1]
        simpa only [mul_one] using
          mul_le_mul h0.2 (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) zero_le_one
      exact (abs_le.mp habs).1
    · simp [dyda1D₁, dyda1D₀_eq_zero_of_notMem hα0 ht]

/-- Global boundedness of `dyda1D₂ α`. -/
lemma isBounded_range_dyda1D₂ {α : ℝ} (hα0 : 0 < α) :
    Bornology.IsBounded (Set.range (dyda1D₂ α)) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (dyda1D₂_mem_Icc hα0 t).2⟩
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (dyda1D₂_mem_Icc hα0 t).1⟩

/-- Global boundedness of `dyda1D₃ α`. -/
lemma isBounded_range_dyda1D₃ {α : ℝ} (hα0 : 0 < α) :
    Bornology.IsBounded (Set.range (dyda1D₃ α)) := by
  refine Metric.isBounded_of_bddAbove_of_bddBelow ⟨1, ?_⟩ ⟨-1, ?_⟩
  · rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have h2 := dyda1D₂_mem_Icc hα0 t
      have habs : |dyda1D₃ α t| ≤ 1 := by
        rw [dyda1D₃, abs_mul, abs_of_nonneg h2.1]
        simpa only [mul_one] using
          mul_le_mul h2.2 (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) zero_le_one
      exact (abs_le.mp habs).2
    · simp [dyda1D₃, dyda1D₂_eq_zero_of_notMem hα0 ht]
  · rintro _ ⟨t, rfl⟩
    by_cases ht : t ∈ Ioo (-1 : ℝ) 1
    · have h2 := dyda1D₂_mem_Icc hα0 t
      have habs : |dyda1D₃ α t| ≤ 1 := by
        rw [dyda1D₃, abs_mul, abs_of_nonneg h2.1]
        simpa only [mul_one] using
          mul_le_mul h2.2 (abs_le.mpr ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _) zero_le_one
      exact (abs_le.mp habs).1
    · simp [dyda1D₃, dyda1D₂_eq_zero_of_notMem hα0 ht]

/-- Local `C²` regularity of `dyda1D₀ α` at `t₀ ∈ (-1, 1)`. -/
lemma contDiffAt_dyda1D₀ {α t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (dyda1D₀ α) t₀ := by
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 - t ^ 2) ^ (α / 2)) t₀ :=
    ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).rpow_const_of_ne
      (by simp only [id_eq]; nlinarith [ht₀.1, ht₀.2])
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
  simp [dyda1D₀, max_eq_right (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])]

/-- Local `C²` regularity of `dyda1D₁ α` at `t₀ ∈ (-1, 1)`. -/
lemma contDiffAt_dyda1D₁ {α t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (dyda1D₁ α) t₀ :=
  (contDiffAt_dyda1D₀ ht₀).mul contDiff_id.contDiffAt

/-- Local `C²` regularity of `dyda1D₂ α` at `t₀ ∈ (-1, 1)`. -/
lemma contDiffAt_dyda1D₂ {α t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (dyda1D₂ α) t₀ := by
  have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 - t ^ 2) ^ (1 + α / 2)) t₀ :=
    ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).rpow_const_of_ne
      (by simp only [id_eq]; nlinarith [ht₀.1, ht₀.2])
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
  simp [dyda1D₂, max_eq_right (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2])]

/-- Local `C²` regularity of `dyda1D₃ α` at `t₀ ∈ (-1, 1)`. -/
lemma contDiffAt_dyda1D₃ {α t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ 2 (dyda1D₃ α) t₀ :=
  (contDiffAt_dyda1D₂ ht₀).mul contDiff_id.contDiffAt

/-! ### 1. 1D Hypersingular Integral Bridge -/

private lemma toSphere_real_univ_real :
    (volume : Measure ℝ).toSphere.real Set.univ = 2 := by
  have h := TauCeti.toSphere_volume_apply_univ (E := ℝ)
  have hreal := congrArg ENNReal.toReal h
  rw [show (Module.finrank ℝ ℝ : ℝ) = 1 by simp] at hreal
  simp only [Measure.real] at hreal ⊢
  rw [hreal, ENNReal.toReal_ofReal (by positivity)]
  have hpi : Real.pi ^ (1 / 2 : ℝ) = Real.sqrt Real.pi := (Real.sqrt_eq_rpow _).symm
  rw [Real.Gamma_one_half_eq, hpi]
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- For `g : ℝ → ℝ` locally `C²` at `t₀`, measurable, and globally bounded,
`r ↦ secondDiff g t₀ r * r ^ (-(1 + α))` is integrable on `(0, ∞)`. -/
lemma integrableOn_secondDiff_Ioi_real {g : ℝ → ℝ} {t₀ α : ℝ}
    (hg_diff : ContDiffAt ℝ 2 g t₀) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : Bornology.IsBounded (Set.range g)) (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun r : ℝ ↦ secondDiff g t₀ r * r ^ (-(1 + α))) (Ioi 0) := by
  have hint := integrable_secondDiff_tempered (E := ℝ) (lam := 0) (α := α)
    hg_diff hg_meas hg_bdd hα0 hα2 le_rfl
  refine (hint.integrableOn (s := Ioi 0)).congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  simp only [zero_mul, Real.exp_zero, one_mul, Module.finrank_self, Nat.cast_one,
    Real.norm_eq_abs, abs_of_pos hr]
  rw [div_eq_mul_inv, ← Real.rpow_neg hr.le]

/-- Equivalence between `temperedSingularIntegral (E := ℝ) 0 α g t₀` and the radial
second-difference integral on `(0, ∞)`. -/
lemma temperedSingularIntegral_real_eq_integral_Ioi {g : ℝ → ℝ} {t₀ α : ℝ}
    (hg_diff : ContDiffAt ℝ 2 g t₀) (hg_meas : AEStronglyMeasurable g volume)
    (hg_bdd : Bornology.IsBounded (Set.range g)) (hα0 : 0 < α) (hα2 : α < 2) :
    temperedSingularIntegral (E := ℝ) 0 α g t₀ =
      ∫ r in Ioi (0 : ℝ), secondDiff g t₀ r * r ^ (-(1 + α)) := by
  rw [temperedSingularIntegral_eq_toSphere_Ioi hα0 hα2 le_rfl hg_diff hg_meas hg_bdd]
  have hcongr : ∀ ξ : Metric.sphere (0 : ℝ) 1,
      (∫ r in Ioi (0 : ℝ),
        (secondDiff g t₀ (r • (ξ : ℝ)) / r ^ 2) * Real.exp (-0 * r) * r ^ (1 - α)) =
        ∫ r in Ioi (0 : ℝ), secondDiff g t₀ r * r ^ (-(1 + α)) := by
    intro ξ
    have hnorm : |(ξ : ℝ)| = 1 := (Real.norm_eq_abs _).symm.trans (norm_eq_of_mem_sphere ξ)
    have hcases : (ξ : ℝ) = 1 ∨ (ξ : ℝ) = -1 := abs_eq zero_le_one |>.mp hnorm
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hsd : secondDiff g t₀ (r • (ξ : ℝ)) = secondDiff g t₀ r := by
      rcases hcases with h | h <;> simp [h, secondDiff_neg]
    rw [hsd, neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hpow2 : r ^ (2 : ℝ) = r ^ (2 : ℕ) := Real.rpow_natCast r 2
    rw [show (1 - α : ℝ) = -(1 + α) + 2 by ring, Real.rpow_add hr, hpow2]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
    field_simp
  simp_rw [hcongr]
  rw [integral_const, smul_eq_mul, toSphere_real_univ_real]
  ring

/-! ### 2. Beta-Quotient Integrals and `z = y⁻² - 1` Substitution -/

/-- Integrability and closed-form Beta evaluation of `∫_{0}^∞ z^m / (z + c)^k dz`. -/
lemma integral_Ioi_rpow_div_add_pow {k : ℕ} (_hk : 1 ≤ k) {m c : ℝ}
    (hm0 : 0 < m + 1) (hmk : m + 1 < (k : ℝ)) (hc : 0 < c) :
    IntegrableOn (fun z : ℝ ↦ z ^ m / (z + c) ^ k) (Ioi 0) ∧
      ∫ z in Ioi (0 : ℝ), z ^ m / (z + c) ^ k =
        c ^ (m + 1 - (k : ℝ)) * beta (m + 1) ((k : ℝ) - m - 1) := by
  have ha : 0 < m + 1 := hm0
  have hb : 0 < (k : ℝ) - m - 1 := by linarith
  have hint_std := TauCeti.integrableOn_rpow_mul_one_add_rpow ha hb
  have hval_std := TauCeti.integral_rpow_mul_one_add_rpow ha hb
  have heq_std : ∀ ξ ∈ Ioi (0 : ℝ),
      ξ ^ ((m + 1) - 1) * (1 + ξ) ^ (-((m + 1) + ((k : ℝ) - m - 1))) =
        ξ ^ m / (ξ + 1) ^ k := by
    intro ξ (hξ : 0 < ξ)
    have h1 : 0 < 1 + ξ := by linarith
    rw [show (m + 1 : ℝ) - 1 = m by ring,
      show -((m + 1) + ((k : ℝ) - m - 1)) = -(k : ℝ) by ring,
      Real.rpow_neg h1.le, Real.rpow_natCast, add_comm 1 ξ, div_eq_mul_inv]
  have himg : (fun ξ : ℝ ↦ c * ξ) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext z
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ mul_pos hc hξ,
      fun hz ↦ ⟨z / c, div_pos hz hc, mul_div_cancel₀ z hc.ne'⟩⟩
  have hderiv : ∀ ξ ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun ξ : ℝ ↦ c * ξ) c (Ioi 0) ξ :=
    fun ξ _ ↦ by simpa using ((hasDerivAt_id ξ).const_mul c).hasDerivWithinAt
  have hinj : InjOn (fun ξ : ℝ ↦ c * ξ) (Ioi (0 : ℝ)) :=
    fun ξ₁ _ ξ₂ _ h ↦ mul_left_cancel₀ hc.ne' h
  have hscale_integrand : ∀ ξ ∈ Ioi (0 : ℝ),
      |c| • ((c * ξ) ^ m / (c * ξ + c) ^ k) =
        c ^ (m + 1 - (k : ℝ)) *
          (ξ ^ ((m + 1) - 1) * (1 + ξ) ^ (-((m + 1) + ((k : ℝ) - m - 1)))) := by
    intro ξ (hξ : 0 < ξ)
    rw [heq_std ξ hξ, abs_of_pos hc, smul_eq_mul, Real.mul_rpow hc.le hξ.le,
      show c * ξ + c = c * (ξ + 1) by ring, mul_pow, ← Real.rpow_natCast c k]
    have hc_pow : c ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc k).ne'
    have hξ1 : (ξ + 1) ^ k ≠ 0 := pow_ne_zero k (by linarith)
    calc c * (c ^ m * ξ ^ m / (c ^ (k : ℝ) * (ξ + 1) ^ k))
        = (c * c ^ m / c ^ (k : ℝ)) * (ξ ^ m / (ξ + 1) ^ k) := by ring
      _ = c ^ (m + 1 - (k : ℝ)) * (ξ ^ m / (ξ + 1) ^ k) := by
            congr 1
            nth_rw 1 [← Real.rpow_one c]
            rw [← Real.rpow_add hc, ← Real.rpow_sub hc]
            congr 1; ring
  have hint_scaled : IntegrableOn
      (fun ξ : ℝ ↦ |c| • ((c * ξ) ^ m / (c * ξ + c) ^ k)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint_std.const_mul (c ^ (m + 1 - (k : ℝ))))
      (fun ξ hξ ↦ (hscale_integrand ξ hξ).symm) measurableSet_Ioi
  have hint_out : IntegrableOn (fun z : ℝ ↦ z ^ m / (z + c) ^ k) (Ioi 0) := by
    rw [← himg]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun z ↦ z ^ m / (z + c) ^ k)).mpr hint_scaled
  refine ⟨hint_out, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun z : ℝ ↦ z ^ m / (z + c) ^ k)
  rw [himg] at hcov
  rw [hcov]
  calc ∫ ξ in Ioi (0 : ℝ), |c| • ((c * ξ) ^ m / (c * ξ + c) ^ k)
      = ∫ ξ in Ioi (0 : ℝ), c ^ (m + 1 - (k : ℝ)) *
          (ξ ^ ((m + 1) - 1) * (1 + ξ) ^ (-((m + 1) + ((k : ℝ) - m - 1)))) :=
          setIntegral_congr_fun measurableSet_Ioi hscale_integrand
    _ = c ^ (m + 1 - (k : ℝ)) *
          ∫ ξ in Ioi (0 : ℝ),
            ξ ^ ((m + 1) - 1) * (1 + ξ) ^ (-((m + 1) + ((k : ℝ) - m - 1))) :=
          integral_const_mul _ _
    _ = c ^ (m + 1 - (k : ℝ)) * beta (m + 1) ((k : ℝ) - m - 1) := by rw [hval_std]

/-- Evaluation of `beta (α / 2 + 1) (1 - α / 2)`. -/
lemma beta_half_add_one_one_sub_half {α : ℝ} (hα0 : 0 < α) :
    beta (α / 2 + 1) (1 - α / 2) =
      (α / 2) * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  have hα_ne : α / 2 ≠ 0 := by linarith
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one]
  rw [ProbabilityTheory.beta, show α / 2 + 1 + (1 - α / 2) = 2 by ring, hg2, div_one,
    Real.Gamma_add_one hα_ne]
  ring

/-- Evaluation of `beta (α / 2 + 1) (2 - α / 2)`. -/
lemma beta_half_add_one_two_sub_half {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    beta (α / 2 + 1) (2 - α / 2) =
      (α / 4) * (1 - α / 2) * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  have hα_ne : α / 2 ≠ 0 := by linarith
  have h1α_ne : 1 - α / 2 ≠ 0 := by linarith
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [ProbabilityTheory.beta, show α / 2 + 1 + (2 - α / 2) = 3 by ring, hg3,
    Real.Gamma_add_one hα_ne, show 2 - α / 2 = (1 - α / 2) + 1 by ring,
    Real.Gamma_add_one h1α_ne]
  ring

/-- Evaluation of `beta (α / 2 + 1) (3 - α / 2)`. -/
lemma beta_half_add_one_three_sub_half {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    beta (α / 2 + 1) (3 - α / 2) =
      (α / 6) * (1 - α / 2) * (1 - α / 4) * (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) := by
  have hα_ne : α / 2 ≠ 0 := by linarith
  have h1α_ne : 1 - α / 2 ≠ 0 := by linarith
  have h2α_ne : 2 - α / 2 ≠ 0 := by linarith
  have hg4 : Real.Gamma (4 : ℝ) = 6 := by
    rw [show (4 : ℝ) = (3 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [ProbabilityTheory.beta, show α / 2 + 1 + (3 - α / 2) = 4 by ring, hg4,
    Real.Gamma_add_one hα_ne, show 3 - α / 2 = (2 - α / 2) + 1 by ring,
    Real.Gamma_add_one h2α_ne, show 2 - α / 2 = (1 - α / 2) + 1 by ring,
    Real.Gamma_add_one h1α_ne]
  ring

private lemma inv_sqrt_deriv {z : ℝ} (hz : -1 < z) :
    HasDerivAt (fun w : ℝ ↦ (1 + w) ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * (1 + z) ^ (-(3 / 2 : ℝ))) z := by
  have h1 : HasDerivAt (fun w : ℝ ↦ 1 + w) 1 z := by simpa using (hasDerivAt_id z).const_add 1
  have h2 := HasDerivAt.rpow_const h1 (p := -(1 / 2 : ℝ)) (Or.inl (by linarith : 1 + z ≠ 0))
  convert h2 using 1
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  ring

/-- Algebraic identity `((1 + z) ^ (-(1 / 2))) ^ 2 = (1 + z)⁻¹`. -/
lemma inv_sqrt_sq {z : ℝ} (hz : -1 < z) :
    ((1 + z) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + z)⁻¹ := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith), Nat.cast_two,
    show -(1 / 2 : ℝ) * 2 = -1 by ring, Real.rpow_neg_one]

private lemma inv_sqrt_injOn :
    InjOn (fun z : ℝ ↦ (1 + z) ^ (-(1 / 2 : ℝ))) (Ioi (-1 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  dsimp only at hEq
  have hpow1 : 1 + z₁ = ((1 + z₁) ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (by linarith [mem_Ioi.mp hz₁]),
      show -(1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hpow2 : 1 + z₂ = ((1 + z₂) ^ (-(1 / 2 : ℝ))) ^ (-2 : ℝ) := by
    rw [← Real.rpow_mul (by linarith [mem_Ioi.mp hz₂]),
      show -(1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have h12 : 1 + z₁ = 1 + z₂ := by rw [hpow1, hpow2, hEq]
  linarith

/-- Change of variables `y = (1 + z)^(-1/2)` on `(η, 1)`. -/
lemma integral_Ioo_eq_integral_Ioo_inv_sqrt {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (g : ℝ → ℝ) :
    ∫ y in Ioo η 1, g y =
      (1 / 2 : ℝ) * ∫ z in Ioo 0 (η ^ (-2 : ℝ) - 1),
        (1 + z) ^ (-(3 / 2 : ℝ)) * g ((1 + z) ^ (-(1 / 2 : ℝ))) := by
  set Z := η ^ (-2 : ℝ) - 1
  have hη_sq : η ^ 2 < 1 := by nlinarith
  have h1_eta : 1 < η ^ (-2 : ℝ) := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hη0.le, Real.rpow_natCast]
    exact one_lt_inv₀ (sq_pos_of_pos hη0) |>.mpr hη_sq
  have hZ_pos : 0 < Z := by linarith
  let τ : ℝ → ℝ := fun z ↦ (1 + z) ^ (-(1 / 2 : ℝ))
  have himg : τ '' Ioo 0 Z = Ioo η 1 := by
    ext y
    simp only [mem_image, mem_Ioo, τ]
    constructor
    · rintro ⟨z, ⟨hz0, hzZ⟩, rfl⟩
      have h1z : 1 < 1 + z := by linarith
      have hz_lt : 1 + z < η ^ (-2 : ℝ) := by linarith
      constructor
      · have hη_eq : η = (η ^ (-2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_mul hη0.le, show (-2 : ℝ) * -(1 / 2) = 1 by ring, Real.rpow_one]
        rw [hη_eq]
        exact Real.rpow_lt_rpow_of_neg (z := -(1 / 2 : ℝ)) (by positivity) hz_lt (by norm_num)
      · simpa using Real.rpow_lt_rpow_of_neg (z := -(1 / 2 : ℝ)) zero_lt_one h1z (by norm_num)
    · rintro ⟨hyη, hy1⟩
      have hy0 : 0 < y := hη0.trans hyη
      refine ⟨y ^ (-2 : ℝ) - 1, ⟨?_, ?_⟩, ?_⟩
      · have h1 : 1 < y ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
          exact one_lt_inv₀ (sq_pos_of_pos hy0) |>.mpr (by nlinarith)
        linarith
      · have hlt : y ^ (-2 : ℝ) < η ^ (-2 : ℝ) :=
          Real.rpow_lt_rpow_of_neg (z := (-2 : ℝ)) hη0 hyη (by norm_num)
        linarith
      · rw [show 1 + (y ^ (-2 : ℝ) - 1) = y ^ (-2 : ℝ) by ring,
          ← Real.rpow_mul hy0.le, show (-2 : ℝ) * -(1 / 2) = 1 by ring, Real.rpow_one]
  have hderiv : ∀ z ∈ Ioo 0 Z,
      HasDerivWithinAt τ (-(1 / 2 : ℝ) * (1 + z) ^ (-(3 / 2 : ℝ))) (Ioo 0 Z) z :=
    fun z hz ↦ (inv_sqrt_deriv (by linarith [hz.1])).hasDerivWithinAt
  have hinj : InjOn τ (Ioo 0 Z) :=
    inv_sqrt_injOn.mono fun z hz ↦ by simp only [mem_Ioi]; linarith [hz.1]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
  rw [himg] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  have hpos : 0 < (1 + z) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith [hz.1]) _
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos]
  ring

/-- Change of variables `y = (1 + z)^(-1/2)` on `(0, 1)`. -/
lemma integral_Ioo_zero_one_eq_integral_Ioi_inv_sqrt (g : ℝ → ℝ) :
    ∫ y in Ioo (0 : ℝ) 1, g y =
      (1 / 2 : ℝ) * ∫ z in Ioi (0 : ℝ),
        (1 + z) ^ (-(3 / 2 : ℝ)) * g ((1 + z) ^ (-(1 / 2 : ℝ))) := by
  let τ : ℝ → ℝ := fun z ↦ (1 + z) ^ (-(1 / 2 : ℝ))
  have himg : τ '' Ioi 0 = Ioo (0 : ℝ) 1 := by
    ext y
    simp only [mem_image, mem_Ioi, mem_Ioo, τ]
    constructor
    · rintro ⟨z, hz0, rfl⟩
      have h1z : 1 < 1 + z := by linarith
      refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
      simpa using Real.rpow_lt_rpow_of_neg (z := -(1 / 2 : ℝ)) zero_lt_one h1z (by norm_num)
    · rintro ⟨hy0, hy1⟩
      refine ⟨y ^ (-2 : ℝ) - 1, ?_, ?_⟩
      · have h1 : 1 < y ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy0.le, Real.rpow_natCast]
          exact one_lt_inv₀ (sq_pos_of_pos hy0) |>.mpr (by nlinarith)
        linarith
      · rw [show 1 + (y ^ (-2 : ℝ) - 1) = y ^ (-2 : ℝ) by ring,
          ← Real.rpow_mul hy0.le, show (-2 : ℝ) * -(1 / 2) = 1 by ring, Real.rpow_one]
  have hderiv : ∀ z ∈ Ioi (0 : ℝ),
      HasDerivWithinAt τ (-(1 / 2 : ℝ) * (1 + z) ^ (-(3 / 2 : ℝ))) (Ioi 0) z :=
    fun z hz ↦ (inv_sqrt_deriv (by linarith [mem_Ioi.mp hz])).hasDerivWithinAt
  have hinj : InjOn τ (Ioi (0 : ℝ)) :=
    inv_sqrt_injOn.mono fun z hz ↦ by simp only [mem_Ioi] at hz ⊢; linarith
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj g
  rw [himg] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
  have hpos : 0 < (1 + z) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos]
  ring

/-! ### 3. Möbius Substitution on `(-1, 1)` -/

/-- Forward Möbius automorphism `(t₀ + y) / (1 + t₀ y)` of `[-1, 1]`. -/
def mobius (t₀ y : ℝ) : ℝ := (t₀ + y) / (1 + t₀ * y)

/-- Definitional expansion of `mobius`. -/
lemma mobius_def (t₀ y : ℝ) : mobius t₀ y = (t₀ + y) / (1 + t₀ * y) := by
  unfold mobius; rfl

/-- Inverse Möbius automorphism `(t - t₀) / (1 - t₀ t)` of `[-1, 1]`. -/
def mobiusInv (t₀ t : ℝ) : ℝ := (t - t₀) / (1 - t₀ * t)

/-- Definitional expansion of `mobiusInv`. -/
lemma mobiusInv_def (t₀ t : ℝ) : mobiusInv t₀ t = (t - t₀) / (1 - t₀ * t) := by
  unfold mobiusInv; rfl

/-- Positivity of `1 + t₀ * y` for `t₀ ∈ (-1, 1)` and `y ∈ [-1, 1]`. -/
lemma one_add_mul_pos_of_mem_Icc {t₀ y : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) : 0 < 1 + t₀ * y := by
  have h1 : |t₀ * y| ≤ |t₀| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t₀) (abs_le.mpr hy)
  have h2 : |t₀| < 1 := abs_lt.mpr ht₀
  linarith [(abs_lt.mp (lt_of_le_of_lt h1 h2)).1]

/-- Positivity of `1 - t₀ * t` for `t₀ ∈ (-1, 1)` and `t ∈ [-1, 1]`. -/
lemma one_sub_mul_pos_of_mem_Icc {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < 1 - t₀ * t := by
  have h := one_add_mul_pos_of_mem_Icc ht₀
    (show -t ∈ Icc (-1 : ℝ) 1 by constructor <;> linarith [ht.1, ht.2])
  linarith

private lemma mobius_mobiusInv {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : mobius t₀ (mobiusInv t₀ t) = t := by
  have hden1 : 1 - t₀ * t ≠ 0 := (one_sub_mul_pos_of_mem_Icc ht₀ ht).ne'
  have hc : 1 - t₀ ^ 2 ≠ 0 := by nlinarith [ht₀.1, ht₀.2]
  have hden2 : 1 + t₀ * ((t - t₀) / (1 - t₀ * t)) ≠ 0 := by
    rw [← mul_div_assoc, one_add_div hden1]
    have hnum : 1 - t₀ * t + t₀ * (t - t₀) = 1 - t₀ ^ 2 := by ring
    rw [hnum]
    exact div_ne_zero hc hden1
  simp only [mobius, mobiusInv]
  rw [div_eq_iff hden2]
  field_simp [hden1]
  ring

private lemma mobiusInv_mobius {t₀ y : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) : mobiusInv t₀ (mobius t₀ y) = y := by
  have hden1 : 1 + t₀ * y ≠ 0 := (one_add_mul_pos_of_mem_Icc ht₀ hy).ne'
  have hc : 1 - t₀ ^ 2 ≠ 0 := by nlinarith [ht₀.1, ht₀.2]
  have hden2 : 1 - t₀ * ((t₀ + y) / (1 + t₀ * y)) ≠ 0 := by
    rw [← mul_div_assoc, one_sub_div hden1]
    have hnum : 1 + t₀ * y - t₀ * (t₀ + y) = 1 - t₀ ^ 2 := by ring
    rw [hnum]
    exact div_ne_zero hc hden1
  simp only [mobius, mobiusInv]
  rw [div_eq_iff hden2]
  field_simp [hden1]
  ring

/-- Difference formula `mobius t₀ y - t₀ = (1 - t₀ ^ 2) * y / (1 + t₀ * y)`. -/
lemma mobius_sub {t₀ y : ℝ} (hden : 1 + t₀ * y ≠ 0) :
    mobius t₀ y - t₀ = (1 - t₀ ^ 2) * y / (1 + t₀ * y) := by
  simp only [mobius]
  field_simp
  ring

/-- Quadratic factor `1 - (mobius t₀ y) ^ 2 = (1 - t₀ ^ 2) * (1 - y ^ 2) / (1 + t₀ * y) ^ 2`. -/
lemma one_sub_mobius_sq {t₀ y : ℝ} (hden : 1 + t₀ * y ≠ 0) :
    1 - (mobius t₀ y) ^ 2 = (1 - t₀ ^ 2) * (1 - y ^ 2) / (1 + t₀ * y) ^ 2 := by
  simp only [mobius]
  field_simp
  ring

private lemma hasDerivAt_mobius {t₀ y : ℝ} (hden : 1 + t₀ * y ≠ 0) :
    HasDerivAt (mobius t₀) ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) y := by
  have hnum : HasDerivAt (fun w : ℝ ↦ t₀ + w) 1 y := by
    simpa using (hasDerivAt_id y).const_add t₀
  have hden' : HasDerivAt (fun w : ℝ ↦ 1 + t₀ * w) t₀ y := by
    simpa using ((hasDerivAt_id y).const_mul t₀).const_add 1
  have hq := hnum.div hden' hden
  have hfun : mobius t₀ = fun w : ℝ ↦ (t₀ + w) / (1 + t₀ * w) := rfl
  rw [hfun]
  convert hq using 1
  field_simp [hden]
  ring

private lemma mobius_strictMonoOn {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (mobius t₀) (Icc (-1 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have h1 : 0 < 1 + t₀ * y₁ := one_add_mul_pos_of_mem_Icc ht₀ hy₁
  have h2 : 0 < 1 + t₀ * y₂ := one_add_mul_pos_of_mem_Icc ht₀ hy₂
  have hc : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  have hdiff : mobius t₀ y₂ - mobius t₀ y₁ =
      (1 - t₀ ^ 2) * (y₂ - y₁) / ((1 + t₀ * y₂) * (1 + t₀ * y₁)) := by
    simp only [mobius]; field_simp; ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos hc (sub_pos.mpr hy₁₂)) (mul_pos h2 h1)

private lemma mobiusInv_mem_Icc {t₀ t : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Icc (-1 : ℝ) 1) : mobiusInv t₀ t ∈ Icc (-1 : ℝ) 1 := by
  have hden : 0 < 1 - t₀ * t := one_sub_mul_pos_of_mem_Icc ht₀ ht
  simp only [mobiusInv, mem_Icc]
  constructor
  · rw [le_div_iff₀ hden]; nlinarith [ht₀.1, ht₀.2, ht.1, ht.2]
  · rw [div_le_one hden]; nlinarith [ht₀.1, ht₀.2, ht.1, ht.2]

/-- Strict monotonicity of `mobiusInv t₀` on `[-1, 1]`. -/
lemma mobiusInv_strictMonoOn {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    StrictMonoOn (mobiusInv t₀) (Icc (-1 : ℝ) 1) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  have h1 : 0 < 1 - t₀ * t₁ := one_sub_mul_pos_of_mem_Icc ht₀ ht₁
  have h2 : 0 < 1 - t₀ * t₂ := one_sub_mul_pos_of_mem_Icc ht₀ ht₂
  have hc : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  have hdiff : mobiusInv t₀ t₂ - mobiusInv t₀ t₁ =
      (1 - t₀ ^ 2) * (t₂ - t₁) / ((1 - t₀ * t₂) * (1 - t₀ * t₁)) := by
    simp only [mobiusInv]
    rw [div_sub_div _ _ h2.ne' h1.ne']
    congr 1
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (mul_pos hc (sub_pos.mpr ht₁₂)) (mul_pos h2 h1)

/-- Endpoint value `mobiusInv t₀ (-1) = -1`. -/
lemma mobiusInv_neg_one {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    mobiusInv t₀ (-1) = -1 := by
  have h : 1 + t₀ ≠ 0 := by linarith [ht₀.1]
  simp only [mobiusInv, mul_neg, mul_one, sub_neg_eq_add]
  field_simp
  ring

/-- Endpoint value `mobiusInv t₀ 1 = 1`. -/
lemma mobiusInv_one {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) :
    mobiusInv t₀ 1 = 1 := by
  have h : 1 - t₀ ≠ 0 := by linarith [ht₀.2]
  simp only [mobiusInv, mul_one]
  exact div_self h

/-- Möbius change of variables on `(a, b) ⊆ [-1, 1]`. -/
lemma integral_Ioo_mobius {t₀ a b : ℝ} (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1)
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) (f : ℝ → ℝ) :
    ∫ t in Ioo a b, f t =
      ∫ y in Ioo (mobiusInv t₀ a) (mobiusInv t₀ b),
        ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2) * f (mobius t₀ y) := by
  have ha_mem : a ∈ Icc (-1 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hb_mem : b ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
  have hya : mobiusInv t₀ a ∈ Icc (-1 : ℝ) 1 := mobiusInv_mem_Icc ht₀ ha_mem
  have hyb : mobiusInv t₀ b ∈ Icc (-1 : ℝ) 1 := mobiusInv_mem_Icc ht₀ hb_mem
  have himg : mobius t₀ '' Ioo (mobiusInv t₀ a) (mobiusInv t₀ b) = Ioo a b := by
    ext t
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hy_mem : y ∈ Icc (-1 : ℝ) 1 := ⟨hya.1.trans hy1.le, hy2.le.trans hyb.2⟩
      have hm := mobius_strictMonoOn ht₀
      refine ⟨?_, ?_⟩
      · simpa [mobius_mobiusInv ht₀ ha_mem] using hm hya hy_mem hy1
      · simpa [mobius_mobiusInv ht₀ hb_mem] using hm hy_mem hyb hy2
    · rintro ⟨ht1, ht2⟩
      have ht_mem : t ∈ Icc (-1 : ℝ) 1 := ⟨ha.trans ht1.le, ht2.le.trans hb⟩
      have hmi := mobiusInv_strictMonoOn ht₀
      exact ⟨mobiusInv t₀ t, ⟨hmi ha_mem ht_mem ht1, hmi ht_mem hb_mem ht2⟩,
        mobius_mobiusInv ht₀ ht_mem⟩
  have hsub : Ioo (mobiusInv t₀ a) (mobiusInv t₀ b) ⊆ Icc (-1 : ℝ) 1 := fun y hy ↦
    ⟨hya.1.trans hy.1.le, hy.2.le.trans hyb.2⟩
  have hderiv : ∀ y ∈ Ioo (mobiusInv t₀ a) (mobiusInv t₀ b),
      HasDerivWithinAt (mobius t₀) ((1 - t₀ ^ 2) / (1 + t₀ * y) ^ 2)
        (Ioo (mobiusInv t₀ a) (mobiusInv t₀ b)) y := fun y hy ↦
    (hasDerivAt_mobius (one_add_mul_pos_of_mem_Icc ht₀ (hsub hy)).ne').hasDerivWithinAt
  have hinj : InjOn (mobius t₀) (Ioo (mobiusInv t₀ a) (mobiusInv t₀ b)) :=
    (mobius_strictMonoOn ht₀).injOn.mono hsub
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj f
  rw [himg] at hcov
  rw [hcov]
  refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
  have hc : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀.1, ht₀.2]
  have hden : 0 < (1 + t₀ * y) ^ 2 :=
    sq_pos_of_pos (one_add_mul_pos_of_mem_Icc ht₀ (hsub hy))
  rw [smul_eq_mul, abs_of_pos (div_pos hc hden)]

/-- Even-odd reflection splitting of an integral over `(-1, 1)`. -/
lemma integral_Ioo_neg_one_one_split {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (-1 : ℝ) 1)) :
    ∫ y in Ioo (-1 : ℝ) 1, g y =
      ∫ y in Ioo (0 : ℝ) 1, (g y + g (-y)) := by
  have hunion : Ioo (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioo 0 1 := by
    ext y; simp only [mem_Ioo, mem_Ioc, mem_union]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases h0 : y ≤ 0
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨lt_of_not_ge h0, h2⟩
    · rcases h with ⟨h1, h0⟩ | ⟨h0, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
  have hsplit : ∫ y in Ioo (-1 : ℝ) 1, g y =
      (∫ y in Ioo (-1 : ℝ) 0, g y) + ∫ y in Ioo (0 : ℝ) 1, g y := by
    have hdisj : Disjoint (Ioc (-1 : ℝ) 0) (Ioo 0 1) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by linarith [hx₁.2, hx₂.1]
    have hg1 : IntegrableOn g (Ioc (-1 : ℝ) 0) :=
      hg.mono_set (by rw [hunion]; exact subset_union_left)
    have hg2 : IntegrableOn g (Ioo (0 : ℝ) 1) :=
      hg.mono_set (by rw [hunion]; exact subset_union_right)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioo hg1 hg2, integral_Ioc_eq_integral_Ioo]
  have himg : (fun y : ℝ ↦ -y) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hEq⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy0⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Ioo 0 1) y :=
    fun y _ ↦ (hasDerivAt_id y).neg.hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ ↦ -y) (Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ neg_inj.mp h
  have hrefl : ∫ y in Ioo (-1 : ℝ) 0, g y = ∫ y in Ioo (0 : ℝ) 1, g (-y) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj g
    rw [himg] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ by simp
  have hg1 : IntegrableOn g (Ioo (0 : ℝ) 1) :=
    hg.mono_set fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩
  have hg2 : IntegrableOn (fun y : ℝ ↦ g (-y)) (Ioo (0 : ℝ) 1) := by
    have hgneg : IntegrableOn g (Ioo (-1 : ℝ) 0) :=
      hg.mono_set fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
    rw [← himg] at hgneg
    have hiff := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hderiv hinj g).mp hgneg
    refine hiff.congr_fun (fun y _ ↦ by simp) measurableSet_Ioo
  rw [hsplit, hrefl, integral_add hg1 hg2, add_comm]

/-! ### 4. Asymptotic Cancellation, Collar Decay, and Integrability Helpers -/

/-- Integrability of `y ↦ |y| ^ p` on `(-1, 1)` for `p > -1`. -/
lemma integrableOn_abs_rpow_Ioo {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioo (-1 : ℝ) 1) := by
  have hi : IntervalIntegrable (fun y : ℝ ↦ y ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h01 : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioo (0 : ℝ) 1) := by
    refine (hi.1.mono_set Ioo_subset_Ioc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hy.1]
  have himg : (fun y : ℝ ↦ -y) '' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, hEq⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy0⟩ ↦ ⟨-y, ⟨by linarith, by linarith⟩, neg_neg y⟩⟩
  have hderiv : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ ↦ -y) (-1) (Ioo 0 1) y :=
    fun y _ ↦ (hasDerivAt_id y).neg.hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ ↦ -y) (Ioo (0 : ℝ) 1) := fun _ _ _ _ h ↦ neg_inj.mp h
  have hneg : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioo (-1 : ℝ) 0) := by
    rw [← himg]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
      (fun y : ℝ ↦ |y| ^ p)).mpr ?_
    refine h01.congr_fun (fun y _ ↦ ?_) measurableSet_Ioo
    simp
  have hunion : Ioo (-1 : ℝ) 1 = Ioc (-1 : ℝ) 0 ∪ Ioo 0 1 := by
    ext y; simp only [mem_Ioo, mem_Ioc, mem_union]
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases h0 : y ≤ 0
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨lt_of_not_ge h0, h2⟩
    · rcases h with ⟨h1, h0⟩ | ⟨h0, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
  have hneg' : IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioc (-1 : ℝ) 0) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hneg
  rw [hunion]
  exact hneg'.union h01

/-- Integrability of `y ↦ y ^ p` on `(0, 1)` for `p > -1`. -/
lemma integrableOn_rpow_Ioo_zero_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ y ^ p) (Ioo (0 : ℝ) 1) :=
  (integrableOn_abs_rpow_Ioo hp).mono_set
      (fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦ ⟨by linarith [hy.1], hy.2⟩)
    |>.congr_fun (fun y (hy : y ∈ Ioo (0 : ℝ) 1) ↦ by simp [abs_of_pos hy.1]) measurableSet_Ioo

/-- Dominated convergence of `∫_{η(ε)}^1 f(y) dy` as `η(ε) → 0⁺`. -/
lemma tendsto_setIntegral_Ioo_zero_one {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1)) {η : ℝ → ℝ}
    (hη_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < η ε)
    (hη_lim : Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ y in Ioo (η ε) 1, f y) (𝓝[>] 0)
      (𝓝 (∫ y in Ioo (0 : ℝ) 1, f y)) := by
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ y in Ioo (η ε) 1, f y =
        ∫ y in Ioo (0 : ℝ) 1, (Ioo (η ε) 1).indicator f y := by
    filter_upwards [hη_pos] with ε hε
    have hsub : Ioo (η ε) 1 ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦ ⟨hε.trans hy.1, hy.2⟩
    symm
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
  refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖) ?_ ?_ hf.norm ?_
  · filter_upwards [hη_pos] with ε _
    exact (hf.aestronglyMeasurable.indicator measurableSet_Ioo)
  · filter_upwards with ε
    exact ae_of_all _ fun y ↦ norm_indicator_le_norm_self _ _
  · refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), η ε < y := hη_lim.eventually (gt_mem_nhds hy.1)
    exact tendsto_const_nhds.congr' <| hlt.mono fun ε hε ↦ by
      simp [indicator_of_mem (show y ∈ Ioo (η ε) 1 from ⟨hε, hy.2⟩)]

/-- Dominated convergence of `∫_0^{Z(ε)} f(z) dz` as `Z(ε) → ∞`. -/
lemma tendsto_setIntegral_Ioo_atTop {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    {Z : ℝ → ℝ} (hZ_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε)
    (hZ_lim : Tendsto Z (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε : ℝ ↦ ∫ z in Ioo 0 (Z ε), f z) (𝓝[>] 0)
      (𝓝 (∫ z in Ioi (0 : ℝ), f z)) := by
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∫ z in Ioo 0 (Z ε), f z =
        ∫ z in Ioi (0 : ℝ), (Ioo 0 (Z ε)).indicator f z := by
    filter_upwards [hZ_pos] with ε _
    have hsub : Ioo 0 (Z ε) ⊆ Ioi (0 : ℝ) := fun z hz ↦ hz.1
    symm
    rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right hsub]
  refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖) ?_ ?_ hf.norm ?_
  · filter_upwards with ε
    exact (hf.aestronglyMeasurable.indicator measurableSet_Ioo)
  · filter_upwards with ε
    exact ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ ?_
    have hgt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), z < Z ε := hZ_lim.eventually (eventually_gt_atTop z)
    exact tendsto_const_nhds.congr' <| hgt.mono fun ε hε ↦ by
      simp [indicator_of_mem (show z ∈ Ioo 0 (Z ε) from ⟨hz, hε⟩)]

/-- Convergence of punctured integrals `∫_{|t₀ - t| > ε} f(t) dt` for `f ∈ L¹(ℝ)`. -/
lemma tendsto_setIntegral_punctured_of_integrable {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : Integrable f volume) :
    Tendsto (fun ε : ℝ ↦ ∫ t in {t : ℝ | ε < |t₀ - t|}, f t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, f t)) := by
  have hev_eq : ∀ ε : ℝ,
      ∫ t in {t : ℝ | ε < |t₀ - t|}, f t =
        ∫ t : ℝ, ({t : ℝ | ε < |t₀ - t|}).indicator f t := fun ε ↦ by
    have hm : MeasurableSet {t : ℝ | ε < |t₀ - t|} :=
      measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
    rw [integral_indicator hm]
  simp_rw [hev_eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖) ?_ ?_ hf.norm ?_
  · refine Eventually.of_forall fun ε ↦ hf.aestronglyMeasurable.indicator ?_
    exact measurableSet_lt measurable_const (continuous_const.sub continuous_id).abs.measurable
  · exact Eventually.of_forall fun ε ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self _ _
  · refine ae_iff.mpr ?_
    have hnull : volume ({t₀} : Set ℝ) = 0 := Real.volume_singleton
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    simp only [mem_ofPred_eq] at ht
    by_contra hne
    have hpos : 0 < |t₀ - t| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    apply ht
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < |t₀ - t| :=
      (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hpos)
    exact tendsto_const_nhds.congr' <| hlt.mono fun ε hε ↦ by
      simp [indicator_of_mem (show t ∈ {t : ℝ | ε < |t₀ - t|} from hε)]

/-- Second-order symmetric cancellation
`ε^(-α) * (2 - (1 + a ε - b ε²)^(α/2) - (1 - a ε - b ε²)^(α/2)) → 0`. -/
lemma tendsto_eps_neg_rpow_mul_sym_sub {α : ℝ} (_hα0 : 0 < α) (hα2 : α < 2) (a b : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ (-α) *
      ((2 : ℝ) - (1 + a * ε - b * ε ^ 2) ^ (α / 2) - (1 - a * ε - b * ε ^ 2) ^ (α / 2)))
      (𝓝[>] 0) (𝓝 0) := by
  let gp : ℝ → ℝ := fun u ↦ 1 + a * u - b * u ^ 2
  let gm : ℝ → ℝ := fun u ↦ 1 - a * u - b * u ^ 2
  let φ : ℝ → ℝ := fun u ↦ (gp u) ^ (α / 2) + (gm u) ^ (α / 2)
  let φ' : ℝ → ℝ := fun u ↦
    (α / 2) * (gp u) ^ (α / 2 - 1) * (a - 2 * b * u) +
    (α / 2) * (gm u) ^ (α / 2 - 1) * (-a - 2 * b * u)
  have hgp_cont : Continuous gp := by fun_prop
  have hgm_cont : Continuous gm := by fun_prop
  have hgp_pos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < gp u :=
    hgp_cont.continuousAt.eventually (Ioi_mem_nhds (by simp [gp]))
  have hgm_pos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < gm u :=
    hgm_cont.continuousAt.eventually (Ioi_mem_nhds (by simp [gm]))
  have hgp_deriv : ∀ u : ℝ, HasDerivAt gp (a - 2 * b * u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).const_add 1
    have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (2 * b * u) u := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 u).const_mul b
    exact (h1.sub h2).congr_deriv (by ring)
  have hgm_deriv : ∀ u : ℝ, HasDerivAt gm (-a - 2 * b * u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - a * x) (-a) u := by
      simpa using ((hasDerivAt_id u).const_mul a).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (2 * b * u) u := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 u).const_mul b
    exact (h1.sub h2).congr_deriv (by ring)
  have hφ_deriv : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt φ (φ' u) u := by
    filter_upwards [hgp_pos, hgm_pos] with u hup hum
    have h1 := (Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hup.ne')).comp u (hgp_deriv u)
    have h2 := (Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hum.ne')).comp u (hgm_deriv u)
    have hfun : φ = (fun x ↦ x ^ (α / 2)) ∘ gp + (fun x ↦ x ^ (α / 2)) ∘ gm := rfl
    rw [hfun]
    exact (h1.add h2).congr_deriv (by simp [φ'])
  have hφ'_diff : DifferentiableAt ℝ φ' 0 := by
    have hd_gp : DifferentiableAt ℝ (fun u ↦ (gp u) ^ (α / 2 - 1)) 0 :=
      ((Real.hasDerivAt_rpow_const (p := α / 2 - 1) (Or.inl (by simp [gp]))).comp 0
        (hgp_deriv 0)).differentiableAt
    have hd_gm : DifferentiableAt ℝ (fun u ↦ (gm u) ^ (α / 2 - 1)) 0 :=
      ((Real.hasDerivAt_rpow_const (p := α / 2 - 1) (Or.inl (by simp [gm]))).comp 0
        (hgm_deriv 0)).differentiableAt
    have hd_lp : DifferentiableAt ℝ (fun u : ℝ ↦ a - 2 * b * u) 0 := by fun_prop
    have hd_lm : DifferentiableAt ℝ (fun u : ℝ ↦ -a - 2 * b * u) 0 := by fun_prop
    exact (((hd_gp.const_mul (α / 2)).mul hd_lp).add ((hd_gm.const_mul (α / 2)).mul hd_lm))
  have hφ'0 : φ' 0 = 0 := by simp [φ', gp, gm]
  have hbigo : φ' =O[𝓝 0] (fun u : ℝ ↦ u) := by
    simpa [hφ'0] using hφ'_diff.isBigO_sub
  rcases hbigo.bound with ⟨C₀, hC₀_ev⟩
  set C := max C₀ 0
  have hC0 : 0 ≤ C := le_max_right C₀ 0
  have hC_ev : ∀ᶠ u in 𝓝 (0 : ℝ), ‖φ' u‖ ≤ C * ‖u‖ :=
    hC₀_ev.mono fun u hu ↦ hu.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (norm_nonneg u))
  have hball_ev : ∀ᶠ u in 𝓝 (0 : ℝ), HasDerivAt φ (φ' u) u ∧ ‖φ' u‖ ≤ C * ‖u‖ :=
    hφ_deriv.and hC_ev
  rcases Metric.eventually_nhds_iff_ball.mp hball_ev with ⟨r, hr0, hr_spec⟩
  have hbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖ε ^ (-α) * ((2 : ℝ) - gp ε ^ (α / 2) - gm ε ^ (α / 2))‖ ≤ C * ε ^ (2 - α) := by
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) r :=
      eventually_nhdsWithin_iff.mpr <|
        Filter.Eventually.mono (Metric.ball_mem_nhds 0 hr0) fun ε hε hpos ↦
          ⟨mem_Ioi.mp hpos, by rwa [Real.dist_eq, sub_zero, abs_of_pos (mem_Ioi.mp hpos)] at hε⟩
    filter_upwards [hev] with ε hε
    have hIcc_sub : Icc (0 : ℝ) ε ⊆ ball 0 r := fun u hu ↦ by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt hε.2
    have hmv := (convex_Icc (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := φ') (C := C * ε)
      (fun u hu ↦ (hr_spec u (hIcc_sub hu)).1.hasDerivWithinAt)
      (fun u hu ↦ by
        have hle := (hr_spec u (hIcc_sub hu)).2
        simp only [Real.norm_eq_abs, abs_of_nonneg hu.1] at hle ⊢
        exact hle.trans (mul_le_mul_of_nonneg_left hu.2 hC0))
      ⟨le_rfl, hε.1.le⟩ ⟨hε.1.le, le_rfl⟩
    have hφ0 : φ 0 = 2 := by simp [φ, gp, gm]; norm_num
    simp only [hφ0, Real.norm_eq_abs, sub_zero, abs_of_pos hε.1] at hmv
    have hdiff_eq : ‖(2 : ℝ) - gp ε ^ (α / 2) - gm ε ^ (α / 2)‖ = ‖φ ε - 2‖ := by
      rw [show (2 : ℝ) - gp ε ^ (α / 2) - gm ε ^ (α / 2) = -(φ ε - 2) by simp [φ]; ring,
        norm_neg]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hε.1 _), hdiff_eq]
    have hpow : ε ^ (-α) * (C * ε * ε) = C * ε ^ (2 - α) := by
      calc ε ^ (-α) * (C * ε * ε) = C * (ε ^ (-α) * (ε ^ (2 : ℝ))) := by
            rw [Real.rpow_two]; ring
        _ = C * ε ^ (2 - α) := by
            rw [← Real.rpow_add hε.1, show -α + 2 = 2 - α by ring]
    exact (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hmv)
      (Real.rpow_nonneg hε.1.le _)).trans_eq hpow
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hcont0 : ContinuousAt (fun ε : ℝ ↦ ε ^ (2 - α)) 0 :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - α)).continuousAt
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : 2 - α ≠ 0)] using
        (hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simpa using h0.const_mul C
  exact squeeze_zero_norm' hbound hlim

/-- Decay of the `O(ε^(2 - α))` collar integral between the Möbius images of `t₀ ± ε`. -/
lemma tendsto_collar_integral {α t₀ K : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1) (hK : 0 ≤ K) (h : ℝ → ℝ)
    (hcont : ContinuousOn h (Ioo (0 : ℝ) 1))
    (hbound : ∀ y ∈ Ioo (0 : ℝ) 1, ‖h y‖ ≤ K * y ^ (-α)) :
    Tendsto (fun ε : ℝ ↦
      ∫ y in Ioo (min (ε / ((1 - t₀ ^ 2) + t₀ * ε)) (ε / ((1 - t₀ ^ 2) - t₀ * ε)))
                 (max (ε / ((1 - t₀ ^ 2) + t₀ * ε)) (ε / ((1 - t₀ ^ 2) - t₀ * ε))), h y)
      (𝓝[>] 0) (𝓝 0) := by
  set c := 1 - t₀ ^ 2
  have hc : 0 < c := by nlinarith [ht₀.1, ht₀.2]
  have ht_abs : |t₀| ≤ 1 := (abs_lt.mpr ht₀).le
  let yNeg : ℝ → ℝ := fun ε ↦ ε / (c + t₀ * ε)
  let yPos : ℝ → ℝ := fun ε ↦ ε / (c - t₀ * ε)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε < min (1 + t₀) (1 - t₀) ∧ ε < c / 2 ∧
      yNeg ε ∈ Ioo (0 : ℝ) 1 ∧ yPos ε ∈ Ioo (0 : ℝ) 1 ∧
      ε / (c + 1) ≤ min (yNeg ε) (yPos ε) ∧
      max (yNeg ε) (yPos ε) - min (yNeg ε) (yPos ε) ≤ (4 / c ^ 2) * ε ^ 2 := by
    have hδ : 0 < min (min (1 + t₀) (1 - t₀)) (min (c / 2) 1) :=
      lt_min (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])) (lt_min (by positivity) one_pos)
    have hev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ε ∈ Ioo (0 : ℝ) (min (min (1 + t₀) (1 - t₀)) (min (c / 2) 1)) :=
      eventually_nhdsWithin_iff.mpr <|
        Filter.Eventually.mono (Iio_mem_nhds hδ) fun ε hε hpos ↦ ⟨mem_Ioi.mp hpos, hε⟩
    filter_upwards [hev0] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < min (1 + t₀) (1 - t₀) := hε.2.trans_le (min_le_left _ _)
    have hεc : ε < c / 2 := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdn : 0 < c + t₀ * ε := by
      have : |t₀ * ε| ≤ 1 * (c / 2) := by
        rw [abs_mul]
        exact mul_le_mul ht_abs (le_of_lt (by rwa [abs_of_pos hε0]))
          (abs_nonneg _) one_pos.le
      linarith [(abs_le.mp this).1]
    have hdp : 0 < c - t₀ * ε := by
      have : |t₀ * ε| ≤ 1 * (c / 2) := by
        rw [abs_mul]
        exact mul_le_mul ht_abs (le_of_lt (by rwa [abs_of_pos hε0]))
          (abs_nonneg _) one_pos.le
      linarith [(abs_le.mp this).2]
    have hdn_le : c + t₀ * ε ≤ c + 1 := by nlinarith [ht₀.2]
    have hdp_le : c - t₀ * ε ≤ c + 1 := by nlinarith [ht₀.1]
    have hyN1 : yNeg ε < 1 := by
      rw [div_lt_one hdn]
      nlinarith [ht₀.1, ht₀.2, hε1.trans_le (min_le_right _ _)]
    have hyP1 : yPos ε < 1 := by
      rw [div_lt_one hdp]
      nlinarith [ht₀.1, ht₀.2, hε1.trans_le (min_le_left _ _)]
    have hy_min : ε / (c + 1) ≤ min (yNeg ε) (yPos ε) :=
      le_min (div_le_div_of_nonneg_left hε0.le hdn hdn_le)
        (div_le_div_of_nonneg_left hε0.le hdp hdp_le)
    have hdiff : |yPos ε - yNeg ε| ≤ (4 / c ^ 2) * ε ^ 2 := by
      have heq : yPos ε - yNeg ε = 2 * t₀ * ε ^ 2 / ((c - t₀ * ε) * (c + t₀ * ε)) := by
        simp only [yPos, yNeg]
        rw [div_sub_div _ _ hdp.ne' hdn.ne']
        congr 1
        ring
      rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hdp hdn),
        abs_of_nonneg (sq_nonneg ε), abs_of_pos two_pos]
      have hnum : 2 * |t₀| * ε ^ 2 ≤ 2 * ε ^ 2 := by nlinarith [sq_nonneg ε]
      have hden_ge : c ^ 2 / 2 ≤ (c - t₀ * ε) * (c + t₀ * ε) := by
        have h1 : (c - t₀ * ε) * (c + t₀ * ε) = c ^ 2 - t₀ ^ 2 * ε ^ 2 := by ring
        have h2 : t₀ ^ 2 * ε ^ 2 ≤ c ^ 2 / 4 := by
          have ht2 : t₀ ^ 2 ≤ 1 := by nlinarith [ht₀.1, ht₀.2]
          nlinarith [sq_nonneg t₀, sq_nonneg ε]
        nlinarith [sq_nonneg c]
      calc 2 * |t₀| * ε ^ 2 / ((c - t₀ * ε) * (c + t₀ * ε))
          ≤ 2 * ε ^ 2 / (c ^ 2 / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden_ge
        _ = (4 / c ^ 2) * ε ^ 2 := by field_simp; ring
    have hmax_min : max (yNeg ε) (yPos ε) - min (yNeg ε) (yPos ε) = |yPos ε - yNeg ε| := by
      rcases le_total (yNeg ε) (yPos ε) with h | h
      · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      · rw [max_eq_left h, min_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    refine ⟨hε0, hε1, hεc, ⟨div_pos hε0 hdn, hyN1⟩, ⟨div_pos hε0 hdp, hyP1⟩, hy_min,
      hmax_min.symm ▸ hdiff⟩
  have hnorm_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖∫ y in Ioo (min (yNeg ε) (yPos ε)) (max (yNeg ε) (yPos ε)), h y‖ ≤
        K * (c + 1) ^ α * (4 / c ^ 2) * ε ^ (2 - α) := by
    filter_upwards [hev] with ε ⟨hε0, _, _, hyN, hyP, hy_min, hdiff⟩
    set m := min (yNeg ε) (yPos ε)
    set M := max (yNeg ε) (yPos ε)
    have hm0 : 0 < m := lt_min hyN.1 hyP.1
    have hM1 : M < 1 := max_lt hyN.2 hyP.2
    have hmM : m ≤ M := min_le_max
    have hIcc_sub : Icc m M ⊆ Ioo (0 : ℝ) 1 := fun y hy ↦ ⟨hm0.trans_le hy.1, hy.2.trans_lt hM1⟩
    have hcont_Icc : ContinuousOn h (Icc m M) := hcont.mono hIcc_sub
    have hle_on : ∀ y ∈ Ioo m M, ‖h y‖ ≤ K * (c + 1) ^ α * ε ^ (-α) := fun y hy ↦ by
      have hy01 : y ∈ Ioo (0 : ℝ) 1 := hIcc_sub ⟨hy.1.le, hy.2.le⟩
      have hmy : ε / (c + 1) ≤ y := hy_min.trans hy.1.le
      have hrpow : y ^ (-α) ≤ (ε / (c + 1)) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hε0 (by linarith)) hmy (by linarith)
      have heq : (ε / (c + 1)) ^ (-α) = (c + 1) ^ α * ε ^ (-α) := by
        rw [Real.div_rpow hε0.le (by linarith), Real.rpow_neg hε0.le,
          Real.rpow_neg (by linarith : 0 ≤ c + 1)]
        field_simp
      calc ‖h y‖ ≤ K * y ^ (-α) := hbound y hy01
        _ ≤ K * ((c + 1) ^ α * ε ^ (-α)) :=
            mul_le_mul_of_nonneg_left (hrpow.trans_eq heq) hK
        _ = K * (c + 1) ^ α * ε ^ (-α) := by ring
    have hmeas : volume.real (Ioo m M) = M - m := by
      rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hmM)]
    calc ‖∫ y in Ioo m M, h y‖
        ≤ ∫ y in Ioo m M, ‖h y‖ := norm_integral_le_integral_norm _
      _ ≤ (K * (c + 1) ^ α * ε ^ (-α)) * volume.real (Ioo m M) := by
            have := setIntegral_mono_on
              ((hcont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).norm)
              ((continuousOn_const (c := K * (c + 1) ^ α * ε ^ (-α))).integrableOn_Icc
                (μ := volume) |>.mono_set Ioo_subset_Icc_self)
              measurableSet_Ioo hle_on
            simpa [setIntegral_const, smul_eq_mul, mul_comm] using this
      _ = K * (c + 1) ^ α * ε ^ (-α) * (M - m) := by rw [hmeas]
      _ ≤ K * (c + 1) ^ α * ε ^ (-α) * ((4 / c ^ 2) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = K * (c + 1) ^ α * (4 / c ^ 2) * ε ^ (2 - α) := by
            have : ε ^ (-α) * ε ^ 2 = ε ^ (2 - α) := by
              rw [← Real.rpow_two ε, ← Real.rpow_add hε0, show -α + 2 = 2 - α by ring]
            calc K * (c + 1) ^ α * ε ^ (-α) * ((4 / c ^ 2) * ε ^ 2)
                = K * (c + 1) ^ α * (4 / c ^ 2) * (ε ^ (-α) * ε ^ 2) := by ring
              _ = K * (c + 1) ^ α * (4 / c ^ 2) * ε ^ (2 - α) := by rw [this]
  have hlim : Tendsto (fun ε : ℝ ↦ K * (c + 1) ^ α * (4 / c ^ 2) * ε ^ (2 - α))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont0 : ContinuousAt (fun ε : ℝ ↦ ε ^ (2 - α)) 0 :=
      (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 - α)).continuousAt
    have h0 : Tendsto (fun ε : ℝ ↦ ε ^ (2 - α)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : 2 - α ≠ 0)] using
        (hcont0.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
    simpa using h0.const_mul (K * (c + 1) ^ α * (4 / c ^ 2))
  exact squeeze_zero_norm' hnorm_bound hlim

/-- Integrability and evaluation of `∫_{|t₀ - t| > ε} |t₀ - t|^(-(1 + α)) dt`. -/
lemma integral_compl_ball_rpow_real {t₀ α ε : ℝ} (hα0 : 0 < α) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ |t₀ - t| ^ (-(1 + α))) {t : ℝ | ε < |t₀ - t|} ∧
      ∫ t in {t : ℝ | ε < |t₀ - t|}, |t₀ - t| ^ (-(1 + α)) = (2 / α) * ε ^ (-α) := by
  have hint_pos : IntegrableOn (fun r : ℝ ↦ r ^ (-(1 + α))) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hε
  have hval_pos : ∫ r in Ioi ε, r ^ (-(1 + α)) = (1 / α) * ε ^ (-α) := by
    have h := integral_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) hε
    rw [show -(1 + α) + 1 = -α by ring] at h
    rw [h]
    ring
  have hset : {t : ℝ | ε < |t₀ - t|} = Iio (t₀ - ε) ∪ Ioi (t₀ + ε) := by
    ext t
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
    · rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have himg_r : (fun r : ℝ ↦ t₀ + r) '' Ioi ε = Ioi (t₀ + ε) := by
    ext t; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨r, hr, hEq⟩ ↦ hEq ▸ by linarith, fun ht ↦ ⟨t - t₀, by linarith, by ring⟩⟩
  have himg_l : (fun r : ℝ ↦ t₀ - r) '' Ioi ε = Iio (t₀ - ε) := by
    ext t; simp only [mem_image, mem_Ioi, mem_Iio]
    exact ⟨fun ⟨r, hr, hEq⟩ ↦ hEq ▸ by linarith, fun ht ↦ ⟨t₀ - t, by linarith, by ring⟩⟩
  have hderiv_r : ∀ r ∈ Ioi ε, HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Ioi ε) r :=
    fun r _ ↦ (hasDerivAt_id r).const_add t₀ |>.hasDerivWithinAt
  have hderiv_l : ∀ r ∈ Ioi ε, HasDerivWithinAt (fun r : ℝ ↦ t₀ - r) (-1) (Ioi ε) r :=
    fun r _ ↦ ((hasDerivAt_id r).const_sub t₀).hasDerivWithinAt
  have hinj_r : InjOn (fun r : ℝ ↦ t₀ + r) (Ioi ε) := fun _ _ _ _ h ↦ add_left_cancel h
  have hinj_l : InjOn (fun r : ℝ ↦ t₀ - r) (Ioi ε) := fun _ _ _ _ h ↦ sub_right_injective h
  have hint_r : IntegrableOn (fun t : ℝ ↦ |t₀ - t| ^ (-(1 + α))) (Ioi (t₀ + ε)) := by
    rw [← himg_r]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv_r hinj_r
      (fun t ↦ |t₀ - t| ^ (-(1 + α)))).mpr ?_
    refine hint_pos.congr_fun (fun r (hr : ε < r) ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos (hε.trans hr)]
  have hint_l : IntegrableOn (fun t : ℝ ↦ |t₀ - t| ^ (-(1 + α))) (Iio (t₀ - ε)) := by
    rw [← himg_l]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv_l hinj_l
      (fun t ↦ |t₀ - t| ^ (-(1 + α)))).mpr ?_
    refine hint_pos.congr_fun (fun r (hr : ε < r) ↦ ?_) measurableSet_Ioi
    simp [abs_of_pos (hε.trans hr)]
  have hval_r : ∫ t in Ioi (t₀ + ε), |t₀ - t| ^ (-(1 + α)) = (1 / α) * ε ^ (-α) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_r hinj_r
      (fun t : ℝ ↦ |t₀ - t| ^ (-(1 + α)))
    rw [himg_r] at hcov
    rw [hcov, ← hval_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : ε < r) ↦ ?_
    simp [abs_of_pos (hε.trans hr)]
  have hval_l : ∫ t in Iio (t₀ - ε), |t₀ - t| ^ (-(1 + α)) = (1 / α) * ε ^ (-α) := by
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_l hinj_l
      (fun t : ℝ ↦ |t₀ - t| ^ (-(1 + α)))
    rw [himg_l] at hcov
    rw [hcov, ← hval_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : ε < r) ↦ ?_
    simp [abs_of_pos (hε.trans hr)]
  have hdisj : Disjoint (Iio (t₀ - ε)) (Ioi (t₀ + ε)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [mem_Iio.mp ht1, mem_Ioi.mp ht2]
  rw [hset]
  refine ⟨hint_l.union hint_r, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Ioi hint_l hint_r, hval_l, hval_r]
  ring

end DydaOneDimCore

end Papers.arxiv_2406_11708
