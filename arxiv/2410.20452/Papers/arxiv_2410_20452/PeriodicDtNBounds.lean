module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_20452.CrestAsymptotics
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.ConormalSubcritical
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.ConormalAsymptotics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Dirichlet-to-Neumann Linearity, Conormal Existence, and $O(1)$ Bounds

This module establishes pointwise linearity (`HasPeriodicDtN` under addition, subtraction,
constant shifts, and $2\pi$-periodic matching on $(-\pi, \pi)$), pointwise existence and
asymptotic behavior of $K_\infty R = \mathrm{periodicDtN}\, R$ for `IsConormalPeriodicRem R α`
across subcritical ($\alpha \in (0, 1)$), critical ($\alpha = 1$), and supercritical
($\alpha > 1$) regimes, and the uniform punctured-neighborhood $O(1)$ bound
`periodicDtN_isBigO_one_of_isConormalPeriodicRem` for $\alpha > 1$. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20452.hasPeriodicDtN_add_of_periodic`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_sub_of_periodic`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_add_of_rem`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_sub_of_rem`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_const_add_iff`,
  `Papers.arxiv_2410_20452.periodicDtN_const_add`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_congr_periodic_eqOn`,
  `Papers.arxiv_2410_20452.periodicDtN_congr_periodic_eqOn`:
  algebraic and invariance properties of `HasPeriodicDtN` and `periodicDtN`.
* `Papers.arxiv_2410_20452.exists_hasPeriodicDtN_of_isConormalPeriodicRem`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_and_isLittleO_of_rem_lt_one`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_and_isLittleO_log_of_rem_one`,
  `Papers.arxiv_2410_20452.hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo`:
  conormal pointwise $K_\infty$ existence and asymptotic extraction wrappers.
* `Papers.arxiv_2410_20452.periodicDtN_isBigO_one_of_isConormalPeriodicRem`:
  punctured-neighborhood $O(1)$ bound on `periodicDtN R` when `IsConormalPeriodicRem R α` holds
  with `1 < α`.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Operator linearity and conormal remainder $K_\infty$ asymptotic bounds supporting Theorem 1 and
    Theorem 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_20452

open scoped Topology
open MeasureTheory PaperLib.MeasureTheory Filter Set Asymptotics

/-! ### 1. Periodic Integrability and `HasPeriodicDtN` Linearity -/

section PeriodicDtNAlgebra

private lemma integrableOn_add_const_Ioo {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi)) (u : ℝ) :
    IntegrableOn (fun t : ℝ ↦ g (u + t)) (Ioo (-Real.pi) Real.pi) := by
  have hbase : IntervalIntegrable g volume (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [show (-Real.pi) + 2 * Real.pi = Real.pi by ring]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr hint)
  have hper_int := (hper.intervalIntegrable Real.two_pi_pos.ne' hbase (-Real.pi + u)
    (Real.pi + u)).comp_add_right u
  have hcomp : IntegrableOn (fun t : ℝ ↦ g (t + u)) (Ioo (-Real.pi) Real.pi) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    simpa [add_comm] using hper_int
  refine hcomp.congr_fun (fun t _ ↦ by dsimp only; rw [add_comm]) measurableSet_Ioo

private lemma exists_cot_half_bound_Icc :
    ∃ C_cot : ℝ, 0 ≤ C_cot ∧ ∀ t ∈ Icc (-Real.pi) Real.pi, t ≠ 0 →
      |Real.cot (t / 2)| ≤ 2 * |t|⁻¹ + C_cot := by
  have hsub : Icc (-Real.pi) Real.pi ⊆ Ioo (-(2 * Real.pi)) (2 * Real.pi) := fun _ ht ↦
    ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_isMaxOn
    ⟨0, ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩⟩
    (continuous_abs.comp_continuousOn (contDiffOn_cotHalfSubInv.continuousOn.mono hsub))
  set M_cot := |cotHalfSubInv z₀|
  refine ⟨2 * M_cot, by positivity, fun t ht ht0 ↦ ?_⟩
  have hle : |cotHalfSubInv t| ≤ M_cot := hz₀ ht
  rw [cotHalfSubInv_of_ne_zero ht0] at hle
  have hinv_eq : |1 / t| = |t|⁻¹ := by rw [one_div, abs_inv]
  have hhalf : |(1 / 2 : ℝ) * Real.cot (t / 2)| ≤ M_cot + |t|⁻¹ := by
    calc |(1 / 2 : ℝ) * Real.cot (t / 2)|
        = |((1 / 2 : ℝ) * Real.cot (t / 2) - 1 / t) + 1 / t| := by ring_nf
      _ ≤ |(1 / 2 : ℝ) * Real.cot (t / 2) - 1 / t| + |1 / t| :=
          abs_add_le ((1 / 2 : ℝ) * Real.cot (t / 2) - 1 / t) (1 / t)
      _ ≤ M_cot + |t|⁻¹ := by rw [hinv_eq]; exact add_le_add hle le_rfl
  rw [abs_mul, abs_of_pos (by norm_num)] at hhalf
  linarith

private lemma integrableOn_mul_cot_annulus {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hint : IntegrableOn g (Ioo (-Real.pi) Real.pi)) (u : ℝ) {η : ℝ} (hη : 0 < η) :
    IntegrableOn (fun t : ℝ ↦ g (u + t) * Real.cot (t / 2))
      {t : ℝ | η < |t| ∧ |t| < Real.pi} := by
  have hshift := integrableOn_add_const_Ioo hper hint u
  have hsub : {t : ℝ | η < |t| ∧ |t| < Real.pi} ⊆ Ioo (-Real.pi) Real.pi := fun _ ht ↦
    abs_lt.mp ht.2
  obtain ⟨C_cot, -, hcot_bd⟩ := exists_cot_half_bound_Icc
  set M := 2 * η⁻¹ + C_cot
  have hmeas_cot : AEStronglyMeasurable (fun t : ℝ ↦ Real.cot (t / 2))
      (volume.restrict {t : ℝ | η < |t| ∧ |t| < Real.pi}) := by
    rw [show (fun t : ℝ ↦ Real.cot (t / 2)) = fun t ↦ Real.cos (t / 2) / Real.sin (t / 2) from
      funext fun t ↦ Real.cot_eq_cos_div_sin (t / 2)]
    exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).measurable.div
      (Real.continuous_sin.comp (continuous_id.div_const 2)).measurable).aestronglyMeasurable
  refine ((hshift.mono_set hsub).norm.mul_const M).mono'
    (((hshift.mono_set hsub).aestronglyMeasurable).mul hmeas_cot) ?_
  filter_upwards [ae_restrict_mem
    ((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).measurableSet] with t ht
  have ht0 : t ≠ 0 := abs_pos.mp (hη.trans ht.1)
  have ht_icc : t ∈ Icc (-Real.pi) Real.pi := abs_le.mp ht.2.le
  have hle_cot : |Real.cot (t / 2)| ≤ M := (hcot_bd t ht_icc ht0).trans
    (add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hη ht.1.le) (by norm_num)) le_rfl)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hle_cot (abs_nonneg _)

/-- Additivity of `HasPeriodicDtN` for `2π`-periodic functions with `L^1(-π, π)` derivatives
whose derivatives add almost everywhere. -/
theorem hasPeriodicDtN_add_of_periodic {f g : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf_int : IntegrableOn (deriv f) (Ioo (-Real.pi) Real.pi))
    (hg_int : IntegrableOn (deriv g) (Ioo (-Real.pi) Real.pi))
    (hf : HasPeriodicDtN f u L₁) (hg : HasPeriodicDtN g u L₂)
    (hderiv : deriv (fun x ↦ f x + g x) =ᵐ[volume] fun x ↦ deriv f x + deriv g x) :
    HasPeriodicDtN (fun x ↦ f x + g x) u (L₁ + L₂) := by
  rw [hasPeriodicDtN_def] at hf hg ⊢
  rw [show -(L₁ + L₂) = -L₁ + -L₂ by ring]
  refine (HasPeriodicHilbertPV.add hf hg
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hη ↦
      integrableOn_mul_cot_annulus (periodic_deriv_of_periodic hf_per) hf_int u hη)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hη ↦
      integrableOn_mul_cot_annulus (periodic_deriv_of_periodic hg_per) hg_int u hη)).congr_ae
    hderiv.symm

/-- Subtractivity of `HasPeriodicDtN` for `2π`-periodic functions with `L^1(-π, π)` derivatives
whose derivatives subtract almost everywhere. -/
theorem hasPeriodicDtN_sub_of_periodic {f g : ℝ → ℝ} {u L₁ L₂ : ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf_int : IntegrableOn (deriv f) (Ioo (-Real.pi) Real.pi))
    (hg_int : IntegrableOn (deriv g) (Ioo (-Real.pi) Real.pi))
    (hf : HasPeriodicDtN f u L₁) (hg : HasPeriodicDtN g u L₂)
    (hderiv : deriv (fun x ↦ f x - g x) =ᵐ[volume] fun x ↦ deriv f x - deriv g x) :
    HasPeriodicDtN (fun x ↦ f x - g x) u (L₁ - L₂) := by
  rw [hasPeriodicDtN_def] at hf hg ⊢
  rw [show -(L₁ - L₂) = -L₁ - -L₂ by ring]
  refine (HasPeriodicHilbertPV.sub hf hg
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hη ↦
      integrableOn_mul_cot_annulus (periodic_deriv_of_periodic hf_per) hf_int u hη)
    (Filter.Eventually.mono self_mem_nhdsWithin fun _ hη ↦
      integrableOn_mul_cot_annulus (periodic_deriv_of_periodic hg_per) hg_int u hη)).congr_ae
    hderiv.symm

private lemma ae_eq_of_periodic_ae_eq_Ioo' {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hfg : f =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] g) : f =ᵐ[volume] g :=
  (ae_eq_periodicSymmExt_of_periodic hf hfg).trans
    (ae_eq_periodicSymmExt_of_periodic hg EventuallyEq.rfl).symm

/-- Additivity of `HasPeriodicDtN` on two periodic conormal remainders (of arbitrary orders). -/
theorem hasPeriodicDtN_add_of_rem {f g : ℝ → ℝ} {α₁ α₂ u L₁ L₂ : ℝ}
    (hf_rem : IsConormalPeriodicRem f α₁) (hg_rem : IsConormalPeriodicRem g α₂)
    (hf : HasPeriodicDtN f u L₁) (hg : HasPeriodicDtN g u L₂) :
    HasPeriodicDtN (fun x ↦ f x + g x) u (L₁ + L₂) := by
  rw [isConormalPeriodicRem_iff] at hf_rem hg_rem
  rcases hf_rem with ⟨hf_per, _, _, hf_cd1, _, hf_int, _, _⟩
  rcases hg_rem with ⟨hg_per, _, _, hg_cd1, _, hg_int, _, _⟩
  have hU : IsOpen (Ioo (-Real.pi) Real.pi \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hderiv : deriv (fun x ↦ f x + g x) =ᵐ[volume] fun x ↦ deriv f x + deriv g x := by
    refine ae_eq_of_periodic_ae_eq_Ioo' (periodic_deriv_of_periodic (hf_per.add hg_per))
      ((periodic_deriv_of_periodic hf_per).add (periodic_deriv_of_periodic hg_per)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hy0
    change deriv (f + g) y = _
    exact deriv_add
      ((hf_cd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ⟨hy, hy0⟩))
      ((hg_cd1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds ⟨hy, hy0⟩))
  exact hasPeriodicDtN_add_of_periodic hf_per hg_per hf_int hg_int hf hg hderiv

/-- Subtractivity of `HasPeriodicDtN` on two periodic conormal remainders (of arbitrary orders). -/
theorem hasPeriodicDtN_sub_of_rem {f g : ℝ → ℝ} {α₁ α₂ u L₁ L₂ : ℝ}
    (hf_rem : IsConormalPeriodicRem f α₁) (hg_rem : IsConormalPeriodicRem g α₂)
    (hf : HasPeriodicDtN f u L₁) (hg : HasPeriodicDtN g u L₂) :
    HasPeriodicDtN (fun x ↦ f x - g x) u (L₁ - L₂) := by
  simpa only [sub_eq_add_neg] using hasPeriodicDtN_add_of_rem hf_rem hg_rem.neg hf hg.neg

/-- Adding a constant `c₀` leaves `HasPeriodicDtN` invariant. -/
theorem hasPeriodicDtN_const_add_iff {c₀ : ℝ} {f : ℝ → ℝ} {u L : ℝ} :
    HasPeriodicDtN (fun x ↦ c₀ + f x) u L ↔ HasPeriodicDtN f u L := by
  have hderiv : deriv (fun x ↦ c₀ + f x) =ᵐ[volume] deriv f :=
    Eventually.of_forall fun x ↦ deriv_const_add c₀
  exact ⟨fun h ↦ h.congr_ae_deriv hderiv, fun h ↦ h.congr_ae_deriv hderiv.symm⟩

/-- Adding a constant `c₀` leaves `periodicDtN` invariant. -/
theorem periodicDtN_const_add (c₀ : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    periodicDtN (fun x ↦ c₀ + f x) u = periodicDtN f u := by
  have hderiv : deriv (fun x ↦ c₀ + f x) =ᵐ[volume] deriv f :=
    Eventually.of_forall fun x ↦ deriv_const_add c₀
  rw [periodicDtN_def, periodicDtN_def, periodicHilbertPV_congr_ae hderiv]

/-- Two `2π`-periodic functions agreeing on `(-π, π)` have almost everywhere equal derivatives
and therefore identical `HasPeriodicDtN`. -/
theorem hasPeriodicDtN_congr_periodic_eqOn {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hfg : EqOn f g (Ioo (-Real.pi) Real.pi)) (u L : ℝ) :
    HasPeriodicDtN f u L ↔ HasPeriodicDtN g u L := by
  have hderiv : deriv f =ᵐ[volume] deriv g := by
    refine ae_eq_of_periodic_ae_eq_Ioo' (periodic_deriv_of_periodic hf)
      (periodic_deriv_of_periodic hg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hev : f =ᶠ[𝓝 y] g :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz ↦ hfg hz
    exact hev.deriv_eq
  exact ⟨fun h ↦ h.congr_ae_deriv hderiv, fun h ↦ h.congr_ae_deriv hderiv.symm⟩

/-- Two `2π`-periodic functions agreeing on `(-π, π)` have identical `periodicDtN` everywhere. -/
theorem periodicDtN_congr_periodic_eqOn {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (hfg : EqOn f g (Ioo (-Real.pi) Real.pi)) (u : ℝ) :
    periodicDtN f u = periodicDtN g u := by
  have hderiv : deriv f =ᵐ[volume] deriv g := by
    refine ae_eq_of_periodic_ae_eq_Ioo' (periodic_deriv_of_periodic hf)
      (periodic_deriv_of_periodic hg) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hev : f =ᶠ[𝓝 y] g :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hy) fun _ hz ↦ hfg hz
    exact hev.deriv_eq
  rw [periodicDtN_def, periodicDtN_def, periodicHilbertPV_congr_ae hderiv]

end PeriodicDtNAlgebra

/-! ### 2. Conormal `K_∞` Existence Wrappers and Supercritical $O(1)$ Bound -/

section ConormalDtN

/-- Subcritical conormal $K_\infty$ asymptotic bound: if `α ∈ (0, 1)` and
`IsConormalPeriodicRem R α`, then `R` has `HasPeriodicDtN` on a punctured neighborhood of `0`
and `periodicDtN R =o[𝓝[≠] 0] fun u ↦ |u| ^ (α - 1)`. -/
theorem hasPeriodicDtN_and_isLittleO_of_rem_lt_one {R : ℝ → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hR : IsConormalPeriodicRem R α) :
    ∃ δ₀ > 0, (∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L) ∧
      (periodicDtN R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (α - 1)) := by
  rw [isConormalPeriodicRem_iff] at hR
  rcases hR with ⟨hper, _, _, _, hmeas, hint, _, hcon⟩
  exact exists_hasPeriodicDtN_and_isLittleO_of_hasConormalOrder_lt_one
    hα hcon hmeas (periodic_deriv_of_periodic hper) hint

/-- Critical conormal $K_\infty$ asymptotic bound: if `IsConormalPeriodicRem R 1`, then `R` has
`HasPeriodicDtN` on a punctured neighborhood of `0` and
`periodicDtN R =o[𝓝[≠] 0] fun u ↦ Real.log |u|`. -/
theorem hasPeriodicDtN_and_isLittleO_log_of_rem_one {R : ℝ → ℝ}
    (hR : IsConormalPeriodicRem R 1) :
    ∃ δ₀ > 0, (∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L) ∧
      (periodicDtN R =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u|) := by
  rw [isConormalPeriodicRem_iff] at hR
  rcases hR with ⟨hper, _, _, _, hmeas, hint, _, hcon⟩
  exact exists_hasPeriodicDtN_and_isLittleO_log_of_hasConormalOrder_one
    hcon hmeas (periodic_deriv_of_periodic hper) hint

/-- Supercritical conormal $K_\infty$ symmetric asymptotic bound: if `α ∈ (1, 3)` and
`IsConormalPeriodicRem R α`, then `R` has `HasPeriodicDtN` at `0` and on a punctured neighborhood
of `0`, and `(1 / 2) * (periodicDtN R u + periodicDtN R (-u)) - periodicDtN R 0 = o(|u| ^ (α - 1))`
along `𝓝[≠] 0`. -/
theorem hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo {R : ℝ → ℝ} {α : ℝ}
    (hα : α ∈ Ioo (1 : ℝ) 3) (hR : IsConormalPeriodicRem R α) :
    (∃ L₀, HasPeriodicDtN R 0 L₀) ∧
    (∃ δ₀ > 0, ∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L) ∧
    ((fun u : ℝ ↦ (1 / 2) * (periodicDtN R u + periodicDtN R (-u)) - periodicDtN R 0)
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (α - 1)) := by
  rw [isConormalPeriodicRem_iff] at hR
  rcases hR with ⟨hper, _, _, _, hmeas, hint, _, hcon⟩
  exact exists_hasPeriodicDtN_and_symm_isLittleO_of_hasConormalOrder_Ioo
    hα hcon hmeas (periodic_deriv_of_periodic hper) hint

/-- Any `IsConormalPeriodicRem R α` with `0 < α` admits pointwise `HasPeriodicDtN` on a
punctured neighborhood of `0`. -/
theorem exists_hasPeriodicDtN_of_isConormalPeriodicRem {R : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (hR : IsConormalPeriodicRem R α) :
    ∃ δ₀ > 0, ∀ u ∈ Ioo (-δ₀) δ₀ \ {0}, ∃ L, HasPeriodicDtN R u L := by
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · obtain ⟨δ₀, hδ₀, hEx, _⟩ := hasPeriodicDtN_and_isLittleO_of_rem_lt_one ⟨hα, hlt⟩ hR
    exact ⟨δ₀, hδ₀, hEx⟩
  · obtain ⟨δ₀, hδ₀, hEx, _⟩ := hasPeriodicDtN_and_isLittleO_log_of_rem_one hR
    exact ⟨δ₀, hδ₀, hEx⟩
  · set α' := min α 2
    have hα' : α' ∈ Ioo (1 : ℝ) 3 :=
      ⟨lt_min hgt (by norm_num), (min_le_right α 2).trans_lt (by norm_num)⟩
    exact (hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo hα' (hR.of_le (min_le_left α 2))).2.1

private lemma measurableSet_annulus_lt (a b : ℝ) : MeasurableSet {t : ℝ | a < |t| ∧ |t| < b} :=
  (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet

/-- For any `α > 1`, if `R` satisfies `IsConormalPeriodicRem R α`, then `periodicDtN R` is
bounded (`O(1)`) on a punctured neighborhood of `0`. -/
theorem periodicDtN_isBigO_one_of_isConormalPeriodicRem {R : ℝ → ℝ} {α : ℝ}
    (hα : 1 < α) (hR : IsConormalPeriodicRem R α) :
    periodicDtN R =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
  have hα' : (1 : ℝ) < min α 2 := lt_min hα (by norm_num)
  have hα'_lt3 : min α 2 < 3 := (min_le_right α 2).trans_lt (by norm_num)
  have hR' : IsConormalPeriodicRem R (min α 2) := hR.of_le (min_le_left α 2)
  set α' := min α 2
  rw [isConormalPeriodicRem_iff] at hR'
  rcases hR' with ⟨hper_R, _, _, _, hmeas, hint, _, hcon⟩
  have hper_dR : Function.Periodic (deriv R) (2 * Real.pi) := periodic_deriv_of_periodic hper_R
  obtain ⟨_, ⟨δ₀, hδ₀, hEx⟩, _⟩ :=
    exists_hasPeriodicDtN_and_symm_isLittleO_of_hasConormalOrder_Ioo
      ⟨hα', hα'_lt3⟩ hcon hmeas hper_dR hint
  rw [hasConormalOrder_def] at hcon
  rcases hcon with ⟨δ, hδ, hc, _, ho1, ho2⟩
  obtain ⟨r₁, hr₁, hbd1⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp ((isLittleO_iff.mp ho1) zero_lt_one)
  obtain ⟨r₂, hr₂, hbd2⟩ :=
    Metric.nhdsWithin_basis_ball.eventually_iff.mp ((isLittleO_iff.mp ho2) zero_lt_one)
  set δ₁ := min (δ / 2) (min (Real.pi / 4) (min (r₁ / 2) (r₂ / 2)))
  have hδ₁ : 0 < δ₁ :=
    lt_min (half_pos hδ) (lt_min (by positivity) (lt_min (half_pos hr₁) (half_pos hr₂)))
  have hδ₁_pi : δ₁ < Real.pi / 2 :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith [Real.pi_pos]))
  have hsub_δ : Ioo (-δ₁) δ₁ \ {0} ⊆ Ioo (-δ) δ \ {0} :=
    sdiff_subset_sdiff_left (Ioo_subset_Ioo
      (neg_le_neg ((min_le_left _ _).trans (half_le_self hδ.le)))
      ((min_le_left _ _).trans (half_le_self hδ.le)))
  have hU₁ : IsOpen (Ioo (-δ₁) δ₁ \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
  have hd_on1 : ContDiffOn ℝ ((1 : ℕ) + 1) R (Ioo (-δ₁) δ₁ \ {0}) := hc.mono hsub_δ
  obtain ⟨_, hcd1⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hU₁).mp hd_on1
  have hcd1' : ContDiffOn ℝ 1 (deriv R) (Ioo (-δ₁) δ₁ \ {0}) := by simpa using hcd1
  have hdd : DifferentiableOn ℝ (deriv R) (Ioo (-δ₁) δ₁ \ {0}) :=
    hcd1'.differentiableOn one_ne_zero
  have hbd1_y : ∀ y ∈ Ioo (-δ₁) δ₁ \ {0}, |deriv R y| ≤ |y| ^ (α' - 1) := fun y hy ↦ by
    have hy_r₁ : y ∈ Metric.ball 0 r₁ ∩ {0}ᶜ := by
      refine ⟨Metric.mem_ball.mpr ?_, hy.2⟩
      rw [Real.dist_eq, sub_zero]
      have hy_lt : |y| < r₁ / 2 := (abs_lt.mpr hy.1).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      linarith
    have h0 := hbd1 hy_r₁
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at h0
  have hbd2_y : ∀ y ∈ Ioo (-δ₁) δ₁ \ {0}, |deriv (deriv R) y| ≤ |y| ^ (α' - 2) := fun y hy ↦ by
    have hy_r₂ : y ∈ Metric.ball 0 r₂ ∩ {0}ᶜ := by
      refine ⟨Metric.mem_ball.mpr ?_, hy.2⟩
      rw [Real.dist_eq, sub_zero]
      have hy_lt : |y| < r₂ / 2 := (abs_lt.mpr hy.1).trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      linarith
    have h0 := hbd2 hy_r₂
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)] at h0
  obtain ⟨C_cot, hC_cot, hcot_bd⟩ := exists_cot_half_bound_Icc
  set C₂ : ℝ := max ((2 : ℝ) ^ (2 - α')) ((2 : ℝ) ^ (α' - 2))
  have hC₂ : 0 ≤ C₂ := by positivity
  have hpos_int : Integrable ((Ioo 0 δ₁).indicator fun y : ℝ ↦ y ^ (α' - 2)) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := α' - 2) hδ₁).2 (by linarith))
  have hint_pow2 : IntegrableOn (fun y : ℝ ↦ |y| ^ (α' - 2)) (Ioo (-δ₁) δ₁) := by
    refine Integrable.congr
      ((hpos_int.add hpos_int.comp_neg).integrableOn (s := Ioo (-δ₁) δ₁)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
      with y hy hne
    rcases lt_or_gt_of_ne (show y ≠ 0 from hne) with hlt | hgt
    · rw [Pi.add_apply, indicator_of_notMem (fun h ↦ by linarith [h.1]),
        indicator_of_mem (show -y ∈ Ioo 0 δ₁ from ⟨by linarith, by linarith [hy.1]⟩),
        zero_add, abs_of_neg hlt]
    · rw [Pi.add_apply, indicator_of_mem (show y ∈ Ioo 0 δ₁ from ⟨hgt, hy.2⟩),
        indicator_of_notMem (fun h ↦ by linarith [h.1]), add_zero, abs_of_pos hgt]
  set I_pow2 := ∫ y in Ioo (-δ₁) δ₁, |y| ^ (α' - 2)
  set I_dR := ∫ y in Ioo (-Real.pi) Real.pi, |deriv R y|
  have hI_pow2 : 0 ≤ I_pow2 := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI_dR : 0 ≤ I_dR := integral_nonneg fun _ ↦ abs_nonneg _
  set K₁ := C₂ * (2 + Real.pi * C_cot) * (δ₁ / 2) ^ (α' - 1)
  set K₂a := 24 * (2 : ℝ) ^ (α' - 1) * (δ₁ / 2) ^ (α' - 1) +
    12 * C_cot * (2 : ℝ) ^ (α' - 1) * (δ₁ / 2) ^ α'
  set K₂b := 6 * I_pow2 + 2 * C_cot * (2 * δ₁) * δ₁ ^ (α' - 1)
  set K₃ := (4 / δ₁ + C_cot) * I_dR
  set M_tot := (2 * Real.pi)⁻¹ * (K₁ + K₂a + K₂b + K₃)
  refine IsBigO.of_bound M_tot ?_
  set r := min δ₀ (δ₁ / 2)
  have hr : 0 < r := lt_min hδ₀ (half_pos hδ₁)
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hr] with u hu
  have hu_δ₀ : u ∈ Ioo (-δ₀) δ₀ \ {0} :=
    ⟨Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hu.1, hu.2⟩
  have hu_abs : |u| < δ₁ / 2 := (abs_lt.mpr hu.1).trans_le (min_le_right _ _)
  have hu_pos : 0 < |u| := abs_pos.mpr hu.2
  obtain ⟨L, hL⟩ := hEx u hu_δ₀
  rw [hL.periodicDtN_eq]
  rw [hasPeriodicDtN_def, hasPeriodicHilbertPV_def] at hL
  have hbd_trunc : ∀ᶠ η in 𝓝[>] (0 : ℝ), |periodicHilbertPVTrunc (deriv R) u η| ≤ M_tot := by
    have hη_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (|u| / 2) :=
      Ioo_mem_nhdsGT (half_pos hu_pos)
    filter_upwards [hη_ev] with η hη
    have hη_pos : 0 < η := hη.1
    have hη_u : η < |u| / 2 := hη.2
    have hδ_pi : δ₁ / 2 < Real.pi := by linarith [Real.pi_pos]
    set S := {t : ℝ | η < |t| ∧ |t| < Real.pi}
    set T₁ := {t : ℝ | η < |t| ∧ |t| < |u| / 2}
    set T₂ := {t : ℝ | |u| / 2 ≤ |t| ∧ |t| < δ₁ / 2}
    set T₂a := T₂ ∩ {t : ℝ | |u + t| ≤ 2 * |u|}
    set T₂b := T₂ ∩ {t : ℝ | 2 * |u| < |u + t|}
    set T₃ := {t : ℝ | δ₁ / 2 ≤ |t| ∧ |t| < Real.pi}
    have hS_meas : MeasurableSet S := measurableSet_annulus_lt η Real.pi
    have hT₁_meas : MeasurableSet T₁ := measurableSet_annulus_lt η (|u| / 2)
    have hT₂_meas : MeasurableSet T₂ :=
      (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
    have hT₂a_meas : MeasurableSet T₂a := hT₂_meas.inter
      (isClosed_le (continuous_abs.comp (continuous_const.add continuous_id))
        continuous_const).measurableSet
    have hT₂b_meas : MeasurableSet T₂b := hT₂_meas.inter
      (isOpen_lt continuous_const (continuous_abs.comp
        (continuous_const.add continuous_id))).measurableSet
    have hT₃_meas : MeasurableSet T₃ :=
      (isClosed_le continuous_const continuous_abs).measurableSet.inter
        (isOpen_lt continuous_abs continuous_const).measurableSet
    have hint_S : IntegrableOn (fun t : ℝ ↦ deriv R (u + t) * Real.cot (t / 2)) S :=
      integrableOn_mul_cot_annulus hper_dR hint u hη_pos
    have hS_eq : S = T₁ ∪ T₂a ∪ T₂b ∪ T₃ := by
      ext t
      simp only [S, T₁, T₂, T₂a, T₂b, T₃, mem_ofPred_eq, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨ht1, ht2⟩
        by_cases h1 : |t| < |u| / 2
        · exact Or.inl (Or.inl (Or.inl ⟨ht1, h1⟩))
        · push Not at h1
          by_cases h2 : |t| < δ₁ / 2
          · by_cases h3 : |u + t| ≤ 2 * |u|
            · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3⟩))
            · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, lt_of_not_ge h3⟩)
          · exact Or.inr ⟨le_of_not_gt h2, ht2⟩
      · rintro (((⟨ht1, ht2⟩ | ⟨⟨ht1, ht2⟩, _⟩) | ⟨⟨ht1, ht2⟩, _⟩) | ⟨ht1, ht2⟩)
        · exact ⟨ht1, ht2.trans (by linarith)⟩
        · exact ⟨hη_u.trans_le ht1, ht2.trans hδ_pi⟩
        · exact ⟨hη_u.trans_le ht1, ht2.trans hδ_pi⟩
        · exact ⟨(hη_u.trans (by linarith)).trans_le ht1, ht2⟩
    have hd₁ : Disjoint T₁ T₂a := disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [T₁, T₂a, T₂, mem_ofPred_eq, mem_inter_iff] at h1 h2; linarith [h1.2, h2.1.1]
    have hd₂ : Disjoint (T₁ ∪ T₂a) T₂b := disjoint_left.2 fun _ h12 h2b ↦ by
      rcases h12 with h1 | h2a
      · simp only [T₁, T₂b, T₂, mem_ofPred_eq, mem_inter_iff] at h1 h2b; linarith [h1.2, h2b.1.1]
      · simp only [T₂a, T₂b, mem_inter_iff, mem_ofPred_eq] at h2a h2b; linarith [h2a.2, h2b.2]
    have hd₃ : Disjoint (T₁ ∪ T₂a ∪ T₂b) T₃ := disjoint_left.2 fun _ h12 h3 ↦ by
      rcases h12 with (h1 | h2a) | h2b
      · simp only [T₁, T₃, mem_ofPred_eq] at h1 h3; linarith [h1.2, h3.1]
      · simp only [T₂a, T₂, T₃, mem_inter_iff, mem_ofPred_eq] at h2a h3; linarith [h2a.1.2, h3.1]
      · simp only [T₂b, T₂, T₃, mem_inter_iff, mem_ofPred_eq] at h2b h3; linarith [h2b.1.2, h3.1]
    have hsplit_int : ∫ t in S, deriv R (u + t) * Real.cot (t / 2) =
        (∫ t in T₁, deriv R (u + t) * Real.cot (t / 2)) +
        (∫ t in T₂a, deriv R (u + t) * Real.cot (t / 2)) +
        (∫ t in T₂b, deriv R (u + t) * Real.cot (t / 2)) +
        (∫ t in T₃, deriv R (u + t) * Real.cot (t / 2)) := by
      have hint' : IntegrableOn (fun t : ℝ ↦ deriv R (u + t) * Real.cot (t / 2))
          (T₁ ∪ T₂a ∪ T₂b ∪ T₃) := hS_eq ▸ hint_S
      rw [hS_eq, setIntegral_union hd₃ hT₃_meas (hint'.mono_set subset_union_left)
          (hint'.mono_set subset_union_right),
        setIntegral_union hd₂ hT₂b_meas
          (hint'.mono_set (subset_union_left.trans subset_union_left))
          (hint'.mono_set (subset_union_right.trans subset_union_left)),
        setIntegral_union hd₁ hT₂a_meas
          (hint'.mono_set (subset_union_left.trans (subset_union_left.trans subset_union_left)))
          (hint'.mono_set (subset_union_right.trans (subset_union_left.trans subset_union_left)))]
    have hT₁_sub : T₁ ⊆ S :=
      hS_eq ▸ subset_union_left.trans (subset_union_left.trans subset_union_left)
    have hT₂a_sub : T₂a ⊆ S :=
      hS_eq ▸ subset_union_right.trans (subset_union_left.trans subset_union_left)
    have hT₂b_sub : T₂b ⊆ S := hS_eq ▸ subset_union_right.trans subset_union_left
    have hT₃_sub : T₃ ⊆ S := hS_eq ▸ subset_union_right
    have hT₁_le : |∫ t in T₁, deriv R (u + t) * Real.cot (t / 2)| ≤ K₁ := by
      have hT₁_icc : T₁ ⊆ Icc (-(|u| / 2)) (|u| / 2) := fun _ ht ↦ (abs_lt.mp ht.2).1.le |>
        fun h1 ↦ ⟨h1, (abs_lt.mp ht.2).2.le⟩
      have hT₁_fin : volume T₁ < ⊤ := lt_of_le_of_lt (measure_mono hT₁_icc) measure_Icc_lt_top
      have hT₁_symm : ∀ t : ℝ, -t ∈ T₁ ↔ t ∈ T₁ := fun t ↦ by simp [T₁, abs_neg]
      have hconst_int : IntegrableOn (fun t : ℝ ↦ deriv R u * Real.cot (t / 2)) T₁ := by
        have hint_cot : IntegrableOn (fun t : ℝ ↦ Real.cot (t / 2)) T₁ := by
          have hsub_pi : T₁ ⊆ Icc (-Real.pi) Real.pi := fun _ ht ↦ abs_le.mp (by linarith [ht.2])
          refine (integrableOn_const (hs := hT₁_fin.ne) (C := 2 * η⁻¹ + C_cot)).mono' ?_ ?_
          · have hmeas_cot : AEStronglyMeasurable (fun t : ℝ ↦ Real.cot (t / 2))
                (volume.restrict T₁) := by
              rw [show (fun t : ℝ ↦ Real.cot (t / 2)) =
                  fun t ↦ Real.cos (t / 2) / Real.sin (t / 2) from
                funext fun t ↦ Real.cot_eq_cos_div_sin (t / 2)]
              exact ((Real.continuous_cos.comp (continuous_id.div_const 2)).measurable.div
                (Real.continuous_sin.comp
                  (continuous_id.div_const 2)).measurable).aestronglyMeasurable
            exact hmeas_cot
          · filter_upwards [ae_restrict_mem hT₁_meas] with t ht
            have ht0 : t ≠ 0 := abs_pos.mp (hη_pos.trans ht.1)
            rw [Real.norm_eq_abs]
            exact (hcot_bd t (hsub_pi ht) ht0).trans
              (add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ hη_pos ht.1.le) (by norm_num))
                le_rfl)
        exact hint_cot.const_mul (deriv R u)
      have hodd_zero : ∫ t in T₁, deriv R u * Real.cot (t / 2) = 0 := by
        have h1 : ∫ t in T₁, deriv R u * Real.cot (-t / 2) =
            ∫ t in T₁, deriv R u * Real.cot (t / 2) := by
          rw [← integral_indicator hT₁_meas, ← integral_indicator hT₁_meas,
            ← integral_neg_eq_self (T₁.indicator fun t ↦ deriv R u * Real.cot (t / 2))]
          congr 1; funext t
          by_cases ht : t ∈ T₁
          · rw [indicator_of_mem ((hT₁_symm t).mpr ht), indicator_of_mem ht]
          · rw [indicator_of_notMem (mt (hT₁_symm t).mp ht), indicator_of_notMem ht]
        have h2 : ∫ t in T₁, deriv R u * Real.cot (-t / 2) =
            -(∫ t in T₁, deriv R u * Real.cot (t / 2)) := by
          have hneg : (fun t : ℝ ↦ deriv R u * Real.cot (-t / 2)) =
              fun t : ℝ ↦ -(deriv R u * Real.cot (t / 2)) := funext fun t ↦ by
            rw [neg_div, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg,
              Real.sin_neg, div_neg, mul_neg]
          rw [hneg, integral_neg]
        linarith
      have heq_sub : ∫ t in T₁, deriv R (u + t) * Real.cot (t / 2) =
          ∫ t in T₁, (deriv R (u + t) - deriv R u) * Real.cot (t / 2) := by
        have heq_f : (fun t : ℝ ↦ (deriv R (u + t) - deriv R u) * Real.cot (t / 2)) =
            fun t : ℝ ↦ deriv R (u + t) * Real.cot (t / 2) - deriv R u * Real.cot (t / 2) :=
          funext fun _ ↦ sub_mul _ _ _
        rw [heq_f, integral_sub (hint_S.mono_set hT₁_sub) hconst_int, hodd_zero, sub_zero]
      rw [heq_sub]
      have hsub_u : Icc (u - |u| / 2) (u + |u| / 2) ⊆ Ioo (-δ₁) δ₁ \ {0} := fun y hy ↦ by
        have hy_abs : |y| < δ₁ := abs_lt.mpr
          ⟨by linarith [hy.1, (abs_lt.mp hu_abs).1], by linarith [hy.2, (abs_lt.mp hu_abs).2]⟩
        have hy0 : y ≠ 0 := fun h0 ↦ by
          subst h0
          rcases lt_or_gt_of_ne hu.2 with hlt | hgt
          · rw [abs_of_neg hlt] at hy; linarith [hy.2]
          · rw [abs_of_pos hgt] at hy; linarith [hy.1]
        exact ⟨abs_lt.mp hy_abs, hy0⟩
      have hM₂ : ∀ y ∈ Icc (u - |u| / 2) (u + |u| / 2),
          |deriv (deriv R) y| ≤ C₂ * |u| ^ (α' - 2) := fun y hy ↦ by
        refine (hbd2_y y (hsub_u hy)).trans ?_
        have hlow : |u| / 2 ≤ |y| := by
          have := abs_sub_abs_le_abs_sub u y
          have h2 : |u - y| ≤ |u| / 2 := abs_le.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
          linarith
        have hhigh : |y| ≤ 2 * |u| := by
          have := abs_sub_abs_le_abs_sub y u
          have h2 : |y - u| ≤ |u| / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
          linarith
        rcases le_total α' 2 with hα2 | hα2
        · refine (Real.rpow_le_rpow_of_nonpos (half_pos hu_pos) hlow (by linarith)).trans ?_
          rw [div_eq_mul_inv, Real.mul_rpow hu_pos.le (inv_nonneg.mpr (by norm_num)),
            Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2) (α' - 2),
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(α' - 2) = 2 - α' by ring,
            mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _)
        · refine (Real.rpow_le_rpow (abs_nonneg y) hhigh (by linarith)).trans ?_
          rw [Real.mul_rpow (by norm_num) hu_pos.le]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)
      have hvol : volume.real T₁ ≤ |u| := by
        have hm := measureReal_mono (h₂ := (measure_Icc_lt_top (μ := volume)).ne) hT₁_icc
        rwa [Real.volume_real_Icc_of_le (by linarith), show |u| / 2 - -(|u| / 2) = |u| by ring]
          at hm
      have hconst := norm_setIntegral_le_of_norm_le_const
        (C := C₂ * |u| ^ (α' - 2) * (2 + Real.pi * C_cot)) hT₁_fin (fun t ht ↦ by
          have ht0 : t ≠ 0 := abs_pos.mp (hη_pos.trans ht.1)
          have hmem1 : u ∈ Icc (u - |u| / 2) (u + |u| / 2) := ⟨by linarith, by linarith⟩
          have hmem2 : u + t ∈ Icc (u - |u| / 2) (u + |u| / 2) :=
            ⟨by linarith [(abs_lt.mp ht.2).1], by linarith [(abs_lt.mp ht.2).2]⟩
          have hmv :=
            (convex_Icc (u - |u| / 2) (u + |u| / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
              (fun y hy ↦ (hdd.differentiableAt
                (hU₁.mem_nhds (hsub_u hy))).hasDerivAt.hasDerivWithinAt)
              (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₂ y hy) hmem1 hmem2
          rw [Real.norm_eq_abs, add_sub_cancel_left] at hmv
          have hsub_pi : t ∈ Icc (-Real.pi) Real.pi := abs_le.mp (by linarith [ht.2])
          have hcot_t : |t| * |Real.cot (t / 2)| ≤ 2 + Real.pi * C_cot := by
            calc |t| * |Real.cot (t / 2)| ≤ |t| * (2 * |t|⁻¹ + C_cot) :=
                  mul_le_mul_of_nonneg_left (hcot_bd t hsub_pi ht0) (abs_nonneg t)
              _ = 2 + |t| * C_cot := by
                  rw [mul_add, mul_left_comm |t| 2 |t|⁻¹,
                    mul_inv_cancel₀ (abs_ne_zero.mpr ht0), mul_one]
              _ ≤ 2 + Real.pi * C_cot := by
                  gcongr; exact (abs_le.mpr hsub_pi)
          rw [Real.norm_eq_abs, abs_mul]
          calc |deriv R (u + t) - deriv R u| * |Real.cot (t / 2)|
              ≤ (C₂ * |u| ^ (α' - 2) * |t|) * |Real.cot (t / 2)| :=
                mul_le_mul_of_nonneg_right hmv (abs_nonneg _)
            _ = C₂ * |u| ^ (α' - 2) * (|t| * |Real.cot (t / 2)|) := by ring
            _ ≤ C₂ * |u| ^ (α' - 2) * (2 + Real.pi * C_cot) :=
                mul_le_mul_of_nonneg_left hcot_t (mul_nonneg hC₂ (Real.rpow_nonneg hu_pos.le _))
            _ = C₂ * |u| ^ (α' - 2) * (2 + Real.pi * C_cot) := rfl)
      have hpow_le : |u| ^ (α' - 1) ≤ (δ₁ / 2) ^ (α' - 1) :=
        Real.rpow_le_rpow hu_pos.le hu_abs.le (by linarith [hα'])
      have hpow_eq : |u| ^ (α' - 2) * |u| = |u| ^ (α' - 1) := by
        calc |u| ^ (α' - 2) * |u| = |u| ^ (α' - 2) * |u| ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = |u| ^ (α' - 1) := by rw [← Real.rpow_add hu_pos, show α' - 2 + 1 = α' - 1 by ring]
      calc |∫ t in T₁, (deriv R (u + t) - deriv R u) * Real.cot (t / 2)|
          ≤ C₂ * |u| ^ (α' - 2) * (2 + Real.pi * C_cot) * volume.real T₁ := by
            simpa [Real.norm_eq_abs] using hconst
        _ ≤ C₂ * |u| ^ (α' - 2) * (2 + Real.pi * C_cot) * |u| :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ = C₂ * (2 + Real.pi * C_cot) * (|u| ^ (α' - 2) * |u|) := by ring
        _ = C₂ * (2 + Real.pi * C_cot) * |u| ^ (α' - 1) := by rw [hpow_eq]
        _ ≤ K₁ := by dsimp [K₁]; gcongr
    have hT₂a_le : |∫ t in T₂a, deriv R (u + t) * Real.cot (t / 2)| ≤ K₂a := by
      have hT₂a_icc : T₂a ⊆ Icc (-(3 * |u|)) (3 * |u|) := fun t ht ↦ by
        simp only [T₂a, mem_inter_iff, mem_ofPred_eq] at ht
        have h1 : |t| ≤ |u + t| + |u| := by
          calc |t| = |(u + t) - u| := by rw [add_sub_cancel_left]
            _ ≤ |u + t| + |u| := abs_sub (u + t) u
        exact abs_le.mp (by linarith [ht.2])
      have hT₂a_fin : volume T₂a < ⊤ := lt_of_le_of_lt (measure_mono hT₂a_icc) measure_Icc_lt_top
      have hvol : volume.real T₂a ≤ 6 * |u| := by
        have hm := measureReal_mono (h₂ := (measure_Icc_lt_top (μ := volume)).ne) hT₂a_icc
        rwa [Real.volume_real_Icc_of_le (by linarith), show 3 * |u| - -(3 * |u|) = 6 * |u| by ring]
          at hm
      have hT₂a_ae : ∀ᵐ t ∂volume.restrict T₂a,
          ‖deriv R (u + t) * Real.cot (t / 2)‖ ≤
            (2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) := by
        filter_upwards [ae_restrict_mem hT₂a_meas,
          ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr (measure_singleton (-u)))]
          with t ht htu
        have hut0 : u + t ≠ 0 := fun h0 ↦ htu (eq_neg_of_add_eq_zero_right h0)
        have ht0 : t ≠ 0 := abs_pos.mp ((half_pos hu_pos).trans_le ht.1.1)
        have hut_mem : u + t ∈ Ioo (-δ₁) δ₁ \ {0} := by
          have hut_abs : |u + t| < δ₁ := ht.2.trans_lt (by linarith [hu_abs])
          exact ⟨abs_lt.mp hut_abs, hut0⟩
        have hsub_pi : t ∈ Icc (-Real.pi) Real.pi := abs_le.mp (by linarith [ht.1.2])
        have hd_bd : |deriv R (u + t)| ≤ (2 * |u|) ^ (α' - 1) :=
          (hbd1_y (u + t) hut_mem).trans (Real.rpow_le_rpow (abs_nonneg _) ht.2 (by linarith))
        have hc_bd : |Real.cot (t / 2)| ≤ 4 * |u|⁻¹ + C_cot := by
          have hinv : |t|⁻¹ ≤ 2 * |u|⁻¹ := by
            calc |t|⁻¹ ≤ (|u| / 2)⁻¹ := inv_anti₀ (half_pos hu_pos) ht.1.1
              _ = 2 * |u|⁻¹ := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
          refine (hcot_bd t hsub_pi ht0).trans (add_le_add ?_ le_rfl)
          linarith
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hd_bd hc_bd (abs_nonneg _) (by positivity)
      have hint_T₂a := hint_S.mono_set hT₂a_sub
      have hnorm : |∫ t in T₂a, deriv R (u + t) * Real.cot (t / 2)| ≤
          (2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) * volume.real T₂a := by
        calc |∫ t in T₂a, deriv R (u + t) * Real.cot (t / 2)|
            = ‖∫ t in T₂a, deriv R (u + t) * Real.cot (t / 2)‖ := rfl
          _ ≤ ∫ t in T₂a, ‖deriv R (u + t) * Real.cot (t / 2)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in T₂a, ((2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) : ℝ) :=
              integral_mono_ae hint_T₂a.norm
                ((integrableOn_const (hs := hT₂a_fin.ne)).integrable) hT₂a_ae
          _ = (2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) * volume.real T₂a := by
              simp [smul_eq_mul, mul_comm]
      have hpow1 : |u| ^ (α' - 1) ≤ (δ₁ / 2) ^ (α' - 1) :=
        Real.rpow_le_rpow hu_pos.le hu_abs.le (by linarith [hα'])
      have hpow2 : |u| ^ α' ≤ (δ₁ / 2) ^ α' :=
        Real.rpow_le_rpow hu_pos.le hu_abs.le (by linarith [hα'])
      have hcalc : (2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) * (6 * |u|) =
          24 * (2 : ℝ) ^ (α' - 1) * |u| ^ (α' - 1) +
            6 * C_cot * (2 : ℝ) ^ (α' - 1) * |u| ^ α' := by
        rw [Real.mul_rpow (by norm_num) hu_pos.le,
          show (2 : ℝ) ^ (α' - 1) * |u| ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) * (6 * |u|) =
            24 * (2 : ℝ) ^ (α' - 1) * (|u| ^ (α' - 1) * (|u|⁻¹ * |u|)) +
              6 * C_cot * (2 : ℝ) ^ (α' - 1) * (|u| ^ (α' - 1) * |u|) by ring,
          inv_mul_cancel₀ hu_pos.ne', mul_one,
          show |u| ^ (α' - 1) * |u| = |u| ^ (α' - 1) * |u| ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hu_pos, show α' - 1 + 1 = α' by ring]
      have hnn_u : 0 ≤ C_cot * (2 : ℝ) ^ (α' - 1) * |u| ^ α' := by positivity
      calc |∫ t in T₂a, deriv R (u + t) * Real.cot (t / 2)|
          ≤ (2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) * volume.real T₂a := hnorm
        _ ≤ (2 * |u|) ^ (α' - 1) * (4 * |u|⁻¹ + C_cot) * (6 * |u|) :=
            mul_le_mul_of_nonneg_left hvol (by positivity)
        _ ≤ 24 * (2 : ℝ) ^ (α' - 1) * |u| ^ (α' - 1) +
              12 * C_cot * (2 : ℝ) ^ (α' - 1) * |u| ^ α' := by linarith
        _ ≤ K₂a := by dsimp [K₂a]; gcongr
    have hT₂b_le : |∫ t in T₂b, deriv R (u + t) * Real.cot (t / 2)| ≤ K₂b := by
      have hdom_sub_set : T₂b ⊆ (fun t : ℝ ↦ u + t) ⁻¹' Ioo (-δ₁) δ₁ := fun t ht ↦
        abs_lt.mp ((abs_add_le u t).trans_lt (by linarith [hu_abs, ht.1.2]))
      have hind_pow2 : Integrable ((Ioo (-δ₁) δ₁).indicator fun y : ℝ ↦ |y| ^ (α' - 2)) volume :=
        (integrable_indicator_iff measurableSet_Ioo).mpr hint_pow2
      have hmeas_pre : MeasurableSet ((fun t : ℝ ↦ u + t) ⁻¹' Ioo (-δ₁) δ₁) :=
        measurableSet_Ioo.preimage (continuous_const.add continuous_id).measurable
      have hint_2b_1 : IntegrableOn (fun t : ℝ ↦ |u + t| ^ (α' - 2))
          ((fun t : ℝ ↦ u + t) ⁻¹' Ioo (-δ₁) δ₁) := by
        refine (integrable_indicator_iff hmeas_pre).mp ?_
        have hcomp : Integrable (fun t : ℝ ↦
            ((Ioo (-δ₁) δ₁).indicator fun y : ℝ ↦ |y| ^ (α' - 2)) (u + t)) volume :=
          (measurePreserving_add_left volume u).integrable_comp_of_integrable hind_pow2
        refine hcomp.congr (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        by_cases ht : u + t ∈ Ioo (-δ₁) δ₁
        · rw [indicator_of_mem ht,
            indicator_of_mem (show t ∈ (fun s : ℝ ↦ u + s) ⁻¹' Ioo (-δ₁) δ₁ from ht)]
        · rw [indicator_of_notMem ht,
            indicator_of_notMem (show t ∉ (fun s : ℝ ↦ u + s) ⁻¹' Ioo (-δ₁) δ₁ from ht)]
      have hT₂b_icc : T₂b ⊆ Icc (-δ₁) δ₁ := fun t ht ↦ abs_le.mp (by linarith [ht.1.2])
      have hT₂b_fin : volume T₂b < ⊤ := lt_of_le_of_lt (measure_mono hT₂b_icc) measure_Icc_lt_top
      have h1_int : IntegrableOn (fun t : ℝ ↦ |u + t| ^ (α' - 2)) T₂b :=
        hint_2b_1.mono_set hdom_sub_set
      have h2_int : IntegrableOn (fun t : ℝ ↦ |u + t| ^ (α' - 1)) T₂b := by
        refine (integrableOn_const (hs := hT₂b_fin.ne) (C := δ₁ ^ (α' - 1))).mono'
          ((continuous_abs.measurable.comp (measurable_const.add measurable_id)).pow_const
            (α' - 1) |>.aestronglyMeasurable.restrict) ?_
        filter_upwards [ae_restrict_mem hT₂b_meas] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _)
          ((abs_add_le u t).trans (by linarith [hu_abs, ht.1.2])) (by linarith)
      have hint_dom : IntegrableOn
          (fun t : ℝ ↦ 6 * |u + t| ^ (α' - 2) + C_cot * |u + t| ^ (α' - 1)) T₂b :=
        (h1_int.const_mul 6).add (h2_int.const_mul C_cot)
      have hmono := norm_integral_le_of_norm_le hint_dom
        (by filter_upwards [ae_restrict_mem hT₂b_meas] with t ht
            have ht0 : t ≠ 0 := abs_pos.mp ((half_pos hu_pos).trans_le ht.1.1)
            have hut_pos : 0 < |u + t| := (by positivity : 0 < 2 * |u|).trans ht.2
            have hut_lt : |u + t| < δ₁ := (abs_add_le u t).trans_lt (by linarith [hu_abs, ht.1.2])
            have hut_mem : u + t ∈ Ioo (-δ₁) δ₁ \ {0} :=
              ⟨abs_lt.mp hut_lt, abs_pos.mp hut_pos⟩
            have hlow_t : |u + t| / 3 ≤ |t| := by
              have h1 : |u| ≤ 2 * |t| := by linarith [ht.1.1]
              have h2 : |u + t| ≤ |u| + |t| := abs_add_le u t
              linarith
            have hsub_pi : t ∈ Icc (-Real.pi) Real.pi := abs_le.mp (by linarith [ht.1.2])
            have hc_bd : |Real.cot (t / 2)| ≤ 6 * |u + t|⁻¹ + C_cot := by
              refine (hcot_bd t hsub_pi ht0).trans (add_le_add ?_ le_rfl)
              calc 2 * |t|⁻¹ ≤ 2 * (|u + t| / 3)⁻¹ :=
                    mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlow_t) (by norm_num)
                _ = 6 * |u + t|⁻¹ := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
            rw [Real.norm_eq_abs, abs_mul]
            calc |deriv R (u + t)| * |Real.cot (t / 2)|
                ≤ |u + t| ^ (α' - 1) * (6 * |u + t|⁻¹ + C_cot) :=
                  mul_le_mul (hbd1_y (u + t) hut_mem) hc_bd (abs_nonneg _) (by positivity)
              _ = 6 * (|u + t| ^ (α' - 1) * |u + t|⁻¹) + C_cot * |u + t| ^ (α' - 1) := by ring
              _ = 6 * |u + t| ^ (α' - 2) + C_cot * |u + t| ^ (α' - 1) := by
                  rw [← Real.rpow_neg_one, ← Real.rpow_add hut_pos,
                    show α' - 1 + (-1) = α' - 2 by ring])
      have hset_le1 : ∫ t in T₂b, |u + t| ^ (α' - 2) ≤ I_pow2 := by
        have hsub_int : ∫ t in T₂b, |u + t| ^ (α' - 2) ≤
            ∫ t in (fun t : ℝ ↦ u + t) ⁻¹' Ioo (-δ₁) δ₁, |u + t| ^ (α' - 2) :=
          setIntegral_mono_set hint_2b_1
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (Eventually.of_forall hdom_sub_set)
        have hch : ∫ t in (fun t : ℝ ↦ u + t) ⁻¹' Ioo (-δ₁) δ₁, |u + t| ^ (α' - 2) = I_pow2 := by
          dsimp only [I_pow2]
          rw [← integral_indicator hmeas_pre, ← integral_indicator measurableSet_Ioo]
          have hsh := integral_add_left_eq_self (μ := volume)
            (fun y : ℝ ↦ (Ioo (-δ₁) δ₁).indicator (fun z ↦ |z| ^ (α' - 2)) y) u
          exact hsh
        exact hsub_int.trans_eq hch
      have hvol2b : volume.real T₂b ≤ 2 * δ₁ := by
        have hm := measureReal_mono (h₂ := (measure_Icc_lt_top (μ := volume)).ne) hT₂b_icc
        rwa [Real.volume_real_Icc_of_le (by linarith), show δ₁ - -δ₁ = 2 * δ₁ by ring] at hm
      have hint_2b_2 : ∫ t in T₂b, |u + t| ^ (α' - 1) ≤ (2 * δ₁) * δ₁ ^ (α' - 1) := by
        have hle_const : ∫ t in T₂b, |u + t| ^ (α' - 1) ≤ ∫ _ in T₂b, δ₁ ^ (α' - 1) := by
          refine setIntegral_mono_on h2_int (integrableOn_const (hs := hT₂b_fin.ne)) hT₂b_meas ?_
          intro t ht
          exact Real.rpow_le_rpow (abs_nonneg _)
            ((abs_add_le u t).trans (by linarith [hu_abs, ht.1.2])) (by linarith)
        rw [setIntegral_const, smul_eq_mul] at hle_const
        exact hle_const.trans (mul_le_mul_of_nonneg_right hvol2b (Real.rpow_nonneg hδ₁.le _))
      have hint_lin : ∫ t in T₂b, 6 * |u + t| ^ (α' - 2) + C_cot * |u + t| ^ (α' - 1) =
          6 * (∫ t in T₂b, |u + t| ^ (α' - 2)) + C_cot * (∫ t in T₂b, |u + t| ^ (α' - 1)) := by
        rw [integral_add (h1_int.const_mul 6) (h2_int.const_mul C_cot), integral_const_mul,
          integral_const_mul]
      rw [Real.norm_eq_abs, hint_lin] at hmono
      have hnn_term : 0 ≤ C_cot * (2 * δ₁) * δ₁ ^ (α' - 1) := by positivity
      calc |∫ t in T₂b, deriv R (u + t) * Real.cot (t / 2)|
          ≤ 6 * (∫ t in T₂b, |u + t| ^ (α' - 2)) +
              C_cot * (∫ t in T₂b, |u + t| ^ (α' - 1)) := hmono
        _ ≤ 6 * I_pow2 + C_cot * ((2 * δ₁) * δ₁ ^ (α' - 1)) := by gcongr
        _ ≤ K₂b := by dsimp [K₂b]; linarith
    have hT₃_le : |∫ t in T₃, deriv R (u + t) * Real.cot (t / 2)| ≤ K₃ := by
      have hshift_int := integrableOn_add_const_Ioo hper_dR hint u
      have hT₃_sub_pi : T₃ ⊆ Ioo (-Real.pi) Real.pi := fun _ ht ↦ abs_lt.mp ht.2
      have hmono := norm_integral_le_of_norm_le
        (f := fun t : ℝ ↦ deriv R (u + t) * Real.cot (t / 2))
        ((hshift_int.mono_set hT₃_sub_pi).norm.mul_const (4 / δ₁ + C_cot))
        (by filter_upwards [ae_restrict_mem hT₃_meas] with t ht
            have ht0 : t ≠ 0 := abs_pos.mp ((half_pos hδ₁).trans_le ht.1)
            have hsub_pi : t ∈ Icc (-Real.pi) Real.pi := abs_le.mp ht.2.le
            have hc_bd : |Real.cot (t / 2)| ≤ 4 / δ₁ + C_cot := by
              refine (hcot_bd t hsub_pi ht0).trans (add_le_add ?_ le_rfl)
              calc 2 * |t|⁻¹ ≤ 2 * (δ₁ / 2)⁻¹ :=
                    mul_le_mul_of_nonneg_left (inv_anti₀ (half_pos hδ₁) ht.1) (by norm_num)
                _ = 4 / δ₁ := by rw [div_eq_mul_inv, mul_inv, inv_inv]; ring
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left hc_bd (abs_nonneg _))
      rw [Real.norm_eq_abs, integral_mul_const] at hmono
      simp_rw [Real.norm_eq_abs] at hmono
      have hshift_eq : ∫ t in Ioo (-Real.pi) Real.pi, |deriv R (u + t)| = I_dR := by
        have hper_abs : Function.Periodic (fun y : ℝ ↦ |deriv R y|) (2 * Real.pi) :=
          fun y ↦ by dsimp only; rw [hper_dR y]
        dsimp only [I_dR]
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
        have h1 : ∫ t in (-Real.pi)..Real.pi, |deriv R (u + t)| =
            ∫ t in (-Real.pi)..Real.pi, |deriv R (t + u)| :=
          intervalIntegral.integral_congr fun t _ ↦ by rw [add_comm]
        have h2 : ∫ t in (-Real.pi)..Real.pi, |deriv R (t + u)| =
            ∫ y in (-Real.pi + u)..(Real.pi + u), |deriv R y| := by
          simpa using intervalIntegral.integral_comp_add_right (fun y ↦ |deriv R y|) u
            (a := -Real.pi) (b := Real.pi)
        have h3 := hper_abs.intervalIntegral_add_eq (-Real.pi + u) (-Real.pi)
        rw [show (-Real.pi + u) + 2 * Real.pi = Real.pi + u by ring,
          show (-Real.pi) + 2 * Real.pi = Real.pi by ring] at h3
        rw [h1, h2, h3]
      have hset_le :
          ∫ t in T₃, |deriv R (u + t)| ≤ ∫ t in Ioo (-Real.pi) Real.pi, |deriv R (u + t)| :=
        setIntegral_mono_set hshift_int.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall hT₃_sub_pi)
      calc |∫ t in T₃, deriv R (u + t) * Real.cot (t / 2)|
          ≤ (∫ t in T₃, |deriv R (u + t)|) * (4 / δ₁ + C_cot) := hmono
        _ ≤ I_dR * (4 / δ₁ + C_cot) :=
            mul_le_mul_of_nonneg_right (hset_le.trans_eq hshift_eq) (by positivity)
        _ = K₃ := by dsimp [K₃]; ring
    rw [periodicHilbertPVTrunc_def, hsplit_int, abs_mul,
      abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have htri := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hT₁_le hT₂a_le)) hT₂b_le)) hT₃_le)
    exact mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr Real.two_pi_pos.le)
  have hnorm_le : |(-L)| ≤ M_tot :=
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hL) (hbd_trunc.mono fun _ h ↦ h)
  rw [abs_neg] at hnorm_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact hnorm_le

end ConormalDtN

end Papers.arxiv_2410_20452
