module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.PhasePortrait
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LocalExtr
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Quadrature Integrals, Cusp Asymptotics, and Single-Lobe Orbit Construction

Formalizes Lemma 3 (`lemma-3`, `sol-expansion`) and the quadrature construction and uniqueness of
smooth and singular single-lobe traveling waves for the local shallow water model of Spencer Locke
and Dmitry E. Pelinovsky (`arXiv:2406.06722`).

## Main declarations
- `Papers.arxiv_2406_06722.halfPeriodIntegrand`, `Papers.arxiv_2406_06722.halfPeriodIntegral`:
  half-period quadrature integral $\frac{1}{2} T(\mathcal{E}, c)$.
- `Papers.arxiv_2406_06722.lemma_3_cusp_asymptotics`: finite interval length and
  $|u - u_\pm|^{2/3}$ cusp expansion for supercritical orbits approaching $\eta = c^2 / 2$.
- `Papers.arxiv_2406_06722.smoothAngleMap`, `Papers.arxiv_2406_06722.smoothAngle`,
  `Papers.arxiv_2406_06722.smoothOrbit`, `Papers.arxiv_2406_06722.smoothOrbit_props`,
  `Papers.arxiv_2406_06722.smoothOrbit_unique_of_singleLobe`: quadrature construction and
  uniqueness of smooth single-lobe traveling waves for $\mathcal{E} \in (0, \mathcal{E}_c)$.
- `Papers.arxiv_2406_06722.singularHalfProfile`, `Papers.arxiv_2406_06722.singularOrbit`,
  `Papers.arxiv_2406_06722.singularOrbit_props`: quadrature construction of singular
  single-lobe orbits for $\mathcal{E} > \mathcal{E}_c$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `lemma-3` (line 458), `sol-expansion` (line 463): `lemma_3_cusp_asymptotics`.
  - `period-function` (line 494), `period-function-sing` (line 499): `halfPeriodIntegral`,
    `smoothOrbit`, `singularOrbit`.
  - `theorem-1` (line 272): `smoothOrbit_props`, `smoothOrbit_unique_of_singleLobe`,
    `singularOrbit_props`.

## Formalization Notes
Lemma 3's endpoint sign typo at line 461 ($\pm c^2/2$ vs. $+c^2/2$) is documented with a formal
counterexample in `Errata.lean`; `lemma_3_cusp_asymptotics` formalizes $\eta(u_\pm) = c^2 / 2$.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral
open scoped Topology Asymptotics

/-! ### Quadrature integral and Lemma 3 (cusp asymptotics) -/

/-- Integrand $\frac{\sqrt{c^2 - 2s}}{\sqrt{2\mathcal{E} - s^2}}$ of the half-period
quadrature integral. -/
@[expose] noncomputable def halfPeriodIntegrand (ℰ c s : ℝ) : ℝ :=
  Real.sqrt (c ^ 2 - 2 * s) / Real.sqrt (2 * ℰ - s ^ 2)

/-- Definitional unfolding of `halfPeriodIntegrand`. -/
theorem halfPeriodIntegrand_def (ℰ c s : ℝ) :
    halfPeriodIntegrand ℰ c s = Real.sqrt (c ^ 2 - 2 * s) / Real.sqrt (2 * ℰ - s ^ 2) := rfl

/-- Half-period quadrature integral
$\frac{1}{2} T(\mathcal{E}, c) = \int_{-\sqrt{2\mathcal{E}}}^{\min(\sqrt{2\mathcal{E}}, c^2/2)}
\frac{\sqrt{c^2 - 2s}}{\sqrt{2\mathcal{E} - s^2}}\,ds$. -/
@[expose] noncomputable def halfPeriodIntegral (ℰ c : ℝ) : ℝ :=
  ∫ s in (-Real.sqrt (2 * ℰ))..(min (Real.sqrt (2 * ℰ)) (c ^ 2 / 2)), halfPeriodIntegrand ℰ c s

/-- Definitional unfolding of `halfPeriodIntegral`. -/
theorem halfPeriodIntegral_def (ℰ c : ℝ) :
    halfPeriodIntegral ℰ c =
      ∫ s in (-Real.sqrt (2 * ℰ))..(min (Real.sqrt (2 * ℰ)) (c ^ 2 / 2)),
        halfPeriodIntegrand ℰ c s := rfl

/-- Interval integrability of $s \mapsto (a^2 - s^2)^{-1/2}$ on $[-a, a]$ for $a > 0$. -/
lemma intervalIntegrable_inv_sqrt_quad {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (a ^ 2 - s ^ 2)) volume (-a) a := by
  have hrpow0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hright_dom : IntervalIntegrable (fun s : ℝ ↦ (1 / Real.sqrt a) * (a - s) ^ (-(1 / 2 : ℝ)))
      volume 0 a := by
    simpa [sub_zero, sub_self] using (hrpow0.comp_sub_left a).symm.const_mul (1 / Real.sqrt a)
  have hright : IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (a ^ 2 - s ^ 2)) volume 0 a := by
    refine hright_dom.mono_fun' (measurable_const.div
      (measurable_const.sub (measurable_id.pow_const 2)).sqrt).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ha.le] at hs
    rw [Real.norm_of_nonneg (by positivity), show a ^ 2 - s ^ 2 = (a - s) * (s + a) by ring,
      Real.sqrt_mul (sub_nonneg.mpr hs.2), Real.rpow_neg (sub_nonneg.mpr hs.2),
      ← Real.sqrt_eq_rpow]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp
    · calc 1 / (Real.sqrt (a - s) * Real.sqrt (s + a))
              ≤ 1 / (Real.sqrt (a - s) * Real.sqrt a) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hs.1]))
                (Real.sqrt_nonneg _))
        _ = 1 / Real.sqrt a * (Real.sqrt (a - s))⁻¹ := by ring
  have hleft_dom : IntervalIntegrable (fun s : ℝ ↦ (1 / Real.sqrt a) * (s + a) ^ (-(1 / 2 : ℝ)))
      volume (-a) 0 := by
    simpa [zero_sub, sub_self] using (hrpow0.comp_add_right a).const_mul (1 / Real.sqrt a)
  have hleft : IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (a ^ 2 - s ^ 2)) volume (-a) 0 := by
    refine hleft_dom.mono_fun' (measurable_const.div
      (measurable_const.sub (measurable_id.pow_const 2)).sqrt).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le (by linarith : -a ≤ 0)] at hs
    rw [Real.norm_of_nonneg (by positivity), show a ^ 2 - s ^ 2 = (a - s) * (s + a) by ring,
      Real.sqrt_mul (by linarith [hs.2]), Real.rpow_neg (by linarith [hs.1]),
      ← Real.sqrt_eq_rpow]
    calc 1 / (Real.sqrt (a - s) * Real.sqrt (s + a))
          ≤ 1 / (Real.sqrt a * Real.sqrt (s + a)) :=
        one_div_le_one_div_of_le
          (mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr (by linarith [hs.1])))
          (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [hs.2]))
            (Real.sqrt_nonneg _))
    _ = 1 / Real.sqrt a * (Real.sqrt (s + a))⁻¹ := by ring
  exact hleft.trans hright

/-- Interval integrability of `halfPeriodIntegrand ℰ c` on
$[-\sqrt{2\mathcal{E}}, \min(\sqrt{2\mathcal{E}}, c^2/2)]$. -/
lemma intervalIntegrable_halfPeriodIntegrand {c ℰ : ℝ} (hc : 0 < c) (hℰ : 0 < ℰ) :
    IntervalIntegrable (halfPeriodIntegrand ℰ c) volume
      (-Real.sqrt (2 * ℰ)) (min (Real.sqrt (2 * ℰ)) (c ^ 2 / 2)) := by
  set a := Real.sqrt (2 * ℰ); have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hmem_u : min a (c ^ 2 / 2) ∈ uIcc (-a) a := by
    rw [uIcc_of_le (by linarith : -a ≤ a)]
    exact ⟨le_min (by linarith) (by linarith [sq_pos_of_pos hc]), min_le_left _ _⟩
  have hinv : IntervalIntegrable (fun s : ℝ ↦ 1 / Real.sqrt (2 * ℰ - s ^ 2))
      volume (-a) (min a (c ^ 2 / 2)) := by
    simpa only [a, Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ)] using
      (intervalIntegrable_inv_sqrt_quad ha).mono_set (uIcc_subset_uIcc_left hmem_u)
  have hnum : ContinuousOn (fun s : ℝ ↦ Real.sqrt (c ^ 2 - 2 * s))
      (uIcc (-a) (min a (c ^ 2 / 2))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ Real.sqrt (c ^ 2 - 2 * s)).continuousOn
  convert hinv.continuousOn_mul hnum using 1; ext s
  simp only [halfPeriodIntegrand, div_eq_mul_inv, one_mul]

/-- Strict positivity of `halfPeriodIntegral ℰ c` for $c > 0$ and $\mathcal{E} > 0$. -/
lemma halfPeriodIntegral_pos {c ℰ : ℝ} (hc : 0 < c) (hℰ : 0 < ℰ) : 0 < halfPeriodIntegral ℰ c := by
  set a := Real.sqrt (2 * ℰ); set m := min a (c ^ 2 / 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ham : -a < m := lt_min (by linarith) (by linarith [sq_pos_of_pos hc])
  unfold halfPeriodIntegral; rw [intervalIntegral.integral_of_le ham.le]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-a) m)] halfPeriodIntegrand ℰ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
    unfold halfPeriodIntegrand; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (intervalIntegrable_halfPeriodIntegrand hc hℰ).1]
  have hsub : Ioo (-a) m ⊆ Function.support (halfPeriodIntegrand ℰ c) ∩ Ioc (-a) m := fun s hs ↦ by
    have hsq_lt := sq_lt_of_abs_lt_sqrt hℰ.le (abs_lt.mpr ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
    refine ⟨ne_of_gt ?_, Ioo_subset_Ioc_self hs⟩; unfold halfPeriodIntegrand
    exact div_pos (Real.sqrt_pos.mpr (by linarith [hs.2.trans_le (min_le_right _ _)]))
      (Real.sqrt_pos.mpr (by linarith))
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ham))
    (measure_mono hsub)

/-- Continuity, interior derivative, and strict monotonicity of the antiderivative
$s \mapsto \int_{-\sqrt{2\mathcal{E}}}^s \mathrm{halfPeriodIntegrand}(\mathcal{E}, c, t)\,dt$. -/
lemma halfPeriodAntideriv_props {c ℰ : ℝ} (hc : 0 < c) (hℰ : 0 < ℰ) :
    let m := min (Real.sqrt (2 * ℰ)) (c ^ 2 / 2)
    let F : ℝ → ℝ := fun s ↦ ∫ t in (-Real.sqrt (2 * ℰ))..s, halfPeriodIntegrand ℰ c t
    ContinuousOn F (Icc (-Real.sqrt (2 * ℰ)) m) ∧
      (∀ s ∈ Ioo (-Real.sqrt (2 * ℰ)) m, HasDerivAt F (halfPeriodIntegrand ℰ c s) s) ∧
      StrictMonoOn F (Icc (-Real.sqrt (2 * ℰ)) m) := by
  dsimp only; set a := Real.sqrt (2 * ℰ); set m := min a (c ^ 2 / 2)
  have hint := intervalIntegrable_halfPeriodIntegrand hc hℰ
  have ham : -a ≤ m := le_min (by linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * ℰ)])
    (by linarith [sq_pos_of_pos hc, Real.sqrt_nonneg (2 * ℰ)])
  have hcont : ContinuousOn (fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t) (Icc (-a) m) := by
    refine (intervalIntegral.continuousOn_primitive_Icc
      (hint.1.congr_set_ae Ioc_ae_eq_Icc.symm)).congr fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hsm : StronglyMeasurable (halfPeriodIntegrand ℰ c) :=
    (by unfold halfPeriodIntegrand; measurability :
      Measurable (halfPeriodIntegrand ℰ c)).stronglyMeasurable
  have hderiv : ∀ s ∈ Ioo (-a) m, HasDerivAt (fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t)
      (halfPeriodIntegrand ℰ c s) s := fun s hs ↦ by
    have hsq_lt := sq_lt_of_abs_lt_sqrt hℰ.le (abs_lt.mpr ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
    exact intervalIntegral.integral_hasDerivAt_right
      (hint.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ham ▸ Ioo_subset_Icc_self hs)))
      hsm.stronglyMeasurableAtFilter
      (((continuous_const.sub (continuous_const.mul continuous_id)).sqrt.continuousAt).div
        ((continuous_const.sub (continuous_pow 2)).sqrt.continuousAt) (by positivity))
  refine ⟨hcont, hderiv, strictMonoOn_of_deriv_pos (convex_Icc (-a) m) hcont fun s hs ↦ ?_⟩
  have hs' : s ∈ Ioo (-a) m := by rwa [interior_Icc] at hs
  rw [(hderiv s hs').deriv]; unfold halfPeriodIntegrand
  have hsq_lt := sq_lt_of_abs_lt_sqrt hℰ.le (abs_lt.mpr ⟨hs'.1, hs'.2.trans_le (min_le_left _ _)⟩)
  exact div_pos (Real.sqrt_pos.mpr (by linarith [hs'.2.trans_le (min_le_right _ _)]))
    (Real.sqrt_pos.mpr (by linarith))

private lemma cusp_right_expansion {c ℰ u₁ u₀ : ℝ} {η : ℝ → ℝ} (hc : 0 < c)
    (hℰ : energyCrit c < ℰ) (hu : u₁ < u₀) (hcont : ContinuousOn η (Icc u₁ u₀))
    (hdiff : DifferentiableOn ℝ η (Ioo u₁ u₀))
    (hderiv_eq : ∀ u ∈ Ioo u₁ u₀,
      deriv η u = -Real.sqrt (2 * ℰ - η u ^ 2) / Real.sqrt (c ^ 2 - 2 * η u))
    (hlt : ∀ u ∈ Ioo u₁ u₀, η u < c ^ 2 / 2) (hleft : η u₁ = c ^ 2 / 2) :
    (fun u ↦ η u - (c ^ 2 / 2 - (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) *
      (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) * |u - u₁| ^ ((2 : ℝ) / 3))) =O[nhdsWithin u₁ (Ioi u₁)]
      (fun u ↦ |u - u₁| ^ ((4 : ℝ) / 3)) := by
  set α : ℝ := 8 * (ℰ - energyCrit c); have hα : 0 < α := by linarith
  have hy_cont : ContinuousOn (fun u ↦ c ^ 2 - 2 * η u) (Icc u₁ u₀) :=
    continuousOn_const.sub (continuousOn_const.mul hcont)
  have hy_zero : c ^ 2 - 2 * η u₁ = 0 := by rw [hleft]; ring
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.continuousWithinAt_iff.mp
    (hy_cont.continuousWithinAt ⟨le_rfl, hu.le⟩) (c ^ 2) (sq_pos_of_pos hc)
  set u₂ : ℝ := u₁ + min ((u₀ - u₁) / 2) (δ / 2)
  have hu₂_gt : u₁ < u₂ := by linarith [lt_min (by linarith : 0 < (u₀ - u₁) / 2) (half_pos hδ_pos)]
  have hu₂_lt : u₂ < u₀ := by linarith [min_le_left ((u₀ - u₁) / 2) (δ / 2), hu]
  have hu₂_le : ∀ u ∈ Ioc u₁ u₂, u ∈ Ioo u₁ u₀ ∧ c ^ 2 - 2 * η u ≤ c ^ 2 := fun u hu' ↦ by
    have hb := hball ⟨hu'.1.le, hu'.2.trans hu₂_lt.le⟩ (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu'.1)]
      linarith [hu'.2, min_le_right ((u₀ - u₁) / 2) (δ / 2), hδ_pos])
    rw [hy_zero, Real.dist_eq, sub_zero, abs_lt] at hb
    exact ⟨⟨hu'.1, hu'.2.trans_lt hu₂_lt⟩, hb.2.le⟩
  set z : ℝ → ℝ := fun u ↦ (c ^ 2 - 2 * η u) ^ ((3 / 2 : ℝ))
  have hz_zero : z u₁ = 0 := by
    simp [z, hy_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have hz_cont : ContinuousOn z (Icc u₁ u₂) :=
    (hy_cont.mono (Icc_subset_Icc_right hu₂_lt.le)).rpow_const fun _ _ ↦ Or.inr (by norm_num)
  have hz_deriv : ∀ u ∈ Ioo u₁ u₂,
      HasDerivAt z ((3 / 2 : ℝ) *
        Real.sqrt (α + 2 * c ^ 2 * (c ^ 2 - 2 * η u) - (c ^ 2 - 2 * η u) ^ 2)) u := fun u hu ↦ by
    have hu_sub := (hu₂_le u ⟨hu.1, hu.2.le⟩).1
    set y := c ^ 2 - 2 * η u; have hy_pos : 0 < y := by linarith [hlt u hu_sub]
    have hy_deriv : HasDerivAt (fun t ↦ c ^ 2 - 2 * η t) (-2 * deriv η u) u := by
      convert (hasDerivAt_const u (c ^ 2)).sub
        ((hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu_sub)).hasDerivAt.const_mul 2) using 1
      ring
    convert hy_deriv.rpow_const (Or.inl hy_pos.ne') using 1
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, hderiv_eq u hu_sub]
    have hrad : 2 * ℰ - η u ^ 2 = (α + 2 * c ^ 2 * y - y ^ 2) / 4 := by
      dsimp only [α, y]; rw [energyCrit_def]; ring
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hy_ne : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy_pos).ne'
    have hy_le := (hu₂_le u ⟨hu.1, hu.2.le⟩).2
    dsimp only [y] at hrad hy_ne ⊢
    rw [hrad, Real.sqrt_div (by nlinarith [sq_nonneg (c ^ 2 - 2 * η u)]), hsq4]; field_simp [hy_ne]
  set Mz : ℝ := (3 / 2 : ℝ) * Real.sqrt (α + 4 * c ^ 4); have hMz_pos : 0 < Mz := by positivity
  have hz_bounds1 : ∀ u ∈ Icc u₁ u₂,
      (3 / 2 : ℝ) * Real.sqrt α * (u - u₁) ≤ z u ∧ z u ≤ Mz * (u - u₁) := fun u hu ↦
    ⟨le_mul_sub_of_hasDerivAt hu.1 (hz_cont.mono (Icc_subset_Icc_right hu.2))
      (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans_le hu.2⟩) hz_zero fun x hx ↦ by
        have hx' : x ∈ Ioo u₁ u₂ := ⟨hx.1, hx.2.trans_le hu.2⟩
        have hy_le := (hu₂_le x ⟨hx'.1, hx'.2.le⟩).2
        have hy_nn : 0 ≤ c ^ 2 - 2 * η x := by linarith [hlt x (hu₂_le x ⟨hx'.1, hx'.2.le⟩).1]
        nlinarith [Real.sqrt_le_sqrt
          (by nlinarith : α ≤ α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2)],
     mul_sub_ge_of_hasDerivAt hu.1 (hz_cont.mono (Icc_subset_Icc_right hu.2))
      (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans_le hu.2⟩) hz_zero fun x hx ↦ by
        have hx' : x ∈ Ioo u₁ u₂ := ⟨hx.1, hx.2.trans_le hu.2⟩
        have hy_le := (hu₂_le x ⟨hx'.1, hx'.2.le⟩).2
        have hy_nn : 0 ≤ c ^ 2 - 2 * η x := by linarith [hlt x (hu₂_le x ⟨hx'.1, hx'.2.le⟩).1]
        dsimp only [Mz]; nlinarith [Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (c ^ 2 - 2 * η x)] :
          α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2 ≤ α + 4 * c ^ 4)]⟩
  have hy_rpow : ∀ u ∈ Icc u₁ u₂, c ^ 2 - 2 * η u = z u ^ ((2 : ℝ) / 3) := fun u hu ↦ by
    have hy_nn : 0 ≤ c ^ 2 - 2 * η u := by
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · linarith [hy_zero]
      · linarith [hlt u (hu₂_le u ⟨hgt, hu.2⟩).1]
    dsimp only [z]
    rw [← Real.rpow_mul hy_nn, show ((3 / 2 : ℝ) * ((2 : ℝ) / 3)) = 1 by norm_num, Real.rpow_one]
  set K : ℝ := (9 * c ^ 2 / (10 * Real.sqrt α)) * Mz ^ ((2 : ℝ) / 3)
  have hK_nn : 0 ≤ K := by positivity
  have hz_upper2 : ∀ u ∈ Icc u₁ u₂,
      z u ≤ (3 / 2 : ℝ) * Real.sqrt α * (u - u₁) + K * (u - u₁) ^ ((5 : ℝ) / 3) := fun u hu ↦ by
    have h := le_of_hasDerivAt_le (f := z)
      (g := (fun x ↦ (3 / 2 : ℝ) * Real.sqrt α * (x - u₁)) +
        (fun x ↦ K * (x - u₁) ^ ((5 : ℝ) / 3)))
      hu.1 (hz_cont.mono (Icc_subset_Icc_right hu.2))
      ((by fun_prop : ContinuousOn (fun x ↦ (3 / 2 : ℝ) * Real.sqrt α * (x - u₁)) (Icc u₁ u)).add
        (((continuous_id.sub continuous_const).continuousOn.rpow_const
          fun _ _ ↦ Or.inr (by norm_num)).const_mul K))
      (fun x hx ↦ hz_deriv x ⟨hx.1, hx.2.trans_le hu.2⟩)
      (fun x hx ↦ by
        have hsum := (((hasDerivAt_id x).sub_const u₁).const_mul ((3 / 2 : ℝ) * Real.sqrt α)).add
          ((((hasDerivAt_id x).sub_const u₁).rpow_const (p := (5 : ℝ) / 3)
            (Or.inl (sub_pos.mpr hx.1).ne')).const_mul K)
        rw [show (5 / 3 : ℝ) - 1 = 2 / 3 by norm_num] at hsum; exact hsum)
      (fun x hx ↦ by
        have hx' : x ∈ Ioo u₁ u₂ := ⟨hx.1, hx.2.trans_le hu.2⟩
        have hxp : 0 < x - u₁ := sub_pos.mpr hx'.1
        have hy_nn : 0 ≤ c ^ 2 - 2 * η x := by linarith [hlt x (hu₂_le x ⟨hx'.1, hx'.2.le⟩).1]
        have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
        have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
        have hexp : (Real.sqrt α + (c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x)) ^ 2 =
            α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) +
              (c ^ 2 / Real.sqrt α) ^ 2 * (c ^ 2 - 2 * η x) ^ 2 := by
          calc _ = Real.sqrt α ^ 2 + 2 * Real.sqrt α * ((c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x)) +
                (c ^ 2 / Real.sqrt α) ^ 2 * (c ^ 2 - 2 * η x) ^ 2 := by ring
            _ = _ := by rw [hsq]; field_simp [hne]
        have hsqrt_le : Real.sqrt (α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2) ≤
            Real.sqrt α + (c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x) :=
          Real.sqrt_le_iff.mpr ⟨by positivity,
            by rw [hexp]; nlinarith [sq_nonneg (c ^ 2 - 2 * η x), sq_nonneg (c ^ 2 / Real.sqrt α)]⟩
        have hy_ub : c ^ 2 - 2 * η x ≤ Mz ^ ((2 : ℝ) / 3) * (x - u₁) ^ ((2 : ℝ) / 3) := by
          rw [hy_rpow x ⟨hx'.1.le, hx'.2.le⟩, ← Real.mul_rpow hMz_pos.le hxp.le]
          exact Real.rpow_le_rpow (by positivity) (hz_bounds1 x ⟨hx'.1.le, hx'.2.le⟩).2
            (by norm_num)
        have hK_eq : K * (5 / 3 : ℝ) =
            (3 / 2 : ℝ) * (c ^ 2 / Real.sqrt α) * Mz ^ ((2 : ℝ) / 3) := by
          dsimp only [K]; ring
        dsimp only [id_eq]
        calc (3 / 2 : ℝ) * Real.sqrt (α + 2 * c ^ 2 * (c ^ 2 - 2 * η x) - (c ^ 2 - 2 * η x) ^ 2)
            ≤ (3 / 2 : ℝ) * (Real.sqrt α + (c ^ 2 / Real.sqrt α) * (c ^ 2 - 2 * η x)) :=
              mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
          _ ≤ (3 / 2 : ℝ) * (Real.sqrt α +
                (c ^ 2 / Real.sqrt α) * (Mz ^ ((2 : ℝ) / 3) * (x - u₁) ^ ((2 : ℝ) / 3))) := by
              gcongr
          _ = (3 / 2 : ℝ) * Real.sqrt α * 1 + K * (1 * (5 / 3) * (x - u₁) ^ ((2 : ℝ) / 3)) := by
              linear_combination -(x - u₁) ^ ((2 : ℝ) / 3) * hK_eq)
    dsimp only [Pi.add_apply] at h
    simp only [hz_zero, sub_self, Real.zero_rpow (by norm_num : (5 / 3 : ℝ) ≠ 0), sub_zero] at h
    linarith
  set A₀ : ℝ := ((3 / 2 : ℝ) * Real.sqrt α) ^ ((2 : ℝ) / 3)
  have hA₀_eq : (1 / 2 : ℝ) * A₀ =
      (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) := by
    refine (Real.rpow_left_inj (by positivity) (by positivity) (by norm_num : (3 : ℝ) ≠ 0)).mp ?_
    have hL : ((1 / 2 : ℝ) * A₀) ^ (3 : ℝ) = (9 / 4 : ℝ) * (ℰ - energyCrit c) := by
      dsimp only [A₀]; rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * 3 = 2 by norm_num,
        Real.rpow_two, mul_pow, Real.sq_sqrt hα.le]; dsimp only [α]; norm_num; ring
    have hR : ((3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - energyCrit c) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) =
        (9 / 4 : ℝ) * (ℰ - energyCrit c) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by linarith), show ((2 : ℝ) / 3) * 3 = 2 by norm_num,
        show ((1 : ℝ) / 3) * 3 = 1 by norm_num, Real.rpow_two, Real.rpow_one]; norm_num
    rw [hL, hR]
  set C : ℝ := (1 / 3 : ℝ) * A₀ * (K / ((3 / 2 : ℝ) * Real.sqrt α))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT hu₂_gt] with u hu
  have hxp : 0 < u - u₁ := sub_pos.mpr hu.1; have habs_u : |u - u₁| = u - u₁ := abs_of_pos hxp
  set ε : ℝ := (K / ((3 / 2 : ℝ) * Real.sqrt α)) * (u - u₁) ^ ((2 : ℝ) / 3)
  have hε_nn : 0 ≤ ε := by positivity
  have hz_factor : z u ≤ ((3 / 2 : ℝ) * Real.sqrt α * (u - u₁)) * (1 + ε) := by
    have hpow53 : (u - u₁) ^ ((5 : ℝ) / 3) = (u - u₁) * (u - u₁) ^ ((2 : ℝ) / 3) := by
      conv_lhs => rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add hxp, Real.rpow_one]
    have hmul : ((3 / 2 : ℝ) * Real.sqrt α * (u - u₁)) * (1 + ε) =
        (3 / 2 : ℝ) * Real.sqrt α * (u - u₁) + K * (u - u₁) ^ ((5 : ℝ) / 3) := by
      dsimp only [ε]; rw [hpow53]; field_simp [(Real.sqrt_pos.mpr hα).ne']
    rw [hmul]; exact hz_upper2 u ⟨hu.1.le, hu.2.le⟩
  have hy_lb : A₀ * (u - u₁) ^ ((2 : ℝ) / 3) ≤ c ^ 2 - 2 * η u := by
    rw [hy_rpow u ⟨hu.1.le, hu.2.le⟩]; dsimp only [A₀]; rw [← Real.mul_rpow (by positivity) hxp.le]
    exact Real.rpow_le_rpow (by positivity) (hz_bounds1 u ⟨hu.1.le, hu.2.le⟩).1 (by norm_num)
  have hy_ub : c ^ 2 - 2 * η u ≤ A₀ * (u - u₁) ^ ((2 : ℝ) / 3) * (1 + (2 / 3 : ℝ) * ε) := by
    rw [hy_rpow u ⟨hu.1.le, hu.2.le⟩]
    calc z u ^ ((2 : ℝ) / 3) ≤ (((3 / 2 : ℝ) * Real.sqrt α * (u - u₁)) * (1 + ε)) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow
            (by nlinarith [(hz_bounds1 u ⟨hu.1.le, hu.2.le⟩).1, Real.sqrt_pos.mpr hα])
            hz_factor (by norm_num)
      _ = A₀ * (u - u₁) ^ ((2 : ℝ) / 3) * (1 + ε) ^ ((2 : ℝ) / 3) := by
          rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by positivity) hxp.le]
      _ ≤ A₀ * (u - u₁) ^ ((2 : ℝ) / 3) * (1 + (2 / 3 : ℝ) * ε) := by
          have hcube : ((1 + ε) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) ≤ (1 + (2 / 3 : ℝ) * ε) ^ (3 : ℝ) := by
            rw [← Real.rpow_mul (by positivity), show ((2 : ℝ) / 3) * 3 = (2 : ℝ) by norm_num,
              Real.rpow_two, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have hdiff_cube :
                (1 + (2 / 3 : ℝ) * ε) ^ 3 - (1 + ε) ^ 2 =
                  (1 / 3 : ℝ) * ε ^ 2 + (8 / 27 : ℝ) * ε ^ 3 := by ring
            have hdiff_nn : 0 ≤ (1 / 3 : ℝ) * ε ^ 2 + (8 / 27 : ℝ) * ε ^ 3 := by positivity
            linarith
          exact mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow_iff (Real.rpow_nonneg (by positivity) _) (by positivity)
              (by norm_num : (0 : ℝ) < 3)).mp hcube) (by positivity)
  rw [show η u - (c ^ 2 / 2 - (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) *
      |u - u₁| ^ ((2 : ℝ) / 3)) =
      (-(1 / 2 : ℝ)) * ((c ^ 2 - 2 * η u) - A₀ * (u - u₁) ^ ((2 : ℝ) / 3))
      by rw [habs_u, ← hA₀_eq]; ring,
    habs_u, Real.norm_of_nonneg (Real.rpow_nonneg hxp.le _), Real.norm_eq_abs, abs_mul,
    abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), abs_of_nonneg (by linarith)]
  have hpow43 : (u - u₁) ^ ((2 : ℝ) / 3) * (u - u₁) ^ ((2 : ℝ) / 3) = (u - u₁) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_add hxp, show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num]
  have hprod : (1 / 2 : ℝ) * (A₀ * (u - u₁) ^ ((2 : ℝ) / 3) * ((2 / 3 : ℝ) * ε)) =
      C * (u - u₁) ^ ((4 : ℝ) / 3) := by dsimp only [C, ε]; rw [← hpow43]; ring
  nlinarith

/-- **Lemma 3** (`lemma-3`, `sol-expansion`): For $c > 0$ and supercritical energy
$\mathcal{E} > \mathcal{E}_c$, any solution $\eta \in C^0([u_-, u_+]) \cap C^2(u_-, u_+)$
with $\eta(u) < c^2/2$ on $(u_-, u_+)$ and $\eta(u_\pm) = c^2/2$ has finite interval length
$u_+ - u_- = 2 \int_{-\sqrt{2\mathcal{E}}}^{c^2/2}
\frac{\sqrt{c^2 - 2s}}{\sqrt{2\mathcal{E} - s^2}}\,ds$
and satisfies the $|u - u_\pm|^{2/3}$ cusp expansion as $u \to u_\pm$. -/
theorem lemma_3_cusp_asymptotics {c ℰ u₁ u₂ : ℝ} {η : ℝ → ℝ} (hc : 0 < c)
    (hℰ : energyCrit c < ℰ) (hu : u₁ < u₂) (hcont : ContinuousOn η (Icc u₁ u₂))
    (hode : IsTravelingWaveODEOn c η (Ioo u₁ u₂))
    (hlt : ∀ u ∈ Ioo u₁ u₂, η u < c ^ 2 / 2)
    (henergy : ∀ u ∈ Ioo u₁ u₂, firstIntegral c (η u) (deriv η u) = ℰ)
    (hleft : η u₁ = c ^ 2 / 2) (hright : η u₂ = c ^ 2 / 2) :
    u₂ - u₁ = 2 * ∫ s in (-Real.sqrt (2 * ℰ))..(c ^ 2 / 2), halfPeriodIntegrand ℰ c s ∧
      (fun u ↦ η u - (c ^ 2 / 2 - (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) *
        (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) * |u - u₁| ^ ((2 : ℝ) / 3))) =O[nhdsWithin u₁ (Ioi u₁)]
        (fun u ↦ |u - u₁| ^ ((4 : ℝ) / 3)) ∧
      (fun u ↦ η u - (c ^ 2 / 2 - (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) *
        (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) * |u - u₂| ^ ((2 : ℝ) / 3))) =O[nhdsWithin u₂ (Iio u₂)]
        (fun u ↦ |u - u₂| ^ ((4 : ℝ) / 3)) := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ
  obtain ⟨hode_c2, hode_eq⟩ := isTravelingWaveODEOn_iff.mp hode
  have hdiff : DifferentiableOn ℝ η (Ioo u₁ u₂) := hode_c2.differentiableOn (by decide)
  have hd1_on : ContDiffOn ℝ 1 (deriv η) (Ioo u₁ u₂) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hode_c2).2.2
  have hlt_sqrt : c ^ 2 / 2 < Real.sqrt (2 * ℰ) := by
    refine Real.lt_sqrt_of_sq_lt ?_; rw [energyCrit_def] at hℰ; linarith
  have hcrit_char : ∀ w ∈ Ioo u₁ u₂, deriv η w = 0 →
      η w = -Real.sqrt (2 * ℰ) ∧ 0 < deriv (deriv η) w := fun w hw hd0 ↦ by
    have he := henergy w hw; rw [firstIntegral_def, hd0] at he
    have hηw : η w = -Real.sqrt (2 * ℰ) := by
      nlinarith [hlt w hw, Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ)]
    have hode_w := hode_eq w hw; rw [hd0, hηw] at hode_w
    have hpos_num : 0 < Real.sqrt (2 * ℰ) := Real.sqrt_pos.mpr (by positivity)
    have hpos_den : 0 < c ^ 2 - 2 * (-Real.sqrt (2 * ℰ)) := by linarith [sq_pos_of_pos hc, hpos_num]
    exact ⟨hηw, by nlinarith⟩
  obtain ⟨u₀, hu₀_mem, hu₀_deriv⟩ := exists_deriv_eq_zero hu hcont (hleft.trans hright.symm)
  have hno_crit_lt : ∀ p q, p ∈ Ioo u₁ u₂ → q ∈ Ioo u₁ u₂ →
      deriv η p = 0 → deriv η q = 0 → p < q → False := fun p q hp hq hdp hdq hpq ↦ by
    have hsub_ioo : Icc p q ⊆ Ioo u₁ u₂ := Icc_subset_Ioo hp.1 hq.2
    have hsub_icc : Icc p q ⊆ Icc u₁ u₂ := Icc_subset_Icc hp.1.le hq.2.le
    obtain ⟨m, hm_mem, hm_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpq.le) (hcont.mono hsub_icc)
    have hd2_at : ∀ r ∈ Ioo u₁ u₂, HasDerivAt (deriv η) (deriv (deriv η) r) r := fun r hr ↦
      ((hd1_on.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
    have hm_ne_p : m ≠ p := fun hmp ↦ by
      obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (hd2_at p hp)) _ (hcrit_char p hp hdp).2
      set x := p + min ((q - p) / 2) (δ / 2)
      have hpx : p < x := by linarith [lt_min (half_pos (sub_pos.mpr hpq)) (half_pos hδ)]
      have hxq : x ≤ q := by linarith [min_le_left ((q - p) / 2) (δ / 2), hpq]
      obtain ⟨c', hc', hslope⟩ := exists_hasDerivAt_eq_slope η (deriv η) hpx
        (hcont.mono (hsub_icc.trans' (Icc_subset_Icc_right hxq)))
        (fun t ht ↦ (hdiff.differentiableAt
          (isOpen_Ioo.mem_nhds (hsub_ioo ⟨ht.1.le, ht.2.le.trans hxq⟩))).hasDerivAt)
      have h1 := hb hc'.1.ne' (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc'.1)]
        linarith [hc'.2, min_le_right ((q - p) / 2) (δ / 2), hδ])
      rw [slope_def_field, hdp, sub_zero, Real.dist_eq, abs_lt] at h1
      have hc_pos : 0 < deriv η c' :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hc'.1)).mp (by linarith)
      rw [hslope] at hc_pos; have hm_le : η x ≤ η p := hmp ▸ hm_max ⟨hpx.le, hxq⟩
      nlinarith [(div_pos_iff_of_pos_right (sub_pos.mpr hpx)).mp hc_pos]
    have hm_ne_q : m ≠ q := fun hmq ↦ by
      obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (hasDerivAt_iff_tendsto_slope.mp (hd2_at q hq)) _ (hcrit_char q hq hdq).2
      set x := q - min ((q - p) / 2) (δ / 2)
      have hpx : p ≤ x := by linarith [min_le_left ((q - p) / 2) (δ / 2), hpq]
      have hxq : x < q := by linarith [lt_min (half_pos (sub_pos.mpr hpq)) (half_pos hδ)]
      obtain ⟨c', hc', hslope⟩ := exists_hasDerivAt_eq_slope η (deriv η) hxq
        (hcont.mono (hsub_icc.trans' (Icc_subset_Icc_left hpx)))
        (fun t ht ↦ (hdiff.differentiableAt
          (isOpen_Ioo.mem_nhds (hsub_ioo ⟨hpx.trans ht.1.le, ht.2.le⟩))).hasDerivAt)
      have h1 := hb hc'.2.ne (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc'.2)]
        linarith [hc'.1, min_le_right ((q - p) / 2) (δ / 2), hδ])
      rw [slope_def_field, hdq, sub_zero, Real.dist_eq, abs_lt] at h1
      have hc_neg : deriv η c' < 0 :=
        ((div_pos_iff.mp (by linarith [h1.1] : 0 < deriv η c' / (c' - q))).resolve_left
          (fun h ↦ by linarith [h.2, hc'.2])).1
      rw [hslope] at hc_neg; have hm_le : η x ≤ η q := hmq ▸ hm_max ⟨hpx, hxq.le⟩
      nlinarith [(div_neg_iff.mp hc_neg).resolve_left (fun h ↦ by linarith [h.2])]
    have hm_ioo : m ∈ Ioo p q :=
      ⟨lt_of_le_of_ne hm_mem.1 (Ne.symm hm_ne_p), lt_of_le_of_ne hm_mem.2 hm_ne_q⟩
    have hloc := hm_max.isLocalMax (Icc_mem_nhds hm_ioo.1 hm_ioo.2)
    have := TauCeti.deriv_deriv_nonpos_of_isLocalMax
      (hdiff.differentiableAt (isOpen_Ioo.mem_nhds (hsub_ioo hm_mem))).continuousAt hloc
    linarith [(hcrit_char m (hsub_ioo hm_mem) hloc.deriv_eq_zero).2]
  have hu₀_unique : ∀ w ∈ Ioo u₁ u₂, deriv η w = 0 → w = u₀ := fun w hw hdw ↦ by
    rcases lt_trichotomy w u₀ with hlt_w | rfl | hgt_w
    · exact False.elim (hno_crit_lt w u₀ hw hu₀_mem hdw hu₀_deriv hlt_w)
    · rfl
    · exact False.elim (hno_crit_lt u₀ w hu₀_mem hw hu₀_deriv hdw hgt_w)
  have hηu₀ : η u₀ = -Real.sqrt (2 * ℰ) := (hcrit_char u₀ hu₀_mem hu₀_deriv).1
  have hbounds_all : ∀ u ∈ Ioo u₁ u₂, -Real.sqrt (2 * ℰ) ≤ η u := fun u hu' ↦ by
    have he := henergy u hu'; rw [firstIntegral_def] at he
    have hpos_den : 0 < c ^ 2 - 2 * η u := by linarith [hlt u hu']
    have hsq : η u ^ 2 ≤ 2 * ℰ := by nlinarith [sq_nonneg (deriv η u)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ)]
  have hneg_of_ne : ∀ {g : ℝ → ℝ} {b : ℝ}, u₁ < b → ContinuousOn g (Icc u₁ b) →
      DifferentiableOn ℝ g (Ioo u₁ b) → ContinuousOn (deriv g) (Ioo u₁ b) →
      (∀ u ∈ Ioo u₁ b, deriv g u ≠ 0) → g b < g u₁ → ∀ u ∈ Ioo u₁ b, deriv g u < 0 := by
    intro g b hub hcg hdg hdc hd_ne hgt u hu'; by_contra hge; push Not at hge
    have hpos_u : 0 < deriv g u := lt_of_le_of_ne hge (Ne.symm (hd_ne u hu'))
    have hpos_all : ∀ t ∈ Ioo u₁ b, 0 < deriv g t := fun t ht ↦ by
      by_contra hle; push Not at hle
      have hneg_t : deriv g t < 0 := lt_of_le_of_ne hle (hd_ne t ht)
      rcases le_total t u with htu | hut
      · obtain ⟨z, hz1, hz2⟩ :=
          intermediate_value_Icc htu (hdc.mono (Icc_subset_Ioo ht.1 hu'.2))
            ⟨hneg_t.le, hpos_u.le⟩
        exact hd_ne z ⟨ht.1.trans_le hz1.1, hz1.2.trans_lt hu'.2⟩ hz2
      · obtain ⟨z, hz1, hz2⟩ :=
          intermediate_value_Icc' hut (hdc.mono (Icc_subset_Ioo hu'.1 ht.2))
            ⟨hneg_t.le, hpos_u.le⟩
        exact hd_ne z ⟨hu'.1.trans_le hz1.1, hz1.2.trans_lt ht.2⟩ hz2
    have hle := le_of_hasDerivAt_le hub.le (by fun_prop) hcg
      (fun t _ ↦ hasDerivAt_const t (g u₁))
      (fun t ht ↦ (hdg.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
      (fun t ht ↦ (hpos_all t ht).le)
    linarith
  have hneg_left : ∀ u ∈ Ioo u₁ u₀, deriv η u < 0 :=
    hneg_of_ne hu₀_mem.1 (hcont.mono (Icc_subset_Icc_right hu₀_mem.2.le))
      (hdiff.mono (Ioo_subset_Ioo_right hu₀_mem.2.le))
      (hd1_on.continuousOn.mono (Ioo_subset_Ioo_right hu₀_mem.2.le))
      (fun u hu' hd0 ↦ hu'.2.ne (hu₀_unique u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩ hd0))
      (by linarith [hleft, hηu₀, Real.sqrt_pos.mpr (by positivity : 0 < 2 * ℰ), sq_pos_of_pos hc])
  have hderiv_neg_left : ∀ u ∈ Ioo u₁ u₀,
      deriv η u = -Real.sqrt (2 * ℰ - η u ^ 2) / Real.sqrt (c ^ 2 - 2 * η u) := fun u hu' ↦
    neg_deriv_of_energy_and_nonpos (by linarith [hlt u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩])
      (henergy u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩) (hneg_left u hu').le
  let η_rev : ℝ → ℝ := fun t ↦ η (u₂ + u₁ - t); set u₀_rev : ℝ := u₂ + u₁ - u₀
  have hu₀_rev_ioo : u₀_rev ∈ Ioo u₁ u₂ := ⟨by linarith [hu₀_mem.2], by linarith [hu₀_mem.1]⟩
  have hrev_mem : ∀ t ∈ Ioo u₁ u₀_rev, u₂ + u₁ - t ∈ Ioo u₁ u₂ := fun t ht ↦ by
    dsimp only [u₀_rev] at ht; exact ⟨by linarith [ht.2, hu₀_mem.1], by linarith [ht.1]⟩
  have hrev_cont : ContinuousOn η_rev (Icc u₁ u₀_rev) :=
    hcont.comp (by fun_prop) fun t ht ↦ by
      dsimp only [u₀_rev] at ht; exact ⟨by linarith [ht.2, hu₀_mem.1], by linarith [ht.1]⟩
  have hrev_diff : DifferentiableOn ℝ η_rev (Ioo u₁ u₀_rev) :=
    hdiff.comp (by fun_prop) fun t ht ↦ hrev_mem t ht
  have hrev_d1 : ∀ t ∈ Ioo u₁ u₀_rev, deriv η_rev t = -deriv η (u₂ + u₁ - t) := fun t ht ↦
    (((hdiff.differentiableAt (isOpen_Ioo.mem_nhds (hrev_mem t ht))).hasDerivAt.comp t
      ((hasDerivAt_const t (u₂ + u₁)).sub (hasDerivAt_id t))).congr_deriv (by ring)).deriv
  have hneg_rev : ∀ t ∈ Ioo u₁ u₀_rev, deriv η_rev t < 0 :=
    hneg_of_ne hu₀_rev_ioo.1 hrev_cont hrev_diff
      ((hd1_on.continuousOn.comp (f := fun t ↦ u₂ + u₁ - t) (by fun_prop)
        fun t ht ↦ hrev_mem t ht).neg.congr fun t ht ↦ by rw [hrev_d1 t ht]; rfl)
      (fun t ht hd0 ↦ by
        rw [hrev_d1 t ht] at hd0; dsimp only [u₀_rev] at ht
        have := hu₀_unique (u₂ + u₁ - t) (hrev_mem t ht) (neg_eq_zero.mp hd0); linarith [ht.2])
      (by dsimp only [η_rev, u₀_rev]; ring_nf
          linarith [hright, hηu₀, Real.sqrt_pos.mpr (by positivity : 0 < 2 * ℰ), sq_pos_of_pos hc])
  have hrev_deriv : ∀ t ∈ Ioo u₁ u₀_rev,
      deriv η_rev t = -Real.sqrt (2 * ℰ - η_rev t ^ 2) / Real.sqrt (c ^ 2 - 2 * η_rev t) :=
    fun t ht ↦ by
      have hen_t : firstIntegral c (η_rev t) (deriv η_rev t) = ℰ := by
        have := henergy _ (hrev_mem t ht); rw [firstIntegral_def] at this ⊢
        rw [hrev_d1 t ht, neg_sq]; exact this
      exact neg_deriv_of_energy_and_nonpos (by linarith [hlt _ (hrev_mem t ht)]) hen_t
        (hneg_rev t ht).le
  set a := Real.sqrt (2 * ℰ)
  have hmin_eq : min a (c ^ 2 / 2) = c ^ 2 / 2 := min_eq_right hlt_sqrt.le
  obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [hmin_eq] at hF_cont hF_deriv
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  have hlen_half : ∀ {g : ℝ → ℝ} {b : ℝ}, u₁ < b → ContinuousOn g (Icc u₁ b) →
      DifferentiableOn ℝ g (Ioo u₁ b) → (∀ u ∈ Ioo u₁ b, -a ≤ g u ∧ g u < c ^ 2 / 2) →
      (∀ u ∈ Ioo u₁ b, firstIntegral c (g u) (deriv g u) = ℰ) →
      (∀ u ∈ Ioo u₁ b, deriv g u < 0) →
      (∀ u ∈ Ioo u₁ b, deriv g u = -Real.sqrt (2 * ℰ - g u ^ 2) / Real.sqrt (c ^ 2 - 2 * g u)) →
      g u₁ = c ^ 2 / 2 → g b = -a → b - u₁ = F (c ^ 2 / 2) := by
    intro g b hub hcg hdg hb hen hneg hder_g hgl hgr
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hmem_g : ∀ u ∈ Ioo u₁ b, -a < g u ∧ g u < c ^ 2 / 2 := fun u hu' ↦
      ⟨lt_of_le_of_ne (hb u hu').1 fun heq ↦ by
        have he := hen u hu'; rw [firstIntegral_def] at he
        have hpos_den : 0 < c ^ 2 - 2 * g u := by linarith [(hb u hu').2]
        have hsq : g u ^ 2 = 2 * ℰ := by rw [← heq, neg_sq]; exact Real.sq_sqrt (by positivity)
        have hneg_u := hneg u hu'; rw [hsq] at he
        have hsq0 : deriv g u ^ 2 = 0 :=
          (mul_eq_zero.mp (by linarith : (c ^ 2 - 2 * g u) * deriv g u ^ 2 = 0)).resolve_left
            hpos_den.ne'
        nlinarith, (hb u hu').2⟩
    have heq := eq_of_hasDerivAt_zero_Icc hub.le
      ((hF_cont.comp hcg fun u hu' ↦ by
        rcases eq_or_lt_of_le hu'.1 with rfl | hgt
        · rw [hgl]; exact ⟨by linarith [ha_pos, sq_pos_of_pos hc], le_rfl⟩
        · rcases eq_or_lt_of_le hu'.2 with rfl | hlt'
          · rw [hgr]; exact ⟨le_rfl, by linarith [ha_pos, sq_pos_of_pos hc]⟩
          · exact ⟨(hmem_g u ⟨hgt, hlt'⟩).1.le, (hmem_g u ⟨hgt, hlt'⟩).2.le⟩).add continuousOn_id)
      fun u hu' ↦ by
        convert ((hF_deriv (g u) (hmem_g u hu')).comp u
          (hdg.differentiableAt (isOpen_Ioo.mem_nhds hu')).hasDerivAt).add (hasDerivAt_id u)
          using 1
        rw [hder_g u hu']; unfold halfPeriodIntegrand
        have h1 := sq_lt_of_abs_lt_sqrt hℰ_pos.le
          (abs_lt.mpr ⟨(hmem_g u hu').1, (hmem_g u hu').2.trans hlt_sqrt⟩)
        have h2 : 0 < c ^ 2 - 2 * g u := by linarith [(hmem_g u hu').2]
        field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 2 * ℰ - g u ^ 2)).ne',
          (Real.sqrt_pos.mpr h2).ne']; ring
    dsimp only [Function.comp_apply, Pi.add_apply, id_eq] at heq
    rw [hgl, hgr] at heq; simp only [F, integral_same, zero_add] at heq; linarith
  have hlen1 := hlen_half hu₀_mem.1 (hcont.mono (Icc_subset_Icc_right hu₀_mem.2.le))
    (hdiff.mono (Ioo_subset_Ioo_right hu₀_mem.2.le))
    (fun u hu' ↦ ⟨hbounds_all u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩,
      hlt u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩⟩)
    (fun u hu' ↦ henergy u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩) hneg_left hderiv_neg_left hleft hηu₀
  have hlen2 := hlen_half hu₀_rev_ioo.1 hrev_cont hrev_diff
    (fun t ht ↦ ⟨hbounds_all _ (hrev_mem t ht), hlt _ (hrev_mem t ht)⟩)
    (fun t ht ↦ by
      have := henergy _ (hrev_mem t ht); rw [firstIntegral_def] at this ⊢
      rw [hrev_d1 t ht, neg_sq]; exact this)
    hneg_rev hrev_deriv (by dsimp only [η_rev]; rw [show u₂ + u₁ - u₁ = u₂ by ring]; exact hright)
    (by dsimp only [η_rev, u₀_rev]; rw [show u₂ + u₁ - (u₂ + u₁ - u₀) = u₀ by ring]; exact hηu₀)
  have hexp_left := cusp_right_expansion hc hℰ hu₀_mem.1
    (hcont.mono (Icc_subset_Icc_right hu₀_mem.2.le))
    (hdiff.mono (Ioo_subset_Ioo_right hu₀_mem.2.le)) hderiv_neg_left
    (fun u hu' ↦ hlt u ⟨hu'.1, hu'.2.trans hu₀_mem.2⟩) hleft
  have hexp_rev := cusp_right_expansion hc hℰ hu₀_rev_ioo.1 hrev_cont hrev_diff hrev_deriv
    (fun t ht ↦ hlt _ (hrev_mem t ht))
    (by dsimp only [η_rev]; rw [show u₂ + u₁ - u₁ = u₂ by ring]; exact hright)
  have hexp_right : (fun u ↦ η u - (c ^ 2 / 2 - (3 / 2 : ℝ) ^ ((2 : ℝ) / 3) *
      (ℰ - energyCrit c) ^ ((1 : ℝ) / 3) * |u - u₂| ^ ((2 : ℝ) / 3))) =O[nhdsWithin u₂ (Iio u₂)]
      (fun u ↦ |u - u₂| ^ ((4 : ℝ) / 3)) := by
    have hmap : Tendsto (fun u : ℝ ↦ u₂ + u₁ - u)
        (nhdsWithin u₂ (Iio u₂)) (nhdsWithin u₁ (Ioi u₁)) := by
      rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
      · simpa [sub_add_cancel_right] using (tendsto_const_nhds (x := u₂ + u₁)).sub
          (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (nhds u₂) (nhds u₂)))
      · filter_upwards [self_mem_nhdsWithin] with u hu'
        simp only [mem_Ioi, mem_Iio] at hu' ⊢; linarith
    have habs_eq : ∀ u : ℝ, |u₂ + u₁ - u - u₁| = |u - u₂| := fun u ↦ by
      rw [← abs_neg]; congr 1; ring
    refine (hexp_rev.comp_tendsto hmap).congr' (Eventually.of_forall fun u ↦ ?_)
      (Eventually.of_forall fun u ↦ ?_)
    · simp only [Function.comp_apply, η_rev]
      rw [show u₂ + u₁ - (u₂ + u₁ - u) = u by ring, habs_eq]
    · simp only [Function.comp_apply]; rw [habs_eq]
  exact ⟨by dsimp only [u₀_rev] at hlen2; linarith, hexp_left, hexp_right⟩

/-! ### Orbit construction by quadrature (`smoothOrbit` and `singularOrbit`) -/

/-- Monotone phase map
$\Phi(\theta) = \int_0^\theta \sqrt{c^2 - 2\sqrt{2\mathcal{E}}\cos\tau}\,d\tau$
for subcritical orbits $\mathcal{E} \in (0, \mathcal{E}_c)$. -/
@[expose] noncomputable def smoothAngleMap (c ℰ θ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..θ, Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.cos τ)

/-- Definitional unfolding of `smoothAngleMap`. -/
theorem smoothAngleMap_def (c ℰ θ : ℝ) :
    smoothAngleMap c ℰ θ =
      ∫ τ in (0 : ℝ)..θ, Real.sqrt (c ^ 2 - 2 * Real.sqrt (2 * ℰ) * Real.cos τ) := rfl

/-- Inverse angle coordinate $\Theta(u) = \Phi^{-1}(u)$ parametrizing `smoothOrbit`. -/
@[expose] noncomputable def smoothAngle (c ℰ u : ℝ) : ℝ :=
  Function.invFun (smoothAngleMap c ℰ) u

/-- Definitional unfolding of `smoothAngle`. -/
theorem smoothAngle_def (c ℰ u : ℝ) :
    smoothAngle c ℰ u = Function.invFun (smoothAngleMap c ℰ) u := rfl

/-- Canonical smooth even orbit $\eta(u; \mathcal{E}) = \sqrt{2\mathcal{E}} \cos \Theta(u)$
for $c > 0$ and $\mathcal{E} \in (0, \mathcal{E}_c)$. -/
@[expose] noncomputable def smoothOrbit (c ℰ u : ℝ) : ℝ :=
  Real.sqrt (2 * ℰ) * Real.cos (smoothAngle c ℰ u)

/-- Definitional unfolding of `smoothOrbit`. -/
theorem smoothOrbit_def (c ℰ u : ℝ) :
    smoothOrbit c ℰ u = Real.sqrt (2 * ℰ) * Real.cos (smoothAngle c ℰ u) := rfl

/-- Properties of `smoothOrbit c ℰ` for $c > 0$ and $\mathcal{E} \in (0, \mathcal{E}_c)$:
initial value $\sqrt{2\mathcal{E}}$, zero initial slope, $C^\infty$ smoothness, evenness,
$2 \cdot \mathrm{halfPeriodIntegral}(\mathcal{E}, c)$ periodicity, strict decrease on
$[0, \mathrm{halfPeriodIntegral}(\mathcal{E}, c)]$, ODE satisfaction on $\mathbb{R}$, and
constant energy $\mathcal{E}$. -/
theorem smoothOrbit_props {c ℰ : ℝ} (hc : 0 < c) (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) :
    smoothOrbit c ℰ 0 = Real.sqrt (2 * ℰ) ∧
      deriv (smoothOrbit c ℰ) 0 = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) (smoothOrbit c ℰ) ∧
      (∀ u : ℝ, smoothOrbit c ℰ (-u) = smoothOrbit c ℰ u) ∧
      Function.Periodic (smoothOrbit c ℰ) (2 * halfPeriodIntegral ℰ c) ∧
      StrictAntiOn (smoothOrbit c ℰ) (Icc 0 (halfPeriodIntegral ℰ c)) ∧
      IsTravelingWaveODEOn c (smoothOrbit c ℰ) univ ∧
      ∀ u : ℝ, firstIntegral c (smoothOrbit c ℰ u) (deriv (smoothOrbit c ℰ) u) = ℰ := by
  have hℰ_pos : 0 < ℰ := hℰ.1
  set a := Real.sqrt (2 * ℰ); have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hrad_min : 0 < c ^ 2 - 2 * a := by linarith
  have hrad_ge : ∀ τ : ℝ, c ^ 2 - 2 * a ≤ c ^ 2 - 2 * a * Real.cos τ := fun τ ↦ by
    nlinarith [Real.cos_le_one τ]
  set f : ℝ → ℝ := fun τ ↦ Real.sqrt (c ^ 2 - 2 * a * Real.cos τ)
  have hf_pos : ∀ τ : ℝ, 0 < f τ := fun τ ↦ Real.sqrt_pos.mpr (by linarith [hrad_ge τ])
  have hf_smooth : ContDiff ℝ ⊤ f :=
    (by fun_prop : ContDiff ℝ ⊤ fun τ : ℝ ↦ c ^ 2 - 2 * a * Real.cos τ).sqrt
      fun τ ↦ by linarith [hrad_ge τ]
  set Φ : ℝ → ℝ := smoothAngleMap c ℰ
  have hΦ0 : Φ 0 = 0 := by simp [Φ, smoothAngleMap]
  have hΦ_deriv : ∀ θ : ℝ, HasDerivAt Φ (f θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hf_smooth.continuous.intervalIntegrable 0 θ)
      hf_smooth.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hf_smooth.continuous.continuousAt
  have hΦ_diff : Differentiable ℝ Φ := fun x ↦ (hΦ_deriv x).differentiableAt
  have hΦ_cont : Continuous Φ := hΦ_diff.continuous
  have hΦ_mono : StrictMono Φ := strictMono_of_deriv_pos fun θ ↦ by
    rw [(hΦ_deriv θ).deriv]; exact hf_pos θ
  set m₀ := Real.sqrt (c ^ 2 - 2 * a); have hm₀ : 0 < m₀ := Real.sqrt_pos.mpr hrad_min
  have hΦ_surj : Function.Surjective Φ := fun y ↦ by
    set R := |y| / m₀ + 1; have hR : 0 ≤ R := by positivity
    have hmul : m₀ * R = |y| + m₀ := by
      dsimp only [R]; rw [mul_add, mul_div_cancel₀ _ hm₀.ne', mul_one]
    have htop := le_mul_sub_of_hasDerivAt (f := Φ) (f' := f) hR hΦ_cont.continuousOn
      (fun x _ ↦ hΦ_deriv x) hΦ0 (fun x _ ↦ Real.sqrt_le_sqrt (hrad_ge x))
    have hbot : Φ (-R) ≤ -(m₀ * R) := by
      have h := le_of_hasDerivAt_le (f := fun x ↦ m₀ * x) (g := Φ)
        (by linarith : -R ≤ 0) (by fun_prop) hΦ_cont.continuousOn
        (fun x _ ↦ by simpa using (hasDerivAt_id x).const_mul m₀) (fun x _ ↦ hΦ_deriv x)
        (fun x _ ↦ Real.sqrt_le_sqrt (hrad_ge x))
      rw [hΦ0, mul_zero, zero_sub, zero_sub] at h; linarith
    have hmem_y : y ∈ Icc (Φ (-R)) (Φ R) :=
      ⟨by linarith [neg_abs_le y, hm₀, hmul, hbot], by linarith [le_abs_self y, hm₀, hmul, htop]⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
      (hΦ_cont.continuousOn : ContinuousOn Φ (Icc (-R) R)) hmem_y
    exact ⟨θ, hθ⟩
  set Θ : ℝ → ℝ := smoothAngle c ℰ
  have hΦΘ : ∀ u : ℝ, Φ (Θ u) = u := fun u ↦ Function.rightInverse_invFun hΦ_surj u
  have hΘ_mono : StrictMono Θ := fun u v huv ↦ by
    by_contra hle; push Not at hle; have := hΦ_mono.monotone hle; rw [hΦΘ u, hΦΘ v] at this
    linarith
  have hΘ_cont : Continuous Θ := by
    let e := StrictMono.orderIsoOfSurjective Φ hΦ_mono hΦ_surj
    rw [show Θ = e.symm from
      funext fun u ↦ hΦ_mono.injective ((hΦΘ u).trans (e.apply_symm_apply u).symm)]
    exact e.symm.toHomeomorph.continuous
  have hΘ_deriv : ∀ u : ℝ, HasDerivAt Θ (1 / f (Θ u)) u := fun u ↦ by
    simpa only [one_div] using HasDerivAt.of_local_left_inverse hΘ_cont.continuousAt
      (hΦ_deriv (Θ u)) (hf_pos _).ne' (Eventually.of_forall hΦΘ)
  have hΘ_smooth : ContDiff ℝ (⊤ : ℕ∞) Θ := by
    refine contDiff_infty.mpr fun n ↦ ?_
    induction n with
    | zero => exact contDiff_zero.mpr hΘ_cont
    | succ n ih =>
      refine (contDiff_succ_iff_deriv (n := n)).mpr
        ⟨fun u ↦ (hΘ_deriv u).differentiableAt,
         fun htop ↦ absurd htop (WithTop.natCast_ne_top n), ?_⟩
      rw [show deriv Θ = fun u ↦ (f (Θ u))⁻¹ from
        funext fun u ↦ by rw [(hΘ_deriv u).deriv, one_div]]
      exact ((hf_smooth.of_le le_top).comp ih).inv fun u ↦ (hf_pos _).ne'
  have hΦ_pi : Φ Real.pi = halfPeriodIntegral ℰ c := by
    have hmin_eq : min a (c ^ 2 / 2) = a := min_eq_left ha_lt.le
    obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
    rw [hmin_eq] at hF_cont hF_deriv
    set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
    have heq := eq_of_hasDerivAt_zero_Icc Real.pi_pos.le
      ((hF_cont.comp (by fun_prop : ContinuousOn (fun θ ↦ a * Real.cos θ) (Icc 0 Real.pi))
        fun θ _ ↦ ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩).add
          hΦ_cont.continuousOn)
      fun θ hθ ↦ by
        have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hcos_gt : -1 < Real.cos θ := lt_of_le_of_ne (Real.neg_one_le_cos θ) fun h ↦ by
          have := Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
          rw [Real.cos_pi] at this; linarith
        have hcos_lt : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) fun h ↦ by
          have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
          rw [Real.cos_zero] at this; linarith
        convert ((hF_deriv (a * Real.cos θ) ⟨by nlinarith, by nlinarith⟩).comp θ
          ((Real.hasDerivAt_cos θ).const_mul a)).add (hΦ_deriv θ) using 1
        simp only [halfPeriodIntegrand, f]
        have hsq_sin : 2 * ℰ - (a * Real.cos θ) ^ 2 = (a * Real.sin θ) ^ 2 := by
          rw [← ha_sq]; nlinarith [Real.sin_sq_add_cos_sq θ]
        rw [hsq_sin, Real.sqrt_sq (by positivity)]; field_simp [ha.ne', hsin_pos.ne']; ring
    change F (a * Real.cos Real.pi) + Φ Real.pi = F (a * Real.cos 0) + Φ 0 at heq
    rw [Real.cos_pi, mul_neg_one, Real.cos_zero, mul_one, hΦ0] at heq
    have hFneg : F (-a) = 0 := by simp [F]
    have hFa : F a = halfPeriodIntegral ℰ c := by simp only [F, halfPeriodIntegral, a, hmin_eq]
    linarith
  have hΦ_neg : ∀ θ : ℝ, Φ (-θ) = -Φ θ := fun θ ↦ by
    have hconst :=
      is_const_of_deriv_eq_zero ((hΦ_diff.comp differentiable_neg).add hΦ_diff) fun x ↦ by
        have hd := ((hΦ_deriv (-x)).comp x (hasDerivAt_neg x)).add (hΦ_deriv x)
        rw [hd.deriv]; dsimp only [f]; rw [Real.cos_neg]; ring
    have := hconst θ 0; dsimp only [Function.comp_apply, Pi.add_apply] at this
    rw [neg_zero, hΦ0] at this; linarith
  have hΦ_shift : ∀ θ : ℝ, Φ (θ + 2 * Real.pi) = Φ θ + 2 * halfPeriodIntegral ℰ c := by
    have hconst :=
      is_const_of_deriv_eq_zero ((hΦ_diff.comp (differentiable_id.add_const _)).sub hΦ_diff)
        fun x ↦ by
          have hd := ((hΦ_deriv (x + 2 * Real.pi)).comp x ((hasDerivAt_id x).add_const _)).sub
            (hΦ_deriv x)
          rw [hd.deriv]; dsimp only [f]; rw [Real.cos_add_two_pi]; ring
    intro θ; have h0' := hconst (-Real.pi) 0; have hθ := hconst θ 0
    dsimp only [Function.comp_apply, Pi.sub_apply, id_eq] at h0' hθ
    have hneg_pi : Φ (-Real.pi) = -halfPeriodIntegral ℰ c := by rw [hΦ_neg, hΦ_pi]
    have hpos_pi : Φ (-Real.pi + 2 * Real.pi) = halfPeriodIntegral ℰ c := by
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, hΦ_pi]
    linarith
  have hΘ0 : Θ 0 = 0 := hΦ_mono.injective (by rw [hΦΘ 0, hΦ0])
  have hΘ_neg : ∀ u : ℝ, Θ (-u) = -Θ u := fun u ↦
    hΦ_mono.injective (by rw [hΦΘ (-u), hΦ_neg, hΦΘ u])
  have hΘ_per : ∀ u : ℝ, Θ (u + 2 * halfPeriodIntegral ℰ c) = Θ u + 2 * Real.pi := fun u ↦
    hΦ_mono.injective (by rw [hΦΘ _, hΦ_shift, hΦΘ u])
  have hΘ_half : Θ (halfPeriodIntegral ℰ c) = Real.pi :=
    hΦ_mono.injective (by rw [hΦΘ _, hΦ_pi])
  have horb_smooth : ContDiff ℝ (⊤ : ℕ∞) (smoothOrbit c ℰ) := by
    unfold smoothOrbit; exact contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp hΘ_smooth)
  have hd1 : ∀ u : ℝ, deriv (smoothOrbit c ℰ) u = -a * Real.sin (Θ u) * (f (Θ u))⁻¹ := fun u ↦ by
    have hd : HasDerivAt (smoothOrbit c ℰ) (a * (-Real.sin (Θ u) * (1 / f (Θ u)))) u := by
      unfold smoothOrbit; exact ((Real.hasDerivAt_cos (Θ u)).comp u (hΘ_deriv u)).const_mul a
    rw [hd.deriv]; ring
  have hden_pos : ∀ u : ℝ, 0 < c ^ 2 - 2 * (a * Real.cos (Θ u)) := fun u ↦ by
    linarith [hrad_ge (Θ u)]
  have hsq_f : ∀ u : ℝ, f (Θ u) ^ 2 = c ^ 2 - 2 * (a * Real.cos (Θ u)) := fun u ↦ by
    dsimp only [f]
    rw [show c ^ 2 - 2 * a * Real.cos (Θ u) = c ^ 2 - 2 * (a * Real.cos (Θ u)) by ring]
    exact Real.sq_sqrt (hden_pos u).le
  have hd2 : ∀ u : ℝ, deriv (deriv (smoothOrbit c ℰ)) u =
      ((deriv (smoothOrbit c ℰ) u) ^ 2 - smoothOrbit c ℰ u) / (c ^ 2 - 2 * smoothOrbit c ℰ u) :=
    fun u ↦ by
      rw [show deriv (smoothOrbit c ℰ) = fun t ↦ -a * Real.sin (Θ t) * (f (Θ t))⁻¹ from
        funext hd1]
      have hf_d : HasDerivAt (fun t ↦ f (Θ t)) (a * Real.sin (Θ u) / (f (Θ u)) ^ 2) u := by
        have hrad_d : HasDerivAt (fun t ↦ c ^ 2 - 2 * a * Real.cos (Θ t))
            (2 * a * Real.sin (Θ u) * (1 / f (Θ u))) u :=
          ((hasDerivAt_const u (c ^ 2)).sub
            (((Real.hasDerivAt_cos (Θ u)).comp u (hΘ_deriv u)).const_mul (2 * a))).congr_deriv
            (by ring)
        refine (hrad_d.sqrt (by linarith [hrad_ge (Θ u)])).congr_deriv ?_
        dsimp only [f]; field_simp [(hf_pos (Θ u)).ne']
      have hsin_d : HasDerivAt (fun t ↦ -a * Real.sin (Θ t))
          (-a * Real.cos (Θ u) * (1 / f (Θ u))) u :=
        (((Real.hasDerivAt_sin (Θ u)).comp u (hΘ_deriv u)).const_mul (-a)).congr_deriv (by ring)
      have hder := (hsin_d.mul (hf_d.inv (hf_pos (Θ u)).ne')).deriv
      change deriv (fun t ↦ -a * Real.sin (Θ t) * (f (Θ t))⁻¹) u =
        (-a * Real.cos (Θ u) * (1 / f (Θ u)) * (f (Θ u))⁻¹ +
          -a * Real.sin (Θ u) * (-(a * Real.sin (Θ u) / f (Θ u) ^ 2) / f (Θ u) ^ 2)) at hder
      rw [hder]
      change (-a * Real.cos (Θ u) * (1 / f (Θ u)) * (f (Θ u))⁻¹ +
        -a * Real.sin (Θ u) * (-(a * Real.sin (Θ u) / f (Θ u) ^ 2) / f (Θ u) ^ 2)) =
        ((-a * Real.sin (Θ u) * (f (Θ u))⁻¹) ^ 2 - a * Real.cos (Θ u)) /
          (c ^ 2 - 2 * (a * Real.cos (Θ u)))
      rw [← hsq_f u]; field_simp [(hf_pos (Θ u)).ne']; rw [hsq_f u]; ring
  refine ⟨by change a * Real.cos (Θ 0) = a; rw [hΘ0, Real.cos_zero, mul_one],
    by rw [hd1 0, hΘ0, Real.sin_zero, mul_zero, zero_mul], horb_smooth,
    fun u ↦ by change a * Real.cos (Θ (-u)) = a * Real.cos (Θ u); rw [hΘ_neg u, Real.cos_neg],
    fun u ↦ by
      change a * Real.cos (Θ (u + 2 * halfPeriodIntegral ℰ c)) = a * Real.cos (Θ u)
      rw [hΘ_per u, Real.cos_add_two_pi],
    fun u hu v hv hlt ↦ mul_lt_mul_of_pos_left (Real.strictAntiOn_cos
      ⟨hΘ0 ▸ hΘ_mono.monotone hu.1, hΘ_half ▸ hΘ_mono.monotone hu.2⟩
      ⟨hΘ0 ▸ hΘ_mono.monotone hv.1, hΘ_half ▸ hΘ_mono.monotone hv.2⟩ (hΘ_mono hlt)) ha,
    isTravelingWaveODEOn_iff.mpr ⟨(horb_smooth.of_le (by decide)).contDiffOn, fun u _ ↦ by
      rw [hd2 u]; have hden_ne : c ^ 2 - 2 * smoothOrbit c ℰ u ≠ 0 := by
        unfold smoothOrbit; linarith [hrad_ge (Θ u)]
      field_simp [hden_ne]; ring⟩,
    fun u ↦ by
      rw [hd1 u, firstIntegral_def]
      change (1 / 2 : ℝ) * (c ^ 2 - 2 * (a * Real.cos (Θ u))) *
        (-a * Real.sin (Θ u) * (f (Θ u))⁻¹) ^ 2 + (1 / 2 : ℝ) * (a * Real.cos (Θ u)) ^ 2 = ℰ
      have htrig : a ^ 2 * Real.sin (Θ u) ^ 2 + a ^ 2 * Real.cos (Θ u) ^ 2 = 2 * ℰ := by
        linear_combination a ^ 2 * Real.sin_sq_add_cos_sq (Θ u) + ha_sq
      rw [mul_pow, inv_pow, hsq_f u,
        show (1 / 2 : ℝ) * (c ^ 2 - 2 * (a * Real.cos (Θ u))) *
          ((-a * Real.sin (Θ u)) ^ 2 * (c ^ 2 - 2 * (a * Real.cos (Θ u)))⁻¹) =
          (1 / 2 : ℝ) * (-a * Real.sin (Θ u)) ^ 2 *
            ((c ^ 2 - 2 * (a * Real.cos (Θ u))) * (c ^ 2 - 2 * (a * Real.cos (Θ u)))⁻¹) by ring,
        mul_inv_cancel₀ (hden_pos u).ne']
      linear_combination (1 / 2 : ℝ) * htrig⟩

private lemma singleLobe_quadrature_identity {c ℰ : ℝ} {η : ℝ → ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) (hprof : IsSingleLobeProfile η)
    (hode : IsTravelingWaveODEOn c η univ)
    (henergy : ∀ u : ℝ, firstIntegral c (η u) (deriv η u) = ℰ) :
    halfPeriodIntegral ℰ c = Real.pi ∧
      ∀ x ∈ Icc 0 Real.pi,
        (∫ t in (-Real.sqrt (2 * ℰ))..(η x), halfPeriodIntegrand ℰ c t) + x =
          halfPeriodIntegral ℰ c := by
  obtain ⟨gper, geven, hcont, hanti⟩ := isSingleLobeProfile_iff.mp hprof
  obtain ⟨hode_c2, _⟩ := isTravelingWaveODEOn_iff.mp hode
  have hant : AntitoneOn η (Icc 0 Real.pi) := hanti.antitoneOn
  have hℰ_pos : 0 < ℰ := hℰ.1; set a := Real.sqrt (2 * ℰ)
  have ha_sq : a ^ 2 = 2 * ℰ := Real.sq_sqrt (by positivity)
  have ha_lt : a < c ^ 2 / 2 := sqrt_two_mul_lt_half_sq hc hℰ.2
  have hshift_ext : ∀ u : ℝ, η Real.pi ≤ η u ∧ η u ≤ η 0 := fun u ↦ by
    obtain ⟨x, hx, heq⟩ := periodic_even_range_Icc gper geven u; rw [heq]
    exact ⟨hant hx ⟨Real.pi_pos.le, le_rfl⟩ hx.2, hant ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1⟩
  have hd0 : deriv η 0 = 0 :=
    IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun u ↦ (hshift_ext u).2)
  have hdpi : deriv η Real.pi = 0 :=
    IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u ↦ (hshift_ext u).1)
  have hlt0pi : η Real.pi < η 0 :=
    hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos
  have h0_sq : η 0 ^ 2 = 2 * ℰ := by
    have := henergy 0; rw [firstIntegral_def, hd0] at this; linarith
  have hpi_sq : η Real.pi ^ 2 = 2 * ℰ := by
    have := henergy Real.pi; rw [firstIntegral_def, hdpi] at this; linarith
  have hη0 : η 0 = a := by dsimp only [a]; rw [← h0_sq, Real.sqrt_sq (by nlinarith)]
  have hηpi : η Real.pi = -a := by
    rw [hη0] at hlt0pi; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2 * ℰ)]
  have hmem_Icc : ∀ x ∈ Icc 0 Real.pi, η x ∈ Icc (-a) a := fun x hx ↦
    ⟨hηpi ▸ hant hx ⟨Real.pi_pos.le, le_rfl⟩ hx.2, hη0 ▸ hant ⟨le_rfl, Real.pi_pos.le⟩ hx hx.1⟩
  have hmem_Ioo : ∀ u ∈ Ioo 0 Real.pi, η u ∈ Ioo (-a) a := fun u hu ↦
    ⟨hηpi ▸ hanti (Ioo_subset_Icc_self hu) ⟨Real.pi_pos.le, le_rfl⟩ hu.2,
     hη0 ▸ hanti ⟨le_rfl, Real.pi_pos.le⟩ (Ioo_subset_Icc_self hu) hu.1⟩
  have hdiff : Differentiable ℝ η := (contDiffOn_univ.mp hode_c2).differentiable (by decide)
  have hmin_eq : min a (c ^ 2 / 2) = a := min_eq_left ha_lt.le
  obtain ⟨hF_cont, hF_deriv, _⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [hmin_eq] at hF_cont hF_deriv
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  have hF_eval : ∀ x ∈ Icc 0 Real.pi, F (η x) + x = F a := fun x hx ↦ by
    have heq := eq_of_hasDerivAt_zero_Icc hx.1
      ((hF_cont.comp (hcont.continuousOn.mono (Icc_subset_Icc_right hx.2))
        fun t ht ↦ hmem_Icc t ⟨ht.1, ht.2.trans hx.2⟩).add continuousOn_id)
      fun t ht ↦ by
        have ht' : t ∈ Ioo 0 Real.pi := ⟨ht.1, ht.2.trans_le hx.2⟩
        have hden_pos : 0 < c ^ 2 - 2 * η t := by linarith [(hmem_Ioo t ht').2]
        have hnum_pos : 0 < 2 * ℰ - η t ^ 2 := by
          linarith [sq_lt_of_abs_lt_sqrt hℰ_pos.le (abs_lt.mpr (hmem_Ioo t ht'))]
        have hd_eq := neg_deriv_of_energy_and_nonpos hden_pos (henergy t)
          (antitoneOn_deriv_nonpos hant ht' (hdiff t))
        convert ((hF_deriv (η t) (hmem_Ioo t ht')).comp t (hdiff t).hasDerivAt).add
          (hasDerivAt_id t) using 1
        rw [hd_eq]; unfold halfPeriodIntegrand
        field_simp [(Real.sqrt_pos.mpr hnum_pos).ne', (Real.sqrt_pos.mpr hden_pos).ne']; ring
    dsimp only [Function.comp_apply, Pi.add_apply, id_eq] at heq
    rw [hη0, add_zero] at heq; exact heq
  have hpi_eval := hF_eval Real.pi ⟨Real.pi_pos.le, le_rfl⟩; rw [hηpi] at hpi_eval
  have hFa : F a = halfPeriodIntegral ℰ c := by simp only [F, halfPeriodIntegral, a, hmin_eq]
  have hFneg : F (-a) = 0 := by simp [F]
  refine ⟨by linarith, fun x hx ↦ by rw [← hFa]; exact hF_eval x hx⟩

/-- Uniqueness of smooth single-lobe $2\pi$-periodic traveling waves at energy
$\mathcal{E} \in (0, \mathcal{E}_c)$: any such wave forces $T(\mathcal{E}, c) = 2\pi$ and
coincides identically with `smoothOrbit c ℰ`. -/
theorem smoothOrbit_unique_of_singleLobe {c ℰ : ℝ} {η : ℝ → ℝ} (hc : 0 < c)
    (hℰ : ℰ ∈ Ioo 0 (energyCrit c)) (hprof : IsSingleLobeProfile η)
    (hode : IsTravelingWaveODEOn c η univ)
    (henergy : ∀ u : ℝ, firstIntegral c (η u) (deriv η u) = ℰ) :
    halfPeriodIntegral ℰ c = Real.pi ∧ η = smoothOrbit c ℰ := by
  obtain ⟨hL_eq, hF_η⟩ := singleLobe_quadrature_identity hc hℰ hprof hode henergy
  obtain ⟨_, _, horb_smooth, horb_even, horb_per, horb_anti, horb_ode, horb_en⟩ :=
    smoothOrbit_props hc hℰ
  rw [hL_eq] at horb_per horb_anti
  have horb_prof : IsSingleLobeProfile (smoothOrbit c ℰ) :=
    isSingleLobeProfile_iff.mpr ⟨horb_per, horb_even, horb_smooth.continuous, horb_anti⟩
  obtain ⟨_, hF_orb⟩ := singleLobe_quadrature_identity hc hℰ horb_prof horb_ode horb_en
  have ha_lt := sqrt_two_mul_lt_half_sq hc hℰ.2
  obtain ⟨_, _, hF_mono⟩ := halfPeriodAntideriv_props hc hℰ.1; rw [min_eq_left ha_lt.le] at hF_mono
  have hmem_Icc : ∀ {g : ℝ → ℝ}, IsSingleLobeProfile g → IsTravelingWaveODEOn c g univ →
      (∀ u, firstIntegral c (g u) (deriv g u) = ℰ) →
      ∀ x ∈ Icc 0 Real.pi, g x ∈ Icc (-Real.sqrt (2 * ℰ)) (Real.sqrt (2 * ℰ)) :=
    fun {g} hp hg_ode hen x hx ↦ by
      obtain ⟨hp_per, _, _, hp_anti⟩ := isSingleLobeProfile_iff.mp hp
      have hnonconst : ∃ u v, g u ≠ g v :=
        ⟨0, Real.pi, (hp_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos).ne'⟩
      obtain ⟨ℰ', _, hℰ'_eq, hℰ'_b⟩ :=
        lemma_2_smooth_periodic_energy_range hc hnonconst hp_per hg_ode
      exact abs_le.mp ((hℰ'_eq 0).symm.trans (hen 0) ▸ (hℰ'_b x).1)
  refine ⟨hL_eq, funext fun u ↦ ?_⟩
  have hagree : ∀ x ∈ Icc 0 Real.pi, η x = smoothOrbit c ℰ x := fun x hx ↦
    hF_mono.injOn (hmem_Icc hprof hode henergy x hx) (hmem_Icc horb_prof horb_ode horb_en x hx)
      (by linarith [hF_η x hx, hF_orb x hx])
  obtain ⟨hprof_per, hprof_even, _, _⟩ := isSingleLobeProfile_iff.mp hprof
  obtain ⟨hmem, z, hz⟩ := toIocMod_symm_Ioc Real.pi_pos u
  set y := toIocMod (by positivity : 0 < 2 * Real.pi) (-Real.pi) u
  rw [hz, hprof_per.zsmul z y, horb_per.zsmul z y]
  rcases le_total 0 y with hy0 | hy0
  · exact hagree y ⟨hy0, hmem.2⟩
  · rw [← hprof_even y, ← horb_even y]; exact hagree (-y) ⟨by linarith, by linarith [hmem.1]⟩

/-- Half-period profile on $[0, L(\mathcal{E}, c)]$ for singular supercritical waves
$\mathcal{E} > \mathcal{E}_c$, obtained by inverting $s \mapsto \int_{-\sqrt{2\mathcal{E}}}^s
\frac{\sqrt{c^2 - 2t}}{\sqrt{2\mathcal{E} - t^2}}\,dt$. -/
@[expose] noncomputable def singularHalfProfile (c ℰ v : ℝ) : ℝ :=
  Function.invFunOn (fun s ↦ ∫ t in (-Real.sqrt (2 * ℰ))..s, halfPeriodIntegrand ℰ c t)
    (Icc (-Real.sqrt (2 * ℰ)) (c ^ 2 / 2)) (halfPeriodIntegral ℰ c - v)

/-- Definitional unfolding of `singularHalfProfile`. -/
theorem singularHalfProfile_def (c ℰ v : ℝ) :
    singularHalfProfile c ℰ v =
      Function.invFunOn (fun s ↦ ∫ t in (-Real.sqrt (2 * ℰ))..s, halfPeriodIntegrand ℰ c t)
        (Icc (-Real.sqrt (2 * ℰ)) (c ^ 2 / 2)) (halfPeriodIntegral ℰ c - v) := rfl

/-- Canonical singular single-lobe orbit $\eta(u; \mathcal{E})$ for $c > 0$ and
$\mathcal{E} > \mathcal{E}_c$, extended evenly and
$2 \cdot \mathrm{halfPeriodIntegral}(\mathcal{E}, c)$-periodically to $\mathbb{R}$. -/
@[expose] noncomputable def singularOrbit (c ℰ u : ℝ) : ℝ :=
  singularHalfProfile c ℰ (evenPeriodicFold (halfPeriodIntegral ℰ c) u)

/-- Definitional unfolding of `singularOrbit`. -/
theorem singularOrbit_def (c ℰ u : ℝ) :
    singularOrbit c ℰ u =
      singularHalfProfile c ℰ (evenPeriodicFold (halfPeriodIntegral ℰ c) u) := rfl

/-- Properties of `singularOrbit c ℰ` for $c > 0$ and $\mathcal{E} > \mathcal{E}_c$:
peak height $c^2 / 2$ at $u = 0$, evenness, continuity,
$2 \cdot \mathrm{halfPeriodIntegral}(\mathcal{E}, c)$ periodicity, strict decrease on
$[0, \mathrm{halfPeriodIntegral}(\mathcal{E}, c)]$, ODE satisfaction on
$(0, \mathrm{halfPeriodIntegral}(\mathcal{E}, c))$, and constant energy $\mathcal{E}$. -/
theorem singularOrbit_props {c ℰ : ℝ} (hc : 0 < c) (hℰ : energyCrit c < ℰ) :
    singularOrbit c ℰ 0 = c ^ 2 / 2 ∧
      (∀ u : ℝ, singularOrbit c ℰ (-u) = singularOrbit c ℰ u) ∧
      Continuous (singularOrbit c ℰ) ∧
      Function.Periodic (singularOrbit c ℰ) (2 * halfPeriodIntegral ℰ c) ∧
      StrictAntiOn (singularOrbit c ℰ) (Icc 0 (halfPeriodIntegral ℰ c)) ∧
      IsTravelingWaveODEOn c (singularOrbit c ℰ) (Ioo 0 (halfPeriodIntegral ℰ c)) ∧
      (∀ u ∈ Ioo 0 (halfPeriodIntegral ℰ c), singularOrbit c ℰ u < c ^ 2 / 2) ∧
      ∀ u ∈ Ioo 0 (halfPeriodIntegral ℰ c),
        firstIntegral c (singularOrbit c ℰ u) (deriv (singularOrbit c ℰ) u) = ℰ := by
  have hℰ_pos : 0 < ℰ := (energyCrit_pos hc).trans hℰ; set a := Real.sqrt (2 * ℰ)
  have hlt_sqrt : c ^ 2 / 2 < a := by
    refine Real.lt_sqrt_of_sq_lt ?_; rw [energyCrit_def] at hℰ; linarith
  have hle_ac : -a ≤ c ^ 2 / 2 := by linarith [sq_pos_of_pos hc, Real.sqrt_nonneg (2 * ℰ)]
  have hmin_eq : min a (c ^ 2 / 2) = c ^ 2 / 2 := min_eq_right hlt_sqrt.le
  set L := halfPeriodIntegral ℰ c; have hL_pos : 0 < L := halfPeriodIntegral_pos hc hℰ_pos
  obtain ⟨hF_cont, hF_deriv, hF_mono⟩ := halfPeriodAntideriv_props hc hℰ_pos
  rw [hmin_eq] at hF_cont hF_deriv hF_mono
  set F : ℝ → ℝ := fun s ↦ ∫ t in (-a)..s, halfPeriodIntegrand ℰ c t
  have hF_neg_a : F (-a) = 0 := by simp [F]
  have hF_top : F (c ^ 2 / 2) = L := by simp only [F, L, halfPeriodIntegral, a, hmin_eq]
  set ψ : ℝ → ℝ := singularHalfProfile c ℰ
  have hψ_spec : ∀ v ∈ Icc 0 L, ψ v ∈ Icc (-a) (c ^ 2 / 2) ∧ F (ψ v) = L - v := fun v hv ↦ by
    have hmem_img : L - v ∈ F '' Icc (-a) (c ^ 2 / 2) :=
      intermediate_value_Icc hle_ac hF_cont ⟨by linarith [hv.2], by linarith [hv.1]⟩
    exact ⟨Function.invFunOn_mem hmem_img, Function.invFunOn_eq hmem_img⟩
  have hψ0 : ψ 0 = c ^ 2 / 2 := hF_mono.injOn (hψ_spec 0 ⟨le_rfl, hL_pos.le⟩).1 ⟨hle_ac, le_rfl⟩
    (by rw [(hψ_spec 0 ⟨le_rfl, hL_pos.le⟩).2, hF_top, sub_zero])
  have hψ_anti : StrictAntiOn ψ (Icc 0 L) := fun u hu v hv hlt ↦ by
    by_contra hle; push Not at hle; have := hF_mono.monotoneOn (hψ_spec u hu).1 (hψ_spec v hv).1 hle
    rw [(hψ_spec v hv).2, (hψ_spec u hu).2] at this; linarith
  have hψ_ioo : ∀ v ∈ Ioo 0 L, ψ v ∈ Ioo (-a) (c ^ 2 / 2) := fun v hv ↦ by
    have hmem := (hψ_spec v (Ioo_subset_Icc_self hv)).1
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, lt_of_le_of_ne hmem.2 fun heq ↦ ?_⟩
    · have := (hψ_spec v (Ioo_subset_Icc_self hv)).2; rw [← heq, hF_neg_a] at this; linarith [hv.2]
    · have := (hψ_spec v (Ioo_subset_Icc_self hv)).2; rw [heq, hF_top] at this; linarith [hv.1]
  have hψ_num_pos : ∀ v ∈ Ioo 0 L, 0 < 2 * ℰ - ψ v ^ 2 := fun v hv ↦ by
    have hs := hψ_ioo v hv
    linarith [sq_lt_of_abs_lt_sqrt hℰ_pos.le (abs_lt.mpr ⟨hs.1, hs.2.trans hlt_sqrt⟩)]
  have hψ_den_pos : ∀ v ∈ Ioo 0 L, 0 < c ^ 2 - 2 * ψ v := fun v hv ↦ by linarith [(hψ_ioo v hv).2]
  have hψ_cont : ContinuousOn ψ (Icc 0 L) := by
    rw [continuousOn_iff_isClosed]; intro C hC
    have heq : ψ ⁻¹' C ∩ Icc 0 L = (fun s ↦ L - F s) '' (Icc (-a) (c ^ 2 / 2) ∩ C) := by
      ext v; simp only [mem_inter_iff, mem_preimage, mem_image]
      refine ⟨fun ⟨hψv, hv⟩ ↦ ⟨ψ v, ⟨(hψ_spec v hv).1, hψv⟩, by linarith [(hψ_spec v hv).2]⟩, ?_⟩
      rintro ⟨s, ⟨hs, hsC⟩, rfl⟩
      have hv : L - F s ∈ Icc 0 L :=
        ⟨by linarith [hF_top ▸ hF_mono.monotoneOn hs ⟨hle_ac, le_rfl⟩ hs.2],
         by linarith [hF_neg_a ▸ hF_mono.monotoneOn ⟨le_rfl, hle_ac⟩ hs hs.1]⟩
      have hψs : ψ (L - F s) = s :=
        hF_mono.injOn (hψ_spec _ hv).1 hs (by linarith [(hψ_spec _ hv).2])
      exact ⟨by rwa [hψs], hv⟩
    refine ⟨_, ((isCompact_Icc.inter_right hC).image_of_continuousOn
      ((continuousOn_const.sub hF_cont).mono inter_subset_left)).isClosed,
      heq.trans (inter_eq_left.mpr ?_).symm⟩
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩
    exact ⟨by linarith [hF_top ▸ hF_mono.monotoneOn hs ⟨hle_ac, le_rfl⟩ hs.2],
           by linarith [hF_neg_a ▸ hF_mono.monotoneOn ⟨le_rfl, hle_ac⟩ hs hs.1]⟩
  have hψ_deriv : ∀ v ∈ Ioo 0 L,
      HasDerivAt ψ (-Real.sqrt (2 * ℰ - ψ v ^ 2) * (Real.sqrt (c ^ 2 - 2 * ψ v))⁻¹) v :=
    fun v hv ↦ by
      have hg_ne : -halfPeriodIntegrand ℰ c (ψ v) ≠ 0 := by
        unfold halfPeriodIntegrand
        exact neg_ne_zero.mpr (div_pos (Real.sqrt_pos.mpr (hψ_den_pos v hv))
          (Real.sqrt_pos.mpr (hψ_num_pos v hv))).ne'
      have hinv_d := HasDerivAt.of_local_left_inverse
        (hψ_cont.continuousAt (Icc_mem_nhds hv.1 hv.2))
        ((hF_deriv (ψ v) (hψ_ioo v hv)).const_sub L) hg_ne
        (by filter_upwards [Ioo_mem_nhds hv.1 hv.2] with y hy
            rw [(hψ_spec y (Ioo_subset_Icc_self hy)).2]; ring)
      convert hinv_d using 1; unfold halfPeriodIntegrand
      field_simp [(Real.sqrt_pos.mpr (hψ_num_pos v hv)).ne',
        (Real.sqrt_pos.mpr (hψ_den_pos v hv)).ne']
  have heq_ioo : EqOn (singularOrbit c ℰ) ψ (Ioo 0 L) := fun u hu ↦ by
    dsimp only [singularOrbit]
    rw [evenPeriodicFold_eq_self_of_mem_Icc hL_pos (Ioo_subset_Icc_self hu)]
  have hd1_eq : EqOn (deriv ψ)
      (fun v ↦ -Real.sqrt (2 * ℰ - ψ v ^ 2) * (Real.sqrt (c ^ 2 - 2 * ψ v))⁻¹)
      (Ioo 0 L) := fun v hv ↦ (hψ_deriv v hv).deriv
  have hc1 : ContDiffOn ℝ 1 ψ (Ioo 0 L) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨fun v hv ↦ (hψ_deriv v hv).differentiableAt.differentiableWithinAt,
       fun h ↦ absurd h (by decide), contDiffOn_zero.mpr (ContinuousOn.congr ?_ hd1_eq)⟩
    refine ((continuousOn_const.sub ((hψ_cont.mono Ioo_subset_Icc_self).pow 2)).sqrt.neg).mul
      ((continuousOn_const.sub
        (continuousOn_const.mul (hψ_cont.mono Ioo_subset_Icc_self))).sqrt.inv₀
        fun v hv ↦ by
          simp only [Pi.sub_apply, Pi.mul_apply]; exact (Real.sqrt_pos.mpr (hψ_den_pos v hv)).ne')
  have hc2 : ContDiffOn ℝ 2 ψ (Ioo 0 L) := by
    change ContDiffOn ℝ ((1 : ℕ) + 1) ψ (Ioo 0 L)
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨hc1.differentiableOn (by decide), fun h ↦ absurd h (by decide), ContDiffOn.congr ?_ hd1_eq⟩
    exact (((contDiffOn_const.sub (hc1.pow 2)).sqrt
        fun v hv ↦ (hψ_num_pos v hv).ne').neg).mul
      (((contDiffOn_const.sub (contDiffOn_const.mul hc1)).sqrt
        fun v hv ↦ (hψ_den_pos v hv).ne').inv
        fun v hv ↦ (Real.sqrt_pos.mpr (hψ_den_pos v hv)).ne')
  have hψ_en : ∀ v ∈ Ioo 0 L, firstIntegral c (ψ v) (deriv ψ v) = ℰ := fun v hv ↦ by
    rw [hd1_eq hv, firstIntegral_def]
    rw [mul_pow, neg_sq, inv_pow, Real.sq_sqrt (hψ_num_pos v hv).le,
      Real.sq_sqrt (hψ_den_pos v hv).le]
    field_simp [(hψ_den_pos v hv).ne']; ring
  have hd1_on : ContDiffOn ℝ 1 (deriv ψ) (Ioo 0 L) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hc2).2.2
  have hd2_ψ : ∀ v ∈ Ioo 0 L,
      (c ^ 2 - 2 * ψ v) * deriv (deriv ψ) v - (deriv ψ v) ^ 2 + ψ v = 0 := fun v hv ↦ by
    have hd_en : HasDerivAt (fun t ↦ firstIntegral c (ψ t) (deriv ψ t))
        (deriv ψ v * ((c ^ 2 - 2 * ψ v) * deriv (deriv ψ) v - (deriv ψ v) ^ 2 + ψ v)) v :=
      hasDerivAt_firstIntegral (hd1_eq hv ▸ hψ_deriv v hv)
        ((hd1_on.differentiableOn (by decide)).differentiableAt (isOpen_Ioo.mem_nhds hv)).hasDerivAt
    have hd_zero : HasDerivAt (fun t ↦ firstIntegral c (ψ t) (deriv ψ t)) 0 v :=
      (hasDerivAt_const v ℰ).congr_of_eventuallyEq
        (by filter_upwards [Ioo_mem_nhds hv.1 hv.2] with y hy; exact hψ_en y hy)
    have hd_ne : deriv ψ v ≠ 0 := by
      rw [hd1_eq hv]; exact mul_ne_zero (neg_ne_zero.mpr (Real.sqrt_pos.mpr (hψ_num_pos v hv)).ne')
        (inv_ne_zero (Real.sqrt_pos.mpr (hψ_den_pos v hv)).ne')
    exact (mul_eq_zero.mp (hd_en.unique hd_zero)).resolve_left hd_ne
  refine ⟨by
      dsimp only [singularOrbit]
      rw [evenPeriodicFold_eq_self_of_mem_Icc hL_pos ⟨le_rfl, hL_pos.le⟩]; exact hψ0,
    fun u ↦ by dsimp only [singularOrbit]; rw [evenPeriodicFold_neg hL_pos u],
    (continuousOn_univ.mp (hψ_cont.comp (evenPeriodicFold_continuous hL_pos).continuousOn
      fun u _ ↦ evenPeriodicFold_mem_Icc hL_pos u)),
    fun u ↦ by dsimp only [singularOrbit]; rw [evenPeriodicFold_periodic hL_pos u],
    hψ_anti.congr fun u hu ↦ by
      dsimp only [singularOrbit]; rw [evenPeriodicFold_eq_self_of_mem_Icc hL_pos hu],
    isTravelingWaveODEOn_iff.mpr ⟨hc2.congr heq_ioo, fun u hu ↦ by
      rw [heq_ioo hu, heq_ioo.deriv isOpen_Ioo hu,
        EqOn.deriv (fun x hx ↦ heq_ioo.deriv isOpen_Ioo hx) isOpen_Ioo hu]; exact hd2_ψ u hu⟩,
    fun u hu ↦ by rw [heq_ioo hu]; exact (hψ_ioo u hu).2,
    fun u hu ↦ by rw [heq_ioo hu, heq_ioo.deriv isOpen_Ioo hu]; exact hψ_en u hu⟩

end Papers.arxiv_2406_06722
