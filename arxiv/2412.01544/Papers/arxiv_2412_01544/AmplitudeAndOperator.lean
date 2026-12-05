module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, Markus Kunze, Gerhard
   Rein, "Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a
   mass-preserving algorithm", arXiv:2412.01544 (arXiv:2412.01544v1),
   https://arxiv.org/abs/2412.01544. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01544.VelocityAndCenterBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Amplitude Bounds, Operator Compactness, and Range Boundedness

This module formalizes the Section 5 analysis of the mass-normalizing amplitude `A(ρ̃)` and the
mass-preserving operator `T` from Håkan Andréasson, Markus Kunze, and Gerhard Rein, *Steady states
of the spherically symmetric Vlasov-Poisson system as fixed points of a mass-preserving algorithm*
(`arXiv:2412.01544v1`), under standard Lean axioms:

1. **Radial derivative of `U_ρ` and lower potential bound**: `radialGravPotential`,
   `hasDerivAt_radialGravPotential`, `deriv_radialGravPotential_le_inv_sq`, and the pointwise
   lower bound `U_ρ(x) ≥ -1 / ‖x‖` for all `ρ ∈ D` (`neg_inv_norm_le_gravPotential_extendZeroLp`).
2. **Amplitude bounds and compactness**: uniform lower and upper integral bounds for
   `∫_B (-1 - U_ρ)_+^{k + 3/2}`, the amplitude `polytropicAmplitude`, uniform bounds
   `C₁ ≤ A(ρ̃) ≤ C₂` (`exists_polytropicAmplitude_bounds`), continuity
   (`continuousOn_polytropicAmplitude`), and relative compactness
   (`isCompact_closure_image_polytropicAmplitude`).
3. **Polytropic operator `T`**: `polytropicOperator`, `mapsTo_polytropicOperator_polytropeSpace`,
   `continuousOn_polytropicOperator`, relative and sequential compactness
   (`isCompact_closure_image_polytropicOperator`, `exists_subseq_tendsto_polytropicOperator`),
   **Lemma 5.1** (`isBounded_image_polytropicOperator` for `-1 < k < 1/2` and
   `3/2 < p < 3 / (k + 3/2)`), and the counterexample
   `not_isBounded_image_polytropicOperator_zero_two` showing unboundedness when `k = 0`, `p = 2`.

## Main declarations

* `Papers.«arxiv-2412.01544».radialGravPotential`, `hasDerivAt_radialGravPotential`,
  `deriv_radialGravPotential_le_inv_sq`, `neg_inv_norm_le_gravPotential_extendZeroLp`
* `Papers.«arxiv-2412.01544».exists_setIntegral_posPartRpow_gravPotential_ge`,
  `setIntegral_posPartRpow_gravPotential_le`, `polytropicAmplitude`,
  `polytropicAmplitude_eq_inv_mul_setIntegral`, `exists_polytropicAmplitude_bounds`,
  `continuousOn_polytropicAmplitude`, `isCompact_closure_image_polytropicAmplitude`
* `Papers.«arxiv-2412.01544».polytropicOperator`, `mapsTo_polytropicOperator_polytropeSpace`,
  `continuousOn_polytropicOperator`, `isCompact_closure_image_polytropicOperator`,
  `exists_subseq_tendsto_polytropicOperator`, `isBounded_image_polytropicOperator`,
  `not_isBounded_image_polytropicOperator_zero_two`

## Source correspondence

* `main.tex` (`arXiv:2412.01544v1`):
  * Section 3 (`\label{sect_T}`, lines 257–261): `polytropicAmplitude`, `polytropicOperator`,
    `mapsTo_polytropicOperator_polytropeSpace`.
  * Section 5 (`\label{sect_compT}`, lines 386–406): integral bounds, radial derivative bound,
    `U_ρ(r) ≥ -1/r`, `\label{ampest}` (`exists_polytropicAmplitude_bounds`), continuity and
    compactness of `A` and `T`.
  * Section 5, Lemma 5.1 (lines 411–422): `isBounded_image_polytropicOperator` and
    `not_isBounded_image_polytropicOperator_zero_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_01544

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### 1. Radial Derivative of `U_ρ` and Lower Bound `U_ρ(x) ≥ -1 / ‖x‖` -/

section RadialPotentialAndLowerBound

/-- Radial gravitational potential formula `U_g(r)` for a profile `g` supported on `(0, 1)`. -/
def radialGravPotential (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(4 * Real.pi / r) * (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) -
    4 * Real.pi * (∫ s in Set.Ioi r, s * radialExtendZero g s)

/-- Definitional expansion of `radialGravPotential`. -/
theorem radialGravPotential_def (g : ℝ → ℝ) (r : ℝ) :
    radialGravPotential g r =
      -(4 * Real.pi / r) * (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) -
        4 * Real.pi * (∫ s in Set.Ioi r, s * radialExtendZero g s) := by
  rfl

/-- Outside the origin, `gravPotential` of a radial profile supported on `(0, 1)` coincides with
`radialGravPotential` evaluated at `‖x‖`. -/
theorem gravPotential_radial_eq_radialGravPotential {g : ℝ → ℝ}
    (hg_meas : Measurable g)
    (hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g r)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    gravPotential (fun y : EuclideanSpace ℝ (Fin 3) ↦ radialExtendZero g ‖y‖) x =
      radialGravPotential g ‖x‖ := by
  rw [gravPotential_radial_formula hg_meas hg_nn hg_int hx, radialGravPotential_def]

private theorem radialExtendZero_nonneg {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g s) (s : ℝ) :
    0 ≤ radialExtendZero g s := by
  rw [radialExtendZero_def]; split_ifs with hs; exacts [hg_nn s hs, le_rfl]

private theorem measurable_radialExtendZero {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (radialExtendZero g) := by
  rw [show radialExtendZero g = fun s ↦ if 0 < s ∧ s < 1 then g s else 0 from
    funext (radialExtendZero_def g)]
  exact hg.ite measurableSet_Ioo measurable_const

private theorem setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Set.Ioo a c) volume) :
    (∫ s in Set.Ioo a c, f s) = (∫ s in Set.Ioo a b, f s) + ∫ s in Set.Ioo b c, f s := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hbc]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr
      (hf.mono_set (Ioo_subset_Ioo_right hbc)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hbc).mpr
      (hf.mono_set (Ioo_subset_Ioo_left hab)))).symm

private theorem setIntegral_Ioi_eq_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntegrableOn f (Set.Ioi a) volume) (hzero : ∀ s ≥ b, f s = 0) :
    (∫ s in Set.Ioi a, f s) = ∫ s in Set.Ioo a b, f s := by
  have hdisj : Disjoint (Set.Ioo a b) (Set.Ici b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, mem_Ici.mp h2]
  have hunion : Set.Ioi a = Set.Ioo a b ∪ Set.Ici b := by
    ext s; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hs ↦ (lt_or_ge s b).imp (⟨hs, ·⟩) id,
      fun h ↦ h.elim And.left (hab.trans_le ·)⟩
  rw [hunion, setIntegral_union hdisj measurableSet_Ici
    (hf.mono_set (by rw [hunion]; exact subset_union_left))
    (hf.mono_set (by rw [hunion]; exact subset_union_right)),
    setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ici b) (fun s hs ↦ hzero s hs), add_zero]

private theorem integrableOn_sq_mul_radialExtendZero_Ioi {g : ℝ → ℝ}
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume) :
    IntegrableOn (fun s : ℝ ↦ s ^ 2 * radialExtendZero g s) (Set.Ioi 0) volume := by
  refine ((hg_int.integrable_indicator measurableSet_Ioo).integrableOn).congr_fun
    (fun s (hs0 : 0 < s) ↦ ?_) measurableSet_Ioi
  by_cases hs1 : s < 1
  · have hm : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
    rw [Set.indicator_of_mem hm, radialExtendZero_of_mem g hm]
  · have hn : s ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hs1 h.2
    rw [Set.indicator_of_notMem hn, radialExtendZero_of_notMem g hn, mul_zero]

private theorem integrableOn_id_mul_radialExtendZero_Ioi {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g s)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ s * radialExtendZero g s) (Set.Ioi a) volume := by
  have hrad_int :=
    (integrableOn_sq_mul_radialExtendZero_Ioi hg_int).mono_set (Ioi_subset_Ioi ha.le)
  refine (hrad_int.const_mul a⁻¹).mono'
    (measurable_id.mul (measurable_radialExtendZero hg_meas)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := ha.trans hs
  have hgnn := radialExtendZero_nonneg hg_nn s
  rw [Real.norm_of_nonneg (mul_nonneg hs0.le hgnn)]
  calc s * radialExtendZero g s = a⁻¹ * (a * s) * radialExtendZero g s := by field_simp [ha.ne']
    _ ≤ a⁻¹ * (s * s) * radialExtendZero g s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hs.le hs0.le) (inv_nonneg.mpr ha.le)) hgnn
    _ = a⁻¹ * (s ^ 2 * radialExtendZero g s) := by ring

/-- Radial derivative of `radialGravPotential g` at any continuity point `r > 0`. -/
theorem hasDerivAt_radialGravPotential {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g s)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume)
    {r : ℝ} (hr : 0 < r) (hcont : ContinuousAt (radialExtendZero g) r) :
    HasDerivAt (radialGravPotential g)
      ((4 * Real.pi / r ^ 2) * ∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) r := by
  let f₁ : ℝ → ℝ := fun s ↦ s ^ 2 * radialExtendZero g s
  let f₂ : ℝ → ℝ := fun s ↦ s * radialExtendZero g s
  let F₁ : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, f₁ s
  let R : ℝ := max (r + 1) 2
  have hR_gt1 : 1 < R := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr_lt_R : r < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let F₂ : ℝ → ℝ := fun x ↦ ∫ s in R..x, f₂ s
  have hrad_meas := measurable_radialExtendZero hg_meas
  have hf₁_int_Ioi := integrableOn_sq_mul_radialExtendZero_Ioi hg_int
  have hf₁_ii : IntervalIntegrable f₁ volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
      (hf₁_int_Ioi.mono_set Ioo_subset_Ioi_self)
  have hf₂_int_Ioi :=
    integrableOn_id_mul_radialExtendZero_Ioi hg_meas hg_nn hg_int (half_pos hr)
  have hf₂_ii : IntervalIntegrable f₂ volume R r := by
    rw [IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Ioo_of_le hr_lt_R.le]
    exact hf₂_int_Ioi.mono_set fun s hs ↦ lt_of_le_of_lt (by linarith) hs.1
  have hd₁ : HasDerivAt F₁ (f₁ r) r :=
    intervalIntegral.integral_hasDerivAt_right hf₁_ii
      ((measurable_id.pow_const 2).mul hrad_meas).stronglyMeasurable.stronglyMeasurableAtFilter
      ((continuousAt_id.pow 2).mul hcont)
  have hd₂ : HasDerivAt F₂ (f₂ r) r :=
    intervalIntegral.integral_hasDerivAt_right hf₂_ii
      (measurable_id.mul hrad_meas).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuousAt_id.mul hcont)
  have hd_inv : HasDerivAt (fun x : ℝ ↦ -(4 * Real.pi / x)) (4 * Real.pi / r ^ 2) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(4 * Real.pi) * x⁻¹)
        (-(4 * Real.pi) * (-1 / r ^ 2)) r :=
      ((hasDerivAt_id r).inv hr.ne').const_mul (-(4 * Real.pi))
    rwa [show (fun x : ℝ ↦ -(4 * Real.pi) * x⁻¹) = fun x ↦ -(4 * Real.pi / x) from by ext; ring,
      show -(4 * Real.pi) * (-1 / r ^ 2) = 4 * Real.pi / r ^ 2 from by ring] at h1
  have hd_prod :
      HasDerivAt (fun x : ℝ ↦ -(4 * Real.pi / x) * F₁ x - 4 * Real.pi * (-F₂ x))
        ((4 * Real.pi / r ^ 2) * F₁ r + -(4 * Real.pi / r) * f₁ r -
          4 * Real.pi * (-f₂ r)) r :=
    (hd_inv.mul hd₁).sub ((hd₂.neg).const_mul (4 * Real.pi))
  have hval :
      (4 * Real.pi / r ^ 2) * F₁ r + -(4 * Real.pi / r) * f₁ r - 4 * Real.pi * (-f₂ r) =
        (4 * Real.pi / r ^ 2) * ∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s := by
    have hF1 : F₁ r = ∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s := by
      dsimp only [F₁, f₁]
      rw [intervalIntegral.integral_of_le hr.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hF1]; dsimp only [f₁, f₂]; field_simp [hr.ne']; ring
  rw [hval] at hd_prod
  refine hd_prod.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (half_lt_self hr) (lt_add_one r)] with x hx
  have hx_pos : 0 < x := (half_pos hr).trans hx.1
  have hx_lt_R : x < R := hx.2.trans_le (le_max_left _ _)
  have h1 : F₁ x = ∫ s in Set.Ioo 0 x, s ^ 2 * radialExtendZero g s := by
    dsimp only [F₁, f₁]
    rw [intervalIntegral.integral_of_le hx_pos.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : -F₂ x = ∫ s in Set.Ioi x, s * radialExtendZero g s := by
    dsimp only [F₂]
    rw [intervalIntegral.integral_symm x R, neg_neg, intervalIntegral.integral_of_le hx_lt_R.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    symm
    refine setIntegral_Ioi_eq_Ioo hx_lt_R (hf₂_int_Ioi.mono_set (Ioi_subset_Ioi hx.1.le))
      fun s hs ↦ ?_
    rw [radialExtendZero_of_notMem g (fun h ↦ by linarith [hR_gt1, h.2]), mul_zero]
  rw [radialGravPotential_def, h1, h2]

/-- Upper bound `(4π / r²) ∫_0^r s² g(s) ds ≤ 1 / r²` for a unit-mass radial profile `g`. -/
theorem deriv_radialGravPotential_le_inv_sq {g : ℝ → ℝ}
    (hg_nn : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g s)
    (hg_int : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g s) (Set.Ioo 0 1) volume)
    (hg_mass : 4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) = 1)
    {r : ℝ} (hr : 0 < r) :
    (4 * Real.pi / r ^ 2) * (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) ≤ 1 / r ^ 2 := by
  have hint_Ioi := integrableOn_sq_mul_radialExtendZero_Ioi hg_int
  have hle : (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s) ≤
      ∫ s in Set.Ioo 0 1, s ^ 2 * g s := by
    rw [← setIntegral_congr_fun (s := Set.Ioo 0 1) (f := fun s ↦ s ^ 2 * radialExtendZero g s)
      measurableSet_Ioo fun s hs ↦ by dsimp only; rw [radialExtendZero_of_mem g hs]]
    rcases le_total r 1 with hr1 | h1r
    · exact setIntegral_mono_set (hint_Ioi.mono_set Ioo_subset_Ioi_self)
        (ae_of_all _ fun s ↦ mul_nonneg (sq_nonneg s) (radialExtendZero_nonneg hg_nn s))
        (ae_of_all _ fun s hs ↦ ⟨hs.1, hs.2.trans_le hr1⟩)
    · rw [setIntegral_Ioo_split zero_le_one h1r (hint_Ioi.mono_set Ioo_subset_Ioi_self),
        setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioo 1 r) (fun s hs ↦ by
          rw [radialExtendZero_of_notMem g (fun h ↦ by linarith [hs.1, h.2]), mul_zero]),
        add_zero]
  calc (4 * Real.pi / r ^ 2) * (∫ s in Set.Ioo 0 r, s ^ 2 * radialExtendZero g s)
      ≤ (4 * Real.pi / r ^ 2) * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (4 * Real.pi * ∫ s in Set.Ioo 0 1, s ^ 2 * g s) / r ^ 2 := by ring
    _ = 1 / r ^ 2 := by rw [hg_mass]

/-- Pointwise lower potential bound `U_ρ(x) ≥ -1 / ‖x‖` for all `ρ ∈ polytropeSpace p`
(`p > 3/2`) and `x ≠ 0`. -/
theorem neg_inv_norm_le_gravPotential_extendZeroLp {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    -(1 / ‖x‖) ≤ gravPotential (extendZeroLp ρ) x := by
  obtain ⟨g, hg_meas, hg_nn, _, hrad_int_Ioo, hrad_int_Ioi, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  rw [gravPotential_congr_ae hae x]
  rcases le_or_gt 1 ‖x‖ with hx1 | hx1
  · rw [gravPotential_radial_eq_neg_inv_norm_of_one_le hg_meas hg_nn hrad_int_Ioo hrad_mass hx1]
  · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [gravPotential_radial_formula hg_meas hg_nn hrad_int_Ioi hx]
    have hIoo_eq : (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * radialExtendZero g s) =
        ∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * g s :=
      setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [radialExtendZero_of_mem g ⟨hs.1, hs.2.trans hx1⟩]
    have hIoi_eq : (∫ s in Set.Ioi ‖x‖, s * radialExtendZero g s) =
        ∫ s in Set.Ioo ‖x‖ 1, s * g s := by
      rw [setIntegral_Ioi_eq_Ioo hx1
        (integrableOn_id_mul_radialExtendZero_Ioi hg_meas hg_nn hrad_int_Ioo hr) fun s hs ↦ by
          rw [radialExtendZero_of_notMem g (fun h ↦ by linarith [h.2]), mul_zero]]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [radialExtendZero_of_mem g ⟨hr.trans hs.1, hs.2⟩]
    have hs_le : ∀ s ∈ Set.Ioo ‖x‖ 1, s * g s ≤ ‖x‖⁻¹ * (s ^ 2 * g s) := fun s hs ↦ by
      have hs0 : 0 < s := hr.trans hs.1
      have hgnn := hg_nn s ⟨hs0, hs.2⟩
      calc s * g s = ‖x‖⁻¹ * (‖x‖ * s) * g s := by field_simp [hr.ne']
        _ ≤ ‖x‖⁻¹ * (s * s) * g s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hs.1.le hs0.le) (inv_nonneg.mpr hr.le)) hgnn
        _ = ‖x‖⁻¹ * (s ^ 2 * g s) := by ring
    have hint_s2_right := hrad_int_Ioo.mono_set (Ioo_subset_Ioo_left hr.le)
    have hint_s_right : IntegrableOn (fun s : ℝ ↦ s * g s) (Set.Ioo ‖x‖ 1) volume := by
      refine (hint_s2_right.const_mul ‖x‖⁻¹).mono'
        (measurable_id.mul hg_meas).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (hr.trans hs.1).le (hg_nn s ⟨hr.trans hs.1, hs.2⟩))]
      exact hs_le s hs
    have hright_le : (∫ s in Set.Ioo ‖x‖ 1, s * g s) ≤
        ‖x‖⁻¹ * ∫ s in Set.Ioo ‖x‖ 1, s ^ 2 * g s := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on hint_s_right (hint_s2_right.const_mul ‖x‖⁻¹)
        measurableSet_Ioo hs_le
    rw [hIoo_eq, hIoi_eq]
    calc -(1 / ‖x‖) = -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) := by
          rw [show -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 1, s ^ 2 * g s) =
            -(4 * Real.pi * ∫ s in Set.Ioo 0 1, s ^ 2 * g s) / ‖x‖ from by ring, hrad_mass]
          ring
      _ = -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * g s) -
            4 * Real.pi * (‖x‖⁻¹ * ∫ s in Set.Ioo ‖x‖ 1, s ^ 2 * g s) := by
          rw [setIntegral_Ioo_split hr.le hx1.le hrad_int_Ioo]; ring
      _ ≤ -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * g s) -
            4 * Real.pi * (∫ s in Set.Ioo ‖x‖ 1, s * g s) := by gcongr

end RadialPotentialAndLowerBound

/-! ### 2. Integral Bounds and Amplitude `A(ρ̃)` -/

section AmplitudeBounds

private theorem integrableOn_posPartRpow_gravPotential {k : ℝ} (hk : -1 < k)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1))) :
    IntegrableOn (fun x : E3 ↦
      posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x))
      (Metric.ball (0 : E3) 1) volume :=
  (((continuous_posPartRpow (by linarith)).comp
    (continuous_const.sub (continuous_gravPotential_extendZeroLp hp ρ))).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

/-- Uniform positive lower bound `(4π / 3) r₀³ δ^{k + 3/2}` for
`∫_B (-1 - U_ρ)_+^{k + 3/2} dx` across `ρ ∈ polytropeSpace p` (`k > -1`, `p > 3/2`). -/
theorem exists_setIntegral_posPartRpow_gravPotential_ge :
    ∃ (r₀ : ℝ) (δ : ℝ), r₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < δ ∧
      ∀ {k : ℝ}, -1 < k → ∀ {p : ℝ≥0∞}, (3 / 2 : ℝ≥0∞) < p →
        ∀ ρ ∈ polytropeSpace p,
          (4 * Real.pi / 3) * r₀ ^ 3 * δ ^ (k + 3 / 2) ≤
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
              posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x) := by
  obtain ⟨r₀, δ, hr₀, hδ, hbound⟩ := exists_potential_center_bound
  refine ⟨r₀, δ, hr₀, hδ, fun {k} hk {p} hp ρ hρ ↦ ?_⟩
  have hint := integrableOn_posPartRpow_gravPotential hk hp ρ
  have hsub : Metric.ball (0 : E3) r₀ ⊆ Metric.ball (0 : E3) 1 := Metric.ball_subset_ball hr₀.2
  have hball_ge : (4 * Real.pi / 3) * r₀ ^ 3 * δ ^ (k + 3 / 2) ≤
      ∫ x in Metric.ball (0 : E3) r₀,
        posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x) := by
    rw [show (4 * Real.pi / 3) * r₀ ^ 3 * δ ^ (k + 3 / 2) =
      ∫ _ in Metric.ball (0 : E3) r₀, δ ^ (k + 3 / 2) from by
        rw [setIntegral_const, smul_eq_mul, volume_real_ball_fin_three hr₀.1.le]]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint.mono_set hsub) measurableSet_ball fun x hx ↦ ?_
    have hU := hbound hp ρ hρ x (ball_subset_closedBall hx)
    have hmono := monotone_posPartRpow (by linarith : 0 ≤ k + 3 / 2)
      (by linarith : δ ≤ -1 - gravPotential (extendZeroLp ρ) x)
    rwa [posPartRpow_of_pos hδ] at hmono
  exact hball_ge.trans (setIntegral_mono_set hint
    (ae_of_all _ fun _ ↦ posPartRpow_nonneg _ _) (ae_of_all _ hsub))

/-- Uniform upper bound `4π ∫_0^1 s^{2 - k - 3/2} ds` for `∫_B (-1 - U_ρ)_+^{k + 3/2} dx`
when `-1 < k < 3/2` and `ρ ∈ polytropeSpace p` (`p > 3/2`). -/
theorem setIntegral_posPartRpow_gravPotential_le {k : ℝ} (hk : -1 < k) (hk_upper : k < 3 / 2)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) :
    ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
      posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x) ≤
        4 * Real.pi * ∫ s in (0 : ℝ)..1, s ^ (2 - k - 3 / 2) := by
  have hk32 : 0 < k + 3 / 2 := by linarith
  have hint_rad : IntegrableOn (fun x : E3 ↦ ‖x‖ ^ (-(k + 3 / 2)))
      (Metric.ball (0 : E3) 1) volume := by
    refine integrableOn_ball_radial_iff (φ := fun s : ℝ ↦ s ^ (-(k + 3 / 2))).mpr
      (IntegrableOn.congr_fun ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 2 - k - 3 / 2)))
        (fun s hs ↦ ?_) measurableSet_Ioo)
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; ring_nf
  have hae_le : ∀ᵐ x : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)),
      posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x) ≤
        ‖x‖ ^ (-(k + 3 / 2)) := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with x hx0 _
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlow := neg_inv_norm_le_gravPotential_extendZeroLp hp hρ hx0
    have hmono := monotone_posPartRpow hk32.le
      (by linarith [one_div ‖x‖] : -1 - gravPotential (extendZeroLp ρ) x ≤ ‖x‖⁻¹)
    rwa [posPartRpow_of_pos (inv_pos.mpr hnorm_pos), Real.inv_rpow hnorm_pos.le,
      ← Real.rpow_neg hnorm_pos.le] at hmono
  calc ∫ x in Metric.ball (0 : E3) 1,
        posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x)
      ≤ ∫ x in Metric.ball (0 : E3) 1, ‖x‖ ^ (-(k + 3 / 2)) :=
        integral_mono_ae (integrableOn_posPartRpow_gravPotential hk hp ρ) hint_rad hae_le
    _ = 4 * Real.pi * ∫ s in (0 : ℝ)..1, s ^ 2 * s ^ (-(k + 3 / 2)) :=
        setIntegral_ball_eq_four_pi_integral (fun s : ℝ ↦ s ^ (-(k + 3 / 2))) zero_le_one hint_rad
    _ = 4 * Real.pi * ∫ s in (0 : ℝ)..1, s ^ (2 - k - 3 / 2) := by
        congr 1
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; ring_nf

/-- Mass-normalizing amplitude `A(ρ̃) = (∫_B ρ̃(x) dx)⁻¹`. -/
def polytropicAmplitude (k : ℝ) {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) : ℝ :=
  (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
    polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) x)⁻¹

/-- Definitional expansion of `polytropicAmplitude`. -/
theorem polytropicAmplitude_def (k : ℝ) {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    polytropicAmplitude k ρ =
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
        polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) x)⁻¹ := by
  rfl

/-- Nonnegativity of `polytropicAmplitude` for `k > -1`. -/
theorem polytropicAmplitude_nonneg {k : ℝ} (hk : -1 < k) {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    0 ≤ polytropicAmplitude k ρ := by
  rw [polytropicAmplitude_def]
  exact inv_nonneg.mpr (setIntegral_nonneg measurableSet_ball fun x _ ↦
    polytropicInducedDensity_nonneg hk _ x)

private theorem setIntegral_polytropicInducedDensity_eq (k : ℝ) (U : E3 → ℝ) :
    (∫ x in Metric.ball (0 : E3) 1, polytropicInducedDensity k U x) =
      polytropicConst k * ∫ x in Metric.ball (0 : E3) 1, posPartRpow (k + 3 / 2) (-1 - U x) := by
  rw [show polytropicInducedDensity k U =
    fun x ↦ polytropicConst k * posPartRpow (k + 3 / 2) (-1 - U x) from
      funext (polytropicInducedDensity_def k U), integral_const_mul]

/-- Explicit integral formula
`A(ρ̃) = (c_k ∫_B (-1 - U_ρ(x))_+^{k + 3/2} dx)⁻¹` for `polytropicAmplitude`. -/
theorem polytropicAmplitude_eq_inv_mul_setIntegral (k : ℝ) {p : ℝ≥0∞}
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    polytropicAmplitude k ρ =
      (polytropicConst k *
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
          posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x))⁻¹ := by
  rw [polytropicAmplitude_def, setIntegral_polytropicInducedDensity_eq]

private theorem setIntegral_polytropicInducedDensity_pos {k : ℝ} (hk : -1 < k)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1))} (hρ : ρ ∈ polytropeSpace p) :
    0 < ∫ x in Metric.ball (0 : E3) 1,
      polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) x := by
  obtain ⟨r₀, δ, hr₀, hδ, hge⟩ := exists_setIntegral_posPartRpow_gravPotential_ge
  have hr0_pos : 0 < r₀ := hr₀.1
  rw [setIntegral_polytropicInducedDensity_eq]
  exact mul_pos (polytropicConst_pos hk) (lt_of_lt_of_le (by positivity) (hge hk hp ρ hρ))

/-- Strict positivity of `polytropicAmplitude k ρ` for `k > -1` and `ρ ∈ polytropeSpace p`
(`p > 3/2`). -/
theorem polytropicAmplitude_pos {k : ℝ} (hk : -1 < k) {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p) :
    0 < polytropicAmplitude k ρ := by
  rw [polytropicAmplitude_def]
  exact inv_pos.mpr (setIntegral_polytropicInducedDensity_pos hk hp hρ)

/-- Equivalence between `polytropicAmplitude k ρ` and `amplitudeGen 1` applied to
`inducedDensityGen`. -/
theorem polytropicAmplitude_eq_amplitudeGen {k : ℝ} (hk : -1 < k)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    polytropicAmplitude k ρ =
      amplitudeGen 1 (inducedDensityGen (fun E _ ↦ posPartRpow k (-1 - E)) L
        (gravPotential (extendZeroLp ρ))) := by
  obtain ⟨g, hg_meas, hg_nn, _, hrad_int_Ioo, _, hrad_mass, _, hae⟩ :=
    exists_measurable_radial_profile_of_mem_polytropeSpace hp hρ
  rw [polytropicAmplitude_def, amplitudeGen_def, one_mul]
  congr 1
  rw [show inducedDensityGen (fun E _ ↦ posPartRpow k (-1 - E)) L
      (gravPotential (extendZeroLp ρ)) =
      polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) from
      funext (polytropicInducedDensity_eq_inducedDensityGen hk L
        (gravPotential (extendZeroLp ρ))),
    ← integral_indicator measurableSet_ball]
  congr 1; ext x
  by_cases hx : x ∈ Metric.ball (0 : E3) 1
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    have hx1 : 1 ≤ ‖x‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hx)
    rw [polytropicInducedDensity_def, gravPotential_congr_ae hae x,
      gravPotential_radial_eq_neg_inv_norm_of_one_le hg_meas hg_nn hrad_int_Ioo hrad_mass hx1]
    have hinv : 1 / ‖x‖ ≤ 1 := div_le_one_of_le₀ hx1 (norm_nonneg x)
    rw [posPartRpow_of_nonpos (by linarith), mul_zero]

/-- Uniform upper bound `polytropicAmplitude k ρ ≤ C₂` for all `k > -1` and `p > 3/2`. -/
theorem exists_polytropicAmplitude_le {k : ℝ} (hk : -1 < k) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ {p : ℝ≥0∞}, (3 / 2 : ℝ≥0∞) < p →
        ∀ ρ ∈ polytropeSpace p, polytropicAmplitude k ρ ≤ C₂ := by
  obtain ⟨r₀, δ, hr₀, hδ, hge⟩ := exists_setIntegral_posPartRpow_gravPotential_ge
  have hck := polytropicConst_pos hk
  have hr0_pos : 0 < r₀ := hr₀.1
  set L₀ : ℝ := polytropicConst k * ((4 * Real.pi / 3) * r₀ ^ 3 * δ ^ (k + 3 / 2))
  have hL₀_pos : 0 < L₀ := by positivity
  refine ⟨L₀⁻¹, inv_pos.mpr hL₀_pos, fun {p} hp ρ hρ ↦ ?_⟩
  rw [polytropicAmplitude_def, setIntegral_polytropicInducedDensity_eq]
  exact inv_anti₀ hL₀_pos (mul_le_mul_of_nonneg_left (hge hk hp ρ hρ) hck.le)

/-- Uniform positive two-sided amplitude bounds `C₁ ≤ A(ρ̃) ≤ C₂` for `-1 < k < 3/2`. -/
theorem exists_polytropicAmplitude_bounds {k : ℝ} (hk : -1 < k) (hk_upper : k < 3 / 2) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ C₁ ≤ C₂ ∧
      ∀ {p : ℝ≥0∞}, (3 / 2 : ℝ≥0∞) < p →
        ∀ ρ ∈ polytropeSpace p,
          C₁ ≤ polytropicAmplitude k ρ ∧ polytropicAmplitude k ρ ≤ C₂ := by
  obtain ⟨C₂, _, hle_C₂⟩ := exists_polytropicAmplitude_le hk
  have hck := polytropicConst_pos hk
  obtain ⟨ρ₀, hρ₀⟩ := nonempty_polytropeSpace (2 : ℝ≥0∞)
  have hp2 : (3 / 2 : ℝ≥0∞) < 2 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  set I_up : ℝ := 4 * Real.pi * ∫ s in (0 : ℝ)..1, s ^ (2 - k - 3 / 2)
  have hI_up_pos : 0 < I_up := by
    obtain ⟨r₀, δ, hr₀, hδ, hge⟩ := exists_setIntegral_posPartRpow_gravPotential_ge
    have hr0_pos : 0 < r₀ := hr₀.1
    exact lt_of_lt_of_le (by positivity)
      ((hge hk hp2 ρ₀ hρ₀).trans (setIntegral_posPartRpow_gravPotential_le hk hk_upper hp2 hρ₀))
  set C₁ : ℝ := (polytropicConst k * I_up)⁻¹
  have hC₁_pos : 0 < C₁ := inv_pos.mpr (mul_pos hck hI_up_pos)
  have hbounds : ∀ {p : ℝ≥0∞}, (3 / 2 : ℝ≥0∞) < p →
      ∀ ρ ∈ polytropeSpace p,
        C₁ ≤ polytropicAmplitude k ρ ∧ polytropicAmplitude k ρ ≤ C₂ := fun {p} hp ρ hρ ↦ by
    refine ⟨?_, hle_C₂ hp ρ hρ⟩
    rw [polytropicAmplitude_def, setIntegral_polytropicInducedDensity_eq]
    have hden_pos : 0 < polytropicConst k * ∫ x in Metric.ball (0 : E3) 1,
        posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x) := by
      rw [← setIntegral_polytropicInducedDensity_eq]
      exact setIntegral_polytropicInducedDensity_pos hk hp hρ
    exact inv_anti₀ hden_pos (mul_le_mul_of_nonneg_left
      (setIntegral_posPartRpow_gravPotential_le hk hk_upper hp hρ) hck.le)
  exact ⟨C₁, C₂, hC₁_pos, (hbounds hp2 ρ₀ hρ₀).1.trans (hbounds hp2 ρ₀ hρ₀).2, hbounds⟩

private theorem continuous_setIntegral_ball_coeFn {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous fun f : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1)) ↦
      ∫ x in Metric.ball (0 : E3) 1, (f : E3 → ℝ) x := by
  have : Fact (volume (Metric.ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hC_pos : 0 < (volume.real (Metric.ball (0 : E3) 1)) ^ (1 - 1 / p.toReal) :=
    Real.rpow_pos_of_pos (by rw [volume_real_ball_fin_three zero_le_one]; positivity) _
  refine ⟨ε / (volume.real (Metric.ball (0 : E3) 1)) ^ (1 - 1 / p.toReal),
    div_pos hε hC_pos, fun g hdist ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (((Lp.memLp g).mono_exponent hp_ge1).integrable le_rfl)
    (((Lp.memLp f).mono_exponent hp_ge1).integrable le_rfl)]
  change |∫ x in Metric.ball (0 : E3) 1, ((g : E3 → ℝ) - (f : E3 → ℝ)) x| < ε
  rw [← integral_congr_ae (Lp.coeFn_sub g f)]
  calc |∫ x in Metric.ball (0 : E3) 1, ((g - f : Lp ℝ p _) : E3 → ℝ) x|
      ≤ ∫ x in Metric.ball (0 : E3) 1, ‖((g - f : Lp ℝ p _) : E3 → ℝ) x‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ‖g - f‖ * (volume.real (Metric.ball (0 : E3) 1)) ^ (1 - 1 / p.toReal) := by
        simpa [Measure.real_def, Measure.restrict_apply_univ, ENNReal.toReal_rpow,
          mul_comm] using MeasureTheory.Lp.integral_norm_le_mul_norm (g - f)
    _ < (ε / (volume.real (Metric.ball (0 : E3) 1)) ^ (1 - 1 / p.toReal)) *
          (volume.real (Metric.ball (0 : E3) 1)) ^ (1 - 1 / p.toReal) := by
        gcongr; simpa [dist_eq_norm] using hdist
    _ = ε := div_mul_cancel₀ ε hC_pos.ne'

/-- Continuity of `ρ ↦ polytropicAmplitude k ρ` on `polytropeSpace p` for `k > -1` and
`p > 3/2`. -/
theorem continuousOn_polytropicAmplitude {k : ℝ} (hk : -1 < k)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p) :
    ContinuousOn (polytropicAmplitude (p := p) k) (polytropeSpace p) := by
  let denom : Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1)) → ℝ := fun ρ ↦
    ∫ x in Metric.ball (0 : E3) 1,
      (polytropicInducedDensityMap (p := p) hk (potentialContinuousMap hp ρ) : E3 → ℝ) x
  have hdenom_cont : Continuous denom :=
    continuous_setIntegral_ball_coeFn.comp
      ((continuous_polytropicInducedDensityMap hk).comp (continuous_potentialContinuousMap hp))
  have hamp_eq : ∀ ρ, polytropicAmplitude (p := p) k ρ = (denom ρ)⁻¹ := fun ρ ↦ by
    rw [polytropicAmplitude_def]; congr 1
    exact (integral_congr_ae
      (polytropicInducedDensityMap_potentialContinuousMap_coeFn hp hk ρ)).symm
  intro ρ hρ
  have hpos := setIntegral_polytropicInducedDensity_pos hk hp hρ
  rw [← integral_congr_ae (polytropicInducedDensityMap_potentialContinuousMap_coeFn hp hk ρ)]
    at hpos
  exact ((hdenom_cont.continuousAt.inv₀ hpos.ne').congr
    (Eventually.of_forall fun r ↦ (hamp_eq r).symm)).continuousWithinAt

/-- Relative compactness of `polytropicAmplitude k '' polytropeSpace p` in `ℝ` for `k > -1`
and `p > 3/2`. -/
theorem isCompact_closure_image_polytropicAmplitude {k : ℝ} (hk : -1 < k)
    {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) :
    IsCompact (closure (polytropicAmplitude (p := p) k '' polytropeSpace p)) := by
  obtain ⟨C₂, _, hle⟩ := exists_polytropicAmplitude_le hk
  refine (isCompact_Icc (a := 0) (b := C₂)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  rintro _ ⟨ρ, hρ, rfl⟩
  exact ⟨polytropicAmplitude_nonneg hk ρ, hle hp ρ hρ⟩

end AmplitudeBounds

/-! ### 3. Polytropic Operator `T`, Continuity, Compactness, and Range Boundedness -/

section PolytropicOperator

/-- The mass-preserving polytropic fixed-point operator `T : L^p(B) → L^p(B)`. -/
def polytropicOperator {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  polytropicAmplitude k ρ • polytropicInducedDensityMap (p := p) hk (potentialContinuousMap hp ρ)

/-- Definitional expansion of `polytropicOperator`. -/
theorem polytropicOperator_def {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    polytropicOperator hp hk ρ =
      polytropicAmplitude k ρ •
        polytropicInducedDensityMap (p := p) hk (potentialContinuousMap hp ρ) := by
  rfl

/-- Almost-everywhere representative of `polytropicOperator hp hk ρ` on `ball 0 1`. -/
theorem polytropicOperator_coeFn_ae_eq {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {k : ℝ} (hk : -1 < k)
    (ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    (polytropicOperator hp hk ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
      fun x ↦ polytropicAmplitude k ρ *
        polytropicInducedDensity k (gravPotential (extendZeroLp ρ)) x := by
  rw [polytropicOperator_def]
  filter_upwards [Lp.coeFn_smul (polytropicAmplitude k ρ)
    (polytropicInducedDensityMap (p := p) hk (potentialContinuousMap hp ρ)),
    polytropicInducedDensityMap_potentialContinuousMap_coeFn hp hk ρ] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

/-- On `ball 0 1`, `polytropicOperator hp hk ρ` agrees almost everywhere with the general
mass-preserving operator `massPreservingOpGen 1` applied to `extendZeroLp ρ`. -/
theorem polytropicOperator_coeFn_eq_massPreservingOpGen {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {k : ℝ} (hk : -1 < k)
    {ρ : Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))}
    (hρ : ρ ∈ polytropeSpace p)
    (L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    (polytropicOperator hp hk ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
      massPreservingOpGen 1 (fun E _ ↦ posPartRpow k (-1 - E)) L (extendZeroLp ρ) := by
  filter_upwards [polytropicOperator_coeFn_ae_eq hp hk ρ] with x hx
  rw [hx, massPreservingOpGen_def, polytropicAmplitude_eq_amplitudeGen hk hp hρ L,
    polytropicInducedDensity_eq_inducedDensityGen hk L]

/-- Invariance `T(D) ⊆ D` on `polytropeSpace p`. -/
theorem mapsTo_polytropicOperator_polytropeSpace {p : ℝ≥0∞} (hp : (3 / 2 : ℝ≥0∞) < p)
    {k : ℝ} (hk : -1 < k) :
    MapsTo (polytropicOperator hp hk) (polytropeSpace p) (polytropeSpace p) := by
  intro ρ hρ
  rw [mem_polytropeSpace_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg_nn, hg_anti, hfg⟩ :=
      polytropicInducedDensity_isRadiallyDecreasingOnUnitBall hp hρ hk
    have hA := polytropicAmplitude_nonneg hk ρ
    refine ⟨fun r ↦ polytropicAmplitude k ρ * g r,
      fun r hr ↦ mul_nonneg hA (hg_nn r hr),
      fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ mul_le_mul_of_nonneg_left (hg_anti hr₁ hr₂ hr₁₂) hA, ?_⟩
    filter_upwards [polytropicOperator_coeFn_ae_eq hp hk ρ, hfg] with x hx1 hx2
    rw [hx1, hx2]
  · rw [integral_congr_ae (polytropicOperator_coeFn_ae_eq hp hk ρ), integral_const_mul,
      polytropicAmplitude_def]
    exact inv_mul_cancel₀ (setIntegral_polytropicInducedDensity_pos hk hp hρ).ne'

/-- Continuity of `T : D → D` on `polytropeSpace p`. -/
theorem continuousOn_polytropicOperator {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    {k : ℝ} (hk : -1 < k) :
    ContinuousOn (polytropicOperator hp hk) (polytropeSpace p) :=
  ((continuousOn_polytropicAmplitude hk hp).smul
    (((continuous_polytropicInducedDensityMap hk).comp
      (continuous_potentialContinuousMap hp)).continuousOn)).congr
    fun ρ _ ↦ polytropicOperator_def hp hk ρ

/-- Relative compactness of `T(S)` for any `L^p`-bounded subset `S ⊆ D`. -/
theorem isCompact_closure_image_polytropicOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k)
    {S : Set (Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))}
    (hS_sub : S ⊆ polytropeSpace p) (hS_bdd : Bornology.IsBounded S) :
    IsCompact (closure (polytropicOperator hp hk '' S)) := by
  let K_amp : Set ℝ := closure (polytropicAmplitude (p := p) k '' polytropeSpace p)
  let K_pot : Set C(Metric.closedBall (0 : E3) 1, ℝ) := closure (potentialContinuousMap hp '' S)
  let F : ℝ × C(Metric.closedBall (0 : E3) 1, ℝ) →
      Lp ℝ p (volume.restrict (Metric.ball (0 : E3) 1)) :=
    fun q ↦ q.1 • polytropicInducedDensityMap (p := p) hk q.2
  have hcomp_img : IsCompact (F '' (K_amp ×ˢ K_pot)) :=
    ((isCompact_closure_image_polytropicAmplitude hk hp).prod
      (isCompact_closure_potentialContinuousMap_image hp hS_bdd)).image
      (continuous_fst.smul ((continuous_polytropicInducedDensityMap hk).comp continuous_snd))
  refine hcomp_img.of_isClosed_subset isClosed_closure (closure_minimal ?_ hcomp_img.isClosed)
  rintro _ ⟨ρ, hρS, rfl⟩
  exact ⟨(polytropicAmplitude k ρ, potentialContinuousMap hp ρ),
    ⟨subset_closure ⟨ρ, hS_sub hρS, rfl⟩, subset_closure ⟨ρ, hρS, rfl⟩⟩,
    (polytropicOperator_def hp hk ρ).symm⟩

/-- Sequential compactness of `T : D → D` on bounded sequences in `polytropeSpace p`. -/
theorem exists_subseq_tendsto_polytropicOperator {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : (3 / 2 : ℝ≥0∞) < p) {k : ℝ} (hk : -1 < k)
    (u : ℕ → Lp ℝ p (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (hu_mem : ∀ n, u n ∈ polytropeSpace p) (hu_bdd : Bornology.IsBounded (Set.range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ y ∈ polytropeSpace p,
        Tendsto (fun n ↦ polytropicOperator hp hk (u (φ n))) atTop (𝓝 y) := by
  have hcomp := isCompact_closure_image_polytropicOperator hp hk
    (by rintro _ ⟨n, rfl⟩; exact hu_mem n) hu_bdd
  obtain ⟨y, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq
    (fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩)
  exact ⟨φ, hφ, y, isClosed_polytropeSpace.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ mapsTo_polytropicOperator_polytropeSpace hp hk (hu_mem (φ n))),
    hlim⟩

/-- **Boundedness of `T(D)` in `L^p(B)`**: for `-1 < k < 1/2` and `3/2 < p < 3 / (k + 3/2)`,
the image `polytropicOperator hp hk '' polytropeSpace p` is bounded in `L^p(B)`. -/
theorem isBounded_image_polytropicOperator {k : ℝ} (hk : -1 < k) (hk_half : k < 1 / 2)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : (3 / 2 : ℝ≥0∞) < p)
    (hp_upper : p < ENNReal.ofReal (3 / (k + 3 / 2))) :
    Bornology.IsBounded (polytropicOperator hp hk '' polytropeSpace p) := by
  have hk32 : 0 < k + 3 / 2 := by linarith
  obtain ⟨_, C₂, _, _, hamp_bounds⟩ := exists_polytropicAmplitude_bounds hk (by linarith)
  have hC₂_nn : 0 ≤ C₂ := by
    obtain ⟨ρ₀, hρ₀⟩ := nonempty_polytropeSpace (2 : ℝ≥0∞)
    have hp2 : (3 / 2 : ℝ≥0∞) < 2 := by
      rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
    exact (polytropicAmplitude_nonneg hk ρ₀).trans (hamp_bounds hp2 ρ₀ hρ₀).2
  have hp_ne_top : p ≠ ⊤ := (hp_upper.trans ENNReal.ofReal_lt_top).ne
  have hp_pos_enn : 0 < p := zero_lt_one.trans_le (one_le_of_three_halves_lt hp)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos_enn.ne' hp_ne_top
  have hexp : -1 < 2 - p.toReal * (k + 3 / 2) := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hp_upper
    rw [ENNReal.toReal_ofReal (by positivity)] at hlt
    linarith [(lt_div_iff₀ hk32).mp hlt]
  have hint_rad : IntegrableOn (fun x : E3 ↦ ‖x‖ ^ (-(p.toReal * (k + 3 / 2))))
      (Metric.ball (0 : E3) 1) volume := by
    refine integrableOn_ball_radial_iff (φ := fun s : ℝ ↦ s ^ (-(p.toReal * (k + 3 / 2)))).mpr
      (IntegrableOn.congr_fun
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
          (intervalIntegral.intervalIntegrable_rpow' hexp))
        (fun s hs ↦ ?_) measurableSet_Ioo)
    rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; ring_nf
  let M_const : ℝ := C₂ * polytropicConst k
  have hM_nn : 0 ≤ M_const := mul_nonneg hC₂_nn (polytropicConst_pos hk).le
  let G : E3 → ℝ := fun x ↦ M_const * ‖x‖ ^ (-(k + 3 / 2))
  have hG_meas : AEStronglyMeasurable G (volume.restrict (Metric.ball (0 : E3) 1)) :=
    (measurable_const.mul (measurable_norm.pow_const _)).aestronglyMeasurable
  have hG_lt_top : eLpNorm G p (volume.restrict (Metric.ball (0 : E3) 1)) < ⊤ := by
    rw [MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos_enn.ne' hp_ne_top hG_meas]
    have hpow_int : IntegrableOn (fun x : E3 ↦ ‖G x‖ ^ p.toReal)
        (Metric.ball (0 : E3) 1) volume := by
      refine IntegrableOn.congr_fun (hint_rad.const_mul (M_const ^ p.toReal))
        (fun x _ ↦ ?_) measurableSet_ball
      dsimp only [G]
      rw [Real.norm_of_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg (norm_nonneg x) _)),
        Real.mul_rpow hM_nn (Real.rpow_nonneg (norm_nonneg x) _),
        ← Real.rpow_mul (norm_nonneg x)]
      ring_nf
    have hlint_lt : (∫⁻ x in Metric.ball (0 : E3) 1, ‖G x‖ₑ ^ p.toReal) < ⊤ := by
      simp_rw [show ∀ x : E3, ‖G x‖ₑ ^ p.toReal = ENNReal.ofReal (‖G x‖ ^ p.toReal) from
        fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
            ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]]
      rw [← ofReal_integral_eq_lintegral_ofReal hpow_int
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) hlint_lt.ne
  rw [isBounded_iff_forall_norm_le]
  refine ⟨(eLpNorm G p (volume.restrict (Metric.ball (0 : E3) 1))).toReal, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  have hAe : ∀ᵐ x : E3 ∂(volume.restrict (Metric.ball (0 : E3) 1)),
      ‖(polytropicOperator hp hk ρ : E3 → ℝ) x‖ ≤ ‖G x‖ := by
    have hball :=
      (ae_restrict_iff' measurableSet_ball).mp (polytropicOperator_coeFn_ae_eq hp hk ρ)
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hball, compl_mem_ae_iff.mpr (measure_singleton (0 : E3))] with x hxeq hx0 hxb
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlow := neg_inv_norm_le_gravPotential_extendZeroLp hp hρ hx0
    have hpos_le : posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x) ≤
        ‖x‖ ^ (-(k + 3 / 2)) := by
      have hm := monotone_posPartRpow hk32.le
        (by linarith [one_div ‖x‖] : -1 - gravPotential (extendZeroLp ρ) x ≤ ‖x‖⁻¹)
      rwa [posPartRpow_of_pos (inv_pos.mpr hnorm_pos), Real.inv_rpow hnorm_pos.le,
        ← Real.rpow_neg hnorm_pos.le] at hm
    have hTnn : 0 ≤ (polytropicOperator hp hk ρ : E3 → ℝ) x := by
      rw [hxeq hxb]
      exact mul_nonneg (polytropicAmplitude_nonneg hk ρ) (polytropicInducedDensity_nonneg hk _ x)
    rw [Real.norm_of_nonneg hTnn,
      Real.norm_of_nonneg (mul_nonneg hM_nn (Real.rpow_nonneg (norm_nonneg x) _)),
      hxeq hxb, polytropicInducedDensity_def]
    calc polytropicAmplitude k ρ *
          (polytropicConst k * posPartRpow (k + 3 / 2) (-1 - gravPotential (extendZeroLp ρ) x))
        ≤ C₂ * (polytropicConst k * ‖x‖ ^ (-(k + 3 / 2))) :=
          mul_le_mul (hamp_bounds hp ρ hρ).2
            (mul_le_mul_of_nonneg_left hpos_le (polytropicConst_pos hk).le)
            (mul_nonneg (polytropicConst_pos hk).le (posPartRpow_nonneg _ _)) hC₂_nn
      _ = G x := by dsimp [G, M_const]; ring
  rw [Lp.norm_def]
  exact ENNReal.toReal_mono hG_lt_top.ne (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hAe)

/-- **Unboundedness at the critical exponent**: without the condition `p < 3 / (k + 3/2)`,
`T(D)` need not be bounded in `L^p(B)`: for `k = 0` and `p = 2 = 3 / (0 + 3/2)`,
`polytropicOperator hp hk '' polytropeSpace 2` is unbounded in `L^2(B)`. -/
theorem not_isBounded_image_polytropicOperator_zero_two :
    ¬ Bornology.IsBounded
      (polytropicOperator (p := 2)
        (by rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num)
        (k := 0) (by norm_num) '' polytropeSpace 2) := by
  have hp2 : (3 / 2 : ℝ≥0∞) < 2 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))]; norm_num
  have hk0 : (-1 : ℝ) < 0 := by norm_num
  obtain ⟨C₁, _, hC₁_pos, _, hamp_bounds⟩ :=
    exists_polytropicAmplitude_bounds hk0 (by norm_num : (0 : ℝ) < 3 / 2)
  have hck_pos : 0 < polytropicConst 0 := polytropicConst_pos hk0
  set c : ℝ := C₁ * polytropicConst 0 * (2 : ℝ) ^ (-3 / 2 : ℝ)
  have hc_pos : 0 < c := by positivity
  intro hbdd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M₀ : ℝ := max M 0
  let t : ℝ := M₀ ^ 2 / (4 * Real.pi * c ^ 2) + 1 - Real.log (1 / 2)
  let ε : ℝ := min (1 / 4) (Real.exp (-t))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
  have hε_lt_half : ε < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_lt_one : ε < 1 := hε_lt_half.trans (by norm_num)
  have hlog_ε : Real.log ε ≤ -t :=
    (Real.log_le_log hε_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
  let A_amp : ℝ := 3 / (4 * Real.pi * ε ^ 3)
  have hA_pos : 0 < A_amp := by dsimp only [A_amp]; positivity
  let g_ε : ℝ → ℝ := fun r ↦ if r < ε then A_amp else 0
  have hg_meas : Measurable g_ε :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hg_nn : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g_ε r := fun r _ ↦ by
    dsimp only [g_ε]; split_ifs; exacts [hA_pos.le, le_rfl]
  have hg_anti : AntitoneOn g_ε (Set.Ioo 0 1) := fun r₁ _ r₂ _ hr₁₂ ↦ by
    dsimp only [g_ε]
    by_cases h2 : r₂ < ε
    · simp only [lt_of_le_of_lt hr₁₂ h2, h2, ↓reduceIte, le_rfl]
    · simp only [h2, ↓reduceIte]; split_ifs; exacts [hA_pos.le, le_rfl]
  have : Fact (volume (Metric.ball (0 : E3) 1) < ⊤) := ⟨measure_ball_lt_top⟩
  have hmemLp : MemLp (fun x : E3 ↦ g_ε ‖x‖) 2 (volume.restrict (Metric.ball (0 : E3) 1)) :=
    MemLp.of_bound ((hg_meas.comp measurable_norm).aestronglyMeasurable) A_amp
      (ae_of_all _ fun x ↦ by
        dsimp only [g_ε]; split_ifs
        · rw [Real.norm_of_nonneg hA_pos.le]
        · rw [norm_zero]; exact hA_pos.le)
  let ρ_ε : Lp ℝ 2 (volume.restrict (Metric.ball (0 : E3) 1)) :=
    hmemLp.toLp (fun x : E3 ↦ g_ε ‖x‖)
  have hcoe_ρ : (ρ_ε : E3 → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : E3) 1)] fun x ↦ g_ε ‖x‖ :=
    hmemLp.coeFn_toLp
  have hrad_int_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ 2 * g_ε s) (Set.Ioo 0 1) volume :=
    integrableOn_ball_radial_iff.mp (hmemLp.integrable (by norm_num))
  have hmass_Ioo : 4 * Real.pi * (∫ s in Set.Ioo 0 1, s ^ 2 * g_ε s) = 1 := by
    have hleft : (∫ s in Set.Ioo 0 ε, s ^ 2 * g_ε s) = (ε ^ 3 / 3) * A_amp := by
      have hcongr : (∫ s in Set.Ioo 0 ε, s ^ 2 * g_ε s) = ∫ s in Set.Ioo 0 ε, s ^ 2 * A_amp :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [g_ε]; simp only [hs.2, ↓reduceIte]
      rw [hcongr, integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hε_pos.le, integral_pow]
      norm_num
    have hright : (∫ s in Set.Ioo ε 1, s ^ 2 * g_ε s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        dsimp only [g_ε]; simp only [not_lt.mpr hs.1.le, ↓reduceIte, mul_zero]
    rw [setIntegral_Ioo_split hε_pos.le hε_lt_one.le hrad_int_Ioo, hleft, hright, add_zero]
    dsimp only [A_amp]; field_simp [Real.pi_ne_zero, hε_pos.ne']
  have hρ_mem : ρ_ε ∈ polytropeSpace 2 := by
    rw [mem_polytropeSpace_iff]
    refine ⟨⟨g_ε, hg_nn, hg_anti, hcoe_ρ⟩, ?_⟩
    rw [integral_congr_ae hcoe_ρ,
      setIntegral_ball_eq_four_pi_integral g_ε zero_le_one
        (integrableOn_ball_radial_iff.mpr hrad_int_Ioo),
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      hmass_Ioo]
  have hrad_int_Ioi := integrableOn_sq_mul_radialExtendZero_Ioi hrad_int_Ioo
  have hae_ext := extendZeroLp_ae_eq_radialExtendZero ρ_ε hcoe_ρ
  have hrad_zero : ∀ s ≥ ε, radialExtendZero g_ε s = 0 := fun s hs ↦ by
    rw [radialExtendZero_def]; split_ifs
    · dsimp only [g_ε]; simp only [not_lt.mpr hs, ↓reduceIte]
    · rfl
  have hU_eq : ∀ x : E3, ε ≤ ‖x‖ → gravPotential (extendZeroLp ρ_ε) x = -(1 / ‖x‖) := by
    intro x hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hε_pos.trans_le hx).ne'
    rw [gravPotential_congr_ae hae_ext x,
      gravPotential_radial_formula hg_meas hg_nn hrad_int_Ioi hx0]
    have h1 : (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * radialExtendZero g_ε s) =
        ∫ s in Set.Ioo 0 1, s ^ 2 * g_ε s := by
      have hsub1 : (∫ s in Set.Ioo 0 ‖x‖, s ^ 2 * radialExtendZero g_ε s) =
          ∫ s in Set.Ioo 0 ε, s ^ 2 * radialExtendZero g_ε s := by
        rw [setIntegral_Ioo_split hε_pos.le hx (hrad_int_Ioi.mono_set Ioo_subset_Ioi_self),
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioo ε ‖x‖)
            (fun s hs ↦ by rw [hrad_zero s hs.1.le, mul_zero]), add_zero]
      have hsub2 : (∫ s in Set.Ioo 0 1, s ^ 2 * g_ε s) = ∫ s in Set.Ioo 0 ε, s ^ 2 * g_ε s := by
        rw [setIntegral_Ioo_split hε_pos.le hε_lt_one.le hrad_int_Ioo,
          setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioo ε 1) (fun s hs ↦ by
            dsimp only [g_ε]; simp only [not_lt.mpr hs.1.le, ↓reduceIte, mul_zero]), add_zero]
      rw [hsub1, hsub2]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [radialExtendZero_of_mem g_ε ⟨hs.1, hs.2.trans hε_lt_one⟩]
    have h2 : (∫ s in Set.Ioi ‖x‖, s * radialExtendZero g_ε s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        rw [hrad_zero s (hx.trans (mem_Ioi.mp hs).le), mul_zero]
    rw [h1, h2, mul_zero, sub_zero,
      show -(4 * Real.pi / ‖x‖) * (∫ s in Set.Ioo 0 1, s ^ 2 * g_ε s) =
        -(4 * Real.pi * ∫ s in Set.Ioo 0 1, s ^ 2 * g_ε s) / ‖x‖ from by ring, hmass_Ioo]
    ring
  let Tρ := polytropicOperator hp2 hk0 ρ_ε
  let φ_ε : ℝ → ℝ := fun r ↦ if ε < r then r ^ (-3 : ℝ) else 0
  have hφ_int_Ioo : IntegrableOn (fun s : ℝ ↦ s ^ 2 * φ_ε s) (Set.Ioo 0 (1 / 2)) volume := by
    have hmeas : Measurable (fun s : ℝ ↦ s ^ 2 * φ_ε s) :=
      (measurable_id.pow_const 2).mul
        (Measurable.ite measurableSet_Ioi (measurable_id.pow_const _) measurable_const)
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := ε⁻¹)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    dsimp only [φ_ε]
    split_ifs with hlt
    · have hrew : s ^ 2 * s ^ (-3 : ℝ) = s⁻¹ := by
        rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; norm_num [Real.rpow_neg_one]
      rw [hrew, Real.norm_of_nonneg (inv_nonneg.mpr hs.1.le)]
      exact inv_anti₀ hε_pos hlt.le
    · rw [mul_zero, norm_zero]; exact inv_nonneg.mpr hε_pos.le
  have hφ_int_ball : IntegrableOn (fun x : E3 ↦ φ_ε ‖x‖) (Metric.ball (0 : E3) (1 / 2)) volume :=
    integrableOn_ball_radial_iff.mpr hφ_int_Ioo
  have hφ_integral : (∫ x in Metric.ball (0 : E3) (1 / 2), c ^ 2 * φ_ε ‖x‖) =
      4 * Real.pi * c ^ 2 * (Real.log (1 / 2) - Real.log ε) := by
    rw [integral_const_mul, setIntegral_ball_eq_four_pi_integral φ_ε (by norm_num) hφ_int_ball,
      intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_Ioo_split hε_pos.le hε_lt_half.le hφ_int_Ioo]
    have hleft : (∫ s in Set.Ioo 0 ε, s ^ 2 * φ_ε s) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        dsimp only [φ_ε]; simp only [not_lt.mpr hs.2.le, ↓reduceIte, mul_zero]
    have hright : (∫ s in Set.Ioo ε (1 / 2), s ^ 2 * φ_ε s) = Real.log (1 / 2) - Real.log ε := by
      have hcongr : (∫ s in Set.Ioo ε (1 / 2), s ^ 2 * φ_ε s) = ∫ s in Set.Ioo ε (1 / 2), s⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [φ_ε]; simp only [hs.1, ↓reduceIte]
          rw [← Real.rpow_natCast s 2, ← Real.rpow_add (hε_pos.trans hs.1)]
          norm_num [Real.rpow_neg_one]
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hε_lt_half.le,
        integral_inv_of_pos hε_pos (by norm_num : (0 : ℝ) < 1 / 2),
        Real.log_div (by norm_num) hε_pos.ne']
    rw [hleft, zero_add, hright]; ring
  have hpointwise : ∀ᵐ x : E3 ∂(volume.restrict (Metric.ball (0 : E3) (1 / 2))),
      c ^ 2 * φ_ε ‖x‖ ≤ ‖(Tρ : E3 → ℝ) x‖ ^ 2 := by
    have hae := ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (polytropicOperator_coeFn_ae_eq hp2 hk0 ρ_ε)
    filter_upwards [hae, ae_restrict_mem measurableSet_ball] with x hx_eq hx_ball
    dsimp only [φ_ε]
    split_ifs with hlt
    · have hnorm_lt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx_ball
      have hnorm_pos : 0 < ‖x‖ := hε_pos.trans hlt
      have harg_ge : (2 * ‖x‖)⁻¹ ≤ -1 - gravPotential (extendZeroLp ρ_ε) x := by
        rw [hU_eq x hlt.le]
        have h1 : 1 ≤ (2 * ‖x‖)⁻¹ := (one_le_inv₀ (by positivity)).mpr (by linarith)
        have h2 : ‖x‖⁻¹ = (2 * ‖x‖)⁻¹ + (2 * ‖x‖)⁻¹ := by field_simp [hnorm_pos.ne']; ring
        linarith [one_div ‖x‖]
      have hpos_ge : (2 * ‖x‖) ^ (-3 / 2 : ℝ) ≤
          posPartRpow (0 + 3 / 2) (-1 - gravPotential (extendZeroLp ρ_ε) x) := by
        have hm := monotone_posPartRpow (by norm_num : (0 : ℝ) ≤ 0 + 3 / 2) harg_ge
        rw [posPartRpow_of_pos (inv_pos.mpr (by positivity)), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), show -(0 + (3 / 2 : ℝ)) = -3 / 2 from by ring] at hm
        exact hm
      have hT_ge : c * ‖x‖ ^ (-3 / 2 : ℝ) ≤ (Tρ : E3 → ℝ) x := by
        rw [hx_eq, polytropicInducedDensity_def]
        calc c * ‖x‖ ^ (-3 / 2 : ℝ)
            = (C₁ * polytropicConst 0) * (2 * ‖x‖) ^ (-3 / 2 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hnorm_pos.le]; dsimp only [c]; ring
          _ ≤ (polytropicAmplitude 0 ρ_ε * polytropicConst 0) *
                posPartRpow (0 + 3 / 2) (-1 - gravPotential (extendZeroLp ρ_ε) x) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hamp_bounds hp2 ρ_ε hρ_mem).1 hck_pos.le)
                hpos_ge (Real.rpow_nonneg (by positivity) _)
                (mul_nonneg (polytropicAmplitude_nonneg hk0 ρ_ε) hck_pos.le)
          _ = polytropicAmplitude 0 ρ_ε * (polytropicConst 0 *
                posPartRpow (0 + 3 / 2) (-1 - gravPotential (extendZeroLp ρ_ε) x)) := by ring
      have hc_nn : 0 ≤ c * ‖x‖ ^ (-3 / 2 : ℝ) :=
        mul_nonneg hc_pos.le (Real.rpow_nonneg hnorm_pos.le _)
      have hsq : (c * ‖x‖ ^ (-3 / 2 : ℝ)) ^ 2 ≤ ‖(Tρ : E3 → ℝ) x‖ ^ 2 :=
        sq_le_sq.mpr (by
          rw [abs_of_nonneg hc_nn, abs_of_nonneg (norm_nonneg _)]
          exact hT_ge.trans (le_abs_self _))
      rwa [mul_pow, ← Real.rpow_natCast (‖x‖ ^ (-3 / 2 : ℝ)) 2, ← Real.rpow_mul hnorm_pos.le,
        show (-3 / 2 : ℝ) * (2 : ℕ) = -3 from by norm_num] at hsq
    · rw [mul_zero]; exact sq_nonneg _
  have hnorm_sq_ge : 4 * Real.pi * c ^ 2 * (Real.log (1 / 2) - Real.log ε) ≤ ‖Tρ‖ ^ 2 := by
    have hT_int : IntegrableOn (fun x : E3 ↦ ‖(Tρ : E3 → ℝ) x‖ ^ 2)
        (Metric.ball (0 : E3) (1 / 2)) volume :=
      (Lp.memLp Tρ).integrableOn_norm_sub_sq_of_subset
        (Metric.ball_subset_ball (by norm_num)) measure_ball_lt_top.ne 0 |>.congr_fun
        (fun _ _ ↦ by simp) measurableSet_ball
    calc 4 * Real.pi * c ^ 2 * (Real.log (1 / 2) - Real.log ε)
        = ∫ x in Metric.ball (0 : E3) (1 / 2), c ^ 2 * φ_ε ‖x‖ := hφ_integral.symm
      _ ≤ ∫ x in Metric.ball (0 : E3) (1 / 2), ‖(Tρ : E3 → ℝ) x‖ ^ 2 :=
          integral_mono_ae (hφ_int_ball.const_mul _) hT_int hpointwise
      _ ≤ ‖Tρ‖ ^ 2 :=
          MeasureTheory.Lp.setIntegral_norm_sq_le_norm_sq Tρ
            (Metric.ball_subset_ball (by norm_num))
  have hT_le_M₀ : ‖Tρ‖ ≤ M₀ := (hM Tρ ⟨ρ_ε, hρ_mem, rfl⟩).trans (le_max_left M 0)
  have hT_sq_le : ‖Tρ‖ ^ 2 ≤ M₀ ^ 2 := by
    nlinarith [norm_nonneg Tρ, hT_le_M₀, le_max_right M 0]
  have hpi_c : 0 < 4 * Real.pi * c ^ 2 := by positivity
  have h1 : M₀ ^ 2 / (4 * Real.pi * c ^ 2) + 1 ≤ Real.log (1 / 2) - Real.log ε := by
    dsimp only [t] at hlog_ε; linarith
  have hlog_ge : M₀ ^ 2 + 4 * Real.pi * c ^ 2 ≤
      4 * Real.pi * c ^ 2 * (Real.log (1 / 2) - Real.log ε) := by
    calc M₀ ^ 2 + 4 * Real.pi * c ^ 2
        = (4 * Real.pi * c ^ 2) * (M₀ ^ 2 / (4 * Real.pi * c ^ 2) + 1) := by
          field_simp [hpi_c.ne']
      _ ≤ 4 * Real.pi * c ^ 2 * (Real.log (1 / 2) - Real.log ε) :=
          mul_le_mul_of_nonneg_left h1 hpi_c.le
  linarith

end PolytropicOperator

end Papers.arxiv_2412_01544
