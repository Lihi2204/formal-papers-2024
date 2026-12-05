module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Taha Shah, Gourab Ghatak, Shobha
   Sundar Ram, "Fine Grained Analysis and Optimization of Large Scale Automotive Radar
   Networks", arXiv:2412.00441 (v1), https://arxiv.org/abs/2412.00441. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00441.NetworkGeometry

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Target Sector Area and Exact Line Chord Length

This module formalizes the forward target sector $\mathcal{N}_{(0, r_0)}^+(R)$, its Lebesgue
area $\Omega R^2$, the $1$-dimensional Hausdorff chord length of an oriented street line
`needleOrientedLine θ r` inside the sector, and the exact closed-form chord length
`exactSectorChordLength` across all $(\theta, r) \in \mathbb{R} \times [0, \infty)$ from
`arXiv:2412.00441v1` (Section 3.1, Definition 3).

## Main declarations

- `forwardTargetSector`, `mem_forwardTargetSector_iff`, `measurableSet_forwardTargetSector`,
  `forwardTargetSector_eq_vadd`: forward target sector $\mathcal{N}_{(0, r_0)}^+(R)$ and
  translation invariance.
- `volume_forwardTargetSector`, `volume_real_forwardTargetSector`: Lebesgue area $\Omega R^2$.
- `lineSegmentLengthInSector`, `lineSegmentLengthInSector_nonneg`,
  `hausdorffMeasure_carrier_inter_forwardTargetSector`: chord length inside
  $\mathcal{N}_{(0, 0)}^+(R)$ and its $1$-dimensional Hausdorff measure identity (Definition 3).
- `param_mem_forwardTargetSector_iff`, `setOf_param_mem_forwardTargetSector`,
  `exactSectorChordLength`, `exactSectorChordLength_def`, `lineSegmentLengthInSector_eq_exact`:
  interval characterization and complete exact chord length for all $(\theta, r)$.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 3.1, Definition 3 (`\label{def:def_3}`): `forwardTargetSector`,
    `lineSegmentLengthInSector`, `hausdorffMeasure_carrier_inter_forwardTargetSector`,
    `setOf_param_mem_forwardTargetSector`, `exactSectorChordLength`,
    `lineSegmentLengthInSector_eq_exact`.
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

section ForwardTargetSectorAndExactLength

/-- Forward target sector $\mathcal{N}_{(0, r_0)}^{+}(R)$ of an ego radar located at `(0, r₀)`
with upward boresight `(0, 1)`, half-beamwidth `Ω`, and range `R` (Section 3.1). -/
def forwardTargetSector (r₀ R Ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  radarSectorPlus !₂[0, r₀] !₂[0, 1] Ω R

/-- Defining equation for `forwardTargetSector`. -/
lemma forwardTargetSector_def (r₀ R Ω : ℝ) :
    forwardTargetSector r₀ R Ω = radarSectorPlus !₂[0, r₀] !₂[0, 1] Ω R := (rfl)

/-- Membership characterization for `forwardTargetSector`, matching Section 3.1. -/
@[simp, grind =]
theorem mem_forwardTargetSector_iff {r₀ R Ω : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ forwardTargetSector r₀ R Ω ↔
      p ≠ !₂[0, r₀] ∧ p 1 - r₀ > Real.cos Ω * ‖p - !₂[0, r₀]‖ ∧ ‖p - !₂[0, r₀]‖ ≤ R := by
  rw [forwardTargetSector_def, mem_radarSectorPlus_iff]
  have hinner : ⟪p - !₂[0, r₀], !₂[0, 1]⟫ = p 1 - r₀ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, PiLp.sub_apply]
    ring
  rw [hinner]

/-- Every `forwardTargetSector r₀ R Ω` is Borel measurable. -/
theorem measurableSet_forwardTargetSector (r₀ R Ω : ℝ) :
    MeasurableSet (forwardTargetSector r₀ R Ω) :=
  measurableSet_radarSectorPlus !₂[0, r₀] !₂[0, 1] Ω R

/-- Translation relation between `forwardTargetSector r₀ R Ω` and `forwardTargetSector 0 R Ω`. -/
theorem forwardTargetSector_eq_vadd (r₀ R Ω : ℝ) :
    forwardTargetSector r₀ R Ω = (· + !₂[0, r₀]) '' forwardTargetSector 0 R Ω := by
  have h0 : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) + !₂[0, r₀] = !₂[0, r₀] := by
    ext i; fin_cases i <;> simp
  rw [forwardTargetSector_def, forwardTargetSector_def]
  conv_lhs => rw [← h0]
  exact radarSectorPlus_translate !₂[0, 0] !₂[0, 1] !₂[0, r₀] Ω R

private lemma sin_gt_cos_iff_mem_Ioo {Ω φ : ℝ} (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.sin φ > Real.cos Ω ↔ φ ∈ Set.Ioo (Real.pi / 2 - Ω) (Real.pi / 2 + Ω) := by
  set ψ : ℝ := Real.pi / 2 - φ
  have hsin : Real.sin φ = Real.cos ψ := by
    rw [show φ = Real.pi / 2 - ψ by dsimp [ψ]; ring, Real.sin_pi_div_two_sub]
  rw [gt_iff_lt, hsin, Set.mem_Ioo]
  constructor
  · intro hlt
    have hcos_pos : 0 < Real.cos Ω :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
    have hψ_pos : 0 < Real.cos ψ := hcos_pos.trans hlt
    have hψ_lt : ψ < Real.pi / 2 := by
      by_contra hge
      rw [not_lt] at hge
      have hle : ψ ≤ Real.pi + Real.pi / 2 := by dsimp [ψ]; linarith [hφ.1]
      exact (not_lt_of_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hge hle)) hψ_pos
    have habs_lt : |ψ| < Real.pi / 2 := abs_lt.mpr ⟨by dsimp [ψ]; linarith [hφ.2], hψ_lt⟩
    have habs_Ω : |ψ| < Ω := by
      by_contra hge
      rw [not_lt] at hge
      have hle := Real.strictAntiOn_cos.antitoneOn ⟨hΩ0.le, by linarith⟩
        ⟨abs_nonneg ψ, by linarith⟩ hge
      rw [Real.cos_abs] at hle
      exact (not_lt_of_ge hle) hlt
    obtain ⟨h1, h2⟩ := abs_lt.mp habs_Ω
    exact ⟨by dsimp [ψ] at h2; linarith, by dsimp [ψ] at h1; linarith⟩
  · rintro ⟨h1, h2⟩
    have habs_Ω : |ψ| < Ω := abs_lt.mpr ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩
    rw [← Real.cos_abs ψ]
    exact Real.strictAntiOn_cos ⟨abs_nonneg ψ, by linarith⟩ ⟨hΩ0.le, by linarith⟩ habs_Ω

private lemma lintegral_ofReal_Ioc_zero (R : ℝ) (hR : 0 ≤ R) :
    ∫⁻ ρ in Set.Ioc 0 R, ENNReal.ofReal ρ = ENNReal.ofReal (R ^ 2 / 2) := by
  have hint : IntegrableOn (fun ρ : ℝ ↦ ρ) (Set.Ioc 0 R) volume :=
    continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : ∀ᵐ ρ ∂(volume.restrict (Set.Ioc 0 R)), 0 ≤ ρ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ hρ ↦ hρ.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hR,
    integral_id, zero_pow two_ne_zero, sub_zero]

private lemma volume_forwardTargetSector_zero {R Ω : ℝ} (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hR : 0 ≤ R) :
    volume (forwardTargetSector 0 R Ω) = ENNReal.ofReal (Ω * R ^ 2) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hemp : forwardTargetSector 0 0 Ω = ∅ := by
      ext p
      simp only [mem_forwardTargetSector_iff, Set.mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro hp0 _
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hp0)
    rw [hemp, measure_empty]
    simp
  let F : Set (EuclideanSpace ℝ (Fin 2)) := forwardTargetSector 0 R Ω
  let E : Set ℂ := complexEuclideanEquiv ⁻¹' F
  have hEm : MeasurableSet E :=
    (measurableSet_forwardTargetSector 0 R Ω).preimage complexEuclideanEquiv.continuous.measurable
  have hvolF : volume F = ∫⁻ z : ℂ, E.indicator (1 : ℂ → ℝ≥0∞) z := by
    rw [lintegral_indicator_one hEm]
    exact (measurePreserving_complexEuclideanEquiv.measure_preimage
      (measurableSet_forwardTargetSector 0 R Ω).nullMeasurableSet).symm
  let S : Set (ℝ × ℝ) := Set.Ioc 0 R ×ˢ Set.Ioo (Real.pi / 2 - Ω) (Real.pi / 2 + Ω)
  have hSsub : S ⊆ Complex.polarCoord.target := by
    rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    simp only [Complex.polarCoord_target, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo]
    exact ⟨hρ.1, by linarith [hφ.1], by linarith [hφ.2]⟩
  have hind : ∀ p ∈ Complex.polarCoord.target,
      ENNReal.ofReal p.1 • E.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) =
        S.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) p := by
    rintro ⟨ρ, φ⟩ ⟨hρ, hφ⟩
    have hx : complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ)) 0 = ρ * Real.cos φ := by
      simp only [complexEuclideanEquiv_apply, Complex.polarCoord_symm_apply, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add,
        Matrix.cons_val_zero]
      ring
    have hy : complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ)) 1 = ρ * Real.sin φ := by
      simp only [complexEuclideanEquiv_apply, Complex.polarCoord_symm_apply, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    have hnorm : ‖complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ))‖ = ρ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hx, hy]
      simp only [Real.norm_eq_abs, sq_abs]
      have hsq : (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = ρ ^ 2 := by
        linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq φ
      rw [hsq, Real.sqrt_sq hρ.le]
    have hmem : Complex.polarCoord.symm (ρ, φ) ∈ E ↔ (ρ, φ) ∈ S := by
      simp only [E, F, Set.mem_preimage, mem_forwardTargetSector_iff, S, Set.mem_prod, Set.mem_Ioc]
      have hp0 : complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ)) - !₂[0, 0] =
          complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ)) := by
        ext i; fin_cases i <;> simp
      have hρpos : 0 < ρ := hρ
      have hne0 : complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ)) ≠ !₂[0, 0] := by
        intro h0
        have hnorm0 : ‖complexEuclideanEquiv (Complex.polarCoord.symm (ρ, φ))‖ = 0 := by
          rw [h0]
          have hz : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by
            ext i; fin_cases i <;> rfl
          rw [hz, norm_zero]
        exact hρpos.ne' (hnorm ▸ hnorm0)
      rw [hp0, sub_zero, hnorm, hy, gt_iff_lt, mul_comm (Real.cos Ω) ρ,
        mul_lt_mul_iff_right₀ hρpos, ← gt_iff_lt, sin_gt_cos_iff_mem_Ioo hΩ0 hΩ1 hφ]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨hρ, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨hne0, h1, h2⟩⟩
    by_cases hp : Complex.polarCoord.symm (ρ, φ) ∈ E
    · have hpS : (ρ, φ) ∈ S := hmem.mp hp
      simp only [hp, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, hpS]
    · have hpS : (ρ, φ) ∉ S := fun h ↦ hp (hmem.mpr h)
      simp only [hp, not_false_eq_true, Set.indicator_of_notMem, smul_zero, hpS]
  have hpolar : (∫⁻ z : ℂ, E.indicator (1 : ℂ → ℝ≥0∞) z) =
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • E.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) :=
    (Complex.lintegral_comp_polarCoord_symm (E.indicator (1 : ℂ → ℝ≥0∞))).symm
  rw [hvolF, hpolar,
    setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hind,
    setLIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo),
    Set.inter_eq_left.mpr hSsub]
  dsimp only [S]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1)
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ioo]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal,
    lintegral_ofReal_Ioc_zero R hR, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Lebesgue area of `forwardTargetSector r₀ R Ω` equals `ENNReal.ofReal (Ω * R ^ 2)` for
`0 < Ω < π / 2` and `0 ≤ R`. -/
theorem volume_forwardTargetSector {r₀ R Ω : ℝ} (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hR : 0 ≤ R) :
    volume (forwardTargetSector r₀ R Ω) = ENNReal.ofReal (Ω * R ^ 2) := by
  have himg : forwardTargetSector r₀ R Ω =
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ p - !₂[0, r₀]) ⁻¹' forwardTargetSector 0 R Ω := by
    ext p
    simp only [Set.mem_preimage, mem_forwardTargetSector_iff]
    have hsub : p - !₂[0, r₀] - !₂[0, 0] = p - !₂[0, r₀] := by
      ext i; fin_cases i <;> simp
    have hne : p ≠ !₂[0, r₀] ↔ p - !₂[0, r₀] ≠ !₂[0, 0] := by
      rw [ne_eq, ne_eq, sub_eq_iff_eq_add]
      have h0 : !₂[0, 0] + !₂[0, r₀] = !₂[0, r₀] := by ext i; fin_cases i <;> simp
      rw [h0]
    have h1 : (p - !₂[0, r₀]) 1 - 0 = p 1 - r₀ := by simp
    rw [hsub, hne, h1]
  rw [himg, (measurePreserving_sub_right volume !₂[0, r₀]).measure_preimage
    (measurableSet_forwardTargetSector 0 R Ω).nullMeasurableSet]
  exact volume_forwardTargetSector_zero hΩ0 hΩ1 hR

/-- Real-valued Lebesgue area of `forwardTargetSector r₀ R Ω` equals `Ω * R ^ 2`. -/
theorem volume_real_forwardTargetSector {r₀ R Ω : ℝ} (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hR : 0 ≤ R) :
    volume.real (forwardTargetSector r₀ R Ω) = Ω * R ^ 2 := by
  rw [measureReal_def, volume_forwardTargetSector hΩ0 hΩ1 hR,
    ENNReal.toReal_ofReal (by positivity)]

/-- Length $|L(\theta, r) \cap \mathcal{N}_{(0, 0)}^{+}(R)|_1$ of the intersection of the
oriented line `needleOrientedLine θ r` with `forwardTargetSector 0 R Ω` (Section 3.1). -/
noncomputable def lineSegmentLengthInSector (θ r R Ω : ℝ) : ℝ :=
  volume.real {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω}

/-- Defining Lebesgue length formula for `lineSegmentLengthInSector`. -/
lemma lineSegmentLengthInSector_def (θ r R Ω : ℝ) :
    lineSegmentLengthInSector θ r R Ω =
      volume.real {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} := (rfl)

/-- `lineSegmentLengthInSector` is always nonnegative. -/
theorem lineSegmentLengthInSector_nonneg (θ r R Ω : ℝ) :
    0 ≤ lineSegmentLengthInSector θ r R Ω :=
  ENNReal.toReal_nonneg

private lemma isometry_param_needleOrientedLine (θ r : ℝ) :
    Isometry (needleOrientedLine θ r).param := by
  rw [isometry_iff_dist_eq]
  intro s₁ s₂
  rw [dist_eq_norm, param_needleOrientedLine_apply, param_needleOrientedLine_apply,
    EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.dist_eq]
  have hsq : ((r * Real.cos θ - s₁ * Real.sin θ) - (r * Real.cos θ - s₂ * Real.sin θ)) ^ 2 +
      ((r * Real.sin θ + s₁ * Real.cos θ) - (r * Real.sin θ + s₂ * Real.cos θ)) ^ 2 =
      (s₁ - s₂) ^ 2 := by
    linear_combination (s₁ - s₂) ^ 2 * Real.sin_sq_add_cos_sq θ
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- $1$-dimensional Hausdorff measure of
`(needleOrientedLine θ r).carrier ∩ forwardTargetSector 0 R Ω` equals
`lineSegmentLengthInSector θ r R Ω` (Definition 3, `\label{def:def_3}`). -/
theorem hausdorffMeasure_carrier_inter_forwardTargetSector (θ r R Ω : ℝ) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((needleOrientedLine θ r).carrier ∩ forwardTargetSector 0 R Ω) =
      lineSegmentLengthInSector θ r R Ω := by
  let S : Set ℝ := {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω}
  have himg : (needleOrientedLine θ r).carrier ∩ forwardTargetSector 0 R Ω =
      (needleOrientedLine θ r).param '' S := by
    rw [OrientedLine.carrier_def]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, S, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨s, hsx⟩, hx⟩ ↦ ⟨s, hsx ▸ hx, hsx⟩, fun ⟨s, hs, hsx⟩ ↦ ⟨⟨s, hsx⟩, hsx ▸ hs⟩⟩
  rw [measureReal_def, himg,
    (isometry_param_needleOrientedLine θ r).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, lineSegmentLengthInSector_def, measureReal_def]

private lemma cone_coord_iff {x y Ω : ℝ} (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2)
    (hne : (x, y) ≠ (0, 0)) :
    y > Real.cos Ω * √(x ^ 2 + y ^ 2) ↔
      -y * Real.sin Ω < x * Real.cos Ω ∧ x * Real.cos Ω < y * Real.sin Ω := by
  have hcos_pos : 0 < Real.cos Ω :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hΩ1⟩
  have hsin_pos : 0 < Real.sin Ω :=
    Real.sin_pos_of_mem_Ioo ⟨hΩ0, by linarith [Real.pi_pos]⟩
  have habs : |x * Real.cos Ω| < y * Real.sin Ω ↔
      -y * Real.sin Ω < x * Real.cos Ω ∧ x * Real.cos Ω < y * Real.sin Ω := by
    rw [abs_lt, neg_mul]
  rw [gt_iff_lt, ← habs]
  constructor
  · intro hcone
    have hsq_pos : 0 < √(x ^ 2 + y ^ 2) := by
      rcases eq_or_ne x 0 with rfl | hx0
      · have hy0 : y ≠ 0 := fun hy0 ↦ hne (Prod.ext rfl hy0)
        exact Real.sqrt_pos.mpr (by positivity)
      · exact Real.sqrt_pos.mpr (by positivity)
    have hy_pos : 0 < y := (mul_pos hcos_pos hsq_pos).trans hcone
    have hsq_lt : Real.cos Ω ^ 2 * (x ^ 2 + y ^ 2) < y ^ 2 := by
      have h1 := mul_self_lt_mul_self (by positivity) hcone
      rw [← sq, ← sq, mul_pow, Real.sq_sqrt (by positivity)] at h1
      exact h1
    have hsq_xy : |x * Real.cos Ω| ^ 2 < (y * Real.sin Ω) ^ 2 := by
      rw [sq_abs, mul_pow, mul_pow, Real.sin_sq]; linarith
    exact (abs_lt_of_sq_lt_sq' hsq_xy (mul_pos hy_pos hsin_pos).le).2
  · intro hlt
    have hy_pos : 0 < y :=
      pos_of_mul_pos_left ((abs_nonneg (x * Real.cos Ω)).trans_lt hlt) hsin_pos.le
    have hsq_xy : |x * Real.cos Ω| ^ 2 < (y * Real.sin Ω) ^ 2 :=
      sq_lt_sq' (by linarith [abs_nonneg (x * Real.cos Ω), mul_pos hy_pos hsin_pos]) hlt
    rw [sq_abs, mul_pow, mul_pow, Real.sin_sq] at hsq_xy
    have hsq_lt : Real.cos Ω ^ 2 * (x ^ 2 + y ^ 2) < y ^ 2 := by linarith
    exact (abs_lt_of_sq_lt_sq' (by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq_lt) hy_pos.le).2

private lemma param_mem_forwardTargetSector_iff_aux {θ r s R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 ≤ R) :
    (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω ↔
      r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
        s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
        s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω) := by
  rw [mem_forwardTargetSector_iff, param_needleOrientedLine_apply]
  set x : ℝ := r * Real.cos θ - s * Real.sin θ
  set y : ℝ := r * Real.sin θ + s * Real.cos θ
  have hxy_sq : x ^ 2 + y ^ 2 = r ^ 2 + s ^ 2 := by
    dsimp [x, y]
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ + s ^ 2 * Real.sin_sq_add_cos_sq θ
  have hnorm : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ = √(r ^ 2 + s ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs, hxy_sq]
  have hne : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[0, 0] ↔ (r, s) ≠ (0, 0) := by
    rw [ne_eq, ne_eq, ← sub_eq_zero, ← norm_eq_zero, hnorm, Real.sqrt_eq_zero (by positivity),
      add_eq_zero_iff_of_nonneg (sq_nonneg r) (sq_nonneg s), sq_eq_zero_iff, sq_eq_zero_iff,
      Prod.mk.injEq]
  have hball : ‖(!₂[x, y] : EuclideanSpace ℝ (Fin 2)) - !₂[0, 0]‖ ≤ R ↔ r ^ 2 + s ^ 2 ≤ R ^ 2 := by
    rw [hnorm, Real.sqrt_le_iff]
    exact and_iff_right hR
  have hsin_plus : s * Real.sin (θ + Ω) - r * Real.cos (θ + Ω) =
      y * Real.sin Ω - x * Real.cos Ω := by
    dsimp [x, y]; rw [Real.sin_add, Real.cos_add]; ring
  have hsin_minus : r * Real.cos (θ - Ω) - s * Real.sin (θ - Ω) =
      y * Real.sin Ω + x * Real.cos Ω := by
    dsimp [x, y]; rw [Real.cos_sub, Real.sin_sub]; ring
  rw [hne, hball]
  refine ⟨fun ⟨hne', hcone, hle'⟩ ↦ ?_, fun ⟨hle', hne', hp, hm⟩ ↦ ?_⟩
  · have hxy_ne : (x, y) ≠ (0, 0) := by
      intro h0
      have hx0 : x = 0 := congrArg Prod.fst h0
      have hy0 : y = 0 := congrArg Prod.snd h0
      have h0' : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
        ext i; fin_cases i <;> simp [hx0, hy0]
      exact (hne.mpr hne') h0'
    have hcone' : y > Real.cos Ω * √(x ^ 2 + y ^ 2) := by
      simpa [hnorm, hxy_sq] using hcone
    obtain ⟨h1, h2⟩ := (cone_coord_iff hΩ0 hΩ1 hxy_ne).mp hcone'
    exact ⟨hle', hne', by linarith [hsin_plus], by linarith [hsin_minus]⟩
  · have hxy_ne : (x, y) ≠ (0, 0) := by
      intro h0
      have hx0 : x = 0 := congrArg Prod.fst h0
      have hy0 : y = 0 := congrArg Prod.snd h0
      have h0' : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
        ext i; fin_cases i <;> simp [hx0, hy0]
      exact (hne.mpr hne') h0'
    have hcone' :=
      (cone_coord_iff hΩ0 hΩ1 hxy_ne).mpr ⟨by linarith [hsin_minus], by linarith [hsin_plus]⟩
    refine ⟨hne', ?_, hle'⟩
    simpa [hnorm, hxy_sq] using hcone'

/-- Pointwise interval-inequality characterization of `(needleOrientedLine θ r).param s ∈
forwardTargetSector 0 R Ω` for `0 < Ω < π / 2`, `0 ≤ R`, `0 ≤ r`. -/
theorem param_mem_forwardTargetSector_iff {θ r s R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 ≤ R) (_hr : 0 ≤ r) :
    (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω ↔
      r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
        s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
        s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω) :=
  param_mem_forwardTargetSector_iff_aux hΩ0 hΩ1 hR

/-- Set-level interval characterization `{s : ℝ | (needleOrientedLine θ r).param s ∈
forwardTargetSector 0 R Ω}` for `0 < Ω < π / 2`, `0 ≤ R`, `0 ≤ r`. -/
theorem setOf_param_mem_forwardTargetSector (θ r R Ω : ℝ)
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    {s : ℝ | (needleOrientedLine θ r).param s ∈ forwardTargetSector 0 R Ω} =
      {s : ℝ | r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
        s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
        s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω)} := by
  ext s
  exact param_mem_forwardTargetSector_iff hΩ0 hΩ1 hR hr

/-- Complete exact chord length of `needleOrientedLine θ r` inside `forwardTargetSector 0 R Ω`
for all `(θ, r) ∈ ℝ × [0, ∞)`, `0 < Ω < π / 2`, and `0 ≤ R`. -/
noncomputable def exactSectorChordLength (θ r R Ω : ℝ) : ℝ :=
  if R ≤ r then 0
  else if Real.sin (θ + Ω) ≤ 0 ∧ Real.sin (θ - Ω) ≤ 0 then 0
  else if r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0) then 0
  else
    let c := √(R ^ 2 - r ^ 2)
    let lo := if 0 < Real.sin (θ + Ω)
      then max (-c) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) else -c
    let hi := if 0 < Real.sin (θ - Ω)
      then min c (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) else c
    max (hi - lo) 0

/-- Defining formula for `exactSectorChordLength`. -/
lemma exactSectorChordLength_def (θ r R Ω : ℝ) :
    exactSectorChordLength θ r R Ω =
      if R ≤ r then 0
      else if Real.sin (θ + Ω) ≤ 0 ∧ Real.sin (θ - Ω) ≤ 0 then 0
      else if r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0) then 0
      else
        let c := √(R ^ 2 - r ^ 2)
        let lo := if 0 < Real.sin (θ + Ω)
          then max (-c) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) else -c
        let hi := if 0 < Real.sin (θ - Ω)
          then min c (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) else c
        max (hi - lo) 0 := (rfl)

private lemma cos_add_sin_sub_identity (θ Ω : ℝ) :
    Real.cos (θ + Ω) * Real.sin (θ - Ω) - Real.cos (θ - Ω) * Real.sin (θ + Ω) =
      -Real.sin (2 * Ω) := by
  rw [Real.cos_add, Real.sin_sub, Real.cos_sub, Real.sin_add, Real.sin_two_mul]
  linear_combination -2 * Real.cos Ω * Real.sin Ω * Real.cos_sq_add_sin_sq θ

private lemma empty_of_sin_nonpos {θ r R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hr : 0 ≤ r)
    (hp : Real.sin (θ + Ω) ≤ 0) (hm : Real.sin (θ - Ω) ≤ 0) :
    {s : ℝ | r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
      s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
      s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω)} = ∅ := by
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hrs h1 h2
  have h2Ω : 0 < Real.sin (2 * Ω) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hs0 : s ≠ 0 := by simpa using hrs
    rcases lt_trichotomy s 0 with hsneg | rfl | hspos
    · have hsm_neg : Real.sin (θ - Ω) < 0 :=
        lt_of_le_of_ne hm fun h ↦ by rw [h, mul_zero, zero_mul] at h2; exact lt_irrefl (0 : ℝ) h2
      nlinarith
    · exact hs0 rfl
    · have hsp_neg : Real.sin (θ + Ω) < 0 :=
        lt_of_le_of_ne hp fun h ↦ by rw [h, mul_zero, zero_mul] at h1; exact lt_irrefl (0 : ℝ) h1
      nlinarith
  · have ht1 : 0 ≤ (s * Real.sin (θ + Ω) - r * Real.cos (θ + Ω)) * (-Real.sin (θ - Ω)) :=
      mul_nonneg (sub_pos.mpr h1).le (neg_nonneg.mpr hm)
    have ht2 : 0 ≤ (r * Real.cos (θ - Ω) - s * Real.sin (θ - Ω)) * (-Real.sin (θ + Ω)) :=
      mul_nonneg (sub_pos.mpr h2).le (neg_nonneg.mpr hp)
    have hid : (s * Real.sin (θ + Ω) - r * Real.cos (θ + Ω)) * (-Real.sin (θ - Ω)) +
        (r * Real.cos (θ - Ω) - s * Real.sin (θ - Ω)) * (-Real.sin (θ + Ω)) =
        -r * Real.sin (2 * Ω) := by
      linear_combination r * cos_add_sin_sub_identity θ Ω
    nlinarith [mul_pos hrpos h2Ω]

private lemma active_chord_bounds {θ r R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hr : 0 ≤ r) (hrR : r < R)
    (hnot_sin : ¬(Real.sin (θ + Ω) ≤ 0 ∧ Real.sin (θ - Ω) ≤ 0))
    (hnot_r0 : ¬(r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0))) :
    let c := √(R ^ 2 - r ^ 2)
    let lo := if 0 < Real.sin (θ + Ω)
      then max (-c) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) else -c
    let hi := if 0 < Real.sin (θ - Ω)
      then min c (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) else c
    let S := {s : ℝ | r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
      s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
      s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω)}
    Set.Ioo lo hi ⊆ S ∧ S ⊆ Set.Icc lo hi := by
  intro c lo hi S
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith)
  have hc_sq : c ^ 2 = R ^ 2 - r ^ 2 := Real.sq_sqrt (by nlinarith)
  have h2Ω : 0 < Real.sin (2 * Ω) := Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨fun s ⟨hlo, hhi⟩ ↦ ?_, fun s ⟨hball, _, hp_ineq, hm_ineq⟩ ↦ ?_⟩
  · have hlo_c : -c ≤ lo := by
      dsimp [lo]; split_ifs
      · exact le_max_left _ _
      · exact le_rfl
    have hhi_c : hi ≤ c := by
      dsimp [hi]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hball : r ^ 2 + s ^ 2 ≤ R ^ 2 := by
      have : s ^ 2 < c ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      linarith
    have hp_ineq : r * Real.cos (θ + Ω) < s * Real.sin (θ + Ω) := by
      by_cases hsp : 0 < Real.sin (θ + Ω)
      · have hlo_ge : r * Real.cos (θ + Ω) / Real.sin (θ + Ω) ≤ lo := by
          dsimp [lo]; rw [ite_eq_left hsp]; exact le_max_right _ _
        exact (div_lt_iff₀ hsp).mp (hlo_ge.trans_lt hlo)
      · have hsm : 0 < Real.sin (θ - Ω) := lt_of_not_ge fun h ↦ hnot_sin ⟨not_lt.mp hsp, h⟩
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · have hsp_neg : Real.sin (θ + Ω) < 0 :=
            lt_of_le_of_ne (not_lt.mp hsp) fun h ↦ hnot_r0 ⟨rfl, Or.inl h⟩
          have hhi0 : hi ≤ 0 := by
            dsimp [hi]; rw [ite_eq_left hsm]; exact min_le_of_right_le (by simp)
          rw [zero_mul]; exact mul_pos_of_neg_of_neg (hhi.trans_le hhi0) hsp_neg
        · have hhi_le : hi ≤ r * Real.cos (θ - Ω) / Real.sin (θ - Ω) := by
            dsimp [hi]; rw [ite_eq_left hsm]; exact min_le_right _ _
          have hm_lt : s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω) :=
            (lt_div_iff₀ hsm).mp (hhi.trans_le hhi_le)
          have hid : (s * Real.sin (θ + Ω) - r * Real.cos (θ + Ω)) * Real.sin (θ - Ω) =
              (s * Real.sin (θ - Ω) - r * Real.cos (θ - Ω)) * Real.sin (θ + Ω) +
                r * Real.sin (2 * Ω) := by
            linear_combination -r * cos_add_sin_sub_identity θ Ω
          have hprod : 0 < (s * Real.sin (θ + Ω) - r * Real.cos (θ + Ω)) * Real.sin (θ - Ω) := by
            nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hm_lt.le) (le_of_not_gt hsp),
              mul_pos hrpos h2Ω]
          linarith [pos_of_mul_pos_left hprod hsm.le]
    have hm_ineq : s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω) := by
      by_cases hsm : 0 < Real.sin (θ - Ω)
      · have hhi_le : hi ≤ r * Real.cos (θ - Ω) / Real.sin (θ - Ω) := by
          dsimp [hi]; rw [ite_eq_left hsm]; exact min_le_right _ _
        exact (lt_div_iff₀ hsm).mp (hhi.trans_le hhi_le)
      · have hsp : 0 < Real.sin (θ + Ω) := lt_of_not_ge fun h ↦ hnot_sin ⟨h, not_lt.mp hsm⟩
        rcases eq_or_lt_of_le hr with rfl | hrpos
        · have hsm_neg : Real.sin (θ - Ω) < 0 :=
            lt_of_le_of_ne (not_lt.mp hsm) fun h ↦ hnot_r0 ⟨rfl, Or.inr h⟩
          have hlo0 : 0 ≤ lo := by
            dsimp [lo]; rw [ite_eq_left hsp]; exact le_max_of_le_right (by simp)
          rw [zero_mul]; exact mul_neg_of_pos_of_neg (hlo0.trans_lt hlo) hsm_neg
        · have hlo_ge : r * Real.cos (θ + Ω) / Real.sin (θ + Ω) ≤ lo := by
            dsimp [lo]; rw [ite_eq_left hsp]; exact le_max_right _ _
          have hp_lt : r * Real.cos (θ + Ω) < s * Real.sin (θ + Ω) :=
            (div_lt_iff₀ hsp).mp (hlo_ge.trans_lt hlo)
          have hid : (r * Real.cos (θ - Ω) - s * Real.sin (θ - Ω)) * Real.sin (θ + Ω) =
              (r * Real.cos (θ + Ω) - s * Real.sin (θ + Ω)) * Real.sin (θ - Ω) +
                r * Real.sin (2 * Ω) := by
            linear_combination -r * cos_add_sin_sub_identity θ Ω
          have hprod : 0 < (r * Real.cos (θ - Ω) - s * Real.sin (θ - Ω)) * Real.sin (θ + Ω) := by
            nlinarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hp_lt.le) (le_of_not_gt hsm),
              mul_pos hrpos h2Ω]
          linarith [pos_of_mul_pos_left hprod hsp.le]
    have hrs : (r, s) ≠ (0, 0) := by
      rcases eq_or_lt_of_le hr with rfl | hrpos
      · rintro ⟨_, rfl⟩; simp at hp_ineq
      · exact fun h0 ↦ hrpos.ne' (congrArg Prod.fst h0)
    exact ⟨hball, hrs, hp_ineq, hm_ineq⟩
  · obtain ⟨hs_ge, hs_le⟩ := abs_le_of_sq_le_sq' (by linarith : s ^ 2 ≤ c ^ 2) hc_pos.le
    refine ⟨?_, ?_⟩
    · dsimp [lo]; split_ifs with hsp
      · exact max_le hs_ge ((div_lt_iff₀ hsp).mpr hp_ineq).le
      · exact hs_ge
    · dsimp [hi]; split_ifs with hsm
      · exact le_min hs_le ((lt_div_iff₀ hsm).mpr hm_ineq).le
      · exact hs_le

/-- Exact chord length identity for `lineSegmentLengthInSector θ r R Ω` across all
`(θ, r) ∈ ℝ × [0, ∞)` when `0 < Ω < π / 2` and `0 ≤ R`. -/
theorem lineSegmentLengthInSector_eq_exact {θ r R Ω : ℝ}
    (hΩ0 : 0 < Ω) (hΩ1 : Ω < Real.pi / 2) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    lineSegmentLengthInSector θ r R Ω = exactSectorChordLength θ r R Ω := by
  rw [lineSegmentLengthInSector_def, setOf_param_mem_forwardTargetSector θ r R Ω hΩ0 hΩ1 hR hr,
    exactSectorChordLength_def]
  by_cases hRr : R ≤ r
  · rw [ite_eq_left hRr]
    rcases eq_or_lt_of_le hRr with rfl | hlt
    · have hsub : {s : ℝ | R ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (R, s) ≠ (0, 0) ∧
          s * Real.sin (θ + Ω) > R * Real.cos (θ + Ω) ∧
          s * Real.sin (θ - Ω) < R * Real.cos (θ - Ω)} ⊆ {0} := fun s hs ↦
        Set.mem_singleton_iff.mpr
          (sq_eq_zero_iff.mp (le_antisymm (by linarith [hs.1]) (sq_nonneg s)))
      rw [measureReal_def, measure_mono_null hsub (measure_singleton 0), ENNReal.toReal_zero]
    · have hemp : {s : ℝ | r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
          s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
          s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω)} = ∅ := by
        ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hle; exfalso; nlinarith [sq_nonneg s]
      rw [hemp, measureReal_empty]
  rw [ite_eq_right hRr]
  by_cases hsin : Real.sin (θ + Ω) ≤ 0 ∧ Real.sin (θ - Ω) ≤ 0
  · rw [ite_eq_left hsin, empty_of_sin_nonpos hΩ0 hΩ1 hr hsin.1 hsin.2, measureReal_empty]
  rw [ite_eq_right hsin]
  by_cases hr0 : r = 0 ∧ (Real.sin (θ + Ω) = 0 ∨ Real.sin (θ - Ω) = 0)
  · rw [ite_eq_left hr0]
    have hemp : {s : ℝ | r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
        s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
        s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω)} = ∅ := by
      ext s; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ hp hm
      rcases hr0.2 with hsp0 | hsm0
      · rw [hr0.1, hsp0, zero_mul, mul_zero] at hp; exact lt_irrefl 0 hp
      · rw [hr0.1, hsm0, zero_mul, mul_zero] at hm; exact lt_irrefl 0 hm
    rw [hemp, measureReal_empty]
  rw [ite_eq_right hr0]
  obtain ⟨hsub1, hsub2⟩ := active_chord_bounds hΩ0 hΩ1 hr (not_le.mp hRr) hsin hr0
  dsimp only
  set c := √(R ^ 2 - r ^ 2)
  set lo := if 0 < Real.sin (θ + Ω)
    then max (-c) (r * Real.cos (θ + Ω) / Real.sin (θ + Ω)) else -c
  set hi := if 0 < Real.sin (θ - Ω)
    then min c (r * Real.cos (θ - Ω) / Real.sin (θ - Ω)) else c
  set S := {s : ℝ | r ^ 2 + s ^ 2 ≤ R ^ 2 ∧ (r, s) ≠ (0, 0) ∧
    s * Real.sin (θ + Ω) > r * Real.cos (θ + Ω) ∧
    s * Real.sin (θ - Ω) < r * Real.cos (θ - Ω)}
  have hvol : (volume : Measure ℝ) S = ENNReal.ofReal (hi - lo) := by
    have hIoo : ENNReal.ofReal (hi - lo) = (volume : Measure ℝ) (Set.Ioo lo hi) :=
      Real.volume_Ioo.symm
    exact le_antisymm ((measure_mono hsub2).trans (by rw [Real.volume_Icc]))
      (hIoo.trans_le (measure_mono hsub1))
  rw [measureReal_def, hvol]
  rcases le_total lo hi with hle | hle
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), max_eq_left (sub_nonneg.mpr hle)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hle), ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr hle)]

end ForwardTargetSectorAndExactLength

end Papers.arxiv_2412_00441

end
