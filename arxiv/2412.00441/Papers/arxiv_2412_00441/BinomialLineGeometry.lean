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

public import PaperLib.Geometry.Integral.BuffonNeedle
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Binomial Line Process Radial Density

Formalization of the Binomial Line Process (BLP) street geometry, radial line length density
$\rho(r)$, and isotropic planar line length density $\rho(\sqrt{x^2 + y^2})$ from
`arXiv:2412.00441v1` (Sections 2.1 and 3.2, Lemma 2). For the forward radar sector length
closed form (Theorem 2 / Appendix A) and expected target count (Definition 3), see
`BinomialSectorDefs`, `BinomialSectorCases`, and `BinomialTargetCount`.

## Main declarations

- `blpDomain`, `blpLineMeasure`, `isProbabilityMeasure_blpLineMeasure`, `IsBinomialLineProcess`:
  parameter strip $[0, \pi) \times [-R_g, R_g]$, normalized uniform line probability measure,
  and i.i.d. Binomial Line Process predicate.
- `diskChordLength`, `volume_param_needleOrientedLine_inter_closedBall`,
  `hausdorffMeasure_needleOrientedLine_inter_closedBall`: chord length of an oriented line
  meeting a closed disk of radius $r \ge 0$.
- `blpExpectedDiskLength`, `blp_expected_disk_length`, `blpRadialLineDensity`,
  `blp_radial_line_density_eq_deriv`: expected total BLP line length in a disk of radius $r$
  and its radial derivative $2\pi r\,\rho(r)$ for all $r > 0$ (including one-sided and two-sided
  derivatives at $r = R_g$).
- `blpPlanarDensity`, `continuous_blpPlanarDensity`, `blpPlanarDensity_nonneg`,
  `blpPlanarDensity_eq_inner`, `blpPlanarDensity_eq_outer`: isotropic planar line length density
  and its inner/outer disk evaluations.

## Source correspondence

- `main.tex` (`arXiv:2412.00441v1`):
  - Section 2.1 (`\subsubsection{\ac{BLCP}}`): `blpDomain`, `blpLineMeasure`,
    `isProbabilityMeasure_blpLineMeasure`, `IsBinomialLineProcess`.
  - Section 3.2, Lemma 2 (`\label{le:radial_d}`, `\label{eq:lemm_3}`): `diskChordLength`,
    `volume_param_needleOrientedLine_inter_closedBall`,
    `hausdorffMeasure_needleOrientedLine_inter_closedBall`, `blpExpectedDiskLength`,
    `blp_expected_disk_length`, `blpRadialLineDensity`, `blp_radial_line_density_eq_deriv`,
    `blpPlanarDensity`.
-/

public section

namespace Papers.arxiv_2412_00441

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section BinomialLineProcess

/-- Parameter domain $\mathcal{D}_{\mathrm{B}} = [0, \pi) \times [-R_g, R_g]$ of lines in a
Binomial Line Process generated within a disk of radius $R_g$. -/
noncomputable def blpDomain (R_g : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico 0 Real.pi ×ˢ Set.Icc (-R_g) R_g

/-- Explicit product-set formula for `blpDomain`. -/
lemma blpDomain_def (R_g : ℝ) :
    blpDomain R_g = Set.Ico 0 Real.pi ×ˢ Set.Icc (-R_g) R_g := (rfl)

/-- Membership characterization for `blpDomain`. -/
@[simp, grind =]
theorem mem_blpDomain_iff {R_g : ℝ} {x : ℝ × ℝ} :
    x ∈ blpDomain R_g ↔ (0 ≤ x.1 ∧ x.1 < Real.pi) ∧ (-R_g ≤ x.2 ∧ x.2 ≤ R_g) := by
  simp [blpDomain_def]

/-- `blpDomain R_g` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_blpDomain (R_g : ℝ) : MeasurableSet (blpDomain R_g) :=
  measurableSet_Ico.prod measurableSet_Icc

/-- Normalized uniform probability measure on $\mathcal{D}_{\mathrm{B}} = [0, \pi) \times
[-R_g, R_g]$ for a Binomial Line Process. -/
noncomputable def blpLineMeasure (R_g : ℝ) : Measure (ℝ × ℝ) :=
  (ENNReal.ofReal (1 / (2 * Real.pi * R_g))) • volume.restrict (blpDomain R_g)

/-- Explicit scaled-restriction formula for `blpLineMeasure`. -/
lemma blpLineMeasure_def (R_g : ℝ) :
    blpLineMeasure R_g =
      (ENNReal.ofReal (1 / (2 * Real.pi * R_g))) • volume.restrict (blpDomain R_g) := (rfl)

/-- For $R_g > 0$, `blpLineMeasure R_g` is a probability measure on $\mathbb{R} \times
\mathbb{R}$. -/
theorem isProbabilityMeasure_blpLineMeasure {R_g : ℝ} (hRg : 0 < R_g) :
    IsProbabilityMeasure (blpLineMeasure R_g) := by
  refine ⟨?_⟩
  rw [blpLineMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, blpDomain_def,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, Real.volume_Icc,
    sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul Real.pi_pos.le,
    ← ENNReal.ofReal_mul (by positivity)]
  have hmul : (1 / (2 * Real.pi * R_g)) * (Real.pi * (2 * R_g)) = 1 := by field_simp
  rw [hmul, ENNReal.ofReal_one]

/-- Iterated interval-integral evaluation of `blpLineMeasure R_g` for continuous functions. -/
theorem integral_blpLineMeasure_of_continuous {R_g : ℝ} (hRg : 0 < R_g)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂(blpLineMeasure R_g) =
      (1 / (2 * Real.pi * R_g)) *
        ∫ θ in (0 : ℝ)..Real.pi, ∫ p in (-R_g)..R_g, f (θ, p) := by
  rw [blpLineMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  have hint : Integrable f (volume.restrict (blpDomain R_g)) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl)
  have hint' : Integrable f
      ((volume.restrict (Set.Ico 0 Real.pi)).prod (volume.restrict (Set.Icc (-R_g) R_g))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← blpDomain_def]
  rw [blpDomain_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
    MeasureTheory.integral_prod f hint']
  change ∫ θ in Set.Ico 0 Real.pi, (∫ p in Set.Icc (-R_g) R_g, f (θ, p)) =
    ∫ θ in (0 : ℝ)..Real.pi, ∫ p in (-R_g)..R_g, f (θ, p)
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -R_g ≤ R_g)]
  rw [MeasureTheory.integral_Ico_eq_integral_Ioo, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Predicate asserting that `lines : Fin n_B → Ω₀ → ℝ × ℝ` is a Binomial Line Process of
$n_{\mathrm{B}}$ independent uniform lines in $[0, \pi) \times [-R_g, R_g]$. -/
def IsBinomialLineProcess {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {n_B : ℕ} (lines : Fin n_B → Ω₀ → ℝ × ℝ) (R_g : ℝ) : Prop :=
  ProbabilityTheory.iIndepFun lines P ∧
    ∀ i, ProbabilityTheory.HasLaw (lines i) (blpLineMeasure R_g) P

/-- Unfolding lemma for `IsBinomialLineProcess`. -/
lemma isBinomialLineProcess_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    {n_B : ℕ} (lines : Fin n_B → Ω₀ → ℝ × ℝ) (R_g : ℝ) :
    IsBinomialLineProcess P lines R_g ↔
      ProbabilityTheory.iIndepFun lines P ∧
        ∀ i, ProbabilityTheory.HasLaw (lines i) (blpLineMeasure R_g) P := Iff.rfl

end BinomialLineProcess

section SqrtArcsinIntegrals

private lemma hasDerivAt_sqrtAntideriv {a x : ℝ} (ha : 0 < a) (hx : x ∈ Set.Ioo (-a) a) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * (t * √(a ^ 2 - t ^ 2) + a ^ 2 * Real.arcsin (t / a)))
      (√(a ^ 2 - x ^ 2)) x := by
  have hpos : 0 < a ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(a ^ 2 - t ^ 2)) (-x / √(a ^ 2 - x ^ 2)) x := by
    convert (hsq.const_sub (a ^ 2)).sqrt hpos.ne' using 1; ring
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / a) (1 / a) x := by simpa using hid.div_const a
  have harc : HasDerivAt (fun t : ℝ ↦ Real.arcsin (t / a)) (1 / √(a ^ 2 - x ^ 2)) x := by
    have h1 : x / a ≠ -1 := by rw [ne_eq, div_eq_iff ha.ne']; linarith [hx.1]
    have h2 : x / a ≠ 1 := by rw [ne_eq, div_eq_iff ha.ne']; linarith [hx.2]
    have hs : √(1 - (x / a) ^ 2) = √(a ^ 2 - x ^ 2) / a := by
      rw [show 1 - (x / a) ^ 2 = (a ^ 2 - x ^ 2) / a ^ 2 by field_simp,
        Real.sqrt_div hpos.le, Real.sqrt_sq ha.le]
    refine ((Real.hasDerivAt_arcsin h1 h2).comp x hdiv).congr_deriv ?_
    rw [hs]; field_simp
  refine (((hid.mul hsqrt).add (harc.const_mul (a ^ 2))).const_mul (1 / 2)).congr_deriv ?_
  have hmul_sq : √(a ^ 2 - x ^ 2) * √(a ^ 2 - x ^ 2) = a ^ 2 - x ^ 2 := Real.mul_self_sqrt hpos.le
  field_simp; nlinarith

/-- Closed-form interval integral $\int_u^v \sqrt{a^2 - x^2}\,dx$ for $u, v \in [-a, a]$. -/
lemma integral_sqrt_sq_sub {a u v : ℝ} (ha : 0 ≤ a)
    (hu : u ∈ Set.Icc (-a) a) (hv : v ∈ Set.Icc (-a) a) :
    ∫ x in u..v, √(a ^ 2 - x ^ 2) =
      (1 / 2) * (v * √(a ^ 2 - v ^ 2) + a ^ 2 * Real.arcsin (v / a)) -
        (1 / 2) * (u * √(a ^ 2 - u ^ 2) + a ^ 2 * Real.arcsin (u / a)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : u = 0 := by linarith [hu.1, hu.2]
    obtain rfl : v = 0 := by linarith [hv.1, hv.2]
    simp
  · let F : ℝ → ℝ := fun t ↦ (1 / 2) * (t * √(a ^ 2 - t ^ 2) + a ^ 2 * Real.arcsin (t / a))
    have hcont : Continuous F := by fun_prop
    have hint : IntervalIntegrable (fun x : ℝ ↦ √(a ^ 2 - x ^ 2)) volume u v :=
      (by fun_prop : Continuous fun x : ℝ ↦ √(a ^ 2 - x ^ 2)).intervalIntegrable u v
    rcases le_total u v with huv | hvu
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv hcont.continuousOn
        (fun x hx ↦ hasDerivAt_sqrtAntideriv ha_pos ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩) hint
    · rw [intervalIntegral.integral_symm,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvu hcont.continuousOn
          (fun x hx ↦ hasDerivAt_sqrtAntideriv ha_pos ⟨hv.1.trans_lt hx.1, hx.2.trans_le hu.2⟩)
          hint.symm,
        neg_sub]

/-- Symmetric interval integral $\int_{-b}^b \sqrt{a^2 - x^2}\,dx$ for $0 \le b \le a$. -/
lemma integral_sqrt_sq_sub_symm {a b : ℝ} (ha : 0 ≤ a) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    ∫ x in (-b)..b, √(a ^ 2 - x ^ 2) =
      b * √(a ^ 2 - b ^ 2) + a ^ 2 * Real.arcsin (b / a) := by
  rw [integral_sqrt_sq_sub ha ⟨neg_le_neg hba, by linarith⟩ ⟨by linarith, hba⟩,
    neg_sq, neg_div, Real.arcsin_neg]
  ring

end SqrtArcsinIntegrals

section RadialLineDensity

/-- Chord length $2\sqrt{r^2 - p^2}$ (for $|p| \le r$) of a planar line at signed distance $p$
from the origin inside the closed disk $\overline{B}(0, r)$. -/
noncomputable def diskChordLength (p r : ℝ) : ℝ :=
  if |p| ≤ r then 2 * √(r ^ 2 - p ^ 2) else 0

/-- Unfolding formula for `diskChordLength`. -/
lemma diskChordLength_def (p r : ℝ) :
    diskChordLength p r = if |p| ≤ r then 2 * √(r ^ 2 - p ^ 2) else 0 := (rfl)

/-- For $r \ge 0$, `diskChordLength p r` agrees everywhere with $2\sqrt{r^2 - p^2}$. -/
theorem diskChordLength_eq_two_mul_sqrt_of_nonneg {p r : ℝ} (hr : 0 ≤ r) :
    diskChordLength p r = 2 * √(r ^ 2 - p ^ 2) := by
  rw [diskChordLength_def]
  split_ifs with h
  · rfl
  · have hsq : r ^ 2 < p ^ 2 := by rw [← sq_abs p]; exact sq_lt_sq' (by linarith) (lt_of_not_ge h)
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), mul_zero]

private lemma norm_sq_needleOrientedLine_param (θ p s : ℝ) :
    ‖(needleOrientedLine θ p).param s‖ ^ 2 = p ^ 2 + s ^ 2 := by
  rw [OrientedLine.param_apply, orthBase_needleOrientedLine, dir_needleOrientedLine,
    ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have hu : ⟪polarUnitVec θ, polarUnitVec θ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_polarUnitVec, one_pow]
  have hv : ⟪polarOrthVec θ, polarOrthVec θ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_polarOrthVec, one_pow]
  have huv : ⟪polarOrthVec θ, polarUnitVec θ⟫ = 0 := inner_polarOrthVec_polarUnitVec θ
  have hvu : ⟪polarUnitVec θ, polarOrthVec θ⟫ = 0 := by rw [real_inner_comm, huv]
  rw [hu, hv, huv, hvu]
  simp only [starRingEnd_apply, star_trivial]; ring

private lemma setOf_param_needleOrientedLine_mem_closedBall (θ p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    {s : ℝ | (needleOrientedLine θ p).param s ∈ Metric.closedBall 0 r} =
      if |p| ≤ r then Set.Icc (-√(r ^ 2 - p ^ 2)) (√(r ^ 2 - p ^ 2)) else ∅ := by
  ext s
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  rw [← sq_le_sq₀ (norm_nonneg _) hr, norm_sq_needleOrientedLine_param]
  split_ifs with h
  · have hsub : 0 ≤ r ^ 2 - p ^ 2 := by
      have hp : p ^ 2 ≤ r ^ 2 := by rw [← sq_abs p]; exact sq_le_sq' (by linarith [abs_nonneg p]) h
      linarith
    rw [Set.mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg s) (Real.sqrt_nonneg _), sq_abs,
      Real.sq_sqrt hsub]
    exact ⟨fun hs ↦ by linarith, fun hs ↦ by linarith⟩
  · simp only [Set.mem_empty_iff_false, iff_false, not_le]
    have hsq : r ^ 2 < p ^ 2 := by rw [← sq_abs p]; exact sq_lt_sq' (by linarith) (lt_of_not_ge h)
    nlinarith [sq_nonneg s]

/-- The 1D Lebesgue measure of the parameter slice of `needleOrientedLine θ p` inside the closed
disk $\overline{B}(0, r)$ ($r \ge 0$) equals `diskChordLength p r`. -/
theorem volume_param_needleOrientedLine_inter_closedBall (θ p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real {s : ℝ | (needleOrientedLine θ p).param s ∈ Metric.closedBall 0 r} =
      diskChordLength p r := by
  rw [setOf_param_needleOrientedLine_mem_closedBall θ p hr, diskChordLength_def]
  split_ifs with h
  · rw [Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (r ^ 2 - p ^ 2)])]; ring
  · simp

/-- The 1D Hausdorff measure of the intersection of `needleOrientedLine θ p` with the closed
disk $\overline{B}(0, r)$ ($r \ge 0$) equals `diskChordLength p r`. -/
theorem hausdorffMeasure_needleOrientedLine_inter_closedBall (θ p : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (μH[1] ((needleOrientedLine θ p).carrier ∩ Metric.closedBall 0 r)).toReal =
      diskChordLength p r := by
  let ℓ := needleOrientedLine θ p
  have hiso : Isometry ℓ.param := Isometry.of_dist_eq fun s₁ s₂ ↦ by
    rw [dist_eq_norm, OrientedLine.param_apply, OrientedLine.param_apply, add_sub_add_left_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs, ℓ.norm_dir, mul_one, Real.dist_eq]
  have himg : ℓ.carrier ∩ Metric.closedBall 0 r =
      ℓ.param '' {s : ℝ | ℓ.param s ∈ Metric.closedBall 0 r} := by
    ext x
    simp only [OrientedLine.carrier_def, Set.mem_inter_iff, Set.mem_range, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨s, hs⟩, hx⟩ ↦ ⟨s, hs ▸ hx, hs⟩, fun ⟨s, hx, hs⟩ ↦ ⟨⟨s, hs⟩, hs ▸ hx⟩⟩
  rw [himg, hiso.hausdorffMeasure_image (Or.inl zero_le_one), MeasureTheory.hausdorffMeasure_real,
    ← measureReal_def, volume_param_needleOrientedLine_inter_closedBall θ p hr]

/-- Expected total length of the $n_{\mathrm{B}}$ lines of a BLP inside a disk of radius $r$. -/
noncomputable def blpExpectedDiskLength (n_B : ℕ) (R_g r : ℝ) : ℝ :=
  if r ≤ R_g then (n_B : ℝ) / (2 * R_g) * Real.pi * r ^ 2
  else ((n_B : ℝ) / R_g) * ∫ p in (-R_g)..R_g, √(r ^ 2 - p ^ 2)

/-- Unfolding formula for `blpExpectedDiskLength`. -/
lemma blpExpectedDiskLength_def (n_B : ℕ) (R_g r : ℝ) :
    blpExpectedDiskLength n_B R_g r =
      if r ≤ R_g then (n_B : ℝ) / (2 * R_g) * Real.pi * r ^ 2
      else ((n_B : ℝ) / R_g) * ∫ p in (-R_g)..R_g, √(r ^ 2 - p ^ 2) := (rfl)

/-- Closed-form evaluation of `blpExpectedDiskLength n_B R_g r` for $r \ge R_g > 0$. -/
theorem blpExpectedDiskLength_eq_of_ge {n_B : ℕ} {R_g r : ℝ} (hRg : 0 < R_g) (hr : R_g ≤ r) :
    blpExpectedDiskLength n_B R_g r =
      ((n_B : ℝ) / R_g) * (R_g * √(r ^ 2 - R_g ^ 2) + r ^ 2 * Real.arcsin (R_g / r)) := by
  rw [blpExpectedDiskLength_def]
  split_ifs with hle
  · obtain rfl := le_antisymm hle hr
    rw [sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hRg.ne', Real.arcsin_one]; ring
  · rw [integral_sqrt_sq_sub_symm (hRg.le.trans hr) hRg.le hr]

/-- Expectation identity for the total chord length of a Binomial Line Process inside
$\overline{B}(0, r)$ ($r \ge 0$). -/
theorem blp_expected_disk_length {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {n_B : ℕ} {lines : Fin n_B → Ω₀ → ℝ × ℝ} {R_g r : ℝ} (hRg : 0 < R_g) (hr : 0 ≤ r)
    (hblp : IsBinomialLineProcess P lines R_g) :
    ∫ ω, (∑ i : Fin n_B, diskChordLength (lines i ω).2 r) ∂P =
      blpExpectedDiskLength n_B R_g r := by
  have hcont : Continuous (fun x : ℝ × ℝ ↦ diskChordLength x.2 r) := by
    simp_rw [diskChordLength_eq_two_mul_sqrt_of_nonneg hr]; fun_prop
  have hprob : IsProbabilityMeasure (blpLineMeasure R_g) := isProbabilityMeasure_blpLineMeasure hRg
  have hint_law : Integrable (fun x : ℝ × ℝ ↦ diskChordLength x.2 r) (blpLineMeasure R_g) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (2 * r)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [diskChordLength_eq_two_mul_sqrt_of_nonneg hr, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg zero_le_two, abs_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    calc √(r ^ 2 - x.2 ^ 2) ≤ √(r ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
      _ = r := Real.sqrt_sq hr
  have hint_i : ∀ i : Fin n_B, Integrable (fun ω : Ω₀ ↦ diskChordLength (lines i ω).2 r) P :=
    fun i ↦ (hblp.2 i).integrable_comp hint_law
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
  have hterm : ∀ i : Fin n_B, (∫ ω, diskChordLength (lines i ω).2 r ∂P) =
      (1 / (2 * R_g)) * ∫ p in (-R_g)..R_g, diskChordLength p r := fun i ↦ by
    change ∫ ω, (fun x : ℝ × ℝ ↦ diskChordLength x.2 r) (lines i ω) ∂P = _
    have heq : ∫ ω, diskChordLength (lines i ω).2 r ∂P =
        ∫ x, diskChordLength x.2 r ∂(blpLineMeasure R_g) :=
      (hblp.2 i).integral_comp hcont.aestronglyMeasurable
    rw [heq, integral_blpLineMeasure_of_continuous hRg hcont]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    diskChordLength_eq_two_mul_sqrt_of_nonneg hr, intervalIntegral.integral_const_mul]
  rw [blpExpectedDiskLength_def]
  split_ifs with hrRg
  · have hint_iv : ∀ u v : ℝ, IntervalIntegrable (fun p : ℝ ↦ √(r ^ 2 - p ^ 2)) volume u v :=
      fun u v ↦ (by fun_prop : Continuous fun p : ℝ ↦ √(r ^ 2 - p ^ 2)).intervalIntegrable u v
    have hsplit : ∫ p in (-R_g)..R_g, √(r ^ 2 - p ^ 2) =
        (∫ p in (-R_g)..(-r), √(r ^ 2 - p ^ 2)) +
          ((∫ p in (-r)..r, √(r ^ 2 - p ^ 2)) + (∫ p in r..R_g, √(r ^ 2 - p ^ 2))) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_iv (-R_g) (-r))
          (hint_iv (-r) R_g),
        ← intervalIntegral.integral_add_adjacent_intervals (hint_iv (-r) r) (hint_iv r R_g)]
    have hleft : ∫ p in (-R_g)..(-r), √(r ^ 2 - p ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le (neg_le_neg hrRg)]
      exact setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦
        Real.sqrt_eq_zero_of_nonpos (by nlinarith [hp.2])
    have hright : ∫ p in r..R_g, √(r ^ 2 - p ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le hrRg]
      exact setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦
        Real.sqrt_eq_zero_of_nonpos (by nlinarith [hp.1.le])
    have hmid : ∫ p in (-r)..r, √(r ^ 2 - p ^ 2) = Real.pi * r ^ 2 / 2 := by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp
      · rw [integral_sqrt_sq_sub_symm hr hr le_rfl, sub_self, Real.sqrt_zero, mul_zero, zero_add,
          div_self hr_pos.ne', Real.arcsin_one]; ring
    rw [hsplit, hleft, hright, hmid]; ring
  · ring

/-- Radial line length density $\rho(r)$ of a Binomial Line Process of $n_{\mathrm{B}}$ lines in
a disk of radius $R_g$: constant $\frac{n_{\mathrm{B}}}{2R_g}$ for $r \le R_g$ and
$\frac{n_{\mathrm{B}}}{\pi R_g}\arcsin(R_g / r)$ for $r > R_g$. -/
noncomputable def blpRadialLineDensity (n_B : ℕ) (R_g r : ℝ) : ℝ :=
  if r ≤ R_g then (n_B : ℝ) / (2 * R_g)
  else (n_B : ℝ) / (Real.pi * R_g) * Real.arcsin (R_g / r)

/-- Unfolding formula for `blpRadialLineDensity`. -/
lemma blpRadialLineDensity_def (n_B : ℕ) (R_g r : ℝ) :
    blpRadialLineDensity n_B R_g r =
      if r ≤ R_g then (n_B : ℝ) / (2 * R_g)
      else (n_B : ℝ) / (Real.pi * R_g) * Real.arcsin (R_g / r) := (rfl)

/-- For $r \le R_g$, `blpRadialLineDensity n_B R_g r` equals $\frac{n_{\mathrm{B}}}{2R_g}$. -/
theorem blpRadialLineDensity_eq_of_le {n_B : ℕ} {R_g r : ℝ} (hr : r ≤ R_g) :
    blpRadialLineDensity n_B R_g r = (n_B : ℝ) / (2 * R_g) := by
  rw [blpRadialLineDensity_def, ite_eq_left hr]

/-- For $r \ge R_g > 0$, `blpRadialLineDensity n_B R_g r` equals
$\frac{n_{\mathrm{B}}}{\pi R_g}\arcsin(R_g / r)$. -/
theorem blpRadialLineDensity_eq_of_ge {n_B : ℕ} {R_g r : ℝ} (hRg : 0 < R_g) (hr : R_g ≤ r) :
    blpRadialLineDensity n_B R_g r =
      (n_B : ℝ) / (Real.pi * R_g) * Real.arcsin (R_g / r) := by
  rw [blpRadialLineDensity_def]
  split_ifs with hle
  · obtain rfl := le_antisymm hle hr
    rw [div_self hRg.ne', Real.arcsin_one]; field_simp
  · rfl

/-- For $R_g > 0$, `blpRadialLineDensity n_B R_g` is continuous on $\mathbb{R}$. -/
theorem continuous_blpRadialLineDensity {n_B : ℕ} {R_g : ℝ} (hRg : 0 < R_g) :
    Continuous (blpRadialLineDensity n_B R_g) := by
  rw [← continuousOn_univ]
  refine (ContinuousOn.if ?_ continuousOn_const ?_).congr fun r _ ↦
    (blpRadialLineDensity_def n_B R_g r).symm
  · intro r hr
    have hfr : r ∈ frontier (Set.Iic R_g) := hr.2
    rw [frontier_Iic, Set.mem_singleton_iff] at hfr
    rw [hfr, div_self hRg.ne', Real.arcsin_one]; field_simp
  · refine ContinuousOn.mul continuousOn_const (Real.continuous_arcsin.comp_continuousOn ?_)
    refine continuousOn_const.div continuousOn_id fun r hr ↦ ?_
    have hset : {a : ℝ | ¬a ≤ R_g} = Set.Ioi R_g := by ext a; simp
    have hcl : r ∈ closure (Set.Ioi R_g) := hset ▸ hr.2
    rw [closure_Ioi] at hcl
    exact (hRg.trans_le hcl).ne'

/-- Left derivative of `blpExpectedDiskLength n_B R_g` at $r = R_g$. -/
theorem hasDerivWithinAt_blpExpectedDiskLength_Iic (n_B : ℕ) {R_g : ℝ} (_hRg : 0 < R_g) :
    HasDerivWithinAt (blpExpectedDiskLength n_B R_g)
      (2 * Real.pi * R_g * blpRadialLineDensity n_B R_g R_g) (Set.Iic R_g) R_g := by
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * R_g) R_g := by
    simpa using hasDerivAt_pow 2 R_g
  have hd : HasDerivAt (fun r : ℝ ↦ (n_B : ℝ) / (2 * R_g) * Real.pi * r ^ 2)
      (2 * Real.pi * R_g * blpRadialLineDensity n_B R_g R_g) R_g := by
    convert hsq.const_mul ((n_B : ℝ) / (2 * R_g) * Real.pi) using 1
    rw [blpRadialLineDensity_eq_of_le le_rfl]; ring
  refine hd.hasDerivWithinAt.congr (fun r hr ↦ ?_) ?_
  · rw [blpExpectedDiskLength_def, ite_eq_left (Set.mem_Iic.mp hr)]
  · rw [blpExpectedDiskLength_def, ite_eq_left le_rfl]

private lemma tendsto_trig_ratio_right :
    Filter.Tendsto (fun θ : ℝ ↦ (Real.sin θ * Real.cos θ - θ) / (1 - Real.cos θ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hmem : Set.Ioo (0 : ℝ) (Real.pi / 4) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun θ : ℝ ↦ -(2 * Real.pi ^ 2 / 3 * θ))
    (h := fun _ : ℝ ↦ (0 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
  · exact (((continuous_const.mul continuous_id).neg.tendsto' 0 0 (by simp))).mono_left
      nhdsWithin_le_nhds
  · filter_upwards [hmem] with θ ⟨hθ0, hθpi⟩
    have hsin_gt := Real.sin_gt_sub_cube (by linarith : 0 < 2 * θ)
    rw [Real.sin_two_mul] at hsin_gt
    have hjor := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have h1cos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have hsq_half := Real.sin_sq_eq_half_sub (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hsq_half
      linarith
    have hden_le : 2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
      rw [h1cos]
      have h0 : 0 ≤ 2 / Real.pi * (θ / 2) := by positivity
      have hsq : (2 / Real.pi * (θ / 2)) ^ 2 ≤ Real.sin (θ / 2) ^ 2 :=
        sq_le_sq' (by linarith) hjor
      calc 2 / Real.pi ^ 2 * θ ^ 2
          = 2 * (2 / Real.pi * (θ / 2)) ^ 2 := by ring
        _ ≤ 2 * Real.sin (θ / 2) ^ 2 := by gcongr
    have hden_pos : 0 < 1 - Real.cos θ := lt_of_lt_of_le (by positivity) hden_le
    rw [le_div_iff₀ hden_pos]
    have hnonneg : 0 ≤ 2 * Real.pi ^ 2 / 3 * θ := by positivity
    have hθ3 : 0 < θ ^ 3 := pow_pos hθ0 3
    calc -(2 * Real.pi ^ 2 / 3 * θ) * (1 - Real.cos θ)
        ≤ -(2 * Real.pi ^ 2 / 3 * θ) * (2 / Real.pi ^ 2 * θ ^ 2) := by nlinarith
      _ = -(4 / 3 * θ ^ 3) := by field_simp; ring
      _ ≤ Real.sin θ * Real.cos θ - θ := by linarith
  · filter_upwards [hmem] with θ ⟨hθ0, hθpi⟩
    have hsin_lt : Real.sin θ < θ := Real.sin_lt hθ0
    have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith)
    have hcos_lt : Real.cos θ < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, by linarith⟩ hθ0
    have hden_pos : 0 < 1 - Real.cos θ := sub_pos.mpr hcos_lt
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hden_pos.le

/-- Right derivative of `blpExpectedDiskLength n_B R_g` at $r = R_g$. -/
theorem hasDerivWithinAt_blpExpectedDiskLength_Ici (n_B : ℕ) {R_g : ℝ} (hRg : 0 < R_g) :
    HasDerivWithinAt (blpExpectedDiskLength n_B R_g)
      (2 * Real.pi * R_g * blpRadialLineDensity n_B R_g R_g) (Set.Ici R_g) R_g := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
    Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl)]
  have heq : (fun r : ℝ ↦ slope (blpExpectedDiskLength n_B R_g) R_g r)
      =ᶠ[nhdsWithin R_g (Set.Ioi R_g)]
      fun r : ℝ ↦ ((n_B : ℝ) / R_g) * ((R_g / (R_g / r)) *
        ((Real.sin (Real.arccos (R_g / r)) * Real.cos (Real.arccos (R_g / r)) -
            Real.arccos (R_g / r)) / (1 - Real.cos (Real.arccos (R_g / r))) +
          (Real.pi / 2) * (1 + Real.cos (Real.arccos (R_g / r))))) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr_gt : R_g < r)
    have hr_pos : 0 < r := hRg.trans hr_gt
    rw [slope_def_field, blpExpectedDiskLength_eq_of_ge hRg hr_gt.le,
      blpExpectedDiskLength_eq_of_ge hRg le_rfl]
    set u : ℝ := R_g / r
    have hu0 : 0 < u := div_pos hRg hr_pos
    have hu1 : u < 1 := (div_lt_one hr_pos).mpr hr_gt
    set θ : ℝ := Real.arccos u
    have hcos : Real.cos θ = u := Real.cos_arccos (by linarith) hu1.le
    have hsqrt_r : √(r ^ 2 - R_g ^ 2) = r * Real.sin θ := by
      have hsub : r ^ 2 - R_g ^ 2 = r ^ 2 * (1 - u ^ 2) := by dsimp [u]; field_simp
      rw [hsub, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr_pos.le, Real.sin_arccos u]
    have hsub_ne : 1 - Real.cos θ ≠ 0 := by linarith
    have hr_sub_ne : r - R_g ≠ 0 := sub_ne_zero.mpr hr_gt.ne'
    have hu_ne : u ≠ 0 := hu0.ne'
    have hR_eq : R_g = r * u := by dsimp [u]; field_simp
    rw [sub_self, Real.sqrt_zero, mul_zero, zero_add, div_self hRg.ne', Real.arcsin_one,
      Real.arcsin_eq_pi_div_two_sub_arccos u, hsqrt_r, hR_eq]
    field_simp; rw [hcos]; ring
  rw [Filter.tendsto_congr' heq]
  have hθ_tend : Filter.Tendsto (fun r : ℝ ↦ Real.arccos (R_g / r))
      (nhdsWithin R_g (Set.Ioi R_g)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun r : ℝ ↦ Real.arccos (R_g / r)) R_g :=
        Real.continuous_arccos.continuousAt.comp (continuousAt_const.div continuousAt_id hRg.ne')
      simpa [div_self hRg.ne', Real.arccos_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : R_g < r)
      exact Real.arccos_pos.mpr ((div_lt_one (hRg.trans hr)).mpr hr)
  have hu_tend : Filter.Tendsto (fun r : ℝ ↦ R_g / r) (nhdsWithin R_g (Set.Ioi R_g)) (nhds 1) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ R_g / r) R_g :=
      continuousAt_const.div continuousAt_id hRg.ne'
    simpa [div_self hRg.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hcos_tend : Filter.Tendsto (fun r : ℝ ↦ Real.cos (Real.arccos (R_g / r)))
      (nhdsWithin R_g (Set.Ioi R_g)) (nhds 1) := by
    have hc := (Real.continuous_cos.tendsto 0).comp (hθ_tend.mono_right nhdsWithin_le_nhds)
    rw [Real.cos_zero] at hc
    exact hc
  have heq_lim : ((n_B : ℝ) / R_g) * ((R_g / 1) * (0 + (Real.pi / 2) * (1 + 1))) =
      2 * Real.pi * R_g * blpRadialLineDensity n_B R_g R_g := by
    rw [blpRadialLineDensity_eq_of_le le_rfl]; field_simp; ring
  rw [← heq_lim]
  exact (tendsto_const_nhds (x := (n_B : ℝ) / R_g)).mul
    (((tendsto_const_nhds (x := R_g)).div hu_tend one_ne_zero).mul
      ((tendsto_trig_ratio_right.comp hθ_tend).add
        ((tendsto_const_nhds (x := Real.pi / 2)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add hcos_tend))))

/-- Radial line length density of BLP: for $R_g > 0$ and all $r > 0$ (including $r = R_g$), the
expected line length in $\overline{B}(0, r)$ has derivative $2\pi r\,\rho(r)$ at $r$. -/
theorem blp_radial_line_density_eq_deriv (n_B : ℕ) {R_g r : ℝ} (hRg : 0 < R_g) (hr : 0 < r) :
    HasDerivAt (blpExpectedDiskLength n_B R_g)
      (2 * Real.pi * r * blpRadialLineDensity n_B R_g r) r := by
  rcases lt_trichotomy r R_g with hlt | rfl | hgt
  · have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hd : HasDerivAt (fun t : ℝ ↦ (n_B : ℝ) / (2 * R_g) * Real.pi * t ^ 2)
        (2 * Real.pi * r * blpRadialLineDensity n_B R_g r) r := by
      convert hsq.const_mul ((n_B : ℝ) / (2 * R_g) * Real.pi) using 1
      rw [blpRadialLineDensity_eq_of_le hlt.le]; ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t (ht : t < R_g)
    rw [blpExpectedDiskLength_def, ite_eq_left ht.le]
  · exact ((hasDerivWithinAt_blpExpectedDiskLength_Iic n_B hRg).union
      (hasDerivWithinAt_blpExpectedDiskLength_Ici n_B hRg)).hasDerivAt
      (by rw [Set.Iic_union_Ici]; exact Filter.univ_mem)
  · have hpos_sq : 0 < r ^ 2 - R_g ^ 2 := by nlinarith
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hsqrt : HasDerivAt (fun t : ℝ ↦ √(t ^ 2 - R_g ^ 2))
        ((2 * r) / (2 * √(r ^ 2 - R_g ^ 2))) r :=
      (hsq.sub_const (R_g ^ 2)).sqrt hpos_sq.ne'
    have harc_ne1 : R_g / r ≠ -1 := by rw [ne_eq, div_eq_iff hr.ne']; linarith
    have harc_ne2 : R_g / r ≠ 1 := by rw [ne_eq, div_eq_iff hr.ne']; linarith
    have hdiv : HasDerivAt (fun t : ℝ ↦ R_g / t) (-R_g / r ^ 2) r :=
      ((hasDerivAt_inv hr.ne').const_mul R_g).congr_deriv (by ring)
    have harc : HasDerivAt (fun t : ℝ ↦ Real.arcsin (R_g / t))
        ((1 / √(1 - (R_g / r) ^ 2)) * (-R_g / r ^ 2)) r :=
      (Real.hasDerivAt_arcsin harc_ne1 harc_ne2).comp r hdiv
    have hg : HasDerivAt
        (fun t : ℝ ↦ ((n_B : ℝ) / R_g) *
          (R_g * √(t ^ 2 - R_g ^ 2) + t ^ 2 * Real.arcsin (R_g / t)))
        (2 * Real.pi * r * blpRadialLineDensity n_B R_g r) r := by
      convert ((hsqrt.const_mul R_g).add (hsq.mul harc)).const_mul ((n_B : ℝ) / R_g) using 1
      rw [blpRadialLineDensity_eq_of_ge hRg hgt.le]
      have hsqrt_div : √(1 - (R_g / r) ^ 2) = √(r ^ 2 - R_g ^ 2) / r := by
        rw [show 1 - (R_g / r) ^ 2 = (r ^ 2 - R_g ^ 2) / r ^ 2 by field_simp,
          Real.sqrt_div hpos_sq.le, Real.sqrt_sq hr.le]
      rw [hsqrt_div]
      have hsq_ne : √(r ^ 2 - R_g ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos_sq
      field_simp; ring
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with t (ht : R_g < t)
    exact blpExpectedDiskLength_eq_of_ge hRg ht.le

end RadialLineDensity

section PlanarDensity

/-- Isotropic 2D line length density $\rho(\sqrt{x^2 + y^2})$ at $(x, y) \in \mathbb{R}^2$
for a Binomial Line Process of $n_{\mathrm{B}}$ lines in a disk of radius $R_g$. -/
noncomputable def blpPlanarDensity (n_B : ℕ) (R_g x y : ℝ) : ℝ :=
  blpRadialLineDensity n_B R_g √(x ^ 2 + y ^ 2)

/-- Unfolding formula for `blpPlanarDensity`. -/
lemma blpPlanarDensity_def (n_B : ℕ) (R_g x y : ℝ) :
    blpPlanarDensity n_B R_g x y = blpRadialLineDensity n_B R_g √(x ^ 2 + y ^ 2) := (rfl)

/-- For $R_g > 0$, `blpPlanarDensity n_B R_g` is non-negative on $\mathbb{R}^2$. -/
theorem blpPlanarDensity_nonneg (n_B : ℕ) {R_g : ℝ} (hRg : 0 < R_g) (x y : ℝ) :
    0 ≤ blpPlanarDensity n_B R_g x y := by
  rw [blpPlanarDensity_def, blpRadialLineDensity_def]
  split_ifs with h
  · positivity
  · exact mul_nonneg (by positivity) (Real.arcsin_nonneg.mpr (by positivity))

/-- For $R_g > 0$, `blpPlanarDensity n_B R_g` is continuous on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_blpPlanarDensity {n_B : ℕ} {R_g : ℝ} (hRg : 0 < R_g) :
    Continuous (fun p : ℝ × ℝ ↦ blpPlanarDensity n_B R_g p.1 p.2) :=
  (continuous_blpRadialLineDensity hRg).comp (by fun_prop)

/-- Inside the generating disk ($x^2 + y^2 \le R_g^2$, $R_g \ge 0$), `blpPlanarDensity` equals
the constant $\frac{n_{\mathrm{B}}}{2R_g}$. -/
theorem blpPlanarDensity_eq_inner {n_B : ℕ} {R_g x y : ℝ} (hRg : 0 ≤ R_g)
    (h : x ^ 2 + y ^ 2 ≤ R_g ^ 2) :
    blpPlanarDensity n_B R_g x y = (n_B : ℝ) / (2 * R_g) :=
  blpRadialLineDensity_eq_of_le (Real.sqrt_le_iff.mpr ⟨hRg, h⟩)

/-- Outside (or on the boundary of) the generating disk ($R_g^2 \le x^2 + y^2$, $R_g > 0$),
`blpPlanarDensity` equals $\frac{n_{\mathrm{B}}}{\pi R_g}\arcsin\!\left(\frac{R_g}{\sqrt{x^2 +
y^2}}\right)$. -/
theorem blpPlanarDensity_eq_outer {n_B : ℕ} {R_g x y : ℝ} (hRg : 0 < R_g)
    (h : R_g ^ 2 ≤ x ^ 2 + y ^ 2) :
    blpPlanarDensity n_B R_g x y =
      (n_B : ℝ) / (Real.pi * R_g) * Real.arcsin (R_g / √(x ^ 2 + y ^ 2)) :=
  blpRadialLineDensity_eq_of_ge hRg (Real.le_sqrt_of_sq_le h)

end PlanarDensity

end Papers.arxiv_2412_00441

end
