module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Macgregor, He Sun, "Spectral Toolkit
   of Algorithms for Graphs: Technical Report (2)", arXiv:2407.07096,
   https://arxiv.org/abs/2407.07096. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.NearNeighbor.PStable
public import CslibFrontier.Probability.LocalitySensitiveHash.PStable
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Locality Sensitive Hashing and Probability Boosting (`arXiv:2407.07096`, §§2, 7)

This module formalizes Section 2 and the bucket-width
remark in Section 7 of Peter Macgregor and He Sun,
*Spectral Toolkit of Algorithms for Graphs: Technical Report (2)* (`arXiv:2407.07096`), building
directly on `CslibFrontier.Probability.LocalitySensitiveHash.PStable`,
`CslibFrontier.DataStructure.NearNeighbor.PStable`, and
`TauCeti.Analysis.SpecialFunctions.Erf.Basic`.

## Main definitions

* `halfNormalPDF`: the density `f` of `|Z|` for `Z ~ N(0, 1)` (`main.tex:385`).
* `stagLSHHash`, `stagLSHMeasure`, `stagCollisionProb`: the width-`4` Euclidean LSH family
  `h_{a, b}(x) = ⌊(⟨x, a⟩ + b) / 4⌋` (`main.tex:355, 379, 383`).
* `stagLSHClosedForm`: the explicit `erf`/exponential formula for `p(c)` (`main.tex:388`).
* `stagAndCollisionProb`, `stagE2LSHCollisionProb`: `K`-fold AND and `(K, L)`-fold AND-OR
  (`E2LSH`) collision probabilities (`main.tex:415, 419`).

## Main results

* `gaussianReal_map_abs_eq_withDensity_halfNormalPDF`: `|Z|` for `Z ~ N(0, 1)` has density
  `halfNormalPDF` (`main.tex:385`).
* `stagCollisionProb_eq_integral`, `measureCollisionProb_stagLSHHash_eq_integral`: exact integral
  formula `p(c) = ∫ t in 0..4, (1 / c) * f(t / c) * (1 - t / 4)` (`main.tex:383`).
* `p2StableProb_eq_erf_sub`: general bucket-width `w > 0` closed form in terms of `erf`
  (`main.tex:1073-1075`).
* `stagCollisionProb_eq_closedForm`, `measureCollisionProb_stagLSHHash_eq_closedForm`: exact
  closed-form evaluation `p(c) = stagLSHClosedForm c` (`main.tex:388`).
* `isLocalitySensitive_stagLSH`: strict monotonicity and `(r, c * r, p(r), p(c * r))`-locality
  sensitivity for all `r > 0` and `c > 1` (`main.tex:325-335`).
* `stagAndCollisionProb_eq`, `stagE2LSHCollisionProb_eq`, `isLocalitySensitive_stagLSH_and`,
  `isLocalitySensitive_stagE2LSH`, `exists_stagE2LSH_gap`: exact `p(c)^K` and
  `1 - (1 - p(c)^K)^L` boosting laws and sensitivity amplification (`main.tex:410-421`).
* `rho_stagLSH_lt_one`, `measureReal_query_stagLSH_eq_none_le`: Euclidean `(c, r)`-approximate
  near-neighbor query guarantee specialized to width `4`.
* `stagLSH_witness_fin2`: non-degenerate concrete witness on `EuclideanSpace ℝ (Fin 2)` with the
  report's parameters `K = 6`, `L = 50` (`main.tex:422`).
-/

public section

namespace Papers.arxiv_2407_07096

open MeasureTheory ProbabilityTheory Cslib.Probability
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Core Definitions -/

/-- The probability density function `f(x)` of `|Z|` for a standard normal random variable
`Z ~ N(0, 1)` (`main.tex:385`): `2 * gaussianPDFReal 0 1 x` on `[0, ∞)` and `0` on `(-∞, 0)`. -/
noncomputable def halfNormalPDF (x : ℝ) : ℝ :=
  if 0 ≤ x then 2 * gaussianPDFReal 0 1 x else 0

/-- The STAG basic Euclidean LSH hash function `h_{a, b}(x) = ⌊(⟨x, a⟩ + b) / 4⌋` (`main.tex:355`),
instantiated from `Cslib.Probability.p2StableHash 4`. -/
public noncomputable abbrev stagLSHHash {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (seed : E × ℝ) (x : E) : ℤ :=
  Cslib.Probability.p2StableHash 4 seed x

/-- The probability distribution on `(a, b) ∈ E × ℝ` with `a ~ N(0, I)` and `b ~ Uniform[0, 4)`
defining the STAG Euclidean LSH family `ℱ` (`main.tex:379`). -/
public noncomputable abbrev stagLSHMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] :
    Measure (E × ℝ) :=
  (ProbabilityTheory.stdGaussian E).prod (Cslib.Probability.uniformInterval 4)

/-- The single-projection collision probability `p(c)` of STAG Euclidean LSH at distance `c`
(`main.tex:383`), instantiated from `Cslib.Probability.p2StableProb 4`. -/
public noncomputable abbrev stagCollisionProb (c : ℝ) : ℝ :=
  Cslib.Probability.p2StableProb 4 c

/-- The closed-form expression for the STAG Euclidean LSH collision probability `p(c)` at distance
`c > 0` (`main.tex:388`):
`-(1 / (2 * √(2 * π))) * (c * exp (-(8 / c ^ 2))) * (exp (8 / c ^ 2) - 1) + erf (2 * √2 / c)`. -/
noncomputable def stagLSHClosedForm (c : ℝ) : ℝ :=
  -(1 / (2 * Real.sqrt (2 * Real.pi))) * (c * Real.exp (-(8 / c ^ 2))) *
      (Real.exp (8 / c ^ 2) - 1) +
    TauCeti.Real.erf (2 * Real.sqrt 2 / c)

/-- Explicit formula for `stagLSHClosedForm` (`main.tex:388`). -/
theorem stagLSHClosedForm_eq (c : ℝ) :
    stagLSHClosedForm c =
      -(1 / (2 * Real.sqrt (2 * Real.pi))) * (c * Real.exp (-(8 / c ^ 2))) *
          (Real.exp (8 / c ^ 2) - 1) +
        TauCeti.Real.erf (2 * Real.sqrt 2 / c) := by
  rfl

/-- Collision probability of the `K`-fold bucket intersection (`K` independent projections from `ℱ`,
`main.tex:415`). -/
public noncomputable abbrev stagAndCollisionProb (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (K : ℕ) (x₁ x₂ : E) : ℝ :=
  Cslib.Probability.measureCollisionProb (Measure.pi fun _ : Fin K ↦ stagLSHMeasure E)
    (Cslib.Probability.andHash stagLSHHash K) x₁ x₂

/-- Collision probability of the `(K, L)` `E2LSH` hash table (`L` independent repetitions of `K`
independent projections from `ℱ`, `main.tex:419`). -/
public noncomputable abbrev stagE2LSHCollisionProb (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (K L : ℕ) (x₁ x₂ : E) : ℝ :=
  Cslib.Probability.measureOrCollisionProb (Measure.pi fun _ : Fin K ↦ stagLSHMeasure E)
    (Cslib.Probability.andHash stagLSHHash K) L x₁ x₂

/-! ### Half-Normal Density and Single-Projection Formula (`main.tex:355-390`) -/

/-- Exact formula for `stagLSHHash` matching `h_{a, b}(x) = ⌊(⟨x, a⟩ + b) / 4⌋` (`main.tex:355`).
-/
theorem stagLSHHash_eq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) :
    stagLSHHash (a, b) x = ⌊(⟪x, a⟫ + b) / 4⌋ := by
  simp only [stagLSHHash, p2StableHash, intervalFloorHash, real_inner_comm]

/-- `stagLSHMeasure E` is a probability measure. -/
theorem isProbabilityMeasure_stagLSHMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] :
    IsProbabilityMeasure (stagLSHMeasure E) := by
  have : IsProbabilityMeasure (uniformInterval 4) :=
    isProbabilityMeasure_uniformInterval (by norm_num)
  infer_instance

/-- On `[0, ∞)`, `halfNormalPDF x = 2 * gaussianPDFReal 0 1 x`. -/
theorem halfNormalPDF_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    halfNormalPDF x = 2 * gaussianPDFReal 0 1 x := by
  simp [halfNormalPDF, hx]

/-- On `(-∞, 0)`, `halfNormalPDF x = 0`. -/
theorem halfNormalPDF_of_neg {x : ℝ} (hx : x < 0) : halfNormalPDF x = 0 := by
  simp [halfNormalPDF, not_le.mpr hx]

/-- `halfNormalPDF` is everywhere nonnegative. -/
theorem halfNormalPDF_nonneg (x : ℝ) : 0 ≤ halfNormalPDF x := by
  rw [halfNormalPDF]
  split_ifs
  · exact mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 x)
  · exact le_rfl

/-- `halfNormalPDF` is measurable. -/
@[fun_prop]
theorem measurable_halfNormalPDF : Measurable halfNormalPDF :=
  Measurable.ite measurableSet_Ici (measurable_const.mul (measurable_gaussianPDFReal 0 1))
    measurable_const

/-- The pushforward of `N(0, 1)` under `x ↦ |x|` has density `halfNormalPDF` with respect to
Lebesgue measure (`main.tex:385`). -/
theorem gaussianReal_map_abs_eq_withDensity_halfNormalPDF :
    (gaussianReal 0 1).map (fun x : ℝ ↦ |x|) =
      volume.withDensity fun x ↦ ENNReal.ofReal (halfNormalPDF x) := by
  ext s hs
  rw [Measure.map_apply continuous_abs.measurable hs, gaussianReal_apply 0 one_ne_zero,
    withDensity_apply _ hs]
  have hsplit : (fun x : ℝ ↦ |x|) ⁻¹' s =
      (Set.Ici (0 : ℝ) ∩ s) ∪ (Set.Iio (0 : ℝ) ∩ (Neg.neg ⁻¹' s)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
    rcases le_or_gt 0 x with hx | hx
    · simp [abs_of_nonneg hx, hx, not_lt.mpr hx]
    · simp [abs_of_neg hx, hx, not_le.mpr hx]
  have hdisj : Disjoint (Set.Ici (0 : ℝ) ∩ s) (Set.Iio (0 : ℝ) ∩ (Neg.neg ⁻¹' s)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt.mpr hx1.1 hx2.1
  have hm1 : MeasurableSet (Set.Ici (0 : ℝ) ∩ s) := measurableSet_Ici.inter hs
  have hm2 : MeasurableSet (Set.Iio (0 : ℝ) ∩ (Neg.neg ⁻¹' s)) :=
    measurableSet_Iio.inter (measurable_neg hs)
  rw [hsplit, lintegral_union hm2 hdisj]
  have hneg :
      ∫⁻ x in Set.Iio (0 : ℝ) ∩ (Neg.neg ⁻¹' s), gaussianPDF 0 1 x =
        ∫⁻ x in Set.Ioi (0 : ℝ) ∩ s, gaussianPDF 0 1 x := by
    have hpre : Set.Iio (0 : ℝ) ∩ (Neg.neg ⁻¹' s) = Neg.neg ⁻¹' (Set.Ioi (0 : ℝ) ∩ s) := by
      ext x; simp
    rw [hpre, ← lintegral_indicator (measurable_neg (measurableSet_Ioi.inter hs)),
      ← lintegral_indicator (measurableSet_Ioi.inter hs),
      ← (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp
        ((measurable_gaussianPDF 0 1).indicator (measurableSet_Ioi.inter hs))]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : -x ∈ Set.Ioi (0 : ℝ) ∩ s
    · have hpdf : gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := by
        simp [gaussianPDF_def, gaussianPDFReal_def]
      rw [Set.indicator_of_mem (show x ∈ Neg.neg ⁻¹' (Set.Ioi (0 : ℝ) ∩ s) from hx),
        Set.indicator_of_mem hx, hpdf]
    · rw [Set.indicator_of_notMem (show x ∉ Neg.neg ⁻¹' (Set.Ioi (0 : ℝ) ∩ s) from hx),
        Set.indicator_of_notMem hx]
  have hae : (Set.Ioi (0 : ℝ) ∩ s : Set ℝ) =ᵐ[volume] (Set.Ici (0 : ℝ) ∩ s : Set ℝ) :=
    Ioi_ae_eq_Ici.inter .rfl
  rw [hneg, setLIntegral_congr hae, ← two_mul, ← lintegral_const_mul _ (measurable_gaussianPDF 0 1)]
  have hs_split : s = (s ∩ Set.Ici (0 : ℝ)) ∪ (s \ Set.Ici (0 : ℝ)) :=
    (Set.inter_union_sdiff s (Set.Ici (0 : ℝ))).symm
  have hs_disj : Disjoint (s ∩ Set.Ici (0 : ℝ)) (s \ Set.Ici (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
  conv_rhs => rw [hs_split]
  rw [lintegral_union (hs.diff measurableSet_Ici) hs_disj]
  have hzero' : ∫⁻ x in s \ Set.Ici (0 : ℝ), ENNReal.ofReal (halfNormalPDF x) = 0 := by
    calc ∫⁻ x in s \ Set.Ici (0 : ℝ), ENNReal.ofReal (halfNormalPDF x)
        = ∫⁻ _x in s \ Set.Ici (0 : ℝ), (0 : ℝ≥0∞) :=
          setLIntegral_congr_fun (hs.diff measurableSet_Ici) fun x hx ↦ by
            rw [halfNormalPDF_of_neg (lt_of_not_ge hx.2), ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
  rw [hzero', add_zero, Set.inter_comm s (Set.Ici 0)]
  refine setLIntegral_congr_fun hm1 fun x hx ↦ ?_
  rw [halfNormalPDF_of_nonneg hx.1, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    gaussianPDF_def]

/-- **Integral representation of STAG collision probability (`main.tex:383`)**:
for `c > 0`, `p(c) = ∫ t in 0..4, (1 / c) * f(t / c) * (1 - t / 4)` where `f = halfNormalPDF`. -/
theorem stagCollisionProb_eq_integral {c : ℝ} (hc : 0 < c) :
    stagCollisionProb c =
      ∫ t in (0 : ℝ)..4, (1 / c) * halfNormalPDF (t / c) * (1 - t / 4) := by
  rw [stagCollisionProb, p2StableProb_eq_integral (by norm_num : (0 : ℝ) < 4) hc,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [halfNormalPDF_of_nonneg (div_pos ht.1 hc).le]
  ring

/-- **Collision probability integral for two points at Euclidean distance `c > 0`
(`main.tex:383`)**. -/
theorem measureCollisionProb_stagLSHHash_eq_integral {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x₁ x₂ : E} {c : ℝ} (hc : 0 < c) (hdist : ‖x₁ - x₂‖ = c) :
    measureCollisionProb (stagLSHMeasure E) stagLSHHash x₁ x₂ =
      ∫ t in (0 : ℝ)..4, (1 / c) * halfNormalPDF (t / c) * (1 - t / 4) := by
  rw [measureCollisionProb_p2StableHash (by norm_num : (0 : ℝ) < 4) x₁ x₂, hdist]
  exact stagCollisionProb_eq_integral hc

/-- Symmetric Gaussian interval probability `(gaussianReal 0 1).real (Icc (-a) a)` equals
`TauCeti.Real.erf (a / √2)` for `a ≥ 0`. -/
theorem measureReal_gaussianReal_Icc_eq_erf {a : ℝ} (ha : 0 ≤ a) :
    (gaussianReal 0 1).real (Set.Icc (-a) a) = TauCeti.Real.erf (a / Real.sqrt 2) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc (-a) a),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      gaussianPDFReal_nonneg 0 1 _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hi : IntervalIntegrable (gaussianPDFReal 0 1) volume (-a) 0 :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hi' : IntervalIntegrable (gaussianPDFReal 0 1) volume 0 a :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hneg : ∫ t in (-a)..0, gaussianPDFReal 0 1 t = ∫ t in (0 : ℝ)..a, gaussianPDFReal 0 1 t := by
    have heven (t : ℝ) : gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by
      simp [gaussianPDFReal_def]
    simpa [heven] using intervalIntegral.integral_comp_neg (gaussianPDFReal 0 1) (a := -a) (b := 0)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi', hneg, ← two_mul]
  have hsub := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := a / Real.sqrt 2)
    (fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2)) (Real.sqrt 2)
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [mul_zero, mul_div_cancel₀ _ h2ne, smul_eq_mul] at hsub
  have hcongr :
      ∫ s in (0 : ℝ)..(a / Real.sqrt 2), Real.exp (-((Real.sqrt 2 * s) ^ 2) / 2) =
        ∫ s in (0 : ℝ)..(a / Real.sqrt 2), Real.exp (-s ^ 2) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    congr 1
    rw [mul_pow, hsq2]
    ring
  rw [hcongr] at hsub
  have hpdf : ∫ t in (0 : ℝ)..a, gaussianPDFReal 0 1 t =
      (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t in (0 : ℝ)..a, Real.exp (-(t ^ 2) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [gaussianPDFReal_def]
  rw [hpdf, ← hsub, TauCeti.Real.erf_def, Real.sqrt_mul zero_le_two]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- **General bucket-width closed form in terms of `erf` (`main.tex:1073-1075`)**: for any bucket
width `w > 0` and distance `c > 0`,
`p2StableProb w c = erf (w / (√2 * c)) - √(2 / π) * (c / w) * (1 - exp (-(w / c)^2 / 2))`. -/
theorem p2StableProb_eq_erf_sub {w c : ℝ} (hw : 0 < w) (hc : 0 < c) :
    p2StableProb w c =
      TauCeti.Real.erf (w / (Real.sqrt 2 * c)) -
        Real.sqrt (2 / Real.pi) * (c / w) * (1 - Real.exp (-((w / c) ^ 2) / 2)) := by
  rw [p2StableProb_eq_sub hw hc]
  congr 1
  rw [neg_div, measureReal_gaussianReal_Icc_eq_erf (div_pos hw hc).le, div_div,
    mul_comm c (Real.sqrt 2)]

/-- **Exact closed-form evaluation of STAG collision probability (`main.tex:388`)**: for `c > 0`,
`p(c) = -(1 / (2 * √(2 * π))) * (c * exp (-(8 / c ^ 2))) * (exp (8 / c ^ 2) - 1) +`
`erf (2 * √2 / c)`. -/
theorem stagCollisionProb_eq_closedForm {c : ℝ} (hc : 0 < c) :
    stagCollisionProb c = stagLSHClosedForm c := by
  rw [stagCollisionProb, p2StableProb_eq_erf_sub (by norm_num : (0 : ℝ) < 4) hc, stagLSHClosedForm]
  have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hpine : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have herf_arg : (4 : ℝ) / (Real.sqrt 2 * c) = 2 * Real.sqrt 2 / c := by
    field_simp
    nlinarith [hsq2]
  have hexp_arg : -((4 / c) ^ 2) / 2 = -(8 / c ^ 2) := by
    field_simp
    ring
  have hexp_mul : Real.exp (-(8 / c ^ 2)) * (Real.exp (8 / c ^ 2) - 1) =
      1 - Real.exp (-(8 / c ^ 2)) := by
    rw [mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hconst : Real.sqrt (2 / Real.pi) / 4 = 1 / (2 * Real.sqrt (2 * Real.pi)) := by
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp
    nlinarith [hsq2]
  rw [herf_arg, hexp_arg]
  have hterm : -(1 / (2 * Real.sqrt (2 * Real.pi))) * (c * Real.exp (-(8 / c ^ 2))) *
      (Real.exp (8 / c ^ 2) - 1) =
      -(Real.sqrt (2 / Real.pi) * (c / 4) * (1 - Real.exp (-(8 / c ^ 2)))) := by
    calc -(1 / (2 * Real.sqrt (2 * Real.pi))) * (c * Real.exp (-(8 / c ^ 2))) *
            (Real.exp (8 / c ^ 2) - 1)
        = -(1 / (2 * Real.sqrt (2 * Real.pi))) * c *
            (Real.exp (-(8 / c ^ 2)) * (Real.exp (8 / c ^ 2) - 1)) := by ring
      _ = -(Real.sqrt (2 / Real.pi) / 4) * c * (1 - Real.exp (-(8 / c ^ 2))) := by
            rw [hconst, hexp_mul]
      _ = -(Real.sqrt (2 / Real.pi) * (c / 4) * (1 - Real.exp (-(8 / c ^ 2)))) := by ring
  rw [hterm]
  ring

/-- **Closed-form collision probability for two points at Euclidean distance `c > 0`
(`main.tex:388`)**. -/
theorem measureCollisionProb_stagLSHHash_eq_closedForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {x₁ x₂ : E} {c : ℝ} (hc : 0 < c) (hdist : ‖x₁ - x₂‖ = c) :
    measureCollisionProb (stagLSHMeasure E) stagLSHHash x₁ x₂ = stagLSHClosedForm c := by
  rw [measureCollisionProb_p2StableHash (by norm_num : (0 : ℝ) < 4) x₁ x₂, hdist]
  exact stagCollisionProb_eq_closedForm hc

/-! ### Monotonicity and Locality Sensitivity (`main.tex:325-335`) -/

/-- Points at distance `0` collide with probability `1`. -/
@[simp]
theorem stagCollisionProb_zero : stagCollisionProb 0 = 1 :=
  p2StableProb_zero 4

/-- `stagCollisionProb c` is strictly positive for all `c ≥ 0`. -/
theorem stagCollisionProb_pos {c : ℝ} (hc : 0 ≤ c) : 0 < stagCollisionProb c :=
  p2StableProb_pos (by norm_num) hc

/-- `stagCollisionProb c` is at most `1` for all `c ≥ 0`. -/
theorem stagCollisionProb_le_one {c : ℝ} (hc : 0 ≤ c) : stagCollisionProb c ≤ 1 :=
  p2StableProb_le_one (by norm_num) hc

/-- `stagCollisionProb` is strictly decreasing on `[0, ∞)`. -/
theorem stagCollisionProb_strictAnti {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hlt : c₁ < c₂) :
    stagCollisionProb c₂ < stagCollisionProb c₁ :=
  p2StableProb_strictAnti (by norm_num) hc₁ hlt

/-- **Locality sensitivity of STAG Euclidean LSH (`main.tex:325-335, 349`)**: for any radius `r > 0`
and approximation factor `c > 1`, the width-`4` random-projection family is
`(r, c * r, p(r), p(c * r))`-locality sensitive with strict gap `p(c * r) < p(r)`. -/
theorem isLocalitySensitive_stagLSH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r c : ℝ}
    (hr : 0 < r) (hc : 1 < c) :
    IsLocalitySensitive (measureCollisionProb (stagLSHMeasure E) stagLSHHash)
        (fun u v ↦ ‖u - v‖ ≤ r) (fun u v ↦ c * r ≤ ‖u - v‖)
        (stagCollisionProb r) (stagCollisionProb (c * r)) ∧
      stagCollisionProb (c * r) < stagCollisionProb r :=
  ⟨isLocalitySensitive_p2StableHash (by norm_num : (0 : ℝ) < 4) r
      (mul_nonneg (one_pos.trans hc).le hr.le),
    stagCollisionProb_strictAnti hr.le (lt_mul_of_one_lt_left hr hc)⟩

/-! ### Boosting the Collision Probability (`main.tex:410-423`) -/

/-- **K-fold AND boosting (`main.tex:415`)**: intersecting `K` independent projections from `ℱ`
yields exact collision probability `p(‖x₁ - x₂‖)^K`. -/
theorem stagAndCollisionProb_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ℕ) (x₁ x₂ : E) :
    stagAndCollisionProb E K x₁ x₂ = stagCollisionProb ‖x₁ - x₂‖ ^ K := by
  have : IsProbabilityMeasure (stagLSHMeasure E) := isProbabilityMeasure_stagLSHMeasure E
  rw [stagAndCollisionProb, measureCollisionProb_andHash,
    measureCollisionProb_p2StableHash (by norm_num : (0 : ℝ) < 4) x₁ x₂]

/-- **(K, L) `E2LSH` boosting (`main.tex:419`)**: repeating `K`-fold intersection `L` independent
times yields exact collision probability `1 - (1 - p(‖x₁ - x₂‖)^K)^L`. -/
theorem stagE2LSHCollisionProb_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K L : ℕ) (x₁ x₂ : E) :
    stagE2LSHCollisionProb E K L x₁ x₂ = 1 - (1 - stagCollisionProb ‖x₁ - x₂‖ ^ K) ^ L := by
  have : IsProbabilityMeasure (stagLSHMeasure E) := isProbabilityMeasure_stagLSHMeasure E
  rw [stagE2LSHCollisionProb,
    measureOrCollisionProb_andHash _ _ _ _ (measurableSet_p2StableHash_eq 4 x₁ x₂),
    sCurve, measureCollisionProb_p2StableHash (by norm_num : (0 : ℝ) < 4) x₁ x₂]

/-- `K`-fold AND boosting preserves locality sensitivity with thresholds
`(p(r)^K, p(c * r)^K)` (`main.tex:412-416`). -/
theorem isLocalitySensitive_stagLSH_and {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r c : ℝ}
    (hr : 0 < r) (hc : 1 < c) (K : ℕ) :
    IsLocalitySensitive (stagAndCollisionProb E K)
      (fun u v ↦ ‖u - v‖ ≤ r) (fun u v ↦ c * r ≤ ‖u - v‖)
      (stagCollisionProb r ^ K) (stagCollisionProb (c * r) ^ K) := by
  have : IsProbabilityMeasure (stagLSHMeasure E) := isProbabilityMeasure_stagLSHMeasure E
  exact (isLocalitySensitive_stagLSH (E := E) hr hc).1.measureAnd
    (stagCollisionProb_pos hr.le).le K

/-- `(K, L)` `E2LSH` boosting preserves locality sensitivity with thresholds
`(1 - (1 - p(r)^K)^L, 1 - (1 - p(c * r)^K)^L)` (`main.tex:417-421`). -/
theorem isLocalitySensitive_stagE2LSH {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r c : ℝ}
    (hr : 0 < r) (hc : 1 < c) (K L : ℕ) :
    IsLocalitySensitive (stagE2LSHCollisionProb E K L)
      (fun u v ↦ ‖u - v‖ ≤ r) (fun u v ↦ c * r ≤ ‖u - v‖)
      (1 - (1 - stagCollisionProb r ^ K) ^ L)
      (1 - (1 - stagCollisionProb (c * r) ^ K) ^ L) := by
  have : IsProbabilityMeasure (stagLSHMeasure E) := isProbabilityMeasure_stagLSHMeasure E
  exact (isLocalitySensitive_stagLSH (E := E) hr hc).1.measureBanded
    (fun u v ↦ measurableSet_p2StableHash_eq 4 u v)
    (stagCollisionProb_pos hr.le).le
    (stagCollisionProb_le_one (mul_nonneg (one_pos.trans hc).le hr.le)) K L

/-- **Arbitrary collision-probability separation via `(K, L)` boosting (`main.tex:421`)**: for any
`r > 0`, `c > 1`, `δ > 0`, and `δ' > 0`, there exist `K, L` such that near pairs (`‖u - v‖ ≤ r`)
collide with probability at least `1 - δ` and far pairs (`‖u - v‖ ≥ c * r`) collide with
probability at most `δ'`. -/
theorem exists_stagE2LSH_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r c δ δ' : ℝ}
    (hr : 0 < r) (hc : 1 < c) (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ K L : ℕ, L = ⌈Real.log δ⁻¹ / stagCollisionProb r ^ K⌉₊ ∧
      IsLocalitySensitive (stagE2LSHCollisionProb E K L)
        (fun u v ↦ ‖u - v‖ ≤ r) (fun u v ↦ c * r ≤ ‖u - v‖) (1 - δ) δ' := by
  have : IsProbabilityMeasure (stagLSHMeasure E) := isProbabilityMeasure_stagLSHMeasure E
  have hcr : 0 ≤ c * r := mul_nonneg (one_pos.trans hc).le hr.le
  exact (isLocalitySensitive_stagLSH (E := E) hr hc).1.exists_measureBanded
    (fun u v ↦ measurableSet_p2StableHash_eq 4 u v)
    (stagCollisionProb_pos hcr).le
    (stagCollisionProb_strictAnti hr.le (lt_mul_of_one_lt_left hr hc))
    (stagCollisionProb_le_one hr.le) hδ hδ'

/-- The LSH exponent `ρ = log(1/p₁) / log(1/p₂)` for STAG Euclidean LSH is strictly below `1` for
all `r > 0` and `c > 1`. -/
theorem rho_stagLSH_lt_one {r c : ℝ} (hr : 0 < r) (hc : 1 < c) :
    Cslib.DataStructure.NearNeighbor.rho (stagCollisionProb r) (stagCollisionProb (c * r)) < 1 :=
  Cslib.DataStructure.NearNeighbor.rho_p2Stable_lt_one (by norm_num) hr hc

/-- **Approximate near-neighbor query guarantee for STAG Euclidean LSH**: specializing
`Cslib.DataStructure.NearNeighbor.measureReal_query_p2Stable_eq_none_le` to bucket width `4`, any
dataset `P` containing a point within distance `r` of `q` fails with probability at most
`exp (-1) + 1 / 3`. -/
theorem measureReal_query_stagLSH_eq_none_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r c : ℝ} (hr : 0 < r) (hc : 1 < c) {P : List E} {q x₀ : E}
    (hx₀ : x₀ ∈ P) (hnear : ‖x₀ - q‖ ≤ r) :
    (Measure.pi fun _ : Fin (Cslib.DataStructure.NearNeighbor.numTables P.length
          (stagCollisionProb r) (stagCollisionProb (c * r))) ↦
        Measure.pi fun _ : Fin (Cslib.DataStructure.NearNeighbor.numHashes P.length
            (stagCollisionProb (c * r))) ↦ stagLSHMeasure E).real
        {s | Cslib.DataStructure.NearNeighbor.query
          (andHash stagLSHHash
            (Cslib.DataStructure.NearNeighbor.numHashes P.length (stagCollisionProb (c * r))))
          (fun x y ↦ c * r ≤ ‖x - y‖) s
          (3 * Cslib.DataStructure.NearNeighbor.numTables P.length
            (stagCollisionProb r) (stagCollisionProb (c * r))) P q = none} ≤
      Real.exp (-1) + 1 / 3 :=
  Cslib.DataStructure.NearNeighbor.measureReal_query_p2Stable_eq_none_le
    (by norm_num) hr hc hx₀ hnear

/-! ### Non-Degenerate Concrete Witness (`main.tex:422`) -/

/-- Non-degenerate concrete witness on `EuclideanSpace ℝ (Fin 2)` using STAG's exact showcase
parameters `K = 6`, `L = 50` (`main.tex:422`): points `x₁ = (0, 0)`, `x₂ = (1, 0)` (distance `1`),
and `x₃ = (2, 0)` (distance `2`) satisfy strict collision-probability separation under both single
projections and the `(6, 50)` `E2LSH` hash table, with exact closed-form `erf` evaluation. -/
theorem stagLSH_witness_fin2 :
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    ‖x₁ - x₂‖ = 1 ∧ ‖x₁ - x₃‖ = 2 ∧
      measureCollisionProb (stagLSHMeasure (EuclideanSpace ℝ (Fin 2))) stagLSHHash x₁ x₂ =
        stagLSHClosedForm 1 ∧
      stagCollisionProb 2 < stagCollisionProb 1 ∧
      stagE2LSHCollisionProb (EuclideanSpace ℝ (Fin 2)) 6 50 x₁ x₃ <
        stagE2LSHCollisionProb (EuclideanSpace ℝ (Fin 2)) 6 50 x₁ x₂ := by
  intro x₁ x₂ x₃
  have hd12 : ‖x₁ - x₂‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₁, x₂, Fin.sum_univ_two]
  have hd13 : ‖x₁ - x₃‖ = 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [x₁, x₃, Fin.sum_univ_two]
  have hstrict : stagCollisionProb 2 < stagCollisionProb 1 :=
    stagCollisionProb_strictAnti zero_le_one one_lt_two
  have hpos2 : 0 < stagCollisionProb 2 := stagCollisionProb_pos zero_le_two
  have hlt1 : stagCollisionProb 1 < 1 := by
    calc stagCollisionProb 1 < stagCollisionProb 0 :=
          stagCollisionProb_strictAnti le_rfl zero_lt_one
      _ = 1 := stagCollisionProb_zero
  have hpow : stagCollisionProb 2 ^ 6 < stagCollisionProb 1 ^ 6 :=
    pow_lt_pow_left₀ hstrict hpos2.le (by decide : 6 ≠ 0)
  have hpow1_lt : stagCollisionProb 1 ^ 6 < 1 :=
    pow_lt_one₀ (stagCollisionProb_pos zero_le_one).le hlt1 (by decide : 6 ≠ 0)
  have hpow_sub : 1 - stagCollisionProb 1 ^ 6 < 1 - stagCollisionProb 2 ^ 6 := by linarith
  have hpow_nonneg : 0 ≤ 1 - stagCollisionProb 1 ^ 6 := by linarith
  have hboost : stagE2LSHCollisionProb (EuclideanSpace ℝ (Fin 2)) 6 50 x₁ x₃ <
      stagE2LSHCollisionProb (EuclideanSpace ℝ (Fin 2)) 6 50 x₁ x₂ := by
    rw [stagE2LSHCollisionProb_eq, stagE2LSHCollisionProb_eq, hd12, hd13]
    have h50 : (1 - stagCollisionProb 1 ^ 6) ^ 50 < (1 - stagCollisionProb 2 ^ 6) ^ 50 :=
      pow_lt_pow_left₀ hpow_sub hpow_nonneg (by decide : 50 ≠ 0)
    linarith
  exact ⟨hd12, hd13, measureCollisionProb_stagLSHHash_eq_closedForm one_pos hd12, hstrict, hboost⟩

end Papers.arxiv_2407_07096
