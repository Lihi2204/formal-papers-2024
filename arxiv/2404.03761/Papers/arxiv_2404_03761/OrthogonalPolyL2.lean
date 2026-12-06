module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks",
arXiv:2404.03761 (v1), https://arxiv.org/abs/2404.03761. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2404_03761.OrthogonalPoly

import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# `L^2_ϱ(U; V)` Legendre Convergence and Non-Hilbert Parseval Counterexample

Companion module to `Papers.«arxiv-2404.03761».OrthogonalPoly` formalizing:

1. **`L^2_ϱ(U; V)` convergent Legendre expansion (`\label{f_exp}`)**:
   `tendsto_l2BochnerNorm_sub_legendrePartialSum` (and its continuous specialization
   `tendsto_l2BochnerNorm_sub_legendrePartialSum_of_continuous`), proving that for any
   `f ∈ L^2_ϱ(U; V)` into a real Hilbert space `V`, the finite partial sums
   `legendrePartialSum S (legendreCoeff f)` converge to `f` in `L^2_ϱ(U; V)` along
   `Filter.atTop : Filter (Finset (ℕ →₀ ℕ))`.
2. **Banach-space counterexample refuting `\label{Parseval}` outside Hilbert spaces**:
   `parseval_banach_counterexample`, showing on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` that Parseval's
   identity and the tail-error formula `\label{Parseval}` fail for non-Hilbert Banach spaces.

All results hold strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `tendsto_l2BochnerNorm_sub_legendrePartialSum` (`\label{f_exp}`)
* `tendsto_l2BochnerNorm_sub_legendrePartialSum_of_continuous`
* `parseval_banach_counterexample` (refuting `\label{Parseval}` on non-Hilbert Banach spaces)

## Source correspondence

* `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`):
  Section 4.2 (`\label{f_exp}`) and Section 4.3 (`\label{Parseval}`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2404_03761

/-- Convergent `L^2_ϱ(U; V)` Legendre expansion (`\label{f_exp}`): for any
`f ∈ L^2_ϱ(U; V)` into a real Hilbert space `V`, the finite partial sums
`legendrePartialSum S (legendreCoeff f)` converge to `f` in `L^2_ϱ(U; V)` along
`Filter.atTop : Filter (Finset (ℕ →₀ ℕ))`. -/
theorem tendsto_l2BochnerNorm_sub_legendrePartialSum {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : MemLp f 2 uniformCubeMeasure) :
    Filter.Tendsto
      (fun S : Finset (ℕ →₀ ℕ) ↦
        l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y))
      Filter.atTop (𝓝 0) := by
  classical
  have hs : Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) :=
    summable_norm_sq_legendreCoeff hf
  have hhas : Filter.Tendsto (fun S : Finset (ℕ →₀ ℕ) ↦ ∑ ν ∈ S, ‖legendreCoeff f ν‖ ^ 2)
      Filter.atTop (𝓝 (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2)) := hs.hasSum
  have htail_t : Filter.Tendsto
      (fun S : Finset (ℕ →₀ ℕ) ↦
        (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2) - ∑ ν ∈ S, ‖legendreCoeff f ν‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2)).sub hhas
    rwa [sub_self] at h
  have heq : ∀ S : Finset (ℕ →₀ ℕ),
      ∫ y : UnitCubeInf, ‖f y - legendrePartialSum S (legendreCoeff f) y‖ ^ 2
          ∂uniformCubeMeasure =
        (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2) - ∑ ν ∈ S, ‖legendreCoeff f ν‖ ^ 2 := by
    intro S
    rw [l2BochnerNorm_sub_legendrePartialSum_sq hf S]
    have hs1 : Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then ‖legendreCoeff f ν‖ ^ 2 else 0 :=
      summable_of_ne_finset_zero (s := S) fun ν hν ↦ ite_eq_right hν
    have hs2 : Summable fun ν : ℕ →₀ ℕ ↦ if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 :=
      hs.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _])
        (fun _ ↦ by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
    have hsplit : (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2) =
        (∑ ν ∈ S, ‖legendreCoeff f ν‖ ^ 2) +
          ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2 := by
      have hfun : (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) =
          fun ν ↦ (if ν ∈ S then ‖legendreCoeff f ν‖ ^ 2 else 0) +
            (if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) := by
        ext ν; by_cases hν : ν ∈ S <;> simp [hν]
      have hts : (∑' ν : ℕ →₀ ℕ, if ν ∈ S then ‖legendreCoeff f ν‖ ^ 2 else 0) =
          ∑ ν ∈ S, ‖legendreCoeff f ν‖ ^ 2 := by
        rw [tsum_eq_sum (s := S) (fun ν hν ↦ ite_eq_right hν)]
        exact Finset.sum_congr rfl fun ν hν ↦ ite_eq_left hν
      conv_lhs => rw [hfun]
      rw [hs1.tsum_add hs2, hts]
    linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htail_t
  simp only [Function.comp_def, Real.sqrt_zero] at hsqrt
  simpa only [l2BochnerNorm_def, heq] using hsqrt

/-- Continuous specialization of `tendsto_l2BochnerNorm_sub_legendrePartialSum`. -/
theorem tendsto_l2BochnerNorm_sub_legendrePartialSum_of_continuous {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {f : UnitCubeInf → V}
    (hf : Continuous f) :
    Filter.Tendsto
      (fun S : Finset (ℕ →₀ ℕ) ↦
        l2BochnerNorm (fun y ↦ f y - legendrePartialSum S (legendreCoeff f) y))
      Filter.atTop (𝓝 0) :=
  tendsto_l2BochnerNorm_sub_legendrePartialSum (memLp_of_continuous hf 2)

private lemma integral_abs_coord_zero :
    ∫ y : UnitCubeInf, |(y 0 : ℝ)| ∂uniformCubeMeasure = 1 / 2 := by
  have hmeas : AEMeasurable (fun y : UnitCubeInf ↦ y 0) uniformCubeMeasure :=
    (continuous_apply 0).measurable.aemeasurable
  have hg_meas : AEStronglyMeasurable (fun x : Set.Icc (-1 : ℝ) 1 ↦ |(x : ℝ)|)
      (uniformCubeMeasure.map (fun y : UnitCubeInf ↦ y 0)) :=
    (continuous_abs.comp continuous_subtype_val).aestronglyMeasurable
  change ∫ y : UnitCubeInf, (fun x : Set.Icc (-1 : ℝ) 1 ↦ |(x : ℝ)|) (y 0) ∂uniformCubeMeasure =
      1 / 2
  rw [← integral_map hmeas hg_meas, uniformCubeMeasure_map_eval 0,
    integral_uniformIntervalMeasure_real (g' := fun t : ℝ ↦ |t|) fun _ ↦ rfl]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ |t|) volume (-1) 0 :=
    continuous_abs.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ |t|) volume 0 1 :=
    continuous_abs.intervalIntegrable _ _
  have hsplit : (∫ t in (-1 : ℝ)..1, |t|) =
      (∫ t in (-1 : ℝ)..0, |t|) + ∫ t in (0 : ℝ)..1, |t| :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hleft : (∫ t in (-1 : ℝ)..0, |t|) = 1 / 2 := by
    have hcongr : ∫ t in (-1 : ℝ)..0, |t| = ∫ t in (-1 : ℝ)..0, (-t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at ht
      exact abs_of_nonpos ht.2
    rw [hcongr, intervalIntegral.integral_neg, integral_id]
    norm_num
  have hright : (∫ t in (0 : ℝ)..1, |t|) = 1 / 2 := by
    have hcongr : ∫ t in (0 : ℝ)..1, |t| = ∫ t in (0 : ℝ)..1, t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact abs_of_nonneg ht.1
    rw [hcongr, integral_id]
    norm_num
  rw [hsplit, hleft, hright]
  norm_num

/-- Explicit counterexample refuting Parseval's identity (`\label{Parseval}`) on non-Hilbert
Banach spaces: in `V = PiLp 1 (fun _ : Fin 2 ↦ ℝ)`, the continuous (hence `L^2_ϱ(U; V)`)
function `f y = WithLp.toLp 1 ![1, Real.sqrt 3 * (y 0 : ℝ)]` has Legendre coefficients
`c 0 = WithLp.toLp 1 ![1, 0]`, `c (Finsupp.single 0 1) = WithLp.toLp 1 ![0, 1]`, and `c ν = 0`
otherwise, so `∑' ν, ‖c ν‖^2 = 2`, whereas
`∫ y, ‖f y‖^2 dϱ = ∫ y, (1 + Real.sqrt 3 * |y 0|)^2 dϱ = 2 + Real.sqrt 3 ≠ 2` (and for `S = ∅`,
`∫ y, ‖f y - f_S y‖^2 dϱ = 2 + Real.sqrt 3 ≠ 2 = ∑_{ν ∉ S} ‖c_ν‖^2`). -/
theorem parseval_banach_counterexample :
    ∃ (f : UnitCubeInf → PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
      Continuous f ∧ MemLp f 2 uniformCubeMeasure ∧
        Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) ∧
        (∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure = 2 + Real.sqrt 3) ∧
        (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2 = 2) ∧
        (∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure ≠
          ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2) ∧
        (∃ S : Finset (ℕ →₀ ℕ),
          ∫ y : UnitCubeInf, ‖f y - legendrePartialSum S (legendreCoeff f) y‖ ^ 2
              ∂uniformCubeMeasure ≠
            ∑' ν : ℕ →₀ ℕ, if ν ∈ S then 0 else ‖legendreCoeff f ν‖ ^ 2) := by
  classical
  let V := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
  let f : UnitCubeInf → V := fun y ↦ WithLp.toLp 1 ![1, Real.sqrt 3 * (y 0 : ℝ)]
  have hf_raw : Continuous fun y : UnitCubeInf ↦ (![1, Real.sqrt 3 * (y 0 : ℝ)] : Fin 2 → ℝ) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_const
    · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply 0))
  have hf_cont : Continuous f :=
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp hf_raw
  have hf_mem : MemLp f 2 uniformCubeMeasure := memLp_of_continuous hf_cont 2
  have h0_ne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h
    have h1 := DFunLike.congr_fun h 0
    simp at h1
  have hcoeff_comp : ∀ (ν : ℕ →₀ ℕ) (i : Fin 2),
      (legendreCoeff f ν) i =
        ∫ y : UnitCubeInf, legendreMultiCube ν y * f y i ∂uniformCubeMeasure :=
    fun ν i ↦ by
      let L : V →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
      have hL : ∀ x : V, L x = x i := fun _ ↦ rfl
      have hint : Integrable (fun y : UnitCubeInf ↦ legendreMultiCube ν y • f y)
          uniformCubeMeasure :=
        (memLp_of_continuous ((continuous_legendreMultiCube ν).smul hf_cont) 1).integrable le_rfl
      have hcomm := L.integral_comp_comm hint
      refine hcomm.symm.trans ?_
      change ∫ y : UnitCubeInf, (legendreMultiCube ν y • f y) i ∂uniformCubeMeasure = _
      rfl
  have hcoeff0 : ∀ ν : ℕ →₀ ℕ, (legendreCoeff f ν) 0 = if ν = 0 then 1 else 0 := fun ν ↦ by
    rw [hcoeff_comp ν 0]
    have hf0 : ∀ y : UnitCubeInf, f y 0 = legendreMultiCube 0 y := fun y ↦ by
      simp [f]
    simp_rw [hf0]
    exact integral_legendreMultiCube_mul ν 0
  have hcoeff1 : ∀ ν : ℕ →₀ ℕ,
      (legendreCoeff f ν) 1 = if ν = Finsupp.single 0 1 then 1 else 0 := fun ν ↦ by
    rw [hcoeff_comp ν 1]
    have hf1 : ∀ y : UnitCubeInf, f y 1 = legendreMultiCube (Finsupp.single 0 1) y := fun y ↦ by
      simp [f, legendreMultiCube_single, legendre1D_one]
    simp_rw [hf1]
    exact integral_legendreMultiCube_mul ν (Finsupp.single 0 1)
  have hnorm_coeff : ∀ ν : ℕ →₀ ℕ,
      ‖legendreCoeff f ν‖ ^ 2 =
        if ν = 0 then 1 else if ν = Finsupp.single 0 1 then 1 else 0 := fun ν ↦ by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      hcoeff0 ν, hcoeff1 ν]
    by_cases hν0 : ν = 0
    · subst hν0; simp [h0_ne]
    · by_cases hν1 : ν = Finsupp.single 0 1
      · subst hν1; simp [h0_ne.symm]
      · simp [hν0, hν1]
  let S₀ : Finset (ℕ →₀ ℕ) := {0, Finsupp.single 0 1}
  have hsum_coeff : Summable (fun ν : ℕ →₀ ℕ ↦ ‖legendreCoeff f ν‖ ^ 2) := by
    refine summable_of_ne_finset_zero (s := S₀) fun ν hν ↦ ?_
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hν
    rw [hnorm_coeff ν, ite_eq_right hν.1, ite_eq_right hν.2]
  have htsum_coeff : (∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2) = 2 := by
    rw [tsum_eq_sum (s := S₀) (fun ν hν ↦ by
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton, not_or] at hν
      rw [hnorm_coeff ν, ite_eq_right hν.1, ite_eq_right hν.2])]
    rw [Finset.sum_pair h0_ne, hnorm_coeff 0, hnorm_coeff (Finsupp.single 0 1)]
    simp [h0_ne.symm]
    norm_num
  have hint_norm : ∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure = 2 + Real.sqrt 3 := by
    have hpt : (fun y : UnitCubeInf ↦ ‖f y‖ ^ 2) =
        fun y ↦ (1 : ℝ) + 2 * Real.sqrt 3 * |(y 0 : ℝ)| +
          legendreMultiCube (Finsupp.single 0 1) y * legendreMultiCube (Finsupp.single 0 1) y := by
      ext y
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      have hf0 : f y 0 = 1 := rfl
      have hf1 : f y 1 = Real.sqrt 3 * (y 0 : ℝ) := rfl
      rw [hf0, hf1, abs_one, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
      have hleg : legendreMultiCube (Finsupp.single 0 1) y = Real.sqrt 3 * (y 0 : ℝ) := by
        simp [legendreMultiCube_single, legendre1D_one]
      rw [hleg]
      calc (1 + Real.sqrt 3 * |(y 0 : ℝ)|) ^ 2
          = 1 + 2 * Real.sqrt 3 * |(y 0 : ℝ)| + Real.sqrt 3 ^ 2 * |(y 0 : ℝ)| ^ 2 := by ring
        _ = 1 + 2 * Real.sqrt 3 * |(y 0 : ℝ)| + Real.sqrt 3 ^ 2 * (y 0 : ℝ) ^ 2 := by
            rw [sq_abs]
        _ = 1 + 2 * Real.sqrt 3 * |(y 0 : ℝ)| +
          (Real.sqrt 3 * (y 0 : ℝ)) * (Real.sqrt 3 * (y 0 : ℝ)) := by
            ring
    have hi1 : Integrable (fun _ : UnitCubeInf ↦ (1 : ℝ)) uniformCubeMeasure :=
      integrable_const _
    have hi2 : Integrable (fun y : UnitCubeInf ↦ 2 * Real.sqrt 3 * |(y 0 : ℝ)|)
        uniformCubeMeasure :=
      (memLp_of_continuous (continuous_const.mul
        (continuous_abs.comp (continuous_subtype_val.comp (continuous_apply 0)))) 1).integrable
        le_rfl
    have hi12 : Integrable (fun y : UnitCubeInf ↦ (1 : ℝ) + 2 * Real.sqrt 3 * |(y 0 : ℝ)|)
        uniformCubeMeasure := hi1.add hi2
    have hi3 : Integrable (fun y : UnitCubeInf ↦
        legendreMultiCube (Finsupp.single 0 1) y * legendreMultiCube (Finsupp.single 0 1) y)
        uniformCubeMeasure :=
      (memLp_of_continuous ((continuous_legendreMultiCube _).mul
        (continuous_legendreMultiCube _)) 1).integrable le_rfl
    rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
      integral_abs_coord_zero, integral_legendreMultiCube_mul]
    simp
    ring
  have hne : ∫ y : UnitCubeInf, ‖f y‖ ^ 2 ∂uniformCubeMeasure ≠
      ∑' ν : ℕ →₀ ℕ, ‖legendreCoeff f ν‖ ^ 2 := by
    rw [hint_norm, htsum_coeff]
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨f, hf_cont, hf_mem, hsum_coeff, hint_norm, htsum_coeff, hne, ∅, ?_⟩
  simpa [legendrePartialSum_def] using hne

end Papers.arxiv_2404_03761
