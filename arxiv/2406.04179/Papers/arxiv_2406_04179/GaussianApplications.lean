module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04179.DiscreteZeroFree
public import Papers.arxiv_2406_04179.GaussianZeroFree
public import Papers.arxiv_2406_04179.Optimality
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Scaling Limit and Applications of Multi-Spin Partition Function Zero-Freeness

Formalization of the discrete-to-Gaussian Rademacher scaling-limit derivation of the lower
modulus bound (`(3.1.1)`), the pairwise repulsive interacting particle model in Euclidean space,
and the continuous non-log-concave / non-log-convex Gaussian integration example from Alexander
Barvinok, *On the zeros of partition functions with multi-spin interactions* (`arXiv:2406.04179`,
`main.tex`).

## Main declarations

* **Rademacher scaling-limit construction and modulus bounds**:
  `Papers.arxiv_2406_04179.rademacherScaledPotential`,
  `Papers.arxiv_2406_04179.rademacherScaledPotential_def`,
  `Papers.arxiv_2406_04179.measurable_rademacherScaledPotential`,
  `Papers.arxiv_2406_04179.isHammingOneLipschitz_rademacherScaledPotential`,
  `Papers.arxiv_2406_04179.dependsOnCoords_rademacherScaledPotential`,
  `Papers.arxiv_2406_04179.card_prod_univ_fin`,
  `Papers.arxiv_2406_04179.norm_rademacherScaledPotential_le`,
  `Papers.arxiv_2406_04179.norm_integral_exp_rademacherScaledPotential_bounds`.
* **Multivariate Rademacher Central Limit Theorem and scaling-limit recovery**:
  `Papers.arxiv_2406_04179.tendsto_integral_rademacherScaled_stdGaussianPi`,
  `Papers.arxiv_2406_04179.norm_integral_exp_sum_bounds_stdGaussianPi_of_scaling_limit`.
* **Pairwise repulsive Gaussian particle systems**:
  `Papers.arxiv_2406_04179.integral_pi_stdGaussian_eq_integral_stdGaussianPi_prod`,
  `Papers.arxiv_2406_04179.norm_le_sum_abs_euclidean`,
  `Papers.arxiv_2406_04179.pairwiseRepulsivePotential`,
  `Papers.arxiv_2406_04179.pairwiseRepulsivePotential_def`,
  `Papers.arxiv_2406_04179.isOneLipschitzL1_pairwiseRepulsivePotential`,
  `Papers.arxiv_2406_04179.dependsOnCoords_pairwiseRepulsivePotential`,
  `Papers.arxiv_2406_04179.card_unorderedPairs_fin`,
  `Papers.arxiv_2406_04179.integral_exp_sum_unordered_pairwiseRepulsive_ne_zero`,
  `Papers.arxiv_2406_04179.sum_ordered_pairwise_norm_eq_two_mul_unordered`,
  `Papers.arxiv_2406_04179.integral_exp_sum_ordered_pairwiseRepulsive_ne_zero`,
  `Papers.arxiv_2406_04179.integral_exp_sum_ordered_pairwiseRepulsive_ne_zero_of_lt_sqrt`.
* **Non-log-concave and non-log-convex continuous Gaussian integration**:
  `Papers.arxiv_2406_04179.absSubOnePotential`,
  `Papers.arxiv_2406_04179.absSubOnePotential_def`,
  `Papers.arxiv_2406_04179.isEuclideanOneLipschitzL1_absSubOnePotential`,
  `Papers.arxiv_2406_04179.dependsOnEuclideanCoords_absSubOnePotential`,
  `Papers.arxiv_2406_04179.integral_exp_absSubOnePotential_ne_zero`,
  `Papers.arxiv_2406_04179.not_logConcave_ofReal_exp_absSubOnePotential`,
  `Papers.arxiv_2406_04179.not_convexOn_mul_absSubOnePotential`,
  `Papers.arxiv_2406_04179.not_logConcave_ofReal_exp_absSubOnePotential_sub_norm_sq`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Subsection `(1.4)` (lines 119–130): `integral_pi_stdGaussian_eq_integral_stdGaussianPi_prod`,
  `norm_le_sum_abs_euclidean`, `pairwiseRepulsivePotential`,
  `isOneLipschitzL1_pairwiseRepulsivePotential`, `dependsOnCoords_pairwiseRepulsivePotential`,
  `card_unorderedPairs_fin`, `integral_exp_sum_unordered_pairwiseRepulsive_ne_zero`,
  `sum_ordered_pairwise_norm_eq_two_mul_unordered`,
  `integral_exp_sum_ordered_pairwiseRepulsive_ne_zero`,
  `integral_exp_sum_ordered_pairwiseRepulsive_ne_zero_of_lt_sqrt`.
* Subsection `(1.6)` (lines 167–169): `absSubOnePotential`,
  `isEuclideanOneLipschitzL1_absSubOnePotential`,
  `dependsOnEuclideanCoords_absSubOnePotential`, `integral_exp_absSubOnePotential_ne_zero`,
  `not_logConcave_ofReal_exp_absSubOnePotential`, `not_convexOn_mul_absSubOnePotential`,
  `not_logConcave_ofReal_exp_absSubOnePotential_sub_norm_sq`.
* Section `(3.1)` and Equation `(3.1.1)` (lines 315–346): `rademacherScaledPotential`,
  `measurable_rademacherScaledPotential`, `isHammingOneLipschitz_rademacherScaledPotential`,
  `dependsOnCoords_rademacherScaledPotential`, `card_prod_univ_fin`,
  `norm_rademacherScaledPotential_le`,
  `norm_integral_exp_rademacherScaledPotential_bounds`,
  `tendsto_integral_rademacherScaled_stdGaussianPi`,
  `norm_integral_exp_sum_bounds_stdGaussianPi_of_scaling_limit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Rademacher Scaling-Limit Construction and Discrete Modulus Bound -/

section RademacherScaling

/-- Rescaled discrete potential on `(ι × Fin N) → SpinSign` obtained by evaluating
`φ : (ι → ℝ) → ℂ` on the `√N`-normalized block spin sums and multiplying by `√N / 2`. -/
noncomputable def rademacherScaledPotential {ι : Type*} (N : ℕ)
    (φ : (ι → ℝ) → ℂ) (x : (ι × Fin N) → SpinSign) : ℂ :=
  ((Real.sqrt N / 2 : ℝ) : ℂ) *
    φ (fun j : ι ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ))

/-- Definitional characterization of `rademacherScaledPotential`. -/
theorem rademacherScaledPotential_def {ι : Type*} (N : ℕ)
    (φ : (ι → ℝ) → ℂ) (x : (ι × Fin N) → SpinSign) :
    rademacherScaledPotential N φ x =
      ((Real.sqrt N / 2 : ℝ) : ℂ) *
        φ (fun j : ι ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ)) := by
  rfl

/-- If `φ` satisfies `IsOneLipschitzL1`, then `rademacherScaledPotential N φ` is Borel
measurable on `(ι × Fin N) → SpinSign`. -/
theorem measurable_rademacherScaledPotential {ι : Type*} [Fintype ι] {N : ℕ}
    {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) :
    Measurable (rademacherScaledPotential N φ) := by
  have hvec : Measurable (fun (x : (ι × Fin N) → SpinSign) (j : ι) ↦
      (Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun k _ ↦
        measurable_subtype_coe.comp (measurable_pi_apply (j, k)))
  exact measurable_const.mul (hφ.measurable.comp hvec)

/-- If `φ : (ι → ℝ) → ℂ` is `1`-Lipschitz in the `ℓ¹` metric, then
`rademacherScaledPotential N φ` is `1`-Lipschitz in the Hamming metric on
`(ι × Fin N) → SpinSign`. -/
theorem isHammingOneLipschitz_rademacherScaledPotential {ι : Type*} [Fintype ι] {N : ℕ}
    {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) :
    IsHammingOneLipschitz (rademacherScaledPotential N φ) := by
  classical
  rw [isHammingOneLipschitz_iff]
  intro x y p₀ hxy
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [rademacherScaledPotential_def]
  · have hs_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
    rw [rademacherScaledPotential_def, rademacherScaledPotential_def, ← mul_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hdiff : ∑ j : ι,
        |(Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ) -
          (Real.sqrt N)⁻¹ * ∑ k : Fin N, (y (j, k) : ℝ)| ≤ (Real.sqrt N)⁻¹ * 2 := by
      have hterm : ∀ j : ι,
          |(Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ) -
            (Real.sqrt N)⁻¹ * ∑ k : Fin N, (y (j, k) : ℝ)| ≤
            if j = p₀.1 then (Real.sqrt N)⁻¹ * 2 else 0 := by
        intro j
        by_cases hj : j = p₀.1
        · subst hj
          simp only [↓reduceIte]
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs_pos), ← Finset.sum_sub_distrib]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hs_pos.le)
          have hsingle : ∑ k : Fin N, ((x (p₀.1, k) : ℝ) - (y (p₀.1, k) : ℝ)) =
              (x p₀ : ℝ) - (y p₀ : ℝ) := by
            rw [Finset.sum_eq_single p₀.2]
            · intro k _ hk
              have hne : (p₀.1, k) ≠ p₀ := fun h ↦ hk (congrArg Prod.snd h)
              simp [hxy (p₀.1, k) hne]
            · intro hk; exact (hk (Finset.mem_univ p₀.2)).elim
          rw [hsingle]
          calc |(x p₀ : ℝ) - (y p₀ : ℝ)| ≤ |(x p₀ : ℝ)| + |(y p₀ : ℝ)| := abs_sub _ _
            _ = 2 := by rw [abs_coe_spinSign, abs_coe_spinSign]; norm_num
        · simp only [hj, ↓reduceIte]
          have heq : ∑ k : Fin N, (x (j, k) : ℝ) = ∑ k : Fin N, (y (j, k) : ℝ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [hxy (j, k) (fun h ↦ hj (congrArg Prod.fst h))]
          simp [heq]
      calc ∑ j : ι, |(Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ) -
              (Real.sqrt N)⁻¹ * ∑ k : Fin N, (y (j, k) : ℝ)|
          ≤ ∑ j : ι, (if j = p₀.1 then (Real.sqrt N)⁻¹ * 2 else 0) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (Real.sqrt N)⁻¹ * 2 := by simp
    calc Real.sqrt N / 2 * ‖φ (fun j ↦ (Real.sqrt N)⁻¹ * ∑ k, (x (j, k) : ℝ)) -
            φ (fun j ↦ (Real.sqrt N)⁻¹ * ∑ k, (y (j, k) : ℝ))‖
        ≤ Real.sqrt N / 2 * ∑ j : ι,
            |(Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ) -
              (Real.sqrt N)⁻¹ * ∑ k : Fin N, (y (j, k) : ℝ)| :=
          mul_le_mul_of_nonneg_left ((isOneLipschitzL1_iff _).mp hφ _ _) (by positivity)
      _ ≤ Real.sqrt N / 2 * ((Real.sqrt N)⁻¹ * 2) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 1 := by have hne : Real.sqrt N ≠ 0 := hs_pos.ne'; field_simp [hne]

/-- If `φ` depends only on the coordinates in `J : Finset ι`, then
`rademacherScaledPotential N φ` depends only on `J ×ˢ Finset.univ`. -/
theorem dependsOnCoords_rademacherScaledPotential {ι : Type*} {N : ℕ}
    {J : Finset ι} {φ : (ι → ℝ) → ℂ} (hdep : DependsOnCoords J φ) :
    DependsOnCoords (J ×ˢ (Finset.univ : Finset (Fin N))) (rademacherScaledPotential N φ) := by
  rw [dependsOnCoords_iff]
  intro x y hxy
  rw [rademacherScaledPotential_def, rademacherScaledPotential_def]
  congr 1
  refine (dependsOnCoords_iff _ _).mp hdep fun j hj ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hxy (j, k) (Finset.mem_product.mpr ⟨hj, Finset.mem_univ k⟩)]

/-- The product coordinate support `J ×ˢ (Finset.univ : Finset (Fin N))` has cardinality
`J.card * N`. -/
theorem card_prod_univ_fin {ι : Type*} (J : Finset ι) (N : ℕ) :
    (J ×ˢ (Finset.univ : Finset (Fin N))).card = J.card * N := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- Uniform modulus bound `‖rademacherScaledPotential N φ x‖ ≤ (√N / 2) * L` whenever
`‖φ y‖ ≤ L` for all `y`. -/
theorem norm_rademacherScaledPotential_le {ι : Type*} (N : ℕ)
    {φ : (ι → ℝ) → ℂ} {L : ℝ} (hbound : ∀ y : ι → ℝ, ‖φ y‖ ≤ L)
    (x : (ι × Fin N) → SpinSign) :
    ‖rademacherScaledPotential N φ x‖ ≤ (Real.sqrt N / 2) * L := by
  rw [rademacherScaledPotential_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hbound _) (by positivity)

/-- Two-sided modulus bounds for the rescaled Rademacher partition function on
`(ι × Fin N) → SpinSign` for `2 ≤ r`, `1 ≤ c`, `1 ≤ N`, and `‖z‖ ≤ 1 / (6 * c * √r)`. -/
theorem norm_integral_exp_rademacherScaledPotential_bounds
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c N : ℕ} {L : ℝ} {z : ℂ}
    (hr : 2 ≤ r) (hc : 1 ≤ c) (hN : 1 ≤ N)
    (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt r))
    (hlip : ∀ i : κ, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i : κ, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i : κ, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤ c)
    (hL : 0 ≤ L) (hbound : ∀ (i : κ) (y : ι → ℝ), ‖φ i y‖ ≤ L) :
    Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
        Real.cos (Real.pi / (4 * Real.sqrt ((r * N : ℝ) - 1))) ^ (Fintype.card ι * N) ≤
      ‖∫ x : (ι × Fin N) → SpinSign,
        Complex.exp (z * ((2 / Real.sqrt N : ℝ) : ℂ) *
          ∑ i : κ, rademacherScaledPotential N (φ i) x)
        ∂Measure.pi (fun _ ↦ spinSignMeasure)‖ ∧
    ‖∫ x : (ι × Fin N) → SpinSign,
      Complex.exp (z * ((2 / Real.sqrt N : ℝ) : ℂ) *
        ∑ i : κ, rademacherScaledPotential N (φ i) x)
      ∂Measure.pi (fun _ ↦ spinSignMeasure)‖ ≤
      Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hrN_ge : 2 ≤ r * N := by nlinarith
  have hsub_ge : (1 : ℝ) ≤ ((r * N : ℕ) : ℝ) - 1 := by rw [Nat.cast_mul]; nlinarith
  have hsqrt_le : Real.sqrt (((r * N : ℕ) : ℝ) - 1) ≤ Real.sqrt r * Real.sqrt N := by
    rw [← Real.sqrt_mul (by positivity), Nat.cast_mul]
    exact Real.sqrt_le_sqrt (by linarith)
  let zN : ℂ := ((2 / Real.sqrt N : ℝ) : ℂ) * z
  have hzN_norm : ‖zN‖ = (2 / Real.sqrt N) * ‖z‖ := by
    dsimp [zN]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hzN_le : ‖zN‖ ≤ 1 / (3 * (c : ℝ) * Real.sqrt (((r * N : ℕ) : ℝ) - 1)) := by
    have h1 : ‖zN‖ ≤ 1 / (3 * (c : ℝ) * (Real.sqrt r * Real.sqrt N)) := by
      rw [hzN_norm]
      calc (2 / Real.sqrt N) * ‖z‖ ≤ (2 / Real.sqrt N) * (1 / (6 * (c : ℝ) * Real.sqrt r)) :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 1 / (3 * (c : ℝ) * (Real.sqrt r * Real.sqrt N)) := by field_simp [hsN_pos.ne']; ring
    have hden_pos : 0 < 3 * (c : ℝ) * Real.sqrt (((r * N : ℕ) : ℝ) - 1) := by
      have := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < ((r * N : ℕ) : ℝ) - 1); positivity
    exact h1.trans (div_le_div_of_nonneg_left zero_le_one hden_pos
      (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)))
  have hb := norm_integral_exp_sum_bounds_of_isHammingOneLipschitz
    (fun _ : ι × Fin N ↦ spinSignMeasure)
    (fun i : κ ↦ rademacherScaledPotential N (φ i))
    (fun i : κ ↦ J i ×ˢ (Finset.univ : Finset (Fin N)))
    hrN_ge hc hzN_le
    (fun i ↦ measurable_rademacherScaledPotential (hlip i))
    (fun i ↦ isHammingOneLipschitz_rademacherScaledPotential (hlip i))
    (fun i ↦ dependsOnCoords_rademacherScaledPotential (hdep i))
    (fun i ↦ (card_prod_univ_fin (J i) N).symm ▸ Nat.mul_le_mul_right N (hcard i))
    (fun p ↦ by
      have hfilt : (Finset.univ.filter fun i : κ ↦
          p ∈ J i ×ˢ (Finset.univ : Finset (Fin N))) =
          Finset.univ.filter fun i : κ ↦ p.1 ∈ J i := by ext i; simp [Finset.mem_product]
      rw [hfilt]; exact hdeg p.1)
    (mul_nonneg (by positivity) hL)
    (fun i x ↦ norm_rademacherScaledPotential_le N (hbound i) x)
  have hmul_cancel : (2 / Real.sqrt N) * (Real.sqrt N / 2) = 1 := by field_simp [hsN_pos.ne']
  have hexp_eq : ‖zN‖ * (Fintype.card κ : ℝ) * ((Real.sqrt N / 2) * L) =
      ‖z‖ * (Fintype.card κ : ℝ) * L := by
    rw [hzN_norm]
    calc (2 / Real.sqrt N) * ‖z‖ * (Fintype.card κ : ℝ) * ((Real.sqrt N / 2) * L)
        = ((2 / Real.sqrt N) * (Real.sqrt N / 2)) * (‖z‖ * (Fintype.card κ : ℝ) * L) := by ring
      _ = ‖z‖ * (Fintype.card κ : ℝ) * L := by rw [hmul_cancel, one_mul]
  have hint_eq : (fun x : (ι × Fin N) → SpinSign ↦
      Complex.exp (zN * ∑ i : κ, rademacherScaledPotential N (φ i) x)) =
      fun x : (ι × Fin N) → SpinSign ↦
        Complex.exp (z * ((2 / Real.sqrt N : ℝ) : ℂ) *
          ∑ i : κ, rademacherScaledPotential N (φ i) x) := by ext x; dsimp [zN]; ring_nf
  rw [hint_eq, hexp_eq, show -‖zN‖ = -(‖zN‖) by ring,
    show -(‖zN‖) * (Fintype.card κ : ℝ) * ((Real.sqrt N / 2) * L) =
      -(‖zN‖ * (Fintype.card κ : ℝ) * ((Real.sqrt N / 2) * L)) by ring,
    hexp_eq, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hb
  simpa only [neg_mul] using hb

end RademacherScaling

/-! ### 2. Multivariate Rademacher Central Limit Theorem and Scaling-Limit Recovery -/

section MultivariateCLT

private lemma measurePreserving_curry_finset_pi {ι κ α : Type*} [Fintype κ]
    [MeasurableSpace α] (μ : ι × κ → Measure α) [∀ p, IsProbabilityMeasure (μ p)]
    (S : Finset ι) :
    MeasurePreserving (MeasurableEquiv.curry (↥S) κ α)
      (Measure.pi fun p : ↥S × κ ↦ μ (p.1.1, p.2))
      (Measure.pi fun i : ↥S ↦ Measure.pi fun k : κ ↦ μ (i.1, k)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨(MeasurableEquiv.curry (↥(∅ : Finset ι)) κ α).measurable, ?_⟩
    have : IsEmpty (↥(∅ : Finset ι)) := ⟨fun ⟨_, hx⟩ ↦ by simp at hx⟩
    have : IsEmpty (↥(∅ : Finset ι) × κ) := inferInstance
    rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.map_dirac]
    congr 1; funext a; exact isEmptyElim a
  | @insert i₀ S hi₀ ih =>
    let p₁ : ↥(insert i₀ S) → Prop := fun i ↦ i.1 = i₀
    let p₂ : ↥(insert i₀ S) × κ → Prop := fun q ↦ q.1.1 = i₀
    have hsplit_rhs := measurePreserving_piEquivPiSubtypeProd
      (fun i : ↥(insert i₀ S) ↦ Measure.pi fun k : κ ↦ μ (i.1, k)) p₁
    have hsplit_lhs := measurePreserving_piEquivPiSubtypeProd
      (fun q : ↥(insert i₀ S) × κ ↦ μ (q.1.1, q.2)) p₂
    let e_hr : {i : ↥(insert i₀ S) // p₁ i} ≃ Unit :=
      { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨⟨i₀, Finset.mem_insert_self i₀ S⟩, rfl⟩,
        left_inv := fun i ↦ Subtype.ext (Subtype.ext i.2.symm), right_inv := fun _ ↦ rfl }
    let e_tr : {i : ↥(insert i₀ S) // ¬ p₁ i} ≃ ↥S :=
      { toFun := fun i ↦ ⟨i.1.1, (Finset.mem_insert.mp i.1.2).resolve_left i.2⟩,
        invFun := fun i ↦ ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, fun h ↦ hi₀ (h ▸ i.2)⟩,
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
    let e_hl : {q : ↥(insert i₀ S) × κ // p₂ q} ≃ κ :=
      { toFun := fun q ↦ q.1.2,
        invFun := fun k ↦ ⟨(⟨i₀, Finset.mem_insert_self i₀ S⟩, k), rfl⟩,
        left_inv := fun q ↦ Subtype.ext (Prod.ext (Subtype.ext q.2.symm) rfl),
        right_inv := fun _ ↦ rfl }
    let e_tl : {q : ↥(insert i₀ S) × κ // ¬ p₂ q} ≃ ↥S × κ :=
      { toFun := fun q ↦ (⟨q.1.1.1, (Finset.mem_insert.mp q.1.1.2).resolve_left q.2⟩, q.1.2),
        invFun := fun q ↦ ⟨(⟨q.1.1, Finset.mem_insert_of_mem q.1.2⟩, q.2),
          fun h ↦ hi₀ (h ▸ q.1.2)⟩,
        left_inv := fun _ ↦ Subtype.ext (Prod.ext (Subtype.ext rfl) rfl),
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) rfl }
    have h_hr : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : Unit ↦ (κ → α)) e_hr)
        (Measure.pi fun i : {i : ↥(insert i₀ S) // p₁ i} ↦
          Measure.pi fun k : κ ↦ μ (i.1.1, k))
        (Measure.pi fun _ : Unit ↦ Measure.pi fun k : κ ↦ μ (i₀, k)) := by
      refine ⟨(MeasurableEquiv.piCongrLeft _ e_hr).measurable, ?_⟩
      have hmp := measurePreserving_piCongrLeft
        (fun _ : Unit ↦ Measure.pi fun k : κ ↦ μ (i₀, k)) e_hr
      have heq : (fun i : {i : ↥(insert i₀ S) // p₁ i} ↦ Measure.pi fun k : κ ↦ μ (i.1.1, k)) =
          fun _ ↦ Measure.pi fun k : κ ↦ μ (i₀, k) := by ext i; rw [i.2]
      rw [heq]; exact hmp.map_eq
    have h_tr := measurePreserving_piCongrLeft
      (fun i : ↥S ↦ Measure.pi fun k : κ ↦ μ (i.1, k)) e_tr
    have h_hl : MeasurePreserving
        (MeasurableEquiv.piCongrLeft (fun _ : κ ↦ α) e_hl)
        (Measure.pi fun q : {q : ↥(insert i₀ S) × κ // p₂ q} ↦ μ (q.1.1.1, q.1.2))
        (Measure.pi fun k : κ ↦ μ (i₀, k)) := by
      refine ⟨(MeasurableEquiv.piCongrLeft _ e_hl).measurable, ?_⟩
      have hmp := measurePreserving_piCongrLeft (fun k : κ ↦ μ (i₀, k)) e_hl
      have heq : (fun q : {q : ↥(insert i₀ S) × κ // p₂ q} ↦ μ (q.1.1.1, q.1.2)) =
          fun q ↦ μ (i₀, q.1.2) := by ext q; rw [q.2]
      rw [heq]; exact hmp.map_eq
    have h_tl := measurePreserving_piCongrLeft (fun q : ↥S × κ ↦ μ (q.1.1, q.2)) e_tl
    have h_mid :=
      ((h_hr.symm _).comp (measurePreserving_piUnique
        (fun _ : Unit ↦ Measure.pi fun k : κ ↦ μ (i₀, k))).symm).prod
        ((h_tr.symm _).comp ih)
    have hcomp := (hsplit_rhs.symm _).comp (h_mid.comp ((h_hl.prod h_tl).comp hsplit_lhs))
    refine ⟨(MeasurableEquiv.curry (↥(insert i₀ S)) κ α).measurable, ?_⟩
    have hfun : (⇑(MeasurableEquiv.curry (↥(insert i₀ S)) κ α)) =
        (⇑(MeasurableEquiv.piEquivPiSubtypeProd
          (fun _ : ↥(insert i₀ S) ↦ (κ → α)) p₁).symm) ∘
        (fun z : (κ → α) × (↥S × κ → α) ↦
          ((MeasurableEquiv.piCongrLeft (fun _ : Unit ↦ (κ → α)) e_hr).symm (fun _ : Unit ↦ z.1),
            (MeasurableEquiv.piCongrLeft (fun _ : ↥S ↦ (κ → α)) e_tr).symm
              (MeasurableEquiv.curry (↥S) κ α z.2))) ∘
        (Prod.map (⇑(MeasurableEquiv.piCongrLeft (fun _ : κ ↦ α) e_hl))
          (⇑(MeasurableEquiv.piCongrLeft (fun _ : ↥S × κ ↦ α) e_tl))) ∘
        (⇑(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥(insert i₀ S) × κ ↦ α) p₂)) := by
      ext f i k
      by_cases hi : i.1 = i₀
      · have hp : p₁ i := hi
        suffices f (i, k) = f (⟨i₀, Finset.mem_insert_self i₀ S⟩, k) by
          simpa [Function.comp_apply, MeasurableEquiv.curry,
            MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piCongrLeft,
            Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_apply, hp, e_hr, e_hl]
        have hi' : i = ⟨i₀, Finset.mem_insert_self i₀ S⟩ := Subtype.ext hi
        rw [hi']
      · have hp : ¬ p₁ i := hi
        simp [Function.comp_apply, MeasurableEquiv.curry,
          MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, MeasurableEquiv.piCongrLeft,
          Equiv.piCongrLeft_symm_apply, Equiv.piCongrLeft_apply, hp, e_tr, e_tl]
    rw [hfun]; exact hcomp.map_eq

private lemma measurePreserving_curry_pi {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (μ : ι × κ → Measure α) [∀ p, IsProbabilityMeasure (μ p)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ α)
      (Measure.pi μ) (Measure.pi fun i : ι ↦ Measure.pi fun k : κ ↦ μ (i, k)) := by
  let e₁ : (↥(Finset.univ : Finset ι) × κ) ≃ (ι × κ) :=
    (Equiv.subtypeUnivEquiv Finset.mem_univ).prodCongr (Equiv.refl κ)
  let e₂ : ↥(Finset.univ : Finset ι) ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
  have hcomp :=
    (measurePreserving_piCongrLeft (fun i : ι ↦ Measure.pi fun k : κ ↦ μ (i, k)) e₂).comp
      ((measurePreserving_curry_finset_pi μ Finset.univ).comp
        ((measurePreserving_piCongrLeft μ e₁).symm _))
  refine ⟨(MeasurableEquiv.curry ι κ α).measurable, ?_⟩
  have hfun : (⇑(MeasurableEquiv.curry ι κ α)) =
      (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι ↦ (κ → α)) e₂)) ∘
      (⇑(MeasurableEquiv.curry (↥(Finset.univ : Finset ι)) κ α)) ∘
      (⇑(MeasurableEquiv.piCongrLeft (fun _ : ι × κ ↦ α) e₁).symm) := by
    ext f i k
    simp [Function.comp_apply, MeasurableEquiv.curry, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply, Equiv.piCongrLeft_symm_apply, e₁, e₂]
  rw [hfun]; exact hcomp.map_eq

private noncomputable def rademacherSumLaw (N : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)).map
    (fun v : Fin N → ℝ ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, v k)

private instance instIsProbabilityMeasureRademacherSumLaw (N : ℕ) :
    IsProbabilityMeasure (rademacherSumLaw N) := by
  have hm : Measurable (fun v : Fin N → ℝ ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, v k) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
  exact ⟨by rw [rademacherSumLaw, Measure.map_apply hm MeasurableSet.univ]; simp⟩

private lemma integral_rademacherSumLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) {g : ℝ → E} (hg : StronglyMeasurable g) :
    ∫ t : ℝ, g t ∂rademacherSumLaw N =
      ∫ v : Fin N → ℝ, g ((Real.sqrt N)⁻¹ * ∑ k : Fin N, v k)
        ∂Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) := by
  have hm : Measurable (fun v : Fin N → ℝ ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, v k) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
  exact integral_map hm.aemeasurable hg.aestronglyMeasurable

private lemma integrable_sq_and_integral_sq_rademacherSum_le_one (N : ℕ) :
    Integrable (fun v : Fin N → ℝ ↦ ((Real.sqrt N)⁻¹ * ∑ k : Fin N, v k) ^ 2)
      (Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)) ∧
    ∫ v : Fin N → ℝ, ((Real.sqrt N)⁻¹ * ∑ k : Fin N, v k) ^ 2
      ∂Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let μ : Measure (Fin N → ℝ) :=
      Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)
    have hint_sq : ∀ k : Fin N, Integrable (fun v : Fin N → ℝ ↦ v k ^ 2) μ := fun k ↦
      (measurePreserving_eval (fun _ : Fin N ↦
        TauCeti.Probability.rademacherMeasure) k).integrable_comp_of_integrable
        (TauCeti.Probability.integrable_rademacherMeasure (fun t : ℝ ↦ t ^ 2))
    have hint_pair : ∀ (k l : Fin N), Integrable (fun v : Fin N → ℝ ↦ v k * v l) μ := fun k l ↦
      (((hint_sq k).add (hint_sq l)).div_const 2).mono'
        (((measurable_pi_apply k).mul (measurable_pi_apply l)).aestronglyMeasurable)
        (ae_of_all _ fun v ↦ by
          simp only [Real.norm_eq_abs, Pi.add_apply]
          have h1 : 0 ≤ (|v k| - |v l|) ^ 2 := sq_nonneg _
          have h2 : |v k * v l| = |v k| * |v l| := abs_mul _ _
          have h3 : |v k| ^ 2 = v k ^ 2 := sq_abs _
          have h4 : |v l| ^ 2 = v l ^ 2 := sq_abs _
          nlinarith)
    have hindep : iIndepFun (fun (k : Fin N) (v : Fin N → ℝ) ↦ v k) μ :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hpair_eq : ∀ (k l : Fin N),
        ∫ v : Fin N → ℝ, v k * v l ∂μ = if k = l then 1 else 0 := by
      intro k l
      by_cases hkl : k = l
      · subst hkl
        simp only [↓reduceIte]
        have hmp := measurePreserving_eval (fun _ : Fin N ↦
          TauCeti.Probability.rademacherMeasure) k
        have hmeas_eval : Measurable (Function.eval k : (Fin N → ℝ) → ℝ) := measurable_pi_apply k
        have hmeas_sq : Measurable (fun t : ℝ ↦ t ^ 2) := measurable_id.pow_const 2
        have hev : ∫ v : Fin N → ℝ, v k ^ 2 ∂μ =
            ∫ t : ℝ, t ^ 2 ∂(μ.map (Function.eval k)) :=
          (integral_map hmeas_eval.aemeasurable hmeas_sq.aestronglyMeasurable).symm
        simp_rw [← sq]
        rw [hev, hmp.map_eq]
        exact TauCeti.Probability.integral_pow_rademacherMeasure 2
      · simp only [hkl, ↓reduceIte]
        have hmul := (hindep.indepFun hkl).integral_mul_eq_mul_integral
          (measurable_pi_apply k).aestronglyMeasurable
          (measurable_pi_apply l).aestronglyMeasurable
        simp only [Pi.mul_apply] at hmul
        have hk0 : ∫ v : Fin N → ℝ, v k ∂μ = 0 := by
          have hmp := measurePreserving_eval (fun _ : Fin N ↦
            TauCeti.Probability.rademacherMeasure) k
          have hmeas_eval : Measurable (Function.eval k : (Fin N → ℝ) → ℝ) := measurable_pi_apply k
          have hmeas_id : Measurable (fun t : ℝ ↦ t) := measurable_id
          have hev : ∫ v : Fin N → ℝ, v k ∂μ =
              ∫ t : ℝ, t ∂(μ.map (Function.eval k)) :=
            (integral_map hmeas_eval.aemeasurable hmeas_id.aestronglyMeasurable).symm
          rw [hev, hmp.map_eq]
          exact TauCeti.Probability.integral_id_rademacherMeasure
        rw [hmul, hk0, zero_mul]
    have hsum_eq : (fun v : Fin N → ℝ ↦ ((Real.sqrt N)⁻¹ * ∑ k : Fin N, v k) ^ 2) =
        fun v : Fin N → ℝ ↦
          ((Real.sqrt N)⁻¹) ^ 2 * ∑ k : Fin N, ∑ l : Fin N, v k * v l := by
      ext v; rw [mul_pow, sq (∑ k : Fin N, v k), Finset.sum_mul_sum]
    have hint_all :
        Integrable (fun v : Fin N → ℝ ↦ ((Real.sqrt N)⁻¹ * ∑ k : Fin N, v k) ^ 2) μ := by
      rw [hsum_eq]
      exact (integrable_finsetSum _ fun k _ ↦
        integrable_finsetSum _ fun l _ ↦ hint_pair k l).const_mul _
    refine ⟨hint_all, ?_⟩
    rw [hsum_eq, integral_const_mul, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun l _ ↦ hint_pair k l]
    simp_rw [integral_finsetSum _ fun l _ ↦ hint_pair _ l, hpair_eq]
    have hsum1 : (∑ k : Fin N, ∑ l : Fin N, if k = l then (1 : ℝ) else 0) = (N : ℝ) := by simp
    rw [hsum1, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact (inv_mul_cancel₀ (Nat.cast_pos.mpr hN).ne').le

private lemma rademacherSumLaw_real_compl_Icc_le (N : ℕ) {M : ℝ} (hM : 0 < M) :
    (rademacherSumLaw N).real (Set.Icc (-M) M)ᶜ ≤ 1 / M ^ 2 := by
  let μ : Measure (Fin N → ℝ) :=
    Measure.pi (fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)
  let S : (Fin N → ℝ) → ℝ := fun v ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, v k
  have hS_meas : Measurable S :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
  obtain ⟨hint_sq, hsq_le⟩ := integrable_sq_and_integral_sq_rademacherSum_le_one N
  have hmap_real : (rademacherSumLaw N).real (Set.Icc (-M) M)ᶜ =
      μ.real (S ⁻¹' (Set.Icc (-M) M)ᶜ) := by
    dsimp only [rademacherSumLaw, S]
    rw [measureReal_def, Measure.map_apply hS_meas measurableSet_Icc.compl]; rfl
  have hsub : S ⁻¹' (Set.Icc (-M) M)ᶜ ⊆ {v : Fin N → ℝ | M ^ 2 ≤ (S v) ^ 2} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hv
    have habs : M ≤ |S v| := by
      rcases hv with hlt | hgt
      · exact (lt_neg.mp hlt).le.trans (neg_le_abs _)
      · exact hgt.le.trans (le_abs_self _)
    calc M ^ 2 ≤ |S v| ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hM, abs_abs])
      _ = (S v) ^ 2 := sq_abs _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun v ↦ sq_nonneg (S v)) hint_sq (M ^ 2)
  rw [hmap_real]
  have hmono : μ.real (S ⁻¹' (Set.Icc (-M) M)ᶜ) ≤ μ.real {v : Fin N → ℝ | M ^ 2 ≤ (S v) ^ 2} :=
    measureReal_mono hsub
  have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM
  rw [le_div_iff₀' hM2_pos]
  exact (mul_le_mul_of_nonneg_left hmono hM2_pos.le).trans (hmarkov.trans hsq_le)

private lemma condExpFinset_prob_norm_le {ι : Type*} [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι)
    {F : (ι → ℝ) → ℂ} {C : ℝ} (hFc : Continuous F) (hFb : ∀ y : ι → ℝ, ‖F y‖ ≤ C)
    (x : ι → ℝ) :
    ‖condExpFinset μ S F x‖ ≤ C := by
  have hupd_cont : Continuous (fun w : ∀ j : S, ℝ ↦ Function.updateFinset x S w) :=
    continuous_pi_iff.mpr fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [Function.updateFinset_def, hj, ↓reduceDIte]; exact continuous_apply (⟨j, hj⟩ : S)
      · simp only [Function.updateFinset_def, hj, ↓reduceDIte]; exact continuous_const
  have hint : Integrable (fun w : ∀ j : S, ℝ ↦ F (Function.updateFinset x S w))
      (Measure.pi fun j : S ↦ μ j) :=
    Integrable.of_bound (hFc.comp hupd_cont).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hFb _)
  rw [condExpFinset_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa using integral_mono hint.norm (integrable_const C) fun _ ↦ hFb _

private lemma condExpFinset_prob_update_lip {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] (S : Finset ι)
    {F : (ι → ℝ) → ℂ} {C K : ℝ} (hFc : Continuous F) (hFb : ∀ y : ι → ℝ, ‖F y‖ ≤ C)
    (hFlip : ∀ y₁ y₂ : ι → ℝ, ‖F y₁ - F y₂‖ ≤ K * ∑ j : ι, |y₁ j - y₂ j|)
    (x : ι → ℝ) {j₀ : ι} (hj₀ : j₀ ∉ S) (t₁ t₂ : ℝ) :
    ‖condExpFinset μ S F (Function.update x j₀ t₁) -
      condExpFinset μ S F (Function.update x j₀ t₂)‖ ≤ K * |t₁ - t₂| := by
  have hupd_cont (z : ι → ℝ) : Continuous (fun w : ∀ j : S, ℝ ↦ Function.updateFinset z S w) :=
    continuous_pi_iff.mpr fun j ↦ by
      by_cases hj : j ∈ S
      · simp only [Function.updateFinset_def, hj, ↓reduceDIte]; exact continuous_apply (⟨j, hj⟩ : S)
      · simp only [Function.updateFinset_def, hj, ↓reduceDIte]; exact continuous_const
  have hint (z : ι → ℝ) : Integrable (fun w : ∀ j : S, ℝ ↦ F (Function.updateFinset z S w))
      (Measure.pi fun j : S ↦ μ j) :=
    Integrable.of_bound (hFc.comp (hupd_cont z)).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hFb _)
  rw [condExpFinset_def, condExpFinset_def,
    ← integral_sub (hint (Function.update x j₀ t₁)) (hint (Function.update x j₀ t₂))]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ w : ∀ j : S, ℝ,
      ‖F (Function.updateFinset (Function.update x j₀ t₁) S w) -
        F (Function.updateFinset (Function.update x j₀ t₂) S w)‖ ≤ K * |t₁ - t₂| := fun w ↦ by
    have hsum_le : ∑ j : ι,
        |Function.updateFinset (Function.update x j₀ t₁) S w j -
          Function.updateFinset (Function.update x j₀ t₂) S w j| ≤ |t₁ - t₂| := by
      have h1 : ∑ j : ι,
          |Function.updateFinset (Function.update x j₀ t₁) S w j -
            Function.updateFinset (Function.update x j₀ t₂) S w j| ≤
          ∑ j : ι, (if j = j₀ then |t₁ - t₂| else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hjS : j ∈ S
        · simp only [Function.updateFinset_def, hjS, ↓reduceDIte, sub_self, abs_zero]
          exact ite_nonneg (abs_nonneg _) le_rfl
        · by_cases hjj₀ : j = j₀
          · subst hjj₀; simp [Function.updateFinset_def, hjS]
          · simp [Function.updateFinset_def, hjS, hjj₀]
      exact h1.trans_eq (by simp)
    have hsum_eq : ∑ j : ι,
        |Function.updateFinset (Function.update x j₀ t₁) S w j -
          Function.updateFinset (Function.update x j₀ t₂) S w j| = |t₁ - t₂| := by
      refine le_antisymm hsum_le ?_
      have hat : |t₁ - t₂| = |Function.updateFinset (Function.update x j₀ t₁) S w j₀ -
          Function.updateFinset (Function.update x j₀ t₂) S w j₀| := by
        simp [Function.updateFinset_def, hj₀]
      rw [hat]
      exact Finset.single_le_sum
        (f := fun j : ι ↦ |Function.updateFinset (Function.update x j₀ t₁) S w j -
          Function.updateFinset (Function.update x j₀ t₂) S w j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j₀)
    exact (hFlip _ _).trans_eq (by rw [hsum_eq])
  simpa using integral_mono ((hint _).sub (hint _)).norm (integrable_const _) hpt

private lemma tendsto_condExpFinset_rademacherSumLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℂ} {C K : ℝ} (hFb : ∀ y : ι → ℝ, ‖F y‖ ≤ C)
    (hFlip : ∀ y₁ y₂ : ι → ℝ, ‖F y₁ - F y₂‖ ≤ K * ∑ j : ι, |y₁ j - y₂ j|)
    (S : Finset ι) (x : ι → ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ condExpFinset (fun _ : ι ↦ rademacherSumLaw N) S F x)
      Filter.atTop
      (nhds (condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S F x)) := by
  have hC : 0 ≤ C := (norm_nonneg (F 0)).trans (hFb 0)
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  have hKK' : K ≤ K' := le_max_left K 0
  have hFc : Continuous F := by
    rw [Metric.continuous_iff]
    intro y₀ ε hε
    let B : ℝ := (K' + 1) * ((Fintype.card ι : ℝ) + 1)
    have hB : 0 < B := by positivity
    refine ⟨ε / B, div_pos hε hB, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsum : ∑ j : ι, |y j - y₀ j| ≤ (Fintype.card ι : ℝ) * ‖y - y₀‖ := by
      calc ∑ j : ι, |y j - y₀ j| ≤ ∑ _j : ι, ‖y - y₀‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm (y - y₀) j
        _ = (Fintype.card ι : ℝ) * ‖y - y₀‖ := by simp [nsmul_eq_mul]
    calc ‖F y - F y₀‖ ≤ K * ∑ j : ι, |y j - y₀ j| := hFlip y y₀
      _ ≤ K' * ∑ j : ι, |y j - y₀ j| :=
          mul_le_mul_of_nonneg_right hKK' (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ K' * ((Fintype.card ι : ℝ) * ‖y - y₀‖) := mul_le_mul_of_nonneg_left hsum hK'
      _ = (K' * (Fintype.card ι : ℝ)) * ‖y - y₀‖ := by ring
      _ ≤ B * ‖y - y₀‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith) (norm_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hy hB
      _ = ε := mul_div_cancel₀ ε hB.ne'
  induction S using Finset.induction_on generalizing x with
  | empty => simp [condExpFinset_empty]
  | @insert j₀ S hj₀ ih =>
    have hins (μ : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
        condExpFinset μ (insert j₀ S) F x =
          ∫ v : ℝ, condExpFinset μ S F (Function.update x j₀ v) ∂μ j₀ := by
      have hupd : Continuous (fun w : ∀ j : ↥(insert j₀ S), ℝ ↦
          Function.updateFinset x (insert j₀ S) w) :=
        continuous_pi_iff.mpr fun j ↦ by
          by_cases hj : j ∈ insert j₀ S
          · simp only [Function.updateFinset_def, hj, ↓reduceDIte]
            exact continuous_apply (⟨j, hj⟩ : ↥(insert j₀ S))
          · simp only [Function.updateFinset_def, hj, ↓reduceDIte]; exact continuous_const
      exact condExpFinset_insert μ hj₀
        (Integrable.of_bound (hFc.comp hupd).aestronglyMeasurable C (ae_of_all _ fun _ ↦ hFb _))
    simp_rw [hins]
    let gN : ℕ → ℝ → ℂ := fun N t ↦
      condExpFinset (fun _ : ι ↦ rademacherSumLaw N) S F (Function.update x j₀ t)
    let g : ℝ → ℂ := fun t ↦
      condExpFinset (fun _ : ι ↦ gaussianReal 0 1) S F (Function.update x j₀ t)
    have hg_lip : ∀ t₁ t₂ : ℝ, ‖g t₁ - g t₂‖ ≤ K' * |t₁ - t₂| := fun t₁ t₂ ↦
      (condExpFinset_prob_update_lip (fun _ : ι ↦ gaussianReal 0 1) S hFc hFb hFlip x hj₀ t₁
        t₂).trans (mul_le_mul_of_nonneg_right hKK' (abs_nonneg _))
    have hgN_lip : ∀ (N : ℕ) (t₁ t₂ : ℝ), ‖gN N t₁ - gN N t₂‖ ≤ K' * |t₁ - t₂| := fun N t₁ t₂ ↦
      (condExpFinset_prob_update_lip (fun _ : ι ↦ rademacherSumLaw N) S hFc hFb hFlip x hj₀ t₁
        t₂).trans (mul_le_mul_of_nonneg_right hKK' (abs_nonneg _))
    have hg_cont : Continuous g := by
      rw [Metric.continuous_iff]; intro t₀ ε hε
      refine ⟨ε / (K' + 1), div_pos hε (by positivity), fun t ht ↦ ?_⟩
      rw [dist_eq_norm, Real.norm_eq_abs] at ht; rw [dist_eq_norm]
      calc ‖g t - g t₀‖ ≤ K' * |t - t₀| := hg_lip t t₀
        _ ≤ (K' + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (K' + 1) * (ε / (K' + 1)) := mul_lt_mul_of_pos_left ht (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hg_bound : ∀ t : ℝ, ‖g t‖ ≤ C := fun _ ↦
      condExpFinset_prob_norm_le (fun _ : ι ↦ gaussianReal 0 1) S hFc hFb _
    have hgN_bound : ∀ (N : ℕ) (t : ℝ), ‖gN N t‖ ≤ C := fun N _ ↦
      condExpFinset_prob_norm_le (fun _ : ι ↦ rademacherSumLaw N) S hFc hFb _
    have h1d : Tendsto (fun N : ℕ ↦ ∫ t : ℝ, g t ∂rademacherSumLaw N) atTop
        (𝓝 (∫ t : ℝ, g t ∂gaussianReal 0 1)) :=
      (tendsto_integral_rademacher_inv_sqrt_mul_sum hg_cont hg_bound).congr fun N ↦
        (integral_rademacherSumLaw N hg_cont.stronglyMeasurable).symm
    have hdiff_zero : Tendsto
        (fun N : ℕ ↦ (∫ t : ℝ, gN N t ∂rademacherSumLaw N) - ∫ t : ℝ, g t ∂rademacherSumLaw N)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let M : ℝ := max 1 (Real.sqrt (8 * C / ε + 1))
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM_sq : 8 * C / ε + 1 ≤ M ^ 2 := by
        have hsqrt_le : Real.sqrt (8 * C / ε + 1) ≤ M := le_max_right _ _
        calc 8 * C / ε + 1 = Real.sqrt (8 * C / ε + 1) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hM_pos])
      have htail_lt : 2 * C * (1 / M ^ 2) < ε / 2 := by
        have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
        rw [mul_one_div, div_lt_iff₀ hM2_pos]
        have hdiv : 8 * C / ε < M ^ 2 := by linarith
        rw [div_lt_iff₀ hε] at hdiv; linarith
      let δ : ℝ := ε / (6 * (K' + 1))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * M / δ)
      have hm_pos : 0 < (m : ℝ) := lt_trans (by positivity) hm
      let step : ℝ := 2 * M / (m : ℝ)
      have hstep_pos : 0 < step := by positivity
      have hstep_lt : step < δ := by
        dsimp [step]; rw [div_lt_iff₀ hm_pos]; rw [div_lt_iff₀ hδ_pos] at hm; linarith
      let pt : ℕ → ℝ := fun k ↦ -M + (k : ℝ) * step
      have hev : ∀ᶠ N in (atTop : Filter ℕ),
          ∀ k ∈ Finset.range (m + 1), ‖gN N (pt k) - g (pt k)‖ < ε / 6 := by
        rw [Filter.eventually_all_finset]; intro k _
        have hpt_lim := Metric.tendsto_nhds.mp (ih (Function.update x j₀ (pt k))) (ε / 6)
          (by positivity)
        filter_upwards [hpt_lim] with N hN; simpa [dist_eq_norm, gN, g] using hN
      filter_upwards [hev] with N hN
      rw [dist_zero_right]
      have hgN_cont : Continuous (gN N) := by
        rw [Metric.continuous_iff]; intro t₀ η hη
        refine ⟨η / (K' + 1), div_pos hη (by positivity), fun t ht ↦ ?_⟩
        rw [dist_eq_norm, Real.norm_eq_abs] at ht; rw [dist_eq_norm]
        calc ‖gN N t - gN N t₀‖ ≤ K' * |t - t₀| := hgN_lip N t t₀
          _ ≤ (K' + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (K' + 1) * (η / (K' + 1)) := mul_lt_mul_of_pos_left ht (by positivity)
          _ = η := mul_div_cancel₀ η (by positivity)
      have hint_gN : Integrable (gN N) (rademacherSumLaw N) :=
        Integrable.of_bound hgN_cont.aestronglyMeasurable C (ae_of_all _ (hgN_bound N))
      have hint_g : Integrable g (rademacherSumLaw N) :=
        Integrable.of_bound hg_cont.aestronglyMeasurable C (ae_of_all _ hg_bound)
      rw [← integral_sub hint_gN hint_g]
      have hsplit :=
        integral_add_compl (measurableSet_Icc (a := -M) (b := M)) (hint_gN.sub hint_g).norm
      have hbulk : ∫ t in Set.Icc (-M) M, ‖gN N t - g t‖ ∂rademacherSumLaw N ≤ ε / 2 := by
        have hpt_Icc : ∀ t ∈ Set.Icc (-M) M, ‖gN N t - g t‖ ≤ ε / 2 := by
          intro t ht
          have hs_nn : 0 ≤ (t + M) / step := div_nonneg (by linarith [ht.1]) hstep_pos.le
          let k : ℕ := Nat.floor ((t + M) / step)
          have hk_le_s : (k : ℝ) ≤ (t + M) / step := Nat.floor_le hs_nn
          have hs_lt_k1 : (t + M) / step < (k : ℝ) + 1 := Nat.lt_floor_add_one _
          have hk_le_m : k ≤ m := by
            have hle_m : (k : ℝ) ≤ (m : ℝ) := by
              refine hk_le_s.trans ?_; rw [div_le_iff₀ hstep_pos]
              have : (m : ℝ) * step = 2 * M := by dsimp [step]; field_simp [hm_pos.ne']
              linarith [ht.2]
            exact_mod_cast hle_m
          have hdist_pt : |t - pt k| ≤ δ := by
            dsimp [pt]
            have h1 : 0 ≤ t - (-M + (k : ℝ) * step) := by
              rw [le_div_iff₀ hstep_pos] at hk_le_s; linarith
            have h2 : t - (-M + (k : ℝ) * step) ≤ step := by
              rw [div_lt_iff₀ hstep_pos] at hs_lt_k1; linarith
            rw [abs_of_nonneg h1]; exact h2.trans hstep_lt.le
          have hgrid := hN k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_m))
          have hKδ : K' * δ ≤ ε / 6 := by
            dsimp [δ]
            rw [show K' * (ε / (6 * (K' + 1))) = (K' / (K' + 1)) * (ε / 6) by field_simp]
            have hfrac : K' / (K' + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
            nlinarith
          calc ‖gN N t - g t‖ =
              ‖(gN N t - gN N (pt k)) + (gN N (pt k) - g (pt k)) + (g (pt k) - g t)‖ := by ring_nf
            _ ≤ ‖gN N t - gN N (pt k)‖ + ‖gN N (pt k) - g (pt k)‖ + ‖g (pt k) - g t‖ :=
                (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
            _ ≤ K' * |t - pt k| + ε / 6 + K' * |pt k - t| := by
                gcongr
                · exact hgN_lip N t (pt k)
                · exact hg_lip (pt k) t
            _ ≤ K' * δ + ε / 6 + K' * δ := by rw [abs_sub_comm (pt k) t]; gcongr
            _ ≤ ε / 2 := by linarith
        have hreal_le_one : (rademacherSumLaw N).real (Set.Icc (-M) M) ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
        calc ∫ t in Set.Icc (-M) M, ‖gN N t - g t‖ ∂rademacherSumLaw N
            ≤ ∫ _t in Set.Icc (-M) M, (ε / 2) ∂rademacherSumLaw N :=
              setIntegral_mono_on (hint_gN.sub hint_g).norm.integrableOn
                (integrable_const _) measurableSet_Icc hpt_Icc
          _ = (rademacherSumLaw N).real (Set.Icc (-M) M) * (ε / 2) := by simp
          _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hreal_le_one (by positivity)
          _ = ε / 2 := one_mul _
      have htail : ∫ t in (Set.Icc (-M) M)ᶜ, ‖gN N t - g t‖ ∂rademacherSumLaw N < ε / 2 := by
        calc ∫ t in (Set.Icc (-M) M)ᶜ, ‖gN N t - g t‖ ∂rademacherSumLaw N
            ≤ ∫ _t in (Set.Icc (-M) M)ᶜ, (2 * C) ∂rademacherSumLaw N :=
              setIntegral_mono_on (hint_gN.sub hint_g).norm.integrableOn
                (integrable_const _) measurableSet_Icc.compl fun t _ ↦
                (norm_sub_le _ _).trans (by linarith [hgN_bound N t, hg_bound t])
          _ = (rademacherSumLaw N).real (Set.Icc (-M) M)ᶜ * (2 * C) := by simp
          _ ≤ (1 / M ^ 2) * (2 * C) :=
              mul_le_mul_of_nonneg_right (rademacherSumLaw_real_compl_Icc_le N hM_pos)
                (by positivity)
          _ = 2 * C * (1 / M ^ 2) := by ring
          _ < ε / 2 := htail_lt
      calc ‖∫ t : ℝ, (gN N t - g t) ∂rademacherSumLaw N‖
          ≤ ∫ t : ℝ, ‖gN N t - g t‖ ∂rademacherSumLaw N := norm_integral_le_integral_norm _
        _ = (∫ t in Set.Icc (-M) M, ‖gN N t - g t‖ ∂rademacherSumLaw N) +
              ∫ t in (Set.Icc (-M) M)ᶜ, ‖gN N t - g t‖ ∂rademacherSumLaw N := hsplit.symm
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hbulk htail
        _ = ε := add_halves ε
    simpa [gN, g] using hdiff_zero.add h1d

/-- Multivariate Rademacher Central Limit Theorem for bounded `ℓ¹`-Lipschitz complex test
functions `F : (ι → ℝ) → ℂ` on normalized block sums of uniform `±1` spins. -/
theorem tendsto_integral_rademacherScaled_stdGaussianPi {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℂ} {C K : ℝ} (hFb : ∀ y : ι → ℝ, ‖F y‖ ≤ C)
    (hFlip : ∀ y₁ y₂ : ι → ℝ, ‖F y₁ - F y₂‖ ≤ K * ∑ j : ι, |y₁ j - y₂ j|) :
    Filter.Tendsto
      (fun N : ℕ ↦
        ∫ x : (ι × Fin N) → SpinSign,
          F (fun j : ι ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ))
          ∂Measure.pi (fun _ ↦ spinSignMeasure))
      Filter.atTop
      (nhds (∫ y : ι → ℝ, F y ∂stdGaussianPi ι)) := by
  classical
  have hFc : Continuous F := by
    rw [Metric.continuous_iff]; intro y₀ ε hε
    let B : ℝ := (max K 0 + 1) * ((Fintype.card ι : ℝ) + 1)
    have hB : 0 < B := by positivity
    refine ⟨ε / B, div_pos hε hB, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsum : ∑ j : ι, |y j - y₀ j| ≤ (Fintype.card ι : ℝ) * ‖y - y₀‖ := by
      calc ∑ j : ι, |y j - y₀ j| ≤ ∑ _j : ι, ‖y - y₀‖ :=
            Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm (y - y₀) j
        _ = (Fintype.card ι : ℝ) * ‖y - y₀‖ := by simp [nsmul_eq_mul]
    calc ‖F y - F y₀‖ ≤ K * ∑ j : ι, |y j - y₀ j| := hFlip y y₀
      _ ≤ max K 0 * ∑ j : ι, |y j - y₀ j| :=
          mul_le_mul_of_nonneg_right (le_max_left K 0) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      _ ≤ max K 0 * ((Fintype.card ι : ℝ) * ‖y - y₀‖) :=
          mul_le_mul_of_nonneg_left hsum (le_max_right K 0)
      _ = (max K 0 * (Fintype.card ι : ℝ)) * ‖y - y₀‖ := by ring
      _ ≤ B * ‖y - y₀‖ := mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith) (norm_nonneg _)
      _ < B * (ε / B) := mul_lt_mul_of_pos_left hy hB
      _ = ε := mul_div_cancel₀ ε hB.ne'
  have hlim := tendsto_condExpFinset_rademacherSumLaw hFb hFlip Finset.univ (0 : ι → ℝ)
  rw [condExpFinset_univ, ← stdGaussianPi_def] at hlim
  refine hlim.congr fun N ↦ ?_
  rw [condExpFinset_univ]
  let hsum : (Fin N → ℝ) → ℝ := fun v ↦ (Real.sqrt N)⁻¹ * ∑ k : Fin N, v k
  have hhsum : Measurable hsum :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_pi_apply k)
  let φ₁ : (ι → Fin N → ℝ) → (ι → ℝ) := fun ω j ↦ hsum (ω j)
  have hmp1 : MeasurePreserving φ₁
      (Measure.pi fun _ : ι ↦ Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)
      (Measure.pi fun _ : ι ↦ rademacherSumLaw N) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨hhsum, rfl⟩
  have hmp2 := measurePreserving_curry_pi
    (fun _ : ι × Fin N ↦ TauCeti.Probability.rademacherMeasure)
  let φ₃ : ((ι × Fin N) → SpinSign) → ((ι × Fin N) → ℝ) := fun x p ↦ (x p : ℝ)
  have hmp3 : MeasurePreserving φ₃
      (Measure.pi fun _ : ι × Fin N ↦ spinSignMeasure)
      (Measure.pi fun _ : ι × Fin N ↦ TauCeti.Probability.rademacherMeasure) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_coe_spinSignMeasure
  rw [← hmp1.map_eq, integral_map hmp1.measurable.aemeasurable hFc.aestronglyMeasurable,
    ← hmp2.integral_comp' (fun y : ι → Fin N → ℝ ↦ F (φ₁ y)), ← hmp3.map_eq]
  exact integral_map hmp3.measurable.aemeasurable
    (hFc.measurable.comp
      (hmp1.measurable.comp (MeasurableEquiv.curry ι (Fin N) ℝ).measurable)).aestronglyMeasurable

/-- Recovery of the two-sided Gaussian partition function modulus bounds on
`‖z‖ ≤ 1 / (6 * c * √r)` as the `N → ∞` Rademacher scaling limit. -/
theorem norm_integral_exp_sum_bounds_stdGaussianPi_of_scaling_limit
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {φ : κ → (ι → ℝ) → ℂ} {J : κ → Finset ι} {r c : ℕ} {L : ℝ} {z : ℂ}
    (hr : 2 ≤ r) (hc : 1 ≤ c)
    (hz : ‖z‖ ≤ 1 / (6 * (c : ℝ) * Real.sqrt r))
    (hlip : ∀ i : κ, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i : κ, DependsOnCoords (J i) (φ i))
    (hcard : ∀ i : κ, (J i).card ≤ r)
    (hdeg : ∀ j : ι, (Finset.univ.filter fun i : κ ↦ j ∈ J i).card ≤ c)
    (hL : 0 ≤ L) (hbound : ∀ (i : κ) (y : ι → ℝ), ‖φ i y‖ ≤ L) :
    Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
        Real.exp (-Real.pi ^ 2 * (Fintype.card ι : ℝ) / (32 * (r : ℝ))) ≤
      ‖∫ y : ι → ℝ, Complex.exp (z * ∑ i : κ, φ i y) ∂stdGaussianPi ι‖ ∧
    ‖∫ y : ι → ℝ, Complex.exp (z * ∑ i : κ, φ i y) ∂stdGaussianPi ι‖ ≤
      Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := by
  classical
  let F : (ι → ℝ) → ℂ := fun y ↦ Complex.exp (z * ∑ i : κ, φ i y)
  let M : ℝ := ‖z‖ * (Fintype.card κ : ℝ) * L
  have hM_nn : 0 ≤ M := by positivity
  have hre_le : ∀ y : ι → ℝ, (z * ∑ i : κ, φ i y).re ≤ M := fun y ↦
    (Complex.re_le_norm _).trans (by
      rw [norm_mul]
      have hsum_norm : ‖∑ i : κ, φ i y‖ ≤ (Fintype.card κ : ℝ) * L := by
        have htri : ∀ s : Finset κ, ‖∑ i ∈ s, φ i y‖ ≤ ∑ i ∈ s, ‖φ i y‖ := fun s ↦ by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            exact (norm_add_le _ _).trans (add_le_add_right ih _)
        exact (htri Finset.univ).trans
          ((Finset.sum_le_sum fun i _ ↦ hbound i y).trans (by simp [nsmul_eq_mul]))
      exact (mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg z)).trans_eq
        (by dsimp [M]; ring))
  have hFb : ∀ y : ι → ℝ, ‖F y‖ ≤ Real.exp M := fun y ↦ by
    dsimp [F]; rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (hre_le y)
  have hFlip : ∀ y₁ y₂ : ι → ℝ,
      ‖F y₁ - F y₂‖ ≤ (Real.exp M * ‖z‖ * (Fintype.card κ : ℝ)) * ∑ j : ι, |y₁ j - y₂ j| := by
    intro y₁ y₂
    let s : Set ℂ := {w : ℂ | w.re ≤ M}
    have hs_conv : Convex ℝ s := fun a ha b hb u v hu hv huv ↦ by
      change (u • a + v • b).re ≤ M
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      nlinarith [show a.re ≤ M from ha, show b.re ≤ M from hb]
    have hexp_lip : ‖F y₁ - F y₂‖ ≤
        Real.exp M * ‖z * ∑ i : κ, φ i y₁ - z * ∑ i : κ, φ i y₂‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun w _ ↦ Complex.differentiableAt_exp)
        (fun w hw ↦ by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_exp.mpr hw)
        hs_conv (hre_le y₂) (hre_le y₁)
    have hsum_lip : ‖∑ i : κ, φ i y₁ - ∑ i : κ, φ i y₂‖ ≤
        (Fintype.card κ : ℝ) * ∑ j : ι, |y₁ j - y₂ j| := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ i : κ, (φ i y₁ - φ i y₂)‖ ≤ ∑ i : κ, ‖φ i y₁ - φ i y₂‖ := norm_sum_le _ _
        _ ≤ ∑ _i : κ, ∑ j : ι, |y₁ j - y₂ j| :=
            Finset.sum_le_sum fun i _ ↦ (isOneLipschitzL1_iff _).mp (hlip i) y₁ y₂
        _ = (Fintype.card κ : ℝ) * ∑ j : ι, |y₁ j - y₂ j| := by simp [nsmul_eq_mul]
    calc ‖F y₁ - F y₂‖ ≤ Real.exp M * ‖z * ∑ i : κ, φ i y₁ - z * ∑ i : κ, φ i y₂‖ := hexp_lip
      _ = Real.exp M * (‖z‖ * ‖∑ i : κ, φ i y₁ - ∑ i : κ, φ i y₂‖) := by rw [← mul_sub, norm_mul]
      _ ≤ Real.exp M * (‖z‖ * ((Fintype.card κ : ℝ) * ∑ j : ι, |y₁ j - y₂ j|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_lip (norm_nonneg _))
            (Real.exp_pos _).le
      _ = (Real.exp M * ‖z‖ * (Fintype.card κ : ℝ)) * ∑ j : ι, |y₁ j - y₂ j| := by ring
  have hclt := (tendsto_integral_rademacherScaled_stdGaussianPi hFb hFlip).norm
  have hcos : Tendsto
      (fun N : ℕ ↦ Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
        Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) * (N : ℝ) - 1))) ^ (Fintype.card ι * N))
      atTop
      (𝓝 (Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
        Real.exp (-Real.pi ^ 2 * (Fintype.card ι : ℝ) / (32 * (r : ℝ))))) :=
    Filter.Tendsto.mul
      (tendsto_const_nhds (x := Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L)))
      (tendsto_pow_cos_pi_div_four_sqrt (n := Fintype.card ι) (by omega : 1 ≤ r))
  have hev_bounds : ∀ᶠ (N : ℕ) in atTop,
      Real.exp (-‖z‖ * (Fintype.card κ : ℝ) * L) *
          Real.cos (Real.pi / (4 * Real.sqrt ((r : ℝ) * (N : ℝ) - 1))) ^ (Fintype.card ι * N) ≤
        ‖∫ x : (ι × Fin N) → SpinSign,
          F (fun j : ι ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ))
          ∂Measure.pi (fun _ ↦ spinSignMeasure)‖ ∧
      ‖∫ x : (ι × Fin N) → SpinSign,
        F (fun j : ι ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ))
        ∂Measure.pi (fun _ ↦ spinSignMeasure)‖ ≤
        Real.exp (‖z‖ * (Fintype.card κ : ℝ) * L) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    have h_alg : ∀ x : (ι × Fin N) → SpinSign,
        z * ((2 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ∑ i : κ, rademacherScaledPotential N (φ i) x =
          z * ∑ i : κ, φ i (fun j : ι ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ)) := by
      intro x
      simp only [rademacherScaledPotential_def, ← Finset.mul_sum]
      have h1 : ((2 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) / 2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        have : (2 / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ) / 2) = 1 := by field_simp [hsN_ne]
        simp [this]
      calc z * ((2 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt (N : ℝ) / 2 : ℝ) : ℂ) *
              ∑ i : κ, φ i (fun j : ι ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ)))
          = z * (((2 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((Real.sqrt (N : ℝ) / 2 : ℝ) : ℂ)) *
              ∑ i : κ, φ i (fun j : ι ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ)) := by
            ring
        _ = z * ∑ i : κ, φ i (fun j : ι ↦ (Real.sqrt (N : ℝ))⁻¹ * ∑ k : Fin N, (x (j, k) : ℝ)) := by
            rw [h1, mul_one]
    have hb := norm_integral_exp_rademacherScaledPotential_bounds
      hr hc hN hz hlip hdep hcard hdeg hL hbound
    simp_rw [h_alg] at hb
    exact hb
  exact ⟨le_of_tendsto_of_tendsto hcos hclt (hev_bounds.mono fun _ h ↦ h.1),
    le_of_tendsto hclt (hev_bounds.mono fun _ h ↦ h.2)⟩

end MultivariateCLT

/-! ### 3. Pairwise Repulsive Gaussian Particle Systems -/

section PairwiseRepulsiveParticles

/-- Integration of a function of `N` independent standard Gaussian vectors in
`EuclideanSpace ℝ (Fin d)` pulls back along coordinatewise `WithLp.toLp 2` to
`stdGaussianPi (Fin N × Fin d)`. -/
theorem integral_pi_stdGaussian_eq_integral_stdGaussianPi_prod {N d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin N → EuclideanSpace ℝ (Fin d)) → E) :
    ∫ x : Fin N → EuclideanSpace ℝ (Fin d), g x
      ∂Measure.pi (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) =
    ∫ y : (Fin N × Fin d) → ℝ, g (fun i : Fin N ↦ WithLp.toLp 2 (fun k : Fin d ↦ y (i, k)))
      ∂stdGaussianPi (Fin N × Fin d) := by
  let toEucEquiv : (Fin N → Fin d → ℝ) ≃ᵐ (Fin N → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrRight fun _ : Fin N ↦ MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp1 : MeasurePreserving toEucEquiv
      (Measure.pi fun _ : Fin N ↦ stdGaussianPi (Fin d))
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    { measurable := toEucEquiv.measurable
      map_eq := by
        refine (Measure.pi_eq fun s hs ↦ ?_).symm
        rw [MeasurableEquiv.map_apply]
        have hpre : toEucEquiv ⁻¹' Set.univ.pi s =
            Set.univ.pi fun i : Fin N ↦ MeasurableEquiv.toLp 2 (Fin d → ℝ) ⁻¹' s i := rfl
        rw [hpre, Measure.pi_pi]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← map_toLp_stdGaussianPi_eq_stdGaussian (Fin d),
          Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable (hs i)]
        rfl }
  have hmp2 := measurePreserving_curry_pi
    (fun _ : Fin N × Fin d ↦ gaussianReal 0 1)
  rw [← hmp1.integral_comp' g]
  simp_rw [stdGaussianPi_def]
  rw [← hmp2.integral_comp' (fun x : Fin N → Fin d → ℝ ↦ g (toEucEquiv x))]
  rfl

/-- The Euclidean `ℓ²` norm on `EuclideanSpace ℝ (Fin d)` is bounded above by the `ℓ¹` coordinate
sum `∑ k : Fin d, |v k|`. -/
theorem norm_le_sum_abs_euclidean {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ k : Fin d, |v k| := by
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin d, ‖v k‖ ^ 2 ≤ (∑ k : Fin d, |v k|) ^ 2 := by
    simp_rw [Real.norm_eq_abs]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hpos : 0 ≤ 2 * |v a| * ∑ k ∈ s, |v k| :=
        mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
          (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)
      linarith
  calc Real.sqrt (∑ k : Fin d, ‖v k‖ ^ 2) ≤ Real.sqrt ((∑ k : Fin d, |v k|) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ∑ k : Fin d, |v k| := Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)

/-- Pairwise Euclidean distance potential `‖x^(i) - x^(j)‖` for an unordered pair
`p = (i, j)` (`i < j`) viewed on flattened coordinates `(Fin N × Fin d) → ℝ`. -/
noncomputable def pairwiseRepulsivePotential {N d : ℕ}
    (p : {p : Fin N × Fin N // p.1 < p.2}) (y : (Fin N × Fin d) → ℝ) : ℂ :=
  ((‖WithLp.toLp 2 (fun k : Fin d ↦ y (p.1.1, k)) -
      WithLp.toLp 2 (fun k : Fin d ↦ y (p.1.2, k))‖ : ℝ) : ℂ)

/-- Definitional characterization of `pairwiseRepulsivePotential`. -/
theorem pairwiseRepulsivePotential_def {N d : ℕ}
    (p : {p : Fin N × Fin N // p.1 < p.2}) (y : (Fin N × Fin d) → ℝ) :
    pairwiseRepulsivePotential p y =
      ((‖WithLp.toLp 2 (fun k : Fin d ↦ y (p.1.1, k)) -
          WithLp.toLp 2 (fun k : Fin d ↦ y (p.1.2, k))‖ : ℝ) : ℂ) := by
  rfl

/-- Each pairwise Euclidean distance potential `pairwiseRepulsivePotential p` is `1`-Lipschitz in
the `ℓ¹` metric on `(Fin N × Fin d) → ℝ`. -/
theorem isOneLipschitzL1_pairwiseRepulsivePotential {N d : ℕ}
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    @IsOneLipschitzL1 (Fin N × Fin d) _ (pairwiseRepulsivePotential (N := N) (d := d) p) := by
  rw [isOneLipschitzL1_iff]
  intro y₁ y₂
  rw [pairwiseRepulsivePotential_def, pairwiseRepulsivePotential_def, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  let u₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ y₁ (p.1.1, k))
  let v₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ y₁ (p.1.2, k))
  let u₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ y₂ (p.1.1, k))
  let v₂ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun k : Fin d ↦ y₂ (p.1.2, k))
  have h1 : |‖u₁ - v₁‖ - ‖u₂ - v₂‖| ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := by
    calc |‖u₁ - v₁‖ - ‖u₂ - v₂‖| ≤ ‖(u₁ - v₁) - (u₂ - v₂)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(u₁ - u₂) - (v₁ - v₂)‖ := by congr 1; abel
      _ ≤ ‖u₁ - u₂‖ + ‖v₁ - v₂‖ := norm_sub_le _ _
  have hu : ‖u₁ - u₂‖ ≤ ∑ k : Fin d, |y₁ (p.1.1, k) - y₂ (p.1.1, k)| := by
    simpa [u₁, u₂] using norm_le_sum_abs_euclidean (u₁ - u₂)
  have hv : ‖v₁ - v₂‖ ≤ ∑ k : Fin d, |y₁ (p.1.2, k) - y₂ (p.1.2, k)| := by
    simpa [v₁, v₂] using norm_le_sum_abs_euclidean (v₁ - v₂)
  let S₁ : Finset (Fin N × Fin d) := ({p.1.1} : Finset (Fin N)) ×ˢ Finset.univ
  let S₂ : Finset (Fin N × Fin d) := ({p.1.2} : Finset (Fin N)) ×ˢ Finset.univ
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    simp only [S₁, S₂, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      and_true] at hq1 hq2
    exact p.2.ne (hq1.symm.trans hq2)
  have hsum1 : ∑ k : Fin d, |y₁ (p.1.1, k) - y₂ (p.1.1, k)| = ∑ q ∈ S₁, |y₁ q - y₂ q| := by
    dsimp [S₁]; rw [Finset.sum_product, Finset.sum_singleton]
  have hsum2 : ∑ k : Fin d, |y₁ (p.1.2, k) - y₂ (p.1.2, k)| = ∑ q ∈ S₂, |y₁ q - y₂ q| := by
    dsimp [S₂]; rw [Finset.sum_product, Finset.sum_singleton]
  calc |‖u₁ - v₁‖ - ‖u₂ - v₂‖|
      ≤ (∑ q ∈ S₁, |y₁ q - y₂ q|) + (∑ q ∈ S₂, |y₁ q - y₂ q|) := by linarith
    _ = ∑ q ∈ S₁ ∪ S₂, |y₁ q - y₂ q| := (Finset.sum_union hdisj).symm
    _ ≤ ∑ q : Fin N × Fin d, |y₁ q - y₂ q| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _

/-- `pairwiseRepulsivePotential p` depends only on the `2 * d` coordinates
`{p.1.1, p.1.2} ×ˢ Finset.univ`. -/
theorem dependsOnCoords_pairwiseRepulsivePotential {N d : ℕ}
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    DependsOnCoords (({p.1.1, p.1.2} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin d)))
      (pairwiseRepulsivePotential p) := by
  rw [dependsOnCoords_iff]
  intro y₁ y₂ hy
  rw [pairwiseRepulsivePotential_def, pairwiseRepulsivePotential_def]
  congr 1; congr 1; congr 1
  · ext k; exact hy (p.1.1, k) (Finset.mem_product.mpr ⟨by simp, Finset.mem_univ k⟩)
  · ext k; exact hy (p.1.2, k) (Finset.mem_product.mpr ⟨by simp, Finset.mem_univ k⟩)

/-- The number of unordered pairs `{p : Fin N × Fin N // p.1 < p.2}` equals `N.choose 2`. -/
theorem card_unorderedPairs_fin (N : ℕ) :
    Fintype.card {p : Fin N × Fin N // p.1 < p.2} = N.choose 2 := by
  let f : {p : Fin N × Fin N // p.1 < p.2} → Finset.powersetCard 2 (Finset.univ : Finset (Fin N)) :=
    fun p ↦ ⟨{p.1.1, p.1.2}, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun s ↦ ?_⟩
    · have hset : ({p.1.1, p.1.2} : Finset (Fin N)) = {q.1.1, q.1.2} := congrArg Subtype.val hpq
      have hp1 : p.1.1 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := hset ▸ by simp
      have hp2 : p.1.2 ∈ ({q.1.1, q.1.2} : Finset (Fin N)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
      have h1 : p.1.1 = q.1.1 := by
        rcases hp1 with h | h <;> rcases hp2 with h' | h'
        · exact h
        · exact h
        · exfalso; exact lt_asymm p.2 (h' ▸ h ▸ q.2)
        · exfalso; exact p.2.ne (h.trans h'.symm)
      have h2 : p.1.2 = q.1.2 := by
        rcases hp2 with h' | h'
        · exfalso; exact p.2.ne (h1.trans h'.symm)
        · exact h'
      exact Subtype.ext (Prod.ext h1 h2)
    · obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp s.2
      obtain ⟨a, b, hab, hs_eq⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine ⟨⟨(a, b), hlt⟩, Subtype.ext ?_⟩; simpa [f] using hs_eq.symm
      · refine ⟨⟨(b, a), hgt⟩, Subtype.ext ?_⟩; simpa [f, Finset.pair_comm] using hs_eq.symm
  rw [Fintype.card_of_bijective hf_bij, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Zero-freeness of the unordered pairwise repulsive Gaussian particle partition function on
`Fin N → EuclideanSpace ℝ (Fin d)` for `2 ≤ N`, `1 ≤ d`, and
`‖z‖ < 1 / (6 * N * √(2 d - 1))`. -/
theorem integral_exp_sum_unordered_pairwiseRepulsive_ne_zero {N d : ℕ}
    (hN : 2 ≤ N) (hd : 1 ≤ d) {z : ℂ}
    (hz : ‖z‖ < 1 / (6 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1))) :
    ∫ x : Fin N → EuclideanSpace ℝ (Fin d),
      Complex.exp (z * ∑ p : {p : Fin N × Fin N // p.1 < p.2}, (‖x p.1.1 - x p.1.2‖ : ℂ))
      ∂Measure.pi
        (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
  rw [integral_pi_stdGaussian_eq_integral_stdGaussianPi_prod]
  have hr : 2 ≤ 2 * d := by omega
  have hc : 1 ≤ N := by omega
  have hz' : ‖z‖ < 1 / (6 * (N : ℝ) * Real.sqrt (((2 * d : ℕ) : ℝ) - 1)) := by
    simpa [Nat.cast_mul] using hz
  refine integral_exp_sum_ne_zero_stdGaussianPi (s := Finset.univ)
    (φ := fun p : {p : Fin N × Fin N // p.1 < p.2} ↦ pairwiseRepulsivePotential p)
    (J := fun p : {p : Fin N × Fin N // p.1 < p.2} ↦
      ({p.1.1, p.1.2} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin d)))
    hr hc hz'
    (fun p _ ↦ isOneLipschitzL1_pairwiseRepulsivePotential p)
    (fun p _ ↦ dependsOnCoords_pairwiseRepulsivePotential p)
    (fun p _ ↦ by
      rw [Finset.card_product, Finset.card_pair p.2.ne, Finset.card_univ, Fintype.card_fin])
    (fun q ↦ ?_)
  let partner : {p : Fin N × Fin N // p.1 < p.2} → Fin N := fun p ↦
    if p.1.1 = q.1 then p.1.2 else p.1.1
  have hinj : Set.InjOn partner
      (Finset.univ.filter fun p : {p : Fin N × Fin N // p.1 < p.2} ↦
        q ∈ ({p.1.1, p.1.2} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin d))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_true] at hp₁ hp₂
    dsimp [partner] at heq
    by_cases h1 : p₁.1.1 = q.1 <;> by_cases h2 : p₂.1.1 = q.1
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Subtype.ext (Prod.ext (h1.trans h2.symm) heq)
    · simp only [h1, h2, ↓reduceIte] at heq
      have hq2 : q.1 = p₂.1.2 := hp₂.resolve_left (Ne.symm h2)
      exfalso; exact lt_asymm p₁.2 (h1 ▸ heq ▸ hq2 ▸ p₂.2)
    · simp only [h1, h2, ↓reduceIte] at heq
      have hq1 : q.1 = p₁.1.2 := hp₁.resolve_left (Ne.symm h1)
      exfalso; exact lt_asymm p₂.2 (h2 ▸ heq ▸ hq1 ▸ p₁.2)
    · simp only [h1, h2, ↓reduceIte] at heq
      have hq1 : q.1 = p₁.1.2 := hp₁.resolve_left (Ne.symm h1)
      have hq2 : q.1 = p₂.1.2 := hp₂.resolve_left (Ne.symm h2)
      exact Subtype.ext (Prod.ext heq (hq1.symm.trans hq2))
  have hmaps : Set.MapsTo partner
      (Finset.univ.filter fun p : {p : Fin N × Fin N // p.1 < p.2} ↦
        q ∈ ({p.1.1, p.1.2} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin d)))
      ((Finset.univ : Finset (Fin N)).erase q.1) := by
    intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, and_true] at hp
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ,
      Set.mem_singleton_iff, true_and, partner]
    by_cases h1 : p.1.1 = q.1
    · simp only [h1, ↓reduceIte]
      have hlt : q.1 < p.1.2 := h1 ▸ p.2
      exact hlt.ne'
    · simp [h1]
  calc (Finset.univ.filter fun p : {p : Fin N × Fin N // p.1 < p.2} ↦
        q ∈ ({p.1.1, p.1.2} : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin d))).card
      ≤ ((Finset.univ : Finset (Fin N)).erase q.1).card :=
        Finset.card_le_card_of_injOn partner hmaps hinj
    _ = N - 1 := by simp
    _ ≤ N := Nat.sub_le N 1

/-- The ordered pairwise Euclidean distance sum `∑ i, ∑ j ≠ i, ‖x i - x j‖` equals twice the
unordered pairwise sum `∑_{i < j} ‖x i - x j‖`. -/
theorem sum_ordered_pairwise_norm_eq_two_mul_unordered {N d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ : ℂ)) =
      2 * ∑ p : {p : Fin N × Fin N // p.1 < p.2}, (‖x p.1.1 - x p.1.2‖ : ℂ) := by
  have hord : (∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ : ℂ)) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2),
        (‖x p.1 - x p.2‖ : ℂ) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.filter_ne]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2))
    (fun p : Fin N × Fin N ↦ p.1 < p.2)
    (fun p : Fin N × Fin N ↦ (‖x p.1 - x p.2‖ : ℂ))
  have hlt : ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)).filter
      (fun p ↦ p.1 < p.2) =
      (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
  have hgt : ((Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 ≠ p.2)).filter
      (fun p ↦ ¬ p.1 < p.2) =
      (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle hne.symm, fun h ↦ ⟨h.ne', h.le⟩⟩
  have hswap : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.2 < p.1),
      (‖x p.1 - x p.2‖ : ℂ) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        (‖x p.1 - x p.2‖ : ℂ) := by
    refine Finset.sum_nbij (fun p : Fin N × Fin N ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(p.2, p.1), Finset.mem_coe.mpr
        (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hp), rfl⟩
    · intro p _; rw [norm_sub_rev]
  have hsub_sum : ∑ p : {p : Fin N × Fin N // p.1 < p.2}, (‖x p.1.1 - x p.1.2‖ : ℂ) =
      ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p ↦ p.1 < p.2),
        (‖x p.1 - x p.2‖ : ℂ) :=
    (Finset.sum_subtype (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2)
      (fun p ↦ by simp) (fun p ↦ (‖x p.1 - x p.2‖ : ℂ))).symm
  rw [hord, ← hsplit, hlt, hgt, hswap, ← two_mul, hsub_sum]

/-- Zero-freeness of the ordered pairwise repulsive Gaussian particle partition function on
`Fin N → EuclideanSpace ℝ (Fin d)` for `2 ≤ N`, `1 ≤ d`, and
`‖z‖ < 1 / (12 * N * √(2 d - 1))`. -/
theorem integral_exp_sum_ordered_pairwiseRepulsive_ne_zero {N d : ℕ}
    (hN : 2 ≤ N) (hd : 1 ≤ d) {z : ℂ}
    (hz : ‖z‖ < 1 / (12 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1))) :
    ∫ x : Fin N → EuclideanSpace ℝ (Fin d),
      Complex.exp (z * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ : ℂ))
      ∂Measure.pi
        (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hs_pos : 0 < Real.sqrt (2 * (d : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
  have hz2 : ‖(2 : ℂ) * z‖ < 1 / (6 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1)) := by
    rw [norm_mul, Complex.norm_ofNat]
    calc 2 * ‖z‖ < 2 * (1 / (12 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1))) :=
          mul_lt_mul_of_pos_left hz zero_lt_two
      _ = 1 / (6 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1)) := by ring
  have hne := integral_exp_sum_unordered_pairwiseRepulsive_ne_zero hN hd hz2
  have heq : (∫ x : Fin N → EuclideanSpace ℝ (Fin d),
      Complex.exp (z * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ : ℂ))
      ∂Measure.pi
        (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)))) =
      ∫ x : Fin N → EuclideanSpace ℝ (Fin d),
        Complex.exp (((2 : ℂ) * z) *
          ∑ p : {p : Fin N × Fin N // p.1 < p.2}, (‖x p.1.1 - x p.1.2‖ : ℂ))
        ∂Measure.pi
          (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    congr 1; ext x; rw [sum_ordered_pairwise_norm_eq_two_mul_unordered]; ring_nf
  rw [heq]; exact hne

/-- Explicit `Ω(1 / (N √d))` zero-free disc `‖z‖ < 1 / (12 √2 · N √d)` for the ordered
pairwise repulsive Gaussian particle partition function. -/
theorem integral_exp_sum_ordered_pairwiseRepulsive_ne_zero_of_lt_sqrt {N d : ℕ}
    (hN : 2 ≤ N) (hd : 1 ≤ d) {z : ℂ}
    (hz : ‖z‖ < 1 / (12 * Real.sqrt 2 * (N : ℝ) * Real.sqrt d)) :
    ∫ x : Fin N → EuclideanSpace ℝ (Fin d),
      Complex.exp (z * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (‖x i - x j‖ : ℂ))
      ∂Measure.pi
        (fun _ : Fin N ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsub_pos : 0 < 2 * (d : ℝ) - 1 := by linarith
  have hsqrt_le : Real.sqrt (2 * (d : ℝ) - 1) ≤ Real.sqrt 2 * Real.sqrt d := by
    rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
  have hz' : ‖z‖ < 1 / (12 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1)) := by
    refine hz.trans_le (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
    calc 12 * (N : ℝ) * Real.sqrt (2 * (d : ℝ) - 1)
        ≤ 12 * (N : ℝ) * (Real.sqrt 2 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = 12 * Real.sqrt 2 * (N : ℝ) * Real.sqrt d := by ring
  exact integral_exp_sum_ordered_pairwiseRepulsive_ne_zero hN hd hz'

end PairwiseRepulsiveParticles

/-! ### 4. Non-Log-Concave and Non-Log-Convex Continuous Gaussian Integration -/

section NonLogConcaveExample

/-- Coordinate double-well potential `x ↦ | |x i| - 1 |` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def absSubOnePotential {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  abs (|x i| - 1)

/-- Definitional characterization of `absSubOnePotential`. -/
theorem absSubOnePotential_def {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    absSubOnePotential i x = abs (|x i| - 1) := by
  rfl

/-- The complexified potential `x ↦ (absSubOnePotential i x : ℂ)` satisfies
`IsEuclideanOneLipschitzL1`. -/
theorem isEuclideanOneLipschitzL1_absSubOnePotential {n : ℕ} (i : Fin n) :
    IsEuclideanOneLipschitzL1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (absSubOnePotential i x : ℂ)) := by
  rw [isEuclideanOneLipschitzL1_iff]; intro x y
  rw [absSubOnePotential_def, absSubOnePotential_def, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  calc abs (abs (|x i| - 1) - abs (|y i| - 1)) ≤ abs ((|x i| - 1) - (|y i| - 1)) :=
        abs_abs_sub_abs_le_abs_sub _ _
    _ = abs (|x i| - |y i|) := by ring_nf
    _ ≤ |x i - y i| := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ ∑ j : Fin n, |x j - y j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j - y j)) (Finset.mem_univ i)

/-- The complexified potential `x ↦ (absSubOnePotential i x : ℂ)` depends only on `{i}`. -/
theorem dependsOnEuclideanCoords_absSubOnePotential {n : ℕ} (i : Fin n) :
    DependsOnEuclideanCoords ({i} : Finset (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (absSubOnePotential i x : ℂ)) := by
  rw [dependsOnEuclideanCoords_iff]; intro x y hxy
  simp only [absSubOnePotential_def, hxy i (Finset.mem_singleton_self i)]

/-- Zero-freeness of the standard Gaussian partition function for `absSubOnePotential i` on the
disc `‖z‖ < 1 / 6`. -/
theorem integral_exp_absSubOnePotential_ne_zero {n : ℕ} (i : Fin n) {z : ℂ}
    (hz : ‖z‖ < 1 / 6) :
    ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (z * (absSubOnePotential i x : ℂ))
      ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  have hz' : ‖z‖ < 1 / (6 * ((1 : ℕ) : ℝ) * Real.sqrt (((2 : ℕ) : ℝ) - 1)) := by
    have hs : Real.sqrt (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [hs]; norm_num; linarith
  have hne := integral_exp_sum_ne_zero_stdGaussian
    (φ := fun _ : Fin 1 ↦ fun x : EuclideanSpace ℝ (Fin n) ↦ (absSubOnePotential i x : ℂ))
    (J := fun _ : Fin 1 ↦ ({i} : Finset (Fin n)))
    (by norm_num : (2 : ℕ) ≤ 2) (by norm_num : (1 : ℕ) ≤ 1) hz'
    (fun _ ↦ isEuclideanOneLipschitzL1_absSubOnePotential i)
    (fun _ ↦ dependsOnEuclideanCoords_absSubOnePotential i)
    (fun _ ↦ by simp)
    (fun j ↦ (Finset.card_filter_le _ _).trans (by simp))
  simpa using hne

/-- For every real `a > 0`, the exponential weight `x ↦ ENNReal.ofReal (exp (a * ||x i| - 1|))`
is not log-concave on `EuclideanSpace ℝ (Fin n)`. -/
theorem not_logConcave_ofReal_exp_absSubOnePotential {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 < a) :
    ¬ TauCeti.LogConcave (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (a * absSubOnePotential i x))) := by
  rw [TauCeti.logConcave_ofReal_exp_iff]; intro hc
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have hmid : (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin n)) + (1 / 2 : ℝ) • ((2 : ℝ) • e) = e := by
    module
  have hineq := hc.2 (x := (0 : EuclideanSpace ℝ (Fin n))) (y := (2 : ℝ) • e)
    trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hineq
  rw [hmid] at hineq
  have hv0 : absSubOnePotential i (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
    simp [absSubOnePotential_def]
  have hv1 : absSubOnePotential i e = 0 := by simp [absSubOnePotential_def, e]
  have hv2 : absSubOnePotential i ((2 : ℝ) • e) = 1 := by
    simp only [absSubOnePotential_def, PiLp.smul_apply, e, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    norm_num
  rw [hv0, hv1, hv2] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- For every real `a > 0`, the log-density `x ↦ a * ||x i| - 1|` is not convex on
`EuclideanSpace ℝ (Fin n)` (so `x ↦ exp (a * ||x i| - 1|)` is not log-convex either). -/
theorem not_convexOn_mul_absSubOnePotential {n : ℕ} (i : Fin n) {a : ℝ} (ha : 0 < a) :
    ¬ ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin n) ↦ a * absSubOnePotential i x) := by
  intro hc
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have hmid : (1 / 2 : ℝ) • (-e) + (1 / 2 : ℝ) • e = (0 : EuclideanSpace ℝ (Fin n)) := by module
  have hineq := hc.2 (x := -e) (y := e) trivial trivial
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hineq
  rw [hmid] at hineq
  have hv0 : absSubOnePotential i (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
    simp [absSubOnePotential_def]
  have hve : absSubOnePotential i e = 0 := by simp [absSubOnePotential_def, e]
  have hvne : absSubOnePotential i (-e) = 0 := by simp [absSubOnePotential_def, e]
  rw [hv0, hve, hvne] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- For every real `a > 0` (including `0 < a < 1 / 6`), the full Gaussian-weighted integrand
`x ↦ ENNReal.ofReal (exp (a * ||x i| - 1| - ‖x‖ ^ 2 / 2))` is not log-concave on
`EuclideanSpace ℝ (Fin n)`. -/
theorem not_logConcave_ofReal_exp_absSubOnePotential_sub_norm_sq {n : ℕ} (i : Fin n)
    {a : ℝ} (ha : 0 < a) :
    ¬ TauCeti.LogConcave (fun x : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (a * absSubOnePotential i x - ‖x‖ ^ 2 / 2))) := by
  rw [TauCeti.logConcave_ofReal_exp_iff]; intro hc
  let ε : ℝ := min 1 a
  have hε_pos : 0 < ε := lt_min zero_lt_one ha
  have hε_le_one : ε ≤ 1 := min_le_left 1 a
  have hε_le_a : ε ≤ a := min_le_right 1 a
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ j : Fin n, ‖e j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj; simp [e, hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsum, Real.sqrt_one]
  let x : EuclideanSpace ℝ (Fin n) := (1 - ε) • e
  let y : EuclideanSpace ℝ (Fin n) := (1 + ε) • e
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = e := by dsimp [x, y]; module
  have hineq := hc.2 (x := x) (y := y) trivial trivial
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only at hineq
  rw [hmid] at hineq
  have hx_pot : absSubOnePotential i x = ε := by
    simp only [absSubOnePotential_def, x, PiLp.smul_apply, e, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    have h1 : |1 - ε| = 1 - ε := abs_of_nonneg (by linarith)
    rw [h1, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε_pos]
  have hy_pot : absSubOnePotential i y = ε := by
    simp only [absSubOnePotential_def, y, PiLp.smul_apply, e, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    have h1 : |1 + ε| = 1 + ε := abs_of_pos (by linarith)
    rw [h1, show 1 + ε - 1 = ε by ring, abs_of_pos hε_pos]
  have he_pot : absSubOnePotential i e = 0 := by simp [absSubOnePotential_def, e]
  have hx_norm : ‖x‖ = 1 - ε := by
    dsimp [x]; rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hy_norm : ‖y‖ = 1 + ε := by
    dsimp [y]; rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [hx_pot, hy_pot, he_pot, hx_norm, hy_norm, he_norm] at hineq
  simp only [smul_eq_mul] at hineq
  nlinarith

end NonLogConcaveExample

end Papers.arxiv_2406_04179
