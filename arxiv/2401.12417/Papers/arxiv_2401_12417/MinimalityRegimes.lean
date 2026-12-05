module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedram Emami, Brendan Pass, "On the
   existence of Monge solutions to multi-marginal optimal transport with quadratic cost and
   uniform discrete marginals", arXiv:2401.12417, https://arxiv.org/abs/2401.12417. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2401_12417.Defs

import Mathlib.Analysis.Convex.Birkhoff
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Barycenter.Uniqueness.Real
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FrechetMean

/-!
# Positive Minimality Regimes for Multi-Marginal Empirical Optimal Transport

This module establishes, under standard Lean axioms, the two positive regimes showing that
the counterexample parameters `(N, d, m) = (3, 2, 3)` are minimal in both the number of marginals
`N` and the ambient dimension `d`:

1. **Two-marginal regime (`N = 2`, arbitrary `d`, `m ≥ 1`, arbitrary cost `c`)**: via the
   Birkhoff–von Neumann decomposition of doubly stochastic matrices
   (`exists_eq_sum_perm_of_mem_doublyStochastic`), every two-marginal optimal transport problem
   with `μ 0 ∈ strictEmpiricalMeasures m d` and `μ 1 ∈ empiricalMeasures m d` admits a Monge
   solution (`hasMongeSolution_finTwo_of_strictEmpiricalMeasures`), the empirical displacement
   interpolant `empiricalDisplacementInterpolant` is a constant-speed `2`-Wasserstein geodesic
   (`isGeodesic_empiricalDisplacementInterpolant`), `empiricalMeasures m d` is geodesically convex
   (`isGeodesicallyConvex_empiricalMeasures`), and any two `m`-empirical measures admit an
   `m`-empirical `2`-Wasserstein barycenter (`exists_empirical_isWassersteinBarycenter_finTwo`).
2. **One-dimensional regime (`d = 1`, arbitrary `N ≥ 1`, `m ≥ 1`, quadratic cost)**: via the
   discrete Hardy–Littlewood–Pólya / Abel summation rearrangement inequality on doubly stochastic
   matrices, the comonotone permutation coupling `comonotoneMultiPlan` is optimal for
   `quadraticMultiCost` (`isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan`), is the
   unique optimal multi-coupling when all marginals lie in `strictEmpiricalMeasures m 1`
   (`unique_isOptimalMultiCoupling_quadraticMultiCost_of_strictEmpiricalMeasures_finOne`), yields a
   Monge solution whenever `μ 0 ∈ strictEmpiricalMeasures m 1` and `μ i ∈ empiricalMeasures m 1`
   (`hasMongeSolution_finOne_of_strictEmpiricalMeasures`), and implies that `empiricalMeasures m 1`
   is barycentrically convex (`isBarycentricallyConvex_empiricalMeasures_finOne`).

## Main declarations

- `hasMongeSolution_finTwo_of_strictEmpiricalMeasures`
- `empiricalDisplacementInterpolant`, `isGeodesic_empiricalDisplacementInterpolant`,
  `isGeodesicallyConvex_empiricalMeasures`, `exists_empirical_isWassersteinBarycenter_finTwo`
- `sortedEmpiricalTuple`, `comonotoneMultiPlan`,
  `isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan`,
  `unique_isOptimalMultiCoupling_quadraticMultiCost_of_strictEmpiricalMeasures_finOne`,
  `hasMongeSolution_finOne_of_strictEmpiricalMeasures`,
  `isBarycentricallyConvex_empiricalMeasures_finOne`

## Source correspondence

- Abstract and Section 1 (`Wasserstein_Barycenter.tex`, lines
  103–106, 165–170, 193–194): Birkhoff–von Neumann existence of Monge solutions for `N = 2` and
  arbitrary cost (`hasMongeSolution_finTwo_of_strictEmpiricalMeasures`), `W₂`-geodesic convexity of
  `E_m` via empirical displacement interpolation (`empiricalDisplacementInterpolant`,
  `isGeodesic_empiricalDisplacementInterpolant`, `isGeodesicallyConvex_empiricalMeasures`,
  `exists_empirical_isWassersteinBarycenter_finTwo`), and comonotone Monge optimality, uniqueness,
  and barycentric convexity of `E_m` when `d = 1`
  (`isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan`,
  `unique_isOptimalMultiCoupling_quadraticMultiCost_of_strictEmpiricalMeasures_finOne`,
  `hasMongeSolution_finOne_of_strictEmpiricalMeasures`,
  `isBarycentricallyConvex_empiricalMeasures_finOne`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_12417

/-! ### 1. Regime `N = 2`: Birkhoff–von Neumann Monge Solutions and `W₂`-Geodesic Convexity -/

private theorem empiricalMeasure_eq_finiteProbMeasure {m d : ℕ} [NeZero m]
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalMeasure x = MeasureTheory.finiteProbMeasure x (fun _ : Fin m ↦ (m : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [empiricalMeasure_eq_sum_dirac, MeasureTheory.finiteProbMeasure_def]
  simp [ENNReal.ofReal_inv_of_pos hm_pos]

private theorem doublyStochastic_of_isDiscreteCoupling_uniform {m : ℕ} [NeZero m]
    {W : Fin m → Fin m → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (fun _ : Fin m ↦ (m : ℝ)⁻¹) (fun _ : Fin m ↦ (m : ℝ)⁻¹) W) :
    (Matrix.of fun k l : Fin m ↦ (m : ℝ) * W k l) ∈ doublyStochastic ℝ (Fin m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun k l ↦ mul_nonneg hm_pos.le (hW.nonneg k l),
    fun k ↦ by simp [← Finset.mul_sum, hW.sum_snd k, mul_inv_cancel₀ hm_pos.ne'],
    fun l ↦ by simp [← Finset.mul_sum, hW.sum_fst l, mul_inv_cancel₀ hm_pos.ne']⟩

private theorem map_permMultiPlan {N m d d' : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin d)) (σ : Fin N → Equiv.Perm (Fin m))
    {f : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d')}
    (hf : Measurable f) :
    (permMultiPlan x σ).map f = empiricalMeasure (fun k ↦ f (fun i ↦ x i (σ i k))) := by
  have h1 : permMultiPlan x σ =
      (TauCeti.Probability.empiricalFiniteMeasure
        (fun k : Fin m ↦ fun i : Fin N ↦ x i (σ i k)) :
        Measure (Fin N → EuclideanSpace ℝ (Fin d))) := by simp [permMultiPlan_def]
  rw [h1, empiricalMeasure_def, ← FiniteMeasure.toMeasure_map,
    TauCeti.Probability.map_empiricalFiniteMeasure hf]; rfl

private theorem isOptimalMultiCoupling_permMultiPlan_finTwo {m d : ℕ} [NeZero m]
    (c : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ τ : Equiv.Perm (Fin m),
      ∑ k : Fin m, c ![x₀ k, x₁ (σ k)] ≤ ∑ k : Fin m, c ![x₀ k, x₁ (τ k)]) :
    IsOptimalMultiCoupling c (fun i ↦ empiricalMeasure (![x₀, x₁] i))
      (permMultiPlan ![x₀, x₁] ![1, σ]) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let w : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := by
    simp [MeasureTheory.isWeightVec_iff, w, Fintype.card_fin]
  rw [isOptimalMultiCoupling_empiricalMeasure_iff]
  refine ⟨isMultiCoupling_permMultiPlan ![x₀, x₁] ![1, σ], fun γ' hγ' ↦ ?_⟩
  let e : (Fin 2 → EuclideanSpace ℝ (Fin d)) ≃ᵐ
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := MeasurableEquiv.finTwoArrow
  have hπ : TauCeti.IsCoupling (γ'.map e)
      (MeasureTheory.finiteProbMeasure x₀ w) (MeasureTheory.finiteProbMeasure x₁ w) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst e.measurable,
          ← empiricalMeasure_eq_finiteProbMeasure]; exact hγ'.marginal_eq 0,
     by rw [Measure.snd, Measure.map_map measurable_snd e.measurable,
          ← empiricalMeasure_eq_finiteProbMeasure]; exact hγ'.marginal_eq 1⟩
  obtain ⟨W, hW, hW_eq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq x₀ x₁ hw hw hπ
  obtain ⟨α, hα_nonneg, hα_sum, hα_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (doublyStochastic_of_isDiscreteCoupling_uniform hW)
  have hW_decomp : ∀ k l : Fin m,
      W k l = ∑ τ : Equiv.Perm (Fin m), α τ * (if τ k = l then (m : ℝ)⁻¹ else 0) := by
    intro k l
    have hkl := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ (m : ℝ)⁻¹ * A k l) hα_eq.symm
    simp only [Matrix.of_apply, inv_mul_cancel_left₀ hm_pos.ne', Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq, Finset.mul_sum] at hkl
    rw [hkl]; exact Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> ring
  have hγ'_back : (γ'.map e).map e.symm = γ' := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have hint_γ' : ∫ z, c z ∂γ' =
      ∑ τ : Equiv.Perm (Fin m), α τ * ((m : ℝ)⁻¹ * ∑ k : Fin m, c ![x₀ k, x₁ (τ k)]) := by
    have haesm : AEStronglyMeasurable c
        ((MeasureTheory.discreteCouplingMeasure x₀ x₁ W).map e.symm) :=
      e.symm.measurableEmbedding.aestronglyMeasurable_map_iff.mpr
        (MeasureTheory.integrable_discreteCouplingMeasure x₀ x₁ W
          (fun p ↦ c (e.symm p))).aestronglyMeasurable
    rw [← hγ'_back, ← hW_eq, integral_map e.symm.measurable.aemeasurable haesm,
      MeasureTheory.integral_discreteCouplingMeasure x₀ x₁ hW.nonneg]
    simp only [smul_eq_mul]
    have hsymm : ∀ k l : Fin m, e.symm (x₀ k, x₁ l) = ![x₀ k, x₁ l] := fun k l ↦ by
      funext i; fin_cases i <;> rfl
    simp_rw [hsymm, hW_decomp, Finset.sum_mul]
    trans ∑ k : Fin m, ∑ τ : Equiv.Perm (Fin m), ∑ l : Fin m,
        α τ * (if τ k = l then (m : ℝ)⁻¹ else 0) * c ![x₀ k, x₁ l]
    · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single (τ k)
        (fun l _ hl ↦ by simp [hl.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [mul_assoc]
  have hint_γ : ∫ z, c z ∂permMultiPlan ![x₀, x₁] ![1, σ] =
      (m : ℝ)⁻¹ * ∑ k : Fin m, c ![x₀ k, x₁ (σ k)] := by
    rw [integral_permMultiPlan, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; funext i; fin_cases i <;> rfl
  rw [hint_γ, hint_γ']
  calc (m : ℝ)⁻¹ * ∑ k : Fin m, c ![x₀ k, x₁ (σ k)]
      = (∑ τ : Equiv.Perm (Fin m), α τ) * ((m : ℝ)⁻¹ * ∑ k : Fin m, c ![x₀ k, x₁ (σ k)]) := by
        rw [hα_sum, one_mul]
    _ = ∑ τ : Equiv.Perm (Fin m), α τ * ((m : ℝ)⁻¹ * ∑ k : Fin m, c ![x₀ k, x₁ (σ k)]) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ τ : Equiv.Perm (Fin m), α τ * ((m : ℝ)⁻¹ * ∑ k : Fin m, c ![x₀ k, x₁ (τ k)]) :=
        Finset.sum_le_sum fun τ _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hσ τ) (by positivity)) (hα_nonneg τ)

/-- **Two-marginal Birkhoff–von Neumann Monge theorem**: for `N = 2`, `m ≥ 1`, any dimension `d`,
and **any** cost function `c : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ`, every pair of marginals
with `μ 0 ∈ strictEmpiricalMeasures m d` and `μ 1 ∈ empiricalMeasures m d` admits a Monge
solution. -/
theorem hasMongeSolution_finTwo_of_strictEmpiricalMeasures {m d : ℕ} [NeZero m]
    (c : (Fin 2 → EuclideanSpace ℝ (Fin d)) → ℝ)
    {μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ₀ : μ 0 ∈ strictEmpiricalMeasures m d) (hμ₁ : μ 1 ∈ empiricalMeasures m d) :
    HasMongeSolution c μ := by
  classical
  rw [mem_strictEmpiricalMeasures_iff] at hμ₀
  rw [mem_empiricalMeasures_iff] at hμ₁
  obtain ⟨x₀, hx₀_inj, hμ₀_eq⟩ := hμ₀
  obtain ⟨x₁, hμ₁_eq⟩ := hμ₁
  have hμ_eq : μ = fun i ↦ empiricalMeasure (![x₀, x₁] i) := by
    funext i; fin_cases i <;> simp [hμ₀_eq, hμ₁_eq]
  obtain ⟨σ, _, hσ_min⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Equiv.Perm (Fin m) ↦ ∑ k : Fin m, c ![x₀ k, x₁ (τ k)]) Finset.univ_nonempty
  rw [hasMongeSolution_iff]
  refine ⟨permMultiPlan ![x₀, x₁] ![1, σ], ?_⟩
  rw [isMongeSolution_iff]
  refine ⟨?_, ?_⟩
  · rw [hμ_eq]
    exact isMongeMultiCoupling_permMultiPlan (x := ![x₀, x₁]) (by simpa using hx₀_inj) rfl
  · rw [hμ_eq]; exact isOptimalMultiCoupling_permMultiPlan_finTwo c x₀ x₁
      fun τ ↦ hσ_min τ (Finset.mem_univ τ)

/-- The empirical displacement interpolant at time `t ∈ ℝ` between `m`-tuples `x₀` and `x₁` in
`EuclideanSpace ℝ (Fin d)`, pairing `x₀ k` with `x₁ (optimalEmpiricalPerm x₀ x₁ k)`. -/
def empiricalDisplacementInterpolant {m d : ℕ}
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  empiricalMeasure (fun k ↦
    (1 - t) • x₀ k + t • x₁ (MeasureTheory.optimalEmpiricalPerm x₀ x₁ k))

/-- Definitional unfolding of `empiricalDisplacementInterpolant`. -/
theorem empiricalDisplacementInterpolant_def {m d : ℕ}
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    empiricalDisplacementInterpolant x₀ x₁ t =
      empiricalMeasure (fun k ↦
        (1 - t) • x₀ k + t • x₁ (MeasureTheory.optimalEmpiricalPerm x₀ x₁ k)) := by rfl

/-- At `t = 0`, `empiricalDisplacementInterpolant x₀ x₁ 0` equals `empiricalMeasure x₀`. -/
@[simp]
theorem empiricalDisplacementInterpolant_zero {m d : ℕ}
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalDisplacementInterpolant x₀ x₁ 0 = empiricalMeasure x₀ := by
  simp [empiricalDisplacementInterpolant_def]

/-- At `t = 1`, `empiricalDisplacementInterpolant x₀ x₁ 1` equals `empiricalMeasure x₁`. -/
@[simp]
theorem empiricalDisplacementInterpolant_one {m d : ℕ}
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) :
    empiricalDisplacementInterpolant x₀ x₁ 1 = empiricalMeasure x₁ := by
  have heq : (fun k : Fin m ↦
      (1 - (1 : ℝ)) • x₀ k + (1 : ℝ) • x₁ (MeasureTheory.optimalEmpiricalPerm x₀ x₁ k)) =
      x₁ ∘ MeasureTheory.optimalEmpiricalPerm x₀ x₁ := by funext k; simp
  rw [empiricalDisplacementInterpolant_def, heq, empiricalMeasure_comp_equiv]

/-- For every `t : ℝ`, `empiricalDisplacementInterpolant x₀ x₁ t` lies in `empiricalMeasures m d`.
-/
theorem empiricalDisplacementInterpolant_mem_empiricalMeasures {m d : ℕ}
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    empiricalDisplacementInterpolant x₀ x₁ t ∈ empiricalMeasures m d :=
  empiricalMeasure_mem_empiricalMeasures _

private theorem wassersteinEDist_empiricalDisplacementInterpolant_le {m d : ℕ} [NeZero m]
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) {s t : ℝ} (hst : s ≤ t) :
    TauCeti.wassersteinEDist 2
        (empiricalDisplacementInterpolant x₀ x₁ s)
        (empiricalDisplacementInterpolant x₀ x₁ t) ≤
      ENNReal.ofReal (t - s) *
        TauCeti.wassersteinEDist 2 (empiricalMeasure x₀) (empiricalMeasure x₁) := by
  let σ := MeasureTheory.optimalEmpiricalPerm x₀ x₁
  let z : ℝ → Fin m → EuclideanSpace ℝ (Fin d) := fun u k ↦ (1 - u) • x₀ k + u • x₁ (σ k)
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hsq : TauCeti.wassersteinEDist 2 (empiricalMeasure (z s)) (empiricalMeasure (z t)) ^ 2 ≤
      (ENNReal.ofReal (t - s) *
        TauCeti.wassersteinEDist 2 (empiricalMeasure x₀) (empiricalMeasure x₁)) ^ 2 := by
    rw [empiricalMeasure_eq_empiricalMeasureOfFintype (z s),
      empiricalMeasure_eq_empiricalMeasureOfFintype (z t),
      empiricalMeasure_eq_empiricalMeasureOfFintype x₀,
      empiricalMeasure_eq_empiricalMeasureOfFintype x₁, mul_pow,
      MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq (z s) (z t),
      MeasureTheory.wassersteinEDist_two_empiricalMeasureOfFintype_sq x₀ x₁,
      ← MeasureTheory.optimalEmpiricalPerm_cost_eq x₀ x₁, ← ENNReal.ofReal_pow hts]
    refine (iInf_le _ (1 : Equiv.Perm (Fin m))).trans_eq ?_
    rw [mul_left_comm]
    refine congrArg ((m : ℝ≥0∞)⁻¹ * ·) ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff : z s k - z t k = (t - s) • (x₀ k - x₁ (σ k)) := by dsimp [z]; module
    rw [Equiv.Perm.coe_one, id_eq, edist_dist, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hts, ENNReal.ofReal_mul hts, mul_pow, ← ENNReal.ofReal_pow hts,
      edist_dist, dist_eq_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hpow := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hpow
  norm_num at hpow; exact hpow

/-- **Constant-speed `W₂`-geodesic property of empirical displacement interpolation**: for `m ≥ 1`
and `0 ≤ s ≤ t ≤ 1`, the `2`-Wasserstein distance between `empiricalDisplacementInterpolant x₀ x₁ s`
and `empiricalDisplacementInterpolant x₀ x₁ t` equals `(t - s) * W₂(empiricalMeasure x₀,
empiricalMeasure x₁)`. -/
theorem isGeodesic_empiricalDisplacementInterpolant {m d : ℕ} [NeZero m]
    (x₀ x₁ : Fin m → EuclideanSpace ℝ (Fin d)) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    TauCeti.wassersteinEDist 2
        (empiricalDisplacementInterpolant x₀ x₁ s)
        (empiricalDisplacementInterpolant x₀ x₁ t) =
      ENNReal.ofReal (t - s) *
        TauCeti.wassersteinEDist 2 (empiricalMeasure x₀) (empiricalMeasure x₁) := by
  let μ : ℝ → Measure (EuclideanSpace ℝ (Fin d)) := empiricalDisplacementInterpolant x₀ x₁
  have hμ_fin : ∀ u, IsFiniteMeasure (μ u) := fun u ↦ isFiniteMeasure_empiricalMeasure _
  let D := TauCeti.wassersteinEDist 2 (empiricalMeasure x₀) (empiricalMeasure x₁)
  have hD_top : D ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
      (hasFiniteMoment_two_empiricalMeasure x₀)).mp (hasFiniteMoment_two_empiricalMeasure x₁)
  have h0s := wassersteinEDist_empiricalDisplacementInterpolant_le x₀ x₁ hs
  have hst' := wassersteinEDist_empiricalDisplacementInterpolant_le x₀ x₁ hst
  have ht1 := wassersteinEDist_empiricalDisplacementInterpolant_le x₀ x₁ ht
  refine le_antisymm hst' ?_
  by_contra! hlt
  have htri1 : TauCeti.wassersteinEDist 2 (μ 0) (μ 1) ≤
      TauCeti.wassersteinEDist 2 (μ 0) (μ s) +
        (TauCeti.wassersteinEDist 2 (μ s) (μ t) + TauCeti.wassersteinEDist 2 (μ t) (μ 1)) :=
    (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num) (μ 0) (μ s) (μ 1)).trans
      (add_le_add_right
        (TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num) (μ s) (μ t) (μ 1)) _)
  have hfin_side : ENNReal.ofReal (s - 0) * D + ENNReal.ofReal (1 - t) * D ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_top⟩
  have hsum_lt :
      TauCeti.wassersteinEDist 2 (μ 0) (μ s) +
        (TauCeti.wassersteinEDist 2 (μ s) (μ t) + TauCeti.wassersteinEDist 2 (μ t) (μ 1)) <
      ENNReal.ofReal (s - 0) * D + (ENNReal.ofReal (t - s) * D + ENNReal.ofReal (1 - t) * D) := by
    have h1 : TauCeti.wassersteinEDist 2 (μ 0) (μ s) +
          (TauCeti.wassersteinEDist 2 (μ s) (μ t) + TauCeti.wassersteinEDist 2 (μ t) (μ 1)) ≤
        ENNReal.ofReal (s - 0) * D +
          (TauCeti.wassersteinEDist 2 (μ s) (μ t) + TauCeti.wassersteinEDist 2 (μ t) (μ 1)) :=
      add_le_add_left h0s _
    have h2 : ENNReal.ofReal (s - 0) * D +
          (TauCeti.wassersteinEDist 2 (μ s) (μ t) + TauCeti.wassersteinEDist 2 (μ t) (μ 1)) ≤
        ENNReal.ofReal (s - 0) * D +
          (TauCeti.wassersteinEDist 2 (μ s) (μ t) + ENNReal.ofReal (1 - t) * D) :=
      add_le_add_right (add_le_add_right ht1 _) _
    have h3 : ENNReal.ofReal (s - 0) * D +
          (TauCeti.wassersteinEDist 2 (μ s) (μ t) + ENNReal.ofReal (1 - t) * D) <
        ENNReal.ofReal (s - 0) * D + (ENNReal.ofReal (t - s) * D + ENNReal.ofReal (1 - t) * D) := by
      have hc1 : ENNReal.ofReal (s - 0) * D +
            (TauCeti.wassersteinEDist 2 (μ s) (μ t) + ENNReal.ofReal (1 - t) * D) =
          TauCeti.wassersteinEDist 2 (μ s) (μ t) +
            (ENNReal.ofReal (s - 0) * D + ENNReal.ofReal (1 - t) * D) := by ac_rfl
      have hc2 : ENNReal.ofReal (s - 0) * D +
            (ENNReal.ofReal (t - s) * D + ENNReal.ofReal (1 - t) * D) =
          ENNReal.ofReal (t - s) * D +
            (ENNReal.ofReal (s - 0) * D + ENNReal.ofReal (1 - t) * D) := by ac_rfl
      rw [hc1, hc2]; exact ENNReal.add_lt_add_right hfin_side hlt
    exact (h1.trans h2).trans_lt h3
  have htot :
      ENNReal.ofReal (s - 0) * D + (ENNReal.ofReal (t - s) * D + ENNReal.ofReal (1 - t) * D) =
        D := by
    rw [← add_assoc, ← add_mul, ← add_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hs) (sub_nonneg.mpr hst),
      ← ENNReal.ofReal_add (by linarith) (sub_nonneg.mpr ht)]
    have h1 : s - 0 + (t - s) + (1 - t) = 1 := by ring
    rw [h1, ENNReal.ofReal_one, one_mul]
  have h01 : TauCeti.wassersteinEDist 2 (μ 0) (μ 1) = D := by
    simp only [μ, D, empiricalDisplacementInterpolant_zero, empiricalDisplacementInterpolant_one]
  have hD_lt : D < D := (h01 ▸ htri1).trans_lt (hsum_lt.trans_eq htot)
  exact lt_irrefl D hD_lt

/-- **`W₂`-geodesic convexity of `empiricalMeasures m d`**: for `m ≥ 1`, any two measures in
`empiricalMeasures m d` are joined by a constant-speed `2`-Wasserstein geodesic remaining inside
`empiricalMeasures m d` throughout `[0, 1]`. -/
theorem isGeodesicallyConvex_empiricalMeasures {m d : ℕ} [NeZero m]
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ₀ : μ₀ ∈ empiricalMeasures m d) (hμ₁ : μ₁ ∈ empiricalMeasures m d) :
    ∃ γ : ℝ → Measure (EuclideanSpace ℝ (Fin d)),
      γ 0 = μ₀ ∧ γ 1 = μ₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ empiricalMeasures m d) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
        TauCeti.wassersteinEDist 2 (γ s) (γ t) =
          ENNReal.ofReal (t - s) * TauCeti.wassersteinEDist 2 μ₀ μ₁ := by
  rw [mem_empiricalMeasures_iff] at hμ₀ hμ₁
  obtain ⟨x₀, rfl⟩ := hμ₀; obtain ⟨x₁, rfl⟩ := hμ₁
  exact ⟨empiricalDisplacementInterpolant x₀ x₁,
    empiricalDisplacementInterpolant_zero x₀ x₁, empiricalDisplacementInterpolant_one x₀ x₁,
    fun t _ ↦ empiricalDisplacementInterpolant_mem_empiricalMeasures x₀ x₁ t,
    fun _ hs _ ht hst ↦ isGeodesic_empiricalDisplacementInterpolant x₀ x₁ hs.1 hst ht.2⟩

/-- **Existence of an `m`-empirical Wasserstein barycenter for `N = 2`**: for `m ≥ 1`, any two
measures `μ 0, μ 1 ∈ empiricalMeasures m d` admit an equal-weight `2`-Wasserstein barycenter in
`empiricalMeasures m d` (given by the displacement midpoint at `t = 1/2`). -/
theorem exists_empirical_isWassersteinBarycenter_finTwo {m d : ℕ} [NeZero m]
    {μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i ∈ empiricalMeasures m d) :
    ∃ ν ∈ empiricalMeasures m d, IsWassersteinBarycenter μ ν := by
  obtain ⟨x₀, hμ₀⟩ := mem_empiricalMeasures_iff.mp (hμ 0)
  obtain ⟨x₁, hμ₁⟩ := mem_empiricalMeasures_iff.mp (hμ 1)
  have hμ_eq : μ = fun i ↦ empiricalMeasure (![x₀, x₁] i) := by
    funext i; fin_cases i <;> simp [hμ₀, hμ₁]
  let σ := MeasureTheory.optimalEmpiricalPerm x₀ x₁
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hσ_real : ∀ τ : Equiv.Perm (Fin m),
      ∑ k : Fin m, ‖x₀ k - x₁ (σ k)‖ ^ 2 ≤ ∑ k : Fin m, ‖x₀ k - x₁ (τ k)‖ ^ 2 := by
    intro τ
    have hle : (m : ℝ≥0∞)⁻¹ * ∑ k : Fin m, edist (x₀ k) (x₁ (σ k)) ^ 2 ≤
        (m : ℝ≥0∞)⁻¹ * ∑ k : Fin m, edist (x₀ k) (x₁ (τ k)) ^ 2 := by
      rw [MeasureTheory.optimalEmpiricalPerm_cost_eq]; exact iInf_le _ τ
    have hconv : ∀ ρ : Equiv.Perm (Fin m),
        (m : ℝ≥0∞)⁻¹ * ∑ k : Fin m, edist (x₀ k) (x₁ (ρ k)) ^ 2 =
          ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ k : Fin m, ‖x₀ k - x₁ (ρ k)‖ ^ 2) := fun ρ ↦ by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hm_pos,
        ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hconv σ, hconv τ,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
      mul_le_mul_iff_right₀ (inv_pos.mpr hm_pos)] at hle
    exact hle
  have hσ_quad : ∀ τ : Equiv.Perm (Fin m),
      ∑ k : Fin m, quadraticMultiCost ![x₀ k, x₁ (σ k)] ≤
        ∑ k : Fin m, quadraticMultiCost ![x₀ k, x₁ (τ k)] := by
    intro τ
    have hq : ∀ u v : EuclideanSpace ℝ (Fin d), quadraticMultiCost ![u, v] = 2 * ‖u - v‖ ^ 2 :=
      fun u v ↦ by
        simp only [quadraticMultiCost_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_add, add_zero, norm_sub_rev]; ring
    simp_rw [hq, ← Finset.mul_sum]; linarith [hσ_real τ]
  have hopt : IsOptimalMultiCoupling quadraticMultiCost μ (permMultiPlan ![x₀, x₁] ![1, σ]) := by
    rw [hμ_eq]; exact isOptimalMultiCoupling_permMultiPlan_finTwo quadraticMultiCost x₀ x₁ hσ_quad
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by rw [hμ_eq]; infer_instance
  have hmem : ∀ i, MemLp id 2 (μ i) := fun i ↦ by rw [hμ_eq]; exact memLp_id_two_empiricalMeasure _
  have hbary := isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling hmem hopt
  simp only [Nat.cast_ofNat] at hbary
  have hpush : (permMultiPlan ![x₀, x₁] ![1, σ]).map
      (fun z : Fin 2 → EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, z i) =
      empiricalDisplacementInterpolant x₀ x₁ (1 / 2) := by
    rw [map_permMultiPlan ![x₀, x₁] ![1, σ] (by fun_prop), empiricalDisplacementInterpolant_def]
    congr 1; funext k
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.Perm.coe_one,
      id_eq, σ]; module
  rw [hpush] at hbary
  exact ⟨empiricalDisplacementInterpolant x₀ x₁ (1 / 2),
    empiricalDisplacementInterpolant_mem_empiricalMeasures x₀ x₁ (1 / 2), hbary⟩

/-! ### 2. Regime `d = 1`: Comonotone Monge Optimality, Uniqueness, and Barycentric Convexity -/

/-- Sorts an $m$-tuple `y : Fin m → EuclideanSpace ℝ (Fin 1)` in nondecreasing order of its
unique coordinate `y k 0`. -/
def sortedEmpiricalTuple {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 1)) :
    Fin m → EuclideanSpace ℝ (Fin 1) :=
  y ∘ Tuple.sort (fun k ↦ y k 0)

/-- Definitional unfolding of `sortedEmpiricalTuple`. -/
theorem sortedEmpiricalTuple_def {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 1)) :
    sortedEmpiricalTuple y = y ∘ Tuple.sort (fun k ↦ y k 0) := by rfl

/-- The unique coordinate `k ↦ sortedEmpiricalTuple y k 0` is nondecreasing. -/
theorem monotone_sortedEmpiricalTuple {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 1)) :
    Monotone (fun k ↦ sortedEmpiricalTuple y k 0) :=
  Tuple.monotone_sort (fun k ↦ y k 0)

/-- Sorting does not change the associated empirical measure. -/
@[simp]
theorem empiricalMeasure_sortedEmpiricalTuple {m : ℕ} (y : Fin m → EuclideanSpace ℝ (Fin 1)) :
    empiricalMeasure (sortedEmpiricalTuple y) = empiricalMeasure y :=
  empiricalMeasure_comp_equiv _ y

/-- The comonotone multi-marginal coupling of `N` empirical $m$-tuples in
`EuclideanSpace ℝ (Fin 1)`, matching the $k$-th order statistic of each marginal
(`k = 0, …, m - 1`). -/
def comonotoneMultiPlan {N m : ℕ} (x : Fin N → Fin m → EuclideanSpace ℝ (Fin 1)) :
    Measure (Fin N → EuclideanSpace ℝ (Fin 1)) :=
  permMultiPlan x (fun i ↦ Tuple.sort (fun k ↦ x i k 0))

/-- Definitional unfolding of `comonotoneMultiPlan`. -/
theorem comonotoneMultiPlan_def {N m : ℕ} (x : Fin N → Fin m → EuclideanSpace ℝ (Fin 1)) :
    comonotoneMultiPlan x = permMultiPlan x (fun i ↦ Tuple.sort (fun k ↦ x i k 0)) := by rfl

/-- `comonotoneMultiPlan x` coincides with the diagonal permutation plan of the sorted tuples
`fun i ↦ sortedEmpiricalTuple (x i)`. -/
theorem comonotoneMultiPlan_eq_permMultiPlan_sorted {N m : ℕ}
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin 1)) :
    comonotoneMultiPlan x = permMultiPlan (fun i ↦ sortedEmpiricalTuple (x i)) (fun _ ↦ 1) := by
  rw [comonotoneMultiPlan_def, permMultiPlan_def, permMultiPlan_def]; rfl

private theorem fin_succ_telescoping {n : ℕ} (a : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    a k = a 0 + ∑ r : Fin n, if r.castSucc < k then a r.succ - a r.castSucc else 0 := by
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
      have htele : a i.succ = a i.castSucc + (a i.succ - a i.castSucc) := by ring
      have hsplit : (∑ r : Fin n, if r.castSucc < i.succ then a r.succ - a r.castSucc else 0) =
          (∑ r : Fin n, if r.castSucc < i.castSucc then a r.succ - a r.castSucc else 0) +
            (a i.succ - a i.castSucc) := by
        have hstep : ∀ r : Fin n,
            (if r.castSucc < i.succ then a r.succ - a r.castSucc else 0) =
              (if r.castSucc < i.castSucc then a r.succ - a r.castSucc else 0) +
                (if r = i then a r.succ - a r.castSucc else 0) := fun r ↦ by
          by_cases hri : r = i
          · subst hri; simp
          · have hiff : r.castSucc < i.succ ↔ r.castSucc < i.castSucc := by
              simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
              exact ⟨fun h ↦ lt_of_le_of_ne h hri, le_of_lt⟩
            simp [hri, hiff]
        simp_rw [hstep, Finset.sum_add_distrib]; simp
      rw [htele, ih, hsplit]; linarith

private theorem doublyStochastic_abel_identity {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin (n + 1))) (a b : Fin (n + 1) → ℝ) :
    (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), M k l * (a k - b l) ^ 2) -
        (∑ k : Fin (n + 1), (a k - b k) ^ 2) =
      2 * ∑ r : Fin n, ∑ s : Fin n,
        (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
          ((∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
           (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
             if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) := by
  rw [mem_doublyStochastic_iff_sum] at hM
  obtain ⟨-, hrow, hcol⟩ := hM
  have hexp_M : ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), M k l * (a k - b l) ^ 2 =
      (∑ k : Fin (n + 1), a k ^ 2) + (∑ l : Fin (n + 1), b l ^ 2) -
        2 * ∑ k : Fin (n + 1), ∑ l : Fin (n + 1), M k l * (a k * b l) := by
    have hterm : ∀ k l : Fin (n + 1), M k l * (a k - b l) ^ 2 =
        M k l * a k ^ 2 + M k l * b l ^ 2 - 2 * (M k l * (a k * b l)) := fun k l ↦ by ring
    simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
    have ha : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), M k l * a k ^ 2) =
        ∑ k : Fin (n + 1), a k ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, hrow k, one_mul]
    have hb : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), M k l * b l ^ 2) =
        ∑ l : Fin (n + 1), b l ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← Finset.sum_mul, hcol l, one_mul]
    rw [ha, hb]
  have hexp_id : ∑ k : Fin (n + 1), (a k - b k) ^ 2 =
      (∑ k : Fin (n + 1), a k ^ 2) + (∑ l : Fin (n + 1), b l ^ 2) -
        2 * ∑ k : Fin (n + 1), a k * b k := by
    have hterm : ∀ k : Fin (n + 1), (a k - b k) ^ 2 = a k ^ 2 + b k ^ 2 - 2 * (a k * b k) :=
      fun k ↦ by ring
    simp_rw [hterm, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  let da : Fin n → ℝ := fun r ↦ a r.succ - a r.castSucc
  let db : Fin n → ℝ := fun s ↦ b s.succ - b s.castSucc
  have hprod_expand : ∀ (P : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∀ k, ∑ l, P k l = 1) → (∀ l, ∑ k, P k l = 1) →
      (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), P k l * (a k * b l)) =
        ((n + 1 : ℝ) * a 0 * b 0 +
          a 0 * ∑ s : Fin n, db s * ∑ l : Fin (n + 1), (if s.castSucc < l then (1 : ℝ) else 0) +
          b 0 * ∑ r : Fin n, da r * ∑ k : Fin (n + 1), (if r.castSucc < k then (1 : ℝ) else 0)) +
        ∑ r : Fin n, ∑ s : Fin n, da r * db s *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            if r.castSucc < k ∧ s.castSucc < l then P k l else 0 := by
    intro P hPr hPc
    have hkl : ∀ k l : Fin (n + 1), P k l * (a k * b l) =
        P k l * (a 0 * b 0) +
        (∑ s : Fin n, a 0 * db s * (if s.castSucc < l then P k l else 0)) +
        (∑ r : Fin n, b 0 * da r * (if r.castSucc < k then P k l else 0)) +
        (∑ r : Fin n, ∑ s : Fin n, da r * db s *
          (if r.castSucc < k ∧ s.castSucc < l then P k l else 0)) := by
      intro k l
      rw [fin_succ_telescoping a k, fin_succ_telescoping b l]
      dsimp [da, db]
      rw [add_mul, mul_add]
      simp_rw [Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have h1 : ∀ r : Fin n, ∑ s : Fin n,
          (if r.castSucc < k then a r.succ - a r.castSucc else 0) *
            (if s.castSucc < l then b s.succ - b s.castSucc else 0) =
          ∑ s : Fin n, (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
            (if r.castSucc < k ∧ s.castSucc < l then (1 : ℝ) else 0) := fun r ↦
        Finset.sum_congr rfl fun s _ ↦ by
          by_cases hr : r.castSucc < k <;> by_cases hs : s.castSucc < l <;> simp [hr, hs]
      simp_rw [h1]
      rw [mul_add, ← add_assoc]
      congr 1
      · congr 1
        · congr 1
          exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> ring
    simp_rw [hkl, Finset.sum_add_distrib]
    have ht1 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), P k l * (a 0 * b 0)) =
        (n + 1 : ℝ) * a 0 * b 0 := by simp_rw [← Finset.sum_mul, hPr]; simp; ring
    have ht2 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ s : Fin n,
          a 0 * db s * (if s.castSucc < l then P k l else 0)) =
        a 0 * ∑ s : Fin n, db s * ∑ l : Fin (n + 1), (if s.castSucc < l then (1 : ℝ) else 0) := by
      trans ∑ k : Fin (n + 1), ∑ s : Fin n, ∑ l : Fin (n + 1),
          a 0 * db s * (if s.castSucc < l then P k l else 0)
      · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [← Finset.mul_sum]; rw [mul_assoc]
        refine congrArg (a 0 * ·) (congrArg (db s * ·) ?_); rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by by_cases hs : s.castSucc < l <;> simp [hs, hPc l]
    have ht3 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ r : Fin n,
          b 0 * da r * (if r.castSucc < k then P k l else 0)) =
        b 0 * ∑ r : Fin n, da r * ∑ k : Fin (n + 1), (if r.castSucc < k then (1 : ℝ) else 0) := by
      trans ∑ k : Fin (n + 1), ∑ r : Fin n, ∑ l : Fin (n + 1),
          b 0 * da r * (if r.castSucc < k then P k l else 0)
      · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [← Finset.mul_sum]; rw [mul_assoc]
        refine congrArg (b 0 * ·) (congrArg (da r * ·) ?_)
        exact Finset.sum_congr rfl fun k _ ↦ by by_cases hr : r.castSucc < k <;> simp [hr, hPr k]
    have ht4 : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1), ∑ r : Fin n, ∑ s : Fin n,
          da r * db s * (if r.castSucc < k ∧ s.castSucc < l then P k l else 0)) =
        ∑ r : Fin n, ∑ s : Fin n, da r * db s *
          ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            if r.castSucc < k ∧ s.castSucc < l then P k l else 0 := by
      trans ∑ k : Fin (n + 1), ∑ r : Fin n, ∑ l : Fin (n + 1), ∑ s : Fin n,
          da r * db s * (if r.castSucc < k ∧ s.castSucc < l then P k l else 0)
      · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        trans ∑ k : Fin (n + 1), ∑ s : Fin n, ∑ l : Fin (n + 1),
            da r * db s * (if r.castSucc < k ∧ s.castSucc < l then P k l else 0)
        · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [← Finset.mul_sum]
    rw [ht1, ht2, ht3, ht4]
  have hP_M := hprod_expand (fun k l ↦ M k l) hrow hcol
  have hP_1 := hprod_expand (fun k l ↦ if k = l then (1 : ℝ) else 0)
    (fun k ↦ by simp) (fun l ↦ by simp [eq_comm])
  have hdiag : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      (if k = l then (1 : ℝ) else 0) * (a k * b l)) = ∑ k : Fin (n + 1), a k * b k :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  have htail_1 : ∀ r s : Fin n,
      (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        if r.castSucc < k ∧ s.castSucc < l then (if k = l then (1 : ℝ) else 0) else 0) =
      ∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0 := fun r s ↦
    Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [hl.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  rw [hdiag] at hP_1; simp_rw [htail_1] at hP_1; rw [hexp_M, hexp_id, hP_M, hP_1]
  have hdiff : ((∑ r : Fin n, ∑ s : Fin n, da r * db s *
        ∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
      (∑ r : Fin n, ∑ s : Fin n, da r * db s *
        ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
          if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) =
      ∑ r : Fin n, ∑ s : Fin n, da r * db s *
        ((∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
         (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
           if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  dsimp [da, db] at hdiff; linarith

private theorem tail_quadrant_le_diag {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin (n + 1))) (r s : Fin n) :
    (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      if r.castSucc < k ∧ s.castSucc < l then M k l else 0) ≤
    ∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0 := by
  rw [mem_doublyStochastic_iff_sum] at hM
  obtain ⟨hnn, hrow, hcol⟩ := hM
  have hle_r : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      if r.castSucc < k ∧ s.castSucc < l then M k l else 0) ≤
      ∑ k : Fin (n + 1), if r.castSucc < k then (1 : ℝ) else 0 := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hr : r.castSucc < k
    · simp only [hr, true_and]
      calc (∑ l : Fin (n + 1), if s.castSucc < l then M k l else 0)
            ≤ ∑ l : Fin (n + 1), M k l := Finset.sum_le_sum fun l _ ↦ by
              split_ifs
              · exact le_rfl
              · exact hnn k l
        _ = 1 := hrow k
    · simp [hr]
  have hle_s : (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      if r.castSucc < k ∧ s.castSucc < l then M k l else 0) ≤
      ∑ l : Fin (n + 1), if s.castSucc < l then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hs : s.castSucc < l
    · simp only [hs, and_true]
      calc (∑ k : Fin (n + 1), if r.castSucc < k then M k l else 0)
            ≤ ∑ k : Fin (n + 1), M k l := Finset.sum_le_sum fun k _ ↦ by
              split_ifs
              · exact le_rfl
              · exact hnn k l
        _ = 1 := hcol l
    · simp [hs]
  rcases le_total r s with hrs | hsr
  · have hiff : ∀ k : Fin (n + 1), (r.castSucc < k ∧ s.castSucc < k) ↔ s.castSucc < k :=
      fun k ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hrs) h, h⟩⟩
    simpa [hiff] using hle_s
  · have hiff : ∀ k : Fin (n + 1), (r.castSucc < k ∧ s.castSucc < k) ↔ r.castSucc < k :=
      fun k ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt (Fin.castSucc_le_castSucc_iff.mpr hsr) h⟩⟩
    simpa [hiff] using hle_r

private theorem sum_doublyStochastic_sq_sub_ge {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin m))
    {a b : Fin m → ℝ} (ha : Monotone a) (hb : Monotone b) :
    ∑ k : Fin m, (a k - b k) ^ 2 ≤
      ∑ k : Fin m, ∑ l : Fin m, M k l * (a k - b l) ^ 2 := by
  cases m with
  | zero => simp
  | succ n =>
      have hid := doublyStochastic_abel_identity hM a b
      have hnonneg : 0 ≤ ∑ r : Fin n, ∑ s : Fin n,
          (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
            ((∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
             (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
               if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) :=
        Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha (Fin.castSucc_le_succ r)))
            (sub_nonneg.mpr (hb (Fin.castSucc_le_succ s))))
            (sub_nonneg.mpr (tail_quadrant_le_diag hM r s))
      linarith

private theorem eq_one_of_sum_doublyStochastic_sq_sub_eq {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin m))
    {a b : Fin m → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    (heq : ∑ k : Fin m, ∑ l : Fin m, M k l * (a k - b l) ^ 2 =
      ∑ k : Fin m, (a k - b k) ^ 2) :
    M = 1 := by
  cases m with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
      have hid := doublyStochastic_abel_identity hM a b
      rw [heq, sub_self] at hid
      have hsum_zero : ∑ r : Fin n, ∑ s : Fin n,
          (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
            ((∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
             (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
               if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) = 0 := by linarith
      have hterm_nn : ∀ r ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ∑ s : Fin n,
            (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
              ((∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
               (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                 if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) := fun r _ ↦
        Finset.sum_nonneg fun s _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha.monotone (Fin.castSucc_le_succ r)))
            (sub_nonneg.mpr (hb.monotone (Fin.castSucc_le_succ s))))
            (sub_nonneg.mpr (tail_quadrant_le_diag hM r s))
      have hdiag_quad : ∀ r : Fin n,
          (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
            if r.castSucc < k ∧ r.castSucc < l then M k l else 0) =
          ∑ k : Fin (n + 1), if r.castSucc < k then (1 : ℝ) else 0 := by
        intro r
        have hr0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero r (Finset.mem_univ r)
        have hinner_nn : ∀ s ∈ (Finset.univ : Finset (Fin n)),
            0 ≤ (a r.succ - a r.castSucc) * (b s.succ - b s.castSucc) *
              ((∑ k : Fin (n + 1), if r.castSucc < k ∧ s.castSucc < k then (1 : ℝ) else 0) -
               (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
                 if r.castSucc < k ∧ s.castSucc < l then M k l else 0)) := fun s _ ↦
          mul_nonneg (mul_nonneg (sub_nonneg.mpr (ha.monotone (Fin.castSucc_le_succ r)))
            (sub_nonneg.mpr (hb.monotone (Fin.castSucc_le_succ s))))
            (sub_nonneg.mpr (tail_quadrant_le_diag hM r s))
        have hrs0 := (Finset.sum_eq_zero_iff_of_nonneg hinner_nn).mp hr0 r (Finset.mem_univ r)
        have hda : 0 < a r.succ - a r.castSucc := sub_pos.mpr (ha Fin.castSucc_lt_succ)
        have hdb : 0 < b r.succ - b r.castSucc := sub_pos.mpr (hb Fin.castSucc_lt_succ)
        have hdiff0 : (∑ k : Fin (n + 1), if r.castSucc < k ∧ r.castSucc < k then (1 : ℝ) else 0) -
            (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
              if r.castSucc < k ∧ r.castSucc < l then M k l else 0) = 0 := by
          rcases mul_eq_zero.mp hrs0 with h1 | h2
          · exfalso; linarith [mul_pos hda hdb]
          · exact h2
        simpa [and_self] using (sub_eq_zero.mp hdiff0).symm
      rw [mem_doublyStochastic_iff_sum] at hM
      obtain ⟨hnn, hrow, hcol⟩ := hM
      have hzero_lower : ∀ (r : Fin n) (k l : Fin (n + 1)),
          r.castSucc < k → l ≤ r.castSucc → M k l = 0 := by
        intro r k l hk hl
        have hsplit : (∑ k' : Fin (n + 1), if r.castSucc < k' then (1 : ℝ) else 0) =
            (∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1),
              if r.castSucc < k' ∧ r.castSucc < l' then M k' l' else 0) +
            (∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1),
              if r.castSucc < k' ∧ l' ≤ r.castSucc then M k' l' else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
          by_cases hk' : r.castSucc < k'
          · have hpart : ∀ l' : Fin (n + 1),
                (if r.castSucc < l' then M k' l' else 0) +
                  (if l' ≤ r.castSucc then M k' l' else 0) = M k' l' := fun l' ↦ by
              by_cases hl' : r.castSucc < l'
              · simp [hl', not_le.mpr hl']
              · simp [hl', le_of_not_gt hl']
            simp [hk', ← Finset.sum_add_distrib, hpart, hrow k']
          · simp [hk']
        have hrem0 : (∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1),
            if r.castSucc < k' ∧ l' ≤ r.castSucc then M k' l' else 0) = 0 := by
          linarith [hdiag_quad r]
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦
          Finset.sum_nonneg fun l' _ ↦ by
            split_ifs
            · exact hnn k' l'
            · exact le_rfl)).mp hrem0 k (Finset.mem_univ k)
        have hl0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ ↦ by
          split_ifs
          · exact hnn k l'
          · exact le_rfl)).mp hk0 l (Finset.mem_univ l)
        simpa [hk, hl] using hl0
      have hzero_upper : ∀ (r : Fin n) (k l : Fin (n + 1)),
          k ≤ r.castSucc → r.castSucc < l → M k l = 0 := by
        intro r k l hk hl
        have hsplit : (∑ l' : Fin (n + 1), if r.castSucc < l' then (1 : ℝ) else 0) =
            (∑ k' : Fin (n + 1), ∑ l' : Fin (n + 1),
              if r.castSucc < k' ∧ r.castSucc < l' then M k' l' else 0) +
            (∑ l' : Fin (n + 1), ∑ k' : Fin (n + 1),
              if k' ≤ r.castSucc ∧ r.castSucc < l' then M k' l' else 0) := by
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun k' l' ↦ if r.castSucc < k' ∧ r.castSucc < l' then M k' l' else 0),
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l' _ ↦ ?_
          by_cases hl' : r.castSucc < l'
          · have hpart : ∀ k' : Fin (n + 1),
                (if r.castSucc < k' then M k' l' else 0) +
                  (if k' ≤ r.castSucc then M k' l' else 0) = M k' l' := fun k' ↦ by
              by_cases hk' : r.castSucc < k'
              · simp [hk', not_le.mpr hk']
              · simp [hk', le_of_not_gt hk']
            simp [hl', ← Finset.sum_add_distrib, hpart, hcol l']
          · simp [hl']
        have hrem0 : (∑ l' : Fin (n + 1), ∑ k' : Fin (n + 1),
            if k' ≤ r.castSucc ∧ r.castSucc < l' then M k' l' else 0) = 0 := by
          linarith [hdiag_quad r]
        have hl0 := (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ ↦
          Finset.sum_nonneg fun k' _ ↦ by
            split_ifs
            · exact hnn k' l'
            · exact le_rfl)).mp hrem0 l (Finset.mem_univ l)
        have hk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ ↦ by
          split_ifs
          · exact hnn k' l
          · exact le_rfl)).mp hl0 k (Finset.mem_univ k)
        simpa [hk, hl] using hk0
      have hoff : ∀ k l : Fin (n + 1), k ≠ l → M k l = 0 := by
        intro k l hne
        rcases lt_or_gt_of_ne hne with hkl | hlk
        · exact hzero_upper ⟨k.1, Nat.lt_of_lt_of_le hkl (Nat.le_of_lt_succ l.2)⟩ k l le_rfl hkl
        · exact hzero_lower ⟨l.1, Nat.lt_of_lt_of_le hlk (Nat.le_of_lt_succ k.2)⟩ k l hlk le_rfl
      ext k l; rw [Matrix.one_apply]
      split_ifs with hkl
      · subst hkl; have hsum := hrow k
        rw [Finset.sum_eq_single k (fun l' _ hl' ↦ hoff k l' hl'.symm)
          (fun h ↦ (h (Finset.mem_univ _)).elim)] at hsum; exact hsum
      · exact hoff k l hkl

private theorem norm_sq_finOne (u v : EuclideanSpace ℝ (Fin 1)) :
    ‖u - v‖ ^ 2 = (u 0 - v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]

private theorem integral_quadraticMultiCost_eq_sum_pair {N m : ℕ} [NeZero m]
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin 1))
    {ρ : Measure (Fin N → EuclideanSpace ℝ (Fin 1))}
    (hρ : TauCeti.Measure.IsMultiCoupling ρ (fun i ↦ empiricalMeasure (y i))) :
    ∫ z, quadraticMultiCost z ∂ρ =
      ∑ i : Fin N, ∑ j : Fin N, ∫ z, ‖z i - z j‖ ^ 2 ∂ρ := by
  have hprob : ∀ i, IsProbabilityMeasure (empiricalMeasure (y i)) := fun _ ↦ inferInstance
  have hmem : ∀ i, MemLp id 2 (empiricalMeasure (y i)) := fun _ ↦ memLp_id_two_empiricalMeasure _
  have hsq_ij : ∀ i j : Fin N,
      Integrable (fun z : Fin N → EuclideanSpace ℝ (Fin 1) ↦ ‖z i - z j‖ ^ 2) ρ := fun i j ↦ by
    have hdiff : MemLp (fun z : Fin N → EuclideanSpace ℝ (Fin 1) ↦ z i - z j) 2 ρ :=
      (hρ.memLp_comp_eval i (hmem i)).sub (hρ.memLp_comp_eval j (hmem j))
    exact (memLp_two_iff_integrable_sq_norm hdiff.aestronglyMeasurable).mp hdiff
  simp_rw [quadraticMultiCost_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsq_ij i j]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hsq_ij i j

private theorem pair_integral_comonotone_le {N m : ℕ} [NeZero m]
    (y : Fin N → Fin m → EuclideanSpace ℝ (Fin 1))
    (hy : ∀ i, Monotone (fun k ↦ y i k 0))
    {γ' : Measure (Fin N → EuclideanSpace ℝ (Fin 1))}
    (hγ' : TauCeti.Measure.IsMultiCoupling γ' (fun i ↦ empiricalMeasure (y i)))
    (i j : Fin N) :
    ∫ z, ‖z i - z j‖ ^ 2 ∂permMultiPlan y (fun _ ↦ 1) ≤
      ∫ z, ‖z i - z j‖ ^ 2 ∂γ' := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let w : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := by
    simp [MeasureTheory.isWeightVec_iff, w, Fintype.card_fin]
  have hπ : TauCeti.IsCoupling (γ'.map fun z ↦ (z i, z j))
      (MeasureTheory.finiteProbMeasure (y i) w) (MeasureTheory.finiteProbMeasure (y j) w) := by
    rw [← empiricalMeasure_eq_finiteProbMeasure, ← empiricalMeasure_eq_finiteProbMeasure]
    exact ⟨hγ'.fst_map_pair i j, hγ'.snd_map_pair i j⟩
  obtain ⟨W, hW, hW_eq⟩ :=
    MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq (y i) (y j) hw hw hπ
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ (m : ℝ) * W k l
  have hpair_meas : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin 1) ↦ (z i, z j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hint_γ' : ∫ z, ‖z i - z j‖ ^ 2 ∂γ' =
      (m : ℝ)⁻¹ * ∑ k : Fin m, ∑ l : Fin m, M k l * (y i k 0 - y j l 0) ^ 2 := by
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ‖p.1 - p.2‖ ^ 2) := by fun_prop
    change ∫ z, (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ‖p.1 - p.2‖ ^ 2) (z i, z j) ∂γ' = _
    rw [← integral_map hpair_meas.aemeasurable hcont.aestronglyMeasurable, ← hW_eq,
      MeasureTheory.integral_discreteCouplingMeasure (y i) (y j) hW.nonneg]
    simp only [smul_eq_mul, norm_sq_finOne, M, Matrix.of_apply]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp [hm_pos.ne']
  have hint_com : ∫ z, ‖z i - z j‖ ^ 2 ∂permMultiPlan y (fun _ ↦ 1) =
      (m : ℝ)⁻¹ * ∑ k : Fin m, (y i k 0 - y j k 0) ^ 2 := by
    rw [integral_permMultiPlan, smul_eq_mul]; simp [norm_sq_finOne]
  rw [hint_com, hint_γ']
  exact mul_le_mul_of_nonneg_left
    (sum_doublyStochastic_sq_sub_ge (doublyStochastic_of_isDiscreteCoupling_uniform hW)
      (hy i) (hy j)) (by positivity)

/-- **One-dimensional comonotone optimality**: for `d = 1` and any `N ≥ 1`, `m : ℕ`,
`comonotoneMultiPlan x` is an optimal multi-marginal coupling for `quadraticMultiCost` and the
empirical marginals `fun i ↦ empiricalMeasure (x i)`. -/
theorem isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan {N m : ℕ} [NeZero N]
    (x : Fin N → Fin m → EuclideanSpace ℝ (Fin 1)) :
    IsOptimalMultiCoupling quadraticMultiCost (fun i ↦ empiricalMeasure (x i))
      (comonotoneMultiPlan x) := by
  let y : Fin N → Fin m → EuclideanSpace ℝ (Fin 1) := fun i ↦ sortedEmpiricalTuple (x i)
  have hy_emp : (fun i ↦ empiricalMeasure (x i)) = (fun i ↦ empiricalMeasure (y i)) :=
    funext fun i ↦ (empiricalMeasure_sortedEmpiricalTuple (x i)).symm
  rw [hy_emp, comonotoneMultiPlan_eq_permMultiPlan_sorted,
    isOptimalMultiCoupling_empiricalMeasure_iff]
  refine ⟨isMultiCoupling_permMultiPlan y (fun _ ↦ 1), fun γ' hγ' ↦ ?_⟩
  cases m with
  | zero =>
      have h0 : permMultiPlan y (fun _ ↦ 1) = 0 := by simp [permMultiPlan_def]
      have hγ'0 : γ' = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        have huniv : γ' Set.univ = (γ'.map (Function.eval 0)) Set.univ := by
          rw [Measure.map_apply (measurable_pi_apply 0) MeasurableSet.univ, Set.preimage_univ]
        rw [huniv, hγ'.marginal_eq 0, empiricalMeasure_eq_sum_dirac]; simp
      rw [h0, hγ'0]
  | succ n =>
      rw [integral_quadraticMultiCost_eq_sum_pair y (isMultiCoupling_permMultiPlan y (fun _ ↦ 1)),
        integral_quadraticMultiCost_eq_sum_pair y hγ']
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        pair_integral_comonotone_le y (fun k ↦ monotone_sortedEmpiricalTuple (x k)) hγ' i j

/-- **Uniqueness of optimal multi-couplings in `d = 1` for strict empirical marginals**: when
`μ i ∈ strictEmpiricalMeasures m 1` for every `i : Fin N` (`N ≥ 1`, `m ≥ 1`), the optimal
multi-coupling for `quadraticMultiCost` is unique. -/
theorem unique_isOptimalMultiCoupling_quadraticMultiCost_of_strictEmpiricalMeasures_finOne
    {N m : ℕ} [NeZero N] [NeZero m]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ : ∀ i, μ i ∈ strictEmpiricalMeasures m 1)
    {γ₁ γ₂ : Measure (Fin N → EuclideanSpace ℝ (Fin 1))}
    (hγ₁ : IsOptimalMultiCoupling quadraticMultiCost μ γ₁)
    (hγ₂ : IsOptimalMultiCoupling quadraticMultiCost μ γ₂) :
    γ₁ = γ₂ := by
  classical
  choose x' hx' using fun i ↦ mem_strictEmpiricalMeasures_iff.mp (hμ i)
  have hx'_inj : ∀ i, Function.Injective (x' i) := fun i ↦ (hx' i).1
  have hx'_eq : ∀ i, μ i = empiricalMeasure (x' i) := fun i ↦ (hx' i).2
  let y : Fin N → Fin m → EuclideanSpace ℝ (Fin 1) := fun i ↦ sortedEmpiricalTuple (x' i)
  have hy_inj : ∀ i, Function.Injective (y i) := fun i ↦
    (hx'_inj i).comp (Tuple.sort _).injective
  have hy_strict : ∀ i, StrictMono (fun k ↦ y i k 0) := fun i ↦
    (monotone_sortedEmpiricalTuple (x' i)).strictMono_of_injective fun k l hkl ↦
      hy_inj i (by ext r; fin_cases r; exact hkl)
  have hμ_eq : μ = fun i ↦ empiricalMeasure (y i) := funext fun i ↦ by
    rw [hx'_eq i, empiricalMeasure_sortedEmpiricalTuple]
  let γ₀ := permMultiPlan y (fun _ ↦ 1)
  have hγ₀_opt : IsOptimalMultiCoupling quadraticMultiCost μ γ₀ := by
    dsimp only [γ₀, y]
    rw [funext hx'_eq, ← comonotoneMultiPlan_eq_permMultiPlan_sorted x']
    exact isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan x'
  have huniq : ∀ γ : Measure (Fin N → EuclideanSpace ℝ (Fin 1)),
      IsOptimalMultiCoupling quadraticMultiCost μ γ → γ = γ₀ := by
    intro γ hγ
    have hγ_coup : TauCeti.Measure.IsMultiCoupling γ (fun i ↦ empiricalMeasure (y i)) :=
      hμ_eq ▸ hγ.isMultiCoupling
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    have htot_eq : ∫ z, quadraticMultiCost z ∂γ = ∫ z, quadraticMultiCost z ∂γ₀ :=
      le_antisymm (hγ.integral_le hγ₀_opt.isMultiCoupling hγ₀_opt.integrable)
        (hγ₀_opt.integral_le hγ.isMultiCoupling hγ.integrable)
    rw [integral_quadraticMultiCost_eq_sum_pair y hγ_coup,
      integral_quadraticMultiCost_eq_sum_pair y (isMultiCoupling_permMultiPlan y (fun _ ↦ 1))]
      at htot_eq
    change ∑ i, ∑ j, ∫ z, ‖z i - z j‖ ^ 2 ∂γ =
      ∑ i, ∑ j, ∫ z, ‖z i - z j‖ ^ 2 ∂γ₀ at htot_eq
    have hpair_eq : ∀ i j : Fin N,
        ∫ z, ‖z i - z j‖ ^ 2 ∂γ = ∫ z, ‖z i - z j‖ ^ 2 ∂γ₀ := by
      have hge : ∀ i ∈ (Finset.univ : Finset (Fin N)),
          0 ≤ ∑ j : Fin N, ((∫ z, ‖z i - z j‖ ^ 2 ∂γ) - (∫ z, ‖z i - z j‖ ^ 2 ∂γ₀)) :=
        fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr
          (pair_integral_comonotone_le y (fun k ↦ (hy_strict k).monotone) hγ_coup i j)
      have hsum0 : ∑ i : Fin N, ∑ j : Fin N,
          ((∫ z, ‖z i - z j‖ ^ 2 ∂γ) - (∫ z, ‖z i - z j‖ ^ 2 ∂γ₀)) = 0 := by
        simp only [Finset.sum_sub_distrib, htot_eq, sub_self]
      intro i j
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum0 i (Finset.mem_univ i)
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ sub_nonneg.mpr
        (pair_integral_comonotone_le y (fun k ↦ (hy_strict k).monotone) hγ_coup i j')).mp
        hi0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp hj0
    let w : Fin m → ℝ := fun _ ↦ (m : ℝ)⁻¹
    have hw : MeasureTheory.IsWeightVec w := by
      simp [MeasureTheory.isWeightVec_iff, w, Fintype.card_fin]
    have hconc_i : ∀ i : Fin N,
        γ {z : Fin N → EuclideanSpace ℝ (Fin 1) |
          (z 0, z i) ∉ Set.range (fun k : Fin m ↦ (y 0 k, y i k))} = 0 := by
      intro i
      have hπ : TauCeti.IsCoupling (γ.map fun z ↦ (z 0, z i))
          (MeasureTheory.finiteProbMeasure (y 0) w) (MeasureTheory.finiteProbMeasure (y i) w) := by
        rw [← empiricalMeasure_eq_finiteProbMeasure, ← empiricalMeasure_eq_finiteProbMeasure]
        exact ⟨hγ_coup.fst_map_pair 0 i, hγ_coup.snd_map_pair 0 i⟩
      obtain ⟨W, hW, hW_eq⟩ :=
        MeasureTheory.exists_isDiscreteCoupling_discreteCouplingMeasure_eq (y 0) (y i) hw hw hπ
      let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k l ↦ (m : ℝ) * W k l
      have hpair_meas : Measurable (fun z : Fin N → EuclideanSpace ℝ (Fin 1) ↦ (z 0, z i)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply i)
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          ‖p.1 - p.2‖ ^ 2) := by fun_prop
      have hint_γ : ∫ z, ‖z 0 - z i‖ ^ 2 ∂γ =
          (m : ℝ)⁻¹ * ∑ k : Fin m, ∑ l : Fin m, M k l * (y 0 k 0 - y i l 0) ^ 2 := by
        change ∫ z, (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
            ‖p.1 - p.2‖ ^ 2) (z 0, z i) ∂γ = _
        rw [← integral_map hpair_meas.aemeasurable hcont.aestronglyMeasurable, ← hW_eq,
          MeasureTheory.integral_discreteCouplingMeasure (y 0) (y i) hW.nonneg]
        simp only [smul_eq_mul, norm_sq_finOne, M, Matrix.of_apply]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_; field_simp [hm_pos.ne']
      have hint_γ₀ : ∫ z, ‖z 0 - z i‖ ^ 2 ∂γ₀ =
          (m : ℝ)⁻¹ * ∑ k : Fin m, (y 0 k 0 - y i k 0) ^ 2 := by
        rw [integral_permMultiPlan, smul_eq_mul]; simp [norm_sq_finOne]
      have hM_sq : ∑ k : Fin m, ∑ l : Fin m, M k l * (y 0 k 0 - y i l 0) ^ 2 =
          ∑ k : Fin m, (y 0 k 0 - y i k 0) ^ 2 := by
        have h := hpair_eq 0 i; rw [hint_γ, hint_γ₀, mul_eq_mul_left_iff] at h
        exact h.resolve_right (inv_ne_zero hm_pos.ne')
      have hM_one : M = 1 := eq_one_of_sum_doublyStochastic_sq_sub_eq
        (doublyStochastic_of_isDiscreteCoupling_uniform hW) (hy_strict 0) (hy_strict i) hM_sq
      have hW_diag : ∀ k l : Fin m, k ≠ l → W k l = 0 := fun k l hkl ↦ by
        have h0 := congrArg (fun A : Matrix (Fin m) (Fin m) ℝ ↦ (m : ℝ)⁻¹ * A k l) hM_one
        simp only [M, Matrix.of_apply, inv_mul_cancel_left₀ hm_pos.ne', Matrix.one_apply_ne hkl,
          mul_zero] at h0
        exact h0
      let R : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
        Set.range (fun k : Fin m ↦ (y 0 k, y i k))
      have hR_meas : MeasurableSet R := (Set.finite_range _).isClosed.measurableSet
      rw [show {z : Fin N → EuclideanSpace ℝ (Fin 1) | (z 0, z i) ∉ R} =
            (fun z ↦ (z 0, z i)) ⁻¹' Rᶜ by rfl,
        ← Measure.map_apply hpair_meas hR_meas.compl, ← hW_eq,
        MeasureTheory.discreteCouplingMeasure_def, sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [sum_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hkl : k = l
      · subst hkl; have hmem : (y 0 k, y i k) ∈ R := ⟨k, rfl⟩
        simp [Measure.dirac_apply' _ hR_meas.compl, hmem]
      · simp [hW_diag k l hkl]
    let p : Fin m → Fin N → EuclideanSpace ℝ (Fin 1) := fun k i ↦ y i k
    let P : Set (Fin N → EuclideanSpace ℝ (Fin 1)) := Set.range p
    have hP_meas : MeasurableSet P := (Set.finite_range p).isClosed.measurableSet
    have hP_null : γ Pᶜ = 0 := by
      have hsub : Pᶜ ⊆ ⋃ i : Fin N,
          {z : Fin N → EuclideanSpace ℝ (Fin 1) |
            (z 0, z i) ∉ Set.range (fun k : Fin m ↦ (y 0 k, y i k))} := by
        intro z hz; rw [Set.mem_iUnion]; by_contra! hall
        simp only [Set.mem_ofPred_eq, not_not] at hall
        obtain ⟨k₀, hk₀⟩ := hall 0; refine hz ⟨k₀, funext fun i ↦ ?_⟩
        obtain ⟨ki, hki⟩ := hall i
        have hki_eq : ki = k₀ := hy_inj 0 ((Prod.mk.inj hki).1.trans (Prod.mk.inj hk₀).1.symm)
        simpa [p, hki_eq] using (Prod.mk.inj hki).2
      exact measure_mono_null hsub (measure_iUnion_null_iff.mpr hconc_i)
    have hp_inj : Function.Injective p := fun k l hkl ↦ hy_inj 0 (congrFun hkl 0)
    have hatom : ∀ k : Fin m, γ {p k} = (m : ℝ≥0∞)⁻¹ := by
      intro k
      have hpre : Function.eval 0 ⁻¹' ({y 0 k} : Set (EuclideanSpace ℝ (Fin 1))) ∩ P = {p k} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, P, Set.mem_range]
        refine ⟨?_, fun hz ↦ ⟨by simp [hz, p], ⟨k, hz.symm⟩⟩⟩
        rintro ⟨hz0, ⟨l, rfl⟩⟩; have hlk : l = k := hy_inj 0 hz0; subst hlk; rfl
      have hmarg0 : (γ.map (Function.eval 0)) {y 0 k} = (m : ℝ≥0∞)⁻¹ := by
        rw [hγ_coup.marginal_eq 0, empiricalMeasure_eq_sum_dirac, sum_apply,
          Finset.sum_eq_single k (fun l _ hl ↦ by simp [(hy_inj 0).ne hl.symm])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hadd := measure_inter_add_sdiff (μ := γ)
        (Function.eval 0 ⁻¹' ({y 0 k} : Set (EuclideanSpace ℝ (Fin 1)))) hP_meas
      rw [measure_mono_null (Set.sdiff_subset_compl _ _) hP_null, add_zero,
        ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _), hmarg0] at hadd
      rwa [← hpre]
    ext s hs
    have hs_split : γ s = γ (s ∩ P) := by
      rw [← measure_inter_add_sdiff s hP_meas,
        measure_mono_null (Set.sdiff_subset_compl s P) hP_null, add_zero]
    have hinter : s ∩ P = ⋃ k ∈ (Finset.univ : Finset (Fin m)),
        if p k ∈ s then ({p k} : Set (Fin N → EuclideanSpace ℝ (Fin 1))) else ∅ := by
      ext z; simp only [Set.mem_inter_iff, P, Set.mem_range, Finset.mem_univ, Set.mem_iUnion,
        exists_prop, true_and]
      constructor
      · rintro ⟨hzs, ⟨k, rfl⟩⟩; exact ⟨k, by simp [hzs]⟩
      · rintro ⟨k, hk⟩; split_ifs at hk with hks
        · rw [Set.mem_singleton_iff] at hk; subst hk; exact ⟨hks, ⟨k, rfl⟩⟩
        · simp at hk
    rw [hs_split, hinter, measure_biUnion_finset]
    · simp only [γ₀, permMultiPlan_def, Equiv.Perm.coe_one, id_eq, sum_apply, smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs with hks
      · simp [hatom k]
      · simp
    · intro k _ l _ hkl; dsimp [Function.onFun]; split_ifs <;> simp [hp_inj.ne hkl]
    · intro k _; split_ifs; · exact measurableSet_singleton _
      · exact MeasurableSet.empty
  exact (huniq γ₁ hγ₁).trans (huniq γ₂ hγ₂).symm

/-- **One-dimensional existence of Monge solutions**: for `d = 1`, `N ≥ 1`, and `m : ℕ`, whenever
`μ 0 ∈ strictEmpiricalMeasures m 1` and `μ i ∈ empiricalMeasures m 1` for all `i`, the
multi-marginal optimal transport problem for `quadraticMultiCost` admits a Monge solution. -/
theorem hasMongeSolution_finOne_of_strictEmpiricalMeasures {N m : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin 1))}
    (hμ₀ : μ 0 ∈ strictEmpiricalMeasures m 1) (hμ : ∀ i, μ i ∈ empiricalMeasures m 1) :
    HasMongeSolution quadraticMultiCost μ := by
  classical
  rw [mem_strictEmpiricalMeasures_iff] at hμ₀
  obtain ⟨x₀, hx₀_inj, hμ₀_eq⟩ := hμ₀
  choose x' hx' using fun i ↦ mem_empiricalMeasures_iff.mp (hμ i)
  let x : Fin N → Fin m → EuclideanSpace ℝ (Fin 1) := fun i ↦ if i = 0 then x₀ else x' i
  have hx_eq : ∀ i, empiricalMeasure (x i) = μ i := fun i ↦ by
    dsimp [x]; split_ifs with hi; · subst hi; exact hμ₀_eq.symm
    · exact hx' i
  have hμ_eq : μ = fun i ↦ empiricalMeasure (x i) := funext fun i ↦ (hx_eq i).symm
  let τ : Fin N → Equiv.Perm (Fin m) := fun i ↦ Tuple.sort (fun k ↦ x i k 0)
  let σ : Fin N → Equiv.Perm (Fin m) := fun i ↦ if i = 0 then 1 else τ i * (τ 0)⁻¹
  have hplan_eq : permMultiPlan x σ = comonotoneMultiPlan x := by
    rw [comonotoneMultiPlan_def, permMultiPlan_def, permMultiPlan_def]
    refine (Equiv.sum_comp (τ 0)
      (fun k ↦ ((m : ℝ≥0∞)⁻¹) • Measure.dirac (fun i ↦ x i (σ i k)))).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2; funext i; dsimp [σ]; split_ifs with hi
    · subst hi; simp [τ]
    · simp [τ, Equiv.Perm.mul_apply]
  rw [hasMongeSolution_iff]
  refine ⟨permMultiPlan x σ, ?_⟩
  rw [isMongeSolution_iff]
  refine ⟨?_, ?_⟩
  · rw [hμ_eq]; exact isMongeMultiCoupling_permMultiPlan (x := x) hx₀_inj (by simp [σ])
  · rw [hμ_eq, hplan_eq]; exact isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan x

/-- **Barycentric convexity of `empiricalMeasures m 1` in dimension `d = 1`**: for every `m ≥ 1`,
`N ≥ 1`, and `μ i ∈ empiricalMeasures m 1`, every `2`-Wasserstein barycenter `ν` of `μ` belongs
to `empiricalMeasures m 1`. -/
theorem isBarycentricallyConvex_empiricalMeasures_finOne (m : ℕ) [NeZero m] :
    IsBarycentricallyConvex (empiricalMeasures m 1) := by
  classical
  rw [isBarycentricallyConvex_iff]
  intro N _ μ hμ ν hν
  choose x hx using fun i ↦ mem_empiricalMeasures_iff.mp (hμ i)
  have hμ_eq : μ = fun i ↦ empiricalMeasure (x i) := funext fun i ↦ (hx i).symm
  let y : Fin N → Fin m → EuclideanSpace ℝ (Fin 1) := fun i ↦ sortedEmpiricalTuple (x i)
  have hopt : IsOptimalMultiCoupling quadraticMultiCost μ (comonotoneMultiPlan x) := by
    rw [hμ_eq]; exact isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan x
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by rw [hμ_eq]; infer_instance
  have hmem : ∀ i, MemLp id 2 (μ i) := fun i ↦ by rw [hμ_eq]; exact memLp_id_two_empiricalMeasure _
  let meanMap : (Fin N → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) :=
    fun z ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, z i
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) := (comonotoneMultiPlan x).map meanMap
  have hν₀_bary : IsWassersteinBarycenter μ ν₀ :=
    isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling hmem hopt
  have hν₀_emp : ν₀ ∈ empiricalMeasures m 1 := by
    rw [mem_empiricalMeasures_iff]
    refine ⟨fun k : Fin m ↦ meanMap (fun i : Fin N ↦ y i k), ?_⟩
    dsimp [ν₀]; rw [comonotoneMultiPlan_eq_permMultiPlan_sorted,
      map_permMultiPlan y (fun _ ↦ 1) (by fun_prop)]; rfl
  rw [isWassersteinBarycenter_iff] at hν hν₀_bary
  have := TauCeti.WassersteinSpace.borelSpace (X := ℝ) (p := 2) ENNReal.ofNat_ne_top
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵢ ℝ :=
    { toEquiv :=
        { toFun := fun z ↦ z 0
          invFun := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
          left_inv := fun z ↦ by ext r; fin_cases r; rfl
          right_inv := fun _ ↦ rfl }
      isometry_toFun := Isometry.of_dist_eq fun z₁ z₂ ↦ by
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs] }
  let Φ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) ≃ᵢ
      TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mapIsometryEquiv (p := 2)
      e.toHomeomorph.toMeasurableEquiv e.isometry
  let mkW : ∀ η : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure η → TauCeti.HasFiniteMoment 2 η →
      TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    fun η hprobη hmomη ↦ TauCeti.WassersteinSpace.mk ⟨η, hprobη⟩ hmomη
  have hmkW_coe : ∀ (η : Measure (EuclideanSpace ℝ (Fin 1)))
      (hp : IsProbabilityMeasure η) (hm : TauCeti.HasFiniteMoment 2 η),
      ((mkW η hp hm : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))) = η := fun η hp hm ↦
    (congrArg ProbabilityMeasure.toMeasure
      (TauCeti.WassersteinSpace.coe_mk ⟨η, hp⟩ hm)).trans (ProbabilityMeasure.coe_mk η hp)
  let μW : Fin N → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) :=
    fun i ↦ mkW (μ i) (hprob i) (by rw [hμ_eq]; exact hasFiniteMoment_two_empiricalMeasure _)
  let νW := mkW ν hν.1 hν.2.1
  let ν₀W := mkW ν₀ hν₀_bary.1 hν₀_bary.2.1
  have hμW_coe : (fun i ↦ ((μW i : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))) = μ := funext fun i ↦ hmkW_coe _ _ _
  have hνW_coe : ((νW : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = ν := hmkW_coe _ _ _
  have hν₀W_coe : ((ν₀W : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1))) = ν₀ := hmkW_coe _ _ _
  have hpush_frechet : ∀ w : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)),
      TauCeti.IsFrechetBarycenter 2
        (∑ i : Fin N, ((N : ℝ≥0)⁻¹) • Measure.dirac (μW i)) w →
      TauCeti.IsFrechetBarycenter 2
        (∑ i : Fin N, ((N : ℝ≥0)⁻¹) • Measure.dirac (Φ (μW i))) (Φ w) := by
    intro w hw
    have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    rw [TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
      (X := ℝ) (p := 2) (w := fun _ : Fin N ↦ (N : ℝ≥0)⁻¹) ENNReal.ofNat_ne_top
      (fun i ↦ Φ (μW i)) (Φ w), isMinOn_univ_iff]
    have hmin_w :=
      (TauCeti.WassersteinSpace.isFrechetBarycenter_sum_smul_dirac_iff_isMinOn
        (X := EuclideanSpace ℝ (Fin 1)) (p := 2)
        (w := fun _ : Fin N ↦ (N : ℝ≥0)⁻¹) ENNReal.ofNat_ne_top μW w).mp hw
    intro z
    have hle := isMinOn_iff.mp hmin_w (Φ.symm z) (Set.mem_univ _)
    have hd1 : ∀ i : Fin N,
        TauCeti.wassersteinEDist 2
          ((Φ w : ProbabilityMeasure ℝ) : Measure ℝ)
          ((Φ (μW i) : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.wassersteinEDist 2
          ((w : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          ((μW i : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) := fun i ↦ by
      simpa only [TauCeti.WassersteinSpace.edist_def] using Φ.isometry.edist_eq w (μW i)
    have hd2 : ∀ i : Fin N,
        TauCeti.wassersteinEDist 2
          ((z : ProbabilityMeasure ℝ) : Measure ℝ)
          ((Φ (μW i) : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.wassersteinEDist 2
          ((Φ.symm z : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1)))
          ((μW i : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
            Measure (EuclideanSpace ℝ (Fin 1))) := fun i ↦ by
      have h := Φ.isometry.edist_eq (Φ.symm z) (μW i)
      rw [Φ.apply_symm_apply] at h
      simpa only [TauCeti.WassersteinSpace.edist_def] using h
    simpa [hd1, hd2] using hle
  have hprob_bar : IsProbabilityMeasure
      (∑ i : Fin N, ((N : ℝ≥0)⁻¹) • Measure.dirac (Φ (μW i))) := by
    refine ⟨?_⟩
    simp [sum_apply, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (ENNReal.natCast_ne_top N)]
  have hν_fb : TauCeti.IsFrechetBarycenter 2
      (∑ i : Fin N, ((N : ℝ≥0)⁻¹) • Measure.dirac (μW i)) νW :=
    (isWassersteinBarycenter_iff_isFrechetBarycenter νW).mp
      (hνW_coe.symm ▸ hμW_coe.symm ▸ isWassersteinBarycenter_iff.mpr hν)
  have hν₀_fb : TauCeti.IsFrechetBarycenter 2
      (∑ i : Fin N, ((N : ℝ≥0)⁻¹) • Measure.dirac (μW i)) ν₀W :=
    (isWassersteinBarycenter_iff_isFrechetBarycenter ν₀W).mp
      (hν₀W_coe.symm ▸ hμW_coe.symm ▸ isWassersteinBarycenter_iff.mpr hν₀_bary)
  have heq_Φ : Φ νW = Φ ν₀W :=
    dist_eq_zero.mp ((hpush_frechet νW hν_fb).dist_eq_zero (hpush_frechet ν₀W hν₀_fb))
  have heq_meas : ν = ν₀ := by
    rw [← hνW_coe, ← hν₀W_coe]
    exact congrArg (fun u : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) ↦
      ((u : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))))
      (Φ.injective heq_Φ)
  exact heq_meas ▸ hν₀_emp

end Papers.arxiv_2401_12417
