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

public import Papers.arxiv_2401_12417.Defs

/-!
# Monge Solutions and Barycenters for 2-Empirical Marginals

This module formalizes under standard Lean axioms the positive existence theory for
multi-marginal optimal transport with quadratic cost and $2$-empirical marginals on
`EuclideanSpace ℝ (Fin d)`:

1. **Centering and sign-maximization coupling**: the centered half-differences `centeredHalfDiff`,
   marginal midpoints `twoPointMean`, sign-maximizing choice `twoPointMaxSigns` (with maximality
   certificate `twoPointMaxSigns_spec`), aligned and antipodal tuples `twoPointOptimalTuple` and
   `twoPointAntipodalTuple`, and the two-point coupling `twoPointOptimalPlan`.
2. **Optimality and Monge structure**: proof that `twoPointOptimalPlan` is a multi-marginal
   coupling (`isMultiCoupling_twoPointOptimalPlan`), minimizes `quadraticMultiCost` via the
   centered negative squared sum formulation
   (`isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan`), and is of Monge form
   whenever the first marginal has two distinct points
   (`isMongeMultiCoupling_twoPointOptimalPlan`).
3. **Existence of Monge solutions, sharpness, and $2$-empirical barycenters**: existence of a
   Monge solution for $2$-empirical marginals when the first marginal has two distinct support
   points (`hasMongeSolution_twoPointSupport`), the sharp equivalence
   `hasMongeSolution_empiricalMeasures_two_iff` when at least one marginal has two distinct
   points, existence of a $2$-empirical `2`-Wasserstein barycenter for arbitrary $2$-empirical
   marginals (`exists_empirical_isWassersteinBarycenter_twoPointSupport`), and non-uniqueness of
   barycenters in `empiricalMeasures 2 d` for `d ≥ 2`
   (`not_isBarycentricallyConvex_empiricalMeasures_two`).

## Main declarations

- `Papers.arxiv_2401_12417.centeredHalfDiff`, `Papers.arxiv_2401_12417.twoPointMean`,
  `Papers.arxiv_2401_12417.twoPointMaxSigns`, `Papers.arxiv_2401_12417.twoPointMaxSigns_spec`.
- `Papers.arxiv_2401_12417.twoPointOptimalTuple`,
  `Papers.arxiv_2401_12417.twoPointAntipodalTuple`,
  `Papers.arxiv_2401_12417.twoPointOptimalPlan`,
  `Papers.arxiv_2401_12417.twoPointOptimalPlan_eq_permMultiPlan`.
- `Papers.arxiv_2401_12417.isMultiCoupling_twoPointOptimalPlan`,
  `Papers.arxiv_2401_12417.isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan`,
  `Papers.arxiv_2401_12417.isMongeMultiCoupling_twoPointOptimalPlan`.
- `Papers.arxiv_2401_12417.hasMongeSolution_twoPointSupport`,
  `Papers.arxiv_2401_12417.hasMongeSolution_empiricalMeasures_two_iff`,
  `Papers.arxiv_2401_12417.exists_empirical_isWassersteinBarycenter_twoPointSupport`,
  `Papers.arxiv_2401_12417.not_isBarycentricallyConvex_empiricalMeasures_two`.

## Source correspondence

- Section 3 (`Wasserstein_Barycenter.tex`, lines 236–279):
  centering reduction and sign-maximizing two-point coupling (`centeredHalfDiff`, `twoPointMean`,
  `twoPointMaxSigns`, `twoPointOptimalTuple`, `twoPointAntipodalTuple`, `twoPointOptimalPlan`,
  `isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan`,
  `isMongeMultiCoupling_twoPointOptimalPlan`), existence of Monge solutions for $2$-empirical
  marginals (`hasMongeSolution_twoPointSupport` and sharpness characterization
  `hasMongeSolution_empiricalMeasures_two_iff`), and existence of a $2$-empirical Wasserstein
  barycenter (`exists_empirical_isWassersteinBarycenter_twoPointSupport`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2401_12417

/-! ### 1. Centering and Sign-Maximizing Two-Point Coupling -/

/-- The centered half-difference $\frac{1}{2}(x_{i,0} - x_{i,1})$ of the $i$-th two-point
configuration in `EuclideanSpace ℝ (Fin d)`. -/
def centeredHalfDiff {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ)⁻¹ • (x i 0 - x i 1)

/-- Definitional unfolding of `centeredHalfDiff`. -/
theorem centeredHalfDiff_def {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    centeredHalfDiff x = fun i ↦ (2 : ℝ)⁻¹ • (x i 0 - x i 1) := by rfl

/-- Pointwise evaluation of `centeredHalfDiff`. -/
@[simp, grind =]
theorem centeredHalfDiff_apply {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    centeredHalfDiff x i = (2 : ℝ)⁻¹ • (x i 0 - x i 1) := by rfl

/-- The midpoint $\frac{1}{2}(x_{i,0} + x_{i,1})$ of the $i$-th two-point configuration in
`EuclideanSpace ℝ (Fin d)`. -/
def twoPointMean {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    EuclideanSpace ℝ (Fin d) :=
  (2 : ℝ)⁻¹ • (x i 0 + x i 1)

/-- Definitional unfolding of `twoPointMean`. -/
theorem twoPointMean_def {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    twoPointMean x = fun i ↦ (2 : ℝ)⁻¹ • (x i 0 + x i 1) := by rfl

/-- Pointwise evaluation of `twoPointMean`. -/
@[simp, grind =]
theorem twoPointMean_apply {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    twoPointMean x i = (2 : ℝ)⁻¹ • (x i 0 + x i 1) := by rfl

private theorem sub_twoPointMean_zero {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    x i 0 - twoPointMean x i = centeredHalfDiff x i := by
  rw [twoPointMean_apply, centeredHalfDiff_apply]; module

private theorem sub_twoPointMean_one {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    x i 1 - twoPointMean x i = -centeredHalfDiff x i := by
  rw [twoPointMean_apply, centeredHalfDiff_apply]; module

private theorem map_add_of_measurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ ν : Measure α) :
    (μ + ν).map f = μ.map f + ν.map f := by
  simp [Measure.map_add, hf]

private theorem map_twoPointAverage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {f : α → β} (hf : Measurable f) (a b : α) :
    ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac a + Measure.dirac b)).map f =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (f a) + Measure.dirac (f b)) := by
  rw [Measure.map_smul (hf := hf.aemeasurable), map_add_of_measurable hf,
    Measure.map_dirac, Measure.map_dirac]

/-- A sign pattern $\varepsilon \in \{\mathrm{false}, \mathrm{true}\}^N$ maximizing
$\left\|\sum_{i=1}^N (-1)^{\varepsilon_i} v_i\right\|^2$ where
$v_i = \frac{1}{2}(x_{i,0} - x_{i,1})$ is `centeredHalfDiff x i`. -/
def twoPointMaxSigns {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) : Fin N → Bool :=
  Classical.choose <|
    Finset.exists_max_image (Finset.univ : Finset (Fin N → Bool))
      (fun ε ↦ ‖∑ i : Fin N, if ε i then centeredHalfDiff x i else -centeredHalfDiff x i‖ ^ 2)
      Finset.univ_nonempty

/-- Definitional unfolding of `twoPointMaxSigns`. -/
theorem twoPointMaxSigns_def {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    twoPointMaxSigns x =
      Classical.choose
        (Finset.exists_max_image (Finset.univ : Finset (Fin N → Bool))
          (fun ε ↦
            ‖∑ i : Fin N, if ε i then centeredHalfDiff x i else -centeredHalfDiff x i‖ ^ 2)
          Finset.univ_nonempty) := by rfl

/-- Maximality property of `twoPointMaxSigns x`: no sign choice `ε : Fin N → Bool` yields a larger
squared norm of the signed sum of centered half-differences. -/
theorem twoPointMaxSigns_spec {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (ε : Fin N → Bool) :
    ‖∑ i : Fin N, if ε i then centeredHalfDiff x i else -centeredHalfDiff x i‖ ^ 2 ≤
      ‖∑ i : Fin N,
        if twoPointMaxSigns x i then centeredHalfDiff x i else -centeredHalfDiff x i‖ ^ 2 :=
  (Classical.choose_spec <|
    Finset.exists_max_image (Finset.univ : Finset (Fin N → Bool))
      (fun ε' ↦
        ‖∑ i : Fin N, if ε' i then centeredHalfDiff x i else -centeredHalfDiff x i‖ ^ 2)
      Finset.univ_nonempty).2 ε (Finset.mem_univ ε)

/-- The sign-aligned $N$-tuple $\hat{x} = (x_{0, \alpha_0}, \dots, x_{N-1, \alpha_{N-1}})$ selected
by `twoPointMaxSigns x`. -/
def twoPointOptimalTuple {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if twoPointMaxSigns x i then x i 0 else x i 1

/-- Definitional unfolding of `twoPointOptimalTuple`. -/
theorem twoPointOptimalTuple_def {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    twoPointOptimalTuple x = fun i ↦ if twoPointMaxSigns x i then x i 0 else x i 1 := by rfl

/-- Pointwise evaluation of `twoPointOptimalTuple`. -/
@[simp, grind =]
theorem twoPointOptimalTuple_apply {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    twoPointOptimalTuple x i = if twoPointMaxSigns x i then x i 0 else x i 1 := by rfl

/-- The antipodal $N$-tuple $\check{x}$ obtained by taking the complementary support point in each
marginal opposite to `twoPointOptimalTuple x`. -/
def twoPointAntipodalTuple {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  if twoPointMaxSigns x i then x i 1 else x i 0

/-- Definitional unfolding of `twoPointAntipodalTuple`. -/
theorem twoPointAntipodalTuple_def {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    twoPointAntipodalTuple x = fun i ↦ if twoPointMaxSigns x i then x i 1 else x i 0 := by rfl

/-- Pointwise evaluation of `twoPointAntipodalTuple`. -/
@[simp, grind =]
theorem twoPointAntipodalTuple_apply {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d))
    (i : Fin N) :
    twoPointAntipodalTuple x i = if twoPointMaxSigns x i then x i 1 else x i 0 := by rfl

/-- The two-point coupling $\gamma = \frac{1}{2}(\delta_{\hat{x}} + \delta_{\check{x}})$ pairing
the sign-aligned tuple `twoPointOptimalTuple x` with its antipodal tuple
`twoPointAntipodalTuple x`. -/
def twoPointOptimalPlan {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  (2 : ℝ≥0∞)⁻¹ •
    (Measure.dirac (twoPointOptimalTuple x) + Measure.dirac (twoPointAntipodalTuple x))

/-- Definitional unfolding of `twoPointOptimalPlan`. -/
theorem twoPointOptimalPlan_def {N d : ℕ} (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    twoPointOptimalPlan x =
      (2 : ℝ≥0∞)⁻¹ •
        (Measure.dirac (twoPointOptimalTuple x) + Measure.dirac (twoPointAntipodalTuple x)) := by
  rfl

/-- `twoPointOptimalPlan x` equals the permutation multi-plan `permMultiPlan x σ` with
`σ i = 1` when `twoPointMaxSigns x i = true` and `σ i = Equiv.swap 0 1` otherwise. -/
theorem twoPointOptimalPlan_eq_permMultiPlan {N d : ℕ}
    (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    twoPointOptimalPlan x =
      permMultiPlan x (fun i ↦ if twoPointMaxSigns x i then 1 else Equiv.swap 0 1) := by
  rw [twoPointOptimalPlan_def, permMultiPlan_def, Fin.sum_univ_two, Nat.cast_ofNat, smul_add]
  congr 3
  · funext i; dsimp [twoPointOptimalTuple]; split_ifs <;> simp
  · funext i; dsimp [twoPointAntipodalTuple]; split_ifs <;> simp

/-! ### 2. Coupling Feasibility, Quadratic Optimality, and Monge Structure -/

/-- `twoPointOptimalPlan x` is a multi-marginal coupling of the $2$-empirical marginals
`fun i ↦ empiricalMeasure (x i)`. -/
theorem isMultiCoupling_twoPointOptimalPlan {N d : ℕ}
    (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    TauCeti.Measure.IsMultiCoupling (twoPointOptimalPlan x) (fun i ↦ empiricalMeasure (x i)) := by
  rw [twoPointOptimalPlan_eq_permMultiPlan]
  exact isMultiCoupling_permMultiPlan x _

/-- `twoPointOptimalPlan x` is an optimal multi-marginal coupling for `quadraticMultiCost` and the
$2$-empirical marginals `fun i ↦ empiricalMeasure (x i)` (`N ≥ 1`). -/
theorem isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan {N d : ℕ} [NeZero N]
    (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) :
    IsOptimalMultiCoupling quadraticMultiCost (fun i ↦ empiricalMeasure (x i))
      (twoPointOptimalPlan x) := by
  have hμ_mem : ∀ i, MemLp id 2 (empiricalMeasure (x i)) := fun i ↦
    memLp_id_two_empiricalMeasure (x i)
  rw [← isOptimalMultiCoupling_quadraticMultiCost_map_sub_iff hμ_mem (twoPointMean x)]
  let v : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d) :=
    fun i k ↦ if k = 0 then centeredHalfDiff x i else -centeredHalfDiff x i
  have hmarg_eq :
      (fun i ↦ (empiricalMeasure (x i)).map (fun z ↦ z - twoPointMean x i)) =
        fun i ↦ empiricalMeasure (v i) := by
    funext i
    rw [map_empiricalMeasure (f := fun z ↦ z - twoPointMean x i)
      (measurable_id.sub measurable_const) (x i)]
    congr 1; funext k; fin_cases k
    · exact sub_twoPointMean_zero x i
    · exact sub_twoPointMean_one x i
  let zPos : Fin N → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if twoPointMaxSigns x i then centeredHalfDiff x i else -centeredHalfDiff x i
  let subMean : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → EuclideanSpace ℝ (Fin d)) :=
    fun z i ↦ z i - twoPointMean x i
  have hsub_meas : Measurable subMean :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply i).sub measurable_const
  have hsub_opt : subMean (twoPointOptimalTuple x) = zPos := by
    funext i; dsimp [subMean, zPos, twoPointOptimalTuple]
    split_ifs
    · exact sub_twoPointMean_zero x i
    · exact sub_twoPointMean_one x i
  have hsub_anti : subMean (twoPointAntipodalTuple x) = -zPos := by
    funext i; dsimp [subMean, zPos, twoPointAntipodalTuple, Pi.neg_apply]
    split_ifs
    · exact sub_twoPointMean_one x i
    · rw [sub_twoPointMean_zero x i, neg_neg]
  let γ₀ : Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac zPos + Measure.dirac (-zPos))
  have hplan_eq : (twoPointOptimalPlan x).map subMean = γ₀ := by
    rw [twoPointOptimalPlan_def, map_twoPointAverage hsub_meas, hsub_opt, hsub_anti]
  rw [hmarg_eq, hplan_eq]
  have hv_mem : ∀ i, MemLp id 2 (empiricalMeasure (v i)) := fun i ↦
    memLp_id_two_empiricalMeasure (v i)
  rw [← isOptimalMultiCoupling_negSumSqMultiCost_iff hv_mem,
    isOptimalMultiCoupling_empiricalMeasure_iff]
  have hγ₀_coup : TauCeti.Measure.IsMultiCoupling γ₀ (fun i ↦ empiricalMeasure (v i)) := by
    rw [← hplan_eq, ← hmarg_eq]
    exact (isMultiCoupling_twoPointOptimalPlan x).map (fun i z ↦ z - twoPointMean x i)
      (fun _ ↦ measurable_id.sub measurable_const)
  let M : ℝ := ‖∑ i : Fin N, zPos i‖ ^ 2
  have hint_γ₀ : ∫ z, negSumSqMultiCost z ∂γ₀ = -M := by
    have hsum_neg : ‖∑ i : Fin N, (-zPos) i‖ ^ 2 = M := by
      simp [M, Finset.sum_neg_distrib]
    dsimp only [γ₀]
    rw [smul_add, integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_dirac, integral_smul_measure, integral_dirac,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, smul_eq_mul,
      negSumSqMultiCost_apply, negSumSqMultiCost_apply, hsum_neg]
    change (2 : ℝ)⁻¹ * (-M) + (2 : ℝ)⁻¹ * (-M) = -M
    ring
  refine ⟨hγ₀_coup, fun γ' hγ' ↦ ?_⟩
  have : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure 0
  have hae_supp : ∀ᵐ z ∂γ', ∀ i : Fin N, z i ∈ Set.range (v i) := by
    refine ae_all_iff.mpr fun i ↦ ?_
    rw [ae_iff]
    have heq : {z : Fin N → EuclideanSpace ℝ (Fin d) | ¬z i ∈ Set.range (v i)} =
        Function.eval i ⁻¹' (Set.range (v i))ᶜ := rfl
    rw [heq, ← Measure.map_apply (measurable_pi_apply i)
      (Set.finite_range (v i)).isClosed.measurableSet.compl, hγ'.marginal_eq i,
      empiricalMeasure_def,
      TauCeti.Probability.empiricalFiniteMeasure_apply
        (Set.finite_range (v i)).isClosed.measurableSet.compl]
    simp [Set.indicator_of_notMem]
  have hae_le : ∀ᵐ z ∂γ', -M ≤ negSumSqMultiCost z := by
    filter_upwards [hae_supp] with z hz
    let ε : Fin N → Bool := fun i ↦ decide (z i = centeredHalfDiff x i)
    have hzi : ∀ i : Fin N,
        z i = if ε i then centeredHalfDiff x i else -centeredHalfDiff x i := fun i ↦ by
      rcases hz i with ⟨ki, hki⟩
      fin_cases ki <;> simp [← hki, v, ε]
    have hnorm_le : ‖∑ i : Fin N, z i‖ ^ 2 ≤ M := by
      simpa [zPos, M, hzi] using twoPointMaxSigns_spec x ε
    rw [negSumSqMultiCost_apply]
    linarith
  have hconst_int : ∫ _ : Fin N → EuclideanSpace ℝ (Fin d), (-M) ∂γ' = -M := by
    rw [integral_const, probReal_univ, one_smul]
  rw [hint_γ₀, ← hconst_int]
  exact integral_mono_ae (integrable_const (-M))
    (integrable_of_isMultiCoupling_empiricalMeasure hγ' negSumSqMultiCost) hae_le

/-- When `x 0 0 ≠ x 0 1` (so the first marginal has two distinct support points),
`twoPointOptimalPlan x` is a Monge multi-coupling of `fun i ↦ empiricalMeasure (x i)`. -/
theorem isMongeMultiCoupling_twoPointOptimalPlan {N d : ℕ} [NeZero N]
    (x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d)) (hx₀ : x 0 0 ≠ x 0 1) :
    IsMongeMultiCoupling (fun i ↦ empiricalMeasure (x i)) (twoPointOptimalPlan x) := by
  have hinj : Function.Injective (x 0) := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  let s0 : Bool := twoPointMaxSigns x 0
  let ε' : Fin N → Bool := fun i ↦ if s0 then twoPointMaxSigns x i else !(twoPointMaxSigns x i)
  have hε'₀ : ε' 0 = true := by
    by_cases h0 : twoPointMaxSigns x 0 <;> simp [ε', s0, h0]
  let σ : Fin N → Equiv.Perm (Fin 2) := fun i ↦ if ε' i then 1 else Equiv.swap 0 1
  have hσ₀ : σ 0 = 1 := by simp [σ, hε'₀]
  have hplan : twoPointOptimalPlan x = permMultiPlan x σ := by
    rw [twoPointOptimalPlan_def, permMultiPlan_def, Fin.sum_univ_two, Nat.cast_ofNat, smul_add]
    by_cases hs0 : twoPointMaxSigns x 0
    · congr 3
      · funext i
        by_cases hi : twoPointMaxSigns x i <;>
          simp [twoPointOptimalTuple, σ, ε', s0, hs0, hi]
      · funext i
        by_cases hi : twoPointMaxSigns x i <;>
          simp [twoPointAntipodalTuple, σ, ε', s0, hs0, hi]
    · rw [add_comm]
      congr 3
      · funext i
        by_cases hi : twoPointMaxSigns x i <;>
          simp [twoPointAntipodalTuple, σ, ε', s0, hs0, hi]
      · funext i
        by_cases hi : twoPointMaxSigns x i <;>
          simp [twoPointOptimalTuple, σ, ε', s0, hs0, hi]
  rw [hplan]
  exact isMongeMultiCoupling_permMultiPlan hinj hσ₀

/-! ### 3. Existence of Monge Solutions, Sharpness, and $2$-Empirical Barycenters -/

/-- For any $N \ge 1$ and $d \ge 0$, if every marginal $\mu_i$ is a $2$-empirical measure on
`EuclideanSpace ℝ (Fin d)` and $\mu_0$ is supported on two distinct points (`μ 0 ∈
strictEmpiricalMeasures 2 d`), then the multi-marginal optimal transport problem for
`quadraticMultiCost` admits a Monge solution. -/
theorem hasMongeSolution_twoPointSupport {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i ∈ empiricalMeasures 2 d) (hμ₀ : μ 0 ∈ strictEmpiricalMeasures 2 d) :
    HasMongeSolution quadraticMultiCost μ := by
  classical
  obtain ⟨x₀, hx₀_inj, hμ₀_eq⟩ := mem_strictEmpiricalMeasures_iff.mp hμ₀
  choose x' hx' using fun i ↦ mem_empiricalMeasures_iff.mp (hμ i)
  let x : Fin N → Fin 2 → EuclideanSpace ℝ (Fin d) := fun i ↦ if i = 0 then x₀ else x' i
  have hx_eq : (fun i ↦ empiricalMeasure (x i)) = μ := by
    funext i; dsimp [x]; split_ifs with hi
    · subst hi; exact hμ₀_eq.symm
    · exact hx' i
  have hx₀_ne : x 0 0 ≠ x 0 1 := by
    have h0 : x 0 = x₀ := by simp [x]
    rw [h0]
    exact fun h ↦ absurd (hx₀_inj h) (by decide)
  refine hasMongeSolution_iff.mpr ⟨twoPointOptimalPlan x, isMongeSolution_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← hx_eq]; exact isMongeMultiCoupling_twoPointOptimalPlan x hx₀_ne
  · rw [← hx_eq]; exact isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan x

/-- Sharpness of the two-point support condition on the first marginal: if
`μ i ∈ empiricalMeasures 2 d` for all `i` (`N ≥ 1`) and at least one marginal has two distinct
support points (`∃ i, μ i ∈ strictEmpiricalMeasures 2 d`), then a Monge solution for
`quadraticMultiCost` exists if and only if `μ 0 ∈ strictEmpiricalMeasures 2 d`. -/
theorem hasMongeSolution_empiricalMeasures_two_iff {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i ∈ empiricalMeasures 2 d)
    (hex : ∃ i, μ i ∈ strictEmpiricalMeasures 2 d) :
    HasMongeSolution quadraticMultiCost μ ↔ μ 0 ∈ strictEmpiricalMeasures 2 d := by
  refine ⟨?_, hasMongeSolution_twoPointSupport hμ⟩
  intro hsol
  obtain ⟨γ, hsol_γ⟩ := hasMongeSolution_iff.mp hsol
  obtain ⟨hmonge, -⟩ := isMongeSolution_iff.mp hsol_γ
  obtain ⟨hγ, T, hT, -, hγ_eq⟩ := isMongeMultiCoupling_iff.mp hmonge
  by_contra hμ₀_not
  obtain ⟨x₀, hx₀_eq⟩ := mem_empiricalMeasures_iff.mp (hμ 0)
  have hx₀_same : x₀ 0 = x₀ 1 := by
    by_contra hne
    refine hμ₀_not (mem_strictEmpiricalMeasures_iff.mpr ⟨x₀, ?_, hx₀_eq.symm⟩)
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  have hμ₀_dirac : μ 0 = Measure.dirac (x₀ 0) := by
    rw [← hx₀_eq, empiricalMeasure_eq_sum_dirac, Fin.sum_univ_two, Nat.cast_ofNat, ← hx₀_same,
      ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  obtain ⟨i, hi⟩ := hex
  obtain ⟨xi, hxi_inj, hμi_eq⟩ := mem_strictEmpiricalMeasures_iff.mp hi
  have hxi_ne : xi 0 ≠ xi 1 := fun h ↦ absurd (hxi_inj h) (by decide)
  have hμi_dirac : empiricalMeasure xi = Measure.dirac (T i (x₀ 0)) := by
    rw [← hμi_eq, ← hγ.marginal_eq i, hγ_eq, mongePlan_def,
      Measure.map_map (measurable_pi_apply i) (Measurable.of_eval hT), hμ₀_dirac,
      Measure.map_dirac]
    rfl
  have hpt : ∀ k : Fin 2, xi k = T i (x₀ 0) := by
    intro k
    have hk := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ ν {xi k}) hμi_dirac
    rw [empiricalMeasure_eq_sum_dirac, Fin.sum_univ_two, Nat.cast_ofNat,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] at hk
    fin_cases k
    · simp only [smul_eq_mul] at hk
      by_cases h0 : T i (x₀ 0) = xi 0
      · exact h0.symm
      · simp [h0] at hk
    · simp only [smul_eq_mul] at hk
      by_cases h1 : T i (x₀ 0) = xi 1
      · exact h1.symm
      · simp [h1] at hk
  exact hxi_ne ((hpt 0).trans (hpt 1).symm)

/-- For any $N \ge 1$ and $d \ge 0$, every collection
`μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))` of $2$-empirical marginals admits an equal-weight
`2`-Wasserstein barycenter `ν ∈ empiricalMeasures 2 d`, given explicitly by pushing
`twoPointOptimalPlan x` forward along the coordinate average. -/
theorem exists_empirical_isWassersteinBarycenter_twoPointSupport {N d : ℕ} [NeZero N]
    {μ : Fin N → Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ i, μ i ∈ empiricalMeasures 2 d) :
    ∃ ν ∈ empiricalMeasures 2 d, IsWassersteinBarycenter μ ν := by
  classical
  choose x hx using fun i ↦ mem_empiricalMeasures_iff.mp (hμ i)
  have hx_eq : (fun i ↦ empiricalMeasure (x i)) = μ := funext hx
  have hopt : IsOptimalMultiCoupling quadraticMultiCost μ (twoPointOptimalPlan x) := by
    rw [← hx_eq]
    exact isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan x
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by rw [← hx i]; infer_instance
  have hμ_mem : ∀ i, MemLp id 2 (μ i) := fun i ↦ by
    rw [← hx i]; exact memLp_id_two_empiricalMeasure (x i)
  let meanMap : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (N : ℝ)⁻¹ • ∑ i : Fin N, z i
  have hmean_meas : Measurable meanMap := by fun_prop
  refine ⟨(twoPointOptimalPlan x).map meanMap, ?_,
    isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling hμ_mem hopt⟩
  refine mem_empiricalMeasures_iff.mpr
    ⟨![meanMap (twoPointOptimalTuple x), meanMap (twoPointAntipodalTuple x)], ?_⟩
  rw [empiricalMeasure_eq_sum_dirac, Fin.sum_univ_two, Nat.cast_ofNat, twoPointOptimalPlan_def,
    map_twoPointAverage hmean_meas, smul_add]
  rfl

/-- In dimension `d ≥ 2`, `empiricalMeasures 2 d` does not contain *all* `2`-Wasserstein
barycenters of $2$-empirical marginals (even though it always contains *at least one* by
`exists_empirical_isWassersteinBarycenter_twoPointSupport`): for
$\mu_0 = \frac{1}{2}(\delta_{(0,0)} + \delta_{(2,2)})$ and
$\mu_1 = \frac{1}{2}(\delta_{(0,2)} + \delta_{(2,0)})$, averaging the two optimal couplings yields
a four-point Wasserstein barycenter outside `empiricalMeasures 2 d`. -/
theorem not_isBarycentricallyConvex_empiricalMeasures_two {d : ℕ} (hd : 2 ≤ d) :
    ¬ IsBarycentricallyConvex (empiricalMeasures 2 d) := by
  intro hconv
  let e0 : Fin d := ⟨0, by omega⟩
  let e1 : Fin d := ⟨1, by omega⟩
  have he01 : e0 ≠ e1 := by simp [e0, e1, Fin.ext_iff]
  let u0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single e0 1
  let u1 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single e1 1
  let p00 : EuclideanSpace ℝ (Fin d) := 0
  let p22 : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • u0 + (2 : ℝ) • u1
  let p02 : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • u1
  let p20 : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • u0
  let x : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) := ![ ![p00, p22], ![p02, p20] ]
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin d)) := fun i ↦ empiricalMeasure (x i)
  have hμ : ∀ i, μ i ∈ empiricalMeasures 2 d := fun i ↦ empiricalMeasure_mem_empiricalMeasures (x i)
  have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by dsimp [μ]; infer_instance
  have hμ_mem : ∀ i, MemLp id 2 (μ i) := fun i ↦ memLp_id_two_empiricalMeasure (x i)
  let σ₁ : Fin 2 → Equiv.Perm (Fin 2) := ![1, 1]
  let σ₂ : Fin 2 → Equiv.Perm (Fin 2) := ![1, Equiv.swap 0 1]
  let γ₁ := permMultiPlan x σ₁
  let γ₂ := permMultiPlan x σ₂
  let γ : Measure (Fin 2 → EuclideanSpace ℝ (Fin d)) := (2 : ℝ≥0∞)⁻¹ • (γ₁ + γ₂)
  have hγ_coup : TauCeti.Measure.IsMultiCoupling γ μ := by
    refine ⟨fun i ↦ ?_⟩
    dsimp only [γ]
    rw [Measure.map_smul (hf := (measurable_pi_apply i).aemeasurable),
      map_add_of_measurable (measurable_pi_apply i),
      (isMultiCoupling_permMultiPlan x σ₁).marginal_eq i,
      (isMultiCoupling_permMultiPlan x σ₂).marginal_eq i,
      ← two_smul ℝ≥0∞ (μ i), ← mul_smul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]
  have hcost_pt : ∀ (a b : EuclideanSpace ℝ (Fin d)),
      quadraticMultiCost ![a, b] = 2 * ‖a - b‖ ^ 2 := fun a b ↦ by
    rw [quadraticMultiCost_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [norm_sub_rev]; ring
  have hnorm_u0 : ‖u0‖ = 1 := by simp [u0]
  have hnorm_u1 : ‖u1‖ = 1 := by simp [u1]
  have hγ₁_int : ∫ z, quadraticMultiCost z ∂γ₁ = 8 := by
    rw [integral_permMultiPlan, Fin.sum_univ_two, Nat.cast_ofNat, smul_eq_mul]
    have ht0 : (fun i : Fin 2 ↦ x i (σ₁ i 0)) = ![p00, p02] := by
      funext i; fin_cases i <;> rfl
    have ht1 : (fun i : Fin 2 ↦ x i (σ₁ i 1)) = ![p22, p20] := by
      funext i; fin_cases i <;> rfl
    rw [ht0, ht1, hcost_pt, hcost_pt]
    have hd0 : ‖p00 - p02‖ = 2 := by
      have : p00 - p02 = (-2 : ℝ) • u1 := by dsimp [p00, p02]; module
      rw [this, norm_smul, hnorm_u1]; norm_num
    have hd1 : ‖p22 - p20‖ = 2 := by
      have : p22 - p20 = (2 : ℝ) • u1 := by dsimp [p22, p20]; module
      rw [this, norm_smul, hnorm_u1]; norm_num
    rw [hd0, hd1]; norm_num
  have hγ₂_int : ∫ z, quadraticMultiCost z ∂γ₂ = 8 := by
    rw [integral_permMultiPlan, Fin.sum_univ_two, Nat.cast_ofNat, smul_eq_mul]
    have ht0 : (fun i : Fin 2 ↦ x i (σ₂ i 0)) = ![p00, p20] := by
      funext i; fin_cases i <;> rfl
    have ht1 : (fun i : Fin 2 ↦ x i (σ₂ i 1)) = ![p22, p02] := by
      funext i; fin_cases i <;> rfl
    rw [ht0, ht1, hcost_pt, hcost_pt]
    have hd0 : ‖p00 - p20‖ = 2 := by
      have : p00 - p20 = (-2 : ℝ) • u0 := by dsimp [p00, p20]; module
      rw [this, norm_smul, hnorm_u0]; norm_num
    have hd1 : ‖p22 - p02‖ = 2 := by
      have : p22 - p02 = (2 : ℝ) • u0 := by dsimp [p22, p02]; module
      rw [this, norm_smul, hnorm_u0]; norm_num
    rw [hd0, hd1]; norm_num
  have hγ_int : ∫ z, quadraticMultiCost z ∂γ = 8 := by
    have hi₁ := integrable_of_isMultiCoupling_empiricalMeasure
      (isMultiCoupling_permMultiPlan x σ₁) quadraticMultiCost
    have hi₂ := integrable_of_isMultiCoupling_empiricalMeasure
      (isMultiCoupling_permMultiPlan x σ₂) quadraticMultiCost
    dsimp only [γ]
    rw [smul_add, integral_add_measure (hi₁.smul_measure (by simp)) (hi₂.smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, hγ₁_int, hγ₂_int,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hopt_two : IsOptimalMultiCoupling quadraticMultiCost μ (twoPointOptimalPlan x) :=
    isOptimalMultiCoupling_quadraticMultiCost_twoPointOptimalPlan x
  have hopt_int : ∫ z, quadraticMultiCost z ∂twoPointOptimalPlan x = 8 := by
    rw [twoPointOptimalPlan_eq_permMultiPlan, integral_permMultiPlan, Fin.sum_univ_two,
      Nat.cast_ofNat, smul_eq_mul]
    cases hs0 : twoPointMaxSigns x 0 <;> cases hs1 : twoPointMaxSigns x 1
    · have ht0 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 0)) =
          ![p22, p20] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      have ht1 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 1)) =
          ![p00, p02] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      rw [ht0, ht1, hcost_pt, hcost_pt]
      have hd0 : ‖p22 - p20‖ = 2 := by
        have : p22 - p20 = (2 : ℝ) • u1 := by dsimp [p22, p20]; module
        rw [this, norm_smul, hnorm_u1]; norm_num
      have hd1 : ‖p00 - p02‖ = 2 := by
        have : p00 - p02 = (-2 : ℝ) • u1 := by dsimp [p00, p02]; module
        rw [this, norm_smul, hnorm_u1]; norm_num
      rw [hd0, hd1]; norm_num
    · have ht0 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 0)) =
          ![p22, p02] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      have ht1 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 1)) =
          ![p00, p20] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      rw [ht0, ht1, hcost_pt, hcost_pt]
      have hd0 : ‖p22 - p02‖ = 2 := by
        have : p22 - p02 = (2 : ℝ) • u0 := by dsimp [p22, p02]; module
        rw [this, norm_smul, hnorm_u0]; norm_num
      have hd1 : ‖p00 - p20‖ = 2 := by
        have : p00 - p20 = (-2 : ℝ) • u0 := by dsimp [p00, p20]; module
        rw [this, norm_smul, hnorm_u0]; norm_num
      rw [hd0, hd1]; norm_num
    · have ht0 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 0)) =
          ![p00, p20] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      have ht1 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 1)) =
          ![p22, p02] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      rw [ht0, ht1, hcost_pt, hcost_pt]
      have hd0 : ‖p00 - p20‖ = 2 := by
        have : p00 - p20 = (-2 : ℝ) • u0 := by dsimp [p00, p20]; module
        rw [this, norm_smul, hnorm_u0]; norm_num
      have hd1 : ‖p22 - p02‖ = 2 := by
        have : p22 - p02 = (2 : ℝ) • u0 := by dsimp [p22, p02]; module
        rw [this, norm_smul, hnorm_u0]; norm_num
      rw [hd0, hd1]; norm_num
    · have ht0 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 0)) =
          ![p00, p02] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      have ht1 : (fun i : Fin 2 ↦
          x i ((if twoPointMaxSigns x i then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 1)) =
          ![p22, p20] := by
        funext i; fin_cases i <;> simp [x, hs0, hs1]
      rw [ht0, ht1, hcost_pt, hcost_pt]
      have hd0 : ‖p00 - p02‖ = 2 := by
        have : p00 - p02 = (-2 : ℝ) • u1 := by dsimp [p00, p02]; module
        rw [this, norm_smul, hnorm_u1]; norm_num
      have hd1 : ‖p22 - p20‖ = 2 := by
        have : p22 - p20 = (2 : ℝ) • u1 := by dsimp [p22, p20]; module
        rw [this, norm_smul, hnorm_u1]; norm_num
      rw [hd0, hd1]; norm_num
  have hγ_opt : IsOptimalMultiCoupling quadraticMultiCost μ γ := by
    rw [isOptimalMultiCoupling_empiricalMeasure_iff] at hopt_two ⊢
    refine ⟨hγ_coup, fun γ' hγ' ↦ ?_⟩
    rw [hγ_int, ← hopt_int]
    exact hopt_two.2 γ' hγ'
  let meanMap : (Fin 2 → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, z i
  have hmean_meas : Measurable meanMap := by fun_prop
  have hν_bary : IsWassersteinBarycenter μ (γ.map meanMap) := by
    simpa [meanMap] using isWassersteinBarycenter_map_mean_of_isOptimalMultiCoupling hμ_mem hγ_opt
  obtain ⟨y, hy⟩ :=
    mem_empiricalMeasures_iff.mp
      (isBarycentricallyConvex_iff.mp hconv 2 μ hμ (γ.map meanMap) hν_bary)
  let q₁ : EuclideanSpace ℝ (Fin d) := u1
  let q₂ : EuclideanSpace ℝ (Fin d) := (2 : ℝ) • u0 + u1
  let q₃ : EuclideanSpace ℝ (Fin d) := u0
  let q₄ : EuclideanSpace ℝ (Fin d) := u0 + (2 : ℝ) • u1
  have hm₁ : meanMap ![p00, p02] = q₁ := by
    dsimp [meanMap, p00, p02, q₁]; rw [Fin.sum_univ_two]; simp
  have hm₂ : meanMap ![p22, p20] = q₂ := by
    dsimp [meanMap, p22, p20, q₂]; rw [Fin.sum_univ_two]; simp; module
  have hm₃ : meanMap ![p00, p20] = q₃ := by
    dsimp [meanMap, p00, p20, q₃]; rw [Fin.sum_univ_two]; simp
  have hm₄ : meanMap ![p22, p02] = q₄ := by
    dsimp [meanMap, p22, p02, q₄]; rw [Fin.sum_univ_two]; simp; module
  have hq₁₂ : q₁ ≠ q₂ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e0) h
    simp [q₁, q₂, u0, u1, he01] at this
  have hq₁₃ : q₁ ≠ q₃ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e0) h
    simp [q₁, q₃, u0, u1, he01] at this
  have hq₁₄ : q₁ ≠ q₄ := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v e0) h
    simp [q₁, q₄, u0, u1, he01] at this
  have hν_expand : γ.map meanMap =
      (4 : ℝ≥0∞)⁻¹ •
        (Measure.dirac q₁ + Measure.dirac q₂ + Measure.dirac q₃ + Measure.dirac q₄) := by
    have hγ₁_map : γ₁.map meanMap =
        (2 : ℝ≥0∞)⁻¹ • (Measure.dirac q₁ + Measure.dirac q₂) := by
      dsimp only [γ₁]
      rw [permMultiPlan_def, Fin.sum_univ_two, Nat.cast_ofNat,
        map_add_of_measurable hmean_meas, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac, Measure.map_dirac]
      · have ht0 : (fun i : Fin 2 ↦ x i (σ₁ i 0)) = ![p00, p02] := by
          funext i; fin_cases i <;> rfl
        have ht1 : (fun i : Fin 2 ↦ x i (σ₁ i 1)) = ![p22, p20] := by
          funext i; fin_cases i <;> rfl
        rw [ht0, ht1, hm₁, hm₂, ← smul_add]
      · exact hmean_meas.aemeasurable
      · exact hmean_meas.aemeasurable
    have hγ₂_map : γ₂.map meanMap =
        (2 : ℝ≥0∞)⁻¹ • (Measure.dirac q₃ + Measure.dirac q₄) := by
      dsimp only [γ₂]
      rw [permMultiPlan_def, Fin.sum_univ_two, Nat.cast_ofNat,
        map_add_of_measurable hmean_meas, Measure.map_smul, Measure.map_smul,
        Measure.map_dirac, Measure.map_dirac]
      · have ht0 : (fun i : Fin 2 ↦ x i (σ₂ i 0)) = ![p00, p20] := by
          funext i; fin_cases i <;> rfl
        have ht1 : (fun i : Fin 2 ↦ x i (σ₂ i 1)) = ![p22, p02] := by
          funext i; fin_cases i <;> rfl
        rw [ht0, ht1, hm₃, hm₄, ← smul_add]
      · exact hmean_meas.aemeasurable
      · exact hmean_meas.aemeasurable
    have hhalf : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
      norm_num
    dsimp only [γ]
    rw [Measure.map_smul (hf := hmean_meas.aemeasurable), map_add_of_measurable hmean_meas,
      hγ₁_map, hγ₂_map, ← smul_add, ← mul_smul, hhalf]
    simp_rw [add_assoc]
  have heval := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin d)) ↦ (ν {q₁}).toReal)
    (hy.trans hν_expand)
  rw [empiricalMeasure_eq_sum_dirac, Fin.sum_univ_two, Nat.cast_ofNat,
    add_apply, smul_apply, smul_apply,
    smul_apply, add_apply, add_apply, add_apply,
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)] at heval
  by_cases hy0 : y 0 = q₁ <;> by_cases hy1 : y 1 = q₁
  · simp [hq₁₂.symm, hq₁₃.symm, hq₁₄.symm, hy0, hy1, ENNReal.toReal_add] at heval
    norm_num at heval
  · simp [hq₁₂.symm, hq₁₃.symm, hq₁₄.symm, hy0, hy1] at heval
  · simp [hq₁₂.symm, hq₁₃.symm, hq₁₄.symm, hy0, hy1] at heval
  · simp [hq₁₂.symm, hq₁₃.symm, hq₁₄.symm, hy0, hy1] at heval

end Papers.arxiv_2401_12417
