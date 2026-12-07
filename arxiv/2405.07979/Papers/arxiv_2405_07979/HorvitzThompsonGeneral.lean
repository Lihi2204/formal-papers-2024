module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Eichhorn, Samir Khan, Johan
   Ugander, Christina Lee Yu, "Low-order outcomes and clustered designs: combining design and
   analysis for causal inference under network interference", arXiv:2405.07979 (v5),
   https://arxiv.org/abs/2405.07979. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07979.ClusterDefs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Horvitz–Thompson Equivalence, Centered-Product Expansion, and Variance Separation

General theory of the neighborhood-exposure Horvitz–Thompson estimator `tteHorvitzThompson`, its
full-order equivalence with the `β`-order pseudoinverse estimator `tteHat`, its centered-product
expansion under Bernoulli graph cluster randomization, and its strict variance separation from
`tteHat` on low-order potential outcomes:

1. Unbiasedness of `tteHorvitzThompson` under neighborhood interference and positive full-treatment
   and full-control neighborhood probabilities.
2. Invertibility of `designMatrix G μ β i` under full neighborhood support and pointwise
   equivalence `tteHat G Y μ β = tteHorvitzThompson G Y μ` whenever `∀ i, G.inDegree i ≤ β`.
3. Centered-product expansion of `tteHorvitzThompson` under `gcrMeasure C p` (`0 < p < 1`).
4. Complete-digraph model `example2Outcome` on `Fin 3` (`β* = 2 < 3 = d_max`) under `Bern(1 / 2)`
   where `tteHorvitzThompson` has zero variance while `tteHat` at order `2` has variance `3`.

## Main declarations

* `Papers.arxiv_2405_07979.integral_tteHorvitzThompson_eq_totalTreatmentEffect`
* `Papers.arxiv_2405_07979.isUnit_designMatrix_of_nbhd_support`,
  `Papers.arxiv_2405_07979.unitEst_eq_horvitzThompson_of_inDegree_le`,
  `Papers.arxiv_2405_07979.tteHat_eq_tteHorvitzThompson_of_inDegree_le`,
  `Papers.arxiv_2405_07979.tteHat_eq_tteHorvitzThompson_of_maxInDegree_le`
* `Papers.arxiv_2405_07979.bernoulliBoolMeasure_singleton_real`,
  `Papers.arxiv_2405_07979.gcrMeasure_real_nbhd_const`,
  `Papers.arxiv_2405_07979.tteHorvitzThompson_gcrMeasure_eq`
* `Papers.arxiv_2405_07979.example2Outcome`,
  `Papers.arxiv_2405_07979.example2_horvitzThompson_and_tteHat`

## Source correspondence

* `3_estimator.tex` (`arXiv:2405.07979v5`): `eq:tte_ht`, §3.3.
* `a1_proof_details.tex` (`arXiv:2405.07979v5`):
  `lem:ht_gcr_est_form`.
* `5_variance.tex` (`arXiv:2405.07979v5`): Example 2, lines 127–129.

## Formalization Notes

In Example 2 (`5_variance.tex`, lines 127–129), the displayed values `0, ±6` (probabilities `1/4`,
`3/8`, `3/8`) and variance `27` correspond to `3 * tteHat`, omitting the `1 / 3` factor in
`eq:tte_hat`; `tteHat` takes values `0, ±2` with variance `3 > 0 = Var(tteHorvitzThompson)`. Both
are proved in `example2_horvitzThompson_and_tteHat`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_07979

open MeasureTheory ProbabilityTheory Matrix
open scoped Finset ENNReal NNReal ProbabilityTheory

private lemma memLp_of_fintype {Ω : Type*} [Finite Ω] {mΩ : MeasurableSpace Ω}
    [DiscreteMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (f : Ω → ℝ) (p : ℝ≥0∞) :
    MemLp f p μ := by
  cases nonempty_fintype Ω
  exact MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ ω : Ω, ‖f ω‖)
    (Filter.Eventually.of_forall fun ω ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma integral_dotProduct_mul_dotProduct {Ω ι₁ ι₂ : Type*} [Finite Ω] [Fintype ι₁]
    [Fintype ι₂] {mΩ : MeasurableSpace Ω} [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (u : ι₁ → ℝ) (v : ι₂ → ℝ) (f : Ω → ι₁ → ℝ) (g : Ω → ι₂ → ℝ) :
    ∫ ω, (u ⬝ᵥ f ω) * (v ⬝ᵥ g ω) ∂μ =
      u ⬝ᵥ ((Matrix.of fun a b ↦ ∫ ω, f ω a * g ω b ∂μ) *ᵥ v) := by
  have hpull : (∑ a : ι₁, ∑ b : ι₂, u a * v b * ∫ ω, f ω a * g ω b ∂μ) =
      ∫ ω, (u ⬝ᵥ f ω) * (v ⬝ᵥ g ω) ∂μ := by
    simp_rw [← integral_const_mul]
    have hsum : ∀ a : ι₁,
        (∑ b : ι₂, ∫ ω, (u a * v b) * (f ω a * g ω b) ∂μ) =
          ∫ ω, ∑ b : ι₂, (u a * v b) * (f ω a * g ω b) ∂μ :=
      fun _ ↦ (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).symm
    simp_rw [hsum, ← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hpull]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### Horvitz–Thompson Unbiasedness and Full-Order Equivalence -/

section HorvitzThompsonGeneral

variable {V : Type*} [Fintype V]

/-- Under neighborhood interference and positive probabilities of full neighborhood treatment and
control, `tteHorvitzThompson` is unbiased for `totalTreatmentEffect Y`. -/
theorem integral_tteHorvitzThompson_eq_totalTreatmentEffect {G : Digraph V} [DecidableRel G.Adj]
    {Y : V → (V → Bool) → ℝ} {μ : Measure (V → Bool)} [IsFiniteMeasure μ]
    (hNI : HasNeighborhoodInterference G Y)
    (hTreat : ∀ i, μ {z | ∀ j ∈ inNbhd G i, z j = true} ≠ 0)
    (hCtrl : ∀ i, μ {z | ∀ j ∈ inNbhd G i, z j = false} ≠ 0) :
    ∫ z, tteHorvitzThompson G Y μ z ∂μ = totalTreatmentEffect Y := by
  simp_rw [tteHorvitzThompson_def]
  rw [totalTreatmentEffect_def, integral_const_mul,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let E₁ : Set (V → Bool) := {z | ∀ j ∈ inNbhd G i, z j = true}
  let E₀ : Set (V → Bool) := {z | ∀ j ∈ inNbhd G i, z j = false}
  have hE₁ : μ.real E₁ ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hTreat i, measure_ne_top μ E₁⟩
  have hE₀ : μ.real E₀ ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hCtrl i, measure_ne_top μ E₀⟩
  have hEq : (fun z : V → Bool ↦ Y i z *
        ((if ∀ j ∈ inNbhd G i, z j = true then (μ.real E₁)⁻¹ else 0) -
         (if ∀ j ∈ inNbhd G i, z j = false then (μ.real E₀)⁻¹ else 0))) =
      fun z ↦ E₁.indicator (fun _ ↦ Y i allTreat * (μ.real E₁)⁻¹) z -
        E₀.indicator (fun _ ↦ Y i allControl * (μ.real E₀)⁻¹) z := by
    ext z
    rw [mul_sub]
    congr 1
    · by_cases hz : ∀ j ∈ inNbhd G i, z j = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, Set.indicator_of_mem hz,
          (hasNeighborhoodInterference_iff.mp hNI) i z allTreat fun j hj ↦ by simp [hz j hj]]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Set.indicator_of_notMem hz, mul_zero]
    · by_cases hz : ∀ j ∈ inNbhd G i, z j = false
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, Set.indicator_of_mem hz,
          (hasNeighborhoodInterference_iff.mp hNI) i z allControl fun j hj ↦ by simp [hz j hj]]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Set.indicator_of_notMem hz, mul_zero]
  rw [hEq, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_indicator_const _ MeasurableSet.of_discrete,
    integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul,
    mul_comm (μ.real E₁), inv_mul_cancel_right₀ hE₁,
    mul_comm (μ.real E₀), inv_mul_cancel_right₀ hE₀]

end HorvitzThompsonGeneral

section HorvitzThompsonEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When every treatment configuration on `inNbhd G i` has positive probability under `μ`, the
unit design matrix `designMatrix G μ β i` is invertible for every order `β`. -/
theorem isUnit_designMatrix_of_nbhd_support {G : Digraph V} [DecidableRel G.Adj]
    {μ : Measure (V → Bool)} [IsFiniteMeasure μ] (β : ℕ) {i : V}
    (hSupp : ∀ S ⊆ inNbhd G i, μ {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)} ≠ 0) :
    IsUnit (designMatrix G μ β i) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  let v := v₁ - v₂
  have hv0 : designMatrix G μ β i *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  have hint0 : ∫ z, (v ⬝ᵥ zTilde G β i z) ^ 2 ∂μ = 0 := by
    simp_rw [sq]
    rw [integral_dotProduct_mul_dotProduct, ← designMatrix_def, hv0, dotProduct_zero]
  have hval0 : ∀ S ⊆ inNbhd G i, v ⬝ᵥ zTilde G β i (subsetTreat S) = 0 := by
    intro S hS
    let A : Set (V → Bool) := {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)}
    have hA_pos : 0 < μ.real A := ENNReal.toReal_pos (hSupp S hS) (measure_ne_top μ A)
    have hAEq : A.indicator (fun _ ↦ (v ⬝ᵥ zTilde G β i (subsetTreat S)) ^ 2) ≤
        fun z ↦ (v ⬝ᵥ zTilde G β i z) ^ 2 := fun z ↦ by
      by_cases hz : z ∈ A
      · rw [Set.indicator_of_mem hz]
        have hzt : zTilde G β i z = zTilde G β i (subsetTreat S) := by
          ext T; simp only [zTilde_apply]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hiff := hz j ((mem_nbhdSubsets_iff.mp T.2).1 hj)
          cases hzj : z j <;> simp [hzj] at hiff <;> simp [hiff]
        dsimp only
        rw [hzt]
      · rw [Set.indicator_of_notMem hz]; exact sq_nonneg _
    have hle := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite hAEq
    rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, hint0] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hA_pos) (sq_nonneg _))
  let Yv : V → (V → Bool) → ℝ := fun _ z ↦ v ⬝ᵥ zTilde G β i z
  let c : Finset V → ℝ := fun T ↦ if hT : T ∈ nbhdSubsets G β i then v ⟨T, hT⟩ else 0
  have hYv_sum : ∀ z, Yv i z = ∑ T ∈ (inNbhd G i).powerset, c T * ∏ j ∈ T, treatInd (z j) := by
    intro z
    rw [← Finset.sum_subset (s₁ := nbhdSubsets G β i)
      (fun T hT ↦ Finset.mem_powerset.mpr (mem_nbhdSubsets_iff.mp hT).1)]
    · simp only [Yv, dotProduct, Finset.univ_eq_attach, zTilde_apply]
      rw [← Finset.sum_attach (nbhdSubsets G β i) (fun T ↦ c T * ∏ j ∈ T, treatInd (z j))]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      dsimp only [c]
      split_ifs with hT
      · rfl
      · exact absurd T.2 hT
    · intro T _ hT
      dsimp only [c]
      split_ifs
      simp
  have hv_zero : v = 0 := by
    ext ⟨T, hT⟩
    have hTN : T ⊆ inNbhd G i := (mem_nbhdSubsets_iff.mp hT).1
    have hcT : c T = v ⟨T, hT⟩ := by dsimp only [c]; split_ifs; rfl
    rw [← hcT, ← monomialCoeff_eq_of_outcome_eq_sum hYv_sum hTN,
      monomialCoeff_of_subset Yv i hTN]
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    rw [exposureCoeff_apply,
      show Yv i (subsetTreat U) = 0 from hval0 U ((Finset.mem_powerset.mp hU).trans hTN), mul_zero]
  exact sub_eq_zero.mp hv_zero

private noncomputable def htWeightOutcome (G : Digraph V) [DecidableRel G.Adj]
    (μ : Measure (V → Bool)) (i : V) : V → (V → Bool) → ℝ :=
  fun k z ↦
    if k = i then
      (if ∀ j ∈ inNbhd G i, z j = true then
          (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = true})⁻¹ else 0) -
      (if ∀ j ∈ inNbhd G i, z j = false then
          (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = false})⁻¹ else 0)
    else 0

/-- For a unit `i` with `G.inDegree i ≤ β` and positive probability for every neighborhood
configuration, `unitEst G Y μ β i z` equals the `i`-th Horvitz–Thompson summand. -/
theorem unitEst_eq_horvitzThompson_of_inDegree_le {G : Digraph V} [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) {μ : Measure (V → Bool)} [IsFiniteMeasure μ] {β : ℕ} {i : V}
    (hβ : G.inDegree i ≤ β)
    (hSupp : ∀ S ⊆ inNbhd G i, μ {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)} ≠ 0)
    (z : V → Bool) :
    unitEst G Y μ β i z = Y i z *
      ((if ∀ j ∈ inNbhd G i, z j = true then
          (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = true})⁻¹ else 0) -
       (if ∀ j ∈ inNbhd G i, z j = false then
          (μ.real {z' | ∀ j ∈ inNbhd G i, z' j = false})⁻¹ else 0)) := by
  let F := htWeightOutcome G μ i
  have hNI : HasNeighborhoodInterference G F := hasNeighborhoodInterference_iff.mpr
    fun k z₁ z₂ hz ↦ by
      by_cases hk : k = i
      · subst hk
        have h1 : (∀ j ∈ inNbhd G k, z₁ j = true) ↔ (∀ j ∈ inNbhd G k, z₂ j = true) :=
          ⟨fun h j hj ↦ (hz j hj).symm.trans (h j hj), fun h j hj ↦ (hz j hj).trans (h j hj)⟩
        have h0 : (∀ j ∈ inNbhd G k, z₁ j = false) ↔ (∀ j ∈ inNbhd G k, z₂ j = false) :=
          ⟨fun h j hj ↦ (hz j hj).symm.trans (h j hj), fun h j hj ↦ (hz j hj).trans (h j hj)⟩
        simp only [F, htWeightOutcome, ↓reduceIte, h1, h0]
      · simp [F, htWeightOutcome, hk]
  have hLow : HasLowOrderInteractions G F β := hasLowOrderInteractions_iff.mpr
    fun k S hS hlt ↦ by
      by_cases hk : k = i
      · subst hk
        have hcard : #S ≤ β := (Finset.card_le_card hS).trans ((card_inNbhd G k).trans_le hβ)
        exact absurd hlt (not_lt_of_ge hcard)
      · rw [monomialCoeff_of_subset F k hS]
        exact Finset.sum_eq_zero fun T _ ↦ by simp [exposureCoeff_apply, F, htWeightOutcome, hk]
  have hTreat_ne : μ {z' | ∀ j ∈ inNbhd G i, z' j = true} ≠ 0 := by
    convert hSupp (inNbhd G i) subset_rfl using 2
    ext z'
    exact forall₂_congr fun j hj ↦ ⟨fun h ↦ ⟨fun _ ↦ hj, fun _ ↦ h⟩, fun h ↦ h.mpr hj⟩
  have hCtrl_ne : μ {z' | ∀ j ∈ inNbhd G i, z' j = false} ≠ 0 := by
    convert hSupp ∅ (Finset.empty_subset _) using 2
    ext z'
    exact forall₂_congr fun _ _ ↦ by simp
  have hM_mul : designMatrix G μ β i *ᵥ cVec G F β i = thetaVec G β i := by
    rw [← expectation_outcome_smul_zTilde μ hNI hLow i]
    ext S
    let E₁ : Set (V → Bool) := {z' | ∀ j ∈ inNbhd G i, z' j = true}
    let E₀ : Set (V → Bool) := {z' | ∀ j ∈ inNbhd G i, z' j = false}
    have hE₁ : μ.real E₁ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hTreat_ne, measure_ne_top μ E₁⟩
    have hE₀ : μ.real E₀ ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hCtrl_ne, measure_ne_top μ E₀⟩
    have hSN : S.1 ⊆ inNbhd G i := (mem_nbhdSubsets_iff.mp S.2).1
    have hEq : (fun z' : V → Bool ↦ F i z' * zTilde G β i z' S) =
        fun z' ↦ E₁.indicator (fun _ ↦ (μ.real E₁)⁻¹) z' -
          E₀.indicator (fun _ ↦ (if S.1 = ∅ then (1 : ℝ) else 0) * (μ.real E₀)⁻¹) z' := by
      ext z'
      simp only [F, htWeightOutcome, ↓reduceIte, sub_mul]
      congr 1
      · by_cases hz : ∀ j ∈ inNbhd G i, z' j = true
        · have hzt : zTilde G β i z' S = 1 := by
            rw [zTilde_apply]
            exact Finset.prod_eq_one fun j hj ↦ by simp [hz j (hSN hj)]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, Set.indicator_of_mem hz, hzt, mul_one]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Set.indicator_of_notMem hz, zero_mul]
      · by_cases hz : ∀ j ∈ inNbhd G i, z' j = false
        · have hzt : zTilde G β i z' S = if S.1 = ∅ then 1 else 0 := by
            rw [zTilde_apply]
            by_cases hS0 : S.1 = ∅
            · simp [hS0]
            · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS0]
              exact Finset.prod_eq_zero hj (by simp [hz j (hSN hj)])
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, Set.indicator_of_mem hz, hzt, mul_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, Set.indicator_of_notMem hz, zero_mul]
    rw [hEq, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_indicator_const _ MeasurableSet.of_discrete,
      integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, smul_eq_mul,
      mul_inv_cancel₀ hE₁, mul_comm (μ.real E₀), inv_mul_cancel_right₀ hE₀, thetaVec_apply]
    by_cases hS0 : S.1 = ∅ <;> simp [hS0]
  have hInv : IsUnit (designMatrix G μ β i) := isUnit_designMatrix_of_nbhd_support β hSupp
  have hpinv : (designMatrix G μ β i).pinv *ᵥ thetaVec G β i = cVec G F β i := by
    rw [hInv.pinv_eq_inv, ← hM_mul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]
  rw [unitEst_eq_outcome_mul_dotProduct, hpinv, dotProduct_comm,
    ← outcome_eq_dotProduct_zTilde hNI hLow i z]
  simp [F, htWeightOutcome]

/-- When `∀ i, G.inDegree i ≤ β` and every neighborhood configuration has positive probability
under `μ`, `tteHat G Y μ β` coincides pointwise with `tteHorvitzThompson G Y μ`. -/
theorem tteHat_eq_tteHorvitzThompson_of_inDegree_le {G : Digraph V} [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) {μ : Measure (V → Bool)} [IsFiniteMeasure μ] {β : ℕ}
    (hβ : ∀ i, G.inDegree i ≤ β)
    (hSupp : ∀ i (S : Finset V), S ⊆ inNbhd G i →
      μ {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)} ≠ 0)
    (z : V → Bool) :
    tteHat G Y μ β z = tteHorvitzThompson G Y μ z := by
  rw [tteHat_def, tteHorvitzThompson_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitEst_eq_horvitzThompson_of_inDegree_le Y (hβ i) (hSupp i) z]
  congr 1
  congr 1 <;> (split_ifs <;> rfl)

/-- When `maxInDegree G ≤ β` and every neighborhood configuration has positive probability under
`μ`, `tteHat G Y μ β` coincides pointwise with `tteHorvitzThompson G Y μ`. -/
theorem tteHat_eq_tteHorvitzThompson_of_maxInDegree_le {G : Digraph V} [DecidableRel G.Adj]
    (Y : V → (V → Bool) → ℝ) {μ : Measure (V → Bool)} [IsFiniteMeasure μ] {β : ℕ}
    (hβ : maxInDegree G ≤ β)
    (hSupp : ∀ i (S : Finset V), S ⊆ inNbhd G i →
      μ {z | ∀ j ∈ inNbhd G i, (z j = true ↔ j ∈ S)} ≠ 0)
    (z : V → Bool) :
    tteHat G Y μ β z = tteHorvitzThompson G Y μ z :=
  tteHat_eq_tteHorvitzThompson_of_inDegree_le Y
    (fun i ↦ (inDegree_le_maxInDegree G i).trans hβ) hSupp z

end HorvitzThompsonEquivalence

/-! ### Closed Form of Horvitz–Thompson Under Bernoulli Graph Cluster Randomization -/

section HorvitzThompsonGCR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real probability mass `(bernoulliBoolMeasure p).real {b}` for `0 ≤ p ≤ 1`. -/
theorem bernoulliBoolMeasure_singleton_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliBoolMeasure p).real {b} = if b then p else 1 - p := by
  have h := integral_bernoulliBoolMeasure hp0 hp1 (({b} : Set Bool).indicator fun _ ↦ (1 : ℝ))
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one] at h
  cases b <;> simpa using h

/-- Under Bernoulli graph cluster randomization `gcrMeasure C p` with `0 ≤ p ≤ 1`, the probability
that every unit in `inNbhd G i` receives assignment `b` equals `(if b then p else 1 - p)` raised to
`#(clusterNbhd G C i)`. -/
theorem gcrMeasure_real_nbhd_const (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : V) (b : Bool) :
    (gcrMeasure C p).real {z | ∀ j ∈ inNbhd G i, z j = b} =
      (if b then p else 1 - p) ^ #(clusterNbhd G C i) := by
  let S : Finset C.parts := C.parts.attach.filter fun K ↦ K.1 ∈ clusterNbhd G C i
  have hcard : #S = #(clusterNbhd G C i) :=
    Finset.card_bij (fun K _ ↦ K.1) (fun K hK ↦ (Finset.mem_filter.mp hK).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun K hK ↦
        ⟨⟨K, subset_parts_of_mem_clusterNbhd hK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hK⟩, rfl⟩
  have hpre : clusterToUnit C ⁻¹' {z | ∀ j ∈ inNbhd G i, z j = b} =
      (S : Set C.parts).pi (fun _ ↦ ({b} : Set Bool)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S,
      Finset.mem_filter, Finset.mem_attach, true_and, Set.mem_singleton_iff,
      clusterToUnit_apply, mem_clusterNbhd_iff]
    refine ⟨fun hw x ⟨j, hj, hpart⟩ ↦ ?_,
      fun hw j hj ↦ hw ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ ⟨j, hj, rfl⟩⟩
    have hx : x = ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ := Subtype.ext hpart.symm
    rw [hx]
    exact hw j hj
  rw [Measure.real, gcrMeasure_def,
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, hpre,
    bernoulliClusterMeasure_def, Measure.pi_pi_finset, ENNReal.toReal_prod, Finset.prod_const,
    hcard, ← Measure.real, bernoulliBoolMeasure_singleton_real hp0 hp1 b]

/-- Under `z = clusterToUnit C w` and `gcrMeasure C p` with `0 < p` and `p < 1`, the
Horvitz–Thompson estimator expands over subsets `U ⊆ clusterNbhd G C i` in products of centered
cluster indicators `(treatInd (w K) - p) / (p * (1 - p))`. -/
theorem tteHorvitzThompson_gcrMeasure_eq (G : Digraph V) [DecidableRel G.Adj]
    (C : Finpartition (Finset.univ : Finset V)) (Y : V → (V → Bool) → ℝ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (w : C.parts → Bool) :
    tteHorvitzThompson G Y (gcrMeasure C p) (clusterToUnit C w) =
      (Fintype.card V : ℝ)⁻¹ * ∑ i : V, Y i (clusterToUnit C w) *
        ∑ U : (clusterNbhd G C i).powerset,
          ((1 - p) ^ #U.1 - (-p) ^ #U.1) *
            ∏ K ∈ U.1.attach,
              (treatInd (w ⟨K.1,
                subset_parts_of_mem_clusterNbhd (Finset.mem_powerset.mp U.2 K.2)⟩) - p) /
                  (p * (1 - p)) := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have hp1_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [tteHorvitzThompson_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [gcrMeasure_real_nbhd_const G C hp0.le hp1.le i true,
    gcrMeasure_real_nbhd_const G C hp0.le hp1.le i false]
  simp only [↓reduceIte, Bool.false_eq_true]
  let N := clusterNbhd G C i
  let wExt : Finset V → ℝ := fun K ↦ if hK : K ∈ C.parts then treatInd (w ⟨K, hK⟩) else 0
  let g : Finset V → ℝ := fun K ↦ (wExt K - p) / (p * (1 - p))
  have h1 : (if ∀ j ∈ inNbhd G i, clusterToUnit C w j = true then (p ^ #N)⁻¹ else 0) =
      ∏ K ∈ N, ((1 - p) * g K + 1) := by
    rw [Finset.prod_congr rfl fun K _ ↦ show (1 - p) * g K + 1 = wExt K / p by
      dsimp only [g]; field_simp; ring]
    by_cases hall : ∀ j ∈ inNbhd G i, clusterToUnit C w j = true
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      have hp_eq : (∏ K ∈ N, wExt K / p) = ∏ _K ∈ N, p⁻¹ := Finset.prod_congr rfl fun K hK ↦ by
        obtain ⟨j, hj, rfl⟩ := mem_clusterNbhd_iff.mp hK
        have hmem : C.part j ∈ C.parts := C.part_mem.mpr (Finset.mem_univ j)
        have hwj : w ⟨C.part j, hmem⟩ = true := by simpa [clusterToUnit_apply] using hall j hj
        simp [wExt, hmem, hwj, one_div]
      rw [hp_eq, Finset.prod_const, inv_pow]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
      push Not at hall
      obtain ⟨j, hj, hne⟩ := hall
      have hmem : C.part j ∈ C.parts := C.part_mem.mpr (Finset.mem_univ j)
      have hwj : w ⟨C.part j, hmem⟩ = false :=
        Bool.eq_false_iff.mpr (by simpa [clusterToUnit_apply] using hne)
      exact (Finset.prod_eq_zero (mem_clusterNbhd_iff.mpr ⟨j, hj, rfl⟩)
        (by simp [wExt, hmem, hwj])).symm
  have h0 : (if ∀ j ∈ inNbhd G i, clusterToUnit C w j = false then ((1 - p) ^ #N)⁻¹ else 0) =
      ∏ K ∈ N, ((-p) * g K + 1) := by
    rw [Finset.prod_congr rfl fun K _ ↦ show (-p) * g K + 1 = (1 - wExt K) / (1 - p) by
      dsimp only [g]; field_simp; ring]
    by_cases hall : ∀ j ∈ inNbhd G i, clusterToUnit C w j = false
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
      have hp_eq : (∏ K ∈ N, (1 - wExt K) / (1 - p)) = ∏ _K ∈ N, (1 - p)⁻¹ :=
        Finset.prod_congr rfl fun K hK ↦ by
          obtain ⟨j, hj, rfl⟩ := mem_clusterNbhd_iff.mp hK
          have hmem : C.part j ∈ C.parts := C.part_mem.mpr (Finset.mem_univ j)
          have hwj : w ⟨C.part j, hmem⟩ = false := by simpa [clusterToUnit_apply] using hall j hj
          simp [wExt, hmem, hwj, one_div]
      rw [hp_eq, Finset.prod_const, inv_pow]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
      push Not at hall
      obtain ⟨j, hj, hne⟩ := hall
      have hmem : C.part j ∈ C.parts := C.part_mem.mpr (Finset.mem_univ j)
      have hwj : w ⟨C.part j, hmem⟩ = true :=
        Bool.eq_true_of_not_eq_false (by simpa [clusterToUnit_apply] using hne)
      exact (Finset.prod_eq_zero (mem_clusterNbhd_iff.mpr ⟨j, hj, rfl⟩)
        (by simp [wExt, hmem, hwj])).symm
  rw [h1, h0, Finset.prod_add, Finset.prod_add, ← Finset.sum_sub_distrib,
    Finset.univ_eq_attach, ← Finset.sum_attach N.powerset]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← sub_mul, ← Finset.prod_attach U.1 g]
  congr 1
  refine Finset.prod_congr rfl fun K _ ↦ ?_
  have hmem : K.1 ∈ C.parts := subset_parts_of_mem_clusterNbhd (Finset.mem_powerset.mp U.2 K.2)
  simp [g, wExt, hmem]

end HorvitzThompsonGCR

/-! ### Strict Variance Separation Between Horvitz–Thompson and Low-Order Pseudoinverse -/

section Example2

/-- Three-unit potential outcome model on `Fin 3` with complete neighborhoods `Finset.univ`,
monomial coefficients `1` on singletons, `-1` on pairs, and `0` otherwise (`β* = 2`). -/
def example2Outcome : Fin 3 → (Fin 3 → Bool) → ℝ :=
  fun _ z ↦ ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
    (if #S = 1 then (1 : ℝ) else if #S = 2 then -1 else 0) * ∏ j ∈ S, treatInd (z j)

lemma example2Outcome_def :
    example2Outcome = fun _ z ↦ ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (if #S = 1 then (1 : ℝ) else if #S = 2 then -1 else 0) * ∏ j ∈ S, treatInd (z j) := by rfl

@[simp]
theorem example2Outcome_apply (i : Fin 3) (z : Fin 3 → Bool) :
    example2Outcome i z = ∑ S ∈ (Finset.univ : Finset (Fin 3)).powerset,
      (if #S = 1 then (1 : ℝ) else if #S = 2 then -1 else 0) * ∏ j ∈ S, treatInd (z j) := by rfl

private lemma inNbhd_top_fin3 (i : Fin 3) : inNbhd (⊤ : Digraph (Fin 3)) i = Finset.univ := by
  ext j; simp [mem_inNbhd_iff]

private lemma sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    (∑ z : Fin 3 → Bool, f z) =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun z ↦ (z 0, z 1, z 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun z ↦ by ext j; fin_cases j <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
  ring

private lemma example2Outcome_eq_indicator (i : Fin 3) (z : Fin 3 → Bool) :
    example2Outcome i z =
      if #(Finset.univ.filter fun j : Fin 3 ↦ z j = true) = 1 ∨
         #(Finset.univ.filter fun j : Fin 3 ↦ z j = true) = 2 then 1 else 0 := by
  let Z : Finset (Fin 3) := Finset.univ.filter fun j ↦ z j = true
  rw [example2Outcome_apply,
    ← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ Z))]
  · have hsum : (∑ S ∈ Z.powerset,
        (if #S = 1 then (1 : ℝ) else if #S = 2 then -1 else 0) * ∏ j ∈ S, treatInd (z j)) =
        (#(Z.powersetCard 1) : ℝ) - (#(Z.powersetCard 2) : ℝ) := by
      simp only [Finset.powersetCard_eq_filter, Finset.card_filter]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hp1 : (∏ j ∈ S, treatInd (z j)) = 1 := Finset.prod_eq_one fun j hj ↦ by
        simp [(Finset.mem_filter.mp (Finset.mem_powerset.mp hS hj)).2]
      rw [hp1, mul_one]
      by_cases h1 : #S = 1 <;> by_cases h2 : #S = 2 <;> simp [h1, h2]
    rw [hsum, Finset.card_powersetCard, Finset.card_powersetCard]
    have hZle : #Z ≤ 3 := (Finset.card_le_card (Finset.subset_univ Z)).trans (by simp)
    change _ = if #Z = 1 ∨ #Z = 2 then (1 : ℝ) else 0
    interval_cases #Z <;> norm_num
  · intro S _ hSZ
    obtain ⟨j, hjS, hjZ⟩ := Finset.not_subset.mp (Finset.mem_powerset.not.mp hSZ)
    have hzf : z j = false := by
      cases hzj : z j
      · rfl
      · exact False.elim (hjZ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩))
    rw [Finset.prod_eq_zero hjS (by simp [hzf]), mul_zero]

private lemma bot_part_eq_singleton {V : Type*} [Fintype V] [DecidableEq V] (j : V) :
    (⊥ : Finpartition (Finset.univ : Finset V)).part j = {j} := by
  let C := (⊥ : Finpartition (Finset.univ : Finset V))
  obtain ⟨a, _, ha⟩ := Finpartition.mem_bot_iff.mp (C.part_mem.mpr (Finset.mem_univ j))
  have hj : j ∈ C.part j := C.mem_part (Finset.mem_univ j)
  rw [← ha, Finset.mem_singleton] at hj
  rw [← ha, hj]

private lemma gcrMeasure_bot_half_singleton (z : Fin 3 → Bool) :
    gcrMeasure (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) (1 / 2) {z} = 1 / 8 := by
  let C := (⊥ : Finpartition (Finset.univ : Finset (Fin 3)))
  let wz : C.parts → Bool := fun K ↦ decide (∃ j : Fin 3, j ∈ K.1 ∧ z j = true)
  have hpre : clusterToUnit C ⁻¹' {z} = (Set.univ : Set C.parts).pi (fun K ↦ {wz K}) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_const]
    refine ⟨fun hw K ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨j, _, hj⟩ := Finpartition.mem_bot_iff.mp K.2
      have hKj : K = ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ :=
        Subtype.ext (hj.symm.trans (bot_part_eq_singleton j).symm)
      have hwj : w ⟨C.part j, C.part_mem.mpr (Finset.mem_univ j)⟩ = z j := by
        rw [← clusterToUnit_apply C w j, hw]
      have hpart : C.part j = {j} := bot_part_eq_singleton j
      rw [hKj, hwj]
      cases hzj : z j <;> simp [wz, hpart, hzj]
    · ext j
      have hpart : C.part j = {j} := bot_part_eq_singleton j
      rw [clusterToUnit_apply, hw]
      cases hzj : z j <;> simp [wz, hpart, hzj]
  have hcard : Fintype.card C.parts = 3 := by rw [Fintype.card_coe, Finpartition.card_bot]; simp
  have hbern : ∀ b : Bool, bernoulliBoolMeasure (1 / 2) {b} = (1 / 2 : ℝ≥0∞) := fun b ↦ by
    have hr := bernoulliBoolMeasure_singleton_real (p := 1 / 2) (by norm_num) (by norm_num) b
    have htr : (bernoulliBoolMeasure (1 / 2) {b}).toReal = 1 / 2 := by
      rw [← Measure.real_def, hr]; cases b <;> norm_num
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), htr,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [gcrMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete, hpre,
    bernoulliClusterMeasure_def, Measure.pi_pi]
  simp_rw [hbern]
  rw [Finset.prod_const, Finset.card_univ, hcard, one_div, ← ENNReal.inv_pow]
  norm_num

private lemma integral_gcrMeasure_bot_half (f : (Fin 3 → Bool) → ℝ) :
    ∫ z, f z ∂gcrMeasure (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) (1 / 2) =
      (1 / 8 : ℝ) * ∑ z : Fin 3 → Bool, f z := by
  rw [integral_fintype Integrable.of_finite]
  have hr : ∀ z, (gcrMeasure (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) (1 / 2)).real {z} =
      1 / 8 := fun z ↦ by rw [Measure.real, gcrMeasure_bot_half_singleton]; norm_num
  simp_rw [hr, smul_eq_mul, ← Finset.mul_sum]

private lemma example2_tteHat_eq (z : Fin 3 → Bool) :
    tteHat (⊤ : Digraph (Fin 3)) example2Outcome
        (gcrMeasure (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) (1 / 2)) 2 z =
      if #(Finset.univ.filter fun j : Fin 3 ↦ z j = true) = 1 then -2
      else if #(Finset.univ.filter fun j : Fin 3 ↦ z j = true) = 2 then 2 else 0 := by
  let G : Digraph (Fin 3) := ⊤
  let μ := gcrMeasure (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) (1 / 2)
  change tteHat G example2Outcome μ 2 z = _
  have hunit : ∀ (i : Fin 3) (z : Fin 3 → Bool),
      ((designMatrix G μ 2 i).pinv *ᵥ thetaVec G 2 i) ⬝ᵥ zTilde G 2 i z =
        -6 + 4 * (treatInd (z 0) + treatInd (z 1) + treatInd (z 2)) := by
    intro i z
    let u : nbhdSubsets G 2 i → ℝ := fun S ↦
      if #S.1 = 0 then -6 else if #S.1 = 1 then 4 else 0
    have hu_dot : ∀ z' : Fin 3 → Bool, u ⬝ᵥ zTilde G 2 i z' =
        -6 + 4 * (treatInd (z' 0) + treatInd (z' 1) + treatInd (z' 2)) := by
      intro z'
      simp only [dotProduct, Finset.univ_eq_attach, zTilde_apply, u]
      rw [Finset.sum_attach (nbhdSubsets G 2 i)
        (fun S ↦ (if #S = 0 then (-6 : ℝ) else if #S = 1 then 4 else 0) *
          ∏ j ∈ S, treatInd (z' j))]
      have hsub0 : ({∅, {0}, {1}, {2}} : Finset (Finset (Fin 3))) ⊆ nbhdSubsets G 2 i := by
        intro S hS
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        rw [mem_nbhdSubsets_iff, inNbhd_top_fin3]
        rcases hS with rfl | rfl | rfl | rfl <;> simp
      rw [← Finset.sum_subset hsub0]
      · simp only [Fin.isValue, Finset.card_eq_zero, ite_mul, neg_mul, zero_mul,
          Finset.mem_insert, Finset.empty_ne_singleton, Finset.mem_singleton, or_self,
          not_false_eq_true, Finset.sum_insert, ↓reduceIte, Finset.prod_empty, mul_one,
          Finset.singleton_inj, zero_ne_one, Fin.reduceEq, Finset.singleton_ne_empty,
          Finset.card_singleton, Finset.prod_singleton, Finset.sum_singleton, add_right_inj]
        ring
      · intro S _ hnot
        fin_cases S <;> first | exact absurd (by decide) hnot | simp
    have hInv : IsUnit (designMatrix G μ 2 i) := by
      refine isUnit_designMatrix_of_nbhd_support 2 fun S _ ↦ ?_
      have hmem : subsetTreat S ∈
          ({z' : Fin 3 → Bool | ∀ j ∈ inNbhd G i, (z' j = true ↔ j ∈ S)} : Set _) :=
        fun j _ ↦ by simp
      have hpos : (0 : ℝ≥0∞) < μ {subsetTreat S} := by
        rw [gcrMeasure_bot_half_singleton]; norm_num
      exact ne_of_gt (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hmem)))
    have hMu : designMatrix G μ 2 i *ᵥ u = thetaVec G 2 i := by
      ext ⟨S, hS⟩
      have hmul : (designMatrix G μ 2 i *ᵥ u) ⟨S, hS⟩ =
          ∫ z', zTilde G 2 i z' ⟨S, hS⟩ * (u ⬝ᵥ zTilde G 2 i z') ∂μ := by
        simp only [mulVec, dotProduct, designMatrix_apply, Finset.mul_sum]
        simp_rw [← integral_mul_const]
        rw [← integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [hmul, integral_gcrMeasure_bot_half, sum_fin3_bool, thetaVec_apply]
      simp only [hu_dot, zTilde_apply, ← Finset.card_eq_zero]
      have hle : #S ≤ 2 := (mem_nbhdSubsets_iff.mp hS).2
      fin_cases S <;>
        first | exact absurd hle (by decide) | norm_num [Finset.prod_cons, treatInd_def]
    have hpinv : (designMatrix G μ 2 i).pinv *ᵥ thetaVec G 2 i = u := by
      rw [hInv.pinv_eq_inv, ← hMu, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hInv), Matrix.one_mulVec]
    rw [hpinv, hu_dot]
  rw [tteHat_eq_sum_outcome_mul]
  simp_rw [hunit _ z, example2Outcome_eq_indicator _ z]
  rw [Finset.sum_const]
  have hwt : treatInd (z 0) + treatInd (z 1) + treatInd (z 2) =
      (#(Finset.univ.filter fun j : Fin 3 ↦ z j = true) : ℝ) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
    cases z 0 <;> cases z 1 <;> cases z 2 <;> norm_num [treatInd_def]
  rw [hwt, show (Fintype.card (Fin 3) : ℝ) = 3 by norm_num,
    show #(Finset.univ : Finset (Fin 3)) = 3 by simp, nsmul_eq_mul]
  set k := #(Finset.univ.filter fun j : Fin 3 ↦ z j = true)
  have hkle : k ≤ 3 := (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
  change (3 : ℝ)⁻¹ * (3 * ((if k = 1 ∨ k = 2 then (1 : ℝ) else 0) * (-6 + 4 * (k : ℝ)))) =
    if k = 1 then -2 else if k = 2 then 2 else 0
  interval_cases k <;> norm_num

/-- On `Fin 3` with complete interference digraph `⊤`, unit `Bern(1 / 2)` randomization
`μ = gcrMeasure ⊥ (1 / 2)`, and `example2Outcome`:
1. `example2Outcome` satisfies neighborhood interference and `β* = 2` low-order interactions
   with exact monomial coefficients `1` on singletons and `-1` on pairs, while `G.inDegree i = 3`.
2. `tteHorvitzThompson` vanishes identically (`∀ z, tteHorvitzThompson ⊤ example2Outcome μ z = 0`)
   and has variance `0`.
3. `tteHat ⊤ example2Outcome μ 2` takes `0` with probability `1 / 4` and `±2` each with
   probability `3 / 8`, giving variance `3 > 0`; correspondingly, the unnormalized sum
   `3 * tteHat ⊤ example2Outcome μ 2` takes `0` with probability `1 / 4` and `±6` each with
   probability `3 / 8`, giving variance `27`. -/
theorem example2_horvitzThompson_and_tteHat :
    let G : Digraph (Fin 3) := ⊤
    let μ := gcrMeasure (⊥ : Finpartition (Finset.univ : Finset (Fin 3))) (1 / 2)
    HasNeighborhoodInterference G example2Outcome ∧
      HasLowOrderInteractions G example2Outcome 2 ∧
      (∀ i : Fin 3, G.inDegree i = 3) ∧
      (∀ (i : Fin 3) (S : Finset (Fin 3)),
        monomialCoeff G example2Outcome i S =
          if #S = 1 then 1 else if #S = 2 then -1 else 0) ∧
      (∀ z, tteHorvitzThompson G example2Outcome μ z = 0) ∧
      variance (tteHorvitzThompson G example2Outcome μ) μ = 0 ∧
      μ {z | tteHat G example2Outcome μ 2 z = 0} = 1 / 4 ∧
      μ {z | tteHat G example2Outcome μ 2 z = 2} = 3 / 8 ∧
      μ {z | tteHat G example2Outcome μ 2 z = -2} = 3 / 8 ∧
      variance (tteHat G example2Outcome μ 2) μ = 3 ∧
      μ {z | 3 * tteHat G example2Outcome μ 2 z = 0} = 1 / 4 ∧
      μ {z | 3 * tteHat G example2Outcome μ 2 z = 6} = 3 / 8 ∧
      μ {z | 3 * tteHat G example2Outcome μ 2 z = -6} = 3 / 8 ∧
      variance (fun z ↦ 3 * tteHat G example2Outcome μ 2 z) μ = 27 := by
  intro G μ
  have hNI : HasNeighborhoodInterference G example2Outcome :=
    hasNeighborhoodInterference_iff.mpr fun _ z₁ z₂ hz ↦ by
      rw [show z₁ = z₂ by ext j; exact hz j (by simp [G, mem_inNbhd_iff])]
  have hmc : ∀ (i : Fin 3) (S : Finset (Fin 3)),
      monomialCoeff G example2Outcome i S =
        if #S = 1 then 1 else if #S = 2 then -1 else 0 := fun i S ↦
    monomialCoeff_eq_of_outcome_eq_sum
      (c := fun T ↦ if #T = 1 then 1 else if #T = 2 then -1 else 0)
      (fun _ ↦ by rw [inNbhd_top_fin3]; rfl) (by rw [inNbhd_top_fin3]; exact Finset.subset_univ S)
  have hLow : HasLowOrderInteractions G example2Outcome 2 :=
    hasLowOrderInteractions_iff.mpr fun i S _ hlt ↦ by
      rw [hmc i S]; simp [show #S ≠ 1 by omega, show #S ≠ 2 by omega]
  have hdeg : ∀ i : Fin 3, G.inDegree i = 3 := fun i ↦ by
    rw [← card_inNbhd G i, inNbhd_top_fin3]; simp
  have hHT : ∀ z, tteHorvitzThompson G example2Outcome μ z = 0 := fun z ↦ by
    rw [tteHorvitzThompson_def, mul_eq_zero]; right
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with ht hc₁ hc₂
    · rw [example2Outcome_eq_indicator, show (Finset.univ.filter fun j : Fin 3 ↦ z j = true) =
        Finset.univ by ext j; simp [ht j (by rw [inNbhd_top_fin3]; exact Finset.mem_univ j)]]; simp
    · rw [example2Outcome_eq_indicator, show (Finset.univ.filter fun j : Fin 3 ↦ z j = true) =
        Finset.univ by ext j; simp [ht j (by rw [inNbhd_top_fin3]; exact Finset.mem_univ j)]]; simp
    · rw [example2Outcome_eq_indicator, show (Finset.univ.filter fun j : Fin 3 ↦ z j = true) =
        ∅ by ext j; simp [hc₂ j (by rw [inNbhd_top_fin3]; exact Finset.mem_univ j)]]; simp
    · simp
  have hHT_var : variance (tteHorvitzThompson G example2Outcome μ) μ = 0 := by
    rw [show tteHorvitzThompson G example2Outcome μ = 0 from funext hHT, variance_zero]
  classical
  have hprob_eq : ∀ (c q : ℝ),
      (1 / 8 : ℝ) * (∑ z : Fin 3 → Bool,
        if tteHat G example2Outcome μ 2 z = c then (1 : ℝ) else 0) = q →
      μ {z | tteHat G example2Outcome μ 2 z = c} = ENNReal.ofReal q := fun c q hq ↦ by
    let E : Set (Fin 3 → Bool) := {z | tteHat G example2Outcome μ 2 z = c}
    have hint := integral_indicator_const (1 : ℝ) (s := E) MeasurableSet.of_discrete (μ := μ)
    rw [smul_eq_mul, mul_one, integral_gcrMeasure_bot_half] at hint
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ E), ← Measure.real, ← hint, ← hq]; rfl
  have hcard_vec : ∀ a b c : Bool,
      #(Finset.univ.filter fun j : Fin 3 ↦ (![a, b, c] : Fin 3 → Bool) j = true) =
        (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := fun a b c ↦ by
    rw [Finset.card_filter, Fin.sum_univ_three]; cases a <;> cases b <;> cases c <;> rfl
  have hp0 : μ {z | tteHat G example2Outcome μ 2 z = 0} = 1 / 4 := by
    simpa [ENNReal.ofReal_div_of_pos] using hprob_eq 0 (1 / 4) (by
      rw [sum_fin3_bool]; simp only [G, μ, example2_tteHat_eq, hcard_vec]; norm_num)
  have hp2 : μ {z | tteHat G example2Outcome μ 2 z = 2} = 3 / 8 := by
    simpa [ENNReal.ofReal_div_of_pos] using hprob_eq 2 (3 / 8) (by
      rw [sum_fin3_bool]; simp only [G, μ, example2_tteHat_eq, hcard_vec]; norm_num)
  have hpm2 : μ {z | tteHat G example2Outcome μ 2 z = -2} = 3 / 8 := by
    simpa [ENNReal.ofReal_div_of_pos] using hprob_eq (-2) (3 / 8) (by
      rw [sum_fin3_bool]; simp only [G, μ, example2_tteHat_eq, hcard_vec]; norm_num)
  have hvar3 : variance (tteHat G example2Outcome μ 2) μ = 3 := by
    rw [variance_eq_sub (memLp_of_fintype _ 2), show ∫ z, tteHat G example2Outcome μ 2 z ∂μ = 0 by
      rw [integral_gcrMeasure_bot_half, sum_fin3_bool]
      simp only [G, μ, example2_tteHat_eq, hcard_vec]; norm_num]
    change (∫ z, (tteHat G example2Outcome μ 2 z) ^ 2 ∂μ) - 0 ^ 2 = 3
    rw [integral_gcrMeasure_bot_half, sum_fin3_bool]
    simp only [G, μ, example2_tteHat_eq, hcard_vec]; norm_num
  have hp3_0 : μ {z | 3 * tteHat G example2Outcome μ 2 z = 0} = 1 / 4 := by
    convert hp0 using 2; ext z; simp
  have hp3_6 : μ {z | 3 * tteHat G example2Outcome μ 2 z = 6} = 3 / 8 := by
    convert hp2 using 2; ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hp3_m6 : μ {z | 3 * tteHat G example2Outcome μ 2 z = -6} = 3 / 8 := by
    convert hpm2 using 2; ext z; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hvar27 : variance (fun z ↦ 3 * tteHat G example2Outcome μ 2 z) μ = 27 := by
    rw [variance_const_mul, hvar3]; norm_num
  exact ⟨hNI, hLow, hdeg, hmc, hHT, hHT_var, hp0, hp2, hpm2, hvar3, hp3_0, hp3_6, hp3_m6, hvar27⟩

end Example2

end Papers.arxiv_2405_07979
