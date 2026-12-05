module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.SampleMedian
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2403_05893.GibbsAndCooling
public import Papers.arxiv_2403_05893.ReedMullerFoundations

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Probability.Independence.Integration

/-!
# Dyer–Frieze Product Guarantees, Median-of-Means Amplification, and Complexity Bounds

This module formalizes the theoretical guarantees and computational complexity comparisons from
Section III (`mainresults.tex`) and Appendix I (`app-theoretical-guarantees.tex`) of
Jain–Rameshwar–Kashyap (`arXiv:2403.05893v1`):

* **Repaired Dyer–Frieze product estimator theorem** (`thm:dyer`,
  `app-theoretical-guarantees.tex:4-10`): for an independent array `S : Fin ℓ → Fin t → Ω → ℝ` of
  almost-surely nonnegative `L²` random variables with row means `μ i > 0` and row second-moment
  ratios `𝔼[S_{i,j}²] / (𝔼[S_{i,j}])² ≤ B`, taking `t ≥ 16 B ℓ / ε²` ensures that the product of
  row sample means `V̂ = ∏_i V_i` (`ProbabilityTheory.sampleMean`) lies within
  `[(1 - ε) ∏_i μ_i, (1 + ε) ∏_i μ_i]` with probability at least `3 / 4`.
* **Annealed estimator concentration** (`cor:dyer`, `app-theoretical-guarantees.tex:12-29`):
  specialization to `canonicalAnnealedMeasure` with `B = e²`, `t ≥ 16 e² ℓ / ε²`, and combined
  relative-error guarantee `[(1 - ε)(1 + δ) A(ω), (1 + ε)(1 + δ) A(ω)]` for `A(ω) > 0`.
* **Median-of-means amplification** (`app-theoretical-guarantees.tex:23-25`): deterministic
  order-statistic count bound for `ProbabilityTheory.centralSampleMedian`, exponential failure
  decay `(√3 / 2)^{2 T + 1}` across `2 T + 1` independent repetitions, and explicit quantitative
  `T = O(log γ⁻¹)` repetition bound (`medianOfMeans_repetitions_bound`,
  `medianOfMeans_repetitions_isBigO`).
* **Polynomial vs. exponential complexity bounds** (`mainresults.tex:16`,
  `app-theoretical-guarantees.tex:26-32`): `Θ(n^6)` sample complexity of the annealed estimator,
  super-polynomial decay of `2^n exp(-c' n^2)`, exponential `min(2^k, 2^{n-k})` brute-force lower
  bound at linear rates, Sarwate coset count `2^{\binom{m-1}{(m-1)/2}}` for self-dual
  `RM(m, (m-1)/2)` across all odd `m ≥ 1`, and central binomial asymptotic `Θ(4^k / √k)`
  (`Θ(2^m / √(m-1))`).

## Source correspondence

* `app-theoretical-guarantees.tex:4-10`: `dyerFrieze_product_bound`,
  `dyerFrieze_product_bound_toReal`.
* `app-theoretical-guarantees.tex:12-22, 27-29`: `annealedEstimator_guarantee`,
  `annealedEstimator_weightEnum_guarantee`.
* `app-theoretical-guarantees.tex:23-25`: `card_bad_ge_of_centralSampleMedian_not_mem_Icc`,
  `medianOfMeans_amplification`, `medianOfMeans_repetitions_bound`,
  `medianOfMeans_repetitions_isBigO`, `exists_medianOfMeans_repetitions`.
* `mainresults.tex:16`, `app-theoretical-guarantees.tex:26-32`: `totalSamples_isTheta_pow_six`,
  `relError_bound_isLittleO_one`, `bruteForce_exp_lower_bound`, `sarwate_coset_card`,
  `sarwate_coset_card_rmCode`, `centralBinom_isTheta`, `oddMiddleChoose_isTheta`.

## Formalization Notes

* `app-theoretical-guarantees.tex:4-10`: `thm:dyer` states `ε ≥ 0` and omits nonnegativity
  `0 ≤ᵐ[P] S i j` and positivity of row expectations `0 < ∫ ω, S i j ω ∂P`; at `ε = 0` or when
  variables can change sign or have zero mean, the bound fails. Formal counterexamples are in
  `Errata.lean`.
-/

public section

namespace Papers.arxiv_2403_05893

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Repaired Dyer–Frieze product estimator theorem (`thm:dyer`) -/

section DyerFrieze

private lemma block_prod_integrable_and_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ t : ℕ} {S : Fin ℓ → Fin t → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry S) P)
    (hmeas : ∀ i j, AEMeasurable (S i j) P)
    {g : Fin ℓ → (Fin t → ℝ) → ℝ} (hg : ∀ i, Measurable (g i))
    (hint : ∀ i, Integrable (fun ω ↦ g i (fun j ↦ S i j ω)) P) :
    let W : Fin ℓ → Ω → ℝ := fun i ω ↦ g i (fun j ↦ S i j ω)
    Integrable (fun ω ↦ ∏ i : Fin ℓ, W i ω) P ∧
      ∫ ω, ∏ i : Fin ℓ, W i ω ∂P = ∏ i : Fin ℓ, ∫ ω, W i ω ∂P := by
  dsimp only
  let W : Fin ℓ → Ω → ℝ := fun i ω ↦ g i (fun j ↦ S i j ω)
  have hblock_indep : ∀ (i : Fin ℓ) (s : Finset (Fin ℓ)), i ∉ s →
      W i ⟂ᵢ[P] (fun ω ↦ ∏ k ∈ s, W k ω) := by
    intro i s his
    let A : Finset (Fin ℓ × Fin t) := Finset.univ.image (i, ·)
    let B : Finset (Fin ℓ × Fin t) := s.biUnion fun k ↦ Finset.univ.image (k, ·)
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      rcases Finset.mem_image.mp hpA with ⟨j₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hpB with ⟨k, hk, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨j₂, _, h⟩
      have hki : k = i := congrArg Prod.fst h
      exact his (hki ▸ hk)
    have hindAB := hindep.indepFun_finset₀ A B hAB fun p ↦ hmeas p.1 p.2
    let fA : (A → ℝ) → ℝ := fun v ↦
      g i fun j ↦ v ⟨(i, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    let fB : (B → ℝ) → ℝ := fun v ↦ ∏ k : s,
      g k.1 fun j ↦ v ⟨(k.1, j), Finset.mem_biUnion.mpr
        ⟨k.1, k.2, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
    have hfA : Measurable fA :=
      (hg i).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have hfB : Measurable fB := Finset.measurable_prod Finset.univ fun k _ ↦
      (hg k.1).comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    have heqA : W i = fA ∘ (fun ω (p : A) ↦ Function.uncurry S p.1 ω) := rfl
    have heqB : (fun ω ↦ ∏ k ∈ s, W k ω) =
        fB ∘ (fun ω (p : B) ↦ Function.uncurry S p.1 ω) := by
      ext ω
      simp only [Function.comp_apply, fB, W, Function.uncurry_apply_pair]
      rw [← Finset.prod_coe_sort s]
    rw [heqA, heqB]
    exact hindAB.comp hfA hfB
  have hprod : ∀ s : Finset (Fin ℓ),
      Integrable (fun ω ↦ ∏ k ∈ s, W k ω) P ∧
        ∫ ω, ∏ k ∈ s, W k ω ∂P = ∏ k ∈ s, ∫ ω, W k ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨integrable_const 1, by simp [probReal_univ]⟩
    | @insert i s his ih =>
      have hind := hblock_indep i s his
      have hint_mul : Integrable (fun ω ↦ W i ω * ∏ k ∈ s, W k ω) P :=
        hind.integrable_mul (hint i) ih.1
      have heq_mul : (fun ω ↦ ∏ k ∈ insert i s, W k ω) = fun ω ↦ W i ω * ∏ k ∈ s, W k ω := by
        ext ω; rw [Finset.prod_insert his]
      refine ⟨heq_mul ▸ hint_mul, ?_⟩
      simp_rw [heq_mul]
      rw [hind.integral_fun_mul_eq_mul_integral (hint i).aestronglyMeasurable
          ih.1.aestronglyMeasurable,
        ih.2, Finset.prod_insert his]
  exact hprod Finset.univ

private lemma row_sampleMean_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ t : ℕ} {S : Fin ℓ → Fin t → Ω → ℝ} {μ : Fin ℓ → ℝ} {B : ℝ}
    (ht : 0 < t) (hindep : iIndepFun (Function.uncurry S) P)
    (hnonneg : ∀ i j, 0 ≤ᵐ[P] S i j) (hmemLp : ∀ i j, MemLp (S i j) 2 P)
    (hmean : ∀ i j, ∫ ω, S i j ω ∂P = μ i)
    (hsecond : ∀ i j, ∫ ω, (S i j ω) ^ 2 ∂P ≤ B * (μ i) ^ 2) (i : Fin ℓ) :
    let V : Ω → ℝ := fun ω ↦ sampleMean (fun j ↦ S i j ω)
    0 ≤ᵐ[P] V ∧ MemLp V 2 P ∧ ∫ ω, V ω ∂P = μ i ∧
      ∫ ω, (V ω) ^ 2 ∂P ≤ (1 + B / (t : ℝ)) * (μ i) ^ 2 := by
  dsimp only
  let V : Ω → ℝ := fun ω ↦ sampleMean (fun j ↦ S i j ω)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
  have hV_eq_smul : V = fun ω ↦ (t : ℝ)⁻¹ * (fun a ↦ ∑ j : Fin t, S i j a) ω := by
    ext ω; simp [V, sampleMean_apply, div_eq_inv_mul]
  have hV_nonneg : 0 ≤ᵐ[P] V := by
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin t, 0 ≤ S i j ω := ae_all_iff.mpr fun j ↦ hnonneg i j
    filter_upwards [hall] with ω hω
    exact sampleMean_nonneg_of_forall_nonneg hω
  have hsum_memLp : MemLp (fun ω ↦ ∑ j : Fin t, S i j ω) 2 P :=
    memLp_finsetSum Finset.univ fun j _ ↦ hmemLp i j
  have hV_memLp : MemLp V 2 P := hV_eq_smul ▸ hsum_memLp.const_mul (t : ℝ)⁻¹
  have hV_mean : ∫ ω, V ω ∂P = μ i := by
    rw [hV_eq_smul]
    simp only [integral_const_mul]
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hmemLp i j).integrable one_le_two]
    simp_rw [hmean i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ ht_ne, one_mul]
  have hind_row : iIndepFun (fun j : Fin t ↦ S i j) P :=
    hindep.precomp (g := fun j : Fin t ↦ (i, j)) fun _ _ h ↦ (Prod.mk.inj h).2
  have hvar_sum : Var[∑ j : Fin t, S i j; P] = ∑ j : Fin t, Var[S i j; P] :=
    IndepFun.variance_sum (fun j _ ↦ hmemLp i j) fun j₁ _ j₂ _ hne ↦ hind_row.indepFun hne
  have hvar_j : ∀ j : Fin t, Var[S i j; P] ≤ (B - 1) * (μ i) ^ 2 := by
    intro j
    rw [variance_eq_sub (hmemLp i j)]
    have hsq : ∫ ω, (S i j ^ 2) ω ∂P = ∫ ω, (S i j ω) ^ 2 ∂P := rfl
    rw [hsq, hmean i j]
    linarith [hsecond i j]
  have hvar_V : Var[V; P] ≤ ((B - 1) / (t : ℝ)) * (μ i) ^ 2 := by
    have hsum_eq : (fun a ↦ ∑ j : Fin t, S i j a) = ∑ j : Fin t, S i j := by
      ext a; simp
    rw [hV_eq_smul, hsum_eq, variance_const_mul, hvar_sum]
    have hsum_le : ∑ j : Fin t, Var[S i j; P] ≤ (t : ℝ) * ((B - 1) * (μ i) ^ 2) := by
      calc ∑ j : Fin t, Var[S i j; P]
          ≤ ∑ _ : Fin t, (B - 1) * (μ i) ^ 2 := Finset.sum_le_sum fun j _ ↦ hvar_j j
        _ = (t : ℝ) * ((B - 1) * (μ i) ^ 2) := by simp
    calc ((t : ℝ)⁻¹) ^ 2 * ∑ j : Fin t, Var[S i j; P]
        ≤ ((t : ℝ)⁻¹) ^ 2 * ((t : ℝ) * ((B - 1) * (μ i) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = ((B - 1) / (t : ℝ)) * (μ i) ^ 2 := by field_simp [ht_ne]
  have hV_sq : ∫ ω, (V ω) ^ 2 ∂P ≤ (1 + B / (t : ℝ)) * (μ i) ^ 2 := by
    have hv := variance_eq_sub hV_memLp
    have hsq : ∫ ω, (V ^ 2) ω ∂P = ∫ ω, (V ω) ^ 2 ∂P := rfl
    rw [hsq, hV_mean] at hv
    have hdiv_le : (B - 1) / (t : ℝ) ≤ B / (t : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) ht_pos.le
    have hμ_sq : 0 ≤ (μ i) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨hV_nonneg, hV_memLp, hV_mean, hV_sq⟩

private lemma exp_eps_sq_sub_one_le {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 3) :
    Real.exp (ε ^ 2 / 16) - 1 ≤ ε ^ 2 / 4 := by
  have hx_nonneg : 0 ≤ ε ^ 2 / 16 := by positivity
  have hx_lt_one : ε ^ 2 / 16 < 1 := by nlinarith
  have hexp_le := Real.exp_bound_div_one_sub_of_interval hx_nonneg hx_lt_one
  have hden : 7 / 16 ≤ 1 - ε ^ 2 / 16 := by nlinarith
  have hden_pos : 0 < 1 - ε ^ 2 / 16 := by linarith
  have hfrac : 1 / (1 - ε ^ 2 / 16) - 1 ≤ ε ^ 2 / 4 := by
    rw [div_sub_one hden_pos.ne', sub_sub_cancel,
      div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  linarith

private lemma ofReal_one_div_four : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  norm_num

private lemma three_div_four_add_one_div_four : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- **Repaired Dyer–Frieze product estimator bound** (`thm:dyer`,
`app-theoretical-guarantees.tex:4-10`): for `ε > 0`, `B ≥ 0`, `t ≥ 16 B ℓ / ε²`, and an
independent array `S : Fin ℓ → Fin t → Ω → ℝ` of almost-surely nonnegative `L²` random variables
with common row means `μ i > 0` and row second moments `𝔼[S_{i,j}²] ≤ B (μ i)²`, the product of
row sample means `V̂ = ∏_i V_i` lies in `[(1 - ε) ∏_i μ_i, (1 + ε) ∏_i μ_i]` with probability at
least `3 / 4`. -/
theorem dyerFrieze_product_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ t : ℕ} {S : Fin ℓ → Fin t → Ω → ℝ} {μ : Fin ℓ → ℝ} {B ε : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (ht : 0 < t) (ht_bound : 16 * B * (ℓ : ℝ) / ε ^ 2 ≤ (t : ℝ))
    (hindep : iIndepFun (Function.uncurry S) P)
    (hnonneg : ∀ i j, 0 ≤ᵐ[P] S i j)
    (hmemLp : ∀ i j, MemLp (S i j) 2 P)
    (hmean : ∀ i j, ∫ ω, S i j ω ∂P = μ i)
    (hμ_pos : ∀ i, 0 < μ i)
    (hsecond : ∀ i j, ∫ ω, (S i j ω) ^ 2 ∂P ≤ B * (μ i) ^ 2) :
    let V : Fin ℓ → Ω → ℝ := fun i ω ↦ sampleMean (fun j ↦ S i j ω)
    let V_hat : Ω → ℝ := fun ω ↦ ∏ i : Fin ℓ, V i ω
    let M : ℝ := ∏ i : Fin ℓ, μ i
    (3 / 4 : ℝ≥0∞) ≤ P {ω | (1 - ε) * M ≤ V_hat ω ∧ V_hat ω ≤ (1 + ε) * M} := by
  dsimp only
  let V : Fin ℓ → Ω → ℝ := fun i ω ↦ sampleMean (fun j ↦ S i j ω)
  let V_hat : Ω → ℝ := fun ω ↦ ∏ i : Fin ℓ, V i ω
  let M : ℝ := ∏ i : Fin ℓ, μ i
  let Good : Set Ω := {ω | (1 - ε) * M ≤ V_hat ω ∧ V_hat ω ≤ (1 + ε) * M}
  have hM_pos : 0 < M := Finset.prod_pos fun i _ ↦ hμ_pos i
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
  · have huniv : Good = Set.univ := by
      ext ω
      simp only [Good, V_hat, M, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      constructor <;> linarith
    change (3 / 4 : ℝ≥0∞) ≤ P Good
    rw [huniv, measure_univ, ← three_div_four_add_one_div_four]
    exact le_self_add
  have hrow : ∀ i : Fin ℓ, 0 ≤ᵐ[P] V i ∧ MemLp (V i) 2 P ∧ ∫ ω, V i ω ∂P = μ i ∧
      ∫ ω, (V i ω) ^ 2 ∂P ≤ (1 + B / (t : ℝ)) * (μ i) ^ 2 :=
    fun i ↦ row_sampleMean_moments ht hindep hnonneg hmemLp hmean hsecond i
  have hmeas_sample : Measurable (sampleMean : (Fin t → ℝ) → ℝ) := by
    have heq : (sampleMean : (Fin t → ℝ) → ℝ) =
        fun x ↦ (t : ℝ)⁻¹ * ∑ j : Fin t, x j := by
      ext x; simp [sampleMean_apply, div_eq_inv_mul]
    rw [heq]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  have hprod1 := block_prod_integrable_and_integral hindep
    (fun i j ↦ (hmemLp i j).aemeasurable) (fun _ ↦ hmeas_sample)
    (fun i ↦ (hrow i).2.1.integrable one_le_two)
  have hV_hat_int : Integrable V_hat P := hprod1.1
  have hV_hat_mean : ∫ ω, V_hat ω ∂P = M := by
    rw [hprod1.2]
    exact Finset.prod_congr rfl fun i _ ↦ (hrow i).2.2.1
  have hV_hat_nonneg : 0 ≤ᵐ[P] V_hat := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin ℓ, 0 ≤ V i ω := ae_all_iff.mpr fun i ↦ (hrow i).1
    filter_upwards [hall] with ω hω
    exact Finset.prod_nonneg fun i _ ↦ hω i
  have hGood_null : NullMeasurableSet Good P := by
    have h1 : NullMeasurableSet {ω | (1 - ε) * M ≤ V_hat ω} P :=
      hV_hat_int.aemeasurable.nullMeasurable measurableSet_Ici
    have h2 : NullMeasurableSet {ω | V_hat ω ≤ (1 + ε) * M} P :=
      hV_hat_int.aemeasurable.nullMeasurable measurableSet_Iic
    exact h1.inter h2
  suffices hbad : P Goodᶜ ≤ 1 / 4 by
    have hsum := measure_add_measure_compl₀ hGood_null
    rw [measure_univ] at hsum
    have hle : (3 / 4 : ℝ≥0∞) + 1 / 4 ≤ P Good + 1 / 4 := by
      calc (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := three_div_four_add_one_div_four
        _ = P Good + P Goodᶜ := hsum.symm
        _ ≤ P Good + 1 / 4 := add_le_add_right hbad _
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp hle
  by_cases hε3 : 3 ≤ ε
  · have hsub : Goodᶜ ⊆ {ω | ¬ (0 ≤ V_hat ω)} ∪ {ω | (1 + ε) * M ≤ V_hat ω} := by
      intro ω hω
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
      rcases hω with hlt | hgt
      · left
        simp only [Set.mem_ofPred_eq, not_le]
        have h1m : (1 - ε) * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hM_pos.le
        linarith
      · right
        exact hgt.le
    have hnull0 : P {ω | ¬ (0 ≤ V_hat ω)} = 0 := ae_iff.mp hV_hat_nonneg
    have hle_tail : P Goodᶜ ≤ P {ω | (1 + ε) * M ≤ V_hat ω} := by
      calc P Goodᶜ ≤ P ({ω | ¬ (0 ≤ V_hat ω)} ∪ {ω | (1 + ε) * M ≤ V_hat ω}) := measure_mono hsub
        _ ≤ P {ω | ¬ (0 ≤ V_hat ω)} + P {ω | (1 + ε) * M ≤ V_hat ω} := measure_union_le _ _
        _ = P {ω | (1 + ε) * M ≤ V_hat ω} := by rw [hnull0, zero_add]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hV_hat_nonneg hV_hat_int ((1 + ε) * M)
    rw [hV_hat_mean] at hmarkov
    have h4M : 4 * M ≤ (1 + ε) * M := by nlinarith
    have hreal_le : P.real {ω | (1 + ε) * M ≤ V_hat ω} ≤ 1 / 4 := by
      have h1 : (4 * P.real {ω | (1 + ε) * M ≤ V_hat ω}) * M ≤ 1 * M := by
        calc (4 * P.real {ω | (1 + ε) * M ≤ V_hat ω}) * M
            = 4 * M * P.real {ω | (1 + ε) * M ≤ V_hat ω} := by ring
          _ ≤ (1 + ε) * M * P.real {ω | (1 + ε) * M ≤ V_hat ω} :=
              mul_le_mul_of_nonneg_right h4M ENNReal.toReal_nonneg
          _ ≤ M := hmarkov
          _ = 1 * M := (one_mul M).symm
      have h2 := le_of_mul_le_mul_right h1 hM_pos
      linarith
    have hmeas_le : P {ω | (1 + ε) * M ≤ V_hat ω} ≤ 1 / 4 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← ofReal_one_div_four]
      exact ENNReal.ofReal_le_ofReal hreal_le
    exact hle_tail.trans hmeas_le
  · push Not at hε3
    have hprod2 := block_prod_integrable_and_integral hindep
      (fun i j ↦ (hmemLp i j).aemeasurable) (fun _ ↦ hmeas_sample.pow_const 2)
      (fun i ↦ (hrow i).2.1.integrable_sq)
    have hV_hat_sq_eq : (fun ω ↦ (V_hat ω) ^ 2) = fun ω ↦ ∏ i : Fin ℓ, (V i ω) ^ 2 := by
      ext ω; exact (Finset.prod_pow Finset.univ 2 (fun i ↦ V i ω)).symm
    have hV_hat_sq_int : Integrable (fun ω ↦ (V_hat ω) ^ 2) P := hV_hat_sq_eq ▸ hprod2.1
    have hV_hat_memLp : MemLp V_hat 2 P :=
      (memLp_two_iff_integrable_sq hV_hat_int.aestronglyMeasurable).mpr hV_hat_sq_int
    have hV_hat_sq_mean : ∫ ω, (V_hat ω) ^ 2 ∂P = ∏ i : Fin ℓ, ∫ ω, (V i ω) ^ 2 ∂P := by
      rw [hV_hat_sq_eq]; exact hprod2.2
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hprod_le : ∏ i : Fin ℓ, ∫ ω, (V i ω) ^ 2 ∂P ≤ (1 + B / (t : ℝ)) ^ ℓ * M ^ 2 := by
      calc ∏ i : Fin ℓ, ∫ ω, (V i ω) ^ 2 ∂P
          ≤ ∏ i : Fin ℓ, ((1 + B / (t : ℝ)) * (μ i) ^ 2) := by
            gcongr with i
            exact (hrow i).2.2.2
        _ = (∏ _ : Fin ℓ, (1 + B / (t : ℝ))) * ∏ i : Fin ℓ, (μ i) ^ 2 :=
            Finset.prod_mul_distrib
        _ = (1 + B / (t : ℝ)) ^ ℓ * M ^ 2 := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← Finset.prod_pow Finset.univ 2 μ]
    have h1B_nonneg : 0 ≤ 1 + B / (t : ℝ) := by positivity
    have hexp_bound : (1 + B / (t : ℝ)) ^ ℓ ≤ Real.exp (ε ^ 2 / 16) := by
      calc (1 + B / (t : ℝ)) ^ ℓ
          ≤ (Real.exp (B / (t : ℝ))) ^ ℓ :=
            pow_le_pow_left₀ h1B_nonneg ((add_comm 1 _).le.trans (Real.add_one_le_exp _)) ℓ
        _ = Real.exp ((ℓ : ℝ) * (B / (t : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (ε ^ 2 / 16) := by
            refine Real.exp_le_exp.mpr ?_
            rw [show (ℓ : ℝ) * (B / (t : ℝ)) = (B * (ℓ : ℝ)) / (t : ℝ) by ring,
              div_le_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 16)]
            have h16 : 16 * B * (ℓ : ℝ) ≤ (t : ℝ) * ε ^ 2 :=
              (div_le_iff₀ (sq_pos_of_pos hε)).mp ht_bound
            nlinarith
    have hvar_V_hat : Var[V_hat; P] ≤ (ε ^ 2 / 4) * M ^ 2 := by
      have hv := variance_eq_sub hV_hat_memLp
      have hsq : ∫ ω, (V_hat ^ 2) ω ∂P = ∫ ω, (V_hat ω) ^ 2 ∂P := rfl
      rw [hsq, hV_hat_mean, hV_hat_sq_mean] at hv
      have hM_sq : 0 ≤ M ^ 2 := sq_nonneg M
      have h1 : (1 + B / (t : ℝ)) ^ ℓ * M ^ 2 - M ^ 2 ≤ (Real.exp (ε ^ 2 / 16) - 1) * M ^ 2 := by
        nlinarith [hexp_bound]
      have h2 : (Real.exp (ε ^ 2 / 16) - 1) * M ^ 2 ≤ (ε ^ 2 / 4) * M ^ 2 :=
        mul_le_mul_of_nonneg_right (exp_eps_sq_sub_one_le hε hε3) hM_sq
      linarith
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hV_hat_memLp
      (c := ε * M) (mul_pos hε hM_pos)
    rw [hV_hat_mean] at hcheb
    have hsub : Goodᶜ ⊆ {ω | ε * M ≤ |V_hat ω - M|} := by
      intro ω hω
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hω
      simp only [Set.mem_ofPred_eq, le_abs]
      rcases hω with hlt | hgt
      · right; linarith
      · left; linarith
    have hdiv_le : Var[V_hat; P] / (ε * M) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (mul_pos hε hM_pos)) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hvar_V_hat]
    calc P Goodᶜ ≤ P {ω | ε * M ≤ |V_hat ω - M|} := measure_mono hsub
      _ ≤ ENNReal.ofReal (Var[V_hat; P] / (ε * M) ^ 2) := hcheb
      _ ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal hdiv_le
      _ = 1 / 4 := ofReal_one_div_four

/-- Real-valued probability corollary of `dyerFrieze_product_bound` (`thm:dyer`). -/
theorem dyerFrieze_product_bound_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℓ t : ℕ} {S : Fin ℓ → Fin t → Ω → ℝ} {μ : Fin ℓ → ℝ} {B ε : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) (ht : 0 < t) (ht_bound : 16 * B * (ℓ : ℝ) / ε ^ 2 ≤ (t : ℝ))
    (hindep : iIndepFun (Function.uncurry S) P)
    (hnonneg : ∀ i j, 0 ≤ᵐ[P] S i j)
    (hmemLp : ∀ i j, MemLp (S i j) 2 P)
    (hmean : ∀ i j, ∫ ω, S i j ω ∂P = μ i)
    (hμ_pos : ∀ i, 0 < μ i)
    (hsecond : ∀ i j, ∫ ω, (S i j ω) ^ 2 ∂P ≤ B * (μ i) ^ 2) :
    let V : Fin ℓ → Ω → ℝ := fun i ω ↦ sampleMean (fun j ↦ S i j ω)
    let V_hat : Ω → ℝ := fun ω ↦ ∏ i : Fin ℓ, V i ω
    let M : ℝ := ∏ i : Fin ℓ, μ i
    (3 / 4 : ℝ) ≤ (P {ω | (1 - ε) * M ≤ V_hat ω ∧ V_hat ω ≤ (1 + ε) * M}).toReal := by
  dsimp only
  have h := dyerFrieze_product_bound hε hB ht ht_bound hindep hnonneg hmemLp hmean hμ_pos hsecond
  have h34 : ((3 / 4 : ℝ≥0∞)).toReal = 3 / 4 := by
    rw [ENNReal.toReal_div]; norm_num
  rw [← h34]
  exact ENNReal.toReal_mono (measure_ne_top P _) h

end DyerFrieze

/-! ### 2. Annealed estimator guarantee (`cor:dyer`) and weight enumerator bound -/

section AnnealedGuarantee

/-- **Annealed estimator concentration** (`cor:dyer`, `app-theoretical-guarantees.tex:12-22`) on
any probability space `(Ω, P)` carrying jointly independent Gibbs samples `Z_{i,j} ~ p_{β_i}`:
for a linear code `C` of length `n > 0` and energy `0 ≤ E(c) ≤ n`, taking
`t ≥ 16 e² ℓ / ε²` samples per cooling step ensures that `Ẑ_{β_ℓ}` lies within
`[(1 - ε) Z_{β_ℓ}, (1 + ε) Z_{β_ℓ}]` with probability at least `3 / 4`. -/
theorem annealedEstimator_prob_guarantee {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (C : LinearCode (ZMod 2) ι)
    [MeasurableSpace ↥C] [MeasurableSingletonClass ↥C] {E : (ι → ZMod 2) → ℝ}
    (hE : ∀ c ∈ C, 0 ≤ E c ∧ E c ≤ (Fintype.card ι : ℝ))
    (hn : 0 < Fintype.card ι) {ℓ t : ℕ} {ε : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (ht_bound : 16 * Real.exp 2 * (ℓ : ℝ) / ε ^ 2 ≤ (t : ℝ))
    {Z : Fin ℓ → Fin t → Ω → ↥C}
    (hindep : iIndepFun (Function.uncurry Z) P)
    (hmeas : ∀ i j, AEMeasurable (Z i j) P)
    (hlaw : ∀ i j,
      Measure.map (Z i j) P = (gibbsCodePMF C E (linearCooling (Fintype.card ι) i.1)).toMeasure) :
    let n : ℕ := Fintype.card ι
    let X : Fin ℓ → Fin t → Ω → ℝ := fun i j ω ↦ Real.exp (-E (Z i j ω).1 / (n : ℝ))
    let Z_star : ℝ := gibbsPartition C E (linearCooling n ℓ)
    (3 / 4 : ℝ≥0∞) ≤ P {ω | (1 - ε) * Z_star ≤ annealedEstimator C ℓ t (fun i j ↦ X i j ω) ∧
      annealedEstimator C ℓ t (fun i j ↦ X i j ω) ≤ (1 + ε) * Z_star} := by
  dsimp only
  set n : ℕ := Fintype.card ι
  let X : Fin ℓ → Fin t → Ω → ℝ := fun i j ω ↦ Real.exp (-E (Z i j ω).1 / (n : ℝ))
  let r : Fin ℓ → ℝ := fun i ↦
    gibbsPartition C E (linearCooling n (i.1 + 1)) / gibbsPartition C E (linearCooling n i.1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmeas_step : Measurable (fun z : ↥C ↦ Real.exp (-E z.1 / (n : ℝ))) :=
    measurable_of_finite _
  have hindepX : iIndepFun (Function.uncurry X) P :=
    hindep.comp (fun _ z ↦ Real.exp (-E z.1 / (n : ℝ))) fun _ ↦ hmeas_step
  have hX_bounds : ∀ i j ω, Real.exp (-1) ≤ X i j ω ∧ X i j ω ≤ 1 := by
    intro i j ω
    have hc := hE (Z i j ω).1 (Z i j ω).2
    have h1 : -1 ≤ -E (Z i j ω).1 / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]; linarith [hc.2]
    have h2 : -E (Z i j ω).1 / (n : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hc.1]) hn_pos.le
    exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_one_iff.mpr h2⟩
  have hmemLp : ∀ i j, MemLp (X i j) 2 P := by
    intro i j
    have hsm : AEStronglyMeasurable (X i j) P :=
      (hmeas_step.comp_aemeasurable (hmeas i j)).aestronglyMeasurable
    exact memLp_of_bounded (Eventually.of_forall fun ω ↦
      ⟨(Real.exp_pos _).le, (hX_bounds i j ω).2⟩) hsm 2
  have hmean : ∀ i j, ∫ ω, X i j ω ∂P = r i := by
    intro i j
    have heval : ∫ ω, X i j ω ∂P =
        ∫ c : ↥C, Real.exp (-E c.1 / (n : ℝ)) ∂(Measure.map (Z i j) P) :=
      (integral_map (hmeas i j) hmeas_step.aestronglyMeasurable).symm
    rw [heval, hlaw i j]
    have hexp_eq : (fun c : ↥C ↦ Real.exp (-E c.1 / (n : ℝ))) =
        fun c : ↥C ↦ Real.exp ((linearCooling n i.1 - linearCooling n (i.1 + 1)) * E c.1) := by
      ext c
      congr 1
      have hsub := linearCooling_succ_sub n i.1
      have hsub' : linearCooling n i.1 - linearCooling n (i.1 + 1) = -(n : ℝ)⁻¹ := by linarith
      rw [hsub', div_eq_mul_inv]
      ring
    rw [hexp_eq]
    exact (gibbsPartition_ratio_eq_expectation C E (linearCooling n i.1)
      (linearCooling n (i.1 + 1))).symm
  have hr_pos : ∀ i, 0 < r i := fun i ↦
    div_pos (gibbsPartition_pos _ _ _) (gibbsPartition_pos _ _ _)
  have hsecond : ∀ i j, ∫ ω, (X i j ω) ^ 2 ∂P ≤ Real.exp 2 * (r i) ^ 2 := by
    intro i j
    have h_int_ge : Real.exp (-1) ≤ r i := by
      rw [← hmean i j]
      calc Real.exp (-1) = ∫ _ : Ω, Real.exp (-1) ∂P := by simp [probReal_univ]
        _ ≤ ∫ ω, X i j ω ∂P :=
            integral_mono (integrable_const _) ((hmemLp i j).integrable one_le_two)
              fun ω ↦ (hX_bounds i j ω).1
    have h_sq_le : ∫ ω, (X i j ω) ^ 2 ∂P ≤ 1 := by
      calc ∫ ω, (X i j ω) ^ 2 ∂P
          ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono (hmemLp i j).integrable_sq (integrable_const 1) fun ω ↦ by
              nlinarith [(hX_bounds i j ω).1, (hX_bounds i j ω).2, Real.exp_pos (-1)]
        _ = 1 := by simp [probReal_univ]
    have hexp_prod : Real.exp 2 * (Real.exp (-1)) ^ 2 = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      norm_num
    have hr_sq : (Real.exp (-1)) ^ 2 ≤ (r i) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h_int_ge 2
    calc ∫ ω, (X i j ω) ^ 2 ∂P ≤ 1 := h_sq_le
      _ = Real.exp 2 * (Real.exp (-1)) ^ 2 := hexp_prod.symm
      _ ≤ Real.exp 2 * (r i) ^ 2 := mul_le_mul_of_nonneg_left hr_sq (Real.exp_pos _).le
  have hdf := dyerFrieze_product_bound hε (Real.exp_pos 2).le ht ht_bound hindepX
    (fun i j ↦ Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hmemLp hmean hr_pos hsecond
  have hM_eq : (Nat.card ↥C : ℝ) * (∏ i : Fin ℓ, r i) = gibbsPartition C E (linearCooling n ℓ) := by
    rw [← gibbsPartition_zero_eq_card C E, ← linearCooling_zero n]
    exact (gibbsPartition_telescoping C E (linearCooling n) ℓ).symm
  have hC_nonneg : (0 : ℝ) ≤ (Nat.card ↥C : ℝ) := Nat.cast_nonneg _
  refine hdf.trans (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq, annealedEstimator_def] at hω ⊢
  rw [← hM_eq]
  constructor
  · calc (1 - ε) * ((Nat.card ↥C : ℝ) * ∏ i : Fin ℓ, r i)
        = (Nat.card ↥C : ℝ) * ((1 - ε) * ∏ i : Fin ℓ, r i) := by ring
      _ ≤ (Nat.card ↥C : ℝ) * ∏ i : Fin ℓ, sampleMean (fun j ↦ X i j ω) :=
        mul_le_mul_of_nonneg_left hω.1 hC_nonneg
  · calc (Nat.card ↥C : ℝ) * ∏ i : Fin ℓ, sampleMean (fun j ↦ X i j ω)
        ≤ (Nat.card ↥C : ℝ) * ((1 + ε) * ∏ i : Fin ℓ, r i) :=
          mul_le_mul_of_nonneg_left hω.2 hC_nonneg
      _ = (1 + ε) * ((Nat.card ↥C : ℝ) * ∏ i : Fin ℓ, r i) := by ring

/-- **Annealed estimator concentration** (`cor:dyer`, `app-theoretical-guarantees.tex:12-22`) on
the canonical product probability space `Measure.pi (fun p ↦ (gibbsCodePMF C E (linearCooling n
p.1.1)).toMeasure)` (`canonicalAnnealedMeasure` in `GibbsAndCooling`). -/
theorem annealedEstimator_guarantee {ι : Type*} [Fintype ι] (C : LinearCode (ZMod 2) ι)
    [MeasurableSpace ↥C] [MeasurableSingletonClass ↥C] {E : (ι → ZMod 2) → ℝ}
    (hE : ∀ c ∈ C, 0 ≤ E c ∧ E c ≤ (Fintype.card ι : ℝ))
    (hn : 0 < Fintype.card ι) {ℓ t : ℕ} {ε : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (ht_bound : 16 * Real.exp 2 * (ℓ : ℝ) / ε ^ 2 ≤ (t : ℝ)) :
    let n : ℕ := Fintype.card ι
    let P := Measure.pi fun p : Fin ℓ × Fin t ↦ (gibbsCodePMF C E (linearCooling n p.1.1)).toMeasure
    let X : Fin ℓ → Fin t → ((Fin ℓ × Fin t) → ↥C) → ℝ :=
      fun i j ω ↦ Real.exp (-E (ω (i, j)).1 / (n : ℝ))
    let Z_star : ℝ := gibbsPartition C E (linearCooling n ℓ)
    (3 / 4 : ℝ≥0∞) ≤ P {ω | (1 - ε) * Z_star ≤ annealedEstimator C ℓ t (fun i j ↦ X i j ω) ∧
      annealedEstimator C ℓ t (fun i j ↦ X i j ω) ≤ (1 + ε) * Z_star} := by
  dsimp only
  set n : ℕ := Fintype.card ι
  let μ_meas : Fin ℓ × Fin t → Measure ↥C :=
    fun p ↦ (gibbsCodePMF C E (linearCooling n p.1.1)).toMeasure
  let P : Measure ((Fin ℓ × Fin t) → ↥C) := Measure.pi μ_meas
  have hindep : iIndepFun (Function.uncurry fun (i : Fin ℓ) (j : Fin t) (ω : Fin ℓ × Fin t → ↥C) ↦
      ω (i, j)) P :=
    iIndepFun_pi (X := fun _ (c : ↥C) ↦ c) fun _ ↦ measurable_id.aemeasurable
  have hmeas : ∀ i j, AEMeasurable (fun ω : Fin ℓ × Fin t → ↥C ↦ ω (i, j)) P :=
    fun i j ↦ (measurable_pi_apply (i, j)).aemeasurable
  have hlaw : ∀ i j, Measure.map (fun ω : Fin ℓ × Fin t → ↥C ↦ ω (i, j)) P = μ_meas (i, j) :=
    fun i j ↦ (measurePreserving_eval μ_meas (i, j)).map_eq
  exact annealedEstimator_prob_guarantee C hE hn hε ht ht_bound hindep hmeas hlaw

/-- Combined relative-error weight enumerator guarantee (`app-theoretical-guarantees.tex:27-29`):
when `0 < A(ω)` and `n = Fintype.card ι > 0`, there exists `0 ≤ δ ≤ 2^n exp(-ℓ / n)` such
that `Ẑ_{β_ℓ}` approximates `(1 + δ) A(ω)` within relative error `ε` with probability at
least `3 / 4`. -/
theorem annealedEstimator_weightEnum_guarantee {ι : Type*} [Fintype ι]
    (C : LinearCode (ZMod 2) ι) [MeasurableSpace ↥C] [MeasurableSingletonClass ↥C]
    {ω : ℕ} (hω : ω ≤ Fintype.card ι) (hpos : 0 < weightEnum C ω)
    (hn : 0 < Fintype.card ι) {ℓ t : ℕ} {ε : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (ht_bound : 16 * Real.exp 2 * (ℓ : ℝ) / ε ^ 2 ≤ (t : ℝ)) :
    let n : ℕ := Fintype.card ι
    let P := Measure.pi fun p : Fin ℓ × Fin t ↦
      (gibbsCodePMF C (weightEnergy ω) (linearCooling n p.1.1)).toMeasure
    let X : Fin ℓ → Fin t → ((Fin ℓ × Fin t) → ↥C) → ℝ :=
      fun i j z ↦ Real.exp (-weightEnergy ω (z (i, j)).1 / (n : ℝ))
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ (2 ^ n : ℝ) * Real.exp (-(ℓ : ℝ) / (n : ℝ)) ∧
      (3 / 4 : ℝ≥0∞) ≤ P {z |
        (1 - ε) * (1 + δ) * (weightEnum C ω : ℝ) ≤ annealedEstimator C ℓ t (fun i j ↦ X i j z) ∧
        annealedEstimator C ℓ t (fun i j ↦ X i j z) ≤
          (1 + ε) * (1 + δ) * (weightEnum C ω : ℝ)} := by
  dsimp only
  set n : ℕ := Fintype.card ι
  have hβ_nonneg : 0 ≤ linearCooling n ℓ :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨δ, hδ0, hδ_ub, hZ_eq⟩ := exists_relError_gibbsPartition (C := C) hpos hβ_nonneg
  have hlin_neg : -linearCooling n ℓ = -(ℓ : ℝ) / (n : ℝ) :=
    (neg_div (n : ℝ) (ℓ : ℝ)).symm
  rw [hlin_neg] at hδ_ub
  refine ⟨δ, hδ0, hδ_ub, ?_⟩
  have hguar := annealedEstimator_guarantee C
    (fun c _ ↦ ⟨weightEnergy_nonneg ω c, weightEnergy_le_card hω c⟩) hn hε ht ht_bound
  dsimp only at hguar
  rw [hZ_eq] at hguar
  refine hguar.trans (measure_mono fun z hz ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  constructor <;> linarith [hz.1, hz.2]

end AnnealedGuarantee

/-! ### 3. Median-of-means amplification (`app-theoretical-guarantees.tex:23-25`) -/

section MedianOfMeans

/-- Deterministic order-statistic bound: if `ProbabilityTheory.centralSampleMedian f` of `2 * T + 1`
samples lies outside `[a, b]`, then at least `T + 1` samples lie outside `[a, b]`. -/
theorem card_bad_ge_of_centralSampleMedian_not_mem_Icc {T : ℕ} {f : Fin (2 * T + 1) → ℝ}
    {a b : ℝ} (hmed_out : centralSampleMedian f < a ∨ b < centralSampleMedian f) :
    T + 1 ≤ #{k : Fin (2 * T + 1) | f k < a ∨ b < f k} := by
  classical
  rw [centralSampleMedian_two_mul_add_one T f] at hmed_out
  rcases hmed_out with hlt | hgt
  · have hcnt : T < #{k : Fin (2 * T + 1) | f k < a} :=
      (TauCeti.orderStatistic_lt_iff ⟨T, by omega⟩ f a).mp hlt
    exact (Nat.succ_le_of_lt hcnt).trans (Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact Or.inl hk)
  · have hneg : centralSampleMedian (-f) < -b := by
      rw [centralSampleMedian_neg, neg_lt_neg_iff, centralSampleMedian_two_mul_add_one T f]
      exact hgt
    rw [centralSampleMedian_two_mul_add_one T (-f)] at hneg
    have hcnt : T < #{k : Fin (2 * T + 1) | (-f) k < -b} :=
      (TauCeti.orderStatistic_lt_iff ⟨T, by omega⟩ (-f) (-b)).mp hneg
    exact (Nat.succ_le_of_lt hcnt).trans (Finset.card_le_card fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply, neg_lt_neg_iff] at hk ⊢
      exact Or.inr hk)

/-- **Median-of-means amplification** (`app-theoretical-guarantees.tex:23-25`): if `2 * T + 1`
independent estimators each fall in `[a, b]` with probability at least `3 / 4`, then their
central sample median (`ProbabilityTheory.centralSampleMedian`) fails to lie in `[a, b]` with
probability at most `(√3 / 2)^{2 T + 1}`. -/
theorem medianOfMeans_amplification {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (T : ℕ) {Z : Fin (2 * T + 1) → Ω → ℝ} {a b : ℝ}
    (hindep : iIndepFun Z P) (hmeas : ∀ k, AEMeasurable (Z k) P)
    (hprob : ∀ k, (3 / 4 : ℝ≥0∞) ≤ P {ω | a ≤ Z k ω ∧ Z k ω ≤ b}) :
    P {ω | centralSampleMedian (fun k ↦ Z k ω) < a ∨ b < centralSampleMedian (fun k ↦ Z k ω)} ≤
      ENNReal.ofReal ((Real.sqrt 3 / 2) ^ (2 * T + 1)) := by
  classical
  let g : ℝ → ℝ := fun x ↦ if x < a ∨ b < x then 3 else 1
  have hg_meas : Measurable g :=
    Measurable.ite ((measurableSet_lt measurable_id measurable_const).union
      (measurableSet_lt measurable_const measurable_id)) measurable_const measurable_const
  let W : Fin (2 * T + 1) → Ω → ℝ := fun k ω ↦ g (Z k ω)
  have hW_int : ∀ k, Integrable (W k) P := fun k ↦
    Integrable.of_bound ((hg_meas.comp_aemeasurable (hmeas k)).aestronglyMeasurable) 3
      (Eventually.of_forall fun ω ↦ by
        dsimp [W, g]; split_ifs <;> norm_num)
  have hW_mean : ∀ k, ∫ ω, W k ω ∂P ≤ 3 / 2 := by
    intro k
    let Z' : Ω → ℝ := (hmeas k).mk (Z k)
    have hZ'_meas : Measurable Z' := (hmeas k).measurable_mk
    have hZ'_ae : Z k =ᵐ[P] Z' := (hmeas k).ae_eq_mk
    let Bk : Set Ω := {ω | Z k ω < a ∨ b < Z k ω}
    let Bk' : Set Ω := {ω | Z' ω < a ∨ b < Z' ω}
    let Gk : Set Ω := {ω | a ≤ Z k ω ∧ Z k ω ≤ b}
    have hGk_null : NullMeasurableSet Gk P :=
      ((hmeas k).nullMeasurable measurableSet_Ici).inter
        ((hmeas k).nullMeasurable measurableSet_Iic)
    have hBk_compl : Bk = Gkᶜ := by
      ext ω
      simp only [Bk, Gk, Set.mem_ofPred_eq, Set.mem_compl_iff, not_and_or, not_le]
    have hBk_le : P Bk ≤ 1 / 4 := by
      have hsum := measure_add_measure_compl₀ hGk_null
      rw [← hBk_compl, measure_univ] at hsum
      have hle : (3 / 4 : ℝ≥0∞) + P Bk ≤ 3 / 4 + 1 / 4 := by
        calc (3 / 4 : ℝ≥0∞) + P Bk ≤ P Gk + P Bk := add_le_add_left (hprob k) _
          _ = 1 := hsum
          _ = 3 / 4 + 1 / 4 := three_div_four_add_one_div_four.symm
      exact (ENNReal.add_le_add_iff_left
        (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp hle
    have hBk'_eq : P Bk' = P Bk := measure_congr (by
      filter_upwards [hZ'_ae] with ω hω
      simp [Bk, Bk', hω])
    have hBk'_meas : MeasurableSet Bk' :=
      (hZ'_meas measurableSet_Iio).union (hZ'_meas measurableSet_Ioi)
    have hW_ae : W k =ᵐ[P] fun ω ↦ 1 + 2 * Bk'.indicator (1 : Ω → ℝ) ω := by
      filter_upwards [hZ'_ae] with ω hω
      by_cases hmem : ω ∈ Bk'
      · have hcond : Z k ω < a ∨ b < Z k ω := by
          simp only [Bk', Set.mem_ofPred_eq] at hmem; rwa [hω]
        simp [W, g, hcond, Set.indicator_of_mem hmem]
        norm_num
      · have hcond : ¬ (Z k ω < a ∨ b < Z k ω) := by
          simp only [Bk', Set.mem_ofPred_eq] at hmem; rwa [hω]
        simp [W, g, hcond, Set.indicator_of_notMem hmem]
    rw [integral_congr_ae hW_ae, integral_add (integrable_const 1)
      (((integrable_const 1).indicator hBk'_meas).const_mul 2), integral_const,
      integral_const_mul, integral_indicator_one hBk'_meas]
    simp only [probReal_univ, smul_eq_mul, mul_one]
    have hreal_Bk' : P.real Bk' ≤ 1 / 4 := by
      rw [Measure.real, hBk'_eq]
      calc (P Bk).toReal ≤ (ENNReal.ofReal (1 / 4)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (by rwa [ofReal_one_div_four])
        _ = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)
    linarith
  let F : Ω → ℝ := fun ω ↦ ∏ k : Fin (2 * T + 1), W k ω
  have hW_bounds : ∀ k ω, 0 ≤ W k ω ∧ W k ω ≤ 3 := fun k ω ↦ by
    dsimp [W, g]; split_ifs <;> norm_num
  have hF_nonneg : 0 ≤ᵐ[P] F := Eventually.of_forall fun ω ↦
    Finset.prod_nonneg fun k _ ↦ (hW_bounds k ω).1
  have hF_int : Integrable F P := Integrable.of_bound
    (Finset.aestronglyMeasurable_fun_prod Finset.univ fun k _ ↦ (hW_int k).aestronglyMeasurable)
    ((3 : ℝ) ^ (2 * T + 1)) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ ↦ (hW_bounds k ω).1)]
      calc ∏ k : Fin (2 * T + 1), W k ω
          ≤ ∏ _ : Fin (2 * T + 1), (3 : ℝ) := by
            gcongr with k
            exact (hW_bounds k ω).2
        _ = (3 : ℝ) ^ (2 * T + 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hF_mean : ∫ ω, F ω ∂P ≤ (3 / 2 : ℝ) ^ (2 * T + 1) := by
    have hprod_eq := hindep.integral_fun_prod_comp hmeas fun _ ↦ hg_meas.aestronglyMeasurable
    change ∫ ω, F ω ∂P = ∏ k : Fin (2 * T + 1), ∫ ω, W k ω ∂P at hprod_eq
    rw [hprod_eq]
    calc ∏ k : Fin (2 * T + 1), ∫ ω, W k ω ∂P
        ≤ ∏ _ : Fin (2 * T + 1), (3 / 2 : ℝ) := by
          gcongr with k
          exact hW_mean k
      _ = (3 / 2 : ℝ) ^ (2 * T + 1) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let E : Set Ω :=
    {ω | centralSampleMedian (fun k ↦ Z k ω) < a ∨ b < centralSampleMedian (fun k ↦ Z k ω)}
  have hE_sub : E ⊆ {ω | (3 : ℝ) ^ (T + 1) ≤ F ω} := by
    intro ω hω
    have hcard := card_bad_ge_of_centralSampleMedian_not_mem_Icc hω
    have hF_eq : F ω = (3 : ℝ) ^ #{k : Fin (2 * T + 1) | Z k ω < a ∨ b < Z k ω} := by
      simp [F, W, g, Finset.prod_ite]
    simp only [Set.mem_ofPred_eq, hF_eq]
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hF_nonneg hF_int ((3 : ℝ) ^ (T + 1))
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (T + 1) := by positivity
  have hreal_tail : P.real {ω | (3 : ℝ) ^ (T + 1) ≤ F ω} ≤ (Real.sqrt 3 / 2) ^ (2 * T + 1) := by
    have h1 : P.real {ω | (3 : ℝ) ^ (T + 1) ≤ F ω} ≤
        (3 / 2 : ℝ) ^ (2 * T + 1) / (3 : ℝ) ^ (T + 1) := by
      rw [le_div_iff₀ h3pow_pos, mul_comm]
      exact hmarkov.trans hF_mean
    have h2 : (3 / 2 : ℝ) ^ (2 * T + 1) / (3 : ℝ) ^ (T + 1) ≤ (Real.sqrt 3 / 2) ^ (2 * T + 1) := by
      have hsq3 : (Real.sqrt 3) ^ (2 * T + 1) = (3 : ℝ) ^ T * Real.sqrt 3 := by
        rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
      rw [div_pow, div_pow, hsq3, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := Real.one_le_sqrt.mpr (by norm_num)
      have h3_split : (3 : ℝ) ^ (2 * T + 1) = (3 : ℝ) ^ (T + 1) * (3 : ℝ) ^ T := by
        rw [← pow_add]; congr 1; omega
      have hpos_prod : (0 : ℝ) < (3 : ℝ) ^ (T + 1) * (3 : ℝ) ^ T * (2 : ℝ) ^ (2 * T + 1) := by
        positivity
      rw [h3_split]
      nlinarith
    exact h1.trans h2
  calc P E ≤ P {ω | (3 : ℝ) ^ (T + 1) ≤ F ω} := measure_mono hE_sub
    _ = ENNReal.ofReal (P.real {ω | (3 : ℝ) ^ (T + 1) ≤ F ω}) :=
        (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    _ ≤ ENNReal.ofReal ((Real.sqrt 3 / 2) ^ (2 * T + 1)) := ENNReal.ofReal_le_ofReal hreal_tail

/-- Explicit logarithmic repetition count `T(γ) = ⌈log(1 / γ) / log(4 / 3)⌉₊` achieving
`(√3 / 2)^{2 T + 1} ≤ γ` (`app-theoretical-guarantees.tex:23-25`). -/
@[expose] noncomputable def medianOfMeansRepetitions (γ : ℝ) : ℕ :=
  ⌈Real.log (1 / γ) / Real.log (4 / 3)⌉₊

/-- Quantitative `O(log γ⁻¹)` repetition bound (`app-theoretical-guarantees.tex:24`): for any
`γ > 0`, `T = medianOfMeansRepetitions γ` satisfies `(√3 / 2)^{2 T + 1} ≤ γ`. -/
theorem medianOfMeans_repetitions_bound {γ : ℝ} (hγ : 0 < γ) :
    (Real.sqrt 3 / 2) ^ (2 * medianOfMeansRepetitions γ + 1) ≤ γ := by
  set T := medianOfMeansRepetitions γ
  have hbase_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hbase_lt_one : Real.sqrt 3 / 2 < 1 := by
    have hlt : Real.sqrt 3 < 2 := by
      calc Real.sqrt 3 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    linarith
  have hsq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpow_le : (Real.sqrt 3 / 2) ^ (2 * T + 1) ≤ (3 / 4 : ℝ) ^ T := by
    rw [pow_succ, pow_mul, hsq]
    exact mul_le_of_le_one_right (by positivity) hbase_lt_one.le
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hT_ge : Real.log (1 / γ) / Real.log (4 / 3 : ℝ) ≤ (T : ℝ) := Nat.le_ceil _
  have hmul : Real.log (1 / γ) ≤ (T : ℝ) * Real.log (4 / 3 : ℝ) :=
    (div_le_iff₀ hlog43_pos).mp hT_ge
  have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
    have hinv : (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ := by norm_num
    rw [hinv, Real.log_inv]
  have hlog1γ : Real.log (1 / γ) = -Real.log γ := by
    rw [one_div, Real.log_inv]
  have hlog_pow : Real.log ((3 / 4 : ℝ) ^ T) ≤ Real.log γ := by
    rw [Real.log_pow, hlog34]
    rw [hlog1γ] at hmul
    linarith
  have h34_le : (3 / 4 : ℝ) ^ T ≤ γ :=
    (Real.log_le_log_iff (by positivity) hγ).mp hlog_pow
  exact hpow_le.trans h34_le

/-- Asymptotic logarithmic sample-repetition scaling `2 T(γ) + 1 = O(log(1 / γ))` as `γ → 0⁺`
(`app-theoretical-guarantees.tex:24`). -/
theorem medianOfMeans_repetitions_isBigO :
    (fun γ : ℝ ↦ (2 * medianOfMeansRepetitions γ + 1 : ℝ)) =O[𝓝[>] 0]
      (fun γ : ℝ ↦ Real.log (1 / γ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  let C : ℝ := 2 / Real.log (4 / 3 : ℝ) + 3 / Real.log 2
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hev : ∀ᶠ γ : ℝ in 𝓝[>] 0, γ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (1 / 2), Iio_mem_nhds (by norm_num), fun γ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  filter_upwards [hev] with γ ⟨hγ0, hγ_half⟩
  have h1γ_ge2 : (2 : ℝ) ≤ 1 / γ := by
    rw [le_div_iff₀ hγ0]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (1 / γ) :=
    Real.log_le_log (by norm_num) h1γ_ge2
  have hlog_pos : 0 < Real.log (1 / γ) := hlog2_pos.trans_le hlog_ge
  have hdiv_nonneg : 0 ≤ Real.log (1 / γ) / Real.log (4 / 3 : ℝ) :=
    div_nonneg hlog_pos.le hlog43_pos.le
  have hceil_lt : (medianOfMeansRepetitions γ : ℝ) ≤
      Real.log (1 / γ) / Real.log (4 / 3 : ℝ) + 1 :=
    (Nat.ceil_lt_add_one hdiv_nonneg).le
  have h3_le : (3 : ℝ) ≤ (3 / Real.log 2) * Real.log (1 / γ) := by
    calc (3 : ℝ) = (3 / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ (3 / Real.log 2) * Real.log (1 / γ) :=
        mul_le_mul_of_nonneg_left hlog_ge (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlog_pos.le]
  calc (2 * (medianOfMeansRepetitions γ : ℝ) + 1)
      ≤ 2 * (Real.log (1 / γ) / Real.log (4 / 3 : ℝ) + 1) + 1 := by linarith
    _ = (2 / Real.log (4 / 3 : ℝ)) * Real.log (1 / γ) + 3 := by ring
    _ ≤ (2 / Real.log (4 / 3 : ℝ)) * Real.log (1 / γ) +
          (3 / Real.log 2) * Real.log (1 / γ) := by linarith
    _ = C * Real.log (1 / γ) := by dsimp [C]; ring

/-- For any target failure tolerance `γ > 0`, there exists a repetition parameter `T` bounded by
`⌈log(1 / γ) / log(4 / 3)⌉₊` such that `(√3 / 2)^{2 T + 1} ≤ γ`
(`app-theoretical-guarantees.tex:24`). -/
theorem exists_medianOfMeans_repetitions {γ : ℝ} (hγ : 0 < γ) :
    ∃ T : ℕ, T ≤ ⌈Real.log (1 / γ) / Real.log (4 / 3)⌉₊ ∧
      (Real.sqrt 3 / 2) ^ (2 * T + 1) ≤ γ :=
  ⟨medianOfMeansRepetitions γ, le_rfl, medianOfMeans_repetitions_bound hγ⟩

end MedianOfMeans

/-! ### 4. Polynomial vs. exponential complexity bounds (`mainresults.tex:16`,
`app-theoretical-guarantees.tex:26-32`) -/

section ComplexityBounds

/-- **Polynomial sample complexity** (`app-theoretical-guarantees.tex:30`): for fixed `ε > 0`
and `c > 0`, setting `ℓ(n) = c n³` and `t(n) = 16 e² ℓ(n) / ε²` yields total sample count
`t(n) ℓ(n) = Θ(n⁶)`. -/
theorem totalSamples_isTheta_pow_six {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    let ℓ : ℕ → ℝ := fun n ↦ c * (n : ℝ) ^ 3
    let t : ℕ → ℝ := fun n ↦ 16 * Real.exp 2 * ℓ n / ε ^ 2
    (fun n : ℕ ↦ t n * ℓ n) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 6) := by
  dsimp only
  have hK : 16 * Real.exp 2 * c ^ 2 / ε ^ 2 ≠ 0 := by positivity
  have heq : (fun n : ℕ ↦ (16 * Real.exp 2 * (c * (n : ℝ) ^ 3) / ε ^ 2) * (c * (n : ℝ) ^ 3)) =
      fun n : ℕ ↦ (16 * Real.exp 2 * c ^ 2 / ε ^ 2) * (n : ℝ) ^ 6 := by
    ext n; ring
  rw [heq]
  exact (isTheta_const_mul_left hK).mpr isTheta_rfl

/-- **Super-polynomial relative bias decay** (`app-theoretical-guarantees.tex:26`): for any
`c' > 0`, `2^n exp(-c' n²) = o(1)` as `n → ∞`. -/
theorem relError_bound_isLittleO_one {c' : ℝ} (hc' : 0 < c') :
    (fun n : ℕ ↦ (2 : ℝ) ^ n * Real.exp (-c' * (n : ℝ) ^ 2)) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isLittleO_one_iff]
  have hlim_neg : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((Real.log 2 + 1) / c'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_neg
    (Eventually.of_forall fun _ ↦ by positivity) (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn_ge1 : Real.log 2 + 1 ≤ (n : ℝ) * c' := (div_le_iff₀ hc').mp (hN n hn)
  have hn_ge : Real.log 2 + 1 ≤ c' * (n : ℝ) := by linarith [mul_comm (n : ℝ) c']
  have hpow2 : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
  rw [hpow2, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- **Exponential brute-force lower bound** (`mainresults.tex:16`,
`app-theoretical-guarantees.tex:32`): when `c n ≤ k ≤ (1 - c) n` with `c > 0`, brute-force
enumeration requires at least `min(2^k, 2^{n-k}) ≥ exp((c log 2) n)` operations. -/
theorem bruteForce_exp_lower_bound {n k : ℕ} {c : ℝ} (hc : 0 < c)
    (hk_low : c * (n : ℝ) ≤ (k : ℝ)) (hk_high : (k : ℝ) ≤ (1 - c) * (n : ℝ)) :
    Real.exp (c * Real.log 2 * (n : ℝ)) ≤ (min (2 ^ k) (2 ^ (n - k)) : ℝ) := by
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.cast_le.mp this
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : ∀ m : ℕ, (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := fun m ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2)]
  rw [hpow k, hpow (n - k)]
  refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · nlinarith
  · rw [Nat.cast_sub hkn]
    nlinarith

private lemma natCard_reedMullerQuotient_zmod_two (r n : ℕ) :
    Nat.card (reedMullerQuotient (ZMod 2) r n) = 2 ^ (n.choose r) := by
  have hcard_exp : #(reducedExponentsOfSum 2 n r) = n.choose r := by
    have hequiv : {e : Fin n → ℕ // e ∈ reducedExponentsOfSum 2 n r} ≃
        {S : Finset (Fin n) // S ∈ (Finset.univ : Finset (Fin n)).powersetCard r} :=
      { toFun := fun e ↦ ⟨Finset.univ.filter (fun j ↦ e.1 j = 1), by
          rcases mem_reducedExponentsOfSum_iff.mp e.2 with ⟨hlt, hsum⟩
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rw [Finset.card_filter]
          have hsum_eq : (∑ i : Fin n, if e.1 i = 1 then 1 else 0) = ∑ j : Fin n, e.1 j :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hj := hlt j
              interval_cases e.1 j <;> simp
          exact hsum_eq.trans hsum⟩
        invFun := fun S ↦ ⟨fun j ↦ if j ∈ S.1 then 1 else 0, by
          have hS := Finset.mem_powersetCard.mp S.2
          refine mem_reducedExponentsOfSum_iff.mpr ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hS.2]⟩
        left_inv := fun e ↦ Subtype.ext (funext fun j ↦ by
          have hj := (mem_reducedExponentsOfSum_iff.mp e.2).1 j
          dsimp
          interval_cases h : e.1 j <;> simp [h])
        right_inv := fun S ↦ Subtype.ext (by ext j; simp) }
    rw [← Fintype.card_coe, Fintype.card_congr hequiv, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hfin : Module.finrank (ZMod 2) (reedMullerQuotient (ZMod 2) r n) = n.choose r := by
    rw [finrank_reedMullerQuotient, ZMod.card, hcard_exp]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hfin]

/-- **Sarwate coset count** (`app-theoretical-guarantees.tex:32`): for every odd `m ≥ 1`, the
number of cosets of `RM(m - 1, (m - 3) / 2)` inside `RM(m - 1, (m - 1) / 2)` (represented via
`TauCeti.reedMullerCode` over `ZMod 2` so `m = 1` gives `RM(0, -1) = ⊥`) equals
`2 ^ ((m - 1).choose ((m - 1) / 2))`. -/
theorem sarwate_coset_card {m : ℕ} (hm_odd : Odd m) :
    let p := reedMullerCode (ZMod 2) (((m : ℤ) - 1) / 2) (m - 1)
    let q := reedMullerCode (ZMod 2) (((m : ℤ) - 3) / 2) (m - 1)
    Nat.card (↥p ⧸ Submodule.comap p.subtype q) = 2 ^ ((m - 1).choose ((m - 1) / 2)) := by
  dsimp only
  have hr1 : ((m : ℤ) - 1) / 2 = (((m - 1) / 2 : ℕ) : ℤ) := by
    rcases hm_odd with ⟨k, rfl⟩
    omega
  have hr2 : ((m : ℤ) - 3) / 2 = (((m - 1) / 2 : ℕ) : ℤ) - 1 := by
    rcases hm_odd with ⟨k, rfl⟩
    omega
  rw [hr1, hr2]
  exact natCard_reedMullerQuotient_zmod_two ((m - 1) / 2) (m - 1)

/-- Specialization of `sarwate_coset_card` to `rmCode` when `3 ≤ m` (so `(m - 3) / 2 ≥ 0`). -/
theorem sarwate_coset_card_rmCode {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    let p := rmCode (m - 1) ((m - 1) / 2)
    let q := rmCode (m - 1) ((m - 3) / 2)
    Nat.card (↥p ⧸ Submodule.comap p.subtype q) = 2 ^ ((m - 1).choose ((m - 1) / 2)) := by
  dsimp only
  have h1 : (((m - 1) / 2 : ℕ) : ℤ) = ((m : ℤ) - 1) / 2 := by
    rcases hm_odd with ⟨k, rfl⟩
    omega
  have h2 : (((m - 3) / 2 : ℕ) : ℤ) = ((m : ℤ) - 3) / 2 := by
    rcases hm_odd with ⟨k, rfl⟩
    omega
  rw [rmCode_def, rmCode_def, h1, h2]
  exact sarwate_coset_card hm_odd

private lemma centralBinom_div_four_pow_div_sqrt {k : ℕ} (hk : 0 < k) :
    (k.centralBinom : ℝ) / ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)) =
      Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2k_ne : (2 * k : ℕ) ≠ 0 := by omega
  have hcb_fac : (k.centralBinom : ℝ) =
      ((Nat.factorial (2 * k) : ℕ) : ℝ) / (((Nat.factorial k : ℕ) : ℝ) ^ 2) := by
    rw [Nat.centralBinom_eq_two_mul_choose,
      Nat.choose_eq_factorial_div_factorial (by omega : k ≤ 2 * k)]
    have hdvd : Nat.factorial k * Nat.factorial (2 * k - k) ∣ Nat.factorial (2 * k) :=
      Nat.factorial_mul_factorial_dvd_factorial (by omega)
    rw [Nat.cast_div hdvd (by positivity), Nat.cast_mul, show 2 * k - k = k by omega, sq]
  have hst_2k : ((Nat.factorial (2 * k) : ℕ) : ℝ) =
      Stirling.stirlingSeq (2 * k) *
        (Real.sqrt (2 * (2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k)) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hst_k : ((Nat.factorial k : ℕ) : ℝ) =
      Stirling.stirlingSeq k * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ (by positivity)]
  have hsqrt_rel : Real.sqrt (2 * (2 * k : ℕ) : ℝ) / (Real.sqrt (2 * (k : ℝ))) ^ 2 =
      1 / Real.sqrt (k : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    have h4k : (2 * (2 * k : ℕ) : ℝ) = 4 * (k : ℝ) := by push_cast; ring
    rw [h4k, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsqk : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      (Real.mul_self_sqrt hk_pos.le).symm
    calc 2 * Real.sqrt (k : ℝ) / (2 * (k : ℝ))
        = 2 * Real.sqrt (k : ℝ) / (2 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ))) := by
          conv_lhs => rhs; rw [hsqk]
      _ = 1 / Real.sqrt (k : ℝ) := by
          field_simp [Real.sqrt_ne_zero'.mpr hk_pos]
  have hpow_rel : (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) /
      (((k : ℝ) / Real.exp 1) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    have h2k_cast : (((2 * k : ℕ) : ℝ) / Real.exp 1) = 2 * ((k : ℝ) / Real.exp 1) := by
      push_cast; ring
    rw [h2k_cast, mul_pow, show 2 * k = k * 2 by omega, pow_mul, pow_mul,
      mul_div_cancel_right₀ _ (by positivity), ← pow_mul, mul_comm k 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [hcb_fac, hst_2k, hst_k]
  calc Stirling.stirlingSeq (2 * k) *
        (Real.sqrt (2 * (2 * k : ℕ) : ℝ) * (((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k)) /
        (Stirling.stirlingSeq k * (Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)) ^ 2 /
        ((4 : ℝ) ^ k / Real.sqrt (k : ℝ))
      = (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) *
          ((Real.sqrt (2 * (2 * k : ℕ) : ℝ) / (Real.sqrt (2 * (k : ℝ))) ^ 2) *
            ((((2 * k : ℕ) : ℝ) / Real.exp 1) ^ (2 * k) /
              (((k : ℝ) / Real.exp 1) ^ k) ^ 2)) /
          ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by ring
    _ = (Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2) *
          ((1 / Real.sqrt (k : ℝ)) * (4 : ℝ) ^ k) / ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
        rw [hsqrt_rel, hpow_rel]
    _ = Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2 := by
        have h1 : (1 / Real.sqrt (k : ℝ)) * (4 : ℝ) ^ k = (4 : ℝ) ^ k / Real.sqrt (k : ℝ) := by
          ring
        rw [h1, mul_div_cancel_right₀ _ (by positivity)]

/-- **Central binomial asymptotic** (`app-theoretical-guarantees.tex:32`):
`(2k).choose k = Θ(4^k / √k)` as `k → ∞`. -/
theorem centralBinom_isTheta :
    (fun k : ℕ ↦ (k.centralBinom : ℝ)) =Θ[atTop] (fun k : ℕ ↦ (4 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
  have hst := Stirling.tendsto_stirlingSeq_sqrt_pi
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hnum : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (2 * k)) atTop (𝓝 (Real.sqrt Real.pi)) :=
    hst.comp h2k
  have hden : Tendsto (fun k : ℕ ↦ (Stirling.stirlingSeq k) ^ 2) atTop
      (𝓝 ((Real.sqrt Real.pi) ^ 2)) := hst.pow 2
  have hden_ne : (Real.sqrt Real.pi) ^ 2 ≠ 0 := by positivity
  have hlim : Tendsto (fun k : ℕ ↦ Stirling.stirlingSeq (2 * k) / (Stirling.stirlingSeq k) ^ 2)
      atTop (𝓝 (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) := hnum.div hden hden_ne
  have hlim_cb : Tendsto (fun k : ℕ ↦ (k.centralBinom : ℝ) / ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)))
      atTop (𝓝 (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
    hlim.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦
      (centralBinom_div_four_pow_div_sqrt (by omega)).symm⟩)
  exact (isTheta_of_div_tendsto_nhds_ne_zero hlim_cb (by positivity)).symm

/-- **Odd-parameter central binomial asymptotic** (`app-theoretical-guarantees.tex:32`):
along odd `m = 2 k + 1`, the Sarwate coset exponent `((m - 1).choose ((m - 1) / 2) : ℝ)` is
`Θ(2^m / √(m - 1))`. -/
theorem oddMiddleChoose_isTheta :
    (fun k : ℕ ↦ (((2 * k + 1 - 1).choose ((2 * k + 1 - 1) / 2) : ℕ) : ℝ)) =Θ[atTop]
      (fun k : ℕ ↦ (2 : ℝ) ^ (2 * k + 1) / Real.sqrt (((2 * k + 1) - 1 : ℕ) : ℝ)) := by
  have hlhs : (fun k : ℕ ↦ (((2 * k + 1 - 1).choose ((2 * k + 1 - 1) / 2) : ℕ) : ℝ)) =
      fun k : ℕ ↦ (k.centralBinom : ℝ) := by
    ext k
    congr 1
    rw [Nat.centralBinom_eq_two_mul_choose]
    congr 1; omega
  have hrhs : (fun k : ℕ ↦ (2 : ℝ) ^ (2 * k + 1) / Real.sqrt (((2 * k + 1) - 1 : ℕ) : ℝ)) =ᶠ[atTop]
      fun k : ℕ ↦ Real.sqrt 2 * ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1 : (((2 * k + 1) - 1 : ℕ) : ℝ) = 2 * (k : ℝ) := by
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; push_cast; ring
    have h2_eq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
    calc (2 : ℝ) ^ (2 * k + 1) / Real.sqrt (((2 * k + 1) - 1 : ℕ) : ℝ)
        = (2 * (4 : ℝ) ^ k) / (Real.sqrt 2 * Real.sqrt (k : ℝ)) := by
          rw [hm1, Real.sqrt_mul (by norm_num), pow_succ', pow_mul,
            show (2 : ℝ) ^ 2 = 4 by norm_num]
      _ = ((Real.sqrt 2 * Real.sqrt 2) * (4 : ℝ) ^ k) / (Real.sqrt 2 * Real.sqrt (k : ℝ)) := by
          rw [← h2_eq]
      _ = Real.sqrt 2 * ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)) := by
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2),
            Real.sqrt_ne_zero'.mpr hk_pos]
  rw [hlhs]
  have hmul : (fun k : ℕ ↦ (4 : ℝ) ^ k / Real.sqrt (k : ℝ)) =Θ[atTop]
      fun k : ℕ ↦ Real.sqrt 2 * ((4 : ℝ) ^ k / Real.sqrt (k : ℝ)) :=
    (isTheta_const_mul_right (by positivity : Real.sqrt 2 ≠ 0)).mpr isTheta_rfl
  exact centralBinom_isTheta.trans (hmul.trans_eventuallyEq hrhs.symm)

end ComplexityBounds

end Papers.arxiv_2403_05893
