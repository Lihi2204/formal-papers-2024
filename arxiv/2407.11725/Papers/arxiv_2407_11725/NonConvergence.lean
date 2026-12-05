module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Christensen, "Revisiting the Langlie
   procedure", arXiv:2407.11725v1 (2024-07-16), https://arxiv.org/abs/2407.11725v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2407_11725.StochasticComparison
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi

/-!
# Unconditional Non-Convergence of the Langlie Procedure, Probit Model, and Counterexample Witnesses

This module completes the formalization of Dennis Christensen, "Revisiting the Langlie procedure"
(`arXiv:2407.11725v1`):

1. **Theorem 3.1, Unconditional Non-Convergence**:
   - `Papers.arxiv_2407_11725.langlie_tendsto_mem_quantileInterval_prob_zero`: for every cumulative
     distribution function `F`, every interior quantile level `q ∈ (0, 1)`, and every point
     `ξ ∈ [genInvCdf F q, upperInvCdf F q]` strictly inside `(a, b)`, the Langlie inputs `(X_n)`
     converge to `ξ` with probability `0`. The proof splits exhaustively into the interior
     positive-gap regime (via right-continuity of `F` and `prob_bounded_and_tail_condProb_eq_zero`)
     and the two boundary plateau/atom regimes (`∀ x < ξ, F x = 0` and `F ξ = 1`) via a unified
     stopping-prefix analysis on maximal/minimal infinitely-visited levels of `(S_n)`.
   - `Papers.arxiv_2407_11725.langlie_tendsto_quantile_prob_zero`,
     `Papers.arxiv_2407_11725.langlie_tendsto_quantile_probReal_zero`,
     `Papers.arxiv_2407_11725.langlie_tendsto_upperQuantile_prob_zero`,
     `Papers.arxiv_2407_11725.langlie_tendsto_median_prob_zero`: specializations to `genInvCdf F q`,
     `P.real`, `upperInvCdf F q`, and the median `q = 1 / 2`.
2. **Probit Model & Figure 1 Intended-Domain Non-Vacuity Witness**:
   - `Papers.arxiv_2407_11725.isCdf_probit`, `Papers.arxiv_2407_11725.genInvCdf_probit_half`,
     `Papers.arxiv_2407_11725.probitFig1Cdf`, `Papers.arxiv_2407_11725.probitFig1Cdf_def`,
     `Papers.arxiv_2407_11725.isCdf_probitFig1Cdf`,
     `Papers.arxiv_2407_11725.genInvCdf_probitFig1Cdf_half`,
     `Papers.arxiv_2407_11725.exists_langlie_probitFig1_nonConvergence`.
3. **Proof-Step Counterexample Witnesses** (see `README.md`, `## Formalization Notes`):
   - `Papers.arxiv_2407_11725.unflippedZ`, `Papers.arxiv_2407_11725.unflippedB`,
     `Papers.arxiv_2407_11725.unflippedY`, `Papers.arxiv_2407_11725.unflippedS`,
     `Papers.arxiv_2407_11725.erratum_unflippedCoupling_fails`: unflipped coupling counterexample
     for Lemma 3.1.
   - `Papers.arxiv_2407_11725.erratum_min_boundary_cdf_eq_zero`: boundary-CDF counterexample for
     Theorem 3.1.
   - `Papers.arxiv_2407_11725.erratum_quarter_gap_lt_eps`: Step-1 `ε` threshold counterexample for
     Eq. (4) in Theorem 3.1.

## Main declarations

* `Papers.arxiv_2407_11725.langlie_tendsto_mem_quantileInterval_prob_zero`
* `Papers.arxiv_2407_11725.langlie_tendsto_quantile_prob_zero`
* `Papers.arxiv_2407_11725.langlie_tendsto_quantile_probReal_zero`
* `Papers.arxiv_2407_11725.langlie_tendsto_upperQuantile_prob_zero`
* `Papers.arxiv_2407_11725.langlie_tendsto_median_prob_zero`
* `Papers.arxiv_2407_11725.isCdf_probit`, `Papers.arxiv_2407_11725.genInvCdf_probit_half`
* `Papers.arxiv_2407_11725.probitFig1Cdf`, `Papers.arxiv_2407_11725.probitFig1Cdf_def`,
  `Papers.arxiv_2407_11725.isCdf_probitFig1Cdf`,
  `Papers.arxiv_2407_11725.genInvCdf_probitFig1Cdf_half`,
  `Papers.arxiv_2407_11725.exists_langlie_probitFig1_nonConvergence`
* `Papers.arxiv_2407_11725.unflippedZ`, `Papers.arxiv_2407_11725.unflippedB`,
  `Papers.arxiv_2407_11725.unflippedY`, `Papers.arxiv_2407_11725.unflippedS`,
  `Papers.arxiv_2407_11725.erratum_unflippedCoupling_fails`
* `Papers.arxiv_2407_11725.erratum_min_boundary_cdf_eq_zero`
* `Papers.arxiv_2407_11725.erratum_quarter_gap_lt_eps`

## Source correspondence

* `main.tex`:
  * Section 1 & Figure 1 (lines 109–125): `Papers.arxiv_2407_11725.isCdf_probit`,
    `Papers.arxiv_2407_11725.genInvCdf_probit_half`, `Papers.arxiv_2407_11725.probitFig1Cdf`,
    `Papers.arxiv_2407_11725.exists_langlie_probitFig1_nonConvergence`.
  * Theorem 3.1 (lines 201–224):
    `Papers.arxiv_2407_11725.langlie_tendsto_mem_quantileInterval_prob_zero`,
    `Papers.arxiv_2407_11725.langlie_tendsto_quantile_prob_zero`,
    `Papers.arxiv_2407_11725.langlie_tendsto_quantile_probReal_zero`,
    `Papers.arxiv_2407_11725.langlie_tendsto_upperQuantile_prob_zero`,
    `Papers.arxiv_2407_11725.langlie_tendsto_median_prob_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2407_11725

/-! ### 1. Unconditional Non-Convergence (Theorem 3.1) -/

section NonConvergence

private noncomputable def pmOneVec {n : ℕ} (b : Fin n → Bool) (i : Fin n) : ℝ :=
  if b i then 1 else -1

private lemma exists_pmOneVec_eq {n : ℕ} {Y : ℕ → ℝ} (hY : ∀ i : Fin n, Y (i.1 + 1) = 1 ∨
    Y (i.1 + 1) = -1) : ∃ b : Fin n → Bool, ∀ i : Fin n, Y (i.1 + 1) = pmOneVec b i := by
  refine ⟨fun i ↦ decide (Y (i.1 + 1) = 1), fun i ↦ ?_⟩
  simp only [pmOneVec]
  rcases hY i with h | h
  · simp [h]
  · simp [h, show (-1 : ℝ) ≠ 1 by norm_num]

private lemma X_eq_of_prefix_eq {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {F : ℝ → ℝ}
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} (h : IsLanglieProcedure a b F P X Y) {m n : ℕ}
    (hnm1 : 1 ≤ n) (hnm : n ≤ m + 1) {ω₁ ω₂ : Ω}
    (hYeq : ∀ j ∈ Finset.Icc 1 m, Y j ω₁ = Y j ω₂) :
    X n ω₁ = X n ω₂ := by
  rw [(h.2.2.2.2.2.1 ω₁).eq_langlieInput hnm1, (h.2.2.2.2.2.1 ω₂).eq_langlieInput hnm1]
  refine langlieInput_congr n fun j hj ↦ hYeq j ?_
  have hj_mem := Finset.mem_Icc.mp hj
  exact Finset.mem_Icc.mpr ⟨hj_mem.1, by omega⟩

private lemma measurableSet_cyl {Ω : Type*} [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ k ≥ 1, Measurable (Y k)) (n : ℕ) (v : Fin n → ℝ) :
    MeasurableSet {ω | ∀ i : Fin n, Y (i.1 + 1) ω = v i} := by
  have heq : {ω | ∀ i : Fin n, Y (i.1 + 1) ω = v i} =
      ⋂ i : Fin n, (Y (i.1 + 1)) ⁻¹' {v i} := by
    ext ω
    simp [Set.mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (hY (i.1 + 1) (by omega)) (measurableSet_singleton (v i))

private lemma prob_eq_zero_of_cdf_const {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {F : ℝ → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {E : ℝ → Prop} {c v : ℝ}
    (hc : c = 1 ∨ c = -1) (hv : v = if c = 1 then 0 else 1)
    (hE : ∀ x, E x → F x = v) :
    ∀ m ≥ 1, P {ω | E (X m ω) ∧ Y m ω = c} = 0 := by
  have hbin := h.to_isBinaryConditionalProcess
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  cases k with
  | zero =>
    rw [Nat.zero_add]
    by_cases hEa : E ((a + b) / 2)
    · have hFv : F ((a + b) / 2) = v := hE _ hEa
      have hY1_zero : P {ω | Y 1 ω = c} = 0 := by
        rw [← ofReal_measureReal]
        rcases hc with rfl | rfl
        · have hv0 : v = 0 := by simp [hv]
          rw [hbin.2.2.1, hFv, hv0, ENNReal.ofReal_zero]
        · have hv1 : v = 1 := by simp [hv, show (-1 : ℝ) ≠ 1 by norm_num]
          have hcompl : {ω | Y 1 ω = -1} = {ω | Y 1 ω = 1}ᶜ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
            rcases hbin.2.1 1 le_rfl ω with hω | hω <;>
              simp [hω, show (1 : ℝ) ≠ -1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num]
          have hm1 : MeasurableSet {ω | Y 1 ω = 1} := hbin.1 1 le_rfl (measurableSet_singleton 1)
          rw [hcompl, probReal_compl_eq_one_sub hm1, hbin.2.2.1, hFv, hv1, sub_self,
            ENNReal.ofReal_zero]
      exact measure_mono_null (fun ω hω ↦ hω.2) hY1_zero
    · have hemp : {ω | E (X 1 ω) ∧ Y 1 ω = c} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω ↦ hEa ?_
        have hx1 : X 1 ω = (a + b) / 2 := (h.2.2.2.2.2.1 ω).1
        rw [← hx1]
        exact hω.1
      rw [hemp, measure_empty]
  | succ n =>
    rw [Nat.add_assoc]
    let Cyl : (Fin (n + 1) → Bool) → Set Ω :=
      fun b' ↦ {ω | ∀ i : Fin (n + 1), Y (i.1 + 1) ω = pmOneVec b' i}
    have hcover : {ω | E (X (n + 2) ω) ∧ Y (n + 2) ω = c} ⊆
        ⋃ b' : Fin (n + 1) → Bool, Cyl b' ∩ {ω | E (X (n + 2) ω) ∧ Y (n + 2) ω = c} := by
      intro ω hω
      obtain ⟨b', hb'⟩ := exists_pmOneVec_eq (Y := fun k ↦ Y k ω)
        fun i ↦ hbin.2.1 (i.1 + 1) (by omega) ω
      exact Set.mem_iUnion.mpr ⟨b', Set.mem_inter hb' hω⟩
    refine measure_mono_null hcover (measure_iUnion_null fun b' ↦ ?_)
    by_cases hne : (Cyl b' ∩ {ω | E (X (n + 2) ω)}).Nonempty
    · obtain ⟨ω₀, hω₀_cyl, hω₀_E⟩ := hne
      have hcond : langlieCondProb a b F n (pmOneVec b') = v := by
        have hpre : (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω₀) = pmOneVec b' := funext hω₀_cyl
        rw [← hpre, (h.2.2.2.2.2.1 ω₀).langlieCondProb_eq F n]
        exact hE _ hω₀_E
      have hc_zero : P (Cyl b' ∩ {ω | Y (n + 2) ω = c}) = 0 := by
        rw [← ofReal_measureReal]
        rcases hc with rfl | rfl
        · have hv0 : v = 0 := by simp [hv]
          rw [hbin.cylinder_succ_real_eq n (pmOneVec b'), hcond, hv0, zero_mul, ENNReal.ofReal_zero]
        · have hv1 : v = 1 := by simp [hv, show (-1 : ℝ) ≠ 1 by norm_num]
          rw [hbin.cylinder_succ_neg_one_real_eq n (pmOneVec b'), hcond, hv1, sub_self, zero_mul,
            ENNReal.ofReal_zero]
      exact measure_mono_null (fun ω hω ↦ Set.mem_inter hω.1 hω.2.2) hc_zero
    · have hemp : Cyl b' ∩ {ω | E (X (n + 2) ω) ∧ Y (n + 2) ω = c} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω ⟨h1, h2, _⟩ ↦ hne ⟨ω, h1, h2⟩
      rw [hemp, measure_empty]

private lemma prob_prefix_inter_step_le {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ} {F : ℝ → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {m : ℕ} (hm : 1 ≤ m) {A : Set Ω}
    (hA_det : ∀ ω₁ ω₂, (∀ j ∈ Finset.Icc 1 m, Y j ω₁ = Y j ω₂) → (ω₁ ∈ A ↔ ω₂ ∈ A))
    {c r : ℝ} (hc : c = 1 ∨ c = -1) (hr0 : 0 ≤ r)
    (hr_bound : ∀ ω ∈ A, (if c = 1 then F (X (m + 1) ω) else 1 - F (X (m + 1) ω)) ≤ r) :
    P (A ∩ {ω | Y (m + 1) ω = c}) ≤ ENNReal.ofReal r * P A := by
  classical
  obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst hn_eq
  have hbin := h.to_isBinaryConditionalProcess
  let Cyl : (Fin (n + 1) → Bool) → Set Ω :=
    fun b' ↦ {ω | ∀ i : Fin (n + 1), Y (i.1 + 1) ω = pmOneVec b' i}
  let act : Finset (Fin (n + 1) → Bool) := Finset.univ.filter fun b' ↦ (Cyl b' ∩ A).Nonempty
  have hA_eq : A = ⋃ b' ∈ act, Cyl b' := by
    ext ω
    simp only [Set.mem_iUnion, act, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hω
      obtain ⟨b', hb'⟩ := exists_pmOneVec_eq (Y := fun k ↦ Y k ω)
        fun i ↦ hbin.2.1 (i.1 + 1) (by omega) ω
      exact ⟨b', ⟨ω, hb', hω⟩, hb'⟩
    · rintro ⟨b', ⟨ω₀, hω₀_cyl, hω₀_A⟩, hω_cyl⟩
      refine (hA_det ω₀ ω fun j hj ↦ ?_).mp hω₀_A
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      have h1 := hω₀_cyl ⟨j - 1, by omega⟩
      have h2 := hω_cyl ⟨j - 1, by omega⟩
      simp only [Nat.sub_add_cancel hj1] at h1 h2
      exact h1.trans h2.symm
  have hA_step_eq : A ∩ {ω | Y (n + 2) ω = c} =
      ⋃ b' ∈ act, Cyl b' ∩ {ω | Y (n + 2) ω = c} := by
    rw [hA_eq, Set.iUnion₂_inter]
  have hdisj : Set.PairwiseDisjoint (act : Set (Fin (n + 1) → Bool)) Cyl := by
    intro b₁ _ b₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    ext i
    have h12 : pmOneVec b₁ i = pmOneVec b₂ i := (h1 i).symm.trans (h2 i)
    simp only [pmOneVec] at h12
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp only [hb1, hb2, Bool.false_eq_true,
      ↓reduceIte] at h12 ⊢
    · norm_num at h12
    · norm_num at h12
  have hdisj_step : Set.PairwiseDisjoint (act : Set (Fin (n + 1) → Bool))
      fun b' ↦ Cyl b' ∩ {ω | Y (n + 2) ω = c} :=
    fun b₁ hb₁ b₂ hb₂ hne ↦ (hdisj hb₁ hb₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hCyl_meas : ∀ b', MeasurableSet (Cyl b') :=
    fun b' ↦ measurableSet_cyl hbin.1 (n + 1) (pmOneVec b')
  have hY_meas : MeasurableSet {ω | Y (n + 2) ω = c} :=
    (hbin.1 (n + 2) (by omega)) (measurableSet_singleton c)
  have hm_step : P (A ∩ {ω | Y (n + 2) ω = c}) =
      ∑ b' ∈ act, P (Cyl b' ∩ {ω | Y (n + 2) ω = c}) := by
    rw [hA_step_eq]
    exact measure_biUnion_finset hdisj_step fun b' _ ↦ (hCyl_meas b').inter hY_meas
  have hm_A : P A = ∑ b' ∈ act, P (Cyl b') := by
    rw [hA_eq]
    exact measure_biUnion_finset hdisj fun b' _ ↦ hCyl_meas b'
  rw [hm_step, hm_A, Finset.mul_sum]
  refine Finset.sum_le_sum fun b' hb' ↦ ?_
  obtain ⟨ω₀, hω₀_cyl, hω₀_A⟩ := (Finset.mem_filter.mp hb').2
  have hcond_eq : langlieCondProb a b F n (pmOneVec b') = F (X (n + 2) ω₀) := by
    have hpre : (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω₀) = pmOneVec b' := funext hω₀_cyl
    rw [← hpre, (h.2.2.2.2.2.1 ω₀).langlieCondProb_eq F n]
  have hbound₀ := hr_bound ω₀ hω₀_A
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := P) (s := Cyl b'),
    ← ENNReal.ofReal_mul hr0]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hc with rfl | rfl
  · simp only [↓reduceIte] at hbound₀
    rw [hbin.cylinder_succ_real_eq n (pmOneVec b'), hcond_eq]
    exact mul_le_mul_of_nonneg_right hbound₀ measureReal_nonneg
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [hne, ↓reduceIte] at hbound₀
    rw [hbin.cylinder_succ_neg_one_real_eq n (pmOneVec b'), hcond_eq]
    exact mul_le_mul_of_nonneg_right hbound₀ measureReal_nonneg

private lemma pmOne_sign_forced {c y : ℝ} (hc : c = 1 ∨ c = -1) (hy : y = 1 ∨ y = -1)
    (hnonneg : 0 ≤ c * y) : y = c := by
  rcases hc with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith

private lemma prob_bdd_cumSum_eq_zero_of_one_sided {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {F : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {c r : ℝ} (hc : c = 1 ∨ c = -1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (E : ℝ → Prop) (hE_meas : MeasurableSet {x | E x})
    (hE_mid : ∀ x₁ x₂, E x₁ → E x₂ → E ((x₁ + x₂) / 2))
    (hE_ae : ∀ m ≥ 1, P {ω | ¬ E (X m ω) ∧ Y m ω = -c} = 0)
    (hE_prob : ∀ x, E x → (if c = 1 then F x else 1 - F x) ≤ r) :
    P {ω | ∃ M : ℝ, ∀ n ≥ 1, |cumSum (fun k ↦ Y k ω) n| ≤ M} = 0 := by
  let S : Ω → ℕ → ℝ := fun ω n ↦ cumSum (fun k ↦ Y k ω) n
  let Null : Set Ω := ⋃ (m : ℕ) (_ : 1 ≤ m), {ω | ¬ E (X m ω) ∧ Y m ω = -c}
  have hNull : P Null = 0 := measure_iUnion_null fun m ↦ measure_iUnion_null fun hm ↦ hE_ae m hm
  let Event : ℕ → ℤ → Set Ω := fun N₀ M ↦
    {ω | (∀ n ≥ N₀, 0 ≤ c * (S ω n - (M : ℝ))) ∧
      {n : ℕ | N₀ + 1 ≤ n ∧ S ω n = (M : ℝ)}.Infinite ∧
      (∀ n ≥ 1, Y n ω = -c → E (X n ω))}
  have hsub : {ω | ∃ M : ℝ, ∀ n ≥ 1, |S ω n| ≤ M} \ Null ⊆
      ⋃ (N₀ : ℕ) (M : ℤ), Event N₀ M := by
    intro ω ⟨⟨B, hB⟩, hω_notNull⟩
    obtain ⟨K, hK⟩ := exists_nat_ge B
    let box : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
    have hS_mem_box : ∀ n ≥ 1, ∃ z ∈ box, S ω n = (z : ℝ) := by
      intro n hn
      obtain ⟨z, hz⟩ := cumSum_mem_int fun k hk ↦ h.2.2.2.2.1 k (Finset.mem_Icc.mp hk).1 ω
      have hle : |(z : ℝ)| ≤ (K : ℝ) := by
        rw [← hz]
        exact (hB n hn).trans hK
      have hz_abs : |z| ≤ (K : ℤ) := by exact_mod_cast hle
      obtain ⟨hz1, hz2⟩ := abs_le.mp hz_abs
      exact ⟨z, Finset.mem_Icc.mpr ⟨hz1, hz2⟩, hz⟩
    classical
    let infZ : Finset ℤ := box.filter fun z ↦ {n : ℕ | 1 ≤ n ∧ S ω n = (z : ℝ)}.Infinite
    have hinfZ_ne : infZ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hfin_box : ∀ z ∈ box, {n : ℕ | 1 ≤ n ∧ S ω n = (z : ℝ)}.Finite := by
        intro z hz
        by_contra hinf
        have hz_mem : z ∈ infZ := Finset.mem_filter.mpr ⟨hz, hinf⟩
        rw [hemp] at hz_mem
        exact Finset.notMem_empty z hz_mem
      have hcover_Ici : Set.Ici 1 ⊆ ⋃ z ∈ (box : Set ℤ), {n : ℕ | 1 ≤ n ∧ S ω n = (z : ℝ)} := by
        intro n hn
        obtain ⟨z, hz_box, hz_eq⟩ := hS_mem_box n hn
        exact Set.mem_biUnion (Finset.mem_coe.mpr hz_box) ⟨hn, hz_eq⟩
      have hIci_inf : (Set.Ici (1 : ℕ)).Infinite :=
        Set.infinite_of_forall_exists_gt fun k ↦ ⟨k + 1, Set.mem_Ici.mpr (by omega), by omega⟩
      exact hIci_inf ((box.finite_toSet.biUnion fun z hz ↦ hfin_box z hz).subset hcover_Ici)
    let M : ℤ := if c = 1 then infZ.min' hinfZ_ne else infZ.max' hinfZ_ne
    have hM_inf : {n : ℕ | 1 ≤ n ∧ S ω n = (M : ℝ)}.Infinite := by
      dsimp only [M]
      split_ifs
      · exact (Finset.mem_filter.mp (Finset.min'_mem infZ hinfZ_ne)).2
      · exact (Finset.mem_filter.mp (Finset.max'_mem infZ hinfZ_ne)).2
    have hM_extremal : ∀ z ∈ infZ, 0 ≤ c * ((z : ℝ) - (M : ℝ)) := by
      intro z hz
      rcases hc with rfl | rfl
      · have hle : M ≤ z := by simpa [M] using Finset.min'_le infZ z hz
        have hleR : (M : ℝ) ≤ (z : ℝ) := by exact_mod_cast hle
        linarith
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        have hle : z ≤ M := by simpa [M, hne] using Finset.le_max' infZ z hz
        have hleR : (z : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        linarith
    let badZ : Finset ℤ := box.filter fun z ↦ c * ((z : ℝ) - (M : ℝ)) < 0
    have hbad_fin : ∀ z ∈ badZ, {n : ℕ | 1 ≤ n ∧ S ω n = (z : ℝ)}.Finite := by
      intro z hz
      obtain ⟨hz_box, hz_lt⟩ := Finset.mem_filter.mp hz
      by_contra hinf
      have hz_infZ : z ∈ infZ := Finset.mem_filter.mpr ⟨hz_box, hinf⟩
      linarith [hM_extremal z hz_infZ]
    let boundOf : ℤ → ℕ := fun z ↦
      if hz : z ∈ badZ then
        if hne : {n : ℕ | 1 ≤ n ∧ S ω n = (z : ℝ)}.Nonempty then
          (hbad_fin z hz).toFinset.max' (by simpa [Set.Finite.toFinset_nonempty] using hne)
        else 0
      else 0
    let N₀ : ℕ := badZ.sup boundOf + 1
    refine Set.mem_iUnion.mpr ⟨N₀, Set.mem_iUnion.mpr ⟨M, ?_⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n hnN
      have hn1 : 1 ≤ n := by omega
      obtain ⟨z, hz_box, hz_eq⟩ := hS_mem_box n hn1
      rw [hz_eq]
      by_contra hlt
      push Not at hlt
      have hz_bad : z ∈ badZ := Finset.mem_filter.mpr ⟨hz_box, hlt⟩
      have hne : {n : ℕ | 1 ≤ n ∧ S ω n = (z : ℝ)}.Nonempty := ⟨n, hn1, hz_eq⟩
      have hle_max : n ≤ boundOf z := by
        dsimp only [boundOf]
        rw [dite_eq_left hz_bad, dite_eq_left hne]
        refine Finset.le_max' _ n ?_
        rw [(hbad_fin z hz_bad).mem_toFinset]
        exact ⟨hn1, hz_eq⟩
      have hle_N : boundOf z < N₀ := Nat.lt_succ_of_le (Finset.le_sup (f := boundOf) hz_bad)
      omega
    · refine (hM_inf.sdiff (Finset.finite_toSet (Finset.range (N₀ + 1)))).mono ?_
      intro n ⟨⟨_hn1, hnM⟩, hn_not⟩
      rw [Finset.mem_coe, Finset.mem_range, not_lt] at hn_not
      exact ⟨hn_not, hnM⟩
    · intro n hn hYn
      by_contra hnE
      exact hω_notNull (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hnE, hYn⟩⟩)
  have hEvent_null : ∀ N₀ : ℕ, ∀ M : ℤ, P (Event N₀ M) = 0 := by
    intro N₀ M
    let visitCount : Ω → ℕ → ℕ := fun ω m ↦
      ((Finset.Icc (N₀ + 1) m).filter fun n ↦ S ω n = (M : ℝ)).card
    let GoodPrefix : ℕ → ℕ → Set Ω := fun k m ↦
      {ω | N₀ + 1 ≤ m ∧
        (∀ n ∈ Finset.Icc N₀ m, 0 ≤ c * (S ω n - (M : ℝ))) ∧
        S ω m = (M : ℝ) ∧
        visitCount ω m = k ∧
        (∀ n ∈ Finset.Icc (N₀ + 1) m, S ω n = (M : ℝ) → E (X n ω))}
    let StepEvent : ℕ → ℕ → Set Ω := fun k m ↦ GoodPrefix k m ∩ {ω | Y (m + 1) ω = c}
    have hS_meas : ∀ n : ℕ, Measurable (fun ω ↦ S ω n) := fun n ↦
      measurable_cumSum n fun j hj ↦ h.2.2.2.1 j (Finset.mem_Icc.mp hj).1
    have hVC_meas : ∀ m : ℕ, Measurable (fun ω ↦ visitCount ω m) := by
      intro m
      have heq : (fun ω ↦ visitCount ω m) = fun ω ↦
          ∑ n ∈ Finset.Icc (N₀ + 1) m, if S ω n = (M : ℝ) then 1 else 0 := by
        ext ω
        simp only [visitCount, Finset.card_filter]
      rw [heq]
      refine Finset.measurable_sum _ fun n _ ↦ ?_
      exact Measurable.ite ((hS_meas n) (measurableSet_singleton (M : ℝ)))
        measurable_const measurable_const
    have hGP_meas : ∀ k m : ℕ, MeasurableSet (GoodPrefix k m) := by
      intro k m
      by_cases hm : N₀ + 1 ≤ m
      · have heq : GoodPrefix k m =
            (⋂ n ∈ Finset.Icc N₀ m, {ω | 0 ≤ c * (S ω n - (M : ℝ))}) ∩
            {ω | S ω m = (M : ℝ)} ∩
            {ω | visitCount ω m = k} ∩
            (⋂ n ∈ Finset.Icc (N₀ + 1) m, ({ω | S ω n = (M : ℝ)}ᶜ ∪ {ω | E (X n ω)})) := by
          ext ω
          simp only [GoodPrefix, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
            Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or, hm, true_and]
          tauto
        rw [heq]
        refine (((MeasurableSet.biInter (Finset.Icc N₀ m).countable_toSet fun n _ ↦ ?_).inter
          ((hS_meas m) (measurableSet_singleton (M : ℝ)))).inter
          ((hVC_meas m) (measurableSet_singleton k))).inter
          (MeasurableSet.biInter (Finset.Icc (N₀ + 1) m).countable_toSet fun n hn ↦ ?_)
        · have hfn : Measurable fun ω ↦ c * (S ω n - (M : ℝ)) :=
            measurable_const.mul ((hS_meas n).sub measurable_const)
          exact hfn measurableSet_Ici
        · have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
          exact ((hS_meas n) (measurableSet_singleton (M : ℝ))).compl.union
            ((h.2.2.1 n hn1) hE_meas)
      · have hemp : GoodPrefix k m = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hm hω.1
        rw [hemp]
        exact MeasurableSet.empty
    have hSE_meas : ∀ k m : ℕ, MeasurableSet (StepEvent k m) := fun k m ↦
      (hGP_meas k m).inter ((h.2.2.2.1 (m + 1) (by omega)) (measurableSet_singleton c))
    have hGP_disj : ∀ k : ℕ, Pairwise (Function.onFun Disjoint (GoodPrefix k)) := by
      intro k
      have hlt_disj : ∀ {a b : ℕ}, a < b → Disjoint (GoodPrefix k a) (GoodPrefix k b) := by
        intro a b hlt
        rw [Set.disjoint_left]
        intro ω hω₁ hω₂
        let s₁ := (Finset.Icc (N₀ + 1) a).filter fun n ↦ S ω n = (M : ℝ)
        let s₂ := (Finset.Icc (N₀ + 1) b).filter fun n ↦ S ω n = (M : ℝ)
        have hsub_s : s₁ ⊂ s₂ := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset_filter _
            (Finset.Icc_subset_Icc_right hlt.le))]
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hω₂.1, le_rfl⟩, hω₂.2.2.1⟩, ?_⟩
          intro hb
          have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
          omega
        have hcard := Finset.card_lt_card hsub_s
        have hc1 : s₁.card = k := hω₁.2.2.2.1
        have hc2 : s₂.card = k := hω₂.2.2.2.1
        omega
      intro m₁ m₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hlt_disj hlt
      · exact (hlt_disj hlt).symm
    have hSE_disj : ∀ k : ℕ, Pairwise (Function.onFun Disjoint (StepEvent k)) := fun k m₁ m₂ hne ↦
      (hGP_disj k hne).mono Set.inter_subset_left Set.inter_subset_left
    have hEvent_sub : ∀ k ≥ 1, Event N₀ M ⊆ ⋃ m : ℕ, StepEvent k m := by
      classical
      intro k hk ω hω
      obtain ⟨hS_ge, hS_inf, hY_good⟩ := hω
      obtain ⟨t, ht_sub, ht_card⟩ := hS_inf.exists_subset_card_eq k
      let L : ℕ := t.sup id
      have hk_L : k ≤ visitCount ω L := by
        rw [← ht_card]
        refine Finset.card_le_card fun n hn ↦ ?_
        have hmem := ht_sub (Finset.mem_coe.mpr hn)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hmem.1, Finset.le_sup (f := id) hn⟩, hmem.2⟩
      have hex : ∃ m : ℕ, N₀ + 1 ≤ m ∧ k ≤ visitCount ω m := ⟨L, ?_, hk_L⟩
      · let m := Nat.find hex
        have hm_spec := Nat.find_spec hex
        have hm1 : N₀ + 1 ≤ m := hm_spec.1
        have hm_ge : k ≤ visitCount ω m := hm_spec.2
        have hIcc_ins : Finset.Icc (N₀ + 1) m = insert m (Finset.Icc (N₀ + 1) (m - 1)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hm_card_eq : visitCount ω m = k ∧ S ω m = (M : ℝ) := by
          by_cases hm_base : m = N₀ + 1
          · have hIcc_eq : Finset.Icc (N₀ + 1) m = {m} := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
            have hle1 : visitCount ω m ≤ 1 := by
              dsimp only [visitCount]; rw [hIcc_eq]
              exact (Finset.card_filter_le _ _).trans (by simp)
            have hvc1 : visitCount ω m = 1 := by omega
            have hm_mem : m ∈ (Finset.Icc (N₀ + 1) m).filter fun n ↦ S ω n = (M : ℝ) := by
              rw [hIcc_eq]
              by_contra hnot
              have hemp : ({m} : Finset ℕ).filter (fun n ↦ S ω n = (M : ℝ)) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun n hn ↦ by
                  rw [Finset.mem_singleton.mp hn]; exact fun hSm ↦ hnot (by simpa)
              dsimp only [visitCount] at hvc1
              rw [hIcc_eq, hemp, Finset.card_empty] at hvc1
              omega
            exact ⟨by omega, (Finset.mem_filter.mp hm_mem).2⟩
          · have hprev_lt : visitCount ω (m - 1) < k := by
              by_contra hge_prev
              push Not at hge_prev
              exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, hge_prev⟩
            have hnot_mem : m ∉ (Finset.Icc (N₀ + 1) (m - 1)).filter fun n ↦ S ω n = (M : ℝ) := by
              intro hmem
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
              omega
            by_cases hSm : S ω m = (M : ℝ)
            · have hvc_succ : visitCount ω m = visitCount ω (m - 1) + 1 := by
                dsimp only [visitCount]
                rw [hIcc_ins, Finset.filter_insert, ite_eq_left hSm,
                  Finset.card_insert_of_notMem hnot_mem]
              exact ⟨by omega, hSm⟩
            · have hvc_eq : visitCount ω m = visitCount ω (m - 1) := by
                dsimp only [visitCount]
                rw [hIcc_ins, Finset.filter_insert, ite_eq_right hSm]
              omega
        refine Set.mem_iUnion.mpr ⟨m, ⟨hm1, fun n hn ↦ hS_ge n (Finset.mem_Icc.mp hn).1,
          hm_card_eq.2, hm_card_eq.1, fun n hn hSn ↦ ?_⟩, ?_⟩
        · obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn
          have hprev_ge := hS_ge (n - 1) (by omega)
          have hstep_sum : S ω n = S ω (n - 1) + Y n ω := by
            have h0 := cumSum_succ (fun j ↦ Y j ω) (n - 1)
            rwa [Nat.sub_add_cancel (by omega)] at h0
          have hY_neg : Y n ω = -c := by
            refine pmOne_sign_forced (c := -c)
              (by rcases hc with rfl | rfl <;> [right; left] <;> norm_num)
              (h.2.2.2.2.1 n (by omega) ω) ?_
            have : S ω (n - 1) - (M : ℝ) = -Y n ω := by linarith
            rw [this] at hprev_ge
            linarith
          exact hY_good n (by omega) hY_neg
        · have hnext_ge := hS_ge (m + 1) (by omega)
          have hstep_sum : S ω (m + 1) = S ω m + Y (m + 1) ω :=
            cumSum_succ (fun j ↦ Y j ω) m
          refine pmOne_sign_forced hc (h.2.2.2.2.1 (m + 1) (by omega) ω) ?_
          have : S ω (m + 1) - (M : ℝ) = Y (m + 1) ω := by linarith [hm_card_eq.2]
          rwa [this] at hnext_ge
      · obtain ⟨n₀, hn₀⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
        have hmem := ht_sub (Finset.mem_coe.mpr hn₀)
        exact hmem.1.trans (Finset.le_sup (f := id) hn₀)
    have hStep_union : ∀ k ≥ 1,
        (⋃ m : ℕ, GoodPrefix (k + 1) m) ⊆ ⋃ m' : ℕ, StepEvent k m' := by
      intro k hk ω hω
      obtain ⟨m, hω_gp⟩ := Set.mem_iUnion.mp hω
      obtain ⟨hm1, hS_ge, hSm, hvc, hE_good⟩ := hω_gp
      let s := (Finset.Icc (N₀ + 1) (m - 1)).filter fun n ↦ S ω n = (M : ℝ)
      have hIcc_ins : Finset.Icc (N₀ + 1) m = insert m (Finset.Icc (N₀ + 1) (m - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_mem : m ∉ s := fun hmem ↦ by
        have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
        omega
      have hs_card : s.card = k := by
        have hvc' : ((Finset.Icc (N₀ + 1) m).filter fun n ↦ S ω n = (M : ℝ)).card = k + 1 := hvc
        rw [hIcc_ins, Finset.filter_insert, ite_eq_left hSm,
          Finset.card_insert_of_notMem hnot_mem] at hvc'
        omega
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
      let m_prev := s.max' hs_ne
      have hm_prev_mem : m_prev ∈ s := Finset.max'_mem s hs_ne
      have hm_prev_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_prev_mem).1
      have hSm_prev : S ω m_prev = (M : ℝ) := (Finset.mem_filter.mp hm_prev_mem).2
      have hvc_prev : visitCount ω m_prev = k := by
        have hfilter_eq : (Finset.Icc (N₀ + 1) m_prev).filter (fun n ↦ S ω n = (M : ℝ)) = s := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_Icc, s]
          constructor
          · rintro ⟨⟨hn1, hnm⟩, hSn⟩
            exact ⟨⟨hn1, by omega⟩, hSn⟩
          · rintro ⟨⟨hn1, hnm⟩, hSn⟩
            exact ⟨⟨hn1, Finset.le_max' s n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnm⟩,
              hSn⟩)⟩, hSn⟩
        dsimp only [visitCount]
        rw [hfilter_eq, hs_card]
      have hY_next : Y (m_prev + 1) ω = c := by
        have hge := hS_ge (m_prev + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hstep_sum : S ω (m_prev + 1) = S ω m_prev + Y (m_prev + 1) ω :=
          cumSum_succ (fun j ↦ Y j ω) m_prev
        refine pmOne_sign_forced hc (h.2.2.2.2.1 (m_prev + 1) (by omega) ω) ?_
        have : S ω (m_prev + 1) - (M : ℝ) = Y (m_prev + 1) ω := by linarith [hSm_prev]
        rwa [this] at hge
      refine Set.mem_iUnion.mpr ⟨m_prev, ⟨hm_prev_Icc.1,
        fun n hn ↦ hS_ge n (Finset.mem_Icc.mp hn |> fun ⟨h1, h2⟩ ↦
          Finset.mem_Icc.mpr ⟨h1, by omega⟩),
        hSm_prev, hvc_prev,
        fun n hn hSn ↦ hE_good n (Finset.mem_Icc.mp hn |> fun ⟨h1, h2⟩ ↦
          Finset.mem_Icc.mpr ⟨h1, by omega⟩) hSn⟩, hY_next⟩
    have hStep_bound : ∀ k ≥ 1, ∀ m : ℕ,
        P (StepEvent (k + 1) m) ≤ ENNReal.ofReal r * P (GoodPrefix (k + 1) m) := by
      intro k hk m
      by_cases hm : N₀ + 1 ≤ m
      · refine prob_prefix_inter_step_le h (by omega : 1 ≤ m) (A := GoodPrefix (k + 1) m)
          ?_ hc hr0 ?_
        · have hdet_half : ∀ ω₁ ω₂, (∀ j ∈ Finset.Icc 1 m, Y j ω₁ = Y j ω₂) →
              ω₁ ∈ GoodPrefix (k + 1) m → ω₂ ∈ GoodPrefix (k + 1) m := by
            intro ω₁ ω₂ hYeq ⟨hm₁, hge₁, hSm₁, hvc₁, hE₁⟩
            have hS_eq : ∀ n ≤ m, S ω₁ n = S ω₂ n := fun n hn ↦
              cumSum_congr fun j hj ↦ hYeq j (Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hn⟩)
            have hvc_eq : visitCount ω₂ m = visitCount ω₁ m := by
              dsimp only [visitCount]
              congr 1
              refine Finset.filter_congr fun n hn ↦ ?_
              rw [hS_eq n (Finset.mem_Icc.mp hn).2]
            refine ⟨hm₁, fun n hn ↦ ?_, ?_, hvc_eq.trans hvc₁, fun n hn hSn ↦ ?_⟩
            · rw [← hS_eq n (Finset.mem_Icc.mp hn).2]
              exact hge₁ n hn
            · rw [← hS_eq m le_rfl]
              exact hSm₁
            · obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn
              have hX_eq : X n ω₁ = X n ω₂ :=
                X_eq_of_prefix_eq h (by omega) (by omega) hYeq
              rw [← hX_eq]
              refine hE₁ n hn ?_
              rwa [hS_eq n hnm]
          intro ω₁ ω₂ hYeq
          exact ⟨hdet_half ω₁ ω₂ hYeq, hdet_half ω₂ ω₁ fun j hj ↦ (hYeq j hj).symm⟩
        · intro ω hω
          obtain ⟨_, _, hSm, hvc, hE_good⟩ := hω
          let s := (Finset.Icc (N₀ + 1) (m - 1)).filter fun n ↦ S ω n = (M : ℝ)
          have hIcc_ins : Finset.Icc (N₀ + 1) m = insert m (Finset.Icc (N₀ + 1) (m - 1)) := by
            ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot_mem : m ∉ s := fun hmem ↦ by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
            omega
          have hs_card : s.card = k := by
            have hvc' : ((Finset.Icc (N₀ + 1) m).filter fun n ↦ S ω n = (M : ℝ)).card = k + 1 :=
              hvc
            rw [hIcc_ins, Finset.filter_insert, ite_eq_left hSm,
              Finset.card_insert_of_notMem hnot_mem] at hvc'
            omega
          have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
          let m_prev := s.max' hs_ne
          have hm_prev_mem : m_prev ∈ s := Finset.max'_mem s hs_ne
          have hm_prev_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_prev_mem).1
          have hSm_prev : S ω m_prev = (M : ℝ) := (Finset.mem_filter.mp hm_prev_mem).2
          have hy_pm : ∀ j ∈ Finset.Icc (m_prev + 1) m, Y j ω = 1 ∨ Y j ω = -1 := fun j hj ↦
            h.2.2.2.2.1 j (by have := (Finset.mem_Icc.mp hj).1; omega) ω
          have hbal : HasBalance (fun j ↦ Y j ω) m m_prev :=
            (hasBalance_iff_cumSum_eq (by omega) hy_pm).mpr (hSm_prev.trans hSm.symm)
          have hle_τ : m_prev ≤ langlieTau (fun j ↦ Y j ω) m :=
            le_langlieTau_of_hasBalance (by omega) (by omega) hbal
          have hτ_pos : 0 < langlieTau (fun j ↦ Y j ω) m := by omega
          have hτ_lt : langlieTau (fun j ↦ Y j ω) m < m := langlieTau_lt _ (by omega)
          have hτ_bal : HasBalance (fun j ↦ Y j ω) m (langlieTau (fun j ↦ Y j ω) m) :=
            hasBalance_of_langlieTau_pos hτ_pos
          have hy_τ : ∀ j ∈ Finset.Icc (langlieTau (fun j ↦ Y j ω) m + 1) m,
              Y j ω = 1 ∨ Y j ω = -1 := fun j hj ↦
            h.2.2.2.2.1 j (by have := (Finset.mem_Icc.mp hj).1; omega) ω
          have hSτ : S ω (langlieTau (fun j ↦ Y j ω) m) = (M : ℝ) :=
            ((hasBalance_iff_cumSum_eq hτ_lt.le hy_τ).mp hτ_bal).trans hSm
          have hτ_mem : langlieTau (fun j ↦ Y j ω) m ∈ s :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hSτ⟩
          have hτ_eq : langlieTau (fun j ↦ Y j ω) m = m_prev :=
            le_antisymm (Finset.le_max' s _ hτ_mem) hle_τ
          have hrec := (h.2.2.2.2.2.1 ω).2 m (by omega)
          dsimp only at hrec
          rw [ite_eq_left hτ_pos, hτ_eq] at hrec
          have hE_prev : E (X m_prev ω) :=
            hE_good m_prev (Finset.mem_Icc.mpr ⟨hm_prev_Icc.1, by omega⟩) hSm_prev
          have hE_m : E (X m ω) :=
            hE_good m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hSm
          have hE_next : E (X (m + 1) ω) := by
            rw [hrec]
            exact hE_mid _ _ hE_prev hE_m
          exact hE_prob _ hE_next
      · have hemp : GoodPrefix (k + 1) m = ∅ := Set.eq_empty_of_forall_notMem fun ω hω ↦ hm hω.1
        have hemp2 : StepEvent (k + 1) m = ∅ := by simp [StepEvent, hemp]
        rw [hemp, hemp2, measure_empty, mul_zero]
    have hU_bound : ∀ k ≥ 1, P (⋃ m : ℕ, StepEvent k m) ≤ (ENNReal.ofReal r) ^ (k - 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        simp only [Nat.sub_self, pow_zero]
        exact prob_le_one
      | succ k hk ih =>
        have hstep1 : P (⋃ m : ℕ, StepEvent (k + 1) m) = ∑' m : ℕ, P (StepEvent (k + 1) m) :=
          measure_iUnion (hSE_disj (k + 1)) (hSE_meas (k + 1))
        have hstep2 : ∑' m : ℕ, P (StepEvent (k + 1) m) ≤
            ∑' m : ℕ, ENNReal.ofReal r * P (GoodPrefix (k + 1) m) :=
          tsum_le_tsum (fun m ↦ hStep_bound k hk m)
        have hstep3 : ∑' m : ℕ, ENNReal.ofReal r * P (GoodPrefix (k + 1) m) =
            ENNReal.ofReal r * P (⋃ m : ℕ, GoodPrefix (k + 1) m) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion (hGP_disj (k + 1)) (hGP_meas (k + 1))]
        have hstep4 : ENNReal.ofReal r * P (⋃ m : ℕ, GoodPrefix (k + 1) m) ≤
            ENNReal.ofReal r * P (⋃ m' : ℕ, StepEvent k m') :=
          mul_le_mul_of_nonneg_left (measure_mono (hStep_union k hk)) bot_le
        have hstep5 : ENNReal.ofReal r * P (⋃ m' : ℕ, StepEvent k m') ≤
            ENNReal.ofReal r * (ENNReal.ofReal r) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left ih bot_le
        have hpow : ENNReal.ofReal r * (ENNReal.ofReal r) ^ (k - 1) = (ENNReal.ofReal r) ^ k := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
          simp only [Nat.add_sub_cancel, pow_succ']
        simpa only [Nat.add_sub_cancel] using
          hstep1.le.trans (hstep2.trans (hstep3.le.trans (hstep4.trans (hstep5.trans_eq hpow))))
    have hpow_bound : ∀ k : ℕ, P (Event N₀ M) ≤ (ENNReal.ofReal r) ^ k := fun k ↦
      (measure_mono (hEvent_sub (k + 1) (by omega))).trans (hU_bound (k + 1) (by omega))
    have htend : Tendsto (fun k : ℕ ↦ (ENNReal.ofReal r) ^ k) Filter.atTop (nhds 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.ofReal_lt_one.mpr hr1)
    exact le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hpow_bound))
  have hBdd_sub : {ω | ∃ M : ℝ, ∀ n ≥ 1, |S ω n| ≤ M} ⊆
      Null ∪ ⋃ (N₀ : ℕ) (M : ℤ), Event N₀ M := by
    intro ω hω
    by_cases hN : ω ∈ Null
    · exact Or.inl hN
    · exact Or.inr (hsub ⟨hω, hN⟩)
  refine measure_mono_null hBdd_sub ?_
  rw [measure_union_null_iff.mpr ⟨hNull, measure_iUnion_null fun N₀ ↦ measure_iUnion_null fun M ↦
    hEvent_null N₀ M⟩]

/-- **Theorem 3.1, Unconditional Non-Convergence**: for every Langlie
procedure `(X, Y)` with arbitrary sensitivity cumulative distribution function `F` and bounds
`a < b`, every interior quantile level `q ∈ (0, 1)`, and every point `ξ` in the closed quantile
interval `[genInvCdf F q, upperInvCdf F q]` with `a < ξ < b`, the sequence `(X n)` converges to
`ξ` with probability `0`. -/
theorem langlie_tendsto_mem_quantileInterval_prob_zero {Ω : Type*} [MeasurableSpace Ω]
    {a b : ℝ} {F : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {q ξ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hξ_mem : ξ ∈ Set.Icc (genInvCdf F q) (upperInvCdf F q)) (haξ : a < ξ) (hξb : ξ < b) :
    P {ω | Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds ξ)} = 0 := by
  have hF : IsCdf F := h.2.1
  let T : Set Ω := {ω | Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds ξ)}
  let Bdd : Set Ω := {ω | ∃ M : ℝ, ∀ n ≥ 1, |cumSum (fun k ↦ Y k ω) n| ≤ M}
  have hT_sub_Bdd : T ⊆ Bdd := by
    intro ω hω
    have hy : ∀ k ≥ 1, Y k ω = 1 ∨ Y k ω = -1 := fun k hk ↦ h.2.2.2.2.1 k hk ω
    have hfin := tendsto_imp_finite_langlieTau_eq_zero haξ hξb (h.2.2.2.2.2.1 ω) hy hω
    exact (finite_langlieTau_eq_zero_iff_bdd_cumSum hy).mp hfin
  by_cases hA : ∀ x < ξ, F x = 0
  · refine measure_mono_null hT_sub_Bdd ?_
    have hq_le : q ≤ F ξ := (hF.genInvCdf_le_iff hq0 hq1).mp hξ_mem.1
    refine prob_bdd_cumSum_eq_zero_of_one_sided h (c := -1) (r := 1 - q) (Or.inr rfl)
      (by linarith) (by linarith) (fun x ↦ ξ ≤ x) measurableSet_Ici
      (fun _ _ hx₁ hx₂ ↦ by linarith) ?_ ?_
    · intro m hm
      have hneg : -(-1 : ℝ) = 1 := by norm_num
      rw [hneg]
      simpa only [not_le] using
        prob_eq_zero_of_cdf_const h (c := 1) (v := 0) (Or.inl rfl) (by simp) hA m hm
    · intro x hx
      have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte]
      have hqx : q ≤ F x := hq_le.trans (hF.monotone hx)
      linarith
  · by_cases hB : F ξ = 1
    · refine measure_mono_null hT_sub_Bdd ?_
      have hFx_le : ∀ x < ξ, F x ≤ q := by
        intro x hx
        have hx_lt : x < upperInvCdf F q := hx.trans_le hξ_mem.2
        rw [upperInvCdf_apply] at hx_lt
        obtain ⟨z, hz_mem, hxz⟩ := exists_lt_of_lt_csSup (hF.nonempty_preimage_Iic hq0) hx_lt
        exact (hF.monotone hxz.le).trans hz_mem
      refine prob_bdd_cumSum_eq_zero_of_one_sided h (c := 1) (r := q) (Or.inl rfl)
        hq0.le hq1 (fun x ↦ x < ξ) measurableSet_Iio (fun _ _ hx₁ hx₂ ↦ by linarith) ?_ ?_
      · intro m hm
        have hE : ∀ x : ℝ, ξ ≤ x → F x = 1 := fun x hx ↦
          le_antisymm (hF.le_one x) (hB ▸ hF.monotone hx)
        simpa only [not_lt] using
          prob_eq_zero_of_cdf_const h (c := -1) (v := 1) (Or.inr rfl)
            (by simp [show (-1 : ℝ) ≠ 1 by norm_num]) hE m hm
      · intro x hx
        simp only [↓reduceIte]
        exact hFx_le x hx
    · -- Case C: `∃ x₀ < ξ, 0 < F x₀` and `F ξ < 1`
      push Not at hA
      obtain ⟨x₀, hx₀_lt, hx₀_ne⟩ := hA
      have hx₀_pos : 0 < F x₀ := lt_of_le_of_ne (hF.nonneg x₀) (Ne.symm hx₀_ne)
      have hFξ_lt : F ξ < 1 := lt_of_le_of_ne (hF.le_one ξ) hB
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hF.continuousWithinAt_Ici ξ)
        ((1 - F ξ) / 2) (by linarith)
      let x₁ : ℝ := ξ + δ / 2
      have hx₁_gt : ξ < x₁ := by dsimp only [x₁]; linarith
      have hx₁_lt : F x₁ < 1 := by
        have hmem : x₁ ∈ Set.Ici ξ := le_of_lt hx₁_gt
        have hdist : dist x₁ ξ < δ := by
          rw [Real.dist_eq, abs_of_pos (by dsimp only [x₁]; linarith)]
          dsimp only [x₁]; linarith
        have hFdist := hδ hmem hdist
        rw [Real.dist_eq] at hFdist
        linarith [(abs_lt.mp hFdist).2]
      let p : ℝ := min (F x₀ / 2) (min ((1 - F x₁) / 2) (1 / 4))
      have hp0 : 0 < p := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
      have hp12 : p < 1 / 2 :=
        (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
      have hp_left : p ≤ F x₀ := (min_le_left _ _).trans (by linarith)
      have hp_right : F x₁ ≤ 1 - p := by
        have hle : p ≤ (1 - F x₁) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      let TailBdd : ℕ → Set Ω := fun N ↦
        {ω | ∀ n ≥ N,
          p ≤ langlieCondProb a b F n (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω) ∧
            langlieCondProb a b F n (fun i : Fin (n + 1) ↦ Y (i.1 + 1) ω) ≤ 1 - p} ∩ Bdd
      have hT_sub_union : T ⊆ ⋃ N : ℕ, TailBdd N := by
        intro ω hω
        have hω_bdd : ω ∈ Bdd := hT_sub_Bdd hω
        have hX_mem : ∀ᶠ n in Filter.atTop, X n ω ∈ Set.Ioo x₀ x₁ :=
          hω.eventually (Ioo_mem_nhds hx₀_lt hx₁_gt)
        obtain ⟨N, hN⟩ := eventually_atTop.mp hX_mem
        refine Set.mem_iUnion.mpr ⟨N, fun n hn ↦ ?_, hω_bdd⟩
        have hn2 : N ≤ n + 2 := by omega
        have hIoo := hN (n + 2) hn2
        rw [(h.2.2.2.2.2.1 ω).langlieCondProb_eq F n]
        exact ⟨hp_left.trans (hF.monotone hIoo.1.le), (hF.monotone hIoo.2.le).trans hp_right⟩
      refine measure_mono_null hT_sub_union (measure_iUnion_null fun N ↦ ?_)
      exact prob_bounded_and_tail_condProb_eq_zero h.to_isBinaryConditionalProcess N hp0 hp12

/-- Non-convergence of the Langlie inputs `(X n)` to the lower generalized quantile `genInvCdf F q`
for every `q ∈ (0, 1)` with `a < genInvCdf F q < b`. -/
theorem langlie_tendsto_quantile_prob_zero {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {F : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (haq : a < genInvCdf F q) (hqb : genInvCdf F q < b) :
    P {ω | Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds (genInvCdf F q))} = 0 :=
  langlie_tendsto_mem_quantileInterval_prob_zero h hq0 hq1
    ⟨le_rfl, h.2.1.genInvCdf_le_upperInvCdf hq0 hq1⟩ haq hqb

/-- Real-valued probability version of `langlie_tendsto_quantile_prob_zero`. -/
theorem langlie_tendsto_quantile_probReal_zero {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {F : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (haq : a < genInvCdf F q) (hqb : genInvCdf F q < b) :
    P.real {ω | Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds (genInvCdf F q))} = 0 := by
  rw [measureReal_def, langlie_tendsto_quantile_prob_zero h hq0 hq1 haq hqb, ENNReal.toReal_zero]

/-- Non-convergence of the Langlie inputs `(X n)` to the upper generalized quantile
`upperInvCdf F q` for every `q ∈ (0, 1)` with `a < upperInvCdf F q < b`. -/
theorem langlie_tendsto_upperQuantile_prob_zero {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {F : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (haq : a < upperInvCdf F q) (hqb : upperInvCdf F q < b) :
    P {ω | Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds (upperInvCdf F q))} = 0 :=
  langlie_tendsto_mem_quantileInterval_prob_zero h hq0 hq1
    ⟨h.2.1.genInvCdf_le_upperInvCdf hq0 hq1, le_rfl⟩ haq hqb

/-- Non-convergence of the Langlie inputs `(X n)` to the median `genInvCdf F (1 / 2)` whenever
`a < genInvCdf F (1 / 2) < b`. -/
theorem langlie_tendsto_median_prob_zero {Ω : Type*} [MeasurableSpace Ω] {a b : ℝ}
    {F : ℝ → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ}
    (h : IsLanglieProcedure a b F P X Y)
    (ham : a < genInvCdf F (1 / 2)) (hmb : genInvCdf F (1 / 2) < b) :
    P {ω | Filter.Tendsto (fun n ↦ X n ω) Filter.atTop (nhds (genInvCdf F (1 / 2)))} = 0 :=
  langlie_tendsto_quantile_prob_zero h (by norm_num) (by norm_num) ham hmb

end NonConvergence

/-! ### 2. Probit Model and Figure 1 Intended-Domain Witness -/

section ProbitModel

private lemma probit_eq_comp_sub_div (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    (fun x : ℝ ↦ cdf (gaussianReal 0 1) (α + β * x)) =
      fun x ↦ cdf (gaussianReal 0 1) ((x - (-α / β)) / (1 / β)) := by
  ext x
  congr 1
  field_simp [hβ.ne']
  ring

/-- For any location `α : ℝ` and positive scale `0 < β`, the probit regression response curve
`x ↦ cdf (gaussianReal 0 1) (α + β * x)` satisfies `IsCdf`. -/
theorem isCdf_probit (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsCdf (fun x ↦ cdf (gaussianReal 0 1) (α + β * x)) := by
  rw [probit_eq_comp_sub_div α hβ]
  exact (isCdf_cdf (gaussianReal 0 1)).comp_sub_div (-α / β) (one_div_pos.mpr hβ)

/-- The median (`q = 1 / 2`) of the probit regression distribution `x ↦ Φ(α + β * x)` with `0 < β`
equals `-α / β`. -/
theorem genInvCdf_probit_half (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    genInvCdf (fun x ↦ cdf (gaussianReal 0 1) (α + β * x)) (1 / 2) = -α / β := by
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hgen0 : genInvCdf (cdf (gaussianReal 0 1)) (1 / 2) = 0 := by
    rw [← hcdf0]
    exact (isCdf_cdf (gaussianReal 0 1)).genInvCdf_apply_self_of_strictMono
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) 0
  rw [probit_eq_comp_sub_div α hβ,
    (isCdf_cdf (gaussianReal 0 1)).genInvCdf_comp_sub_div (-α / β)
      (one_div_pos.mpr hβ) (by norm_num) (by norm_num), hgen0]
  ring

/-- Sensitivity cumulative distribution function used in Figure 1 of Christensen (2024):
`probitFig1Cdf x = Φ(3.333 + 9.999 * x)`. -/
noncomputable def probitFig1Cdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (3.333 + 9.999 * x)

/-- Definitional unfolding of `Papers.arxiv_2407_11725.probitFig1Cdf`. -/
theorem probitFig1Cdf_def (x : ℝ) :
    probitFig1Cdf x = cdf (gaussianReal 0 1) (3.333 + 9.999 * x) := rfl

/-- `probitFig1Cdf` satisfies `IsCdf`. -/
theorem isCdf_probitFig1Cdf : IsCdf probitFig1Cdf :=
  isCdf_probit 3.333 (by norm_num)

/-- The median of `probitFig1Cdf` equals `-1 / 3`. -/
theorem genInvCdf_probitFig1Cdf_half : genInvCdf probitFig1Cdf (1 / 2) = -1 / 3 := by
  rw [show probitFig1Cdf = fun x ↦ cdf (gaussianReal 0 1) (3.333 + 9.999 * x) from
    funext probitFig1Cdf_def, genInvCdf_probit_half 3.333 (by norm_num)]
  norm_num

/-- Non-vacuity witness on the Figure 1 probit setup (`(a, b) = (-3 / 2, 3 / 2)`,
`F(x) = Φ(3.333 + 9.999 * x)`): there exists a genuine Langlie procedure on `uniformSeqMeasure`
whose inputs converge to the median `-1 / 3` with probability `0`. -/
theorem exists_langlie_probitFig1_nonConvergence :
    ∃ (X Y : ℕ → (ℕ → ℝ) → ℝ),
      IsLanglieProcedure (-3 / 2) (3 / 2) probitFig1Cdf uniformSeqMeasure X Y ∧
        uniformSeqMeasure {u | Filter.Tendsto (fun n ↦ X n u) Filter.atTop
          (nhds (genInvCdf probitFig1Cdf (1 / 2)))} = 0 := by
  obtain ⟨X, Y, hproc⟩ :=
    exists_isLanglieProcedure (by norm_num : (-3 / 2 : ℝ) < 3 / 2) isCdf_probitFig1Cdf
  refine ⟨X, Y, hproc, langlie_tendsto_median_prob_zero hproc ?_ ?_⟩ <;>
    rw [genInvCdf_probitFig1Cdf_half] <;> norm_num

end ProbitModel

/-! ### 3. Compiling Proof-Step Counterexample Witnesses -/

section ErrataCounterexamples

/-- Unflipped reflected-walk increment `Z̃_n = 2 * 1{U_n ≤ p} - 1` (for `n ≥ 1`, `0` at `n = 0`)
used in the Lemma 3.1 proof text (`main.tex` lines 162–164). -/
noncomputable def unflippedZ (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, u => if u (n + 1) ≤ p then 1 else -1

/-- Value of `Papers.arxiv_2407_11725.unflippedZ` at `n = 0`. -/
@[simp]
theorem unflippedZ_zero (p : ℝ) (u : ℕ → ℝ) : unflippedZ p 0 u = 0 := by rw [unflippedZ]

/-- Value of `Papers.arxiv_2407_11725.unflippedZ` at `n + 1`. -/
@[simp]
theorem unflippedZ_succ (p : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    unflippedZ p (n + 1) u = if u (n + 1) ≤ p then 1 else -1 := by rw [unflippedZ]

/-- Unflipped reflected random walk `B̃` driven by `unflippedZ`. -/
noncomputable def unflippedB (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, u => |unflippedB p (n + 1) u + unflippedZ p (n + 2) u|

/-- Value of `Papers.arxiv_2407_11725.unflippedB` at `n = 0`. -/
@[simp]
theorem unflippedB_zero (p : ℝ) (u : ℕ → ℝ) : unflippedB p 0 u = 0 := by rw [unflippedB]

/-- Value of `Papers.arxiv_2407_11725.unflippedB` at `n = 1`. -/
@[simp]
theorem unflippedB_one (p : ℝ) (u : ℕ → ℝ) : unflippedB p 1 u = 1 := by rw [unflippedB]

/-- Value of `Papers.arxiv_2407_11725.unflippedB` at `n + 2`. -/
@[simp]
theorem unflippedB_succ (p : ℝ) (n : ℕ) (u : ℕ → ℝ) :
    unflippedB p (n + 2) u = |unflippedB p (n + 1) u + unflippedZ p (n + 2) u| := by rw [unflippedB]

/-- Symmetrically thresholded coupled binary process (`f₁ = 1 / 2`, `fSucc _ _ = 1 / 2`) witnessing
the unflipped-coupling discrepancy in Lemma 3.1. -/
noncomputable def unflippedY : ℕ → (ℕ → ℝ) → ℝ :=
  coupledY (1 / 2) (fun _ _ ↦ 1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2407_11725.unflippedY`. -/
theorem unflippedY_def : unflippedY = coupledY (1 / 2) (fun _ _ ↦ 1 / 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2407_11725.unflippedY`. -/
theorem unflippedY_apply (n : ℕ) (u : ℕ → ℝ) :
    unflippedY n u = coupledY (1 / 2) (fun _ _ ↦ 1 / 2) n u := rfl

/-- Cumulative sum process `∑_{k=1}^n unflippedY k u`. -/
noncomputable def unflippedS : ℕ → (ℕ → ℝ) → ℝ :=
  coupledS (1 / 2) (fun _ _ ↦ 1 / 2)

/-- Definitional unfolding of `Papers.arxiv_2407_11725.unflippedS`. -/
theorem unflippedS_def : unflippedS = coupledS (1 / 2) (fun _ _ ↦ 1 / 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2407_11725.unflippedS`. -/
theorem unflippedS_apply (n : ℕ) (u : ℕ → ℝ) :
    unflippedS n u = coupledS (1 / 2) (fun _ _ ↦ 1 / 2) n u := rfl

/-- Counterexample for Lemma 3.1 proof (`main.tex` lines 162–164): without the sign-flip on
`S_n < 0`, the symmetrically thresholded process `unflippedY` (with `f₁ = 1 / 2`, `fSucc = 1 / 2`,
`p = 1 / 4 < 1 / 2`) satisfies `unflippedB (1 / 4) 2 u = 2 > 0 = |unflippedS 2 u|` on the event
`{u | 1 / 2 < u 1 ∧ u 2 ≤ 1 / 4}` of probability `1 / 8`, so both `unflippedB ≤ |unflippedS|`
at `n = 2` and the running-maximum comparison fail with probability at least `1 / 8`. -/
theorem erratum_unflippedCoupling_fails :
    uniformSeqMeasure {u | unflippedB (1 / 4) 2 u ≤ |unflippedS 2 u|} ≤ 7 / 8 ∧
    uniformSeqMeasure {u | unflippedB (1 / 4) 2 u ≤ |unflippedS 2 u|} ≠ 1 ∧
    uniformSeqMeasure {u | runningMax (unflippedB (1 / 4)) 2 u ≤
      runningMax (fun k u ↦ |unflippedS k u|) 2 u} ≤ 7 / 8 ∧
    uniformSeqMeasure {u | runningMax (unflippedB (1 / 4)) 2 u ≤
      runningMax (fun k u ↦ |unflippedS k u|) 2 u} ≠ 1 := by
  let W : Set (ℕ → ℝ) := {u | 1 / 2 < u 1 ∧ u 2 ≤ 1 / 4}
  have hW_meas : MeasurableSet W :=
    ((measurable_pi_apply 1) measurableSet_Ioi).inter ((measurable_pi_apply 2) measurableSet_Iic)
  have hind_coord : iIndepFun (fun k (u : ℕ → ℝ) ↦ u k) uniformSeqMeasure := by
    rw [uniformSeqMeasure_def]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hind12 : IndepFun (fun u : ℕ → ℝ ↦ u 1) (fun u : ℕ → ℝ ↦ u 2) uniformSeqMeasure :=
    hind_coord.indepFun (by omega)
  have hW_eq : W = (fun u : ℕ → ℝ ↦ u 1) ⁻¹' Set.Ioi (1 / 2) ∩
      (fun u : ℕ → ℝ ↦ u 2) ⁻¹' Set.Iic (1 / 4) := rfl
  have h_coord_Iic : ∀ (k : ℕ) (r : ℝ), r ∈ Set.Icc (0 : ℝ) 1 →
      uniformSeqMeasure ((fun u : ℕ → ℝ ↦ u k) ⁻¹' Set.Iic r) = ENNReal.ofReal r := by
    intro k r hr
    rw [← ofReal_measureReal, ← map_measureReal_apply (measurable_pi_apply k) measurableSet_Iic,
      uniformSeqMeasure_def, Measure.infinitePi_map_eval,
      measureReal_Iic_unitUniformMeasure_of_mem_Icc hr]
  have h1 : uniformSeqMeasure ((fun u : ℕ → ℝ ↦ u 1) ⁻¹' Set.Ioi (1 / 2)) =
      ENNReal.ofReal (1 / 2) := by
    have hcompl : (fun u : ℕ → ℝ ↦ u 1) ⁻¹' Set.Ioi (1 / 2) =
        ((fun u : ℕ → ℝ ↦ u 1) ⁻¹' Set.Iic (1 / 2))ᶜ := by
      ext u; simp
    rw [hcompl, measure_compl ((measurable_pi_apply 1) measurableSet_Iic) (measure_ne_top _ _),
      measure_univ, h_coord_Iic 1 (1 / 2) ⟨by norm_num, by norm_num⟩,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  have h2 : uniformSeqMeasure ((fun u : ℕ → ℝ ↦ u 2) ⁻¹' Set.Iic (1 / 4)) =
      ENNReal.ofReal (1 / 4) :=
    h_coord_Iic 2 (1 / 4) ⟨by norm_num, by norm_num⟩
  have hW_prob : uniformSeqMeasure W = ENNReal.ofReal (1 / 8) := by
    rw [hW_eq, hind12.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi measurableSet_Iic,
      h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hWc_prob : uniformSeqMeasure Wᶜ = 7 / 8 := by
    rw [measure_compl hW_meas (measure_ne_top _ _), measure_univ, hW_prob, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hsub1 : {u | unflippedB (1 / 4) 2 u ≤ |unflippedS 2 u|} ⊆ Wᶜ := by
    intro u hle ⟨hu1, hu2⟩
    change unflippedB (1 / 4) 2 u ≤ |unflippedS 2 u| at hle
    have hY1 : coupledY (1 / 2) (fun _ _ ↦ 1 / 2) 1 u = -1 := by
      rw [coupledY_one, ite_eq_right (not_le_of_gt hu1)]
    have hY2 : coupledY (1 / 2) (fun _ _ ↦ 1 / 2) 2 u = 1 := by
      rw [coupledY_succ, ite_eq_left (hu2.trans (by norm_num))]
    have hS2 : unflippedS 2 u = 0 := by
      rw [unflippedS_apply, coupledS_succ, coupledS_one, hY1, hY2]
      norm_num
    have hB2 : unflippedB (1 / 4) 2 u = 2 := by
      rw [unflippedB_succ, unflippedB_one, unflippedZ_succ, ite_eq_left hu2]
      norm_num
    rw [hB2, hS2] at hle
    norm_num at hle
  have hsub2 : {u | runningMax (unflippedB (1 / 4)) 2 u ≤
      runningMax (fun k u ↦ |unflippedS k u|) 2 u} ⊆ Wᶜ := by
    intro u hle ⟨hu1, hu2⟩
    change runningMax (unflippedB (1 / 4)) 2 u ≤
      runningMax (fun k u ↦ |unflippedS k u|) 2 u at hle
    have hY1 : coupledY (1 / 2) (fun _ _ ↦ 1 / 2) 1 u = -1 := by
      rw [coupledY_one, ite_eq_right (not_le_of_gt hu1)]
    have hY2 : coupledY (1 / 2) (fun _ _ ↦ 1 / 2) 2 u = 1 := by
      rw [coupledY_succ, ite_eq_left (hu2.trans (by norm_num))]
    have hS1 : |unflippedS 1 u| = 1 := by
      rw [unflippedS_apply, coupledS_one, hY1]
      norm_num
    have hS2 : |unflippedS 2 u| = 0 := by
      rw [unflippedS_apply, coupledS_succ, coupledS_one, hY1, hY2]
      norm_num
    have hB2 : unflippedB (1 / 4) 2 u = 2 := by
      rw [unflippedB_succ, unflippedB_one, unflippedZ_succ, ite_eq_left hu2]
      norm_num
    have hmax_B : runningMax (unflippedB (1 / 4)) 2 u = 2 := by
      rw [runningMax_succ _ (by omega), runningMax_one, unflippedB_one, hB2]
      norm_num
    have hmax_S : runningMax (fun k u ↦ |unflippedS k u|) 2 u = 1 := by
      rw [runningMax_succ _ (by omega), runningMax_one, hS1, hS2]
      norm_num
    rw [hmax_B, hmax_S] at hle
    norm_num at hle
  have hm1 : uniformSeqMeasure {u | unflippedB (1 / 4) 2 u ≤ |unflippedS 2 u|} ≤ 7 / 8 :=
    (measure_mono hsub1).trans_eq hWc_prob
  have hm2 : uniformSeqMeasure {u | runningMax (unflippedB (1 / 4)) 2 u ≤
      runningMax (fun k u ↦ |unflippedS k u|) 2 u} ≤ 7 / 8 :=
    (measure_mono hsub2).trans_eq hWc_prob
  have hlt : (7 / 8 : ℝ≥0∞) < 1 := by
    rw [← ENNReal.ofReal_one]
    have h78 : (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
    rw [h78]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
  exact ⟨hm1, (hm1.trans_lt hlt).ne, hm2, (hm2.trans_lt hlt).ne⟩

/-- Counterexample for Theorem 3.1 proof (`main.tex` line 215): for the standard uniform
distribution `F = cdf (uniformMeasure 0 1)` with `(a, b) = (-1, 2)` and median `1 / 2 ∈ (-1, 2)`,
`min {F(a), 1 - F(a), F(b), 1 - F(b)} = 0`, so no `p > 0` strictly below it exists. -/
theorem erratum_min_boundary_cdf_eq_zero :
    let F := cdf (TauCeti.Probability.uniformMeasure 0 1)
    IsCdf F ∧
    genInvCdf F (1 / 2) = 1 / 2 ∧
    (-1 : ℝ) < genInvCdf F (1 / 2) ∧
    genInvCdf F (1 / 2) < 2 ∧
    min (F (-1)) (min (1 - F (-1)) (min (F 2) (1 - F 2))) = 0 := by
  intro F
  have hF : IsCdf F := isCdf_cdf _
  have hF_eval : ∀ x : ℝ, F x = if x ≤ 0 then 0 else if 1 ≤ x then 1 else x := by
    intro x
    simpa only [sub_zero, div_one] using cdf_uniformMeasure (a := 0) (b := 1) zero_lt_one x
  have hmed : genInvCdf F (1 / 2) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · rw [hF.genInvCdf_le_iff (by norm_num) (by norm_num), hF_eval (1 / 2)]
      norm_num
    · by_contra hlt
      push Not at hlt
      have hle : (1 / 2 : ℝ) ≤ F (genInvCdf F (1 / 2)) :=
        (hF.genInvCdf_le_iff (by norm_num) (by norm_num)).mp le_rfl
      rw [hF_eval] at hle
      split_ifs at hle <;> linarith
  have hFa : F (-1) = 0 := by rw [hF_eval]; norm_num
  have hFb : F 2 = 1 := by rw [hF_eval]; norm_num
  refine ⟨hF, hmed, ?_, ?_, ?_⟩
  · rw [hmed]; norm_num
  · rw [hmed]; norm_num
  · rw [hFa, hFb]; norm_num

/-- Counterexample for Step 1 of Theorem 3.1 (`main.tex` lines 211–212): taking only
`ε < min ((ξ - a) / 2) ((b - ξ) / 2)` allows `(a, b, ξ) = (-1, 1, 0)`, `ε = 3 / 8`, and
`xₙ = -5 / 16`, where `|xₙ - ξ| < ε` yet `|(xₙ + b) / 2 - ξ| < ε` and `(1 / 4) * |b - ξ| < ε`. -/
theorem erratum_quarter_gap_lt_eps :
    let a : ℝ := -1
    let b : ℝ := 1
    let ξ : ℝ := 0
    let ε : ℝ := 3 / 8
    let xₙ : ℝ := -5 / 16
    0 < ε ∧
    ε < min ((ξ - a) / 2) ((b - ξ) / 2) ∧
    |xₙ - ξ| < ε ∧
    |(xₙ + b) / 2 - ξ| < ε ∧
    (1 / 4) * |b - ξ| < ε := by
  dsimp only
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2407_11725
