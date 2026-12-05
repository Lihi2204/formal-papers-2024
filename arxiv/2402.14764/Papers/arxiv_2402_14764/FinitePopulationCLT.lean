module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Purevdorj Tuvaandorj, "A Combinatorial
   Central Limit Theorem for Stratified Randomization", arXiv:2402.14764,
   https://arxiv.org/abs/2402.14764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14764.SteinMethod
public import Papers.arxiv_2402_14764.StratifiedPermutation
public import Papers.arxiv_2402_14764.SteinCoupling

/-!
# Finite Population Central Limit Theorem for Stratified Randomization

Formalizes Section 3 (Eqs. 3.1–3.5 and Remark 3.1) and Appendix C (Eqs. C.1–C.3) of
Purevdorj Tuvaandorj's paper on the combinatorial central limit theorem for stratified
randomization, developed under standard Lean axioms:

1. **Stratified finite population parameters (Eq. 3.1)**: `stratumWeight`, `stratumMean`,
   `stratumVar`, `popMean`, `popWeightedVar`, and `popMean_eq_sum_stratumWeight`.
2. **Without-replacement sampling and stratified permutations**: `sampleIndicator`,
   `sum_sampleIndicator`, the hypergeometric realization count `card_realize_sampleIndicator` and
   uniform permutation probability `measureReal_realize_sampleIndicator`, `stratumSampleMean`,
   and `stratifiedSampleMean`.
3. **Madow–Sen bilinear encoding (Eqs. 3.3–3.4)**: `madowB`, `madowC`, `madowBCentered`,
   `madowCCentered`, `madowArray`, double centering `isCenteredStratifiedArray_madowArray`, and
   the linear contrast identity `sum_madowArray_eq_sub_popMean`.
4. **Exact variance identity (Eq. 3.5)**: `stratifiedArrayVar_madowArray`.
5. **Bickel / Liu–Yang Lindeberg condition and finite population CLT (Remark 3.1, Appendix C)**:
   `liuYangWeightSq`, `liuYangLindebergSum`, the Lindeberg domination inequality
   `stratifiedLindebergSum_madowArray_le`, pointwise CDF convergence
   `tendsto_measureReal_Iic_standardizedSampleMean`, and asymptotic normality
   `finitePopulationCLT`.
-/

@[expose] public section

namespace Papers.arxiv_2402_14764

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators Nat ENNReal NNReal Topology

/-! ### 1. Stratified Finite Population Parameters (Eq. 3.1) -/

/-- Stratum weight `p_s = n_s / ∑_{s'} n_{s'}`. -/
noncomputable def stratumWeight {S : ℕ} (n : Fin S → ℕ) (s : Fin S) : ℝ :=
  (n s : ℝ) / ∑ s' : Fin S, (n s' : ℝ)

/-- Definitional unfolding of `stratumWeight`. -/
theorem stratumWeight_def {S : ℕ} (n : Fin S → ℕ) (s : Fin S) :
    stratumWeight n s = (n s : ℝ) / ∑ s' : Fin S, (n s' : ℝ) := rfl

/-- Stratum-specific population mean `\bar{y}_s = n_s⁻¹ ∑_{i=1}^{n_s} y_{si}`. -/
noncomputable def stratumMean {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) : ℝ :=
  (n s : ℝ)⁻¹ * ∑ i : Fin (n s), y s i

/-- Definitional unfolding of `stratumMean`. -/
theorem stratumMean_def {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    stratumMean y s = (n s : ℝ)⁻¹ * ∑ i : Fin (n s), y s i := rfl

/-- Stratum-specific population variance
`v_s^2 = (n_s - 1)⁻¹ ∑_{i=1}^{n_s} (y_{si} - \bar{y}_s)^2`. -/
noncomputable def stratumVar {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) : ℝ :=
  ((n s : ℝ) - 1)⁻¹ * ∑ i : Fin (n s), (y s i - stratumMean y s) ^ 2

/-- Definitional unfolding of `stratumVar`. -/
theorem stratumVar_def {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    stratumVar y s = ((n s : ℝ) - 1)⁻¹ * ∑ i : Fin (n s), (y s i - stratumMean y s) ^ 2 := rfl

/-- Overall finite population mean `\bar{y} = (∑_s n_s)⁻¹ ∑_s ∑_i y_{si}`. -/
noncomputable def popMean {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) : ℝ :=
  (∑ s' : Fin S, (n s' : ℝ))⁻¹ * ∑ s : Fin S, ∑ i : Fin (n s), y s i

/-- Definitional unfolding of `popMean`. -/
theorem popMean_def {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) :
    popMean y = (∑ s' : Fin S, (n s' : ℝ))⁻¹ * ∑ s : Fin S, ∑ i : Fin (n s), y s i := rfl

/-- Decomposition of the population mean as the weighted sum of stratum means (Eq. 3.1). -/
theorem popMean_eq_sum_stratumWeight {S : ℕ} {n : Fin S → ℕ}
    (y : (s : Fin S) → Fin (n s) → ℝ) :
    popMean y = ∑ s : Fin S, stratumWeight n s * stratumMean y s := by
  rw [popMean_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [stratumWeight_def, stratumMean_def, div_eq_inv_mul]
  by_cases hns : n s = 0
  · have hemp : IsEmpty (Fin (n s)) := by rw [hns]; infer_instance
    simp [hns]
  · have hns_ne : (n s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hns
    calc
      (∑ s' : Fin S, (n s' : ℝ))⁻¹ * ∑ i : Fin (n s), y s i =
          (∑ s' : Fin S, (n s' : ℝ))⁻¹ *
            ((n s : ℝ) * ((n s : ℝ)⁻¹ * ∑ i : Fin (n s), y s i)) := by
        rw [← mul_assoc (n s : ℝ), mul_inv_cancel₀ hns_ne, one_mul]
      _ = (∑ s' : Fin S, (n s' : ℝ))⁻¹ * (n s : ℝ) *
            ((n s : ℝ)⁻¹ * ∑ i : Fin (n s), y s i) := by
        ring

/-- Finite-population weighted variance `v^2 = ∑_s p_s^2 v_s^2 (n_s - n_{1s}) / (n_{1s} n_s)`
(Eq. 3.1). -/
noncomputable def popWeightedVar {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) : ℝ :=
  ∑ s : Fin S, (stratumWeight n s) ^ 2 * stratumVar y s *
    (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ)))

/-- Definitional unfolding of `popWeightedVar`. -/
theorem popWeightedVar_def {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) :
    popWeightedVar n n1 y =
      ∑ s : Fin S, (stratumWeight n s) ^ 2 * stratumVar y s *
        (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) := rfl

private lemma totalPopSize_pos {S : ℕ} {n : Fin S → ℕ} (hS : 1 ≤ S) (hn : ∀ s, 2 ≤ n s) :
    0 < ∑ s : Fin S, (n s : ℝ) := by
  have h2S : 2 * S ≤ ∑ s : Fin S, n s := two_mul_le_sum_of_two_le hn
  have hpos : (0 : ℝ) < ((∑ s : Fin S, n s : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < ∑ s, n s)
  simpa [Nat.cast_sum] using hpos

private lemma stratumWeight_nonneg {S : ℕ} (n : Fin S → ℕ) (s : Fin S) :
    0 ≤ stratumWeight n s := by
  rw [stratumWeight_def]
  positivity

private lemma stratumVar_nonneg {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 2 ≤ n s)
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) : 0 ≤ stratumVar y s := by
  rw [stratumVar_def]
  have hns2 : (2 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast hn s
  have hns1 : 0 < (n s : ℝ) - 1 := by linarith
  positivity

/-! ### 2. Without-Replacement Sampling Indicators & Uniform Stratified Permutations -/

/-- Sampling indicator `Z_{sj} ∈ {0, 1}` induced by a stratified permutation `π`: unit `j` in
stratum `s` is sampled iff its preimage `(π_s)⁻¹(j)` lies in `{0, …, n_{1s} - 1}`. -/
def sampleIndicator {S : ℕ} {n : Fin S → ℕ} (n1 : Fin S → ℕ)
    (π : StratifiedPerm n) (s : Fin S) (j : Fin (n s)) : ℝ :=
  if ((π s).symm j).1 < n1 s then 1 else 0

/-- Definitional unfolding of `sampleIndicator`. -/
theorem sampleIndicator_def {S : ℕ} {n : Fin S → ℕ} (n1 : Fin S → ℕ)
    (π : StratifiedPerm n) (s : Fin S) (j : Fin (n s)) :
    sampleIndicator n1 π s j = if ((π s).symm j).1 < n1 s then 1 else 0 := rfl

private lemma card_filter_lt_fin {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card = k := by
  have hbij :
      (Finset.univ.filter fun i : Fin m ↦ i.1 < k).card = (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨⟨a.1, Nat.lt_of_lt_of_le a.2 hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩)
  simpa using hbij

/-- In every stratum `s`, `sampleIndicator` sums to the exact sampled count `n_{1s}`. -/
theorem sum_sampleIndicator {S : ℕ} {n : Fin S → ℕ} {n1 : Fin S → ℕ}
    (hn1 : ∀ s, n1 s ≤ n s) (π : StratifiedPerm n) (s : Fin S) :
    ∑ j : Fin (n s), sampleIndicator n1 π s j = (n1 s : ℝ) := by
  simp_rw [sampleIndicator_def]
  rw [Equiv.sum_comp (π s).symm (fun i : Fin (n s) ↦ if i.1 < n1 s then (1 : ℝ) else 0),
    Finset.sum_boole]
  exact congrArg Nat.cast (card_filter_lt_fin (hn1 s))

private lemma card_filter_not_lt_fin {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ ¬(i.1 < k)).card = m - k := by
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
    (fun i : Fin m ↦ i.1 < k) (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
  rw [card_filter_lt_fin hk] at htot
  omega

private noncomputable def singleStratumSampleEquiv {m k : ℕ} (hk : k ≤ m) (w : Fin m → Fin 2)
    (hw : ∑ j : Fin m, (w j).1 = k) :
    {σ : Equiv.Perm (Fin m) // ∀ j : Fin m, (σ.symm j).1 < k ↔ w j = 1} ≃
      Equiv.Perm (Fin k) × Equiv.Perm (Fin (m - k)) := by
  let P : Fin m → Prop := fun i ↦ i.1 < k
  let Q : Fin m → Prop := fun j ↦ w j = 1
  have hP_card : Fintype.card {i : Fin m // P i} = k := by
    rw [Fintype.card_subtype]
    exact card_filter_lt_fin hk
  have hPn_card : Fintype.card {i : Fin m // ¬P i} = m - k := by
    rw [Fintype.card_subtype]
    exact card_filter_not_lt_fin hk
  have hQ_card : Fintype.card {j : Fin m // Q j} = k := by
    rw [Fintype.card_subtype]
    have hsum : ∑ j : Fin m, (w j).1 = ∑ j : Fin m, if w j = 1 then 1 else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases w j with ⟨_ | _ | _, hlt⟩
      · rfl
      · rfl
      · omega
    rw [hsum, Finset.sum_boole, Nat.cast_id] at hw
    exact hw
  have hQn_card : Fintype.card {j : Fin m // ¬Q j} = m - k := by
    rw [Fintype.card_subtype]
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      Q (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    rw [Fintype.card_subtype] at hQ_card
    omega
  have hiff_eq :
      {σ : Equiv.Perm (Fin m) // ∀ j : Fin m, (σ.symm j).1 < k ↔ w j = 1} ≃
        {σ : Equiv.Perm (Fin m) // ∀ i : Fin m, P i ↔ Q (σ i)} :=
    Equiv.subtypeEquivRight fun σ ↦
      ⟨fun h i ↦ by simpa [P, Q] using h (σ i),
       fun h j ↦ by simpa [P, Q] using h (σ.symm j)⟩
  let eSplit :
      {σ : Equiv.Perm (Fin m) // ∀ i : Fin m, P i ↔ Q (σ i)} ≃
        ({i : Fin m // P i} ≃ {j : Fin m // Q j}) ×
          ({i : Fin m // ¬P i} ≃ {j : Fin m // ¬Q j}) :=
    { toFun := fun σ ↦
        ( { toFun := fun x ↦ ⟨σ.1 x.1, (σ.2 x.1).mp x.2⟩
            invFun := fun y ↦ ⟨σ.1.symm y.1, (σ.2 (σ.1.symm y.1)).mpr (by simpa using y.2)⟩
            left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) },
          { toFun := fun x ↦ ⟨σ.1 x.1, fun hq ↦ x.2 ((σ.2 x.1).mpr hq)⟩
            invFun := fun y ↦
              ⟨σ.1.symm y.1, fun hp ↦ y.2 (by simpa using (σ.2 (σ.1.symm y.1)).mp hp)⟩
            left_inv := fun x ↦ Subtype.ext (σ.1.symm_apply_apply x.1)
            right_inv := fun y ↦ Subtype.ext (σ.1.apply_symm_apply y.1) } )
      invFun := fun p ↦
        ⟨ (Equiv.sumCompl P).symm.trans ((p.1.sumCongr p.2).trans (Equiv.sumCompl Q)),
          fun i ↦ by
            by_cases hp : P i
            · have h1 : (Equiv.sumCompl P).symm i = Sum.inl ⟨i, hp⟩ :=
                (Equiv.sumCompl P).symm_apply_eq.mpr rfl
              simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
                Equiv.sumCompl_apply_inl]
              exact ⟨fun _ ↦ (p.1 ⟨i, hp⟩).2, fun _ ↦ hp⟩
            · have h1 : (Equiv.sumCompl P).symm i = Sum.inr ⟨i, hp⟩ :=
                (Equiv.sumCompl P).symm_apply_eq.mpr rfl
              simp only [Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inr,
                Equiv.sumCompl_apply_inr]
              exact ⟨fun h ↦ absurd h hp, fun hq ↦ absurd hq (p.2 ⟨i, hp⟩).2⟩ ⟩
      left_inv := fun σ ↦ by
        apply Subtype.ext
        ext i
        by_cases hp : P i
        · have h1 : (Equiv.sumCompl P).symm i = Sum.inl ⟨i, hp⟩ :=
            (Equiv.sumCompl P).symm_apply_eq.mpr rfl
          simp [Equiv.trans_apply, h1]
        · have h1 : (Equiv.sumCompl P).symm i = Sum.inr ⟨i, hp⟩ :=
            (Equiv.sumCompl P).symm_apply_eq.mpr rfl
          simp [Equiv.trans_apply, h1]
      right_inv := fun p ↦ by
        ext x <;> simp [Equiv.trans_apply] }
  let eP : {i : Fin m // P i} ≃ Fin k := Fintype.equivFinOfCardEq hP_card
  let ePn : {i : Fin m // ¬P i} ≃ Fin (m - k) := Fintype.equivFinOfCardEq hPn_card
  let eQ : {j : Fin m // Q j} ≃ Fin k := Fintype.equivFinOfCardEq hQ_card
  let eQn : {j : Fin m // ¬Q j} ≃ Fin (m - k) := Fintype.equivFinOfCardEq hQn_card
  exact (hiff_eq.trans eSplit).trans
    ((Equiv.equivCongr eP eQ).prodCongr (Equiv.equivCongr ePn eQn))

private lemma sampleIndicator_eq_iff_fin2 {S : ℕ} {n : Fin S → ℕ} (n1 : Fin S → ℕ)
    (π : StratifiedPerm n) (z : (s : Fin S) → Fin (n s) → Fin 2) (s : Fin S) (j : Fin (n s)) :
    sampleIndicator n1 π s j = ((z s j).1 : ℝ) ↔ (((π s).symm j).1 < n1 s ↔ z s j = 1) := by
  rw [sampleIndicator_def]
  rcases z s j with ⟨_ | _ | _, hlt⟩
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h]
  · omega

/-- For any binary assignment `z` with `∑_j z_{sj} = n_{1s}` in each stratum, the number of
stratified permutations realizing `z` is `∏_s n_{1s}! (n_s - n_{1s})!` (Section 3). -/
theorem card_realize_sampleIndicator {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1 : ∀ s, n1 s ≤ n s) (z : (s : Fin S) → Fin (n s) → Fin 2)
    (hz : ∀ s, ∑ j : Fin (n s), (z s j).1 = n1 s) :
    (Finset.univ.filter fun π : StratifiedPerm n ↦
      ∀ s j, sampleIndicator n1 π s j = ((z s j).1 : ℝ)).card =
      ∏ s : Fin S, (n1 s)! * (n s - n1 s)! := by
  rw [← Fintype.card_subtype]
  have heq_pred :
      {π : StratifiedPerm n // ∀ s j, sampleIndicator n1 π s j = ((z s j).1 : ℝ)} ≃
        {π : StratifiedPerm n // ∀ s j, ((π s).symm j).1 < n1 s ↔ z s j = 1} :=
    Equiv.subtypeEquivRight fun π ↦
      forall₂_congr fun s j ↦ sampleIndicator_eq_iff_fin2 n1 π z s j
  let hpi :
      {π : StratifiedPerm n // ∀ s j, ((π s).symm j).1 < n1 s ↔ z s j = 1} ≃
        ∀ s : Fin S,
          {σ : Equiv.Perm (Fin (n s)) // ∀ j : Fin (n s), (σ.symm j).1 < n1 s ↔ z s j = 1} :=
    { toFun := fun π s ↦ ⟨π.1 s, fun j ↦ π.2 s j⟩
      invFun := fun f ↦ ⟨fun s ↦ (f s).1, fun s j ↦ (f s).2 j⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr (heq_pred.trans hpi), Fintype.card_pi]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fintype.card_congr (singleStratumSampleEquiv (hn1 s) (z s) (hz s)),
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]

/-- Under `uniformStratifiedPermMeasure n`, the sampling indicators `(Z_{sj})` follow the
stratified without-replacement sampling law `∏_s n_{1s}! (n_s - n_{1s})! / n_s!` (Section 3). -/
theorem measureReal_realize_sampleIndicator {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1 : ∀ s, n1 s ≤ n s) (z : (s : Fin S) → Fin (n s) → Fin 2)
    (hz : ∀ s, ∑ j : Fin (n s), (z s j).1 = n1 s) :
    (uniformStratifiedPermMeasure n).real
      {π : StratifiedPerm n | ∀ s j, sampleIndicator n1 π s j = ((z s j).1 : ℝ)} =
      ∏ s : Fin S, ((n1 s)! * (n s - n1 s)! : ℝ) / (n s)! := by
  let E : Set (StratifiedPerm n) :=
    {π : StratifiedPerm n | ∀ s j, sampleIndicator n1 π s j = ((z s j).1 : ℝ)}
  have hmeas : MeasurableSet E := trivial
  rw [← MeasureTheory.integral_indicator_one hmeas, integral_uniformStratifiedPermMeasure,
    card_stratifiedPerm]
  have hsum :
      (∑ π : StratifiedPerm n, E.indicator (1 : StratifiedPerm n → ℝ) π) =
        ((Finset.univ.filter fun π : StratifiedPerm n ↦
          ∀ s j, sampleIndicator n1 π s j = ((z s j).1 : ℝ)).card : ℝ) := by
    simp_rw [Set.indicator_apply, Pi.one_apply]
    rw [Finset.sum_boole]
    rfl
  rw [hsum, card_realize_sampleIndicator hn1 z hz, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Nat.cast_mul, div_eq_inv_mul, mul_comm]

/-- Stratum-specific sample mean `\hat{y}_s = n_{1s}⁻¹ ∑_{j=1}^{n_s} Z_{sj} y_{sj}`. -/
noncomputable def stratumSampleMean {S : ℕ} {n : Fin S → ℕ} (n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) (s : Fin S) : ℝ :=
  (n1 s : ℝ)⁻¹ * ∑ j : Fin (n s), sampleIndicator n1 π s j * y s j

/-- Definitional unfolding of `stratumSampleMean`. -/
theorem stratumSampleMean_def {S : ℕ} {n : Fin S → ℕ} (n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) (s : Fin S) :
    stratumSampleMean n1 y π s =
      (n1 s : ℝ)⁻¹ * ∑ j : Fin (n s), sampleIndicator n1 π s j * y s j := rfl

/-- Stratified weighted sample mean `\hat{y} = ∑_{s=1}^S p_s \hat{y}_s`. -/
noncomputable def stratifiedSampleMean {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) : ℝ :=
  ∑ s : Fin S, stratumWeight n s * stratumSampleMean n1 y π s

/-- Definitional unfolding of `stratifiedSampleMean`. -/
theorem stratifiedSampleMean_def {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    stratifiedSampleMean n n1 y π =
      ∑ s : Fin S, stratumWeight n s * stratumSampleMean n1 y π s := rfl

/-! ### 3. Madow–Sen Bilinear Encoding (Eqs. 3.3–3.4) -/

/-- Madow–Sen indicator weights `b_{si} = n_{1s}⁻¹` for `i < n_{1s}` and `0` otherwise (Eq. 3.3). -/
noncomputable def madowB {S : ℕ} (n n1 : Fin S → ℕ) (s : Fin S) (i : Fin (n s)) : ℝ :=
  if i.1 < n1 s then (n1 s : ℝ)⁻¹ else 0

/-- Definitional unfolding of `madowB`. -/
theorem madowB_def {S : ℕ} (n n1 : Fin S → ℕ) (s : Fin S) (i : Fin (n s)) :
    madowB n n1 s i = if i.1 < n1 s then (n1 s : ℝ)⁻¹ else 0 := rfl

/-- Madow–Sen scaled outcomes `c_{sj} = p_s y_{sj}` (Eq. 3.3). -/
noncomputable def madowC {S : ℕ} (n : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (j : Fin (n s)) : ℝ :=
  stratumWeight n s * y s j

/-- Definitional unfolding of `madowC`. -/
theorem madowC_def {S : ℕ} (n : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (j : Fin (n s)) :
    madowC n y s j = stratumWeight n s * y s j := rfl

/-- Stratum mean `\bar{b}_s = n_s⁻¹` of `madowB` (Section 3). -/
theorem stratumMean_madowB {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1_pos : ∀ s, 0 < n1 s) (hn1_le : ∀ s, n1 s ≤ n s) (s : Fin S) :
    stratumMean (madowB n n1) s = (n s : ℝ)⁻¹ := by
  rw [stratumMean_def]
  simp_rw [madowB_def]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    card_filter_lt_fin (hn1_le s), nsmul_eq_mul]
  have hn1_ne : (n1 s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn1_pos s).ne'
  rw [mul_inv_cancel₀ hn1_ne, mul_one]

/-- Stratum mean `\bar{c}_s = p_s \bar{y}_s` of `madowC` (Section 3). -/
theorem stratumMean_madowC {S : ℕ} (n : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    stratumMean (madowC n y) s = stratumWeight n s * stratumMean y s := by
  rw [stratumMean_def, stratumMean_def]
  simp_rw [madowC_def]
  rw [← Finset.mul_sum, mul_left_comm]

/-- Centered Madow–Sen weights `\tilde{b}_{si} = b_{si} - \bar{b}_s` (Eq. 3.4). -/
noncomputable def madowBCentered {S : ℕ} (n n1 : Fin S → ℕ) (s : Fin S) (i : Fin (n s)) : ℝ :=
  madowB n n1 s i - stratumMean (madowB n n1) s

/-- Definitional unfolding of `madowBCentered`. -/
theorem madowBCentered_def {S : ℕ} (n n1 : Fin S → ℕ) (s : Fin S) (i : Fin (n s)) :
    madowBCentered n n1 s i = madowB n n1 s i - stratumMean (madowB n n1) s := rfl

/-- Explicit piecewise formula for `\tilde{b}_{si}` (Eq. 3.4). -/
theorem madowBCentered_eq {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1_pos : ∀ s, 0 < n1 s) (hn1_le : ∀ s, n1 s ≤ n s) (s : Fin S) (i : Fin (n s)) :
    madowBCentered n n1 s i =
      if i.1 < n1 s then (n1 s : ℝ)⁻¹ - (n s : ℝ)⁻¹ else -((n s : ℝ)⁻¹) := by
  rw [madowBCentered_def, madowB_def, stratumMean_madowB hn1_pos hn1_le s]
  split_ifs <;> ring

/-- Centered Madow–Sen outcomes `\tilde{c}_{sj} = c_{sj} - \bar{c}_s` (Eq. 3.4). -/
noncomputable def madowCCentered {S : ℕ} (n : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (j : Fin (n s)) : ℝ :=
  madowC n y s j - stratumMean (madowC n y) s

/-- Definitional unfolding of `madowCCentered`. -/
theorem madowCCentered_def {S : ℕ} (n : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (j : Fin (n s)) :
    madowCCentered n y s j = madowC n y s j - stratumMean (madowC n y) s := rfl

/-- Explicit factored formula `\tilde{c}_{sj} = p_s (y_{sj} - \bar{y}_s)` (Eq. 3.4). -/
theorem madowCCentered_eq {S : ℕ} (n : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (j : Fin (n s)) :
    madowCCentered n y s j = stratumWeight n s * (y s j - stratumMean y s) := by
  rw [madowCCentered_def, madowC_def, stratumMean_madowC]
  ring

/-- Rank-one stratified double array `a_{ij}^s = \tilde{b}_{si} \tilde{c}_{sj}` encoding
stratified without-replacement sampling (Section 3). -/
noncomputable def madowArray {S : ℕ} (n n1 : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (i j : Fin (n s)) : ℝ :=
  madowBCentered n n1 s i * madowCCentered n y s j

/-- Definitional unfolding of `madowArray`. -/
theorem madowArray_def {S : ℕ} (n n1 : Fin S → ℕ) (y : (s : Fin S) → Fin (n s) → ℝ)
    (s : Fin S) (i j : Fin (n s)) :
    madowArray n n1 y s i j = madowBCentered n n1 s i * madowCCentered n y s j := rfl

private lemma sum_sub_stratumMean {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 0 < n s)
    (x : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    ∑ i : Fin (n s), (x s i - stratumMean x s) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    stratumMean_def]
  have hns_ne : (n s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn s).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hns_ne, one_mul, sub_self]

/-- The Madow–Sen double array `madowArray n n1 y` is doubly centered in every stratum. -/
theorem isCenteredStratifiedArray_madowArray {S : ℕ} {n n1 : Fin S → ℕ}
    (hn : ∀ s, 2 ≤ n s) (y : (s : Fin S) → Fin (n s) → ℝ) :
    IsCenteredStratifiedArray (madowArray n n1 y) := by
  have hn_pos : ∀ s, 0 < n s := fun s ↦ by have := hn s; omega
  refine ⟨fun s j ↦ ?_, fun s i ↦ ?_⟩
  · simp_rw [madowArray_def, ← Finset.sum_mul, madowBCentered_def, sum_sub_stratumMean hn_pos]
    ring
  · simp_rw [madowArray_def, ← Finset.mul_sum, madowCCentered_def, sum_sub_stratumMean hn_pos]
    ring

/-- Exact linear contrast identity `∑_s ∑_i a_{i, π(i)}^s = \hat{y} - \bar{y}` linking the
Madow–Sen permutation statistic to the stratified sample mean (Section 3). -/
theorem sum_madowArray_eq_sub_popMean {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1_pos : ∀ s, 0 < n1 s) (hn1_le : ∀ s, n1 s ≤ n s)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    ∑ s : Fin S, ∑ i : Fin (n s), madowArray n n1 y s i (π s i) =
      stratifiedSampleMean n n1 y π - popMean y := by
  rw [stratifiedSampleMean_def, popMean_eq_sum_stratumWeight, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hn_pos : ∀ s', 0 < n s' := fun s' ↦ Nat.lt_of_lt_of_le (hn1_pos s') (hn1_le s')
  have hsplit :
      (∑ i : Fin (n s), madowArray n n1 y s i (π s i)) =
        (∑ i : Fin (n s), madowB n n1 s i * madowCCentered n y s (π s i)) -
          stratumMean (madowB n n1) s * ∑ i : Fin (n s), madowCCentered n y s (π s i) := by
    simp_rw [madowArray_def, madowBCentered_def, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcol0 : ∑ i : Fin (n s), madowCCentered n y s (π s i) = 0 := by
    rw [Equiv.sum_comp (π s) (fun j ↦ madowCCentered n y s j)]
    simp_rw [madowCCentered_def]
    exact sum_sub_stratumMean hn_pos (madowC n y) s
  rw [hsplit, hcol0, mul_zero, sub_zero]
  have hreindex :
      (∑ i : Fin (n s), madowB n n1 s i * madowCCentered n y s (π s i)) =
        ∑ j : Fin (n s), madowB n n1 s ((π s).symm j) * madowCCentered n y s j := by
    rw [← Equiv.sum_comp (π s) (fun j ↦ madowB n n1 s ((π s).symm j) * madowCCentered n y s j)]
    simp only [Equiv.symm_apply_apply]
  rw [hreindex]
  have hterm : ∀ j : Fin (n s),
      madowB n n1 s ((π s).symm j) * madowCCentered n y s j =
        stratumWeight n s * ((n1 s : ℝ)⁻¹ * (sampleIndicator n1 π s j * y s j)) -
          stratumWeight n s * (stratumMean y s * ((n1 s : ℝ)⁻¹ * sampleIndicator n1 π s j)) := by
    intro j
    rw [madowB_def, sampleIndicator_def, madowCCentered_eq]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sampleIndicator hn1_le π s]
  have hn1_ne : (n1 s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn1_pos s).ne'
  rw [inv_mul_cancel₀ hn1_ne, mul_one, ← stratumSampleMean_def]

/-! ### 4. Exact Variance Identity (Eq. 3.5) -/

private lemma sum_madowBCentered_sq {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1_pos : ∀ s, 0 < n1 s) (hn1_le : ∀ s, n1 s ≤ n s) (s : Fin S) :
    ∑ i : Fin (n s), (madowBCentered n n1 s i) ^ 2 =
      ((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ)) := by
  have hn_pos : 0 < n s := Nat.lt_of_lt_of_le (hn1_pos s) (hn1_le s)
  have hns_ne : (n s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hn1_ne : (n1 s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn1_pos s).ne'
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n s) ↦ i.1 < n1 s)]
  have h1 :
      (∑ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ i.1 < n1 s,
        (madowBCentered n n1 s i) ^ 2) =
        (n1 s : ℝ) * ((n1 s : ℝ)⁻¹ - (n s : ℝ)⁻¹) ^ 2 := by
    have ht : ∀ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ i.1 < n1 s,
        (madowBCentered n n1 s i) ^ 2 = ((n1 s : ℝ)⁻¹ - (n s : ℝ)⁻¹) ^ 2 := by
      intro i hi
      rw [madowBCentered_eq hn1_pos hn1_le,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hi).2 h)]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, card_filter_lt_fin (hn1_le s), nsmul_eq_mul]
  have h2 :
      (∑ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ ¬(i.1 < n1 s),
        (madowBCentered n n1 s i) ^ 2) =
        ((n s : ℝ) - (n1 s : ℝ)) * (n s : ℝ)⁻¹ ^ 2 := by
    have ht : ∀ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ ¬(i.1 < n1 s),
        (madowBCentered n n1 s i) ^ 2 = (n s : ℝ)⁻¹ ^ 2 := by
      intro i hi
      rw [madowBCentered_eq hn1_pos hn1_le,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hi).2)]
      ring
    rw [Finset.sum_congr rfl ht, Finset.sum_const, card_filter_not_lt_fin (hn1_le s), nsmul_eq_mul,
      Nat.cast_sub (hn1_le s)]
  rw [h1, h2]
  field_simp
  ring

private lemma sum_madowCCentered_sq {S : ℕ} {n : Fin S → ℕ} (hn : ∀ s, 2 ≤ n s)
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    ∑ j : Fin (n s), (madowCCentered n y s j) ^ 2 =
      ((n s : ℝ) - 1) * (stratumWeight n s) ^ 2 * stratumVar y s := by
  have hns2 : (2 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast hn s
  have hns1_ne : (n s : ℝ) - 1 ≠ 0 := by linarith
  simp_rw [madowCCentered_eq, mul_pow, ← Finset.mul_sum]
  rw [stratumVar_def]
  field_simp

/-- Exact identity `\sigma_n^2 = v^2` equating the combinatorial permutation variance of the
Madow–Sen array to the finite-population weighted variance (Eq. 3.5). -/
theorem stratifiedArrayVar_madowArray {S : ℕ} {n n1 : Fin S → ℕ}
    (hn : ∀ s, 2 ≤ n s) (hn1_pos : ∀ s, 0 < n1 s) (hn1_le : ∀ s, n1 s ≤ n s)
    (y : (s : Fin S) → Fin (n s) → ℝ) :
    stratifiedArrayVar (madowArray n n1 y) = popWeightedVar n n1 y := by
  rw [stratifiedArrayVar_def, popWeightedVar_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hns2 : (2 : ℝ) ≤ (n s : ℝ) := by exact_mod_cast hn s
  have hns1_ne : (n s : ℝ) - 1 ≠ 0 := by linarith
  have hinner :
      (∑ i : Fin (n s), ∑ j : Fin (n s), (madowArray n n1 y s i j) ^ 2) =
        (∑ i : Fin (n s), (madowBCentered n n1 s i) ^ 2) *
          (∑ j : Fin (n s), (madowCCentered n y s j) ^ 2) := by
    simp_rw [madowArray_def, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hinner, sum_madowBCentered_sq hn1_pos hn1_le s, sum_madowCCentered_sq hn y s]
  field_simp

/-! ### 5. Bickel / Liu–Yang Lindeberg Condition & Remark 3.1 (Appendix C) -/

/-- Normalized stratum variance share `w_s^2 = p_s^2 v_s^2 (n_s - n_{1s}) / (v^2 n_s n_{1s})`
(Eq. 3.2). -/
noncomputable def liuYangWeightSq {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) : ℝ :=
  ((stratumWeight n s) ^ 2 * stratumVar y s * ((n s : ℝ) - (n1 s : ℝ))) /
    (popWeightedVar n n1 y * (n s : ℝ) * (n1 s : ℝ))

/-- Definitional unfolding of `liuYangWeightSq`. -/
theorem liuYangWeightSq_def {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (s : Fin S) :
    liuYangWeightSq n n1 y s =
      ((stratumWeight n s) ^ 2 * stratumVar y s * ((n s : ℝ) - (n1 s : ℝ))) /
        (popWeightedVar n n1 y * (n s : ℝ) * (n1 s : ℝ)) := rfl

/-- Bickel / Liu–Yang finite-population Lindeberg remainder sum at threshold `ε` (Eq. 3.2). -/
noncomputable def liuYangLindebergSum {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (ε : ℝ) : ℝ :=
  ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ * ∑ j : Fin (n s),
    liuYangWeightSq n n1 y s * ((y s j - stratumMean y s) ^ 2 / stratumVar y s) *
      if ε * Real.sqrt ((n1 s : ℝ) * ((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ)) <
          Real.sqrt (liuYangWeightSq n n1 y s) *
            (|y s j - stratumMean y s| / Real.sqrt (stratumVar y s))
      then 1 else 0

/-- Definitional unfolding of `liuYangLindebergSum`. -/
theorem liuYangLindebergSum_def {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (ε : ℝ) :
    liuYangLindebergSum n n1 y ε =
      ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ * ∑ j : Fin (n s),
        liuYangWeightSq n n1 y s * ((y s j - stratumMean y s) ^ 2 / stratumVar y s) *
          if ε * Real.sqrt ((n1 s : ℝ) * ((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ)) <
              Real.sqrt (liuYangWeightSq n n1 y s) *
                (|y s j - stratumMean y s| / Real.sqrt (stratumVar y s))
          then 1 else 0 := rfl

/-- Equivalent expanded form of `liuYangLindebergSum` (Appendix C, Eq. C.2). -/
theorem liuYangLindebergSum_eq {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1_ge : ∀ s, 2 ≤ n1 s) (hn1_le : ∀ s, n1 s ≤ n s - 1)
    {y : (s : Fin S) → Fin (n s) → ℝ} (hv : 0 < popWeightedVar n n1 y) (ε : ℝ) :
    liuYangLindebergSum n n1 y ε =
      ∑ s : Fin S, ((n s : ℝ) - 1)⁻¹ * ∑ j : Fin (n s),
        if ε * (n1 s : ℝ) <
            (Real.sqrt (popWeightedVar n n1 y))⁻¹ * stratumWeight n s *
              |y s j - stratumMean y s| then
          ((stratumWeight n s) ^ 2 * ((n s : ℝ) - (n1 s : ℝ)) *
            (y s j - stratumMean y s) ^ 2) /
            ((n1 s : ℝ) * (n s : ℝ) * popWeightedVar n n1 y)
        else 0 := by
  rw [liuYangLindebergSum_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hn1_2 : (2 : ℝ) ≤ (n1 s : ℝ) := by exact_mod_cast hn1_ge s
  have hn_3 : (3 : ℝ) ≤ (n s : ℝ) := by
    have : 3 ≤ n s := by have := hn1_ge s; have := hn1_le s; omega
    exact_mod_cast this
  have hn1_lt_ns : (n1 s : ℝ) < (n s : ℝ) := by
    have : n1 s < n s := by have := hn1_ge s; have := hn1_le s; omega
    exact_mod_cast this
  have hn1_pos : (0 : ℝ) < (n1 s : ℝ) := by linarith
  have hns_pos : (0 : ℝ) < (n s : ℝ) := by linarith
  have hns1_pos : (0 : ℝ) < (n s : ℝ) - 1 := by linarith
  have hdiff_pos : (0 : ℝ) < (n s : ℝ) - (n1 s : ℝ) := by linarith
  have hp_nn : 0 ≤ stratumWeight n s := stratumWeight_nonneg n s
  have hvs_nn : 0 ≤ stratumVar y s := stratumVar_nonneg (fun s' ↦ by
    have := hn1_ge s'; have := hn1_le s'; omega) y s
  rcases eq_or_lt_of_le hvs_nn with hvs0 | hvs_pos
  · have hvs_zero : stratumVar y s = 0 := hvs0.symm
    have hsum_zero : ∑ j : Fin (n s), (y s j - stratumMean y s) ^ 2 = 0 := by
      have h1 := stratumVar_def y s
      rw [hvs_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (inv_ne_zero hns1_pos.ne')
    have hj_zero : ∀ j : Fin (n s), y s j - stratumMean y s = 0 := fun j ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum_zero j (Finset.mem_univ j))
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [liuYangWeightSq_def, hvs_zero, hj_zero j]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoeff :
        liuYangWeightSq n n1 y s * ((y s j - stratumMean y s) ^ 2 / stratumVar y s) =
          ((stratumWeight n s) ^ 2 * ((n s : ℝ) - (n1 s : ℝ)) *
            (y s j - stratumMean y s) ^ 2) /
            ((n1 s : ℝ) * (n s : ℝ) * popWeightedVar n n1 y) := by
      rw [liuYangWeightSq_def]
      field_simp [hv.ne', hns_pos.ne', hn1_pos.ne', hvs_pos.ne']
    have hsqrt_w :
        Real.sqrt (liuYangWeightSq n n1 y s) =
          stratumWeight n s * Real.sqrt (stratumVar y s) *
            Real.sqrt ((n s : ℝ) - (n1 s : ℝ)) /
            (Real.sqrt (popWeightedVar n n1 y) * Real.sqrt ((n s : ℝ) * (n1 s : ℝ))) := by
      rw [liuYangWeightSq_def, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp_nn,
        mul_assoc (popWeightedVar n n1 y), Real.sqrt_mul hv.le]
    have hlhs_simp :
        Real.sqrt (liuYangWeightSq n n1 y s) *
            (|y s j - stratumMean y s| / Real.sqrt (stratumVar y s)) =
          (Real.sqrt ((n s : ℝ) - (n1 s : ℝ)) / Real.sqrt ((n s : ℝ) * (n1 s : ℝ))) *
            ((Real.sqrt (popWeightedVar n n1 y))⁻¹ * stratumWeight n s *
              |y s j - stratumMean y s|) := by
      rw [hsqrt_w]
      have hvs_rt : Real.sqrt (stratumVar y s) ≠ 0 := (Real.sqrt_pos.mpr hvs_pos).ne'
      have hv_rt : Real.sqrt (popWeightedVar n n1 y) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      have hnsn1_rt : Real.sqrt ((n s : ℝ) * (n1 s : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hns_pos hn1_pos)).ne'
      field_simp [hvs_rt, hv_rt, hnsn1_rt]
    have hrhs_simp :
        Real.sqrt ((n1 s : ℝ) * ((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ)) =
          (Real.sqrt ((n s : ℝ) - (n1 s : ℝ)) / Real.sqrt ((n s : ℝ) * (n1 s : ℝ))) *
            (n1 s : ℝ) := by
      have hrew :
          (n1 s : ℝ) * ((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ) =
            (((n s : ℝ) - (n1 s : ℝ)) / ((n s : ℝ) * (n1 s : ℝ))) * (n1 s : ℝ) ^ 2 := by
        field_simp [hns_pos.ne', hn1_pos.ne']
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq hn1_pos.le,
        Real.sqrt_div hdiff_pos.le]
    have hfac_pos :
        0 < Real.sqrt ((n s : ℝ) - (n1 s : ℝ)) / Real.sqrt ((n s : ℝ) * (n1 s : ℝ)) :=
      div_pos (Real.sqrt_pos.mpr hdiff_pos) (Real.sqrt_pos.mpr (mul_pos hns_pos hn1_pos))
    have hcond :
        (ε * Real.sqrt ((n1 s : ℝ) * ((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ)) <
            Real.sqrt (liuYangWeightSq n n1 y s) *
              (|y s j - stratumMean y s| / Real.sqrt (stratumVar y s))) ↔
          (ε * (n1 s : ℝ) <
            (Real.sqrt (popWeightedVar n n1 y))⁻¹ * stratumWeight n s *
              |y s j - stratumMean y s|) := by
      rw [hlhs_simp, hrhs_simp,
        show ε * ((Real.sqrt ((n s : ℝ) - (n1 s : ℝ)) / Real.sqrt ((n s : ℝ) * (n1 s : ℝ))) *
            (n1 s : ℝ)) =
          (Real.sqrt ((n s : ℝ) - (n1 s : ℝ)) / Real.sqrt ((n s : ℝ) * (n1 s : ℝ))) *
            (ε * (n1 s : ℝ)) by ring]
      exact mul_lt_mul_iff_right₀ hfac_pos
    by_cases h :
        ε * (n1 s : ℝ) <
          (Real.sqrt (popWeightedVar n n1 y))⁻¹ * stratumWeight n s *
            |y s j - stratumMean y s|
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (hcond.mpr h) nh),
        ite_eq_left_iff.mpr (fun nh ↦ absurd h nh), hcoeff, mul_one]
    · rw [ite_eq_right_iff.mpr (fun hh ↦ absurd (hcond.mp hh) h),
        ite_eq_right_iff.mpr (fun hh ↦ absurd hh h), mul_zero]

/-- **Remark 3.1 / Appendix C (Eq. C.3)**: the combinatorial Lindeberg remainder of the
Madow–Sen array is bounded above by the Bickel / Liu–Yang finite-population Lindeberg sum for
every `ε > 0`. -/
theorem stratifiedLindebergSum_madowArray_le {S : ℕ} {n n1 : Fin S → ℕ}
    (hn1_ge : ∀ s, 2 ≤ n1 s) (hn1_le : ∀ s, n1 s ≤ n s - 1)
    {y : (s : Fin S) → Fin (n s) → ℝ}
    (hv : 0 < popWeightedVar n n1 y) {ε : ℝ} (hε : 0 < ε) :
    stratifiedLindebergSum (madowArray n n1 y) ε ≤ liuYangLindebergSum n n1 y ε := by
  have hn_ge2 : ∀ s, 2 ≤ n s := fun s ↦ by have := hn1_ge s; have := hn1_le s; omega
  have hn1_pos_nat : ∀ s, 0 < n1 s := fun s ↦ by have := hn1_ge s; omega
  have hn1_le_ns_nat : ∀ s, n1 s ≤ n s := fun s ↦ by have := hn1_ge s; have := hn1_le s; omega
  rw [stratifiedLindebergSum_def, stratifiedArrayVar_madowArray hn_ge2 hn1_pos_nat hn1_le_ns_nat,
    liuYangLindebergSum_eq hn1_ge hn1_le hv ε, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hn1_2 : (2 : ℝ) ≤ (n1 s : ℝ) := by exact_mod_cast hn1_ge s
  have hn1_lt_ns : (n1 s : ℝ) < (n s : ℝ) := by
    have : n1 s < n s := by have := hn1_ge s; have := hn1_le s; omega
    exact_mod_cast this
  have hn1_pos : (0 : ℝ) < (n1 s : ℝ) := by linarith
  have hns_pos : (0 : ℝ) < (n s : ℝ) := by linarith
  have hns1_pos : (0 : ℝ) < (n s : ℝ) - 1 := by linarith
  have hdiff_pos : (0 : ℝ) < (n s : ℝ) - (n1 s : ℝ) := by linarith
  have hp_nn : 0 ≤ stratumWeight n s := stratumWeight_nonneg n s
  let σ : ℝ := Real.sqrt (popWeightedVar n n1 y)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  let A (j : Fin (n s)) : ℝ := σ⁻¹ * stratumWeight n s * |y s j - stratumMean y s|
  let Q (j : Fin (n s)) : ℝ := (stratumWeight n s) ^ 2 * (y s j - stratumMean y s) ^ 2
  have hQ_nn : ∀ j : Fin (n s), 0 ≤ Q j := fun j ↦ by dsimp only [Q]; positivity
  have hinner_split :
      (∑ i : Fin (n s), ∑ j : Fin (n s),
        if ε < σ⁻¹ * |madowArray n n1 y s i j| then (madowArray n n1 y s i j) ^ 2 else 0) ≤
      ∑ j : Fin (n s),
        if ε * (n1 s : ℝ) < A j then
          (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * Q j
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n s) ↦ i.1 < n1 s)]
    have hpart1 :
        (∑ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ i.1 < n1 s,
          if ε < σ⁻¹ * |madowArray n n1 y s i j| then (madowArray n n1 y s i j) ^ 2 else 0) ≤
        if ε * (n1 s : ℝ) < A j then
          (((n s : ℝ) - (n1 s : ℝ)) ^ 2 / ((n1 s : ℝ) * (n s : ℝ) ^ 2)) * Q j
        else 0 := by
      have hb_pos : 0 < ((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ)) := by positivity
      have hb_eq : (n1 s : ℝ)⁻¹ - (n s : ℝ)⁻¹ =
          ((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ)) := by
        field_simp [hn1_pos.ne', hns_pos.ne']
      have ht : ∀ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ i.1 < n1 s,
          (if ε < σ⁻¹ * |madowArray n n1 y s i j| then (madowArray n n1 y s i j) ^ 2 else 0) =
          if ε * (((n1 s : ℝ) * (n s : ℝ)) / ((n s : ℝ) - (n1 s : ℝ))) < A j then
            (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) ^ 2 * Q j
          else 0 := by
        intro i hi
        rw [madowArray_def, madowBCentered_eq hn1_pos_nat hn1_le_ns_nat,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hi).2 h),
          hb_eq, madowCCentered_eq]
        have habs :
            σ⁻¹ * |(((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) *
                (stratumWeight n s * (y s j - stratumMean y s))| =
              (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * A j := by
          rw [abs_mul, abs_mul, abs_of_pos hb_pos, abs_of_nonneg hp_nn]
          dsimp only [A]
          ring
        have hcond1 :
            (ε < (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * A j) ↔
              (ε * (((n1 s : ℝ) * (n s : ℝ)) / ((n s : ℝ) - (n1 s : ℝ))) < A j) := by
          constructor
          · intro hlt
            have hmul := mul_lt_mul_of_pos_left hlt
              (div_pos (mul_pos hn1_pos hns_pos) hdiff_pos)
            have hcancel :
                (((n1 s : ℝ) * (n s : ℝ)) / ((n s : ℝ) - (n1 s : ℝ))) *
                  ((((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * A j) = A j := by
              field_simp [hdiff_pos.ne', hn1_pos.ne', hns_pos.ne']
            rw [hcancel, mul_comm] at hmul
            exact hmul
          · intro hlt
            have hmul := mul_lt_mul_of_pos_left hlt hb_pos
            have hcancel :
                (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) *
                  (ε * (((n1 s : ℝ) * (n s : ℝ)) / ((n s : ℝ) - (n1 s : ℝ)))) = ε := by
              field_simp [hdiff_pos.ne', hn1_pos.ne', hns_pos.ne']
            rw [hcancel] at hmul
            exact hmul
        rw [habs]
        have hsq :
            ((((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) *
                (stratumWeight n s * (y s j - stratumMean y s))) ^ 2 =
              (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) ^ 2 * Q j := by
          dsimp only [Q]
          ring
        by_cases h1 : ε * (((n1 s : ℝ) * (n s : ℝ)) / ((n s : ℝ) - (n1 s : ℝ))) < A j
        · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (hcond1.mpr h1) nh),
            ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh), hsq]
        · rw [ite_eq_right_iff.mpr (fun hh ↦ absurd (hcond1.mp hh) h1),
            ite_eq_right_iff.mpr (fun hh ↦ absurd hh h1)]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, card_filter_lt_fin (hn1_le_ns_nat s),
        nsmul_eq_mul]
      have hthresh1 :
          ε * (n1 s : ℝ) ≤ ε * (((n1 s : ℝ) * (n s : ℝ)) / ((n s : ℝ) - (n1 s : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hε.le
        rw [le_div_iff₀ hdiff_pos]
        nlinarith [sq_pos_of_pos hn1_pos]
      have hcoeff1 :
          (n1 s : ℝ) * ((((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) ^ 2 * Q j) =
            (((n s : ℝ) - (n1 s : ℝ)) ^ 2 / ((n1 s : ℝ) * (n s : ℝ) ^ 2)) * Q j := by
        field_simp [hn1_pos.ne', hns_pos.ne']
      split_ifs with h1 h2
      · rw [hcoeff1]
      · exact absurd (lt_of_le_of_lt hthresh1 h1) h2
      · rw [mul_zero]
        positivity
      · rw [mul_zero]
    have hpart2 :
        (∑ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ ¬(i.1 < n1 s),
          if ε < σ⁻¹ * |madowArray n n1 y s i j| then (madowArray n n1 y s i j) ^ 2 else 0) ≤
        if ε * (n1 s : ℝ) < A j then
          (((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ) ^ 2) * Q j
        else 0 := by
      have ht : ∀ i ∈ Finset.univ.filter fun i : Fin (n s) ↦ ¬(i.1 < n1 s),
          (if ε < σ⁻¹ * |madowArray n n1 y s i j| then (madowArray n n1 y s i j) ^ 2 else 0) =
          if ε * (n s : ℝ) < A j then (n s : ℝ)⁻¹ ^ 2 * Q j else 0 := by
        intro i hi
        rw [madowArray_def, madowBCentered_eq hn1_pos_nat hn1_le_ns_nat,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hi).2),
          madowCCentered_eq]
        have habs :
            σ⁻¹ * |-((n s : ℝ)⁻¹) * (stratumWeight n s * (y s j - stratumMean y s))| =
              (n s : ℝ)⁻¹ * A j := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hns_pos), abs_of_nonneg hp_nn]
          dsimp only [A]
          ring
        have hcond2 : (ε < (n s : ℝ)⁻¹ * A j) ↔ (ε * (n s : ℝ) < A j) := by
          constructor
          · intro hlt
            have hmul := mul_lt_mul_of_pos_left hlt hns_pos
            rw [← mul_assoc, mul_inv_cancel₀ hns_pos.ne', one_mul, mul_comm] at hmul
            exact hmul
          · intro hlt
            have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hns_pos)
            rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hns_pos.ne', one_mul] at hmul
            exact hmul
        rw [habs]
        have hsq :
            (-((n s : ℝ)⁻¹) * (stratumWeight n s * (y s j - stratumMean y s))) ^ 2 =
              (n s : ℝ)⁻¹ ^ 2 * Q j := by
          dsimp only [Q]
          ring
        by_cases h1 : ε * (n s : ℝ) < A j
        · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (hcond2.mpr h1) nh),
            ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh), hsq]
        · rw [ite_eq_right_iff.mpr (fun hh ↦ absurd (hcond2.mp hh) h1),
            ite_eq_right_iff.mpr (fun hh ↦ absurd hh h1)]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, card_filter_not_lt_fin (hn1_le_ns_nat s),
        nsmul_eq_mul, Nat.cast_sub (hn1_le_ns_nat s)]
      have hthresh2 : ε * (n1 s : ℝ) ≤ ε * (n s : ℝ) :=
        mul_le_mul_of_nonneg_left hn1_lt_ns.le hε.le
      have hcoeff2 :
          ((n s : ℝ) - (n1 s : ℝ)) * ((n s : ℝ)⁻¹ ^ 2 * Q j) =
            (((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ) ^ 2) * Q j := by
        field_simp [hns_pos.ne']
      split_ifs with h1 h2
      · rw [hcoeff2]
      · exact absurd (lt_of_le_of_lt hthresh2 h1) h2
      · rw [mul_zero]
        positivity
      · rw [mul_zero]
    refine (add_le_add hpart1 hpart2).trans ?_
    split_ifs with hcond
    · have halg :
          (((n s : ℝ) - (n1 s : ℝ)) ^ 2 / ((n1 s : ℝ) * (n s : ℝ) ^ 2)) * Q j +
            (((n s : ℝ) - (n1 s : ℝ)) / (n s : ℝ) ^ 2) * Q j =
          (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * Q j := by
        field_simp [hn1_pos.ne', hns_pos.ne']
        ring
      exact le_of_eq halg
    · simp
  have houter_nonneg :
      0 ≤ ∑ j : Fin (n s),
        if ε * (n1 s : ℝ) < A j then
          (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * Q j
        else 0 := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · have := hQ_nn j
      positivity
    · exact le_rfl
  calc
    (popWeightedVar n n1 y)⁻¹ * ((n s : ℝ)⁻¹ * ∑ i : Fin (n s), ∑ j : Fin (n s),
        if ε < σ⁻¹ * |madowArray n n1 y s i j| then (madowArray n n1 y s i j) ^ 2 else 0)
      ≤ (popWeightedVar n n1 y)⁻¹ * ((n s : ℝ)⁻¹ * ∑ j : Fin (n s),
          if ε * (n1 s : ℝ) < A j then
            (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * Q j
          else 0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hinner_split (inv_nonneg.mpr hns_pos.le))
          (inv_nonneg.mpr hv.le)
    _ ≤ (popWeightedVar n n1 y)⁻¹ * (((n s : ℝ) - 1)⁻¹ * ∑ j : Fin (n s),
          if ε * (n1 s : ℝ) < A j then
            (((n s : ℝ) - (n1 s : ℝ)) / ((n1 s : ℝ) * (n s : ℝ))) * Q j
          else 0) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (inv_anti₀ hns1_pos (by linarith)) houter_nonneg)
          (inv_nonneg.mpr hv.le)
    _ = ((n s : ℝ) - 1)⁻¹ * ∑ j : Fin (n s),
          if ε * (n1 s : ℝ) <
              (Real.sqrt (popWeightedVar n n1 y))⁻¹ * stratumWeight n s *
                |y s j - stratumMean y s| then
            ((stratumWeight n s) ^ 2 * ((n s : ℝ) - (n1 s : ℝ)) *
              (y s j - stratumMean y s) ^ 2) /
              ((n1 s : ℝ) * (n s : ℝ) * popWeightedVar n n1 y)
          else 0 := by
        rw [← mul_assoc, mul_comm (popWeightedVar n n1 y)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [A, Q, σ]
        split_ifs
        · field_simp [hv.ne', hn1_pos.ne', hns_pos.ne']
        · simp

/-- Standardized stratified sample mean `(\hat{y} - \bar{y}) / v`. -/
noncomputable def standardizedSampleMean {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) : ℝ :=
  (stratifiedSampleMean n n1 y π - popMean y) / Real.sqrt (popWeightedVar n n1 y)

/-- Definitional unfolding of `standardizedSampleMean`. -/
theorem standardizedSampleMean_def {S : ℕ} (n n1 : Fin S → ℕ)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    standardizedSampleMean n n1 y π =
      (stratifiedSampleMean n n1 y π - popMean y) / Real.sqrt (popWeightedVar n n1 y) := rfl

/-- Identification of `standardizedSampleMean` with `stratifiedPermStat (madowArray n n1 y)`. -/
theorem standardizedSampleMean_eq_stratifiedPermStat {S : ℕ} {n n1 : Fin S → ℕ}
    (hn : ∀ s, 2 ≤ n s) (hn1_pos : ∀ s, 0 < n1 s) (hn1_le : ∀ s, n1 s ≤ n s)
    (y : (s : Fin S) → Fin (n s) → ℝ) (π : StratifiedPerm n) :
    standardizedSampleMean n n1 y π = stratifiedPermStat (madowArray n n1 y) π := by
  rw [standardizedSampleMean_def, stratifiedPermStat_def,
    sum_madowArray_eq_sub_popMean hn1_pos hn1_le,
    stratifiedArrayVar_madowArray hn hn1_pos hn1_le]

private lemma abs_steinCentered_le_two_max {h : ℝ → ℝ} {M : ℝ}
    (hh_meas : Measurable h) (hM : ∀ y, |h y| ≤ M) (x : ℝ) :
    |steinCentered h x| ≤ 2 * max M 0 := by
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hmean : |steinMean h| ≤ max M 0 := by
    rw [steinMean_def, ← Real.norm_eq_abs]
    calc
      ‖∫ y, h y ∂(ProbabilityTheory.gaussianReal 0 1)‖
          ≤ ∫ y, ‖h y‖ ∂(ProbabilityTheory.gaussianReal 0 1) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _, max M 0 ∂(ProbabilityTheory.gaussianReal 0 1) := by
        refine integral_mono ?_ (integrable_const _) fun y ↦ ?_
        · exact Integrable.of_bound hh_meas.norm.aestronglyMeasurable (max M 0)
            (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using (hM y).trans (le_max_left M 0))
        · simpa [Real.norm_eq_abs] using (hM y).trans (le_max_left M 0)
      _ = max M 0 := by simp
  rw [steinCentered_def]
  have hx : |h x| ≤ max M 0 := (hM x).trans (le_max_left M 0)
  linarith [abs_sub (h x) (steinMean h)]

private lemma tendsto_stein_standardizedSampleMean {S : ℕ → ℕ} (hS : ∀ k, 1 ≤ S k)
    {n n1 : (k : ℕ) → Fin (S k) → ℕ}
    (hn1_ge : ∀ k s, 2 ≤ n1 k s) (hn1_le : ∀ k s, n1 k s ≤ n k s - 1)
    {y : (k : ℕ) → (s : Fin (S k)) → Fin (n k s) → ℝ}
    (hv : ∀ k, 0 < popWeightedVar (n k) (n1 k) (y k))
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ liuYangLindebergSum (n k) (n1 k) (y k) ε) atTop (𝓝 0))
    (h : ℝ → ℝ) (hM_ex : ∃ M : ℝ, ∀ x, |h x| ≤ M) (hL_ex : ∃ L : ℝ≥0, LipschitzWith L h) :
    Tendsto (fun k ↦
      ∫ x, (deriv (steinSolution h) x - x * steinSolution h x)
        ∂((uniformStratifiedPermMeasure (n k)).map
          (standardizedSampleMean (n k) (n1 k) (y k)))) atTop (𝓝 0) := by
  rcases hM_ex with ⟨M, hM⟩
  rcases hL_ex with ⟨L, hL⟩
  have hh_cont : Continuous h := hL.continuous
  have hC : ∀ x, |steinCentered h x| ≤ 2 * max M 0 :=
    abs_steinCentered_le_two_max hh_cont.measurable hM
  let M₀ : ℝ := 4 * max M 0
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hderiv_bdd : ∀ x, |deriv (steinSolution h) x| ≤ M₀ := fun x ↦ by
    have hb := abs_deriv_steinSolution_le hh_cont hC x
    dsimp only [M₀]
    linarith
  let L' : ℝ := (steinDerivLipConst M L : ℝ)
  have hL' : 0 ≤ L' := (steinDerivLipConst M L).coe_nonneg
  have hderiv_lip : ∀ x₁ x₂, |deriv (steinSolution h) x₁ - deriv (steinSolution h) x₂| ≤
      L' * |x₁ - x₂| := fun x₁ x₂ ↦ by
    simpa only [Real.dist_eq] using (lipschitzWith_deriv_steinSolution hM hL).dist_le_mul x₁ x₂
  have hhasDeriv : ∀ x, HasDerivAt (steinSolution h) (deriv (steinSolution h) x) x := fun x ↦ by
    have hd := hasDerivAt_steinSolution hh_cont hM x
    have hsub := deriv_steinSolution_sub_mul hh_cont hM x
    have heq : deriv (steinSolution h) x = steinCentered h x + x * steinSolution h x := by
      rw [steinCentered_def]
      linarith
    rwa [heq]
  have hop_cont :
      Continuous (fun x : ℝ ↦ deriv (steinSolution h) x - x * steinSolution h x) := by
    simp_rw [deriv_steinSolution_sub_mul hh_cont hM]
    exact hh_cont.sub continuous_const
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε : ℝ := η / (2 * (56 * L' + 1))
  have hε : 0 < ε := div_pos hη (by positivity)
  have hsecond : 56 * L' * ε < η / 2 := by
    have hlt : 56 * L' < 56 * L' + 1 := by linarith
    have hval : (56 * L' + 1) * ε = η / 2 := by
      dsimp only [ε]
      field_simp [show (56 * L' + 1 : ℝ) ≠ 0 by positivity]
    linarith [mul_lt_mul_of_pos_right hlt hε, hval]
  let δ : ℝ := (η / 2) / (384 * M₀ + 1)
  have hδ : 0 < δ := div_pos (half_pos hη) (by positivity)
  filter_upwards [(hlind ε hε).eventually (Metric.ball_mem_nhds 0 hδ)] with k hk
  have hn_ge2 : ∀ s, 2 ≤ n k s := fun s ↦ by
    have := hn1_ge k s; have := hn1_le k s; omega
  have hn1_pos_nat : ∀ s, 0 < n1 k s := fun s ↦ by have := hn1_ge k s; omega
  have hn1_le_ns_nat : ∀ s, n1 k s ≤ n k s := fun s ↦ by
    have := hn1_ge k s; have := hn1_le k s; omega
  have hmap :
      (∫ x, (deriv (steinSolution h) x - x * steinSolution h x)
        ∂((uniformStratifiedPermMeasure (n k)).map
          (standardizedSampleMean (n k) (n1 k) (y k)))) =
      ∫ π, (deriv (steinSolution h) (stratifiedPermStat (madowArray (n k) (n1 k) (y k)) π) -
          stratifiedPermStat (madowArray (n k) (n1 k) (y k)) π *
            steinSolution h (stratifiedPermStat (madowArray (n k) (n1 k) (y k)) π))
        ∂(uniformStratifiedPermMeasure (n k)) := by
    rw [integral_map (measurable_of_finite _).aemeasurable hop_cont.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun π ↦ ?_)
    dsimp only
    rw [standardizedSampleMean_eq_stratifiedPermStat hn_ge2 hn1_pos_nat hn1_le_ns_nat]
  have hσ_pos : 0 < stratifiedArrayVar (madowArray (n k) (n1 k) (y k)) := by
    rw [stratifiedArrayVar_madowArray hn_ge2 hn1_pos_nat hn1_le_ns_nat]
    exact hv k
  have hbound1 := stein_coupling_bound (hS k) hn_ge2
    (isCenteredStratifiedArray_madowArray hn_ge2 (y k)) hσ_pos hhasDeriv
    hM₀ hL' hε hderiv_bdd hderiv_lip
  have hbound2 := stratifiedLindebergSum_madowArray_le (hn1_ge k) (hn1_le k) (hv k) hε
  have hlind_nonneg : 0 ≤ liuYangLindebergSum (n k) (n1 k) (y k) ε := by
    have h0 : 0 ≤ stratifiedLindebergSum (madowArray (n k) (n1 k) (y k)) ε := by
      rw [stratifiedLindebergSum_def]
      refine mul_nonneg (inv_nonneg.mpr hσ_pos.le) (Finset.sum_nonneg fun s _ ↦ ?_)
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
      refine Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    exact h0.trans hbound2
  have hlind_lt : liuYangLindebergSum (n k) (n1 k) (y k) ε < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlind_nonneg] at hk
    exact hk
  have hfirst : 384 * M₀ * liuYangLindebergSum (n k) (n1 k) (y k) ε < η / 2 := by
    calc
      384 * M₀ * liuYangLindebergSum (n k) (n1 k) (y k) ε
          ≤ (384 * M₀ + 1) * liuYangLindebergSum (n k) (n1 k) (y k) ε :=
        mul_le_mul_of_nonneg_right (by linarith) hlind_nonneg
      _ < (384 * M₀ + 1) * δ :=
        mul_lt_mul_of_pos_left hlind_lt (by positivity)
      _ = η / 2 := by
        dsimp only [δ]
        field_simp [show (384 * M₀ + 1 : ℝ) ≠ 0 by positivity]
  rw [Real.dist_eq, sub_zero, hmap]
  calc
    |∫ π, (deriv (steinSolution h) (stratifiedPermStat (madowArray (n k) (n1 k) (y k)) π) -
        stratifiedPermStat (madowArray (n k) (n1 k) (y k)) π *
          steinSolution h (stratifiedPermStat (madowArray (n k) (n1 k) (y k)) π))
      ∂(uniformStratifiedPermMeasure (n k))|
        ≤ 384 * M₀ * stratifiedLindebergSum (madowArray (n k) (n1 k) (y k)) ε + 56 * L' * ε :=
      hbound1
    _ ≤ 384 * M₀ * liuYangLindebergSum (n k) (n1 k) (y k) ε + 56 * L' * ε := by
      have hmul : 384 * M₀ * stratifiedLindebergSum (madowArray (n k) (n1 k) (y k)) ε ≤
          384 * M₀ * liuYangLindebergSum (n k) (n1 k) (y k) ε :=
        mul_le_mul_of_nonneg_left hbound2 (by positivity : 0 ≤ 384 * M₀)
      linarith
    _ < η / 2 + η / 2 := add_lt_add hfirst hsecond
    _ = η := add_halves η

/-- **Pointwise CDF convergence for the stratified finite-population CLT (Section 3)**: under the
Bickel / Liu–Yang Lindeberg condition, `P((\hat{y} - \bar{y}) / v ≤ t)` converges to the
standard normal CDF `Φ(t)` for every `t : ℝ`. -/
theorem tendsto_measureReal_Iic_standardizedSampleMean {S : ℕ → ℕ} (hS : ∀ k, 1 ≤ S k)
    {n n1 : (k : ℕ) → Fin (S k) → ℕ}
    (hn1_ge : ∀ k s, 2 ≤ n1 k s) (hn1_le : ∀ k s, n1 k s ≤ n k s - 1)
    {y : (k : ℕ) → (s : Fin (S k)) → Fin (n k s) → ℝ}
    (hv : ∀ k, 0 < popWeightedVar (n k) (n1 k) (y k))
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ liuYangLindebergSum (n k) (n1 k) (y k) ε) atTop (𝓝 0))
    (t : ℝ) :
    Tendsto (fun k ↦
      (uniformStratifiedPermMeasure (n k)).real
        {π : StratifiedPerm (n k) | standardizedSampleMean (n k) (n1 k) (y k) π ≤ t})
      atTop (𝓝 (standardNormalCdf t)) := by
  let μ : ℕ → Measure ℝ := fun k ↦
    (uniformStratifiedPermMeasure (n k)).map (standardizedSampleMean (n k) (n1 k) (y k))
  have hae : ∀ k, AEMeasurable (standardizedSampleMean (n k) (n1 k) (y k))
      (uniformStratifiedPermMeasure (n k)) := fun k ↦ (measurable_of_finite _).aemeasurable
  have hcdf := tendsto_measureReal_Iic_standardNormal_of_stein μ
    (tendsto_stein_standardizedSampleMean hS hn1_ge hn1_le hv hlind) t
  refine hcdf.congr fun k ↦ ?_
  dsimp only [μ]
  rw [Measure.real, Measure.map_apply (measurable_of_finite _) measurableSet_Iic]
  rfl

/-- **Finite population central limit theorem for stratified randomization (Section 3)**:
under the Bickel / Liu–Yang Lindeberg condition, the standardized stratified sample mean
`(\hat{y} - \bar{y}) / v` converges in distribution to `ProbabilityTheory.gaussianReal 0 1`. -/
theorem finitePopulationCLT {S : ℕ → ℕ} (hS : ∀ k, 1 ≤ S k)
    {n n1 : (k : ℕ) → Fin (S k) → ℕ}
    (hn1_ge : ∀ k s, 2 ≤ n1 k s) (hn1_le : ∀ k s, n1 k s ≤ n k s - 1)
    {y : (k : ℕ) → (s : Fin (S k)) → Fin (n k s) → ℝ}
    (hv : ∀ k, 0 < popWeightedVar (n k) (n1 k) (y k))
    (hlind : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ liuYangLindebergSum (n k) (n1 k) (y k) ε) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun k (π : StratifiedPerm (n k)) ↦ standardizedSampleMean (n k) (n1 k) (y k) π)
      Filter.atTop (id : ℝ → ℝ)
      (fun k ↦ uniformStratifiedPermMeasure (n k)) (ProbabilityTheory.gaussianReal 0 1) := by
  refine tendstoInDistribution_of_stein
    (fun k ↦ (measurable_of_finite _).aemeasurable) ?_
  rintro h ⟨M, hM⟩ ⟨L, hL⟩
  have hcont : Continuous h := hL.continuous
  have hop_cont :
      Continuous (fun x : ℝ ↦ deriv (steinSolution h) x - x * steinSolution h x) := by
    simp_rw [deriv_steinSolution_sub_mul hcont hM]
    exact hcont.sub continuous_const
  refine (tendsto_stein_standardizedSampleMean hS hn1_ge hn1_le hv hlind h ⟨M, hM⟩ ⟨L, hL⟩).congr
    fun k ↦ ?_
  rw [integral_map (measurable_of_finite _).aemeasurable hop_cont.aestronglyMeasurable]

end Papers.arxiv_2402_14764
