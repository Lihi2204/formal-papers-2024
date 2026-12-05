module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.Defs

/-!
# Well-Posedness and Deterministic Error Bound (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms of general well-posedness (`\label{prop:welldefn}`,
`\label{lem:cij_condition}`), general-family and full Minmax Trend Filtering well-posedness
(`\label{defn:minmaxfgen}`), and deterministic error bounds (`\label{prop:determ}`,
`\label{lem:determ}`, `\label{lem:opt}`, `\label{lem:sd}`), together with the sharp
symmetric-interval standard error bound used for local rates.

## Main declarations

- **General well-posedness and coefficient subadditivity**: `prop_welldefn_inner`,
  `prop_welldefn`, `lem_cij_condition`.
- **General-family and full MTF well-posedness**: `familyInnerMin_le_familyInnerMax`,
  `familyLower_le_familyUpper`, `isFamilyMinmaxTrendFilter_familyLower`,
  `isFamilyMinmaxTrendFilter_familyUpper`, `isFamilyMinmaxTrendFilter_midpoint`,
  `exists_isFamilyMinmaxTrendFilter`, `familyLower_zero`, `familyUpper_zero`,
  `familyInnerMin_intervalsContaining`, `familyInnerMax_intervalsContaining`,
  `familyLower_intervalsContaining`, `familyUpper_intervalsContaining`,
  `isFamilyMinmaxTrendFilter_intervalsContaining_iff`, `familyBiasPos_intervalsContaining`,
  `familyBiasNeg_intervalsContaining`, `minmaxLower_le_minmaxUpper`,
  `isMinmaxTrendFilter_minmaxLower`, `isMinmaxTrendFilter_minmaxUpper`,
  `isMinmaxTrendFilter_midpoint`, `exists_isMinmaxTrendFilter`, `minmaxLower_zero`,
  `minmaxUpper_zero`, `isMinmaxTrendFilter_zero_iff`.
- **Intermediate deterministic bound**: `familyTildeSE`, `tildeSE`, `familyTildeSE_nonneg`,
  `tildeSE_nonneg`, `isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE`,
  `isFamilyMinmaxTrendFilter_determ_intermediate`, `isMinmaxTrendFilter_sub_le_bias_add_tildeSE`,
  `isMinmaxTrendFilter_determ_intermediate`.
- **Quadratic optimization bound**: `optProblem`, `quad_le_sq_div`, `div_sqrt_sub_div_le_sq_div`,
  `optProblem_eq_sub`, `optProblem_eq_sq_div`, `optProblem_eq_at_endpoint`,
  `optProblem_eq_piecewise`, `optProblem_le_sq_div`, `nat_div_sqrt_sub_div_le_sq_div`,
  `finset_Icc_sup'_div_sqrt_sub_div_le`.
- **Local standard error, symmetric-interval bound, and deterministic propositions**:
  `card_ge_distBoundary_of_intervalCoeff_eq_zero`, `familyTildeSE_le_localSEOfNoise`,
  `familyTildeSE_symmInterval_le`, `tildeSE_le_localSE`,
  `isFamilyMinmaxTrendFilter_sub_le_bias_add_localSE`, `prop_determ_family`,
  `isMinmaxTrendFilter_sub_le_bias_add_localSE`, `prop_determ`.

## Source correspondence

`wellposed_new.tex` (`\label{prop:welldefn}`, `\label{lem:cij_condition}`), `mtf.tex`
(`\label{defn:minmaxfgen}`), and `mainthmproof.tex` (`\label{prop:determ}`, `\label{lem:determ}`,
`\label{lem:opt}`, `\label{lem:sd}`) of `arXiv:2410.03041v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03041

open Finset Real

/-! ### 1. General Well-Posedness and Coefficient Subadditivity -/

section GeneralWellPosedness

/-- Inner pairwise comparison for general well-posedness: if `S` is closed under intersection,
`g ≥ 0` on `S`, and `c (J₁ ∩ J₂) J₁ + c (J₁ ∩ J₂) J₂ ≤ 0`, then the inner min over `J₁` never
exceeds the inner max over `J₂`. -/
theorem prop_welldefn_inner {n : ℕ} {S : Finset (Finset (Fin n))}
    (hS_inter : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ∩ J₂ ∈ S)
    (f g : Finset (Fin n) → ℝ) (hg : ∀ I ∈ S, 0 ≤ g I)
    (c : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hc : ∀ J₁ ∈ S, ∀ J₂ ∈ S, c (J₁ ∩ J₂) J₁ + c (J₁ ∩ J₂) J₂ ≤ 0)
    {J₁ J₂ : Finset (Fin n)} (hJ₁ : J₁ ∈ S) (hJ₂ : J₂ ∈ S) :
    (familySubintervals S J₁).inf' (familySubintervals_nonempty hJ₁)
        (fun I ↦ f I + c I J₁ * g I) ≤
      (familySubintervals S J₂).sup' (familySubintervals_nonempty hJ₂)
        (fun I ↦ f I - c I J₂ * g I) := by
  have hI : J₁ ∩ J₂ ∈ S := hS_inter J₁ hJ₁ J₂ hJ₂
  have hI₁ : J₁ ∩ J₂ ∈ familySubintervals S J₁ :=
    mem_familySubintervals.mpr ⟨hI, Finset.inter_subset_left⟩
  have hI₂ : J₁ ∩ J₂ ∈ familySubintervals S J₂ :=
    mem_familySubintervals.mpr ⟨hI, Finset.inter_subset_right⟩
  have hle₁ := Finset.inf'_le (fun I ↦ f I + c I J₁ * g I) hI₁
  have hle₂ := Finset.le_sup' (fun I ↦ f I - c I J₂ * g I) hI₂
  have hgI : 0 ≤ g (J₁ ∩ J₂) := hg (J₁ ∩ J₂) hI
  have hcI : c (J₁ ∩ J₂) J₁ + c (J₁ ∩ J₂) J₂ ≤ 0 := hc J₁ hJ₁ J₂ hJ₂
  have hmid : f (J₁ ∩ J₂) + c (J₁ ∩ J₂) J₁ * g (J₁ ∩ J₂) ≤
      f (J₁ ∩ J₂) - c (J₁ ∩ J₂) J₂ * g (J₁ ∩ J₂) := by
    nlinarith
  exact hle₁.trans (hmid.trans hle₂)

/-- General well-posedness of max-min / min-max estimators over any nonempty intersection-closed
family `S` (`\label{prop:welldefn}`). -/
theorem prop_welldefn {n : ℕ} {S : Finset (Finset (Fin n))} (hSne : S.Nonempty)
    (hS_inter : ∀ J₁ ∈ S, ∀ J₂ ∈ S, J₁ ∩ J₂ ∈ S)
    (f g : Finset (Fin n) → ℝ) (hg : ∀ I ∈ S, 0 ≤ g I)
    (c : Finset (Fin n) → Finset (Fin n) → ℝ)
    (hc : ∀ J₁ ∈ S, ∀ J₂ ∈ S, c (J₁ ∩ J₂) J₁ + c (J₁ ∩ J₂) J₂ ≤ 0) :
    S.sup' hSne (fun J ↦
        if hJ : J ∈ S then
          (familySubintervals S J).inf' (familySubintervals_nonempty hJ)
            (fun I ↦ f I + c I J * g I)
        else 0) ≤
      S.inf' hSne (fun J ↦
        if hJ : J ∈ S then
          (familySubintervals S J).sup' (familySubintervals_nonempty hJ)
            (fun I ↦ f I - c I J * g I)
        else 0) := by
  refine Finset.sup'_le _ _ fun J₁ hJ₁ ↦ Finset.le_inf' _ _ fun J₂ hJ₂ ↦ ?_
  rw [dite_eq_left hJ₁, dite_eq_left hJ₂]
  exact prop_welldefn_inner hS_inter f g hg c hc hJ₁ hJ₂

private lemma intervalCoeff_self_add_le_zero_of_subset {n : ℕ} {J₁ J₂ : Finset (Fin n)}
    (hJ₁ : J₁ ∈ discreteIntervals n) (hJ₂ : J₂ ∈ discreteIntervals n) (h12 : J₁ ⊆ J₂) :
    intervalCoeff J₁ J₁ + intervalCoeff J₁ J₂ ≤ 0 := by
  have hJ₁ne : J₁.Nonempty := nonempty_of_mem_discreteIntervals hJ₁
  have hJ₂ne : J₂.Nonempty := nonempty_of_mem_discreteIntervals hJ₂
  rw [intervalCoeff_self_eq hJ₁ne, intervalCoeff_eq_endpoint_sum hJ₁ hJ₂ h12 hJ₂ne]
  have hmin_le : J₂.min' hJ₂ne ≤ J₁.min' hJ₁ne :=
    Finset.min'_le J₂ _ (h12 (Finset.min'_mem J₁ hJ₁ne))
  have hmax_le : J₁.max' hJ₁ne ≤ J₂.max' hJ₂ne :=
    Finset.le_max' J₂ _ (h12 (Finset.max'_mem J₁ hJ₁ne))
  have hL : (if (J₁.min' hJ₁ne).val = 0 then (0 : ℝ) else -1 / 2) +
      (if J₂.min' hJ₂ne ∉ J₁ then (1 / 2 : ℝ)
        else if (J₂.min' hJ₂ne).val = 0 then 0 else -1 / 2) ≤ 0 := by
    by_cases h1 : (J₁.min' hJ₁ne).val = 0
    · have h2 : (J₂.min' hJ₂ne).val = 0 := by
        have : (J₂.min' hJ₂ne).val ≤ (J₁.min' hJ₁ne).val := hmin_le
        omega
      have heq : J₂.min' hJ₂ne = J₁.min' hJ₁ne := Fin.ext (by omega)
      have hmem : J₂.min' hJ₂ne ∈ J₁ := heq ▸ Finset.min'_mem J₁ hJ₁ne
      simp [h1, h2, hmem]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  have hR : (if (J₁.max' hJ₁ne).val = n - 1 then (0 : ℝ) else -1 / 2) +
      (if J₂.max' hJ₂ne ∉ J₁ then (1 / 2 : ℝ)
        else if (J₂.max' hJ₂ne).val = n - 1 then 0 else -1 / 2) ≤ 0 := by
    by_cases h1 : (J₁.max' hJ₁ne).val = n - 1
    · have h2 : (J₂.max' hJ₂ne).val = n - 1 := by
        have : (J₁.max' hJ₁ne).val ≤ (J₂.max' hJ₂ne).val := hmax_le
        have : (J₂.max' hJ₂ne).val < n := (J₂.max' hJ₂ne).isLt
        omega
      have heq : J₂.max' hJ₂ne = J₁.max' hJ₁ne := Fin.ext (by omega)
      have hmem : J₂.max' hJ₂ne ∈ J₁ := heq ▸ Finset.max'_mem J₁ hJ₁ne
      simp [h1, h2, hmem]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
  linarith

/-- Subadditivity of boundary-aware coefficients `C_{J₁ ∩ J₂, J₁} + C_{J₁ ∩ J₂, J₂} ≤ 0` for any
two discrete intervals `J₁, J₂` (`\label{lem:cij_condition}`). -/
theorem lem_cij_condition {n : ℕ} {J₁ J₂ : Finset (Fin n)}
    (hJ₁ : J₁ ∈ discreteIntervals n) (hJ₂ : J₂ ∈ discreteIntervals n) :
    intervalCoeff (J₁ ∩ J₂) J₁ + intervalCoeff (J₁ ∩ J₂) J₂ ≤ 0 := by
  by_cases hne : (J₁ ∩ J₂).Nonempty
  · by_cases h12 : J₁ ⊆ J₂
    · rw [Finset.inter_eq_left.mpr h12]
      exact intervalCoeff_self_add_le_zero_of_subset hJ₁ hJ₂ h12
    · by_cases h21 : J₂ ⊆ J₁
      · rw [Finset.inter_eq_right.mpr h21, add_comm]
        exact intervalCoeff_self_add_le_zero_of_subset hJ₂ hJ₁ h21
      · have hc1 : intervalCoeff (J₁ ∩ J₂) J₁ = 0 :=
          intervalCoeff_inter_eq_zero_left hJ₁ hJ₂ h12 h21 hne
        have hc2 : intervalCoeff (J₁ ∩ J₂) J₂ = 0 := by
          rw [Finset.inter_comm]
          exact intervalCoeff_inter_eq_zero_left hJ₂ hJ₁ h21 h12 (Finset.inter_comm J₁ J₂ ▸ hne)
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, intervalCoeff_empty_left,
      intervalCoeff_empty_left, add_zero]

end GeneralWellPosedness

/-! ### 2. General-Family and Full MTF Well-Posedness, Bridges, and Basic Properties -/

section WellPosedness

@[simp]
theorem minmaxIntervalTerm_neg {n : ℕ} (r : ℕ) (lam sgn : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (I J : Finset (Fin n)) :
    minmaxIntervalTerm r lam sgn (-y) i I J = -minmaxIntervalTerm r lam (-sgn) y i I J := by
  simp only [minmaxIntervalTerm_def, localPolyProj_neg]
  ring

/-- The inner general-family min at any `J ∈ S_i` is bounded above by `familyLower`. -/
theorem familyInnerMin_le_familyLower {n : ℕ} {S_i : Finset (Finset (Fin n))} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) {J : Finset (Fin n)} (hJ : J ∈ S_i) :
    familyInnerMin S_i r lam y i J ≤ familyLower S_i r lam y i := by
  rw [familyLower_def, dite_eq_left ⟨J, hJ⟩]
  exact Finset.le_sup' (fun K ↦ familyInnerMin S_i r lam y i K) hJ

/-- `familyUpper` is bounded above by the inner general-family max at any `J ∈ S_i`. -/
theorem familyUpper_le_familyInnerMax {n : ℕ} {S_i : Finset (Finset (Fin n))} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) {J : Finset (Fin n)} (hJ : J ∈ S_i) :
    familyUpper S_i r lam y i ≤ familyInnerMax S_i r lam y i J := by
  rw [familyUpper_def, dite_eq_left ⟨J, hJ⟩]
  exact Finset.inf'_le (fun K ↦ familyInnerMax S_i r lam y i K) hJ

@[simp]
theorem familyInnerMin_neg {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    familyInnerMin S_i r lam (-y) i J = -familyInnerMax S_i r lam y i J := by
  rw [familyInnerMin_def, familyInnerMax_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rw [le_neg, Finset.sup'_le_iff]
      intro I hI
      rw [le_neg]
      calc (familySubintervals S_i J).inf' (familySubintervals_nonempty h)
              (fun K ↦ minmaxIntervalTerm r lam 1 (-y) i K J)
          ≤ minmaxIntervalTerm r lam 1 (-y) i I J := Finset.inf'_le _ hI
        _ = -minmaxIntervalTerm r lam (-1) y i I J := by rw [minmaxIntervalTerm_neg]
    · refine Finset.le_inf' _ _ fun I hI ↦ ?_
      rw [minmaxIntervalTerm_neg, neg_le_neg_iff]
      rw [show -(1 : ℝ) = -1 from rfl]
      exact Finset.le_sup' (fun K ↦ minmaxIntervalTerm r lam (-1) y i K J) hI
  · simp

@[simp]
theorem familyInnerMax_neg {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    familyInnerMax S_i r lam (-y) i J = -familyInnerMin S_i r lam y i J := by
  have h := familyInnerMin_neg S_i r lam (-y) i J
  rw [neg_neg] at h
  linarith

@[simp]
theorem familyLower_neg {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    familyLower S_i r lam (-y) i = -familyUpper S_i r lam y i := by
  rw [familyLower_def, familyUpper_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun J hJ ↦ ?_
      rw [familyInnerMin_neg, neg_le_neg_iff]
      exact Finset.inf'_le (fun K ↦ familyInnerMax S_i r lam y i K) hJ
    · rw [neg_le]
      refine Finset.le_inf' _ _ fun J hJ ↦ ?_
      rw [neg_le]
      have h1 := Finset.le_sup' (fun K ↦ familyInnerMin S_i r lam (-y) i K) hJ
      rw [familyInnerMin_neg] at h1
      exact h1
  · simp

@[simp]
theorem familyUpper_neg {n : ℕ} (S_i : Finset (Finset (Fin n))) (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    familyUpper S_i r lam (-y) i = -familyLower S_i r lam y i := by
  have h := familyLower_neg S_i r lam (-y) i
  rw [neg_neg] at h
  linarith

/-- Negation symmetry of the general-family Minmax Trend Filtering predicate. -/
theorem IsFamilyMinmaxTrendFilter.neg {n r : ℕ} {S : Fin n → Finset (Finset (Fin n))} {lam : ℝ}
    {y θhat : EuclideanSpace ℝ (Fin n)} (h : IsFamilyMinmaxTrendFilter S r lam y θhat) :
    IsFamilyMinmaxTrendFilter S r lam (-y) (-θhat) := by
  rw [isFamilyMinmaxTrendFilter_iff] at h ⊢
  intro i
  obtain ⟨hlo, hhi⟩ := h i
  rw [familyLower_neg, familyUpper_neg, PiLp.neg_apply]
  exact ⟨neg_le_neg hhi, neg_le_neg hlo⟩

/-- Pairwise inner comparison for general-family MTF over any intersection-closed interval
collection `S_i` at `i` when `0 ≤ lam`. -/
theorem familyInnerMin_le_familyInnerMax {n r : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n}
    (hS : IsClosedIntervalAt i S_i) {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) {J₁ J₂ : Finset (Fin n)} (hJ₁ : J₁ ∈ S_i) (hJ₂ : J₂ ∈ S_i) :
    familyInnerMin S_i r lam y i J₁ ≤ familyInnerMax S_i r lam y i J₂ := by
  obtain ⟨_, hS_mem, hS_inter⟩ := isClosedIntervalAt_iff.mp hS
  rw [familyInnerMin_def, familyInnerMax_def, dite_eq_left hJ₁, dite_eq_left hJ₂]
  have h1 : (fun I ↦ minmaxIntervalTerm r lam 1 y i I J₁) =
      fun I ↦ localPolyProj r I y i + intervalCoeff I J₁ * (2 * lam / (I.card : ℝ)) := by
    funext I; rw [minmaxIntervalTerm_def]; ring
  have h2 : (fun I ↦ minmaxIntervalTerm r lam (-1) y i I J₂) =
      fun I ↦ localPolyProj r I y i - intervalCoeff I J₂ * (2 * lam / (I.card : ℝ)) := by
    funext I; rw [minmaxIntervalTerm_def]; ring
  rw [h1, h2]
  exact prop_welldefn_inner hS_inter (fun I ↦ localPolyProj r I y i)
    (fun I ↦ 2 * lam / (I.card : ℝ))
    (fun I _ ↦ div_nonneg (by linarith) (Nat.cast_nonneg _))
    intervalCoeff
    (fun K₁ hK₁ K₂ hK₂ ↦ lem_cij_condition (hS_mem K₁ hK₁).1 (hS_mem K₂ hK₂).1) hJ₁ hJ₂

/-- Well-posedness of general-family MTF: the max-min lower bound never exceeds the min-max upper
bound for any `IsClosedIntervalAt i S_i` and `0 ≤ lam`. -/
theorem familyLower_le_familyUpper {n r : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n}
    (hS : IsClosedIntervalAt i S_i) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n)) :
    familyLower S_i r lam y i ≤ familyUpper S_i r lam y i := by
  have hSne : S_i.Nonempty := (isClosedIntervalAt_iff.mp hS).1
  rw [familyLower_def, familyUpper_def, dite_eq_left hSne, dite_eq_left hSne]
  refine Finset.sup'_le _ _ fun J₁ hJ₁ ↦ Finset.le_inf' _ _ fun J₂ hJ₂ ↦ ?_
  exact familyInnerMin_le_familyInnerMax hS hlam y hJ₁ hJ₂

/-- The max-min lower bound defines a valid general-family MTF estimator. -/
theorem isFamilyMinmaxTrendFilter_familyLower {n r : ℕ} {S : Fin n → Finset (Finset (Fin n))}
    (hS : IsClosedIntervalFamily S) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n)) :
    IsFamilyMinmaxTrendFilter S r lam y (WithLp.toLp 2 fun i ↦ familyLower (S i) r lam y i) := by
  rw [isFamilyMinmaxTrendFilter_iff]
  intro i
  exact ⟨le_rfl, familyLower_le_familyUpper (isClosedIntervalFamily_iff.mp hS i) hlam y⟩

/-- The min-max upper bound defines a valid general-family MTF estimator. -/
theorem isFamilyMinmaxTrendFilter_familyUpper {n r : ℕ} {S : Fin n → Finset (Finset (Fin n))}
    (hS : IsClosedIntervalFamily S) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n)) :
    IsFamilyMinmaxTrendFilter S r lam y (WithLp.toLp 2 fun i ↦ familyUpper (S i) r lam y i) := by
  rw [isFamilyMinmaxTrendFilter_iff]
  intro i
  exact ⟨familyLower_le_familyUpper (isClosedIntervalFamily_iff.mp hS i) hlam y, le_rfl⟩

/-- The pointwise midpoint of the general-family bounds defines a valid general-family MTF
estimator. -/
theorem isFamilyMinmaxTrendFilter_midpoint {n r : ℕ} {S : Fin n → Finset (Finset (Fin n))}
    (hS : IsClosedIntervalFamily S) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n)) :
    IsFamilyMinmaxTrendFilter S r lam y
      (WithLp.toLp 2 fun i ↦ (familyLower (S i) r lam y i + familyUpper (S i) r lam y i) / 2) := by
  rw [isFamilyMinmaxTrendFilter_iff]
  intro i
  have hle := familyLower_le_familyUpper (isClosedIntervalFamily_iff.mp hS i) (r := r) hlam y
  change familyLower (S i) r lam y i ≤
      (familyLower (S i) r lam y i + familyUpper (S i) r lam y i) / 2 ∧
    (familyLower (S i) r lam y i + familyUpper (S i) r lam y i) / 2 ≤
      familyUpper (S i) r lam y i
  constructor <;> linarith

/-- Existence of a general-family MTF estimator for any `IsClosedIntervalFamily S` and `0 ≤ lam`. -/
theorem exists_isFamilyMinmaxTrendFilter {n r : ℕ} {S : Fin n → Finset (Finset (Fin n))}
    (hS : IsClosedIntervalFamily S) {lam : ℝ} (hlam : 0 ≤ lam) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ θhat : EuclideanSpace ℝ (Fin n), IsFamilyMinmaxTrendFilter S r lam y θhat :=
  ⟨WithLp.toLp 2 fun i ↦ familyLower (S i) r lam y i,
    isFamilyMinmaxTrendFilter_familyLower hS hlam y⟩

/-- At `lam = 0`, the general-family max-min lower bound reduces to `y i` whenever `{i} ∈ S_i`. -/
theorem familyLower_zero {n r : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n}
    (hS : IsClosedIntervalAt i S_i) (hsing : ({i} : Finset (Fin n)) ∈ S_i)
    (y : EuclideanSpace ℝ (Fin n)) :
    familyLower S_i r 0 y i = y i := by
  obtain ⟨hSne, hS_mem, _⟩ := isClosedIntervalAt_iff.mp hS
  refine le_antisymm ?_ ?_
  · rw [familyLower_def, dite_eq_left hSne]
    refine Finset.sup'_le _ _ fun J hJ ↦ ?_
    have hiJ : i ∈ J := (hS_mem J hJ).2
    rw [familyInnerMin_def, dite_eq_left hJ]
    have hmem : ({i} : Finset (Fin n)) ∈ familySubintervals S_i J :=
      mem_familySubintervals.mpr ⟨hsing, Finset.singleton_subset_iff.mpr hiJ⟩
    calc (familySubintervals S_i J).inf' (familySubintervals_nonempty hJ)
            (fun I ↦ minmaxIntervalTerm r 0 1 y i I J)
        ≤ minmaxIntervalTerm r 0 1 y i {i} J := Finset.inf'_le _ hmem
      _ = y i := by
        simp only [minmaxIntervalTerm_def, mul_zero, zero_mul, zero_div, add_zero,
          localPolyProj_singleton]
  · have hinner : y i ≤ familyInnerMin S_i r 0 y i {i} := by
      rw [familyInnerMin_def, dite_eq_left hsing]
      refine Finset.le_inf' _ _ fun I hI ↦ ?_
      obtain ⟨hI_S, hsub⟩ := mem_familySubintervals.mp hI
      have hiI : i ∈ I := (hS_mem I hI_S).2
      have hIeq : I = {i} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hiI)
      subst hIeq
      simp only [minmaxIntervalTerm_def, mul_zero, zero_mul, zero_div, add_zero,
        localPolyProj_singleton, le_refl]
    exact hinner.trans (familyInnerMin_le_familyLower r 0 y i hsing)

/-- At `lam = 0`, the general-family min-max upper bound reduces to `y i` whenever `{i} ∈ S_i`. -/
theorem familyUpper_zero {n r : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n}
    (hS : IsClosedIntervalAt i S_i) (hsing : ({i} : Finset (Fin n)) ∈ S_i)
    (y : EuclideanSpace ℝ (Fin n)) :
    familyUpper S_i r 0 y i = y i := by
  have h := familyLower_neg S_i r 0 y i
  rw [familyLower_zero hS hsing, PiLp.neg_apply] at h
  linarith

/-- Bridge: `familyInnerMin` on `intervalsContaining i` agrees with `minmaxInnerMin` on every
discrete interval `J`. -/
theorem familyInnerMin_intervalsContaining {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) :
    familyInnerMin (intervalsContaining i) r lam y i J = minmaxInnerMin r lam y i J := by
  rw [familyInnerMin_def, minmaxInnerMin_def]
  by_cases hi : i ∈ J
  · have hmem : J ∈ intervalsContaining i := mem_intervalsContaining.mpr ⟨hJ, hi⟩
    rw [dite_eq_left hmem, dite_eq_left hi]
    exact Finset.inf'_congr _ (familySubintervals_intervalsContaining i J) fun _ _ ↦ rfl
  · have hnot : J ∉ intervalsContaining i := fun h ↦ hi (mem_intervalsContaining.mp h).2
    rw [dite_eq_right hnot, dite_eq_right hi]

/-- Bridge: `familyInnerMax` on `intervalsContaining i` agrees with `minmaxInnerMax` on every
discrete interval `J`. -/
theorem familyInnerMax_intervalsContaining {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) :
    familyInnerMax (intervalsContaining i) r lam y i J = minmaxInnerMax r lam y i J := by
  rw [familyInnerMax_def, minmaxInnerMax_def]
  by_cases hi : i ∈ J
  · have hmem : J ∈ intervalsContaining i := mem_intervalsContaining.mpr ⟨hJ, hi⟩
    rw [dite_eq_left hmem, dite_eq_left hi]
    exact Finset.sup'_congr _ (familySubintervals_intervalsContaining i J) fun _ _ ↦ rfl
  · have hnot : J ∉ intervalsContaining i := fun h ↦ hi (mem_intervalsContaining.mp h).2
    rw [dite_eq_right hnot, dite_eq_right hi]

/-- Bridge: `familyLower` on `intervalsContaining i` equals `minmaxLower`. -/
theorem familyLower_intervalsContaining {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    familyLower (intervalsContaining i) r lam y i = minmaxLower r lam y i := by
  rw [familyLower_def, minmaxLower_def, dite_eq_left (intervalsContaining_nonempty i)]
  exact Finset.sup'_congr _ rfl fun J hJ ↦
    familyInnerMin_intervalsContaining r lam y i (mem_intervalsContaining.mp hJ).1

/-- Bridge: `familyUpper` on `intervalsContaining i` equals `minmaxUpper`. -/
theorem familyUpper_intervalsContaining {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    familyUpper (intervalsContaining i) r lam y i = minmaxUpper r lam y i := by
  rw [familyUpper_def, minmaxUpper_def, dite_eq_left (intervalsContaining_nonempty i)]
  exact Finset.inf'_congr _ rfl fun J hJ ↦
    familyInnerMax_intervalsContaining r lam y i (mem_intervalsContaining.mp hJ).1

/-- Bridge: `IsFamilyMinmaxTrendFilter intervalsContaining` is equivalent to
`IsMinmaxTrendFilter`. -/
theorem isFamilyMinmaxTrendFilter_intervalsContaining_iff {n : ℕ} (r : ℕ) (lam : ℝ)
    (y θhat : EuclideanSpace ℝ (Fin n)) :
    IsFamilyMinmaxTrendFilter (intervalsContaining (n := n)) r lam y θhat ↔
      IsMinmaxTrendFilter r lam y θhat := by
  rw [isFamilyMinmaxTrendFilter_iff, isMinmaxTrendFilter_iff]
  simp only [familyLower_intervalsContaining, familyUpper_intervalsContaining]

/-- Bridge: `familyBiasPos` on `intervalsContaining i` equals `biasPos` on every discrete
interval `J`. -/
theorem familyBiasPos_intervalsContaining {n : ℕ} (r : ℕ) (i : Fin n) {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) (θstar : EuclideanSpace ℝ (Fin n)) :
    familyBiasPos (intervalsContaining i) r i J θstar = biasPos r i J θstar := by
  rw [familyBiasPos_def, biasPos_def]
  by_cases hi : i ∈ J
  · have hmem : J ∈ intervalsContaining i := mem_intervalsContaining.mpr ⟨hJ, hi⟩
    rw [dite_eq_left hmem, dite_eq_left hi]
    exact Finset.sup'_congr _ (familySubintervals_intervalsContaining i J) fun _ _ ↦ rfl
  · have hnot : J ∉ intervalsContaining i := fun h ↦ hi (mem_intervalsContaining.mp h).2
    rw [dite_eq_right hnot, dite_eq_right hi]

/-- Bridge: `familyBiasNeg` on `intervalsContaining i` equals `biasNeg` on every discrete
interval `J`. -/
theorem familyBiasNeg_intervalsContaining {n : ℕ} (r : ℕ) (i : Fin n) {J : Finset (Fin n)}
    (hJ : J ∈ discreteIntervals n) (θstar : EuclideanSpace ℝ (Fin n)) :
    familyBiasNeg (intervalsContaining i) r i J θstar = biasNeg r i J θstar := by
  rw [familyBiasNeg_def, biasNeg_def]
  by_cases hi : i ∈ J
  · have hmem : J ∈ intervalsContaining i := mem_intervalsContaining.mpr ⟨hJ, hi⟩
    rw [dite_eq_left hmem, dite_eq_left hi]
    exact Finset.inf'_congr _ (familySubintervals_intervalsContaining i J) fun _ _ ↦ rfl
  · have hnot : J ∉ intervalsContaining i := fun h ↦ hi (mem_intervalsContaining.mp h).2
    rw [dite_eq_right hnot, dite_eq_right hi]

/-- The inner min-max lower term at any interval `J` containing `i` is bounded above by
`minmaxLower`. -/
theorem minmaxInnerMin_le_minmaxLower {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {i : Fin n} {J : Finset (Fin n)}
    (hJ : J ∈ intervalsContaining i) :
    minmaxInnerMin r lam y i J ≤ minmaxLower r lam y i := by
  rw [minmaxLower_def]
  exact Finset.le_sup' (fun K ↦ minmaxInnerMin r lam y i K) hJ

/-- `minmaxUpper` is bounded above by the inner max-min upper term at any interval `J` containing
`i`. -/
theorem minmaxUpper_le_minmaxInnerMax {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {i : Fin n} {J : Finset (Fin n)}
    (hJ : J ∈ intervalsContaining i) :
    minmaxUpper r lam y i ≤ minmaxInnerMax r lam y i J := by
  rw [minmaxUpper_def]
  exact Finset.inf'_le (fun K ↦ minmaxInnerMax r lam y i K) hJ

@[simp]
theorem minmaxInnerMin_neg {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    minmaxInnerMin r lam (-y) i J = -minmaxInnerMax r lam y i J := by
  rw [minmaxInnerMin_def, minmaxInnerMax_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · rw [le_neg, Finset.sup'_le_iff]
      intro I hI
      rw [le_neg]
      calc (subintervalsContaining i J).inf' (subintervalsContaining_nonempty h)
              (fun K ↦ minmaxIntervalTerm r lam 1 (-y) i K J)
          ≤ minmaxIntervalTerm r lam 1 (-y) i I J := Finset.inf'_le _ hI
        _ = -minmaxIntervalTerm r lam (-1) y i I J := by
          rw [minmaxIntervalTerm_neg]
    · refine Finset.le_inf' _ _ fun I hI ↦ ?_
      rw [minmaxIntervalTerm_neg, neg_le_neg_iff]
      rw [show -(1 : ℝ) = -1 from rfl]
      exact Finset.le_sup' (fun K ↦ minmaxIntervalTerm r lam (-1) y i K J) hI
  · simp

@[simp]
theorem minmaxInnerMax_neg {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) (J : Finset (Fin n)) :
    minmaxInnerMax r lam (-y) i J = -minmaxInnerMin r lam y i J := by
  have h := minmaxInnerMin_neg r lam (-y) i J
  rw [neg_neg] at h
  linarith

@[simp]
theorem minmaxLower_neg {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxLower r lam (-y) i = -minmaxUpper r lam y i := by
  rw [← familyLower_intervalsContaining, ← familyUpper_intervalsContaining]
  exact familyLower_neg (intervalsContaining i) r lam y i

@[simp]
theorem minmaxUpper_neg {n : ℕ} (r : ℕ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxUpper r lam (-y) i = -minmaxLower r lam y i := by
  have h := minmaxLower_neg r lam (-y) i
  rw [neg_neg] at h
  linarith

/-- Negation symmetry of the Minmax Trend Filtering predicate. -/
theorem IsMinmaxTrendFilter.neg {n r : ℕ} {lam : ℝ}
    {y θhat : EuclideanSpace ℝ (Fin n)} (h : IsMinmaxTrendFilter r lam y θhat) :
    IsMinmaxTrendFilter r lam (-y) (-θhat) := by
  rw [← isFamilyMinmaxTrendFilter_intervalsContaining_iff] at h ⊢
  exact h.neg

/-- Core comparison between the inner min of `J₁` and inner max of `J₂` for any two intervals
containing `i`. -/
theorem minmaxInnerMin_le_minmaxInnerMax {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) {J₁ J₂ : Finset (Fin n)}
    (hJ₁ : J₁ ∈ intervalsContaining i) (hJ₂ : J₂ ∈ intervalsContaining i) :
    minmaxInnerMin r lam y i J₁ ≤ minmaxInnerMax r lam y i J₂ := by
  rw [← familyInnerMin_intervalsContaining r lam y i (mem_intervalsContaining.mp hJ₁).1,
    ← familyInnerMax_intervalsContaining r lam y i (mem_intervalsContaining.mp hJ₂).1]
  exact familyInnerMin_le_familyInnerMax (isClosedIntervalAt_intervalsContaining i) hlam y hJ₁ hJ₂

/-- Well-posedness of Minmax Trend Filtering: the max-min lower bound never exceeds the min-max
upper bound when `0 ≤ lam`. -/
theorem minmaxLower_le_minmaxUpper {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxLower r lam y i ≤ minmaxUpper r lam y i := by
  rw [← familyLower_intervalsContaining, ← familyUpper_intervalsContaining]
  exact familyLower_le_familyUpper (isClosedIntervalAt_intervalsContaining i) hlam y

/-- The max-min lower bound itself defines a valid Minmax Trend Filtering estimator. -/
theorem isMinmaxTrendFilter_minmaxLower {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinmaxTrendFilter r lam y (WithLp.toLp 2 (minmaxLower r lam y)) := by
  rw [isMinmaxTrendFilter_iff]
  intro i
  exact ⟨le_rfl, minmaxLower_le_minmaxUpper hlam y i⟩

/-- The min-max upper bound itself defines a valid Minmax Trend Filtering estimator. -/
theorem isMinmaxTrendFilter_minmaxUpper {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinmaxTrendFilter r lam y (WithLp.toLp 2 (minmaxUpper r lam y)) := by
  rw [isMinmaxTrendFilter_iff]
  intro i
  exact ⟨minmaxLower_le_minmaxUpper hlam y i, le_rfl⟩

/-- The pointwise midpoint of the max-min lower and min-max upper bounds defines a valid Minmax
Trend Filtering estimator. -/
theorem isMinmaxTrendFilter_midpoint {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsMinmaxTrendFilter r lam y
      (WithLp.toLp 2 fun i ↦ (minmaxLower r lam y i + minmaxUpper r lam y i) / 2) := by
  rw [isMinmaxTrendFilter_iff]
  intro i
  have hle := minmaxLower_le_minmaxUpper hlam (r := r) y i
  change minmaxLower r lam y i ≤ (minmaxLower r lam y i + minmaxUpper r lam y i) / 2 ∧
    (minmaxLower r lam y i + minmaxUpper r lam y i) / 2 ≤ minmaxUpper r lam y i
  constructor <;> linarith

/-- Existence of a Minmax Trend Filtering estimator for any `0 ≤ lam` and data vector `y`. -/
theorem exists_isMinmaxTrendFilter {n r : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∃ θhat : EuclideanSpace ℝ (Fin n), IsMinmaxTrendFilter r lam y θhat :=
  ⟨WithLp.toLp 2 (minmaxLower r lam y), isMinmaxTrendFilter_minmaxLower hlam y⟩

/-- At `lam = 0`, the max-min lower bound reduces to the observation `y i`. -/
@[simp]
theorem minmaxLower_zero {n r : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxLower r 0 y i = y i := by
  rw [← familyLower_intervalsContaining]
  exact familyLower_zero (isClosedIntervalAt_intervalsContaining i)
    (mem_intervalsContaining.mpr ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i⟩)
    y

/-- At `lam = 0`, the min-max upper bound reduces to the observation `y i`. -/
@[simp]
theorem minmaxUpper_zero {n r : ℕ} (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    minmaxUpper r 0 y i = y i := by
  have h := minmaxLower_neg r 0 y i
  rw [minmaxLower_zero, PiLp.neg_apply] at h
  linarith

/-- At `lam = 0`, the unique Minmax Trend Filtering estimator is the observation vector `y`. -/
@[simp]
theorem isMinmaxTrendFilter_zero_iff {n r : ℕ} (y θhat : EuclideanSpace ℝ (Fin n)) :
    IsMinmaxTrendFilter r 0 y θhat ↔ θhat = y := by
  rw [isMinmaxTrendFilter_iff]
  constructor
  · intro h
    ext i
    obtain ⟨hlo, hhi⟩ := h i
    rw [minmaxLower_zero] at hlo
    rw [minmaxUpper_zero] at hhi
    exact le_antisymm hhi hlo
  · rintro rfl i
    rw [minmaxLower_zero, minmaxUpper_zero]
    exact ⟨le_rfl, le_rfl⟩

end WellPosedness

/-! ### 3. Intermediate Deterministic Error Bound -/

section IntermediateDeterm

/-- General-family intermediate standard error
`tildeSE(S_i, i, J, lam, M) = max_{I ∈ S_i : I ⊆ J} (M / √|I| - 2λ C_{I,J} / |I|)`. -/
noncomputable def familyTildeSE {n : ℕ} (S_i : Finset (Finset (Fin n))) (i : Fin n)
    (J : Finset (Fin n)) (lam M : ℝ) : ℝ :=
  let _ := i
  if h : J ∈ S_i then
    (familySubintervals S_i J).sup' (familySubintervals_nonempty h)
      fun I ↦ M / Real.sqrt (I.card : ℝ) - 2 * lam * intervalCoeff I J / (I.card : ℝ)
  else 0

theorem familyTildeSE_def {n : ℕ} (S_i : Finset (Finset (Fin n))) (i : Fin n)
    (J : Finset (Fin n)) (lam M : ℝ) :
    familyTildeSE S_i i J lam M =
      if h : J ∈ S_i then
        (familySubintervals S_i J).sup' (familySubintervals_nonempty h)
          fun I ↦ M / Real.sqrt (I.card : ℝ) - 2 * lam * intervalCoeff I J / (I.card : ℝ)
      else 0 := by
  rw [familyTildeSE]

/-- Monotonicity of `familyTildeSE` in the noise bound `M`. -/
theorem familyTildeSE_mono_M {n : ℕ} (S_i : Finset (Finset (Fin n))) (i : Fin n)
    (J : Finset (Fin n)) (lam : ℝ) {M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) :
    familyTildeSE S_i i J lam M₁ ≤ familyTildeSE S_i i J lam M₂ := by
  rw [familyTildeSE_def, familyTildeSE_def]
  split_ifs with h
  · refine Finset.sup'_le _ _ fun I hI ↦ ?_
    have hdiv : M₁ / Real.sqrt (I.card : ℝ) ≤ M₂ / Real.sqrt (I.card : ℝ) :=
      div_le_div_of_nonneg_right hM (Real.sqrt_nonneg _)
    have hterm : M₁ / Real.sqrt (I.card : ℝ) - 2 * lam * intervalCoeff I J / (I.card : ℝ) ≤
        M₂ / Real.sqrt (I.card : ℝ) - 2 * lam * intervalCoeff I J / (I.card : ℝ) := by
      linarith
    exact hterm.trans (Finset.le_sup' (fun K ↦
      M₂ / Real.sqrt (K.card : ℝ) - 2 * lam * intervalCoeff K J / (K.card : ℝ)) hI)
  · exact le_rfl

/-- Nonnegativity of `familyTildeSE` whenever `J ∈ S_i`, `0 ≤ M`, and `0 ≤ lam`. -/
theorem familyTildeSE_nonneg {n : ℕ} {S_i : Finset (Finset (Fin n))} (i : Fin n)
    {J : Finset (Fin n)} (hJ : J ∈ S_i) {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) :
    0 ≤ familyTildeSE S_i i J lam M := by
  rw [familyTildeSE_def, dite_eq_left hJ]
  have hmem : J ∈ familySubintervals S_i J :=
    mem_familySubintervals.mpr ⟨hJ, Finset.Subset.rfl⟩
  have h1 : 0 ≤ M / Real.sqrt (J.card : ℝ) := div_nonneg hM (Real.sqrt_nonneg _)
  have h2 : 2 * lam * intervalCoeff J J ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (intervalCoeff_self_nonpos J)
  have h3 : 2 * lam * intervalCoeff J J / (J.card : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h2 (Nat.cast_nonneg _)
  have hterm : 0 ≤ M / Real.sqrt (J.card : ℝ) - 2 * lam * intervalCoeff J J / (J.card : ℝ) := by
    linarith
  exact hterm.trans (Finset.le_sup' (fun I ↦
    M / Real.sqrt (I.card : ℝ) - 2 * lam * intervalCoeff I J / (I.card : ℝ)) hmem)

/-- Intermediate standard error quantity for full MTF, defined via `familyTildeSE`. -/
noncomputable def tildeSE {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n)) (lam : ℝ)
    (eps : EuclideanSpace ℝ (Fin n)) : ℝ :=
  familyTildeSE (intervalsContaining i) i J lam (effNoise r eps)

theorem tildeSE_def {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n)) (lam : ℝ)
    (eps : EuclideanSpace ℝ (Fin n)) :
    tildeSE r i J lam eps =
      familyTildeSE (intervalsContaining i) i J lam (effNoise r eps) := by
  rw [tildeSE]

/-- Nonnegativity of `tildeSE` whenever `J ∈ intervalsContaining i` and `0 ≤ lam`. -/
theorem tildeSE_nonneg {n : ℕ} (r : ℕ) {i : Fin n} {J : Finset (Fin n)}
    (hJ : J ∈ intervalsContaining i) {lam : ℝ} (hlam : 0 ≤ lam)
    (eps : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tildeSE r i J lam eps := by
  rw [tildeSE_def]
  exact familyTildeSE_nonneg i hJ hlam (effNoise_nonneg r eps)

/-- Pointwise bound on `|localPolyProj r I eps i|` in terms of `localEffNoise S_i r i eps / √|I|`.
-/
theorem abs_localPolyProj_le_localEffNoise_div_sqrt {n : ℕ} {S_i : Finset (Finset (Fin n))}
    (r : ℕ) (eps : EuclideanSpace ℝ (Fin n)) {i : Fin n} {I : Finset (Fin n)}
    (hI_S : I ∈ S_i) (hI_int : I ∈ discreteIntervals n) :
    |localPolyProj r I eps i| ≤ localEffNoise S_i r i eps / Real.sqrt (I.card : ℝ) := by
  have hpos : (0 : ℝ) < Real.sqrt (I.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI_int))
  refine (le_div_iff₀ hpos).mpr ?_
  rw [localEffNoise_def, dite_eq_left ⟨I, hI_S⟩]
  exact Finset.le_sup' (fun K ↦ |localPolyProj r K eps i| * Real.sqrt (K.card : ℝ)) hI_S

/-- Pointwise bound on `|localPolyProj r I eps i|` in terms of `effNoise r eps / √|I|`. -/
theorem abs_localPolyProj_le_effNoise_div_sqrt {n : ℕ} (r : ℕ)
    (eps : EuclideanSpace ℝ (Fin n)) {I : Finset (Fin n)} (hI : I ∈ discreteIntervals n)
    {i : Fin n} (hi : i ∈ I) :
    |localPolyProj r I eps i| ≤ effNoise r eps / Real.sqrt (I.card : ℝ) := by
  have hpos : (0 : ℝ) < Real.sqrt (I.card : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI))
  exact (le_div_iff₀ hpos).mpr (abs_localPolyProj_mul_sqrt_le_effNoise r eps hI hi)

/-- Per-interval intermediate deterministic error bound for general-family MTF (`\label{lem:determ}`
): for any `J ∈ S i`, the estimation error is sandwiched between `familyBiasNeg - familyTildeSE`
and `familyBiasPos + familyTildeSE`. -/
theorem isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE {n r : ℕ}
    {S : Fin n → Finset (Finset (Fin n))} (hS : IsClosedIntervalFamily S) {lam : ℝ}
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsFamilyMinmaxTrendFilter S r lam (θstar + eps) θhat)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ S i) :
    familyBiasNeg (S i) r i J θstar -
        familyTildeSE (S i) i J lam (localEffNoise (S i) r i eps) ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤
        familyBiasPos (S i) r i J θstar +
          familyTildeSE (S i) i J lam (localEffNoise (S i) r i eps) := by
  obtain ⟨_, hS_mem, _⟩ := isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)
  obtain ⟨hlo, hhi⟩ := isFamilyMinmaxTrendFilter_iff.mp hhat i
  constructor
  · have hmin : familyInnerMin (S i) r lam (θstar + eps) i J ≤ θhat i :=
      (familyInnerMin_le_familyLower r lam (θstar + eps) i hJ).trans hlo
    refine le_trans ?_ (sub_le_sub_right hmin (θstar i))
    rw [le_sub_iff_add_le, familyInnerMin_def, dite_eq_left hJ]
    refine Finset.le_inf' _ _ fun I hI ↦ ?_
    obtain ⟨hI_S, _⟩ := mem_familySubintervals.mp hI
    have hI_int : I ∈ discreteIntervals n := (hS_mem I hI_S).1
    have hbias : familyBiasNeg (S i) r i J θstar ≤ localPolyProj r I θstar i - θstar i := by
      rw [familyBiasNeg_def, dite_eq_left hJ]
      exact Finset.inf'_le (fun K ↦ localPolyProj r K θstar i - θstar i) hI
    have hse : localEffNoise (S i) r i eps / Real.sqrt (I.card : ℝ) -
        2 * lam * intervalCoeff I J / (I.card : ℝ) ≤
        familyTildeSE (S i) i J lam (localEffNoise (S i) r i eps) := by
      rw [familyTildeSE_def, dite_eq_left hJ]
      exact Finset.le_sup' (fun K ↦
        localEffNoise (S i) r i eps / Real.sqrt (K.card : ℝ) -
          2 * lam * intervalCoeff K J / (K.card : ℝ)) hI
    have heps : -(localEffNoise (S i) r i eps / Real.sqrt (I.card : ℝ)) ≤
        localPolyProj r I eps i :=
      (abs_le.mp (abs_localPolyProj_le_localEffNoise_div_sqrt r eps hI_S hI_int)).1
    have hterm : minmaxIntervalTerm r lam 1 (θstar + eps) i I J =
        localPolyProj r I θstar i + localPolyProj r I eps i +
          2 * lam * intervalCoeff I J / (I.card : ℝ) := by
      rw [minmaxIntervalTerm_def, localPolyProj_add]
      ring
    linarith
  · have hmax : θhat i ≤ familyInnerMax (S i) r lam (θstar + eps) i J :=
      hhi.trans (familyUpper_le_familyInnerMax r lam (θstar + eps) i hJ)
    refine (sub_le_sub_right hmax (θstar i)).trans ?_
    rw [sub_le_iff_le_add, familyInnerMax_def, dite_eq_left hJ]
    refine Finset.sup'_le _ _ fun I hI ↦ ?_
    obtain ⟨hI_S, _⟩ := mem_familySubintervals.mp hI
    have hI_int : I ∈ discreteIntervals n := (hS_mem I hI_S).1
    have hbias : localPolyProj r I θstar i - θstar i ≤ familyBiasPos (S i) r i J θstar := by
      rw [familyBiasPos_def, dite_eq_left hJ]
      exact Finset.le_sup' (fun K ↦ localPolyProj r K θstar i - θstar i) hI
    have hse : localEffNoise (S i) r i eps / Real.sqrt (I.card : ℝ) -
        2 * lam * intervalCoeff I J / (I.card : ℝ) ≤
        familyTildeSE (S i) i J lam (localEffNoise (S i) r i eps) := by
      rw [familyTildeSE_def, dite_eq_left hJ]
      exact Finset.le_sup' (fun K ↦
        localEffNoise (S i) r i eps / Real.sqrt (K.card : ℝ) -
          2 * lam * intervalCoeff K J / (K.card : ℝ)) hI
    have heps : localPolyProj r I eps i ≤
        localEffNoise (S i) r i eps / Real.sqrt (I.card : ℝ) :=
      (le_abs_self _).trans (abs_localPolyProj_le_localEffNoise_div_sqrt r eps hI_S hI_int)
    have hterm : minmaxIntervalTerm r lam (-1) (θstar + eps) i I J =
        localPolyProj r I θstar i + localPolyProj r I eps i -
          2 * lam * intervalCoeff I J / (I.card : ℝ) := by
      rw [minmaxIntervalTerm_def, localPolyProj_add]
      ring
    linarith

/-- Extremal `max` / `min` form of `lem:determ` for any `IsClosedIntervalFamily S`. -/
theorem isFamilyMinmaxTrendFilter_determ_intermediate {n r : ℕ}
    {S : Fin n → Finset (Finset (Fin n))} (hS : IsClosedIntervalFamily S) {lam : ℝ}
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsFamilyMinmaxTrendFilter S r lam (θstar + eps) θhat) (i : Fin n) :
    ((S i).sup' (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).1 fun J ↦
        familyBiasNeg (S i) r i J θstar -
          familyTildeSE (S i) i J lam (localEffNoise (S i) r i eps)) ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤
        (S i).inf' (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).1 fun J ↦
          familyBiasPos (S i) r i J θstar +
            familyTildeSE (S i) i J lam (localEffNoise (S i) r i eps) := by
  constructor
  · refine Finset.sup'_le _ _ fun J hJ ↦ ?_
    exact (isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE hS hhat hJ).1
  · refine Finset.le_inf' _ _ fun J hJ ↦ ?_
    exact (isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE hS hhat hJ).2

/-- Per-interval intermediate deterministic error bound for full MTF: for any `J` containing `i`,
the estimation error is sandwiched between `biasNeg - tildeSE` and `biasPos + tildeSE`. -/
theorem isMinmaxTrendFilter_sub_le_bias_add_tildeSE {n r : ℕ} {lam : ℝ}
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsMinmaxTrendFilter r lam (θstar + eps) θhat)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ intervalsContaining i) :
    biasNeg r i J θstar - tildeSE r i J lam eps ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤ biasPos r i J θstar + tildeSE r i J lam eps := by
  have hhatF : IsFamilyMinmaxTrendFilter (intervalsContaining (n := n)) r lam (θstar + eps) θhat :=
    (isFamilyMinmaxTrendFilter_intervalsContaining_iff r lam (θstar + eps) θhat).mpr hhat
  obtain ⟨hlo, hhi⟩ := isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE
    (isClosedIntervalFamily_intervalsContaining n) hhatF hJ
  have hJ_int : J ∈ discreteIntervals n := (mem_intervalsContaining.mp hJ).1
  rw [familyBiasNeg_intervalsContaining r i hJ_int] at hlo
  rw [familyBiasPos_intervalsContaining r i hJ_int] at hhi
  have hM : localEffNoise (intervalsContaining i) r i eps ≤ effNoise r eps :=
    localEffNoise_le_effNoise r i (fun _ hI ↦ mem_intervalsContaining.mp hI) eps
  have hse : familyTildeSE (intervalsContaining i) i J lam
        (localEffNoise (intervalsContaining i) r i eps) ≤ tildeSE r i J lam eps := by
    rw [tildeSE_def]
    exact familyTildeSE_mono_M (intervalsContaining i) i J lam hM
  exact ⟨by linarith, by linarith⟩

/-- Extremal `max` / `min` form of the intermediate deterministic error bound over all intervals
`J` containing `i`. -/
theorem isMinmaxTrendFilter_determ_intermediate {n r : ℕ} {lam : ℝ}
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsMinmaxTrendFilter r lam (θstar + eps) θhat) (i : Fin n) :
    ((intervalsContaining i).sup' (intervalsContaining_nonempty i) fun J ↦
        biasNeg r i J θstar - tildeSE r i J lam eps) ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤
        (intervalsContaining i).inf' (intervalsContaining_nonempty i) fun J ↦
          biasPos r i J θstar + tildeSE r i J lam eps := by
  constructor
  · refine Finset.sup'_le _ _ fun J hJ ↦ ?_
    exact (isMinmaxTrendFilter_sub_le_bias_add_tildeSE hhat hJ).1
  · refine Finset.le_inf' _ _ fun J hJ ↦ ?_
    exact (isMinmaxTrendFilter_sub_le_bias_add_tildeSE hhat hJ).2

end IntermediateDeterm

/-! ### 4. Quadratic Optimization Lemma -/

section QuadraticOpt

/-- Optimization objective `OPT(M, lam, N) = sup_{x ∈ [1, N]} (M / √x - lam / x)`. -/
noncomputable def optProblem (M lam N : ℝ) : ℝ :=
  sSup ((fun x ↦ M / Real.sqrt x - lam / x) '' Set.Icc (1 : ℝ) N)

theorem optProblem_def (M lam N : ℝ) :
    optProblem M lam N = sSup ((fun x ↦ M / Real.sqrt x - lam / x) '' Set.Icc (1 : ℝ) N) := by
  rw [optProblem]

private lemma bddAbove_optSet (M lam N : ℝ) :
    BddAbove ((fun x ↦ M / Real.sqrt x - lam / x) '' Set.Icc (1 : ℝ) N) := by
  refine ⟨|M| + |lam|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx1 : 1 ≤ x := hx.1
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx1
  have h1 : M / Real.sqrt x ≤ |M| := by
    calc M / Real.sqrt x ≤ |M| / Real.sqrt x :=
          div_le_div_of_nonneg_right (le_abs_self M) (by positivity)
      _ ≤ |M| / 1 := div_le_div_of_nonneg_left (abs_nonneg M) zero_lt_one hsqrt1
      _ = |M| := div_one _
  have h2 : -(lam / x) ≤ |lam| := by
    calc -(lam / x) = (-lam) / x := by ring
      _ ≤ |lam| / x := div_le_div_of_nonneg_right (neg_le_abs lam) (by positivity)
      _ ≤ |lam| / 1 := div_le_div_of_nonneg_left (abs_nonneg lam) zero_lt_one hx1
      _ = |lam| := div_one _
  linarith

/-- Completing the square for the concave quadratic `M * a - lam * a ^ 2` when `0 < lam`. -/
theorem quad_le_sq_div {M lam a : ℝ} (hlam : 0 < lam) :
    M * a - lam * a ^ 2 ≤ M ^ 2 / (4 * lam) := by
  have hid : M * a - lam * a ^ 2 = M ^ 2 / (4 * lam) - lam * (a - M / (2 * lam)) ^ 2 := by
    field_simp
    ring
  rw [hid]
  have hsq : 0 ≤ lam * (a - M / (2 * lam)) ^ 2 := mul_nonneg hlam.le (sq_nonneg _)
  linarith

/-- Global upper bound `M / √x - lam / x ≤ M ^ 2 / (4 * lam)` for all `0 < x` and `0 < lam`. -/
theorem div_sqrt_sub_div_le_sq_div {M lam x : ℝ} (hx : 0 < x) (hlam : 0 < lam) :
    M / Real.sqrt x - lam / x ≤ M ^ 2 / (4 * lam) := by
  have ha2 : (1 / Real.sqrt x) ^ 2 = 1 / x := by
    rw [div_pow, one_pow, Real.sq_sqrt hx.le]
  have hrew : M / Real.sqrt x - lam / x = M * (1 / Real.sqrt x) - lam * (1 / Real.sqrt x) ^ 2 := by
    rw [ha2]
    ring
  rw [hrew]
  exact quad_le_sq_div hlam

/-- Pointwise bound on `[1, N]` in terms of `optProblem M lam N`. -/
theorem div_sqrt_sub_div_le_optProblem {M lam N x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) N) :
    M / Real.sqrt x - lam / x ≤ optProblem M lam N := by
  rw [optProblem_def]
  exact le_csSup (bddAbove_optSet M lam N) ⟨x, hx, rfl⟩

/-- Case 1 of the quadratic optimization lemma: when `2 * lam ≤ M`, the maximum on `[1, N]`
is attained at `x = 1` with value `M - lam`. -/
theorem optProblem_eq_sub {M lam N : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam) (hcase : 2 * lam ≤ M) :
    optProblem M lam N = M - lam := by
  rw [optProblem_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨M - lam, ⟨1, ⟨le_rfl, hN⟩, by simp⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : 1 ≤ x := hx.1
    have hsqrt1 : 1 ≤ Real.sqrt x := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx1
    have hsqrt_pos : 0 < Real.sqrt x := lt_of_lt_of_le zero_lt_one hsqrt1
    have ha_le : 1 / Real.sqrt x ≤ 1 := div_le_one_of_le₀ hsqrt1 hsqrt_pos.le
    have hsq : (1 / Real.sqrt x) ^ 2 = 1 / x := by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    have hdiff : (M - lam) - (M / Real.sqrt x - lam / x) =
        (1 - 1 / Real.sqrt x) * (M - lam * (1 + 1 / Real.sqrt x)) := by
      have : M / Real.sqrt x - lam / x = M * (1 / Real.sqrt x) - lam * (1 / Real.sqrt x) ^ 2 := by
        rw [hsq]
        ring
      rw [this]
      ring
    have hfac1 : 0 ≤ 1 - 1 / Real.sqrt x := sub_nonneg.mpr ha_le
    have hfac2 : 0 ≤ M - lam * (1 + 1 / Real.sqrt x) := by
      have : lam * (1 + 1 / Real.sqrt x) ≤ lam * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hlam
      linarith
    linarith [mul_nonneg hfac1 hfac2]
  · exact le_csSup (bddAbove_optSet M lam N) ⟨1, ⟨le_rfl, hN⟩, by simp⟩

/-- Case 2 of the quadratic optimization lemma: when `M ≤ 2 * lam ≤ M * √N` with `0 < M`, the
maximum is attained at the interior peak `x = (2 * lam / M)^2` with value `M^2 / (4 * lam)`. -/
theorem optProblem_eq_sq_div {M lam N : ℝ} (hN : 1 ≤ N) (hM : 0 < M)
    (h1 : M ≤ 2 * lam) (h2 : 2 * lam ≤ M * Real.sqrt N) :
    optProblem M lam N = M ^ 2 / (4 * lam) := by
  have hlam : 0 < lam := by linarith
  rw [optProblem_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨M / Real.sqrt 1 - lam / 1, ⟨1, ⟨le_rfl, hN⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact div_sqrt_sub_div_le_sq_div (lt_of_lt_of_le zero_lt_one hx.1) hlam
  · let x0 : ℝ := (2 * lam / M) ^ 2
    have hratio_ge : 1 ≤ 2 * lam / M := (one_le_div hM).mpr h1
    have hratio_le : 2 * lam / M ≤ Real.sqrt N :=
      (div_le_iff₀ hM).mpr (by linarith : 2 * lam ≤ Real.sqrt N * M)
    have hx0_ge : 1 ≤ x0 := by
      dsimp [x0]
      nlinarith
    have hx0_le : x0 ≤ N := by
      dsimp [x0]
      have hsq : (2 * lam / M) ^ 2 ≤ (Real.sqrt N) ^ 2 := by nlinarith [Real.sqrt_nonneg N]
      simpa only [Real.sq_sqrt (by linarith : 0 ≤ N)] using hsq
    have hsqrt_x0 : Real.sqrt x0 = 2 * lam / M := by
      dsimp [x0]
      exact Real.sqrt_sq (by positivity)
    have hval : M / Real.sqrt x0 - lam / x0 = M ^ 2 / (4 * lam) := by
      rw [hsqrt_x0]
      dsimp [x0]
      field_simp
      ring
    exact le_csSup (bddAbove_optSet M lam N) ⟨x0, ⟨hx0_ge, hx0_le⟩, hval⟩

/-- Case 3 of the quadratic optimization lemma: when `M * √N ≤ 2 * lam`, the maximum on
`[1, N]` is attained at `x = N` with value `M / √N - lam / N`. -/
theorem optProblem_eq_at_endpoint {M lam N : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam)
    (hcase : M * Real.sqrt N ≤ 2 * lam) :
    optProblem M lam N = M / Real.sqrt N - lam / N := by
  rw [optProblem_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨M / Real.sqrt N - lam / N, ⟨N, ⟨hN, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
    have hsqrt_N_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hsqrt_x_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hsqrt_le : Real.sqrt x ≤ Real.sqrt N := Real.sqrt_le_sqrt hx.2
    have hba : 1 / Real.sqrt N ≤ 1 / Real.sqrt x :=
      one_div_le_one_div_of_le hsqrt_x_pos hsqrt_le
    have ha_sq : (1 / Real.sqrt x) ^ 2 = 1 / x := by
      rw [div_pow, one_pow, Real.sq_sqrt hx_pos.le]
    have hb_sq : (1 / Real.sqrt N) ^ 2 = 1 / N := by
      rw [div_pow, one_pow, Real.sq_sqrt hN_pos.le]
    have hdiff : (M / Real.sqrt N - lam / N) - (M / Real.sqrt x - lam / x) =
        (1 / Real.sqrt x - 1 / Real.sqrt N) *
          (lam * (1 / Real.sqrt x + 1 / Real.sqrt N) - M) := by
      have h1 : M / Real.sqrt x - lam / x =
          M * (1 / Real.sqrt x) - lam * (1 / Real.sqrt x) ^ 2 := by
        rw [ha_sq]
        ring
      have h2 : M / Real.sqrt N - lam / N =
          M * (1 / Real.sqrt N) - lam * (1 / Real.sqrt N) ^ 2 := by
        rw [hb_sq]
        ring
      rw [h1, h2]
      ring
    have hfac1 : 0 ≤ 1 / Real.sqrt x - 1 / Real.sqrt N := sub_nonneg.mpr hba
    have hfac2 : 0 ≤ lam * (1 / Real.sqrt x + 1 / Real.sqrt N) - M := by
      have hsum : 2 / Real.sqrt N ≤ 1 / Real.sqrt x + 1 / Real.sqrt N := by
        rw [show (2 : ℝ) / Real.sqrt N = 1 / Real.sqrt N + 1 / Real.sqrt N by ring]
        linarith
      have hmul : lam * (2 / Real.sqrt N) ≤ lam * (1 / Real.sqrt x + 1 / Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hsum hlam
      have hMle : M ≤ lam * (2 / Real.sqrt N) := by
        rw [show lam * (2 / Real.sqrt N) = 2 * lam / Real.sqrt N by ring]
        exact (le_div_iff₀ hsqrt_N_pos).mpr hcase
      linarith
    linarith [mul_nonneg hfac1 hfac2]
  · exact le_csSup (bddAbove_optSet M lam N) ⟨N, ⟨hN, le_rfl⟩, rfl⟩

/-- Endpoint bound in Case 3: `M / √N - lam / N ≤ M / (2 * √N)` when `M * √N ≤ 2 * lam`. -/
theorem optProblem_at_endpoint_le {M lam N : ℝ} (hN : 1 ≤ N)
    (hcase : M * Real.sqrt N ≤ 2 * lam) :
    M / Real.sqrt N - lam / N ≤ M / (2 * Real.sqrt N) := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hsqrt_N_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN_pos.le
  have hdiv : M / (2 * Real.sqrt N) ≤ lam / N := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    calc M * N = M * (Real.sqrt N * Real.sqrt N) := by conv_lhs => rw [← hsq]
      _ = (M * Real.sqrt N) * Real.sqrt N := by ring
      _ ≤ (2 * lam) * Real.sqrt N := mul_le_mul_of_nonneg_right hcase hsqrt_N_pos.le
      _ = lam * (2 * Real.sqrt N) := by ring
  linarith [show M / Real.sqrt N - M / (2 * Real.sqrt N) = M / (2 * Real.sqrt N) by ring]

/-- Complete piecewise closed form of `optProblem M lam N` for `1 ≤ N` and `0 ≤ lam`. -/
theorem optProblem_eq_piecewise {M lam N : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam) :
    optProblem M lam N =
      if 2 * lam < M then M - lam
      else if 2 * lam < M * Real.sqrt N then M ^ 2 / (4 * lam)
      else M / Real.sqrt N - lam / N := by
  split_ifs with h1 h2
  · exact optProblem_eq_sub hN hlam h1.le
  · push Not at h1
    have hMpos : 0 < M := by nlinarith [Real.sqrt_nonneg N]
    exact optProblem_eq_sq_div hN hMpos h1 h2.le
  · push Not at h2
    exact optProblem_eq_at_endpoint hN hlam h2

/-- Global quadratic upper bound `optProblem M lam N ≤ M ^ 2 / (4 * lam)` when `1 ≤ N` and
`0 < lam`. -/
theorem optProblem_le_sq_div {M lam N : ℝ} (hN : 1 ≤ N) (hlam : 0 < lam) :
    optProblem M lam N ≤ M ^ 2 / (4 * lam) := by
  rw [optProblem_def]
  refine csSup_le ⟨M / Real.sqrt 1 - lam / 1, ⟨1, ⟨le_rfl, hN⟩, rfl⟩⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact div_sqrt_sub_div_le_sq_div (lt_of_lt_of_le zero_lt_one hx.1) hlam

/-- Discrete bound in terms of `optProblem` for integer `1 ≤ k ≤ N`. -/
theorem nat_div_sqrt_sub_div_le_optProblem {M lam : ℝ} {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    M / Real.sqrt (k : ℝ) - lam / (k : ℝ) ≤ optProblem M lam (N : ℝ) := by
  refine div_sqrt_sub_div_le_optProblem ⟨?_, ?_⟩
  · exact_mod_cast hk1
  · exact_mod_cast hkN

/-- Discrete quadratic bound `M / √k - lam / k ≤ M ^ 2 / (4 * lam)` for `1 ≤ k` and
`0 < lam`. -/
theorem nat_div_sqrt_sub_div_le_sq_div {M lam : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hlam : 0 < lam) :
    M / Real.sqrt (k : ℝ) - lam / (k : ℝ) ≤ M ^ 2 / (4 * lam) :=
  div_sqrt_sub_div_le_sq_div (Nat.cast_pos.mpr hk) hlam

/-- Discrete `Finset.Icc 1 N` supremum bound for the optimization objective. -/
theorem finset_Icc_sup'_div_sqrt_sub_div_le {M lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 0 < lam) :
    ((Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun k ↦
      M / Real.sqrt (k : ℝ) - lam / (k : ℝ)) ≤ M ^ 2 / (4 * lam) := by
  refine Finset.sup'_le _ _ fun k hk ↦ ?_
  exact nat_div_sqrt_sub_div_le_sq_div (Finset.mem_Icc.mp hk).1 hlam

end QuadraticOpt

/-! ### 5. Local Standard Error Bound, Symmetric-Interval Bound, and Deterministic Propositions -/

section DetermProp

/-- Boundary cardinality lower bound: any subinterval `I ⊆ J` containing `i` with
`intervalCoeff I J = 0` must contain an endpoint of `J` and hence has cardinality at least
`distBoundary i J`. -/
theorem card_ge_distBoundary_of_intervalCoeff_eq_zero {n : ℕ} {i : Fin n}
    {I J : Finset (Fin n)} (hI : I ∈ subintervalsContaining i J)
    (hJ : J ∈ intervalsContaining i) (hcoeff : intervalCoeff I J = 0) :
    distBoundary i J ≤ I.card := by
  obtain ⟨hI_int, hiI, _⟩ := mem_subintervalsContaining.mp hI
  obtain ⟨hJ_int, hiJ⟩ := mem_intervalsContaining.mp hJ
  have hIne : I.Nonempty := nonempty_of_mem_discreteIntervals hI_int
  have hJne : J.Nonempty := nonempty_of_mem_discreteIntervals hJ_int
  have hep : J.min' hJne ∈ I ∨ J.max' hJne ∈ I := by
    by_contra hnot
    push Not at hnot
    rw [intervalCoeff_interior hIne hJne hnot.1 hnot.2] at hcoeff
    norm_num at hcoeff
  have hmin_le : J.min' hJne ≤ i := Finset.min'_le J i hiJ
  have hmax_ge : i ≤ J.max' hJne := Finset.le_max' J i hiJ
  rw [distBoundary_def, dite_eq_left ⟨hJ_int, hiJ⟩]
  rcases hep with hmin | hmax
  · have hsub : Finset.Icc (J.min' hJne) i ⊆ I := fun x hx ↦
      mem_of_mem_discreteIntervals hI_int hmin hiI (Finset.mem_Icc.mp hx).1
        (Finset.mem_Icc.mp hx).2
    have hcard : i.val - (J.min' hJne).val + 1 ≤ I.card := by
      rw [← card_Icc_fin hmin_le]
      exact Finset.card_le_card hsub
    exact (min_le_left _ _).trans hcard
  · have hsub : Finset.Icc i (J.max' hJne) ⊆ I := fun x hx ↦
      mem_of_mem_discreteIntervals hI_int hiI hmax (Finset.mem_Icc.mp hx).1
        (Finset.mem_Icc.mp hx).2
    have hcard : (J.max' hJne).val - i.val + 1 ≤ I.card := by
      rw [← card_Icc_fin hmax_ge]
      exact Finset.card_le_card hsub
    exact (min_le_right _ _).trans hcard

/-- Nonnegativity of `localSEOfNoise` whenever `0 ≤ M` and `0 < lam`. -/
theorem localSEOfNoise_nonneg {n : ℕ} {M : ℝ} (hM : 0 ≤ M) (i : Fin n) (J : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ localSEOfNoise M i J lam := by
  rw [localSEOfNoise_def]
  have h1 : 0 ≤ interiorIndicator i * (M / Real.sqrt (distBoundary i J : ℝ)) :=
    mul_nonneg (interiorIndicator_nonneg i) (div_nonneg hM (Real.sqrt_nonneg _))
  have h2 : 0 ≤ M / Real.sqrt (J.card : ℝ) := div_nonneg hM (Real.sqrt_nonneg _)
  have h3 : 0 ≤ M ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by linarith)
  have h4 : 0 ≤ 2 * lam / (J.card : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  linarith

/-- Nonnegativity of `localSE` whenever `0 < lam`. -/
theorem localSE_nonneg {n : ℕ} (r : ℕ) (i : Fin n) (J : Finset (Fin n)) {lam : ℝ}
    (hlam : 0 < lam) (eps : EuclideanSpace ℝ (Fin n)) :
    0 ≤ localSE r i J lam eps := by
  rw [localSE_def, ← localSEOfNoise_def]
  exact localSEOfNoise_nonneg (effNoise_nonneg r eps) i J hlam

private lemma intervalCoeff_sub_cases {n : ℕ} {I J : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hJ : J ∈ discreteIntervals n) (hIJ : I ⊆ J) (hne : I ≠ J)
    (hJne : J.Nonempty) :
    (1 / 2 : ℝ) ≤ intervalCoeff I J ∨
      (intervalCoeff I J = 0 ∧
        ((J.min' hJne ∈ I ∧ J.max' hJne ∉ I ∧ 0 < (J.min' hJne).val) ∨
         (J.min' hJne ∉ I ∧ J.max' hJne ∈ I ∧ (J.max' hJne).val < n - 1))) := by
  rw [intervalCoeff_eq_endpoint_sum hI hJ hIJ hJne]
  by_cases hmin : J.min' hJne ∈ I <;> by_cases hmax : J.max' hJne ∈ I
  · exfalso
    apply hne
    refine Finset.Subset.antisymm hIJ fun x hx ↦ ?_
    rw [eq_Icc_min'_max' hJ, Finset.mem_Icc] at hx
    exact mem_of_mem_discreteIntervals hI hmin hmax hx.1 hx.2
  · by_cases h0 : (J.min' hJne).val = 0
    · left; simp [hmin, hmax, h0]
    · right
      refine ⟨by simp [hmin, hmax, h0]; norm_num, Or.inl ⟨hmin, hmax, Nat.pos_of_ne_zero h0⟩⟩
  · by_cases hn : (J.max' hJne).val = n - 1
    · left; simp [hmin, hmax, hn]
    · right
      have hlt : (J.max' hJne).val < n - 1 := by
        have := (J.max' hJne).isLt
        omega
      refine ⟨by simp [hmin, hmax, hn]; norm_num, Or.inr ⟨hmin, hmax, hlt⟩⟩
  · left; simp [hmin, hmax]

private lemma tildeSE_term_le_sq_div {M lam c : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hlam : 0 < lam) (hc : (1 / 2 : ℝ) ≤ c) :
    M / Real.sqrt (k : ℝ) - 2 * lam * c / (k : ℝ) ≤ M ^ 2 / (4 * lam) := by
  have hle : lam / (k : ℝ) ≤ 2 * lam * c / (k : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg k)
  have hopt := nat_div_sqrt_sub_div_le_sq_div (M := M) hk hlam
  linarith

private lemma tildeSE_self_term_le {n : ℕ} {M lam : ℝ} (hlam : 0 < lam) (J : Finset (Fin n)) :
    M / Real.sqrt (J.card : ℝ) - 2 * lam * intervalCoeff J J / (J.card : ℝ) ≤
      M / Real.sqrt (J.card : ℝ) + 2 * lam / (J.card : ℝ) := by
  have hneg : -1 ≤ intervalCoeff J J := neg_one_le_intervalCoeff J J
  have hnum : -(2 * lam) ≤ 2 * lam * intervalCoeff J J := by nlinarith
  have hdiv : -(2 * lam) / (J.card : ℝ) ≤ 2 * lam * intervalCoeff J J / (J.card : ℝ) :=
    div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
  linarith [show -(2 * lam) / (J.card : ℝ) = -(2 * lam / (J.card : ℝ)) by ring]

/-- General-family comparison between the intermediate and final local standard errors
(`\label{lem:sd}`). -/
theorem familyTildeSE_le_localSEOfNoise {n : ℕ} {S_i : Finset (Finset (Fin n))} {i : Fin n}
    (hS : IsClosedIntervalAt i S_i) {J : Finset (Fin n)} (hJ : J ∈ S_i)
    {lam M : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam) :
    familyTildeSE S_i i J lam M ≤ localSEOfNoise M i J lam := by
  obtain ⟨_, hS_mem, _⟩ := isClosedIntervalAt_iff.mp hS
  obtain ⟨hJ_int, hiJ⟩ := hS_mem J hJ
  have hJne : J.Nonempty := nonempty_of_mem_discreteIntervals hJ_int
  have h1 : 0 ≤ interiorIndicator i * (M / Real.sqrt (distBoundary i J : ℝ)) :=
    mul_nonneg (interiorIndicator_nonneg i) (div_nonneg hM (Real.sqrt_nonneg _))
  have h2 : 0 ≤ M / Real.sqrt (J.card : ℝ) := div_nonneg hM (Real.sqrt_nonneg _)
  have h3 : 0 ≤ M ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by linarith)
  have h4 : 0 ≤ 2 * lam / (J.card : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [familyTildeSE_def, dite_eq_left hJ, localSEOfNoise_def]
  refine Finset.sup'_le _ _ fun I hI ↦ ?_
  obtain ⟨hI_S, hIJ⟩ := mem_familySubintervals.mp hI
  obtain ⟨hI_int, hiI⟩ := hS_mem I hI_S
  by_cases hEq : I = J
  · subst hEq
    have hself := tildeSE_self_term_le (M := M) hlam I
    linarith
  · rcases intervalCoeff_sub_cases hI_int hJ_int hIJ hEq hJne with hhalf | ⟨hcoeff, hbd⟩
    · have hopt := tildeSE_term_le_sq_div (M := M)
        (card_pos_of_mem_discreteIntervals hI_int) hlam hhalf
      linarith
    · have hind : interiorIndicator i = 1 := by
        rw [interiorIndicator_def]
        have hmin_le : (J.min' hJne).val ≤ i.val := Finset.min'_le J i hiJ
        have hmax_ge : i.val ≤ (J.max' hJne).val := Finset.le_max' J i hiJ
        have hmax_lt : (J.max' hJne).val < n := (J.max' hJne).isLt
        rcases hbd with ⟨_, hmax_not, hmin_pos⟩ | ⟨hmin_not, _, hmax_lt_sub⟩
        · have hne_max : i ≠ J.max' hJne := fun h ↦ hmax_not (h ▸ hiI)
          have hilt : i.val < (J.max' hJne).val :=
            lt_of_le_of_ne hmax_ge (fun h ↦ hne_max (Fin.ext h))
          rw [ite_eq_left ⟨by omega, by omega⟩]
        · have hne_min : J.min' hJne ≠ i := fun h ↦ hmin_not (h ▸ hiI)
          have higt : (J.min' hJne).val < i.val :=
            lt_of_le_of_ne hmin_le (fun h ↦ hne_min (Fin.ext h))
          rw [ite_eq_left ⟨by omega, by omega⟩]
      have hI_sub : I ∈ subintervalsContaining i J :=
        mem_subintervalsContaining.mpr ⟨hI_int, hiI, hIJ⟩
      have hJ_cont : J ∈ intervalsContaining i := mem_intervalsContaining.mpr ⟨hJ_int, hiJ⟩
      have hdist_le : distBoundary i J ≤ I.card :=
        card_ge_distBoundary_of_intervalCoeff_eq_zero hI_sub hJ_cont hcoeff
      have hdist_pos : (0 : ℝ) < Real.sqrt (distBoundary i J : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (distBoundary_pos hJ_int hiJ))
      have hsqrt_le : Real.sqrt (distBoundary i J : ℝ) ≤ Real.sqrt (I.card : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hdist_le)
      have hterm : M / Real.sqrt (I.card : ℝ) ≤ M / Real.sqrt (distBoundary i J : ℝ) :=
        div_le_div_of_nonneg_left hM hdist_pos hsqrt_le
      rw [hcoeff, hind, one_mul]
      linarith [show 2 * lam * 0 / (I.card : ℝ) = 0 by ring]

/-- Sharp symmetric-interval bound on `familyTildeSE`, holding uniformly at both interior and
boundary locations `i` without a `1 / √distBoundary` penalty. -/
theorem familyTildeSE_symmInterval_le {n : ℕ} {i : Fin n} {h : ℕ}
    {S_i : Finset (Finset (Fin n))} (hS_mem : ∀ I ∈ S_i, I ∈ discreteIntervals n ∧ i ∈ I)
    (hJ : symmInterval i h ∈ S_i) {lam M : ℝ} (hM : 0 ≤ M) (hlam : 0 < lam) :
    familyTildeSE S_i i (symmInterval i h) lam M ≤
      2 * M / Real.sqrt ((symmInterval i h).card : ℝ) +
        M ^ 2 / (4 * lam) + 2 * lam / ((symmInterval i h).card : ℝ) := by
  let J := symmInterval i h
  have hJ_int : J ∈ discreteIntervals n := symmInterval_mem_discreteIntervals i h
  have hJne : J.Nonempty := ⟨i, self_mem_symmInterval i h⟩
  let a : Fin n := ⟨i.val - h, by omega⟩
  let b : Fin n := ⟨min (i.val + h) (n - 1), by omega⟩
  have hJ_eq : J = Finset.Icc a b := symmInterval_def i h
  have ha_le_i : a ≤ i := Fin.mk_le_mk.mpr (Nat.sub_le i.val h)
  have hi_le_b : i ≤ b := Fin.mk_le_mk.mpr (le_min (Nat.le_add_right i.val h) (by omega))
  have ha_le_b : a ≤ b := ha_le_i.trans hi_le_b
  have hmin_eq : J.min' hJne = a := by
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le J a (mem_symmInterval.mpr ⟨le_rfl, ha_le_b⟩)
    · exact Fin.mk_le_mk.mpr (mem_symmInterval.mp (Finset.min'_mem J hJne)).1
  have hmax_eq : J.max' hJne = b := by
    refine le_antisymm ?_ ?_
    · exact Fin.mk_le_mk.mpr (mem_symmInterval.mp (Finset.max'_mem J hJne)).2
    · exact Finset.le_max' J b (mem_symmInterval.mpr ⟨ha_le_b, le_rfl⟩)
  have hJ_card : J.card = b.val - a.val + 1 := by
    rw [hJ_eq]
    exact card_Icc_fin ha_le_b
  have hJ_card_le : J.card ≤ 2 * h + 1 := by
    rw [hJ_card]
    have ha_val : a.val = i.val - h := rfl
    have hb_val : b.val = min (i.val + h) (n - 1) := rfl
    omega
  have h1 : 0 ≤ M / Real.sqrt (J.card : ℝ) := div_nonneg hM (Real.sqrt_nonneg _)
  have h2 : 0 ≤ M ^ 2 / (4 * lam) := div_nonneg (sq_nonneg _) (by linarith)
  have h3 : 0 ≤ 2 * lam / (J.card : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
  change familyTildeSE S_i i J lam M ≤
    2 * M / Real.sqrt (J.card : ℝ) + M ^ 2 / (4 * lam) + 2 * lam / (J.card : ℝ)
  rw [familyTildeSE_def, dite_eq_left hJ]
  refine Finset.sup'_le _ _ fun I hI ↦ ?_
  obtain ⟨hI_S, hIJ⟩ := mem_familySubintervals.mp hI
  obtain ⟨hI_int, hiI⟩ := hS_mem I hI_S
  by_cases hEq : I = J
  · rw [hEq]
    have hself := tildeSE_self_term_le (M := M) hlam J
    have h2M : M / Real.sqrt (J.card : ℝ) ≤ 2 * M / Real.sqrt (J.card : ℝ) := by
      rw [show 2 * M / Real.sqrt (J.card : ℝ) =
        M / Real.sqrt (J.card : ℝ) + M / Real.sqrt (J.card : ℝ) by ring]
      linarith
    linarith
  · rcases intervalCoeff_sub_cases hI_int hJ_int hIJ hEq hJne with hhalf | ⟨hcoeff, hbd⟩
    · have hopt := tildeSE_term_le_sq_div (M := M)
        (card_pos_of_mem_discreteIntervals hI_int) hlam hhalf
      have h2M_nonneg : 0 ≤ 2 * M / Real.sqrt (J.card : ℝ) := by
        rw [show 2 * M / Real.sqrt (J.card : ℝ) = 2 * (M / Real.sqrt (J.card : ℝ)) by ring]
        linarith
      linarith
    · have hI_ge : h + 1 ≤ I.card := by
        rcases hbd with ⟨hmin_in, _, hmin_pos⟩ | ⟨_, hmax_in, hmax_lt⟩
        · rw [hmin_eq] at hmin_in hmin_pos
          have hsub : Finset.Icc a i ⊆ I := fun x hx ↦
            mem_of_mem_discreteIntervals hI_int hmin_in hiI (Finset.mem_Icc.mp hx).1
              (Finset.mem_Icc.mp hx).2
          have hcard : i.val - a.val + 1 ≤ I.card := by
            rw [← card_Icc_fin ha_le_i]
            exact Finset.card_le_card hsub
          have ha_val : a.val = i.val - h := rfl
          omega
        · rw [hmax_eq] at hmax_in hmax_lt
          have hsub : Finset.Icc i b ⊆ I := fun x hx ↦
            mem_of_mem_discreteIntervals hI_int hiI hmax_in (Finset.mem_Icc.mp hx).1
              (Finset.mem_Icc.mp hx).2
          have hcard : b.val - i.val + 1 ≤ I.card := by
            rw [← card_Icc_fin hi_le_b]
            exact Finset.card_le_card hsub
          have hb_val : b.val = min (i.val + h) (n - 1) := rfl
          omega
      have hcard_rel : (J.card : ℝ) ≤ 4 * (I.card : ℝ) := by
        exact_mod_cast (by omega : J.card ≤ 4 * I.card)
      have hsqrt_rel : Real.sqrt (J.card : ℝ) ≤ 2 * Real.sqrt (I.card : ℝ) := by
        calc Real.sqrt (J.card : ℝ) ≤ Real.sqrt (4 * (I.card : ℝ)) := Real.sqrt_le_sqrt hcard_rel
          _ = Real.sqrt 4 * Real.sqrt (I.card : ℝ) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (I.card : ℝ) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hI_sqrt_pos : 0 < Real.sqrt (I.card : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI_int))
      have hJ_sqrt_pos : 0 < Real.sqrt (J.card : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr hJne.card_pos)
      have hterm : M / Real.sqrt (I.card : ℝ) ≤ 2 * M / Real.sqrt (J.card : ℝ) := by
        rw [div_le_div_iff₀ hI_sqrt_pos hJ_sqrt_pos]
        calc M * Real.sqrt (J.card : ℝ) ≤ M * (2 * Real.sqrt (I.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_rel hM
          _ = 2 * M * Real.sqrt (I.card : ℝ) := by ring
      rw [hcoeff]
      linarith [show 2 * lam * 0 / (I.card : ℝ) = 0 by ring]

/-- Comparison between the intermediate and final local standard errors for full MTF when
`0 < lam`. -/
theorem tildeSE_le_localSE {n : ℕ} (r : ℕ) {i : Fin n} {J : Finset (Fin n)}
    (hJ : J ∈ intervalsContaining i) {lam : ℝ} (hlam : 0 < lam)
    (eps : EuclideanSpace ℝ (Fin n)) :
    tildeSE r i J lam eps ≤ localSE r i J lam eps := by
  rw [tildeSE_def, localSE_def, ← localSEOfNoise_def]
  exact familyTildeSE_le_localSEOfNoise (isClosedIntervalAt_intervalsContaining i) hJ
    (effNoise_nonneg r eps) hlam

/-- Per-interval deterministic error bound for general-family MTF when `0 < lam`. -/
theorem isFamilyMinmaxTrendFilter_sub_le_bias_add_localSE {n r : ℕ}
    {S : Fin n → Finset (Finset (Fin n))} (hS : IsClosedIntervalFamily S) {lam : ℝ}
    (hlam : 0 < lam) {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsFamilyMinmaxTrendFilter S r lam (θstar + eps) θhat)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ S i) :
    familyBiasNeg (S i) r i J θstar - localSEOfNoise (localEffNoise (S i) r i eps) i J lam ≤
        θhat i - θstar i ∧
      θhat i - θstar i ≤
        familyBiasPos (S i) r i J θstar +
          localSEOfNoise (localEffNoise (S i) r i eps) i J lam := by
  obtain ⟨h1, h2⟩ := isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE hS hhat hJ
  have hsd := familyTildeSE_le_localSEOfNoise (isClosedIntervalFamily_iff.mp hS i) hJ
    (localEffNoise_nonneg (S i) r i eps) hlam
  exact ⟨by linarith, by linarith⟩

/-- General-family deterministic pointwise estimation error bound (`\label{prop:determ}`). -/
theorem prop_determ_family {n r : ℕ} {S : Fin n → Finset (Finset (Fin n))}
    (hS : IsClosedIntervalFamily S) {lam : ℝ} (hlam : 0 < lam)
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsFamilyMinmaxTrendFilter S r lam (θstar + eps) θhat) (i : Fin n) :
    ((S i).sup' (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).1 fun J ↦
        familyBiasNeg (S i) r i J θstar -
          localSEOfNoise (localEffNoise (S i) r i eps) i J lam) ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤
        (S i).inf' (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).1 fun J ↦
          familyBiasPos (S i) r i J θstar +
            localSEOfNoise (localEffNoise (S i) r i eps) i J lam := by
  constructor
  · refine Finset.sup'_le _ _ fun J hJ ↦ ?_
    exact (isFamilyMinmaxTrendFilter_sub_le_bias_add_localSE hS hlam hhat hJ).1
  · refine Finset.le_inf' _ _ fun J hJ ↦ ?_
    exact (isFamilyMinmaxTrendFilter_sub_le_bias_add_localSE hS hlam hhat hJ).2

/-- Per-interval deterministic error bound for full MTF when `0 < lam`: for any interval `J`
containing `i`, the estimation error is bounded between `biasNeg - localSE` and
`biasPos + localSE`. -/
theorem isMinmaxTrendFilter_sub_le_bias_add_localSE {n r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsMinmaxTrendFilter r lam (θstar + eps) θhat)
    {i : Fin n} {J : Finset (Fin n)} (hJ : J ∈ intervalsContaining i) :
    biasNeg r i J θstar - localSE r i J lam eps ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤ biasPos r i J θstar + localSE r i J lam eps := by
  obtain ⟨h1, h2⟩ := isMinmaxTrendFilter_sub_le_bias_add_tildeSE hhat hJ
  have hsd := tildeSE_le_localSE r hJ hlam eps
  exact ⟨by linarith, by linarith⟩

/-- Deterministic pointwise estimation error bound as a local bias-variance tradeoff over all
intervals `J` containing `i` for `0 < lam`. -/
theorem prop_determ {n r : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {θstar eps θhat : EuclideanSpace ℝ (Fin n)}
    (hhat : IsMinmaxTrendFilter r lam (θstar + eps) θhat) (i : Fin n) :
    ((intervalsContaining i).sup' (intervalsContaining_nonempty i) fun J ↦
        biasNeg r i J θstar - localSE r i J lam eps) ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤
        (intervalsContaining i).inf' (intervalsContaining_nonempty i) fun J ↦
          biasPos r i J θstar + localSE r i J lam eps := by
  constructor
  · refine Finset.sup'_le _ _ fun J hJ ↦ ?_
    exact (isMinmaxTrendFilter_sub_le_bias_add_localSE hlam hhat hJ).1
  · refine Finset.le_inf' _ _ fun J hJ ↦ ?_
    exact (isMinmaxTrendFilter_sub_le_bias_add_localSE hlam hhat hJ).2

end DetermProp

end Papers.arxiv_2410_03041

end
