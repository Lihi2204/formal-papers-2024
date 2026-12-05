module

/- Source paper attribution (adapted work):
   Adapted from: Henry W J Reeve, "A short proof of the
   Dvoretzky--Kiefer--Wolfowitz--Massart inequality", arXiv:2403.16651 (v1),
   https://arxiv.org/abs/2403.16651v1. Copyright (c) 2024 Henry W J Reeve,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied. -/

public import Papers.arxiv_2403_16651.InterpretableFunctions
public import Papers.arxiv_2403_16651.LocalisedInequality

/-!
# Interpretable Corollaries, Refined Pinsker DKWM Bound, and Bartl–Mendelson Inversion

This module formalizes the three main corollaries, the simultaneous lower-confidence band
reformulation, and a continuous i.i.d. benchmark from Henry W. J. Reeve, *A short proof of the
Dvoretzky–Kiefer–Wolfowitz–Massart inequality* (`arXiv:2403.16651v1`).

## Main declarations

* `Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_dkwmPhiInterval_le`,
  `Papers.arxiv_2403_16651.measureReal_exists_empiricalCdfOfFintype_sub_cdf_ge_dkwmPhiInterval_le`:
  interpretable variance-sensitive localized DKWM inequalities over arbitrary intervals and Borel
  probability laws on `ℝ`.
* `Papers.arxiv_2403_16651.measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le`,
  `Papers.arxiv_2403_16651.measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le_exp`:
  eighth-order refined Pinsker strengthening of the DKWM inequality valid for all `ξ ≥ 0`.
* `Papers.arxiv_2403_16651.measureReal_exists_mem_Ioo_ge_bartlMendelson_le`,
  `Papers.arxiv_2403_16651.measureReal_exists_empiricalCdfOfFintype_sub_cdf_gt_bartlMendelson_le`:
  Bartl–Mendelson-type variance-adaptive empirical process bound across the real line.
* `Papers.arxiv_2403_16651.one_sub_le_measureReal_forall_sub_dkwmLowerConfWidth_lt_cdf`:
  simultaneous lower-confidence band reformulation in terms of the empirical CDF.
* `Papers.arxiv_2403_16651.exists_continuous_iid_dkwm_benchmark`: non-degenerate continuous i.i.d.
  empirical process benchmark on `[0, 1]` jointly satisfying all standing hypotheses.

## Source correspondence

* `main.tex`:
  * `\label{corr:interpretable_dkw_m_inequality}`:
    `Papers.arxiv_2403_16651.measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_dkwmPhiInterval_le`,
    `measureReal_exists_empiricalCdfOfFintype_sub_cdf_ge_dkwmPhiInterval_le`.
  * `\label{corr:dkw_m_inequality_refined_pinsker_strengthening}`:
    `Papers.arxiv_2403_16651.measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le`,
    `Papers.arxiv_2403_16651.measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le_exp`.
  * `\label{corr:bartl_mendelson_type}`:
    `Papers.arxiv_2403_16651.measureReal_exists_mem_Ioo_ge_bartlMendelson_le`,
    `Papers.arxiv_2403_16651.measureReal_exists_empiricalCdfOfFintype_sub_cdf_gt_bartlMendelson_le`.
  * Simultaneous lower-confidence bound (`main.tex`, lines 281–288):
    `Papers.arxiv_2403_16651.one_sub_le_measureReal_forall_sub_dkwmLowerConfWidth_lt_cdf`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2403_16651

section Corollaries

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Measure ℝ} [IsProbabilityMeasure Q]
  {κ : Type*} [Fintype κ] [Nonempty κ] {X : κ → Ω → ℝ}

private lemma bddAbove_empiricalCdf_sub_cdf (Q : Measure ℝ) (x : κ → ℝ) (I : Set ℝ) :
    BddAbove ((fun t ↦ empiricalCdfOfFintype x t - cdf Q t) '' I) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, _, rfl⟩
  linarith [empiricalCdfOfFintype_le_one x t, cdf_nonneg Q t]

private lemma bddAbove_sqrt_mul_empiricalCdf_sub_cdf (Q : Measure ℝ) (x : κ → ℝ) :
    BddAbove ((fun t ↦ √(Fintype.card κ : ℝ) *
      (empiricalCdfOfFintype x t - cdf Q t)) '' Set.univ) := by
  refine ⟨√(Fintype.card κ : ℝ), ?_⟩
  rintro _ ⟨t, _, rfl⟩
  have hdiff : empiricalCdfOfFintype x t - cdf Q t ≤ 1 := by
    linarith [empiricalCdfOfFintype_le_one x t, cdf_nonneg Q t]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hdiff

private lemma measureReal_compl_ge_one_sub {s : Set Ω} :
    1 - μ.real s ≤ μ.real sᶜ := by
  have huniv : (1 : ℝ≥0∞) ≤ μ s + μ sᶜ := by
    calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
      _ = μ (s ∪ sᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ s + μ sᶜ := measure_union_le _ _
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ s, measure_ne_top μ sᶜ⟩) huniv
  rw [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ s) (measure_ne_top μ sᶜ),
    ← measureReal_def, ← measureReal_def] at hreal
  linarith

omit [IsProbabilityMeasure μ] in
private lemma measureReal_biUnion_finset_le {ι : Type*} (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-! ### 1. Interpretable Localized DKWM Inequality -/

/-- **Interpretable localized DKWM inequality**: for an i.i.d. sample `X : κ → Ω → ℝ` with common
Borel probability distribution `Q` on `ℝ`, any order-connected interval `I ⊆ ℝ`, and any
`δ ∈ (0, 1)`, the probability that `sup_{t ∈ I} (F̂_X(t) - F_Q(t))` strictly exceeds
`φ(I, ε(|κ|, δ)) * √(ε(|κ|, δ) / 2)` is at most `δ`. -/
theorem measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_dkwmPhiInterval_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {I : Set ℝ} (hI : Set.OrdConnected I) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    μ.real {ω |
      dkwmPhiInterval Q I (dkwmEps (Fintype.card κ) δ) * √(dkwmEps (Fintype.card κ) δ / 2) <
      sSup ((fun t ↦ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t) '' I)} ≤ δ := by
  let ε : ℝ := dkwmEps (Fintype.card κ) δ
  have hε : 0 < ε := dkwmEps_pos Fintype.card_pos hδ
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · have hpos : 0 < dkwmPhiInterval Q ∅ ε * √(ε / 2) :=
      mul_pos (dkwmPhiInterval_pos_of_empty Q hε) (Real.sqrt_pos.mpr (by positivity))
    have hempty : {ω | dkwmPhiInterval Q ∅ ε * √(ε / 2) <
        sSup ((fun t ↦ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t) '' ∅)} = ∅ := by
      ext ω
      simp only [Set.image_empty, Real.sSup_empty, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_lt]
      exact hpos.le
    rw [hempty, measureReal_empty]
    exact hδ.1.le
  · have hdom := sSup_Icc_klModulus_le_dkwmPhiInterval_mul_sqrt (Q := Q) hI_ne hε
    refine (measureReal_mono ?_).trans
      (measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_sSup_Icc_klModulus_le
        hX hmap hindep hI hI_ne hδ)
    intro ω hω
    exact hdom.trans_lt hω

/-- Closed-threshold form of the interpretable localized DKWM inequality: for an i.i.d. sample
`X : κ → Ω → ℝ` with common Borel probability distribution `Q` on `ℝ`, any nonempty
order-connected interval `I ⊆ ℝ` with `inf_{t ∈ I} F_Q(t) < 1`, and any `δ ∈ (0, 1)`,
`μ(∃ t ∈ I, φ(I, ε(|κ|, δ)) * √(ε(|κ|, δ) / 2) ≤ F̂_X(t) - F_Q(t)) ≤ δ`. -/
theorem measureReal_exists_empiricalCdfOfFintype_sub_cdf_ge_dkwmPhiInterval_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {I : Set ℝ} (hI : Set.OrdConnected I) (hI_ne : I.Nonempty)
    (hsInf : sInf (cdf Q '' I) < 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    μ.real {ω | ∃ t ∈ I,
      dkwmPhiInterval Q I (dkwmEps (Fintype.card κ) δ) * √(dkwmEps (Fintype.card κ) δ / 2) ≤
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤ δ :=
  measureReal_exists_empiricalCdfOfFintype_sub_cdf_ge_of_gt_sSup_Icc_klModulus
    hX hmap hindep hI hI_ne hδ
    (sSup_Icc_klModulus_lt_dkwmPhiInterval_mul_sqrt (Q := Q) hI_ne hsInf
      (dkwmEps_pos Fintype.card_pos hδ))

/-! ### 2. Refined Pinsker Strengthening of the DKWM Inequality -/

/-- **Refined Pinsker strengthening of the DKWM inequality**: for an i.i.d. sample `X : κ → Ω → ℝ`
with common Borel probability distribution `Q` on `ℝ` and any `ξ ≥ 0`,
`μ(sup_{t ∈ ℝ} √|κ| (F̂_X(t) - F_Q(t)) > ξ) ≤ dkwmRefinedPinskerTail |κ| ξ`. -/
theorem measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    μ.real {ω | ξ <
      sSup ((fun t ↦ √(Fintype.card κ : ℝ) *
        (empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)) '' Set.univ)} ≤
      dkwmRefinedPinskerTail (Fintype.card κ) ξ := by
  rcases hξ.eq_or_lt with rfl | hξ0
  · rw [dkwmRefinedPinskerTail_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  · let n : ℕ := Fintype.card κ
    have hn : 0 < n := Fintype.card_pos
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    rcases lt_or_ge (√(n : ℝ)) ξ with hgt | hle
    · have hempty : {ω | ξ <
          sSup ((fun t ↦ √(n : ℝ) *
            (empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)) '' Set.univ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        refine (csSup_le (Set.univ_nonempty.image _) ?_).trans hgt.le
        rintro _ ⟨t, _, rfl⟩
        exact mul_le_of_le_one_right hsqrt_pos.le
          (by linarith [empiricalCdfOfFintype_le_one (fun i ↦ X i ω) t, cdf_nonneg Q t])
      rw [hempty, measureReal_empty]
      exact (dkwmRefinedPinskerTail_mem_Ioo hn hξ0).1.le
    · let δ : ℝ := dkwmRefinedPinskerTail n ξ
      have hδ : δ ∈ Set.Ioo 0 1 := dkwmRefinedPinskerTail_mem_Ioo hn hξ0
      have hbdd_cdf_below : BddBelow (cdf Q '' Set.univ) :=
        ⟨0, by rintro _ ⟨t, _, rfl⟩; exact cdf_nonneg Q t⟩
      have hbdd_cdf_above : BddAbove (cdf Q '' Set.univ) :=
        ⟨1, by rintro _ ⟨t, _, rfl⟩; exact cdf_le_one Q t⟩
      have hpMin_le_pMax : sInf (cdf Q '' Set.univ) ≤ sSup (cdf Q '' Set.univ) :=
        (csInf_le hbdd_cdf_below ⟨0, Set.mem_univ 0, rfl⟩).trans
          (le_csSup hbdd_cdf_above ⟨0, Set.mem_univ 0, rfl⟩)
      have hkl_le : sSup ((fun p ↦ klModulus p (dkwmEps n δ)) ''
          Set.Icc (sInf (cdf Q '' Set.univ)) (sSup (cdf Q '' Set.univ))) ≤ ξ / √(n : ℝ) := by
        refine csSup_le ((Set.nonempty_Icc.mpr hpMin_le_pMax).image _) ?_
        rintro _ ⟨p, hp, rfl⟩
        have hp_Icc : p ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(le_csInf (Set.univ_nonempty.image _)
              (by rintro _ ⟨t, _, rfl⟩; exact cdf_nonneg Q t)).trans hp.1,
           hp.2.trans (csSup_le (Set.univ_nonempty.image _)
              (by rintro _ ⟨t, _, rfl⟩; exact cdf_le_one Q t))⟩
        exact klModulus_le_div_sqrt_of_dkwmRefinedPinskerTail hn hξ0 hle hp_Icc
      refine (measureReal_mono ?_).trans
        (measureReal_sSup_empiricalCdfOfFintype_sub_cdf_gt_sSup_Icc_klModulus_le
          hX hmap hindep Set.ordConnected_univ Set.univ_nonempty hδ)
      intro ω hω
      obtain ⟨_, ⟨t, _, rfl⟩, ht⟩ :=
        (lt_csSup_iff (bddAbove_sqrt_mul_empiricalCdf_sub_cdf Q (fun i ↦ X i ω))
          (Set.univ_nonempty.image _)).mp hω
      have ht_div : ξ / √(n : ℝ) < empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t :=
        (div_lt_iff₀' hsqrt_pos).mpr ht
      exact (hkl_le.trans_lt ht_div).trans_le
        (le_csSup (bddAbove_empiricalCdf_sub_cdf Q (fun i ↦ X i ω) Set.univ)
          ⟨t, Set.mem_univ t, rfl⟩)

/-- Expanded exponential form of the refined Pinsker DKWM bound: for an i.i.d. sample
`X : κ → Ω → ℝ` with common Borel probability distribution `Q` on `ℝ` and any `ξ ≥ 0`, with
`ζ = 2 * ξ ^ 2 / 3`, the exceedance probability of `sup_{t ∈ ℝ} √|κ| (F̂_X(t) - F_Q(t))` above `ξ`
is bounded by the explicit eighth-order exponential rate in `ξ` and `|κ|`. -/
theorem measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le_exp
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {ξ : ℝ} (hξ : 0 ≤ ξ) :
    let ζ := 2 * ξ ^ 2 / 3
    μ.real {ω | ξ <
      sSup ((fun t ↦ √(Fintype.card κ : ℝ) *
        (empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t)) '' Set.univ)} ≤
      Real.exp (-2 * ξ ^ 2 -
        ζ ^ 2 / (Fintype.card κ : ℝ) *
          (1 + 4 * ζ / (5 * (Fintype.card κ : ℝ)) +
            425 * ζ ^ 2 / (525 * (Fintype.card κ : ℝ) ^ 2))) := by
  dsimp only
  rw [← dkwmRefinedPinskerTail_def]
  exact measureReal_sSup_sqrt_mul_empiricalCdfOfFintype_sub_cdf_gt_le hX hmap hindep hξ

/-! ### 3. Bartl–Mendelson Variance-Adaptive Bound -/

private lemma exists_geom_bucket_of_lt_le {β x : ℝ} :
    ∀ K : ℕ, 1 ≤ K → β ^ (-(K : ℤ)) < x → x ≤ β ^ (-1 : ℤ) →
      ∃ r ∈ Finset.Ico 1 K, β ^ (-(r + 1 : ℤ)) ≤ x ∧ x ≤ β ^ (-(r : ℤ)) := by
  intro K
  induction K with
  | zero => intro hK; omega
  | succ K ih =>
      intro hK1 hlt hle
      rcases (Nat.lt_succ_iff.mp hK1).eq_or_lt with rfl | hK_gt
      · exfalso
        exact not_le_of_gt hlt (by simpa using hle)
      · have hK_ge : 1 ≤ K := hK_gt
        rcases le_or_gt x (β ^ (-(K : ℤ))) with hx_le | hx_gt
        · refine ⟨K, Finset.mem_Ico.mpr ⟨hK_ge, Nat.lt_succ_self K⟩, ?_, hx_le⟩
          have heq : -((K : ℕ) + 1 : ℤ) = -((K + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [← heq] at hlt
          exact hlt.le
        · obtain ⟨r, hr, h1, h2⟩ := ih hK_ge hx_gt hle
          exact ⟨r, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hr).1,
            Nat.lt_succ_of_lt (Finset.mem_Ico.mp hr).2⟩, h1, h2⟩

private lemma mem_Iic_or_exists_mem_Icc_zpow {β x : ℝ} {K : ℕ}
    (hK : 1 ≤ K) (hx : x ≤ β ^ (-1 : ℤ)) :
    x ∈ Set.Iic (β ^ (-(K : ℤ))) ∨
      ∃ r ∈ Finset.Ico 1 K, x ∈ Set.Icc (β ^ (-(r + 1 : ℤ))) (β ^ (-(r : ℤ))) := by
  rcases le_or_gt x (β ^ (-(K : ℤ))) with hle | hgt
  · exact Or.inl hle
  · exact Or.inr (exists_geom_bucket_of_lt_le K hK hgt hx)

private lemma measureReal_exists_piece_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {δ₀ ε upper β : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {P : Set ℝ} (hP_closed : IsClosed P) (hP_conn : Set.OrdConnected P)
    (hP_bound : ∀ p ∈ P, dkwmPhi0 p ε * √(ε / 2) ≤ upper)
    (hP_target : ∀ p ∈ P, upper ≤ max (β * dkwmPhi0 p ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)))
    (hε_eq : ε = dkwmEps (Fintype.card κ) δ₀) :
    μ.real {ω | ∃ t : ℝ, cdf Q t ∈ P ∩ Set.Ioo 0 1 ∧
      max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤ δ₀ := by
  let J : Set ℝ := {t : ℝ | cdf Q t ∈ P ∩ Set.Ioo 0 1}
  have hJ_conn : Set.OrdConnected J := by
    refine ⟨fun t₁ ht₁ t₂ ht₂ t ht ↦ ?_⟩
    exact (hP_conn.inter Set.ordConnected_Ioo).out ht₁ ht₂
      ⟨monotone_cdf Q ht.1, monotone_cdf Q ht.2⟩
  have hsub : {ω | ∃ t : ℝ, cdf Q t ∈ P ∩ Set.Ioo 0 1 ∧
      max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ⊆
      {ω | ∃ t ∈ J, upper ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} := by
    rintro ω ⟨t, htP, hle⟩
    exact ⟨t, htP, (hP_target (cdf Q t) htP.1).trans hle⟩
  rcases J.eq_empty_or_nonempty with hJ_empty | hJ_ne
  · have hempty : {ω | ∃ t : ℝ, cdf Q t ∈ P ∩ Set.Ioo 0 1 ∧
        max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
          empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht
      have htJ : t ∈ J := ht
      rw [hJ_empty] at htJ
      exact htJ.elim
    rw [hempty, measureReal_empty]
    exact hδ₀.1.le
  · have ⟨t₀, ht₀⟩ := hJ_ne
    have hbdd_below : BddBelow (cdf Q '' J) := ⟨0, by rintro _ ⟨t, _, rfl⟩; exact cdf_nonneg Q t⟩
    have hbdd_above : BddAbove (cdf Q '' J) := ⟨1, by rintro _ ⟨t, _, rfl⟩; exact cdf_le_one Q t⟩
    have hsInf_lt : sInf (cdf Q '' J) < 1 :=
      (csInf_le hbdd_below ⟨t₀, ht₀, rfl⟩).trans_lt ht₀.2.2
    have himg_sub : cdf Q '' J ⊆ P := by
      rintro _ ⟨t, ht, rfl⟩
      exact ht.1
    have hpMin_mem : sInf (cdf Q '' J) ∈ P :=
      hP_closed.closure_eq ▸ closure_mono himg_sub (csInf_mem_closure (hJ_ne.image _) hbdd_below)
    have hpMax_mem : sSup (cdf Q '' J) ∈ P :=
      hP_closed.closure_eq ▸ closure_mono himg_sub (csSup_mem_closure (hJ_ne.image _) hbdd_above)
    have hpMin_le_pMax : sInf (cdf Q '' J) ≤ sSup (cdf Q '' J) :=
      (csInf_le hbdd_below ⟨t₀, ht₀, rfl⟩).trans (le_csSup hbdd_above ⟨t₀, ht₀, rfl⟩)
    have hIcc_sub_P : Set.Icc (sInf (cdf Q '' J)) (sSup (cdf Q '' J)) ⊆ P :=
      hP_conn.out hpMin_mem hpMax_mem
    have hsqrt_pos : 0 < √(ε / 2) := Real.sqrt_pos.mpr (by positivity)
    have hphi_le : dkwmPhiInterval Q J ε * √(ε / 2) ≤ upper := by
      rw [dkwmPhiInterval_eq_sSup_Icc hJ_ne hε, ← le_div_iff₀ hsqrt_pos]
      refine csSup_le ((Set.nonempty_Icc.mpr hpMin_le_pMax).image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      exact (le_div_iff₀ hsqrt_pos).mpr (hP_bound p (hIcc_sub_P hp))
    have hsub2 : {ω | ∃ t ∈ J, upper ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ⊆
        {ω | ∃ t ∈ J,
          dkwmPhiInterval Q J (dkwmEps (Fintype.card κ) δ₀) *
            √(dkwmEps (Fintype.card κ) δ₀ / 2) ≤
          empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} := by
      rintro ω ⟨t, htJ, hle⟩
      exact ⟨t, htJ, by rw [← hε_eq]; exact hphi_le.trans hle⟩
    exact (measureReal_mono (hsub.trans hsub2)).trans
      (measureReal_exists_empiricalCdfOfFintype_sub_cdf_ge_dkwmPhiInterval_le
        hX hmap hindep hJ_conn hJ_ne hsInf_lt hδ₀)

private lemma measureReal_exists_preimage_dkwmPhi0_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {δ₀ ε upper β : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {T : Set ℝ} (hT_closed : IsClosed T) (hT_conn : Set.OrdConnected T)
    (hT_bound : ∀ y ∈ T, y ≤ upper)
    (hT_target : ∀ y ∈ T, upper ≤ max (β * y) (1 / (Fintype.card κ : ℝ)))
    (hε_eq : ε = dkwmEps (Fintype.card κ) δ₀) :
    μ.real {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
      dkwmPhi0 (cdf Q t) ε * √(ε / 2) ∈ T ∧
      max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤ 2 * δ₀ := by
  let ψ : ℝ → ℝ := fun p ↦ dkwmPhi0 p ε * √(ε / 2)
  have hψ_cont : Continuous ψ := (continuous_dkwmPhi0_fst ε).mul continuous_const
  let c : ℝ := 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε
  let pSplit : ℝ := max 0 (c / 2)
  have hpSplit_mem : pSplit ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    have hρ := dkwmRho_mem_Ioo hε
    have hc_le : c / 2 ≤ 1 / 2 := by
      dsimp [c]
      linarith [div_nonneg (bernoulliStdDev_nonneg (dkwmRho ε)) hρ.1.le]
    exact ⟨le_max_left _ _, max_le (by norm_num) hc_le⟩
  have hpSplit_Icc : pSplit ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hpSplit_mem.1, hpSplit_mem.2.trans (by norm_num)⟩
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 pSplit) := by
    rcases le_or_gt (c / 2) 0 with hc_np | hc_pos
    · rw [show pSplit = 0 from max_eq_left hc_np, Set.Icc_self]
      exact (Set.subsingleton_singleton (a := (0 : ℝ))).monotoneOn _
    · have hsub : Set.Icc 0 pSplit ⊆
          {p ∈ Set.Icc 0 1 | 2 * p ≤ 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε} := by
        intro p hp
        refine ⟨⟨hp.1, hp.2.trans hpSplit_Icc.2⟩, ?_⟩
        have hp_eq : pSplit = c / 2 := max_eq_right hc_pos.le
        dsimp [c] at hp_eq
        linarith [hp.2]
      have hmono := ((strictMonoOn_dkwmPhi0_fst hε).mono hsub).monotoneOn
      exact fun p₁ hp₁ p₂ hp₂ h12 ↦
        mul_le_mul_of_nonneg_right (hmono hp₁ hp₂ h12) (Real.sqrt_nonneg _)
  have hψ_anti : AntitoneOn ψ (Set.Icc pSplit 1) := by
    have hsub : Set.Icc pSplit 1 ⊆
        {p ∈ Set.Icc 0 1 | 1 - bernoulliStdDev (dkwmRho ε) / dkwmRho ε ≤ 2 * p} := by
      intro p hp
      refine ⟨⟨hpSplit_mem.1.trans hp.1, hp.2⟩, ?_⟩
      have hc_le : c / 2 ≤ pSplit := le_max_right _ _
      dsimp [c] at hc_le
      linarith [hp.1]
    have hanti := ((strictAntiOn_dkwmPhi0_fst hε).mono hsub).antitoneOn
    exact fun p₁ hp₁ p₂ hp₂ h12 ↦
      mul_le_mul_of_nonneg_right (hanti hp₁ hp₂ h12) (Real.sqrt_nonneg _)
  let P₁ : Set ℝ := {p ∈ Set.Icc 0 pSplit | ψ p ∈ T}
  let P₂ : Set ℝ := {p ∈ Set.Icc pSplit 1 | ψ p ∈ T}
  have hP₁_closed : IsClosed P₁ := isClosed_Icc.inter (hT_closed.preimage hψ_cont)
  have hP₂_closed : IsClosed P₂ := isClosed_Icc.inter (hT_closed.preimage hψ_cont)
  have hP₁_conn : Set.OrdConnected P₁ := ⟨fun p₁ hp₁ p₂ hp₂ p hp ↦ by
    have hp_Icc : p ∈ Set.Icc 0 pSplit := Set.ordConnected_Icc.out hp₁.1 hp₂.1 hp
    exact ⟨hp_Icc,
      hT_conn.out hp₁.2 hp₂.2 ⟨hψ_mono hp₁.1 hp_Icc hp.1, hψ_mono hp_Icc hp₂.1 hp.2⟩⟩⟩
  have hP₂_conn : Set.OrdConnected P₂ := ⟨fun p₁ hp₁ p₂ hp₂ p hp ↦ by
    have hp_Icc : p ∈ Set.Icc pSplit 1 := Set.ordConnected_Icc.out hp₁.1 hp₂.1 hp
    exact ⟨hp_Icc,
      hT_conn.out hp₂.2 hp₁.2 ⟨hψ_anti hp_Icc hp₂.1 hp.2, hψ_anti hp₁.1 hp_Icc hp.1⟩⟩⟩
  let evP : Set ℝ → Set Ω := fun P ↦
    {ω | ∃ t : ℝ, cdf Q t ∈ P ∩ Set.Ioo 0 1 ∧
      max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t}
  have hμ₁ : μ.real (evP P₁) ≤ δ₀ :=
    measureReal_exists_piece_le hX hmap hindep hδ₀ hε hP₁_closed hP₁_conn
      (fun _ hp ↦ hT_bound _ hp.2)
      (fun p hp ↦ by simpa only [ψ, mul_assoc] using hT_target (ψ p) hp.2) hε_eq
  have hμ₂ : μ.real (evP P₂) ≤ δ₀ :=
    measureReal_exists_piece_le hX hmap hindep hδ₀ hε hP₂_closed hP₂_conn
      (fun _ hp ↦ hT_bound _ hp.2)
      (fun p hp ↦ by simpa only [ψ, mul_assoc] using hT_target (ψ p) hp.2) hε_eq
  have hcov : {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧ ψ (cdf Q t) ∈ T ∧
      max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ⊆ evP P₁ ∪ evP P₂ := by
    rintro ω ⟨t, ht_ioo, htT, hle⟩
    rcases le_total (cdf Q t) pSplit with hleft | hright
    · exact Or.inl ⟨t, ⟨⟨⟨ht_ioo.1.le, hleft⟩, htT⟩, ht_ioo⟩, hle⟩
    · exact Or.inr ⟨t, ⟨⟨⟨hright, ht_ioo.2.le⟩, htT⟩, ht_ioo⟩, hle⟩
  calc μ.real {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧ ψ (cdf Q t) ∈ T ∧
          max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
            empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t}
      ≤ μ.real (evP P₁ ∪ evP P₂) := measureReal_mono hcov
    _ ≤ μ.real (evP P₁) + μ.real (evP P₂) := measureReal_union_le _ _
    _ ≤ 2 * δ₀ := by linarith

/-- Interior closed-threshold Bartl–Mendelson variance-adaptive bound: for an i.i.d. sample
`X : κ → Ω → ℝ` with common Borel probability distribution `Q` on `ℝ`, any `δ ∈ (0, 1)`, and any
`β > 1`,
`μ(∃ t, F_Q(t) ∈ (0, 1) ∧ max (β * φ_0(F_Q(t), ε_β(|κ|, δ)) * √(ε_β(|κ|, δ) / 2)) (1 / |κ|)
  ≤ F̂_X(t) - F_Q(t)) ≤ δ`. -/
theorem measureReal_exists_mem_Ioo_ge_bartlMendelson_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {δ β : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hβ : 1 < β) :
    μ.real {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
      max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
        √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) ≤
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤ δ := by
  let n : ℕ := Fintype.card κ
  rcases eq_or_ne n 1 with hn1 | hn_ne1
  · have hempty : {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
        max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β n δ) *
          √(dkwmEpsBeta β n δ / 2)) (1 / (n : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht hle
      have h1 : (1 : ℝ) ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t := by
        calc (1 : ℝ) = 1 / (n : ℝ) := by rw [hn1]; norm_num
          _ ≤ max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β n δ) *
                √(dkwmEpsBeta β n δ / 2)) (1 / (n : ℝ)) := le_max_right _ _
          _ ≤ empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t := hle
      linarith [empiricalCdfOfFintype_le_one (fun i ↦ X i ω) t, ht.1]
    change μ.real {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
      max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β n δ) *
        √(dkwmEpsBeta β n δ / 2)) (1 / (n : ℝ)) ≤
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤ δ
    rw [hempty, measureReal_empty]
    exact hδ.1.le
  · have hn : 2 ≤ n := by have := Fintype.card_pos (α := κ); omega
    have hn_pos : 0 < n := Fintype.card_pos
    have hβ0 : 0 < β := zero_lt_one.trans hβ
    let K : ℕ := (⌈Real.logb β (n : ℝ)⌉).toNat
    have hceil_pos : 1 ≤ ⌈Real.logb β (n : ℝ)⌉ := one_le_ceil_logb hβ hn
    have hK_int : (K : ℤ) = ⌈Real.logb β (n : ℝ)⌉ := Int.toNat_of_nonneg (by omega)
    have hK_ge1 : 1 ≤ K := by omega
    have hK_real : (K : ℝ) = (⌈Real.logb β (n : ℝ)⌉ : ℝ) := by exact_mod_cast hK_int
    have hK_pos_real : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge1
    let δ₀ : ℝ := δ / (2 * (K : ℝ))
    have hδ₀ : δ₀ ∈ Set.Ioo 0 1 :=
      ⟨div_pos hδ.1 (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hδ.2])⟩
    let ε : ℝ := dkwmEpsBeta β n δ
    have hε : 0 < ε := dkwmEpsBeta_pos hβ hn hδ
    have hε_eq : ε = dkwmEps n δ₀ := by
      dsimp [ε, δ₀]
      rw [dkwmEpsBeta_eq_dkwmEps, hK_real]
    let evT : Set ℝ → Set Ω := fun T ↦
      {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
        dkwmPhi0 (cdf Q t) ε * √(ε / 2) ∈ T ∧
        max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
          empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t}
    let T_geom : ℕ → Set ℝ := fun r ↦ Set.Icc (β ^ (-(r + 1 : ℤ))) (β ^ (-(r : ℤ)))
    let T_bot : Set ℝ := Set.Iic (β ^ (-(K : ℤ)))
    have hcover : {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
        max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
          empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ⊆
        (⋃ r ∈ Finset.Ico 1 K, evT (T_geom r)) ∪ evT T_bot := by
      rintro ω ⟨t, ht_ioo, hle⟩
      set y := dkwmPhi0 (cdf Q t) ε * √(ε / 2)
      have hnot_top : y ≤ β ^ (-1 : ℤ) := by
        by_contra hgt
        push Not at hgt
        have h1 : 1 < β * dkwmPhi0 (cdf Q t) ε * √(ε / 2) := by
          calc (1 : ℝ) = β * β ^ (-1 : ℤ) := by rw [zpow_neg_one, mul_inv_cancel₀ hβ0.ne']
            _ < β * y := mul_lt_mul_of_pos_left hgt hβ0
            _ = β * dkwmPhi0 (cdf Q t) ε * √(ε / 2) := by dsimp [y]; ring
        have h2 : 1 < empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t :=
          h1.trans_le ((le_max_left _ _).trans hle)
        linarith [empiricalCdfOfFintype_le_one (fun i ↦ X i ω) t, ht_ioo.1]
      rcases mem_Iic_or_exists_mem_Icc_zpow hK_ge1 hnot_top with hbot | ⟨r, hr, hmem⟩
      · exact Or.inr ⟨t, ht_ioo, hbot, hle⟩
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨r, hr, ⟨t, ht_ioo, hmem, hle⟩⟩)
    have hμ_geom : ∀ r, μ.real (evT (T_geom r)) ≤ 2 * δ₀ := fun r ↦
      measureReal_exists_preimage_dkwmPhi0_le hX hmap hindep hδ₀ hε
        isClosed_Icc Set.ordConnected_Icc (fun _ hy ↦ hy.2)
        (fun y hy ↦ le_trans (by
          calc β ^ (-(r : ℤ)) = β * β ^ (-(r + 1 : ℤ)) := by
                rw [show (-(r : ℤ)) = 1 + (-(r + 1 : ℤ)) by ring, zpow_add₀ hβ0.ne', zpow_one]
            _ ≤ β * y := mul_le_mul_of_nonneg_left hy.1 hβ0.le) (le_max_left _ _)) hε_eq
    have hK_target : β ^ (-(K : ℤ)) ≤ 1 / (Fintype.card κ : ℝ) := by
      change β ^ (-(K : ℤ)) ≤ 1 / (n : ℝ)
      rw [hK_int]
      exact zpow_neg_ceil_logb_le_one_div hβ hn_pos
    have hμ_bot : μ.real (evT T_bot) ≤ 2 * δ₀ :=
      measureReal_exists_preimage_dkwmPhi0_le hX hmap hindep hδ₀ hε
        isClosed_Iic Set.ordConnected_Iic (fun _ hy ↦ hy)
        (fun _ _ ↦ hK_target.trans (le_max_right _ _)) hε_eq
    have hsum_ico : μ.real (⋃ r ∈ Finset.Ico 1 K, evT (T_geom r)) ≤
        ((K - 1 : ℕ) : ℝ) * (2 * δ₀) := by
      refine (measureReal_biUnion_finset_le (Finset.Ico 1 K) _).trans ?_
      calc ∑ r ∈ Finset.Ico 1 K, μ.real (evT (T_geom r))
          ≤ ∑ _r ∈ Finset.Ico 1 K, (2 * δ₀) := Finset.sum_le_sum fun r _ ↦ hμ_geom r
        _ = ((K - 1 : ℕ) : ℝ) * (2 * δ₀) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have htot : ((K - 1 : ℕ) : ℝ) * (2 * δ₀) + 2 * δ₀ = δ := by
      rw [Nat.cast_sub hK_ge1, Nat.cast_one]
      have h2K : (2 * (K : ℝ)) ≠ 0 := by linarith
      dsimp [δ₀]
      field_simp [h2K]
      ring
    calc μ.real {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
            max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
              empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t}
        ≤ μ.real ((⋃ r ∈ Finset.Ico 1 K, evT (T_geom r)) ∪ evT T_bot) :=
          measureReal_mono hcover
      _ ≤ μ.real (⋃ r ∈ Finset.Ico 1 K, evT (T_geom r)) + μ.real (evT T_bot) :=
          measureReal_union_le _ _
      _ ≤ ((K - 1 : ℕ) : ℝ) * (2 * δ₀) + 2 * δ₀ := add_le_add hsum_ico hμ_bot
      _ = δ := htot

/-- **Bartl–Mendelson-type variance-adaptive bound**: for an i.i.d. sample `X : κ → Ω → ℝ` with
common Borel probability distribution `Q` on `ℝ`, any `δ ∈ (0, 1)`, and any `β > 1`,
`μ(∃ t ∈ ℝ, F̂_X(t) - F_Q(t) > max (β * φ_0(F_Q(t), ε_β(|κ|, δ)) * √(ε_β(|κ|, δ) / 2)) (1 / |κ|))
  ≤ δ`. -/
theorem measureReal_exists_empiricalCdfOfFintype_sub_cdf_gt_bartlMendelson_le
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {δ β : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hβ : 1 < β) :
    μ.real {ω | ∃ t : ℝ,
      max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
        √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) <
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ≤ δ := by
  have hsub : {ω | ∃ t : ℝ,
      max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
        √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) <
      empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ⊆
      {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
        max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
          √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ∪
      (dkwmExtremeEvent Q X 0)ᶜ := by
    rintro ω ⟨t, hlt⟩
    by_cases hω_ext : ω ∈ dkwmExtremeEvent Q X 0
    · left
      refine ⟨t, ⟨?_, ?_⟩, hlt.le⟩
      · refine lt_of_le_of_ne (cdf_nonneg Q t) fun h0 ↦ ?_
        have hle0 := mem_dkwmExtremeEvent_iff.mp hω_ext t (Or.inl h0.symm)
        rw [← h0, klModulus_zero_left] at hle0
        have hpos_n : (0 : ℝ) < 1 / (Fintype.card κ : ℝ) :=
          one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        linarith [le_max_right
          (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
            √(dkwmEpsBeta β (Fintype.card κ) δ / 2))
          (1 / (Fintype.card κ : ℝ))]
      · refine lt_of_le_of_ne (cdf_le_one Q t) fun h1 ↦ ?_
        have hmem1 : cdf Q t ∈ Set.Icc (Real.exp (-0)) 1 := by
          rw [neg_zero, Real.exp_zero]
          exact ⟨h1.ge, h1.le⟩
        have hle0 := mem_dkwmExtremeEvent_iff.mp hω_ext t (Or.inr hmem1)
        rw [h1, klModulus_one_left] at hle0
        have hpos_n : (0 : ℝ) < 1 / (Fintype.card κ : ℝ) :=
          one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
        linarith [le_max_right
          (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
            √(dkwmEpsBeta β (Fintype.card κ) δ / 2))
          (1 / (Fintype.card κ : ℝ))]
    · exact Or.inr hω_ext
  have hnull_m : μ (dkwmExtremeEvent Q X 0)ᶜ = 0 := ae_iff.mp (ae_mem_dkwmExtremeEvent hX hmap 0)
  have hnull : μ.real (dkwmExtremeEvent Q X 0)ᶜ = 0 := by
    rw [measureReal_def, hnull_m, ENNReal.toReal_zero]
  calc μ.real {ω | ∃ t : ℝ,
          max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
            √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) <
          empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t}
      ≤ μ.real ({ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
            max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
              √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) ≤
            empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} ∪
          (dkwmExtremeEvent Q X 0)ᶜ) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
            max (β * dkwmPhi0 (cdf Q t) (dkwmEpsBeta β (Fintype.card κ) δ) *
              √(dkwmEpsBeta β (Fintype.card κ) δ / 2)) (1 / (Fintype.card κ : ℝ)) ≤
            empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t} +
          μ.real (dkwmExtremeEvent Q X 0)ᶜ := measureReal_union_le _ _
    _ ≤ δ + 0 := add_le_add
          (measureReal_exists_mem_Ioo_ge_bartlMendelson_le hX hmap hindep hδ hβ)
          hnull.le
    _ = δ := add_zero δ

/-! ### 4. Simultaneous Lower-Confidence Bound -/

/-- **Simultaneous lower-confidence bound**: for an i.i.d. sample `X : κ → Ω → ℝ` with common
Borel probability distribution `Q` on `ℝ`, any `δ ∈ (0, 1)`, and any `β > 1`, with probability at
least `1 - δ`, simultaneously for all `t ∈ ℝ`,
`F̂_X(t) - max (U(F̂_X(t), ε_β(|κ|, δ))) (1 / |κ|) < F_Q(t)`. -/
theorem one_sub_le_measureReal_forall_sub_dkwmLowerConfWidth_lt_cdf
    (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, μ.map (X i) = Q) (hindep : iIndepFun X μ)
    {δ β : ℝ} (hδ : δ ∈ Set.Ioo 0 1) (hβ : 1 < β) :
    1 - δ ≤ μ.real {ω | ∀ t : ℝ,
      empiricalCdfOfFintype (fun i ↦ X i ω) t -
        max (dkwmLowerConfWidth β (empiricalCdfOfFintype (fun i ↦ X i ω) t)
          (dkwmEpsBeta β (Fintype.card κ) δ)) (1 / (Fintype.card κ : ℝ)) < cdf Q t} := by
  let ε : ℝ := dkwmEpsBeta β (Fintype.card κ) δ
  let Sbad : Set Ω :=
    {ω | ∃ t : ℝ, cdf Q t ∈ Set.Ioo 0 1 ∧
      max (β * dkwmPhi0 (cdf Q t) ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) ≤
        empiricalCdfOfFintype (fun i ↦ X i ω) t - cdf Q t}
  let Sgood : Set Ω :=
    {ω | ∀ t : ℝ,
      empiricalCdfOfFintype (fun i ↦ X i ω) t -
        max (dkwmLowerConfWidth β (empiricalCdfOfFintype (fun i ↦ X i ω) t) ε)
          (1 / (Fintype.card κ : ℝ)) < cdf Q t}
  have hbad_le : μ.real Sbad ≤ δ :=
    measureReal_exists_mem_Ioo_ge_bartlMendelson_le hX hmap hindep hδ hβ
  have hsub_compl : Sbadᶜ ⊆ (Sbadᶜ ∩ dkwmExtremeEvent Q X 0) ∪ (dkwmExtremeEvent Q X 0)ᶜ := by
    intro ω hω
    by_cases hext : ω ∈ dkwmExtremeEvent Q X 0
    · exact Or.inl ⟨hω, hext⟩
    · exact Or.inr hext
  have hnull_m : μ (dkwmExtremeEvent Q X 0)ᶜ = 0 := ae_iff.mp (ae_mem_dkwmExtremeEvent hX hmap 0)
  have hnull : μ.real (dkwmExtremeEvent Q X 0)ᶜ = 0 := by
    rw [measureReal_def, hnull_m, ENNReal.toReal_zero]
  have hsub_good : Sbadᶜ ∩ dkwmExtremeEvent Q X 0 ⊆ Sgood := by
    rintro ω ⟨hnot_bad, hω_ext⟩ t
    set q := empiricalCdfOfFintype (fun i ↦ X i ω) t
    set p := cdf Q t
    have hq_Icc : q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨empiricalCdfOfFintype_nonneg _ t, empiricalCdfOfFintype_le_one _ t⟩
    have hpos_n : (0 : ℝ) < 1 / (Fintype.card κ : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    rcases (cdf_nonneg Q t).eq_or_lt with hp0 | hp0
    · have hle0 := mem_dkwmExtremeEvent_iff.mp hω_ext t (Or.inl hp0.symm)
      rw [← hp0, klModulus_zero_left] at hle0
      have hlt_n : q - p < 1 / (Fintype.card κ : ℝ) := by linarith
      linarith [le_max_right (dkwmLowerConfWidth β q ε) (1 / (Fintype.card κ : ℝ))]
    · rcases (cdf_le_one Q t).eq_or_lt with hp1 | hp1
      · have hmem1 : cdf Q t ∈ Set.Icc (Real.exp (-0)) 1 := by
          rw [neg_zero, Real.exp_zero]
          exact ⟨hp1.ge, hp1.le⟩
        have hle0 := mem_dkwmExtremeEvent_iff.mp hω_ext t (Or.inr hmem1)
        rw [hp1, klModulus_one_left] at hle0
        have hlt_n : q - p < 1 / (Fintype.card κ : ℝ) := by linarith
        linarith [le_max_right (dkwmLowerConfWidth β q ε) (1 / (Fintype.card κ : ℝ))]
      · have hp_ioo : p ∈ Set.Ioo 0 1 := ⟨hp0, hp1⟩
        have hlt_max : q - p <
            max (β * dkwmPhi0 p ε * √(ε / 2)) (1 / (Fintype.card κ : ℝ)) := by
          by_contra hle
          push Not at hle
          exact hnot_bad ⟨t, hp_ioo, hle⟩
        rcases eq_or_ne (Fintype.card κ) 1 with hn1 | hn_ne1
        · have h1 : 1 / (Fintype.card κ : ℝ) = 1 := by rw [hn1]; norm_num
          have hlt_1 : q - p < 1 / (Fintype.card κ : ℝ) := by linarith [hq_Icc.2]
          linarith [le_max_right (dkwmLowerConfWidth β q ε) (1 / (Fintype.card κ : ℝ))]
        · have hn : 2 ≤ Fintype.card κ := by have := Fintype.card_pos (α := κ); omega
          have hε : 0 < ε := dkwmEpsBeta_pos hβ hn hδ
          rcases lt_max_iff.mp hlt_max with hlt_phi | hlt_n
          · have hinv := sub_dkwmLowerConfWidth_lt_of_sub_lt_dkwmPhi0 hβ hε hp_ioo hq_Icc hlt_phi
            linarith [le_max_left (dkwmLowerConfWidth β q ε) (1 / (Fintype.card κ : ℝ))]
          · linarith [le_max_right (dkwmLowerConfWidth β q ε) (1 / (Fintype.card κ : ℝ))]
  calc 1 - δ ≤ 1 - μ.real Sbad := by linarith
    _ ≤ μ.real Sbadᶜ := measureReal_compl_ge_one_sub
    _ ≤ μ.real (Sbadᶜ ∩ dkwmExtremeEvent Q X 0) + μ.real (dkwmExtremeEvent Q X 0)ᶜ :=
        (measureReal_mono hsub_compl).trans (measureReal_union_le _ _)
    _ = μ.real (Sbadᶜ ∩ dkwmExtremeEvent Q X 0) := by rw [hnull, add_zero]
    _ ≤ μ.real Sgood := measureReal_mono hsub_good

end Corollaries

/-! ### 5. Non-Degenerate Continuous I.I.D. Benchmark -/

section Benchmark

/-- **Intended-domain joint non-vacuity benchmark**: for every sample size `n ≥ 2`, the uniform
probability measure `Q = volume.restrict [0, 1]` on `ℝ` together with the coordinate projections on
`(Fin n → ℝ, Q^{\otimes n})` jointly satisfies all hypotheses of the localized DKWM theorems and
corollaries, with `Continuous (cdf Q)` and `cdf Q (1 / 2) = 1 / 2`. -/
theorem exists_continuous_iid_dkwm_benchmark {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Q : Measure ℝ) (μ : Measure (Fin n → ℝ)) (X : Fin n → (Fin n → ℝ) → ℝ),
      IsProbabilityMeasure Q ∧
      IsProbabilityMeasure μ ∧
      (∀ i, Measurable (X i)) ∧
      (∀ i, μ.map (X i) = Q) ∧
      iIndepFun X μ ∧
      Continuous (cdf Q) ∧
      cdf Q (1 / 2) = 1 / 2 ∧
      2 ≤ Fintype.card (Fin n) := by
  let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    dsimp [Q]
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Q
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω ↦ ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_pi_apply i
  have hX_map : ∀ i, μ.map (X i) = Q :=
    fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ Q) i).map_eq
  have hX_indep : iIndepFun X μ := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)]
    have hid : (fun ω : Fin n → ℝ ↦ fun i : Fin n ↦ X i ω) = id := rfl
    rw [hid, Measure.map_id]
    simp only [μ, hX_map]
  have hcdf_eq : ∀ t : ℝ, cdf Q t = max 0 (min t 1) := by
    intro t
    rw [cdf_eq_real, measureReal_def]
    dsimp [Q]
    rw [Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt t 0 with ht0 | ht0
    · have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 ⊆ {0} := by
        intro x ⟨hx1, hx2⟩
        simp only [Set.mem_singleton_iff]
        linarith [Set.mem_Iic.mp hx1, hx2.1]
      have hvol0 : volume (Set.Iic t ∩ Set.Icc (0 : ℝ) 1) = 0 :=
        measure_mono_null hinter volume_singleton
      rw [hvol0, ENNReal.toReal_zero, max_eq_left (min_le_left t 1 |>.trans ht0)]
    · rcases le_or_gt t 1 with ht1 | ht1
      · have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx2.1, hx1⟩, fun ⟨hx0, hxt⟩ ↦ ⟨hxt, hx0, hxt.trans ht1⟩⟩
        rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht0.le, min_eq_left ht1,
          max_eq_right ht0.le]
      · have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨_, hx2⟩ ↦ hx2, fun hx ↦ ⟨hx.2.trans ht1.le, hx⟩⟩
        rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
          min_eq_right ht1.le, max_eq_right zero_le_one]
  have hcdf_cont : Continuous (cdf Q) := by
    rw [funext hcdf_eq]
    exact continuous_const.max (continuous_id.min continuous_const)
  have hcdf_half : cdf Q (1 / 2) = 1 / 2 := by
    rw [hcdf_eq]
    norm_num
  exact ⟨Q, μ, X, hQ_prob, hμ_prob, hX_meas, hX_map, hX_indep, hcdf_cont, hcdf_half,
    (Fintype.card_fin n).symm ▸ hn⟩

end Benchmark

end Papers.arxiv_2403_16651
