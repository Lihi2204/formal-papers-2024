module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import Papers.arxiv_2402_17462.CovarianceBilinearSaddle

/-!
# Saddle Representations and Polarization Duality for Upper and Lower Covariances

Re-exports the bilinear saddle representations (`CovarianceBilinearSaddle`) and formalizes the
polarization domain-restriction lemma (Lemma 3.13), Sion minimax polarization representations,
saddle-point attainment (Lemma 3.14), and self-covariance reduction (Proposition 3.12).

## Main declarations

* `sSup_sInf_range_upperExpectation_half_sub_ereal`, `sSup_sInf_Icc_upperExpectation_half_sub_eq`,
  `sInf_sSup_range_lowerExpectation_half_sub_ereal`, `sInf_sSup_Icc_lowerExpectation_half_sub_eq`.
* `upperCovariance_eq_sSup_sInf_meanUncertainty_half_sub`, `exists_saddle_upperCovariance_half_sub`,
  `lowerCovariance_eq_sInf_sSup_meanUncertainty_half_sub`, `exists_saddle_lowerCovariance_half_sub`,
  `upperCovariance_self_eq_upperVariance`, `lowerCovariance_self_eq_lowerVariance`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`, Section 3):
`\label{lem1}` lines 533–559 (`sSup_sInf_range_upperExpectation_half_sub_ereal`,
`sSup_sInf_Icc_upperExpectation_half_sub_eq`, `sInf_sSup_range_lowerExpectation_half_sub_ereal`,
`sInf_sSup_Icc_lowerExpectation_half_sub_eq`), Lemma 3.14 lines 561–586 and Proposition 3.12
(`\label{pro1}`) lines 518–527 (`upperCovariance_eq_sSup_sInf_meanUncertainty_half_sub`,
`exists_saddle_upperCovariance_half_sub`, `lowerCovariance_eq_sInf_sSup_meanUncertainty_half_sub`,
`exists_saddle_lowerCovariance_half_sub`, `upperCovariance_self_eq_upperVariance`,
`lowerCovariance_self_eq_lowerVariance`).
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Optimization Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Lemma 3.13: Polarization domain restriction to mean-uncertainty intervals -/

section PolarizationDomainRestriction
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bddAbove_sq_sub_sq {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) (α β : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂P) '' 𝓟) := by
  obtain ⟨B, hB⟩ := hU.bddAbove_integral_sub_sq h𝓟_prob α
  refine ⟨B, ?_⟩; rintro _ ⟨P, hP, rfl⟩; dsimp only; have := h𝓟_prob P hP
  rw [integral_sub ((hU.sub_const h𝓟_prob α).1 P hP).integrable_sq
    ((hV.sub_const h𝓟_prob β).1 P hP).integrable_sq]
  linarith [show ∫ ω, (U ω - α) ^ 2 ∂P ≤ B from hB ⟨P, hP, rfl⟩,
    integral_nonneg (μ := P) fun ω ↦ sq_nonneg (V ω - β)]

private noncomputable def clampMean (𝓟 : Set (Measure Ω)) (W : Ω → ℝ) (t : ℝ) : ℝ :=
  min (upperMean 𝓟 W) (max (lowerMean 𝓟 W) t)

private lemma clampMean_mem {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {W : Ω → ℝ}
    (hW : HasFiniteUpperSqMoment 𝓟 W) (t : ℝ) :
    clampMean 𝓟 W t ∈ meanUncertainty 𝓟 W := by
  have hlu := lowerMean_le_upperMean h𝓟_ne h𝓟_prob hW
  dsimp only [clampMean]; exact ⟨le_min hlu (le_max_left _ _), min_le_left _ _⟩

private lemma upperExp_sq_sub_sq_clamp_le {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) (α β : ℝ) :
    upperExpectation 𝓟 (fun ω ↦ (U ω - clampMean 𝓟 U α) ^ 2 - (V ω - β) ^ 2) ≤
      upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2) := by
  set α₀ := clampMean 𝓟 U α; have hlu := lowerMean_le_upperMean h𝓟_ne h𝓟_prob hU
  rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
  dsimp only; have := h𝓟_prob P hP
  refine le_trans ?_ (le_upperExpectation_of_mem (bddAbove_sq_sub_sq h𝓟_prob hU hV α β) hP)
  rw [integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) α₀ β,
    integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) α β]
  have hUm := integral_mem_meanUncertainty h𝓟_prob hU hP
  have hprod : 0 ≤ (∫ ω, U ω ∂P - α₀) * (α₀ - α) := by
    dsimp only [α₀, clampMean]
    rcases lt_or_ge (upperMean 𝓟 U) α with hgt | hle
    · rw [min_eq_left (le_max_of_le_right hgt.le)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hUm.2]) (by linarith)
    · rcases lt_or_ge α (lowerMean 𝓟 U) with hlt | hge
      · rw [max_eq_left hlt.le, min_eq_right hlu]
        exact mul_nonneg (by linarith [hUm.1]) (by linarith)
      · rw [max_eq_right hge, min_eq_right hle]; simp
  have hsq : (∫ ω, U ω ∂P - α) ^ 2 =
      (∫ ω, U ω ∂P - α₀) ^ 2 + 2 * (∫ ω, U ω ∂P - α₀) * (α₀ - α) + (α₀ - α) ^ 2 := by ring
  nlinarith [sq_nonneg (α₀ - α)]

private lemma upperExp_sq_sub_sq_le_clamp {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) (α β : ℝ) :
    upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2) ≤
      upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - clampMean 𝓟 V β) ^ 2) := by
  set β₀ := clampMean 𝓟 V β; have hlu := lowerMean_le_upperMean h𝓟_ne h𝓟_prob hV
  rw [upperExpectation_apply]; refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
  dsimp only; have := h𝓟_prob P hP
  refine le_trans ?_ (le_upperExpectation_of_mem (bddAbove_sq_sub_sq h𝓟_prob hU hV α β₀) hP)
  rw [integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) α β,
    integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) α β₀]
  have hVm := integral_mem_meanUncertainty h𝓟_prob hV hP
  have hprod : 0 ≤ (∫ ω, V ω ∂P - β₀) * (β₀ - β) := by
    dsimp only [β₀, clampMean]
    rcases lt_or_ge (upperMean 𝓟 V) β with hgt | hle
    · rw [min_eq_left (le_max_of_le_right hgt.le)]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hVm.2]) (by linarith)
    · rcases lt_or_ge β (lowerMean 𝓟 V) with hlt | hge
      · rw [max_eq_left hlt.le, min_eq_right hlu]
        exact mul_nonneg (by linarith [hVm.1]) (by linarith)
      · rw [max_eq_right hge, min_eq_right hle]; simp
  have hsq : (∫ ω, V ω ∂P - β) ^ 2 =
      (∫ ω, V ω ∂P - β₀) ^ 2 + 2 * (∫ ω, V ω ∂P - β₀) * (β₀ - β) + (β₀ - β) ^ 2 := by ring
  nlinarith [sq_nonneg (β₀ - β)]

private lemma bddBelow_slice_upperExp_sq_sub_sq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V)
    (s : Set ℝ) (β : ℝ) :
    BddBelow ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' s) := by
  obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
  refine ⟨Var[U; P] - Var[V; P] - (∫ ω, V ω ∂P - β) ^ 2, ?_⟩
  rintro _ ⟨α, _, rfl⟩; dsimp only
  refine le_trans ?_ (le_upperExpectation_of_mem (bddAbove_sq_sub_sq h𝓟_prob hU hV α β) hP)
  rw [integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) α β]
  linarith [sq_nonneg (∫ ω, U ω ∂P - α)]

private lemma bddAbove_outer_upperExp_sq_sub_sq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V)
    (sU sV : Set ℝ) (hsU : sU.Nonempty) :
    BddAbove ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' sU)) ''
      sV) := by
  obtain ⟨α₀, hα₀⟩ := hsU; obtain ⟨B, hB⟩ := hU.bddAbove_integral_sub_sq h𝓟_prob α₀
  refine ⟨B, ?_⟩; rintro _ ⟨β, _, rfl⟩; dsimp only
  refine (csInf_le (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV sU β)
    ⟨α₀, hα₀, rfl⟩).trans ?_
  dsimp only; rw [upperExpectation_apply]
  refine csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ ?_
  dsimp only; have := h𝓟_prob P hP
  rw [integral_sub ((hU.sub_const h𝓟_prob α₀).1 P hP).integrable_sq
    ((hV.sub_const h𝓟_prob β).1 P hP).integrable_sq]
  linarith [show ∫ ω, (U ω - α₀) ^ 2 ∂P ≤ B from hB ⟨P, hP, rfl⟩,
    integral_nonneg (μ := P) fun ω ↦ sq_nonneg (V ω - β)]

private lemma sInf_slice_upperExp_sq_sub_sq_eq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V)
    {s : Set ℝ} (hsub : meanUncertainty 𝓟 U ⊆ s) (β : ℝ) :
    sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' s) =
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 U) := by
  have hMU_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU
  refine le_antisymm
    (csInf_le_csInf (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV s β)
      (hMU_ne.image _) (Set.image_mono hsub))
    (le_csInf ((hMU_ne.mono hsub).image _) fun _ ⟨α, _, h⟩ ↦ h ▸ ?_)
  exact (csInf_le (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV _ β)
    ⟨clampMean 𝓟 U α, clampMean_mem h𝓟_ne h𝓟_prob hU α, rfl⟩).trans
    (upperExp_sq_sub_sq_clamp_le h𝓟_ne h𝓟_prob hU hV α β)

private lemma sSup_sInf_upperExp_sq_sub_sq_eq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V)
    {sU sV : Set ℝ} (hsubU : meanUncertainty 𝓟 U ⊆ sU) (hsubV : meanUncertainty 𝓟 V ⊆ sV) :
    sSup ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' sU)) ''
      sV) =
    sSup ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 U)) '' meanUncertainty 𝓟 V) := by
  have hMU_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU
  have hMV_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV
  rw [Set.image_congr fun β _ ↦ sInf_slice_upperExp_sq_sub_sq_eq h𝓟_ne h𝓟_prob hU hV hsubU β]
  refine le_antisymm
    (csSup_le ((hMV_ne.mono hsubV).image _) fun _ ⟨β, _, h⟩ ↦ h ▸ ?_)
    (csSup_le_csSup (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV _ sV hMU_ne)
      (hMV_ne.image _) (Set.image_mono hsubV))
  have hslice_le :
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 U) ≤
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦
        (U ω - α) ^ 2 - (V ω - clampMean 𝓟 V β) ^ 2)) '' meanUncertainty 𝓟 U) :=
    le_csInf (hMU_ne.image _) fun _ ⟨α, hα, h'⟩ ↦ h' ▸
      (csInf_le (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV _ β)
        ⟨α, hα, rfl⟩).trans (upperExp_sq_sub_sq_le_clamp h𝓟_ne h𝓟_prob hU hV α β)
  exact hslice_le.trans (le_csSup
    (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV _ _ hMU_ne)
    ⟨clampMean 𝓟 V β, clampMean_mem h𝓟_ne h𝓟_prob hV β, rfl⟩)

private lemma ereal_coe_sInf_range {f : ℝ → ℝ} (hbdd : BddBelow (Set.range f)) :
    ((sInf (Set.range f) : ℝ) : EReal) = sInf (Set.range fun x : ℝ ↦ ((f x : ℝ) : EReal)) := by
  apply le_antisymm
  · rw [sInf_range]
    refine le_iInf fun x ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, rfl⟩)
  · set L : EReal := sInf (Set.range fun x : ℝ ↦ ((f x : ℝ) : EReal))
    have htop : L < ⊤ := (sInf_le (s := Set.range fun x : ℝ ↦ ((f x : ℝ) : EReal))
      ⟨(0 : ℝ), rfl⟩).trans_lt (EReal.coe_lt_top _)
    obtain ⟨b, hb⟩ := hbdd
    have hbot : ⊥ < L := (EReal.bot_lt_coe b).trans_le
      (le_sInf (by rintro _ ⟨x, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hb ⟨x, rfl⟩)))
    have hL_le : ∀ x : ℝ, L ≤ ((f x : ℝ) : EReal) := fun x ↦ sInf_le ⟨x, rfl⟩
    change L ≤ ((sInf (Set.range f) : ℝ) : EReal)
    clear_value L; lift L to ℝ using ⟨htop.ne, hbot.ne'⟩
    rw [EReal.coe_le_coe_iff]
    refine le_csInf (Set.range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hL_le x)

private lemma ereal_coe_sSup_range {f : ℝ → ℝ} (hbdd : BddAbove (Set.range f)) :
    ((sSup (Set.range f) : ℝ) : EReal) = sSup (Set.range fun x : ℝ ↦ ((f x : ℝ) : EReal)) := by
  apply le_antisymm
  · set R : EReal := sSup (Set.range fun x : ℝ ↦ ((f x : ℝ) : EReal))
    have hbot : ⊥ < R := (EReal.bot_lt_coe _).trans_le
      (le_sSup (s := Set.range fun x : ℝ ↦ ((f x : ℝ) : EReal)) ⟨(0 : ℝ), rfl⟩)
    obtain ⟨B, hB⟩ := hbdd
    have htop : R < ⊤ := (sSup_le (by
      rintro _ ⟨x, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hB ⟨x, rfl⟩))).trans_lt
      (EReal.coe_lt_top B)
    have hR_ge : ∀ x : ℝ, ((f x : ℝ) : EReal) ≤ R := fun x ↦ le_sSup ⟨x, rfl⟩
    change ((sSup (Set.range f) : ℝ) : EReal) ≤ R
    clear_value R; lift R to ℝ using ⟨htop.ne, hbot.ne'⟩
    rw [EReal.coe_le_coe_iff]
    refine csSup_le (Set.range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hR_ge x)
  · rw [sSup_range]
    refine iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨x, rfl⟩)

/-- Domain restriction from `ℝ` to `meanUncertainty` in `EReal` for the upper-expectation
polarization saddle (`\label{lem1}`, Lemma 3.13 (1)). -/
theorem sSup_sInf_range_upperExpectation_half_sub_ereal {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    sSup (Set.range fun β : ℝ ↦
      sInf (Set.range fun α : ℝ ↦
        ((upperExpectation 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) : ℝ) : EReal))) =
    ((sSup ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
        meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2))) ''
      meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2)) : ℝ) : EReal) := by
  have hU := hasFiniteUpperSqMoment_half_add hX hY
  have hV := hasFiniteUpperSqMoment_half_sub hX hY
  have h1 : ∀ β : ℝ,
      sInf (Set.range fun α : ℝ ↦
        ((upperExpectation 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) : ℝ) : EReal)) =
      ((sInf (Set.range fun α : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) : ℝ) : EReal) := by
    intro β; refine (ereal_coe_sInf_range ?_).symm
    simpa only [← Set.image_univ] using
      bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV Set.univ β
  simp_rw [h1]
  rw [← ereal_coe_sSup_range (by
    simpa only [← Set.image_univ] using
      bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV Set.univ Set.univ Set.univ_nonempty)]
  congr 1
  have huniv := sSup_sInf_upperExp_sq_sub_sq_eq h𝓟_ne h𝓟_prob hU hV
    (Set.subset_univ _) (Set.subset_univ _)
  simpa only [Set.image_univ] using huniv

/-- Interval-domain restriction for the upper-expectation polarization saddle
(`\label{lem1}`, Lemma 3.13). -/
theorem sSup_sInf_Icc_upperExpectation_half_sub_eq {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aU bU aV bV : ℝ}
    (hsubU : meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2) ⊆ Set.Icc aU bU)
    (hsubV : meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2) ⊆ Set.Icc aV bV) :
    sSup ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
        Set.Icc aU bU)) '' Set.Icc aV bV) =
    sSup ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
        meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2))) ''
      meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2)) :=
  sSup_sInf_upperExp_sq_sub_sq_eq h𝓟_ne h𝓟_prob
    (hasFiniteUpperSqMoment_half_add hX hY) (hasFiniteUpperSqMoment_half_sub hX hY) hsubU hsubV

private lemma lowerExp_sq_sub_sq_eq_neg_upperExp {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) (α β : ℝ) :
    lowerExpectationMeasure 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2) =
      -upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2) := by
  rw [lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne (by
    convert bddAbove_sq_sub_sq h𝓟_prob hV hU β α using 4 with P ω; ring)]
  congr 2; ext ω; simp only [Pi.neg_apply]; ring

/-- Domain restriction from `ℝ` to `meanUncertainty` in `EReal` for the lower-expectation
polarization saddle (`\label{lem1}`, Lemma 3.13 (2)). -/
theorem sInf_sSup_range_lowerExpectation_half_sub_ereal {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    sInf (Set.range fun α : ℝ ↦
      sSup (Set.range fun β : ℝ ↦
        ((lowerExpectationMeasure 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2) : ℝ) : EReal))) =
    ((sInf ((fun α : ℝ ↦
      sSup ((fun β : ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
        meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2))) ''
      meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2)) : ℝ) : EReal) := by
  set U : Ω → ℝ := fun ω ↦ (X ω + Y ω) / 2
  set V : Ω → ℝ := fun ω ↦ (X ω - Y ω) / 2
  have hU := hasFiniteUpperSqMoment_half_add hX hY
  have hV := hasFiniteUpperSqMoment_half_sub hX hY
  have h1 : ∀ α : ℝ,
      sSup (Set.range fun β : ℝ ↦
        ((lowerExpectationMeasure 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2) : ℝ) : EReal)) =
      ((-sInf (Set.range fun β : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2)) : ℝ) : EReal) := by
    intro α
    have hlow_eq : (fun β : ℝ ↦
        ((lowerExpectationMeasure 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2) : ℝ) : EReal)) =
        fun β : ℝ ↦ ((-upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2) : ℝ) : EReal) :=
      funext fun β ↦ by rw [lowerExp_sq_sub_sq_eq_neg_upperExp h𝓟_ne h𝓟_prob hU hV α β]
    rw [hlow_eq, ← ereal_coe_sSup_range (by
      obtain ⟨b, hb⟩ := bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU Set.univ α
      refine ⟨-b, ?_⟩; rintro _ ⟨β, rfl⟩; dsimp only
      exact neg_le_neg (hb ⟨β, Set.mem_univ β, rfl⟩))]
    congr 1
    simpa only [Set.image_univ] using sSup_neg_image_eq_aux Set.univ_nonempty
      (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU Set.univ α)
  dsimp only [U, V] at h1
  simp_rw [h1]
  rw [← ereal_coe_sInf_range (by
    obtain ⟨B, hB⟩ := bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU
      Set.univ Set.univ Set.univ_nonempty
    refine ⟨-B, ?_⟩; rintro _ ⟨α, rfl⟩; dsimp only
    exact neg_le_neg (hB ⟨α, Set.mem_univ α, by simp only [Set.image_univ]⟩))]
  congr 1
  have huniv : sInf (Set.range fun α : ℝ ↦
      -sInf (Set.range fun β : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2))) =
      -sSup (Set.range fun α : ℝ ↦
        sInf (Set.range fun β : ℝ ↦
          upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2))) := by
    simpa only [Set.image_univ] using sInf_neg_image_eq_aux Set.univ_nonempty
      (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU Set.univ Set.univ Set.univ_nonempty)
  rw [huniv]
  have hdom := sSup_sInf_upperExp_sq_sub_sq_eq h𝓟_ne h𝓟_prob hV hU
    (Set.subset_univ _) (Set.subset_univ _)
  simp only [Set.image_univ] at hdom
  rw [hdom, ← sInf_neg_image_eq_aux (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU)
    (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU _ _
      (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV))]
  refine congrArg sInf (Set.image_congr fun α _ ↦ ?_)
  rw [← sSup_neg_image_eq_aux (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV)
    (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU _ α)]
  refine congrArg sSup (Set.image_congr fun β _ ↦ ?_)
  exact (lowerExp_sq_sub_sq_eq_neg_upperExp h𝓟_ne h𝓟_prob hU hV α β).symm

/-- Interval-domain restriction for the lower-expectation polarization saddle
(`\label{lem1}`, Lemma 3.13). -/
theorem sInf_sSup_Icc_lowerExpectation_half_sub_eq {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {aU bU aV bV : ℝ}
    (hsubU : meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2) ⊆ Set.Icc aU bU)
    (hsubV : meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2) ⊆ Set.Icc aV bV) :
    sInf ((fun α : ℝ ↦
      sSup ((fun β : ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
        Set.Icc aV bV)) '' Set.Icc aU bU) =
    sInf ((fun α : ℝ ↦
      sSup ((fun β : ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦
          ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
        meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2))) ''
      meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2)) := by
  set U : Ω → ℝ := fun ω ↦ (X ω + Y ω) / 2
  set V : Ω → ℝ := fun ω ↦ (X ω - Y ω) / 2
  have hU := hasFiniteUpperSqMoment_half_add hX hY
  have hV := hasFiniteUpperSqMoment_half_sub hX hY
  have hIccU_ne : (Set.Icc aU bU).Nonempty := (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU).mono hsubU
  have hIccV_ne : (Set.Icc aV bV).Nonempty := (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV).mono hsubV
  have hMU_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU
  have hMV_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV
  have hslice : ∀ (sV : Set ℝ) (hsV : sV.Nonempty) (α : ℝ),
      sSup ((fun β : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        sV) =
      -sInf ((fun β : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2)) '' sV) := by
    intro sV hsV α
    rw [Set.image_congr fun β _ ↦ lowerExp_sq_sub_sq_eq_neg_upperExp h𝓟_ne h𝓟_prob hU hV α β]
    exact sSup_neg_image_eq_aux hsV (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU sV α)
  rw [Set.image_congr fun α _ ↦ hslice (Set.Icc aV bV) hIccV_ne α,
    Set.image_congr fun α _ ↦ hslice (meanUncertainty 𝓟 V) hMV_ne α,
    sInf_neg_image_eq_aux hIccU_ne
      (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU _ _ hIccV_ne),
    sInf_neg_image_eq_aux hMU_ne
      (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU _ _ hMV_ne),
    sSup_sInf_upperExp_sq_sub_sq_eq h𝓟_ne h𝓟_prob hV hU hsubV hsubU]

end PolarizationDomainRestriction

/-! ### 2. Lemma 3.14 and Proposition 3.12: Sion minimax polarization duality and attainment -/

section SionPolarizationRepresentations
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma continuous_upperExp_sq_sub_sq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) :
    Continuous
      (fun p : ℝ × ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - p.1) ^ 2 - (V ω - p.2) ^ 2)) := by
  obtain ⟨MU, hMU⟩ := hU.bddAbove_integral h𝓟_prob
  obtain ⟨MU', hMU'⟩ := hU.bddAbove_integral_neg h𝓟_prob
  obtain ⟨MV, hMV⟩ := hV.bddAbove_integral h𝓟_prob
  obtain ⟨MV', hMV'⟩ := hV.bddAbove_integral_neg h𝓟_prob
  let CU : ℝ := max (|MU| + 1) (|MU'| + 1)
  let CV : ℝ := max (|MV| + 1) (|MV'| + 1)
  have hmb : ∀ P ∈ 𝓟, |∫ ω, U ω ∂P| ≤ CU ∧ |∫ ω, V ω ∂P| ≤ CV := by
    intro P hP; have := h𝓟_prob P hP
    have hu1 : ∫ ω, U ω ∂P ≤ MU := hMU ⟨P, hP, rfl⟩
    have hu2 : -∫ ω, U ω ∂P ≤ MU' := by
      have := hMU' ⟨P, hP, rfl⟩; dsimp only at this; rwa [integral_neg] at this
    have hv1 : ∫ ω, V ω ∂P ≤ MV := hMV ⟨P, hP, rfl⟩
    have hv2 : -∫ ω, V ω ∂P ≤ MV' := by
      have := hMV' ⟨P, hP, rfl⟩; dsimp only at this; rwa [integral_neg] at this
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h2 : |MU'| + 1 ≤ CU := le_max_right _ _
      calc -CU ≤ -(|MU'| + 1) := neg_le_neg h2
        _ ≤ -(MU' + 1) := by linarith [le_abs_self MU']
        _ ≤ ∫ ω, U ω ∂P := by linarith
    · have h1 := le_abs_self MU; have h2 : |MU| + 1 ≤ CU := le_max_left _ _
      dsimp only [CU] at h2 ⊢; linarith
    · have h2 : |MV'| + 1 ≤ CV := le_max_right _ _
      calc -CV ≤ -(|MV'| + 1) := neg_le_neg h2
        _ ≤ -(MV' + 1) := by linarith [le_abs_self MV']
        _ ≤ ∫ ω, V ω ∂P := by linarith
    · have h1 := le_abs_self MV; have h2 : |MV| + 1 ≤ CV := le_max_left _ _
      dsimp only [CV] at h2 ⊢; linarith
  refine continuous_upperExpectation_of_lip h𝓟_ne _
    (fun p ↦ bddAbove_sq_sub_sq h𝓟_prob hU hV p.1 p.2) fun p ↦
    ⟨(2 * CU + 2 * |p.1| + 1) + (2 * CV + 2 * |p.2| + 1) + 1, by positivity, fun q hq P hP ↦ ?_⟩
  have := h𝓟_prob P hP; obtain ⟨hmU, hmV⟩ := hmb P hP
  have hq1' : |q.1 - p.1| ≤ dist q p := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  have hq2' : |q.2 - p.2| ≤ dist q p := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  rw [integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) q.1 q.2,
    integral_sq_sub_sq_eq_variance_sub_add (hU.1 P hP) (hV.1 P hP) p.1 p.2,
    show (Var[U; P] - Var[V; P] + (∫ ω, U ω ∂P - q.1) ^ 2 - (∫ ω, V ω ∂P - q.2) ^ 2) -
      (Var[U; P] - Var[V; P] + (∫ ω, U ω ∂P - p.1) ^ 2 - (∫ ω, V ω ∂P - p.2) ^ 2) =
      (p.1 - q.1) * (2 * ∫ ω, U ω ∂P - q.1 - p.1) -
        (p.2 - q.2) * (2 * ∫ ω, V ω ∂P - q.2 - p.2) by ring]
  have hq1_abs : |q.1| ≤ |p.1| + 1 := by
    have := abs_sub_abs_le_abs_sub q.1 p.1; linarith
  have hq2_abs : |q.2| ≤ |p.2| + 1 := by
    have := abs_sub_abs_le_abs_sub q.2 p.2; linarith
  have h1 : |(p.1 - q.1) * (2 * ∫ ω, U ω ∂P - q.1 - p.1)| ≤
      (2 * CU + 2 * |p.1| + 1) * dist q p := by
    rw [abs_mul, abs_sub_comm, mul_comm (2 * CU + 2 * |p.1| + 1)]
    refine mul_le_mul hq1' ?_ (abs_nonneg _) (by positivity)
    calc |2 * ∫ ω, U ω ∂P - q.1 - p.1|
        ≤ |2 * ∫ ω, U ω ∂P - q.1| + |p.1| := abs_sub _ _
      _ ≤ |2 * ∫ ω, U ω ∂P| + |q.1| + |p.1| := add_le_add (abs_sub _ _) le_rfl
      _ = 2 * |∫ ω, U ω ∂P| + |q.1| + |p.1| := by rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * CU + 2 * |p.1| + 1 := by linarith
  have h2 : |(p.2 - q.2) * (2 * ∫ ω, V ω ∂P - q.2 - p.2)| ≤
      (2 * CV + 2 * |p.2| + 1) * dist q p := by
    rw [abs_mul, abs_sub_comm, mul_comm (2 * CV + 2 * |p.2| + 1)]
    refine mul_le_mul hq2' ?_ (abs_nonneg _) (by positivity)
    calc |2 * ∫ ω, V ω ∂P - q.2 - p.2|
        ≤ |2 * ∫ ω, V ω ∂P - q.2| + |p.2| := abs_sub _ _
      _ ≤ |2 * ∫ ω, V ω ∂P| + |q.2| + |p.2| := add_le_add (abs_sub _ _) le_rfl
      _ = 2 * |∫ ω, V ω ∂P| + |q.2| + |p.2| := by rw [abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * CV + 2 * |p.2| + 1 := by linarith
  calc |(p.1 - q.1) * (2 * ∫ ω, U ω ∂P - q.1 - p.1) -
        (p.2 - q.2) * (2 * ∫ ω, V ω ∂P - q.2 - p.2)|
      ≤ |(p.1 - q.1) * (2 * ∫ ω, U ω ∂P - q.1 - p.1)| +
        |(p.2 - q.2) * (2 * ∫ ω, V ω ∂P - q.2 - p.2)| := abs_sub _ _
    _ ≤ (2 * CU + 2 * |p.1| + 1) * dist q p +
        (2 * CV + 2 * |p.2| + 1) * dist q p := add_le_add h1 h2
    _ ≤ ((2 * CU + 2 * |p.1| + 1) + (2 * CV + 2 * |p.2| + 1) + 1) * dist q p := by
        nlinarith [dist_nonneg (x := q) (y := p)]

private lemma sSup_sInf_upperExp_sq_sub_sq_eq_sSup_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) :
    sSup ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 U)) '' meanUncertainty 𝓟 V) =
    sSup ((fun Q : Measure Ω ↦ Var[U; Q] - Var[V; Q]) '' credalConvexHull 𝓟) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_U := hU.mem_credalConvexHull; have hco_V := hV.mem_credalConvexHull
  let S : Set (ℝ × ℝ × ℝ × ℝ) :=
    (fun Q : Measure Ω ↦ (∫ ω, U ω ∂Q, ∫ ω, U ω ^ 2 ∂Q, ∫ ω, V ω ∂Q, ∫ ω, V ω ^ 2 ∂Q)) ''
      credalConvexHull 𝓟
  let MU : Set ℝ := meanUncertainty 𝓟 U
  let MV : Set ℝ := meanUncertainty 𝓟 V
  let L : ℝ → (ℝ × ℝ × ℝ × ℝ) → ℝ → ℝ := fun β p α ↦
    -((α ^ 2 - 2 * α * p.1 + p.2.1) - (β ^ 2 - 2 * β * p.2.2.1 + p.2.2.2))
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂,
      convexComb_mem_credalConvexHull hQ₁ hQ₂ ha hb hab, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · exact integral_binary_comb_aux ha hb (hco_U.integrable hco_prob hQ₁)
        (hco_U.integrable hco_prob hQ₂)
    · exact integral_binary_comb_aux ha hb (hco_U.1 Q₁ hQ₁).integrable_sq
        (hco_U.1 Q₂ hQ₂).integrable_sq
    · exact integral_binary_comb_aux ha hb (hco_V.integrable hco_prob hQ₁)
        (hco_V.integrable hco_prob hQ₂)
    · exact integral_binary_comb_aux ha hb (hco_V.1 Q₁ hQ₁).integrable_sq
        (hco_V.1 Q₂ hQ₂).integrable_sq
  have hL_eval : ∀ (β : ℝ) {Q : Measure Ω}, Q ∈ credalConvexHull 𝓟 → ∀ α : ℝ,
      L β (∫ ω, U ω ∂Q, ∫ ω, U ω ^ 2 ∂Q, ∫ ω, V ω ∂Q, ∫ ω, V ω ^ 2 ∂Q) α =
        -∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q := by
    intro β Q hQ α; have := hco_prob Q hQ
    rw [integral_sq_sub_sq_eq_variance_sub_add (hco_U.1 Q hQ) (hco_V.1 Q hQ) α β,
      variance_eq_sub (hco_U.1 Q hQ), variance_eq_sub (hco_V.1 Q hQ)]
    dsimp only [L]; simp only [Pi.pow_apply]; ring
  obtain ⟨BU, hBU⟩ := hco_U.2
  have hvar_bdd : BddAbove ((fun Q : Measure Ω ↦ Var[U; Q] - Var[V; Q]) '' credalConvexHull 𝓟) := by
    refine ⟨BU, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only; have := hco_prob Q hQ
    have h1 := (variance_le_expectation_sq (hco_U.1 Q hQ).aestronglyMeasurable).trans
      (hBU ⟨Q, hQ, rfl⟩)
    linarith [variance_nonneg V Q]
  obtain ⟨Bvar, hBvar⟩ := hvar_bdd
  have hbdd_Q_slice : ∀ (Q : Measure Ω) (β : ℝ), Q ∈ credalConvexHull 𝓟 →
      BddBelow ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) '' MU) := by
    intro Q β hQ; have := hco_prob Q hQ
    refine ⟨Var[U; Q] - Var[V; Q] - (∫ ω, V ω ∂Q - β) ^ 2, ?_⟩
    rintro _ ⟨α, _, rfl⟩; dsimp only
    rw [integral_sq_sub_sq_eq_variance_sub_add (hco_U.1 Q hQ) (hco_V.1 Q hQ) α β]
    linarith [sq_nonneg (∫ ω, U ω ∂Q - α)]
  have hbdd_Q_sup : ∀ β : ℝ, BddAbove ((fun Q : Measure Ω ↦
      sInf ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) '' MU)) ''
      credalConvexHull 𝓟) := by
    intro β; refine ⟨Bvar, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only; have := hco_prob Q hQ
    refine (csInf_le (hbdd_Q_slice Q β hQ) ⟨∫ ω, U ω ∂Q,
      integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hU hQ, rfl⟩).trans ?_
    dsimp only; rw [integral_sq_sub_sq_eq_variance_sub_add (hco_U.1 Q hQ) (hco_V.1 Q hQ)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [sq_nonneg (∫ ω, V ω ∂Q - β), hBvar ⟨Q, hQ, rfl⟩]
  have hslice_β : ∀ β : ℝ,
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' MU) =
        sSup ((fun Q : Measure Ω ↦
          sInf ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) '' MU)) ''
          credalConvexHull 𝓟) := by
    intro β
    have hbdd_below : ∀ α ∈ MU, BddBelow ((fun p ↦ L β p α) '' S) := fun α _ ↦ by
      obtain ⟨B, hB⟩ := bddAbove_sq_sub_sq hco_prob hco_U hco_V α β
      refine ⟨-B, ?_⟩; rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; dsimp only
      rw [hL_eval β hQ α]; exact neg_le_neg (hB ⟨Q, hQ, rfl⟩)
    have hconv : ∀ α ∈ MU, ConvexOn ℝ S (fun p : ℝ × ℝ × ℝ × ℝ ↦ L β p α) := fun α _ ↦
      ⟨hS_conv, fun p₁ _ p₂ _ a b _ _ hab ↦ by
        dsimp only [L]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul]; rw [show b = 1 - a by linarith]; exact le_of_eq (by ring)⟩
    have hconc : ∀ p ∈ S, ConcaveOn ℝ MU (fun α : ℝ ↦ L β p α) := fun p _ ↦
      ⟨convex_meanUncertainty 𝓟 U, fun α₁ _ α₂ _ a b ha _ hab ↦ by
        dsimp only [L]; have hb_eq : b = 1 - a := by linarith
        have hsq : 0 ≤ a * (1 - a) * (α₁ - α₂) ^ 2 :=
          mul_nonneg (mul_nonneg ha (by linarith)) (sq_nonneg _)
        have hid : a * -((α₁ ^ 2 - 2 * α₁ * p.1 + p.2.1) - (β ^ 2 - 2 * β * p.2.2.1 + p.2.2.2)) +
            (1 - a) * -((α₂ ^ 2 - 2 * α₂ * p.1 + p.2.1) - (β ^ 2 - 2 * β * p.2.2.1 + p.2.2.2)) +
            a * (1 - a) * (α₁ - α₂) ^ 2 =
            -(((a * α₁ + (1 - a) * α₂) ^ 2 - 2 * (a * α₁ + (1 - a) * α₂) * p.1 + p.2.1) -
              (β ^ 2 - 2 * β * p.2.2.1 + p.2.2.2)) := by ring
        simp only [smul_eq_mul]; rw [hb_eq]; linarith⟩
    have hSion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (hco_ne.image _)
      (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU) (isCompact_meanUncertainty 𝓟 U) hbdd_below
      (fun α _ ↦ (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ × ℝ ↦ L β p α).continuousOn) hconv
      (fun p _ ↦ (by fun_prop : Continuous fun α : ℝ ↦ L β p α).continuousOn) hconc
    have hmaximin : GameTheory.maximinValue S MU (L β) =
        -sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' MU) := by
      rw [GameTheory.maximinValue_def]
      have himg : (fun α ↦ sInf ((fun p ↦ L β p α) '' S)) '' MU =
          (fun α ↦ -upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) '' MU := by
        refine Set.image_congr fun α _ ↦ ?_
        have himg_S : (fun p ↦ L β p α) '' S =
            (fun Q : Measure Ω ↦ -∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) ''
              credalConvexHull 𝓟 := by
          simp only [S, Set.image_image]; exact Set.image_congr fun _ hQ ↦ hL_eval β hQ α
        have hint : ∀ P ∈ 𝓟, Integrable (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2) P := fun P hP ↦
          ((hU.sub_const h𝓟_prob α).1 P hP).integrable_sq.sub
            ((hV.sub_const h𝓟_prob β).1 P hP).integrable_sq
        rw [himg_S, sInf_neg_image_eq_aux hco_ne (bddAbove_sq_sub_sq hco_prob hco_U hco_V α β),
          ← upperExpectation_apply,
          upperExpectation_credalConvexHull_eq h𝓟_ne hint (bddAbove_sq_sub_sq h𝓟_prob hU hV α β)]
      rw [himg, sSup_neg_image_eq_aux (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU)
        (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV MU β)]
    have hminimax : GameTheory.minimaxValue S MU (L β) =
        -sSup ((fun Q : Measure Ω ↦
          sInf ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) '' MU)) ''
          credalConvexHull 𝓟) := by
      rw [GameTheory.minimaxValue_def]
      have himg : (fun p ↦ sSup ((fun α ↦ L β p α) '' MU)) '' S =
          (fun Q : Measure Ω ↦
            -sInf ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) '' MU)) ''
              credalConvexHull 𝓟 := by
        simp only [S, Set.image_image]; refine Set.image_congr fun Q hQ ↦ ?_
        have h_eq : (fun α ↦ L β (∫ ω, U ω ∂Q, ∫ ω, U ω ^ 2 ∂Q, ∫ ω, V ω ∂Q, ∫ ω, V ω ^ 2 ∂Q) α) ''
            MU = (fun α : ℝ ↦ -∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂Q) '' MU :=
          Set.image_congr fun α _ ↦ hL_eval β hQ α
        rw [h_eq, sSup_neg_image_eq_aux (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU)
          (hbdd_Q_slice Q β hQ)]
      rw [himg, sInf_neg_image_eq_aux hco_ne (hbdd_Q_sup β)]
    exact neg_inj.mp (hmaximin.symm.trans (hSion.trans hminimax))
  rw [Set.image_congr fun β _ ↦ hslice_β β]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV).image _) fun _ ⟨β, _, h⟩ ↦ h ▸ ?_
    refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h'⟩ ↦ h' ▸ ?_
    dsimp only; have := hco_prob Q hQ
    refine (csInf_le (hbdd_Q_slice Q β hQ) ⟨∫ ω, U ω ∂Q,
      integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hU hQ, rfl⟩).trans ?_
    dsimp only; rw [integral_sq_sub_sq_eq_variance_sub_add (hco_U.1 Q hQ) (hco_V.1 Q hQ)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [sq_nonneg (∫ ω, V ω ∂Q - β), le_csSup ⟨Bvar, hBvar⟩ ⟨Q, hQ, rfl⟩]
  · refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
    dsimp only; have := hco_prob Q hQ
    have houter_bdd : BddAbove ((fun β : ℝ ↦ sSup ((fun R : Measure Ω ↦
        sInf ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - β) ^ 2) ∂R) '' MU)) ''
        credalConvexHull 𝓟)) '' MV) := by
      refine ⟨Bvar, ?_⟩; rintro _ ⟨β, _, rfl⟩
      refine csSup_le (hco_ne.image _) fun _ ⟨R, hR, h'⟩ ↦ h' ▸ ?_
      dsimp only; have := hco_prob R hR
      refine (csInf_le (hbdd_Q_slice R β hR) ⟨∫ ω, U ω ∂R,
        integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hU hR, rfl⟩).trans ?_
      dsimp only; rw [integral_sq_sub_sq_eq_variance_sub_add (hco_U.1 R hR) (hco_V.1 R hR)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith [sq_nonneg (∫ ω, V ω ∂R - β), hBvar ⟨R, hR, rfl⟩]
    have hslice_ge : Var[U; Q] - Var[V; Q] ≤
        sInf ((fun α : ℝ ↦ ∫ ω, ((U ω - α) ^ 2 - (V ω - ∫ z, V z ∂Q) ^ 2) ∂Q) '' MU) := by
      refine le_csInf ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU).image _) fun _ ⟨α, _, h'⟩ ↦
        h' ▸ ?_
      dsimp only; rw [integral_sq_sub_sq_eq_variance_sub_add (hco_U.1 Q hQ) (hco_V.1 Q hQ)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
      linarith [sq_nonneg (∫ ω, U ω ∂Q - α)]
    exact (hslice_ge.trans (le_csSup (hbdd_Q_sup (∫ z, V z ∂Q)) ⟨Q, hQ, rfl⟩)).trans
      (le_csSup houter_bdd ⟨∫ z, V z ∂Q,
        integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hV hQ, rfl⟩)

private lemma exists_saddle_upperExp_sq_sub_sq {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {U V : Ω → ℝ}
    (hU : HasFiniteUpperSqMoment 𝓟 U) (hV : HasFiniteUpperSqMoment 𝓟 V) :
    ∃ αStar ∈ meanUncertainty 𝓟 U, ∃ βStar ∈ meanUncertainty 𝓟 V,
      sSup ((fun β : ℝ ↦
        sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
          meanUncertainty 𝓟 U)) '' meanUncertainty 𝓟 V) =
      upperExpectation 𝓟 (fun ω ↦ (U ω - αStar) ^ 2 - (V ω - βStar) ^ 2) := by
  have hMU_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU
  have hMV_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV
  have hcont := continuous_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV
  have hslice_cont : Continuous (fun β : ℝ ↦
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 U)) :=
    continuous_sInf_compact hMU_ne (isCompact_meanUncertainty 𝓟 U) hcont
      (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hU hV (meanUncertainty 𝓟 U))
  obtain ⟨βStar, hβStar, hmax⟩ :=
    (isCompact_meanUncertainty 𝓟 V).exists_isMaxOn hMV_ne hslice_cont.continuousOn
  obtain ⟨αStar, hαStar, hmin⟩ := (isCompact_meanUncertainty 𝓟 U).exists_isMinOn hMU_ne
    (hcont.comp (by fun_prop : Continuous fun α : ℝ ↦ (α, βStar))).continuousOn
  have hgreat : IsGreatest ((fun β : ℝ ↦
      sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 U)) '' meanUncertainty 𝓟 V)
      (sInf ((fun α : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - βStar) ^ 2)) ''
        meanUncertainty 𝓟 U)) :=
    ⟨⟨βStar, hβStar, rfl⟩, fun _ ⟨β, hβ, h⟩ ↦ h ▸ hmax hβ⟩
  have hleast : IsLeast ((fun α : ℝ ↦
      upperExpectation 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - βStar) ^ 2)) '' meanUncertainty 𝓟 U)
      (upperExpectation 𝓟 (fun ω ↦ (U ω - αStar) ^ 2 - (V ω - βStar) ^ 2)) :=
    ⟨⟨αStar, hαStar, rfl⟩, fun _ ⟨α, hα, h⟩ ↦ h ▸ hmin hα⟩
  exact ⟨αStar, hαStar, βStar, hβStar, hgreat.csSup_eq.trans hleast.csInf_eq⟩

/-- Polarization maximin representation of upper covariance over `meanUncertainty`
(Lemma 3.14 (i) and Proposition 3.12, `\label{pro1}`). -/
theorem upperCovariance_eq_sSup_sInf_meanUncertainty_half_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y =
      sSup ((fun β : ℝ ↦
        sInf ((fun α : ℝ ↦
          upperExpectation 𝓟 (fun ω ↦
            ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
          meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2))) ''
        meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2)) := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    sSup_sInf_upperExp_sq_sub_sq_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob
      (hasFiniteUpperSqMoment_half_add hX hY) (hasFiniteUpperSqMoment_half_sub hX hY)]
  congr 1; refine Set.image_congr fun Q hQ ↦ ?_; have := hco_prob Q hQ
  exact (variance_half_add_sub_half_sub (hX.mem_credalConvexHull.1 Q hQ)
    (hY.mem_credalConvexHull.1 Q hQ)).symm

/-- Existence of a polarization saddle point `(α*, β*) ∈ M_U × M_V` attaining `upperCovariance`
(Lemma 3.14 (i)). -/
theorem exists_saddle_upperCovariance_half_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    ∃ αStar ∈ meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2),
      ∃ βStar ∈ meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2),
        upperCovariance 𝓟 X Y =
          upperExpectation 𝓟 (fun ω ↦
            ((X ω + Y ω) / 2 - αStar) ^ 2 - ((X ω - Y ω) / 2 - βStar) ^ 2) := by
  rw [upperCovariance_eq_sSup_sInf_meanUncertainty_half_sub h𝓟_ne h𝓟_prob hX hY]
  exact exists_saddle_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob
    (hasFiniteUpperSqMoment_half_add hX hY) (hasFiniteUpperSqMoment_half_sub hX hY)

/-- Polarization minimax representation of lower covariance over `meanUncertainty`
(Lemma 3.14 (ii) and Proposition 3.12, `\label{pro1}`). -/
theorem lowerCovariance_eq_sInf_sSup_meanUncertainty_half_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y =
      sInf ((fun α : ℝ ↦
        sSup ((fun β : ℝ ↦
          lowerExpectationMeasure 𝓟 (fun ω ↦
            ((X ω + Y ω) / 2 - α) ^ 2 - ((X ω - Y ω) / 2 - β) ^ 2)) ''
          meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2))) ''
        meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2)) := by
  set U : Ω → ℝ := fun ω ↦ (X ω + Y ω) / 2
  set V : Ω → ℝ := fun ω ↦ (X ω - Y ω) / 2
  have hU := hasFiniteUpperSqMoment_half_add hX hY
  have hV := hasFiniteUpperSqMoment_half_sub hX hY
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hMU_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hU
  have hMV_ne := nonempty_meanUncertainty h𝓟_ne h𝓟_prob hV
  have hslice : ∀ α : ℝ,
      sSup ((fun β : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (U ω - α) ^ 2 - (V ω - β) ^ 2)) ''
        meanUncertainty 𝓟 V) =
      -sInf ((fun β : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (V ω - β) ^ 2 - (U ω - α) ^ 2)) ''
        meanUncertainty 𝓟 V) := by
    intro α
    rw [Set.image_congr fun β _ ↦ lowerExp_sq_sub_sq_eq_neg_upperExp h𝓟_ne h𝓟_prob hU hV α β]
    exact sSup_neg_image_eq_aux hMV_ne
      (bddBelow_slice_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU _ α)
  rw [Set.image_congr fun α _ ↦ hslice α,
    sInf_neg_image_eq_aux hMU_ne
      (bddAbove_outer_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU _ _ hMV_ne),
    sSup_sInf_upperExp_sq_sub_sq_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hV hU,
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  have himg : (fun Q : Measure Ω ↦ Var[V; Q] - Var[U; Q]) '' credalConvexHull 𝓟 =
      (fun Q : Measure Ω ↦ -cov[X, Y; Q]) '' credalConvexHull 𝓟 := by
    refine Set.image_congr fun Q hQ ↦ ?_; have := hco_prob Q hQ
    linarith [variance_half_add_sub_half_sub
      (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ)]
  rw [himg, sSup_neg_image_eq_aux hco_ne (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY),
    neg_neg]

/-- Existence of a polarization saddle point `(α*, β*) ∈ M_U × M_V` attaining `lowerCovariance`
(Lemma 3.14 (ii)). -/
theorem exists_saddle_lowerCovariance_half_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    ∃ αStar ∈ meanUncertainty 𝓟 (fun ω ↦ (X ω + Y ω) / 2),
      ∃ βStar ∈ meanUncertainty 𝓟 (fun ω ↦ (X ω - Y ω) / 2),
        lowerCovariance 𝓟 X Y =
          lowerExpectationMeasure 𝓟 (fun ω ↦
            ((X ω + Y ω) / 2 - αStar) ^ 2 - ((X ω - Y ω) / 2 - βStar) ^ 2) := by
  set U : Ω → ℝ := fun ω ↦ (X ω + Y ω) / 2
  set V : Ω → ℝ := fun ω ↦ (X ω - Y ω) / 2
  have hU := hasFiniteUpperSqMoment_half_add hX hY
  have hV := hasFiniteUpperSqMoment_half_sub hX hY
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  obtain ⟨βStar, hβStar, αStar, hαStar, hval⟩ :=
    exists_saddle_upperExp_sq_sub_sq h𝓟_ne h𝓟_prob hV hU
  refine ⟨αStar, hαStar, βStar, hβStar, ?_⟩
  rw [lowerExp_sq_sub_sq_eq_neg_upperExp h𝓟_ne h𝓟_prob hU hV αStar βStar, ← hval,
    sSup_sInf_upperExp_sq_sub_sq_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hV hU,
    lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  have himg : (fun Q : Measure Ω ↦ Var[V; Q] - Var[U; Q]) '' credalConvexHull 𝓟 =
      (fun Q : Measure Ω ↦ -cov[X, Y; Q]) '' credalConvexHull 𝓟 := by
    refine Set.image_congr fun Q hQ ↦ ?_; have := hco_prob Q hQ
    linarith [variance_half_add_sub_half_sub
      (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ)]
  rw [himg, sSup_neg_image_eq_aux hco_ne (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY),
    neg_neg]

/-- Upper self-covariance coincides with upper variance (`\label{pro1}`, Proposition 3.12). -/
theorem upperCovariance_self_eq_upperVariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) :
    upperCovariance 𝓟 X X = upperVariance 𝓟 X := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hX,
    upperVariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX]
  congr 1; refine Set.image_congr fun Q hQ ↦ ?_; have := hco_prob Q hQ
  exact covariance_self (hX.mem_credalConvexHull.1 Q hQ).aemeasurable

/-- Lower self-covariance coincides with lower variance (`\label{pro1}`, Proposition 3.12). -/
theorem lowerCovariance_self_eq_lowerVariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) :
    lowerCovariance 𝓟 X X = lowerVariance 𝓟 X := by
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hX,
    lowerVariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX]
  congr 1; refine Set.image_congr fun Q hQ ↦ ?_; have := hco_prob Q hQ
  exact covariance_self (hX.mem_credalConvexHull.1 Q hQ).aemeasurable

end SionPolarizationRepresentations

end Papers.arxiv_2402_17462
