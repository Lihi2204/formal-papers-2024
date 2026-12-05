module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Büşra Demirkol, Oğuz Kucur, "Performance of
   User-Assisted Nonlinear Energy Harvesting NOMA Network with Alamouti/MRC", arXiv:2410.21020
   (v1), https://arxiv.org/abs/2410.21020v1. Original preprint copyright (c) 2024 IEEE,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21020.Thresholds

/-!
# Exact Outage Probabilities Without Direct Link

Formalizes Section III.A.1 (`OP Analysis`, Eqs. (3)–(5), lines 137–166) of Demirkol and Kucur
(`arXiv:2410.21020v1`):
* Exact outage probability `outageProbU2Exact` (`P_2`, line 138) of the near relay user `U₂`,
  its derivation `outageProbU2_eq_exact` over Nakagami-`m` fading channels, and strict positivity
  `outageProbU2Exact_pos`;
* Exact outage probability `outageProbU1NoDLExact` (`P_1 = Υ₁ + Υ₂ + Υ₃ + Υ₄`, Eqs. (3)–(5),
  lines 139–166) of the far user `U₁` without a direct BS–`U₁` link, its probability identity
  `outageProbU1NoDL_eq_exact`, and the repaired closed-form upper-incomplete-Gamma series
  expansion `upsilon3Series` (`upsilon3Integral_eq_series`, `outageProbU1NoDL_eq_series`).

## Main declarations

* `outageProbU2Exact`, `outageProbU2_eq_exact`, `outageProbU2Exact_pos`
* `upsilon1`, `upsilon2`, `upsilon3Integral`, `upsilon3Series`, `upsilon4`,
  `outageProbU1NoDLExact`, `outageProbU1NoDL_eq_exact`, `upsilon3Integral_eq_series`,
  `outageProbU1NoDL_eq_series`, `outageProbU1NoDLExact_pos`

## Source correspondence

* `Manuscript_ArXiv.tex` (`arXiv:2410.21020v1`), Section III.A.1
  (`OP Analysis`, Eqs. (3)–(5), lines 137–166).

## Formalization Notes

* Line 138 omits the feasibility condition `a₂ > 2 φ₁ γ_{th_2}` needed for `τ₂ > 0` and
  `γ_{2,2} > γ_{th_2}` in `P_{in} ≤ P_{th}`.
* Eq. (5) (`\label{Equation12}`, line 161) multiplies `F_{‖h₂‖_F²}(β₁) - F_{‖h₂‖_F²}(τ₃*)` by the
  double series instead of subtracting it; `upsilon3Series` formalizes the repaired subtraction
  identity verified in `upsilon3Integral_eq_series`.
* Line 166 uses `β₃*` without defining it; `upsilon4` uses `beta3Star = max β₁ β₂`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix Topology Interval

namespace Papers.arxiv_2410_21020

/-! ### Private Nakagami channel law and measure helpers -/

private lemma measurable_matrix_of_entries {Ω r c : Type*} [MeasurableSpace Ω]
    {h : Ω → Matrix r c ℂ} (hh : ∀ i j, Measurable fun ω ↦ h ω i j) :
    Measurable h :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ hh i j

private lemma hasLaw_frobeniusNormSq_h2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {Ω2 : ℝ} (hΩ2 : 0 < Ω2)
    {h2 : Ω → Matrix (Fin 2) (Fin 1) ℂ} (hh2 : IsNakagamiChannel P m Ω2 h2) :
    HasLaw (fun ω ↦ frobeniusNormSq (h2 ω))
      (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)) P := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlaw := hasLaw_frobeniusNormSq_of_isNakagamiChannel hm_pos hΩ2 hh2
  have hshape :
      (((Fintype.card (Fin 2) * Fintype.card (Fin 1) : ℕ) : ℝ) * (m : ℝ)) =
        ((2 * m : ℕ) : ℝ) := by
    simp [Nat.cast_mul]
  rwa [hshape] at hlaw

private lemma hasLaw_frobeniusNormSq_h0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) {Ω0 : ℝ} (hΩ0 : 0 < Ω0)
    {h0 : Ω → Matrix (Fin 1) (Fin N) ℂ} (hh0 : IsNakagamiChannel P m Ω0 h0) :
    HasLaw (fun ω ↦ frobeniusNormSq (h0 ω))
      (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0)) P := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlaw := hasLaw_frobeniusNormSq_of_isNakagamiChannel hm_pos hΩ0 hh0
  have hshape :
      (((Fintype.card (Fin 1) * Fintype.card (Fin N) : ℕ) : ℝ) * (m : ℝ)) =
        ((m * N : ℕ) : ℝ) := by
    simp [Nat.cast_mul, mul_comm]
  rwa [hshape] at hlaw

private lemma measureReal_eq_const_zero_of_hasLaw_gamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k r : ℝ} (hX : HasLaw X (gammaMeasure k r) P) (c : ℝ) :
    P.real {ω | X ω = c} = 0 := by
  rw [hX.measureReal_eq (p := fun y : ℝ ↦ y = c) (measurableSet_singleton c)]
  change (gammaMeasure k r).real ({c} : Set ℝ) = 0
  simp [measureReal_def]

private lemma measureReal_Ioo_max_zero_of_hasLaw_gamma {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hX : HasLaw X (gammaMeasure k r) P) (a b : ℝ) :
    P.real {ω | a < X ω ∧ X ω < b} = max 0 (gammaCDF k r b - gammaCDF k r a) := by
  rcases le_or_gt a b with hab | hba
  · rw [measureReal_Ioo_of_hasLaw_gammaMeasure hk hr hX hab,
      max_eq_right (sub_nonneg.mpr (gammaCDF_monotone k hr.le hab))]
  · rw [measureReal_Ioo_eq_zero_of_le hba.le,
      max_eq_left (sub_nonpos.mpr (gammaCDF_monotone k hr.le hba.le))]

/-! ### Exact Outage Probability `P_2` of `U_2` (Line 138) -/

/-- Exact outage probability `P_2` of the near relay user `U₂`:
`P_2 = F_{‖h₂‖_F²}(β₁*) - max(0, F_{‖h₂‖_F²}(β₁) - F_{‖h₂‖_F²}(τ₁*))`. -/
def outageProbU2Exact (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ) : ℝ :=
  gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) -
    max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th) -
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2))

/-- Unfolding lemma for `outageProbU2Exact`. -/
theorem outageProbU2Exact_def (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ) :
    outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 =
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) -
        max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th) -
          gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2)
            (tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2)) := by
  rfl

/-- Exact outage probability derivation `P_2 = 1 - P(γ_{2,1} > γ_{th_1}, γ_{2,2} > γ_{th_2})`
over i.i.d. Nakagami-`m` fading channels `h₂ : Ω → Matrix (Fin 2) (Fin 1) ℂ`. -/
theorem outageProbU2_eq_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m)
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ}
    (hΩ2 : 0 < Ω2) (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1) (hγ2 : 0 < γth2)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) (ha2_th : 2 * phi1 η ρ ϖ σSI2 * γth2 < a2)
    {h2 : Ω → Matrix (Fin 2) (Fin 1) ℂ} (hh2 : IsNakagamiChannel P m Ω2 h2) :
    P.real {ω | ¬ (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
        γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)))} =
      outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have ht1_pos : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
    tau1_pos hρ1 hσ2 hPS hγ1 ha
  let X2 : Ω → ℝ := fun ω ↦ frobeniusNormSq (h2 ω)
  have hX2_meas : Measurable X2 :=
    measurable_frobeniusNormSq.comp
      (measurable_matrix_of_entries ((isNakagamiChannel_def P m Ω2 h2).mp hh2).1)
  have hX2_law : HasLaw X2 (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)) P :=
    hasLaw_frobeniusNormSq_h2 hm hΩ2 hh2
  let S : Set Ω := {ω | γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) ∧
    γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω)}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const ((measurable_sinr21 _ _ _ _ _ _ _ _ _).comp hX2_meas)).inter
      (measurableSet_lt measurable_const ((measurable_sinr22 _ _ _ _ _ _ _ _).comp hX2_meas))
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let t1s := tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2
  let b1s := beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2
  let S1 : Set Ω := S ∩ {ω | X2 ω ≤ b1}
  let S2 : Set Ω := S ∩ {ω | b1 < X2 ω}
  have hS2m : MeasurableSet S2 :=
    hSm.inter (measurableSet_lt measurable_const hX2_meas)
  have hdisj : Disjoint S1 S2 :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show X2 ω ≤ b1 from h1.2) (show b1 < X2 ω from h2.2)
  have hunion : S1 ∪ S2 = S := by
    ext ω
    simp only [S1, S2, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (X2 ω) b1).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩
  let I : Set Ω := {ω | t1s < X2 ω ∧ X2 ω < b1}
  have hI_sub : I ⊆ S1 := by
    intro ω hω
    have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
    have ht1s_lt : max 0 (max (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1)
        (tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2)) < X2 ω := by
      simpa only [t1s, tau1Star_def] using hω.1
    have ht1 : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < X2 ω :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right 0 _)) ht1s_lt
    have ht2 : tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 < X2 ω :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right 0 _)) ht1s_lt
    exact ⟨⟨(sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0
        hω.2.le).mpr ht1,
      (sinr22_gt_iff_of_le_beta1 hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha2_th hx0 hω.2.le).mpr ht2⟩,
      hω.2.le⟩
  have hS1_sub : S1 ⊆ I ∪ {ω | X2 ω = b1} := by
    intro ω hω
    have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
    have ht1 : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < X2 ω :=
      (sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0 hω.2).mp hω.1.1
    have ht2 : tau2 a2 ρ η ϖ σSI2 σ2 P_S γth2 < X2 ω :=
      (sinr22_gt_iff_of_le_beta1 hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha2_th hx0 hω.2).mp hω.1.2
    have ht1s : t1s < X2 ω := by
      rw [show t1s = tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 from rfl, tau1Star_def]
      exact max_lt ((tau2_pos hρ1 hσ2 hPS hγ2 ha2_th).trans ht2) (max_lt ht1 ht2)
    rcases lt_or_eq_of_le (show X2 ω ≤ b1 from hω.2) with hlt | heq
    · exact Or.inl ⟨ht1s, hlt⟩
    · exact Or.inr heq
  have hS1_eq : P.real S1 = P.real I := by
    refine le_antisymm ?_ (measureReal_mono hI_sub)
    calc P.real S1 ≤ P.real (I ∪ {ω | X2 ω = b1}) := measureReal_mono hS1_sub
      _ ≤ P.real I + P.real {ω | X2 ω = b1} := measureReal_union_le I _
      _ = P.real I := by rw [measureReal_eq_const_zero_of_hasLaw_gamma hX2_law b1, add_zero]
  have hI_val : P.real I = max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1 -
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) t1s) :=
    measureReal_Ioo_max_zero_of_hasLaw_gamma hk2 hr2 hX2_law t1s b1
  have hS2_eq : S2 = {ω | b1s < X2 ω} := by
    ext ω
    simp only [S2, S, b1s, beta1Star_def, mem_inter_iff, mem_ofPred_eq, max_lt_iff]
    constructor
    · rintro ⟨⟨h1, h2'⟩, hb1⟩
      have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      exact ⟨hb1,
        (sinr21_gt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx0 hb1).mp h1,
        (sinr22_gt_iff_of_gt_beta1 ha2 hη.le hρ1 hϖ hSI hσ2 hPS hPth.le hb1).mp h2'⟩
    · rintro ⟨hb1, hb2, hb3⟩
      have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      exact ⟨⟨(sinr21_gt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx0 hb1).mpr
          hb2,
        (sinr22_gt_iff_of_gt_beta1 ha2 hη.le hρ1 hϖ hSI hσ2 hPS hPth.le hb1).mpr hb3⟩, hb1⟩
  have hS2_val : P.real S2 = 1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1s := by
    rw [hS2_eq]
    exact measureReal_gt_of_hasLaw_gammaMeasure hk2 hr2 hX2_law b1s
  have hcompl : {ω | ¬ (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
      γth2 < sinr22 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)))} = Sᶜ := rfl
  rw [hcompl, measureReal_compl hSm, probReal_univ, ← hunion,
    measureReal_union hdisj hS2m, hS1_eq, hI_val, hS2_val, outageProbU2Exact_def]
  ring

/-- Non-vacuity and positivity: `0 < outageProbU2Exact` under feasible system parameters. -/
theorem outageProbU2Exact_pos {m : ℕ} (hm : 1 ≤ m)
    {Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 : ℝ}
    (hΩ2 : 0 < Ω2) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    0 < outageProbU2Exact m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hb1 : 0 < beta1 η ρ ϖ σSI2 P_S P_th := beta1_pos hρ hPS hPth hloop
  have ht1 : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := tau1_pos hρ1 hσ2 hPS hγ1 ha
  have ht1s : 0 < tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2 := by
    rw [tau1Star_def]
    exact lt_of_lt_of_le ht1 ((le_max_left _ _).trans (le_max_right 0 _))
  have hb1_le : beta1 η ρ ϖ σSI2 P_S P_th ≤ beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2 := by
    rw [beta1Star_def]
    exact le_max_left _ _
  have hmono : gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th) ≤
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) :=
    gammaCDF_monotone _ hr2.le hb1_le
  have hpos_t1s : 0 < gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2)
      (tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2) := by
    rw [gammaCDF_def]
    exact TauCeti.regularizedGamma_pos hk2 (mul_pos hr2 ht1s)
  have hpos_b1s : 0 < gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2)
      (beta1Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 γth2) := by
    rw [gammaCDF_def]
    exact TauCeti.regularizedGamma_pos hk2 (mul_pos hr2 (hb1.trans_le hb1_le))
  rw [outageProbU2Exact_def]
  rcases le_or_gt (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th) -
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (tau1Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 γth2)) 0
    with hle | hgt
  · rw [max_eq_left hle, sub_zero]
    exact hpos_b1s
  · rw [max_eq_right hgt.le]
    linarith

/-! ### Exact Outage Probability `P_1` Without Direct Link (Eqs. (3)–(5), Lines 139–166) -/

/-- Outage component `Υ₁ = P(P_in ≤ P_th, γ_{2,1} < γ_{th_1}) = F_{‖h₂‖_F²}(τ₂*)`. -/
def upsilon1 (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)

/-- Outage component `Υ₂ = P(P_in > P_th, γ_{2,1} < γ_{th_1}) = max(0, F(β₂) - F(β₁))`. -/
def upsilon2 (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
    gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th))

/-- Outage component `Υ₃` in integral form (Eq. (4), line 154):
`∫_{τ₃*}^{β₁} f_{‖h₂‖_F²}(x) F_{‖h₀‖_F²}(γ_{th_1} / (φ₂ P_S x)) dx` when `τ₃* < β₁`, else `0`. -/
def upsilon3Integral (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  if t3 < b1 then
    ∫ x in t3..b1, gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
      gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))
  else 0

/-- Repaired Eq. (5) closed-form upper-incomplete-Gamma series for `Υ₃`
(subtracting the double sum over `n < mN` and `p : ℕ` from `F_{‖h₂‖_F²}(β₁) - F_{‖h₂‖_F²}(τ₃*)`). -/
def upsilon3Series (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let c := m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)
  if t3 < b1 then
    (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) t3) -
      ((m / Ω2) ^ (2 * m) / Real.Gamma ((2 * m : ℕ) : ℝ)) *
        ∑ n ∈ Finset.range (m * N), ∑' p : ℕ,
          let phi := (n : ℝ) - (p : ℝ) - 2 * (m : ℝ)
          ((-1 : ℝ) ^ p / ((n.factorial : ℝ) * (p.factorial : ℝ))) *
            c ^ n * (m / Ω2) ^ p * c ^ (-phi) *
            (Real.upperIncompleteGamma phi (c / b1) -
              Real.upperIncompleteGamma phi (c / t3))
  else 0

/-- Outage component `Υ₄ = (1 - F_{‖h₂‖_F²}(β₃*)) F_{‖h₀‖_F²}(γ_{th_1} σ² / (η P_th))`. -/
def upsilon4 (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  (1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
    gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th))

/-- Exact outage probability `P_1 = Υ₁ + Υ₂ + Υ₃ + Υ₄` of the far user `U₁` without direct link
(Eq. (3), line 144). -/
def outageProbU1NoDLExact (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) : ℝ :=
  upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
    upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1

/-- Unfolding lemma for `upsilon1`. -/
theorem upsilon1_def (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) := by
  rfl

/-- Unfolding lemma for `upsilon2`. -/
theorem upsilon2_def (m : ℕ) (Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      max 0 (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1) -
        gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta1 η ρ ϖ σSI2 P_S P_th)) := by
  rfl

/-- Unfolding lemma for `upsilon3Integral`. -/
theorem upsilon3Integral_def (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
      let b1 := beta1 η ρ ϖ σSI2 P_S P_th
      if t3 < b1 then
        ∫ x in t3..b1, gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x))
      else 0 := by
  rfl

/-- Unfolding lemma for `upsilon3Series`. -/
theorem upsilon3Series_def (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    upsilon3Series m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
      let b1 := beta1 η ρ ϖ σSI2 P_S P_th
      let c := m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)
      if t3 < b1 then
        (gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) b1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) t3) -
          ((m / Ω2) ^ (2 * m) / Real.Gamma ((2 * m : ℕ) : ℝ)) *
            ∑ n ∈ Finset.range (m * N), ∑' p : ℕ,
              let phi := (n : ℝ) - (p : ℝ) - 2 * (m : ℝ)
              ((-1 : ℝ) ^ p / ((n.factorial : ℝ) * (p.factorial : ℝ))) *
                c ^ n * (m / Ω2) ^ p * c ^ (-phi) *
                (Real.upperIncompleteGamma phi (c / b1) -
                  Real.upperIncompleteGamma phi (c / t3))
      else 0 := by
  rfl

/-- Unfolding lemma for `upsilon4`. -/
theorem upsilon4_def (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      (1 - gammaCDF ((2 * m : ℕ) : ℝ) (m / Ω2) (beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1)) *
        gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 * σ2 / (η * P_th)) := by
  rfl

/-- Unfolding lemma for `outageProbU1NoDLExact`. -/
theorem outageProbU1NoDLExact_def (m N : ℕ) (Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ) :
    outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  rfl

/-- Exact outage probability identity for `U₁` without direct link (Eqs. (3)–(4), lines
140–156): `P(γ_{2,1} < γ_{th_1} ∨ (γ_{2,1} > γ_{th_1} ∧ γ_{1,2} < γ_{th_1})) = P_1`. -/
theorem outageProbU1NoDL_eq_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ0 : 0 < Ω0) (ha2 : 0 < a2) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hϖ : 0 ≤ ϖ) (hSI : 0 ≤ σSI2) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    {h2 : Ω → Matrix (Fin 2) (Fin 1) ℂ} {h0 : Ω → Matrix (Fin 1) (Fin N) ℂ}
    (hh2 : IsNakagamiChannel P m Ω2 h2) (hh0 : IsNakagamiChannel P m Ω0 h0)
    (hind : IndepFun h2 h0 P) :
    P.real {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) < γth1 ∨
        (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
          sinr12 η ρ ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω))
            (frobeniusNormSq (h0 ω)) < γth1)} =
      outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hk0 : (0 : ℝ) < ((m * N : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hr0 : 0 < m / Ω0 := div_pos hm_pos hΩ0
  have hphi : 0 ≤ phi1 η ρ ϖ σSI2 := phi1_nonneg hη.le hρ.le hϖ hSI hloop
  have ha' : a2 * γth1 < a1 := by nlinarith
  have ht1_pos : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
    tau1_pos hρ1 hσ2 hPS hγ1 ha
  let X2 : Ω → ℝ := fun ω ↦ frobeniusNormSq (h2 ω)
  let X0 : Ω → ℝ := fun ω ↦ frobeniusNormSq (h0 ω)
  have hX2_meas : Measurable X2 :=
    measurable_frobeniusNormSq.comp
      (measurable_matrix_of_entries ((isNakagamiChannel_def P m Ω2 h2).mp hh2).1)
  have hX0_meas : Measurable X0 :=
    measurable_frobeniusNormSq.comp
      (measurable_matrix_of_entries ((isNakagamiChannel_def P m Ω0 h0).mp hh0).1)
  have hX2_law : HasLaw X2 (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)) P :=
    hasLaw_frobeniusNormSq_h2 hm hΩ2 hh2
  have hX0_law : HasLaw X0 (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0)) P :=
    hasLaw_frobeniusNormSq_h0 hm hN hΩ0 hh0
  have hX20_ind : IndepFun X2 X0 P :=
    hind.comp measurable_frobeniusNormSq measurable_frobeniusNormSq
  let A : Set Ω := {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) < γth1}
  let B : Set Ω := {ω | γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (X2 ω) ∧
    sinr12 η ρ ϖ σSI2 σ2 P_S P_th (X2 ω) (X0 ω) < γth1}
  have hAm : MeasurableSet A :=
    measurableSet_lt ((measurable_sinr21 _ _ _ _ _ _ _ _ _).comp hX2_meas) measurable_const
  have hBm : MeasurableSet B :=
    (measurableSet_lt measurable_const ((measurable_sinr21 _ _ _ _ _ _ _ _ _).comp hX2_meas)).inter
      (measurableSet_lt ((measurable_sinr12 _ _ _ _ _ _ _).comp (hX2_meas.prodMk hX0_meas))
        measurable_const)
  have hAB_disj : Disjoint A B :=
    Set.disjoint_left.mpr fun ω hA hB ↦ lt_asymm hA hB.1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let t2s := tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
  let t3s := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b3s := beta3Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
  have hgt_b1_m : MeasurableSet {ω | b1 < X2 ω} :=
    measurableSet_lt measurable_const hX2_meas
  let A1 : Set Ω := A ∩ {ω | X2 ω ≤ b1}
  let A2 : Set Ω := A ∩ {ω | b1 < X2 ω}
  have hA_union : A1 ∪ A2 = A := by
    ext ω
    simp only [A1, A2, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (X2 ω) b1).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩
  have hA_disj : Disjoint A1 A2 :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show X2 ω ≤ b1 from h1.2) (show b1 < X2 ω from h2.2)
  let I1 : Set Ω := {ω | X2 ω < t2s}
  have hI1_sub : I1 ⊆ A1 := by
    intro ω hω
    have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
    have ht2s_lt : X2 ω < min (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) b1 := by
      have hω' : X2 ω < t2s := hω
      simpa only [t2s, tau2Star_def] using hω'
    have hlt := lt_min_iff.mp ht2s_lt
    exact ⟨(sinr21_lt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0
      hlt.2.le).mpr hlt.1, hlt.2.le⟩
  have hA1_sub : A1 ⊆ I1 ∪ {ω | X2 ω = b1} := by
    intro ω hω
    have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
    have ht1 : X2 ω < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
      (sinr21_lt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0 hω.2).mp hω.1
    rcases lt_or_eq_of_le (show X2 ω ≤ b1 from hω.2) with hlt | heq
    · exact Or.inl (by
        change X2 ω < tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1
        rw [tau2Star_def]
        exact lt_min ht1 hlt)
    · exact Or.inr heq
  have hA1_val : P.real A1 = upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    have h1 : P.real A1 = P.real I1 := by
      refine le_antisymm ?_ (measureReal_mono hI1_sub)
      calc P.real A1 ≤ P.real (I1 ∪ {ω | X2 ω = b1}) := measureReal_mono hA1_sub
        _ ≤ P.real I1 + P.real {ω | X2 ω = b1} := measureReal_union_le I1 _
        _ = P.real I1 := by rw [measureReal_eq_const_zero_of_hasLaw_gamma hX2_law b1, add_zero]
    rw [h1, measureReal_lt_of_hasLaw_gammaMeasure hk2 hr2 hX2_law t2s, upsilon1_def]
  have hA2_eq : A2 = {ω | b1 < X2 ω ∧ X2 ω < beta2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1} := by
    ext ω
    simp only [A2, A, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, hb1⟩
      have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      exact ⟨hb1,
        (sinr21_lt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx0 hb1).mp h1⟩
    · rintro ⟨hb1, hb2⟩
      have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      exact ⟨(sinr21_lt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx0 hb1).mpr
        hb2, hb1⟩
  have hA2_val : P.real A2 = upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [hA2_eq, measureReal_Ioo_max_zero_of_hasLaw_gamma hk2 hr2 hX2_law b1 _, upsilon2_def]
  let B1 : Set Ω := B ∩ {ω | X2 ω ≤ b1}
  let B2 : Set Ω := B ∩ {ω | b1 < X2 ω}
  have hB_union : B1 ∪ B2 = B := by
    ext ω
    simp only [B1, B2, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun h ↦ (le_or_gt (X2 ω) b1).elim (fun hle ↦ Or.inl ⟨h, hle⟩) (fun hgt ↦ Or.inr ⟨h, hgt⟩)⟩
  have hB_disj : Disjoint B1 B2 :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge (show X2 ω ≤ b1 from h1.2) (show b1 < X2 ω from h2.2)
  let I3 : Set Ω := {ω | t3s < X2 ω ∧ X2 ω < b1 ∧
    X0 ω < γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * X2 ω)}
  have ht3_nn : 0 ≤ t3s := by
    rw [show t3s = tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 from rfl, tau3Star_def]
    exact le_max_left 0 _
  have hI3_sub : I3 ⊆ B1 := by
    intro ω hω
    have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
    have hx2pos : 0 < X2 ω := ht3_nn.trans_lt hω.1
    have ht3s_lt : max 0 (tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1) < X2 ω := by
      simpa only [t3s, tau3Star_def] using hω.1
    have ht1 : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < X2 ω :=
      lt_of_le_of_lt (le_max_right 0 _) ht3s_lt
    exact ⟨⟨(sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0
        hω.2.1.le).mpr ht1,
      (sinr12_lt_iff_of_pos_le_beta1 hη hρ hσ2 hPS hloop hx2pos hω.2.1.le).mpr hω.2.2⟩,
      hω.2.1.le⟩
  have hB1_sub : B1 ⊆ I3 ∪ {ω | X2 ω = b1} := by
    intro ω hω
    have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
    have ht1 : tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < X2 ω :=
      (sinr21_gt_iff_of_le_beta1 ha2.le hη.le hρ hρ1 hϖ hSI hσ2 hPS hloop ha hx0 hω.2).mp hω.1.1
    have hx2pos : 0 < X2 ω := ht1_pos.trans ht1
    have ht3 : t3s < X2 ω := by
      rw [show t3s = tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 from rfl, tau3Star_def]
      exact max_lt hx2pos ht1
    have hX0lt : X0 ω < γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * X2 ω) :=
      (sinr12_lt_iff_of_pos_le_beta1 hη hρ hσ2 hPS hloop hx2pos hω.2).mp hω.1.2
    rcases lt_or_eq_of_le (show X2 ω ≤ b1 from hω.2) with hlt | heq
    · exact Or.inl ⟨ht3, hlt, hX0lt⟩
    · exact Or.inr heq
  have hB1_val : P.real B1 = upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    have h1 : P.real B1 = P.real I3 := by
      refine le_antisymm ?_ (measureReal_mono hI3_sub)
      calc P.real B1 ≤ P.real (I3 ∪ {ω | X2 ω = b1}) := measureReal_mono hB1_sub
        _ ≤ P.real I3 + P.real {ω | X2 ω = b1} := measureReal_union_le I3 _
        _ = P.real I3 := by rw [measureReal_eq_const_zero_of_hasLaw_gamma hX2_law b1, add_zero]
    rw [h1, upsilon3Integral_def]
    dsimp only
    split_ifs with ht3b1
    · have hg_meas : Measurable (fun x : ℝ ↦ γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) := by
        fun_prop
      exact gammaMeasure_prod_lt_integral hk2 hr2 hk0 hr0 hX2_law hX0_law hX20_ind
        ht3_nn ht3b1.le hg_meas
    · have hempty : I3 = ∅ := by
        ext ω
        simp only [I3, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2 _
        exact ht3b1 (h1.trans h2)
      rw [hempty, measureReal_empty]
  have hB2_eq : B2 = {ω | (X2 ω, X0 ω) ∈ Set.Ioi b3s ×ˢ Set.Iio (γth1 * σ2 / (η * P_th))} := by
    ext ω
    simp only [B2, B, b3s, beta3Star_def, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Ioi,
      mem_Iio, max_lt_iff]
    constructor
    · rintro ⟨⟨h1, h2'⟩, hb1⟩
      have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      exact ⟨⟨hb1,
          (sinr21_gt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx0 hb1).mp h1⟩,
        (sinr12_lt_iff_of_gt_beta1 hη hσ2 hPth hb1).mp h2'⟩
    · rintro ⟨⟨hb1, hb2⟩, hx0lt⟩
      have hx0 : 0 ≤ X2 ω := frobeniusNormSq_nonneg (h2 ω)
      exact ⟨⟨(sinr21_gt_iff_of_gt_beta1 ha2.le hη.le hρ1 hϖ hSI hσ2 hPS hPth.le ha' hx0 hb1).mpr
          hb2,
        (sinr12_lt_iff_of_gt_beta1 hη hσ2 hPth hb1).mpr hx0lt⟩, hb1⟩
  have hB2_val : P.real B2 = upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    have _ : IsProbabilityMeasure (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)) :=
      isProbabilityMeasure_gammaMeasure hk2 hr2
    have _ : IsProbabilityMeasure (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0)) :=
      isProbabilityMeasure_gammaMeasure hk0 hr0
    have hlaw_prod :
        HasLaw (fun ω ↦ (X2 ω, X0 ω))
          ((gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)).prod
            (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0))) P :=
      (indepFun_iff_hasLaw_prodMk_prod hX2_law hX0_law).mp hX20_ind
    rw [hB2_eq, hlaw_prod.measureReal_eq
      (p := fun q : ℝ × ℝ ↦ q ∈ Set.Ioi b3s ×ˢ Set.Iio (γth1 * σ2 / (η * P_th)))
      (measurableSet_Ioi.prod measurableSet_Iio)]
    change ((gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)).prod
      (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0))).real
      (Set.Ioi b3s ×ˢ Set.Iio (γth1 * σ2 / (η * P_th))) = _
    simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    have h2_id : HasLaw (fun y : ℝ ↦ y) (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2))
        (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)) := HasLaw.id
    have h0_id : HasLaw (fun y : ℝ ↦ y) (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0))
        (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0)) := HasLaw.id
    have hgt2 := measureReal_gt_of_hasLaw_gammaMeasure hk2 hr2 h2_id b3s
    have hlt0 := measureReal_lt_of_hasLaw_gammaMeasure hk0 hr0 h0_id (γth1 * σ2 / (η * P_th))
    change (gammaMeasure ((2 * m : ℕ) : ℝ) (m / Ω2)).real (Set.Ioi b3s) = _ at hgt2
    change (gammaMeasure ((m * N : ℕ) : ℝ) (m / Ω0)).real
      (Set.Iio (γth1 * σ2 / (η * P_th))) = _ at hlt0
    simp only [measureReal_def] at hgt2 hlt0
    rw [hgt2, hlt0, upsilon4_def]
  have hset_eq :
      {ω | sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) < γth1 ∨
        (γth1 < sinr21 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω)) ∧
          sinr12 η ρ ϖ σSI2 σ2 P_S P_th (frobeniusNormSq (h2 ω))
            (frobeniusNormSq (h0 ω)) < γth1)} = A ∪ B := rfl
  rw [hset_eq, measureReal_union hAB_disj hBm, ← hA_union,
    measureReal_union hA_disj (hAm.inter hgt_b1_m), ← hB_union,
    measureReal_union hB_disj (hBm.inter hgt_b1_m), hA1_val, hA2_val, hB1_val, hB2_val,
    outageProbU1NoDLExact_def]
  ring

private lemma upsilon3_term_integral_eq {k2 : ℕ} {r2 c t3 b1 : ℝ}
    (hr2 : 0 < r2) (hc : 0 < c) (ht3 : 0 < t3) (ht3b1 : t3 < b1) (n : ℕ) :
    ∫ x in t3..b1,
        x ^ ((k2 : ℝ) - 1 - (n : ℝ)) * Real.exp (-c / x) * Real.exp (-(r2 * x)) =
      ∑' p : ℕ,
        let phi : ℝ := (n : ℝ) - (p : ℝ) - (k2 : ℝ)
        ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * r2 ^ p * c ^ (-phi) *
          (Real.upperIncompleteGamma phi (c / b1) -
            Real.upperIncompleteGamma phi (c / t3)) := by
  let base : ℝ → ℝ := fun x ↦ x ^ ((k2 : ℝ) - 1 - (n : ℝ)) * Real.exp (-c / x)
  let F : ℕ → ℝ → ℝ := fun p x ↦
    ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * (r2 ^ p * (x ^ (p : ℝ) * base x))
  have hbase_cont : ContinuousOn base (Icc t3 b1) := by
    intro x hx
    have hxpos : 0 < x := ht3.trans_le hx.1
    exact ((continuousAt_rpow_const x ((k2 : ℝ) - 1 - (n : ℝ)) (Or.inl hxpos.ne')).mul
      ((continuousAt_const.div continuousAt_id hxpos.ne').rexp)).continuousWithinAt
  have hbase_int : IntervalIntegrable base volume t3 b1 := by
    have hc' : ContinuousOn base (uIcc t3 b1) := by rwa [uIcc_of_le ht3b1.le]
    exact hc'.intervalIntegrable
  have hbase_nn : ∀ x ∈ Ioc t3 b1, 0 ≤ base x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (ht3.trans hx.1).le _) (Real.exp_nonneg _)
  let B0 : ℝ := ∫ x in t3..b1, base x
  have hF_cont : ∀ p : ℕ, ContinuousOn (F p) (Icc t3 b1) := by
    intro p x hx
    have hxpos : 0 < x := ht3.trans_le hx.1
    have hrp : ContinuousAt (fun t : ℝ ↦ t ^ (p : ℝ)) x :=
      continuousAt_rpow_const x (p : ℝ) (Or.inl hxpos.ne')
    have hmul : ContinuousWithinAt (fun t : ℝ ↦ t ^ (p : ℝ) * base t) (Icc t3 b1) x :=
      hrp.continuousWithinAt.mul (hbase_cont x hx)
    exact (hmul.const_mul (r2 ^ p)).const_mul ((-1 : ℝ) ^ p / (p.factorial : ℝ))
  have hF_int : ∀ p : ℕ, Integrable (F p) (volume.restrict (Ioc t3 b1)) := by
    intro p
    have hc' : ContinuousOn (F p) (uIcc t3 b1) := by
      rw [uIcc_of_le ht3b1.le]
      exact hF_cont p
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht3b1.le).mp hc'.intervalIntegrable
  have hF_bound : ∀ p : ℕ,
      ∫ x in Ioc t3 b1, ‖F p x‖ ≤ ((r2 * b1) ^ p / (p.factorial : ℝ)) * B0 := by
    intro p
    have hdom : Integrable (fun x : ℝ ↦ ((r2 * b1) ^ p / (p.factorial : ℝ)) * base x)
        (volume.restrict (Ioc t3 b1)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht3b1.le).mp hbase_int).const_mul _
    have hle := setIntegral_mono_on (hF_int p).norm hdom measurableSet_Ioc fun x hx ↦ by
      have hxpos : 0 < x := ht3.trans hx.1
      have hfac : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos p)
      have hnorm : ‖F p x‖ = (r2 ^ p / (p.factorial : ℝ)) * (x ^ p * base x) := by
        dsimp [F]
        simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos hfac, abs_of_pos (pow_pos hr2 p), abs_of_pos hxpos,
          abs_of_nonneg (hbase_nn x hx), Real.rpow_natCast]
        ring
      rw [hnorm, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hfac.le
      have hxp : x ^ p ≤ b1 ^ p := pow_le_pow_left₀ hxpos.le hx.2 p
      calc r2 ^ p * (x ^ p * base x)
          = r2 ^ p * base x * x ^ p := by ring
        _ ≤ r2 ^ p * base x * b1 ^ p :=
            mul_le_mul_of_nonneg_left hxp (mul_nonneg (pow_nonneg hr2.le p) (hbase_nn x hx))
        _ = r2 ^ p * b1 ^ p * base x := by ring
    rw [integral_const_mul] at hle
    dsimp [B0]
    rwa [intervalIntegral.integral_of_le ht3b1.le]
  have hsum_norm : Summable (fun p : ℕ ↦ ∫ x in Ioc t3 b1, ‖F p x‖) :=
    Summable.of_nonneg_of_le
      (fun p ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hF_bound
      ((Real.summable_pow_div_factorial (r2 * b1)).mul_right B0)
  have htsum_int :
      ∑' p : ℕ, ∫ x in Ioc t3 b1, F p x = ∫ x in Ioc t3 b1, ∑' p : ℕ, F p x :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm
  have hpoint : ∀ x ∈ Ioc t3 b1,
      x ^ ((k2 : ℝ) - 1 - (n : ℝ)) * Real.exp (-c / x) * Real.exp (-(r2 * x)) =
        ∑' p : ℕ, F p x := by
    intro x hx
    have hxpos : 0 < x := ht3.trans hx.1
    have hexp : Real.exp (-(r2 * x)) =
        ∑' p : ℕ, ((-1 : ℝ) ^ p / (p.factorial : ℝ)) * (r2 ^ p * x ^ (p : ℝ)) := by
      rw [Real.exp_eq_exp_ℝ, congr_fun NormedSpace.exp_eq_tsum_div (-(r2 * x))]
      refine tsum_congr fun p ↦ ?_
      rw [Real.rpow_natCast]
      have hpow : (-(r2 * x)) ^ p = (-1 : ℝ) ^ p * r2 ^ p * x ^ p := by
        rw [show -(r2 * x) = (-1 : ℝ) * r2 * x by ring, mul_pow, mul_pow]
      rw [hpow]
      ring
    change base x * Real.exp (-(r2 * x)) = ∑' p : ℕ, F p x
    rw [hexp, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp [F]
    ring
  rw [intervalIntegral.integral_of_le ht3b1.le,
    setIntegral_congr_fun measurableSet_Ioc hpoint, ← htsum_int]
  refine tsum_congr fun p ↦ ?_
  rw [← intervalIntegral.integral_of_le ht3b1.le]
  let phi : ℝ := (n : ℝ) - (p : ℝ) - (k2 : ℝ)
  have hF_eq : ∀ x ∈ uIcc t3 b1,
      F p x = (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * r2 ^ p) *
        (x ^ (-phi - 1) * Real.exp (-c / x)) := by
    intro x hx
    rw [uIcc_of_le ht3b1.le] at hx
    have hxpos : 0 < x := ht3.trans_le hx.1
    dsimp [F, base, phi]
    have hrpow : x ^ (p : ℝ) * x ^ ((k2 : ℝ) - 1 - (n : ℝ)) =
        x ^ (-((n : ℝ) - (p : ℝ) - (k2 : ℝ)) - 1) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    calc ((-1 : ℝ) ^ p / (p.factorial : ℝ)) *
          (r2 ^ p * (x ^ (p : ℝ) * (x ^ ((k2 : ℝ) - 1 - (n : ℝ)) * Real.exp (-c / x))))
        = (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * r2 ^ p) *
            ((x ^ (p : ℝ) * x ^ ((k2 : ℝ) - 1 - (n : ℝ))) * Real.exp (-c / x)) := by ring
      _ = (((-1 : ℝ) ^ p / (p.factorial : ℝ)) * r2 ^ p) *
            (x ^ (-((n : ℝ) - (p : ℝ) - (k2 : ℝ)) - 1) * Real.exp (-c / x)) := by rw [hrpow]
  rw [intervalIntegral.integral_congr hF_eq, intervalIntegral.integral_const_mul,
    integral_rpow_mul_exp_neg_div (-phi) ht3 ht3b1.le hc, neg_neg]
  dsimp only
  ring

/-- Exact equality between the integral representation `upsilon3Integral` (Eq. (4)) and the
repaired upper-incomplete-Gamma series `upsilon3Series` (Eq. (5)) whenever
`τ₃* < β₁`. -/
theorem upsilon3Integral_eq_series {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ0 : 0 < Ω0) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    (ht3b1 : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th) :
    upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      upsilon3Series m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk0_nat : 1 ≤ m * N := Nat.mul_pos hm hN
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have hr0 : 0 < m / Ω0 := div_pos hm_pos hΩ0
  have hp2 : 0 < phi2 η ρ ϖ σSI2 σ2 := phi2_pos hη hρ hσ2 hloop
  have ht1_pos : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 :=
    tau1_pos hρ1 hσ2 hPS hγ1 ha
  let t3 := tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1
  let b1 := beta1 η ρ ϖ σSI2 P_S P_th
  let c := m * γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * Ω0)
  have ht3_pos : 0 < t3 := by
    rw [show t3 = tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 from rfl, tau3Star_def]
    exact lt_of_lt_of_le ht1_pos (le_max_right 0 _)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  rw [upsilon3Integral_def, upsilon3Series_def]
  dsimp only
  simp only [ht3b1, ↓reduceIte]
  have hpdf_cont : ContinuousOn (gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2)) (Icc t3 b1) := by
    intro x hx
    have hxpos : 0 < x := ht3_pos.trans_le hx.1
    have heq : gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) =ᶠ[𝓝 x] fun t : ℝ ↦
        (m / Ω2) ^ ((2 * m : ℕ) : ℝ) / Real.Gamma ((2 * m : ℕ) : ℝ) *
          t ^ (((2 * m : ℕ) : ℝ) - 1) * Real.exp (-((m / Ω2) * t)) := by
      filter_upwards [eventually_gt_nhds hxpos] with t ht
      exact TauCeti.Probability.gammaPDFReal_of_nonneg ht.le
    refine (ContinuousAt.congr ?_ heq.symm).continuousWithinAt
    exact (continuousAt_const.mul (continuousAt_rpow_const x _ (Or.inl hxpos.ne'))).mul
      ((continuousAt_const.mul continuousAt_id).neg.rexp)
  have hpdf_int : IntervalIntegrable (gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2)) volume t3 b1 := by
    have hc' : ContinuousOn (gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2)) (uIcc t3 b1) := by
      rwa [uIcc_of_le ht3b1.le]
    exact hc'.intervalIntegrable
  let term : ℕ → ℝ → ℝ := fun n x ↦
    ((m / Ω2) ^ (2 * m) / Real.Gamma ((2 * m : ℕ) : ℝ)) * (c ^ n / (n.factorial : ℝ)) *
      (x ^ (((2 * m : ℕ) : ℝ) - 1 - (n : ℝ)) * Real.exp (-c / x) * Real.exp (-((m / Ω2) * x)))
  have hterm_int : ∀ n : ℕ, IntervalIntegrable (term n) volume t3 b1 := fun n ↦ by
    have hcont : ContinuousOn (term n) (uIcc t3 b1) := by
      rw [uIcc_of_le ht3b1.le]
      intro x hx
      have hxpos : 0 < x := ht3_pos.trans_le hx.1
      dsimp [term]
      exact (continuousAt_const.mul
        (((continuousAt_rpow_const x _ (Or.inl hxpos.ne')).mul
          ((continuousAt_const.div continuousAt_id hxpos.ne').rexp)).mul
          ((continuousAt_const.mul continuousAt_id).neg.rexp))).continuousWithinAt
    exact hcont.intervalIntegrable
  have hcongr : ∀ x ∈ uIcc t3 b1,
      gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x *
          gammaCDF ((m * N : ℕ) : ℝ) (m / Ω0) (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) =
        gammaPDFReal ((2 * m : ℕ) : ℝ) (m / Ω2) x - ∑ n ∈ Finset.range (m * N), term n x := by
    intro x hx
    rw [uIcc_of_le ht3b1.le] at hx
    have hxpos : 0 < x := ht3_pos.trans_le hx.1
    have harg_nn : 0 ≤ γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x) := by positivity
    have hrc : (m / Ω0) * (γth1 / (phi2 η ρ ϖ σSI2 σ2 * P_S * x)) = c / x := by
      dsimp [c]
      field_simp [hΩ0.ne', hp2.ne', hPS.ne', hxpos.ne']
    rw [gammaCDF_nat_eq hk0_nat hr0.le harg_nn, hrc,
      TauCeti.Probability.gammaPDFReal_of_nonneg hxpos.le, Real.rpow_natCast,
      mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp [term]
    have hcx : (c / x) ^ n = c ^ n * x ^ (-(n : ℝ)) := by
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast x n, ← Real.rpow_neg hxpos.le]
    have hxpow : x ^ (((2 * m : ℕ) : ℝ) - 1) * x ^ (-(n : ℝ)) =
        x ^ (((2 * m : ℕ) : ℝ) - 1 - (n : ℝ)) := by
      rw [← Real.rpow_add hxpos, ← sub_eq_add_neg]
    rw [hcx, show -(c / x) = -c / x by ring]
    calc ((m / Ω2) ^ (2 * m) / Real.Gamma ((2 * m : ℕ) : ℝ) *
            x ^ (((2 * m : ℕ) : ℝ) - 1) * Real.exp (-((m / Ω2) * x))) *
          (Real.exp (-c / x) * (c ^ n * x ^ (-(n : ℝ)) / (n.factorial : ℝ)))
        = ((m / Ω2) ^ (2 * m) / Real.Gamma ((2 * m : ℕ) : ℝ)) * (c ^ n / (n.factorial : ℝ)) *
            ((x ^ (((2 * m : ℕ) : ℝ) - 1) * x ^ (-(n : ℝ))) *
              Real.exp (-c / x) * Real.exp (-((m / Ω2) * x))) := by ring
      _ = ((m / Ω2) ^ (2 * m) / Real.Gamma ((2 * m : ℕ) : ℝ)) * (c ^ n / (n.factorial : ℝ)) *
            (x ^ (((2 * m : ℕ) : ℝ) - 1 - (n : ℝ)) *
              Real.exp (-c / x) * Real.exp (-((m / Ω2) * x))) := by rw [hxpow]
  have hsum_int :
      (∫ x in t3..b1, ∑ n ∈ Finset.range (m * N), term n x) =
        ∑ n ∈ Finset.range (m * N), ∫ x in t3..b1, term n x := by
    induction Finset.range (m * N) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk, ← Finset.sum_apply]
      rw [intervalIntegral.integral_add (hterm_int k)
        (IntervalIntegrable.sum s fun n _ ↦ hterm_int n)]
      simp_rw [Finset.sum_apply]
      rw [ih]
  rw [intervalIntegral.integral_congr hcongr]
  simp_rw [← Finset.sum_apply]
  rw [intervalIntegral.integral_sub hpdf_int
      (IntervalIntegrable.sum (Finset.range (m * N)) fun n _ ↦ hterm_int n),
    integral_gammaPDFReal hk2 hr2 ht3b1.le]
  simp_rw [Finset.sum_apply]
  rw [hsum_int]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp [term]
  rw [intervalIntegral.integral_const_mul,
    upsilon3_term_integral_eq hr2 hc_pos ht3_pos ht3b1 n,
    ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  dsimp only
  push_cast
  ring

/-- Closed-form exact outage probability identity for `U₁` without direct link combining
Eqs. (3) and (5) (`\label{Equation10}` and `\label{Equation12}`). -/
theorem outageProbU1NoDL_eq_series {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hΩ0 : 0 < Ω0) (hη : 0 < η) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1)
    (ht3b1 : tau3Star a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 < beta1 η ρ ϖ σSI2 P_S P_th) :
    outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 =
      upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        upsilon3Series m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 +
        upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  rw [outageProbU1NoDLExact_def,
    upsilon3Integral_eq_series hm hN hΩ2 hΩ0 hη hρ hρ1 hσ2 hPS hloop hγ1 ha ht3b1]

/-- Positivity of `outageProbU1NoDLExact` under feasible system parameters. -/
theorem outageProbU1NoDLExact_pos {m N : ℕ} (hm : 1 ≤ m)
    {Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 : ℝ}
    (hΩ2 : 0 < Ω2) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hσ2 : 0 < σ2) (hPS : 0 < P_S) (hPth : 0 < P_th)
    (hloop : η * ρ * ϖ * σSI2 < 1) (hγ1 : 0 < γth1)
    (ha : (a2 + 2 * phi1 η ρ ϖ σSI2) * γth1 < a1) :
    0 < outageProbU1NoDLExact m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hk2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hr2 : 0 < m / Ω2 := div_pos hm_pos hΩ2
  have ht1 : 0 < tau1 a1 a2 ρ η ϖ σSI2 σ2 P_S γth1 := tau1_pos hρ1 hσ2 hPS hγ1 ha
  have hb1 : 0 < beta1 η ρ ϖ σSI2 P_S P_th := beta1_pos hρ hPS hPth hloop
  have ht2s : 0 < tau2Star a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [tau2Star_def]
    exact lt_min ht1 hb1
  have hu1 : 0 < upsilon1 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [upsilon1_def, gammaCDF_def]
    exact TauCeti.regularizedGamma_pos hk2 (mul_pos hr2 ht2s)
  have hu2 : 0 ≤ upsilon2 m Ω2 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := le_max_left 0 _
  have hu3 : 0 ≤ upsilon3Integral m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [upsilon3Integral_def]
    dsimp only
    split_ifs with ht3b1
    · exact intervalIntegral.integral_nonneg ht3b1.le fun x _ ↦
        mul_nonneg (gammaPDFReal_nonneg hk2 hr2 x) (gammaCDF_nonneg _ (m / Ω0) _)
    · exact le_rfl
  have hu4 : 0 ≤ upsilon4 m N Ω2 Ω0 a1 a2 ρ η ϖ σSI2 σ2 P_S P_th γth1 := by
    rw [upsilon4_def]
    exact mul_nonneg (sub_nonneg.mpr (gammaCDF_lt_one _ (m / Ω2) _).le)
      (gammaCDF_nonneg _ (m / Ω0) _)
  rw [outageProbU1NoDLExact_def]
  linarith


end Papers.arxiv_2410_21020

end
