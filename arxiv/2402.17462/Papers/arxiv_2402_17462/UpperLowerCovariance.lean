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

public import Papers.arxiv_2402_17462.SublinearVariance

/-!
# Upper and Lower Covariances and the Covariance Envelope Theorem

Bilinear covariance shift identities, definitions and slice attainment of upper and lower
covariances $\overline{C}(X, Y)$ and $\underline{C}(X, Y)$, and the Covariance Envelope Theorem
over the credal convex hull $\mathrm{co}(\mathcal{P})$.

## Main declarations

* `integral_sub_mul_sub_eq_covariance_add`, `isGreatest_sInf_range_integral_sub_mul_sub`,
  `sSup_sInf_range_integral_sub_mul_sub`, `isLeast_sSup_range_integral_sub_mul_sub`,
  `sInf_sSup_range_integral_sub_mul_sub`.
* `upperCovariance`, `lowerCovariance`, `exists_isGreatest_upperCovariance_slice`,
  `exists_isLeast_lowerCovariance_slice`, `upperCovariance_singleton`, `lowerCovariance_singleton`.
* `upperCovariance_eq_sSup_credalConvexHull`, `lowerCovariance_eq_sInf_credalConvexHull`,
  `bddAbove_covariance_credalConvexHull`, `bddBelow_covariance_credalConvexHull`,
  `lowerCovariance_le_upperCovariance`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`, Section 3):
lines 267–281 (`\label{eq_cov1}`, `\label{eq_cov2}`), `\label{def_cov}` lines 287–293
(`upperCovariance`, `lowerCovariance`), and `\label{prop_rt}` lines 336–356
(`upperCovariance_eq_sSup_credalConvexHull`, `lowerCovariance_eq_sInf_credalConvexHull`).
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

open MeasureTheory ProbabilityTheory Optimization Set
open scoped ENNReal ProbabilityTheory

/-! ### 1. Classical bilinear covariance shift and saddle characterizations -/

section ClassicalCovarianceSaddle
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Classical covariance shift identity
`E_P[(X - μ₁)(Y - μ₂)] = cov[X, Y; P] + (E_P[X] - μ₁)(E_P[Y] - μ₂)`. -/
theorem integral_sub_mul_sub_eq_covariance_add {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (μ₁ μ₂ : ℝ) :
    ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P =
      cov[X, Y; P] + (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂) := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have h1 : Integrable (fun ω ↦ X ω * Y ω - μ₂ * X ω) P := hXY.sub (hXi.const_mul μ₂)
  have h2 : Integrable (fun ω ↦ μ₁ * Y ω - μ₁ * μ₂) P :=
    (hYi.const_mul μ₁).sub (integrable_const _)
  rw [show (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) =
      fun ω ↦ (X ω * Y ω - μ₂ * X ω) - (μ₁ * Y ω - μ₁ * μ₂) by ext; ring,
    integral_sub h1 h2, integral_sub hXY (hXi.const_mul μ₂),
    integral_sub (hYi.const_mul μ₁) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, covariance_eq_sub hX hY]
  change (∫ ω, X ω * Y ω ∂P - μ₂ * ∫ ω, X ω ∂P) - (μ₁ * ∫ ω, Y ω ∂P - μ₁ * μ₂) =
    (∫ ω, X ω * Y ω ∂P - (∫ ω, X ω ∂P) * ∫ ω, Y ω ∂P) +
      (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂)
  ring

/-- Maximin saddle representation of classical covariance in `EReal` (`\label{eq_cov2}`):
`cov[X, Y; P]` is the greatest value of `μ₂ ↦ sInf {E_P[(X - μ₁)(Y - μ₂)] | μ₁ ∈ ℝ}`. -/
theorem isGreatest_sInf_range_integral_sub_mul_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    IsGreatest
      (Set.range fun μ₂ : ℝ ↦
        sInf (Set.range fun μ₁ : ℝ ↦ ((∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P : ℝ) : EReal)))
      (cov[X, Y; P] : EReal) := by
  refine ⟨⟨∫ ω, Y ω ∂P, ?_⟩, ?_⟩
  · have hconst : (fun μ₁ : ℝ ↦ ((∫ ω, (X ω - μ₁) * (Y ω - ∫ z, Y z ∂P) ∂P : ℝ) : EReal)) =
        fun _ ↦ (cov[X, Y; P] : EReal) :=
      funext fun μ₁ ↦ by rw [integral_sub_mul_sub_eq_covariance_add hX hY]; simp
    dsimp only; rw [hconst, Set.range_const, csInf_singleton]
  · rintro _ ⟨μ₂, rfl⟩; dsimp only
    rcases eq_or_ne μ₂ (∫ ω, Y ω ∂P) with rfl | hne
    · have hconst : (fun μ₁ : ℝ ↦ ((∫ ω, (X ω - μ₁) * (Y ω - ∫ z, Y z ∂P) ∂P : ℝ) : EReal)) =
          fun _ ↦ (cov[X, Y; P] : EReal) :=
        funext fun μ₁ ↦ by rw [integral_sub_mul_sub_eq_covariance_add hX hY]; simp
      rw [hconst, Set.range_const, csInf_singleton]
    · rw [sInf_eq_bot.mpr ?_]; · exact bot_le
      intro b hb
      rcases eq_bot_or_bot_lt b with rfl | hbot
      · exact absurd hb (not_lt_of_ge bot_le)
      · rcases eq_top_or_lt_top b with rfl | htop
        · exact ⟨((∫ ω, (X ω - 0) * (Y ω - μ₂) ∂P : ℝ) : EReal), ⟨0, rfl⟩, EReal.coe_lt_top _⟩
        · lift b to ℝ using ⟨htop.ne, hbot.ne'⟩
          have hdiff : ∫ ω, Y ω ∂P - μ₂ ≠ 0 := sub_ne_zero.mpr hne.symm
          let μ₁ : ℝ := ∫ ω, X ω ∂P + (|cov[X, Y; P] - b| + 1) / (∫ ω, Y ω ∂P - μ₂)
          refine ⟨((∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P : ℝ) : EReal), ⟨μ₁, rfl⟩, ?_⟩
          rw [EReal.coe_lt_coe_iff, integral_sub_mul_sub_eq_covariance_add hX hY]
          have hval : (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂) = -(|cov[X, Y; P] - b| + 1) := by
            dsimp only [μ₁]; field_simp [hdiff]; ring
          have habs := le_abs_self (cov[X, Y; P] - b)
          calc cov[X, Y; P] + (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂)
              = cov[X, Y; P] - |cov[X, Y; P] - b| - 1 := by rw [hval]; ring
            _ < b := by linarith only [habs]

/-- Closed-form `sSup` maximin identity in `EReal` (`\label{eq_cov2}`). -/
theorem sSup_sInf_range_integral_sub_mul_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    sSup (Set.range fun μ₂ : ℝ ↦
      sInf (Set.range fun μ₁ : ℝ ↦ ((∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P : ℝ) : EReal))) =
      (cov[X, Y; P] : EReal) :=
  (isGreatest_sInf_range_integral_sub_mul_sub hX hY).csSup_eq

/-- Minimax saddle representation of classical covariance in `EReal` (`\label{eq_cov1}`):
`cov[X, Y; P]` is the least value of `μ₁ ↦ sSup {E_P[(X - μ₁)(Y - μ₂)] | μ₂ ∈ ℝ}`. -/
theorem isLeast_sSup_range_integral_sub_mul_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    IsLeast
      (Set.range fun μ₁ : ℝ ↦
        sSup (Set.range fun μ₂ : ℝ ↦ ((∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P : ℝ) : EReal)))
      (cov[X, Y; P] : EReal) := by
  refine ⟨⟨∫ ω, X ω ∂P, ?_⟩, ?_⟩
  · have hconst : (fun μ₂ : ℝ ↦ ((∫ ω, (X ω - ∫ z, X z ∂P) * (Y ω - μ₂) ∂P : ℝ) : EReal)) =
        fun _ ↦ (cov[X, Y; P] : EReal) :=
      funext fun μ₂ ↦ by rw [integral_sub_mul_sub_eq_covariance_add hX hY]; simp
    dsimp only; rw [hconst, Set.range_const, csSup_singleton]
  · rintro _ ⟨μ₁, rfl⟩; dsimp only
    rcases eq_or_ne μ₁ (∫ ω, X ω ∂P) with rfl | hne
    · have hconst : (fun μ₂ : ℝ ↦ ((∫ ω, (X ω - ∫ z, X z ∂P) * (Y ω - μ₂) ∂P : ℝ) : EReal)) =
          fun _ ↦ (cov[X, Y; P] : EReal) :=
        funext fun μ₂ ↦ by rw [integral_sub_mul_sub_eq_covariance_add hX hY]; simp
      rw [hconst, Set.range_const, csSup_singleton]
    · rw [sSup_eq_top.mpr ?_]; · exact le_top
      intro b hb
      rcases eq_top_or_lt_top b with rfl | htop
      · exact absurd hb (not_lt_of_ge le_top)
      · rcases eq_bot_or_bot_lt b with rfl | hbot
        · exact ⟨((∫ ω, (X ω - μ₁) * (Y ω - 0) ∂P : ℝ) : EReal), ⟨0, rfl⟩, EReal.bot_lt_coe _⟩
        · lift b to ℝ using ⟨htop.ne, hbot.ne'⟩
          have hdiff : ∫ ω, X ω ∂P - μ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
          let μ₂ : ℝ := ∫ ω, Y ω ∂P - (|b - cov[X, Y; P]| + 1) / (∫ ω, X ω ∂P - μ₁)
          refine ⟨((∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P : ℝ) : EReal), ⟨μ₂, rfl⟩, ?_⟩
          rw [EReal.coe_lt_coe_iff, integral_sub_mul_sub_eq_covariance_add hX hY]
          have hval : (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂) = |b - cov[X, Y; P]| + 1 := by
            dsimp only [μ₂]; field_simp [hdiff]; ring
          linarith [le_abs_self (b - cov[X, Y; P])]

/-- Closed-form `sInf` minimax identity in `EReal` (`\label{eq_cov1}`). -/
theorem sInf_sSup_range_integral_sub_mul_sub {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    sInf (Set.range fun μ₁ : ℝ ↦
      sSup (Set.range fun μ₂ : ℝ ↦ ((∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P : ℝ) : EReal))) =
      (cov[X, Y; P] : EReal) :=
  (isLeast_sSup_range_integral_sub_mul_sub hX hY).csInf_eq

end ClassicalCovarianceSaddle

/-! ### 2. Definitions and attainment of upper and lower covariances -/

section UpperLowerCovarianceDefs
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Upper covariance `\overline{C}(X, Y) =
\sup_{\mu_2 \in M_Y} \inf_{\mu_1 \in M_X} \mathbb{E}^{\mathcal{P}}[(X - \mu_1)(Y - \mu_2)]`. -/
noncomputable def upperCovariance (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) : ℝ :=
  sSup ((fun μ₂ : ℝ ↦
    sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
      meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y)

theorem upperCovariance_def (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    upperCovariance 𝓟 X Y =
      sSup ((fun μ₂ : ℝ ↦
        sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y) :=
  rfl

theorem upperCovariance_apply (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    upperCovariance 𝓟 X Y =
      sSup ((fun μ₂ : ℝ ↦
        sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y) :=
  rfl

/-- Lower covariance `\underline{C}(X, Y) =
\inf_{\mu_2 \in M_Y} \sup_{\mu_1 \in M_X} (-\mathbb{E}^{\mathcal{P}}[-(X - \mu_1)(Y - \mu_2)])`. -/
noncomputable def lowerCovariance (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) : ℝ :=
  sInf ((fun μ₂ : ℝ ↦
    sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
      meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y)

theorem lowerCovariance_def (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    lowerCovariance 𝓟 X Y =
      sInf ((fun μ₂ : ℝ ↦
        sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y) :=
  rfl

theorem lowerCovariance_apply (𝓟 : Set (Measure Ω)) (X Y : Ω → ℝ) :
    lowerCovariance 𝓟 X Y =
      sInf ((fun μ₂ : ℝ ↦
        sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y) :=
  rfl

private lemma bddAbove_integral_sub_mul_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (μ₁ μ₂ : ℝ) :
    BddAbove ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P) '' 𝓟) := by
  have h := (hX.sub_const h𝓟_prob μ₁).bddAbove_integral_mul (hY.sub_const h𝓟_prob μ₂)
  simpa only [Pi.sub_apply] using h

private lemma bddBelow_integral_sub_mul_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) (μ₁ μ₂ : ℝ) :
    BddBelow ((fun P : Measure Ω ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂P) '' 𝓟) := by
  have h := (hX.sub_const h𝓟_prob μ₁).bddAbove_integral_mul (hY.neg.add_const h𝓟_prob μ₂)
  refine bddBelow_image_integral_of_bddAbove_neg ?_
  convert h using 4 with P ω
  simp only [Pi.neg_apply]; ring

private lemma continuous_bilinear_envelopes {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    Continuous (fun p : ℝ × ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - p.1) * (Y ω - p.2))) ∧
      Continuous (fun p : ℝ × ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - p.1) * (Y ω - p.2))) := by
  obtain ⟨BX, hBX⟩ := hX.bddAbove_integral h𝓟_prob
  obtain ⟨BX', hBX'⟩ := hX.bddAbove_integral_neg h𝓟_prob
  obtain ⟨BY, hBY⟩ := hY.bddAbove_integral h𝓟_prob
  obtain ⟨BY', hBY'⟩ := hY.bddAbove_integral_neg h𝓟_prob
  let MX : ℝ := max (|BX| + 1) (|BX'| + 1)
  let MY : ℝ := max (|BY| + 1) (|BY'| + 1)
  have hmean_bound : ∀ P ∈ 𝓟, |∫ ω, X ω ∂P| ≤ MX ∧ |∫ ω, Y ω ∂P| ≤ MY := by
    intro P hP; have := h𝓟_prob P hP
    have hx1 : ∫ ω, X ω ∂P ≤ BX := hBX ⟨P, hP, rfl⟩
    have hx2 : -∫ ω, X ω ∂P ≤ BX' := by
      have := hBX' ⟨P, hP, rfl⟩; dsimp only at this; rwa [integral_neg] at this
    have hy1 : ∫ ω, Y ω ∂P ≤ BY := hBY ⟨P, hP, rfl⟩
    have hy2 : -∫ ω, Y ω ∂P ≤ BY' := by
      have := hBY' ⟨P, hP, rfl⟩; dsimp only at this; rwa [integral_neg] at this
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h2 : |BX'| + 1 ≤ MX := le_max_right _ _
      calc -MX ≤ -(|BX'| + 1) := neg_le_neg h2
        _ ≤ -(BX' + 1) := by linarith [le_abs_self BX']
        _ ≤ ∫ ω, X ω ∂P := by linarith
    · have h1 := le_abs_self BX; have h2 : |BX| + 1 ≤ MX := le_max_left _ _
      dsimp only [MX] at h2 ⊢; linarith
    · have h2 : |BY'| + 1 ≤ MY := le_max_right _ _
      calc -MY ≤ -(|BY'| + 1) := neg_le_neg h2
        _ ≤ -(BY' + 1) := by linarith [le_abs_self BY']
        _ ≤ ∫ ω, Y ω ∂P := by linarith
    · have h1 := le_abs_self BY; have h2 : |BY| + 1 ≤ MY := le_max_left _ _
      dsimp only [MY] at h2 ⊢; linarith
  have hLip : ∀ (p q : ℝ × ℝ), dist q p ≤ 1 → ∀ P ∈ 𝓟,
      |∫ ω, (X ω - q.1) * (Y ω - q.2) ∂P - ∫ ω, (X ω - p.1) * (Y ω - p.2) ∂P| ≤
        (MY + |p.2| + MX + |p.1| + 1) * dist q p := by
    intro p q _ P hP; have := h𝓟_prob P hP
    obtain ⟨hmX, hmY⟩ := hmean_bound P hP
    have hq1 : |q.1 - p.1| ≤ dist q p := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
    have hq2 : |q.2 - p.2| ≤ dist q p := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP),
      integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP),
      show cov[X, Y; P] + (∫ ω, X ω ∂P - q.1) * (∫ ω, Y ω ∂P - q.2) -
        (cov[X, Y; P] + (∫ ω, X ω ∂P - p.1) * (∫ ω, Y ω ∂P - p.2)) =
        (p.1 - q.1) * (∫ ω, Y ω ∂P - p.2) + (∫ ω, X ω ∂P - q.1) * (p.2 - q.2) by ring]
    have h1 : |(p.1 - q.1) * (∫ ω, Y ω ∂P - p.2)| ≤ (MY + |p.2|) * dist q p := by
      rw [abs_mul, abs_sub_comm, mul_comm (MY + |p.2|)]
      exact mul_le_mul hq1 ((abs_sub _ _).trans (add_le_add hmY le_rfl))
        (abs_nonneg _) (by positivity)
    have h2 : |(∫ ω, X ω ∂P - q.1) * (p.2 - q.2)| ≤ (MX + |p.1| + 1) * dist q p := by
      rw [abs_mul, abs_sub_comm p.2 q.2]
      have hq1_abs : |q.1| ≤ |p.1| + 1 := by
        have := abs_sub_abs_le_abs_sub q.1 p.1; linarith
      exact mul_le_mul ((abs_sub _ _).trans (by linarith)) hq2
        (abs_nonneg _) (by positivity)
    calc |(p.1 - q.1) * (∫ ω, Y ω ∂P - p.2) + (∫ ω, X ω ∂P - q.1) * (p.2 - q.2)|
        ≤ |(p.1 - q.1) * (∫ ω, Y ω ∂P - p.2)| + |(∫ ω, X ω ∂P - q.1) * (p.2 - q.2)| :=
          abs_add_le _ _
      _ ≤ (MY + |p.2|) * dist q p + (MX + |p.1| + 1) * dist q p := add_le_add h1 h2
      _ = (MY + |p.2| + MX + |p.1| + 1) * dist q p := by ring
  refine ⟨continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_,
    continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_⟩
  · let K : ℝ := MY + |p.2| + MX + |p.1| + 1
    have hKne : K ≠ 0 := by positivity
    refine ⟨min 1 (ε / (2 * K)), lt_min one_pos (div_pos hε (by positivity)), fun {q} hq ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]; simp only [upperExpectation_apply]
    have hq1 : dist q p ≤ 1 := (lt_of_lt_of_le hq (min_le_left _ _)).le
    have hqK : K * dist q p < ε := by
      calc K * dist q p < K * (ε / (2 * K)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hq (min_le_right _ _)) (by positivity)
        _ = ε / 2 := by field_simp [hKne]
        _ < ε := half_lt_self hε
    refine ⟨?_, ?_⟩
    · have hle : sSup ((fun P ↦ ∫ ω, (X ω - p.1) * (Y ω - p.2) ∂P) '' 𝓟) ≤
          sSup ((fun P ↦ ∫ ω, (X ω - q.1) * (Y ω - q.2) ∂P) '' 𝓟) + K * dist q p :=
        csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
          linarith [le_csSup (bddAbove_integral_sub_mul_sub h𝓟_prob hX hY q.1 q.2) ⟨P, hP, rfl⟩,
            (abs_le.mp (hLip p q hq1 P hP)).1]
      dsimp only [K] at hle hqK; linarith
    · have hle : sSup ((fun P ↦ ∫ ω, (X ω - q.1) * (Y ω - q.2) ∂P) '' 𝓟) ≤
          sSup ((fun P ↦ ∫ ω, (X ω - p.1) * (Y ω - p.2) ∂P) '' 𝓟) + K * dist q p :=
        csSup_le (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
          linarith [le_csSup (bddAbove_integral_sub_mul_sub h𝓟_prob hX hY p.1 p.2) ⟨P, hP, rfl⟩,
            (abs_le.mp (hLip p q hq1 P hP)).2]
      dsimp only [K] at hle hqK; linarith
  · let K : ℝ := MY + |p.2| + MX + |p.1| + 1
    have hKne : K ≠ 0 := by positivity
    refine ⟨min 1 (ε / (2 * K)), lt_min one_pos (div_pos hε (by positivity)), fun {q} hq ↦ ?_⟩
    rw [Real.dist_eq, abs_lt]; simp only [lowerExpectationMeasure_apply]
    have hq1 : dist q p ≤ 1 := (lt_of_lt_of_le hq (min_le_left _ _)).le
    have hqK : K * dist q p < ε := by
      calc K * dist q p < K * (ε / (2 * K)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hq (min_le_right _ _)) (by positivity)
        _ = ε / 2 := by field_simp [hKne]
        _ < ε := half_lt_self hε
    refine ⟨?_, ?_⟩
    · have hle : sInf ((fun P ↦ ∫ ω, (X ω - p.1) * (Y ω - p.2) ∂P) '' 𝓟) - K * dist q p ≤
          sInf ((fun P ↦ ∫ ω, (X ω - q.1) * (Y ω - q.2) ∂P) '' 𝓟) :=
        le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
          linarith [csInf_le (bddBelow_integral_sub_mul_sub h𝓟_prob hX hY p.1 p.2) ⟨P, hP, rfl⟩,
            (abs_le.mp (hLip p q hq1 P hP)).1]
      dsimp only [K] at hle hqK; linarith
    · have hle : sInf ((fun P ↦ ∫ ω, (X ω - q.1) * (Y ω - q.2) ∂P) '' 𝓟) - K * dist q p ≤
          sInf ((fun P ↦ ∫ ω, (X ω - p.1) * (Y ω - p.2) ∂P) '' 𝓟) :=
        le_csInf (h𝓟_ne.image _) fun _ ⟨P, hP, h⟩ ↦ h ▸ by
          linarith [csInf_le (bddBelow_integral_sub_mul_sub h𝓟_prob hX hY q.1 q.2) ⟨P, hP, rfl⟩,
            (abs_le.mp (hLip p q hq1 P hP)).2]
      dsimp only [K] at hle hqK; linarith

/-- Attainment of `upperCovariance 𝓟 X Y` on `meanUncertainty 𝓟 Y` (`\label{def_cov}`). -/
theorem exists_isGreatest_upperCovariance_slice {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    ∃ μ₂Star ∈ meanUncertainty 𝓟 Y,
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) ''
        meanUncertainty 𝓟 X) = upperCovariance 𝓟 X Y := by
  have hcont := (continuous_bilinear_envelopes h𝓟_ne h𝓟_prob hX hY).1
  have hslice_cont : Continuous (fun μ₂ : ℝ ↦
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        meanUncertainty 𝓟 X)) := by
    rw [continuous_iff_continuousAt]; intro μ₂₀; rw [Metric.continuousAt_iff]; intro ε hε
    have huc := ((isCompact_meanUncertainty 𝓟 X).prod
      (isCompact_Icc (a := μ₂₀ - 1) (b := μ₂₀ + 1))).uniformContinuousOn_of_continuous
      hcont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδpos), fun {μ₂} hμ₂ ↦ ?_⟩
    rw [Real.dist_eq] at hμ₂ ⊢
    have hμ₂_mem : μ₂ ∈ Set.Icc (μ₂₀ - 1) (μ₂₀ + 1) := by
      rw [abs_lt] at hμ₂; constructor <;> linarith [min_le_left (1 : ℝ) (δ / 2)]
    have hμ₂₀_mem : μ₂₀ ∈ Set.Icc (μ₂₀ - 1) (μ₂₀ + 1) := ⟨by linarith, by linarith⟩
    have hpt : ∀ μ₁ ∈ meanUncertainty 𝓟 X,
        |upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) -
          upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂₀))| < ε / 2 := by
      intro μ₁ hμ₁
      have hdist : dist (μ₁, μ₂) (μ₁, μ₂₀) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        exact lt_of_lt_of_le hμ₂ ((min_le_right _ _).trans (half_lt_self hδpos).le)
      exact hδ (μ₁, μ₂) ⟨hμ₁, hμ₂_mem⟩ (μ₁, μ₂₀) ⟨hμ₁, hμ₂₀_mem⟩ hdist
    have hbdd : ∀ t : ℝ, BddBelow ((fun μ₁ : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - t))) '' meanUncertainty 𝓟 X) := by
      intro t; obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
      refine ⟨cov[X, Y; P] - (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - t|, ?_⟩
      rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
      refine le_trans ?_ (le_upperExpectation_of_mem
        (bddAbove_integral_sub_mul_sub h𝓟_prob hX hY μ₁ t) hP)
      rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
      have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
      have hb1 : |∫ ω, X ω ∂P - μ₁| ≤ upperMean 𝓟 X - lowerMean 𝓟 X := by
        rw [abs_le]; constructor <;> linarith [hXm.1, hXm.2, hμ₁.1, hμ₁.2]
      have hprod : -(∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - t) ≤
          (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - t| :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
      linarith
    rw [abs_lt]; constructor
    · obtain ⟨μ₁', hμ₁', hmin'⟩ := (isCompact_meanUncertainty 𝓟 X).exists_isMinOn
        (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
        (hcont.comp (by fun_prop : Continuous fun μ₁ : ℝ ↦ (μ₁, μ₂))).continuousOn
      have hinf' : sInf ((fun μ₁ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X) = upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁') * (Y ω - μ₂)) :=
        IsLeast.csInf_eq ⟨⟨μ₁', hμ₁', rfl⟩, fun _ ⟨μ₁, hμ₁, h⟩ ↦ h ▸ hmin' hμ₁⟩
      have hle := csInf_le (hbdd μ₂₀) ⟨μ₁', hμ₁', rfl⟩; dsimp only at hle
      linarith [(abs_lt.mp (hpt μ₁' hμ₁')).1, half_lt_self hε]
    · obtain ⟨μ₁₀, hμ₁₀, hmin₀⟩ := (isCompact_meanUncertainty 𝓟 X).exists_isMinOn
        (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
        (hcont.comp (by fun_prop : Continuous fun μ₁ : ℝ ↦ (μ₁, μ₂₀))).continuousOn
      have hinf₀ : sInf ((fun μ₁ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂₀))) ''
          meanUncertainty 𝓟 X) = upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁₀) * (Y ω - μ₂₀)) :=
        IsLeast.csInf_eq ⟨⟨μ₁₀, hμ₁₀, rfl⟩, fun _ ⟨μ₁, hμ₁, h⟩ ↦ h ▸ hmin₀ hμ₁⟩
      have hle := csInf_le (hbdd μ₂) ⟨μ₁₀, hμ₁₀, rfl⟩; dsimp only at hle
      linarith [(abs_lt.mp (hpt μ₁₀ hμ₁₀)).2, half_lt_self hε]
  obtain ⟨μ₂Star, hμ₂Star, hmax⟩ := (isCompact_meanUncertainty 𝓟 Y).exists_isMaxOn
    (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hY) hslice_cont.continuousOn
  have hgreat : IsGreatest ((fun μ₂ : ℝ ↦
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y)
      (sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) ''
        meanUncertainty 𝓟 X)) :=
    ⟨⟨μ₂Star, hμ₂Star, rfl⟩, fun _ ⟨μ₂, hμ₂, h⟩ ↦ h ▸ hmax hμ₂⟩
  exact ⟨μ₂Star, hμ₂Star, hgreat.csSup_eq.symm⟩

/-- Attainment of `lowerCovariance 𝓟 X Y` on `meanUncertainty 𝓟 Y` (`\label{def_cov}`). -/
theorem exists_isLeast_lowerCovariance_slice {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    ∃ μ₂Star ∈ meanUncertainty 𝓟 Y,
      sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) ''
        meanUncertainty 𝓟 X) = lowerCovariance 𝓟 X Y := by
  have hcont := (continuous_bilinear_envelopes h𝓟_ne h𝓟_prob hX hY).2
  have hslice_cont : Continuous (fun μ₂ : ℝ ↦
      sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        meanUncertainty 𝓟 X)) := by
    rw [continuous_iff_continuousAt]; intro μ₂₀; rw [Metric.continuousAt_iff]; intro ε hε
    have huc := ((isCompact_meanUncertainty 𝓟 X).prod
      (isCompact_Icc (a := μ₂₀ - 1) (b := μ₂₀ + 1))).uniformContinuousOn_of_continuous
      hcont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδpos), fun {μ₂} hμ₂ ↦ ?_⟩
    rw [Real.dist_eq] at hμ₂ ⊢
    have hμ₂_mem : μ₂ ∈ Set.Icc (μ₂₀ - 1) (μ₂₀ + 1) := by
      rw [abs_lt] at hμ₂; constructor <;> linarith [min_le_left (1 : ℝ) (δ / 2)]
    have hμ₂₀_mem : μ₂₀ ∈ Set.Icc (μ₂₀ - 1) (μ₂₀ + 1) := ⟨by linarith, by linarith⟩
    have hpt : ∀ μ₁ ∈ meanUncertainty 𝓟 X,
        |lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂)) -
          lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂₀))| < ε / 2 := by
      intro μ₁ hμ₁
      have hdist : dist (μ₁, μ₂) (μ₁, μ₂₀) < δ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        exact lt_of_lt_of_le hμ₂ ((min_le_right _ _).trans (half_lt_self hδpos).le)
      exact hδ (μ₁, μ₂) ⟨hμ₁, hμ₂_mem⟩ (μ₁, μ₂₀) ⟨hμ₁, hμ₂₀_mem⟩ hdist
    have hbdd : ∀ t : ℝ, BddAbove ((fun μ₁ : ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - t))) '' meanUncertainty 𝓟 X) := by
      intro t; obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
      refine ⟨cov[X, Y; P] + (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - t|, ?_⟩
      rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
      refine (lowerExpectationMeasure_le_of_mem
        (bddBelow_integral_sub_mul_sub h𝓟_prob hX hY μ₁ t) hP).trans ?_
      rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)]
      have hXm := integral_mem_meanUncertainty h𝓟_prob hX hP
      have hb1 : |∫ ω, X ω ∂P - μ₁| ≤ upperMean 𝓟 X - lowerMean 𝓟 X := by
        rw [abs_le]; constructor <;> linarith [hXm.1, hXm.2, hμ₁.1, hμ₁.2]
      have hprod : (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - t) ≤
          (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - t| :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
      linarith
    rw [abs_lt]; constructor
    · obtain ⟨μ₁₀, hμ₁₀, hmax₀⟩ := (isCompact_meanUncertainty 𝓟 X).exists_isMaxOn
        (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
        (hcont.comp (by fun_prop : Continuous fun μ₁ : ℝ ↦ (μ₁, μ₂₀))).continuousOn
      have hsup₀ : sSup ((fun μ₁ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂₀))) ''
          meanUncertainty 𝓟 X) = lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁₀) * (Y ω - μ₂₀)) :=
        IsGreatest.csSup_eq ⟨⟨μ₁₀, hμ₁₀, rfl⟩, fun _ ⟨μ₁, hμ₁, h⟩ ↦ h ▸ hmax₀ hμ₁⟩
      have hle := le_csSup (hbdd μ₂) ⟨μ₁₀, hμ₁₀, rfl⟩; dsimp only at hle
      linarith [(abs_lt.mp (hpt μ₁₀ hμ₁₀)).1, half_lt_self hε]
    · obtain ⟨μ₁', hμ₁', hmax'⟩ := (isCompact_meanUncertainty 𝓟 X).exists_isMaxOn
        (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
        (hcont.comp (by fun_prop : Continuous fun μ₁ : ℝ ↦ (μ₁, μ₂))).continuousOn
      have hsup' : sSup ((fun μ₁ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X) = lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁') * (Y ω - μ₂)) :=
        IsGreatest.csSup_eq ⟨⟨μ₁', hμ₁', rfl⟩, fun _ ⟨μ₁, hμ₁, h⟩ ↦ h ▸ hmax' hμ₁⟩
      have hle := le_csSup (hbdd μ₂₀) ⟨μ₁', hμ₁', rfl⟩; dsimp only at hle
      linarith [(abs_lt.mp (hpt μ₁' hμ₁')).2, half_lt_self hε]
  obtain ⟨μ₂Star, hμ₂Star, hmin⟩ := (isCompact_meanUncertainty 𝓟 Y).exists_isMinOn
    (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hY) hslice_cont.continuousOn
  have hleast : IsLeast ((fun μ₂ : ℝ ↦
      sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
        meanUncertainty 𝓟 X)) '' meanUncertainty 𝓟 Y)
      (sSup ((fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂Star))) ''
        meanUncertainty 𝓟 X)) :=
    ⟨⟨μ₂Star, hμ₂Star, rfl⟩, fun _ ⟨μ₂, hμ₂, h⟩ ↦ h ▸ hmin hμ₂⟩
  exact ⟨μ₂Star, hμ₂Star, hleast.csInf_eq.symm⟩

/-- On a singleton probability family `{P}`, `upperCovariance {P} X Y = cov[X, Y; P]`. -/
theorem upperCovariance_singleton (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    upperCovariance {P} X Y = cov[X, Y; P] := by
  have hmeanX : meanUncertainty {P} X = {∫ ω, X ω ∂P} := by
    rw [meanUncertainty_def, lowerMean_apply, upperMean_apply, lowerExpectationMeasure_singleton,
      upperExpectation_singleton, Set.Icc_self]
  have hmeanY : meanUncertainty {P} Y = {∫ ω, Y ω ∂P} := by
    rw [meanUncertainty_def, lowerMean_apply, upperMean_apply, lowerExpectationMeasure_singleton,
      upperExpectation_singleton, Set.Icc_self]
  rw [upperCovariance_apply, hmeanX, hmeanY, Set.image_singleton, Set.image_singleton,
    csInf_singleton, csSup_singleton, upperExpectation_singleton,
    integral_sub_mul_sub_eq_covariance_add hX hY]
  simp

/-- On a singleton probability family `{P}`, `lowerCovariance {P} X Y = cov[X, Y; P]`. -/
theorem lowerCovariance_singleton (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    lowerCovariance {P} X Y = cov[X, Y; P] := by
  have hmeanX : meanUncertainty {P} X = {∫ ω, X ω ∂P} := by
    rw [meanUncertainty_def, lowerMean_apply, upperMean_apply, lowerExpectationMeasure_singleton,
      upperExpectation_singleton, Set.Icc_self]
  have hmeanY : meanUncertainty {P} Y = {∫ ω, Y ω ∂P} := by
    rw [meanUncertainty_def, lowerMean_apply, upperMean_apply, lowerExpectationMeasure_singleton,
      upperExpectation_singleton, Set.Icc_self]
  rw [lowerCovariance_apply, hmeanX, hmeanY, Set.image_singleton, Set.image_singleton,
    csSup_singleton, csInf_singleton, lowerExpectationMeasure_singleton,
    integral_sub_mul_sub_eq_covariance_add hX hY]
  simp

end UpperLowerCovarianceDefs

/-! ### 3. Covariance Envelope Theorem and basic properties -/

section CovarianceEnvelopeAndCalculus
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sInf_neg_image_eq' {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddAbove (f '' s)) : sInf ((fun x ↦ -f x) '' s) = -sSup (f '' s) := by
  obtain ⟨B, hB⟩ := hbdd
  have hlow : BddBelow ((fun y ↦ -f y) '' s) :=
    ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB ⟨y, hy, rfl⟩)⟩
  refine le_antisymm ?_ (le_csInf (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ neg_le_neg
    (le_csSup ⟨B, hB⟩ ⟨x, hx, rfl⟩))
  rw [← neg_le_neg_iff, neg_neg]
  exact csSup_le (hs.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ by linarith [csInf_le hlow ⟨x, hx, rfl⟩]

private lemma sSup_neg_image_eq' {α : Type*} {s : Set α} {f : α → ℝ}
    (hs : s.Nonempty) (hbdd : BddBelow (f '' s)) : sSup ((fun x ↦ -f x) '' s) = -sInf (f '' s) := by
  obtain ⟨b, hb⟩ := hbdd
  have hup : BddAbove ((fun y ↦ -f y) '' s) :=
    ⟨-b, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hb ⟨y, hy, rfl⟩)⟩
  have h := sInf_neg_image_eq' hs hup; rw [show (fun x ↦ -(-f x)) '' s = f '' s by simp] at h
  linarith

private lemma integral_binary_comb' {Q₁ Q₂ : Measure Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f : Ω → ℝ} (hf₁ : Integrable f Q₁) (hf₂ : Integrable f Q₂) :
    ∫ ω, f ω ∂(ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂) =
      a * ∫ ω, f ω ∂Q₁ + b * ∫ ω, f ω ∂Q₂ := by
  rw [integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private lemma bddBelow_slice_integral_sub_mul_sub {𝓟 : Set (Measure Ω)}
    (h𝓟_ne : 𝓟.Nonempty) (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y)
    {Q : Measure Ω} (hQ : Q ∈ credalConvexHull 𝓟) (μ₂ : ℝ) :
    BddBelow ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' meanUncertainty 𝓟 X) := by
  have := isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  refine ⟨cov[X, Y; Q] - (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂Q - μ₂|, ?_⟩
  rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
  rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
  have hQmem := integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ
  have hbound : |∫ ω, X ω ∂Q - μ₁| ≤ upperMean 𝓟 X - lowerMean 𝓟 X := by
    rw [abs_le]; constructor <;> linarith [hQmem.1, hQmem.2, hμ₁.1, hμ₁.2]
  have h1 : -(∫ ω, X ω ∂Q - μ₁) * (∫ ω, Y ω ∂Q - μ₂) ≤
      (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂Q - μ₂| :=
    (le_abs_self _).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
  linarith

private lemma abs_cov_le_half_sum_sq {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ ∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P := by
  have hv1 : 0 ≤ Var[X; P] := variance_nonneg X P
  have hv2 : 0 ≤ Var[Y; P] := variance_nonneg Y P
  rw [variance_eq_sub hX] at hv1; rw [variance_eq_sub hY] at hv2
  simp only [Pi.pow_apply] at hv1 hv2
  have hmul : |∫ ω, X ω * Y ω ∂P| ≤ (∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P) / 2 := by
    have hle := integral_mono (hX.integrable_mul hY).abs
      ((hX.integrable_sq.add hY.integrable_sq).div_const 2)
      fun ω ↦ by
        simp only [Pi.mul_apply, Pi.add_apply, abs_mul]
        nlinarith [sq_nonneg (|X ω| - |Y ω|), sq_abs (X ω), sq_abs (Y ω)]
    rw [integral_div] at hle
    dsimp only [Pi.add_apply] at hle
    rw [integral_add hX.integrable_sq hY.integrable_sq] at hle
    exact abs_integral_le_integral_abs.trans hle
  rw [covariance_eq_sub hX hY, abs_le]
  simp only [Pi.mul_apply]
  rw [abs_le] at hmul
  constructor <;> nlinarith [sq_nonneg (∫ ω, X ω ∂P + ∫ ω, Y ω ∂P),
    sq_nonneg (∫ ω, X ω ∂P - ∫ ω, Y ω ∂P)]

/-- Upper boundedness of `{cov[X, Y; Q] | Q ∈ credalConvexHull 𝓟}`. -/
theorem bddAbove_covariance_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    BddAbove ((fun P : Measure Ω ↦ cov[X, Y; P]) '' credalConvexHull 𝓟) := by
  obtain ⟨BX, hBX⟩ := hX.mem_credalConvexHull.2; obtain ⟨BY, hBY⟩ := hY.mem_credalConvexHull.2
  refine ⟨BX + BY, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only
  have := isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have h1 := (le_abs_self _).trans
    (abs_cov_le_half_sum_sq (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ))
  linarith [show ∫ ω, X ω ^ 2 ∂Q ≤ BX from hBX ⟨Q, hQ, rfl⟩,
    show ∫ ω, Y ω ^ 2 ∂Q ≤ BY from hBY ⟨Q, hQ, rfl⟩]

/-- Lower boundedness of `{cov[X, Y; Q] | Q ∈ credalConvexHull 𝓟}`. -/
theorem bddBelow_covariance_credalConvexHull {𝓟 : Set (Measure Ω)}
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    BddBelow ((fun P : Measure Ω ↦ cov[X, Y; P]) '' credalConvexHull 𝓟) := by
  obtain ⟨BX, hBX⟩ := hX.mem_credalConvexHull.2; obtain ⟨BY, hBY⟩ := hY.mem_credalConvexHull.2
  refine ⟨-(BX + BY), ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only
  have := isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have h1 := (neg_le_abs _).trans
    (abs_cov_le_half_sum_sq (hX.mem_credalConvexHull.1 Q hQ) (hY.mem_credalConvexHull.1 Q hQ))
  linarith [show ∫ ω, X ω ^ 2 ∂Q ≤ BX from hBX ⟨Q, hQ, rfl⟩,
    show ∫ ω, Y ω ^ 2 ∂Q ≤ BY from hBY ⟨Q, hQ, rfl⟩]

/-- **Covariance Envelope Theorem (upper covariance, `\label{prop_rt}` (1))**:
`upperCovariance 𝓟 X Y = sSup ((fun P ↦ cov[X, Y; P]) '' credalConvexHull 𝓟)`. -/
theorem upperCovariance_eq_sSup_credalConvexHull {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    upperCovariance 𝓟 X Y = sSup ((fun P : Measure Ω ↦ cov[X, Y; P]) '' credalConvexHull 𝓟) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  let S : Set (ℝ × ℝ × ℝ) :=
    (fun Q : Measure Ω ↦ (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q)) '' credalConvexHull 𝓟
  let MX : Set ℝ := meanUncertainty 𝓟 X
  let MY : Set ℝ := meanUncertainty 𝓟 Y
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨Q₁, hQ₁, rfl⟩ _ ⟨Q₂, hQ₂, rfl⟩ a b ha hb hab
    refine ⟨ENNReal.ofReal a • Q₁ + ENNReal.ofReal b • Q₂,
      convexComb_mem_credalConvexHull hQ₁ hQ₂ ha hb hab, ?_⟩
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · exact integral_binary_comb' ha hb (hco_X.integrable hco_prob hQ₁)
        (hco_X.integrable hco_prob hQ₂)
    · exact integral_binary_comb' ha hb (hco_Y.integrable hco_prob hQ₁)
        (hco_Y.integrable hco_prob hQ₂)
    · exact integral_binary_comb' ha hb (hco_X.integrable_mul hco_Y hQ₁)
        (hco_X.integrable_mul hco_Y hQ₂)
  let L : ℝ → (ℝ × ℝ × ℝ) → ℝ → ℝ := fun μ₂ p μ₁ ↦ -(p.2.2 - μ₂ * p.1 - μ₁ * p.2.1 + μ₁ * μ₂)
  have hL_eval : ∀ (μ₂ : ℝ) {Q : Measure Ω}, Q ∈ credalConvexHull 𝓟 → ∀ μ₁ : ℝ,
      L μ₂ (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q) μ₁ =
        -∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q := by
    intro μ₂ Q hQ μ₁; have := hco_prob Q hQ
    rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ) μ₁ μ₂,
      covariance_eq_sub (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    dsimp only [L]; simp only [Pi.mul_apply]; ring
  have hcov_bdd := bddAbove_covariance_credalConvexHull h𝓟_prob hX hY
  obtain ⟨Bcov, hBcov⟩ := hcov_bdd
  have hbdd_Q_sup : ∀ μ₂ : ℝ, BddAbove ((fun Q : Measure Ω ↦
      sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX)) '' credalConvexHull 𝓟) := by
    intro μ₂; refine ⟨Bcov, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; dsimp only; have := hco_prob Q hQ
    refine (csInf_le (bddBelow_slice_integral_sub_mul_sub h𝓟_ne h𝓟_prob hX hY hQ μ₂)
      ⟨∫ ω, X ω ∂Q, integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ,
        rfl⟩).trans ?_
    dsimp only; rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    simp only [sub_self, zero_mul, add_zero]; exact hBcov ⟨Q, hQ, rfl⟩
  have hslice_μ₂ : ∀ μ₂ : ℝ,
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' MX) =
        sSup ((fun Q : Measure Ω ↦
          sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX)) '' credalConvexHull 𝓟) := by
    intro μ₂
    have hbdd_below : ∀ μ₁ ∈ MX, BddBelow ((fun p ↦ L μ₂ p μ₁) '' S) := fun μ₁ _ ↦ by
      obtain ⟨B, hB⟩ := bddAbove_integral_sub_mul_sub hco_prob hco_X hco_Y μ₁ μ₂
      refine ⟨-B, ?_⟩; rintro _ ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩; dsimp only
      rw [hL_eval μ₂ hQ μ₁]; exact neg_le_neg (hB ⟨Q, hQ, rfl⟩)
    have hconv : ∀ μ₁ ∈ MX, ConvexOn ℝ S (fun p : ℝ × ℝ × ℝ ↦ L μ₂ p μ₁) := fun μ₁ _ ↦
      ⟨hS_conv, fun p₁ _ p₂ _ a b _ _ hab ↦ by
        dsimp only [L]; simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
          smul_eq_mul]; rw [show b = 1 - a by linarith]; exact le_of_eq (by ring)⟩
    have hconc : ∀ p ∈ S, ConcaveOn ℝ MX (fun μ₁ : ℝ ↦ L μ₂ p μ₁) := fun p _ ↦
      ⟨convex_meanUncertainty 𝓟 X, fun μ₁ _ μ₁' _ a b _ _ hab ↦ by
        dsimp only [L]; simp only [smul_eq_mul]; rw [show b = 1 - a by linarith]
        exact le_of_eq (by ring)⟩
    have hSion := Optimization.maximinValue_eq_minimaxValue_of_convexOn_concaveOn (hco_ne.image _)
      (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX) (isCompact_meanUncertainty 𝓟 X) hbdd_below
      (fun μ₁ _ ↦ (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ L μ₂ p μ₁).continuousOn) hconv
      (fun p _ ↦ (by fun_prop : Continuous fun μ₁ : ℝ ↦ L μ₂ p μ₁).continuousOn) hconc
    have hmaximin : GameTheory.maximinValue S MX (L μ₂) =
        -sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' MX) := by
      rw [GameTheory.maximinValue_def]
      have himg : (fun μ₁ ↦ sInf ((fun p ↦ L μ₂ p μ₁) '' S)) '' MX =
          (fun μ₁ ↦ -upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' MX := by
        refine Set.image_congr fun μ₁ _ ↦ ?_
        have himg_S : (fun p ↦ L μ₂ p μ₁) '' S =
            (fun Q : Measure Ω ↦ -∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' credalConvexHull 𝓟 := by
          simp only [S, Set.image_image]; exact Set.image_congr fun _ hQ ↦ hL_eval μ₂ hQ μ₁
        rw [himg_S,
          sInf_neg_image_eq' hco_ne (bddAbove_integral_sub_mul_sub hco_prob hco_X hco_Y μ₁ μ₂),
          ← upperExpectation_apply, upperExpectation_credalConvexHull_eq h𝓟_ne
          (fun P hP ↦ ((hX.sub_const h𝓟_prob μ₁).integrable_mul (hY.sub_const h𝓟_prob μ₂) hP))
          (bddAbove_integral_sub_mul_sub h𝓟_prob hX hY μ₁ μ₂)]
      have hbdd_MX : BddBelow ((fun μ₁ : ℝ ↦
          upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' MX) := by
        obtain ⟨P, hP⟩ := h𝓟_ne
        obtain ⟨B, hB⟩ := bddBelow_integral_sub_mul_sub h𝓟_prob hX hY (lowerMean 𝓟 X) μ₂
        refine ⟨B - (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - μ₂|, ?_⟩
        rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only; have := h𝓟_prob P hP
        refine le_trans ?_ (le_upperExpectation_of_mem
          (bddAbove_integral_sub_mul_sub h𝓟_prob hX hY μ₁ μ₂) hP)
        have hlow := hB ⟨P, hP, rfl⟩; dsimp only at hlow
        rw [integral_sub_mul_sub_eq_covariance_add (hX.1 P hP) (hY.1 P hP)] at hlow ⊢
        have h1 : (∫ ω, X ω ∂P - lowerMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) -
            (∫ ω, X ω ∂P - μ₁) * (∫ ω, Y ω ∂P - μ₂) =
            (μ₁ - lowerMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) := by ring
        have h2 : (μ₁ - lowerMean 𝓟 X) * (∫ ω, Y ω ∂P - μ₂) ≤
            (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - μ₂| :=
          (le_abs_self _).trans (by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (abs_le.mpr ⟨by linarith [hμ₁.1, hμ₁.2], by linarith [hμ₁.1, hμ₁.2]⟩)
              (abs_nonneg _))
        linarith
      rw [himg, sSup_neg_image_eq' (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX) hbdd_MX]
    have hminimax : GameTheory.minimaxValue S MX (L μ₂) =
        -sSup ((fun Q : Measure Ω ↦
          sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX)) '' credalConvexHull 𝓟) := by
      rw [GameTheory.minimaxValue_def]
      have himg : (fun p ↦ sSup ((fun μ₁ ↦ L μ₂ p μ₁) '' MX)) '' S =
          (fun Q : Measure Ω ↦
            -sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX)) ''
              credalConvexHull 𝓟 := by
        simp only [S, Set.image_image]; refine Set.image_congr fun Q hQ ↦ ?_
        have h_eq : (fun μ₁ ↦ L μ₂ (∫ ω, X ω ∂Q, ∫ ω, Y ω ∂Q, ∫ ω, X ω * Y ω ∂Q) μ₁) '' MX =
            (fun μ₁ : ℝ ↦ -∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX :=
          Set.image_congr fun μ₁ _ ↦ hL_eval μ₂ hQ μ₁
        rw [h_eq, sSup_neg_image_eq' (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX)
          (bddBelow_slice_integral_sub_mul_sub h𝓟_ne h𝓟_prob hX hY hQ μ₂)]
      rw [himg, sInf_neg_image_eq' hco_ne (hbdd_Q_sup μ₂)]
    exact neg_inj.mp (hmaximin.symm.trans (hSion.trans hminimax))
  have houter_eq : (fun μ₂ : ℝ ↦
      sInf ((fun μ₁ : ℝ ↦ upperExpectation 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' MX)) '' MY =
      (fun μ₂ : ℝ ↦ sSup ((fun Q : Measure Ω ↦
        sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX)) '' credalConvexHull 𝓟)) ''
        MY :=
    Set.image_congr fun μ₂ _ ↦ hslice_μ₂ μ₂
  rw [upperCovariance_apply, houter_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le ((nonempty_meanUncertainty h𝓟_ne h𝓟_prob hY).image _) fun _ ⟨μ₂, _, h⟩ ↦ h ▸ ?_
    refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h'⟩ ↦ h' ▸ ?_
    have := hco_prob Q hQ
    refine (csInf_le (bddBelow_slice_integral_sub_mul_sub h𝓟_ne h𝓟_prob hX hY hQ μ₂)
      ⟨∫ ω, X ω ∂Q, integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ,
        rfl⟩).trans ?_
    dsimp only; rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]
    simp only [sub_self, zero_mul, add_zero]
    exact le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY) ⟨Q, hQ, rfl⟩
  · refine csSup_le (hco_ne.image _) fun _ ⟨Q, hQ, h⟩ ↦ h ▸ ?_
    have := hco_prob Q hQ
    have hslice_eq : sInf ((fun μ₁ : ℝ ↦
        ∫ ω, (X ω - μ₁) * (Y ω - ∫ z, Y z ∂Q) ∂Q) '' MX) = cov[X, Y; Q] := by
      have hconst : (fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - ∫ z, Y z ∂Q) ∂Q) '' MX =
          {cov[X, Y; Q]} := by
        ext z; simp only [Set.mem_image, Set.mem_singleton_iff]; constructor
        · rintro ⟨μ₁, _, rfl⟩
          rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]; simp
        · rintro rfl; refine ⟨∫ ω, X ω ∂Q,
            integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hQ, ?_⟩
          rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 Q hQ) (hco_Y.1 Q hQ)]; simp
      rw [hconst, csInf_singleton]
    have houter_bdd : BddAbove ((fun μ₂ : ℝ ↦ sSup ((fun Q : Measure Ω ↦
        sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - μ₂) ∂Q) '' MX)) '' credalConvexHull 𝓟)) ''
        MY) := by
      refine ⟨Bcov, ?_⟩; rintro _ ⟨μ₂, _, rfl⟩
      refine csSup_le (hco_ne.image _) fun _ ⟨R, hR, h'⟩ ↦ h' ▸ ?_
      have := hco_prob R hR
      refine (csInf_le (bddBelow_slice_integral_sub_mul_sub h𝓟_ne h𝓟_prob hX hY hR μ₂)
        ⟨∫ ω, X ω ∂R, integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hX hR,
          rfl⟩).trans ?_
      dsimp only; rw [integral_sub_mul_sub_eq_covariance_add (hco_X.1 R hR) (hco_Y.1 R hR)]
      simp only [sub_self, zero_mul, add_zero]; exact hBcov ⟨R, hR, rfl⟩
    have h1 : cov[X, Y; Q] ≤ sSup ((fun R : Measure Ω ↦
        sInf ((fun μ₁ : ℝ ↦ ∫ ω, (X ω - μ₁) * (Y ω - ∫ z, Y z ∂Q) ∂R) '' MX)) ''
        credalConvexHull 𝓟) := by
      rw [← hslice_eq]; exact le_csSup (hbdd_Q_sup (∫ z, Y z ∂Q)) ⟨Q, hQ, rfl⟩
    exact h1.trans (le_csSup houter_bdd ⟨∫ z, Y z ∂Q,
      integral_mem_meanUncertainty_of_mem_credalConvexHull h𝓟_ne h𝓟_prob hY hQ, rfl⟩)

/-- **Covariance Envelope Theorem (lower covariance, `\label{prop_rt}` (2))**:
`lowerCovariance 𝓟 X Y = sInf ((fun P ↦ cov[X, Y; P]) '' credalConvexHull 𝓟)`. -/
theorem lowerCovariance_eq_sInf_credalConvexHull {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y = sInf ((fun P : Measure Ω ↦ cov[X, Y; P]) '' credalConvexHull 𝓟) := by
  have hco_ne := nonempty_credalConvexHull h𝓟_ne
  have hco_prob : ∀ Q ∈ credalConvexHull 𝓟, IsProbabilityMeasure Q :=
    fun _ hQ ↦ isProbabilityMeasure_of_mem_credalConvexHull h𝓟_prob hQ
  have hco_X := hX.mem_credalConvexHull; have hco_Y := hY.mem_credalConvexHull
  have hneg_mean : meanUncertainty 𝓟 (-X) = (fun μ ↦ -μ) '' meanUncertainty 𝓟 X := by
    ext μ; simp only [meanUncertainty_def, lowerMean_apply, upperMean_apply, Set.mem_Icc,
      Set.mem_image, lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne
        (hX.bddAbove_integral_neg h𝓟_prob),
      lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne
        (hX.neg.bddAbove_integral_neg h𝓟_prob), neg_neg]
    constructor
    · intro h; exact ⟨-μ, ⟨by linarith, by linarith⟩, neg_neg μ⟩
    · rintro ⟨μ₀, hμ₀, rfl⟩; exact ⟨by linarith, by linarith⟩
  have hrel : lowerCovariance 𝓟 X Y = -upperCovariance 𝓟 (-X) Y := by
    rw [lowerCovariance_apply, upperCovariance_apply, hneg_mean]
    have houter : (fun μ₂ : ℝ ↦ sSup ((fun μ₁ : ℝ ↦
        lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) '' meanUncertainty 𝓟 X)) ''
        meanUncertainty 𝓟 Y =
        (fun μ₂ : ℝ ↦ -sInf ((fun μ₁' : ℝ ↦
          upperExpectation 𝓟 (fun ω ↦ ((-X) ω - μ₁') * (Y ω - μ₂))) ''
          ((fun μ ↦ -μ) '' meanUncertainty 𝓟 X))) '' meanUncertainty 𝓟 Y := by
      refine Set.image_congr fun μ₂ _ ↦ ?_
      have hinner : (fun μ₁ : ℝ ↦ lowerExpectationMeasure 𝓟 (fun ω ↦ (X ω - μ₁) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X =
          (fun μ₁ : ℝ ↦ -upperExpectation 𝓟 (fun ω ↦ ((-X) ω - (-μ₁)) * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 X := by
        refine Set.image_congr fun μ₁ _ ↦ ?_
        rw [lowerExpectationMeasure_eq_neg_upperExpectation_neg h𝓟_ne (by
          convert bddAbove_integral_sub_mul_sub h𝓟_prob hX.neg hY (-μ₁) μ₂ using 4 with P ω
          simp only [Pi.neg_apply]; ring)]
        congr 2; ext ω; simp only [Pi.neg_apply]; ring
      have hbdd_inner : BddBelow ((fun μ₁ : ℝ ↦
          upperExpectation 𝓟 (fun ω ↦ ((-X) ω - (-μ₁)) * (Y ω - μ₂))) '' meanUncertainty 𝓟 X) := by
        obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
        obtain ⟨B, hB⟩ := bddBelow_integral_sub_mul_sub h𝓟_prob hX.neg hY (-lowerMean 𝓟 X) μ₂
        refine ⟨B - (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - μ₂|, ?_⟩
        rintro _ ⟨μ₁, hμ₁, rfl⟩; dsimp only
        refine le_trans ?_ (le_upperExpectation_of_mem
          (bddAbove_integral_sub_mul_sub h𝓟_prob hX.neg hY (-μ₁) μ₂) hP)
        have hlow := hB ⟨P, hP, rfl⟩; dsimp only at hlow
        rw [integral_sub_mul_sub_eq_covariance_add (hX.neg.1 P hP) (hY.1 P hP)] at hlow ⊢
        have hbound : |-μ₁ - (-lowerMean 𝓟 X)| ≤ upperMean 𝓟 X - lowerMean 𝓟 X := by
          rw [abs_le]; constructor <;> linarith [hμ₁.1, hμ₁.2]
        have h1 : (∫ ω, (-X) ω ∂P - (-lowerMean 𝓟 X)) * (∫ ω, Y ω ∂P - μ₂) -
            (∫ ω, (-X) ω ∂P - (-μ₁)) * (∫ ω, Y ω ∂P - μ₂) =
            (-μ₁ - (-lowerMean 𝓟 X)) * (∫ ω, Y ω ∂P - μ₂) := by ring
        have h2 : (-μ₁ - (-lowerMean 𝓟 X)) * (∫ ω, Y ω ∂P - μ₂) ≤
            (upperMean 𝓟 X - lowerMean 𝓟 X) * |∫ ω, Y ω ∂P - μ₂| :=
          (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _))
        linarith
      rw [hinner, sSup_neg_image_eq' (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hX) hbdd_inner,
        Set.image_image]
    have hbdd_outer : BddAbove ((fun μ₂ : ℝ ↦ sInf ((fun μ₁' : ℝ ↦
        upperExpectation 𝓟 (fun ω ↦ ((-X) ω - μ₁') * (Y ω - μ₂))) ''
        ((fun μ ↦ -μ) '' meanUncertainty 𝓟 X))) '' meanUncertainty 𝓟 Y) := by
      rw [← hneg_mean]
      obtain ⟨Bcov, hBcov⟩ := bddAbove_covariance_credalConvexHull h𝓟_prob hX.neg hY
      refine ⟨Bcov + (upperMean 𝓟 (-X) - lowerMean 𝓟 (-X)) *
        (upperMean 𝓟 Y - lowerMean 𝓟 Y), ?_⟩
      rintro _ ⟨μ₂, hμ₂, rfl⟩; dsimp only
      obtain ⟨P, hP⟩ := h𝓟_ne; have := h𝓟_prob P hP
      have hslice_bdd : BddBelow ((fun μ₁' : ℝ ↦
          upperExpectation 𝓟 (fun ω ↦ ((-X) ω - μ₁') * (Y ω - μ₂))) ''
          meanUncertainty 𝓟 (-X)) := by
        refine ⟨cov[-X, Y; P] - (upperMean 𝓟 (-X) - lowerMean 𝓟 (-X)) * |∫ ω, Y ω ∂P - μ₂|, ?_⟩
        rintro _ ⟨μ₁', hμ₁', rfl⟩; dsimp only
        refine le_trans ?_ (le_upperExpectation_of_mem
          (bddAbove_integral_sub_mul_sub h𝓟_prob hX.neg hY μ₁' μ₂) hP)
        rw [integral_sub_mul_sub_eq_covariance_add (hX.neg.1 P hP) (hY.1 P hP)]
        have hXm := integral_mem_meanUncertainty h𝓟_prob hX.neg hP
        have hb1 : |∫ ω, (-X) ω ∂P - μ₁'| ≤ upperMean 𝓟 (-X) - lowerMean 𝓟 (-X) := by
          rw [abs_le]; constructor <;> linarith [hXm.1, hXm.2, hμ₁'.1, hμ₁'.2]
        have hprod : -(∫ ω, (-X) ω ∂P - μ₁') * (∫ ω, Y ω ∂P - μ₂) ≤
            (upperMean 𝓟 (-X) - lowerMean 𝓟 (-X)) * |∫ ω, Y ω ∂P - μ₂| :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
        linarith
      have hu_mem : upperMean 𝓟 (-X) ∈ meanUncertainty 𝓟 (-X) :=
        right_mem_Icc.mpr (Set.nonempty_Icc.mp ⟨_, integral_mem_meanUncertainty h𝓟_prob hX.neg hP⟩)
      refine (csInf_le hslice_bdd ⟨upperMean 𝓟 (-X), hu_mem, rfl⟩).trans ?_
      dsimp only; rw [upperExpectation_apply]
      refine csSup_le (Set.Nonempty.image _ ⟨P, hP⟩) ?_
      rintro _ ⟨P', hP', h⟩; subst h; dsimp only; have := h𝓟_prob P' hP'
      rw [integral_sub_mul_sub_eq_covariance_add (hX.neg.1 P' hP') (hY.1 P' hP')]
      have hXm := integral_mem_meanUncertainty h𝓟_prob hX.neg hP'
      have hYm := integral_mem_meanUncertainty h𝓟_prob hY hP'
      have hb1 : |∫ ω, (-X) ω ∂P' - upperMean 𝓟 (-X)| ≤
          upperMean 𝓟 (-X) - lowerMean 𝓟 (-X) := by
        rw [abs_le]; constructor <;> linarith [hXm.1, hXm.2]
      have hb2 : |∫ ω, Y ω ∂P' - μ₂| ≤ upperMean 𝓟 Y - lowerMean 𝓟 Y := by
        rw [abs_le]; constructor <;> linarith [hYm.1, hYm.2, hμ₂.1, hμ₂.2]
      have hprod : (∫ ω, (-X) ω ∂P' - upperMean 𝓟 (-X)) * (∫ ω, Y ω ∂P' - μ₂) ≤
          (upperMean 𝓟 (-X) - lowerMean 𝓟 (-X)) * (upperMean 𝓟 Y - lowerMean 𝓟 Y) :=
        (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith [hXm.1, hXm.2]))
      linarith [hBcov ⟨P', subset_credalConvexHull 𝓟 hP', rfl⟩]
    rw [houter, sInf_neg_image_eq' (nonempty_meanUncertainty h𝓟_ne h𝓟_prob hY) hbdd_outer,
      ← hneg_mean]
  rw [hrel, upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX.neg hY]
  have hcov_neg : (fun Q : Measure Ω ↦ cov[-X, Y; Q]) '' credalConvexHull 𝓟 =
      (fun Q : Measure Ω ↦ -cov[X, Y; Q]) '' credalConvexHull 𝓟 :=
    Set.image_congr fun Q _ ↦ covariance_neg_left
  rw [hcov_neg, sSup_neg_image_eq' hco_ne (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY),
    neg_neg]

/-- Lower covariance never exceeds upper covariance. -/
theorem lowerCovariance_le_upperCovariance {𝓟 : Set (Measure Ω)} (h𝓟_ne : 𝓟.Nonempty)
    (h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) {X Y : Ω → ℝ}
    (hX : HasFiniteUpperSqMoment 𝓟 X) (hY : HasFiniteUpperSqMoment 𝓟 Y) :
    lowerCovariance 𝓟 X Y ≤ upperCovariance 𝓟 X Y := by
  rw [lowerCovariance_eq_sInf_credalConvexHull h𝓟_ne h𝓟_prob hX hY,
    upperCovariance_eq_sSup_credalConvexHull h𝓟_ne h𝓟_prob hX hY]
  obtain ⟨P, hP⟩ := h𝓟_ne
  exact (csInf_le (bddBelow_covariance_credalConvexHull h𝓟_prob hX hY)
    ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩).trans
    (le_csSup (bddAbove_covariance_credalConvexHull h𝓟_prob hX hY)
      ⟨P, subset_credalConvexHull 𝓟 hP, rfl⟩)


end CovarianceEnvelopeAndCalculus

end Papers.arxiv_2402_17462
