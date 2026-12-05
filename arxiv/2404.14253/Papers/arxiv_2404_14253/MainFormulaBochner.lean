module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.RotationalReduction

public import Papers.arxiv_2404_14253.MainFormulaPrep
public import Papers.arxiv_2404_14253.MainFormula

/-!
# Section 4.1: Bochner Formulation of Theorem 4.1 and Ball-Weight Identity

Formalization of Theorem 4.1 (`\label{ThmGeneral}`, `\eqref{eq:defJ}`, `\eqref{eq:Ddef}`,
`EmilMarkusChristoph.tex:390–413`) and its complete proof in Section 7.1
(`EmilMarkusChristoph.tex:886–1284`), including the Gamma/sphere-area telescoping identity
`\eqref{eq:!!!const}` (`bpInterConst_mul_ratajAxisConst_eq_bpConst`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory
open scoped ENNReal InnerProductSpace EuclideanSpace.AffineGrassmannian



/-! ### 4. Bochner `ℝ`-Valued Formulations and Non-Degenerate Witness -/

section MainTheoremBochner

private lemma stronglyMeasurable_jhWeight (n q : ℕ) {H_I : ℝ → ℝ} (hH_I : Measurable H_I) :
    StronglyMeasurable (jhWeight n q H_I) := by
  have heq : jhWeight n q H_I = fun r : ℝ ↦
      ∫ z : ℝ, H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
      ∂(volume.restrict (Set.Ioc 0 1)) := by
    funext r
    rw [jhWeight_apply, intervalIntegral.integral_of_le zero_le_one]
  rw [heq]
  have hjoint : StronglyMeasurable fun p : ℝ × ℝ ↦
      H_I (p.1 * p.2) * p.2 ^ q * (1 - p.2 ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1) :=
    (((hH_I.comp (measurable_fst.mul measurable_snd)).mul (measurable_snd.pow_const q)).mul
      ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const _)).stronglyMeasurable
  have : Fact (volume (Set.Ioc (0 : ℝ) 1) < ⊤) := ⟨by rw [Real.volume_Ioc]; norm_num⟩
  exact hjoint.integral_prod_right'

private lemma jhWeightENNReal_ofReal_eq_of_nonneg {n q : ℕ} {H_I : ℝ → ℝ}
    (hH_I : Measurable H_I) (hH_nn : ∀ r : ℝ, 0 ≤ H_I r) {r : ℝ}
    (hlt : jhWeightENNReal n q (fun x ↦ ENNReal.ofReal (H_I x)) r < ⊤) :
    IntegrableOn (fun z : ℝ ↦ H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))
      (Set.Ioo 0 1) ∧
    jhWeightENNReal n q (fun x ↦ ENNReal.ofReal (H_I x)) r =
      ENNReal.ofReal (jhWeight n q H_I r) := by
  let φ : ℝ → ℝ := fun z ↦ H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
  have hφ_m : Measurable φ :=
    ((hH_I.comp (measurable_const.mul measurable_id)).mul (measurable_id.pow_const q)).mul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)
  have hφ_nn : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ φ z := by
    intro z hz
    exact mul_nonneg (mul_nonneg (hH_nn _) (pow_nonneg hz.1.le q))
      (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)
  have hφ_enorm : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      (‖φ z‖ₑ : ℝ≥0∞) = ENNReal.ofReal (H_I (r * z)) *
        ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by
    intro z hz
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hφ_nn z hz)]
    dsimp only [φ]
    rw [mul_assoc, ENNReal.ofReal_mul (hH_nn _)]
  have h_enorm_lt : (∫⁻ z in Set.Ioo (0 : ℝ) 1, (‖φ z‖ₑ : ℝ≥0∞) ∂volume) < ⊤ := by
    rw [setLIntegral_congr_fun measurableSet_Ioo hφ_enorm]
    rw [jhWeightENNReal_apply] at hlt
    exact hlt
  have hint : IntegrableOn φ (Set.Ioo 0 1) := ⟨hφ_m.aestronglyMeasurable, h_enorm_lt⟩
  refine ⟨hint, ?_⟩
  rw [jhWeightENNReal_apply, jhWeight_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hφ_nn)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  dsimp only [φ]
  rw [mul_assoc, ENNReal.ofReal_mul (hH_nn _)]

private lemma theorem_general_nonneg {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {H : AffineGrassmannian n (n - q + γ) → ℝ} {H_I : ℝ → ℝ}
    (hH_meas : Measurable H_I) (hH_nn : ∀ r : ℝ, 0 ≤ H_I r)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian n γ → ℝ} (hf : Measurable f) (hf_nn : ∀ E, 0 ≤ f E)
    (h_int : Integrable (Function.uncurry fun (L : Grassmannian n q)
      (E : AffineGrassmannian n (n - q + γ)) ↦
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) (by omega)))) :
    Integrable (fun E : AffineGrassmannian n γ ↦
      f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ)) *
        jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
      (AffineGrassmannian.measure n γ (by omega)) ∧
    (∫ L : Grassmannian n q,
      ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    bpConst n q γ *
      ∫ E : AffineGrassmannian n γ,
        f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ)) *
          jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let νG := Grassmannian.probMeasure n q hqn.le
  let μp := AffineGrassmannian.measure n (n - q + γ) hpn
  let μγ := AffineGrassmannian.measure n γ hγn
  have hH_nn_E : ∀ E, 0 ≤ H E := fun E ↦ hH_eq E ▸ hH_nn _
  let fE : AffineGrassmannian n γ → ℝ≥0∞ := fun E ↦ ENNReal.ofReal (f E)
  let HIE : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (H_I r)
  let HE : AffineGrassmannian n (n - q + γ) → ℝ≥0∞ := fun E ↦ ENNReal.ofReal (H E)
  have hfE_m : Measurable fE := ENNReal.measurable_ofReal.comp hf
  have hHIE_m : Measurable HIE := ENNReal.measurable_ofReal.comp hH_meas
  have hHE_eq : ∀ E, HE E = HIE (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
    fun E ↦ congrArg ENNReal.ofReal (hH_eq E)
  have h_lin := theorem_general_lintegral hn hq1 hqn hγq hHIE_m hHE_eq hfE_m
  have h_lhs_enorm :
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          fE (AffineGrassmannian.interLinear hγn E L) * HE E ∂μp ∂νG) =
      ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
        (‖f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2‖ₑ : ℝ≥0∞) ∂(νG.prod μp) := by
    have hm_en : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        (‖f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2‖ₑ : ℝ≥0∞) := by
      have heq_p : (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          (‖f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2‖ₑ : ℝ≥0∞)) =
          fun p ↦ ENNReal.ofReal (f (AffineGrassmannian.interLinear hγn p.2 p.1) *
            H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (p.2 : Set _))) := by
        funext p
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hf_nn _) (hH_nn_E _)), hH_eq p.2]
      rw [heq_p]
      exact ENNReal.measurable_ofReal.comp ((hf.comp
        ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
          measurable_swap)).mul ((hH_meas.comp
          (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable).comp
          measurable_snd))
    rw [lintegral_prod _ hm_en.aemeasurable]
    refine lintegral_congr fun L ↦ lintegral_congr fun E ↦ ?_
    dsimp only [fE, HE]
    rw [← ENNReal.ofReal_mul (hf_nn _), Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (mul_nonneg (hf_nn _) (hH_nn_E _))]
  have h_lhs_lt :
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          fE (AffineGrassmannian.interLinear hγn E L) * HE E ∂μp ∂νG) < ⊤ := by
    rw [h_lhs_enorm]
    exact h_int.2
  have h_rhs_lt :
      (∫⁻ E : AffineGrassmannian n γ,
        fE E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q HIE
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ) < ⊤ := by
    change (∫⁻ L : Grassmannian n q,
      ∫⁻ E : AffineGrassmannian n (n - q + γ),
        fE (AffineGrassmannian.interLinear hγn E L) * HE E ∂μp ∂νG) =
      ENNReal.ofReal (bpConst n q γ) *
        ∫⁻ E : AffineGrassmannian n γ,
          fE E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) *
            jhWeightENNReal n q HIE
              (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ at h_lin
    rw [h_lin] at h_lhs_lt
    have hbp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (bpConst n q γ) :=
      ENNReal.ofReal_pos.mpr (bpConst_pos hqn hγq)
    by_contra h_not_lt
    rw [not_lt, top_le_iff] at h_not_lt
    rw [h_not_lt, ENNReal.mul_top hbp_pos.ne'] at h_lhs_lt
    exact (lt_irrefl ⊤) h_lhs_lt
  let rhsFun : AffineGrassmannian n γ → ℝ := fun E ↦
    f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
        (-((n - q : ℕ) : ℝ)) *
      jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
  have hrhsFun_m : Measurable rhsFun :=
    (hf.mul ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ)))).mul
      ((stronglyMeasurable_jhWeight n q hH_meas).measurable.comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  have hjh_nn : ∀ r : ℝ, 0 ≤ jhWeight n q H_I r := by
    intro r
    rw [jhWeight_apply]
    refine intervalIntegral.integral_nonneg zero_le_one fun z hz ↦ ?_
    exact mul_nonneg (mul_nonneg (hH_nn _) (pow_nonneg hz.1 q))
      (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)
  have hrhsFun_nn : ∀ E : AffineGrassmannian n γ, 0 ≤ rhsFun E := fun E ↦
    mul_nonneg (mul_nonneg (hf_nn E)
      (Real.rpow_nonneg Metric.infDist_nonneg _)) (hjh_nn _)
  have hm_lin_E : Measurable fun E : AffineGrassmannian n γ ↦
      fE E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ))) *
        jhWeightENNReal n q HIE
          (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
    (hfE_m.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
      ((measurable_jhWeightENNReal n q hHIE_m).comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  have hae_fin := ae_lt_top hm_lin_E h_rhs_lt.ne
  have hae_pos := AffineGrassmannian.ae_infDist_pos (by omega : γ < n)
  have hae_eq :
      (fun E : AffineGrassmannian n γ ↦
        fE E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q HIE
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))) =ᵐ[μγ]
      fun E : AffineGrassmannian n γ ↦ (‖rhsFun E‖ₑ : ℝ≥0∞) := by
    filter_upwards [hae_fin, hae_pos] with E hE_lt hE_pos
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hrhsFun_nn E)]
    by_cases hf0 : f E = 0
    · simp [fE, rhsFun, hf0]
    · have hf_pos : 0 < f E := lt_of_le_of_ne (hf_nn E) (Ne.symm hf0)
      have hd_pos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ)) := Real.rpow_pos_of_pos hE_pos _
      have hjh_lt : jhWeightENNReal n q HIE
          (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) < ⊤ := by
        by_contra h_not
        rw [not_lt, top_le_iff] at h_not
        have h1 : (0 : ℝ≥0∞) < fE E * ENNReal.ofReal
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hf_pos).ne'
            (ENNReal.ofReal_pos.mpr hd_pos).ne'
        rw [h_not, ENNReal.mul_top h1.ne'] at hE_lt
        exact (lt_irrefl ⊤) hE_lt
      have hjh_eq := (jhWeightENNReal_ofReal_eq_of_nonneg hH_meas hH_nn hjh_lt).2
      dsimp only [fE, rhsFun]
      rw [hjh_eq, ← ENNReal.ofReal_mul (hf_nn E),
        ← ENNReal.ofReal_mul (mul_nonneg (hf_nn E) (Real.rpow_nonneg hE_pos.le _))]
  have hint_rhs : Integrable rhsFun μγ := by
    refine ⟨hrhsFun_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_congr_ae hae_eq]
    exact h_rhs_lt
  refine ⟨hint_rhs, ?_⟩
  have h_lhs_boch :
      ENNReal.ofReal (∫ L : Grassmannian n q,
        ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E ∂μp ∂νG) =
      ∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          fE (AffineGrassmannian.interLinear hγn E L) * HE E ∂μp ∂νG := by
    have h_int' : Integrable (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2) (νG.prod μp) := h_int
    have h1 : (∫ L : Grassmannian n q,
        ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E ∂μp ∂νG) =
        ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2 ∂(νG.prod μp) :=
      (integral_prod _ h_int').symm
    have hnn_prod : 0 ≤ᵐ[νG.prod μp]
        fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2 :=
      Filter.Eventually.of_forall fun p ↦ mul_nonneg (hf_nn _) (hH_nn_E _)
    rw [h1, ofReal_integral_eq_lintegral_ofReal h_int' hnn_prod, h_lhs_enorm]
    refine lintegral_congr fun p ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hf_nn _) (hH_nn_E _))]
  have h_rhs_boch :
      ENNReal.ofReal (bpConst n q γ * ∫ E : AffineGrassmannian n γ, rhsFun E ∂μγ) =
      ENNReal.ofReal (bpConst n q γ) *
        ∫⁻ E : AffineGrassmannian n γ,
          fE E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) *
            jhWeightENNReal n q HIE
              (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ := by
    rw [ENNReal.ofReal_mul (bpConst_pos hqn hγq).le,
      ofReal_integral_eq_lintegral_ofReal hint_rhs (Filter.Eventually.of_forall hrhsFun_nn),
      lintegral_congr_ae hae_eq]
    congr 1
    refine lintegral_congr fun E ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hrhsFun_nn E)]
  have h_ofReal_eq :
      ENNReal.ofReal (∫ L : Grassmannian n q,
        ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E ∂μp ∂νG) =
      ENNReal.ofReal (bpConst n q γ * ∫ E : AffineGrassmannian n γ, rhsFun E ∂μγ) := by
    rw [h_lhs_boch, h_rhs_boch, h_lin]
  have h_nn_lhs_int : 0 ≤ ∫ L : Grassmannian n q,
      ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) * H E ∂μp ∂νG :=
    integral_nonneg fun L ↦ integral_nonneg fun E ↦ mul_nonneg (hf_nn _) (hH_nn_E _)
  have h_nn_rhs_int : 0 ≤ bpConst n q γ * ∫ E : AffineGrassmannian n γ, rhsFun E ∂μγ :=
    mul_nonneg (bpConst_pos hqn hγq).le (integral_nonneg hrhsFun_nn)
  exact (ENNReal.ofReal_eq_ofReal_iff h_nn_lhs_int h_nn_rhs_int).mp h_ofReal_eq

/-- Integrability of the RHS integrand in Theorem 4.1 (`\label{ThmGeneral}`) deduced from
product integrability of the LHS integrand. -/
theorem integrable_jhWeight_mul_of_integrable_interLinear {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ} {H_I : ℝ → ℝ}
    (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian n γ → ℝ} (hf : Measurable f)
    (h_int : Integrable (Function.uncurry fun (L : Grassmannian n q)
      (E : AffineGrassmannian n (n - q + γ)) ↦
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) (by omega)))) :
    Integrable (fun E : AffineGrassmannian n γ ↦
      f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ)) *
        jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
      (AffineGrassmannian.measure n γ (by omega)) := by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let af : AffineGrassmannian n γ → ℝ := fun E ↦ |f E|
  let aHI : ℝ → ℝ := fun r ↦ |H_I r|
  let aH : AffineGrassmannian n (n - q + γ) → ℝ := fun E ↦ |H E|
  have haf_m : Measurable af := continuous_abs.measurable.comp hf
  have haHI_m : Measurable aHI := continuous_abs.measurable.comp hH_meas
  have haH_eq : ∀ E, aH E = aHI (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
    fun E ↦ congrArg abs (hH_eq E)
  have ha_int : Integrable (Function.uncurry fun (L : Grassmannian n q)
      (E : AffineGrassmannian n (n - q + γ)) ↦
        af (AffineGrassmannian.interLinear hγn E L) * aH E)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) hpn)) := by
    refine h_int.abs.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, af, aH]
    rw [abs_mul]
  have hint_abs := (theorem_general_nonneg hn hq1 hqn hγq haHI_m (fun _ ↦ abs_nonneg _) haH_eq
    haf_m (fun _ ↦ abs_nonneg _) ha_int).1
  have hm_rhs : Measurable fun E : AffineGrassmannian n γ ↦
      f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ)) *
        jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
    (hf.mul ((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ)))).mul
      ((stronglyMeasurable_jhWeight n q hH_meas).measurable.comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  refine hint_abs.mono hm_rhs.aestronglyMeasurable (Filter.Eventually.of_forall fun E ↦ ?_)
  dsimp only [af, aHI]
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg Metric.infDist_nonneg _), Real.norm_of_nonneg (by
      refine mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg Metric.infDist_nonneg _)) ?_
      rw [jhWeight_apply]
      exact intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hz.1 q))
          (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _))]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg Metric.infDist_nonneg _))
  rw [jhWeight_apply, jhWeight_apply]
  by_cases h_int_z : IntervalIntegrable
      (fun z : ℝ ↦ H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) * z) *
        z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) volume 0 1
  · have hle_z := intervalIntegral.abs_integral_le_integral_abs (μ := volume) zero_le_one
      (f := fun z : ℝ ↦ H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) * z) *
        z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))
    refine hle_z.trans_eq ?_
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := by simpa using hz
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hz'.1 q),
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz'.1, hz'.2])) _)]
  · have h0' : (∫ z in (0 : ℝ)..1,
        H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) * z) *
          z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) = 0 :=
      intervalIntegral.integral_undef h_int_z
    rw [h0', abs_zero]
    exact intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hz.1 q))
        (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)

/-- **Theorem 4.1 (`\label{ThmGeneral}`, `EmilMarkusChristoph.tex:390–413`) — Bochner `ℝ`-Valued
Formulation**:
For $n \ge 2$, $1 \le q < n$, $0 \le \gamma < q$, $H(E) = H_I(\mathrm{dist}(0, E))$ with Borel
measurable radial profile $H_I : \mathbb{R} \to \mathbb{R}$, and Borel measurable
$f : A(n, \gamma) \to \mathbb{R}$ such that $(L, E) \mapsto f(E \cap L)\,H(E)$ is
$(\nu_q \otimes \mu_{n - q + \gamma})$-integrable,
$$\int_{G(n, q)} \int_{A(n, n - q + \gamma)} f(E \cap L)\, H(E)\, d\mu_{n - q + \gamma}(E)\,
    d\nu_q(L)
  = D(n, q, \gamma) \int_{A(n, \gamma)} f(E)\, \mathrm{dist}(0, E)^{-(n - q)}\,
    J_H(\mathrm{dist}(0, E))\, d\mu_\gamma(E).$$ -/
theorem theorem_general {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ} {H_I : ℝ → ℝ}
    (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian n γ → ℝ} (hf : Measurable f)
    (h_int : Integrable (Function.uncurry fun (L : Grassmannian n q)
      (E : AffineGrassmannian n (n - q + γ)) ↦
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) (by omega)))) :
    (∫ L : Grassmannian n q,
      ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    bpConst n q γ *
      ∫ E : AffineGrassmannian n γ,
        f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ)) *
          jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  let νG := Grassmannian.probMeasure n q hqn.le
  let μp := AffineGrassmannian.measure n (n - q + γ) hpn
  let μγ := AffineGrassmannian.measure n γ hγn
  let fP : AffineGrassmannian n γ → ℝ := fun E ↦ max (f E) 0
  let fN : AffineGrassmannian n γ → ℝ := fun E ↦ max (-f E) 0
  let HIP : ℝ → ℝ := fun r ↦ max (H_I r) 0
  let HIN : ℝ → ℝ := fun r ↦ max (-H_I r) 0
  let HP : AffineGrassmannian n (n - q + γ) → ℝ := fun E ↦
    HIP (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
  let HN : AffineGrassmannian n (n - q + γ) → ℝ := fun E ↦
    HIN (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
  have hfP_m : Measurable fP := hf.max measurable_const
  have hfN_m : Measurable fN := hf.neg.max measurable_const
  have hHIP_m : Measurable HIP := hH_meas.max measurable_const
  have hHIN_m : Measurable HIN := hH_meas.neg.max measurable_const
  have hHP_eq : ∀ E, HP E = max (H E) 0 := fun E ↦ by rw [hH_eq E]
  have hHN_eq : ∀ E, HN E = max (-H E) 0 := fun E ↦ by rw [hH_eq E]
  have mk_int : ∀ (f₀ : AffineGrassmannian n γ → ℝ) (H₀ : AffineGrassmannian n (n - q + γ) → ℝ),
      Measurable f₀ → Measurable H₀ →
      (∀ E, |f₀ E| ≤ |f E|) → (∀ E, |H₀ E| ≤ |H E|) →
      Integrable (Function.uncurry fun (L : Grassmannian n q)
        (E : AffineGrassmannian n (n - q + γ)) ↦
          f₀ (AffineGrassmannian.interLinear hγn E L) * H₀ E) (νG.prod μp) := by
    intro f₀ H₀ hf₀_m hH₀_m hbf hbH
    have hm : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        f₀ (AffineGrassmannian.interLinear hγn p.2 p.1) * H₀ p.2 :=
      (hf₀_m.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
        hγn (by omega)).comp measurable_swap)).mul (hH₀_m.comp measurable_snd)
    refine h_int.mono hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (hbf _) (hbH _) (abs_nonneg _) (abs_nonneg _)
  have hHP_m : Measurable HP :=
    hHIP_m.comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  have hHN_m : Measurable HN :=
    hHIN_m.comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  have hbfP : ∀ E, |fP E| ≤ |f E| := fun E ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hbfN : ∀ E, |fN E| ≤ |f E| := fun E ↦ by
    rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hbHP : ∀ E, |HP E| ≤ |H E| := fun E ↦ by
    rw [hHP_eq E, abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hbHN : ∀ E, |HN E| ≤ |H E| := fun E ↦ by
    rw [hHN_eq E, abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hPP := theorem_general_nonneg hn hq1 hqn hγq hHIP_m (fun _ ↦ le_max_right _ _)
    (fun _ ↦ rfl) hfP_m (fun _ ↦ le_max_right _ _) (mk_int fP HP hfP_m hHP_m hbfP hbHP)
  have hNN := theorem_general_nonneg hn hq1 hqn hγq hHIN_m (fun _ ↦ le_max_right _ _)
    (fun _ ↦ rfl) hfN_m (fun _ ↦ le_max_right _ _) (mk_int fN HN hfN_m hHN_m hbfN hbHN)
  have hPN := theorem_general_nonneg hn hq1 hqn hγq hHIN_m (fun _ ↦ le_max_right _ _)
    (fun _ ↦ rfl) hfP_m (fun _ ↦ le_max_right _ _) (mk_int fP HN hfP_m hHN_m hbfP hbHN)
  have hNP := theorem_general_nonneg hn hq1 hqn hγq hHIP_m (fun _ ↦ le_max_right _ _)
    (fun _ ↦ rfl) hfN_m (fun _ ↦ le_max_right _ _) (mk_int fN HP hfN_m hHP_m hbfN hbHP)
  have h_lhs_split :
      (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) * H E ∂μp ∂νG) =
      ((∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          fP (AffineGrassmannian.interLinear hγn E L) * HP E ∂μp ∂νG) +
        (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          fN (AffineGrassmannian.interLinear hγn E L) * HN E ∂μp ∂νG)) -
      ((∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          fP (AffineGrassmannian.interLinear hγn E L) * HN E ∂μp ∂νG) +
        (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          fN (AffineGrassmannian.interLinear hγn E L) * HP E ∂μp ∂νG)) := by
    have h_int_PP := mk_int fP HP hfP_m hHP_m hbfP hbHP
    have h_int_NN := mk_int fN HN hfN_m hHN_m hbfN hbHN
    have h_int_PN := mk_int fP HN hfP_m hHN_m hbfP hbHN
    have h_int_NP := mk_int fN HP hfN_m hHP_m hbfN hbHP
    have h_int' : Integrable (Function.uncurry fun (L : Grassmannian n q)
        (E : AffineGrassmannian n (n - q + γ)) ↦
          f (AffineGrassmannian.interLinear hγn E L) * H E) (νG.prod μp) := h_int
    have hi0 := integral_prod _ h_int'
    have hiPP := integral_prod _ h_int_PP
    have hiNN := integral_prod _ h_int_NN
    have hiPN := integral_prod _ h_int_PN
    have hiNP := integral_prod _ h_int_NP
    dsimp only [Function.uncurry] at hi0 hiPP hiNN hiPN hiNP
    have hadd1 := integral_add h_int_PP h_int_NN
    have hadd2 := integral_add h_int_PN h_int_NP
    have hsub := integral_sub (h_int_PP.add h_int_NN) (h_int_PN.add h_int_NP)
    dsimp only [Function.uncurry, Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hsub
    rw [← hi0, ← hiPP, ← hiNN, ← hiPN, ← hiNP, ← hadd1, ← hadd2, ← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, Pi.add_apply, Pi.sub_apply]
    have hf_eq : f (AffineGrassmannian.interLinear hγn p.2 p.1) =
        fP (AffineGrassmannian.interLinear hγn p.2 p.1) -
          fN (AffineGrassmannian.interLinear hγn p.2 p.1) :=
      (max_zero_sub_max_neg_zero_eq_self _).symm
    have hH_eq' : H p.2 = HP p.2 - HN p.2 := by
      rw [hHP_eq p.2, hHN_eq p.2, max_zero_sub_max_neg_zero_eq_self]
    rw [hf_eq, hH_eq']
    ring
  have ha_int_rhs := integrable_jhWeight_mul_of_integrable_interLinear
    hn hq1 hqn hγq hH_meas hH_eq hf h_int
  have ha_rhs_lt :
      (∫⁻ E : AffineGrassmannian n γ,
        ENNReal.ofReal |f E| *
          ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q (fun x ↦ ENNReal.ofReal |H_I x|)
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ) < ⊤ := by
    have haHI_m : Measurable (fun x : ℝ ↦ ENNReal.ofReal |H_I x|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas)
    have haH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
        ENNReal.ofReal |H E| =
          ENNReal.ofReal |H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))| :=
      fun E ↦ congrArg (fun x ↦ ENNReal.ofReal |x|) (hH_eq E)
    have hlin := theorem_general_lintegral hn hq1 hqn hγq haHI_m haH_eq
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf))
    have hlhs_lt :
        (∫⁻ L : Grassmannian n q,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            ENNReal.ofReal |f (AffineGrassmannian.interLinear hγn E L)| *
              ENNReal.ofReal |H E| ∂μp ∂νG) < ⊤ := by
      have hm_en : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          (‖f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2‖ₑ : ℝ≥0∞) := by
        have heq_p : (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
            (‖f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2‖ₑ : ℝ≥0∞)) =
            fun p ↦ ENNReal.ofReal |f (AffineGrassmannian.interLinear hγn p.2 p.1)| *
              ENNReal.ofReal
                |H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (p.2 : Set _))| := by
          funext p
          rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _), hH_eq p.2]
        rw [heq_p]
        exact (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf).comp
          ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
            hγn (by omega)).comp measurable_swap))).mul
          (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hH_meas).comp
            ((AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable.comp
              measurable_snd)))
      have heq_int :
          (∫⁻ L : Grassmannian n q,
            ∫⁻ E : AffineGrassmannian n (n - q + γ),
              ENNReal.ofReal |f (AffineGrassmannian.interLinear hγn E L)| *
                ENNReal.ofReal |H E| ∂μp ∂νG) =
          ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
            (‖f (AffineGrassmannian.interLinear hγn p.2 p.1) * H p.2‖ₑ : ℝ≥0∞) ∂(νG.prod μp) := by
        rw [lintegral_prod _ hm_en.aemeasurable]
        refine lintegral_congr fun L ↦ lintegral_congr fun E ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
      rw [heq_int]
      exact h_int.2
    dsimp only [Function.comp_apply] at hlin
    change (∫⁻ L : Grassmannian n q,
      ∫⁻ E : AffineGrassmannian n (n - q + γ),
        ENNReal.ofReal |f (AffineGrassmannian.interLinear hγn E L)| *
          ENNReal.ofReal |H E| ∂μp ∂νG) =
      ENNReal.ofReal (bpConst n q γ) *
        ∫⁻ E : AffineGrassmannian n γ,
          ENNReal.ofReal |f E| *
            ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) *
            jhWeightENNReal n q (fun x ↦ ENNReal.ofReal |H_I x|)
              (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ at hlin
    rw [hlin] at hlhs_lt
    have hbp_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (bpConst n q γ) :=
      ENNReal.ofReal_pos.mpr (bpConst_pos hqn hγq)
    by_contra h_not_lt
    rw [not_lt, top_le_iff] at h_not_lt
    rw [h_not_lt, ENNReal.mul_top hbp_pos.ne'] at hlhs_lt
    exact (lt_irrefl ⊤) hlhs_lt
  have hm_a_rhs : Measurable fun E : AffineGrassmannian n γ ↦
      ENNReal.ofReal |f E| *
        ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ))) *
        jhWeightENNReal n q (fun x ↦ ENNReal.ofReal |H_I x|)
          (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
    ((ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)).mul
      (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
        (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
      ((measurable_jhWeightENNReal n q
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH_meas))).comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  have hae_fin_a := ae_lt_top hm_a_rhs ha_rhs_lt.ne
  have hae_pos := AffineGrassmannian.ae_infDist_pos (by omega : γ < n)
  have h_rhs_split :
      (∫ E : AffineGrassmannian n γ,
        f E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ)) *
          jhWeight n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ) =
      ((∫ E : AffineGrassmannian n γ,
          fP E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ)) *
            jhWeight n q HIP (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ) +
        (∫ E : AffineGrassmannian n γ,
          fN E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ)) *
            jhWeight n q HIN (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ)) -
      ((∫ E : AffineGrassmannian n γ,
          fP E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ)) *
            jhWeight n q HIN (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ) +
        (∫ E : AffineGrassmannian n γ,
          fN E * Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ)) *
            jhWeight n q HIP (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) ∂μγ)) := by
    have hadd1 := integral_add hPP.1 hNN.1
    have hadd2 := integral_add hPN.1 hNP.1
    have hsub := integral_sub (hPP.1.add hNN.1) (hPN.1.add hNP.1)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2 hsub
    rw [← hadd1, ← hadd2, ← hsub]
    refine integral_congr_ae ?_
    filter_upwards [hae_fin_a, hae_pos] with E hE_lt hE_pos
    by_cases hf0 : f E = 0
    · have hfP0 : fP E = 0 := by simp [fP, hf0]
      have hfN0 : fN E = 0 := by simp [fN, hf0]
      simp [hf0, hfP0, hfN0]
    · have hf_abs_pos : 0 < |f E| := abs_pos.mpr hf0
      have hd_pos : 0 < Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ)) := Real.rpow_pos_of_pos hE_pos _
      let r := Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)
      let w : ℝ → ℝ := fun z ↦ z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
      have hw_nn : ∀ z ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ w z := fun z hz ↦
        mul_nonneg (pow_nonneg hz.1.le q)
          (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _)
      have hjh_lt : jhWeightENNReal n q (fun x ↦ ENNReal.ofReal |H_I x|) r < ⊤ := by
        by_contra h_not
        rw [not_lt, top_le_iff] at h_not
        have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal |f E| * ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ))) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hf_abs_pos).ne'
            (ENNReal.ofReal_pos.mpr hd_pos).ne'
        rw [h_not, ENNReal.mul_top h1.ne'] at hE_lt
        exact (lt_irrefl ⊤) hE_lt
      have hint_Ioo := (jhWeightENNReal_ofReal_eq_of_nonneg (continuous_abs.measurable.comp hH_meas)
        (fun _ ↦ abs_nonneg _) hjh_lt).1
      have hint_Ioc : IntegrableOn (fun z : ℝ ↦ |H_I (r * z)| * w z) (Set.Ioc 0 1) := by
        refine (hint_Ioo.congr_fun (fun z _ ↦ mul_assoc _ _ _) measurableSet_Ioo).congr_set_ae ?_
        exact Ioo_ae_eq_Ioc.symm
      have hm_HIP : AEStronglyMeasurable (fun z : ℝ ↦ HIP (r * z) * z ^ q *
          (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) (volume.restrict (Set.Ioc 0 1)) :=
        (((hHIP_m.comp (measurable_const.mul measurable_id)).mul (measurable_id.pow_const q)).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable
      have hm_HIN : AEStronglyMeasurable (fun z : ℝ ↦ HIN (r * z) * z ^ q *
          (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) (volume.restrict (Set.Ioc 0 1)) :=
        (((hHIN_m.comp (measurable_const.mul measurable_id)).mul (measurable_id.pow_const q)).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).aestronglyMeasurable
      have hint_HIP : IntervalIntegrable (fun z : ℝ ↦ HIP (r * z) * z ^ q *
          (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) volume 0 1 := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (hint_Ioc.mono' hm_HIP (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_))
        rw [mul_assoc (HIP (r * z)), Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (hw_nn z hz)]
        exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (hw_nn z hz)
      have hint_HIN : IntervalIntegrable (fun z : ℝ ↦ HIN (r * z) * z ^ q *
          (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) volume 0 1 := by
        refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (hint_Ioc.mono' hm_HIN (ae_restrict_of_forall_mem measurableSet_Ioc fun z hz ↦ ?_))
        rw [mul_assoc (HIN (r * z)), Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _),
          abs_of_nonneg (hw_nn z hz)]
        exact mul_le_mul_of_nonneg_right (max_le (neg_le_abs _) (abs_nonneg _)) (hw_nn z hz)
      have hjh_eq : jhWeight n q H_I r = jhWeight n q HIP r - jhWeight n q HIN r := by
        simp only [jhWeight_apply]
        rw [← intervalIntegral.integral_sub hint_HIP hint_HIN]
        refine intervalIntegral.integral_congr fun z _ ↦ ?_
        have hHz : H_I (r * z) = HIP (r * z) - HIN (r * z) :=
          (max_zero_sub_max_neg_zero_eq_self _).symm
        rw [hHz]
        ring
      have hf_eq : f E = fP E - fN E := (max_zero_sub_max_neg_zero_eq_self _).symm
      rw [hf_eq, hjh_eq]
      ring
  rw [h_lhs_split, hPP.2, hNN.2, hPN.2, hNP.2, h_rhs_split]
  ring

end MainTheoremBochner

/-! ### 5. Ball-Indicator Radial Weight (`\eqref{eq:JHr}`) -/

section BallWeightIdentity

/-- **Equation `\eqref{eq:JHr}` (`EmilMarkusChristoph.tex:427–440`) — `ℝ≥0∞` Formulation**:
for `q < n`, `0 < h`, and `0 ≤ r`, the radial transform `jhWeightENNReal` of the indicator
`Set.Iic h` equals `ENNReal.ofReal (jhBallWeight n q h r)`. -/
theorem jhWeightENNReal_ballIndicator {n q : ℕ} (hqn : q < n) {h r : ℝ} (hh : 0 < h)
    (hr : 0 ≤ r) :
    jhWeightENNReal n q ((Set.Iic h).indicator (1 : ℝ → ℝ≥0∞)) r =
      ENNReal.ofReal (jhBallWeight n q h r) := by
  have hb_pos : 0 < ((n - q : ℕ) : ℝ) / 2 :=
    div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  rw [jhWeightENNReal_apply, jhBallWeight_apply]
  by_cases hrh : r ≤ h
  · simp only [hrh, ↓reduceIte]
    have hcongr : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        (Set.Iic h).indicator (1 : ℝ → ℝ≥0∞) (r * z) *
          ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) =
        ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by
      intro z hz
      have hrz : r * z ≤ h := (mul_le_of_le_one_right hr hz.2.le).trans hrh
      simp [Set.indicator, hrz]
    have hq_cast : ((q : ℝ) + 1) / 2 = ((q + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      ProbabilityTheory.setLIntegral_Ioo_pow_mul_one_sub_sq_rpow q hb_pos ⟨zero_le_one, le_rfl⟩,
      one_pow, hq_cast,
      ProbabilityTheory.incompleteBeta_one (by positivity) hb_pos,
      ProbabilityTheory.beta_half_natCast (Nat.succ_pos q) (Nat.sub_pos_of_lt hqn),
      show (q + 1) + (n - q) = n + 1 by omega]
    congr 1
    ring
  · simp only [hrh, ↓reduceIte]
    have hr_pos : 0 < r := hh.trans (not_le.mp hrh)
    have hhr : 0 < h / r := div_pos hh hr_pos
    have hhr1 : h / r < 1 := (div_lt_one hr_pos).mpr (not_le.mp hrh)
    have hcongr : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
        (Set.Iic h).indicator (1 : ℝ → ℝ≥0∞) (r * z) *
          ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) =
        (Set.Iic (h / r)).indicator
          (fun z ↦ ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))) z := by
      intro z _
      by_cases hz : z ≤ h / r
      · have hrz : r * z ≤ h := (le_div_iff₀' hr_pos).mp hz
        simp [Set.indicator, hrz, hz]
      · have hrz : ¬ (r * z ≤ h) := fun hle ↦ hz ((le_div_iff₀' hr_pos).mpr hle)
        simp [Set.indicator, hrz, hz]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
      ← lintegral_indicator measurableSet_Ioo]
    simp_rw [Set.indicator_indicator]
    have h_ae : (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (h / r)) =ᵐ[volume] Set.Ioo (0 : ℝ) (h / r) := by
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (h / r) = Set.Ioc (0 : ℝ) (h / r) := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans_lt hhr1⟩, h2⟩⟩
      rw [hset]
      exact Ioo_ae_eq_Ioc.symm
    rw [lintegral_indicator (measurableSet_Ioo.inter measurableSet_Iic),
      Measure.restrict_congr_set h_ae,
      ProbabilityTheory.setLIntegral_Ioo_pow_mul_one_sub_sq_rpow q hb_pos ⟨hhr.le, hhr1.le⟩]
    congr 2
    push_cast
    ring

/-- **Equation `\eqref{eq:JHr}` (`EmilMarkusChristoph.tex:427–440`) — Real Formulation**:
for `q < n`, `0 < h`, and `0 ≤ r`, `jhWeight n q ((Set.Iic h).indicator 1) r` equals
`jhBallWeight n q h r`. -/
theorem jhWeight_ballIndicator {n q : ℕ} (hqn : q < n) {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    jhWeight n q ((Set.Iic h).indicator (1 : ℝ → ℝ)) r = jhBallWeight n q h r := by
  have hlin := jhWeightENNReal_ballIndicator hqn hh hr
  have hHI_m : Measurable ((Set.Iic h).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Iic
  have hHI_nn : ∀ x : ℝ, 0 ≤ (Set.Iic h).indicator (1 : ℝ → ℝ) x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have h_eq_fn : (fun x : ℝ ↦ ENNReal.ofReal ((Set.Iic h).indicator (1 : ℝ → ℝ) x)) =
      (Set.Iic h).indicator (1 : ℝ → ℝ≥0∞) := by
    funext x
    by_cases hx : x ≤ h
    · simp [hx]
    · simp [hx]
  rw [← h_eq_fn] at hlin
  have hlt : jhWeightENNReal n q (fun x ↦ ENNReal.ofReal ((Set.Iic h).indicator 1 x)) r < ⊤ := by
    rw [hlin]
    exact ENNReal.ofReal_lt_top
  have hboch := (jhWeightENNReal_ofReal_eq_of_nonneg hHI_m hHI_nn hlt).2
  rw [hlin] at hboch
  exact ((ENNReal.ofReal_eq_ofReal_iff (jhBallWeight_nonneg hqn h r) (by
    rw [jhWeight_apply]
    exact intervalIntegral.integral_nonneg zero_le_one fun z hz ↦
      mul_nonneg (mul_nonneg (hHI_nn _) (pow_nonneg hz.1 q))
        (Real.rpow_nonneg (sub_nonneg.mpr (by nlinarith [hz.1, hz.2])) _))).mp hboch).symm

end BallWeightIdentity

end Papers.arxiv_2404_14253
end
end
