module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingcong Li, Ankit Singh Rawat, Samet
   Oymak, "Fine-grained Analysis of In-context Linear Estimation: Data, Architecture, and
   Beyond", arXiv:2407.10005 (v1), https://arxiv.org/abs/2407.10005. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10005.DecompStrongConvexity

/-!
# Task-Feature Alignment Linear Data Model and Assumptions

Formalizes the Task-Feature Alignment (TFA) linear data model (Eq. (11),
Eq. (41)), its canonical Gaussian product construction, the scaled-label
equivalence `tfaScaledRisk_eq_pgdRisk`, and verification of Assumptions 1 and 2 together with
demonstration exchangeability (`HasExchangeableDemos`) under `γ • β`.

## Main declarations

* `Papers.arxiv_2407_10005.tfaSignalMap`, `Papers.arxiv_2407_10005.tfaLatentDataLaw`,
  `Papers.arxiv_2407_10005.tfaNoiseLaw`, `Papers.arxiv_2407_10005.tfaCanonicalMeasure`,
  `Papers.arxiv_2407_10005.tfaDataLaw`, `Papers.arxiv_2407_10005.IsTfaLinearData`.
* `Papers.arxiv_2407_10005.isTfaLinearData_canonical`,
  `Papers.arxiv_2407_10005.tfaDemoLabels`, `Papers.arxiv_2407_10005.tfaQueryLabel`,
  `Papers.arxiv_2407_10005.tfaScaledRisk`,
  `Papers.arxiv_2407_10005.tfaScaledRisk_eq_pgdRisk`.
* `Papers.arxiv_2407_10005.hasZeroOddDataMoments_tfa`,
  `Papers.arxiv_2407_10005.hasIndependentZeroOddNoise_tfa`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_tfa`.

## Source correspondence

* `sec/main.tex`: lines 73–77 (Eq. (11)).
* `app/proof_feature.tex`: lines 1–12 (Eq. (41)).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder NNReal ENNReal

namespace Papers.arxiv_2407_10005

section TaskFeatureDistribution

variable {n d : ℕ}

/-! ### 1. Canonical TFA Gaussian distribution and scaled-label risk -/

/-- Latent-to-data map `(β, g, G) ↦ (X, x, β)` where `x = α β + g` and `X_i = α β + G_i`. -/
@[expose] def tfaSignalMap (α : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) →
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
  fun s ↦ (Matrix.of fun i k ↦ α * s.1 k + s.2.2 i k, fun k ↦ α * s.1 k + s.2.1 k, s.1.ofLp)

theorem tfaSignalMap_def (α : ℝ) :
    tfaSignalMap (n := n) (d := d) α =
      fun s ↦ (Matrix.of fun i k ↦ α * s.1 k + s.2.2 i k, fun k ↦ α * s.1 k + s.2.1 k,
        s.1.ofLp) := by rfl

@[fun_prop]
theorem measurable_tfaSignalMap (α : ℝ) :
    Measurable (tfaSignalMap (n := n) (d := d) α) := by
  have hc (k : Fin d) : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u k) :=
    (EuclideanSpace.proj k).continuous.measurable
  refine (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_).prodMk
    ((measurable_pi_iff.mpr fun k ↦ ?_).prodMk (measurable_pi_iff.mpr fun k ↦ ?_))
  · exact (measurable_const.mul ((hc k).comp measurable_fst)).add
      ((hc k).comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  · exact (measurable_const.mul ((hc k).comp measurable_fst)).add
      ((hc k).comp (measurable_fst.comp measurable_snd))
  · exact (hc k).comp measurable_fst

/-- Independent latent Gaussian law `(β, g, G)` with `β, g, G_1, …, G_n ~ N(0, I_d)`. -/
@[expose] def tfaLatentDataLaw (n d : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))

theorem tfaLatentDataLaw_def (n d : ℕ) :
    tfaLatentDataLaw n d =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
          (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- `tfaLatentDataLaw n d` is a probability measure. -/
instance isProbabilityMeasure_tfaLatentDataLaw (n d : ℕ) :
    IsProbabilityMeasure (tfaLatentDataLaw n d) := by
  rw [tfaLatentDataLaw_def]; infer_instance

/-- Independent centered Gaussian label-noise law `N(0, σ² I_{n+1})` for `(ξ, ξ_query)`. -/
@[expose] def tfaNoiseLaw (n : ℕ) (σ : ℝ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))

theorem tfaNoiseLaw_def (n : ℕ) (σ : ℝ) :
    tfaNoiseLaw n σ =
      Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

/-- `tfaNoiseLaw n σ` is a probability measure. -/
instance isProbabilityMeasure_tfaNoiseLaw (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (tfaNoiseLaw n σ) := by
  rw [tfaNoiseLaw_def]
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  infer_instance

/-- Canonical product measure on latent Gaussian variables and label noise for TFA data. -/
@[expose] def tfaCanonicalMeasure (n d : ℕ) (σ : ℝ) :
    Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ)) :=
  (tfaLatentDataLaw n d).prod (tfaNoiseLaw n σ)

theorem tfaCanonicalMeasure_def (n d : ℕ) (σ : ℝ) :
    tfaCanonicalMeasure n d σ = (tfaLatentDataLaw n d).prod (tfaNoiseLaw n σ) := by rfl

/-- `tfaCanonicalMeasure n d σ` is a probability measure. -/
instance isProbabilityMeasure_tfaCanonicalMeasure (n d : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (tfaCanonicalMeasure n d σ) := by
  rw [tfaCanonicalMeasure_def]; infer_instance

/-- Canonical joint law of `((X, x, β), noiseCoord ξ ξ_query)` for task-feature alignment. -/
@[expose] def tfaDataLaw (n d : ℕ) (α σ : ℝ) :
    Measure ((Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ)) :=
  ((tfaLatentDataLaw n d).map (tfaSignalMap α)).prod (tfaNoiseLaw n σ)

theorem tfaDataLaw_def (n d : ℕ) (α σ : ℝ) :
    tfaDataLaw n d α σ = ((tfaLatentDataLaw n d).map (tfaSignalMap α)).prod (tfaNoiseLaw n σ) := by
  rfl

/-- The canonical TFA distribution `tfaDataLaw n d α σ` is a probability measure. -/
theorem isProbabilityMeasure_tfaDataLaw (α σ : ℝ) :
    IsProbabilityMeasure (tfaDataLaw n d α σ) := by
  rw [tfaDataLaw_def]; infer_instance

/-- Canonical `IsProbabilityMeasure` typeclass instance for `tfaDataLaw n d α σ`. -/
instance isProbabilityMeasure_tfaDataLaw_inst (n d : ℕ) (α σ : ℝ) :
    IsProbabilityMeasure (tfaDataLaw n d α σ) :=
  isProbabilityMeasure_tfaDataLaw α σ

/-- Random variables `(X, x, β, ξ, ξ_query)` follow the TFA data model with correlation `α`
and noise scale `σ` when their joint law under `P` equals `tfaDataLaw n d α σ`. -/
@[expose] def IsTfaLinearData {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α σ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : Prop :=
  HasLaw (fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) (tfaDataLaw n d α σ) P

theorem isTfaLinearData_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (α σ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    IsTfaLinearData P α σ X x β ξ ξ_query ↔
      HasLaw (fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)))
        (tfaDataLaw n d α σ) P := Iff.rfl

theorem IsTfaLinearData.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) : IsProbabilityMeasure P :=
  HasLaw.isProbabilityMeasure h_tfa

/-- Canonical realization of `IsTfaLinearData` on `tfaCanonicalMeasure n d σ`. -/
theorem isTfaLinearData_canonical (n d : ℕ) (α σ : ℝ) :
    IsTfaLinearData (tfaCanonicalMeasure n d σ) α σ
      (fun ω ↦ (tfaSignalMap α ω.1).1) (fun ω ↦ (tfaSignalMap α ω.1).2.1)
      (fun ω ↦ (tfaSignalMap α ω.1).2.2)
      (fun ω i ↦ ω.2 i.castSucc) (fun ω ↦ ω.2 (Fin.last n)) := by
  rw [isTfaLinearData_def, tfaDataLaw_def, tfaCanonicalMeasure_def]
  have hid : Measurable (id : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) := measurable_id
  have hm := (measurable_tfaSignalMap (n := n) (d := d) α).prodMap hid
  have heq : (fun ω : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
        (((tfaSignalMap α ω.1).1, (tfaSignalMap α ω.1).2.1, (tfaSignalMap α ω.1).2.2),
          noiseCoord (fun i ↦ ω.2 i.castSucc) (ω.2 (Fin.last n)))) =
      Prod.map (tfaSignalMap (n := n) (d := d) α) id := by
    funext ω; exact Prod.ext rfl (funext (Fin.lastCases (by simp) (fun i ↦ by simp)))
  rw [heq]
  have hmap : ((tfaLatentDataLaw n d).map (tfaSignalMap α)).prod (tfaNoiseLaw n σ) =
      ((tfaLatentDataLaw n d).prod (tfaNoiseLaw n σ)).map (Prod.map (tfaSignalMap α) id) := by
    conv_rhs => rw [← Measure.map_prod_map _ _ (measurable_tfaSignalMap α) hid, Measure.map_id]
  rw [hmap]
  exact hasLaw_map hm.aemeasurable

/-- Label-scaled TFA demonstration labels `y_i = γ (x_iᵀ β) + ξ_i`. -/
def tfaDemoLabels (γ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ) :
    Fin n → ℝ := fun i ↦ γ * (X i ⬝ᵥ β) + ξ i

theorem tfaDemoLabels_def (γ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) (ξ : Fin n → ℝ) :
    tfaDemoLabels γ X β ξ = fun i ↦ γ * (X i ⬝ᵥ β) + ξ i := by rfl

/-- Label-scaled TFA query label `y = γ (xᵀ β) + ξ_query`. -/
def tfaQueryLabel (γ : ℝ) (x β : Fin d → ℝ) (ξ_query : ℝ) : ℝ := γ * (x ⬝ᵥ β) + ξ_query

theorem tfaQueryLabel_def (γ : ℝ) (x β : Fin d → ℝ) (ξ_query : ℝ) :
    tfaQueryLabel γ x β ξ_query = γ * (x ⬝ᵥ β) + ξ_query := by rfl

@[simp, grind =]
theorem tfaDemoLabels_eq_linearDemoLabels (γ : ℝ) (X : Matrix (Fin n) (Fin d) ℝ)
    (β : Fin d → ℝ) (ξ : Fin n → ℝ) :
    tfaDemoLabels γ X β ξ = linearDemoLabels X (γ • β) ξ := by
  ext i; simp [tfaDemoLabels, linearDemoLabels_apply, dotProduct_smul, smul_eq_mul]

@[simp, grind =]
theorem tfaQueryLabel_eq_linearQueryLabel (γ : ℝ) (x β : Fin d → ℝ) (ξ_query : ℝ) :
    tfaQueryLabel γ x β ξ_query = linearQueryLabel x (γ • β) ξ_query := by
  simp [tfaQueryLabel, linearQueryLabel_def, dotProduct_smul, smul_eq_mul]

/-- Population squared-error PGD risk under label scaling `y_i = γ (x_iᵀ β) + ξ_i` and
`y = γ (xᵀ β) + ξ_query`. -/
def tfaScaledRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∫ ω, (tfaQueryLabel γ (x ω) (β ω) (ξ_query ω) -
    pgdPred W (X ω) (tfaDemoLabels γ (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P

theorem tfaScaledRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    tfaScaledRisk P γ X x β ξ ξ_query W =
      ∫ ω, (tfaQueryLabel γ (x ω) (β ω) (ξ_query ω) -
        pgdPred W (X ω) (tfaDemoLabels γ (X ω) (β ω) (ξ ω)) (x ω)) ^ 2 ∂P := by rfl

/-- Label-scaled TFA PGD risk coincides identically with `pgdRisk` evaluated on `ω ↦ γ • β ω`. -/
@[simp, grind =]
theorem tfaScaledRisk_eq_pgdRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    tfaScaledRisk P γ X x β ξ ξ_query W = pgdRisk P X x (fun ω ↦ γ • β ω) ξ ξ_query W := by
  simp only [tfaScaledRisk, pgdRisk_def, tfaQueryLabel_eq_linearQueryLabel,
    tfaDemoLabels_eq_linearDemoLabels]

end TaskFeatureDistribution

section TfaAssumptions

variable {n d : ℕ}

/-! ### 2. Verification of Assumptions 1 and 2 and exchangeability -/

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν :=
  (⟨hmp.measurable.aemeasurable, hmp.map_eq⟩ : HasLaw f ν μ).integral_comp hg

/-- Marginal joint law of `(X, x, β)` under `IsTfaLinearData`. -/
theorem hasLaw_tfa_signal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {α σ : ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ (X ω, x ω, β ω)) ((tfaLatentDataLaw n d).map (tfaSignalMap α)) P :=
  measurePreserving_fst.fun_comp_hasLaw h_tfa

/-- Marginal law of the label noise `noiseCoord ξ ξ_query` under `IsTfaLinearData`. -/
theorem hasLaw_tfa_noise {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {α σ : ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω)) (tfaNoiseLaw n σ) P :=
  measurePreserving_snd.fun_comp_hasLaw h_tfa

private lemma memLp_coord_stdG (j : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u j) p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace.proj j) p hp

private lemma memLp_tfa_β (j : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.1 j) p (tfaLatentDataLaw n d) :=
  (memLp_coord_stdG j p hp).comp_measurePreserving measurePreserving_fst

private lemma memLp_tfa_g (j : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.2.1 j) p (tfaLatentDataLaw n d) :=
  ((memLp_coord_stdG j p hp).comp_measurePreserving
    measurePreserving_fst).comp_measurePreserving measurePreserving_snd

private lemma memLp_tfa_G (i : Fin n) (j : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.2.2 i j) p (tfaLatentDataLaw n d) :=
  (((memLp_coord_stdG j p hp).comp_measurePreserving (measurePreserving_eval
    (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i)).comp_measurePreserving
    measurePreserving_snd).comp_measurePreserving measurePreserving_snd

private lemma mp_neg_stdG :
    MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ -u)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ⟨by fun_prop, IsGaussian.map_neg_eq_self _ (by simp)⟩

private lemma mp_neg_pi_stdG :
    MeasurePreserving (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ -G i)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hm : Measurable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ -G i) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ -G i) ⁻¹'
      Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ (fun u : EuclideanSpace ℝ (Fin d) ↦ -u) ⁻¹' s i := by
    ext G; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Measure.map_apply (by fun_prop) (hs i), mp_neg_stdG.map_eq]

private lemma mp_neg_lat :
    MeasurePreserving (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (-s.1, -s.2.1, fun i ↦ -s.2.2 i))
      (tfaLatentDataLaw n d) (tfaLatentDataLaw n d) :=
  mp_neg_stdG.prod (mp_neg_stdG.prod mp_neg_pi_stdG)

/-- Every TFA data model satisfies `HasZeroOddDataMoments` under scaled task vector `γ • β`. -/
theorem hasZeroOddDataMoments_tfa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {α σ : ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) :
    HasZeroOddDataMoments P X x (fun ω ↦ γ • β ω) := by
  have h_sig := hasLaw_tfa_signal h_tfa
  have hmeas_q (k : ℕ) (idx : Fin k → DataCoordIdx n d) :
      Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
        ∏ r : Fin k, dataCoord q.1 q.2.1 (γ • q.2.2) (idx r)) := by
    refine Finset.measurable_prod Finset.univ fun r _ ↦ ?_
    rcases idx r with ⟨i, j⟩ | (j | j)
    · exact measurable_matrix_entry measurable_fst i j
    · exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    · exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hint_lat (k : ℕ) (idx : Fin k → DataCoordIdx n d) :
      Integrable (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        ∏ r : Fin k, dataCoord (tfaSignalMap α s).1 (tfaSignalMap α s).2.1
          (γ • (tfaSignalMap α s).2.2) (idx r)) (tfaLatentDataLaw n d) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
      have hLp := MemLp.fun_prod (s := Finset.univ) (p := fun _ : Fin k ↦ (k : ℝ≥0∞))
        (f := fun r s ↦ dataCoord (tfaSignalMap α s).1 (tfaSignalMap α s).2.1
          (γ • (tfaSignalMap α s).2.2) (idx r))
        fun r _ ↦ by
          rcases hidx : idx r with ⟨i, j⟩ | (j | j)
          · simp only [dataCoord_inl, tfaSignalMap_def, Matrix.of_apply]
            exact ((memLp_tfa_β j k (ENNReal.natCast_ne_top k)).const_mul α).add
              (memLp_tfa_G i j k (ENNReal.natCast_ne_top k))
          · simp only [dataCoord_inr_inl, tfaSignalMap_def]
            exact ((memLp_tfa_β j k (ENNReal.natCast_ne_top k)).const_mul α).add
              (memLp_tfa_g j k (ENNReal.natCast_ne_top k))
          · simp only [dataCoord_inr_inr, tfaSignalMap_def, Pi.smul_apply, smul_eq_mul]
            exact (memLp_tfa_β j k (ENNReal.natCast_ne_top k)).const_mul γ
      have hexp : (∑ _ : Fin k, (k : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
        simp [nsmul_eq_mul, hk0, ENNReal.mul_inv_cancel]
      rw [hexp] at hLp
      exact memLp_one_iff_integrable.mp hLp
  refine ⟨fun k idx ↦ ?_, fun k idx hodd ↦ ?_⟩
  · exact h_sig.integrable_comp ((integrable_map_measure (hmeas_q k idx).aestronglyMeasurable
      (measurable_tfaSignalMap α).aemeasurable).mpr (hint_lat k idx))
  · rw [show (fun ω ↦ ∏ r : Fin k, dataCoord (X ω) (x ω) (γ • β ω) (idx r)) =
        (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
          ∏ r : Fin k, dataCoord q.1 q.2.1 (γ • q.2.2) (idx r)) ∘
          fun ω ↦ (X ω, x ω, β ω) from rfl,
      h_sig.integral_comp (hmeas_q k idx).aestronglyMeasurable,
      integral_map (measurable_tfaSignalMap α).aemeasurable (hmeas_q k idx).aestronglyMeasurable]
    let f := fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ∏ r : Fin k, dataCoord (tfaSignalMap α s).1 (tfaSignalMap α s).2.1
        (γ • (tfaSignalMap α s).2.2) (idx r)
    have hf_meas : Measurable f := (hmeas_q k idx).comp (measurable_tfaSignalMap α)
    have hneg_coord (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d))) (u : DataCoordIdx n d) :
        dataCoord (tfaSignalMap α (-s.1, -s.2.1, fun i ↦ -s.2.2 i)).1
          (tfaSignalMap α (-s.1, -s.2.1, fun i ↦ -s.2.2 i)).2.1
          (γ • (tfaSignalMap α (-s.1, -s.2.1, fun i ↦ -s.2.2 i)).2.2) u =
        -dataCoord (tfaSignalMap α s).1 (tfaSignalMap α s).2.1
          (γ • (tfaSignalMap α s).2.2) u := by
      rcases u with ⟨i, j⟩ | (j | j)
      · simp [tfaSignalMap]; ring
      · simp [tfaSignalMap]; ring
      · simp [tfaSignalMap]
    have hneg_f (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d))) : f (-s.1, -s.2.1, fun i ↦ -s.2.2 i) = -f s := by
      simp only [f, hneg_coord, Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
        hodd.neg_one_pow, neg_one_mul]
    have hcomp := integral_comp_mp (mp_neg_lat (n := n) (d := d)) hf_meas.aestronglyMeasurable
    simp_rw [hneg_f, integral_neg] at hcomp; linarith

/-- Every TFA data model satisfies `HasIndependentZeroOddNoise` under scaled task vector `γ • β`.
-/
theorem hasIndependentZeroOddNoise_tfa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {α σ : ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) :
    HasIndependentZeroOddNoise P X x (fun ω ↦ γ • β ω) ξ ξ_query := by
  have := h_tfa.isProbabilityMeasure
  have h_sig := hasLaw_tfa_signal h_tfa; have h_noise := hasLaw_tfa_noise h_tfa
  have h_mom := hasZeroOddNoiseMoments_of_hasLaw_pi h_noise
  have hm_un1 : Measurable (fun η : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ η i.castSucc) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  have hm_un2 : Measurable (fun η : Fin (n + 1) → ℝ ↦ η (Fin.last n)) :=
    measurable_pi_apply (Fin.last n)
  have hm_un : Measurable (fun η : Fin (n + 1) → ℝ ↦
      (fun i : Fin n ↦ η i.castSucc, η (Fin.last n))) :=
    hm_un1.prodMk hm_un2
  have hm_β : Measurable (fun v : Fin d → ℝ ↦ γ • v) :=
    measurable_pi_iff.mpr fun k ↦ measurable_const.mul (measurable_pi_apply k)
  have hm_sc : Measurable (fun q : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
      (q.1, q.2.1, γ • q.2.2)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (hm_β.comp (measurable_snd.comp measurable_snd)))
  have hind : IndepFun (fun ω ↦ (ξ ω, ξ_query ω)) (fun ω ↦ (X ω, x ω, γ • β ω)) P := by
    rw [show (fun ω ↦ (ξ ω, ξ_query ω)) =
        (fun η : Fin (n + 1) → ℝ ↦ (fun i : Fin n ↦ η i.castSucc, η (Fin.last n))) ∘
          fun ω ↦ noiseCoord (ξ ω) (ξ_query ω) from by ext ω i <;> simp]
    exact ((indepFun_iff_hasLaw_prodMk_prod h_sig h_noise).mpr h_tfa).symm.comp hm_un hm_sc
  have hm_ξ : AEMeasurable ξ P := by
    simpa [Function.comp_def, noiseCoord_castSucc] using
      hm_un1.comp_aemeasurable h_noise.aemeasurable
  have hm_ξq : AEMeasurable ξ_query P := by
    simpa [Function.comp_def, noiseCoord_last] using
      hm_un2.comp_aemeasurable h_noise.aemeasurable
  refine ⟨hind, ⟨h_sig.aemeasurable.fst, h_sig.aemeasurable.snd.fst,
    hm_β.comp_aemeasurable h_sig.aemeasurable.snd.snd, hm_ξ, hm_ξq⟩, h_mom.1, h_mom.2⟩

private lemma mp_perm_pi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (τ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun f : Fin n → α ↦ fun i ↦ f (τ i))
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) := by
  have hm : Measurable (fun f : Fin n → α ↦ fun i ↦ f (τ i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun f : Fin n → α ↦ fun i ↦ f (τ i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun j ↦ s (τ.symm j) := by
    ext f; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun h j ↦ by simpa using h (τ.symm j), fun h i ↦ by simpa using h (τ i)⟩
  rw [hpre, Measure.pi_pi]
  exact Equiv.prod_comp τ.symm fun i ↦ μ (s i)

private def permSnocLast (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun i ↦ (τ i).castSucc)
  invFun := Fin.lastCases (Fin.last n) (fun i ↦ (τ.symm i).castSucc)
  left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun i ↦ by simp)

/-- Every TFA data model has exchangeable demonstrations (`HasExchangeableDemos`) under `γ • β`. -/
theorem hasExchangeableDemos_tfa {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} {α σ : ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) :
    HasExchangeableDemos P X x (fun ω ↦ γ • β ω) ξ ξ_query := by
  refine hasExchangeableDemos_of_perm_map_eq
      (hasIndependentZeroOddNoise_tfa h_tfa γ).2.1 fun τ ↦ ?_
  let obs : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) →
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ :=
    fun p ↦ (p.1.1, p.1.2.1, γ • p.1.2.2, fun i ↦ p.2 i.castSucc, p.2 (Fin.last n))
  let psig : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) →
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
    fun q ↦ (Matrix.of fun i ↦ q.1 (τ i), q.2.1, q.2.2)
  let pη : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun η r ↦ η (permSnocLast τ r)
  have hm_obs : Measurable obs :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      ((measurable_fst.snd.snd.const_smul γ).prodMk
        ((measurable_pi_iff.mpr fun i : Fin n ↦
          (measurable_pi_apply i.castSucc).comp measurable_snd).prodMk
          ((measurable_pi_apply (Fin.last n)).comp measurable_snd))))
  have hm_ps : Measurable psig :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd |>.prodMk (measurable_snd.comp measurable_snd))
  have hm_pη : Measurable pη :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (permSnocLast τ r)
  have hmp_G := mp_perm_pi (stdGaussian (EuclideanSpace ℝ (Fin d))) τ
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have hmp_η := mp_perm_pi (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) (permSnocLast τ)
  have hmp_s : MeasurePreserving (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (s.1, s.2.1, fun i ↦ s.2.2 (τ i)))
      (tfaLatentDataLaw n d) (tfaLatentDataLaw n d) :=
    (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod hmp_G)
  have h_inv : (tfaDataLaw n d α σ).map (Prod.map psig pη) = tfaDataLaw n d α σ := by
    have : IsProbabilityMeasure ((tfaLatentDataLaw n d).map (tfaSignalMap α)) := inferInstance
    have hη_eq : (tfaNoiseLaw n σ).map pη = tfaNoiseLaw n σ := hmp_η.map_eq
    rw [tfaDataLaw_def, ← Measure.map_prod_map _ _ hm_ps hm_pη, hη_eq,
      Measure.map_map hm_ps (measurable_tfaSignalMap α),
      show psig ∘ tfaSignalMap (n := n) (d := d) α =
        tfaSignalMap α ∘ fun s ↦ (s.1, s.2.1, fun i ↦ s.2.2 (τ i)) from by ext s <;> rfl,
      ← Measure.map_map (measurable_tfaSignalMap α) hmp_s.measurable, hmp_s.map_eq]
  rw [show (fun ω ↦ (Matrix.of (fun i ↦ X ω (τ i)), x ω, γ • β ω,
        fun i ↦ ξ ω (τ i), ξ_query ω)) = (obs ∘ Prod.map psig pη) ∘
          fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) from by
        ext ω <;> simp [obs, psig, pη, permSnocLast],
    show (fun ω ↦ (X ω, x ω, γ • β ω, ξ ω, ξ_query ω)) =
        obs ∘ fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) from by ext ω <;> simp [obs],
    ← AEMeasurable.map_map_of_aemeasurable
      (hm_obs.comp (hm_ps.prodMap hm_pη)).aemeasurable h_tfa.aemeasurable,
    ← AEMeasurable.map_map_of_aemeasurable hm_obs.aemeasurable h_tfa.aemeasurable,
    h_tfa.map_eq, ← Measure.map_map hm_obs (hm_ps.prodMap hm_pη), h_inv]

end TfaAssumptions

end Papers.arxiv_2407_10005
