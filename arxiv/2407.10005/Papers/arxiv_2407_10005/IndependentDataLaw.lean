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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2407_10005.DecompStrongConvexity
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Independent Gaussian Linear Data Model, Assumptions 1–2, Exchangeability, and Strong Convexity

Defines the canonical joint distribution `indepDataLaw` (`\eqref{data ind}`) and predicate
`IsIndependentLinearData`, establishes canonical coordinate projections and `HasLaw` projections,
verifies Assumptions 1 and 2 (`HasZeroOddDataMoments` and `HasIndependentZeroOddNoise`) together
with demonstration exchangeability (`HasExchangeableDemos`), and instantiates Lemma 2
(`pgdRisk_strongConvexOn_of_isIndependentLinearData`), Proposition 1
(`optRisk_equivalence_of_isIndependentLinearData`), and Lemma 1
(`optAttPred_ae_eq_optPgdPred_of_isIndependentLinearData`).

## Main declarations

* `Papers.arxiv_2407_10005.indepDataLaw`,
  `Papers.arxiv_2407_10005.IsIndependentLinearData`,
  `Papers.arxiv_2407_10005.isIndependentLinearData_indepDataLaw`.
* `Papers.arxiv_2407_10005.hasZeroOddDataMoments_of_isIndependentLinearData`,
  `Papers.arxiv_2407_10005.hasIndependentZeroOddNoise_of_isIndependentLinearData`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_isIndependentLinearData`.
* `Papers.arxiv_2407_10005.pgdRisk_strongConvexOn_of_isIndependentLinearData`,
  `Papers.arxiv_2407_10005.optRisk_equivalence_of_isIndependentLinearData`,
  `Papers.arxiv_2407_10005.optAttPred_ae_eq_optPgdPred_of_isIndependentLinearData`.

## Source correspondence

* `sec/main.tex`: `\eqref{data ind}`, lines 8–12.
* `sec/setup.tex`: `\label{assum:odd x beta}`, `\label{lemma cvx 2}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2407_10005

/-! ### 1. Canonical joint law and `IsIndependentLinearData` -/

/-- Canonical joint distribution for independent Gaussian features
`x_i, x ~ N(0, Sx)`, task vector `β ~ N(0, Sβ)`, and label noise `ξ_1, ..., ξ_{n+1} ~ N(0, σ²)`.
-/
def indepDataLaw (n d : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    Measure ((Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx).prod
    ((multivariateGaussian 0 Sx).prod
      ((multivariateGaussian 0 Sβ).prod
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))))

theorem indepDataLaw_def (n d : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) :
    indepDataLaw n d Sx Sβ σ =
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx).prod
        ((multivariateGaussian 0 Sx).prod
          ((multivariateGaussian 0 Sβ).prod
            (Measure.pi fun _ : Fin (n + 1) ↦
              gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))))) := rfl

/-- `indepDataLaw n d Sx Sβ σ` is a probability measure for all covariances and noise scales. -/
instance isProbabilityMeasure_indepDataLaw (n d : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) : IsProbabilityMeasure (indepDataLaw n d Sx Sβ σ) := by
  rw [indepDataLaw_def]
  infer_instance

/-- Predicate stating that `(X, x, β, ξ, ξ_query)` under `P` follows the canonical independent
Gaussian linear data law `indepDataLaw n d Sx Sβ σ`. -/
def IsIndependentLinearData {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (P : Measure Ω) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : Prop :=
  HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
      WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)))
    (indepDataLaw n d Sx Sβ σ) P

theorem isIndependentLinearData_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (P : Measure Ω) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ) (σ : ℝ)
    (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) :
    IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query ↔
      HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
          WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)))
        (indepDataLaw n d Sx Sβ σ) P := Iff.rfl

/-- The canonical coordinate projections on `indepDataLaw n d Sx Sβ σ` satisfy
`IsIndependentLinearData`. -/
theorem isIndependentLinearData_indepDataLaw (n d : ℕ) (Sx Sβ : Matrix (Fin d) (Fin d) ℝ)
    (σ : ℝ) :
    IsIndependentLinearData (indepDataLaw n d Sx Sβ σ) Sx Sβ σ
      (fun ω ↦ Matrix.of fun i k ↦ ω.1 i k)
      (fun ω ↦ ω.2.1.ofLp) (fun ω ↦ ω.2.2.1.ofLp)
      (fun ω i ↦ ω.2.2.2 i.castSucc) (fun ω ↦ ω.2.2.2 (Fin.last n)) := by
  rw [isIndependentLinearData_def]
  have hid :
      (fun ω : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦
        ((fun i ↦ WithLp.toLp 2 ((Matrix.of fun i k ↦ ω.1 i k) i)),
          WithLp.toLp 2 ω.2.1.ofLp, WithLp.toLp 2 ω.2.2.1.ofLp,
          noiseCoord (fun i ↦ ω.2.2.2 i.castSucc) (ω.2.2.2 (Fin.last n)))) = id := by
    funext ω
    refine Prod.ext (funext fun i ↦ by ext k; simp)
      (Prod.ext (by ext k; simp) (Prod.ext (by ext k; simp)
        (funext (Fin.lastCases (by simp [noiseCoord_last])
          (fun i ↦ by simp [noiseCoord_castSucc])))))
  rw [hid]
  exact HasLaw.id

section IndependentAPI

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
  {P : Measure Ω} {Sx Sβ : Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
  {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
  {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}

private lemma measurable_ofLp {ι : Type*} [Finite ι] :
    Measurable (fun z : EuclideanSpace ℝ ι ↦ z.ofLp) :=
  have : Fintype ι := Fintype.ofFinite ι
  (PiLp.continuous_ofLp 2 fun _ : ι ↦ ℝ).measurable

private lemma measurable_toLp {ι : Type*} [Finite ι] :
    Measurable (fun v : ι → ℝ ↦ WithLp.toLp 2 v) :=
  have : Fintype ι := Fintype.ofFinite ι
  (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable

private lemma indepDataLaw_eq (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
        WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)))
      (indepDataLaw n d Sx Sβ σ) P :=
  (isIndependentLinearData_def ..).mp h

private lemma hasLaw_prod_fst {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsProbabilityMeasure ν] {f : Ω → α × γ}
    (hf : HasLaw f (μ.prod ν) P) : HasLaw (fun ω ↦ (f ω).1) μ P :=
  measurePreserving_fst.fun_comp_hasLaw hf

private lemma hasLaw_prod_snd {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsProbabilityMeasure μ] [SFinite ν] {f : Ω → α × γ}
    (hf : HasLaw f (μ.prod ν) P) : HasLaw (fun ω ↦ (f ω).2) ν P :=
  measurePreserving_snd.fun_comp_hasLaw hf

theorem IsIndependentLinearData.isProbabilityMeasure
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) : IsProbabilityMeasure P :=
  (indepDataLaw_eq h).isProbabilityMeasure

theorem IsIndependentLinearData.aemeasurable_components
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    AEMeasurable X P ∧ AEMeasurable x P ∧ AEMeasurable β P ∧
      AEMeasurable ξ P ∧ AEMeasurable ξ_query P := by
  let Q := (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ)
  have hΦ := (indepDataLaw_eq h).aemeasurable
  have hmX : Measurable (fun q : Q ↦ Matrix.of fun i k ↦ (q.1 i).ofLp k) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply k).comp
        (measurable_ofLp.comp ((measurable_pi_apply i).comp measurable_fst))
  have hmξ : Measurable (fun q : Q ↦ fun i : Fin n ↦ q.2.2.2 i.castSucc) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hmξq : Measurable (fun q : Q ↦ q.2.2.2 (Fin.last n)) :=
    (measurable_pi_apply (Fin.last n)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  refine ⟨hmX.comp_aemeasurable hΦ,
    (measurable_ofLp.comp (measurable_fst.comp measurable_snd)).comp_aemeasurable hΦ,
    (measurable_ofLp.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))).comp_aemeasurable hΦ,
    ?_, ?_⟩
  · simpa [Function.comp_def, noiseCoord_castSucc] using hmξ.comp_aemeasurable hΦ
  · simpa [Function.comp_def, noiseCoord_last] using hmξq.comp_aemeasurable hΦ

theorem IsIndependentLinearData.hasLaw_X_rows
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω i ↦ WithLp.toLp 2 (X ω i))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx) P := by
  have hΦ := indepDataLaw_eq h
  rw [indepDataLaw_def] at hΦ
  exact hasLaw_prod_fst hΦ

theorem IsIndependentLinearData.hasLaw_X_row
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) (i : Fin n) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (X ω i)) (multivariateGaussian 0 Sx) P :=
  (measurePreserving_eval (fun _ : Fin n ↦ multivariateGaussian 0 Sx) i).fun_comp_hasLaw
    h.hasLaw_X_rows

theorem IsIndependentLinearData.hasLaw_x
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (x ω)) (multivariateGaussian 0 Sx) P := by
  have hΦ := indepDataLaw_eq h
  rw [indepDataLaw_def] at hΦ
  exact hasLaw_prod_fst (hasLaw_prod_snd hΦ)

theorem IsIndependentLinearData.hasLaw_β
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (β ω)) (multivariateGaussian 0 Sβ) P := by
  have hΦ := indepDataLaw_eq h
  rw [indepDataLaw_def] at hΦ
  exact hasLaw_prod_fst (hasLaw_prod_snd (hasLaw_prod_snd hΦ))

theorem IsIndependentLinearData.hasLaw_noise
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω))
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
  have hΦ := indepDataLaw_eq h
  rw [indepDataLaw_def] at hΦ
  exact hasLaw_prod_snd (hasLaw_prod_snd (hasLaw_prod_snd hΦ))

theorem IsIndependentLinearData.hasLaw_ξ_query
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw ξ_query (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P := by
  have hm := (measurePreserving_eval
    (fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
    (Fin.last n)).fun_comp_hasLaw h.hasLaw_noise
  simpa [noiseCoord_last] using hm

/-! ### 2. Assumptions 1 & 2, exchangeability, Lemma 2, Proposition 1, and Lemma 1 -/

private lemma measurePreserving_prodAssoc {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving MeasurableEquiv.prodAssoc ((μ.prod ν).prod τ) (μ.prod (ν.prod τ)) :=
  ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

private lemma hasLaw_data_triple_prod_noise
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ (((fun i ↦ WithLp.toLp 2 (X ω i)),
        WithLp.toLp 2 (x ω), WithLp.toLp 2 (β ω)), noiseCoord (ξ ω) (ξ_query ω)))
      (((Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx).prod
        ((multivariateGaussian 0 Sx).prod (multivariateGaussian 0 Sβ))).prod
        (Measure.pi fun _ : Fin (n + 1) ↦
          gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))) P := by
  let μX := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx
  let μx := multivariateGaussian 0 Sx
  let μβ := multivariateGaussian 0 Sβ
  let μξ := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have hmp1 := (MeasurePreserving.id μX).prod (measurePreserving_prodAssoc μx μβ μξ).symm
  have hmp2 := (measurePreserving_prodAssoc μX (μx.prod μβ) μξ).symm
  have hmp := hmp2.comp hmp1
  rw [← indepDataLaw_def] at hmp
  exact hmp.fun_comp_hasLaw (indepDataLaw_eq h)

private lemma hasLaw_data_triple
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)),
        WithLp.toLp 2 (x ω), WithLp.toLp 2 (β ω)))
      ((Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx).prod
        ((multivariateGaussian 0 Sx).prod (multivariateGaussian 0 Sβ))) P :=
  hasLaw_prod_fst (hasLaw_data_triple_prod_noise h)

private def indepMonomial {n d : ℕ} (m : DataCoordIdx n d → ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) → ℝ :=
  fun q ↦ (∏ i : Fin n, ∏ k : Fin d, (q.1 i k) ^ m (Sum.inl (i, k))) *
    ((∏ k : Fin d, (q.2.1 k) ^ m (Sum.inr (Sum.inl k))) *
      ((∏ k : Fin d, (q.2.2.1 k) ^ m (Sum.inr (Sum.inr k))) * (1 : ℝ)))

private lemma measurable_indepMonomial {n d : ℕ} (m : DataCoordIdx n d → ℕ) :
    Measurable (indepMonomial m) := by
  have hmX : Measurable (fun Xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin n, ∏ k : Fin d, (Xs i k) ^ m (Sum.inl (i, k))) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ Finset.measurable_prod Finset.univ fun k _ ↦
      ((EuclideanSpace.proj k).continuous.measurable.comp (measurable_pi_apply i)).pow_const _
  have hmx : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, (z k) ^ m (Sum.inr (Sum.inl k))) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (EuclideanSpace.proj k).continuous.measurable.pow_const _
  have hmβ : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∏ k : Fin d, (z k) ^ m (Sum.inr (Sum.inr k))) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      (EuclideanSpace.proj k).continuous.measurable.pow_const _
  exact (hmX.comp measurable_fst).mul ((hmx.comp (measurable_fst.comp measurable_snd)).mul
    ((hmβ.comp (measurable_fst.comp (measurable_snd.comp measurable_snd))).mul measurable_const))

omit [MeasurableSpace Ω] in
private lemma dataCoord_prod_eq_indepMonomial (X : Ω → Matrix (Fin n) (Fin d) ℝ)
    (x β : Ω → Fin d → ℝ) (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) (m : DataCoordIdx n d → ℕ) :
    (fun ω ↦ ∏ u : DataCoordIdx n d, (dataCoord (X ω) (x ω) (β ω) u) ^ m u) =
      indepMonomial m ∘ fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
        WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)) := by
  ext ω
  simp only [Function.comp_apply, indepMonomial, mul_one]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [dataCoord_inl, dataCoord_inr_inl, dataCoord_inr_inr]

/-- Independent Gaussian linear data has integrable moments of all orders and zero odd-degree
data moments (`HasZeroOddDataMoments`). -/
theorem hasZeroOddDataMoments_of_isIndependentLinearData
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasZeroOddDataMoments P X x β := by
  rw [hasZeroOddDataMoments_iff_multiIndex]
  have hΦ := indepDataLaw_eq h
  refine ⟨fun m ↦ ?_, fun m hodd ↦ ?_⟩
  · have hgX : Integrable (fun Xs : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin n, ∏ k : Fin d, (Xs i k) ^ m (Sum.inl (i, k)))
        (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx) :=
      Integrable.fintype_prod fun i ↦ by
        simpa using TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 Sx
          (fun k ↦ m (Sum.inl (i, k)))
    have hgx : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∏ k : Fin d, (z k) ^ m (Sum.inr (Sum.inl k))) (multivariateGaussian 0 Sx) := by
      simpa using TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 Sx
        (fun k ↦ m (Sum.inr (Sum.inl k)))
    have hgβ : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∏ k : Fin d, (z k) ^ m (Sum.inr (Sum.inr k))) (multivariateGaussian 0 Sβ) := by
      simpa using TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 Sβ
        (fun k ↦ m (Sum.inr (Sum.inr k)))
    rw [dataCoord_prod_eq_indepMonomial X x β ξ ξ_query m]
    refine hΦ.integrable_comp ?_
    rw [indepDataLaw_def]
    exact hgX.mul_prod (hgx.mul_prod (hgβ.mul_prod (integrable_const 1)))
  · let gX : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun Xs ↦
      ∏ i : Fin n, ∏ k : Fin d, (Xs i k) ^ m (Sum.inl (i, k))
    let gx : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      ∏ k : Fin d, (z k) ^ m (Sum.inr (Sum.inl k))
    let gβ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      ∏ k : Fin d, (z k) ^ m (Sum.inr (Sum.inr k))
    have heq_mono : indepMonomial m =
        fun q ↦ gX q.1 * (gx q.2.1 * (gβ q.2.2.1 * (1 : ℝ))) := rfl
    rw [dataCoord_prod_eq_indepMonomial X x β ξ ξ_query m,
      hΦ.integral_comp (measurable_indepMonomial m).aestronglyMeasurable, heq_mono,
      indepDataLaw_def]
    dsimp only
    rw [integral_prod_mul (f := gX)
        (g := fun r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin (n + 1) → ℝ) ↦ gx r.1 * (gβ r.2.1 * (1 : ℝ))),
      integral_prod_mul (f := gx)
        (g := fun r : EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ) ↦ gβ r.1 * (1 : ℝ)),
      integral_prod_mul (f := gβ) (g := fun _ : Fin (n + 1) → ℝ ↦ (1 : ℝ))]
    dsimp only [gX]
    rw [integral_fintype_prod_eq_prod
      (f := fun i (z : EuclideanSpace ℝ (Fin d)) ↦ ∏ k : Fin d, (z k) ^ m (Sum.inl (i, k)))]
    have hsum_odd : Odd ((∑ i : Fin n, ∑ k : Fin d, m (Sum.inl (i, k))) +
        ((∑ k : Fin d, m (Sum.inr (Sum.inl k))) + ∑ k : Fin d, m (Sum.inr (Sum.inr k)))) := by
      rwa [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at hodd
    rcases Nat.even_or_odd (∑ i : Fin n, ∑ k : Fin d, m (Sum.inl (i, k))) with h1_even | h1
    · have h2 : Odd ((∑ k : Fin d, m (Sum.inr (Sum.inl k))) +
          ∑ k : Fin d, m (Sum.inr (Sum.inr k))) := by
        rw [← Nat.not_even_iff_odd]
        intro h2_even
        exact (Nat.not_even_iff_odd.mpr hsum_odd) (h1_even.add h2_even)
      rcases Nat.even_or_odd (∑ k : Fin d, m (Sum.inr (Sum.inl k))) with hx_even | hx_odd
      · have hβ_odd : Odd (∑ k : Fin d, m (Sum.inr (Sum.inr k))) := by
          rw [← Nat.not_even_iff_odd]
          intro hβ_even
          exact (Nat.not_even_iff_odd.mpr h2) (hx_even.add hβ_even)
        have h0 : ∫ z : EuclideanSpace ℝ (Fin d), gβ z ∂multivariateGaussian 0 Sβ = 0 := by
          simpa [gβ] using
            TauCeti.Probability.integral_prod_pow_sub_multivariateGaussian_eq_zero_of_odd
              0 Sβ (fun k ↦ m (Sum.inr (Sum.inr k))) hβ_odd
        rw [h0, zero_mul, mul_zero, mul_zero]
      · have h0 : ∫ z : EuclideanSpace ℝ (Fin d), gx z ∂multivariateGaussian 0 Sx = 0 := by
          simpa [gx] using
            TauCeti.Probability.integral_prod_pow_sub_multivariateGaussian_eq_zero_of_odd
              0 Sx (fun k ↦ m (Sum.inr (Sum.inl k))) hx_odd
        rw [h0, zero_mul, mul_zero]
    · have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), Odd (∑ k : Fin d, m (Sum.inl (i, k))) := by
        by_contra hall
        push Not at hall
        exact (Nat.not_odd_iff_even.mpr (Finset.even_sum _ hall)) h1
      obtain ⟨i, _, hi⟩ := hex
      have h0 : (∫ x : EuclideanSpace ℝ (Fin d),
          ∏ k : Fin d, (x k) ^ m (Sum.inl (i, k)) ∂multivariateGaussian 0 Sx) = 0 := by
        simpa using TauCeti.Probability.integral_prod_pow_sub_multivariateGaussian_eq_zero_of_odd
          0 Sx (fun k ↦ m (Sum.inl (i, k))) hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, zero_mul]

/-- Independent Gaussian linear data satisfies `HasIndependentZeroOddNoise`. -/
theorem hasIndependentZeroOddNoise_of_isIndependentLinearData
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasIndependentZeroOddNoise P X x β ξ ξ_query := by
  have := h.isProbabilityMeasure
  rw [hasIndependentZeroOddNoise_def]
  have hind_raw : IndepFun (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω))
      (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)),
        WithLp.toLp 2 (x ω), WithLp.toLp 2 (β ω))) P :=
    ((indepFun_iff_hasLaw_prodMk_prod (hasLaw_data_triple h) h.hasLaw_noise).mpr
      (hasLaw_data_triple_prod_noise h)).symm
  let f₁ : (Fin (n + 1) → ℝ) → (Fin n → ℝ) × ℝ :=
    fun v ↦ (fun i ↦ v i.castSucc, v (Fin.last n))
  let f₂ : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
    fun q ↦ (Matrix.of fun i k ↦ (q.1 i).ofLp k, q.2.1.ofLp, q.2.2.ofLp)
  have hf₁ : Measurable f₁ :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc).prodMk
      (measurable_pi_apply (Fin.last n))
  have hf₂ : Measurable f₂ :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply k).comp
        (measurable_ofLp.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
      ((measurable_ofLp.comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_ofLp.comp (measurable_snd.comp measurable_snd)))
  have hind : IndepFun (fun ω ↦ (ξ ω, ξ_query ω)) (fun ω ↦ (X ω, x ω, β ω)) P := by
    have hcomp := hind_raw.comp hf₁ hf₂
    have hL : f₁ ∘ (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω)) = fun ω ↦ (ξ ω, ξ_query ω) := by
      funext ω; ext i <;> simp [f₁, noiseCoord_castSucc, noiseCoord_last]
    have hR : f₂ ∘ (fun ω ↦ ((fun i ↦ WithLp.toLp 2 (X ω i)),
        WithLp.toLp 2 (x ω), WithLp.toLp 2 (β ω))) = fun ω ↦ (X ω, x ω, β ω) := by
      funext ω; exact Prod.ext (Matrix.ext fun i k ↦ rfl) (Prod.ext rfl rfl)
    rwa [hL, hR] at hcomp
  obtain ⟨hm_int, hm_zero⟩ := hasZeroOddNoiseMoments_of_hasLaw_pi h.hasLaw_noise
  exact ⟨hind, h.aemeasurable_components, hm_int, hm_zero⟩

private def permSnoc {n : ℕ} (σp : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) fun i ↦ (σp i).castSucc
  invFun := Fin.lastCases (Fin.last n) fun i ↦ (σp.symm i).castSucc
  left_inv := Fin.lastCases (by simp) fun i ↦ by simp
  right_inv := Fin.lastCases (by simp) fun i ↦ by simp

/-- Verification of demonstration exchangeability (`HasExchangeableDemos`) for independent
Gaussian linear data. -/
theorem hasExchangeableDemos_of_isIndependentLinearData
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    HasExchangeableDemos P X x β ξ ξ_query := by
  refine hasExchangeableDemos_of_perm_map_eq h.aemeasurable_components fun σp ↦ ?_
  let Q := (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ×
    EuclideanSpace ℝ (Fin d) × (Fin (n + 1) → ℝ)
  let eX := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) σp.symm
  let eξ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) (permSnoc σp).symm
  let permMap : Q → Q := Prod.map eX (Prod.map id (Prod.map id eξ))
  let unpack : Q → Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ :=
    fun q ↦ (Matrix.of fun i k ↦ (q.1 i).ofLp k, q.2.1.ofLp, q.2.2.1.ofLp,
      fun i ↦ q.2.2.2 i.castSucc, q.2.2.2 (Fin.last n))
  have hperm_meas : Measurable permMap :=
    eX.measurable.prodMap (measurable_id.prodMap (measurable_id.prodMap eξ.measurable))
  have hunpack : Measurable unpack :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
      (measurable_pi_apply k).comp
        (measurable_ofLp.comp ((measurable_pi_apply i).comp measurable_fst))).prodMk
      ((measurable_ofLp.comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_ofLp.comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
            ((measurable_pi_apply (Fin.last n)).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
  have hmp_inv : (indepDataLaw n d Sx Sβ σ).map permMap = indepDataLaw n d Sx Sβ σ := by
    rw [indepDataLaw_def]
    exact ((measurePreserving_piCongrLeft (fun _ : Fin n ↦ multivariateGaussian 0 Sx) σp.symm).prod
      ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
        (measurePreserving_piCongrLeft
          (fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
          (permSnoc σp).symm)))).map_eq
  have hΦ := indepDataLaw_eq h
  have hperm_X (Xs : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : eX Xs i = Xs (σp i) := by
    simpa [eX] using MeasurableEquiv.piCongrLeft_apply_apply σp.symm
      (β := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) Xs (σp i)
  have hperm_ξ (η : Fin (n + 1) → ℝ) (r : Fin (n + 1)) : eξ η r = η (permSnoc σp r) := by
    simpa [eξ] using MeasurableEquiv.piCongrLeft_apply_apply (permSnoc σp).symm
      (β := fun _ : Fin (n + 1) ↦ ℝ) η (permSnoc σp r)
  have hleft : (fun ω ↦ (Matrix.of fun i ↦ X ω (σp i), x ω, β ω,
      fun i ↦ ξ ω (σp i), ξ_query ω)) = unpack ∘ permMap ∘ fun ω ↦
      ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
        WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)) := by
    ext ω
    · simp [unpack, permMap, hperm_X, hperm_ξ, permSnoc, noiseCoord_castSucc, noiseCoord_last]
    · simp [unpack, permMap]
    · simp [unpack, permMap]
    · simp [unpack, permMap, hperm_ξ, permSnoc, noiseCoord_castSucc]
    · simp [unpack, permMap, hperm_ξ, permSnoc, noiseCoord_last]
  have hright : (fun ω ↦ (X ω, x ω, β ω, ξ ω, ξ_query ω)) = unpack ∘ fun ω ↦
      ((fun i ↦ WithLp.toLp 2 (X ω i)), WithLp.toLp 2 (x ω),
        WithLp.toLp 2 (β ω), noiseCoord (ξ ω) (ξ_query ω)) := by
    ext ω <;> simp [unpack, noiseCoord_castSucc, noiseCoord_last]
  rw [hleft, hright, ← AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable
      (hperm_meas.comp_aemeasurable hΦ.aemeasurable),
    ← AEMeasurable.map_map_of_aemeasurable hperm_meas.aemeasurable hΦ.aemeasurable,
    hΦ.map_eq, hmp_inv,
    ← AEMeasurable.map_map_of_aemeasurable hunpack.aemeasurable hΦ.aemeasurable, hΦ.map_eq]

private lemma posDef_covMatrix_rows_of_isIndependentLinearData
    (hSx : Sx.PosDef) (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    (TauCeti.covMatrix
      (P.map fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X ω p.1 p.2))).PosDef := by
  have := h.isProbabilityMeasure
  let μx := multivariateGaussian 0 Sx
  let Z : Ω → EuclideanSpace ℝ (Fin n × Fin d) :=
    fun ω ↦ WithLp.toLp 2 (fun p : Fin n × Fin d ↦ X ω p.1 p.2)
  have hZ_meas : AEMeasurable Z P :=
    measurable_toLp.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp_aemeasurable
        ((measurable_pi_apply p.1).comp_aemeasurable h.aemeasurable_components.1))
  have hX_mem8 (i : Fin n) (k : Fin d) : MemLp (fun ω ↦ X ω i k) 8 P :=
    (h.hasLaw_X_row i).memLp_comp (IsGaussian.memLp_dual μx (EuclideanSpace.proj k) 8 (by simp))
  have hiindep : iIndepFun (fun i ω ↦ WithLp.toLp 2 (X ω i)) P :=
    (iIndepFun_iff_hasLaw_pi_pi (fun i ↦ h.hasLaw_X_row i)).mpr h.hasLaw_X_rows
  have hS_eq (i j : Fin n) (a b : Fin d) :
      TauCeti.covMatrix (P.map Z) (i, a) (j, b) = if i = j then Sx a b else 0 := by
    rw [TauCeti.covMatrix_apply, covariance_map
      (Measurable.aestronglyMeasurable
        (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin n × Fin d) ↦ z (i, a))))
      (Measurable.aestronglyMeasurable
        (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin n × Fin d) ↦ z (j, b))))
      hZ_meas]
    by_cases hij : i = j
    · subst hij
      have h_row := TauCeti.Probability.covMatrix_multivariateGaussian 0 hSx.posSemidef
      have h_eq : cov[fun ω ↦ X ω i a, fun ω ↦ X ω i b; P] =
          TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (X ω i)) a b := by
        rw [TauCeti.covMatrix_apply]
        exact (covariance_map
          (Measurable.aestronglyMeasurable
            (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z a)))
          (Measurable.aestronglyMeasurable
            (by fun_prop : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z b)))
          (h.hasLaw_X_row i).aemeasurable).symm
      have hcomp_a : (fun z : EuclideanSpace ℝ (Fin n × Fin d) ↦ z (i, a)) ∘ Z =
          fun ω ↦ X ω i a := rfl
      have hcomp_b : (fun z : EuclideanSpace ℝ (Fin n × Fin d) ↦ z (i, b)) ∘ Z =
          fun ω ↦ X ω i b := rfl
      rw [hcomp_a, hcomp_b, h_eq, (h.hasLaw_X_row i).map_eq, h_row]
      simp
    · simp only [hij, ↓reduceIte]
      have hind_ab : IndepFun (fun ω ↦ X ω i a) (fun ω ↦ X ω j b) P :=
        (hiindep.indepFun hij).comp (EuclideanSpace.proj a).continuous.measurable
          (EuclideanSpace.proj b).continuous.measurable
      exact hind_ab.covariance_eq_zero ((hX_mem8 i a).mono_exponent (by norm_num))
        ((hX_mem8 j b).mono_exponent (by norm_num))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (TauCeti.isHermitian_covMatrix _) fun v hv ↦ ?_
  have hquad : v ⬝ᵥ (TauCeti.covMatrix (P.map Z)).mulVec v =
      ∑ i : Fin n, (fun a ↦ v (i, a)) ⬝ᵥ Sx.mulVec (fun a ↦ v (i, a)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hS_eq i i a b]
      simp
    · intro j _ hji
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hS_eq i j a b]
      simp [hji.symm]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hex : ∃ i₀ : Fin n, (fun a ↦ v (i₀, a)) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext fun p ↦ congrFun (hall p.1) p.2)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [star_trivial, hquad]
  exact Finset.sum_pos' (fun i _ ↦ hSx.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i₀, Finset.mem_univ _, hSx.dotProduct_mulVec_pos hi₀⟩

/-- For independent Gaussian linear data with `0 < n`, `Sx.PosDef`, and `Sβ.PosDef`, `pgdRisk` is
strongly convex on `Set.univ`. -/
theorem pgdRisk_strongConvexOn_of_isIndependentLinearData
    (hn : 0 < n) (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    ∃ m > 0, StrongConvexOn (Set.univ : Set (Matrix (Fin d) (Fin d) ℝ)) m
      (pgdRisk P X x β ξ ξ_query) := by
  have := h.isProbabilityMeasure
  have h_data := hasZeroOddDataMoments_of_isIndependentLinearData h
  have h_noise := hasIndependentZeroOddNoise_of_isIndependentLinearData h
  have h_trip := hasLaw_data_triple h
  let μX := Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 Sx
  let μx := multivariateGaussian 0 Sx
  let μβ := multivariateGaussian 0 Sβ
  have hx_ind_raw : IndepFun (fun ω ↦ WithLp.toLp 2 (x ω))
      (fun ω ↦ (WithLp.toLp 2 (β ω), fun i ↦ WithLp.toLp 2 (X ω i))) P := by
    have hmp1 := (measurePreserving_prodAssoc μX μx μβ).symm
    have hmp2 := (Measure.measurePreserving_swap (μ := μX) (ν := μx)).prod (MeasurePreserving.id μβ)
    have hmp3 := measurePreserving_prodAssoc μx μX μβ
    have hmp4 := (MeasurePreserving.id μx).prod (Measure.measurePreserving_swap (μ := μX) (ν := μβ))
    have hpair := (hmp4.comp (hmp3.comp (hmp2.comp hmp1))).fun_comp_hasLaw h_trip
    have h_βX := (measurePreserving_snd (μ := μx) (ν := μβ.prod μX)).fun_comp_hasLaw hpair
    exact (indepFun_iff_hasLaw_prodMk_prod h.hasLaw_x h_βX).mpr hpair
  have hβ_ind_raw : IndepFun (fun ω ↦ WithLp.toLp 2 (β ω))
      (fun ω ↦ fun i ↦ WithLp.toLp 2 (X ω i)) P := by
    have hmp := (Measure.measurePreserving_swap (μ := μX) (ν := μβ)).comp
      ((MeasurePreserving.id μX).prod (measurePreserving_snd (μ := μx) (ν := μβ)))
    exact (indepFun_iff_hasLaw_prodMk_prod h.hasLaw_β h.hasLaw_X_rows).mpr
      (hmp.fun_comp_hasLaw h_trip)
  have hx_ind : IndepFun x (fun ω ↦ (β ω, X ω, (0 : Fin d → ℝ), (0 : Fin d → ℝ),
      (0 : Matrix (Fin n) (Fin d) ℝ))) P := by
    let f₂ : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) →
        (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) ×
        Matrix (Fin n) (Fin d) ℝ :=
      fun q ↦ (q.1.ofLp, Matrix.of fun i k ↦ (q.2 i).ofLp k, 0, 0, 0)
    have hf₂ : Measurable f₂ :=
      (measurable_ofLp.comp measurable_fst).prodMk
        ((measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
          (measurable_pi_apply k).comp
            (measurable_ofLp.comp ((measurable_pi_apply i).comp measurable_snd))).prodMk
          measurable_const)
    exact hx_ind_raw.comp measurable_ofLp hf₂
  have hβ_ind : IndepFun β (fun ω ↦ (X ω, (0 : Fin d → ℝ), (0 : Fin d → ℝ),
      (0 : Matrix (Fin n) (Fin d) ℝ))) P := by
    let f₂ : (Fin n → EuclideanSpace ℝ (Fin d)) →
        Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × Matrix (Fin n) (Fin d) ℝ :=
      fun q ↦ (Matrix.of fun i k ↦ (q i).ofLp k, 0, 0, 0)
    have hf₂ : Measurable f₂ :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦
        (measurable_pi_apply k).comp
          (measurable_ofLp.comp (measurable_pi_apply i))).prodMk measurable_const
    exact hβ_ind_raw.comp measurable_ofLp hf₂
  have hx_mem8 (k : Fin d) : MemLp (fun ω ↦ x ω k) 8 P :=
    h.hasLaw_x.memLp_comp (IsGaussian.memLp_dual μx (EuclideanSpace.proj k) 8 (by simp))
  have hβ_mem8 (k : Fin d) : MemLp (fun ω ↦ β ω k) 8 P :=
    h.hasLaw_β.memLp_comp (IsGaussian.memLp_dual μβ (EuclideanSpace.proj k) 8 (by simp))
  have hX_mem8 (i : Fin n) (k : Fin d) : MemLp (fun ω ↦ X ω i k) 8 P :=
    (h.hasLaw_X_row i).memLp_comp (IsGaussian.memLp_dual μx (EuclideanSpace.proj k) 8 (by simp))
  have hcov_x : (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (x ω))).PosDef := by
    rwa [h.hasLaw_x.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hSx.posSemidef]
  have hcov_β : (TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (β ω))).PosDef := by
    rwa [h.hasLaw_β.map_eq, TauCeti.Probability.covMatrix_multivariateGaussian 0 hSβ.posSemidef]
  have hξ_mem (i : Fin n) : MemLp (fun ω ↦ ξ ω i) 2 P := by
    refine (memLp_two_iff_integrable_sq
      ((measurable_pi_apply i).comp_aemeasurable h_noise.2.1.2.2.2.1).aestronglyMeasurable).mpr ?_
    simpa [Fin.prod_univ_two, sq] using h_noise.2.2.1 2 (fun _ ↦ i.castSucc)
  have hξ_zero (i : Fin n) : ∫ ω, ξ ω i ∂P = 0 := by
    simpa [Fin.prod_univ_one] using h_noise.2.2.2 1 (fun _ ↦ i.castSucc) odd_one
  have hξ_ind : IndepFun ξ (fun ω ↦ (X ω, x ω, β ω)) P :=
    h_noise.1.comp measurable_fst measurable_id
  have hξq_mem : MemLp ξ_query 2 P := by
    refine (memLp_two_iff_integrable_sq h_noise.2.1.2.2.2.2.aestronglyMeasurable).mpr ?_
    simpa [Fin.prod_univ_two, sq] using h_noise.2.2.1 2 (fun _ ↦ Fin.last n)
  exact pgdRisk_strongConvexOn_of_signal_decomp hn hξ_mem hξ_zero hξ_ind hξq_mem
    (fun _ ↦ (add_zero _).symm) (fun _ ↦ (add_zero _).symm) (fun _ ↦ (add_zero _).symm)
    hx_ind hβ_ind (indepFun_const_right X ((0 : Fin d → ℝ), (0 : Fin d → ℝ),
      (0 : Matrix (Fin n) (Fin d) ℝ)))
    hx_mem8 (fun _ ↦ MemLp.zero) hβ_mem8 (fun _ ↦ MemLp.zero) hX_mem8 (fun _ _ ↦ MemLp.zero)
    hcov_x hcov_β (posDef_covMatrix_rows_of_isIndependentLinearData hSx h)

/-- Optimal risk equivalence instantiated for independent Gaussian linear data: optimal risks of
PGD, linear attention, WPGD, and H3 SSM coincide, and any optimal PGD parameter induces an optimal
all-ones H3 SSM. -/
theorem optRisk_equivalence_of_isIndependentLinearData
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    optPgdRisk P X x β ξ ξ_query = optAttRisk P X x β ξ ξ_query ∧
    optWpgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    optPgdRisk P X x β ξ ξ_query = optSsmRisk P X x β ξ ξ_query ∧
    ∀ W : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W = optPgdRisk P X x β ξ ξ_query →
      ssmRisk P X x β ξ ξ_query (ssmWkOfWpgd W) (ssmWqOfWpgd (d := d))
        (ssmWvOfWpgd (d := d)) (ssmHeadOfWpgd (d := d)) (fun _ ↦ 1) =
        optSsmRisk P X x β ξ ξ_query := by
  have h1 := optRisk_equivalence (hasZeroOddDataMoments_of_isIndependentLinearData h)
    (hasIndependentZeroOddNoise_of_isIndependentLinearData h)
  have h2 := h1.2.2 (hasExchangeableDemos_of_isIndependentLinearData h)
  exact ⟨h1.1, h1.2.1, h2.1, h2.2⟩

/-- Strong-convexity uniqueness and predictor agreement instantiated for independent Gaussian
linear data when `0 < n`, `Sx.PosDef`, and `Sβ.PosDef`: unique optimal PGD parameter `W_opt`,
canonical attention attains `optAttRisk`, and every optimal linear-attention predictor agrees
`P`-a.e. with `pgdPred W_opt`. -/
theorem optAttPred_ae_eq_optPgdPred_of_isIndependentLinearData
    (hn : 0 < n) (hSx : Sx.PosDef) (hSβ : Sβ.PosDef)
    (h : IsIndependentLinearData P Sx Sβ σ X x β ξ ξ_query) :
    ∃! W_opt : Matrix (Fin d) (Fin d) ℝ,
      pgdRisk P X x β ξ ξ_query W_opt = optPgdRisk P X x β ξ ξ_query ∧
      attRisk P X x β ξ ξ_query (attWkOfPgd (d := d)) (attWqOfPgd W_opt)
        (attWvOfPgd (d := d)) (attHeadOfPgd (d := d)) = optAttRisk P X x β ξ ξ_query ∧
      ∀ (Wk Wq Wv : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (v : Fin (d + 1) → ℝ),
        attRisk P X x β ξ ξ_query Wk Wq Wv v = optAttRisk P X x β ξ ξ_query →
        attEffectiveWeight Wk Wq Wv v = W_opt ∧
        (fun ω ↦ attPred Wk Wq Wv v (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) =ᵐ[P]
          (fun ω ↦ pgdPred W_opt (X ω) (linearDemoLabels (X ω) (β ω) (ξ ω)) (x ω)) := by
  obtain ⟨m, hm, hsc⟩ := pgdRisk_strongConvexOn_of_isIndependentLinearData hn hSx hSβ h
  exact optAttPred_ae_eq_optPgdPred (hasZeroOddDataMoments_of_isIndependentLinearData h)
    (hasIndependentZeroOddNoise_of_isIndependentLinearData h) hm hsc

end IndependentAPI

end Papers.arxiv_2407_10005
