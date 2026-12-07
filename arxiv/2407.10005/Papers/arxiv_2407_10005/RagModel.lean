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
public import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Retrieval-Augmented Generation (RAG) Linear Data Model

Formalizes the RAG correlated linear data model (Eq. (9), Eq. (35)),
its canonical product construction, conditional and marginal row Gaussian laws, and verification
of Assumptions 1 and 2 together with demonstration exchangeability (`HasExchangeableDemos`).

## Main declarations

* `Papers.arxiv_2407_10005.ragSignalBase`, `Papers.arxiv_2407_10005.ragSignalMap`,
  `Papers.arxiv_2407_10005.ragSignalLaw`, `Papers.arxiv_2407_10005.ragNoiseLaw`,
  `Papers.arxiv_2407_10005.ragDataLaw`, `Papers.arxiv_2407_10005.IsRagLinearData`.
* `Papers.arxiv_2407_10005.isRagLinearData_canonical`,
  `Papers.arxiv_2407_10005.ragRowConditionalLaw`,
  `Papers.arxiv_2407_10005.hasLaw_dataCoord_of_isRagLinearData`,
  `Papers.arxiv_2407_10005.hasLaw_ragRow_marginal`,
  `Papers.arxiv_2407_10005.hasLaw_ragRow_stdGaussian`.
* `Papers.arxiv_2407_10005.hasZeroOddDataMoments_of_isRagLinearData`,
  `Papers.arxiv_2407_10005.hasIndependentZeroOddNoise_of_isRagLinearData`,
  `Papers.arxiv_2407_10005.hasExchangeableDemos_of_isRagLinearData`.

## Source correspondence

* `sec/main.tex`: lines 33–43 (Eq. (9)).
* `app/proof_rag.tex`: lines 1–36 (Eq. (35)).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal

namespace Papers.arxiv_2407_10005

/-! ### 1. RAG data distribution and conditional/marginal specializations -/

section RagDataDistribution

/-- Base product measure for independent `(x, β, (g₁, …, gₙ))` with `N(0, I_d)` factors. -/
@[expose] def ragSignalBase (n d : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).prod
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))))

theorem ragSignalBase_def (n d : ℕ) : ragSignalBase n d =
    (stdGaussian (EuclideanSpace ℝ (Fin d))).prod ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- `ragSignalBase n d` is a probability measure. -/
instance isProbabilityMeasure_ragSignalBase (n d : ℕ) :
    IsProbabilityMeasure (ragSignalBase n d) := by
  rw [ragSignalBase_def]; infer_instance

/-- Latent-to-observable RAG signal map sending `(x, β, G)` to `((α x + γ gᵢ)ᵢ, x, β)`. -/
@[expose] def ragSignalMap {n d : ℕ} (α γ : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) →
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) :=
  fun p ↦ (Matrix.of fun i k ↦ α * p.1 k + γ * p.2.2 i k, p.1.ofLp, p.2.1.ofLp)

theorem ragSignalMap_def {n d : ℕ} (α γ : ℝ) : ragSignalMap (n := n) (d := d) α γ = fun p ↦
    (Matrix.of fun i k ↦ α * p.1 k + γ * p.2.2 i k, p.1.ofLp, p.2.1.ofLp) := by rfl

private lemma measurable_ofLp {d : ℕ} :
    Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp) :=
  (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

/-- Measurability of `ragSignalMap`. -/
theorem measurable_ragSignalMap {n d : ℕ} (α γ : ℝ) :
    Measurable (ragSignalMap (n := n) (d := d) α γ) := by
  rw [ragSignalMap_def]
  refine (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_).prodMk
    ((measurable_ofLp.comp measurable_fst).prodMk
      (measurable_ofLp.comp (measurable_fst.comp measurable_snd)))
  exact (measurable_const.mul
      ((measurable_pi_apply k).comp (measurable_ofLp.comp measurable_fst))).add
    (measurable_const.mul ((measurable_pi_apply k).comp
      (measurable_ofLp.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))))

/-- Joint law of `(X, x, β)` in the RAG linear model with parameters `(α, γ)`. -/
@[expose] def ragSignalLaw (n d : ℕ) (α γ : ℝ) :
    Measure (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) :=
  (ragSignalBase n d).map (ragSignalMap α γ)

theorem ragSignalLaw_def (n d : ℕ) (α γ : ℝ) :
    ragSignalLaw n d α γ = (ragSignalBase n d).map (ragSignalMap α γ) := by rfl

/-- `ragSignalLaw n d α γ` is a probability measure. -/
instance isProbabilityMeasure_ragSignalLaw (n d : ℕ) (α γ : ℝ) :
    IsProbabilityMeasure (ragSignalLaw n d α γ) := by
  rw [ragSignalLaw_def]; infer_instance

/-- Joint law of `(ξ₁, …, ξₙ, ξ_query)` as i.i.d. `N(0, σ²)`. -/
@[expose] def ragNoiseLaw (n : ℕ) (σ : ℝ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))

theorem ragNoiseLaw_def (n : ℕ) (σ : ℝ) :
    ragNoiseLaw n σ =
      Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by rfl

/-- `ragNoiseLaw n σ` is a probability measure. -/
instance isProbabilityMeasure_ragNoiseLaw (n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (ragNoiseLaw n σ) := by
  rw [ragNoiseLaw_def]
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  infer_instance

/-- Canonical pushforward law of `((X, x, β), noiseCoord ξ ξ_query)` for the retrieval-augmented
Gaussian linear model. -/
@[expose] def ragDataLaw (n d : ℕ) (α γ σ : ℝ) :
    Measure ((Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ)) :=
  ((ragSignalBase n d).prod (ragNoiseLaw n σ)).map (Prod.map (ragSignalMap α γ) id)

theorem ragDataLaw_def (n d : ℕ) (α γ σ : ℝ) : ragDataLaw n d α γ σ =
    ((ragSignalBase n d).prod (ragNoiseLaw n σ)).map (Prod.map (ragSignalMap α γ) id) := by rfl

/-- Factorization of `ragDataLaw` as the product of `ragSignalLaw` and `ragNoiseLaw`. -/
theorem ragDataLaw_eq_prod (n d : ℕ) (α γ σ : ℝ) :
    ragDataLaw n d α γ σ = (ragSignalLaw n d α γ).prod (ragNoiseLaw n σ) := by
  rw [ragDataLaw_def, ragSignalLaw_def,
    ← Measure.map_prod_map _ _ (measurable_ragSignalMap α γ) measurable_id, Measure.map_id]

/-- `ragDataLaw n d α γ σ` is a probability measure. -/
instance isProbabilityMeasure_ragDataLaw (n d : ℕ) (α γ σ : ℝ) :
    IsProbabilityMeasure (ragDataLaw n d α γ σ) := by
  rw [ragDataLaw_eq_prod]; infer_instance

/-- Predicate asserting that `(X, x, β, ξ, ξ_query)` on `(Ω, P)` follow `ragDataLaw n d α γ σ`. -/
@[expose] def IsRagLinearData {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    (α γ σ : ℝ) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : Prop :=
  HasLaw (fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) (ragDataLaw n d α γ σ) P

theorem isRagLinearData_def {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (P : Measure Ω)
    (α γ σ : ℝ) (X : Ω → Matrix (Fin n) (Fin d) ℝ) (x β : Ω → Fin d → ℝ)
    (ξ : Ω → Fin n → ℝ) (ξ_query : Ω → ℝ) : IsRagLinearData P α γ σ X x β ξ ξ_query ↔
      HasLaw (fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)))
        (ragDataLaw n d α γ σ) P := Iff.rfl

/-- Canonical realization of `IsRagLinearData` on `(ragSignalBase n d).prod (ragNoiseLaw n σ)`. -/
theorem isRagLinearData_canonical (n d : ℕ) (α γ σ : ℝ) :
    IsRagLinearData ((ragSignalBase n d).prod (ragNoiseLaw n σ)) α γ σ
      (fun ω ↦ Matrix.of fun i k ↦ α * ω.1.1 k + γ * ω.1.2.2 i k)
      (fun ω ↦ ω.1.1.ofLp) (fun ω ↦ ω.1.2.1.ofLp)
      (fun ω i ↦ ω.2 i.castSucc) (fun ω ↦ ω.2 (Fin.last n)) := by
  rw [isRagLinearData_def, ragDataLaw_def]
  have hfn : (fun ω : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
        ((Matrix.of fun i k ↦ α * ω.1.1 k + γ * ω.1.2.2 i k, ω.1.1.ofLp, ω.1.2.1.ofLp),
          noiseCoord (fun i ↦ ω.2 i.castSucc) (ω.2 (Fin.last n)))) =
      Prod.map (ragSignalMap (n := n) (d := d) α γ) id := by
    funext ω; exact Prod.ext rfl (funext (Fin.lastCases (by simp) (fun i ↦ by simp)))
  rw [hfn]; exact hasLaw_map ((measurable_ragSignalMap α γ).prodMap measurable_id).aemeasurable

/-- Conditional distribution of `xᵢ = α x₀ + γ gᵢ` given a fixed query `x₀`: `N(α x₀, γ² I_d)`. -/
theorem ragRowConditionalLaw {d : ℕ} (α γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun g ↦ α • x₀ + γ • g) =
      multivariateGaussian (α • x₀) (γ ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  simpa [multivariateGaussian_zero_one] using
    TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one (α • x₀) γ

/-- Marginal joint law of `(X, x, β)` under `IsRagLinearData`. -/
theorem hasLaw_ragSignal {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ (X ω, x ω, β ω)) (ragSignalLaw n d α γ) P := by
  have hf := (hasLaw_map measurable_fst.aemeasurable (P := ragDataLaw n d α γ σ)).comp h_rag
  rwa [ragDataLaw_eq_prod, Measure.map_fst_prod, measure_univ, one_smul] at hf

/-- Marginal law of the label noise vector `noiseCoord ξ ξ_query` under `IsRagLinearData`. -/
theorem hasLaw_ragNoise {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ} (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω)) (ragNoiseLaw n σ) P := by
  have hs := (hasLaw_map measurable_snd.aemeasurable (P := ragDataLaw n d α γ σ)).comp h_rag
  rwa [ragDataLaw_eq_prod, Measure.map_snd_prod, measure_univ, one_smul] at hs

private def ragLatentPack {n d : ℕ} :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (DataCoordIdx n d) :=
  fun q ↦ WithLp.toLp 2 fun idx : DataCoordIdx n d ↦ match idx with
    | Sum.inl (i, k) => q.2.2 i k
    | Sum.inr (Sum.inl k) => q.1 k
    | Sum.inr (Sum.inr k) => q.2.1 k

private lemma measurable_ragLatentPack {n d : ℕ} :
    Measurable (ragLatentPack (n := n) (d := d)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : DataCoordIdx n d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun idx ↦ ?_)
  rcases idx with ⟨i, k⟩ | (k | k)
  · exact (measurable_pi_apply k).comp
      (measurable_ofLp.comp ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  · exact (measurable_pi_apply k).comp (measurable_ofLp.comp measurable_fst)
  · exact (measurable_pi_apply k).comp (measurable_ofLp.comp (measurable_fst.comp measurable_snd))

private lemma ragSignalBase_map_latentPack (n d : ℕ) :
    (ragSignalBase n d).map (ragLatentPack (n := n) (d := d)) =
      stdGaussian (EuclideanSpace ℝ (DataCoordIdx n d)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (DataCoordIdx n d)); ext t
  let tx : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ t (Sum.inr (Sum.inl k))
  let tβ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun k ↦ t (Sum.inr (Sum.inr k))
  let tg : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 fun k ↦ t (Sum.inl (i, k))
  have hinner (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :
      ⟪ragLatentPack q, t⟫ = ⟪q.1, tx⟫ + (⟪q.2.1, tβ⟫ + ∑ i : Fin n, ⟪q.2.2 i, tg i⟫) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ragLatentPack]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]; simp [tx, tβ, tg]; ring
  have hnorm : (‖t‖ : ℂ) ^ 2 =
      (‖tx‖ : ℂ) ^ 2 + ((‖tβ‖ : ℂ) ^ 2 + ∑ i : Fin n, (‖tg i‖ : ℂ) ^ 2) := by
    have hnormR : ‖t‖ ^ 2 = ‖tx‖ ^ 2 + (‖tβ‖ ^ 2 + ∑ i : Fin n, ‖tg i‖ ^ 2) := by
      simp only [EuclideanSpace.real_norm_sq_eq, tx, tβ, tg]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]; ring
    exact_mod_cast hnormR
  rw [charFun_apply, integral_map measurable_ragLatentPack.aemeasurable (by fun_prop),
    charFun_stdGaussian, hnorm]
  have hexp (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :
      Complex.exp (↑⟪ragLatentPack q, t⟫ * Complex.I) =
        Complex.exp (↑⟪q.1, tx⟫ * Complex.I) * (Complex.exp (↑⟪q.2.1, tβ⟫ * Complex.I) *
          ∏ i : Fin n, Complex.exp (↑⟪q.2.2 i, tg i⟫ * Complex.I)) := by
    rw [hinner q, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sum,
      add_mul, add_mul, Finset.sum_mul, Complex.exp_add, Complex.exp_add, Complex.exp_sum]
  simp_rw [hexp]
  rw [ragSignalBase_def,
    integral_prod_mul (f := fun u : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑⟪u, tx⟫ * Complex.I))
      (g := fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        Complex.exp (↑⟪p.1, tβ⟫ * Complex.I) *
          ∏ i : Fin n, Complex.exp (↑⟪p.2 i, tg i⟫ * Complex.I)),
    integral_prod_mul (f := fun u : EuclideanSpace ℝ (Fin d) ↦ Complex.exp (↑⟪u, tβ⟫ * Complex.I))
      (g := fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin n, Complex.exp (↑⟪G i, tg i⟫ * Complex.I)),
    integral_fintype_prod_eq_prod (f := fun i (u : EuclideanSpace ℝ (Fin d)) ↦
      Complex.exp (↑⟪u, tg i⟫ * Complex.I))]
  have hc (u : EuclideanSpace ℝ (Fin d)) :
      (∫ z : EuclideanSpace ℝ (Fin d), Complex.exp (↑⟪z, u⟫ * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = Complex.exp (-↑(‖u‖ ^ 2) / 2) := by
    simpa [charFun_apply] using charFun_stdGaussian u
  rw [hc tx, hc tβ]; simp_rw [hc, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1; push_cast; simp [Finset.sum_neg_distrib, ← Finset.sum_div]; ring

/-- Latent factor matrix `L` mapping `(G, x, β)` to `(X, x, β)`. -/
@[expose] def ragLatentMatrix (n d : ℕ) (α γ : ℝ) :
    Matrix (DataCoordIdx n d) (DataCoordIdx n d) ℝ :=
  Matrix.of fun u v ↦ match u, v with
    | Sum.inl (i, k), Sum.inl (i', k') => if i = i' ∧ k = k' then γ else 0
    | Sum.inl (_, k), Sum.inr (Sum.inl k') => if k = k' then α else 0
    | Sum.inr (Sum.inl k), Sum.inr (Sum.inl k') => if k = k' then 1 else 0
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => if k = k' then 1 else 0
    | _, _ => 0

private lemma ragLatentMatrix_toEuclideanLin {n d : ℕ} (α γ : ℝ)
    (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :
    (ragLatentMatrix n d α γ).toEuclideanLin (ragLatentPack q) =
      WithLp.toLp 2 (dataCoord (ragSignalMap α γ q).1 (ragSignalMap α γ q).2.1
        (ragSignalMap α γ q).2.2) := by
  ext u; change ∑ v : DataCoordIdx n d, ragLatentMatrix n d α γ u v * ragLatentPack q v = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases u with ⟨i, k⟩ | (k | k)
  · simp [ragLatentMatrix, ragLatentPack, ragSignalMap_def, ite_and, add_comm]
  · simp [ragLatentMatrix, ragLatentPack, ragSignalMap_def]
  · simp [ragLatentMatrix, ragLatentPack, ragSignalMap_def]

/-- Under `IsRagLinearData`, `(X, x, β)` follows a centered multivariate Gaussian law. -/
theorem hasLaw_dataCoord_of_isRagLinearData {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (dataCoord (X ω) (x ω) (β ω)))
      (multivariateGaussian 0 (ragLatentMatrix n d α γ * (ragLatentMatrix n d α γ)ᵀ)) P := by
  let g : Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) →
      EuclideanSpace ℝ (DataCoordIdx n d) := fun q ↦ WithLp.toLp 2 (dataCoord q.1 q.2.1 q.2.2)
  have hg : Measurable g := by
    refine (PiLp.continuous_toLp 2 (fun _ : DataCoordIdx n d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun u ↦ ?_)
    rcases u with ⟨i, k⟩ | (k | k)
    · exact (measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)
    · exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)
  have hlaw_sig : HasLaw g
      (multivariateGaussian 0 (ragLatentMatrix n d α γ * (ragLatentMatrix n d α γ)ᵀ))
      (ragSignalLaw n d α γ) := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [ragSignalLaw_def, Measure.map_map hg (measurable_ragSignalMap α γ)]
    have hcomp : g ∘ ragSignalMap α γ =
        (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
          (ragLatentMatrix n d α γ).toEuclideanLin z) ∘ ragLatentPack :=
      funext fun q ↦ (ragLatentMatrix_toEuclideanLin α γ q).symm
    have hm_lin : Measurable (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
        (ragLatentMatrix n d α γ).toEuclideanLin z) :=
      (ragLatentMatrix n d α γ).toEuclideanLin.continuous_of_finiteDimensional.measurable
    rw [hcomp, ← Measure.map_map hm_lin measurable_ragLatentPack,
      ragSignalBase_map_latentPack, ← multivariateGaussian_zero_one]
    simpa using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (DataCoordIdx n d)) Matrix.PosSemidef.one
      (ragLatentMatrix n d α γ) 0
  exact hlaw_sig.comp (hasLaw_ragSignal h_rag)

/-- Each demonstration vector `X i` in the RAG model has marginal law `N(0, (α² + γ²) I_d)`. -/
theorem hasLaw_ragRow_marginal {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (i : Fin n) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (X ω i))
      (multivariateGaussian 0 ((α ^ 2 + γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hS : (ragLatentMatrix n d α γ * (ragLatentMatrix n d α γ)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same (ragLatentMatrix n d α γ)
  let f : Fin d → DataCoordIdx n d := fun k ↦ Sum.inl (i, k)
  have hm_proj : Measurable (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
      WithLp.toLp 2 fun k ↦ z (f k)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (EuclideanSpace.proj (f k)).continuous.measurable)
  have hsub : (ragLatentMatrix n d α γ * (ragLatentMatrix n d α γ)ᵀ).submatrix f f =
      (α ^ 2 + γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, f]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab; simp [ragLatentMatrix, ite_and, sq, add_comm]
    · simp [ragLatentMatrix, ite_and, hab]
  have hlaw_f : HasLaw (fun z : EuclideanSpace ℝ (DataCoordIdx n d) ↦
      WithLp.toLp 2 fun k ↦ z (f k))
      (multivariateGaussian 0 ((α ^ 2 + γ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
      (multivariateGaussian 0 (ragLatentMatrix n d α γ * (ragLatentMatrix n d α γ)ᵀ)) := by
    refine ⟨hm_proj.aemeasurable, ?_⟩
    simpa [hsub, show WithLp.toLp 2 (fun _ : Fin d ↦ (0 : ℝ)) = 0 from rfl] using
      TauCeti.Probability.map_comp_multivariateGaussian
        (0 : EuclideanSpace ℝ (DataCoordIdx n d)) hS f
  simpa [Function.comp_def, f, dataCoord_inl] using
    hlaw_f.comp (hasLaw_dataCoord_of_isRagLinearData h_rag)

/-- Under the unit-variance normalization `γ² = 1 - α²`, each demonstration vector `X i` in
`IsRagLinearData` has standard Gaussian law `N(0, I_d)`. -/
theorem hasLaw_ragRow_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (hγ : γ ^ 2 = 1 - α ^ 2) (i : Fin n) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (X ω i)) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  have hsum : α ^ 2 + γ ^ 2 = 1 := by linarith
  simpa [hsum] using hasLaw_ragRow_marginal h_rag i

end RagDataDistribution

/-! ### 2. Verification of Assumptions 1 and 2 and demonstration exchangeability -/

section RagAssumptions

variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- Every retrieval-augmented Gaussian linear model `IsRagLinearData` satisfies
`HasZeroOddDataMoments`. -/
theorem hasZeroOddDataMoments_of_isRagLinearData {P : Measure Ω} {α γ σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    HasZeroOddDataMoments P X x β :=
  hasZeroOddDataMoments_of_hasLaw_multivariateGaussian (hasLaw_dataCoord_of_isRagLinearData h_rag)

/-- Every retrieval-augmented Gaussian linear model `IsRagLinearData` satisfies
`HasIndependentZeroOddNoise`. -/
theorem hasIndependentZeroOddNoise_of_isRagLinearData {P : Measure Ω} {α γ σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    HasIndependentZeroOddNoise P X x β ξ ξ_query := by
  have hprob : IsProbabilityMeasure P := h_rag.isProbabilityMeasure
  have hsig := hasLaw_ragSignal h_rag; have hnoi := hasLaw_ragNoise h_rag
  have hind_nc : IndepFun (fun ω ↦ (X ω, x ω, β ω)) (fun ω ↦ noiseCoord (ξ ω) (ξ_query ω)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hsig hnoi).mpr
      (by rwa [isRagLinearData_def, ragDataLaw_eq_prod] at h_rag)
  have hm_un1 : Measurable (fun η : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ η i.castSucc) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc
  have hm_un2 : Measurable (fun η : Fin (n + 1) → ℝ ↦ η (Fin.last n)) :=
    measurable_pi_apply (Fin.last n)
  have hind : IndepFun (fun ω ↦ (ξ ω, ξ_query ω)) (fun ω ↦ (X ω, x ω, β ω)) P := by
    have heq : (fun ω ↦ (fun i : Fin n ↦ noiseCoord (ξ ω) (ξ_query ω) i.castSucc,
        noiseCoord (ξ ω) (ξ_query ω) (Fin.last n))) = fun ω ↦ (ξ ω, ξ_query ω) := by
      ext ω i <;> simp
    simpa [Function.comp_def, heq] using hind_nc.symm.comp (hm_un1.prodMk hm_un2) measurable_id
  have hm_sig := hsig.aemeasurable; have hm_noi := hnoi.aemeasurable
  have hm_ξ : AEMeasurable ξ P := by
    simpa [Function.comp_def, noiseCoord_castSucc] using hm_un1.comp_aemeasurable hm_noi
  have hm_ξq : AEMeasurable ξ_query P := by
    simpa [Function.comp_def, noiseCoord_last] using hm_un2.comp_aemeasurable hm_noi
  have hmoments := hasZeroOddNoiseMoments_of_hasLaw_pi hnoi
  refine ⟨hind, ⟨measurable_fst.comp_aemeasurable hm_sig,
    (measurable_fst.comp measurable_snd).comp_aemeasurable hm_sig,
    (measurable_snd.comp measurable_snd).comp_aemeasurable hm_sig, hm_ξ, hm_ξq⟩,
    hmoments.1, hmoments.2⟩

/-- Demonstration exchangeability (`HasExchangeableDemos`) for the RAG linear data model. -/
theorem hasExchangeableDemos_of_isRagLinearData {P : Measure Ω} {α γ σ : ℝ}
    {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    HasExchangeableDemos P X x β ξ ξ_query := by
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  refine hasExchangeableDemos_of_perm_map_eq
      (hasIndependentZeroOddNoise_of_isRagLinearData h_rag).2.1 fun τ ↦ ?_
  let e_noise : Fin (n + 1) ≃ Fin (n + 1) :=
    { toFun := Fin.lastCases (Fin.last n) fun i ↦ (τ i).castSucc
      invFun := Fin.lastCases (Fin.last n) fun i ↦ (τ.symm i).castSucc
      left_inv := fun r ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp
      right_inv := fun r ↦ by refine Fin.lastCases ?_ (fun i ↦ ?_) r <;> simp }
  let perm_G := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) τ.symm
  let perm_η := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) ↦ ℝ) e_noise.symm
  have hmp : MeasurePreserving (Prod.map (fun q ↦ (q.1, q.2.1, perm_G q.2.2)) perm_η)
      ((ragSignalBase n d).prod (ragNoiseLaw n σ))
      ((ragSignalBase n d).prod (ragNoiseLaw n σ)) :=
    ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod (measurePreserving_piCongrLeft
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) τ.symm))).prod
      (measurePreserving_piCongrLeft
        (fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) e_noise.symm)
  have hG_apply (G : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : perm_G G i = G (τ i) := by
    simpa [perm_G] using MeasurableEquiv.piCongrLeft_apply_apply τ.symm
      (β := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin d)) G (τ i)
  have hη_apply (η : Fin (n + 1) → ℝ) (r : Fin (n + 1)) : perm_η η r = η (e_noise r) := by
    simpa [perm_η] using MeasurableEquiv.piCongrLeft_apply_apply e_noise.symm
      (β := fun _ : Fin (n + 1) ↦ ℝ) η (e_noise r)
  let obs_of_data :
      ((Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ)) →
        Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ :=
    fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, fun i ↦ p.2 i.castSucc, p.2 (Fin.last n))
  let perm_obs :
      Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ →
        Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ) × (Fin n → ℝ) × ℝ :=
    fun p ↦ (Matrix.of fun i ↦ p.1 (τ i), p.2.1, p.2.2.1, fun i ↦ p.2.2.2.1 (τ i), p.2.2.2.2)
  have hm_obs : Measurable obs_of_data :=
    measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk
      ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd).prodMk
        ((measurable_pi_apply (Fin.last n)).comp measurable_snd))))
  have hm_perm_obs : Measurable perm_obs :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst).prodMk
      (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
        ((measurable_pi_iff.mpr fun i ↦
          (measurable_pi_apply (τ i)).comp measurable_snd.snd.snd.fst).prodMk
          measurable_snd.snd.snd.snd)))
  have hcomm : (perm_obs ∘ obs_of_data) ∘ Prod.map (ragSignalMap α γ) id =
      (obs_of_data ∘ Prod.map (ragSignalMap α γ) id) ∘
        Prod.map (fun q ↦ (q.1, q.2.1, perm_G q.2.2)) perm_η := by
    ext ω <;> simp [perm_obs, obs_of_data, ragSignalMap_def, hG_apply, hη_apply, e_noise]
  have hL : (fun ω ↦
      (Matrix.of (fun i ↦ X ω (τ i)), x ω, β ω, fun i ↦ ξ ω (τ i), ξ_query ω)) =
      (perm_obs ∘ obs_of_data) ∘
        (fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) := by
    ext ω <;> simp [obs_of_data, perm_obs]
  have hR : (fun ω ↦ (X ω, x ω, β ω, ξ ω, ξ_query ω)) =
      obs_of_data ∘ (fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) := by
    ext ω <;> simp [obs_of_data]
  rw [hL, hR, ← AEMeasurable.map_map_of_aemeasurable (hm_perm_obs.comp hm_obs).aemeasurable
    h_rag.aemeasurable, ← AEMeasurable.map_map_of_aemeasurable hm_obs.aemeasurable
    h_rag.aemeasurable, h_rag.map_eq, ragDataLaw_def,
    Measure.map_map (hm_perm_obs.comp hm_obs) ((measurable_ragSignalMap α γ).prodMap measurable_id),
    Measure.map_map hm_obs ((measurable_ragSignalMap α γ).prodMap measurable_id),
    hcomm, ← Measure.map_map (hm_obs.comp ((measurable_ragSignalMap α γ).prodMap measurable_id))
      hmp.measurable, hmp.map_eq]

end RagAssumptions

end Papers.arxiv_2407_10005
