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

public import Papers.arxiv_2407_10005.RagModel
public import Papers.arxiv_2407_10005.GaussianMoments

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Population Risk for the RAG Linear Model

Derives the exact closed-form constant, linear, quadratic, and total PGD risk formulas in the
RAG linear data model (`IsRagLinearData`), corresponding to `app/proof_rag.tex` lines 41–105.

## Main declarations

* `Papers.arxiv_2407_10005.ragA1`, `Papers.arxiv_2407_10005.ragA2`,
  `Papers.arxiv_2407_10005.ragA3`.
* `Papers.arxiv_2407_10005.pgdConstTerm_rag_eq`,
  `Papers.arxiv_2407_10005.pgdLinTerm_rag_eq`,
  `Papers.arxiv_2407_10005.pgdQuadObj_rag_eq`,
  `Papers.arxiv_2407_10005.pgdRisk_rag_eq`.

## Source correspondence

* `app/proof_rag.tex`: lines 41–105 (Eq. (38)).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_10005

section RagRiskFormula

/-! ### 1. Moment coefficients and standard-Gaussian helper integrals -/

/-- Fourth-moment scalar coefficient `A₁` of `traceN1 W` in the RAG PGD risk. -/
def ragA1 (n d : ℕ) (α γ : ℝ) : ℝ :=
  α ^ 4 * n ^ 2 * (d + 4 : ℝ) + α ^ 2 * γ ^ 2 * n * (2 * n + d + 2 : ℝ)

theorem ragA1_def (n d : ℕ) (α γ : ℝ) : ragA1 n d α γ =
    α ^ 4 * n ^ 2 * (d + 4 : ℝ) + α ^ 2 * γ ^ 2 * n * (2 * n + d + 2 : ℝ) := by rfl

/-- Fourth-moment scalar coefficient `A₂` of `traceN2 W` in the RAG PGD risk. -/
def ragA2 (n d : ℕ) (α γ : ℝ) : ℝ :=
  α ^ 2 * γ ^ 2 * n * (d + 2 : ℝ) + γ ^ 4 * n * (d + n + 1 : ℝ)

theorem ragA2_def (n d : ℕ) (α γ : ℝ) : ragA2 n d α γ =
    α ^ 2 * γ ^ 2 * n * (d + 2 : ℝ) + γ ^ 4 * n * (d + n + 1 : ℝ) := by rfl

/-- Linear-term scalar coefficient `A₃` of `traceN3 W` in the RAG PGD risk. -/
def ragA3 (n d : ℕ) (α γ : ℝ) : ℝ := α ^ 2 * n * (d + 2 : ℝ) + γ ^ 2 * n

theorem ragA3_def (n d : ℕ) (α γ : ℝ) :
    ragA3 n d α γ = α ^ 2 * n * (d + 2 : ℝ) + γ ^ 2 * n := by rfl

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν :=
  (⟨hmp.measurable.aemeasurable, hmp.map_eq⟩ : HasLaw f ν μ).integral_comp hg

private lemma integral_rag_obs {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query)
    {U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ}
    (hU : Measurable U) :
    ∫ ω, U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) ∂P =
      ∫ q, U (Prod.map (ragSignalMap α γ) id q)
        ∂((ragSignalBase n d).prod (ragNoiseLaw n σ)) := by
  change ∫ ω, (U ∘ fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) ω ∂P = _
  rw [h_rag.integral_comp hU.aestronglyMeasurable, ragDataLaw_def,
    integral_map ((measurable_ragSignalMap α γ).prodMap measurable_id).aemeasurable
      hU.aestronglyMeasurable]

private lemma memLp_dot_stdGaussian {d : ℕ} (v : Fin d → ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ v ⬝ᵥ u.ofLp) p
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h : (fun u : EuclideanSpace ℝ (Fin d) ↦ v ⬝ᵥ u.ofLp) =
      fun u ↦ (innerSL ℝ (WithLp.toLp 2 v)) u :=
    funext fun u ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h]; exact IsGaussian.memLp_dual (stdGaussian _) (innerSL ℝ (WithLp.toLp 2 v)) p hp

private lemma memLp_coord_stdGaussian {d : ℕ} (k : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u k) p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace.proj k) p hp

private lemma integral_odd_stdGaussian {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hf : ∀ u, f (-u) = -f u) :
    ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ -u)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, IsGaussian.map_neg_eq_self _ (by simp)⟩
  have h := integral_comp_mp hmp hf_meas
  simp only [hf, integral_neg] at h
  linarith

private lemma integral_dot_stdGaussian {d : ℕ} (v : Fin d → ℝ) :
    ∫ u, v ⬝ᵥ u.ofLp ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
  integral_odd_stdGaussian (memLp_dot_stdGaussian v 1 (by simp)).aestronglyMeasurable
    fun u ↦ by simp

private lemma integral_dot_mul_dot_stdGaussian {d : ℕ} (u v : Fin d → ℝ) :
    ∫ b, (u ⬝ᵥ b.ofLp) * (v ⬝ᵥ b.ofLp) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = u ⬝ᵥ v := by
  have hexp (b : EuclideanSpace ℝ (Fin d)) :
      (u ⬝ᵥ b.ofLp) * (v ⬝ᵥ b.ofLp) =
        ∑ k : Fin d, ∑ l : Fin d, (u k * v l) * (b k * b l) := by
    simp only [dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
    (integrable_mul_stdGaussian k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ ↦ (integrable_mul_stdGaussian _ l).const_mul _,
    integral_const_mul, integral_mul_stdGaussian, Matrix.one_apply]
  simp [dotProduct]

private lemma integral_affDot_mul_affDot_stdGaussian {d : ℕ} (a c : ℝ) (b e : Fin d → ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin d), (a + b ⬝ᵥ g.ofLp) * (c + e ⬝ᵥ g.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = a * c + b ⬝ᵥ e := by
  have hint1 := integrable_const (μ := stdGaussian (EuclideanSpace ℝ (Fin d))) (a * c)
  have hint2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ (c • b + a • e) ⬝ᵥ g.ofLp)
      (stdGaussian _) := (memLp_dot_stdGaussian (c • b + a • e) 1 (by simp)).integrable le_rfl
  have hint12 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      a * c + (c • b + a • e) ⬝ᵥ g.ofLp) (stdGaussian _) := hint1.add hint2
  have hint3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ (b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp))
      (stdGaussian _) := (memLp_dot_stdGaussian b 2 (by simp)).integrable_mul
    (memLp_dot_stdGaussian e 2 (by simp))
  have hpt (g : EuclideanSpace ℝ (Fin d)) : (a + b ⬝ᵥ g.ofLp) * (c + e ⬝ᵥ g.ofLp) =
      a * c + (c • b + a • e) ⬝ᵥ g.ofLp + (b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp) := by
    simp [add_dotProduct, smul_dotProduct]; ring
  simp_rw [hpt]
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const,
    probReal_univ, one_smul, integral_dot_stdGaussian,
    integral_dot_mul_dot_stdGaussian]
  ring

private lemma integral_diag_g_stdGaussian {d : ℕ} (A X₂ γ : ℝ) (B L : Fin d → ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin d),
      (A + B ⬝ᵥ g.ofLp) ^ 2 * (X₂ + L ⬝ᵥ g.ofLp + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp))
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      A ^ 2 * (X₂ + γ ^ 2 * d) + (B ⬝ᵥ B) * (X₂ + γ ^ 2 * (d + 2 : ℝ)) + 2 * A * (B ⬝ᵥ L) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hB8 := memLp_dot_stdGaussian B 8 (by simp)
  have hL8 := memLp_dot_stdGaussian L 8 (by simp)
  have hB2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ B ⬝ᵥ g.ofLp) 2 μE :=
    hB8.mono_exponent (by norm_num)
  have hL2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ L ⬝ᵥ g.ofLp) 2 μE :=
    hL8.mono_exponent (by norm_num)
  have hg4 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ g.ofLp ⬝ᵥ g.ofLp) 4 μE := by
    refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
    have hk := memLp_coord_stdGaussian k 8 (by simp)
    exact hk.fun_mul hk (r := 4) (hpqr := holderTriple_eight_eight_four)
  have hB2_4 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ (B ⬝ᵥ g.ofLp) ^ 2) 4 μE := by
    simpa [sq] using hB8.fun_mul hB8 (r := 4) (hpqr := holderTriple_eight_eight_four)
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ A ^ 2 * X₂) μE := integrable_const _
  have h2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      A ^ 2 * γ ^ 2 * (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp)) μE :=
    (integrable_quad_stdGaussian 1).const_mul _
  have h3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ X₂ * (B ⬝ᵥ g.ofLp) ^ 2) μE :=
    ((hB2_4.mono_exponent (by norm_num)).integrable le_rfl).const_mul _
  have h4 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      2 * A * ((B ⬝ᵥ g.ofLp) * (L ⬝ᵥ g.ofLp))) μE :=
    (hB2.integrable_mul hL2).const_mul _
  have h5 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ γ ^ 2 *
      ((g.ofLp ⬝ᵥ (Matrix.vecMulVec B B).mulVec g.ofLp) *
        (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp))) μE :=
    (integrable_quad_mul_quad_stdGaussian (Matrix.vecMulVec B B) 1).const_mul _
  have h12 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      A ^ 2 * X₂ +
        A ^ 2 * γ ^ 2 * (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp)) μE :=
    h1.add h2
  have h123 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      A ^ 2 * X₂ +
        A ^ 2 * γ ^ 2 * (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp) +
        X₂ * (B ⬝ᵥ g.ofLp) ^ 2) μE :=
    h12.add h3
  have h1234 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      A ^ 2 * X₂ +
        A ^ 2 * γ ^ 2 * (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp) +
        X₂ * (B ⬝ᵥ g.ofLp) ^ 2 +
        2 * A * ((B ⬝ᵥ g.ofLp) * (L ⬝ᵥ g.ofLp))) μE :=
    h123.add h4
  have h12345 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      A ^ 2 * X₂ +
        A ^ 2 * γ ^ 2 * (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp) +
        X₂ * (B ⬝ᵥ g.ofLp) ^ 2 +
        2 * A * ((B ⬝ᵥ g.ofLp) * (L ⬝ᵥ g.ofLp)) +
        γ ^ 2 * ((g.ofLp ⬝ᵥ (Matrix.vecMulVec B B).mulVec g.ofLp) *
          (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp))) μE :=
    h1234.add h5
  have hodd_int : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      2 * A * (B ⬝ᵥ g.ofLp) * (X₂ + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp)) +
        (A ^ 2 + (B ⬝ᵥ g.ofLp) ^ 2) * (L ⬝ᵥ g.ofLp)) μE := by
    have ha : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ X₂ + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp)) 4 μE :=
      (memLp_const _).add (hg4.const_mul _)
    have hb : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ A ^ 2 + (B ⬝ᵥ g.ofLp) ^ 2) 4 μE :=
      (memLp_const _).add hB2_4
    have ha2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ X₂ + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp)) 2 μE :=
      ha.mono_exponent (by norm_num)
    have hb2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ A ^ 2 + (B ⬝ᵥ g.ofLp) ^ 2) 2 μE :=
      hb.mono_exponent (by norm_num)
    have hodd_1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        2 * A * (B ⬝ᵥ g.ofLp) * (X₂ + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp))) μE := by
      simpa only [Pi.mul_apply, mul_assoc] using (hB2.integrable_mul ha2).const_mul (2 * A)
    exact hodd_1.add (hb2.integrable_mul hL2)
  have hpt (g : EuclideanSpace ℝ (Fin d)) :
      (A + B ⬝ᵥ g.ofLp) ^ 2 * (X₂ + L ⬝ᵥ g.ofLp + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp)) =
        A ^ 2 * X₂ +
        A ^ 2 * γ ^ 2 * (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp) +
        X₂ * (B ⬝ᵥ g.ofLp) ^ 2 +
        2 * A * ((B ⬝ᵥ g.ofLp) * (L ⬝ᵥ g.ofLp)) +
        γ ^ 2 * ((g.ofLp ⬝ᵥ (Matrix.vecMulVec B B).mulVec g.ofLp) *
          (g.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec g.ofLp)) +
        (2 * A * (B ⬝ᵥ g.ofLp) * (X₂ + γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp)) +
          (A ^ 2 + (B ⬝ᵥ g.ofLp) ^ 2) * (L ⬝ᵥ g.ofLp)) := by
    have hvv : g.ofLp ⬝ᵥ (Matrix.vecMulVec B B).mulVec g.ofLp = (B ⬝ᵥ g.ofLp) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul,
        sq]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [Matrix.one_mulVec, hvv]; ring
  simp_rw [hpt]
  rw [integral_add h12345 hodd_int, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2,
    integral_odd_stdGaussian hodd_int.aestronglyMeasurable (fun g ↦ by simp; ring),
    add_zero, integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_quad_stdGaussian, Matrix.trace_one, Fintype.card_fin, integral_const_mul,
    show (fun g : EuclideanSpace ℝ (Fin d) ↦ (B ⬝ᵥ g.ofLp) ^ 2) =
      fun g ↦ (B ⬝ᵥ g.ofLp) * (B ⬝ᵥ g.ofLp) by ext; rw [sq],
    integral_dot_mul_dot_stdGaussian, integral_const_mul, integral_dot_mul_dot_stdGaussian,
    integral_const_mul, integral_quad_mul_quad_stdGaussian, quadTracePair_one_right,
    show (Matrix.vecMulVec B B).trace = B ⬝ᵥ B from by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]]
  ring

private lemma integral_ragNoiseLaw_mul {n : ℕ} (σ : ℝ) (r s : Fin (n + 1)) :
    ∫ η : Fin (n + 1) → ℝ, η r * η s ∂ragNoiseLaw n σ = if r = s then σ ^ 2 else 0 := by
  let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have (_ : Fin (n + 1)) : IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  by_cases hrs : r = s
  · subst hrs
    have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ₀) r
    have heq : (∫ η : Fin (n + 1) → ℝ, η r * η r ∂ragNoiseLaw n σ) =
        ∫ t : ℝ, t ^ 2 ∂μ₀ := by
      simp_rw [← sq]
      rw [ragNoiseLaw_def]
      exact integral_comp_mp hmp (measurable_id.pow_const 2).aestronglyMeasurable
    simp only [↓reduceIte, heq]
    simpa [μ₀, ← pow_mul] using
      integral_pow_two_mul_gaussianReal_zero (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1
  · simp only [hrs, ↓reduceIte]
    let f : Fin (n + 1) → ℝ → ℝ := fun k t ↦ if k = r then t else if k = s then t else 1
    have hprod (η : Fin (n + 1) → ℝ) : η r * η s = ∏ k : Fin (n + 1), f k (η k) := by
      have h1 (k : Fin (n + 1)) : f k (η k) = (if k = r then η r else 1) *
          (if k = s then η s else 1) := by
        dsimp [f]; split_ifs with h1 h2 <;> simp_all
      simp_rw [h1, Finset.prod_mul_distrib]; simp
    simp_rw [hprod, ragNoiseLaw_def, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [f])

private lemma memLp_two_ragNoiseLaw {n : ℕ} (σ : ℝ) (r : Fin (n + 1)) :
    MemLp (fun η : Fin (n + 1) → ℝ ↦ η r) 2 (ragNoiseLaw n σ) := by
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  exact (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) r)

private lemma dot_W_XT_mulVec {n d : ℕ} (v : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (u : Fin n → ℝ) :
    v ⬝ᵥ (W * Xᵀ).mulVec u = ∑ i : Fin n, (v ⬝ᵥ W.mulVec (X i)) * u i := by
  have h : Xᵀ.mulVec u = ∑ i : Fin n, u i • X i := by
    ext l; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

private lemma dot_W_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ W.mulVec v = Wᵀ.mulVec u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma wt_mulVec_dot_wt_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    Wᵀ.mulVec u ⬝ᵥ Wᵀ.mulVec u = u ⬝ᵥ (W * Wᵀ).mulVec u := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

private lemma of_row_eq {m n : ℕ} (f : Fin m → Fin n → ℝ) (i : Fin m) : Matrix.of f i = f i := by
  rfl

/-! ### 2. Exact constant, linear, quadratic, and total PGD risk formulas -/

/-- Exact value of `pgdConstTerm P x β ξ_query = d + σ²` under `IsRagLinearData`. -/
theorem pgdConstTerm_rag_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) :
    pgdConstTerm P x β ξ_query = (d : ℝ) + σ ^ 2 := by
  have ht := integrable_pgdRisk_terms (hasZeroOddDataMoments_of_isRagLinearData h_rag).1
    (hasIndependentZeroOddNoise_of_isRagLinearData h_rag) (0 : Matrix (Fin d) (Fin d) ℝ)
  rw [pgdConstTerm_def, integral_add ht.2.2.2.2.1 ht.2.2.2.2.2.2.2.1]
  have h1 : ∫ ω, (x ω ⬝ᵥ β ω) ^ 2 ∂P = (d : ℝ) := by
    let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
      fun p ↦ (p.1.2.1 ⬝ᵥ p.1.2.2) ^ 2
    have hU : Measurable U := (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
        ((measurable_pi_apply k).comp measurable_fst.snd.snd)).pow_const 2
    change ∫ ω, U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) ∂P = _
    rw [integral_rag_obs h_rag hU]
    let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
    have hmp1 : MeasurePreserving Prod.fst
        ((ragSignalBase n d).prod (ragNoiseLaw n σ)) (ragSignalBase n d) :=
      measurePreserving_fst
    have hmp2 : MeasurePreserving
        (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (s.1, s.2.1))
        (ragSignalBase n d) (μE.prod μE) := by
      rw [ragSignalBase_def]
      exact (MeasurePreserving.id μE).prod measurePreserving_fst
    have hint_p : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (p.1.ofLp ⬝ᵥ p.2.ofLp) ^ 2) (μE.prod μE) := by
      have hm : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1.ofLp ⬝ᵥ p.2.ofLp) 2 (μE.prod μE) :=
        memLp_finsetSum Finset.univ fun k _ ↦
          ((memLp_coord_stdGaussian k 4 (by simp)).comp_measurePreserving
            measurePreserving_fst).fun_mul
            ((memLp_coord_stdGaussian k 4 (by simp)).comp_measurePreserving
              measurePreserving_snd)
            (r := 2) (hpqr := holderTriple_four_four_two)
      exact hm.integrable_sq
    have hcomp (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ)) :
        U (Prod.map (ragSignalMap α γ) id q) =
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (p.1.ofLp ⬝ᵥ p.2.ofLp) ^ 2) (((fun s ↦ (s.1, s.2.1)) ∘ Prod.fst) q) := by rfl
    simp_rw [hcomp]
    rw [integral_comp_mp (hmp2.comp hmp1) hint_p.aestronglyMeasurable, integral_prod _ hint_p]
    have hinner (x₀ : EuclideanSpace ℝ (Fin d)) :
        (∫ b : EuclideanSpace ℝ (Fin d), (x₀.ofLp ⬝ᵥ b.ofLp) ^ 2 ∂μE) =
          x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp := by
      dsimp only [μE]; simp_rw [sq, integral_dot_mul_dot_stdGaussian]; rw [Matrix.one_mulVec]
    simp_rw [hinner]; dsimp only [μE]
    rw [integral_quad_stdGaussian, Matrix.trace_one, Fintype.card_fin]
  have h2 : ∫ ω, (ξ_query ω) ^ 2 ∂P = σ ^ 2 := by
    let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    have (_ : Fin (n + 1)) : IsProbabilityMeasure μ₀ :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    have hξq : HasLaw ξ_query μ₀ P := by
      have hm := (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ₀)
        (Fin.last n)).fun_comp_hasLaw (hasLaw_ragNoise h_rag)
      simpa [Function.comp_def, Function.eval, noiseCoord_last] using hm
    change ∫ ω, ((fun t : ℝ ↦ t ^ 2) ∘ ξ_query) ω ∂P = σ ^ 2
    rw [hξq.integral_comp (by fun_prop)]
    simpa [μ₀, ← pow_mul] using
      integral_pow_two_mul_gaussianReal_zero (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1
  rw [h1, h2]

private lemma memLp_rag_quad_gram {n d : ℕ} (α γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      x₀.ofLp ⬝ᵥ (W *
        (Matrix.of fun i k ↦ α * x₀ k + γ * p.2 i k)ᵀ *
        (Matrix.of fun i k ↦ α * x₀ k + γ * p.2 i k)).mulVec p.1.ofLp) 2
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μG := Measure.pi fun _ : Fin n ↦ μE
  have hm_β : ∀ k, MemLp (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      p.1 k) 8 (μE.prod μG) :=
    fun k ↦ (memLp_coord_stdGaussian k 8 (by simp)).comp_measurePreserving measurePreserving_fst
  have hm_x : ∀ k, MemLp (fun _ : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      x₀ k) 8 (μE.prod μG) := fun k ↦ memLp_const (x₀ k)
  have hm_X : ∀ i k, MemLp (fun p : EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * x₀ k + γ * p.2 i k) 8 (μE.prod μG) :=
    fun i k ↦ (memLp_const (α * x₀ k)).add
      ((((memLp_coord_stdGaussian k 8 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
        measurePreserving_snd).const_mul γ)
  exact memLp_two_quad_gram_mul hm_X hm_x hm_β W

private lemma integrable_rag_signal_lin_inner {n d : ℕ} (α γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      (x₀.ofLp ⬝ᵥ p.1.ofLp) * (x₀.ofLp ⬝ᵥ (W *
        (Matrix.of fun i k ↦ α * x₀ k + γ * p.2 i k)ᵀ *
        (Matrix.of fun i k ↦ α * x₀ k + γ * p.2 i k)).mulVec p.1.ofLp))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod
        (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μG := Measure.pi fun _ : Fin n ↦ μE
  have hL : MemLp (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      x₀.ofLp ⬝ᵥ p.1.ofLp) 2 (μE.prod μG) :=
    memLp_finsetSum Finset.univ fun k _ ↦
      (((memLp_coord_stdGaussian k 8 (by simp)).comp_measurePreserving
        measurePreserving_fst).mono_exponent (by norm_num)).const_mul (x₀ k)
  exact hL.integrable_mul (memLp_rag_quad_gram α γ W x₀)

private lemma x_dot_W_gram_mulVec {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (x₀ β₀ : Fin d → ℝ) :
    x₀ ⬝ᵥ (W * Xᵀ * X).mulVec β₀ =
      (∑ i : Fin n, (x₀ ⬝ᵥ W.mulVec (X i)) • X i) ⬝ᵥ β₀ := by
  have hXtX : (Xᵀ * X).mulVec β₀ = ∑ i : Fin n, (X i ⬝ᵥ β₀) • X i := by
    ext l
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.mul_assoc W Xᵀ X, ← Matrix.mulVec_mulVec, hXtX, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, mul_comm]

/-- Exact value of `pgdLinTerm P X x β ξ ξ_query W = -2 * ragA3 n d α γ * traceN3 W`
under `IsRagLinearData`. -/
theorem pgdLinTerm_rag_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdLinTerm P X x β ξ ξ_query W = -2 * ragA3 n d α γ * traceN3 W := by
  have ht := integrable_pgdRisk_terms (hasZeroOddDataMoments_of_isRagLinearData h_rag).1
    (hasIndependentZeroOddNoise_of_isRagLinearData h_rag) W
  have hint1 : Integrable (fun ω ↦
      (x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω))) P := by
    simpa [mul_assoc] using ht.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
  have hint2 : Integrable (fun ω ↦ ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) P := by
    simpa [mul_assoc] using ht.2.2.2.2.2.2.2.2.1.const_mul (1 / 2 : ℝ)
  rw [pgdLinTerm_def, integral_add hint1 hint2]
  have hI2 : ∫ ω, ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ∂P = 0 := by
    let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
      fun p ↦ p.2 (Fin.last n) * (p.1.2.1 ⬝ᵥ (W * p.1.1ᵀ).mulVec (fun i ↦ p.2 i.castSucc))
    have hU : Measurable U := (measurable_pi_apply (Fin.last n) |>.comp measurable_snd).mul
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
              (measurable_matrix_entry measurable_fst.fst i l)).mul
              ((measurable_pi_apply i.castSucc).comp measurable_snd)))
    have hU_int : Integrable (fun q ↦ U (Prod.map (ragSignalMap α γ) id q))
        ((ragSignalBase n d).prod (ragNoiseLaw n σ)) := by
      have hm := (integrable_map_measure hU.aestronglyMeasurable h_rag.aemeasurable).mpr (by
        simpa [Function.comp_def, U, noiseCoord_last, noiseCoord_castSucc] using hint2)
      rw [h_rag.map_eq, ragDataLaw_def] at hm
      exact (integrable_map_measure hU.aestronglyMeasurable
        ((measurable_ragSignalMap α γ).prodMap measurable_id).aemeasurable).mp hm
    rw [show (fun ω ↦ ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) =
        fun ω ↦ U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) from by
          ext ω; simp [U, noiseCoord_last, noiseCoord_castSucc],
      integral_rag_obs h_rag hU, integral_prod _ hU_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    let c : Fin n → ℝ := fun i ↦ (ragSignalMap α γ s).2.1 ⬝ᵥ W.mulVec ((ragSignalMap α γ s).1 i)
    have hlin (η : Fin (n + 1) → ℝ) : U (Prod.map (ragSignalMap α γ) id (s, η)) =
        ∑ i : Fin n, c i * (η (Fin.last n) * η i.castSucc) := by
      dsimp only [U, Prod.map_apply, id_eq]
      rw [dot_W_XT_mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    have hint_η (i : Fin n) : Integrable
        (fun η : Fin (n + 1) → ℝ ↦ c i * (η (Fin.last n) * η i.castSucc)) (ragNoiseLaw n σ) :=
      ((memLp_two_ragNoiseLaw σ (Fin.last n)).integrable_mul
        (memLp_two_ragNoiseLaw σ i.castSucc)).const_mul _
    simp_rw [hlin]
    rw [integral_finsetSum _ fun i _ ↦ hint_η i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_ragNoiseLaw_mul]
    simp [(Fin.castSucc_ne_last i).symm]
  have hI1 : ∫ ω, (x ω ⬝ᵥ β ω) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ∂P =
      ragA3 n d α γ * traceN3 W := by
    let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
      fun p ↦ (p.1.2.1 ⬝ᵥ p.1.2.2) * (p.1.2.1 ⬝ᵥ (W * p.1.1ᵀ * p.1.1).mulVec p.1.2.2)
    have hU : Measurable U :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
          ((measurable_pi_apply k).comp measurable_fst.snd.snd)).mul
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
          (Finset.measurable_sum Finset.univ fun m _ ↦
            (Finset.measurable_sum Finset.univ fun i _ ↦
              (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
                (measurable_matrix_entry measurable_fst.fst i l)).mul
                (measurable_matrix_entry measurable_fst.fst i m)).mul
              ((measurable_pi_apply m).comp measurable_fst.snd.snd)))
    have hU_int : Integrable (fun q ↦ U (Prod.map (ragSignalMap α γ) id q))
        ((ragSignalBase n d).prod (ragNoiseLaw n σ)) := by
      have hm := (integrable_map_measure hU.aestronglyMeasurable h_rag.aemeasurable).mpr hint1
      rw [h_rag.map_eq, ragDataLaw_def] at hm
      exact (integrable_map_measure hU.aestronglyMeasurable
        ((measurable_ragSignalMap α γ).prodMap measurable_id).aemeasurable).mp hm
    let V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun s ↦
      (s.1.ofLp ⬝ᵥ s.2.1.ofLp) * (s.1.ofLp ⬝ᵥ (W *
        (Matrix.of fun i k ↦ α * s.1 k + γ * s.2.2 i k)ᵀ *
        (Matrix.of fun i k ↦ α * s.1 k + γ * s.2.2 i k)).mulVec s.2.1.ofLp)
    have hV_meas : Measurable V :=
      (hU.comp ((measurable_ragSignalMap α γ).prodMap measurable_id)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : Fin (n + 1) → ℝ))))
    have hV_int : Integrable V (ragSignalBase n d) := by
      have h := (integrable_map_measure hV_meas.aestronglyMeasurable
        (measurePreserving_fst (μ := ragSignalBase n d)
          (ν := ragNoiseLaw n σ)).measurable.aemeasurable).mpr hU_int
      rwa [(measurePreserving_fst (μ := ragSignalBase n d) (ν := ragNoiseLaw n σ)).map_eq] at h
    change ∫ ω, U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) ∂P = _
    rw [integral_rag_obs h_rag hU,
      show (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
          U (Prod.map (ragSignalMap α γ) id q)) = fun q ↦ V q.1 from rfl,
      integral_comp_mp (measurePreserving_fst (μ := ragSignalBase n d) (ν := ragNoiseLaw n σ))
        hV_meas.aestronglyMeasurable,
      ragSignalBase_def, integral_prod _ hV_int]
    let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
    let μG := Measure.pi fun _ : Fin n ↦ μE
    have hmid (x₀ : EuclideanSpace ℝ (Fin d)) :
        (∫ p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)),
          V (x₀, p) ∂(μE.prod μG)) =
          (n : ℝ) * (α ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) +
            γ ^ 2 * (x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp)) := by
      have hint_p := integrable_rag_signal_lin_inner (n := n) α γ W x₀
      rw [integral_prod_symm _ hint_p]
      have hβ (G : Fin n → EuclideanSpace ℝ (Fin d)) :
          (∫ β₀ : EuclideanSpace ℝ (Fin d), V (x₀, β₀, G) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
            ∑ i : Fin n, (x₀.ofLp ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k)) *
              (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) := by
        let X_G : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i k ↦ α * x₀ k + γ * G i k
        let v := ∑ i : Fin n, (x₀.ofLp ⬝ᵥ W.mulVec (X_G i)) • X_G i
        have heq (β₀ : EuclideanSpace ℝ (Fin d)) :
            V (x₀, β₀, G) = (x₀.ofLp ⬝ᵥ β₀.ofLp) * (v ⬝ᵥ β₀.ofLp) := by
          dsimp only [V]
          rw [x_dot_W_gram_mulVec W X_G x₀.ofLp β₀.ofLp]
        simp_rw [heq, integral_dot_mul_dot_stdGaussian]
        dsimp only [v, X_G]
        simp only [of_row_eq, dotProduct_sum, dotProduct_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      refine (integral_congr_ae (Filter.Eventually.of_forall fun G ↦ hβ G)).trans ?_
      have hi_G (i : Fin n) : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
          (x₀.ofLp ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k)) *
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k))) μG := by
        have hm1 : MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
            x₀.ofLp ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k)) 2 μG :=
          memLp_finsetSum Finset.univ fun k _ ↦ ((memLp_const (α * x₀ k)).add
            (((memLp_coord_stdGaussian k 8 (by simp)).comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).mono_exponent
              (by norm_num) |>.const_mul γ)).const_mul
            (x₀ k)
        have hm2 : MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
            x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) 2 μG :=
          memLp_finsetSum Finset.univ fun k _ ↦
            (memLp_finsetSum Finset.univ fun l _ ↦ ((memLp_const (α * x₀ l)).add
              (((memLp_coord_stdGaussian l 8 (by simp)).comp_measurePreserving
                (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).mono_exponent
                (by norm_num) |>.const_mul γ)).const_mul (W k l)).const_mul (x₀ k)
        exact hm1.integrable_mul hm2
      dsimp only [μG] at hi_G ⊢
      rw [integral_finsetSum _ fun i _ ↦ hi_G i]
      have hG_i (i : Fin n) :
          (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
            (x₀.ofLp ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k)) *
              (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) ∂μG) =
            α ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) +
              γ ^ 2 * (x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp) := by
        let f : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦
          (α * (x₀.ofLp ⬝ᵥ x₀.ofLp) + (γ • x₀.ofLp) ⬝ᵥ g.ofLp) *
            (α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ g.ofLp)
        have hf_meas : Measurable f :=
          (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (EuclideanSpace.proj k).continuous.measurable)).mul
            (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
              measurable_const.mul (EuclideanSpace.proj k).continuous.measurable))
        have hcomp_f : (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
            (x₀.ofLp ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k)) *
              (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k))) =
            fun G ↦ f (Function.eval i G) := by
          ext G; dsimp [f, Function.eval]
          have h1 : x₀.ofLp ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k) =
              α * (x₀.ofLp ⬝ᵥ x₀.ofLp) + (γ • x₀.ofLp) ⬝ᵥ (G i).ofLp := by
            simp only [dotProduct, mul_add, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
          have h2 : x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k) =
              α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ (G i).ofLp := by
            have h3 : (fun k ↦ α * x₀ k + γ * G i k) = α • x₀.ofLp + γ • (G i).ofLp := rfl
            rw [h3, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            congr 1; rw [dot_W_mulVec, smul_dotProduct, smul_eq_mul]
          rw [h1, h2]
        dsimp only [μE, μG]
        rw [hcomp_f, integral_comp_mp
            (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i)
            hf_meas.aestronglyMeasurable,
          integral_affDot_mul_affDot_stdGaussian]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      dsimp only [μG] at hG_i
      simp_rw [hG_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [μE, μG] at hmid
    simp_rw [hmid]
    have hx1 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 2 * ((x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp) *
          (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp))) μE :=
      (integrable_quad_mul_quad_stdGaussian 1 W).const_mul _
    have hx2 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
        γ ^ 2 * (x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp)) μE :=
      (integrable_quad_stdGaussian Wᵀ).const_mul _
    have hpt (x₀ : EuclideanSpace ℝ (Fin d)) :
        (n : ℝ) * (α ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) +
          γ ^ 2 * (x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp)) =
          (n : ℝ) * (α ^ 2 * ((x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp) *
            (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp)) +
            γ ^ 2 * (x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp)) := by
      simp [Matrix.one_mulVec, mul_assoc]
    simp_rw [hpt]
    dsimp only [μE] at hx1 hx2 ⊢
    rw [integral_const_mul, integral_add hx1 hx2, integral_const_mul, integral_const_mul,
      integral_quad_mul_quad_stdGaussian, quadTracePair_one_left, integral_quad_stdGaussian,
      Matrix.trace_transpose, ragA3_def, traceN3_def]
    ring
  rw [hI1, hI2, add_zero]; ring

private lemma integral_rag_noise_quad {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2 ∂P) =
      (n : ℝ) * σ ^ 2 * (α ^ 2 * traceN1 W + γ ^ 2 * traceN2 W) := by
  have hint_ω := (integrable_pgdRisk_terms (hasZeroOddDataMoments_of_isRagLinearData h_rag).1
    (hasIndependentZeroOddNoise_of_isRagLinearData h_rag) W).2.2.2.2.2.2.1
  let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
    fun p ↦ (p.1.2.1 ⬝ᵥ (W * p.1.1ᵀ).mulVec (fun i ↦ p.2 i.castSucc)) ^ 2
  have hU : Measurable U :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
        (Finset.measurable_sum Finset.univ fun i _ ↦
          (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
            (measurable_matrix_entry measurable_fst.fst i l)).mul
            ((measurable_pi_apply i.castSucc).comp measurable_snd))).pow_const 2
  have hU_int : Integrable (fun q ↦ U (Prod.map (ragSignalMap α γ) id q))
      ((ragSignalBase n d).prod (ragNoiseLaw n σ)) := by
    have hm := (integrable_map_measure hU.aestronglyMeasurable h_rag.aemeasurable).mpr (by
      simpa [Function.comp_def, U, noiseCoord_castSucc] using hint_ω)
    rw [h_rag.map_eq, ragDataLaw_def] at hm
    exact (integrable_map_measure hU.aestronglyMeasurable
      ((measurable_ragSignalMap α γ).prodMap measurable_id).aemeasurable).mp hm
  rw [show (fun ω ↦ (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω)) ^ 2) =
      fun ω ↦ U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) from by
        ext ω; simp [U, noiseCoord_castSucc],
    integral_rag_obs h_rag hU, integral_prod _ hU_int]
  have hη (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d))) :
      (∫ η : Fin (n + 1) → ℝ, U (Prod.map (ragSignalMap α γ) id (s, η)) ∂ragNoiseLaw n σ) =
        σ ^ 2 * ∑ i : Fin n, (s.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + γ * s.2.2 i k)) ^ 2 := by
    let c : Fin n → ℝ := fun i ↦ s.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + γ * s.2.2 i k)
    have hsq (η : Fin (n + 1) → ℝ) : U (Prod.map (ragSignalMap α γ) id (s, η)) =
        ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (η i.castSucc * η j.castSucc) := by
      have hlin : (ragSignalMap α γ s).2.1 ⬝ᵥ
          (W * (ragSignalMap α γ s).1ᵀ).mulVec (fun i ↦ η i.castSucc) =
          ∑ i : Fin n, c i * η i.castSucc := by
        rw [dot_W_XT_mulVec]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [c, ragSignalMap_def, of_row_eq]
      rw [show U (Prod.map (ragSignalMap α γ) id (s, η)) = ((ragSignalMap α γ s).2.1 ⬝ᵥ
          (W * (ragSignalMap α γ s).1ᵀ).mulVec (fun i ↦ η i.castSucc)) ^ 2 from rfl,
        hlin, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_η (i j : Fin n) : Integrable (fun η : Fin (n + 1) → ℝ ↦
        (c i * c j) * (η i.castSucc * η j.castSucc)) (ragNoiseLaw n σ) :=
      ((memLp_two_ragNoiseLaw σ i.castSucc).integrable_mul
        (memLp_two_ragNoiseLaw σ j.castSucc)).const_mul _
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_η i j]
    have hterm (i : Fin n) : (∫ η : Fin (n + 1) → ℝ,
        ∑ j : Fin n, (c i * c j) * (η i.castSucc * η j.castSucc) ∂ragNoiseLaw n σ) =
        σ ^ 2 * (c i) ^ 2 := by
      rw [integral_finsetSum _ fun j _ ↦ hint_η i j]
      simp_rw [integral_const_mul, integral_ragNoiseLaw_mul, Fin.castSucc_inj]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [sq]; ring
    simp_rw [hterm, ← Finset.mul_sum]; dsimp [c]
  simp_rw [hη, integral_const_mul]
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μG := Measure.pi fun _ : Fin n ↦ μE
  have hint_s (i : Fin n) : Integrable (fun s : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      (s.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + γ * s.2.2 i k)) ^ 2) (ragSignalBase n d) := by
    have hm_x : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.1 k) 4 (ragSignalBase n d) := fun k ↦ by
      rw [ragSignalBase_def]
      exact (memLp_coord_stdGaussian k 4 (by simp)).comp_measurePreserving measurePreserving_fst
    have hm_G : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.2.2 i k) 4 (ragSignalBase n d) := fun k ↦ by
      rw [ragSignalBase_def]
      exact ((memLp_coord_stdGaussian k 4 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
        (measurePreserving_snd.comp measurePreserving_snd)
    have hrew (s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) :
        s.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + γ * s.2.2 i k) =
          ∑ k : Fin d, ∑ l : Fin d, W k l * (s.1 k * (α * s.1 l + γ * s.2.2 i l)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hrew]
    refine MemLp.integrable_sq (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_finsetSum Finset.univ fun l _ ↦ ?_)
    exact ((hm_x k).fun_mul (((hm_x l).const_mul α).add ((hm_G l).const_mul γ))
      (r := 2) (hpqr := holderTriple_four_four_two)).const_mul (W k l)
  rw [integral_finsetSum _ fun i _ ↦ hint_s i]
  have hterm_s (i : Fin n) : (∫ s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)),
      (s.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + γ * s.2.2 i k)) ^ 2 ∂ragSignalBase n d) =
      α ^ 2 * traceN1 W + γ ^ 2 * traceN2 W := by
    let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      (p.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * p.1 k + γ * p.2 k)) ^ 2
    have hf_meas : Measurable f :=
      (Finset.measurable_sum Finset.univ fun k _ ↦
        ((EuclideanSpace.proj k).continuous.measurable.comp measurable_fst).mul
          (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
            ((measurable_const.mul ((EuclideanSpace.proj l).continuous.measurable.comp
              measurable_fst)).add
              (measurable_const.mul ((EuclideanSpace.proj l).continuous.measurable.comp
                measurable_snd))))).pow_const 2
    have hf_int : Integrable f (μE.prod μE) := by
      have hrew (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
          p.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * p.1 k + γ * p.2 k) =
            ∑ k : Fin d, ∑ l : Fin d, W k l * (p.1 k * (α * p.1 l + γ * p.2 l)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp [f]; simp_rw [hrew]
      refine MemLp.integrable_sq (memLp_finsetSum Finset.univ fun k _ ↦
        memLp_finsetSum Finset.univ fun l _ ↦ ?_)
      have hm1 := (memLp_coord_stdGaussian k 4 (by simp)).comp_measurePreserving
        (measurePreserving_fst (μ := μE) (ν := μE))
      have hm2 := (((memLp_coord_stdGaussian l 4 (by simp)).comp_measurePreserving
        (measurePreserving_fst (μ := μE) (ν := μE))).const_mul α).add
        (((memLp_coord_stdGaussian l 4 (by simp)).comp_measurePreserving
          (measurePreserving_snd (μ := μE) (ν := μE))).const_mul γ)
      exact (hm1.fun_mul hm2 (r := 2) (hpqr := holderTriple_four_four_two)).const_mul (W k l)
    have hmp : MeasurePreserving
        (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (s.1, s.2.2 i))
        (ragSignalBase n d) (μE.prod μE) := by
      rw [ragSignalBase_def]
      exact (MeasurePreserving.id μE).prod
        ((measurePreserving_eval (fun _ : Fin n ↦ μE) i).comp measurePreserving_snd)
    have hcomp : (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        (s.1.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * s.1 k + γ * s.2.2 i k)) ^ 2) =
        fun s ↦ f (s.1, s.2.2 i) := by rfl
    rw [hcomp, integral_comp_mp hmp hf_meas.aestronglyMeasurable, integral_prod _ hf_int]
    have hinner (x₀ : EuclideanSpace ℝ (Fin d)) : (∫ g : EuclideanSpace ℝ (Fin d), f (x₀, g) ∂μE) =
        α ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
          γ ^ 2 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) := by
      have heq (g : EuclideanSpace ℝ (Fin d)) : f (x₀, g) =
          (α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ g.ofLp) *
          (α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ g.ofLp) := by
        dsimp [f]; rw [← sq]; congr 1
        have hsum : (fun k ↦ α * x₀ k + γ * g k) = α • x₀.ofLp + γ • g.ofLp := rfl
        rw [hsum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        congr 1; rw [dot_W_mulVec, smul_dotProduct, smul_eq_mul]
      dsimp only [μE]
      simp_rw [heq, integral_affDot_mul_affDot_stdGaussian, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, wt_mulVec_dot_wt_mulVec]
      ring
    simp_rw [hinner]
    dsimp only [μE]
    rw [integral_add ((integrable_quad_mul_quad_stdGaussian W W).const_mul (α ^ 2) |>.congr
          (Filter.Eventually.of_forall fun u ↦ by simp [sq]))
        ((integrable_quad_stdGaussian (W * Wᵀ)).const_mul (γ ^ 2)),
      integral_const_mul, integral_const_mul, integral_quad_sq_stdGaussian,
      integral_quad_stdGaussian, traceN2_def]
  simp_rw [hterm_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integral_rag_signal_quad {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    (∫ ω, (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (β ω)) ^ 2 ∂P) =
      ragA1 n d α γ * traceN1 W + ragA2 n d α γ * traceN2 W := by
  have hint_ω := (integrable_pgdRisk_terms (hasZeroOddDataMoments_of_isRagLinearData h_rag).1
    (hasIndependentZeroOddNoise_of_isRagLinearData h_rag) W).2.2.2.1
  let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
    fun p ↦ (p.1.2.1 ⬝ᵥ (W * p.1.1ᵀ * p.1.1).mulVec p.1.2.2) ^ 2
  have hU : Measurable U :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
        (Finset.measurable_sum Finset.univ fun m _ ↦
          (Finset.measurable_sum Finset.univ fun i _ ↦
            (Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul
              (measurable_matrix_entry measurable_fst.fst i l)).mul
              (measurable_matrix_entry measurable_fst.fst i m)).mul
            ((measurable_pi_apply m).comp measurable_fst.snd.snd))).pow_const 2
  have hU_int : Integrable (fun q ↦ U (Prod.map (ragSignalMap α γ) id q))
      ((ragSignalBase n d).prod (ragNoiseLaw n σ)) := by
    have hm := (integrable_map_measure hU.aestronglyMeasurable h_rag.aemeasurable).mpr hint_ω
    rw [h_rag.map_eq, ragDataLaw_def] at hm
    exact (integrable_map_measure hU.aestronglyMeasurable
      ((measurable_ragSignalMap α γ).prodMap measurable_id).aemeasurable).mp hm
  let V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun s ↦
    (s.1.ofLp ⬝ᵥ (W *
      (Matrix.of fun i k ↦ α * s.1 k + γ * s.2.2 i k)ᵀ *
      (Matrix.of fun i k ↦ α * s.1 k + γ * s.2.2 i k)).mulVec s.2.1.ofLp) ^ 2
  have hV_meas : Measurable V :=
    (hU.comp ((measurable_ragSignalMap α γ).prodMap measurable_id)).comp
      (measurable_id.prodMk (measurable_const (a := (0 : Fin (n + 1) → ℝ))))
  have hV_int : Integrable V (ragSignalBase n d) := by
    have h := (integrable_map_measure hV_meas.aestronglyMeasurable
      (measurePreserving_fst (μ := ragSignalBase n d)
        (ν := ragNoiseLaw n σ)).measurable.aemeasurable).mpr hU_int
    rwa [(measurePreserving_fst (μ := ragSignalBase n d) (ν := ragNoiseLaw n σ)).map_eq] at h
  change ∫ ω, U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) ∂P = _
  rw [integral_rag_obs h_rag hU,
    show (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
        U (Prod.map (ragSignalMap α γ) id q)) = fun q ↦ V q.1 from rfl,
    integral_comp_mp (measurePreserving_fst (μ := ragSignalBase n d) (ν := ragNoiseLaw n σ))
      hV_meas.aestronglyMeasurable,
    ragSignalBase_def, integral_prod _ hV_int]
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μG := Measure.pi fun _ : Fin n ↦ μE
  have hmid (x₀ : EuclideanSpace ℝ (Fin d)) :
      (∫ p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)),
        V (x₀, p) ∂(μE.prod μG)) =
        (n : ℝ) * (α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
          α ^ 2 * γ ^ 2 * (d + 4 : ℝ) * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
          α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
          γ ^ 4 * (d + 2 : ℝ) * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp)) +
        (n : ℝ) * ((n : ℝ) - 1) *
          (α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
            2 * α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
            γ ^ 4 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp)) := by
    have hint_p := (memLp_rag_quad_gram (n := n) α γ W x₀).integrable_sq
    rw [integral_prod_symm _ hint_p]
    have hβ (G : Fin n → EuclideanSpace ℝ (Fin d)) :
        (∫ β₀ : EuclideanSpace ℝ (Fin d), V (x₀, β₀, G) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
          ∑ i : Fin n, ∑ j : Fin n,
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
              (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G j k)) *
              ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k)) := by
      let X_G : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i k ↦ α * x₀ k + γ * G i k
      let v := ∑ i : Fin n, (x₀.ofLp ⬝ᵥ W.mulVec (X_G i)) • X_G i
      have heq (β₀ : EuclideanSpace ℝ (Fin d)) :
          V (x₀, β₀, G) = (v ⬝ᵥ β₀.ofLp) * (v ⬝ᵥ β₀.ofLp) := by
        dsimp only [V]
        rw [x_dot_W_gram_mulVec W X_G x₀.ofLp β₀.ofLp, sq]
      simp_rw [heq, integral_dot_mul_dot_stdGaussian]
      dsimp only [v, X_G]
      simp only [of_row_eq, dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [dotProduct_comm (fun k ↦ α * x₀ k + γ * G i k)]; ring
    refine (integral_congr_ae (Filter.Eventually.of_forall fun G ↦ hβ G)).trans ?_
    have hrow_mem (i : Fin n) : MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
        x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) 4 μG :=
      memLp_finsetSum Finset.univ fun k _ ↦ (memLp_finsetSum Finset.univ fun l _ ↦
        ((memLp_const (α * x₀ l)).add
          (((memLp_coord_stdGaussian l 4 (by simp)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).const_mul γ)).const_mul
          (W k l)).const_mul (x₀ k)
    have hcoord_mem (i : Fin n) (k : Fin d) : MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
        α * x₀ k + γ * G i k) 4 μG :=
      (memLp_const (α * x₀ k)).add
        (((memLp_coord_stdGaussian k 4 (by simp)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).const_mul γ)
    have hij_int (i j : Fin n) : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
          (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G j k)) *
          ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k))) μG := by
      have hexp (G : Fin n → EuclideanSpace ℝ (Fin d)) :
          (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G j k)) *
            ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k)) =
            ∑ k : Fin d,
              ((x₀.ofLp ⬝ᵥ W.mulVec (fun r ↦ α * x₀ r + γ * G i r)) * (α * x₀ k + γ * G i k)) *
              ((x₀.ofLp ⬝ᵥ W.mulVec (fun r ↦ α * x₀ r + γ * G j r)) *
                (α * x₀ k + γ * G j k)) := by
        have hdot : ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k)) =
            ∑ k : Fin d, (α * x₀ k + γ * G i k) * (α * x₀ k + γ * G j k) := by rfl
        rw [hdot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hexp]
      refine integrable_finsetSum _ fun k _ ↦ ?_
      have hL := (hrow_mem i).fun_mul (hcoord_mem i k) (r := 2)
        (hpqr := holderTriple_four_four_two)
      have hR := (hrow_mem j).fun_mul (hcoord_mem j k) (r := 2)
        (hpqr := holderTriple_four_four_two)
      exact hL.integrable_mul hR
    let D : ℝ :=
      α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
      α ^ 2 * γ ^ 2 * (d + 4 : ℝ) * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
      α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
      γ ^ 4 * (d + 2 : ℝ) * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp)
    let O : ℝ :=
      α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
      2 * α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
      γ ^ 4 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp)
    have hterm (i j : Fin n) :
        (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
          (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G j k)) *
            ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k)) ∂μG) =
          if i = j then D else O := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        let f : EuclideanSpace ℝ (Fin d) → ℝ := fun g ↦
          (α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ g.ofLp) ^ 2 *
            (α ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) + ((2 * α * γ) • x₀.ofLp) ⬝ᵥ g.ofLp +
              γ ^ 2 * (g.ofLp ⬝ᵥ g.ofLp))
        have hf_meas : Measurable f :=
          ((measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (EuclideanSpace.proj k).continuous.measurable)).pow_const 2).mul
          ((measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
            measurable_const.mul (EuclideanSpace.proj k).continuous.measurable)).add
            (measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
              ((EuclideanSpace.proj k).continuous.measurable).mul
                (EuclideanSpace.proj k).continuous.measurable)))
        have hcomp : (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
              (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
              ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k))) =
            fun G ↦ f (Function.eval i G) := by
          ext G; dsimp [f, Function.eval]; rw [← sq]
          have hsum : (fun k ↦ α * x₀ k + γ * G i k) = α • x₀.ofLp + γ • (G i).ofLp := rfl
          have h1 : x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k) =
              α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ (G i).ofLp := by
            rw [hsum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
              dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            congr 1; rw [dot_W_mulVec, smul_dotProduct, smul_eq_mul]
          have h2 : (fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G i k) =
              α ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) + ((2 * α * γ) • x₀.ofLp) ⬝ᵥ (G i).ofLp +
                γ ^ 2 * ((G i).ofLp ⬝ᵥ (G i).ofLp) := by
            simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1, h2]
        dsimp only [μE, μG]
        rw [hcomp, integral_comp_mp
            (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i)
            hf_meas.aestronglyMeasurable,
          integral_diag_g_stdGaussian]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, wt_mulVec_dot_wt_mulVec]
        rw [← dot_W_mulVec W x₀.ofLp x₀.ofLp]; dsimp [D]; ring
      · simp only [hij, ↓reduceIte]
        have hind : IndepFun (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦ G i)
            (fun G ↦ G j) μG := (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hij
        let ψ : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun k g ↦
          (x₀.ofLp ⬝ᵥ W.mulVec (fun r ↦ α * x₀ r + γ * g r)) * (α * x₀ k + γ * g k)
        have hψ_meas (k : Fin d) : Measurable (ψ k) :=
          (Finset.measurable_sum Finset.univ fun a _ ↦
            measurable_const.mul (Finset.measurable_sum Finset.univ fun b _ ↦
              measurable_const.mul (measurable_const.add
                (measurable_const.mul (EuclideanSpace.proj b).continuous.measurable)))).mul
            (measurable_const.add
              (measurable_const.mul (EuclideanSpace.proj k).continuous.measurable))
        have hψ_mem (k : Fin d) : MemLp (ψ k) 2 μE :=
          ((memLp_finsetSum Finset.univ fun a _ ↦ (memLp_finsetSum Finset.univ fun b _ ↦
            ((memLp_const (α * x₀ b)).add ((memLp_coord_stdGaussian b 4 (by simp)).const_mul
              γ)).const_mul (W a b)).const_mul (x₀ a)).fun_mul
            ((memLp_const (α * x₀ k)).add ((memLp_coord_stdGaussian k 4 (by simp)).const_mul γ))
            (r := 2) (hpqr := holderTriple_four_four_two))
        have hψ_int (k : Fin d) : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
            ψ k (G i) * ψ k (G j)) μG :=
          ((hψ_mem k).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).integrable_mul
            ((hψ_mem k).comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin n ↦ μE) j))
        have hsplit (G : Fin n → EuclideanSpace ℝ (Fin d)) :
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
              (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G j k)) *
              ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k)) =
              ∑ k : Fin d, ψ k (G i) * ψ k (G j) := by
          have hd : ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ
              (fun k ↦ α * x₀ k + γ * G j k)) =
              ∑ k : Fin d, (α * x₀ k + γ * G i k) * (α * x₀ k + γ * G j k) := by rfl
          rw [hd, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [ψ]; ring
        simp_rw [hsplit]
        rw [integral_finsetSum _ fun k _ ↦ hψ_int k]
        have hψ_val (k : Fin d) :
            (∫ g : EuclideanSpace ℝ (Fin d), ψ k g ∂μE) =
              α ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) * x₀ k + γ ^ 2 * (Wᵀ.mulVec x₀.ofLp) k := by
          let eₖ : Fin d → ℝ := fun r ↦ if r = k then γ else 0
          have heq (g : EuclideanSpace ℝ (Fin d)) : ψ k g =
              (α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) + (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ g.ofLp) *
                (α * x₀ k + eₖ ⬝ᵥ g.ofLp) := by
            dsimp [ψ]
            have hsum : (fun r ↦ α * x₀ r + γ * g r) = α • x₀.ofLp + γ • g.ofLp := rfl
            have h1 : x₀.ofLp ⬝ᵥ W.mulVec (fun r ↦ α * x₀ r + γ * g r) =
                α * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) +
                  (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ g.ofLp := by
              rw [hsum, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
                dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
              congr 1; rw [dot_W_mulVec, smul_dotProduct, smul_eq_mul]
            have h2 : eₖ ⬝ᵥ g.ofLp = γ * g k := by simp [eₖ, dotProduct]
            rw [h1, h2]
          dsimp only [μE]
          simp_rw [heq, integral_affDot_mul_affDot_stdGaussian]
          have hdot : (γ • Wᵀ.mulVec x₀.ofLp) ⬝ᵥ eₖ = γ ^ 2 * (Wᵀ.mulVec x₀.ofLp) k := by
            simp [eₖ, dotProduct, smul_eq_mul]; ring
          rw [hdot]; ring
        have hprod_k (k : Fin d) :
            (∫ G : Fin n → EuclideanSpace ℝ (Fin d), ψ k (G i) * ψ k (G j) ∂μG) =
              (α ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) * x₀ k +
                γ ^ 2 * (Wᵀ.mulVec x₀.ofLp) k) ^ 2 := by
          have hi_val : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), ψ k (G i) ∂μG) =
              ∫ g : EuclideanSpace ℝ (Fin d), ψ k g ∂μE :=
            integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) i)
              (hψ_meas k).aestronglyMeasurable
          have hj_val : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), ψ k (G j) ∂μG) =
              ∫ g : EuclideanSpace ℝ (Fin d), ψ k g ∂μE :=
            integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) j)
              (hψ_meas k).aestronglyMeasurable
          have hind_mul : (∫ G : Fin n → EuclideanSpace ℝ (Fin d), ψ k (G i) * ψ k (G j) ∂μG) =
              (∫ G, ψ k (G i) ∂μG) * (∫ G, ψ k (G j) ∂μG) :=
            (hind.comp (hψ_meas k) (hψ_meas k)).integral_fun_mul_eq_mul_integral
              ((hψ_meas k).comp (measurable_pi_apply i)).aestronglyMeasurable
              ((hψ_meas k).comp (measurable_pi_apply j)).aestronglyMeasurable
          rw [hind_mul, hi_val, hj_val, hψ_val, ← sq]
        simp_rw [hprod_k]
        have hsum_k : (∑ k : Fin d, (α ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) * x₀ k +
            γ ^ 2 * (Wᵀ.mulVec x₀.ofLp) k) ^ 2) = O := by
          dsimp [O]
          have h1 : (∑ k : Fin d, (Wᵀ.mulVec x₀.ofLp k) ^ 2) =
              x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp := by
            calc ∑ k : Fin d, (Wᵀ.mulVec x₀.ofLp k) ^ 2
                = Wᵀ.mulVec x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp := by simp [dotProduct, sq]
              _ = x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp := wt_mulVec_dot_wt_mulVec W x₀.ofLp
          have h2 : (∑ k : Fin d, x₀ k * Wᵀ.mulVec x₀.ofLp k) = x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp := by
            calc ∑ k : Fin d, x₀ k * Wᵀ.mulVec x₀.ofLp k = x₀.ofLp ⬝ᵥ Wᵀ.mulVec x₀.ofLp := by rfl
              _ = x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp := by
                  rw [dot_W_mulVec, Matrix.transpose_transpose, dotProduct_comm]
          have h3 : (∑ k : Fin d, (x₀ k) ^ 2) = x₀.ofLp ⬝ᵥ x₀.ofLp := by simp [dotProduct, sq]
          have hexp (k : Fin d) : (α ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) * x₀ k +
              γ ^ 2 * (Wᵀ.mulVec x₀.ofLp) k) ^ 2 =
              α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀ k) ^ 2 +
              2 * α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) * (x₀ k * Wᵀ.mulVec x₀.ofLp k) +
              γ ^ 4 * (Wᵀ.mulVec x₀.ofLp k) ^ 2 := by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3]; ring
        exact hsum_k
    have hsum_j (i : Fin n) :
        (∫ G : Fin n → EuclideanSpace ℝ (Fin d), ∑ j : Fin n,
          (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G i k)) *
            (x₀.ofLp ⬝ᵥ W.mulVec (fun k ↦ α * x₀ k + γ * G j k)) *
            ((fun k ↦ α * x₀ k + γ * G i k) ⬝ᵥ (fun k ↦ α * x₀ k + γ * G j k)) ∂μG) =
          ∑ j : Fin n, if i = j then D else O := by
      rw [integral_finsetSum _ fun j _ ↦ hij_int i j]
      exact Finset.sum_congr rfl fun j _ ↦ hterm i j
    dsimp only [μG] at hij_int hsum_j ⊢
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
    refine (Finset.sum_congr rfl fun i _ ↦ hsum_j i).trans ?_
    have hsplit_sum (i : Fin n) : (∑ j : Fin n, if i = j then D else O) =
        D + ((n : ℝ) - 1) * O := by
      have heq : (fun j : Fin n ↦ if i = j then D else O) =
          fun j ↦ O + if i = j then D - O else 0 := funext fun j ↦ by split_ifs <;> ring
      rw [heq, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hsplit_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [D, O]; ring
  dsimp only [μE, μG] at hmid
  simp_rw [hmid]
  have hq1 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 *
        (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)) μE := by
    have hmW : MemLp (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) 4 μE := by
      have hrew (x₀ : EuclideanSpace ℝ (Fin d)) :
          x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp = ∑ k : Fin d, ∑ l : Fin d, W k l * (x₀ k * x₀ l) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      simp_rw [hrew]
      exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
        ((memLp_coord_stdGaussian k 8 (by simp)).fun_mul (memLp_coord_stdGaussian l 8 (by simp))
          (r := 4) (hpqr := holderTriple_eight_eight_four)).const_mul (W k l)
    have hmW2 : MemLp (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
        (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2) 2 μE := by
      simpa [sq] using hmW.fun_mul hmW (r := 2) (hpqr := holderTriple_four_four_two)
    have hmN : MemLp (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
        x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp) 2 μE := by
      simp only [Matrix.one_mulVec]
      exact (memLp_finsetSum Finset.univ fun k _ ↦
        (memLp_coord_stdGaussian k 8 (by simp)).fun_mul (memLp_coord_stdGaussian k 8 (by simp))
          (r := 4) (hpqr := holderTriple_eight_eight_four)).mono_exponent (by norm_num)
    exact hmW2.integrable_mul hmN
  have hq2 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2) μE := by
    simpa [sq] using integrable_quad_mul_quad_stdGaussian W W
  have hq3 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) *
        (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)) μE :=
    integrable_quad_mul_quad_stdGaussian (W * Wᵀ) 1
  have hq4 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) μE :=
    integrable_quad_stdGaussian (W * Wᵀ)
  let c1 : ℝ := (n : ℝ) * α ^ 4 + (n : ℝ) * ((n : ℝ) - 1) * α ^ 4
  let c2 : ℝ := (n : ℝ) * (α ^ 2 * γ ^ 2 * (d + 4 : ℝ)) +
    (n : ℝ) * ((n : ℝ) - 1) * (2 * α ^ 2 * γ ^ 2)
  let c3 : ℝ := (n : ℝ) * (α ^ 2 * γ ^ 2)
  let c4 : ℝ := (n : ℝ) * (γ ^ 4 * (d + 2 : ℝ)) + (n : ℝ) * ((n : ℝ) - 1) * γ ^ 4
  have hpt_x (x₀ : EuclideanSpace ℝ (Fin d)) :
      (n : ℝ) * (α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
          α ^ 2 * γ ^ 2 * (d + 4 : ℝ) * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
          α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
          γ ^ 4 * (d + 2 : ℝ) * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp)) +
        (n : ℝ) * ((n : ℝ) - 1) *
          (α ^ 4 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 * (x₀.ofLp ⬝ᵥ x₀.ofLp) +
            2 * α ^ 2 * γ ^ 2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
            γ ^ 4 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp)) =
      c1 * ((x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 *
          (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)) +
        c2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
        c3 * ((x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) *
          (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)) +
        c4 * (x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) := by
    simp only [Matrix.one_mulVec]; dsimp [c1, c2, c3, c4]; ring
  have hq12 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 *
          (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)) +
        c2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2) μE :=
    (hq1.const_mul c1).add (hq2.const_mul c2)
  have hq123 : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      c1 * ((x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 *
          (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)) +
        c2 * (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 +
        c3 * ((x₀.ofLp ⬝ᵥ (W * Wᵀ).mulVec x₀.ofLp) *
          (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp))) μE :=
    hq12.add (hq3.const_mul c3)
  simp_rw [hpt_x]
  dsimp only [μE] at hq1 hq2 hq3 hq4 hq12 hq123 ⊢
  rw [integral_add hq123 (hq4.const_mul c4), integral_add hq12 (hq3.const_mul c3),
    integral_add (hq1.const_mul c1) (hq2.const_mul c2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    show (∫ x₀ : EuclideanSpace ℝ (Fin d), (x₀.ofLp ⬝ᵥ W.mulVec x₀.ofLp) ^ 2 *
      (x₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec x₀.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (d + 4 : ℝ) * traceN1 W from by
        simp [Matrix.one_mulVec],
    integral_quad_sq_stdGaussian, integral_quad_mul_quad_stdGaussian, quadTracePair_one_right,
    integral_quad_stdGaussian]
  rw [traceN2_def]
  dsimp [c1, c2, c3, c4, ragA1, ragA2]; ring

/-- Exact quadratic objective `pgdQuadObj` under `IsRagLinearData`. -/
theorem pgdQuadObj_rag_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdQuadObj P X x β ξ W =
      ragA1 n d α γ * traceN1 W + ragA2 n d α γ * traceN2 W +
        (n : ℝ) * σ ^ 2 * (α ^ 2 * traceN1 W + γ ^ 2 * traceN2 W) := by
  rw [pgdQuadObj_def, integral_rag_signal_quad h_rag W, integral_rag_noise_quad h_rag W]

/-- Exact closed-form population PGD risk for the retrieval-augmented Gaussian linear model
`IsRagLinearData`. -/
theorem pgdRisk_rag_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α γ σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_rag : IsRagLinearData P α γ σ X x β ξ ξ_query) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdRisk P X x β ξ ξ_query W =
      ragA1 n d α γ * traceN1 W + ragA2 n d α γ * traceN2 W -
        2 * ragA3 n d α γ * traceN3 W +
        (n : ℝ) * σ ^ 2 * (α ^ 2 * traceN1 W + γ ^ 2 * traceN2 W) + (d : ℝ) + σ ^ 2 := by
  rw [pgdRisk_eq_pgdQuadObj_add_lin_const (hasZeroOddDataMoments_of_isRagLinearData h_rag).1
      (hasIndependentZeroOddNoise_of_isRagLinearData h_rag) W,
    pgdQuadObj_rag_eq h_rag W, pgdLinTerm_rag_eq h_rag W, pgdConstTerm_rag_eq h_rag]
  ring

end RagRiskFormula

end Papers.arxiv_2407_10005
