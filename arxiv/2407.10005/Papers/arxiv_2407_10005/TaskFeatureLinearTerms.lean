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

public import Papers.arxiv_2407_10005.TaskFeatureModel
public import Papers.arxiv_2407_10005.GaussianMoments

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Moment Coefficients and Constant/Linear PGD Risk Terms for Task-Feature Alignment

Defines the exact fourth-moment and linear coefficients `tfaB1True`, `tfaB2True`, `tfaB3True`,
`tfaB3Paper`, `tfaB4`, `tfaB5`, provides Gaussian moment and `MemLp` helpers for the TFA
canonical measure, and proves the exact closed forms for `pgdConstTerm` and `pgdLinTerm` under
`IsTfaLinearData` (`app/proof_feature.tex` lines 58–169).

## Main declarations

* `Papers.arxiv_2407_10005.tfaB1True`, `Papers.arxiv_2407_10005.tfaB2True`,
  `Papers.arxiv_2407_10005.tfaB3True`, `Papers.arxiv_2407_10005.tfaB3Paper`,
  `Papers.arxiv_2407_10005.tfaB4`, `Papers.arxiv_2407_10005.tfaB5`.
* `Papers.arxiv_2407_10005.pgdConstTerm_tfa_eq`,
  `Papers.arxiv_2407_10005.pgdLinTerm_tfa_eq`.
* Vector-matrix dot-product identities used across TFA modules:
  `Papers.arxiv_2407_10005.dot_W_XT_mulVec`,
  `Papers.arxiv_2407_10005.dot_W_mulVec`,
  `Papers.arxiv_2407_10005.wt_mulVec_dot_wt_mulVec`,
  `Papers.arxiv_2407_10005.w_mulVec_dot_w_mulVec`,
  `Papers.arxiv_2407_10005.gram_mulVec_sum`.

## Source correspondence

* `app/proof_feature.tex`: lines 58–169
  (Eq. (44), `B_1`–`B_5`, terms `(c)` and `(d)`).

## Formalization Notes

* `app/proof_feature.tex:113-123` uses the defective cross-moment Eq. (28)
  (`N₄`), omitting the `2 traceN1 W + (d + 2) traceN2 W` contribution from
  `E[(βᵀ W g' g'ᵀ β)²]`; absorbing that identity produces `tfaB1True` and `tfaB2True`.
* `app/proof_feature.tex:134,161` write `+ n(d + n - 1)` for the `α⁰` constant term of `B₃`,
  whereas `app/proof_feature.tex:140` itself evaluates `n(d + 2) + n(n - 1) = n(d + n + 1)`
  (`tfaB3True`), matching `app/proof_feature.tex:199`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder RealInnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2407_10005

section TfaLinearTerms

/-! ### 1. Exact moment coefficients and standard-Gaussian helper lemmas -/

/-- Repaired coefficient `B₁` of `traceN1 W` in `\alpha^2 E[(βᵀ W Xᵀ X β)²]`
(incorporating the `2 traceN1 W` part of `E[(βᵀ W g' g'ᵀ β)²]`). -/
def tfaB1True (n d : ℕ) (α : ℝ) : ℝ :=
  α ^ 2 * n * (d + 4 : ℝ) * (α ^ 2 * n * (d + 6 : ℝ) + 2 * n + 3) + n * (n + 1 : ℝ)

theorem tfaB1True_def (n d : ℕ) (α : ℝ) :
    tfaB1True n d α =
      α ^ 2 * n * (d + 4 : ℝ) * (α ^ 2 * n * (d + 6 : ℝ) + 2 * n + 3) + n * (n + 1 : ℝ) := by
  rfl

/-- Repaired coefficient `B₂` of `traceN2 W` in `\alpha^2 E[(βᵀ W Xᵀ X β)²]`
(incorporating the `(d + 2) traceN2 W` part of `E[(βᵀ W g' g'ᵀ β)²]`). -/
def tfaB2True (n d : ℕ) (α : ℝ) : ℝ :=
  α ^ 2 * n * (d + 2 : ℝ) * (d + 4 : ℝ) + n * (d + 2 : ℝ)

theorem tfaB2True_def (n d : ℕ) (α : ℝ) :
    tfaB2True n d α = α ^ 2 * n * (d + 2 : ℝ) * (d + 4 : ℝ) + n * (d + 2 : ℝ) := by rfl

/-- Exact coefficient `B₃` of `traceN2 W` in `E[(gᵀ W Xᵀ X β)²]`. -/
def tfaB3True (n d : ℕ) (α : ℝ) : ℝ :=
  α ^ 2 * n * (d + 2 : ℝ) * (α ^ 2 * n * (d + 4 : ℝ) + 2 * n + d + 3) + n * (d + n + 1 : ℝ)

theorem tfaB3True_def (n d : ℕ) (α : ℝ) :
    tfaB3True n d α =
      α ^ 2 * n * (d + 2 : ℝ) * (α ^ 2 * n * (d + 4 : ℝ) + 2 * n + d + 3) +
        n * (d + n + 1 : ℝ) := by rfl

/-- Variant expression for `B₃` replacing the additive term `n(d + n + 1)` with `n(d + n - 1)`. -/
def tfaB3Paper (n d : ℕ) (α : ℝ) : ℝ :=
  α ^ 2 * n * (d + 2 : ℝ) * (α ^ 2 * n * (d + 4 : ℝ) + 2 * n + d + 3) + n * (d + n - 1 : ℝ)

theorem tfaB3Paper_def (n d : ℕ) (α : ℝ) :
    tfaB3Paper n d α =
      α ^ 2 * n * (d + 2 : ℝ) * (α ^ 2 * n * (d + 4 : ℝ) + 2 * n + d + 3) +
        n * (d + n - 1 : ℝ) := by rfl

/-- Coefficient `B₄` in `E[(βᵀ β)(βᵀ W Xᵀ X β)] = B₄ tr(W)`. -/
def tfaB4 (n d : ℕ) (α : ℝ) : ℝ := α ^ 2 * n * (d + 2 : ℝ) * (d + 4 : ℝ) + n * (d + 2 : ℝ)

theorem tfaB4_def (n d : ℕ) (α : ℝ) :
    tfaB4 n d α = α ^ 2 * n * (d + 2 : ℝ) * (d + 4 : ℝ) + n * (d + 2 : ℝ) := by rfl

/-- Coefficient `B₅` in `E[(βᵀ g)(gᵀ W Xᵀ X β)] = B₅ tr(W)`. -/
def tfaB5 (n d : ℕ) (α : ℝ) : ℝ := α ^ 2 * n * (d + 2 : ℝ) + n

theorem tfaB5_def (n d : ℕ) (α : ℝ) :
    tfaB5 n d α = α ^ 2 * n * (d + 2 : ℝ) + n := by rfl

/-- Integral transfer along a measure-preserving map. -/
theorem tfa_integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν :=
  (⟨hmp.measurable.aemeasurable, hmp.map_eq⟩ : HasLaw f ν μ).integral_comp hg

private lemma tfaDataLaw_eq_map_canonical (n d : ℕ) (α σ : ℝ) :
    tfaDataLaw n d α σ = (tfaCanonicalMeasure n d σ).map (Prod.map (tfaSignalMap α) id) := by
  have hid : Measurable (id : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) := measurable_id
  rw [tfaDataLaw_def, tfaCanonicalMeasure_def]
  conv_rhs =>
    rw [← Measure.map_prod_map _ _ (measurable_tfaSignalMap (n := n) (d := d) α) hid,
      Measure.map_id]

/-- Rewrites an expectation under `IsTfaLinearData` into an integral over `tfaCanonicalMeasure`.
-/
theorem integral_tfa_obs {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query)
    {U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ}
    (hU : Measurable U) :
    ∫ ω, U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) ∂P =
      ∫ q, U (Prod.map (tfaSignalMap α) id q) ∂tfaCanonicalMeasure n d σ := by
  change ∫ ω, (U ∘ fun ω ↦ ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) ω ∂P = _
  have hid : Measurable (id : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) := measurable_id
  rw [h_tfa.integral_comp hU.aestronglyMeasurable, tfaDataLaw_eq_map_canonical,
    integral_map ((measurable_tfaSignalMap (n := n) (d := d) α).prodMap hid).aemeasurable
      hU.aestronglyMeasurable]

/-- Transfers `Integrable` under `IsTfaLinearData` to `tfaCanonicalMeasure`. -/
theorem integrable_tfa_obs {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query)
    {U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ}
    (hU : Measurable U)
    (hint : Integrable (fun ω ↦ U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω))) P) :
    Integrable (fun q ↦ U (Prod.map (tfaSignalMap α) id q)) (tfaCanonicalMeasure n d σ) := by
  have hid : Measurable (id : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) := measurable_id
  have hm := (integrable_map_measure hU.aestronglyMeasurable h_tfa.aemeasurable).mpr hint
  rw [h_tfa.map_eq, tfaDataLaw_eq_map_canonical] at hm
  exact (integrable_map_measure hU.aestronglyMeasurable
    ((measurable_tfaSignalMap (n := n) (d := d) α).prodMap hid).aemeasurable).mp hm

/-- Finite-`Lᵖ` integrability of inner products `u ↦ v ⬝ᵥ u` under `stdGaussian`. -/
theorem memLp_dot_stdG {d : ℕ} (v : Fin d → ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ v ⬝ᵥ u.ofLp) p
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have h : (fun u : EuclideanSpace ℝ (Fin d) ↦ v ⬝ᵥ u.ofLp) =
      fun u ↦ (innerSL ℝ (WithLp.toLp 2 v)) u :=
    funext fun u ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h]; exact IsGaussian.memLp_dual (stdGaussian _) (innerSL ℝ (WithLp.toLp 2 v)) p hp

/-- Finite-`Lᵖ` integrability of coordinate projections `u ↦ u k` under `stdGaussian`. -/
theorem memLp_coord_stdG {d : ℕ} (k : Fin d) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u k) p (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  simpa using IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace.proj k) p hp

/-- `L⁴` integrability of quadratic forms `u ↦ uᵀ A u` under `stdGaussian`. -/
theorem memLp_quad_matrix_stdG {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ A.mulVec u.ofLp) 4
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hrew (u : EuclideanSpace ℝ (Fin d)) :
      u.ofLp ⬝ᵥ A.mulVec u.ofLp = ∑ k : Fin d, ∑ l : Fin d, A k l * (u k * u l) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew]
  exact memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦
    ((memLp_coord_stdG k 8 (by simp)).fun_mul (memLp_coord_stdG l 8 (by simp))
      (r := 4) (hpqr := holderTriple_eight_eight_four)).const_mul (A k l)

/-- `L⁸` integrability of squared norm `u ↦ u ⬝ᵥ u` under `stdGaussian`. -/
theorem memLp_normSq_stdG {d : ℕ} :
    MemLp (fun u : EuclideanSpace ℝ (Fin d) ↦ u.ofLp ⬝ᵥ u.ofLp) 8
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
  have hh : ENNReal.HolderTriple 16 16 8 := ⟨(ENNReal.toReal_eq_toReal_iff' (by simp)
    (by simp)).mp (by rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv,
      ENNReal.toReal_inv]; simp; norm_num)⟩
  exact (memLp_coord_stdG k 16 (by simp)).fun_mul (memLp_coord_stdG k 16 (by simp))
    (r := 8) (hpqr := hh)

private lemma integral_odd_stdG {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f (stdGaussian (EuclideanSpace ℝ (Fin d))))
    (hf : ∀ u, f (-u) = -f u) :
    ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  have hmp : MeasurePreserving (fun u : EuclideanSpace ℝ (Fin d) ↦ -u)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, IsGaussian.map_neg_eq_self _ (by simp)⟩
  have h := tfa_integral_comp_mp hmp hf_meas
  simp only [hf, integral_neg] at h
  linarith

/-- First moment of linear projections `u ↦ v ⬝ᵥ u` under `stdGaussian` vanishes. -/
theorem integral_dot_stdG {d : ℕ} (v : Fin d → ℝ) :
    ∫ u, v ⬝ᵥ u.ofLp ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
  integral_odd_stdG (memLp_dot_stdG v 1 (by simp)).aestronglyMeasurable fun u ↦ by simp

private lemma integral_dot_mul_dot_stdG {d : ℕ} (u v : Fin d → ℝ) :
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

/-- Expectation of the product of two affine-linear functionals `(a + b ⬝ᵥ g)(c + e ⬝ᵥ g)` under
`stdGaussian`. -/
theorem integral_affDot_mul_affDot_stdG {d : ℕ} (a c : ℝ) (b e : Fin d → ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin d), (a + b ⬝ᵥ g.ofLp) * (c + e ⬝ᵥ g.ofLp)
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = a * c + b ⬝ᵥ e := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hint1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ a * c) μE := integrable_const _
  have hint2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ (c • b + a • e) ⬝ᵥ g.ofLp) μE :=
    (memLp_dot_stdG (c • b + a • e) 1 (by simp)).integrable le_rfl
  have hint12 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      a * c + (c • b + a • e) ⬝ᵥ g.ofLp) μE := hint1.add hint2
  have hint3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ (b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp)) μE :=
    (memLp_dot_stdG b 2 (by simp)).integrable_mul (memLp_dot_stdG e 2 (by simp))
  have hpt (g : EuclideanSpace ℝ (Fin d)) : (a + b ⬝ᵥ g.ofLp) * (c + e ⬝ᵥ g.ofLp) =
      a * c + (c • b + a • e) ⬝ᵥ g.ofLp + (b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp) := by
    simp [add_dotProduct, smul_dotProduct]; ring
  simp_rw [hpt]
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const,
    probReal_univ, one_smul, integral_dot_stdG, integral_dot_mul_dot_stdG]
  ring

/-- Evaluation of `quadTracePair` on rank-one outer products `b ⊗ b` and `e ⊗ e`. -/
theorem quadTracePair_vecMulVec {d : ℕ} (b e : Fin d → ℝ) :
    quadTracePair (Matrix.vecMulVec b b) (Matrix.vecMulVec e e) =
      (b ⬝ᵥ b) * (e ⬝ᵥ e) + 2 * (b ⬝ᵥ e) ^ 2 := by
  have h1 : (Matrix.vecMulVec b b).trace = b ⬝ᵥ b := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
  have h2 : (Matrix.vecMulVec e e).trace = e ⬝ᵥ e := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
  have h3 : (Matrix.vecMulVec e e * (Matrix.vecMulVec b b)ᵀ).trace = (b ⬝ᵥ e) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h4 : (Matrix.vecMulVec b b * Matrix.vecMulVec e e).trace = (b ⬝ᵥ e) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [quadTracePair_def, h1, h2, h3, h4]
  ring

private lemma dot_vecMulVec_mulVec {d : ℕ} (b g : Fin d → ℝ) :
    g ⬝ᵥ (Matrix.vecMulVec b b).mulVec g = (b ⬝ᵥ g) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fourth-order expectation `(a + b ⬝ᵥ g)^2 * (c + e ⬝ᵥ g)^2` under `stdGaussian`. -/
theorem integral_affSq_mul_affSq_stdG {d : ℕ} (a c : ℝ) (b e : Fin d → ℝ) :
    ∫ g : EuclideanSpace ℝ (Fin d), (a + b ⬝ᵥ g.ofLp) ^ 2 * (c + e ⬝ᵥ g.ofLp) ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      a ^ 2 * c ^ 2 + c ^ 2 * (b ⬝ᵥ b) + a ^ 2 * (e ⬝ᵥ e) + 4 * a * c * (b ⬝ᵥ e) +
        (b ⬝ᵥ b) * (e ⬝ᵥ e) + 2 * (b ⬝ᵥ e) ^ 2 := by
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  have hb8 := memLp_dot_stdG b 8 (by simp)
  have he8 := memLp_dot_stdG e 8 (by simp)
  have hb2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ b ⬝ᵥ g.ofLp) 2 μE :=
    hb8.mono_exponent (by norm_num)
  have he2 : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ e ⬝ᵥ g.ofLp) 2 μE :=
    he8.mono_exponent (by norm_num)
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ a ^ 2 * c ^ 2) μE := integrable_const _
  have h2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ c ^ 2 * (b ⬝ᵥ g.ofLp) ^ 2) μE :=
    (hb2.integrable_sq).const_mul _
  have h3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ a ^ 2 * (e ⬝ᵥ g.ofLp) ^ 2) μE :=
    (he2.integrable_sq).const_mul _
  have h4 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      4 * a * c * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp))) μE := (hb2.integrable_mul he2).const_mul _
  have h5 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      (g.ofLp ⬝ᵥ (Matrix.vecMulVec b b).mulVec g.ofLp) *
        (g.ofLp ⬝ᵥ (Matrix.vecMulVec e e).mulVec g.ofLp)) μE :=
    integrable_quad_mul_quad_stdGaussian _ _
  have h12 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      a ^ 2 * c ^ 2 + c ^ 2 * (b ⬝ᵥ g.ofLp) ^ 2) μE := h1.add h2
  have h123 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      a ^ 2 * c ^ 2 + c ^ 2 * (b ⬝ᵥ g.ofLp) ^ 2 + a ^ 2 * (e ⬝ᵥ g.ofLp) ^ 2) μE := h12.add h3
  have h1234 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      a ^ 2 * c ^ 2 + c ^ 2 * (b ⬝ᵥ g.ofLp) ^ 2 + a ^ 2 * (e ⬝ᵥ g.ofLp) ^ 2 +
        4 * a * c * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp))) μE := h123.add h4
  have h12345 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      a ^ 2 * c ^ 2 + c ^ 2 * (b ⬝ᵥ g.ofLp) ^ 2 + a ^ 2 * (e ⬝ᵥ g.ofLp) ^ 2 +
        4 * a * c * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp)) +
        (g.ofLp ⬝ᵥ (Matrix.vecMulVec b b).mulVec g.ofLp) *
          (g.ofLp ⬝ᵥ (Matrix.vecMulVec e e).mulVec g.ofLp)) μE := h1234.add h5
  have hodd : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
      2 * a * c ^ 2 * (b ⬝ᵥ g.ofLp) + 2 * a ^ 2 * c * (e ⬝ᵥ g.ofLp) +
        2 * a * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp) ^ 2) +
        2 * c * ((b ⬝ᵥ g.ofLp) ^ 2 * (e ⬝ᵥ g.ofLp))) μE := by
    have hb_sq : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ (b ⬝ᵥ g.ofLp) ^ 2) 2 μE := by
      simpa [sq] using (hb8.fun_mul hb8 (r := 4)
        (hpqr := holderTriple_eight_eight_four)).mono_exponent (by norm_num)
    have he_sq : MemLp (fun g : EuclideanSpace ℝ (Fin d) ↦ (e ⬝ᵥ g.ofLp) ^ 2) 2 μE := by
      simpa [sq] using (he8.fun_mul he8 (r := 4)
        (hpqr := holderTriple_eight_eight_four)).mono_exponent (by norm_num)
    have ht1 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ 2 * a * c ^ 2 * (b ⬝ᵥ g.ofLp)) μE :=
      ((hb2.integrable one_le_two).const_mul _)
    have ht2 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦ 2 * a ^ 2 * c * (e ⬝ᵥ g.ofLp)) μE :=
      ((he2.integrable one_le_two).const_mul _)
    have ht3 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        2 * a * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp) ^ 2)) μE :=
      ((hb2.integrable_mul he_sq).const_mul _)
    have ht4 : Integrable (fun g : EuclideanSpace ℝ (Fin d) ↦
        2 * c * ((b ⬝ᵥ g.ofLp) ^ 2 * (e ⬝ᵥ g.ofLp))) μE :=
      ((hb_sq.integrable_mul he2).const_mul _)
    exact ((ht1.add ht2).add ht3).add ht4
  have hpt (g : EuclideanSpace ℝ (Fin d)) :
      (a + b ⬝ᵥ g.ofLp) ^ 2 * (c + e ⬝ᵥ g.ofLp) ^ 2 =
        a ^ 2 * c ^ 2 + c ^ 2 * (b ⬝ᵥ g.ofLp) ^ 2 + a ^ 2 * (e ⬝ᵥ g.ofLp) ^ 2 +
        4 * a * c * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp)) +
        (g.ofLp ⬝ᵥ (Matrix.vecMulVec b b).mulVec g.ofLp) *
          (g.ofLp ⬝ᵥ (Matrix.vecMulVec e e).mulVec g.ofLp) +
        (2 * a * c ^ 2 * (b ⬝ᵥ g.ofLp) + 2 * a ^ 2 * c * (e ⬝ᵥ g.ofLp) +
          2 * a * ((b ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp) ^ 2) +
          2 * c * ((b ⬝ᵥ g.ofLp) ^ 2 * (e ⬝ᵥ g.ofLp))) := by
    rw [dot_vecMulVec_mulVec b g.ofLp, dot_vecMulVec_mulVec e g.ofLp]; ring
  simp_rw [hpt]
  rw [integral_add h12345 hodd, integral_add h1234 h5, integral_add h123 h4,
    integral_add h12 h3, integral_add h1 h2,
    integral_odd_stdG hodd.aestronglyMeasurable (fun g ↦ by simp; ring), add_zero,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    show (fun g : EuclideanSpace ℝ (Fin d) ↦ (b ⬝ᵥ g.ofLp) ^ 2) =
      fun g ↦ (b ⬝ᵥ g.ofLp) * (b ⬝ᵥ g.ofLp) by ext; rw [sq],
    integral_dot_mul_dot_stdG, integral_const_mul,
    show (fun g : EuclideanSpace ℝ (Fin d) ↦ (e ⬝ᵥ g.ofLp) ^ 2) =
      fun g ↦ (e ⬝ᵥ g.ofLp) * (e ⬝ᵥ g.ofLp) by ext; rw [sq],
    integral_dot_mul_dot_stdG, integral_const_mul, integral_dot_mul_dot_stdG,
    integral_quad_mul_quad_stdGaussian, quadTracePair_vecMulVec]
  ring

/-- Second cross-moment `E[η r * η s] = δ_{rs} σ²` under `tfaNoiseLaw n σ`. -/
theorem integral_tfaNoiseLaw_mul {n : ℕ} (σ : ℝ) (r s : Fin (n + 1)) :
    ∫ η : Fin (n + 1) → ℝ, η r * η s ∂tfaNoiseLaw n σ = if r = s then σ ^ 2 else 0 := by
  let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  have (_ : Fin (n + 1)) : IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  by_cases hrs : r = s
  · subst hrs
    have hmp := measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ₀) r
    have heq : (∫ η : Fin (n + 1) → ℝ, η r * η r ∂tfaNoiseLaw n σ) = ∫ t : ℝ, t ^ 2 ∂μ₀ := by
      simp_rw [← sq]; rw [tfaNoiseLaw_def]
      exact tfa_integral_comp_mp hmp (measurable_id.pow_const 2).aestronglyMeasurable
    simp only [↓reduceIte, heq]
    simpa [μ₀, ← pow_mul] using
      integral_pow_two_mul_gaussianReal_zero (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1
  · simp only [hrs, ↓reduceIte]
    let f : Fin (n + 1) → ℝ → ℝ := fun k t ↦ if k = r then t else if k = s then t else 1
    have hprod (η : Fin (n + 1) → ℝ) : η r * η s = ∏ k : Fin (n + 1), f k (η k) := by
      have h1 (k : Fin (n + 1)) :
          f k (η k) = (if k = r then η r else 1) * (if k = s then η s else 1) := by
        dsimp [f]; split_ifs with h1 h2 <;> simp_all
      simp_rw [h1, Finset.prod_mul_distrib]; simp
    simp_rw [hprod, tfaNoiseLaw_def, integral_fintype_prod_eq_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [f])

/-- Square-integrability of each noise coordinate `η r` under `tfaNoiseLaw n σ`. -/
theorem memLp_two_tfaNoiseLaw {n : ℕ} (σ : ℝ) (r : Fin (n + 1)) :
    MemLp (fun η : Fin (n + 1) → ℝ ↦ η r) 2 (tfaNoiseLaw n σ) := by
  have (_ : Fin (n + 1)) :
      IsProbabilityMeasure (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
  exact (memLp_id_gaussianReal 2).comp_measurePreserving
    (measurePreserving_eval
      (fun _ : Fin (n + 1) ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) r)

/-- Expands `v ⬝ᵥ (W * Xᵀ).mulVec u` as a row-wise sum over demonstration vectors `X i`. -/
theorem dot_W_XT_mulVec {n d : ℕ} (v : Fin d → ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (u : Fin n → ℝ) :
    v ⬝ᵥ (W * Xᵀ).mulVec u = ∑ i : Fin n, (v ⬝ᵥ W.mulVec (X i)) * u i := by
  have h : Xᵀ.mulVec u = ∑ i : Fin n, u i • X i := by
    ext l; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Adjoint identity `u ⬝ᵥ W.mulVec v = Wᵀ.mulVec u ⬝ᵥ v`. -/
theorem dot_W_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ W.mulVec v = Wᵀ.mulVec u ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Rewrites `‖Wᵀ u‖²` as the quadratic form `u ⬝ᵥ (W * Wᵀ).mulVec u`. -/
theorem wt_mulVec_dot_wt_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    Wᵀ.mulVec u ⬝ᵥ Wᵀ.mulVec u = u ⬝ᵥ (W * Wᵀ).mulVec u := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

/-- Rewrites `‖W u‖²` as the quadratic form `u ⬝ᵥ (Wᵀ * W).mulVec u`. -/
theorem w_mulVec_dot_w_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    W.mulVec u ⬝ᵥ W.mulVec u = u ⬝ᵥ (Wᵀ * W).mulVec u := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, dotProduct_comm]

/-- Expands `(W * Xᵀ * X).mulVec β` as the rank-one row sum `∑ i, (X i ⬝ᵥ β) • W.mulVec (X i)`.
-/
theorem gram_mulVec_sum {n d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    (X : Matrix (Fin n) (Fin d) ℝ) (β : Fin d → ℝ) :
    (W * Xᵀ * X).mulVec β = ∑ i : Fin n, (X i ⬝ᵥ β) • W.mulVec (X i) := by
  have hXtX : (Xᵀ * X).mulVec β = ∑ i : Fin n, (X i ⬝ᵥ β) • X i := by
    ext l
    simp only [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Matrix.mul_assoc W Xᵀ X, ← Matrix.mulVec_mulVec, hXtX, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Matrix.mulVec_smul ..

/-! ### 2. Exact constant and linear TFA PGD risk terms -/

/-- Exact value of `pgdConstTerm` under `IsTfaLinearData` and label scale `γ`. -/
theorem pgdConstTerm_tfa_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) :
    pgdConstTerm P x (fun ω ↦ γ • β ω) ξ_query =
      γ ^ 2 * (d : ℝ) * ((d + 2 : ℝ) * α ^ 2 + 1) + σ ^ 2 := by
  have ht := integrable_pgdRisk_terms (hasZeroOddDataMoments_tfa h_tfa γ).1
    (hasIndependentZeroOddNoise_tfa h_tfa γ) (0 : Matrix (Fin d) (Fin d) ℝ)
  rw [pgdConstTerm_def, integral_add ht.2.2.2.2.1 ht.2.2.2.2.2.2.2.1]
  have h1 : ∫ ω, (x ω ⬝ᵥ (γ • β ω)) ^ 2 ∂P = γ ^ 2 * (d : ℝ) * ((d + 2 : ℝ) * α ^ 2 + 1) := by
    let U : (Matrix (Fin n) (Fin d) ℝ × (Fin d → ℝ) × (Fin d → ℝ)) × (Fin (n + 1) → ℝ) → ℝ :=
      fun p ↦ (p.1.2.1 ⬝ᵥ p.1.2.2) ^ 2
    have hU : Measurable U := (Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).comp measurable_fst.snd.fst).mul
        ((measurable_pi_apply k).comp measurable_fst.snd.snd)).pow_const 2
    have hpt (ω : Ω) : (x ω ⬝ᵥ (γ • β ω)) ^ 2 =
        γ ^ 2 * U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) := by
      simp [U, dotProduct_smul, smul_eq_mul, mul_pow]
    simp_rw [hpt, integral_const_mul, integral_tfa_obs h_tfa hU]
    let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
    have hmp : MeasurePreserving
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
            (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦ (q.1.1, q.1.2.1))
        (tfaCanonicalMeasure n d σ) (μE.prod μE) := by
      rw [tfaCanonicalMeasure_def, tfaLatentDataLaw_def]
      exact ((MeasurePreserving.id μE).prod measurePreserving_fst).comp measurePreserving_fst
    have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (α * (p.1.ofLp ⬝ᵥ p.1.ofLp) + p.1.ofLp ⬝ᵥ p.2.ofLp) ^ 2) (μE.prod μE) := by
      have hm1 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1.ofLp ⬝ᵥ p.1.ofLp) 2 (μE.prod μE) :=
        memLp_finsetSum Finset.univ fun k _ ↦
          ((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving measurePreserving_fst).fun_mul
            ((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving measurePreserving_fst)
            (r := 2) (hpqr := holderTriple_four_four_two)
      have hm2 : MemLp (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.1.ofLp ⬝ᵥ p.2.ofLp) 2 (μE.prod μE) :=
        memLp_finsetSum Finset.univ fun k _ ↦
          ((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving measurePreserving_fst).fun_mul
            ((memLp_coord_stdG k 4 (by simp)).comp_measurePreserving measurePreserving_snd)
            (r := 2) (hpqr := holderTriple_four_four_two)
      exact ((hm1.const_mul α).add hm2).integrable_sq
    have hcomp (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ)) :
        U (Prod.map (tfaSignalMap α) id q) =
          (α * (q.1.1.ofLp ⬝ᵥ q.1.1.ofLp) + q.1.1.ofLp ⬝ᵥ q.1.2.1.ofLp) ^ 2 := by
      dsimp [U]
      rw [tfaSignalMap_def]
      change ((fun k ↦ α * q.1.1 k + q.1.2.1 k) ⬝ᵥ q.1.1.ofLp) ^ 2 = _
      have hvec : (fun k ↦ α * q.1.1 k + q.1.2.1 k) = α • q.1.1.ofLp + q.1.2.1.ofLp := rfl
      rw [hvec, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm q.1.2.1.ofLp]
    simp_rw [hcomp]
    rw [show (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
        (α * (q.1.1.ofLp ⬝ᵥ q.1.1.ofLp) + q.1.1.ofLp ⬝ᵥ q.1.2.1.ofLp) ^ 2) =
        fun q ↦ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (α * (p.1.ofLp ⬝ᵥ p.1.ofLp) + p.1.ofLp ⬝ᵥ p.2.ofLp) ^ 2) (q.1.1, q.1.2.1) from rfl,
      tfa_integral_comp_mp hmp hint.aestronglyMeasurable, integral_prod _ hint]
    have hinner (β₀ : EuclideanSpace ℝ (Fin d)) :
        (∫ g : EuclideanSpace ℝ (Fin d),
          (α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g.ofLp) ^ 2 ∂μE) =
          α ^ 2 * (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) ^ 2 +
            β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp := by
      simp_rw [sq]; dsimp [μE]; rw [integral_affDot_mul_affDot_stdG]
      simp [Matrix.one_mulVec]; ring
    simp_rw [hinner]
    have hβ1 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        α ^ 2 * (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) ^ 2) μE := by
      simpa [sq] using (integrable_quad_mul_quad_stdGaussian (d := d) 1 1).const_mul _
    have hβ2 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) μE :=
      integrable_quad_stdGaussian 1
    dsimp [μE] at hβ1 hβ2 ⊢
    rw [integral_add hβ1 hβ2, integral_const_mul, integral_quad_sq_stdGaussian,
      integral_quad_stdGaussian, traceN1_def, Matrix.trace_one, Fintype.card_fin]
    simp [Matrix.trace_one]; ring
  have h2 : ∫ ω, (ξ_query ω) ^ 2 ∂P = σ ^ 2 := by
    let μ₀ := gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    have (_ : Fin (n + 1)) : IsProbabilityMeasure μ₀ :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))
    have hξq : HasLaw ξ_query μ₀ P := by
      have hm := (measurePreserving_eval (fun _ : Fin (n + 1) ↦ μ₀)
        (Fin.last n)).fun_comp_hasLaw (hasLaw_tfa_noise h_tfa)
      simpa [Function.comp_def, Function.eval, noiseCoord_last] using hm
    change ∫ ω, ((fun t : ℝ ↦ t ^ 2) ∘ ξ_query) ω ∂P = σ ^ 2
    rw [hξq.integral_comp (by fun_prop)]
    simpa [μ₀, ← pow_mul] using
      integral_pow_two_mul_gaussianReal_zero (NNReal.mk (σ ^ 2) (sq_nonneg σ)) 1
  rw [h1, h2]

/-- Exact value of `pgdLinTerm` under `IsTfaLinearData` and label scale `γ`. -/
theorem pgdLinTerm_tfa_eq {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} {P : Measure Ω}
    {α σ : ℝ} {X : Ω → Matrix (Fin n) (Fin d) ℝ} {x β : Ω → Fin d → ℝ}
    {ξ : Ω → Fin n → ℝ} {ξ_query : Ω → ℝ}
    (h_tfa : IsTfaLinearData P α σ X x β ξ ξ_query) (γ : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    pgdLinTerm P X x (fun ω ↦ γ • β ω) ξ ξ_query W =
      -2 * γ ^ 2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α) * traceN3 W := by
  have ht := integrable_pgdRisk_terms (hasZeroOddDataMoments_tfa h_tfa γ).1
    (hasIndependentZeroOddNoise_tfa h_tfa γ) W
  have hint1 : Integrable (fun ω ↦
      (x ω ⬝ᵥ (γ • β ω)) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (γ • β ω))) P := by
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
    have hU_int : Integrable (fun q ↦ U (Prod.map (tfaSignalMap α) id q))
        (tfaCanonicalMeasure n d σ) :=
      integrable_tfa_obs h_tfa hU (by
        simpa [Function.comp_def, U, noiseCoord_last, noiseCoord_castSucc] using hint2)
    rw [show (fun ω ↦ ξ_query ω * (x ω ⬝ᵥ (W * (X ω)ᵀ).mulVec (ξ ω))) =
        fun ω ↦ U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) from by
          ext ω; simp [U, noiseCoord_last, noiseCoord_castSucc],
      integral_tfa_obs h_tfa hU, tfaCanonicalMeasure_def, integral_prod _ hU_int]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    let c : Fin n → ℝ := fun i ↦ (tfaSignalMap α s).2.1 ⬝ᵥ W.mulVec ((tfaSignalMap α s).1 i)
    have hlin (η : Fin (n + 1) → ℝ) : U (Prod.map (tfaSignalMap α) id (s, η)) =
        ∑ i : Fin n, c i * (η (Fin.last n) * η i.castSucc) := by
      dsimp only [U, Prod.map_apply, id_eq]
      rw [dot_W_XT_mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [c]; ring
    have hint_η (i : Fin n) : Integrable
        (fun η : Fin (n + 1) → ℝ ↦ c i * (η (Fin.last n) * η i.castSucc)) (tfaNoiseLaw n σ) :=
      ((memLp_two_tfaNoiseLaw σ (Fin.last n)).integrable_mul
        (memLp_two_tfaNoiseLaw σ i.castSucc)).const_mul _
    simp_rw [hlin]
    rw [integral_finsetSum _ fun i _ ↦ hint_η i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, integral_tfaNoiseLaw_mul]
    simp [(Fin.castSucc_ne_last i).symm]
  let μE := stdGaussian (EuclideanSpace ℝ (Fin d))
  let μG := Measure.pi fun _ : Fin n ↦ μE
  have hI1 : ∫ ω, (x ω ⬝ᵥ (γ • β ω)) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (γ • β ω)) ∂P =
      γ ^ 2 * (α ^ 2 * tfaB4 n d α + tfaB5 n d α) * traceN3 W := by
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
    have hpt_γ (ω : Ω) :
        (x ω ⬝ᵥ (γ • β ω)) * (x ω ⬝ᵥ (W * (X ω)ᵀ * X ω).mulVec (γ • β ω)) =
          γ ^ 2 * U ((X ω, x ω, β ω), noiseCoord (ξ ω) (ξ_query ω)) := by
      simp [U, dotProduct_smul, Matrix.mulVec_smul, smul_eq_mul]; ring
    let V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ := fun s ↦
      ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ s.1.ofLp) *
        ((fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ (W *
          (Matrix.of fun i k ↦ α * s.1 k + s.2.2 i k)ᵀ *
          (Matrix.of fun i k ↦ α * s.1 k + s.2.2 i k)).mulVec s.1.ofLp)
    have hm_β : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ s.1 k) 8 (tfaLatentDataLaw n d) := fun k ↦ by
      rw [tfaLatentDataLaw_def]
      exact (memLp_coord_stdG k 8 (by simp)).comp_measurePreserving measurePreserving_fst
    have hm_x : ∀ k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * s.1 k + s.2.1 k) 8 (tfaLatentDataLaw n d) :=
      fun k ↦ by
        rw [tfaLatentDataLaw_def]
        exact (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
          measurePreserving_fst).const_mul α).add
          (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
            measurePreserving_fst).comp_measurePreserving measurePreserving_snd)
    have hm_X : ∀ i k, MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ α * s.1 k + s.2.2 i k) 8 (tfaLatentDataLaw n d) :=
      fun i k ↦ by
        rw [tfaLatentDataLaw_def]
        exact (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
          measurePreserving_fst).const_mul α).add
          ((((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
            measurePreserving_snd).comp_measurePreserving measurePreserving_snd)
    have hV_int : Integrable V (tfaLatentDataLaw n d) := by
      have hL : MemLp (fun s : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) ↦ (fun k ↦ α * s.1 k + s.2.1 k) ⬝ᵥ s.1.ofLp) 2
          (tfaLatentDataLaw n d) :=
        memLp_finsetSum Finset.univ fun k _ ↦
          (hm_x k |>.mono_exponent (by norm_num)).fun_mul (hm_β k |>.mono_exponent (by norm_num))
            (r := 2) (hpqr := holderTriple_four_four_two) |>.mono_exponent (by norm_num)
      exact hL.integrable_mul (memLp_two_quad_gram_mul hm_X hm_x hm_β W)
    have hV_meas : Measurable V :=
      (hU.comp ((measurable_tfaSignalMap α).prodMap measurable_id)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : Fin (n + 1) → ℝ))))
    simp_rw [hpt_γ, integral_const_mul, integral_tfa_obs h_tfa hU]
    rw [show (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          (Fin n → EuclideanSpace ℝ (Fin d))) × (Fin (n + 1) → ℝ) ↦
        U (Prod.map (tfaSignalMap α) id q)) = fun q ↦ V q.1 from rfl,
      tfaCanonicalMeasure_def, tfa_integral_comp_mp
        (measurePreserving_fst (μ := tfaLatentDataLaw n d) (ν := tfaNoiseLaw n σ))
        hV_meas.aestronglyMeasurable,
      tfaLatentDataLaw_def, integral_prod _ hV_int]
    have hmid (β₀ : EuclideanSpace ℝ (Fin d)) :
        (∫ p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)),
          V (β₀, p) ∂(μE.prod μG)) =
          (n : ℝ) * (α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) := by
      have hL_p : MemLp (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (fun k ↦ α * β₀ k + p.1 k) ⬝ᵥ β₀.ofLp) 2 (μE.prod μG) :=
        memLp_finsetSum Finset.univ fun k _ ↦ ((memLp_const (α * β₀ k)).add
          ((memLp_coord_stdG k 2 (by simp)).comp_measurePreserving
            measurePreserving_fst)).mul_const (β₀ k)
      have hR_p : MemLp (fun p : EuclideanSpace ℝ (Fin d) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          (fun k ↦ α * β₀ k + p.1 k) ⬝ᵥ (W *
            (Matrix.of fun i k ↦ α * β₀ k + p.2 i k)ᵀ *
            (Matrix.of fun i k ↦ α * β₀ k + p.2 i k)).mulVec β₀.ofLp) 2 (μE.prod μG) :=
        memLp_two_quad_gram_mul
          (fun i k ↦ (memLp_const (α * β₀ k)).add
            (((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving
              (measurePreserving_eval (fun _ : Fin n ↦ μE) i)).comp_measurePreserving
              measurePreserving_snd))
          (fun k ↦ (memLp_const (α * β₀ k)).add
            ((memLp_coord_stdG k 8 (by simp)).comp_measurePreserving measurePreserving_fst))
          (fun k ↦ memLp_const (β₀ k)) W
      have hint_p : Integrable (fun p ↦ V (β₀, p)) (μE.prod μG) := hL_p.integrable_mul hR_p
      rw [integral_prod _ hint_p]
      have hg_inner (g : EuclideanSpace ℝ (Fin d)) :
          (∫ G : Fin n → EuclideanSpace ℝ (Fin d), V (β₀, g, G) ∂μG) =
            (n : ℝ) * (α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) *
              ((α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g.ofLp) *
                (α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (W.mulVec β₀.ofLp) ⬝ᵥ g.ofLp)) := by
        let v : Fin d → ℝ := fun k ↦ α * β₀ k + g k
        have hV_exp (G : Fin n → EuclideanSpace ℝ (Fin d)) :
            V (β₀, g, G) = (v ⬝ᵥ β₀.ofLp) * ∑ i : Fin n,
              ((fun k ↦ α * β₀ k + G i k) ⬝ᵥ β₀.ofLp) *
                (v ⬝ᵥ W.mulVec (fun k ↦ α * β₀ k + G i k)) := by
          dsimp only [V, v]
          rw [gram_mulVec_sum W (Matrix.of fun i k ↦ α * β₀ k + G i k) β₀.ofLp, dotProduct_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct_smul, smul_eq_mul]; rfl
        have hrow_int (i : Fin n) : Integrable (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
            (v ⬝ᵥ β₀.ofLp) * (((fun k ↦ α * β₀ k + G i k) ⬝ᵥ β₀.ofLp) *
              (v ⬝ᵥ W.mulVec (fun k ↦ α * β₀ k + G i k)))) μG := by
          have hm1 : MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
              (fun k ↦ α * β₀ k + G i k) ⬝ᵥ β₀.ofLp) 2 μG :=
            memLp_finsetSum Finset.univ fun k _ ↦ ((memLp_const (α * β₀ k)).add
              ((memLp_coord_stdG k 2 (by simp)).comp_measurePreserving
                (measurePreserving_eval (fun _ : Fin n ↦ μE) i))).mul_const (β₀ k)
          have hm2 : MemLp (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
              v ⬝ᵥ W.mulVec (fun k ↦ α * β₀ k + G i k)) 2 μG :=
            memLp_finsetSum Finset.univ fun k _ ↦ (memLp_finsetSum Finset.univ fun l _ ↦
              ((memLp_const (α * β₀ l)).add ((memLp_coord_stdG l 2 (by simp)).comp_measurePreserving
                (measurePreserving_eval (fun _ : Fin n ↦ μE) i))).const_mul (W k l)).const_mul
              (v k)
          exact (hm1.integrable_mul hm2).const_mul _
        simp_rw [hV_exp, Finset.mul_sum]
        rw [integral_finsetSum _ fun i _ ↦ hrow_int i]
        have hi_val (i : Fin n) :
            (∫ G : Fin n → EuclideanSpace ℝ (Fin d),
              (v ⬝ᵥ β₀.ofLp) * (((fun k ↦ α * β₀ k + G i k) ⬝ᵥ β₀.ofLp) *
                (v ⬝ᵥ W.mulVec (fun k ↦ α * β₀ k + G i k))) ∂μG) =
              (v ⬝ᵥ β₀.ofLp) * ((α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) * (v ⬝ᵥ W.mulVec β₀.ofLp)) := by
          rw [integral_const_mul]
          congr 1
          let f : EuclideanSpace ℝ (Fin d) → ℝ := fun gi ↦
            (α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ gi.ofLp) *
              (α * (v ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec v) ⬝ᵥ gi.ofLp)
          have hf_meas : Measurable f :=
            (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
              measurable_const.mul (EuclideanSpace.proj k).continuous.measurable)).mul
              (measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦
                measurable_const.mul (EuclideanSpace.proj k).continuous.measurable))
          have hcomp_f : (fun G : Fin n → EuclideanSpace ℝ (Fin d) ↦
              ((fun k ↦ α * β₀ k + G i k) ⬝ᵥ β₀.ofLp) *
                (v ⬝ᵥ W.mulVec (fun k ↦ α * β₀ k + G i k))) = fun G ↦ f (Function.eval i G) := by
            ext G; dsimp [f, Function.eval]
            have h3 : (fun k ↦ α * β₀ k + G i k) = α • β₀.ofLp + (G i).ofLp := rfl
            have h1 : (fun k ↦ α * β₀ k + G i k) ⬝ᵥ β₀.ofLp =
                α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ (G i).ofLp := by
              rw [h3, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (G i).ofLp]
            have h2 : v ⬝ᵥ W.mulVec (fun k ↦ α * β₀ k + G i k) =
                α * (v ⬝ᵥ W.mulVec β₀.ofLp) + (Wᵀ.mulVec v) ⬝ᵥ (G i).ofLp := by
              rw [h3, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
                smul_eq_mul, dot_W_mulVec W v (G i).ofLp]
            rw [h1, h2]
          dsimp [μG]
          rw [hcomp_f, tfa_integral_comp_mp (measurePreserving_eval (fun _ : Fin n ↦ μE) i)
              hf_meas.aestronglyMeasurable,
            integral_affDot_mul_affDot_stdG, dotProduct_comm β₀.ofLp (Wᵀ.mulVec v),
            ← dot_W_mulVec W v β₀.ofLp]
          ring
        simp_rw [hi_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h3 : v = α • β₀.ofLp + g.ofLp := rfl
        have hv1 : v ⬝ᵥ β₀.ofLp = α * (β₀.ofLp ⬝ᵥ β₀.ofLp) + β₀.ofLp ⬝ᵥ g.ofLp := by
          rw [h3, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm g.ofLp]
        have hv2 : v ⬝ᵥ W.mulVec β₀.ofLp =
            α * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) + (W.mulVec β₀.ofLp) ⬝ᵥ g.ofLp := by
          rw [h3, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm g.ofLp]
        rw [hv1, hv2]; ring
      simp_rw [hg_inner, integral_const_mul]
      dsimp [μE]; rw [integral_affDot_mul_affDot_stdG, dotProduct_comm β₀.ofLp (W.mulVec β₀.ofLp)]
      ring
    rw [integral_congr_ae (ae_of_all _ hmid)]
    have hq1 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
          (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) ^ 2) μE := by
      have hmW := (memLp_quad_matrix_stdG W).mono_exponent (p := 2) (by norm_num)
      have hmN : MemLp (fun β₀ : EuclideanSpace ℝ (Fin d) ↦ (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) 2 μE := by
        have hm2 := (memLp_normSq_stdG (d := d)).mono_exponent (p := 4) (by norm_num)
        simpa [sq] using hm2.fun_mul hm2 (r := 2) (hpqr := holderTriple_four_four_two)
      have hmul : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
          (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) * (β₀.ofLp ⬝ᵥ β₀.ofLp) ^ 2) μE :=
        hmW.integrable_mul hmN
      simpa only [Matrix.one_mulVec] using hmul
    have hq2 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
          (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp)) μE :=
      integrable_quad_mul_quad_stdGaussian W 1
    have hq3 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦ β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) μE :=
      integrable_quad_stdGaussian W
    let k1 : ℝ := n * α ^ 4
    let k2 : ℝ := 2 * n * α ^ 2
    let k3 : ℝ := n
    have hpt_β (β₀ : EuclideanSpace ℝ (Fin d)) :
        (n : ℝ) * (α ^ 2 * (β₀.ofLp ⬝ᵥ β₀.ofLp) + 1) ^ 2 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) =
          k1 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
              (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) ^ 2) +
            k2 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
              (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp)) +
            k3 * (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) := by
      simp only [Matrix.one_mulVec]; dsimp [k1, k2, k3]; ring
    have hq12 : Integrable (fun β₀ : EuclideanSpace ℝ (Fin d) ↦
        k1 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
            (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) ^ 2) +
          k2 * ((β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
            (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp))) μE :=
      (hq1.const_mul k1).add (hq2.const_mul k2)
    simp_rw [hpt_β]
    rw [integral_add hq12 (hq3.const_mul k3), integral_add (hq1.const_mul k1) (hq2.const_mul k2),
      integral_const_mul, integral_const_mul, integral_const_mul,
      show (∫ β₀ : EuclideanSpace ℝ (Fin d), (β₀.ofLp ⬝ᵥ W.mulVec β₀.ofLp) *
          (β₀.ofLp ⬝ᵥ (1 : Matrix (Fin d) (Fin d) ℝ).mulVec β₀.ofLp) ^ 2 ∂μE) =
          (d + 2 : ℝ) * (d + 4 : ℝ) * W.trace by
        simp only [Matrix.one_mulVec]; exact integral_quad_norm_pow_four_stdGaussian W,
      integral_quad_mul_quad_stdGaussian, quadTracePair_one_right,
      integral_quad_stdGaussian]
    rw [tfaB4_def, tfaB5_def, traceN3_def]; dsimp [k1, k2, k3]; ring
  rw [hI1, hI2, add_zero]; ring

end TfaLinearTerms

end Papers.arxiv_2407_10005
