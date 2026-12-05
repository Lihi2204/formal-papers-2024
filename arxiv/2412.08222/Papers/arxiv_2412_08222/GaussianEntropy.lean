module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanzhe Yang, Youlong Wu, Dingzhu Wen, Yong
   Zhou, Yuanming Shi, "Structured IB: Improving Information Bottleneck with Structured Feature
   Learning", arXiv:2412.08222 (v2), https://arxiv.org/abs/2412.08222, DOI:
   https://doi.org/10.1609/aaai.v39i20.35499. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Multivariate Gaussian Differential Entropy and Joint Sum Covariance Calculus

Formalization of the multivariate Gaussian differential entropy and block Schur complement
analysis in Appendix A of `arXiv:2412.08222v2`:

1. **Joint Covariance Block Matrix (`jointSumCovMatrix`)**: For independent Gaussian vectors
   $Z \sim \mathcal{N}(\mu, \Sigma)$ and $Z' \sim \mathcal{N}(\mu', \Sigma')$, the joint vector
   $(Z + Z', Z)$ has block covariance matrix
   $\Sigma'' = \begin{pmatrix} \Sigma + \Sigma' & \Sigma \\ \Sigma & \Sigma \end{pmatrix}$,
   which is symmetric positive definite whenever $\Sigma, \Sigma' \succ 0$ and satisfies
   $\det(\Sigma'') = \det(\Sigma) \det(\Sigma')$ together with the Schur complement identity
   $\Sigma - \Sigma(\Sigma + \Sigma')^{-1}\Sigma = \Sigma(\Sigma + \Sigma')^{-1}\Sigma'$.
2. **Gaussian Sum & Joint Laws**: Pushforward distribution identities
   $Z + Z' \sim \mathcal{N}(\mu + \mu', \Sigma + \Sigma')$ and
   $(Z + Z', Z) \sim \mathcal{N}\!\left(\binom{\mu + \mu'}{\mu}, \Sigma''\right)$.
3. **Differential Entropy & Entropy Gain Threshold**: Closed-form multivariate Gaussian
   differential entropy
   $h(\mathcal{N}(\mu, \Sigma)) = \frac{1}{2} \log\bigl((2\pi e)^D \det \Sigma\bigr)$,
   difference identity
   $h(Z + Z', Z) - h(Z) = \frac{D}{2} \log(2\pi e) + \frac{1}{2} \log \det(\Sigma')$,
   and equivalence $h(Z + Z', Z) \ge h(Z) \iff \det(\Sigma') \ge (2\pi e)^{-D}$.

## Main declarations

- `jointSumCovMatrix`, `isSymm_jointSumCovMatrix`, `posDef_jointSumCovMatrix`,
  `det_jointSumCovMatrix`, `schurComplement_jointSumCovMatrix`: block covariance matrix of
  $(Z + Z', Z)$, positive definiteness, determinant factorization, and Schur complement.
- `hasLaw_add_of_indepFun_multivariateGaussian`,
  `hasLaw_jointSum_of_indepFun_multivariateGaussian`: Gaussian sum and joint laws.
- `relDiffEntropy_multivariateGaussian`: closed-form differential entropy of a non-degenerate
  multivariate Gaussian measure.
- `gaussianJointDiffEntropy_sub_eq`, `gaussianJointDiffEntropy_ge_iff`: differential entropy
  gain formula and the $\det(\Sigma') \ge (2\pi e)^{-D}$ criterion.

## Source correspondence

In `Formatting-Instructions-LaTeX-2025.tex` (`arXiv:2412.08222v2`):
- Appendix A (`\label{appendix}`, `eqs. (15)--(28)`): all declarations in this module.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory InformationTheory Matrix

namespace Papers.arxiv_2412_08222

section BlockCovariance

variable {ι : Type*}

/-- The $2 \times 2$ block covariance matrix
$\Sigma'' = \begin{pmatrix} \Sigma_1 + \Sigma_2 & \Sigma_1 \\ \Sigma_1 & \Sigma_1 \end{pmatrix}$
of the joint Gaussian vector $(Z + Z', Z)$ when $Z, Z'$ are independent with covariances
$\Sigma_1, \Sigma_2$. -/
@[expose] def jointSumCovMatrix (S₁ S₂ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (S₁ + S₂) S₁ S₁ S₁

/-- Definitional unfolding of `jointSumCovMatrix`. -/
lemma jointSumCovMatrix_def (S₁ S₂ : Matrix ι ι ℝ) :
    jointSumCovMatrix S₁ S₂ = Matrix.fromBlocks (S₁ + S₂) S₁ S₁ S₁ := rfl

/-- `jointSumCovMatrix S₁ S₂` is symmetric whenever `S₁` and `S₂` are symmetric. -/
lemma isSymm_jointSumCovMatrix {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁.IsSymm) (h₂ : S₂.IsSymm) :
    (jointSumCovMatrix S₁ S₂).IsSymm := by
  ext (i | i) (j | j) <;> simp only [Matrix.transpose_apply, jointSumCovMatrix_def,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂]
  · exact congrFun (congrFun (h₁.add h₂) i) j
  · exact congrFun (congrFun h₁ i) j
  · exact congrFun (congrFun h₁ i) j
  · exact congrFun (congrFun h₁ i) j

/-- Determinant factorization $\det(\Sigma'') = \det(\Sigma_1)\det(\Sigma_2)$ via Schur
complement on the lower-right block $\Sigma_1$. -/
theorem det_jointSumCovMatrix [Fintype ι] [DecidableEq ι] {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : IsUnit S₁.det) :
    (jointSumCovMatrix S₁ S₂).det = S₁.det * S₂.det := by
  let _ : Invertible S₁ := Matrix.invertibleOfIsUnitDet S₁ hS₁
  rw [jointSumCovMatrix_def, Matrix.det_fromBlocks₂₂]
  congr 1
  simp

/-- Alternative Schur complement identity used in Appendix A (preceding `eq. (23)`):
$\Sigma_1 - \Sigma_1(\Sigma_1 + \Sigma_2)^{-1}\Sigma_1 = \Sigma_1(\Sigma_1 + \Sigma_2)^{-1}\Sigma_2$
when $\Sigma_1 + \Sigma_2$ is invertible and $\Sigma_1, \Sigma_2$ commute. -/
theorem schurComplement_jointSumCovMatrix [Fintype ι] [DecidableEq ι] {S₁ S₂ : Matrix ι ι ℝ}
    (hsum : IsUnit (S₁ + S₂).det) (hcomm : Commute S₁ S₂) :
    S₁ - S₁ * (S₁ + S₂)⁻¹ * S₁ = S₁ * (S₂ * (S₁ + S₂)⁻¹) := by
  have hinv_r : (S₁ + S₂)⁻¹ * (S₁ + S₂) = 1 := Matrix.nonsing_inv_mul (S₁ + S₂) hsum
  have hcomm_sum : Commute (S₁ + S₂) S₂ := hcomm.add_left (Commute.refl S₂)
  have hcomm_inv : Commute (S₁ + S₂)⁻¹ S₂ := by
    have h1 : (S₁ + S₂)⁻¹ * (S₂ * (S₁ + S₂)) = (S₁ + S₂)⁻¹ * ((S₁ + S₂) * S₂) := by
      rw [hcomm_sum.eq]
    rw [← mul_assoc, ← mul_assoc, hinv_r, one_mul] at h1
    have h2 := congrArg (· * (S₁ + S₂)⁻¹) h1
    simp only [mul_assoc, Matrix.mul_nonsing_inv (S₁ + S₂) hsum, mul_one] at h2
    exact h2
  calc
    S₁ - S₁ * (S₁ + S₂)⁻¹ * S₁
      = S₁ * (1 - (S₁ + S₂)⁻¹ * S₁) := by rw [mul_sub, mul_one, mul_assoc]
    _ = S₁ * ((S₁ + S₂)⁻¹ * (S₁ + S₂) - (S₁ + S₂)⁻¹ * S₁) := by rw [hinv_r]
    _ = S₁ * ((S₁ + S₂)⁻¹ * ((S₁ + S₂) - S₁)) := by rw [← mul_sub]
    _ = S₁ * ((S₁ + S₂)⁻¹ * S₂) := by simp
    _ = S₁ * (S₂ * (S₁ + S₂)⁻¹) := by rw [hcomm_inv.eq]

private lemma finsupp_sum_add_right {α : Type*}
    (a b c : α →₀ ℝ) (g : α → α → ℝ → ℝ → ℝ)
    (hg_r : ∀ i j x y₁ y₂, g i j x (y₁ + y₂) = g i j x y₁ + g i j x y₂) :
    (a.sum fun i xi ↦ (b + c).sum fun j xj ↦ g i j xi xj) =
      (a.sum fun i xi ↦ b.sum fun j xj ↦ g i j xi xj) +
        (a.sum fun i xi ↦ c.sum fun j xj ↦ g i j xi xj) := by
  have hinner : ∀ i xi, ((b + c).sum fun j xj ↦ g i j xi xj) =
      (b.sum fun j xj ↦ g i j xi xj) + (c.sum fun j xj ↦ g i j xi xj) := fun i xi ↦
    Finsupp.sum_add_index' (fun j ↦ by
      have h0 := hg_r i j xi 0 0
      rw [add_zero] at h0
      linarith) (fun j y₁ y₂ ↦ hg_r i j xi y₁ y₂)
  simp_rw [hinner]
  rw [Finsupp.sum_add]

private lemma finsupp_sum_mapDomain_right {α β : Type*}
    (a : α →₀ ℝ) (b : α →₀ ℝ) (e : α → β) (g : α → β → ℝ → ℝ → ℝ)
    (hg_r : ∀ i j x y₁ y₂, g i j x (y₁ + y₂) = g i j x y₁ + g i j x y₂) :
    (a.sum fun i xi ↦ (b.mapDomain e).sum fun j xj ↦ g i j xi xj) =
      a.sum fun i xi ↦ b.sum fun j bj ↦ g i (e j) xi bj := by
  refine Finsupp.sum_congr fun i _ ↦ ?_
  exact Finsupp.sum_mapDomain_index (fun j ↦ by
    have h0 := hg_r i j (a i) 0 0
    rw [add_zero] at h0
    linarith) (fun j y₁ y₂ ↦ hg_r i j (a i) y₁ y₂)

/-- `jointSumCovMatrix S₁ S₂` is positive definite whenever `S₁` and `S₂` are positive definite. -/
theorem posDef_jointSumCovMatrix {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosDef) (h₂ : S₂.PosDef) :
    (jointSumCovMatrix S₁ S₂).PosDef := by
  classical
  refine ⟨isSymm_jointSumCovMatrix h₁.isHermitian h₂.isHermitian, fun x hx ↦ ?_⟩
  let u : ι →₀ ℝ := x.comapDomain Sum.inl Sum.inl_injective.injOn
  let v : ι →₀ ℝ := x.comapDomain Sum.inr Sum.inr_injective.injOn
  have hx_decomp : x = u.mapDomain Sum.inl + v.mapDomain Sum.inr := by
    ext (i | i) <;>
      simp [Finsupp.add_apply, Sum.inl_injective, Sum.inr_injective,
        Finsupp.mapDomain_of_notMem_range, u, v, Finsupp.comapDomain_apply]
  have hsum_inl : ∀ (a : ι →₀ ℝ) (f : ι ⊕ ι → ℝ → ℝ),
      (∀ i, f i 0 = 0) → (∀ i x y, f i (x + y) = f i x + f i y) →
      (a.mapDomain Sum.inl).sum f = a.sum fun i ai ↦ f (Sum.inl i) ai := fun a f hf hadd ↦
    Finsupp.sum_mapDomain_index (fun _ ↦ hf _) (fun _ _ _ ↦ hadd _ _ _)
  have hsum_inr : ∀ (a : ι →₀ ℝ) (f : ι ⊕ ι → ℝ → ℝ),
      (∀ i, f i 0 = 0) → (∀ i x y, f i (x + y) = f i x + f i y) →
      (a.mapDomain Sum.inr).sum f = a.sum fun i ai ↦ f (Sum.inr i) ai := fun a f hf hadd ↦
    Finsupp.sum_mapDomain_index (fun _ ↦ hf _) (fun _ _ _ ↦ hadd _ _ _)
  let M : (ι ⊕ ι) → (ι ⊕ ι) → ℝ := fun i j ↦ jointSumCovMatrix S₁ S₂ i j
  have hquad : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
      ((u + v).sum fun i ai ↦ (u + v).sum fun j aj ↦ star ai * S₁ i j * aj) +
        (u.sum fun i ai ↦ u.sum fun j aj ↦ star ai * S₂ i j * aj) := by
    conv_lhs => rw [hx_decomp]
    rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
      simp only [star_add, add_mul, Finsupp.sum_add]),
      finsupp_sum_add_right _ _ _ (fun i j xi xj ↦ star xi * M i j * xj)
        (fun _ _ _ _ _ ↦ by simp only [mul_add]),
      finsupp_sum_add_right _ _ _ (fun i j xi xj ↦ star xi * M i j * xj)
        (fun _ _ _ _ _ ↦ by simp only [mul_add]),
      hsum_inl _ _ (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp only [star_add, add_mul, Finsupp.sum_add]),
      hsum_inl _ _ (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp only [star_add, add_mul, Finsupp.sum_add]),
      hsum_inr _ _ (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp only [star_add, add_mul, Finsupp.sum_add]),
      hsum_inr _ _ (fun _ ↦ by simp)
        (fun _ _ _ ↦ by simp only [star_add, add_mul, Finsupp.sum_add]),
      finsupp_sum_mapDomain_right _ _ Sum.inl _
        (fun _ _ _ _ _ ↦ by simp only [mul_add]),
      finsupp_sum_mapDomain_right _ _ Sum.inr _
        (fun _ _ _ _ _ ↦ by simp only [mul_add]),
      finsupp_sum_mapDomain_right _ _ Sum.inl _
        (fun _ _ _ _ _ ↦ by simp only [mul_add]),
      finsupp_sum_mapDomain_right _ _ Sum.inr _
        (fun _ _ _ _ _ ↦ by simp only [mul_add])]
    simp only [M, jointSumCovMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, star_trivial]
    have hsym : (v.sum fun i vi ↦ u.sum fun j uj ↦ vi * S₁ i j * uj) =
        (u.sum fun i ui ↦ v.sum fun j vj ↦ ui * S₁ i j * vj) := by
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
      have hs : S₁ j i = S₁ i j := h₁.isHermitian.isSymm.apply i j
      rw [hs]
      ring
    have hrhs₁ : ((u + v).sum fun i ai ↦ (u + v).sum fun j aj ↦ ai * S₁ i j * aj) =
        (u.sum fun i ui ↦ u.sum fun j uj ↦ ui * S₁ i j * uj) +
          (u.sum fun i ui ↦ v.sum fun j vj ↦ ui * S₁ i j * vj) +
          (v.sum fun i vi ↦ u.sum fun j uj ↦ vi * S₁ i j * uj) +
          (v.sum fun i vi ↦ v.sum fun j vj ↦ vi * S₁ i j * vj) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by
        simp only [add_mul, Finsupp.sum_add]),
        finsupp_sum_add_right _ _ _ (fun i j ai aj ↦ ai * S₁ i j * aj)
          (fun _ _ _ _ _ ↦ by simp only [mul_add]),
        finsupp_sum_add_right _ _ _ (fun i j ai aj ↦ ai * S₁ i j * aj)
          (fun _ _ _ _ _ ↦ by simp only [mul_add])]
      ring
    rw [hrhs₁, hsym]
    simp only [mul_add, add_mul, Finsupp.sum_add]
    ring
  change (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) > 0
  rw [hquad]
  have hnn₁ : 0 ≤ (u + v).sum fun i ai ↦ (u + v).sum fun j aj ↦ star ai * S₁ i j * aj :=
    h₁.posSemidef.2 (u + v)
  have hnn₂ : 0 ≤ u.sum fun i ai ↦ u.sum fun j aj ↦ star ai * S₂ i j * aj :=
    h₂.posSemidef.2 u
  by_cases hu : u = 0
  · rw [hu, zero_add, Finsupp.sum_zero_index, add_zero]
    have hv : v ≠ 0 := by
      intro hv
      apply hx
      rw [hx_decomp, hu, hv]
      simp
    exact h₁.2 hv
  · exact add_pos_of_nonneg_of_pos hnn₁ (h₂.2 hu)

end BlockCovariance

section GaussianLaws

private lemma sumEquivProd_symm_inner {ι : Type*} [Fintype ι] (a b c d : EuclideanSpace ℝ ι) :
    ⟪EuclideanSpace.sumEquivProd.symm (a, b), EuclideanSpace.sumEquivProd.symm (c, d)⟫ =
      ⟪a, c⟫ + ⟪b, d⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  rfl

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

/-- Sum of two independent multivariate Gaussian random vectors $Z \sim \mathcal{N}(\mu, \Sigma)$
and $Z' \sim \mathcal{N}(\mu', \Sigma')$ has law $\mathcal{N}(\mu + \mu', \Sigma + \Sigma')$. -/
theorem hasLaw_add_of_indepFun_multivariateGaussian
    {Z Z' : Ω → EuclideanSpace ℝ ι} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ μ' : EuclideanSpace ℝ ι} {S S' : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hS' : S'.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian μ S) P)
    (hZ' : HasLaw Z' (multivariateGaussian μ' S') P)
    (hind : Z ⟂ᵢ[P] Z') :
    HasLaw (fun ω ↦ Z ω + Z' ω) (multivariateGaussian (μ + μ') (S + S')) P where
  aemeasurable := hZ.aemeasurable.add hZ'.aemeasurable
  map_eq := by
    apply Measure.ext_of_charFun
    ext t
    have hcf_add : charFun (P.map (fun ω ↦ Z ω + Z' ω)) t =
        charFun (P.map Z) t * charFun (P.map Z') t :=
      congrFun (IndepFun.charFun_map_add_eq_mul hZ.aemeasurable hZ'.aemeasurable hind) t
    rw [hcf_add, hZ.map_eq, hZ'.map_eq, charFun_multivariateGaussian hS t,
      charFun_multivariateGaussian hS' t, charFun_multivariateGaussian (hS.add hS') t,
      ← Complex.exp_add]
    congr 1
    simp only [inner_add_right, Complex.ofReal_add, Matrix.add_mulVec, dotProduct_add]
    ring

/-- Joint law of `(Z + Z', Z)` encoded on `EuclideanSpace ℝ (ι ⊕ ι)` when `Z` and `Z'` are
independent multivariate Gaussians with parameters `(μ, S)` and `(μ', S')`. -/
theorem hasLaw_jointSum_of_indepFun_multivariateGaussian
    {Z Z' : Ω → EuclideanSpace ℝ ι} {P : Measure Ω} [IsProbabilityMeasure P]
    {μ μ' : EuclideanSpace ℝ ι} {S S' : Matrix ι ι ℝ}
    (hS : S.PosDef) (hS' : S'.PosDef)
    (hZ : HasLaw Z (multivariateGaussian μ S) P)
    (hZ' : HasLaw Z' (multivariateGaussian μ' S') P)
    (hind : Z ⟂ᵢ[P] Z') :
    HasLaw (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Z ω + Z' ω, Z ω))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ + μ', μ))
        (jointSumCovMatrix S S')) P where
  aemeasurable :=
    EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp_aemeasurable
      ((hZ.aemeasurable.add hZ'.aemeasurable).prodMk hZ.aemeasurable)
  map_eq := by
    have hjoint_psd : (jointSumCovMatrix S S').PosSemidef :=
      (posDef_jointSumCovMatrix hS hS').posSemidef
    apply Measure.ext_of_charFun
    ext t
    obtain ⟨t₁, t₂, rfl⟩ : ∃ t₁ t₂, EuclideanSpace.sumEquivProd.symm (t₁, t₂) = t :=
      ⟨(EuclideanSpace.sumEquivProd t).1, (EuclideanSpace.sumEquivProd t).2,
        EuclideanSpace.sumEquivProd.symm_apply_apply t⟩
    let U : Ω → EuclideanSpace ℝ (ι ⊕ ι) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (Z ω, Z ω)
    let V : Ω → EuclideanSpace ℝ (ι ⊕ ι) :=
      fun ω ↦ EuclideanSpace.sumEquivProd.symm (Z' ω, 0)
    have hsplit : (fun ω ↦ EuclideanSpace.sumEquivProd.symm (Z ω + Z' ω, Z ω)) = U + V := by
      ext ω : 1
      apply WithLp.ofLp_injective 2
      ext (i | i)
      · rfl
      · simp [U, V]
    have hU_meas : AEMeasurable U P :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp_aemeasurable
        (hZ.aemeasurable.prodMk hZ.aemeasurable)
    have hV_meas : AEMeasurable V P :=
      EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp_aemeasurable
        (hZ'.aemeasurable.prodMk aemeasurable_const)
    have hind_UV : U ⟂ᵢ[P] V := by
      have hm₁ : Measurable (fun x : EuclideanSpace ℝ ι ↦
          EuclideanSpace.sumEquivProd.symm (x, x)) := by fun_prop
      have hm₂ : Measurable (fun y : EuclideanSpace ℝ ι ↦
          EuclideanSpace.sumEquivProd.symm (y, (0 : EuclideanSpace ℝ ι))) := by fun_prop
      exact hind.comp hm₁ hm₂
    have hcf_U : charFun (P.map U) (EuclideanSpace.sumEquivProd.symm (t₁, t₂)) =
        charFun (P.map Z) (t₁ + t₂) := by
      rw [charFun_apply, charFun_apply, integral_map hU_meas (by fun_prop),
        integral_map hZ.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      change Complex.exp (↑⟪EuclideanSpace.sumEquivProd.symm (Z ω, Z ω),
        EuclideanSpace.sumEquivProd.symm (t₁, t₂)⟫ * Complex.I) = _
      rw [sumEquivProd_symm_inner, ← inner_add_right]
    have hcf_V : charFun (P.map V) (EuclideanSpace.sumEquivProd.symm (t₁, t₂)) =
        charFun (P.map Z') t₁ := by
      rw [charFun_apply, charFun_apply, integral_map hV_meas (by fun_prop),
        integral_map hZ'.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      change Complex.exp (↑⟪EuclideanSpace.sumEquivProd.symm (Z' ω, 0),
        EuclideanSpace.sumEquivProd.symm (t₁, t₂)⟫ * Complex.I) = _
      rw [sumEquivProd_symm_inner, inner_zero_left, add_zero]
    rw [hsplit, congrFun (IndepFun.charFun_map_add_eq_mul hU_meas hV_meas hind_UV) _,
      Pi.mul_apply, hcf_U, hcf_V, hZ.map_eq, hZ'.map_eq,
      charFun_multivariateGaussian hS.posSemidef (t₁ + t₂),
      charFun_multivariateGaussian hS'.posSemidef t₁,
      charFun_multivariateGaussian hjoint_psd, ← Complex.exp_add]
    congr 1
    have hmean : ⟪EuclideanSpace.sumEquivProd.symm (t₁, t₂),
        EuclideanSpace.sumEquivProd.symm (μ + μ', μ)⟫ =
        ⟪t₁ + t₂, μ⟫ + ⟪t₁, μ'⟫ := by
      rw [sumEquivProd_symm_inner, inner_add_right, inner_add_left]
      ring
    have hcov : (EuclideanSpace.sumEquivProd.symm (t₁, t₂)).ofLp ⬝ᵥ
        (jointSumCovMatrix S S') *ᵥ (EuclideanSpace.sumEquivProd.symm (t₁, t₂)).ofLp =
        (t₁ + t₂).ofLp ⬝ᵥ S *ᵥ (t₁ + t₂).ofLp + t₁.ofLp ⬝ᵥ S' *ᵥ t₁.ofLp := by
      rw [jointSumCovMatrix_def]
      have hvec : (EuclideanSpace.sumEquivProd.symm (t₁, t₂)).ofLp =
          Sum.elim t₁.ofLp t₂.ofLp := by
        ext (i | i) <;> rfl
      rw [hvec]
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.fromBlocks_mulVec, Matrix.add_mulVec, Matrix.mulVec_add,
        dotProduct, WithLp.ofLp_add, Pi.add_apply, Finset.sum_add_distrib, add_mul, mul_add]
      ring
    rw [hmean, hcov]
    simp only [Complex.ofReal_add]
    ring

end GaussianLaws

section DifferentialEntropy

private lemma integrable_sum {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {f : κ → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset κ) {f : κ → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_quadForm_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) (multivariateGaussian μ S) := by
  have hrewrite : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) =
      fun x ↦ ∑ i : ι, ∑ j : ι, S⁻¹ i j * ((x i - μ i) * (x j - μ j)) := by
    ext x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (S⁻¹ *ᵥ (x - μ).ofLp) i * (x.ofLp i - μ.ofLp i) = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [Pi.sub_apply]
    ring
  rw [hrewrite]
  refine integrable_sum Finset.univ fun i _ ↦ integrable_sum Finset.univ fun j _ ↦ ?_
  have hid := IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)
  have hcoord : ∀ i : ι,
      MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (multivariateGaussian μ S) :=
    fun i ↦ hid.norm.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ PiLp.norm_apply_le x i)
  have hmem_i : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i - μ i) 2 (multivariateGaussian μ S) :=
    (hcoord i).sub (memLp_const _)
  have hmem_j : MemLp (fun x : EuclideanSpace ℝ ι ↦ x j - μ j) 2 (multivariateGaussian μ S) :=
    (hcoord j).sub (memLp_const _)
  exact (hmem_i.integrable_mul hmem_j).const_mul (S⁻¹ i j)

private lemma integral_quadForm_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    ∫ x : EuclideanSpace ℝ ι, ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ ∂(multivariateGaussian μ S) =
      (Fintype.card ι : ℝ) := by
  have hrewrite : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) =
      fun x ↦ ∑ i : ι, ∑ j : ι, S⁻¹ i j * ((x i - μ i) * (x j - μ j)) := by
    ext x
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (S⁻¹ *ᵥ (x - μ).ofLp) i * (x.ofLp i - μ.ofLp i) = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [Pi.sub_apply]
    ring
  have hid := IsGaussian.memLp_two_id (μ := multivariateGaussian μ S)
  have hcoord : ∀ i : ι,
      MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 (multivariateGaussian μ S) :=
    fun i ↦ hid.norm.mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ PiLp.norm_apply_le x i)
  have hmem : ∀ i : ι,
      MemLp (fun x : EuclideanSpace ℝ ι ↦ x i - μ i) 2 (multivariateGaussian μ S) :=
    fun i ↦ (hcoord i).sub (memLp_const _)
  have hint_ij : ∀ i j : ι, Integrable
      (fun x : EuclideanSpace ℝ ι ↦ S⁻¹ i j * ((x i - μ i) * (x j - μ j)))
      (multivariateGaussian μ S) :=
    fun i j ↦ ((hmem i).integrable_mul (hmem j)).const_mul (S⁻¹ i j)
  have hint_inner : ∀ i : ι, Integrable
      (fun x : EuclideanSpace ℝ ι ↦ ∑ j : ι, S⁻¹ i j * ((x i - μ i) * (x j - μ j)))
      (multivariateGaussian μ S) :=
    fun i ↦ integrable_sum Finset.univ fun j _ ↦ hint_ij i j
  rw [hrewrite, integral_sum Finset.univ (fun i _ ↦ hint_inner i)]
  have hsum_j : ∀ i : ι,
      (∫ x : EuclideanSpace ℝ ι, ∑ j : ι, S⁻¹ i j * ((x i - μ i) * (x j - μ j))
        ∂(multivariateGaussian μ S)) =
      ∑ j : ι, S⁻¹ i j * ∫ x : EuclideanSpace ℝ ι, (x i - μ i) * (x j - μ j)
        ∂(multivariateGaussian μ S) := by
    intro i
    rw [integral_sum Finset.univ (fun j _ ↦ hint_ij i j)]
    simp only [integral_const_mul]
  simp_rw [hsum_j]
  have hcov_entry : ∀ i j : ι,
      ∫ x : EuclideanSpace ℝ ι, (x i - μ i) * (x j - μ j) ∂(multivariateGaussian μ S) = S i j := by
    intro i j
    have h1 := covariance_eval_multivariateGaussian hS.posSemidef (μ := μ) i j
    rw [covariance_eq_sub (hcoord i) (hcoord j)] at h1
    simp only [TauCeti.Probability.integral_eval_multivariateGaussian, Pi.mul_apply] at h1
    have hexp : (fun x : EuclideanSpace ℝ ι ↦ (x i - μ i) * (x j - μ j)) =
        fun x ↦ x i * x j - x i * μ j - μ i * x j + μ i * μ j := by
      ext x
      ring
    have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * x j) (multivariateGaussian μ S) :=
      (hcoord i).integrable_mul (hcoord j)
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * μ j) (multivariateGaussian μ S) :=
      ((hcoord i).integrable one_le_two).mul_const (μ j)
    have hint3 : Integrable (fun x : EuclideanSpace ℝ ι ↦ μ i * x j) (multivariateGaussian μ S) :=
      ((hcoord j).integrable one_le_two).const_mul (μ i)
    rw [hexp, integral_add, integral_sub, integral_sub,
      integral_mul_const, integral_const_mul, integral_const,
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]
    · simp only [probReal_univ, one_smul]
      linarith
    · exact hint1
    · exact hint2
    · exact hint1.sub hint2
    · exact hint3
    · exact (hint1.sub hint2).sub hint3
    · exact integrable_const _
  simp only [hcov_entry]
  calc
    ∑ i : ι, ∑ j : ι, S⁻¹ i j * S i j
      = ∑ i : ι, ∑ j : ι, S⁻¹ i j * S j i := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hS.isHermitian.isSymm.apply i j]
    _ = ∑ i : ι, (S⁻¹ * S) i i := by simp [Matrix.mul_apply]
    _ = ∑ i : ι, (1 : Matrix ι ι ℝ) i i := by
        rw [Matrix.nonsing_inv_mul S hS.det_pos.ne'.isUnit]
    _ = (Fintype.card ι : ℝ) := by simp

/-- Closed-form differential entropy of a non-degenerate multivariate Gaussian distribution
$\mathcal{N}(\mu, \Sigma)$ on `EuclideanSpace ℝ ι`:
$h(\mathcal{N}(\mu, \Sigma)) = \frac{1}{2} \log\bigl((2\pi e)^{|\iota|} \det \Sigma\bigr)$. -/
theorem relDiffEntropy_multivariateGaussian
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    relDiffEntropy (volume : Measure (EuclideanSpace ℝ ι)) (multivariateGaussian μ S) =
      ((2⁻¹ * Real.log ((2 * Real.pi * Real.exp 1) ^ Fintype.card ι * S.det) : ℝ) : EReal) := by
  have hac : multivariateGaussian μ S ≪ (volume : Measure (EuclideanSpace ℝ ι)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ]
    exact withDensity_absolutelyContinuous _ _
  have hrn := TauCeti.Probability.rnDeriv_multivariateGaussian hS μ
  have hlog_eq : ∀ x : EuclideanSpace ℝ ι,
      Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal) =
        -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det -
          2⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    intro x
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF,
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    have h2pi : 0 < (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hdet : 0 < S.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS.det_pos _
    have hexp : 0 < Real.exp (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ / 2) := Real.exp_pos _
    rw [Real.log_mul (mul_pos h2pi hdet).ne' hexp.ne', Real.log_mul h2pi.ne' hdet.ne',
      Real.log_rpow (by positivity), Real.log_rpow hS.det_pos, Real.log_exp]
    ring
  have hint_log : Integrable
      (fun x ↦ Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal))
      (multivariateGaussian μ S) := by
    simp_rw [hlog_eq]
    exact ((integrable_const _).sub (integrable_const _)).sub
      ((integrable_quadForm_multivariateGaussian μ S).const_mul 2⁻¹)
  have hint_pdf_vol : Integrable
      (fun x ↦ (TauCeti.Probability.multivariateGaussianPDF μ S x).toReal *
        Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal))
      (volume : Measure (EuclideanSpace ℝ ι)) := by
    have hwd := (integrable_withDensity_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)
      (Filter.Eventually.of_forall fun x ↦
        TauCeti.Probability.multivariateGaussianPDF_lt_top μ S x)).1
      (TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ ▸ hint_log)
    simpa [smul_eq_mul, mul_comm] using hwd
  have hint_mul : Integrable
      (fun x ↦ ((multivariateGaussian μ S).rnDeriv volume x).toReal *
        Real.log (((multivariateGaussian μ S).rnDeriv volume x).toReal))
      (volume : Measure (EuclideanSpace ℝ ι)) :=
    hint_pdf_vol.congr (hrn.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [relDiffEntropy_of_integrable hac hint_mul]
  congr 1
  have hint_eq_pdf : ∫ x, ((multivariateGaussian μ S).rnDeriv volume x).toReal *
      Real.log (((multivariateGaussian μ S).rnDeriv volume x).toReal)
      ∂(volume : Measure (EuclideanSpace ℝ ι)) =
      ∫ x, Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal)
        ∂(multivariateGaussian μ S) := by
    have hwd_int : ∫ x, Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal)
        ∂(volume.withDensity (TauCeti.Probability.multivariateGaussianPDF μ S)) =
        ∫ x, (TauCeti.Probability.multivariateGaussianPDF μ S x).toReal *
          Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal)
          ∂(volume : Measure (EuclideanSpace ℝ ι)) := by
      rw [integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF μ S)
        (Filter.Eventually.of_forall fun x ↦
          TauCeti.Probability.multivariateGaussianPDF_lt_top μ S x)]
      simp [smul_eq_mul]
    rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ] at hwd_int
    exact (integral_congr_ae (hrn.mono fun x hx ↦ by rw [hx])).trans hwd_int.symm
  have hint_val : ∫ x, Real.log ((TauCeti.Probability.multivariateGaussianPDF μ S x).toReal)
      ∂(multivariateGaussian μ S) =
      -(Fintype.card ι : ℝ) / 2 * Real.log (2 * Real.pi) - 2⁻¹ * Real.log S.det -
        2⁻¹ * (Fintype.card ι : ℝ) := by
    simp_rw [hlog_eq]
    rw [integral_sub, integral_sub, integral_const, integral_const, integral_const_mul,
      integral_quadForm_multivariateGaussian μ hS]
    · simp
    · exact integrable_const _
    · exact integrable_const _
    · exact (integrable_const _).sub (integrable_const _)
    · exact (integrable_quadForm_multivariateGaussian μ S).const_mul 2⁻¹
  rw [hint_eq_pdf, hint_val]
  have hpos_pow : 0 < (2 * Real.pi * Real.exp 1) ^ Fintype.card ι := by positivity
  rw [Real.log_mul hpos_pow.ne' hS.det_pos.ne', Real.log_pow,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne',
    Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_exp]
  ring

/-- Differential entropy difference
$h(Z + Z', Z) - h(Z) = \frac{D}{2} \log(2\pi e) + \frac{1}{2} \log \det(\Sigma')$
for independent $D$-dimensional Gaussians $Z \sim \mathcal{N}(\mu, \Sigma)$ and
$Z' \sim \mathcal{N}(\mu', \Sigma')$ (`eq. (26)` of Appendix A). -/
theorem gaussianJointDiffEntropy_sub_eq {D : ℕ}
    (μ μ' : EuclideanSpace ℝ (Fin D)) {S S' : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosDef) (hS' : S'.PosDef) :
    (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin D ⊕ Fin D)))
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ + μ', μ))
        (jointSumCovMatrix S S'))).toReal -
      (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin D)))
        (multivariateGaussian μ S)).toReal =
      (D : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log S'.det := by
  rw [relDiffEntropy_multivariateGaussian _ (posDef_jointSumCovMatrix hS hS'),
    relDiffEntropy_multivariateGaussian μ hS, EReal.toReal_coe, EReal.toReal_coe,
    det_jointSumCovMatrix hS.det_pos.ne'.isUnit]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have hpow1 : 0 < (2 * Real.pi * Real.exp 1) ^ (D + D) := by positivity
  have hpow2 : 0 < (2 * Real.pi * Real.exp 1) ^ D := by positivity
  rw [Real.log_mul hpow1.ne' (mul_pos hS.det_pos hS'.det_pos).ne',
    Real.log_mul hS.det_pos.ne' hS'.det_pos.ne',
    Real.log_mul hpow2.ne' hS.det_pos.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Differential entropy gain condition (`eqs. (27)--(28)` of Appendix A):
$h(Z + Z', Z) \ge h(Z) \iff \det(\Sigma') \ge (2\pi e)^{-D}$. -/
theorem gaussianJointDiffEntropy_ge_iff {D : ℕ}
    (μ μ' : EuclideanSpace ℝ (Fin D)) {S S' : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosDef) (hS' : S'.PosDef) :
    (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin D)))
      (multivariateGaussian μ S)).toReal ≤
      (relDiffEntropy (volume : Measure (EuclideanSpace ℝ (Fin D ⊕ Fin D)))
        (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ + μ', μ))
          (jointSumCovMatrix S S'))).toReal ↔
      (2 * Real.pi * Real.exp 1) ^ (-(D : ℝ)) ≤ S'.det := by
  have hdiff := gaussianJointDiffEntropy_sub_eq μ μ' hS hS'
  have hbase : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hrpow : (2 * Real.pi * Real.exp 1) ^ (-(D : ℝ)) =
      ((2 * Real.pi * Real.exp 1) ^ D)⁻¹ := by
    rw [Real.rpow_neg hbase.le, Real.rpow_natCast]
  rw [hrpow, ← sub_nonneg, hdiff]
  constructor
  · intro hnn
    have hlog_nn : 0 ≤ Real.log (((2 * Real.pi * Real.exp 1) ^ D) * S'.det) := by
      rw [Real.log_mul (pow_pos hbase D).ne' hS'.det_pos.ne', Real.log_pow]
      linarith
    have hprod_ge : 1 ≤ ((2 * Real.pi * Real.exp 1) ^ D) * S'.det :=
      (Real.log_nonneg_iff (mul_pos (pow_pos hbase D) hS'.det_pos)).1 hlog_nn
    exact (inv_le_iff_one_le_mul₀' (pow_pos hbase D)).2 hprod_ge
  · intro hdet
    have hprod_ge : 1 ≤ ((2 * Real.pi * Real.exp 1) ^ D) * S'.det :=
      (inv_le_iff_one_le_mul₀' (pow_pos hbase D)).1 hdet
    have hlog_nn : 0 ≤ Real.log (((2 * Real.pi * Real.exp 1) ^ D) * S'.det) :=
      Real.log_nonneg hprod_ge
    rw [Real.log_mul (pow_pos hbase D).ne' hS'.det_pos.ne', Real.log_pow] at hlog_nn
    linarith

end DifferentialEntropy

end Papers.arxiv_2412_08222
