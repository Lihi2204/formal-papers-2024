module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Sadr, Peyman Mohajerin Esfahani,
   Hossein Gorji, "Optimal Transportation by Orthogonal Coupling Dynamics", arXiv:2410.08060,
   https://arxiv.org/abs/2410.08060, DOI: https://doi.org/10.1137/25m1734555. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_08060.Defs

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Jointly Centered Gaussian Conditional Expectation and Moments

This module formalizes the multivariate Gaussian conditioning identities used in Section 4 of
Mohsen Sadr, Peyman Mohajerin Esfahani, and Hossein Gorji, *Optimal Transportation by Orthogonal
Coupling Dynamics* (`arXiv:2410.08060`), using only standard Lean axioms:

* The canonical coordinate equivalence
  `prodEquivSum : E n × E n ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n)`
  and the jointly centered Gaussian predicate `IsJointCenteredGaussian`.
* Marginal laws, zero means, `L²` integrability, and exact second-moment / cross-covariance
  identities for jointly centered Gaussian pairs.
* Exact Gaussian conditional expectations `gaussian_condExp_Y_given_X`
  (`E[Y | X] = Jᵀ Σ_μ⁻¹ X`) and `gaussian_condExp_X_given_Y` (`E[X | Y] = J Σ_ν⁻¹ Y`).
-/

public section

namespace Papers.arxiv_2410_08060

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder

private lemma toEuclideanLin_apply_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    (A.toEuclideanLin x) i = (A *ᵥ x.ofLp) i := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]

/-- Canonical continuous linear equivalence identifying `ℝ^n × ℝ^n` with `ℝ^{Fin n ⊕ Fin n}`. -/
noncomputable def prodEquivSum (n : ℕ) :
    (E n × E n) ≃L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => WithLp.toLp 2 (Sum.elim z.1.ofLp z.2.ofLp)
      invFun := fun v =>
        (WithLp.toLp 2 (fun i => v (Sum.inl i)), WithLp.toLp 2 (fun i => v (Sum.inr i)))
      map_add' := fun _ _ => by ext k; cases k <;> rfl
      map_smul' := fun _ _ => by ext k; cases k <;> rfl
      left_inv := fun _ => by ext i <;> rfl
      right_inv := fun _ => by ext k; cases k <;> rfl }

@[simp]
lemma prodEquivSum_apply_inl {n : ℕ} (z : E n × E n) (i : Fin n) :
    prodEquivSum n z (Sum.inl i) = z.1 i := by
  rfl

@[simp]
lemma prodEquivSum_apply_inr {n : ℕ} (z : E n × E n) (i : Fin n) :
    prodEquivSum n z (Sum.inr i) = z.2 i := by
  rfl

@[simp]
lemma prodEquivSum_symm_apply_fst {n : ℕ} (v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    ((prodEquivSum n).symm v).1 i = v (Sum.inl i) := by
  rfl

@[simp]
lemma prodEquivSum_symm_apply_snd {n : ℕ} (v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    ((prodEquivSum n).symm v).2 i = v (Sum.inr i) := by
  rfl

/-- `(X, Y)` is jointly centered Gaussian with block covariance `fromBlocks Sμ J Jᵀ Sν`. -/
def IsJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X Y : Ω → E n) (Sμ Sν J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  P.map (fun ω => prodEquivSum n (X ω, Y ω)) =
    multivariateGaussian 0 (Matrix.fromBlocks Sμ J Jᵀ Sν)

lemma isJointCenteredGaussian_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (X Y : Ω → E n) (Sμ Sν J : Matrix (Fin n) (Fin n) ℝ) :
    IsJointCenteredGaussian P X Y Sμ Sν J ↔
      P.map (fun ω => prodEquivSum n (X ω, Y ω)) =
        multivariateGaussian 0 (Matrix.fromBlocks Sμ J Jᵀ Sν) := by
  rfl

private lemma posSemidef_fromBlocks_topLeft {n : ℕ} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) : Sμ.PosSemidef := by
  have heq : (Matrix.fromBlocks Sμ J Jᵀ Sν).submatrix Sum.inl Sum.inl = Sμ := by ext i j; rfl
  rw [← heq]
  exact hΓ.submatrix Sum.inl

private lemma posSemidef_fromBlocks_bottomRight {n : ℕ} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) : Sν.PosSemidef := by
  have heq : (Matrix.fromBlocks Sμ J Jᵀ Sν).submatrix Sum.inr Sum.inr = Sν := by ext i j; rfl
  rw [← heq]
  exact hΓ.submatrix Sum.inr

private lemma posSemidef_fromBlocks_diag {n : ℕ} {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · have h1T : S₁ᵀ = S₁ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS₁.isHermitian
    have h2T : S₂ᵀ = S₂ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS₂.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero, h1T, h2T]
  · have h1 : 0 ≤ star (x ∘ Sum.inl) ⬝ᵥ S₁ *ᵥ (x ∘ Sum.inl) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₁).2 (x ∘ Sum.inl)
    have h2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (x ∘ Sum.inr) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS₂).2 (x ∘ Sum.inr)
    have hsplit : star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ S₁ *ᵥ (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (x ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    linarith

private lemma map_fst_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) :
    P.map X = multivariateGaussian 0 Sμ := by
  let f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → E n :=
    fun v => WithLp.toLp 2 fun k => v (Sum.inl k)
  have hf : Measurable f :=
    continuous_fst.measurable.comp (prodEquivSum n).symm.continuous.measurable
  have hXY : Measurable fun ω => prodEquivSum n (X ω, Y ω) :=
    (prodEquivSum n).continuous.measurable.comp (hX.prodMk hY)
  have hcomp : f ∘ (fun ω => prodEquivSum n (X ω, Y ω)) = X := by funext ω; ext i; rfl
  have hmap : P.map X = (multivariateGaussian 0 (Matrix.fromBlocks Sμ J Jᵀ Sν)).map f := by
    rw [← (isJointCenteredGaussian_iff ..).mp hG, Measure.map_map hf hXY, hcomp]
  have h0 : (WithLp.toLp 2 fun k : Fin n => (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (Sum.inl k)) =
      (0 : E n) := by ext i; rfl
  have hsub : (Matrix.fromBlocks Sμ J Jᵀ Sν).submatrix Sum.inl Sum.inl = Sμ := by ext i j; rfl
  rw [hmap]
  have h := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) hΓ (Sum.inl : Fin n → Fin n ⊕ Fin n)
  rwa [h0, hsub] at h

private lemma map_snd_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) :
    P.map Y = multivariateGaussian 0 Sν := by
  let f : EuclideanSpace ℝ (Fin n ⊕ Fin n) → E n :=
    fun v => WithLp.toLp 2 fun k => v (Sum.inr k)
  have hf : Measurable f :=
    continuous_snd.measurable.comp (prodEquivSum n).symm.continuous.measurable
  have hXY : Measurable fun ω => prodEquivSum n (X ω, Y ω) :=
    (prodEquivSum n).continuous.measurable.comp (hX.prodMk hY)
  have hcomp : f ∘ (fun ω => prodEquivSum n (X ω, Y ω)) = Y := by funext ω; ext i; rfl
  have hmap : P.map Y = (multivariateGaussian 0 (Matrix.fromBlocks Sμ J Jᵀ Sν)).map f := by
    rw [← (isJointCenteredGaussian_iff ..).mp hG, Measure.map_map hf hXY, hcomp]
  have h0 : (WithLp.toLp 2 fun k : Fin n => (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (Sum.inr k)) =
      (0 : E n) := by ext i; rfl
  have hsub : (Matrix.fromBlocks Sμ J Jᵀ Sν).submatrix Sum.inr Sum.inr = Sν := by ext i j; rfl
  rw [hmap]
  have h := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) hΓ (Sum.inr : Fin n → Fin n ⊕ Fin n)
  rwa [h0, hsub] at h

/-- First coordinate of a jointly centered Gaussian pair has zero mean. -/
lemma integral_X_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) :
    ∫ ω, X ω ∂P = 0 := by
  have h1 := integral_map (μ := P) hX.aemeasurable (aestronglyMeasurable_id (μ := P.map X))
  rw [map_fst_of_isJointCenteredGaussian hX hY hG hΓ, integral_id_multivariateGaussian'] at h1
  exact h1.symm

/-- Second coordinate of a jointly centered Gaussian pair has zero mean. -/
lemma integral_Y_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) :
    ∫ ω, Y ω ∂P = 0 := by
  have h1 := integral_map (μ := P) hY.aemeasurable (aestronglyMeasurable_id (μ := P.map Y))
  rw [map_snd_of_isJointCenteredGaussian hX hY hG hΓ, integral_id_multivariateGaussian'] at h1
  exact h1.symm

private lemma memLp_X_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) :
    MemLp X 2 P := by
  have hid : MemLp (id : E n → E n) 2 (P.map X) := by
    rw [map_fst_of_isJointCenteredGaussian hX hY hG hΓ]
    exact IsGaussian.memLp_two_id
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp hid

private lemma memLp_Y_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) :
    MemLp Y 2 P := by
  have hid : MemLp (id : E n → E n) 2 (P.map Y) := by
    rw [map_snd_of_isJointCenteredGaussian hX hY hG hΓ]
    exact IsGaussian.memLp_two_id
  exact (memLp_map_measure_iff aestronglyMeasurable_id hY.aemeasurable).mp hid

/-- Every coordinate projection has zero expectation under a centered multivariate Gaussian. -/
lemma integral_eval_multivariateGaussian_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (c : ι) :
    ∫ v, v c ∂multivariateGaussian 0 S = 0 := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) c).integral_comp_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian 0 S))
  rw [integral_id_multivariateGaussian', map_zero] at h1
  exact h1

private lemma integral_eval_mul_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b : ι) :
    ∫ v, v a * v b ∂multivariateGaussian 0 S = S a b := by
  have hcov := covariance_eval_multivariateGaussian (μ := 0) hS a b
  rw [covariance] at hcov
  simpa [integral_eval_multivariateGaussian_zero S a,
    integral_eval_multivariateGaussian_zero S b] using hcov

/-- Coordinate second moments and cross-covariances of a jointly centered Gaussian pair. -/
lemma integral_coord_mul_of_isJointCenteredGaussian {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {P : Measure Ω} {X Y : Ω → E n} {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) (i j : Fin n) :
    (∫ ω, X ω i * X ω j ∂P = Sμ i j) ∧
      (∫ ω, Y ω i * Y ω j ∂P = Sν i j) ∧
      (∫ ω, X ω i * Y ω j ∂P = J i j) := by
  have hXY : Measurable fun ω => prodEquivSum n (X ω, Y ω) :=
    (prodEquivSum n).continuous.measurable.comp (hX.prodMk hY)
  have heval : ∀ a b : Fin n ⊕ Fin n,
      ∫ ω, prodEquivSum n (X ω, Y ω) a * prodEquivSum n (X ω, Y ω) b ∂P =
        Matrix.fromBlocks Sμ J Jᵀ Sν a b := fun a b => by
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) => v a * v b :=
      (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) b).continuous
    have hmap := integral_map (μ := P) hXY.aemeasurable hcont.aestronglyMeasurable
    rw [(isJointCenteredGaussian_iff ..).mp hG,
      integral_eval_mul_multivariateGaussian hΓ a b] at hmap
    exact hmap.symm
  exact ⟨by simpa using heval (Sum.inl i) (Sum.inl j),
    by simpa using heval (Sum.inr i) (Sum.inr j),
    by simpa using heval (Sum.inl i) (Sum.inr j)⟩

/-- Product of two centered multivariate Gaussians maps under `prodEquivSum` to the block-diagonal
centered multivariate Gaussian. -/
lemma map_prodEquivSum_prod_multivariateGaussian {n : ℕ}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map (prodEquivSum n) =
      multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂) := by
  have hΓ : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := posSemidef_fromBlocks_diag hS₁ hS₂
  apply Measure.ext_of_charFun
  funext t
  let t₁ : E n := ((prodEquivSum n).symm t).1
  let t₂ : E n := ((prodEquivSum n).symm t).2
  have hinner : ∀ z : E n × E n,
      ⟪prodEquivSum n z, t⟫_ℝ = ⟪z.1, t₁⟫_ℝ + ⟪z.2, t₂⟫_ℝ := fun z => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Fintype.sum_sum_type, prodEquivSum_apply_inl, prodEquivSum_apply_inr, t₁, t₂,
      prodEquivSum_symm_apply_fst, prodEquivSum_symm_apply_snd]
  have hcont_cf : Continuous fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      Complex.exp (↑⟪v, t⟫_ℝ * Complex.I) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul continuous_const)
  have hlhs :
      charFun (((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map
        (prodEquivSum n)) t =
      charFun (multivariateGaussian 0 S₁) t₁ * charFun (multivariateGaussian 0 S₂) t₂ := by
    rw [charFun_apply, integral_map (prodEquivSum n).continuous.measurable.aemeasurable
      hcont_cf.aestronglyMeasurable]
    have hmul : (fun z : E n × E n => Complex.exp (↑⟪prodEquivSum n z, t⟫_ℝ * Complex.I)) =
        fun z => Complex.exp (↑⟪z.1, t₁⟫_ℝ * Complex.I) *
          Complex.exp (↑⟪z.2, t₂⟫_ℝ * Complex.I) := by
      funext z
      rw [hinner z, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hmul, integral_prod_mul (f := fun x : E n => Complex.exp (↑⟪x, t₁⟫_ℝ * Complex.I))
      (g := fun y : E n => Complex.exp (↑⟪y, t₂⟫_ℝ * Complex.I)),
      ← charFun_apply, ← charFun_apply]
  rw [hlhs, charFun_multivariateGaussian hS₁, charFun_multivariateGaussian hS₂,
    charFun_multivariateGaussian hΓ]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ t.ofLp =
      t₁.ofLp ⬝ᵥ S₁ *ᵥ t₁.ofLp + t₂.ofLp ⬝ᵥ S₂ *ᵥ t₂.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, t₁, t₂]
    rfl
  rw [hquad]
  push_cast
  ring

private lemma indepFun_of_isJointCenteredGaussian_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → E n}
    {S₁ S₂ : Matrix (Fin n) (Fin n) ℝ} (hX : Measurable X) (hZ : Measurable Z)
    (hG : IsJointCenteredGaussian P X Z S₁ S₂ 0)
    (hΓ : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef) :
    IndepFun X Z P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable]
  have hΓ' : (Matrix.fromBlocks S₁ 0 (0 : Matrix (Fin n) (Fin n) ℝ)ᵀ S₂).PosSemidef := by
    simpa using hΓ
  have hS₁ : S₁.PosSemidef := posSemidef_fromBlocks_topLeft hΓ'
  have hS₂ : S₂.PosSemidef := posSemidef_fromBlocks_bottomRight hΓ'
  have hlawX := map_fst_of_isJointCenteredGaussian hX hZ hG hΓ'
  have hlawZ := map_snd_of_isJointCenteredGaussian hX hZ hG hΓ'
  have hmap_eq : (P.map fun ω => (X ω, Z ω)).map (prodEquivSum n) =
      ((P.map X).prod (P.map Z)).map (prodEquivSum n) := by
    rw [Measure.map_map (prodEquivSum n).continuous.measurable (hX.prodMk hZ), hlawX, hlawZ,
      map_prodEquivSum_prod_multivariateGaussian hS₁ hS₂]
    simpa [Function.comp_def] using (isJointCenteredGaussian_iff P X Z S₁ S₂ 0).mp hG
  have hinv := congrArg (fun μ => μ.map (prodEquivSum n).symm) hmap_eq
  rw [Measure.map_map (prodEquivSum n).symm.continuous.measurable
      (prodEquivSum n).continuous.measurable,
    Measure.map_map (prodEquivSum n).symm.continuous.measurable
      (prodEquivSum n).continuous.measurable] at hinv
  have hid : ((prodEquivSum n).symm : _ → E n × E n) ∘ (prodEquivSum n) = id := by
    funext z; simp
  simpa [hid] using hinv

/-- Symmetry and invertibility identities for a real positive definite matrix. -/
lemma symm_inv_of_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    Sᵀ = S ∧ (S⁻¹)ᵀ = S⁻¹ ∧ S * S⁻¹ = 1 ∧ S⁻¹ * S = 1 := by
  have hST : Sᵀ = S := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS.isHermitian
  have hdet : IsUnit S.det := IsUnit.mk0 _ hS.det_pos.ne'
  refine ⟨hST, ?_, Matrix.mul_nonsing_inv S hdet, Matrix.nonsing_inv_mul S hdet⟩
  rw [Matrix.transpose_nonsing_inv, hST]

/-- Action of a block matrix on `prodEquivSum n (x, y)` via `Matrix.toEuclideanLin`. -/
lemma fromBlocks_toEuclideanLin_prodEquivSum {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) ℝ) (x y : E n) :
    (Matrix.fromBlocks A B C D).toEuclideanLin (prodEquivSum n (x, y)) =
      prodEquivSum n (A.toEuclideanLin x + B.toEuclideanLin y,
        C.toEuclideanLin x + D.toEuclideanLin y) := by
  ext k
  cases k with
  | inl i =>
    simp [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  | inr i =>
    simp [toEuclideanLin_apply_coord, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Conditional expectation of `Y` given `X` for a jointly centered Gaussian pair `(X, Y)` with
positive definite marginal covariance `Sμ`. -/
theorem gaussian_condExp_Y_given_X {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E n}
    {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) (hμ : Sμ.PosDef) :
    P[Y | sigmaGen X] =ᵐ[P] fun ω => (Jᵀ * Sμ⁻¹).toEuclideanLin (X ω) := by
  obtain ⟨_, hSμinvT, hSμ_mul, hSμ_inv_mul⟩ := symm_inv_of_posDef hμ
  let A : Matrix (Fin n) (Fin n) ℝ := Jᵀ * Sμ⁻¹
  let Z : Ω → E n := fun ω => Y ω - A.toEuclideanLin (X ω)
  let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 1 0 (-A) 1
  have hAX_meas : Measurable (fun ω => A.toEuclideanLin (X ω)) :=
    A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hX
  have hZ_meas : Measurable Z := hY.sub hAX_meas
  have hXY_meas : Measurable fun ω => prodEquivSum n (X ω, Y ω) :=
    (prodEquivSum n).continuous.measurable.comp (hX.prodMk hY)
  have hL_meas : Measurable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      L.toEuclideanLin v + 0) :=
    L.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  have hL_apply : (fun ω => prodEquivSum n (X ω, Z ω)) =
      (fun v => L.toEuclideanLin v + 0) ∘ (fun ω => prodEquivSum n (X ω, Y ω)) := by
    funext ω
    simp only [Function.comp_apply, add_zero, L]
    rw [fromBlocks_toEuclideanLin_prodEquivSum]
    congr 1; ext i
    · simp
    · simp [Z, sub_eq_neg_add]
  have hAT : Aᵀ = Sμ⁻¹ * J := by simp [A, Matrix.transpose_mul, hSμinvT]
  have hblock : L * Matrix.fromBlocks Sμ J Jᵀ Sν * Lᵀ =
      Matrix.fromBlocks Sμ 0 0 (Sν - Jᵀ * Sμ⁻¹ * J) := by
    simp only [L, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg, hAT]
    congr 1
    · simp only [← Matrix.mul_assoc, hSμ_mul, Matrix.one_mul, neg_add_cancel]
    · simp only [A, Matrix.mul_assoc, hSμ_inv_mul, Matrix.mul_one, neg_add_cancel]
    · simp only [A, Matrix.mul_assoc, hSμ_inv_mul, Matrix.mul_one, neg_add_cancel,
        Matrix.zero_mul, sub_eq_add_neg]
      abel
  have hΓZ : (Matrix.fromBlocks Sμ 0 0 (Sν - Jᵀ * Sμ⁻¹ * J)).PosSemidef := by
    rw [← hblock]
    have hLT : Lᴴ = Lᵀ := Matrix.conjTranspose_eq_transpose_of_trivial L
    rw [← hLT]
    exact hΓ.mul_mul_conjTranspose_same L
  have hGZ : IsJointCenteredGaussian P X Z Sμ (Sν - Jᵀ * Sμ⁻¹ * J) 0 := by
    rw [isJointCenteredGaussian_iff, hL_apply, ← Measure.map_map hL_meas hXY_meas,
      (isJointCenteredGaussian_iff ..).mp hG,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hΓ L 0]
    simp [hblock]
  have hindep := indepFun_of_isJointCenteredGaussian_zero hX hZ_meas hGZ hΓZ
  have hΓZ' : (Matrix.fromBlocks Sμ 0 (0 : Matrix (Fin n) (Fin n) ℝ)ᵀ
      (Sν - Jᵀ * Sμ⁻¹ * J)).PosSemidef := by simpa using hΓZ
  have hZ_mean := integral_Y_of_isJointCenteredGaussian hX hZ_meas hGZ hΓZ'
  have hZ_sm : StronglyMeasurable[sigmaGen Z] Z :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hcondZ : P[Z | sigmaGen X] =ᵐ[P] 0 := by
    filter_upwards [condExp_indep_eq hZ_meas.comap_le hX.comap_le hZ_sm hindep.symm] with ω hω
    simp [hω, hZ_mean]
  have hX_int : Integrable X P :=
    (memLp_X_of_isJointCenteredGaussian hX hY hG hΓ).integrable one_le_two
  have hAX_int : Integrable (fun ω => A.toEuclideanLin (X ω)) P :=
    A.toEuclideanLin.toContinuousLinearMap.integrable_comp hX_int
  have hZ_int : Integrable Z P :=
    (memLp_Y_of_isJointCenteredGaussian hX hZ_meas hGZ hΓZ').integrable one_le_two
  have hY_eq : Y = Z + fun ω => A.toEuclideanLin (X ω) := by funext ω; simp [Z]
  have hAX_sm : StronglyMeasurable[sigmaGen X] (fun ω => A.toEuclideanLin (X ω)) :=
    (A.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hadd := condExp_add hZ_int hAX_int (sigmaGen X)
  have hAX_cond : P[fun ω => A.toEuclideanLin (X ω) | sigmaGen X] =
      fun ω => A.toEuclideanLin (X ω) :=
    condExp_of_stronglyMeasurable hX.comap_le hAX_sm hAX_int
  rw [hY_eq]
  filter_upwards [hadd, hcondZ] with ω h1 h2
  simp only [h1, Pi.add_apply, h2, Pi.zero_apply, zero_add, hAX_cond]; rfl

/-- Conditional expectation of `X` given `Y` for a jointly centered Gaussian pair `(X, Y)` with
positive definite marginal covariance `Sν`. -/
theorem gaussian_condExp_X_given_Y {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → E n}
    {Sμ Sν J : Matrix (Fin n) (Fin n) ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hG : IsJointCenteredGaussian P X Y Sμ Sν J)
    (hΓ : (Matrix.fromBlocks Sμ J Jᵀ Sν).PosSemidef) (hν : Sν.PosDef) :
    P[X | sigmaGen Y] =ᵐ[P] fun ω => (J * Sν⁻¹).toEuclideanLin (Y ω) := by
  let S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 1 0
  have hXY_meas : Measurable fun ω => prodEquivSum n (X ω, Y ω) :=
    (prodEquivSum n).continuous.measurable.comp (hX.prodMk hY)
  have hS_meas : Measurable (fun v : EuclideanSpace ℝ (Fin n ⊕ Fin n) =>
      S.toEuclideanLin v + 0) :=
    S.toEuclideanLin.toContinuousLinearMap.continuous.measurable.add measurable_const
  have hS_apply : (fun ω => prodEquivSum n (Y ω, X ω)) =
      (fun v => S.toEuclideanLin v + 0) ∘ (fun ω => prodEquivSum n (X ω, Y ω)) := by
    funext ω
    simp only [Function.comp_apply, add_zero, S]
    rw [fromBlocks_toEuclideanLin_prodEquivSum]
    simp
  have hblock : S * Matrix.fromBlocks Sμ J Jᵀ Sν * Sᵀ = Matrix.fromBlocks Sν Jᵀ J Sμ := by
    simp [S, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  have hΓ' : (Matrix.fromBlocks Sν Jᵀ (Jᵀ)ᵀ Sμ).PosSemidef := by
    rw [Matrix.transpose_transpose, ← hblock]
    have hST : Sᴴ = Sᵀ := Matrix.conjTranspose_eq_transpose_of_trivial S
    rw [← hST]
    exact hΓ.mul_mul_conjTranspose_same S
  have hG' : IsJointCenteredGaussian P Y X Sν Sμ Jᵀ := by
    rw [isJointCenteredGaussian_iff, hS_apply, ← Measure.map_map hS_meas hXY_meas,
      (isJointCenteredGaussian_iff ..).mp hG,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hΓ S 0]
    simp [hblock]
  simpa [Matrix.transpose_transpose] using gaussian_condExp_Y_given_X hY hX hG' hΓ' hν

end Papers.arxiv_2410_08060
