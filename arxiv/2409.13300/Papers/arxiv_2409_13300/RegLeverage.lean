module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Zhong, Per Johansson, Junni L. Zhang,
   "A Two-stage Inference Procedure for Sample Local Average Treatment Effects in Randomized
   Experiments", arXiv:2409.13300 (v1), https://arxiv.org/abs/2409.13300. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_13300.Defs

import Papers.arxiv_2409_13300.Lemmas
import Papers.arxiv_2409_13300.RegAsymptotics
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Interaction-Design Leverage Decay and HCm-vs-Within-Arm Variance Equivalence

Formalizes the finite-sample matrix algebra and asymptotic leverage/EHW-HC2-HC3 equivalence used
in the proofs of Proposition 1 and Theorem 8 of Zhong, Johansson, and Zhang (`arXiv:2409.13300v1`):
* Exact normal-equation inversion on `armDesign Z x z`, yielding closed-form expressions for
  `olsLeverage (interactionDesign Z x) i` and the squared treatment projection entry
  `((interactionDesign Z x) i ⬝ᵥ ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
    Pi.single (Sum.inl 1) 1)) ^ 2`,
  valid for all covariate dimensions `K : ℕ` (including `K = 0`) without block inversion.
* Deterministic bound comparing `regVarEst 0 Z x q` (EHW) against the arm-wise adjusted variance
  `armOutcomeVar Z (armSlopeAdjusted Z x q true) true / n₁ + ... / n₀`.
* Asymptotic decay `max_i olsLeverage →_p 0` and `n * (regVarEst m - V_D) →_p 0` for all `m : ℕ`
  (covering EHW, HC2, and HC3) under `creSubsetMeasure` whenever `S_{D(z)}^2 = O_p(1)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2409_13300

/-! ### 1. Normal-Equation Inversion, Exact Leverages, and EHW Discrepancy -/

section ExactAlgebraAndDiscrepancy

private lemma armCovariateCov_eq_armCovX_regl {ι : Type*} [Fintype ι] {K : ℕ}
    (Z : ι → Bool) (x : ι → EuclideanSpace ℝ (Fin K)) (z : Bool) :
    armCovariateCov Z x z = armCovX Z x z := by
  ext a b; rw [armCovariateCov_apply, armCovX_apply, armCov_def, olsArmSet_def, ← armSet_def]
  simp_rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]

private lemma sum_armIdx_eq_regl {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (Z : ι → Bool) (z : Bool) (f : ι → α) :
    (∑ j : ArmIdx Z z, f j.1) = ∑ i ∈ olsArmSet Z z, f i :=
  (Finset.sum_subtype (olsArmSet Z z) (mem_olsArmSet Z z) f).symm

private lemma sum_univ_arms_regl {ι α : Type*} [Fintype ι] [AddCommMonoid α]
    (Z : ι → Bool) (f : ι → α) :
    (∑ i : ι, f i) = (∑ j : ArmIdx Z true, f j.1) + (∑ j : ArmIdx Z false, f j.1) := by
  rw [sum_armIdx_eq_regl Z true, sum_armIdx_eq_regl Z false]
  have h := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun i : ι ↦ Z i = true) f).symm
  simpa only [olsArmSet_def, Bool.not_eq_true] using h

/-- Direct normal-equation inversion on `armDesign Z x z` valid for all `K : ℕ`. -/
theorem gramMatrix_armDesign_inv_mulVec {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)} {z : Bool}
    (hcard2 : 2 ≤ (olsArmSet Z z).card) (hcov : IsUnit (armCovX Z x z).det)
    (d₀ : ℝ) (d₁ : Fin K → ℝ) :
    let nz : ℝ := ((olsArmSet Z z).card : ℝ)
    let xbar : Fin K → ℝ := armMeanX Z x z
    let b : Fin K → ℝ := (nz - 1)⁻¹ • ((armCovX Z x z)⁻¹ *ᵥ (d₁ - d₀ • xbar))
    let a : ℝ := d₀ * nz⁻¹ - b ⬝ᵥ xbar
    (gramMatrix (armDesign Z x z))⁻¹ *ᵥ Sum.elim (fun _ ↦ d₀) d₁ = Sum.elim (fun _ ↦ a) b := by
  intro nz xbar b a
  have hcov' : IsUnit (armCovariateCov Z x z).det :=
    (armCovariateCov_eq_armCovX_regl Z x z).symm ▸ hcov
  have hz : IsUnit (gramMatrix (armDesign Z x z)).det :=
    isUnit_det_gramMatrix_armDesign_of_cov hcard2 hcov'
  have hnz_pos : (0 : ℝ) < nz := by
    have : (2 : ℝ) ≤ nz := by dsimp only [nz]; exact_mod_cast hcard2
    linarith
  have hm1_pos : (0 : ℝ) < nz - 1 := by
    have : (2 : ℝ) ≤ nz := by dsimp only [nz]; exact_mod_cast hcard2
    linarith
  have hxbar_sum : ∀ k : Fin K, (∑ i ∈ olsArmSet Z z, x i k) = nz * xbar k := fun k ↦ by
    dsimp only [xbar, nz]
    rw [armMeanX_apply, olsArmMean_apply, mul_div_cancel₀ _ hnz_pos.ne']
  have hdev_sum : ∀ k : Fin K, (∑ i ∈ olsArmSet Z z, (x i k - xbar k)) = 0 := fun k ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hxbar_sum k, sub_self]
  have hrow : ∀ i : ι, (a + ∑ k : Fin K, x i k * b k) =
      d₀ * nz⁻¹ + ∑ k : Fin K, (x i k - xbar k) * b k := fun i ↦ by
    dsimp only [a, dotProduct]
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hcomm : (∑ k : Fin K, xbar k * b k) = ∑ k : Fin K, b k * xbar k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hmul : gramMatrix (armDesign Z x z) *ᵥ Sum.elim (fun _ ↦ a) b =
      Sum.elim (fun _ ↦ d₀) d₁ := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec]
    have harm_vec : ∀ j : ArmIdx Z z,
        (armDesign Z x z *ᵥ Sum.elim (fun _ ↦ a) b) j =
          d₀ * nz⁻¹ + ∑ k : Fin K, (x j.1 k - xbar k) * b k := fun j ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
        Finset.sum_singleton, armDesign_apply_inl, armDesign_apply_inr, one_mul,
        Sum.elim_inl, Sum.elim_inr]
      exact hrow j.1
    ext c
    rcases c with u | l
    · cases u
      calc ((armDesign Z x z)ᵀ *ᵥ (armDesign Z x z *ᵥ Sum.elim (fun _ ↦ a) b)) (Sum.inl ())
          = ∑ j : ArmIdx Z z, armDesign Z x z j (Sum.inl ()) *
              (armDesign Z x z *ᵥ Sum.elim (fun _ ↦ a) b) j := rfl
        _ = ∑ j : ArmIdx Z z, (d₀ * nz⁻¹ + ∑ k : Fin K, (x j.1 k - xbar k) * b k) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [armDesign_apply_inl, one_mul, harm_vec j]
        _ = ∑ i ∈ olsArmSet Z z, (d₀ * nz⁻¹ + ∑ k : Fin K, (x i k - xbar k) * b k) :=
            sum_armIdx_eq_regl Z z (fun i ↦ d₀ * nz⁻¹ + ∑ k : Fin K, (x i k - xbar k) * b k)
        _ = d₀ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
            change nz * (d₀ * nz⁻¹) +
              (∑ i ∈ olsArmSet Z z, ∑ k : Fin K, (x i k - xbar k) * b k) = d₀
            have hs0 : (∑ i ∈ olsArmSet Z z, ∑ k : Fin K, (x i k - xbar k) * b k) = 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_eq_zero fun k _ ↦ by rw [← Finset.sum_mul, hdev_sum k, zero_mul]
            rw [hs0, add_zero, ← mul_assoc, mul_comm nz d₀, mul_assoc, mul_inv_cancel₀ hnz_pos.ne',
              mul_one]
    · calc ((armDesign Z x z)ᵀ *ᵥ (armDesign Z x z *ᵥ Sum.elim (fun _ ↦ a) b)) (Sum.inr l)
          = ∑ j : ArmIdx Z z, armDesign Z x z j (Sum.inr l) *
              (armDesign Z x z *ᵥ Sum.elim (fun _ ↦ a) b) j := rfl
        _ = ∑ j : ArmIdx Z z, x j.1 l *
              (d₀ * nz⁻¹ + ∑ k : Fin K, (x j.1 k - xbar k) * b k) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [armDesign_apply_inr, harm_vec j]
        _ = ∑ i ∈ olsArmSet Z z, x i l *
              (d₀ * nz⁻¹ + ∑ k : Fin K, (x i k - xbar k) * b k) :=
            sum_armIdx_eq_regl Z z
              (fun i ↦ x i l * (d₀ * nz⁻¹ + ∑ k : Fin K, (x i k - xbar k) * b k))
        _ = d₁ l := by
            have hsplit : (∑ i ∈ olsArmSet Z z,
                x i l * (d₀ * nz⁻¹ + ∑ k : Fin K, (x i k - xbar k) * b k)) =
              d₀ * nz⁻¹ * (∑ i ∈ olsArmSet Z z, x i l) +
                ∑ k : Fin K, (∑ i ∈ olsArmSet Z z, x i l * (x i k - xbar k)) * b k := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              · rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
            have hterm1 : d₀ * nz⁻¹ * (∑ i ∈ olsArmSet Z z, x i l) = d₀ * xbar l := by
              rw [hxbar_sum l]; field_simp [hnz_pos.ne']
            have hterm2 : ∀ k : Fin K,
                (∑ i ∈ olsArmSet Z z, x i l * (x i k - xbar k)) = (nz - 1) * armCovX Z x z l k :=
              fun k ↦ by
              have hzero : (∑ i ∈ olsArmSet Z z, xbar l * (x i k - xbar k)) = 0 := by
                rw [← Finset.mul_sum, hdev_sum k, mul_zero]
              have hdiff : (∑ i ∈ olsArmSet Z z, x i l * (x i k - xbar k)) =
                  ∑ i ∈ olsArmSet Z z, (x i l - xbar l) * (x i k - xbar k) := by
                rw [← sub_zero (∑ i ∈ olsArmSet Z z, x i l * (x i k - xbar k)), ← hzero,
                  ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
              have hxbar_eq : ∀ l' : Fin K, armMean Z (fun i ↦ x i l') z = xbar l' := fun l' ↦ by
                dsimp only [xbar]
                rw [armMeanX_apply, olsArmMean_apply, olsArmSet_def, ← armSet_def, ← armMean_def]
              rw [hdiff, armCovX_apply, armCov_def, hxbar_eq l, hxbar_eq k]
              dsimp only [nz] at hm1_pos ⊢
              rw [olsArmSet_def, ← armSet_def] at hm1_pos ⊢
              rw [mul_div_cancel₀ _ hm1_pos.ne']
            have hAb : (∑ k : Fin K, ((nz - 1) * armCovX Z x z l k) * b k) = d₁ l - d₀ * xbar l :=
              by
              have h1 : (∑ k : Fin K, ((nz - 1) * armCovX Z x z l k) * b k) =
                  (nz - 1) * ((armCovX Z x z *ᵥ b) l) := by
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ by ring
              rw [h1]
              dsimp only [b]
              rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hcov,
                Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
                mul_inv_cancel₀ hm1_pos.ne', one_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            rw [hsplit, hterm1]
            simp_rw [hterm2]
            rw [hAb, add_sub_cancel]
  rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hz, Matrix.one_mulVec]

private lemma isUnit_det_gramMatrix_interactionDesign_of_armCovX {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)}
    (hcard : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card)
    (hcov : ∀ z : Bool, IsUnit (armCovX Z x z).det) :
    IsUnit (gramMatrix (interactionDesign Z x)).det := by
  rw [isUnit_det_gramMatrix_interactionDesign_iff]
  exact ⟨isUnit_det_gramMatrix_armDesign_of_cov (hcard true)
      ((armCovariateCov_eq_armCovX_regl Z x true).symm ▸ hcov true),
    isUnit_det_gramMatrix_armDesign_of_cov (hcard false)
      ((armCovariateCov_eq_armCovX_regl Z x false).symm ▸ hcov false)⟩

/-- Closed-form leverage score `olsLeverage (interactionDesign Z x) i` valid for all `K : ℕ`. -/
theorem olsLeverage_interactionDesign_exact {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)}
    (hcard : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card)
    (hcov : ∀ z : Bool, IsUnit (armCovX Z x z).det) (i : ι) :
    let nz : ℝ := ((olsArmSet Z (Z i)).card : ℝ)
    let dx : Fin K → ℝ := (fun k ↦ x i k) - armMeanX Z x (Z i)
    olsLeverage (interactionDesign Z x) i =
      nz⁻¹ + (nz - 1)⁻¹ * (dx ⬝ᵥ ((armCovX Z x (Z i))⁻¹ *ᵥ dx)) := by
  intro nz dx
  have hX := isUnit_det_gramMatrix_interactionDesign_of_armCovX hcard hcov
  rw [olsLeverage_interactionDesign_eq hX i, olsLeverage_eq_quadForm]
  have hrow : armDesign Z x (Z i) ⟨i, rfl⟩ = Sum.elim (fun _ ↦ (1 : ℝ)) (fun k ↦ x i k) := by
    ext (u | k) <;> simp
  rw [hrow, gramMatrix_armDesign_inv_mulVec (hcard (Z i)) (hcov (Z i)) 1 (fun k ↦ x i k)]
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
    Sum.elim_inl, Sum.elim_inr, one_mul, one_smul]
  set b := (nz - 1)⁻¹ • ((armCovX Z x (Z i))⁻¹ *ᵥ ((fun k ↦ x i k) - armMeanX Z x (Z i)))
  have hcomm : (∑ k : Fin K, x i k * b k) - ∑ k : Fin K, b k * armMeanX Z x (Z i) k = dx ⬝ᵥ b := by
    simp only [dotProduct, dx, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hquad : dx ⬝ᵥ b = (nz - 1)⁻¹ * (dx ⬝ᵥ ((armCovX Z x (Z i))⁻¹ *ᵥ dx)) := by
    dsimp only [b, dx]; rw [dotProduct_smul, smul_eq_mul]
  rw [show ((olsArmSet Z (Z i)).card : ℝ)⁻¹ - ∑ k : Fin K, b k * armMeanX Z x (Z i) k +
      ∑ k : Fin K, x i k * b k =
      ((olsArmSet Z (Z i)).card : ℝ)⁻¹ +
        ((∑ k : Fin K, x i k * b k) - ∑ k : Fin K, b k * armMeanX Z x (Z i) k) by ring,
    hcomm, hquad]
  rfl

private def interOfArms {K : ℕ} (θ₁ θ₀ : Unit ⊕ Fin K → ℝ) : Fin 2 ⊕ (Fin K ⊕ Fin K) → ℝ :=
  Sum.elim (![θ₀ (Sum.inl ()), θ₁ (Sum.inl ()) - θ₀ (Sum.inl ())])
    (Sum.elim (fun k ↦ θ₀ (Sum.inr k)) (fun k ↦ θ₁ (Sum.inr k) - θ₀ (Sum.inr k)))

private lemma interDesign_mulVec_ofArms {ι : Type*} {K : ℕ} (Z : ι → Bool)
    (x : ι → EuclideanSpace ℝ (Fin K)) (θ₁ θ₀ : Unit ⊕ Fin K → ℝ) (i : ι) :
    (interactionDesign Z x *ᵥ interOfArms θ₁ θ₀) i =
      (armDesign Z x (Z i) *ᵥ (if Z i then θ₁ else θ₀)) ⟨i, rfl⟩ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    Fintype.univ_punit, Finset.sum_singleton, interactionDesign_apply_inl_zero,
    interactionDesign_apply_inl_one, interactionDesign_apply_inr_inl,
    interactionDesign_apply_inr_inr, interOfArms, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, armDesign_apply_inl, armDesign_apply_inr]
  cases Z i <;> simp only [↓reduceIte, Bool.false_eq_true, zero_mul, add_zero, one_mul,
    Finset.sum_const_zero]
  · rw [← Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Exact closed form for the squared `(Sum.inl 1)` treatment-projection weight
`((interactionDesign Z x) i ⬝ᵥ ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
  Pi.single (Sum.inl 1) 1)) ^ 2`. -/
theorem interactionDesign_proj_treatment_sq_exact {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)}
    (hcard : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card)
    (hcov : ∀ z : Bool, IsUnit (armCovX Z x z).det) (i : ι) :
    let nz : ℝ := ((olsArmSet Z (Z i)).card : ℝ)
    let w : ℝ := ((fun k ↦ x i k) - armMeanX Z x (Z i)) ⬝ᵥ
      ((armCovX Z x (Z i))⁻¹ *ᵥ armMeanX Z x (Z i))
    ((interactionDesign Z x) i ⬝ᵥ
      ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ))) ^ 2 =
      (nz⁻¹ - (nz - 1)⁻¹ * w) ^ 2 := by
  intro nz w
  have hX := isUnit_det_gramMatrix_interactionDesign_of_armCovX hcard hcov
  have hz_unit : ∀ z : Bool, IsUnit (gramMatrix (armDesign Z x z)).det := fun z ↦
    isUnit_det_gramMatrix_armDesign_of_cov (hcard z)
      ((armCovariateCov_eq_armCovX_regl Z x z).symm ▸ hcov z)
  let θ₁ : Unit ⊕ Fin K → ℝ := (gramMatrix (armDesign Z x true))⁻¹ *ᵥ Sum.elim (fun _ ↦ 1) 0
  let θ₀ : Unit ⊕ Fin K → ℝ := (gramMatrix (armDesign Z x false))⁻¹ *ᵥ Sum.elim (fun _ ↦ -1) 0
  have hnorm₁ : (armDesign Z x true)ᵀ *ᵥ (armDesign Z x true *ᵥ θ₁) = Sum.elim (fun _ ↦ 1) 0 := by
    rw [Matrix.mulVec_mulVec, ← gramMatrix_def]
    dsimp only [θ₁]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hz_unit true), Matrix.one_mulVec]
  have hnorm₀ : (armDesign Z x false)ᵀ *ᵥ (armDesign Z x false *ᵥ θ₀) =
      Sum.elim (fun _ ↦ -1) 0 := by
    rw [Matrix.mulVec_mulVec, ← gramMatrix_def]
    dsimp only [θ₀]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hz_unit false), Matrix.one_mulVec]
  let u : ι → ℝ := interactionDesign Z x *ᵥ interOfArms θ₁ θ₀
  have hu_true : ∀ j : ArmIdx Z true, u j.1 = (armDesign Z x true *ᵥ θ₁) j := fun j ↦ by
    dsimp only [u]; rw [interDesign_mulVec_ofArms]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, armDesign_apply_inl, armDesign_apply_inr, j.2, ↓reduceIte]
  have hu_false : ∀ j : ArmIdx Z false, u j.1 = (armDesign Z x false *ᵥ θ₀) j := fun j ↦ by
    dsimp only [u]; rw [interDesign_mulVec_ofArms]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, armDesign_apply_inl, armDesign_apply_inr, j.2, Bool.false_eq_true,
      ↓reduceIte]
  have hsum_t1 : (∑ j : ArmIdx Z true, u j.1) = 1 := by
    have h := congrFun hnorm₁ (Sum.inl ())
    calc (∑ j : ArmIdx Z true, u j.1)
        = ∑ j : ArmIdx Z true, armDesign Z x true j (Sum.inl ()) *
            (armDesign Z x true *ᵥ θ₁) j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [armDesign_apply_inl, one_mul, hu_true j]
      _ = ((armDesign Z x true)ᵀ *ᵥ (armDesign Z x true *ᵥ θ₁)) (Sum.inl ()) := rfl
      _ = 1 := h
  have hsum_f1 : (∑ j : ArmIdx Z false, u j.1) = -1 := by
    have h := congrFun hnorm₀ (Sum.inl ())
    calc (∑ j : ArmIdx Z false, u j.1)
        = ∑ j : ArmIdx Z false, armDesign Z x false j (Sum.inl ()) *
            (armDesign Z x false *ᵥ θ₀) j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [armDesign_apply_inl, one_mul, hu_false j]
      _ = ((armDesign Z x false)ᵀ *ᵥ (armDesign Z x false *ᵥ θ₀)) (Sum.inl ()) := rfl
      _ = -1 := h
  have hsum_tx : ∀ k : Fin K, (∑ j : ArmIdx Z true, x j.1 k * u j.1) = 0 := fun k ↦ by
    have h := congrFun hnorm₁ (Sum.inr k)
    calc (∑ j : ArmIdx Z true, x j.1 k * u j.1)
        = ∑ j : ArmIdx Z true, armDesign Z x true j (Sum.inr k) *
            (armDesign Z x true *ᵥ θ₁) j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [armDesign_apply_inr, hu_true j]
      _ = ((armDesign Z x true)ᵀ *ᵥ (armDesign Z x true *ᵥ θ₁)) (Sum.inr k) := rfl
      _ = 0 := h
  have hsum_fx : ∀ k : Fin K, (∑ j : ArmIdx Z false, x j.1 k * u j.1) = 0 := fun k ↦ by
    have h := congrFun hnorm₀ (Sum.inr k)
    calc (∑ j : ArmIdx Z false, x j.1 k * u j.1)
        = ∑ j : ArmIdx Z false, armDesign Z x false j (Sum.inr k) *
            (armDesign Z x false *ᵥ θ₀) j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [armDesign_apply_inr, hu_false j]
      _ = ((armDesign Z x false)ᵀ *ᵥ (armDesign Z x false *ᵥ θ₀)) (Sum.inr k) := rfl
      _ = 0 := h
  have hgram_eq : gramMatrix (interactionDesign Z x) *ᵥ interOfArms θ₁ θ₀ =
      Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec]
    change (interactionDesign Z x)ᵀ *ᵥ u = _
    ext c
    rcases c with (j | (k | k))
    · fin_cases j
      · change ((interactionDesign Z x)ᵀ *ᵥ u) (Sum.inl 0) = _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          interactionDesign_apply_inl_zero, one_mul, Pi.single_apply]
        rw [sum_univ_arms_regl Z u, hsum_t1, hsum_f1]; simp
      · change ((interactionDesign Z x)ᵀ *ᵥ u) (Sum.inl 1) = _
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          interactionDesign_apply_inl_one, Pi.single_apply]
        rw [sum_univ_arms_regl Z (fun r ↦ (if Z r then (1 : ℝ) else 0) * u r)]
        have h1 : (∑ r : ArmIdx Z true, (if Z r.1 then (1 : ℝ) else 0) * u r.1) = 1 := by
          calc (∑ r : ArmIdx Z true, (if Z r.1 then (1 : ℝ) else 0) * u r.1)
              = ∑ r : ArmIdx Z true, u r.1 :=
                Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
            _ = 1 := hsum_t1
        have h0 : (∑ r : ArmIdx Z false, (if Z r.1 then (1 : ℝ) else 0) * u r.1) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by simp [r.2]
        rw [h1, h0, add_zero]; simp
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        interactionDesign_apply_inr_inl, Pi.single_apply]
      rw [sum_univ_arms_regl Z (fun r ↦ x r k * u r), hsum_tx k, hsum_fx k, add_zero]; simp
    · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        interactionDesign_apply_inr_inr, Pi.single_apply]
      rw [sum_univ_arms_regl Z (fun r ↦ (if Z r then x r k else 0) * u r)]
      have h1 : (∑ r : ArmIdx Z true, (if Z r.1 then x r.1 k else 0) * u r.1) = 0 := by
        calc (∑ r : ArmIdx Z true, (if Z r.1 then x r.1 k else 0) * u r.1)
            = ∑ r : ArmIdx Z true, x r.1 k * u r.1 :=
              Finset.sum_congr rfl fun r _ ↦ by simp [r.2]
          _ = 0 := hsum_tx k
      have h0 : (∑ r : ArmIdx Z false, (if Z r.1 then x r.1 k else 0) * u r.1) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [r.2]
      rw [h1, h0, add_zero]; simp
  have hinv_eq : (gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1 =
      interOfArms θ₁ θ₀ := by
    rw [← hgram_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hX, Matrix.one_mulVec]
  have hdot_eq : (interactionDesign Z x) i ⬝ᵥ
      ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1) = u i := by
    rw [hinv_eq]; rfl
  rw [hdot_eq]
  dsimp only [u]
  rw [interDesign_mulVec_ofArms]
  have hmul_row (θ : Unit ⊕ Fin K → ℝ) :
      (armDesign Z x (Z i) *ᵥ θ) ⟨i, rfl⟩ =
        θ (Sum.inl ()) + ∑ k : Fin K, x i k * θ (Sum.inr k) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
      Finset.sum_singleton, armDesign_apply_inl, armDesign_apply_inr, one_mul]
  rw [hmul_row]
  cases hZi : Z i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hθ₀ : θ₀ = Sum.elim (fun _ ↦ -nz⁻¹ - ((nz - 1)⁻¹ •
          ((armCovX Z x false)⁻¹ *ᵥ armMeanX Z x false)) ⬝ᵥ armMeanX Z x false)
        ((nz - 1)⁻¹ • ((armCovX Z x false)⁻¹ *ᵥ armMeanX Z x false)) := by
      have h := gramMatrix_armDesign_inv_mulVec (hcard false) (hcov false) (-1) 0
      simpa only [nz, hZi, neg_one_smul, sub_neg_eq_add, zero_add, one_mul, neg_mul] using h
    rw [hθ₀]
    simp only [Sum.elim_inl, Sum.elim_inr]
    set b₀ := (nz - 1)⁻¹ • ((armCovX Z x false)⁻¹ *ᵥ armMeanX Z x false)
    have hsub : -nz⁻¹ - b₀ ⬝ᵥ armMeanX Z x false + ∑ k : Fin K, x i k * b₀ k =
        -(nz⁻¹ - (((fun k ↦ x i k) - armMeanX Z x false) ⬝ᵥ b₀)) := by
      simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      have hcomm : (∑ k : Fin K, b₀ k * armMeanX Z x false k) =
          ∑ k : Fin K, armMeanX Z x false k * b₀ k := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hdotb : ((fun k ↦ x i k) - armMeanX Z x false) ⬝ᵥ b₀ = (nz - 1)⁻¹ * w := by
      dsimp only [b₀, w]; rw [hZi, dotProduct_smul, smul_eq_mul]
    rw [hsub, hdotb, neg_sq]
  · simp only [↓reduceIte]
    have hθ₁ : θ₁ = Sum.elim (fun _ ↦ nz⁻¹ - (-((nz - 1)⁻¹ •
          ((armCovX Z x true)⁻¹ *ᵥ armMeanX Z x true))) ⬝ᵥ armMeanX Z x true)
        (-((nz - 1)⁻¹ • ((armCovX Z x true)⁻¹ *ᵥ armMeanX Z x true))) := by
      have h := gramMatrix_armDesign_inv_mulVec (hcard true) (hcov true) 1 0
      simpa only [nz, hZi, one_smul, zero_sub, Matrix.mulVec_neg, smul_neg, one_mul] using h
    rw [hθ₁]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply]
    set b₁ := (nz - 1)⁻¹ • ((armCovX Z x true)⁻¹ *ᵥ armMeanX Z x true)
    have hsub : nz⁻¹ - (-b₁) ⬝ᵥ armMeanX Z x true + ∑ k : Fin K, x i k * (-b₁ k) =
        nz⁻¹ - (((fun k ↦ x i k) - armMeanX Z x true) ⬝ᵥ b₁) := by
      simp only [dotProduct, Pi.neg_apply, neg_mul, mul_neg, sub_neg_eq_add, Pi.sub_apply, sub_mul,
        Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      have hcomm : (∑ k : Fin K, b₁ k * armMeanX Z x true k) =
          ∑ k : Fin K, armMeanX Z x true k * b₁ k := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hdotb : ((fun k ↦ x i k) - armMeanX Z x true) ⬝ᵥ b₁ = (nz - 1)⁻¹ * w := by
      dsimp only [b₁, w]; rw [hZi, dotProduct_smul, smul_eq_mul]
    rw [hsub, hdotb]

private lemma arm_weight_sq_diff_le {nz w M : ℝ} (hnz : 2 ≤ nz) (_hM : 0 ≤ M) (hw : |w| ≤ M) :
    |(nz⁻¹ - (nz - 1)⁻¹ * w) ^ 2 - (nz * (nz - 1))⁻¹| ≤
      (nz⁻¹ + 2 * M + 2 * M ^ 2) / (nz * (nz - 1)) := by
  have hnz_pos : 0 < nz := by linarith
  have hm1_pos : 0 < nz - 1 := by linarith
  have h1 : 1 ≤ nz - 1 := by linarith
  have hden : 0 < nz * (nz - 1) := mul_pos hnz_pos hm1_pos
  have hid : (nz⁻¹ - (nz - 1)⁻¹ * w) ^ 2 - (nz * (nz - 1))⁻¹ =
      (-nz⁻¹ - 2 * w + (nz / (nz - 1)) * w ^ 2) / (nz * (nz - 1)) := by
    field_simp [hnz_pos.ne', hm1_pos.ne']; ring
  have hrat : nz / (nz - 1) ≤ 2 := by rw [div_le_iff₀ hm1_pos]; linarith
  have htri : |-nz⁻¹ - 2 * w + (nz / (nz - 1)) * w ^ 2| ≤
      |-nz⁻¹| + |2 * w| + |(nz / (nz - 1)) * w ^ 2| := by
    have h1' := abs_add_le (-nz⁻¹ - 2 * w) ((nz / (nz - 1)) * w ^ 2)
    have h2' := abs_add_le (-nz⁻¹) (-(2 * w))
    rw [← sub_eq_add_neg, abs_neg (2 * w)] at h2'
    linarith
  have hbd1 : |-nz⁻¹| = nz⁻¹ := by rw [abs_neg, abs_of_pos (inv_pos.mpr hnz_pos)]
  have hbd2 : |2 * w| ≤ 2 * M := by rw [abs_mul, abs_two]; linarith
  have hbd3 : |(nz / (nz - 1)) * w ^ 2| ≤ 2 * M ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (div_nonneg hnz_pos.le hm1_pos.le) (sq_nonneg w))]
    exact mul_le_mul hrat (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2)
      (sq_nonneg w) zero_le_two
  rw [hid, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Deterministic finite-sample comparison between `regVarEst 0 Z x q` (EHW) and the arm-wise
adjusted sample variance `S_{D(1)}^2 / n₁ + S_{D(0)}^2 / n₀`. -/
theorem abs_regVarEst_zero_sub_armOutcomeVar_le {ι : Type*} [Fintype ι] {K : ℕ}
    {Z : ι → Bool} {x : ι → EuclideanSpace ℝ (Fin K)} (q : ι → ℝ)
    (hcard : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card)
    (hcov : ∀ z : Bool, IsUnit (armCovX Z x z).det)
    {M₁ M₀ : ℝ} (hM₁ : 0 ≤ M₁) (hM₀ : 0 ≤ M₀)
    (hw : ∀ i : ι, |((fun k ↦ x i k) - armMeanX Z x (Z i)) ⬝ᵥ
      ((armCovX Z x (Z i))⁻¹ *ᵥ armMeanX Z x (Z i))| ≤ if Z i then M₁ else M₀) :
    let n₁ : ℝ := ((olsArmSet Z true).card : ℝ)
    let n₀ : ℝ := ((olsArmSet Z false).card : ℝ)
    let s₁ : ℝ := armOutcomeVar Z (armSlopeAdjusted Z x q true) true
    let s₀ : ℝ := armOutcomeVar Z (armSlopeAdjusted Z x q false) false
    |regVarEst 0 Z x q - (s₁ / n₁ + s₀ / n₀)| ≤
      (n₁⁻¹ + 2 * M₁ + 2 * M₁ ^ 2) * s₁ / n₁ + (n₀⁻¹ + 2 * M₀ + 2 * M₀ ^ 2) * s₀ / n₀ := by
  intro n₁ n₀ s₁ s₀
  have hX := isUnit_det_gramMatrix_interactionDesign_of_armCovX hcard hcov
  have hquad : regVarEst 0 Z x q = ∑ i : ι,
      multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
        ((interactionDesign Z x) i ⬝ᵥ
          ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2 := by
    rw [regVarEst_def]
    have h1 : hcCovMatrix 0 (interactionDesign Z x) q (Sum.inl 1) (Sum.inl 1) =
        Pi.single (Sum.inl (1 : Fin 2)) (1 : ℝ) ⬝ᵥ
          (hcCovMatrix 0 (interactionDesign Z x) q *ᵥ Pi.single (Sum.inl 1) 1) := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h1, hcCovMatrix_quadForm_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcWeight_zero, one_mul]
  have harm_sum : ∀ z : Bool,
      (∑ i ∈ olsArmSet Z z, multipleOlsResidual (interactionDesign Z x) q i ^ 2) =
        (((olsArmSet Z z).card : ℝ) - 1) * armOutcomeVar Z (armSlopeAdjusted Z x q z) z :=
    fun z ↦ by
    have h2 : (2 : ℝ) ≤ (olsArmSet Z z).card := by exact_mod_cast hcard z
    have hm1 : (((olsArmSet Z z).card : ℝ) - 1) ≠ 0 := by linarith
    rw [sum_sq_multipleOlsResidual_interactionDesign_olsArmSet hX q z, armOutcomeVar_apply,
      mul_div_cancel₀ _ hm1]
  have harm_bd : ∀ z : Bool,
      let nz : ℝ := ((olsArmSet Z z).card : ℝ)
      let Mz : ℝ := if z then M₁ else M₀
      let sz : ℝ := armOutcomeVar Z (armSlopeAdjusted Z x q z) z
      |(∑ i ∈ olsArmSet Z z, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
          ((interactionDesign Z x) i ⬝ᵥ
            ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
              Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2) - sz / nz| ≤
        (nz⁻¹ + 2 * Mz + 2 * Mz ^ 2) * sz / nz := fun z ↦ by
    intro nz Mz sz
    have h2 : (2 : ℝ) ≤ nz := by dsimp only [nz]; exact_mod_cast hcard z
    have hnz_pos : 0 < nz := by linarith
    have hm1_pos : 0 < nz - 1 := by linarith
    have hsz_eq : sz / nz = ∑ i ∈ olsArmSet Z z,
        multipleOlsResidual (interactionDesign Z x) q i ^ 2 * (nz * (nz - 1))⁻¹ := by
      rw [← Finset.sum_mul, harm_sum z]
      dsimp only [nz, sz] at hnz_pos hm1_pos ⊢
      field_simp [hnz_pos.ne', hm1_pos.ne']
    rw [hsz_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ olsArmSet Z z, |multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
          ((interactionDesign Z x) i ⬝ᵥ
            ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2 -
          multipleOlsResidual (interactionDesign Z x) q i ^ 2 * (nz * (nz - 1))⁻¹|
        = ∑ i ∈ olsArmSet Z z, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
            |((interactionDesign Z x) i ⬝ᵥ
              ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
                Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2 - (nz * (nz - 1))⁻¹| :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ i ∈ olsArmSet Z z, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
            ((nz⁻¹ + 2 * Mz + 2 * Mz ^ 2) / (nz * (nz - 1))) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hZi : Z i = z := (mem_olsArmSet Z z i).mp hi
          rw [interactionDesign_proj_treatment_sq_exact hcard hcov i, hZi]
          have hMz : 0 ≤ Mz := by cases z <;> simp [Mz, hM₁, hM₀]
          have hwi := hw i
          rw [hZi] at hwi
          exact arm_weight_sq_diff_le h2 hMz hwi
      _ = (nz⁻¹ + 2 * Mz + 2 * Mz ^ 2) * sz / nz := by
          rw [← Finset.sum_mul, harm_sum z]
          dsimp only [nz, sz] at hnz_pos hm1_pos ⊢
          field_simp [hnz_pos.ne', hm1_pos.ne']
  rw [hquad, sum_univ_arms_regl Z,
    sum_armIdx_eq_regl Z true (fun i ↦ multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
      ((interactionDesign Z x) i ⬝ᵥ
        ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2),
    sum_armIdx_eq_regl Z false (fun i ↦ multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
      ((interactionDesign Z x) i ⬝ᵥ
        ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2)]
  have hsplit : ((∑ i ∈ olsArmSet Z true, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
        ((interactionDesign Z x) i ⬝ᵥ ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
          Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2) +
      (∑ i ∈ olsArmSet Z false, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
        ((interactionDesign Z x) i ⬝ᵥ ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
          Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2)) - (s₁ / n₁ + s₀ / n₀) =
      ((∑ i ∈ olsArmSet Z true, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
        ((interactionDesign Z x) i ⬝ᵥ ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
          Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2) - s₁ / n₁) +
      ((∑ i ∈ olsArmSet Z false, multipleOlsResidual (interactionDesign Z x) q i ^ 2 *
        ((interactionDesign Z x) i ⬝ᵥ ((gramMatrix (interactionDesign Z x))⁻¹ *ᵥ
          Pi.single (Sum.inl (1 : Fin 2)) 1)) ^ 2) - s₀ / n₀) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add (harm_bd true) (harm_bd false))

end ExactAlgebraAndDiscrepancy

/-! ### 2. Asymptotic Leverage Decay and `HCm`–`V_D` Equivalence under CRE -/

section LeverageAndHcmConvergence

private lemma tendsto_prop_compl_regl {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ}
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto (fun n ↦ ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 (1 - p₁)) := by
  refine (tendsto_const_nhds.sub hprop).congr' ?_
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Nat.cast_sub (hle n), sub_div, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCard_atTop_regl {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (m : ℕ → ℕ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop) {p : ℝ} (hp : 0 < p)
    (hm : Tendsto (fun n ↦ (m n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p)) :
    Tendsto m atTop atTop := by
  refine tendsto_natCast_atTop_iff.mp ((hm.pos_mul_atTop hp
    (tendsto_natCast_atTop_atTop.comp hnN)).congr' ?_)
  filter_upwards [hnN.eventually (eventually_ge_atTop 1)] with n _
  rw [Function.comp_apply, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]

private lemma tendsto_armCards_eventually_regl {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {n₁ : ℕ → ℕ}
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    Tendsto n₁ atTop atTop ∧ Tendsto (fun n ↦ Fintype.card (ι n) - n₁ n) atTop atTop :=
  ⟨tendsto_armCard_atTop_regl n₁ hnN hp₁.1 hprop,
    tendsto_armCard_atTop_regl _ hnN (sub_pos.mpr hp₁.2)
      (tendsto_prop_compl_regl hnN hle hprop)⟩

private lemma max_norm_div_sqrt_card_tendsto_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)] {K : ℕ}
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ √(fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hmaxX

private lemma pi_norm_x_le_sqrt_fpMaxSq {ι : Type*} [Fintype ι] {K : ℕ}
    (x : ι → EuclideanSpace ℝ (Fin K)) (i : ι) :
    ‖fun k : Fin K ↦ x i k‖ ≤ √(fpMaxSq (fun j ↦ ‖x j‖)) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k ↦ ?_
  have h1 := PiLp.norm_apply_le (x i) k
  rw [Real.norm_eq_abs] at h1 ⊢
  exact h1.trans (Real.le_sqrt_of_sq_le (sq_le_fpMaxSq (fun j ↦ ‖x j‖) i))

open scoped Matrix.Norms.Elementwise in
private lemma abs_quadForm_le_regl {K : ℕ} (u : Fin K → ℝ) (A : Matrix (Fin K) (Fin K) ℝ)
    (v : Fin K → ℝ) : |u ⬝ᵥ (A *ᵥ v)| ≤ (K : ℝ) ^ 2 * ‖u‖ * ‖A‖ * ‖v‖ := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  calc |∑ a : Fin K, ∑ b : Fin K, u a * (A a b * v b)|
      ≤ ∑ a : Fin K, |∑ b : Fin K, u a * (A a b * v b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin K, ∑ b : Fin K, |u a * (A a b * v b)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin K, ∑ _ : Fin K, ‖u‖ * ‖A‖ * ‖v‖ :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_mul, ← mul_assoc]
          exact mul_le_mul (mul_le_mul (norm_le_pi_norm u a)
            ((Matrix.norm_le_iff (norm_nonneg A)).mp le_rfl a b)
            (abs_nonneg _) (norm_nonneg _)) (norm_le_pi_norm v b) (abs_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (K : ℝ) ^ 2 * ‖u‖ * ‖A‖ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma armMeanX_norm_le_diffInMeansX {ι : Type*} [Fintype ι] {K : ℕ} {n₁ : ℕ}
    {Z : ι → Bool} (hZ : Z ∈ creAssignmentSet ι n₁) (hN : 0 < Fintype.card ι)
    {x : ι → EuclideanSpace ℝ (Fin K)} (hcent : IsCenteredCovariates x) (z : Bool) :
    ‖armMeanX Z x z‖ ≤ ‖diffInMeansX Z x‖ := by
  have hNr : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hN
  have hc1 : (armSet Z true).card = n₁ := mem_creAssignmentSet.mp hZ
  have hle : n₁ ≤ Fintype.card ι := by rw [← hc1]; exact card_le_univ _
  cases z
  · rw [armMeanX_false_eq_diffInMeansX hZ hN hcent, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hNr).mpr (by exact_mod_cast hle))
  · rw [armMeanX_true_eq_diffInMeansX hZ hN hcent, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one hNr).mpr (by exact_mod_cast Nat.sub_le (Fintype.card ι) n₁))

private lemma creSubsetMeasure_real_le_of_inter_subset {ι : Type*} [Fintype ι] (n₁ : ℕ)
    {A B : Set (ι → Bool)} (hsub : A ∩ creAssignmentSet ι n₁ ⊆ B) :
    (creSubsetMeasure ι n₁).real A ≤ (creSubsetMeasure ι n₁).real B := by
  have heq : (creSubsetMeasure ι n₁).real A =
      (creSubsetMeasure ι n₁).real (A ∩ creAssignmentSet ι n₁) := by
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet ι n₁)]
  exact heq ▸ measureReal_mono hsub

private lemma creSubsetMeasure_real_union₃_le {ι : Type*} [Fintype ι] (n₁ : ℕ)
    {A E₁ E₂ E₃ : Set (ι → Bool)} (hsub : A ∩ creAssignmentSet ι n₁ ⊆ E₁ ∪ E₂ ∪ E₃) :
    (creSubsetMeasure ι n₁).real A ≤ (creSubsetMeasure ι n₁).real E₁ +
      (creSubsetMeasure ι n₁).real E₂ + (creSubsetMeasure ι n₁).real E₃ :=
  (creSubsetMeasure_real_le_of_inter_subset n₁ hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

private lemma creSubsetMeasure_real_union₄_le {ι : Type*} [Fintype ι] (n₁ : ℕ)
    {A E₁ E₂ E₃ E₄ : Set (ι → Bool)}
    (hsub : A ∩ creAssignmentSet ι n₁ ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄) :
    (creSubsetMeasure ι n₁).real A ≤ (creSubsetMeasure ι n₁).real E₁ +
      (creSubsetMeasure ι n₁).real E₂ + (creSubsetMeasure ι n₁).real E₃ +
      (creSubsetMeasure ι n₁).real E₄ :=
  (creSubsetMeasure_real_le_of_inter_subset n₁ hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))

private lemma creSubsetMeasure_real_union₅_le {ι : Type*} [Fintype ι] (n₁ : ℕ)
    {A E₁ E₂ E₃ E₄ E₅ : Set (ι → Bool)}
    (hsub : A ∩ creAssignmentSet ι n₁ ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅) :
    (creSubsetMeasure ι n₁).real A ≤ (creSubsetMeasure ι n₁).real E₁ +
      (creSubsetMeasure ι n₁).real E₂ + (creSubsetMeasure ι n₁).real E₃ +
      (creSubsetMeasure ι n₁).real E₄ + (creSubsetMeasure ι n₁).real E₅ :=
  (creSubsetMeasure_real_le_of_inter_subset n₁ hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
      le_rfl))

private lemma tendsto_creSubsetMeasure_max_projWeight_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ∃ i : ι n, ε ≤ |((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
        ((armCovX Z (x n) (Z i))⁻¹ *ᵥ armMeanX Z (x n) (Z i))|}) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  have hmax_rt := max_norm_div_sqrt_card_tendsto_zero x hmaxX
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM_pos, hM_ev⟩ := tendsto_creSubsetMeasure_sqrt_card_mul_diffInMeansX_bound x
    hprop ⟨Sxx, hSxx_pd, hSxx_lim⟩ hnN hle (by positivity : 0 < δ / 3)
  let B : ℝ := ‖Sxx⁻¹‖ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  let η : ℝ := ε / (((K : ℝ) ^ 2 + 1) * B * M + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hinvT := tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x true hnN hle hprop
    hSxx_pd hSxx_lim hcent hmaxX one_pos
  have hinvF := tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x false hnN hle hprop
    hSxx_pd hSxx_lim hcent hmaxX one_pos
  have hN_pos := hnN.eventually (eventually_ge_atTop 1)
  filter_upwards [hN_pos, hM_ev, (tendsto_order.1 hmax_rt).2 (η / 2) (half_pos hη),
    (tendsto_order.1 (tendsto_one_div_atTop_nhds_zero_nat.comp hnN)).2
      (η / (2 * M)) (by positivity),
    (tendsto_order.1 hinvT).2 (δ / 3) (by positivity),
    (tendsto_order.1 hinvF).2 (δ / 3) (by positivity)] with n hNn hMn hrt_lt hinvN hT hF
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  set P := creSubsetMeasure (ι n) (n₁ n)
  let E₁ : Set (ι n → Bool) := {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖}
  let E₂ : Set (ι n → Bool) := {Z | 1 ≤ ‖(armCovX Z (x n) true)⁻¹ - Sxx⁻¹‖}
  let E₃ : Set (ι n → Bool) := {Z | 1 ≤ ‖(armCovX Z (x n) false)⁻¹ - Sxx⁻¹‖}
  have hsub : {Z | ∃ i : ι n, ε ≤ |((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
        ((armCovX Z (x n) (Z i))⁻¹ *ᵥ armMeanX Z (x n) (Z i))|} ∩
      creAssignmentSet (ι n) (n₁ n) ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro Z ⟨⟨i, hi⟩, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, E₁, E₂, E₃] at hnot
    rcases hnot with ⟨⟨hM_lt, hiT⟩, hiF⟩
    have hmean_le : ‖armMeanX Z (x n) (Z i)‖ ≤ M / √(Fintype.card (ι n) : ℝ) := by
      have h1 := armMeanX_norm_le_diffInMeansX hZcre hNn (hcent n) (Z i)
      exact h1.trans ((le_div_iff₀ (Real.sqrt_pos.mpr hNr)).mpr (by linarith))
    have hMinv_le : ‖(armCovX Z (x n) (Z i))⁻¹‖ ≤ B := by
      have hlt : ‖(armCovX Z (x n) (Z i))⁻¹ - Sxx⁻¹‖ < 1 := by cases Z i <;> assumption
      have h1 := norm_sub_norm_le (armCovX Z (x n) (Z i))⁻¹ Sxx⁻¹
      dsimp only [B]; linarith
    have hx_div : ‖fun k : Fin K ↦ x n i k‖ / √(Fintype.card (ι n) : ℝ) < η / 2 := by
      have h1 := div_le_div_of_nonneg_right (pi_norm_x_le_sqrt_fpMaxSq (x n) i)
        (Real.sqrt_nonneg (Fintype.card (ι n) : ℝ))
      rw [← Real.sqrt_div (fpMaxSq_nonneg _)] at h1
      exact h1.trans_lt hrt_lt
    have hm_div : ‖armMeanX Z (x n) (Z i)‖ / √(Fintype.card (ι n) : ℝ) < η / 2 := by
      have h1 : ‖armMeanX Z (x n) (Z i)‖ / √(Fintype.card (ι n) : ℝ) ≤
          M / (Fintype.card (ι n) : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hNr)]
        calc ‖armMeanX Z (x n) (Z i)‖
            ≤ M / √(Fintype.card (ι n) : ℝ) := hmean_le
          _ = (M / (Fintype.card (ι n) : ℝ)) * √(Fintype.card (ι n) : ℝ) := by
              rw [div_mul_eq_mul_div,
                div_eq_div_iff (Real.sqrt_pos.mpr hNr).ne' hNr.ne', mul_assoc,
                Real.mul_self_sqrt hNr.le]
      have hinv_lt : (1 : ℝ) / (Fintype.card (ι n) : ℝ) < η / (2 * M) := by
        simpa only [Function.comp_def, one_div] using hinvN
      have h2 := mul_lt_mul_of_pos_left hinv_lt hM_pos
      rw [mul_one_div] at h2
      have h3 : M * (η / (2 * M)) = η / 2 := by field_simp [hM_pos.ne']
      linarith
    have hdiff_le : ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ ≤
        η * √(Fintype.card (ι n) : ℝ) := by
      have h1 : ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ ≤
          ‖fun k : Fin K ↦ x n i k‖ + ‖armMeanX Z (x n) (Z i)‖ := norm_sub_le _ _
      have h2 : (‖fun k : Fin K ↦ x n i k‖ + ‖armMeanX Z (x n) (Z i)‖) /
          √(Fintype.card (ι n) : ℝ) < η := by
        rw [add_div]; linarith
      exact h1.trans ((div_lt_iff₀ (Real.sqrt_pos.mpr hNr)).mp h2).le
    have hquad_lt : |((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
        ((armCovX Z (x n) (Z i))⁻¹ *ᵥ armMeanX Z (x n) (Z i))| < ε := by
      refine (abs_quadForm_le_regl _ _ _).trans_lt ?_
      calc (K : ℝ) ^ 2 * ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ *
            ‖(armCovX Z (x n) (Z i))⁻¹‖ * ‖armMeanX Z (x n) (Z i)‖
          ≤ ((K : ℝ) ^ 2 + 1) * (η * √(Fintype.card (ι n) : ℝ)) * B *
              (M / √(Fintype.card (ι n) : ℝ)) := by
            gcongr; linarith
        _ = η * (((K : ℝ) ^ 2 + 1) * B * M) := by
            field_simp [(Real.sqrt_pos.mpr hNr).ne']
        _ < η * (((K : ℝ) ^ 2 + 1) * B * M + 1) := by
            gcongr; linarith
        _ = ε := by dsimp only [η]; field_simp
    exact hquad_lt.not_ge hi
  have hmeas : P.real {Z | ∃ i : ι n, ε ≤ |((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
      ((armCovX Z (x n) (Z i))⁻¹ *ᵥ armMeanX Z (x n) (Z i))|} ≤
      P.real E₁ + P.real E₂ + P.real E₃ := creSubsetMeasure_real_union₃_le (n₁ n) hsub
  dsimp only [E₁, E₂, E₃] at hmeas
  linarith

private lemma eventually_inv_arm_props_le_regl {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {n₁ : ℕ → ℕ} {p₁ : ℝ} (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hp₁ : p₁ ∈ Ioo (0 : ℝ) 1)
    (hprop_lim : Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁)) :
    (∀ᶠ n in atTop, (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ) ≤ (min p₁ (1 - p₁))⁻¹ + 1) ∧
      (∀ᶠ n in atTop, (Fintype.card (ι n) : ℝ) /
        ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ) ≤ (min p₁ (1 - p₁))⁻¹ + 1) := by
  have hpMin : 0 < min p₁ (1 - p₁) := lt_min hp₁.1 (sub_pos.mpr hp₁.2)
  have hp1_rat : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) atTop (𝓝 p₁⁻¹) :=
    (hprop_lim.inv₀ hp₁.1.ne').congr fun _ ↦ inv_div _ _
  have hp0_rat : Tendsto (fun n ↦ (Fintype.card (ι n) : ℝ) /
      ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) atTop (𝓝 (1 - p₁)⁻¹) :=
    ((tendsto_prop_compl_regl hnN hle hprop_lim).inv₀ (sub_pos.mpr hp₁.2).ne').congr fun _ ↦
      inv_div _ _
  refine ⟨((tendsto_order.1 hp1_rat).2 _ (by
      have : p₁⁻¹ ≤ (min p₁ (1 - p₁))⁻¹ := inv_anti₀ hpMin (min_le_left _ _)
      linarith)).mono fun _ h ↦ h.le,
    ((tendsto_order.1 hp0_rat).2 _ (by
      have : (1 - p₁)⁻¹ ≤ (min p₁ (1 - p₁))⁻¹ := inv_anti₀ hpMin (min_le_right _ _)
      linarith)).mono fun _ h ↦ h.le⟩

/-- Uniform max-leverage decay `P_cre {Z | ∃ i, ε ≤ olsLeverage (interactionDesign Z (x n)) i} → 0`
for any covariate dimension `K : ℕ`. -/
theorem tendsto_creSubsetMeasure_max_olsLeverage_zero {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K))
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ∃ i : ι n, ε ≤ olsLeverage (interactionDesign Z (x n)) i}) atTop (𝓝 0) := by
  open scoped Matrix.Norms.Elementwise in
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regl hnN hle hp₁ hprop_lim
  have hmax_rt := max_norm_div_sqrt_card_tendsto_zero x hmaxX
  let pMin : ℝ := min p₁ (1 - p₁)
  have hpMin : 0 < pMin := lt_min hp₁.1 (sub_pos.mpr hp₁.2)
  let B : ℝ := ‖Sxx⁻¹‖ + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  let C_p : ℝ := pMin⁻¹ + 1
  have hCp : 0 < C_p := add_pos_of_nonneg_of_pos (inv_nonneg.mpr hpMin.le) one_pos
  let η : ℝ := √(ε / (24 * ((K : ℝ) ^ 2 + 1) * B * C_p + 1))
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hε (by positivity))
  have hη_sq : 12 * ((K : ℝ) ^ 2 + 1) * B * C_p * η ^ 2 < ε / 2 := by
    rw [Real.sq_sqrt (div_nonneg hε.le (by positivity))]
    have hden : 0 < 24 * ((K : ℝ) ^ 2 + 1) * B * C_p + 1 := by positivity
    rw [mul_div_assoc', div_lt_div_iff₀ hden zero_lt_two]
    nlinarith [show (0 : ℝ) < ((K : ℝ) ^ 2 + 1) * B * C_p by positivity]
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM_pos, hM_ev⟩ := tendsto_creSubsetMeasure_sqrt_card_mul_diffInMeansX_bound x
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hnN hle (by positivity : 0 < δ / 5)
  have hdetT := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x true hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
  have hdetF := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x false hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
  have hinvT := tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x true hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ hSxx_pd hSxx_lim hcent hmaxX one_pos
  have hinvF := tendsto_creSubsetMeasure_armCovX_inv_sub n₁ x false hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ hSxx_pd hSxx_lim hcent hmaxX one_pos
  have h1_ev := hn₁.eventually (eventually_ge_atTop 2)
  have h0_ev := hn₀.eventually (eventually_ge_atTop 2)
  have hN_ev := hnN.eventually (eventually_ge_atTop 1)
  have h1_inv_ev : ∀ᶠ n in atTop, (n₁ n : ℝ)⁻¹ < ε / 2 :=
    (tendsto_inv_atTop_nhds_zero_nat.comp hn₁).eventually (gt_mem_nhds (half_pos hε))
  have h0_inv_ev : ∀ᶠ n in atTop, ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)⁻¹ < ε / 2 :=
    (tendsto_inv_atTop_nhds_zero_nat.comp hn₀).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨h1_rat_ev, h0_rat_ev⟩ := eventually_inv_arm_props_le_regl hnN hle hp₁ hprop_lim
  filter_upwards [hN_ev, h1_ev, h0_ev, h1_inv_ev, h0_inv_ev, h1_rat_ev, h0_rat_ev, hM_ev,
    (tendsto_order.1 hmax_rt).2 (η / 2) (half_pos hη),
    (tendsto_order.1 (tendsto_one_div_atTop_nhds_zero_nat.comp hnN)).2
      (η / (2 * M)) (by positivity),
    (tendsto_order.1 hdetT).2 (δ / 5) (by positivity),
    (tendsto_order.1 hdetF).2 (δ / 5) (by positivity),
    (tendsto_order.1 hinvT).2 (δ / 5) (by positivity),
    (tendsto_order.1 hinvF).2 (δ / 5) (by positivity)] with
    n hNn h1n h0n h1inv h0inv h1rat h0rat hMn hrt_lt hinvN hdT hdF hiT hiF
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hNr : (0 : ℝ) < Fintype.card (ι n) := Nat.cast_pos.mpr hNn
  set P := creSubsetMeasure (ι n) (n₁ n)
  let E₁ : Set (ι n → Bool) := {Z | M ≤ √(Fintype.card (ι n) : ℝ) * ‖diffInMeansX Z (x n)‖}
  let E₂ : Set (ι n → Bool) := {Z | ¬ IsUnit (armCovX Z (x n) true).det}
  let E₃ : Set (ι n → Bool) := {Z | ¬ IsUnit (armCovX Z (x n) false).det}
  let E₄ : Set (ι n → Bool) := {Z | 1 ≤ ‖(armCovX Z (x n) true)⁻¹ - Sxx⁻¹‖}
  let E₅ : Set (ι n → Bool) := {Z | 1 ≤ ‖(armCovX Z (x n) false)⁻¹ - Sxx⁻¹‖}
  have hsub : {Z | ∃ i : ι n, ε ≤ olsLeverage (interactionDesign Z (x n)) i} ∩
      creAssignmentSet (ι n) (n₁ n) ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ E₅ := by
    rintro Z ⟨⟨i, hi⟩, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le,
      E₁, E₂, E₃, E₄, E₅] at hnot
    rcases hnot with ⟨⟨⟨⟨hM_lt, hduT⟩, hduF⟩, hinvT_lt⟩, hinvF_lt⟩
    have hcard_z : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card := fun z ↦ by
      cases z <;> rw [olsArmSet_def, ← armSet_def]
      · rw [card_armSet_false_of_mem_creAssignmentSet hZcre]; exact h0n
      · rw [mem_creAssignmentSet.mp hZcre]; exact h1n
    have hcov_z : ∀ z : Bool, IsUnit (armCovX Z (x n) z).det := fun z ↦ by
      cases z <;> assumption
    rw [olsLeverage_interactionDesign_exact hcard_z hcov_z i] at hi
    set nz : ℝ := ((olsArmSet Z (Z i)).card : ℝ)
    have hnz2 : 2 ≤ nz := by dsimp only [nz]; exact_mod_cast hcard_z (Z i)
    have hnz_pos : 0 < nz := by linarith
    have hm1_pos : 0 < nz - 1 := by linarith
    have hnz_inv_lt : nz⁻¹ < ε / 2 := by
      cases hZi : Z i <;> dsimp only [nz] <;> rw [olsArmSet_def, ← armSet_def, hZi]
      · rw [card_armSet_false_of_mem_creAssignmentSet hZcre]; exact h0inv
      · rw [mem_creAssignmentSet.mp hZcre]; exact h1inv
    have hrat_le : (Fintype.card (ι n) : ℝ) / (nz - 1) ≤ 2 * C_p := by
      have h1 : (Fintype.card (ι n) : ℝ) / nz ≤ C_p := by
        cases hZi : Z i <;> dsimp only [nz] <;> rw [olsArmSet_def, ← armSet_def, hZi]
        · rw [card_armSet_false_of_mem_creAssignmentSet hZcre]; exact h0rat
        · rw [mem_creAssignmentSet.mp hZcre]; exact h1rat
      have h2 : nz / (nz - 1) ≤ 2 := by rw [div_le_iff₀ hm1_pos]; linarith
      calc (Fintype.card (ι n) : ℝ) / (nz - 1)
          = ((Fintype.card (ι n) : ℝ) / nz) * (nz / (nz - 1)) := by
            field_simp [hnz_pos.ne', hm1_pos.ne']
        _ ≤ C_p * 2 := mul_le_mul h1 h2 (div_nonneg hnz_pos.le hm1_pos.le) hCp.le
        _ = 2 * C_p := by ring
    have hmean_le : ‖armMeanX Z (x n) (Z i)‖ ≤ M / √(Fintype.card (ι n) : ℝ) :=
      (armMeanX_norm_le_diffInMeansX hZcre hNn (hcent n) (Z i)).trans
        ((le_div_iff₀ (Real.sqrt_pos.mpr hNr)).mpr (by linarith))
    have hMinv_le : ‖(armCovX Z (x n) (Z i))⁻¹‖ ≤ B := by
      have hlt : ‖(armCovX Z (x n) (Z i))⁻¹ - Sxx⁻¹‖ < 1 := by cases Z i <;> assumption
      have h1 := norm_sub_norm_le (armCovX Z (x n) (Z i))⁻¹ Sxx⁻¹
      dsimp only [B]; linarith
    have hx_div : ‖fun k : Fin K ↦ x n i k‖ / √(Fintype.card (ι n) : ℝ) < η / 2 := by
      have h1 := div_le_div_of_nonneg_right (pi_norm_x_le_sqrt_fpMaxSq (x n) i)
        (Real.sqrt_nonneg (Fintype.card (ι n) : ℝ))
      rw [← Real.sqrt_div (fpMaxSq_nonneg _)] at h1
      exact h1.trans_lt hrt_lt
    have hm_div : ‖armMeanX Z (x n) (Z i)‖ / √(Fintype.card (ι n) : ℝ) < η / 2 := by
      have h1 : ‖armMeanX Z (x n) (Z i)‖ / √(Fintype.card (ι n) : ℝ) ≤
          M / (Fintype.card (ι n) : ℝ) := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hNr)]
        calc ‖armMeanX Z (x n) (Z i)‖
            ≤ M / √(Fintype.card (ι n) : ℝ) := hmean_le
          _ = (M / (Fintype.card (ι n) : ℝ)) * √(Fintype.card (ι n) : ℝ) := by
              rw [div_mul_eq_mul_div,
                div_eq_div_iff (Real.sqrt_pos.mpr hNr).ne' hNr.ne', mul_assoc,
                Real.mul_self_sqrt hNr.le]
      have hinv_lt : (1 : ℝ) / (Fintype.card (ι n) : ℝ) < η / (2 * M) := by
        simpa only [Function.comp_def, one_div] using hinvN
      have h2 := mul_lt_mul_of_pos_left hinv_lt hM_pos
      rw [mul_one_div] at h2
      have h3 : M * (η / (2 * M)) = η / 2 := by field_simp [hM_pos.ne']
      linarith
    have hdiff_le : ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ ≤
        η * √(Fintype.card (ι n) : ℝ) := by
      have h1 : ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ ≤
          ‖fun k : Fin K ↦ x n i k‖ + ‖armMeanX Z (x n) (Z i)‖ := norm_sub_le _ _
      have h2 : (‖fun k : Fin K ↦ x n i k‖ + ‖armMeanX Z (x n) (Z i)‖) /
          √(Fintype.card (ι n) : ℝ) < η := by
        rw [add_div]; linarith
      exact h1.trans ((div_lt_iff₀ (Real.sqrt_pos.mpr hNr)).mp h2).le
    have hquad_lt : (nz - 1)⁻¹ * (((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
        ((armCovX Z (x n) (Z i))⁻¹ *ᵥ ((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)))) <
        ε / 2 := by
      have hq1 := le_abs_self (((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
        ((armCovX Z (x n) (Z i))⁻¹ *ᵥ ((fun k ↦ x n i k) - armMeanX Z (x n) (Z i))))
      have hq2 := (abs_quadForm_le_regl ((fun k ↦ x n i k) - armMeanX Z (x n) (Z i))
        (armCovX Z (x n) (Z i))⁻¹ ((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)))
      have hq3 : ((K : ℝ) ^ 2 + 1) * (η * √(Fintype.card (ι n) : ℝ)) * B *
            (η * √(Fintype.card (ι n) : ℝ)) =
          ((K : ℝ) ^ 2 + 1) * B * (Fintype.card (ι n) : ℝ) * η ^ 2 := by
        calc ((K : ℝ) ^ 2 + 1) * (η * √(Fintype.card (ι n) : ℝ)) * B *
              (η * √(Fintype.card (ι n) : ℝ))
            = ((K : ℝ) ^ 2 + 1) * B * η ^ 2 *
                (√(Fintype.card (ι n) : ℝ) * √(Fintype.card (ι n) : ℝ)) := by ring
          _ = ((K : ℝ) ^ 2 + 1) * B * η ^ 2 * (Fintype.card (ι n) : ℝ) := by
              rw [Real.mul_self_sqrt hNr.le]
          _ = ((K : ℝ) ^ 2 + 1) * B * (Fintype.card (ι n) : ℝ) * η ^ 2 := by ring
      have hq4 : (nz - 1)⁻¹ * (((K : ℝ) ^ 2 + 1) * B * (Fintype.card (ι n) : ℝ) * η ^ 2) ≤
          2 * ((K : ℝ) ^ 2 + 1) * B * C_p * η ^ 2 := by
        calc (nz - 1)⁻¹ * (((K : ℝ) ^ 2 + 1) * B * (Fintype.card (ι n) : ℝ) * η ^ 2)
            = ((Fintype.card (ι n) : ℝ) / (nz - 1)) * (((K : ℝ) ^ 2 + 1) * B * η ^ 2) := by
              ring
          _ ≤ (2 * C_p) * (((K : ℝ) ^ 2 + 1) * B * η ^ 2) :=
              mul_le_mul_of_nonneg_right hrat_le (by positivity)
          _ = 2 * ((K : ℝ) ^ 2 + 1) * B * C_p * η ^ 2 := by ring
      have hq_main : (nz - 1)⁻¹ * (((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
          ((armCovX Z (x n) (Z i))⁻¹ *ᵥ ((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)))) ≤
          2 * ((K : ℝ) ^ 2 + 1) * B * C_p * η ^ 2 := by
        refine (mul_le_mul_of_nonneg_left (hq1.trans hq2) (inv_nonneg.mpr hm1_pos.le)).trans ?_
        have hq2' : (K : ℝ) ^ 2 * ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ *
              ‖(armCovX Z (x n) (Z i))⁻¹‖ * ‖(fun k ↦ x n i k) - armMeanX Z (x n) (Z i)‖ ≤
            ((K : ℝ) ^ 2 + 1) * (η * √(Fintype.card (ι n) : ℝ)) * B *
              (η * √(Fintype.card (ι n) : ℝ)) := by
          gcongr; linarith
        exact (mul_le_mul_of_nonneg_left (hq2'.trans_eq hq3)
          (inv_nonneg.mpr hm1_pos.le)).trans hq4
      have hnn10 : (0 : ℝ) ≤ 10 * ((K : ℝ) ^ 2 + 1) * B * C_p * η ^ 2 := by positivity
      linarith [hq_main, hη_sq, hnn10]
    linarith
  have hmeas : P.real {Z | ∃ i : ι n, ε ≤ olsLeverage (interactionDesign Z (x n)) i} ≤
      P.real E₁ + P.real E₂ + P.real E₃ + P.real E₄ + P.real E₅ :=
    creSubsetMeasure_real_union₅_le (n₁ n) hsub
  dsimp only [E₁, E₂, E₃, E₄, E₅] at hmeas
  linarith

private lemma tendsto_creSubsetMeasure_card_mul_regVarEst_zero_sub_armOutcomeVar {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} (n₁ : ℕ → ℕ) (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K))
    (q : ∀ n, (ι n → Bool) → ι n → ℝ)
    (hbd : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
        M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} < δ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst 0 Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regl hnN hle hp₁ hprop_lim
  let pMin : ℝ := min p₁ (1 - p₁)
  have hpMin : 0 < pMin := lt_min hp₁.1 (sub_pos.mpr hp₁.2)
  let C_p : ℝ := pMin⁻¹ + 1
  have hCp : 0 < C_p := add_pos_of_nonneg_of_pos (inv_nonneg.mpr hpMin.le) one_pos
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM_pos, hM_ev⟩ := hbd (δ / 4) (by positivity)
  let η : ℝ := min 1 (min (ε / (16 * C_p * M + 1)) (√(ε / (16 * C_p * M + 1))))
  have hη : 0 < η := lt_min one_pos (lt_min (div_pos hε (by positivity))
    (Real.sqrt_pos.mpr (div_pos hε (by positivity))))
  have hη_bd : (2 * η + 2 * η ^ 2) * (C_p * M) < ε / 4 := by
    have hle1 : η ≤ ε / (16 * C_p * M + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hle2 : η ≤ √(ε / (16 * C_p * M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hsq : η ^ 2 ≤ ε / (16 * C_p * M + 1) := by
      have := pow_le_pow_left₀ hη.le hle2 2
      rwa [Real.sq_sqrt (div_nonneg hε.le (by positivity))] at this
    have hlin : (2 * η + 2 * η ^ 2) * (C_p * M) ≤
        4 * (ε / (16 * C_p * M + 1)) * (C_p * M) := by
      nlinarith [show (0 : ℝ) ≤ C_p * M by positivity]
    have hcmp : 4 * (ε / (16 * C_p * M + 1)) * (C_p * M) < ε / 4 := by
      have hden : 0 < 16 * C_p * M + 1 := by positivity
      calc 4 * (ε / (16 * C_p * M + 1)) * (C_p * M)
          = (4 * (C_p * M) / (16 * C_p * M + 1)) * ε := by ring
        _ < (1 / 4) * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            rw [div_lt_div_iff₀ hden (by norm_num)]
            linarith [show 0 ≤ C_p * M by positivity]
        _ = ε / 4 := by ring
    linarith
  have hdetT := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x true hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
  have hdetF := tendsto_creSubsetMeasure_not_isUnit_det_armCovX n₁ x false hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX
  have hw := tendsto_creSubsetMeasure_max_projWeight_zero n₁ x hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX hη
  have hinv1_ev : ∀ᶠ n in atTop, ((n₁ n : ℝ))⁻¹ * (C_p * M) < ε / 4 := by
    have ht : Tendsto (fun n ↦ ((n₁ n : ℝ))⁻¹ * (C_p * M)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_nhds_zero_nat.comp hn₁).mul_const (C_p * M)
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hinv0_ev : ∀ᶠ n in atTop, (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))⁻¹ * (C_p * M) < ε / 4 := by
    have ht : Tendsto (fun n ↦ (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))⁻¹ * (C_p * M))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_nhds_zero_nat.comp hn₀).mul_const (C_p * M)
    exact ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨h1_rat_ev, h0_rat_ev⟩ := eventually_inv_arm_props_le_regl hnN hle hp₁ hprop_lim
  filter_upwards [hn₁.eventually (eventually_ge_atTop 2), hn₀.eventually (eventually_ge_atTop 2),
    h1_rat_ev, h0_rat_ev, hinv1_ev, hinv0_ev, hM_ev,
    (tendsto_order.1 hdetT).2 (δ / 4) (by positivity),
    (tendsto_order.1 hdetF).2 (δ / 4) (by positivity),
    (tendsto_order.1 hw).2 (δ / 4) (by positivity)] with
    n h1n h0n h1rat h0rat h1inv h0inv hMn hdT hdF hwn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set P := creSubsetMeasure (ι n) (n₁ n)
  let E₁ : Set (ι n → Bool) :=
    {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
      M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false}
  let E₂ : Set (ι n → Bool) := {Z | ¬ IsUnit (armCovX Z (x n) true).det}
  let E₃ : Set (ι n → Bool) := {Z | ¬ IsUnit (armCovX Z (x n) false).det}
  let E₄ : Set (ι n → Bool) := {Z | ∃ i : ι n, η ≤ |((fun k ↦ x n i k) - armMeanX Z (x n) (Z i)) ⬝ᵥ
    ((armCovX Z (x n) (Z i))⁻¹ *ᵥ armMeanX Z (x n) (Z i))|}
  have hsub : {Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst 0 Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} ∩
      creAssignmentSet (ι n) (n₁ n) ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    rintro Z ⟨hZ, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, not_le, not_exists,
      E₁, E₂, E₃, E₄] at hnot
    rcases hnot with ⟨⟨⟨⟨hs1, hs0⟩, hduT⟩, hduF⟩, hw_lt⟩
    have hcT : (olsArmSet Z true).card = n₁ n := by
      rw [olsArmSet_def, ← armSet_def, mem_creAssignmentSet.mp hZcre]
    have hcF : (olsArmSet Z false).card = Fintype.card (ι n) - n₁ n := by
      rw [olsArmSet_def, ← armSet_def, card_armSet_false_of_mem_creAssignmentSet hZcre]
    have hcard_z : ∀ z : Bool, 2 ≤ (olsArmSet Z z).card := fun z ↦ by
      cases z <;> simp [hcT, hcF, h1n, h0n]
    have hcov_z : ∀ z : Bool, IsUnit (armCovX Z (x n) z).det := fun z ↦ by
      cases z <;> assumption
    have hdet := abs_regVarEst_zero_sub_armOutcomeVar_le (q n Z) hcard_z hcov_z hη.le hη.le
      fun i ↦ by split_ifs <;> exact (hw_lt i).le
    rw [hcT, hcF] at hdet
    have hs1_nn : 0 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true := by
      rw [armOutcomeVar_apply]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ (olsArmSet Z true).card)))
    have hs0_nn : 0 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false := by
      rw [armOutcomeVar_apply]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ (olsArmSet Z false).card)))
    have hmul1 : (Fintype.card (ι n) : ℝ) * (((n₁ n : ℝ)⁻¹ + 2 * η + 2 * η ^ 2) *
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ)) ≤
        ((n₁ n : ℝ)⁻¹ + (2 * η + 2 * η ^ 2)) * (C_p * M) := by
      rw [show (Fintype.card (ι n) : ℝ) * (((n₁ n : ℝ)⁻¹ + 2 * η + 2 * η ^ 2) *
            armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ)) =
          ((n₁ n : ℝ)⁻¹ + (2 * η + 2 * η ^ 2)) *
            (((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) *
              armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1rat hs1.le hs1_nn hCp.le) (by positivity)
    have hmul0 : (Fintype.card (ι n) : ℝ) *
          ((((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)⁻¹ + 2 * η + 2 * η ^ 2) *
            armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
              ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ≤
        (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)⁻¹ + (2 * η + 2 * η ^ 2)) * (C_p * M) := by
      rw [show (Fintype.card (ι n) : ℝ) *
            ((((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)⁻¹ + 2 * η + 2 * η ^ 2) *
              armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
                ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) =
          (((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)⁻¹ + (2 * η + 2 * η ^ 2)) *
            (((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
              armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h0rat hs0.le hs0_nn hCp.le) (by positivity)
    have hle_total := mul_le_mul_of_nonneg_left hdet (Nat.cast_nonneg (Fintype.card (ι n)))
    rw [mul_add] at hle_total
    rw [Set.mem_ofPred_eq] at hZ
    linarith [hZ, hle_total, hmul1, hmul0, h1inv, h0inv, hη_bd]
  rw [show P.real {Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst 0 Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} =
      P.real ({Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst 0 Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    dsimp only [P]
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  have hmeas := (measureReal_mono (μ := P) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
  dsimp only [E₁, E₂, E₃, E₄] at hmeas
  linarith

/-- Convergence `n * (regVarEst m - V_D) →_p 0` under `creSubsetMeasure` for EVERY `m : ℕ`
(including `m = 0` EHW, `m = 1` HC2, `m = 2` HC3) whenever the arm-wise residual variances are
stochastically bounded. -/
theorem tendsto_creSubsetMeasure_card_mul_regVarEst_sub_armOutcomeVar {ι : ℕ → Type*}
    [∀ n, Fintype (ι n)] {K : ℕ} (m : ℕ) (n₁ : ℕ → ℕ)
    (x : ∀ n, ι n → EuclideanSpace ℝ (Fin K)) (q : ∀ n, (ι n → Bool) → ι n → ℝ)
    (hbd : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop, (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
        M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false} < δ)
    (hnN : Tendsto (fun n ↦ Fintype.card (ι n)) atTop atTop)
    (hle : ∀ n, n₁ n ≤ Fintype.card (ι n)) (hprop : ∃ p₁ ∈ Ioo (0 : ℝ) 1,
      Tendsto (fun n ↦ (n₁ n : ℝ) / (Fintype.card (ι n) : ℝ)) atTop (𝓝 p₁))
    (hSxx : ∃ Sxx : Matrix (Fin K) (Fin K) ℝ,
      Sxx.PosDef ∧ Tendsto (fun n ↦ covMatrixX (x n)) atTop (𝓝 Sxx))
    (hcent : ∀ n, IsCenteredCovariates (x n))
    (hmaxX : Tendsto (fun n ↦ fpMaxSq (fun i ↦ ‖x n i‖) / (Fintype.card (ι n) : ℝ))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (creSubsetMeasure (ι n) (n₁ n)).real
      {Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst m Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|}) atTop (𝓝 0) := by
  obtain ⟨p₁, hp₁, hprop_lim⟩ := hprop
  obtain ⟨Sxx, hSxx_pd, hSxx_lim⟩ := hSxx
  have ⟨hn₁, hn₀⟩ := tendsto_armCards_eventually_regl hnN hle hp₁ hprop_lim
  let pMin : ℝ := min p₁ (1 - p₁)
  have hpMin : 0 < pMin := lt_min hp₁.1 (sub_pos.mpr hp₁.2)
  let C_p : ℝ := pMin⁻¹ + 1
  have hCp : 0 < C_p := add_pos_of_nonneg_of_pos (inv_nonneg.mpr hpMin.le) one_pos
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨M, hM_pos, hM_ev⟩ := hbd (δ / 3) (by positivity)
  let B_V : ℝ := 2 * C_p * M + 1
  have hBV : 0 < B_V := by positivity
  have hcont_pow : ContinuousAt (fun h : ℝ ↦ ((1 - h) ^ m)⁻¹ - 1) 0 := by
    have hne : (1 - (0 : ℝ)) ^ m ≠ 0 := by norm_num
    fun_prop (disch := exact hne)
  have hval0 : ((1 - (0 : ℝ)) ^ m)⁻¹ - 1 = 0 := by norm_num
  rw [Metric.continuousAt_iff, hval0] at hcont_pow
  obtain ⟨η₀, hη₀, hη₀_lt⟩ := hcont_pow ((ε / 2) / B_V) (by positivity)
  let η : ℝ := min (1 / 2) (η₀ / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hη₀)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_pow : ((1 - η) ^ m)⁻¹ - 1 < (ε / 2) / B_V := by
    have hd : dist η 0 < η₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη]
      exact (min_le_right _ _).trans_lt (half_lt_self hη₀)
    have h1 := hη₀_lt hd
    rw [Real.dist_eq, sub_zero, abs_lt] at h1
    exact h1.2
  have hehw := tendsto_creSubsetMeasure_card_mul_regVarEst_zero_sub_armOutcomeVar n₁ x q hbd
    hnN hle ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX (ε := min (ε / 2) 1)
    (lt_min (half_pos hε) one_pos)
  have hlev := tendsto_creSubsetMeasure_max_olsLeverage_zero n₁ x hnN hle
    ⟨p₁, hp₁, hprop_lim⟩ ⟨Sxx, hSxx_pd, hSxx_lim⟩ hcent hmaxX hη
  obtain ⟨h1_rat_ev, h0_rat_ev⟩ := eventually_inv_arm_props_le_regl hnN hle hp₁ hprop_lim
  filter_upwards [hn₁.eventually (eventually_ge_atTop 2), hn₀.eventually (eventually_ge_atTop 2),
    h1_rat_ev, h0_rat_ev, hM_ev,
    (tendsto_order.1 hehw).2 (δ / 3) (by positivity),
    (tendsto_order.1 hlev).2 (δ / 3) (by positivity)] with
    n h1n h0n h1rat h0rat hMn hehwn hlevn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  set P := creSubsetMeasure (ι n) (n₁ n)
  let E₁ : Set (ι n → Bool) :=
    {Z | M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true ∨
      M ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false}
  let E₂ : Set (ι n → Bool) := {Z | min (ε / 2) 1 ≤ (Fintype.card (ι n) : ℝ) *
    |regVarEst 0 Z (x n) (q n Z) -
      (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
        armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
          ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|}
  let E₃ : Set (ι n → Bool) := {Z | ∃ i : ι n, η ≤ olsLeverage (interactionDesign Z (x n)) i}
  have hsub : {Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst m Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} ∩
      creAssignmentSet (ι n) (n₁ n) ⊆ E₁ ∪ E₂ ∪ E₃ := by
    rintro Z ⟨hZ, hZcre⟩; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_exists,
      E₁, E₂, E₃] at hnot
    rcases hnot with ⟨⟨⟨hs1, hs0⟩, hehw_lt⟩, hlev_lt⟩
    set vD := armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
      armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
        ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)
    have hcT : (olsArmSet Z true).card = n₁ n := by
      rw [olsArmSet_def, ← armSet_def, mem_creAssignmentSet.mp hZcre]
    have hcF : (olsArmSet Z false).card = Fintype.card (ι n) - n₁ n := by
      rw [olsArmSet_def, ← armSet_def, card_armSet_false_of_mem_creAssignmentSet hZcre]
    have hs1_nn : 0 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true := by
      rw [armOutcomeVar_apply, hcT]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n₁ n)))
    have hs0_nn : 0 ≤ armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false := by
      rw [armOutcomeVar_apply, hcF]
      exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ Fintype.card (ι n) - n₁ n)))
    have hvD_bd : (Fintype.card (ι n) : ℝ) * vD ≤ 2 * C_p * M := by
      dsimp only [vD]; rw [mul_add]
      have h1 : (Fintype.card (ι n) : ℝ) *
            (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ)) ≤
          C_p * M := by
        calc (Fintype.card (ι n) : ℝ) *
              (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ))
            = ((Fintype.card (ι n) : ℝ) / (n₁ n : ℝ)) *
                armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true := by ring
          _ ≤ C_p * M := mul_le_mul h1rat hs1.le hs1_nn hCp.le
      have h0 : (Fintype.card (ι n) : ℝ) *
            (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
              ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) ≤
          C_p * M := by
        calc (Fintype.card (ι n) : ℝ) *
              (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
                ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))
            = ((Fintype.card (ι n) : ℝ) / ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ)) *
                armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false := by ring
          _ ≤ C_p * M := mul_le_mul h0rat hs0.le hs0_nn hCp.le
      linarith
    have hehw_bd : (Fintype.card (ι n) : ℝ) * regVarEst 0 Z (x n) (q n Z) ≤ B_V := by
      have h1 : (Fintype.card (ι n) : ℝ) * |regVarEst 0 Z (x n) (q n Z) - vD| < 1 :=
        hehw_lt.trans_le (min_le_right _ _)
      have h2 := le_abs_self ((Fintype.card (ι n) : ℝ) * (regVarEst 0 Z (x n) (q n Z) - vD))
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h2
      dsimp only [B_V]; linarith
    have hge_ehw : regVarEst 0 Z (x n) (q n Z) ≤ regVarEst m Z (x n) (q n Z) := by
      rw [regVarEst_def, regVarEst_def]
      exact hcCovMatrix_diag_ge_ehw m (fun i ↦ (hlev_lt i).trans hη_lt1) (q n Z) (Sum.inl 1)
    have hsub_ehw : regVarEst m Z (x n) (q n Z) - regVarEst 0 Z (x n) (q n Z) ≤
        (((1 - η) ^ m)⁻¹ - 1) * regVarEst 0 Z (x n) (q n Z) := by
      rw [regVarEst_def, regVarEst_def]
      exact hcCovMatrix_diag_sub_ehw_le m hη_lt1 (fun i ↦ (hlev_lt i).le) (q n Z) (Sum.inl 1)
    have hdiff_m : (Fintype.card (ι n) : ℝ) *
        |regVarEst m Z (x n) (q n Z) - regVarEst 0 Z (x n) (q n Z)| < ε / 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hge_ehw)]
      calc (Fintype.card (ι n) : ℝ) *
            (regVarEst m Z (x n) (q n Z) - regVarEst 0 Z (x n) (q n Z))
          ≤ (Fintype.card (ι n) : ℝ) *
              ((((1 - η) ^ m)⁻¹ - 1) * regVarEst 0 Z (x n) (q n Z)) :=
            mul_le_mul_of_nonneg_left hsub_ehw (Nat.cast_nonneg _)
        _ = (((1 - η) ^ m)⁻¹ - 1) *
              ((Fintype.card (ι n) : ℝ) * regVarEst 0 Z (x n) (q n Z)) := by ring
        _ ≤ (((1 - η) ^ m)⁻¹ - 1) * B_V := by
            refine mul_le_mul_of_nonneg_left hehw_bd ?_
            have h1p : (1 - η) ^ m ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hη_lt1.le) (by linarith)
            have hpos : 0 < (1 - η) ^ m := pow_pos (sub_pos.mpr hη_lt1) m
            exact sub_nonneg.mpr ((one_le_inv₀ hpos).mpr h1p)
        _ < ((ε / 2) / B_V) * B_V := mul_lt_mul_of_pos_right hη_pow hBV
        _ = ε / 2 := div_mul_cancel₀ _ hBV.ne'
    have htri : |regVarEst m Z (x n) (q n Z) - vD| ≤
        |regVarEst m Z (x n) (q n Z) - regVarEst 0 Z (x n) (q n Z)| +
          |regVarEst 0 Z (x n) (q n Z) - vD| := abs_sub_le _ _ _
    have hehw_lt2 : (Fintype.card (ι n) : ℝ) * |regVarEst 0 Z (x n) (q n Z) - vD| < ε / 2 :=
      hehw_lt.trans_le (min_le_left _ _)
    have hmul_tri := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (Fintype.card (ι n)))
    rw [mul_add] at hmul_tri
    rw [Set.mem_ofPred_eq] at hZ
    change ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst m Z (x n) (q n Z) - vD| at hZ
    linarith
  rw [show P.real {Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst m Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} =
      P.real ({Z | ε ≤ (Fintype.card (ι n) : ℝ) * |regVarEst m Z (x n) (q n Z) -
        (armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) true) true / (n₁ n : ℝ) +
          armOutcomeVar Z (armSlopeAdjusted Z (x n) (q n Z) false) false /
            ((Fintype.card (ι n) - n₁ n : ℕ) : ℝ))|} ∩
          creAssignmentSet (ι n) (n₁ n)) by
    dsimp only [P]
    rw [Measure.real, Measure.real, creSubsetMeasure_def, Set.inter_comm,
      uniformOn_inter_self (finite_creAssignmentSet (ι n) (n₁ n))]]
  have hmeas := (measureReal_mono (μ := P) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
  dsimp only [E₁, E₂, E₃] at hmeas
  linarith

end LeverageAndHcmConvergence

end Papers.arxiv_2409_13300

end

end
