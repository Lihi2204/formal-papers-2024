module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Malavolta, Tomoyuki Morimae, Michael
   Walter, Takashi Yamakawa, "Exponential Quantum One-Wayness and EFI Pairs", arXiv:2404.13699,
   https://arxiv.org/abs/2404.13699. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13699.Defs
public import Papers.arxiv_2404_13699.GoldenThompson
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum OR, Binomial Hoeffding, and Adaptive Fresh-Copy Product POVMs

This module supplies the quantum-measurement and concentration primitives used to prove Aaronson's
shadow tomography theorem in `ShadowTomography.lean`:

* Algebraic upper and lower Binomial Hoeffding bounds (`binomial_hoeffding_upper`,
  `binomial_hoeffding_lower`) derived directly from `scalar_exp_le_quad`.
* Operator antitonicity of positive-definite matrix inversion (`posDef_inv_anti`) and the exact
  Quantum OR effect `Λ = I - (I + ∑ G_k)⁻¹` with YES/NO trace bounds (`quantumOREffect_le_sum`,
  `half_le_quantumOREffect`).
* Binary, threshold, majority-vote, reindexed, and adaptive fresh-copy product POVMs
  (`binaryPOVM`, `thresholdEffect`, `majorityPOVM`, `reindexPOVM`, `adaptivePOVM`, `ampORPOVM`)
  together with an inductive conditional union bound (`adaptivePOVM_union_bound`).
-/

namespace Papers.arxiv_2404_13699

public section

open Matrix Cslib.Quantum Finset
open scoped BigOperators ComplexOrder MatrixOrder

/-! ### Algebraic Binomial Hoeffding Bounds -/

/-- Hamming weight of a Boolean string `b : Fin n → Bool`. -/
def boolWeight {n : ℕ} (b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n => b i = true).card

/-- Product Bernoulli probability `∏ i, (if b i then p else 1 - p)`. -/
def binProb (n : ℕ) (p : ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if b i then p else 1 - p

theorem binProb_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin n → Bool) :
    0 ≤ binProb n p b :=
  Finset.prod_nonneg fun i _ => by cases b i <;> simp <;> linarith

theorem mgf_binProb (n : ℕ) (p t : ℝ) :
    ∑ b : Fin n → Bool, binProb n p b * Real.exp (t * (boolWeight b : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ n := by
  have hexp (b : Fin n → Bool) :
      Real.exp (t * (boolWeight b : ℝ)) = ∏ i : Fin n, if b i then Real.exp t else 1 := by
    have hsum : t * (boolWeight b : ℝ) = ∑ i : Fin n, if b i then t else 0 := by
      simp only [boolWeight, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter fun i : Fin n => b i = true) =
          (Finset.univ.filter fun i : Fin n => (b i : Prop)) := by
        ext i; simp
      rw [hfilt]; ring
    rw [hsum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i <;> simp
  have hprod (b : Fin n → Bool) :
      binProb n p b * Real.exp (t * (boolWeight b : ℝ)) =
        ∏ i : Fin n, if b i then p * Real.exp t else 1 - p := by
    rw [binProb, hexp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i <;> simp
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (_ : Fin n) (x : Bool) => if x then p * Real.exp t else 1 - p]
  simp

private theorem mgf_single_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤ Real.exp (t ^ 2 / 4) := by
  have h1 : |t * (1 - p)| ≤ 1 := by
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have h2 : |-t * p| ≤ 1 := by
    rw [abs_of_nonpos (by nlinarith)]; nlinarith
  have he1 := scalar_exp_le_quad h1
  have he2 := scalar_exp_le_quad h2
  have hlin : p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (-t * p) ≤
      1 + t ^ 2 * (p * (1 - p)) := by
    have ha := mul_le_mul_of_nonneg_left he1 hp0
    have hb := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 1 - p by linarith)
    nlinarith
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hquad : 1 + t ^ 2 * (p * (1 - p)) ≤ 1 + t ^ 2 / 4 := by
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith
  exact hlin.trans (hquad.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 4)]))

theorem binomial_hoeffding_upper {n : ℕ} {p δ τ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : p + δ ≤ τ) :
    (∑ b : Fin n → Bool, if τ * (n : ℝ) ≤ (boolWeight b : ℝ) then binProb n p b else 0) ≤
      Real.exp (-(3 / 4 : ℝ) * δ ^ 2 * (n : ℝ)) := by
  have hmgf_shift :
      ∑ b : Fin n → Bool, binProb n p b * Real.exp (δ * ((boolWeight b : ℝ) - p * (n : ℝ))) =
        (p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (-δ * p)) ^ n := by
    have hsplit (b : Fin n → Bool) :
        binProb n p b * Real.exp (δ * ((boolWeight b : ℝ) - p * (n : ℝ))) =
          Real.exp (-(δ * p * (n : ℝ))) * (binProb n p b * Real.exp (δ * (boolWeight b : ℝ))) := by
      have : δ * ((boolWeight b : ℝ) - p * (n : ℝ)) =
          -(δ * p * (n : ℝ)) + δ * (boolWeight b : ℝ) := by ring
      rw [this, Real.exp_add]; ring
    simp_rw [hsplit]
    rw [← Finset.mul_sum, mgf_binProb]
    have hpow : Real.exp (-(δ * p * (n : ℝ))) = (Real.exp (-δ * p)) ^ n := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow, ← mul_pow]
    congr 1
    calc Real.exp (-δ * p) * (p * Real.exp δ + (1 - p))
        = p * (Real.exp (-δ * p) * Real.exp δ) + (1 - p) * Real.exp (-δ * p) := by ring
      _ = p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (-δ * p) := by
          rw [← Real.exp_add, show -δ * p + δ = δ * (1 - p) by ring]
  have hmarkov :
      Real.exp (δ ^ 2 * (n : ℝ)) *
          (∑ b : Fin n → Bool, if τ * (n : ℝ) ≤ (boolWeight b : ℝ) then binProb n p b else 0) ≤
        ∑ b : Fin n → Bool, binProb n p b * Real.exp (δ * ((boolWeight b : ℝ) - p * (n : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with hb
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (binProb_nonneg hp0 hp1 b)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (p + δ) * (n : ℝ) ≤ (boolWeight b : ℝ) :=
        (mul_le_mul_of_nonneg_right hτ hn0).trans hb
      nlinarith
    · rw [mul_zero]
      exact mul_nonneg (binProb_nonneg hp0 hp1 b) (Real.exp_pos _).le
  have hbound :
      (p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (-δ * p)) ^ n ≤
        Real.exp (δ ^ 2 * (n : ℝ) / 4) := by
    have hbase : 0 ≤ p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (-δ * p) :=
      add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
        (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc (p * Real.exp (δ * (1 - p)) + (1 - p) * Real.exp (-δ * p)) ^ n
        ≤ (Real.exp (δ ^ 2 / 4)) ^ n :=
          pow_le_pow_left₀ hbase (mgf_single_le hp0 hp1 hδ0.le hδ1) n
      _ = Real.exp (δ ^ 2 * (n : ℝ) / 4) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hle : Real.exp (δ ^ 2 * (n : ℝ)) *
      (∑ b : Fin n → Bool, if τ * (n : ℝ) ≤ (boolWeight b : ℝ) then binProb n p b else 0) ≤
      Real.exp (δ ^ 2 * (n : ℝ) / 4) := hmarkov.trans (hmgf_shift ▸ hbound)
  have hpos := Real.exp_pos (δ ^ 2 * (n : ℝ))
  calc (∑ b : Fin n → Bool, if τ * (n : ℝ) ≤ (boolWeight b : ℝ) then binProb n p b else 0)
      ≤ Real.exp (δ ^ 2 * (n : ℝ) / 4) / Real.exp (δ ^ 2 * (n : ℝ)) :=
        (le_div_iff₀' hpos).mpr hle
    _ = Real.exp (-(3 / 4 : ℝ) * δ ^ 2 * (n : ℝ)) := by
        rw [← Real.exp_sub]; congr 1; ring

theorem binomial_hoeffding_lower {n : ℕ} {p δ τ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hτ : τ ≤ p - δ) :
    (∑ b : Fin n → Bool, if ¬(τ * (n : ℝ) ≤ (boolWeight b : ℝ)) then binProb n p b else 0) ≤
      Real.exp (-(3 / 4 : ℝ) * δ ^ 2 * (n : ℝ)) := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun b i => !(b i)
      invFun := fun b i => !(b i)
      left_inv := fun b => funext fun i => Bool.not_not (b i)
      right_inv := fun b => funext fun i => Bool.not_not (b i) }
  have hwt (b : Fin n → Bool) : (boolWeight (flip b) : ℝ) = (n : ℝ) - (boolWeight b : ℝ) := by
    have hcard : boolWeight (flip b) + boolWeight b = n := by
      simp only [boolWeight, flip, Equiv.coe_fn_mk]
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin n => (!b i) = true)
          (Finset.univ.filter fun i : Fin n => b i = true) := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h2] at h1
      have hunion : (Finset.univ.filter fun i : Fin n => (!b i) = true) ∪
          (Finset.univ.filter fun i : Fin n => b i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases b i <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcast : (boolWeight (flip b) : ℝ) + (boolWeight b : ℝ) = (n : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hprob (b : Fin n → Bool) : binProb n p b = binProb n (1 - p) (flip b) := by
    simp only [binProb, flip, Equiv.coe_fn_mk]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hbi : b i = true <;> simp [hbi]
  have hle :
      (∑ b : Fin n → Bool, if ¬(τ * (n : ℝ) ≤ (boolWeight b : ℝ)) then binProb n p b else 0) ≤
      ∑ b : Fin n → Bool,
        if (1 - τ) * (n : ℝ) ≤ (boolWeight (flip b) : ℝ) then
          binProb n (1 - p) (flip b) else 0 := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [hprob b, hwt b]
    by_cases h1 : τ * (n : ℝ) ≤ (boolWeight b : ℝ)
    · simp only [h1, not_true_eq_false, ↓reduceIte]
      split_ifs
      · exact binProb_nonneg (by linarith) (by linarith) (flip b)
      · exact le_rfl
    · have h2 : (1 - τ) * (n : ℝ) ≤ (n : ℝ) - (boolWeight b : ℝ) := by linarith
      simp [h1, h2]
  calc (∑ b : Fin n → Bool, if ¬(τ * (n : ℝ) ≤ (boolWeight b : ℝ)) then binProb n p b else 0)
      ≤ ∑ b : Fin n → Bool,
          if (1 - τ) * (n : ℝ) ≤ (boolWeight (flip b) : ℝ) then
            binProb n (1 - p) (flip b) else 0 := hle
    _ = ∑ b : Fin n → Bool,
          if (1 - τ) * (n : ℝ) ≤ (boolWeight b : ℝ) then binProb n (1 - p) b else 0 :=
        flip.sum_comp fun b =>
          if (1 - τ) * (n : ℝ) ≤ (boolWeight b : ℝ) then binProb n (1 - p) b else 0
    _ ≤ Real.exp (-(3 / 4 : ℝ) * δ ^ 2 * (n : ℝ)) :=
        binomial_hoeffding_upper (by linarith) (by linarith) hδ0 hδ1 (by linarith)

/-! ### Operator Antitonicity of Positive Definite Inverse and Quantum OR -/

private theorem cfc_le_cfc_of_le_st {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {f g : ℝ → ℝ}
    (hle : ∀ x ∈ spectrum ℝ A, f x ≤ g x) : cfc f A ≤ cfc g A := by
  rw [Matrix.le_iff, ← cfc_sub (hf := A.finite_real_spectrum.continuousOn _)
    (hg := A.finite_real_spectrum.continuousOn _) (a := A),
    hA.cfc_eq, Matrix.IsHermitian.cfc]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ _
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  have hi : hA.eigenvalues i ∈ spectrum ℝ A := by
    rw [hA.spectrum_real_eq_range_eigenvalues]; exact Set.mem_range_self i
  exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hle _ hi))

private theorem posDef_cfc_inv_eq_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : cfc (fun x : ℝ => x⁻¹) A = A⁻¹ := by
  have hmul : cfc (fun x : ℝ => x⁻¹) A * A = 1 := by
    have h1 : cfc (fun x : ℝ => x⁻¹) A * A = cfc (fun x : ℝ => x⁻¹ * x) A := by
      conv_lhs => arg 2; rw [← cfc_id' ℝ A (ha := hA.isHermitian.isSelfAdjoint)]
      rw [← cfc_mul (hf := A.finite_real_spectrum.continuousOn _)
        (hg := A.finite_real_spectrum.continuousOn _) (a := A)]
    rw [h1]
    have hcongr : cfc (fun x : ℝ => x⁻¹ * x) A = cfc (fun _ : ℝ => (1 : ℝ)) A := by
      refine cfc_congr fun x hx => ?_
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact inv_mul_cancel₀ (hA.eigenvalues_pos i).ne'
    rw [hcongr, cfc_const (1 : ℝ) A (ha := hA.isHermitian.isSelfAdjoint), map_one]
  exact (Matrix.inv_eq_left_inv hmul).symm

private theorem posDef_cfc_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : (cfc Real.sqrt A).PosDef := by
  rw [hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : U * Uᴴ = 1 :=
    congrArg Subtype.val (Unitary.mul_star_self hA.isHermitian.eigenvectorUnitary)
  have hU : U.det ≠ 0 := by
    have hdet := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  have hdiag : (Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ Real.sqrt ∘
      hA.isHermitian.eigenvalues)).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  have hinj : Function.Injective Uᴴ.mulVec := by
    have hdet' : Uᴴ.det ≠ 0 := by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hU
    exact Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det Uᴴ).mpr (isUnit_iff_ne_zero.mpr hdet'))
  simpa [U, Matrix.conjTranspose_conjTranspose, Matrix.star_eq_conjTranspose] using
    hdiag.conjTranspose_mul_mul_same hinj

/-- Operator antitonicity of matrix inversion on positive definite matrices:
if `0 < A ≤ B`, then `B⁻¹ ≤ A⁻¹`. -/
theorem posDef_inv_anti {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) (hle : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  set S : Matrix ι ι ℂ := cfc Real.sqrt B
  have hS : S.PosDef := posDef_cfc_sqrt hB
  have hSS : S * S = B := by
    have h1 : S * S = cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) B := by
      rw [← cfc_mul (hf := B.finite_real_spectrum.continuousOn _)
        (hg := B.finite_real_spectrum.continuousOn _) (a := B)]
    rw [h1]
    have hcongr : cfc (fun x : ℝ => Real.sqrt x * Real.sqrt x) B = cfc (fun x : ℝ => x) B := by
      refine cfc_congr fun x hx => ?_
      rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Real.mul_self_sqrt (hB.eigenvalues_pos i).le
    rw [hcongr, cfc_id' ℝ B (ha := hB.isHermitian.isSelfAdjoint)]
  have hS_unit : IsUnit S := by
    have hdet := congrArg Matrix.det hSS
    rw [Matrix.det_mul] at hdet
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0; rw [h0, zero_mul] at hdet
    exact ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit).ne_zero hdet.symm
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)
  have hSinv_H : (S⁻¹)ᴴ = S⁻¹ := hS.inv.isHermitian.eq
  have hSinv_inj : Function.Injective S⁻¹.mulVec := by
    have hunit : IsUnit S⁻¹ := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      have hd := congrArg Matrix.det hS_inv_mul
      rw [Matrix.det_mul, Matrix.det_one] at hd
      exact left_ne_zero_of_mul_eq_one hd
    exact Matrix.mulVec_injective_of_isUnit hunit
  set C : Matrix ι ι ℂ := S⁻¹ * A * S⁻¹
  have hC_pd : C.PosDef := by
    have := hA.conjTranspose_mul_mul_same hSinv_inj
    rwa [hSinv_H] at this
  have hC_le_one : C ≤ 1 := by
    rw [Matrix.le_iff] at hle ⊢
    have hsub : (1 : Matrix ι ι ℂ) - C = S⁻¹ * (B - A) * S⁻¹ := by
      calc (1 : Matrix ι ι ℂ) - C
          = S⁻¹ * (S * S) * S⁻¹ - S⁻¹ * A * S⁻¹ := by
            rw [← Matrix.mul_assoc, hS_inv_mul, Matrix.one_mul, hS_mul_inv]
        _ = S⁻¹ * B * S⁻¹ - S⁻¹ * A * S⁻¹ := by rw [hSS]
        _ = S⁻¹ * (B - A) * S⁻¹ := by simp [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    have := hle.conjTranspose_mul_mul_same S⁻¹
    rwa [hSinv_H] at this
  have hC_eig_le (i : ι) : hC_pd.isHermitian.eigenvalues i ≤ 1 := by
    have hdot1 : star (hC_pd.isHermitian.eigenvectorBasis i : ι → ℂ) ⬝ᵥ
        (hC_pd.isHermitian.eigenvectorBasis i : ι → ℂ) = 1 := by
      have hsq : ‖(hC_pd.isHermitian.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
        rw [hC_pd.isHermitian.eigenvectorBasis.orthonormal.1 i]; norm_num
      have hsum := EuclideanSpace.norm_sq_eq (hC_pd.isHermitian.eigenvectorBasis i)
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      exact_mod_cast
        (by linarith : ∑ j : ι, ‖(hC_pd.isHermitian.eigenvectorBasis i).ofLp j‖ ^ 2 = 1)
    have hCv := hC_pd.isHermitian.mulVec_eigenvectorBasis i
    have hq := (Matrix.le_iff.mp hC_le_one).dotProduct_mulVec_nonneg
      (hC_pd.isHermitian.eigenvectorBasis i : ι → ℂ)
    simp only [sub_mulVec, one_mulVec, hCv, dotProduct_sub, dotProduct_smul, hdot1,
      Complex.real_smul, mul_one] at hq
    have hre := (Complex.nonneg_iff.mp hq).1
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hone_le_Cinv : (1 : Matrix ι ι ℂ) ≤ C⁻¹ := by
    rw [← posDef_cfc_inv_eq_inv hC_pd]
    have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) C := by
      rw [cfc_const (1 : ℝ) C (ha := hC_pd.isHermitian.isSelfAdjoint), map_one]
    rw [h1]
    refine cfc_le_cfc_of_le_st hC_pd.isHermitian fun x hx => ?_
    rw [hC_pd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (one_le_inv₀ (hC_pd.eigenvalues_pos i)).mpr (hC_eig_le i)
  have hAinv_eq : A⁻¹ = S⁻¹ * C⁻¹ * S⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    have hC_mul : C⁻¹ * C = 1 :=
      Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC_pd.isUnit)
    calc (S⁻¹ * C⁻¹ * S⁻¹) * A
        = (S⁻¹ * C⁻¹ * S⁻¹) * A * (S⁻¹ * S) := by rw [hS_inv_mul, Matrix.mul_one]
      _ = S⁻¹ * (C⁻¹ * (S⁻¹ * A * S⁻¹)) * S := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (C⁻¹ * C) * S := rfl
      _ = S⁻¹ * S := by rw [hC_mul, Matrix.mul_one]
      _ = 1 := hS_inv_mul
  have hBinv_eq : B⁻¹ = S⁻¹ * 1 * S⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.mul_one, ← hSS, ← Matrix.mul_assoc, Matrix.mul_assoc S⁻¹ S⁻¹ S, hS_inv_mul,
      Matrix.mul_one, hS_inv_mul]
  rw [Matrix.le_iff] at hone_le_Cinv ⊢
  rw [hAinv_eq, hBinv_eq]
  have hsub : S⁻¹ * C⁻¹ * S⁻¹ - S⁻¹ * 1 * S⁻¹ = S⁻¹ * (C⁻¹ - 1) * S⁻¹ := by
    simp [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  have := hone_le_Cinv.conjTranspose_mul_mul_same S⁻¹
  rwa [hSinv_H] at this

private theorem posSemidef_one_add_posDef {ι : Type*} [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : (1 + X).PosDef :=
  Matrix.PosDef.one.add_posSemidef hX

/-- Exact Quantum OR effect `Λ = I - (I + ∑_{k ∈ S} G_k)⁻¹` for a family of POVM effects
`0 ≤ G_k ≤ I`. -/
noncomputable def quantumOREffect {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (G : κ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  1 - (1 + ∑ k ∈ S, G k)⁻¹

theorem quantumOREffect_posSemidef_le_one {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (G : κ → Matrix ι ι ℂ) (hG0 : ∀ k ∈ S, (G k).PosSemidef) :
    (quantumOREffect S G).PosSemidef ∧ quantumOREffect S G ≤ 1 := by
  set X : Matrix ι ι ℂ := ∑ k ∈ S, G k
  have hX : X.PosSemidef := by
    classical
    induction S using Finset.induction with
    | empty => simpa [X] using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      simp only [X, Finset.sum_insert ha]
      exact (hG0 a (Finset.mem_insert_self a s)).add
        (ih fun k hk => hG0 k (Finset.mem_insert_of_mem hk))
  have h1X : (1 + X).PosDef := posSemidef_one_add_posDef hX
  have hle1 : (1 + X)⁻¹ ≤ (1 : Matrix ι ι ℂ) := by
    have h1le : (1 : Matrix ι ι ℂ) ≤ 1 + X := by
      rw [Matrix.le_iff]; simpa using hX
    simpa using posDef_inv_anti Matrix.PosDef.one h1X h1le
  refine ⟨?_, ?_⟩
  · exact Matrix.le_iff.mp hle1
  · rw [Matrix.le_iff]
    have : (1 : Matrix ι ι ℂ) - quantumOREffect S G = (1 + X)⁻¹ := by
      simp [quantumOREffect, X]
    rw [this]
    exact h1X.inv.posSemidef

theorem quantumOREffect_le_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (G : κ → Matrix ι ι ℂ) (hG0 : ∀ k ∈ S, (G k).PosSemidef) :
    quantumOREffect S G ≤ ∑ k ∈ S, G k := by
  set X : Matrix ι ι ℂ := ∑ k ∈ S, G k
  have hX : X.PosSemidef := by
    classical
    induction S using Finset.induction with
    | empty => simpa [X] using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      simp only [X, Finset.sum_insert ha]
      exact (hG0 a (Finset.mem_insert_self a s)).add
        (ih fun k hk => hG0 k (Finset.mem_insert_of_mem hk))
  have hXsa : IsSelfAdjoint X := hX.isHermitian.isSelfAdjoint
  have h1X : (1 + X).PosDef := posSemidef_one_add_posDef hX
  have hinv_eq : (1 + X)⁻¹ = cfc (fun x : ℝ => (1 + x)⁻¹) X := by
    rw [← posDef_cfc_inv_eq_inv h1X]
    have h1X_cfc : 1 + X = cfc (fun x : ℝ => 1 + x) X := by
      rw [cfc_add (hf := X.finite_real_spectrum.continuousOn _)
        (hg := X.finite_real_spectrum.continuousOn _) (a := X),
        cfc_const (1 : ℝ) X (ha := hXsa), map_one, cfc_id' ℝ X (ha := hXsa)]
    rw [h1X_cfc, ← cfc_comp (g := fun y : ℝ => y⁻¹) (f := fun x : ℝ => 1 + x)
      (hg := (X.finite_real_spectrum.image (fun x : ℝ => 1 + x)).continuousOn _)
      (hf := X.finite_real_spectrum.continuousOn _) (a := X) (ha := hXsa)]
    rfl
  have hLambda_cfc : quantumOREffect S G = cfc (fun x : ℝ => 1 - (1 + x)⁻¹) X := by
    rw [quantumOREffect, hinv_eq,
      cfc_sub (hf := X.finite_real_spectrum.continuousOn _)
        (hg := X.finite_real_spectrum.continuousOn _) (a := X),
      cfc_const (1 : ℝ) X (ha := hXsa), map_one]
  rw [hLambda_cfc]
  conv_rhs => rw [← cfc_id' ℝ X (ha := hXsa)]
  refine cfc_le_cfc_of_le_st hX.isHermitian fun x hx => ?_
  rw [hX.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hx0 : 0 ≤ hX.isHermitian.eigenvalues i := hX.eigenvalues_nonneg i
  have hpos : 0 < 1 + hX.isHermitian.eigenvalues i := by linarith
  have h1 : 1 - (1 + hX.isHermitian.eigenvalues i)⁻¹ =
      hX.isHermitian.eigenvalues i / (1 + hX.isHermitian.eigenvalues i) := by
    field_simp [hpos.ne']; ring
  rw [h1, div_le_iff₀ hpos]
  nlinarith

theorem half_le_quantumOREffect {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset κ) (G : κ → Matrix ι ι ℂ) (hG0 : ∀ k ∈ S, (G k).PosSemidef)
    {k : κ} (hk : k ∈ S) (hGk1 : G k ≤ 1) :
    ((1 / 2 : ℝ) : ℂ) • G k ≤ quantumOREffect S G := by
  classical
  have hsum_psd : ∀ s : Finset κ, (∀ j ∈ s, (G j).PosSemidef) → (∑ j ∈ s, G j).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact (hs a (Finset.mem_insert_self a s)).add
        (ih fun j hj => hs j (Finset.mem_insert_of_mem hj))
  have hsum_ge : G k ≤ ∑ j ∈ S, G j := by
    rw [Matrix.le_iff]
    have hdiff : (∑ j ∈ S, G j) - G k = ∑ j ∈ S.erase k, G j := by
      rw [← Finset.add_sum_erase S G hk]; abel
    rw [hdiff]
    exact hsum_psd (S.erase k) fun j hj => hG0 j (Finset.mem_of_mem_erase hj)
  have hX : (∑ j ∈ S, G j).PosSemidef := hsum_psd S hG0
  have hGk := hG0 k hk
  have hGksa : IsSelfAdjoint (G k) := hGk.isHermitian.isSelfAdjoint
  have h1Gk : (1 + G k).PosDef := posSemidef_one_add_posDef hGk
  have h1X : (1 + ∑ j ∈ S, G j).PosDef := posSemidef_one_add_posDef hX
  have hinv_le : (1 + ∑ j ∈ S, G j)⁻¹ ≤ (1 + G k)⁻¹ := by
    refine posDef_inv_anti h1Gk h1X ?_
    rw [Matrix.le_iff] at hsum_ge ⊢
    simpa [add_sub_add_left_eq_sub] using hsum_ge
  have hstep1 : 1 - (1 + G k)⁻¹ ≤ quantumOREffect S G := by
    rw [quantumOREffect, Matrix.le_iff] at *
    have h : (1 - (1 + ∑ j ∈ S, G j)⁻¹) - (1 - (1 + G k)⁻¹) =
        (1 + G k)⁻¹ - (1 + ∑ j ∈ S, G j)⁻¹ := by abel
    rw [h]
    exact Matrix.le_iff.mp hinv_le
  have hstep0 : ((1 / 2 : ℝ) : ℂ) • G k ≤ 1 - (1 + G k)⁻¹ := by
    have hinv_eq : (1 + G k)⁻¹ = cfc (fun x : ℝ => (1 + x)⁻¹) (G k) := by
      rw [← posDef_cfc_inv_eq_inv h1Gk]
      have hcfc : 1 + G k = cfc (fun x : ℝ => 1 + x) (G k) := by
        rw [cfc_add (hf := (G k).finite_real_spectrum.continuousOn _)
          (hg := (G k).finite_real_spectrum.continuousOn _) (a := G k),
          cfc_const (1 : ℝ) (G k) (ha := hGksa), map_one, cfc_id' ℝ (G k) (ha := hGksa)]
      rw [hcfc, ← cfc_comp (g := fun y : ℝ => y⁻¹) (f := fun x : ℝ => 1 + x)
        (hg := ((G k).finite_real_spectrum.image (fun x : ℝ => 1 + x)).continuousOn _)
        (hf := (G k).finite_real_spectrum.continuousOn _) (a := G k) (ha := hGksa)]
      rfl
    have hrhs_cfc : 1 - (1 + G k)⁻¹ = cfc (fun x : ℝ => 1 - (1 + x)⁻¹) (G k) := by
      rw [hinv_eq,
        cfc_sub (hf := (G k).finite_real_spectrum.continuousOn _)
          (hg := (G k).finite_real_spectrum.continuousOn _) (a := G k),
        cfc_const (1 : ℝ) (G k) (ha := hGksa), map_one]
    have hlhs_cfc : ((1 / 2 : ℝ) : ℂ) • G k = cfc (fun x : ℝ => (1 / 2 : ℝ) * x) (G k) := by
      have h := cfc_const_mul (1 / 2 : ℝ) (id : ℝ → ℝ) (G k)
        ((G k).finite_real_spectrum.continuousOn _)
      simp only [id_eq] at h
      rw [cfc_id' ℝ (G k) (ha := hGksa)] at h
      have hrc : ((1 / 2 : ℝ) : ℂ) • G k = (1 / 2 : ℝ) • G k := by
        ext i j; simp [Complex.real_smul]
      exact hrc.trans h.symm
    rw [hlhs_cfc, hrhs_cfc]
    refine cfc_le_cfc_of_le_st hGk.isHermitian fun x hx => ?_
    rw [hGk.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hx0 : 0 ≤ hGk.isHermitian.eigenvalues i := hGk.eigenvalues_nonneg i
    have hx1 : hGk.isHermitian.eigenvalues i ≤ 1 := by
      have hdot1 : star (hGk.isHermitian.eigenvectorBasis i : ι → ℂ) ⬝ᵥ
          (hGk.isHermitian.eigenvectorBasis i : ι → ℂ) = 1 := by
        have hsq : ‖(hGk.isHermitian.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ ^ 2 = 1 := by
          rw [hGk.isHermitian.eigenvectorBasis.orthonormal.1 i]; norm_num
        have hsum := EuclideanSpace.norm_sq_eq (hGk.isHermitian.eigenvectorBasis i)
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
        exact_mod_cast
          (by linarith : ∑ j : ι, ‖(hGk.isHermitian.eigenvectorBasis i).ofLp j‖ ^ 2 = 1)
      have hGv := hGk.isHermitian.mulVec_eigenvectorBasis i
      have hq := (Matrix.le_iff.mp hGk1).dotProduct_mulVec_nonneg
        (hGk.isHermitian.eigenvectorBasis i : ι → ℂ)
      simp only [sub_mulVec, one_mulVec, hGv, dotProduct_sub, dotProduct_smul, hdot1,
        Complex.real_smul, mul_one] at hq
      have hre := (Complex.nonneg_iff.mp hq).1
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
      linarith
    have hpos : 0 < 1 + hGk.isHermitian.eigenvalues i := by linarith
    have h1 : 1 - (1 + hGk.isHermitian.eigenvalues i)⁻¹ =
        hGk.isHermitian.eigenvalues i / (1 + hGk.isHermitian.eigenvalues i) := by
      field_simp [hpos.ne']; ring
    rw [h1, le_div_iff₀ hpos]
    nlinarith
  exact hstep0.trans hstep1

/-! ### POVM Building Blocks and Adaptive Fresh-Copy Product POVMs -/

/-- Binary POVM `{E, I - E}` associated with a Hermitian effect `0 ≤ E ≤ I`. -/
def binaryPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) : POVM Bool ι where
  effect b := if b then E else 1 - E
  posSemidef b := by
    cases b with
    | true => simpa using h0
    | false => simpa using Matrix.le_iff.mp h1
  sum_effect := by
    rw [Fintype.sum_bool]
    simp

theorem trace_re_effect_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E ρ : Matrix ι ι ℂ} (hE0 : E.PosSemidef) (hE1 : E ≤ 1) (hρ : IsDensityMatrix ρ) :
    0 ≤ (E * ρ).trace.re ∧ (E * ρ).trace.re ≤ 1 := by
  have h1 : 0 ≤ (E * ρ).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg hE0 hρ.posSemidef)).1
  have h2 : 0 ≤ ((1 - E) * ρ).trace.re :=
    (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg (Matrix.le_iff.mp hE1)
      hρ.posSemidef)).1
  have hsub : ((1 - E) * ρ).trace.re = 1 - (E * ρ).trace.re := by
    rw [sub_mul, one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
  exact ⟨h1, by linarith⟩

theorem trace_re_mul_le_of_le {ι : Type*} [Fintype ι]
    {A B ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hle : A ≤ B) :
    (A * ρ).trace.re ≤ (B * ρ).trace.re := by
  have hnn := (Complex.nonneg_iff.mp
    (Matrix.PosSemidef.trace_mul_nonneg (Matrix.le_iff.mp hle) hρ)).1
  rw [sub_mul, trace_sub, Complex.sub_re] at hnn
  linarith

/-- `B`-copy threshold POVM effect accepting when at least `τ * B` copies of `E` accept. -/
noncomputable def thresholdEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) (τ : ℝ) :
    Matrix (Fin B → ι) (Fin B → ι) ℂ :=
  ∑ b : Fin B → Bool,
    if τ * (B : ℝ) ≤ (boolWeight b : ℝ) then
      (tensorPowerPOVM B (fun _ => binaryPOVM E h0 h1)).effect b
    else 0

theorem thresholdEffect_posSemidef_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) (τ : ℝ) :
    (thresholdEffect B E h0 h1 τ).PosSemidef ∧ thresholdEffect B E h0 h1 τ ≤ 1 := by
  let P := tensorPowerPOVM B (fun _ => binaryPOVM E h0 h1)
  have hsum_psd : ∀ s : Finset (Fin B → Bool), (∑ b ∈ s, P.effect b).PosSemidef := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (P.posSemidef a).add ih
  have heq : thresholdEffect B E h0 h1 τ =
      ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => τ * (B : ℝ) ≤ (boolWeight b : ℝ)),
        P.effect b := by
    simp [thresholdEffect, P, Finset.sum_filter]
  have hcomp : (1 : Matrix (Fin B → ι) (Fin B → ι) ℂ) - thresholdEffect B E h0 h1 τ =
      ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ¬(τ * (B : ℝ) ≤ (boolWeight b : ℝ))),
        P.effect b := by
    rw [← P.sum_effect, heq]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Fin B → Bool => τ * (B : ℝ) ≤ (boolWeight b : ℝ)) (fun b => P.effect b)
    have : (∑ b : Fin B → Bool, P.effect b) -
        ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => τ * (B : ℝ) ≤ (boolWeight b : ℝ)),
          P.effect b =
        ∑ b ∈ Finset.univ.filter (fun b : Fin B → Bool => ¬(τ * (B : ℝ) ≤ (boolWeight b : ℝ))),
          P.effect b := by
      rw [← hsplit]; abel
    exact this
  exact ⟨heq ▸ hsum_psd _, by rw [Matrix.le_iff, hcomp]; exact hsum_psd _⟩

theorem trace_re_thresholdEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) (τ : ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (thresholdEffect B E h0 h1 τ * tensorPowerMatrix B ρ).trace.re =
      ∑ b : Fin B → Bool,
        if τ * (B : ℝ) ≤ (boolWeight b : ℝ) then binProb B (E * ρ).trace.re b else 0 := by
  let P := tensorPowerPOVM B (fun _ => binaryPOVM E h0 h1)
  have hP (b : Fin B → Bool) :
      P.densityProb (tensorPowerMatrix B ρ) b = binProb B (E * ρ).trace.re b := by
    rw [tensorPowerPOVM_densityProb B _ hρ.posSemidef b, binProb]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i with
    | true => simp [POVM.densityProb, binaryPOVM]
    | false =>
      simp only [POVM.densityProb, binaryPOVM, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul,
        trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
  simp only [thresholdEffect, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · exact hP b
  · simp

/-- `L`-copy threshold-majority binary POVM accepting when at least `τ * L` trials accept. -/
noncomputable def majorityPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) (τ : ℝ) :
    POVM Bool (Fin L → ι) :=
  (tensorPowerPOVM L (fun _ => binaryPOVM E h0 h1)).map
    fun b => decide (τ * (L : ℝ) ≤ (boolWeight b : ℝ))

theorem majorityPOVM_densityProb_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) (τ : ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (majorityPOVM L E h0 h1 τ).densityProb (tensorPowerMatrix L ρ) true =
      ∑ b : Fin L → Bool,
        if τ * (L : ℝ) ≤ (boolWeight b : ℝ) then binProb L (E * ρ).trace.re b else 0 := by
  let P := tensorPowerPOVM L (fun _ => binaryPOVM E h0 h1)
  have hP (b : Fin L → Bool) :
      P.densityProb (tensorPowerMatrix L ρ) b = binProb L (E * ρ).trace.re b := by
    rw [tensorPowerPOVM_densityProb L _ hρ.posSemidef b, binProb]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i with
    | true => simp [POVM.densityProb, binaryPOVM]
    | false =>
      simp only [POVM.densityProb, binaryPOVM, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul,
        trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
  simp only [majorityPOVM, POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum,
    Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : τ * (L : ℝ) ≤ (boolWeight b : ℝ)
  · simp only [hb, decide_true, ↓reduceIte]
    exact hP b
  · simp [hb]

theorem majorityPOVM_densityProb_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) (E : Matrix ι ι ℂ) (h0 : E.PosSemidef) (h1 : E ≤ 1) (τ : ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (majorityPOVM L E h0 h1 τ).densityProb (tensorPowerMatrix L ρ) false =
      ∑ b : Fin L → Bool,
        if ¬(τ * (L : ℝ) ≤ (boolWeight b : ℝ)) then binProb L (E * ρ).trace.re b else 0 := by
  let P := tensorPowerPOVM L (fun _ => binaryPOVM E h0 h1)
  have hP (b : Fin L → Bool) :
      P.densityProb (tensorPowerMatrix L ρ) b = binProb L (E * ρ).trace.re b := by
    rw [tensorPowerPOVM_densityProb L _ hρ.posSemidef b, binProb]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i with
    | true => simp [POVM.densityProb, binaryPOVM]
    | false =>
      simp only [POVM.densityProb, binaryPOVM, Bool.false_eq_true, ↓reduceIte, sub_mul, one_mul,
        trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
  simp only [majorityPOVM, POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum,
    Complex.re_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : τ * (L : ℝ) ≤ (boolWeight b : ℝ)
  · simp [hb]
  · simp only [hb, decide_false, ↓reduceIte]
    exact hP b

/-- Reindex a POVM along a Hilbert-space basis equivalence `e : ι ≃ κ`. -/
def reindexPOVM {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : POVM α ι) : POVM α κ where
  effect a := Matrix.reindex e e (M.effect a)
  posSemidef a := (M.posSemidef a).submatrix e.symm
  sum_effect := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have h := congrFun (congrFun M.sum_effect (e.symm x)) (e.symm y)
    simpa [Matrix.sum_apply, Matrix.one_apply] using h

theorem reindexPOVM_densityProb {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (M : POVM α ι) (ρ : Matrix ι ι ℂ) (a : α) :
    (reindexPOVM e M).densityProb (Matrix.reindex e e ρ) a = M.densityProb ρ a := by
  simp only [POVM.densityProb, reindexPOVM]
  have hmul : Matrix.reindex e e (M.effect a) * Matrix.reindex e e ρ =
      Matrix.reindex e e (M.effect a * ρ) := by
    let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
    change F (M.effect a) * F ρ = F (M.effect a * ρ)
    exact (map_mul F _ _).symm
  rw [hmul]
  have htr : (Matrix.reindex e e (M.effect a * ρ)).trace = (M.effect a * ρ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact e.symm.sum_comp fun i : ι => (M.effect a * ρ) i i
  rw [htr]

/-- Equivalence reshaping `a * b` copies `(Fin (a * b) → ι)` into `a` blocks of `b` copies. -/
def prodFinEquiv (a b : ℕ) (ι : Type*) : (Fin (a * b) → ι) ≃ (Fin a → Fin b → ι) where
  toFun x i j := x ⟨i.1 * b + j.1, by
    have hi := i.2; have hj := j.2
    have : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
    nlinarith⟩
  invFun f r :=
    if hb : b = 0 then False.elim (by rw [hb, mul_zero] at r; exact Fin.elim0 r)
    else
      have hbpos : 0 < b := Nat.pos_of_ne_zero hb
      f ⟨r.1 / b, (Nat.div_lt_iff_lt_mul hbpos).mpr r.2⟩ ⟨r.1 % b, Nat.mod_lt r.1 hbpos⟩
  left_inv x := by
    funext r
    by_cases hb : b = 0
    · exfalso; rw [hb, mul_zero] at r; exact Fin.elim0 r
    · simp only [hb, ↓reduceDIte]
      congr 1; exact Fin.ext (Nat.div_add_mod' r.1 b)
  right_inv f := by
    funext i j
    have hb : b ≠ 0 := by intro h; rw [h] at j; exact Fin.elim0 j
    simp only [hb, ↓reduceDIte]
    have hpos : 0 < b := Nat.pos_of_ne_zero hb
    have hdiv : (i.1 * b + j.1) / b = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt j.2, zero_add]
    have hmod : (i.1 * b + j.1) % b = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    congr 1 <;> exact Fin.ext (by assumption)

theorem reindex_tensorPowerMatrix_mul {ι : Type*} (a b : ℕ) (ρ : Matrix ι ι ℂ) :
    Matrix.reindex (prodFinEquiv a b ι) (prodFinEquiv a b ι) (tensorPowerMatrix (a * b) ρ) =
      tensorPowerMatrix a (tensorPowerMatrix b ρ) := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPowerMatrix_apply]
  let e : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  rw [← Fintype.prod_prod_type', ← e.prod_comp]
  refine Finset.prod_congr rfl fun ⟨i, j⟩ _ => ?_
  have hidx : e (i, j) = ⟨i.1 * b + j.1, by
      have hi := i.2; have hj := j.2
      have : (i.1 + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
      nlinarith⟩ := by
    apply Fin.ext; simp [e, finProdFinEquiv]; ring
  have he : (prodFinEquiv a b ι).symm x (e (i, j)) = x i j := by
    rw [hidx]
    exact congrFun (congrFun ((prodFinEquiv a b ι).apply_symm_apply x) i) j
  have he' : (prodFinEquiv a b ι).symm y (e (i, j)) = y i j := by
    rw [hidx]
    exact congrFun (congrFun ((prodFinEquiv a b ι).apply_symm_apply y) i) j
  exact congrArg₂ ρ he he'

/-- Prefix restriction of a sequence `w : Fin N → Bool` to its first `s` entries. -/
def prefixBits {N : ℕ} (w : Fin N → Bool) (s : Fin N) : Fin s.1 → Bool :=
  fun i => w ⟨i.1, Nat.lt_trans i.2 s.2⟩

theorem prefixBits_apply {N : ℕ} (w : Fin N → Bool) (s : Fin N) (i : Fin s.1) :
    prefixBits w s i = w ⟨i.1, Nat.lt_trans i.2 s.2⟩ := by rfl

/-- Adaptive fresh-copy product POVM on `N` blocks of `ι`: stage `s` chooses a binary POVM
depending on the outcomes `Fin s → Bool` of all earlier stages. -/
noncomputable def adaptivePOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (stage : (s : Fin N) → (Fin s.1 → Bool) → POVM Bool ι) :
    POVM (Fin N → Bool) (Fin N → ι) where
  effect w := (tensorPowerPOVM N (fun s => stage s (prefixBits w s))).effect w
  posSemidef w := (tensorPowerPOVM N (fun s => stage s (prefixBits w s))).posSemidef w
  sum_effect := by
    induction N with
    | zero =>
      ext x y
      have hxy : x = y := Subsingleton.elim x y
      simp [Matrix.sum_apply, tensorPowerPOVM_effect_apply, Matrix.one_apply, hxy]
    | succ N ih =>
      let stageInit : (s : Fin N) → (Fin s.1 → Bool) → POVM Bool ι :=
        fun s hist => stage s.castSucc hist
      have hih := ih stageInit
      ext x y
      let ew : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool :=
        { toFun := fun w => (fun s => w s.castSucc, w (Fin.last N))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun w => Fin.snoc_init_self w
          right_inv := fun p => by
            ext i
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last] }
      simp only [Matrix.sum_apply, Matrix.one_apply]
      rw [← ew.symm.sum_comp, Fintype.sum_prod_type]
      have hsnoc (p : (Fin N → Bool) × Bool) : ew.symm p = Fin.snoc p.1 p.2 := rfl
      have hterm (w0 : Fin N → Bool) (b : Bool) :
          (tensorPowerPOVM (N + 1)
              (fun s => stage s (prefixBits (ew.symm (w0, b)) s))).effect (ew.symm (w0, b)) x y =
            (tensorPowerPOVM N (fun s => stageInit s (prefixBits w0 s))).effect w0
                (fun s => x s.castSucc) (fun s => y s.castSucc) *
              (stage (Fin.last N) w0).effect b (x (Fin.last N)) (y (Fin.last N)) := by
        simp only [tensorPowerPOVM_effect_apply, Fin.prod_univ_castSucc, hsnoc]
        congr 1
        · refine Finset.prod_congr rfl fun s _ => ?_
          have hp : prefixBits (Fin.snoc w0 b) s.castSucc = prefixBits w0 s := by
            funext i
            simp only [prefixBits, Fin.val_castSucc]
            exact Fin.snoc_castSucc (α := fun _ => Bool) b w0 ⟨i.1, Nat.lt_trans i.2 s.2⟩
          rw [hp, Fin.snoc_castSucc]
        · have hp : prefixBits (Fin.snoc w0 b) (Fin.last N) = w0 := by
            funext i
            simp only [prefixBits]
            exact Fin.snoc_castSucc (α := fun _ => Bool) b w0 i
          rw [hp, Fin.snoc_last]
      simp_rw [hterm]
      have hlast (w0 : Fin N → Bool) :
          (∑ b : Bool, (stage (Fin.last N) w0).effect b (x (Fin.last N)) (y (Fin.last N))) =
            if x (Fin.last N) = y (Fin.last N) then 1 else 0 := by
        have h := congrFun (congrFun (stage (Fin.last N) w0).sum_effect (x (Fin.last N)))
          (y (Fin.last N))
        simpa [Matrix.sum_apply, Matrix.one_apply] using h
      simp_rw [← Finset.mul_sum, hlast]
      rw [← Finset.sum_mul]
      have hinit := congrFun (congrFun hih (fun s => x s.castSucc)) (fun s => y s.castSucc)
      simp only [Matrix.sum_apply, Matrix.one_apply] at hinit
      rw [hinit]
      by_cases hxy : x = y
      · subst hxy; simp
      · rw [ite_eq_right hxy]
        by_cases hlastEq : x (Fin.last N) = y (Fin.last N)
        · have hne : (fun s : Fin N => x s.castSucc) ≠ (fun s : Fin N => y s.castSucc) := by
            intro h
            apply hxy
            funext i
            refine Fin.lastCases hlastEq (fun j => congrFun h j) i
          simp [hne, hlastEq]
        · simp [hlastEq]

theorem adaptivePOVM_densityProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (stage : (s : Fin N) → (Fin s.1 → Bool) → POVM Bool ι)
    {τ : Matrix ι ι ℂ} (hτ : τ.PosSemidef) (w : Fin N → Bool) :
    (adaptivePOVM N stage).densityProb (tensorPowerMatrix N τ) w =
      ∏ s : Fin N, (stage s (prefixBits w s)).densityProb τ (w s) :=
  tensorPowerPOVM_densityProb N (fun s => stage s (prefixBits w s)) hτ w

theorem adaptivePOVM_union_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (stage : (s : Fin N) → (Fin s.1 → Bool) → POVM Bool ι)
    (bad : (s : Fin N) → (Fin s.1 → Bool) → Bool → Prop)
    [∀ s hist b, Decidable (bad s hist b)]
    {τ : Matrix ι ι ℂ} (hτ : IsDensityMatrix τ) {δ : ℝ}
    (hbad : ∀ (s : Fin N) (hist : Fin s.1 → Bool),
      (∑ b : Bool, if bad s hist b then (stage s hist).densityProb τ b else 0) ≤ δ) :
    (∑ w : Fin N → Bool,
      if ∃ s : Fin N, bad s (prefixBits w s) (w s) then
        (adaptivePOVM N stage).densityProb (tensorPowerMatrix N τ) w
      else 0) ≤ (N : ℝ) * δ := by
  induction N with
  | zero => simp
  | succ N ih =>
    let stageInit : (s : Fin N) → (Fin s.1 → Bool) → POVM Bool ι :=
      fun s hist => stage s.castSucc hist
    let badInit : (s : Fin N) → (Fin s.1 → Bool) → Bool → Prop :=
      fun s hist b => bad s.castSucc hist b
    have hih := ih stageInit badInit (fun s hist => hbad s.castSucc hist)
    let ew : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool :=
      { toFun := fun w => (fun s => w s.castSucc, w (Fin.last N))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => Fin.snoc_init_self w
        right_inv := fun p => by
          ext i
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last] }
    rw [← ew.symm.sum_comp, Fintype.sum_prod_type]
    have hsnoc (p : (Fin N → Bool) × Bool) : ew.symm p = Fin.snoc p.1 p.2 := rfl
    have hprob (w0 : Fin N → Bool) (b : Bool) :
        (adaptivePOVM (N + 1) stage).densityProb (tensorPowerMatrix (N + 1) τ) (ew.symm (w0, b)) =
          (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
            (stage (Fin.last N) w0).densityProb τ b := by
      rw [adaptivePOVM_densityProb (N + 1) stage hτ.posSemidef,
        adaptivePOVM_densityProb N stageInit hτ.posSemidef, Fin.prod_univ_castSucc, hsnoc]
      congr 1
      · refine Finset.prod_congr rfl fun s _ => ?_
        have hp : prefixBits (Fin.snoc w0 b) s.castSucc = prefixBits w0 s := by
          funext i
          simp only [prefixBits, Fin.val_castSucc]
          exact Fin.snoc_castSucc (α := fun _ => Bool) b w0 ⟨i.1, Nat.lt_trans i.2 s.2⟩
        rw [hp, Fin.snoc_castSucc]
      · have hp : prefixBits (Fin.snoc w0 b) (Fin.last N) = w0 := by
          funext i
          simp only [prefixBits]
          exact Fin.snoc_castSucc (α := fun _ => Bool) b w0 i
        rw [hp, Fin.snoc_last]
    have hstep (w0 : Fin N → Bool) :
        (∑ b : Bool,
          if ∃ s : Fin (N + 1), bad s (prefixBits (ew.symm (w0, b)) s) (ew.symm (w0, b) s) then
            (adaptivePOVM (N + 1) stage).densityProb (tensorPowerMatrix (N + 1) τ) (ew.symm (w0, b))
          else 0) ≤
        (if ∃ s : Fin N, badInit s (prefixBits w0 s) (w0 s) then
          (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 else 0) +
        (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 * δ := by
      have hp0_nn : 0 ≤ (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 :=
        POVM.densityProb_nonneg _ (tensorPowerMatrix_posSemidef N hτ.posSemidef) w0
      have hterm_le (b : Bool) :
          (if ∃ s : Fin (N + 1), bad s (prefixBits (ew.symm (w0, b)) s) (ew.symm (w0, b) s) then
            (adaptivePOVM (N + 1) stage).densityProb (tensorPowerMatrix (N + 1) τ) (ew.symm (w0, b))
          else 0) ≤
          (if ∃ s : Fin N, badInit s (prefixBits w0 s) (w0 s) then
            (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
              (stage (Fin.last N) w0).densityProb τ b
          else 0) +
          (if bad (Fin.last N) w0 b then
            (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
              (stage (Fin.last N) w0).densityProb τ b
          else 0) := by
        rw [hprob w0 b]
        have hb_nn : 0 ≤ (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
            (stage (Fin.last N) w0).densityProb τ b :=
          mul_nonneg hp0_nn (POVM.densityProb_nonneg _ hτ.posSemidef b)
        split_ifs with h1 h2 h3 h4
        · linarith
        · linarith
        · linarith
        · exfalso
          obtain ⟨s, hs⟩ := h1
          refine Fin.lastCases (fun hs' => h4 ?_) (fun j hs' => h2 ⟨j, ?_⟩) s hs
          · have hp : prefixBits (ew.symm (w0, b)) (Fin.last N) = w0 := by
              funext i; simp only [prefixBits, hsnoc]
              exact Fin.snoc_castSucc (α := fun _ => Bool) b w0 i
            have hw : ew.symm (w0, b) (Fin.last N) = b := by rw [hsnoc, Fin.snoc_last]
            rwa [hp, hw] at hs'
          · have hp : prefixBits (ew.symm (w0, b)) j.castSucc = prefixBits w0 j := by
              funext i; simp only [prefixBits, hsnoc, Fin.val_castSucc]
              exact Fin.snoc_castSucc (α := fun _ => Bool) b w0 ⟨i.1, Nat.lt_trans i.2 j.2⟩
            have hw : ew.symm (w0, b) j.castSucc = w0 j := by rw [hsnoc, Fin.snoc_castSucc]
            simpa only [badInit, hp, hw] using hs'
        · linarith
        · linarith
        · linarith
        · linarith
      calc (∑ b : Bool,
            if ∃ s : Fin (N + 1), bad s (prefixBits (ew.symm (w0, b)) s) (ew.symm (w0, b) s) then
              (adaptivePOVM (N + 1) stage).densityProb (tensorPowerMatrix (N + 1) τ)
                (ew.symm (w0, b))
            else 0)
          ≤ (∑ b : Bool,
              if ∃ s : Fin N, badInit s (prefixBits w0 s) (w0 s) then
                (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
                  (stage (Fin.last N) w0).densityProb τ b
              else 0) +
            (∑ b : Bool,
              if bad (Fin.last N) w0 b then
                (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
                  (stage (Fin.last N) w0).densityProb τ b
              else 0) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun b _ => hterm_le b
        _ ≤ (if ∃ s : Fin N, badInit s (prefixBits w0 s) (w0 s) then
              (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 else 0) +
            (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 * δ := by
            refine add_le_add ?_ ?_
            · split_ifs
              · rw [← Finset.mul_sum, POVM.sum_densityProb, hτ.trace_eq_one, Complex.one_re,
                  mul_one]
              · simp
            · have hpull :
                  (∑ b : Bool, if bad (Fin.last N) w0 b then
                    (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
                      (stage (Fin.last N) w0).densityProb τ b else 0) =
                  (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 *
                    ∑ b : Bool, if bad (Fin.last N) w0 b then
                      (stage (Fin.last N) w0).densityProb τ b else 0 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                split_ifs <;> ring
              rw [hpull]
              exact mul_le_mul_of_nonneg_left (hbad (Fin.last N) w0) hp0_nn
    calc (∑ w0 : Fin N → Bool, ∑ b : Bool,
          if ∃ s : Fin (N + 1), bad s (prefixBits (ew.symm (w0, b)) s) (ew.symm (w0, b) s) then
            (adaptivePOVM (N + 1) stage).densityProb (tensorPowerMatrix (N + 1) τ) (ew.symm (w0, b))
          else 0)
        ≤ (∑ w0 : Fin N → Bool,
            if ∃ s : Fin N, badInit s (prefixBits w0 s) (w0 s) then
              (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 else 0) +
          (∑ w0 : Fin N → Bool,
            (adaptivePOVM N stageInit).densityProb (tensorPowerMatrix N τ) w0 * δ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun w0 _ => hstep w0
      _ ≤ (N : ℝ) * δ + 1 * δ := by
          refine add_le_add hih ?_
          rw [← Finset.sum_mul, POVM.sum_densityProb,
            (isDensityMatrix_tensorPower N hτ).trace_eq_one, Complex.one_re]
      _ = ((N + 1 : ℕ) : ℝ) * δ := by push_cast; ring

/-! ### Amplified Quantum OR Test on `L * B` Copies -/

/-- Amplified Quantum OR binary POVM on `L * B` copies combining `B`-copy threshold effects with
an `L`-trial majority vote over the Harrow–Lin–Montanaro Quantum OR operator. -/
noncomputable def ampORPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (hQ0 : ∀ k, (Q k).PosSemidef) (hQ1 : ∀ k, Q k ≤ 1)
    (q : Fin m → ℝ) (B L : ℕ) (Δ : ℝ) (S : Finset (Fin m)) (θ : ℝ) :
    POVM Bool (Fin (L * B) → ι) :=
  let G : Fin m → Matrix (Fin B → ι) (Fin B → ι) ℂ :=
    fun k => thresholdEffect B (Q k) (hQ0 k) (hQ1 k) (q k + θ - Δ / 2)
  let hG0 : ∀ k ∈ S, (G k).PosSemidef :=
    fun k _ => (thresholdEffect_posSemidef_le_one B (Q k) (hQ0 k) (hQ1 k) _).1
  let hΛ := quantumOREffect_posSemidef_le_one S G hG0
  reindexPOVM (prodFinEquiv L B ι).symm
    (majorityPOVM L (quantumOREffect S G) hΛ.1 hΛ.2 (1 / 4))

theorem ampORPOVM_yes_err {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (hQ0 : ∀ k, (Q k).PosSemidef) (hQ1 : ∀ k, Q k ≤ 1)
    (q : Fin m → ℝ) {B L : ℕ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ2 : Δ ≤ 2)
    (hB : Real.exp (-(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ)) ≤ 1 / 16)
    (S : Finset (Fin m)) (θ : ℝ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hyes : ∃ k ∈ S, q k + θ ≤ (Q k * ρ).trace.re) :
    (ampORPOVM Q hQ0 hQ1 q B L Δ S θ).densityProb (tensorPowerMatrix (L * B) ρ) false ≤
      Real.exp (-(3 / 256 : ℝ) * (L : ℝ)) := by
  let G : Fin m → Matrix (Fin B → ι) (Fin B → ι) ℂ :=
    fun k => thresholdEffect B (Q k) (hQ0 k) (hQ1 k) (q k + θ - Δ / 2)
  let hG0 : ∀ k ∈ S, (G k).PosSemidef :=
    fun k _ => (thresholdEffect_posSemidef_le_one B (Q k) (hQ0 k) (hQ1 k) _).1
  let hΛ := quantumOREffect_posSemidef_le_one S G hG0
  have hre : tensorPowerMatrix (L * B) ρ =
      Matrix.reindex (prodFinEquiv L B ι).symm (prodFinEquiv L B ι).symm
        (tensorPowerMatrix L (tensorPowerMatrix B ρ)) := by
    rw [← reindex_tensorPowerMatrix_mul L B ρ]
    ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [ampORPOVM, hre, reindexPOVM_densityProb,
    majorityPOVM_densityProb_false L (quantumOREffect S G) hΛ.1 hΛ.2 (1 / 4)
      (isDensityMatrix_tensorPower B hρ)]
  obtain ⟨k, hkS, hkyes⟩ := hyes
  have hGk_le : G k ≤ 1 := (thresholdEffect_posSemidef_le_one B (Q k) (hQ0 k) (hQ1 k) _).2
  have hhalf := half_le_quantumOREffect S G hG0 hkS hGk_le
  have hρB := isDensityMatrix_tensorPower B hρ
  have htr_ge : (1 / 2 : ℝ) * (G k * tensorPowerMatrix B ρ).trace.re ≤
      (quantumOREffect S G * tensorPowerMatrix B ρ).trace.re := by
    have h1 := trace_re_mul_le_of_le hρB.posSemidef hhalf
    simpa [Matrix.smul_mul, trace_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      using h1
  have hGk_ge : 15 / 16 ≤ (G k * tensorPowerMatrix B ρ).trace.re := by
    rw [trace_re_thresholdEffect B (Q k) (hQ0 k) (hQ1 k) _ hρ]
    have hp := trace_re_effect_bounds (hQ0 k) (hQ1 k) hρ
    have hsum1 : ∑ b : Fin B → Bool, binProb B (Q k * ρ).trace.re b = 1 := by
      simpa using mgf_binProb B (Q k * ρ).trace.re 0
    have hcomp :
        (∑ b : Fin B → Bool,
          if (q k + θ - Δ / 2) * (B : ℝ) ≤ (boolWeight b : ℝ) then
            binProb B (Q k * ρ).trace.re b else 0) +
        (∑ b : Fin B → Bool,
          if ¬((q k + θ - Δ / 2) * (B : ℝ) ≤ (boolWeight b : ℝ)) then
            binProb B (Q k * ρ).trace.re b else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum1]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    have hlow := binomial_hoeffding_lower (n := B) hp.1 hp.2 (δ := Δ / 2) (by linarith)
      (by linarith) (τ := q k + θ - Δ / 2) (by linarith)
    have hexp_eq : -(3 / 4 : ℝ) * (Δ / 2) ^ 2 * (B : ℝ) = -(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ) := by
      ring
    rw [hexp_eq] at hlow
    linarith
  have hpΛ := trace_re_effect_bounds hΛ.1 hΛ.2 hρB
  have hlowL := binomial_hoeffding_lower (n := L) hpΛ.1 hpΛ.2 (δ := 1 / 8) (by norm_num)
    (by norm_num) (τ := 1 / 4) (by linarith)
  have hexp_eq : -(3 / 4 : ℝ) * (1 / 8 : ℝ) ^ 2 * (L : ℝ) = -(3 / 256 : ℝ) * (L : ℝ) := by ring
  rwa [hexp_eq] at hlowL

theorem ampORPOVM_no_err {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (Q : Fin m → Matrix ι ι ℂ) (hQ0 : ∀ k, (Q k).PosSemidef) (hQ1 : ∀ k, Q k ≤ 1)
    (q : Fin m → ℝ) {B L : ℕ} {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ2 : Δ ≤ 2) (hm : 0 < m)
    (hB : Real.exp (-(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ)) ≤ 1 / (8 * (m : ℝ)))
    (S : Finset (Fin m)) (θ : ℝ) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hno : ∀ k ∈ S, (Q k * ρ).trace.re ≤ q k + θ - Δ) :
    (ampORPOVM Q hQ0 hQ1 q B L Δ S θ).densityProb (tensorPowerMatrix (L * B) ρ) true ≤
      Real.exp (-(3 / 256 : ℝ) * (L : ℝ)) := by
  let G : Fin m → Matrix (Fin B → ι) (Fin B → ι) ℂ :=
    fun k => thresholdEffect B (Q k) (hQ0 k) (hQ1 k) (q k + θ - Δ / 2)
  let hG0 : ∀ k ∈ S, (G k).PosSemidef :=
    fun k _ => (thresholdEffect_posSemidef_le_one B (Q k) (hQ0 k) (hQ1 k) _).1
  let hΛ := quantumOREffect_posSemidef_le_one S G hG0
  have hre : tensorPowerMatrix (L * B) ρ =
      Matrix.reindex (prodFinEquiv L B ι).symm (prodFinEquiv L B ι).symm
        (tensorPowerMatrix L (tensorPowerMatrix B ρ)) := by
    rw [← reindex_tensorPowerMatrix_mul L B ρ]
    ext x y; simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [ampORPOVM, hre, reindexPOVM_densityProb,
    majorityPOVM_densityProb_true L (quantumOREffect S G) hΛ.1 hΛ.2 (1 / 4)
      (isDensityMatrix_tensorPower B hρ)]
  have hρB := isDensityMatrix_tensorPower B hρ
  have htr_le : (quantumOREffect S G * tensorPowerMatrix B ρ).trace.re ≤ 1 / 8 := by
    have h1 := trace_re_mul_le_of_le hρB.posSemidef (quantumOREffect_le_sum S G hG0)
    rw [Finset.sum_mul, trace_sum, Complex.re_sum] at h1
    have h2 : ∑ k ∈ S, (G k * tensorPowerMatrix B ρ).trace.re ≤
        ∑ _ ∈ S, (1 / (8 * (m : ℝ))) := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [trace_re_thresholdEffect B (Q k) (hQ0 k) (hQ1 k) _ hρ]
      have hp := trace_re_effect_bounds (hQ0 k) (hQ1 k) hρ
      have hup := binomial_hoeffding_upper (n := B) hp.1 hp.2 (δ := Δ / 2) (by linarith)
        (by linarith) (τ := q k + θ - Δ / 2) (by linarith [hno k hk])
      have hexp_eq : -(3 / 4 : ℝ) * (Δ / 2) ^ 2 * (B : ℝ) = -(3 / 16 : ℝ) * Δ ^ 2 * (B : ℝ) := by
        ring
      rw [hexp_eq] at hup
      exact hup.trans hB
    have hcard : (S.card : ℝ) ≤ (m : ℝ) := by
      have : S.card ≤ Fintype.card (Fin m) := Finset.card_le_univ S
      simpa using (Nat.cast_le (α := ℝ).mpr this)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc (quantumOREffect S G * tensorPowerMatrix B ρ).trace.re
        ≤ ∑ k ∈ S, (G k * tensorPowerMatrix B ρ).trace.re := h1
      _ ≤ (S.card : ℝ) * (1 / (8 * (m : ℝ))) := by simpa using h2
      _ ≤ (m : ℝ) * (1 / (8 * (m : ℝ))) := by gcongr
      _ = 1 / 8 := by field_simp [hmpos.ne']
  have hpΛ := trace_re_effect_bounds hΛ.1 hΛ.2 hρB
  have hupL := binomial_hoeffding_upper (n := L) hpΛ.1 hpΛ.2 (δ := 1 / 8) (by norm_num)
    (by norm_num) (τ := 1 / 4) (by linarith)
  have hexp_eq : -(3 / 4 : ℝ) * (1 / 8 : ℝ) ^ 2 * (L : ℝ) = -(3 / 256 : ℝ) * (L : ℝ) := by ring
  rwa [hexp_eq] at hupL

end

end Papers.arxiv_2404_13699
