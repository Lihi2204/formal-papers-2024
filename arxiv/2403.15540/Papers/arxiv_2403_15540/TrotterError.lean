module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15540.ProductFormula

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Commutator-Scaling Trotter Error Bound (`arXiv:2403.15540`)

This module proves the Childs et al. (2021) commutator-scaling Trotter error bound
(Section II.C, Eq. 11) unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using variation of parameters (Duhamel's formula), recursive right-to-left Taylor
expansions with integral remainders, and unitary invariance for skew-Hermitian generators.

## Main results

- `suzukiMatrix_trotter_error_le`: for skew-Hermitian matrices `H₁, H₂`, order `2k` (`k ≥ 1`),
  step count `r ≥ 1`, and `t ≥ 0`,
  `‖exp(t (H₁ + H₂)) - S_{2k}(t/r)^r‖₂ ≤ 2 Υ_{2k}^{2k+1} δ_{2k}(H₁, H₂) t^{2k+1} / (r^{2k}(2k+1))`.
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset Filter Asymptotics Topology
open scoped Interval

section TrotterErrorProof

variable {ι : Type*} [Fintype ι]

/-! ### Childs et al. (2021) commutator-scaling Trotter error bound (Eq. 11) -/

private lemma opNorm_one_le : ‖(1 : EuclideanOp ι)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound 1 zero_le_one fun x ↦ by simp

private lemma ofReal_smul_op {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (X : E →L[ℂ] E) : ((r : ℂ) • X) = r • X :=
  IsScalarTower.algebraMap_smul ℂ r X

private lemma norm_exp_skewAdjoint_le_one {A : EuclideanOp ι} (hA : star A = -A) (t : ℝ) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 := by
  classical
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let M : Matrix ι ι ℂ := e.symm A
  have hM : e M = A := e.apply_symm_apply A
  have hM_skew : Mᴴ = -M := by
    apply e.injective
    change e (Mᴴ) = e (-M)
    rw [← Matrix.star_eq_conjTranspose, map_star, map_neg, hM, hA]
  let H : Matrix ι ι ℂ := Complex.I • M
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I,
      hM_skew, smul_neg, neg_smul, neg_neg]
  have hmem : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup ι ℂ :=
    exp_neg_I_smul_mem_unitaryGroup hH t
  have hEq : ((-Complex.I * (t : ℂ)) • H) = ((t : ℂ) • M) := by
    simp only [H, smul_smul]; congr 1
    calc
      -Complex.I * (t : ℂ) * Complex.I = -(Complex.I * Complex.I) * (t : ℂ) := by ring
      _ = (t : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [hEq] at hmem
  have hU_eq : NormedSpace.exp ((t : ℂ) • A) = e (NormedSpace.exp ((t : ℂ) • M)) := by
    rw [toEuclideanCLM_exp, map_smul, hM]
  rw [hU_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖e (NormedSpace.exp ((t : ℂ) • M)) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hin : inner ℂ (e (NormedSpace.exp ((t : ℂ) • M)) x)
        (e (NormedSpace.exp ((t : ℂ) • M)) x) = inner ℂ x x := by
      have hadj := (ContinuousLinearMap.adjoint_inner_right
        (e (NormedSpace.exp ((t : ℂ) • M))) x (e (NormedSpace.exp ((t : ℂ) • M)) x)).symm
      rw [← ContinuousLinearMap.star_eq_adjoint] at hadj
      rw [hadj]
      change inner ℂ x ((star (e (NormedSpace.exp ((t : ℂ) • M))) *
        e (NormedSpace.exp ((t : ℂ) • M))) x) = _
      rw [← map_star, ← map_mul, (Unitary.mem_iff.mp hmem).1, map_one]
      rfl
    have hre := congrArg RCLike.re hin
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ)] at hre
    exact hre
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le

private lemma exp_skewAdjoint_norm_conj {A : EuclideanOp ι} (hA : star A = -A)
    (t : ℝ) (Z : EuclideanOp ι) :
    ‖NormedSpace.exp ((t : ℂ) • A) * Z * NormedSpace.exp (((-t : ℝ) : ℂ) • A)‖ = ‖Z‖ := by
  set U := NormedSpace.exp ((t : ℂ) • A)
  set V := NormedSpace.exp (((-t : ℝ) : ℂ) • A)
  have hU1 : ‖U‖ ≤ 1 := norm_exp_skewAdjoint_le_one hA t
  have hV1 : ‖V‖ ≤ 1 := norm_exp_skewAdjoint_le_one hA (-t)
  apply le_antisymm
  · calc
      ‖U * Z * V‖ ≤ ‖U * Z‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ (‖U‖ * ‖Z‖) * ‖V‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Z‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hU1 (norm_nonneg _)) hV1
              (norm_nonneg _) (by positivity)
      _ = ‖Z‖ := by ring
  · have hZ : Z = V * (U * Z * V) * U := by
      symm
      calc
        V * (U * Z * V) * U = (V * U) * Z * (V * U) := by simp only [mul_assoc]
        _ = 1 * Z * 1 := by rw [exp_real_neg_mul]
        _ = Z := by simp
    conv_lhs => rw [hZ]
    calc
      ‖V * (U * Z * V) * U‖ ≤ ‖V * (U * Z * V)‖ * ‖U‖ := norm_mul_le _ _
      _ ≤ (‖V‖ * ‖U * Z * V‖) * ‖U‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖U * Z * V‖) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hV1 (norm_nonneg _)) hU1
              (norm_nonneg _) (by positivity)
      _ = ‖U * Z * V‖ := by ring

private lemma norm_exp_skewAdjoint_mul_le {A : EuclideanOp ι} (hA : star A = -A)
    (t : ℝ) (Z : EuclideanOp ι) :
    ‖NormedSpace.exp ((t : ℂ) • A) * Z‖ ≤ ‖Z‖ := by
  have hle1 : ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 := norm_exp_skewAdjoint_le_one hA t
  calc
    ‖NormedSpace.exp ((t : ℂ) • A) * Z‖ ≤ ‖NormedSpace.exp ((t : ℂ) • A)‖ * ‖Z‖ := norm_mul_le _ _
    _ ≤ 1 * ‖Z‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
    _ = ‖Z‖ := one_mul _

/-- Single-step conjugation Taylor remainder of order `r ≥ 1`. -/
private noncomputable def stepRem (r : ℕ) (c : ℝ) (A : EuclideanOp ι)
    (τ : ℝ) (Y : EuclideanOp ι) : EuclideanOp ι :=
  match r with
  | 0 => NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * Y * NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A)
  | r' + 1 =>
    ∫ s in (0 : ℝ)..τ,
      (((τ - s) ^ r' / (r'.factorial : ℝ) * c ^ (r' + 1) : ℝ) : ℂ) •
        (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r' + 1) A Y *
          NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))

/-- Exact single-step Taylor identity with integral remainder for `e^{c τ A} Y e^{-c τ A}`. -/
private lemma step_taylor_identity (r : ℕ) (c : ℝ) (A : EuclideanOp ι)
    (τ : ℝ) (Y : EuclideanOp ι) :
    NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * Y * NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A) =
      (∑ a ∈ Finset.range r, (((τ ^ a * c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) • iterAd a A Y) +
        stepRem r c A τ Y := by
  induction r with
  | zero => simp [stepRem]
  | succ r ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    -- Show stepRem r = (τ^r c^r / r!) • iterAd r A Y + stepRem (r + 1) via FTC.
    have hderiv_conj : ∀ (Z : EuclideanOp ι) (s : ℝ),
        HasDerivAt
          (fun u : ℝ ↦ NormedSpace.exp (((c * u : ℝ) : ℂ) • A) * Z *
            NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A))
          ((c : ℂ) • (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * matComm A Z *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) s := by
      intro Z s
      have h1 := hasDerivAt_exp_mul_real' c A s
      have h2 := hasDerivAt_exp_mul_real (-c) A s
      have h2' : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A))
          (NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A) * ((-(c : ℂ)) • A)) s := by
        have heq : (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) =
            (fun u : ℝ ↦ NormedSpace.exp ((((-c) * u : ℝ) : ℂ) • A)) := by
          funext u; simp [neg_mul]
        rw [heq]; simpa using h2
      have hm := (h1.mul_const Z).mul h2'
      convert hm using 1
      have hcomm_exp : Commute A (NormedSpace.exp (((c * s : ℝ) : ℂ) • A)) :=
        ((Commute.refl A).smul_right _).exp_right
      have hcomm_exp_neg : Commute A (NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A)) :=
        ((Commute.refl A).smul_right _).exp_right
      simp only [matComm_eq, smul_mul_assoc, mul_smul_comm, neg_smul, mul_neg, sub_eq_add_neg]
      rw [hcomm_exp.eq, ← hcomm_exp_neg.eq]
      simp only [mul_add, add_mul, smul_add, mul_neg, neg_mul, smul_neg, mul_assoc]
    cases r with
    | zero =>
      simp only [stepRem, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        iterAd_zero, iterAd_succ]
      let g : ℝ → EuclideanOp ι := fun u ↦
        NormedSpace.exp (((c * u : ℝ) : ℂ) • A) * Y * NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)
      have hftc : ∫ s in (0 : ℝ)..τ,
          ((c : ℂ) • (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * matComm A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) = g τ - g 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_conj Y s) ?_
        refine Continuous.intervalIntegrable (Continuous.const_smul ?_ (c : ℂ)) _ _
        have hneg : Continuous (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) := by
          have heq : (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) =
              fun u : ℝ ↦ NormedSpace.exp ((((-c) * u : ℝ) : ℂ) • A) := by
            funext u; simp [neg_mul]
          rw [heq]; exact (contDiff_exp_mul_real (-c) A 0).continuous
        exact ((contDiff_exp_mul_real c A 0).continuous.mul continuous_const).mul hneg
      have hg0 : g 0 = Y := by simp [g, NormedSpace.exp_zero]
      have hsub : g τ = Y + ∫ s in (0 : ℝ)..τ,
          ((c : ℂ) • (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * matComm A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) := by
        rw [hftc, hg0, add_sub_cancel]
      simpa [g] using hsub
    | succ r =>
      simp only [stepRem]
      let h : ℝ → EuclideanOp ι := fun s ↦
        (((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
          (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))
      let h' : ℝ → EuclideanOp ι := fun s ↦
        -((((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
          (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) +
        ((((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 2) : ℝ) : ℂ) •
          (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 2) A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A)))
      have hderiv_h : ∀ s : ℝ, HasDerivAt h (h' s) s := by
        intro s
        have hscalar : HasDerivAt
            (fun u : ℝ ↦ (τ - u) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 1))
            (-((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1))) s := by
          have hd1 : HasDerivAt (fun u : ℝ ↦ τ - u) (-1) s :=
            (hasDerivAt_id s).const_sub τ
          have hd2 := hd1.pow (r + 1)
          have hd3 := (hd2.div_const ((r + 1).factorial : ℝ)).mul_const (c ^ (r + 1))
          convert hd3 using 1
          rw [Nat.factorial_succ]
          push_cast
          have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hr1 : ((r : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hfac, hr1]
        have heq_h : h = fun u : ℝ ↦
            ((τ - u) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 1)) •
              (NormedSpace.exp (((c * u : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
                NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) := by
          funext u; exact ofReal_smul_op _ _
        rw [heq_h]
        have hsm := hscalar.smul (hderiv_conj (iterAd (r + 1) A Y) s)
        convert hsm using 1
        rw [add_comm]
        simp only [h', iterAd_succ, neg_smul]
        rw [ofReal_smul_op ((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1)),
          ofReal_smul_op ((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 2)),
          ofReal_smul_op c, smul_smul]
        congr 2; ring
      have hcont1 : Continuous (fun s : ℝ ↦
          (((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
            (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
              NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) := by
        refine (Complex.continuous_ofReal.comp
          ((((continuous_const.sub continuous_id).pow r).div_const _).mul continuous_const)).smul ?_
        have hneg : Continuous (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) := by
          have heq : (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) =
              fun u : ℝ ↦ NormedSpace.exp ((((-c) * u : ℝ) : ℂ) • A) := by
            funext u; simp [neg_mul]
          rw [heq]; exact (contDiff_exp_mul_real (-c) A 0).continuous
        exact ((contDiff_exp_mul_real c A 0).continuous.mul continuous_const).mul hneg
      have hcont2 : Continuous (fun s : ℝ ↦
          (((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 2) : ℝ) : ℂ) •
            (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 2) A Y *
              NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) := by
        refine (Complex.continuous_ofReal.comp
          ((((continuous_const.sub continuous_id).pow (r + 1)).div_const _).mul
            continuous_const)).smul ?_
        have hneg : Continuous (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) := by
          have heq : (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • A)) =
              fun u : ℝ ↦ NormedSpace.exp ((((-c) * u : ℝ) : ℂ) • A) := by
            funext u; simp [neg_mul]
          rw [heq]; exact (contDiff_exp_mul_real (-c) A 0).continuous
        exact ((contDiff_exp_mul_real c A 0).continuous.mul continuous_const).mul hneg
      have hcont1_neg : Continuous (fun s : ℝ ↦
          -((((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
            (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
              NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A)))) := hcont1.neg
      have hftc : ∫ s in (0 : ℝ)..τ, h' s = h τ - h 0 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_h s)
          (Continuous.intervalIntegrable (hcont1_neg.add hcont2) _ _)
      have htau : h τ = 0 := by simp [h]
      have hzero : h 0 = (((τ ^ (r + 1) * c ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ)) •
          iterAd (r + 1) A Y := by
        simp only [h, sub_zero, mul_zero, neg_zero, Complex.ofReal_zero, zero_smul,
          NormedSpace.exp_zero, one_mul, mul_one]
        congr 2; ring
      have hsplit : ∫ s in (0 : ℝ)..τ, h' s =
          -(∫ s in (0 : ℝ)..τ,
            (((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
              (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
                NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) +
          ∫ s in (0 : ℝ)..τ,
            (((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 2) : ℝ) : ℂ) •
              (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 2) A Y *
                NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A)) := by
        simp only [h']
        rw [intervalIntegral.integral_add (hcont1_neg.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _), intervalIntegral.integral_neg]
      rw [hsplit, htau, zero_sub, hzero] at hftc
      exact eq_add_of_sub_eq (by
        calc
          (∫ s in (0 : ℝ)..τ,
            (((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
              (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
                NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) -
          (∫ s in (0 : ℝ)..τ,
            (((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 2) : ℝ) : ℂ) •
              (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 2) A Y *
                NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A)))
              = -(-(∫ s in (0 : ℝ)..τ,
                  (((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
                    (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
                      NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) +
                ∫ s in (0 : ℝ)..τ,
                  (((τ - s) ^ (r + 1) / ((r + 1).factorial : ℝ) * c ^ (r + 2) : ℝ) : ℂ) •
                    (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 2) A Y *
                      NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))) := by abel
          _ = (((τ ^ (r + 1) * c ^ (r + 1) / ((r + 1).factorial : ℝ) : ℝ) : ℂ)) •
                iterAd (r + 1) A Y := by rw [hftc, neg_neg])

/-- Norm bound on `stepRem r c A τ Y` for skew-adjoint `A` and `τ ≥ 0`. -/
private lemma norm_stepRem_le (r : ℕ) (c : ℝ) {A : EuclideanOp ι} (hA : star A = -A)
    {τ : ℝ} (hτ : 0 ≤ τ) (Y : EuclideanOp ι) :
    ‖stepRem r c A τ Y‖ ≤ τ ^ r * (|c| ^ r / (r.factorial : ℝ)) * ‖iterAd r A Y‖ := by
  cases r with
  | zero =>
    simp only [stepRem, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, iterAd_zero]
    have h := exp_skewAdjoint_norm_conj hA (c * τ) Y
    exact h.le
  | succ r =>
    simp only [stepRem]
    have hnorm_pt : ∀ s ∈ Set.Ioc (0 : ℝ) τ,
        ‖(((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
          (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))‖ ≤
        ((τ - s) ^ r / (r.factorial : ℝ) * |c| ^ (r + 1)) * ‖iterAd (r + 1) A Y‖ := by
      intro s hs
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        exp_skewAdjoint_norm_conj hA (c * s) (iterAd (r + 1) A Y)]
      have hts : 0 ≤ τ - s := sub_nonneg.mpr hs.2
      rw [abs_mul, abs_div, abs_pow, abs_pow, abs_of_nonneg hts,
        abs_of_nonneg (Nat.cast_nonneg r.factorial)]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hτ
      (Filter.Eventually.of_forall hnorm_pt)
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume)
        (((((continuous_const.sub continuous_id).pow r).div_const _).mul continuous_const).mul
          continuous_const) 0 τ)
    have hint : ∫ s in (0 : ℝ)..τ, (τ - s) ^ r = τ ^ (r + 1) / ((r + 1 : ℕ) : ℝ) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
          HasDerivAt (fun u : ℝ ↦ -((τ - u) ^ (r + 1) / ((r + 1 : ℕ) : ℝ))) ((τ - s) ^ r) s := by
        intro s _
        have hd1 : HasDerivAt (fun u : ℝ ↦ τ - u) (-1) s :=
          (hasDerivAt_id s).const_sub τ
        have hd2 := ((hd1.pow (r + 1)).div_const ((r + 1 : ℕ) : ℝ)).neg
        convert hd2 using 1
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        simp only [Nat.add_sub_cancel]
        field_simp [hr1]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable ((continuous_const.sub continuous_id).pow r) _ _)
      simpa using hftc
    have hpull :
        ∫ s in (0 : ℝ)..τ,
            ((τ - s) ^ r / (r.factorial : ℝ) * |c| ^ (r + 1)) * ‖iterAd (r + 1) A Y‖ =
          ((|c| ^ (r + 1) / (r.factorial : ℝ)) * ‖iterAd (r + 1) A Y‖) *
            ∫ s in (0 : ℝ)..τ, (τ - s) ^ r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hpull, hint] at hle
    calc
      ‖∫ s in (0 : ℝ)..τ, _‖
          ≤ ((|c| ^ (r + 1) / (r.factorial : ℝ)) * ‖iterAd (r + 1) A Y‖) *
              (τ ^ (r + 1) / ((r + 1 : ℕ) : ℝ)) := hle
      _ = τ ^ (r + 1) * (|c| ^ (r + 1) / ((r + 1).factorial : ℝ)) * ‖iterAd (r + 1) A Y‖ := by
            rw [Nat.factorial_succ]; push_cast
            have hfac : (r.factorial : ℝ) ≠ 0 := by positivity
            have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hfac, hr1]

/-- `stepRem r c A · Y =O[𝓝 0] (fun τ ↦ τ ^ r)` for skew-adjoint `A`. -/
private lemma stepRem_isBigO (r : ℕ) (c : ℝ) {A : EuclideanOp ι} (hA : star A = -A)
    (Y : EuclideanOp ι) :
    (fun τ : ℝ ↦ stepRem r c A τ Y) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ r) := by
  cases r with
  | zero =>
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖Y‖, Filter.Eventually.of_forall fun τ ↦ ?_⟩
    simp only [stepRem, pow_zero, norm_one, mul_one]
    exact (exp_skewAdjoint_norm_conj hA (c * τ) Y).le
  | succ r =>
    rw [Asymptotics.isBigO_iff]
    refine ⟨(|c| ^ (r + 1) / (r.factorial : ℝ)) * ‖iterAd (r + 1) A Y‖,
      Filter.Eventually.of_forall fun τ ↦ ?_⟩
    simp only [stepRem]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) τ,
        ‖(((τ - s) ^ r / (r.factorial : ℝ) * c ^ (r + 1) : ℝ) : ℂ) •
          (NormedSpace.exp (((c * s : ℝ) : ℂ) • A) * iterAd (r + 1) A Y *
            NormedSpace.exp (((-(c * s) : ℝ) : ℂ) • A))‖ ≤
        (|τ| ^ r * (|c| ^ (r + 1) / (r.factorial : ℝ)) * ‖iterAd (r + 1) A Y‖) := by
      intro s hs
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        exp_skewAdjoint_norm_conj hA (c * s) (iterAd (r + 1) A Y)]
      have hts : |τ - s| ≤ |τ| := by
        rw [Set.uIoc] at hs
        rcases le_total 0 τ with h0 | h0
        · rw [min_eq_left h0, max_eq_right h0] at hs
          rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg h0]; linarith [hs.1]
        · rw [min_eq_right h0, max_eq_left h0] at hs
          rw [abs_of_nonpos (by linarith [hs.1]), abs_of_nonpos h0]; linarith [hs.2]
      have hfac_abs : |(r.factorial : ℝ)| = (r.factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_mul, abs_div, abs_pow, abs_pow, hfac_abs]
      have hpow : |τ - s| ^ r ≤ |τ| ^ r := pow_le_pow_left₀ (abs_nonneg _) hts r
      have h1 : |τ - s| ^ r / (r.factorial : ℝ) * |c| ^ (r + 1) ≤
          |τ| ^ r * (|c| ^ (r + 1) / (r.factorial : ℝ)) := by
        have := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg r.factorial))
          (pow_nonneg (abs_nonneg c) (r + 1))
        linarith [show |τ| ^ r / (r.factorial : ℝ) * |c| ^ (r + 1) =
            |τ| ^ r * (|c| ^ (r + 1) / (r.factorial : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero] at hle
    calc
      ‖∫ s in (0 : ℝ)..τ, _‖
          ≤ (|τ| ^ r * (|c| ^ (r + 1) / (r.factorial : ℝ)) * ‖iterAd (r + 1) A Y‖) * |τ| := hle
      _ = |c| ^ (r + 1) / (r.factorial : ℝ) * ‖iterAd (r + 1) A Y‖ * ‖τ ^ (r + 1)‖ := by
            rw [Real.norm_eq_abs, abs_pow, pow_succ]; ring


private lemma applyAds_add {R : Type*} [Ring R] (ops : List R) (X Y : R) :
    applyAds ops (X + Y) = applyAds ops X + applyAds ops Y := by
  induction ops with
  | nil => simp [applyAds_nil]
  | cons A ops ih => simp only [applyAds_cons, ih, matComm_eq]; noncomm_ring

private lemma applyAds_zero {R : Type*} [Ring R] (ops : List R) :
    applyAds ops (0 : R) = 0 := by
  induction ops with
  | nil => simp [applyAds_nil]
  | cons A ops ih => simp [applyAds_cons, ih, matComm_eq]

private lemma applyAds_smul {R : Type*} [Ring R] [Algebra ℂ R] (ops : List R) (c : ℂ) (X : R) :
    applyAds ops (c • X) = c • applyAds ops X := by
  induction ops with
  | nil => simp [applyAds_nil]
  | cons A ops ih =>
    simp only [applyAds_cons, ih, matComm_eq, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma applyAds_sum {α R : Type*} [Ring R] (s : Finset α) (ops : List R) (f : α → R) :
    applyAds ops (∑ x ∈ s, f x) = ∑ x ∈ s, applyAds ops (f x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [applyAds_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, applyAds_add, ih]

private lemma applyAds_append_replicate {R : Type*} [Ring R] (ops : List R) (a : ℕ) (A X : R) :
    applyAds (ops ++ List.replicate a A) X = applyAds ops (iterAd a A X) := by
  induction ops with
  | nil =>
    simp only [List.nil_append, applyAds_nil]
    induction a with
    | zero => simp [applyAds_nil, iterAd_zero]
    | succ a ih => simp [List.replicate_succ, applyAds_cons, iterAd_succ, ih]
  | cons B ops ih =>
    simp [List.cons_append, applyAds_cons, ih]


/-- Product of exponentials `∏_{(c, A) ∈ L} exp(c τ A)`. -/
private noncomputable def expListProd : List (ℝ × EuclideanOp ι) → ℝ → EuclideanOp ι
  | [], _ => 1
  | (c, A) :: L, τ => NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * expListProd L τ

/-- Generator `T_L(τ) = (d/dτ expListProd L τ) * (expListProd L τ)^{-1}`. -/
private noncomputable def expListGen : List (ℝ × EuclideanOp ι) → ℝ → EuclideanOp ι
  | [], _ => 0
  | (c, A) :: L, τ =>
    ((c : ℂ) • A) +
      NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * expListGen L τ *
        NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A)

private lemma hasDerivAt_expListProd (L : List (ℝ × EuclideanOp ι)) (τ : ℝ) :
    HasDerivAt (expListProd L) (expListGen L τ * expListProd L τ) τ := by
  induction L with
  | nil => simp [expListProd, expListGen, hasDerivAt_const]
  | cons p L ih =>
    rcases p with ⟨c, A⟩
    simp only [expListProd, expListGen]
    have h1 := hasDerivAt_exp_mul_real' c A τ
    have hm := h1.mul ih
    convert hm using 1
    rw [add_mul]
    congr 1
    calc
      NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * expListGen L τ *
          NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A) *
          (NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * expListProd L τ)
          = NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * expListGen L τ *
              (NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A) *
                NormedSpace.exp (((c * τ : ℝ) : ℂ) • A)) * expListProd L τ := by
            simp only [mul_assoc]
      _ = NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * (expListGen L τ * expListProd L τ) := by
            rw [exp_real_neg_mul, mul_one, mul_assoc]

/-- Prefix-remainder decomposition of `expListGen L τ`. -/
private noncomputable def genPoly : List (ℝ × EuclideanOp ι) → ℕ → EuclideanOp ι
  | [], _ => 0
  | (c, A) :: L, j =>
    (if j = 0 then ((c : ℂ) • A) else 0) +
      ∑ a ∈ Finset.range (j + 1),
        (((c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) • iterAd a A (genPoly L (j - a))

private noncomputable def genRem : List (ℝ × EuclideanOp ι) → ℕ → ℝ → EuclideanOp ι
  | [], _, _ => 0
  | (c, A) :: L, q, τ =>
    NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * genRem L q τ *
        NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A) +
      ∑ j ∈ Finset.range q, ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)

private noncomputable def genBoundSum : List (ℝ × EuclideanOp ι) → ℕ → List (EuclideanOp ι) → ℝ
  | [], _, _ => 0
  | (c, A) :: L, q, ops =>
    (if q = 0 then |c| * ‖applyAds ops A‖ else 0) +
      ∑ a ∈ Finset.range (q + 1),
        (|c| ^ a / (a.factorial : ℝ)) * genBoundSum L (q - a) (ops ++ List.replicate a A)

private lemma norm_applyAds_genPoly_le (L : List (ℝ × EuclideanOp ι)) :
    ∀ (j : ℕ) (ops : List (EuclideanOp ι)),
      ‖applyAds ops (genPoly L j)‖ ≤ genBoundSum L j ops := by
  induction L with
  | nil => intro j ops; simp [genPoly, genBoundSum, applyAds_zero]
  | cons p L ih =>
    rcases p with ⟨c, A⟩
    intro j ops
    simp only [genPoly, genBoundSum]
    rw [applyAds_add, applyAds_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, applyAds_smul, norm_smul, Complex.norm_real,
          Real.norm_eq_abs, le_refl]
      · simp [hj, applyAds_zero]
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      have hfac_abs : |(a.factorial : ℝ)| = (a.factorial : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [applyAds_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
        hfac_abs, ← applyAds_append_replicate]
      exact mul_le_mul_of_nonneg_left (ih (j - a) (ops ++ List.replicate a A)) (by positivity)

private lemma expListGen_eq_poly_add_rem (L : List (ℝ × EuclideanOp ι)) :
    ∀ (q : ℕ), 1 ≤ q → ∀ (τ : ℝ),
      expListGen L τ =
        (∑ j ∈ Finset.range q, ((τ ^ j : ℝ) : ℂ) • genPoly L j) + genRem L q τ := by
  induction L with
  | nil => intro q _ τ; simp [expListGen, genPoly, genRem]
  | cons p L ih =>
    rcases p with ⟨c, A⟩
    intro q hq τ
    simp only [expListGen, genRem]
    rw [ih q hq τ, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    have hstep :
        ∑ j ∈ Finset.range q,
            NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) *
              (((τ ^ j : ℝ) : ℂ) • genPoly L j) *
              NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A) =
          (∑ j ∈ Finset.range q, ∑ a ∈ Finset.range (q - j),
            (((τ ^ (j + a) * c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) •
              iterAd a A (genPoly L j)) +
          (∑ j ∈ Finset.range q, ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, step_taylor_identity (q - j) c A τ (genPoly L j),
        smul_add, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2; rw [pow_add]; ring
    rw [hstep]
    have hreindex :
        ((c : ℂ) • A) +
          ∑ j ∈ Finset.range q, ∑ a ∈ Finset.range (q - j),
            (((τ ^ (j + a) * c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) •
              iterAd a A (genPoly L j) =
          ∑ m ∈ Finset.range q, ((τ ^ m : ℝ) : ℂ) • genPoly ((c, A) :: L) m := by
      have h0 : ((c : ℂ) • A) =
          ∑ m ∈ Finset.range q, ((τ ^ m : ℝ) : ℂ) • (if m = 0 then ((c : ℂ) • A) else 0) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_range.mpr hq) h
      have h2 :
          ∑ j ∈ Finset.range q, ∑ a ∈ Finset.range (q - j),
              (((τ ^ (j + a) * c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) •
                iterAd a A (genPoly L j) =
            ∑ m ∈ Finset.range q, ((τ ^ m : ℝ) : ℂ) •
              ∑ a ∈ Finset.range (m + 1),
                (((c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) • iterAd a A (genPoly L (m - a)) := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + x.2, x.2⟩) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
        · intro x₁ _ x₂ _ heq
          simp only [Sigma.mk.inj_iff] at heq
          rcases x₁ with ⟨j₁, a₁⟩; rcases x₂ with ⟨j₂, a₂⟩
          simp only [heq_eq_eq] at heq
          have : a₁ = a₂ := heq.2
          have : j₁ = j₂ := by omega
          subst_vars; rfl
        · intro y hy
          rcases y with ⟨m, a⟩
          simp only [Finset.mem_sigma, Finset.mem_range] at hy
          refine ⟨⟨m - a, a⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · dsimp only; congr 1; omega
        · intro x _
          simp only [Nat.add_sub_cancel, smul_smul, ← Complex.ofReal_mul]
          congr 2; ring
      rw [h0, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [genPoly, smul_add]
    calc
      (c : ℂ) • A +
          ((∑ j ∈ Finset.range q, ∑ a ∈ Finset.range (q - j),
              (((τ ^ (j + a) * c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) •
                iterAd a A (genPoly L j)) +
            (∑ j ∈ Finset.range q, ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)) +
            NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * genRem L q τ *
              NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A))
          = ((c : ℂ) • A +
              ∑ j ∈ Finset.range q, ∑ a ∈ Finset.range (q - j),
                (((τ ^ (j + a) * c ^ a / (a.factorial : ℝ) : ℝ) : ℂ)) •
                  iterAd a A (genPoly L j)) +
            (NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * genRem L q τ *
                NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A) +
              ∑ j ∈ Finset.range q, ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)) := by
            abel
      _ = _ := by rw [hreindex]

private lemma genRem_isBigO (L : List (ℝ × EuclideanOp ι)) (hskew : ∀ p ∈ L, star p.2 = -p.2) :
    ∀ q : ℕ, (fun τ : ℝ ↦ genRem L q τ) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ q) := by
  induction L with
  | nil => intro q; simp only [genRem]; exact Asymptotics.isBigO_zero _ _
  | cons p L ih =>
    rcases p with ⟨c, A⟩
    have hA : star A = -A := hskew (c, A) List.mem_cons_self
    have hL : ∀ p' ∈ L, star p'.2 = -p'.2 := fun p' hp' ↦ hskew p' (List.mem_cons_of_mem _ hp')
    intro q
    simp only [genRem]
    have h1 : (fun τ : ℝ ↦ NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * genRem L q τ *
        NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A)) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ q) := by
      have hih := ih hL q
      rw [Asymptotics.isBigO_iff] at hih ⊢
      rcases hih with ⟨C, hC⟩
      refine ⟨C, ?_⟩
      filter_upwards [hC] with τ hτ
      rw [exp_skewAdjoint_norm_conj hA (c * τ)]
      exact hτ
    have h2 : (fun τ : ℝ ↦ ∑ j ∈ Finset.range q,
        ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)) =O[𝓝 0]
        (fun τ : ℝ ↦ τ ^ q) := by
      have hsum : (∑ j ∈ Finset.range q,
          fun τ : ℝ ↦ ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)) =O[𝓝 0]
          (fun τ : ℝ ↦ τ ^ q) := by
        refine Asymptotics.IsBigO.sum fun j hj ↦ ?_
        have hjq : j ≤ q := (Finset.mem_range.mp hj).le
        have hs := stepRem_isBigO (q - j) c hA (genPoly L j)
        have hmul := (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ j) (𝓝 0)).smul hs
        have heq : (fun τ : ℝ ↦ ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)) =
            fun τ : ℝ ↦ (τ ^ j : ℝ) • stepRem (q - j) c A τ (genPoly L j) := by
          funext τ; exact ofReal_smul_op _ _
        rw [heq]
        have hpow_eq : (fun τ : ℝ ↦ τ ^ j • τ ^ (q - j)) = fun τ : ℝ ↦ τ ^ q := by
          funext τ; rw [smul_eq_mul, ← pow_add, Nat.add_sub_of_le hjq]
        rw [hpow_eq] at hmul
        exact hmul
      convert hsum using 1
      funext τ; simp
    exact h1.add h2

private lemma norm_genRem_le (L : List (ℝ × EuclideanOp ι)) (hskew : ∀ p ∈ L, star p.2 = -p.2) :
    ∀ (q : ℕ), 1 ≤ q → ∀ {τ : ℝ}, 0 ≤ τ → ‖genRem L q τ‖ ≤ τ ^ q * genBoundSum L q [] := by
  induction L with
  | nil => intro q _ τ _; simp [genRem, genBoundSum]
  | cons p L ih =>
    rcases p with ⟨c, A⟩
    have hA : star A = -A := hskew (c, A) List.mem_cons_self
    have hL : ∀ p' ∈ L, star p'.2 = -p'.2 := fun p' hp' ↦ hskew p' (List.mem_cons_of_mem _ hp')
    intro q hq τ hτ
    simp only [genRem, genBoundSum]
    have hq0 : q ≠ 0 := by omega
    simp only [hq0, ↓reduceIte, zero_add]
    have h1 : ‖NormedSpace.exp (((c * τ : ℝ) : ℂ) • A) * genRem L q τ *
        NormedSpace.exp (((-(c * τ) : ℝ) : ℂ) • A)‖ ≤ τ ^ q * genBoundSum L q [] := by
      rw [exp_skewAdjoint_norm_conj hA (c * τ)]
      exact ih hL q hq hτ
    have h2 :
        ‖∑ j ∈ Finset.range q, ((τ ^ j : ℝ) : ℂ) • stepRem (q - j) c A τ (genPoly L j)‖ ≤
          ∑ j ∈ Finset.range q,
            τ ^ q * ((|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
              genBoundSum L j (List.replicate (q - j) A)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hjq : j ≤ q := (Finset.mem_range.mp hj).le
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ j)]
      have hsr := norm_stepRem_le (q - j) c hA hτ (genPoly L j)
      have hgp := norm_applyAds_genPoly_le L j (List.replicate (q - j) A)
      have heq_ad : applyAds (List.replicate (q - j) A) (genPoly L j) =
          iterAd (q - j) A (genPoly L j) := by
        simpa [applyAds_nil] using applyAds_append_replicate [] (q - j) A (genPoly L j)
      rw [heq_ad] at hgp
      have hsr2 : ‖stepRem (q - j) c A τ (genPoly L j)‖ ≤
          τ ^ (q - j) * ((|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
            genBoundSum L j (List.replicate (q - j) A)) := by
        calc
          ‖stepRem (q - j) c A τ (genPoly L j)‖
              ≤ τ ^ (q - j) * (|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
                  ‖iterAd (q - j) A (genPoly L j)‖ := hsr
          _ ≤ τ ^ (q - j) * (|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
                genBoundSum L j (List.replicate (q - j) A) :=
              mul_le_mul_of_nonneg_left hgp (by positivity)
          _ = _ := by ring
      calc
        τ ^ j * ‖stepRem (q - j) c A τ (genPoly L j)‖
            ≤ τ ^ j * (τ ^ (q - j) * ((|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
                genBoundSum L j (List.replicate (q - j) A))) :=
              mul_le_mul_of_nonneg_left hsr2 (pow_nonneg hτ j)
        _ = τ ^ q * ((|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
              genBoundSum L j (List.replicate (q - j) A)) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjq]
    have hsum_reindex :
        τ ^ q * genBoundSum L q [] +
          ∑ j ∈ Finset.range q,
            τ ^ q * ((|c| ^ (q - j) / ((q - j).factorial : ℝ)) *
              genBoundSum L j (List.replicate (q - j) A)) =
        τ ^ q * ∑ a ∈ Finset.range (q + 1),
          (|c| ^ a / (a.factorial : ℝ)) * genBoundSum L (q - a) ([] ++ List.replicate a A) := by
      rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.sub_zero,
        List.nil_append, List.replicate_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ q - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
      · intro a ha; rw [Finset.mem_range] at ha
        exact ⟨q - 1 - a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        have h1 : q - 1 - j + 1 = q - j := by omega
        have h2 : q - (q - j) = j := by omega
        rw [h1, h2]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans hsum_reindex.le)

/-- Weight sum of a 2-operator schedule `S : List (Bool × ℝ)` for selector `b : Bool`. -/
private def schedWeight (S : List (Bool × ℝ)) (b : Bool) : ℝ :=
  ((S.filter fun p ↦ p.1 == b).map fun p ↦ |p.2|).sum

private lemma schedWeight_nonneg (S : List (Bool × ℝ)) (b : Bool) : 0 ≤ schedWeight S b :=
  List.sum_nonneg fun x hx ↦ by
    rw [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    exact abs_nonneg p.2

/-- Term-by-term bound on `genBoundSum` for any 2-operator schedule `S : List (Bool × ℝ)`. -/
private lemma genBoundSum_le_schedWeight (H : Bool → EuclideanOp ι) (S : List (Bool × ℝ)) :
    ∀ (q : ℕ) (ops : List (EuclideanOp ι)),
      genBoundSum (S.map fun p ↦ (p.2, H p.1)) q ops ≤
        ∑ μ : Fin (q + 1) → Bool,
          (∏ i : Fin (q + 1), schedWeight S (μ i)) *
            ‖applyAds (ops ++ (List.ofFn fun i : Fin q ↦ H (μ i.succ)).reverse) (H (μ 0))‖ := by
  induction S with
  | nil =>
    intro q ops
    simp only [List.map_nil, genBoundSum]
    refine Finset.sum_nonneg fun μ _ ↦ mul_nonneg
      (Finset.prod_nonneg fun i _ ↦ schedWeight_nonneg [] (μ i)) (norm_nonneg _)
  | cons p S ih =>
    rcases p with ⟨b, c⟩
    intro q ops
    simp only [List.map_cons, genBoundSum]
    have hwb : schedWeight ((b, c) :: S) b = |c| + schedWeight S b := by
      simp [schedWeight]
    have hwnb : ∀ b' : Bool, b' ≠ b → schedWeight ((b, c) :: S) b' = schedWeight S b' := by
      intro b' hb'
      simp [schedWeight, beq_false_of_ne (Ne.symm hb')]
    have hw_mono : ∀ b' : Bool, schedWeight S b' ≤ schedWeight ((b, c) :: S) b' := by
      intro b'
      by_cases hbb : b' = b
      · subst hbb; rw [hwb]; linarith [abs_nonneg c]
      · rw [hwnb b' hbb]
    -- Apply IH to each term in the sum over a ∈ range (q + 1).
    have hstep :
        (if q = 0 then |c| * ‖applyAds ops (H b)‖ else 0) +
          ∑ a ∈ Finset.range (q + 1),
            (|c| ^ a / (a.factorial : ℝ)) *
              genBoundSum (S.map fun p ↦ (p.2, H p.1)) (q - a) (ops ++ List.replicate a (H b)) ≤
        (if q = 0 then |c| * ‖applyAds ops (H b)‖ else 0) +
          ∑ a ∈ Finset.range (q + 1),
            (|c| ^ a / (a.factorial : ℝ)) *
              ∑ ν : Fin (q - a + 1) → Bool,
                (∏ i : Fin (q - a + 1), schedWeight S (ν i)) *
                  ‖applyAds (ops ++ List.replicate a (H b) ++
                    (List.ofFn fun i : Fin (q - a) ↦ H (ν i.succ)).reverse) (H (ν 0))‖ := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun a _ ↦ ?_)
      exact mul_le_mul_of_nonneg_left (ih (q - a) (ops ++ List.replicate a (H b))) (by positivity)
    refine hstep.trans ?_
    have hq_case : ∀ μ : Fin (q + 1) → Bool,
        let wS := schedWeight S
        let wL := schedWeight ((b, c) :: S)
        (if q = 0 ∧ μ 0 = b then |c| else 0) +
          ∑ a ∈ Finset.range (q + 1),
            (if ∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b then
              (|c| ^ a / (a.factorial : ℝ)) *
                ∏ j : Fin (q - a + 1), wS (μ ⟨j.val, by omega⟩)
            else 0) ≤
          ∏ i : Fin (q + 1), wL (μ i) := by
      intro μ wS wL
      by_cases hq0 : q = 0
      · subst hq0
        by_cases h0 : μ 0 = b
        · simp [wL, wS, h0, hwb]
        · simp [wL, wS, h0, hwnb (μ 0) h0]
      · simp only [hq0, false_and, ↓reduceIte, zero_add]
        -- Let m = max a ≤ q such that ∀ k < a, μ (q - k) = b.
        -- Even simpler: let S_b = {a ∈ range (q + 1) | ∀ k : Fin a, μ (q - k) = b}.
        -- Wait: prove by induction on q (for any vector μ : Fin (q + 1) → Bool)!
        -- Let M be the largest a ≤ q with the suffix of length a all equal to b!
        have hM_ex : ∃ M : ℕ, M ≤ q ∧
            (∀ a ≤ q, (∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b) ↔ a ≤ M) := by
          let P : ℕ → Prop := fun a ↦ a ≤ q ∧ ∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b
          have hP0 : P 0 := ⟨Nat.zero_le q, fun k ↦ Fin.elim0 k⟩
          let s := (Finset.range (q + 1)).filter fun a ↦
            ∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b
          have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos q),
            fun k ↦ Fin.elim0 k⟩⟩
          let M := s.max' hs
          have hM_mem : M ∈ s := Finset.max'_mem s hs
          have hM_le : M ≤ q :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
          refine ⟨M, hM_le, fun a ha ↦ ⟨fun h ↦ ?_, fun haM k ↦ ?_⟩⟩
          · exact Finset.le_max' s a
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), h⟩)
          · exact (Finset.mem_filter.mp hM_mem).2 ⟨k.val, lt_of_lt_of_le k.isLt haM⟩
        rcases hM_ex with ⟨M, hMq, hM⟩
        have hsum_eq :
            ∑ a ∈ Finset.range (q + 1),
              (if ∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b then
                (|c| ^ a / (a.factorial : ℝ)) * ∏ j : Fin (q - a + 1), wS (μ ⟨j.val, by omega⟩)
              else 0) =
            (∏ j : Fin (q - M + 1), wS (μ ⟨j.val, by omega⟩)) *
              ∑ a ∈ Finset.range (M + 1), (|c| ^ a / (a.factorial : ℝ)) * wS b ^ (M - a) := by
          rw [Finset.mul_sum]
          have hfilt :
              ∑ a ∈ Finset.range (q + 1),
                (if ∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b then
                  (|c| ^ a / (a.factorial : ℝ)) * ∏ j : Fin (q - a + 1), wS (μ ⟨j.val, by omega⟩)
                else 0) =
              ∑ a ∈ Finset.range (M + 1),
                (|c| ^ a / (a.factorial : ℝ)) *
                  ∏ j : Fin (q - a + 1), wS (μ ⟨j.val, by omega⟩) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext a
            simp only [Finset.mem_filter, Finset.mem_range]
            constructor
            · rintro ⟨ha, hcond⟩
              have haq : a ≤ q := Nat.lt_succ_iff.mp ha
              exact Nat.lt_succ_of_le ((hM a haq).mp hcond)
            · intro ha
              have haM : a ≤ M := Nat.lt_succ_iff.mp ha
              have haq : a ≤ q := haM.trans hMq
              exact ⟨Nat.lt_succ_of_le haq, (hM a haq).mpr haM⟩
          rw [hfilt]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have haM : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          -- Split ∏_{j=0}^{q - a} wS (μ j) = (∏_{j=0}^{q - M} wS (μ j)) * wS b ^ (M - a).
          have hprod_split :
              ∏ j : Fin (q - a + 1), wS (μ ⟨j.val, by omega⟩) =
                (∏ j : Fin (q - M + 1), wS (μ ⟨j.val, by omega⟩)) * wS b ^ (M - a) := by
            have heq_len : q - a + 1 = (q - M + 1) + (M - a) := by omega
            have hcast :
                ∏ j : Fin (q - a + 1), wS (μ ⟨j.val, by omega⟩) =
                  ∏ j : Fin ((q - M + 1) + (M - a)), wS (μ ⟨j.val, by omega⟩) := by
              refine Fintype.prod_equiv (finCongr heq_len) _ _ fun j ↦ rfl
            rw [hcast, Fin.prod_univ_add]
            congr 1
            have htail : ∀ j : Fin (M - a), μ ⟨(q - M + 1) + j.val, by omega⟩ = b := by
              intro j
              have hk := ((hM M hMq).mpr le_rfl) ⟨M - 1 - j.val, by omega⟩
              have hfin : (⟨q - (M - 1 - j.val), by omega⟩ : Fin (q + 1)) =
                  ⟨(q - M + 1) + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [← hfin]; exact hk
            simp only [Fin.val_natAdd, htail, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hprod_split]; ring
        rw [hsum_eq]
        have hbinom :
            ∑ a ∈ Finset.range (M + 1), (|c| ^ a / (a.factorial : ℝ)) * wS b ^ (M - a) ≤
              (|c| + wS b) ^ M := by
          rw [add_pow]
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have haM : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have hfac : (1 : ℝ) ≤ (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
          have hch : (1 : ℝ) ≤ (M.choose a : ℝ) := by exact_mod_cast Nat.choose_pos haM
          have h1 : |c| ^ a / (a.factorial : ℝ) ≤ |c| ^ a :=
            div_le_self (pow_nonneg (abs_nonneg c) a) hfac
          have h2 : |c| ^ a * wS b ^ (M - a) ≤ |c| ^ a * wS b ^ (M - a) * (M.choose a : ℝ) :=
            le_mul_of_one_le_right (mul_nonneg (pow_nonneg (abs_nonneg c) a)
              (pow_nonneg (schedWeight_nonneg S b) _)) hch
          exact (mul_le_mul_of_nonneg_right h1 (pow_nonneg (schedWeight_nonneg S b) _)).trans h2
        have hprod_ge :
            (∏ j : Fin (q - M + 1), wS (μ ⟨j.val, by omega⟩)) * wL b ^ M ≤
              ∏ i : Fin (q + 1), wL (μ i) := by
          have heq_len : q + 1 = (q - M + 1) + M := by omega
          have hcast :
              ∏ i : Fin (q + 1), wL (μ i) =
                ∏ i : Fin ((q - M + 1) + M), wL (μ ⟨i.val, by omega⟩) := by
            refine Fintype.prod_equiv (finCongr heq_len) _ _ fun i ↦ rfl
          conv_rhs => rw [hcast, Fin.prod_univ_add]
          have htail : ∀ j : Fin M, μ ⟨(q - M + 1) + j.val, by omega⟩ = b := by
            intro j
            have hk := ((hM M hMq).mpr le_rfl) ⟨M - 1 - j.val, by omega⟩
            have hfin : (⟨q - (M - 1 - j.val), by omega⟩ : Fin (q + 1)) =
                ⟨(q - M + 1) + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [← hfin]; exact hk
          simp only [Fin.val_natAdd, htail, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (schedWeight_nonneg _ b) M)
          exact Finset.prod_le_prod₀ (fun j _ ↦ schedWeight_nonneg S _) (fun j _ ↦ hw_mono _)
        calc
          (∏ j : Fin (q - M + 1), wS (μ ⟨j.val, by omega⟩)) *
              ∑ a ∈ Finset.range (M + 1), (|c| ^ a / (a.factorial : ℝ)) * wS b ^ (M - a)
              ≤ (∏ j : Fin (q - M + 1), wS (μ ⟨j.val, by omega⟩)) * (|c| + wS b) ^ M :=
                mul_le_mul_of_nonneg_left hbinom
                  (Finset.prod_nonneg fun j _ ↦ schedWeight_nonneg S _)
          _ = (∏ j : Fin (q - M + 1), wS (μ ⟨j.val, by omega⟩)) * wL b ^ M := by rw [← hwb]
          _ ≤ ∏ i : Fin (q + 1), wL (μ i) := hprod_ge
    -- Now rewrite the LHS sum over (a, ν) as a sum over μ : Fin (q + 1) → Bool!
    have hlhs_eq :
        (if q = 0 then |c| * ‖applyAds ops (H b)‖ else 0) +
          ∑ a ∈ Finset.range (q + 1),
            (|c| ^ a / (a.factorial : ℝ)) *
              ∑ ν : Fin (q - a + 1) → Bool,
                (∏ i : Fin (q - a + 1), schedWeight S (ν i)) *
                  ‖applyAds (ops ++ List.replicate a (H b) ++
                    (List.ofFn fun i : Fin (q - a) ↦ H (ν i.succ)).reverse) (H (ν 0))‖ =
        ∑ μ : Fin (q + 1) → Bool,
          ((if q = 0 ∧ μ 0 = b then |c| else 0) +
            ∑ a ∈ Finset.range (q + 1),
              if ∀ k : Fin a, μ ⟨q - k.val, by omega⟩ = b then
                (|c| ^ a / (a.factorial : ℝ)) *
                  ∏ j : Fin (q - a + 1), schedWeight S (μ ⟨j.val, by omega⟩)
              else 0) *
            ‖applyAds (ops ++ (List.ofFn fun i : Fin q ↦ H (μ i.succ)).reverse) (H (μ 0))‖ := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · by_cases hq0 : q = 0
        · subst hq0
          simp only [↓reduceIte, true_and]
          rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ b)]
          · simp
          · intro μ _ hμ
            have hne : μ 0 ≠ b := fun h ↦ hμ (funext fun i ↦ by fin_cases i; exact h)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp [hq0]
      · simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have haq : a ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        rw [Finset.mul_sum]
        symm
        simp_rw [ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij
          (fun μ _ ↦ fun j : Fin (q - a + 1) ↦ μ ⟨j.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro μ₁ hμ₁ μ₂ hμ₂ heq
          rw [Finset.mem_filter] at hμ₁ hμ₂
          funext i
          by_cases hi : i.val ≤ q - a
          · exact congrFun heq ⟨i.val, by omega⟩
          · have h1 := hμ₁.2 ⟨q - i.val, by omega⟩
            have h2 := hμ₂.2 ⟨q - i.val, by omega⟩
            have hidx : q - (q - i.val) = i.val := by omega
            simpa [hidx] using h1.trans h2.symm
        · intro ν _
          let μ : Fin (q + 1) → Bool := fun i ↦
            if h : i.val ≤ q - a then ν ⟨i.val, by omega⟩ else b
          refine ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k ↦ ?_⟩, ?_⟩
          · have hnot : ¬(q - k.val ≤ q - a) := by omega
            simp [μ, hnot]
          · funext j
            have hj : j.val ≤ q - a := by omega
            simp [μ, hj]
        · intro μ hμ
          rw [Finset.mem_filter] at hμ
          rw [mul_assoc]
          congr 2
          rw [List.append_assoc]
          congr 3
          apply List.ext_getElem
          · simp; omega
          · intro idx h1 h2
            simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn,
              List.getElem_append, List.length_replicate, List.getElem_replicate]
            by_cases hlt : idx < a
            · simp only [hlt, ↓reduceDIte]
              have hk := hμ.2 ⟨idx, hlt⟩
              have hfin : (⟨q - idx, by omega⟩ : Fin (q + 1)) =
                  (⟨q - 1 - idx, by omega⟩ : Fin q).succ := Fin.ext (by simp; omega)
              rw [← hfin]
              exact congrArg H hk
            · simp only [hlt, ↓reduceDIte]
              congr 2; ext; simp; omega
    rw [hlhs_eq]
    refine Finset.sum_le_sum fun μ _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hq_case μ) (norm_nonneg _)

/-- Main operator-level Childs et al. (2021) commutator-scaling Trotter error bound for a single
step of `S_{2k}(t)` (Section II.C, Eq. 11). -/
private theorem suzukiOp_single_step_error {k : ℕ} (hk : 1 ≤ k) {A B : EuclideanOp ι}
    (hA : star A = -A) (hB : star B = -B) {t : ℝ} (ht : 0 ≤ t) :
    ‖NormedSpace.exp ((t : ℂ) • (A + B)) - suzukiOp k A B t‖ ≤
      ((suzukiStages k : ℝ) ^ (2 * k + 1) *
        (∑ μ : Fin (2 * k + 1) → Bool,
          ‖applyAds ((List.ofFn fun i : Fin (2 * k) ↦ if μ i.succ then B else A).reverse)
            (if μ 0 then B else A)‖) * t ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℝ) := by
  -- Build the schedule S : List (Bool × ℝ) representing suzukiOp k A B t!
  let S : List (Bool × ℝ) :=
    (suzukiTimes k).flatMap fun w ↦ [(true, w / 2), (false, w), (true, w / 2)]
  let Hfun : Bool → EuclideanOp ι := fun b ↦ if b then B else A
  let L : List (ℝ × EuclideanOp ι) := S.map fun p ↦ (p.2, Hfun p.1)
  have hS_prod : ∀ τ : ℝ, expListProd L τ = suzukiOp k A B τ := by
    intro τ
    have hflat : ∀ ts : List ℝ,
        expListProd ((ts.flatMap fun w ↦ [(true, w / 2), (false, w), (true, w / 2)]).map
          fun p ↦ (p.2, Hfun p.1)) τ = (ts.map fun w ↦ s2Op A B (w * τ)).prod := by
      intro ts
      induction ts with
      | nil => simp [expListProd]
      | cons w ts ih =>
        simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.nil_append,
          expListProd, Hfun, ↓reduceIte, Bool.false_eq_true, List.prod_cons, ih, s2Op_eq]
        have hhalf : w / 2 * τ = w * τ / 2 := by ring
        rw [hhalf]; simp only [mul_assoc]
    rw [suzukiOp_eq]
    exact hflat (suzukiTimes k)
  have hskew : ∀ p ∈ L, star p.2 = -p.2 := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨⟨b, c⟩, _, rfl⟩
    cases b
    · simpa [Hfun] using hA
    · simpa [Hfun] using hB
  -- Check schedule weights ≤ Υ_{2k}:
  have hweight_false : schedWeight S false ≤ (suzukiStages k : ℝ) := by
    have hwf : ∀ ts : List ℝ,
        schedWeight (ts.flatMap fun w ↦ [(true, w / 2), (false, w), (true, w / 2)]) false =
          (ts.map abs).sum := by
      intro ts
      induction ts with
      | nil => simp [schedWeight]
      | cons w ts ih =>
        unfold schedWeight at ih ⊢
        rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ih]
        simp
    rw [hwf]
    exact suzukiTimes_abs_sum_le hk
  have hweight_true : schedWeight S true ≤ (suzukiStages k : ℝ) := by
    have hwt : ∀ ts : List ℝ,
        schedWeight (ts.flatMap fun w ↦ [(true, w / 2), (false, w), (true, w / 2)]) true =
          (ts.map abs).sum := by
      intro ts
      induction ts with
      | nil => simp [schedWeight]
      | cons w ts ih =>
        unfold schedWeight at ih ⊢
        rw [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append, ih]
        simp [abs_div]
    rw [hwt]
    exact suzukiTimes_abs_sum_le hk
  -- From Suzuki's order-2k theorem, show expListGen L τ - (A + B) = O(τ^{2k}).
  have hgen_O : (fun τ : ℝ ↦ expListGen L τ - (A + B)) =O[𝓝 0] (fun τ : ℝ ↦ τ ^ (2 * k)) := by
    let g : ℝ → EuclideanOp ι := fun τ ↦
      NormedSpace.exp (((-τ : ℝ) : ℂ) • (A + B)) * suzukiOp k A B τ - 1
    have hg_smooth : ContDiff ℝ (2 * k + 2) g := by
      have h1 : ContDiff ℝ (2 * k + 2)
          (fun τ : ℝ ↦ NormedSpace.exp (((-τ : ℝ) : ℂ) • (A + B))) := by
        have heq : (fun τ : ℝ ↦ NormedSpace.exp (((-τ : ℝ) : ℂ) • (A + B))) =
            (fun τ : ℝ ↦ NormedSpace.exp ((((-1 : ℝ) * τ : ℝ) : ℂ) • (A + B))) := by
          funext τ; simp
        rw [heq]; exact contDiff_exp_mul_real (-1) (A + B) (2 * k + 2)
      exact (h1.mul (contDiff_suzukiOp k A B (2 * k + 2))).sub contDiff_const
    have hdg_O : deriv g =O[𝓝 0] (fun τ : ℝ ↦ τ ^ (2 * k)) :=
      deriv_isBigO_of_isBigO hg_smooth (suzukiOp_order hk A B)
    have hdg_eq : ∀ τ : ℝ, deriv g τ =
        NormedSpace.exp (((-τ : ℝ) : ℂ) • (A + B)) * (expListGen L τ - (A + B)) *
          suzukiOp k A B τ := by
      intro τ
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((-u : ℝ) : ℂ) • (A + B)))
          (NormedSpace.exp (((-τ : ℝ) : ℂ) • (A + B)) * (-(A + B))) τ := by
        convert hasDerivAt_exp_mul_real (-1) (A + B) τ using 1
        · funext u; simp
        · simp [add_comm]
      have h2 : HasDerivAt (suzukiOp k A B) (expListGen L τ * suzukiOp k A B τ) τ := by
        have heq : suzukiOp k A B = expListProd L := (funext hS_prod).symm
        rw [heq]; exact hasDerivAt_expListProd L τ
      have hg' := (h1.mul h2).sub (hasDerivAt_const τ (1 : EuclideanOp ι))
      have hdg : deriv g τ = _ := hg'.deriv
      rw [hdg]
      simp only [sub_zero, mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc]
      abel
    have hsolve : ∀ τ : ℝ, expListGen L τ - (A + B) =
        NormedSpace.exp ((τ : ℂ) • (A + B)) * deriv g τ * suzukiOp k A B (-τ) := by
      intro τ
      rw [hdg_eq τ]
      calc
        expListGen L τ - (A + B)
            = 1 * (expListGen L τ - (A + B)) * 1 := by simp
        _ = (NormedSpace.exp ((τ : ℂ) • (A + B)) * NormedSpace.exp (((-τ : ℝ) : ℂ) • (A + B))) *
              (expListGen L τ - (A + B)) * (suzukiOp k A B τ * suzukiOp k A B (-τ)) := by
              rw [exp_real_mul_neg]
              have hsym : suzukiOp k A B τ * suzukiOp k A B (-τ) = 1 := by
                simpa using suzukiOp_symm hk A B (-τ)
              rw [hsym]
        _ = _ := by simp only [mul_assoc]
    simp_rw [hsolve]
    have hU_bdd : (fun τ : ℝ ↦ NormedSpace.exp ((τ : ℂ) • (A + B))) =O[𝓝 0]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_of_tendsto (y := NormedSpace.exp ((0 : ℂ) • (A + B)))
        ((contDiff_exp_real (A + B) 0).continuous.continuousAt) one_ne_zero
    have hS_bdd : (fun τ : ℝ ↦ suzukiOp k A B (-τ)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_of_tendsto (y := suzukiOp k A B (-(0 : ℝ)))
        (((contDiff_suzukiOp k A B 0).continuous.comp continuous_neg).continuousAt) one_ne_zero
    simpa using (hU_bdd.mul hdg_O).mul hS_bdd
  -- Therefore the degree `< 2k` polynomial part of `expListGen L τ - (A + B)` vanishes identically!
  have hgen_eq_rem : ∀ τ : ℝ, expListGen L τ - (A + B) = genRem L (2 * k) τ := by
    have hpoly_O :
        (fun τ : ℝ ↦ ∑ j ∈ Finset.range (2 * k),
          (τ ^ j) • (genPoly L j - if j = 0 then (A + B) else 0)) =O[𝓝 0]
          (fun τ : ℝ ↦ τ ^ (2 * k)) := by
      have heq :
          (fun τ : ℝ ↦ ∑ j ∈ Finset.range (2 * k),
            (τ ^ j) • (genPoly L j - if j = 0 then (A + B) else 0)) =
          fun τ : ℝ ↦ (expListGen L τ - (A + B)) - genRem L (2 * k) τ := by
        funext τ
        rw [expListGen_eq_poly_add_rem L (2 * k) (by omega) τ]
        have hAB : A + B = ∑ j ∈ Finset.range (2 * k),
            (τ ^ j) • (if j = 0 then (A + B) else 0) := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        have hreal :
            ∑ j ∈ Finset.range (2 * k), ((τ ^ j : ℝ) : ℂ) • genPoly L j =
              ∑ j ∈ Finset.range (2 * k), (τ ^ j) • genPoly L j :=
          Finset.sum_congr rfl fun j _ ↦ ofReal_smul_op (τ ^ j) (genPoly L j)
        rw [hreal, add_sub_right_comm, add_sub_cancel_right]
        conv_rhs => rw [hAB]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub]
      rw [heq]
      exact hgen_O.sub (genRem_isBigO L hskew (2 * k))
    have hzero := poly_coeff_eq_zero_of_isBigO (2 * k) _ hpoly_O
    intro τ
    rw [expListGen_eq_poly_add_rem L (2 * k) (by omega) τ]
    have hsum : ∑ j ∈ Finset.range (2 * k), ((τ ^ j : ℝ) : ℂ) • genPoly L j = A + B := by
      rw [Finset.sum_eq_single 0]
      · have h0 := hzero 0 (by omega)
        simp only [↓reduceIte, sub_eq_zero] at h0
        simp [h0]
      · intro j hj hj0
        have hj' := hzero j (Finset.mem_range.mp hj)
        simp only [hj0, ↓reduceIte, sub_zero] at hj'
        simp [hj']
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsum, add_sub_cancel_left]
  -- Duhamel's formula: S(t) - exp(t(A+B)) = ∫_0^t exp((t-τ)(A+B)) (T(τ) - (A+B)) S(τ) dτ.
  have hduhamel :
      suzukiOp k A B t - NormedSpace.exp ((t : ℂ) • (A + B)) =
        ∫ τ in (0 : ℝ)..t,
          NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * genRem L (2 * k) τ *
            suzukiOp k A B τ := by
    let φ : ℝ → EuclideanOp ι := fun τ ↦
      NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * suzukiOp k A B τ
    have hderiv_φ : ∀ τ : ℝ,
        HasDerivAt φ
          (NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * genRem L (2 * k) τ *
            suzukiOp k A B τ) τ := by
      intro τ
      have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (((t - u : ℝ) : ℂ) • (A + B)))
          (NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * (-(A + B))) τ := by
        have heq : (fun u : ℝ ↦ NormedSpace.exp (((t - u : ℝ) : ℂ) • (A + B))) =
            fun u : ℝ ↦ NormedSpace.exp ((t : ℂ) • (A + B)) *
              NormedSpace.exp ((((-1 : ℝ) * u : ℝ) : ℂ) • (A + B)) := by
          funext u; rw [← exp_real_add]; congr 2; push_cast; ring
        rw [heq]
        have hd := (hasDerivAt_exp_mul_real (-1) (A + B) τ).const_mul
          (NormedSpace.exp ((t : ℂ) • (A + B)))
        convert hd using 1
        rw [← mul_assoc, ← exp_real_add]
        congr 1
        · congr 2; push_cast; ring
        · simp [add_comm]
      have h2 : HasDerivAt (suzukiOp k A B) (expListGen L τ * suzukiOp k A B τ) τ := by
        have heq : suzukiOp k A B = expListProd L := (funext hS_prod).symm
        rw [heq]; exact hasDerivAt_expListProd L τ
      have hm := h1.mul h2
      convert hm using 1
      rw [← hgen_eq_rem τ]
      simp only [mul_neg, neg_mul, mul_sub, sub_mul, mul_assoc]
      abel
    have hcont_rem : Continuous (genRem L (2 * k)) := by
      have heq : genRem L (2 * k) = fun τ ↦ expListGen L τ - (A + B) :=
        funext fun τ ↦ (hgen_eq_rem τ).symm
      rw [heq]
      have hgen_cont : ∀ M : List (ℝ × EuclideanOp ι), Continuous (expListGen M) := by
        intro M
        induction M with
        | nil => exact continuous_const
        | cons p M ih =>
          rcases p with ⟨c, X⟩
          refine continuous_const.add ?_
          have hneg : Continuous (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • X)) := by
            have heq : (fun u : ℝ ↦ NormedSpace.exp (((-(c * u) : ℝ) : ℂ) • X)) =
                fun u : ℝ ↦ NormedSpace.exp ((((-c) * u : ℝ) : ℂ) • X) := by
              funext u; simp [neg_mul]
            rw [heq]; exact (contDiff_exp_mul_real (-c) X 0).continuous
          exact ((contDiff_exp_mul_real c X 0).continuous.mul ih).mul hneg
      exact (hgen_cont L).sub continuous_const
    have hcont_int : Continuous (fun τ : ℝ ↦
        NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * genRem L (2 * k) τ *
          suzukiOp k A B τ) := by
      have h1 : Continuous (fun τ : ℝ ↦ NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B))) :=
        (contDiff_exp_real (A + B) 0).continuous.comp (continuous_const.sub continuous_id)
      exact (h1.mul hcont_rem).mul (contDiff_suzukiOp k A B 0).continuous
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hderiv_φ τ)
      (hcont_int.intervalIntegrable 0 t)
    have hφt : φ t = suzukiOp k A B t := by simp [φ, NormedSpace.exp_zero]
    have hφ0 : φ 0 = NormedSpace.exp ((t : ℂ) • (A + B)) := by
      have hS0 : suzukiOp k A B 0 = 1 := by
        rw [← hS_prod 0]
        have h0 : ∀ M : List (ℝ × EuclideanOp ι), expListProd M 0 = 1 := by
          intro M
          induction M with
          | nil => rfl
          | cons p M ih => simp [expListProd, NormedSpace.exp_zero, ih]
        exact h0 L
      simp [φ, hS0]
    rw [hφt, hφ0] at hftc
    exact hftc.symm
  -- Bound the Duhamel integral norm using unitary invariance and `norm_genRem_le`!
  have hS_norm_le : ∀ τ : ℝ, ∀ Z : EuclideanOp ι, ‖Z * suzukiOp k A B τ‖ ≤ ‖Z‖ := by
    intro τ Z
    rw [← hS_prod τ]
    have hprod_le : ∀ M : List (ℝ × EuclideanOp ι), (∀ p ∈ M, star p.2 = -p.2) →
        ∀ Z : EuclideanOp ι, ‖Z * expListProd M τ‖ ≤ ‖Z‖ := by
      intro M hM
      induction M with
      | nil => intro Z; simp [expListProd]
      | cons p M ih =>
        rcases p with ⟨c, X⟩
        intro Z
        have hX := hM (c, X) List.mem_cons_self
        have hM' : ∀ p' ∈ M, star p'.2 = -p'.2 := fun p' hp' ↦ hM p' (List.mem_cons_of_mem _ hp')
        simp only [expListProd, ← mul_assoc]
        refine (ih hM' _).trans ?_
        have hle1 : ‖NormedSpace.exp (((c * τ : ℝ) : ℂ) • X)‖ ≤ 1 :=
          norm_exp_skewAdjoint_le_one hX (c * τ)
        calc
          ‖Z * NormedSpace.exp (((c * τ : ℝ) : ℂ) • X)‖
              ≤ ‖Z‖ * ‖NormedSpace.exp (((c * τ : ℝ) : ℂ) • X)‖ := norm_mul_le _ _
          _ ≤ ‖Z‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
          _ = ‖Z‖ := mul_one _
    exact hprod_le L hskew Z
  have hAB_skew : star (A + B) = -(A + B) := by rw [star_add, hA, hB, neg_add]
  have hpt : ∀ τ ∈ Set.Ioc (0 : ℝ) t,
      ‖NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * genRem L (2 * k) τ * suzukiOp k A B τ‖ ≤
        τ ^ (2 * k) * genBoundSum L (2 * k) [] := by
    intro τ hτ
    calc
      ‖NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * genRem L (2 * k) τ * suzukiOp k A B τ‖
          ≤ ‖NormedSpace.exp (((t - τ : ℝ) : ℂ) • (A + B)) * genRem L (2 * k) τ‖ :=
            hS_norm_le τ _
      _ ≤ ‖genRem L (2 * k) τ‖ := norm_exp_skewAdjoint_mul_le hAB_skew (t - τ) _
      _ ≤ τ ^ (2 * k) * genBoundSum L (2 * k) [] :=
            norm_genRem_le L hskew (2 * k) (by omega) hτ.1.le
  rw [norm_sub_rev, hduhamel]
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le ht
    (Filter.Eventually.of_forall hpt)
    (Continuous.intervalIntegrable (μ := MeasureTheory.volume)
      ((continuous_pow (2 * k)).mul continuous_const) 0 t)
  have hint_eval :
      ∫ τ in (0 : ℝ)..t, τ ^ (2 * k) * genBoundSum L (2 * k) [] =
        (genBoundSum L (2 * k) [] * t ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℝ) := by
    have hpow_int : ∫ τ in (0 : ℝ)..t, τ ^ (2 * k) =
        t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun u : ℝ ↦ u ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (s ^ (2 * k)) s := by
        intro s _
        have h1 := (hasDerivAt_pow (2 * k + 1) s).div_const ((2 * k + 1 : ℕ) : ℝ)
        convert h1 using 1
        have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow (2 * k)).intervalIntegrable 0 t)
      simpa using hftc
    rw [intervalIntegral.integral_mul_const, hpow_int]
    ring
  rw [hint_eval] at hint_le
  have hgb_le :
      genBoundSum L (2 * k) [] ≤
        (suzukiStages k : ℝ) ^ (2 * k + 1) *
          ∑ μ : Fin (2 * k + 1) → Bool,
            ‖applyAds ((List.ofFn fun i : Fin (2 * k) ↦ if μ i.succ then B else A).reverse)
              (if μ 0 then B else A)‖ := by
    have h1 := genBoundSum_le_schedWeight Hfun S (2 * k) []
    rw [Finset.mul_sum]
    refine h1.trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    simp only [List.nil_append]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hprod : ∏ i : Fin (2 * k + 1), schedWeight S (μ i) ≤
        ∏ _i : Fin (2 * k + 1), (suzukiStages k : ℝ) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ schedWeight_nonneg S _) fun i _ ↦ ?_
      cases μ i
      · exact hweight_false
      · exact hweight_true
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
  calc
    ‖∫ τ in (0 : ℝ)..t, _‖
        ≤ (genBoundSum L (2 * k) [] * t ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℝ) := hint_le
    _ ≤ (((suzukiStages k : ℝ) ^ (2 * k + 1) *
          ∑ μ : Fin (2 * k + 1) → Bool,
            ‖applyAds ((List.ofFn fun i : Fin (2 * k) ↦ if μ i.succ then B else A).reverse)
              (if μ 0 then B else A)‖) * t ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgb_le (pow_nonneg ht _)) (by positivity)

/-- Telescoping power bound for unitaries: `‖U^r - V^r‖ ≤ r * ‖U - V‖`. -/
private lemma norm_pow_sub_pow_le_of_unitary {U V : EuclideanOp ι}
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (r : ℕ) :
    ‖U ^ r - V ^ r‖ ≤ (r : ℝ) * ‖U - V‖ := by
  have hUpow : ∀ m : ℕ, ‖U ^ m‖ ≤ 1 := by
    intro m
    induction m with
    | zero => exact opNorm_one_le
    | succ m ihm =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans
        ((mul_le_mul ihm hU (norm_nonneg _) zero_le_one).trans (by norm_num))
  induction r with
  | zero => simp
  | succ r ih =>
    have hid : U ^ (r + 1) - V ^ (r + 1) = (U - V) * U ^ r + V * (U ^ r - V ^ r) := by
      rw [pow_succ', pow_succ']; noncomm_ring
    rw [hid]
    calc
      ‖(U - V) * U ^ r + V * (U ^ r - V ^ r)‖
          ≤ ‖(U - V) * U ^ r‖ + ‖V * (U ^ r - V ^ r)‖ := norm_add_le _ _
      _ ≤ ‖U - V‖ * ‖U ^ r‖ + ‖V‖ * ‖U ^ r - V ^ r‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖U - V‖ * 1 + 1 * ((r : ℝ) * ‖U - V‖) :=
            add_le_add (mul_le_mul_of_nonneg_left (hUpow r) (norm_nonneg _))
              (mul_le_mul hV ih (norm_nonneg _) zero_le_one)
      _ = ((r + 1 : ℕ) : ℝ) * ‖U - V‖ := by push_cast; ring

end TrotterErrorProof

/-- Section II.C, Eq. (11) (Childs et al. 2021): for skew-Hermitian matrices `H₁, H₂`,
order `q = 2k` (`k ≥ 1`), step count `r ≥ 1`, and `t ≥ 0`,
`‖exp(t(H₁ + H₂)) - S_{2k}(t/r)^r‖₂ ≤ 2 Υ_{2k}^{2k+1} δ_{2k} t^{2k+1} / (r^{2k}(2k+1))`. -/
theorem suzukiMatrix_trotter_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) {H₁ H₂ : Matrix ι ι ℂ}
    (hH₁ : H₁ᴴ = -H₁) (hH₂ : H₂ᴴ = -H₂) {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (NormedSpace.exp ((t : ℂ) • (H₁ + H₂)) - (suzukiMatrix k H₁ H₂ (t / r)) ^ r)‖ ≤
      (2 * (suzukiStages k : ℝ) ^ (2 * k + 1) * nestedCommNormSum (2 * k) H₁ H₂ *
        t ^ (2 * k + 1)) / ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) := by
  let e := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
  let A : EuclideanOp ι := e H₁
  let B : EuclideanOp ι := e H₂
  have hA : star A = -A := by rw [← map_star, Matrix.star_eq_conjTranspose, hH₁, map_neg]
  have hB : star B = -B := by rw [← map_star, Matrix.star_eq_conjTranspose, hH₂, map_neg]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have htr : 0 ≤ t / (r : ℝ) := div_nonneg ht hr_pos.le
  have hU_pow : NormedSpace.exp ((t : ℂ) • (A + B)) =
      (NormedSpace.exp (((t / (r : ℝ) : ℝ) : ℂ) • (A + B))) ^ r := by
    have hmul : ∀ m : ℕ, (NormedSpace.exp (((t / (r : ℝ) : ℝ) : ℂ) • (A + B))) ^ m =
        NormedSpace.exp (((((m : ℝ) * (t / (r : ℝ)) : ℝ) : ℂ)) • (A + B)) := by
      intro m
      induction m with
      | zero => simp [NormedSpace.exp_zero]
      | succ m ih =>
        rw [pow_succ, ih, ← exp_real_add]
        congr 2; push_cast; ring
    rw [hmul r, mul_div_cancel₀ t hr_pos.ne']
  have hnorm_unitary : ∀ X : EuclideanOp ι, star X = -X → ∀ s : ℝ,
      ‖NormedSpace.exp ((s : ℂ) • X)‖ ≤ 1 := fun _ hX s ↦ norm_exp_skewAdjoint_le_one hX s
  have hU1 : ‖NormedSpace.exp (((t / (r : ℝ) : ℝ) : ℂ) • (A + B))‖ ≤ 1 :=
    hnorm_unitary (A + B) (by rw [star_add, hA, hB, neg_add]) (t / (r : ℝ))
  have hV1 : ‖suzukiOp k A B (t / (r : ℝ))‖ ≤ 1 := by
    have hlist : ∀ ts : List ℝ, ‖(ts.map fun w ↦ s2Op A B (w * (t / (r : ℝ)))).prod‖ ≤ 1 := by
      intro ts
      induction ts with
      | nil => exact opNorm_one_le
      | cons w ts ih =>
        simp only [List.map_cons, List.prod_cons]
        have hs2 : ‖s2Op A B (w * (t / (r : ℝ)))‖ ≤ 1 := by
          simp only [s2Op_eq]
          calc
            ‖NormedSpace.exp (((w * (t / ↑r) / 2 : ℝ) : ℂ) • B) *
                NormedSpace.exp (((w * (t / ↑r) : ℝ) : ℂ) • A) *
                NormedSpace.exp (((w * (t / ↑r) / 2 : ℝ) : ℂ) • B)‖
                ≤ ‖NormedSpace.exp (((w * (t / ↑r) / 2 : ℝ) : ℂ) • B)‖ *
                    ‖NormedSpace.exp (((w * (t / ↑r) : ℝ) : ℂ) • A)‖ *
                    ‖NormedSpace.exp (((w * (t / ↑r) / 2 : ℝ) : ℂ) • B)‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ 1 * 1 * 1 :=
                  mul_le_mul (mul_le_mul (hnorm_unitary B hB _) (hnorm_unitary A hA _)
                    (norm_nonneg _) zero_le_one) (hnorm_unitary B hB _) (norm_nonneg _)
                    (by positivity)
            _ = 1 := by norm_num
        exact (norm_mul_le _ _).trans
          ((mul_le_mul hs2 ih (norm_nonneg _) zero_le_one).trans (by norm_num))
    rw [suzukiOp_eq]
    exact hlist (suzukiTimes k)
  have hmap_lhs :
      e (NormedSpace.exp ((t : ℂ) • (H₁ + H₂)) - (suzukiMatrix k H₁ H₂ (t / r)) ^ r) =
        (NormedSpace.exp (((t / (r : ℝ) : ℝ) : ℂ) • (A + B))) ^ r -
          (suzukiOp k A B (t / (r : ℝ))) ^ r := by
    rw [map_sub, toEuclideanCLM_exp, map_smul, map_add, map_pow, toEuclideanCLM_suzukiMatrix,
      hU_pow]
  have hdelta_eq :
      (∑ μ : Fin (2 * k + 1) → Bool,
        ‖applyAds ((List.ofFn fun i : Fin (2 * k) ↦ if μ i.succ then B else A).reverse)
          (if μ 0 then B else A)‖) = nestedCommNormSum (2 * k) H₁ H₂ := by
    rw [nestedCommNormSum_eq]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    have hmap_ads : ∀ (ms : List (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ),
        applyAds (ms.map e) (e X) = e (applyAds ms X) := by
      intro ms X
      induction ms with
      | nil => simp [applyAds_nil]
      | cons M ms ih =>
        simp only [List.map_cons, applyAds_cons, ih, matComm_eq, map_sub, map_mul]
    have hrev :
        (List.ofFn fun i : Fin (2 * k) ↦ if μ i.succ then B else A).reverse =
          ((List.ofFn fun i : Fin (2 * k) ↦ if μ i.succ then H₂ else H₁).reverse).map e := by
      rw [List.map_reverse, List.map_ofFn]
      congr 2; funext i
      simp only [Function.comp_apply]
      split_ifs <;> rfl
    have h0 : (if μ 0 then B else A) = e (if μ 0 then H₂ else H₁) := by
      split_ifs <;> rfl
    rw [hrev, h0, hmap_ads]
  have hstep := suzukiOp_single_step_error hk hA hB htr
  rw [hdelta_eq] at hstep
  have hdelta_nn : 0 ≤ nestedCommNormSum (2 * k) H₁ H₂ := by
    rw [nestedCommNormSum_eq]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [hmap_lhs]
  calc
    ‖(NormedSpace.exp (((t / (r : ℝ) : ℝ) : ℂ) • (A + B))) ^ r -
        (suzukiOp k A B (t / (r : ℝ))) ^ r‖
        ≤ (r : ℝ) * ‖NormedSpace.exp (((t / (r : ℝ) : ℝ) : ℂ) • (A + B)) -
            suzukiOp k A B (t / (r : ℝ))‖ := norm_pow_sub_pow_le_of_unitary hU1 hV1 r
    _ ≤ (r : ℝ) * (((suzukiStages k : ℝ) ^ (2 * k + 1) *
          nestedCommNormSum (2 * k) H₁ H₂ * (t / (r : ℝ)) ^ (2 * k + 1)) /
            ((2 * k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hstep hr_pos.le
    _ = ((suzukiStages k : ℝ) ^ (2 * k + 1) * nestedCommNormSum (2 * k) H₁ H₂ *
          t ^ (2 * k + 1)) / ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [div_pow, pow_succ]
          field_simp [hr_pos.ne']
          ring
    _ ≤ (2 * (suzukiStages k : ℝ) ^ (2 * k + 1) * nestedCommNormSum (2 * k) H₁ H₂ *
          t ^ (2 * k + 1)) / ((r : ℝ) ^ (2 * k) * ((2 * k + 1 : ℕ) : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ (suzukiStages k : ℝ) ^ (2 * k + 1) *
              nestedCommNormSum (2 * k) H₁ H₂ * t ^ (2 * k + 1) := by positivity
          linarith


end Papers.arxiv_2403_15540
