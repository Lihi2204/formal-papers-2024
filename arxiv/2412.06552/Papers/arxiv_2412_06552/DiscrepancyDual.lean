module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Discrepancy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Distribution-Free Discrepancy XOR Lemma via Linear Programming Duality

Formalization of Appendix A.3 of `arXiv:2412.06552`: the minimax Fourier `L_∞` norm
`dualNorm f = inf_μ ‖\widehat{F_μ}‖_∞`, its strong linear programming dual, its multiplicativity
under `k`-fold XOR, and the distribution-free discrepancy XOR lemma
(`theorem:DP_for_DistFree_disc`).

## Main definitions

* `dualNorm`: `inf_μ ‖\widehat{F_μ}‖_∞` over all input distributions `μ`.

## Main results

* `disc_bounds_dualNorm`: `-log₂(dualNorm f) ≤ disc(f) ≤ -log₂(dualNorm f) + 1`.
* `exists_dual_witness_dualNorm`: strong LP duality witness for `dualNorm f`.
* `dualNorm_pow_le_dualNorm_xorFun`: `(dualNorm f) ^ k ≤ dualNorm (f^{⊕ k})`.
* `direct_sum_distFree_disc`: `k · (disc(f) - 1) ≤ disc(f^{⊕ k}) ≤ k · disc(f) + 1`
  (`theorem:DP_for_DistFree_disc`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability Matrix

section DiscrepancyDual

variable {ι : Type*} [Fintype ι]

/-- Minimax Fourier `L_∞` norm `dualNorm f = inf_μ ‖\widehat{F_μ}‖_∞` (denoted `‖f‖_*` in
Appendix A.3). -/
noncomputable def dualNorm (f : (ι → ZMod 2) → Bool) : ℝ :=
  sInf (Set.range fun μ : PMF (ι → ZMod 2) => fourierInfNorm (associatedFunc f μ))

theorem dualNorm_le_fourierInfNorm (f : (ι → ZMod 2) → Bool) (μ : PMF (ι → ZMod 2)) :
    dualNorm f ≤ fourierInfNorm (associatedFunc f μ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨ν, rfl⟩
    exact fourierInfNorm_nonneg _
  · exact ⟨μ, rfl⟩

theorem dualNorm_ge_inv_two_pow (f : (ι → ZMod 2) → Bool) :
    (2 : ℝ)⁻¹ ^ Fintype.card ι ≤ dualNorm f := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨μ, rfl⟩
  exact (maxBias_ge_inv_two_pow f μ).trans (maxBias_le_fourierInfNorm f μ)

theorem dualNorm_pos (f : (ι → ZMod 2) → Bool) : 0 < dualNorm f :=
  lt_of_lt_of_le (by positivity) (dualNorm_ge_inv_two_pow f)

/-- Relation between `disc f` and `dualNorm f`:
`-log₂(dualNorm f) ≤ disc f ≤ -log₂(dualNorm f) + 1`. -/
theorem disc_bounds_dualNorm (f : (ι → ZMod 2) → Bool) :
    -Real.logb 2 (dualNorm f) ≤ disc f ∧ disc f ≤ -Real.logb 2 (dualNorm f) + 1 := by
  constructor
  · have hle : (2 : ℝ) ^ (-disc f) ≤ dualNorm f := by
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨μ, rfl⟩
      have hd : discDist f μ ≤ disc f := discDist_le_disc f μ
      have hmb : (2 : ℝ) ^ (-disc f) ≤ maxBias f μ := by
        have h1 : (2 : ℝ) ^ (-disc f) ≤ (2 : ℝ) ^ (-discDist f μ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hd)
        have h2 : (2 : ℝ) ^ (-discDist f μ) = maxBias f μ := by
          rw [discDist_eq, neg_neg]
          exact Real.rpow_logb (by norm_num) (by norm_num) (maxBias_pos f μ)
        exact h2 ▸ h1
      exact hmb.trans (maxBias_le_fourierInfNorm f μ)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hle
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  · rw [disc_le_iff]
    intro μ
    have hmb : dualNorm f ≤ 2 * maxBias f μ :=
      (dualNorm_le_fourierInfNorm f μ).trans (fourierInfNorm_le_two_mul_maxBias f μ)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (dualNorm_pos f) hmb
    rw [Real.logb_mul (by norm_num) (maxBias_pos f μ).ne',
      Real.logb_self_eq_one (by norm_num)] at hlog
    rw [discDist_eq]
    linarith

/-- Strong LP duality witness for `dualNorm f`: there exists `β : (ι → ZMod 2) → ℝ` with
`∑ z, |β z| ≤ 1` and `dualNorm f ≤ ∑ z, (-1)^{f(x) + ⟨x, z⟩} β(z)` for every `x`. -/
theorem exists_dual_witness_dualNorm [DecidableEq ι] (f : (ι → ZMod 2) → Bool) :
    ∃ β : (ι → ZMod 2) → ℝ,
      (∑ z : ι → ZMod 2, |β z| ≤ 1) ∧
      ∀ x : ι → ZMod 2,
        dualNorm f ≤
          ∑ z : ι → ZMod 2, signBool (f x) * zmod2Sign (dotProduct x z) * β z := by
  classical
  let sgn (x z : ι → ZMod 2) : ℝ := signBool (f x) * zmod2Sign (dotProduct x z)
  let A : Matrix
      ((ι → ZMod 2) ⊕ Unit ⊕ (ι → ZMod 2) ⊕ (ι → ZMod 2))
      (Unit ⊕ (ι → ZMod 2) ⊕ (ι → ZMod 2)) ℝ :=
    Matrix.of fun r c =>
      match r, c with
      | .inl x, .inl () => 1
      | .inl x, .inr (.inl z) => -sgn x z
      | .inl x, .inr (.inr z) => sgn x z
      | .inr (.inl ()), .inl () => 0
      | .inr (.inl ()), .inr (.inl _) => 1
      | .inr (.inl ()), .inr (.inr _) => 1
      | .inr (.inr (.inl z)), .inr (.inl z') => if z = z' then -1 else 0
      | .inr (.inr (.inr z)), .inr (.inr z') => if z = z' then -1 else 0
      | _, _ => 0
  let b : ((ι → ZMod 2) ⊕ Unit ⊕ (ι → ZMod 2) ⊕ (ι → ZMod 2)) → ℝ := fun r =>
    match r with
    | .inr (.inl ()) => 1
    | _ => 0
  let c : (Unit ⊕ (ι → ZMod 2) ⊕ (ι → ZMod 2)) → ℝ := fun col =>
    match col with
    | .inl () => 1
    | _ => 0
  -- Helper for evaluating diagonal indicator sums
  have hdiag_r : ∀ (g : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2),
      (∑ z' : ι → ZMod 2, g z' * if z' = z then (-1 : ℝ) else 0) = -g z := fun g z => by
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hne; simp [hne]
    · intro hz; exact (hz (Finset.mem_univ z)).elim
  have hdiag_l : ∀ (g : (ι → ZMod 2) → ℝ) (z : ι → ZMod 2),
      (∑ z' : ι → ZMod 2, (if z = z' then (-1 : ℝ) else 0) * g z') = -g z := fun g z => by
    rw [Finset.sum_eq_single z]
    · simp
    · intro z' _ hne; simp [Ne.symm hne]
    · intro hz; exact (hz (Finset.mem_univ z)).elim
  -- Primal feasibility: `w = 0`
  have hP : ∃ w, A *ᵥ w ≤ b := by
    refine ⟨0, fun r => ?_⟩
    rw [Matrix.mulVec_zero]
    cases r with
    | inl _ => simp [b]
    | inr r' =>
      cases r' with
      | inl _ => simp [b]
      | inr r'' => cases r'' <;> simp [b]
  -- Dual feasibility: uniform distribution with `t = 1`
  have hD : ∃ y, 0 ≤ y ∧ y ᵥ* A = c := by
    let μ₀ := uniformDist ι
    let y : ((ι → ZMod 2) ⊕ Unit ⊕ (ι → ZMod 2) ⊕ (ι → ZMod 2)) → ℝ := fun r =>
      match r with
      | .inl x => (μ₀ x).toReal
      | .inr (.inl ()) => 1
      | .inr (.inr (.inl z)) => 1 - ∑ x : ι → ZMod 2, (μ₀ x).toReal * sgn x z
      | .inr (.inr (.inr z)) => 1 + ∑ x : ι → ZMod 2, (μ₀ x).toReal * sgn x z
    have habs : ∀ z, |∑ x : ι → ZMod 2, (μ₀ x).toReal * sgn x z| ≤ 1 := fun z => by
      calc
        |∑ x : ι → ZMod 2, (μ₀ x).toReal * sgn x z|
          ≤ ∑ x : ι → ZMod 2, |(μ₀ x).toReal * sgn x z| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x : ι → ZMod 2, (μ₀ x).toReal := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_signBool,
              abs_zmod2Sign, mul_one, mul_one]
        _ = 1 := PMF.sum_toReal μ₀
    refine ⟨y, ?_, ?_⟩
    · intro r
      cases r with
      | inl x => exact ENNReal.toReal_nonneg
      | inr r' =>
        cases r' with
        | inl u => norm_num [y]
        | inr r'' =>
          cases r'' with
          | inl z =>
            change 0 ≤ 1 - ∑ x : ι → ZMod 2, (μ₀ x).toReal * sgn x z
            linarith [(abs_le.mp (habs z)).2]
          | inr z =>
            change 0 ≤ 1 + ∑ x : ι → ZMod 2, (μ₀ x).toReal * sgn x z
            linarith [(abs_le.mp (habs z)).1]
    · ext col
      cases col with
      | inl u =>
        cases u
        simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, y, c, PMF.sum_toReal]
      | inr col' =>
        cases col' with
        | inl z =>
          simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, y, c,
            Fintype.sum_unique, mul_neg, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
            hdiag_r, Finset.sum_neg_distrib]
          ring
        | inr z =>
          simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, y, c,
            Fintype.sum_unique, mul_one, mul_zero, Finset.sum_const_zero, hdiag_r]
          ring
  -- Strong LP duality!
  obtain ⟨v, ⟨⟨w, hw, hwc⟩, _⟩, ⟨⟨y, ⟨hy0, hyA⟩, hyb⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct A b c hP hD
  -- Every dual feasible `y` gives a PMF `μ` with `‖\widehat{F_μ}‖_∞ ≤ y ⬝ᵥ b`, so `dualNorm f ≤ v`.
  have hdual_le_v : dualNorm f ≤ v := by
    have hsum1 : ∑ x : ι → ZMod 2, y (.inl x) = 1 := by
      have h := congr_fun hyA (.inl ())
      simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, c] using h
    let μ : PMF (ι → ZMod 2) :=
      PMF.ofFintype (fun x => ENNReal.ofReal (y (.inl x))) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hy0 (.inl x)), hsum1, ENNReal.ofReal_one])
    have hμ_toReal : ∀ x, (μ x).toReal = y (.inl x) := fun x =>
      ENNReal.toReal_ofReal (hy0 (.inl x))
    have hval : y ⬝ᵥ b = y (.inr (.inl ())) := by
      simp [dotProduct, Fintype.sum_sum_type, b]
    have hnorm : fourierInfNorm (associatedFunc f μ) ≤ y (.inr (.inl ())) := by
      rw [fourierInfNorm_le_iff]
      intro z
      rw [fourierTransform_associatedFunc, abs_le]
      have hplus := congr_fun hyA (.inr (.inl z))
      have hminus := congr_fun hyA (.inr (.inr z))
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, c,
        Fintype.sum_unique, mul_neg, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
        zero_add, hdiag_r, Finset.sum_neg_distrib] at hplus hminus
      have hsum_eq :
          (∑ x : ι → ZMod 2, signBool (f x) * (μ x).toReal * zmod2Sign (dotProduct x z)) =
            ∑ x : ι → ZMod 2, y (.inl x) * sgn x z := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hμ_toReal x]
        simp only [sgn]
        ring
      rw [hsum_eq]
      have hp0 : 0 ≤ y (.inr (.inr (.inl z))) := hy0 _
      have hm0 : 0 ≤ y (.inr (.inr (.inr z))) := hy0 _
      constructor <;> linarith
    calc
      dualNorm f ≤ fourierInfNorm (associatedFunc f μ) := dualNorm_le_fourierInfNorm f μ
      _ ≤ y (.inr (.inl ())) := hnorm
      _ = v := hval ▸ hyb
  -- Extract `β z = w (.inr (.inl z)) - w (.inr (.inr z))` from the primal maximizer `w`
  let β : (ι → ZMod 2) → ℝ := fun z => w (.inr (.inl z)) - w (.inr (.inr z))
  have hwp : ∀ z, 0 ≤ w (.inr (.inl z)) := fun z => by
    have h := hw (.inr (.inr (.inl z)))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, b,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero, hdiag_l] at h
    linarith
  have hwm : ∀ z, 0 ≤ w (.inr (.inr z)) := fun z => by
    have h := hw (.inr (.inr (.inr z)))
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, b,
      zero_mul, Finset.sum_const_zero, zero_add, hdiag_l] at h
    linarith
  have hv_eq : w (.inl ()) = v := by
    simpa [dotProduct, Fintype.sum_sum_type, c] using hwc
  refine ⟨β, ?_, ?_⟩
  · have hsum_le : ∑ z : ι → ZMod 2, (w (.inr (.inl z)) + w (.inr (.inr z))) ≤ 1 := by
      have h := hw (.inr (.inl ()))
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, b, Finset.sum_add_distrib] using h
    calc
      ∑ z : ι → ZMod 2, |β z|
        ≤ ∑ z : ι → ZMod 2, (w (.inr (.inl z)) + w (.inr (.inr z))) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have h1 := hwp z
          have h2 := hwm z
          rw [abs_le]
          constructor <;> linarith
      _ ≤ 1 := hsum_le
  · intro x
    have hx := hw (.inl x)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, A, Matrix.of_apply, b,
      Fintype.sum_unique, one_mul, neg_mul] at hx
    have hcomb :
        (∑ z : ι → ZMod 2, -(sgn x z * w (.inr (.inl z)))) +
          (∑ z : ι → ZMod 2, sgn x z * w (.inr (.inr z))) =
        -∑ z : ι → ZMod 2, sgn x z * β z := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ => by simp only [β]; ring
    rw [hcomb] at hx
    linarith [hdual_le_v, hv_eq]

/-- Multiplicative lower bound for `dualNorm` under `k`-fold XOR:
`(dualNorm f) ^ k ≤ dualNorm (f^{⊕ k})`. -/
theorem dualNorm_pow_le_dualNorm_xorFun (k : ℕ) (f : (ι → ZMod 2) → Bool) :
    (dualNorm f) ^ k ≤ dualNorm (xorFun k f) := by
  classical
  obtain ⟨β₀, hβ₀_norm, hβ₀_val⟩ := exists_dual_witness_dualNorm f
  let β : (Fin k × ι → ZMod 2) → ℝ := fun z => ∏ i : Fin k, β₀ (fun j => z (i, j))
  have hβ_norm : ∑ z : Fin k × ι → ZMod 2, |β z| ≤ 1 := by
    have heq :
        (∑ z : Fin k × ι → ZMod 2, |β z|) =
          ∏ _i : Fin k, ∑ z' : ι → ZMod 2, |β₀ z'| := by
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun z => ?_
      simp only [β, Finset.abs_prod]
      rfl
    rw [heq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hβ₀_norm
  have hβ_val : ∀ x : Fin k × ι → ZMod 2,
      (dualNorm f) ^ k ≤
        ∑ z : Fin k × ι → ZMod 2,
          signBool (xorFun k f x) * zmod2Sign (dotProduct x z) * β z := by
    intro x
    have heq :
        (∑ z : Fin k × ι → ZMod 2,
            signBool (xorFun k f x) * zmod2Sign (dotProduct x z) * β z) =
          ∏ i : Fin k,
            ∑ z' : ι → ZMod 2,
              signBool (f fun j => x (i, j)) *
                zmod2Sign (dotProduct (fun j => x (i, j)) z') * β₀ z' := by
      rw [Fintype.prod_sum]
      refine Fintype.sum_equiv (Equiv.curry (Fin k) ι (ZMod 2)) _ _ fun z => ?_
      have hdot : dotProduct x z =
          ∑ i : Fin k, dotProduct (fun j => x (i, j)) (fun j => z (i, j)) := by
        simp [dotProduct, Fintype.sum_prod_type]
      simp only [signBool_xorFun, hdot, zmod2Sign_sum, β, ← Finset.prod_mul_distrib]
      rfl
    rw [heq]
    calc
      (dualNorm f) ^ k = ∏ _i : Fin k, dualNorm f := by simp
      _ ≤ ∏ i : Fin k,
            ∑ z' : ι → ZMod 2,
              signBool (f fun j => x (i, j)) *
                zmod2Sign (dotProduct (fun j => x (i, j)) z') * β₀ z' :=
          Finset.prod_le_prod₀ (fun _ _ => (dualNorm_pos f).le)
            (fun i _ => hβ₀_val (fun j => x (i, j)))
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨ν, rfl⟩
  calc
    (dualNorm f) ^ k
      = (∑ x : Fin k × ι → ZMod 2, (ν x).toReal) * (dualNorm f) ^ k := by
          rw [PMF.sum_toReal, one_mul]
    _ = ∑ x : Fin k × ι → ZMod 2, (ν x).toReal * (dualNorm f) ^ k := by
          rw [Finset.sum_mul]
    _ ≤ ∑ x : Fin k × ι → ZMod 2,
          (ν x).toReal * ∑ z : Fin k × ι → ZMod 2,
            signBool (xorFun k f x) * zmod2Sign (dotProduct x z) * β z :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hβ_val x) ENNReal.toReal_nonneg
    _ = ∑ z : Fin k × ι → ZMod 2,
          β z * fourierTransform (associatedFunc (xorFun k f) ν) z := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [fourierTransform_associatedFunc, Finset.mul_sum]
          convert Finset.sum_congr rfl fun x _ => (by ring :
            (ν x).toReal * (signBool (xorFun k f x) * zmod2Sign (dotProduct x z) * β z) =
              β z * (signBool (xorFun k f x) * (ν x).toReal * zmod2Sign (dotProduct x z)))
    _ ≤ ∑ z : Fin k × ι → ZMod 2,
          |β z| * fourierInfNorm (associatedFunc (xorFun k f) ν) := by
          refine Finset.sum_le_sum fun z _ => ?_
          calc
            β z * fourierTransform (associatedFunc (xorFun k f) ν) z
              ≤ |β z * fourierTransform (associatedFunc (xorFun k f) ν) z| := le_abs_self _
            _ = |β z| * |fourierTransform (associatedFunc (xorFun k f) ν) z| := abs_mul _ _
            _ ≤ |β z| * fourierInfNorm (associatedFunc (xorFun k f) ν) :=
                mul_le_mul_of_nonneg_left
                  (abs_fourierTransform_le_fourierInfNorm _ z) (abs_nonneg _)
    _ = (∑ z : Fin k × ι → ZMod 2, |β z|) * fourierInfNorm (associatedFunc (xorFun k f) ν) := by
          rw [Finset.sum_mul]
    _ ≤ 1 * fourierInfNorm (associatedFunc (xorFun k f) ν) :=
          mul_le_mul_of_nonneg_right hβ_norm (fourierInfNorm_nonneg _)
    _ = fourierInfNorm (associatedFunc (xorFun k f) ν) := one_mul _

/-- **Theorem (`theorem:DP_for_DistFree_disc`)**: Distribution-free XOR lemma for parity
discrepancy: for every `f : (ι → ZMod 2) → Bool` and `k ≥ 1`,
`k · (disc(f) - 1) ≤ disc(f^{⊕ k}) ≤ k · disc(f) + 1`. -/
theorem direct_sum_distFree_disc (f : (ι → ZMod 2) → Bool) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (disc f - 1) ≤ disc (xorFun k f) ∧
      disc (xorFun k f) ≤ (k : ℝ) * disc f + 1 := by
  constructor
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hle : disc f ≤ disc (xorFun k f) / (k : ℝ) + 1 := by
      rw [disc_le_iff]
      intro μ
      have h1 : (k : ℝ) * (discDist f μ - 1) ≤ discDist (xorFun k f) (prodPowDist k μ) :=
        (direct_sum_disc k f μ).1
      have h2 : discDist (xorFun k f) (prodPowDist k μ) ≤ disc (xorFun k f) :=
        discDist_le_disc _ _
      rw [← sub_le_iff_le_add, le_div_iff₀ hkpos]
      linarith
    have hmul := (le_div_iff₀ hkpos).mp (sub_le_iff_le_add.mpr hle)
    linarith
  · have hpow := dualNorm_pow_le_dualNorm_xorFun k f
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (pow_pos (dualNorm_pos f) k) hpow
    rw [Real.logb_pow] at hlog
    have h1 := (disc_bounds_dualNorm (xorFun k f)).2
    have h2 := (disc_bounds_dualNorm f).1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith

end DiscrepancyDual

end Papers.arxiv_2412_06552
