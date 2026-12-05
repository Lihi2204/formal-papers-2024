module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs
public import Papers.lipics_ccc_2024_18.DistAlpha

import Papers.lipics_ccc_2024_18.KrawtchoukBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Distinguisher Lower Bounds (Claims 24 & 25, Theorem 10)

Formalizes Section 2.2 (Claims 24 and 25, Theorem 10) of Derksen, Ivanov, Lee, and Viola
(LIPIcs CCC 2024, `doi:10.4230/LIPIcs.CCC.2024.18`):

- **Claim 24**: Derandomizing a bounded symmetric distinguisher into a $\{-1, 1\}$-valued symmetric
  distinguisher (`exists_boolean_symmetric_of_bounded`).
- **Claim 25**: Disproof of the literal "$k$-wise uniform" typo (`not_claim25_kWise`) and repaired
  separation of $D_\alpha$ from all $(2k)$-wise uniform distributions
  (`distAlpha_separates_twoKWise`).
- **Theorem 10**: Disproof of the single-Boolean-test quantifier order at $n = 4, k = 1$
  (`not_theorem10_single_boolean_test`), together with the repaired single bounded symmetric test
  separation (`exists_smallBias_symmetric_separation`) and per-$D_{2k}$ Boolean symmetric test
  separation (`exists_smallBias_symmetric_boolean_separation`).

All results are proved under standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset
open PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-! ### Private Rewrites -/

private lemma expect_eq {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma prob_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] :
    prob D P = ∑ x : Fin n → Bool, (D x).toReal * (if P x then 1 else 0) := rfl

private lemma krawtchoukBar_eq (n m : ℕ) (x : Fin n → Bool) :
    krawtchoukBar n m x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, chi ℝ S x := rfl

private lemma distAlphaFn_eq (n k : ℕ) (α : ℝ) (x : Fin n → Bool) :
    distAlphaFn n k α x =
      ((2 : ℝ) ^ n)⁻¹ *
        (1 + α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x) := rfl

private lemma hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (univ.filter fun i : Fin n ↦ x i = true).card := rfl

/-! ### Section 4: Claim 24, Claim 25, and Theorem 10 -/

/-- **Claim 24**: If a bounded symmetric function $f : \{-1, 1\}^n \to [-1, 1]$ distinguishes
$D_1$ from $D_2$ by $\varepsilon$, then there exists a $\{-1, 1\}$-valued symmetric function
$f'$ achieving at least the same separation. -/
theorem exists_boolean_symmetric_of_bounded {n : ℕ} {D₁ D₂ : PMF (Fin n → Bool)}
    {f : (Fin n → Bool) → ℝ} {ε : ℝ}
    (hf_sym : BooleanFunction.IsSymmetric f) (hf_bd : ∀ x, |f x| ≤ 1)
    (hsep : expect D₁ f ≥ expect D₂ f + ε) :
    ∃ f' : (Fin n → Bool) → ℝ,
      BooleanFunction.IsSymmetric f' ∧
      (∀ x, f' x = 1 ∨ f' x = -1) ∧
      expect D₁ f' ≥ expect D₂ f' + ε := by
  classical
  let f' : (Fin n → Bool) → ℝ := fun x ↦
    if prob D₁ (fun y ↦ hammingWeight y = hammingWeight x) ≥
        prob D₂ (fun y ↦ hammingWeight y = hammingWeight x) then 1 else -1
  refine ⟨f', fun σ x ↦ by simp only [f', hammingWeight_comp_perm],
    fun x ↦ by dsimp only [f']; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl], ?_⟩
  have hmaps : ∀ x ∈ (univ : Finset (Fin n → Bool)), hammingWeight x ∈ range (n + 1) := fun x _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le_len x))
  have hsym_decomp : ∀ (g : (Fin n → Bool) → ℝ), BooleanFunction.IsSymmetric g →
      expect D₁ g - expect D₂ g =
        ∑ w ∈ range (n + 1),
          (prob D₁ (fun x ↦ hammingWeight x = w) - prob D₂ (fun x ↦ hammingWeight x = w)) *
            g (BooleanFunction.weightVec n w) := fun g hg ↦ by
    have hD : ∀ (D : PMF (Fin n → Bool)),
        expect D g = ∑ w ∈ range (n + 1),
          prob D (fun x ↦ hammingWeight x = w) * g (BooleanFunction.weightVec n w) := fun D ↦ by
      rw [expect_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine sum_congr rfl fun w hw ↦ ?_
      have hw_le : w ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hw)
      have hconst : ∀ x ∈ univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w),
          g x = g (BooleanFunction.weightVec n w) := fun x hx ↦ by
        refine (BooleanFunction.isSymmetric_iff_card_boolSupport_eq.mp hg) x _ ?_
        have hsupp : (BooleanFunction.boolSupport x).card = hammingWeight x := by
          rw [hammingWeight_eq]; congr 1
        rw [hsupp, (mem_filter.mp hx).2, BooleanFunction.card_boolSupport_weightVec_of_le hw_le]
      rw [sum_congr rfl fun x hx ↦ by rw [hconst x hx], ← Finset.sum_mul]; congr 1
      rw [prob_eq_sum]; simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rw [hD D₁, hD D₂, ← Finset.sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
  have hle : expect D₁ f - expect D₂ f ≤ expect D₁ f' - expect D₂ f' := by
    rw [hsym_decomp f hf_sym, hsym_decomp f' (fun σ x ↦ by simp only [f', hammingWeight_comp_perm])]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hwt : hammingWeight (BooleanFunction.weightVec n w) = w := by
      have h1 : hammingWeight (BooleanFunction.weightVec n w) =
          (BooleanFunction.boolSupport (BooleanFunction.weightVec n w)).card := by
        rw [hammingWeight_eq]; congr 1
      rw [h1]
      exact BooleanFunction.card_boolSupport_weightVec_of_le (Nat.lt_succ_iff.mp (mem_range.mp hw))
    set Δ := prob D₁ (fun x ↦ hammingWeight x = w) - prob D₂ (fun x ↦ hammingWeight x = w)
    have hf'_val : Δ * f' (BooleanFunction.weightVec n w) = |Δ| := by
      dsimp only [f']; rw [hwt]
      by_cases hge : prob D₁ (fun x ↦ hammingWeight x = w) ≥ prob D₂ (fun x ↦ hammingWeight x = w)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h, mul_one, abs_of_nonneg (sub_nonneg.mpr hge)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, mul_neg_one,
          abs_of_neg (sub_neg.mpr (lt_of_not_ge hge))]
    rw [hf'_val]
    calc Δ * f (BooleanFunction.weightVec n w) ≤ |Δ * f (BooleanFunction.weightVec n w)| :=
      le_abs_self _
      _ = |Δ| * |f (BooleanFunction.weightVec n w)| := abs_mul _ _
      _ ≤ |Δ| * 1 := mul_le_mul_of_nonneg_left (hf_bd _) (abs_nonneg _)
      _ = |Δ| := mul_one _
  linarith

/-- The homogeneous degree-`2k` polynomial
$p_\beta(x) = \beta^k \binom{n}{2k}^{-1/2} \bar{K}(2k, 1^\top x)$ from Section 2.2. -/
noncomputable def pBeta (n k : ℕ) (β : ℝ) (x : Fin n → Bool) : ℝ :=
  β ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x

/-- The truncated symmetric test $f_\beta(x) = \min(1, p_\beta(x))$ from Section 2.2. -/
noncomputable def fBeta (n k : ℕ) (β : ℝ) (x : Fin n → Bool) : ℝ :=
  min 1 (pBeta n k β x)

/-- Disproof of the literal "$k$-wise uniform" typo in Claim 25: taking `D = distAlphaPMF`
(which is `(2k-1)`-wise uniform, hence `k`-wise uniform for `k ≥ 1`) gives advantage
`0 < (α * β)^k / 2`. -/
theorem not_claim25_kWise {n k : ℕ} {α β : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (hβ0 : 0 < β) :
    ∃ D : PMF (Fin n → Bool),
      IsKWiseUniform D k ∧
      expect (distAlphaPMF n k α hk h2k hα0.le hα1) (fBeta n k β) -
        expect D (fBeta n k β) < (α * β) ^ k / 2 := by
  refine ⟨distAlphaPMF n k α hk h2k hα0.le hα1, fun S hS1 hSk ↦
    distAlphaPMF_kWiseUniform n k α hk h2k hα0.le hα1 S hS1 (by omega), ?_⟩
  rw [sub_self]; positivity

private lemma expect_distAlpha_pBeta_sq_le {n k : ℕ} {α β : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / (5 * Real.exp 1)) (hβ0 : 0 < β)
    (hβ_sm : β ≤ 1 / 2) (h8 : 8 * α * β ^ 2 ≤ 1 / 2) :
    expect (distAlphaPMF n k α hk h2k hα0.le hα1) (fun x ↦ pBeta n k β x ^ 2) ≤ 1 := by
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  set c : ℝ := (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))
  have hc2 : c ^ 2 = (n.choose (2 * k) : ℝ)⁻¹ := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hch_pos.le]; norm_num
    exact Real.rpow_neg_one _
  have hsplit :
      expect (distAlphaPMF n k α hk h2k hα0.le hα1) (fun x ↦ pBeta n k β x ^ 2) =
        β ^ (2 * k) * (c ^ 2 * (𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x ^ 2)) +
          (α * β ^ 2) ^ k * (c * (c ^ 2 * (𝔼 x : Fin n →
            Bool, krawtchoukBar n (2 * k) x ^ 3))) := by
    rw [expect_eq]; simp_rw [distAlphaPMF_apply_toReal, distAlphaFn_eq, pBeta]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, card_hypercube]
    simp only [div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, pow_mul, ← pow_mul, mul_comm 2 k]; dsimp only [c]; ring
  rw [hsplit, expect_krawtchoukBar_sq, expect_krawtchoukBar_cube, hc2,
    inv_mul_cancel₀ hch_pos.ne', mul_one,
    show (n.choose (2 * k) : ℝ)⁻¹ * ((n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) *
      ((n - 2 * k).choose k : ℝ)) = ((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul]]
  have hsq_ch : ((n - 2 * k).choose k : ℝ) ^ 2 ≤
    (n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) := by
    have hnat : (n - 2 * k).choose k * (n - 2 * k).choose k ≤
        n.choose (2 * k) * (2 * k).choose k := by
      have hmul : n.choose (2 * k) * (2 * k).choose k = n.choose k * (n - k).choose k := by
        have := Nat.choose_mul (n := n) (k := 2 * k) (s := k) (by omega)
        rwa [show 2 * k - k = k by omega] at this
      rw [hmul]
      exact Nat.mul_le_mul (Nat.choose_le_choose k (by omega)) (Nat.choose_le_choose k (by omega))
    have hR : ((n - 2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ) ≤
        (n.choose (2 * k) : ℝ) * ((2 * k).choose k : ℝ) := by exact_mod_cast hnat
    rwa [← sq] at hR
  have hterm2 : c * (((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ)) ≤ (8 : ℝ) ^ k := by
    have hsqrt_le : ((n - 2 * k).choose k : ℝ) ≤
        (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) * ((2 * k).choose k : ℝ) ^ (1 / 2 : ℝ) := by
      have hsr := Real.sqrt_le_sqrt hsq_ch
      rwa [Real.sqrt_sq (Nat.cast_nonneg _), Real.sqrt_mul hch_pos.le, Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow] at hsr
    have h2k_le : ((2 * k).choose k : ℝ) ≤ (4 : ℝ) ^ k := by
      have hR : ((2 * k).choose k : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
        exact_mod_cast Nat.choose_le_two_pow (2 * k) k
      rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hR
    have hc_cancel : c * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      dsimp only [c]; rw [← Real.rpow_add hch_pos, neg_add_cancel, Real.rpow_zero]
    have h2k_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have h32 : ((2 * k).choose k : ℝ) * ((2 * k).choose k : ℝ) ^ (1 / 2 : ℝ) ≤ (8 : ℝ) ^ k := by
      calc ((2 * k).choose k : ℝ) * ((2 * k).choose k : ℝ) ^ (1 / 2 : ℝ)
          = ((2 * k).choose k : ℝ) ^ (3 / 2 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one ((2 * k).choose k : ℝ)]
              rw [← Real.rpow_add h2k_pos]; norm_num
        _ ≤ ((4 : ℝ) ^ k) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow h2k_pos.le h2k_le (by norm_num)
        _ = (8 : ℝ) ^ k := by
              rw [← Real.rpow_natCast (4 : ℝ), ← Real.rpow_mul (by norm_num),
                show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
                show (2 : ℝ) * ((k : ℝ) * (3 / 2 : ℝ)) = 3 * (k : ℝ) by ring,
                Real.rpow_mul (by norm_num), Real.rpow_natCast]; norm_num
    calc c * (((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ))
        ≤ c * (((2 * k).choose k : ℝ) *
            ((n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) * ((2 * k).choose k : ℝ) ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le h2k_pos.le) (by positivity)
      _ = (c * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ)) *
            (((2 * k).choose k : ℝ) * ((2 * k).choose k : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ ≤ (8 : ℝ) ^ k := by rw [hc_cancel, one_mul]; exact h32
  have hb2 : β ^ (2 * k) ≤ 1 / 2 :=
    (pow_le_pow_left₀ hβ0.le hβ_sm (2 * k)).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤
        2 * k)).trans_eq (pow_one _))
  have h8k : (8 * α * β ^ 2) ^ k ≤ 1 / 2 :=
    (pow_le_pow_left₀ (by positivity) h8 k).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (pow_one _))
  calc β ^ (2 * k) + (α * β ^ 2) ^ k * (c * (((2 * k).choose k : ℝ) * ((n - 2 * k).choose k : ℝ)))
      ≤ β ^ (2 * k) + (α * β ^ 2) ^ k * (8 : ℝ) ^ k :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm2 (by positivity))
    _ = β ^ (2 * k) + (8 * α * β ^ 2) ^ k := by rw [← mul_pow]; congr 2; ring
    _ ≤ 1 := by linarith

private lemma expect_distAlpha_pBeta_truncated_tail_le_sqrt {n k : ℕ} {α β : ℝ}
    (hk : 1 ≤ k) (h2k : 2 * k ≤ n) (hα0 : 0 < α) (hα_bd : α ≤ 1 / (5 * Real.exp 1))
    (hL2 : expect (distAlphaPMF n k α hk h2k hα0.le hα_bd) (fun x ↦ pBeta n k β x ^ 2) ≤ 1) :
    expect (distAlphaPMF n k α hk h2k hα0.le hα_bd)
        (fun x ↦ if 1 < pBeta n k β x then pBeta n k β x else 0) ≤
      Real.sqrt (prob (distAlphaPMF n k α hk h2k hα0.le hα_bd) (fun x ↦ 1 < pBeta n k β x)) := by
  classical
  set Dα := distAlphaPMF n k α hk h2k hα0.le hα_bd
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool))
    (fun x ↦ Real.sqrt (Dα x).toReal * pBeta n k β x)
    (fun x ↦ Real.sqrt (Dα x).toReal * if 1 < pBeta n k β x then (1 : ℝ) else 0)
  have hlhs :
      ∑ x : Fin n → Bool,
          (Real.sqrt (Dα x).toReal * pBeta n k β x) *
            (Real.sqrt (Dα x).toReal * if 1 < pBeta n k β x then (1 : ℝ) else 0) =
        expect Dα (fun x ↦ if 1 < pBeta n k β x then pBeta n k β x else 0) := by
    rw [expect_eq]; refine sum_congr rfl fun x _ ↦ ?_
    have hsq := Real.mul_self_sqrt (ENNReal.toReal_nonneg (a := Dα x))
    by_cases h1 : 1 < pBeta n k β x
    · simp only [h1, ↓reduceIte, mul_one]; linear_combination pBeta n k β x * hsq
    · simp [h1]
  have hrhs1 : ∑ x : Fin n → Bool, (Real.sqrt (Dα x).toReal * pBeta n k β x) ^ 2 =
      expect Dα (fun x ↦ pBeta n k β x ^ 2) := by
    rw [expect_eq]; exact sum_congr rfl fun x _ ↦ by
      rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hrhs2 :
      ∑ x : Fin n → Bool,
          (Real.sqrt (Dα x).toReal * if 1 < pBeta n k β x then (1 : ℝ) else 0) ^ 2 =
        prob Dα (fun x ↦ 1 < pBeta n k β x) := by
    rw [prob_eq_sum]; refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    by_cases h1 : 1 < pBeta n k β x <;> simp [h1]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hprob_nn : 0 ≤ prob Dα (fun x ↦ 1 < pBeta n k β x) := by
    rw [prob_eq_sum]; exact sum_nonneg fun x _ ↦ by split_ifs <;> positivity
  have hcs1 :
      (expect Dα (fun x ↦ if 1 < pBeta n k β x then pBeta n k β x else 0)) ^ 2 ≤
        prob Dα (fun x ↦ 1 < pBeta n k β x) := by
    calc (expect Dα (fun x ↦ if 1 < pBeta n k β x then pBeta n k β x else 0)) ^ 2
        ≤ expect Dα (fun x ↦ pBeta n k β x ^ 2) * prob Dα (fun x ↦ 1 < pBeta n k β x) := hcs
      _ ≤ 1 * prob Dα (fun x ↦ 1 < pBeta n k β x) :=
          mul_le_mul_of_nonneg_right hL2 hprob_nn
      _ = prob Dα (fun x ↦ 1 < pBeta n k β x) := one_mul _
  have hsr := Real.sqrt_le_sqrt hcs1
  rw [Real.sqrt_sq_eq_abs] at hsr
  exact (le_abs_self _).trans hsr

private lemma distAlpha_pBeta_tail_incl {n k : ℕ} {β M : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hβ_pos : 0 < β) (hM_eq : 1 / (Real.exp 1 * β) - 1 = M) (x : Fin n → Bool)
    (hx : 1 < pBeta n k β x) :
    Real.sqrt (M * (2 * (k : ℝ) * (n : ℝ))) ≤ |signSum x| := by
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  have hch_half : (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) =
      (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n.choose (2 * k) : ℝ)]
    rw [← Real.rpow_add hch_pos]; norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hch_ub : (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (2 * (k : ℝ))) ^ k := by
    have hch_e := choose_le_exp_mul_div_pow (by omega : 1 ≤ 2 * k) h2k; push_cast at hch_e
    refine (Real.rpow_le_rpow hch_pos.le hch_e (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((2 * k : ℕ) : ℝ) * (1 / 2) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h1lt : 1 < (Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * (n : ℝ)))) ^ k := by
    have hkraw := abs_krawtchoukBar_le (by omega : 1 ≤ 2 * k) h2k x
    rw [show ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) by push_cast; ring, Real.rpow_natCast] at hkraw
    calc (1 : ℝ) < pBeta n k β x := hx
      _ ≤ |pBeta n k β x| := le_abs_self _
      _ = β ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * |krawtchoukBar n (2 * k) x| := by
          dsimp only [pBeta]; rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hβ_pos.le k),
            abs_of_nonneg (Real.rpow_nonneg hch_pos.le _)]
      _ ≤ β ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((n.choose (2 * k) : ℝ) *
              (((2 * k : ℕ) : ℝ) / (n : ℝ) + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k) :=
          mul_le_mul_of_nonneg_left hkraw (by positivity)
      _ = β ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ)) *
            (((2 * k : ℕ) : ℝ) / (n : ℝ) + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k := by ring
      _ = β ^ k * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) *
            (((2 * k : ℕ) : ℝ) / (n : ℝ) + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k := by
          rw [hch_half]
      _ ≤ β ^ k * (Real.exp 1 * (n : ℝ) / (2 * (k : ℝ))) ^ k *
            (((2 * k : ℕ) : ℝ) / (n : ℝ) + signSum x ^ 2 / (n : ℝ) ^ 2) ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hch_ub (pow_nonneg hβ_pos.le k)) (by positivity)
      _ = (Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * (n : ℝ)))) ^ k := by
          rw [← mul_pow, ← mul_pow]; congr 1; push_cast; field_simp [hk_pos.ne', hn_pos.ne']
  have hbase_gt : 1 < Real.exp 1 * β * (1 + signSum x ^ 2 / (2 * (k : ℝ) * (n : ℝ))) := by
    by_contra hle; push Not at hle
    have hpow := pow_le_pow_left₀ (by positivity) hle k
    rw [one_pow] at hpow
    linarith
  have hsq_ge : M * (2 * (k : ℝ) * (n : ℝ)) ≤ signSum x ^ 2 := by
    have h1 : 1 / (Real.exp 1 * β) < 1 + signSum x ^ 2 / (2 * (k : ℝ) * (n : ℝ)) := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    exact ((lt_div_iff₀ (by positivity)).mp (by linarith)).le
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_ge

private lemma distAlpha_event_le_uniform {n k : ℕ} {α : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 < α) (hα_bd : α ≤ 1 / (5 * Real.exp 1)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] :
    prob (distAlphaPMF n k α hk h2k hα0.le hα_bd) P ≤
      prob (uniformPMF n) P + α ^ k * Real.sqrt (prob (uniformPMF n) P) := by
  set pU : ℝ := prob (uniformPMF n) P
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  have hch_cancel :
      (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hch_pos, neg_add_cancel, Real.rpow_zero]
  rw [prob_eq_sum]; simp_rw [distAlphaPMF_apply_toReal, distAlphaFn_eq]
  have hsplit :
      ∑ x : Fin n → Bool,
          ((2 : ℝ) ^ n)⁻¹ *
            (1 + α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * krawtchoukBar n (2 * k) x) *
            (if P x then 1 else 0) =
        pU + α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
          𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x * (if P x then 1 else 0) := by
    dsimp only [pU]; rw [prob_eq_sum, Fintype.expect_eq_sum_div_card, card_hypercube]
    simp only [uniformPMF_apply_toReal, div_eq_inv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [hsplit]
  have hcsU :
      𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x * (if P x then 1 else 0) ≤
        (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt pU := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Bool))
      (fun x ↦ krawtchoukBar n (2 * k) x) (fun x ↦ if P x then (1 : ℝ) else 0)
    have hN : (0 : ℝ) < (Fintype.card (Fin n → Bool) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_ind :
        ∑ x : Fin n → Bool, (if P x then (1 : ℝ) else 0) ^ 2 =
          (Fintype.card (Fin n → Bool) : ℝ) * pU := by
      dsimp only [pU]; rw [prob_eq_sum, card_hypercube]
      simp only [uniformPMF_apply_toReal, Finset.mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : P x <;> simp [hx]
    have hsum_k :
        ∑ x : Fin n → Bool, krawtchoukBar n (2 * k) x ^ 2 =
          (Fintype.card (Fin n → Bool) : ℝ) * (n.choose (2 * k) : ℝ) := by
      have := expect_krawtchoukBar_sq n (2 * k)
      rw [Fintype.expect_eq_sum_div_card, div_eq_iff hN.ne'] at this; linarith
    rw [hsum_k, hsum_ind] at hcs
    have hEsq :
        (𝔼 x : Fin n → Bool, krawtchoukBar n (2 * k) x * (if P x then 1 else 0)) ^ 2 ≤
          (n.choose (2 * k) : ℝ) * pU := by
      rw [Fintype.expect_eq_sum_div_card, div_pow, div_le_iff₀ (pow_pos hN 2)]; nlinarith
    have hsr := Real.sqrt_le_sqrt hEsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hch_pos.le, Real.sqrt_eq_rpow] at hsr
    exact (le_abs_self _).trans hsr
  have hfac_nn : 0 ≤ α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hcsU hfac_nn).trans_eq ?_)
  calc α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) * Real.sqrt pU)
      = α ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ)) * Real.sqrt pU := by ring
    _ = α ^ k * Real.sqrt pU := by rw [hch_cancel, mul_one]

private lemma distAlpha_tail_arith {k : ℕ} {α pU : ℝ} (hk : 1 ≤ k) (hα0 : 0 < α)
    (hα_le : α ≤ 1 / 10000) (hpU_nn : 0 ≤ pU)
    (hpU_hoeff : pU ≤ 2 * Real.exp (-((k : ℝ) * (10 * Real.log (1 / α) - 1)))) :
    let β : ℝ := 1 / (10 * Real.exp 1 * Real.log (1 / α))
    Real.sqrt (pU + α ^ k * Real.sqrt pU) ≤ (α * β) ^ k / 2 := by
  intro β
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  set L : ℝ := Real.log (1 / α)
  have h1α_ge : (10000 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hL_gt1 : 1 < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  set M : ℝ := 10 * L - 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hpU_quarter : pU ≤ 1 / 4 := by
    have hkM : M ≤ (k : ℝ) * M := le_mul_of_one_le_left hM_pos.le (by exact_mod_cast hk)
    have h10L : Real.exp (-M) = Real.exp 1 * α ^ 10 := by
      dsimp only [M, L]
      rw [show -(10 * Real.log (1 / α) - 1) = 1 + ((10 : ℕ) : ℝ) * Real.log α by
          rw [one_div, Real.log_inv]; push_cast; ring,
        Real.exp_add, Real.exp_nat_mul, Real.exp_log hα0]
    have hα10 : α ^ 10 ≤ (1 / 10000 : ℝ) ^ 10 := pow_le_pow_left₀ hα0.le hα_le 10
    calc pU ≤ 2 * Real.exp (-((k : ℝ) * M)) := hpU_hoeff
      _ ≤ 2 * Real.exp (-M) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = 2 * (Real.exp 1 * α ^ 10) := by rw [h10L]
      _ ≤ 2 * (3 * (1 / 10000 : ℝ) ^ 10) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he3.le hα10 (by positivity) (by norm_num)) zero_le_two
      _ ≤ 1 / 4 := by norm_num
  have hsum_le1 : Real.sqrt pU + α ^ k ≤ 1 := by
    have hsr : Real.sqrt pU ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hαk : α ^ k ≤ 1 / 2 :=
      (pow_le_pow_left₀ hα0.le hα_le k).trans
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num))
    linarith
  have hprob_le : pU + α ^ k * Real.sqrt pU ≤ Real.sqrt pU := by
    calc pU + α ^ k * Real.sqrt pU
        = Real.sqrt pU * (Real.sqrt pU + α ^ k) := by
          rw [mul_add, Real.mul_self_sqrt hpU_nn]; ring
      _ ≤ Real.sqrt pU * 1 := mul_le_mul_of_nonneg_left hsum_le1 (Real.sqrt_nonneg _)
      _ = Real.sqrt pU := mul_one _
  have hq_le : Real.sqrt (Real.sqrt pU) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-((k : ℝ) * M / 4)) := by
    have hsr1 : Real.sqrt pU ≤ Real.sqrt 2 * Real.exp (-((k : ℝ) * M / 2)) := by
      calc Real.sqrt pU ≤ Real.sqrt (2 * Real.exp (-((k : ℝ) * M))) := Real.sqrt_le_sqrt hpU_hoeff
        _ = Real.sqrt 2 * Real.sqrt (Real.exp (-((k : ℝ) * M))) := Real.sqrt_mul zero_le_two _
        _ = Real.sqrt 2 * Real.exp (-((k : ℝ) * M / 2)) := by
            congr 1; rw [← Real.exp_half]; congr 1; ring
    calc Real.sqrt (Real.sqrt pU)
        ≤ Real.sqrt (Real.sqrt 2 * Real.exp (-((k : ℝ) * M / 2))) := Real.sqrt_le_sqrt hsr1
      _ = Real.sqrt (Real.sqrt 2) * Real.sqrt (Real.exp (-((k : ℝ) * M / 2))) :=
          Real.sqrt_mul (Real.sqrt_nonneg 2) _
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-((k : ℝ) * M / 4)) := by
          congr 1
          · rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; norm_num
          · rw [← Real.exp_half]; congr 1; ring
  have h3_le : (3 : ℝ) ≤ α * β * Real.exp (M / 4) := by
    have hα_exp : α = Real.exp (-L) := by
      dsimp only [L]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hα0]
    have hβ_eq : β = 1 / (10 * Real.exp 1 * L) := rfl
    have hprod : α * β * Real.exp (M / 4) =
        Real.exp L * Real.exp (L / 2) * Real.exp (-(5 / 4 : ℝ)) / (10 * L) := by
      rw [hβ_eq, hα_exp]; dsimp only [M]
      have hre : Real.exp (-L) * (1 / (10 * Real.exp 1 * L)) * Real.exp ((10 * L - 1) / 4) =
          (Real.exp (-L) * (Real.exp 1)⁻¹ * Real.exp ((10 * L - 1) / 4)) / (10 * L) := by
        have h10L : 10 * L ≠ 0 := by positivity
        have he1 : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
        field_simp [h10L, he1]
      rw [hre, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2; ring
    rw [hprod, le_div_iff₀ (by positivity)]
    have hexpL : (10000 : ℝ) ≤ Real.exp L := by dsimp only [L]; rwa [Real.exp_log (by positivity)]
    have hexpL2 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    have hexpm54 : (1 / 9 : ℝ) ≤ Real.exp (-(5 / 4 : ℝ)) := by
      rw [Real.exp_neg, one_div]; refine inv_anti₀ (Real.exp_pos _) ?_
      calc Real.exp (5 / 4 : ℝ) ≤ Real.exp (2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        _ = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 9 := by nlinarith [Real.exp_pos 1]
    have hmul1 : 10000 * (L / 2) ≤ Real.exp L * Real.exp (L / 2) :=
      mul_le_mul hexpL hexpL2 (by positivity) (Real.exp_pos _).le
    have hmul2 : 10000 * (L / 2) * (1 / 9 : ℝ) ≤
        Real.exp L * Real.exp (L / 2) * Real.exp (-(5 / 4 : ℝ)) :=
      mul_le_mul hmul1 hexpm54 (by norm_num) (by positivity)
    linarith
  have h2_14 : 2 * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 := by
    have h4 : (2 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 ≤ 3 ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by norm_num)]; norm_num
    by_contra hlt; push Not at hlt
    have hlt4 : (3 : ℝ) ^ 4 < (2 * (2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num : 4 ≠ 0)
    linarith
  have h3k : (3 : ℝ) ≤ (α * β * Real.exp (M / 4)) ^ k :=
    (pow_one (3 : ℝ)).symm.trans_le
      ((pow_le_pow_right₀ (by norm_num) hk).trans (pow_le_pow_left₀ (by norm_num) h3_le k))
  have h3k' : (3 : ℝ) ≤ (α * β) ^ k * Real.exp ((k : ℝ) * (M / 4)) := by
    simpa [mul_pow, Real.exp_nat_mul] using h3k
  have h2 := mul_le_mul_of_nonneg_right (h2_14.trans h3k') (Real.exp_pos (-((k : ℝ) * M / 4))).le
  rw [mul_assoc ((α * β) ^ k), ← Real.exp_add,
    show (k : ℝ) * (M / 4) + -((k : ℝ) * M / 4) = 0 by ring, Real.exp_zero, mul_one] at h2
  calc Real.sqrt (pU + α ^ k * Real.sqrt pU)
      ≤ Real.sqrt (Real.sqrt pU) := Real.sqrt_le_sqrt hprob_le
    _ ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-((k : ℝ) * M / 4)) := hq_le
    _ ≤ (α * β) ^ k / 2 := by linarith

/-- **Claim 25 (repaired for `(2 * k)`-wise uniformity)**: For `1 ≤ k`, `2 * k ≤ n`,
`0 < α ≤ 10^(-4)`, and `β = 1 / (10 * e * log(1 / α))`, the symmetric bounded test `fBeta n k β`
satisfies `|fBeta n k β x| ≤ 1` and separates `distAlphaPMF` from every `(2 * k)`-wise uniform
distribution `D` by at least `(α * β)^k / 2`. -/
theorem distAlpha_separates_twoKWise {n k : ℕ} {α : ℝ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n)
    (hα0 : 0 < α) (hα1 : α ≤ (10 : ℝ) ^ (-4 : ℤ)) :
    let β : ℝ := 1 / (10 * Real.exp 1 * Real.log (1 / α))
    have hα_bd : α ≤ 1 / (5 * Real.exp 1) := by
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h10 : (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 := by norm_num
      rw [h10] at hα1
      exact hα1.trans (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
    BooleanFunction.IsSymmetric (fBeta n k β) ∧
    (∀ x, |fBeta n k β x| ≤ 1) ∧
    ∀ D : PMF (Fin n → Bool), IsKWiseUniform D (2 * k) →
      expect (distAlphaPMF n k α hk h2k hα0.le hα_bd) (fBeta n k β) -
        expect D (fBeta n k β) ≥ (α * β) ^ k / 2 := by
  classical
  intro β hα_bd
  have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hα_le : α ≤ 1 / 10000 := by
    simpa [show (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 by norm_num] using hα1
  set L : ℝ := Real.log (1 / α)
  have h1α_ge : (10000 : ℝ) ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hL_gt1 : 1 < L := by
    dsimp only [L]; rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_le : β ≤ 1 / (5 * Real.exp 1) := by
    dsimp only [β]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [Real.exp_pos 1]
  have hβ_half : β ≤ 1 / 2 :=
    hβ_le.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  refine ⟨fun σ x ↦ by simp only [fBeta, pBeta, krawtchoukBar_comp_perm], fun x ↦ by
    rw [abs_le]
    have hnn := distAlphaFn_nonneg hk h2k hβ_pos.le hβ_le x
    rw [distAlphaFn_eq] at hnn
    have h1p : 0 ≤ 1 + pBeta n k β x :=
      nonneg_of_mul_nonneg_right hnn (by positivity : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹)
    exact ⟨le_min (by norm_num) (by linarith), min_le_left 1 _⟩, fun D hD ↦ ?_⟩
  set Dα := distAlphaPMF n k α hk h2k hα0.le hα_bd
  have hch_pos : (0 : ℝ) < (n.choose (2 * k) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h2k)
  have hch_half : (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) =
      (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one (n.choose (2 * k) : ℝ)]
    rw [← Real.rpow_add hch_pos]; norm_num
  have hch_cancel :
      (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add hch_pos, neg_add_cancel, Real.rpow_zero]
  have hED_le : expect D (fBeta n k β) ≤ 0 := by
    have h1 : expect D (fBeta n k β) ≤ expect D (pBeta n k β) :=
      expect_mono D fun x ↦ min_le_right 1 _
    have h2 : expect D (pBeta n k β) = 0 := by
      have hp : pBeta n k β = fun x ↦
          (β ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x := rfl
      have hinner : ∑ x : Fin n → Bool, (D x).toReal * krawtchoukBar n (2 * k) x = 0 := by
        simp_rw [krawtchoukBar_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hSc := (mem_powersetCard.mp hS).2
        have h0 := hD S (by omega) (by omega)
        rwa [abs_nonpos_iff, expect_eq] at h0
      rw [hp, expect_const_mul, expect_eq, hinner, mul_zero]
    linarith
  have hEp_eq : expect Dα (pBeta n k β) = (α * β) ^ k := by
    have hp : pBeta n k β = fun x ↦
        (β ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) * krawtchoukBar n (2 * k) x := rfl
    have hinner :
        ∑ x : Fin n → Bool, (Dα x).toReal * krawtchoukBar n (2 * k) x =
          (n.choose (2 * k) : ℝ) * (α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      simp_rw [krawtchoukBar_eq, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ S ∈ (univ : Finset (Fin n)).powersetCard (2 * k),
          ∑ x : Fin n → Bool, (Dα x).toReal * chi ℝ S x =
            α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) := fun S hS ↦ by
        have hSc := (mem_powersetCard.mp hS).2
        have hne : S ≠ ∅ := fun h0 ↦ by subst h0; simp at hSc; omega
        have := expect_distAlphaPMF_chi n k α hk h2k hα0.le hα_bd S
        rwa [expect_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd hSc h] at this
      rw [sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hp, expect_const_mul, expect_eq, hinner]
    calc β ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((n.choose (2 * k) : ℝ) * (α ^ k * (n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ))))
        = (α * β) ^ k * ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((n.choose (2 * k) : ℝ) ^ (-(1 / 2 : ℝ)) * (n.choose (2 * k) : ℝ))) := by
          rw [mul_pow]; ring
      _ = (α * β) ^ k := by rw [hch_half, hch_cancel, mul_one]
  have hdecomp : expect Dα (fBeta n k β) ≥
      (α * β) ^ k - expect Dα (fun x ↦ if 1 < pBeta n k β x then pBeta n k β x else 0) := by
    rw [← hEp_eq, ge_iff_le, sub_le_iff_le_add, ← expect_add]
    refine expect_mono Dα fun x ↦ ?_
    dsimp only [fBeta]
    by_cases h1 : 1 < pBeta n k β x
    · rw [min_eq_left h1.le, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; linarith
    · rw [min_eq_right (le_of_not_gt h1), ite_eq_right_iff.mpr fun h ↦ absurd h h1, add_zero]
  have hL2 : expect Dα (fun x ↦ pBeta n k β x ^ 2) ≤ 1 :=
    expect_distAlpha_pBeta_sq_le hk h2k hα0 hα_bd hβ_pos hβ_half (by nlinarith)
  have hcs_tail := expect_distAlpha_pBeta_truncated_tail_le_sqrt hk h2k hα0 hα_bd hL2
  set M : ℝ := 10 * L - 1
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  have hM_eq : 1 / (Real.exp 1 * β) - 1 = M := by
    dsimp only [β, M, L]; field_simp [Real.exp_ne_zero 1, (by linarith : L ≠ 0)]
  set t₀ : ℝ := Real.sqrt (M * (2 * (k : ℝ) * (n : ℝ)))
  have hprob_incl :
      prob Dα (fun x ↦ 1 < pBeta n k β x) ≤ prob Dα (fun x ↦ t₀ ≤ |signSum x|) := by
    rw [prob_eq_expect, prob_eq_expect]
    exact expect_mono Dα fun x ↦ by
      by_cases h1 : 1 < pBeta n k β x
      · have hle : t₀ ≤ |signSum x| := distAlpha_pBeta_tail_incl hk h2k hβ_pos hM_eq x h1
        simp only [h1, hle, ↓reduceIte, le_rfl]
      · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  set pU : ℝ := prob (uniformPMF n) (fun x ↦ t₀ ≤ |signSum x|)
  have hpU_nn : 0 ≤ pU := by
    dsimp only [pU]; rw [prob_eq_sum]; exact sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hDα_E : prob Dα (fun x ↦ t₀ ≤ |signSum x|) ≤ pU + α ^ k * Real.sqrt pU :=
    distAlpha_event_le_uniform hk h2k hα0 hα_bd (fun x ↦ t₀ ≤ |signSum x|)
  have hpU_hoeff : pU ≤ 2 * Real.exp (-((k : ℝ) * M)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    refine (hoeffding_signSum_uniform n (Real.sqrt_nonneg _)).trans_eq ?_
    congr 2; rw [Real.sq_sqrt (by positivity)]; field_simp [hn_pos.ne']
  have htail_le : Real.sqrt (prob Dα (fun x ↦ 1 < pBeta n k β x)) ≤ (α * β) ^ k / 2 :=
    (Real.sqrt_le_sqrt (hprob_incl.trans hDα_E)).trans
      (distAlpha_tail_arith hk hα0 hα_le hpU_nn hpU_hoeff)
  linarith

/-- Disproof of the literal single-Boolean-test quantifier order in Theorem 10: at $n = 4, k = 1$,
for *every* distribution $D$ on `Fin 4 → Bool`, at noise rate $\rho = 1 / 500 \in (0, 1]$, no
single symmetric $\{0, 1\}$-valued function $f$ can satisfy
$\mathbb{E}[f(D \cdot N_\rho)] > \mathbb{E}[f(D_2)]$ simultaneously for all $2$-wise uniform
$D_2$. -/
theorem not_theorem10_single_boolean_test :
    let ρ : ℝ := 1 / 500
    ∃ hρ : ρ ∈ Set.Icc (0 : ℝ) 1,
      ∀ D : PMF (Fin 4 → Bool),
        ∀ f : (Fin 4 → Bool) → ℝ,
          BooleanFunction.IsSymmetric f → (∀ x, f x = 0 ∨ f x = 1) →
          ∃ D₂ : PMF (Fin 4 → Bool),
            IsKWiseUniform D₂ 2 ∧
            expect (xorPMF D (noisePMF 4 ρ hρ)) f ≤ expect D₂ f := by
  classical
  intro ρ
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num [ρ], by norm_num [ρ]⟩
  refine ⟨hρ, fun D f hf_sym hf_bool ↦ ?_⟩
  let G : Fin 2 → Finset (Fin 4 → Bool) := fun b ↦
    univ.filter fun x ↦ hammingWeight x % 2 = b.val
  have hG_card : ∀ b : Fin 2, (G b).card = 8 := by decide
  let Dp : Fin 2 → PMF (Fin 4 → Bool) := fun b ↦
    PMF.ofFinset (fun x ↦ if x ∈ G b then (8 : ℝ≥0∞)⁻¹ else 0) (G b)
      (by
        rw [sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h, sum_const,
          hG_card b, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
      (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
  have hDp_kw : ∀ b : Fin 2, IsKWiseUniform (Dp b) 2 := fun b S hS1 hS2 ↦ by
    have hdec : ∀ (b' : Fin 2) (T : Finset (Fin 4)), 0 < T.card → T.card ≤ 2 →
        ∑ x ∈ G b', (∏ i ∈ T, (if x i = true then (-1 : ℤ) else 1)) = 0 := by decide
    have hZ := hdec b S hS1 hS2
    have hsum : ∑ x ∈ G b, chi ℝ S x = 0 := by
      have hR : ((∑ x ∈ G b, (∏ i ∈ S, (if x i = true then (-1 : ℤ) else 1)) : ℤ) : ℝ) = 0 := by
        exact_mod_cast hZ
      rw [← hR]; push_cast
      exact sum_congr rfl fun x _ ↦ by
        rw [chi_eq_prod_signVal]; exact prod_congr rfl fun i _ ↦ by cases x i <;> simp [signVal]
    rw [expect_eq]
    have hval : ∑ x : Fin 4 → Bool, (Dp b x).toReal * chi ℝ S x =
        (8 : ℝ)⁻¹ * ∑ x ∈ G b, chi ℝ S x := by
      rw [Finset.mul_sum, ← Finset.sum_subset (subset_univ (G b))]
      · exact sum_congr rfl fun x hx ↦ by
          change ((if x ∈ G b then (8 : ℝ≥0∞)⁻¹ else 0).toReal) * chi ℝ S x = _; simp [hx]
      · intro x _ hx
        change ((if x ∈ G b then (8 : ℝ≥0∞)⁻¹ else 0).toReal) * chi ℝ S x = 0; simp [hx]
    rw [hval, hsum, mul_zero, abs_zero]
  have hnoise_bd : |expect (xorPMF D (noisePMF 4 ρ hρ)) f - expect (uniformPMF 4) f| ≤ 15 * ρ := by
    rw [expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin 4)))]
    have h0 : fourierCoeff f ∅ * expect (xorPMF D (noisePMF 4 ρ hρ)) (chi ℝ ∅) -
        fourierCoeff f ∅ * expect (uniformPMF 4) (chi ℝ ∅) = 0 := by
      rw [show chi ℝ (∅ : Finset (Fin 4)) = fun _ ↦ 1 from funext chi_empty,
        expect_const, expect_const, sub_self]
    rw [h0, zero_add]
    calc |∑ S ∈ univ.erase (∅ : Finset (Fin 4)),
            (fourierCoeff f S * expect (xorPMF D (noisePMF 4 ρ hρ)) (chi ℝ S) -
              fourierCoeff f S * expect (uniformPMF 4) (chi ℝ S))|
        ≤ ∑ S ∈ univ.erase (∅ : Finset (Fin 4)),
            |fourierCoeff f S * expect (xorPMF D (noisePMF 4 ρ hρ)) (chi ℝ S) -
              fourierCoeff f S * expect (uniformPMF 4) (chi ℝ S)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ univ.erase (∅ : Finset (Fin 4)), ρ := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hne : S ≠ ∅ := (mem_erase.mp hS).1
          have hU0 : expect (uniformPMF 4) (chi ℝ S) = 0 := by
            rw [expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          rw [hU0, mul_zero, sub_zero, expect_xorPMF_chi, expect_noisePMF_chi, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg hρ.1 _)]
          have hfc : |fourierCoeff f S| ≤ 1 := by
            have hcard_pos : (0 : ℝ) < (Fintype.card (Fin 4 → Bool) : ℝ) :=
              Nat.cast_pos.mpr Fintype.card_pos
            rw [fourierCoeff_eq_expect', Fintype.expect_eq_sum_div_card, abs_div,
              abs_of_pos hcard_pos, div_le_one hcard_pos]
            calc |∑ x : Fin 4 → Bool, f x * chi ℝ S x|
                ≤ ∑ x : Fin 4 → Bool, |f x * chi ℝ S x| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _x : Fin 4 → Bool, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ by
                  rw [abs_mul, abs_chi, mul_one]; rcases hf_bool x with h | h <;> simp [h]
              _ = (Fintype.card (Fin 4 → Bool) : ℝ) := by simp
          have hDc : |expect D (chi ℝ S)| ≤ 1 := by
            rw [expect_eq]
            calc |∑ x : Fin 4 → Bool, (D x).toReal * chi ℝ S x|
                ≤ ∑ x : Fin 4 → Bool, |(D x).toReal * chi ℝ S x| := Finset.abs_sum_le_sum_abs _ _
              _ = ∑ x : Fin 4 → Bool, (D x).toReal := sum_congr rfl fun x _ ↦ by
                  rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_chi, mul_one]
              _ = 1 := sum_pmf_toReal D
          have hρpow : ρ ^ S.card ≤ ρ := by
            simpa using pow_le_pow_of_le_one hρ.1 hρ.2
              (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
          have h1 : |fourierCoeff f S| * |expect D (chi ℝ S)| ≤ 1 := by
            nlinarith [abs_nonneg (fourierCoeff f S)]
          nlinarith [pow_nonneg hρ.1 S.card]
      _ = 15 * ρ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
            Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]; norm_num
  let v : ℕ → ℝ := fun w ↦ f (BooleanFunction.weightVec 4 w)
  have hf_eq : ∀ x : Fin 4 → Bool, f x = v (hammingWeight x) := fun x ↦ by
    refine (BooleanFunction.isSymmetric_iff_card_boolSupport_eq.mp hf_sym) x _ ?_
    have hsupp : (BooleanFunction.boolSupport x).card = hammingWeight x := by
      rw [hammingWeight_eq]; congr 1
    rw [hsupp, BooleanFunction.card_boolSupport_weightVec_of_le (hammingWeight_le_len x)]
  have hcard_w : ∀ w : ℕ, (univ.filter fun x : Fin 4 → Bool ↦ hammingWeight x = w).card =
      Nat.choose 4 w := fun w ↦ by
    have hbij : (univ.filter fun x : Fin 4 → Bool ↦ hammingWeight x = w).card =
        ((univ : Finset (Fin 4)).powersetCard w).card :=
      Finset.card_bij (fun x _ ↦ univ.filter fun i ↦ x i = true)
        (fun x hx ↦ by simp only [mem_filter, mem_univ, true_and, mem_powersetCard,
          subset_univ] at hx ⊢; exact hx)
        (fun x _ y _ hxy ↦ by
          ext i; exact Bool.eq_iff_iff.mpr (by simpa using Finset.ext_iff.mp hxy i))
        fun S hS ↦ ⟨fun i ↦ decide (i ∈ S), by
          rw [mem_powersetCard] at hS; rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
          rw [hammingWeight_eq]; convert hS.2; ext i; simp, by ext i; simp⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hmaps : ∀ x ∈ (univ : Finset (Fin 4 → Bool)), hammingWeight x ∈ range 5 := fun x _ ↦
    mem_range.mpr (Nat.lt_succ_of_le (hammingWeight_le_len x))
  have hEU : expect (uniformPMF 4) f = (v 0 + 4 * v 1 + 6 * v 2 + 4 * v 3 + v 4) / 16 := by
    rw [expect_eq]; simp_rw [uniformPMF_apply_toReal, ← Finset.mul_sum, hf_eq]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, sum_congr rfl fun w _ ↦ by
      rw [sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2], Finset.sum_const, hcard_w,
        nsmul_eq_mul]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num; ring
  have hEDp : ∀ b : Fin 2, expect (Dp b) f =
      (∑ w ∈ range 5, if w % 2 = b.val then (Nat.choose 4 w : ℝ) * v w else 0) / 8 := fun b ↦ by
    rw [expect_eq]
    have h1 : ∑ x : Fin 4 →
      Bool, (Dp b x).toReal * f x = (8 : ℝ)⁻¹ * ∑ x ∈ G b, v (hammingWeight x) := by
      rw [Finset.mul_sum, ← Finset.sum_subset (subset_univ (G b))]
      · exact sum_congr rfl fun x hx ↦ by
          change ((if x ∈ G b then (8 : ℝ≥0∞)⁻¹ else 0).toReal) * f x = _; simp [hx, hf_eq]
      · intro x _ hx
        change ((if x ∈ G b then (8 : ℝ≥0∞)⁻¹ else 0).toReal) * f x = 0; simp [hx]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (fun x _ ↦ hmaps x (mem_univ x)), div_eq_inv_mul]
    congr 1; refine sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w % 2 = b.val
    · have hfeq : (G b).filter (fun x : Fin 4 → Bool ↦ hammingWeight x = w) =
          univ.filter (fun x : Fin 4 → Bool ↦ hammingWeight x = w) := by
        ext x; simp only [G, mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hw, h⟩⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h, hfeq,
        sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2], Finset.sum_const, hcard_w,
          nsmul_eq_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      exact Finset.sum_eq_zero fun x hx ↦
        absurd ((mem_filter.mp hx).2 ▸ (mem_filter.mp (mem_filter.mp hx).1).2) hw
  have hEDe : expect (Dp 0) f = (v 0 + 6 * v 2 + v 4) / 8 := by
    rw [hEDp 0]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num
  have hEDo : expect (Dp 1) f = (4 * v 1 + 4 * v 3) / 8 := by
    rw [hEDp 1]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]; norm_num
  have hconst_case : ∀ c : ℝ, (∀ w ≤ 4, v w = c) →
      expect (xorPMF D (noisePMF 4 ρ hρ)) f ≤ expect (Dp 0) f := fun c hc ↦ by
    rw [show f = fun _ ↦ c from funext fun x ↦ by rw [hf_eq, hc _ (hammingWeight_le_len x)],
      expect_const, expect_const]
  have hle := (abs_le.mp hnoise_bd).2
  rcases hf_bool (BooleanFunction.weightVec 4 0) with h0 | h0 <;>
    rcases hf_bool (BooleanFunction.weightVec 4 1) with h1 | h1 <;>
    rcases hf_bool (BooleanFunction.weightVec 4 2) with h2 | h2 <;>
    rcases hf_bool (BooleanFunction.weightVec 4 3) with h3 | h3 <;>
    rcases hf_bool (BooleanFunction.weightVec 4 4) with h4 | h4
  all_goals
    first
    | (refine ⟨Dp 0, hDp_kw 0, ?_⟩
       rw [hEU, hEDe] at *; dsimp only [v, ρ] at *; linarith)
    | (refine ⟨Dp 1, hDp_kw 1, ?_⟩
       rw [hEU, hEDo] at *; dsimp only [v, ρ] at *; linarith)
    | (refine ⟨Dp 0, hDp_kw 0, hconst_case 0 fun w hw ↦ ?_⟩
       dsimp only [v]; interval_cases w <;> assumption)
    | (refine ⟨Dp 0, hDp_kw 0, hconst_case 1 fun w hw ↦ ?_⟩
       dsimp only [v]; interval_cases w <;> assumption)

/-- **Theorem 10 (repaired single bounded symmetric test)**: There exist universal constants
`c₁, c₂ > 0` such that for all `1 ≤ k` and `2 * k ≤ n`, there exists a symmetric `(2k-1)`-wise
uniform `(c₁ k / n)^k`-biased distribution `D` such that for every `ρ ∈ [0, 1]`, there is a
single symmetric test `f : (Fin n → Bool) → [0, 1]` separating `D · N_ρ` from *every*
`(2k)`-wise uniform distribution `D₂ₖ` by at least
`(c₂ ρ / √(log(2 / ρ)))^(2k)` (when `ρ > 0`). -/
theorem exists_smallBias_symmetric_separation :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
        ∃ D : PMF (Fin n → Bool),
          IsSymmetricDist D ∧
          IsKWiseUniform D (2 * k - 1) ∧
          IsEpsBiased D ((c₁ * (k : ℝ) / (n : ℝ)) ^ k) ∧
          ∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1),
            ∃ f : (Fin n → Bool) → ℝ,
              BooleanFunction.IsSymmetric f ∧
              (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
              ∀ D₂ₖ : PMF (Fin n → Bool), IsKWiseUniform D₂ₖ (2 * k) →
                expect (xorPMF D (noisePMF n ρ hρ)) f ≥
                  expect D₂ₖ f +
                    (if ρ = 0 then 0 else
                      (c₂ * ρ / Real.sqrt (Real.log (2 / ρ))) ^ (2 * k)) := by
  set α₀ : ℝ := (10 : ℝ) ^ (-4 : ℤ)
  have hα₀_eq : α₀ = 1 / 10000 := by dsimp only [α₀]; norm_num
  have hα₀_pos : 0 < α₀ := by rw [hα₀_eq]; positivity
  have hα₀_bd : α₀ ≤ 1 / (5 * Real.exp 1) := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [hα₀_eq, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  set c₁ : ℝ := 2 * α₀
  set c₂ : ℝ := Real.sqrt (α₀ / (640 * Real.exp 1))
  refine ⟨c₁, c₂, by positivity, Real.sqrt_pos.mpr (by positivity), fun n k hk h2k ↦ ?_⟩
  let D := distAlphaPMF n k α₀ hk h2k hα₀_pos.le hα₀_bd
  refine ⟨D, distAlphaPMF_isSymmetricDist n k α₀ hk h2k hα₀_pos.le hα₀_bd,
    distAlphaPMF_kWiseUniform n k α₀ hk h2k hα₀_pos.le hα₀_bd,
    distAlphaPMF_epsBiased_pow hk h2k hα₀_pos.le hα₀_bd, fun ρ hρ ↦ ?_⟩
  by_cases hρ0 : ρ = 0
  · refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun D₂ₖ _ ↦ ?_⟩
    simp [hρ0, expect_const]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ0)
    set α : ℝ := α₀ * ρ ^ 2
    have hα_pos : 0 < α := by positivity
    have hα_le : α ≤ (10 : ℝ) ^ (-4 : ℤ) :=
      mul_le_of_le_one_right hα₀_pos.le (by nlinarith [hρ.1, hρ.2])
    obtain ⟨hf_sym, hf_bd, hsep⟩ := distAlpha_separates_twoKWise hk h2k hα_pos hα_le
    set β : ℝ := 1 / (10 * Real.exp 1 * Real.log (1 / α))
    let f : (Fin n → Bool) → ℝ := fun x ↦ (1 + fBeta n k β x) / 2
    refine ⟨f, fun σ x ↦ by dsimp only [f]; rw [hf_sym σ x], fun x ↦ by
      have hb := abs_le.mp (hf_bd x); dsimp only [f]; exact ⟨by linarith, by linarith⟩,
      fun D₂ₖ hD₂ₖ ↦ ?_⟩
    simp only [hρ0, ↓reduceIte]
    have hD_eq : expect (xorPMF D (noisePMF n ρ hρ)) f - expect D₂ₖ f =
        (expect (distAlphaPMF n k α hk h2k hα_pos.le
            ((mul_le_of_le_one_right hα₀_pos.le (by nlinarith [hρ.1, hρ.2])).trans hα₀_bd))
            (fBeta n k β) - expect D₂ₖ (fBeta n k β)) / 2 := by
      rw [distAlphaPMF_xor_noisePMF n k α₀ ρ hk h2k hα₀_pos.le hα₀_bd hρ]
      have hf_exp : ∀ μ : PMF (Fin n → Bool),
          expect μ f = (1 + expect μ (fBeta n k β)) / 2 := fun μ ↦ by
        rw [show f = fun x ↦ (1 / 2 : ℝ) * (1 + fBeta n k β x) from funext fun x ↦ by
          dsimp only [f]; ring, expect_const_mul, expect_add, expect_const]; ring
      rw [hf_exp, hf_exp]; ring
    have hgap : (α * β) ^ k / 4 ≤ expect (xorPMF D (noisePMF n ρ hρ)) f - expect D₂ₖ f := by
      rw [hD_eq]; linarith [hsep D₂ₖ hD₂ₖ]
    have hlog_pos : 0 < Real.log (2 / ρ) :=
      Real.log_pos (by rw [one_lt_div hρ_pos]; linarith [hρ.2])
    have hlog_cmp : Real.log (1 / α) ≤ 16 * Real.log (2 / ρ) := by
      have h1α : 1 / α = 10000 * (1 / ρ) ^ 2 := by
        dsimp only [α]; rw [hα₀_eq]; field_simp [hρ_pos.ne']
      have hlog10k : Real.log 10000 ≤ 14 * Real.log (2 / ρ) := by
        calc Real.log 10000 ≤ Real.log ((2 : ℝ) ^ (14 : ℕ)) :=
          Real.log_le_log (by norm_num) (by norm_num)
          _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
          _ ≤ 14 * Real.log (2 / ρ) := mul_le_mul_of_nonneg_left
                (Real.log_le_log zero_lt_two (by rw [le_div_iff₀ hρ_pos]; linarith [hρ.2]))
                  (by norm_num)
      have hlogρ : Real.log (1 / ρ) ≤ Real.log (2 / ρ) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hρ_pos.le)
      rw [h1α, Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; linarith
    have hlog_α_pos : 0 < Real.log (1 / α) := by
      rw [Real.log_pos_iff (by positivity), one_lt_div hα_pos]
      have : α ≤ 1 / 10000 := by
        simpa [show (10 : ℝ) ^ (-4 : ℤ) = 1 / 10000 by norm_num] using hα_le
      linarith
    have hbase_le : c₂ ^ 2 * ρ ^ 2 / Real.log (2 / ρ) ≤ α * β / 4 := by
      rw [Real.sq_sqrt (by positivity)]; dsimp only [α, β]
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      rw [show α₀ * ρ ^ 2 * (1 / (10 * Real.exp 1 * Real.log (1 / α))) / 4 =
          α₀ * ρ ^ 2 / (40 * Real.exp 1 * Real.log (1 / α)) by ring,
        div_le_div_iff₀ hlog_pos (by positivity),
        show α₀ / (640 * Real.exp 1) * ρ ^ 2 * (40 * Real.exp 1 * Real.log (1 / α)) =
          α₀ * ρ ^ 2 * (Real.log (1 / α) / 16) by field_simp [he_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpow_le : (c₂ * ρ / Real.sqrt (Real.log (2 / ρ))) ^ (2 * k) ≤ (α * β) ^ k / 4 := by
      rw [pow_mul, div_pow, mul_pow, Real.sq_sqrt hlog_pos.le]
      calc (c₂ ^ 2 * ρ ^ 2 / Real.log (2 / ρ)) ^ k
          ≤ (α * β / 4) ^ k := pow_le_pow_left₀ (by positivity) hbase_le k
        _ = (α * β) ^ k * (1 / 4 : ℝ) ^ k := by rw [div_eq_mul_one_div, mul_pow]
        _ ≤ (α * β) ^ k * (1 / 4 : ℝ) ^ 1 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
              (by positivity)
        _ = (α * β) ^ k / 4 := by rw [pow_one]; ring
    linarith

/-- **Theorem 10 (per-$D_{2k}$ Boolean symmetric test)**: Applying Claim 24 to
`exists_smallBias_symmetric_separation` gives, for every $(2k)$-wise uniform distribution $D_{2k}$,
a $\{0, 1\}$-valued symmetric test $f$ separating $D \cdot N_\rho$ from $D_{2k}$ by at least
$(c_2 \rho / \sqrt{\log(2 / \rho)})^{2k}$ (when $\rho > 0$). -/
theorem exists_smallBias_symmetric_boolean_separation :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
        ∃ D : PMF (Fin n → Bool),
          IsSymmetricDist D ∧
          IsKWiseUniform D (2 * k - 1) ∧
          IsEpsBiased D ((c₁ * (k : ℝ) / (n : ℝ)) ^ k) ∧
          ∀ (ρ : ℝ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1),
            ∀ D₂ₖ : PMF (Fin n → Bool), IsKWiseUniform D₂ₖ (2 * k) →
              ∃ f : (Fin n → Bool) → ℝ,
                BooleanFunction.IsSymmetric f ∧
                (∀ x, f x = 0 ∨ f x = 1) ∧
                expect (xorPMF D (noisePMF n ρ hρ)) f ≥
                  expect D₂ₖ f +
                    (if ρ = 0 then 0 else
                      (c₂ * ρ / Real.sqrt (Real.log (2 / ρ))) ^ (2 * k)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hmain⟩ := exists_smallBias_symmetric_separation
  refine ⟨c₁, c₂, hc₁, hc₂, fun n k hk h2k ↦ ?_⟩
  obtain ⟨D, hsym, hkw, hbias, hsep⟩ := hmain n k hk h2k
  refine ⟨D, hsym, hkw, hbias, fun ρ hρ D₂ₖ hD₂ₖ ↦ ?_⟩
  obtain ⟨f, hf_sym, hf_rng, hf_sep⟩ := hsep ρ hρ
  let g : (Fin n → Bool) → ℝ := fun x ↦ 2 * f x - 1
  let δ : ℝ := if ρ = 0 then 0 else (c₂ * ρ / Real.sqrt (Real.log (2 / ρ))) ^ (2 * k)
  have hg_exp : ∀ μ : PMF (Fin n → Bool), expect μ g = 2 * expect μ f - 1 := fun μ ↦ by
    dsimp only [g]; rw [expect_sub, expect_const_mul, expect_const]
  obtain ⟨g', hg'_sym, hg'_pm, hg'_sep⟩ := exists_boolean_symmetric_of_bounded
    (D₁ := xorPMF D (noisePMF n ρ hρ)) (D₂ := D₂ₖ) (f := g) (ε := 2 * δ)
    (fun σ x ↦ by dsimp only [g]; rw [hf_sym σ x])
    (fun x ↦ by rw [abs_le]; dsimp only [g]; exact ⟨by linarith [(hf_rng x).1],
      by linarith [(hf_rng x).2]⟩)
    (by rw [hg_exp, hg_exp]; linarith [hf_sep D₂ₖ hD₂ₖ])
  let f' : (Fin n → Bool) → ℝ := fun x ↦ (1 + g' x) / 2
  refine ⟨f', fun σ x ↦ by dsimp only [f']; rw [hg'_sym σ x], fun x ↦ by
    dsimp only [f']
    rcases hg'_pm x with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)], ?_⟩
  have hf'_exp : ∀ μ : PMF (Fin n → Bool), expect μ f' = (1 + expect μ g') / 2 := fun μ ↦ by
    rw [show f' = fun x ↦ (1 / 2 : ℝ) * (1 + g' x) from funext fun x ↦ by dsimp only [f']; ring,
      expect_const_mul, expect_add, expect_const]; ring
  rw [hf'_exp, hf'_exp]; linarith

end Papers.lipics_ccc_2024_18
