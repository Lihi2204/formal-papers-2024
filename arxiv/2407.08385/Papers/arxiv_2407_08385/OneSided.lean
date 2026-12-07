module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.MajorityAmplification
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Computability.QueryComplexity.ApproximateDegree.Or
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided approximate degree and AND-amplification (Appendix A)

This module formalizes Appendix A of `arXiv:2407.08385` unconditionally under standard Lean
axioms:

* LP duality characterization of one-sided approximate degree (Lemma A.3 / `lem:odeg-char`).
* One-sided error reduction for `0 < ε₁ < 1/2`.
* Optimal lower bound `odeg_{1/3}(OR_m) = Ω(√m)` via Minsky–Papert symmetrization, the
  Ehlich–Zeller bound, and Chebyshev extremal growth outside `[-1, 1]`.
* **Observation A.5 (`obs: and amplification`)**:
  `adeg(f ∘ AND_t ∘ g) = Ω(adeg(f) · odeg(g))` for `t = Θ(log n)`.
* **Corollary A.4 (`cor: onesided amp`)**:
  `adeg(f ∘ AND_t ∘ OR_m) = Ω(adeg(f) · adeg(OR_m))` for `t = Θ(log n)`.

## Main results

* `Papers.arxiv_2407_08385.lemma_A_3_odeg_char`: LP duality for one-sided approximate degree.
* `Papers.arxiv_2407_08385.oneSidedApproxDegree_error_reduction`: error reduction for `odeg_ε`.
* `Papers.arxiv_2407_08385.card_le_mul_oneSidedApproxDegree_or_sq`: `m ≤ 60 * odeg(OR_m)^2`.
* `Papers.arxiv_2407_08385.observation_A_5_and_amplification`:
  `adeg(f ∘ AND_t ∘ g) = Ω(adeg(f) · odeg(g))`.
* `Papers.arxiv_2407_08385.corollary_A_4_onesided_amp`:
  `adeg(f ∘ AND_t ∘ OR_m) = Ω(adeg(f) · adeg(OR_m))`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Polynomial Matrix Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Lemma A.3: LP duality for one-sided approximate degree -/

/-- Lemma A.3 (`lem:odeg-char`): `odeg_ε(f) > d` iff there exists a dual polynomial `ψ` with
`‖ψ‖₁ = 1`, `⟨ψ, f⟩ > ε`, `ψ ⊥ lowDegree d`, and `ψ(x) ≤ 0` for all `x ∈ f⁻¹(0)`. -/
theorem lemma_A_3_odeg_char {n d : ℕ} (ε : ℝ≥0) (f : BooleanFunction n) :
    d < oneSidedApproxDegree ε f ↔
      ∃ ψ : BitString n → ℝ,
        (∑ x, |ψ x| = 1) ∧
        ((ε : ℝ) < ∑ x, ψ x * bitVal ℝ (f x)) ∧
        (∀ p ∈ lowDegree ℝ (Fin n) d, ∑ x, ψ x * p x = 0) ∧
        (∀ x, f x = false → ψ x ≤ 0) := by
  classical
  have hiff : d < oneSidedApproxDegree ε f ↔
      ¬∃ p ∈ lowDegree ℝ (Fin n) d, IsOneSidedApprox ε f p := by
    constructor
    · rintro hlt ⟨p, hp, hpf⟩
      have := oneSidedApproxDegree_le_of_mem_lowDegree hp hpf
      omega
    · intro hno
      by_contra hle
      push Not at hle
      obtain ⟨p, hp, hpf⟩ := exists_mem_lowDegree_oneSidedApproxDegree ε f
      exact hno ⟨p, lowDegree_mono hle hp, hpf⟩
  rw [hiff]
  constructor
  · intro hno
    let κ := {S : Finset (Fin n) // #S ≤ d}
    let A : Matrix (BitString n ⊕ BitString n) κ ℝ := fun r S =>
      match r with
      | Sum.inl x => monomial ℝ S.1 x
      | Sum.inr x => if f x then -monomial ℝ S.1 x else 0
    let b : BitString n ⊕ BitString n → ℝ := fun r =>
      match r with
      | Sum.inl x => bitVal ℝ (f x) + (ε : ℝ)
      | Sum.inr x => if f x then -1 + (ε : ℝ) else 0
    have hinfeas : ¬∃ c : κ → ℝ, A *ᵥ c ≤ b := by
      rintro ⟨c, hc⟩
      let p : BitString n → ℝ := fun x => ∑ S : κ, c S * monomial ℝ S.1 x
      have hp : p ∈ lowDegree ℝ (Fin n) d := by
        have : p = ∑ S : κ, c S • monomial ℝ S.1 := by funext x; simp [p]
        rw [this]
        exact Submodule.sum_mem _ fun S _ =>
          Submodule.smul_mem _ _ (monomial_mem_lowDegree S.2)
      refine hno ⟨p, hp, fun x hx => ?_, fun x hx => ?_⟩
      · have h1 := hc (Sum.inl x)
        have h2 := hc (Sum.inr x)
        simp only [mulVec, dotProduct, A, b, hx, ↓reduceIte, bitVal_true, neg_mul,
          sum_neg_distrib] at h1 h2
        have hp_eq : p x = ∑ S : κ, monomial ℝ S.1 x * c S :=
          sum_congr rfl fun S _ => mul_comm _ _
        rw [abs_le]
        constructor <;> linarith
      · have h1 := hc (Sum.inl x)
        simp only [mulVec, dotProduct, A, b, hx, bitVal_false, zero_add] at h1
        have hp_eq : p x = ∑ S : κ, monomial ℝ S.1 x * c S :=
          sum_congr rfl fun S _ => mul_comm _ _
        linarith
    obtain ⟨y, hy0, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).1 hinfeas
    let ψ₀ : BitString n → ℝ := fun x => (if f x then y (Sum.inr x) else 0) - y (Sum.inl x)
    have hnonpos : ∀ x, f x = false → ψ₀ x ≤ 0 := fun x hx => by
      simp only [ψ₀, hx, Bool.false_eq_true, ↓reduceIte, zero_sub, neg_nonpos]
      exact hy0 (Sum.inl x)
    have horth_mon : ∀ S : Finset (Fin n), #S ≤ d → ∑ x, ψ₀ x * monomial ℝ S x = 0 := by
      intro S hS
      have h := congr_fun hyA ⟨S, hS⟩
      simp only [vecMul, dotProduct, Fintype.sum_sum_type, A, Pi.zero_apply] at h
      have hrew : ∑ x, y (Sum.inr x) * (if f x then -monomial ℝ S x else 0) =
          -∑ x, (if f x then y (Sum.inr x) else 0) * monomial ℝ S x := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun x _ => by cases f x <;> simp
      rw [hrew] at h
      calc ∑ x, ψ₀ x * monomial ℝ S x
          = ∑ x, ((if f x then y (Sum.inr x) else 0) * monomial ℝ S x -
              y (Sum.inl x) * monomial ℝ S x) :=
            sum_congr rfl fun x _ => sub_mul _ _ _
        _ = (∑ x, (if f x then y (Sum.inr x) else 0) * monomial ℝ S x) -
              ∑ x, y (Sum.inl x) * monomial ℝ S x := by rw [sum_sub_distrib]
        _ = 0 := by linarith
    have horth : ∀ p ∈ lowDegree ℝ (Fin n) d, ∑ x, ψ₀ x * p x = 0 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem _ h => obtain ⟨S, hS, rfl⟩ := h; exact horth_mon S hS
      | zero => simp
      | add p₁ p₂ _ _ ih₁ ih₂ =>
        simp only [Pi.add_apply, mul_add, sum_add_distrib, ih₁, ih₂, add_zero]
      | smul a p _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← mul_sum, ih, mul_zero]
    have hcorr₀ : (ε : ℝ) * ∑ x, |ψ₀ x| < ∑ x, ψ₀ x * bitVal ℝ (f x) := by
      simp only [dotProduct, Fintype.sum_sum_type, b] at hyb
      have h1 : (ε : ℝ) * ∑ x, (y (Sum.inl x) + if f x then y (Sum.inr x) else 0) <
          ∑ x, ψ₀ x * bitVal ℝ (f x) := by
        have hrew : ∑ x, y (Sum.inl x) * (bitVal ℝ (f x) + (ε : ℝ)) +
            ∑ x, y (Sum.inr x) * (if f x then -1 + (ε : ℝ) else 0) =
            (ε : ℝ) * ∑ x, (y (Sum.inl x) + if f x then y (Sum.inr x) else 0) -
              ∑ x, ψ₀ x * bitVal ℝ (f x) := by
          rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => ?_
          cases hfx : f x <;> simp [ψ₀, hfx] <;> ring
        linarith
      have habs : ∑ x, |ψ₀ x| ≤ ∑ x, (y (Sum.inl x) + if f x then y (Sum.inr x) else 0) := by
        refine sum_le_sum fun x _ => ?_
        have h1' : 0 ≤ y (Sum.inl x) := hy0 (Sum.inl x)
        have h2' : 0 ≤ (if f x then y (Sum.inr x) else 0) := by
          split_ifs
          · exact hy0 (Sum.inr x)
          · exact le_rfl
        rw [abs_le]
        constructor <;> dsimp only [ψ₀] <;> linarith
      exact (mul_le_mul_of_nonneg_left habs ε.coe_nonneg).trans_lt h1
    set N : ℝ := ∑ x, |ψ₀ x|
    have hN_pos : 0 < N := by
      have hN_nn : 0 ≤ N := sum_nonneg fun _ _ => abs_nonneg _
      rcases hN_nn.eq_or_lt with h0 | hpos
      · exfalso
        have hsum0 : ∑ x, |ψ₀ x| = 0 := h0.symm
        have hzero : ∀ x, ψ₀ x = 0 := fun x =>
          abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 hsum0 x
            (mem_univ x))
        have hrhs : ∑ x, ψ₀ x * bitVal ℝ (f x) = 0 := sum_eq_zero fun x _ => by simp [hzero x]
        rw [← h0, hrhs, mul_zero] at hcorr₀
        exact lt_irrefl 0 hcorr₀
      · exact hpos
    refine ⟨fun x => N⁻¹ * ψ₀ x, ?_, ?_, fun p hp => ?_, fun x hx => ?_⟩
    · simp only [abs_mul, abs_inv, abs_of_pos hN_pos, ← mul_sum]
      exact inv_mul_cancel₀ hN_pos.ne'
    · simp only [mul_assoc, ← mul_sum]
      rw [← mul_lt_mul_iff_right₀ hN_pos, ← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul]
      linarith
    · simp only [mul_assoc, ← mul_sum, horth p hp, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hN_pos.le) (hnonpos x hx)
  · rintro ⟨ψ, hnorm, hcorr, horth, hnonpos⟩ ⟨p, hp, h1, h0⟩
    have hle : ∑ x, ψ x * bitVal ℝ (f x) ≤ (ε : ℝ) := by
      calc ∑ x, ψ x * bitVal ℝ (f x)
          = ∑ x, ψ x * (bitVal ℝ (f x) - p x) := by
            have := horth p hp
            rw [show (∑ x, ψ x * (bitVal ℝ (f x) - p x)) =
              (∑ x, ψ x * bitVal ℝ (f x)) - ∑ x, ψ x * p x by
                simp [mul_sub, sum_sub_distrib], this, sub_zero]
        _ ≤ ∑ x, |ψ x| * (ε : ℝ) := by
            refine sum_le_sum fun x _ => ?_
            cases hfx : f x
            · have hψ : ψ x ≤ 0 := hnonpos x hfx
              have hp0 : p x ≤ (ε : ℝ) := h0 x hfx
              rw [bitVal_false, zero_sub, mul_neg, abs_of_nonpos hψ]
              nlinarith
            · rw [bitVal_true]
              have hp1 : |p x - 1| ≤ (ε : ℝ) := h1 x hfx
              calc ψ x * (1 - p x) ≤ |ψ x * (1 - p x)| := le_abs_self _
                _ = |ψ x| * |p x - 1| := by rw [abs_mul, abs_sub_comm]
                _ ≤ |ψ x| * (ε : ℝ) := mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
        _ = (∑ x, |ψ x|) * (ε : ℝ) := (sum_mul ..).symm
        _ = (ε : ℝ) := by rw [hnorm, one_mul]
    linarith

/-! ### One-sided error reduction -/

/-- One-sided error reduction: for `0 < ε₁ < 1/2` and `0 < ε₂`, if `(ε₁ / (1 - ε₁))^(2k) ≤ ε₂`,
then `odeg_{ε₂}(f) ≤ 2k * odeg_{ε₁}(f)`. -/
theorem oneSidedApproxDegree_error_reduction {ε₁ ε₂ : ℝ≥0}
    (hε₁_lt : (ε₁ : ℝ) < 1 / 2) (hε₂_pos : 0 < (ε₂ : ℝ)) :
    ∃ C : ℕ, 0 < C ∧ ∀ {n : ℕ} (f : BooleanFunction n),
      oneSidedApproxDegree ε₂ f ≤ C * oneSidedApproxDegree ε₁ f := by
  have h1e : 0 < 1 - (ε₁ : ℝ) := by linarith
  set r : ℝ := (ε₁ : ℝ) / (1 - (ε₁ : ℝ))
  have hr0 : 0 ≤ r := div_nonneg ε₁.coe_nonneg h1e.le
  have hr1 : r < 1 := (div_lt_one h1e).2 (by linarith)
  have htend : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < k ∧ r ^ (2 * k) ≤ (ε₂ : ℝ) := by
    have hev := (tendsto_order.1 htend).2 (ε₂ : ℝ) hε₂_pos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M, hM⟩ := hev
    refine ⟨max M 1, by positivity, (hM (2 * max M 1) (by omega)).le⟩
  refine ⟨2 * k, by omega, fun {n} f => ?_⟩
  rcases le_or_gt (1 : ℝ) (ε₂ : ℝ) with hge | hlt
  · have hzero : oneSidedApproxDegree ε₂ f ≤ 0 :=
      oneSidedApproxDegree_le_of_mem_lowDegree (const_mem_lowDegree 0 (1 : ℝ))
        ⟨fun _ _ => by simp, fun _ _ => hge⟩
    exact hzero.trans (Nat.zero_le _)
  obtain ⟨p, hp, h1, h0⟩ := exists_mem_lowDegree_oneSidedApproxDegree ε₁ f
  set c : ℝ := (1 - (ε₂ : ℝ)) / (1 - (ε₁ : ℝ)) ^ (2 * k)
  have hc0 : 0 < c := div_pos (by linarith) (pow_pos h1e _)
  set q : BitString n → ℝ := 1 - c • (1 - p) ^ (2 * k)
  have hq_mem : q ∈ lowDegree ℝ (Fin n) (2 * k * oneSidedApproxDegree ε₁ f) :=
    Submodule.sub_mem _ (one_mem_lowDegree _)
      (Submodule.smul_mem _ c (pow_mem_lowDegree (one_sub_mem_lowDegree hp) (2 * k)))
  refine oneSidedApproxDegree_le_of_mem_lowDegree hq_mem ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hpx : |1 - p x| ≤ (ε₁ : ℝ) := by rw [abs_sub_comm]; exact h1 x hx
    have hpow : (1 - p x) ^ (2 * k) ≤ (ε₁ : ℝ) ^ (2 * k) := by
      have hsq : (1 - p x) ^ (2 * k) = |1 - p x| ^ (2 * k) := by
        rw [pow_mul, ← sq_abs, ← pow_mul]
      rw [hsq]
      exact pow_le_pow_left₀ (abs_nonneg _) hpx (2 * k)
    have hpow0 : 0 ≤ (1 - p x) ^ (2 * k) := by rw [pow_mul]; positivity
    have hval : q x - 1 = -(c * (1 - p x) ^ (2 * k)) := by
      simp only [q, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
      ring
    rw [hval, abs_neg, abs_of_nonneg (mul_nonneg hc0.le hpow0)]
    calc c * (1 - p x) ^ (2 * k)
        ≤ c * (ε₁ : ℝ) ^ (2 * k) := mul_le_mul_of_nonneg_left hpow hc0.le
      _ = (1 - (ε₂ : ℝ)) * r ^ (2 * k) := by dsimp only [c, r]; rw [div_pow]; ring
      _ ≤ 1 * r ^ (2 * k) := by nlinarith [pow_nonneg hr0 (2 * k), ε₂.coe_nonneg]
      _ ≤ (ε₂ : ℝ) := by linarith [hk.2]
  · have hpx : 1 - (ε₁ : ℝ) ≤ 1 - p x := by linarith [h0 x hx]
    have hpow : (1 - (ε₁ : ℝ)) ^ (2 * k) ≤ (1 - p x) ^ (2 * k) :=
      pow_le_pow_left₀ h1e.le hpx (2 * k)
    have hmul : 1 - (ε₂ : ℝ) ≤ c * (1 - p x) ^ (2 * k) := by
      calc 1 - (ε₂ : ℝ) = c * (1 - (ε₁ : ℝ)) ^ (2 * k) := by
            dsimp only [c]; field_simp [(pow_pos h1e (2 * k)).ne']
        _ ≤ c * (1 - p x) ^ (2 * k) := mul_le_mul_of_nonneg_left hpow hc0.le
    simp only [q, Pi.sub_apply, Pi.one_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    linarith

/-! ### Lower bound `odeg_{1/3}(OR_m) = Ω(√m)` via Chebyshev extremality -/

/-- Chebyshev extremal growth outside `[-1, 1]`: if `s : ℝ[X]` has degree at most `d` and
`|s.eval u| ≤ M` on `[-1, 1]`, then `|s.eval x| ≤ M * (Chebyshev.T ℝ d).eval x` for all `x ≥ 1`. -/
theorem abs_eval_le_mul_eval_T_of_one_le {d : ℕ} {s : ℝ[X]} (hs : s.natDegree ≤ d) {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |s.eval u| ≤ M) {x : ℝ} (hx : 1 ≤ x) :
    |s.eval x| ≤ M * (Chebyshev.T ℝ d).eval x := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hTx : 1 ≤ (Chebyshev.T ℝ d).eval x := by
    have := Chebyshev.one_add_sq_mul_le_eval_T d (μ := x - 1) (sub_nonneg.2 hx)
    rw [add_sub_cancel] at this
    nlinarith [sq_nonneg (d : ℝ)]
  rcases hx.eq_or_lt with rfl | hx1
  · have hT1 : (Chebyshev.T ℝ d).eval 1 = 1 := by
      rw [← Real.cos_zero, Chebyshev.T_real_cos]; simp
    rw [hT1, mul_one]; exact hM 1 ⟨by norm_num, le_rfl⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hdeg0 : s = C (s.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hs)
    have h0 := hM 0 ⟨by norm_num, by norm_num⟩
    rw [hdeg0, eval_C] at h0 ⊢
    exact h0.trans (le_mul_of_one_le_right hM0 hTx)
  -- Proof by contradiction: if `|s(x)| > M * T_d(x)`, construct `r = ±s - (|s(x)| / T_d(x)) * T_d`
  -- which has `d` roots in `[-1, 1]` by IVT at the `d + 1` extrema `cos(k π / d)` plus a root at
  -- `x`.
  by_contra hlt
  push Not at hlt
  set σ : ℝ := if 0 ≤ s.eval x then 1 else -1
  have hσ_val : σ * s.eval x = |s.eval x| := by
    dsimp only [σ]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  set c : ℝ := |s.eval x| / (Chebyshev.T ℝ d).eval x
  have hc_gt : M < c := by dsimp only [c]; rw [lt_div_iff₀ (by linarith)]; linarith
  set r : ℝ[X] := C c * Chebyshev.T ℝ d - C σ * s
  have hr_deg : r.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (by rw [Chebyshev.natDegree_T]; simp)
    · exact (natDegree_C_mul_le _ _).trans hs
  have hr_x : r.eval x = 0 := by
    simp only [r, eval_sub, eval_mul, eval_C, hσ_val, c]
    rw [div_mul_cancel₀ _ (by linarith : (Chebyshev.T ℝ d).eval x ≠ 0), sub_self]
  -- Evaluate `r` at the `d + 1` Chebyshev extrema `u_k = cos (k π / d)` (`k = 0, ..., d`).
  let u (k : ℕ) : ℝ := Real.cos (k * Real.pi / d)
  have hu_Icc (k : ℕ) : u k ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hu_strict (k : ℕ) (hk : k < d) : u (k + 1) < u k := by
    dsimp only [u]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
      have : ((k + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    · rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < d)]
      push_cast; nlinarith [Real.pi_pos]
  have hr_sign (k : ℕ) :
      (Even k → 0 < r.eval (u k)) ∧ (Odd k → r.eval (u k) < 0) := by
    have hTu : (Chebyshev.T ℝ d).eval (u k) = (-1 : ℝ) ^ k := by
      dsimp only [u]
      rw [Chebyshev.T_real_cos, Int.cast_natCast]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
      rw [show (d : ℝ) * (k * Real.pi / d) = k * Real.pi by field_simp]
      exact Real.cos_nat_mul_pi k
    have hsu : |σ * s.eval (u k)| ≤ M := by
      rw [abs_mul, hσ_abs, one_mul]; exact hM (u k) (hu_Icc k)
    have hsu' := abs_le.1 hsu
    simp only [r, eval_sub, eval_mul, eval_C, hTu]
    constructor
    · intro hev
      rw [hev.neg_one_pow, mul_one]; linarith
    · intro hodd
      rw [hodd.neg_one_pow, mul_neg_one]; linarith
  -- By IVT, each interval `(u (k+1), u k)` (`k < d`) contains a root `ξ k` of `r`.
  have hex_root (k : ℕ) (hk : k < d) : ∃ ξ ∈ Set.Ioo (u (k + 1)) (u k), r.eval ξ = 0 := by
    have hlt_u : u (k + 1) < u k := hu_strict k hk
    rcases Nat.even_or_odd k with hev | hodd
    · have hpos : 0 < r.eval (u k) := (hr_sign k).1 hev
      have hneg : r.eval (u (k + 1)) < 0 := (hr_sign (k + 1)).2 hev.add_one
      have hmem : (0 : ℝ) ∈ Set.Ioo (r.eval (u (k + 1))) (r.eval (u k)) := ⟨hneg, hpos⟩
      have hsub := intermediate_value_Ioo hlt_u.le r.continuous.continuousOn hmem
      exact hsub
    · have hneg : r.eval (u k) < 0 := (hr_sign k).2 hodd
      have hpos : 0 < r.eval (u (k + 1)) := (hr_sign (k + 1)).1 (Odd.add_one hodd)
      have hmem : (0 : ℝ) ∈ Set.Ioo (r.eval (u k)) (r.eval (u (k + 1))) := ⟨hneg, hpos⟩
      exact intermediate_value_Ioo' hlt_u.le r.continuous.continuousOn hmem
  choose ξ hξ_mem hξ_root using hex_root
  -- The `d` roots `ξ k` (`k < d`) plus `x > 1 ≥ u 0` give `d + 1` distinct roots of `r ≠ 0`.
  have hr_ne : r ≠ 0 := by
    intro h0
    have := (hr_sign 0).1 ⟨0, rfl⟩
    simp [h0] at this
  let rootsFin : Finset ℝ := insert x ((range d).attach.image fun k => ξ k.1 (mem_range.1 k.2))
  have hξ_inj : ∀ k₁ k₂ (hk₁ : k₁ < d) (hk₂ : k₂ < d), ξ k₁ hk₁ = ξ k₂ hk₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    have hanti : ∀ a b, a ≤ b → b ≤ d → u b ≤ u a := by
      intro a b hab hbd
      dsimp only [u]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [div_le_iff₀ (by positivity : (0 : ℝ) < d)]
        have : (b : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbd
        nlinarith [Real.pi_pos]
      · rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < d)]
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        nlinarith [Real.pi_pos]
    rcases lt_trichotomy k₁ k₂ with h12 | rfl | h21
    · exfalso
      have h1 := (hξ_mem k₁ hk₁).1
      have h2 := (hξ_mem k₂ hk₂).2
      have h3 := hanti (k₁ + 1) k₂ (by omega) (by omega)
      linarith
    · rfl
    · exfalso
      have h1 := (hξ_mem k₂ hk₂).1
      have h2 := (hξ_mem k₁ hk₁).2
      have h3 := hanti (k₂ + 1) k₁ (by omega) (by omega)
      linarith
  have hx_notMem : x ∉ (range d).attach.image fun k => ξ k.1 (mem_range.1 k.2) := by
    intro hmem
    rw [mem_image] at hmem
    obtain ⟨⟨k, hk⟩, -, hkx⟩ := hmem
    have h1 := (hξ_mem k (mem_range.1 hk)).2
    have h2 : u k ≤ 1 := (hu_Icc k).2
    linarith
  have hcard : #rootsFin = d + 1 := by
    rw [card_insert_of_notMem hx_notMem, card_image_of_injOn, card_attach, card_range]
    intro a _ b _ hab
    exact Subtype.ext (hξ_inj a.1 b.1 (mem_range.1 a.2) (mem_range.1 b.2) hab)
  have hsub : rootsFin.val ≤ r.roots := by
    refine (Multiset.le_iff_subset rootsFin.nodup).2 fun z hz => ?_
    rw [mem_roots hr_ne, IsRoot]
    change z ∈ rootsFin at hz
    simp only [rootsFin, mem_insert, mem_image, mem_attach, true_and, Subtype.exists] at hz
    rcases hz with rfl | ⟨k, hk, rfl⟩
    · exact hr_x
    · exact hξ_root k (mem_range.1 hk)
  have hle_deg : #rootsFin ≤ r.natDegree :=
    (Multiset.card_le_card hsub).trans (card_roots' r)
  omega

/-- Upper bound on Chebyshev growth beyond `1`: `T_d(1 + μ) ≤ (1 + √(2 μ + μ^2) + μ)^d` for
`μ ≥ 0`. -/
private theorem eval_T_one_add_le (d : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    (Chebyshev.T ℝ d).eval (1 + μ) ≤ (1 + μ + Real.sqrt (2 * μ + μ ^ 2)) ^ d := by
  set r : ℝ := 1 + μ + Real.sqrt (2 * μ + μ ^ 2)
  have hsq : Real.sqrt (2 * μ + μ ^ 2) ^ 2 = 2 * μ + μ ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by dsimp only [r]; linarith [Real.sqrt_nonneg (2 * μ + μ ^ 2)]
  have hr_eq : r ^ 2 - 2 * (1 + μ) * r + 1 = 0 := by
    dsimp only [r]; nlinarith
  -- Prove simultaneously `T_k(1 + μ) ≤ r^k` and `T_{k+1}(1 + μ) ≤ r * T_k(1 + μ)`? Even easier:
  -- `T_k(1 + μ) = (r^k + r^{-k}) / 2 ≤ r^k`!
  have hclosed : ∀ k : ℕ, (Chebyshev.T ℝ k).eval (1 + μ) = (r ^ k + (r⁻¹) ^ k) / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simp
      | 1 =>
        simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
        have hr_pos : 0 < r := by linarith
        have hinv : r + r⁻¹ = 2 * (1 + μ) := by
          field_simp [hr_pos.ne']
          linarith
        linarith
      | k + 2 =>
        have hcast2 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
        have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        have hrec : (Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval (1 + μ) =
            2 * (1 + μ) * (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval (1 + μ) -
              (Chebyshev.T ℝ (k : ℤ)).eval (1 + μ) := by
          rw [hcast2, hcast1, Chebyshev.T_add_two]
          simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
        rw [hrec, ih (k + 1) (by omega), ih k (by omega)]
        have hr_pos : 0 < r := by linarith
        have hinv_eq : 2 * (1 + μ) * r⁻¹ - (r⁻¹) ^ 2 = 1 := by
          field_simp [hr_pos.ne']
          linarith
        have h1 : 2 * (1 + μ) * r ^ (k + 1) - r ^ k = r ^ (k + 2) := by
          have hr2 : 2 * (1 + μ) * r - 1 = r ^ 2 := by linarith
          calc 2 * (1 + μ) * r ^ (k + 1) - r ^ k
              = r ^ k * (2 * (1 + μ) * r - 1) := by rw [pow_succ]; ring
            _ = r ^ k * r ^ 2 := by rw [hr2]
            _ = r ^ (k + 2) := by rw [pow_add]
        have h2 : 2 * (1 + μ) * (r⁻¹) ^ (k + 1) - (r⁻¹) ^ k = (r⁻¹) ^ (k + 2) := by
          have hri2 : 2 * (1 + μ) * r⁻¹ - 1 = (r⁻¹) ^ 2 := by linarith
          calc 2 * (1 + μ) * (r⁻¹) ^ (k + 1) - (r⁻¹) ^ k
              = (r⁻¹) ^ k * (2 * (1 + μ) * r⁻¹ - 1) := by rw [pow_succ]; ring
            _ = (r⁻¹) ^ k * (r⁻¹) ^ 2 := by rw [hri2]
            _ = (r⁻¹) ^ (k + 2) := by rw [pow_add]
        linarith
  rw [hclosed d]
  have hinv_le : (r⁻¹) ^ d ≤ r ^ d :=
    pow_le_pow_left₀ (by positivity) ((inv_le_one₀ (by linarith)).2 hr1 |>.trans hr1) d
  linarith

/-- One-sided approximate degree of `OR_m` is `Ω(√m)`: `m ≤ 60 * odeg_{1/3}(OR_m)^2` for `m ≥ 1`. -/
theorem card_le_mul_oneSidedApproxDegree_or_sq {m : ℕ} (hm : 1 ≤ m) :
    m ≤ 60 * oneSidedApproxDegree (1 / 3) (threshold m 1) ^ 2 := by
  set d := oneSidedApproxDegree (1 / 3) (threshold m 1)
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · -- `d = 0`: impossible since `OR_m` is non-constant for `m ≥ 1`.
    exfalso
    obtain ⟨p, hp, h1, h0⟩ := exists_mem_lowDegree_oneSidedApproxDegree (1 / 3) (threshold m 1)
    change p ∈ lowDegree ℝ (Fin m) d at hp
    rw [hd0] at hp
    have hconst : ∀ x y : BitString m, p x = p y := by
      have hspan : p ∈ Submodule.span ℝ {(1 : BitString m → ℝ)} := by
        simpa [lowDegree, Set.image_singleton] using hp
      rw [Submodule.mem_span_singleton] at hspan
      obtain ⟨c, rfl⟩ := hspan
      intro x y; simp
    have ht : threshold m 1 (fun _ => true) = true :=
      (threshold_one_right _).trans (decide_eq_true ⟨⟨0, hm⟩, rfl⟩)
    have hf : threshold m 1 (fun _ => false) = false := by
      rw [threshold_one_right]; simp
    have hge := (abs_le.1 (h1 (fun _ => true) ht)).1
    have hle := h0 (fun _ => false) hf
    have heq := hconst (fun _ => true) (fun _ => false)
    norm_num at hge hle
    linarith
  rcases le_or_gt m 60 with hm60 | hm60
  · have : 1 ≤ d ^ 2 := by nlinarith
    nlinarith
  -- Now `m ≥ 61` and `d ≥ 1`. Suppose for contradiction `60 * d ^ 2 < m`.
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp, h1, h0⟩ := exists_mem_lowDegree_oneSidedApproxDegree (1 / 3) (threshold m 1)
  obtain ⟨q, hq_deg, hq_avg⟩ := exists_natDegree_le_eval_eq_layerAverage hp
  have hlayer (k : ℕ) (hk : k ≤ m) :
      ({x : BitString m | weight x = k} : Finset (BitString m)).Nonempty :=
    weightLayer_nonempty hk
  have hq0 : q.eval 0 ≤ 1 / 3 := by
    have := hq_avg 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at this
    rw [this, layerAverage]
    refine Finset.expect_le (hlayer 0 (Nat.zero_le m)) fun x hx => ?_
    have hwx : weight x = 0 := (mem_filter.1 hx).2
    have hfx : threshold m 1 x = false := by
      rw [← Bool.not_eq_true, threshold_eq_true_iff]; omega
    simpa using h0 x hfx
  have hqk (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) : |q.eval (k : ℝ) - 1| ≤ 1 / 3 := by
    have := hq_avg k (by rw [Fintype.card_fin]; exact hkm)
    rw [this, layerAverage]
    have hlo : (2 / 3 : ℝ) ≤ Finset.expect {x : BitString m | weight x = k} p :=
      Finset.le_expect (hlayer k hkm) fun x hx => by
        have hfx : threshold m 1 x = true :=
          threshold_eq_true_iff.2 (by rw [(mem_filter.1 hx).2]; exact hk1)
        have := (abs_le.1 (h1 x hfx)).1; norm_num at this; linarith
    have hhi : Finset.expect {x : BitString m | weight x = k} p ≤ (4 / 3 : ℝ) :=
      Finset.expect_le (hlayer k hkm) fun x hx => by
        have hfx : threshold m 1 x = true :=
          threshold_eq_true_iff.2 (by rw [(mem_filter.1 hx).2]; exact hk1)
        have := (abs_le.1 (h1 x hfx)).2; norm_num at this; linarith
    rw [abs_le]; constructor <;> linarith
  -- Shift `r(t) = q(t + 1) - 1` on `[0, N]` where `N = m - 1 ≥ 60`.
  set N : ℕ := m - 1
  have hN_pos : 0 < N := by omega
  have hNR_eq : (N : ℝ) = (m : ℝ) - 1 := by exact_mod_cast rfl
  set r : ℝ[X] := q.comp (X + 1) - 1
  have hr_deg : r.natDegree ≤ d := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine natDegree_comp_le.trans ?_
    have hX1 : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le natDegree_X_le (by simp))
    nlinarith
  have hr_grid (k : ℕ) (hk : k ≤ N) : |r.eval (k : ℝ)| ≤ 1 / 3 := by
    simp only [r, eval_sub, eval_comp, eval_add, eval_X, eval_one]
    have := hqk (k + 1) (by omega) (by omega)
    push_cast at this
    exact this
  -- Ehlich–Zeller bound on `[0, N]`: since `60 d^2 < m` and `N = m - 1 ≥ 60`, `d^2 ≤ N / 50`,
  -- so `|r(t)| ≤ (50 / 49) * (1 / 3) ≤ 2 / 5` on `[0, N]`.
  have hr_Icc (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) N) : |r.eval t| ≤ 2 / 5 := by
    have hez := Polynomial.sub_mul_abs_eval_le_of_forall_nat hr_deg hN_pos hr_grid ht
    have hdN : 6 * ((d : ℝ) ^ 2) ≤ (N : ℝ) := by
      have : 6 * d ^ 2 ≤ N := by omega
      exact_mod_cast this
    have hpos : 0 < (N : ℝ) - (d : ℝ) ^ 2 := by
      nlinarith [show (60 : ℝ) ≤ N by exact_mod_cast (by omega : 60 ≤ N)]
    nlinarith [abs_nonneg (r.eval t)]
  -- Rescale `[0, N]` to `[-1, 1]` via `s(u) = r(N * (1 - u) / 2)`.
  set L : ℝ[X] := C ((N : ℝ) / 2) * (1 - X)
  set s : ℝ[X] := r.comp L
  have hs_deg : s.natDegree ≤ d := by
    refine natDegree_comp_le.trans ?_
    have hL : L.natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans
        ((natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le))
    nlinarith
  have hs_Icc (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) : |s.eval u| ≤ 2 / 5 := by
    simp only [s, L, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    refine hr_Icc _ ⟨?_, ?_⟩ <;> nlinarith [hu.1, hu.2, show (0 : ℝ) ≤ N by positivity]
  set μ : ℝ := 2 / (N : ℝ)
  have hμ0 : 0 < μ := by positivity
  have hμ1 : μ ≤ 1 / 30 := by
    dsimp only [μ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (60 : ℝ) ≤ N := by exact_mod_cast (by omega : 60 ≤ N)
    linarith
  have hs_val : s.eval (1 + μ) = q.eval 0 - 1 := by
    simp only [s, L, r, eval_comp, eval_sub, eval_mul, eval_C, eval_one, eval_add, eval_X, μ]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN_pos.ne'
    have : (N : ℝ) / 2 * (1 - (1 + 2 / (N : ℝ))) + 1 = 0 := by field_simp; ring
    rw [this]
  have hs_lb : 2 / 3 ≤ |s.eval (1 + μ)| := by
    rw [hs_val]
    have : q.eval 0 - 1 ≤ -(2 / 3) := by linarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hcheb := abs_eval_le_mul_eval_T_of_one_le hs_deg hs_Icc (x := 1 + μ) (by linarith)
  have hT_ub := eval_T_one_add_le d hμ0.le
  -- Bound `μ + √(2 μ + μ^2) ≤ 2 √μ` and `d * (2 √μ) ≤ 2/5`? Check:
  -- `60 d^2 < m` and `N = m - 1`, `d ≥ 1` ⇒ `59 d^2 ≤ N`, so `d^2 * μ = 2 d^2 / N ≤ 2 / 59`!
  -- Wait: `μ + √(2 μ + μ^2) ≤ √(3 μ)`? Check at `μ ≤ 1/30`:
  -- `√(2 μ + μ^2) ≤ √(2.04 μ) ≤ 1.45 √μ`, `μ ≤ (1/√30) √μ ≤ 0.2 √μ`, sum `≤ 1.65 √μ`!
  -- So `d * (μ + √(2μ + μ^2)) ≤ 1.65 * √(2/59) < 0.31`, and `exp(0.31) < 1.37 < 5/3`!
  have harg_le : μ + Real.sqrt (2 * μ + μ ^ 2) ≤ 2 * Real.sqrt μ := by
    have h1 : Real.sqrt (2 * μ + μ ^ 2) ≤ (3 / 2 : ℝ) * Real.sqrt μ := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / 2 * Real.sqrt μ)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hμ0.le]
      nlinarith
    have h2 : μ ≤ (1 / 2 : ℝ) * Real.sqrt μ := by
      have hsq : μ ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt μ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμ0.le]; nlinarith
      nlinarith [Real.sqrt_nonneg μ]
    linarith
  have hd_sqrt : (d : ℝ) * (2 * Real.sqrt μ) ≤ 2 / 5 := by
    have hsq : ((d : ℝ) * (2 * Real.sqrt μ)) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hμ0.le]
      dsimp only [μ]
      have hNposR : (0 : ℝ) < N := by positivity
      rw [show (d : ℝ) ^ 2 * (2 ^ 2 * (2 / (N : ℝ))) = (8 * (d : ℝ) ^ 2) / (N : ℝ) by ring,
        div_le_iff₀ hNposR]
      have h59 : 59 * d ^ 2 ≤ N := by omega
      have h59R : 59 * (d : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast h59
      nlinarith
    nlinarith [Real.sqrt_nonneg μ]
  have hexp_ub : (1 + μ + Real.sqrt (2 * μ + μ ^ 2)) ^ d ≤ 8 / 5 := by
    have h1 : 1 + μ + Real.sqrt (2 * μ + μ ^ 2) ≤ Real.exp (2 * Real.sqrt μ) := by
      have := Real.add_one_le_exp (2 * Real.sqrt μ)
      linarith
    have h2 : (1 + μ + Real.sqrt (2 * μ + μ ^ 2)) ^ d ≤ Real.exp (2 / 5) := by
      calc (1 + μ + Real.sqrt (2 * μ + μ ^ 2)) ^ d
          ≤ (Real.exp (2 * Real.sqrt μ)) ^ d :=
            pow_le_pow_left₀ (by positivity) h1 d
        _ = Real.exp ((d : ℝ) * (2 * Real.sqrt μ)) := (Real.exp_nat_mul _ d).symm
        _ ≤ Real.exp (2 / 5) := Real.exp_le_exp.2 hd_sqrt
    have h3 : Real.exp (2 / 5) ≤ 8 / 5 := by
      have hneg : 1 - (1 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 5 : ℝ)); linarith
      have hhalf : Real.exp (1 / 5) ≤ (4 / 5 : ℝ)⁻¹ := by
        rw [← inv_inv (Real.exp (1 / 5)), ← Real.exp_neg]
        exact inv_anti₀ (by norm_num) (by linarith)
      calc Real.exp (2 / 5) = Real.exp (1 / 5) ^ 2 := by
            rw [sq, ← Real.exp_add]; norm_num
        _ ≤ ((4 / 5 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hhalf 2
        _ ≤ 8 / 5 := by norm_num
    exact h2.trans h3
  have hfinal : |s.eval (1 + μ)| ≤ 2 / 5 * (8 / 5) :=
    hcheb.trans (mul_le_mul_of_nonneg_left (hT_ub.trans hexp_ub) (by norm_num))
  linarith

/-! ### Observation A.5 and Corollary A.4: AND-amplification with one-sided duals -/

/-- Exact expectation identity for `L(f ∘ AND_t ∘ g)`: when `μ₁` is supported on `g⁻¹(1)`
(`E_{μ₁}[g] = 1`) and `E_{μ₀}[g] = p₀`, the block-averaged function equals the multilinear
extension of `f` evaluated at `y_i = 1` if `z_i = true` and `y_i = p₀^t` if `z_i = false`. -/
private theorem ampBlockAvgOp_comp_and_eq {n t m : ℕ} (f : BooleanFunction n)
    (g : BooleanFunction m) {μ₀ μ₁ : BitString m → ℝ}
    (h0 : ∑ x, μ₀ x = 1) (h1 : ∑ x, μ₁ x = 1) (z : BitString n) :
    ampBlockAvgOp μ₀ μ₁
      (fun x => bitVal ℝ (boolComp f (boolComp (threshold t t) g) x)) z =
      MvPolynomial.eval
        (fun i => (∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)) ^ t)
        (multilinearExt fun w => bitVal ℝ (f w)) := by
  classical
  set p : Fin n → ℝ := fun i => ∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)
  have hblock_true (i : Fin n) :
      ∑ ys : Fin t → BitString m,
        (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
          (if threshold t t (fun j => g (ys j)) = true then (1 : ℝ) else 0) = (p i) ^ t := by
    have hrew : ∀ ys : Fin t → BitString m,
        (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
          (if threshold t t (fun j => g (ys j)) = true then (1 : ℝ) else 0) =
        ∏ j : Fin t, (if z i then μ₁ (ys j) else μ₀ (ys j)) * bitVal ℝ (g (ys j)) := by
      intro ys
      rw [prod_mul_distrib]
      congr 1
      by_cases hall : ∀ j : Fin t, g (ys j) = true
      · have hth : threshold t t (fun j => g (ys j)) = true :=
          (threshold_self _).trans (decide_eq_true hall)
        simp only [hth, ↓reduceIte]
        exact (prod_eq_one fun j _ => by simp [hall j]).symm
      · have hth : threshold t t (fun j => g (ys j)) = false := by
          rw [threshold_self]; exact decide_eq_false hall
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        simp only [hth, Bool.false_eq_true, ↓reduceIte]
        exact (prod_eq_zero (mem_univ j) (by simp [Bool.eq_false_iff.2 hj])).symm
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (_j : Fin t) (y : BitString m) =>
      (if z i then μ₁ y else μ₀ y) * bitVal ℝ (g y))]
    simp [p]
  have hblock (i : Fin n) (b : Bool) :
      ∑ ys : Fin t → BitString m,
        (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
          (if threshold t t (fun j => g (ys j)) = b then (1 : ℝ) else 0) =
        if b then (p i) ^ t else 1 - (p i) ^ t := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have htot : ∑ ys : Fin t → BitString m,
          (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) = 1 := by
        rw [← Fintype.prod_sum (fun (_j : Fin t) (y : BitString m) => if z i then μ₁ y else μ₀ y)]
        exact prod_eq_one fun _ _ => by cases z i <;> simp [h0, h1]
      have hsplit : ∑ ys : Fin t → BitString m,
          (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
            (if threshold t t (fun j => g (ys j)) = false then (1 : ℝ) else 0) +
          ∑ ys : Fin t → BitString m,
            (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
              (if threshold t t (fun j => g (ys j)) = true then (1 : ℝ) else 0) = 1 := by
        rw [← sum_add_distrib]
        calc ∑ ys : Fin t → BitString m, _ =
              ∑ ys : Fin t → BitString m, ∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j) :=
              sum_congr rfl fun ys _ => by cases threshold t t (fun j => g (ys j)) <;> simp
          _ = 1 := htot
      linarith [hblock_true i]
    · simp only [↓reduceIte]; exact hblock_true i
  rw [eval_multilinearExt, ampBlockAvgOp_apply]
  have houter : ∑ xs : Fin n → Fin t → BitString m,
      (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
        bitVal ℝ (boolComp f (boolComp (threshold t t) g) (joinBlock fun i => joinBlock (xs i))) =
      ∑ u : BitString n, bitVal ℝ (f u) *
        ∑ xs : Fin n → Fin t → BitString m,
          (∏ i : Fin n, (∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
            (if threshold t t (fun j => g (xs i j)) = u i then (1 : ℝ) else 0)) := by
    have hswap : ∀ xs : Fin n → Fin t → BitString m,
        (∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
          bitVal ℝ (boolComp f (boolComp (threshold t t) g) (joinBlock fun i => joinBlock (xs i))) =
        ∑ u : BitString n, bitVal ℝ (f u) *
          (∏ i : Fin n, (∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
            (if threshold t t (fun j => g (xs i j)) = u i then (1 : ℝ) else 0)) := by
      intro xs
      set u₀ : BitString n := fun i => threshold t t (fun j => g (xs i j))
      rw [sum_eq_single u₀]
      · have hprod1 : ∏ i : Fin n, ((∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j)) *
            (if threshold t t (fun j => g (xs i j)) = u₀ i then (1 : ℝ) else 0)) =
            ∏ i : Fin n, ∏ j : Fin t, if z i then μ₁ (xs i j) else μ₀ (xs i j) :=
          prod_congr rfl fun i _ => by simp [u₀]
        rw [hprod1, mul_comm]
        congr 2
        simp [boolComp_apply, u₀]
      · intro u _ hu
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
        have hne : threshold t t (fun j => g (xs i j)) ≠ u i := fun h => hi h.symm
        have hzero : (if threshold t t (fun j => g (xs i j)) = u i then (1 : ℝ) else 0) = 0 := by
          simp [hne]
        rw [prod_eq_zero (mem_univ i) (by simp [hzero]), mul_zero]
      · simp
    simp_rw [hswap]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => by rw [mul_sum]
  rw [houter]
  refine sum_congr rfl fun u _ => congrArg (bitVal ℝ (f u) * ·) ?_
  rw [← Fintype.prod_sum (fun (i : Fin n) (ys : Fin t → BitString m) =>
    (∏ j : Fin t, if z i then μ₁ (ys j) else μ₀ (ys j)) *
      (if threshold t t (fun j => g (ys j)) = u i then (1 : ℝ) else 0))]
  exact prod_congr rfl fun i _ => hblock i (u i)

/-- Observation A.5 (`obs: and amplification`): There exists a universal constant `C > 0` such that
for all `n ≥ 1`, all `t ≥ Nat.clog 2 (n + 1) + 2`, all `f : {0,1}^n → {0,1}`, and all
`g : {0,1}^m → {0,1}`, `adeg_{1/3}(f) * odeg_{1/3}(g) ≤ C * adeg_{1/3}(f ∘ AND_t ∘ g)`. -/
theorem observation_A_5_and_amplification :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m t : ℕ}, 1 ≤ n → Nat.clog 2 (n + 1) + 2 ≤ t →
      ∀ (f : BooleanFunction n) (g : BooleanFunction m),
        approxDegree (1 / 3) f * oneSidedApproxDegree (1 / 3) g ≤
          C * approxDegree (1 / 3) (boolComp f (boolComp (threshold t t) g)) := by
  obtain ⟨c₁, hc₁, hred_g⟩ :=
    oneSidedApproxDegree_error_reduction (ε₁ := (5 / 12 : ℝ≥0)) (ε₂ := (1 / 3 : ℝ≥0))
      (by norm_num) (by norm_num)
  obtain ⟨c₂, _, hc₂, _, hred_h⟩ :=
    lemma_2_4_error_reduction (ε := (1 / 6 : ℝ≥0)) (by norm_num) (by norm_num)
  refine ⟨c₁ * c₂, by positivity, fun {n m t} hn ht f g => ?_⟩
  set d := oneSidedApproxDegree (5 / 12) g
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hd0' : oneSidedApproxDegree (5 / 12) g = 0 := hd0
    have hg0 : oneSidedApproxDegree (1 / 3) g = 0 :=
      Nat.le_zero.1 ((hred_g g).trans (by simp [hd0']))
    rw [hg0, mul_zero]; exact Nat.zero_le _
  have hlt_d : d - 1 < oneSidedApproxDegree (5 / 12) g := by omega
  obtain ⟨ψ, hnorm, hcorr, horth, hnonpos⟩ := (lemma_A_3_odeg_char (5 / 12) g).1 hlt_d
  have hbal : ∑ x, ψ x = 0 := by
    simpa using horth (fun _ => (1 : ℝ)) (const_mem_lowDegree _ 1)
  set μ₀ := dualNegDist ψ
  set μ₁ := dualPosDist ψ
  have h0_nn : ∀ x, 0 ≤ μ₀ x := dualNegDist_nonneg ψ
  have h1_nn : ∀ x, 0 ≤ μ₁ x := dualPosDist_nonneg ψ
  have h0_sum : ∑ x, μ₀ x = 1 := sum_dualNegDist hnorm hbal
  have h1_sum : ∑ x, μ₁ x = 1 := sum_dualPosDist hnorm hbal
  -- One-sidedness gives `E_{μ₁}[g] = 1` exactly and `E_{μ₀}[g] < 1/6`.
  have havg1 : ∑ x, μ₁ x * bitVal ℝ (g x) = 1 := by
    rw [← h1_sum]
    refine sum_congr rfl fun x _ => ?_
    cases hgx : g x
    · have hψ : ψ x ≤ 0 := hnonpos x hgx
      have hμ1 : μ₁ x = 0 := dualPosDist_eq_zero_of_nonpos hψ
      simp [hμ1]
    · simp
  have havg0 : ∑ x, μ₀ x * bitVal ℝ (g x) < 1 / 6 := by
    have hcorr' : (1 - (1 / 6 : ℝ)) / 2 < ∑ x, ψ x * bitVal ℝ (g x) := by
      have : ((5 / 12 : ℝ≥0) : ℝ) = (1 - (1 / 6 : ℝ)) / 2 := by norm_num
      linarith
    exact lemma_3_8_avg_mu_0 hnorm hbal hcorr'
  have hdiff_orth : ∀ q ∈ lowDegree ℝ (Fin m) (d - 1),
      ∑ x, μ₁ x * q x = ∑ x, μ₀ x * q x := by
    intro q hq
    have h0' : ∑ x, (μ₁ x - μ₀ x) * q x = 0 := by
      calc ∑ x, (μ₁ x - μ₀ x) * q x
          = ∑ x, (2 * ψ x) * q x := sum_congr rfl fun x _ => by rw [dualPosDist_sub_dualNegDist]
        _ = 2 * ∑ x, ψ x * q x := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [horth q hq, mul_zero]
    simp only [sub_mul, sum_sub_distrib] at h0'
    linarith
  set h := boolComp f (boolComp (threshold t t) g)
  obtain ⟨p_h, hp_mem, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := (1 / 6 : ℝ≥0)) (f := h)
  have hL_deg : ampBlockAvgOp μ₀ μ₁ p_h ∈ lowDegree ℝ (Fin n) (approxDegree (1 / 6) h / d) :=
    lemma_3_9_L_decreases_deg hdpos hdiff_orth hp_mem
  have hL_approx : ∀ z : BitString n,
      |ampBlockAvgOp μ₀ μ₁ p_h z - bitVal ℝ (f z)| ≤ ((1 / 3 : ℝ≥0) : ℝ) := by
    intro z
    have h1 := abs_ampBlockAvgOp_sub_le h0_nn h1_nn h0_sum h1_sum hp_approx z
    have h2 : |bitVal ℝ (f z) - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z| ≤ 1 / 6 := by
      rw [ampBlockAvgOp_comp_and_eq f g h0_sum h1_sum z]
      refine multilinearExt_isRobustApproxOnUnitCube hn (1 / 6) f z _ (fun i => ?_)
        (fun i => ?_)
      · set qi := ∑ x, (if z i then μ₁ x else μ₀ x) * bitVal ℝ (g x)
        have hqi0 : 0 ≤ qi := sum_nonneg fun x _ =>
          mul_nonneg (by cases z i <;> simp [h0_nn, h1_nn]) (by cases g x <;> norm_num)
        have hqi1 : qi ≤ 1 := by
          calc qi ≤ ∑ x, (if z i then μ₁ x else μ₀ x) := sum_le_sum fun x _ => by
                cases g x <;> cases z i <;> simp [h0_nn, h1_nn]
            _ = 1 := by cases z i <;> simp [h0_sum, h1_sum]
        exact ⟨pow_nonneg hqi0 t, pow_le_one₀ hqi0 hqi1⟩
      · cases hzi : z i
        · simp only [Bool.false_eq_true, ↓reduceIte, bitVal_false, sub_zero]
          set q0 := ∑ x, μ₀ x * bitVal ℝ (g x)
          have hq0_nn : 0 ≤ q0 := sum_nonneg fun x _ =>
            mul_nonneg (h0_nn x) (by cases g x <;> norm_num)
          rw [abs_of_nonneg (pow_nonneg hq0_nn t)]
          have hclog : (n + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 1) := by
            exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          calc q0 ^ t ≤ (1 / 6 : ℝ) ^ t := pow_le_pow_left₀ hq0_nn havg0.le t
            _ ≤ (1 / 6 : ℝ) ^ (Nat.clog 2 (n + 1) + 2) :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
            _ ≤ (1 / 2 : ℝ) ^ (Nat.clog 2 (n + 1)) * (1 / 6 : ℝ) ^ 2 := by
                rw [pow_add]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
            _ ≤ (1 / (n : ℝ)) * (1 / 6 : ℝ) := by
                have hinv : (1 / 2 : ℝ) ^ (Nat.clog 2 (n + 1)) ≤ 1 / (n : ℝ) := by
                  rw [_root_.one_div_pow, one_div, one_div]
                  exact inv_anti₀ hn_pos (by linarith)
                nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
            _ = (1 / 6 : ℝ) / (n : ℝ) := by ring
        · simp only [↓reduceIte, havg1, one_pow, bitVal_true, sub_self, abs_zero]
          positivity
    norm_num at h1 ⊢
    calc |ampBlockAvgOp μ₀ μ₁ p_h z - bitVal ℝ (f z)|
        = |(ampBlockAvgOp μ₀ μ₁ p_h z - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z) +
            (ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z - bitVal ℝ (f z))| := by ring_nf
      _ ≤ |ampBlockAvgOp μ₀ μ₁ p_h z - ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z| +
          |ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z - bitVal ℝ (f z)| := abs_add_le _ _
      _ ≤ 1 / 6 + 1 / 6 := by
          rw [abs_sub_comm (ampBlockAvgOp μ₀ μ₁ (fun x => bitVal ℝ (h x)) z)]
          linarith
      _ = 1 / 3 := by norm_num
  have hf_le : approxDegree (1 / 3) f ≤ approxDegree (1 / 6) h / d :=
    approxDegree_le_of_mem_lowDegree hL_deg hL_approx
  have hexact : approxDegree (1 / 3) f * d ≤ approxDegree (1 / 6) h :=
    (Nat.le_div_iff_mul_le hdpos).1 hf_le
  calc approxDegree (1 / 3) f * oneSidedApproxDegree (1 / 3) g
      ≤ approxDegree (1 / 3) f * (c₁ * d) := Nat.mul_le_mul_left _ (hred_g g)
    _ = c₁ * (approxDegree (1 / 3) f * d) := by ring
    _ ≤ c₁ * approxDegree (1 / 6) h := Nat.mul_le_mul_left _ hexact
    _ ≤ c₁ * (c₂ * approxDegree (1 / 3) h) := Nat.mul_le_mul_left _ (hred_h h).1
    _ = c₁ * c₂ * approxDegree (1 / 3) h := by ring

/-- Corollary A.4 (`cor: onesided amp`): For all `n ≥ 1`, `m ≥ 1`, `t ≥ Nat.clog 2 (n + 1) + 2`,
and `f : {0,1}^n → {0,1}`, `adeg(f ∘ AND_t ∘ OR_m) = Ω(adeg(f) · adeg(OR_m))`. -/
theorem corollary_A_4_onesided_amp :
    ∃ C : ℕ, 0 < C ∧ ∀ {n m t : ℕ}, 1 ≤ n → 1 ≤ m → Nat.clog 2 (n + 1) + 2 ≤ t →
      ∀ (f : BooleanFunction n),
        approxDegree (1 / 3) f * approxDegree (1 / 3) (threshold m 1) ≤
          C * approxDegree (1 / 3) (boolComp f (boolComp (threshold t t) (threshold m 1))) := by
  obtain ⟨C₀, hC₀, hobs⟩ := observation_A_5_and_amplification
  refine ⟨12 * C₀, by positivity, fun {n m t} hn hm ht f => ?_⟩
  have hodeg_sq := card_le_mul_oneSidedApproxDegree_or_sq hm
  have hodeg_pos : 1 ≤ oneSidedApproxDegree (1 / 3) (threshold m 1) := by
    by_contra h0
    push Not at h0
    rw [Nat.lt_one_iff.1 h0] at hodeg_sq
    omega
  have hadeg_le : approxDegree (1 / 3) (threshold m 1) ≤
      12 * oneSidedApproxDegree (1 / 3) (threshold m 1) := by
    have hsqrt := approxDegree_threshold_one_right_le_sqrt (n := m)
    have hsq : Nat.sqrt (2 * m) ≤ 11 * oneSidedApproxDegree (1 / 3) (threshold m 1) := by
      by_contra hlt
      push Not at hlt
      have h1 : (11 * oneSidedApproxDegree (1 / 3) (threshold m 1) + 1) *
          (11 * oneSidedApproxDegree (1 / 3) (threshold m 1) + 1) ≤ 2 * m := Nat.le_sqrt.1 hlt
      nlinarith
    omega
  calc approxDegree (1 / 3) f * approxDegree (1 / 3) (threshold m 1)
      ≤ approxDegree (1 / 3) f * (12 * oneSidedApproxDegree (1 / 3) (threshold m 1)) :=
        Nat.mul_le_mul_left _ hadeg_le
    _ = 12 * (approxDegree (1 / 3) f * oneSidedApproxDegree (1 / 3) (threshold m 1)) := by ring
    _ ≤ 12 * (C₀ * approxDegree (1 / 3) (boolComp f (boolComp (threshold t t) (threshold m 1)))) :=
        Nat.mul_le_mul_left _ (hobs hn ht f (threshold m 1))
    _ = 12 * C₀ * approxDegree (1 / 3) (boolComp f (boolComp (threshold t t) (threshold m 1))) := by
        ring

end Papers.arxiv_2407_08385
