module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.EntropyBase
public import Papers.arxiv_2403_09033.EntropySplitAux
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Entropy Estimation Upper Bound (`lemma6_entropy_upper`)

This module proves the entropy upper bound of Lemma 6 (`main.tex:605-610`) from Trinh and Yu
(`arXiv:2403.09033`), combining `medianPluginEntropy` (Regime A, `ε_eff < k ^ (-1/4)`) and
`entropySplitNat` (Regime B, `k ^ (-1/4) ≤ ε_eff`).

## Main results

- `lemma6_entropy_upper`: For `k ≥ 2 ^ 400`, `α = 1 / 8`, `γ = 2 ^ 31`, and every `ε ∈ (0, 1)`,
  using `N = ⌈(γ / ε²) * (k / log k)⌉` samples, `entropyEstimator k N` estimates `shannonEntropy P`
  to within additive error `< ε` with failure probability at most `exp (-k ^ α)`.
-/

open scoped BigOperators
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

private lemma sum_iid_halves_eq_paired {α : Type*} [Fintype α]
    (P : PMF α) (M N : ℕ) (h2M : 2 * M ≤ N)
    (G : (Fin M → α) → (Fin M → α) → ℝ) :
    ∑ x : Fin N → α, (iid P N x).toReal *
        G (fun i => x ⟨i.1, by omega⟩) (fun i => x ⟨M + i.1, by omega⟩) =
      ∑ x₁ : Fin M → α, ∑ x₂ : Fin M → α, (iid P M x₁).toReal * (iid P M x₂).toReal * G x₁ x₂ := by
  let e1 : Fin M ⊕ Fin M ≃ Fin (2 * M) :=
    finSumFinEquiv.trans (finCongr (by omega : M + M = 2 * M))
  let e : (Fin M ⊕ Fin M) ⊕ Fin (N - 2 * M) ≃ Fin N :=
    (e1.sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (by omega : 2 * M + (N - 2 * M) = N)))
  let φ₁ : (Fin N → α) → (Fin M → α) := fun x i => x ⟨i.1, by omega⟩
  let φ₂ : (Fin N → α) → (Fin M → α) := fun x i => x ⟨M + i.1, by omega⟩
  let eqv : ((Fin M → α) × (Fin M → α) × (Fin (N - 2 * M) → α)) ≃ (Fin N → α) :=
    { toFun := fun p i =>
        match e.symm i with
        | Sum.inl (Sum.inl j) => p.1 j
        | Sum.inl (Sum.inr j) => p.2.1 j
        | Sum.inr j => p.2.2 j
      invFun := fun x => (φ₁ x, φ₂ x, fun r => x (e (Sum.inr r)))
      left_inv := fun ⟨x₁, x₂, y⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext j; simp only [φ₁]
          have hidx : e.symm ⟨j.1, by omega⟩ = Sum.inl (Sum.inl j) := by
            apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
            simp [e, e1]
          rw [hidx]
        · ext j; simp only [φ₂]
          have hidx : e.symm ⟨M + j.1, by omega⟩ = Sum.inl (Sum.inr j) := by
            apply e.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
            simp [e, e1, Nat.add_comm]
          rw [hidx]
        · ext r; simp
      right_inv := fun x => by
        ext i; dsimp only
        cases h : e.symm i with
        | inl ab =>
          cases ab with
          | inl j =>
            simp only [φ₁]; congr 1
            rw [← e.apply_symm_apply i, h]; apply Fin.ext; simp [e, e1]
          | inr j =>
            simp only [φ₂]; congr 1
            rw [← e.apply_symm_apply i, h]; apply Fin.ext; simp [e, e1, Nat.add_comm]
        | inr r => rw [← e.apply_symm_apply i, h] }
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  have hφ : ∀ y : Fin (N - 2 * M) → α,
      φ₁ (eqv (x₁, x₂, y)) = x₁ ∧ φ₂ (eqv (x₁, x₂, y)) = x₂ := fun y => by
    have hl := eqv.left_inv (x₁, x₂, y)
    exact ⟨by simpa [eqv] using congrArg Prod.fst hl,
      by simpa [eqv] using congrArg (fun p => p.2.1) hl⟩
  have hwt : ∀ y : Fin (N - 2 * M) → α,
      (iid P N (eqv (x₁, x₂, y))).toReal =
        (iid P M x₁).toReal * (iid P M x₂).toReal * (iid P (N - 2 * M) y).toReal := fun y => by
    rw [iid_apply, iid_apply, iid_apply, iid_apply, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
    congr 1
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fintype.prod_sum_type]
    congr 1
    · congr 1
      · exact Finset.prod_congr rfl fun j _ => by simp only [eqv, Equiv.coe_fn_mk,
        Equiv.symm_apply_apply]
      · exact Finset.prod_congr rfl fun j _ => by simp only [eqv, Equiv.coe_fn_mk,
        Equiv.symm_apply_apply]
    · exact Finset.prod_congr rfl fun r _ => by simp only [eqv, Equiv.coe_fn_mk,
      Equiv.symm_apply_apply]
  have hterm : ∀ y : Fin (N - 2 * M) → α,
      (iid P N (eqv (x₁, x₂, y))).toReal * G (φ₁ (eqv (x₁, x₂, y))) (φ₂ (eqv (x₁, x₂, y))) =
        (iid P (N - 2 * M) y).toReal * ((iid P M x₁).toReal * (iid P M x₂).toReal * G x₁ x₂) :=
    fun y => by rw [(hφ y).1, (hφ y).2, hwt y]; ring
  change ∑ y : Fin (N - 2 * M) →
    α, (iid P N (eqv (x₁, x₂, y))).toReal * G (φ₁ (eqv (x₁, x₂, y))) (φ₂ (eqv (x₁, x₂, y))) = _
  simp_rw [hterm, ← Finset.sum_mul, sum_toReal (iid P (N - 2 * M)), one_mul]

private lemma entropy_regimeB_exp_ge {k M : ℕ} {ε b : ℝ}
    (hk : 2 ^ 400 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hε_ge : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε)
    (hlog_ge : 200 ≤ Real.log (k : ℝ))
    (hM_lo : (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (M : ℝ))
    (hM_hi : (M : ℝ) ≤ (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
    (hb0 : 0 < b) (hb_le : b ≤ (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) :
    (k : ℝ) ^ (1 / 8 : ℝ) + 1 ≤
      2 * (ε / 4) ^ 2 /
        ((M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 +
          (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < M := by
    have : 0 < (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
      positivity
    linarith
  have hden_pos : 0 < (M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 +
      (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2 := by positivity
  have hk25_sq : ((k : ℝ) ^ (1 / 25 : ℝ)) ^ 2 = (k : ℝ) ^ (2 / 25 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
  have ht1 : (M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 ≤
      (6464 : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) := by
    have heq : (M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 =
        (6464 : ℝ) ^ 2 * (k : ℝ) ^ (2 / 25 : ℝ) / (M : ℝ) := by
      rw [← hk25_sq]; field_simp [hM_pos.ne']
    rw [heq, div_le_div_iff₀ hM_pos hk_pos]
    have hinv : (k : ℝ) / Real.log (k : ℝ) ≤ (M : ℝ) := by
      have hconst : (1 : ℝ) ≤ (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) := by
        rw [show (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) =
          (2 : ℝ) ^ (31 : ℕ) / (3 * ε ^ 2) by ring, one_le_div (by positivity)]
        have : ε ^ 2 < 1 := by nlinarith
        have : (3 : ℝ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
        nlinarith
      have := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (k : ℝ) / Real.log (k : ℝ))
      linarith
    have hlog3 : Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 3 := by nlinarith
    have h1 : (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 3 * (M : ℝ) := by
      have hkm : (k : ℝ) ≤ Real.log (k : ℝ) * (M : ℝ) := by
        have := (div_le_iff₀ hlog_pos).mp hinv; linarith
      nlinarith
    calc (6464 : ℝ) ^ 2 * (k : ℝ) ^ (2 / 25 : ℝ) * (k : ℝ)
        ≤ (6464 : ℝ) ^ 2 * (k : ℝ) ^ (2 / 25 : ℝ) * ((Real.log (k : ℝ)) ^ 3 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (6464 : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) * (M : ℝ) := by ring
  have ht2 : (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2 ≤
      (1618 : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) := by
    have hMb2 : (M : ℝ) * b ^ 2 ≤ (Real.log (k : ℝ)) ^ 3 / (k : ℝ) := by
      have hb2 : b ^ 2 ≤ ((1 / ((2 : ℝ) ^ (21 : ℕ))) * ε * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hb0.le hb_le 2
      have hmul := mul_le_mul hM_hi hb2 (sq_nonneg b) (by positivity)
      have hsimp : (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) *
            ((1 / ((2 : ℝ) ^ (21 : ℕ))) * ε * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) ^ 2 =
          (1 / ((2 : ℝ) ^ (11 : ℕ))) * ((Real.log (k : ℝ)) ^ 3 / (k : ℝ)) := by
        field_simp [hε0.ne', hlog_pos.ne', hk_pos.ne']
      rw [hsimp] at hmul
      have hle1 : (1 / ((2 : ℝ) ^ (11 : ℕ))) ≤ 1 := by norm_num
      have hpos : 0 ≤ (Real.log (k : ℝ)) ^ 3 / (k : ℝ) := by positivity
      nlinarith
    calc (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2
        = (1618 : ℝ) ^ 2 * ((k : ℝ) ^ (1 / 25 : ℝ)) ^ 2 * ((M : ℝ) * b ^ 2) := by ring
      _ = (1618 : ℝ) ^ 2 * (k : ℝ) ^ (2 / 25 : ℝ) * ((M : ℝ) * b ^ 2) := by rw [hk25_sq]
      _ ≤ (1618 : ℝ) ^ 2 * (k : ℝ) ^ (2 / 25 : ℝ) * ((Real.log (k : ℝ)) ^ 3 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hMb2 (by positivity)
      _ = (1618 : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) := by ring
  have hden_le : (M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 +
      (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2 ≤
      (5 * 10 ^ 7 : ℝ) * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) := by
    have hconst : (6464 : ℝ) ^ 2 + (1618 : ℝ) ^ 2 ≤ 5 * 10 ^ 7 := by norm_num
    have hpos : 0 ≤ (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) := by positivity
    have hsum : (6464 : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) +
        (1618 : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) =
        ((6464 : ℝ) ^ 2 + (1618 : ℝ) ^ 2) *
          ((Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_right hconst hpos
    have h5 : (5 * 10 ^ 7 : ℝ) * ((Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ)) =
        (5 * 10 ^ 7 : ℝ) * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ) := by ring
    linarith
  have hε2 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε ^ 2 := by
    calc (k : ℝ) ^ (-(1 / 2 : ℝ)) = ((k : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε_ge 2
  have hlog3 : (Real.log (k : ℝ)) ^ 3 ≤ 15625 * (k : ℝ) ^ (3 / 25 : ℝ) := by
    have hrp : ((k : ℝ) ^ (1 / 25 : ℝ)) ^ (3 : ℕ) = (k : ℝ) ^ (3 / 25 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have h3 := pow_le_pow_left₀ hlog_pos.le (log_le_mul_rpow_ent hk_ge1 (a := 25) (by norm_num)) 3
    rw [mul_pow, hrp] at h3; linarith
  have hk18_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
  have hk740 : (16 * 5 * 10 ^ 7 * 15625 : ℝ) ≤ (k : ℝ) ^ (7 / 40 : ℝ) := by
    have h1 : (16 * 5 * 10 ^ 7 * 15625 : ℝ) ≤ (2 : ℝ) ^ (45 : ℕ) := by norm_num
    have h2 : (2 : ℝ) ^ (45 : ℕ) ≤ (2 : ℝ) ^ (70 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans (h2.trans
      (rpow_ge_of_pow_two_le_ent (m := 400) (n := 70) hk (by norm_num) (by norm_num)))
  have hpow_eq : (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) *
      (k : ℝ) ^ (7 / 40 : ℝ) = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) := by
    calc (k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) *
          (k : ℝ) ^ (7 / 40 : ℝ)
        = (k : ℝ) ^ (1 / 8 + 3 / 25 + 2 / 25 + 7 / 40 : ℝ) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
      _ = (k : ℝ) ^ (-(1 / 2) + 1 : ℝ) := by norm_num
      _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) := by rw [Real.rpow_add hk_pos, Real.rpow_one]
  rw [le_div_iff₀ hden_pos]
  calc ((k : ℝ) ^ (1 / 8 : ℝ) + 1) * _
      ≤ (2 * (k : ℝ) ^ (1 / 8 : ℝ)) *
          ((5 * 10 ^ 7 : ℝ) * (Real.log (k : ℝ)) ^ 3 * (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ)) :=
        mul_le_mul (by linarith) hden_le hden_pos.le (by positivity)
    _ ≤ (2 * (k : ℝ) ^ (1 / 8 : ℝ)) *
          ((5 * 10 ^ 7 : ℝ) * (15625 * (k : ℝ) ^ (3 / 25 : ℝ)) *
            (k : ℝ) ^ (2 / 25 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog3 (by positivity))
            (by positivity)) hk_pos.le) (by positivity)
    _ = (16 * 5 * 10 ^ 7 * 15625) *
          ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ)) /
          (8 * (k : ℝ)) := by ring
    _ ≤ (k : ℝ) ^ (7 / 40 : ℝ) *
          ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ)) /
          (8 * (k : ℝ)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk740 (by positivity))
          (by positivity)
    _ = ((k : ℝ) ^ (1 / 8 : ℝ) * (k : ℝ) ^ (3 / 25 : ℝ) * (k : ℝ) ^ (2 / 25 : ℝ) *
          (k : ℝ) ^ (7 / 40 : ℝ)) / (8 * (k : ℝ)) := by ring
    _ = ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ)) / (8 * (k : ℝ)) := by rw [hpow_eq]
    _ = (k : ℝ) ^ (-(1 / 2 : ℝ)) / 8 := by field_simp [hk_pos.ne']
    _ ≤ 2 * (ε / 4) ^ 2 := by linarith

private lemma natEntropy_eq_sum_ent {α : Type*} [Fintype α] (P : PMF α) :
    natEntropy P = ∑ a : α, Real.negMulLog (P a).toReal := by
  have h1 := shannonEntropy_eq_natEntropy_div_log_two P
  have h2 : shannonEntropy P = (∑ a : α, Real.negMulLog (P a).toReal) / Real.log 2 :=
    Cslib.Probability.PMF.entropy_eq_sum P
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [h1] at h2
  calc natEntropy P = natEntropy P / Real.log 2 * Real.log 2 := by field_simp [hlog2]
    _ = (∑ a : α, Real.negMulLog (P a).toReal) / Real.log 2 * Real.log 2 := by rw [h2]
    _ = ∑ a : α, Real.negMulLog (P a).toReal := by field_simp [hlog2]

private lemma lemma6_entropy_regimeB {k N : ℕ} {ε : ℝ}
    (hk : 2 ^ 400 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlog_ge : 200 ≤ Real.log (k : ℝ))
    (hN_lo : (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (N : ℝ))
    (hbase_ge1 : 10 ≤ (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
    (hN_hi : (N : ℝ) ≤ 2 * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
    (hεeff_le : Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ))) ≤ ε)
    (hεeff_ge : ε / 2 ≤ Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ))))
    (hregA : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤
      Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)))) :
    IsEntropyEstimator (entropyEstimator k N) ε (Real.exp (-(k : ℝ) ^ (1 / 8 : ℝ))) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith only [hlog_ge]
  let ε_eff : ℝ := Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)))
  have hεeff_pos : 0 < ε_eff := lt_of_lt_of_le (by positivity) hεeff_ge
  have hε_ge : (k : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε := hregA.trans hεeff_le
  let M : ℕ := N / 2
  let L : ℕ := Nat.floor (Real.log (k : ℝ) / 100)
  let b : ℝ := (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε_eff * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)
  have hfun_eq : ∀ x : Fin N → Fin k, entropyEstimator k N x =
      entropySplitNat L b (fun i : Fin M => x ⟨i.1, by omega⟩)
        (fun i : Fin M => x ⟨M + i.1, by omega⟩) / Real.log 2 := fun x =>
    entropyEstimator_eq_split (not_lt.mpr hregA) x
  have hL_ge : 2 ≤ L := by
    have : (2 : ℝ) ≤ Real.log (k : ℝ) / 100 := by linarith only [hlog_ge]
    exact Nat.le_floor this
  have hL_le : (L : ℝ) ≤ Real.log (k : ℝ) / 100 := Nat.floor_le (by positivity)
  have hL_lo : Real.log (k : ℝ) / 200 ≤ (L : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (Real.log (k : ℝ) / 100)
    linarith only [h1, hlog_ge]
  have hM_lo : (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤
      (M : ℝ) := by
    have h2M : (N : ℝ) - 1 ≤ 2 * (M : ℝ) := by
      have : N ≤ 2 * M + 1 := by dsimp only [M]; omega
      have : (N : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast this
      linarith only [this]
    linarith only [h2M, hN_lo, hbase_ge1]
  have hM_hi : (M : ℝ) ≤ (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have h2M : 2 * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp only [M]; omega : 2 * M ≤ N)
    linarith only [h2M, hN_hi]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hpos : 0 < (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ))
      := by
      positivity
    linarith only [hM_lo, hpos]
  have hlog2_le_k : (Real.log (k : ℝ)) ^ 2 ≤ (k : ℝ) := by
    have h16 := log_le_mul_rpow_ent hk_ge1 (a := 16) (by norm_num)
    have hrp : ((k : ℝ) ^ (1 / 16 : ℝ)) ^ (2 : ℕ) = (k : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
    have hsq := pow_le_pow_left₀ hlog_pos.le h16 2
    rw [mul_pow, hrp] at hsq
    have h78 : (256 : ℝ) ≤ (k : ℝ) ^ (7 / 8 : ℝ) :=
      ((by norm_num : (256 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ)).trans
        (pow_le_pow_right₀ (by norm_num) (by decide : 8 ≤ 350))).trans
        (rpow_ge_of_pow_two_le_ent (m := 400) (n := 350) hk (by norm_num) (by norm_num))
    have hprod : (k : ℝ) ^ (7 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (Real.log (k : ℝ)) ^ 2 ≤ 256 * (k : ℝ) ^ (1 / 8 : ℝ) := by linarith only [hsq]
      _ ≤ (k : ℝ) ^ (7 / 8 : ℝ) * (k : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right h78 (by positivity)
      _ = (k : ℝ) := hprod
  have h2LM : 2 * L ≤ M := by
    have h1 : 2 * (L : ℝ) ≤ (M : ℝ) := by
      have hM_ge_k : (k : ℝ) / Real.log (k : ℝ) ≤ (M : ℝ) := by
        have hconst : (1 : ℝ) ≤ (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) := by
          rw [show (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) =
            (2 : ℝ) ^ (31 : ℕ) / (3 * ε ^ 2) by ring, one_le_div (by positivity)]
          have hε2 : ε ^ 2 < 1 := by nlinarith only [hε0, hε1]
          have h3 : (3 : ℝ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
          nlinarith only [hε2, h3]
        have := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ (k : ℝ) / Real.log (k : ℝ))
        linarith only [this, hM_lo]
      have h100 : Real.log (k : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) :=
        (le_div_iff₀ hlog_pos).mpr (by nlinarith only [hlog2_le_k])
      linarith only [hL_le, h100, hM_ge_k]
    exact_mod_cast h1
  have hb0 : 0 < b := by positivity
  have hb_le_ε : b ≤ (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) := by
    dsimp only [b]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεeff_le (by positivity))
        (sq_nonneg _)) hk_pos.le
  have hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b := by
    dsimp only [b]
    rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk_pos]
    have h1 : (2 : ℝ) ^ (21 : ℕ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) :=
      (pow_le_pow_right₀ (by norm_num) (by decide : 21 ≤ 300)).trans
        (rpow_ge_of_pow_two_le_ent (m := 400) (n := 300) hk (by norm_num) (by norm_num))
    have hlog2 : (1 : ℝ) ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith only [hlog_ge]
    have hεk : (2 : ℝ) ^ (21 : ℕ) ≤ ε_eff * (k : ℝ) := by
      have hp : (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (3 / 4 : ℝ) := by
        calc (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ)
            = (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (k : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      calc (2 : ℝ) ^ (21 : ℕ) ≤ (k : ℝ) ^ (3 / 4 : ℝ) := h1
        _ = (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) := hp.symm
        _ ≤ ε_eff * (k : ℝ) := mul_le_mul_of_nonneg_right hregA hk_pos.le
    have hge1 : 1 ≤ (1 / ((2 : ℝ) ^ (21 : ℕ))) * (ε_eff * (k : ℝ)) := by
      rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hεk
    calc 1 * (k : ℝ) ≤ ((1 / ((2 : ℝ) ^ (21 : ℕ))) * (ε_eff * (k : ℝ))) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hge1 hk_pos.le
      _ ≤ ((1 / ((2 : ℝ) ^ (21 : ℕ))) * (ε_eff * (k : ℝ))) * ((Real.log (k : ℝ)) ^ 2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hk_pos.le hlog2) (by positivity)
      _ = (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε_eff * (Real.log (k : ℝ)) ^ 2 * (k : ℝ) ^ 2 := by ring
  have hb_hi : b ≤ 1 / 16 := by
    refine hb_le_ε.trans ?_
    rw [div_le_iff₀ hk_pos]
    have h16 : (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε ≤ 1 / 16 := by
      have hc : (1 / ((2 : ℝ) ^ (21 : ℕ))) ≤ (1 / 16 : ℝ) := by norm_num
      nlinarith only [hc, hε0, hε1]
    exact mul_le_mul h16 hlog2_le_k (sq_nonneg _) (by norm_num)
  have hMb_ge_eps : 160 * (Real.log (k : ℝ) / ε) ≤ (M : ℝ) * b := by
    have hb_ge : (1 / ((2 : ℝ) ^ (21 : ℕ))) * (ε / 2) * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) ≤ b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hεeff_ge (by positivity)) (sq_nonneg _)) hk_pos.le
    have hmul := mul_le_mul hM_lo hb_ge (by positivity) hM_pos.le
    have hsimp : (1 / 3 : ℝ) * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) *
          ((1 / ((2 : ℝ) ^ (21 : ℕ))) * (ε / 2) * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)) =
        (512 / 3 : ℝ) * (Real.log (k : ℝ) / ε) := by
      field_simp [hε0.ne', hlog_pos.ne', hk_pos.ne']; norm_num
    rw [hsimp] at hmul
    have hpos : 0 ≤ Real.log (k : ℝ) / ε := by positivity
    linarith only [hmul, hpos]
  have hMb_ge : 160 * Real.log (k : ℝ) ≤ (M : ℝ) * b := by
    have hdiv : Real.log (k : ℝ) ≤ Real.log (k : ℝ) / ε :=
      (le_div_iff₀ hε0).mpr (by nlinarith only [hε1, hlog_pos])
    linarith only [hMb_ge_eps, hdiv]
  have hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    have hM_le_k2 : (M : ℝ) ≤ (k : ℝ) ^ 2 := by
      refine hM_hi.trans ?_
      have hinv_eps : 1 / ε ^ 2 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_le_iff₀ (sq_pos_of_pos hε0)]
        have hε2 : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε ^ 2 := by
          calc (k : ℝ) ^ (-(1 / 2 : ℝ)) = ((k : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 : ℕ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
            _ ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) hε_ge 2
        have h1 : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
          rw [← Real.rpow_add hk_pos]; norm_num
        have h2 := mul_le_mul_of_nonneg_left hε2 (by positivity : 0 ≤ (k : ℝ) ^ (1 / 2 : ℝ))
        linarith only [h1, h2]
      have h231 : (2 : ℝ) ^ (31 : ℕ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
        (pow_le_pow_right₀ (by norm_num) (by decide : 31 ≤ 200)).trans
          (rpow_ge_of_pow_two_le_ent (m := 400) (n := 200) hk (by norm_num) (by norm_num))
      have hdiv : (k : ℝ) / Real.log (k : ℝ) ≤ (k : ℝ) :=
        div_le_self hk_pos.le (by linarith only [hlog_ge])
      have hprod : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ))
          = (2 : ℝ) ^ (31 : ℕ) * (1 / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by ring
        _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) :=
            mul_le_mul (mul_le_mul h231 hinv_eps (by positivity) (by positivity)) hdiv
              (by positivity) (by positivity)
        _ = (k : ℝ) ^ 2 := by rw [hprod]; ring
    calc Real.log (M : ℝ) ≤ Real.log ((k : ℝ) ^ 2) := Real.log_le_log hM_pos hM_le_k2
      _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; push_cast; ring
  obtain ⟨hbd₁, hbd₂⟩ :=
    entropySplitNat_bounded_diffs hk hL_ge hL_le h2LM (by linarith only [hMb_ge, hlog_pos]) hb_lo
      hb_hi hlogM_le
  rw [isEntropyEstimator_iff]
  intro P
  rw [← sum_iid_indicator_eq_toOuterMeasure_ent]
  have hrew_pair :
      ∑ x : Fin N → Fin k, (iid P N x).toReal *
          (if ε ≤ |entropyEstimator k N x - shannonEntropy P| then (1 : ℝ) else 0) =
      ∑ x₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid P M x₂).toReal *
          (if ε ≤ |entropySplitNat L b x₁ x₂ / Real.log 2 - shannonEntropy P|
            then (1 : ℝ) else 0) := by
    simp_rw [hfun_eq]
    exact sum_iid_halves_eq_paired P M N (by dsimp only [M]; omega)
      (fun x₁ x₂ => if ε ≤ |entropySplitNat L b x₁ x₂ / Real.log 2 - shannonEntropy P|
        then (1 : ℝ) else 0)
  rw [hrew_pair]
  let μ : ℝ := ∑ x₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k,
    (iid P M x₁).toReal * (iid P M x₂).toReal * entropySplitNat L b x₁ x₂
  have hbias : |μ - natEntropy P| ≤ ε / 4 := by
    have hμ_eq : μ = ∑ a : Fin k, ∑ r₁ ∈ Finset.range (M + 1), ∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₁ (P a).toReal * binomialProb M r₂ (P a).toReal *
          entropySplitSym M L b r₁ r₂ := by
      dsimp only [μ]
      simp_rw [entropySplitNat_eq]
      have h1 : ∀ x₁ : Fin M → Fin k,
          ∑ x₂ : Fin M → Fin k, (iid P M x₁).toReal * (iid P M x₂).toReal *
              (∑ a : Fin k, entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a)) =
          ∑ a : Fin k, (iid P M x₁).toReal *
            ∑ x₂ : Fin M → Fin k, (iid P M x₂).toReal *
              entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a) := fun x₁ => by
        have hpt : ∀ x₂, (iid P M x₁).toReal * (iid P M x₂).toReal *
              (∑ a : Fin k, entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a)) =
            ∑ a : Fin k, (iid P M x₁).toReal * ((iid P M x₂).toReal *
              entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a)) := fun x₂ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hpt]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h2 : ∀ x₁ : Fin M → Fin k,
          ∑ x₂ : Fin M → Fin k, (iid P M x₂).toReal *
            entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a) =
          ∑ r₂ ∈ Finset.range (M + 1), binomialProb M r₂ (P a).toReal *
            entropySplitSym M L b (occurrenceCount x₁ a) r₂ := fun x₁ =>
        sum_iid_mul_fn_occurrenceCount P a M
          (fun r₂ => entropySplitSym M L b (occurrenceCount x₁ a) r₂)
      simp_rw [h2]
      rw [sum_iid_mul_fn_occurrenceCount P a M (fun r₁ =>
        ∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ (P a).toReal * entropySplitSym M L b r₁ r₂)]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r₂ _ => by ring
    rw [hμ_eq, natEntropy_eq_sum_ent, ← Finset.sum_sub_distrib]
    have hterm : ∀ a : Fin k,
        |(∑ r₁ ∈ Finset.range (M + 1), ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₁ (P a).toReal * binomialProb M r₂ (P a).toReal *
              entropySplitSym M L b r₁ r₂) -
          Real.negMulLog (P a).toReal| ≤
        b / (L : ℝ) ^ 2 + 3 * (k : ℝ) ^ (-10 : ℤ) + 32 * (P a).toReal / ((M : ℝ) * b) := fun a =>
      abs_entropySplitSym_bias_le hk hL_ge hL_le h2LM hMb_ge hb_lo hb_hi hlogM_le
        ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by simpa using PMF.coe_le_one P a))
    have hsum_le : |∑ a : Fin k, ((∑ r₁ ∈ Finset.range (M + 1), ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₁ (P a).toReal * binomialProb M r₂ (P a).toReal *
              entropySplitSym M L b r₁ r₂) - Real.negMulLog (P a).toReal)| ≤
        (k : ℝ) * (b / (L : ℝ) ^ 2) + 3 * (k : ℝ) * (k : ℝ) ^ (-10 : ℤ) +
          32 / ((M : ℝ) * b) := by
      calc |∑ a : Fin k, ((∑ r₁ ∈ Finset.range (M + 1), ∑ r₂ ∈ Finset.range (M + 1),
              binomialProb M r₁ (P a).toReal * binomialProb M r₂ (P a).toReal *
                entropySplitSym M L b r₁ r₂) - Real.negMulLog (P a).toReal)|
          ≤ ∑ a : Fin k, (b / (L : ℝ) ^ 2 + 3 * (k : ℝ) ^ (-10 : ℤ) +
              32 * (P a).toReal / ((M : ℝ) * b)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hterm a)
        _ = (k : ℝ) * (b / (L : ℝ) ^ 2) + 3 * (k : ℝ) * (k : ℝ) ^ (-10 : ℤ) +
              32 / ((M : ℝ) * b) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
            have hPsum : ∑ a : Fin k, 32 * (P a).toReal / ((M : ℝ) * b) = 32 / ((M : ℝ) * b) := by
              simp_rw [← Finset.sum_div, ← Finset.mul_sum, sum_toReal P, mul_one]
            rw [hPsum]; ring
    have hp1 : (k : ℝ) * (b / (L : ℝ) ^ 2) ≤ ε / 16 := by
      have hL2 : (Real.log (k : ℝ)) ^ 2 / 40000 ≤ (L : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hL_lo 2
        linarith only [this,
          show (Real.log (k : ℝ) / 200) ^ 2 = (Real.log (k : ℝ)) ^ 2 / 40000 by ring]
      have hkb : (k : ℝ) * b ≤ (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε * (Real.log (k : ℝ)) ^ 2 :=
        (mul_le_mul_of_nonneg_left hb_le_ε hk_pos.le).trans_eq (mul_div_cancel₀ _ hk_pos.ne')
      rw [show (k : ℝ) * (b / (L : ℝ) ^ 2) = (k : ℝ) * b / (L : ℝ) ^ 2 by ring,
        div_le_iff₀ (by positivity)]
      have hconst : (1 / ((2 : ℝ) ^ (21 : ℕ))) ≤ (1 / 16 : ℝ) / 40000 := by norm_num
      calc (k : ℝ) * b ≤ (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε * (Real.log (k : ℝ)) ^ 2 := hkb
        _ ≤ ((1 / 16 : ℝ) / 40000) * ε * (Real.log (k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hε0.le) (sq_nonneg _)
        _ = (ε / 16) * ((Real.log (k : ℝ)) ^ 2 / 40000) := by ring
        _ ≤ (ε / 16) * (L : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hL2 (by positivity)
    have hp2 : 3 * (k : ℝ) * (k : ℝ) ^ (-10 : ℤ) ≤ ε / 16 := by
      have heq : 3 * (k : ℝ) * (k : ℝ) ^ (-10 : ℤ) = 3 * (k : ℝ) ^ (-9 : ℝ) := by
        calc 3 * (k : ℝ) * (k : ℝ) ^ (-10 : ℤ)
            = 3 * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-10 : ℝ)) := by
              rw [Real.rpow_one, ← Real.rpow_intCast]; norm_num; ring
          _ = 3 * (k : ℝ) ^ (-9 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
      rw [heq]
      have h48 : (48 : ℝ) ≤ (k : ℝ) ^ (35 / 4 : ℝ) := by
        have h1 : (48 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
        have h2 : (2 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (3500 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (by decide)
        exact h1.trans (h2.trans
          (rpow_ge_of_pow_two_le_ent (m := 400) (n := 3500) hk (by norm_num) (by norm_num)))
      have hpow : (k : ℝ) ^ (35 / 4 : ℝ) * (k : ℝ) ^ (-9 : ℝ) = (k : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc 3 * (k : ℝ) ^ (-9 : ℝ)
          = (1 / 16 : ℝ) * (48 * (k : ℝ) ^ (-9 : ℝ)) := by ring
        _ ≤ (1 / 16 : ℝ) * ((k : ℝ) ^ (35 / 4 : ℝ) * (k : ℝ) ^ (-9 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h48 (by positivity))
              (by norm_num)
        _ = (1 / 16 : ℝ) * (k : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hpow]
        _ ≤ (1 / 16 : ℝ) * ε := mul_le_mul_of_nonneg_left hε_ge (by norm_num)
        _ = ε / 16 := by ring
    have hp3 : 32 / ((M : ℝ) * b) ≤ ε / 16 := by
      rw [div_le_iff₀ (by positivity)]
      calc (32 : ℝ) ≤ (1 / 16 : ℝ) * 160 * Real.log (k : ℝ) := by linarith only [hlog_ge]
        _ = (ε / 16) * (160 * (Real.log (k : ℝ) / ε)) := by field_simp [hε0.ne']
        _ ≤ (ε / 16) * ((M : ℝ) * b) := mul_le_mul_of_nonneg_left hMb_ge_eps (by positivity)
    exact hsum_le.trans (by linarith only [hp1, hp2, hp3, hε0])
  have hdet : ∀ x₁ x₂ : Fin M → Fin k,
      ε ≤ |entropySplitNat L b x₁ x₂ / Real.log 2 - shannonEntropy P| →
      ε / 4 ≤ |entropySplitNat L b x₁ x₂ - μ| := fun x₁ x₂ hfail => by
    have hnat : ε / 2 ≤ |entropySplitNat L b x₁ x₂ - natEntropy P| := by
      rw [shannonEntropy_eq_natEntropy_div_log_two, ← sub_div, abs_div,
        abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)),
        le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hfail
      nlinarith only [hfail, half_le_log_two_ent, hε0]
    have htri := abs_add_le (entropySplitNat L b x₁ x₂ - μ) (μ - natEntropy P)
    rw [sub_add_sub_cancel] at htri
    linarith only [hnat, htri, hbias]
  have hle_ind :
      ∑ x₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid P M x₂).toReal *
          (if ε ≤ |entropySplitNat L b x₁ x₂ / Real.log 2 - shannonEntropy P|
            then (1 : ℝ) else 0) ≤
      ∑ x₁ : Fin M → Fin k, ∑ x₂ : Fin M → Fin k,
          (iid P M x₁).toReal * (iid P M x₂).toReal *
          (if ε / 4 ≤ |entropySplitNat L b x₁ x₂ - μ| then (1 : ℝ) else 0) :=
    Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
      mul_le_mul_of_nonneg_left (by
        split_ifs with h1 h2
        · exact le_rfl
        · exact (h2 (hdet x₁ x₂ h1)).elim
        · norm_num
        · exact le_rfl) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine hle_ind.trans <| (paired_iid_abs_sub_mean_ge_le P P (entropySplitNat L b)
    hbd₁ hbd₂ (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)).trans
    (two_mul_exp_neg_add_one_le_ent ((k : ℝ) ^ (1 / 8 : ℝ)))
  rw [show -2 * (ε / 4) ^ 2 / ((M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 +
        (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2) =
      -(2 * (ε / 4) ^ 2 / ((M : ℝ) * (6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ^ 2 +
        (M : ℝ) * (1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ^ 2)) by ring, neg_le_neg_iff]
  exact entropy_regimeB_exp_ge hk hε0 hε1 hε_ge hlog_ge hM_lo hM_hi hb0 hb_le_ε

/-! ### Part 4: Main entropy upper bound (`lemma6_entropy_upper`) -/

/-- **Lemma 6 (Entropy Upper Bound, `main.tex:605-610`)**:
For `k ≥ 2 ^ 400`, `α = 1 / 8`, `γ = 2 ^ 31`, and every `ε ∈ (0, 1)`, using
`N = ⌈(γ / ε²) * (k / log k)⌉` samples, `entropyEstimator k N` estimates `shannonEntropy P` to
within additive error `< ε` with failure probability at most `exp (-k ^ α)`. -/
theorem lemma6_entropy_upper :
    ∃ (k₀ : ℕ) (α γ : ℝ), 0 < α ∧ 0 < γ ∧
      ∀ k ≥ k₀, ∀ ε : ℝ, 0 < ε → ε < 1 →
        let N : ℕ := Nat.ceil ((γ / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)))
        IsEntropyEstimator (entropyEstimator k N) ε (Real.exp (-(k : ℝ) ^ α)) := by
  refine ⟨2 ^ 400, 1 / 8, (2 : ℝ) ^ (31 : ℕ), by norm_num, by norm_num, fun k hk ε hε0 hε1 => ?_⟩
  classical
  intro N
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_ge : 200 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (400 : ℕ) ≤ (k : ℝ) by exact_mod_cast hk)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two_ent]
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_ge_log : Real.log (k : ℝ) ≤ (k : ℝ) := by
    have h16 := log_le_mul_rpow_ent hk_ge1 (a := 16) (by norm_num)
    have h15 : (16 : ℝ) ≤ (k : ℝ) ^ (15 / 16 : ℝ) := by
      have h1 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have h2 : (2 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (375 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans (h2.trans
        (rpow_ge_of_pow_two_le_ent (m := 400) (n := 375) hk (by norm_num) (by norm_num)))
    calc Real.log (k : ℝ) ≤ 16 * (k : ℝ) ^ (1 / 16 : ℝ) := h16
      _ ≤ (k : ℝ) ^ (15 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h15 (by positivity)
      _ = (k : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  have hN_lo : (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) ≤ (N : ℝ) :=
    Nat.le_ceil _
  have hbase_ge1 : 10 ≤ (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have h1 : 1 ≤ (k : ℝ) / Real.log (k : ℝ) := (one_le_div hlog_pos).mpr hk_ge_log
    have h2 : 10 ≤ ((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε0)]
      have : ε ^ 2 < 1 := by nlinarith
      have : (10 : ℝ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
      nlinarith
    nlinarith
  have hN_hi : (N : ℝ) ≤ 2 * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have hlt : (N : ℝ) < (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith only [hlt, hbase_ge1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_lo, hbase_ge1]
  let ε_eff : ℝ := Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)))
  have hεeff_sq : ε_eff ^ 2 = ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hεeff_pos : 0 < ε_eff := Real.sqrt_pos.mpr (by positivity)
  have hεeff_le : ε_eff ≤ ε := by
    have hsq : ε_eff ^ 2 ≤ ε ^ 2 := by
      rw [hεeff_sq, div_le_iff₀ (by positivity)]
      have h1 : ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / (ε ^ 2 * Real.log (k : ℝ)) ≤ (N : ℝ) := by
        rwa [show ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / (ε ^ 2 * Real.log (k : ℝ)) =
          (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) by ring]
      have h2 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * Real.log (k : ℝ))).mp h1
      linarith only [h2]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hεeff_pos.le, Real.sqrt_sq hε0.le] at h1
  have hεeff_ge : ε / 2 ≤ ε_eff := by
    have hsq : (ε / 2) ^ 2 ≤ ε_eff ^ 2 := by
      rw [hεeff_sq, le_div_iff₀ (by positivity)]
      have h1 : (N : ℝ) * (ε ^ 2 * Real.log (k : ℝ)) ≤ 2 * ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) := by
        have hrew : 2 * (((2 : ℝ) ^ (31 : ℕ)) / ε ^ 2) * ((k : ℝ) / Real.log (k : ℝ)) =
            (2 * ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ)) / (ε ^ 2 * Real.log (k : ℝ)) := by ring
        rw [hrew, le_div_iff₀ (by positivity)] at hN_hi
        exact hN_hi
      linarith only [h1]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hεeff_pos.le] at h1
  by_cases hregA : ε_eff < (k : ℝ) ^ (-(1 / 4 : ℝ))
  · -- Regime A (`ε_eff < k ^ (-1/4)`): median-of-means plug-in entropy estimator.
    let N₀ : ℕ := Nat.ceil
      ((512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε_eff ^ 2 + 32 * (k : ℝ) / ε_eff)
    have hfun_eq : entropyEstimator k N =
        medianPluginEntropy (α := Fin k) N₀ (N / N₀) N (Nat.div_mul_le_self N N₀) := by
      funext x; exact entropyEstimator_eq_median hregA x
    rw [hfun_eq]
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hN₀_ge : (512 * (Real.log (Fintype.card (Fin k) : ℝ)) ^ 2 + 2048) / ε ^ 2 +
        32 * (Fintype.card (Fin k) : ℝ) / ε ≤ (N₀ : ℝ) := by
      simp only [Fintype.card_fin]
      refine le_trans ?_ (Nat.le_ceil _)
      have h1 : (512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε ^ 2 ≤
          (512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε_eff ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hεeff_pos)
          (pow_le_pow_left₀ hεeff_pos.le hεeff_le 2)
      have h2 : 32 * (k : ℝ) / ε ≤ 32 * (k : ℝ) / ε_eff :=
        div_le_div_of_nonneg_left (by positivity) hεeff_pos hεeff_le
      linarith
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
      have : 0 < 32 * (Fintype.card (Fin k) : ℝ) / ε := by
        simp only [Fintype.card_fin]; positivity
      have : 0 ≤ (512 * (Real.log (Fintype.card (Fin k) : ℝ)) ^ 2 + 2048) / ε ^ 2 := by positivity
      linarith
    have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) / (16 * (k : ℝ) ^ (1 / 8 : ℝ)) := by
      have hceil := Nat.ceil_lt_add_one (by positivity :
        0 ≤ (512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε_eff ^ 2 + 32 * (k : ℝ) / ε_eff)
      have hN_eq : (N : ℝ) = ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ)) := by
        have h1 := hεeff_sq
        field_simp [hN_pos.ne', hlog_pos.ne', hεeff_pos.ne'] at h1 ⊢
        linarith
      have hlog3 : (Real.log (k : ℝ)) ^ 3 ≤ 4096 * (k : ℝ) ^ (3 / 16 : ℝ) := by
        have hrp : ((k : ℝ) ^ (1 / 16 : ℝ)) ^ (3 : ℕ) = (k : ℝ) ^ (3 / 16 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]; norm_num
        have h3 := pow_le_pow_left₀ hlog_pos.le (log_le_mul_rpow_ent hk_ge1 (a :=
          16) (by norm_num)) 3
        rw [mul_pow, hrp] at h3; linarith
      have ht1 : (512 * (Real.log (k : ℝ)) ^ 2 + 2049) / ε_eff ^ 2 ≤
          ((k : ℝ) ^ (-(1 / 8 : ℝ))) * ((k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ))) := by
        rw [show ((k : ℝ) ^ (-(1 / 8 : ℝ))) * ((k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ))) =
            ((k : ℝ) ^ (-(1 / 8 : ℝ)) * (k : ℝ) / Real.log (k : ℝ)) / ε_eff ^ 2 by ring]
        refine div_le_div_of_nonneg_right ?_ (sq_pos_of_pos hεeff_pos).le
        rw [le_div_iff₀ hlog_pos]
        have hquad : (512 * (Real.log (k : ℝ)) ^ 2 + 2049) * Real.log (k : ℝ) ≤
            600 * (Real.log (k : ℝ)) ^ 3 := by
          have : Real.log (k : ℝ) ≤ (Real.log (k : ℝ)) ^ 3 := by nlinarith
          nlinarith
        have hk1116 : (600 * 4096 : ℝ) ≤ (k : ℝ) ^ (11 / 16 : ℝ) := by
          have h1 : (600 * 4096 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ) := by norm_num
          have h2 : (2 : ℝ) ^ (25 : ℕ) ≤ (2 : ℝ) ^ (275 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact h1.trans (h2.trans
            (rpow_ge_of_pow_two_le_ent (m := 400) (n := 275) hk (by norm_num) (by norm_num)))
        have hpow : (k : ℝ) ^ (11 / 16 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ) =
            (k : ℝ) ^ (-(1 / 8 : ℝ)) * (k : ℝ) := by
          calc (k : ℝ) ^ (11 / 16 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ)
              = (k : ℝ) ^ (11 / 16 + 3 / 16 : ℝ) := by rw [← Real.rpow_add hk_pos]
            _ = (k : ℝ) ^ (-(1 / 8) + 1 : ℝ) := by norm_num
            _ = (k : ℝ) ^ (-(1 / 8 : ℝ)) * (k : ℝ) := by rw [Real.rpow_add hk_pos, Real.rpow_one]
        calc (512 * (Real.log (k : ℝ)) ^ 2 + 2049) * Real.log (k : ℝ)
            ≤ 600 * (Real.log (k : ℝ)) ^ 3 := hquad
          _ ≤ 600 * (4096 * (k : ℝ) ^ (3 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog3 (by norm_num)
          _ = (600 * 4096) * (k : ℝ) ^ (3 / 16 : ℝ) := by ring
          _ ≤ (k : ℝ) ^ (11 / 16 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right hk1116 (by positivity)
          _ = (k : ℝ) ^ (-(1 / 8 : ℝ)) * (k : ℝ) := hpow
      have ht2 : 32 * (k : ℝ) / ε_eff ≤
          ((k : ℝ) ^ (-(1 / 8 : ℝ))) * ((k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ))) := by
        have hrew : 32 * (k : ℝ) / ε_eff =
            (32 * ε_eff * Real.log (k : ℝ)) * ((k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ))) := by
          field_simp [hεeff_pos.ne', hlog_pos.ne']
        rw [hrew]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hlog16 := log_le_mul_rpow_ent hk_ge1 (a := 16) (by norm_num)
        have hk116 : (512 : ℝ) ≤ (k : ℝ) ^ (1 / 16 : ℝ) :=
          (by norm_num : (512 : ℝ) ≤ (2 : ℝ) ^ (25 : ℕ)).trans
            (rpow_ge_of_pow_two_le_ent (m := 400) (n := 25) hk (by norm_num) (by norm_num))
        have hpow : (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) =
            (k : ℝ) ^ (-(1 / 8 : ℝ)) := by
          rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; norm_num
        calc 32 * ε_eff * Real.log (k : ℝ)
            ≤ 32 * (k : ℝ) ^ (-(1 / 4 : ℝ)) * (16 * (k : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hregA.le (by norm_num)) hlog16 hlog_pos.le
                (by positivity)
          _ = 512 * ((k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 / 16 : ℝ)) := by ring
          _ ≤ (k : ℝ) ^ (1 / 16 : ℝ) * ((k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul_of_nonneg_right hk116 (by positivity)
          _ = (k : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (1 / 16 : ℝ) := by ring
          _ = (k : ℝ) ^ (-(1 / 8 : ℝ)) := hpow
      have h1le : (1 : ℝ) ≤ 1 / ε_eff ^ 2 := by
        rw [one_le_div (sq_pos_of_pos hεeff_pos)]
        have : ε_eff < 1 := lt_of_le_of_lt hεeff_le hε1
        nlinarith
      have hN₀_2 : (N₀ : ℝ) ≤
          2 * (k : ℝ) ^ (-(1 / 8 : ℝ)) * ((k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ))) := by
        have hsum : (512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε_eff ^ 2 + 1 / ε_eff ^ 2 =
            (512 * (Real.log (k : ℝ)) ^ 2 + 2049) / ε_eff ^ 2 := by ring
        linarith
      refine hN₀_2.trans ?_
      rw [hN_eq, Real.rpow_neg hk_pos.le]
      have hconst : (32 : ℝ) ≤ (2 : ℝ) ^ (31 : ℕ) := by norm_num
      have hpos : 0 ≤ (k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ)) := by positivity
      have hrew : ((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ)) /
            (16 * (k : ℝ) ^ (1 / 8 : ℝ)) =
          (((2 : ℝ) ^ (31 : ℕ)) / 16) * ((k : ℝ) ^ (1 / 8 : ℝ))⁻¹ *
            ((k : ℝ) / (ε_eff ^ 2 * Real.log (k : ℝ))) := by
        field_simp [hεeff_pos.ne', hlog_pos.ne', (Real.rpow_pos_of_pos hk_pos (1 / 8 : ℝ)).ne']
      rw [hrew]
      have h2le : (2 : ℝ) ≤ ((2 : ℝ) ^ (31 : ℕ)) / 16 := by norm_num
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h2le (by positivity)) hpos
    have hB_ge : 8 * (k : ℝ) ^ (1 / 8 : ℝ) ≤ ((N / N₀ : ℕ) : ℝ) := by
      have hdiv_ge : (N : ℝ) / (N₀ : ℝ) - 1 ≤ ((N / N₀ : ℕ) : ℝ) := by
        have hlt := Nat.lt_div_mul_add (a := N) (Nat.cast_pos.mp hN₀_pos)
        have hlt_r : (N : ℝ) < ((N / N₀ : ℕ) : ℝ) * (N₀ : ℝ) + (N₀ : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ hN₀_pos]; linarith
      have hq_ge : 16 * (k : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) / (N₀ : ℝ) := by
        rw [le_div_iff₀ hN₀_pos]
        have := (le_div_iff₀ (by positivity : 0 < 16 * (k : ℝ) ^ (1 / 8 : ℝ))).mp hN₀_le
        linarith
      have hk18_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
      linarith
    have hB1 : 1 ≤ N / N₀ := by
      have hk18_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 8 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
      have : (1 : ℝ) ≤ ((N / N₀ : ℕ) : ℝ) := by linarith
      exact_mod_cast this
    have hbase := medianPluginEntropy_failure_le (α := Fin k) hB1 (Nat.div_mul_le_self N N₀)
      hε0 hN₀_ge
    rw [isEntropyEstimator_iff] at hbase ⊢
    intro P
    refine (hbase P).trans (Real.exp_le_exp.mpr ?_)
    linarith
  · -- Regime B (`k ^ (-1/4) ≤ ε_eff ≤ ε < 1`): sample-split smooth-ramp polynomial estimator.
    push Not at hregA
    exact lemma6_entropy_regimeB hk hε0 hε1 hlog_ge hN_lo hbase_ge1 hN_hi hεeff_le hεeff_ge hregA

end

end Papers.arxiv_2403_09033
