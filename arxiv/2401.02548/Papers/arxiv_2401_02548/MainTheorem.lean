module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi, Jacques Verstraete, "On the order of Erdős-Rogers functions", arXiv:2401.02548
(2024-01-04), https://arxiv.org/abs/2401.02548. Original paper copyright (c) 2024 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.Configuration.HermitianUnital
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2401_02548.BadSetBound
public import Papers.arxiv_2401_02548.Defs

import PaperLib.Probability.Combinatorics.LovaszLocalLemma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.NumberTheory.Bertrand
import Papers.arxiv_2401_02548.GraphModel
import Papers.arxiv_2401_02548.PointSampling
import Papers.arxiv_2401_02548.ProbTools
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Proof of Theorem 1: Upper Bound $f_s(n) = O(\sqrt{n}\log n)$

This module formalizes Section 5 and Theorem 1 of Mubayi
and Verstraete, *On the order of Erdős–Rogers functions* (`arXiv:2401.02548`):

1. **Fan-edge dependency degree bound**: `card_fans_not_disjoint_offDiagSym2_le` counts
   `(s + 1)`-fans sharing at least one edge with a given pair set `E₀`, yielding the Lovász local
   lemma dependency degrees `κ` (`≤ b * k`) and `λ` (`≤ (1 / 2) * b * k * ∑_{p ∈ P_X} |X_p|`).
2. **Prime-power Erdős–Rogers bound (`erdosRogers_le_primePow`)**: applying the asymmetric Lovász
   local lemma (`exists_forall_notMem_of_lovasz_local_lemma`) with
   `γ = 1 / (64 * s * b * k)` and `δ = 1 / (N + 1)` gives an avoidance point for Property `(C)`,
   proving `erdosRogers s (q^2 * (q^2 - q + 1)) ≤ 8 * b * q^2`.
3. **Theorem 1 (`erdosRogers_le_two_pow_mul_sqrt_mul_log`, `erdosRogers_isBigO`)**: extending from
   prime powers to arbitrary `n ≥ 2` via Bertrand's postulate yields
   `erdosRogers s n ≤ 2 ^ (100 * s) * Real.sqrt n * Real.log n` for `s ≥ 3, n ≥ 2`, and hence
   `erdosRogers s n = O(Real.sqrt n * Real.log n)`.

## Source correspondence

* `ErdosRogers-revised.tex` (`arXiv:2401.02548`):
  - Section 5 (`\label{theproof}`, lines 393–505): `card_fans_not_disjoint_offDiagSym2_le`,
    `erdosRogers_le_primePow` (eqs `\label{kappa}`, and the LLL inequalities),
    `errata_sec5_lll_gamma_step_false`, `errata_sec5_hermitianUnital_secant_count_ne`.
  - Section 1, Theorem 1 (`\label{thm:main}`, lines 106–115):
    `erdosRogers_le_two_pow_mul_sqrt_mul_log`, `erdosRogers_isBigO`.

## Formalization Notes

See `README.md#formalization-notes` (Items 2 and 3): Theorem 1 holds verbatim, while in
Section 5 line 466 sets $\gamma = 1/(32 s b k)$ (`errata_sec5_lll_gamma_step_false`; repaired with
$\gamma = 1/(64 s b k)$ so $2\gamma\lambda \le \frac{1}{64s}\sum |X_p|$) and line 493 prints
$q^2(q^2 + q + 1)$ in place of $q^2(q^2 - q + 1)$ (`errata_sec5_hermitianUnital_secant_count_ne`).
-/

public section

namespace Papers.arxiv_2401_02548

open Asymptotics Configuration Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Finset

/-! ### 1. Edge-to-Fan Counting and Dependency Degree Estimates -/

section DependencyCounting

/-- Any finite edge set `E₀ : Finset (Sym2 L)` intersects `offDiagSym2 K` for at most
`E₀.card * k` `(s + 1)`-fans `K`, provided at most `k` `(s + 1)`-fans contain any pair of
distinct lines. -/
theorem card_fans_not_disjoint_offDiagSym2_le {P L : Type*} [Membership P L]
    [Finite L] {s : ℕ} {k : ℝ} (hk_nonneg : 0 ≤ k)
    (hfan_pair : ∀ l₁ l₂ : L, l₁ ≠ l₂ →
      (Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} : ℝ) ≤ k)
    (E₀ : Finset (Sym2 L)) :
    (Nat.card {K : Finset L // IsFan P (s + 1) K ∧ ¬ Disjoint E₀ (offDiagSym2 K)} : ℝ) ≤
      (E₀.card : ℝ) * k := by
  classical
  let _ := Fintype.ofFinite L
  let Target : Finset (Finset L) :=
    Finset.univ.filter fun K : Finset L ↦ IsFan P (s + 1) K ∧ ¬ Disjoint E₀ (offDiagSym2 K)
  let E₀' : Finset (Sym2 L) := E₀.filter (fun e ↦ ¬ e.IsDiag)
  let fanOf : Sym2 L → Finset (Finset L) := fun e ↦
    Finset.univ.filter fun K : Finset L ↦ IsFan P (s + 1) K ∧ e.out.1 ∈ K ∧ e.out.2 ∈ K
  have hcard_target : Nat.card {K : Finset L //
      IsFan P (s + 1) K ∧ ¬ Disjoint E₀ (offDiagSym2 K)} = Target.card := by
    rw [Nat.card_eq_fintype_card,
      Fintype.card_of_subtype Target (fun _ ↦ by simp [Target])]
  have hsub : Target ⊆ E₀'.biUnion fanOf := by
    intro K hK
    rcases (Finset.mem_filter.mp hK).2 with ⟨hfan, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨e, heE, heK⟩
    rcases mem_offDiagSym2_iff.mp heK with ⟨l₁, hl₁, l₂, hl₂, hne, he_mk⟩
    have hndg : ¬ e.IsDiag := by
      rw [he_mk, Sym2.mk_isDiag_iff]
      exact hne
    have he_eq : s(e.out.1, e.out.2) = s(l₁, l₂) := by
      rw [← he_mk]
      exact e.out_eq
    rw [Sym2.eq_iff] at he_eq
    have h12 : e.out.1 ∈ K ∧ e.out.2 ∈ K := by
      rcases he_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1 ▸ ‹_›, h2 ▸ ‹_›⟩
    exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, hndg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ K, hfan, h12⟩⟩
  have hterm : ∀ e ∈ E₀', ((fanOf e).card : ℝ) ≤ k := fun e he ↦ by
    have hndg : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    have hne : e.out.1 ≠ e.out.2 := fun heq ↦ hndg (by
      rw [← e.out_eq]
      change Sym2.IsDiag s(e.out.1, e.out.2)
      rw [heq, Sym2.mk_isDiag_iff])
    have hcard_eq : (fanOf e).card =
        Nat.card {F : Finset L // IsFan P (s + 1) F ∧ e.out.1 ∈ F ∧ e.out.2 ∈ F} := by
      rw [Nat.card_eq_fintype_card,
        Fintype.card_of_subtype (fanOf e) (fun _ ↦ by simp [fanOf])]
    rw [hcard_eq]
    exact hfan_pair e.out.1 e.out.2 hne
  have hle_nat : Target.card ≤ ∑ e ∈ E₀', (fanOf e).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hle_real : (Target.card : ℝ) ≤ ∑ e ∈ E₀', ((fanOf e).card : ℝ) := by
    exact_mod_cast hle_nat
  rw [hcard_target]
  refine hle_real.trans ?_
  calc
    ∑ e ∈ E₀', ((fanOf e).card : ℝ) ≤ ∑ _e ∈ E₀', k := Finset.sum_le_sum hterm
    _ = (E₀'.card : ℝ) * k := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E₀.card : ℝ) * k :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le E₀ _) hk_nonneg

end DependencyCounting

/-! ### 2. Numerical Inequalities for the Local Lemma Verification -/

section LocalLemmaNumerics

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith) (by linarith) (by ring : (1 - 2 * x) + 2 * x = 1)
  simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hconv
  have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hmul : 2 * x * Real.exp (-1) ≤ 2 * x * (1 / 2) :=
    mul_le_mul_of_nonneg_left hexp_neg1 (by linarith)
  rw [show (-2 : ℝ) * x = -(2 * x) by ring]
  linarith

private lemma one_sub_inv_pow_ge_exp_neg_one (N : ℕ) :
    Real.exp (-1) ≤ (1 - 1 / ((N : ℝ) + 1)) ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [CharP.cast_eq_zero, zero_add, div_one, sub_self, pow_zero]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hbase : 1 - 1 / ((N : ℝ) + 1) = (1 + 1 / (N : ℝ))⁻¹ := by
      field_simp [hN_pos.ne']
      ring
    have hexp_le : (1 + 1 / (N : ℝ)) ^ N ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (N : ℝ) ≤ Real.exp (1 / (N : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (N : ℝ))]
      have h2 := pow_le_pow_left₀ (by positivity) h1 N
      rw [← Real.exp_nat_mul] at h2
      have harg : (N : ℝ) * (1 / N) = 1 := mul_one_div_cancel hN_pos.ne'
      rwa [harg] at h2
    rw [hbase, inv_pow, Real.exp_neg]
    exact inv_anti₀ (pow_pos (by positivity) N) hexp_le

private lemma choose_succ_two_le_two_pow_40_mul {s : ℕ} (hs : 3 ≤ s) :
    (s + 1).choose 2 ≤ 2 ^ (40 * s) := by
  have hs_le : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  have h1 : (s + 1).choose 2 ≤ (s + 1) * s := by
    rw [Nat.choose_two_right]
    exact Nat.div_le_self _ 2
  have h2 : (s + 1) * s ≤ (2 ^ s + 2 ^ s) * 2 ^ s :=
    Nat.mul_le_mul (Nat.add_le_add hs_le (Nat.one_le_two_pow (n := s))) hs_le
  have h3 : (2 ^ s + 2 ^ s) * 2 ^ s = 2 ^ (2 * s + 1) := by ring
  have h4 : 2 ^ (2 * s + 1) ≤ 2 ^ (40 * s) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (h3 ▸ h4))

private lemma lll_first_ineq {s b N m_deg : ℕ} {k x : ℝ} (hs : 3 ≤ s)
    (hx1 : 1 ≤ x) (hx_pow : x ^ s = k) (hb_ge : (2 : ℝ) ^ (40 * s) * x ≤ b)
    (hm_deg : (m_deg : ℝ) ≤ ((s + 1).choose 2 : ℝ) * k) :
    ((8 * (s : ℝ) / b) ^ ((2 : ℝ) / s)) ^ ((s + 1).choose 2) ≤
      (1 / (64 * (s : ℝ) * b * k)) *
        (1 - 1 / (64 * (s : ℝ) * b * k)) ^ m_deg * (1 - 1 / ((N : ℝ) + 1)) ^ N := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : 1 ≤ k := by rw [← hx_pow]; exact one_le_pow₀ hx1
  have hk_pos : 0 < k := by linarith
  have hb_real_pow : (2 : ℝ) ^ (40 * s) ≤ b := by
    have h1 : (2 : ℝ) ^ (40 * s) ≤ (2 : ℝ) ^ (40 * s) * x :=
      le_mul_of_one_le_right (by positivity) hx1
    exact h1.trans hb_ge
  have hb_ge_pow : (2 : ℕ) ^ (40 * s) ≤ b := by exact_mod_cast hb_real_pow
  have hb_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) hb_real_pow
  let γ : ℝ := 1 / (64 * (s : ℝ) * b * k)
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hγ_pos : 0 < γ := by positivity
  have hmγ : (m_deg : ℝ) * γ ≤ 1 / 2 := by
    have hch : ((s + 1).choose 2 : ℝ) ≤ b := by
      exact_mod_cast (choose_succ_two_le_two_pow_40_mul hs).trans hb_ge_pow
    calc
      (m_deg : ℝ) * γ ≤ (((s + 1).choose 2 : ℝ) * k) * γ :=
        mul_le_mul_of_nonneg_right hm_deg hγ_pos.le
      _ ≤ ((b : ℝ) * k) * γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch hk_pos.le) hγ_pos.le
      _ = 1 / (64 * (s : ℝ)) := by dsimp only [γ]; field_simp [hs_pos.ne', hb_pos.ne', hk_pos.ne']
      _ ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
        linarith
  have hbern : 1 / 2 ≤ (1 - γ) ^ m_deg := by
    have h1_le_den : 2 ≤ 64 * (s : ℝ) * b * k := by
      have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
      have hb1 : (1 : ℝ) ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb_real_pow
      have hsb : (3 : ℝ) ≤ (s : ℝ) * b := by nlinarith
      nlinarith
    have hγ_le : γ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1_le_den
    have h1 : 1 - (m_deg : ℝ) * γ ≤ (1 - γ) ^ m_deg := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -γ) (by linarith) m_deg
    linarith
  have hdelta : Real.exp (-1) ≤ (1 - δ) ^ N := one_sub_inv_pow_ge_exp_neg_one N
  have hlhs_eq : ((8 * (s : ℝ) / b) ^ ((2 : ℝ) / s)) ^ ((s + 1).choose 2) =
      (8 * (s : ℝ) / b) ^ (s + 1) := by
    have hbase_nn : 0 ≤ 8 * (s : ℝ) / b := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, Nat.cast_choose_two]
    have hexp : (2 : ℝ) / s * (((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) - 1) / 2) =
        ((s + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hs_pos.ne']
      ring
    rw [hexp, Real.rpow_natCast]
  have hnum_le : 128 * Real.exp 1 * (s : ℝ) * (8 * (s : ℝ)) ^ (s + 1) ≤ (2 : ℝ) ^ (40 * s ^ 2) := by
    have hs_pow : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
    have h128 : 128 * Real.exp 1 * (s : ℝ) ≤ (2 : ℝ) ^ (s + 9) := by
      have hexp3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      calc
        128 * Real.exp 1 * (s : ℝ) ≤ 128 * 4 * (2 : ℝ) ^ s := by gcongr
        _ = (2 : ℝ) ^ (s + 9) := by rw [pow_add]; ring
    have h8s : (8 * (s : ℝ)) ^ (s + 1) ≤ (2 : ℝ) ^ ((s + 3) * (s + 1)) := by
      have hbase : 8 * (s : ℝ) ≤ (2 : ℝ) ^ (s + 3) := by
        calc
          8 * (s : ℝ) ≤ 8 * (2 : ℝ) ^ s := by gcongr
          _ = (2 : ℝ) ^ (s + 3) := by rw [pow_add]; ring
      calc
        (8 * (s : ℝ)) ^ (s + 1) ≤ ((2 : ℝ) ^ (s + 3)) ^ (s + 1) :=
          pow_le_pow_left₀ (by positivity) hbase (s + 1)
        _ = (2 : ℝ) ^ ((s + 3) * (s + 1)) := by rw [← pow_mul]
    have hexp_le : (s + 9) + (s + 3) * (s + 1) ≤ 40 * s ^ 2 := by nlinarith
    calc
      128 * Real.exp 1 * (s : ℝ) * (8 * (s : ℝ)) ^ (s + 1)
        ≤ (2 : ℝ) ^ (s + 9) * (2 : ℝ) ^ ((s + 3) * (s + 1)) :=
          mul_le_mul h128 h8s (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((s + 9) + (s + 3) * (s + 1)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℝ) ^ (40 * s ^ 2) := pow_le_pow_right₀ (by norm_num) hexp_le
  have hbs_ge : (2 : ℝ) ^ (40 * s ^ 2) * k ≤ (b : ℝ) ^ s := by
    have hpow := pow_le_pow_left₀ (by positivity) hb_ge s
    rw [mul_pow, ← pow_mul, hx_pow, show 40 * s * s = 40 * s ^ 2 by ring] at hpow
    exact hpow
  have hmain : (8 * (s : ℝ) / b) ^ (s + 1) ≤ γ * (1 / 2) * Real.exp (-1) := by
    have hmul : 128 * Real.exp 1 * (s : ℝ) * k * (8 * (s : ℝ)) ^ (s + 1) ≤ (b : ℝ) ^ s := by
      calc
        128 * Real.exp 1 * (s : ℝ) * k * (8 * (s : ℝ)) ^ (s + 1)
          = (128 * Real.exp 1 * (s : ℝ) * (8 * (s : ℝ)) ^ (s + 1)) * k := by ring
        _ ≤ (2 : ℝ) ^ (40 * s ^ 2) * k := mul_le_mul_of_nonneg_right hnum_le hk_pos.le
        _ ≤ (b : ℝ) ^ s := hbs_ge
    rw [div_pow, div_le_iff₀ (pow_pos hb_pos (s + 1))]
    rw [show γ * (1 / 2) * Real.exp (-1) * (b : ℝ) ^ (s + 1) =
        (b : ℝ) ^ s / (128 * Real.exp 1 * (s : ℝ) * k) by
      dsimp only [γ]
      rw [Real.exp_neg, pow_succ]
      field_simp [hs_pos.ne', hb_pos.ne', hk_pos.ne']
      ring]
    rw [le_div_iff₀ (mul_pos (mul_pos (mul_pos (by positivity) (Real.exp_pos 1)) hs_pos) hk_pos)]
    linarith
  rw [hlhs_eq]
  exact hmain.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbern hγ_pos.le)
    hdelta (Real.exp_pos _).le (by positivity))

private lemma lll_second_ineq {s a b q N lamDeg : ℕ} {k sumXp : ℝ} (hs : 3 ≤ s)
    (ha_eq : a = 2 ^ 10 * s) (hb1 : 1 ≤ b) (hq1 : 1 < q) (hk1 : 1 ≤ k) (hN1 : 1 ≤ N)
    (hN_le : N ≤ (q ^ 4).choose (8 * b * q ^ 2))
    (hlam : (lamDeg : ℝ) ≤ (1 / 2 : ℝ) * b * k * sumXp)
    (hsum : (1 / 2 : ℝ) * ((a : ℝ) * Real.log q) * (8 * b * q ^ 2 : ℕ) -
      2 * a * b * (q : ℝ) ^ 2 * Real.log q < sumXp) :
    Real.exp (-(1 / (32 * (s : ℝ))) * sumXp) ≤
      (1 / ((N : ℝ) + 1)) * (1 - 1 / (64 * (s : ℝ) * b * k)) ^ lamDeg *
        (1 - 1 / ((N : ℝ) + 1)) ^ (N - 1) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb1
  have hk_pos : 0 < k := by linarith
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let γ : ℝ := 1 / (64 * (s : ℝ) * b * k)
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hγ_nn : 0 ≤ γ := by positivity
  have hγ_half : γ ≤ 1 / 2 := by
    have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
    have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hsb : (3 : ℝ) ≤ (s : ℝ) * b := by nlinarith
    have hden : (2 : ℝ) ≤ 64 * (s : ℝ) * b * k := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hgam_pow : Real.exp (-2 * (lamDeg : ℝ) * γ) ≤ (1 - γ) ^ lamDeg := by
    have h1 := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hγ_nn hγ_half)
      lamDeg
    rwa [← Real.exp_nat_mul, show (lamDeg : ℝ) * (-2 * γ) = -2 * (lamDeg : ℝ) * γ by ring] at h1
  have h2lam : 2 * (lamDeg : ℝ) * γ ≤ (1 / (64 * (s : ℝ))) * sumXp := by
    calc
      2 * (lamDeg : ℝ) * γ ≤ 2 * ((1 / 2 : ℝ) * b * k * sumXp) * γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam (by norm_num)) hγ_nn
      _ = (1 / (64 * (s : ℝ))) * sumXp := by
        dsimp only [γ]
        field_simp [hs_pos.ne', hb_pos.ne', hk_pos.ne']
  have hgam_exp : Real.exp (-(1 / (64 * (s : ℝ))) * sumXp) ≤ (1 - γ) ^ lamDeg :=
    (Real.exp_le_exp.mpr (by linarith)).trans hgam_pow
  have hδ0 : 0 ≤ 1 - δ := by
    dsimp only [δ]
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hdel_pow : Real.exp (-1) ≤ (1 - δ) ^ (N - 1) := by
    have hδ1 : 1 - δ ≤ 1 := sub_le_self _ (by positivity)
    exact (one_sub_inv_pow_ge_exp_neg_one N).trans
      (pow_le_pow_of_le_one hδ0 hδ1 (Nat.sub_le N 1))
  let m : ℕ := 8 * b * q ^ 2
  have hm4 : 4 ≤ m := by
    have hq2 : 2 ≤ q := hq1
    have hsq : 1 ≤ q ^ 2 := by nlinarith
    dsimp only [m]
    nlinarith
  have hm_fac : (24 : ℝ) ≤ (m.factorial : ℝ) := by
    have h := Nat.factorial_le hm4
    have h24 : Nat.factorial 4 = 24 := by decide
    exact_mod_cast h24 ▸ h
  have hN_bound : (N : ℝ) ≤ (q : ℝ) ^ (4 * m) / 24 := by
    have h1 : (N : ℝ) ≤ ((q ^ 4).choose m : ℝ) := by exact_mod_cast hN_le
    have h2 : ((q ^ 4).choose m : ℝ) ≤ (((q ^ 4 : ℕ) : ℝ) ^ m) / (m.factorial : ℝ) :=
      Nat.choose_le_pow_div m (q ^ 4)
    have h3 : (((q ^ 4 : ℕ) : ℝ) ^ m) / (m.factorial : ℝ) =
        (q : ℝ) ^ (4 * m) / (m.factorial : ℝ) := by
      push_cast
      rw [← pow_mul]
    have h4 : (q : ℝ) ^ (4 * m) / (m.factorial : ℝ) ≤ (q : ℝ) ^ (4 * m) / 24 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hm_fac
    exact h1.trans (h2.trans (h3 ▸ h4))
  have hq_exp : Real.exp 1 * ((N : ℝ) + 1) ≤ Real.exp (32 * b * (q : ℝ) ^ 2 * Real.log q) := by
    have hN1_real : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hq4m : (q : ℝ) ^ (4 * m) = Real.exp (32 * b * (q : ℝ) ^ 2 * Real.log q) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]
      congr 1
      dsimp only [m]
      push_cast
      ring
    calc
      Real.exp 1 * ((N : ℝ) + 1) ≤ 3 * (2 * (N : ℝ)) := by nlinarith
      _ = 6 * (N : ℝ) := by ring
      _ ≤ 6 * ((q : ℝ) ^ (4 * m) / 24) := mul_le_mul_of_nonneg_left hN_bound (by norm_num)
      _ = (1 / 4 : ℝ) * (q : ℝ) ^ (4 * m) := by ring
      _ ≤ (q : ℝ) ^ (4 * m) := by nlinarith [pow_nonneg hq_pos.le (4 * m)]
      _ = Real.exp (32 * b * (q : ℝ) ^ 2 * Real.log q) := hq4m
  have hdel_exp : Real.exp (-(32 * b * (q : ℝ) ^ 2 * Real.log q)) ≤ δ * (1 - δ) ^ (N - 1) := by
    have h1 : Real.exp (-(32 * b * (q : ℝ) ^ 2 * Real.log q)) ≤ δ * Real.exp (-1) := by
      rw [Real.exp_neg, show δ * Real.exp (-1) = (Real.exp 1 * ((N : ℝ) + 1))⁻¹ by
        dsimp only [δ]
        rw [Real.exp_neg, one_div, ← mul_inv, mul_comm]]
      exact inv_anti₀ (by positivity) hq_exp
    exact h1.trans (mul_le_mul_of_nonneg_left hdel_pow (by positivity))
  have hsum_low : 32 * (b : ℝ) * (q : ℝ) ^ 2 * Real.log q < (1 / (64 * (s : ℝ))) * sumXp := by
    have ha_real : (a : ℝ) = 1024 * s := by rw [ha_eq]; push_cast; ring
    have hlhs : (1 / 2 : ℝ) * ((a : ℝ) * Real.log q) * (8 * b * q ^ 2 : ℕ) -
        2 * a * b * (q : ℝ) ^ 2 * Real.log q =
        (64 * (s : ℝ)) * (32 * (b : ℝ) * (q : ℝ) ^ 2 * Real.log q) := by
      push_cast
      rw [ha_real]
      ring
    rw [hlhs] at hsum
    have h64 : (0 : ℝ) < 64 * s := by positivity
    have hdiv : 32 * (b : ℝ) * (q : ℝ) ^ 2 * Real.log q < sumXp / (64 * (s : ℝ)) :=
      (lt_div_iff₀' h64).mpr hsum
    rwa [one_div_mul_eq_div]
  have hhalf_sum : (1 / (32 * (s : ℝ))) * sumXp = 2 * ((1 / (64 * (s : ℝ))) * sumXp) := by ring
  have harg : -(1 / (32 * (s : ℝ))) * sumXp ≤
      -(32 * b * (q : ℝ) ^ 2 * Real.log q) + -(1 / (64 * (s : ℝ))) * sumXp := by
    linarith
  calc
    Real.exp (-(1 / (32 * (s : ℝ))) * sumXp)
      ≤ Real.exp (-(32 * b * (q : ℝ) ^ 2 * Real.log q) + -(1 / (64 * (s : ℝ))) * sumXp) :=
        Real.exp_le_exp.mpr harg
    _ = Real.exp (-(32 * b * (q : ℝ) ^ 2 * Real.log q)) *
          Real.exp (-(1 / (64 * (s : ℝ))) * sumXp) := Real.exp_add _ _
    _ ≤ (δ * (1 - δ) ^ (N - 1)) * (1 - γ) ^ lamDeg :=
        mul_le_mul hdel_exp hgam_exp (Real.exp_pos _).le (mul_nonneg (by positivity)
          (pow_nonneg hδ0 _))
    _ = δ * (1 - γ) ^ lamDeg * (1 - δ) ^ (N - 1) := by ring

end LocalLemmaNumerics

/-! ### 3. Prime-Power Erdős–Rogers Upper Bound (Section 5) -/

section PrimePowerBound

private lemma two_mul_a_log_ge_one {a q : ℕ} (ha : 128 ≤ a) (hq : IsPrimePow q) :
    1 ≤ 2 * (a : ℝ) * Real.log q := by
  have h2_le_q : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hlog_ge : 1 / 2 ≤ Real.log q := by
    have hlog2 := Real.log_two_gt_d9
    linarith [Real.log_le_log (by norm_num) h2_le_q]
  have ha_real : (128 : ℝ) ≤ a := by exact_mod_cast ha
  nlinarith

private lemma isEventDependencyDigraph_fan_set {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] [Fintype L] [DecidableEq L] {s b : ℕ} (hs_pos : 0 < s) (ρ : unitInterval)
    (KSet XSet : Finset (Finset L))
    (hK_clique : ∀ K : ↥KSet, (intersectionGraph P L).IsClique (K.1 : Set L)) :
    let J : (↥KSet ⊕ ↥XSet) → Finset (↥KSet ⊕ ↥XSet) := Sum.elim
      (fun K ↦ ((Finset.univ.filter fun K' : ↥KSet ↦
        K' ≠ K ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K'.1)).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset ↥XSet).map ⟨Sum.inr, Sum.inr_injective⟩))
      (fun X ↦ ((Finset.univ.filter fun K : ↥KSet ↦
        ¬ Disjoint (offDiagSym2 K.1) (edgeSupport P X.1 b)).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (((Finset.univ : Finset ↥XSet).erase X).map ⟨Sum.inr, Sum.inr_injective⟩))
    let A : (↥KSet ⊕ ↥XSet) → Set (SampleSpace P L s) :=
      Sum.elim (fun K ↦ badFanEvent P s K.1) (fun X ↦ badSetEvent P s b X.1)
    (∀ i, MeasurableSet (A i)) ∧
      IsEventDependencyDigraph ⟨fun i j ↦ j ∈ J i⟩ A (sampleMeasure P L s ρ) := by
  classical
  let _ := isProbabilityMeasure_sampleMeasure P L hs_pos ρ
  let S : (↥KSet ⊕ ↥XSet) → Set ((P × L) ⊕ Sym2 L) :=
    Sum.elim (fun K ↦ fanCoordSupport P L K.1) (fun X ↦ setCoordSupport P X.1 b)
  let A : (↥KSet ⊕ ↥XSet) → Set (SampleSpace P L s) :=
    Sum.elim (fun K ↦ badFanEvent P s K.1) (fun X ↦ badSetEvent P s b X.1)
  have hA_supp : ∀ i : ↥KSet ⊕ ↥XSet,
      MeasurableSet[TauCeti.Probability.blockSigma (coordFun (P := P) (L := L) (s := s)) (S i)]
        (A i) := fun i ↦ by
    cases i with
    | inl K => exact measurableSet_blockSigma_badFanEvent (hK_clique K)
    | inr X => exact measurableSet_blockSigma_badSetEvent X.1
  refine ⟨fun i ↦
    TauCeti.Probability.blockSigma_le (S i) (fun v _ ↦ measurable_coordFun v) _ (hA_supp i), ?_⟩
  refine isEventDependencyDigraph_of_blockSigma measurable_coordFun
    (iIndepFun_coordFun P L hs_pos ρ) S hA_supp fun i j hne hnd ↦ ?_
  cases i with
  | inl K =>
    cases j with
    | inl K' =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨K', Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne (congrArg Sum.inl h),
          fun hd ↦ hnd (disjoint_fanCoordSupport_of_disjoint hd)⟩, rfl⟩)
    | inr X =>
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨X, Finset.mem_univ _, rfl⟩)
  | inr X =>
    cases j with
    | inl K =>
      exact Finset.mem_union_left _ (Finset.mem_map.mpr
        ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hd ↦ hnd (disjoint_fanCoordSupport_setCoordSupport hd).symm⟩, rfl⟩)
    | inr X' =>
      exact Finset.mem_union_right _ (Finset.mem_map.mpr
        ⟨X', Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg Sum.inr h), Finset.mem_univ _⟩, rfl⟩)

private lemma card_filter_fan_not_disjoint_le {P L : Type*} [Membership P L] [Finite L]
    [DecidableEq L] {s : ℕ} {k : ℝ} (hk_nn : 0 ≤ k)
    (hfan_pair : ∀ l₁ l₂ : L, l₁ ≠ l₂ →
      (Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} : ℝ) ≤ k)
    (KSet : Finset (Finset L)) (hKSet : ∀ F, F ∈ KSet ↔ IsFan P (s + 1) F)
    (K : ↥KSet) :
    ((Finset.univ.filter fun K' : ↥KSet ↦
        K' ≠ K ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K'.1)).card : ℝ) ≤
      ((s + 1).choose 2 : ℝ) * k := by
  classical
  let _ := Fintype.ofFinite L
  let K_nbrs : Finset ↥KSet := Finset.univ.filter fun K' : ↥KSet ↦
    K' ≠ K ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K'.1)
  have hK_card : K.1.card = s + 1 := (isFan_iff.mp ((hKSet K.1).mp K.2)).2.1
  have hsub_card : K_nbrs.card ≤ Nat.card {K' : Finset L //
      IsFan P (s + 1) K' ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K')} := by
    let T_sub : Finset (Finset L) := Finset.univ.filter fun K' : Finset L ↦
      IsFan P (s + 1) K' ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K')
    have hT_eq : Nat.card {K' : Finset L //
        IsFan P (s + 1) K' ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K')} = T_sub.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype T_sub (fun _ ↦ by simp [T_sub])]
    rw [hT_eq]
    refine Finset.card_le_card_of_injOn (Subtype.val : ↥KSet → Finset L) ?_
      Subtype.val_injective.injOn
    intro K' hK'
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hKSet K'.1).mp K'.2,
        (Finset.mem_filter.mp (Finset.mem_coe.mp hK')).2.2⟩)
  have hcount := card_fans_not_disjoint_offDiagSym2_le hk_nn hfan_pair (offDiagSym2 K.1)
  rw [card_offDiagSym2, hK_card] at hcount
  exact (Nat.cast_le.mpr hsub_card).trans hcount

private lemma card_filter_fan_edgeSupport_le {P L : Type*} [Membership P L] [PartialLinear P L]
    [Fintype P] [Finite L] [DecidableEq L] {s b : ℕ}
    (hb1 : 1 ≤ b) {k : ℝ} (hk_nn : 0 ≤ k)
    (hfan_pair : ∀ l₁ l₂ : L, l₁ ≠ l₂ →
      (Nat.card {F : Finset L // IsFan P (s + 1) F ∧ l₁ ∈ F ∧ l₂ ∈ F} : ℝ) ≤ k)
    (KSet : Finset (Finset L)) (hKSet : ∀ F, F ∈ KSet ↔ IsFan P (s + 1) F)
    (X : Finset L) :
    ((Finset.univ.filter fun K : ↥KSet ↦
        ¬ Disjoint (offDiagSym2 K.1) (edgeSupport P X b)).card : ℝ) ≤
      (1 / 2 : ℝ) * b * k * ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ) := by
  classical
  let _ := Fintype.ofFinite L
  let K_nbrs : Finset ↥KSet := Finset.univ.filter fun K : ↥KSet ↦
    ¬ Disjoint (offDiagSym2 K.1) (edgeSupport P X b)
  have hsub_card : K_nbrs.card ≤ Nat.card {K : Finset L //
      IsFan P (s + 1) K ∧ ¬ Disjoint (edgeSupport P X b) (offDiagSym2 K)} := by
    let T_sub : Finset (Finset L) := Finset.univ.filter fun K : Finset L ↦
      IsFan P (s + 1) K ∧ ¬ Disjoint (edgeSupport P X b) (offDiagSym2 K)
    have hT_eq : Nat.card {K : Finset L //
        IsFan P (s + 1) K ∧ ¬ Disjoint (edgeSupport P X b) (offDiagSym2 K)} = T_sub.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype T_sub (fun _ ↦ by simp [T_sub])]
    rw [hT_eq]
    refine Finset.card_le_card_of_injOn (Subtype.val : ↥KSet → Finset L) ?_
      Subtype.val_injective.injOn
    intro K hK
    have hm := (Finset.mem_filter.mp (Finset.mem_coe.mp hK)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hKSet K.1).mp K.2, fun hd ↦ hm hd.symm⟩)
  have hcount := card_fans_not_disjoint_offDiagSym2_le hk_nn hfan_pair (edgeSupport P X b)
  have hE := card_edgeSupport_le (P := P) X hb1
  calc
    (K_nbrs.card : ℝ) ≤ ((edgeSupport P X b).card : ℝ) * k :=
      (Nat.cast_le.mpr hsub_card).trans hcount
    _ ≤ ((1 / 2 : ℝ) * b * ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ)) * k :=
      mul_le_mul_of_nonneg_right hE hk_nn
    _ = (1 / 2 : ℝ) * b * k * ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ) := by ring

/-- **Prime-power Erdős–Rogers upper bound**: for `s ≥ 3`, `a = 2 ^ 10 * s`, and any prime power
`q` satisfying `q ≥ a * Real.log q`, letting `b = ⌈2 ^ (40 * s) * (2 * a * Real.log q)⌉`, we have
`erdosRogers s (q ^ 2 * (q ^ 2 - q + 1)) ≤ 8 * b * q ^ 2`. -/
theorem erdosRogers_le_primePow {s q : ℕ} (hs : 3 ≤ s) (hq : IsPrimePow q)
    (hq_log : ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q ≤ q) :
    erdosRogers s (q ^ 2 * (q ^ 2 - q + 1)) ≤
      8 * Nat.ceil ((2 : ℝ) ^ (40 * s) * (2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q)) * q ^ 2 := by
  classical
  let a : ℕ := 2 ^ 10 * s
  have ha : 128 ≤ a := by dsimp only [a]; omega
  let b : ℕ := Nat.ceil ((2 : ℝ) ^ (40 * s) * (2 * (a : ℝ) * Real.log q))
  change erdosRogers s (q ^ 2 * (q ^ 2 - q + 1)) ≤ 8 * b * q ^ 2
  obtain ⟨P, L, _, _, _, hPL, hL_card, hP_low, hP_high, hL_low, hfan_pair, hconn⟩ :=
    exists_sampledPartialLinearSpace hs ha hq hq_log
  let _ : PartialLinear P L := hPL
  by_cases hlt : Fintype.card L < 8 * b * q ^ 2
  · rw [← hL_card]
    exact (erdosRogers_le_self s (Fintype.card L)).trans hlt.le
  · push Not at hlt
    have hs_pos : 0 < s := by omega
    have hq1 : 1 < q := hq.one_lt
    have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq1)
    let x : ℝ := 2 * (a : ℝ) * Real.log q
    let k : ℝ := x ^ s
    have hx1 : 1 ≤ x := two_mul_a_log_ge_one ha hq
    have hk1 : 1 ≤ k := one_le_pow₀ hx1
    have hk_pos : 0 < k := by linarith
    have hb_ge : (2 : ℝ) ^ (40 * s) * x ≤ b := Nat.le_ceil _
    have hb_ge_pow : 2 ^ (40 * s) ≤ b := by
      exact_mod_cast (le_mul_of_one_le_right (by positivity) hx1).trans hb_ge
    have hb1 : 1 ≤ b := le_trans (Nat.one_le_pow _ _ (by norm_num)) hb_ge_pow
    let ρ : unitInterval :=
      ⟨(8 * (s : ℝ) / b) ^ ((2 : ℝ) / s), rho_mem_unitInterval hs hb_ge_pow⟩
    let _ := isProbabilityMeasure_sampleMeasure P L hs_pos ρ
    let KSet : Finset (Finset L) := Finset.univ.filter (IsFan P (s + 1))
    have hKSet : ∀ F, F ∈ KSet ↔ IsFan P (s + 1) F := fun _ ↦ by simp [KSet]
    let XSet : Finset (Finset L) := (Finset.univ : Finset L).powersetCard (8 * b * q ^ 2)
    let N : ℕ := XSet.card
    have hN_eq : N = (Fintype.card L).choose (8 * b * q ^ 2) := by
      dsimp only [N, XSet]; rw [Finset.card_powersetCard, Finset.card_univ]
    have hN1 : 1 ≤ N := hN_eq ▸ Nat.choose_pos hlt
    have hN_le : N ≤ (q ^ 4).choose (8 * b * q ^ 2) := by
      rw [hN_eq, hL_card]
      refine Nat.choose_le_choose _ ?_
      have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
      calc
        q ^ 2 * (q ^ 2 - q + 1) ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_left _ (by omega)
        _ = q ^ 4 := by ring
    let ι : Type := ↥KSet ⊕ ↥XSet
    let A : ι → Set (SampleSpace P L s) :=
      Sum.elim (fun K ↦ badFanEvent P s K.1) (fun X ↦ badSetEvent P s b X.1)
    let J : ι → Finset ι := Sum.elim
      (fun K ↦ ((Finset.univ.filter fun K' : ↥KSet ↦
        K' ≠ K ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K'.1)).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ : Finset ↥XSet).map ⟨Sum.inr, Sum.inr_injective⟩))
      (fun X ↦ ((Finset.univ.filter fun K : ↥KSet ↦
        ¬ Disjoint (offDiagSym2 K.1) (edgeSupport P X.1 b)).map
          ⟨Sum.inl, Sum.inl_injective⟩) ∪
        (((Finset.univ : Finset ↥XSet).erase X).map ⟨Sum.inr, Sum.inr_injective⟩))
    have hK_clique : ∀ K : ↥KSet, (intersectionGraph P L).IsClique (K.1 : Set L) := fun K ↦
      fun l₁ hl₁ l₂ hl₂ hne ↦
        ⟨hne, (isFan_iff.mp ((hKSet K.1).mp K.2)).2.2.1 l₁ hl₁ l₂ hl₂ hne⟩
    obtain ⟨hA_meas, hD⟩ := isEventDependencyDigraph_fan_set hs_pos ρ KSet XSet hK_clique
    let γ₀ : ℝ := 1 / (64 * (s : ℝ) * b * k)
    let δ₀ : ℝ := 1 / ((N : ℝ) + 1)
    let γ : ι → ℝ := Sum.elim (fun _ ↦ γ₀) (fun _ ↦ δ₀)
    have hγ : ∀ i : ι, 0 ≤ γ i ∧ γ i < 1 := fun i ↦ by
      cases i with
      | inl _ =>
        dsimp only [γ, γ₀, Sum.elim_inl]
        have hs3 : (3 : ℝ) ≤ s := by exact_mod_cast hs
        have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
        have hsb : (3 : ℝ) ≤ (s : ℝ) * b := by nlinarith
        have hden : (1 : ℝ) < 64 * (s : ℝ) * b * k := by nlinarith
        have hden_pos : (0 : ℝ) < 64 * (s : ℝ) * b * k := by linarith
        exact ⟨one_div_nonneg.mpr hden_pos.le, (div_lt_one hden_pos).mpr hden⟩
      | inr _ =>
        dsimp only [γ, δ₀, Sum.elim_inr]
        have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have hden_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
        exact ⟨one_div_nonneg.mpr hden_pos.le, (div_lt_one hden_pos).mpr (by linarith)⟩
    have hdisj_sum : ∀ (A₁ : Finset ↥KSet) (A₂ : Finset ↥XSet),
        Disjoint (A₁.map ⟨Sum.inl, Sum.inl_injective⟩)
          (A₂.map ⟨Sum.inr, Sum.inr_injective⟩) := fun _ _ ↦ by
      rw [Finset.disjoint_left]; intro _ hv₁ hv₂
      rcases Finset.mem_map.mp hv₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hv₂ with ⟨_, _, h⟩; cases h
    have hbound : ∀ i : ι, (sampleMeasure P L s ρ).real (A i) ≤
        γ i * ∏ j ∈ J i, (1 - γ j) := fun i ↦ by
      cases i with
      | inl K =>
        have hK_card : K.1.card = s + 1 := (isFan_iff.mp ((hKSet K.1).mp K.2)).2.1
        rw [show A (Sum.inl K) = badFanEvent P s K.1 from rfl,
          badFanEvent_prob_eq hs_pos ρ (hK_clique K) hK_card]
        let K_nbrs : Finset ↥KSet := Finset.univ.filter fun K' : ↥KSet ↦
          K' ≠ K ∧ ¬ Disjoint (offDiagSym2 K.1) (offDiagSym2 K'.1)
        have hprod_eq : ∏ j ∈ J (Sum.inl K), (1 - γ j) =
            (1 - γ₀) ^ K_nbrs.card * (1 - δ₀) ^ N := by
          simp only [J, Sum.elim_inl]
          rw [Finset.prod_union (hdisj_sum _ _), Finset.prod_map, Finset.prod_map]
          simp only [Function.Embedding.coeFn_mk, γ, Sum.elim_inl, Sum.elim_inr,
            Finset.prod_const, Finset.card_univ, Fintype.card_coe]; rfl
        rw [show γ (Sum.inl K) = γ₀ from rfl, hprod_eq, ← mul_assoc]
        exact lll_first_ineq hs hx1 rfl hb_ge
          (card_filter_fan_not_disjoint_le hk_pos.le hfan_pair KSet hKSet K)
      | inr X =>
        rw [show A (Sum.inr X) = badSetEvent P s b X.1 from rfl]
        let K_nbrs : Finset ↥KSet := Finset.univ.filter fun K : ↥KSet ↦
          ¬ Disjoint (offDiagSym2 K.1) (edgeSupport P X.1 b)
        have hprod_eq : ∏ j ∈ J (Sum.inr X), (1 - γ j) =
            (1 - γ₀) ^ K_nbrs.card * (1 - δ₀) ^ (N - 1) := by
          simp only [J, Sum.elim_inr]
          rw [Finset.prod_union (hdisj_sum _ _), Finset.prod_map, Finset.prod_map]
          have hcard_er : ((Finset.univ : Finset ↥XSet).erase X).card = N - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ X), Finset.card_univ, Fintype.card_coe]
          simp only [Function.Embedding.coeFn_mk, γ, Sum.elim_inl, Sum.elim_inr,
            Finset.prod_const, hcard_er]; rfl
        rw [show γ (Sum.inr X) = δ₀ from rfl, hprod_eq, ← mul_assoc]
        have hsum_gt := card_concurrentLines_sum_gt hb1 ha hq.two_le hP_high hL_low X.1
        rw [(Finset.mem_powersetCard.mp X.2).2] at hsum_gt
        exact (badSetEvent_prob_le hs hb_ge_pow rfl X.1).trans
          (lll_second_ineq hs rfl hb1 hq1 hk1 hN1 hN_le
            (card_filter_fan_edgeSupport_le hb1 hk_pos.le hfan_pair KSet hKSet X.1) hsum_gt)
    obtain ⟨ω, hω⟩ := exists_forall_notMem_of_lovasz_local_lemma hA_meas J (fun i ↦ hD.indep i)
      hγ hbound
    obtain ⟨hcf, hsub⟩ := avoidance_implies_cliqueFree_and_subgraphs hconn
      (fun K hK ↦ hω (Sum.inl ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩⟩))
      (fun X hX ↦ hω (Sum.inr ⟨X, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, hX⟩⟩))
    exact erdosRogers_le_of_exists_graph (by omega : 1 ≤ s) hL_card hcf hsub

end PrimePowerBound

/-! ### 4. Explicit and Asymptotic Erdős–Rogers Bounds -/

section MainTheorem

private lemma a_log_le_of_two_pow_twelve_mul_le {s q : ℕ} (hs : 3 ≤ s)
    (hq_ge : 2 ^ (12 * s) ≤ q) :
    ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q ≤ q := by
  have hq1 : 1 < q := lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hq_ge
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hlog_le : Real.log q ≤ 2 * Real.sqrt q := by
    have h1 : Real.log (Real.sqrt q) ≤ Real.sqrt q - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    rw [Real.log_sqrt hq_pos.le] at h1
    linarith
  have hpow6 : (2 : ℝ) ^ (6 * s) ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by positivity) hq_pos.le, ← pow_mul, show 6 * s * 2 = 12 * s by ring]
    exact_mod_cast hq_ge
  have hcoef : ((2 ^ 10 * s : ℕ) : ℝ) * 2 ≤ (2 : ℝ) ^ (6 * s) := by
    have hs_le : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    have h1 : 2 ^ 10 * s * 2 ≤ 2 ^ 10 * 2 ^ s * 2 := by gcongr
    have h2 : 2 ^ 10 * 2 ^ s * 2 = 2 ^ (s + 11) := by ring
    have h3 : 2 ^ (s + 11) ≤ 2 ^ (6 * s) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast h1.trans (h2 ▸ h3)
  calc
    ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q
      ≤ ((2 ^ 10 * s : ℕ) : ℝ) * (2 * Real.sqrt q) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    _ = (((2 ^ 10 * s : ℕ) : ℝ) * 2) * Real.sqrt q := by ring
    _ ≤ Real.sqrt q * Real.sqrt q := mul_le_mul_of_nonneg_right (hcoef.trans hpow6) hsqrt_pos.le
    _ = q := Real.mul_self_sqrt hq_pos.le

/-- **Explicit Erdős–Rogers upper bound**: for all `s ≥ 3` and `n ≥ 2`,
`erdosRogers s n ≤ 2 ^ (100 * s) * Real.sqrt n * Real.log n`. -/
theorem erdosRogers_le_two_pow_mul_sqrt_mul_log {s n : ℕ} (hs : 3 ≤ s) (hn : 2 ≤ n) :
    (erdosRogers s n : ℝ) ≤ (2 : ℝ) ^ (100 * s) * Real.sqrt n * Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn_gt : (1 / 2 : ℝ) < Real.log n :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  by_cases hn_small : n ≤ 2 ^ (100 * s)
  · have hsqrt_le : Real.sqrt n ≤ (2 : ℝ) ^ (50 * s) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [← pow_mul, show 50 * s * 2 = 100 * s by ring]
      exact_mod_cast hn_small
    have hpow : (2 : ℝ) ^ (50 * s) ≤ (2 : ℝ) ^ (100 * s) * (1 / 2 : ℝ) := by
      have h1 : 2 ^ (50 * s) * 2 = 2 ^ (50 * s + 1) := by ring
      have h2 : 2 ^ (50 * s + 1) ≤ 2 ^ (100 * s) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (2 : ℝ) ^ (50 * s) * 2 ≤ (2 : ℝ) ^ (100 * s) := by exact_mod_cast h1 ▸ h2
      linarith
    have hself : (erdosRogers s n : ℝ) ≤ n := by exact_mod_cast erdosRogers_le_self s n
    calc
      (erdosRogers s n : ℝ) ≤ n := hself
      _ = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      _ ≤ Real.sqrt n * ((2 : ℝ) ^ (100 * s) * (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsqrt_le.trans hpow) hsqrt_pos.le
      _ ≤ Real.sqrt n * ((2 : ℝ) ^ (100 * s) * Real.log n) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlogn_gt.le (by positivity)) hsqrt_pos.le
      _ = (2 : ℝ) ^ (100 * s) * Real.sqrt n * Real.log n := by ring
  · push Not at hn_small
    let m : ℕ := Nat.floor ((2 * (n : ℝ)) ^ (1 / 4 : ℝ))
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    have h12_le_m : 2 ^ (12 * s) ≤ m := by
      have hpow48 : 2 ^ (48 * s) ≤ n :=
        (Nat.pow_le_pow_right (by omega) (by omega : 48 * s ≤ 100 * s)).trans hn_small.le
      have hreal4 : ((2 ^ (12 * s) : ℕ) : ℝ) ^ (4 : ℕ) ≤ 2 * (n : ℝ) := by
        push_cast
        rw [← pow_mul, show 12 * s * 4 = 48 * s by ring]
        have : (2 : ℝ) ^ (48 * s) ≤ n := by exact_mod_cast hpow48
        linarith
      have hrpow := Real.rpow_le_rpow (by positivity) hreal4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hrpow
      norm_num at hrpow
      exact Nat.le_floor (by exact_mod_cast hrpow)
    have hm_ne : m ≠ 0 := by
      have h1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by norm_num)) h12_le_m
      omega
    obtain ⟨q, hq_prime, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm_ne
    have hq_pp : IsPrimePow q := hq_prime.isPrimePow
    have hq12 : 2 ^ (12 * s) ≤ q := h12_le_m.trans hmq.le
    have hq_log : ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q ≤ q :=
      a_log_le_of_two_pow_twelve_mul_le hs hq12
    have hn_le_lines : n ≤ q ^ 2 * (q ^ 2 - q + 1) := by
      have hlt_floor : (2 * (n : ℝ)) ^ (1 / 4 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hm1_le_q : (m : ℝ) + 1 ≤ q := by exact_mod_cast hmq
      have hq_gt : (2 * (n : ℝ)) ^ (1 / 4 : ℝ) < q := hlt_floor.trans_le hm1_le_q
      have hq4_gt : 2 * (n : ℝ) < (q : ℝ) ^ (4 : ℕ) := by
        have hpow := pow_lt_pow_left₀ hq_gt (Real.rpow_nonneg h2n_pos.le _) (by norm_num : 4 ≠ 0)
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2n_pos.le] at hpow
        norm_num at hpow
        exact hpow
      have hq4_nat : 2 * n < q ^ 4 := by exact_mod_cast hq4_gt
      have hpoly : q ^ 4 ≤ 2 * (q ^ 2 * (q ^ 2 - q + 1)) := by
        have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
        have h1 : (q : ℝ) ^ 4 ≤ 2 * ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - q + 1)) := by
          nlinarith [sq_nonneg ((q : ℝ) - 1)]
        have h2 : ((q ^ 4 : ℕ) : ℝ) ≤ ((2 * (q ^ 2 * (q ^ 2 - q + 1)) : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub hq_le]
          exact h1
        exact_mod_cast h2
      omega
    let b : ℕ := Nat.ceil ((2 : ℝ) ^ (40 * s) * (2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q))
    have hero_le : erdosRogers s n ≤ 8 * b * q ^ 2 :=
      (erdosRogers_mono_right (by omega : 1 ≤ s) hn_le_lines).trans
        (erdosRogers_le_primePow hs hq_pp hq_log)
    have hero_real : (erdosRogers s n : ℝ) ≤ 8 * (b : ℝ) * (q : ℝ) ^ 2 := by
      exact_mod_cast hero_le
    have hq_le_rpow : (q : ℝ) ≤ 2 * (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := by
      have hm_le : (m : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
      have hq2m_r : (q : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hq2m
      linarith
    have hq2_le : (q : ℝ) ^ 2 ≤ 8 * Real.sqrt n := by
      have hsq : (q : ℝ) ^ 2 ≤ (2 * (2 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg q) hq_le_rpow 2
      have hpow2 : ((2 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (2 * (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h2n_pos.le, Real.sqrt_eq_rpow]
        norm_num
      have hsqrt2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * Real.sqrt n := by
        rw [Real.sqrt_mul (by norm_num)]
        have hs2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith
      calc
        (q : ℝ) ^ 2 ≤ 4 * ((2 * (n : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
        _ = 4 * Real.sqrt (2 * (n : ℝ)) := by rw [hpow2]
        _ ≤ 4 * (2 * Real.sqrt n) := by linarith
        _ = 8 * Real.sqrt n := by ring
    have hq_le_n : (q : ℝ) ≤ n := by
      have h64 : (64 : ℕ) ≤ n :=
        (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ 100 * s)).trans hn_small.le
      have h8_le_sqrt : (8 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) hn_pos.le]
        exact_mod_cast h64
      have hq2_le_n : (q : ℝ) ^ 2 ≤ n := by
        calc
          (q : ℝ) ^ 2 ≤ 8 * Real.sqrt n := hq2_le
          _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right h8_le_sqrt hsqrt_pos.le
          _ = n := Real.mul_self_sqrt hn_pos.le
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq_prime.one_le
      nlinarith
    have hlog_q_le_n : Real.log q ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hq_prime.pos) hq_le_n
    have hlogq_ge : 1 / 2 ≤ Real.log q := by
      have h2q : (2 : ℝ) ≤ q := by exact_mod_cast hq_prime.two_le
      linarith [Real.log_le_log (by norm_num) h2q]
    have hb_upper : (b : ℝ) ≤
        2 * ((2 : ℝ) ^ (40 * s) * (2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q)) := by
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (40 * s) := one_le_pow₀ (by norm_num)
      have ha1 : (1 : ℝ) ≤ ((2 ^ 10 * s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 ^ 10 * s)
      have h2a : (1 : ℝ) ≤ 2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q := by nlinarith
      have hX_ge1 : 1 ≤ (2 : ℝ) ^ (40 * s) * (2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q) := by
        nlinarith
      have hlt_ceil : (b : ℝ) <
          (2 : ℝ) ^ (40 * s) * (2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have hlogq_nn : 0 ≤ Real.log q := by linarith
    calc
      (erdosRogers s n : ℝ) ≤ 8 * (b : ℝ) * (q : ℝ) ^ 2 := hero_real
      _ ≤ 8 * (2 * ((2 : ℝ) ^ (40 * s) * (2 * ((2 ^ 10 * s : ℕ) : ℝ) * Real.log q))) *
            (8 * Real.sqrt n) := by
          gcongr
      _ = (2 : ℝ) ^ (40 * s + 18) * (s : ℝ) * Real.sqrt n * Real.log q := by
          push_cast
          rw [pow_add]
          ring
      _ ≤ (2 : ℝ) ^ (40 * s + 18) * (2 : ℝ) ^ s * Real.sqrt n * Real.log n := by
          have hs_pow : (s : ℝ) ≤ (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
          gcongr
      _ = (2 : ℝ) ^ (41 * s + 18) * Real.sqrt n * Real.log n := by
          rw [← pow_add, show 40 * s + 18 + s = 41 * s + 18 by ring]
      _ ≤ (2 : ℝ) ^ (100 * s) * Real.sqrt n * Real.log n := by
          have hpow_le : (2 : ℝ) ^ (41 * s + 18) ≤ (2 : ℝ) ^ (100 * s) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr

/-- **Asymptotic Erdős–Rogers upper bound**: for each fixed integer `s ≥ 3`,
`erdosRogers s n = O(Real.sqrt n * Real.log n)` as `n → ∞`. -/
theorem erdosRogers_isBigO {s : ℕ} (hs : 3 ≤ s) :
    (fun n : ℕ ↦ (erdosRogers s n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.sqrt n * Real.log n := by
  refine IsBigO.of_bound ((2 : ℝ) ^ (100 * s)) (Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
  have hlog_nn : 0 ≤ Real.log n :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hsqrt_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (mul_nonneg hsqrt_nn hlog_nn)]
  simpa only [mul_assoc] using erdosRogers_le_two_pow_mul_sqrt_mul_log hs hn

/-- For any finite field quadratic involution `τ` with fixed subfield of size `q`, the classical
Hermitian unital secant count `Nat.card (HermitianUnitalSecant τ) = q ^ 2 * (q ^ 2 - q + 1)` is
never equal to `q ^ 2 * (q ^ 2 + q + 1)`. -/
theorem errata_sec5_hermitianUnital_secant_count_ne {E : Type*} [Field E] [Finite E]
    (τ : E →+* E) [FiniteField.IsQuadraticInvolution τ] :
    Nat.card (HermitianUnitalSecant τ) ≠
      Nat.card (τ.eqLocusField (RingHom.id E)) ^ 2 *
        (Nat.card (τ.eqLocusField (RingHom.id E)) ^ 2 +
          Nat.card (τ.eqLocusField (RingHom.id E)) + 1) := by
  set q := Nat.card (τ.eqLocusField (RingHom.id E))
  have hq1 : 1 < q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField
  have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  rw [natCard_hermitianUnitalSecant τ]
  have hlt : q ^ 2 - q + 1 < q ^ 2 + q + 1 := by omega
  have hq_pos : 0 < q ^ 2 := by positivity
  exact ne_of_lt (Nat.mul_lt_mul_of_pos_left hlt hq_pos)

/-- At `s = 3`, `a = 2 ^ 10 * 3`, and `q = 2 ^ 80` (satisfying `IsPrimePow q` and
`a * log q ≤ q`), the sampled partial linear space `(P, L)` satisfies
`8 * b * q ^ 2 ≤ Fintype.card L`, and on every `8 * b * q ^ 2`-element subset `X ⊆ L` the choice
`γ = 1 / (32 * s * b * k)` with `λ = (1 / 2) * b * k * ∑_{p ∈ P_X} |X_p|` fails the exponential
inequality `exp (-(1 / (32 * s)) * ∑_{p ∈ P_X} |X_p|) ≤ exp (-32 * b * q ^ 2 * log q - 2 * γ * λ)`.
-/
theorem errata_sec5_lll_gamma_step_false :
    let s : ℕ := 3
    let a : ℕ := 2 ^ 10 * s
    let q : ℕ := 2 ^ 80
    let b : ℕ := Nat.ceil ((2 : ℝ) ^ (40 * s) * (2 * (a : ℝ) * Real.log q))
    let k : ℝ := (2 * (a : ℝ) * Real.log q) ^ s
    IsPrimePow q ∧ (a : ℝ) * Real.log q ≤ q ∧
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L) (_ : PartialLinear P L)
      (X : Finset L),
      Fintype.card L = q ^ 2 * (q ^ 2 - q + 1) ∧
      8 * b * q ^ 2 ≤ Fintype.card L ∧
      X.card = 8 * b * q ^ 2 ∧
      ¬ (Real.exp (-(1 / (32 * (s : ℝ))) *
            ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ)) ≤
          Real.exp (-32 * (b : ℝ) * (q : ℝ) ^ 2 * Real.log q -
            2 * (1 / (32 * (s : ℝ) * b * k)) *
              ((1 / 2 : ℝ) * b * k *
                ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ)))) := by
  dsimp only
  have hq : IsPrimePow (2 ^ 80) := Nat.prime_two.isPrimePow.pow (by omega)
  have hq12 : 2 ^ (12 * 3) ≤ 2 ^ 80 := Nat.pow_le_pow_right (by omega) (by omega)
  have hq_log : ((2 ^ 10 * 3 : ℕ) : ℝ) * Real.log (2 ^ 80 : ℕ) ≤ (2 ^ 80 : ℕ) :=
    a_log_le_of_two_pow_twelve_mul_le (le_refl 3) hq12
  refine ⟨hq, hq_log, ?_⟩
  set x : ℝ := (2 : ℝ) ^ (40 * 3) * (2 * ((2 ^ 10 * 3 : ℕ) : ℝ) * Real.log (2 ^ 80 : ℕ))
  set b : ℕ := Nat.ceil x
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : Real.log ((2 ^ 80 : ℕ) : ℝ) = 80 * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring
  have h2a_lt : 2 * ((2 ^ 10 * 3 : ℕ) : ℝ) * Real.log (2 ^ 80 : ℕ) < (2 : ℝ) ^ 19 := by
    rw [hlog_eq]; push_cast; linarith
  have hx_le : x ≤ ((2 ^ 139 : ℕ) : ℝ) := by
    have hmul : x ≤ (2 : ℝ) ^ (40 * 3) * (2 : ℝ) ^ 19 :=
      mul_le_mul_of_nonneg_left h2a_lt.le (by positivity)
    have hpow : (2 : ℝ) ^ (40 * 3) * (2 : ℝ) ^ 19 = ((2 ^ 139 : ℕ) : ℝ) := by
      rw [← pow_add]; norm_num
    exact hmul.trans_eq hpow
  have hb_le : b ≤ 2 ^ 139 := Nat.ceil_le.mpr hx_le
  have hb1 : 1 ≤ b := by
    have hx_pos : 0 < x := by
      dsimp only [x]; rw [hlog_eq]; push_cast; positivity
    exact Nat.ceil_pos.mpr hx_pos
  have h8b_le : 8 * b ≤ (2 ^ 80) ^ 2 - 2 ^ 80 + 1 := by
    have h1 : 8 * b ≤ 2 ^ 142 := by
      calc
        8 * b ≤ 2 ^ 3 * 2 ^ 139 := Nat.mul_le_mul_left 8 hb_le
        _ = 2 ^ 142 := by rw [← pow_add]
    have h2 : 2 ^ 142 ≤ 2 ^ 159 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ 80 ≤ 2 ^ 159 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (2 ^ 80) ^ 2 = 2 ^ 159 + 2 ^ 159 := by
      rw [← pow_mul, show 80 * 2 = 159 + 1 by omega, pow_succ, Nat.mul_two]
    omega
  obtain ⟨P, L, hMem, hFP, hFL, hPL, hL_card, _, _, _, _, _⟩ :=
    exists_sampledPartialLinearSpace (s := 3) (a := 2 ^ 10 * 3) (le_refl 3)
      (by decide) hq hq_log
  have h8bq2_le : 8 * b * (2 ^ 80) ^ 2 ≤ Fintype.card L := by
    rw [hL_card, mul_comm ((2 ^ 80) ^ 2)]
    exact Nat.mul_le_mul_right ((2 ^ 80) ^ 2) h8b_le
  have hpcard : ((Finset.univ : Finset L).powersetCard (8 * b * (2 ^ 80) ^ 2)).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ]
    exact h8bq2_le
  obtain ⟨X, hX⟩ := hpcard
  refine ⟨P, L, hMem, hFP, hFL, hPL, X, hL_card, h8bq2_le, (Finset.mem_powersetCard.mp hX).2, ?_⟩
  rw [not_le, Real.exp_lt_exp]
  set S : ℝ := ∑ p ∈ heavyPoints P X b, ((concurrentLines X p).card : ℝ)
  set k : ℝ := (2 * ((2 ^ 10 * 3 : ℕ) : ℝ) * Real.log (2 ^ 80 : ℕ)) ^ 3
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < k := by
    dsimp only [k]; rw [hlog_eq]; push_cast; positivity
  have hcancel : 2 * (1 / (32 * ((3 : ℕ) : ℝ) * b * k)) * ((1 / 2 : ℝ) * b * k * S) =
      (1 / (32 * ((3 : ℕ) : ℝ))) * S := by
    have hbk_ne : (b : ℝ) * k ≠ 0 := mul_ne_zero hb_pos.ne' hk_pos.ne'
    field_simp
  have hterm_pos : 0 < 32 * (b : ℝ) * ((2 ^ 80 : ℕ) : ℝ) ^ 2 * Real.log (2 ^ 80 : ℕ) := by
    rw [hlog_eq]; push_cast; positivity
  have hsub : -32 * (b : ℝ) * ((2 ^ 80 : ℕ) : ℝ) ^ 2 * Real.log (2 ^ 80 : ℕ) -
      (1 / (32 * ((3 : ℕ) : ℝ))) * S =
      -(1 / (32 * ((3 : ℕ) : ℝ))) * S -
        32 * (b : ℝ) * ((2 ^ 80 : ℕ) : ℝ) ^ 2 * Real.log (2 ^ 80 : ℕ) := by ring
  rw [hcancel, hsub]
  exact sub_lt_self _ hterm_pos

end MainTheorem

end Papers.arxiv_2401_02548
