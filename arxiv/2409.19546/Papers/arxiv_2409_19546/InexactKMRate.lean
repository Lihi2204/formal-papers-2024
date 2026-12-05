module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Blaser, Shangtong Zhang, "Asymptotic
   and Finite Sample Analysis of Nonexpansive Stochastic Approximations with Markovian Noise",
   arXiv:2409.19546 (v1), https://arxiv.org/abs/2409.19546. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19546.Defs

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quantitative Rates for Inexact Krasnoselskii–Mann Iterations and Step-Size Convolution

This module formalizes the Bravo–Cominetti quantitative residual bound for inexact
Krasnoselskii–Mann iterations (`lem:bravo_2.1`, `eq:bravo_2.1`) and its asymptotic fixed-point
convergence in finite-dimensional real normed spaces, together with the step-size convolution
estimate (`lem: bravo combo 2.11 3.1`) for `skmStep b` with `4 / 5 < b ≤ 1`.

## Formalization Notes

* `lem:bravo_2.1` (`icml2025.tex:826`): the hypothesis `‖T z_n - x_0‖ ≤ ζ` is stated in the
  source only for `n ≥ 1`, omitting `n = 0` (`‖T x_0 - x_0‖ ≤ ζ`), which is needed at `i = 0`
  (e.g. `E = ℝ`, `T z = -z`, `z_0 = 1`, `ζ = 1`, `e = 0`, `α_1 = 99/100`, `α_{m+2} = 1/(m+3)` gives
  `|T z_n - z_0| ≤ 1` for all `n ≥ 1` while `|z_1 - T z_1| = 49/25 > 1 ≥ ζ σ(τ_1)`). Our
  non-asymptotic statements include `k = 0` (`∀ j ≤ n, ‖T (z j) - z 0‖ ≤ ζ`); in the asymptotic
  "Moreover" part (`inexactKM_sigmaBound_and_tendsto_fixedPoint`), the explicit `ζ` automatically
  bounds `‖T (z j) - z 0‖ ≤ ζ` for all `j : ℕ` including `j = 0`.
-/

public section

open Filter Finset MeasureTheory PaperLib Set Topology
open scoped BigOperators

namespace Papers.arxiv_2409_19546

/-! ### Fox-and-Hare Dynamic Programming Bounds -/

section FoxAndHareDP

private def fhPureLayer (a : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ × ℝ
  | 0 => fun _ _ ↦ (1, 0)
  | s + 1 => fun i j ↦
      let p := fhPureLayer a s
      let u := if i = 0 then 1 else (1 - a i) * (p (i - 1) j).1 + a i * (p (i - 1) j).2
      let v := if i = j then 0
        else if i < j then (1 - a j) * (p i (j - 1)).2 + a j * (p i (j - 1)).1
        else (1 - a i) * (p j (i - 1)).2 + a i * (p j (i - 1)).1
      (u, v)

private def fhPureU (a : ℕ → ℝ) (i j : ℕ) : ℝ := (fhPureLayer a (i + j) i j).1
private def fhPureV (a : ℕ → ℝ) (i j : ℕ) : ℝ := (fhPureLayer a (i + j) i j).2

private lemma fhPureU_zero (a : ℕ → ℝ) (j : ℕ) : fhPureU a 0 j = 1 := by
  cases j <;> simp [fhPureU, fhPureLayer]

private lemma fhPureU_succ (a : ℕ → ℝ) (i j : ℕ) :
    fhPureU a (i + 1) j = (1 - a (i + 1)) * fhPureU a i j + a (i + 1) * fhPureV a i j := by
  rw [fhPureU, show i + 1 + j = (i + j) + 1 by omega]; simp [fhPureLayer, fhPureU, fhPureV]

private lemma fhPureV_self (a : ℕ → ℝ) (i : ℕ) : fhPureV a i i = 0 := by
  rcases i with _ | m
  · simp [fhPureV, fhPureLayer]
  · rw [fhPureV, show (m + 1) + (m + 1) = (2 * m + 1) + 1 by omega]; simp [fhPureLayer]

private lemma fhPureV_succ_right (a : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) :
    fhPureV a i (j + 1) = (1 - a (j + 1)) * fhPureV a i j + a (j + 1) * fhPureU a i j := by
  rw [fhPureV, show i + (j + 1) = (i + j) + 1 by omega]
  simp [fhPureLayer, show i ≠ j + 1 by omega, show i < j + 1 by omega, fhPureU, fhPureV]

private lemma fhPureV_symm (a : ℕ → ℝ) (i j : ℕ) : fhPureV a i j = fhPureV a j i := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i + j ≠ 0)
    rw [fhPureV, fhPureV, hs, show j + i = s + 1 by omega]
    simp [fhPureLayer, show i ≠ j by omega, hij, show j ≠ i by omega, show ¬j < i by omega]
  · rfl
  · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i + j ≠ 0)
    rw [fhPureV, fhPureV, hs, show j + i = s + 1 by omega]
    simp [fhPureLayer, show i ≠ j by omega, show ¬i < j by omega, show j ≠ i by omega, hji]

private def fhMajU (a : ℕ → ℝ) (k i j : ℕ) : ℝ :=
  if i < k ∧ j < k then 0 else if i < k ∨ j < k then 1
  else 2 * fhPureU (fun m ↦ a (m + k)) (i - k) (j - k)

private def fhMajV (a : ℕ → ℝ) (k i j : ℕ) : ℝ :=
  if i = j then 0 else if i < k ∧ j < k then 0 else if i < k ∨ j < k then 1
  else 2 * fhPureV (fun m ↦ a (m + k)) (i - k) (j - k)

private lemma fhMajV_symm (a : ℕ → ℝ) (k i j : ℕ) : fhMajV a k i j = fhMajV a k j i := by
  simp only [fhMajV, eq_comm, and_comm, or_comm, fhPureV_symm]

private lemma fhMajU_step {a : ℕ → ℝ} {k m j : ℕ} :
    (1 - a (m + 1)) * fhMajU a k m j + a (m + 1) * fhMajV a k m j +
        (if m + 1 = k then 1 else 0) ≤ fhMajU a k (m + 1) j := by
  rcases lt_trichotomy (m + 1) k with hmk | rfl | hkm
  · by_cases hj : j < k
    · by_cases hmj : m = j
      · subst hmj; simp [fhMajU, fhMajV, hmk, show m < k by omega, show m + 1 ≠ k by omega]
      · simp [fhMajU, fhMajV, hmk, hj, hmj, show m < k by omega, show m + 1 ≠ k by omega]
    · simp [fhMajU, fhMajV, hmk, hj, show m < k by omega, show m + 1 ≠ k by omega,
        show m ≠ j by omega]
  · by_cases hj : j < m + 1
    · simp [fhMajU, fhMajV, hj, show m < m + 1 by omega]
    · simp only [fhMajU, fhMajV, hj, show m < m + 1 by omega, show m ≠ j by omega,
        lt_irrefl, false_and, false_or, ↓reduceIte, Nat.sub_self, fhPureU_zero]; norm_num
  · by_cases hj : j < k
    · simp [fhMajU, fhMajV, hj, show ¬m < k by omega, show ¬m + 1 < k by omega,
        show m + 1 ≠ k by omega, show m ≠ j by omega]
    · simp only [fhMajU, fhMajV, hj, show ¬m < k by omega, show ¬m + 1 < k by omega,
        show m + 1 ≠ k by omega, and_self, or_self, ↓reduceIte, add_zero]
      by_cases hmj : m = j
      · subst hmj; simp only [↓reduceIte, mul_zero, show m + 1 - k = (m - k) + 1 by omega,
          fhPureU_succ, show (m - k) + 1 + k = m + 1 by omega, fhPureV_self]
        exact le_of_eq (by ring)
      · simp only [hmj, ↓reduceIte, show m + 1 - k = (m - k) + 1 by omega, fhPureU_succ,
          show (m - k) + 1 + k = m + 1 by omega]
        exact le_of_eq (by ring)

private lemma fhMajV_step {a : ℕ → ℝ} {k i m : ℕ} (him : i ≤ m) :
    (1 - a (m + 1)) * fhMajV a k i m + a (m + 1) * fhMajU a k i m +
        (if m + 1 = k then 1 else 0) ≤ fhMajV a k i (m + 1) := by
  rcases lt_trichotomy (m + 1) k with hmk | rfl | hkm
  · by_cases him' : i = m <;>
      simp [fhMajU, fhMajV, him', hmk, show i < k by omega, show m < k by omega,
        show i ≠ m + 1 by omega, show m + 1 ≠ k by omega]
  · by_cases him' : i = m <;>
      simp [fhMajU, fhMajV, him', show i < m + 1 by omega, show m < m + 1 by omega,
        show i ≠ m + 1 by omega]
  · by_cases hi : i < k
    · simp [fhMajU, fhMajV, hi, show ¬m < k by omega, show ¬m + 1 < k by omega,
        show m + 1 ≠ k by omega, show i ≠ m + 1 by omega, show i ≠ m by omega]
    · simp only [fhMajU, fhMajV, hi, show ¬m < k by omega, show ¬m + 1 < k by omega,
        show m + 1 ≠ k by omega, show i ≠ m + 1 by omega, and_self, or_self, ↓reduceIte,
        add_zero]
      by_cases him' : i = m
      · subst him'; simp only [↓reduceIte, mul_zero, show i + 1 - k = (i - k) + 1 by omega,
          fhPureV_succ_right _ le_rfl, show (i - k) + 1 + k = i + 1 by omega, fhPureV_self]
        exact le_of_eq (by ring)
      · simp only [him', ↓reduceIte, show m + 1 - k = (m - k) + 1 by omega,
          fhPureV_succ_right _ (by omega : i - k ≤ m - k),
          show (m - k) + 1 + k = m + 1 by omega]
        exact le_of_eq (by ring)

private lemma norm_convex_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x y d : E) :
    ‖(1 - c) • x + c • y + d‖ ≤ (1 - c) * ‖x‖ + c * ‖y‖ + ‖d‖ :=
  ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc1),
      Real.norm_of_nonneg hc0])

private lemma fh_step_combine {c ζ A B A' : ℝ} {S : Finset ℕ} {w X Y M' : ℕ → ℝ} {m0 : ℕ}
    (hw : ∀ k ∈ S, 0 ≤ w k) (hm0 : m0 ∈ S) (hA : A' = (1 - c) * A + c * B)
    (hX : ∀ k ∈ S, (1 - c) * X k + c * Y k + (if m0 = k then 1 else 0) ≤ M' k)
    {h1 : ℝ} (hh1 : h1 ≤ (1 - c) * (ζ * A + ∑ k ∈ S, w k * X k) +
      c * (ζ * B + ∑ k ∈ S, w k * Y k) + w m0) :
    h1 ≤ ζ * A' + ∑ k ∈ S, w k * M' k := by
  have heq : w m0 = ∑ k ∈ S, w k * (if m0 = k then 1 else 0) := by simp [hm0]
  have hs : (1 - c) * ∑ k ∈ S, w k * X k + c * ∑ k ∈ S, w k * Y k +
      ∑ k ∈ S, w k * (if m0 = k then 1 else 0) =
      ∑ k ∈ S, w k * ((1 - c) * X k + c * Y k + (if m0 = k then 1 else 0)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq] at hh1
  calc h1 ≤ ζ * ((1 - c) * A + c * B) + ((1 - c) * ∑ k ∈ S, w k * X k +
          c * ∑ k ∈ S, w k * Y k + ∑ k ∈ S, w k * (if m0 = k then 1 else 0)) := by linarith
    _ = ζ * A' + ∑ k ∈ S, w k * ((1 - c) * X k + c * Y k + (if m0 = k then 1 else 0)) := by
        rw [hA, hs]
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦
        mul_le_mul_of_nonneg_left (hX k hk) (hw k hk))

private lemma fh_norm_domination {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {a : ℕ → ℝ} {e z : ℕ → E} {n : ℕ} {ζ : ℝ}
    (ha0 : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ a k) (ha1 : ∀ k, 1 ≤ k → k ≤ n → a k ≤ 1)
    (hstep : ∀ k, z (k + 1) = z k + a (k + 1) • (T (z k) - z k + e (k + 1)))
    (hζ : ∀ j ≤ n, ‖T (z j) - z 0‖ ≤ ζ) :
    ∀ s i j, i + j = s → i ≤ n → j ≤ n →
      ‖z i - T (z j)‖ ≤
          ζ * fhPureU a i j + ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajU a k i j ∧
        ‖z i - z j‖ ≤
          ζ * fhPureV a i j + ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajV a k i j := by
  have hw : ∀ k ∈ Finset.Icc 1 n, 0 ≤ a k * ‖e k‖ := fun k hk ↦
    mul_nonneg (ha0 k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2) (norm_nonneg _)
  have hV_step : ∀ {p m}, p ≤ m → m + 1 ≤ n →
      ‖z p - T (z m)‖ ≤
        ζ * fhPureU a p m + ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajU a k p m →
      ‖z p - z m‖ ≤
        ζ * fhPureV a p m + ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajV a k p m →
      ‖z p - z (m + 1)‖ ≤
        ζ * fhPureV a p (m + 1) + ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajV a k p (m + 1) := by
    intro p m hpm hmn ihU ihV
    have hvec : z p - z (m + 1) = (1 - a (m + 1)) • (z p - z m) +
        a (m + 1) • (z p - T (z m)) + (-a (m + 1)) • e (m + 1) := by
      rw [hstep m]; simp only [sub_smul, one_smul, smul_add, smul_sub, neg_smul]; abel
    have h0 := ha0 (m + 1) (Nat.succ_pos m) hmn; have h1 := ha1 (m + 1) (Nat.succ_pos m) hmn
    refine fh_step_combine hw (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hmn⟩)
      (fhPureV_succ_right a hpm) (fun k _ ↦ fhMajV_step hpm) ?_
    rw [hvec]; refine (norm_convex_add_le h0 h1 _ _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h0]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ihV (sub_nonneg.mpr h1))
      (mul_le_mul_of_nonneg_left ihU h0)) le_rfl
  intro s; induction s with
  | zero =>
      intro i j hij _ _; obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      rw [fhPureU_zero, fhPureV_self, sub_self, norm_zero, norm_sub_rev]
      have hU0 : ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajU a k 0 0 = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [fhMajU]; simp [show 0 < k by have := (Finset.mem_Icc.mp hk).1; omega]
      have hV0 : ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajV a k 0 0 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [fhMajV]
      rw [hU0, hV0]; exact ⟨by simpa using hζ 0 (Nat.zero_le n), by simp⟩
  | succ s ih =>
      intro i j hij hin hjn; refine ⟨?_, ?_⟩
      · rcases i with _ | m
        · have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 n, a k * ‖e k‖ * fhMajU a k 0 j :=
            Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (by
              have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
              simp [fhMajU, hk1]; split_ifs <;> norm_num)
          rw [fhPureU_zero, mul_one, norm_sub_rev]; linarith [hζ j hjn]
        · obtain ⟨ihU, ihV⟩ := ih m j (by omega) (by omega) hjn
          have hvec : z (m + 1) - T (z j) = (1 - a (m + 1)) • (z m - T (z j)) +
              a (m + 1) • (T (z m) - T (z j)) + a (m + 1) • e (m + 1) := by
            rw [hstep m]; simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
          have h0 := ha0 (m + 1) (Nat.succ_pos m) hin
          have h1 := ha1 (m + 1) (Nat.succ_pos m) hin
          refine fh_step_combine hw (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hin⟩)
            (fhPureU_succ a m j) (fun k _ ↦ fhMajU_step) ?_
          rw [hvec]; refine (norm_convex_add_le h0 h1 _ _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg h0]
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ihU (sub_nonneg.mpr h1))
            (mul_le_mul_of_nonneg_left ((hT (z m) (z j)).trans ihV) h0)) le_rfl
      · rcases lt_trichotomy i j with _ | rfl | _
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          obtain ⟨ihU, ihV⟩ := ih i m (by omega) hin (by omega)
          exact hV_step (by omega) hjn ihU ihV
        · rw [fhPureV_self, mul_zero, zero_add, sub_self, norm_zero]
          exact Finset.sum_nonneg fun k _ ↦ by simp [fhMajV]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
          obtain ⟨ihU, ihV⟩ := ih j m (by omega) hjn (by omega)
          rw [fhPureV_symm, norm_sub_rev]
          simpa [fhMajV_symm] using hV_step (by omega) hin ihU ihV

end FoxAndHareDP

/-! ### Finite Bernoulli Coupling and 1D Lazy Random Walk -/

section BernoulliCoupling

private def bernWeight {n : ℕ} (a : ℕ → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ r : Fin n, if x r then a (r.1 + 1) else 1 - a (r.1 + 1)

private def sumBern (n : ℕ) (a : ℕ → ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, bernWeight a x * f x

private lemma sumBern_const (n : ℕ) (a : ℕ → ℝ) (c : ℝ) : sumBern n a (fun _ ↦ c) = c := by
  have h1 : ∑ x : Fin n → Bool, bernWeight a x = 1 := by
    have hp : ∏ r : Fin n, ∑ b : Bool, (if b then a (r.1 + 1) else 1 - a (r.1 + 1)) =
        ∑ x : Fin n → Bool, bernWeight a x := by
      simpa [bernWeight] using Fintype.prod_sum
        (fun (r : Fin n) (b : Bool) ↦ if b then a (r.1 + 1) else 1 - a (r.1 + 1))
    rw [← hp]; exact Finset.prod_eq_one fun r _ ↦ by rw [Fintype.sum_bool]; simp
  rw [sumBern, ← Finset.sum_mul, h1, one_mul]

private lemma sumBern_split {n : ℕ} (a : ℕ → ℝ) (k : Fin n) (f : (Fin n → Bool) → ℝ) :
    sumBern n a f =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x k = false),
        (∏ r ∈ Finset.univ.erase k, if x r then a (r.1 + 1) else 1 - a (r.1 + 1)) *
          (a (k.1 + 1) * f (Function.update x k true) + (1 - a (k.1 + 1)) * f x) := by
  let wE : (Fin n → Bool) → ℝ := fun x ↦
    ∏ r ∈ Finset.univ.erase k, if x r then a (r.1 + 1) else 1 - a (r.1 + 1)
  have hwE : ∀ x val, wE (Function.update x k val) = wE x := fun x val ↦
    Finset.prod_congr rfl fun r hr ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have bw : ∀ x, bernWeight a x = (if x k then a (k.1 + 1) else 1 - a (k.1 + 1)) * wE x :=
    fun x ↦ by rw [bernWeight, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  let Sf := Finset.univ.filter (fun x : Fin n → Bool ↦ x k = false)
  have hsf : Sf = Finset.univ.filter (fun x : Fin n → Bool ↦ ¬x k = true) := by ext; simp [Sf]
  rw [sumBern, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Fin n → Bool ↦ x k = true), ← hsf]
  have hst : ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ x k = true),
        bernWeight a x * f x =
      ∑ x ∈ Sf, wE x * (a (k.1 + 1) * f (Function.update x k true)) :=
    Finset.sum_bij (fun x _ ↦ Function.update x k false)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        ext r; rcases eq_or_ne r k with rfl | hrk
        · rw [(Finset.mem_filter.mp hx₁).2, (Finset.mem_filter.mp hx₂).2]
        · simpa [Function.update_of_ne hrk] using congrFun heq r)
      (fun y hy ↦ ⟨Function.update y k true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        by ext r; rcases eq_or_ne r k with rfl | hrk
           · simp [(Finset.mem_filter.mp hy).2]
           · simp [Function.update_of_ne hrk]⟩)
      (fun x hx ↦ by
        have hxt : x k = true := (Finset.mem_filter.mp hx).2
        have hupd : Function.update (Function.update x k false) k true = x := by
          ext r; rcases eq_or_ne r k with rfl | hrk <;>
            simp [Function.update_of_ne, *]
        rw [bw x, hxt]; simp only [↓reduceIte]; rw [← hwE x false, hupd]; ring)
  have hsf_sum : ∑ x ∈ Sf, bernWeight a x * f x =
      ∑ x ∈ Sf, wE x * ((1 - a (k.1 + 1)) * f x) :=
    Finset.sum_congr rfl fun x hx ↦ by
      rw [bw x, (Finset.mem_filter.mp hx).2]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  rw [hst, hsf_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sumBern_cond {n : ℕ} (a : ℕ → ℝ) (k : Fin n) (g₀ g₁ : (Fin n → Bool) → ℝ)
    (hg₀ : ∀ x val, g₀ (Function.update x k val) = g₀ x)
    (hg₁ : ∀ x val, g₁ (Function.update x k val) = g₁ x) :
    sumBern n a (fun x ↦ if x k then g₁ x else g₀ x) =
      a (k.1 + 1) * sumBern n a g₁ + (1 - a (k.1 + 1)) * sumBern n a g₀ := by
  rw [sumBern_split a k, sumBern_split a k g₁, sumBern_split a k g₀,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxf : x k = false := (Finset.mem_filter.mp hx).2
  simp only [Function.update_self, ↓reduceIte, hxf, Bool.false_eq_true, hg₁, hg₀]; ring

private lemma sumBern_ite_fst {n : ℕ} (a : ℕ → ℝ) (k : Fin n)
    (F g₁ g₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hg₁ : ∀ b bp val, g₁ (Function.update b k val) bp = g₁ b bp)
    (hg₀ : ∀ b bp val, g₀ (Function.update b k val) bp = g₀ b bp)
    (hF : ∀ b bp, F b bp = if b k then g₁ b bp else g₀ b bp) :
    sumBern n a (fun b ↦ sumBern n a (F b)) =
      a (k.1 + 1) * sumBern n a (fun b ↦ sumBern n a (g₁ b)) +
        (1 - a (k.1 + 1)) * sumBern n a (fun b ↦ sumBern n a (g₀ b)) := by
  have hin : sumBern n a (fun b ↦ sumBern n a (F b)) =
      sumBern n a (fun b ↦ if b k then sumBern n a (g₁ b) else sumBern n a (g₀ b)) := by
    simp only [sumBern]; refine Finset.sum_congr rfl fun b _ ↦ congrArg (bernWeight a b * ·) ?_
    cases hbk : b k <;> exact Finset.sum_congr rfl fun bp _ ↦ by simp [hF b bp, hbk]
  rw [hin]; exact sumBern_cond a k _ _
    (fun b val ↦ Finset.sum_congr rfl fun bp _ ↦ by rw [hg₀ b bp val])
    (fun b val ↦ Finset.sum_congr rfl fun bp _ ↦ by rw [hg₁ b bp val])

private lemma sumBern_ite_snd {n : ℕ} (a : ℕ → ℝ) (k : Fin n)
    (F g₁ g₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hg₁ : ∀ b bp val, g₁ b (Function.update bp k val) = g₁ b bp)
    (hg₀ : ∀ b bp val, g₀ b (Function.update bp k val) = g₀ b bp)
    (hF : ∀ b bp, F b bp = if bp k then g₁ b bp else g₀ b bp) :
    sumBern n a (fun b ↦ sumBern n a (F b)) =
      a (k.1 + 1) * sumBern n a (fun b ↦ sumBern n a (g₁ b)) +
        (1 - a (k.1 + 1)) * sumBern n a (fun b ↦ sumBern n a (g₀ b)) := by
  have hlin : ∀ c₁ c₂ (f₁ f₂ : (Fin n → Bool) → ℝ),
      sumBern n a (fun x ↦ c₁ * f₁ x + c₂ * f₂ x) = c₁ * sumBern n a f₁ + c₂ * sumBern n a f₂ :=
    fun c₁ c₂ f₁ f₂ ↦ by
      simp only [sumBern, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hin : sumBern n a (fun b ↦ sumBern n a (F b)) = sumBern n a (fun b ↦
      a (k.1 + 1) * sumBern n a (g₁ b) + (1 - a (k.1 + 1)) * sumBern n a (g₀ b)) := by
    simp only [sumBern]; refine Finset.sum_congr rfl fun b _ ↦ congrArg (bernWeight a b * ·) ?_
    rw [show (∑ bp, bernWeight a bp * F b bp) =
        ∑ bp, bernWeight a bp * (if bp k then g₁ b bp else g₀ b bp) from
      Finset.sum_congr rfl fun bp _ ↦ by rw [hF b bp]]
    exact sumBern_cond a k _ _ (hg₀ b) (hg₁ b)
  rw [hin, hlin]

private def bitAt {n : ℕ} (x : Fin n → Bool) (s : ℕ) : Bool :=
  if h : s < n then x ⟨s, h⟩ else false

private def cntBits {n : ℕ} (x : Fin n → Bool) (r j : ℕ) : ℕ :=
  ∑ s ∈ Finset.Ico r j, if bitAt x s then 1 else 0

private lemma cntBits_succ {n : ℕ} (x : Fin n → Bool) {r j : ℕ} (hrj : r ≤ j) :
    cntBits x r (j + 1) = cntBits x r j + if bitAt x j then 1 else 0 := by
  have hIco : Finset.Ico r (j + 1) = insert j (Finset.Ico r j) := by
    ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [cntBits, hIco, Finset.sum_insert (by simp), cntBits, add_comm]

private lemma cntBits_succ_self {n : ℕ} (x : Fin n → Bool) (m : ℕ) :
    cntBits x m (m + 1) = if bitAt x m then 1 else 0 := by
  rw [cntBits_succ _ le_rfl, show cntBits x m m = 0 by simp [cntBits], zero_add]

private lemma cntBits_update_of_le {n : ℕ} (x : Fin n → Bool) {k : Fin n} (val : Bool)
    {r j : ℕ} (hjk : j ≤ k.1) : cntBits (Function.update x k val) r j = cntBits x r j := by
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsj : s ≠ k.1 := by have := (Finset.mem_Ico.mp hs).2; omega
  by_cases h : s < n
  · simp [bitAt, h, show (⟨s, h⟩ : Fin n) ≠ k from fun e ↦ hsj (congrArg Fin.val e)]
  · simp [bitAt, h]

private def evU {n : ℕ} (b bp : Fin n → Bool) (i j : ℕ) : Prop :=
  ∀ r < i, cntBits b r i ≤ cntBits bp r j

private def evV {n : ℕ} (b bp : Fin n → Bool) (i j : ℕ) : Prop :=
  ∀ r ≤ i, cntBits b r i + 1 ≤ cntBits bp r j

private def indProp (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

private lemma indProp_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    indProp P = indProp Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp_all [indProp]

private lemma fh_eq_sumBern (n : ℕ) (a : ℕ → ℝ) :
    ∀ s i j, i ≤ j → j ≤ n → i + j = s →
      fhPureU a i j = sumBern n a (fun b ↦
        sumBern n a (fun bp ↦ by classical exact indProp (evU b bp i j))) ∧
      fhPureV a i j = sumBern n a (fun b ↦
        sumBern n a (fun bp ↦ by classical exact indProp (evV b bp i j))) := by
  classical
  intro s; induction s with
  | zero =>
      intro i j _ _ hij; obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
      have hu : ∀ b bp : Fin n → Bool, evU b bp 0 0 := fun _ _ _ hr ↦ by omega
      have hv : ∀ b bp : Fin n → Bool, ¬evV b bp 0 0 := fun b bp h ↦ by
        have := h 0 le_rfl; simp [cntBits] at this
      rw [fhPureU_zero, fhPureV_self]; simp [indProp, hu, hv, sumBern_const]
  | succ s ih =>
      intro i j hij hjn his; refine ⟨?_, ?_⟩
      · rcases i with _ | m
        · have htr : ∀ b bp : Fin n → Bool, evU b bp 0 j := fun _ _ _ hr ↦ by omega
          rw [fhPureU_zero]; simp [indProp, htr, sumBern_const]
        · obtain ⟨ihu, ihv⟩ := ih m j (by omega) hjn (by omega)
          let k : Fin n := ⟨m, by omega⟩
          have heqv : ∀ b bp : Fin n → Bool, indProp (evU b bp (m + 1) j) =
              if b k then indProp (evV b bp m j) else indProp (evU b bp m j) := fun b bp ↦ by
            have hbit : bitAt b m = b k := by simp [bitAt, k, show m < n by omega]
            cases hbk : b k
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine indProp_congr ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
              · simpa [cntBits_succ _ hr.le, hbit, hbk] using h r (Nat.lt_succ_of_lt hr)
              · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrm
                · simp [cntBits_succ_self, hbit, hbk]
                · simpa [cntBits_succ _ hrm.le, hbit, hbk] using h r hrm
            · simp only [↓reduceIte]; refine indProp_congr ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
              · have hm0 : cntBits b m m = 0 := by simp [cntBits]
                rcases eq_or_lt_of_le hr with hr_eq | hrm
                · have h1 := h m (Nat.lt_succ_self m)
                  simp only [cntBits_succ_self, hbit, hbk, ↓reduceIte] at h1
                  simpa [hr_eq, hm0] using h1
                · simpa [cntBits_succ _ hrm.le, hbit, hbk] using h r (Nat.lt_succ_of_lt hrm)
              · have hm0 : cntBits b m m = 0 := by simp [cntBits]
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with hr_eq | hrm
                · have h1 := h m le_rfl
                  simp only [hm0, zero_add] at h1
                  simpa [hr_eq, cntBits_succ_self, hbit, hbk] using h1
                · simpa [cntBits_succ _ hrm.le, hbit, hbk] using h r hrm.le
          have hcu : ∀ (b : Fin n → Bool) val r,
              cntBits (Function.update b k val) r m = cntBits b r m :=
            fun b val r ↦ cntBits_update_of_le b val le_rfl
          rw [sumBern_ite_fst a k _ (fun b bp ↦ indProp (evV b bp m j))
            (fun b bp ↦ indProp (evU b bp m j))
            (fun b bp val ↦ indProp_congr (by simp only [evV, hcu]))
            (fun b bp val ↦ indProp_congr (by simp only [evU, hcu])) heqv,
            ← ihv, ← ihu, fhPureU_succ]; dsimp only [k]; ring
      · rcases eq_or_lt_of_le hij with rfl | _
        · have hfl : ∀ b bp : Fin n → Bool, ¬evV b bp i i := fun b bp h ↦ by
            have := h i le_rfl; simp [cntBits] at this
          rw [fhPureV_self]; simp [indProp, hfl, sumBern_const]
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
          have him : i ≤ m := by omega
          obtain ⟨ihu, ihv⟩ := ih i m him (by omega) (by omega)
          let k : Fin n := ⟨m, by omega⟩
          have heqv : ∀ b bp : Fin n → Bool, indProp (evV b bp i (m + 1)) =
              if bp k then indProp (evU b bp i m) else indProp (evV b bp i m) := fun b bp ↦ by
            have hbit : bitAt bp m = bp k := by simp [bitAt, k, show m < n by omega]
            cases hbk : bp k
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine indProp_congr ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩ <;>
                simpa [cntBits_succ _ (hr.trans him), hbit, hbk] using h r hr
            · simp only [↓reduceIte]; refine indProp_congr ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
              · have := h r hr.le
                rw [cntBits_succ _ (hr.le.trans him), hbit, hbk] at this; simp at this; omega
              · rcases eq_or_lt_of_le hr with rfl | hri
                · have hbr : cntBits b r r = 0 := by simp [cntBits]
                  rw [hbr, cntBits_succ _ him, hbit, hbk]; simp
                · rw [cntBits_succ _ (hr.trans him), hbit, hbk]
                  simp only [↓reduceIte, add_le_add_iff_right]; exact h r hri
          have hcu : ∀ (bp : Fin n → Bool) val r,
              cntBits (Function.update bp k val) r m = cntBits bp r m :=
            fun bp val r ↦ cntBits_update_of_le bp val le_rfl
          rw [sumBern_ite_snd a k _ (fun b bp ↦ indProp (evU b bp i m))
            (fun b bp ↦ indProp (evV b bp i m))
            (fun b bp val ↦ indProp_congr (by simp only [evU, hcu]))
            (fun b bp val ↦ indProp_congr (by simp only [evV, hcu])) heqv,
            ← ihu, ← ihv, fhPureV_succ_right _ him]; dsimp only [k]; ring

private def walkSurvDP (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m + 1, d =>
      let p := a (m + 1) * (1 - a (m + 1))
      (1 - 2 * p) * walkSurvDP a m d + p * walkSurvDP a m (d + 1) +
        p * (if d = 0 then 0 else walkSurvDP a m (d - 1))

private def balSurv {n : ℕ} (b bp : Fin n → Bool) (m d : ℕ) : Prop :=
  ∀ r < m, cntBits b r m ≤ d + cntBits bp r m

private lemma balSurv_succ_iff {n : ℕ} (b bp : Fin n → Bool) (m d : ℕ) :
    balSurv b bp (m + 1) d ↔
      if bitAt b m then (if bitAt bp m then balSurv b bp m d
        else 0 < d ∧ balSurv b bp m (d - 1))
      else (if bitAt bp m then balSurv b bp m (d + 1) else balSurv b bp m d) := by
  have hgen : balSurv b bp (m + 1) d ↔
      ((if bitAt b m then 1 else 0) ≤ d + (if bitAt bp m then 1 else 0) ∧
        ∀ r < m, cntBits b r m + (if bitAt b m then 1 else 0) ≤
          d + (cntBits bp r m + (if bitAt bp m then 1 else 0))) := by
    refine ⟨fun h ↦ ⟨?_, fun r hr ↦ ?_⟩, fun ⟨h0, h⟩ r hr ↦ ?_⟩
    · simpa [cntBits_succ_self] using h m (Nat.lt_succ_self m)
    · simpa [cntBits_succ _ hr.le] using h r (Nat.lt_succ_of_lt hr)
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with rfl | hrm
      · simpa [cntBits_succ_self] using h0
      · simpa [cntBits_succ _ hrm.le] using h r hrm
  rw [hgen]; cases hb : bitAt b m <;> cases hbp : bitAt bp m <;>
    simp only [Bool.false_eq_true, ↓reduceIte, balSurv]
  · simp
  · simp only [zero_le, true_and]; exact forall₂_congr fun _ _ ↦ by omega
  · simp only [add_zero]; refine ⟨fun ⟨h0, h⟩ ↦ ⟨by omega, fun r hr ↦ ?_⟩,
      fun ⟨hd, h⟩ ↦ ⟨by omega, fun r hr ↦ ?_⟩⟩ <;> have := h r hr <;> omega
  · refine ⟨fun ⟨_, h⟩ r hr ↦ ?_, fun h ↦ ⟨by omega, fun r hr ↦ ?_⟩⟩ <;>
      have := h r hr <;> omega

private lemma walkSurvDP_eq_sumBern (n : ℕ) (a : ℕ → ℝ) :
    ∀ m ≤ n, ∀ d, walkSurvDP a m d = sumBern n a (fun b ↦
      sumBern n a (fun bp ↦ by classical exact indProp (balSurv b bp m d))) := by
  classical
  intro m; induction m with
  | zero =>
      intro _ d; have htr : ∀ b bp : Fin n → Bool, balSurv b bp 0 d := fun _ _ _ hr ↦ by omega
      simp [walkSurvDP, indProp, htr, sumBern_const]
  | succ m ih =>
      intro hm d; let k : Fin n := ⟨m, by omega⟩; have hm_le : m ≤ n := by omega
      have hc : ∀ (x : Fin n → Bool) val r,
          cntBits (Function.update x k val) r m = cntBits x r m :=
        fun x val r ↦ cntBits_update_of_le x val le_rfl
      have hind_b : ∀ d' b bp val,
          indProp (balSurv (Function.update b k val) bp m d') = indProp (balSurv b bp m d') :=
        fun d' b bp val ↦ indProp_congr (by simp only [balSurv, hc])
      have hind_bp : ∀ d' b bp val,
          indProp (balSurv b (Function.update bp k val) m d') = indProp (balSurv b bp m d') :=
        fun d' b bp val ↦ indProp_congr (by simp only [balSurv, hc])
      have hrew : ∀ b bp : Fin n → Bool, indProp (balSurv b bp (m + 1) d) =
          if b k then (if bp k then indProp (balSurv b bp m d)
            else if d = 0 then 0 else indProp (balSurv b bp m (d - 1)))
          else (if bp k then indProp (balSurv b bp m (d + 1))
            else indProp (balSurv b bp m d)) := fun b bp ↦ by
        have hs := balSurv_succ_iff b bp m d
        have hb1 : bitAt b m = b k := by simp [bitAt, k, show m < n by omega]
        have hb2 : bitAt bp m = bp k := by simp [bitAt, k, show m < n by omega]
        rw [hb1, hb2] at hs; rw [indProp_congr hs]
        cases hbk : b k <;> cases hbpk : bp k <;> simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hd : d = 0 <;> simp [hd, Nat.pos_iff_ne_zero, indProp]
      rw [sumBern_ite_fst a k _ _ _
        (fun b bp val ↦ by by_cases h : bp k <;> by_cases hd : d = 0 <;> simp [h, hd, hind_b])
        (fun b bp val ↦ by by_cases h : bp k <;> simp [h, hind_b]) hrew]
      have ht1 : sumBern n a (fun b ↦ sumBern n a fun bp ↦
          if bp k then indProp (balSurv b bp m d)
          else if d = 0 then 0 else indProp (balSurv b bp m (d - 1))) =
          a (m + 1) * walkSurvDP a m d +
            (1 - a (m + 1)) * (if d = 0 then 0 else walkSurvDP a m (d - 1)) := by
        rw [sumBern_ite_snd a k _ _ _ (fun b bp val ↦ hind_bp d b bp val)
          (fun b bp val ↦ by by_cases hd : d = 0 <;> simp [hd, hind_bp]) (fun _ _ ↦ rfl),
          ← ih hm_le d]
        dsimp only [k]; by_cases hd : d = 0
        · simp [hd, sumBern_const]
        · simp only [hd, ↓reduceIte, ← ih hm_le (d - 1)]
      have ht2 : sumBern n a (fun b ↦ sumBern n a fun bp ↦
          if bp k then indProp (balSurv b bp m (d + 1)) else indProp (balSurv b bp m d)) =
          a (m + 1) * walkSurvDP a m (d + 1) + (1 - a (m + 1)) * walkSurvDP a m d := by
        rw [sumBern_ite_snd a k _ _ _ (fun b bp val ↦ hind_bp (d + 1) b bp val)
          (fun b bp val ↦ hind_bp d b bp val) (fun _ _ ↦ rfl),
          ← ih hm_le (d + 1), ← ih hm_le d]
      rw [ht1, ht2, walkSurvDP]; by_cases hd : d = 0 <;> simp [hd] <;> ring

private lemma fhPureU_eq_walkSurvDP (a : ℕ → ℝ) (n : ℕ) :
    fhPureU a n n = walkSurvDP a n 0 := by
  classical
  rw [(fh_eq_sumBern n a (n + n) n n le_rfl le_rfl rfl).1, walkSurvDP_eq_sumBern n a n le_rfl 0]
  exact Finset.sum_congr rfl fun b _ ↦ congrArg (bernWeight a b * ·) (Finset.sum_congr rfl
    fun bp _ ↦ congrArg (bernWeight a bp * ·)
      (indProp_congr (by simp only [evU, balSurv, zero_add])))

end BernoulliCoupling

/-! ### Spectral Representation and Gaussian Bound for `walkSurvDP` -/

section SpectralBound

private noncomputable def specK (d : ℕ) (x : ℝ) : ℝ :=
  (2 / Real.pi) * Real.cos x *
    ∑ j ∈ Finset.range (d + 1), 2 * Real.cos ((2 * (j : ℝ) + 1) * x)

private lemma continuous_specK (d : ℕ) : Continuous (specK d) := by unfold specK; fun_prop

private lemma specK_zero (x : ℝ) : specK 0 x = (4 / Real.pi) * Real.cos x ^ 2 := by
  simp [specK]; ring

private lemma specK_mul_sin (d : ℕ) (x : ℝ) :
    specK d x * Real.sin x =
      (2 / Real.pi) * Real.cos x * Real.sin (2 * ((d : ℝ) + 1) * x) := by
  have hterm : ∀ j : ℕ, 2 * Real.cos ((2 * (j : ℝ) + 1) * x) * Real.sin x =
      Real.sin (2 * ((j : ℝ) + 1) * x) - Real.sin (2 * (j : ℝ) * x) := fun j ↦ by
    rw [show 2 * ((j : ℝ) + 1) * x = (2 * (j : ℝ) + 1) * x + x by ring,
      show 2 * (j : ℝ) * x = (2 * (j : ℝ) + 1) * x - x by ring,
      Real.sin_add, Real.sin_sub]; ring
  rw [specK, mul_assoc, Finset.sum_mul]; simp_rw [hterm]
  have htel := Finset.sum_range_sub (fun j : ℕ ↦ Real.sin (2 * (j : ℝ) * x)) (d + 1)
  simpa [Nat.cast_add, Nat.cast_one] using congrArg ((2 / Real.pi * Real.cos x) * ·) htel

private lemma specK_step_id_on (p : ℝ) (d : ℕ) :
    ∀ x ∈ uIcc (0 : ℝ) (Real.pi / 2),
      (1 - 2 * p) * specK d x + p * specK (d + 1) x +
          p * (if d = 0 then 0 else specK (d - 1) x) =
        (1 - 4 * p * Real.sin x ^ 2) * specK d x := by
  have h_open : ∀ y ∈ Ioo (0 : ℝ) (Real.pi / 2),
      (1 - 2 * p) * specK d y + p * specK (d + 1) y +
          p * (if d = 0 then 0 else specK (d - 1) y) =
        (1 - 4 * p * Real.sin y ^ 2) * specK d y := fun y hy ↦ by
    apply mul_right_cancel₀
      (Real.sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (by linarith [Real.pi_pos]))).ne'
    have hcos2 : Real.cos (2 * y) = 1 - 2 * Real.sin y ^ 2 := by
      rw [Real.cos_two_mul', Real.sin_sq]; ring
    have hid : Real.sin (2 * ((d : ℝ) + 2) * y) +
        (if d = 0 then 0 else Real.sin (2 * (((d - 1 : ℕ) : ℝ) + 1) * y)) =
        2 * (1 - 2 * Real.sin y ^ 2) * Real.sin (2 * ((d : ℝ) + 1) * y) := by
      rcases d with _ | m
      · simp only [↓reduceIte, CharP.cast_eq_zero, zero_add, add_zero]
        rw [show 2 * (2 : ℝ) * y = 2 * (2 * y) by ring, Real.sin_two_mul,
          show 2 * (1 : ℝ) * y = 2 * y by ring, hcos2]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel,
          show 2 * (((m + 1 : ℕ) : ℝ) + 2) * y = 2 * (((m + 1 : ℕ) : ℝ) + 1) * y + 2 * y by
            push_cast; ring,
          show 2 * ((m : ℝ) + 1) * y = 2 * (((m + 1 : ℕ) : ℝ) + 1) * y - 2 * y by
            push_cast; ring, Real.sin_add, Real.sin_sub, hcos2]; ring
    have hmul : ((1 - 2 * p) * specK d y + p * specK (d + 1) y +
        p * (if d = 0 then 0 else specK (d - 1) y)) * Real.sin y =
        (1 - 2 * p) * (specK d y * Real.sin y) + p * (specK (d + 1) y * Real.sin y) +
          p * (if d = 0 then 0 else specK (d - 1) y * Real.sin y) := by
      by_cases hd : d = 0 <;> simp [hd] <;> ring
    have hsub : (if d = 0 then 0 else specK (d - 1) y * Real.sin y) =
        (2 / Real.pi) * Real.cos y *
          (if d = 0 then 0 else Real.sin (2 * (((d - 1 : ℕ) : ℝ) + 1) * y)) := by
      by_cases hd : d = 0 <;> simp [hd, specK_mul_sin]
    rw [hmul, specK_mul_sin d y, specK_mul_sin (d + 1) y, hsub,
      show ((d + 1 : ℕ) : ℝ) + 1 = (d : ℝ) + 2 by push_cast; ring]
    calc _ = (1 - 2 * p) * (2 / Real.pi * Real.cos y * Real.sin (2 * (↑d + 1) * y)) +
            p * (2 / Real.pi * Real.cos y * (Real.sin (2 * (↑d + 2) * y) +
              (if d = 0 then 0 else Real.sin (2 * (↑(d - 1) + 1) * y)))) := by ring
      _ = (1 - 4 * p * Real.sin y ^ 2) * specK d y * Real.sin y := by
          rw [mul_assoc _ (specK d y) (Real.sin y), specK_mul_sin d y, hid]; ring
  have hc : Continuous (fun y : ℝ ↦ if d = 0 then (0 : ℝ) else specK (d - 1) y) := by
    by_cases hd : d = 0 <;> simp [hd, continuous_const, continuous_specK]
  have h_closed : IsClosed {y : ℝ |
      (1 - 2 * p) * specK d y + p * specK (d + 1) y +
          p * (if d = 0 then 0 else specK (d - 1) y) =
        (1 - 4 * p * Real.sin y ^ 2) * specK d y} :=
    isClosed_eq (((continuous_const.mul (continuous_specK d)).add
      (continuous_const.mul (continuous_specK (d + 1)))).add (continuous_const.mul hc))
      ((continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))).mul
        (continuous_specK d))
  intro x hx
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    ← closure_Ioo (by positivity : (0 : ℝ) ≠ Real.pi / 2)] at hx
  exact h_closed.closure_subset_iff.mpr h_open hx

private lemma integral_cos_two_nat_mul (m : ℕ) :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * ((m : ℝ) + 1) * x) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (f := Real.cos) (by positivity),
    integral_cos, mul_zero, Real.sin_zero, sub_zero,
    show 2 * ((m : ℝ) + 1) * (Real.pi / 2) = ((m + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_nat_mul_pi, smul_zero]

private lemma integral_specK (d : ℕ) : ∫ x in (0 : ℝ)..(Real.pi / 2), specK d x = 1 := by
  induction d with
  | zero =>
      have h0 : ∀ x : ℝ, specK 0 x = (2 / Real.pi) * (Real.cos (2 * x) + 1) :=
        fun x ↦ by rw [specK_zero, Real.cos_two_mul]; ring
      simp_rw [h0, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intervalIntegrable_const, show ∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * x) = 0 from
          by simpa using integral_cos_two_nat_mul 0,
        zero_add, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [Real.pi_ne_zero]
  | succ d ih =>
      have hdiff : ∀ x : ℝ, specK (d + 1) x = specK d x +
          (2 / Real.pi) * (Real.cos (2 * ((d : ℝ) + 2) * x) +
            Real.cos (2 * ((d : ℝ) + 1) * x)) := fun x ↦ by
        rw [specK, specK, Finset.sum_range_succ, mul_add]; congr 1
        have hcos : 2 * Real.cos x * (2 * Real.cos ((2 * ((d + 1 : ℕ) : ℝ) + 1) * x)) =
            2 * (Real.cos (2 * ((d : ℝ) + 2) * x) + Real.cos (2 * ((d : ℝ) + 1) * x)) := by
          rw [show 2 * ((d : ℝ) + 2) * x = (2 * ((d + 1 : ℕ) : ℝ) + 1) * x + x by
              push_cast; ring,
            show 2 * ((d : ℝ) + 1) * x = (2 * ((d + 1 : ℕ) : ℝ) + 1) * x - x by
              push_cast; ring, Real.cos_add, Real.cos_sub]; ring
        rw [show (2 / Real.pi) * Real.cos x *
            (2 * Real.cos ((2 * ((d + 1 : ℕ) : ℝ) + 1) * x)) =
            (1 / Real.pi) * (2 * Real.cos x *
              (2 * Real.cos ((2 * ((d + 1 : ℕ) : ℝ) + 1) * x))) by ring, hcos]; ring
      simp_rw [hdiff]
      rw [intervalIntegral.integral_add ((continuous_specK d).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _), ih,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        show (d : ℝ) + 2 = ((d + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
        integral_cos_two_nat_mul (d + 1), integral_cos_two_nat_mul d]; ring

private lemma walkSurvDP_eq_integral_specK (a : ℕ → ℝ) : ∀ m d : ℕ,
    walkSurvDP a m d = ∫ x in (0 : ℝ)..(Real.pi / 2),
      (∏ k ∈ Finset.Icc 1 m, (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2)) * specK d x := by
  intro m; induction m with
  | zero => intro d; simp [walkSurvDP, integral_specK]
  | succ m ih =>
      intro d
      let P : ℝ → ℝ := fun x ↦
        ∏ k ∈ Finset.Icc 1 m, (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2)
      have hP : Continuous P := by dsimp only [P]; fun_prop
      let p := a (m + 1) * (1 - a (m + 1))
      have hId : walkSurvDP a m d = ∫ x in (0 : ℝ)..(Real.pi / 2), P x * specK d x := ih d
      have hIs : walkSurvDP a m (d + 1) =
          ∫ x in (0 : ℝ)..(Real.pi / 2), P x * specK (d + 1) x := ih (d + 1)
      have hint_d : IntervalIntegrable (fun x ↦ P x * specK d x) volume 0 (Real.pi / 2) :=
        (hP.mul (continuous_specK d)).intervalIntegrable 0 (Real.pi / 2)
      have hint_s : IntervalIntegrable (fun x ↦ P x * specK (d + 1) x) volume 0 (Real.pi / 2) :=
        (hP.mul (continuous_specK (d + 1))).intervalIntegrable 0 (Real.pi / 2)
      have hint_p : IntervalIntegrable
          (fun x ↦ P x * (if d = 0 then 0 else specK (d - 1) x)) volume 0 (Real.pi / 2) := by
        by_cases hd : d = 0
        · simp only [hd, ↓reduceIte, mul_zero]; exact intervalIntegrable_const
        · simp only [hd, ↓reduceIte]
          exact (hP.mul (continuous_specK (d - 1))).intervalIntegrable _ _
      have hpred : (if d = 0 then (0 : ℝ) else walkSurvDP a m (d - 1)) =
          ∫ x in (0 : ℝ)..(Real.pi / 2), P x * (if d = 0 then 0 else specK (d - 1) x) := by
        by_cases hd : d = 0
        · simp [hd]
        · simp only [hd, ↓reduceIte]; exact ih (d - 1)
      rw [walkSurvDP, hId, hIs, hpred, ← intervalIntegral.integral_const_mul (1 - 2 * p),
        ← intervalIntegral.integral_const_mul p, ← intervalIntegral.integral_const_mul p,
        ← intervalIntegral.integral_add (hint_d.const_mul _) (hint_s.const_mul _),
        ← intervalIntegral.integral_add ((hint_d.const_mul _).add (hint_s.const_mul _))
          (hint_p.const_mul _)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp)]
      have hstep := specK_step_id_on p d x hx; dsimp only [P, p] at *
      rw [show (1 - 2 * (a (m + 1) * (1 - a (m + 1)))) * (P x * specK d x) +
            a (m + 1) * (1 - a (m + 1)) * (P x * specK (d + 1) x) +
            a (m + 1) * (1 - a (m + 1)) * (P x * (if d = 0 then 0 else specK (d - 1) x)) =
          P x * ((1 - 2 * p) * specK d x + p * specK (d + 1) x +
            p * (if d = 0 then 0 else specK (d - 1) x)) by ring, hstep]; ring

private lemma fhPureU_le_sigmaBound {a : ℕ → ℝ} {n : ℕ}
    (ha0 : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ a k) (ha1 : ∀ k, 1 ≤ k → k ≤ n → a k ≤ 1) :
    fhPureU a n n ≤ sigmaBound (tauClock a n) := by
  rw [fhPureU_eq_walkSurvDP, walkSurvDP_eq_integral_specK]
  have hfac : ∀ x : ℝ, ∀ k ∈ Finset.Icc 1 n,
      0 ≤ 1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2 ∧
        1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2 ≤ 1 := fun x k hk ↦ by
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    have hp0 : 0 ≤ a k * (1 - a k) :=
      mul_nonneg (ha0 k hk1 hkn) (sub_nonneg.mpr (ha1 k hk1 hkn))
    have hs0 : 0 ≤ Real.sin x ^ 2 := sq_nonneg _
    constructor <;> nlinarith [sq_nonneg (a k - 1 / 2), Real.sin_sq_le_one x]
  have hcont1 : Continuous (fun x ↦
      (∏ k ∈ Finset.Icc 1 n, (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2)) * specK 0 x) :=
    (by fun_prop : Continuous fun x ↦ ∏ k ∈ Finset.Icc 1 n,
      (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2)).mul (continuous_specK 0)
  have hle_one : (∫ x in (0 : ℝ)..(Real.pi / 2), (∏ k ∈ Finset.Icc 1 n,
      (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2)) * specK 0 x) ≤ 1 :=
    (intervalIntegral.integral_mono_on (by positivity) (hcont1.intervalIntegrable _ _)
      ((continuous_specK 0).intervalIntegrable _ _) fun x _ ↦ by
        rw [specK_zero]
        simpa using mul_le_of_le_one_left (by positivity : 0 ≤ 4 / Real.pi * Real.cos x ^ 2)
          (Finset.prod_le_one₀ (fun k hk ↦ (hfac x k hk).1)
            (fun k hk ↦ (hfac x k hk).2))).trans_eq (integral_specK 0)
  by_cases hτ : tauClock a n ≤ 0
  · rw [sigmaBound_of_nonpos hτ]; exact hle_one
  · have hτ_pos : 0 < tauClock a n := not_le.mp hτ
    rw [sigmaBound_of_pos hτ_pos]; refine le_min hle_one ?_
    have hprod_exp : ∀ x : ℝ,
        ∏ k ∈ Finset.Icc 1 n, (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2) ≤
          Real.exp (-(4 * tauClock a n) * Real.sin x ^ 2) := fun x ↦ calc
      _ ≤ ∏ k ∈ Finset.Icc 1 n, Real.exp (-(4 * (a k * (1 - a k))) * Real.sin x ^ 2) :=
          Finset.prod_le_prod₀ (fun k hk ↦ (hfac x k hk).1) fun k hk ↦ by
            simpa [neg_mul] using
              Real.one_sub_le_exp_neg (4 * (a k * (1 - a k)) * Real.sin x ^ 2)
      _ = Real.exp (∑ k ∈ Finset.Icc 1 n, -(4 * (a k * (1 - a k))) * Real.sin x ^ 2) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-(4 * tauClock a n) * Real.sin x ^ 2) := by
          congr 1; simp only [tauClock_def, neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib,
            ← Finset.mul_sum]
    have h_int_le : (∫ x in (0 : ℝ)..(Real.pi / 2), (∏ k ∈ Finset.Icc 1 n,
          (1 - 4 * (a k * (1 - a k)) * Real.sin x ^ 2)) * specK 0 x) ≤
        (4 / Real.pi) * ∫ x in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(4 * tauClock a n) * Real.sin x ^ 2) * Real.cos x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity) (hcont1.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ ?_
      rw [specK_zero]
      have hcos0 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      have hsq : Real.cos x ^ 2 ≤ Real.cos x := by nlinarith [Real.cos_le_one x]
      have hc : 0 ≤ (4 / Real.pi) * Real.exp (-(4 * tauClock a n) * Real.sin x ^ 2) := by
        positivity
      exact (mul_le_mul_of_nonneg_right (hprod_exp x) (by positivity)).trans (by nlinarith)
    have hsubst : (∫ x in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-(4 * tauClock a n) * Real.sin x ^ 2) * Real.cos x) =
        ∫ u in (0 : ℝ)..1, Real.exp (-(4 * tauClock a n) * u ^ 2) := by
      have h := intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := Real.pi / 2)
        (f := Real.sin) (f' := Real.cos) (g := fun u ↦ Real.exp (-(4 * tauClock a n) * u ^ 2))
        (fun x _ ↦ Real.hasDerivAt_sin x) Real.continuous_cos.continuousOn (by fun_prop)
      rwa [Real.sin_zero, Real.sin_pi_div_two] at h
    have hgauss : ∫ u in (0 : ℝ)..1, Real.exp (-(4 * tauClock a n) * u ^ 2) ≤
        Real.sqrt (Real.pi / (4 * tauClock a n)) / 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← integral_gaussian_Ioi (4 * tauClock a n)]
      exact MeasureTheory.setIntegral_mono_set
        (integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) Set.Ioc_subset_Ioi_self.eventuallySubset
    have hcalc : (4 / Real.pi) * (Real.sqrt (Real.pi / (4 * tauClock a n)) / 2) =
        1 / Real.sqrt (Real.pi * tauClock a n) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
        Real.sqrt_mul Real.pi_pos.le]
      have := Real.sqrt_pos.mpr Real.pi_pos; have := Real.sqrt_pos.mpr hτ_pos
      field_simp; nlinarith [Real.mul_self_sqrt Real.pi_pos.le]
    have h2 := mul_le_mul_of_nonneg_left hgauss (by positivity : 0 ≤ 4 / Real.pi)
    rw [← hsubst] at h2
    exact h_int_le.trans (h2.trans_eq hcalc)

end SpectralBound

/-! ### Bravo–Cominetti Rate Theorem (`lem:bravo_2.1`) -/

section BravoLemma21

/-- Sharpened quantitative residual bound of `lem:bravo_2.1` (without the extra
`2 * ‖e (n + 1)‖` term) for an inexact Krasnoselskii–Mann sequence
`z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1))` in a real normed space. -/
theorem norm_sub_le_sigmaBound_of_inexactKM_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {α : ℕ → ℝ} {e z : ℕ → E} {n : ℕ} {ζ : ℝ}
    (hα0 : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ α k)
    (hα1 : ∀ k, 1 ≤ k → k ≤ n → α k ≤ 1)
    (hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1)))
    (hζ : ∀ j ≤ n, ‖T (z j) - z 0‖ ≤ ζ) :
    ‖z n - T (z n)‖ ≤
      ζ * sigmaBound (tauClock α n) +
        ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) := by
  have hζ_nn : 0 ≤ ζ := (norm_nonneg _).trans (hζ 0 (Nat.zero_le n))
  refine (fh_norm_domination hT hα0 hα1 hstep hζ (n + n) n n rfl le_rfl le_rfl).1.trans
    (add_le_add (mul_le_mul_of_nonneg_left (fhPureU_le_sigmaBound hα0 hα1) hζ_nn)
      (Finset.sum_le_sum fun k hk ↦ ?_))
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
  have hsb := fhPureU_le_sigmaBound (a := fun m ↦ α (m + k)) (n := n - k)
    (fun m hm _ ↦ hα0 (m + k) (by omega) (by omega))
    (fun m hm _ ↦ hα1 (m + k) (by omega) (by omega))
  have hτ : tauClock (fun m ↦ α (m + k)) (n - k) = tauClock α n - tauClock α k := by
    rw [tauClock_sub_of_le α hkn, tauClock_def]
    exact Finset.sum_bij (fun m _ ↦ m + k)
      (fun m hm ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by have hji := Finset.mem_Icc.mp hj
                     exact ⟨j - k, Finset.mem_Icc.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hτ] at hsb
  rw [show fhMajU α k n n = 2 * fhPureU (fun m ↦ α (m + k)) (n - k) (n - k) by
    simp [fhMajU, show ¬n < k by omega]]
  have ha_nn : 0 ≤ α k * ‖e k‖ := mul_nonneg (hα0 k hk1 hkn) (norm_nonneg _)
  calc (α k * ‖e k‖) * (2 * fhPureU (fun m ↦ α (m + k)) (n - k) (n - k))
      ≤ (α k * ‖e k‖) * (2 * sigmaBound (tauClock α n - tauClock α k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsb zero_le_two) ha_nn
    _ = 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) := by ring

/-- Exact quantitative residual bound of `lem:bravo_2.1` (`eq:bravo_2.1`). -/
theorem norm_sub_inexactKM_le_sigmaBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {α : ℕ → ℝ} {e z : ℕ → E} {n : ℕ} {ζ : ℝ}
    (hα0 : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ α k) (hα1 : ∀ k, 1 ≤ k → k ≤ n → α k ≤ 1)
    (hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1)))
    (hζ : ∀ j ≤ n, ‖T (z j) - z 0‖ ≤ ζ) :
    ‖z n - T (z n)‖ ≤
      ζ * sigmaBound (tauClock α n) +
        ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) +
        2 * ‖e (n + 1)‖ := by
  linarith [norm_sub_le_sigmaBound_of_inexactKM_step hT hα0 hα1 hstep hζ,
    norm_nonneg (e (n + 1))]

/-- Quantitative residual bound `lem:bravo_2.1` expressed directly for
`Optimization.inexactKM T (fun k ↦ α (k + 1)) (fun k ↦ α (k + 1) • e (k + 1)) z₀`. -/
theorem norm_sub_inexactKM_op_le_sigmaBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {α : ℕ → ℝ} {e : ℕ → E} {z₀ : E} {n : ℕ} {ζ : ℝ}
    (hα0 : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ α k) (hα1 : ∀ k, 1 ≤ k → k ≤ n → α k ≤ 1)
    (hζ : ∀ j ≤ n, ‖T (Optimization.inexactKM T (fun k ↦ α (k + 1))
      (fun k ↦ α (k + 1) • e (k + 1)) z₀ j) - z₀‖ ≤ ζ) :
    let z := Optimization.inexactKM T (fun k ↦ α (k + 1)) (fun k ↦ α (k + 1) • e (k + 1)) z₀
    ‖z n - T (z n)‖ ≤
      ζ * sigmaBound (tauClock α n) +
        ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) +
        2 * ‖e (n + 1)‖ := by
  intro z
  have hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1)) := fun k ↦ by
    dsimp only [z]; rw [Optimization.inexactKM_succ]
    simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
  exact norm_sub_inexactKM_le_sigmaBound hT hα0 hα1 hstep hζ

private lemma inexactKM_dist_fixedPt_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    {α : ℕ → ℝ} {e z : ℕ → E} (hα0 : ∀ k ≥ 1, 0 ≤ α k) (hα1 : ∀ k ≥ 1, α k ≤ 1)
    (hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1)))
    {p : E} (hp : p ∈ Function.fixedPoints T) :
    ∀ m n, m ≤ n → ‖z n - p‖ ≤ ‖z m - p‖ + ∑ k ∈ Finset.Icc (m + 1) n, α k * ‖e k‖ := by
  intro m n hmn; induction n with
  | zero => have hm0 : m = 0 := by omega
            subst hm0; simp
  | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · simp
      · have hvec : z (n + 1) - p = (1 - α (n + 1)) • (z n - p) +
            α (n + 1) • (T (z n) - T p) + α (n + 1) • e (n + 1) := by
          rw [hstep n, Function.mem_fixedPoints_iff.mp hp]
          simp only [sub_smul, one_smul, smul_add, smul_sub]; abel
        have ha0 := hα0 (n + 1) (Nat.succ_pos n); have ha1 := hα1 (n + 1) (Nat.succ_pos n)
        have hstep_norm : ‖z (n + 1) - p‖ ≤ ‖z n - p‖ + α (n + 1) * ‖e (n + 1)‖ := by
          rw [hvec]; refine (norm_convex_add_le ha0 ha1 _ _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg ha0]; have := hT (z n) p; nlinarith
        have hIcc : Finset.Icc (m + 1) (n + 1) = insert (n + 1) (Finset.Icc (m + 1) n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]; linarith [ih (Nat.lt_succ_iff.mp hlt)]

private lemma sum_Icc_shift_range (g : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Icc (m + 1) n, g k = ∑ j ∈ Finset.range (n - m), g (j + m + 1) :=
  Finset.sum_bij (fun k _ ↦ k - (m + 1))
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega)
    (fun j hj ↦ ⟨j + m + 1, Finset.mem_Icc.mpr ⟨by omega,
      by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
    (fun k hk ↦ by have := (Finset.mem_Icc.mp hk).1; rw [show k - (m + 1) + m + 1 = k by omega])

private lemma tendsto_finset_sum_zero {S : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (hf : ∀ k ∈ S, Tendsto (f k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ S, f k n) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
      simp_rw [Finset.sum_insert hk]
      simpa using (hf k (Finset.mem_insert_self k S)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Full statement of `lem:bravo_2.1` (quantitative bound with explicit `ζ` plus asymptotic
residual decay and convergence to a fixed point) in finite-dimensional real normed spaces. -/
theorem inexactKM_sigmaBound_and_tendsto_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : E → E} (hT : ∀ x y, ‖T x - T y‖ ≤ ‖x - y‖)
    (hfix : (Function.fixedPoints T).Nonempty)
    {α : ℕ → ℝ} {e z : ℕ → E}
    (hα0 : ∀ k ≥ 1, 0 ≤ α k) (hα1 : ∀ k ≥ 1, α k ≤ 1)
    (hτ : Tendsto (tauClock α) atTop atTop)
    (he_lim : Tendsto (fun n ↦ ‖e n‖) atTop (𝓝 0))
    (he_sum : Summable (fun k ↦ α (k + 1) * ‖e (k + 1)‖))
    (hstep : ∀ k, z (k + 1) = z k + α (k + 1) • (T (z k) - z k + e (k + 1))) :
    let S := ∑' k : ℕ, α (k + 1) * ‖e (k + 1)‖
    let ζ := 2 * Metric.infDist (z 0) (Function.fixedPoints T) + S
    (∀ n, ‖z n - T (z n)‖ ≤
      ζ * sigmaBound (tauClock α n) +
        ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) +
        2 * ‖e (n + 1)‖) ∧
      Tendsto (fun n ↦ ‖z n - T (z n)‖) atTop (𝓝 0) ∧
      ∃ xStar ∈ Function.fixedPoints T, Tendsto z atTop (𝓝 xStar) := by
  intro S ζ
  have hsum_tail_le : ∀ {m n : ℕ}, m ≤ n →
      ∑ k ∈ Finset.Icc (m + 1) n, α k * ‖e k‖ ≤
        ∑' j : ℕ, α (j + m + 1) * ‖e (j + m + 1)‖ := fun hmn ↦ by
    rw [sum_Icc_shift_range (fun k ↦ α k * ‖e k‖) hmn]
    exact ((summable_nat_add_iff _).mpr he_sum).sum_le_tsum _ fun _ _ ↦
      mul_nonneg (hα0 _ (Nat.succ_pos _)) (norm_nonneg _)
  have hsum_le_S : ∀ n, ∑ k ∈ Finset.Icc 1 n, α k * ‖e k‖ ≤ S := fun n ↦ by
    simpa [S] using hsum_tail_le (Nat.zero_le n)
  have hζ_all : ∀ n, ‖T (z n) - z 0‖ ≤ ζ := fun n ↦ by
    have hinf : (‖T (z n) - z 0‖ - S) / 2 ≤
        Metric.infDist (z 0) (Function.fixedPoints T) := by
      refine (Metric.le_infDist hfix).mpr fun p hp ↦ ?_
      have hd := (inexactKM_dist_fixedPt_le hT hα0 hα1 hstep hp 0 n (Nat.zero_le n)).trans
        (add_le_add le_rfl (hsum_le_S n))
      rw [norm_sub_rev (z 0) p] at hd
      have h1 : ‖T (z n) - z 0‖ ≤ ‖T (z n) - T p‖ + ‖p - z 0‖ := by
        simpa [Function.mem_fixedPoints_iff.mp hp] using norm_add_le (T (z n) - T p) (p - z 0)
      rw [dist_eq_norm, norm_sub_rev (z 0) p]; linarith [hT (z n) p]
    dsimp only [ζ]; linarith
  have hbound : ∀ n, ‖z n - T (z n)‖ ≤ ζ * sigmaBound (tauClock α n) +
      ∑ k ∈ Finset.Icc 1 n, 2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) +
      2 * ‖e (n + 1)‖ := fun n ↦
    norm_sub_inexactKM_le_sigmaBound hT (fun k hk _ ↦ hα0 k hk) (fun k hk _ ↦ hα1 k hk) hstep
      (fun j _ ↦ hζ_all j)
  have hσ_lim : ∀ c : ℝ, Tendsto (fun n ↦ sigmaBound (tauClock α n - c)) atTop (𝓝 0) :=
    fun c ↦ by
      have hsub := hτ.atTop_add (tendsto_const_nhds (x := -c))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ sigmaBound_nonneg _)
        (by filter_upwards [hsub.eventually_gt_atTop 0] with n hn
            exact sigmaBound_le_inv_sqrt hn)
        (tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (hsub.const_mul_atTop Real.pi_pos)))
  have htail_small : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M,
      ∑' j : ℕ, α (j + m + 1) * ‖e (j + m + 1)‖ < ε := fun ε hε ↦ by
    have htail : Tendsto (fun N ↦ ∑' k : ℕ, α (k + N + 1) * ‖e (k + N + 1)‖) atTop (𝓝 0) := by
      simpa only [add_assoc] using tendsto_sum_nat_add (fun k ↦ α (k + 1) * ‖e (k + 1)‖)
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htail) ε hε
    refine ⟨M, fun m hm ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (tsum_nonneg fun k ↦
      mul_nonneg (hα0 _ (Nat.succ_pos _)) (norm_nonneg _))] using hM m hm
  have hconv_sum : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 n,
      2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK_tail⟩ := htail_small (ε / 4) (by positivity)
    have hfin : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 K,
        2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero fun k _ ↦ by
        simpa using (tendsto_const_nhds (x := 2 * α k * ‖e k‖)).mul (hσ_lim (tauClock α k))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin) (ε / 2) (half_pos hε)
    have hsum_nn : ∀ m₁ m₂ n, 1 ≤ m₁ → 0 ≤ ∑ k ∈ Finset.Icc m₁ m₂,
        2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) := fun m₁ m₂ n hm₁ ↦
      Finset.sum_nonneg fun k hk ↦ mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (hα0 k (hm₁.trans (Finset.mem_Icc.mp hk).1))) (norm_nonneg _)) (sigmaBound_nonneg _)
    refine ⟨max K N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsum_nn 1 n n le_rfl),
      show Finset.Icc 1 n = Finset.Icc 1 K ∪ Finset.Icc (K + 1) n by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega)]
    have hp1 : ∑ k ∈ Finset.Icc 1 K,
        2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) < ε / 2 := by
      have hN' := hN n ((le_max_right K N).trans hn)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hsum_nn 1 K n le_rfl)] at hN'
    have hp2 : ∑ k ∈ Finset.Icc (K + 1) n,
        2 * α k * ‖e k‖ * sigmaBound (tauClock α n - tauClock α k) ≤
        2 * ∑ k ∈ Finset.Icc (K + 1) n, α k * ‖e k‖ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ (mul_le_mul_of_nonneg_left
        (sigmaBound_le_one _) (mul_nonneg (mul_nonneg zero_le_two
          (hα0 k (by have := (Finset.mem_Icc.mp hk).1; omega))) (norm_nonneg _))).trans_eq
        (by ring)
    linarith [hsum_tail_le ((le_max_left K N).trans hn), hK_tail K le_rfl]
  have hres_lim : Tendsto (fun n ↦ ‖z n - T (z n)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ζ * sigmaBound (tauClock α n)) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := ζ)).mul (by simpa using hσ_lim 0); simp
    have h3 : Tendsto (fun n ↦ 2 * ‖e (n + 1)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (he_lim.comp (tendsto_add_atTop_nat 1))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using (h1.add hconv_sum).add h3)
  obtain ⟨p₀, hp₀⟩ := hfix
  have hball : ∀ n, z n ∈ Metric.closedBall p₀ (‖z 0 - p₀‖ + S) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (inexactKM_dist_fixedPt_le hT hα0 hα1 hstep hp₀ 0 n (Nat.zero_le n)).trans
      (add_le_add le_rfl (hsum_le_S n))
  obtain ⟨xStar, -, φ, hφ, hx_sub⟩ :=
    (isCompact_closedBall p₀ (‖z 0 - p₀‖ + S)).tendsto_subseq hball
  have hT_cont : Continuous T := Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε, hε, fun y hy ↦ by rw [dist_eq_norm] at hy ⊢; exact (hT y x).trans_lt hy⟩
  have hxStar_mem : xStar ∈ Function.fixedPoints T := by
    rw [Function.mem_fixedPoints_iff]
    exact (sub_eq_zero.mp (tendsto_nhds_unique
      (hx_sub.sub ((hT_cont.tendsto xStar).comp hx_sub))
      (tendsto_zero_iff_norm_tendsto_zero.mpr (hres_lim.comp hφ.tendsto_atTop)))).symm
  have hx_full : Tendsto z atTop (𝓝 xStar) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM_tail⟩ := htail_small (ε / 2) (half_pos hε)
    obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hφ.tendsto_atTop.eventually_ge_atTop M)
    obtain ⟨J₂, hJ₂⟩ := (Metric.tendsto_atTop.mp hx_sub) (ε / 2) (half_pos hε)
    refine ⟨φ (max J₁ J₂), fun n hn ↦ ?_⟩
    have hzJ : dist (z (φ (max J₁ J₂))) xStar < ε / 2 := hJ₂ _ (le_max_right J₁ J₂)
    have hdist_n := inexactKM_dist_fixedPt_le hT hα0 hα1 hstep hxStar_mem _ n hn
    have hsum_tail := (hsum_tail_le hn).trans_lt (hM_tail _ (hJ₁ _ (le_max_left J₁ J₂)))
    rw [dist_eq_norm] at hzJ ⊢; linarith
  exact ⟨hbound, hres_lim, xStar, hxStar_mem, hx_full⟩

end BravoLemma21

/-! ### Step-Size Convolution Bound (`lem: bravo combo 2.11 3.1`) -/

section BravoCombo

private lemma mul_sqrt_eq_rpow {x : ℝ} (hx : 0 ≤ x) : x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num
  · rw [Real.sqrt_eq_rpow]; conv_lhs => arg 1; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx_pos]; congr 1; norm_num

private lemma skmStep_rpow (b : ℝ) {k : ℕ} (hk : k ≠ 0) (p : ℝ) :
    skmStep b k ^ p = ((k : ℝ) + 1) ^ (-b * p) := by
  rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk, ← Real.rpow_mul (by positivity)]

private lemma tauClock_skmStep_le_sum (b : ℝ) (n : ℕ) :
    tauClock (skmStep b) n ≤ ∑ k ∈ Finset.Icc 1 n, skmStep b k := by
  rw [tauClock_def]; exact Finset.sum_le_sum fun k _ ↦ by nlinarith [skmStep_nonneg b k]

private lemma skmStep_le_ratio_tauClock {b : ℝ} (hb0 : 4 / 5 < b) (hb1 : b ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    skmStep b k ≤ (8 / 3 : ℝ) * (tauClock (skmStep b) (k + 1) - tauClock (skmStep b) k) := by
  have hhalf : skmStep b (k + 1) ≤ 1 / 2 := by
    rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
      Real.rpow_neg (by positivity), one_div]
    have h2_lt : (2 : ℝ) < (3 : ℝ) ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 5),
        ← Real.rpow_mul (by positivity)]; norm_num
    have hlt : (2 : ℝ) < (((k + 1 : ℕ) : ℝ) + 1) ^ b := h2_lt.trans_le
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hb0.le).trans (Real.rpow_le_rpow
        (by positivity) (by exact_mod_cast (by omega : 3 ≤ k + 1 + 1)) (by linarith)))
    exact (inv_anti₀ (by positivity) hlt.le).trans (by norm_num)
  have hratio : skmStep b k ≤ (4 / 3 : ℝ) * skmStep b (k + 1) := by
    rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ by omega,
      skmStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
      Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hdiv : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ 4 / 3 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hpow : ((k : ℝ) + 2) ^ b / ((k : ℝ) + 1) ^ b ≤ 4 / 3 := by
      rw [← Real.div_rpow (by positivity) hk_pos.le]
      exact (Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hk_pos]; linarith) hb1).trans
        (by simpa using hdiv)
    rw [div_le_iff₀ (by positivity)] at hpow
    rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      show (((k + 1 : ℕ) : ℝ) + 1) ^ b = ((k : ℝ) + 2) ^ b by push_cast; ring_nf]
    exact hpow
  rw [tauClock_succ, add_sub_cancel_left]; nlinarith [skmStep_nonneg b (k + 1)]

private lemma sum_skmStep_le_integral_rpow {b : ℝ} (hb0 : 0 ≤ b) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, skmStep b k ≤ ∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-b) := by
  rcases n with _ | n
  · simp
  · have hsum_Ico : ∑ k ∈ Finset.Icc 1 (n + 1), skmStep b k =
        ∑ k ∈ Finset.Ico 1 (n + 2), ((k : ℝ) + 1) ^ (-b) := by
      rw [show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [skmStep_def, ite_eq_right_iff.mpr fun h ↦ by have := (Finset.mem_Ico.mp hk).1; omega]
    have hint : ∀ k ∈ Set.Ico 1 (n + 2),
        IntervalIntegrable (fun x : ℝ ↦ x ^ (-b)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      fun k hk ↦ ContinuousOn.intervalIntegrable (ContinuousOn.rpow_const continuousOn_id
        fun x hx ↦ Or.inl (ne_of_gt (by
          rw [Set.uIcc_of_le (by push_cast; linarith)] at hx
          have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
          linarith [hx.1])))
    have hle : ∑ k ∈ Finset.Ico 1 (n + 2), ((k : ℝ) + 1) ^ (-b) ≤
        ∑ k ∈ Finset.Ico 1 (n + 2), ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), x ^ (-b) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      rw [show ((k : ℝ) + 1) ^ (-b) =
          ∫ _ in (k : ℝ)..((k + 1 : ℕ) : ℝ), ((k : ℝ) + 1) ^ (-b) by
        rw [intervalIntegral.integral_const]; push_cast; simp [smul_eq_mul]]
      refine intervalIntegral.integral_mono_on (by push_cast; linarith) intervalIntegrable_const
        (hint k (Finset.mem_Ico.mp hk)) fun x hx ↦ Real.rpow_le_rpow_of_nonpos
          (by linarith [hx.1]) (by simpa [Nat.cast_add, Nat.cast_one] using hx.2)
          (neg_nonpos.mpr hb0)
    have hcomb := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (a := fun k : ℕ ↦ (k : ℝ)) (by omega : 1 ≤ n + 2) hint
    rw [hsum_Ico]
    exact hle.trans (by
      simpa [show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 1 + 1 by push_cast; ring] using hcomb.le)

private lemma tauClock_skmStep_le_of_lt_one {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (n : ℕ) :
    tauClock (skmStep b) n ≤ ((n : ℝ) + 1) ^ (1 - b) / (1 - b) := by
  have h2 : ∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-b) =
      (((n : ℝ) + 1) ^ (1 - b) - 1) / (1 - b) := by
    rw [integral_rpow (Or.inl (by linarith))]; simp [sub_eq_add_neg, add_comm]
  calc tauClock (skmStep b) n ≤ (((n : ℝ) + 1) ^ (1 - b) - 1) / (1 - b) :=
        (tauClock_skmStep_le_sum b n).trans ((sum_skmStep_le_integral_rpow hb0 n).trans h2.le)
    _ ≤ ((n : ℝ) + 1) ^ (1 - b) / (1 - b) := by
        rw [div_le_div_iff_of_pos_right (sub_pos.mpr hb1)]; linarith

private lemma tauClock_skmStep_le_log (n : ℕ) :
    tauClock (skmStep 1) n ≤ Real.log ((n : ℝ) + 1) := by
  have h2 : ∫ x in (1 : ℝ)..((n : ℝ) + 1), x ^ (-1 : ℝ) = Real.log ((n : ℝ) + 1) := by
    rw [show (fun x : ℝ ↦ x ^ (-1 : ℝ)) = fun x : ℝ ↦ x⁻¹ by ext x; exact Real.rpow_neg_one x,
      integral_inv (fun h ↦ by
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)] at h
        linarith [h.1])]; simp
  exact (tauClock_skmStep_le_sum 1 n).trans
    ((sum_skmStep_le_integral_rpow zero_le_one n).trans h2.le)

private lemma log_le_four_rpow_quarter {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have := Real.log_rpow (by linarith : 0 < u) (1 / 4 : ℝ)
  linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < u) (1 / 4 : ℝ))]

private lemma summable_shift_inv_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hp)
  have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-p)) = fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    ext k; rw [Real.rpow_neg (by positivity)]; push_cast; rfl
  rwa [heq]

private lemma tauClock_sq_mul_sqrt_skmStep_le {b : ℝ} (hb0 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ K > 0, ∀ k ≥ 1, tauClock (skmStep b) k ^ 2 * Real.sqrt (skmStep b k) ≤ K := by
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · refine ⟨1 / (1 - b) ^ 2, by positivity, fun k hk ↦ ?_⟩
    have hτ_nn := tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one (by linarith)) k
    have hτ_le := tauClock_skmStep_le_of_lt_one (by linarith) hb_lt k
    have hsq : tauClock (skmStep b) k ^ 2 ≤ ((k : ℝ) + 1) ^ (2 * (1 - b)) / (1 - b) ^ 2 :=
      (pow_le_pow_left₀ hτ_nn hτ_le 2).trans_eq (by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 2; push_cast
        ring)
    have hprod : ((k : ℝ) + 1) ^ (2 * (1 - b)) * ((k : ℝ) + 1) ^ (-b * (1 / 2)) ≤ 1 := by
      rw [← Real.rpow_add (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    rw [Real.sqrt_eq_rpow, skmStep_rpow b (by omega)]
    calc _ ≤ (((k : ℝ) + 1) ^ (2 * (1 - b)) / (1 - b) ^ 2) * ((k : ℝ) + 1) ^ (-b * (1 / 2)) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg (by positivity) _)
      _ = (((k : ℝ) + 1) ^ (2 * (1 - b)) * ((k : ℝ) + 1) ^ (-b * (1 / 2))) / (1 - b) ^ 2 := by
          ring
      _ ≤ 1 / (1 - b) ^ 2 := by
          rw [div_le_div_iff_of_pos_right (sq_pos_of_pos (sub_pos.mpr hb_lt))]; exact hprod
  · refine ⟨16, by norm_num, fun k hk ↦ ?_⟩
    have hτ_nn := tauClock_nonneg (skmStep_nonneg 1) (skmStep_le_one zero_le_one) k
    have h1 := (tauClock_skmStep_le_log k).trans (log_le_four_rpow_quarter (by linarith))
    have hlog_sq : tauClock (skmStep 1) k ^ 2 ≤ 16 * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      (pow_le_pow_left₀ hτ_nn h1 2).trans_eq (by
        rw [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]; norm_num)
    rw [Real.sqrt_eq_rpow, skmStep_rpow 1 (by omega)]
    exact (mul_le_mul_of_nonneg_right hlog_sq (Real.rpow_nonneg (by positivity) _)).trans_eq (by
      rw [mul_assoc, ← Real.rpow_add (by positivity)]; norm_num)

private lemma skmStep_mul_tauClock_le {b : ℝ} (hb0 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ M > 0, ∀ k ≥ 1, skmStep b k * tauClock (skmStep b) k ≤ M := by
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · refine ⟨1 / (1 - b), by positivity, fun k hk ↦ ?_⟩
    rw [skmStep_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    calc _ ≤ ((k : ℝ) + 1) ^ (-b) * (((k : ℝ) + 1) ^ (1 - b) / (1 - b)) :=
          mul_le_mul_of_nonneg_left (tauClock_skmStep_le_of_lt_one (by linarith) hb_lt k)
            (Real.rpow_nonneg (by positivity) _)
      _ = ((k : ℝ) + 1) ^ (1 - 2 * b) / (1 - b) := by
          rw [mul_div_assoc', ← Real.rpow_add (by positivity)]; congr 2; ring
      _ ≤ 1 / (1 - b) := by
          rw [div_le_div_iff_of_pos_right (sub_pos.mpr hb_lt)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
    have hlog := (tauClock_skmStep_le_log k).trans (Real.log_le_sub_one_of_pos (by positivity))
    rw [skmStep_def, ite_eq_right_iff.mpr (fun h ↦ by omega), Real.rpow_neg_one]
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq
      (inv_mul_cancel₀ (by positivity))

private lemma sum_skmStep_rpow_mul_tauClock_bdd {b : ℝ} (hb0 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ S > 0, ∀ n,
      ∑ k ∈ Finset.Icc 2 n, skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) (k - 1) ≤ S := by
  have hb_nn : 0 ≤ b := by linarith
  have h1 : ∀ n, ∑ k ∈ Finset.Icc 2 n,
      skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) (k - 1) ≤
      ∑ k ∈ Finset.Icc 2 n, skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) k := fun n ↦
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (tauClock_mono (skmStep_nonneg b) (skmStep_le_one hb_nn) (Nat.sub_le k 1))
      (Real.rpow_nonneg (skmStep_nonneg b k) _)
  rcases lt_or_eq_of_le hb1 with hb_lt | rfl
  · have hsum :=
      (summable_shift_inv_rpow (by linarith : 1 < 5 * b / 2 - 1)).mul_left (1 - b)⁻¹
    refine ⟨(∑' k : ℕ, (1 - b)⁻¹ * ((k : ℝ) + 1) ^ (-(5 * b / 2 - 1))) + 1,
      add_pos_of_nonneg_of_pos (tsum_nonneg fun k ↦ mul_nonneg
        (inv_nonneg.mpr (sub_pos.mpr hb_lt).le) (Real.rpow_nonneg (by positivity) _)) zero_lt_one,
      fun n ↦ ?_⟩
    have hle : ∑ k ∈ Finset.Icc 2 n, skmStep b k ^ (3 / 2 : ℝ) * tauClock (skmStep b) k ≤
        ∑ k ∈ Finset.Icc 2 n, (1 - b)⁻¹ * ((k : ℝ) + 1) ^ (-(5 * b / 2 - 1)) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [skmStep_rpow b hk0]
        refine (mul_le_mul_of_nonneg_left (tauClock_skmStep_le_of_lt_one hb_nn hb_lt k)
          (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
        rw [div_eq_inv_mul _ (1 - b), mul_left_comm, ← Real.rpow_add (by positivity)]
        congr 2; ring
    linarith [h1 n, hsum.sum_le_tsum (Finset.Icc 2 n) fun k _ ↦
      mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hb_lt).le) (Real.rpow_nonneg (by positivity) _)]
  · have hsum := (summable_shift_inv_rpow (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
    refine ⟨(∑' k : ℕ, 4 * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ))) + 1,
      add_pos_of_nonneg_of_pos (tsum_nonneg fun k ↦ by positivity) zero_lt_one, fun n ↦ ?_⟩
    have hle : ∑ k ∈ Finset.Icc 2 n, skmStep 1 k ^ (3 / 2 : ℝ) * tauClock (skmStep 1) k ≤
        ∑ k ∈ Finset.Icc 2 n, 4 * ((k : ℝ) + 1) ^ (-(5 / 4 : ℝ)) :=
      Finset.sum_le_sum fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        rw [skmStep_rpow 1 hk0]
        refine (mul_le_mul_of_nonneg_left
          ((tauClock_skmStep_le_log k).trans (log_le_four_rpow_quarter (by linarith)))
          (Real.rpow_nonneg (by positivity) _)).trans_eq ?_
        rw [mul_left_comm, ← Real.rpow_add (by positivity)]; congr 2; norm_num
    linarith [h1 n, hsum.sum_le_tsum (Finset.Icc 2 n) fun k _ ↦ by positivity]

private lemma sum_Ico_sub_eq (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f k - f (k + 1)) = f m - f n := by
  induction n with
  | zero => simp [show m = 0 by omega]
  | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · simp
      · rw [show Finset.Ico m (n + 1) = insert n (Finset.Ico m n) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), ih (Nat.lt_succ_iff.mp hlt)]; ring

/-- General step-size discrete convolution bound (`lem: bravo combo 2.11 3.1`):
for `4 / 5 < b ≤ 1`,
`∑ k ∈ Finset.Icc 2 n, 2 * α_k * σ(τ_n - τ_k) * (τ_{k-1} * √α_k) ≤ C / √τ_n`. -/
theorem sum_skmStep_sigmaBound_tauClock_mul_sqrt_le {b : ℝ} (hb0 : 4 / 5 < b) (hb1 : b ≤ 1) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n,
        2 * skmStep b k * sigmaBound (tauClock (skmStep b) n - tauClock (skmStep b) k) *
          (tauClock (skmStep b) (k - 1) * Real.sqrt (skmStep b k)) ≤
        C / Real.sqrt (tauClock (skmStep b) n) := by
  classical
  let α := skmStep b; let τ := tauClock α
  have hα_pos : ∀ k ≥ 1, 0 < α k := fun k hk ↦ skmStep_pos b (by omega)
  have hα_nn := skmStep_nonneg b
  have hα_lt1 : ∀ k ≥ 1, α k < 1 := fun k _ ↦ skmStep_lt_one (by linarith) k
  have hα_le1 := skmStep_le_one (b := b) (by linarith)
  have hτ_nn := tauClock_nonneg hα_nn hα_le1
  have hτ_mono := tauClock_mono hα_nn hα_le1
  obtain ⟨K, hK_pos, hK⟩ := tauClock_sq_mul_sqrt_skmStep_le hb0 hb1
  obtain ⟨M, _, hM⟩ := skmStep_mul_tauClock_le hb0 hb1
  obtain ⟨S, _, hS⟩ := sum_skmStep_rpow_mul_tauClock_bdd hb0 hb1
  let C₁ := 2 * Real.sqrt (2 / Real.pi) * S
  let C₂ := (64 * K) / (3 * Real.sqrt Real.pi)
  let C₃ := 2 * M ^ (3 / 2 : ℝ)
  refine ⟨C₁ + C₂ + C₃, by positivity, fun n hn ↦ ?_⟩
  rcases lt_or_ge n 2 with hn2 | hn2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg (by positivity) (Real.sqrt_nonneg _)
  · have hτn_pos : 0 < τ n := tauClock_pos hα_pos hα_lt1 hn
    have hsqrt_n_pos := Real.sqrt_pos.mpr hτn_pos
    have hsqrt_pi_pos := Real.sqrt_pos.mpr Real.pi_pos
    let f : ℕ → ℝ := fun k ↦ 2 * α k * sigmaBound (τ n - τ k) * (τ (k - 1) * Real.sqrt (α k))
    have hsum_split : ∑ k ∈ Finset.Icc 2 n, f k =
        ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ τ k ≤ τ n / 2), f k +
        ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ ¬τ k ≤ τ n / 2), f k + f n := by
      rw [show Finset.Icc 2 n = insert n (Finset.Icc 2 (n - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Finset.sum_filter_add_sum_filter_not]; ring
    have hpart1 : ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ τ k ≤ τ n / 2), f k ≤
        C₁ / Real.sqrt (τ n) := by
      have hterm : ∀ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ τ k ≤ τ n / 2),
          f k ≤ (2 * Real.sqrt (2 / Real.pi) / Real.sqrt (τ n)) *
            (α k ^ (3 / 2 : ℝ) * τ (k - 1)) := fun k hk ↦ by
        have hσ : sigmaBound (τ n - τ k) ≤ Real.sqrt (2 / Real.pi) / Real.sqrt (τ n) :=
          (sigmaBound_le_inv_sqrt (by linarith [(Finset.mem_filter.mp hk).2])).trans
            ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
                (by linarith [(Finset.mem_filter.mp hk).2] : τ n / 2 ≤ τ n - τ k)
                Real.pi_pos.le))).trans_eq (by
              rw [show Real.pi * (τ n / 2) = (Real.pi / 2) * τ n by ring,
                Real.sqrt_mul (by positivity), Real.sqrt_div Real.pi_pos.le,
                Real.sqrt_div zero_le_two]; field_simp))
        refine (mul_le_mul_of_nonneg_left hσ (mul_nonneg (mul_nonneg zero_le_two (hα_nn k))
          (mul_nonneg (hτ_nn _) (Real.sqrt_nonneg _)))).trans_eq' (by dsimp only [f]; ring)
          |>.trans_eq (by rw [← mul_sqrt_eq_rpow (hα_nn k)]; ring)
      calc _ ≤ (2 * Real.sqrt (2 / Real.pi) / Real.sqrt (τ n)) *
              ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ τ k ≤ τ n / 2),
                (α k ^ (3 / 2 : ℝ) * τ (k - 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (2 * Real.sqrt (2 / Real.pi) / Real.sqrt (τ n)) * S := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans
              (Finset.Icc_subset_Icc_right (by omega))) fun k _ _ ↦
              mul_nonneg (Real.rpow_nonneg (hα_nn k) _) (hτ_nn _)).trans (hS n)) (by positivity)
        _ = C₁ / Real.sqrt (τ n) := by simp only [C₁]; ring
    have hpart2 : ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ ¬τ k ≤ τ n / 2), f k ≤
        C₂ / Real.sqrt (τ n) := by
      have hterm : ∀ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ ¬τ k ≤ τ n / 2),
          f k ≤ ((64 * K) / (3 * Real.sqrt Real.pi * τ n)) *
            (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) := fun k hk ↦ by
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
        have hkn : k ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
        have hτk_gt : τ n / 2 < τ k := not_le.mp (Finset.mem_filter.mp hk).2
        have hτk_pos : 0 < τ k := lt_trans (half_pos hτn_pos) hτk_gt
        have hfac1 : τ (k - 1) * Real.sqrt (α k) ≤ 2 * K / τ n := calc
          _ ≤ τ k * Real.sqrt (α k) :=
              mul_le_mul_of_nonneg_right (hτ_mono (Nat.sub_le k 1)) (Real.sqrt_nonneg (α k))
          _ = (τ k ^ 2 * Real.sqrt (α k)) / τ k := by field_simp [hτk_pos.ne']
          _ ≤ K / (τ n / 2) :=
              div_le_div₀ hK_pos.le (hK k (by omega)) (half_pos hτn_pos) hτk_gt.le
          _ = 2 * K / τ n := by ring
        have hA_nn : 0 ≤ τ n - τ (k + 1) := sub_nonneg.mpr (hτ_mono (by omega : k + 1 ≤ n))
        have hτ_diff_pos : 0 < τ n - τ k := by
          have : 0 < τ (k + 1) - τ k := by
            dsimp only [τ]; rw [tauClock_succ, add_sub_cancel_left]
            exact mul_pos (hα_pos (k + 1) (by omega)) (sub_pos.mpr (hα_lt1 (k + 1) (by omega)))
          linarith
        have htel : (τ (k + 1) - τ k) / Real.sqrt (τ n - τ k) ≤
            2 * (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) := by
          have hdiff : τ (k + 1) - τ k = (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) *
              (Real.sqrt (τ n - τ k) + Real.sqrt (τ n - τ (k + 1))) := by
            nlinarith [Real.mul_self_sqrt hτ_diff_pos.le, Real.mul_self_sqrt hA_nn]
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ_diff_pos), hdiff]
          nlinarith [sub_nonneg.mpr
            (Real.sqrt_le_sqrt (sub_le_sub_left (hτ_mono (Nat.le_succ k)) (τ n)))]
        have hσ_le := sigmaBound_le_inv_sqrt hτ_diff_pos
        rw [Real.sqrt_mul Real.pi_pos.le] at hσ_le
        have hfac2 : α k * sigmaBound (τ n - τ k) ≤ (16 / (3 * Real.sqrt Real.pi)) *
            (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) := by
          refine (mul_le_mul (skmStep_le_ratio_tauClock hb0 hb1 hk2) hσ_le (sigmaBound_nonneg _)
            (mul_nonneg (by norm_num) (sub_nonneg.mpr (hτ_mono (Nat.le_succ k))))).trans ?_
          rw [show (8 / 3 : ℝ) * (τ (k + 1) - τ k) *
              (1 / (Real.sqrt Real.pi * Real.sqrt (τ n - τ k))) =
              (8 / (3 * Real.sqrt Real.pi)) * ((τ (k + 1) - τ k) / Real.sqrt (τ n - τ k)) by
              ring]
          exact (mul_le_mul_of_nonneg_left htel (by positivity)).trans_eq (by ring)
        refine (mul_le_mul (mul_le_mul_of_nonneg_left hfac2 zero_le_two) hfac1
          (mul_nonneg (hτ_nn _) (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num)
            (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt
              (sub_le_sub_left (hτ_mono (Nat.le_succ k)) _)))))).trans_eq'
          (by dsimp only [f]; ring) |>.trans_eq (by ring)
      have htel_sum : ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ ¬τ k ≤ τ n / 2),
          (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) ≤ Real.sqrt (τ n) := calc
        _ ≤ ∑ k ∈ Finset.Icc 2 (n - 1),
              (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
              sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_left (hτ_mono (Nat.le_succ k)) _))
        _ = Real.sqrt (τ n - τ 2) - Real.sqrt (τ n - τ n) := by
            rw [show Finset.Icc 2 (n - 1) = Finset.Ico 2 n by
              ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega]
            exact sum_Ico_sub_eq (fun k ↦ Real.sqrt (τ n - τ k)) hn2
        _ ≤ Real.sqrt (τ n) := by
            rw [sub_self, Real.sqrt_zero, sub_zero]
            exact Real.sqrt_le_sqrt (by linarith [hτ_nn 2])
      calc _ ≤ ((64 * K) / (3 * Real.sqrt Real.pi * τ n)) *
              ∑ k ∈ (Finset.Icc 2 (n - 1)).filter (fun k ↦ ¬τ k ≤ τ n / 2),
                (Real.sqrt (τ n - τ k) - Real.sqrt (τ n - τ (k + 1))) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ ((64 * K) / (3 * Real.sqrt Real.pi * τ n)) * Real.sqrt (τ n) :=
            mul_le_mul_of_nonneg_left htel_sum (div_nonneg (by positivity)
              (mul_nonneg (by positivity) hτn_pos.le))
        _ = C₂ / Real.sqrt (τ n) := by
            dsimp only [C₂]; field_simp [hsqrt_n_pos.ne', hsqrt_pi_pos.ne']
            rw [Real.sq_sqrt hτn_pos.le]
    have hpart3 : f n ≤ C₃ / Real.sqrt (τ n) := by
      dsimp only [f]; rw [sub_self, sigmaBound_zero, mul_one, le_div_iff₀ hsqrt_n_pos]
      have hτ1 : τ (n - 1) ≤ τ n := hτ_mono (Nat.sub_le n 1)
      have h1 : α n * (τ (n - 1) * Real.sqrt (α n)) * Real.sqrt (τ n) ≤
          (α n * τ n) ^ (3 / 2 : ℝ) := by
        have hmul : α n * (τ (n - 1) * Real.sqrt (α n)) * Real.sqrt (τ n) ≤
            (α n * Real.sqrt (α n)) * (τ n * Real.sqrt (τ n)) := by
          have := mul_nonneg (mul_nonneg (hα_nn n) (Real.sqrt_nonneg (α n))) hsqrt_n_pos.le
          nlinarith
        rwa [mul_sqrt_eq_rpow (hα_nn n), mul_sqrt_eq_rpow hτn_pos.le,
          ← Real.mul_rpow (hα_nn n) (hτ_nn n)] at hmul
      have hM32 := Real.rpow_le_rpow (mul_nonneg (hα_nn n) (hτ_nn n)) (hM n hn)
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      exact (mul_le_mul_of_nonneg_left (h1.trans hM32) zero_le_two).trans_eq' (by ring)
    rw [hsum_split]
    exact (add_le_add (add_le_add hpart1 hpart2) hpart3).trans_eq (by ring)

/-- Discrete convolution estimate (`lem: bravo combo 2.11 3.1`): for `4 / 5 < b ≤ 1` and
any nonnegative sequence `u` satisfying `u k ≤ C_u * τ_k * √α_{k+1}` for all `k ≥ 1`,
`∑ k ∈ Finset.Icc 2 n, 2 * α_k * σ(τ_n - τ_k) * u (k - 1) ≤ C / √τ_n`. -/
theorem bravo_combo_sum_le {b : ℝ} (hb0 : 4 / 5 < b) (hb1 : b ≤ 1)
    {u : ℕ → ℝ} {Cu : ℝ} (hu_nn : ∀ k ≥ 1, 0 ≤ u k)
    (hu_le : ∀ k ≥ 1, u k ≤ Cu * tauClock (skmStep b) k * Real.sqrt (skmStep b (k + 1))) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 2 n,
        2 * skmStep b k * sigmaBound (tauClock (skmStep b) n - tauClock (skmStep b) k) *
          u (k - 1) ≤
        C / Real.sqrt (tauClock (skmStep b) n) := by
  have hpos1 : 0 < tauClock (skmStep b) 1 * Real.sqrt (skmStep b 2) :=
    mul_pos (tauClock_pos (fun j hj ↦ skmStep_pos b (by omega))
      (fun j _ ↦ skmStep_lt_one (by linarith) j) le_rfl)
      (Real.sqrt_pos.mpr (skmStep_pos b (by norm_num)))
  have hCu : 0 ≤ Cu :=
    nonneg_of_mul_nonneg_left ((hu_nn 1 le_rfl).trans (by linarith [hu_le 1 le_rfl])) hpos1
  obtain ⟨C₀, hC₀, hbound⟩ := sum_skmStep_sigmaBound_tauClock_mul_sqrt_le hb0 hb1
  refine ⟨(Cu + 1) * C₀, mul_pos (by linarith) hC₀, fun n hn ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Icc 2 n,
      2 * skmStep b k * sigmaBound (tauClock (skmStep b) n - tauClock (skmStep b) k) *
        u (k - 1) ≤
      (Cu + 1) * ∑ k ∈ Finset.Icc 2 n,
        2 * skmStep b k * sigmaBound (tauClock (skmStep b) n - tauClock (skmStep b) k) *
          (tauClock (skmStep b) (k - 1) * Real.sqrt (skmStep b k)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hu_k := hu_le (k - 1) (by omega); rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu_k
    have hτ_nn : 0 ≤ tauClock (skmStep b) (k - 1) * Real.sqrt (skmStep b k) :=
      mul_nonneg (tauClock_nonneg (skmStep_nonneg b) (skmStep_le_one (by linarith)) _)
        (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_left ((hu_k.trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right (by linarith : Cu ≤ Cu + 1) hτ_nn))
      (mul_nonneg (mul_nonneg zero_le_two (skmStep_nonneg b k))
        (sigmaBound_nonneg _))).trans_eq (by ring)
  exact (hsum.trans (mul_le_mul_of_nonneg_left (hbound n hn) (by linarith))).trans_eq (by ring)

end BravoCombo

end Papers.arxiv_2409_19546
