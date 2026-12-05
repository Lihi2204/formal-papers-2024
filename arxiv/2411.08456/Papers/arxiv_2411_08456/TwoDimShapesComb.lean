module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456, DOI: https://doi.org/10.1214/YY-TN. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.Defs
public import PaperLib.Combinatorics.LatticePath.CycleLemma

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial and Integral Lemmas for 2D Shapes (Section 3.2)

This module proves the Beta integral identity, the explicit recurrences for the 2D sequences
`tSeq`, `qSeq`, and `pSeq`, and the `{+2, -1}` lattice-path Cycle Lemma and first-passage
convolution identity from Section 3.2 of Marckert and Morin (`arXiv:2411.08456v1`,
`arkiv_version.tex:730-821`).

## Main results

- `beta_nat_integral`: `∫ t in 0..1, t^a * (1 - t)^b = a! * b! / (a + b + 1)!`.
- `tSeq_zero`, `tSeq_succ`: recurrence for the bi-pointed triangle sequence `t_n`.
- `qSeq_zero`, `qSeq_eq_sum_tSeq`: convolution recurrence for the bi-pointed square sequence `q_n`.
- `StepTwoNegOnePaths`, `pathPos`, `firstHitNeg`, `hittingPaths`, `pathCountQ`:
  lattice paths with steps in `{+2, -1}` hitting `-S` for the first time at step `3N + S`.
- `mul_card_hittingPaths`, `card_hittingPaths`: Cycle Lemma count `Q[3N, S]`.
- `card_hittingPaths_convolution`, `pathCountQ_convolution`: first-passage convolution identity.
- `pSeq_zero`, `pSeq_eq_sum`: convolution recurrence for the bi-pointed parabola sequence `p_n`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Finset
open scoped BigOperators

public section

/-! ### Beta integral for natural exponents (`arkiv_version.tex:731`) -/

/-- Beta integral for natural exponents (`arkiv_version.tex:731`):
`∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b = a! * b! / (a + b + 1)!`. -/
private theorem beta_nat_integral (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) / (Nat.factorial (a + b + 1) : ℝ) := by
  induction b generalizing a with
  | zero =>
    have hfa : (Nat.factorial a : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero,
      Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun t => (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t => -(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t => t ^ a
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
        HasDerivAtFilter.const_sub (1 : ℝ) (hasDerivAt_id x)
      have h2 := h1.pow (b + 1)
      convert h2 using 1
      simp only [u', Nat.add_sub_cancel]
      ring
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' x) x := by
      intro x _
      have h1 := (hasDerivAt_pow (a + 1) x).div_const ((a + 1 : ℕ) : ℝ)
      convert h1 using 1
      simp only [v', Nat.add_sub_cancel]
      field_simp
    have hu' : IntervalIntegrable u' volume 0 1 :=
      (by fun_prop : Continuous u').intervalIntegrable 0 1
    have hv' : IntervalIntegrable v' volume 0 1 :=
      (by fun_prop : Continuous v').intervalIntegrable 0 1
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hlhs : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [u, v']
      ring
    have hrhs_int : (∫ t in (0 : ℝ)..1, u' t * v t) =
        -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [u', v]
      ring
    have huv1 : u 1 * v 1 = 0 := by simp [u]
    have huv0 : u 0 * v 0 = 0 := by simp [v]
    rw [hlhs, hparts, huv1, huv0, hrhs_int, ih (a + 1)]
    have hidx : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hidx]
    have hfa : (Nat.factorial a : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    have hfb : (Nat.factorial b : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
    have hfab : (Nat.factorial (a + (b + 1) + 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (a + (b + 1) + 1)
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-! ### Recurrence identities for `tSeq` and `qSeq` (`arkiv_version.tex:737-738, 754-758`) -/

/-- Base value `t_0 = 1` (`arkiv_version.tex:725`). -/
@[simp]
theorem tSeq_zero : tSeq 0 = 1 := by
  simp [tSeq_def]

/-- Recurrence for the bi-pointed triangle sequence `t_n` (`arkiv_version.tex:737-738`). -/
theorem tSeq_succ (n : ℕ) :
    tSeq (n + 1) = (∫ t in (0 : ℝ)..1, (2 * t) * (1 - t) ^ n) * tSeq n := by
  have hint : (∫ t in (0 : ℝ)..1, (2 * t) * (1 - t) ^ n) =
      2 * ∫ t in (0 : ℝ)..1, t ^ 1 * (1 - t) ^ n := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [hint, beta_nat_integral 1 n, tSeq_def, tSeq_def]
  have hfn : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hfn1 : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
  have h1n : 1 + n + 1 = n + 2 := by omega
  rw [h1n]
  simp only [Nat.cast_one, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
  field_simp
  ring

/-- Base value `q_0 = 1` (`arkiv_version.tex:749`). -/
@[simp]
theorem qSeq_zero : qSeq 0 = 1 := by
  simp [qSeq_def]

private theorem vandermonde_qSeq (r : ℕ) :
    ∑ m ∈ Finset.range (r + 1), Nat.choose r m * Nat.choose (r + 2) (r + 1 - m) =
      Nat.choose (2 * (r + 1)) (r + 1) := by
  have h1 := Nat.add_choose_eq r (r + 2) (r + 1)
  rw [show r + (r + 2) = 2 * (r + 1) by omega,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => Nat.choose r a * Nat.choose (r + 2) b) (r + 1),
    Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), zero_mul, add_zero] at h1
  exact h1.symm

/-- Convolution recurrence for the bi-pointed square sequence `q_n` in terms of `t_m`
(`arkiv_version.tex:754-758`). -/
theorem qSeq_eq_sum_tSeq (n : ℕ) (hn : 1 ≤ n) :
    qSeq n = ∑ m ∈ Finset.range n,
      ((Nat.choose (n - 1) m : ℝ)) * tSeq m * tSeq (n - 1 - m) *
        ∫ t in (0 : ℝ)..1, (t / 2) ^ m * ((1 - t) / 2) ^ (n - 1 - m) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hfr1 : (Nat.factorial (r + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r + 1)
  have hfr2 : (Nat.factorial (r + 2) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r + 2)
  have hterm : ∀ m ∈ Finset.range (r + 1),
      ((Nat.choose r m : ℝ)) * tSeq m * tSeq (r - m) *
        (∫ t in (0 : ℝ)..1, (t / 2) ^ m * ((1 - t) / 2) ^ (r - m)) =
      ((Nat.choose r m : ℝ) * (Nat.choose (r + 2) (r + 1 - m) : ℝ)) /
        ((Nat.factorial (r + 1) : ℝ) * (Nat.factorial (r + 2) : ℝ)) := by
    intro m hm
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hint : (∫ t in (0 : ℝ)..1, (t / 2) ^ m * ((1 - t) / 2) ^ (r - m)) =
        (1 / (2 : ℝ) ^ r) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (r - m) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [div_pow, div_pow]
      have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (r - m) = (2 : ℝ) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hmr]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      have h2rm : (2 : ℝ) ^ (r - m) ≠ 0 := by positivity
      have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
      field_simp
      rw [← hpow]
      ring
    rw [hint, beta_nat_integral m (r - m), tSeq_def, tSeq_def]
    have hidx : m + (r - m) + 1 = r + 1 := by omega
    rw [hidx]
    have hchoose := Nat.choose_mul_factorial_mul_factorial (show r + 1 - m ≤ r + 2 by omega)
    have hsub : r + 2 - (r + 1 - m) = m + 1 := by omega
    rw [hsub] at hchoose
    have hchooseR : (Nat.choose (r + 2) (r + 1 - m) : ℝ) *
        (Nat.factorial (r + 1 - m) : ℝ) * (Nat.factorial (m + 1) : ℝ) =
        (Nat.factorial (r + 2) : ℝ) := by
      exact_mod_cast hchoose
    have hch_ne : (Nat.choose (r + 2) (r + 1 - m) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (show r + 1 - m ≤ r + 2 by omega)).ne'
    have hsub2 : r - m + 1 = r + 1 - m := by omega
    rw [hsub2]
    have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (r - m) = (2 : ℝ) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hmr]
    have hfm : (Nat.factorial m : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    have hfm1 : (Nat.factorial (m + 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
    have hfrm : (Nat.factorial (r - m) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - m)
    have hfrm1 : (Nat.factorial (r + 1 - m) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (r + 1 - m)
    have h2r : (2 : ℝ) ^ r ≠ 0 := by positivity
    rw [← hchooseR]
    field_simp
    rw [← hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, qSeq_def]
  congr 1
  have hv := vandermonde_qSeq r
  exact_mod_cast hv.symm

/-! ### `{+2, -1}` lattice paths and the Cycle Lemma (`arkiv_version.tex:790-821`) -/

/-- The finite set of step sequences in `{+2, -1}` of length `3 * N + S` with total sum `-S`. -/
def StepTwoNegOnePaths (N S : ℕ) : Finset (Fin (3 * N + S) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (3 * N + S) => ({(2 : ℤ), -1} : Finset ℤ)).filter
    fun w => ∑ i : Fin (3 * N + S), w i = -(S : ℤ)

/-- Membership characterization for `StepTwoNegOnePaths`. -/
@[simp]
theorem mem_stepTwoNegOnePaths_iff {N S : ℕ} {w : Fin (3 * N + S) → ℤ} :
    w ∈ StepTwoNegOnePaths N S ↔
      (∀ i : Fin (3 * N + S), w i = 2 ∨ w i = -1) ∧ ∑ i : Fin (3 * N + S), w i = -(S : ℤ) := by
  simp [StepTwoNegOnePaths, Fintype.mem_piFinset]

/-- Position of a step sequence `w : Fin L → ℤ` after `k` steps (`pathPos w 0 = 0`). -/
def pathPos {L : ℕ} (w : Fin L → ℤ) (k : ℕ) : ℤ :=
  ∑ i : Fin L, if i.1 < k then w i else 0

/-- Definitional characterization of `pathPos`. -/
theorem pathPos_def {L : ℕ} (w : Fin L → ℤ) (k : ℕ) :
    pathPos w k = ∑ i : Fin L, if i.1 < k then w i else 0 := by rfl

@[simp]
theorem pathPos_zero {L : ℕ} (w : Fin L → ℤ) : pathPos w 0 = 0 := by
  simp [pathPos_def]

theorem pathPos_of_ge {L : ℕ} (w : Fin L → ℤ) {k : ℕ} (hk : L ≤ k) :
    pathPos w k = ∑ i : Fin L, w i := by
  rw [pathPos_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [lt_of_lt_of_le i.isLt hk]

theorem pathPos_length {L : ℕ} (w : Fin L → ℤ) :
    pathPos w L = ∑ i : Fin L, w i :=
  pathPos_of_ge w le_rfl

theorem pathPos_succ {L : ℕ} (w : Fin L → ℤ) {k : ℕ} (hk : k < L) :
    pathPos w (k + 1) = pathPos w k + w ⟨k, hk⟩ := by
  rw [pathPos_def, pathPos_def]
  let idx : Fin L := ⟨k, hk⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
  have h1 : (if idx.1 < k + 1 then w idx else 0) = w idx := by simp [idx]
  have h2 : (if idx.1 < k then w idx else 0) = 0 := by simp [idx]
  rw [h1, h2, zero_add]
  have hrest : ∑ i ∈ Finset.univ.erase idx, (if i.1 < k + 1 then w i else 0) =
      ∑ i ∈ Finset.univ.erase idx, (if i.1 < k then w i else 0) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i.1 ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hlt : i.1 < k
    · simp [hlt, Nat.lt_succ_of_lt hlt]
    · have hnot : ¬ (i.1 < k + 1) := by omega
      simp [hlt, hnot]
  rw [hrest, add_comm]

/-- Predicate that the path `w` hits `-S` for the first time at step `L`. -/
def firstHitNeg {L : ℕ} (w : Fin L → ℤ) (S : ℕ) : Prop :=
  pathPos w L = -(S : ℤ) ∧ ∀ k : ℕ, k < L → -(S : ℤ) < pathPos w k

/-- Definitional characterization of `firstHitNeg`. -/
theorem firstHitNeg_def {L : ℕ} (w : Fin L → ℤ) (S : ℕ) :
    firstHitNeg w S ↔ pathPos w L = -(S : ℤ) ∧ ∀ k : ℕ, k < L → -(S : ℤ) < pathPos w k := by
  rfl

/-- Computable `Decidable` instance for `firstHitNeg`. -/
instance instDecidableFirstHitNeg {L : ℕ} (w : Fin L → ℤ) (S : ℕ) :
    Decidable (firstHitNeg w S) :=
  decidable_of_iff (pathPos w L = -(S : ℤ) ∧ ∀ k : Fin L, -(S : ℤ) < pathPos w k.1)
    ⟨fun h => (firstHitNeg_def w S).mpr ⟨h.1, fun k hk => h.2 ⟨k, hk⟩⟩,
     fun h =>
      let h' := (firstHitNeg_def w S).mp h
      ⟨h'.1, fun k => h'.2 k.1 k.isLt⟩⟩

/-- The finite set of `{+2, -1}` step sequences of length `3 * N + S` hitting `-S` for the first
time at time `3 * N + S` (`{\sf Path}^{\star}[3N+S, S]`, `arkiv_version.tex:804, 811`). -/
def hittingPaths (N S : ℕ) : Finset (Fin (3 * N + S) → ℤ) :=
  (StepTwoNegOnePaths N S).filter fun w => firstHitNeg w S

/-- Membership characterization for `hittingPaths`. -/
@[simp]
theorem mem_hittingPaths_iff {N S : ℕ} {w : Fin (3 * N + S) → ℤ} :
    w ∈ hittingPaths N S ↔ w ∈ StepTwoNegOnePaths N S ∧ firstHitNeg w S := by
  simp [hittingPaths]

/-- The Cycle Lemma count `Q[3N, S] = C(3N + S, N) * (S / (3N + S))`
(`arkiv_version.tex:790`). -/
noncomputable def pathCountQ (N S : ℕ) : ℝ :=
  ((Nat.choose (3 * N + S) N : ℝ)) * ((S : ℝ) / ((3 * N + S : ℕ) : ℝ))

/-- Definitional characterization of `pathCountQ`. -/
theorem pathCountQ_def (N S : ℕ) :
    pathCountQ N S = ((Nat.choose (3 * N + S) N : ℝ)) * ((S : ℝ) / ((3 * N + S : ℕ) : ℝ)) := by
  rfl

private theorem sum_two_neg_one_eq {L : ℕ} {w : Fin L → ℤ}
    (hw : ∀ i : Fin L, w i = 2 ∨ w i = -1) :
    ∑ i : Fin L, w i = 3 * ((Finset.univ.filter fun i : Fin L => w i = 2).card : ℤ) - (L : ℤ) := by
  let A := Finset.univ.filter fun i : Fin L => w i = 2
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L => w i = 2) w)
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin L => w i = 2), w i = 2 * (A.card : ℤ) := by
    calc ∑ i ∈ A, w i = ∑ _i ∈ A, (2 : ℤ) :=
          Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
      _ = (A.card : ℤ) * 2 := by simp
      _ = 2 * (A.card : ℤ) := by ring
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬ w i = 2), w i =
      -((Finset.univ.filter (fun i : Fin L => ¬ w i = 2)).card : ℤ) := by
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬ w i = 2), w i
        = ∑ _i ∈ Finset.univ.filter (fun i : Fin L => ¬ w i = 2), (-1 : ℤ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne := (Finset.mem_filter.mp hi).2
          rcases hw i with h | h
          · exact absurd h hne
          · exact h
      _ = -((Finset.univ.filter (fun i : Fin L => ¬ w i = 2)).card : ℤ) := by simp
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin L))) (p := fun i : Fin L => w i = 2)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hcardZ : (A.card : ℤ) + ((Finset.univ.filter (fun i : Fin L => ¬ w i = 2)).card : ℤ) =
      (L : ℤ) := by
    exact_mod_cast hcard
  linarith

/-- Total number of `{+2, -1}` paths of length `3 * N + S` ending at `-S` is `C(3N + S, N)`
(`arkiv_version.tex:811`). -/
theorem card_stepTwoNegOnePaths (N S : ℕ) :
    (StepTwoNegOnePaths N S).card = Nat.choose (3 * N + S) N := by
  let T := (Finset.univ : Finset (Fin (3 * N + S))).powersetCard N
  have hcard : (StepTwoNegOnePaths N S).card = T.card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i : Fin (3 * N + S) => w i = 2)
      ?_ ?_ ?_
    · intro w hw
      rw [mem_stepTwoNegOnePaths_iff] at hw
      have hsum := sum_two_neg_one_eq hw.1
      rw [hw.2] at hsum
      have hA : (Finset.univ.filter fun i : Fin (3 * N + S) => w i = 2).card = N := by omega
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      rw [mem_stepTwoNegOnePaths_iff] at hw₁ hw₂
      funext i
      have hiff : w₁ i = 2 ↔ w₂ i = 2 := by
        have := Finset.ext_iff.mp heq i
        simpa using this
      rcases hw₁.1 i with h1 | h1 <;> rcases hw₂.1 i with h2 | h2
      · rw [h1, h2]
      · exact absurd (hiff.mp h1) (by omega)
      · exact absurd (hiff.mpr h2) (by omega)
      · rw [h1, h2]
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      let w : Fin (3 * N + S) → ℤ := fun i => if i ∈ A then 2 else -1
      have hw_vals : ∀ i : Fin (3 * N + S), w i = 2 ∨ w i = -1 := by
        intro i; dsimp only [w]; split_ifs <;> simp
      have hfilt : Finset.univ.filter (fun i : Fin (3 * N + S) => w i = 2) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
        split_ifs with hi <;> simp [hi]
      have hw_sum : ∑ i : Fin (3 * N + S), w i = -(S : ℤ) := by
        rw [sum_two_neg_one_eq hw_vals, hfilt, hA.2]; omega
      exact ⟨w, mem_stepTwoNegOnePaths_iff.mpr ⟨hw_vals, hw_sum⟩, hfilt⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! #### Reversal-negation bridge to `Combinatorics.card_posPrefixSums_rotate_eq` -/

private def revNeg {L : ℕ} (w : Fin L → ℤ) : List ℤ :=
  (List.ofFn w).reverse.map Neg.neg

private theorem revNeg_length {L : ℕ} (w : Fin L → ℤ) : (revNeg w).length = L := by
  simp [revNeg]

private theorem revNeg_getElem {L : ℕ} (w : Fin L → ℤ) {i : ℕ} (hi : i < L) :
    (revNeg w)[i]'(by rw [revNeg_length]; exact hi) = -w ⟨L - 1 - i, by omega⟩ := by
  simp [revNeg, List.getElem_reverse]

private theorem pathPos_eq_take_ofFn_sum {L : ℕ} (w : Fin L → ℤ) :
    ∀ k : ℕ, k ≤ L → pathPos w k = ((List.ofFn w).take k).sum
  | 0, _ => by simp
  | k + 1, hk => by
    have hlt : k < L := hk
    rw [pathPos_succ w hlt, pathPos_eq_take_ofFn_sum w k hlt.le,
      List.take_succ_eq_append_getElem (by simp [hlt]), List.sum_append, List.sum_singleton]
    simp

private theorem revNeg_sum {L : ℕ} (w : Fin L → ℤ) :
    (revNeg w).sum = -(∑ i : Fin L, w i) := by
  have hmap : ∀ l : List ℤ, (l.map Neg.neg).sum = -l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  rw [revNeg, hmap, List.sum_reverse, ← List.take_length (l := List.ofFn w),
    List.length_ofFn, ← pathPos_eq_take_ofFn_sum w L le_rfl, pathPos_length]

private theorem revNeg_take_sum {L : ℕ} (w : Fin L → ℤ) {p : ℕ} (hp : p ≤ L) :
    ((revNeg w).take p).sum = pathPos w (L - p) - pathPos w L := by
  have hmap : ∀ l : List ℤ, (l.map Neg.neg).sum = -l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  have htake : (List.ofFn w).reverse.take p = ((List.ofFn w).drop (L - p)).reverse := by
    have hlen : ((List.ofFn w).drop (L - p)).reverse.length = p := by
      simp [List.length_drop, List.length_ofFn]; omega
    conv_lhs => rw [← List.take_append_drop (L - p) (List.ofFn w), List.reverse_append]
    rw [List.take_append_of_le_length hlen.ge, List.take_of_length_le hlen.le]
  rw [revNeg, ← List.map_take, hmap, htake, List.sum_reverse]
  have hsplit : ((List.ofFn w).take (L - p)).sum + ((List.ofFn w).drop (L - p)).sum =
      (List.ofFn w).sum := by
    rw [← List.sum_append, List.take_append_drop]
  have hfull : (List.ofFn w).sum = pathPos w L := by
    rw [← List.take_length (l := List.ofFn w), List.length_ofFn,
      ← pathPos_eq_take_ofFn_sum w L le_rfl]
  rw [← pathPos_eq_take_ofFn_sum w (L - p) (Nat.sub_le L p), hfull] at hsplit
  omega

private theorem firstHitNeg_iff_hasPosPrefixSums {N S : ℕ} {w : Fin (3 * N + S) → ℤ}
    (hw : w ∈ StepTwoNegOnePaths N S) :
    firstHitNeg w S ↔ Combinatorics.HasPosPrefixSums (revNeg w) := by
  rw [mem_stepTwoNegOnePaths_iff] at hw
  rw [firstHitNeg_def, Combinatorics.hasPosPrefixSums_def, revNeg_length]
  have hend : pathPos w (3 * N + S) = -(S : ℤ) := by rw [pathPos_length, hw.2]
  constructor
  · intro ⟨_, hlt⟩ p hp1 hp2
    rw [revNeg_take_sum w hp2, hend]
    have := hlt (3 * N + S - p) (by omega)
    omega
  · intro hpos
    refine ⟨hend, fun k hk => ?_⟩
    have hp := hpos (3 * N + S - k) (by omega) (by omega)
    rw [revNeg_take_sum w (by omega), show 3 * N + S - (3 * N + S - k) = k by omega, hend] at hp
    omega

private def rotIdx {L : ℕ} (hL : 0 < L) (j : Fin L) (m : Fin L) : Fin L :=
  ⟨(m.1 + (L - j.1)) % L, Nat.mod_lt _ hL⟩

private def rotIdxInv {L : ℕ} (hL : 0 < L) (j : Fin L) (m : Fin L) : Fin L :=
  ⟨(m.1 + j.1) % L, Nat.mod_lt _ hL⟩

private theorem rotIdx_left_inv {L : ℕ} (hL : 0 < L) (j m : Fin L) :
    rotIdxInv hL j (rotIdx hL j m) = m := by
  apply Fin.ext
  simp only [rotIdxInv, rotIdx]
  rw [Nat.mod_add_mod, show m.1 + (L - j.1) + j.1 = m.1 + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]

private theorem rotIdx_right_inv {L : ℕ} (hL : 0 < L) (j m : Fin L) :
    rotIdx hL j (rotIdxInv hL j m) = m := by
  apply Fin.ext
  simp only [rotIdxInv, rotIdx]
  rw [Nat.mod_add_mod, show m.1 + j.1 + (L - j.1) = m.1 + L by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]

private def rotIdxEquiv {L : ℕ} (hL : 0 < L) (j : Fin L) : Fin L ≃ Fin L :=
  ⟨rotIdx hL j, rotIdxInv hL j, rotIdx_left_inv hL j, rotIdx_right_inv hL j⟩

private def rotPath {L : ℕ} (hL : 0 < L) (j : Fin L) (w : Fin L → ℤ) : Fin L → ℤ :=
  fun m => w (rotIdx hL j m)

private theorem rotPath_mem_stepTwoNegOnePaths {N S : ℕ} (hL : 0 < 3 * N + S)
    (j : Fin (3 * N + S)) {w : Fin (3 * N + S) → ℤ} (hw : w ∈ StepTwoNegOnePaths N S) :
    rotPath hL j w ∈ StepTwoNegOnePaths N S := by
  rw [mem_stepTwoNegOnePaths_iff] at hw ⊢
  refine ⟨fun m => hw.1 (rotIdx hL j m), ?_⟩
  rw [show (∑ m : Fin (3 * N + S), rotPath hL j w m) =
      ∑ m : Fin (3 * N + S), w (rotIdxEquiv hL j m) from rfl,
    Equiv.sum_comp (rotIdxEquiv hL j) w, hw.2]

private theorem revNeg_rotPath {L : ℕ} (hL : 0 < L) (j : Fin L) (w : Fin L → ℤ) :
    revNeg (rotPath hL j w) = (revNeg w).rotate j.1 := by
  apply List.ext_getElem
  · simp [revNeg_length]
  · intro i hi1 hi2
    have hi : i < L := by rw [revNeg_length] at hi1; exact hi1
    rw [revNeg_getElem (rotPath hL j w) hi, List.getElem_rotate]
    have hmod : (i + j.1) % L < L := Nat.mod_lt _ hL
    have hidx : (revNeg w)[(i + j.1) % (revNeg w).length]'(by rw [revNeg_length]; exact hmod) =
        -w ⟨L - 1 - (i + j.1) % L, by omega⟩ := by
      have h1 := revNeg_getElem w hmod
      convert h1 using 2
      simp [revNeg_length]
    rw [hidx]
    simp only [rotPath, rotIdx]
    congr 2
    apply Fin.ext
    dsimp only
    by_cases hsum : i + j.1 < L
    · rw [Nat.mod_eq_of_lt hsum,
        show L - 1 - i + (L - j.1) = (L - 1 - (i + j.1)) + L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hge : L ≤ i + j.1 := by omega
      have hlt2 : i + j.1 - L < L := by omega
      have hmod_eq : (i + j.1) % L = i + j.1 - L := by
        have h1 : i + j.1 = (i + j.1 - L) + L := by omega
        calc (i + j.1) % L = ((i + j.1 - L) + L) % L := by rw [← h1]
          _ = (i + j.1 - L) % L := Nat.add_mod_right _ _
          _ = i + j.1 - L := Nat.mod_eq_of_lt hlt2
      rw [hmod_eq, show L - 1 - i + (L - j.1) = L - 1 - (i + j.1 - L) by omega,
        Nat.mod_eq_of_lt (by omega)]

/-- Exact natural-number Cycle Lemma count for `{+2, -1}` hitting paths
(`arkiv_version.tex:794-795, 811`): `(3N + S) * |hittingPaths N S| = S * C(3N + S, N)`. -/
theorem mul_card_hittingPaths (N S : ℕ) (hS : 0 < S) :
    (3 * N + S) * (hittingPaths N S).card = S * Nat.choose (3 * N + S) N := by
  set L := 3 * N + S
  have hL : 0 < L := by omega
  let P := ((StepTwoNegOnePaths N S) ×ˢ (Finset.univ : Finset (Fin L))).filter
    fun p => Combinatorics.HasPosPrefixSums ((revNeg p.1).rotate p.2.1)
  have hcount1 : P.card = (StepTwoNegOnePaths N S).card * S := by
    rw [Finset.card_filter, Finset.sum_product]
    have hinner : ∀ w ∈ StepTwoNegOnePaths N S,
        ∑ j : Fin L, (if Combinatorics.HasPosPrefixSums ((revNeg w).rotate j.1) then 1 else 0) =
          S := by
      intro w hw
      rw [← Finset.card_filter]
      have hw' := mem_stepTwoNegOnePaths_iff.mp hw
      have hstep : ∀ x ∈ revNeg w, x ≤ 1 := by
        intro x hx
        simp only [revNeg, List.mem_map, List.mem_reverse, List.mem_ofFn] at hx
        rcases hx with ⟨y, ⟨i, rfl⟩, rfl⟩
        rcases hw'.1 i with h | h <;> omega
      have hsum : (revNeg w).sum = (S : ℤ) := by rw [revNeg_sum, hw'.2]; omega
      have hcycle := Combinatorics.card_posPrefixSums_rotate_eq hstep hS hsum
      have hlen : (revNeg w).length = L := revNeg_length w
      refine Eq.trans ?_ hcycle
      refine Finset.card_bij (fun j _ => Fin.cast hlen.symm j) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, hj.2⟩
      · intro j₁ _ j₂ _ heq
        exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact ⟨Fin.cast hlen j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩,
          by ext; simp⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hcount2 : P.card = L * (hittingPaths N S).card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hinner : ∀ j : Fin L,
        ∑ w ∈ StepTwoNegOnePaths N S,
          (if Combinatorics.HasPosPrefixSums ((revNeg w).rotate j.1) then 1 else 0) =
          (hittingPaths N S).card := by
      intro j
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun w _ => rotPath hL j w) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_filter] at hw
        have hmem := rotPath_mem_stepTwoNegOnePaths hL j hw.1
        rw [mem_hittingPaths_iff]
        refine ⟨hmem, (firstHitNeg_iff_hasPosPrefixSums hmem).mpr ?_⟩
        rw [revNeg_rotPath hL j w]
        exact hw.2
      · intro w₁ _ w₂ _ heq
        funext m
        have := congrFun heq (rotIdxInv hL j m)
        simpa [rotPath, rotIdx_right_inv] using this
      · intro w' hw'
        rw [mem_hittingPaths_iff] at hw'
        let w : Fin L → ℤ := fun m => w' (rotIdxInv hL j m)
        have hw_mem : w ∈ StepTwoNegOnePaths N S := by
          have hw'1 := mem_stepTwoNegOnePaths_iff.mp hw'.1
          rw [mem_stepTwoNegOnePaths_iff]
          refine ⟨fun m => hw'1.1 (rotIdxInv hL j m), ?_⟩
          rw [show (∑ m : Fin L, w m) = ∑ m : Fin L, w' ((rotIdxEquiv hL j).symm m) from rfl,
            Equiv.sum_comp (rotIdxEquiv hL j).symm w', hw'1.2]
        have hrot : rotPath hL j w = w' := by
          funext m
          simp [rotPath, w, rotIdx_left_inv]
        have hpos : Combinatorics.HasPosPrefixSums ((revNeg w).rotate j.1) := by
          rw [← revNeg_rotPath hL j w, hrot]
          exact (firstHitNeg_iff_hasPosPrefixSums hw'.1).mp hw'.2
        exact ⟨w, Finset.mem_filter.mpr ⟨hw_mem, hpos⟩, hrot⟩
    calc ∑ j : Fin L, ∑ w ∈ StepTwoNegOnePaths N S,
            (if Combinatorics.HasPosPrefixSums ((revNeg w).rotate j.1) then 1 else 0)
        = ∑ _j : Fin L, (hittingPaths N S).card :=
          Finset.sum_congr rfl fun j _ => hinner j
      _ = L * (hittingPaths N S).card := by simp
  rw [← hcount2, hcount1, card_stepTwoNegOnePaths, mul_comm]

/-- Real-valued Cycle Lemma count for `{+2, -1}` hitting paths (`arkiv_version.tex:794-795`):
`|(hittingPaths N S)| = Q[3N, S]`. -/
theorem card_hittingPaths (N S : ℕ) (hS : 0 < S) :
    ((hittingPaths N S).card : ℝ) = pathCountQ N S := by
  have hnat := mul_card_hittingPaths N S hS
  have hreal : ((3 * N + S : ℕ) : ℝ) * ((hittingPaths N S).card : ℝ) =
      (S : ℝ) * (Nat.choose (3 * N + S) N : ℝ) := by
    exact_mod_cast hnat
  have hpos : ((3 * N + S : ℕ) : ℝ) ≠ 0 := by positivity
  rw [pathCountQ_def]
  field_simp
  linarith

/-! #### First-passage splitting bijection and convolution (`arkiv_version.tex:796, 813-821`) -/

private theorem exists_hit_le {L : ℕ} (w : Fin L → ℤ) (S₁ : ℕ) (hL : pathPos w L ≤ -(S₁ : ℤ)) :
    ((Finset.range (L + 1)).filter fun t => pathPos w t ≤ -(S₁ : ℤ)).Nonempty :=
  ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self L), hL⟩⟩

private def firstHitTime {L : ℕ} (w : Fin L → ℤ) (S₁ : ℕ)
    (hL : pathPos w L ≤ -(S₁ : ℤ)) : ℕ :=
  ((Finset.range (L + 1)).filter fun t => pathPos w t ≤ -(S₁ : ℤ)).min'
    (exists_hit_le w S₁ hL)

private theorem firstHitTime_le {L : ℕ} (w : Fin L → ℤ) (S₁ : ℕ)
    (hL : pathPos w L ≤ -(S₁ : ℤ)) :
    firstHitTime w S₁ hL ≤ L := by
  have hm := Finset.min'_mem _ (exists_hit_le w S₁ hL)
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)

private theorem pathPos_firstHitTime_le {L : ℕ} (w : Fin L → ℤ) (S₁ : ℕ)
    (hL : pathPos w L ≤ -(S₁ : ℤ)) :
    pathPos w (firstHitTime w S₁ hL) ≤ -(S₁ : ℤ) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (exists_hit_le w S₁ hL))).2

private theorem lt_pathPos_of_lt_firstHitTime {L : ℕ} (w : Fin L → ℤ) (S₁ : ℕ)
    (hL : pathPos w L ≤ -(S₁ : ℤ)) {t : ℕ} (ht : t < firstHitTime w S₁ hL) :
    -(S₁ : ℤ) < pathPos w t := by
  by_contra hle
  push Not at hle
  have htL : t < L + 1 := lt_of_lt_of_le ht (Nat.le_succ_of_le (firstHitTime_le w S₁ hL))
  have hmem : t ∈ (Finset.range (L + 1)).filter fun s => pathPos w s ≤ -(S₁ : ℤ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htL, hle⟩
  exact absurd (Finset.min'_le _ t hmem) (not_le.mpr ht)

private theorem firstHitTime_eq_of_spec {L : ℕ} (w : Fin L → ℤ) (S₁ : ℕ)
    (hL : pathPos w L ≤ -(S₁ : ℤ)) {τ : ℕ} (hτL : τ ≤ L)
    (hτ_le : pathPos w τ ≤ -(S₁ : ℤ))
    (hτ_lt : ∀ t < τ, -(S₁ : ℤ) < pathPos w t) :
    firstHitTime w S₁ hL = τ := by
  apply le_antisymm
  · exact Finset.min'_le _ τ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hτL),
      hτ_le⟩)
  · by_contra hlt
    push Not at hlt
    have := hτ_lt _ hlt
    have := pathPos_firstHitTime_le w S₁ hL
    omega

private theorem pathPos_firstHitTime_eq {L : ℕ} {w : Fin L → ℤ} {S₁ S₂ : ℕ}
    (hw : ∀ i : Fin L, w i = 2 ∨ w i = -1) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hend : pathPos w L = -((S₁ + S₂ : ℕ) : ℤ)) :
    let hL : pathPos w L ≤ -(S₁ : ℤ) := by omega
    0 < firstHitTime w S₁ hL ∧ firstHitTime w S₁ hL < L ∧
      pathPos w (firstHitTime w S₁ hL) = -(S₁ : ℤ) := by
  intro hL
  set τ := firstHitTime w S₁ hL
  have hτ_le_L : τ ≤ L := firstHitTime_le w S₁ hL
  have hτ_pos : 0 < τ := by
    by_contra h0
    have hτ0 : τ = 0 := by omega
    have hle := pathPos_firstHitTime_le w S₁ hL
    change pathPos w τ ≤ -(S₁ : ℤ) at hle
    rw [hτ0, pathPos_zero] at hle
    omega
  have hprev : -(S₁ : ℤ) < pathPos w (τ - 1) :=
    lt_pathPos_of_lt_firstHitTime w S₁ hL (by omega)
  have hstep : pathPos w τ = pathPos w (τ - 1) + w ⟨τ - 1, by omega⟩ := by
    have := pathPos_succ w (k := τ - 1) (by omega)
    rwa [show τ - 1 + 1 = τ by omega] at this
  have hval : pathPos w τ = -(S₁ : ℤ) := by
    have hle := pathPos_firstHitTime_le w S₁ hL
    change pathPos w τ ≤ -(S₁ : ℤ) at hle
    rcases hw ⟨τ - 1, by omega⟩ with h | h <;> omega
  have hτ_lt_L : τ < L := by
    by_contra hge
    have hτL : τ = L := by omega
    rw [hτL, hend] at hval
    omega
  exact ⟨hτ_pos, hτ_lt_L, hval⟩

private def prefixPath {L τ : ℕ} (hτ : τ ≤ L) (w : Fin L → ℤ) : Fin τ → ℤ :=
  fun i => w ⟨i.1, lt_of_lt_of_le i.isLt hτ⟩

private def suffixPath {L τ M : ℕ} (hLM : τ + M = L) (w : Fin L → ℤ) : Fin M → ℤ :=
  fun i => w ⟨τ + i.1, by omega⟩

private def concatPath {M₁ M₂ L : ℕ} (hL : M₁ + M₂ = L)
    (w₁ : Fin M₁ → ℤ) (w₂ : Fin M₂ → ℤ) : Fin L → ℤ :=
  fun i => if h : i.1 < M₁ then w₁ ⟨i.1, h⟩ else w₂ ⟨i.1 - M₁, by omega⟩

private theorem pathPos_prefixPath {L τ : ℕ} (hτ : τ ≤ L) (w : Fin L → ℤ) {t : ℕ} (ht : t ≤ τ) :
    pathPos (prefixPath hτ w) t = pathPos w t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pathPos_succ (prefixPath hτ w) (by omega), pathPos_succ w (by omega), ih (by omega)]
    rfl

private theorem pathPos_suffixPath {L τ M : ℕ} (hLM : τ + M = L) (w : Fin L → ℤ)
    {t : ℕ} (ht : t ≤ M) :
    pathPos (suffixPath hLM w) t = pathPos w (τ + t) - pathPos w τ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pathPos_succ (suffixPath hLM w) (by omega), ih (by omega),
      show τ + (t + 1) = (τ + t) + 1 by omega, pathPos_succ w (by omega)]
    dsimp only [suffixPath]
    ring

private theorem pathPos_concatPath_le {M₁ M₂ L : ℕ} (hL : M₁ + M₂ = L)
    (w₁ : Fin M₁ → ℤ) (w₂ : Fin M₂ → ℤ) {t : ℕ} (ht : t ≤ M₁) :
    pathPos (concatPath hL w₁ w₂) t = pathPos w₁ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pathPos_succ (concatPath hL w₁ w₂) (by omega), pathPos_succ w₁ (by omega), ih (by omega)]
    simp [concatPath, show t < M₁ by omega]

private theorem pathPos_concatPath_ge {M₁ M₂ L : ℕ} (hL : M₁ + M₂ = L)
    (w₁ : Fin M₁ → ℤ) (w₂ : Fin M₂ → ℤ) {t : ℕ} (ht : t ≤ M₂) :
    pathPos (concatPath hL w₁ w₂) (M₁ + t) = pathPos w₁ M₁ + pathPos w₂ t := by
  induction t with
  | zero => simp [pathPos_concatPath_le hL w₁ w₂ le_rfl]
  | succ t ih =>
    rw [show M₁ + (t + 1) = (M₁ + t) + 1 by omega,
      pathPos_succ (concatPath hL w₁ w₂) (by omega), ih (by omega),
      pathPos_succ w₂ (by omega)]
    have hnot : ¬ (M₁ + t < M₁) := by omega
    simp only [concatPath, dite_eq_right hnot, Nat.add_sub_cancel_left]
    ring

private theorem prefix_len_eq_three_mul_add {L τ S₁ : ℕ} {w : Fin L → ℤ}
    (hτ : τ ≤ L) (hw : ∀ i : Fin L, w i = 2 ∨ w i = -1) (hsum : pathPos w τ = -(S₁ : ℤ)) :
    ∃ k : ℕ, τ = 3 * k + S₁ := by
  let p := prefixPath hτ w
  have hp_vals : ∀ i : Fin τ, p i = 2 ∨ p i = -1 := fun i => hw ⟨i.1, lt_of_lt_of_le i.isLt hτ⟩
  have hp_sum : ∑ i : Fin τ, p i = -(S₁ : ℤ) := by
    rw [← pathPos_length p, pathPos_prefixPath hτ w le_rfl, hsum]
  have h3 := sum_two_neg_one_eq hp_vals
  rw [hp_sum] at h3
  exact ⟨(Finset.univ.filter fun i : Fin τ => p i = 2).card, by omega⟩

private theorem sigma_path_eq {N S₁ S₂ : ℕ} {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {p₁ : (Fin (3 * k₁ + S₁) → ℤ) × (Fin (3 * (N - k₁) + S₂) → ℤ)}
    {p₂ : (Fin (3 * k₂ + S₁) → ℤ) × (Fin (3 * (N - k₂) + S₂) → ℤ)}
    (h1 : ∀ (i : ℕ) (hi₁ : i < 3 * k₁ + S₁) (hi₂ : i < 3 * k₂ + S₁),
      p₁.1 ⟨i, hi₁⟩ = p₂.1 ⟨i, hi₂⟩)
    (h2 : ∀ (i : ℕ) (hi₁ : i < 3 * (N - k₁) + S₂) (hi₂ : i < 3 * (N - k₂) + S₂),
      p₁.2 ⟨i, hi₁⟩ = p₂.2 ⟨i, hi₂⟩) :
    (⟨k₁, p₁⟩ : Σ k : ℕ, (Fin (3 * k + S₁) → ℤ) × (Fin (3 * (N - k) + S₂) → ℤ)) =
      ⟨k₂, p₂⟩ := by
  subst hk
  congr 1
  ext i
  · exact h1 i.1 i.isLt i.isLt
  · exact h2 i.1 i.isLt i.isLt

private theorem sigma_path_inj {N S₁ S₂ : ℕ} {k₁ k₂ : ℕ}
    {p₁ : (Fin (3 * k₁ + S₁) → ℤ) × (Fin (3 * (N - k₁) + S₂) → ℤ)}
    {p₂ : (Fin (3 * k₂ + S₁) → ℤ) × (Fin (3 * (N - k₂) + S₂) → ℤ)}
    (h : (⟨k₁, p₁⟩ : Σ k : ℕ, (Fin (3 * k + S₁) → ℤ) × (Fin (3 * (N - k) + S₂) → ℤ)) =
      ⟨k₂, p₂⟩) :
    k₁ = k₂ ∧
      (∀ (i : ℕ) (hi₁ : i < 3 * k₁ + S₁) (hi₂ : i < 3 * k₂ + S₁),
        p₁.1 ⟨i, hi₁⟩ = p₂.1 ⟨i, hi₂⟩) ∧
      (∀ (i : ℕ) (hi₁ : i < 3 * (N - k₁) + S₂) (hi₂ : i < 3 * (N - k₂) + S₂),
        p₁.2 ⟨i, hi₁⟩ = p₂.2 ⟨i, hi₂⟩) := by
  rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hp⟩
  cases eq_of_heq hp
  exact ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- First-passage convolution identity at the exact `ℕ` cardinality level
(`arkiv_version.tex:813-821`). -/
theorem card_hittingPaths_convolution (N S₁ S₂ : ℕ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
    (hittingPaths N (S₁ + S₂)).card =
      ∑ k ∈ Finset.range (N + 1),
        (hittingPaths k S₁).card * (hittingPaths (N - k) S₂).card := by
  set S := S₁ + S₂
  set L := 3 * N + S
  let Target := (Finset.range (N + 1)).sigma fun k =>
    hittingPaths k S₁ ×ˢ hittingPaths (N - k) S₂
  have htarget_card : Target.card =
      ∑ k ∈ Finset.range (N + 1),
        (hittingPaths k S₁).card * (hittingPaths (N - k) S₂).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => Finset.card_product _ _
  rw [← htarget_card]
  have hmap_aux : ∀ (w : Fin L → ℤ) (hw : w ∈ hittingPaths N S),
      ∃ (k : ℕ) (hk : k ≤ N) (hτ : 3 * k + S₁ ≤ L),
        firstHitTime w S₁ (by
          have hw' := (mem_hittingPaths_iff.mp hw).2
          rw [hw'.1]; omega) = 3 * k + S₁ ∧
        prefixPath hτ w ∈ hittingPaths k S₁ ∧
        suffixPath (show (3 * k + S₁) + (3 * (N - k) + S₂) = L by omega) w ∈
          hittingPaths (N - k) S₂ := by
    intro w hw
    have hw_step := mem_stepTwoNegOnePaths_iff.mp (mem_hittingPaths_iff.mp hw).1
    have hw_hit := (mem_hittingPaths_iff.mp hw).2
    have hL_le : pathPos w L ≤ -(S₁ : ℤ) := by rw [hw_hit.1]; omega
    have hprops := pathPos_firstHitTime_eq hw_step.1 hS₁ hS₂ hw_hit.1
    set τ := firstHitTime w S₁ hL_le
    have hτ_lt_L : τ < L := hprops.2.1
    have hτ_val : pathPos w τ = -(S₁ : ℤ) := hprops.2.2
    obtain ⟨k, hk_eq⟩ := prefix_len_eq_three_mul_add hτ_lt_L.le hw_step.1 hτ_val
    have hkN : k ≤ N := by
      have hsuf_sum : pathPos (suffixPath (show τ + (L - τ) = L by omega) w) (L - τ) =
          -(S₂ : ℤ) := by
        rw [pathPos_suffixPath _ w le_rfl, Nat.add_sub_of_le hτ_lt_L.le, hw_hit.1, hτ_val]
        omega
      have hsuf_vals : ∀ i : Fin (L - τ),
          suffixPath (show τ + (L - τ) = L by omega) w i = 2 ∨
          suffixPath (show τ + (L - τ) = L by omega) w i = -1 :=
        fun i => hw_step.1 ⟨τ + i.1, by omega⟩
      have h3 := sum_two_neg_one_eq hsuf_vals
      rw [← pathPos_length, hsuf_sum] at h3
      omega
    have hτ_le : 3 * k + S₁ ≤ L := by omega
    have hLM : (3 * k + S₁) + (3 * (N - k) + S₂) = L := by omega
    refine ⟨k, hkN, hτ_le, hk_eq, ?_, ?_⟩
    · rw [mem_hittingPaths_iff, mem_stepTwoNegOnePaths_iff, firstHitNeg_def]
      refine ⟨⟨fun i => hw_step.1 ⟨i.1, by omega⟩, ?_⟩, ?_, ?_⟩
      · rw [← pathPos_length, pathPos_prefixPath hτ_le w le_rfl, ← hk_eq, hτ_val]
      · rw [pathPos_prefixPath hτ_le w le_rfl, ← hk_eq, hτ_val]
      · intro t ht
        rw [pathPos_prefixPath hτ_le w ht.le]
        exact lt_pathPos_of_lt_firstHitTime w S₁ hL_le (by omega)
    · rw [mem_hittingPaths_iff, mem_stepTwoNegOnePaths_iff, firstHitNeg_def]
      refine ⟨⟨fun i => hw_step.1 ⟨3 * k + S₁ + i.1, by omega⟩, ?_⟩, ?_, ?_⟩
      · rw [← pathPos_length, pathPos_suffixPath hLM w le_rfl, hLM, hw_hit.1, ← hk_eq, hτ_val]
        omega
      · rw [pathPos_suffixPath hLM w le_rfl, hLM, hw_hit.1, ← hk_eq, hτ_val]
        omega
      · intro t ht
        rw [pathPos_suffixPath hLM w ht.le, ← hk_eq, hτ_val]
        have hlt := hw_hit.2 (τ + t) (by omega)
        omega
  refine Finset.card_bij
    (fun (w : Fin L → ℤ) (hw : w ∈ hittingPaths N S) =>
      let hL_le : pathPos w L ≤ -(S₁ : ℤ) := by
        rw [(mem_hittingPaths_iff.mp hw).2.1]; omega
      let τ := firstHitTime w S₁ hL_le
      let k := (τ - S₁) / 3
      let hτ_le : 3 * k + S₁ ≤ L := by
        rcases hmap_aux w hw with ⟨k', _, hτ', hk', _, _⟩
        have : k = k' := by omega
        rw [this]; exact hτ'
      let hLM : (3 * k + S₁) + (3 * (N - k) + S₂) = L := by
        rcases hmap_aux w hw with ⟨k', hkN', _, hk', _, _⟩
        have : k = k' := by omega
        omega
      (⟨k, (prefixPath hτ_le w, suffixPath hLM w)⟩ :
        Σ k : ℕ, (Fin (3 * k + S₁) → ℤ) × (Fin (3 * (N - k) + S₂) → ℤ)))
    ?_ ?_ ?_
  · intro w hw
    rcases hmap_aux w hw with ⟨k', hkN', hτ', hk', hpre, hsuf⟩
    have hval_k : ∀ hp1 : pathPos w L ≤ -(S₁ : ℤ), (firstHitTime w S₁ hp1 - S₁) / 3 = k' := by
      intro hp1; rw [hk']; omega
    simp only [Target, Finset.mem_sigma, Finset.mem_range, Finset.mem_product]
    generalize_proofs hp1 hp2 hp3
    have hk_eq := hval_k hp1
    revert hp2 hp3
    rw [hk_eq]
    intro hp2 hp3
    exact ⟨by omega, hpre, hsuf⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rcases hmap_aux w₁ hw₁ with ⟨k₁, hkN₁, hτ₁, hk₁, _, _⟩
    rcases hmap_aux w₂ hw₂ with ⟨k₂, hkN₂, hτ₂, hk₂, _, _⟩
    rcases sigma_path_inj heq with ⟨hkeq, hpre_eq, hsuf_eq⟩
    have hk1 : (firstHitTime w₁ S₁ (by rw [(mem_hittingPaths_iff.mp hw₁).2.1]; omega) - S₁) / 3 =
        k₁ := by rw [hk₁]; omega
    have hk2 : (firstHitTime w₂ S₁ (by rw [(mem_hittingPaths_iff.mp hw₂).2.1]; omega) - S₁) / 3 =
        k₂ := by rw [hk₂]; omega
    funext i
    by_cases hi : i.1 < 3 * k₁ + S₁
    · have hi1 : i.1 < 3 * ((firstHitTime w₁ S₁
          (by rw [(mem_hittingPaths_iff.mp hw₁).2.1]; omega) - S₁) / 3) + S₁ := by omega
      have hi2 : i.1 < 3 * ((firstHitTime w₂ S₁
          (by rw [(mem_hittingPaths_iff.mp hw₂).2.1]; omega) - S₁) / 3) + S₁ := by omega
      simpa [prefixPath] using hpre_eq i.1 hi1 hi2
    · set m₁ := 3 * ((firstHitTime w₁ S₁
        (by rw [(mem_hittingPaths_iff.mp hw₁).2.1]; omega) - S₁) / 3) + S₁
      set m₂ := 3 * ((firstHitTime w₂ S₁
        (by rw [(mem_hittingPaths_iff.mp hw₂).2.1]; omega) - S₁) / 3) + S₁
      have hj1 : i.1 - m₁ < 3 * (N - (firstHitTime w₁ S₁
          (by rw [(mem_hittingPaths_iff.mp hw₁).2.1]; omega) - S₁) / 3) + S₂ := by omega
      have hj2 : i.1 - m₁ < 3 * (N - (firstHitTime w₂ S₁
          (by rw [(mem_hittingPaths_iff.mp hw₂).2.1]; omega) - S₁) / 3) + S₂ := by omega
      have h2 := hsuf_eq (i.1 - m₁) hj1 hj2
      simp only [suffixPath] at h2
      calc w₁ i = w₁ ⟨m₁ + (i.1 - m₁), by omega⟩ := congrArg w₁ (Fin.ext (by dsimp only; omega))
        _ = w₂ ⟨m₂ + (i.1 - m₁), by omega⟩ := h2
        _ = w₂ i := congrArg w₂ (Fin.ext (by dsimp only; omega))
  · rintro ⟨k, ⟨w₁, w₂⟩⟩ hmem
    simp only [Target, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hmem
    rcases hmem with ⟨hkN_lt, hw₁, hw₂⟩
    have hkN : k ≤ N := Nat.lt_succ_iff.mp hkN_lt
    have hLM : (3 * k + S₁) + (3 * (N - k) + S₂) = L := by omega
    let w := concatPath hLM w₁ w₂
    have hw₁_step := mem_stepTwoNegOnePaths_iff.mp (mem_hittingPaths_iff.mp hw₁).1
    have hw₁_hit := (mem_hittingPaths_iff.mp hw₁).2
    have hw₂_step := mem_stepTwoNegOnePaths_iff.mp (mem_hittingPaths_iff.mp hw₂).1
    have hw₂_hit := (mem_hittingPaths_iff.mp hw₂).2
    have hw_end : pathPos w L = -(S : ℤ) := by
      have h1 := pathPos_concatPath_ge hLM w₁ w₂ le_rfl
      rw [hLM] at h1
      change pathPos (concatPath hLM w₁ w₂) L = -(S : ℤ)
      rw [h1, hw₁_hit.1, hw₂_hit.1]
      omega
    have hw_mem : w ∈ hittingPaths N S := by
      rw [mem_hittingPaths_iff, mem_stepTwoNegOnePaths_iff, firstHitNeg_def]
      refine ⟨⟨fun i => ?_, ?_⟩, ?_, ?_⟩
      · dsimp only [w, concatPath]
        split_ifs with hi
        · exact hw₁_step.1 ⟨i.1, hi⟩
        · exact hw₂_step.1 ⟨i.1 - (3 * k + S₁), by omega⟩
      · rw [← pathPos_length]; exact hw_end
      · exact hw_end
      · intro t ht
        by_cases htk : t < 3 * k + S₁
        · rw [pathPos_concatPath_le hLM w₁ w₂ htk.le]
          have := hw₁_hit.2 t htk
          omega
        · have ht' : t - (3 * k + S₁) < 3 * (N - k) + S₂ := by omega
          rw [show t = (3 * k + S₁) + (t - (3 * k + S₁)) by omega,
            pathPos_concatPath_ge hLM w₁ w₂ ht'.le, hw₁_hit.1]
          have := hw₂_hit.2 (t - (3 * k + S₁)) ht'
          omega
    refine ⟨w, hw_mem, ?_⟩
    have hL_le : pathPos w L ≤ -(S₁ : ℤ) := by rw [hw_end]; omega
    have hτ_eq : firstHitTime w S₁ hL_le = 3 * k + S₁ := by
      apply firstHitTime_eq_of_spec w S₁ hL_le (by omega)
      · rw [pathPos_concatPath_le hLM w₁ w₂ le_rfl, hw₁_hit.1]
      · intro t ht
        rw [pathPos_concatPath_le hLM w₁ w₂ ht.le]
        exact hw₁_hit.2 t ht
    have hk_eq : (firstHitTime w S₁ hL_le - S₁) / 3 = k := by rw [hτ_eq]; omega
    refine sigma_path_eq hk_eq (fun i hi₁ hi₂ => ?_) (fun i hi₁ hi₂ => ?_)
    · simp only [w, prefixPath, concatPath, dite_eq_left hi₂]
    · have hk_eq' : ∀ hp : pathPos (concatPath hLM w₁ w₂) L ≤ -(S₁ : ℤ),
          (firstHitTime (concatPath hLM w₁ w₂) S₁ hp - S₁) / 3 = k := fun _ => hk_eq
      have hnot : ∀ hp : pathPos (concatPath hLM w₁ w₂) L ≤ -(S₁ : ℤ),
          ¬ (3 * ((firstHitTime (concatPath hLM w₁ w₂) S₁ hp - S₁) / 3) + S₁ + i <
            3 * k + S₁) := fun hp => by rw [hk_eq' hp]; omega
      simp only [w, suffixPath, concatPath, dite_eq_right (hnot _)]
      congr 1
      apply Fin.ext
      dsimp only
      rw [hk_eq']
      omega

/-- First-passage convolution identity for `Q[3N, S]` (`arkiv_version.tex:796, 813-821`):
`Q[3N, S₁ + S₂] = ∑_{k=0}^N Q[3k, S₁] * Q[3(N - k), S₂]`. -/
theorem pathCountQ_convolution (N S₁ S₂ : ℕ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) :
    pathCountQ N (S₁ + S₂) =
      ∑ k ∈ Finset.range (N + 1), pathCountQ k S₁ * pathCountQ (N - k) S₂ := by
  rw [← card_hittingPaths N (S₁ + S₂) (by omega), card_hittingPaths_convolution N S₁ S₂ hS₁ hS₂]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [card_hittingPaths k S₁ hS₁, card_hittingPaths (N - k) S₂ hS₂]

/-! ### Recurrence identity for `pSeq` (`arkiv_version.tex:771-793`) -/

/-- Base value `p_0 = 1` (`arkiv_version.tex:770`). -/
@[simp]
theorem pSeq_zero : pSeq 0 = 1 := by
  rw [pSeq_def]
  norm_num [Nat.factorial]

private theorem pathCountQ_eq_factorial (N S : ℕ) (hS : 0 < S) :
    pathCountQ N S =
      (S : ℝ) * (Nat.factorial (3 * N + S - 1) : ℝ) /
        ((Nat.factorial N : ℝ) * (Nat.factorial (2 * N + S) : ℝ)) := by
  rw [pathCountQ_def]
  have hchoose := Nat.choose_mul_factorial_mul_factorial (show N ≤ 3 * N + S by omega)
  have hsub : 3 * N + S - N = 2 * N + S := by omega
  rw [hsub] at hchoose
  have hfac : Nat.factorial (3 * N + S) = (3 * N + S) * Nat.factorial (3 * N + S - 1) := by
    have h1 := Nat.factorial_succ (3 * N + S - 1)
    rwa [show 3 * N + S - 1 + 1 = 3 * N + S by omega] at h1
  rw [hfac] at hchoose
  have hchooseR : (Nat.choose (3 * N + S) N : ℝ) * (Nat.factorial N : ℝ) *
      (Nat.factorial (2 * N + S) : ℝ) =
      ((3 * N + S : ℕ) : ℝ) * (Nat.factorial (3 * N + S - 1) : ℝ) := by
    exact_mod_cast hchoose
  have hpos : ((3 * N + S : ℕ) : ℝ) ≠ 0 := by positivity
  have hfn : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hf2n : (Nat.factorial (2 * N + S) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2 * N + S)
  field_simp
  nlinarith

/-- Convolution recurrence for the bi-pointed parabola sequence `p_n`
(`arkiv_version.tex:771-793`). -/
theorem pSeq_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    pSeq n = ∑ k ∈ Finset.range n,
      ((Nat.choose (n - 1) k : ℝ)) * pSeq k * pSeq (n - 1 - k) *
        ∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) * t ^ (3 * k) * (1 - t) ^ (3 * (n - 1 - k)) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hconv := pathCountQ_convolution N 2 2 (by decide) (by decide)
  have hconv' : pathCountQ N 4 =
      ∑ k ∈ Finset.range (N + 1), pathCountQ k 2 * pathCountQ (N - k) 2 := hconv
  let C : ℝ := (12 : ℝ) ^ (N + 2) * (Nat.factorial N : ℝ) /
    (24 * (Nat.factorial (3 * N + 3) : ℝ))
  have hscaled := congrArg (C * ·) hconv'
  rw [Finset.mul_sum] at hscaled
  have hlhs : C * pathCountQ N 4 = pSeq (N + 1) := by
    rw [pathCountQ_eq_factorial N 4 (by decide), pSeq_def]
    simp only [C, show 3 * N + 4 - 1 = 3 * N + 3 by omega,
      show 2 * N + 4 = 2 * (N + 1) + 2 by omega, show N + 1 + 1 = N + 2 by omega]
    have hfN : (Nat.factorial N : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
    have hf3 : (Nat.factorial (3 * N + 3) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (3 * N + 3)
    have hf2 : (Nat.factorial (2 * (N + 1) + 2) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * (N + 1) + 2)
    field_simp
    ring
  have hrhs : ∀ k ∈ Finset.range (N + 1),
      C * (pathCountQ k 2 * pathCountQ (N - k) 2) =
        ((Nat.choose N k : ℝ)) * pSeq k * pSeq (N - k) *
          ∫ t in (0 : ℝ)..1, (6 * t * (1 - t)) * t ^ (3 * k) * (1 - t) ^ (3 * (N - k)) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hint : (∫ t in (0 : ℝ)..1,
          (6 * t * (1 - t)) * t ^ (3 * k) * (1 - t) ^ (3 * (N - k))) =
        6 * ∫ t in (0 : ℝ)..1, t ^ (3 * k + 1) * (1 - t) ^ (3 * (N - k) + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [pow_succ, pow_succ]
      ring
    rw [hint, beta_nat_integral (3 * k + 1) (3 * (N - k) + 1),
      show 3 * k + 1 + (3 * (N - k) + 1) + 1 = 3 * N + 3 by omega,
      pathCountQ_eq_factorial k 2 (by decide), pathCountQ_eq_factorial (N - k) 2 (by decide),
      pSeq_def, pSeq_def]
    simp only [C, show 3 * k + 2 - 1 = 3 * k + 1 by omega,
      show 3 * (N - k) + 2 - 1 = 3 * (N - k) + 1 by omega]
    have hchoose := Nat.choose_mul_factorial_mul_factorial hkN
    have hchooseR : (Nat.choose N k : ℝ) * (Nat.factorial k : ℝ) *
        (Nat.factorial (N - k) : ℝ) = (Nat.factorial N : ℝ) := by
      exact_mod_cast hchoose
    have hpow : (12 : ℝ) ^ (k + 1) * (12 : ℝ) ^ (N - k + 1) = (12 : ℝ) ^ (N + 2) := by
      rw [← pow_add, show k + 1 + (N - k + 1) = N + 2 by omega]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hfNk : (Nat.factorial (N - k) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (N - k)
    have hf2k : (Nat.factorial (2 * k + 2) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * k + 2)
    have hf2Nk : (Nat.factorial (2 * (N - k) + 2) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (2 * (N - k) + 2)
    have hf3 : (Nat.factorial (3 * N + 3) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (3 * N + 3)
    rw [← hchooseR, ← hpow]
    field_simp
    ring
  rw [← hlhs, hscaled]
  exact Finset.sum_congr rfl hrhs

end

end Papers.arxiv_2411_08456
