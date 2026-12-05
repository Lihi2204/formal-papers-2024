module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Wang, "Tight Streaming Lower Bounds
   for Deterministic Approximate Counting", arXiv:2406.12149, https://arxiv.org/abs/2406.12149,
   DOI: https://doi.org/10.1145/3821634. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Simplex Counts and Binomial Inequalities for Approximate Counting

This module develops the finite integer-simplex counting identities, potential-function
telescoping sums, and real-variable binomial and power inequalities needed for the streaming
lower bounds on deterministic approximate counting in `arXiv:2406.12149`.

## Main definitions

- `Papers.arxiv_2406_12149.simplexFinset`: the integer simplex
  `{x : Fin d → ℕ | ∑ j, x j ≤ t}`.

## Main results

- `Papers.arxiv_2406_12149.simplexFinset_card`: cardinality `(t + d).choose d`.
- `Papers.arxiv_2406_12149.sum_simplexFinset_min`: layer-cake evaluation of
  `∑ x ∈ simplexFinset d n, min M (n - ∑ j, x j)`.
- `Papers.arxiv_2406_12149.sum_Ico_choose_add`,
  `Papers.arxiv_2406_12149.sum_range_max_zero_choose_sub_eq`,
  `Papers.arxiv_2406_12149.le_sum_range_max_zero_choose_sub`: hockey-stick telescoping
  identities and lower bounds.
- `Papers.arxiv_2406_12149.ringChoose_real_eq_prod`,
  `Papers.arxiv_2406_12149.ringChoose_real_mono`,
  `Papers.arxiv_2406_12149.pow_div_factorial_le_ringChoose`,
  `Papers.arxiv_2406_12149.pow_div_le_ringChoose_div_choose`,
  `Papers.arxiv_2406_12149.one_add_quad_le_pow`,
  `Papers.arxiv_2406_12149.choose_two_mul_sub_one_le_pow`,
  `Papers.arxiv_2406_12149.factorial_le_two_mul_pred_pow`,
  `Papers.arxiv_2406_12149.smallErr_m_ge_k_of_small_w_bound`,
  `Papers.arxiv_2406_12149.kPar_width_interpolation`: real binomial and power inequalities
  for Sections 4 and 5 of `arXiv:2406.12149`.
-/

public section

namespace Papers.arxiv_2406_12149

section Simplex

/-- The integer simplex `{x : Fin d → ℕ | ∑ j, x j ≤ t}`. -/
def simplexFinset (d t : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (t + 1)).filter fun x ↦ ∑ j : Fin d, x j ≤ t

@[simp, grind =]
theorem mem_simplexFinset {d t : ℕ} {x : Fin d → ℕ} :
    x ∈ simplexFinset d t ↔ ∑ j : Fin d, x j ≤ t := by
  simp only [simplexFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro h j
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h

/-- Monotonicity of `simplexFinset` in the total-sum bound `t`. -/
theorem simplexFinset_mono {d t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    simplexFinset d t₁ ⊆ simplexFinset d t₂ := by
  intro x hx
  rw [mem_simplexFinset] at hx ⊢
  exact hx.trans h

/-- At `t = 0`, the integer simplex consists solely of the zero vector. -/
theorem simplexFinset_zero (d : ℕ) : simplexFinset d 0 = {0} := by
  ext x
  simp only [mem_simplexFinset, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
    true_implies, Finset.mem_singleton, funext_iff, Pi.zero_apply]

/-- Cardinality of the integer simplex: `#(simplexFinset d t) = (t + d).choose d`. -/
theorem simplexFinset_card (d t : ℕ) : (simplexFinset d t).card = (t + d).choose d := by
  induction d generalizing t with
  | zero =>
    have h0 : simplexFinset 0 t = {0} := by
      ext x
      simp only [mem_simplexFinset, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
        Finset.mem_singleton, true_iff]
      exact Subsingleton.elim _ _
    simp [h0]
  | succ d ih =>
    let S : Finset ((_ : ℕ) × (Fin d → ℕ)) :=
      (Finset.range (t + 1)).sigma fun a ↦ simplexFinset d (t - a)
    have hcard : S.card = (simplexFinset (d + 1) t).card := by
      refine Finset.card_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨ha, hy⟩
        rw [Finset.mem_range, Nat.lt_succ_iff] at ha
        rw [mem_simplexFinset] at hy ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · rintro ⟨a₁, y₁⟩ _ ⟨a₂, y₂⟩ _ heq
        have ha : a₁ = a₂ := by simpa using congrFun heq 0
        have hy : y₁ = y₂ := funext fun j ↦ by simpa using congrFun heq j.succ
        subst ha
        subst hy
        rfl
      · intro x hx
        rw [mem_simplexFinset, Fin.sum_univ_succ] at hx
        refine ⟨⟨x 0, fun j ↦ x j.succ⟩, Finset.mem_sigma.mpr ?_, ?_⟩
        · simp only [Finset.mem_range, mem_simplexFinset]
          exact ⟨by omega, by omega⟩
        · ext i
          refine Fin.cases rfl (fun _ ↦ rfl) i
    rw [← hcard, Finset.card_sigma]
    simp_rw [ih]
    have href : ∑ a ∈ Finset.range (t + 1), (t - a + d).choose d =
        ∑ a ∈ Finset.range (t + 1), (a + d).choose d := by
      simpa using Finset.sum_range_reflect (fun a ↦ (a + d).choose d) (t + 1)
    rw [href, Nat.sum_range_add_choose, add_assoc]

private lemma sum_range_choose_add (n d : ℕ) :
    ∑ t ∈ Finset.range n, (t + d).choose d = (n + d).choose (d + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.sum_range_add_choose n d]
    congr 1
    omega

/-- Layer-cake evaluation of `∑ x ∈ simplexFinset d n, min M (n - ∑ j, x j)` for `M ≤ n`. -/
theorem sum_simplexFinset_min (d n M : ℕ) (hM : M ≤ n) :
    ∑ x ∈ simplexFinset d n, min M (n - ∑ j : Fin d, x j) =
      (n + d).choose (d + 1) - (n - M + d).choose (d + 1) := by
  have hlayer : ∀ b : ℕ, min M b = ∑ s ∈ Finset.range M, if s < b then 1 else 0 := by
    intro b
    rw [← Finset.card_filter]
    have hfilt : (Finset.range M).filter (fun s ↦ s < b) = Finset.range (min M b) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    rw [hfilt, Finset.card_range]
  simp_rw [hlayer]
  rw [Finset.sum_comm]
  have hterm : ∀ s ∈ Finset.range M,
      (∑ x ∈ simplexFinset d n, if s < n - ∑ j : Fin d, x j then 1 else 0) =
        (n - 1 - s + d).choose d := by
    intro s hs
    have hsM : s < M := Finset.mem_range.mp hs
    rw [← Finset.card_filter]
    have hfilt : (simplexFinset d n).filter (fun x ↦ s < n - ∑ j : Fin d, x j) =
        simplexFinset d (n - 1 - s) := by
      ext x
      simp only [Finset.mem_filter, mem_simplexFinset]
      omega
    rw [hfilt, simplexFinset_card]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.eq_zero_or_pos M with rfl | _
  · simp
  · have href : ∑ s ∈ Finset.range M, (n - 1 - s + d).choose d =
        ∑ t ∈ Finset.Ico (n - M) n, (t + d).choose d := by
      rw [← Nat.Ico_zero_eq_range]
      have hsub := Finset.sum_Ico_reflect (fun t ↦ (t + d).choose d) 0 (m := M) (n := n - 1)
        (by omega)
      simp only [Nat.sub_zero] at hsub
      rw [show n - 1 + 1 - M = n - M by omega, show n - 1 + 1 = n by omega] at hsub
      exact hsub
    rw [href]
    have hsplit := Finset.sum_range_add_sum_Ico (fun t ↦ (t + d).choose d) (Nat.sub_le n M)
    rw [sum_range_choose_add (n - M) d, sum_range_choose_add n d] at hsplit
    omega

/-- Interval hockey-stick sum over `Finset.Ico (m + 1) n` for `m < n`. -/
theorem sum_Ico_choose_add (m n d : ℕ) (hmn : m < n) :
    ∑ t ∈ Finset.Ico (m + 1) n, (t + d).choose d =
      (n + d).choose (d + 1) - (m + d + 1).choose (d + 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun t ↦ (t + d).choose d) (by omega : m + 1 ≤ n)
  rw [sum_range_choose_add (m + 1) d, sum_range_choose_add n d,
    show m + 1 + d = m + d + 1 by omega] at hsplit
  omega

/-- Exact integer potential telescoping sum when `(m + d).choose d ≤ w` and
`w < (t + d).choose d` for all `t ∈ Ico (m + 1) n`. -/
theorem sum_range_max_zero_choose_sub_eq {m n d w : ℕ} (hmn : m < n)
    (hmw : (m + d).choose d ≤ w) (hgt : ∀ t ∈ Finset.Ico (m + 1) n, w < (t + d).choose d) :
    ∑ t ∈ Finset.range n, max (0 : ℤ) (((t + d).choose d : ℤ) - w) =
      ((n + d).choose (d + 1) : ℤ) - ((m + d + 1).choose (d + 1) : ℤ) -
        ((n - m - 1 : ℕ) : ℤ) * w := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ n)]
  have hzero : ∑ t ∈ Finset.range (m + 1), max (0 : ℤ) (((t + d).choose d : ℤ) - w) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hch : (t + d).choose d ≤ w := (Nat.choose_le_choose d (by omega)).trans hmw
    have hle : ((t + d).choose d : ℤ) - w ≤ 0 := by
      have : ((t + d).choose d : ℤ) ≤ w := by exact_mod_cast hch
      linarith
    exact max_eq_left hle
  have hpos : ∑ t ∈ Finset.Ico (m + 1) n, max (0 : ℤ) (((t + d).choose d : ℤ) - w) =
      ∑ t ∈ Finset.Ico (m + 1) n, (((t + d).choose d : ℤ) - w) := by
    refine Finset.sum_congr rfl fun t ht ↦ max_eq_right ?_
    have : (w : ℤ) < (t + d).choose d := by exact_mod_cast hgt t ht
    linarith
  rw [hzero, zero_add, hpos, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hsum : ∑ t ∈ Finset.Ico (m + 1) n, ((t + d).choose d : ℤ) =
      ((n + d).choose (d + 1) : ℤ) - ((m + d + 1).choose (d + 1) : ℤ) := by
    have hnat := sum_Ico_choose_add m n d hmn
    have hle : (m + d + 1).choose (d + 1) ≤ (n + d).choose (d + 1) :=
      Nat.choose_le_choose (d + 1) (by omega)
    have hint : ((∑ t ∈ Finset.Ico (m + 1) n, (t + d).choose d : ℕ) : ℤ) =
        (((n + d).choose (d + 1) - (m + d + 1).choose (d + 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [hle] at hint
    exact hint
  rw [hsum, show n - (m + 1) = n - m - 1 by omega]

/-- Lower bound form of the integer potential telescoping sum for `m < n`. -/
theorem le_sum_range_max_zero_choose_sub {m n d w : ℕ} (hmn : m < n) :
    ((n + d).choose (d + 1) : ℤ) - ((m + d + 1).choose (d + 1) : ℤ) -
        ((n - m - 1 : ℕ) : ℤ) * w ≤
      ∑ t ∈ Finset.range n, max (0 : ℤ) (((t + d).choose d : ℤ) - w) := by
  have hsub : Finset.Ico (m + 1) n ⊆ Finset.range n := fun t ht ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
  have h1 : ∑ t ∈ Finset.Ico (m + 1) n, (((t + d).choose d : ℤ) - w) ≤
      ∑ t ∈ Finset.Ico (m + 1) n, max (0 : ℤ) (((t + d).choose d : ℤ) - w) :=
    Finset.sum_le_sum fun _ _ ↦ le_max_right _ _
  have h2 : ∑ t ∈ Finset.Ico (m + 1) n, max (0 : ℤ) (((t + d).choose d : ℤ) - w) ≤
      ∑ t ∈ Finset.range n, max (0 : ℤ) (((t + d).choose d : ℤ) - w) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_left _ _
  have hsum : ∑ t ∈ Finset.Ico (m + 1) n, (((t + d).choose d : ℤ) - w) =
      ((n + d).choose (d + 1) : ℤ) - ((m + d + 1).choose (d + 1) : ℤ) -
        ((n - m - 1 : ℕ) : ℤ) * w := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hnat := sum_Ico_choose_add m n d hmn
    have hle : (m + d + 1).choose (d + 1) ≤ (n + d).choose (d + 1) :=
      Nat.choose_le_choose (d + 1) (by omega)
    have hint : ((∑ t ∈ Finset.Ico (m + 1) n, (t + d).choose d : ℕ) : ℤ) =
        (((n + d).choose (d + 1) - (m + d + 1).choose (d + 1) : ℕ) : ℤ) := by
      exact_mod_cast hnat
    push_cast [hle] at hint
    rw [hint, show n - (m + 1) = n - m - 1 by omega]
  exact hsum ▸ (h1.trans h2)

end Simplex

section BinomialInequalities

private lemma descPochhammer_smeval_real_eq_prod (x : ℝ) (j : ℕ) :
    (descPochhammer ℤ j).smeval x = ∏ m ∈ Finset.range j, (x - (m : ℝ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp

/-- Falling-factorial formula for the real binomial coefficient `Ring.choose x k`. -/
theorem ringChoose_real_eq_prod (x : ℝ) (k : ℕ) :
    Ring.choose x k = (∏ i ∈ Finset.range k, (x - (i : ℝ))) / (k.factorial : ℝ) := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose x k
  rw [descPochhammer_smeval_real_eq_prod, nsmul_eq_mul] at h
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  exact eq_div_of_mul_eq hfac (by linarith)

/-- Monotonicity of `Ring.choose · k` on `[k - 1, ∞)`. -/
theorem ringChoose_real_mono {r₁ r₂ : ℝ} {k : ℕ}
    (h1 : ((k - 1 : ℕ) : ℝ) ≤ r₁) (h12 : r₁ ≤ r₂) :
    Ring.choose r₁ k ≤ Ring.choose r₂ k := by
  rw [ringChoose_real_eq_prod, ringChoose_real_eq_prod]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) (fun i _ ↦ by linarith)
  have hi_le : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
  linarith

/-- Lower bound `x ^ k / k! ≤ Ring.choose (x + k - 1) k` for `0 ≤ x`. -/
theorem pow_div_factorial_le_ringChoose {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Ring.choose (x + k - 1) k := by
  rw [ringChoose_real_eq_prod]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc x ^ k = ∏ _ ∈ Finset.range k, x := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, (x + (k : ℝ) - 1 - (i : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hx) fun i hi ↦ ?_
      have hi_le : (i : ℝ) ≤ (k : ℝ) - 1 := by
        have hk1 : 1 ≤ k := Nat.one_le_of_lt (Finset.mem_range.mp hi)
        have hlt : i ≤ k - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
        have hcast : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hlt
        rwa [Nat.cast_sub hk1, Nat.cast_one] at hcast
      linarith

/-- Ratio bound `(A / B) ^ k ≤ Ring.choose A k / (B.choose k)` for `1 ≤ k ≤ B ≤ A`. -/
theorem pow_div_le_ringChoose_div_choose {A : ℝ} {B k : ℕ} (hk : 1 ≤ k) (hkB : k ≤ B)
    (hBA : (B : ℝ) ≤ A) :
    (A / B) ^ k ≤ Ring.choose A k / (B.choose k : ℝ) := by
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hk.trans hkB
  have hA_nonneg : 0 ≤ A / (B : ℝ) := div_nonneg (hBpos.le.trans hBA) hBpos.le
  have hB_prod : (B.choose k : ℝ) =
      (∏ i ∈ Finset.range k, ((B : ℝ) - (i : ℝ))) / (k.factorial : ℝ) := by
    rw [← Ring.choose_natCast, ringChoose_real_eq_prod]
  have hfact_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ringChoose_real_eq_prod, hB_prod, div_div_div_cancel_right₀ hfact_ne,
    ← Finset.prod_div_distrib]
  calc (A / (B : ℝ)) ^ k
      = ∏ _ ∈ Finset.range k, (A / (B : ℝ)) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, (A - (i : ℝ)) / ((B : ℝ) - (i : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hA_nonneg) fun i hi ↦ ?_
      have hi_lt : i < B := (Finset.mem_range.mp hi).trans_le hkB
      have hBi_pos : (0 : ℝ) < (B : ℝ) - (i : ℝ) := by
        have : (i : ℝ) < (B : ℝ) := by exact_mod_cast hi_lt
        linarith
      rw [div_le_div_iff₀ hBpos hBi_pos]
      have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith

/-- Quadratic lower bound `1 + k * t + (k * (k - 1) / 2) * t ^ 2 ≤ (1 + t) ^ k` for `t ≥ 0`. -/
theorem one_add_quad_le_pow {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    1 + (k : ℝ) * t + ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 2 ≤ (1 + t) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1t : 0 ≤ 1 + t := by linarith
    have hmul : (1 + (k : ℝ) * t + ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 2) * (1 + t) ≤
        (1 + t) ^ (k + 1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ih h1t
    have hnat : k * (k - 1) + 2 * k = (k + 1) * k := by
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    have hcast : ((k * (k - 1) : ℕ) : ℝ) / 2 + (k : ℝ) =
        (((k + 1) * ((k + 1) - 1) : ℕ) : ℝ) / 2 := by
      have hnat' : ((k * (k - 1) + 2 * k : ℕ) : ℝ) = (((k + 1) * k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.add_sub_cancel]
      push_cast at hnat' ⊢
      linarith
    have ht3 : 0 ≤ ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 3 := by positivity
    have hexp : 1 + ((k + 1 : ℕ) : ℝ) * t + (((k + 1) * ((k + 1) - 1) : ℕ) : ℝ) / 2 * t ^ 2 ≤
        (1 + (k : ℝ) * t + ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 2) * (1 + t) := by
      have hlin : (1 + (k : ℝ) * t + ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 2) * (1 + t) =
          1 + ((k + 1 : ℕ) : ℝ) * t +
            (((k * (k - 1) : ℕ) : ℝ) / 2 + (k : ℝ)) * t ^ 2 +
            ((k * (k - 1) : ℕ) : ℝ) / 2 * t ^ 3 := by
        push_cast
        ring
      rw [hlin, hcast]
      linarith
    exact hexp.trans hmul

/-- Upper bound `((2 * k - 1).choose (k - 1) : ℝ) ≤ 8 ^ k / 20` for `2 ≤ k`. -/
theorem choose_two_mul_sub_one_le_pow {k : ℕ} (hk : 2 ≤ k) :
    (((2 * k - 1).choose (k - 1)) : ℝ) ≤ (8 : ℝ) ^ k / 20 := by
  have hnat : 20 * (2 * k - 1).choose (k - 1) ≤ 8 ^ k := by
    rcases eq_or_lt_of_le hk with rfl | hk3
    · norm_num
    · have hmid : (2 * k - 1).choose (k - 1) ≤ 4 ^ (k - 1) := by
        have h := Nat.choose_middle_le_pow (k - 1)
        rwa [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at h
      have hpow2 : 4 ≤ 2 ^ (k - 1) := by
        have hle : 2 ≤ k - 1 := by omega
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hle
      have h8 : 8 ^ k = 8 * (2 ^ (k - 1) * 4 ^ (k - 1)) := by
        rw [← Nat.mul_pow, show 2 * 4 = 8 by norm_num, ← Nat.pow_succ',
          Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      calc 20 * (2 * k - 1).choose (k - 1)
          ≤ 20 * 4 ^ (k - 1) := Nat.mul_le_mul_left 20 hmid
        _ ≤ 8 * (4 * 4 ^ (k - 1)) := by
          have : 20 ≤ 8 * 4 := by norm_num
          calc 20 * 4 ^ (k - 1) ≤ (8 * 4) * 4 ^ (k - 1) := Nat.mul_le_mul_right _ this
            _ = 8 * (4 * 4 ^ (k - 1)) := by ring
        _ ≤ 8 * (2 ^ (k - 1) * 4 ^ (k - 1)) :=
          Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hpow2)
        _ = 8 ^ k := h8.symm
  have hreal : (20 : ℝ) * (((2 * k - 1).choose (k - 1)) : ℝ) ≤ (8 : ℝ) ^ k := by
    exact_mod_cast hnat
  linarith

/-- Factorial upper bound `(k.factorial : ℝ) ≤ 2 * (k - 1 : ℕ) ^ (k - 1)` for `2 ≤ k`. -/
theorem factorial_le_two_mul_pred_pow {k : ℕ} (hk : 2 ≤ k) :
    (k.factorial : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) ^ (k - 1) := by
  have hnat : ∀ m : ℕ, 1 ≤ m → (m + 1).factorial ≤ 2 * m ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hbern : 2 * m ^ m ≤ (m + 1) ^ m := by
        have h1 : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
          have hdiv_nonneg : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
          have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / (m : ℝ)) m
          have hmul_eq : (m : ℝ) * (1 / (m : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
          linarith
        have hm_pow : (0 : ℝ) ≤ (m : ℝ) ^ m := by positivity
        have h2 : (2 : ℝ) * (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ m := by
          have hdiv : (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m = ((m + 1 : ℕ) : ℝ) ^ m := by
            have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            rw [← mul_pow, add_mul, one_mul, one_div_mul_cancel hm_ne, Nat.cast_add, Nat.cast_one]
          calc (2 : ℝ) * (m : ℝ) ^ m
              ≤ (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := mul_le_mul_of_nonneg_right h1 hm_pow
            _ = ((m + 1 : ℕ) : ℝ) ^ m := hdiv
        exact_mod_cast h2
      have hstep : (m + 2) * m ^ m ≤ (m + 1) ^ (m + 1) := by
        calc (m + 2) * m ^ m
            ≤ (2 * m + 2) * m ^ m := Nat.mul_le_mul_right _ (by omega)
          _ = (m + 1) * (2 * m ^ m) := by ring
          _ ≤ (m + 1) * (m + 1) ^ m := Nat.mul_le_mul_left _ hbern
          _ = (m + 1) ^ (m + 1) := by rw [pow_succ']
      calc (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
        _ ≤ (m + 2) * (2 * m ^ m) := Nat.mul_le_mul_left _ ih
        _ = 2 * ((m + 2) * m ^ m) := by ring
        _ ≤ 2 * (m + 1) ^ (m + 1) := Nat.mul_le_mul_left 2 hstep
  have hfinal := hnat (k - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hfinal
  exact_mod_cast hfinal

/-- In the small-error regime (`k ≥ 2`, `n ≥ 10 * k`, `w ≥ 1`, `Δ ≤ n / (10 * (k - 1))`),
the small-width lower bound implies `((2 * k - 1).choose (k - 1) : ℝ) ≤ w`. -/
theorem smallErr_m_ge_k_of_small_w_bound {k n w : ℕ} {Δ : ℝ} (hk : 2 ≤ k) (hn : 10 * k ≤ n)
    (hw : 1 ≤ w) (hΔ_le : Δ ≤ (n : ℝ) / (10 * ((k : ℝ) - 1)))
    (hΔ_ge : (n : ℝ) / (2 * ((k : ℝ) - 1)) -
        (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
          ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ)) ≤ Δ) :
    (((2 * k - 1).choose (k - 1)) : ℝ) ≤ (w : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw
  have hcomb : (n : ℝ) / (2 * ((k : ℝ) - 1)) - (n : ℝ) / (10 * ((k : ℝ) - 1)) ≤
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
        ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
    linarith
  have hmul_k1 : (4 / 5 : ℝ) * (n : ℝ) ≤
      (k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
    have h2k1 : (0 : ℝ) < 2 * ((k : ℝ) - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hcomb h2k1.le
    have hleft : ((n : ℝ) / (2 * ((k : ℝ) - 1)) - (n : ℝ) / (10 * ((k : ℝ) - 1))) *
        (2 * ((k : ℝ) - 1)) = (4 / 5 : ℝ) * (n : ℝ) := by
      field_simp
      ring
    have hright : ((k.factorial : ℝ) ^ (1 / (k : ℝ)) / (2 * ((k : ℝ) - 1)) *
        ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ))) * (2 * ((k : ℝ) - 1)) =
        (k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
      field_simp
    linarith
  have hpow : ((4 / 5 : ℝ) * (n : ℝ)) ^ k ≤
      ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) hmul_k1 k
  have hrhs_eq : ((k.factorial : ℝ) ^ (1 / (k : ℝ)) * ((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ))) ^ k =
      (k.factorial : ℝ) * ((n : ℝ) * (w : ℝ)) := by
    have hfact_nonneg : 0 ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
    have hnw_nonneg : 0 ≤ ((n * w : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [mul_pow, ← Real.rpow_natCast ((k.factorial : ℝ) ^ (1 / (k : ℝ))) k,
      ← Real.rpow_natCast (((n * w : ℕ) : ℝ) ^ (1 / (k : ℝ))) k,
      ← Real.rpow_mul hfact_nonneg, ← Real.rpow_mul hnw_nonneg,
      one_div_mul_cancel hk_pos.ne', Real.rpow_one, Real.rpow_one, Nat.cast_mul]
  rw [hrhs_eq, mul_pow] at hpow
  have hpow_n : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow_n] at hpow
  have hw_ge_div : (4 / 5 : ℝ) ^ k * (n : ℝ) ^ (k - 1) / (k.factorial : ℝ) ≤ (w : ℝ) := by
    have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [div_le_iff₀ hfact_pos]
    nlinarith [show (4 / 5 : ℝ) ^ k * ((n : ℝ) ^ (k - 1) * (n : ℝ)) ≤
        (k.factorial : ℝ) * ((n : ℝ) * (w : ℝ)) from hpow]
  have hn_ge_ten : ((10 * (k - 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by omega : 10 * (k - 1) ≤ n)
  have hpow_ten : ((10 * (k - 1) : ℕ) : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hn_ge_ten (k - 1)
  have hfact_le := factorial_le_two_mul_pred_pow hk
  have hk1_nat_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have hk1_pow_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) ^ (k - 1) := pow_pos hk1_nat_pos _
  have h8_le : (8 : ℝ) ^ k / 20 ≤ (4 / 5 : ℝ) ^ k * (n : ℝ) ^ (k - 1) / (k.factorial : ℝ) := by
    have hnum : (4 / 5 : ℝ) ^ k * ((10 * (k - 1) : ℕ) : ℝ) ^ (k - 1) ≤
        (4 / 5 : ℝ) ^ k * (n : ℝ) ^ (k - 1) :=
      mul_le_mul_of_nonneg_left hpow_ten (by positivity)
    have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdiv1 : (4 / 5 : ℝ) ^ k * ((10 * (k - 1) : ℕ) : ℝ) ^ (k - 1) / (k.factorial : ℝ) ≤
        (4 / 5 : ℝ) ^ k * (n : ℝ) ^ (k - 1) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_right hnum hfact_pos.le
    have hdiv2 : (4 / 5 : ℝ) ^ k * ((10 * (k - 1) : ℕ) : ℝ) ^ (k - 1) /
        (2 * ((k - 1 : ℕ) : ℝ) ^ (k - 1)) ≤
        (4 / 5 : ℝ) ^ k * ((10 * (k - 1) : ℕ) : ℝ) ^ (k - 1) / (k.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hfact_pos hfact_le
    have heq8 : (4 / 5 : ℝ) ^ k * ((10 * (k - 1) : ℕ) : ℝ) ^ (k - 1) /
        (2 * ((k - 1 : ℕ) : ℝ) ^ (k - 1)) = (8 : ℝ) ^ k / 20 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      have h10k : (10 : ℝ) ^ k = (10 : ℝ) ^ (k - 1) * 10 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h8k : (8 : ℝ) ^ k = (4 / 5 : ℝ) ^ k * (10 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [h8k, h10k]
      have hk1_ne : ((k - 1 : ℕ) : ℝ) ^ (k - 1) ≠ 0 := hk1_pow_pos.ne'
      field_simp
      ring
    exact heq8 ▸ hdiv2.trans hdiv1
  exact (choose_two_mul_sub_one_le_pow hk).trans (h8_le.trans hw_ge_div)

/-- Width interpolation bound for `k`-parallel approximate counting:
for `k ≥ 1`, `n ≥ 3 * k`, `w ≥ 1`, if `(2 : ℝ) ^ k ≤ w` and
`(43 / 243 : ℝ) * ((n / 10 : ℕ) + 1 : ℝ) ^ (k / 10 + 1) / (2 : ℝ) ^ k ≤ w`,
then `(n : ℝ) ^ ((k : ℝ) / 60) ≤ (w : ℝ)`. -/
theorem kPar_width_interpolation {k n w : ℕ} (hk : 1 ≤ k) (hn : 3 * k ≤ n) (hw : 1 ≤ w)
    (h2 : (2 : ℝ) ^ k ≤ (w : ℝ))
    (hbound : (43 / 243 : ℝ) * ((n / 10 : ℕ) + 1 : ℝ) ^ (k / 10 + 1) / (2 : ℝ) ^ k ≤ (w : ℝ)) :
    (n : ℝ) ^ ((k : ℝ) / 60) ≤ (w : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast hw
  have hpow60 : (n : ℝ) ^ k ≤ (w : ℝ) ^ 60 := by
    by_cases hn10 : n < 10
    · have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ 60 := by
        have : n ≤ 2 ^ 60 := by omega
        exact_mod_cast this
      calc (n : ℝ) ^ k ≤ ((2 : ℝ) ^ 60) ^ k := pow_le_pow_left₀ hn_pos.le hn_le k
        _ = ((2 : ℝ) ^ k) ^ 60 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (w : ℝ) ^ 60 := pow_le_pow_left₀ (by positivity) h2 60
    · have hn_ge10 : 10 ≤ n := by omega
      have hn_div_ge1 : (1 : ℝ) ≤ (n : ℝ) / 10 := by
        have : (10 : ℝ) ≤ n := by exact_mod_cast hn_ge10
        linarith
      let q : ℕ := k / 10 + 1
      have hkq : k ≤ 10 * q := by omega
      have hdiv_le : (n : ℝ) / 10 ≤ ((n / 10 : ℕ) + 1 : ℝ) := by
        have hnat : n ≤ 10 * (n / 10 + 1) := by omega
        have hreal : (n : ℝ) ≤ 10 * ((n / 10 : ℕ) + 1 : ℝ) := by exact_mod_cast hnat
        linarith
      have hdiv_pow_q : ((n : ℝ) / 10) ^ q ≤ ((n / 10 : ℕ) + 1 : ℝ) ^ q :=
        pow_le_pow_left₀ (by positivity) hdiv_le q
      have hmul2 : (43 / 243 : ℝ) * ((n / 10 : ℕ) + 1 : ℝ) ^ q ≤ (2 : ℝ) ^ k * (w : ℝ) := by
        rwa [div_le_iff₀ (by positivity), mul_comm (w : ℝ)] at hbound
      have hstep1 : (43 / 243 : ℝ) * ((n : ℝ) / 10) ^ q ≤ (2 : ℝ) ^ k * (w : ℝ) :=
        (mul_le_mul_of_nonneg_left hdiv_pow_q (by norm_num)).trans hmul2
      have hstep10 : ((43 / 243 : ℝ) * ((n : ℝ) / 10) ^ q) ^ 10 ≤
          ((2 : ℝ) ^ k * (w : ℝ)) ^ 10 :=
        pow_le_pow_left₀ (by positivity) hstep1 10
      have hpow_k_le : ((n : ℝ) / 10) ^ k ≤ ((n : ℝ) / 10) ^ (10 * q) :=
        pow_le_pow_right₀ hn_div_ge1 hkq
      have hstep_k : (43 / 243 : ℝ) ^ 10 * ((n : ℝ) / 10) ^ k ≤
          (2 : ℝ) ^ (10 * k) * (w : ℝ) ^ 10 := by
        have hrew1 : ((43 / 243 : ℝ) * ((n : ℝ) / 10) ^ q) ^ 10 =
            (43 / 243 : ℝ) ^ 10 * ((n : ℝ) / 10) ^ (10 * q) := by
          rw [mul_pow, ← pow_mul, mul_comm q 10]
        have hrew2 : ((2 : ℝ) ^ k * (w : ℝ)) ^ 10 = (2 : ℝ) ^ (10 * k) * (w : ℝ) ^ 10 := by
          rw [mul_pow, ← pow_mul, mul_comm k 10]
        have hmul_c : (43 / 243 : ℝ) ^ 10 * ((n : ℝ) / 10) ^ k ≤
            (43 / 243 : ℝ) ^ 10 * ((n : ℝ) / 10) ^ (10 * q) :=
          mul_le_mul_of_nonneg_left hpow_k_le (by positivity)
        linarith [hmul_c, hrew1 ▸ hrew2 ▸ hstep10]
      have hnk : (n : ℝ) ^ k ≤ (243 / 43 : ℝ) ^ 10 * ((10 * (2 : ℝ) ^ 10) ^ k * (w : ℝ) ^ 10) := by
        have hmul_const := mul_le_mul_of_nonneg_left hstep_k
          (show 0 ≤ (243 / 43 : ℝ) ^ 10 * (10 : ℝ) ^ k by positivity)
        have hL : (243 / 43 : ℝ) ^ 10 * (10 : ℝ) ^ k *
            ((43 / 243 : ℝ) ^ 10 * ((n : ℝ) / 10) ^ k) = (n : ℝ) ^ k := by
          have h10n : (10 : ℝ) ^ k * ((n : ℝ) / 10) ^ k = (n : ℝ) ^ k := by
            rw [← mul_pow, mul_div_cancel₀ _ (by norm_num)]
          calc (243 / 43 : ℝ) ^ 10 * (10 : ℝ) ^ k *
                ((43 / 243 : ℝ) ^ 10 * ((n : ℝ) / 10) ^ k)
              = ((243 / 43 : ℝ) ^ 10 * (43 / 243 : ℝ) ^ 10) *
                  ((10 : ℝ) ^ k * ((n : ℝ) / 10) ^ k) := by ring
            _ = 1 * (n : ℝ) ^ k := by rw [h10n, ← mul_pow]; norm_num
            _ = (n : ℝ) ^ k := one_mul _
        have hR : (243 / 43 : ℝ) ^ 10 * (10 : ℝ) ^ k * ((2 : ℝ) ^ (10 * k) * (w : ℝ) ^ 10) =
            (243 / 43 : ℝ) ^ 10 * ((10 * (2 : ℝ) ^ 10) ^ k * (w : ℝ) ^ 10) := by
          rw [mul_pow, pow_mul 2 10 k]
          ring
        linarith
      have hc1 : (243 / 43 : ℝ) ^ 10 ≤ (2 : ℝ) ^ 26 := by norm_num
      have hc1_k : (243 / 43 : ℝ) ^ 10 ≤ ((2 : ℝ) ^ 26) ^ k :=
        hc1.trans (le_self_pow₀ (by norm_num) (by omega))
      have hc2 : (10 * (2 : ℝ) ^ 10) ^ k ≤ ((2 : ℝ) ^ 14) ^ k :=
        pow_le_pow_left₀ (by positivity) (by norm_num) k
      have hw50 : ((2 : ℝ) ^ 40) ^ k ≤ (w : ℝ) ^ 50 := by
        calc ((2 : ℝ) ^ 40) ^ k ≤ ((2 : ℝ) ^ 50) ^ k :=
              pow_le_pow_left₀ (by positivity) (by norm_num) k
          _ = ((2 : ℝ) ^ k) ^ 50 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (w : ℝ) ^ 50 := pow_le_pow_left₀ (by positivity) h2 50
      have hcomb : (243 / 43 : ℝ) ^ 10 * (10 * (2 : ℝ) ^ 10) ^ k ≤ (w : ℝ) ^ 50 := by
        calc (243 / 43 : ℝ) ^ 10 * (10 * (2 : ℝ) ^ 10) ^ k
            ≤ ((2 : ℝ) ^ 26) ^ k * ((2 : ℝ) ^ 14) ^ k :=
              mul_le_mul hc1_k hc2 (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ 40) ^ k := by
              rw [← mul_pow, show (2 : ℝ) ^ 26 * (2 : ℝ) ^ 14 = (2 : ℝ) ^ 40 by norm_num]
          _ ≤ (w : ℝ) ^ 50 := hw50
      calc (n : ℝ) ^ k
          ≤ (243 / 43 : ℝ) ^ 10 * ((10 * (2 : ℝ) ^ 10) ^ k * (w : ℝ) ^ 10) := hnk
        _ = ((243 / 43 : ℝ) ^ 10 * (10 * (2 : ℝ) ^ 10) ^ k) * (w : ℝ) ^ 10 := by ring
        _ ≤ (w : ℝ) ^ 50 * (w : ℝ) ^ 10 := mul_le_mul_of_nonneg_right hcomb (by positivity)
        _ = (w : ℝ) ^ 60 := by ring
  have hrpow : ((n : ℝ) ^ (k : ℝ)) ^ (1 / 60 : ℝ) ≤ ((w : ℝ) ^ (60 : ℝ)) ^ (1 / 60 : ℝ) := by
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have h60 : (w : ℝ) ^ ((60 : ℕ) : ℝ) = (w : ℝ) ^ (60 : ℝ) := by norm_num
    rw [Real.rpow_natCast, ← h60, Real.rpow_natCast]
    exact hpow60
  rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hw_pos.le] at hrpow
  simpa only [show (k : ℝ) * (1 / 60 : ℝ) = (k : ℝ) / 60 by ring,
    show (60 : ℝ) * (1 / 60 : ℝ) = 1 by norm_num, Real.rpow_one] using hrpow

end BinomialInequalities

end Papers.arxiv_2406_12149
