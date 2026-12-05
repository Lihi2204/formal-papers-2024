module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Donato, "Improved Asymptotic Runtime
   of Gotzmann's Decomposition", arXiv:2405.12886, https://arxiv.org/abs/2405.12886. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Finset.Range
public import Papers.arxiv_2405_12886.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.RingTheory.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Binomial

/-!
# Discrete Derivatives, Binomial Sequences, and Integer-Valued Polynomials

This module formalizes Section 3 (`main.tex:94-147`) and the Cahen–Chabert integer-valued
polynomial criterion (`main.tex:206-209`) of `arXiv:2405.12886`, together with the leading-term,
forward-difference, and uniqueness properties of Gotzmann's decomposition (`main.tex:155-156`).

## Main results

- `fwdDiff_eq_zero_iff_isConstSeq`, `fwdDiff_eq_fwdDiff_iff`: Theorem 2(1) (`main.tex:103`).
- `isPolySeq_fwdDiff`: Theorem 2(2) (`main.tex:104`).
- `theorem2_part3_counterexample` and `exists_isPolySeq_fwdDiff_iter_eq_const`: counterexample for
  `c = 0` and sharp `c ≠ 0` repair of Theorem 2(3) (`main.tex:105`).
- `fwdDiff_iter_eq_zero_iff_isPolySeqDegreeLt`: Theorem 2(4) (`main.tex:106`).
- `binomialPoly_int_valued`, `isIntValuedPoly_binomialPoly`: Theorem 3 (`main.tex:137-139`).
- `fwdDiff_binomialPoly`: Theorem 4 (`main.tex:141-147`).
- `isIntValuedPoly_iff_consecutive_at`, `isIntValuedPoly_iff_consecutive`: Theorem 5
  (Cahen–Chabert, `main.tex:206-209`).
- `fwdDiff_iter_gotzmannPoly_leading` and `gotzmannPoly_injective`: leading discrete derivative
  (`main.tex:156`) and uniqueness of Gotzmann's decomposition.
-/

public section

namespace Papers.arxiv_2405_12886

open Polynomial fwdDiff

/-! ## Polynomial Forward Difference Helper Lemmas -/

/-- Applying `fwdDiff 1` to the restriction of `p ∈ k[X]` to `ℕ` equals the restriction of
`p(X + 1) - p(X)`. -/
theorem fwdDiff_eval_nat {k : Type*} [Field k] (p : k[X]) :
    Δ_[1] (fun x : ℕ ↦ p.eval (x : k)) =
      fun x : ℕ ↦ (p.comp (X + 1) - p).eval (x : k) := by
  ext x
  simp [fwdDiff, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

/-- Iterated `fwdDiff 1` on `ℕ` agrees with restricting `Δ_[1]^[m] p.eval` from `k` to `ℕ`. -/
theorem fwdDiff_iter_eval_nat {k : Type*} [Field k] (p : k[X]) (m : ℕ) (x : ℕ) :
    Δ_[1]^[m] (fun n : ℕ ↦ p.eval (n : k)) x = (Δ_[1]^[m] p.eval) (x : k) := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_add]

/-- The `m`-th forward difference of `p.eval` at `ℕ` equals `m! * lc(p)` when `m = p.natDegree`. -/
theorem fwdDiff_iter_natDegree_eval_nat {k : Type*} [Field k] (p : k[X]) :
    Δ_[1]^[p.natDegree] (fun x : ℕ ↦ p.eval (x : k)) =
      fun _ ↦ p.leadingCoeff * (p.natDegree.factorial : k) := by
  ext x
  rw [fwdDiff_iter_eval_nat, Polynomial.fwdDiff_iter_degree_eq_factorial]
  simp [smul_eq_mul]

/-- The `n`-th forward difference of `p.eval` on `ℕ` vanishes whenever `p.natDegree < n`. -/
theorem fwdDiff_iter_eval_nat_eq_zero_of_natDegree_lt {k : Type*} [Field k] {p : k[X]} {n : ℕ}
    (hp : p.natDegree < n) :
    Δ_[1]^[n] (fun x : ℕ ↦ p.eval (x : k)) = 0 := by
  ext x
  rw [fwdDiff_iter_eval_nat, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hp]
  rfl

/-- For any polynomial `p ∈ k[X]` of degree `d > 0` over a field of characteristic zero,
`p(X + 1) - p(X)` has degree `d - 1` and leading coefficient `d * lc(p)` (`main.tex:117-121`). -/
theorem comp_add_one_sub_degree_and_leadingCoeff {k : Type*} [Field k] [CharZero k]
    {p : k[X]} (hp : 0 < p.natDegree) :
    p.comp (X + 1) - p ≠ 0 ∧
      (p.comp (X + 1) - p).natDegree = p.natDegree - 1 ∧
      (p.comp (X + 1) - p).leadingCoeff = p.leadingCoeff * (p.natDegree : k) := by
  set q : k[X] := p.comp (X + 1) - p
  have hdeg_X1 : (X + 1 : k[X]).natDegree = 1 := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]
  have hdeg_lt : q.degree < (p.natDegree : WithBot ℕ) := by
    have hcoeff_ge : ∀ j : ℕ, p.natDegree ≤ j → q.coeff j = 0 := by
      intro j hj
      have h1 : (p.comp (X + 1)).coeff j =
          ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * ((X + 1 : k[X]) ^ i).coeff j := by
        rw [Polynomial.comp_eq_sum_left,
          Polynomial.sum_over_range' _ _ (p.natDegree + 1) (Nat.lt_succ_self _)]
        · rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Polynomial.coeff_C_mul]
        · simp
      rw [show q.coeff j = (p.comp (X + 1)).coeff j - p.coeff j from Polynomial.coeff_sub _ _ _]
      rw [h1]
      rcases eq_or_lt_of_le hj with rfl | hlt
      · rw [Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range p.natDegree,
            p.coeff i * ((X + 1 : k[X]) ^ i).coeff p.natDegree = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hilt : i < p.natDegree := Finset.mem_range.mp hi
          have hdeg_pow : ((X + 1 : k[X]) ^ i).natDegree < p.natDegree := by
            rw [Polynomial.natDegree_pow, hdeg_X1, mul_one]
            exact hilt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_pow, mul_zero]
        have htop : ((X + 1 : k[X]) ^ p.natDegree).coeff p.natDegree = 1 := by
          have hmon1 : (X + 1 : k[X]).Monic := by
            rw [← Polynomial.C_1]; exact Polynomial.monic_X_add_C 1
          have hmon : ((X + 1 : k[X]) ^ p.natDegree).Monic := hmon1.pow _
          have hd : ((X + 1 : k[X]) ^ p.natDegree).natDegree = p.natDegree := by
            rw [Polynomial.natDegree_pow, hdeg_X1, mul_one]
          simpa only [hd] using hmon.coeff_natDegree
        rw [hzero, zero_add, htop, mul_one, sub_self]
      · have hzero : ∑ i ∈ Finset.range (p.natDegree + 1),
            p.coeff i * ((X + 1 : k[X]) ^ i).coeff j = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hilt : i < j := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hlt
          have hdeg_pow : ((X + 1 : k[X]) ^ i).natDegree < j := by
            rw [Polynomial.natDegree_pow, hdeg_X1, mul_one]
            exact hilt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_pow, mul_zero]
        rw [hzero, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, sub_self]
    rw [Polynomial.degree_lt_iff_coeff_zero]
    exact hcoeff_ge
  have hdeg_le : q.natDegree ≤ p.natDegree - 1 := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hlt : q.natDegree < p.natDegree := by
        rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt] at hdeg_lt
        exact hdeg_lt
      omega
  have hiter : Δ_[1]^[p.natDegree - 1] (fun x : ℕ ↦ q.eval (x : k)) =
      fun _ ↦ p.leadingCoeff * (p.natDegree.factorial : k) := by
    have hstep : Δ_[1]^[p.natDegree - 1] (fun x : ℕ ↦ q.eval (x : k)) =
        Δ_[1]^[p.natDegree] (fun x : ℕ ↦ p.eval (x : k)) := by
      have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hp
      rw [← fwdDiff_eval_nat, ← Function.iterate_succ_apply (f := Δ_[1])]
      change Δ_[1]^[p.natDegree - 1 + 1] (fun x : ℕ ↦ p.eval (x : k)) = _
      rw [hsub]
    rw [hstep, fwdDiff_iter_natDegree_eval_nat]
  have hp0 : p ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hp; omega
  have hq_ne : q ≠ 0 := by
    intro hq0
    have h0 : Δ_[1]^[p.natDegree - 1] (fun x : ℕ ↦ q.eval (x : k)) 0 = 0 := by
      simp [hq0, fwdDiff_iter_eq_sum_shift]
    rw [hiter] at h0
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h0
  have hq_deg : q.natDegree = p.natDegree - 1 := by
    by_contra hne
    have hlt : q.natDegree < p.natDegree - 1 := lt_of_le_of_ne hdeg_le hne
    have h0 := fwdDiff_iter_eval_nat_eq_zero_of_natDegree_lt hlt
    rw [hiter] at h0
    have hval := congrFun h0 0
    simp only [Pi.zero_apply] at hval
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hval
  have hq_lc : q.leadingCoeff = p.leadingCoeff * (p.natDegree : k) := by
    have h1 := fwdDiff_iter_natDegree_eval_nat q
    rw [hq_deg, hiter] at h1
    have hval := congrFun h1 0
    have hfac : (p.natDegree.factorial : k) =
        (p.natDegree : k) * ((p.natDegree - 1).factorial : k) := by
      have : p.natDegree.factorial = p.natDegree * (p.natDegree - 1).factorial :=
        (Nat.mul_factorial_pred hp.ne').symm
      exact_mod_cast this
    rw [hfac, ← mul_assoc] at hval
    have hne : ((p.natDegree - 1).factorial : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_right_cancel₀ hne hval.symm
  exact ⟨hq_ne, hq_deg, hq_lc⟩

/-! ## Theorem 2: Basic Properties of the Discrete Derivative (`main.tex:100-108`) -/

/-- **Theorem 2(1), part (a)** (`main.tex:103`): `Δ f = 0` iff `f` is a constant sequence. -/
theorem fwdDiff_eq_zero_iff_isConstSeq {k : Type*} [Field k] (f : ℕ → k) :
    Δ_[1] f = 0 ↔ IsConstSeq f := by
  rw [isConstSeq_iff]
  constructor
  · intro h
    refine ⟨f 0, fun x ↦ ?_⟩
    induction x with
    | zero => rfl
    | succ n ih =>
      have hn : Δ_[1] f n = 0 := congrFun h n
      simp only [fwdDiff, sub_eq_zero] at hn
      exact hn.trans ih
  · rintro ⟨c, hc⟩
    ext x
    simp [fwdDiff, hc]

/-- **Theorem 2(1), part (b)** (`main.tex:103`): `Δ f = Δ g` iff `g = f + c` for a constant
sequence `c`. -/
theorem fwdDiff_eq_fwdDiff_iff {k : Type*} [Field k] (f g : ℕ → k) :
    Δ_[1] f = Δ_[1] g ↔ ∃ c : k, ∀ x : ℕ, g x = f x + c := by
  have hsub : Δ_[1] (g - f) = Δ_[1] g - Δ_[1] f := by
    ext x
    simp [fwdDiff]
    ring
  rw [show (Δ_[1] f = Δ_[1] g) ↔ Δ_[1] (g - f) = 0 by
    rw [hsub, sub_eq_zero, eq_comm]]
  rw [fwdDiff_eq_zero_iff_isConstSeq, isConstSeq_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x ↦ ?_⟩
    have hx := hc x
    simp only [Pi.sub_apply] at hx
    exact eq_add_of_sub_eq' hx
  · rintro ⟨c, hc⟩
    refine ⟨c, fun x ↦ ?_⟩
    simp [hc x]

/-- **Theorem 2(2)** (`main.tex:104`): if `f` is a polynomial sequence of degree `d > 0`, then
`Δ f` is a polynomial sequence of degree `d - 1`. -/
theorem isPolySeq_fwdDiff {k : Type*} [Field k] [CharZero k] {f : ℕ → k} {d : ℕ}
    (hf : IsPolySeq f d) (hd : 0 < d) :
    IsPolySeq (Δ_[1] f) (d - 1) := by
  rw [isPolySeq_iff] at hf ⊢
  rcases hf with ⟨p, _, hdeg, hfeq⟩
  have hp : 0 < p.natDegree := by omega
  obtain ⟨hne, hqdeg, _⟩ := comp_add_one_sub_degree_and_leadingCoeff hp
  refine ⟨p.comp (X + 1) - p, hne, by omega, fun x ↦ ?_⟩
  have hfeq' : f = fun n : ℕ ↦ p.eval (n : k) := funext hfeq
  rw [hfeq', fwdDiff_eval_nat]

/-- **Case-1 counterexample to literal Theorem 2(3)** (`main.tex:105`): when the constant sequence
is `c = 0` and `n > 0`, there is no polynomial sequence `g` of exact degree `n` with `Δ^n g = 0`. -/
theorem theorem2_part3_counterexample {k : Type*} [Field k] [CharZero k] {n : ℕ} (_hn : 0 < n) :
    ¬ ∃ g : ℕ → k, IsPolySeq g n ∧ Δ_[1]^[n] g = 0 := by
  rintro ⟨g, hg, hzero⟩
  rw [isPolySeq_iff] at hg
  rcases hg with ⟨p, hp0, hdeg, hgeq⟩
  have hg' : g = fun x : ℕ ↦ p.eval (x : k) := funext hgeq
  rw [hg', ← hdeg, fwdDiff_iter_natDegree_eval_nat] at hzero
  have hval := congrFun hzero 0
  simp only [Pi.zero_apply] at hval
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.natDegree)) hval

/-- **Theorem 2(3) (sharp repair)** (`main.tex:105`): for any nonzero constant `c ≠ 0` and any
`n > 0`, there exists a polynomial sequence `g` of degree `n` with `Δ^n g = c`. -/
theorem exists_isPolySeq_fwdDiff_iter_eq_const {k : Type*} [Field k] [CharZero k]
    {c : k} (hc : c ≠ 0) {n : ℕ} (_hn : 0 < n) :
    ∃ g : ℕ → k, IsPolySeq g n ∧ Δ_[1]^[n] g = fun _ ↦ c := by
  let a : k := c * (n.factorial : k)⁻¹
  have hfac : (n.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ha : a ≠ 0 := mul_ne_zero hc (inv_ne_zero hfac)
  let p : k[X] := C a * X ^ n
  have hp_ne : p ≠ 0 := by simp [p, ha]
  have hp_deg : p.natDegree = n := by simp [p, Polynomial.natDegree_C_mul_X_pow n a ha]
  have hp_lc : p.leadingCoeff = a := by simp [p]
  refine ⟨fun x : ℕ ↦ p.eval (x : k), (isPolySeq_iff _ _).mpr ⟨p, hp_ne, hp_deg, fun _ ↦ rfl⟩, ?_⟩
  rw [← hp_deg, fwdDiff_iter_natDegree_eval_nat, hp_deg, hp_lc]
  ext x
  simp only [a, mul_assoc, inv_mul_cancel₀ hfac, mul_one]

/-- **Theorem 2(4)** (`main.tex:106`): for any sequence `f : ℕ → k` and any `n : ℕ`,
`Δ^n f = 0` iff `f` is a polynomial sequence of degree `< n` (with `degree 0 = ⊥ < n`). -/
theorem fwdDiff_iter_eq_zero_iff_isPolySeqDegreeLt {k : Type*} [Field k] [CharZero k]
    (f : ℕ → k) (n : ℕ) :
    Δ_[1]^[n] f = 0 ↔ IsPolySeqDegreeLt f n := by
  rw [isPolySeqDegreeLt_iff]
  constructor
  · intro hzero
    let p : k[X] := ∑ j ∈ Finset.range n, C (Δ_[1]^[j] f 0) * binomialPoly k j
    refine ⟨p, ?_, fun x ↦ ?_⟩
    · refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j hj ↦ ?_
      have hjlt : j < n := Finset.mem_range.mp hj
      calc
        (C (Δ_[1]^[j] f 0) * binomialPoly k j).degree
            ≤ (C (Δ_[1]^[j] f 0)).degree + (binomialPoly k j).degree :=
              Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : WithBot ℕ) := by
            rw [degree_binomialPoly]
            exact add_le_add (Polynomial.degree_C_le (a := Δ_[1]^[j] f 0)) le_rfl
        _ = (j : WithBot ℕ) := zero_add _
        _ < (n : WithBot ℕ) := Nat.cast_lt.mpr hjlt
    · have hgn : f x = ∑ j ∈ Finset.range (x + 1), (x.choose j : k) * Δ_[1]^[j] f 0 := by
        have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) f x 0
        simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h
        exact h
      have hvanish : ∀ j : ℕ, n ≤ j → Δ_[1]^[j] f 0 = 0 := by
        intro j hj
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [add_comm, Function.iterate_add_apply, hzero]
        simp [fwdDiff_iter_eq_sum_shift]
      have hpeval : p.eval (x : k) =
          ∑ j ∈ Finset.range n, Δ_[1]^[j] f 0 * (x.choose j : k) := by
        simp [p, Polynomial.eval_finsetSum]
      rw [hgn, hpeval]
      rcases le_or_gt (x + 1) n with hle | hlt
      · symm
        rw [← Finset.sum_subset (Finset.range_mono hle)]
        · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          have hxlt : x < j := by omega
          rw [Nat.choose_eq_zero_of_lt hxlt, Nat.cast_zero, mul_zero]
      · rw [← Finset.sum_subset (Finset.range_mono (le_of_lt hlt))]
        · refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        · intro j hj hnot
          rw [Finset.mem_range] at hj hnot
          rw [hvanish j (by omega), mul_zero]
  · rintro ⟨p, hdeg, hfeq⟩
    have hfeq' : f = fun x : ℕ ↦ p.eval (x : k) := funext hfeq
    rw [hfeq']
    by_cases hp : p = 0
    · ext x
      simp [hp, fwdDiff_iter_eq_sum_shift]
    · have hnat : p.natDegree < n := by
        rw [Polynomial.degree_eq_natDegree hp, Nat.cast_lt] at hdeg
        exact hdeg
      exact fwdDiff_iter_eval_nat_eq_zero_of_natDegree_lt hnat

/-! ## Theorems 3 & 4: Binomial Sequences (`main.tex:137-147`) -/

/-- **Theorem 3** (`main.tex:137-139`): every binomial polynomial `B_d` is integer-valued on `ℤ`:
`B_d(ℤ) ⊆ ℤ`. -/
theorem binomialPoly_int_valued {k : Type*} [Field k] [CharZero k] (d : ℕ) (z : ℤ) :
    ∃ m : ℤ, (binomialPoly k d).eval (z : k) = (m : k) :=
  ⟨Ring.choose (R := ℤ) z d, eval_binomialPoly_intCast d z⟩

/-- Over `ℚ`, every binomial polynomial `B_d` satisfies `IsIntValuedPoly` (`main.tex:138`). -/
theorem isIntValuedPoly_binomialPoly (d : ℕ) : IsIntValuedPoly (binomialPoly ℚ d) :=
  (isIntValuedPoly_iff _).mpr (binomialPoly_int_valued d)

/-- **Theorem 4** (`main.tex:141-147`): the discrete derivative of `B_{d+1}` is `B_d`. -/
theorem fwdDiff_binomialPoly {k : Type*} [Field k] [CharZero k] (d : ℕ) :
    Δ_[1] (fun x : ℕ ↦ (binomialPoly k (d + 1)).eval (x : k)) =
      fun x : ℕ ↦ (binomialPoly k d).eval (x : k) := by
  rw [fwdDiff_eval_nat, binomialPoly_comp_add_one_sub]

/-- **Theorem 4** in `d ≥ 1` form (`main.tex:142`): `Δ B_d = B_{d - 1}` for `1 ≤ d`. -/
theorem fwdDiff_binomialPoly_of_pos {k : Type*} [Field k] [CharZero k] {d : ℕ} (hd : 1 ≤ d) :
    Δ_[1] (fun x : ℕ ↦ (binomialPoly k d).eval (x : k)) =
      fun x : ℕ ↦ (binomialPoly k (d - 1)).eval (x : k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simpa using fwdDiff_binomialPoly (k := k) m

/-! ## Theorem 5: Cahen–Chabert Integer-Valued Polynomial Criterion (`main.tex:206-209`) -/

/-- Two polynomials of `natDegree ≤ n` over a field of characteristic zero that agree on
`{0, 1, ..., n}` are equal (polynomial interpolation on `n + 1` points). -/
theorem eq_of_natDegree_le_of_eval_range_eq {k : Type*} [Field k] [CharZero k]
    {p q : k[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (heval : ∀ j ∈ Finset.range (n + 1), p.eval (j : k) = q.eval (j : k)) :
    p = q := by
  classical
  by_contra hne
  have hsub_ne : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (p - q).natDegree ≤ n := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
  let s : Finset k := (Finset.range (n + 1)).image (Nat.cast : ℕ → k)
  have hcard_s : s.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hroots : ∀ r ∈ s, (p - q).IsRoot r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, heval j hj, sub_self]
  have hle : s.card ≤ (p - q).roots.card := by
    have hsub : s.val ⊆ (p - q).roots := by
      intro r hr
      exact (Polynomial.mem_roots hsub_ne).mpr (hroots r hr)
    exact Multiset.card_le_card ((Multiset.le_iff_subset s.nodup).mpr hsub)
  have hbound : (p - q).roots.card ≤ (p - q).natDegree := Polynomial.card_roots' (p - q)
  omega

/-- **Theorem 5 (fixed-basepoint strengthening)** (`main.tex:206-209`, Cahen–Chabert):
a polynomial `p ∈ ℚ[X]` of degree `≤ n` is integer-valued iff it takes integer values on the
`n + 1` consecutive integers `a, a + 1, ..., a + n`. -/
theorem isIntValuedPoly_iff_consecutive_at {p : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n) (a : ℤ) :
    IsIntValuedPoly p ↔
      ∀ j ∈ Finset.range (n + 1), ∃ m : ℤ, p.eval ((a + j : ℤ) : ℚ) = (m : ℚ) := by
  constructor
  · intro hint j _
    exact (isIntValuedPoly_iff p).mp hint (a + j)
  · intro hcons
    let q : ℚ[X] := p.comp (X + C (a : ℚ))
    have hq_deg : q.natDegree ≤ n := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
      exact hp
    have hq_int : ∀ j ∈ Finset.range (n + 1), ∃ m : ℤ, q.eval (j : ℚ) = (m : ℚ) := by
      intro j hj
      rcases hcons j hj with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      rw [add_comm (j : ℚ) (a : ℚ), ← Int.cast_natCast j, ← Int.cast_add]
      exact hm
    have hdiff_int : ∀ k ∈ Finset.range (n + 1),
        ∃ c : ℤ, Δ_[1]^[k] (fun j : ℕ ↦ q.eval (j : ℚ)) 0 = (c : ℚ) := by
      intro k hk
      rw [fwdDiff_iter_eq_sum_shift]
      have hterm : ∀ j ∈ Finset.range (k + 1),
          ∃ t : ℤ, (((-1 : ℤ) ^ (k - j) * ↑(k.choose j)) • q.eval ((0 + j • 1 : ℕ) : ℚ)) =
            (t : ℚ) := by
        intro j hj
        have hjn : j ∈ Finset.range (n + 1) := by
          rw [Finset.mem_range] at hk hj ⊢; omega
        rcases hq_int j hjn with ⟨m, hm⟩
        refine ⟨(-1 : ℤ) ^ (k - j) * ↑(k.choose j) * m, ?_⟩
        simp only [zero_add, smul_eq_mul, mul_one, zsmul_eq_mul, hm]
        push_cast
        ring
      choose t ht using hterm
      refine ⟨∑ j ∈ Finset.range (k + 1),
        if hj : j ∈ Finset.range (k + 1) then t j hj else 0, ?_⟩
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [hj, ↓reduceDIte]
      have hval := ht j hj
      simpa only [zero_add, smul_eq_mul, mul_one] using hval
    choose c hc using hdiff_int
    let r : ℚ[X] := ∑ k ∈ Finset.range (n + 1),
      if hk : k ∈ Finset.range (n + 1) then C (c k hk : ℚ) * binomialPoly ℚ k else 0
    have hr_deg : r.natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [natDegree_binomialPoly]; exact hkn)
    have hqr_eval : ∀ j ∈ Finset.range (n + 1), q.eval (j : ℚ) = r.eval (j : ℚ) := by
      intro j hj
      have hgn : q.eval (j : ℚ) =
          ∑ k ∈ Finset.range (j + 1),
            (j.choose k : ℚ) * Δ_[1]^[k] (fun m : ℕ ↦ q.eval (m : ℚ)) 0 := by
        have h := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun m : ℕ ↦ q.eval (m : ℚ)) j 0
        simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at h
        exact h
      rw [hgn]
      simp only [r, Polynomial.eval_finsetSum]
      have hsub : Finset.range (j + 1) ⊆ Finset.range (n + 1) := by
        intro k hk
        rw [Finset.mem_range] at hj hk ⊢; omega
      symm
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ∈ Finset.range (n + 1) := hsub hk
        simp only [hkn, ↓reduceDIte, Polynomial.eval_mul, Polynomial.eval_C,
          eval_binomialPoly_natCast]
        rw [← hc k hkn, mul_comm]
      · intro k hkn hkj
        rw [Finset.mem_range] at hkn hkj
        simp only [show k ∈ Finset.range (n + 1) from Finset.mem_range.mpr hkn, ↓reduceDIte,
          Polynomial.eval_mul, Polynomial.eval_C, eval_binomialPoly_natCast]
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    have hqr : q = r := eq_of_natDegree_le_of_eval_range_eq hq_deg hr_deg hqr_eval
    rw [isIntValuedPoly_iff]
    intro z
    have hpz : p.eval (z : ℚ) = r.eval ((z - a : ℤ) : ℚ) := by
      rw [← hqr]
      simp only [q, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      ring_nf
    rw [hpz]
    have hr_int : IsIntValuedPoly r := by
      refine isIntValuedPoly_sum _ _ fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]
      rw [isIntValuedPoly_iff]
      intro w
      rcases (isIntValuedPoly_iff _).mp (isIntValuedPoly_binomialPoly k) w with ⟨m, hm⟩
      exact ⟨c k hk * m, by simp [Polynomial.eval_mul, hm]⟩
    exact (isIntValuedPoly_iff r).mp hr_int (z - a)

/-- **Theorem 5** (`main.tex:206-209`, Cahen–Chabert): a degree-`n` polynomial `p ∈ ℚ[X]` is
integer-valued iff it takes integer values on `n + 1` consecutive integers. -/
theorem isIntValuedPoly_iff_consecutive {p : ℚ[X]} {n : ℕ} (hp : p.natDegree = n) :
    IsIntValuedPoly p ↔
      ∃ a : ℤ, ∀ j ∈ Finset.range (n + 1), ∃ m : ℤ, p.eval ((a + j : ℤ) : ℚ) = (m : ℚ) := by
  constructor
  · intro hint
    exact ⟨0, fun j hj ↦ (isIntValuedPoly_iff_consecutive_at hp.le 0).mp hint j hj⟩
  · rintro ⟨a, ha⟩
    exact (isIntValuedPoly_iff_consecutive_at hp.le a).mpr ha

/-! ## Algebraic & Discrete-Derivative Properties of Gotzmann Polynomials -/

/-- Every shifted Gotzmann summand `gotzmannTerm a i` is integer-valued on `ℤ`. -/
theorem isIntValuedPoly_gotzmannTerm (a i : ℕ) : IsIntValuedPoly (gotzmannTerm a i) := by
  rw [isIntValuedPoly_iff]
  intro z
  rw [eval_gotzmannTerm]
  have hz : (z : ℚ) + (a : ℚ) - ((i + 1 : ℕ) : ℚ) =
      ((z + (a : ℤ) - ((i + 1 : ℕ) : ℤ) : ℤ) : ℚ) := by
    push_cast
    ring
  rw [hz]
  exact (isIntValuedPoly_iff _).mp (isIntValuedPoly_binomialPoly (a - 1)) _

/-- Every Gotzmann polynomial `gotzmannPoly lam` is integer-valued on `ℤ` (`main.tex:205`). -/
theorem isIntValuedPoly_gotzmannPoly (lam : List ℕ) : IsIntValuedPoly (gotzmannPoly lam) := by
  rw [gotzmannPoly_eq_sum]
  exact isIntValuedPoly_sum _ _ fun i _ ↦ isIntValuedPoly_gotzmannTerm (lam.get i) i.val

/-- Every Gotzmann block `gotzmannBlock a s r` is integer-valued on `ℤ` (`main.tex:217`). -/
theorem isIntValuedPoly_gotzmannBlock (a s r : ℕ) : IsIntValuedPoly (gotzmannBlock a s r) := by
  rw [gotzmannBlock_eq_sum]
  exact isIntValuedPoly_sum _ _ fun j _ ↦ isIntValuedPoly_gotzmannTerm a (s - 1 + j.val)

/-- The coefficient of `X^(a - 1)` in `gotzmannTerm a i` is `((a - 1)!)⁻¹`. -/
theorem coeff_gotzmannTerm_self (a i : ℕ) :
    (gotzmannTerm a i).coeff (a - 1) = (((a - 1).factorial : ℚ)⁻¹) := by
  have h := leadingCoeff_gotzmannTerm a i
  rwa [Polynomial.leadingCoeff, natDegree_gotzmannTerm] at h

/-- Degree, nonvanishing, and leading coefficient of a nonempty `gotzmannBlock a s r` (`r ≥ 1`). -/
theorem gotzmannBlock_degree_and_leadingCoeff {a s r : ℕ} (hr : 1 ≤ r) :
    gotzmannBlock a s r ≠ 0 ∧
      (gotzmannBlock a s r).natDegree = a - 1 ∧
      (gotzmannBlock a s r).leadingCoeff = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
  have hdeg_le : (gotzmannBlock a s r).natDegree ≤ a - 1 := by
    rw [gotzmannBlock_eq_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    rw [natDegree_gotzmannTerm]
  have hcoeff : (gotzmannBlock a s r).coeff (a - 1) = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
    rw [gotzmannBlock_eq_sum, Polynomial.finsetSum_coeff]
    simp [coeff_gotzmannTerm_self]
  have hcoeff_ne : (gotzmannBlock a s r).coeff (a - 1) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hne : gotzmannBlock a s r ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
  have hdeg_eq : (gotzmannBlock a s r).natDegree = a - 1 :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
  have hlc : (gotzmannBlock a s r).leadingCoeff = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
    rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff]
  exact ⟨hne, hdeg_eq, hlc⟩

private theorem card_filter_fin_get_eq_count (l : List ℕ) (a : ℕ) :
    (Finset.univ.filter fun i : Fin l.length ↦ l.get i = a).card = l.count a := by
  rw [List.count_eq_countP]
  have hlist : l.countP (· == a) = ((List.finRange l.length).map l.get).countP (· == a) := by
    rw [List.map_get_finRange]
  rw [hlist, List.countP_map, List.countP_eq_length_filter]
  have hnodup : (List.finRange l.length).Nodup := List.nodup_finRange _
  have hfin : (Finset.univ.filter fun i : Fin l.length ↦ l.get i = a) =
      ((List.finRange l.length).filter fun i ↦ (l.get i == a)).toFinset := by
    ext i
    simp
  rw [hfin, List.toFinset_card_of_nodup (hnodup.filter _)]
  rfl

/-- Shifted Gotzmann sum of a tail list `tl` starting at offset `s`. -/
private noncomputable def gotzmannTail (s : ℕ) (tl : List ℕ) : ℚ[X] :=
  ∑ j : Fin tl.length, gotzmannTerm (tl.get j) (s + j.val)

private theorem gotzmannTail_degree_and_leadingCoeff {s : ℕ} {tl : List ℕ}
    (htl : IsGotzmannPartition tl) (hne : tl ≠ []) :
    let a := tl.head hne
    let r := tl.count a
    gotzmannTail s tl ≠ 0 ∧
      (gotzmannTail s tl).natDegree = a - 1 ∧
      (gotzmannTail s tl).leadingCoeff = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
  cases tl with
  | nil => exact absurd rfl hne
  | cons a rest =>
    simp only [List.head_cons]
    have hcons := isGotzmannPartition_cons.mp htl
    have hle : ∀ b ∈ rest, b ≤ a := hcons.2.1
    have hpos : ∀ b ∈ a :: rest, 1 ≤ b := ((isGotzmannPartition_iff _).mp htl).2
    have hdeg_le : (gotzmannTail s (a :: rest)).natDegree ≤ a - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
      rw [natDegree_gotzmannTerm]
      have hmem : (a :: rest).get i ∈ a :: rest := List.get_mem _ _
      rcases List.mem_cons.mp hmem with h1 | h2
      · omega
      · have := hle _ h2; omega
    have hcoeff : (gotzmannTail s (a :: rest)).coeff (a - 1) =
        ((a :: rest).count a : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
      unfold gotzmannTail
      rw [Polynomial.finsetSum_coeff]
      have hterm : ∀ i : Fin (a :: rest).length,
          (gotzmannTerm ((a :: rest).get i) (s + i.val)).coeff (a - 1) =
            if (a :: rest).get i = a then (((a - 1).factorial : ℚ)⁻¹) else 0 := by
        intro i
        split_ifs with hi
        · rw [hi, coeff_gotzmannTerm_self]
        · have hmem : (a :: rest).get i ∈ a :: rest := List.get_mem _ _
          have hxpos : 1 ≤ (a :: rest).get i := hpos _ hmem
          have hlt : (a :: rest).get i < a := by
            rcases List.mem_cons.mp hmem with h1 | h2
            · exact absurd h1 hi
            · exact lt_of_le_of_ne (hle _ h2) hi
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [natDegree_gotzmannTerm]; omega)
      simp_rw [hterm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      congr 1
      exact_mod_cast card_filter_fin_get_eq_count (a :: rest) a
    have hcnt_pos : 0 < (a :: rest).count a := by rw [List.count_cons_self]; omega
    have hcoeff_ne : (gotzmannTail s (a :: rest)).coeff (a - 1) ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    have hp_ne : gotzmannTail s (a :: rest) ≠ 0 := by
      intro h0; rw [h0, Polynomial.coeff_zero] at hcoeff_ne; exact hcoeff_ne rfl
    have hp_deg : (gotzmannTail s (a :: rest)).natDegree = a - 1 :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)
    exact ⟨hp_ne, hp_deg, by rw [Polynomial.leadingCoeff, hp_deg, hcoeff]⟩

/-- Degree, nonvanishing, and leading coefficient of `gotzmannPoly lam` for any nonempty
Gotzmann partition `lam` (`main.tex:85, 156, 217-218`). -/
theorem gotzmannPoly_leading_data {lam : List ℕ} (hlam : IsGotzmannPartition lam)
    (hne : lam ≠ []) :
    let a := lam.head hne
    let r := lam.count a
    gotzmannPoly lam ≠ 0 ∧
      (gotzmannPoly lam).natDegree = a - 1 ∧
      (gotzmannPoly lam).leadingCoeff = (r : ℚ) * (((a - 1).factorial : ℚ)⁻¹) := by
  have h0 : gotzmannPoly lam = gotzmannTail 0 lam := by
    rw [gotzmannPoly_eq_sum]
    simp [gotzmannTail]
  simpa only [h0] using gotzmannTail_degree_and_leadingCoeff (s := 0) hlam hne

/-- Leading discrete derivative of a Gotzmann polynomial (`main.tex:156`):
if `λ` is a nonempty Gotzmann partition with largest part `λ₁` of multiplicity `r₁`, then
`Δ^{λ₁ - 1} h_λ = r₁`. -/
theorem fwdDiff_iter_gotzmannPoly_leading {lam : List ℕ} (hlam : IsGotzmannPartition lam)
    (hne : lam ≠ []) :
    Δ_[1]^[lam.head hne - 1] (fun x : ℕ ↦ (gotzmannPoly lam).eval (x : ℚ)) =
      fun _ ↦ ((lam.count (lam.head hne) : ℕ) : ℚ) := by
  obtain ⟨_, hdeg, hlc⟩ := gotzmannPoly_leading_data hlam hne
  rw [← hdeg, fwdDiff_iter_natDegree_eval_nat, hdeg, hlc]
  have hfac : (((lam.head hne - 1).factorial : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  ext x
  simp only [mul_assoc, inv_mul_cancel₀ hfac, mul_one]

/-- Every Gotzmann partition decomposes cleanly into its maximal-part prefix and strictly smaller
suffix. -/
theorem isGotzmannPartition_split_head {lam : List ℕ} (hlam : IsGotzmannPartition lam)
    (hne : lam ≠ []) :
    let a := lam.head hne
    let r := lam.count a
    ∃ tl : List ℕ,
      lam = List.replicate r a ++ tl ∧
      1 ≤ r ∧
      IsGotzmannPartition tl ∧
      ∀ b ∈ tl, b < a := by
  induction lam with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    simp only [List.head_cons]
    have hcons := isGotzmannPartition_cons.mp hlam
    rcases rest with _ | ⟨b, rest'⟩
    · refine ⟨[], by simp, by simp, isGotzmannPartition_nil, by simp⟩
    · have hrest : IsGotzmannPartition (b :: rest') := hcons.2.2
      have hba : b ≤ a := hcons.2.1 b (List.mem_cons_self ..)
      rcases eq_or_lt_of_le hba with rfl | hlt
      · obtain ⟨tl, htl_eq, _, htl_g, htl_lt⟩ := ih hrest (List.cons_ne_nil _ _)
        simp only [List.head_cons] at htl_eq htl_lt
        refine ⟨tl, ?_, ?_, htl_g, htl_lt⟩
        · rw [List.count_cons_self, List.replicate_succ, List.cons_append, ← htl_eq]
        · rw [List.count_cons_self]; omega
      · have hlt_all : ∀ c ∈ b :: rest', c < a := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hlt
          · exact lt_of_le_of_lt ((isGotzmannPartition_cons.mp hrest).2.1 c hc') hlt
        have hcnt0 : (b :: rest').count a = 0 :=
          List.count_eq_zero.mpr fun hmem ↦ (hlt_all a hmem).false
        refine ⟨b :: rest', ?_, ?_, hrest, hlt_all⟩
        · simp [List.count_cons_self, hcnt0]
        · simp [List.count_cons_self, hcnt0]

private theorem gotzmannTail_append (s : ℕ) (l₁ l₂ : List ℕ) :
    gotzmannTail s (l₁ ++ l₂) = gotzmannTail s l₁ + gotzmannTail (s + l₁.length) l₂ := by
  unfold gotzmannTail
  have hlen : (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append
  rw [show (∑ j : Fin (l₁ ++ l₂).length, gotzmannTerm ((l₁ ++ l₂).get j) (s + j.val)) =
      ∑ j : Fin (l₁.length + l₂.length),
        gotzmannTerm ((l₁ ++ l₂).get (Fin.cast hlen.symm j)) (s + j.val) from
    Fintype.sum_equiv (finCongr hlen) _ _ (fun j ↦ by simp)]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.castAdd, List.get_eq_getElem, List.getElem_append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Fin.natAdd, List.get_eq_getElem, List.getElem_append_right, add_assoc]

private theorem gotzmannTail_injective (s : ℕ) {lam mu : List ℕ}
    (hlam : IsGotzmannPartition lam) (hmu : IsGotzmannPartition mu)
    (heq : gotzmannTail s lam = gotzmannTail s mu) :
    lam = mu := by
  induction hn : lam.length + mu.length using Nat.strong_induction_on generalizing s lam mu with
  | ind k ih =>
    by_cases hlam0 : lam = []
    · subst hlam0
      by_cases hmu0 : mu = []
      · exact hmu0.symm
      · exfalso
        have h0 : gotzmannTail s [] = 0 := by simp [gotzmannTail]
        rw [h0] at heq
        exact (gotzmannTail_degree_and_leadingCoeff hmu hmu0).1 heq.symm
    · by_cases hmu0 : mu = []
      · subst hmu0
        exfalso
        have h0 : gotzmannTail s [] = 0 := by simp [gotzmannTail]
        rw [h0] at heq
        exact (gotzmannTail_degree_and_leadingCoeff hlam hlam0).1 heq
      · obtain ⟨_, hdeg1, hlc1⟩ := gotzmannTail_degree_and_leadingCoeff hlam hlam0
        obtain ⟨_, hdeg2, hlc2⟩ := gotzmannTail_degree_and_leadingCoeff hmu hmu0
        have ha1 : 1 ≤ lam.head hlam0 :=
          ((isGotzmannPartition_iff lam).mp hlam).2 _ (List.head_mem hlam0)
        have ha2 : 1 ≤ mu.head hmu0 :=
          ((isGotzmannPartition_iff mu).mp hmu).2 _ (List.head_mem hmu0)
        have hhead : lam.head hlam0 = mu.head hmu0 := by
          have : lam.head hlam0 - 1 = mu.head hmu0 - 1 := by rw [← hdeg1, ← hdeg2, heq]
          omega
        have hcnt : lam.count (lam.head hlam0) = mu.count (mu.head hmu0) := by
          have hlc : ((lam.count (lam.head hlam0) : ℕ) : ℚ) *
              (((lam.head hlam0 - 1).factorial : ℚ)⁻¹) =
              ((mu.count (mu.head hmu0) : ℕ) : ℚ) *
              (((mu.head hmu0 - 1).factorial : ℚ)⁻¹) := by
            rw [← hlc1, ← hlc2, heq]
          rw [hhead] at hlc ⊢
          have hfac : (((mu.head hmu0 - 1).factorial : ℚ)⁻¹) ≠ 0 :=
            inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
          exact Nat.cast_injective (mul_right_cancel₀ hfac hlc)
        obtain ⟨tl1, htl1_eq, hr1, htl1_g, _⟩ := isGotzmannPartition_split_head hlam hlam0
        obtain ⟨tl2, htl2_eq, _, htl2_g, _⟩ := isGotzmannPartition_split_head hmu hmu0
        set a := lam.head hlam0
        set r := lam.count a
        have htl2_eq' : mu = List.replicate r a ++ tl2 := by
          simpa [a, r, hhead, hcnt] using htl2_eq
        rw [htl1_eq, htl2_eq', gotzmannTail_append, gotzmannTail_append,
          List.length_replicate] at heq
        have htail_eq : gotzmannTail (s + r) tl1 = gotzmannTail (s + r) tl2 :=
          add_left_cancel heq
        have hlt_len : tl1.length + tl2.length < k := by
          rw [← hn, htl1_eq, htl2_eq', List.length_append, List.length_append,
            List.length_replicate]
          omega
        have htl_eq := ih _ hlt_len (s + r) htl1_g htl2_g htail_eq rfl
        rw [htl1_eq, htl2_eq', htl_eq]

/-- **Uniqueness of Gotzmann's decomposition**: two Gotzmann partitions with the same Gotzmann
polynomial are identical. -/
theorem gotzmannPoly_injective {lam mu : List ℕ}
    (hlam : IsGotzmannPartition lam) (hmu : IsGotzmannPartition mu)
    (heq : gotzmannPoly lam = gotzmannPoly mu) :
    lam = mu := by
  have h0 : ∀ l : List ℕ, gotzmannPoly l = gotzmannTail 0 l := fun l ↦ by
    rw [gotzmannPoly_eq_sum]
    simp [gotzmannTail]
  rw [h0, h0] at heq
  exact gotzmannTail_injective 0 hlam hmu heq

end Papers.arxiv_2405_12886
