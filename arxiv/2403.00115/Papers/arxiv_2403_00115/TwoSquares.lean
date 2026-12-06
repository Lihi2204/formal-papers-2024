module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.SLPConstruct

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SLPs as Sums of Two Squares (§3)

Formalization of Section 3 of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):

- `isTwoSoS_nat_iff` and `not_isTwoSoS_iff` (`thm:twososchar`, Dudley 2012 §18):
  characterization of sums of two squares via prime factors `p ≡ 3 (mod 4)` (direct recall
  of Mathlib's `Nat.eq_sq_add_sq_iff`).
- `equSLP_reduces_twoSoSSLP` (`lem:2sosseqslphard`): `EquSLP ≤_P TwoSoSSLP`.
- `posSLP_mem_NPWithOracle_twoSoSSLP_of_cramer` (`thm:2soshard`): assuming the Generalized
  Cramér Conjecture A (`GeneralizedCramerConjectureA`), `PosSLP ∈ NP^{TwoSoSSLP}`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity IntSLP Turing.MultiTapeTM

/-! ### Characterization of Sums of Two Squares (`thm:twososchar`) -/

/-- A natural number `n` is a sum of two integer squares iff every prime `p ≡ 3 (mod 4)` has
even exponent in the prime factorization of `n`. -/
theorem isTwoSoS_nat_iff (n : ℕ) :
    IsTwoSoS (n : ℤ) ↔ ∀ {p : ℕ}, p.Prime → p % 4 = 3 → Even (n.factorization p) := by
  have hcast : IsTwoSoS (n : ℤ) ↔ ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
    constructor
    · rintro ⟨a, b, h⟩
      refine ⟨a.natAbs, b.natAbs, ?_⟩
      have h1 : (a.natAbs : ℤ) ^ 2 = a ^ 2 := Int.natAbs_sq a
      have h2 : (b.natAbs : ℤ) ^ 2 = b ^ 2 := Int.natAbs_sq b
      exact_mod_cast (by linarith : (n : ℤ) = (a.natAbs : ℤ) ^ 2 + (b.natAbs : ℤ) ^ 2)
    · rintro ⟨a, b, h⟩
      exact ⟨a, b, by exact_mod_cast h⟩
  have hfac_eq_padic : ∀ {p : ℕ}, p.Prime → n.factorization p = padicValNat p n := by
    intro p hp
    rw [Nat.factorization_def n hp, Nat.padicValNat_def]
  rw [hcast, Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp hp3
    by_cases hmem : p ∈ n.primeFactors
    · rw [hfac_eq_padic hp]
      exact h p hmem hp3
    · have hzero : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hmem)
      rw [hzero]
      exact ⟨0, rfl⟩
  · intro h q hq hq3
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [← hfac_eq_padic hqp]
    exact h hqp hq3

/-- **Theorem (`thm:twososchar`, Dudley 2012 §18)**: An integer `n > 1` is not a sum of two
squares iff its prime-power decomposition contains a prime `p ≡ 3 (mod 4)` to an odd power. -/
theorem not_isTwoSoS_iff {n : ℕ} (_hn : 1 < n) :
    ¬ IsTwoSoS (n : ℤ) ↔ ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ Odd (n.factorization p) := by
  rw [isTwoSoS_nat_iff]
  push Not
  rfl

/-- Every prime `p ≡ 1 (mod 4)` is a sum of two integer squares. -/
theorem isTwoSoS_of_prime_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    IsTwoSoS (p : ℤ) := by
  rw [isTwoSoS_nat_iff]
  intro q hq hq3
  have hne : q ≠ p := by omega
  rw [hp.factorization, Finsupp.single_eq_of_ne hne]
  exact ⟨0, rfl⟩

/-- No negative integer is a sum of two integer squares. -/
theorem not_isTwoSoS_of_neg {N : ℤ} (hN : N < 0) : ¬ IsTwoSoS N := by
  rintro ⟨a, b, rfl⟩
  nlinarith [sq_nonneg a, sq_nonneg b]

/-! ### `EquSLP ≤_P TwoSoSSLP` (`lem:2sosseqslphard`) -/

/-- For every nonzero integer `N`, `3 * (N^2)^2` is not a sum of two squares. -/
private theorem not_isTwoSoS_three_mul_pow_four {N : ℤ} (hN : N ≠ 0) :
    ¬ IsTwoSoS (3 * (N ^ 2) ^ 2) := by
  let m : ℕ := (N ^ 2).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr (pow_ne_zero 2 hN)
  have hcast : 3 * (N ^ 2) ^ 2 = ((3 * m ^ 2 : ℕ) : ℤ) := by
    have hm_eq : (m : ℤ) = N ^ 2 := by
      dsimp only [m]; rw [Int.natCast_natAbs, abs_of_nonneg (sq_nonneg N)]
    rw [← hm_eq]; push_cast; ring
  rw [hcast, isTwoSoS_nat_iff]
  push Not
  refine ⟨3, Nat.prime_three, by norm_num, ?_⟩
  rw [Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hm_pos.ne'), Finsupp.coe_add, Pi.add_apply,
    Nat.prime_three.factorization_self, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  exact ⟨m.factorization 3, by omega⟩

/-- Polynomial-time gadget `P ↦ 3 * (P^2)^2` reducing `EquSLP` to `TwoSoSSLP`. -/
def equToTwoSoSGadget (P : IntSLP) : IntSLP :=
  IntSLP.mul (IntSLP.ofNatBinary 3) P.sq.sq

theorem eval_equToTwoSoSGadget (P : IntSLP) :
    (equToTwoSoSGadget P).eval = 3 * (P.eval ^ 2) ^ 2 := by
  simp only [equToTwoSoSGadget, IntSLP.eval_mul, IntSLP.eval_ofNatBinary, IntSLP.eval_sq]
  push_cast; ring

@[fun_prop]
theorem computableInPolyTime_equToTwoSoSGadget :
    ComputableInPolyTime equToTwoSoSGadget encIntSLP encIntSLP :=
  IntSLP.computableInPolyTime_mul.comp
    ((ComputableInPolyTime.const (IntSLP.ofNatBinary 3)).prod
      (IntSLP.computableInPolyTime_sq.comp IntSLP.computableInPolyTime_sq))

/-- **Lemma (`lem:2sosseqslphard`)**: `EquSLP ≤_P TwoSoSSLP`. -/
theorem equSLP_reduces_twoSoSSLP :
    PolyTimeReducible encIntSLP encIntSLP EquSLP TwoSoSSLP := by
  refine ⟨equToTwoSoSGadget, computableInPolyTime_equToTwoSoSGadget, fun P => ?_⟩
  change P.eval = 0 ↔ IsTwoSoS (equToTwoSoSGadget P).eval
  rw [eval_equToTwoSoSGadget]
  constructor
  · intro h0; rw [h0]; exact ⟨0, 0, by norm_num⟩
  · intro h2; by_contra hne; exact not_isTwoSoS_three_mul_pow_four hne h2

/-! ### Conditional Hardness `PosSLP ∈ NP^{TwoSoSSLP}` (`thm:2soshard`) -/

/-- Elementary bound `(Real.log t) ^ 2 ≤ 16 * Real.sqrt t` for `t ≥ 1`. -/
private theorem log_sq_le_sixteen_mul_sqrt {t : ℝ} (ht : 1 ≤ t) :
    (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  let u : ℝ := Real.sqrt (Real.sqrt t)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht0)
  have hu4 : u ^ 4 = t := by
    have h1 : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt t) ^ 2 := by rw [h1]
      _ = t := Real.sq_sqrt ht0.le
  have hlog : Real.log t = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; ring
  have hlog_le : Real.log u ≤ u := by
    have := Real.log_le_sub_one_of_pos hu_pos; linarith
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have hlog_u_nn : 0 ≤ Real.log u := by linarith
  have hsq : (Real.log u) ^ 2 ≤ u ^ 2 := by nlinarith
  have hu2 : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  rw [hlog]
  nlinarith

/-- From Generalized Cramér Conjecture A, there exists a threshold `s₀` such that for every
`s ≥ s₀` and every `N` with `2 ^ (3 * s) < N ≤ 2 ^ (2 ^ s)`, there is a prime `p ≡ 1 [MOD 4]`
in `[N, N + 2 ^ (3 * s)]`. -/
private theorem exists_prime_mod_four_eq_one_in_window (hCram : GeneralizedCramerConjectureA) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ N : ℕ, 2 ^ (3 * s) < N → N ≤ 2 ^ (2 ^ s) →
      ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ N ≤ p ∧ p ≤ N + 2 ^ (3 * s) := by
  obtain ⟨C, hCpos, hC⟩ := hCram 4 1 (by norm_num) (by norm_num) (by decide)
  have htot4 : Nat.totient 4 = 2 := by decide
  -- Choose `s₀` large enough that `2 ^ s₀ > 8 * C + 1` and `2 ^ (3 * s₀) > (64 * C) ^ 2 + 10`.
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ,
      (8 * C + 1 < (2 : ℝ) ^ s₀) ∧ ((64 * C) ^ 2 + 10 < (2 : ℝ) ^ (3 * s₀)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max (8 * C + 1) ((64 * C) ^ 2 + 10))
    refine ⟨n, ?_, ?_⟩
    · have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      linarith [le_max_left (8 * C + 1) ((64 * C) ^ 2 + 10)]
    · have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (3 * n) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [le_max_right (8 * C + 1) ((64 * C) ^ 2 + 10)]
  refine ⟨s₀, fun s hs N hN_lo hN_hi => ?_⟩
  have h2s_ge : (2 : ℝ) ^ s₀ ≤ (2 : ℝ) ^ s := pow_le_pow_right₀ (by norm_num) hs
  have h23s_ge : (2 : ℝ) ^ (3 * s₀) ≤ (2 : ℝ) ^ (3 * s) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hN_gt10 : 10 < N := by
    have h1 : (10 : ℝ) < (2 : ℝ) ^ (3 * s) := by nlinarith [sq_nonneg (64 * C)]
    have h2 : (2 : ℝ) ^ (3 * s) < (N : ℝ) := by exact_mod_cast hN_lo
    exact_mod_cast (lt_trans h1 h2)
  -- Existence of a prime `p ≥ N` with `p % 4 = 1` via Dirichlet's theorem.
  have hexP : ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ N ≤ p := by
    have hunit : IsUnit ((1 : ℕ) : ZMod 4) := by simp
    obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_eq_mod (q := 4) (a := (1 : ZMod 4)) hunit N
    have hmodeq : p ≡ 1 [MOD 4] := (ZMod.natCast_eq_natCast_iff p 1 4).mp hp_mod
    exact ⟨p, hp_prime, by rw [Nat.ModEq] at hmodeq; omega, hp_gt.le⟩
  classical
  let p := Nat.find hexP
  have hp_spec : p.Prime ∧ p % 4 = 1 ∧ N ≤ p := Nat.find_spec hexP
  have hp_min : ∀ q, q < p → q.Prime → q % 4 = 1 → q < N := by
    intro q hqp hq hq1
    by_contra hge
    exact Nat.find_min hexP hqp ⟨hq, hq1, Nat.le_of_not_lt hge⟩
  -- Let `p_prev` be the largest prime `< p` with `p_prev % 4 = 1` (exists since `5 < N ≤ p`).
  let prevSet := (Finset.range p).filter (fun q => q.Prime ∧ q % 4 = 1)
  have h5_mem : 5 ∈ prevSet := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by decide, by norm_num⟩
  let p_prev := prevSet.max' ⟨5, h5_mem⟩
  have hp_prev_mem : p_prev ∈ prevSet := Finset.max'_mem prevSet ⟨5, h5_mem⟩
  rw [Finset.mem_filter, Finset.mem_range] at hp_prev_mem
  have hp_prev_lt_N : p_prev < N := hp_min p_prev hp_prev_mem.1 hp_prev_mem.2.1 hp_prev_mem.2.2
  have hno_between : ∀ q, p_prev < q → q < p → q.Prime → q % 4 ≠ 1 := by
    intro q hq1 hq2 hqp hqmod
    have hqmem : q ∈ prevSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq2, hqp, hqmod⟩
    have hle := Finset.le_max' prevSet q hqmem
    omega
  -- Therefore `p - p_prev ≤ primeGapAP 4 1 p`.
  have hgap_le : p - p_prev ≤ primeGapAP 4 1 p :=
    le_primeGapAP hp_prev_mem.2.1 hp_spec.1 hp_prev_mem.2.2 hp_spec.2.1
      hp_prev_mem.1 le_rfl hno_between
  have hgap_bd : ((p - p_prev : ℕ) : ℝ) ≤ 2 * C * (Real.log (p : ℝ)) ^ 2 := by
    have h1 : ((p - p_prev : ℕ) : ℝ) ≤ (primeGapAP 4 1 p : ℝ) := by exact_mod_cast hgap_le
    have h2 := hC p (by omega)
    rw [htot4] at h2
    push_cast at h2
    linarith
  -- Show `p < 2 * N` by contradiction from `hgap_bd` and `log_sq_le_sixteen_mul_sqrt`.
  have hp_lt_2N : p < 2 * N := by
    by_contra hge
    have hp_ge : 2 * N ≤ p := Nat.le_of_not_lt hge
    have hp_sub : (p : ℝ) / 2 ≤ ((p - p_prev : ℕ) : ℝ) := by
      have : p ≤ 2 * (p - p_prev) := by omega
      have : (p : ℝ) ≤ 2 * ((p - p_prev : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hlog_sq := log_sq_le_sixteen_mul_sqrt (t := (p : ℝ)) (by exact_mod_cast (by omega : 1 ≤ p))
    have hsqrt_lt : Real.sqrt (p : ℝ) ≤ 64 * C := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      have h1 : (p : ℝ) / 2 ≤ 32 * C * Real.sqrt (p : ℝ) := by nlinarith
      nlinarith [Real.sqrt_pos.mpr hp_pos]
    have hp_le_C : (p : ℝ) ≤ (64 * C) ^ 2 := by
      have hp_pos : (0 : ℝ) ≤ (p : ℝ) := by positivity
      calc (p : ℝ) = (Real.sqrt (p : ℝ)) ^ 2 := (Real.sq_sqrt hp_pos).symm
        _ ≤ (64 * C) ^ 2 := by nlinarith [Real.sqrt_nonneg (p : ℝ)]
    have hN_gt_C : (64 * C) ^ 2 < (N : ℝ) := by
      have h1 : (2 : ℝ) ^ (3 * s) < (N : ℝ) := by exact_mod_cast hN_lo
      linarith
    have hp_ge_N : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_spec.2.2
    linarith
  -- Now bound `p - N ≤ p - p_prev ≤ 2 * C * (log (2 * 2^(2^s)))^2 ≤ 2^(3*s)`.
  have hp_le_pow : (p : ℝ) ≤ (2 : ℝ) ^ (2 ^ s + 1) := by
    have h1 : p ≤ 2 * 2 ^ (2 ^ s) := by omega
    have h2 : (p : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ s) := by exact_mod_cast h1
    rw [pow_succ, mul_comm]; exact h2
  have hlog_p : Real.log (p : ℝ) ≤ ((2 ^ s + 1 : ℕ) : ℝ) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    calc Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 ^ s + 1)) := Real.log_le_log hp_pos hp_le_pow
      _ = ((2 ^ s + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 ^ s + 1)
      _ ≤ ((2 ^ s + 1 : ℕ) : ℝ) * 1 := by
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
      _ = ((2 ^ s + 1 : ℕ) : ℝ) := mul_one _
  have hlog_sq_le : (Real.log (p : ℝ)) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * s) := by
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have h1 : ((2 ^ s + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ s := by
      push_cast
      have : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
      linarith
    have h2 : Real.log (p : ℝ) ≤ 2 * (2 : ℝ) ^ s := hlog_p.trans h1
    calc (Real.log (p : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ s) ^ 2 := by nlinarith
      _ = 4 * ((2 : ℝ) ^ s) ^ 2 := by ring
      _ = 4 * (2 : ℝ) ^ (2 * s) := by rw [← pow_mul, mul_comm s 2]
  have hdiff_le : ((p - p_prev : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * s) := by
    have h8C : 8 * C ≤ (2 : ℝ) ^ s := by linarith
    calc ((p - p_prev : ℕ) : ℝ) ≤ 2 * C * (Real.log (p : ℝ)) ^ 2 := hgap_bd
      _ ≤ 2 * C * (4 * (2 : ℝ) ^ (2 * s)) := mul_le_mul_of_nonneg_left hlog_sq_le (by positivity)
      _ = (8 * C) * (2 : ℝ) ^ (2 * s) := by ring
      _ ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ (2 * s) := mul_le_mul_of_nonneg_right h8C (by positivity)
      _ = (2 : ℝ) ^ (3 * s) := by rw [← pow_add]; congr 1; omega
  have hdiff_nat : p - p_prev ≤ 2 ^ (3 * s) := by exact_mod_cast hdiff_le
  exact ⟨p, hp_spec.1, hp_spec.2.1, hp_spec.2.2, by omega⟩

/-- **Theorem (`thm:2soshard`)**: Assuming Generalized Cramér Conjecture A (`conj:gencramconj`),
`PosSLP ∈ NP^{TwoSoSSLP}`. -/
theorem posSLP_mem_NPWithOracle_twoSoSSLP_of_cramer (hCram : GeneralizedCramerConjectureA) :
    PosSLP ∈ NPWithOracle (encIntSLP '' TwoSoSSLP) encIntSLP := by
  classical
  obtain ⟨s₀, hs₀⟩ := exists_prime_mod_four_eq_one_in_window hCram
  let O := encIntSLP '' TwoSoSSLP
  let K₀ : ℕ := 2 ^ (2 ^ s₀)
  let Mfn : IntSLP → ℕ := fun P => max (2 ^ (3 * P.size)) K₀
  let Tfn : IntSLP → ℕ := fun P => 2 * Mfn P + 1
  -- Candidate exact value `N' ∈ [-M, M]` recovered from `P.evalMod T`.
  let candVal : IntSLP → ℤ := fun P =>
    let r := P.evalMod (Tfn P)
    if r ≤ Mfn P then (r : ℤ) else (r : ℤ) - (Tfn P : ℤ)
  -- Polynomial-time certificates for `Mfn`, `Tfn`, `candVal`.
  have hMfn : ComputableInPolyTime Mfn encIntSLP encNat := by
    have h3s : ComputableInPolyTime (fun P : IntSLP => 3 * P.size) encIntSLP encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
        IntSLP.computableInPolyTime_size
    have h23s := ComputableInPolyTime.binary_two_pow.comp h3s
    have hK₀ := ComputableInPolyTime.const (encIn := encIntSLP) (encOut := encNat) K₀
    exact (ComputableInPolyTime.ite (h23s.binary_le' hK₀) hK₀ h23s).of_enc_eq fun P =>
      congrArg encNat (by
        by_cases h : 2 ^ (3 * P.size) ≤ K₀
        · simp [Mfn, h]
        · simp [Mfn, h, le_of_not_ge])
  have hTfn : ComputableInPolyTime Tfn encIntSLP encNat :=
    (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hMfn)).binary_add'
      (ComputableInPolyTime.const 1)
  have hcandVal : ComputableInPolyTime candVal encIntSLP encIntBin := by
    have hr : ComputableInPolyTime (fun P : IntSLP => P.evalMod (Tfn P)) encIntSLP encNat :=
      IntSLP.computableInPolyTime_evalMod.comp (ComputableInPolyTime.id'.prod hTfn)
    have hcond := hr.binary_le' hMfn
    have hrZ := ComputableInPolyTime.intBin_natCast.comp hr
    have hTZ := ComputableInPolyTime.intBin_natCast.comp hTfn
    exact (ComputableInPolyTime.ite hcond hrZ (hrZ.intBin_sub' hTZ)).of_enc_eq fun P =>
      congrArg encIntBin (by simp [candVal])
  -- Oracle query checking `P.eval = candVal P` via `equToTwoSoSGadget`.
  let eqQuery : IntSLP → IntSLP := fun P =>
    equToTwoSoSGadget (IntSLP.sub P (IntSLP.ofIntBinary (candVal P)))
  have heqQuery : ComputableInPolyTime eqQuery encIntSLP encIntSLP :=
    computableInPolyTime_equToTwoSoSGadget.comp
      (IntSLP.computableInPolyTime_sub.comp
        (ComputableInPolyTime.id'.prod (IntSLP.computableInPolyTime_ofIntBinary.comp hcandVal)))
  have hIsSmall : ComputableInPolyTimeWithOracle O
      (fun p : IntSLP × List Bool => decide (encIntSLP (eqQuery p.1) ∈ O))
      (encPair encIntSLP encBits) encBool :=
    (computableInPolyTimeWithOracle_mem O).preprocess
      (heqQuery.comp (ComputableInPolyTime.fst encIntSLP encBits)).encoding_comp
  -- Certificate decoding: read the first `3 * P.size + 1` bits of `w` as a binary natural `S`.
  let certNat : IntSLP × List Bool → ℕ := fun p =>
    Cslib.BitString.binaryValue (p.2.take (3 * p.1.size + 1))
  have hcertNat : ComputableInPolyTime certNat (encPair encIntSLP encBits) encNat := by
    have hlen : ComputableInPolyTime (fun p : IntSLP × List Bool => 3 * p.1.size + 1)
        (encPair encIntSLP encBits) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          (IntSLP.computableInPolyTime_size.comp (ComputableInPolyTime.fst encIntSLP encBits)))
        (ComputableInPolyTime.const 1)
    have htake : ComputableInPolyTime
        (fun p : IntSLP × List Bool => p.2.take (3 * p.1.size + 1))
        (encPair encIntSLP encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd encIntSLP encBits) hlen
    exact ComputableInPolyTime.bitsBinaryValue.comp htake
  -- Oracle query checking `P.eval + S ∈ TwoSoS`.
  let shiftQuery : IntSLP × List Bool → IntSLP := fun p =>
    IntSLP.add p.1 (IntSLP.ofNatBinary (certNat p))
  have hshiftQuery : ComputableInPolyTime shiftQuery (encPair encIntSLP encBits) encIntSLP :=
    IntSLP.computableInPolyTime_add.comp
      ((ComputableInPolyTime.fst encIntSLP encBits).prod
        (IntSLP.computableInPolyTime_ofNatBinary.comp hcertNat))
  have hShift2SoS : ComputableInPolyTimeWithOracle O
      (fun p : IntSLP × List Bool => decide (encIntSLP (shiftQuery p) ∈ O))
      (encPair encIntSLP encBits) encBool :=
    (computableInPolyTimeWithOracle_mem O).preprocess hshiftQuery.encoding_comp
  -- Verifier `V`: if `P.eval = candVal P`, decide `0 < candVal P`; else check `S ≤ 2^(3s)` and
  -- `P.eval + S ∈ TwoSoS`.
  let V : IntSLP × List Bool → Bool := fun p =>
    if decide (encIntSLP (eqQuery p.1) ∈ O) then decide (0 < candVal p.1)
    else decide (certNat p ≤ 2 ^ (3 * p.1.size)) && decide (encIntSLP (shiftQuery p) ∈ O)
  have hV_comp : ComputableInPolyTimeWithOracle O V (encPair encIntSLP encBits) encBool := by
    have hcandPos : ComputableInPolyTime (fun p : IntSLP × List Bool => decide (0 < candVal p.1))
        (encPair encIntSLP encBits) encBool :=
      ComputableInPolyTime.intBin_isPos.comp
        (hcandVal.comp (ComputableInPolyTime.fst encIntSLP encBits))
    have hSle : ComputableInPolyTime
        (fun p : IntSLP × List Bool => decide (certNat p ≤ 2 ^ (3 * p.1.size)))
        (encPair encIntSLP encBits) encBool := by
      have h23s : ComputableInPolyTime (fun p : IntSLP × List Bool => 2 ^ (3 * p.1.size))
          (encPair encIntSLP encBits) encNat :=
        ComputableInPolyTime.binary_two_pow.comp
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
            (IntSLP.computableInPolyTime_size.comp (ComputableInPolyTime.fst encIntSLP encBits)))
      exact hcertNat.binary_le' h23s
    have hall := hIsSmall.prod
      ((hcandPos.computableInPolyTimeWithOracle O).prod
        ((hSle.computableInPolyTimeWithOracle O).prod hShift2SoS))
    let comb : Bool × Bool × Bool × Bool → Bool := fun b =>
      if b.1 then b.2.1 else b.2.2.1 && b.2.2.2
    exact hall.map (ComputableInPolyTime.of_finite comb)
  -- Certificate length polynomial: `3 * X + 1`.
  let certPoly : Polynomial ℕ := 3 * Polynomial.X + 1
  refine ⟨certPoly, V, hV_comp, fun P => ?_⟩
  have hlen_le : 3 * P.size + 1 ≤ certPoly.eval (encIntSLP P).length := by
    have hs_le : P.size ≤ (encIntSLP P).length :=
      SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) P.gates
    simp only [certPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, Polynomial.eval_one]
    omega
  -- Semantic equivalence for the two oracle tests.
  have heq_iff : encIntSLP (eqQuery P) ∈ O ↔ P.eval = candVal P := by
    change encIntSLP (eqQuery P) ∈ encIntSLP '' TwoSoSSLP ↔ _
    rw [encIntSLP.injective.mem_set_image]
    change IsTwoSoS (eqQuery P).eval ↔ _
    dsimp only [eqQuery]
    rw [eval_equToTwoSoSGadget, IntSLP.eval_sub, IntSLP.eval_ofIntBinary]
    constructor
    · intro h2; by_contra hne
      exact not_isTwoSoS_three_mul_pow_four (sub_ne_zero.mpr hne) h2
    · intro heq; rw [heq, sub_self]; exact ⟨0, 0, by norm_num⟩
  have hshift_iff : ∀ w, encIntSLP (shiftQuery (P, w)) ∈ O ↔
      IsTwoSoS (P.eval + (certNat (P, w) : ℤ)) := fun w => by
    change encIntSLP (shiftQuery (P, w)) ∈ encIntSLP '' TwoSoSSLP ↔ _
    rw [encIntSLP.injective.mem_set_image]
    change IsTwoSoS (shiftQuery (P, w)).eval ↔ _
    simp only [shiftQuery, IntSLP.eval_add, IntSLP.eval_ofNatBinary]
  -- Key recovery property: if `|P.eval| ≤ Mfn P`, then `P.eval = candVal P`.
  have hrecover : |P.eval| ≤ (Mfn P : ℤ) → P.eval = candVal P := by
    intro habs
    have hTpos : 0 < Tfn P := by dsimp only [Tfn]; omega
    have hmod : (P.evalMod (Tfn P) : ℤ) ≡ P.eval [ZMOD (Tfn P : ℤ)] := P.evalMod_modEq hTpos
    have hlt : P.evalMod (Tfn P) < Tfn P := P.evalMod_lt hTpos
    have hcand_mod : candVal P ≡ P.eval [ZMOD (Tfn P : ℤ)] := by
      dsimp only [candVal]
      split_ifs
      · exact hmod
      · exact (Int.ModEq.sub_right (Tfn P : ℤ) hmod).trans (by
          rw [Int.modEq_iff_dvd]; exact ⟨1, by ring⟩)
    have hcand_bd : |candVal P| ≤ (Mfn P : ℤ) := by
      dsimp only [candVal, Tfn] at hlt ⊢
      split_ifs with hle
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hle
      · rw [abs_of_nonpos (by omega)]; omega
    have hdvd : (Tfn P : ℤ) ∣ P.eval - candVal P := hcand_mod.dvd
    obtain ⟨k, hk⟩ := hdvd
    have hTdef : (Tfn P : ℤ) = 2 * (Mfn P : ℤ) + 1 := by dsimp only [Tfn]; push_cast; ring
    have hdiff_bd : |P.eval - candVal P| ≤ 2 * (Mfn P : ℤ) := by
      calc |P.eval - candVal P| ≤ |P.eval| + |candVal P| := abs_sub _ _
        _ ≤ (Mfn P : ℤ) + (Mfn P : ℤ) := add_le_add habs hcand_bd
        _ = 2 * (Mfn P : ℤ) := by ring
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : 1 ≤ |k| := by have := abs_pos.mpr hkne; omega
      have h2 : (Tfn P : ℤ) ≤ |P.eval - candVal P| := by
        rw [hk, abs_mul, abs_of_pos (by omega : (0 : ℤ) < (Tfn P : ℤ))]
        nlinarith
      linarith
    rw [hk0, mul_zero] at hk
    linarith
  change 0 < P.eval ↔ ∃ w : List Bool, w.length = certPoly.eval (encIntSLP P).length ∧
    V (P, w) = true
  by_cases hEq : P.eval = candVal P
  · have hVeq : ∀ w, V (P, w) = decide (0 < P.eval) := fun w => by
      dsimp only [V]
      have hc : decide (encIntSLP (eqQuery P) ∈ O) = true := decide_eq_true_eq.mpr (heq_iff.mpr hEq)
      simp only [hc, ↓reduceIte, hEq]
    simp only [hVeq, decide_eq_true_eq]
    constructor
    · intro hpos
      exact ⟨List.replicate (certPoly.eval (encIntSLP P).length) false, List.length_replicate, hpos⟩
    · rintro ⟨_, _, hpos⟩; exact hpos
  · -- Large case: `|P.eval| > Mfn P`, so `2 ^ (3 * P.size) < |P.eval|` and `s₀ ≤ P.size`.
    have habs_gt : (Mfn P : ℤ) < |P.eval| := by
      by_contra hle; exact hEq (hrecover (not_lt.mp hle))
    have hM_ge1 : 2 ^ (3 * P.size) ≤ Mfn P := le_max_left _ _
    have hM_ge2 : K₀ ≤ Mfn P := le_max_right _ _
    have hs_ge : s₀ ≤ P.size := by
      by_contra hlt
      have h1 : P.eval.natAbs ≤ 2 ^ (2 ^ P.size) := P.natAbs_eval_le
      have h2 : 2 ^ (2 ^ P.size) ≤ K₀ :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : |P.eval| ≤ (Mfn P : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast (h1.trans (h2.trans hM_ge2))
      omega
    have hVeq : ∀ w, V (P, w) = true ↔
        certNat (P, w) ≤ 2 ^ (3 * P.size) ∧ IsTwoSoS (P.eval + (certNat (P, w) : ℤ)) := fun w => by
      dsimp only [V]
      have hne : decide (encIntSLP (eqQuery P) ∈ O) = false := by simp [heq_iff, hEq]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        hshift_iff]
    simp only [hVeq]
    constructor
    · intro hpos
      have hN_lo : 2 ^ (3 * P.size) < P.eval.natAbs := by
        have h1 : (Mfn P : ℤ) < P.eval := by rwa [abs_of_pos hpos] at habs_gt
        have h2 : (P.eval.natAbs : ℤ) = P.eval := by
          rw [Int.natCast_natAbs, abs_of_pos hpos]
        omega
      obtain ⟨p, hp_prime, hp_mod4, hp_ge, hp_le⟩ :=
        hs₀ P.size hs_ge P.eval.natAbs hN_lo P.natAbs_eval_le
      let S : ℕ := p - P.eval.natAbs
      have hS_le : S ≤ 2 ^ (3 * P.size) := by omega
      have hS_lt : S < 2 ^ (3 * P.size + 1) := by
        calc S ≤ 2 ^ (3 * P.size) := hS_le
          _ < 2 ^ (3 * P.size + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
      -- Construct bitstring witness `w` of length `certPoly.eval (encIntSLP P).length` whose
      -- first `3 * P.size + 1` bits encode `S` (MSB-first, matching `binaryValue`).
      let w0 : List Bool := ((List.range (3 * P.size + 1)).map (fun i => S.testBit i)).reverse
      let pad : ℕ := certPoly.eval (encIntSLP P).length - (3 * P.size + 1)
      let w : List Bool := w0 ++ List.replicate pad false
      have hw0_len : w0.length = 3 * P.size + 1 := by simp [w0]
      have hw_len : w.length = certPoly.eval (encIntSLP P).length := by
        simp [w, hw0_len, pad]; omega
      have htake : w.take (3 * P.size + 1) = w0 := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hbin : Cslib.BitString.binaryValue w0 = S := by
        have haux : ∀ k m : ℕ, m < 2 ^ k →
            Cslib.BitString.binaryValue (((List.range k).map fun i => m.testBit i).reverse) =
              m := by
          intro k
          induction k with
          | zero => intro m hm; simp at hm; simp [hm, Cslib.BitString.binaryValue]
          | succ k ih =>
            intro m hm
            have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) :=
              List.range_succ_eq_map
            rw [hrange, List.map_cons, List.reverse_cons]
            have hmap : List.map (fun i => m.testBit i) ((List.range k).map (· + 1)) =
                (List.range k).map (fun i => (m / 2).testBit i) := by
              rw [List.map_map]
              refine List.map_congr_left fun i _ => ?_
              simp [Nat.testBit_div_two]
            rw [hmap]
            have hstep : Cslib.BitString.binaryValue
                (((List.range k).map fun i => (m / 2).testBit i).reverse ++ [m.testBit 0]) =
                2 * Cslib.BitString.binaryValue
                  (((List.range k).map fun i => (m / 2).testBit i).reverse) +
                  (m.testBit 0).toNat := by
              simp [Cslib.BitString.binaryValue, List.foldl_append]
            rw [hstep, ih (m / 2) (by rw [pow_succ'] at hm; omega), Nat.testBit_zero]
            have hmod : (decide (m % 2 = 1)).toNat = m % 2 := by
              cases h : m % 2 with
              | zero => simp
              | succ r =>
                have : r = 0 := by omega
                subst this; simp
            rw [hmod]; omega
        exact haux (3 * P.size + 1) S hS_lt
      refine ⟨w, hw_len, ?_, ?_⟩
      · simp only [certNat, htake, hbin]; exact hS_le
      · simp only [certNat, htake, hbin]
        have heq_p : P.eval + (S : ℤ) = (p : ℤ) := by
          have h1 : (P.eval.natAbs : ℤ) = P.eval := by
            rw [Int.natCast_natAbs, abs_of_pos hpos]
          have h2 : P.eval.natAbs + S = p := by omega
          have h3 : (P.eval.natAbs : ℤ) + (S : ℤ) = (p : ℤ) := by exact_mod_cast h2
          linarith
        rw [heq_p]
        exact isTwoSoS_of_prime_mod_four_eq_one hp_prime hp_mod4
    · rintro ⟨w, _, hSle, hsos⟩
      by_contra hle
      have hneg : P.eval < -(Mfn P : ℤ) := by
        have hnp : P.eval ≤ 0 := not_lt.mp hle
        rw [abs_of_nonpos hnp] at habs_gt
        linarith
      have hsum_neg : P.eval + (certNat (P, w) : ℤ) < 0 := by
        have h1 : (certNat (P, w) : ℤ) ≤ (Mfn P : ℤ) := by
          exact_mod_cast hSle.trans hM_ge1
        linarith
      exact not_isTwoSoS_of_neg hsum_neg hsos

end Papers.arxiv_2403_00115
