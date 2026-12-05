module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Lassuyt, Emma Vancayseele, Wouter
   Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele, "A Novel Interpolation-Based
   Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary",
   arXiv:2408.16483, https://arxiv.org/abs/2408.16483, DOI:
   https://doi.org/10.1007/s00033-025-02499-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16483.MooreExpBounds

/-!
# Certified Finite-Index Base Cases for Moore's Exponential Series ($0 \le \ell \le 34$)

This module establishes verified two-sided rational enclosures for the normalized coefficient
sequence $S_\ell = a_\ell (\pi e)^{2\ell}$ and residual sequence $\rho_\ell$ for $0 \le \ell \le 34$
using pure integer interval arithmetic checked by kernel reduction (`decide`), under standard Lean
axioms. The certified base cases seed the strong induction for $n \ge 35$ in
`Papers.arxiv_2408_16483.MooreDivergence`.
-/

public section

namespace Papers.arxiv_2408_16483

open Real
open scoped BigOperators

/-! ### 1. Exact Integer Floor/Ceiling Division and Pair-Sum Primitives -/

private def scaleG : ℤ := 10 ^ 18
private def scaleE : ℤ := 10 ^ 8
private def scaleP : ℤ := 10 ^ 12
private def scaleSDiv : ℤ := 10 ^ 14

private def cdivLo (a d : ℤ) : ℤ := a / d

private def cdivHi (a d : ℤ) : ℤ := -((-a) / d)

private def ble (a b : ℤ) : Bool := decide (a ≤ b)

private def blt (a b : ℤ) : Bool := decide (a < b)

private lemma ble_eq_true {a b : ℤ} : ble a b = true ↔ a ≤ b :=
  decide_eq_true_iff

private lemma blt_eq_true {a b : ℤ} : blt a b = true ↔ a < b :=
  decide_eq_true_iff

private lemma cdivLo_mul_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    d * cdivLo a d ≤ a := by
  have hrem : 0 ≤ a % d := Int.emod_nonneg a (ne_of_gt hd)
  have hdiv : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  dsimp only [cdivLo]
  omega

private lemma le_mul_cdivHi (a : ℤ) {d : ℤ} (hd : 0 < d) :
    a ≤ d * cdivHi a d := by
  have h := cdivLo_mul_le (-a) hd
  dsimp only [cdivHi, cdivLo] at h ⊢
  linarith

private lemma cdivLo_cast_le (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (cdivLo a d : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR, mul_comm]
  exact_mod_cast cdivLo_mul_le a hd

private lemma div_le_cdivHi_cast (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (cdivHi a d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR, mul_comm]
  exact_mod_cast le_mul_cdivHi a hd

private def sumPairs (f : ℕ → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | k + 1 =>
    let acc := sumPairs f k
    let t := f k
    (acc.1 + t.1, acc.2 + t.2)

private lemma sumPairs_fst (f : ℕ → ℤ × ℤ) (n : ℕ) :
    (sumPairs f n).1 = ∑ k ∈ Finset.range n, (f k).1 := by
  induction n with
  | zero => simp [sumPairs]
  | succ k ih => simp [sumPairs, Finset.sum_range_succ, ih]

private lemma sumPairs_snd (f : ℕ → ℤ × ℤ) (n : ℕ) :
    (sumPairs f n).2 = ∑ k ∈ Finset.range n, (f k).2 := by
  induction n with
  | zero => simp [sumPairs]
  | succ k ih => simp [sumPairs, Finset.sum_range_succ, ih]

/-! ### 2. Interval Tables for $73^\ell a_\ell$, $((\pi e)^2/73)^\ell$, $S_\ell$, and $\rho_\ell$ -/

/-- Certified interval enclosures `(lo, hi)` for `10^18 * 73^ℓ * expTildeNorm ℓ` (`0 ≤ ℓ ≤ 34`). -/
private def gWit : List (ℤ × ℤ) := [
  (1000000000000000000, 1000000000000000000),
  (12166666666666666666, 12166666666666666667),
  (3837757201646090534, 3837757201646090536),
  (3482628380952380950, 3482628380952380955),
  (3568052615419079455, 3568052615419079465),
  (3757071725612395780, 3757071725612395799),
  (3975383103771856103, 3975383103771856138),
  (4199811696995789908, 4199811696995789970),
  (4422114107299334860, 4422114107299334972),
  (4639297458016063979, 4639297458016064182),
  (4850404550168905833, 4850404550168906202),
  (5055307247617443448, 5055307247617444123),
  (5254216899502280697, 5254216899502281941),
  (5447475030577385284, 5447475030577387593),
  (5635461018888161877, 5635461018888166197),
  (5818551146360886655, 5818551146360894792),
  (5997101090024914262, 5997101090024929689),
  (6171439375336482039, 6171439375336511448),
  (6341865989487211199, 6341865989487267553),
  (6508653371858158832, 6508653371858267315),
  (6672048419456852983, 6672048419457062686),
  (6832274836135770472, 6832274836136177360),
  (6989535499158713406, 6989535499159505585),
  (7144014691645692566, 7144014691647239665),
  (7295880138780924494, 7295880138783954498),
  (7445284830935609525, 7445284830941559241),
  (7592368639096331928, 7592368639108042741),
  (7737259738129647506, 7737259738152748766),
  (7880075857226408694, 7880075857272072375),
  (8020925377441986346, 8020925377532419841),
  (8159908295240067302, 8159908295419480295),
  (8297117069247745298, 8297117069604273092),
  (8432637365508187504, 8432637366217767770),
  (8566548714614099825, 8566548716028382974),
  (8698925092333895387, 8698925095156563346)
]

private def gTerm (m : ℕ) (k : ℕ) : ℤ × ℤ :=
  let ℓ := m + 1
  let i := k + 1
  let base : ℕ := if i = ℓ then 1 else 2 * (ℓ - i) - 1
  let num : ℤ := ((base ^ (2 * ℓ - 1) * 73 ^ i : ℕ) : ℤ)
  let den : ℤ := (((2 * ℓ - 1) ^ (2 * ℓ - 1) * (2 * i + 1).factorial : ℕ) : ℤ)
  let p := gWit.getD (m - k) (0, 0)
  if i % 2 = 1 then
    (cdivLo (p.1 * num) den, cdivHi (p.2 * num) den)
  else
    (cdivLo (-p.2 * num) den, cdivHi (-p.1 * num) den)

private def gStep (m : ℕ) : ℤ × ℤ :=
  sumPairs (gTerm m) (m + 1)

private def gWitCert : Bool :=
  (List.range 34).all fun m ↦
    let s := gStep m
    let p := gWit.getD (m + 1) (0, 0)
    ble p.1 s.1 && ble s.2 p.2

private lemma gWitCert_eq_true : gWitCert = true := by
  decide

private lemma range_all_mem {n : ℕ} {p : ℕ → Bool}
    (h : (List.range n).all p = true) {k : ℕ} (hk : k < n) :
    p k = true :=
  List.all_eq_true.mp h k (List.mem_range.mpr hk)

private lemma gWit_sound :
    ∀ ℓ ≤ 34,
      let p := gWit.getD ℓ (0, 0)
      (p.1 : ℝ) / (scaleG : ℝ) ≤ (73 : ℝ) ^ ℓ * expTildeNorm ℓ ∧
        (73 : ℝ) ^ ℓ * expTildeNorm ℓ ≤ (p.2 : ℝ) / (scaleG : ℝ) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro hℓ34
    cases ℓ with
    | zero =>
      simp [gWit, scaleG]
    | succ m =>
      have hm34 : m < 34 := by omega
      have hstep_cert := range_all_mem gWitCert_eq_true hm34
      rw [Bool.and_eq_true] at hstep_cert
      have hlo_step : (gWit.getD (m + 1) (0, 0)).1 ≤ (gStep m).1 :=
        ble_eq_true.mp hstep_cert.1
      have hhi_step : (gStep m).2 ≤ (gWit.getD (m + 1) (0, 0)).2 :=
        ble_eq_true.mp hstep_cert.2
      have hG_pos : (0 : ℝ) < (scaleG : ℝ) := by norm_num [scaleG]
      have hrec :
          (73 : ℝ) ^ (m + 1) * expTildeNorm (m + 1) =
            ∑ k ∈ Finset.range (m + 1),
              (|2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1| /
                  (2 * ((m + 1 : ℕ) : ℝ) - 1)) ^ (2 * (m + 1) - 1) *
                ((-1 : ℝ) ^ (k + 2) * (73 : ℝ) ^ (k + 1) / (((2 * (k + 1) + 1).factorial : ℕ) : ℝ))
                * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) := by
        rw [expTildeNorm_rec (Nat.succ_pos m), Finset.mul_sum]
        have hIco : Finset.Icc 1 (m + 1) = Finset.Ico 1 (m + 2) := rfl
        rw [hIco, Finset.sum_Ico_eq_sum_range]
        have hsub : m + 2 - 1 = m + 1 := by omega
        rw [hsub]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1k : 1 + k = k + 1 := by omega
        have hsubk : m + 1 - (k + 1) = m - k := by omega
        have hpow : (73 : ℝ) ^ (m + 1) = (73 : ℝ) ^ (k + 1) * (73 : ℝ) ^ (m - k) := by
          rw [← pow_add]; congr 1; omega
        rw [h1k, hsubk, hpow]
        ring
      have hterm : ∀ k ∈ Finset.range (m + 1),
          ((gTerm m k).1 : ℝ) / (scaleG : ℝ) ≤
            (|2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1| /
                (2 * ((m + 1 : ℕ) : ℝ) - 1)) ^ (2 * (m + 1) - 1) *
              ((-1 : ℝ) ^ (k + 2) * (73 : ℝ) ^ (k + 1) / (((2 * (k + 1) + 1).factorial : ℕ) : ℝ))
              * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) ∧
          (|2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1| /
              (2 * ((m + 1 : ℕ) : ℝ) - 1)) ^ (2 * (m + 1) - 1) *
            ((-1 : ℝ) ^ (k + 2) * (73 : ℝ) ^ (k + 1) / (((2 * (k + 1) + 1).factorial : ℕ) : ℝ))
            * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) ≤
            ((gTerm m k).2 : ℝ) / (scaleG : ℝ) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hprev := ih (m - k) (by omega) (by omega)
        set p := gWit.getD (m - k) (0, 0)
        set base : ℕ := if k + 1 = m + 1 then 1 else 2 * (m + 1 - (k + 1)) - 1
        set num : ℤ := ((base ^ (2 * (m + 1) - 1) * 73 ^ (k + 1) : ℕ) : ℤ)
        set den : ℤ := (((2 * (m + 1) - 1) ^ (2 * (m + 1) - 1) *
          (2 * (k + 1) + 1).factorial : ℕ) : ℤ)
        have hnum_nonneg : (0 : ℝ) ≤ (num : ℝ) := by
          dsimp only [num]; positivity
        have hden_pos_int : (0 : ℤ) < den := by
          dsimp only [den]
          have h1 : 0 < (2 * (m + 1) - 1) ^ (2 * (m + 1) - 1) := pow_pos (by omega) _
          have h2 : 0 < (2 * (k + 1) + 1).factorial := Nat.factorial_pos _
          exact_mod_cast Nat.mul_pos h1 h2
        have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos_int
        have hbase_eq :
            |2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1| = (base : ℝ) := by
          dsimp only [base]
          split_ifs with hEq
          · have hkm' : k = m := by omega
            subst hkm'
            norm_num
          · have hsub1 : (2 * (m + 1 - (k + 1)) - 1 : ℕ) + (2 * (k + 1) + 1) = 2 * (m + 1) := by
              omega
            have hcast :
                2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1 =
                  ((2 * (m + 1 - (k + 1)) - 1 : ℕ) : ℝ) := by
              have hR : ((2 * (m + 1 - (k + 1)) - 1 : ℕ) : ℝ) +
                  (2 * ((k + 1 : ℕ) : ℝ) + 1) = 2 * ((m + 1 : ℕ) : ℝ) := by
                exact_mod_cast hsub1
              linarith
            rw [hcast, abs_of_nonneg (Nat.cast_nonneg _)]
        have hden_base : (2 * ((m + 1 : ℕ) : ℝ) - 1) = ((2 * (m + 1) - 1 : ℕ) : ℝ) := by
          have h1 : (2 * (m + 1) - 1 : ℕ) + 1 = 2 * (m + 1) := by omega
          have hR : ((2 * (m + 1) - 1 : ℕ) : ℝ) + 1 = 2 * ((m + 1 : ℕ) : ℝ) := by
            exact_mod_cast h1
          linarith
        have hmag :
            (|2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1| /
                (2 * ((m + 1 : ℕ) : ℝ) - 1)) ^ (2 * (m + 1) - 1) *
              ((73 : ℝ) ^ (k + 1) / (((2 * (k + 1) + 1).factorial : ℕ) : ℝ)) =
            (num : ℝ) / (den : ℝ) := by
          rw [hbase_eq, hden_base, div_pow]
          have hnumR : (num : ℝ) = (base : ℝ) ^ (2 * (m + 1) - 1) * (73 : ℝ) ^ (k + 1) := by
            dsimp only [num]; push_cast; rfl
          have hdenR : (den : ℝ) =
              ((2 * (m + 1) - 1 : ℕ) : ℝ) ^ (2 * (m + 1) - 1) *
                (((2 * (k + 1) + 1).factorial : ℕ) : ℝ) := by
            dsimp only [den]; push_cast; rfl
          rw [hnumR, hdenR]
          ring
        have hterm_eq :
            (|2 * ((m + 1 : ℕ) : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) - 1| /
                (2 * ((m + 1 : ℕ) : ℝ) - 1)) ^ (2 * (m + 1) - 1) *
              ((-1 : ℝ) ^ (k + 2) * (73 : ℝ) ^ (k + 1) / (((2 * (k + 1) + 1).factorial : ℕ) : ℝ))
              * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) =
            (-1 : ℝ) ^ (k + 2) * ((num : ℝ) / (den : ℝ)) *
              ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) := by
          rw [← hmag]
          ring
        rw [hterm_eq]
        by_cases hpar : (k + 1) % 2 = 1
        · have hgT : gTerm m k = (cdivLo (p.1 * num) den, cdivHi (p.2 * num) den) := by
            simp only [gTerm, hpar, ↓reduceIte, p, num, den, base]
          rw [hgT]
          have hsign : (-1 : ℝ) ^ (k + 2) = 1 := by
            have heven : Even (k + 2) := ⟨(k + 2) / 2, by omega⟩
            exact heven.neg_one_pow
          rw [hsign, one_mul]
          have hlo1 := cdivLo_cast_le (p.1 * num) hden_pos_int
          have hhi1 := div_le_cdivHi_cast (p.2 * num) hden_pos_int
          have hmul_lo : (p.1 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ)) ≤
              ((num : ℝ) / (den : ℝ)) * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) := by
            rw [mul_comm ((p.1 : ℝ) / (scaleG : ℝ))]
            exact mul_le_mul_of_nonneg_left hprev.1 (div_nonneg hnum_nonneg (le_of_lt hden_pos))
          have hmul_hi :
              ((num : ℝ) / (den : ℝ)) * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) ≤
                (p.2 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ)) := by
            rw [mul_comm ((p.2 : ℝ) / (scaleG : ℝ))]
            exact mul_le_mul_of_nonneg_left hprev.2 (div_nonneg hnum_nonneg (le_of_lt hden_pos))
          constructor
          · have h1 : ((cdivLo (p.1 * num) den : ℤ) : ℝ) / (scaleG : ℝ) ≤
                ((p.1 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) :=
              div_le_div_of_nonneg_right hlo1 (le_of_lt hG_pos)
            have h2 : ((p.1 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) =
                (p.1 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ)) := by
              push_cast; ring
            linarith
          · have h1 : ((p.2 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) ≤
                ((cdivHi (p.2 * num) den : ℤ) : ℝ) / (scaleG : ℝ) :=
              div_le_div_of_nonneg_right hhi1 (le_of_lt hG_pos)
            have h2 : ((p.2 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) =
                (p.2 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ)) := by
              push_cast; ring
            linarith
        · have hgT : gTerm m k = (cdivLo (-p.2 * num) den, cdivHi (-p.1 * num) den) := by
            simp only [gTerm, hpar, ↓reduceIte, p, num, den, base]
          rw [hgT]
          have hsign : (-1 : ℝ) ^ (k + 2) = -1 := by
            have hodd : Odd (k + 2) := ⟨(k + 1) / 2, by omega⟩
            exact hodd.neg_one_pow
          rw [hsign, neg_one_mul]
          have hlo1 := cdivLo_cast_le (-p.2 * num) hden_pos_int
          have hhi1 := div_le_cdivHi_cast (-p.1 * num) hden_pos_int
          have hmul_lo : (p.1 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ)) ≤
              ((num : ℝ) / (den : ℝ)) * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) := by
            rw [mul_comm ((p.1 : ℝ) / (scaleG : ℝ))]
            exact mul_le_mul_of_nonneg_left hprev.1 (div_nonneg hnum_nonneg (le_of_lt hden_pos))
          have hmul_hi :
              ((num : ℝ) / (den : ℝ)) * ((73 : ℝ) ^ (m - k) * expTildeNorm (m - k)) ≤
                (p.2 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ)) := by
            rw [mul_comm ((p.2 : ℝ) / (scaleG : ℝ))]
            exact mul_le_mul_of_nonneg_left hprev.2 (div_nonneg hnum_nonneg (le_of_lt hden_pos))
          constructor
          · have h1 : ((cdivLo (-p.2 * num) den : ℤ) : ℝ) / (scaleG : ℝ) ≤
                ((-p.2 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) :=
              div_le_div_of_nonneg_right hlo1 (le_of_lt hG_pos)
            have h2 : ((-p.2 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) =
                -((p.2 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ))) := by
              push_cast; ring
            linarith
          · have h1 : ((-p.1 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) ≤
                ((cdivHi (-p.1 * num) den : ℤ) : ℝ) / (scaleG : ℝ) :=
              div_le_div_of_nonneg_right hhi1 (le_of_lt hG_pos)
            have h2 : ((-p.1 * num : ℤ) : ℝ) / (den : ℝ) / (scaleG : ℝ) =
                -((p.1 : ℝ) / (scaleG : ℝ) * ((num : ℝ) / (den : ℝ))) := by
              push_cast; ring
            linarith
      have hstep_lo : ((gStep m).1 : ℝ) / (scaleG : ℝ) ≤
          (73 : ℝ) ^ (m + 1) * expTildeNorm (m + 1) := by
        dsimp only [gStep]
        rw [sumPairs_fst, hrec, Int.cast_sum, Finset.sum_div]
        exact Finset.sum_le_sum fun k hk ↦ (hterm k hk).1
      have hstep_hi : (73 : ℝ) ^ (m + 1) * expTildeNorm (m + 1) ≤
          ((gStep m).2 : ℝ) / (scaleG : ℝ) := by
        dsimp only [gStep]
        rw [sumPairs_snd, hrec, Int.cast_sum, Finset.sum_div]
        exact Finset.sum_le_sum fun k hk ↦ (hterm k hk).2
      have hlo_div : ((gWit.getD (m + 1) (0, 0)).1 : ℝ) / (scaleG : ℝ) ≤
          ((gStep m).1 : ℝ) / (scaleG : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlo_step) (le_of_lt hG_pos)
      have hhi_div : ((gStep m).2 : ℝ) / (scaleG : ℝ) ≤
          ((gWit.getD (m + 1) (0, 0)).2 : ℝ) / (scaleG : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hhi_step) (le_of_lt hG_pos)
      exact ⟨le_trans hlo_div hstep_lo, le_trans hstep_hi hhi_div⟩

private def rPowBounds : ℕ → ℤ × ℤ
  | 0 => (scaleE, scaleE)
  | m + 1 =>
    let p := rPowBounds m
    (cdivLo (p.1 * 729270) 730000, cdivHi (p.2 * 729271) 730000)

private lemma rPowBounds_nonneg (ℓ : ℕ) : 0 ≤ (rPowBounds ℓ).1 := by
  induction ℓ with
  | zero => norm_num [rPowBounds, scaleE]
  | succ m ih =>
    dsimp only [rPowBounds, cdivLo]
    exact Int.ediv_nonneg (mul_nonneg ih (by norm_num)) (by norm_num)

private lemma rPowBounds_sound (ℓ : ℕ) :
    ((rPowBounds ℓ).1 : ℝ) / (scaleE : ℝ) ≤ ((Real.pi * Real.exp 1) ^ 2 / 73) ^ ℓ ∧
      ((Real.pi * Real.exp 1) ^ 2 / 73) ^ ℓ ≤ ((rPowBounds ℓ).2 : ℝ) / (scaleE : ℝ) := by
  induction ℓ with
  | zero => simp [rPowBounds, scaleE]
  | succ m ih =>
    have hpe := pi_mul_exp_sq_bounds
    have hE_pos : (0 : ℝ) < (scaleE : ℝ) := by norm_num [scaleE]
    have hr_lo : (729270 : ℝ) / 730000 ≤ (Real.pi * Real.exp 1) ^ 2 / 73 := by linarith
    have hr_hi : (Real.pi * Real.exp 1) ^ 2 / 73 ≤ (729271 : ℝ) / 730000 := by linarith
    have hpow_nonneg : 0 ≤ ((Real.pi * Real.exp 1) ^ 2 / 73) ^ m := by positivity
    rw [pow_succ]
    dsimp only [rPowBounds]
    constructor
    · have h1 := div_le_div_of_nonneg_right
        (cdivLo_cast_le ((rPowBounds m).1 * 729270) (by norm_num : (0 : ℤ) < 730000))
        (le_of_lt hE_pos)
      have h2 : (((rPowBounds m).1 * 729270 : ℤ) : ℝ) / (730000 : ℝ) / (scaleE : ℝ) =
          ((rPowBounds m).1 : ℝ) / (scaleE : ℝ) * ((729270 : ℝ) / 730000) := by
        push_cast; ring
      have h3 : ((rPowBounds m).1 : ℝ) / (scaleE : ℝ) * ((729270 : ℝ) / 730000) ≤
          ((Real.pi * Real.exp 1) ^ 2 / 73) ^ m * ((Real.pi * Real.exp 1) ^ 2 / 73) :=
        mul_le_mul ih.1 hr_lo (by norm_num) hpow_nonneg
      linarith
    · have h1 := div_le_div_of_nonneg_right
        (div_le_cdivHi_cast ((rPowBounds m).2 * 729271) (by norm_num : (0 : ℤ) < 730000))
        (le_of_lt hE_pos)
      have h2 : (((rPowBounds m).2 * 729271 : ℤ) : ℝ) / (730000 : ℝ) / (scaleE : ℝ) =
          ((rPowBounds m).2 : ℝ) / (scaleE : ℝ) * ((729271 : ℝ) / 730000) := by
        push_cast; ring
      have h3 : ((Real.pi * Real.exp 1) ^ 2 / 73) ^ m * ((Real.pi * Real.exp 1) ^ 2 / 73) ≤
          ((rPowBounds m).2 : ℝ) / (scaleE : ℝ) * ((729271 : ℝ) / 730000) :=
        mul_le_mul ih.2 hr_hi (by positivity) (le_trans hpow_nonneg ih.2)
      linarith

private def sBounds (ℓ : ℕ) : ℤ × ℤ :=
  let g := gWit.getD ℓ (0, 0)
  let r := rPowBounds ℓ
  (cdivLo (g.1 * r.1) scaleSDiv, cdivHi (g.2 * r.2) scaleSDiv)

private def sTable34 : List (ℤ × ℤ) := (List.range 35).map sBounds

private lemma sTable34_getD {ℓ : ℕ} (hℓ : ℓ ≤ 34) :
    sTable34.getD ℓ (0, 0) = sBounds ℓ := by
  have hlt : ℓ < 35 := by omega
  simp [sTable34, List.getD_eq_getElem?_getD, hlt]

private lemma sBounds_sound {ℓ : ℕ} (hℓ : ℓ ≤ 34)
    (hg0 : 0 ≤ (gWit.getD ℓ (0, 0)).1) :
    ((sBounds ℓ).1 : ℝ) / (scaleP : ℝ) ≤ mooreS ℓ ∧
      mooreS ℓ ≤ ((sBounds ℓ).2 : ℝ) / (scaleP : ℝ) := by
  have hg := gWit_sound ℓ hℓ
  have hr := rPowBounds_sound ℓ
  have hG_pos : (0 : ℝ) < (scaleG : ℝ) := by norm_num [scaleG]
  have hE_pos : (0 : ℝ) < (scaleE : ℝ) := by norm_num [scaleE]
  have hP_pos : (0 : ℝ) < (scaleP : ℝ) := by norm_num [scaleP]
  have hSD_pos_int : (0 : ℤ) < scaleSDiv := by norm_num [scaleSDiv]
  have hscale_eq : (scaleSDiv : ℝ) * (scaleP : ℝ) = (scaleG : ℝ) * (scaleE : ℝ) := by
    norm_num [scaleSDiv, scaleP, scaleG, scaleE]
  have hS_eq : mooreS ℓ = ((73 : ℝ) ^ ℓ * expTildeNorm ℓ) *
      ((Real.pi * Real.exp 1) ^ 2 / 73) ^ ℓ := by
    rw [mooreS_def, div_pow, pow_mul]
    have h73 : (73 : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [h73]
  have hg_nonneg : (0 : ℝ) ≤ ((gWit.getD ℓ (0, 0)).1 : ℝ) / (scaleG : ℝ) :=
    div_nonneg (by exact_mod_cast hg0) (le_of_lt hG_pos)
  have hr_nonneg : (0 : ℝ) ≤ ((rPowBounds ℓ).1 : ℝ) / (scaleE : ℝ) :=
    div_nonneg (by exact_mod_cast rPowBounds_nonneg ℓ) (le_of_lt hE_pos)
  have hr_pow_nonneg : 0 ≤ ((Real.pi * Real.exp 1) ^ 2 / 73) ^ ℓ := by positivity
  rw [hS_eq]
  dsimp only [sBounds]
  constructor
  · have h1 := div_le_div_of_nonneg_right
      (cdivLo_cast_le ((gWit.getD ℓ (0, 0)).1 * (rPowBounds ℓ).1) hSD_pos_int)
      (le_of_lt hP_pos)
    have h2 :
        (((gWit.getD ℓ (0, 0)).1 * (rPowBounds ℓ).1 : ℤ) : ℝ) / (scaleSDiv : ℝ) /
            (scaleP : ℝ) =
          (((gWit.getD ℓ (0, 0)).1 : ℝ) / (scaleG : ℝ)) *
            (((rPowBounds ℓ).1 : ℝ) / (scaleE : ℝ)) := by
      rw [div_div, hscale_eq, Int.cast_mul]
      ring
    have h3 := mul_le_mul hg.1 hr.1 hr_nonneg (le_trans hg_nonneg hg.1)
    linarith
  · have h1 := div_le_div_of_nonneg_right
      (div_le_cdivHi_cast ((gWit.getD ℓ (0, 0)).2 * (rPowBounds ℓ).2) hSD_pos_int)
      (le_of_lt hP_pos)
    have h2 :
        (((gWit.getD ℓ (0, 0)).2 * (rPowBounds ℓ).2 : ℤ) : ℝ) / (scaleSDiv : ℝ) /
            (scaleP : ℝ) =
          (((gWit.getD ℓ (0, 0)).2 : ℝ) / (scaleG : ℝ)) *
            (((rPowBounds ℓ).2 : ℝ) / (scaleE : ℝ)) := by
      rw [div_div, hscale_eq, Int.cast_mul]
      ring
    have h3 := mul_le_mul hg.2 hr.2 hr_pow_nonneg (le_trans hg_nonneg (le_trans hg.1 hg.2))
    linarith

private def piCoeffBounds : ℕ → ℤ × ℤ
  | 0 => (scaleP, scaleP)
  | i + 1 =>
    let p := piCoeffBounds i
    let den : ℤ := 100000 * ((2 * (i + 1) : ℕ) : ℤ) * ((2 * (i + 1) + 1 : ℕ) : ℤ)
    (cdivLo (p.1 * 986960) den, cdivHi (p.2 * 986961) den)

private lemma piCoeffBounds_nonneg (i : ℕ) : 0 ≤ (piCoeffBounds i).1 := by
  induction i with
  | zero => norm_num [piCoeffBounds, scaleP]
  | succ k ih =>
    dsimp only [piCoeffBounds, cdivLo]
    have hden : (0 : ℤ) ≤ 100000 * ((2 * (k + 1) : ℕ) : ℤ) * ((2 * (k + 1) + 1 : ℕ) : ℤ) := by
      positivity
    exact Int.ediv_nonneg (mul_nonneg ih (by norm_num)) hden

private lemma piCoeffBounds_sound (i : ℕ) :
    ((piCoeffBounds i).1 : ℝ) / (scaleP : ℝ) ≤ Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ) ∧
      Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ) ≤
        ((piCoeffBounds i).2 : ℝ) / (scaleP : ℝ) := by
  induction i with
  | zero => simp [piCoeffBounds, scaleP]
  | succ k ih =>
    have hP_pos : (0 : ℝ) < (scaleP : ℝ) := by norm_num [scaleP]
    have hpi2 := pi_sq_bounds
    set den : ℤ := 100000 * ((2 * (k + 1) : ℕ) : ℤ) * ((2 * (k + 1) + 1 : ℕ) : ℤ)
    have hden_pos_int : (0 : ℤ) < den := by
      dsimp only [den]; positivity
    have hstep_eq :
        Real.pi ^ (2 * (k + 1)) / (((2 * (k + 1) + 1).factorial : ℕ) : ℝ) =
          (Real.pi ^ (2 * k) / (((2 * k + 1).factorial : ℕ) : ℝ)) *
            (Real.pi ^ 2 / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ))) := by
      have hfac : (2 * (k + 1) + 1).factorial =
          (2 * (k + 1) + 1) * (2 * (k + 1)) * (2 * k + 1).factorial := by
        have h1 : 2 * (k + 1) + 1 = (2 * (k + 1)) + 1 := rfl
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
        ring
      have hpow : Real.pi ^ (2 * (k + 1)) = Real.pi ^ (2 * k) * Real.pi ^ 2 := by
        rw [← pow_add]; congr 1
      rw [hpow, hfac]
      push_cast
      field_simp
    have hfac_den_pos : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
      positivity
    have hdenR : (den : ℝ) =
        100000 * (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
      dsimp only [den]; push_cast; ring
    have hfactor_lo :
        (986960 : ℝ) / (den : ℝ) ≤
          Real.pi ^ 2 / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ)) := by
      rw [hdenR, ← div_div]
      exact div_le_div_of_nonneg_right hpi2.1 (le_of_lt hfac_den_pos)
    have hfactor_hi :
        Real.pi ^ 2 / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ)) ≤
          (986961 : ℝ) / (den : ℝ) := by
      calc
        Real.pi ^ 2 / (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ))
          ≤ (986961 : ℝ) / 100000 /
              (((2 * (k + 1) : ℕ) : ℝ) * ((2 * (k + 1) + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hpi2.2 (le_of_lt hfac_den_pos)
        _ = (986961 : ℝ) / (den : ℝ) := by rw [div_div, hdenR]
    have hcur_nonneg : 0 ≤ Real.pi ^ (2 * k) / (((2 * k + 1).factorial : ℕ) : ℝ) := by positivity
    rw [hstep_eq]
    dsimp only [piCoeffBounds]
    constructor
    · have h1 := div_le_div_of_nonneg_right
        (cdivLo_cast_le ((piCoeffBounds k).1 * 986960) hden_pos_int) (le_of_lt hP_pos)
      have h2 : (((piCoeffBounds k).1 * 986960 : ℤ) : ℝ) / (den : ℝ) / (scaleP : ℝ) =
          ((piCoeffBounds k).1 : ℝ) / (scaleP : ℝ) * ((986960 : ℝ) / (den : ℝ)) := by
        push_cast; ring
      have h3 := mul_le_mul ih.1 hfactor_lo (by positivity) hcur_nonneg
      linarith
    · have h1 := div_le_div_of_nonneg_right
        (div_le_cdivHi_cast ((piCoeffBounds k).2 * 986961) hden_pos_int) (le_of_lt hP_pos)
      have h2 : (((piCoeffBounds k).2 * 986961 : ℤ) : ℝ) / (den : ℝ) / (scaleP : ℝ) =
          ((piCoeffBounds k).2 : ℝ) / (scaleP : ℝ) * ((986961 : ℝ) / (den : ℝ)) := by
        push_cast; ring
      have h3 := mul_le_mul ih.2 hfactor_hi (by positivity) (le_trans hcur_nonneg ih.2)
      linarith

private def rhoTerm (sT : List (ℤ × ℤ)) (ℓ i : ℕ) : ℤ × ℤ :=
  let pc := piCoeffBounds i
  let sc := sT.getD (ℓ - i) (0, 0)
  if i % 2 = 0 then
    (cdivLo (pc.1 * sc.1) scaleP, cdivHi (pc.2 * sc.2) scaleP)
  else
    (cdivLo (-pc.2 * sc.2) scaleP, cdivHi (-pc.1 * sc.1) scaleP)

private def rhoBounds (ℓ : ℕ) : ℤ × ℤ :=
  sumPairs (rhoTerm sTable34 ℓ) (ℓ + 1)

private def rhoTable34 : List (ℤ × ℤ) := (List.range 35).map rhoBounds

private lemma rhoTable34_getD {ℓ : ℕ} (hℓ : ℓ ≤ 34) :
    rhoTable34.getD ℓ (0, 0) = rhoBounds ℓ := by
  have hlt : ℓ < 35 := by omega
  simp [rhoTable34, List.getD_eq_getElem?_getD, hlt]

private lemma rhoBounds_sound {ℓ : ℕ} (hℓ : ℓ ≤ 34)
    (hg0 : ∀ j ≤ 34, 0 ≤ (gWit.getD j (0, 0)).1) :
    ((rhoBounds ℓ).1 : ℝ) / (scaleP : ℝ) ≤ mooreRho ℓ ∧
      mooreRho ℓ ≤ ((rhoBounds ℓ).2 : ℝ) / (scaleP : ℝ) := by
  have hP_pos_int : (0 : ℤ) < scaleP := by norm_num [scaleP]
  have hP_pos : (0 : ℝ) < (scaleP : ℝ) := by exact_mod_cast hP_pos_int
  have hterm : ∀ i ∈ Finset.range (ℓ + 1),
      ((rhoTerm sTable34 ℓ i).1 : ℝ) / (scaleP : ℝ) ≤
        ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) ∧
      ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) ≤
        ((rhoTerm sTable34 ℓ i).2 : ℝ) / (scaleP : ℝ) := by
    intro i hi
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub_le : ℓ - i ≤ 34 := by omega
    have hpc := piCoeffBounds_sound i
    have hsc := sBounds_sound hsub_le (hg0 (ℓ - i) hsub_le)
    have hsc_nonneg : 0 ≤ (sBounds (ℓ - i)).1 := by
      dsimp only [sBounds, cdivLo]
      exact Int.ediv_nonneg
        (mul_nonneg (hg0 (ℓ - i) hsub_le) (rPowBounds_nonneg (ℓ - i))) (by norm_num [scaleSDiv])
    have hscR_nonneg : (0 : ℝ) ≤ ((sBounds (ℓ - i)).1 : ℝ) / (scaleP : ℝ) :=
      div_nonneg (by exact_mod_cast hsc_nonneg) (le_of_lt hP_pos)
    have hpc_val_nonneg : 0 ≤ Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ) := by positivity
    have hsc_val_nonneg : 0 ≤ mooreS (ℓ - i) := le_trans hscR_nonneg hsc.1
    have hprod_lo :
        (((piCoeffBounds i).1 : ℝ) / (scaleP : ℝ)) *
            (((sBounds (ℓ - i)).1 : ℝ) / (scaleP : ℝ)) ≤
          (Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) :=
      mul_le_mul hpc.1 hsc.1 hscR_nonneg hpc_val_nonneg
    have hprod_hi :
        (Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) ≤
          (((piCoeffBounds i).2 : ℝ) / (scaleP : ℝ)) *
            (((sBounds (ℓ - i)).2 : ℝ) / (scaleP : ℝ)) :=
      mul_le_mul hpc.2 hsc.2 hsc_val_nonneg (le_trans hpc_val_nonneg hpc.2)
    dsimp only [rhoTerm]
    rw [sTable34_getD hsub_le]
    have hrewrite :
        ((-1 : ℝ) ^ i * Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i) =
          (-1 : ℝ) ^ i * ((Real.pi ^ (2 * i) / ((2 * i + 1).factorial : ℝ)) * mooreS (ℓ - i)) := by
      ring
    rw [hrewrite]
    split_ifs with hpar
    · have hsign : (-1 : ℝ) ^ i = 1 := (Nat.even_iff.mpr hpar).neg_one_pow
      rw [hsign, one_mul]
      constructor
      · have h1 := div_le_div_of_nonneg_right
          (cdivLo_cast_le ((piCoeffBounds i).1 * (sBounds (ℓ - i)).1) hP_pos_int)
          (le_of_lt hP_pos)
        have h2 : (((piCoeffBounds i).1 * (sBounds (ℓ - i)).1 : ℤ) : ℝ) / (scaleP : ℝ) /
            (scaleP : ℝ) = (((piCoeffBounds i).1 : ℝ) / (scaleP : ℝ)) *
              (((sBounds (ℓ - i)).1 : ℝ) / (scaleP : ℝ)) := by
          push_cast; ring
        linarith
      · have h1 := div_le_div_of_nonneg_right
          (div_le_cdivHi_cast ((piCoeffBounds i).2 * (sBounds (ℓ - i)).2) hP_pos_int)
          (le_of_lt hP_pos)
        have h2 : (((piCoeffBounds i).2 * (sBounds (ℓ - i)).2 : ℤ) : ℝ) / (scaleP : ℝ) /
            (scaleP : ℝ) = (((piCoeffBounds i).2 : ℝ) / (scaleP : ℝ)) *
              (((sBounds (ℓ - i)).2 : ℝ) / (scaleP : ℝ)) := by
          push_cast; ring
        linarith
    · have hsign : (-1 : ℝ) ^ i = -1 :=
        (Nat.odd_iff.mpr (by omega)).neg_one_pow
      rw [hsign, neg_one_mul]
      constructor
      · have h1 := div_le_div_of_nonneg_right
          (cdivLo_cast_le (-(piCoeffBounds i).2 * (sBounds (ℓ - i)).2) hP_pos_int)
          (le_of_lt hP_pos)
        have h2 : ((-(piCoeffBounds i).2 * (sBounds (ℓ - i)).2 : ℤ) : ℝ) / (scaleP : ℝ) /
            (scaleP : ℝ) = -((((piCoeffBounds i).2 : ℝ) / (scaleP : ℝ)) *
              (((sBounds (ℓ - i)).2 : ℝ) / (scaleP : ℝ))) := by
          push_cast; ring
        linarith
      · have h1 := div_le_div_of_nonneg_right
          (div_le_cdivHi_cast (-(piCoeffBounds i).1 * (sBounds (ℓ - i)).1) hP_pos_int)
          (le_of_lt hP_pos)
        have h2 : ((-(piCoeffBounds i).1 * (sBounds (ℓ - i)).1 : ℤ) : ℝ) / (scaleP : ℝ) /
            (scaleP : ℝ) = -((((piCoeffBounds i).1 : ℝ) / (scaleP : ℝ)) *
              (((sBounds (ℓ - i)).1 : ℝ) / (scaleP : ℝ))) := by
          push_cast; ring
        linarith
  dsimp only [rhoBounds]
  rw [mooreRho_def, sumPairs_fst, sumPairs_snd, Int.cast_sum, Int.cast_sum,
    Finset.sum_div, Finset.sum_div]
  exact ⟨Finset.sum_le_sum fun i hi ↦ (hterm i hi).1,
    Finset.sum_le_sum fun i hi ↦ (hterm i hi).2⟩

/-! ### 3. Decidable Certificate for $0 \le \ell \le 34$ -/

private def baseCert : Bool :=
  let gT := gWit
  let sT := sTable34
  let rT := rhoTable34
  let cGPos := (List.range 35).all fun ℓ ↦ ble 0 (gT.getD ℓ (0, 0)).1
  let cSPos := (List.range 35).all fun ℓ ↦ blt 0 (sT.getD ℓ (0, 0)).1
  let cS1 := ble (sT.getD 1 (0, 0)).2 (13 * scaleP)
  let cS2 := ble (sT.getD 2 (0, 0)).2 (4 * scaleP)
  let cSLow := (List.range 35).all fun ℓ ↦
    if 1 ≤ ℓ then ble (34 * (scaleP / 10)) (sT.getD ℓ (0, 0)).1 else true
  let cSMono := (List.range 35).all fun ℓ ↦
    if 4 ≤ ℓ then ble (sT.getD (ℓ - 1) (0, 0)).2 (sT.getD ℓ (0, 0)).1 else true
  let cSRatio := (List.range 35).all fun ℓ ↦
    if 30 ≤ ℓ then ble (100 * (sT.getD ℓ (0, 0)).2) (103 * (sT.getD (ℓ - 1) (0, 0)).1) else true
  let cS34 := ble (84 * (scaleP / 10)) (sT.getD 34 (0, 0)).1
  let cRho14 := (List.range 5).all fun ℓ ↦
    if 1 ≤ ℓ then
      ble (-(16 * scaleP)) (rT.getD ℓ (0, 0)).1 && ble (rT.getD ℓ (0, 0)).2 (16 * scaleP)
    else true
  let cRho5 := blt 0 (rT.getD 5 (0, 0)).1 && ble (rT.getD 5 (0, 0)).2 (5 * (scaleP / 10))
  let cRho6 := (List.range 35).all fun ℓ ↦
    if 6 ≤ ℓ then
      blt 0 (rT.getD ℓ (0, 0)).1 && ble (rT.getD ℓ (0, 0)).2 (12 * (scaleP / 100))
    else true
  cGPos && cSPos && cS1 && cS2 && cSLow && cSMono && cSRatio && cS34 && cRho14 && cRho5 && cRho6

private lemma baseCert_eq_true : baseCert = true := by
  decide

/-- Certified finite-index base cases for $S_\ell$ and $\rho_\ell$ ($0 \le \ell \le 34$),
established by pure integer interval arithmetic checked in the kernel. -/
theorem mooreS_mooreRho_base_cases :
    (∀ ℓ ≤ 34, 0 < mooreS ℓ) ∧
    mooreS 1 ≤ 13 ∧
    mooreS 2 ≤ 4 ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ 34 → (34 : ℝ) / 10 ≤ mooreS ℓ) ∧
    (∀ ℓ, 4 ≤ ℓ → ℓ ≤ 34 → mooreS (ℓ - 1) ≤ mooreS ℓ) ∧
    (∀ ℓ, 30 ≤ ℓ → ℓ ≤ 34 → mooreS ℓ ≤ (103 : ℝ) / 100 * mooreS (ℓ - 1)) ∧
    (84 : ℝ) / 10 ≤ mooreS 34 ∧
    (∀ ℓ, 1 ≤ ℓ → ℓ ≤ 4 → |mooreRho ℓ| ≤ 16) ∧
    (0 < mooreRho 5 ∧ mooreRho 5 ≤ (5 : ℝ) / 10) ∧
    (∀ ℓ, 6 ≤ ℓ → ℓ ≤ 34 → 0 < mooreRho ℓ ∧ mooreRho ℓ ≤ (12 : ℝ) / 100) := by
  have hcert := baseCert_eq_true
  simp only [baseCert, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hGPos, hSPos⟩, hS1⟩, hS2⟩, hSLow⟩, hSMono⟩, hSRatio⟩,
    hS34⟩, hRho14⟩, hRho5⟩, hRho6⟩
  have hP_pos : (0 : ℝ) < (scaleP : ℝ) := by norm_num [scaleP]
  have hg0 : ∀ j ≤ 34, 0 ≤ (gWit.getD j (0, 0)).1 := fun j hj ↦
    ble_eq_true.mp (range_all_mem hGPos (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ
    have hlt : 0 < (sBounds ℓ).1 := by
      have h := range_all_mem hSPos (by omega : ℓ < 35)
      rw [sTable34_getD hℓ] at h
      exact blt_eq_true.mp h
    have hltR : (0 : ℝ) < ((sBounds ℓ).1 : ℝ) / (scaleP : ℝ) :=
      div_pos (by exact_mod_cast hlt) hP_pos
    exact lt_of_lt_of_le hltR (sBounds_sound hℓ (hg0 ℓ hℓ)).1
  · have hle : (sBounds 1).2 ≤ 13 * scaleP := by
      rw [sTable34_getD (by norm_num)] at hS1
      exact ble_eq_true.mp hS1
    have hleR : ((sBounds 1).2 : ℝ) / (scaleP : ℝ) ≤ 13 := by
      rw [div_le_iff₀ hP_pos]
      exact_mod_cast hle
    exact le_trans (sBounds_sound (by norm_num) (hg0 1 (by norm_num))).2 hleR
  · have hle : (sBounds 2).2 ≤ 4 * scaleP := by
      rw [sTable34_getD (by norm_num)] at hS2
      exact ble_eq_true.mp hS2
    have hleR : ((sBounds 2).2 : ℝ) / (scaleP : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hP_pos]
      exact_mod_cast hle
    exact le_trans (sBounds_sound (by norm_num) (hg0 2 (by norm_num))).2 hleR
  · intro ℓ hℓ1 hℓ34
    have h := range_all_mem hSLow (by omega : ℓ < 35)
    simp only [hℓ1, ↓reduceIte, sTable34_getD hℓ34] at h
    have hle : 34 * (scaleP / 10) ≤ (sBounds ℓ).1 := ble_eq_true.mp h
    have hleR : (34 : ℝ) / 10 ≤ ((sBounds ℓ).1 : ℝ) / (scaleP : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have hR : ((34 * (scaleP / 10) : ℤ) : ℝ) ≤ ((sBounds ℓ).1 : ℝ) := by exact_mod_cast hle
      have hsc : (34 : ℝ) / 10 * (scaleP : ℝ) = ((34 * (scaleP / 10) : ℤ) : ℝ) := by
        norm_num [scaleP]
      linarith
    exact le_trans hleR (sBounds_sound hℓ34 (hg0 ℓ hℓ34)).1
  · intro ℓ hℓ4 hℓ34
    have h := range_all_mem hSMono (by omega : ℓ < 35)
    simp only [hℓ4, ↓reduceIte, sTable34_getD (by omega : ℓ - 1 ≤ 34), sTable34_getD hℓ34] at h
    have hle : (sBounds (ℓ - 1)).2 ≤ (sBounds ℓ).1 := ble_eq_true.mp h
    have hleR : ((sBounds (ℓ - 1)).2 : ℝ) / (scaleP : ℝ) ≤ ((sBounds ℓ).1 : ℝ) / (scaleP : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt hP_pos)
    exact le_trans (sBounds_sound (by omega) (hg0 (ℓ - 1) (by omega))).2
      (le_trans hleR (sBounds_sound hℓ34 (hg0 ℓ hℓ34)).1)
  · intro ℓ hℓ30 hℓ34
    have h := range_all_mem hSRatio (by omega : ℓ < 35)
    simp only [hℓ30, ↓reduceIte, sTable34_getD hℓ34, sTable34_getD (by omega : ℓ - 1 ≤ 34)] at h
    have hle : 100 * (sBounds ℓ).2 ≤ 103 * (sBounds (ℓ - 1)).1 := ble_eq_true.mp h
    have hleR : ((sBounds ℓ).2 : ℝ) / (scaleP : ℝ) ≤
        (103 : ℝ) / 100 * (((sBounds (ℓ - 1)).1 : ℝ) / (scaleP : ℝ)) := by
      have hR : (100 : ℝ) * ((sBounds ℓ).2 : ℝ) ≤ (103 : ℝ) * ((sBounds (ℓ - 1)).1 : ℝ) := by
        exact_mod_cast hle
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hP_pos]
      linarith
    have h1 := (sBounds_sound hℓ34 (hg0 ℓ hℓ34)).2
    have h2 := (sBounds_sound (by omega) (hg0 (ℓ - 1) (by omega))).1
    linarith
  · rw [sTable34_getD (by norm_num)] at hS34
    have hle : 84 * (scaleP / 10) ≤ (sBounds 34).1 := ble_eq_true.mp hS34
    have hleR : (84 : ℝ) / 10 ≤ ((sBounds 34).1 : ℝ) / (scaleP : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have hR : ((84 * (scaleP / 10) : ℤ) : ℝ) ≤ ((sBounds 34).1 : ℝ) := by exact_mod_cast hle
      have hsc : (84 : ℝ) / 10 * (scaleP : ℝ) = ((84 * (scaleP / 10) : ℤ) : ℝ) := by
        norm_num [scaleP]
      linarith
    exact le_trans hleR (sBounds_sound (by norm_num) (hg0 34 (by norm_num))).1
  · intro ℓ hℓ1 hℓ4
    have h := range_all_mem hRho14 (by omega : ℓ < 5)
    simp only [hℓ1, ↓reduceIte, rhoTable34_getD (by omega : ℓ ≤ 34), Bool.and_eq_true] at h
    have hlo : -(16 * scaleP) ≤ (rhoBounds ℓ).1 := ble_eq_true.mp h.1
    have hhi : (rhoBounds ℓ).2 ≤ 16 * scaleP := ble_eq_true.mp h.2
    have hrho := rhoBounds_sound (by omega : ℓ ≤ 34) hg0
    have hloR : -(16 : ℝ) ≤ ((rhoBounds ℓ).1 : ℝ) / (scaleP : ℝ) := by
      rw [le_div_iff₀ hP_pos]
      have hR : ((-(16 * scaleP) : ℤ) : ℝ) ≤ ((rhoBounds ℓ).1 : ℝ) := by exact_mod_cast hlo
      push_cast at hR
      linarith
    have hhiR : ((rhoBounds ℓ).2 : ℝ) / (scaleP : ℝ) ≤ 16 := by
      rw [div_le_iff₀ hP_pos]
      exact_mod_cast hhi
    exact abs_le.mpr ⟨le_trans hloR hrho.1, le_trans hrho.2 hhiR⟩
  · rw [rhoTable34_getD (by norm_num)] at hRho5
    have hlo : 0 < (rhoBounds 5).1 := blt_eq_true.mp hRho5.1
    have hhi : (rhoBounds 5).2 ≤ 5 * (scaleP / 10) := ble_eq_true.mp hRho5.2
    have hrho := rhoBounds_sound (by norm_num : 5 ≤ 34) hg0
    refine ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hlo) hP_pos) hrho.1, ?_⟩
    have hhiR : ((rhoBounds 5).2 : ℝ) / (scaleP : ℝ) ≤ (5 : ℝ) / 10 := by
      rw [div_le_iff₀ hP_pos]
      have hR : ((rhoBounds 5).2 : ℝ) ≤ ((5 * (scaleP / 10) : ℤ) : ℝ) := by exact_mod_cast hhi
      have hsc : (5 : ℝ) / 10 * (scaleP : ℝ) = ((5 * (scaleP / 10) : ℤ) : ℝ) := by
        norm_num [scaleP]
      linarith
    exact le_trans hrho.2 hhiR
  · intro ℓ hℓ6 hℓ34
    have h := range_all_mem hRho6 (by omega : ℓ < 35)
    simp only [hℓ6, ↓reduceIte, rhoTable34_getD hℓ34, Bool.and_eq_true] at h
    have hlo : 0 < (rhoBounds ℓ).1 := blt_eq_true.mp h.1
    have hhi : (rhoBounds ℓ).2 ≤ 12 * (scaleP / 100) := ble_eq_true.mp h.2
    have hrho := rhoBounds_sound hℓ34 hg0
    refine ⟨lt_of_lt_of_le (div_pos (by exact_mod_cast hlo) hP_pos) hrho.1, ?_⟩
    have hhiR : ((rhoBounds ℓ).2 : ℝ) / (scaleP : ℝ) ≤ (12 : ℝ) / 100 := by
      rw [div_le_iff₀ hP_pos]
      have hR : ((rhoBounds ℓ).2 : ℝ) ≤ ((12 * (scaleP / 100) : ℤ) : ℝ) := by exact_mod_cast hhi
      have hsc : (12 : ℝ) / 100 * (scaleP : ℝ) = ((12 * (scaleP / 100) : ℤ) : ℝ) := by
        norm_num [scaleP]
      linarith
    exact le_trans hrho.2 hhiR

end Papers.arxiv_2408_16483
