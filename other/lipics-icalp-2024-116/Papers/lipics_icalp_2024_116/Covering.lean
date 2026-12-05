module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Podolskii and Dmitrii Sluch,
   "One-Way Communication Complexity of Partial XOR Functions", lipics-icalp-2024-116, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2024.116. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2024_116.Defs
public import Papers.lipics_icalp_2024_116.Harper
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.InformationTheory.Coding.CoveringRate

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.InformationTheory.Coding.EntropyTail
import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Covering Codes and Hamming Ball Volume Estimates (Section 2.4)

This file formalizes Section 2.4 of Podolskii & Sluch (ICALP 2024):
- **Theorem 6** (`theorem6_covering_lower`, `theorem6_covering_upper`): general lower and
  upper bounds on covering codes: `log₂ K ≥ n - log₂ V(n, R)` for every `(n, K, R)` covering
  code, and existence of an `(n, K, R)` covering code with `log₂ K ≤ n - log₂ V(n, R) + log₂ n`.
- **Theorem 7** (`theorem7_hamming_partition`, `theorem7_hamming_covering`): for `n = 2^m - 1`,
  the binary Hamming code partitions `{0, 1}^n` into disjoint balls of radius `1` and yields an
  `(n, 2^n / (n + 1), 1)` covering code.
- **Lemma 9** (`lemma9_directSum_covering`): direct sum of `(n₁, K₁, R₁)` and `(n₂, K₂, R₂)`
  covering codes is an `(n₁ + n₂, K₁ K₂, R₁ + R₂)` covering code.
- **Lemma 10** (`lemma10_hammingBallVol_bounds`): `(n / k)^k ≤ V(n, k) ≤ (e n / k)^k`.
- **Lemma 13** (`lemma13_binEntropy_perturbation`): `H(c + αₙ) = H(c) + O(αₙ)` as `αₙ → 0`.
- **Lemma 11** (`lemma11_choose_bigO`, `lemma11_hammingBallVol_bigO`): Stirling-sharpened
  asymptotics for `C(n, ⌊c n⌋)` (`0 < c < 1`) and `V(n, ⌊c n⌋)` (`0 < c < 1/2`).
- **Lemma 12** (`lemma12_hammingBallVol_lower`, `lemma12_hammingBallVol_upper`):
  `V(n, n/2 - Θ(√(n log n))) = 2^n / poly(n)`.
-/

@[expose] public section

namespace Papers.lipics_icalp_2024_116

open scoped BigOperators
open Filter Asymptotics Cslib

/-! ### Bridge to `PaperLib` Hamming Ball Volume and Binary Entropy -/

/-- Binary entropy function `H(p) = -p log₂ p - (1 - p) log₂ (1 - p)` via `TauCeti`. -/
noncomputable abbrev binEntropy (p : ℝ) : ℝ := Real.qaryEntropyBase 2 p

theorem binEntropy_eq_qary (p : ℝ) : binEntropy p = Real.qaryEntropyBase 2 p := rfl

theorem binEntropy_eq_logb (p : ℝ) :
    binEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [binEntropy, Real.qaryEntropyBase_eq_logb]
  norm_num

theorem hammingBallVol_eq_paperLib (n r : ℕ) :
    hammingBallVol n r = TauCeti.hammingBallVolume 2 n r := by
  rw [TauCeti.hammingBallVolume_def, hammingBallVol_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem hammingBallVol_le_two_pow (n r : ℕ) : hammingBallVol n r ≤ 2 ^ n := by
  rw [hammingBallVol_eq_paperLib]
  exact TauCeti.hammingBallVolume_le_pow (by omega) n r

theorem hammingBallVol_self (n : ℕ) : hammingBallVol n n = 2 ^ n := by
  rw [hammingBallVol_eq_paperLib]
  exact TauCeti.hammingBallVolume_self (by omega) n

private lemma weight_add_eq_hammingDist {n : ℕ} (x c : BitString n) :
    BitString.weight (x + c) = hammingDist x c := by
  simp only [BitString.weight, hammingDist]
  congr 1

private lemma bitString_add_self' {n : ℕ} (c : BitString n) : c + c = 0 := by
  funext i
  change xor (c i) (c i) = false
  cases c i <;> rfl

theorem card_hammingBall_bitString {n : ℕ} (c : BitString n) (r : ℕ) :
    (Finset.univ.filter fun x : BitString n => hammingDist x c ≤ r).card =
      hammingBallVol n r := by
  have hbij :
      (Finset.univ.filter fun x : BitString n => hammingDist x c ≤ r).card =
      (Finset.univ.filter fun y : BitString n => BitString.weight y ≤ r).card := by
    refine Finset.card_bij (fun x _ => x + c) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rwa [weight_add_eq_hammingDist]
    · intro x₁ _ x₂ _ h
      have h' := congrArg (· + c) h
      simpa [add_assoc, bitString_add_self'] using h'
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨y + c, ?_, by simp [add_assoc, bitString_add_self']⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [← weight_add_eq_hammingDist, add_assoc, bitString_add_self', add_zero]
  rw [hbij, card_filter_weight_le]

theorem hammingBallVol_le_two_pow_pred {n r : ℕ} (hr : 2 * r < n) :
    2 * hammingBallVol n r ≤ 2 ^ n := by
  have hdisj : Disjoint (Finset.range (r + 1))
      ((Finset.range (r + 1)).image (fun j => n - j)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_range] at hx₁
    rw [Finset.mem_image] at hx₂
    rcases hx₂ with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    omega
  have himg_sum :
      ∑ j ∈ (Finset.range (r + 1)).image (fun j => n - j), n.choose j =
        hammingBallVol n r := by
    rw [Finset.sum_image]
    · rw [hammingBallVol_eq_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      exact Nat.choose_symm (by omega)
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
  have hsub : Finset.range (r + 1) ∪ (Finset.range (r + 1)).image (fun j => n - j) ⊆
      Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_range]
    rcases hx with hx | hx
    · rw [Finset.mem_range] at hx; omega
    · rw [Finset.mem_image] at hx; rcases hx with ⟨j, _, rfl⟩; omega
  calc
    2 * hammingBallVol n r = hammingBallVol n r + hammingBallVol n r := by ring
    _ = (∑ j ∈ Finset.range (r + 1), n.choose j) +
          ∑ j ∈ (Finset.range (r + 1)).image (fun j => n - j), n.choose j := by
        rw [himg_sum]; rfl
    _ = ∑ j ∈ Finset.range (r + 1) ∪ (Finset.range (r + 1)).image (fun j => n - j),
          n.choose j := (Finset.sum_union hdisj).symm
    _ ≤ ∑ j ∈ Finset.range (n + 1), n.choose j :=
        Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ n := Nat.sum_range_choose n

private lemma log_two_lt_three_fourths : Real.log 2 < (3 : ℝ) / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (3 : ℝ) / 4) (by norm_num) 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

/-! ### Theorem 6: General Bounds on Covering Codes -/

/-- **Theorem 6 (Lower bound, combinatorial form)**: for any `(n, K, R)` covering code,
`2^n ≤ K * V(n, R)`. -/
theorem two_pow_le_card_mul_hammingBallVol {n K R : ℕ} {C : Finset (BitString n)}
    (hC : IsCoveringCode n K R C) :
    2 ^ n ≤ K * hammingBallVol n R := by
  have hsub : (Finset.univ : Finset (BitString n)) ⊆
      C.biUnion fun c => Finset.univ.filter fun x : BitString n => hammingDist x c ≤ R := by
    intro x _
    rcases hC.2 x with ⟨c, hcC, hdist⟩
    exact Finset.mem_biUnion.mpr ⟨c, hcC, by simp [hdist]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_pi_const, Fintype.card_bool] at hcard
  calc
    2 ^ n ≤ (C.biUnion fun c => Finset.univ.filter fun x : BitString n =>
        hammingDist x c ≤ R).card := hcard
    _ ≤ ∑ c ∈ C, (Finset.univ.filter fun x : BitString n => hammingDist x c ≤ R).card :=
        Finset.card_biUnion_le
    _ = ∑ _c ∈ C, hammingBallVol n R :=
        Finset.sum_congr rfl fun c _ => card_hammingBall_bitString c R
    _ = C.card * hammingBallVol n R := by simp
    _ ≤ K * hammingBallVol n R := Nat.mul_le_mul_right _ hC.1

/-- **Theorem 6 (Lower bound)**: for any `(n, K, R)` covering code,
`log₂ K ≥ n - log₂ V(n, R)`. -/
theorem theorem6_covering_lower {n K R : ℕ} {C : Finset (BitString n)}
    (hC : IsCoveringCode n K R C) :
    (n : ℝ) - Real.logb 2 (hammingBallVol n R) ≤ Real.logb 2 K := by
  have hcomb := two_pow_le_card_mul_hammingBallVol hC
  have hVpos : (0 : ℝ) < hammingBallVol n R := by exact_mod_cast hammingBallVol_pos n R
  have hKpos_nat : 0 < K := by
    by_contra hK0
    push Not at hK0
    have hKeq : K = 0 := by omega
    rw [hKeq, zero_mul] at hcomb
    have hpow : 0 < 2 ^ n := by positivity
    omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hKpos_nat
  have hreal : (2 : ℝ) ^ n ≤ (K : ℝ) * (hammingBallVol n R : ℝ) := by exact_mod_cast hcomb
  have hlog : Real.logb 2 ((2 : ℝ) ^ n) ≤ Real.logb 2 ((K : ℝ) * (hammingBallVol n R : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
    Real.logb_mul hKpos.ne' hVpos.ne'] at hlog
  linarith

/-- **Theorem 6 (Upper bound)**: for every `n` and `R ≤ n`, there exists an `(n, K, R)`
covering code with `1 ≤ K` and `log₂ K ≤ n - log₂ V(n, R) + log₂ n`. -/
theorem theorem6_covering_upper (n R : ℕ) (hR : R ≤ n) :
    ∃ K : ℕ, ∃ C : Finset (BitString n), 1 ≤ K ∧ IsCoveringCode n K R C ∧
      Real.logb 2 K ≤ (n : ℝ) - Real.logb 2 (hammingBallVol n R) + Real.logb 2 n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hR0 : R = 0 := by omega
    subst hR0
    refine ⟨1, {0}, le_rfl, ⟨by simp, fun x => ⟨0, by simp, ?_⟩⟩, ?_⟩
    · have hx : x = 0 := by funext i; exact Fin.elim0 i
      simp [hx]
    · rw [hammingBallVol_zero]; simp
  by_cases hn1 : n = 1
  · subst hn1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with rfl | rfl
    · refine ⟨2, Finset.univ, by omega, ⟨by decide, fun x => ⟨x, Finset.mem_univ x, by simp⟩⟩, ?_⟩
      rw [hammingBallVol_zero]; simp
    · refine ⟨1, {0}, le_rfl, ⟨by simp, fun x => ⟨0, by simp, ?_⟩⟩, ?_⟩
      · have hle : hammingDist x (0 : BitString 1) ≤ Fintype.card (Fin 1) :=
          hammingDist_le_card_fintype
        simpa using hle
      · have hV : hammingBallVol 1 1 = 2 := by decide
        rw [hV]
        simp
  have hn2 : 2 ≤ n := by omega
  have hVpos : (0 : ℝ) < hammingBallVol n R := by exact_mod_cast hammingBallVol_pos n R
  have hn_pos : (0 : ℝ) < n := by positivity
  by_cases hRn : R = n
  · rw [hRn]
    refine ⟨1, {0}, le_rfl, ⟨by simp, fun x => ⟨0, by simp, ?_⟩⟩, ?_⟩
    · exact (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin n)
    · rw [hammingBallVol_self n]
      have hlogn : 0 ≤ Real.logb 2 n :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
      rw [Nat.cast_one, Real.logb_one, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      linarith
  have hRlt : R < n := by omega
  by_cases hhalf : n ≤ 2 * R
  · let ones : BitString n := fun _ => true
    let C : Finset (BitString n) := {0, ones}
    have hx0_eq : ∀ x : BitString n, hammingDist x (0 : BitString n) = BitString.weight x := by
      intro x
      rw [← weight_add_eq_hammingDist, add_zero]
    have hcov : IsCoveringCode n 2 R C := by
      refine ⟨Finset.card_le_two, fun x => ?_⟩
      by_cases hw : BitString.weight x ≤ R
      · exact ⟨0, Finset.mem_insert_self _ _, (hx0_eq x).trans_le hw⟩
      · refine ⟨ones, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
        have hsum : BitString.weight x + hammingDist x ones = n := by
          simp only [BitString.weight, hammingDist, ones]
          have hdisj : Disjoint
              (Finset.univ.filter fun i : Fin n => x i = true)
              (Finset.univ.filter fun i : Fin n => x i ≠ true) := by
            rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h2 h1
          have hunion :
              (Finset.univ.filter fun i : Fin n => x i = true) ∪
              (Finset.univ.filter fun i : Fin n => x i ≠ true) = Finset.univ := by
            ext i
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact em (x i = true)
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
    refine ⟨2, C, by omega, hcov, ?_⟩
    have hVle : hammingBallVol n R ≤ 2 ^ n := hammingBallVol_le_two_pow n R
    have hKle : (2 : ℝ) * (hammingBallVol n R : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h2 : (hammingBallVol n R : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hVle
      nlinarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hKle
    rw [Real.logb_mul (by norm_num) hVpos.ne', Real.logb_mul hn_pos.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    linarith
  · have h2R : 2 * R < n := by omega
    obtain ⟨Cset, hCne, hCrad, hCcard⟩ :=
      TauCeti.exists_code_greedy_covering (ι := Fin n) (α := Bool) R
    classical
    let C : Finset (BitString n) := Cset.toFinset
    have hCcard_eq : C.card = Nat.card Cset := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    have hCpos : 1 ≤ C.card := by
      rw [Finset.one_le_card]
      exact Set.toFinset_nonempty.mpr hCne
    have hcov : IsCoveringCode n C.card R C := by
      refine ⟨le_rfl, fun x => ?_⟩
      obtain ⟨c, hcC, hxball⟩ := (TauCeti.coveringRadius_le_iff hCne).mp hCrad x
      refine ⟨c, Set.mem_toFinset.mpr hcC, ?_⟩
      rw [hammingDist_comm]
      exact TauCeti.mem_hammingBall.mp hxball
    refine ⟨C.card, C, hCpos, hcov, ?_⟩
    simp only [Fintype.card_bool, Fintype.card_fin] at hCcard
    rw [← hCcard_eq, ← hammingBallVol_eq_paperLib] at hCcard
    have hVhalf : 2 * (hammingBallVol n R : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast hammingBallVol_le_two_pow_pred h2R
    have hlog2 : Real.log 2 < (3 : ℝ) / 4 := log_two_lt_three_fourths
    have hbound : (C.card : ℝ) * (hammingBallVol n R : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
      have h1 : (C.card : ℝ) * (hammingBallVol n R : ℝ) ≤
          (2 : ℝ) ^ n * ((n : ℝ) * Real.log 2) + (hammingBallVol n R : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hCcard hVpos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ hVpos.ne', Nat.cast_ofNat, Real.log_pow] at hm
        exact hm
      have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      have h2 : (hammingBallVol n R : ℝ) ≤ (1 - Real.log 2) * ((n : ℝ) * (2 : ℝ) ^ n) := by
        have hstep2 : (1 : ℝ) / 2 ≤ (1 - Real.log 2) * (n : ℝ) := by nlinarith
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
        calc
          (hammingBallVol n R : ℝ) ≤ (1 / 2) * (2 : ℝ) ^ n := by linarith
          _ ≤ ((1 - Real.log 2) * (n : ℝ)) * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hstep2 hpow_nn
          _ = (1 - Real.log 2) * ((n : ℝ) * (2 : ℝ) ^ n) := by ring
      linarith
    have hCpos_r : (0 : ℝ) < C.card := by exact_mod_cast hCpos
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hbound
    rw [Real.logb_mul hCpos_r.ne' hVpos.ne', Real.logb_mul hn_pos.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    linarith

/-! ### Theorem 7: Binary Hamming Code and Disjoint Ball Partition -/

/-- Parity-check column `j ↦ binary(j + 1) ∈ (ZMod 2)^m` for `j : Fin (2^m - 1)`. -/
def hammingColumn (m : ℕ) (j : Fin (2 ^ m - 1)) : Fin m → ZMod 2 :=
  fun i => (((j.1 + 1) / 2 ^ i.1) % 2 : ℕ)

/-- Syndrome `∑ j, x_j • H_j ∈ (ZMod 2)^m` of a word `x ∈ {0, 1}^{2^m - 1}`. -/
def hammingSyndrome (m : ℕ) (x : BitString (2 ^ m - 1)) : Fin m → ZMod 2 :=
  ∑ j : Fin (2 ^ m - 1), (if x j then (1 : ZMod 2) else 0) • hammingColumn m j

/-- Binary Hamming code of length `2^m - 1`. -/
def hammingCode (m : ℕ) : Finset (BitString (2 ^ m - 1)) :=
  Finset.univ.filter fun x => hammingSyndrome m x = 0

private lemma nat_of_bits_lt {m : ℕ} (s : Fin m → ZMod 2) :
    ∑ i : Fin m, (s i).val * 2 ^ i.1 < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h0 := ih (fun i => s i.castSucc)
    have hlast : (s (Fin.last m)).val ≤ 1 := by
      have := (s (Fin.last m)).val_lt
      omega
    calc
      (∑ i : Fin m, (s i.castSucc).val * 2 ^ i.1) + (s (Fin.last m)).val * 2 ^ m
          < 2 ^ m + 1 * 2 ^ m := by
            have := Nat.mul_le_mul_right (2 ^ m) hlast
            omega
      _ = 2 ^ (m + 1) := by ring

private lemma bit_extract_sum {m : ℕ} (s : Fin m → ZMod 2) (i : Fin m) :
    ((∑ k : Fin m, (s k).val * 2 ^ k.1) / 2 ^ i.1) % 2 = (s i).val := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hi : i.1 < m
    · let i' : Fin m := ⟨i.1, hi⟩
      have hmul : 2 ^ m = 2 ^ i.1 * 2 ^ (m - i.1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hstep :
          ((∑ k : Fin m, (s k.castSucc).val * 2 ^ k.1) + (s (Fin.last m)).val * 2 ^ m) /
            2 ^ i.1 =
          (∑ k : Fin m, (s k.castSucc).val * 2 ^ k.1) / 2 ^ i.1 +
            (s (Fin.last m)).val * 2 ^ (m - i.1) := by
        rw [hmul, ← mul_assoc, mul_comm ((s (Fin.last m)).val) (2 ^ i.1), mul_assoc,
          Nat.add_mul_div_left _ _ (by positivity)]
      rw [hstep]
      have heven : 2 ∣ 2 ^ (m - i.1) := dvd_pow_self 2 (by omega)
      have hmod : ((s (Fin.last m)).val * 2 ^ (m - i.1)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right heven _)
      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod]
      exact ih (fun k => s k.castSucc) i'
    · have him : i = Fin.last m := Fin.ext (by simp; omega)
      subst him
      have hlt : ∑ k : Fin m, (s k.castSucc).val * 2 ^ k.1 < 2 ^ m :=
        nat_of_bits_lt (fun k => s k.castSucc)
      have hdiv :
          ((∑ k : Fin m, (s k.castSucc).val * 2 ^ k.1) + (s (Fin.last m)).val * 2 ^ m) /
            2 ^ m = (s (Fin.last m)).val := by
        rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      rw [Fin.val_last, hdiv, Nat.mod_eq_of_lt (s (Fin.last m)).val_lt]

private lemma sum_bits_of_nat {m k : ℕ} (hk : k < 2 ^ m) :
    ∑ i : Fin m, ((k / 2 ^ i.1) % 2) * 2 ^ i.1 = k := by
  induction m generalizing k with
  | zero => simp at hk ⊢; omega
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hrem_lt : k % 2 ^ m < 2 ^ m := Nat.mod_lt k (by positivity)
    have hlow : ∀ i : Fin m, (k / 2 ^ i.1) % 2 = ((k % 2 ^ m) / 2 ^ i.1) % 2 := by
      intro i
      have hpow : 2 ^ m = 2 ^ i.1 * 2 ^ (m - i.1) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have hsplit : k = k % 2 ^ m + (k / 2 ^ m * 2 ^ (m - i.1)) * 2 ^ i.1 := by
        have h1 := (Nat.div_add_mod k (2 ^ m)).symm
        have h2 : k / 2 ^ m * 2 ^ m = (k / 2 ^ m * 2 ^ (m - i.1)) * 2 ^ i.1 := by
          rw [hpow]; ring
        linarith
      conv_lhs => rw [hsplit, Nat.add_mul_div_right _ _ (by positivity)]
      have heven : 2 ∣ 2 ^ (m - i.1) := dvd_pow_self 2 (by omega)
      have hmod0 : (k / 2 ^ m * 2 ^ (m - i.1)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right heven _)
      rw [Nat.add_mod, hmod0, add_zero, Nat.mod_mod]
    have hsum_low :
        ∑ i : Fin m, ((k / 2 ^ i.1) % 2) * 2 ^ i.1 = k % 2 ^ m := by
      calc
        ∑ i : Fin m, ((k / 2 ^ i.1) % 2) * 2 ^ i.1
            = ∑ i : Fin m, (((k % 2 ^ m) / 2 ^ i.1) % 2) * 2 ^ i.1 :=
              Finset.sum_congr rfl fun i _ => by rw [hlow i]
        _ = k % 2 ^ m := ih hrem_lt
    have hq_lt : k / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      linarith [hk, show 2 ^ (m + 1) = 2 * 2 ^ m by ring]
    rw [hsum_low, Nat.mod_eq_of_lt hq_lt]
    have := Nat.div_add_mod k (2 ^ m)
    linarith

private lemma hammingColumn_ne_zero {m : ℕ} (j : Fin (2 ^ m - 1)) :
    hammingColumn m j ≠ 0 := by
  intro h0
  have hlt : j.1 + 1 < 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega
  have hbits : ∀ i : Fin m, ((j.1 + 1) / 2 ^ i.1) % 2 = 0 := by
    intro i
    have hi := congrFun h0 i
    simp only [hammingColumn, Pi.zero_apply] at hi
    have hval := congrArg ZMod.val hi
    rw [ZMod.val_natCast, Nat.mod_mod, ZMod.val_zero] at hval
    exact hval
  have hsum := sum_bits_of_nat hlt
  simp only [hbits, zero_mul, Finset.sum_const_zero] at hsum
  omega

private lemma hammingColumn_injective (m : ℕ) : Function.Injective (hammingColumn m) := by
  intro j₁ j₂ h
  have h1 : j₁.1 + 1 < 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega); omega
  have h2 : j₂.1 + 1 < 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega); omega
  have hbits : ∀ i : Fin m, ((j₁.1 + 1) / 2 ^ i.1) % 2 = ((j₂.1 + 1) / 2 ^ i.1) % 2 := by
    intro i
    have hi := congrFun h i
    simp only [hammingColumn] at hi
    have hval := congrArg ZMod.val hi
    simpa [ZMod.val_natCast, Nat.mod_mod] using hval
  have heq : j₁.1 + 1 = j₂.1 + 1 := by
    rw [← sum_bits_of_nat h1, ← sum_bits_of_nat h2]
    exact Finset.sum_congr rfl fun i _ => by rw [hbits i]
  exact Fin.ext (by omega)

private lemma exists_hammingColumn_eq {m : ℕ} {s : Fin m → ZMod 2} (hs : s ≠ 0) :
    ∃ j : Fin (2 ^ m - 1), hammingColumn m j = s := by
  let k : ℕ := ∑ i : Fin m, (s i).val * 2 ^ i.1
  have hk_lt : k < 2 ^ m := nat_of_bits_lt s
  have hk_pos : 0 < k := by
    by_contra hk0
    push Not at hk0
    have hsum0 : ∑ i : Fin m, (s i).val * 2 ^ i.1 = 0 := by omega
    apply hs
    funext i
    have hterm := (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_univ i)
    have hpow_ne : 2 ^ i.1 ≠ 0 := by positivity
    have hval0 : (s i).val = 0 := (mul_eq_zero.mp hterm).resolve_right hpow_ne
    have hcast := ZMod.natCast_zmod_val (s i)
    rw [hval0] at hcast
    simpa using hcast.symm
  refine ⟨⟨k - 1, by omega⟩, ?_⟩
  funext i
  simp only [hammingColumn]
  rw [Nat.sub_add_cancel hk_pos, bit_extract_sum s i]
  exact ZMod.natCast_zmod_val (s i)

private lemma hammingSyndrome_flipBit (m : ℕ) (y : BitString (2 ^ m - 1))
    (j : Fin (2 ^ m - 1)) :
    hammingSyndrome m (flipBit y j) = hammingSyndrome m y + hammingColumn m j := by
  classical
  simp only [hammingSyndrome]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 ^ m - 1)))
    (fun k => (if flipBit y j k then (1 : ZMod 2) else 0) • hammingColumn m k)
    (Finset.mem_univ j)
  have hsplit' := Finset.add_sum_erase (Finset.univ : Finset (Fin (2 ^ m - 1)))
    (fun k => (if y k then (1 : ZMod 2) else 0) • hammingColumn m k)
    (Finset.mem_univ j)
  have hrest :
      ∑ k ∈ Finset.univ.erase j,
          (if flipBit y j k then (1 : ZMod 2) else 0) • hammingColumn m k =
      ∑ k ∈ Finset.univ.erase j,
          (if y k then (1 : ZMod 2) else 0) • hammingColumn m k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hne : k ≠ j := (Finset.mem_erase.mp hk).1
    simp [flipBit_apply_ne, hne]
  rw [← hsplit, ← hsplit', hrest, flipBit_apply_same y j]
  cases hy : y j
  · simp [add_comm]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_smul, zero_add, one_smul]
    funext i
    simp only [Pi.add_apply]
    have h2 : hammingColumn m j i + hammingColumn m j i = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      calc
        hammingColumn m j i + hammingColumn m j i = (2 : ZMod 2) * hammingColumn m j i := by ring
        _ = 0 := by rw [this, zero_mul]
    calc
      (∑ k ∈ Finset.univ.erase j,
          (if y k then (1 : ZMod 2) else 0) • hammingColumn m k) i
          = (∑ k ∈ Finset.univ.erase j,
              (if y k then (1 : ZMod 2) else 0) • hammingColumn m k) i +
              (hammingColumn m j i + hammingColumn m j i) := by rw [h2, add_zero]
      _ = hammingColumn m j i +
            (∑ k ∈ Finset.univ.erase j,
              (if y k then (1 : ZMod 2) else 0) • hammingColumn m k) i +
            hammingColumn m j i := by ring

private lemma hammingSyndrome_eq_of_dist_one {m : ℕ} {x y : BitString (2 ^ m - 1)}
    (hd : hammingDist x y = 1) :
    ∃ j : Fin (2 ^ m - 1), y = flipBit x j := by
  have hcard : (Finset.univ.filter fun j : Fin (2 ^ m - 1) => x j ≠ y j).card = 1 := hd
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard
  refine ⟨j, ?_⟩
  funext k
  by_cases hk : k = j
  · subst hk
    have hmem : k ∈ Finset.univ.filter (fun j => x j ≠ y j) := by rw [hj]; simp
    have hne : x k ≠ y k := (Finset.mem_filter.mp hmem).2
    rw [flipBit_apply_same]
    cases hx : x k <;> cases hy : y k <;> simp [hx, hy] at hne ⊢
  · have hnot : k ∉ Finset.univ.filter (fun j => x j ≠ y j) := by rw [hj]; simp [hk]
    have heq : x k = y k := by simpa using hnot
    rw [flipBit_apply_ne _ hk, heq]

/-- **Theorem 7 (Disjoint radius-1 ball partition)**: for `n = 2^m - 1`, every point of
`{0, 1}^n` lies in a unique Hamming ball of radius `1` centered at `hammingCode m`. -/
theorem theorem7_hamming_partition (m : ℕ) :
    ∀ y : BitString (2 ^ m - 1),
      ∃! c : BitString (2 ^ m - 1), c ∈ hammingCode m ∧ hammingDist y c ≤ 1 := by
  intro y
  by_cases hs : hammingSyndrome m y = 0
  · refine ⟨y, ⟨by simp [hammingCode, hs], by simp⟩, ?_⟩
    rintro c ⟨hc, hdist⟩
    by_contra hne
    have hdist1 : hammingDist y c = 1 := by
      have hpos := hammingDist_pos.mpr (Ne.symm hne); omega
    obtain ⟨j, rfl⟩ := hammingSyndrome_eq_of_dist_one hdist1
    have hc0 : hammingSyndrome m (flipBit y j) = 0 := (Finset.mem_filter.mp hc).2
    rw [hammingSyndrome_flipBit, hs, zero_add] at hc0
    exact hammingColumn_ne_zero j hc0
  · obtain ⟨j, hj⟩ := exists_hammingColumn_eq hs
    refine ⟨flipBit y j, ⟨?_, ?_⟩, ?_⟩
    · simp only [hammingCode, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hammingSyndrome_flipBit, hj]
      funext i; simp only [Pi.add_apply, Pi.zero_apply]
      have : (2 : ZMod 2) = 0 := rfl
      calc
        hammingSyndrome m y i + hammingSyndrome m y i =
            (2 : ZMod 2) * hammingSyndrome m y i := by ring
        _ = 0 := by rw [this, zero_mul]
    · rw [hammingDist_flipBit]
    · rintro c ⟨hc, hdist⟩
      have hc0 : hammingSyndrome m c = 0 := (Finset.mem_filter.mp hc).2
      have hne : c ≠ y := fun h => hs (h ▸ hc0)
      have hdist1 : hammingDist y c = 1 := by
        have hpos := hammingDist_pos.mpr (Ne.symm hne); omega
      obtain ⟨j', rfl⟩ := hammingSyndrome_eq_of_dist_one hdist1
      rw [hammingSyndrome_flipBit] at hc0
      have hcol : hammingColumn m j' = hammingSyndrome m y := by
        funext i
        have hi := congrFun hc0 i
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        have h2 : (2 : ZMod 2) = 0 := rfl
        have hadd := congrArg (· + hammingSyndrome m y i) hi
        simp only [zero_add] at hadd
        calc
          hammingColumn m j' i
              = (2 : ZMod 2) * hammingSyndrome m y i + hammingColumn m j' i := by
                rw [h2, zero_mul, zero_add]
          _ = hammingSyndrome m y i + hammingColumn m j' i + hammingSyndrome m y i := by ring
          _ = hammingSyndrome m y i := hadd
      rw [hammingColumn_injective m (hcol.trans hj.symm)]

/-- **Theorem 7 (Covering code parameters)**: for `n = 2^m - 1`, `hammingCode m` has size
`2^n / (n + 1) = 2^(n - m)` and is an `(n, 2^n / (n + 1), 1)` covering code. -/
theorem theorem7_hamming_covering (m : ℕ) :
    let n := 2 ^ m - 1
    (hammingCode m).card * (n + 1) = 2 ^ n ∧
    IsCoveringCode n (2 ^ n / (n + 1)) 1 (hammingCode m) := by
  intro n
  have hpart := theorem7_hamming_partition m
  have hdisj : Set.PairwiseDisjoint (hammingCode m : Set (BitString n))
      (fun c => Finset.univ.filter fun y : BitString n => hammingDist y c ≤ 1) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    obtain ⟨c, -, huniq⟩ := hpart y
    exact hne ((huniq c₁ ⟨hc₁, hy₁⟩).trans (huniq c₂ ⟨hc₂, hy₂⟩).symm)
  have hunion :
      (hammingCode m).biUnion
        (fun c => Finset.univ.filter fun y : BitString n => hammingDist y c ≤ 1) =
        Finset.univ := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨c, hc, -⟩ := hpart y
    exact ⟨c, hc.1, hc.2⟩
  have hball : ∀ c : BitString n,
      (Finset.univ.filter fun y : BitString n => hammingDist y c ≤ 1).card = n + 1 := by
    intro c
    rw [card_hammingBall_bitString]
    rw [hammingBallVol_eq_sum]; simp [Finset.sum_range_succ, Nat.choose_one_right]; ring
  have hcard : (hammingCode m).card * (n + 1) = 2 ^ n := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_pi_const,
      Fintype.card_bool] at h1
    simp only [hball, Finset.sum_const, smul_eq_mul] at h1
    exact h1
  refine ⟨hcard, ?_, ?_⟩
  · rw [← hcard, Nat.mul_div_cancel _ (Nat.succ_pos n)]
  · intro x; obtain ⟨c, hc, -⟩ := hpart x; exact ⟨c, hc.1, hc.2⟩

/-! ### Lemma 9: Direct Sum of Covering Codes -/

private lemma hammingDist_append {n₁ n₂ : ℕ} (x₁ c₁ : BitString n₁) (x₂ c₂ : BitString n₂) :
    hammingDist (Fin.append x₁ x₂) (Fin.append c₁ c₂) =
      hammingDist x₁ c₁ + hammingDist x₂ c₂ := by
  simp only [hammingDist]
  have hcard :
      (Finset.univ.filter fun i : Fin (n₁ + n₂) =>
          Fin.append x₁ x₂ i ≠ Fin.append c₁ c₂ i).card =
      ∑ i : Fin (n₁ + n₂), if Fin.append x₁ x₂ i ≠ Fin.append c₁ c₂ i then 1 else 0 := by
    rw [Finset.card_filter]
  rw [hcard, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← Finset.card_filter]

/-- **Lemma 9**: the direct sum `C₁ ⊕ C₂` of an `(n₁, K₁, R₁)` covering code and an
`(n₂, K₂, R₂)` covering code is an `(n₁ + n₂, K₁ * K₂, R₁ + R₂)` covering code. -/
theorem lemma9_directSum_covering {n₁ n₂ K₁ K₂ R₁ R₂ : ℕ}
    {C₁ : Finset (BitString n₁)} {C₂ : Finset (BitString n₂)}
    (h₁ : IsCoveringCode n₁ K₁ R₁ C₁) (h₂ : IsCoveringCode n₂ K₂ R₂ C₂) :
    IsCoveringCode (n₁ + n₂) (K₁ * K₂) (R₁ + R₂) (codeDirectSum C₁ C₂) := by
  refine ⟨?_, ?_⟩
  · calc
      (codeDirectSum C₁ C₂).card ≤ (C₁ ×ˢ C₂).card := Finset.card_image_le
      _ = C₁.card * C₂.card := Finset.card_product C₁ C₂
      _ ≤ K₁ * K₂ := Nat.mul_le_mul h₁.1 h₂.1
  · intro x
    let x₁ : BitString n₁ := fun i => x (Fin.castAdd n₂ i)
    let x₂ : BitString n₂ := fun j => x (Fin.natAdd n₁ j)
    have hx : x = Fin.append x₁ x₂ := by
      funext i; refine Fin.addCases (fun a => by simp [x₁]) (fun b => by simp [x₂]) i
    obtain ⟨c₁, hc₁, hd₁⟩ := h₁.2 x₁
    obtain ⟨c₂, hc₂, hd₂⟩ := h₂.2 x₂
    refine ⟨Fin.append c₁ c₂,
      Finset.mem_image.mpr ⟨(c₁, c₂), Finset.mem_product.mpr ⟨hc₁, hc₂⟩, rfl⟩, ?_⟩
    rw [hx, hammingDist_append]; omega

/-! ### Lemma 10: Elementary Bounds on Hamming Ball Volume -/

private lemma choose_ge_div_pow {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose n k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hprod :
      (Nat.choose n k : ℝ) * (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) := by
    have hnat : Nat.choose n k * k.factorial = n.descFactorial k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : (Nat.choose n k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
      exact_mod_cast hnat
    have hdesc : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hfac : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) := by
      rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    rwa [hdesc, hfac] at hcast
  have hden_pos : 0 < ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) :=
    Finset.prod_pos fun i hi => by
      rw [Finset.mem_range] at hi; exact_mod_cast (by omega : 0 < k - i)
  have hterm : ∀ i ∈ Finset.range k,
      ((n : ℝ) / (k : ℝ)) * ((k - i : ℕ) : ℝ) ≤ ((n - i : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hk_pos : (0 : ℝ) < k := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have hi_nn : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have hprod_le :
      ((n : ℝ) / (k : ℝ)) ^ k * (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ)) ≤
        ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) := by
    have hpow_prod : ((n : ℝ) / (k : ℝ)) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) / (k : ℝ)) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow_prod, ← Finset.prod_mul_distrib]
    have hprod_mono : ∀ s : Finset ℕ, (∀ i ∈ s, ((n : ℝ) / (k : ℝ)) * ((k - i : ℕ) : ℝ) ≤
        ((n - i : ℕ) : ℝ)) →
        ∏ i ∈ s, ((n : ℝ) / (k : ℝ)) * ((k - i : ℕ) : ℝ) ≤ ∏ i ∈ s, ((n - i : ℕ) : ℝ) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        exact mul_le_mul (hs a (Finset.mem_cons_self a s))
          (ih fun i hi => hs i (Finset.mem_cons_of_mem hi))
          (Finset.prod_nonneg fun i _ => by positivity) (by positivity)
    exact hprod_mono (Finset.range k) hterm
  rw [← hprod] at hprod_le
  exact le_of_mul_le_mul_right hprod_le hden_pos

/-- **Lemma 10**: for all `k ≤ n`,
`(n / k)^k ≤ V(n, k) ≤ (e * n / k)^k`. -/
theorem lemma10_hammingBallVol_bounds {n k : ℕ} (hk : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (hammingBallVol n k : ℝ) ∧
      (hammingBallVol n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  constructor
  · refine (choose_ge_div_pow hk).trans ?_
    exact_mod_cast Finset.single_le_sum (f := fun j => n.choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  · by_cases hk0 : k = 0
    · subst hk0; rw [hammingBallVol_zero]; simp
    have hk_pos : (0 : ℝ) < k := by positivity
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set p : ℝ := (k : ℝ) / (n : ℝ)
    have hp_pos : 0 < p := div_pos hk_pos hn_pos
    have hp_le1 : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
    have hmul : p ^ k * (hammingBallVol n k : ℝ) ≤ Real.exp (k : ℝ) := by
      calc
        p ^ k * (hammingBallVol n k : ℝ)
            = ∑ j ∈ Finset.range (k + 1), p ^ k * (n.choose j : ℝ) := by
              simp only [hammingBallVol, Nat.cast_sum, Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.range (k + 1), p ^ j * (n.choose j : ℝ) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [Finset.mem_range] at hj
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hp_pos.le hp_le1 (by omega)) (Nat.cast_nonneg _)
        _ ≤ ∑ j ∈ Finset.range (n + 1), p ^ j * (n.choose j : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (Nat.succ_le_succ hk))
                (fun _ _ _ => by positivity)
        _ = (p + 1) ^ n := by
              rw [add_pow]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp
        _ ≤ (Real.exp p) ^ n :=
              pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp p) n
        _ = Real.exp ((n : ℝ) * p) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (k : ℝ) := by
              congr 1
              dsimp [p]
              field_simp [hn_pos.ne']
    have hrew : (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k = Real.exp (k : ℝ) / p ^ k := by
      have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hexpk, ← div_pow]
      congr 1
      dsimp [p]
      field_simp [hk_pos.ne', hn_pos.ne']
    rw [hrew, le_div_iff₀ (pow_pos hp_pos k), mul_comm]
    exact hmul

/-! ### Lemma 13: Perturbation Bound for Binary Entropy -/

/-- **Lemma 13**: for any `c ∈ (0, 1)` and any sequence `α : ℕ → ℝ` tending to `0`,
`H(c + α n) - H(c) = O(α n)`. -/
theorem lemma13_binEntropy_perturbation {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {α : ℕ → ℝ} (hα : Tendsto α atTop (nhds 0)) :
    (fun n => binEntropy (c + α n) - binEntropy c) =O[atTop] α := by
  have hd : HasDerivAt binEntropy ((Real.log ((2 : ℝ) - 1) + Real.log (1 - c) - Real.log c) /
      Real.log 2) c :=
    Real.hasDerivAt_qaryEntropyBase 2 hc0.ne' hc1.ne
  have hO := hd.isBigO_sub
  have htend : Tendsto (fun n => c + α n) atTop (nhds c) := by
    simpa using tendsto_const_nhds.add hα
  simpa [Function.comp_def, add_sub_cancel_left] using hO.comp_tendsto htend

/-! ### Lemma 11: Sharp Asymptotics for Binomial Coefficients and Hamming Balls -/

private lemma factorial_eq_prod_Icc (N : ℕ) : N.factorial = ∏ k ∈ Finset.Icc 1 N, k := by
  induction N with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ← ih, Nat.factorial_succ]

private lemma factorial_le_stirling_upper' {N : ℕ} (hN : 1 ≤ N) :
    (N.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt N * ((N : ℝ) / Real.exp 1) ^ N := by
  have hbound : ∀ M : ℕ, 1 ≤ M →
      ∑ k ∈ Finset.Icc 1 M, Real.log k ≤ ((M : ℝ) + 1 / 2) * Real.log M - (M : ℝ) + 1 := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp
      have hm1 : 1 ≤ m := by omega
      have hstep := ih hm1
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have htrapez : (1 : ℝ) ≤ ((m : ℝ) + 1 / 2) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        set u : ℝ := 1 / (2 * (m : ℝ) + 1)
        have hu_pos : 0 < u := by positivity
        have hu_lt1 : u < 1 := by rw [div_lt_one (by positivity)]; linarith
        have hratio : ((m : ℝ) + 1) / (m : ℝ) = (1 + u) / (1 - u) := by
          dsimp [u]; field_simp [hm_pos.ne']; ring
        have hlog_ge : 2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
          have hg : ∀ t ∈ Set.Icc (0 : ℝ) u,
              HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x)
                (2 / (1 - t ^ 2) - 2) t := by
            intro t ht
            have h1pt : 0 < 1 + t := by linarith [ht.1]
            have h1mt : 0 < 1 - t := by linarith [ht.2, hu_lt1]
            have h1mt2 : (1 - t ^ 2) ≠ 0 := by nlinarith
            have hd1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
              simpa using (hasDerivAt_id t).const_add 1 |>.log h1pt.ne'
            have hd2 : HasDerivAt (fun x => Real.log (1 - x)) (-1 / (1 - t)) t := by
              have h := ((hasDerivAt_id t).const_sub 1).log h1mt.ne'
              simpa [neg_div] using h
            have hEq : (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x) =ᶠ[nhds t]
                (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x) := by
              filter_upwards [eventually_gt_nhds (by linarith : -1 < t),
                eventually_lt_nhds (by linarith : t < 1)] with x hx1 hx2
              rw [Real.log_div (by linarith) (by linarith)]
            have hd := ((hd1.sub hd2).sub ((hasDerivAt_id t).const_mul 2)).congr_of_eventuallyEq hEq
            convert hd using 1
            field_simp [h1pt.ne', h1mt.ne', h1mt2]; ring
          have hmono : MonotoneOn (fun x => Real.log ((1 + x) / (1 - x)) - 2 * x)
              (Set.Icc 0 u) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
              (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
              (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [(hg t (interior_subset ht)).deriv]
                have ht0 : 0 ≤ t := (interior_subset ht).1
                have ht1 : t < 1 := lt_of_le_of_lt (interior_subset ht).2 hu_lt1
                have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
                have hle : 1 - t ^ 2 ≤ 1 := by nlinarith
                have hge : 1 ≤ 1 / (1 - t ^ 2) := (one_le_div h1mt2).mpr hle
                linarith [show 2 / (1 - t ^ 2) = 2 * (1 / (1 - t ^ 2)) by ring])
          have h := hmono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
          simp only [add_zero, sub_zero, div_one, Real.log_one, mul_zero, sub_zero] at h
          linarith
        rw [hratio]
        have hm_eq : ((m : ℝ) + 1 / 2) * (2 * u) = 1 := by
          dsimp [u]; field_simp
        calc
          (1 : ℝ) = ((m : ℝ) + 1 / 2) * (2 * u) := hm_eq.symm
          _ ≤ ((m : ℝ) + 1 / 2) * Real.log ((1 + u) / (1 - u)) :=
              mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      rw [Real.log_div hm1_pos.ne' hm_pos.ne'] at htrapez
      push_cast
      linarith
  have hsum : Real.log (N.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 N, Real.log k := by
    have hprod : (N.factorial : ℝ) = ∏ k ∈ Finset.Icc 1 N, (k : ℝ) := by
      rw [factorial_eq_prod_Icc, Nat.cast_prod]
    rw [hprod, Real.log_prod]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact_mod_cast (by omega : k ≠ 0)
  have hlog : Real.log (N.factorial : ℝ) ≤
      1 + ((N : ℝ) + 1 / 2) * Real.log N - (N : ℝ) := by
    rw [hsum]; linarith [hbound N hN]
  have hNpos : (0 : ℝ) < N := by positivity
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity)] at hexp
  refine hexp.trans_eq ?_
  have hsqrt : Real.sqrt N = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow N
  rw [hsqrt, div_pow, Real.rpow_def_of_pos hNpos, ← Real.exp_nat_mul, mul_one,
    show (N : ℝ) ^ N = Real.exp ((N : ℝ) * Real.log N) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos, mul_comm]]
  rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
  congr 1; ring

private lemma choose_le_stirling_binEntropy {n m : ℕ} (hm0 : 1 ≤ m) (hmn : m < n) :
    (Nat.choose n m : ℝ) ≤
      (Real.exp 1 / (2 * Real.pi)) /
        (Real.sqrt n * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
        (2 : ℝ) ^ ((n : ℝ) * binEntropy ((m : ℝ) / n)) := by
  have hn1 : 1 ≤ n := hm0.trans hmn.le
  have hn0 : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hnm_pos : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hmn
  have h1m : 1 - (m : ℝ) / n = ((n - m : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hmn.le]; field_simp [hn0.ne']
  have hch_eq :
      (Nat.choose n m : ℝ) = (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) := by
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_factorial_mul_factorial hmn.le)
    push_cast at h; rw [eq_div_iff (by positivity)]; linarith
  have hstirl :
      (Nat.choose n m : ℝ) ≤
        (Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) /
        ((Real.sqrt (2 * Real.pi * m) * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.sqrt (2 * Real.pi * (n - m : ℕ)) *
            (((n - m : ℕ) : ℝ) / Real.exp 1) ^ (n - m))) := by
    rw [hch_eq]
    exact div_le_div₀ (by positivity) (factorial_le_stirling_upper' hn1) (by positivity)
      (mul_le_mul (Stirling.le_factorial_stirling m) (Stirling.le_factorial_stirling (n - m))
        (by positivity) (by positivity))
  have hrpow :
      (2 : ℝ) ^ ((n : ℝ) * binEntropy ((m : ℝ) / n)) *
        (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m)) = 1 := by
    have hp0 : 0 < (m : ℝ) / n := div_pos hm_pos hn0
    have hp1 : 0 < 1 - (m : ℝ) / n := by rw [h1m]; positivity
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr zero_lt_one)
    rw [Real.log_one, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num),
      Real.log_pow, Real.log_pow, Nat.cast_sub hmn.le, binEntropy_eq_logb]
    simp only [Real.logb]
    field_simp [hlog2, hn0.ne']
    ring
  have hsqrt_prod :
      Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (n - m : ℕ)) =
        (2 * Real.pi) * (Real.sqrt n * Real.sqrt n *
          Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) := by
    have hprod_eq : (2 * Real.pi * m) * (2 * Real.pi * (n - m : ℕ)) =
        (2 * Real.pi) ^ 2 * ((n : ℝ) ^ 2 * (((m : ℝ) / n) * (((n - m : ℕ) : ℝ) / n))) := by
      field_simp [hn0.ne']
    rw [← Real.sqrt_mul (by positivity), h1m, hprod_eq,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity), Real.sqrt_sq hn0.le]
    exact congrArg
      (fun x => 2 * Real.pi * (x * Real.sqrt (((m : ℝ) / n) * (((n - m : ℕ) : ℝ) / n))))
      (Real.mul_self_sqrt hn0.le).symm
  refine hstirl.trans_eq ?_
  have hrpow' : (2 : ℝ) ^ ((n : ℝ) * binEntropy ((m : ℝ) / n)) =
      1 / (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m)) := by
    rw [eq_div_iff (by rw [h1m]; positivity)]; exact hrpow
  rw [hrpow', h1m]
  have hexp_pow : (Real.exp 1) ^ n = (Real.exp 1) ^ m * (Real.exp 1) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ m * (n : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn.le]
  rw [div_pow, div_pow, div_pow, div_pow, div_pow, hexp_pow, hn_pow]
  have hrearr :
      Real.sqrt (2 * Real.pi * m) * ((m : ℝ) ^ m / Real.exp 1 ^ m) *
        (Real.sqrt (2 * Real.pi * (n - m : ℕ)) *
          (((n - m : ℕ) : ℝ) ^ (n - m) / Real.exp 1 ^ (n - m))) =
      (Real.sqrt (2 * Real.pi * m) * Real.sqrt (2 * Real.pi * (n - m : ℕ))) *
        (((m : ℝ) ^ m / Real.exp 1 ^ m) *
          (((n - m : ℕ) : ℝ) ^ (n - m) / Real.exp 1 ^ (n - m))) := by ring
  rw [hrearr, hsqrt_prod, h1m]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp_m : Real.exp 1 ^ m ≠ 0 := by positivity
  have hexp_nm : Real.exp 1 ^ (n - m) ≠ 0 := by positivity
  have hsqrtN : Real.sqrt n ≠ 0 := by positivity
  have hsqrtp : Real.sqrt ((m : ℝ) / n * (((n - m : ℕ) : ℝ) / n)) ≠ 0 := by positivity
  have hm_pow : (m : ℝ) ^ m ≠ 0 := by positivity
  have hnm_pow : ((n - m : ℕ) : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hn_pow_m : (n : ℝ) ^ m ≠ 0 := by positivity
  have hn_pow_nm : (n : ℝ) ^ (n - m) ≠ 0 := by positivity
  field_simp [hpi, hexp_m, hexp_nm, hsqrtN, hsqrtp, hm_pow, hnm_pow, hn_pow_m, hn_pow_nm]

/-- **Lemma 11 (Binomial coefficient)**: for any constant `0 < c < 1`,
`C(n, ⌊c n⌋) = O(2^(H(c) n) / √n)`. -/
theorem lemma11_choose_bigO {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (fun n : ℕ => (Nat.choose n ⌊c * (n : ℝ)⌋₊ : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (binEntropy c * (n : ℝ)) / Real.sqrt n) := by
  let α : ℕ → ℝ := fun n => ((⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) - c
  have hα_bound : ∀ᶠ n : ℕ in atTop, |α n| ≤ 1 / (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hfl_le : (⌊c * (n : ℝ)⌋₊ : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hfl_gt : c * (n : ℝ) - 1 < (⌊c * (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (c * (n : ℝ)); linarith
    have hdiv_le : (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) ≤ c := (div_le_iff₀ hn_pos).mpr hfl_le
    have hdiv_gt : c - 1 / (n : ℝ) < (⌊c * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hn_pos]; field_simp [hn_pos.ne']; linarith
    rw [abs_le]
    dsimp [α]
    constructor <;> linarith
  have hα_tendsto : Tendsto α atTop (nhds 0) := by
    refine squeeze_zero_norm' hα_bound ?_
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨M, hM⟩ := (lemma13_binEntropy_perturbation hc0 hc1 hα_tendsto).bound
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  rw [Asymptotics.isBigO_iff]
  refine ⟨(Real.exp 1 / (2 * Real.pi)) / Real.sqrt ((c / 2) * (1 - c)) * (2 : ℝ) ^ M', ?_⟩
  have hev_n : ∀ᶠ n : ℕ in atTop, 2 / c < (n : ℝ) ∧ 1 / (1 - c) < (n : ℝ) := by
    refine (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / c)).and
      (tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / (1 - c)))
  filter_upwards [hM, hα_bound, hev_n, eventually_ge_atTop 2] with n hMn hαn ⟨hnc, hn1c⟩ hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  set m : ℕ := ⌊c * (n : ℝ)⌋₊
  have hm_ge : (c / 2) * (n : ℝ) ≤ (m : ℝ) := by
    have h1 : 2 < c * (n : ℝ) := by rwa [div_lt_iff₀ hc0, mul_comm] at hnc
    have hfl : c * (n : ℝ) - 1 < (m : ℝ) := by
      have := Nat.lt_floor_add_one (c * (n : ℝ)); linarith
    linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := by
      have h1 : 2 < c * (n : ℝ) := by rwa [div_lt_iff₀ hc0, mul_comm] at hnc
      have hfl : c * (n : ℝ) - 1 < (m : ℝ) := by
        have := Nat.lt_floor_add_one (c * (n : ℝ)); linarith
      linarith
    exact_mod_cast this.le
  have hmn : m < n := by
    have hfl : (m : ℝ) ≤ c * (n : ℝ) := Nat.floor_le (by positivity)
    have hlt : c * (n : ℝ) < (n : ℝ) := by nlinarith
    exact_mod_cast hfl.trans_lt hlt
  have hstirl := choose_le_stirling_binEntropy hm1 hmn
  have hdiv_ge : c / 2 ≤ (m : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hm_ge
  have hdiv_le : (m : ℝ) / (n : ℝ) ≤ c := (div_le_iff₀ hn_pos).mpr (Nat.floor_le (by positivity))
  have hprod_ge : (c / 2) * (1 - c) ≤ ((m : ℝ) / n) * (1 - (m : ℝ) / n) :=
    mul_le_mul hdiv_ge (by linarith) (by linarith) (by positivity)
  have hsqrt_ge : Real.sqrt ((c / 2) * (1 - c)) ≤ Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n)) :=
    Real.sqrt_le_sqrt hprod_ge
  have hEnt_diff : (n : ℝ) * binEntropy ((m : ℝ) / n) ≤ binEntropy c * (n : ℝ) + M' := by
    have hrew : c + α n = (m : ℝ) / n := by dsimp [α, m]; ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs] at hMn
    have hle1 : binEntropy ((m : ℝ) / n) - binEntropy c ≤ M' * (1 / (n : ℝ)) := by
      calc
        binEntropy ((m : ℝ) / n) - binEntropy c ≤ |binEntropy ((m : ℝ) / n) - binEntropy c| :=
          le_abs_self _
        _ ≤ M * |α n| := hMn
        _ ≤ M' * |α n| := mul_le_mul_of_nonneg_right (le_max_left M 0) (abs_nonneg _)
        _ ≤ M' * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hαn hM'_nn
    have hmul := mul_le_mul_of_nonneg_left hle1 hn_pos.le
    rw [mul_sub, show (n : ℝ) * (M' * (1 / (n : ℝ))) = M' by field_simp [hn_pos.ne']] at hmul
    linarith
  have hrpow_le : (2 : ℝ) ^ ((n : ℝ) * binEntropy ((m : ℝ) / n)) ≤
      (2 : ℝ) ^ M' * (2 : ℝ) ^ (binEntropy c * (n : ℝ)) := by
    calc
      (2 : ℝ) ^ ((n : ℝ) * binEntropy ((m : ℝ) / n))
          ≤ (2 : ℝ) ^ (binEntropy c * (n : ℝ) + M') :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hEnt_diff
      _ = (2 : ℝ) ^ (binEntropy c * (n : ℝ)) * (2 : ℝ) ^ M' :=
            Real.rpow_add (by norm_num) _ _
      _ = (2 : ℝ) ^ M' * (2 : ℝ) ^ (binEntropy c * (n : ℝ)) := mul_comm _ _
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  calc
    (Nat.choose n m : ℝ)
        ≤ (Real.exp 1 / (2 * Real.pi)) /
            (Real.sqrt n * Real.sqrt (((m : ℝ) / n) * (1 - (m : ℝ) / n))) *
            (2 : ℝ) ^ ((n : ℝ) * binEntropy ((m : ℝ) / n)) := hstirl
    _ ≤ (Real.exp 1 / (2 * Real.pi)) /
          (Real.sqrt n * Real.sqrt ((c / 2) * (1 - c))) *
          ((2 : ℝ) ^ M' * (2 : ℝ) ^ (binEntropy c * (n : ℝ))) := by
        refine mul_le_mul ?_ hrpow_le (by positivity) (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg _))
    _ = (Real.exp 1 / (2 * Real.pi)) / Real.sqrt ((c / 2) * (1 - c)) * (2 : ℝ) ^ M' *
          ((2 : ℝ) ^ (binEntropy c * (n : ℝ)) / Real.sqrt n) := by ring

/-- **Lemma 11 (Hamming ball volume)**: for any constant `0 < c < 1/2`,
`V(n, ⌊c n⌋) = O(2^(H(c) n) / √n)`. -/
theorem lemma11_hammingBallVol_bigO {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (fun n : ℕ => (hammingBallVol n ⌊c * (n : ℝ)⌋₊ : ℝ)) =O[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (binEntropy c * (n : ℝ)) / Real.sqrt n) := by
  have hc_lt : c < 1 - 1 / ((2 : ℕ) : ℝ) := by norm_num; linarith
  obtain ⟨C, hCpos, hC⟩ := TauCeti.exists_binomLeTailProb_le_div_sqrt_mul_rpow
    (s := 2) (δ := c) le_rfl hc0 hc_lt
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have htail := hC n hn
  rw [TauCeti.binomLeTailProb_eq_hammingBallVolume_div (by omega) hc0.le (by linarith),
    ← hammingBallVol_eq_paperLib] at htail
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul := (div_le_iff₀ h2n_pos).mp htail
  have hrpow : (2 : ℝ) ^ (-(n : ℝ) * (1 - binEntropy c)) * (2 : ℝ) ^ n =
      (2 : ℝ) ^ (binEntropy c * (n : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num)]
    congr 1; ring
  rw [Nat.cast_ofNat, mul_assoc, hrpow] at hmul
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  linarith [show C / Real.sqrt n * (2 : ℝ) ^ (binEntropy c * (n : ℝ)) =
      C * ((2 : ℝ) ^ (binEntropy c * (n : ℝ)) / Real.sqrt n) by ring]

/-! ### Lemma 12: Hamming Ball Volume at `n / 2 - Θ(√(n log n))` -/

private lemma one_sub_binEntropy_le_sq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    1 - binEntropy (1 / 2 - δ) ≤ 4 * δ ^ 2 / Real.log 2 := by
  let g : ℝ → ℝ := fun t => 4 * t ^ 2 / Real.log 2 - (1 - binEntropy (1 / 2 - t))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivAt g ((8 * t - Real.log ((1 / 2 + t) / (1 / 2 - t))) / Real.log 2) t := by
    intro t ht
    have h1 : (1 / 2 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h2 : (1 / 2 : ℝ) - t ≠ 1 := by linarith [ht.1]
    have h3 : 0 < (1 / 2 : ℝ) - t := by linarith [ht.2]
    have h4 : 0 < (1 / 2 : ℝ) + t := by linarith [ht.1]
    have hH := Real.hasDerivAt_qaryEntropyBase 2 h1 h2
    have hcomp := hH.comp t ((hasDerivAt_id t).const_sub (1 / 2 : ℝ))
    have hsq : HasDerivAt (fun x : ℝ => 4 * x ^ 2 / Real.log 2) (8 * t / Real.log 2) t := by
      have h := (((hasDerivAt_pow 2 t).const_mul 4).div_const (Real.log 2))
      convert h using 1; ring
    have hg : HasDerivAt g (8 * t / Real.log 2 -
        (0 - ((Real.log ((2 : ℝ) - 1) + Real.log (1 - (1 / 2 - t)) - Real.log (1 / 2 - t)) /
          Real.log 2 * (-1)))) t :=
      hsq.sub ((hasDerivAt_const t (1 : ℝ)).sub hcomp)
    convert hg using 1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_add,
      show (1 : ℝ) - (1 / 2 - t) = 1 / 2 + t by ring, Real.log_div h4.ne' h3.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 4)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t ≤ 1 / 4 := (interior_subset ht).2
        have h3 : 0 < (1 / 2 : ℝ) - t := by linarith
        have hlog_le : Real.log ((1 / 2 + t) / (1 / 2 - t)) ≤ 8 * t := by
          rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ h3]
          have hexp : 1 + 8 * t ≤ Real.exp (8 * t) := by linarith [Real.add_one_le_exp (8 * t)]
          have hpoly : 1 / 2 + t ≤ (1 + 8 * t) * (1 / 2 - t) := by nlinarith
          exact hpoly.trans (mul_le_mul_of_nonneg_right hexp h3.le)
        exact div_nonneg (by linarith) hlog2_pos.le)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [sub_zero, binEntropy, Real.qaryEntropyBase_two_half]
    norm_num
  have hge := hmono ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

private lemma one_sub_binEntropy_ge_sq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    2 * δ ^ 2 / Real.log 2 ≤ 1 - binEntropy (1 / 2 - δ) := by
  let g : ℝ → ℝ := fun t => (1 - binEntropy (1 / 2 - t)) - 2 * t ^ 2 / Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt g ((Real.log ((1 / 2 + t) / (1 / 2 - t)) - 4 * t) / Real.log 2) t := by
    intro t ht
    have h1 : (1 / 2 : ℝ) - t ≠ 0 := by linarith [ht.2, hδ1]
    have h2 : (1 / 2 : ℝ) - t ≠ 1 := by linarith [ht.1]
    have h3 : 0 < (1 / 2 : ℝ) - t := by linarith [ht.2, hδ1]
    have h4 : 0 < (1 / 2 : ℝ) + t := by linarith [ht.1]
    have hH := Real.hasDerivAt_qaryEntropyBase 2 h1 h2
    have hcomp := hH.comp t ((hasDerivAt_id t).const_sub (1 / 2 : ℝ))
    have hsq : HasDerivAt (fun x : ℝ => 2 * x ^ 2 / Real.log 2) (4 * t / Real.log 2) t := by
      have h := (((hasDerivAt_pow 2 t).const_mul 2).div_const (Real.log 2))
      convert h using 1; ring
    have hg : HasDerivAt g ((0 - ((Real.log ((2 : ℝ) - 1) + Real.log (1 - (1 / 2 - t)) -
        Real.log (1 / 2 - t)) / Real.log 2 * (-1))) - 4 * t / Real.log 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hcomp).sub hsq
    convert hg using 1
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, zero_add,
      show (1 : ℝ) - (1 / 2 - t) = 1 / 2 + t by ring, Real.log_div h4.ne' h3.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have ht1 : t < 1 / 2 := lt_of_le_of_lt (interior_subset ht).2 hδ1
        have hlog_ge : 4 * t ≤ Real.log ((1 / 2 + t) / (1 / 2 - t)) := by
          let f : ℝ → ℝ := fun x => Real.log ((1 / 2 + x) / (1 / 2 - x)) - 4 * x
          have hfderiv : ∀ x ∈ Set.Icc (0 : ℝ) t,
              HasDerivAt f (1 / (1 / 4 - x ^ 2) - 4) x := by
            intro x hx
            have hx1 : 0 < 1 / 2 + x := by linarith [hx.1]
            have hx2 : 0 < 1 / 2 - x := by linarith [hx.2, ht1]
            have hx3 : (1 / 4 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
            have hd1 : HasDerivAt (fun y => Real.log (1 / 2 + y)) (1 / (1 / 2 + x)) x := by
              simpa using ((hasDerivAt_id x).const_add (1 / 2 : ℝ)).log hx1.ne'
            have hd2 : HasDerivAt (fun y => Real.log (1 / 2 - y)) (-1 / (1 / 2 - x)) x := by
              have h := ((hasDerivAt_id x).const_sub (1 / 2 : ℝ)).log hx2.ne'
              simpa [neg_div] using h
            have hEq : f =ᶠ[nhds x]
                (fun y => Real.log (1 / 2 + y) - Real.log (1 / 2 - y) - 4 * y) := by
              filter_upwards [eventually_gt_nhds (by linarith : -(1 / 2 : ℝ) < x),
                eventually_lt_nhds (by linarith : x < 1 / 2)] with y hy1 hy2
              dsimp [f]; rw [Real.log_div (by linarith) (by linarith)]
            have hd :=
              ((hd1.sub hd2).sub ((hasDerivAt_id x).const_mul 4)).congr_of_eventuallyEq hEq
            convert hd using 1
            have h12 : (1 / 2 + x) * (1 / 2 - x) = 1 / 4 - x ^ 2 := by ring
            have hsum : 1 / (1 / 2 + x) - -1 / (1 / 2 - x) = 1 / (1 / 4 - x ^ 2) := by
              rw [← h12, neg_div, sub_neg_eq_add, one_div_add_one_div hx1.ne' hx2.ne']
              have : (1 / 2 + x) + (1 / 2 - x) = 1 := by ring
              rw [this]
            linarith
          have hfmono : MonotoneOn f (Set.Icc 0 t) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
              (fun x hx => (hfderiv x hx).continuousAt.continuousWithinAt)
              (fun x hx => (hfderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
              (fun x hx => by
                rw [(hfderiv x (interior_subset hx)).deriv]
                have hx0 : 0 ≤ x := (interior_subset hx).1
                have hx1 : x < 1 / 2 := lt_of_le_of_lt (interior_subset hx).2 ht1
                have hpos : 0 < 1 / 4 - x ^ 2 := by nlinarith
                have hle : 4 * (1 / 4 - x ^ 2) ≤ 1 := by nlinarith
                have hge : 4 ≤ 1 / (1 / 4 - x ^ 2) := (le_div_iff₀ hpos).mpr hle
                linarith)
          have hf0 : f 0 = 0 := by dsimp [f]; norm_num
          have hge := hfmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
          rw [hf0] at hge; dsimp [f] at hge; linarith
        exact div_nonneg (by linarith) hlog2_pos.le)
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [sub_zero, binEntropy, Real.qaryEntropyBase_two_half]
    norm_num
  have hge := hmono ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  rw [hg0] at hge; dsimp [g] at hge; linarith

private lemma tendsto_sqrt_mul_log_div_self :
    Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp (h1.comp tendsto_natCast_atTop_atTop)
    simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.sqrt_div hlog_nn, Real.sqrt_mul hn_pos.le]
  field_simp [Real.sqrt_ne_zero'.mpr hn_pos]
  rw [Real.sq_sqrt hn_pos.le]

/-- **Lemma 12 (Lower bound)**: for any constant `C > 0`, there is an integer degree `d` such that
eventually `V(n, n / 2 - ⌊C √(n log n)⌋) ≥ 2^n / n^d`. -/
theorem lemma12_hammingBallVol_lower {C : ℝ} (hC : 0 < C) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ n / (n : ℝ) ^ d ≤
        (hammingBallVol n (n / 2 - ⌊C * Real.sqrt ((n : ℝ) * Real.log n)⌋₊) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let d : ℕ := ⌈16 * C ^ 2 / Real.log 2⌉₊ + 2
  refine ⟨d, ?_⟩
  have htend : Tendsto (fun n : ℕ => C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_sqrt_mul_log_div_self.const_mul C
  have hev_small := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hev_one : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
    have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hn)
    have hn_ge := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((1 / C) ^ 2)
    filter_upwards [hlog_ge, hn_ge] with n hlog hn
    have h1 : (1 / C) ^ 2 ≤ (n : ℝ) * Real.log n := by
      calc
        (1 / C) ^ 2 ≤ (n : ℝ) := hn
        _ = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * Real.log n := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    have h2 : 1 / C ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / C)]
      exact Real.sqrt_le_sqrt h1
    exact (div_le_iff₀ hC).mp h2 |>.trans_eq (mul_comm _ _)
  filter_upwards [hev_small, hev_one, eventually_ge_atTop 16] with n hsmall hone hn16
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : 1 ≤ n := by omega
  set t : ℕ := ⌊C * Real.sqrt ((n : ℝ) * Real.log n)⌋₊
  set r : ℕ := n / 2 - t
  have ht_le : (t : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := Nat.floor_le (by positivity)
  have ht_lt_half : t < n / 2 := by
    have h1 : (t : ℝ) < (n : ℝ) / 8 := by
      have hmul := (div_lt_iff₀ hn_pos).mp (by
        calc
          C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)
              = C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) := by ring
          _ < 1 / 8 := hsmall)
      linarith
    have h2 : (n / 2 : ℕ) * 2 + 1 ≥ n := by omega
    have h3 : ((n / 2 : ℕ) : ℝ) ≥ (n : ℝ) / 2 - 1 := by
      have : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast h2
      linarith
    have h4 : (n : ℝ) / 8 < (n : ℝ) / 2 - 1 := by
      have : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    exact_mod_cast h1.trans h4 |>.trans_le h3
  have hr_le : r ≤ n := by omega
  have hbase := TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume
    (q := 2) (n := n) (r := r) le_rfl hn1 hr_le
  rw [← hammingBallVol_eq_paperLib] at hbase
  set δ : ℝ := 1 / 2 - (r : ℝ) / (n : ℝ)
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    have hdiv : (r : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      have : r * 2 ≤ 1 * n := by omega
      exact_mod_cast this
    linarith
  have hδ_le_2t : δ ≤ 2 * C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ) := by
    have hr_ge : (n : ℝ) / 2 - 1 - (t : ℝ) ≤ (r : ℝ) := by
      have hsub : (r : ℝ) = ((n / 2 : ℕ) : ℝ) - (t : ℝ) := by
        dsimp [r]; rw [Nat.cast_sub ht_lt_half.le]
      have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have : n ≤ (n / 2) * 2 + 1 := by omega
        have : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast this
        linarith
      linarith
    dsimp [δ]
    have hmul : (1 / 2 - (r : ℝ) / (n : ℝ)) * (n : ℝ) ≤
        (2 * C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) * (n : ℝ) := by
      have h1 : (1 / 2 - (r : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 2 - (r : ℝ) := by
        field_simp [hn_pos.ne']
      have h2 : (2 * C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) * (n : ℝ) =
          2 * C * Real.sqrt ((n : ℝ) * Real.log n) := by field_simp [hn_pos.ne']
      rw [h1, h2]; linarith
    exact le_of_mul_le_mul_right hmul hn_pos
  have hδ1 : δ ≤ 1 / 4 := by
    calc
      δ ≤ 2 * (C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ))) := by
        have := hδ_le_2t; linarith [show 2 * C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ) =
          2 * (C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ))) by ring]
      _ ≤ 2 * (1 / 8) := by linarith
      _ = 1 / 4 := by norm_num
  have hEnt := one_sub_binEntropy_le_sq hδ0 hδ1
  have hr_eq : (r : ℝ) / (n : ℝ) = 1 / 2 - δ := by dsimp [δ]; ring
  have hsq_bound : (n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ))) ≤
      (16 * C ^ 2 / Real.log 2) * Real.log n := by
    rw [hr_eq]
    have hδsq : δ ^ 2 ≤ (2 * C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hδ0 hδ_le_2t 2
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsimp : (2 * C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) ^ 2 =
        4 * C ^ 2 * Real.log n / (n : ℝ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)]
      field_simp [hn_pos.ne']; ring
    calc
      (n : ℝ) * (1 - binEntropy (1 / 2 - δ))
          ≤ (n : ℝ) * (4 * δ ^ 2 / Real.log 2) := mul_le_mul_of_nonneg_left hEnt hn_pos.le
      _ ≤ (n : ℝ) * (4 * (4 * C ^ 2 * Real.log n / (n : ℝ)) / Real.log 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hn_pos.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hδsq.trans_eq hsimp) (by norm_num)) hlog2_pos.le
      _ = (16 * C ^ 2 / Real.log 2) * Real.log n := by
          field_simp [hn_pos.ne', hlog2_pos.ne']; ring
  have h2pow_lower :
      (2 : ℝ) ^ n / (n : ℝ) ^ (d - 2) ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hdm2 : 16 * C ^ 2 / Real.log 2 ≤ ((d - 2 : ℕ) : ℝ) := by
      rw [show d - 2 = ⌈16 * C ^ 2 / Real.log 2⌉₊ by dsimp [d]; omega]
      exact Nat.le_ceil _
    have hexp_le : (n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ))) * Real.log 2 ≤
        ((d - 2 : ℕ) : ℝ) * Real.log n := by
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [log_two_lt_three_fourths]
      have h1mH : 0 ≤ 1 - binEntropy ((r : ℝ) / (n : ℝ)) := by
        have hle1 : Real.qaryEntropyBase 2 ((r : ℝ) / (n : ℝ)) ≤ 1 :=
          Real.qaryEntropyBase_le_one (q := 2) le_rfl (by positivity)
            ((div_le_one hn_pos).mpr (by exact_mod_cast hr_le))
        linarith
      calc
        (n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ))) * Real.log 2
            ≤ (n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ))) * 1 :=
              mul_le_mul_of_nonneg_left hlog2_le1 (mul_nonneg hn_pos.le h1mH)
        _ = (n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ))) := mul_one _
        _ ≤ (16 * C ^ 2 / Real.log 2) * Real.log n := hsq_bound
        _ ≤ ((d - 2 : ℕ) : ℝ) * Real.log n := mul_le_mul_of_nonneg_right hdm2 hlog_nn
    have hrpow_le : (2 : ℝ) ^ ((n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ)))) ≤
        (n : ℝ) ^ (d - 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        show (n : ℝ) ^ (d - 2) = Real.exp (((d - 2 : ℕ) : ℝ) * Real.log n) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [div_le_iff₀ (by positivity)]
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) *
          (2 : ℝ) ^ ((n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ)))) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) * (n : ℝ) ^ (d - 2) :=
        mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  have hn_plus_le : ((n : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    nlinarith
  have hd_eq : (n : ℝ) ^ d = (n : ℝ) ^ (d - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add, show d - 2 + 2 = d by dsimp [d]; omega]
  calc
    (2 : ℝ) ^ n / (n : ℝ) ^ d
        = ((2 : ℝ) ^ n / (n : ℝ) ^ (d - 2)) / (n : ℝ) ^ 2 := by rw [hd_eq, div_div]
    _ ≤ ((2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ)))) / ((n : ℝ) + 1) :=
        div_le_div₀ (by positivity) h2pow_lower (by positivity) hn_plus_le
    _ ≤ (hammingBallVol n r : ℝ) := hbase

/-- **Lemma 12 (Upper bound)**: for any constant `C > 0`, there exists `α > 0` such that
eventually `V(n, n / 2 - ⌊C √(n log n)⌋) ≤ 2^n / n^α`. -/
theorem lemma12_hammingBallVol_upper {C : ℝ} (hC : 0 < C) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop,
      (hammingBallVol n (n / 2 - ⌊C * Real.sqrt ((n : ℝ) * Real.log n)⌋₊) : ℝ) ≤
        (2 : ℝ) ^ n / (n : ℝ) ^ α := by
  refine ⟨C ^ 2 / 2, by positivity, ?_⟩
  have htend : Tendsto (fun n : ℕ => C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)))
      atTop (nhds 0) := by
    simpa using tendsto_sqrt_mul_log_div_self.const_mul C
  have hev_small := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hev_big : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := by
    have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.exp 1)] with n hn
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hn)
    have hn_ge := tendsto_natCast_atTop_atTop.eventually_ge_atTop ((2 / C) ^ 2)
    filter_upwards [hlog_ge, hn_ge] with n hlog hn
    have h1 : (2 / C) ^ 2 ≤ (n : ℝ) * Real.log n :=
      hn.trans (by simpa using mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n))
    have h2 : 2 / C ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / C)]; exact Real.sqrt_le_sqrt h1
    exact (div_le_iff₀ hC).mp h2 |>.trans_eq (mul_comm _ _)
  filter_upwards [hev_small, hev_big, eventually_ge_atTop 16] with n hsmall hbig hn16
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : 1 ≤ n := by omega
  set t : ℕ := ⌊C * Real.sqrt ((n : ℝ) * Real.log n)⌋₊
  set r : ℕ := n / 2 - t
  have ht_ge : C * Real.sqrt ((n : ℝ) * Real.log n) / 2 ≤ (t : ℝ) := by
    have := Nat.lt_floor_add_one (C * Real.sqrt ((n : ℝ) * Real.log n)); linarith
  have ht_le : (t : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log n) := Nat.floor_le (by positivity)
  have ht_lt_half : t < n / 2 := by
    have h1 : (t : ℝ) < (n : ℝ) / 4 := by
      have hmul := (div_lt_iff₀ hn_pos).mp (by
        calc
          C * Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)
              = C * (Real.sqrt ((n : ℝ) * Real.log n) / (n : ℝ)) := by ring
          _ < 1 / 4 := hsmall)
      linarith
    have h3 : ((n / 2 : ℕ) : ℝ) ≥ (n : ℝ) / 2 - 1 := by
      have : n ≤ (n / 2) * 2 + 1 := by omega
      have : (n : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast this
      linarith
    have h4 : (n : ℝ) / 4 < (n : ℝ) / 2 - 1 := by
      have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16
      linarith
    exact_mod_cast h1.trans h4 |>.trans_le h3
  have hr_half : (r : ℝ) / (n : ℝ) ≤ 1 - 1 / ((2 : ℕ) : ℝ) := by
    norm_num; rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have h2r : r * 2 ≤ 1 * n := by omega
    exact_mod_cast h2r
  have hup := TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase
    (q := 2) (n := n) (r := r) le_rfl hn1 hr_half
  rw [← hammingBallVol_eq_paperLib] at hup
  set δ : ℝ := 1 / 2 - (r : ℝ) / (n : ℝ)
  have hδ_ge : C * Real.sqrt ((n : ℝ) * Real.log n) / (2 * (n : ℝ)) ≤ δ := by
    have hr_le : (r : ℝ) ≤ (n : ℝ) / 2 - (t : ℝ) := by
      have hsub : (r : ℝ) = ((n / 2 : ℕ) : ℝ) - (t : ℝ) := by
        dsimp [r]; rw [Nat.cast_sub ht_lt_half.le]
      have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have : (n / 2) * 2 ≤ n := by omega
        have : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      linarith
    dsimp [δ]
    have hmul : (C * Real.sqrt ((n : ℝ) * Real.log n) / (2 * (n : ℝ))) * (n : ℝ) ≤
        (1 / 2 - (r : ℝ) / (n : ℝ)) * (n : ℝ) := by
      have h1 : (C * Real.sqrt ((n : ℝ) * Real.log n) / (2 * (n : ℝ))) * (n : ℝ) =
          C * Real.sqrt ((n : ℝ) * Real.log n) / 2 := by field_simp [hn_pos.ne']
      have h2 : (1 / 2 - (r : ℝ) / (n : ℝ)) * (n : ℝ) = (n : ℝ) / 2 - (r : ℝ) := by
        field_simp [hn_pos.ne']
      rw [h1, h2]; linarith
    exact le_of_mul_le_mul_right hmul hn_pos
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_ge
  have hδ1 : δ < 1 / 2 := by
    dsimp [δ]
    have hr_pos : 0 < r := by omega
    have : 0 < (r : ℝ) / (n : ℝ) := by positivity
    linarith
  have hEnt := one_sub_binEntropy_ge_sq hδ0 hδ1
  have hr_eq : (r : ℝ) / (n : ℝ) = 1 / 2 - δ := by dsimp [δ]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hexp_ge : (C ^ 2 / 2) * Real.log n ≤
      (n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ))) * Real.log 2 := by
    rw [hr_eq]
    have hδsq : (C * Real.sqrt ((n : ℝ) * Real.log n) / (2 * (n : ℝ))) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hδ_ge 2
    have hsimp : (C * Real.sqrt ((n : ℝ) * Real.log n) / (2 * (n : ℝ))) ^ 2 =
        C ^ 2 * Real.log n / (4 * (n : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_nn)]
      field_simp [hn_pos.ne']; ring
    calc
      (C ^ 2 / 2) * Real.log n
          = (n : ℝ) * (2 * (C ^ 2 * Real.log n / (4 * (n : ℝ))) / Real.log 2) * Real.log 2 := by
            field_simp [hn_pos.ne', hlog2_pos.ne']; ring
      _ ≤ (n : ℝ) * (2 * δ ^ 2 / Real.log 2) * Real.log 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn_pos.le) hlog2_pos.le
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsimp ▸ hδsq) (by norm_num)) hlog2_pos.le
      _ ≤ (n : ℝ) * (1 - binEntropy (1 / 2 - δ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEnt hn_pos.le) hlog2_pos.le
  refine hup.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hpow_ge : (n : ℝ) ^ (C ^ 2 / 2) ≤
      (2 : ℝ) ^ ((n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ)))) := by
    rw [Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) * (n : ℝ) ^ (C ^ 2 / 2)
        ≤ (2 : ℝ) ^ ((n : ℝ) * binEntropy ((r : ℝ) / (n : ℝ))) *
            (2 : ℝ) ^ ((n : ℝ) * (1 - binEntropy ((r : ℝ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    _ = (2 : ℝ) ^ n := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
          congr 1; ring

end Papers.lipics_icalp_2024_116
