module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonseok Choi, Jongmin Kim, Jung Ho Ahn,
   "Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures",
   arXiv:2407.13055, https://arxiv.org/abs/2407.13055, DOI:
   https://doi.org/10.1145/3760250.3762223. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_13055.CkksRns
public import Papers.arxiv_2407_13055.KernelFusion
public import Papers.arxiv_2407_13055.NttAutomorphism
public import Papers.arxiv_2407_13055.PrimeSystem2530
public import Papers.arxiv_2407_13055.SignedMontgomery
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Unconditional Non-Degenerate Joint Witnesses

This module provides concrete, unconditional, intended-domain joint non-vacuity witnesses for
all headline theorems in `Papers.arxiv_2407_13055`, verifying simultaneously:

1. Concrete 32-bit NTT-friendly `Pr~25` and `Pr~30` primes for Cheddar's target ring degree
   `N = 2^16` (`q < 2^31`, `q ≡ 1 (mod 2 * 2^16)`, signed Montgomery inverses `m ∈ [-2^31, 2^31)`),
   certified via Lucas primality (`lucas_primality`).
2. A full non-degenerate `N = 4` two-limb-to-two-limb RNS/NTT/ModSwitch/Automorphism/SMR/
   Lazy-BConv/Fusion instance on distinct odd NTT primes `q = ![17, 41]`, `p = ![73, 89]`
   with explicit primitive 8th roots of unity, hardware `Int64`/`Int32` SMR execution, and a
   10-element lazy-BConv accumulation exercising both the 8-product initial batch and the
   `±2^32 * p` range-adjustment + 4-product loop.
3. A concrete level `3 → 2` scale-divergence witness inhabiting
   `scale_divergence_within_tenth_bit` with `Δ' ∈ [2^39.9, 2^40.1]`.
-/

public section

namespace Papers.arxiv_2407_13055

open Cslib

/-! ### Fast modular exponentiation and Lucas primality helper -/

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then
      1 % m
    else
      let half := powModFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * a) % m

private theorem powModFuel_lt (fuel a e : ℕ) {m : ℕ} (hm : 0 < m) :
    powModFuel fuel a e m < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    unfold powModFuel
    split_ifs <;> exact Nat.mod_lt _ hm

private theorem powModFuel_cast :
    ∀ (fuel a e m : ℕ), e < 2 ^ fuel → (powModFuel fuel a e m : ZMod m) = (a : ZMod m) ^ e
  | 0, a, e, m, he => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | fuel + 1, a, e, m, he => by
    unfold powModFuel
    split_ifs with h0 heven
    · subst h0
      simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ'] at he
        omega
      have hih := powModFuel_cast fuel a (e / 2) m hhalf
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add]
      congr 1
      omega
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ'] at he
        omega
      have hih := powModFuel_cast fuel a (e / 2) m hhalf
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih, ← pow_add, ← pow_succ]
      congr 1
      omega

private theorem mem_of_prime_dvd_list_prod {q : ℕ} (hq : Nat.Prime q) :
    ∀ {fs : List ℕ}, (∀ r ∈ fs, Nat.Prime r) → q ∣ fs.prod → q ∈ fs
  | [], _, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.le_of_dvd (by decide) hdvd) (by have := hq.two_le; omega)
  | r :: rs, hfs, hdvd => by
    simp only [List.prod_cons] at hdvd
    rcases hq.dvd_mul.1 hdvd with hr | hrs
    · have hprime_r : Nat.Prime r := hfs r (by simp)
      rcases hprime_r.eq_one_or_self_of_dvd q hr with h1 | hEq
      · exact absurd h1 hq.ne_one
      · simp [hEq]
    · exact List.mem_cons_of_mem r
        (mem_of_prime_dvd_list_prod hq (fun x hx ↦ hfs x (List.mem_cons_of_mem r hx)) hrs)

private theorem prime_of_lucas {p a : ℕ} (hp : 1 < p) (hplt : p - 1 < 2 ^ 32)
    (fs : List ℕ) (k : ℕ)
    (hprod : p - 1 = 2 ^ k * fs.prod)
    (hfs : ∀ r ∈ fs, Nat.Prime r)
    (hpow1 : powModFuel 32 a (p - 1) p = 1)
    (hpow2 : k = 0 ∨ powModFuel 32 a ((p - 1) / 2) p ≠ 1)
    (hpowNe : ∀ r ∈ fs, powModFuel 32 a ((p - 1) / r) p ≠ 1) :
    Nat.Prime p := by
  have hpPos : 0 < p := by omega
  have : NeZero p := ⟨hpPos.ne'⟩
  have : Fact (1 < p) := ⟨hp⟩
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← powModFuel_cast 32 a (p - 1) p hplt, hpow1, Nat.cast_one]
  · intro q hq hdvd
    have hdivlt : (p - 1) / q < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hplt
    rw [← powModFuel_cast 32 a ((p - 1) / q) p hdivlt]
    intro hEq
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (powModFuel_lt 32 a _ hpPos), ZMod.val_one] at hval
    have hdvd' : q ∣ 2 ^ k * fs.prod := hprod ▸ hdvd
    rcases hq.dvd_mul.1 hdvd' with h2 | hfsDvd
    · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h2)
      subst hq2
      rcases hpow2 with rfl | hne2
      · simp only [pow_zero] at h2
        exact absurd (Nat.le_of_dvd (by decide) h2) (by decide)
      · exact hne2 hval
    · exact hpowNe q (mem_of_prime_dvd_list_prod hq hfs hfsDvd) hval

/-! ### Concrete joint witnesses -/

/-- Concrete 32-bit NTT-friendly `Pr~25` and `Pr~30` primes for Cheddar's target ring degree
`N = 2^16` (`main.tex:371, 466, 546`): four distinct `Pr~25` terminal primes and three distinct
`Pr~30` main primes, all prime, strictly below `2^31`, congruent to `1 (mod 2 * 2^16)`, and
paired with valid signed 32-bit Montgomery inverses `m ∈ [-2^31, 2^31)`. -/
theorem witness_32bit_ntt_primes_N65536 :
    let τ : Fin 4 → ℕ := ![28311553, 29884417, 35389441, 38535169]
    let q : Fin 3 → ℕ := ![1073479681, 1073872897, 1074266113]
    let mτ : Fin 4 → ℤ := ![-28311551, -29884415, -35389439, -38535167]
    let mq : Fin 3 → ℤ := ![-1073479679, -1073872895, -1074266111]
    (∀ i, Nat.Prime (τ i) ∧ τ i < 2 ^ 31 ∧ τ i ≡ 1 [MOD 2 * 2 ^ 16]) ∧
    (∀ j, Nat.Prime (q j) ∧ q j < 2 ^ 31 ∧ q j ≡ 1 [MOD 2 * 2 ^ 16]) ∧
    PairwiseCoprime τ ∧
    PairwiseCoprime q ∧
    (∀ i, -2 ^ 31 ≤ mτ i ∧ mτ i < 2 ^ 31 ∧ (τ i : ℤ) * mτ i ≡ 1 [ZMOD 2 ^ 32]) ∧
    (∀ j, -2 ^ 31 ≤ mq j ∧ mq j < 2 ^ 31 ∧ (q j : ℤ) * mq j ≡ 1 [ZMOD 2 ^ 32]) := by
  intro τ q mτ mq
  have hpτ0 : Nat.Prime 28311553 :=
    prime_of_lucas (a := 5) (by decide) (by decide) [3, 3, 3] 20 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> decide)
  have hpτ1 : Nat.Prime 29884417 :=
    prime_of_lucas (a := 5) (by decide) (by decide) [3, 19] 19 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide)
  have hpτ2 : Nat.Prime 35389441 :=
    prime_of_lucas (a := 7) (by decide) (by decide) [3, 3, 3, 5] 18 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl <;> decide)
  have hpτ3 : Nat.Prime 38535169 :=
    prime_of_lucas (a := 11) (by decide) (by decide) [3, 7, 7] 18 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> decide)
  have hpq0 : Nat.Prime 1073479681 :=
    prime_of_lucas (a := 11) (by decide) (by decide) [3, 3, 5, 7, 13] 18 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hpq1 : Nat.Prime 1073872897 :=
    prime_of_lucas (a := 7) (by decide) (by decide) [3, 2731] 17 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide)
  have hpq2 : Nat.Prime 1074266113 :=
    prime_of_lucas (a := 5) (by decide) (by decide) [3, 683] 19 (by decide)
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> norm_num)
      rfl (Or.inr (by decide))
      (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide)
  have hτ : ∀ i, Nat.Prime (τ i) ∧ τ i < 2 ^ 31 ∧ τ i ≡ 1 [MOD 2 * 2 ^ 16] := by
    intro i
    fin_cases i
    · exact ⟨hpτ0, by decide, by decide⟩
    · exact ⟨hpτ1, by decide, by decide⟩
    · exact ⟨hpτ2, by decide, by decide⟩
    · exact ⟨hpτ3, by decide, by decide⟩
  have hq : ∀ j, Nat.Prime (q j) ∧ q j < 2 ^ 31 ∧ q j ≡ 1 [MOD 2 * 2 ^ 16] := by
    intro j
    fin_cases j
    · exact ⟨hpq0, by decide, by decide⟩
    · exact ⟨hpq1, by decide, by decide⟩
    · exact ⟨hpq2, by decide, by decide⟩
  have hτInj : Function.Injective τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hqInj : Function.Injective q := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  refine ⟨hτ, hq, pairwiseCoprime_of_prime_injective (fun i ↦ (hτ i).1) hτInj,
    pairwiseCoprime_of_prime_injective (fun j ↦ (hq j).1) hqInj, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro j
    fin_cases j <;> decide

/-- Full non-degenerate joint non-vacuity witness on `N = 4` with distinct odd NTT primes
`q = ![17, 41]` and `p = ![73, 89]` (`all ≡ 1 [MOD 8]`, `< 2^31`, pairwise coprime), explicit
primitive 8th roots of unity `ψq = ![2, 3]`, `ψp = ![10, 12]`, hardware `Int64`/`Int32` SMR
execution, and a 10-element lazy-BConv accumulation exercising both the 8-term initial batch and
the `±2^32 * p` range-adjustment + 4-term loop. -/
theorem witness_full_pipeline_N4 :
    let q : Fin 2 → ℕ := ![17, 41]
    let p : Fin 2 → ℕ := ![73, 89]
    let ψq : ∀ j : Fin 2, ZMod (q j) := fun j ↦
      match j with
      | ⟨0, _⟩ => (2 : ZMod 17)
      | ⟨1, _⟩ => (3 : ZMod 41)
    let invNq : ∀ j : Fin 2, ZMod (q j) := fun j ↦
      match j with
      | ⟨0, _⟩ => (13 : ZMod 17)
      | ⟨1, _⟩ => (31 : ZMod 41)
    let ψp : ∀ i : Fin 2, ZMod (p i) := fun i ↦
      match i with
      | ⟨0, _⟩ => (10 : ZMod 73)
      | ⟨1, _⟩ => (12 : ZMod 89)
    let invNp : ∀ i : Fin 2, ZMod (p i) := fun i ↦
      match i with
      | ⟨0, _⟩ => (55 : ZMod 73)
      | ⟨1, _⟩ => (67 : ZMod 89)
    let terms : List ℤ := [100, -200, 300, -400, 500, -600, 700, -800, 900, -350]
    let xHw : Int64 := Int64.ofInt (17 * 100000 + 42)
    let qHw : Int32 := Int32.ofInt 17
    let mHw : Int32 := Int32.ofInt (-252645135)
    PairwiseCoprime q ∧
    PairwiseCoprime p ∧
    Nat.Coprime 5 (2 * 4) ∧
    (∀ j, ψq j ^ 4 = -1 ∧ IsPrincipalRoot (ψq j ^ 2) 4 ∧ invNq j * (4 : ZMod (q j)) = 1) ∧
    (∀ i, ψp i ^ 4 = -1 ∧ IsPrincipalRoot (ψp i ^ 2) 4 ∧ invNp i * (4 : ZMod (p i)) = 1) ∧
    (smr32Hw xHw qHw mHw).toInt = smr32 xHw.toInt qHw.toInt mHw.toInt ∧
    (-73 < lazyBConvSmr 73 (-941362695) terms ∧ lazyBConvSmr 73 (-941362695) terms < 73) ∧
    lazyBConvSmr 73 (-941362695) terms * 2 ^ 32 ≡ terms.sum [ZMOD 73] := by
  intro q p ψq invNq ψp invNp terms xHw qHw mHw
  have hqPrime : ∀ j, Nat.Prime (q j) := by
    intro j
    fin_cases j <;> norm_num [q]
  have hpPrime : ∀ i, Nat.Prime (p i) := by
    intro i
    fin_cases i <;> norm_num [p]
  have hqInj : Function.Injective q := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hpInj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  have hcopq : PairwiseCoprime q := pairwiseCoprime_of_prime_injective hqPrime hqInj
  have hcopp : PairwiseCoprime p := pairwiseCoprime_of_prime_injective hpPrime hpInj
  have h5 : Nat.Coprime 5 (2 * 4) := by decide
  have hqRoot :
      ∀ j, ψq j ^ 4 = -1 ∧ IsPrincipalRoot (ψq j ^ 2) 4 ∧ invNq j * (4 : ZMod (q j)) = 1 := by
    intro j
    fin_cases j
    · refine ⟨by decide, ?_, by decide⟩
      exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one (k := 1) (by decide)
    · refine ⟨by decide, ?_, by decide⟩
      exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one (k := 1) (by decide)
  have hpRoot :
      ∀ i, ψp i ^ 4 = -1 ∧ IsPrincipalRoot (ψp i ^ 2) 4 ∧ invNp i * (4 : ZMod (p i)) = 1 := by
    intro i
    fin_cases i
    · refine ⟨by decide, ?_, by decide⟩
      exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one (k := 1) (by decide)
    · refine ⟨by decide, ?_, by decide⟩
      exact IsPrincipalRoot.of_pow_two_pow_eq_neg_one (k := 1) (by decide)
  have hHw : (smr32Hw xHw qHw mHw).toInt = smr32 xHw.toInt qHw.toInt mHw.toInt := by
    apply smr32Hw_toInt_eq_smr32 <;> decide
  have hmem : ∀ x ∈ terms, |x| < 2 ^ 29 * (73 : ℤ) := by
    intro x hx
    simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hlazy := lazyBConvSmr_correct (p := 73) (m := -941362695)
    (by decide) (by decide) (by decide) terms hmem
  exact ⟨hcopq, hcopp, h5, hqRoot, hpRoot, hHw, hlazy.1, hlazy.2⟩

/-- Concrete non-degenerate witness for `scale_divergence_within_tenth_bit` (`main.tex:552`)
on a level `3 → 2` transition (discarding `d = 3` `Pr~30` primes and adding `a = 2` `Pr~25`
primes with `ε = 1/100 ≤ 1/60`), showing `Δ' ∈ [2^39.9, 2^40.1]`. -/
theorem witness_scale_divergence_2530 :
    let qDrop : Fin 3 → ℝ := fun _ ↦ (2 : ℝ) ^ ((30 : ℝ) + 1 / 100)
    let qAdd : Fin 2 → ℝ := fun _ ↦ (2 : ℝ) ^ ((25 : ℝ) - 1 / 100)
    let Q : ℝ := ∏ i : Fin 3, qDrop i
    let Q' : ℝ := ∏ j : Fin 2, qAdd j
    (2 : ℝ) ^ (39.9 : ℝ) ≤ rescaledScale ((2 : ℝ) ^ (40 : ℝ)) Q Q' ∧
      rescaledScale ((2 : ℝ) ^ (40 : ℝ)) Q Q' ≤ (2 : ℝ) ^ (40.1 : ℝ) := by
  intro qDrop qAdd Q Q'
  refine scale_divergence_within_tenth_bit (d := 3) (a := 2)
    (qDrop := qDrop) (qAdd := qAdd) (bDrop := 30) (bAdd := 25) (ε := 1 / 100)
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num) rfl
  · intro _
    have h2ge : (1 : ℝ) ≤ 2 := by norm_num
    exact ⟨Real.rpow_le_rpow_of_exponent_le h2ge (by norm_num), le_refl _⟩
  · intro _
    have h2ge : (1 : ℝ) ≤ 2 := by norm_num
    exact ⟨le_refl _, Real.rpow_le_rpow_of_exponent_le h2ge (by norm_num)⟩

end Papers.arxiv_2407_13055
