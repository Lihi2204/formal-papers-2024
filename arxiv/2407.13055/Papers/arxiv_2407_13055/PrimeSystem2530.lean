module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonseok Choi, Jongmin Kim, Jung Ho Ahn,
   "Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures",
   arXiv:2407.13055, https://arxiv.org/abs/2407.13055, DOI:
   https://doi.org/10.1145/3760250.3762223. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2407_13055.CkksRns
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 32-bit RNS Prime Scarcity, 25-30 Prime System, and Inverted-Terminal Data Layout

This module formalizes Section 3 (Table 2, Sections 3.1--3.3) of
Wonseok Choi, Jongmin Kim, and Jung Ho Ahn,
*Cheddar: A Swift Fully Homomorphic Encryption Library Designed for GPU Architectures*
(`arXiv:2407.13055`, `main.tex`).

## Main definitions

* `Papers.arxiv_2407_13055.tauCount40`, `qCount40`, `bitWidth2530`:
  non-bootstrapping level counts and bit-width of the 25-30 prime system for `Δ ≃ 2^40`
  (Table 2, `main.tex:522-558`).
* `Papers.arxiv_2407_13055.fullTauCount`, `fullQCount`, `levelModulus`:
  full level schedule combining the 25-30 rescaling cycle with double rescaling for
  bootstrapping levels (`main.tex:561-572`, Table 2).
* `Papers.arxiv_2407_13055.invertedTerminalLayout`:
  inverted-terminal limb ordering `[τ_{t-1}, ..., τ_0, q_0, ..., q_{m-1}]` (`main.tex:574-584`).

## Main results

* `Papers.arxiv_2407_13055.ntt_prime_lt_two_pow_twenty_unique`,
  `prime_786433`, `card_ntt_primes_lt_two_pow_twenty`:
  exact proof that `786433` is the unique prime `< 2^20` satisfying `q ≡ 1 (mod 2 * 2^16)`
  (`main.tex:490`).
* `Papers.arxiv_2407_13055.bitWidth_40`, `bitWidth_40_step`, `tauCount40_le_four`,
  `rescaling_cycle_40`, `table2_nonboot_exact`:
  exact 3-period rescaling cycle for `Δ ≃ 2^40` using at most 4 terminal primes.
* `Papers.arxiv_2407_13055.exists_schedule_le_five_terminal`:
  existence of 25-30 rescaling cycles using `≤ 5` terminal primes for every power-of-`2^5`
  scale `δ ∈ {30, 35, 40, 45, 50}` (`main.tex:550`).
* `Papers.arxiv_2407_13055.rescaledScale_bounds_of_prime_deviation`,
  `scale_divergence_within_tenth_bit`:
  scale divergence bound showing `Δ' ∈ [2^39.9, 2^40.1]` when primes lie within `±1/60` bits
  of `2^25` and `2^30` (`main.tex:552`).
* `Papers.arxiv_2407_13055.table2_boot_exact`, `zero_modulus_gap`,
  `evk_modulus_divisibility`:
  bootstrapping double rescaling eliminates the modulus gap (`Q_max = Q_{L_top}`) and makes a
  single top-level evaluation key divisible by every level modulus (`main.tex:561-570`).
* `Papers.arxiv_2407_13055.invertedTerminalLayout_eq_slice`,
  `invertedTerminalLayout_getElem`:
  contiguous memory-slice property and constant cross-level offset of the inverted-terminal
  data layout (`main.tex:574-584`).
-/

public section

namespace Papers.arxiv_2407_13055

/-! ### Section 3.1: Prime scarcity for double rescaling at `N = 2^16` -/

/-- `786433` is a prime smaller than `2^20` satisfying the NTT condition `q ≡ 1 (mod 2 * 2^16)`
(`main.tex:490`). -/
theorem prime_786433 :
    Nat.Prime 786433 ∧ 786433 < 2 ^ 20 ∧ 786433 ≡ 1 [MOD 2 * 2 ^ 16] := by
  refine ⟨by norm_num, by norm_num, by decide⟩

/-- Uniqueness of the NTT prime below `2^20` for `N = 2^16` (`main.tex:490`):
every prime `q < 2^20` with `q ≡ 1 [MOD 2 * 2^16]` equals `786433`. -/
theorem ntt_prime_lt_two_pow_twenty_unique {q : ℕ} (hp : Nat.Prime q) (hlt : q < 2 ^ 20)
    (hmod : q ≡ 1 [MOD 2 * 2 ^ 16]) :
    q = 786433 := by
  have hrem : q % 131072 = 1 := by
    simpa [Nat.ModEq] using hmod
  have hdiv : q = 131072 * (q / 131072) + 1 := by
    have := Nat.div_add_mod q 131072
    omega
  set k := q / 131072
  have hk : k < 8 := by omega
  interval_cases k
  · have hq : q = 1 := by omega
    rw [hq] at hp
    exact absurd hp Nat.not_prime_one
  · have hq : q = 131073 := by omega
    rw [hq] at hp
    exact absurd hp (by norm_num)
  · have hq : q = 262145 := by omega
    rw [hq] at hp
    exact absurd hp (by norm_num)
  · have hq : q = 393217 := by omega
    rw [hq] at hp
    exact absurd hp (by norm_num)
  · have hq : q = 524289 := by omega
    rw [hq] at hp
    exact absurd hp (by norm_num)
  · have hq : q = 655361 := by omega
    rw [hq] at hp
    exact absurd hp (by norm_num)
  · omega
  · have hq : q = 917505 := by omega
    rw [hq] at hp
    exact absurd hp (by norm_num)

/-- Exactly one prime below `2^20` satisfies Eq. (3) (`q ≡ 1 (mod 2N)`) for `N = 2^16`
(`main.tex:490`). -/
theorem card_ntt_primes_lt_two_pow_twenty :
    ((Finset.range (2 ^ 20)).filter fun q ↦ Nat.Prime q ∧ q ≡ 1 [MOD 2 * 2 ^ 16]).card = 1 := by
  classical
  have hset :
      ((Finset.range (2 ^ 20)).filter fun q ↦ Nat.Prime q ∧ q ≡ 1 [MOD 2 * 2 ^ 16]) =
        {786433} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hp, hmod⟩
      exact ntt_prime_lt_two_pow_twenty_unique hp hlt hmod
    · rintro rfl
      exact ⟨prime_786433.2.1, prime_786433.1, prime_786433.2.2⟩
  rw [hset, Finset.card_singleton]

/-! ### Section 3.2: 25-30 Prime System and Rescaling Cycles -/

/-- Nominal bit-width `25 * t + 30 * m` of a level using `t` terminal `Pr~25` primes and
`m` main `Pr~30` primes (`main.tex:527-536`). -/
def bitWidth2530 (t m : ℕ) : ℕ :=
  25 * t + 30 * m

/-- Number of `Pr~25` terminal primes at non-bootstrapping level `ℓ` in the 25-30 prime system
for `Δ ≃ 2^40` (Table 2, `main.tex:531, 549`). -/
def tauCount40 (ℓ : ℕ) : ℕ :=
  match ℓ % 3 with
  | 0 => 2
  | 1 => 0
  | _ => 4

/-- Number of `Pr~30` main primes at non-bootstrapping level `ℓ` in the 25-30 prime system
for `Δ ≃ 2^40` (Table 2, `main.tex:532, 549`). -/
def qCount40 (ℓ : ℕ) : ℕ :=
  match ℓ % 3 with
  | 0 => 4 * (ℓ / 3)
  | 1 => 4 * (ℓ / 3) + 3
  | _ => 4 * (ℓ / 3) + 1

/-- Exact nominal bit-width `log₂ Q_ℓ = 50 + 40 * ℓ` at every non-bootstrapping level `ℓ`
(Table 2, `main.tex:534`). -/
theorem bitWidth_40 (ℓ : ℕ) :
    bitWidth2530 (tauCount40 ℓ) (qCount40 ℓ) = 50 + 40 * ℓ := by
  unfold bitWidth2530 tauCount40 qCount40
  have hmod : ℓ % 3 = 0 ∨ ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h] <;> omega

/-- Each rescaling step in the `Δ ≃ 2^40` 25-30 prime system changes the nominal modulus
bit-width by exactly `40` bits (`main.tex:549`). -/
theorem bitWidth_40_step (ℓ : ℕ) :
    bitWidth2530 (tauCount40 (ℓ + 1)) (qCount40 (ℓ + 1)) =
      bitWidth2530 (tauCount40 ℓ) (qCount40 ℓ) + 40 := by
  rw [bitWidth_40, bitWidth_40]
  ring

/-- The `Δ ≃ 2^40` 25-30 prime system uses at most 4 terminal `Pr~25` primes at every level
(`main.tex:549-550`). -/
theorem tauCount40_le_four (ℓ : ℕ) : tauCount40 ℓ ≤ 4 := by
  unfold tauCount40
  have hmod : ℓ % 3 = 0 ∨ ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h] <;> omega

/-- Exact 3-step rescaling cycle characterization (`main.tex:549`):
rescaling `ℓ + 1 → ℓ` either discards 3 `Pr~30` and adds 2 `Pr~25` (`ℓ % 3 ∈ {0, 2}`),
or discards 4 `Pr~25` and adds 2 `Pr~30` (`ℓ % 3 = 1`). -/
theorem rescaling_cycle_40 (ℓ : ℕ) :
    (ℓ % 3 = 0 → tauCount40 ℓ = tauCount40 (ℓ + 1) + 2 ∧ qCount40 (ℓ + 1) = qCount40 ℓ + 3) ∧
    (ℓ % 3 = 1 → tauCount40 (ℓ + 1) = tauCount40 ℓ + 4 ∧ qCount40 ℓ = qCount40 (ℓ + 1) + 2) ∧
    (ℓ % 3 = 2 → tauCount40 ℓ = tauCount40 (ℓ + 1) + 2 ∧ qCount40 (ℓ + 1) = qCount40 ℓ + 3) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hsucc : (ℓ + 1) % 3 = 1 := by omega
    have hdiv : (ℓ + 1) / 3 = ℓ / 3 := by omega
    unfold tauCount40 qCount40
    rw [h0, hsucc, hdiv]
    constructor <;> rfl
  · have hsucc : (ℓ + 1) % 3 = 2 := by omega
    have hdiv : (ℓ + 1) / 3 = ℓ / 3 := by omega
    unfold tauCount40 qCount40
    rw [h1, hsucc, hdiv]
    constructor <;> rfl
  · have hsucc : (ℓ + 1) % 3 = 0 := by omega
    have hdiv : (ℓ + 1) / 3 = ℓ / 3 + 1 := by omega
    unfold tauCount40 qCount40
    rw [h2, hsucc, hdiv]
    constructor
    · rfl
    · change 4 * (ℓ / 3 + 1) = (4 * (ℓ / 3) + 1) + 3
      ring

/-- Exact verification of Table 2 (`main.tex:529-535`) for non-bootstrapping levels `0..4`. -/
theorem table2_nonboot_exact :
    (tauCount40 0, qCount40 0, bitWidth2530 (tauCount40 0) (qCount40 0)) = (2, 0, 50) ∧
    (tauCount40 1, qCount40 1, bitWidth2530 (tauCount40 1) (qCount40 1)) = (0, 3, 90) ∧
    (tauCount40 2, qCount40 2, bitWidth2530 (tauCount40 2) (qCount40 2)) = (4, 1, 130) ∧
    (tauCount40 3, qCount40 3, bitWidth2530 (tauCount40 3) (qCount40 3)) = (2, 4, 170) ∧
    (tauCount40 4, qCount40 4, bitWidth2530 (tauCount40 4) (qCount40 4)) = (0, 7, 210) := by
  decide

/-- Existence of 25-30 rescaling cycles for all typical power-of-`2^5` scales `2^30`--`2^50`
using at most 5 terminal `Pr~25` primes (`main.tex:550`). -/
theorem exists_schedule_le_five_terminal (δ : ℕ) (hδ : δ ∈ ({30, 35, 40, 45, 50} : Finset ℕ)) :
    ∃ (t m : ℕ → ℕ) (B₀ : ℕ),
      (∀ ℓ, t ℓ ≤ 5) ∧ (∀ ℓ, bitWidth2530 (t ℓ) (m ℓ) = B₀ + δ * ℓ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hδ
  rcases hδ with rfl | rfl | rfl | rfl | rfl
  · -- δ = 30: pure single rescaling with 0 terminal primes
    refine ⟨fun _ ↦ 0, fun ℓ ↦ ℓ + 2, 60, fun _ ↦ Nat.zero_le 5, fun ℓ ↦ ?_⟩
    simp only [bitWidth2530]
    ring
  · -- δ = 35: period-6 cycle with t(ℓ) ∈ {0..5}, B₀ = 50
    let t : ℕ → ℕ := fun ℓ ↦
      match ℓ % 6 with
      | 0 => 2
      | 1 => 1
      | 2 => 0
      | 3 => 5
      | 4 => 4
      | _ => 3
    let m : ℕ → ℕ := fun ℓ ↦
      match ℓ % 6 with
      | 0 => 7 * (ℓ / 6)
      | 1 => 7 * (ℓ / 6) + 2
      | 2 => 7 * (ℓ / 6) + 4
      | 3 => 7 * (ℓ / 6) + 1
      | 4 => 7 * (ℓ / 6) + 3
      | _ => 7 * (ℓ / 6) + 5
    refine ⟨t, m, 50, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp only [t]
      have h : ℓ % 6 = 0 ∨ ℓ % 6 = 1 ∨ ℓ % 6 = 2 ∨ ℓ % 6 = 3 ∨ ℓ % 6 = 4 ∨ ℓ % 6 = 5 := by
        omega
      rcases h with h | h | h | h | h | h <;> simp only [h] <;> omega
    · dsimp only [bitWidth2530, t, m]
      have h : ℓ % 6 = 0 ∨ ℓ % 6 = 1 ∨ ℓ % 6 = 2 ∨ ℓ % 6 = 3 ∨ ℓ % 6 = 4 ∨ ℓ % 6 = 5 := by
        omega
      rcases h with h | h | h | h | h | h <;> simp only [h] <;> omega
  · -- δ = 40: Cheddar's primary 3-period cycle, t(ℓ) ∈ {0, 2, 4} ≤ 4
    exact ⟨tauCount40, qCount40, 50, fun ℓ ↦ le_trans (tauCount40_le_four ℓ) (by omega),
      bitWidth_40⟩
  · -- δ = 45: period-2 cycle with t(ℓ) ∈ {0, 3} ≤ 3, B₀ = 75
    let t : ℕ → ℕ := fun ℓ ↦ if ℓ % 2 = 0 then 3 else 0
    let m : ℕ → ℕ := fun ℓ ↦ if ℓ % 2 = 0 then 3 * (ℓ / 2) else 3 * (ℓ / 2) + 4
    refine ⟨t, m, 75, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp only [t]
      split_ifs <;> omega
    · dsimp only [bitWidth2530, t, m]
      split_ifs <;> omega
  · -- δ = 50: period-3 cycle with t(ℓ) ∈ {0, 2, 4} ≤ 4, B₀ = 50
    let t : ℕ → ℕ := fun ℓ ↦
      match ℓ % 3 with
      | 0 => 2
      | 1 => 4
      | _ => 0
    let m : ℕ → ℕ := fun ℓ ↦
      match ℓ % 3 with
      | 0 => 5 * (ℓ / 3)
      | 1 => 5 * (ℓ / 3)
      | _ => 5 * (ℓ / 3) + 5
    refine ⟨t, m, 50, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
    · dsimp only [t]
      have h : ℓ % 3 = 0 ∨ ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
      rcases h with h | h | h <;> simp only [h] <;> omega
    · dsimp only [bitWidth2530, t, m]
      have h : ℓ % 3 = 0 ∨ ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
      rcases h with h | h | h <;> simp only [h] <;> omega

/-! ### Scale divergence bound (`main.tex:552`) -/

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg hfs
    have hprod_g_nonneg : 0 ≤ ∏ i ∈ s, g i :=
      Finset.prod_nonneg fun i hi ↦ le_trans (hfs i hi) (hfgs i hi)
    exact mul_le_mul hga (ih hfs hfgs) hprod_nonneg (le_trans hfa hga)

private theorem rpow_prod_bounds {n : ℕ} {f : Fin n → ℝ} {b ε : ℝ}
    (hbounds : ∀ i, (2 : ℝ) ^ (b - ε) ≤ f i ∧ f i ≤ (2 : ℝ) ^ (b + ε)) :
    (2 : ℝ) ^ ((n : ℝ) * (b - ε)) ≤ ∏ i : Fin n, f i ∧
      ∏ i : Fin n, f i ≤ (2 : ℝ) ^ ((n : ℝ) * (b + ε)) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hprod_eq : ∀ (x : ℝ), ∏ _i : Fin n, (2 : ℝ) ^ x = (2 : ℝ) ^ ((n : ℝ) * x) := by
    intro x
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pos.le, mul_comm]
  constructor
  · rw [← hprod_eq (b - ε)]
    exact prod_le_prod_real Finset.univ
      (fun _ _ ↦ (Real.rpow_pos_of_pos h2pos _).le)
      (fun i _ ↦ (hbounds i).1)
  · rw [← hprod_eq (b + ε)]
    exact prod_le_prod_real Finset.univ
      (fun i _ ↦ le_trans (Real.rpow_pos_of_pos h2pos _).le (hbounds i).1)
      (fun i _ ↦ (hbounds i).2)

/-- Scale divergence bound for rational rescaling (`main.tex:552`):
if `Q / Q' = (∏ i : Fin d, q_drop i) / (∏ j : Fin a, q_add j)` where the dropped primes
have nominal bit-width `b_drop`, the added primes have nominal bit-width `b_add`,
each prime deviates from its nominal power of 2 by at most `ε` bits, and
`d * b_drop - a * b_add = δ`, then rescaling from `Δ = 2^δ` satisfies
`2^(δ - (d + a) * ε) ≤ rescaledScale (2^δ) Q Q' ≤ 2^(δ + (d + a) * ε)`. -/
theorem rescaledScale_bounds_of_prime_deviation {d a : ℕ}
    {qDrop : Fin d → ℝ} {qAdd : Fin a → ℝ} {bDrop bAdd δ ε : ℝ}
    (hdrop : ∀ i, (2 : ℝ) ^ (bDrop - ε) ≤ qDrop i ∧ qDrop i ≤ (2 : ℝ) ^ (bDrop + ε))
    (hadd : ∀ j, (2 : ℝ) ^ (bAdd - ε) ≤ qAdd j ∧ qAdd j ≤ (2 : ℝ) ^ (bAdd + ε))
    (hnom : (d : ℝ) * bDrop - (a : ℝ) * bAdd = δ)
    {Q Q' : ℝ} (hratio : Q / Q' = (∏ i, qDrop i) / (∏ j, qAdd j)) :
    (2 : ℝ) ^ (δ - ((d : ℝ) + (a : ℝ)) * ε) ≤ rescaledScale ((2 : ℝ) ^ δ) Q Q' ∧
      rescaledScale ((2 : ℝ) ^ δ) Q Q' ≤ (2 : ℝ) ^ (δ + ((d : ℝ) + (a : ℝ)) * ε) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  obtain ⟨hdLo, hdHi⟩ := rpow_prod_bounds hdrop
  obtain ⟨haLo, haHi⟩ := rpow_prod_bounds hadd
  have hdPos : 0 < ∏ i, qDrop i := lt_of_lt_of_le (Real.rpow_pos_of_pos h2pos _) hdLo
  have haPos : 0 < ∏ j, qAdd j := lt_of_lt_of_le (Real.rpow_pos_of_pos h2pos _) haLo
  have hRlo : (2 : ℝ) ^ (δ - ((d : ℝ) + (a : ℝ)) * ε) ≤ Q / Q' := by
    rw [hratio]
    have hdiv : (2 : ℝ) ^ ((d : ℝ) * (bDrop - ε)) / (2 : ℝ) ^ ((a : ℝ) * (bAdd + ε)) ≤
        (∏ i, qDrop i) / (∏ j, qAdd j) :=
      div_le_div₀ hdPos.le hdLo haPos haHi
    rw [← Real.rpow_sub h2pos] at hdiv
    have hexp : (d : ℝ) * (bDrop - ε) - (a : ℝ) * (bAdd + ε) = δ - ((d : ℝ) + (a : ℝ)) * ε := by
      linarith
    rwa [hexp] at hdiv
  have hRhi : Q / Q' ≤ (2 : ℝ) ^ (δ + ((d : ℝ) + (a : ℝ)) * ε) := by
    rw [hratio]
    have hdiv : (∏ i, qDrop i) / (∏ j, qAdd j) ≤
        (2 : ℝ) ^ ((d : ℝ) * (bDrop + ε)) / (2 : ℝ) ^ ((a : ℝ) * (bAdd - ε)) :=
      div_le_div₀ (Real.rpow_pos_of_pos h2pos _).le hdHi (Real.rpow_pos_of_pos h2pos _) haLo
    rw [← Real.rpow_sub h2pos] at hdiv
    have hexp : (d : ℝ) * (bDrop + ε) - (a : ℝ) * (bAdd - ε) = δ + ((d : ℝ) + (a : ℝ)) * ε := by
      linarith
    rwa [hexp] at hdiv
  have hRpos : 0 < Q / Q' := lt_of_lt_of_le (Real.rpow_pos_of_pos h2pos _) hRlo
  have hsq : ((2 : ℝ) ^ δ) ^ 2 = (2 : ℝ) ^ (2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    ring_nf
  have hscale : rescaledScale ((2 : ℝ) ^ δ) Q Q' = (2 : ℝ) ^ (2 * δ) / (Q / Q') := by
    rw [rescaledScale_eq_mul_div, ← div_div_eq_mul_div, hsq]
  rw [hscale]
  constructor
  · have hstep : (2 : ℝ) ^ (2 * δ) / (2 : ℝ) ^ (δ + ((d : ℝ) + (a : ℝ)) * ε) ≤
        (2 : ℝ) ^ (2 * δ) / (Q / Q') :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos h2pos _).le hRpos hRhi
    rw [← Real.rpow_sub h2pos] at hstep
    have hexp : 2 * δ - (δ + ((d : ℝ) + (a : ℝ)) * ε) = δ - ((d : ℝ) + (a : ℝ)) * ε := by ring
    rwa [hexp] at hstep
  · have hstep : (2 : ℝ) ^ (2 * δ) / (Q / Q') ≤
        (2 : ℝ) ^ (2 * δ) / (2 : ℝ) ^ (δ - ((d : ℝ) + (a : ℝ)) * ε) :=
      div_le_div_of_nonneg_left (Real.rpow_pos_of_pos h2pos _).le
        (Real.rpow_pos_of_pos h2pos _) hRlo
    rw [← Real.rpow_sub h2pos] at hstep
    have hexp : 2 * δ - (δ - ((d : ℝ) + (a : ℝ)) * ε) = δ + ((d : ℝ) + (a : ℝ)) * ε := by ring
    rwa [hexp] at hstep

/-- Specialization to the 25-30 prime system (`main.tex:552`): when at most 6 primes are
swapped per rescaling step (`d + a ≤ 6`, covering both `(3, 2)` and `(4, 2)` steps of the
`Δ ≃ 2^40` cycle) and each prime lies within `ε ≤ 1/60` bits of its nominal power of 2,
the post-rescaling scale stays strictly within `[2^39.9, 2^40.1]`. -/
theorem scale_divergence_within_tenth_bit {d a : ℕ}
    {qDrop : Fin d → ℝ} {qAdd : Fin a → ℝ} {bDrop bAdd ε : ℝ}
    (hda : d + a ≤ 6) (hε : ε ≤ 1 / 60)
    (hdrop : ∀ i, (2 : ℝ) ^ (bDrop - ε) ≤ qDrop i ∧ qDrop i ≤ (2 : ℝ) ^ (bDrop + ε))
    (hadd : ∀ j, (2 : ℝ) ^ (bAdd - ε) ≤ qAdd j ∧ qAdd j ≤ (2 : ℝ) ^ (bAdd + ε))
    (hnom : (d : ℝ) * bDrop - (a : ℝ) * bAdd = 40)
    {Q Q' : ℝ} (hratio : Q / Q' = (∏ i, qDrop i) / (∏ j, qAdd j)) :
    (2 : ℝ) ^ (39.9 : ℝ) ≤ rescaledScale ((2 : ℝ) ^ (40 : ℝ)) Q Q' ∧
      rescaledScale ((2 : ℝ) ^ (40 : ℝ)) Q Q' ≤ (2 : ℝ) ^ (40.1 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := rescaledScale_bounds_of_prime_deviation hdrop hadd hnom hratio
  have hda' : (d : ℝ) + (a : ℝ) ≤ 6 := by exact_mod_cast hda
  have hprod_le : ((d : ℝ) + (a : ℝ)) * ε ≤ (0.1 : ℝ) := by nlinarith
  have h2ge : (1 : ℝ) ≤ 2 := by norm_num
  constructor
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le h2ge (by linarith)) hlo
  · exact le_trans hhi (Real.rpow_le_rpow_of_exponent_le h2ge (by linarith))

/-! ### Bootstrapping double rescaling and zero modulus gap (`main.tex:561-572`) -/

/-- Terminal prime count across both non-bootstrapping (`ℓ ≤ L_eff`) and bootstrapping
(`ℓ > L_eff`) levels, using double rescaling on levels `L_eff + 1 .. L_eff + 4` to absorb
all 4 terminal primes (Table 2, `main.tex:561-570`). -/
def fullTauCount (L_eff ℓ : ℕ) : ℕ :=
  if ℓ ≤ L_eff then tauCount40 ℓ else min 4 (ℓ - L_eff)

/-- Main prime count across both non-bootstrapping (`ℓ ≤ L_eff`) and bootstrapping (`ℓ > L_eff`)
levels (Table 2, `main.tex:561-570`). Levels `L_eff + 1 .. L_eff + 4` each add one main prime
paired with one terminal prime (`Δ ≃ 2^55`), and levels above `L_eff + 4` add two main primes
per double-rescaling level. -/
def fullQCount (L_eff ℓ : ℕ) : ℕ :=
  if ℓ ≤ L_eff then
    qCount40 ℓ
  else if ℓ ≤ L_eff + 4 then
    qCount40 L_eff + (ℓ - L_eff)
  else
    qCount40 L_eff + 4 + 2 * (ℓ - (L_eff + 4))

/-- Exact verification of Table 2 (`main.tex:529-535`) for bootstrapping levels `5..8`
with `L_eff = 4`. -/
theorem table2_boot_exact :
    (fullTauCount 4 5, fullQCount 4 5, bitWidth2530 (fullTauCount 4 5) (fullQCount 4 5)) =
      (1, 8, 265) ∧
    (fullTauCount 4 6, fullQCount 4 6, bitWidth2530 (fullTauCount 4 6) (fullQCount 4 6)) =
      (2, 9, 320) ∧
    (fullTauCount 4 7, fullQCount 4 7, bitWidth2530 (fullTauCount 4 7) (fullQCount 4 7)) =
      (3, 10, 375) ∧
    (fullTauCount 4 8, fullQCount 4 8, bitWidth2530 (fullTauCount 4 8) (fullQCount 4 8)) =
      (4, 11, 430) := by
  decide

/-- Each of the first four bootstrapping levels `L_eff + 1 .. L_eff + 4` (for `L_eff % 3 = 1`)
adds one `Pr~25` and one `Pr~30` prime, increasing `log₂ Q` by exactly `55` bits
(Table 2, `main.tex:568`). -/
theorem boot_level_bitWidth_step {L_eff ℓ : ℕ} (hEff : L_eff % 3 = 1)
    (hlo : L_eff ≤ ℓ) (hhi : ℓ < L_eff + 4) :
    bitWidth2530 (fullTauCount L_eff (ℓ + 1)) (fullQCount L_eff (ℓ + 1)) =
      bitWidth2530 (fullTauCount L_eff ℓ) (fullQCount L_eff ℓ) + 55 := by
  unfold bitWidth2530 fullTauCount fullQCount
  by_cases hEq : ℓ = L_eff
  · subst hEq
    have htau : tauCount40 ℓ = 0 := by simp [tauCount40, hEff]
    simp [htau]
    omega
  · have h1 : ¬ ℓ ≤ L_eff := by omega
    have h2 : ¬ ℓ + 1 ≤ L_eff := by omega
    have h3 : ℓ ≤ L_eff + 4 := by omega
    have h4 : ℓ + 1 ≤ L_eff + 4 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    omega

/-- Monotonicity of main prime counts across all levels below `L_eff + 4` when `L_eff % 3 = 1`. -/
private theorem qCount40_le_of_le_mod_one {L_eff ℓ : ℕ} (hEff : L_eff % 3 = 1) (hℓ : ℓ ≤ L_eff) :
    qCount40 ℓ ≤ qCount40 L_eff := by
  unfold qCount40
  have hmod : ℓ % 3 = 0 ∨ ℓ % 3 = 1 ∨ ℓ % 3 = 2 := by omega
  rcases hmod with h | h | h <;> simp only [h, hEff] <;> omega

/-- Zero modulus gap theorem (`main.tex:569-570`):
for any effective level `L_eff` with `L_eff % 3 = 1` and any top level `L_top ≥ L_eff + 4`,
every level `ℓ ≤ L_top` uses at most as many terminal primes and main primes as `L_top`.
Thus `Q_max = Q_{L_top}` with zero wasted modulus budget. -/
theorem zero_modulus_gap {L_eff L_top ℓ : ℕ} (hEff : L_eff % 3 = 1)
    (htop : L_eff + 4 ≤ L_top) (hℓ : ℓ ≤ L_top) :
    fullTauCount L_eff ℓ ≤ fullTauCount L_eff L_top ∧
      fullQCount L_eff ℓ ≤ fullQCount L_eff L_top := by
  have htop_tau : fullTauCount L_eff L_top = 4 := by
    unfold fullTauCount
    have h1 : ¬ L_top ≤ L_eff := by omega
    simp only [h1, ↓reduceIte]
    omega
  constructor
  · rw [htop_tau]
    unfold fullTauCount
    split_ifs
    · exact tauCount40_le_four ℓ
    · omega
  · unfold fullQCount
    have h1 : ¬ L_top ≤ L_eff := by omega
    simp only [h1, ↓reduceIte]
    by_cases htopEq : L_top = L_eff + 4
    · have h2 : L_top ≤ L_eff + 4 := by omega
      simp only [h2, ↓reduceIte]
      split_ifs with ha hb
      · exact le_trans (qCount40_le_of_le_mod_one hEff ha) (by omega)
      · omega
      · omega
    · have h2 : ¬ L_top ≤ L_eff + 4 := by omega
      simp only [h2, ↓reduceIte]
      split_ifs with ha hb
      · exact le_trans (qCount40_le_of_le_mod_one hEff ha) (by omega)
      · omega
      · omega

/-- Concrete level modulus `Q = (∏_{i < t} τ_i) * (∏_{j < m} q_j)` for prime lists `τ, q`. -/
def levelModulus (τ q : List ℕ) (t m : ℕ) : ℕ :=
  (τ.take t).prod * (q.take m).prod

private theorem list_take_prod_dvd_of_le {l : List ℕ} {a b : ℕ} (hab : a ≤ b) :
    (l.take a).prod ∣ (l.take b).prod := by
  have hsplit : l.take b = l.take a ++ (l.drop a).take (b - a) := by
    have h1 : l.take a = (l.take b).take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    have h2 : (l.take b).drop a = (l.drop a).take (b - a) := by
      rw [List.drop_take]
    conv_lhs => rw [← List.take_append_drop a (l.take b), ← h1, h2]
  rw [hsplit, List.prod_append]
  exact dvd_mul_right _ _

/-- Evaluation key divisibility / compatibility (`main.tex:555, 569-570`):
for any `L_eff % 3 = 1` and `L_top ≥ L_eff + 4`, the modulus of every level `ℓ ≤ L_top` divides
the top-level modulus `Q_{L_top}`, allowing a single top-level `evk` to truncate without
computation to every lower level. -/
theorem evk_modulus_divisibility (τ q : List ℕ) {L_eff L_top ℓ : ℕ} (hEff : L_eff % 3 = 1)
    (htop : L_eff + 4 ≤ L_top) (hℓ : ℓ ≤ L_top) :
    levelModulus τ q (fullTauCount L_eff ℓ) (fullQCount L_eff ℓ) ∣
      levelModulus τ q (fullTauCount L_eff L_top) (fullQCount L_eff L_top) := by
  obtain ⟨ht, hq⟩ := zero_modulus_gap hEff htop hℓ
  exact mul_dvd_mul (list_take_prod_dvd_of_le ht) (list_take_prod_dvd_of_le hq)

/-! ### Section 3.3: Inverted-Terminal Data Layout (`main.tex:574-584`) -/

/-- Inverted-terminal data layout `[τ_{t-1}, ..., τ_0, q_0, ..., q_{m-1}]` (`main.tex:581`). -/
def invertedTerminalLayout {α : Type*} (τ q : List α) : List α :=
  τ.reverse ++ q

/-- Exact match with the level-3 example `[τ₁, τ₀, q₀, q₁, q₂, q₃]` in `main.tex:581`. -/
theorem invertedTerminalLayout_level3_example {α : Type*} (τ₀ τ₁ q₀ q₁ q₂ q₃ : α) :
    invertedTerminalLayout [τ₀, τ₁] [q₀, q₁, q₂, q₃] = [τ₁, τ₀, q₀, q₁, q₂, q₃] := by
  rfl

/-- Contiguous subarray theorem for the inverted-terminal data layout (`main.tex:582`):
for any level using prefixes `τ.take t` and `q.take m` (`t ≤ τ.length`, `m ≤ q.length`),
its inverted-terminal limb list is the exact contiguous slice starting at offset `τ.length - t`
with length `t + m` inside the master layout `invertedTerminalLayout τ q`. -/
theorem invertedTerminalLayout_eq_slice {α : Type*} (τ q : List α) {t m : ℕ}
    (ht : t ≤ τ.length) :
    invertedTerminalLayout (τ.take t) (q.take m) =
      ((invertedTerminalLayout τ q).drop (τ.length - t)).take (t + m) := by
  have hrev_drop : τ.reverse.drop (τ.length - t) = (τ.take t).reverse := by
    have hrev : τ.reverse = (τ.drop t).reverse ++ (τ.take t).reverse := by
      conv_lhs => rw [← List.take_append_drop t τ]
      rw [List.reverse_append]
    have hlen : (τ.drop t).reverse.length = τ.length - t := by simp
    rw [hrev, ← hlen, List.drop_append_of_le_length (le_refl _), List.drop_length,
      List.nil_append]
  have hlen_rev : τ.reverse.length = τ.length := List.length_reverse
  have hdrop : (τ.reverse ++ q).drop (τ.length - t) = (τ.take t).reverse ++ q := by
    rw [List.drop_append]
    have hsub : τ.length - t - τ.reverse.length = 0 := by omega
    rw [hrev_drop, hsub, List.drop_zero]
  have hlen_take : (τ.take t).reverse.length = t := by
    rw [List.length_reverse, List.length_take, Nat.min_eq_left ht]
  unfold invertedTerminalLayout
  rw [hdrop, List.take_append]
  have h1 : ((τ.take t).reverse).take (t + m) = (τ.take t).reverse :=
    List.take_of_length_le (by omega)
  have h2 : t + m - (τ.take t).reverse.length = m := by omega
  rw [h1, h2]

/-- Cross-level constant-offset alignment (`main.tex:583`):
in the inverted-terminal data layout, any index `i` of level `(t, m)` maps to master index
`(τ.length - t) + i`, so shared primes between levels `(t₁, m₁)` and `(t₂, m₂)` occur at
local indices differing by the constant shift `t₁ - t₂`. -/
theorem invertedTerminalLayout_getElem {α : Type*} (τ q : List α) {t m i : ℕ}
    (ht : t ≤ τ.length) (hm : m ≤ q.length) (hi : i < t + m) :
    (invertedTerminalLayout (τ.take t) (q.take m))[i]'(by
      simp [invertedTerminalLayout, Nat.min_eq_left ht, Nat.min_eq_left hm, hi]) =
    (invertedTerminalLayout τ q)[(τ.length - t) + i]'(by
      simp [invertedTerminalLayout]
      omega) := by
  have hslice := invertedTerminalLayout_eq_slice τ q (m := m) ht
  have h1 : (invertedTerminalLayout (τ.take t) (q.take m))[i]'(by
      simp [invertedTerminalLayout, Nat.min_eq_left ht, Nat.min_eq_left hm, hi]) =
      (((invertedTerminalLayout τ q).drop (τ.length - t)).take (t + m))[i]'(by
        rw [← hslice]
        simp [invertedTerminalLayout, Nat.min_eq_left ht, Nat.min_eq_left hm, hi]) := by
    congr 1
  rw [h1, List.getElem_take, List.getElem_drop]

end Papers.arxiv_2407_13055
