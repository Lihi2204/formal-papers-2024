module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth Hardy, "Bounds for Exponential Sums
   With Random Multiplicative Coefficients", arXiv:2401.16256, https://arxiv.org/abs/2401.16256,
   DOI: https://doi.org/10.1093/imrn/rnae234. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2401_16256.Defs

import PaperLib.Algebra.BigOperators.ByParts
import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Bertrand
import TauCeti.NumberTheory.PrimeCounting

/-!
# Rational Frequency Set and Oscillatory Prime Sums (`arXiv:2401.16256`, Section 2)

This module constructs the Bertrand prime denominator $q \in [\sqrt{N}, 2\sqrt{N}]$ and the
rational frequency set $\mathcal{A} = \{p_{r+i}/q : 1 \le i \le \lfloor N^{1/8}\rfloor_+\}$ from
`(2.1)` (`main.tex:176-177`) of Seth Hardy, *Bounds for exponential sums with random multiplicative
coefficients* (`arXiv:2401.16256`), proves their asymptotic cardinality and range properties via
Mertens' first estimate, and establishes the oscillatory prime-sum bound (`main.tex:227-239,
250-259`) via prime-power removal, discrete Abel summation, and `vonMangoldt_expSum_bound_int`.

## Main declarations

- `Papers.arxiv_2401_16256.bertrandPrimeQ`, `bertrandPrimeQ_prime`, `bertrandPrimeQ_bounds`,
  `eventually_bertrandPrimeQ_spec`: prime denominator $q \in [\sqrt{N}, 2\sqrt{N}]$.
- `Papers.arxiv_2401_16256.freqPrimes`, `Papers.arxiv_2401_16256.freqSetA`: numerator prime
  set and rational frequency set `(2.1)`, with `card_freqSetA`,
  `eventually_mem_freqPrimes_bounds`, and `eventually_freqSetA_subset_Icc`.
- `Papers.arxiv_2401_16256.norm_sum_Icc_prime_stdExp_le`,
  `Papers.arxiv_2401_16256.norm_oscBilinear_prime_stdExp_le`: single and bilinear oscillatory
  prime-sum bounds on $(L, U]$ at reduced fractions $a / q$.

## Source correspondence

`main.tex` (`arXiv:2401.16256`):
- `\label{equ:2.1}` (`main.tex:176-177`): `bertrandPrimeQ`, `freqPrimes`, `freqSetA`.
- Section 2.3 (`main.tex:227-239, 250-259`): `norm_sum_Icc_prime_stdExp_le`,
  `norm_oscBilinear_prime_stdExp_le`.

## Formalization Notes

None.
-/

public section

open Finset Filter
open scoped BigOperators Topology

namespace Papers.arxiv_2401_16256

/-! ### 1. Bertrand prime denominator `bertrandPrimeQ` -/

private lemma exists_bertrandPrimeQ {N : ℕ} (hN : 4 ≤ N) :
    ∃ q : ℕ, q.Prime ∧ Real.sqrt (N : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  have hsq2 : (2 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hN)
  have hceil2 : 2 ≤ ⌈Real.sqrt (N : ℝ)⌉₊ := by exact_mod_cast hsq2.trans (Nat.le_ceil _)
  set m : ℕ := ⌈Real.sqrt (N : ℝ)⌉₊ - 1
  obtain ⟨q, hqp, hmq, hq2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hceil_le_q : ⌈Real.sqrt (N : ℝ)⌉₊ ≤ q := by omega
  have hm_lt_sq : (m : ℝ) < Real.sqrt (N : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ))
    have hm_cast : (m : ℝ) = (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) - 1 := by
      dsimp [m]; rw [Nat.cast_sub (by omega)]; simp
    linarith
  exact ⟨q, hqp, (Nat.le_ceil _).trans (by exact_mod_cast hceil_le_q),
    (show (q : ℝ) ≤ 2 * (m : ℝ) by exact_mod_cast hq2m).trans (by linarith)⟩

/-- Prime denominator $q \in [\sqrt{N}, 2\sqrt{N}]$ chosen via Bertrand's postulate for $N \ge 4$
(defaulting to $2$ for $N < 4$), used in `(2.1)` (`main.tex:176`). -/
noncomputable def bertrandPrimeQ (N : ℕ) : ℕ :=
  if hN : 4 ≤ N then Classical.choose (exists_bertrandPrimeQ hN) else 2

theorem bertrandPrimeQ_prime (N : ℕ) : (bertrandPrimeQ N).Prime := by
  unfold bertrandPrimeQ
  split_ifs with hN
  · exact (Classical.choose_spec (exists_bertrandPrimeQ hN)).1
  · exact Nat.prime_two

theorem bertrandPrimeQ_pos (N : ℕ) : 0 < bertrandPrimeQ N :=
  (bertrandPrimeQ_prime N).pos

theorem bertrandPrimeQ_bounds {N : ℕ} (hN : 4 ≤ N) :
    Real.sqrt (N : ℝ) ≤ (bertrandPrimeQ N : ℝ) ∧
      (bertrandPrimeQ N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  unfold bertrandPrimeQ; rw [dite_eq_left hN]
  exact (Classical.choose_spec (exists_bertrandPrimeQ hN)).2

theorem eventually_bertrandPrimeQ_spec :
    ∀ᶠ N : ℕ in atTop, (bertrandPrimeQ N).Prime ∧
      Real.sqrt (N : ℝ) ≤ (bertrandPrimeQ N : ℝ) ∧
      (bertrandPrimeQ N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  filter_upwards [eventually_ge_atTop 4] with N hN
  exact ⟨bertrandPrimeQ_prime N, bertrandPrimeQ_bounds hN⟩

/-! ### 2. Numerator primes `freqPrimes` and rational frequency set `freqSetA` (`(2.1)`) -/

/-- The first $\lfloor N^{1/8}\rfloor_+$ primes strictly exceeding $N^{1/7}$, forming the
numerators of $\mathcal{A}$ in `(2.1)` (`main.tex:176-177`). -/
noncomputable def freqPrimes (N : ℕ) : Finset ℕ :=
  (range ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊).image
    (fun i ↦ Nat.nth Nat.Prime ((Nat.primesLE ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊).card + i))

theorem freqPrimes_def (N : ℕ) :
    freqPrimes N =
      (range ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊).image
        (fun i ↦ Nat.nth Nat.Prime ((Nat.primesLE ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊).card + i)) := by
  rfl

theorem card_freqPrimes (N : ℕ) : (freqPrimes N).card = ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊ := by
  rw [freqPrimes_def, card_image_of_injective _ fun i j h ↦
    Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h), card_range]

theorem prime_of_mem_freqPrimes {N p : ℕ} (hp : p ∈ freqPrimes N) : p.Prime := by
  rw [freqPrimes_def, mem_image] at hp
  rcases hp with ⟨i, _, rfl⟩
  exact Nat.prime_nth_prime _

theorem rpow_lt_of_mem_freqPrimes {N p : ℕ} (hp : p ∈ freqPrimes N) :
    (N : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) := by
  rw [freqPrimes_def, mem_image] at hp
  rcases hp with ⟨i, _, rfl⟩
  set K := ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊
  set r := (Nat.primesLE K).card
  by_contra! hle
  have hp_mem : Nat.nth Nat.Prime (r + i) ∈ Nat.primesLE K :=
    Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, Nat.prime_nth_prime _⟩
  rw [Nat.primesLE_eq_image_nth, mem_image] at hp_mem
  rcases hp_mem with ⟨k, hk_range, hk_eq⟩
  have hk_lt : k < r := by
    simpa [r, Nat.primesLE_card_eq_primeCounting] using mem_range.mp hk_range
  have heq := Nat.nth_injective Nat.infinite_setOfPred_prime hk_eq
  omega

theorem eventually_mem_freqPrimes_bounds :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ freqPrimes N,
      (N : ℝ) ^ (1 / 7 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ) := by
  have htend_X : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 7 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 7)).comp tendsto_natCast_atTop_atTop
  have htend_ratio : Tendsto
      (fun N : ℕ ↦ (16 + (1 / 7 : ℝ) * Real.log (N : ℝ)) / (N : ℝ) ^ (1 / 56 : ℝ))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 16 / x ^ (1 / 56 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have h2 : Tendsto (fun x : ℝ ↦ (1 / 7 : ℝ) * (Real.log x / x ^ (1 / 56 : ℝ)))
        atTop (nhds 0) := by
      simpa using ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 56)).tendsto_div_nhds_zero
        |>.const_mul (1 / 7 : ℝ))
    have h12 : Tendsto (fun x : ℝ ↦ (16 + (1 / 7 : ℝ) * Real.log x) / x ^ (1 / 56 : ℝ))
        atTop (nhds 0) := by
      simpa only [add_zero] using (h1.add h2).congr fun x ↦ by ring
    exact h12.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend_X.eventually_ge_atTop 2, eventually_ge_atTop 2,
    htend_ratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 2))] with N hX2 hN2 hrat p hp
  refine ⟨rpow_lt_of_mem_freqPrimes hp, ?_⟩
  set X : ℝ := (N : ℝ) ^ (1 / 7 : ℝ)
  set Y : ℝ := Real.exp 16 * X
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX_pos : 0 < X := by linarith
  have hXY : X ≤ Y := le_mul_of_one_le_left hX_pos.le (Real.one_le_exp (by norm_num))
  have hY2 : 2 ≤ Y := hX2.trans hXY
  have hsub : Nat.primesLE ⌊X⌋₊ ⊆ Nat.primesLE ⌊Y⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono hXY)
  let S := Nat.primesLE ⌊Y⌋₊ \ Nat.primesLE ⌊X⌋₊
  have hmY := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hY2)).1
  have hmX := (abs_le.mp (EulerProduct.abs_sum_primesLE_log_div_sub_log_le hX2)).2
  have hlogY : Real.log Y = 16 + Real.log X := by
    dsimp [Y]; rw [Real.log_mul (Real.exp_pos 16).ne' hX_pos.ne', Real.log_exp]
  have hS_lo : 2 ≤ ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ) := by
    have hdiff := sum_sdiff_eq_sub hsub (f := fun q : ℕ ↦ Real.log (q : ℝ) / (q : ℝ))
    linarith
  have hlogY_pos : 0 < Real.log Y := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ X)]
  have hS_hi : ∑ q ∈ S, Real.log (q : ℝ) / (q : ℝ) ≤ (S.card : ℝ) * (Real.log Y / X) := by
    refine (sum_le_card_nsmul S _ (Real.log Y / X) fun q hq ↦ ?_).trans_eq (nsmul_eq_mul _ _)
    rcases mem_sdiff.mp hq with ⟨hqY, hqX⟩
    have hqp : q.Prime := Nat.prime_of_mem_primesLE hqY
    have hq_le : (q : ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hqY)).trans
      (Nat.floor_le (by positivity))
    have hX_lt_q : X < (q : ℝ) := by
      by_contra! hle; exact hqX (Nat.mem_primesLE.mpr ⟨Nat.le_floor hle, hqp⟩)
    exact div_le_div₀ hlogY_pos.le
      (Real.log_le_log (Nat.cast_pos.mpr hqp.pos) hq_le) hX_pos hX_lt_q.le
  have hlogX : Real.log X = (1 / 7 : ℝ) * Real.log (N : ℝ) := by
    dsimp [X]; rw [Real.log_rpow hN_pos]
  have hrpow_split : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 56 : ℝ) = X := by
    dsimp [X]; rw [← Real.rpow_add hN_pos]; norm_num
  have hN18_lt_card : (N : ℝ) ^ (1 / 8 : ℝ) < (S.card : ℝ) := by
    have h1 : (N : ℝ) ^ (1 / 8 : ℝ) * Real.log Y < 2 * X := by
      have hpos56 : 0 < (N : ℝ) ^ (1 / 56 : ℝ) := Real.rpow_pos_of_pos hN_pos _
      have hlt' : 16 + (1 / 7 : ℝ) * Real.log (N : ℝ) < 2 * (N : ℝ) ^ (1 / 56 : ℝ) :=
        (div_lt_iff₀ hpos56).mp hrat
      nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 8 : ℝ)]
    have h2 : 2 * X ≤ (S.card : ℝ) * Real.log Y := by
      have := mul_le_mul_of_nonneg_right (hS_lo.trans hS_hi) hX_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hX_pos.ne'] at this
    exact lt_of_mul_lt_mul_right (h1.trans_le h2) hlogY_pos.le
  have hfloor_le : ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊ ≤ S.card :=
    Nat.floor_le_of_le hN18_lt_card.le
  rw [freqPrimes_def, mem_image] at hp
  rcases hp with ⟨i, hi_range, rfl⟩
  have hi_lt : i < ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊ := mem_range.mp hi_range
  have hcard_sdiff : S.card = (Nat.primesLE ⌊Y⌋₊).card - (Nat.primesLE ⌊X⌋₊).card := by
    dsimp [S]; rw [card_sdiff, inter_eq_left.mpr hsub]
  have hidx_lt : (Nat.primesLE ⌊X⌋₊).card + i < Nat.primeCounting ⌊Y⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]; omega
  have hmemY : Nat.nth Nat.Prime ((Nat.primesLE ⌊X⌋₊).card + i) ∈ Nat.primesLE ⌊Y⌋₊ := by
    rw [Nat.primesLE_eq_image_nth]
    exact mem_image.mpr ⟨_, mem_range.mpr hidx_lt, rfl⟩
  exact (Nat.cast_le.mpr (Nat.le_of_mem_primesLE hmemY)).trans (Nat.floor_le (by positivity))

/-- Rational frequency set $\mathcal{A} = \{p / q : p \in \mathrm{freqPrimes}(N)\}$ from `(2.1)`
(`main.tex:176-177`). -/
noncomputable def freqSetA (N : ℕ) : Finset ℝ :=
  (freqPrimes N).image (fun p : ℕ ↦ (p : ℝ) / (bertrandPrimeQ N : ℝ))

theorem freqSetA_def (N : ℕ) :
    freqSetA N = (freqPrimes N).image (fun p : ℕ ↦ (p : ℝ) / (bertrandPrimeQ N : ℝ)) := by
  rfl

theorem card_freqSetA (N : ℕ) : (freqSetA N).card = ⌊(N : ℝ) ^ (1 / 8 : ℝ)⌋₊ := by
  have hq_ne : (bertrandPrimeQ N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (bertrandPrimeQ_pos N).ne'
  rw [freqSetA_def, card_image_of_injective _ fun p₁ p₂ h ↦
    Nat.cast_injective ((div_left_inj₀ hq_ne).mp h), card_freqPrimes]

theorem mem_freqSetA_iff {N : ℕ} {θ : ℝ} :
    θ ∈ freqSetA N ↔ ∃ p ∈ freqPrimes N, θ = (p : ℝ) / (bertrandPrimeQ N : ℝ) := by
  simp [freqSetA_def, eq_comm]

theorem eventually_freqSetA_subset_Icc :
    ∀ᶠ N : ℕ in atTop, (freqSetA N : Set ℝ) ⊆ Set.Icc (0 : ℝ) 1 := by
  have htend : Tendsto (fun N : ℕ ↦ Real.exp 16 / (N : ℝ) ^ (5 / 14 : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4, eventually_bertrandPrimeQ_spec,
    eventually_mem_freqPrimes_bounds,
    htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with N hN4 hq hp_bd hsmall θ hθ
  have hθ_fin : θ ∈ freqSetA N := hθ
  rcases mem_freqSetA_iff.mp hθ_fin with ⟨p, hp, rfl⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (bertrandPrimeQ N : ℝ) := Nat.cast_pos.mpr (bertrandPrimeQ_pos N)
  have hrpow : (N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (5 / 14 : ℝ) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
  have hexp_le : Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hlt := (div_lt_one (Real.rpow_pos_of_pos hN_pos _)).mp hsmall
    nlinarith [Real.rpow_pos_of_pos hN_pos (1 / 7 : ℝ)]
  exact ⟨div_nonneg (Nat.cast_nonneg p) hq_pos.le,
    (div_le_one hq_pos).mpr (((hp_bd p hp).2.trans hexp_le).trans hq.2.1)⟩

/-! ### 3. Coprimality helper and oscillatory prime-sum bound (`main.tex:227-239, 250-259`) -/

theorem isCoprime_of_ne_zero_of_natAbs_lt_prime {a : ℤ} {q : ℕ} (hq : q.Prime) (ha0 : a ≠ 0)
    (hlt : a.natAbs < q) : IsCoprime a (q : ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hdvd
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha0) hdvd
  omega

private lemma sum_Ico_sub_succ {a : ℕ} (f : ℕ → ℝ) {b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (f i - f (i + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [sum_Ico_succ_top hk, ih]; ring

private lemma card_nonprime_primePowers_le {U : ℕ} (hU : 3 ≤ U) :
    (((Icc 1 U).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) ≤
      2 * (U : ℝ) ^ (1 / 2 : ℝ) * Real.log (U : ℝ) := by
  let P := (Icc 1 U).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)
  let T := (Icc 1 (Nat.sqrt U) ×ˢ Icc 2 (Nat.log 2 U + 1)).image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2)
  have hsub : P ⊆ T := fun n hn ↦ by
    rcases Finset.mem_filter.mp hn with ⟨hn_icc, hpp, hnp⟩
    have hn_hi : n ≤ U := (mem_Icc.mp hn_icc).2
    obtain ⟨p, k, hp, hk0, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      rcases eq_or_ne k 1 with rfl | hne; · exact absurd (by simpa using hp) hnp
      · omega
    have hp_sq : p * p ≤ U := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ U := hn_hi
    have h2k : 2 ^ k ≤ U := (Nat.pow_le_pow_left hp.two_le k).trans hn_hi
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr hp_sq⟩,
       mem_Icc.mpr ⟨hk2, (Nat.le_log_of_pow_le (by decide) h2k).trans (Nat.le_succ _)⟩⟩, rfl⟩
  have hcard_nat : P.card ≤ Nat.sqrt U * Nat.log 2 U := by
    calc P.card ≤ T.card := card_le_card hsub
      _ ≤ (Icc 1 (Nat.sqrt U) ×ˢ Icc 2 (Nat.log 2 U + 1)).card := card_image_le
      _ = Nat.sqrt U * (Nat.log 2 U + 2 - 2) := by simp [Nat.card_Icc]
      _ = Nat.sqrt U * Nat.log 2 U := by rw [show Nat.log 2 U + 2 - 2 = Nat.log 2 U by omega]
  have hsqrt_le : (Nat.sqrt U : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast (by simpa [sq] using Nat.sqrt_le U : (Nat.sqrt U) ^ 2 ≤ U)
  have hpow_le : ((2 ^ Nat.log 2 U : ℕ) : ℝ) ≤ (U : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog2_le : (Nat.log 2 U : ℝ) ≤ 2 * Real.log (U : ℝ) := by
    have h1 : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log (U : ℝ) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow_le
    have h2 : (Nat.log 2 U : ℝ) * (1 / 2) ≤ Real.log (U : ℝ) :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)).trans h1
    linarith
  calc (P.card : ℝ) ≤ (Nat.sqrt U : ℝ) * (Nat.log 2 U : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ (U : ℝ) ^ (1 / 2 : ℝ) * (2 * Real.log (U : ℝ)) :=
        mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)
    _ = 2 * (U : ℝ) ^ (1 / 2 : ℝ) * Real.log (U : ℝ) := by ring

/-- **Oscillatory prime-sum bound** (`main.tex:227-239, 250-259`):
for every $L \ge 2$, $U \in \mathbb{N}$, $q \ge 1$, and $a \in \mathbb{Z}$ with $\gcd(a, q) = 1$,
$$\Bigl\|\sum_{\substack{L < p \le U \\ p\text{ prime}}} e\!\left(p \frac{a}{q}\right)\Bigr\|
  \le 152\,(1 + \log\max(1, U))^4\,(U q^{-1/2} + U^{4/5} + U^{1/2} q^{1/2}).$$ -/
theorem norm_sum_Icc_prime_stdExp_le {L U q : ℕ} {a : ℤ} (hL : 2 ≤ L) (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ)) :
    ‖∑ p ∈ (Icc (L + 1) U).filter Nat.Prime,
        CircleMethod.stdExp ((p : ℝ) * ((a : ℝ) / (q : ℝ)))‖ ≤
      152 * (1 + Real.log ((max 1 U : ℕ) : ℝ)) ^ 4 *
        ((U : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (U : ℝ) ^ (4 / 5 : ℝ) +
          (U : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
  have hlog_max_nn : 0 ≤ Real.log ((max 1 U : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast le_max_left 1 U)
  rcases le_or_gt U L with hUL | hLU
  · have hemp : Icc (L + 1) U = ∅ := Icc_eq_empty (by omega)
    rw [hemp]; simp only [filter_empty, sum_empty, norm_zero]; positivity
  · have hU3 : 3 ≤ U := by omega
    rw [max_eq_right (by omega : 1 ≤ U)]
    set β : ℝ := (a : ℝ) / (q : ℝ)
    let f (n : ℕ) : ℝ := 1 / Real.log (n : ℝ)
    let g (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ) * CircleMethod.stdExp ((n : ℝ) * β)
    let M : ℝ := (U : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (U : ℝ) ^ (4 / 5 : ℝ) +
      (U : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
    let B : ℝ := 150 * (1 + Real.log (U : ℝ)) ^ 4 * M
    have hlogU_nn : 0 ≤ Real.log (U : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ U))
    have hM_nn : 0 ≤ M := by dsimp [M]; positivity
    have hB_nn : 0 ≤ B := by dsimp [B]; positivity
    have hprime_diff :
        ‖(∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, CircleMethod.stdExp ((p : ℝ) * β)) -
            ∑ n ∈ Icc (L + 1) U, f n • g n‖ ≤
          2 * (1 + Real.log (U : ℝ)) ^ 4 * M := by
      have hsplit := sum_filter_add_sum_filter_not (Icc (L + 1) U) Nat.Prime (fun n ↦ f n • g n)
      have hprime_eq : ∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, f p • g p =
          ∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, CircleMethod.stdExp ((p : ℝ) * β) := by
        refine sum_congr rfl fun p hp ↦ ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
        dsimp [f, g]
        rw [ArithmeticFunction.vonMangoldt_apply_prime hpp, ← mul_assoc, ← Complex.ofReal_mul,
          one_div_mul_cancel hlogp, Complex.ofReal_one, one_mul]
      have hdiff_eq : (∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, CircleMethod.stdExp ((p : ℝ) * β)) -
            ∑ n ∈ Icc (L + 1) U, f n • g n =
          -(∑ n ∈ (Icc (L + 1) U).filter (fun n ↦ ¬ n.Prime), f n • g n) := by
        rw [← hsplit, hprime_eq]; abel
      let NP := (Icc (L + 1) U).filter (fun n ↦ ¬ n.Prime)
      have hpp_eq : ∑ n ∈ NP, f n • g n = ∑ n ∈ NP.filter IsPrimePow, f n • g n := by
        rw [← sum_filter_add_sum_filter_not NP IsPrimePow]
        have hz : ∑ n ∈ NP.filter (fun n ↦ ¬ IsPrimePow n), f n • g n = 0 :=
          sum_eq_zero fun n hn ↦ by
            dsimp [g]
            rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (Finset.mem_filter.mp hn).2,
              Complex.ofReal_zero, zero_mul, mul_zero]
        rw [hz, add_zero]
      have hsub_pp : NP.filter IsPrimePow ⊆
          (Icc 1 U).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime) := fun n hn ↦ by
        simp only [NP, Finset.mem_filter, mem_Icc] at hn ⊢
        exact ⟨⟨by omega, hn.1.1.2⟩, hn.2, hn.1.2⟩
      have hterm_le : ∀ n ∈ NP.filter IsPrimePow, ‖f n • g n‖ ≤ 1 := fun n hn ↦ by
        have hn2 : (1 : ℝ) < (n : ℝ) := by
          have := (mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).1
          exact_mod_cast (by omega : 1 < n)
        have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos hn2
        rw [norm_smul, Real.norm_eq_abs]
        dsimp [f, g]
        rw [abs_of_pos (one_div_pos.mpr hlogn), norm_mul,
          Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          CircleMethod.norm_stdExp, mul_one, one_div_mul_eq_div]
        exact (div_le_one hlogn).mpr ArithmeticFunction.vonMangoldt_le_log
      rw [hdiff_eq, norm_neg, hpp_eq]
      calc ‖∑ n ∈ NP.filter IsPrimePow, f n • g n‖
          ≤ (((NP.filter IsPrimePow).card : ℕ) : ℝ) := by
            refine (norm_sum_le _ _).trans ?_
            simpa using sum_le_card_nsmul _ _ (1 : ℝ) hterm_le
        _ ≤ (((Icc 1 U).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card hsub_pp)
        _ ≤ 2 * (U : ℝ) ^ (1 / 2 : ℝ) * Real.log (U : ℝ) := card_nonprime_primePowers_le hU3
        _ ≤ 2 * (1 + Real.log (U : ℝ)) ^ 4 * ((U : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by
            have h1 : Real.log (U : ℝ) ≤ (1 + Real.log (U : ℝ)) ^ 4 := by
              have : (1 : ℝ) ≤ 1 + Real.log (U : ℝ) := by linarith
              calc Real.log (U : ℝ) ≤ (1 + Real.log (U : ℝ)) ^ 1 := by simp
                _ ≤ (1 + Real.log (U : ℝ)) ^ 4 := pow_le_pow_right₀ this (by decide)
            have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
              Real.one_le_rpow (by exact_mod_cast hq) (by norm_num)
            calc 2 * (U : ℝ) ^ (1 / 2 : ℝ) * Real.log (U : ℝ)
                = 2 * Real.log (U : ℝ) * ((U : ℝ) ^ (1 / 2 : ℝ) * 1) := by ring
              _ ≤ 2 * (1 + Real.log (U : ℝ)) ^ 4 *
                    ((U : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two)
                    (mul_le_mul_of_nonneg_left hq1 (by positivity))
                    (by positivity) (by positivity)
        _ ≤ 2 * (1 + Real.log (U : ℝ)) ^ 4 * M :=
            mul_le_mul_of_nonneg_left (by dsimp [M]; exact le_add_of_nonneg_left (by positivity))
              (by positivity)
    have hprefix_le : ∀ K : ℕ, 2 ≤ K → K ≤ U → ‖∑ n ∈ Icc 1 K, g n‖ ≤ B / 2 := fun K hK2 hKU ↦ by
      have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      have hKU_real : (K : ℝ) ≤ (U : ℝ) := by exact_mod_cast hKU
      have hβ_zero : |β - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
        dsimp [β]; rw [sub_self, abs_zero]; positivity
      have hv := vonMangoldt_expSum_bound_int hK_real hq hcop hβ_zero
      rw [Nat.floor_natCast] at hv
      have hlogK : 1 + Real.log (K : ℝ) ≤ 1 + Real.log (U : ℝ) :=
        add_le_add_right (Real.log_le_log (by positivity) hKU_real) 1
      have hMK : (K : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (K : ℝ) ^ (4 / 5 : ℝ) +
            (K : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ M :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hKU_real (by positivity))
          (Real.rpow_le_rpow (by positivity) hKU_real (by norm_num)))
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hKU_real (by norm_num))
            (by positivity))
      exact hv.trans ((mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hlogK 4) (by norm_num)) hMK
        (by positivity) (by positivity)).trans_eq (by dsimp [B]; ring))
    have hpart_le : ∀ X ∈ Ico (L + 1) (U + 1), ‖∑ j ∈ Ico (L + 1) (X + 1), g j‖ ≤ B :=
      fun X hX ↦ by
        rcases mem_Ico.mp hX with ⟨hLX, hXU⟩
        have hIcc_eq : Ico (L + 1) (X + 1) = Icc (L + 1) X := by ext; simp [mem_Ico, mem_Icc]
        have hunion : Icc 1 L ∪ Icc (L + 1) X = Icc 1 X := by
          ext; simp only [mem_union, mem_Icc]; omega
        have hdisj : Disjoint (Icc 1 L) (Icc (L + 1) X) := disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [mem_Icc] at h1 h2; omega
        have hsub_sum : ∑ j ∈ Icc (L + 1) X, g j = (∑ j ∈ Icc 1 X, g j) - ∑ j ∈ Icc 1 L, g j := by
          rw [← hunion, sum_union hdisj]; abel
        rw [hIcc_eq, hsub_sum]
        exact (norm_sub_le _ _).trans
          ((add_le_add (hprefix_le X (by omega) (by omega))
            (hprefix_le L hL (by omega))).trans_eq (by ring))
    have habel_le : ‖∑ n ∈ Icc (L + 1) U, f n • g n‖ ≤ B := by
      have hIco : Icc (L + 1) U = Ico (L + 1) (U + 1) := by ext; simp [mem_Icc, mem_Ico]
      rw [hIco, Finset.sum_Ico_by_parts_Ico f g (by omega : L + 1 < U + 1)]
      simp only [Nat.add_sub_cancel]
      have hf_pos : ∀ k : ℕ, 2 ≤ k → 0 < f k := fun k hk ↦
        one_div_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < k)))
      have hf_anti : ∀ i ∈ Ico (L + 1) U, f (i + 1) ≤ f i := fun i hi ↦ by
        have hi2 : 2 ≤ i := by have := (mem_Ico.mp hi).1; omega
        exact one_div_le_one_div_of_le (Real.log_pos (by exact_mod_cast (by omega : 1 < i)))
          (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ i))
      have h1 : ‖f U • ∑ j ∈ Ico (L + 1) (U + 1), g j‖ ≤ f U * B := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hf_pos U (by omega))]
        exact mul_le_mul_of_nonneg_left (hpart_le U (mem_Ico.mpr ⟨by omega, by omega⟩))
          (hf_pos U (by omega)).le
      have h2 : ‖∑ i ∈ Ico (L + 1) U, (f (i + 1) - f i) • ∑ j ∈ Ico (L + 1) (i + 1), g j‖ ≤
          (f (L + 1) - f U) * B := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ i ∈ Ico (L + 1) U,
            ‖(f (i + 1) - f i) • ∑ j ∈ Ico (L + 1) (i + 1), g j‖ ≤ (f i - f (i + 1)) * B :=
          fun i hi ↦ by
            have hiU : i ∈ Ico (L + 1) (U + 1) :=
              mem_Ico.mpr ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2.trans_le (Nat.le_succ U)⟩
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hf_anti i hi)), neg_sub]
            exact mul_le_mul_of_nonneg_left (hpart_le i hiU) (sub_nonneg.mpr (hf_anti i hi))
        exact (sum_le_sum hterm).trans_eq
          ((sum_mul _ _ B).symm.trans (by rw [sum_Ico_sub_succ f (by omega : L + 1 ≤ U)]))
      have hfL1_le1 : f (L + 1) ≤ 1 := by
        dsimp [f]
        have hexp : Real.exp 1 ≤ ((L + 1 : ℕ) : ℝ) :=
          Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans
            (by exact_mod_cast (by omega : 3 ≤ L + 1)))
        have hlog1 : 1 ≤ Real.log ((L + 1 : ℕ) : ℝ) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
        exact div_le_one_of_le₀ hlog1 (by linarith)
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans
        ((by ring_nf; exact le_rfl : f U * B + (f (L + 1) - f U) * B ≤ f (L + 1) * B).trans
          (mul_le_of_le_one_left hB_nn hfL1_le1)))
    have htri : ‖∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, CircleMethod.stdExp ((p : ℝ) * β)‖ ≤
        ‖(∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, CircleMethod.stdExp ((p : ℝ) * β)) -
          ∑ n ∈ Icc (L + 1) U, f n • g n‖ + ‖∑ n ∈ Icc (L + 1) U, f n • g n‖ := by
      simpa using norm_add_le
        ((∑ p ∈ (Icc (L + 1) U).filter Nat.Prime, CircleMethod.stdExp ((p : ℝ) * β)) -
          ∑ n ∈ Icc (L + 1) U, f n • g n)
        (∑ n ∈ Icc (L + 1) U, f n • g n)
    exact htri.trans ((add_le_add hprime_diff habel_le).trans_eq (by dsimp [B, M]; ring))

/-! ### 4. Bilinear oscillatory prime-sum bound (`main.tex:233-239, 255-259`) -/

/-- **Bilinear oscillatory prime-sum bound** (`main.tex:233-239, 255-259`):
summing `norm_sum_Icc_prime_stdExp_le` over smooth pairs $(m_1, m_2) \in P \subseteq
[1, \lfloor N^{1/7}\rfloor_+]^2$ with nonzero numerator $A(m_1, m_2)$ satisfying
$|A(m_1, m_2)| < q$ bounds the normalized sum by $608 (1 + \log N)^4 / N^{1/35}$. -/
theorem norm_oscBilinear_prime_stdExp_le {N : ℕ} (hN : 4 ≤ N)
    (hL2 : 2 ≤ ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊) {P : Finset (ℕ × ℕ)}
    (hP : P ⊆ Icc 1 ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊ ×ˢ Icc 1 ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊)
    (c : ℕ × ℕ → ℂ) (hc : ∀ x ∈ P, ‖c x‖ ≤ 1)
    (A : ℕ × ℕ → ℤ) (hA : ∀ x ∈ P, A x ≠ 0 ∧ (A x).natAbs < bertrandPrimeQ N) :
    (1 / (2 * (N : ℝ))) *
      ‖∑ x ∈ P, c x *
        ∑ p ∈ (Icc (⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊ + 1) (min (N / x.1) (N / x.2))).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) * ((A x : ℝ) / (bertrandPrimeQ N : ℝ)))‖ ≤
      608 * (1 + Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 35 : ℝ) := by
  set L := ⌊(N : ℝ) ^ (6 / 7 : ℝ)⌋₊
  set M₇ := ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊
  set q := bertrandPrimeQ N
  obtain ⟨hq_lo, hq_hi⟩ := bertrandPrimeQ_bounds hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let ψ (k : ℕ) : ℝ :=
    ((N : ℝ) / (k : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + ((N : ℝ) / (k : ℝ)) ^ (4 / 5 : ℝ) +
      ((N : ℝ) / (k : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
  have hψ_nn : ∀ k : ℕ, 0 ≤ ψ k := fun k ↦ by dsimp [ψ]; positivity
  have hterm_x : ∀ x ∈ P,
      ‖c x * ∑ p ∈ (Icc (L + 1) (min (N / x.1) (N / x.2))).filter Nat.Prime,
          CircleMethod.stdExp ((p : ℝ) * ((A x : ℝ) / (q : ℝ)))‖ ≤
        152 * (1 + Real.log (N : ℝ)) ^ 4 * ψ (max x.1 x.2) := fun x hx ↦ by
    set U := min (N / x.1) (N / x.2)
    have hcop := isCoprime_of_ne_zero_of_natAbs_lt_prime (bertrandPrimeQ_prime N)
      (hA x hx).1 (hA x hx).2
    have hosc := norm_sum_Icc_prime_stdExp_le (U := U) hL2 (bertrandPrimeQ_pos N) hcop
    have hU_le_N : max 1 U ≤ N :=
      max_le (by omega) ((min_le_left _ _).trans (Nat.div_le_self N x.1))
    have hlog_le : 1 + Real.log ((max 1 U : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) :=
      add_le_add_right (Real.log_le_log (by positivity) (by exact_mod_cast hU_le_N)) 1
    have hU_le_div : (U : ℝ) ≤ (N : ℝ) / ((max x.1 x.2 : ℕ) : ℝ) := by
      rcases le_total x.1 x.2 with hle | hle
      · rw [max_eq_right hle]
        exact (Nat.cast_le.mpr (min_le_right _ _)).trans Nat.cast_div_le
      · rw [max_eq_left hle]
        exact (Nat.cast_le.mpr (min_le_left _ _)).trans Nat.cast_div_le
    have hM_le : (U : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ)) + (U : ℝ) ^ (4 / 5 : ℝ) +
          (U : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤ ψ (max x.1 x.2) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hU_le_div (by positivity))
        (Real.rpow_le_rpow (by positivity) hU_le_div (by norm_num)))
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hU_le_div (by norm_num))
          (by positivity))
    have hlogU_nn : 0 ≤ 1 + Real.log ((max 1 U : ℕ) : ℝ) :=
      add_nonneg zero_le_one (Real.log_natCast_nonneg _)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc x hx)).trans
      (hosc.trans (mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hlogU_nn hlog_le 4) (by norm_num))
        hM_le (by positivity) (by positivity)))
  have hpsi_mul : ∀ m ∈ Icc 1 M₇, (m : ℝ) * ψ m ≤ 4 * (N : ℝ) ^ (29 / 35 : ℝ) := fun m hm ↦ by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hm).1
    have hm_hi : (m : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
      (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans (Nat.floor_le (by positivity))
    have hq_inv : (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg q), Real.rpow_neg hN_pos.le]
      refine inv_anti₀ (Real.rpow_pos_of_pos hN_pos _) ?_
      have h1 : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by simpa [Real.sqrt_eq_rpow] using hq_lo) (by norm_num)
      rwa [← Real.rpow_mul hN_pos.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h1
    have ht1 : (m : ℝ) * (((N : ℝ) / (m : ℝ)) * (q : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        (N : ℝ) ^ (29 / 35 : ℝ) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']
      calc (N : ℝ) * (q : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hq_inv hN_pos.le
        _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
        _ ≤ (N : ℝ) ^ (29 / 35 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have ht2 : (m : ℝ) * ((N : ℝ) / (m : ℝ)) ^ (4 / 5 : ℝ) ≤ (N : ℝ) ^ (29 / 35 : ℝ) := by
      rw [Real.div_rpow hN_pos.le hm_pos.le,
        show (m : ℝ) * ((N : ℝ) ^ (4 / 5 : ℝ) / (m : ℝ) ^ (4 / 5 : ℝ)) =
          (N : ℝ) ^ (4 / 5 : ℝ) * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(4 / 5 : ℝ))) by
            rw [Real.rpow_one, Real.rpow_neg hm_pos.le]; ring,
        ← Real.rpow_add hm_pos, show (1 : ℝ) + -(4 / 5 : ℝ) = 1 / 5 by norm_num]
      calc (N : ℝ) ^ (4 / 5 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ)
          ≤ (N : ℝ) ^ (4 / 5 : ℝ) * ((N : ℝ) ^ (1 / 7 : ℝ)) ^ (1 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hm_hi (by norm_num))
              (by positivity)
        _ = (N : ℝ) ^ (29 / 35 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]; norm_num
    have ht3 : (m : ℝ) * (((N : ℝ) / (m : ℝ)) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) ≤
        2 * (N : ℝ) ^ (29 / 35 : ℝ) := by
      have hq_up : (q : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg q)
                (by simpa [Real.sqrt_eq_rpow] using hq_hi) (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow zero_le_two (by positivity)
          _ ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul hN_pos.le, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num]
              exact mul_le_mul_of_nonneg_right
                ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                  (Real.rpow_one 2)) (by positivity)
      rw [Real.div_rpow hN_pos.le hm_pos.le,
        show (m : ℝ) * (((N : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ)) *
              (q : ℝ) ^ (1 / 2 : ℝ)) =
          (N : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-(1 / 2 : ℝ))) *
            (q : ℝ) ^ (1 / 2 : ℝ) by rw [Real.rpow_one, Real.rpow_neg hm_pos.le]; ring,
        ← Real.rpow_add hm_pos, show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num]
      calc (N : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
          ≤ (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) ^ (1 / 7 : ℝ)) ^ (1 / 2 : ℝ) *
              (2 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm_pos.le hm_hi (by norm_num))
                (by positivity))
              hq_up (by positivity) (by positivity)
        _ = 2 * (N : ℝ) ^ (23 / 28 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]
            calc (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 7 * (1 / 2) : ℝ) *
                  (2 * (N : ℝ) ^ (1 / 4 : ℝ))
                = 2 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 14 : ℝ) *
                    (N : ℝ) ^ (1 / 4 : ℝ)) := by norm_num; ring
              _ = 2 * (N : ℝ) ^ (23 / 28 : ℝ) := by
                  rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num
        _ ≤ 2 * (N : ℝ) ^ (29 / 35 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
              zero_le_two
    dsimp [ψ]; linarith
  have hsum_P : ∑ x ∈ P, ψ (max x.1 x.2) ≤ 8 * (N : ℝ) ^ (34 / 35 : ℝ) := by
    have hprod_le : ∑ x ∈ Icc 1 M₇ ×ˢ Icc 1 M₇, ψ (max x.1 x.2) ≤
        2 * ∑ m₁ ∈ Icc 1 M₇, (m₁ : ℝ) * ψ m₁ := by
      rw [sum_product]
      have hsplit_max : ∀ m₁ ∈ Icc 1 M₇, ∀ m₂ ∈ Icc 1 M₇,
          ψ (max m₁ m₂) ≤ (if m₂ ≤ m₁ then ψ m₁ else 0) + (if m₁ ≤ m₂ then ψ m₂ else 0) :=
        fun m₁ _ m₂ _ ↦ by
          rcases le_total m₂ m₁ with hle | hle
          · rw [max_eq_left hle, ite_eq_left hle]
            exact le_add_of_nonneg_right (by by_cases h : m₁ ≤ m₂ <;> simp [h, hψ_nn])
          · rw [max_eq_right hle, ite_eq_left hle]
            exact le_add_of_nonneg_left (by by_cases h : m₂ ≤ m₁ <;> simp [h, hψ_nn])
      refine (sum_le_sum fun m₁ hm₁ ↦ sum_le_sum fun m₂ hm₂ ↦ hsplit_max m₁ hm₁ m₂ hm₂).trans_eq ?_
      simp_rw [sum_add_distrib]
      have hhalf : ∀ k ∈ Icc 1 M₇, ∑ j ∈ Icc 1 M₇, (if j ≤ k then ψ k else 0) = (k : ℝ) * ψ k :=
        fun k hk ↦ by
          rw [← sum_filter, show (Icc 1 M₇).filter (· ≤ k) = Icc 1 k by
            ext u; simp only [Finset.mem_filter, mem_Icc]; have := (mem_Icc.mp hk).2; omega,
            sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul]
      rw [sum_congr rfl hhalf, sum_comm, sum_congr rfl hhalf, ← two_mul]
    have hM₇_le : (M₇ : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) := Nat.floor_le (by positivity)
    calc ∑ x ∈ P, ψ (max x.1 x.2)
        ≤ ∑ x ∈ Icc 1 M₇ ×ˢ Icc 1 M₇, ψ (max x.1 x.2) :=
          sum_le_sum_of_subset_of_nonneg hP fun _ _ _ ↦ hψ_nn _
      _ ≤ 2 * ∑ m₁ ∈ Icc 1 M₇, (m₁ : ℝ) * ψ m₁ := hprod_le
      _ ≤ 2 * ((M₇ : ℝ) * (4 * (N : ℝ) ^ (29 / 35 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          refine (sum_le_card_nsmul (Icc 1 M₇) _ _ hpsi_mul).trans_eq ?_
          rw [Nat.card_Icc, show M₇ + 1 - 1 = M₇ by omega, nsmul_eq_mul]
      _ ≤ 2 * ((N : ℝ) ^ (1 / 7 : ℝ) * (4 * (N : ℝ) ^ (29 / 35 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₇_le (by positivity)) zero_le_two
      _ = 8 * (N : ℝ) ^ (34 / 35 : ℝ) := by
          calc 2 * ((N : ℝ) ^ (1 / 7 : ℝ) * (4 * (N : ℝ) ^ (29 / 35 : ℝ)))
              = 8 * ((N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (29 / 35 : ℝ)) := by ring
            _ = 8 * (N : ℝ) ^ (34 / 35 : ℝ) := by rw [← Real.rpow_add hN_pos]; norm_num
  have hN_split : (N : ℝ) = (N : ℝ) ^ (34 / 35 : ℝ) * (N : ℝ) ^ (1 / 35 : ℝ) := by
    rw [← Real.rpow_add hN_pos]; norm_num
  calc (1 / (2 * (N : ℝ))) *
        ‖∑ x ∈ P, c x * ∑ p ∈ (Icc (L + 1) (min (N / x.1) (N / x.2))).filter Nat.Prime,
            CircleMethod.stdExp ((p : ℝ) * ((A x : ℝ) / (q : ℝ)))‖
      ≤ (1 / (2 * (N : ℝ))) *
          (152 * (1 + Real.log (N : ℝ)) ^ 4 * ∑ x ∈ P, ψ (max x.1 x.2)) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [mul_sum]; exact sum_le_sum hterm_x
    _ ≤ (1 / (2 * (N : ℝ))) *
          (152 * (1 + Real.log (N : ℝ)) ^ 4 * (8 * (N : ℝ) ^ (34 / 35 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_P (by positivity)) (by positivity)
    _ = 608 * (1 + Real.log (N : ℝ)) ^ 4 / (N : ℝ) ^ (1 / 35 : ℝ) := by
        have hp1 : (N : ℝ) ^ (1 / 35 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
        rw [eq_div_iff hp1]
        calc (1 / (2 * (N : ℝ))) *
              (152 * (1 + Real.log (N : ℝ)) ^ 4 * (8 * (N : ℝ) ^ (34 / 35 : ℝ))) *
              (N : ℝ) ^ (1 / 35 : ℝ)
            = 608 * (1 + Real.log (N : ℝ)) ^ 4 *
                (((N : ℝ) ^ (34 / 35 : ℝ) * (N : ℝ) ^ (1 / 35 : ℝ)) / (N : ℝ)) := by ring
          _ = 608 * (1 + Real.log (N : ℝ)) ^ 4 := by
                rw [← hN_split, div_self hN_pos.ne', mul_one]

theorem natAbs_mul_add_lt_bertrandPrimeQ {N m₁ m₂ p₁ p₂ : ℕ} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hm₁ : m₁ ≤ ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊) (hm₂ : m₂ ≤ ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊)
    (hp₁ : (p₁ : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ))
    (hp₂ : (p₂ : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ))
    (hq : 2 * Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) < (bertrandPrimeQ N : ℝ)) :
    ((m₁ : ℤ) * (p₁ : ℤ) + s * ((m₂ : ℤ) * (p₂ : ℤ))).natAbs < bertrandPrimeQ N := by
  have hprod : ∀ {m p : ℕ}, m ≤ ⌊(N : ℝ) ^ (1 / 7 : ℝ)⌋₊ →
      (p : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ) →
      (m : ℝ) * (p : ℝ) ≤ Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) := fun {m p} hm hp ↦ by
    have hmr : (m : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
      (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
    calc (m : ℝ) * (p : ℝ)
        ≤ (N : ℝ) ^ (1 / 7 : ℝ) * (Real.exp 16 * (N : ℝ) ^ (1 / 7 : ℝ)) :=
          mul_le_mul hmr hp (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp 16 * ((N : ℝ) ^ (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by ring
      _ = Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) := by
          rcases eq_or_lt_of_le (Nat.cast_nonneg N : (0 : ℝ) ≤ (N : ℝ)) with h0 | hpos
          · rw [← h0]; norm_num
          · rw [← Real.rpow_add hpos]; norm_num
  have h1 := hprod hm₁ hp₁
  have h2 := hprod hm₂ hp₂
  have habs_s : |(s : ℝ)| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs : (((m₁ : ℤ) * (p₁ : ℤ) + s * ((m₂ : ℤ) * (p₂ : ℤ))).natAbs : ℝ) <
      (bertrandPrimeQ N : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast
    calc |(m₁ : ℝ) * (p₁ : ℝ) + (s : ℝ) * ((m₂ : ℝ) * (p₂ : ℝ))|
        ≤ |(m₁ : ℝ) * (p₁ : ℝ)| + |(s : ℝ) * ((m₂ : ℝ) * (p₂ : ℝ))| := abs_add_le _ _
      _ = (m₁ : ℝ) * (p₁ : ℝ) + (m₂ : ℝ) * (p₂ : ℝ) := by
          rw [abs_of_nonneg (by positivity), abs_mul, habs_s, one_mul,
            abs_of_nonneg (by positivity)]
      _ ≤ 2 * Real.exp 16 * (N : ℝ) ^ (2 / 7 : ℝ) := by linarith
      _ < (bertrandPrimeQ N : ℝ) := hq
  exact_mod_cast habs

end Papers.arxiv_2401_16256
