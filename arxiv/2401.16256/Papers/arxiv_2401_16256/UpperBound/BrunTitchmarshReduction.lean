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

public import Papers.arxiv_2401_16256.Defs
import PaperLib.NumberTheory.Sieve.IntervalBrunTitchmarsh
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Brun–Titchmarsh Reduction and Moment Concentration (`arXiv:2401.16256`, Sections 3.1 & 3.2)

Deterministic Brun–Titchmarsh reduction of `maxCondVarGrid` (`main.tex:294-317`) and finite-$N$
conditional $2k$-th moment concentration for `maxRoughTrigPoly` (`main.tex:435-456`) in Seth Hardy,
*Bounds for exponential sums with random multiplicative coefficients* (`arXiv:2401.16256`).

## Main declarations

- `Papers.arxiv_2401_16256.eventually_maxCondVarGrid_le_add_rpow`,
  `Papers.arxiv_2401_16256.eventually_maxCondVarGrid_le`: Proposition `\ref{p:mainprop}`
  reduction from Lemmas `\ref{l:novariation}` and `\ref{l:variation}` (`main.tex:294-317`).
- `Papers.arxiv_2401_16256.probReal_maxRoughTrigPoly_gt_le`: finite-$N$ conditional $2k$-th
  moment tail bound (`\label{s:completionoft2}`, `main.tex:435-456`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.RandomMultiplicative Finset Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2401_16256

private lemma div_rpow_pointEight {x : ℝ} (hx : 0 < x) : x / x ^ (0.8 : ℝ) = x ^ (0.2 : ℝ) := by
  rw [div_eq_iff (Real.rpow_pos_of_pos hx _).ne', ← Real.rpow_add hx,
    show (0.2 : ℝ) + 0.8 = 1 by norm_num, Real.rpow_one]

private noncomputable def blockPr (N r : ℕ) : Finset ℕ :=
  (Icc 1 ⌊(N : ℝ) / (r : ℝ)⌋₊).filter (fun p : ℕ ↦ (N : ℝ) / ((r : ℝ) + 1) < (p : ℝ) ∧ p.Prime)

private def resB (q a p : ℕ) : ℕ := if q = 1 then 1 else (p * a) % q

private lemma resB_props {q a p : ℕ} (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hp : Nat.Coprime p q) :
    resB q a p ∈ (Icc 1 q).filter (Nat.Coprime · q) ∧ p * a ≡ resB q a p [MOD q] := by
  by_cases hq1 : q = 1
  · subst hq1; exact ⟨by simp [resB], Nat.modEq_one⟩
  · have hcop : Nat.Coprime ((p * a) % q) q := by
      have h1 : Nat.gcd ((p * a) % q) q = Nat.gcd (p * a) q := by
        conv_rhs => rw [Nat.gcd_comm, Nat.gcd_rec]
      rw [Nat.Coprime, h1]; exact hp.mul_left ha
    have hne0 : (p * a) % q ≠ 0 := fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hcop; omega
    rw [resB, ite_eq_right hq1]; exact ⟨Finset.mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega, (Nat.mod_lt _ (by omega)).le⟩, hcop⟩, (Nat.mod_modEq (p * a) q).symm⟩

private lemma stdExp_mul_div_add_eq_resB {q a p m : ℕ} (hq : 1 ≤ q) (δ : ℝ) :
    CircleMethod.stdExp ((m : ℝ) * ((p : ℝ) * (a : ℝ) / (q : ℝ) + δ)) =
      CircleMethod.stdExp ((m : ℝ) * ((resB q a p : ℝ) / (q : ℝ) + δ)) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (p : ℝ) * a / q = (resB q a p : ℝ) / q + k := by
    by_cases hq1 : q = 1
    · refine ⟨(p * a : ℤ) - 1, ?_⟩; rw [hq1, resB, ite_eq_left rfl]; push_cast; ring
    · refine ⟨(((p * a) / q : ℕ) : ℤ), ?_⟩; rw [resB, ite_eq_right hq1]
      have hdiv : ((p * a : ℕ) : ℝ) = q * (((p * a) / q : ℕ) : ℝ) + (((p * a) % q : ℕ) : ℝ) := by
        exact_mod_cast (Nat.div_add_mod (p * a) q).symm
      rw [← Nat.cast_mul, hdiv, add_div, mul_div_cancel_left₀ _ hq0, Int.cast_natCast]; ring
  rw [show (m : ℝ) * ((p : ℝ) * a / q + δ) =
      (m : ℝ) * ((resB q a p : ℝ) / q + δ) + (((m : ℤ) * k : ℤ) : ℝ) by
    rw [hk]; push_cast; ring, CircleMethod.stdExp_add_intCast]

private lemma card_blockPr_le {N r : ℕ} (hr1 : 1 ≤ r) :
    ((blockPr N r).card : ℝ) ≤ (N : ℝ) / (r : ℝ) - (N : ℝ) / ((r : ℝ) + 1) + 1 := by
  set x : ℝ := (N : ℝ) / ((r : ℝ) + 1); set z : ℝ := (N : ℝ) / (r : ℝ)
  have hxz : x ≤ z := div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by exact_mod_cast hr1)
    (by linarith)
  have hsub : blockPr N r ⊆ Icc (⌊x⌋₊ + 1) ⌊z⌋₊ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hx_lt, _⟩
    have : ⌊x⌋₊ < p := (Nat.floor_lt (by positivity)).mpr hx_lt
    exact mem_Icc.mpr ⟨by omega, (mem_Icc.mp hp_icc).2⟩
  have hcast : ((blockPr N r).card : ℝ) ≤ (⌊z⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) :=
    (Nat.cast_le.mpr ((card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega))).trans_eq
      (Nat.cast_sub (Nat.floor_mono hxz))
  linarith [Nat.floor_le (show 0 ≤ z by positivity), Nat.lt_floor_add_one x]

private lemma two_pow_hundred_rpow_bounds {N : ℕ} (hN : 2 ^ 100 ≤ N) :
    (0 : ℝ) < (N : ℝ) ∧ 1 ≤ Real.log (N : ℝ) ∧ (32 : ℝ) ≤ (N : ℝ) ^ (0.05 : ℝ) ∧
      (2 ^ 30 : ℝ) ≤ (N : ℝ) ^ (0.3 : ℝ) ∧ (2 ^ 60 : ℝ) ≤ (N : ℝ) ^ (0.6 : ℝ) := by
  have hN_real : ((2 : ℝ) ^ 100) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_real
  have hlog : 1 ≤ Real.log (N : ℝ) := (Real.log_exp 1).symm.trans_le <|
    Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hrpow_ge (e : ℝ) (he : 0 ≤ e) (k : ℕ) (hk : (k : ℝ) = 100 * e) :
      (2 : ℝ) ^ k ≤ (N : ℝ) ^ e := by
    rw [← Real.rpow_natCast 2 k, hk, Real.rpow_mul (by norm_num),
      show (2 : ℝ) ^ (100 : ℝ) = (2 : ℝ) ^ (100 : ℕ) by norm_num]
    exact Real.rpow_le_rpow (by positivity) hN_real he
  refine ⟨hN_pos, hlog, ?_, hrpow_ge 0.3 (by norm_num) 30 (by norm_num),
    hrpow_ge 0.6 (by norm_num) 60 (by norm_num)⟩
  simpa only [show (2 : ℝ) ^ 5 = 32 by norm_num] using hrpow_ge 0.05 (by norm_num) 5 (by norm_num)

private lemma coprime_prime_of_blockPr {N q r p : ℕ} (hN : 2 ^ 100 ≤ N)
    (hq : q ∈ Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊)
    (hr : r ∈ Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊) (hp : p ∈ blockPr N r) : Nat.Coprime p q := by
  obtain ⟨hN_pos, _, _, hN03, _⟩ := two_pow_hundred_rpow_bounds hN
  rcases mem_Icc.mp hq with ⟨hq1, hq_hi⟩; rcases mem_Icc.mp hr with ⟨hr1, hr_hi⟩
  rcases Finset.mem_filter.mp hp with ⟨_, hp_gt, hpp⟩
  have hq_le : (q : ℝ) ≤ 16 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := (Nat.cast_le.mpr hq_hi).trans (Nat.floor_le (by positivity))
    rw [← Real.sqrt_eq_rpow]; nlinarith [Real.pi_lt_four, Real.sqrt_nonneg (N : ℝ)]
  have hr1_le : (r : ℝ) + 1 ≤ 2 * (N : ℝ) ^ (0.2 : ℝ) := by
    linarith [(Nat.cast_le.mpr hr_hi).trans (Nat.floor_le (by positivity)),
      show (1 : ℝ) ≤ r by exact_mod_cast hr1]
  have hp_lo : (N : ℝ) / (2 * (N : ℝ) ^ (0.2 : ℝ)) < (p : ℝ) :=
    (div_le_div_of_nonneg_left hN_pos.le (by positivity) hr1_le).trans_lt hp_gt
  have hsplit : (N : ℝ) ^ (0.3 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) =
      (N : ℝ) / (N : ℝ) ^ (0.2 : ℝ) := by
    rw [eq_div_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      ← Real.rpow_add hN_pos, show (0.3 : ℝ) + 1 / 2 + 0.2 = 1 by norm_num, Real.rpow_one]
  have hq_lt_p : (q : ℝ) < (p : ℝ) := by
    calc (q : ℝ) ≤ 16 * (N : ℝ) ^ (1 / 2 : ℝ) := hq_le
      _ < ((2 ^ 30 : ℝ) / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr; norm_num
      _ ≤ ((N : ℝ) ^ (0.3 : ℝ) / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = (N : ℝ) / (2 * (N : ℝ) ^ (0.2 : ℝ)) := by
          rw [div_mul_eq_mul_div, hsplit, div_div, mul_comm _ (2 : ℝ)]
      _ < (p : ℝ) := hp_lo
  exact hpp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq1 (by exact_mod_cast hq_lt_p))

private lemma card_sub_interval_bt_le {S : Finset ℕ} {q a b N : ℕ} {x z c : ℝ}
    (hN : 2 ^ 100 ≤ N) (hq : 1 ≤ q) (ha : Nat.Coprime a q) (hx : 0 ≤ x) (hc : 0 < c)
    (hzx_q : (N : ℝ) ^ c ≤ (z - x) / (q : ℝ))
    (hsub : S ⊆ (Icc 1 ⌊z⌋₊).filter (fun p ↦ x < (p : ℝ) ∧ p.Prime ∧ p * a ≡ b [MOD q])) :
    (S.card : ℝ) ≤ (9 / c) * (z - x) / ((q.totient : ℝ) * Real.log (N : ℝ)) := by
  obtain ⟨hN_pos, hlog1, _, _, _⟩ := two_pow_hundred_rpow_bounds hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq_lt : (q : ℝ) < z - x := (one_lt_div hq_pos).mp <|
    (Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) hc).trans_le hzx_q
  have hzx_nn : 0 ≤ z - x := by linarith
  have hlog_zx : c * Real.log (N : ℝ) ≤ Real.log ((z - x) / (q : ℝ)) :=
    (Real.log_rpow hN_pos c).symm.trans_le (Real.log_le_log (by positivity) hzx_q)
  have hbt := (Nat.cast_le.mpr (card_le_card hsub)).trans
    (Nat.card_filter_Icc_prime_mul_modEq_interval_le hq ha b hx hq_lt)
  have hdiv : 9 * ((z - x) / ((q.totient : ℝ) * Real.log ((z - x) / (q : ℝ)))) ≤
      9 * ((z - x) / ((q.totient : ℝ) * (c * Real.log (N : ℝ)))) := by gcongr
  exact hbt.trans (hdiv.trans_eq (by field_simp [hc.ne', htot_pos.ne', hlog_pos.ne']))

private lemma norm_sq_le_two_mul_sq_add_two_mul_sq (A B : ℂ) :
    ‖A‖ ^ 2 ≤ 2 * ‖B‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
  have htri : ‖A‖ ≤ ‖B‖ + ‖A - B‖ := by simpa only [add_sub_cancel] using norm_add_le B (A - B)
  linarith [pow_le_pow_left₀ (norm_nonneg A) htri 2, two_mul_le_add_sq ‖B‖ ‖A - B‖,
    show (‖B‖ + ‖A - B‖) ^ 2 = ‖B‖ ^ 2 + 2 * ‖B‖ * ‖A - B‖ + ‖A - B‖ ^ 2 by ring]

private lemma condVarSum_le_blocks {Ω : Type*} (f : ℕ → Ω → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (ω : Ω) (θ : ℝ) :
    condVarSum f N ω θ ≤
      (1 / (N : ℝ)) * ∑ r ∈ Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊, ∑ p ∈ blockPr N r,
        ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2 := by
  rw [condVarSum_def]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set P_rough := (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (0.8 : ℝ) ≤ (p : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmaps : ∀ p ∈ P_rough, N / p ∈ Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, _, hp_lo⟩
    rcases mem_Icc.mp hp_icc with ⟨hp1, hpN⟩
    have hdiv_le := (div_le_div_of_nonneg_left hN_pos.le (by positivity) hp_lo).trans_eq
      (div_rpow_pointEight hN_pos)
    exact mem_Icc.mpr ⟨Nat.div_pos hpN hp1, Nat.le_floor (Nat.cast_div_le.trans hdiv_le)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ N / p) hmaps]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
  intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp_rough, hdiv⟩
  rcases Finset.mem_filter.mp hp_rough with ⟨hp_icc, hpp, _⟩
  have hp1 : 1 ≤ p := (mem_Icc.mp hp_icc).1; have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
  have hlt_mul : N < p * (r + 1) := by
    have h := Nat.lt_div_mul_add (a := N) hp1; rw [hdiv] at h; linarith
  have hp_le : p ≤ ⌊(N : ℝ) / (r : ℝ)⌋₊ := Nat.le_floor <| by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hr1), ← hdiv]
    exact_mod_cast (by rw [mul_comm]; exact Nat.div_mul_le_self N p)
  exact Finset.mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hp1, hp_le⟩, (div_lt_iff₀ (by positivity)).mpr (by exact_mod_cast hlt_mul), hpp⟩

private lemma block_length_bounds {N r : ℕ} (hN : 2 ^ 100 ≤ N)
    (hr : r ∈ Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊) :
    (N : ℝ) / (r : ℝ) - (N : ℝ) / ((r : ℝ) + 1) = (N : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) ∧
      (N : ℝ) ^ (0.6 : ℝ) / 2 ≤ (N : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) := by
  obtain ⟨hN_pos, _, _, _, _⟩ := two_pow_hundred_rpow_bounds hN
  rcases mem_Icc.mp hr with ⟨hr1, hr_hi⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr_le : (r : ℝ) ≤ (N : ℝ) ^ (0.2 : ℝ) :=
    (Nat.cast_le.mpr hr_hi).trans (Nat.floor_le (by positivity))
  refine ⟨by field_simp; ring, ?_⟩
  have hrr1 : (r : ℝ) * ((r : ℝ) + 1) ≤ 2 * (N : ℝ) ^ (0.4 : ℝ) := by
    have h1 : (r : ℝ) + 1 ≤ 2 * (r : ℝ) := by linarith [show (1 : ℝ) ≤ r by exact_mod_cast hr1]
    calc (r : ℝ) * ((r : ℝ) + 1) ≤ (r : ℝ) * (2 * (r : ℝ)) := by gcongr
      _ = 2 * ((r : ℝ) * (r : ℝ)) := by ring
      _ ≤ 2 * ((N : ℝ) ^ (0.2 : ℝ) * (N : ℝ) ^ (0.2 : ℝ)) := by gcongr
      _ = 2 * (N : ℝ) ^ (0.4 : ℝ) := by
          rw [← Real.rpow_add hN_pos, show (0.2 : ℝ) + 0.2 = 0.4 by norm_num]
  have hdiv04 : (N : ℝ) / (N : ℝ) ^ (0.4 : ℝ) = (N : ℝ) ^ (0.6 : ℝ) := by
    rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
      show (0.6 : ℝ) + 0.4 = 1 by norm_num, Real.rpow_one]
  rw [← hdiv04, div_div, mul_comm _ (2 : ℝ)]
  exact div_le_div_of_nonneg_left hN_pos.le (by positivity) hrr1

private lemma condVarSum_le_of_dirichletGrid_zero {Ω : Type*} (f : ℕ → Ω → ℂ) {N q a : ℕ}
    (hN : 2 ^ 100 ≤ N) (hq : q ∈ Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊)
    (ha : a ∈ (Icc 1 q).filter (Nat.Coprime · q)) (ω : Ω) :
    condVarSum f N ω ((a : ℝ) / (q : ℝ)) ≤ 180 * noVariationSum f N q ω := by
  obtain ⟨hN_pos, hlog_ge1, hN005, _, _⟩ := two_pow_hundred_rpow_bounds hN
  have hN1 : 1 ≤ N := by omega
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  have hq_le : (q : ℝ) ≤ 16 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le (by positivity))
    rw [← Real.sqrt_eq_rpow]; nlinarith [Real.pi_lt_four, Real.sqrt_nonneg (N : ℝ)]
  refine (condVarSum_le_blocks f hN1 ω ((a : ℝ) / (q : ℝ))).trans ?_
  rw [noVariationSum_def, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.mp hr).1
  obtain ⟨hzx_eq, hzx_lo⟩ := block_length_bounds hN hr
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ resB q a p)
      (fun p hp ↦ (resB_props hq1 ha_cop (coprime_prime_of_blockPr hN hq hr hp)).1),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  set S_b := (blockPr N r).filter (fun p ↦ resB q a p = b)
  have hpt : ∀ p ∈ S_b,
      ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * ((a : ℝ) / q))‖ ^ 2 =
        ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (b : ℝ) / (q : ℝ))‖ ^ 2 :=
    fun p hp ↦ by
      congr 2; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [show (m : ℝ) * (p : ℝ) * ((a : ℝ) / q) = (m : ℝ) * ((p : ℝ) * a / q + 0) by ring,
        stdExp_mul_div_add_eq_resB hq1 0, (Finset.mem_filter.mp hp).2, add_zero, mul_div_assoc']
  rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  set x : ℝ := (N : ℝ) / ((r : ℝ) + 1); set z : ℝ := (N : ℝ) / (r : ℝ)
  have hsub_bt : S_b ⊆ (Icc 1 ⌊z⌋₊).filter (fun p ↦ x < (p : ℝ) ∧ p.Prime ∧ p * a ≡ b [MOD q]) :=
    fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hp_blk, rfl⟩
      rcases Finset.mem_filter.mp hp_blk with ⟨hp_icc, hx_lt, hpp⟩
      exact Finset.mem_filter.mpr ⟨hp_icc, hx_lt, hpp,
        (resB_props hq1 ha_cop (coprime_prime_of_blockPr hN hq hr hp_blk)).2⟩
  have hzx_q_lo : (N : ℝ) ^ (0.05 : ℝ) ≤ (z - x) / (q : ℝ) := by
    have h06 : (N : ℝ) ^ (0.6 : ℝ) =
        (N : ℝ) ^ (0.05 : ℝ) * (N : ℝ) ^ (0.05 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos,
        show (0.05 : ℝ) + 0.05 + (1 / 2 : ℝ) = 0.6 by norm_num]
    calc (N : ℝ) ^ (0.05 : ℝ) = (32 * (N : ℝ) ^ (0.05 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) /
            (2 * (16 * (N : ℝ) ^ (1 / 2 : ℝ))) := by field_simp; ring
      _ ≤ ((N : ℝ) ^ (0.05 : ℝ) * (N : ℝ) ^ (0.05 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) /
            (2 * (16 * (N : ℝ) ^ (1 / 2 : ℝ))) := by gcongr
      _ = ((N : ℝ) ^ (0.6 : ℝ) / 2) / (16 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← h06, div_div, mul_comm (2 : ℝ)]
      _ ≤ (z - x) / (16 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right (hzx_lo.trans_eq hzx_eq.symm) (by positivity)
      _ ≤ (z - x) / (q : ℝ) := div_le_div_of_nonneg_left
          (by linarith [hzx_lo.trans_eq hzx_eq.symm,
            show (0 : ℝ) ≤ (N : ℝ) ^ (0.6 : ℝ) / 2 by positivity]) hq_pos hq_le
  have hbt := card_sub_interval_bt_le hN hq1 ha_cop (by dsimp [x]; positivity)
    (by norm_num : (0 : ℝ) < 0.05) hzx_q_lo hsub_bt
  have hcoeff : (1 / (N : ℝ)) * (S_b.card : ℝ) ≤
      180 * (1 / ((r : ℝ) * ((r : ℝ) + 1) * (q.totient : ℝ) * Real.log (N : ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hbt (by positivity)).trans_eq ?_
    dsimp [z, x]; rw [hzx_eq]
    field_simp [hN_pos.ne', hr_pos.ne', htot_pos.ne', hlog_pos.ne']; ring
  rw [← mul_assoc 180]; exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

private lemma condVarSum_le_of_dirichletGrid_ne_zero {Ω : Type*} (f : ℕ → Ω → ℂ) {N q a : ℕ}
    {j : ℤ} (hN : 2 ^ 100 ≤ N) (hq : q ∈ Icc 1 ⌊4 * Real.pi * Real.sqrt (N : ℝ)⌋₊)
    (ha : a ∈ (Icc 1 q).filter (Nat.Coprime · q))
    (hj : j ∈ Icc (-⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋) ⌊Real.sqrt (N : ℝ) / (q : ℝ)⌋)
    (hj0 : j ≠ 0) (ω : Ω) (hf_le : ∀ m ∈ Icc 1 N, ‖f m ω‖ ≤ 1) :
    condVarSum f N ω ((a : ℝ) / (q : ℝ) + (j : ℝ) / (4 * Real.pi * (N : ℝ))) ≤
      180 * variationSum f N q j ω + (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨hN_pos, hlog_ge1, _, _, hN06⟩ := two_pow_hundred_rpow_bounds hN
  have hN1 : 1 ≤ N := by omega
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  have ha_cop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)
  set J : ℝ := |(j : ℝ)|
  have hJ_pos : 0 < J := by
    linarith [show (1 : ℝ) ≤ J by dsimp [J]; exact_mod_cast Int.one_le_abs hj0]
  have hqJ_le : (q : ℝ) * J ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rcases mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩; rw [← Real.sqrt_eq_rpow]
    have hj_abs : J ≤ Real.sqrt (N : ℝ) / q :=
      (abs_le.mpr ⟨by exact_mod_cast hj_lo, by exact_mod_cast hj_hi⟩).trans (Int.floor_le _)
    exact (mul_le_mul_of_nonneg_left hj_abs hq_pos.le).trans_eq (mul_div_cancel₀ _ hq_pos.ne')
  set R : ℕ := ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊; set θ : ℝ := (a : ℝ) / q + (j : ℝ) / (4 * Real.pi * N)
  set N35 : ℝ := (N : ℝ) ^ (3 / 5 : ℝ); set N25 : ℝ := (N : ℝ) ^ (2 / 5 : ℝ)
  have hN35_pos : 0 < N35 := Real.rpow_pos_of_pos hN_pos _
  have hN25_pos : 0 < N25 := Real.rpow_pos_of_pos hN_pos _
  have hN_eq : (N : ℝ) = N35 * N25 := by
    dsimp [N35, N25]; rw [← Real.rpow_add hN_pos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num]
    exact (Real.rpow_one _).symm
  set step : ℝ := N35 / J; have hstep_pos : 0 < step := div_pos hN35_pos hJ_pos
  let uOf (r p : ℕ) : ℤ := ⌈((p : ℝ) - (N : ℝ) / ((r : ℝ) + 1)) / step⌉ - 1
  let kOf (u : ℤ) : ℤ := if 0 ≤ j then u else -u
  let Kmax (r : ℕ) : ℤ := ⌊J * N25 / ((r : ℝ) * ((r : ℝ) + 1))⌋
  let varPhase (r b : ℕ) (k : ℤ) : ℝ :=
    (b : ℝ) / q + (j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) + (k : ℝ) / (4 * Real.pi * N25)
  have huOf_bounds (r p : ℕ) :
      let y := ((p : ℝ) - (N : ℝ) / ((r : ℝ) + 1)) / step
      (uOf r p : ℝ) < y ∧ y ≤ (uOf r p : ℝ) + 1 := by
    intro y; have hcast : (uOf r p : ℝ) = (⌈y⌉ : ℝ) - 1 := by dsimp [uOf, y]; push_cast; rfl
    exact ⟨by linarith [Int.ceil_lt_add_one y], by linarith [Int.le_ceil y]⟩
  have hu_mem : ∀ r ∈ Icc 1 R, ∀ p ∈ blockPr N r, uOf r p ∈ Icc 0 (Kmax r) := fun r hr p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hp_icc, hp_gt, _⟩
    have hp_le := (Nat.cast_le.mpr (mem_Icc.mp hp_icc).2).trans (Nat.floor_le (by positivity))
    set y : ℝ := ((p : ℝ) - (N : ℝ) / ((r : ℝ) + 1)) / step
    have hdiff := (sub_le_sub_right hp_le _).trans_eq (block_length_bounds hN hr).1
    have hy_le : y ≤ J * N25 / ((r : ℝ) * ((r : ℝ) + 1)) :=
      (div_le_div_of_nonneg_right hdiff hstep_pos.le).trans_eq
        (by dsimp [step]; rw [hN_eq]; field_simp [hN35_pos.ne', hJ_pos.ne'])
    have hceil_pos : 0 < ⌈y⌉ := Int.ceil_pos.mpr (div_pos (sub_pos.mpr hp_gt) hstep_pos)
    refine mem_Icc.mpr ⟨?_, Int.le_floor.mpr ((huOf_bounds r p).1.le.trans hy_le)⟩
    change 0 ≤ ⌈y⌉ - 1; omega
  have hk_mem : ∀ r : ℕ, ∀ u ∈ Icc 0 (Kmax r), kOf u ∈ variationKRange N r j := fun r u hu ↦ by
    rcases mem_Icc.mp hu with ⟨hu0, hu_le⟩; by_cases hj_nn : 0 ≤ j
    · rw [variationKRange_of_nonneg N r hj_nn]
      have hJ_eq : J = (j : ℝ) := abs_of_nonneg (by exact_mod_cast hj_nn)
      dsimp [kOf, Kmax, N25] at hu_le ⊢; rw [ite_eq_left hj_nn]; rw [hJ_eq] at hu_le
      exact mem_Icc.mpr ⟨hu0, hu_le⟩
    · have hj_neg : j < 0 := not_le.mp hj_nn; rw [variationKRange_of_neg N r hj_neg]
      have hJ_eq : J = -(j : ℝ) := abs_of_neg (by exact_mod_cast hj_neg)
      have hceil_eq : ⌈(j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))⌉ = -Kmax r := by
        dsimp [Kmax, N25]
        rw [show (j : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) =
            -(J * (N : ℝ) ^ (2 / 5 : ℝ) / ((r : ℝ) * ((r : ℝ) + 1))) by rw [hJ_eq]; ring,
          Int.ceil_neg]
      dsimp [kOf]; rw [ite_eq_right hj_nn, hceil_eq]; exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hk_inj : ∀ u₁ u₂ : ℤ, kOf u₁ = kOf u₂ → u₁ = u₂ := fun u₁ u₂ h ↦ by
    dsimp [kOf] at h; split_ifs at h <;> omega
  have hk_eq : ∀ u : ℤ, (kOf u : ℝ) = ((j : ℝ) / J) * (u : ℝ) := fun u ↦ by
    by_cases hj_nn : 0 ≤ j
    · rw [show (kOf u : ℝ) = u by simp [kOf, hj_nn],
        (abs_of_nonneg (by exact_mod_cast hj_nn) : J = j).symm, div_self hJ_pos.ne', one_mul]
    · have hj_neg : (j : ℝ) < 0 := by exact_mod_cast not_le.mp hj_nn
      rw [show (kOf u : ℝ) = -(u : ℝ) by simp [kOf, hj_nn],
        (by linarith [abs_of_neg hj_neg] : (j : ℝ) = -J), neg_div, div_self hJ_pos.ne', neg_one_mul]
  have hphase_err : ∀ r ∈ Icc 1 R, ∀ p ∈ blockPr N r,
      |(p : ℝ) * (j : ℝ) / (4 * Real.pi * (N : ℝ)) -
        ((j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
          (kOf (uOf r p) : ℝ) / (4 * Real.pi * N25))| ≤ 1 / (4 * Real.pi * N25) := fun r _ p _ ↦ by
    set y : ℝ := ((p : ℝ) - (N : ℝ) / ((r : ℝ) + 1)) / step
    obtain ⟨hy1, hy2⟩ := huOf_bounds r p
    have h4piN25_pos : 0 < 4 * Real.pi * N25 := by positivity
    have heq_in :
        (p : ℝ) * j / (4 * Real.pi * N) -
          ((j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) + (kOf (uOf r p) : ℝ) / (4 * Real.pi * N25)) =
          ((j : ℝ) / J) * (y - (uOf r p : ℝ)) / (4 * Real.pi * N25) := by
      rw [hk_eq]; dsimp [y, step]; rw [hN_eq]
      field_simp [Real.pi_ne_zero, hN35_pos.ne', hN25_pos.ne', hJ_pos.ne']; ring
    rw [heq_in, abs_div, abs_mul, abs_div, abs_of_pos hJ_pos, div_self hJ_pos.ne', one_mul,
      abs_of_pos h4piN25_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) h4piN25_pos.le
  let approxSum (r p : ℕ) : ℂ :=
    ∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * varPhase r (resB q a p) (kOf (uOf r p)))
  have hsplit_p : ∀ r ∈ Icc 1 R, ∀ p ∈ blockPr N r,
      ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)‖ ^ 2 ≤
        2 * ‖approxSum r p‖ ^ 2 + 2 * ((r : ℝ) ^ 2 / (2 * N25)) ^ 2 := fun r hr p hp ↦ by
    have hr_le_N : r ≤ N := by
      have h1 := (Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le (by positivity))
      exact_mod_cast h1.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
        (by norm_num)).trans_eq (Real.rpow_one _))
    have herr_term : ∀ m ∈ Icc 1 r,
        ‖f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ) -
          f m ω * CircleMethod.stdExp ((m : ℝ) * varPhase r (resB q a p) (kOf (uOf r p)))‖ ≤
          (r : ℝ) / (2 * N25) := fun m hm ↦ by
      rcases mem_Icc.mp hm with ⟨hm1, hmr⟩
      have hm_le : (m : ℝ) ≤ r := by exact_mod_cast hmr
      rw [show (m : ℝ) * (p : ℝ) * θ =
            (m : ℝ) * ((p : ℝ) * a / q + (p : ℝ) * j / (4 * Real.pi * N)) by dsimp [θ]; ring,
        stdExp_mul_div_add_eq_resB hq1 _, ← mul_sub, norm_mul]
      have hlip := CircleMethod.norm_stdExp_sub_stdExp_le
        ((m : ℝ) * ((resB q a p : ℝ) / q + (p : ℝ) * j / (4 * Real.pi * N)))
        ((m : ℝ) * varPhase r (resB q a p) (kOf (uOf r p)))
      rw [show (m : ℝ) * ((resB q a p : ℝ) / q + (p : ℝ) * j / (4 * Real.pi * N)) -
          (m : ℝ) * varPhase r (resB q a p) (kOf (uOf r p)) =
          (m : ℝ) * ((p : ℝ) * j / (4 * Real.pi * N) -
            ((j : ℝ) / (4 * Real.pi * ((r : ℝ) + 1)) +
              (kOf (uOf r p) : ℝ) / (4 * Real.pi * N25))) by dsimp [varPhase]; ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hlip
      have hlip' : ‖CircleMethod.stdExp ((m : ℝ) * ((resB q a p : ℝ) / q +
            (p : ℝ) * j / (4 * Real.pi * N))) -
          CircleMethod.stdExp ((m : ℝ) * varPhase r (resB q a p) (kOf (uOf r p)))‖ ≤
          (r : ℝ) / (2 * N25) :=
        hlip.trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul hm_le (hphase_err r hr p hp) (abs_nonneg _) (Nat.cast_nonneg r))
          (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero, hN25_pos.ne']; ring))
      exact (mul_le_mul (hf_le m (mem_Icc.mpr ⟨hm1, hmr.trans hr_le_N⟩)) hlip'
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdiff_norm :
        ‖(∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)) - approxSum r p‖ ≤
          (r : ℝ) ^ 2 / (2 * N25) := by
      dsimp [approxSum]; rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum herr_term).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring))
    exact (norm_sq_le_two_mul_sq_add_two_mul_sq _ _).trans (by gcongr)
  have hmain_bound :
      (1 / (N : ℝ)) * ∑ r ∈ Icc 1 R, ∑ p ∈ blockPr N r, 2 * ‖approxSum r p‖ ^ 2 ≤
        180 * variationSum f N q j ω := by
    rw [variationSum_def, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p ↦ resB q a p)
        (fun p hp ↦ (resB_props hq1 ha_cop (coprime_prime_of_blockPr hN hq hr hp)).1),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := uOf r)
      (fun p hp ↦ hu_mem r hr p (Finset.mem_filter.mp hp).1), Finset.mul_sum]
    have hinner_u :
        ∑ u ∈ Icc 0 (Kmax r), (1 / (N : ℝ)) *
            ∑ p ∈ ((blockPr N r).filter (fun p ↦ resB q a p = b)).filter (fun p ↦ uOf r p = u),
              2 * ‖approxSum r p‖ ^ 2 ≤
          ∑ k ∈ (Icc 0 (Kmax r)).image kOf,
            180 * (1 / (N25 * J * (q.totient : ℝ) * Real.log (N : ℝ)) *
              ‖∑ m ∈ Icc 1 r, f m ω * CircleMethod.stdExp ((m : ℝ) * varPhase r b k)‖ ^ 2) := by
      rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hk_inj u₁ u₂ h)]
      refine Finset.sum_le_sum fun u hu_icc ↦ ?_
      set S_bu := ((blockPr N r).filter (fun p ↦ resB q a p = b)).filter (fun p ↦ uOf r p = u)
      have hpt : ∀ p ∈ S_bu, 2 * ‖approxSum r p‖ ^ 2 =
          2 * ‖∑ m ∈ Icc 1 r,
            f m ω * CircleMethod.stdExp ((m : ℝ) * varPhase r b (kOf u))‖ ^ 2 := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hu⟩
        dsimp [approxSum]; rw [(Finset.mem_filter.mp hp1).2, hu]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
      set x_u : ℝ := (N : ℝ) / ((r : ℝ) + 1) + (u : ℝ) * step; set z_u : ℝ := x_u + step
      have hx_u_nn : 0 ≤ x_u := by
        have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast (mem_Icc.mp hu_icc).1
        dsimp [x_u]; positivity
      have hsub_u : S_bu ⊆ (Icc 1 ⌊z_u⌋₊).filter
          (fun p ↦ x_u < (p : ℝ) ∧ p.Prime ∧ p * a ≡ b [MOD q]) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hu⟩
        rcases Finset.mem_filter.mp hp1 with ⟨hp_blk, rfl⟩
        rcases Finset.mem_filter.mp hp_blk with ⟨hp_icc, _, hpp⟩
        obtain ⟨hy_lo, hy_hi⟩ := huOf_bounds r p; rw [hu] at hy_lo hy_hi
        have hpx : x_u < p := by have := (lt_div_iff₀ hstep_pos).mp hy_lo; dsimp [x_u]; linarith
        have hpz : (p : ℝ) ≤ z_u := by
          have := (div_le_iff₀ hstep_pos).mp hy_hi; dsimp [z_u, x_u]; linarith
        exact Finset.mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp_icc).1, Nat.le_floor hpz⟩,
          hpx, hpp, (resB_props hq1 ha_cop (coprime_prime_of_blockPr hN hq hr hp_blk)).2⟩
      have hzx_eq : z_u - x_u = N35 / J := by dsimp [z_u, x_u, step]; ring
      have hzx_q : (N : ℝ) ^ (0.1 : ℝ) ≤ (z_u - x_u) / (q : ℝ) := by
        rw [hzx_eq, div_div]
        have hdiv05 : N35 / (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (0.1 : ℝ) := by
          dsimp [N35]; rw [div_eq_iff (Real.rpow_pos_of_pos hN_pos _).ne', ← Real.rpow_add hN_pos,
            show (0.1 : ℝ) + (1 / 2 : ℝ) = 3 / 5 by norm_num]
        exact hdiv05.symm.trans_le
          (div_le_div_of_nonneg_left hN35_pos.le (by positivity) (by linarith))
      have hbt := card_sub_interval_bt_le hN hq1 ha_cop hx_u_nn
        (by norm_num : (0 : ℝ) < 0.1) hzx_q hsub_u
      have hcoeff : (1 / (N : ℝ)) * ((S_bu.card : ℝ) * 2) ≤
          180 * (1 / (N25 * J * (q.totient : ℝ) * Real.log (N : ℝ))) :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbt (by norm_num))
          (by positivity)).trans_eq (by
          rw [hzx_eq, hN_eq]
          field_simp [hN35_pos.ne', hN25_pos.ne', hJ_pos.ne', htot_pos.ne', hlog_pos.ne']; ring)
      rw [show (1 / (N : ℝ)) * ((S_bu.card : ℝ) * (2 * ‖_‖ ^ 2)) =
          ((1 / (N : ℝ)) * ((S_bu.card : ℝ) * 2)) * ‖_‖ ^ 2 by ring, ← mul_assoc 180]
      exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    refine hinner_u.trans ?_; rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ ↦ by positivity)) (by norm_num)
    intro k hk; rcases Finset.mem_image.mp hk with ⟨u, hu, rfl⟩; exact hk_mem r u hu
  have herr_bound :
      (1 / (N : ℝ)) * ∑ r ∈ Icc 1 R, ∑ _p ∈ blockPr N r, 2 * ((r : ℝ) ^ 2 / (2 * N25)) ^ 2 ≤
        (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
    have hr_term : ∀ r ∈ Icc 1 R,
        (1 / (N : ℝ)) * ∑ _p ∈ blockPr N r, 2 * ((r : ℝ) ^ 2 / (2 * N25)) ^ 2 ≤
          (r : ℝ) ^ 2 / (N : ℝ) ^ (4 / 5 : ℝ) := fun r hr ↦ by
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1; have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      obtain ⟨hzx_eq, hzx_lo⟩ := block_length_bounds hN hr
      have hzx_le : (N : ℝ) / ((r : ℝ) * ((r : ℝ) + 1)) ≤ (N : ℝ) / (r : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hr_pos) (by nlinarith)
      have hcard_pr : ((blockPr N r).card : ℝ) ≤ 2 * ((N : ℝ) / (r : ℝ) ^ 2) := by
        linarith [card_blockPr_le (N := N) hr1]
      have hN45 : N25 ^ 2 = (N : ℝ) ^ (4 / 5 : ℝ) := by
        dsimp [N25]; rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_pr (by positivity))
        (by positivity)).trans_eq ?_
      rw [div_pow, mul_pow, hN45]
      field_simp [hN_pos.ne', hr_pos.ne', (Real.rpow_pos_of_pos hN_pos (4 / 5 : ℝ)).ne']
    rw [Finset.mul_sum]; refine (Finset.sum_le_sum hr_term).trans ?_
    have hsum_r2 : ∑ r ∈ Icc 1 R, (r : ℝ) ^ 2 ≤ (N : ℝ) ^ (0.6 : ℝ) := by
      calc ∑ r ∈ Icc 1 R, (r : ℝ) ^ 2
          ≤ ∑ _r ∈ Icc 1 R, (R : ℝ) ^ 2 := Finset.sum_le_sum fun r hr ↦ by
              gcongr; exact_mod_cast (mem_Icc.mp hr).2
        _ = (R : ℝ) ^ 3 := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
        _ ≤ ((N : ℝ) ^ (0.2 : ℝ)) ^ 3 := by gcongr; exact Nat.floor_le (by positivity)
        _ = (N : ℝ) ^ (0.6 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _) 3, ← Real.rpow_mul hN_pos.le]; norm_num
    rw [← Finset.sum_div]
    exact (div_le_div_of_nonneg_right hsum_r2 (by positivity)).trans_eq
      (by rw [← Real.rpow_sub hN_pos, show (0.6 : ℝ) - 4 / 5 = -(1 / 5 : ℝ) by norm_num])
  refine (condVarSum_le_blocks f hN1 ω θ).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦
    Finset.sum_le_sum fun p hp ↦ hsplit_p r hr p hp) (by positivity)).trans ?_
  simp only [Finset.sum_add_distrib, mul_add]; exact add_le_add hmain_bound herr_bound

/-- **Deterministic Brun–Titchmarsh reduction of `maxCondVarGrid` with $O(N^{-1/5})$ error**
(Proposition `\ref{p:mainprop}`, `main.tex:294-317`). -/
theorem eventually_maxCondVarGrid_le_add_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω),
      (∀ m ∈ Finset.Icc 1 N, ‖f m ω‖ ≤ 1) →
        maxCondVarGrid f N ω ≤
          C * (maxNoVariation f N ω + maxVariation f N ω) + C * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by
  refine ⟨180, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ 100)] with N hN Ω f ω hf_le
  have hN1 : 1 ≤ N := by omega
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith [(two_pow_hundred_rpow_bounds hN).2.1]
  have hno_nn : 0 ≤ maxNoVariation f N ω := by
    obtain ⟨q₀, hq₀⟩ := Icc_four_pi_sqrt_nonempty hN1
    exact (by rw [noVariationSum_def]; exact Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity : 0 ≤ noVariationSum f N q₀ ω).trans
      ((maxNoVariation_le_iff f hN1 ω).mp le_rfl q₀ hq₀)
  have hvar_nn : 0 ≤ maxVariation f N ω := by
    obtain ⟨p₀, hp₀⟩ := variationPairs_nonempty hN1
    exact (by rw [variationSum_def]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by positivity : 0 ≤ variationSum f N p₀.1 p₀.2 ω).trans
      ((maxVariation_le_iff f hN1 ω).mp le_rfl p₀ hp₀)
  rw [maxCondVarGrid_le_iff f hN1 ω]; intro θ hθ
  rcases CircleMethod.mem_dirichletGrid_iff.mp hθ with ⟨q, hq, a, ha, j, hj, rfl⟩
  by_cases hj0 : j = 0
  · subst hj0
    have h0 : condVarSum f N ω ((a : ℝ) / q + ((0 : ℤ) : ℝ) / (4 * Real.pi * N)) ≤
        180 * noVariationSum f N q ω := by
      simpa using condVarSum_le_of_dirichletGrid_zero f hN hq ha ω
    linarith [(maxNoVariation_le_iff f hN1 ω).mp le_rfl q hq,
      show (0 : ℝ) ≤ 180 * (N : ℝ) ^ (-(1 / 5 : ℝ)) by positivity]
  · have hvar := (maxVariation_le_iff f hN1 ω).mp le_rfl (q, j)
      (mem_variationPairs_iff.mpr ⟨hq, hj, hj0⟩)
    linarith [condVarSum_le_of_dirichletGrid_ne_zero f hN hq ha hj hj0 ω hf_le,
      show (0 : ℝ) ≤ (N : ℝ) ^ (-(1 / 5 : ℝ)) by positivity]

/-- **Deterministic Brun–Titchmarsh reduction of `maxCondVarGrid`** (`main.tex:294-317`). -/
theorem eventually_maxCondVarGrid_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ {Ω : Type*} (f : ℕ → Ω → ℂ) (ω : Ω),
      (∀ m ∈ Finset.Icc 1 N, ‖f m ω‖ ≤ 1) →
        maxCondVarGrid f N ω ≤ C * (maxNoVariation f N ω + maxVariation f N ω) + 1 := by
  obtain ⟨C, hC_pos, hev⟩ := eventually_maxCondVarGrid_le_add_rpow
  have htend : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (-(1 / 5 : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop |>.const_mul C
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [hev, htend.eventually (gt_mem_nhds one_pos)] with N h1 h2 Ω f ω hf_le
  exact (h1 f ω hf_le).trans (by linarith [h2.le])

private noncomputable def smallPrimes (N : ℕ) : Finset ℕ :=
  (Icc 1 ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊).filter Nat.Prime

private noncomputable def largePrimes (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) ^ (0.8 : ℝ) ≤ (p : ℝ))

private lemma scale_sep_thirty_two {N : ℕ} (hN : 32 ≤ N) :
    (N : ℝ) ^ (0.2 : ℝ) < (N : ℝ) ^ (0.8 : ℝ) ∧ (16 : ℝ) ≤ (N : ℝ) ^ (0.8 : ℝ) := by
  have hN_real : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num), ?_⟩
  have h32 : (16 : ℝ) = (32 : ℝ) ^ (0.8 : ℝ) := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (5 : ℝ) * 0.8 = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  exact h32.trans_le (Real.rpow_le_rpow (by norm_num) hN_real (by norm_num))

private lemma roughTrigPoly_eq_sum_largePrimes {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {N : ℕ} (hN : 32 ≤ N) (ω : Ω) (θ : ℝ) :
    roughTrigPoly f N ω θ =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ∑ p ∈ largePrimes N,
        (∑ m ∈ Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)) * f p ω := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨hsep, h16⟩ := scale_sep_thirty_two hN
  rw [roughTrigPoly_def]; congr 1
  set R_N := (Icc 1 N).filter (fun n : ℕ ↦ (N : ℝ) ^ (0.8 : ℝ) ≤ (n.maxPrimeFac : ℝ))
  let block (p : ℕ) : Finset ℕ := (Icc 1 (N / p)).image (· * p)
  have hR_eq : R_N = (largePrimes N).biUnion block := by
    ext n; simp only [R_N, largePrimes, block, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_image, mem_Icc]
    constructor
    · rintro ⟨⟨_, hnN⟩, hn_lo⟩
      have hmpf_gt1 : 1 < n.maxPrimeFac := by
        exact_mod_cast (by linarith [h16.trans hn_lo] : (1 : ℝ) < n.maxPrimeFac)
      refine ⟨n.maxPrimeFac, ⟨⟨hmpf_gt1.le, Nat.maxPrimeFac_le.trans hnN⟩,
          Nat.prime_maxPrimeFac_of_one_lt (lt_of_lt_of_le hmpf_gt1 Nat.maxPrimeFac_le), hn_lo⟩,
        n / n.maxPrimeFac, ⟨Nat.div_pos Nat.maxPrimeFac_le hmpf_gt1.le, Nat.div_le_div_right hnN⟩,
        Nat.div_mul_cancel Nat.maxPrimeFac_dvd⟩
    · rintro ⟨p, ⟨⟨hp1, _⟩, hpp, hp_lo⟩, m, ⟨hm1, hm_le⟩, rfl⟩
      have hmpf : p ≤ (m * p).maxPrimeFac :=
        Nat.le_maxPrimeFac (mul_ne_zero (by omega) (by omega)) hpp (dvd_mul_left p m)
      exact ⟨⟨one_le_mul hm1 hp1,
        (mul_le_mul_of_nonneg_right hm_le (Nat.zero_le p)).trans (Nat.div_mul_le_self N p)⟩,
        hp_lo.trans (by exact_mod_cast hmpf)⟩
  have hdisj : Set.PairwiseDisjoint (largePrimes N : Set ℕ) block := by
    intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro n hn₁ hn₂
    rcases Finset.mem_image.mp hn₁ with ⟨m₁, hm₁, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨m₂, hm₂, h_eq⟩
    have hm_mpf (p m : ℕ) (hp : p ∈ largePrimes N) (hm : m ∈ Icc 1 (N / p)) :
        (m * p).maxPrimeFac = p := by
      rcases Finset.mem_filter.mp hp with ⟨hp_icc, hpp, hp_lo⟩
      have hp1 : 1 ≤ p := (mem_Icc.mp hp_icc).1; have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
      have h1 : (m : ℝ) ≤ (N : ℝ) / p := (Nat.cast_le.mpr (mem_Icc.mp hm).2).trans Nat.cast_div_le
      have h2 := (div_le_div_of_nonneg_left hN_pos.le (by positivity) hp_lo).trans_eq
        (div_rpow_pointEight hN_pos)
      have hm_lt_p : m < p := by exact_mod_cast (h1.trans h2).trans_lt (hsep.trans_le hp_lo)
      rw [Nat.maxPrimeFac_mul (by omega) (by omega), hpp.maxPrimeFac_eq_self]
      exact max_eq_right (Nat.maxPrimeFac_le.trans hm_lt_p.le)
    have h1 := hm_mpf p₁ m₁ hp₁ hm₁; have h2 := hm_mpf p₂ m₂ hp₂ hm₂
    rw [h_eq] at h2; exact hne (h1.symm.trans h2)
  rw [hR_eq, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : 1 ≤ p := (mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ mul_right_cancel₀ (by omega) h), Finset.sum_mul]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [hf.map_mul ω (mem_Icc.mp hm).1 hp1]; push_cast; ring

private noncomputable def evalSmooth {N : ℕ} (m : ℕ) (u : smallPrimes N → ℂ) : ℂ :=
  ∏ q ∈ m.primeFactors.attach, (if hq : q.1 ∈ smallPrimes N then u ⟨q.1, hq⟩ else 0) ^
    (m.factorization q.1)

private noncomputable def smoothCoeff (N : ℕ) (θ : ℝ) (u : smallPrimes N → ℂ) (p : ℕ) : ℂ :=
  ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
    ∑ m ∈ Icc 1 (N / p), evalSmooth m u * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ)

private noncomputable def smoothVarGrid {N : ℕ} (hN : 1 ≤ N) (u : smallPrimes N → ℂ) : ℝ :=
  (CircleMethod.dirichletGrid N).sup' (CircleMethod.dirichletGrid_nonempty hN)
    (fun θ ↦ ∑ p ∈ largePrimes N, ‖smoothCoeff N θ u p‖ ^ 2)

private lemma measurable_smoothCoeff (N : ℕ) (θ : ℝ) (p : ℕ) :
    Measurable (fun u : smallPrimes N → ℂ ↦ smoothCoeff N θ u p) := by
  refine measurable_const.mul <| Finset.measurable_sum _ fun m _ ↦
    (Finset.measurable_prod _ fun q _ ↦ ?_).mul measurable_const
  split_ifs with hq
  · exact (measurable_pi_apply (⟨q.1, hq⟩ : smallPrimes N)).pow_const _
  · exact measurable_const

private lemma measurable_smoothVarGrid {N : ℕ} (hN : 1 ≤ N) :
    Measurable (smoothVarGrid (N := N) hN) := by
  classical
  have hg (θ : ℝ) :
      Measurable (fun u : smallPrimes N → ℂ ↦ ∑ p ∈ largePrimes N, ‖smoothCoeff N θ u p‖ ^ 2) :=
    Finset.measurable_sum _ fun p _ ↦
      ((continuous_pow 2).comp continuous_norm).measurable.comp (measurable_smoothCoeff N θ p)
  have hgen : ∀ (s : Finset ℝ) (hs : s.Nonempty), Measurable (fun u : smallPrimes N → ℂ ↦
      s.sup' hs (fun θ ↦ ∑ p ∈ largePrimes N, ‖smoothCoeff N θ u p‖ ^ 2)) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton θ => simpa only [Finset.sup'_singleton] using hg θ
    | cons θ t _ ht ih => simp only [Finset.sup'_cons ht]; exact (hg θ).max ih
  exact hgen (CircleMethod.dirichletGrid N) (CircleMethod.dirichletGrid_nonempty hN)

private lemma smoothCoeff_eq_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {N p : ℕ} (hp : p ∈ largePrimes N) (ω : Ω)
    (θ : ℝ) :
    smoothCoeff N θ (fun q : smallPrimes N ↦ f q.1 ω) p =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        ∑ m ∈ Icc 1 (N / p), f m ω * CircleMethod.stdExp ((m : ℝ) * (p : ℝ) * θ) := by
  have hp_lo : (N : ℝ) ^ (0.8 : ℝ) ≤ p := (Finset.mem_filter.mp hp).2.2
  have hN1 : 1 ≤ N := (mem_Icc.mp (Finset.mem_filter.mp hp).1).1.trans
    (mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hdiv_le : N / p ≤ ⌊(N : ℝ) ^ (0.2 : ℝ)⌋₊ := Nat.le_floor <| Nat.cast_div_le.trans
    ((div_le_div_of_nonneg_left hN_pos.le (by positivity) hp_lo).trans_eq
      (div_rpow_pointEight hN_pos))
  rw [smoothCoeff]; congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
  congr 1
  rw [hf.eq_prod_primeFactors ω (by omega), evalSmooth, ← Finset.prod_attach m.primeFactors]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hqp : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
  have hq_mem : q.1 ∈ smallPrimes N := Finset.mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hqp.one_le, ((Nat.le_of_dvd (by omega)
      (Nat.dvd_of_mem_primeFactors q.2)).trans (mem_Icc.mp hm).2).trans hdiv_le⟩, hqp⟩
  simp [hq_mem]

private lemma smoothVarGrid_eq_maxCondVarGrid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    smoothVarGrid (N := N) hN (fun q : smallPrimes N ↦ f q.1 ω) = maxCondVarGrid f N ω := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [maxCondVarGrid_eq_sup' f hN ω, smoothVarGrid]
  have hfn : (fun θ ↦ ∑ p ∈ largePrimes N,
        ‖smoothCoeff N θ (fun q : smallPrimes N ↦ f q.1 ω) p‖ ^ 2) = condVarSum f N ω := by
    funext θ; rw [condVarSum_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [smoothCoeff_eq_inner hf hp ω θ, norm_mul, Complex.norm_of_nonneg (by positivity),
      mul_pow, one_div, inv_pow, Real.sq_sqrt hN_pos.le, ← one_div]
  rw [hfn]

/-- **Finite-$N$ conditional $2k$-th moment tail bound** (`\label{s:completionoft2}`,
`main.tex:435-456`). -/
theorem probReal_maxRoughTrigPoly_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ℕ → Ω → ℂ} (hf : IsSteinhausRMF f P)
    {N k : ℕ} (hN : 32 ≤ N) (hk : 1 ≤ k) {B τ : ℝ} (hB : 0 ≤ B) (hτ : 0 < τ) :
    P.real {ω | τ < maxRoughTrigPoly f N ω} ≤
      (1 - P.real {ω | maxCondVarGrid f N ω ≤ B}) +
        300 * (N : ℝ) * ((4 * (k : ℝ) * B) / τ ^ 2) ^ k := by
  have hN1 : 1 ≤ N := by omega
  let X_small : Ω → (smallPrimes N → ℂ) := fun ω q ↦ f q.1 ω
  let X_large : Ω → (largePrimes N → ℂ) := fun ω p ↦ f p.1 ω
  have hXs_meas : AEMeasurable X_small P := AEMeasurable.of_eval fun q ↦ hf.aemeasurable q.1
  have hXl_meas : AEMeasurable X_large P := AEMeasurable.of_eval fun p ↦ hf.aemeasurable p.1
  have hS_small : ∀ q ∈ smallPrimes N, q.Prime := fun q hq ↦ (Finset.mem_filter.mp hq).2
  have hS_large : ∀ p ∈ largePrimes N, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2.1
  have hdisj : Disjoint (smallPrimes N) (largePrimes N) := by
    rw [Finset.disjoint_left]; intro p hps hpl
    have hp_sm := (Nat.cast_le.mpr (mem_Icc.mp (Finset.mem_filter.mp hps).1).2).trans
      (Nat.floor_le (by positivity))
    linarith [(scale_sep_thirty_two hN).1, (Finset.mem_filter.mp hpl).2.2]
  have hmap_prod :
      P.map (fun ω ↦ (X_small ω, X_large ω)) = (P.map X_small).prod (P.map X_large) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXs_meas hXl_meas).mp
      (hf.indepFun_finset_primes hS_small hS_large hdisj)
  have _hprob_s : IsProbabilityMeasure (P.map X_small) :=
    (Measure.isProbabilityMeasure_map_iff hXs_meas).mpr inferInstance
  have _hprob_l : IsProbabilityMeasure (P.map X_large) :=
    (Measure.isProbabilityMeasure_map_iff hXl_meas).mpr inferInstance
  let A : Set Ω := {ω | maxCondVarGrid f N ω ≤ B}
  have hA_null : NullMeasurableSet A P :=
    (aemeasurable_maxCondVarGrid hf.aemeasurable hN1).nullMeasurable measurableSet_Iic
  have hpow_meas : Measurable (fun z : ℂ ↦ ‖z‖ ^ (2 * k)) :=
    ((continuous_pow (2 * k)).comp continuous_norm).measurable
  have htheta_tail : ∀ θ ∈ CircleMethod.dirichletGrid N,
      P.real {ω | ω ∈ A ∧ τ / 2 < ‖roughTrigPoly f N ω θ‖} ≤ ((4 * (k : ℝ) * B) / τ ^ 2) ^ k := by
    intro θ hθ
    let linSum (u : smallPrimes N → ℂ) (v : largePrimes N → ℂ) : ℂ :=
      ∑ p ∈ (largePrimes N).attach, smoothCoeff N θ u p.1 * v p
    let G : (smallPrimes N → ℂ) × (largePrimes N → ℂ) → ℝ≥0∞ := fun uv ↦
      if smoothVarGrid (N := N) hN1 uv.1 ≤ B then
        ENNReal.ofReal (‖linSum uv.1 uv.2‖ ^ (2 * k)) else 0
    have hG_meas : Measurable G :=
      Measurable.ite (((measurable_smoothVarGrid hN1).comp measurable_fst) measurableSet_Iic)
        (ENNReal.measurable_ofReal.comp (hpow_meas.comp (Finset.measurable_sum _ fun p _ ↦
          ((measurable_smoothCoeff N θ p.1).comp measurable_fst).mul
            ((measurable_pi_apply p).comp measurable_snd)))) measurable_const
    have hG_eq : ∀ ω : Ω, G (X_small ω, X_large ω) =
        if ω ∈ A then ENNReal.ofReal (‖roughTrigPoly f N ω θ‖ ^ (2 * k)) else 0 := fun ω ↦ by
      have hvar : smoothVarGrid (N := N) hN1 (X_small ω) ≤ B ↔ ω ∈ A := by
        dsimp [A, X_small]; rw [smoothVarGrid_eq_maxCondVarGrid hf hN1 ω]
      have hsum : linSum (X_small ω) (X_large ω) = roughTrigPoly f N ω θ := by
        dsimp [linSum, X_small, X_large]
        rw [roughTrigPoly_eq_sum_largePrimes hf hN ω θ, ← Finset.sum_attach (largePrimes N),
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [smoothCoeff_eq_inner hf p.2 ω θ]; ring
      change (if smoothVarGrid (N := N) hN1 (X_small ω) ≤ B then
          ENNReal.ofReal (‖linSum (X_small ω) (X_large ω)‖ ^ (2 * k)) else 0) = _
      rw [hsum]; by_cases hAω : ω ∈ A
      · rw [ite_eq_left (hvar.mpr hAω), ite_eq_left hAω]
      · rw [ite_eq_right (mt hvar.mp hAω), ite_eq_right hAω]
    have hlint_le : ∫⁻ ω, G (X_small ω, X_large ω) ∂P ≤ ENNReal.ofReal ((k : ℝ) ^ k * B ^ k) := by
      have hinner_le : ∀ u : smallPrimes N → ℂ,
          ∫⁻ v, G (u, v) ∂(P.map X_large) ≤ ENNReal.ofReal ((k : ℝ) ^ k * B ^ k) := fun u ↦ by
        by_cases hu : smoothVarGrid (N := N) hN1 u ≤ B
        · have hG_u : ∀ v : largePrimes N → ℂ, G (u, v) =
              ENNReal.ofReal (‖linSum u v‖ ^ (2 * k)) := fun v ↦ by
            change (if smoothVarGrid (N := N) hN1 u ≤ B then _ else _) = _; rw [ite_eq_left hu]
          have hphi_meas : Measurable (fun v : largePrimes N → ℂ ↦
              ENNReal.ofReal (‖linSum u v‖ ^ (2 * k))) :=
            ENNReal.measurable_ofReal.comp (hpow_meas.comp
              (Finset.measurable_sum _ fun p _ ↦ measurable_const.mul (measurable_pi_apply p)))
          simp_rw [hG_u]; rw [lintegral_map' hphi_meas.aemeasurable hXl_meas]
          simp_rw [show ∀ ω : Ω, linSum u (X_large ω) =
              ∑ p ∈ largePrimes N, smoothCoeff N θ u p * f p ω from fun ω ↦
            Finset.sum_attach (largePrimes N) (fun p ↦ smoothCoeff N θ u p * f p ω)]
          let φ : Ω → ℝ := fun ω ↦ ‖∑ p ∈ largePrimes N, smoothCoeff N θ u p * f p ω‖ ^ (2 * k)
          have hφ_meas : AEStronglyMeasurable φ P := (hpow_meas.comp_aemeasurable
            (Finset.aemeasurable_fun_sum _ fun p _ ↦
              aemeasurable_const.mul (hf.aemeasurable p))).aestronglyMeasurable
          have hφ_int : Integrable φ P := by
            refine Integrable.of_bound hφ_meas
              ((∑ p ∈ largePrimes N, ‖smoothCoeff N θ u p‖) ^ (2 * k)) ?_
            filter_upwards [(ae_ball_iff (largePrimes N).countable_toSet).mpr
              fun p _ ↦ hf.ae_norm_le_one p] with ω hω
            rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [φ]; positivity)]
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) _
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (hω p hp) (norm_nonneg _)).trans_eq (mul_one _)
          rw [← ofReal_integral_eq_lintegral_ofReal hφ_int
            (ae_of_all P fun _ ↦ by dsimp [φ]; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hvar_u : ∑ p ∈ largePrimes N, ‖smoothCoeff N θ u p‖ ^ 2 ≤ B :=
            (Finset.le_sup' (fun θ' ↦ ∑ p ∈ largePrimes N, ‖smoothCoeff N θ' u p‖ ^ 2) hθ).trans hu
          exact (hf.integral_norm_sum_primes_pow_two_mul_le (largePrimes N) hS_large
            (smoothCoeff N θ u) k).trans (mul_le_mul (by exact_mod_cast Nat.factorial_le_pow k)
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hvar_u k)
              (by positivity) (by positivity))
        · have hG_u : ∀ v : largePrimes N → ℂ, G (u, v) = 0 := fun v ↦ by
            change (if smoothVarGrid (N := N) hN1 u ≤ B then _ else _) = _; rw [ite_eq_right hu]
          simp [hG_u]
      rw [← lintegral_map' hG_meas.aemeasurable (hXs_meas.prodMk hXl_meas), hmap_prod,
        lintegral_prod G hG_meas.aemeasurable]
      exact (lintegral_mono hinner_le).trans_eq (by simp)
    have hτ2_pos : 0 < (τ / 2) ^ (2 * k) := pow_pos (by linarith) _
    have hmarkov := mul_meas_ge_le_lintegral₀ (hG_meas.aemeasurable.comp_aemeasurable
      (hXs_meas.prodMk hXl_meas)) (ENNReal.ofReal ((τ / 2) ^ (2 * k)))
    have hsub : {ω | ω ∈ A ∧ τ / 2 < ‖roughTrigPoly f N ω θ‖} ⊆
        {ω | ENNReal.ofReal ((τ / 2) ^ (2 * k)) ≤ G (X_small ω, X_large ω)} := fun ω hω ↦ by
      change ENNReal.ofReal ((τ / 2) ^ (2 * k)) ≤ G (X_small ω, X_large ω)
      rw [hG_eq ω, ite_eq_left hω.1]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) hω.2.le _)
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans (hmarkov.trans hlint_le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ2_pos.le,
      ENNReal.toReal_ofReal (by positivity), ← Measure.real] at htoReal
    exact ((le_div_iff₀' hτ2_pos).mpr htoReal).trans_eq
      (by rw [pow_mul, ← mul_pow, ← div_pow]; congr 1; field_simp [hτ.ne']; ring)
  have hcov : {ω | τ < maxRoughTrigPoly f N ω} ⊆
      Aᶜ ∪ ⋃ θ ∈ CircleMethod.dirichletGrid N, {ω | ω ∈ A ∧ τ / 2 < ‖roughTrigPoly f N ω θ‖} := by
    intro ω hω; by_cases hωA : ω ∈ A
    · right; have hdisc := maxRoughTrigPoly_le_two_mul_sup'_dirichletGrid f hN1 ω
      obtain ⟨θ, hθ, hθ_eq⟩ := Finset.exists_mem_eq_sup' (CircleMethod.dirichletGrid_nonempty hN1)
        (fun θ ↦ ‖roughTrigPoly f N ω θ‖)
      have hω_gt : τ < maxRoughTrigPoly f N ω := hω
      exact Set.mem_iUnion₂.mpr ⟨θ, hθ, hωA, by linarith⟩
    · left; exact hωA
  have hunion_le :
      P.real (⋃ θ ∈ CircleMethod.dirichletGrid N, {ω | ω ∈ A ∧ τ / 2 < ‖roughTrigPoly f N ω θ‖}) ≤
        300 * (N : ℝ) * ((4 * (k : ℝ) * B) / τ ^ 2) ^ k := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum htheta_tail).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (CircleMethod.card_dirichletGrid_le hN1) (by positivity)
  refine ((measureReal_mono hcov).trans (measureReal_union_le _ _)).trans ?_
  rw [probReal_compl_eq_one_sub₀ hA_null]; exact add_le_add_right hunion_le _

end Papers.arxiv_2401_16256
