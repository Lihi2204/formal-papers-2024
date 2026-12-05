module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Abbe, Colin Sandon, Vladyslav
   Shashkov, Maryna Viazovska, "Polynomial Freiman-Ruzsa, Reed-Muller codes and Shannon
   capacity", arXiv:2411.13493 (v1), https://arxiv.org/abs/2411.13493. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2411_13493.BinomialAsymptotics

import PaperLib.Probability.Distributions.BinomialTail.Okamoto
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Martingale Polarization and Entropy Decay (Section 6.2)

Second part of Section 6.2 (`main-2.tex`, lines 1070–1215) of
Emmanuel Abbe, Colin Sandon, Vladyslav Shashkov, and Maryna Viazovska, *Polynomial Freiman-Ruzsa,
Reed-Muller codes and Shannon capacity*, `arXiv:2411.13493v1`.

Building on `Papers.arxiv_2411_13493.BinomialAsymptotics`, we formalize the ceiling-biased
Markov walk `walkPMF` (`\label{stoc_pr}`, line 1083), the submartingale process `kappaProcess`
(lines 1104, 1125), exact coupling with the i.i.d. biased walk `biasedPMF`, gambler's ruin,
Theorem `\label{rmdef}` (line 1142), Remark `\label{remark}` (line 1201), Corollary (line 1212),
and the abstract entropy decay bound `polarizing_seq_entropy_bound`.

## Formalization Notes
- Definition `\label{stoc_pr}` (line 1083) and Theorem `\label{rmdef}` (line 1142) state
  `ε ∈ (0, 1)` without requiring `ε < 1 - H(δ)` (when `ε ≥ 1 - H(δ)`, `1 - H(δ)/(1 - ε) ≤ 0` and
  `cStar` does not exist); formalized with `0 < Hδ < 1` and `ε ∈ (0, 1 - Hδ)` (see
  `README.md#formalization-notes` §2).
- Theorem `\label{rmdef}` (line 1142) writes `\log(1 - Δ_m(ε))` inside `2^{-Ω_m(·)}` and omits
  slow-growth and local-regularity hypotheses on `Δ_m`; formalized with `-Real.log (1 - Δ m) > 0`,
  `(-Real.log (1 - Δ m)) / √m → 0`, local regularity of `Δ` on `[m / 2, m)`, and the sharp
  Hoeffding exponent `-h * Δ ^ 2 / 8` for `±1` steps (see `README.md#formalization-notes` §3).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2411_13493

/-! ### 4. Markov Random Walk, Submartingale Process, Coupling, and Gambler's Ruin -/

section MarkovWalk

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev snocB {h : ℕ} (b₀ : Fin h → Bool) (s : Bool) : Fin (h + 1) → Bool :=
  Fin.snoc (α := fun _ ↦ Bool) b₀ s
private lemma sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ b : Fin (n + 1) → Bool, f b =
      ∑ b₀ : Fin n → Bool, (f (snocB b₀ true) + f (snocB b₀ false)) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp, Fintype.sum_prod_type, sum_comm]
  exact sum_congr rfl fun _ _ ↦ Fintype.sum_bool _

/-- Cumulative `±1` walk position `ζ_k(b) = ∑_{j < k} (if b j then 1 else -1)` on `Fin h → Bool`. -/
def walkPos {h : ℕ} (k : ℕ) (b : Fin h → Bool) : ℤ :=
  ∑ j ∈ univ.filter (fun j : Fin h ↦ (j : ℕ) < k), if b j then (1 : ℤ) else -1
@[simp] lemma walkPos_zero {h : ℕ} (b : Fin h → Bool) : walkPos 0 b = 0 := by simp [walkPos]
lemma walkPos_succ {h : ℕ} {k : ℕ} (hk : k < h) (b : Fin h → Bool) :
    walkPos (k + 1) b = walkPos k b + (if b ⟨k, hk⟩ then 1 else -1) := by
  rw [walkPos, walkPos, show (univ.filter fun j : Fin h ↦ (j : ℕ) < k + 1) =
    insert ⟨k, hk⟩ (univ.filter fun j : Fin h ↦ (j : ℕ) < k) by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
    sum_insert (by simp), add_comm]
lemma walkPos_snoc_of_le {h : ℕ} {k : ℕ} (hk : k ≤ h) (b₀ : Fin h → Bool) (s : Bool) :
    walkPos k (Fin.snoc (α := fun _ : Fin (h + 1) ↦ Bool) b₀ s) = walkPos k b₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < h := Nat.lt_of_succ_le hk
    rw [walkPos_succ (Nat.lt_succ_of_lt hk'), walkPos_succ hk', ih hk'.le]
    have hcast : (⟨k, Nat.lt_succ_of_lt hk'⟩ : Fin (h + 1)) = (⟨k, hk'⟩ : Fin h).castSucc := rfl
    rw [hcast, Fin.snoc_castSucc]
lemma walkPos_snoc_succ {h : ℕ} (b₀ : Fin h → Bool) (s : Bool) :
    walkPos (h + 1) (Fin.snoc (α := fun _ : Fin (h + 1) ↦ Bool) b₀ s) =
      walkPos h b₀ + (if s then 1 else -1) := by
  rw [walkPos_succ (Nat.lt_succ_self h), walkPos_snoc_of_le le_rfl]
  have hlast : (⟨h, Nat.lt_succ_self h⟩ : Fin (h + 1)) = Fin.last h := rfl
  rw [hlast, Fin.snoc_last]
lemma two_dvd_walkPos_sub {h : ℕ} {k : ℕ} (hk : k ≤ h) (b : Fin h → Bool) :
    (2 : ℤ) ∣ walkPos k b - (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [walkPos_succ (Nat.lt_of_succ_le hk)]; obtain ⟨q, hq⟩ := ih (Nat.le_of_succ_le hk)
    cases b ⟨k, Nat.lt_of_succ_le hk⟩ <;>
      [exact ⟨q - 1, by simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; linarith⟩;
       exact ⟨q, by simp only [↓reduceIte]; push_cast; linarith⟩]

/-- One-step transition probability of the ceiling-biased Markov walk. -/
def stepProb (B Δ : ℝ) (t : ℤ) (s : Bool) : ℝ :=
  let p := if B ≤ (t : ℝ) then (1 / 2 : ℝ) else (1 - Δ) / 2
  if s then p else 1 - p
lemma stepProb_nonneg (B : ℝ) {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (t : ℤ) (s : Bool) :
    0 ≤ stepProb B Δ t s := by unfold stepProb; dsimp only; split_ifs <;> linarith
lemma stepProb_add_false_true (B Δ : ℝ) (t : ℤ) :
    stepProb B Δ t true + stepProb B Δ t false = 1 := by unfold stepProb; dsimp only; simp

/-- Path probability weight of the ceiling-biased Markov walk on `Fin h → Bool`. -/
def walkWeight (B Δ : ℝ) {h : ℕ} (b : Fin h → Bool) : ℝ :=
  ∏ j : Fin h, stepProb B Δ (walkPos j b) (b j)
lemma walkWeight_nonneg (B : ℝ) {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {h : ℕ} (b : Fin h → Bool) :
    0 ≤ walkWeight B Δ b := prod_nonneg fun _ _ ↦ stepProb_nonneg B h0 h1 _ _
lemma walkWeight_snoc (B Δ : ℝ) {h : ℕ} (b₀ : Fin h → Bool) (s : Bool) :
    walkWeight B Δ (Fin.snoc (α := fun _ : Fin (h + 1) ↦ Bool) b₀ s) =
      walkWeight B Δ b₀ * stepProb B Δ (walkPos h b₀) s := by
  rw [walkWeight, Fin.prod_univ_castSucc, walkWeight]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j _ ↦ by
      rw [Fin.val_castSucc, walkPos_snoc_of_le j.isLt.le, Fin.snoc_castSucc])
    (by rw [Fin.val_last, walkPos_snoc_of_le le_rfl, Fin.snoc_last])
lemma sum_walkWeight (B Δ : ℝ) (h : ℕ) : ∑ b : Fin h → Bool, walkWeight B Δ b = 1 := by
  induction h with
  | zero => simp [walkWeight]
  | succ h ih =>
    rw [sum_fin_succ_bool]; refine (sum_congr rfl fun b₀ _ ↦ ?_).trans ih
    rw [walkWeight_snoc, walkWeight_snoc, ← mul_add, stepProb_add_false_true, mul_one]

/-- The ceiling-biased Markov random walk `PMF` on `Fin h → Bool`. -/
def walkPMF (B Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (h : ℕ) : PMF (Fin h → Bool) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (walkWeight B Δ b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ walkWeight_nonneg B h0 h1 b),
      sum_walkWeight, ENNReal.ofReal_one])
@[simp] lemma walkPMF_apply_toReal (B Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {h : ℕ}
    (b : Fin h → Bool) : (walkPMF B Δ h0 h1 h b).toReal = walkWeight B Δ b := by
  simp [walkPMF, ENNReal.toReal_ofReal (walkWeight_nonneg B h0 h1 b)]
lemma sum_walkWeight_eq_prefix (B Δ : ℝ) {h k : ℕ} (hk : k ≤ h) (g : ℤ → ℝ) :
    ∑ b : Fin h → Bool, walkWeight B Δ b * g (walkPos k b) =
      ∑ b₀ : Fin k → Bool, walkWeight B Δ b₀ * g (walkPos k b₀) := by
  induction h, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [sum_fin_succ_bool]; refine (sum_congr rfl fun b₀ _ ↦ ?_).trans ih
    rw [walkWeight_snoc, walkWeight_snoc, walkPos_snoc_of_le hn, walkPos_snoc_of_le hn,
      ← add_mul, ← mul_add, stepProb_add_false_true, mul_one]
lemma sum_walkWeight_succ (B Δ : ℝ) {h i : ℕ} (hi : i < h) (g : ℤ → ℝ) :
    ∑ b : Fin h → Bool, walkWeight B Δ b * g (walkPos (i + 1) b) =
      ∑ b₀ : Fin i → Bool, walkWeight B Δ b₀ *
        (stepProb B Δ (walkPos i b₀) true * g (walkPos i b₀ + 1) +
          stepProb B Δ (walkPos i b₀) false * g (walkPos i b₀ - 1)) := by
  rw [sum_walkWeight_eq_prefix B Δ (Nat.succ_le_of_lt hi), sum_fin_succ_bool]
  refine sum_congr rfl fun b₀ _ ↦ ?_
  rw [walkWeight_snoc, walkWeight_snoc, walkPos_snoc_succ, walkPos_snoc_succ]
  simp only [↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg]; ring

/-- Normalized entropy stochastic process `κ^{(m)}_k(b)` driven by the ceiling-biased walk. -/
def kappaProcess (a : ℕ → ℤ → ℝ) (Hδ ε ω : ℝ) (m k : ℕ) {h : ℕ} (b : Fin h → Bool) : ℝ :=
  a (m - k) (⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ + (walkPos k b - (k : ℤ)) / 2) /
    (2 : ℝ) ^ (m - k)

/-- One-step submartingale drift inequality for `kappaProcess` below a linear horizon `c * m`. -/
theorem kappaProcess_submartingale_step {a : ℕ → ℤ → ℝ} {Hδ ε ω : ℝ}
    (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) (hω0 : 0 < ω)
    (ha_weak : ∀ n (r : ℤ), a (n + 1) r ≤ a n r + a n (r - 1)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ᶠ m : ℕ in atTop, ∀ (Δ : ℝ),
        (∀ n (r : ℤ), m / 2 ≤ n → n < m → r ≤ (rStar Hδ n ε : ℤ) →
          a (n + 1) r ≤ (1 - Δ) * a n r + (1 + Δ) * a n (r - 1)) →
        ∀ (i : ℕ) (t : ℤ), (i : ℝ) < c * (m : ℝ) → (2 : ℤ) ∣ t - (i : ℤ) →
          let r₀ := ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋
          let f := fun k (s : ℤ) ↦ a (m - k) (r₀ + (s - (k : ℤ)) / 2) / (2 : ℝ) ^ (m - k)
          f i t ≤
            stepProb (ω * sqrt m / 2) Δ t true * f (i + 1) (t + 1) +
              stepProb (ω * sqrt m / 2) Δ t false * f (i + 1) (t - 1) := by
  obtain ⟨c, hc0, hc_le, hev⟩ := exists_const_eventually_shift_le_rStar hH0 hε1 hω0
  refine ⟨c, hc0, hc_le, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 4] with m hm hm4 Δ ha_rec i t hi hdvd
  intro r₀ f; have hcm := mul_le_mul_of_nonneg_right hc_le (Nat.cast_nonneg m)
  have h2i : 2 * i < m := by exact_mod_cast (show (2 * (i : ℝ)) < m by linarith)
  have hdiv_minus : (t - 1 - ((i : ℤ) + 1)) / 2 = (t - (i : ℤ)) / 2 - 1 := by
    obtain ⟨q, hq⟩ := hdvd; rw [hq, show t - 1 - ((i : ℤ) + 1) = 2 * (q - 1) by linarith]; omega
  set r := r₀ + (t - (i : ℤ)) / 2
  rw [show f i t = a ((m - (i + 1)) + 1) r / (2 : ℝ) ^ ((m - (i + 1)) + 1) by
        dsimp [f, r]; rw [show m - i = (m - (i + 1)) + 1 by omega],
      show f (i + 1) (t + 1) = a (m - (i + 1)) r / (2 : ℝ) ^ (m - (i + 1)) by
        dsimp [f, r]; rw [show (t + 1 - ((i : ℤ) + 1)) / 2 = (t - (i : ℤ)) / 2 by congr 1; ring],
      show f (i + 1) (t - 1) = a (m - (i + 1)) (r - 1) / (2 : ℝ) ^ (m - (i + 1)) by
        dsimp [f, r]; rw [hdiv_minus, add_sub_assoc], pow_succ]
  by_cases ht : ω * sqrt m / 2 ≤ (t : ℝ)
  · rw [show stepProb (ω * sqrt m / 2) Δ t true = 1 / 2 by simp [stepProb, ht],
      show stepProb (ω * sqrt m / 2) Δ t false = 1 / 2 by simp [stepProb, ht]; ring]
    exact (div_le_div_of_nonneg_right (ha_weak (m - (i + 1)) r) (by positivity)).trans_eq (by ring)
  · push Not at ht
    rw [show stepProb (ω * sqrt m / 2) Δ t true = (1 - Δ) / 2 by simp [stepProb, not_le.mpr ht],
      show stepProb (ω * sqrt m / 2) Δ t false = (1 + Δ) / 2 by
        simp [stepProb, not_le.mpr ht]; ring]
    have hr_le : r ≤ (rStar Hδ (m - (i + 1)) ε : ℤ) := by
      simpa only [r, r₀, show m - i - 1 = m - (i + 1) by omega] using (hm i t hi ht).2
    exact (div_le_div_of_nonneg_right (ha_rec (m - (i + 1)) r (by omega) (by omega) hr_le)
      (by positivity)).trans_eq (by ring)

private lemma kappaProcess_expectation_ge_of_step {a : ℕ → ℤ → ℝ} {Hδ ε ω c₁ Δ : ℝ} {m h : ℕ}
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hhm : (h : ℝ) < c₁ * (m : ℝ))
    (hstep : ∀ (i : ℕ) (t : ℤ), (i : ℝ) < c₁ * (m : ℝ) → (2 : ℤ) ∣ t - (i : ℤ) →
      let r₀ := ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋
      let f := fun k (s : ℤ) ↦ a (m - k) (r₀ + (s - (k : ℤ)) / 2) / (2 : ℝ) ^ (m - k)
      f i t ≤
        stepProb (ω * sqrt m / 2) Δ t true * f (i + 1) (t + 1) +
          stepProb (ω * sqrt m / 2) Δ t false * f (i + 1) (t - 1)) :
    a m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ / (2 : ℝ) ^ m ≤
      ∑ b : Fin h → Bool, walkWeight (ω * sqrt m / 2) Δ b * kappaProcess a Hδ ε ω m h b := by
  set B := ω * sqrt m / 2; set r₀ := ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋
  let f : ℕ → ℤ → ℝ := fun k s ↦ a (m - k) (r₀ + (s - (k : ℤ)) / 2) / (2 : ℝ) ^ (m - k)
  have hmono : ∀ k ≤ h, f 0 0 ≤ ∑ b : Fin h → Bool, walkWeight B Δ b * f k (walkPos k b) := by
    intro k hk; induction k with
    | zero => simp_rw [walkPos_zero, ← sum_mul, sum_walkWeight, one_mul]; exact le_rfl
    | succ k ih =>
      have hk_lt : k < h := Nat.lt_of_succ_le hk; refine (ih hk_lt.le).trans ?_
      rw [sum_walkWeight_eq_prefix B Δ hk_lt.le, sum_walkWeight_succ B Δ hk_lt]
      exact sum_le_sum fun b₀ _ ↦ mul_le_mul_of_nonneg_left
        (hstep k (walkPos k b₀) ((Nat.cast_lt.mpr hk_lt).trans hhm)
          (two_dvd_walkPos_sub le_rfl b₀)) (walkWeight_nonneg B hΔ0 hΔ1 b₀)
  simpa only [f, Nat.sub_zero, Nat.cast_zero, sub_zero, Int.zero_ediv, add_zero, kappaProcess, r₀]
    using hmono h le_rfl

/-- For any horizon `h(m) = o(m)` and sufficiently large `m`, `κ^{(m)}_0 ≤ E[κ^{(m)}_h]`. -/
theorem kappaProcess_expectation_ge_initial {a : ℕ → ℤ → ℝ} {Hδ ε ω : ℝ}
    (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) (hω0 : 0 < ω)
    (ha_weak : ∀ n (r : ℤ), a (n + 1) r ≤ a n r + a n (r - 1))
    {h : ℕ → ℕ} (hh : Tendsto (fun m : ℕ ↦ (h m : ℝ) / (m : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop, ∀ (Δ : ℝ), 0 ≤ Δ → Δ ≤ 1 →
      (∀ n (r : ℤ), m / 2 ≤ n → n < m → r ≤ (rStar Hδ n ε : ℤ) →
        a (n + 1) r ≤ (1 - Δ) * a n r + (1 + Δ) * a n (r - 1)) →
      a m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ / (2 : ℝ) ^ m ≤
        ∑ b : Fin (h m) → Bool,
          walkWeight (ω * sqrt m / 2) Δ b * kappaProcess a Hδ ε ω m (h m) b := by
  obtain ⟨c, hc0, _, hev⟩ := kappaProcess_submartingale_step hH0 hε1 hω0 ha_weak
  filter_upwards [hev, eventually_ge_atTop 1, hh.eventually (eventually_lt_nhds hc0)]
    with m hstep hm1 hlt Δ hΔ0 hΔ1 ha_rec
  exact kappaProcess_expectation_ge_of_step hΔ0 hΔ1
    ((div_lt_iff₀ (Nat.cast_pos.mpr hm1)).mp hlt) (hstep Δ ha_rec)

/-- Path probability weight of the i.i.d. `±1` biased random walk with `P(+1) = (1 - Δ) / 2`. -/
def biasedWeight (Δ : ℝ) {h : ℕ} (b : Fin h → Bool) : ℝ :=
  ∏ j : Fin h, if b j then (1 - Δ) / 2 else (1 + Δ) / 2
lemma biasedWeight_nonneg {Δ : ℝ} (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {h : ℕ} (b : Fin h → Bool) :
    0 ≤ biasedWeight Δ b := prod_nonneg fun _ _ ↦ by split_ifs <;> linarith
lemma biasedWeight_snoc (Δ : ℝ) {h : ℕ} (b₀ : Fin h → Bool) (s : Bool) :
    biasedWeight Δ (Fin.snoc (α := fun _ : Fin (h + 1) ↦ Bool) b₀ s) =
      biasedWeight Δ b₀ * (if s then (1 - Δ) / 2 else (1 + Δ) / 2) := by
  rw [biasedWeight, Fin.prod_univ_castSucc, biasedWeight]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j _ ↦ by rw [Fin.snoc_castSucc])
    (by rw [Fin.snoc_last])
lemma sum_biasedWeight (Δ : ℝ) (h : ℕ) : ∑ b : Fin h → Bool, biasedWeight Δ b = 1 := by
  induction h with
  | zero => simp [biasedWeight]
  | succ h ih =>
    rw [sum_fin_succ_bool]; refine (sum_congr rfl fun b₀ _ ↦ ?_).trans ih
    rw [biasedWeight_snoc, biasedWeight_snoc]; simp; ring

/-- The i.i.d. biased random walk `PMF` on `Fin h → Bool`. -/
def biasedPMF (Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (h : ℕ) : PMF (Fin h → Bool) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (biasedWeight Δ b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ biasedWeight_nonneg h0 h1 b),
      sum_biasedWeight, ENNReal.ofReal_one])
@[simp] lemma biasedPMF_apply_toReal (Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) {h : ℕ}
    (b : Fin h → Bool) : (biasedPMF Δ h0 h1 h b).toReal = biasedWeight Δ b := by
  simp [biasedPMF, ENNReal.toReal_ofReal (biasedWeight_nonneg h0 h1 b)]
lemma walkWeight_eq_biasedWeight_of_stayBelow {B Δ : ℝ} {h : ℕ} {b : Fin h → Bool}
    (hstay : ∀ k ≤ h, (walkPos k b : ℝ) < B) : walkWeight B Δ b = biasedWeight Δ b := by
  rw [walkWeight, biasedWeight]; refine prod_congr rfl fun j _ ↦ ?_
  rw [stepProb]; simp only [not_le.mpr (hstay j j.isLt.le), ↓reduceIte]; cases b j <;> simp; ring
private lemma pmf_toMeasure_real_filter {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (P : α → Prop) [DecidablePred P] :
    p.toMeasure.real {a | P a} = ∑ a : α with P a, (p a).toReal := by
  rw [show ({a | P a} : Set α) = ((univ.filter P : Finset α) : Set α) by ext a; simp,
    Measure.real, ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  exact sum_congr (by ext a; simp) fun a _ ↦ by
    rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
private lemma walkWeight_hitCeiling_eq_biasedWeight (B Δ : ℝ) (h : ℕ) :
    (by classical exact ∑ b : Fin h → Bool with ∃ k ≤ h, B ≤ (walkPos k b : ℝ), walkWeight B Δ b) =
      (by classical exact ∑ b : Fin h → Bool with ∃ k ≤ h, B ≤ (walkPos k b : ℝ),
        biasedWeight Δ b) := by
  classical
  have hstay_eq : ∑ b : Fin h → Bool with ¬ ∃ k ≤ h, B ≤ (walkPos k b : ℝ), walkWeight B Δ b =
      ∑ b : Fin h → Bool with ¬ ∃ k ≤ h, B ≤ (walkPos k b : ℝ), biasedWeight Δ b :=
    sum_congr rfl fun b hb ↦ walkWeight_eq_biasedWeight_of_stayBelow (by
      have := (mem_filter.mp hb).2; push Not at this; exact this)
  have h1 := sum_filter_add_sum_filter_not univ
    (fun b : Fin h → Bool ↦ ∃ k ≤ h, B ≤ (walkPos k b : ℝ)) (walkWeight B Δ)
  have h2 := sum_filter_add_sum_filter_not univ
    (fun b : Fin h → Bool ↦ ∃ k ≤ h, B ≤ (walkPos k b : ℝ)) (biasedWeight Δ)
  rw [sum_walkWeight] at h1; rw [sum_biasedWeight] at h2; linarith

/-- Exact coupling of ceiling-hitting probabilities between `walkPMF` and `biasedPMF`. -/
theorem walkPMF_hitCeiling_eq_biasedPMF (B Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) (h : ℕ) :
    (walkPMF B Δ h0 h1 h).toMeasure.real {b : Fin h → Bool | ∃ k ≤ h, B ≤ (walkPos k b : ℝ)} =
      (biasedPMF Δ h0 h1 h).toMeasure.real {b : Fin h → Bool | ∃ k ≤ h, B ≤ (walkPos k b : ℝ)} := by
  classical
  rw [pmf_toMeasure_real_filter, pmf_toMeasure_real_filter]
  simp_rw [walkPMF_apply_toReal, biasedPMF_apply_toReal]
  exact walkWeight_hitCeiling_eq_biasedWeight B Δ h

private lemma biasedWeight_hitCeiling_le {B Δ : ℝ} (hB : 0 < B) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (h : ℕ) :
    (by classical exact ∑ b : Fin h → Bool with ∃ k ≤ h, B ≤ (walkPos k b : ℝ),
      biasedWeight Δ b) ≤ (1 - Δ) ^ B := by
  classical
  set r : ℝ := (1 + Δ) / (1 - Δ)
  have hr_gt1 : 1 < r := (one_lt_div (by linarith)).mpr (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
  let stoppedVal : ∀ {n : ℕ}, (Fin n → Bool) → ℝ := fun {n} b ↦
    if hhit : ∃ k ≤ n, B ≤ (walkPos k b : ℝ) then r ^ (walkPos (Nat.find hhit) b)
    else r ^ (walkPos n b)
  have hstop_expect : ∀ n : ℕ, ∑ b : Fin n → Bool, biasedWeight Δ b * stoppedVal b = 1 := by
    intro n; induction n with
    | zero =>
      rw [show (univ : Finset (Fin 0 → Bool)) = {Fin.elim0} by
        ext f; simp only [mem_univ, mem_singleton, true_iff]; ext i; exact i.elim0, sum_singleton]
      simp [stoppedVal, biasedWeight, not_le.mpr hB]
    | succ n ih =>
      rw [sum_fin_succ_bool]; refine (sum_congr rfl fun b₀ _ ↦ ?_).trans ih
      by_cases hhit₀ : ∃ k ≤ n, B ≤ (walkPos k b₀ : ℝ)
      · have hconst : ∀ s : Bool, stoppedVal (snocB b₀ s) = stoppedVal b₀ := fun s ↦ by
          have ⟨k, hk, hle⟩ := hhit₀
          have hhit₁ : ∃ k ≤ n + 1, B ≤ (walkPos k (snocB b₀ s) : ℝ) :=
            ⟨k, Nat.le_succ_of_le hk, by rwa [walkPos_snoc_of_le hk]⟩
          have hsp₀ := Nat.find_spec hhit₀
          have hfind_le : Nat.find hhit₁ ≤ Nat.find hhit₀ :=
            Nat.find_min' hhit₁ ⟨Nat.le_succ_of_le hsp₀.1, by
              rw [walkPos_snoc_of_le hsp₀.1]; exact hsp₀.2⟩
          have hfind_eq : Nat.find hhit₁ = Nat.find hhit₀ := le_antisymm hfind_le <|
            Nat.find_min' hhit₀ ⟨hfind_le.trans hsp₀.1, by
              have h2 := (Nat.find_spec hhit₁).2
              rwa [walkPos_snoc_of_le (hfind_le.trans hsp₀.1)] at h2⟩
          dsimp only [stoppedVal]
          simp only [hhit₁, hhit₀, ↓reduceDIte, hfind_eq, walkPos_snoc_of_le hsp₀.1]
        rw [hconst true, hconst false, biasedWeight_snoc, biasedWeight_snoc]; simp; ring
      · have hval : ∀ s : Bool, stoppedVal (snocB b₀ s) = r ^ walkPos (n + 1) (snocB b₀ s) := by
          intro s; dsimp only [stoppedVal]; split_ifs with hhit₁
          · rw [show Nat.find hhit₁ = n + 1 by
              by_contra hne
              have hlt : Nat.find hhit₁ ≤ n := by have := (Nat.find_spec hhit₁).1; omega
              have hsp := (Nat.find_spec hhit₁).2; rw [walkPos_snoc_of_le hlt] at hsp
              exact hhit₀ ⟨Nat.find hhit₁, hlt, hsp⟩]
          · rfl
        have hsb₀ : stoppedVal b₀ = r ^ walkPos n b₀ := by simp [stoppedVal, hhit₀]
        rw [hval true, hval false, hsb₀, biasedWeight_snoc, biasedWeight_snoc, walkPos_snoc_succ,
          walkPos_snoc_succ]
        simp only [↓reduceIte, Bool.false_eq_true, ← sub_eq_add_neg,
          zpow_add_one₀ hr_pos.ne', zpow_sub_one₀ hr_pos.ne']
        have h1 : 1 - Δ ≠ 0 := by linarith
        have h2 : 1 + Δ ≠ 0 := by linarith
        have hmart : ((1 - Δ) / 2) * r + ((1 + Δ) / 2) * r⁻¹ = 1 := by dsimp [r]; field_simp; ring
        linear_combination (biasedWeight Δ b₀ * r ^ walkPos n b₀) * hmart
  have hmarkov : r ^ B *
      (∑ b : Fin h → Bool with ∃ k ≤ h, B ≤ (walkPos k b : ℝ), biasedWeight Δ b) ≤ 1 := by
    rw [Finset.mul_sum, ← hstop_expect h]
    exact (sum_le_sum fun b hb ↦ by
      have hhit := (mem_filter.mp hb).2; rw [mul_comm (r ^ B)]
      refine mul_le_mul_of_nonneg_left ?_ (biasedWeight_nonneg hΔ0.le hΔ1.le b)
      dsimp only [stoppedVal]; simp only [hhit, ↓reduceDIte, ← rpow_intCast]
      exact rpow_le_rpow_of_exponent_le hr_gt1.le (Nat.find_spec hhit).2).trans
      (sum_le_univ_sum_of_nonneg fun b ↦ mul_nonneg (biasedWeight_nonneg hΔ0.le hΔ1.le b)
        (by dsimp only [stoppedVal]; split_ifs <;> positivity))
  have hdiv := (le_div_iff₀' (rpow_pos_of_pos hr_pos B)).mpr hmarkov
  rw [one_div, ← inv_rpow hr_pos.le] at hdiv
  refine hdiv.trans (rpow_le_rpow (inv_nonneg.mpr hr_pos.le) ?_ hB.le)
  dsimp [r]; rw [inv_div]; exact div_le_self (by linarith) (by linarith)

private lemma biasedWeight_drift_tail_le {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (h : ℕ) :
    (by classical exact ∑ b : Fin h → Bool with -(h : ℝ) * Δ / 2 < (walkPos h b : ℝ),
      biasedWeight Δ b) ≤ exp (-(h : ℝ) * Δ ^ 2 / 8) := by
  classical
  let q : unitInterval := ⟨(1 - Δ) / 2, by linarith, by linarith⟩
  let ν : Measure Bool := Ber(true, false, q)
  let P : Measure (Fin h → Bool) := Measure.pi fun _ ↦ ν
  let fstep : Bool → ℝ := fun s ↦ if s then 1 else -1
  let X : Fin h → (Fin h → Bool) → ℝ := fun j b ↦ fstep (b j)
  have hX_mean : ∀ j : Fin h, ∫ b, X j b ∂P = -Δ := fun j ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin h ↦ ν) j
    have h1 := integral_map (μ := P) hmp.measurable.aemeasurable
      (Measurable.of_discrete (f := fstep)).aestronglyMeasurable
    rw [hmp.map_eq, integral_bernoulliMeasure] at h1
    change ((1 - Δ) / 2 : ℝ) • (1 : ℝ) + (1 - (1 - Δ) / 2 : ℝ) • (-1 : ℝ) = ∫ b, X j b ∂P at h1
    simp only [smul_eq_mul] at h1; linarith
  have hhoef := hoeffding_upper (P := P) (X := X) (a := fun _ ↦ -1) (b := fun _ ↦ 1)
    (iIndepFun_pi (μ := fun _ : Fin h ↦ ν) (X := fun _ ↦ fstep)
      fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun j ↦ ((Measurable.of_discrete (f := fstep)).comp (measurable_pi_apply j)).aemeasurable)
    (fun j ↦ ae_of_all _ fun b ↦ by dsimp [X, fstep]; split_ifs <;> norm_num)
    (by positivity : 0 ≤ (h : ℝ) * Δ / 2)
  have hP_sing : ∀ b : Fin h → Bool, P.real {b} = biasedWeight Δ b := fun b ↦ by
    rw [Measure.real, show ({b} : Set (Fin h → Bool)) = Set.univ.pi fun j ↦ {b j} by
      ext f; simp [funext_iff], Measure.pi_pi, ENNReal.toReal_prod, biasedWeight]
    refine prod_congr rfl fun j _ ↦ ?_; change ν.real {b j} = _
    cases b j
    · rw [bernoulliMeasure_real_apply_of_notMem_of_mem q MeasurableSet.of_discrete
        (by simp) (by simp)]; change 1 - (1 - Δ) / 2 = (1 + Δ) / 2; ring
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem q MeasurableSet.of_discrete
        (by simp) (by simp)
  rw [show ∑ b : Fin h → Bool with -(h : ℝ) * Δ / 2 < (walkPos h b : ℝ), biasedWeight Δ b =
      P.real {b : Fin h → Bool | -(h : ℝ) * Δ / 2 < (walkPos h b : ℝ)} by
    rw [show {b : Fin h → Bool | -(h : ℝ) * Δ / 2 < (walkPos h b : ℝ)} =
      ((univ.filter fun b : Fin h → Bool ↦ -(h : ℝ) * Δ / 2 < (walkPos h b : ℝ)) : Set _) by
        ext b; simp, Measure.real, ← sum_measure_singleton,
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _]
    exact sum_congr (by ext b; simp) fun b _ ↦ (hP_sing b).symm]
  refine (measureReal_mono fun b hb ↦ ?_).trans (hhoef.trans_eq ?_)
  · simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [← show (walkPos h b : ℝ) = ∑ j : Fin h, X j b by
      rw [walkPos, filter_true_of_mem fun j _ ↦ j.isLt, Int.cast_sum]
      exact sum_congr rfl fun j _ ↦ by dsimp [X, fstep]; split_ifs <;> simp]
    simp_rw [hX_mean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  · congr 1; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp
    · have hne : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'; field_simp; ring

end MarkovWalk

/-! ### 5. Entropy Decay, Sharpness Lower Bound, and Abstract Polarization Decay -/

section MainDecayTheorems

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -log (1 - x) ≤ 2 * x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1p2x : 0 < 1 + 2 * x := by linarith
  have hdiv : 1 / (1 + 2 * x) ≤ 1 - x := (div_le_iff₀ h1p2x).mpr (by nlinarith)
  have hlog : -log (1 + 2 * x) ≤ log (1 - x) := by
    simpa [one_div, log_inv] using log_le_log (by positivity) hdiv
  linarith [log_le_sub_one_of_pos h1p2x]

private lemma rmdef_case2_bounds {c₁ Δ_eff c_exp C ω M₀ : ℝ} {m h : ℕ}
    (hm1 : 1 ≤ m) (hc₁_pos : 0 < c₁) (hc₁_le : c₁ ≤ 1 / 2)
    (hΔ_pos : 0 < Δ_eff) (hΔ_lt1 : Δ_eff < 1)
    (hc_exp_pos : 0 < c_exp) (hc_exp_le : c_exp ≤ c₁ ^ 2 / 2048)
    (hh_lb : (c₁ / 4) * (m : ℝ) ≤ (h : ℝ))
    (hM₀_1 : 64 * (|C - ω| + 1) / c₁ ≤ M₀) (hM₀_3 : 128 * c_exp / c₁ ≤ M₀) (hM₀_4 : 1 ≤ M₀)
    (hge_M₀ : M₀ ≤ (-log (1 - Δ_eff)) * sqrt m)
    (hsq_ge : 64 * (|C - ω| + 1) / c₁ ≤ sqrt m)
    (hL_div : (-log (1 - Δ_eff)) / sqrt m ≤ 1) :
    8 * (|C - ω| + 1) * sqrt m ≤ (h : ℝ) * Δ_eff ∧
      c_exp * (-log (1 - Δ_eff)) * sqrt m ≤ (h : ℝ) * Δ_eff ^ 2 / 8 ∧
      c_exp * (-log (1 - Δ_eff)) * sqrt m ≤ ((h : ℝ) * Δ_eff) ^ 2 / (32 * (m : ℝ)) := by
  set L_eff := -log (1 - Δ_eff)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hsq_pos : 0 < sqrt m := sqrt_pos.mpr hm_pos
  have hsq_sq : sqrt m * sqrt m = (m : ℝ) := mul_self_sqrt hm_pos.le
  have hL_pos : 0 < L_eff := by
    dsimp [L_eff]; linarith [log_neg (by linarith : 0 < 1 - Δ_eff) (by linarith : 1 - Δ_eff < 1)]
  rcases le_or_gt Δ_eff (1 / 2) with hΔ_half | hΔ_half
  · have hL_le : L_eff ≤ 2 * Δ_eff := neg_log_one_sub_le_two_mul hΔ_pos.le hΔ_half
    have hhΔ : (c₁ / 8) * (m : ℝ) * L_eff ≤ (h : ℝ) * Δ_eff := by
      calc (c₁ / 8) * (m : ℝ) * L_eff = ((c₁ / 4) * (m : ℝ)) * (L_eff / 2) := by ring
        _ ≤ (h : ℝ) * Δ_eff := mul_le_mul hh_lb (by linarith) (by positivity) (by positivity)
    have hM1 : 64 * (|C - ω| + 1) ≤ c₁ * M₀ := (div_le_iff₀' hc₁_pos).mp hM₀_1
    have hM3 : 128 * c_exp ≤ c₁ * M₀ := (div_le_iff₀' hc₁_pos).mp hM₀_3
    refine ⟨?_, ?_, ?_⟩
    · calc 8 * (|C - ω| + 1) * sqrt m ≤ ((c₁ / 8) * M₀) * sqrt m := by nlinarith
        _ ≤ ((c₁ / 8) * (L_eff * sqrt m)) * sqrt m := by gcongr
        _ = (c₁ / 8) * (m : ℝ) * L_eff := by linear_combination (c₁ / 8 * L_eff) * hsq_sq
        _ ≤ (h : ℝ) * Δ_eff := hhΔ
    · calc c_exp * L_eff * sqrt m = c_exp * (L_eff * sqrt m) := by ring
        _ ≤ ((c₁ / 128) * M₀) * (L_eff * sqrt m) := by nlinarith
        _ ≤ ((c₁ / 128) * (L_eff * sqrt m)) * (L_eff * sqrt m) := by gcongr
        _ = ((c₁ / 4) * (m : ℝ)) * (L_eff / 2) ^ 2 / 8 := by
            linear_combination (c₁ / 128 * L_eff ^ 2) * hsq_sq
        _ ≤ (h : ℝ) * Δ_eff ^ 2 / 8 := by gcongr; linarith
    · have h1_le : 1 ≤ L_eff * sqrt m := hM₀_4.trans hge_M₀
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      calc c_exp * L_eff * sqrt m ≤ (c₁ ^ 2 / 2048) * (L_eff * sqrt m) * 1 := by nlinarith
        _ ≤ (c₁ ^ 2 / 2048) * (L_eff * sqrt m) * (L_eff * sqrt m) := by gcongr
        _ = (c₁ ^ 2 / 2048) * L_eff ^ 2 * (m : ℝ) := by
            linear_combination (c₁ ^ 2 / 2048 * L_eff ^ 2) * hsq_sq
        _ = ((c₁ / 8) * (m : ℝ) * L_eff) ^ 2 / (32 * (m : ℝ)) := by field_simp; ring
        _ ≤ ((h : ℝ) * Δ_eff) ^ 2 / (32 * (m : ℝ)) := by gcongr
  · have hhΔ : (c₁ / 8) * (m : ℝ) ≤ (h : ℝ) * Δ_eff := by
      calc (c₁ / 8) * (m : ℝ) = ((c₁ / 4) * (m : ℝ)) * (1 / 2) := by ring
        _ ≤ (h : ℝ) * Δ_eff := mul_le_mul hh_lb hΔ_half.le (by norm_num) (by positivity)
    have hLm : L_eff * sqrt m ≤ (m : ℝ) := by
      have hL_le_sq : L_eff ≤ sqrt m := (div_le_one hsq_pos).mp hL_div
      calc L_eff * sqrt m ≤ sqrt m * sqrt m := mul_le_mul_of_nonneg_right hL_le_sq hsq_pos.le
        _ = (m : ℝ) := hsq_sq
    have hsq1 : 64 * (|C - ω| + 1) ≤ c₁ * sqrt m := (div_le_iff₀' hc₁_pos).mp hsq_ge
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    refine ⟨?_, ?_, ?_⟩
    · calc 8 * (|C - ω| + 1) * sqrt m ≤ ((c₁ / 8) * sqrt m) * sqrt m := by nlinarith
        _ = (c₁ / 8) * (m : ℝ) := by rw [mul_assoc, hsq_sq]
        _ ≤ (h : ℝ) * Δ_eff := hhΔ
    · calc c_exp * L_eff * sqrt m = c_exp * (L_eff * sqrt m) := by ring
        _ ≤ (c₁ / 128) * (m : ℝ) := mul_le_mul (by nlinarith) hLm (by positivity) (by positivity)
        _ = ((c₁ / 4) * (m : ℝ)) * (1 / 2 : ℝ) ^ 2 / 8 := by ring
        _ ≤ (h : ℝ) * Δ_eff ^ 2 / 8 := by gcongr
    · calc c_exp * L_eff * sqrt m = c_exp * (L_eff * sqrt m) := by ring
        _ ≤ (c₁ ^ 2 / 2048) * (m : ℝ) := mul_le_mul hc_exp_le hLm (by positivity) (by positivity)
        _ = ((c₁ / 8) * (m : ℝ)) ^ 2 / (32 * (m : ℝ)) := by field_simp; ring
        _ ≤ ((h : ℝ) * Δ_eff) ^ 2 / (32 * (m : ℝ)) := by gcongr

private lemma rmdef_third_term_pointwise {a : ℕ → ℤ → ℝ} {Hδ ε ω Δ_eff : ℝ}
    {m h : ℕ} {b : Fin h → Bool} (hm1 : 1 ≤ m) (hh_half : h ≤ m / 2) (hΔ_nn : 0 ≤ Δ_eff)
    (ha_bdd : ∀ n (r : ℤ), 0 ≤ a n r ∧ a n r ≤ binomSumLE n r)
    (hh_large : 8 * (|cStar Hδ ε - ω| + 1) * sqrt m ≤ (h : ℝ) * Δ_eff)
    (hpos_le : (walkPos h b : ℝ) ≤ -(h : ℝ) * Δ_eff / 2) :
    kappaProcess a Hδ ε ω m h b ≤ exp (-((h : ℝ) * Δ_eff) ^ 2 / (32 * (m : ℝ))) := by
  rw [kappaProcess]
  set r_h : ℤ := ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ + (walkPos h b - (h : ℤ)) / 2
  refine (div_le_div_of_nonneg_right (ha_bdd (m - h) r_h).2 (by positivity)).trans ?_
  rw [← binomFracLE_def, binomFracLE_eq_binomial_real]
  have hediv : (((walkPos h b - (h : ℤ)) / 2 : ℤ) : ℝ) ≤ ((walkPos h b : ℝ) - (h : ℝ)) / 2 := by
    have : (2 : ℝ) * (((walkPos h b - (h : ℤ)) / 2 : ℤ) : ℝ) ≤ (walkPos h b : ℝ) - (h : ℝ) := by
      exact_mod_cast Int.mul_ediv_self_le (x := walkPos h b - (h : ℤ)) (by norm_num : (2 : ℤ) ≠ 0)
    linarith
  have hrh_le : (r_h : ℝ) ≤ ((m - h : ℕ) : ℝ) * (halfUnit : ℝ) - (h : ℝ) * Δ_eff / 8 := by
    have h1 : (r_h : ℝ) ≤ (m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m +
        (-(h : ℝ) * Δ_eff / 2 - (h : ℝ)) / 2 := by
      dsimp [r_h]; push_cast; linarith [Int.floor_le ((m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m)]
    have h2 : (cStar Hδ ε - ω) * sqrt m ≤ (|cStar Hδ ε - ω| + 1) * sqrt m := by
      nlinarith [le_abs_self (cStar Hδ ε - ω), sqrt_nonneg m]
    change (r_h : ℝ) ≤ ((m - h : ℕ) : ℝ) * (1 / 2 : ℝ) - (h : ℝ) * Δ_eff / 8
    rw [Nat.cast_sub (hh_half.trans (Nat.div_le_self m 2))]; linarith
  refine (measureReal_mono (μ := Bin(m - h, halfUnit)) fun k hk ↦
    (show (k : ℝ) ≤ (r_h : ℝ) by exact_mod_cast hk).trans hrh_le).trans <|
    (binomial_real_le_sub_le_exp_okamoto (m - h) halfUnit (by change (1 / 2 : ℝ) ≤ 1 / 2; rfl)
      (by positivity)).trans (exp_le_exp.mpr ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hmh_pos : (0 : ℝ) < (m - h : ℕ) := Nat.cast_pos.mpr (by omega)
  change -(((h : ℝ) * Δ_eff / 8) ^ 2) /
      (2 * ((m - h : ℕ) : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) ≤
    -((h : ℝ) * Δ_eff) ^ 2 / (32 * (m : ℝ))
  rw [show -(((h : ℝ) * Δ_eff / 8) ^ 2) /
      (2 * ((m - h : ℕ) : ℝ) * (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))) =
      -((h : ℝ) * Δ_eff) ^ 2 / (32 * ((m - h : ℕ) : ℝ)) by ring,
    neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le m h) (by norm_num))

/-- Sub-exponential decay bound for a monotone bounded sequence satisfying a biased Pascal-type
recurrence below `rStar Hδ m ε` with drift parameter `Δ m ∈ (0, 1)`, slow-growth condition
`(-log (1 - Δ m)) / √m → 0`, and local regularity on `[m / 2, m)`: there exists `c > 0` such that
eventually `a m ⌊m / 2 + (cStar Hδ ε - ω) √m⌋ ≤ 2 ^ m * 2 ^ (-c * (-log (1 - Δ m)) * √m)`. -/
theorem rmdef_bound {a : ℕ → ℤ → ℝ} {Hδ ε ω : ℝ} {Δ : ℕ → ℝ}
    (hH0 : 0 < Hδ) (hε1 : ε < 1 - Hδ) (hω0 : 0 < ω)
    (ha_bdd : ∀ m (r : ℤ), 0 ≤ a m r ∧ a m r ≤ binomSumLE m r)
    (ha_mono : ∀ m (r : ℤ), r ≤ (rStar Hδ m ε : ℤ) → a m (r - 1) ≤ a m r)
    (ha_weak : ∀ m (r : ℤ), a (m + 1) r ≤ a m r + a m (r - 1))
    (hΔ_pos : ∀ m, 0 < Δ m) (hΔ_lt : ∀ m, Δ m < 1)
    (hΔ_slow : Tendsto (fun m : ℕ ↦ (-log (1 - Δ m)) / sqrt m) atTop (𝓝 0))
    (hΔ_reg : ∃ κ > 0, ∀ᶠ m : ℕ in atTop, ∀ n, m / 2 ≤ n → n < m →
      κ * (-log (1 - Δ m)) ≤ -log (1 - Δ n))
    (ha_rec : ∀ m (r : ℤ), r ≤ (rStar Hδ m ε : ℤ) →
      a (m + 1) r ≤ (1 - Δ m) * a m r + (1 + Δ m) * a m (r - 1)) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      a m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-c * (-log (1 - Δ m)) * sqrt m) := by
  classical
  obtain ⟨c₁, hc₁_pos, hc₁_le, hstep_ev⟩ := kappaProcess_submartingale_step hH0 hε1 hω0 ha_weak
  obtain ⟨κ₀, hκ₀_pos, hκ₀_ev⟩ := hΔ_reg
  set κ := min κ₀ 1; have hκ_pos : 0 < κ := lt_min hκ₀_pos zero_lt_one
  let L : ℕ → ℝ := fun m ↦ -log (1 - Δ m)
  let Δ_eff : ℕ → ℝ := fun m ↦ 1 - (1 - Δ m) ^ κ
  let L_eff : ℕ → ℝ := fun m ↦ -log (1 - Δ_eff m)
  let h : ℕ → ℕ := fun m ↦ ⌊(c₁ / 2) * (m : ℝ)⌋₊
  have hL_pos : ∀ m, 0 < L m := fun m ↦ by
    dsimp [L]; linarith [log_neg (by linarith [hΔ_lt m] : 0 < 1 - Δ m) (by linarith [hΔ_pos m])]
  have hΔ_eff_pos : ∀ m, 0 < Δ_eff m := fun m ↦ by
    dsimp [Δ_eff]
    linarith [rpow_lt_one (by linarith [hΔ_lt m] : 0 ≤ 1 - Δ m) (by linarith [hΔ_pos m]) hκ_pos]
  have hΔ_eff_lt1 : ∀ m, Δ_eff m < 1 := fun m ↦ by
    dsimp [Δ_eff]; linarith [rpow_pos_of_pos (by linarith [hΔ_lt m] : 0 < 1 - Δ m) κ]
  have hL_eff_eq : ∀ m, L_eff m = κ * L m := fun m ↦ by
    dsimp [L_eff, Δ_eff, L]; rw [show 1 - (1 - (1 - Δ m) ^ κ) = (1 - Δ m) ^ κ by ring,
      log_rpow (by linarith [hΔ_lt m])]; ring
  have hL_eff_pos : ∀ m, 0 < L_eff m := fun m ↦ by
    rw [hL_eff_eq]; exact mul_pos hκ_pos (hL_pos m)
  have hL_eff_slow : Tendsto (fun m : ℕ ↦ L_eff m / sqrt m) atTop (𝓝 0) := by
    simpa only [hL_eff_eq, mul_div_assoc, mul_zero] using hΔ_slow.const_mul κ
  set C := cStar Hδ ε
  set c_exp : ℝ := min (ω / 2) (c₁ ^ 2 / 2048)
  have hc_exp_pos : 0 < c_exp := lt_min (by positivity) (by positivity)
  set M₀ : ℝ := max (64 * (|C - ω| + 1) / c₁) (max (2 * log 3 / c_exp) (max (128 * c_exp / c₁) 1))
  have hM₀_ge1 : 1 ≤ M₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀_ge1
  set p₀ : ℝ := cdf (gaussianReal 0 1) (2 * (C - ω))
  have hp₀_lt1 : p₀ < 1 := by
    have h1e : 0 < 1 - ε := by linarith
    have hdiv_pos : 0 < Hδ / (1 - ε) := div_pos hH0 h1e
    have hle : p₀ ≤ 1 - Hδ / (1 - ε) :=
      (monotone_cdf (gaussianReal 0 1) (by linarith)).trans_eq (cdf_two_mul_cStar hH0 hε1)
    linarith
  have hp₀_nn : 0 ≤ p₀ := cdf_nonneg (gaussianReal 0 1) _
  set q : ℝ := (p₀ + 1) / 2
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hneg_log_q : 0 < -log q := by linarith [log_neg hq_pos hq_lt1]
  set c' : ℝ := min (c_exp / 2) ((-log q) / M₀)
  have hc'_pos : 0 < c' := lt_min (by positivity) (div_pos hneg_log_q hM₀_pos)
  refine ⟨c' * κ / log 2, by positivity, ?_⟩
  have hlog2 : (log 2 : ℝ) ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hp₀_lt_q : p₀ < q := by dsimp [q]; linarith
  filter_upwards [hκ₀_ev, hstep_ev, eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 / c₁)),
    (tendsto_binomFracLE_floor (C - ω)).eventually (eventually_lt_nhds hp₀_lt_q),
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (64 * (|C - ω| + 1) / c₁)),
    hL_eff_slow.eventually (eventually_le_nhds zero_lt_one)]
    with m hκ_m hstep hm2 hm_lb hbf_lt hsq_ge hL_div
  dsimp only [Function.comp_apply] at hsq_ge
  have hgoal_red : a m ⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ / (2 : ℝ) ^ m ≤
      exp (-c' * L_eff m * sqrt m) →
      a m ⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ ≤
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-(c' * κ / log 2) * L m * sqrt m) := fun hbd ↦ by
    refine ((div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp (hbd.trans_eq ?_)).trans_eq
      (mul_comm _ _)
    rw [rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1
    rw [hL_eff_eq m]; field_simp
  apply hgoal_red
  by_cases hsmall : L_eff m * sqrt m < M₀
  · calc a m ⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ / (2 : ℝ) ^ m
        ≤ binomFracLE m ⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ :=
          div_le_div_of_nonneg_right (ha_bdd m _).2 (by positivity)
      _ ≤ q := hbf_lt.le
      _ = exp (log q) := (exp_log hq_pos).symm
      _ ≤ exp (-c' * L_eff m * sqrt m) := exp_le_exp.mpr <| by
          have hc'_le : c' ≤ (-log q) / M₀ := min_le_right _ _
          have hprod : c' * (L_eff m * sqrt m) ≤ ((-log q) / M₀) * M₀ :=
            mul_le_mul hc'_le hsmall.le (mul_nonneg (hL_eff_pos m).le (sqrt_nonneg m))
              (by positivity)
          rw [div_mul_cancel₀ _ hM₀_pos.ne'] at hprod; linarith
  · push Not at hsmall
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hh_ub : (h m : ℝ) ≤ (c₁ / 2) * (m : ℝ) := Nat.floor_le (by positivity)
    have hhm : (h m : ℝ) < c₁ * (m : ℝ) := by nlinarith
    have hh_half : h m ≤ m / 2 := by
      have : (2 * h m : ℝ) ≤ (m : ℝ) := by nlinarith
      have : 2 * h m ≤ m := by exact_mod_cast this
      omega
    have hh_lb : (c₁ / 4) * (m : ℝ) ≤ (h m : ℝ) := by
      have h1 : 1 ≤ (c₁ / 4) * (m : ℝ) := by
        have := (div_le_iff₀ hc₁_pos).mp hm_lb; linarith
      linarith [Nat.sub_one_lt_floor ((c₁ / 2) * (m : ℝ))]
    have hΔ_eff_le1 : Δ_eff m ≤ 1 := (hΔ_eff_lt1 m).le
    have hrec_eff : ∀ n (r : ℤ), m / 2 ≤ n → n < m → r ≤ (rStar Hδ n ε : ℤ) →
        a (n + 1) r ≤ (1 - Δ_eff m) * a n r + (1 + Δ_eff m) * a n (r - 1) := fun n r hn1 hn2 hr ↦ by
      have hlog_le : L_eff m ≤ L n := by
        rw [hL_eff_eq]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hL_pos m).le).trans (hκ_m n hn1 hn2)
      have hΔ_le : Δ_eff m ≤ Δ n := by
        linarith [(log_le_log_iff (by linarith [hΔ_lt n]) (by linarith [hΔ_eff_lt1 m])).mp
          (by dsimp [L_eff, L] at hlog_le; linarith : log (1 - Δ n) ≤ log (1 - Δ_eff m))]
      nlinarith [ha_mono n r hr, ha_rec n r hr]
    have hE := kappaProcess_expectation_ge_of_step (hΔ_eff_pos m).le hΔ_eff_le1 hhm
      (hstep (Δ_eff m) hrec_eff)
    obtain ⟨hh_large, ht2_exp, ht3_exp⟩ := rmdef_case2_bounds hm1 hc₁_pos hc₁_le
      (hΔ_eff_pos m) (hΔ_eff_lt1 m) hc_exp_pos (min_le_right _ _) hh_lb
      (le_max_left _ _) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hM₀_ge1 hsmall hsq_ge hL_div
    set B := ω * sqrt m / 2
    let P1 : (Fin (h m) → Bool) → Prop := fun b ↦ ∃ k ≤ h m, B ≤ (walkPos k b : ℝ)
    let P2 : (Fin (h m) → Bool) → Prop := fun b ↦ -(h m : ℝ) * Δ_eff m / 2 < (walkPos (h m) b : ℝ)
    let F : (Fin (h m) → Bool) → ℝ := fun b ↦
      walkWeight B (Δ_eff m) b * kappaProcess a Hδ ε ω m (h m) b
    have hκ_le1 : ∀ b : Fin (h m) → Bool, kappaProcess a Hδ ε ω m (h m) b ≤ 1 := fun b ↦
      (div_le_one (by positivity)).mpr
        ((ha_bdd _ _).2.trans (by exact_mod_cast binomSumLE_le_two_pow _ _))
    have hwnn : ∀ b : Fin (h m) → Bool, 0 ≤ walkWeight B (Δ_eff m) b :=
      walkWeight_nonneg B (hΔ_eff_pos m).le hΔ_eff_le1
    have hbnn : ∀ b : Fin (h m) → Bool, 0 ≤ biasedWeight (Δ_eff m) b :=
      biasedWeight_nonneg (hΔ_eff_pos m).le hΔ_eff_le1
    have hT1 : ∑ b ∈ univ.filter P1, F b ≤ exp (-c_exp * L_eff m * sqrt m) := by
      calc _ ≤ ∑ b ∈ univ.filter P1, walkWeight B (Δ_eff m) b :=
            sum_le_sum fun b _ ↦ mul_le_of_le_one_right (hwnn b) (hκ_le1 b)
        _ = ∑ b ∈ univ.filter P1, biasedWeight (Δ_eff m) b :=
            walkWeight_hitCeiling_eq_biasedWeight B (Δ_eff m) (h m)
        _ ≤ (1 - Δ_eff m) ^ B := biasedWeight_hitCeiling_le
            (div_pos (mul_pos hω0 (sqrt_pos.mpr hm_pos)) (by norm_num))
            (hΔ_eff_pos m) (hΔ_eff_lt1 m) (h m)
        _ ≤ exp (-c_exp * L_eff m * sqrt m) := by
            rw [rpow_def_of_pos (by linarith [hΔ_eff_lt1 m])]; refine exp_le_exp.mpr ?_
            have h1 : c_exp ≤ ω / 2 := min_le_left _ _
            have h2 : c_exp * (L_eff m * sqrt m) ≤ (ω / 2) * (L_eff m * sqrt m) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (hL_eff_pos m).le (sqrt_nonneg m))
            dsimp [B, L_eff] at h2 ⊢; linarith
    have hT2 : ∑ b ∈ (univ.filter (fun b ↦ ¬ P1 b)).filter P2, F b ≤
        exp (-c_exp * L_eff m * sqrt m) := by
      have hle1 : ∑ b ∈ (univ.filter (fun b ↦ ¬ P1 b)).filter P2, F b ≤
          ∑ b ∈ univ.filter P2, biasedWeight (Δ_eff m) b :=
        (sum_le_sum fun b hb ↦ by
          have hnot : ¬ P1 b := (mem_filter.mp (mem_filter.mp hb).1).2
          dsimp only [P1] at hnot; push Not at hnot
          dsimp only [F]; rw [walkWeight_eq_biasedWeight_of_stayBelow hnot]
          exact mul_le_of_le_one_right (hbnn b) (hκ_le1 b)
        ).trans (sum_le_sum_of_subset_of_nonneg
          (fun b hb ↦ mem_filter.mpr ⟨mem_univ b, (mem_filter.mp hb).2⟩) fun b _ _ ↦ hbnn b)
      exact hle1.trans ((biasedWeight_drift_tail_le (hΔ_eff_pos m).le hΔ_eff_le1 (h m)).trans
        (exp_le_exp.mpr (by linarith)))
    have hT3 : ∑ b ∈ (univ.filter (fun b ↦ ¬ P1 b)).filter (fun b ↦ ¬ P2 b), F b ≤
        exp (-c_exp * L_eff m * sqrt m) := by
      calc _ ≤ ∑ b ∈ (univ.filter (fun b ↦ ¬ P1 b)).filter (fun b ↦ ¬ P2 b),
              walkWeight B (Δ_eff m) b * exp (-c_exp * L_eff m * sqrt m) :=
            sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left
              ((rmdef_third_term_pointwise hm1 hh_half (hΔ_eff_pos m).le ha_bdd hh_large
                (not_lt.mp (mem_filter.mp hb).2)).trans (exp_le_exp.mpr (by
                  rw [neg_div]; linarith))) (hwnn b)
        _ ≤ (∑ b : Fin (h m) → Bool, walkWeight B (Δ_eff m) b) *
              exp (-c_exp * L_eff m * sqrt m) := by
            rw [← sum_mul]; exact mul_le_mul_of_nonneg_right
              (sum_le_univ_sum_of_nonneg hwnn) (exp_pos _).le
        _ = exp (-c_exp * L_eff m * sqrt m) := by rw [sum_walkWeight, one_mul]
    have h3 : a m ⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ / (2 : ℝ) ^ m ≤
        3 * exp (-c_exp * L_eff m * sqrt m) := by
      change _ ≤ ∑ b : Fin (h m) → Bool, F b at hE
      rw [← sum_filter_add_sum_filter_not univ P1 F,
        ← sum_filter_add_sum_filter_not (univ.filter fun b ↦ ¬ P1 b) P2 F] at hE
      linarith
    have h3_le : (3 : ℝ) ≤ exp ((c_exp / 2) * L_eff m * sqrt m) := by
      have hM2 : 2 * log 3 / c_exp ≤ M₀ := (le_max_left _ _).trans (le_max_right _ _)
      have hlog3 : log 3 ≤ (c_exp / 2) * M₀ := by
        have := (div_le_iff₀ hc_exp_pos).mp hM2; linarith
      calc (3 : ℝ) = exp (log 3) := (exp_log (by norm_num)).symm
        _ ≤ exp ((c_exp / 2) * M₀) := exp_le_exp.mpr hlog3
        _ ≤ exp ((c_exp / 2) * L_eff m * sqrt m) := exp_le_exp.mpr (by nlinarith)
    calc a m ⌊(m : ℝ) / 2 + (C - ω) * sqrt m⌋ / (2 : ℝ) ^ m
        ≤ 3 * exp (-c_exp * L_eff m * sqrt m) := h3
      _ ≤ exp ((c_exp / 2) * L_eff m * sqrt m) * exp (-c_exp * L_eff m * sqrt m) :=
          mul_le_mul_of_nonneg_right h3_le (exp_pos _).le
      _ = exp (-(c_exp / 2) * L_eff m * sqrt m) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (-c' * L_eff m * sqrt m) := exp_le_exp.mpr <| by
          have := mul_le_mul_of_nonneg_right (min_le_left (c_exp / 2) ((-log q) / M₀))
            (mul_nonneg (hL_eff_pos m).le (sqrt_nonneg m)); linarith

private lemma symmetricWalk_second_moment (t : ℕ) :
    ∑ b : Fin t → Bool, biasedWeight 0 b * (walkPos t b : ℝ) ^ 2 = (t : ℝ) := by
  induction t with
  | zero => simp [walkPos_zero]
  | succ t ih =>
    rw [sum_fin_succ_bool]
    have hstep : ∀ b₀ : Fin t → Bool,
        biasedWeight 0 (snocB b₀ true) * (walkPos (t + 1) (snocB b₀ true) : ℝ) ^ 2 +
        biasedWeight 0 (snocB b₀ false) * (walkPos (t + 1) (snocB b₀ false) : ℝ) ^ 2 =
        biasedWeight 0 b₀ * (walkPos t b₀ : ℝ) ^ 2 + biasedWeight 0 b₀ := fun b₀ ↦ by
      rw [biasedWeight_snoc, biasedWeight_snoc, walkPos_snoc_succ, walkPos_snoc_succ]
      simp only [↓reduceIte, Bool.false_eq_true, Int.cast_add, Int.cast_one, Int.cast_neg]; ring
    simp_rw [hstep, sum_add_distrib, ih, sum_biasedWeight, Nat.cast_add, Nat.cast_one]

/-- Maximal tail bound for the symmetric `±1` random walk via Doob's inequality:
`P(max_{i ≤ t} S_i ≥ 2 √m) ≤ 1 / 2` for `t ≤ m` and `m ≥ 1`. -/
theorem remark_symmetric_walk_doob_bound {m t : ℕ} (hm : 1 ≤ m) (ht : t ≤ m) :
    (biasedPMF 0 le_rfl zero_le_one t).toMeasure.real
        {b : Fin t → Bool | ∃ i ≤ t, 2 * sqrt m ≤ (walkPos i b : ℝ)} ≤ 1 / 2 := by
  classical
  let P : Measure (Fin t → Bool) := (biasedPMF 0 le_rfl zero_le_one t).toMeasure
  have hP_sing : ∀ b : Fin t → Bool, P.real {b} = biasedWeight 0 b := fun b ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
      biasedPMF_apply_toReal]
  let S : ℕ → (Fin t → Bool) → ℝ := fun k b ↦ (walkPos (min k t) b : ℝ)
  let trunc : ℕ → (Fin t → Bool) → (Fin t → Bool) := fun k b j ↦ if (j : ℕ) < k then b j else false
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin t → Bool)) :=
    ⟨fun k ↦ MeasurableSpace.comap (trunc k) inferInstance, fun i j hij ↦ by
      dsimp only; rw [show trunc i = trunc i ∘ trunc j by
        ext b k; dsimp [trunc]; by_cases hki : (k : ℕ) < i
        · simp [hki, hki.trans_le hij]
        · simp [hki],
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.of_discrete (f := trunc i)).comap_le,
      fun _ ↦ (Measurable.of_discrete).comap_le⟩
  have hS_sub : Submartingale S 𝒢 P := by
    have hS_adap : StronglyAdapted 𝒢 S := fun k ↦ by
      rw [show S k = (fun f : Fin t → Bool ↦ (walkPos (min k t) f : ℝ)) ∘ trunc k by
        ext b; simp only [Function.comp_apply, S, walkPos, trunc]; congr 1
        exact sum_congr rfl fun j hj ↦ by
          simp only [lt_of_lt_of_le (mem_filter.mp hj).2 (min_le_left _ _), ↓reduceIte]]
      exact (Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    refine submartingale_of_setIntegral_le_succ hS_adap (fun _ ↦ Integrable.of_finite)
      fun i s hs ↦ ?_
    rcases le_or_gt t i with hti | hit
    · rw [show S (i + 1) = S i by
        ext b; simp [S, min_eq_right hti, min_eq_right (hti.trans (Nat.le_succ i))]]
    · let flip : (Fin t → Bool) → (Fin t → Bool) :=
        fun b ↦ Function.update b ⟨i, hit⟩ (!(b ⟨i, hit⟩))
      have hflip_inv : Function.Involutive flip := fun b ↦ by
        ext j; dsimp [flip]; by_cases hji : j = ⟨i, hit⟩
        · subst hji; simp
        · simp [Function.update_of_ne hji]
      have hflip_mem : ∀ b, flip b ∈ s ↔ b ∈ s := by
        obtain ⟨u, _, rfl⟩ := hs; intro b; exact iff_of_eq (congrArg (· ∈ u) (by
          ext j; dsimp [trunc]; split_ifs with hj
          · exact Function.update_of_ne (fun h ↦ by subst h; exact Nat.lt_irrefl i hj) _ b
          · rfl))
      have hflip_wt : ∀ b, biasedWeight 0 (flip b) = biasedWeight 0 b := fun b ↦
        prod_congr rfl fun j _ ↦ by cases b j <;> cases flip b j <;> norm_num
      have hdiff_sum : ∫ b in s, (S (i + 1) b - S i b) ∂P = 0 := by
        rw [← integral_indicator (𝒢.le i s hs), integral_fintype Integrable.of_finite,
          show (∑ b : Fin t → Bool, P.real {b} • s.indicator (fun b ↦ S (i + 1) b - S i b) b) =
            ∑ b : Fin t → Bool, if b ∈ s then biasedWeight 0 b * (S (i + 1) b - S i b) else 0 from
            sum_congr rfl fun b _ ↦ by
              rw [smul_eq_mul, hP_sing b]; by_cases hb : b ∈ s <;> simp [hb]]
        have hneg : ∑ b : Fin t → Bool,
              (if b ∈ s then biasedWeight 0 b * (S (i + 1) b - S i b) else 0) =
            -(∑ b : Fin t → Bool,
              (if b ∈ s then biasedWeight 0 b * (S (i + 1) b - S i b) else 0)) := by
          conv_lhs => rw [← Equiv.sum_comp hflip_inv.toPerm]
          rw [← sum_neg_distrib]; refine sum_congr rfl fun b _ ↦ ?_
          change (if flip b ∈ s then biasedWeight 0 (flip b) * (S (i + 1) (flip b) - S i (flip b))
            else 0) = _
          have hstep : ∀ f : Fin t → Bool, S (i + 1) f - S i f = if f ⟨i, hit⟩ then 1 else -1 :=
            fun f ↦ by
              simp only [S, min_eq_left (Nat.succ_le_of_lt hit), min_eq_left hit.le,
                walkPos_succ hit]; push_cast; split_ifs <;> ring
          rw [hflip_mem b, hflip_wt b, hstep (flip b), hstep b,
            show flip b ⟨i, hit⟩ = !(b ⟨i, hit⟩) from Function.update_self ⟨i, hit⟩ _ b]
          by_cases hb : b ∈ s <;> [simp only [hb, ↓reduceIte]; simp [hb]]
          cases b ⟨i, hit⟩ <;> norm_num
        linarith
      linarith [integral_sub ((Integrable.of_finite (f := S (i + 1)) (μ := P)).integrableOn
        (s := s)) ((Integrable.of_finite (f := S i) (μ := P)).integrableOn (s := s))]
  have hC_pos : 0 < 2 * sqrt m := mul_pos (by norm_num) (sqrt_pos.mpr (Nat.cast_pos.mpr hm))
  have hnn : ∀ b : Fin t → Bool, 0 ≤ biasedWeight 0 b := biasedWeight_nonneg le_rfl zero_le_one
  have hEmax_le : ∫ b, max (S t b) 0 ∂P ≤ sqrt t := by
    rw [integral_fintype Integrable.of_finite,
      show ∑ b : Fin t → Bool, P.real {b} • max (S t b) 0 =
        ∑ b : Fin t → Bool, biasedWeight 0 b * max (walkPos t b : ℝ) 0 from
        sum_congr rfl fun b _ ↦ by rw [smul_eq_mul, hP_sing b]; simp [S]]
    refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rw [sq_sqrt (Nat.cast_nonneg t), ← symmetricWalk_second_moment t]
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin t → Bool))
      (fun b ↦ sqrt (biasedWeight 0 b))
      (fun b ↦ sqrt (biasedWeight 0 b) * max (walkPos t b : ℝ) 0)
    rw [show ∑ b : Fin t → Bool, sqrt (biasedWeight 0 b) *
          (sqrt (biasedWeight 0 b) * max (walkPos t b : ℝ) 0) =
          ∑ b : Fin t → Bool, biasedWeight 0 b * max (walkPos t b : ℝ) 0 from
          sum_congr rfl fun b _ ↦ by rw [← mul_assoc, mul_self_sqrt (hnn b)],
      show ∑ b : Fin t → Bool, sqrt (biasedWeight 0 b) ^ 2 = 1 by
        simp_rw [sq_sqrt (hnn _)]; exact sum_biasedWeight 0 t, one_mul] at hcs
    exact hcs.trans <| sum_le_sum fun b _ ↦ by
      rw [mul_pow, sq_sqrt (hnn b)]; refine mul_le_mul_of_nonneg_left ?_ (hnn b)
      rcases le_or_gt (walkPos t b : ℝ) 0 with hle | hgt
      · rw [max_eq_right hle, zero_pow (by norm_num)]; positivity
      · rw [max_eq_left hgt.le]
  rw [show {b : Fin t → Bool | ∃ i ≤ t, 2 * sqrt m ≤ (walkPos i b : ℝ)} =
      {b : Fin t → Bool | 2 * sqrt m ≤ (range (t + 1)).sup' nonempty_range_add_one fun k ↦ S k b} by
    ext b; simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range, Nat.lt_succ_iff, S]
    exact ⟨fun ⟨i, hi, hle⟩ ↦ ⟨i, hi, by simpa [min_eq_left hi] using hle⟩,
      fun ⟨i, hi, hle⟩ ↦ ⟨i, hi, by simpa [min_eq_left hi] using hle⟩⟩]
  have hsqm_ne : sqrt m ≠ 0 := (sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
  calc P.real _ ≤ (∫ b, max (S t b) 0 ∂P) / (2 * sqrt m) := doob_maximal_ineq hS_sub t hC_pos
    _ ≤ sqrt t / (2 * sqrt m) := div_le_div_of_nonneg_right hEmax_le hC_pos.le
    _ ≤ sqrt m / (2 * sqrt m) :=
        div_le_div_of_nonneg_right (sqrt_le_sqrt (Nat.cast_le.mpr ht)) hC_pos.le
    _ = 1 / 2 := by field_simp

/-- Lower bound on the ceiling-exceedance probability of the biased Markov walk: for
`k₀ = ⌈(ω / 2 + 2) √m⌉₊` and `k₀ ≤ h ≤ k₀ + m`,
`P(ζ_h ≥ ω √m / 2) ≥ (1 / 2) * ((1 - Δ) / 2) ^ k₀`. -/
theorem remark_walk_lower_bound {ω Δ : ℝ} {m h : ℕ}
    (hm : 1 ≤ m) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hk₀_le : Nat.ceil ((ω / 2 + 2) * sqrt m) ≤ h)
    (ht_le : h - Nat.ceil ((ω / 2 + 2) * sqrt m) ≤ m) :
    (1 / 2 : ℝ) * ((1 - Δ) / 2) ^ Nat.ceil ((ω / 2 + 2) * sqrt m) ≤
      (walkPMF (ω * sqrt m / 2) Δ hΔ0 hΔ1 h).toMeasure.real
        {b : Fin h → Bool | ω * sqrt m / 2 ≤ (walkPos h b : ℝ)} := by
  classical
  set k₀ := Nat.ceil ((ω / 2 + 2) * sqrt m); set t := h - k₀; set B := ω * sqrt m / 2
  have hkt : k₀ + t = h := Nat.add_sub_of_le hk₀_le
  let app : (Fin t → Bool) → (Fin h → Bool) := fun b₂ j ↦
    if hj : (j : ℕ) < k₀ then true else b₂ ⟨(j : ℕ) - k₀, by omega⟩
  have happ_inj : Function.Injective app := fun b₂ b₂' heq ↦ by
    ext j; have := congrFun heq ⟨k₀ + (j : ℕ), by omega⟩
    dsimp [app] at this; simpa [show ¬ (k₀ + (j : ℕ) < k₀) by omega] using this
  have happ_le : ∀ (b₂ : Fin t → Bool) (i : ℕ), i ≤ k₀ → walkPos i (app b₂) = (i : ℤ) := by
    intro b₂ i hi; induction i with
    | zero => simp
    | succ i ih =>
      rw [walkPos_succ (by omega), ih (Nat.le_of_succ_le hi),
        show app b₂ ⟨i, by omega⟩ = true by dsimp [app]; simp [show i < k₀ by omega]]
      simp only [↓reduceIte]; push_cast; ring
  have happ_ge : ∀ (b₂ : Fin t → Bool) (i : ℕ), i ≤ t →
      walkPos (k₀ + i) (app b₂) = (k₀ : ℤ) + walkPos i b₂ := by
    intro b₂ i hi; induction i with
    | zero => simp [happ_le b₂ k₀ le_rfl]
    | succ i ih =>
      rw [show k₀ + (i + 1) = (k₀ + i) + 1 by omega, walkPos_succ (by omega),
        walkPos_succ (Nat.lt_of_succ_le hi), ih (Nat.le_of_succ_le hi),
        show app b₂ ⟨k₀ + i, by omega⟩ = b₂ ⟨i, Nat.lt_of_succ_le hi⟩ by
          dsimp [app]; simp [show ¬ (k₀ + i < k₀) by omega]]; ring
  let G : Finset (Fin t → Bool) := univ.filter fun b₂ ↦ ∀ i ≤ t, -(2 * sqrt m) < (walkPos i b₂ : ℝ)
  have hG_prob : (1 / 2 : ℝ) ≤ ∑ b₂ ∈ G, biasedWeight 0 b₂ := by
    let neg : (Fin t → Bool) → (Fin t → Bool) := fun b₂ j ↦ !(b₂ j)
    have hneg_inv : Function.Involutive neg := fun b₂ ↦ by ext j; simp [neg]
    have hneg_pos : ∀ (b₂ : Fin t → Bool) (i : ℕ), walkPos i (neg b₂) = -walkPos i b₂ := by
      intro b₂ i; simp only [walkPos, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by
        dsimp [neg]; rcases Bool.eq_false_or_eq_true (b₂ j) with h | h <;> simp [h]
    have hneg_wt : ∀ b₂, biasedWeight 0 (neg b₂) = biasedWeight 0 b₂ := fun b₂ ↦
      prod_congr rfl fun j _ ↦ by
        dsimp [neg]; rcases Bool.eq_false_or_eq_true (b₂ j) with h | h <;> simp [h]
    have hcompl_eq : ∑ b₂ : Fin t → Bool with ¬ (∀ i ≤ t, -(2 * sqrt m) < (walkPos i b₂ : ℝ)),
          biasedWeight 0 b₂ =
        ∑ b₂ : Fin t → Bool with ∃ i ≤ t, 2 * sqrt m ≤ (walkPos i b₂ : ℝ), biasedWeight 0 b₂ := by
      refine sum_nbij neg (fun b₂ hb₂ ↦ ?_) hneg_inv.injective.injOn (fun b₂ hb₂ ↦ ?_)
        fun b₂ _ ↦ (hneg_wt b₂).symm
      · simp only [mem_filter, mem_univ, true_and, not_forall, not_lt] at hb₂ ⊢
        obtain ⟨i, hi, hle⟩ := hb₂; exact ⟨i, hi, by rw [hneg_pos, Int.cast_neg]; linarith⟩
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hb₂; obtain ⟨i, hi, hle⟩ := hb₂
        exact ⟨neg b₂, by
          simp only [mem_coe, mem_filter, mem_univ, true_and, not_forall, not_lt]
          exact ⟨i, hi, by rw [hneg_pos, Int.cast_neg]; linarith⟩, hneg_inv b₂⟩
    have hdoob := remark_symmetric_walk_doob_bound hm ht_le
    rw [pmf_toMeasure_real_filter] at hdoob; simp_rw [biasedPMF_apply_toReal] at hdoob
    have hsum1 := sum_filter_add_sum_filter_not univ
      (fun b₂ : Fin t → Bool ↦ ∀ i ≤ t, -(2 * sqrt m) < (walkPos i b₂ : ℝ)) (biasedWeight 0)
    rw [sum_biasedWeight, hcompl_eq] at hsum1; dsimp [G]; linarith
  have hk₀_ge : (ω / 2 + 2) * sqrt m ≤ (k₀ : ℝ) := Nat.le_ceil _
  have hwt_lb : ∀ b₂ ∈ G, ((1 - Δ) / 2) ^ k₀ * biasedWeight 0 b₂ ≤ walkWeight B Δ (app b₂) := by
    intro b₂ hb₂; have hG_mem := (mem_filter.mp hb₂).2
    rw [walkWeight, biasedWeight,
      ← prod_filter_mul_prod_filter_not univ (fun j : Fin h ↦ (j : ℕ) < k₀)]
    let S1 := univ.filter fun j : Fin h ↦ (j : ℕ) < k₀
    let S2 := univ.filter fun j : Fin h ↦ ¬ (j : ℕ) < k₀
    have hprod1 : ((1 - Δ) / 2) ^ k₀ ≤ ∏ j ∈ S1, stepProb B Δ (walkPos j (app b₂)) (app b₂ j) := by
      rw [← Fintype.card_fin k₀, ← card_univ, ← prod_const,
        show ∏ _ : Fin k₀, (1 - Δ) / 2 = ∏ _ ∈ S1, (1 - Δ) / 2 from prod_nbij
          (fun i : Fin k₀ ↦ ⟨i.1, by omega⟩) (fun i _ ↦ by simp [S1, i.isLt])
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ by
            simp only [mem_coe, S1, mem_filter, mem_univ, true_and] at hj
            exact ⟨⟨j.1, hj⟩, mem_coe.mpr (mem_univ _), rfl⟩) fun _ _ ↦ rfl]
      refine prod_le_prod₀ (fun _ _ ↦ by linarith) fun j hj ↦ ?_
      rw [show app b₂ j = true by dsimp [app]; simp [(mem_filter.mp hj).2], stepProb]
      split_ifs <;> linarith
    have hprod2 : ∏ j : Fin t, (if b₂ j then (1 - (0 : ℝ)) / 2 else (1 + (0 : ℝ)) / 2) =
        ∏ j ∈ S2, stepProb B Δ (walkPos j (app b₂)) (app b₂ j) := by
      refine prod_nbij (fun i : Fin t ↦ ⟨k₀ + (i : ℕ), by omega⟩) (fun _ _ ↦ by simp [S2])
        (fun _ _ _ _ heq ↦ by ext; have := congrArg Fin.val heq; dsimp at this; omega)
        (fun j hj ↦ by
          simp only [mem_coe, S2, mem_filter, mem_univ, true_and, not_lt] at hj
          exact ⟨⟨(j : ℕ) - k₀, by omega⟩, mem_coe.mpr (mem_univ _), by ext; dsimp; omega⟩)
        fun i _ ↦ ?_
      have hgeB : B ≤ (walkPos (k₀ + (i : ℕ)) (app b₂) : ℝ) := by
        rw [happ_ge b₂ i i.isLt.le]; push_cast; dsimp [B]; linarith [hG_mem i i.isLt.le]
      change _ = stepProb B Δ (walkPos (k₀ + (i : ℕ)) (app b₂)) (app b₂ ⟨k₀ + (i : ℕ), by omega⟩)
      rw [stepProb, show app b₂ ⟨k₀ + (i : ℕ), by omega⟩ = b₂ i by
        dsimp [app]; simp [show ¬ (k₀ + (i : ℕ) < k₀) by omega]]
      simp only [hgeB, ↓reduceIte]; cases b₂ i <;> norm_num
    rw [hprod2]
    exact mul_le_mul_of_nonneg_right hprod1 (prod_nonneg fun _ _ ↦ stepProb_nonneg B hΔ0 hΔ1 _ _)
  rw [pmf_toMeasure_real_filter]; simp_rw [walkPMF_apply_toReal]
  have himg_sub : G.image app ⊆ univ.filter fun b : Fin h → Bool ↦ B ≤ (walkPos h b : ℝ) := by
    intro b hb; obtain ⟨b₂, hb₂, rfl⟩ := mem_image.mp hb; simp only [mem_filter, mem_univ, true_and]
    rw [show walkPos h (app b₂) = (k₀ : ℤ) + walkPos t b₂ by
      simpa only [hkt] using happ_ge b₂ t le_rfl]
    push_cast; dsimp [B]; linarith [(mem_filter.mp hb₂).2 t le_rfl]
  calc _ ≤ (∑ b₂ ∈ G, biasedWeight 0 b₂) * ((1 - Δ) / 2) ^ k₀ :=
        mul_le_mul_of_nonneg_right hG_prob (by positivity)
    _ = ∑ b₂ ∈ G, ((1 - Δ) / 2) ^ k₀ * biasedWeight 0 b₂ := by
        rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ ∑ b₂ ∈ G, walkWeight B Δ (app b₂) := sum_le_sum hwt_lb
    _ = ∑ b ∈ G.image app, walkWeight B Δ b := (sum_image fun _ _ _ _ h ↦ happ_inj h).symm
    _ ≤ ∑ b : Fin h → Bool with B ≤ (walkPos h b : ℝ), walkWeight B Δ b :=
        sum_le_sum_of_subset_of_nonneg himg_sub fun b _ _ ↦ walkWeight_nonneg B hΔ0 hΔ1 b

/-- Specialization of `rmdef_bound` to constant bias `Δ m = ε / 140`: there exists `c > 0` such
that eventually `a m ⌊m / 2 + (cStar Hδ ε - ω) √m⌋ ≤ 2 ^ m * 2 ^ (-c * √m)`. -/
theorem rmdef_const_bias_corollary {a : ℕ → ℤ → ℝ} {Hδ ε ω : ℝ}
    (hH0 : 0 < Hδ) (hε0 : 0 < ε) (hε1 : ε < 1 - Hδ) (hω0 : 0 < ω)
    (ha_bdd : ∀ m (r : ℤ), 0 ≤ a m r ∧ a m r ≤ binomSumLE m r)
    (ha_mono : ∀ m (r : ℤ), r ≤ (rStar Hδ m ε : ℤ) → a m (r - 1) ≤ a m r)
    (ha_weak : ∀ m (r : ℤ), a (m + 1) r ≤ a m r + a m (r - 1))
    (ha_rec : ∀ m (r : ℤ), r ≤ (rStar Hδ m ε : ℤ) →
      a (m + 1) r ≤ (1 - ε / 140) * a m r + (1 + ε / 140) * a m (r - 1)) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop,
      a m ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-c * sqrt m) := by
  have hL_pos : 0 < -log (1 - ε / 140) := by
    linarith [log_neg (by linarith : 0 < 1 - ε / 140) (by linarith : 1 - ε / 140 < 1)]
  obtain ⟨c', hc', hev⟩ := rmdef_bound (Δ := fun _ ↦ ε / 140)
    hH0 hε1 hω0 ha_bdd ha_mono ha_weak (fun _ ↦ by linarith) (fun _ ↦ by linarith)
    (tendsto_const_div_sqrt (-log (1 - ε / 140)))
    ⟨1, zero_lt_one, Eventually.of_forall fun _ _ _ _ ↦ by rw [one_mul]⟩ ha_rec
  refine ⟨c' * (-log (1 - ε / 140)), mul_pos hc' hL_pos, ?_⟩
  filter_upwards [hev] with m hm; exact hm.trans_eq (by congr 2; ring)

/-- Abstract sub-exponential entropy decay below capacity: for any bounded sequence
`a : ℕ → ℤ → ℝ` with top value `2 ^ m * Hδ` (`0 ≤ Hδ < 1`), monotone layer averages, weak
subadditivity, and the `1 / 140`-polarization inequality, any degree sequence `r m ≤ m` with
`limsup (binomFracLE m (r m)) < 1 - Hδ` satisfies `a m (r m) ≤ 2 ^ m * 2 ^ (-2 * c * √m)`
eventually for some `c > 0`. -/
theorem polarizing_seq_entropy_bound {a : ℕ → ℤ → ℝ} {Hδ : ℝ} {r : ℕ → ℕ}
    (hH0 : 0 ≤ Hδ) (hH1 : Hδ < 1) (ha_bdd : ∀ m (k : ℤ), 0 ≤ a m k ∧ a m k ≤ binomSumLE m k)
    (ha_top : ∀ m, a m m = (2 : ℝ) ^ m * Hδ)
    (ha_layer_mono : ∀ m (k : ℕ), k < m →
      layerAvg a (m + 1) k ≤ layerAvg a m k ∧ layerAvg a m k ≤ layerAvg a m (k + 1))
    (ha_pol : ∀ m (k : ℕ), k ≤ m →
      a (m + 1) k ≤ a m k + a m ((k : ℤ) - 1) -
        (1 / 140 : ℝ) * min (a m k - a m ((k : ℤ) - 1))
          ((Nat.choose m k : ℝ) - (a m k - a m ((k : ℤ) - 1))))
    (ha_weak : ∀ m (k : ℤ), a (m + 1) k ≤ a m k + a m (k - 1)) (hr_le : ∀ m, r m ≤ m)
    (hlim : Filter.limsup (fun m : ℕ ↦ binomFracLE m (r m)) atTop < 1 - Hδ) :
    ∃ c > 0, ∀ᶠ m : ℕ in atTop, a m (r m) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-2 * c * sqrt m) := by
  have hlm : ∀ m {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ m → layerAvg a m k₁ ≤ layerAvg a m k₂ := by
    intro m k₁ k₂ h12 h2m; induction k₂, h12 using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (Nat.le_of_succ_le h2m)).trans (ha_layer_mono m j (by omega)).2
  have ha_neg : ∀ n (k : ℤ), k < 0 → a n k = 0 := fun n k hk ↦ by
    have hb := ha_bdd n k; rw [binomSumLE_of_neg n hk, Nat.cast_zero] at hb; linarith
  have hinc : ∀ m (k : ℕ), k ≤ m → a m ((k : ℤ) - 1) ≤ a m (k : ℤ) := fun m k hkm ↦ by
    have h0 : 0 ≤ layerAvg a m 0 := by
      simpa [layerAvg_def, ha_neg m (-1) (by norm_num)] using (ha_bdd m 0).1
    have hnn := h0.trans (hlm m (Nat.zero_le k) hkm); rw [layerAvg_def] at hnn
    have hch : (0 : ℝ) < Nat.choose m k := by exact_mod_cast Nat.choose_pos hkm
    linarith [(div_nonneg_iff.mp hnn).resolve_right (fun h ↦ by linarith [h.2])]
  have hmono_nat : ∀ m {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ m → a m (k₁ : ℤ) ≤ a m (k₂ : ℤ) := by
    intro m k₁ k₂ h12 h2m; induction k₂, h12 using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      have hs := hinc m (j + 1) h2m; push_cast at hs
      exact (ih (Nat.le_of_succ_le h2m)).trans (by simpa using hs)
  rcases hH0.eq_or_lt with rfl | hH0_pos
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun m ↦ ?_⟩
    have hle := hmono_nat m (hr_le m) le_rfl; rw [ha_top m, mul_zero] at hle
    exact hle.trans (by positivity)
  obtain ⟨ε, hε0, hε1, ω, hω0, _, hev_r⟩ :=
    exists_eps_omega_eventually_le_floor_of_limsup_lt hH0_pos hH1 hlim
  have hmono_int : ∀ m (k : ℤ), k ≤ (rStar Hδ m ε : ℤ) → a m (k - 1) ≤ a m k := fun m k hk ↦ by
    rcases lt_or_ge k 0 with h | h
    · rw [ha_neg m (k - 1) (by omega)]; exact (ha_bdd m k).1
    · lift k to ℕ using h
      exact hinc m k ((Int.ofNat_le.mp hk).trans (rStar_spec m hH0_pos hε1).1)
  have ha_rec : ∀ m (k : ℤ), k ≤ (rStar Hδ m ε : ℤ) →
      a (m + 1) k ≤ (1 - ε / 140) * a m k + (1 + ε / 140) * a m (k - 1) := fun m k hk ↦ by
    rcases lt_or_ge k 0 with h | h
    · rw [ha_neg (m + 1) k h, ha_neg m k h, ha_neg m (k - 1) (by omega)]; ring_nf; exact le_rfl
    · lift k to ℕ using h
      have hr_thr := (corollary_rStar hH0_pos hε1).1 a m (ha_bdd m) (ha_top m)
      have hthr := rThreshold_spec m (ha_bdd m) (ha_top m) hε1 hH0_pos
      have hkm : k ≤ m := ((Int.ofNat_le.mp hk).trans hr_thr).trans hthr.1
      have havg_lt : layerAvg a m k < 1 - ε :=
        (hlm m ((Int.ofNat_le.mp hk).trans hr_thr) hthr.1).trans_lt hthr.2
      have hch_pos : (0 : ℝ) < Nat.choose m k := by exact_mod_cast Nat.choose_pos hkm
      set f := a m (k : ℤ) - a m ((k : ℤ) - 1)
      have hf_nn : 0 ≤ f := sub_nonneg.mpr (hinc m k hkm)
      rw [layerAvg_def, div_lt_iff₀ hch_pos] at havg_lt
      change f < (1 - ε) * (Nat.choose m k : ℝ) at havg_lt
      have hmin_ge : ε * f ≤ min f ((Nat.choose m k : ℝ) - f) :=
        le_min (by nlinarith) (by
          have h1 : (1 + ε) * f ≤ (1 + ε) * ((1 - ε) * (Nat.choose m k : ℝ)) := by nlinarith
          nlinarith [mul_nonneg (sq_nonneg ε) hch_pos.le])
      linarith [ha_pol m k hkm]
  obtain ⟨c', hc', hev_decay⟩ := rmdef_const_bias_corollary hH0_pos hε0 hε1 hω0
    ha_bdd hmono_int ha_weak ha_rec
  have hev_fl : ∀ᶠ m : ℕ in atTop, ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ ≤ (m : ℤ) := by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2 * |cStar Hδ ε - ω|))] with m _ hsq
    dsimp only [Function.comp_apply] at hsq
    refine Int.floor_le_iff.mpr (by
      push_cast; have := mul_self_sqrt (Nat.cast_nonneg m)
      nlinarith [le_abs_self (cStar Hδ ε - ω), sqrt_nonneg m])
  refine ⟨c' / 2, by positivity, ?_⟩
  filter_upwards [hev_r, hev_decay, hev_fl] with m hr_fl hdec hfl_m
  set rHat := ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋.toNat
  have hrHat_eq : (rHat : ℤ) = ⌊(m : ℝ) / 2 + (cStar Hδ ε - ω) * sqrt m⌋ :=
    Int.toNat_of_nonneg ((Int.natCast_nonneg (r m)).trans hr_fl)
  have hm_r := hmono_nat m (Int.ofNat_le.mp (hrHat_eq.symm ▸ hr_fl))
    (Int.ofNat_le.mp (hrHat_eq.symm ▸ hfl_m))
  rw [hrHat_eq] at hm_r; exact hm_r.trans (hdec.trans_eq (by congr 2; ring))

end MainDecayTheorems

end Papers.arxiv_2411_13493

end
