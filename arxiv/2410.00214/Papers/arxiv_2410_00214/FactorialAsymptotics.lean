module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_00214.CombEstimates

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorial Asymptotics and Partial Injection Pair Ratio

Asymptotic falling-factorial ratios and the partial-injection pair ratio lemma for
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214v2`):

1. Exponential-polynomial limits `tendsto_one_sub_mul_pow_of_isBigO_log` when `m(n) = O(\log n)`.
2. Falling-factorial asymptotics `tendsto_descFactorial_div_pow` and
   `tendsto_sub_descFactorial_div_descFactorial`.
3. Exact ratio `card_partialIsoPairSet_div_sq` (`card_partialIsoPairSet_div_sq_of_two_mul_le`),
   `(d, r)`-independent sandwich bounds `chiDR_mem_Icc_chiLower_chiUpper` via `chiLower` and
   `chiUpper`, and asymptotic limits `tendsto_chiLower_one`, `tendsto_chiUpper_one`, and
   `tendsto_chiDR_of_isBigO_log`.

## Main declarations

- `tendsto_one_sub_mul_pow_of_isBigO_log`
- `tendsto_descFactorial_div_pow`, `tendsto_sub_descFactorial_div_descFactorial`
- `chiFactor`, `chiDR`, `chiLower`, `chiUpper`
- `card_partialIsoPairSet_div_sq`, `card_partialIsoPairSet_div_sq_of_two_mul_le`
- `chiDR_mem_Icc_chiLower_chiUpper`, `tendsto_chiLower_one`, `tendsto_chiUpper_one`,
  `tendsto_chiDR_of_isBigO_log`, `not_exists_uniform_chi_fin6`

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{stitay}`: `tendsto_descFactorial_div_pow`.
- `isomphasetr_arxivV2.tex` `\label{CARD3lem,CARD3eq}`: `chiFactor`, `chiDR`, `chiLower`,
  `chiUpper`, `card_partialIsoPairSet_div_sq`, `chiDR_mem_Icc_chiLower_chiUpper`,
  `tendsto_chiLower_one`, `tendsto_chiUpper_one`, `tendsto_chiDR_of_isBigO_log`.

## Formalization Notes

In `arXiv:2410.00214v2` (`isomphasetr_arxivV2.tex`, Lemma `\ref{CARD3lem}`, lines 2260–2272),
the statement asserts the existence of a single `(d, r)`-independent sequence `\chi(n) \to 1`
satisfying `|\mathscr{H}_{d,r}| / |\mathscr{J}_{U,V,m}|^2 = \chi(n) \binom{m}{d} \binom{m}{r}
(m)_d (m)_r / n^{d+r}` for all `d, r`. As shown by the paper's own proof (`h_d h_r` in lines
2279–2286) and verified by the counterexample `not_exists_uniform_chi_fin6` (`U = V = Fin 6`,
`m = 2`, comparing `(d, r) = (0, 0)` and `(d, r) = (1, 0)`), the exact prefactor
`chiDR n m d r` depends on `(d, r)`. We formalize both the exact `(d, r)`-dependent identity
and limit (`card_partialIsoPairSet_div_sq`, `tendsto_chiDR_of_isBigO_log`) and uniform
`(d, r)`-independent lower and upper envelopes `chiLower` and `chiUpper` tending to `1`
(`chiDR_mem_Icc_chiLower_chiUpper`, `tendsto_chiLower_one`, `tendsto_chiUpper_one`).
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Asymptotics
open scoped Finset Nat Topology

/-! ### 1. Exponential-polynomial and falling-factorial asymptotics -/

section FallingFactorialAsymptotics

private lemma pow_le_prod_range {f : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    (h : ∀ i < k, c ≤ f i) :
    c ^ k ≤ ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    rw [pow_succ, Finset.prod_range_succ]
    exact mul_le_mul hk (h k (Nat.lt_succ_self k)) hc ((pow_nonneg hc k).trans hk)

private lemma prod_range_le_pow {f : ℕ → ℝ} {c : ℝ} {k : ℕ} (hc : 0 ≤ c) (hf : ∀ i < k, 0 ≤ f i)
    (h : ∀ i < k, f i ≤ c) :
    (∏ i ∈ Finset.range k, f i) ≤ c ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul hk (h k (Nat.lt_succ_self k)) (hf k (Nat.lt_succ_self k)) (pow_nonneg hc k)

private lemma tendsto_prod_range_one {F : ℕ → ℕ → ℝ} (x : ℕ)
    (h : ∀ k < x, Tendsto (fun n ↦ F n k) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∏ k ∈ Finset.range x, F n k) atTop (𝓝 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    simp only [Finset.prod_range_succ]
    simpa using (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)).mul (h x (Nat.lt_succ_self x))

private lemma tendsto_sq_div_natCast_of_isBigO_log {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (hm.trans_isLittleO hlog).tendsto_div_nhds_zero
  have hsq : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2) atTop (𝓝 0) := by
    simpa using ht.pow 2
  refine hsq.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

private lemma tendsto_div_natCast_of_isBigO_log {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sq_div_natCast_of_isBigO_log hm)
    (Eventually.of_forall fun _ ↦ by positivity)
    (Eventually.of_forall fun n ↦ ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rcases eq_or_ne (m n) 0 with h0 | hne
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ (m n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hne)
    nlinarith

private lemma tendsto_one_sub_mul_pow_aux {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - c * (m n : ℝ) / (n : ℝ)) ^ (m n)) atTop (𝓝 1) := by
  let u : ℕ → ℝ := fun n ↦ -c * (m n : ℝ) / (n : ℝ)
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (-c) * ((m n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_div_natCast_of_isBigO_log hm).const_mul (-c)
    exact h.congr fun n ↦ by dsimp [u]; ring
  have hmu0 : Tendsto (fun n : ℕ ↦ (m n : ℝ) * u n) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (-c) * ((m n : ℝ) ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_sq_div_natCast_of_isBigO_log hm).const_mul (-c)
    exact h.congr fun n ↦ by dsimp [u]; ring
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 + (m n : ℝ) * u n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hmu0
  have hupp_lim : Tendsto (fun n : ℕ ↦ Real.exp ((m n : ℝ) * u n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hmu0
  have hu_ge : ∀ᶠ n in atTop, -1 ≤ u n :=
    (hu0.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mono fun _ h ↦ h.le
  have heq : (fun n : ℕ ↦ (1 - c * (m n : ℝ) / (n : ℝ)) ^ (m n)) =
      fun n : ℕ ↦ (1 + u n) ^ (m n) := by
    ext n; dsimp [u]; ring_nf
  rw [heq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · exact hu_ge.mono fun n hn ↦ one_add_mul_le_pow (by linarith) (m n)
  · refine hu_ge.mono fun n hn ↦ ?_
    have hexp : 1 + u n ≤ Real.exp (u n) := by linarith [Real.add_one_le_exp (u n)]
    calc (1 + u n) ^ (m n) ≤ (Real.exp (u n)) ^ (m n) :=
          pow_le_pow_left₀ (by linarith) hexp (m n)
      _ = Real.exp ((m n : ℝ) * u n) := by rw [← Real.exp_nsmul, nsmul_eq_mul]

/-- If `m(n) = O(\log n)`, then `(1 - c m(n) / n) ^ {m(n)} → 1` and
`(1 - c m(n) / n) ^ {2 m(n)} → 1` as `n → ∞`. -/
theorem tendsto_one_sub_mul_pow_of_isBigO_log {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - c * (m n : ℝ) / (n : ℝ)) ^ (m n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ (1 - c * (m n : ℝ) / (n : ℝ)) ^ (2 * m n)) atTop (𝓝 1) := by
  have h1 := tendsto_one_sub_mul_pow_aux hm c
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun n : ℕ ↦ ((1 - c * (m n : ℝ) / (n : ℝ)) ^ (m n)) ^ 2) atTop (𝓝 1) := by
    simpa using h1.pow 2
  exact h2.congr fun n ↦ (pow_mul' _ 2 (m n)).symm

/-- Falling-factorial asymptotic `(n)_{m(n)} / n^{m(n)} → 1` when `m(n) = O(\log n)`. -/
theorem tendsto_descFactorial_div_pow {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial (m n) : ℝ) / (n : ℝ) ^ (m n)) atTop (𝓝 1) := by
  have hdiv : ∀ᶠ n in atTop, (m n : ℝ) / (n : ℝ) < 1 :=
    (tendsto_div_natCast_of_isBigO_log hm).eventually (gt_mem_nhds zero_lt_one)
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ m n ≤ n :=
    ((eventually_ge_atTop 1).and hdiv).mono fun n ⟨hn1, hlt⟩ ↦ by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hmn : (m n : ℝ) < (n : ℝ) := by rwa [div_lt_one hn0] at hlt
      exact ⟨hn1, (Nat.cast_lt.mp hmn).le⟩
  have hlow : Tendsto (fun n : ℕ ↦ (1 - (m n : ℝ) / (n : ℝ)) ^ (m n)) atTop (𝓝 1) := by
    simpa using (tendsto_one_sub_mul_pow_of_isBigO_log hm 1).1
  have hprod_eq : ∀ n : ℕ, (n.descFactorial (m n) : ℝ) / (n : ℝ) ^ (m n) =
      ∏ i ∈ Finset.range (m n), (((n - i : ℕ) : ℝ) / (n : ℝ)) := fun n ↦ by
    rw [Finset.prod_div_distrib, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    simp [Finset.prod_const]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (hev.mono fun n ⟨hn1, hmn⟩ ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [hprod_eq]
    refine pow_le_prod_range (by rw [sub_nonneg, div_le_one hn0]; exact_mod_cast hmn) (m n)
      fun i hik ↦ ?_
    have hsub : 1 - (m n : ℝ) / (n : ℝ) = ((n - m n : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hmn, sub_div, div_self hn0.ne']
    rw [hsub]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_left hik.le n) hn0.le
  · rw [hprod_eq, ← one_pow (m n)]
    refine prod_range_le_pow zero_le_one (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le n i) (Nat.cast_nonneg n)

/-- Ratio asymptotic `(n - m(n))_{m(n)} / (n)_{m(n)} → 1` when `m(n) = O(\log n)`. -/
theorem tendsto_sub_descFactorial_div_descFactorial {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ ((n - m n).descFactorial (m n) : ℝ) / (n.descFactorial (m n) : ℝ))
      atTop (𝓝 1) := by
  have hdiv : ∀ᶠ n in atTop, (m n : ℝ) / (n : ℝ) < 1 / 2 :=
    (tendsto_div_natCast_of_isBigO_log hm).eventually (gt_mem_nhds (by positivity))
  have hev : ∀ᶠ n in atTop, 1 ≤ n ∧ 2 * m n ≤ n :=
    ((eventually_ge_atTop 1).and hdiv).mono fun n ⟨hn1, hlt⟩ ↦ by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [div_lt_iff₀ hn0] at hlt
      have h2 : ((2 * m n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact ⟨hn1, (Nat.cast_lt.mp h2).le⟩
  have hprod_eq : ∀ n : ℕ,
      ((n - m n).descFactorial (m n) : ℝ) / (n.descFactorial (m n) : ℝ) =
        ∏ i ∈ Finset.range (m n), (((n - m n - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := fun n ↦ by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      Nat.cast_prod, Finset.prod_div_distrib]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_one_sub_mul_pow_of_isBigO_log hm 2).1 tendsto_const_nhds
    (hev.mono fun n ⟨hn1, h2m⟩ ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [hprod_eq]
    refine pow_le_prod_range (by rw [sub_nonneg, div_le_one hn0]; exact_mod_cast h2m) (m n)
      fun i hik ↦ ?_
    have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub1 : 1 - 2 * (m n : ℝ) / (n : ℝ) = ((n : ℝ) - 2 * (m n : ℝ)) / (n : ℝ) := by
      rw [sub_div, div_self hn0.ne']
    rw [hsub1, div_le_div_iff₀ hn0 hni_pos, Nat.cast_sub (by omega : i ≤ n),
      Nat.cast_sub (by omega : i ≤ n - m n), Nat.cast_sub (by omega : m n ≤ n)]
    have hi_le : 2 * (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ n)
    have hm_nn : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
    nlinarith
  · rw [hprod_eq, ← one_pow (m n)]
    exact prod_range_le_pow zero_le_one (fun _ _ ↦ by positivity) fun i _ ↦
      div_le_one_of_le₀ (by exact_mod_cast (by omega : n - m n - i ≤ n - i))
        (Nat.cast_nonneg _)

end FallingFactorialAsymptotics

/-! ### 2. Partial injection pair ratio and uniform bounds -/

section PartialIsoPairRatio

/-- Single-coordinate ratio factor `((n - m)! ^ 2 * n ^ x) / (n ! * (n + x - 2 m)!)` in the
partial-injection pair ratio decomposition. -/
noncomputable def chiFactor (n m x : ℕ) : ℝ :=
  ((n - m)! : ℝ) ^ 2 * (n : ℝ) ^ x / ((n ! : ℝ) * ((n + x - 2 * m)! : ℝ))

/-- Unfolding identity for `chiFactor`. -/
theorem chiFactor_def (n m x : ℕ) :
    chiFactor n m x =
      ((n - m)! : ℝ) ^ 2 * (n : ℝ) ^ x / ((n ! : ℝ) * ((n + x - 2 * m)! : ℝ)) := by
  unfold chiFactor; rfl

/-- Exact two-coordinate prefactor `chiFactor n m d * chiFactor n m r` for the normalized
partial-injection pair count. -/
noncomputable def chiDR (n m d r : ℕ) : ℝ :=
  chiFactor n m d * chiFactor n m r

/-- Unfolding identity for `chiDR`. -/
theorem chiDR_def (n m d r : ℕ) :
    chiDR n m d r = chiFactor n m d * chiFactor n m r := by
  unfold chiDR; rfl

/-- Uniform `(d, r)`-independent lower envelope `(1 - 2 m / n) ^ {2 m}` for `chiDR`. -/
noncomputable def chiLower (n m : ℕ) : ℝ :=
  (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * m)

/-- Unfolding identity for `chiLower`. -/
theorem chiLower_def (n m : ℕ) :
    chiLower n m = (1 - 2 * (m : ℝ) / (n : ℝ)) ^ (2 * m) := by
  unfold chiLower; rfl

/-- Uniform `(d, r)`-independent upper envelope `(n / (n - 2 m)) ^ {2 m}` for `chiDR`. -/
noncomputable def chiUpper (n m : ℕ) : ℝ :=
  ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ (2 * m)

/-- Unfolding identity for `chiUpper`. -/
theorem chiUpper_def (n m : ℕ) :
    chiUpper n m = ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ (2 * m) := by
  unfold chiUpper; rfl

private lemma multinomial_mul_factorial_sq {n m x : ℕ} (hx : x ≤ m) (hmn : 2 * m ≤ n) :
    Nat.multinomial Finset.univ ![m - x, m - x, x, n + x - 2 * m] * (m !) ^ 2 *
      (n + x - 2 * m)! = m.choose x * m.descFactorial x * n ! := by
  have hspec := Nat.multinomial_spec Finset.univ ![m - x, m - x, x, n + x - 2 * m]
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hspec
  rw [show (m - x) + (m - x) + x + (n + x - 2 * m) = n by omega] at hspec
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m - x)! * (m - x)! * x !)
  have h1 := Nat.choose_mul_factorial_mul_factorial hx
  have h2 : m.descFactorial x * (m - x)! = m ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact (show (x ! * m.choose x) * (m - x)! = m.choose x * x ! * (m - x)! by ring).trans h1
  calc (m - x)! * (m - x)! * x ! *
          (Nat.multinomial Finset.univ ![m - x, m - x, x, n + x - 2 * m] * (m !) ^ 2 *
            (n + x - 2 * m)!)
      = ((m - x)! * (m - x)! * x ! * (n + x - 2 * m)! *
          Nat.multinomial Finset.univ ![m - x, m - x, x, n + x - 2 * m]) * (m !) ^ 2 := by ring
    _ = n ! * (m !) ^ 2 := by rw [hspec]
    _ = n ! * ((m.choose x * x ! * (m - x)!) * (m.descFactorial x * (m - x)!)) := by
        rw [h1, h2, sq]
    _ = (m - x)! * (m - x)! * x ! * (m.choose x * m.descFactorial x * n !) := by ring

private lemma card_partialInj_mul_factorial {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {n m : ℕ} (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    (hmn : m ≤ n) :
    Fintype.card (PartialInj U V m) * m ! * (n - m)! ^ 2 = (n !) ^ 2 := by
  rw [card_partialInj, hU, hV]
  have h1 := Nat.choose_mul_factorial_mul_factorial hmn
  have h2 : n.descFactorial m * (n - m)! = n ! := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact (show (m ! * n.choose m) * (n - m)! = n.choose m * m ! * (n - m)! by ring).trans h1
  calc n.choose m * n.descFactorial m * m ! * (n - m)! ^ 2
      = (n.choose m * m ! * (n - m)!) * (n.descFactorial m * (n - m)!) := by ring
    _ = (n !) ^ 2 := by rw [h1, h2, sq]

/-- Exact identity relating `|\mathscr{H}_{d,r}| / |\mathscr{J}_{U,V,m}|^2` to `chiDR n m d r`. -/
theorem card_partialIsoPairSet_div_sq (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U]
    [DecidableEq V] {n m d r : ℕ} (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    (hd : d ≤ m) (hr : r ≤ m) (hmn : 2 * m ≤ n) :
    ((partialIsoPairSet U V m d r).card : ℝ) / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 =
      chiDR n m d r * (m.choose d : ℝ) * (m.choose r : ℝ) *
        ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) := by
  rw [card_partialIsoPairSet U V hd hr (by omega) (by omega), hU, hV, chiDR_def, chiFactor_def,
    chiFactor_def, pow_add]
  have hMd : (Nat.multinomial Finset.univ ![m - d, m - d, d, n + d - 2 * m] : ℝ) *
      (m ! : ℝ) ^ 2 * ((n + d - 2 * m)! : ℝ) =
      (m.choose d : ℝ) * (m.descFactorial d : ℝ) * (n ! : ℝ) := by
    exact_mod_cast multinomial_mul_factorial_sq hd hmn
  have hMr : (Nat.multinomial Finset.univ ![m - r, m - r, r, n + r - 2 * m] : ℝ) *
      (m ! : ℝ) ^ 2 * ((n + r - 2 * m)! : ℝ) =
      (m.choose r : ℝ) * (m.descFactorial r : ℝ) * (n ! : ℝ) := by
    exact_mod_cast multinomial_mul_factorial_sq hr hmn
  have hJ : (Fintype.card (PartialInj U V m) : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ) ^ 2 =
      (n ! : ℝ) ^ 2 := by
    exact_mod_cast card_partialInj_mul_factorial hU hV (by omega)
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnmf : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hndf : ((n + d - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnrf : ((n + r - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hJne : (Fintype.card (PartialInj U V m) : ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, zero_mul] at hJ; exact pow_ne_zero 2 hnf hJ.symm
  have hnd_pow : (n : ℝ) ^ d ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have : d = 0 := by omega
      simp [this]
    · positivity
  have hnr_pow : (n : ℝ) ^ r ≠ 0 := by
    rcases eq_or_ne n 0 with rfl | hn0
    · have : r = 0 := by omega
      simp [this]
    · positivity
  push_cast
  field_simp [hnf, hmf, hnmf, hndf, hnrf, hJne, hnd_pow, hnr_pow]
  apply mul_left_cancel₀ (pow_ne_zero 2 hmf)
  calc (m ! : ℝ) ^ 2 *
          ((Nat.multinomial Finset.univ ![m - d, m - d, d, n + d - 2 * m] : ℝ) *
            (Nat.multinomial Finset.univ ![m - r, m - r, r, n + r - 2 * m] : ℝ) *
            (m ! : ℝ) ^ 2 * (n ! : ℝ) ^ 2 * ((n + d - 2 * m)! : ℝ) * ((n + r - 2 * m)! : ℝ))
      = ((Nat.multinomial Finset.univ ![m - d, m - d, d, n + d - 2 * m] : ℝ) *
          (m ! : ℝ) ^ 2 * ((n + d - 2 * m)! : ℝ)) *
          ((Nat.multinomial Finset.univ ![m - r, m - r, r, n + r - 2 * m] : ℝ) *
            (m ! : ℝ) ^ 2 * ((n + r - 2 * m)! : ℝ)) * (n ! : ℝ) ^ 2 := by ring
    _ = ((m.choose d : ℝ) * (m.descFactorial d : ℝ) * (n ! : ℝ)) *
          ((m.choose r : ℝ) * (m.descFactorial r : ℝ) * (n ! : ℝ)) * (n ! : ℝ) ^ 2 := by
          rw [hMd, hMr]
    _ = ((n ! : ℝ) ^ 2) ^ 2 * (m.choose d : ℝ) * (m.choose r : ℝ) *
          (m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) := by ring
    _ = ((Fintype.card (PartialInj U V m) : ℝ) * (m ! : ℝ) * ((n - m)! : ℝ) ^ 2) ^ 2 *
          (m.choose d : ℝ) * (m.choose r : ℝ) * (m.descFactorial d : ℝ) *
          (m.descFactorial r : ℝ) := by rw [← hJ]
    _ = (m ! : ℝ) ^ 2 *
          ((Fintype.card (PartialInj U V m) : ℝ) ^ 2 * ((n - m)! : ℝ) ^ 4 *
            (m.choose d : ℝ) * (m.choose r : ℝ) * (m.descFactorial d : ℝ) *
            (m.descFactorial r : ℝ)) := by ring

/-- Unconditional version of `card_partialIsoPairSet_div_sq` for all `d, r : ℕ` whenever
`2 * m ≤ n` (both sides vanish when `m < d` or `m < r`). -/
theorem card_partialIsoPairSet_div_sq_of_two_mul_le (U V : Type*) [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] {n m : ℕ} (hU : Fintype.card U = n) (hV : Fintype.card V = n)
    (hmn : 2 * m ≤ n) (d r : ℕ) :
    ((partialIsoPairSet U V m d r).card : ℝ) / (Fintype.card (PartialInj U V m) : ℝ) ^ 2 =
      chiDR n m d r * (m.choose d : ℝ) * (m.choose r : ℝ) *
        ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) := by
  by_cases hd : d ≤ m
  · by_cases hr : r ≤ m
    · exact card_partialIsoPairSet_div_sq U V hU hV hd hr hmn
    · rw [partialIsoPairSet_eq_empty_of_gt U V (Or.inr (Or.inl (not_le.mp hr))),
        Nat.choose_eq_zero_of_lt (not_le.mp hr)]
      simp
  · rw [partialIsoPairSet_eq_empty_of_gt U V (Or.inl (not_le.mp hd)),
      Nat.choose_eq_zero_of_lt (not_le.mp hd)]
    simp

private lemma factorial_add_eq_mul_prod (a j : ℕ) :
    ((a + j)! : ℝ) = (a ! : ℝ) * ∏ k ∈ Finset.range j, ((a + k + 1 : ℕ) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

private lemma chiFactor_decomp {n m x : ℕ} (hmn : 2 * m ≤ n) :
    chiFactor n m x =
      (∏ k ∈ Finset.range m, (((n - 2 * m + k + 1 : ℕ) : ℝ) / ((n - m + k + 1 : ℕ) : ℝ))) *
        (∏ k ∈ Finset.range x, ((n : ℝ) / ((n - 2 * m + k + 1 : ℕ) : ℝ))) := by
  have h1 : ((n - m)! : ℝ) =
      ((n - 2 * m)! : ℝ) * ∏ k ∈ Finset.range m, ((n - 2 * m + k + 1 : ℕ) : ℝ) := by
    simpa [show n - 2 * m + m = n - m by omega] using factorial_add_eq_mul_prod (n - 2 * m) m
  have h2 : (n ! : ℝ) =
      ((n - m)! : ℝ) * ∏ k ∈ Finset.range m, ((n - m + k + 1 : ℕ) : ℝ) := by
    simpa [show n - m + m = n by omega] using factorial_add_eq_mul_prod (n - m) m
  have h3 : ((n + x - 2 * m)! : ℝ) =
      ((n - 2 * m)! : ℝ) * ∏ k ∈ Finset.range x, ((n - 2 * m + k + 1 : ℕ) : ℝ) := by
    simpa [show n - 2 * m + x = n + x - 2 * m by omega] using
      factorial_add_eq_mul_prod (n - 2 * m) x
  have hf1 : ((n - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((n - m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp1 : (∏ k ∈ Finset.range m, ((n - m + k + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  have hp2 : (∏ k ∈ Finset.range x, ((n - 2 * m + k + 1 : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
  rw [chiFactor_def, Finset.prod_div_distrib, Finset.prod_div_distrib,
    show ∏ _k ∈ Finset.range x, (n : ℝ) = (n : ℝ) ^ x by simp [Finset.prod_const], h2, h3]
  have hsq : ((n - m)! : ℝ) ^ 2 =
      ((n - m)! : ℝ) * (((n - 2 * m)! : ℝ) *
        ∏ k ∈ Finset.range m, ((n - 2 * m + k + 1 : ℕ) : ℝ)) := by
    rw [sq, ← h1]
  rw [hsq]
  field_simp [hf1, hf2, hp1, hp2]

private lemma chiFactor_bounds {n m x : ℕ} (hmn : 2 * m < n) (hx : x ≤ m) :
    0 ≤ (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m ∧
      (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m ≤ chiFactor n m x ∧
      chiFactor n m x ≤ ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ m := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub0 : (0 : ℝ) < (n : ℝ) - 2 * (m : ℝ) := by
    have : ((2 * m : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
    push_cast at this; linarith
  have hbase_nn : 0 ≤ 1 - 2 * (m : ℝ) / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn0]; linarith
  refine ⟨pow_nonneg hbase_nn m, ?_⟩
  rw [chiFactor_decomp hmn.le]
  have hA_low : (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m ≤
      ∏ k ∈ Finset.range m, (((n - 2 * m + k + 1 : ℕ) : ℝ) / ((n - m + k + 1 : ℕ) : ℝ)) := by
    refine pow_le_prod_range hbase_nn m fun k _ ↦ ?_
    have hden : (0 : ℝ) < ((n - m + k + 1 : ℕ) : ℝ) := by positivity
    rw [show 1 - 2 * (m : ℝ) / (n : ℝ) = ((n : ℝ) - 2 * (m : ℝ)) / (n : ℝ) by
      rw [sub_div, div_self hn0.ne'], div_le_div_iff₀ hn0 hden]
    have hc1 : ((n - m + k + 1 : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) + (k : ℝ) + 1 := by
      push_cast [Nat.cast_sub (by omega : m ≤ n)]; ring
    have hc2 : ((n - 2 * m + k + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) + (k : ℝ) + 1 := by
      have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hmn.le, h2m, Nat.cast_one]
    rw [hc1, hc2]
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hA_upp :
      (∏ k ∈ Finset.range m, (((n - 2 * m + k + 1 : ℕ) : ℝ) / ((n - m + k + 1 : ℕ) : ℝ))) ≤ 1 :=
    (prod_range_le_pow zero_le_one (fun _ _ ↦ by positivity) fun k _ ↦
      div_le_one_of_le₀ (by exact_mod_cast (by omega : n - 2 * m + k + 1 ≤ n - m + k + 1))
        (by positivity)).trans_eq (one_pow m)
  have hB_low : 1 ≤ ∏ k ∈ Finset.range x, ((n : ℝ) / ((n - 2 * m + k + 1 : ℕ) : ℝ)) := by
    rw [← one_pow x]
    exact pow_le_prod_range zero_le_one x fun k hk_lt ↦
      (one_le_div (by positivity : (0 : ℝ) < ((n - 2 * m + k + 1 : ℕ) : ℝ))).mpr
        (by exact_mod_cast (by omega : n - 2 * m + k + 1 ≤ n))
  have hB_upp : (∏ k ∈ Finset.range x, ((n : ℝ) / ((n - 2 * m + k + 1 : ℕ) : ℝ))) ≤
      ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ m := by
    have hstep : (∏ k ∈ Finset.range x, ((n : ℝ) / ((n - 2 * m + k + 1 : ℕ) : ℝ))) ≤
        ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ x := by
      refine prod_range_le_pow (by positivity) (fun _ _ ↦ by positivity) fun k _ ↦ ?_
      refine div_le_div_of_nonneg_left hn0.le hsub0 ?_
      have hc2 : ((n - 2 * m + k + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (m : ℝ) + (k : ℝ) + 1 := by
        have h2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hmn.le, h2m, Nat.cast_one]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact hstep.trans (pow_le_pow_right₀
      ((one_le_div hsub0).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])) hx)
  refine ⟨?_, ?_⟩
  · calc (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m
        = (1 - 2 * (m : ℝ) / (n : ℝ)) ^ m * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul hA_low hB_low zero_le_one (pow_nonneg hbase_nn m |>.trans hA_low)
  · calc _ ≤ 1 * ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ m :=
          mul_le_mul hA_upp hB_upp (zero_le_one.trans hB_low) zero_le_one
      _ = ((n : ℝ) / ((n : ℝ) - 2 * (m : ℝ))) ^ m := one_mul _

/-- Uniform `(d, r)`-independent sandwich bounds `chiLower n m ≤ chiDR n m d r ≤ chiUpper n m`
for `0 ≤ d, r ≤ m` and `2 * m < n`. -/
theorem chiDR_mem_Icc_chiLower_chiUpper {n m d r : ℕ} (hmn : 2 * m < n) (hd : d ≤ m)
    (hr : r ≤ m) :
    chiLower n m ≤ chiDR n m d r ∧ chiDR n m d r ≤ chiUpper n m := by
  obtain ⟨hnn, hd_low, hd_upp⟩ := chiFactor_bounds hmn hd
  obtain ⟨_, hr_low, hr_upp⟩ := chiFactor_bounds hmn hr
  rw [chiDR_def, chiLower_def, chiUpper_def, Nat.two_mul m, pow_add, pow_add]
  exact ⟨mul_le_mul hd_low hr_low hnn (hnn.trans hd_low),
    mul_le_mul hd_upp hr_upp (hnn.trans hr_low) ((hnn.trans hd_low).trans hd_upp)⟩

/-- The lower envelope `chiLower n (m n)` tends to `1` when `m(n) = O(\log n)`. -/
theorem tendsto_chiLower_one {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ chiLower n (m n)) atTop (𝓝 1) :=
  (tendsto_one_sub_mul_pow_of_isBigO_log hm 2).2

/-- The upper envelope `chiUpper n (m n)` tends to `1` when `m(n) = O(\log n)`. -/
theorem tendsto_chiUpper_one {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) :
    Tendsto (fun n : ℕ ↦ chiUpper n (m n)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ ↦ (chiLower n (m n))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_chiLower_one hm).inv₀ one_ne_zero
  refine hinv.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  dsimp only
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [chiLower_def, chiUpper_def, ← inv_pow]
  congr 1
  rw [sub_div' hn0, one_mul, inv_div]

private lemma tendsto_chiFactor_of_isBigO_log {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) (x : ℕ) :
    Tendsto (fun n : ℕ ↦ chiFactor n (m n) x) atTop (𝓝 1) := by
  have hdiv : ∀ᶠ n in atTop, (m n : ℝ) / (n : ℝ) < 1 / 2 :=
    (tendsto_div_natCast_of_isBigO_log hm).eventually (gt_mem_nhds (by positivity))
  have hev : ∀ᶠ n in atTop, 2 * m n < n :=
    ((eventually_ge_atTop 1).and hdiv).mono fun n ⟨hn1, hlt⟩ ↦ by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [div_lt_iff₀ hn0] at hlt
      have h2 : ((2 * m n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact Nat.cast_lt.mp h2
  have hA : Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range (m n),
        (((n - 2 * m n + k + 1 : ℕ) : ℝ) / ((n - m n + k + 1 : ℕ) : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_one_sub_mul_pow_of_isBigO_log hm 2).1 tendsto_const_nhds
      (hev.mono fun n hmn ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
    · have h0 := chiFactor_bounds hmn (Nat.zero_le (m n))
      simpa [chiFactor_decomp hmn.le] using h0.2.1
    · exact (prod_range_le_pow zero_le_one (fun _ _ ↦ by positivity) fun k _ ↦
        div_le_one_of_le₀
          (by exact_mod_cast (by omega : n - 2 * m n + k + 1 ≤ n - m n + k + 1))
          (by positivity)).trans_eq (one_pow (m n))
  have hB : Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range x, ((n : ℝ) / ((n - 2 * m n + k + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    refine tendsto_prod_range_one x fun k _ ↦ ?_
    have hrec : Tendsto (fun n : ℕ ↦ (((n - 2 * m n + k + 1 : ℕ) : ℝ) / (n : ℝ)))
        atTop (𝓝 1) := by
      have hterm1 : Tendsto (fun n : ℕ ↦ 1 - 2 * ((m n : ℝ) / (n : ℝ)) +
          ((k + 1 : ℕ) : ℝ) * ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
        have ht1 := (tendsto_div_natCast_of_isBigO_log hm).const_mul 2
        have ht2 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((k + 1 : ℕ) : ℝ)
        simpa [Function.comp_def] using (tendsto_const_nhds.sub ht1).add ht2
      refine hterm1.congr' (hev.mono fun n hmn ↦ ?_)
      dsimp only
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc : ((n - 2 * m n + k + 1 : ℕ) : ℝ) =
          (n : ℝ) - 2 * (m n : ℝ) + ((k + 1 : ℕ) : ℝ) := by
        have h2m : ((2 * m n : ℕ) : ℝ) = 2 * (m n : ℝ) := by push_cast; ring
        rw [Nat.add_assoc, Nat.cast_add, Nat.cast_sub hmn.le, h2m]
      rw [hc]; field_simp [hn0]
    have hinv : Tendsto (fun n : ℕ ↦ (((n - 2 * m n + k + 1 : ℕ) : ℝ) / (n : ℝ))⁻¹)
        atTop (𝓝 1) := by
      simpa using hrec.inv₀ one_ne_zero
    exact hinv.congr fun n ↦ inv_div _ _
  have hprod : Tendsto
      (fun n : ℕ ↦
        (∏ k ∈ Finset.range (m n),
          (((n - 2 * m n + k + 1 : ℕ) : ℝ) / ((n - m n + k + 1 : ℕ) : ℝ))) *
          (∏ k ∈ Finset.range x, ((n : ℝ) / ((n - 2 * m n + k + 1 : ℕ) : ℝ))))
      atTop (𝓝 1) := by
    simpa using hA.mul hB
  exact hprod.congr' (hev.mono fun n hmn ↦ (chiFactor_decomp hmn.le).symm)

/-- For fixed `d, r : ℕ` and `m(n) = O(\log n)`, `chiDR n (m n) d r → 1` as `n → ∞`. -/
theorem tendsto_chiDR_of_isBigO_log {m : ℕ → ℕ}
    (hm : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log (n : ℝ))) (d r : ℕ) :
    Tendsto (fun n : ℕ ↦ chiDR n (m n) d r) atTop (𝓝 1) := by
  simpa [chiDR_def] using
    (tendsto_chiFactor_of_isBigO_log hm d).mul (tendsto_chiFactor_of_isBigO_log hm r)

/-- Counterexample on `U = V = Fin 6`, `m = 2` showing that no single `(d, r)`-independent
constant `c` satisfies the normalized pair-ratio identity simultaneously for all `d, r`. -/
theorem not_exists_uniform_chi_fin6 :
    ¬ ∃ c : ℝ, ∀ d r : ℕ,
      ((partialIsoPairSet (Fin 6) (Fin 6) 2 d r).card : ℝ) /
          (Fintype.card (PartialInj (Fin 6) (Fin 6) 2) : ℝ) ^ 2 =
        c * (Nat.choose 2 d : ℝ) * (Nat.choose 2 r : ℝ) *
          ((Nat.descFactorial 2 d : ℝ) * (Nat.descFactorial 2 r : ℝ) / (6 : ℝ) ^ (d + r)) := by
  rintro ⟨c, hc⟩
  have h00 := hc 0 0
  have h10 := hc 1 0
  rw [card_partialIsoPairSet_div_sq (Fin 6) (Fin 6) (Fintype.card_fin 6) (Fintype.card_fin 6)
    (by decide) (by decide) (by decide)] at h00 h10
  norm_num [chiDR_def, chiFactor_def, Nat.descFactorial] at h00 h10
  linarith

end PartialIsoPairRatio

end Papers.arxiv_2410_00214
