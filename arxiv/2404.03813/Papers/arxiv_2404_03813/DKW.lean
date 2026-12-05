module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabee Grewal, Vishnu Iyer, William
   Kretschmer, Daniel Liang, "Agnostic Tomography of Stabilizer Product States",
   arXiv:2404.03813, https://arxiv.org/abs/2404.03813, DOI:
   https://doi.org/10.22331/q-2026-03-13-2027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Dvoretzky–Kiefer–Wolfowitz–Massart Inequality and `ℓ_∞` Estimation

This module formalizes Fact 2.2 (`fact:dkw`, Dvoretzky–Kiefer–Wolfowitz–Massart inequality) and
Lemma 2.3 (`lem:infinity_estimation`, categorical `ℓ_∞` estimation) of Section 2.1 of
Grewal–Iyer–Kretschmer–Liang (`arXiv:2404.03813`) unconditionally under standard Lean axioms.

The tight constant `2` in `Pr[dist_K(p̂, p) > ε] ≤ 2 exp(-2 m ε^2)` is proved via an exact
discrete reverse martingale `Z_λ(i) = (1 + λ / F(i))^{N(i)} / (1 + λ)^m` on `Fin N` with
explicit parameter `t* = exp(4 ε) - 1` and `λ = ε (t*)² / ((1 + t*) log(1 + t*) - t*)`.

## Main definitions

* `Papers.arxiv_2404_03813.empiricalProb`, `empiricalPMF`
* `Papers.arxiv_2404_03813.kolmogorovDist`, `linftyDist`

## Main results

* `Papers.arxiv_2404_03813.linftyDist_le_two_mul_kolmogorovDist`
* `Papers.arxiv_2404_03813.dkw_inequality` (Fact 2.2)
* `Papers.arxiv_2404_03813.infinity_estimation` (Lemma 2.3)
* `Papers.arxiv_2404_03813.infinity_estimation_fintype`

## References

* S. Grewal, V. Iyer, W. Kretschmer, D. Liang, *Agnostic Tomography of Stabilizer Product States*,
  `arXiv:2404.03813`, DOI `10.22331/q-2026-03-13-2027`, Section 2.1 (Fact 2.2, Lemma 2.3).
* P. Massart, *The Tight Constant in the Dvoretzky–Kiefer–Wolfowitz Inequality*,
  Ann. Probab. 18(3):1269–1283 (1990).
-/

public section

namespace Papers.arxiv_2404_03813

open Finset BigOperators
open scoped ENNReal NNReal

/-! ### Empirical distribution, Kolmogorov distance, and `ℓ_∞` distance -/

/-- Empirical probability assigned to `i` by `m` samples `ω : Fin m → α`. -/
noncomputable def empiricalProb {α : Type*} [DecidableEq α] {m : ℕ}
    (ω : Fin m → α) (i : α) : ℝ :=
  (#(Finset.univ.filter fun r : Fin m => ω r = i) : ℝ) / (m : ℝ)

lemma empiricalProb_nonneg {α : Type*} [DecidableEq α] {m : ℕ} (ω : Fin m → α) (i : α) :
    0 ≤ empiricalProb ω i := by
  unfold empiricalProb
  positivity

lemma sum_empiricalProb {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 0 < m)
    (ω : Fin m → α) : ∑ i : α, empiricalProb ω i = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  simp only [empiricalProb, ← Finset.sum_div]
  have hcard : ∑ i : α, #(Finset.univ.filter fun r : Fin m => ω r = i) = m := by
    have h := Finset.card_eq_sum_card_fiberwise (f := ω) (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset α)) (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  rw [← Nat.cast_sum, hcard, div_self hm0]

/-- The empirical distribution `p̂` on `m > 0` samples `ω : Fin m → α` as a `PMF α`. -/
noncomputable def empiricalPMF {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ} (hm : 0 < m)
    (ω : Fin m → α) : PMF α :=
  PMF.ofFintype (fun i => ENNReal.ofReal (empiricalProb ω i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => empiricalProb_nonneg ω i),
      sum_empiricalProb hm ω, ENNReal.ofReal_one]

@[simp] lemma empiricalPMF_apply_toReal {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 0 < m) (ω : Fin m → α) (i : α) :
    (empiricalPMF hm ω i).toReal = empiricalProb ω i := by
  simp [empiricalPMF, ENNReal.toReal_ofReal (empiricalProb_nonneg ω i)]

/-- Kolmogorov distance between distributions `p` and `q` on `Fin N`:
`dist_K(p, q) = max_{i ∈ [N]} |∑_{j ≤ i} p(j) - ∑_{j ≤ i} q(j)|`. -/
noncomputable def kolmogorovDist {N : ℕ} (p q : PMF (Fin N)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr p.support_nonempty.nonempty) fun i : Fin N =>
    |(∑ j ∈ Finset.Iic i, (p j).toReal) - ∑ j ∈ Finset.Iic i, (q j).toReal|

/-- `ℓ_∞` distance between distributions `p` and `q` on a finite type `α`:
`dist_{ℓ_∞}(p, q) = max_{i ∈ α} |p(i) - q(i)|`. -/
noncomputable def linftyDist {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr p.support_nonempty.nonempty) fun i : α =>
    |(p i).toReal - (q i).toReal|

lemma abs_cdf_sub_le_kolmogorovDist {N : ℕ} (p q : PMF (Fin N)) (i : Fin N) :
    |(∑ j ∈ Finset.Iic i, (p j).toReal) - ∑ j ∈ Finset.Iic i, (q j).toReal| ≤
      kolmogorovDist p q :=
  Finset.le_sup' (f := fun i : Fin N =>
    |(∑ j ∈ Finset.Iic i, (p j).toReal) - ∑ j ∈ Finset.Iic i, (q j).toReal|) (Finset.mem_univ i)

lemma abs_sub_le_linftyDist {α : Type*} [Fintype α] (p q : PMF α) (i : α) :
    |(p i).toReal - (q i).toReal| ≤ linftyDist p q :=
  Finset.le_sup' (f := fun i : α => |(p i).toReal - (q i).toReal|) (Finset.mem_univ i)

lemma kolmogorovDist_le_one {N : ℕ} (p q : PMF (Fin N)) : kolmogorovDist p q ≤ 1 := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  have hp0 : 0 ≤ ∑ j ∈ Finset.Iic i, (p j).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq0 : 0 ≤ ∑ j ∈ Finset.Iic i, (q j).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hp1 : ∑ j ∈ Finset.Iic i, (p j).toReal ≤ 1 := by
    calc ∑ j ∈ Finset.Iic i, (p j).toReal
        ≤ ∑ j : Fin N, (p j).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal p
  have hq1 : ∑ j ∈ Finset.Iic i, (q j).toReal ≤ 1 := by
    calc ∑ j ∈ Finset.Iic i, (q j).toReal
        ≤ ∑ j : Fin N, (q j).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := Cslib.Probability.PMF.sum_toReal q
  rw [abs_le]
  constructor <;> linarith

/-- Elementary triangle inequality (`main.tex:414`): `dist_{ℓ_∞}(p, q) ≤ 2 · dist_K(p, q)`. -/
theorem linftyDist_le_two_mul_kolmogorovDist {N : ℕ} (p q : PMF (Fin N)) :
    linftyDist p q ≤ 2 * kolmogorovDist p q := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  by_cases hi : i.val = 0
  · have hIic : Finset.Iic i = {i} := by
      ext j
      simp [Finset.mem_Iic, Fin.le_def, hi, Fin.ext_iff]
    have h0 := abs_cdf_sub_le_kolmogorovDist p q i
    rw [hIic, Finset.sum_singleton, Finset.sum_singleton] at h0
    have hnn : 0 ≤ kolmogorovDist p q := (abs_nonneg _).trans h0
    linarith
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
    let iPrev : Fin N := ⟨i.val - 1, by omega⟩
    have hsplit : ∀ f : Fin N → ℝ,
        ∑ j ∈ Finset.Iic i, f j = (∑ j ∈ Finset.Iic iPrev, f j) + f i := by
      intro f
      have hset : Finset.Iic i = insert i (Finset.Iic iPrev) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff, iPrev]
        omega
      have hnotmem : i ∉ Finset.Iic iPrev := by
        simp only [Finset.mem_Iic, Fin.le_def, iPrev]
        omega
      rw [hset, Finset.sum_insert hnotmem, add_comm]
    have heq : (p i).toReal - (q i).toReal =
        ((∑ j ∈ Finset.Iic i, (p j).toReal) - ∑ j ∈ Finset.Iic i, (q j).toReal) -
        ((∑ j ∈ Finset.Iic iPrev, (p j).toReal) - ∑ j ∈ Finset.Iic iPrev, (q j).toReal) := by
      rw [hsplit (fun j => (p j).toReal), hsplit (fun j => (q j).toReal)]
      ring
    rw [heq]
    calc |(∑ j ∈ Finset.Iic i, (p j).toReal - ∑ j ∈ Finset.Iic i, (q j).toReal) -
            (∑ j ∈ Finset.Iic iPrev, (p j).toReal - ∑ j ∈ Finset.Iic iPrev, (q j).toReal)|
        ≤ |∑ j ∈ Finset.Iic i, (p j).toReal - ∑ j ∈ Finset.Iic i, (q j).toReal| +
          |∑ j ∈ Finset.Iic iPrev, (p j).toReal - ∑ j ∈ Finset.Iic iPrev, (q j).toReal| :=
          abs_sub _ _
      _ ≤ kolmogorovDist p q + kolmogorovDist p q :=
          add_le_add (abs_cdf_sub_le_kolmogorovDist p q i)
            (abs_cdf_sub_le_kolmogorovDist p q iPrev)
      _ = 2 * kolmogorovDist p q := by ring

/-! ### Analytic lemmas for the reverse martingale DKW proof -/

private def fallingReal (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => fallingReal n k * ((n : ℝ) - (k : ℝ))

private lemma fallingReal_zero (n : ℕ) : fallingReal n 0 = 1 := rfl
private lemma fallingReal_one (n : ℕ) : fallingReal n 1 = (n : ℝ) := by simp [fallingReal]
private lemma fallingReal_two (n : ℕ) : fallingReal n 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  simp [fallingReal]
private lemma fallingReal_three (n : ℕ) :
    fallingReal n 3 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  simp [fallingReal]
private lemma fallingReal_four (n : ℕ) :
    fallingReal n 4 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  simp [fallingReal]

private lemma dkw_taylor_term_nonneg (n : ℕ) :
    0 ≤
      (if n = 0 then (-8 : ℝ) else if n = 1 then -8 else if n = 2 then -4 else 0) +
      (32 + 24 * fallingReal n 1 + 16 * fallingReal n 2 + 10 * fallingReal n 3 +
        2 * fallingReal n 4) +
      (-48 * (2 : ℝ) ^ n - 24 * fallingReal n 1 * (2 : ℝ) ^ (n - 1) -
        12 * fallingReal n 2 * (2 : ℝ) ^ (n - 2) + 10 * fallingReal n 3 * (2 : ℝ) ^ (n - 3) +
        6 * fallingReal n 4 * (2 : ℝ) ^ (n - 4)) +
      (32 * (3 : ℝ) ^ n + 8 * fallingReal n 1 * (3 : ℝ) ^ (n - 1) -
        16 * fallingReal n 2 * (3 : ℝ) ^ (n - 2) - 10 * fallingReal n 3 * (3 : ℝ) ^ (n - 3) +
        6 * fallingReal n 4 * (3 : ℝ) ^ (n - 4)) +
      (-8 * (4 : ℝ) ^ n + 14 * fallingReal n 2 * (4 : ℝ) ^ (n - 2) -
        10 * fallingReal n 3 * (4 : ℝ) ^ (n - 3) + 2 * fallingReal n 4 * (4 : ℝ) ^ (n - 4)) := by
  by_cases hn : n < 15
  · interval_cases n <;> norm_num [fallingReal]
  · push Not at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h0 : (if m + 15 = 0 then (-8 : ℝ) else if m + 15 = 1 then -8
        else if m + 15 = 2 then -4 else 0) = 0 := by
      have hne1 : m + 15 ≠ 1 := by omega
      have hne2 : m + 15 ≠ 2 := by omega
      simp [hne1, hne2]
    rw [h0, zero_add]
    have hpow : ∀ (c : ℝ),
        c ^ (m + 15) = c ^ (m + 11) * c ^ 4 ∧
        c ^ (m + 15 - 1) = c ^ (m + 11) * c ^ 3 ∧
        c ^ (m + 15 - 2) = c ^ (m + 11) * c ^ 2 ∧
        c ^ (m + 15 - 3) = c ^ (m + 11) * c ∧
        c ^ (m + 15 - 4) = c ^ (m + 11) := fun c => by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [show m + 15 = (m + 11) + 4 by omega, pow_add]
      · rw [show m + 15 - 1 = (m + 11) + 3 by omega, pow_add]
      · rw [show m + 15 - 2 = (m + 11) + 2 by omega, pow_add]
      · rw [show m + 15 - 3 = (m + 11) + 1 by omega, pow_add, pow_one]
      · rw [show m + 15 - 4 = m + 11 by omega]
    obtain ⟨h20, h21, h22, h23, h24⟩ := hpow 2
    obtain ⟨h30, h31, h32, h33, h34⟩ := hpow 3
    obtain ⟨h40, _, h42, h43, h44⟩ := hpow 4
    rw [h20, h21, h22, h23, h24, h30, h31, h32, h33, h34, h40, h42, h43, h44]
    rw [fallingReal_one, fallingReal_two, fallingReal_three, fallingReal_four]
    set r : ℝ := (m : ℝ)
    have hr : 0 ≤ r := Nat.cast_nonneg m
    have hP1 : 0 ≤ 32 + 24 * ((m + 15 : ℕ) : ℝ) +
        16 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1)) +
        10 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) * (((m + 15 : ℕ) : ℝ) - 2)) +
        2 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) *
          (((m + 15 : ℕ) : ℝ) - 2) * (((m + 15 : ℕ) : ℝ) - 3)) := by
      push_cast; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    have hP2 : 0 ≤ (2 : ℝ) ^ (m + 11) *
        (-48 * 2 ^ 4 - 24 * ((m + 15 : ℕ) : ℝ) * 2 ^ 3 -
          12 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1)) * 2 ^ 2 +
          10 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) * (((m + 15 : ℕ) : ℝ) - 2)) * 2 +
          6 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) *
            (((m + 15 : ℕ) : ℝ) - 2) * (((m + 15 : ℕ) : ℝ) - 3))) := by
      refine mul_nonneg (by positivity) ?_
      push_cast; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    have hP3 : 0 ≤ (3 : ℝ) ^ (m + 11) *
        (32 * 3 ^ 4 + 8 * ((m + 15 : ℕ) : ℝ) * 3 ^ 3 -
          16 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1)) * 3 ^ 2 -
          10 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) * (((m + 15 : ℕ) : ℝ) - 2)) * 3 +
          6 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) *
            (((m + 15 : ℕ) : ℝ) - 2) * (((m + 15 : ℕ) : ℝ) - 3))) := by
      refine mul_nonneg (by positivity) ?_
      push_cast; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    have hP4 : 0 ≤ (4 : ℝ) ^ (m + 11) *
        (-8 * 4 ^ 4 + 14 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1)) * 4 ^ 2 -
          10 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) * (((m + 15 : ℕ) : ℝ) - 2)) * 4 +
          2 * (((m + 15 : ℕ) : ℝ) * (((m + 15 : ℕ) : ℝ) - 1) *
            (((m + 15 : ℕ) : ℝ) - 2) * (((m + 15 : ℕ) : ℝ) - 3))) := by
      refine mul_nonneg (by positivity) ?_
      push_cast; nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    linarith

private lemma fallingReal_mul_factorial (k : ℕ) :
    ∀ m : ℕ, fallingReal (m + k) k * (m.factorial : ℝ) = ((m + k).factorial : ℝ) := by
  induction k with
  | zero => intro m; simp [fallingReal]
  | succ k ih =>
    intro m
    have hsub : ((m + (k + 1) : ℕ) : ℝ) - (k : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    have h1 : fallingReal (m + (k + 1)) k = fallingReal ((m + 1) + k) k := by
      congr 1; omega
    have hfac : ((m + (k + 1)).factorial : ℝ) = (((m + 1) + k).factorial : ℝ) := by
      congr 2; omega
    have hmf : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [fallingReal, hsub, h1, hfac]
    calc fallingReal (m + 1 + k) k * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
        = fallingReal (m + 1 + k) k * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring
      _ = fallingReal (m + 1 + k) k * ((m + 1).factorial : ℝ) := by rw [← hmf]
      _ = ((m + 1 + k).factorial : ℝ) := ih (m + 1)

private lemma fallingReal_eq_zero_of_lt {i k : ℕ} (h : i < k) : fallingReal i k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hlt : i < k
    · simp [fallingReal, ih hlt]
    · have heq : i = k := by omega
      subst heq
      simp [fallingReal]

private lemma hasSum_pow_mul_exp (k : ℕ) (a x : ℝ) :
    HasSum (fun n : ℕ => fallingReal n k * a ^ (n - k) * x ^ n / (n.factorial : ℝ))
      (x ^ k * Real.exp (a * x)) := by
  have hbase : HasSum (fun m : ℕ => (a * x) ^ m / (m.factorial : ℝ)) (Real.exp (a * x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (a * x)
  have hmul : HasSum (fun m : ℕ => x ^ k * ((a * x) ^ m / (m.factorial : ℝ)))
      (x ^ k * Real.exp (a * x)) := hbase.mul_left (x ^ k)
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k,
      fallingReal i k * a ^ (i - k) * x ^ i / (i.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [fallingReal_eq_zero_of_lt (Finset.mem_range.mp hi)]
  rw [hzero, sub_zero]
  refine hmul.congr_fun fun m => ?_
  have hfall := fallingReal_mul_factorial k m
  have hfac_pos : ((m + k).factorial : ℝ) ≠ 0 := by positivity
  have hm_pos : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  field_simp [hfac_pos, hm_pos]
  rw [mul_pow, pow_add, ← hfall]
  ring

private lemma dkw_deriv_num_nonneg {x : ℝ} (hx : 0 ≤ x) :
    let E := Real.exp x
    0 ≤ (-8 - 8 * x - 2 * x ^ 2) +
        (32 + 24 * x + 16 * x ^ 2 + 10 * x ^ 3 + 2 * x ^ 4) * E +
        (-48 - 24 * x - 12 * x ^ 2 + 10 * x ^ 3 + 6 * x ^ 4) * E ^ 2 +
        (32 + 8 * x - 16 * x ^ 2 - 10 * x ^ 3 + 6 * x ^ 4) * E ^ 3 +
        (-8 + 14 * x ^ 2 - 10 * x ^ 3 + 2 * x ^ 4) * E ^ 4 := by
  intro E
  have hE2 : Real.exp (2 * x) = E ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hE3 : Real.exp (3 * x) = E ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  have hE4 : Real.exp (4 * x) = E ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have hE1 : Real.exp (1 * x) = E := by simp [E]
  have h0 : HasSum (fun n : ℕ =>
      (if n = 0 then (-8 : ℝ) else if n = 1 then -8 else if n = 2 then -4 else 0) *
        x ^ n / (n.factorial : ℝ)) (-8 - 8 * x - 2 * x ^ 2) := by
    have hfin : HasSum (fun n : ℕ =>
        (if n = 0 then (-8 : ℝ) else if n = 1 then -8 else if n = 2 then -4 else 0) *
          x ^ n / (n.factorial : ℝ))
        (∑ n ∈ ({0, 1, 2} : Finset ℕ),
          (if n = 0 then (-8 : ℝ) else if n = 1 then -8 else if n = 2 then -4 else 0) *
            x ^ n / (n.factorial : ℝ)) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2.1, hn.2.2]
    convert hfin using 1
    simp [Nat.factorial]
    ring
  have hterm := fun (k : ℕ) (a c : ℝ) => (hasSum_pow_mul_exp k a x).mul_left c
  have h1 := ((((hterm 0 1 32).add (hterm 1 1 24)).add (hterm 2 1 16)).add
    (hterm 3 1 10)).add (hterm 4 1 2)
  have h2 := ((((hterm 0 2 (-48)).add (hterm 1 2 (-24))).add (hterm 2 2 (-12))).add
    (hterm 3 2 10)).add (hterm 4 2 6)
  have h3 := ((((hterm 0 3 32).add (hterm 1 3 8)).add (hterm 2 3 (-16))).add
    (hterm 3 3 (-10))).add (hterm 4 3 6)
  have h4 := (((hterm 0 4 (-8)).add (hterm 2 4 14)).add (hterm 3 4 (-10))).add (hterm 4 4 2)
  have htot := (((h0.add h1).add h2).add h3).add h4
  have hsum_eq :
      (-8 - 8 * x - 2 * x ^ 2) +
        (32 * (x ^ 0 * Real.exp (1 * x)) + 24 * (x ^ 1 * Real.exp (1 * x)) +
          16 * (x ^ 2 * Real.exp (1 * x)) + 10 * (x ^ 3 * Real.exp (1 * x)) +
          2 * (x ^ 4 * Real.exp (1 * x))) +
        (-48 * (x ^ 0 * Real.exp (2 * x)) + -24 * (x ^ 1 * Real.exp (2 * x)) +
          -12 * (x ^ 2 * Real.exp (2 * x)) + 10 * (x ^ 3 * Real.exp (2 * x)) +
          6 * (x ^ 4 * Real.exp (2 * x))) +
        (32 * (x ^ 0 * Real.exp (3 * x)) + 8 * (x ^ 1 * Real.exp (3 * x)) +
          -16 * (x ^ 2 * Real.exp (3 * x)) + -10 * (x ^ 3 * Real.exp (3 * x)) +
          6 * (x ^ 4 * Real.exp (3 * x))) +
        (-8 * (x ^ 0 * Real.exp (4 * x)) + 14 * (x ^ 2 * Real.exp (4 * x)) +
          -10 * (x ^ 3 * Real.exp (4 * x)) + 2 * (x ^ 4 * Real.exp (4 * x))) =
      (-8 - 8 * x - 2 * x ^ 2) +
        (32 + 24 * x + 16 * x ^ 2 + 10 * x ^ 3 + 2 * x ^ 4) * E +
        (-48 - 24 * x - 12 * x ^ 2 + 10 * x ^ 3 + 6 * x ^ 4) * E ^ 2 +
        (32 + 8 * x - 16 * x ^ 2 - 10 * x ^ 3 + 6 * x ^ 4) * E ^ 3 +
        (-8 + 14 * x ^ 2 - 10 * x ^ 3 + 2 * x ^ 4) * E ^ 4 := by
    rw [hE1, hE2, hE3, hE4]
    ring
  rw [← hsum_eq]
  refine htot.nonneg fun n => ?_
  have hterm_eq :
      (if n = 0 then (-8 : ℝ) else if n = 1 then -8 else if n = 2 then -4 else 0) * x ^ n /
          (n.factorial : ℝ) +
        (32 * (fallingReal n 0 * 1 ^ (n - 0) * x ^ n / (n.factorial : ℝ)) +
          24 * (fallingReal n 1 * 1 ^ (n - 1) * x ^ n / (n.factorial : ℝ)) +
          16 * (fallingReal n 2 * 1 ^ (n - 2) * x ^ n / (n.factorial : ℝ)) +
          10 * (fallingReal n 3 * 1 ^ (n - 3) * x ^ n / (n.factorial : ℝ)) +
          2 * (fallingReal n 4 * 1 ^ (n - 4) * x ^ n / (n.factorial : ℝ))) +
        (-48 * (fallingReal n 0 * 2 ^ (n - 0) * x ^ n / (n.factorial : ℝ)) +
          -24 * (fallingReal n 1 * 2 ^ (n - 1) * x ^ n / (n.factorial : ℝ)) +
          -12 * (fallingReal n 2 * 2 ^ (n - 2) * x ^ n / (n.factorial : ℝ)) +
          10 * (fallingReal n 3 * 2 ^ (n - 3) * x ^ n / (n.factorial : ℝ)) +
          6 * (fallingReal n 4 * 2 ^ (n - 4) * x ^ n / (n.factorial : ℝ))) +
        (32 * (fallingReal n 0 * 3 ^ (n - 0) * x ^ n / (n.factorial : ℝ)) +
          8 * (fallingReal n 1 * 3 ^ (n - 1) * x ^ n / (n.factorial : ℝ)) +
          -16 * (fallingReal n 2 * 3 ^ (n - 2) * x ^ n / (n.factorial : ℝ)) +
          -10 * (fallingReal n 3 * 3 ^ (n - 3) * x ^ n / (n.factorial : ℝ)) +
          6 * (fallingReal n 4 * 3 ^ (n - 4) * x ^ n / (n.factorial : ℝ))) +
        (-8 * (fallingReal n 0 * 4 ^ (n - 0) * x ^ n / (n.factorial : ℝ)) +
          14 * (fallingReal n 2 * 4 ^ (n - 2) * x ^ n / (n.factorial : ℝ)) +
          -10 * (fallingReal n 3 * 4 ^ (n - 3) * x ^ n / (n.factorial : ℝ)) +
          2 * (fallingReal n 4 * 4 ^ (n - 4) * x ^ n / (n.factorial : ℝ))) =
      ((if n = 0 then (-8 : ℝ) else if n = 1 then -8 else if n = 2 then -4 else 0) +
        (32 + 24 * fallingReal n 1 + 16 * fallingReal n 2 + 10 * fallingReal n 3 +
          2 * fallingReal n 4) +
        (-48 * (2 : ℝ) ^ n - 24 * fallingReal n 1 * (2 : ℝ) ^ (n - 1) -
          12 * fallingReal n 2 * (2 : ℝ) ^ (n - 2) + 10 * fallingReal n 3 * (2 : ℝ) ^ (n - 3) +
          6 * fallingReal n 4 * (2 : ℝ) ^ (n - 4)) +
        (32 * (3 : ℝ) ^ n + 8 * fallingReal n 1 * (3 : ℝ) ^ (n - 1) -
          16 * fallingReal n 2 * (3 : ℝ) ^ (n - 2) - 10 * fallingReal n 3 * (3 : ℝ) ^ (n - 3) +
          6 * fallingReal n 4 * (3 : ℝ) ^ (n - 4)) +
        (-8 * (4 : ℝ) ^ n + 14 * fallingReal n 2 * (4 : ℝ) ^ (n - 2) -
          10 * fallingReal n 3 * (4 : ℝ) ^ (n - 3) + 2 * fallingReal n 4 * (4 : ℝ) ^ (n - 4))) *
        (x ^ n / (n.factorial : ℝ)) := by
    simp only [fallingReal_zero, one_pow, Nat.sub_zero]
    ring
  rw [hterm_eq]
  exact mul_nonneg (dkw_taylor_term_nonneg n) (by positivity)

private lemma dkw_denom_pos {x : ℝ} (hx : 0 < x) : 0 < (x - 1) * Real.exp x + 1 := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  have h1 : 1 - x < Real.exp (-x) := by linarith
  have h2 : (1 - x) * Real.exp x < Real.exp (-x) * Real.exp x :=
    mul_lt_mul_of_pos_right h1 (Real.exp_pos x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma dkw_one_var_ineq {x : ℝ} (hx : 0 < x) :
    let d := (x - 1) * Real.exp x + 1
    let lam := x * (Real.exp x - 1) ^ 2 / (4 * d)
    x ^ 2 / 8 ≤ x ^ 3 * Real.exp x / (4 * d) - Real.log (1 + lam) := by
  let d : ℝ → ℝ := fun u => (u - 1) * Real.exp u + 1
  let Nr : ℝ → ℝ := fun u => u ^ 2 * ((u + 1) * Real.exp u - 1)
  let Nl : ℝ → ℝ := fun u => 4 * d u + u * (Real.exp u - 1) ^ 2
  let h : ℝ → ℝ := fun u =>
    if u = 0 then 0 else Nr u / (8 * d u) - Real.log (Nl u / (4 * d u))
  have hd_pos : ∀ u : ℝ, 0 < u → 0 < d u := fun u hu => dkw_denom_pos hu
  have hNl_pos : ∀ u : ℝ, 0 < u → 0 < Nl u := fun u hu => by
    have := hd_pos u hu
    dsimp only [Nl]
    positivity
  have hHasDeriv : ∀ u : ℝ, 0 < u →
      HasDerivAt h
        (((-8 - 8 * u - 2 * u ^ 2) +
          (32 + 24 * u + 16 * u ^ 2 + 10 * u ^ 3 + 2 * u ^ 4) * Real.exp u +
          (-48 - 24 * u - 12 * u ^ 2 + 10 * u ^ 3 + 6 * u ^ 4) * (Real.exp u) ^ 2 +
          (32 + 8 * u - 16 * u ^ 2 - 10 * u ^ 3 + 6 * u ^ 4) * (Real.exp u) ^ 3 +
          (-8 + 14 * u ^ 2 - 10 * u ^ 3 + 2 * u ^ 4) * (Real.exp u) ^ 4) /
          (8 * (d u) ^ 2 * Nl u)) u := by
    intro u hu0
    have hdu : 0 < d u := hd_pos u hu0
    have hNlu : 0 < Nl u := hNl_pos u hu0
    have hEq : h =ᶠ[nhds u] fun v => Nr v / (8 * d v) - Real.log (Nl v / (4 * d v)) := by
      filter_upwards [eventually_ne_nhds hu0.ne'] with v hv
      simp [h, hv]
    have hd_deriv : HasDerivAt d (u * Real.exp u) u := by
      have hsub : HasDerivAt (fun v : ℝ => v - 1) 1 u := by
        have h1 : HasDerivAt (fun v : ℝ => v - 1) (1 - 0) u :=
          (hasDerivAt_id u).sub (hasDerivAt_const u (1 : ℝ))
        rwa [sub_zero] at h1
      have h1 : HasDerivAt (fun v : ℝ => (v - 1) * Real.exp v + 1)
          (1 * Real.exp u + (u - 1) * Real.exp u + 0) u :=
        (hsub.mul (Real.hasDerivAt_exp u)).add (hasDerivAt_const u (1 : ℝ))
      convert h1 using 1; ring
    have hNr_deriv : HasDerivAt Nr
        (2 * u * ((u + 1) * Real.exp u - 1) + u ^ 2 * ((u + 2) * Real.exp u)) u := by
      have hadd : HasDerivAt (fun v : ℝ => v + 1) 1 u := by
        have h1 : HasDerivAt (fun v : ℝ => v + 1) (1 + 0) u :=
          (hasDerivAt_id u).add (hasDerivAt_const u (1 : ℝ))
        rwa [add_zero] at h1
      have hinner : HasDerivAt (fun v : ℝ => (v + 1) * Real.exp v - 1)
          (1 * Real.exp u + (u + 1) * Real.exp u - 0) u :=
        (hadd.mul (Real.hasDerivAt_exp u)).sub (hasDerivAt_const u (1 : ℝ))
      have h1 := (hasDerivAt_pow 2 u).mul hinner
      convert h1 using 1; ring
    have hNl_deriv : HasDerivAt Nl
        (4 * (u * Real.exp u) + (Real.exp u - 1) ^ 2 +
          u * (2 * (Real.exp u - 1) * Real.exp u)) u := by
      have hexp1 : HasDerivAt (fun v : ℝ => Real.exp v - 1) (Real.exp u) u := by
        have h1 : HasDerivAt (fun v : ℝ => Real.exp v - 1) (Real.exp u - 0) u :=
          (Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ))
        rwa [sub_zero] at h1
      have hsq : HasDerivAt (fun v : ℝ => (Real.exp v - 1) ^ 2)
          (2 * (Real.exp u - 1) * Real.exp u) u := by
        have h1 : HasDerivAt (fun v : ℝ => (Real.exp v - 1) ^ 2)
            ((2 : ℕ) * (Real.exp u - 1) ^ (2 - 1) * Real.exp u) u := hexp1.pow 2
        convert h1 using 1; norm_num
      have h1 : HasDerivAt (fun v : ℝ => 4 * d v + v * (Real.exp v - 1) ^ 2)
          (4 * (u * Real.exp u) +
            (1 * (Real.exp u - 1) ^ 2 + u * (2 * (Real.exp u - 1) * Real.exp u))) u :=
        (hd_deriv.const_mul 4).add ((hasDerivAt_id u).mul hsq)
      convert h1 using 1; ring
    have hterm1 : HasDerivAt (fun v => Nr v / (8 * d v))
        (((2 * u * ((u + 1) * Real.exp u - 1) + u ^ 2 * ((u + 2) * Real.exp u)) * (8 * d u) -
          Nr u * (8 * (u * Real.exp u))) / (8 * d u) ^ 2) u :=
      hNr_deriv.div (hd_deriv.const_mul 8) (by positivity)
    have hquot : HasDerivAt (fun v => Nl v / (4 * d v))
        (((4 * (u * Real.exp u) + (Real.exp u - 1) ^ 2 +
          u * (2 * (Real.exp u - 1) * Real.exp u)) * (4 * d u) -
          Nl u * (4 * (u * Real.exp u))) / (4 * d u) ^ 2) u :=
      hNl_deriv.div (hd_deriv.const_mul 4) (by positivity)
    have hlog := hquot.log (div_pos hNlu (by positivity)).ne'
    have hh := (hterm1.sub hlog).congr_of_eventuallyEq hEq
    convert hh using 1
    have hdne : d u ≠ 0 := hdu.ne'
    have hNlne : Nl u ≠ 0 := hNlu.ne'
    field_simp [hdne, hNlne]
    dsimp only [d, Nr, Nl]
    ring
  have hlim : Filter.Tendsto h (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hEq : h =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun u => Nr u / (8 * d u) - Real.log (Nl u / (4 * d u)) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [h, ne_of_gt hu]
    rw [Filter.tendsto_congr' hEq]
    have hd_lb : ∀ u : ℝ, 0 < u → u ^ 2 / 2 ≤ d u := by
      intro u hu
      have hdiff : ∀ v : ℝ, HasDerivAt (fun t => d t - t ^ 2 / 2) (v * (Real.exp v - 1)) v := by
        intro v
        have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 v := by
          have h1 : HasDerivAt (fun t : ℝ => t - 1) (1 - 0) v :=
            (hasDerivAt_id v).sub (hasDerivAt_const v (1 : ℝ))
          rwa [sub_zero] at h1
        have h0 : HasDerivAt d (v * Real.exp v) v := by
          have h1 : HasDerivAt (fun t : ℝ => (t - 1) * Real.exp t + 1)
              (1 * Real.exp v + (v - 1) * Real.exp v + 0) v :=
            (hsub.mul (Real.hasDerivAt_exp v)).add (hasDerivAt_const v (1 : ℝ))
          convert h1 using 1; ring
        have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) v v := by
          convert (hasDerivAt_pow 2 v).div_const 2 using 1; ring
        convert h0.sub h2 using 1; ring
      have hmono : MonotoneOn (fun t => d t - t ^ 2 / 2) (Set.Icc 0 u) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
          (fun v _ => (hdiff v).continuousAt.continuousWithinAt)
          (fun v _ => (hdiff v).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hdiff v).deriv]
            have hv0 : 0 ≤ v := (interior_subset hv).1
            exact mul_nonneg hv0 (sub_nonneg.mpr (Real.one_le_exp hv0)))
      have h0le := hmono ⟨le_rfl, hu.le⟩ ⟨hu.le, le_rfl⟩ hu.le
      simp [d] at h0le
      linarith
    have hexp_ub : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → Real.exp u - 1 ≤ Real.exp 1 * u := by
      intro u hu0 hu1
      have hdiff : ∀ v : ℝ, HasDerivAt (fun t => Real.exp 1 * t - (Real.exp t - 1))
          (Real.exp 1 - Real.exp v) v := fun v => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp 1 * t) (Real.exp 1) v := by
          simpa using (hasDerivAt_id v).const_mul (Real.exp 1)
        have h2 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp v) v := by
          have := (Real.hasDerivAt_exp v).sub (hasDerivAt_const v (1 : ℝ))
          convert this using 1; ring
        exact h1.sub h2
      have hmono : MonotoneOn (fun t => Real.exp 1 * t - (Real.exp t - 1)) (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun v _ => (hdiff v).continuousAt.continuousWithinAt)
          (fun v _ => (hdiff v).differentiableAt.differentiableWithinAt)
          (fun v hv => by
            rw [(hdiff v).deriv]
            exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset hv).2))
      have h0le := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
      simp at h0le
      linarith
    have hNr_ub : ∀ u : ℝ, 0 < u → u ≤ 1 → |Nr u / (8 * d u)| ≤ Real.exp 1 * u := by
      intro u hu hu1
      have hdu := hd_lb u hu
      have hdu_pos := hd_pos u hu
      have hNr_nn : 0 ≤ Nr u := by
        dsimp only [Nr]
        have : 1 ≤ (u + 1) * Real.exp u := by nlinarith [Real.one_le_exp hu.le]
        positivity
      rw [abs_of_nonneg (div_nonneg hNr_nn (by positivity)), div_le_iff₀ (by positivity)]
      have heu : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu1
      have hexp := hexp_ub u hu.le hu1
      have h1 : (u + 1) * Real.exp u - 1 ≤ 2 * Real.exp 1 * u := by nlinarith
      have h2 : u ^ 2 * ((u + 1) * Real.exp u - 1) ≤ 2 * Real.exp 1 * u ^ 3 := by
        nlinarith [sq_nonneg u]
      have h3 : 2 * Real.exp 1 * u ^ 3 ≤ Real.exp 1 * u * (8 * d u) := by
        have hmu : 0 < Real.exp 1 * u := mul_pos (Real.exp_pos 1) hu
        nlinarith [hdu, hmu]
      exact h2.trans h3
    have h1 : Filter.Tendsto (fun u => Nr u / (8 * d u)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlin : Filter.Tendsto (fun u : ℝ => Real.exp 1 * u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun u : ℝ => Real.exp 1 * u) := by fun_prop
        have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
        rwa [mul_zero] at ht
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hu1
      rw [Real.norm_eq_abs]
      exact hNr_ub u hu (le_of_lt hu1)
    have hlam_ub : ∀ u : ℝ, 0 < u → u ≤ 1 →
        |u * (Real.exp u - 1) ^ 2 / (4 * d u)| ≤ (Real.exp 1) ^ 2 * u := by
      intro u hu hu1
      have hdu := hd_lb u hu
      have hdu_pos := hd_pos u hu
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      have hexp := hexp_ub u hu.le hu1
      have hsq : (Real.exp u - 1) ^ 2 ≤ (Real.exp 1 * u) ^ 2 := by
        have h0 : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu.le)
        nlinarith
      nlinarith [sq_nonneg (Real.exp 1), sq_nonneg u]
    have hlam_lim : Filter.Tendsto (fun u => u * (Real.exp u - 1) ^ 2 / (4 * d u))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hlin : Filter.Tendsto (fun u : ℝ => (Real.exp 1) ^ 2 * u)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hc : Continuous (fun u : ℝ => (Real.exp 1) ^ 2 * u) := by fun_prop
        have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (hc.tendsto 0)
        rwa [mul_zero] at ht
      refine squeeze_zero_norm' ?_ hlin
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with u hu hu1
      rw [Real.norm_eq_abs]
      exact hlam_ub u hu (le_of_lt hu1)
    have h2 : Filter.Tendsto (fun u => Real.log (Nl u / (4 * d u)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hEq2 : (fun u => Real.log (Nl u / (4 * d u))) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          fun u => Real.log (1 + u * (Real.exp u - 1) ^ 2 / (4 * d u)) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hdne : d u ≠ 0 := (hd_pos u hu).ne'
        congr 1
        dsimp only [Nl]
        field_simp [hdne]
      rw [Filter.tendsto_congr' hEq2]
      have hadd := hlam_lim.const_add 1
      rw [add_zero] at hadd
      have hcomp : Filter.Tendsto
          (fun u => Real.log (1 + u * (Real.exp u - 1) ^ 2 / (4 * d u)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
      rwa [Real.log_one] at hcomp
    simpa using h1.sub h2
  have hmono : MonotoneOn h (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu => (hHasDeriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hHasDeriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        have hu0 : 0 < u := interior_subset hu
        rw [(hHasDeriv u hu0).deriv]
        have hdu := hd_pos u hu0
        have hNlu := hNl_pos u hu0
        exact div_nonneg (dkw_deriv_num_nonneg hu0.le) (by positivity))
  have hhx : 0 ≤ h x := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds hx)] with u hu hux
    exact hmono hu hx hux.le
  simp only [h, hx.ne', ↓reduceIte] at hhx
  have hdu := hd_pos x hx
  have h1lam : 1 + x * (Real.exp x - 1) ^ 2 / (4 * d x) = Nl x / (4 * d x) := by
    have hdne : 4 * d x ≠ 0 := by positivity
    dsimp only [Nl]
    field_simp [hdne]
  have hsub : x ^ 3 * Real.exp x / (4 * d x) - x ^ 2 / 8 = Nr x / (8 * d x) := by
    have hdne : d x ≠ 0 := hdu.ne'
    field_simp [hdne]
    dsimp only [Nr, d]
    ring
  dsimp only
  change x ^ 2 / 8 ≤ x ^ 3 * Real.exp x / (4 * d x) -
    Real.log (1 + x * (Real.exp x - 1) ^ 2 / (4 * d x))
  rw [h1lam]
  linarith

private lemma log_one_add_gt_pade {t : ℝ} (ht : 0 < t) :
    2 * t / (2 + t) < Real.log (1 + t) := by
  let g : ℝ → ℝ := fun u => Real.log (1 + u) - 2 * u / (2 + u)
  have hg_deriv : ∀ u : ℝ, 0 < u → HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := by
    intro u hu
    have h1 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
      have hlin : HasDerivAt (fun v : ℝ => 1 + v) (0 + 1) u :=
        (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
      convert hlin.log (by linarith) using 1; ring
    have h2 : HasDerivAt (fun v => 2 * v / (2 + v)) (4 / (2 + u) ^ 2) u := by
      have hnum : HasDerivAt (fun v : ℝ => 2 * v) (2 * 1) u := (hasDerivAt_id u).const_mul 2
      have hden : HasDerivAt (fun v : ℝ => 2 + v) (0 + 1) u :=
        (hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)
      have hd : HasDerivAt (fun v : ℝ => 2 * v / (2 + v))
          ((2 * 1 * (2 + u) - 2 * u * (0 + 1)) / (2 + u) ^ 2) u :=
        hnum.div hden (by linarith)
      convert hd using 1; ring
    convert h1.sub h2 using 1
    field_simp [show (1 + u) ≠ 0 by linarith, show (2 + u) ≠ 0 by linarith]
    ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · intro u hu
      have hu0 : 0 ≤ u := hu
      have hc1 : ContinuousAt (fun v : ℝ => Real.log (1 + v)) u :=
        ContinuousAt.log (by fun_prop) (by linarith)
      have hc2 : ContinuousAt (fun v : ℝ => 2 * v / (2 + v)) u :=
        (by fun_prop : ContinuousAt (fun v : ℝ => 2 * v) u).div (by fun_prop) (by linarith)
      exact (hc1.sub hc2).continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hg_deriv u hu).deriv]
      have hu0 : 0 < u := hu
      positivity
  have h0 : g 0 < g t := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt ht) ht
  simp [g] at h0
  linarith

private lemma dkw_martingale_exponent_ge {ε p0 : ℝ} (hε : 0 < ε) (hp0 : 0 < p0) :
    let x := 4 * ε
    let tstar := Real.exp x - 1
    let d := (x - 1) * Real.exp x + 1
    let lam := x * tstar ^ 2 / (4 * d)
    2 * ε ^ 2 ≤ (p0 + ε) * Real.log (1 + lam / p0) - Real.log (1 + lam) := by
  intro x tstar d lam
  have hx : 0 < x := by positivity
  have htstar : 0 < tstar := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hd : 0 < d := dkw_denom_pos hx
  have hlam : 0 < lam := by positivity
  let ψ : ℝ → ℝ := fun t => ((1 + t) * Real.log (1 + t) - t) / t ^ 2
  let g : ℝ → ℝ := fun t => (lam / t + ε) * Real.log (1 + t) - Real.log (1 + lam)
  have hψ_tstar : ψ tstar = ε / lam := by
    have h1t : 1 + tstar = Real.exp x := by ring
    have hlog : Real.log (1 + tstar) = x := by rw [h1t, Real.log_exp]
    have hnum : (1 + tstar) * Real.log (1 + tstar) - tstar = d := by
      rw [hlog, h1t]; dsimp only [d, tstar]; ring
    dsimp only [ψ, lam]
    rw [hnum]
    field_simp [htstar.ne', hd.ne', hx.ne']
    dsimp only [x]
    ring
  have hψ_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt ψ ((2 * t - (2 + t) * Real.log (1 + t)) / t ^ 3) t := by
    intro t ht0
    have hlin : HasDerivAt (fun u : ℝ => 1 + u) (0 + 1) t :=
      (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    have hlogd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      convert hlin.log (by linarith) using 1; ring
    have hnum_d : HasDerivAt (fun u : ℝ => (1 + u) * Real.log (1 + u) - u)
        (Real.log (1 + t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => (1 + u) * Real.log (1 + u) - u)
          (((0 + 1) * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) - 1) t :=
        (hlin.mul hlogd).sub (hasDerivAt_id t)
      convert h1 using 1
      field_simp [show (1 + t) ≠ 0 by linarith]
      ring
    convert hnum_d.div (hasDerivAt_pow 2 t) (by positivity) using 1
    field_simp [ht0.ne']
    ring
  have hψ_anti : StrictAntiOn ψ (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun t ht => (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Ioi] at ht
        have ht0 : 0 < t := ht
        rw [(hψ_deriv t ht0).deriv]
        refine div_neg_of_neg_of_pos ?_ (by positivity)
        have hpade := log_one_add_gt_pade ht0
        have hmul := (div_lt_iff₀ (show (0 : ℝ) < 2 + t by linarith)).mp hpade
        linarith)
  have hg_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (lam * (ψ tstar - ψ t) / (1 + t)) t := by
    intro t ht0
    have hlogd : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun u : ℝ => 1 + u) (0 + 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
      convert hlin.log (by linarith) using 1; ring
    have hcoef : HasDerivAt (fun u : ℝ => lam / u + ε) (-lam / t ^ 2) t := by
      have hd : HasDerivAt (fun u : ℝ => lam / u) ((0 * t - lam * 1) / t ^ 2) t :=
        (hasDerivAt_const t lam).div (hasDerivAt_id t) ht0.ne'
      have ha : HasDerivAt (fun u : ℝ => lam / u + ε) (((0 * t - lam * 1) / t ^ 2) + 0) t :=
        hd.add (hasDerivAt_const t ε)
      convert ha using 1; ring
    have hprod := (hcoef.mul hlogd).sub (hasDerivAt_const t (Real.log (1 + lam)))
    convert hprod using 1
    rw [hψ_tstar]
    dsimp only [ψ]
    field_simp [ht0.ne', show (1 + t) ≠ 0 by linarith, hlam.ne']
    ring
  have hg_min : ∀ t : ℝ, 0 < t → g tstar ≤ g t := by
    intro t ht
    rcases lt_trichotomy t tstar with hlt | rfl | hgt
    · have hanti : AntitoneOn g (Set.Icc t tstar) :=
        antitoneOn_of_deriv_nonpos (convex_Icc t tstar)
          (fun u hu => (hg_deriv u (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hg_deriv u (lt_of_lt_of_le ht (interior_subset hu).1)).differentiableAt
            |>.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            have hu0 : 0 < u := lt_trans ht hu.1
            rw [(hg_deriv u hu0).deriv]
            have hψgt : ψ tstar < ψ u := hψ_anti hu0 htstar hu.2
            exact div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith)) (by linarith))
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
    · exact le_rfl
    · have hmono : MonotoneOn g (Set.Icc tstar t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc tstar t)
          (fun u hu => (hg_deriv u (lt_of_lt_of_le htstar hu.1)).continuousAt.continuousWithinAt)
          (fun u hu => (hg_deriv u (lt_of_lt_of_le htstar (interior_subset hu).1)).differentiableAt
            |>.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Icc] at hu
            have hu0 : 0 < u := lt_trans htstar hu.1
            rw [(hg_deriv u hu0).deriv]
            have hψlt : ψ u < ψ tstar := hψ_anti htstar hu0 hu.1
            exact div_nonneg (mul_nonneg hlam.le (by linarith)) (by linarith))
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt.le
  have hgt : g tstar ≤ (p0 + ε) * Real.log (1 + lam / p0) - Real.log (1 + lam) := by
    have ht : 0 < lam / p0 := by positivity
    have h1 := hg_min (lam / p0) ht
    dsimp only [g] at h1
    rw [div_div_cancel₀ hlam.ne'] at h1
    exact h1
  refine le_trans ?_ hgt
  have hone := dkw_one_var_ineq hx
  have h1t : 1 + tstar = Real.exp x := by ring
  have hlog : Real.log (1 + tstar) = x := by rw [h1t, Real.log_exp]
  have hgtstar_eq : g tstar = x ^ 3 * Real.exp x / (4 * d) - Real.log (1 + lam) := by
    dsimp only [g, lam]
    rw [hlog]
    field_simp [hd.ne', htstar.ne']
    dsimp only [x, d, tstar]
    ring
  rw [hgtstar_eq]
  have hx2 : 2 * ε ^ 2 = x ^ 2 / 8 := by dsimp only [x]; ring
  rw [hx2]
  exact hone

/-- One-sided tight DKW inequality on `Fin N` via an exact discrete reverse martingale. -/
private lemma dkw_one_sided {N m : ℕ} (hm : 0 < m) (p : PMF (Fin N)) {ε : ℝ}
    (hε0 : 0 < ε) :
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      {ω : Fin m → Fin N | ∃ i : Fin N,
        ε < (∑ j ∈ Finset.Iic i, empiricalProb ω j) - ∑ j ∈ Finset.Iic i, (p j).toReal}).toReal ≤
      Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  classical
  have hNpos : 0 < N := by
    obtain ⟨j, _⟩ := p.support_nonempty
    exact Nat.pos_of_ne_zero (Fin.pos j |> Nat.ne_of_gt)
  let F : Fin N → ℝ := fun i => ∑ j ∈ Finset.Iic i, (p j).toReal
  have hF_nonneg : ∀ i, 0 ≤ F i := fun i => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hF_mono : Monotone F := fun i j hij =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Iic_subset_Iic.mpr hij)
      fun _ _ _ => ENNReal.toReal_nonneg
  let ilast : Fin N := ⟨N - 1, Nat.sub_lt hNpos one_pos⟩
  have hF_last : 0 < F ilast := by
    have hIic : Finset.Iic ilast = Finset.univ := by
      ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def, ilast]; omega
    dsimp only [F]
    rw [hIic, Cslib.Probability.PMF.sum_toReal p]
    norm_num
  let posSet : Finset (Fin N) := Finset.univ.filter fun i => 0 < F i
  have hpos_ne : posSet.Nonempty :=
    ⟨ilast, Finset.mem_filter.mpr ⟨Finset.mem_univ ilast, hF_last⟩⟩
  let i0 : Fin N := posSet.min' hpos_ne
  have hi0_pos : 0 < F i0 := (Finset.mem_filter.mp (Finset.min'_mem posSet hpos_ne)).2
  have hi0_min : ∀ i : Fin N, 0 < F i → i0 ≤ i := fun i hi =>
    Finset.min'_le posSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  let x : ℝ := 4 * ε
  let tstar : ℝ := Real.exp x - 1
  let d : ℝ := (x - 1) * Real.exp x + 1
  let lam : ℝ := x * tstar ^ 2 / (4 * d)
  have hx : 0 < x := by positivity
  have htstar : 0 < tstar := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  have hd : 0 < d := dkw_denom_pos hx
  have hlam : 0 < lam := by positivity
  let cnt : (Fin m → Fin N) → Fin N → ℕ :=
    fun ω i => #(Finset.univ.filter fun r : Fin m => ω r ≤ i)
  have hFhat : ∀ (ω : Fin m → Fin N) (i : Fin N),
      ∑ j ∈ Finset.Iic i, empiricalProb ω j = (cnt ω i : ℝ) / (m : ℝ) := by
    intro ω i
    simp only [empiricalProb, ← Finset.sum_div]
    congr 1
    rw [← Nat.cast_sum]
    congr 1
    have h := Finset.card_eq_sum_card_fiberwise (f := ω)
      (s := Finset.univ.filter fun r : Fin m => ω r ≤ i) (t := Finset.Iic i)
      (fun r hr => Finset.mem_Iic.mpr (Finset.mem_filter.mp hr).2)
    dsimp only [cnt]
    rw [h]
    refine Finset.sum_congr rfl fun j hj => ?_
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hj ⊢
    exact ⟨fun hEq => ⟨hEq ▸ hj, hEq⟩, fun ⟨_, hEq⟩ => hEq⟩
  let Z : (Fin m → Fin N) → Fin N → ℝ :=
    fun ω i => (1 + lam / F i) ^ cnt ω i / (1 + lam) ^ m
  have hZ_nonneg : ∀ ω i, i0 ≤ i → 0 ≤ Z ω i := fun ω i hi => by
    have hFi : 0 < F i := lt_of_lt_of_le hi0_pos (hF_mono hi)
    dsimp only [Z]
    positivity
  let B : ℝ := Real.exp (2 * (m : ℝ) * ε ^ 2)
  have hB_pos : 0 < B := Real.exp_pos _
  let A : Fin N → Finset (Fin m → Fin N) := fun i =>
    Finset.univ.filter fun ω => B ≤ Z ω i ∧ ∀ j : Fin N, i < j → Z ω j < B
  let P : (Fin m → Fin N) → ℝ := fun ω => ((Cslib.Probability.PMF.iid p m) ω).toReal
  have hP_eq : ∀ ω, P ω = ∏ r : Fin m, (p (ω r)).toReal := fun ω => by
    simp [P, Cslib.Probability.PMF.iid_apply, ENNReal.toReal_prod]
  have hP_nonneg : ∀ ω, 0 ≤ P ω := fun ω => ENNReal.toReal_nonneg
  have hbad_sub : ∀ ω : Fin m → Fin N, 0 < P ω →
      (∃ i : Fin N, ε < (∑ j ∈ Finset.Iic i, empiricalProb ω j) - F i) →
      ∃ i ∈ Finset.Ici i0, ω ∈ A i := by
    intro ω hP ⟨i, hi⟩
    have hFi_pos : 0 < F i := by
      by_contra hle
      push Not at hle
      have hFi0 : F i = 0 := le_antisymm hle (hF_nonneg i)
      have hp0 : ∀ j ≤ i, (p j).toReal = 0 := fun j hj => by
        have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => ENNReal.toReal_nonneg).mp hFi0
        exact hsum j (Finset.mem_Iic.mpr hj)
      have hcnt0 : cnt ω i = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro r _ hle_r
        have hpr0 : (p (ω r)).toReal = 0 := hp0 (ω r) hle_r
        have hP0 : P ω = 0 := by
          rw [hP_eq]
          exact Finset.prod_eq_zero (Finset.mem_univ r) hpr0
        linarith
      rw [hFhat, hcnt0, Nat.cast_zero, zero_div, hFi0, sub_zero] at hi
      linarith
    have hi_ge : i0 ≤ i := hi0_min i hFi_pos
    have hZ_ge : B ≤ Z ω i := by
      rw [hFhat] at hi
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hbase_gt1 : 1 < 1 + lam / F i := by
        have : 0 < lam / F i := div_pos hlam hFi_pos
        linarith
      have hlog_pos : 0 < Real.log (1 + lam / F i) := Real.log_pos hbase_gt1
      have hZ_pos : 0 < Z ω i := by dsimp only [Z]; positivity
      rw [← Real.log_le_log_iff hB_pos hZ_pos, Real.log_exp]
      have hlogZ : Real.log (Z ω i) =
          (m : ℝ) * (((cnt ω i : ℝ) / (m : ℝ)) * Real.log (1 + lam / F i) -
            Real.log (1 + lam)) := by
        dsimp only [Z]
        rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        field_simp [hm_pos.ne']
      rw [hlogZ]
      have h1 : (F i + ε) * Real.log (1 + lam / F i) - Real.log (1 + lam) ≤
          ((cnt ω i : ℝ) / (m : ℝ)) * Real.log (1 + lam / F i) - Real.log (1 + lam) := by
        gcongr; linarith
      have h2 := dkw_martingale_exponent_ge hε0 hFi_pos
      have h3 : 2 * ε ^ 2 ≤ ((cnt ω i : ℝ) / (m : ℝ)) * Real.log (1 + lam / F i) -
          Real.log (1 + lam) := le_trans h2 h1
      nlinarith
    let hitSet : Finset (Fin N) := (Finset.Ici i0).filter fun j => B ≤ Z ω j
    have hhit_ne : hitSet.Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ici.mpr hi_ge, hZ_ge⟩⟩
    let jmax : Fin N := hitSet.max' hhit_ne
    have hjmax_mem := Finset.mem_filter.mp (Finset.max'_mem hitSet hhit_ne)
    refine ⟨jmax, hjmax_mem.1, Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hjmax_mem.2, ?_⟩⟩
    intro j hj
    by_contra hnot
    push Not at hnot
    have hj_in : j ∈ hitSet := Finset.mem_filter.mpr
      ⟨Finset.mem_Ici.mpr (le_trans (Finset.mem_Ici.mp hjmax_mem.1) hj.le), hnot⟩
    exact absurd (Finset.le_max' hitSet j hj_in) (not_le.mpr hj)
  have hdisj : Set.PairwiseDisjoint (Finset.Ici i0 : Set (Fin N)) A := by
    intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ω hiω hjω
    have hiA := (Finset.mem_filter.mp hiω).2
    have hjA := (Finset.mem_filter.mp hjω).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd (hiA.2 j hlt) (not_lt.mpr hjA.1)
    · exact absurd (hjA.2 i hgt) (not_lt.mpr hiA.1)
  have hmart : ∀ i ∈ Finset.Ici i0,
      ∑ ω ∈ A i, P ω * Z ω i = ∑ ω ∈ A i, P ω * Z ω i0 := by
    intro i hi
    have hi_ge : i0 ≤ i := Finset.mem_Ici.mp hi
    have hFi : 0 < F i := lt_of_lt_of_le hi0_pos (hF_mono hi_ge)
    let hiMap : (Fin m → Fin N) → (Fin m → Option (Fin N)) :=
      fun ω r => if ω r ≤ i then none else some (ω r)
    have hcnt_dep : ∀ ω₁ ω₂, hiMap ω₁ = hiMap ω₂ → ∀ j : Fin N, i ≤ j → cnt ω₁ j = cnt ω₂ j := by
      intro ω₁ ω₂ hEq j hij
      dsimp only [cnt]
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hr := congrFun hEq r
      dsimp only [hiMap] at hr
      by_cases h1 : ω₁ r ≤ i <;> by_cases h2 : ω₂ r ≤ i <;>
        simp only [h1, h2, ↓reduceIte] at hr
      · exact ⟨fun _ => le_trans h2 hij, fun _ => le_trans h1 hij⟩
      · cases hr
      · cases hr
      · rw [Option.some.inj hr]
    have hA_dep : ∀ ω₁ ω₂, hiMap ω₁ = hiMap ω₂ → (ω₁ ∈ A i ↔ ω₂ ∈ A i) := by
      intro ω₁ ω₂ hEq
      have hZeq : ∀ j, i ≤ j → Z ω₁ j = Z ω₂ j := fun j hij => by
        dsimp only [Z]; rw [hcnt_dep ω₁ ω₂ hEq j hij]
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hZeq i le_rfl]
      constructor <;> intro ⟨h1, h2⟩ <;> refine ⟨h1, fun j hj => ?_⟩
      · rw [← hZeq j hj.le]; exact h2 j hj
      · rw [hZeq j hj.le]; exact h2 j hj
    let img := (A i).image hiMap
    have hpart : ∀ f : (Fin m → Fin N) → ℝ,
        ∑ ω ∈ A i, f ω = ∑ y ∈ img, ∑ ω ∈ Finset.univ.filter (fun ω => hiMap ω = y), f ω := by
      intro f
      symm
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω
        simp only [Finset.mem_biUnion, img, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨y, ⟨ω', hω', rfl⟩, hEq⟩
          exact (hA_dep ω' ω hEq.symm).mp hω'
        · intro hω; exact ⟨hiMap ω, ⟨ω, hω, rfl⟩, rfl⟩
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ω h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart (fun ω => P ω * Z ω i), hpart (fun ω => P ω * Z ω i0)]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hy
    let y := hiMap ω₀
    -- Indicator-extended product-sum formula on the fiber {ω | hiMap ω = y}
    have hfiber : ∀ (w : Fin N → ℝ),
        ∑ ω ∈ Finset.univ.filter (fun ω => hiMap ω = y),
          (∏ r : Fin m, (p (ω r)).toReal * (if ω r ≤ i then w (ω r) else 1)) =
        ∏ r : Fin m,
          (if y r = none then ∑ j ∈ Finset.Iic i, (p j).toReal * w j
            else (p (ω₀ r)).toReal) := by
      intro w
      let term : Fin m → Fin N → ℝ := fun r a =>
        if y r = none then (if a ≤ i then (p a).toReal * w a else 0)
        else (if a = ω₀ r then (p a).toReal else 0)
      have hmatch : ∀ ω : Fin m → Fin N,
          hiMap ω = y ↔ ∀ r : Fin m, (y r = none ∧ ω r ≤ i) ∨ (y r ≠ none ∧ ω r = ω₀ r) := by
        intro ω
        constructor
        · intro hEq r
          have hr := congrFun hEq r
          dsimp only [hiMap, y] at hr ⊢
          by_cases h0 : ω₀ r ≤ i
          · simp only [h0, ↓reduceIte] at hr ⊢
            left
            refine ⟨trivial, ?_⟩
            by_contra hnot
            simp only [hnot, ↓reduceIte] at hr
            cases hr
          · simp only [h0, ↓reduceIte] at hr ⊢
            right
            refine ⟨by simp, ?_⟩
            by_cases h1 : ω r ≤ i
            · simp only [h1, ↓reduceIte] at hr; cases hr
            · simp only [h1, ↓reduceIte] at hr
              exact Option.some.inj hr
        · intro hall
          ext r
          rcases hall r with ⟨hyn, hle⟩ | ⟨hyn, hEq⟩
          · rw [hyn]; simp [hiMap, hle]
          · simp [hiMap, y, hEq]
      have hon : ∀ ω ∈ Finset.univ.filter (fun ω => hiMap ω = y),
          (∏ r : Fin m, (p (ω r)).toReal * (if ω r ≤ i then w (ω r) else 1)) =
          ∏ r : Fin m, term r (ω r) := by
        intro ω hω
        have hEq := (hmatch ω).mp (Finset.mem_filter.mp hω).2
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [term]
        rcases hEq r with ⟨hyn, hle⟩ | ⟨hyn, hEqr⟩
        · simp [hyn, hle]
        · have hnotle : ¬ ω₀ r ≤ i := by
            intro hle; apply hyn; simp [y, hiMap, hle]
          simp [hyn, hEqr, hnotle]
      rw [Finset.sum_congr rfl hon]
      have hext :
          ∑ ω ∈ Finset.univ.filter (fun ω => hiMap ω = y), (∏ r : Fin m, term r (ω r)) =
          ∑ ω : Fin m → Fin N, ∏ r : Fin m, term r (ω r) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro ω _ hnot
        have hneq : hiMap ω ≠ y := by simpa using hnot
        have hex : ∃ r : Fin m, ¬ ((y r = none ∧ ω r ≤ i) ∨ (y r ≠ none ∧ ω r = ω₀ r)) := by
          by_contra hall
          push Not at hall
          exact hneq ((hmatch ω).mpr hall)
        obtain ⟨r, hr⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
        dsimp only [term]
        by_cases hyn : y r = none
        · have hnotle : ¬ ω r ≤ i := fun hle => hr (Or.inl ⟨hyn, hle⟩)
          simp [hyn, hnotle]
        · have hneqr : ω r ≠ ω₀ r := fun hEq => hr (Or.inr ⟨hyn, hEq⟩)
          simp [hyn, hneqr]
      rw [hext, ← Fintype.prod_sum]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [term]
      by_cases hyn : y r = none
      · simp only [hyn, ↓reduceIte]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp
      · simp only [hyn, ↓reduceIte]
        rw [Finset.sum_ite_eq' Finset.univ (ω₀ r)]
        simp
    have hL : ∑ ω ∈ Finset.univ.filter (fun ω => hiMap ω = y), P ω * Z ω i =
        (∏ r : Fin m, (if y r = none then F i * (1 + lam / F i) else (p (ω₀ r)).toReal)) /
          (1 + lam) ^ m := by
      have hrew : ∀ ω, hiMap ω = y →
          P ω * Z ω i =
          (∏ r : Fin m, (p (ω r)).toReal * (if ω r ≤ i then 1 + lam / F i else 1)) /
            (1 + lam) ^ m := fun ω _ => by
        rw [hP_eq]
        dsimp only [Z]
        rw [mul_div_assoc', Finset.prod_mul_distrib]
        congr 2
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [Finset.sum_congr rfl (fun ω hω => hrew ω (Finset.mem_filter.mp hω).2),
        ← Finset.sum_div, hfiber (fun _ => 1 + lam / F i)]
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      split_ifs
      · rw [← Finset.sum_mul]
      · rfl
    have hR : ∑ ω ∈ Finset.univ.filter (fun ω => hiMap ω = y), P ω * Z ω i0 =
        (∏ r : Fin m,
          (if y r = none then
              ∑ j ∈ Finset.Iic i, (p j).toReal * (if j ≤ i0 then 1 + lam / F i0 else 1)
            else (p (ω₀ r)).toReal)) / (1 + lam) ^ m := by
      have hrew : ∀ ω, hiMap ω = y →
          P ω * Z ω i0 =
          (∏ r : Fin m, (p (ω r)).toReal *
            (if ω r ≤ i then (if ω r ≤ i0 then 1 + lam / F i0 else 1) else 1)) /
            (1 + lam) ^ m := fun ω _ => by
        rw [hP_eq]
        dsimp only [Z]
        rw [mul_div_assoc', Finset.prod_mul_distrib]
        congr 2
        have hite : ∀ r : Fin m,
            (if ω r ≤ i then (if ω r ≤ i0 then 1 + lam / F i0 else 1) else 1) =
            (if ω r ≤ i0 then 1 + lam / F i0 else 1) := fun r => by
          split_ifs with h1 h2 h2
          · rfl
          · rfl
          · exact absurd (le_trans h2 hi_ge) h1
          · rfl
        simp_rw [hite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        dsimp only [cnt]
      rw [Finset.sum_congr rfl (fun ω hω => hrew ω (Finset.mem_filter.mp hω).2),
        ← Finset.sum_div, hfiber (fun j => if j ≤ i0 then 1 + lam / F i0 else 1)]
    rw [hL, hR]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    split_ifs
    · have hsum_eq :
          ∑ j ∈ Finset.Iic i, (p j).toReal * (if j ≤ i0 then 1 + lam / F i0 else 1) =
          F i * (1 + lam / F i) := by
        have hsplit : ∀ j ∈ Finset.Iic i,
            (p j).toReal * (if j ≤ i0 then 1 + lam / F i0 else 1) =
            (p j).toReal + (if j ≤ i0 then (p j).toReal * (lam / F i0) else 0) := fun j _ => by
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        have hfilt : ∑ j ∈ Finset.Iic i, (if j ≤ i0 then (p j).toReal * (lam / F i0) else 0) =
            F i0 * (lam / F i0) := by
          rw [← Finset.sum_filter]
          have hsub : (Finset.Iic i).filter (fun j => j ≤ i0) = Finset.Iic i0 := by
            ext j; simp only [Finset.mem_filter, Finset.mem_Iic]
            exact ⟨fun h => h.2, fun h => ⟨le_trans h hi_ge, h⟩⟩
          rw [hsub, ← Finset.sum_mul]
        rw [hfilt]
        have hFi_def : ∑ j ∈ Finset.Iic i, (p j).toReal = F i := rfl
        rw [hFi_def]
        field_simp [hi0_pos.ne', hFi.ne']
      exact hsum_eq.symm
    · rfl
  have hEZ : ∑ ω : Fin m → Fin N, P ω * Z ω i0 = 1 := by
    have hrew : ∀ ω : Fin m → Fin N,
        P ω * Z ω i0 =
        (∏ r : Fin m, (p (ω r)).toReal * (if ω r ≤ i0 then 1 + lam / F i0 else 1)) /
          (1 + lam) ^ m := fun ω => by
      rw [hP_eq]
      dsimp only [Z]
      rw [mul_div_assoc', Finset.prod_mul_distrib]
      congr 2
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hrew, ← Finset.sum_div]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (j : Fin N) =>
      (p j).toReal * (if j ≤ i0 then 1 + lam / F i0 else 1))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hsum1 : ∑ j : Fin N, (p j).toReal * (if j ≤ i0 then 1 + lam / F i0 else 1) = 1 + lam := by
      have hsp : ∀ j : Fin N,
          (p j).toReal * (if j ≤ i0 then 1 + lam / F i0 else 1) =
          (p j).toReal + (if j ≤ i0 then (p j).toReal * (lam / F i0) else 0) := fun j => by
        split_ifs <;> ring
      simp_rw [hsp, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal p]
      congr 1
      rw [← Finset.sum_filter]
      have hsub : (Finset.univ : Finset (Fin N)).filter (fun j => j ≤ i0) = Finset.Iic i0 := by
        ext j; simp
      rw [hsub, ← Finset.sum_mul]
      exact mul_div_cancel₀ lam hi0_pos.ne'
    rw [hsum1, div_self (by positivity)]
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hle_biUnion :
      ∑ ω : Fin m → Fin N,
        (if ω ∈ {ω : Fin m → Fin N | ∃ i : Fin N,
            ε < (∑ j ∈ Finset.Iic i, empiricalProb ω j) - F i} then P ω else 0) ≤
      ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, P ω := by
    rw [← Finset.sum_biUnion hdisj]
    have hrew : ∑ ω ∈ (Finset.Ici i0).biUnion A, P ω =
        ∑ ω : Fin m → Fin N, (if ω ∈ (Finset.Ici i0).biUnion A then P ω else 0) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω; simp
    rw [hrew]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · have hP0 : P ω = 0 := by
        by_contra hne
        have hpos : 0 < P ω := lt_of_le_of_ne (hP_nonneg ω) (Ne.symm hne)
        obtain ⟨i, hi, hωA⟩ := hbad_sub ω hpos h1
        exact h2 (Finset.mem_biUnion.mpr ⟨i, hi, hωA⟩)
      rw [hP0]
    · exact hP_nonneg ω
    · exact le_rfl
  have hB_mul : B * ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, P ω ≤ 1 := by
    calc B * ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, P ω
        = ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, B * P ω := by simp_rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, P ω * Z ω i := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ω hω => ?_
          have hZ := (Finset.mem_filter.mp hω).2.1
          rw [mul_comm B (P ω)]
          exact mul_le_mul_of_nonneg_left hZ (hP_nonneg ω)
      _ = ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, P ω * Z ω i0 :=
          Finset.sum_congr rfl fun i hi => hmart i hi
      _ = ∑ ω ∈ (Finset.Ici i0).biUnion A, P ω * Z ω i0 := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ ω : Fin m → Fin N, P ω * Z ω i0 :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hP_nonneg ω) (hZ_nonneg ω i0 le_rfl)
      _ = 1 := hEZ
  have hfinal : ∑ i ∈ Finset.Ici i0, ∑ ω ∈ A i, P ω ≤ Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
    have hinv : B⁻¹ = Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
      dsimp only [B]
      rw [← Real.exp_neg]
      congr 1; ring
    rw [← hinv, ← one_div, le_div_iff₀' hB_pos]
    exact hB_mul
  refine le_trans ?_ hfinal
  convert hle_biUnion using 1
  refine Finset.sum_congr rfl fun _ _ => by congr 1

/-- **Fact 2.2 (DKW inequality, Dvoretzky–Kiefer–Wolfowitz / Massart)**:
For any distribution `p` on `Fin N`, `m > 0` independent samples from `p`, and any `ε > 0`,
`Pr[dist_K(p̂, p) > ε] ≤ 2 exp(-2 m ε^2)`. -/
theorem dkw_inequality {N m : ℕ} (hm : 0 < m) (p : PMF (Fin N)) {ε : ℝ} (hε : 0 < ε) :
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      {ω : Fin m → Fin N | ε < kolmogorovDist (empiricalPMF hm ω) p}).toReal ≤
      2 * Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
  classical
  by_cases hε1 : 1 ≤ ε
  · have hempty : {ω : Fin m → Fin N | ε < kolmogorovDist (empiricalPMF hm ω) p} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (kolmogorovDist_le_one (empiricalPMF hm ω) p).trans hε1
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity
  · let upper : Set (Fin m → Fin N) :=
      {ω | ∃ i : Fin N,
        ε < (∑ j ∈ Finset.Iic i, empiricalProb ω j) - ∑ j ∈ Finset.Iic i, (p j).toReal}
    let lower : Set (Fin m → Fin N) :=
      {ω | ∃ i : Fin N,
        ε < (∑ j ∈ Finset.Iic i, (p j).toReal) - ∑ j ∈ Finset.Iic i, empiricalProb ω j}
    have hsub : {ω : Fin m → Fin N | ε < kolmogorovDist (empiricalPMF hm ω) p} ⊆
        upper ∪ lower := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, kolmogorovDist, Finset.lt_sup'_iff] at hω
      obtain ⟨i, _, hi⟩ := hω
      simp only [empiricalPMF_apply_toReal] at hi
      rcases lt_abs.mp hi with hpos | hneg
      · exact Or.inl ⟨i, hpos⟩
      · exact Or.inr ⟨i, by linarith⟩
    have hunion :
        ((Cslib.Probability.PMF.iid p m).toOuterMeasure
          {ω : Fin m → Fin N | ε < kolmogorovDist (empiricalPMF hm ω) p}).toReal ≤
        ((Cslib.Probability.PMF.iid p m).toOuterMeasure upper).toReal +
        ((Cslib.Probability.PMF.iid p m).toOuterMeasure lower).toReal := by
      have h1 := MeasureTheory.measure_mono
        (μ := (Cslib.Probability.PMF.iid p m).toOuterMeasure) hsub
      have h2 := MeasureTheory.measure_union_le
        (μ := (Cslib.Probability.PMF.iid p m).toOuterMeasure) upper lower
      have h3 := h1.trans h2
      have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top (Cslib.Probability.PMF.iid p m) upper
      have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top (Cslib.Probability.PMF.iid p m) lower
      rw [← ENNReal.toReal_add hne1 hne2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h3
    have hup := dkw_one_sided hm p hε
    have hlow : ((Cslib.Probability.PMF.iid p m).toOuterMeasure lower).toReal ≤
        Real.exp (-2 * (m : ℝ) * ε ^ 2) := by
      let prev : PMF (Fin N) := p.map Fin.rev
      have hlow_eq :
          ((Cslib.Probability.PMF.iid p m).toOuterMeasure lower).toReal ≤
          ((Cslib.Probability.PMF.iid prev m).toOuterMeasure
            {ω : Fin m → Fin N | ∃ i : Fin N,
              ε < (∑ j ∈ Finset.Iic i, empiricalProb ω j) -
                ∑ j ∈ Finset.Iic i, (prev j).toReal}).toReal := by
        rw [Cslib.Probability.PMF.iid_map, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
          Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        let e : (Fin m → Fin N) ≃ (Fin m → Fin N) :=
          Equiv.piCongrRight fun _ => Fin.revPerm
        rw [← e.sum_comp]
        refine Finset.sum_le_sum fun ω _ => ?_
        have he_apply : ∀ (v : Fin m → Fin N) (r : Fin m), e v r = Fin.rev (v r) := fun _ _ => rfl
        have hmap_apply' :
            ((Cslib.Probability.PMF.iid p m).map (fun v i => Fin.rev (v i))) ω =
            (Cslib.Probability.PMF.iid p m) (e ω) := by
          rw [PMF.map_apply, tsum_eq_single (e ω)]
          · have heq : ω = fun i => Fin.rev (e ω i) := funext fun r => (Fin.rev_rev (ω r)).symm
            split_ifs
            rfl
          · intro ω' hne
            have : ω ≠ (fun i => Fin.rev (ω' i)) := fun hEq =>
              hne (funext fun r => by
                have hr := congrFun hEq r
                rw [he_apply, hr, Fin.rev_rev])
            simp only [this, ↓reduceIte]
        rw [hmap_apply']
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso
          apply h2
          obtain ⟨i, hi⟩ := h1
          by_cases hlast : i.val + 1 = N
          · have hIic : Finset.Iic i = Finset.univ := by
              ext j; simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_def]; omega
            rw [hIic, Cslib.Probability.PMF.sum_toReal p, sum_empiricalProb hm (e ω),
              sub_self] at hi
            linarith
          · let i' : Fin N := ⟨N - 2 - i.val, by omega⟩
            refine ⟨i', ?_⟩
            have hprev_apply : ∀ k : Fin N, (prev k).toReal = (p (Fin.rev k)).toReal := fun k => by
              dsimp only [prev]
              rw [PMF.map_apply, tsum_eq_single (Fin.rev k)]
              · simp
              · intro x hx
                have : k ≠ Fin.rev x := fun hEq => hx (by rw [hEq, Fin.rev_rev])
                simp [this]
            have hset_compl : (Finset.Iic i').image Fin.rev = (Finset.Iic i)ᶜ := by
              ext j
              simp only [Finset.mem_image, Finset.mem_Iic, Finset.mem_compl, Fin.le_def, i']
              constructor
              · rintro ⟨k, hk, rfl⟩
                simp only [Fin.val_rev]; omega
              · intro hj
                refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
                simp only [Fin.val_rev]; omega
            have hsum_prev : ∑ j ∈ Finset.Iic i', (prev j).toReal =
                1 - ∑ j ∈ Finset.Iic i, (p j).toReal := by
              have h1' : ∑ j ∈ Finset.Iic i', (prev j).toReal =
                  ∑ j ∈ (Finset.Iic i').image Fin.rev, (p j).toReal := by
                rw [Finset.sum_image (fun _ _ _ _ h => Fin.rev_injective h)]
                exact Finset.sum_congr rfl fun j _ => hprev_apply j
              rw [h1', hset_compl]
              have htot := Cslib.Probability.PMF.sum_toReal p
              have hsp := Finset.sum_add_sum_compl (Finset.Iic i) (fun j => (p j).toReal)
              linarith
            have hsum_emp : ∑ j ∈ Finset.Iic i', empiricalProb ω j =
                1 - ∑ j ∈ Finset.Iic i, empiricalProb (e ω) j := by
              have hemp_apply : ∀ k : Fin N,
                  empiricalProb ω k = empiricalProb (e ω) (Fin.rev k) := fun k => by
                dsimp only [empiricalProb]
                congr 3; ext r
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply]
                exact ⟨fun h => by rw [h], fun h => Fin.rev_injective h⟩
              have h1' : ∑ j ∈ Finset.Iic i', empiricalProb ω j =
                  ∑ j ∈ (Finset.Iic i').image Fin.rev, empiricalProb (e ω) j := by
                rw [Finset.sum_image (fun _ _ _ _ h => Fin.rev_injective h)]
                exact Finset.sum_congr rfl fun j _ => hemp_apply j
              rw [h1', hset_compl]
              have htot := sum_empiricalProb hm (e ω)
              have hsp := Finset.sum_add_sum_compl (Finset.Iic i) (empiricalProb (e ω))
              linarith
            rw [hsum_prev, hsum_emp]
            linarith
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      exact hlow_eq.trans (dkw_one_sided hm prev hε)
    linarith

/-! ### Lemma 2.3: `ℓ_∞` estimation of categorical distributions -/

/-- **Lemma 2.3 (cf. Canonne 2020, Theorem 9)**:
Let `p` be a distribution over `Fin N`, and let `p̂` be the empirical distribution on `m`
independent samples from `p` with `m ≥ 2 log(2 / δ) / ε^2`. Then `Pr[dist_{ℓ_∞}(p̂, p) > ε] ≤ δ`. -/
theorem infinity_estimation {N m : ℕ} (hm : 0 < m) (p : PMF (Fin N))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : 2 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      {ω : Fin m → Fin N | ε < linftyDist (empiricalPMF hm ω) p}).toReal ≤ δ := by
  have hsub : {ω : Fin m → Fin N | ε < linftyDist (empiricalPMF hm ω) p} ⊆
      {ω : Fin m → Fin N | ε / 2 < kolmogorovDist (empiricalPMF hm ω) p} := by
    intro ω hω
    have h2 := linftyDist_le_two_mul_kolmogorovDist (empiricalPMF hm ω) p
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  have hmono :
      ((Cslib.Probability.PMF.iid p m).toOuterMeasure
        {ω : Fin m → Fin N | ε < linftyDist (empiricalPMF hm ω) p}).toReal ≤
      ((Cslib.Probability.PMF.iid p m).toOuterMeasure
        {ω : Fin m → Fin N | ε / 2 < kolmogorovDist (empiricalPMF hm ω) p}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono hsub)
  have hdkw := dkw_inequality hm p (half_pos hε)
  refine (hmono.trans hdkw).trans ?_
  have hexp_le : -2 * (m : ℝ) * (ε / 2) ^ 2 ≤ -Real.log (2 / δ) := by
    have hmul : 2 * Real.log (2 / δ) ≤ (m : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).mp hm_ge
    linarith
  calc 2 * Real.exp (-2 * (m : ℝ) * (ε / 2) ^ 2)
      ≤ 2 * Real.exp (-Real.log (2 / δ)) := by gcongr
    _ = 2 * (2 / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log (div_pos two_pos hδ)]
    _ = δ := by field_simp [hδ.ne']

/-- Version of Lemma 2.3 for an arbitrary finite type `α`. -/
theorem infinity_estimation_fintype {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) (p : PMF α) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hm_ge : 2 * Real.log (2 / δ) / ε ^ 2 ≤ (m : ℝ)) :
    ((Cslib.Probability.PMF.iid p m).toOuterMeasure
      {ω : Fin m → α | ε < linftyDist (empiricalPMF hm ω) p}).toReal ≤ δ := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let q : PMF (Fin (Fintype.card α)) := p.map e
  have hq := infinity_estimation hm q hε hδ hm_ge
  have hEq :
      ((Cslib.Probability.PMF.iid p m).toOuterMeasure
        {ω : Fin m → α | ε < linftyDist (empiricalPMF hm ω) p}).toReal =
      ((Cslib.Probability.PMF.iid q m).toOuterMeasure
        {ω : Fin m → Fin (Fintype.card α) | ε < linftyDist (empiricalPMF hm ω) q}).toReal := by
    rw [Cslib.Probability.PMF.iid_map, Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    let E : (Fin m → α) ≃ (Fin m → Fin (Fintype.card α)) := Equiv.piCongrRight fun _ => e
    rw [← E.sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hmap_apply :
        ((Cslib.Probability.PMF.iid p m).map (fun v i => e (v i))) (E ω) =
        (Cslib.Probability.PMF.iid p m) ω := by
      rw [PMF.map_apply, tsum_eq_single ω]
      · have heq : E ω = fun i => e (ω i) := rfl
        simp [heq]
      · intro ω' hne
        have : E ω ≠ (fun i => e (ω' i)) := fun hEq =>
          hne (funext fun r => e.injective (congrFun hEq r).symm)
        simp [this]
    have hdist : linftyDist (empiricalPMF hm (E ω)) q = linftyDist (empiricalPMF hm ω) p := by
      have hq_apply : ∀ a : α, (q (e a)).toReal = (p a).toReal := fun a => by
        dsimp only [q]
        rw [PMF.map_apply, tsum_eq_single a]
        · simp
        · intro x hx; simp [show e a ≠ e x from fun h => hx (e.injective h).symm]
      have hemp_apply : ∀ a : α, empiricalProb (E ω) (e a) = empiricalProb ω a := fun a => by
        dsimp only [empiricalProb, E]
        congr 3; ext r; simp [e.injective.eq_iff]
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        rw [empiricalPMF_apply_toReal, ← e.apply_symm_apply i, hemp_apply, hq_apply]
        have hle := abs_sub_le_linftyDist (empiricalPMF hm ω) p (e.symm i)
        simpa [empiricalPMF_apply_toReal] using hle
      · refine Finset.sup'_le _ _ fun a _ => ?_
        rw [empiricalPMF_apply_toReal, ← hemp_apply a, ← hq_apply a]
        have hle := abs_sub_le_linftyDist (empiricalPMF hm (E ω)) q (e a)
        simpa [empiricalPMF_apply_toReal] using hle
    rw [hmap_apply]
    simp only [Set.mem_ofPred_eq, hdist]
  rw [hEq]
  exact hq

end Papers.arxiv_2404_03813
