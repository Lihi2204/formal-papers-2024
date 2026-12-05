module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusBase
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Magnus Expansion: Convergence, Lemma 2, and Naive Truncation Error

This module proves absolute convergence of the Magnus expansion, Lemma 2 of Appendix A, and the
naive truncation bound of Appendix B in `arXiv:2404.02966`:

* Bernoulli decay bound `|B_k| / k! ≤ 2 * (1/4)^k` via `hasSum_zeta_nat` and `hasSum_zeta_two`.
* Catalan majorant bound `‖magnusTerm A j t‖ ≤ 2^(j - 1) (M t)^j` (Appendix B, main.tex:L610).
* Termwise differentiation and Fubini rearrangement proving Lemma 2
  (`dysonSeriesLeft_eq_exp_magnusSum`, Appendix A, main.tex:L525–550) on `2 M t < 1`.
* Naive Magnus truncation error bound `‖U_{BI}(t) - exp(Ω̄_q(t))‖ ≤ 2 (2 n α d t)^(q + 1)`
  (Section 3 main.tex:L235 and Appendix B main.tex:L616).

## Main results

* `abs_bernoulli_div_factorial_le`: Bernoulli number decay bound `|B_k| / k! ≤ 2 * (1/4)^k`.
* `norm_magnusTerm_le`: Catalan majorant bound `‖Ω_j(t)‖ ≤ 2^(j-1) (M t)^j` (main.tex:L610).
* `dysonSeriesLeft_eq_exp_magnusSum`: Magnus representation `Y(t) = exp(Ω(t))` (Lemma 2).
* `norm_interactionUnitary_sub_exp_truncatedMagnus_naive`: Appendix B naive bound (main.tex:L616).
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section BernoulliAndCatalan

/-- Decay bound for Bernoulli numbers: `|B_k| / k! ≤ 2 * (1 / 4)^k` for all `k ≥ 1`. -/
lemma abs_bernoulli_div_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    |(bernoulli k : ℝ)| / (k.factorial : ℝ) ≤ 2 * (1 / 4 : ℝ) ^ k := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [bernoulli_one]
    norm_num
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hodd
  · have hm_eq : k = 2 * m := by omega
    have hm_ne : m ≠ 0 := by omega
    subst hm_eq
    have hzeta := hasSum_zeta_nat hm_ne
    have hzeta2 : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      simpa using hasSum_zeta_two
    have hle_sum : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m)) ≤ Real.pi ^ 2 / 6 := by
      rw [← hzeta2.tsum_eq]
      refine Summable.tsum_le_tsum (fun n => ?_) hzeta.summable hzeta2.summable
      by_cases hn : n = 0
      · subst hn
        rw [Nat.cast_zero, zero_pow (by omega : 2 * m ≠ 0), zero_pow two_ne_zero, div_zero]
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * m) :=
          pow_le_pow_right₀ hn1 (by omega : 2 ≤ 2 * m)
        exact one_div_le_one_div_of_le (by positivity) hpow
    have htsum_nonneg : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) :=
      tsum_nonneg fun n => by positivity
    have htsum_eq : ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) =
        (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
          (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := hzeta.tsum_eq
    have habs_eq : (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) =
        ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) := by
      have h1 := congrArg abs htsum_eq
      rw [abs_of_nonneg htsum_nonneg] at h1
      rw [h1, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1)),
        abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ (2 * m)),
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ))]
      ring
    have hpi_gt : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow_ge : (Real.pi ^ 2 / 8) * (4 : ℝ) ^ (2 * m) ≤
        (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) := by
      have h2m : 2 * m = 2 + (2 * m - 2) := by omega
      have h2m1 : 2 * m - 1 + 1 = 2 * m := by omega
      have hbase : (4 : ℝ) ^ (2 * m - 2) ≤ (2 * Real.pi) ^ (2 * m - 2) :=
        pow_le_pow_left₀ (by norm_num) hpi_gt _
      have hlhs : (Real.pi ^ 2 / 8) * (4 : ℝ) ^ (2 * m) =
          (2 * Real.pi ^ 2) * (4 : ℝ) ^ (2 * m - 2) := by
        conv_lhs => rw [h2m, pow_add]
        ring
      have hrhs : (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) =
          (2 * Real.pi ^ 2) * (2 * Real.pi) ^ (2 * m - 2) := by
        have hmul : (2 : ℝ) * ((2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m)) =
            (2 * Real.pi) ^ (2 * m) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ', h2m1]
        have hsplit : (2 * Real.pi) ^ (2 * m) =
            (2 * Real.pi) ^ 2 * (2 * Real.pi) ^ (2 * m - 2) := by
          conv_lhs => rw [h2m, pow_add]
        linarith [hmul, hsplit]
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_left hbase (by positivity)
    have hprod_le : (Real.pi ^ 2 / 8) * (4 : ℝ) ^ (2 * m) *
        (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) ≤ Real.pi ^ 2 / 6 := by
      calc (Real.pi ^ 2 / 8) * (4 : ℝ) ^ (2 * m) *
            (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ))
          ≤ (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
              (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_ge (by positivity)
        _ = ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * m) := habs_eq
        _ ≤ Real.pi ^ 2 / 6 := hle_sum
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have h4pow : (0 : ℝ) < (4 : ℝ) ^ (2 * m) := by positivity
    have h1 : (4 : ℝ) ^ (2 * m) *
        (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) ≤ 2 := by
      nlinarith
    calc |(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)
        = ((4 : ℝ) ^ (2 * m) * (|(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ))) /
            (4 : ℝ) ^ (2 * m) := by field_simp [h4pow.ne']
      _ ≤ 2 / (4 : ℝ) ^ (2 * m) := div_le_div_of_nonneg_right h1 h4pow.le
      _ = 2 * (1 / 4 : ℝ) ^ (2 * m) := by rw [div_pow, one_pow]; ring
  · have hzero : bernoulli k = 0 := bernoulli_eq_zero_of_odd hodd (by omega : 1 < k)
    rw [hzero]
    simp only [Rat.cast_zero, abs_zero, zero_div]
    positivity

/-- Scaled Catalan majorant coefficients `c_0 = 0`, `c_{j+1} = C_j / 2^j`, satisfying
`y(x) = ∑ c_j x^j = 1 - √(1 - 2x)` and `y'(x) = 1 / (1 - y(x))`. -/
private def catCoef : ℕ → ℝ
  | 0 => 0
  | j + 1 => (catalan j : ℝ) / (2 : ℝ) ^ j

private lemma catCoef_nonneg (j : ℕ) : 0 ≤ catCoef j := by
  cases j with
  | zero => simp [catCoef]
  | succ j => dsimp [catCoef]; positivity

private lemma catCoef_one : catCoef 1 = 1 := by simp [catCoef]

/-- Upper bound `catCoef (j + 1) ≤ 2^j / (j + 1)`. -/
private lemma catCoef_le_div (j : ℕ) : catCoef (j + 1) ≤ (2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) := by
  dsimp [catCoef]
  have hcat : (catalan j : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ j := by
    have h1 : catalan j * (j + 1) ≤ (2 * j).choose j := by
      rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
      exact Nat.div_mul_le_self _ _
    have h2 : (2 * j).choose j ≤ 2 ^ (2 * j) := Nat.choose_le_two_pow (2 * j) j
    have h3 : catalan j * (j + 1) ≤ 4 ^ j := by
      calc catalan j * (j + 1) ≤ 2 ^ (2 * j) := h1.trans h2
        _ = (2 ^ 2) ^ j := pow_mul 2 2 j
        _ = 4 ^ j := by norm_num
    exact_mod_cast h3
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hj1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ h2j hj1]
  have h4 : (4 : ℝ) ^ j = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by rw [← mul_pow]; norm_num
  linarith

private lemma catCoef_le_pow (j : ℕ) : catCoef (j + 1) ≤ (2 : ℝ) ^ j := by
  have h1 := catCoef_le_div j
  have hge : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  exact h1.trans (div_le_self (by positivity) hge)

/-- Convolution recurrence
`catCoef (j + 2) = (1/2) * ∑_{a=1}^{j+1} catCoef a * catCoef (j + 2 - a)`. -/
private lemma catCoef_succ_succ (j : ℕ) :
    catCoef (j + 2) =
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 (j + 1), catCoef a * catCoef (j + 2 - a) := by
  dsimp [catCoef]
  rw [catalan_succ]
  have hsum : (∑ i : Fin (j + 1), (catalan i : ℝ) * (catalan (j - i) : ℝ)) / (2 : ℝ) ^ (j + 1) =
      (1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 (j + 1),
        ((catalan (a - 1) : ℝ) / (2 : ℝ) ^ (a - 1)) *
          ((catalan (j + 1 - a) : ℝ) / (2 : ℝ) ^ (j + 1 - a)) := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_bij (fun (i : Fin (j + 1)) _ => (i : ℕ) + 1) ?_ ?_ ?_ ?_
    · intro i _; rw [Finset.mem_Icc]; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro a ha
      rw [Finset.mem_Icc] at ha
      exact ⟨⟨a - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
    · intro i _
      have hsub1 : (i : ℕ) + 1 - 1 = (i : ℕ) := by omega
      have hsub2 : j + 1 - ((i : ℕ) + 1) = j - (i : ℕ) := by omega
      rw [hsub1, hsub2]
      have hexp : (2 : ℝ) ^ (j + 1) = 2 * ((2 : ℝ) ^ (i : ℕ) * (2 : ℝ) ^ (j - (i : ℕ))) := by
        rw [← pow_add, ← pow_succ']
        congr 1; omega
      rw [hexp]
      ring
  have hcast : ((∑ i : Fin (j + 1), catalan i * catalan (j - i) : ℕ) : ℝ) =
      ∑ i : Fin (j + 1), (catalan i : ℝ) * (catalan (j - i) : ℝ) := by push_cast; rfl
  rw [hcast, hsum]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rcases Finset.mem_Icc.mp ha with ⟨ha1, haj⟩
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hsub : j + 2 - (a' + 1) = (j - a') + 1 := by omega
  have hsub' : j + 1 - (a' + 1) = j - a' := by omega
  rw [hsub, hsub']
  simp

/-- Differentiated Catalan recurrence:
`(j + 2) * catCoef (j + 2) = ∑_{a=1}^{j+1} catCoef a * ((j + 2 - a) * catCoef (j + 2 - a))`. -/
private lemma mul_catCoef_succ_succ (j : ℕ) :
    ((j + 2 : ℕ) : ℝ) * catCoef (j + 2) =
      ∑ a ∈ Finset.Icc 1 (j + 1),
        catCoef a * (((j + 2 - a : ℕ) : ℝ) * catCoef (j + 2 - a)) := by
  let S : ℝ := ∑ a ∈ Finset.Icc 1 (j + 1),
    catCoef a * (((j + 2 - a : ℕ) : ℝ) * catCoef (j + 2 - a))
  have hrev : S = ∑ a ∈ Finset.Icc 1 (j + 1), ((a : ℝ) * catCoef a) * catCoef (j + 2 - a) := by
    dsimp [S]
    refine Finset.sum_bij (fun a _ => j + 2 - a) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
    · intro a₁ ha₁ a₂ ha₂ h; rw [Finset.mem_Icc] at ha₁ ha₂; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨j + 2 - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      have hsub : j + 2 - (j + 2 - a) = a := by omega
      rw [hsub]; ring
  have h2S : 2 * S = ((j + 2 : ℕ) : ℝ) * ∑ a ∈ Finset.Icc 1 (j + 1),
      catCoef a * catCoef (j + 2 - a) := by
    calc 2 * S = S + S := two_mul S
      _ = (∑ a ∈ Finset.Icc 1 (j + 1),
            catCoef a * (((j + 2 - a : ℕ) : ℝ) * catCoef (j + 2 - a))) +
          (∑ a ∈ Finset.Icc 1 (j + 1), ((a : ℝ) * catCoef a) * catCoef (j + 2 - a)) := by
            conv_rhs => rw [← hrev]
      _ = ∑ a ∈ Finset.Icc 1 (j + 1),
            ((j + 2 : ℕ) : ℝ) * (catCoef a * catCoef (j + 2 - a)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha_le : a ≤ j + 2 := by have := (Finset.mem_Icc.mp ha).2; omega
            have hcast : ((j + 2 - a : ℕ) : ℝ) + (a : ℝ) = ((j + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel ha_le
            rw [← hcast]; ring
      _ = ((j + 2 : ℕ) : ℝ) * ∑ a ∈ Finset.Icc 1 (j + 1), catCoef a * catCoef (j + 2 - a) := by
            rw [← Finset.mul_sum]
  have hrec := catCoef_succ_succ j
  calc ((j + 2 : ℕ) : ℝ) * catCoef (j + 2)
      = ((j + 2 : ℕ) : ℝ) *
          ((1 / 2 : ℝ) * ∑ a ∈ Finset.Icc 1 (j + 1), catCoef a * catCoef (j + 2 - a)) := by
        rw [hrec]
    _ = (1 / 2 : ℝ) * (((j + 2 : ℕ) : ℝ) *
          ∑ a ∈ Finset.Icc 1 (j + 1), catCoef a * catCoef (j + 2 - a)) := by ring
    _ = (1 / 2 : ℝ) * (2 * S) := by rw [← h2S]
    _ = S := by ring

/-- Scalar composition sum `scalarComp f k m = ∑_{i_1 + ⋯ + i_k = m, i_r ≥ 1} f(i_1)⋯f(i_k)`. -/
private def scalarComp (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => if m = 0 then 1 else 0
  | k + 1, m => ∑ i ∈ Finset.Icc 1 m, f i * scalarComp f k (m - i)

private lemma scalarComp_nonneg {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∀ k m, 0 ≤ scalarComp f k m := by
  intro k
  induction k with
  | zero => intro m; dsimp [scalarComp]; split_ifs <;> norm_num
  | succ k ih =>
    intro m
    dsimp [scalarComp]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (ih (m - i))

private lemma scalarComp_eq_zero_of_lt (f : ℕ → ℝ) :
    ∀ {k m : ℕ}, m < k → scalarComp f k m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    dsimp [scalarComp]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    rw [ih (by omega : m - i < k), mul_zero]

/-- Key Catalan generating identity `∑_{k=0}^m scalarComp catCoef k m = (m + 1) * catCoef (m + 1)`.
-/
private lemma sum_scalarComp_catCoef (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), scalarComp catCoef k m = ((m + 1 : ℕ) : ℝ) * catCoef (m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [scalarComp, catCoef_one]
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : scalarComp catCoef 0 (m + 1) = 0 := by simp [scalarComp]
      rw [h0, add_zero]
      have hswap : ∑ k ∈ Finset.range (m + 1), scalarComp catCoef (k + 1) (m + 1) =
          ∑ i ∈ Finset.Icc 1 (m + 1),
            catCoef i * ∑ k ∈ Finset.range (m + 1), scalarComp catCoef k (m + 1 - i) := by
        simp_rw [scalarComp]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      rw [hswap]
      have hinner : ∀ i ∈ Finset.Icc 1 (m + 1),
          ∑ k ∈ Finset.range (m + 1), scalarComp catCoef k (m + 1 - i) =
            ((m + 2 - i : ℕ) : ℝ) * catCoef (m + 2 - i) := by
        intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
        have hsub_lt : m + 1 - i < m + 1 := by omega
        have hsplit : ∑ k ∈ Finset.range (m + 1), scalarComp catCoef k (m + 1 - i) =
            ∑ k ∈ Finset.range (m + 1 - i + 1), scalarComp catCoef k (m + 1 - i) := by
          refine (Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_).symm
          rw [Finset.mem_range] at hk
          exact scalarComp_eq_zero_of_lt catCoef (by omega)
        rw [hsplit, ih (m + 1 - i) hsub_lt]
        have hadd : m + 1 - i + 1 = m + 2 - i := by omega
        rw [hadd]
      calc ∑ i ∈ Finset.Icc 1 (m + 1),
            catCoef i * ∑ k ∈ Finset.range (m + 1), scalarComp catCoef k (m + 1 - i)
          = ∑ i ∈ Finset.Icc 1 (m + 1),
              catCoef i * (((m + 2 - i : ℕ) : ℝ) * catCoef (m + 2 - i)) :=
            Finset.sum_congr rfl fun i hi => by rw [hinner i hi]
        _ = ((m + 2 : ℕ) : ℝ) * catCoef (m + 2) := (mul_catCoef_succ_succ m).symm

/-- Norm bound on `nestedCommSum` via `scalarComp`. -/
private lemma norm_nestedCommSum_le {n : ℕ} {Ω : ℕ → QubitOp n} {X : QubitOp n}
    {b : ℕ → ℝ} (hb : ∀ i, 1 ≤ i → ‖Ω i‖ ≤ b i) :
    ∀ k m, ‖nestedCommSum Ω X k m‖ ≤ (2 : ℝ) ^ k * scalarComp b k m * ‖X‖ := by
  intro k
  induction k with
  | zero =>
    intro m
    by_cases h : m = 0 <;> simp [h, scalarComp]
  | succ k ih =>
    intro m
    rw [nestedCommSum_succ]
    calc ‖∑ i ∈ Finset.Icc 1 m, ⁅Ω i, nestedCommSum Ω X k (m - i)⁆‖
        ≤ ∑ i ∈ Finset.Icc 1 m, ‖⁅Ω i, nestedCommSum Ω X k (m - i)⁆‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.Icc 1 m, 2 * b i * ((2 : ℝ) ^ k * scalarComp b k (m - i) * ‖X‖) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hlie : ‖⁅Ω i, nestedCommSum Ω X k (m - i)⁆‖ ≤
              2 * ‖Ω i‖ * ‖nestedCommSum Ω X k (m - i)‖ := by
            rw [Ring.lie_def]
            calc ‖Ω i * nestedCommSum Ω X k (m - i) - nestedCommSum Ω X k (m - i) * Ω i‖
                ≤ ‖Ω i * nestedCommSum Ω X k (m - i)‖ + ‖nestedCommSum Ω X k (m - i) * Ω i‖ :=
                  norm_sub_le _ _
              _ ≤ ‖Ω i‖ * ‖nestedCommSum Ω X k (m - i)‖ +
                    ‖nestedCommSum Ω X k (m - i)‖ * ‖Ω i‖ :=
                  add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
              _ = 2 * ‖Ω i‖ * ‖nestedCommSum Ω X k (m - i)‖ := by ring
          have hb_nn : 0 ≤ b i := (norm_nonneg _).trans (hb i hi1)
          have h1 : 2 * ‖Ω i‖ ≤ 2 * b i := by linarith [hb i hi1]
          exact hlie.trans (mul_le_mul h1 (ih (m - i)) (norm_nonneg _) (by positivity))
      _ = (2 : ℝ) ^ (k + 1) * scalarComp b (k + 1) m * ‖X‖ := by
          dsimp [scalarComp]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ']
          ring

/-- Scaling of `scalarComp` by powers of `r`:
`scalarComp (fun i => f i * r^i) k m = r^m * scalarComp f k m`. -/
private lemma scalarComp_mul_pow (f : ℕ → ℝ) (r : ℝ) :
    ∀ k m, scalarComp (fun i => f i * r ^ i) k m = r ^ m * scalarComp f k m := by
  intro k
  induction k with
  | zero => intro m; by_cases h : m = 0 <;> simp [h, scalarComp]
  | succ k ih =>
    intro m
    dsimp [scalarComp]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := (Finset.mem_Icc.mp hi).2
    rw [ih (m - i)]
    have hpow : r ^ i * r ^ (m - i) = r ^ m := by rw [← pow_add, Nat.add_sub_of_le him]
    calc f i * r ^ i * (r ^ (m - i) * scalarComp f k (m - i))
        = (r ^ i * r ^ (m - i)) * (f i * scalarComp f k (m - i)) := by ring
      _ = r ^ m * (f i * scalarComp f k (m - i)) := by rw [hpow]

/-- Catalan majorant bounds on `‖Ω_j'(s)‖` and `‖Ω_j(s)‖` for `|s| ≤ T` (Appendix B,
`main.tex:L610`). -/
private lemma norm_magnusTerm_and_deriv_le_catCoef {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {M T : ℝ} (hM : 0 ≤ M) (_hT : 0 ≤ T)
    (hbound : ∀ s, |s| ≤ T → ‖A s‖ ≤ M) :
    ∀ j : ℕ, 1 ≤ j → ∀ s : ℝ, |s| ≤ T →
      ‖magnusDeriv A j s‖ ≤ (j : ℝ) * catCoef j * M ^ j * |s| ^ (j - 1) ∧
      ‖magnusTerm A j s‖ ≤ catCoef j * (M * |s|) ^ j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hj
    have hd : ∀ s, |s| ≤ T →
        ‖magnusDeriv A j s‖ ≤ (j : ℝ) * catCoef j * M ^ j * |s| ^ (j - 1) := by
      intro s hs
      match j with
      | 0 => omega
      | 1 =>
        simp only [magnusDeriv_one, Nat.cast_one, catCoef_one, one_mul, pow_one, Nat.sub_self,
          pow_zero, mul_one]
        exact hbound s hs
      | j + 2 =>
        rw [magnusDeriv_succ_succ]
        let b : ℕ → ℝ := fun i => catCoef i * (M * |s|) ^ i
        have hb : ∀ i, 1 ≤ i → ‖if _h : i < j + 2 then magnusTerm A i s else 0‖ ≤ b i := by
          intro i hi1
          by_cases hi : i < j + 2
          · simp only [hi, ↓reduceDIte]
            exact (ih i hi hi1 s hs).2
          · simp only [hi, ↓reduceDIte, norm_zero]
            dsimp [b]
            have := catCoef_nonneg i
            positivity
        have hstep : ‖∑ k ∈ Finset.Icc 1 (j + 1),
              ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1)‖ ≤
            ∑ k ∈ Finset.Icc 1 (j + 1),
              scalarComp catCoef k (j + 1) * (M * |s|) ^ (j + 1) * M := by
          calc ‖∑ k ∈ Finset.Icc 1 (j + 1),
                  ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                    nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1)‖
              ≤ ∑ k ∈ Finset.Icc 1 (j + 1),
                  ‖((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                    nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1)‖ :=
                  norm_sum_le _ _
            _ ≤ ∑ k ∈ Finset.Icc 1 (j + 1),
                  scalarComp catCoef k (j + 1) * (M * |s|) ^ (j + 1) * M := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
                have hcongr : nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1) =
                    nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm A i s else 0)
                      (A s) k (j + 1) :=
                  nestedCommSum_congr (A s) fun i _ him => by simp [show i < j + 2 by omega]
                rw [hcongr, norm_smul, Real.norm_eq_abs, abs_div,
                  abs_of_pos (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
                have hbk := abs_bernoulli_div_factorial_le hk1
                have hnc := norm_nestedCommSum_le hb (X := A s) k (j + 1)
                have h2k : (|(bernoulli k : ℝ)| / (k.factorial : ℝ)) * (2 : ℝ) ^ k ≤ 1 := by
                  have h1 : (2 * (1 / 4 : ℝ) ^ k) * (2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ k := by
                    rw [mul_assoc, ← mul_pow]; norm_num
                  have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
                  have h3 : (|(bernoulli k : ℝ)| / (k.factorial : ℝ)) * (2 : ℝ) ^ k ≤
                      (2 * (1 / 4 : ℝ) ^ k) * (2 : ℝ) ^ k :=
                    mul_le_mul_of_nonneg_right hbk (by positivity)
                  linarith
                have hsc : scalarComp b k (j + 1) =
                    (M * |s|) ^ (j + 1) * scalarComp catCoef k (j + 1) :=
                  scalarComp_mul_pow catCoef (M * |s|) k (j + 1)
                have hsc_nn : 0 ≤ scalarComp catCoef k (j + 1) :=
                  scalarComp_nonneg catCoef_nonneg k (j + 1)
                calc |(bernoulli k : ℝ)| / (k.factorial : ℝ) *
                      ‖nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm A i s else 0)
                        (A s) k (j + 1)‖
                    ≤ |(bernoulli k : ℝ)| / (k.factorial : ℝ) *
                        ((2 : ℝ) ^ k * scalarComp b k (j + 1) * ‖A s‖) :=
                      mul_le_mul_of_nonneg_left hnc (by positivity)
                  _ = ((|(bernoulli k : ℝ)| / (k.factorial : ℝ)) * (2 : ℝ) ^ k) *
                        (scalarComp b k (j + 1) * ‖A s‖) := by ring
                  _ ≤ 1 * (scalarComp b k (j + 1) * M) := by
                      have hscb_nn : 0 ≤ scalarComp b k (j + 1) :=
                        scalarComp_nonneg (fun i => by have := catCoef_nonneg i; positivity) k _
                      exact mul_le_mul h2k
                        (mul_le_mul_of_nonneg_left (hbound s hs) hscb_nn)
                        (by positivity) zero_le_one
                  _ = scalarComp catCoef k (j + 1) * (M * |s|) ^ (j + 1) * M := by
                      rw [one_mul, hsc]; ring
        have hsum_cat : ∑ k ∈ Finset.Icc 1 (j + 1), scalarComp catCoef k (j + 1) =
            ((j + 2 : ℕ) : ℝ) * catCoef (j + 2) := by
          have h0 := sum_scalarComp_catCoef (j + 1)
          rw [Finset.sum_range_succ'] at h0
          have hz : scalarComp catCoef 0 (j + 1) = 0 := by simp [scalarComp]
          rw [hz, add_zero] at h0
          rw [← h0]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]
        calc ‖∑ k ∈ Finset.Icc 1 (j + 1),
                ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                  nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1)‖
            ≤ ∑ k ∈ Finset.Icc 1 (j + 1),
                scalarComp catCoef k (j + 1) * (M * |s|) ^ (j + 1) * M := hstep
          _ = (∑ k ∈ Finset.Icc 1 (j + 1), scalarComp catCoef k (j + 1)) *
                ((M * |s|) ^ (j + 1) * M) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = ((j + 2 : ℕ) : ℝ) * catCoef (j + 2) * M ^ (j + 2) * |s| ^ (j + 2 - 1) := by
              rw [hsum_cat, mul_pow, show j + 2 - 1 = j + 1 by omega, pow_succ M (j + 1)]
              ring
    intro s hs
    refine ⟨hd s hs, ?_⟩
    rw [magnusTerm_eq_integral_magnusDeriv]
    have hcont : Continuous (fun u => ‖magnusDeriv A j u‖) := (continuous_magnusDeriv hA j).norm
    have hnonneg_c : 0 ≤ (j : ℝ) * catCoef j * M ^ j := by
      have := catCoef_nonneg j; positivity
    have hcast_j : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hj
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0]
      calc ‖∫ u in (0 : ℝ)..s, magnusDeriv A j u‖
          ≤ ∫ u in (0 : ℝ)..s, ‖magnusDeriv A j u‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs0
        _ ≤ ∫ u in (0 : ℝ)..s, ((j : ℝ) * catCoef j * M ^ j) * u ^ (j - 1) := by
            refine intervalIntegral.integral_mono_on hs0 (hcont.intervalIntegrable 0 s)
              ((continuous_const.mul (continuous_pow (j - 1))).intervalIntegrable 0 s)
              fun u hu => ?_
            have hu_abs : |u| ≤ T := by
              rw [abs_of_nonneg hu.1]
              exact hu.2.trans (by rwa [abs_of_nonneg hs0] at hs)
            have hdu := hd u hu_abs
            rw [abs_of_nonneg hu.1] at hdu
            exact hdu
        _ = catCoef j * (M * s) ^ j := by
            rw [intervalIntegral.integral_const_mul, integral_pow]
            have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
            rw [hj1, hcast_j, zero_pow (by omega : j ≠ 0), sub_zero, mul_pow]
            have hj_ne : (j : ℝ) ≠ 0 := by positivity
            field_simp [hj_ne]
    · have hs_neg : 0 ≤ -s := neg_nonneg.mpr hs0
      rw [abs_of_nonpos hs0, intervalIntegral.integral_symm s 0, norm_neg]
      calc ‖∫ u in s..(0 : ℝ), magnusDeriv A j u‖
          ≤ ∫ u in s..(0 : ℝ), ‖magnusDeriv A j u‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs0
        _ ≤ ∫ u in s..(0 : ℝ), ((j : ℝ) * catCoef j * M ^ j) * (-u) ^ (j - 1) := by
            refine intervalIntegral.integral_mono_on hs0 (hcont.intervalIntegrable s 0)
              ((continuous_const.mul (continuous_neg.pow (j - 1))).intervalIntegrable s 0)
              fun u hu => ?_
            have hu_abs : |u| ≤ T := by
              rw [abs_of_nonpos hu.2]
              linarith [hu.1, show -s ≤ T by rwa [abs_of_nonpos hs0] at hs]
            have hdu := hd u hu_abs
            rw [abs_of_nonpos hu.2] at hdu
            exact hdu
        _ = catCoef j * (M * (-s)) ^ j := by
            rw [intervalIntegral.integral_const_mul]
            have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ => x ^ (j - 1))
              (a := s) (b := 0)
            rw [neg_zero] at hcomp
            rw [hcomp, integral_pow]
            have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
            rw [hj1, hcast_j, zero_pow (by omega : j ≠ 0), sub_zero, mul_pow]
            have hj_ne : (j : ℝ) ≠ 0 := by positivity
            field_simp [hj_ne]

/-- Concrete power bound `‖Ω_j(t)‖ ≤ 2^(j - 1) (M t)^j` (Appendix B, main.tex:L610). -/
theorem norm_magnusTerm_le {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖A s‖ ≤ M)
    {j : ℕ} (hj : 1 ≤ j) :
    ‖magnusTerm A j t‖ ≤ (2 : ℝ) ^ (j - 1) * (M * t) ^ j := by
  let A_c : ℝ → QubitOp n := fun s => A (max 0 (min t s))
  have hAc_cont : Continuous A_c :=
    hA.comp (continuous_const.max (continuous_const.min continuous_id))
  have hAc_eq : ∀ s ∈ Set.Icc (0 : ℝ) t, A_c s = A s := by
    intro s hs
    dsimp [A_c]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hAc_bound : ∀ s, |s| ≤ t → ‖A_c s‖ ≤ M := by
    intro s _
    apply hbound
    exact ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hEq := (magnusTerm_congr_Icc hAc_eq j t ⟨ht, le_rfl⟩).2
  rw [← hEq]
  have hcat := (norm_magnusTerm_and_deriv_le_catCoef hAc_cont hM ht hAc_bound j hj t
    (by rw [abs_of_nonneg ht])).2
  rw [abs_of_nonneg ht] at hcat
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  calc ‖magnusTerm A_c (j' + 1) t‖ ≤ catCoef (j' + 1) * (M * t) ^ (j' + 1) := hcat
    _ ≤ (2 : ℝ) ^ j' * (M * t) ^ (j' + 1) :=
        mul_le_mul_of_nonneg_right (catCoef_le_pow j') (by positivity)

end BernoulliAndCatalan

section MagnusConvergenceAndODE

/-- Antidiagonal equivalence `(Σ m, {p : ℕ × ℕ // p ∈ Finset.antidiagonal m}) ≃ ℕ × ℕ`. -/
private def antidiagSigmaEquiv :
    (Σ m : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal m}) ≃ ℕ × ℕ where
  toFun x := x.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨m, ⟨⟨a, b⟩, hab⟩⟩
    have hm : a + b = m := Finset.mem_antidiagonal.mp hab
    subst hm; rfl
  right_inv _ := rfl

/-- Infinite-series expansion of `adPow (∑' j, Ω (j + 1)) k X` in terms of `nestedCommSum`. -/
private lemma hasSum_nestedCommSum_of_summable {n : ℕ} {Ω : ℕ → QubitOp n} {X : QubitOp n}
    {b : ℕ → ℝ} (hb_le : ∀ i, 1 ≤ i → ‖Ω i‖ ≤ b i)
    (hb_sum : Summable (fun j : ℕ => b (j + 1))) (k : ℕ) :
    HasSum (fun m : ℕ => nestedCommSum Ω X k m)
      (adPow (∑' j : ℕ, Ω (j + 1)) k X) := by
  have hb_nn : ∀ i, 1 ≤ i → 0 ≤ b i := fun i hi => (norm_nonneg _).trans (hb_le i hi)
  have hΩ_sum : Summable (fun j : ℕ => Ω (j + 1)) :=
    Summable.of_norm_bounded hb_sum (fun j => hb_le (j + 1) (Nat.succ_pos j))
  let b0 : ℕ → ℝ := fun i => if i = 0 then 0 else b i
  have hb0_nn : ∀ i, 0 ≤ b0 i := fun i => by
    dsimp [b0]; split_ifs with h
    · exact le_rfl
    · exact hb_nn i (Nat.one_le_iff_ne_zero.mpr h)
  have hb0_sum : Summable b0 := by
    rw [← summable_nat_add_iff 1]
    simpa [b0] using hb_sum
  have hsc_eq : ∀ k m, scalarComp b k m = scalarComp b0 k m := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      dsimp [scalarComp]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      simp [b0, hi0, ih]
  have hsc_sum : ∀ k, Summable (scalarComp b0 k) := by
    intro k
    induction k with
    | zero =>
      refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
      simp only [Finset.mem_singleton] at hm
      simp [scalarComp, hm]
    | succ k ih =>
      have hprod_sum : Summable (fun p : ℕ × ℕ => b0 p.1 * scalarComp b0 k p.2) :=
        hb0_sum.mul_of_nonneg ih hb0_nn (fun m => scalarComp_nonneg hb0_nn k m)
      have hconv : Summable (fun m =>
          ∑ p ∈ Finset.antidiagonal m, b0 p.1 * scalarComp b0 k p.2) := by
        refine summable_of_sum_le (fun m => Finset.sum_nonneg fun p _ =>
            mul_nonneg (hb0_nn p.1) (scalarComp_nonneg hb0_nn k p.2))
          (c := ∑' p : ℕ × ℕ, b0 p.1 * scalarComp b0 k p.2) fun s => ?_
        rw [← Finset.sum_biUnion (fun a _ b _ hab => Finset.disjoint_left.mpr fun p ha hb =>
          hab (by rw [Finset.mem_antidiagonal] at ha hb; omega))]
        exact hprod_sum.sum_le_tsum _ fun p _ =>
          mul_nonneg (hb0_nn p.1) (scalarComp_nonneg hb0_nn k p.2)
      refine Summable.of_nonneg_of_le (fun m => scalarComp_nonneg hb0_nn (k + 1) m)
        (fun m => ?_) hconv
      dsimp [scalarComp]
      have hsub : ∑ i ∈ Finset.Icc 1 m, b0 i * scalarComp b0 k (m - i) =
          ∑ p ∈ Finset.antidiagonal m, b0 p.1 * scalarComp b0 k p.2 := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c => b0 a * scalarComp b0 k c)]
        rw [Finset.sum_range_succ']
        simp only [b0, ↓reduceIte, zero_mul, add_zero]
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro a ha; rw [Finset.mem_range] at ha
          exact ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          rw [Nat.sub_add_cancel hi1]
      exact hsub.le
  have hnorm_sum : Summable (fun m : ℕ => ‖nestedCommSum Ω X k m‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (((hsc_sum k).mul_left ((2 : ℝ) ^ k)).mul_right ‖X‖)
    rw [← hsc_eq k m]
    exact norm_nestedCommSum_le hb_le k m
  rw [hasSum_iff_tendsto_nat_of_summable_norm hnorm_sum]
  have htend_lhs : Tendsto (fun q : ℕ => adPow (∑ i ∈ Finset.Icc 1 q, Ω i) k X)
      atTop (𝓝 (adPow (∑' j : ℕ, Ω (j + 1)) k X)) := by
    have hcont_ad : Continuous (fun Z : QubitOp n => adPow Z k X) := by
      clear hb_le hb_sum hΩ_sum hb0_sum hsc_sum hnorm_sum
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        have hfun : (fun Z : QubitOp n => adPow Z (k + 1) X) =
            fun Z => Z * adPow Z k X - adPow Z k X * Z :=
          funext fun Z => by rw [adPow_succ, Ring.lie_def]
        rw [hfun]
        exact (continuous_id.mul ih).sub (ih.mul continuous_id)
    have hpart : Tendsto (fun q : ℕ => ∑ i ∈ Finset.Icc 1 q, Ω i) atTop
        (𝓝 (∑' j : ℕ, Ω (j + 1))) := by
      have heq : (fun q : ℕ => ∑ i ∈ Finset.Icc 1 q, Ω i) =
          fun q : ℕ => ∑ j ∈ Finset.range q, Ω (j + 1) := by
        funext q
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro i₁ hi₁ i₂ hi₂ h; rw [Finset.mem_Icc] at hi₁ hi₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
      rw [heq]
      exact hΩ_sum.hasSum.tendsto_sum_nat
    exact (hcont_ad.tendsto _).comp hpart
  have hdiff_zero : Tendsto (fun q : ℕ =>
      (∑ m ∈ Finset.range q, nestedCommSum Ω X k m) -
        adPow (∑ i ∈ Finset.Icc 1 q, Ω i) k X) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hle : ∀ q : ℕ,
        ‖(∑ m ∈ Finset.range q, nestedCommSum Ω X k m) -
          adPow (∑ i ∈ Finset.Icc 1 q, Ω i) k X‖ ≤
        ∑' m : ℕ, (if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0) := by
      intro q
      let Ω_cut : ℕ → QubitOp n := fun i => if i ≤ q then Ω i else 0
      rw [adPow_sum_eq_sum_nestedCommSum Ω q X k]
      have hagree : ∀ m ∈ Finset.range q, nestedCommSum Ω X k m = nestedCommSum Ω_cut X k m := by
        intro m hm
        rw [Finset.mem_range] at hm
        exact nestedCommSum_congr X fun i _ him => by dsimp [Ω_cut]; simp [show i ≤ q by omega]
      by_cases hkq : k = 0
      · subst hkq
        cases q with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_sub, norm_neg, zero_mul, zero_add,
            Finset.range_one, Finset.sum_singleton, nestedCommSum_zero, ↓reduceIte]
          have h0 : ∑' m : ℕ,
              (if 0 ≤ m then (2 : ℝ) ^ 0 * scalarComp b0 0 m * ‖X‖ else 0) = ‖X‖ := by
            rw [tsum_eq_single 0]
            · simp [scalarComp]
            · intro m hm; simp [scalarComp, hm]
          rw [h0]
        | succ q =>
          simp only [zero_mul, zero_add, Finset.range_one, Finset.sum_singleton,
            nestedCommSum_zero, ↓reduceIte]
          have hsum0 : ∑ m ∈ Finset.range (q + 1), (if m = 0 then X else 0) = X := by
            rw [Finset.sum_eq_single 0]
            · simp
            · intro m _ hm; simp [hm]
            · simp
          rw [hsum0, sub_self, norm_zero]
          refine tsum_nonneg fun m => ?_
          split_ifs
          · have := scalarComp_nonneg hb0_nn 0 m; positivity
          · exact le_rfl
      · have hqle : q ≤ k * q + 1 := by
          have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hkq
          have := Nat.le_mul_of_pos_left q hk1
          omega
        have hsplit : ∑ m ∈ Finset.range (k * q + 1), nestedCommSum Ω_cut X k m =
            (∑ m ∈ Finset.range q, nestedCommSum Ω X k m) +
              ∑ m ∈ Finset.Ico q (k * q + 1), nestedCommSum Ω_cut X k m := by
          rw [← Finset.sum_range_add_sum_Ico _ hqle]
          congr 1
          exact Finset.sum_congr rfl fun m hm => (hagree m hm).symm
        rw [hsplit, sub_add_cancel_left, norm_neg]
        have hb_cut : ∀ i, 1 ≤ i → ‖Ω_cut i‖ ≤ b0 i := by
          intro i hi1
          have hi0 : i ≠ 0 := by omega
          dsimp [Ω_cut, b0]
          split_ifs with h1
          · simpa [hi0] using hb_le i hi1
          · simp [hb_nn i hi1]
        have hterm_le : ∀ m ∈ Finset.Ico q (k * q + 1),
            ‖nestedCommSum Ω_cut X k m‖ ≤
              (if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0) := by
          intro m hm
          have hqm : q ≤ m := (Finset.mem_Ico.mp hm).1
          simp only [hqm, ↓reduceIte]
          exact norm_nestedCommSum_le hb_cut k m
        have htail_sum : Summable (fun m : ℕ =>
            if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0) := by
          refine Summable.of_nonneg_of_le (fun m => by
            split_ifs
            · have := scalarComp_nonneg hb0_nn k m; positivity
            · exact le_rfl) (fun m => by
            split_ifs
            · exact le_rfl
            · have := scalarComp_nonneg hb0_nn k m; positivity)
            (((hsc_sum k).mul_left ((2 : ℝ) ^ k)).mul_right ‖X‖)
        calc ‖∑ m ∈ Finset.Ico q (k * q + 1), nestedCommSum Ω_cut X k m‖
            ≤ ∑ m ∈ Finset.Ico q (k * q + 1), ‖nestedCommSum Ω_cut X k m‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.Ico q (k * q + 1),
                (if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0) :=
              Finset.sum_le_sum hterm_le
          _ ≤ ∑' m : ℕ, (if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0) :=
              htail_sum.sum_le_tsum _ fun m _ => by
                split_ifs
                · have := scalarComp_nonneg hb0_nn k m; positivity
                · exact le_rfl
    refine squeeze_zero (fun _ => norm_nonneg _) hle ?_
    have hmaj : Summable (fun m : ℕ => (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖) :=
      ((hsc_sum k).mul_left ((2 : ℝ) ^ k)).mul_right ‖X‖
    have htail_eq : ∀ q : ℕ,
        (∑' m : ℕ, if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0) =
          (∑' m : ℕ, (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖) -
            ∑ m ∈ Finset.range q, (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ := by
      intro q
      have hsplit := hmaj.sum_add_tsum_nat_add q
      let f_tail : ℕ → ℝ := fun m => if q ≤ m then (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖ else 0
      have hf_tail : Summable f_tail :=
        Summable.of_nonneg_of_le (fun m => by
          dsimp [f_tail]; split_ifs
          · have := scalarComp_nonneg hb0_nn k m; positivity
          · exact le_rfl) (fun m => by
          dsimp [f_tail]; split_ifs
          · exact le_rfl
          · have := scalarComp_nonneg hb0_nn k m; positivity) hmaj
      have hshift : (∑' m : ℕ, f_tail m) =
          ∑' m : ℕ, (2 : ℝ) ^ k * scalarComp b0 k (m + q) * ‖X‖ := by
        have h1 := hf_tail.sum_add_tsum_nat_add q
        have hzero : ∑ m ∈ Finset.range q, f_tail m = 0 :=
          Finset.sum_eq_zero fun m hm => by
            rw [Finset.mem_range] at hm
            simp [f_tail, show ¬ q ≤ m by omega]
        rw [hzero, zero_add] at h1
        rw [← h1]
        refine tsum_congr fun m => ?_
        simp [f_tail, show q ≤ m + q by omega]
      change (∑' m : ℕ, f_tail m) = _
      rw [hshift]
      linarith [hsplit]
    simp_rw [htail_eq]
    have hconv := hmaj.hasSum.tendsto_sum_nat
    have hconst : Tendsto (fun _ : ℕ => ∑' m : ℕ, (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖)
        atTop (𝓝 (∑' m : ℕ, (2 : ℝ) ^ k * scalarComp b0 k m * ‖X‖)) := tendsto_const_nhds
    simpa [sub_self] using hconst.sub hconv
  have hcombine := hdiff_zero.add htend_lhs
  simpa only [sub_add_cancel, zero_add] using hcombine

/-- Elementary factorial bound: `2 ^ r / (r + 1)! ≤ 1` for all `r : ℕ`. -/
private lemma two_pow_div_factorial_succ_le_one (r : ℕ) :
    (2 : ℝ) ^ r / ((r + 1).factorial : ℝ) ≤ 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hge : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ r + 2)
    have hfac : (0 : ℝ) < ((r + 1).factorial : ℝ) := by positivity
    calc (2 : ℝ) ^ r * 2 / (((r + 2 : ℕ) : ℝ) * ((r + 1).factorial : ℝ))
        = (2 / ((r + 2 : ℕ) : ℝ)) * ((2 : ℝ) ^ r / ((r + 1).factorial : ℝ)) := by ring
      _ ≤ 1 * 1 := mul_le_mul (div_le_one_of_le₀ hge (by positivity)) ih (by positivity) zero_le_one
      _ = 1 := one_mul 1

/-- Helper: absolute summability of the 3-index Magnus Fubini family. -/
private lemma summable_magnus_fubini {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hMT : 2 * M * T < 1)
    (hbound : ∀ s, |s| ≤ T → ‖A s‖ ≤ M) {t : ℝ} (ht : |t| ≤ T) :
    let F : ℕ × (ℕ × ℕ) → QubitOp n := fun p =>
      ((1 : ℝ) / ((p.1 + 1).factorial : ℝ)) •
        nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (p.2.2 + 1) t) p.1 p.2.1
    Summable F ∧
    Summable (fun mj : ℕ × ℕ => ∑ r ∈ Finset.range (mj.1 + 1), F (r, mj)) := by
  intro F
  let ρ : ℝ := 2 * M * |t|
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < 1 := by
    have : 2 * M * |t| ≤ 2 * M * T := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith
  have hΩ_le : ∀ j, 1 ≤ j → ‖magnusTerm A j t‖ ≤ catCoef j * (M * |t|) ^ j := fun j hj =>
    (norm_magnusTerm_and_deriv_le_catCoef hA hM hT hbound j hj t ht).2
  have hΩ'_le : ∀ j, 1 ≤ j → ‖magnusDeriv A j t‖ ≤ M * ρ ^ (j - 1) := by
    intro j hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have h1 := (norm_magnusTerm_and_deriv_le_catCoef hA hM hT hbound (j' + 1) hj t ht).1
    have hcat := catCoef_le_div j'
    have hprod : ((j' + 1 : ℕ) : ℝ) * catCoef (j' + 1) ≤ (2 : ℝ) ^ j' := by
      have hjpos : (0 : ℝ) < ((j' + 1 : ℕ) : ℝ) := by positivity
      calc ((j' + 1 : ℕ) : ℝ) * catCoef (j' + 1)
          ≤ ((j' + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j' / ((j' + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hcat hjpos.le
        _ = (2 : ℝ) ^ j' := mul_div_cancel₀ _ hjpos.ne'
    calc ‖magnusDeriv A (j' + 1) t‖
        ≤ ((j' + 1 : ℕ) : ℝ) * catCoef (j' + 1) * M ^ (j' + 1) * |t| ^ j' := h1
      _ ≤ (2 : ℝ) ^ j' * M ^ (j' + 1) * |t| ^ j' := by
          have hnn : 0 ≤ M ^ (j' + 1) * |t| ^ j' := by positivity
          linarith [mul_le_mul_of_nonneg_right hprod hnn]
      _ = M * ρ ^ j' := by dsimp [ρ]; rw [pow_succ', mul_pow, mul_pow]; ring
  let B : ℕ × (ℕ × ℕ) → ℝ := fun p =>
    if p.1 ≤ p.2.1 then scalarComp catCoef p.1 p.2.1 * (M * |t|) ^ p.2.1 * (M * ρ ^ p.2.2) else 0
  have hF_le : ∀ p, ‖F p‖ ≤ B p := by
    rintro ⟨r, m, j⟩
    dsimp [F, B]
    by_cases hrm : r ≤ m
    · simp only [hrm, ↓reduceIte]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hnc := norm_nestedCommSum_le hΩ_le (X := magnusDeriv A (j + 1) t) r m
      rw [scalarComp_mul_pow catCoef (M * |t|) r m] at hnc
      have hsc_nn : 0 ≤ scalarComp catCoef r m := scalarComp_nonneg catCoef_nonneg r m
      calc (1 : ℝ) / ((r + 1).factorial : ℝ) *
            ‖nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (j + 1) t) r m‖
          ≤ (1 : ℝ) / ((r + 1).factorial : ℝ) *
              ((2 : ℝ) ^ r * ((M * |t|) ^ m * scalarComp catCoef r m) *
                ‖magnusDeriv A (j + 1) t‖) :=
            mul_le_mul_of_nonneg_left hnc (by positivity)
        _ = ((2 : ℝ) ^ r / ((r + 1).factorial : ℝ)) *
              (scalarComp catCoef r m * (M * |t|) ^ m * ‖magnusDeriv A (j + 1) t‖) := by ring
        _ ≤ 1 * (scalarComp catCoef r m * (M * |t|) ^ m * (M * ρ ^ j)) := by
            have hd := hΩ'_le (j + 1) (Nat.succ_pos j)
            simp only [add_tsub_cancel_right] at hd
            exact mul_le_mul (two_pow_div_factorial_succ_le_one r)
              (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity) zero_le_one
        _ = scalarComp catCoef r m * (M * |t|) ^ m * (M * ρ ^ j) := one_mul _
    · simp only [hrm, ↓reduceIte]
      rw [nestedCommSum_eq_zero_of_lt _ _ (by omega), smul_zero, norm_zero]
  have hB_nn : ∀ p, 0 ≤ B p := fun ⟨r, m, j⟩ => by
    dsimp [B]; split_ifs
    · have := scalarComp_nonneg catCoef_nonneg r m; positivity
    · exact le_rfl
  have hB_fin : ∀ mj : ℕ × ℕ,
      ∑ r ∈ Finset.range (mj.1 + 1), B (r, mj) =
        ((mj.1 + 1 : ℕ) : ℝ) * catCoef (mj.1 + 1) * (M * |t|) ^ mj.1 * (M * ρ ^ mj.2) := by
    rintro ⟨m, j⟩
    have heq : ∑ r ∈ Finset.range (m + 1), B (r, (m, j)) =
        (∑ r ∈ Finset.range (m + 1), scalarComp catCoef r m) *
          ((M * |t|) ^ m * (M * ρ ^ j)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrm : r ≤ m := by rw [Finset.mem_range] at hr; omega
      simp [B, hrm, mul_assoc]
    rw [heq, sum_scalarComp_catCoef m]
    ring
  have hB_sum_inner : ∀ mj : ℕ × ℕ,
      HasSum (fun r : ℕ => B (r, mj))
        (((mj.1 + 1 : ℕ) : ℝ) * catCoef (mj.1 + 1) * (M * |t|) ^ mj.1 * (M * ρ ^ mj.2)) := by
    intro mj
    rw [← hB_fin mj]
    refine hasSum_sum_of_ne_finset_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    simp [B, show ¬ r ≤ mj.1 by omega]
  have hB_outer_sum : Summable (fun mj : ℕ × ℕ =>
      ((mj.1 + 1 : ℕ) : ℝ) * catCoef (mj.1 + 1) * (M * |t|) ^ mj.1 * (M * ρ ^ mj.2)) := by
    have hgeom : Summable (fun mj : ℕ × ℕ => M * (ρ ^ mj.1 * ρ ^ mj.2)) :=
      ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_of_nonneg
        (summable_geometric_of_lt_one hρ_nn hρ_lt) (fun _ => by positivity)
        (fun _ => by positivity)).mul_left M
    refine Summable.of_nonneg_of_le (fun mj => by have := catCoef_nonneg (mj.1 + 1); positivity)
      (fun ⟨m, j⟩ => ?_) hgeom
    have hprod : ((m + 1 : ℕ) : ℝ) * catCoef (m + 1) ≤ (2 : ℝ) ^ m := by
      have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      calc ((m + 1 : ℕ) : ℝ) * catCoef (m + 1)
          ≤ ((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m / ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (catCoef_le_div m) hmpos.le
        _ = (2 : ℝ) ^ m := mul_div_cancel₀ _ hmpos.ne'
    calc ((m + 1 : ℕ) : ℝ) * catCoef (m + 1) * (M * |t|) ^ m * (M * ρ ^ j)
        ≤ (2 : ℝ) ^ m * (M * |t|) ^ m * (M * ρ ^ j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by positivity))
            (by positivity)
      _ = M * (ρ ^ m * ρ ^ j) := by dsimp [ρ]; rw [mul_pow, mul_pow]; ring
  have hB_sum : Summable B := by
    rw [← (Equiv.prodComm (ℕ × ℕ) ℕ).summable_iff]
    change Summable (fun p : (ℕ × ℕ) × ℕ => B (p.2, p.1))
    rw [summable_prod_of_nonneg (fun p => hB_nn (p.2, p.1))]
    refine ⟨fun mj => (hB_sum_inner mj).summable, ?_⟩
    simpa only [fun mj => (hB_sum_inner mj).tsum_eq] using hB_outer_sum
  have hF_sum : Summable F := Summable.of_norm_bounded hB_sum hF_le
  have hG_sum : Summable (fun mj : ℕ × ℕ => ∑ r ∈ Finset.range (mj.1 + 1), F (r, mj)) := by
    refine Summable.of_norm_bounded hB_outer_sum fun mj => ?_
    rw [← hB_fin mj]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hF_le (r, mj))
  exact ⟨hF_sum, hG_sum⟩

/-- Continuity of `X ↦ nestedCommSum Ω X r m` for fixed `Ω`. -/
private lemma continuous_nestedCommSum_right {n : ℕ} (Ω : ℕ → QubitOp n) :
    ∀ r m, Continuous (fun X : QubitOp n => nestedCommSum Ω X r m) := by
  intro r
  induction r with
  | zero =>
    intro m
    by_cases hm : m = 0
    · simp only [nestedCommSum_zero, hm, ↓reduceIte]
      exact continuous_id
    · simp [hm, continuous_const]
  | succ r ih =>
    intro m
    have hfun : (fun X : QubitOp n => nestedCommSum Ω X (r + 1) m) =
        fun X => ∑ i ∈ Finset.Icc 1 m,
          (Ω i * nestedCommSum Ω X r (m - i) - nestedCommSum Ω X r (m - i) * Ω i) :=
      funext fun X => by
        rw [nestedCommSum_succ]
        exact Finset.sum_congr rfl fun i _ => Ring.lie_def _ _
    rw [hfun]
    exact continuous_finset_sum_fun (Finset.Icc 1 m) fun i _ =>
      (continuous_const.mul (ih (m - i))).sub ((ih (m - i)).mul continuous_const)

/-- Helper: re-indexing a summable `ℕ × ℕ` family along antidiagonals. -/
private lemma tsum_magnus_antidiag_eq {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ)
    (hG_sum : Summable (fun mj : ℕ × ℕ => ∑ r ∈ Finset.range (mj.1 + 1),
      ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
        nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (mj.2 + 1) t) r mj.1)) :
    (∑' mj : ℕ × ℕ, ∑ r ∈ Finset.range (mj.1 + 1),
      ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
        nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (mj.2 + 1) t) r mj.1) = A t := by
  let G : ℕ × ℕ → QubitOp n := fun mj => ∑ r ∈ Finset.range (mj.1 + 1),
    ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
      nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (mj.2 + 1) t) r mj.1
  have hsigma_sum : Summable (fun x : Σ D : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal D} =>
      G (antidiagSigmaEquiv x)) := antidiagSigmaEquiv.summable_iff.mpr hG_sum
  calc ∑' mj : ℕ × ℕ, G mj
      = ∑' x : Σ D : ℕ, {p : ℕ × ℕ // p ∈ Finset.antidiagonal D}, G (antidiagSigmaEquiv x) :=
        (antidiagSigmaEquiv.tsum_eq G).symm
    _ = ∑' D : ℕ, ∑' p : {p : ℕ × ℕ // p ∈ Finset.antidiagonal D}, G p.1 :=
        hsigma_sum.tsum_sigma' (fun D => (hasSum_fintype _).summable)
    _ = ∑' D : ℕ, ∑ p ∈ Finset.antidiagonal D, G p := by
        refine tsum_congr fun D => ?_
        rw [tsum_fintype, Finset.univ_eq_attach, Finset.sum_attach (Finset.antidiagonal D) G]
    _ = ∑' D : ℕ, (if D = 0 then A t else 0) :=
        tsum_congr fun D => magnus_degree_slice_eq A t D
    _ = A t := by
        rw [tsum_eq_single 0]
        · simp
        · intro D hD; simp [hD]

/-- Helper: expressing the `r`-th Hadamard term of the Magnus series as a double `tsum`. -/
private lemma hadamard_magnus_term_eq {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ)
    {b : ℕ → ℝ} (hΩ_le : ∀ j, 1 ≤ j → ‖magnusTerm A j t‖ ≤ b j)
    (hb_sum : Summable (fun j : ℕ => b (j + 1)))
    (hΩ'_sum : Summable (fun j : ℕ => magnusDeriv A (j + 1) t))
    (r : ℕ)
    (hFr_sum : Summable (fun mj : ℕ × ℕ => ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
      nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (mj.2 + 1) t) r mj.1)) :
    ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow (magnusSum A t) r (magnusSumDeriv A t) =
      ∑' mj : ℕ × ℕ, ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
        nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (mj.2 + 1) t) r mj.1 := by
  have hnc_sum := hasSum_nestedCommSum_of_summable hΩ_le hb_sum (X := magnusSumDeriv A t) r
  have hsc := hnc_sum.const_smul ((1 : ℝ) / ((r + 1).factorial : ℝ))
  rw [magnusSum_eq, ← hsc.tsum_eq]
  rw [Summable.tsum_prod' hFr_sum
    (fun m => hFr_sum.comp_injective (fun _ _ h => congrArg Prod.snd h))]
  refine tsum_congr fun m => ?_
  let L : QubitOp n →L[ℝ] QubitOp n :=
    { toFun := fun X => ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
        nestedCommSum (fun i => magnusTerm A i t) X r m
      map_add' := fun X Y => by rw [nestedCommSum_add_right, smul_add]
      map_smul' := fun c X => by
        rw [RingHom.id_apply, nestedCommSum_real_smul_right, smul_comm]
      cont := (continuous_const_smul ((1 : ℝ) / ((r + 1).factorial : ℝ))).comp
        (continuous_nestedCommSum_right (fun i => magnusTerm A i t) r m) }
  rw [magnusSumDeriv_eq]
  exact (L.hasSum hΩ'_sum.hasSum).tsum_eq.symm

/-- Helper: exchanging the `r` and `(m, j)` sums for a summable 3-index family. -/
private lemma tsum_comm_three {n : ℕ} {F : ℕ × (ℕ × ℕ) → QubitOp n} (hF : Summable F) :
    (∑' r : ℕ, ∑' mj : ℕ × ℕ, F (r, mj)) = ∑' mj : ℕ × ℕ, ∑' r : ℕ, F (r, mj) := by
  have h1 := Summable.tsum_prod' hF
    (fun r => hF.comp_injective (i := fun mj => (r, mj)) (fun _ _ h => congrArg Prod.snd h))
  have hF_swap : Summable (fun p : (ℕ × ℕ) × ℕ => F (p.2, p.1)) :=
    (Equiv.prodComm (ℕ × ℕ) ℕ).summable_iff.mpr hF
  have h2 := Summable.tsum_prod' hF_swap
    (fun mj => hF_swap.comp_injective (i := fun r => (mj, r)) (fun _ _ h => congrArg Prod.snd h))
  rw [← h1, ← (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq F]
  exact h2

/-- Key ODE identity for the convergent Magnus series:
`∫₀¹ e^{x Ω(t)} Ω'(t) e^{-x Ω(t)} dx = A(t)` whenever `2 M |t| < 1`. -/
private lemma integral_conj_magnusSum_eq {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hMT : 2 * M * T < 1)
    (hbound : ∀ s, |s| ≤ T → ‖A s‖ ≤ M) {t : ℝ} (ht : |t| ≤ T) :
    ∫ x in (0 : ℝ)..1,
        NormedSpace.exp (x • magnusSum A t) * magnusSumDeriv A t *
          NormedSpace.exp ((-x) • magnusSum A t) = A t := by
  let ρ : ℝ := 2 * M * |t|
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < 1 := by
    have : 2 * M * |t| ≤ 2 * M * T := mul_le_mul_of_nonneg_left ht (by positivity)
    linarith
  have hΩ_le : ∀ j, 1 ≤ j → ‖magnusTerm A j t‖ ≤ catCoef j * (M * |t|) ^ j := fun j hj =>
    (norm_magnusTerm_and_deriv_le_catCoef hA hM hT hbound j hj t ht).2
  have hb_le : ∀ j : ℕ, catCoef (j + 1) * (M * |t|) ^ (j + 1) ≤ (M * |t|) * ρ ^ j := fun j =>
    calc catCoef (j + 1) * (M * |t|) ^ (j + 1)
        ≤ (2 : ℝ) ^ j * (M * |t|) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (catCoef_le_pow j) (by positivity)
      _ = (M * |t|) * ρ ^ j := by dsimp [ρ]; rw [pow_succ', mul_pow, mul_pow]; ring
  have hb_sum : Summable (fun j : ℕ => catCoef (j + 1) * (M * |t|) ^ (j + 1)) :=
    Summable.of_nonneg_of_le (fun j => by have := catCoef_nonneg (j + 1); positivity)
      hb_le ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left (M * |t|))
  have hΩ'_le_j : ∀ j : ℕ, ‖magnusDeriv A (j + 1) t‖ ≤ M * ρ ^ j := fun j => by
    have h1 := (norm_magnusTerm_and_deriv_le_catCoef hA hM hT hbound (j + 1) (Nat.succ_pos j)
      t ht).1
    have hprod : ((j + 1 : ℕ) : ℝ) * catCoef (j + 1) ≤ (2 : ℝ) ^ j := by
      have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      calc ((j + 1 : ℕ) : ℝ) * catCoef (j + 1)
          ≤ ((j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (catCoef_le_div j) hjpos.le
        _ = (2 : ℝ) ^ j := mul_div_cancel₀ _ hjpos.ne'
    calc ‖magnusDeriv A (j + 1) t‖
        ≤ ((j + 1 : ℕ) : ℝ) * catCoef (j + 1) * M ^ (j + 1) * |t| ^ j := h1
      _ ≤ (2 : ℝ) ^ j * M ^ (j + 1) * |t| ^ j := by
          have hnn : 0 ≤ M ^ (j + 1) * |t| ^ j := by positivity
          linarith [mul_le_mul_of_nonneg_right hprod hnn]
      _ = M * ρ ^ j := by dsimp [ρ]; rw [pow_succ', mul_pow, mul_pow]; ring
  have hΩ'_sum : Summable (fun j : ℕ => magnusDeriv A (j + 1) t) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_nn hρ_lt).mul_left M) hΩ'_le_j
  let F : ℕ × (ℕ × ℕ) → QubitOp n := fun p =>
    ((1 : ℝ) / ((p.1 + 1).factorial : ℝ)) •
      nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (p.2.2 + 1) t) p.1 p.2.1
  rcases summable_magnus_fubini hA hM hT hMT hbound ht with ⟨hF_sum, hG_sum⟩
  have hhad := hasSum_adPow_div_factorial_eq_integral (magnusSum A t) (magnusSumDeriv A t)
  rw [← hhad.tsum_eq]
  have hstep_r : ∀ r : ℕ,
      ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow (magnusSum A t) r (magnusSumDeriv A t) =
        ∑' mj : ℕ × ℕ, F (r, mj) := fun r =>
    hadamard_magnus_term_eq A t hΩ_le hb_sum hΩ'_sum r
      (hF_sum.comp_injective (i := fun mj => (r, mj)) (fun _ _ h => congrArg Prod.snd h))
  rw [tsum_congr hstep_r, tsum_comm_three hF_sum]
  have hinner_r : ∀ mj : ℕ × ℕ,
      (∑' r : ℕ, F (r, mj)) = ∑ r ∈ Finset.range (mj.1 + 1), F (r, mj) := by
    rintro ⟨m, j⟩
    have hzero : ∀ r ∉ Finset.range (m + 1), F (r, (m, j)) = 0 := fun r hr => by
      rw [Finset.mem_range] at hr
      dsimp [F]
      rw [nestedCommSum_eq_zero_of_lt _ _ (by omega), smul_zero]
    exact (hasSum_sum_of_ne_finset_zero hzero).tsum_eq
  rw [tsum_congr hinner_r]
  exact tsum_magnus_antidiag_eq A t hG_sum

/-- Lemma 2 of Appendix A (main.tex:L525–550): if `A : ℝ → QubitOp n` is continuous with
`‖A s‖ ≤ M` on `[0, t]` and `2 M t < 1`, then the time-ordered exponential `dysonSeriesLeft A t`
equals `exp (magnusSum A t)`. -/
theorem dysonSeriesLeft_eq_exp_magnusSum {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (hMt : 2 * M * t < 1)
    (hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖A s‖ ≤ M) :
    TauCeti.dysonSeriesLeft A t = NormedSpace.exp (magnusSum A t) := by
  let A_c : ℝ → QubitOp n := fun s => A (max 0 (min t s))
  have hAc_cont : Continuous A_c :=
    hA.comp (continuous_const.max (continuous_const.min continuous_id))
  have hAc_eq : ∀ s ∈ Set.Icc (0 : ℝ) t, A_c s = A s := by
    intro s hs
    dsimp [A_c]
    rw [min_eq_right hs.2, max_eq_right hs.1]
  have hAc_bound : ∀ s : ℝ, ‖A_c s‖ ≤ M := fun s =>
    hbound _ ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩
  have hT'_exists : ∃ T' : ℝ, t < T' ∧ 2 * M * T' < 1 := by
    by_cases hM0 : M = 0
    · exact ⟨t + 1, by linarith, by simp [hM0]⟩
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
      refine ⟨(t + 1 / (2 * M)) / 2, ?_, ?_⟩
      · have : t < 1 / (2 * M) := by rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      · have : 2 * M * (1 / (2 * M)) = 1 := by field_simp [hMpos.ne']
        linarith
  rcases hT'_exists with ⟨T', ht_lt, hMT'⟩
  have hT'_pos : 0 < T' := lt_of_le_of_lt ht ht_lt
  let ρ' : ℝ := 2 * M * T'
  have hρ'_nn : 0 ≤ ρ' := by dsimp [ρ']; positivity
  have hu_sum : Summable (fun j : ℕ => M * ρ' ^ j) :=
    (summable_geometric_of_lt_one hρ'_nn hMT').mul_left M
  have hΩc_deriv : ∀ s ∈ Set.Ioo (-T') T',
      HasDerivAt (magnusSum A_c) (magnusSumDeriv A_c s) s := by
    intro s hs
    have hderiv_each : ∀ j : ℕ, ∀ y ∈ Set.Ioo (-T') T',
        HasDerivAt (fun z => magnusTerm A_c (j + 1) z) (magnusDeriv A_c (j + 1) y) y :=
      fun j y _ => hasDerivAt_magnusTerm hAc_cont (j + 1) y
    have hbound_each : ∀ j : ℕ, ∀ y ∈ Set.Ioo (-T') T',
        ‖magnusDeriv A_c (j + 1) y‖ ≤ M * ρ' ^ j := by
      intro j y hy
      have hy_abs : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have h1 := (norm_magnusTerm_and_deriv_le_catCoef hAc_cont hM hT'_pos.le
        (fun z _ => hAc_bound z) (j + 1) (Nat.succ_pos j) y hy_abs).1
      have hprod : ((j + 1 : ℕ) : ℝ) * catCoef (j + 1) ≤ (2 : ℝ) ^ j := by
        have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        calc ((j + 1 : ℕ) : ℝ) * catCoef (j + 1)
            ≤ ((j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (catCoef_le_div j) hjpos.le
          _ = (2 : ℝ) ^ j := mul_div_cancel₀ _ hjpos.ne'
      have hpow_y : |y| ^ j ≤ T' ^ j := pow_le_pow_left₀ (abs_nonneg y) hy_abs j
      calc ‖magnusDeriv A_c (j + 1) y‖
          ≤ ((j + 1 : ℕ) : ℝ) * catCoef (j + 1) * M ^ (j + 1) * |y| ^ j := h1
        _ ≤ (2 : ℝ) ^ j * M ^ (j + 1) * T' ^ j := by
            have hA1 : ((j + 1 : ℕ) : ℝ) * catCoef (j + 1) * M ^ (j + 1) ≤
                (2 : ℝ) ^ j * M ^ (j + 1) :=
              mul_le_mul_of_nonneg_right hprod (by positivity)
            exact mul_le_mul hA1 hpow_y (by positivity) (by positivity)
        _ = M * ρ' ^ j := by dsimp [ρ']; rw [pow_succ', mul_pow, mul_pow]; ring
    have hsum0 : Summable (fun j : ℕ => magnusTerm A_c (j + 1) 0) := by
      simp [magnusTerm_at_zero]
    have hfun1 : magnusSum A_c = fun z => ∑' j : ℕ, magnusTerm A_c (j + 1) z :=
      funext (magnusSum_eq A_c)
    rw [hfun1, magnusSumDeriv_eq]
    exact hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hderiv_each hbound_each ⟨neg_lt_zero.mpr hT'_pos, hT'_pos⟩ hsum0 hs
  let g : ℝ → QubitOp n := fun s =>
    NormedSpace.exp (-magnusSum A_c s) * TauCeti.dysonSeriesLeft A s
  have hg_zero : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g 0 s := by
    intro s hs
    have hs_ioo : s ∈ Set.Ioo (-T') T' := ⟨by linarith [hs.1, hT'_pos], lt_of_le_of_lt hs.2 ht_lt⟩
    have hL := hasDerivAt_exp_neg_comp_eq_integral (hΩc_deriv s hs_ioo)
    have hint_eq := integral_conj_magnusSum_eq hAc_cont hM hT'_pos.le hMT'
      (fun z _ => hAc_bound z) (abs_le.mpr ⟨hs_ioo.1.le, hs_ioo.2.le⟩)
    rw [hint_eq, hAc_eq s hs] at hL
    have hR := TauCeti.hasDerivAt_dysonSeriesLeft hA s
    convert hL.mul hR using 1
    simp only [neg_mul, mul_assoc, neg_add_cancel]
  have hftc : ∫ _s in (0 : ℝ)..t, (0 : QubitOp n) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hg_zero s (by rwa [Set.uIcc_of_le ht] at hs)) (intervalIntegrable_const)
  rw [intervalIntegral.integral_zero] at hftc
  have hg0 : g 0 = 1 := by simp [g]
  have hgt : NormedSpace.exp (-magnusSum A_c t) * TauCeti.dysonSeriesLeft A t = 1 := by
    change g t = 1
    rw [← hg0]
    exact sub_eq_zero.mp hftc.symm
  have hsum_eq : magnusSum A_c t = magnusSum A t := by
    rw [magnusSum_eq, magnusSum_eq]
    refine tsum_congr fun j => (magnusTerm_congr_Icc hAc_eq (j + 1) t ⟨ht, le_rfl⟩).2
  calc TauCeti.dysonSeriesLeft A t
      = NormedSpace.exp (magnusSum A_c t) * (NormedSpace.exp (-magnusSum A_c t) *
          TauCeti.dysonSeriesLeft A t) := by
        rw [← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
          add_neg_cancel, NormedSpace.exp_zero, one_mul]
    _ = NormedSpace.exp (magnusSum A_c t) * 1 := by rw [hgt]
    _ = NormedSpace.exp (magnusSum A t) := by rw [mul_one, hsum_eq]

/-- Appendix B naive Magnus truncation bound (main.tex:L235 and main.tex:L616):
for `k`-local `B` with effective interaction degree `d`, Hermitian `A`, `0 ≤ α`, `0 ≤ t`,
and `n * α * d * t ≤ 1 / 4`,
`‖U_{BI}(t) - exp(Ω̄_q(t))‖ ≤ 2 * (2 * n * α * d * t)^(q + 1)`. -/
theorem norm_interactionUnitary_sub_exp_truncatedMagnus_naive {n k : ℕ} {A B : QubitOp n} {d : ℝ}
    (hA : A.IsHermitian) (hB : IsKLocal n k d B) {α t : ℝ} (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hsmall : (n : ℝ) * α * d * t ≤ 1 / 4) (q : ℕ) :
    ‖interactionUnitary A B α t -
        NormedSpace.exp (truncatedMagnus (interactionHam A B α) q t)‖ ≤
      2 * (2 * (n : ℝ) * α * d * t) ^ (q + 1) := by
  let Gen := interactionHam A B α
  have hGen_cont : Continuous Gen := continuous_interactionHam A B α
  have hGen_skew : ∀ s, star (Gen s) = -Gen s := interactionHam_skew hA hB.isHermitian α
  rw [interactionUnitary_eq_dysonSeriesLeft]
  by_cases hn0 : n = 0
  · subst hn0
    have hd_bound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖Gen s‖ ≤ 0 := by
      intro s _
      have h1 := norm_interactionHam_le hA hB α s
      simpa [Gen] using h1
    have hU := dysonSeriesLeft_eq_exp_magnusSum hGen_cont le_rfl ht (by norm_num) hd_bound
    have hzero_gen : ∀ s ∈ Set.Icc (0 : ℝ) t, Gen s = 0 := fun s hs =>
      norm_le_zero_iff.mp (hd_bound s hs)
    have hzero_term : ∀ j, magnusTerm Gen j t = 0 := by
      intro j
      have h1 := (magnusTerm_congr_Icc hzero_gen j t ⟨ht, le_rfl⟩).2
      rw [h1]
      clear h1 hU
      induction j using Nat.strongRecOn with
      | ind j ih =>
        match j with
        | 0 => exact magnusTerm_zero_idx _ _
        | 1 => simp [magnusTerm_one]
        | j + 2 =>
          rw [magnusTerm_succ_succ]
          have h0 : ∀ s, ∑ k ∈ Finset.Icc 1 (j + 1),
              ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm (fun _ => 0) i s else 0)
                  (0 : QubitOp 0) k (j + 1) = 0 := fun _ =>
            Finset.sum_eq_zero fun k _ => by rw [nestedCommSum_zero_right, smul_zero]
          rw [intervalIntegral.integral_congr fun s _ => h0 s, intervalIntegral.integral_zero]
    rw [hU]
    change ‖NormedSpace.exp (magnusSum Gen t) - NormedSpace.exp (truncatedMagnus Gen q t)‖ ≤ _
    simp [magnusSum_eq, truncatedMagnus_eq, hzero_term]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hd_nn : 0 ≤ d := hB.degree_nonneg hn_pos
  let M : ℝ := α * (n : ℝ) * d
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hMt_le : 2 * M * t ≤ 1 / 2 := by dsimp [M]; linarith
  have hMt_lt : 2 * M * t < 1 := by linarith
  have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖Gen s‖ ≤ M := by
    intro s _
    have h1 := norm_interactionHam_le hA hB α s
    rw [abs_of_nonneg hα] at h1
    exact h1
  have hU : TauCeti.dysonSeriesLeft Gen t = NormedSpace.exp (magnusSum Gen t) :=
    dysonSeriesLeft_eq_exp_magnusSum hGen_cont hM_nn ht hMt_lt hbound
  rw [hU]
  let r : ℝ := 2 * (n : ℝ) * α * d * t
  have hr_eq : r = 2 * M * t := by dsimp [r, M]; ring
  have hr_nn : 0 ≤ r := by dsimp [r]; positivity
  have hr_le : r ≤ 1 / 2 := by linarith
  have hr_lt : r < 1 := by linarith
  have hterm_le : ∀ j : ℕ, ‖magnusTerm Gen (j + 1) t‖ ≤ r ^ (j + 1) := by
    intro j
    have h1 := norm_magnusTerm_le hGen_cont hM_nn ht hbound (Nat.succ_pos j)
    have h2 : (2 : ℝ) ^ j * (M * t) ^ (j + 1) ≤ (2 * M * t) ^ (j + 1) := by
      have hrewrite : (2 * M * t) ^ (j + 1) = 2 * ((2 : ℝ) ^ j * (M * t) ^ (j + 1)) := by
        rw [show 2 * M * t = 2 * (M * t) by ring, mul_pow, pow_succ']; ring
      have hnn : 0 ≤ (2 : ℝ) ^ j * (M * t) ^ (j + 1) := by positivity
      linarith
    rw [hr_eq]
    exact h1.trans h2
  have hsum_norm : Summable (fun j : ℕ => magnusTerm Gen (j + 1) t) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left r)
      (fun j => by simpa [pow_succ'] using hterm_le j)
  have hsum_skew : star (magnusSum Gen t) = -magnusSum Gen t := by
    let starCLM : QubitOp n →L[ℝ] QubitOp n :=
      { toFun := star, map_add' := star_add, map_smul' := fun _ _ => by simp,
        cont := continuous_star }
    change starCLM (magnusSum Gen t) = -magnusSum Gen t
    rw [magnusSum_eq, ← (starCLM.hasSum hsum_norm.hasSum).tsum_eq, ← tsum_neg]
    exact tsum_congr fun j => (magnusTerm_skew hGen_cont hGen_skew (j + 1) t).2
  have htrunc_skew : star (truncatedMagnus Gen q t) = -truncatedMagnus Gen q t := by
    rw [truncatedMagnus_eq, star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (magnusTerm_skew hGen_cont hGen_skew j t).2
  have hdiff : magnusSum Gen t - truncatedMagnus Gen q t =
      ∑' m : ℕ, magnusTerm Gen (m + q + 1) t := by
    have hsplit := hsum_norm.sum_add_tsum_nat_add q
    have hpart : ∑ j ∈ Finset.range q, magnusTerm Gen (j + 1) t = truncatedMagnus Gen q t := by
      rw [truncatedMagnus_eq]
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ _ j₂ _ h; omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hpart] at hsplit
    rw [magnusSum_eq, ← hsplit, add_sub_cancel_left]
  calc ‖NormedSpace.exp (magnusSum Gen t) - NormedSpace.exp (truncatedMagnus Gen q t)‖
      ≤ ‖magnusSum Gen t - truncatedMagnus Gen q t‖ :=
        norm_exp_sub_exp_le_of_skew hsum_skew htrunc_skew
    _ = ‖∑' m : ℕ, magnusTerm Gen (m + q + 1) t‖ := by rw [hdiff]
    _ ≤ ∑' m : ℕ, ‖magnusTerm Gen (m + q + 1) t‖ :=
        norm_tsum_le_tsum_norm (hsum_norm.norm.comp_injective (fun _ _ h => by omega))
    _ ≤ ∑' m : ℕ, r ^ (q + 1) * r ^ m := by
        refine Summable.tsum_le_tsum (fun m => ?_)
          (hsum_norm.norm.comp_injective (fun _ _ h => by omega))
          ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left (r ^ (q + 1)))
        simpa [show m + q + 1 = q + 1 + m by omega, pow_add] using hterm_le (m + q)
    _ = r ^ (q + 1) * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    _ ≤ 2 * r ^ (q + 1) := by
        have h1mr : (1 / 2 : ℝ) ≤ 1 - r := by linarith
        have hinv : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          norm_num; linarith
        have hpow_nn : 0 ≤ r ^ (q + 1) := by positivity
        nlinarith

end MagnusConvergenceAndODE

end Papers.arxiv_2404_02966
