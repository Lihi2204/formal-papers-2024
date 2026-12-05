module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BoundedDifferences
public import Papers.arxiv_2409_11597.Defs

import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Inequalities and Middle-Layer Sampling (Sections 2 & 6)

Formalization of the concentration and sub-Gaussian / sub-exponential toolkit of `arXiv:2409.11597`:
* Hoeffding's inequality (`fact_hoeffding`) and McDiarmid's bounded differences inequality
  (`fact_bounded_diff`), reusing `CslibFrontier.Probability.{BoundedDifferences,Concentration}`.
* Sub-Gaussian and sub-exponential facts: `fact_sum_symmetric_bernoullis`, `fact_dominating`,
  `fact_bernstein`, `fact_centering`.
* Middle-layer balanced Boolean function sampling (`flipToBalanced`,
  `prop_sampling_from_middle_layer`), sub-Gaussian inner-product coupling (`cor_sub_gaussian`), and
  concentration of sums of squared correlations of balanced inner functions
  (`lem_concentration_alphas`).

## Main results

* `fact_hoeffding`, `fact_bounded_diff`
* `fact_sum_symmetric_bernoullis`, `fact_dominating`, `fact_bernstein`, `fact_centering`
* `prop_sampling_from_middle_layer`, `cor_sub_gaussian`, `lem_concentration_alphas`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Hoeffding and McDiarmid (`fact:hoeffding`, `fact:bounded-diff`) -/

/-- **Fact 2.1 (`fact:hoeffding`)**: Hoeffding's inequality for sums of independent bounded
random variables with coordinate-specific bounds `a i ≤ X_i ≤ b i`. -/
theorem fact_hoeffding {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ) (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i)
    (hscore : ∀ i x, x ∈ (p i).support → score i x ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | t ≤ |∑ i, score i (ω i) - ∑ i, pmfExpect (p i) (score i)|}).toReal ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  classical
  let clamp (i : ι) (x : α i) : ℝ := if x ∈ (p i).support then score i x else a i
  have hclamp_mem (i : ι) (x : α i) : clamp i x ∈ Set.Icc (a i) (b i) := by
    dsimp [clamp]
    split_ifs with hx
    · exact hscore i x hx
    · exact ⟨le_rfl, hab i⟩
  have hbd : HasBoundedDifferences (fun ω : ∀ i, α i => ∑ i, clamp i (ω i))
      (fun i => b i - a i) := by
    refine hasBoundedDifferences_sum fun i x y => ?_
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(hclamp_mem i x).2, (hclamp_mem i y).1],
      by linarith [(hclamp_mem i y).2, (hclamp_mem i x).1]⟩
  have hmean :
      (∑ ω : ∀ i, α i, (Cslib.Probability.PMF.pi p ω).toReal * ∑ i, clamp i (ω i)) =
        ∑ i, pmfExpect (p i) (score i) := by
    rw [sum_pi_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
    dsimp [clamp]
    split_ifs with hx
    · rfl
    · rw [((p i).apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul, zero_mul]
  have hset :
      (Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | t ≤ |∑ i, score i (ω i) - ∑ i, pmfExpect (p i) (score i)|} =
        (Cslib.Probability.PMF.pi p).toOuterMeasure
          {ω | t ≤ |(∑ i, clamp i (ω i)) -
            ∑ y : ∀ i, α i, (Cslib.Probability.PMF.pi p y).toReal * ∑ i, clamp i (y i)|} := by
    refine (Cslib.Probability.PMF.pi p).toOuterMeasure_apply_eq_of_inter_support_eq ?_
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hmean]
    refine and_congr_left fun hω => ?_
    have hsum_eq : (∑ i, clamp i (ω i)) = ∑ i, score i (ω i) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [clamp, (mem_support_pi_iff p ω).mp hω i, ↓reduceIte]
    rw [hsum_eq]
  rw [hset]
  exact hbd.pi_abs_sub_mean_ge p ht

/-- **Fact 2.2 (`fact:bounded-diff`)**: McDiarmid's bounded differences inequality on a finite
product distribution. -/
theorem fact_bounded_diff {m : ℕ} {α : Type*} [Fintype α]
    (p : Fin m → PMF α) (Ψ : (Fin m → α) → ℝ) {c : ℝ}
    (hΨ : HasBoundedDifferences Ψ (fun _ => c)) {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {X | Ψ X ≤ pmfExpect (Cslib.Probability.PMF.pi p) Ψ - ε}).toReal ≤
      Real.exp (-2 * ε ^ 2 / (m * c ^ 2)) := by
  have h := hΨ.pi_le_mean_sub p hε
  simpa [pmfExpect_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using h

/-! ### Sub-Gaussian and sub-exponential facts -/

/-- **Fact 6.2 (`fact:dominating`)**: domination preserves sub-Gaussianity. -/
theorem fact_dominating {α : Type*} [Fintype α] (D : PMF α) (X Y : α → ℝ) {t : ℝ}
    (hY : IsSubGaussian D Y t) (hdom : ∀ a ∈ D.support, |X a| ≤ |Y a|) :
    IsSubGaussian D X t := by
  refine ⟨hY.1, (Finset.sum_le_sum fun a _ => ?_).trans hY.2⟩
  by_cases ha : a ∈ D.support
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
    have hsq : X a ^ 2 ≤ Y a ^ 2 := by
      rw [← sq_abs (X a), ← sq_abs (Y a)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hdom a ha) 2
    exact div_le_div_of_nonneg_right hsq (sq_nonneg t)
  · rw [(D.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Sub-exponential domination: if `|X| ≤ |Y|` on the support of `D`, `IsSubExponential D Y t`
implies `IsSubExponential D X t`. -/
theorem isSubExponential_of_abs_le {α : Type*} [Fintype α] (D : PMF α) (X Y : α → ℝ) {t : ℝ}
    (hY : IsSubExponential D Y t) (hdom : ∀ a ∈ D.support, |X a| ≤ |Y a|) :
    IsSubExponential D X t := by
  refine ⟨hY.1, (Finset.sum_le_sum fun a _ => ?_).trans hY.2⟩
  by_cases ha : a ∈ D.support
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ENNReal.toReal_nonneg
    exact div_le_div_of_nonneg_right (hdom a ha) hY.1.le
  · rw [(D.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Squaring a sub-Gaussian random variable yields a sub-exponential random variable with squared
parameter. -/
theorem isSubExponential_sq_of_isSubGaussian {α : Type*} [Fintype α] (D : PMF α) (X : α → ℝ)
    {t : ℝ} (hX : IsSubGaussian D X t) :
    IsSubExponential D (fun a => X a ^ 2) (t ^ 2) := by
  refine ⟨sq_pos_of_pos hX.1, ?_⟩
  have h : (fun a => Real.exp (|X a ^ 2| / t ^ 2)) = fun a => Real.exp (X a ^ 2 / t ^ 2) :=
    funext fun a => by rw [abs_of_nonneg (sq_nonneg (X a))]
  exact h.symm ▸ hX.2

/-- Elementary factorial bound: `(2 * m)! ≤ (2 * m) ^ m * m!` for all `m : ℕ`. -/
private theorem two_mul_factorial_le (m : ℕ) :
    (2 * m).factorial ≤ (2 * m) ^ m * m.factorial := by
  have hdesc : (2 * m).descFactorial m ≤ (2 * m) ^ m := Nat.descFactorial_le_pow (2 * m) m
  have hmul := Nat.factorial_mul_descFactorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at hmul
  rw [← hmul, mul_comm]
  exact Nat.mul_le_mul_right _ hdesc

/-- Elementary bound `cosh θ ≤ exp (θ^2 / 2)` for all `θ : ℝ`. -/
private theorem cosh_le_exp_half_sq (θ : ℝ) :
    (Real.exp θ + Real.exp (-θ)) / 2 ≤ Real.exp (θ ^ 2 / 2) := by
  -- Use `HasSum` for `exp θ + exp (-θ)` and `2 * exp (θ^2 / 2)` (term-by-term comparison via `2^m *
  -- m! ≤ (2*m)!`).
  have hfac (m : ℕ) : (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ ((2 * m).factorial : ℝ) := by
    have hnat : 2 ^ m * m.factorial ≤ (2 * m).factorial := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.factorial_succ, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.factorial_succ, Nat.factorial_succ]
        calc 2 ^ m * 2 * ((m + 1) * m.factorial)
            = (2 * (m + 1)) * (2 ^ m * m.factorial) := by ring
          _ ≤ (2 * (m + 1)) * (2 * m).factorial := Nat.mul_le_mul_left _ ih
          _ ≤ ((2 * m + 1) + 1) * ((2 * m + 1) * (2 * m).factorial) := by
              rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega]
              exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    exact_mod_cast hnat
  have hpos_sum : HasSum (fun n : ℕ => θ ^ n / (n.factorial : ℝ)) (Real.exp θ) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp θ)
  have hneg_sum : HasSum (fun n : ℕ => (-θ) ^ n / (n.factorial : ℝ)) (Real.exp (-θ)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (-θ))
  have havg : HasSum (fun n : ℕ => (θ ^ n + (-θ) ^ n) / (2 * (n.factorial : ℝ)))
      ((Real.exp θ + Real.exp (-θ)) / 2) := by
    have h := (hpos_sum.add hneg_sum).div_const 2
    refine h.congr_fun fun n => by ring
  have hsum_even :
      HasSum (fun m : ℕ => θ ^ (2 * m) / ((2 * m).factorial : ℝ))
        ((Real.exp θ + Real.exp (-θ)) / 2) := by
    have hcomp :
        (fun m : ℕ => θ ^ (2 * m) / ((2 * m).factorial : ℝ)) =
          fun m => (θ ^ (2 * m) + (-θ) ^ (2 * m)) / (2 * ((2 * m).factorial : ℝ)) := by
      ext m
      rw [neg_pow, Even.neg_one_pow ⟨m, two_mul m⟩, one_mul]
      ring
    -- Every odd term in `havg` is `0`, so the even subsequence has the same sum.
    have hodd (n : ℕ) (hn : Odd n) : (θ ^ n + (-θ) ^ n) / (2 * (n.factorial : ℝ)) = 0 := by
      rw [neg_pow, Odd.neg_one_pow hn]
      ring
    have heven_only :
        HasSum (fun n : ℕ => if Even n then (θ ^ n + (-θ) ^ n) / (2 * (n.factorial : ℝ)) else 0)
          ((Real.exp θ + Real.exp (-θ)) / 2) := by
      refine havg.congr_fun fun n => ?_
      rcases Nat.even_or_odd n with he | ho
      · simp [he]
      · simp [Nat.not_even_iff_odd.mpr ho, hodd n ho]
    rw [hcomp]
    have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp only at h; omega
    have hrange : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => 2 * m) →
        (if Even n then (θ ^ n + (-θ) ^ n) / (2 * (n.factorial : ℝ)) else 0) = 0 := by
      intro n hn
      have hne : ¬Even n := by
        rintro ⟨m, rfl⟩
        exact hn ⟨m, by dsimp only; omega⟩
      simp [hne]
    have hpull := (hinj.hasSum_iff hrange).mpr heven_only
    simpa [Function.comp_def] using hpull
  have hrhs : HasSum (fun m : ℕ => (θ ^ 2 / 2) ^ m / (m.factorial : ℝ)) (Real.exp (θ ^ 2 / 2)) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (θ ^ 2 / 2))
  refine hasSum_le (fun m => ?_) hsum_even hrhs
  have h1 : θ ^ (2 * m) = (θ ^ 2) ^ m := by rw [pow_mul]
  rw [h1, div_pow, div_div, mul_comm ((2 : ℝ) ^ m) (m.factorial : ℝ)]
  rw [mul_comm (m.factorial : ℝ) ((2 : ℝ) ^ m)]
  exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg θ) m) (by positivity) (hfac m)

/-- **Fact 6.1 (`fact:sum-symmetric-bernoullis`)**: the sum `S` of `N ≥ 1` independent symmetric
Bernoulli (`±1`) random variables has mean `0`, variance `N`, and is sub-Gaussian with parameter
`3 * √N` (i.e. `𝔼[exp(S² / (9 N))] ≤ 2`). -/
theorem fact_sum_symmetric_bernoullis {N : ℕ} (hN : 1 ≤ N) :
    let U := PMF.uniformOfFintype (BitString N)
    let S : BitString N → ℝ := fun x => ∑ i : Fin N, signVal (x i)
    pmfExpect U S = 0 ∧
    pmfExpect U (fun x => S x ^ 2) = (N : ℝ) ∧
    IsSubGaussian U S (3 * Real.sqrt N) := by
  intro U S
  have hNpos : (0 : ℝ) < N := by positivity
  -- MGF of `S`: `𝔼_U[exp(θ * S)] ≤ exp(N * θ^2 / 2)` for every `θ : ℝ`.
  have hmgf (θ : ℝ) : pmfExpect U (fun x => Real.exp (θ * S x)) ≤ Real.exp (N * θ ^ 2 / 2) := by
    have hprod :
        pmfExpect U (fun x => Real.exp (θ * S x)) =
          ((Real.exp θ + Real.exp (-θ)) / 2) ^ N := by
      unfold U S; simp only [pmfExpect_eq_sum]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← Finset.mul_sum]
      have hexp : ∀ x : BitString N, Real.exp (θ * ∑ i : Fin N, signVal (x i)) =
          ∏ i : Fin N, Real.exp (θ * signVal (x i)) := fun x => by
        rw [Finset.mul_sum, Real.exp_sum]
      simp_rw [hexp]
      have h2N : ((2 : ℝ) ^ N)⁻¹ = ∏ _i : Fin N, (2 : ℝ)⁻¹ := by simp
      have hrhsN : ((Real.exp θ + Real.exp (-θ)) / 2) ^ N =
          ∏ _i : Fin N, ((Real.exp θ + Real.exp (-θ)) / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) => Real.exp (θ * signVal b)),
        h2N, hrhsN, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool]
      simp only [signVal_true, signVal_false, mul_neg, mul_one]
      ring
    rw [hprod]
    calc ((Real.exp θ + Real.exp (-θ)) / 2) ^ N
        ≤ (Real.exp (θ ^ 2 / 2)) ^ N :=
          pow_le_pow_left₀ (by positivity) (cosh_le_exp_half_sq θ) N
      _ = Real.exp (N * θ ^ 2 / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
  -- Mean 0.
  have hmean : pmfExpect U S = 0 := by
    unfold U S; simp only [pmfExpect_eq_sum]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h0 : ∀ i : Fin N, ∑ x : BitString N, signVal (x i) = 0 := by
      intro i
      let eFlip : BitString N ≃ BitString N :=
        (Function.Involutive.toPerm (f := fun x : BitString N => Function.update x i (!x i))
          (fun x => by ext j; by_cases hj : j = i <;> simp [hj]))
      have hneg : (∑ x : BitString N, signVal (x i)) = -(∑ x : BitString N, signVal (x i)) := by
        calc ∑ x : BitString N, signVal (x i)
            = ∑ x : BitString N, signVal ((eFlip x) i) :=
              (Fintype.sum_equiv eFlip _ _ fun _ => rfl).symm
          _ = ∑ x : BitString N, -signVal (x i) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              change signVal (Function.update x i (!x i) i) = -signVal (x i)
              simp [signVal_not]
          _ = -(∑ x : BitString N, signVal (x i)) := by rw [Finset.sum_neg_distrib]
      linarith
    simp [h0]
  -- Variance `N`.
  have hvar : pmfExpect U (fun x => S x ^ 2) = (N : ℝ) := by
    unfold U S; simp only [pmfExpect_eq_sum]
    simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum]
    have hsq : ∀ x : BitString N, (∑ i : Fin N, signVal (x i)) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, signVal (x i) * signVal (x j) := fun x => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hinner (i : Fin N) :
        (∑ x : BitString N, ∑ j : Fin N, signVal (x i) * signVal (x j)) = (2 : ℝ) ^ N := by
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single i]
      · simp [signVal_mul_self]
      · intro j _ hji
        let eFlip : BitString N ≃ BitString N :=
          (Function.Involutive.toPerm (f := fun x : BitString N => Function.update x j (!x j))
            (fun x => by ext l; by_cases hl : l = j <;> simp [hl]))
        have hneg : (∑ x : BitString N, signVal (x i) * signVal (x j)) =
            -(∑ x : BitString N, signVal (x i) * signVal (x j)) := by
          calc ∑ x : BitString N, signVal (x i) * signVal (x j)
              = ∑ x : BitString N, signVal (eFlip x i) * signVal (eFlip x j) :=
                (Fintype.sum_equiv eFlip _ _ fun _ => rfl).symm
            _ = ∑ x : BitString N, -(signVal (x i) * signVal (x j)) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                change signVal (Function.update x j (!x j) i) *
                  signVal (Function.update x j (!x j) j) = -(signVal (x i) * signVal (x j))
                simp [Function.update_of_ne (Ne.symm hji), signVal_not]
            _ = -(∑ x : BitString N, signVal (x i) * signVal (x j)) := by
                rw [Finset.sum_neg_distrib]
        linarith
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow : ((2 : ℝ) ^ N) ≠ 0 := by positivity
    field_simp
  -- Sub-Gaussianity with parameter `3 * √N` (so `(3 * √N)^2 = 9 * N`).
  refine ⟨hmean, hvar, by positivity, ?_⟩
  have ht2 : (3 * Real.sqrt N) ^ 2 = 9 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
  rw [ht2]
  -- Moment bound for each `m ≥ 1`: `𝔼_U[(S² / (9 N))^m / m!] ≤ 2 * (1 / 3)^m`.
  have hmom (m : ℕ) (hm : 1 ≤ m) :
      pmfExpect U (fun x => (S x ^ 2 / (9 * (N : ℝ))) ^ m / (m.factorial : ℝ)) ≤
        2 * (1 / 3 : ℝ) ^ m := by
    set θ : ℝ := Real.sqrt (2 * (m : ℝ) / (N : ℝ))
    have hθpos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    have hθsq : θ ^ 2 = 2 * (m : ℝ) / (N : ℝ) := Real.sq_sqrt (by positivity)
    have hpt (x : BitString N) :
        (θ * S x) ^ (2 * m) / ((2 * m).factorial : ℝ) ≤
          Real.exp (θ * S x) + Real.exp (-θ * S x) := by
      have h1 : |θ * S x| ^ (2 * m) / ((2 * m).factorial : ℝ) ≤ Real.exp |θ * S x| :=
        Real.pow_div_factorial_le_exp _ (abs_nonneg _) (2 * m)
      have h2 : |θ * S x| ^ (2 * m) = (θ * S x) ^ (2 * m) := by
        rw [pow_mul, sq_abs, ← pow_mul]
      have h3 : Real.exp |θ * S x| ≤ Real.exp (θ * S x) + Real.exp (-θ * S x) := by
        rcases le_or_gt 0 (θ * S x) with h0 | h0
        · rw [abs_of_nonneg h0]; linarith [Real.exp_pos (-θ * S x)]
        · rw [abs_of_neg h0, show -(θ * S x) = -θ * S x by ring]
          linarith [Real.exp_pos (θ * S x)]
      rw [h2] at h1
      linarith
    have hexp_bound :
        pmfExpect U (fun x => (θ * S x) ^ (2 * m) / ((2 * m).factorial : ℝ)) ≤
          2 * Real.exp (m : ℝ) := by
      have hle1 :
          pmfExpect U (fun x => (θ * S x) ^ (2 * m) / ((2 * m).factorial : ℝ)) ≤
            pmfExpect U (fun x => Real.exp (θ * S x)) +
              pmfExpect U (fun x => Real.exp (-θ * S x)) := by
        simp only [pmfExpect_eq_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hpt x) ENNReal.toReal_nonneg
      have hle2 := hmgf θ
      have hle3 := hmgf (-θ)
      have hNθ : (N : ℝ) * θ ^ 2 / 2 = (m : ℝ) := by rw [hθsq]; field_simp
      have hNθ' : (N : ℝ) * (-θ) ^ 2 / 2 = (m : ℝ) := by rw [neg_sq, hθsq]; field_simp
      rw [hNθ] at hle2
      rw [hNθ'] at hle3
      linarith
    -- Relate `(S x ^ 2 / (9 N))^m / m!` to `(θ * S x)^(2 m) / (2 m)!`.
    have hscale (x : BitString N) :
        (S x ^ 2 / (9 * (N : ℝ))) ^ m / (m.factorial : ℝ) ≤
          (Real.exp 1 / 9) ^ m * ((θ * S x) ^ (2 * m) / ((2 * m).factorial : ℝ)) / Real.exp (m : ℝ)
            := by
      have hfacR : ((2 * m).factorial : ℝ) ≤ (2 * (m : ℝ)) ^ m * (m.factorial : ℝ) := by
        exact_mod_cast two_mul_factorial_le m
      have hθ2m : (θ ^ 2) ^ m = (2 * (m : ℝ)) ^ m / (N : ℝ) ^ m := by
        rw [hθsq, div_pow]
      have hrew : (θ * S x) ^ (2 * m) = (θ ^ 2) ^ m * (S x ^ 2) ^ m := by
        rw [mul_pow, pow_mul, pow_mul]
      rw [hrew, hθ2m, show Real.exp (m : ℝ) = (Real.exp 1) ^ m by
        rw [← Real.exp_nat_mul, mul_one]]
      have hexp_ne : (Real.exp 1) ^ m ≠ 0 := by positivity
      have h9 : (9 : ℝ) ^ m ≠ 0 := by positivity
      have hNne : (N : ℝ) ^ m ≠ 0 := by positivity
      have h2m : (2 * (m : ℝ)) ^ m ≠ 0 := by positivity
      have hmfac : (m.factorial : ℝ) ≠ 0 := by positivity
      have h2mfac : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
      have hcancel :
          (Real.exp 1 / 9) ^ m * ((2 * (m : ℝ)) ^ m / (N : ℝ) ^ m * (S x ^ 2) ^ m /
            ((2 * m).factorial : ℝ)) / (Real.exp 1) ^ m =
          (S x ^ 2) ^ m / ((9 : ℝ) ^ m * (N : ℝ) ^ m) *
            ((2 * (m : ℝ)) ^ m / ((2 * m).factorial : ℝ)) := by
        rw [div_pow]
        field_simp
      rw [hcancel, div_pow, ← mul_pow]
      have hcoef : (1 : ℝ) / (m.factorial : ℝ) ≤ (2 * (m : ℝ)) ^ m / ((2 * m).factorial : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        linarith
      have hnonneg : 0 ≤ (S x ^ 2) ^ m / (9 * (N : ℝ)) ^ m := by positivity
      calc (S x ^ 2) ^ m / (9 * (N : ℝ)) ^ m / (m.factorial : ℝ)
          = (S x ^ 2) ^ m / (9 * (N : ℝ)) ^ m * (1 / (m.factorial : ℝ)) := by ring
        _ ≤ (S x ^ 2) ^ m / (9 * (N : ℝ)) ^ m * ((2 * (m : ℝ)) ^ m / ((2 * m).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoef hnonneg
    have hstep1 :
        pmfExpect U (fun x => (S x ^ 2 / (9 * (N : ℝ))) ^ m / (m.factorial : ℝ)) ≤
          ((Real.exp 1 / 9) ^ m / Real.exp (m : ℝ)) *
            pmfExpect U (fun x => (θ * S x) ^ (2 * m) / ((2 * m).factorial : ℝ)) := by
      simp only [pmfExpect_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      have h := mul_le_mul_of_nonneg_left (hscale x) (ENNReal.toReal_nonneg (a := U x))
      refine h.trans_eq ?_
      ring
    have hstep2 :
        ((Real.exp 1 / 9) ^ m / Real.exp (m : ℝ)) * (2 * Real.exp (m : ℝ)) =
          2 * (Real.exp 1 / 9) ^ m := by
      have hexpne : Real.exp (m : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    have he3 : Real.exp 1 / 9 ≤ (1 / 3 : ℝ) := by
      have hlt := Real.exp_one_lt_d9
      linarith
    calc pmfExpect U (fun x => (S x ^ 2 / (9 * (N : ℝ))) ^ m / (m.factorial : ℝ))
        ≤ ((Real.exp 1 / 9) ^ m / Real.exp (m : ℝ)) * (2 * Real.exp (m : ℝ)) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hexp_bound (by positivity))
      _ = 2 * (Real.exp 1 / 9) ^ m := hstep2
      _ ≤ 2 * (1 / 3 : ℝ) ^ m := by
          gcongr
  -- Sum the series over `m : ℕ`: `1 + ∑_{m ≥ 1} 2 * (1/3)^m = 2`.
  have hsum_exp :
      HasSum (fun m : ℕ => pmfExpect U (fun x => (S x ^ 2 / (9 * (N : ℝ))) ^ m / (m.factorial : ℝ)))
        (pmfExpect U (fun x => Real.exp (S x ^ 2 / (9 * (N : ℝ))))) := by
    simp only [pmfExpect_eq_sum]
    have hpt (x : BitString N) :
        HasSum (fun m : ℕ => (U x).toReal * ((S x ^ 2 / (9 * (N : ℝ))) ^ m / (m.factorial : ℝ)))
          ((U x).toReal * Real.exp (S x ^ 2 / (9 * (N : ℝ)))) := by
      refine HasSum.mul_left _ ?_
      simpa [Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp (S x ^ 2 / (9 * (N : ℝ))))
    simpa [Finset.mul_sum] using hasSum_sum fun x _ => hpt x
  have hgeom : HasSum (fun m : ℕ => if m = 0 then (1 : ℝ) else 2 * (1 / 3 : ℝ) ^ m) 2 := by
    have h1 : HasSum (fun m : ℕ => (1 / 3 : ℝ) ^ m) (3 / 2) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤
        1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
      norm_num at h
      exact h
    have h2 : HasSum (fun m : ℕ => 2 * (1 / 3 : ℝ) ^ m) 3 := by
      simpa [show (2 : ℝ) * (3 / 2) = 3 by norm_num] using h1.mul_left 2
    -- Subtract `1` from the `m = 0` term (`2 → 1`).
    have h0 : HasSum (fun m : ℕ => if m = 0 then (-1 : ℝ) else 0) (-1) := hasSum_ite_eq 0 (-1)
    have hsum := h2.add h0
    have hval : (3 : ℝ) + (-1 : ℝ) = 2 := by norm_num
    rw [hval] at hsum
    refine hsum.congr_fun fun m => ?_
    cases m <;> norm_num
  refine hasSum_le (fun m => ?_) hsum_exp hgeom
  cases m with
  | zero =>
    simp [pmfExpect_eq_sum, Cslib.Probability.PMF.sum_toReal]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    exact hmom (m + 1) (Nat.succ_pos m)

/-- **Fact 6.3 (`fact:bernstein`)**: Bernstein-style upper tail for a sum of independent
sub-exponential random variables with parameter `M > 0`:
`Pr[∑_{i=1}^k Z_i ≥ t] ≤ exp(-(t / M - k))`. -/
theorem fact_bernstein {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (Z : ∀ i, α i → ℝ) {M : ℝ} (hM : 0 < M)
    (hZ : ∀ i, IsSubExponential (p i) (Z i) M) {t : ℝ} :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | t ≤ ∑ i, Z i (ω i)}).toReal ≤
      Real.exp (-(t / M - (k : ℝ))) := by
  classical
  -- By Markov's inequality applied to `exp((∑ i, Z i (ω i)) / M)`.
  have hmgf : pmfExpect (Cslib.Probability.PMF.pi p)
      (fun ω => Real.exp ((∑ i, Z i (ω i)) / M)) ≤ (2 : ℝ) ^ k := by
    simp only [pmfExpect_eq_sum]
    have hprod :
        (∑ ω : ∀ i, α i, (Cslib.Probability.PMF.pi p ω).toReal *
          Real.exp ((∑ i, Z i (ω i)) / M)) =
        ∏ i : Fin k, ∑ a : α i, (p i a).toReal * Real.exp (Z i a / M) := by
      have hterm (ω : ∀ i, α i) :
          (Cslib.Probability.PMF.pi p ω).toReal * Real.exp ((∑ i, Z i (ω i)) / M) =
            ∏ i : Fin k, (p i (ω i)).toReal * Real.exp (Z i (ω i) / M) := by
        rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.sum_div, Real.exp_sum,
          Finset.prod_mul_distrib]
      simp_rw [hterm]
      exact (Fintype.prod_sum fun i a => (p i a).toReal * Real.exp (Z i a / M)).symm
    have h2k : (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) := by simp
    rw [hprod, h2k]
    gcongr with i _
    refine (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_abs_self (Z i a)) hM.le)) ENNReal.toReal_nonneg).trans ?_
    exact (hZ i).2
  have hmarkov :
      Real.exp (t / M) *
        ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ ∑ i, Z i (ω i)}).toReal ≤
        pmfExpect (Cslib.Probability.PMF.pi p) (fun ω => Real.exp ((∑ i, Z i (ω i)) / M)) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    simp only [pmfExpect_eq_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    split_ifs with hω
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hω hM.le)) ENNReal.toReal_nonneg
    · rw [mul_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hbound :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ ∑ i, Z i (ω i)}).toReal ≤
        Real.exp (-(t / M)) * (2 : ℝ) ^ k := by
    have hpos : 0 < Real.exp (t / M) := Real.exp_pos _
    have h1 := hmarkov.trans hmgf
    have h2 :
        ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | t ≤ ∑ i, Z i (ω i)}).toReal ≤
          (2 : ℝ) ^ k / Real.exp (t / M) := (le_div_iff₀' hpos).mpr h1
    refine h2.trans_eq ?_
    rw [Real.exp_neg, inv_mul_eq_div]
  refine hbound.trans ?_
  have h2le : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]]
    refine pow_le_pow_left₀ (by norm_num) ?_ k
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.exp (-(t / M)) * (2 : ℝ) ^ k
      ≤ Real.exp (-(t / M)) * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left h2le (Real.exp_pos _).le
    _ = Real.exp (-(t / M - (k : ℝ))) := by rw [← Real.exp_add]; congr 1; ring

/-- **Fact 6.4 (`fact:centering`)**: centering a sub-exponential random variable preserves
sub-exponentiality up to a constant factor `3`: if `IsSubExponential D X M`, then
`IsSubExponential D (fun a => X a - pmfExpect D X) (3 * M)`. -/
theorem fact_centering {α : Type*} [Fintype α] (D : PMF α) (X : α → ℝ) {M : ℝ}
    (hX : IsSubExponential D X M) :
    IsSubExponential D (fun a => X a - pmfExpect D X) (3 * M) := by
  have hM : 0 < M := hX.1
  -- First bound `|μ| ≤ M` using `u ≤ exp u - 1`.
  have hmu : |pmfExpect D X| ≤ M := by
    have h1 : |pmfExpect D X| ≤ pmfExpect D (fun a => |X a|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    have h2 : pmfExpect D (fun a => |X a| / M) ≤ 1 := by
      have hpt (a : α) : |X a| / M ≤ Real.exp (|X a| / M) - 1 := by
        linarith [Real.add_one_le_exp (|X a| / M)]
      calc pmfExpect D (fun a => |X a| / M)
          ≤ pmfExpect D (fun a => Real.exp (|X a| / M) - 1) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hpt a) ENNReal.toReal_nonneg
        _ = pmfExpect D (fun a => Real.exp (|X a| / M)) - 1 := by
            simp only [pmfExpect_eq_sum]
            simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one, Cslib.Probability.PMF.sum_toReal]
        _ ≤ 2 - 1 := by linarith [hX.2]
        _ = 1 := by norm_num
    have h3 : pmfExpect D (fun a => |X a|) = M * pmfExpect D (fun a => |X a| / M) := by
      simp only [pmfExpect_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by field_simp
    nlinarith
  -- Second, `exp(|X a| / (3 M)) ≤ (exp(|X a| / M) + 2) / 3` via `(y - 1)^2 * (y + 2) ≥ 0`.
  have hcube (a : α) :
      Real.exp (|X a| / (3 * M)) ≤ (Real.exp (|X a| / M) + 2) / 3 := by
    set y := Real.exp (|X a| / (3 * M))
    have hy : 0 ≤ y := (Real.exp_pos _).le
    have hy3 : y ^ 3 = Real.exp (|X a| / M) := by
      dsimp [y]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    rw [← hy3]
    nlinarith [sq_nonneg (y - 1), mul_nonneg (sq_nonneg (y - 1)) (show 0 ≤ y + 2 by linarith)]
  have hexp_third : pmfExpect D (fun a => Real.exp (|X a| / (3 * M))) ≤ 4 / 3 := by
    calc pmfExpect D (fun a => Real.exp (|X a| / (3 * M)))
        ≤ pmfExpect D (fun a => (Real.exp (|X a| / M) + 2) / 3) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hcube a) ENNReal.toReal_nonneg
      _ = (pmfExpect D (fun a => Real.exp (|X a| / M)) + 2) / 3 := by
          simp only [pmfExpect_eq_sum]
          have hrew :
              (∑ a : α, (D a).toReal * ((Real.exp (|X a| / M) + 2) / 3)) =
                (∑ a : α, ((D a).toReal * Real.exp (|X a| / M) + (D a).toReal * 2)) / 3 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ => by ring
          rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
      _ ≤ (2 + 2) / 3 := by linarith [hX.2]
      _ = 4 / 3 := by norm_num
  have hexp_one_third : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    have h1 : Real.exp 1 < (3 / 2 : ℝ) ^ 3 := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have hcube_eq : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hy : 0 ≤ Real.exp (1 / 3 : ℝ) := (Real.exp_pos _).le
    nlinarith [sq_nonneg (Real.exp (1 / 3 : ℝ) - 3 / 2),
      hcube_eq, show (0 : ℝ) ≤
        Real.exp (1 / 3 : ℝ) ^ 2 + Real.exp (1 / 3 : ℝ) * (3 / 2) + (3 / 2) ^ 2 by positivity]
  refine ⟨by positivity, ?_⟩
  calc pmfExpect D (fun a => Real.exp (|X a - pmfExpect D X| / (3 * M)))
      ≤ pmfExpect D (fun a => Real.exp (1 / 3 : ℝ) * Real.exp (|X a| / (3 * M))) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        dsimp only
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have htri : |X a - pmfExpect D X| ≤ |X a| + |pmfExpect D X| := abs_sub _ _
        have hdiv : |X a - pmfExpect D X| / (3 * M) ≤
          |X a| / (3 * M) + |pmfExpect D X| / (3 * M) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right htri (by positivity)
        have hmu3 : |pmfExpect D X| / (3 * M) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        linarith
    _ = Real.exp (1 / 3 : ℝ) * pmfExpect D (fun a => Real.exp (|X a| / (3 * M))) := by
        simp only [pmfExpect_eq_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ (3 / 2 : ℝ) * (4 / 3 : ℝ) :=
        mul_le_mul hexp_one_third hexp_third
          (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
          (by norm_num)
    _ = 2 := by norm_num

end Papers.arxiv_2409_11597
