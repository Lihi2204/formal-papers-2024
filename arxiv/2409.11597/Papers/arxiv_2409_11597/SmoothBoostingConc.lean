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

public import Papers.arxiv_2409_11597.Concentration
public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.SmoothBoostingLower
public import Papers.arxiv_2409_11597.SmoothBoostingUpper

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Boosting Upper Bound: Concentration of `G_S` (Section 8.3)

Formalization of Section 8.3 of `arXiv:2409.11597` (`BoostingProofs.tex`):
* `claim_p_concentrate` (`claim:p-concentrate`): concentration of block marginals `D_i(x)` around
  `1 / 2^n`.
* `smooth_marginal_l1_le`: exact `L²` bound `∑_{i,x} (1 / 2^n)(2^n D_i(x) - 1)² ≤ κ`.
* `claim_g_concentrates_in_expectation` (`claim:g-concentrates-in-expectation`): concentration of
  `|𝔼_D[G_S(X)]|` (both `O(√(k κ))` and `O(√k κ)`).
* `lem_g_concentrates` (`lem:g-concentrates`): for low-bias `F`, with high probability over `S`,
  `Pr_D[|G_S(X)| ≤ u] ≥ 1 - 1 / k²` for `u = ⌈10 √(k κ log k)⌉₊`.

## Main results

* `claim_p_concentrate`
* `smooth_marginal_l1_le`
* `claim_g_concentrates_in_expectation`
* `lem_g_concentrates`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-! ### Section 8.3: Concentration of `G_S` when `F` has low bias -/

/-- Uniform expectation over `BitString (k * n)` transported via `blockEquiv` to
`Fin k → BitString n`. -/
private theorem pmfExpect_uniform_blockEquiv {k n : ℕ} (g : (Fin k → BitString n) → ℝ) :
    pmfExpect (PMF.uniformOfFintype (BitString (k * n))) (fun X => g (fun i => blockOf X i)) =
      𝔼 Y : Fin k → BitString n, g Y := by
  rw [pmfExpect_eq_sum, Finset.expect_eq_sum_div_card, Finset.sum_div]
  have hcard_eq : (Fintype.card (BitString (k * n)) : ℝ) =
      ((Finset.univ : Finset (Fin k → BitString n)).card : ℝ) := by
    rw [Finset.card_univ, Fintype.card_congr (blockEquiv k n).symm]
  rw [← hcard_eq]
  refine Fintype.sum_equiv (blockEquiv k n).symm _ _ fun X => ?_
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  rfl

/-- Variance of a sum of mean-zero coordinate functions under the uniform product distribution on
`Fin k → BitString n` equals the sum of coordinate variances. -/
private theorem expect_sum_sq_of_mean_zero {k n : ℕ} (z : Fin k → BitString n → ℝ)
    (hz : ∀ i : Fin k, 𝔼 x : BitString n, z i x = 0) :
    (𝔼 Y : Fin k → BitString n, (∑ i : Fin k, z i (Y i)) ^ 2) =
      ∑ i : Fin k, 𝔼 x : BitString n, z i x ^ 2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have hpi : (𝔼 Y : Fin k → BitString n, z i (Y i) * z i (Y i)) =
        ∏ j : Fin k, 𝔼 x : BitString n, (if j = i then z i x * z i x else 1) := by
      have hpt (Y : Fin k → BitString n) :
          z i (Y i) * z i (Y i) = ∏ j : Fin k, if j = i then z i (Y j) * z i (Y j) else 1 := by
        symm
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hpt, Finset.expect_eq_sum_div_card, Finset.card_univ]
      rw [Fintype.card_pi, Nat.cast_prod,
        ← Fintype.prod_sum (fun (j : Fin k) (x : BitString n) =>
          if j = i then z i x * z i x else 1),
        ← Finset.prod_div_distrib]
    rw [hpi, Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro j _ hji
    have hpi : (𝔼 Y : Fin k → BitString n, z i (Y i) * z j (Y j)) =
        ∏ l : Fin k, 𝔼 x : BitString n,
          if l = i then z i x else if l = j then z j x else 1 := by
      have hpt (Y : Fin k → BitString n) :
          z i (Y i) * z j (Y j) =
            ∏ l : Fin k, if l = i then z i (Y l) else if l = j then z j (Y l) else 1 := by
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        rw [Finset.prod_eq_single j]
        · simp [hji]
        · intro l hl hlj
          have hli : l ≠ i := (Finset.mem_erase.mp hl).1
          simp [hli, hlj]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) h
      simp_rw [hpt, Finset.expect_eq_sum_div_card, Finset.card_univ]
      rw [Fintype.card_pi, Nat.cast_prod,
        ← Fintype.prod_sum (fun (l : Fin k) (x : BitString n) =>
          if l = i then z i x else if l = j then z j x else 1),
        ← Finset.prod_div_distrib]
    rw [hpi]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simpa using hz i
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Cauchy–Schwarz for finite `PMF` expectations: `(𝔼_D f)² ≤ 𝔼_D[f²]`. -/
private theorem sq_pmfExpect_le {α : Type*} [Fintype α] (D : PMF α) (f : α → ℝ) :
    pmfExpect D f ^ 2 ≤ pmfExpect D (fun x => f x ^ 2) := by
  have hvar : 0 ≤ pmfExpect D (fun x => (f x - pmfExpect D f) ^ 2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  set a := pmfExpect D f
  have hexp : pmfExpect D (fun x => (f x - a) ^ 2) = pmfExpect D (fun x => f x ^ 2) - a ^ 2 := by
    have hpt (x : α) : (f x - a) ^ 2 = f x ^ 2 - 2 * a * f x + a ^ 2 := by ring
    simp only [pmfExpect_eq_sum] at hpt ⊢
    simp_rw [hpt, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
    have hpull : (∑ x : α, (D x).toReal * (2 * a * f x)) = 2 * a * a := by
      change (∑ x : α, (D x).toReal * (2 * a * f x)) = 2 * a * ∑ x : α, (D x).toReal * f x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hpull]; ring
  linarith

/-- Smoothness second-moment comparison: `𝔼_D[f²] ≤ κ * 𝔼_U[f²]` for `κ`-smooth `D`. -/
private theorem pmfExpect_sq_le_of_isKappaSmooth {α : Type*} [Fintype α] [Nonempty α]
    {κ : ℝ} (D : PMF α) (hD : IsKappaSmooth κ D) (f : α → ℝ) :
    pmfExpect D (fun x => f x ^ 2) ≤ κ * pmfExpect (PMF.uniformOfFintype α) (fun x => f x ^ 2) := by
  simp only [pmfExpect_eq_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hX := hD x
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simpa [div_eq_mul_inv] using hX

/-- Grouping `∑_X D(X) * f(blockOf X i)` by `x = blockOf X i` yields `∑_x D_i(x) * f(x)`. -/
private theorem sum_marginalProb_mul {k n : ℕ} (D : PMF (BitString (k * n)))
    (i : Fin k) (f : BitString n → ℝ) :
    (∑ X : BitString (k * n), (D X).toReal * f (blockOf X i)) =
      ∑ x : BitString n, marginalProb D i x * f x := by
  simp only [marginalProb_eq_sum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_eq_single (blockOf X i)]
  · simp only [↓reduceIte, mul_one]
  · intro x _ hx; simp [hx.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Claim 8.9 (`claim:p-concentrate`)**: for any `κ`-smooth distribution `D` on
`BitString (k * n)` (`k ≥ 1`, `m = 2^n`) and `v > 0`, the fraction of pairs
`(i, x) ∈ Fin k × BitString n` with `D_i(x) ∉ [(1 - v) / m, (1 + v) / m]` is at most
`2 * κ / (v² * k)`. -/
theorem claim_p_concentrate {k n : ℕ} (hk : 1 ≤ k) {κ v : ℝ}
    (D : PMF (BitString (k * n))) (hD : IsKappaSmooth κ D) (hv : 0 < v) :
    let m := 2 ^ n
    ((Finset.univ.filter fun p : Fin k × BitString n =>
      ¬((1 - v) / (m : ℝ) ≤ marginalProb D p.1 p.2 ∧
        marginalProb D p.1 p.2 ≤ (1 + v) / (m : ℝ))).card : ℝ) / ((k : ℝ) * (m : ℝ)) ≤
      2 * κ / (v ^ 2 * (k : ℝ)) := by
  intro m
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_isKappaSmooth D hD)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Helper proving `μ ≤ κ / v²` for any bad-set family `B : Fin k → Finset (BitString n)`.
  have htail_bound (B : Fin k → Finset (BitString n))
      (hB : ∀ (i : Fin k) (x : BitString n), x ∈ B i →
        (1 + v) / (m : ℝ) ≤ marginalProb D i x ∨
          (∀ (i' : Fin k) (x' : BitString n), x' ∈ B i' →
            marginalProb D i' x' ≤ (1 - v) / (m : ℝ))) :
      ∀ (sgn : Bool),
        (∀ i x, x ∈ B i → if sgn then (1 + v) / (m : ℝ) ≤ marginalProb D i x
          else marginalProb D i x ≤ (1 - v) / (m : ℝ)) →
        (∑ i : Fin k, ((B i).card : ℝ) / (m : ℝ)) ≤ κ / v ^ 2 := by
    intro sgn hsgn
    set μ : ℝ := ∑ i : Fin k, ((B i).card : ℝ) / (m : ℝ)
    have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun i _ => by positivity
    let ℓ (X : BitString (k * n)) : ℝ := ∑ i : Fin k, if blockOf X i ∈ B i then 1 else 0
    have hED : pmfExpect D ℓ = ∑ i : Fin k, ∑ x ∈ B i, marginalProb D i x := by
      unfold ℓ; simp only [pmfExpect_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [marginalProb_eq_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      by_cases hmem : blockOf X i ∈ B i
      · simp only [hmem, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (blockOf X i)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd hmem h
      · simp only [hmem, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : blockOf X i ≠ x := fun h => hmem (h ▸ hx)
        simp [hne]
    -- Under `U`, `ℓ(X)` is a sum of independent Bernoullis with means `r_i = |B_i| / m`, variance
    -- `≤ μ`.
    let U := PMF.uniformOfFintype (BitString (k * n))
    have hEU : pmfExpect U ℓ = μ := by
      have hU_marg (i : Fin k) (x : BitString n) : marginalProb U i x = 1 / (m : ℝ) := by
        simp only [marginalProb_eq_sum]
        simp only [U, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          one_div]
        rw [← Finset.mul_sum, Finset.sum_boole]
        -- Same cardinality proof as `marginalProb_le_of_isKappaSmooth`.
        let e : BitString (k * n) ≃ (Fin k → BitString n) := (blockEquiv k n).symm
        have hbij : (Finset.univ.filter fun X : BitString (k * n) => blockOf X i = x).card =
            (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card := by
          refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
          · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; exact hX
          · intro X₁ _ X₂ _ hEq; exact e.injective hEq
          · intro Y hY
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
            exact ⟨e.symm Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [blockOf_eq, e, hY]⟩,
              by simp⟩
        rw [hbij]
        let e2 : {Y : Fin k → BitString n // Y i = x} ≃ ({j : Fin k // j ≠ i} → BitString n) :=
          { toFun := fun Y j => Y.1 j.1
            invFun := fun Z => ⟨fun j => if h : j = i then x else Z ⟨j, h⟩, by simp⟩
            left_inv := fun ⟨Y, hY⟩ => by ext j; by_cases h : j = i <;> simp [h, hY]
            right_inv := fun Z => by ext ⟨j, hj⟩; simp [hj] }
        have hcard : (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card =
            2 ^ (n * (k - 1)) := by
          rw [show (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card =
              Fintype.card {Y : Fin k → BitString n // Y i = x} from (Fintype.card_subtype _).symm,
            Fintype.card_congr e2, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
            ← pow_mul]
        rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hmul : n * (k - 1) + n = k * n := by
          have hk1 : 1 ≤ k := Fin.pos i
          calc n * (k - 1) + n = (k - 1) * n + 1 * n := by rw [mul_comm, one_mul]
            _ = (k - 1 + 1) * n := (Nat.add_mul _ _ _).symm
            _ = k * n := by rw [Nat.sub_add_cancel hk1]
        have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (n * (k - 1)) * (2 : ℝ) ^ n := by
          rw [← pow_add, hmul]
        push_cast
        rw [hpow, show (m : ℝ) = (2 : ℝ) ^ n from rfl]
        have h1' : (2 : ℝ) ^ (n * (k - 1)) ≠ 0 := by positivity
        have h2' : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp
      -- `𝔼_U[ℓ] = ∑_{i, x ∈ B_i} U_i(x) = ∑_i |B_i| / m = μ`.
      have hEU' : pmfExpect U ℓ = ∑ i : Fin k, ∑ x ∈ B i, marginalProb U i x := by
        unfold ℓ; simp only [pmfExpect_eq_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [marginalProb_eq_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        by_cases hmem : blockOf X i ∈ B i
        · simp only [hmem, ↓reduceIte, mul_one]
          rw [Finset.sum_eq_single (blockOf X i)]
          · simp
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd hmem h
        · simp only [hmem, ↓reduceIte, mul_zero]
          symm
          refine Finset.sum_eq_zero fun x hx => ?_
          have hne : blockOf X i ≠ x := fun h => hmem (h ▸ hx)
          simp [hne]
      rw [hEU']
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [hU_marg, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    -- Compute `Var_U(ℓ) ≤ μ` using `blockEquiv` product factorization.
    have hVarU : pmfExpect U (fun X => (ℓ X - μ) ^ 2) ≤ μ := by
      let r (i : Fin k) : ℝ := ((B i).card : ℝ) / (m : ℝ)
      let z (i : Fin k) (x : BitString n) : ℝ := (if x ∈ B i then 1 else 0) - r i
      have hz_mean (i : Fin k) : 𝔼 x : BitString n, z i x = 0 := by
        dsimp [z, r]
        rw [Finset.expect_sub_distrib, Fintype.expect_const, Finset.expect_eq_sum_div_card,
          Finset.sum_boole, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          show ((2 ^ n : ℕ) : ℝ) = (m : ℝ) from by dsimp [m]; norm_cast]
        simp
      have hz_sq (i : Fin k) : 𝔼 x : BitString n, z i x ^ 2 ≤ r i := by
        have h1 : (𝔼 x : BitString n, z i x ^ 2) = r i * (1 - r i) := by
          have hpt (x : BitString n) :
              z i x ^ 2 = (if x ∈ B i then (1 : ℝ) else 0) - 2 * r i * (if x ∈ B i then 1 else 0) +
                r i ^ 2 := by
            dsimp [z]; split_ifs <;> ring
          simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
            Fintype.expect_const, Finset.expect_eq_sum_div_card, Finset.sum_boole,
            Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            show ((2 ^ n : ℕ) : ℝ) = (m : ℝ) from by dsimp [m]; norm_cast]
          dsimp [r]; ring
        rw [h1]
        have hr0 : 0 ≤ r i := by positivity
        have hr1 : r i ≤ 1 := by
          dsimp [r]
          rw [div_le_one hm_pos]
          have : (B i).card ≤ 2 ^ n := by
            simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
              Finset.card_le_univ (B i)
          dsimp [m]
          exact_mod_cast this
        nlinarith
      -- Rewrite `pmfExpect U (fun X => (ℓ X - μ) ^ 2)` via `blockEquiv`.
      have hvar_eq : pmfExpect U (fun X => (ℓ X - μ) ^ 2) =
          𝔼 Y : Fin k → BitString n, (∑ i : Fin k, z i (Y i)) ^ 2 := by
        have hsub (X : BitString (k * n)) : ℓ X - μ = ∑ i : Fin k, z i (blockOf X i) := by
          dsimp [ℓ, μ, z, r]; rw [Finset.sum_sub_distrib]
        simp_rw [hsub]
        exact pmfExpect_uniform_blockEquiv (fun Y => (∑ i : Fin k, z i (Y i)) ^ 2)
      rw [hvar_eq, expect_sum_sq_of_mean_zero z hz_mean]
      exact Finset.sum_le_sum fun i _ => hz_sq i
    -- Cauchy-Schwarz + `κ`-smoothness: `|𝔼_D[ℓ] - μ| ≤ √(κ * μ)`.
    have hdiff : |pmfExpect D ℓ - μ| ≤ Real.sqrt (κ * μ) := by
      have hcs1 : |pmfExpect D ℓ - μ| ≤ pmfExpect D (fun X => |ℓ X - μ|) := by
        have h1 : pmfExpect D ℓ - μ = pmfExpect D (fun X => ℓ X - μ) := by
          simp only [pmfExpect_eq_sum]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [h1]
        simp only [pmfExpect_eq_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun X _ => ?_
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hcs2 : pmfExpect D (fun X => |ℓ X - μ|) ^ 2 ≤ pmfExpect D (fun X => (ℓ X - μ) ^ 2) := by
        simpa only [sq_abs] using sq_pmfExpect_le D (fun X => |ℓ X - μ|)
      have hsm : pmfExpect D (fun X => (ℓ X - μ) ^ 2) ≤
        κ * pmfExpect U (fun X => (ℓ X - μ) ^ 2) :=
        pmfExpect_sq_le_of_isKappaSmooth D hD (fun X => ℓ X - μ)
      have hsq_le : |pmfExpect D ℓ - μ| ^ 2 ≤ κ * μ := by
        calc |pmfExpect D ℓ - μ| ^ 2
            ≤ pmfExpect D (fun X => |ℓ X - μ|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hcs1 2
          _ ≤ pmfExpect D (fun X => (ℓ X - μ) ^ 2) := hcs2
          _ ≤ κ * pmfExpect U (fun X => (ℓ X - μ) ^ 2) := hsm
          _ ≤ κ * μ := mul_le_mul_of_nonneg_left hVarU hκ.le
      rw [← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    -- Compare with `μ + μ * v` (upper tail) or `μ - μ * v` (lower tail).
    have hμv : μ * v ≤ Real.sqrt (κ * μ) := by
      cases sgn
      · -- `false`: lower tail `D_i(x) ≤ (1 - v) / m`.
        have hle : pmfExpect D ℓ ≤ μ - μ * v := by
          rw [hED]
          calc ∑ i : Fin k, ∑ x ∈ B i, marginalProb D i x
              ≤ ∑ i : Fin k, ∑ _x ∈ B i, ((1 - v) / (m : ℝ)) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => hsgn i x hx
            _ = ∑ i : Fin k, ((B i).card : ℝ) * ((1 - v) / (m : ℝ)) := by
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
            _ = μ * (1 - v) := by
                dsimp [μ]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = μ - μ * v := by ring
        linarith [(abs_le.mp hdiff).1]
      · -- `true`: upper tail `D_i(x) ≥ (1 + v) / m`.
        have hge : μ + μ * v ≤ pmfExpect D ℓ := by
          rw [hED]
          calc μ + μ * v = μ * (1 + v) := by ring
            _ = ∑ i : Fin k, ((B i).card : ℝ) * ((1 + v) / (m : ℝ)) := by
                dsimp [μ]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin k, ∑ _x ∈ B i, ((1 + v) / (m : ℝ)) := by
                refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i : Fin k, ∑ x ∈ B i, marginalProb D i x :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => hsgn i x hx
        linarith [(abs_le.mp hdiff).2]
    -- Square `μ * v ≤ √(κ * μ)` to get `μ ≤ κ / v²`.
    rcases hμ0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have hsq : (μ * v) ^ 2 ≤ κ * μ := by
        calc (μ * v) ^ 2 ≤ (Real.sqrt (κ * μ)) ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hμ0 hv.le) hμv 2
          _ = κ * μ := Real.sq_sqrt (mul_nonneg hκ.le hμ0)
      have h1 : μ * v ^ 2 ≤ κ := by
        have : μ * (μ * v ^ 2) ≤ μ * κ := by nlinarith
        exact le_of_mul_le_mul_left this hpos
      rw [le_div_iff₀ (sq_pos_of_pos hv)]
      exact h1
  -- Apply `htail_bound` to upper and lower bad sets.
  let Bhi (i : Fin k) : Finset (BitString n) :=
    Finset.univ.filter fun x => (1 + v) / (m : ℝ) < marginalProb D i x
  let Blo (i : Fin k) : Finset (BitString n) :=
    Finset.univ.filter fun x => marginalProb D i x < (1 - v) / (m : ℝ)
  have hhi : (∑ i : Fin k, ((Bhi i).card : ℝ) / (m : ℝ)) ≤ κ / v ^ 2 :=
    htail_bound Bhi (fun i x hx => Or.inl (le_of_lt (Finset.mem_filter.mp hx).2)) true
      (fun i x hx => by simp [le_of_lt (Finset.mem_filter.mp hx).2])
  have hlo : (∑ i : Fin k, ((Blo i).card : ℝ) / (m : ℝ)) ≤ κ / v ^ 2 :=
    htail_bound Blo (fun i x hx => Or.inr fun i' x' hx' => le_of_lt (Finset.mem_filter.mp hx').2)
      false (fun i x hx => by simp [le_of_lt (Finset.mem_filter.mp hx).2])
  have hcard_le :
      ((Finset.univ.filter fun p : Fin k × BitString n =>
        ¬((1 - v) / (m : ℝ) ≤ marginalProb D p.1 p.2 ∧
          marginalProb D p.1 p.2 ≤ (1 + v) / (m : ℝ))).card : ℝ) ≤
      (∑ i : Fin k, ((Bhi i).card : ℝ)) + (∑ i : Fin k, ((Blo i).card : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    have hsplit :
        ((Finset.univ.filter fun p : Fin k × BitString n =>
          ¬((1 - v) / (m : ℝ) ≤ marginalProb D p.1 p.2 ∧
            marginalProb D p.1 p.2 ≤ (1 + v) / (m : ℝ))).card : ℝ) =
        ∑ i : Fin k, ((Finset.univ.filter fun x : BitString n =>
          ¬((1 - v) / (m : ℝ) ≤ marginalProb D i x ∧
            marginalProb D i x ≤ (1 + v) / (m : ℝ))).card : ℝ) := by
      have hnat :
          (Finset.univ.filter fun p : Fin k × BitString n =>
            ¬((1 - v) / (m : ℝ) ≤ marginalProb D p.1 p.2 ∧
              marginalProb D p.1 p.2 ≤ (1 + v) / (m : ℝ))).card =
          ∑ i : Fin k, (Finset.univ.filter fun x : BitString n =>
            ¬((1 - v) / (m : ℝ) ≤ marginalProb D i x ∧
              marginalProb D i x ≤ (1 + v) / (m : ℝ))).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨h1, rfl⟩; exact h1
        · intro p₁ h1 p₂ h2 hEq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) hEq
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨(i, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩,
            rfl⟩
      exact_mod_cast hnat
    rw [hsplit]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsub : (Finset.univ.filter fun x : BitString n =>
        ¬((1 - v) / (m : ℝ) ≤ marginalProb D i x ∧
          marginalProb D i x ≤ (1 + v) / (m : ℝ))) ⊆ Bhi i ∪ Blo i := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hx
      rw [Finset.mem_union]
      rcases hx with hlt | hgt
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hlt⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgt⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiv :
      ((∑ i : Fin k, ((Bhi i).card : ℝ)) +
        (∑ i : Fin k, ((Blo i).card : ℝ))) / ((k : ℝ) * (m : ℝ)) ≤
        2 * κ / (v ^ 2 * (k : ℝ)) := by
    have hrewrite :
        ((∑ i : Fin k, ((Bhi i).card : ℝ)) + (∑ i : Fin k, ((Blo i).card : ℝ))) /
            ((k : ℝ) * (m : ℝ)) =
          ((∑ i : Fin k, ((Bhi i).card : ℝ) / (m : ℝ)) +
            (∑ i : Fin k, ((Blo i).card : ℝ) / (m : ℝ))) / (k : ℝ) := by
      rw [← Finset.sum_div, ← Finset.sum_div]
      ring
    rw [hrewrite, div_le_iff₀ hk_pos]
    have hsum2 : (∑ i : Fin k, ((Bhi i).card : ℝ) / (m : ℝ)) +
        (∑ i : Fin k, ((Blo i).card : ℝ) / (m : ℝ)) ≤ 2 * κ / v ^ 2 := by
      have : κ / v ^ 2 + κ / v ^ 2 = 2 * κ / v ^ 2 := by ring
      linarith
    calc _ ≤ 2 * κ / v ^ 2 := hsum2
      _ = 2 * κ / (v ^ 2 * (k : ℝ)) * (k : ℝ) := by field_simp
  exact (div_le_div_of_nonneg_right hcard_le (by positivity)).trans hdiv

/-- **Exact `L²` marginal concentration lemma for `κ`-smooth distributions**:
letting `Z_i(x) = 2^n * D_i(x) - 1`, we have `V := ∑_i (1 / 2^n) ∑_x Z_i(x)² ≤ κ`, and hence
`∑_i 𝔼_D[|2^n * D_i(X^(i)) - 1|] ≤ √(k * κ) + κ`. -/
theorem smooth_marginal_l1_le {k n : ℕ} (hk : 1 ≤ k) {κ : ℝ}
    (D : PMF (BitString (k * n))) (hD : IsKappaSmooth κ D) :
    let m := 2 ^ n
    ∑ i : Fin k, ∑ x : BitString n, marginalProb D i x * |(m : ℝ) * marginalProb D i x - 1| ≤
      Real.sqrt ((k : ℝ) * κ) + κ := by
  intro m
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one (one_le_of_isKappaSmooth D hD)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let U := PMF.uniformOfFintype (BitString (k * n))
  let Z (i : Fin k) (x : BitString n) : ℝ := (m : ℝ) * marginalProb D i x - 1
  let S (X : BitString (k * n)) : ℝ := ∑ i : Fin k, Z i (blockOf X i)
  set V : ℝ := ∑ i : Fin k, 𝔼 x : BitString n, Z i x ^ 2
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun i _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  have hZ_mean (i : Fin k) : 𝔼 x : BitString n, Z i x = 0 := by
    dsimp [Z]
    rw [Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.mul_expect,
      Finset.expect_eq_sum_div_card, sum_marginalProb, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin,
      show ((2 ^ n : ℕ) : ℝ) = (m : ℝ) from by dsimp [m]; norm_cast]
    field_simp; ring
  -- `𝔼_D[S] = V`.
  have hED_S : pmfExpect D S = V := by
    have h1 : pmfExpect D S = ∑ i : Fin k, ∑ x : BitString n, marginalProb D i x * Z i x := by
      unfold S; simp only [pmfExpect_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => sum_marginalProb_mul D i (Z i)
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, show ((2 ^ n : ℕ) : ℝ) = (m : ℝ) from by dsimp [m]; norm_cast,
      Finset.sum_div]
    have hsub : ∑ x : BitString n, Z i x = 0 := by
      have := hZ_mean i
      rw [Finset.expect_eq_sum_div_card, div_eq_zero_iff] at this
      exact this.resolve_right (by positivity)
    have hpt (x : BitString n) :
        marginalProb D i x * Z i x = Z i x ^ 2 / (m : ℝ) + Z i x / (m : ℝ) := by
      dsimp [Z]; field_simp; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_div, hsub, zero_div, add_zero]
  -- `𝔼_U[S²] = V` by independence of blocks under `U`.
  have hEU_S2 : pmfExpect U (fun X => S X ^ 2) = V := by
    have hvar_eq : pmfExpect U (fun X => S X ^ 2) =
        𝔼 Y : Fin k → BitString n, (∑ i : Fin k, Z i (Y i)) ^ 2 :=
      pmfExpect_uniform_blockEquiv (fun Y => (∑ i : Fin k, Z i (Y i)) ^ 2)
    rw [hvar_eq, expect_sum_sq_of_mean_zero Z hZ_mean]
  -- `V² = 𝔼_D[S]² ≤ 𝔼_D[S²] ≤ κ * 𝔼_U[S²] = κ * V`, so `V ≤ κ`.
  have hV_le : V ≤ κ := by
    have hcs : pmfExpect D S ^ 2 ≤ pmfExpect D (fun X => S X ^ 2) := sq_pmfExpect_le D S
    have hsm : pmfExpect D (fun X => S X ^ 2) ≤ κ * pmfExpect U (fun X => S X ^ 2) :=
      pmfExpect_sq_le_of_isKappaSmooth D hD S
    rw [hED_S] at hcs
    rw [hEU_S2] at hsm
    have hsq : V ^ 2 ≤ κ * V := hcs.trans hsm
    rcases hV0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact hκ.le
    · exact le_of_mul_le_mul_right (by nlinarith) hpos
  -- Now `∑_i ∑_x D_i(x) |Z_i(x)| = (1/m) ∑_{i,x} |Z_i(x)| + (1/m) ∑_{i,x} Z_i(x)² ≤ √(k V) + V`.
  have hdecomp :
      (∑ i : Fin k, ∑ x : BitString n, marginalProb D i x * |Z i x|) ≤
        (∑ i : Fin k, 𝔼 x : BitString n, |Z i x|) + V := by
    have hpt (i : Fin k) (x : BitString n) :
        marginalProb D i x * |Z i x| ≤ |Z i x| / (m : ℝ) + Z i x ^ 2 / (m : ℝ) := by
      have h1 : marginalProb D i x = (1 + Z i x) / (m : ℝ) := by dsimp [Z]; field_simp; ring
      rw [h1, div_mul_eq_mul_div, one_add_mul, add_div]
      have h2 : Z i x * |Z i x| ≤ Z i x ^ 2 := by
        rw [← sq_abs]
        have := le_abs_self (Z i x)
        nlinarith [abs_nonneg (Z i x)]
      gcongr
    calc ∑ i : Fin k, ∑ x : BitString n, marginalProb D i x * |Z i x|
        ≤ ∑ i : Fin k, ∑ x : BitString n, (|Z i x| / (m : ℝ) + Z i x ^ 2 / (m : ℝ)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hpt i x
      _ = (∑ i : Fin k, 𝔼 x : BitString n, |Z i x|) + V := by
          dsimp [V]
          simp_rw [Finset.sum_add_distrib, Finset.expect_eq_sum_div_card,
            Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            show ((2 ^ n : ℕ) : ℝ) = (m : ℝ) from by dsimp [m]; norm_cast,
            Finset.sum_div]
  have hl1 : (∑ i : Fin k, 𝔼 x : BitString n, |Z i x|) ≤ Real.sqrt ((k : ℝ) * V) := by
    have hsq : (∑ i : Fin k, 𝔼 x : BitString n, |Z i x|) ^ 2 ≤ (k : ℝ) * V := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
        (f := fun i : Fin k => 𝔼 x : BitString n, |Z i x|)
      have h2 : ∀ i : Fin k, (𝔼 x : BitString n, |Z i x|) ^ 2 ≤ 𝔼 x : BitString n, Z i x ^ 2 := by
        intro i
        have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (BitString n)))
          (f := fun x : BitString n => |Z i x|)
        simp_rw [sq_abs] at hcs
        simp_rw [Finset.expect_eq_sum_div_card]
        rw [div_pow]
        have hc : (0 : ℝ) < ((Finset.univ : Finset (BitString n)).card : ℝ) := by
          simp [Fintype.card_bool, Fintype.card_fin]
        rw [div_le_div_iff₀ (by positivity) hc]
        nlinarith
      calc (∑ i : Fin k, 𝔼 x : BitString n, |Z i x|) ^ 2
          ≤ (k : ℝ) * ∑ i : Fin k, (𝔼 x : BitString n, |Z i x|) ^ 2 := by simpa using h1
        _ ≤ (k : ℝ) * V :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) (by positivity)
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => Finset.expect_nonneg fun _ _ => abs_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hsqrt_le : Real.sqrt ((k : ℝ) * V) ≤ Real.sqrt ((k : ℝ) * κ) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV_le (by positivity))
  linarith

/-- **Claim 8.10 (`claim:g-concentrates-in-expectation`)**: for `k ≥ 1`, `m = 2^n`,
`κ`-smooth `D`, and low-bias `F` (`|𝔼_D[F]| ≤ 1 / √k`):
1. (Sharper bound for `κ ≤ k`): with probability at least `1 - 2 * exp(-m / (k * κ))`,
   `|𝔼_D[G_S(X)]| ≤ 6 * √(k * κ)`.
2. (Paper statement): with probability at least `1 - 2 * exp(-m / k)`,
   `|𝔼_D[G_S(X)]| ≤ 6 * √k * κ`. -/
theorem claim_g_concentrates_in_expectation {k n : ℕ} (hk : 1 ≤ k)
    (F : BooleanFunction (k * n)) {κ : ℝ} (D : PMF (BitString (k * n)))
    (hD : IsKappaSmooth κ D) (hκk : κ ≤ (k : ℝ))
    (hbias : |pmfExpect D (fun X => signVal (F X))| ≤ 1 / Real.sqrt k) :
    let m := 2 ^ n
    let Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
    let Ψ : (Fin m → BitString (k * n)) → ℝ :=
      fun S => pmfExpect D (fun X => sumEst (fun j => (S j, F (S j))) X)
    ((Dm.toOuterMeasure {S | 6 * Real.sqrt ((k : ℝ) * κ) < |Ψ S|}).toReal ≤
        2 * Real.exp (-(m : ℝ) / ((k : ℝ) * κ))) ∧
    ((Dm.toOuterMeasure {S | 6 * Real.sqrt k * κ < |Ψ S|}).toReal ≤
        2 * Real.exp (-(m : ℝ) / (k : ℝ))) := by
  intro m Dm Ψ
  have hκ1 : 1 ≤ κ := one_le_of_isKappaSmooth D hD
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  -- First bound `|𝔼_S[Ψ S]| ≤ 3 * √(k * κ)`.
  have hmean_bound : |pmfExpect Dm Ψ| ≤ 3 * Real.sqrt ((k : ℝ) * κ) := by
    have hmean_eq : pmfExpect Dm Ψ =
        pmfExpect D (fun X => signVal (F X) * ∑ i : Fin k, (1 - (1 -
          marginalProb D i (blockOf X i)) ^ m)) := by
      have hL : pmfExpect Dm Ψ =
          ∑ i : Fin k, ∑ x : BitString n,
            marginalProb D i x * condMean D F i x * (1 - (1 - marginalProb D i x) ^ m) := by
        rw [pmfExpect_eq_sum]; unfold Ψ
        simp_rw [expect_sumEst_eq, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hpull :
            (∑ S : Fin m → BitString (k * n),
              (Dm S).toReal * (marginalProb D i x * trainEst (fun j => (S j, F (S j))) i x)) =
            marginalProb D i x * ∑ S : Fin m → BitString (k * n),
              (Dm S).toReal * trainEst (fun j => (S j, F (S j))) i x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
        rw [hpull, sum_pi_trainEst_eq]; ring
      rw [hL]
      symm
      simp only [pmfExpect_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp_rw [marginalProb_mul_condMean]
      simp only [condMeanSum_eq_sum]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_eq_single (blockOf X i)]
      · simp only [↓reduceIte]; ring
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmean_eq]
    set c₀ : ℝ := 1 - (1 - 1 / (m : ℝ)) ^ m
    have hc₀_le1 : |c₀| ≤ 1 := by
      have h0 : 0 ≤ (1 - 1 / (m : ℝ)) ^ m := pow_nonneg (by
        have : (1 : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]
          have : 1 ≤ m := Nat.one_le_pow n 2 (by norm_num)
          exact_mod_cast this
        linarith) m
      have h1 : (1 - 1 / (m : ℝ)) ^ m ≤ 1 := pow_le_one₀ (by
        have : (1 : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]
          have : 1 ≤ m := Nat.one_le_pow n 2 (by norm_num)
          exact_mod_cast this
        linarith) (sub_le_self 1 (by positivity))
      rw [abs_of_nonneg (by linarith)]; linarith
    -- `|(1 - (1 - p)^m) - c₀| ≤ |m * p - 1|` for all `p ∈ [0, 1]` (via `|b^m - a^m| ≤ m * |b -
    -- a|`).
    have hlip (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
        |(1 - (1 - p) ^ m) - c₀| ≤ |(m : ℝ) * p - 1| := by
      have hsub : (1 - (1 - p) ^ m) - c₀ = (1 - 1 / (m : ℝ)) ^ m - (1 - p) ^ m := by
        dsimp [c₀]; ring
      rw [hsub]
      have hpow_lip : ∀ (a b : ℝ), 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
          ∀ r : ℕ, |a ^ r - b ^ r| ≤ (r : ℝ) * |a - b| := by
        intro a b ha0 ha1 hb0 hb1 r
        induction r with
        | zero => simp
        | succ r ih =>
          have hstep : a ^ (r + 1) - b ^ (r + 1) = a * (a ^ r - b ^ r) + (a - b) * b ^ r := by ring
          rw [hstep]
          have h1 : |a * (a ^ r - b ^ r)| ≤ |a ^ r - b ^ r| := by
            rw [abs_mul, abs_of_nonneg ha0]
            exact mul_le_of_le_one_left (abs_nonneg _) ha1
          have h2 : |(a - b) * b ^ r| ≤ |a - b| := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hb0 r)]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hb0 hb1)
          have := (abs_add_le _ _).trans (add_le_add h1 h2)
          push_cast; linarith
      have hm1 : 1 ≤ m := Nat.one_le_pow n 2 (by norm_num)
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h1m : 0 ≤ 1 - 1 / (m : ℝ) := by
        have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; exact hm1R
        linarith
      have h1m_pos : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      have h := hpow_lip (1 - 1 / (m : ℝ)) (1 - p) h1m (by linarith)
        (by linarith) (by linarith) m
      refine h.trans_eq ?_
      have heq : (1 - 1 / (m : ℝ)) - (1 - p) = p - 1 / (m : ℝ) := by ring
      rw [heq, show (m : ℝ) * |p - 1 / (m : ℝ)| = |(m : ℝ) * (p - 1 / (m : ℝ))| by
        rw [abs_mul, abs_of_pos hm_pos], mul_sub, mul_one_div_cancel hm_pos.ne']
    have htri :
        |pmfExpect D (fun X => signVal (F X) *
            ∑ i : Fin k, (1 - (1 - marginalProb D i (blockOf X i)) ^ m))| ≤
        |c₀ * (k : ℝ) * pmfExpect D (fun X => signVal (F X))| +
          ∑ i : Fin k, ∑ x : BitString n,
            marginalProb D i x * |(m : ℝ) * marginalProb D i x - 1| := by
      have hrew :
          pmfExpect D (fun X => signVal (F X) *
              ∑ i : Fin k, (1 - (1 - marginalProb D i (blockOf X i)) ^ m)) =
            c₀ * (k : ℝ) * pmfExpect D (fun X => signVal (F X)) +
              pmfExpect D (fun X => signVal (F X) *
                ∑ i : Fin k, ((1 - (1 - marginalProb D i (blockOf X i)) ^ m) - c₀)) := by
        simp only [pmfExpect_eq_sum]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun X _ => ?_
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [hrew]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have habs_le :
          |pmfExpect D (fun X => signVal (F X) *
              ∑ i : Fin k, ((1 - (1 - marginalProb D i (blockOf X i)) ^ m) - c₀))| ≤
            pmfExpect D (fun X => ∑ i : Fin k,
              |(m : ℝ) * marginalProb D i (blockOf X i) - 1|) := by
        simp only [pmfExpect_eq_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, abs_mul, abs_signVal, one_mul]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
          hlip _ (marginalProb_nonneg D i _) (marginalProb_le_one D i _))
      refine habs_le.trans_eq ?_
      simp only [pmfExpect_eq_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ =>
        sum_marginalProb_mul D i (fun x => |(m : ℝ) * marginalProb D i x - 1|)
    have hterm1 : |c₀ * (k : ℝ) * pmfExpect D (fun X => signVal (F X))| ≤ Real.sqrt k := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg hk0]
      have h1 : |c₀| * (k : ℝ) * |pmfExpect D (fun X => signVal (F X))| ≤
          1 * (k : ℝ) * (1 / Real.sqrt k) := by
        have := mul_le_mul hc₀_le1 le_rfl (Nat.cast_nonneg k) zero_le_one
        exact mul_le_mul this hbias (abs_nonneg _) (by positivity)
      have h2 : 1 * (k : ℝ) * (1 / Real.sqrt k) = Real.sqrt k := by
        have hs : Real.sqrt k * Real.sqrt k = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have hsp : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
        field_simp; linarith
      linarith
    have hterm2' :
        ∑ i : Fin k, ∑ x : BitString n,
          marginalProb D i x * |(m : ℝ) * marginalProb D i x - 1| ≤
          Real.sqrt ((k : ℝ) * κ) + κ := by
      simpa [m] using smooth_marginal_l1_le hk D hD
    have hsqrt_k : Real.sqrt k ≤ Real.sqrt ((k : ℝ) * κ) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hκ_le : κ ≤ Real.sqrt ((k : ℝ) * κ) := by
      calc κ = Real.sqrt (κ ^ 2) := (Real.sqrt_sq hκ0.le).symm
        _ ≤ Real.sqrt ((k : ℝ) * κ) := Real.sqrt_le_sqrt (by nlinarith)
    linarith
  -- Apply two-sided McDiarmid (`HasBoundedDifferences.pi_le_mean_sub` & `pi_le_mean_add`).
  have hbd := hasBoundedDifferences_expect_sumEst (m := m) D hD F
  have hm_eq : (m : ℝ) = (2 : ℝ) ^ n := by dsimp [m]; norm_cast
  have hsum_bd : (∑ _j : Fin m, (4 * (k : ℝ) * κ / (2 : ℝ) ^ n) ^ 2) =
      16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hm_eq]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have htwo_sided (t : ℝ) (ht : 0 ≤ t) :
      (Dm.toOuterMeasure {S | |pmfExpect Dm Ψ| + t < |Ψ S|}).toReal ≤
        2 * Real.exp (-2 * t ^ 2 / (16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ))) := by
    have hsub : {S | |pmfExpect Dm Ψ| + t < |Ψ S|} ⊆
        {S | pmfExpect Dm Ψ + t ≤ Ψ S} ∪ {S | Ψ S ≤ pmfExpect Dm Ψ - t} := by
      intro S hS
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hS ⊢
      rcases le_or_gt 0 (Ψ S) with h | h
      · left; rw [abs_of_nonneg h] at hS
        linarith [le_abs_self (pmfExpect Dm Ψ)]
      · right; rw [abs_of_neg h] at hS
        linarith [neg_le_abs (pmfExpect Dm Ψ)]
    have h1 := hbd.pi_ge_mean_add (fun _ : Fin m => D) ht
    have h2 := hbd.pi_le_mean_sub (fun _ : Fin m => D) ht
    rw [hsum_bd] at h1 h2
    have hunion :
        (Dm.toOuterMeasure {S | |pmfExpect Dm Ψ| + t < |Ψ S|}).toReal ≤
          (Dm.toOuterMeasure {S | pmfExpect Dm Ψ + t ≤ Ψ S}).toReal +
            (Dm.toOuterMeasure {S | Ψ S ≤ pmfExpect Dm Ψ - t}).toReal := by
      have hm1 := Dm.toOuterMeasure.mono hsub
      have hm2 := MeasureTheory.measure_union_le
        (μ := Dm.toOuterMeasure) {S | pmfExpect Dm Ψ + t ≤ Ψ S} {S | Ψ S ≤ pmfExpect Dm Ψ - t}
      have hfin1 := Cslib.Probability.PMF.toOuterMeasure_ne_top Dm {S | pmfExpect Dm Ψ + t ≤ Ψ S}
      have hfin2 := Cslib.Probability.PMF.toOuterMeasure_ne_top Dm {S | Ψ S ≤ pmfExpect Dm Ψ - t}
      rw [← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) (hm1.trans hm2)
    change (Dm.toOuterMeasure {S | pmfExpect Dm Ψ + t ≤ Ψ S}).toReal ≤ _ at h1
    change (Dm.toOuterMeasure {S | Ψ S ≤ pmfExpect Dm Ψ - t}).toReal ≤ _ at h2
    linarith
  constructor
  · -- Part 1: `t = 3 * √(k * κ)`.
    have hsub1 : {S | 6 * Real.sqrt ((k : ℝ) * κ) < |Ψ S|} ⊆
        {S | |pmfExpect Dm Ψ| + 3 * Real.sqrt ((k : ℝ) * κ) < |Ψ S|} := by
      intro S hS; simp only [Set.mem_ofPred_eq] at hS ⊢; linarith
    have hmono1 : (Dm.toOuterMeasure {S | 6 * Real.sqrt ((k : ℝ) * κ) < |Ψ S|}).toReal ≤
        (Dm.toOuterMeasure {S | |pmfExpect Dm Ψ| + 3 * Real.sqrt ((k : ℝ) * κ) < |Ψ S|}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Dm.toOuterMeasure.mono hsub1)
    refine hmono1.trans ((htwo_sided (3 * Real.sqrt ((k : ℝ) * κ)) (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsq : (3 * Real.sqrt ((k : ℝ) * κ)) ^ 2 = 9 * ((k : ℝ) * κ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    have heq : -2 * (9 * ((k : ℝ) * κ)) / (16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ)) =
        -(9 / 8 : ℝ) * ((m : ℝ) / ((k : ℝ) * κ)) := by
      field_simp; ring
    rw [heq, neg_div]
    have : 0 ≤ (m : ℝ) / ((k : ℝ) * κ) := by positivity
    linarith
  · -- Part 2: `t = 3 * √k * κ` (valid since `3 * √(k * κ) ≤ 3 * √k * κ`).
    have h3 : 3 * Real.sqrt ((k : ℝ) * κ) ≤ 3 * Real.sqrt k * κ := by
      have : Real.sqrt ((k : ℝ) * κ) ≤ Real.sqrt k * κ := by
        rw [Real.sqrt_mul hk_pos.le]
        have : Real.sqrt κ ≤ κ := by
          have := Real.sqrt_le_sqrt (show κ ≤ κ ^ 2 by nlinarith)
          rwa [Real.sqrt_sq hκ0.le] at this
        exact mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
      linarith
    have hsub2 : {S | 6 * Real.sqrt k * κ < |Ψ S|} ⊆
        {S | |pmfExpect Dm Ψ| + 3 * Real.sqrt k * κ < |Ψ S|} := by
      intro S hS; simp only [Set.mem_ofPred_eq] at hS ⊢; linarith
    have hmono2 : (Dm.toOuterMeasure {S | 6 * Real.sqrt k * κ < |Ψ S|}).toReal ≤
        (Dm.toOuterMeasure {S | |pmfExpect Dm Ψ| + 3 * Real.sqrt k * κ < |Ψ S|}).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (Dm.toOuterMeasure.mono hsub2)
    refine hmono2.trans ((htwo_sided (3 * Real.sqrt k * κ) (by positivity)).trans ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hsq : (3 * Real.sqrt k * κ) ^ 2 = 9 * (k : ℝ) * κ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk_pos.le]; ring
    rw [hsq]
    have heq : -2 * (9 * (k : ℝ) * κ ^ 2) / (16 * (k : ℝ) ^ 2 * κ ^ 2 / (m : ℝ)) =
        -(9 / 8 : ℝ) * ((m : ℝ) / (k : ℝ)) := by
      field_simp; ring
    rw [heq, neg_div]
    have : 0 ≤ (m : ℝ) / (k : ℝ) := by positivity
    linarith

/-- **Lemma 8.8 (`lem:g-concentrates`)**: for `k ≥ 3`, `m = 2^n`, `κ`-smooth `D` with
`κ ≤ k`, low-bias `F` (`|𝔼_D[F]| ≤ 1 / √k`), and `u := ⌈10 * √(k * κ * log k)⌉₊`, with probability
at least `1 - 2 * exp(-m / (k * κ))` over `S ~ D^m`, `Pr_D[|G_S(X)| ≤ u] ≥ 1 - 1 / k²`. -/
theorem lem_g_concentrates {k n : ℕ} (hk : 3 ≤ k)
    (F : BooleanFunction (k * n)) {κ : ℝ} (D : PMF (BitString (k * n)))
    (hD : IsKappaSmooth κ D) (hκk : κ ≤ (k : ℝ))
    (hbias : |pmfExpect D (fun X => signVal (F X))| ≤ 1 / Real.sqrt k) :
    let m := 2 ^ n
    let u : ℕ := ⌈10 * Real.sqrt ((k : ℝ) * κ * Real.log k)⌉₊
    ((Cslib.Probability.PMF.pi (fun _ : Fin m => D)).toOuterMeasure
      {S | pmfProb D (fun X => |sumEst (fun j => (S j, F (S j))) X| ≤ (u : ℝ)) <
        1 - 1 / (k : ℝ) ^ 2}).toReal ≤
      2 * Real.exp (-(m : ℝ) / ((k : ℝ) * κ)) := by
  intro m u
  have hk1 : 1 ≤ k := by omega
  have hκ1 : 1 ≤ κ := one_le_of_isKappaSmooth D hD
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log k := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hle : Real.exp 1 ≤ (k : ℝ) := le_of_lt (lt_of_lt_of_le he h3)
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hle
  set Dm := Cslib.Probability.PMF.pi (fun _ : Fin m => D)
  set U := PMF.uniformOfFintype (BitString (k * n))
  -- Show that whenever `|𝔼_D[G_S]| ≤ 6 * √(k * κ)`, `Pr_D[|G_S(X)| > u] ≤ 1 / k²`.
  have hdet (S : Fin m → BitString (k * n))
      (hmean : |pmfExpect D (fun X => sumEst (fun j => (S j, F (S j))) X)| ≤
        6 * Real.sqrt ((k : ℝ) * κ)) :
      1 - 1 / (k : ℝ) ^ 2 ≤
        pmfProb D (fun X => |sumEst (fun j => (S j, F (S j))) X| ≤ (u : ℝ)) := by
    let gS (i : Fin k) (x : BitString n) : ℝ := trainEst (fun j => (S j, F (S j))) i x
    let GS (X : BitString (k * n)) : ℝ := sumEst (fun j => (S j, F (S j))) X
    -- `|𝔼_D[G_S] - 𝔼_U[G_S]| ≤ √(k * κ)` (eq. `eq:expectations-close`).
    have hclose : |pmfExpect D GS - pmfExpect U GS| ≤ Real.sqrt ((k : ℝ) * κ) := by
      set μU := pmfExpect U GS
      have hvarU : pmfExpect U (fun X => (GS X - μU) ^ 2) ≤ (k : ℝ) := by
        let z (i : Fin k) (x : BitString n) : ℝ := gS i x - 𝔼 y : BitString n, gS i y
        have hz_mean (i : Fin k) : 𝔼 x : BitString n, z i x = 0 := by
          dsimp [z]; rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
        have hz_sq (i : Fin k) : 𝔼 x : BitString n, z i x ^ 2 ≤ 1 := by
          have hle1 : ∀ x : BitString n, gS i x ^ 2 ≤ 1 := fun x => by
            have := abs_trainEst_le_one (fun j => (S j, F (S j))) i x
            rw [← sq_abs]; nlinarith [abs_nonneg (gS i x)]
          have hsub :
              (𝔼 x : BitString n, z i x ^ 2) =
                (𝔼 x : BitString n, gS i x ^ 2) - (𝔼 x : BitString n, gS i x) ^ 2 := by
            set a := 𝔼 x : BitString n, gS i x
            have hpt (x : BitString n) : z i x ^ 2 = gS i x ^ 2 - 2 * a * gS i x + a ^ 2 := by
              dsimp [z, a]; ring
            simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
              Fintype.expect_const]
            change (𝔼 x : BitString n, gS i x ^ 2) - 2 * a * a + a ^ 2 = _
            ring
          rw [hsub]
          have h1 : (𝔼 x : BitString n, gS i x ^ 2) ≤ 1 := by
            calc 𝔼 x : BitString n, gS i x ^ 2 ≤ 𝔼 _x : BitString n, (1 : ℝ) :=
                  Finset.expect_le_expect fun x _ => hle1 x
              _ = 1 := Fintype.expect_const 1
          nlinarith [sq_nonneg (𝔼 x : BitString n, gS i x)]
        have hμU_eq : μU = ∑ i : Fin k, 𝔼 x : BitString n, gS i x := by
          dsimp [μU, GS]; simp only [pmfExpect_eq_sum, sumEst_eq_sum]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.expect_eq_sum_div_card]
          -- Sum over `BitString (k * n)` by grouping `blockOf X i`.
          have h1 :
              (∑ X : BitString (k * n), (U X).toReal * gS i (blockOf X i)) =
                ∑ x : BitString n, marginalProb U i x * gS i x :=
            sum_marginalProb_mul U i (gS i)
          rw [h1]
          have hU_m (x : BitString n) : marginalProb U i x = 1 / (m : ℝ) := by
            -- Equal marginals: compute via `blockEquiv` and `Finset.sum_const`.
            simp only [marginalProb_eq_sum]
            simp only [U, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              one_div]
            rw [← Finset.mul_sum, Finset.sum_boole]
            let e : BitString (k * n) ≃ (Fin k → BitString n) := (blockEquiv k n).symm
            have hbij : (Finset.univ.filter fun X : BitString (k * n) => blockOf X i = x).card =
                (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card := by
              refine Finset.card_bij (fun X _ => e X) ?_ ?_ ?_
              · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ,
                true_and] at hX ⊢; exact hX
              · intro X₁ _ X₂ _ hEq; exact e.injective hEq
              · intro Y hY
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
                exact ⟨e.symm Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [blockOf_eq, e,
                  hY]⟩,
                  by simp⟩
            rw [hbij]
            let e2 : {Y : Fin k → BitString n // Y i = x} ≃ ({j : Fin k // j ≠ i} → BitString n) :=
              { toFun := fun Y j => Y.1 j.1
                invFun := fun Z => ⟨fun j => if h : j = i then x else Z ⟨j, h⟩, by simp⟩
                left_inv := fun ⟨Y, hY⟩ => by ext j; by_cases h : j = i <;> simp [h, hY]
                right_inv := fun Z => by ext ⟨j, hj⟩; simp [hj] }
            have hcard : (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card =
                2 ^ (n * (k - 1)) := by
              rw [show (Finset.univ.filter fun Y : Fin k → BitString n => Y i = x).card =
                  Fintype.card {Y : Fin k →
                    BitString n // Y i = x} from (Fintype.card_subtype _).symm,
                Fintype.card_congr e2, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique,
                ← pow_mul]
            rw [hcard, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            have hmul : n * (k - 1) + n = k * n := by
              calc n * (k - 1) + n = (k - 1) * n + 1 * n := by rw [mul_comm, one_mul]
                _ = (k - 1 + 1) * n := (Nat.add_mul _ _ _).symm
                _ = k * n := by rw [Nat.sub_add_cancel hk1]
            have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (n * (k - 1)) * (2 : ℝ) ^ n := by
              rw [← pow_add, hmul]
            push_cast
            rw [hpow, show (m : ℝ) = (2 : ℝ) ^ n from by dsimp [m]; norm_cast]
            have h1' : (2 : ℝ) ^ (n * (k - 1)) ≠ 0 := by positivity
            have h2' : (2 : ℝ) ^ n ≠ 0 := by positivity
            field_simp
          simp_rw [hU_m, one_div, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin,
            show ((2 ^ n : ℕ) : ℝ) = (m : ℝ) from rfl, inv_mul_eq_div]
        have hvar_eq : pmfExpect U (fun X => (GS X - μU) ^ 2) =
            𝔼 Y : Fin k → BitString n, (∑ i : Fin k, z i (Y i)) ^ 2 := by
          have hsub (X : BitString (k * n)) : GS X - μU = ∑ i : Fin k, z i (blockOf X i) := by
            rw [hμU_eq]; dsimp [GS, z]; rw [sumEst_eq_sum, Finset.sum_sub_distrib]
          simp_rw [hsub]
          exact pmfExpect_uniform_blockEquiv (fun Y => (∑ i : Fin k, z i (Y i)) ^ 2)
        rw [hvar_eq, expect_sum_sq_of_mean_zero z hz_mean]
        calc ∑ i : Fin k, 𝔼 x : BitString n, z i x ^ 2 ≤ ∑ _i : Fin k, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => hz_sq i
          _ = (k : ℝ) := by simp
      -- Cauchy-Schwarz + `κ`-smoothness.
      have hcs1 : |pmfExpect D GS - μU| ≤ pmfExpect D (fun X => |GS X - μU|) := by
        have h1 : pmfExpect D GS - μU = pmfExpect D (fun X => GS X - μU) := by
          simp only [pmfExpect_eq_sum]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            Cslib.Probability.PMF.sum_toReal, one_mul]
        rw [h1]
        simp only [pmfExpect_eq_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hcs2 : pmfExpect D (fun X => |GS X - μU|) ^ 2 ≤
          pmfExpect D (fun X => (GS X - μU) ^ 2) := by
        simpa only [sq_abs] using sq_pmfExpect_le D (fun X => |GS X - μU|)
      have hsm : pmfExpect D (fun X => (GS X - μU) ^ 2) ≤
          κ * pmfExpect U (fun X => (GS X - μU) ^ 2) :=
        pmfExpect_sq_le_of_isKappaSmooth D hD (fun X => GS X - μU)
      have hsq : |pmfExpect D GS - μU| ^ 2 ≤ (k : ℝ) * κ := by
        calc |pmfExpect D GS - μU| ^ 2
            ≤ pmfExpect D (fun X => |GS X - μU|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs1 2
          _ ≤ pmfExpect D (fun X => (GS X - μU) ^ 2) := hcs2
          _ ≤ κ * pmfExpect U (fun X => (GS X - μU) ^ 2) := hsm
          _ ≤ κ * (k : ℝ) := mul_le_mul_of_nonneg_left hvarU hκ0.le
          _ = (k : ℝ) * κ := mul_comm _ _
      rw [← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    -- Hence `|𝔼_U[G_S]| ≤ 7 * √(k * κ)`.
    have hEU_le : |pmfExpect U GS| ≤ 7 * Real.sqrt ((k : ℝ) * κ) := by
      have h1 : |pmfExpect U GS| ≤ |pmfExpect D GS| + |pmfExpect D GS - pmfExpect U GS| := by
        have := abs_sub_abs_le_abs_sub (pmfExpect U GS) (pmfExpect D GS)
        rw [abs_sub_comm] at this
        linarith
      linarith
    -- Hoeffding under `U` with `t := 3 * √(k * κ * log k)`.
    set t : ℝ := 3 * Real.sqrt ((k : ℝ) * κ * Real.log k)
    have ht_le : t ≤ (u : ℝ) - |pmfExpect U GS| := by
      have hu_ge : 10 * Real.sqrt ((k : ℝ) * κ * Real.log k) ≤ (u : ℝ) := Nat.le_ceil _
      have hsq_le : Real.sqrt ((k : ℝ) * κ) ≤ Real.sqrt ((k : ℝ) * κ * Real.log k) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right (by positivity) hlog1)
      linarith
    have hhoeff :
        pmfProb U (fun X => t ≤ |GS X - pmfExpect U GS|) ≤
          2 * Real.exp (-t ^ 2 / (2 * (k : ℝ))) := by
      let Ublock := Cslib.Probability.PMF.pi (fun _ : Fin k => PMF.uniformOfFintype (BitString n))
      have hU_eq : U = Ublock.map (blockEquiv k n) := by
        ext X
        rw [PMF.map_apply, tsum_eq_single ((blockEquiv k n).symm X)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, Ublock,
            Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            U, Fintype.card_fun, Fintype.card_bool]
          rw [← ENNReal.inv_pow, ← Nat.cast_pow, ← pow_mul, mul_comm]
        · intro Y hY
          have hne : X ≠ blockEquiv k n Y := fun hEq => hY (by rw [hEq, Equiv.symm_apply_apply])
          simp only [hne, ↓reduceIte]
      have hprob_eq :
          pmfProb U (fun X => t ≤ |GS X - pmfExpect U GS|) =
            (Ublock.toOuterMeasure
              {Y | t ≤ |∑ i : Fin k, gS i (Y i) -
                ∑ i : Fin k, pmfExpect (PMF.uniformOfFintype (BitString n)) (gS i)|}).toReal := by
        -- Compare `pmfProb U` with `Ublock` via `blockEquiv`.
        have hmean_U : pmfExpect U GS =
            ∑ i : Fin k, pmfExpect (PMF.uniformOfFintype (BitString n)) (gS i) := by
          rw [hU_eq]
          unfold GS; simp only [pmfExpect_eq_sum, sumEst_eq_sum]
          rw [PMF.sum_map_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 :
              (∑ Y : Fin k → BitString n, (Ublock Y).toReal * gS i (blockOf (blockEquiv k n Y) i)) =
                ∑ Y : Fin k → BitString n, (Ublock Y).toReal * gS i (Y i) := by
            refine Finset.sum_congr rfl fun Y _ => by simp [blockOf_eq]
          rw [h1]
          -- Marginal of product PMF `Ublock` at coordinate `i`.
          have hmarg :
              (∑ Y : Fin k → BitString n, (Ublock Y).toReal * gS i (Y i)) =
                ∑ x : BitString n, (PMF.uniformOfFintype (BitString n) x).toReal * gS i x := by
            have hpt (Y : Fin k → BitString n) :
                (Ublock Y).toReal * gS i (Y i) =
                  ∏ j : Fin k, (PMF.uniformOfFintype (BitString n) (Y j)).toReal *
                    (if j = i then gS i (Y j) else 1) := by
              rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
              congr 1
              symm
              rw [Finset.prod_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro h; exact absurd (Finset.mem_univ i) h
            simp_rw [hpt]
            rw [← Fintype.prod_sum (fun (j : Fin k) (x : BitString n) =>
              (PMF.uniformOfFintype (BitString n) x).toReal * (if j = i then gS i x else 1))]
            rw [Finset.prod_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · intro h; exact absurd (Finset.mem_univ i) h
          exact hmarg
        rw [← hmean_U]
        conv_lhs => arg 1; rw [hU_eq]
        simp only [pmfProb_eq_sum]
        rw [PMF.sum_map_mul, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun Y _ => ?_
        dsimp only [gS, GS]; simp only [sumEst_eq_sum, blockOf_eq]
        simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
        by_cases hP :
            t ≤ |∑ x : Fin k, trainEst (fun j => (S j, F (S j))) x (Y x) -
              pmfExpect U (fun X =>
                ∑ i : Fin k, trainEst (fun j => (S j, F (S j))) i ((blockEquiv k n).symm X i))|
        · simp only [hP, ↓reduceIte, mul_one]
        · simp only [hP, ↓reduceIte, mul_zero]
      rw [hprob_eq]
      have hfh := fact_hoeffding (fun _ : Fin k => PMF.uniformOfFintype (BitString n))
        gS (fun _ => -1) (fun _ => 1) (fun _ => by norm_num)
        (fun i x _ => abs_le.mp (abs_trainEst_le_one _ i x)) (by positivity : 0 ≤ t)
      refine hfh.trans_eq ?_
      congr 2
      have hden : (∑ _i : Fin k, ((1 : ℝ) - (-1 : ℝ)) ^ 2) = 4 * (k : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hden]
      ring
    -- Smoothness + `2 κ exp(-t² / (2 k)) ≤ 1 / k²`.
    have hprob_gt : pmfProb D (fun X => (u : ℝ) < |GS X|) ≤ 1 / (k : ℝ) ^ 2 := by
      have hsub_ev : pmfProb D (fun X => (u : ℝ) < |GS X|) ≤
          pmfProb D (fun X => t ≤ |GS X - pmfExpect U GS|) := by
        simp only [pmfProb_eq_sum]
        refine Finset.sum_le_sum fun X _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have htri : |GS X| ≤ |GS X - pmfExpect U GS| + |pmfExpect U GS| := by
            have := abs_add_le (GS X - pmfExpect U GS) (pmfExpect U GS)
            simpa using this
          exact h2 (by linarith)
        · norm_num
        · exact le_rfl
      have hsm_ev : pmfProb D (fun X => t ≤ |GS X - pmfExpect U GS|) ≤
          κ * pmfProb U (fun X => t ≤ |GS X - pmfExpect U GS|) := by
        simp only [pmfProb_eq_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun X _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
        have hX := hD X
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simpa [div_eq_mul_inv] using hX
      have hexp_le : 2 * κ * Real.exp (-t ^ 2 / (2 * (k : ℝ))) ≤ 1 / (k : ℝ) ^ 2 := by
        have ht2 : -t ^ 2 / (2 * (k : ℝ)) = -(9 / 2 : ℝ) * κ * Real.log k := by
          dsimp [t]
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp; ring
        rw [ht2]
        have hlog_ge : -(9 / 2 : ℝ) * κ * Real.log k ≤ -(9 / 2 : ℝ) * Real.log k := by
          have : 0 ≤ Real.log k := by linarith
          nlinarith
        have hpow_eq : Real.exp (-(9 / 2 : ℝ) * Real.log k) = ((k : ℝ) ^ (-(9 / 2 : ℝ))) := by
          rw [Real.rpow_def_of_pos hk_pos, mul_comm]
        have hstep := (Real.exp_le_exp.mpr hlog_ge).trans_eq hpow_eq
        -- `2 * κ * k^(-9/2) ≤ 2 * k * k^(-9/2) = 2 * k^(-7/2) ≤ k^(-2)` since `2 ≤ k^(3/2)` for `k
        -- ≥ 3`.
        have h2k : 2 * κ * (k : ℝ) ^ (-(9 / 2 : ℝ)) ≤ 1 / (k : ℝ) ^ 2 := by
          have h1 : 2 * κ * (k : ℝ) ^ (-(9 / 2 : ℝ)) ≤ 2 * (k : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ)) := by
            have := Real.rpow_nonneg hk_pos.le (-(9 / 2 : ℝ))
            nlinarith
          have h2 : 2 * (k : ℝ) * (k : ℝ) ^ (-(9 / 2 : ℝ)) = 2 * (k : ℝ) ^ (-(7 / 2 : ℝ)) := by
            rw [mul_assoc, ← Real.rpow_one_add' hk_pos.le (by norm_num)]
            norm_num
          have h3 : (2 : ℝ) ≤ (k : ℝ) ^ ((3 / 2 : ℝ)) := by
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hsq : (2 : ℝ) ^ 2 ≤ ((k : ℝ) ^ ((3 / 2 : ℝ))) ^ 2 := by
              rw [← Real.rpow_natCast ((k : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul hk_pos.le]
              norm_num
              have : (4 : ℝ) ≤ (k : ℝ) ^ (3 : ℕ) := by
                have hk2 : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
                nlinarith
              simpa [Real.rpow_natCast] using this
            have hrpos : 0 ≤ (k : ℝ) ^ ((3 / 2 : ℝ)) := Real.rpow_nonneg hk_pos.le _
            nlinarith
          have h4 : 2 * (k : ℝ) ^ (-(7 / 2 : ℝ)) ≤ 1 / (k : ℝ) ^ 2 := by
            have hrp : (k : ℝ) ^ ((3 / 2 : ℝ)) * (k : ℝ) ^ (-(7 / 2 : ℝ)) = 1 / (k : ℝ) ^ 2 := by
              rw [← Real.rpow_add hk_pos, show (3 / 2 : ℝ) + -(7 / 2 : ℝ) = -2 by norm_num,
                Real.rpow_neg hk_pos.le, Real.rpow_two, one_div]
            have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hk_pos.le (-(7 / 2 : ℝ)))
            linarith
          linarith
        calc 2 * κ * Real.exp (-(9 / 2 : ℝ) * κ * Real.log k)
            ≤ 2 * κ * (k : ℝ) ^ (-(9 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ ≤ 1 / (k : ℝ) ^ 2 := h2k
      calc pmfProb D (fun X => (u : ℝ) < |GS X|)
          ≤ pmfProb D (fun X => t ≤ |GS X - pmfExpect U GS|) := hsub_ev
        _ ≤ κ * pmfProb U (fun X => t ≤ |GS X - pmfExpect U GS|) := hsm_ev
        _ ≤ κ * (2 * Real.exp (-t ^ 2 / (2 * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hhoeff hκ0.le
        _ = 2 * κ * Real.exp (-t ^ 2 / (2 * (k : ℝ))) := by ring
        _ ≤ 1 / (k : ℝ) ^ 2 := hexp_le
    -- Complement probability: `pmfProb D (|GS| ≤ u) + pmfProb D (u < |GS|) = 1`.
    have hcomp : pmfProb D (fun X => |GS X| ≤ (u : ℝ)) + pmfProb D (fun X => (u : ℝ) < |GS X|) =
      1 := by
      simp only [pmfProb_eq_sum]
      rw [← Finset.sum_add_distrib]
      have hpt (X : BitString (k * n)) :
          (D X).toReal * (if |GS X| ≤ (u : ℝ) then (1 : ℝ) else 0) +
            (D X).toReal * (if (u : ℝ) < |GS X| then 1 else 0) = (D X).toReal := by
        by_cases hx : |GS X| ≤ (u : ℝ)
        · simp [hx, not_lt.mpr hx]
        · simp [hx, not_le.mp hx]
      simp_rw [hpt, Cslib.Probability.PMF.sum_toReal]
    linarith
  -- Combine `hdet` with `claim_g_concentrates_in_expectation`.
  have hsub :
      {S : Fin m → BitString (k * n) |
          pmfProb D (fun X => |sumEst (fun j => (S j, F (S j))) X| ≤ (u : ℝ)) <
            1 - 1 / (k : ℝ) ^ 2} ⊆
      {S : Fin m → BitString (k * n) |
          6 * Real.sqrt ((k : ℝ) * κ) <
            |pmfExpect D (fun X => sumEst (fun j => (S j, F (S j))) X)|} := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS ⊢
    by_contra hle
    exact not_le.mpr hS (hdet S (not_lt.mp hle))
  have hmono :
      (Dm.toOuterMeasure {S : Fin m → BitString (k * n) |
          pmfProb D (fun X => |sumEst (fun j => (S j, F (S j))) X| ≤ (u : ℝ)) <
            1 - 1 / (k : ℝ) ^ 2}).toReal ≤
      (Dm.toOuterMeasure {S : Fin m → BitString (k * n) |
          6 * Real.sqrt ((k : ℝ) * κ) <
            |pmfExpect D (fun X => sumEst (fun j => (S j, F (S j))) X)|}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Dm.toOuterMeasure.mono hsub)
  exact hmono.trans (claim_g_concentrates_in_expectation hk1 F D hD hκk hbias).1

end Papers.arxiv_2409_11597
