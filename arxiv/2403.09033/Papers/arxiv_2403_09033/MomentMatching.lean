module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.IID.Occurrence
public import Papers.arxiv_2403_09033.Defs
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poissonization and `L²` Moment-Matching Lower-Bound Engine

This module develops the unified Poissonization and moment-matching total-variation machinery used
for the information-theoretic lower bounds in Sections 3.3 and 3.4 of Trinh and Yu
(`arXiv:2403.09033`):

- **Poisson `L²` moment-matching bound** (`momentMatching_poisson_l1_le`): exact inner product
  `∑' j, poi(μ₀ + a, j) * poi(μ₀ + b, j) / poi(μ₀, j) = exp(a * b / μ₀)` and Cauchy–Schwarz
  yielding `ℓ₁` distance `≤ 3 * (1 / 2) ^ (L + 1)` whenever `4 * e * D² ≤ (L + 1) * μ₀`.
- **Exact multinomial–Poisson histogram coupling** (`sum_hist_eq_poisson_mul_iid`): maps any
  bounded fixed-sample test `T : (Fin N → Fin k) → ℝ` to a histogram test `histTest k N T` whose
  expectation under independent `Poi(λ pᵢ)` counts matches `E_{iid P N}[T]` up to the Poisson
  lower tail `P(Poi(λ S) < N)`.
- **Product-prior Chebyshev inequality** (`prodPrior_chebyshev`) and the **master lower-bound
  engine** (`momentMatching_lower_bound_engine`) combining finite-cutoff product telescoping,
  histogram coupling, and `L²` moment matching.
-/

open scoped BigOperators ENNReal
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Poisson mass, lower tail, and exact `L²` inner product -/

/-- Poisson probability mass `exp (-lam) * lam^j / j!` (convention `0^0 = 1`). -/
noncomputable def poissonMass (lam : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-lam) * (lam ^ j / (j.factorial : ℝ))

theorem poissonMass_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (j : ℕ) : 0 ≤ poissonMass lam j := by
  unfold poissonMass
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hlam _) (Nat.cast_nonneg _))

theorem poissonMass_pos {lam : ℝ} (hlam : 0 < lam) (j : ℕ) : 0 < poissonMass lam j := by
  unfold poissonMass
  exact mul_pos (Real.exp_pos _) (div_pos (pow_pos hlam _) (Nat.cast_pos.mpr (Nat.factorial_pos j)))

private lemma hasSum_exp_div_factorial (x : ℝ) :
    HasSum (fun j : ℕ => x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem hasSum_poissonMass (lam : ℝ) : HasSum (poissonMass lam) 1 := by
  have h := (hasSum_exp_div_factorial lam).mul_left (Real.exp (-lam))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h

theorem summable_poissonMass (lam : ℝ) : Summable (poissonMass lam) :=
  (hasSum_poissonMass lam).summable

theorem tsum_poissonMass (lam : ℝ) : ∑' j : ℕ, poissonMass lam j = 1 :=
  (hasSum_poissonMass lam).tsum_eq

theorem sum_range_poissonMass_le_one {lam : ℝ} (hlam : 0 ≤ lam) (B : ℕ) :
    ∑ j ∈ Finset.range B, poissonMass lam j ≤ 1 := by
  rw [← tsum_poissonMass lam]
  exact (summable_poissonMass lam).sum_le_tsum (Finset.range B)
    (fun j _ => poissonMass_nonneg hlam j)

/-- Elementary Chernoff lower tail for `Poi(μ)`: whenever `2 * N ≤ μ`,
`∑_{M < N} poissonMass μ M ≤ exp (-μ / 12)`. -/
theorem poissonMass_lower_tail_le {μ : ℝ} {N : ℕ} (hμ : 2 * (N : ℝ) ≤ μ) :
    ∑ M ∈ Finset.range N, poissonMass μ M ≤ Real.exp (-μ / 12) := by
  have hμ0 : 0 ≤ μ := by
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 2 / 3)]
    linarith
  have hterm : ∀ M ∈ Finset.range N,
      poissonMass μ M ≤
        Real.exp ((N : ℝ) / 2 - μ) * ((μ * Real.exp (-(1 / 2 : ℝ))) ^ M / (M.factorial : ℝ)) := by
    intro M hM
    rw [Finset.mem_range] at hM
    have hMN : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hM.le
    have h1 : (1 : ℝ) ≤ Real.exp (((N : ℝ) - (M : ℝ)) / 2) :=
      Real.one_le_exp (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h1 (poissonMass_nonneg hμ0 M)
    rw [mul_one] at hmul
    refine hmul.trans_eq ?_
    unfold poissonMass
    rw [mul_pow, ← Real.exp_nat_mul]
    have hexp : Real.exp (-μ) * Real.exp (((N : ℝ) - (M : ℝ)) / 2) =
        Real.exp ((N : ℝ) / 2 - μ) * Real.exp ((M : ℝ) * -(1 / 2 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-μ) * (μ ^ M / (M.factorial : ℝ)) * Real.exp (((N : ℝ) - (M : ℝ)) / 2)
        = (Real.exp (-μ) * Real.exp (((N : ℝ) - (M : ℝ)) / 2)) * (μ ^ M / (M.factorial : ℝ)) := by
          ring
      _ = Real.exp ((N : ℝ) / 2 - μ) *
            (μ ^ M * Real.exp ((M : ℝ) * -(1 / 2 : ℝ)) / (M.factorial : ℝ)) := by
          rw [hexp]; ring
  have hsum_le : ∑ M ∈ Finset.range N, poissonMass μ M ≤
      Real.exp ((N : ℝ) / 2 - μ) * Real.exp (μ * Real.exp (-(1 / 2 : ℝ))) := by
    calc ∑ M ∈ Finset.range N, poissonMass μ M
        ≤ ∑ M ∈ Finset.range N,
            Real.exp ((N : ℝ) / 2 - μ) *
              ((μ * Real.exp (-(1 / 2 : ℝ))) ^ M / (M.factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = Real.exp ((N : ℝ) / 2 - μ) *
            ∑ M ∈ Finset.range N,
              ((μ * Real.exp (-(1 / 2 : ℝ))) ^ M / (M.factorial : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp ((N : ℝ) / 2 - μ) * Real.exp (μ * Real.exp (-(1 / 2 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hs := hasSum_exp_div_factorial (μ * Real.exp (-(1 / 2 : ℝ)))
          rw [← hs.tsum_eq]
          exact hs.summable.sum_le_tsum (Finset.range N) fun M _ =>
            div_nonneg (pow_nonneg (mul_nonneg hμ0 (Real.exp_pos _).le) _) (Nat.cast_nonneg _)
  refine hsum_le.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hprod : μ * Real.exp (-(1 / 2 : ℝ)) ≤ μ * (2 / 3) :=
    mul_le_mul_of_nonneg_left hexp_half hμ0
  linarith

/-- Exact Poisson `L²` inner product identity:
`∑' j, poi(μ₀ + a, j) * poi(μ₀ + b, j) / poi(μ₀, j) = exp (a * b / μ₀)`. -/
theorem hasSum_poissonMass_mul_div_eq_exp {μ₀ : ℝ} (hμ₀ : 0 < μ₀) (a b : ℝ) :
    HasSum
      (fun j : ℕ => poissonMass (μ₀ + a) j * poissonMass (μ₀ + b) j / poissonMass μ₀ j)
      (Real.exp (a * b / μ₀)) := by
  have hμ₀_ne : μ₀ ≠ 0 := hμ₀.ne'
  let t : ℝ := (μ₀ + a) * (μ₀ + b) / μ₀
  have hterm : ∀ j : ℕ,
      poissonMass (μ₀ + a) j * poissonMass (μ₀ + b) j / poissonMass μ₀ j =
        Real.exp (-μ₀ - a - b) * (t ^ j / (j.factorial : ℝ)) := fun j => by
    unfold poissonMass
    have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hexp0 : Real.exp (-μ₀) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_comb : Real.exp (-(μ₀ + a)) * Real.exp (-(μ₀ + b)) / Real.exp (-μ₀) =
        Real.exp (-μ₀ - a - b) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    have hpow : t ^ j = (μ₀ + a) ^ j * (μ₀ + b) ^ j / μ₀ ^ j := by
      simp only [t, div_pow, mul_pow]
    rw [hpow, ← hexp_comb]
    have hμpow : μ₀ ^ j ≠ 0 := pow_ne_zero j hμ₀_ne
    field_simp [hfac, hexp0, hμpow]
  simp_rw [hterm]
  have h := (hasSum_exp_div_factorial t).mul_left (Real.exp (-μ₀ - a - b))
  have hexp_eq : Real.exp (-μ₀ - a - b) * Real.exp t = Real.exp (a * b / μ₀) := by
    rw [← Real.exp_add]; congr 1
    simp only [t]; field_simp [hμ₀_ne]; ring
  rwa [hexp_eq] at h

/-! ### Part 2: Poisson mixture `L²` moment-matching `ℓ₁` bound -/

/-- Poisson mixture mass `∑ r, μ r * poissonMass (v r) j`. -/
noncomputable def mixPoi {m : ℕ} (μ v : Fin m → ℝ) (j : ℕ) : ℝ :=
  ∑ r : Fin m, μ r * poissonMass (v r) j

theorem mixPoi_nonneg {m : ℕ} {μ v : Fin m → ℝ}
    (hμ : ∀ r, 0 ≤ μ r) (hv : ∀ r, 0 ≤ v r) (j : ℕ) :
    0 ≤ mixPoi μ v j :=
  Finset.sum_nonneg fun r _ => mul_nonneg (hμ r) (poissonMass_nonneg (hv r) j)

theorem hasSum_mixPoi {m : ℕ} {μ v : Fin m → ℝ} (hsum : ∑ r : Fin m, μ r = 1) :
    HasSum (mixPoi μ v) 1 := by
  have h : HasSum (fun j : ℕ => ∑ r : Fin m, μ r * poissonMass (v r) j) (∑ r : Fin m, μ r * 1) :=
    hasSum_sum fun r _ => (hasSum_poissonMass (v r)).mul_left (μ r)
  have h1 : ∑ r : Fin m, μ r * 1 = 1 := by simp [hsum]
  rw [h1] at h
  exact h

theorem sum_range_mixPoi_le_one {m : ℕ} {μ v : Fin m → ℝ}
    (hμ : ∀ r, 0 ≤ μ r) (hsum : ∑ r : Fin m, μ r = 1) (hv : ∀ r, 0 ≤ v r) (B : ℕ) :
    ∑ j ∈ Finset.range B, mixPoi μ v j ≤ 1 := by
  have h := hasSum_mixPoi (v := v) hsum
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum (Finset.range B) fun j _ => mixPoi_nonneg hμ hv j

private lemma factorial_ge_div_exp_pow (M : ℕ) :
    ((M : ℝ) / Real.exp 1) ^ M ≤ (M.factorial : ℝ) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hs := hasSum_exp_div_factorial (M : ℝ)
  have hle : (M : ℝ) ^ M / (M.factorial : ℝ) ≤ Real.exp (M : ℝ) := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum M fun k _ => div_nonneg (pow_nonneg hM0 _) (Nat.cast_nonneg _)
  have hexp_pos : (0 : ℝ) < Real.exp (M : ℝ) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  have hexp_pow : (Real.exp 1) ^ M = Real.exp (M : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, hexp_pow, div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at hle
  linarith

private lemma factorial_add_ge_mul_pow (M s : ℕ) :
    (M.factorial : ℝ) * (M : ℝ) ^ s ≤ ((M + s).factorial : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← mul_assoc, show M + (s + 1) = (M + s) + 1 by omega, Nat.factorial_succ,
      Nat.cast_mul]
    have hle : (M : ℝ) ≤ ((M + s + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + s + 1)
    calc (M.factorial : ℝ) * (M : ℝ) ^ s * (M : ℝ)
        ≤ ((M + s).factorial : ℝ) * (M : ℝ) :=
          mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg M)
      _ ≤ ((M + s).factorial : ℝ) * ((M + s + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
      _ = ((M + s + 1 : ℕ) : ℝ) * ((M + s).factorial : ℝ) := mul_comm _ _

/-- **Poisson `L²` Moment-Matching Bound**: if two finite distributions `μ₊, μ₋` on `Fin m` with
nonnegative values `v r` match their centered moments around `μ₀ > 0` through degree `L`, satisfy
`|v r - μ₀| ≤ D`, and `4 * e * D² ≤ (L + 1) * μ₀`, then their Poisson mixtures have `ℓ₁` distance
at most `3 * (1 / 2) ^ (L + 1)`. -/
theorem momentMatching_poisson_l1_le {m L : ℕ} {μP μM v : Fin m → ℝ} {μ₀ D : ℝ}
    (hμP : ∀ r, 0 ≤ μP r) (hsumP : ∑ r : Fin m, μP r = 1)
    (hμM : ∀ r, 0 ≤ μM r) (hsumM : ∑ r : Fin m, μM r = 1)
    (hv : ∀ r, 0 ≤ v r) (hμ₀ : 0 < μ₀)
    (hbound : ∀ r, |v r - μ₀| ≤ D)
    (hmom : ∀ k ≤ L, ∑ r : Fin m, μP r * (v r - μ₀) ^ k = ∑ r : Fin m, μM r * (v r - μ₀) ^ k)
    (hcond : 4 * Real.exp 1 * D ^ 2 ≤ ((L + 1 : ℕ) : ℝ) * μ₀) :
    Summable (fun j : ℕ => |mixPoi μP v j - mixPoi μM v j|) ∧
      ∑' j : ℕ, |mixPoi μP v j - mixPoi μM v j| ≤ 3 * (1 / 2 : ℝ) ^ (L + 1) := by
  let δ : ℕ → ℝ := fun j => mixPoi μP v j - mixPoi μM v j
  have hs_abs : Summable (fun j : ℕ => |δ j|) := by
    have hdom : Summable (fun j : ℕ => mixPoi μP v j + mixPoi μM v j) :=
      (hasSum_mixPoi hsumP).summable.add (hasSum_mixPoi hsumM).summable
    refine hdom.of_nonneg_of_le (fun j => abs_nonneg _) fun j => ?_
    have h1 := abs_sub (mixPoi μP v j) (mixPoi μM v j)
    rw [abs_of_nonneg (mixPoi_nonneg hμP hv j), abs_of_nonneg (mixPoi_nonneg hμM hv j)] at h1
    exact h1
  -- Exact χ² identity: `∑' j, (δ j)^2 / poi(μ₀, j) = ∑' k, (Δ_k)^2 / (k! * μ₀^k)`.
  let w : Fin m → ℝ := fun r => μP r - μM r
  let d : Fin m → ℝ := fun r => v r - μ₀
  have hδ_eq : ∀ j : ℕ, δ j = ∑ r : Fin m, w r * poissonMass (μ₀ + d r) j := fun j => by
    simp only [δ, mixPoi, w, d, add_sub_cancel, ← Finset.sum_sub_distrib, sub_mul]
  have hchi_term : ∀ j : ℕ,
      (δ j) ^ 2 / poissonMass μ₀ j =
        ∑ p : Fin m × Fin m,
          (w p.1 * w p.2) *
            (poissonMass (μ₀ + d p.1) j * poissonMass (μ₀ + d p.2) j / poissonMass μ₀ j) :=
    fun j => by
      rw [hδ_eq j, sq, Finset.sum_mul_sum, Finset.sum_div, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      ring
  have hchi_hasSum : HasSum (fun j : ℕ => (δ j) ^ 2 / poissonMass μ₀ j)
      (∑ p : Fin m × Fin m, (w p.1 * w p.2) * Real.exp (d p.1 * d p.2 / μ₀)) := by
    simp_rw [hchi_term]
    exact hasSum_sum fun p _ =>
      (hasSum_poissonMass_mul_div_eq_exp hμ₀ (d p.1) (d p.2)).mul_left (w p.1 * w p.2)
  have hexp_hasSum : HasSum
      (fun k : ℕ => (∑ r : Fin m, w r * d r ^ k) ^ 2 / ((k.factorial : ℝ) * μ₀ ^ k))
      (∑ p : Fin m × Fin m, (w p.1 * w p.2) * Real.exp (d p.1 * d p.2 / μ₀)) := by
    have h := hasSum_sum (s := (Finset.univ : Finset (Fin m × Fin m)))
      (f := fun (p : Fin m × Fin m) (k : ℕ) =>
        (w p.1 * w p.2) * ((d p.1 * d p.2 / μ₀) ^ k / (k.factorial : ℝ)))
      (fun p _ => (hasSum_exp_div_factorial (d p.1 * d p.2 / μ₀)).mul_left (w p.1 * w p.2))
    refine h.congr_fun fun k => ?_
    rw [sq, Finset.sum_mul_sum, Finset.sum_div, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [div_pow, mul_pow]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hμpow : μ₀ ^ k ≠ 0 := pow_ne_zero k hμ₀.ne'
    field_simp [hfac, hμpow]
  -- Bound the tail series `∑' k, (Δ_k)^2 / (k! * μ₀^k) ≤ 9 * ((1/2)^(L+1))^2`.
  let M : ℕ := L + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos L)
  let t : ℝ := D ^ 2 / μ₀
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg D) hμ₀.le
  have het_le : Real.exp 1 * t ≤ (M : ℝ) / 4 := by
    have : 4 * Real.exp 1 * (D ^ 2 / μ₀) ≤ (M : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hμ₀]; exact hcond
    linarith
  have ht_div_M : t / (M : ℝ) ≤ 1 / 4 := by
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h1 : t ≤ Real.exp 1 * t := le_mul_of_one_le_left ht0 he1
    rw [div_le_iff₀ hM_pos]; linarith
  have hmom_zero : ∀ k ≤ L, ∑ r : Fin m, w r * d r ^ k = 0 := fun k hk => by
    simp only [w, d, sub_mul, Finset.sum_sub_distrib, hmom k hk, sub_self]
  have hmom_bound : ∀ k : ℕ, |∑ r : Fin m, w r * d r ^ k| ≤ 2 * D ^ k := fun k => by
    calc |∑ r : Fin m, w r * d r ^ k|
        ≤ ∑ r : Fin m, |w r * d r ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin m, (μP r + μM r) * D ^ k := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_pow]
          have hw_le : |w r| ≤ μP r + μM r := by
            have := abs_sub (μP r) (μM r)
            rwa [abs_of_nonneg (hμP r), abs_of_nonneg (hμM r)] at this
          have hd_le : |d r| ^ k ≤ D ^ k := pow_le_pow_left₀ (abs_nonneg _) (hbound r) k
          exact mul_le_mul hw_le hd_le (pow_nonneg (abs_nonneg _) _) (add_nonneg (hμP r) (hμM r))
      _ = (∑ r : Fin m, μP r + ∑ r : Fin m, μM r) * D ^ k := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib]
      _ = 2 * D ^ k := by rw [hsumP, hsumM]; ring
  have hchi_le : ∑' j : ℕ, (δ j) ^ 2 / poissonMass μ₀ j ≤ 9 * ((1 / 2 : ℝ) ^ M) ^ 2 := by
    rw [hchi_hasSum.tsum_eq, ← hexp_hasSum.tsum_eq]
    have hsplit := (hexp_hasSum.summable.sum_add_tsum_nat_add M).symm
    rw [hsplit]
    have hhead : ∑ k ∈ Finset.range M,
        (∑ r : Fin m, w r * d r ^ k) ^ 2 / ((k.factorial : ℝ) * μ₀ ^ k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [hmom_zero k (by omega), zero_pow (by norm_num), zero_div]
    rw [hhead, zero_add]
    have hgeom : HasSum (fun s : ℕ => 4 * (1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) ^ s)
        (4 * (1 / 4 : ℝ) ^ M * (1 - (1 / 4 : ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle_geom : ∀ s : ℕ,
        (∑ r : Fin m, w r * d r ^ (s + M)) ^ 2 / (((s + M).factorial : ℝ) * μ₀ ^ (s + M)) ≤
          4 * (1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) ^ s := fun s => by
      have hsq : (∑ r : Fin m, w r * d r ^ (s + M)) ^ 2 ≤ 4 * (D ^ 2) ^ (s + M) := by
        have hb := hmom_bound (s + M)
        have h1 : (∑ r : Fin m, w r * d r ^ (s + M)) ^ 2 ≤ (2 * D ^ (s + M)) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
        calc (∑ r : Fin m, w r * d r ^ (s + M)) ^ 2
            ≤ (2 * D ^ (s + M)) ^ 2 := h1
          _ = 4 * (D ^ 2) ^ (s + M) := by
            rw [mul_pow, ← pow_mul, mul_comm (s + M) 2, pow_mul]; norm_num
      have hden_pos : (0 : ℝ) < ((s + M).factorial : ℝ) * μ₀ ^ (s + M) :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hμ₀ _)
      have hstep1 :
          (∑ r : Fin m, w r * d r ^ (s + M)) ^ 2 / (((s + M).factorial : ℝ) * μ₀ ^ (s + M)) ≤
            4 * (t ^ (s + M) / ((s + M).factorial : ℝ)) := by
        have hts : t ^ (s + M) = (D ^ 2) ^ (s + M) / μ₀ ^ (s + M) := div_pow _ _ _
        rw [hts]
        have : 4 * ((D ^ 2) ^ (s + M) / μ₀ ^ (s + M) / ((s + M).factorial : ℝ)) =
            4 * (D ^ 2) ^ (s + M) / (((s + M).factorial : ℝ) * μ₀ ^ (s + M)) := by
          rw [div_div, mul_comm (μ₀ ^ (s + M)), mul_div_assoc]
        rw [this]
        exact div_le_div_of_nonneg_right hsq hden_pos.le
      refine hstep1.trans ?_
      have hfac_lb : ((M : ℝ) / Real.exp 1) ^ M * (M : ℝ) ^ s ≤ ((s + M).factorial : ℝ) := by
        rw [add_comm s M]
        exact le_trans (mul_le_mul_of_nonneg_right (factorial_ge_div_exp_pow M)
          (pow_nonneg hM_pos.le s)) (factorial_add_ge_mul_pow M s)
      have hfac_lb_pos : (0 : ℝ) < ((M : ℝ) / Real.exp 1) ^ M * (M : ℝ) ^ s :=
        mul_pos (pow_pos (div_pos hM_pos (Real.exp_pos 1)) M) (pow_pos hM_pos s)
      have hdiv_le : t ^ (s + M) / ((s + M).factorial : ℝ) ≤
          (Real.exp 1 * t / (M : ℝ)) ^ M * (t / (M : ℝ)) ^ s := by
        calc t ^ (s + M) / ((s + M).factorial : ℝ)
            ≤ t ^ (s + M) / (((M : ℝ) / Real.exp 1) ^ M * (M : ℝ) ^ s) :=
              div_le_div_of_nonneg_left (pow_nonneg ht0 _) hfac_lb_pos hfac_lb
          _ = (Real.exp 1 * t / (M : ℝ)) ^ M * (t / (M : ℝ)) ^ s := by
              have hMne : (M : ℝ) ≠ 0 := hM_pos.ne'
              have hene : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
              rw [add_comm s M, pow_add, div_pow (M : ℝ) (Real.exp 1) M,
                div_pow (Real.exp 1 * t) (M : ℝ) M, mul_pow (Real.exp 1) t M,
                div_pow t (M : ℝ) s]
              field_simp [hMne, hene]
      have hpow1 : (Real.exp 1 * t / (M : ℝ)) ^ M ≤ (1 / 4 : ℝ) ^ M := by
        refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos 1).le ht0) hM_pos.le) ?_ M
        rw [div_le_iff₀ hM_pos]; linarith
      have hpow2 : (t / (M : ℝ)) ^ s ≤ (1 / 4 : ℝ) ^ s :=
        pow_le_pow_left₀ (div_nonneg ht0 hM_pos.le) ht_div_M s
      have hprod_le : (Real.exp 1 * t / (M : ℝ)) ^ M * (t / (M : ℝ)) ^ s ≤
          (1 / 4 : ℝ) ^ M * (1 / 4 : ℝ) ^ s :=
        mul_le_mul hpow1 hpow2 (pow_nonneg (div_nonneg ht0 hM_pos.le) _) (by positivity)
      nlinarith
    have htsum_tail := Summable.tsum_le_tsum hle_geom
      ((summable_nat_add_iff M).mpr hexp_hasSum.summable) hgeom.summable
    refine htsum_tail.trans ?_
    rw [hgeom.tsum_eq]
    have hpow_eq : (1 / 4 : ℝ) ^ M = ((1 / 2 : ℝ) ^ M) ^ 2 := by
      rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
    rw [hpow_eq]
    have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ M) ^ 2 := sq_nonneg _
    nlinarith
  -- Cauchy–Schwarz on every finite prefix `Finset.range K`.
  refine ⟨hs_abs, hs_abs.tsum_le_of_sum_range_le fun K => ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
    (fun j => Real.sqrt (poissonMass μ₀ j))
    (fun j => |δ j| / Real.sqrt (poissonMass μ₀ j))
  have hlhs_eq : ∑ j ∈ Finset.range K,
      Real.sqrt (poissonMass μ₀ j) * (|δ j| / Real.sqrt (poissonMass μ₀ j)) =
      ∑ j ∈ Finset.range K, |δ j| := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : 0 < Real.sqrt (poissonMass μ₀ j) := Real.sqrt_pos.mpr (poissonMass_pos hμ₀ j)
    exact mul_div_cancel₀ _ hp.ne'
  have hrhs1 : ∑ j ∈ Finset.range K, Real.sqrt (poissonMass μ₀ j) ^ 2 ≤ 1 := by
    have heq : ∑ j ∈ Finset.range K, Real.sqrt (poissonMass μ₀ j) ^ 2 =
        ∑ j ∈ Finset.range K, poissonMass μ₀ j :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (poissonMass_nonneg hμ₀.le j)
    rw [heq]
    exact sum_range_poissonMass_le_one hμ₀.le K
  have hrhs2 : ∑ j ∈ Finset.range K, (|δ j| / Real.sqrt (poissonMass μ₀ j)) ^ 2 ≤
      9 * ((1 / 2 : ℝ) ^ M) ^ 2 := by
    have heq : ∑ j ∈ Finset.range K, (|δ j| / Real.sqrt (poissonMass μ₀ j)) ^ 2 =
        ∑ j ∈ Finset.range K, (δ j) ^ 2 / poissonMass μ₀ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, sq_abs, Real.sq_sqrt (poissonMass_nonneg hμ₀.le j)]
    rw [heq]
    refine (hchi_hasSum.summable.sum_le_tsum (Finset.range K) fun j _ =>
      div_nonneg (sq_nonneg _) (poissonMass_nonneg hμ₀.le j)).trans hchi_le
  rw [hlhs_eq] at hcs
  have hsq_le : (∑ j ∈ Finset.range K, |δ j|) ^ 2 ≤ (3 * (1 / 2 : ℝ) ^ M) ^ 2 := by
    have hnn2 : 0 ≤ ∑ j ∈ Finset.range K, (|δ j| / Real.sqrt (poissonMass μ₀ j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ j ∈ Finset.range K, |δ j|) ^ 2
        ≤ (∑ j ∈ Finset.range K, Real.sqrt (poissonMass μ₀ j) ^ 2) *
            (∑ j ∈ Finset.range K, (|δ j| / Real.sqrt (poissonMass μ₀ j)) ^ 2) := hcs
      _ ≤ 1 * (9 * ((1 / 2 : ℝ) ^ M) ^ 2) := mul_le_mul hrhs1 hrhs2 hnn2 (by norm_num)
      _ = (3 * (1 / 2 : ℝ) ^ M) ^ 2 := by ring
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, |δ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hrhs_nn : 0 ≤ 3 * (1 / 2 : ℝ) ^ M := by positivity
  nlinarith

/-! ### Part 3: Finite-cutoff product `ℓ₁` telescoping -/

/-- Product `ℓ₁` subadditivity on finite cutoffs `Fin k → Fin B`: if `q₁ i` and `q₂ i` are
nonnegative sequences with partial sums `≤ 1`, then
`∑ c : Fin k → Fin B, |∏ i, q₁ i (c i) - ∏ i, q₂ i (c i)| ≤ ∑ i, ∑ j, |q₁ i j - q₂ i j|`. -/
theorem sum_abs_prod_sub_prod_le {k B : ℕ} (q₁ q₂ : Fin k → Fin B → ℝ)
    (h1_nn : ∀ i j, 0 ≤ q₁ i j) (h1_sum : ∀ i, ∑ j : Fin B, q₁ i j ≤ 1)
    (h2_nn : ∀ i j, 0 ≤ q₂ i j) (h2_sum : ∀ i, ∑ j : Fin B, q₂ i j ≤ 1) :
    ∑ c : Fin k → Fin B, |∏ i : Fin k, q₁ i (c i) - ∏ i : Fin k, q₂ i (c i)| ≤
      ∑ i : Fin k, ∑ j : Fin B, |q₁ i j - q₂ i j| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ∑ c : Fin (k + 1) → Fin B,
            |∏ i : Fin (k + 1), q₁ i (c i) - ∏ i : Fin (k + 1), q₂ i (c i)| =
        ∑ a : Fin B, ∑ c : Fin k → Fin B,
            |q₁ 0 a * ∏ i : Fin k, q₁ i.succ (c i) - q₂ 0 a * ∏ i : Fin k, q₂ i.succ (c i)| := by
      rw [← Fintype.sum_prod_type',
        ← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin B)).sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [Fin.prod_univ_succ]
    rw [hsplit, Fin.sum_univ_succ]
    have htri : ∀ (a : Fin B) (c : Fin k → Fin B),
        |q₁ 0 a * ∏ i : Fin k, q₁ i.succ (c i) - q₂ 0 a * ∏ i : Fin k, q₂ i.succ (c i)| ≤
          |q₁ 0 a - q₂ 0 a| * ∏ i : Fin k, q₁ i.succ (c i) +
            q₂ 0 a * |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)| := fun a c => by
      have hdecomp :
          q₁ 0 a * ∏ i : Fin k, q₁ i.succ (c i) - q₂ 0 a * ∏ i : Fin k, q₂ i.succ (c i) =
            (q₁ 0 a - q₂ 0 a) * ∏ i : Fin k, q₁ i.succ (c i) +
              q₂ 0 a * (∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)) := by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => h1_nn i.succ (c i)),
        abs_of_nonneg (h2_nn 0 a)]
    have hle1 : ∑ a : Fin B, ∑ c : Fin k → Fin B,
          |q₁ 0 a * ∏ i : Fin k, q₁ i.succ (c i) - q₂ 0 a * ∏ i : Fin k, q₂ i.succ (c i)| ≤
        (∑ a : Fin B, |q₁ 0 a - q₂ 0 a|) *
            (∑ c : Fin k → Fin B, ∏ i : Fin k, q₁ i.succ (c i)) +
          (∑ a : Fin B, q₂ 0 a) *
            (∑ c : Fin k → Fin B,
              |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)|) := by
      calc ∑ a : Fin B, ∑ c : Fin k → Fin B,
              |q₁ 0 a * ∏ i : Fin k, q₁ i.succ (c i) - q₂ 0 a * ∏ i : Fin k, q₂ i.succ (c i)|
          ≤ ∑ a : Fin B, ∑ c : Fin k → Fin B,
              (|q₁ 0 a - q₂ 0 a| * ∏ i : Fin k, q₁ i.succ (c i) +
                q₂ 0 a * |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)|) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ => htri a c
        _ = (∑ a : Fin B, |q₁ 0 a - q₂ 0 a|) *
              (∑ c : Fin k → Fin B, ∏ i : Fin k, q₁ i.succ (c i)) +
            (∑ a : Fin B, q₂ 0 a) *
              (∑ c : Fin k → Fin B,
                |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)|) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    refine hle1.trans ?_
    have hprod1 : ∑ c : Fin k → Fin B, ∏ i : Fin k, q₁ i.succ (c i) ≤ 1 := by
      rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin B) => q₁ i.succ j)]
      exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun j _ => h1_nn i.succ j)
        (fun i _ => h1_sum i.succ)
    have hih := ih (fun i => q₁ i.succ) (fun i => q₂ i.succ)
      (fun i j => h1_nn i.succ j) (fun i => h1_sum i.succ)
      (fun i j => h2_nn i.succ j) (fun i => h2_sum i.succ)
    have hterm1 : (∑ a : Fin B, |q₁ 0 a - q₂ 0 a|) *
        (∑ c : Fin k → Fin B, ∏ i : Fin k, q₁ i.succ (c i)) ≤
        ∑ a : Fin B, |q₁ 0 a - q₂ 0 a| := by
      calc _ ≤ (∑ a : Fin B, |q₁ 0 a - q₂ 0 a|) * 1 :=
            mul_le_mul_of_nonneg_left hprod1 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = _ := mul_one _
    have hterm2 : (∑ a : Fin B, q₂ 0 a) *
        (∑ c : Fin k → Fin B, |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)|) ≤
        ∑ i : Fin k, ∑ j : Fin B, |q₁ i.succ j - q₂ i.succ j| := by
      calc _ ≤ 1 * ∑ c : Fin k → Fin B,
              |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)| :=
            mul_le_mul_of_nonneg_right (h2_sum 0) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = ∑ c : Fin k → Fin B,
              |∏ i : Fin k, q₁ i.succ (c i) - ∏ i : Fin k, q₂ i.succ (c i)| := one_mul _
        _ ≤ _ := hih
    linarith

/-! ### Part 4: Exact multinomial–Poisson histogram coupling -/

/-- The set of length-`M` sample tuples in `Fin k` having exact histogram `c`. -/
def histFiber (k M : ℕ) (c : Fin k → ℕ) : Finset (Fin M → Fin k) :=
  Finset.univ.filter fun x => ∀ i : Fin k, occurrenceCount x i = c i

private lemma occurrenceCount_eq_card_filter {k M : ℕ} (x : Fin M → Fin k) (a : Fin k) :
    occurrenceCount x a = (Finset.univ.filter fun t : Fin M => x t = a).card := by
  have hr : (occurrenceCount x a : ℝ) =
      ((Finset.univ.filter fun t : Fin M => x t = a).card : ℝ) := by
    rw [occurrenceCount_eq_sum, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp
  exact_mod_cast hr

private lemma sum_occurrenceCount_eq {k M : ℕ} (x : Fin M → Fin k) :
    ∑ i : Fin k, occurrenceCount x i = M := by
  simp_rw [occurrenceCount_eq_card_filter]
  have h := Finset.card_eq_sum_card_fiberwise (f := x)
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset (Fin k)))
    (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

private lemma prod_apply_eq_prod_pow_occurrenceCount {k M : ℕ} (x : Fin M → Fin k)
    (f : Fin k → ℝ) :
    ∏ t : Fin M, f (x t) = ∏ i : Fin k, f i ^ occurrenceCount x i := by
  have h := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
    (t := (Finset.univ : Finset (Fin k))) (g := x) (fun _ _ => Finset.mem_univ _)
    (fun t => f (x t))
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [occurrenceCount_eq_card_filter]
  calc ∏ t ∈ Finset.univ.filter (fun t : Fin M => x t = i), f (x t)
      = ∏ _t ∈ Finset.univ.filter (fun t : Fin M => x t = i), f i :=
        Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    _ = f i ^ (Finset.univ.filter (fun t : Fin M => x t = i)).card := Finset.prod_const _

private lemma occurrenceCount_cons_nat {k M : ℕ} (a : Fin k) (x : Fin M → Fin k) (i : Fin k) :
    occurrenceCount (Fin.cons a x) i = (if a = i then 1 else 0) + occurrenceCount x i := by
  have hr := occurrenceCount_cons a x i
  by_cases hai : a = i
  · simp only [hai, ↓reduceIte] at hr ⊢; exact_mod_cast hr
  · simp only [hai, ↓reduceIte, zero_add] at hr ⊢; exact_mod_cast hr

/-- Multinomial cardinality identity: `|histFiber k M c| * ∏ i, (c i)! = M!`. -/
theorem histFiber_card_mul_prod_factorial {k M : ℕ} (c : Fin k → ℕ)
    (hsum : ∑ i : Fin k, c i = M) :
    (histFiber k M c).card * ∏ i : Fin k, (c i).factorial = M.factorial := by
  induction M generalizing c with
  | zero =>
    have hc0 : ∀ i : Fin k, c i = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq hsum)
    have hcard : (histFiber k 0 c).card = 1 := by
      have heq : histFiber k 0 c = {Fin.elim0} := by
        ext x
        simp only [histFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext t; exact Fin.elim0 t
        · intro hx i
          rw [hc0 i, occurrenceCount_eq_card_filter]
          simp
      rw [heq, Finset.card_singleton]
    have hprod : ∏ i : Fin k, (c i).factorial = 1 :=
      Finset.prod_eq_one fun i _ => by rw [hc0 i]; rfl
    rw [hcard, hprod]; simp
  | succ M ih =>
    have hpart : (histFiber k (M + 1) c).card =
        ∑ a : Fin k, ((histFiber k (M + 1) c).filter fun x => x 0 = a).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun x : Fin (M + 1) → Fin k => x 0)
        (fun _ _ => Finset.mem_univ _)
    rw [hpart, Finset.sum_mul]
    have hterm : ∀ a : Fin k,
        ((histFiber k (M + 1) c).filter fun x => x 0 = a).card * ∏ i : Fin k, (c i).factorial =
          c a * M.factorial := fun a => by
      by_cases hca : c a = 0
      · have hempty : ((histFiber k (M + 1) c).filter fun x => x 0 = a) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_filter, histFiber, Finset.mem_filter] at hx
          have h1 : 1 ≤ occurrenceCount x a := by
            rw [occurrenceCount_eq_card_filter, Finset.one_le_card]
            exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx.2⟩⟩
          have h0 := hx.1.2 a
          omega
        rw [hempty, Finset.card_empty, zero_mul, hca, zero_mul]
      · let c' : Fin k → ℕ := Function.update c a (c a - 1)
        have hc'_sum : ∑ i : Fin k, c' i = M := by
          have h1 : ∑ i : Fin k, c i = c a + ∑ i ∈ Finset.univ.erase a, c i :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
          have h2 : ∑ i : Fin k, c' i = c' a + ∑ i ∈ Finset.univ.erase a, c' i :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
          have herase : ∑ i ∈ Finset.univ.erase a, c' i = ∑ i ∈ Finset.univ.erase a, c i :=
            Finset.sum_congr rfl fun i hi =>
              Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
          have hca' : c' a = c a - 1 := Function.update_self a _ c
          omega
        have hbij : ((histFiber k (M + 1) c).filter fun x => x 0 = a).card =
            (histFiber k M c').card := by
          refine Finset.card_bij (fun x _ => Fin.tail x) ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_filter, histFiber, Finset.mem_filter] at hx
            rw [histFiber, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i => ?_⟩
            have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
            have hcnt := occurrenceCount_cons_nat (x 0) (Fin.tail x) i
            rw [hcons, hx.2, hx.1.2 i] at hcnt
            by_cases hai : a = i
            · subst hai; simp only [c', Function.update_self, ↓reduceIte] at hcnt ⊢; omega
            · simp only [c', Function.update_of_ne (Ne.symm hai), hai, ↓reduceIte,
                zero_add] at hcnt ⊢
              exact hcnt.symm
          · intro x hx y hy hxy
            rw [Finset.mem_filter] at hx hy
            rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hx.2, hy.2, hxy]
          · intro y hy
            rw [histFiber, Finset.mem_filter] at hy
            refine ⟨Fin.cons a y, ?_, by simp⟩
            rw [Finset.mem_filter, histFiber, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, fun i => ?_⟩, by simp⟩
            rw [occurrenceCount_cons_nat, hy.2 i]
            by_cases hai : a = i
            · subst hai; simp only [c', Function.update_self, ↓reduceIte]; omega
            · simp only [c', Function.update_of_ne (Ne.symm hai), hai, ↓reduceIte, zero_add]
        have hprod_rel : ∏ i : Fin k, (c i).factorial =
            c a * ∏ i : Fin k, (c' i).factorial := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          have herase : ∏ i ∈ Finset.univ.erase a, (c' i).factorial =
              ∏ i ∈ Finset.univ.erase a, (c i).factorial :=
            Finset.prod_congr rfl fun i hi => by
              simp only [c', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [herase, ← mul_assoc]
          congr 1
          have hca' : c' a = c a - 1 := Function.update_self a _ c
          rw [hca']
          cases hc_val : c a with
          | zero => exact (hca hc_val).elim
          | succ r => simp [Nat.factorial_succ]
        rw [hbij, hprod_rel, mul_left_comm, ih c' hc'_sum]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Histogram test induced by a bounded fixed-sample test `T : (Fin N → Fin k) → ℝ`. -/
noncomputable def histTest (k N : ℕ) (T : (Fin N → Fin k) → ℝ) (c : Fin k → ℕ) : ℝ :=
  let M := ∑ i : Fin k, c i
  if h : N ≤ M then
    ((∏ i : Fin k, ((c i).factorial : ℝ)) / (M.factorial : ℝ)) *
      ∑ x ∈ histFiber k M c, T (x ∘ Fin.castLE h)
  else 0

theorem histTest_of_sum_eq {k N M : ℕ} (T : (Fin N → Fin k) → ℝ) (c : Fin k → ℕ)
    (hsum : ∑ i : Fin k, c i = M) (hNM : N ≤ M) :
    histTest k N T c =
      ((∏ i : Fin k, ((c i).factorial : ℝ)) / (M.factorial : ℝ)) *
        ∑ x ∈ histFiber k M c, T (x ∘ Fin.castLE hNM) := by
  subst hsum
  simp only [histTest, hNM, ↓reduceDIte]

theorem histTest_bounds {k N : ℕ} {T : (Fin N → Fin k) → ℝ}
    (hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1) (c : Fin k → ℕ) :
    0 ≤ histTest k N T c ∧ histTest k N T c ≤ 1 := by
  unfold histTest
  set M := ∑ i : Fin k, c i
  dsimp only
  split_ifs with h
  · have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
    have hcoeff_nn : 0 ≤ (∏ i : Fin k, ((c i).factorial : ℝ)) / (M.factorial : ℝ) :=
      div_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hfac_pos.le
    constructor
    · exact mul_nonneg hcoeff_nn (Finset.sum_nonneg fun x _ => (hT _).1)
    · have hsum_le : ∑ x ∈ histFiber k M c, T (x ∘ Fin.castLE h) ≤
          ((histFiber k M c).card : ℝ) := by
        calc ∑ x ∈ histFiber k M c, T (x ∘ Fin.castLE h)
            ≤ ∑ _x ∈ histFiber k M c, (1 : ℝ) := Finset.sum_le_sum fun x _ => (hT _).2
          _ = ((histFiber k M c).card : ℝ) := by simp
      have hcard_eq : ((histFiber k M c).card : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ) =
          (M.factorial : ℝ) := by
        have hnat := histFiber_card_mul_prod_factorial c rfl
        exact_mod_cast hnat
      calc ((∏ i : Fin k, ((c i).factorial : ℝ)) / (M.factorial : ℝ)) *
              ∑ x ∈ histFiber k M c, T (x ∘ Fin.castLE h)
          ≤ ((∏ i : Fin k, ((c i).factorial : ℝ)) / (M.factorial : ℝ)) *
              ((histFiber k M c).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
        _ = (((histFiber k M c).card : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ)) /
              (M.factorial : ℝ) := by ring
        _ = 1 := by rw [hcard_eq, div_self hfac_pos.ne']
  · exact ⟨le_rfl, zero_le_one⟩

/-- Marginalizing `iid P M` to its first `N ≤ M` coordinates yields `iid P N`. -/
theorem sum_iid_castLE_eq {α : Type*} [Fintype α] (P : PMF α) {N M : ℕ} (hNM : N ≤ M)
    (T : (Fin N → α) → ℝ) :
    ∑ x : Fin M → α, (iid P M x).toReal * T (x ∘ Fin.castLE hNM) =
      ∑ y : Fin N → α, (iid P N y).toReal * T y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero =>
    refine Finset.sum_congr rfl fun y _ => ?_
    rfl
  | succ d ih =>
    have hstep :
        ∑ x : Fin (N + (d + 1)) → α,
            (iid P (N + (d + 1)) x).toReal * T (x ∘ Fin.castLE (by omega)) =
        ∑ x : Fin (N + d) → α,
            (iid P (N + d) x).toReal * T (x ∘ Fin.castLE (by omega)) := by
      let e : (Fin (N + d) → α) × α ≃ (Fin (N + (d + 1)) → α) :=
        (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (N + d + 1) => α))
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hterm : ∀ a : α,
          (iid P (N + (d + 1)) (e (x, a))).toReal *
              T (e (x, a) ∘ Fin.castLE (by omega)) =
            (P a).toReal * ((iid P (N + d) x).toReal * T (x ∘ Fin.castLE (by omega))) := fun a => by
        have hcomp : e (x, a) ∘ Fin.castLE (by omega : N ≤ N + (d + 1)) =
            x ∘ Fin.castLE (by omega : N ≤ N + d) := by
          funext i
          have hi : i.1 < N + d := by omega
          have h1 : (Fin.castLE (by omega : N ≤ N + (d + 1)) i : Fin (N + d + 1)) =
              (⟨i.1, hi⟩ : Fin (N + d)).castSucc := by ext; rfl
          simp only [e, Function.comp_apply, Equiv.trans_apply, Equiv.prodComm_apply,
            Prod.swap_prod_mk, Fin.snocEquiv_apply, h1, Fin.snoc_castSucc]
          rfl
        have hiid : (iid P (N + (d + 1)) (e (x, a))).toReal =
            (P a).toReal * (iid P (N + d) x).toReal := by
          simp only [e, iid_apply, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
            Fin.snocEquiv_apply]
          have hprod : ∏ i : Fin (N + d + 1), P (Fin.snoc (α := fun _ => α) x a i) =
              (∏ i : Fin (N + d), P (x i)) * P a := by
            rw [Fin.prod_univ_castSucc]
            simp [Fin.snoc_castSucc, Fin.snoc_last]
          change (∏ i : Fin (N + d + 1), P (Fin.snoc (α := fun _ => α) x a i)).toReal = _
          rw [hprod, ENNReal.toReal_mul, mul_comm]
        rw [hcomp, hiid]; ring
      simp_rw [hterm, ← Finset.sum_mul]
      have hsumP : ∑ a : α, (P a).toReal = 1 := sum_toReal P
      rw [hsumP, one_mul]
    exact hstep.trans (ih (by omega))

/-- Exact finite-cutoff histogram coupling identity: for any nonnegative weights `p : Fin k → ℝ`
with `S = ∑ pᵢ > 0`, normalized `P`, rate `lam > 0`, cutoff `B ≥ N`, and bounded test `0 ≤ T ≤ 1`,
the `B`-truncated Poisson histogram expectation approximates `E_{iid P N}[T]` within the Poisson
lower tail `P(Poi(lam * S) < N)` plus cutoff tail `1 - P(Poi(lam * S) < B)`. -/
theorem sum_hist_approx_iid {k N B : ℕ} (hNB : N ≤ B)
    {p : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (hS : 0 < ∑ i : Fin k, p i)
    (P : PMF (Fin k)) (hP : ∀ i, (P i).toReal = p i / ∑ j : Fin k, p j)
    {lam : ℝ} (hlam : 0 < lam)
    {T : (Fin N → Fin k) → ℝ} (hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1) :
    let S := ∑ i : Fin k, p i
    let S_B := ∑ c : Fin k → Fin B,
      (∏ i : Fin k, poissonMass (lam * p i) (c i)) * histTest k N T (fun i => (c i : ℕ))
    let p_acc := ∑ y : Fin N → Fin k, (iid P N y).toReal * T y
    p_acc - (∑ M ∈ Finset.range N, poissonMass (lam * S) M) -
        (1 - ∑ M ∈ Finset.range B, poissonMass (lam * S) M) ≤ S_B ∧
      S_B ≤ p_acc + (1 - ∑ M ∈ Finset.range B, poissonMass (lam * S) M) := by
  intro S S_B p_acc
  have hS_ne : S ≠ 0 := hS.ne'
  -- Key identity: summing `∏ poi(lam p_i, c_i) * histTest` over `{c : ∑ c_i = M}` for `M < B`.
  have hslice : ∀ M : ℕ, (hMB : M < B) →
      ∀ (N' : ℕ) (T' : (Fin N' → Fin k) → ℝ),
        ∑ c ∈ Finset.univ.filter (fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ) = M),
            (∏ i : Fin k, poissonMass (lam * p i) (c i)) *
              histTest k N' T' (fun i => (c i : ℕ)) =
          if h : N' ≤ M then
            poissonMass (lam * S) M *
              ∑ x : Fin M → Fin k, (iid P M x).toReal * T' (x ∘ Fin.castLE h)
          else 0 := by
    intro M hMB N' T'
    split_ifs with hNM'
    · let toHist : (Fin M → Fin k) → (Fin k → Fin B) := fun x i =>
        ⟨occurrenceCount x i, lt_of_le_of_lt
          ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
            (sum_occurrenceCount_eq x)) hMB⟩
      have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin M → Fin k)),
          toHist x ∈ Finset.univ.filter (fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ) = M) :=
        fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sum_occurrenceCount_eq x⟩
      rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin M → Fin k)))
        (t := Finset.univ.filter (fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ) = M))
        (g := toHist)
        (f := fun x : Fin M → Fin k =>
          poissonMass (lam * S) M * ((iid P M x).toReal * T' (x ∘ Fin.castLE hNM'))) hmaps]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_filter] at hc
      have hsumc : ∑ i : Fin k, (c i : ℕ) = M := hc.2
      rw [histTest_of_sum_eq T' (fun i => (c i : ℕ)) hsumc hNM', ← mul_assoc, Finset.mul_sum]
      have hfiber_eq : Finset.univ.filter (fun x : Fin M → Fin k => toHist x = c) =
          histFiber k M (fun i => (c i : ℕ)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, histFiber, toHist,
          funext_iff, Fin.ext_iff]
      rw [hfiber_eq]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [histFiber, Finset.mem_filter] at hx
      have hcnt : ∀ i : Fin k, occurrenceCount x i = (c i : ℕ) := hx.2
      -- Compare the product weight on `x` with `poissonMass (lam * S) M * (iid P M x).toReal`.
      have hiid_eq : (iid P M x).toReal =
          (∏ i : Fin k, p i ^ (c i : ℕ)) / S ^ M := by
        rw [iid_apply, ENNReal.toReal_prod]
        simp_rw [hP]
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          prod_apply_eq_prod_pow_occurrenceCount]
        simp_rw [hcnt]
        rfl
      have hpoi_prod :
          (∏ i : Fin k, poissonMass (lam * p i) (c i)) *
              ((∏ i : Fin k, (((c i : ℕ).factorial : ℝ))) / (M.factorial : ℝ)) =
            poissonMass (lam * S) M * ((∏ i : Fin k, p i ^ (c i : ℕ)) / S ^ M) := by
        unfold poissonMass
        simp_rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, mul_pow,
          Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum, hsumc]
        have hfac_prod : ∏ i : Fin k, (((c i : ℕ).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hMfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
        have hSpow : S ^ M ≠ 0 := pow_ne_zero M hS_ne
        have hsum_neg : ∑ i : Fin k, -(lam * p i) = -(lam * S) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        rw [hsum_neg]
        field_simp [hfac_prod, hMfac, hSpow]
      rw [hiid_eq, ← mul_assoc, hpoi_prod]
    · refine Finset.sum_eq_zero fun c hc => ?_
      rw [Finset.mem_filter] at hc
      simp only [histTest, hc.2, hNM', ↓reduceDIte, mul_zero]
  -- Split `Fin k → Fin B` into `∑ (c i : ℕ) < B` and `B ≤ ∑ (c i : ℕ)`.
  let s₁ : Finset (Fin k → Fin B) := Finset.univ.filter fun c => ∑ i : Fin k, (c i : ℕ) < B
  let s₂ : Finset (Fin k → Fin B) := Finset.univ.filter fun c => B ≤ ∑ i : Fin k, (c i : ℕ)
  have hs_split : ∀ f : (Fin k → Fin B) → ℝ,
      ∑ c : Fin k → Fin B, f c = (∑ c ∈ s₁, f c) + ∑ c ∈ s₂, f c := fun f => by
    have := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → Fin B))
      (fun c => ∑ i : Fin k, (c i : ℕ) < B) f).symm
    simpa only [s₁, s₂, not_lt] using this
  have hS1_eq : ∑ c ∈ s₁,
      (∏ i : Fin k, poissonMass (lam * p i) (c i)) * histTest k N T (fun i => (c i : ℕ)) =
      (∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M) * p_acc := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := s₁) (t := Finset.range B)
      (g := fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ))
      (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
      (fun c => (∏ i : Fin k, poissonMass (lam * p i) (c i)) *
        histTest k N T (fun i => (c i : ℕ)))).symm
    rw [hfib]
    have hfilt : ∀ M ∈ Finset.range B,
        s₁.filter (fun c => ∑ i : Fin k, (c i : ℕ) = M) =
          Finset.univ.filter (fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ) = M) := fun M hM => by
      ext c; simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact Finset.mem_range.mp hM
    calc ∑ M ∈ Finset.range B, ∑ c ∈ s₁.filter (fun c => ∑ i : Fin k, (c i : ℕ) = M),
            (∏ i : Fin k, poissonMass (lam * p i) (c i)) * histTest k N T (fun i => (c i : ℕ))
        = ∑ M ∈ Finset.range B, if N ≤ M then poissonMass (lam * S) M * p_acc else 0 := by
          refine Finset.sum_congr rfl fun M hM => ?_
          rw [hfilt M hM, hslice M (Finset.mem_range.mp hM) N T]
          split_ifs with hNM
          · rw [sum_iid_castLE_eq P hNM T]
          · rfl
      _ = ∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M * p_acc := by
          rw [← Finset.sum_filter]
          congr 1; ext M; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      _ = (∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M) * p_acc := by
          rw [← Finset.sum_mul]
  -- Bound the tail sum on `s₂` using the `N' = 0, T' ≡ 1` instantiation.
  have hs1_mass : ∑ c ∈ s₁, ∏ i : Fin k, poissonMass (lam * p i) (c i) =
      ∑ M ∈ Finset.range B, poissonMass (lam * S) M := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := s₁) (t := Finset.range B)
      (g := fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ))
      (fun c hc => Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
      (fun c => ∏ i : Fin k, poissonMass (lam * p i) (c i))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hfilt : s₁.filter (fun c => ∑ i : Fin k, (c i : ℕ) = M) =
        Finset.univ.filter (fun c : Fin k → Fin B => ∑ i : Fin k, (c i : ℕ) = M) := by
      ext c; simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact Finset.mem_range.mp hM
    rw [hfilt]
    have h1 := hslice M (Finset.mem_range.mp hM) 0 (fun _ => (1 : ℝ))
    simp only [Nat.zero_le, ↓reduceDIte, mul_one, sum_toReal] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_filter] at hc
    have hone : histTest k 0 (fun _ => (1 : ℝ)) (fun i => (c i : ℕ)) = 1 := by
      unfold histTest
      simp only [hc.2, Nat.zero_le, ↓reduceDIte, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hnat := histFiber_card_mul_prod_factorial (fun i => (c i : ℕ)) hc.2
      have hreal : ((histFiber k M (fun i => (c i : ℕ))).card : ℝ) *
          ∏ i : Fin k, (((c i : ℕ).factorial : ℝ)) = (M.factorial : ℝ) := by exact_mod_cast hnat
      have hMfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      rw [hc.2, div_mul_eq_mul_div, mul_comm, hreal, div_self hMfac]
    rw [hone, mul_one]
  have htot_mass : ∑ c : Fin k → Fin B, ∏ i : Fin k, poissonMass (lam * p i) (c i) ≤ 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (j : Fin B) => poissonMass (lam * p i) j)]
    refine Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun j _ =>
        poissonMass_nonneg (mul_nonneg hlam.le (hp i)) _) fun i _ => ?_
    rw [← Finset.sum_range (n := B) (fun j => poissonMass (lam * p i) j)]
    exact sum_range_poissonMass_le_one (mul_nonneg hlam.le (hp i)) B
  have hs2_mass : ∑ c ∈ s₂, ∏ i : Fin k, poissonMass (lam * p i) (c i) ≤
      1 - ∑ M ∈ Finset.range B, poissonMass (lam * S) M := by
    have hsplit_tot := hs_split (fun c => ∏ i : Fin k, poissonMass (lam * p i) (c i))
    linarith
  have hrem_nn : 0 ≤ ∑ c ∈ s₂,
      (∏ i : Fin k, poissonMass (lam * p i) (c i)) * histTest k N T (fun i => (c i : ℕ)) :=
    Finset.sum_nonneg fun c _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => poissonMass_nonneg (mul_nonneg hlam.le (hp i)) _)
      (histTest_bounds hT _).1
  have hrem_le : ∑ c ∈ s₂,
      (∏ i : Fin k, poissonMass (lam * p i) (c i)) * histTest k N T (fun i => (c i : ℕ)) ≤
      1 - ∑ M ∈ Finset.range B, poissonMass (lam * S) M := by
    refine (Finset.sum_le_sum fun c _ => ?_).trans hs2_mass
    calc (∏ i : Fin k, poissonMass (lam * p i) (c i)) * histTest k N T (fun i => (c i : ℕ))
        ≤ (∏ i : Fin k, poissonMass (lam * p i) (c i)) * 1 :=
          mul_le_mul_of_nonneg_left (histTest_bounds hT _).2
            (Finset.prod_nonneg fun i _ => poissonMass_nonneg (mul_nonneg hlam.le (hp i)) _)
      _ = ∏ i : Fin k, poissonMass (lam * p i) (c i) := mul_one _
  -- Combine `s₁` and `s₂`.
  have hp_acc_nn : 0 ≤ p_acc :=
    Finset.sum_nonneg fun y _ => mul_nonneg ENNReal.toReal_nonneg (hT y).1
  have hp_acc_le : p_acc ≤ 1 := by
    calc p_acc ≤ ∑ y : Fin N → Fin k, (iid P N y).toReal * 1 :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hT y).2 ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one]; exact sum_toReal (iid P N)
  have hrange_split : ∑ M ∈ Finset.range B, poissonMass (lam * S) M =
      (∑ M ∈ Finset.range N, poissonMass (lam * S) M) +
        ∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M := by
    rw [← Finset.sum_union]
    · congr 1; ext M; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro M h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hIco_le_one : ∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M ≤ 1 := by
    have hlt := sum_range_poissonMass_le_one (mul_nonneg hlam.le hS.le) B
    have hnn : 0 ≤ ∑ M ∈ Finset.range N, poissonMass (lam * S) M :=
      Finset.sum_nonneg fun M _ => poissonMass_nonneg (mul_nonneg hlam.le hS.le) M
    linarith
  have hSB_eq : S_B = (∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M) * p_acc +
      ∑ c ∈ s₂, (∏ i : Fin k, poissonMass (lam * p i) (c i)) *
        histTest k N T (fun i => (c i : ℕ)) := by
    rw [show S_B = (∑ c ∈ s₁, _) + (∑ c ∈ s₂, _) from hs_split _, hS1_eq]
  rw [hSB_eq]
  constructor
  · have h1 : (1 - ∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M) * p_acc ≤
        1 - ∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M :=
      mul_le_of_le_one_right (by linarith) hp_acc_le
    linarith
  · have h2 : (∑ M ∈ Finset.Ico N B, poissonMass (lam * S) M) * p_acc ≤ p_acc :=
      mul_le_of_le_one_left hp_acc_nn hIco_le_one
    linarith

/-! ### Part 5: Normalized weight PMF, product-prior Chebyshev, and master engine -/

/-- Normalized discrete PMF on `Fin k` constructed from nonnegative weights with positive sum. -/
noncomputable def pmfOfWeights {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < ∑ i : Fin k, w i) : PMF (Fin k) :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i / ∑ j : Fin k, w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (hw i) hS.le),
      ← Finset.sum_div, div_self hS.ne', ENNReal.ofReal_one])

theorem pmfOfWeights_toReal {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hS : 0 < ∑ i : Fin k, w i) (i : Fin k) :
    (pmfOfWeights w hw hS i).toReal = w i / ∑ j : Fin k, w j := by
  simp only [pmfOfWeights, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (hw i) hS.le)

/-- Product prior weight `∏ i, μ (ω i)` on realizations `ω : Fin k → Fin m`. -/
def prodPrior {k m : ℕ} (μ : Fin m → ℝ) (ω : Fin k → Fin m) : ℝ :=
  ∏ i : Fin k, μ (ω i)

theorem prodPrior_nonneg {k m : ℕ} {μ : Fin m → ℝ} (hμ : ∀ r, 0 ≤ μ r) (ω : Fin k → Fin m) :
    0 ≤ prodPrior μ ω :=
  Finset.prod_nonneg fun i _ => hμ (ω i)

theorem sum_prodPrior {k m : ℕ} {μ : Fin m → ℝ} (hsum : ∑ r : Fin m, μ r = 1) :
    ∑ ω : Fin k → Fin m, prodPrior μ ω = 1 := by
  unfold prodPrior
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun _ _ => hsum

private lemma sum_prodPrior_mul_eval {k m : ℕ} {μ : Fin m → ℝ} (hsum : ∑ r : Fin m, μ r = 1)
    (i : Fin k) (g : Fin m → ℝ) :
    ∑ ω : Fin k → Fin m, prodPrior μ ω * g (ω i) = ∑ r : Fin m, μ r * g r := by
  have heq : ∀ ω : Fin k → Fin m,
      prodPrior μ ω * g (ω i) = ∏ j : Fin k, if j = i then μ (ω j) * g (ω j) else μ (ω j) :=
    fun ω => by
      unfold prodPrior
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, mul_right_comm]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj]
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun (j : Fin k) (r : Fin m) => if j = i then μ r * g r else μ r)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have herase : ∏ j ∈ Finset.univ.erase i, ∑ r : Fin m, (if j = i then μ r * g r else μ r) = 1 :=
    Finset.prod_eq_one fun j hj => by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [hji, ↓reduceIte]
      exact hsum
  rw [herase, mul_one]

private lemma sum_prodPrior_mul_pair {k m : ℕ} {μ : Fin m → ℝ} (hsum : ∑ r : Fin m, μ r = 1)
    {i j : Fin k} (hij : i ≠ j) (g : Fin m → ℝ) :
    ∑ ω : Fin k → Fin m, prodPrior μ ω * (g (ω i) * g (ω j)) =
      (∑ r : Fin m, μ r * g r) * (∑ r : Fin m, μ r * g r) := by
  have heq : ∀ ω : Fin k → Fin m,
      prodPrior μ ω * (g (ω i) * g (ω j)) =
        ∏ l : Fin k, if l = i ∨ l = j then μ (ω l) * g (ω l) else μ (ω l) := fun ω => by
    unfold prodPrior
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hL : ∏ l : Fin k, μ (ω l) =
        μ (ω i) * (μ (ω j) * ∏ l ∈ (Finset.univ.erase i).erase j, μ (ω l)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun l => μ (ω l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => μ (ω l)) hj_mem]
    have hR : ∏ l : Fin k, (if l = i ∨ l = j then μ (ω l) * g (ω l) else μ (ω l)) =
        (μ (ω i) * g (ω i)) * ((μ (ω j) * g (ω j)) *
          ∏ l ∈ (Finset.univ.erase i).erase j,
            if l = i ∨ l = j then μ (ω l) * g (ω l) else μ (ω l)) := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun l => if l = i ∨ l = j then μ (ω l) * g (ω l) else μ (ω l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun l => if l = i ∨ l = j then μ (ω l) * g (ω l) else μ (ω l)) hj_mem]
      simp only [true_or, or_true, ↓reduceIte]
    have hrest :
        ∏ l ∈ (Finset.univ.erase i).erase j,
            (if l = i ∨ l = j then μ (ω l) * g (ω l) else μ (ω l)) =
          ∏ l ∈ (Finset.univ.erase i).erase j, μ (ω l) := by
      refine Finset.prod_congr rfl fun l hl => ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hnot : ¬ (l = i ∨ l = j) := by tauto
      simp only [hnot, ↓reduceIte]
    rw [hL, hR, hrest]; ring
  simp_rw [heq]
  rw [← Fintype.prod_sum (fun (l : Fin k) (r : Fin m) =>
    if l = i ∨ l = j then μ r * g r else μ r)]
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ hj_mem]
  simp only [true_or, or_true, ↓reduceIte]
  have hrest :
      ∏ l ∈ (Finset.univ.erase i).erase j,
          ∑ r : Fin m, (if l = i ∨ l = j then μ r * g r else μ r) = 1 := by
    refine Finset.prod_eq_one fun l hl => ?_
    have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
    have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
    have hnot : ¬ (l = i ∨ l = j) := by tauto
    simp only [hnot, ↓reduceIte, hsum]
  rw [hrest, mul_one]

/-- Chebyshev tail bound for i.i.d. sums under `prodPrior μ`. -/
theorem prodPrior_chebyshev {k m : ℕ} {μ : Fin m → ℝ}
    (hμ : ∀ r, 0 ≤ μ r) (hsum : ∑ r : Fin m, μ r = 1)
    (f : Fin m → ℝ) {B t : ℝ} (ht : 0 < t)
    (hB : ∀ r, |f r - ∑ s : Fin m, μ s * f s| ≤ B) :
    let E := ∑ r : Fin m, μ r * f r
    ∑ ω : Fin k → Fin m, prodPrior μ ω *
        (if t ≤ |∑ i : Fin k, f (ω i) - (k : ℝ) * E| then (1 : ℝ) else 0) ≤
      (k : ℝ) * B ^ 2 / t ^ 2 := by
  intro E
  let g : Fin m → ℝ := fun r => f r - E
  have hg_mean : ∑ r : Fin m, μ r * g r = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_self E
  have hdiff : ∀ ω : Fin k → Fin m, ∑ i : Fin k, f (ω i) - (k : ℝ) * E = ∑ i : Fin k, g (ω i) :=
    fun ω => by simp [g, Finset.sum_sub_distrib]
  have hvar : ∑ ω : Fin k → Fin m, prodPrior μ ω * (∑ i : Fin k, g (ω i)) ^ 2 ≤
      (k : ℝ) * B ^ 2 := by
    have hexp : ∀ ω : Fin k → Fin m,
        prodPrior μ ω * (∑ i : Fin k, g (ω i)) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, prodPrior μ ω * (g (ω i) * g (ω j)) := fun ω => by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ i : Fin k, ∑ ω : Fin k → Fin m, ∑ j : Fin k, prodPrior μ ω * (g (ω i) * g (ω j))
        = ∑ i : Fin k, ∑ j : Fin k, ∑ ω : Fin k → Fin m,
            prodPrior μ ω * (g (ω i) * g (ω j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin k, ∑ r : Fin m, μ r * (g r) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hdiag : ∑ ω : Fin k → Fin m, prodPrior μ ω * (g (ω i) * g (ω i)) =
              ∑ r : Fin m, μ r * (g r) ^ 2 := by
            simp_rw [← sq]
            exact sum_prodPrior_mul_eval hsum i (fun r => (g r) ^ 2)
          have hoff : ∑ j ∈ Finset.univ.erase i,
              ∑ ω : Fin k → Fin m, prodPrior μ ω * (g (ω i) * g (ω j)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [sum_prodPrior_mul_pair hsum (Finset.ne_of_mem_erase hj).symm g, hg_mean, mul_zero]
          rw [hdiag, hoff, add_zero]
      _ ≤ ∑ _i : Fin k, B ^ 2 := by
          refine Finset.sum_le_sum fun _ _ => ?_
          calc ∑ r : Fin m, μ r * (g r) ^ 2
              ≤ ∑ r : Fin m, μ r * B ^ 2 := by
                refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (hμ r)
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hB r) 2
            _ = B ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
      _ = (k : ℝ) * B ^ 2 := by simp
  have hmarkov : t ^ 2 * ∑ ω : Fin k → Fin m, prodPrior μ ω *
        (if t ≤ |∑ i : Fin k, f (ω i) - (k : ℝ) * E| then (1 : ℝ) else 0) ≤
      ∑ ω : Fin k → Fin m, prodPrior μ ω * (∑ i : Fin k, g (ω i)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [hdiff ω]
    split_ifs with h
    · rw [mul_one, ← sq_abs (∑ i : Fin k, g (ω i))]
      have hsq : t ^ 2 ≤ |∑ i : Fin k, g (ω i)| ^ 2 := pow_le_pow_left₀ ht.le h 2
      have hnn := prodPrior_nonneg hμ ω
      nlinarith
    · rw [mul_zero, mul_zero]
      exact mul_nonneg (prodPrior_nonneg hμ ω) (sq_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  linarith

/-- **Master Single-Channel Moment-Matching Lower-Bound Engine**:
If two finite distributions `μ₊, μ₋` on `Fin m` with values `v r ≥ 0` have scaled Poisson mixtures
matching moments through degree `L` around `μ₀ > 0` with `|lam * v r - μ₀| ≤ D` and
`4 * e * D² ≤ (L + 1) * μ₀`, then ANY bounded test `0 ≤ T ≤ 1` on `N` i.i.d. samples from `Fin k`
that accepts with probability `≥ a₊` on good realizations `G₊` (mass `≥ 1 - η₊`) and `≤ a₋` on
good realizations `G₋` (mass `≥ 1 - η₋`), where `2 * N ≤ lam * S(ω)` and `μ_min ≤ lam * S(ω)` on
`G₊`, must satisfy
`a₊ * (1 - η₊) - a₋ - η₋ - exp (-μ_min / 12) ≤ 3 * k * (1 / 2) ^ (L + 1)`. -/
theorem momentMatching_lower_bound_engine {k N m L : ℕ}
    {μP μM v : Fin m → ℝ} {lam μ₀ D μ_min aP aM etaP etaM : ℝ}
    (hμP : ∀ r, 0 ≤ μP r) (hsumP : ∑ r : Fin m, μP r = 1)
    (hμM : ∀ r, 0 ≤ μM r) (hsumM : ∑ r : Fin m, μM r = 1)
    (hv : ∀ r, 0 ≤ v r) (hlam : 0 < lam) (hμ₀ : 0 < μ₀)
    (hbound : ∀ r, |lam * v r - μ₀| ≤ D)
    (hmom : ∀ j ≤ L,
      ∑ r : Fin m, μP r * (lam * v r - μ₀) ^ j = ∑ r : Fin m, μM r * (lam * v r - μ₀) ^ j)
    (hcond : 4 * Real.exp 1 * D ^ 2 ≤ ((L + 1 : ℕ) : ℝ) * μ₀)
    {T : (Fin N → Fin k) → ℝ} (hT : ∀ y, 0 ≤ T y ∧ T y ≤ 1)
    (GP GM : (Fin k → Fin m) → Prop) [DecidablePred GP] [DecidablePred GM]
    (hGP_S : ∀ ω, GP ω → 0 < ∑ i : Fin k, v (ω i))
    (hGP_lam : ∀ ω, GP ω →
      2 * (N : ℝ) ≤ lam * ∑ i : Fin k, v (ω i) ∧ μ_min ≤ lam * ∑ i : Fin k, v (ω i))
    (hGP_acc : ∀ ω (hω : GP ω),
      aP ≤ ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv (ω i)) (hGP_S ω hω)) N y).toReal * T y)
    (hGM_S : ∀ ω, GM ω → 0 < ∑ i : Fin k, v (ω i))
    (hGM_acc : ∀ ω (hω : GM ω),
      ∑ y : Fin N → Fin k,
        (iid (pmfOfWeights (fun i => v (ω i)) (fun i => hv (ω i)) (hGM_S ω hω)) N y).toReal * T y ≤
        aM)
    (hηP : ∑ ω : Fin k → Fin m, prodPrior μP ω * (if GP ω then (0 : ℝ) else 1) ≤ etaP)
    (hηM : ∑ ω : Fin k → Fin m, prodPrior μM ω * (if GM ω then (0 : ℝ) else 1) ≤ etaM)
    (haP : 0 ≤ aP) (haM : 0 ≤ aM) :
    aP * (1 - etaP) - aM - etaM - Real.exp (-μ_min / 12) ≤
      (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (L + 1)) := by
  have hv_lam : ∀ r, 0 ≤ lam * v r := fun r => mul_nonneg hlam.le (hv r)
  obtain ⟨hs_l1, hl1_le⟩ := momentMatching_poisson_l1_le hμP hsumP hμM hsumM hv_lam hμ₀
    hbound hmom hcond
  -- Prove the bound up to arbitrary `2 * η` for any `η > 0`, then send `η → 0⁺`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  -- Pick a single finite cutoff `B ≥ N` handling ALL finitely many `ω : Fin k → Fin m`.
  have hexB : ∀ ω : Fin k → Fin m, ∃ B : ℕ, N ≤ B ∧
      1 - ∑ M ∈ Finset.range B, poissonMass (lam * ∑ i : Fin k, v (ω i)) M ≤ η := fun ω => by
    have htend := (hasSum_poissonMass (lam * ∑ i : Fin k, v (ω i))).tendsto_sum_nat
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨B₀, hB₀⟩ := htend η hη
    refine ⟨max N B₀, le_max_left _ _, ?_⟩
    have hdist := hB₀ (max N B₀) (le_max_right _ _)
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (le_abs_self _).trans hdist.le
  choose Bfun hB_ge hB_tail using hexB
  let B : ℕ := max N (Finset.univ.sup Bfun)
  have hNB : N ≤ B := le_max_left _ _
  have hB_tail_all : ∀ ω : Fin k → Fin m,
      1 - ∑ M ∈ Finset.range B, poissonMass (lam * ∑ i : Fin k, v (ω i)) M ≤ η := fun ω => by
    have hle : Bfun ω ≤ B := le_trans (Finset.le_sup (f :=
      Bfun) (Finset.mem_univ ω)) (le_max_right _ _)
    have hmono : ∑ M ∈ Finset.range (Bfun ω), poissonMass (lam * ∑ i : Fin k, v (ω i)) M ≤
        ∑ M ∈ Finset.range B, poissonMass (lam * ∑ i : Fin k, v (ω i)) M :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun M _ _ =>
        poissonMass_nonneg (mul_nonneg hlam.le (Finset.sum_nonneg fun i _ => hv (ω i))) M
    linarith [hB_tail ω]
  let SB : (Fin k → Fin m) → ℝ := fun ω =>
    ∑ c : Fin k → Fin B,
      (∏ i : Fin k, poissonMass (lam * v (ω i)) (c i)) * histTest k N T (fun i => (c i : ℕ))
  have hSB_bounds : ∀ ω, 0 ≤ SB ω ∧ SB ω ≤ 1 := fun ω => by
    constructor
    · exact Finset.sum_nonneg fun c _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => poissonMass_nonneg (hv_lam (ω i)) _)
        (histTest_bounds hT _).1
    · calc SB ω ≤ ∑ c : Fin k → Fin B, ∏ i : Fin k, poissonMass (lam * v (ω i)) (c i) :=
            Finset.sum_le_sum fun c _ => mul_le_of_le_one_right
              (Finset.prod_nonneg fun i _ => poissonMass_nonneg (hv_lam (ω i)) _)
              (histTest_bounds hT _).2
        _ = ∏ i : Fin k, ∑ j : Fin B, poissonMass (lam * v (ω i)) j :=
            (Fintype.prod_sum (fun (i : Fin k) (j : Fin B) => poissonMass (lam * v (ω i)) j)).symm
        _ ≤ 1 := Finset.prod_le_one₀
            (fun i _ => Finset.sum_nonneg fun j _ => poissonMass_nonneg (hv_lam (ω i)) _)
            (fun i _ => by
              rw [← Finset.sum_range (n := B) (fun j => poissonMass (lam * v (ω i)) j)]
              exact sum_range_poissonMass_le_one (hv_lam (ω i)) B)
  -- Step 1: Upper bound on `|E_{πP}[SB] - E_{πM}[SB]|` via product telescoping.
  have havg_eq : ∀ (μ : Fin m → ℝ),
      ∑ ω : Fin k → Fin m, prodPrior μ ω * SB ω =
        ∑ c : Fin k → Fin B,
          (∏ i : Fin k, mixPoi μ (fun r => lam * v r) (c i)) *
            histTest k N T (fun i => (c i : ℕ)) := fun μ => by
    simp only [SB, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hfactor : ∑ ω : Fin k → Fin m, prodPrior μ ω *
        ((∏ i : Fin k, poissonMass (lam * v (ω i)) (c i)) * histTest k N T (fun i => (c i : ℕ))) =
        (∑ ω : Fin k → Fin m, ∏ i : Fin k, μ (ω i) * poissonMass (lam * v (ω i)) (c i)) *
          histTest k N T (fun i => (c i : ℕ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold prodPrior
      rw [← mul_assoc, Finset.prod_mul_distrib]
    rw [hfactor, ← Fintype.prod_sum (fun (i : Fin k) (r : Fin m) =>
      μ r * poissonMass (lam * v r) (c i))]
    rfl
  have hdiff_SB :
      (∑ ω : Fin k → Fin m, prodPrior μP ω * SB ω) -
        (∑ ω : Fin k → Fin m, prodPrior μM ω * SB ω) ≤
      (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (L + 1)) := by
    rw [havg_eq μP, havg_eq μM, ← Finset.sum_sub_distrib]
    have h1 : ∑ c : Fin k → Fin B,
          ((∏ i : Fin k, mixPoi μP (fun r => lam * v r) (c i)) *
              histTest k N T (fun i => (c i : ℕ)) -
            (∏ i : Fin k, mixPoi μM (fun r => lam * v r) (c i)) *
              histTest k N T (fun i => (c i : ℕ))) ≤
        ∑ c : Fin k → Fin B,
          |∏ i : Fin k, mixPoi μP (fun r => lam * v r) (c i) -
            ∏ i : Fin k, mixPoi μM (fun r => lam * v r) (c i)| := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← sub_mul]
      exact (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_nonneg (histTest_bounds hT _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (histTest_bounds hT _).2
    refine h1.trans ?_
    have htel := sum_abs_prod_sub_prod_le
      (fun (_ : Fin k) (j : Fin B) => mixPoi μP (fun r => lam * v r) j)
      (fun (_ : Fin k) (j : Fin B) => mixPoi μM (fun r => lam * v r) j)
      (fun _ j => mixPoi_nonneg hμP hv_lam j)
      (fun _ => by
        rw [← Finset.sum_range (n := B) (fun j => mixPoi μP (fun r => lam * v r) j)]
        exact sum_range_mixPoi_le_one hμP hsumP hv_lam B)
      (fun _ j => mixPoi_nonneg hμM hv_lam j)
      (fun _ => by
        rw [← Finset.sum_range (n := B) (fun j => mixPoi μM (fun r => lam * v r) j)]
        exact sum_range_mixPoi_le_one hμM hsumM hv_lam B)
    refine htel.trans ?_
    calc ∑ _i : Fin k, ∑ j : Fin B,
            |mixPoi μP (fun r => lam * v r) j - mixPoi μM (fun r => lam * v r) j|
        = (k : ℝ) * ∑ j ∈ Finset.range B,
            |mixPoi μP (fun r => lam * v r) j - mixPoi μM (fun r => lam * v r) j| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_range]
      _ ≤ (k : ℝ) * ∑' j : ℕ,
            |mixPoi μP (fun r => lam * v r) j - mixPoi μM (fun r => lam * v r) j| :=
          mul_le_mul_of_nonneg_left
            (hs_l1.sum_le_tsum (Finset.range B) fun _ _ => abs_nonneg _) (Nat.cast_nonneg k)
      _ ≤ (k : ℝ) * (3 * (1 / 2 : ℝ) ^ (L + 1)) :=
          mul_le_mul_of_nonneg_left hl1_le (Nat.cast_nonneg k)
  -- Step 2: Lower bound on `E_{πP}[SB]`.
  have hE_plus : aP * (1 - etaP) - Real.exp (-μ_min / 12) - η ≤
      ∑ ω : Fin k → Fin m, prodPrior μP ω * SB ω := by
    have hpt : ∀ ω : Fin k → Fin m,
        prodPrior μP ω *
          ((if GP ω then aP else 0) - Real.exp (-μ_min / 12) - η) ≤
        prodPrior μP ω * SB ω := fun ω => by
      refine mul_le_mul_of_nonneg_left ?_ (prodPrior_nonneg hμP ω)
      by_cases hω : GP ω
      · simp only [hω, ↓reduceIte]
        have hSω := hGP_S ω hω
        have hlam_ω := hGP_lam ω hω
        let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv (ω i)) hSω
        have happ := sum_hist_approx_iid hNB (fun i => hv (ω i)) hSω Pω
          (pmfOfWeights_toReal _ _ hSω) hlam hT
        have hlow_tail : ∑ M ∈ Finset.range N, poissonMass (lam * ∑ i : Fin k, v (ω i)) M ≤
            Real.exp (-μ_min / 12) := by
          refine (poissonMass_lower_tail_le hlam_ω.1).trans (Real.exp_le_exp.mpr ?_)
          linarith [hlam_ω.2]
        have hacc := hGP_acc ω hω
        have hcut := hB_tail_all ω
        linarith [happ.1]
      · simp only [hω, ↓reduceIte]
        linarith [(hSB_bounds ω).1, Real.exp_pos (-μ_min / 12)]
    have hsum_ge := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
    have hG_mass : 1 - etaP ≤ ∑ ω : Fin k →
      Fin m, prodPrior μP ω * (if GP ω then (1 : ℝ) else 0) := by
      have htot : ∑ ω : Fin k → Fin m, prodPrior μP ω * (if GP ω then (1 : ℝ) else 0) +
          ∑ ω : Fin k → Fin m, prodPrior μP ω * (if GP ω then (0 : ℝ) else 1) = 1 := by
        rw [← Finset.sum_add_distrib]
        have heq : ∀ ω, prodPrior μP ω * (if GP ω then (1 : ℝ) else 0) +
            prodPrior μP ω * (if GP ω then (0 : ℝ) else 1) = prodPrior μP ω := fun ω => by
          split_ifs <;> ring
        simp_rw [heq]
        exact sum_prodPrior hsumP
      linarith
    have hlhs_simp :
        ∑ ω : Fin k → Fin m,
            prodPrior μP ω * ((if GP ω then aP else 0) - Real.exp (-μ_min / 12) - η) =
          aP * (∑ ω : Fin k → Fin m, prodPrior μP ω * (if GP ω then (1 : ℝ) else 0)) -
            Real.exp (-μ_min / 12) - η := by
      have hterm : ∀ ω : Fin k → Fin m,
          prodPrior μP ω * ((if GP ω then aP else 0) - Real.exp (-μ_min / 12) - η) =
            aP * (prodPrior μP ω * (if GP ω then (1 : ℝ) else 0)) -
              prodPrior μP ω * (Real.exp (-μ_min / 12) + η) := fun ω => by
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_prodPrior hsumP, one_mul]
      ring
    rw [hlhs_simp] at hsum_ge
    nlinarith
  -- Step 3: Upper bound on `E_{πM}[SB]` (note: upper bound of `SB` needs no Poisson lower tail).
  have hE_minus : ∑ ω : Fin k → Fin m, prodPrior μM ω * SB ω ≤ aM + etaM + η := by
    have hpt : ∀ ω : Fin k → Fin m,
        prodPrior μM ω * SB ω ≤
          prodPrior μM ω * (aM + (if GM ω then (0 : ℝ) else 1) + η) := fun ω => by
      refine mul_le_mul_of_nonneg_left ?_ (prodPrior_nonneg hμM ω)
      by_cases hω : GM ω
      · simp only [hω, ↓reduceIte, add_zero]
        have hSω := hGM_S ω hω
        let Pω := pmfOfWeights (fun i => v (ω i)) (fun i => hv (ω i)) hSω
        have happ := sum_hist_approx_iid hNB (fun i => hv (ω i)) hSω Pω
          (pmfOfWeights_toReal _ _ hSω) hlam hT
        have hacc := hGM_acc ω hω
        have hcut := hB_tail_all ω
        linarith [happ.2]
      · simp only [hω, ↓reduceIte]
        linarith [(hSB_bounds ω).2]
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpt ω
    have hrhs_simp :
        ∑ ω : Fin k → Fin m, prodPrior μM ω * (aM + (if GM ω then (0 : ℝ) else 1) + η) =
          aM + (∑ ω : Fin k → Fin m, prodPrior μM ω * (if GM ω then (0 : ℝ) else 1)) + η := by
      have hterm : ∀ ω : Fin k → Fin m,
          prodPrior μM ω * (aM + (if GM ω then (0 : ℝ) else 1) + η) =
            prodPrior μM ω * (aM + η) + prodPrior μM ω * (if GM ω then (0 : ℝ) else 1) :=
              fun ω => by
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prodPrior hsumM, one_mul]
      ring
    rw [hrhs_simp] at hsum_le
    linarith
  have h2η : 2 * η = ε := by simp only [η]; ring
  linarith

end

end Papers.arxiv_2403_09033
