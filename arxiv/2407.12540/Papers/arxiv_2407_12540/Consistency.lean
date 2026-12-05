module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12540.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Consistency and Local Truncation Error Bounds for MPLM Methods

Formalization of the algebraic pre-consistency bridge, ODE trajectory smoothness bootstrap,
$O(h^{p+1})$ linear multistep defect bound, and sufficient order-$p$ consistency condition
(`thm:Consis_order_p`) from Sections 2–3 of Izzo, Messina, Pezzella, and Vecchio
(`arXiv:2407.12540`).

## Main declarations

* **Multistep consistency bridge**:
  `Papers.arxiv_2407_12540.MPLMMethod.lmPreConsistent_iff_isConsistentOfOrder`,
  `Papers.arxiv_2407_12540.MPLMMethod.sum_beta_ge_one_of_lmPreConsistent`,
  `Papers.arxiv_2407_12540.MPLMMethod.sum_beta_pos_of_lmPreConsistent`.
* **ODE smoothness bootstrap & local `deltaLM` Taylor bound**:
  `Papers.arxiv_2407_12540.contDiffOn_odeTrajectory`,
  `Papers.arxiv_2407_12540.localTruncationError_sub_deltaLM_eq`,
  `Papers.arxiv_2407_12540.norm_deltaLM_le`.
* **Theorem 3.1 (sufficient condition for order-$p$ consistency)**:
  `Papers.arxiv_2407_12540.odeTrajectory_mem_omegaZero`,
  `Papers.arxiv_2407_12540.odeTrajectory_pos_lower_bound`,
  `Papers.arxiv_2407_12540.localTruncationError_bound_of_pwd_family`,
  `Papers.arxiv_2407_12540.localTruncationError_bound_of_sigma`.

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 2:
    `MPLMMethod.lmPreConsistent_iff_isConsistentOfOrder`,
    `MPLMMethod.sum_beta_ge_one_of_lmPreConsistent`,
    `MPLMMethod.sum_beta_pos_of_lmPreConsistent`.
  - Section 3:
    `contDiffOn_odeTrajectory`, `localTruncationError_sub_deltaLM_eq`, `norm_deltaLM_le`.
  - Section 3:
    `odeTrajectory_mem_omegaZero`, `odeTrajectory_pos_lower_bound`,
    `localTruncationError_bound_of_pwd_family`, `localTruncationError_bound_of_sigma`.

## Formalization Notes

* The proof of `\label{thm:Consis_order_p}` relies implicitly on positivity of `y(t)` (noted by the
  authors' comment at line 301), which is furnished here by `[IsPositivePDS pds]` and strictly
  positive initial data `∀ i, 0 < y₀ i`.
-/

@[expose] public section

open scoped ContDiff

namespace Papers.arxiv_2407_12540

/-! ### 1. Multistep Consistency Bridge -/

section MultistepConsistencyBridge

open Polynomial

private lemma multistepDefect_toLinearMultistep_eq {k : ℕ} (M : MPLMMethod k)
    (f f' : ℝ → ℝ) :
    M.toLinearMultistep.multistepDefect f f' 0 1 =
      f (k : ℝ) - (∑ r : Fin k, M.alpha r * f ((k : ℝ) - ((r : ℝ) + 1))) -
        ∑ r : Fin k, M.beta r * f' ((k : ℝ) - ((r : ℝ) + 1)) := by
  rw [LinearMultistep.multistepDefect_apply, Fin.sum_univ_castSucc]
  have hlast_α : M.toLinearMultistep.alpha (Fin.last k) = 1 := by
    rw [MPLMMethod.toLinearMultistep_alpha]
    simp [Fin.val_last]
  have hlast_β : M.toLinearMultistep.beta (Fin.last k) = 0 := by
    rw [MPLMMethod.toLinearMultistep_beta]
    simp [Fin.val_last]
  rw [hlast_α, hlast_β]
  simp only [zero_add, mul_one, Fin.val_last, smul_eq_mul]
  have hrev := Equiv.sum_comp (Fin.revPerm (n := k)) (fun r : Fin k ↦
    M.alpha r * f ((k : ℝ) - ((r : ℝ) + 1)) + M.beta r * f' ((k : ℝ) - ((r : ℝ) + 1)))
  have hcast : ∑ j : Fin k,
      (M.toLinearMultistep.alpha (Fin.castSucc j) * f (j : ℝ) -
        M.toLinearMultistep.beta (Fin.castSucc j) * f' (j : ℝ)) =
      -∑ r : Fin k,
        (M.alpha r * f ((k : ℝ) - ((r : ℝ) + 1)) + M.beta r * f' ((k : ℝ) - ((r : ℝ) + 1))) := by
    rw [← hrev, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : ((Fin.castSucc j : Fin (k + 1)) : ℕ) < k := by simp [j.isLt]
    rw [MPLMMethod.toLinearMultistep_alpha, MPLMMethod.toLinearMultistep_beta,
      dite_eq_left hj, dite_eq_left hj]
    have hidx : (⟨k - 1 - ((Fin.castSucc j : Fin (k + 1)) : ℕ), by omega⟩ : Fin k) = j.rev := by
      ext
      simp only [Fin.val_castSucc, Fin.val_rev]
      omega
    have hval : ((j.rev : Fin k) : ℝ) + 1 = (k : ℝ) - (j : ℝ) := by
      have hjle : (j : ℕ) + 1 ≤ k := j.isLt
      rw [Fin.val_rev, Nat.cast_sub hjle, Nat.cast_add, Nat.cast_one]
      ring
    have hsub : (k : ℝ) - (((j.rev : Fin k) : ℝ) + 1) = (j : ℝ) := by
      rw [hval]
      ring
    change -M.alpha ⟨k - 1 - (j : ℕ), _⟩ * f (j : ℝ) - M.beta ⟨k - 1 - (j : ℕ), _⟩ * f' (j : ℝ) =
      -(M.alpha (Fin.revPerm j) * f ((k : ℝ) - ((Fin.revPerm j : ℝ) + 1)) +
        M.beta (Fin.revPerm j) * f' ((k : ℝ) - ((Fin.revPerm j : ℝ) + 1)))
    have hidx' : (⟨k - 1 - (j : ℕ), by omega⟩ : Fin k) = j.rev := hidx
    rw [hidx']
    change -M.alpha j.rev * f (j : ℝ) - M.beta j.rev * f' (j : ℝ) =
      -(M.alpha j.rev * f ((k : ℝ) - ((j.rev : ℝ) + 1)) +
        M.beta j.rev * f' ((k : ℝ) - ((j.rev : ℝ) + 1)))
    rw [hsub]
    ring
  simp only [Fin.val_castSucc, one_mul] at hcast ⊢
  rw [hcast, Finset.sum_add_distrib]
  ring

/-- Backward-offset pre-consistency `M.LMPreConsistent p` is equivalent to classical
order-`p` linear multistep consistency `M.toLinearMultistep.IsConsistentOfOrder p`. -/
theorem MPLMMethod.lmPreConsistent_iff_isConsistentOfOrder {k p : ℕ} (M : MPLMMethod k) :
    M.LMPreConsistent p ↔ M.toLinearMultistep.IsConsistentOfOrder p := by
  rw [MPLMMethod.lmPreConsistent_iff,
    LinearMultistep.isConsistentOfOrder_iff_polynomial_defect_eq_zero]
  constructor
  · intro ⟨hα, hq⟩ P hPdeg
    let Q : ℝ[X] := P.comp (C (k : ℝ) - X)
    have hQdeg : Q.degree ≤ p := by
      have hk1 : (C (k : ℝ) - X : ℝ[X]).natDegree ≤ 1 := by
        calc (C (k : ℝ) - X : ℝ[X]).natDegree
            ≤ max (C (k : ℝ)).natDegree X.natDegree := natDegree_sub_le _ _
          _ ≤ 1 := by simp
      calc Q.degree ≤ (Q.natDegree : WithBot ℕ) := degree_le_natDegree
        _ ≤ ((P.natDegree * (C (k : ℝ) - X).natDegree : ℕ) : WithBot ℕ) := by
          exact_mod_cast natDegree_comp_le
        _ ≤ ((P.natDegree * 1 : ℕ) : WithBot ℕ) := by
          exact_mod_cast Nat.mul_le_mul_left P.natDegree hk1
        _ = (P.natDegree : WithBot ℕ) := by rw [mul_one]
        _ ≤ p := by exact_mod_cast natDegree_le_iff_degree_le.mpr hPdeg
    have hQderiv : ∀ τ : ℝ, Q.derivative.eval τ = -P.derivative.eval ((k : ℝ) - τ) := by
      intro τ
      have hcomp := derivative_comp P (C (k : ℝ) - X)
      have hlin : (C (k : ℝ) - X : ℝ[X]).derivative = -1 := by simp
      rw [show Q = P.comp (C (k : ℝ) - X) from rfl, hcomp, hlin]
      simp [eval_comp]
    have hdef := multistepDefect_toLinearMultistep_eq M
      (fun τ ↦ P.eval τ) (fun τ ↦ P.derivative.eval τ)
    have hQeval : ∀ τ : ℝ, Q.eval τ = P.eval ((k : ℝ) - τ) := fun τ ↦ by
      simp [Q, eval_comp]
    have hQ_zero : ∀ q ≤ p,
        (X ^ q : ℝ[X]).eval 0 -
          (∑ r : Fin k, M.alpha r * (X ^ q : ℝ[X]).eval ((r : ℝ) + 1)) +
          ∑ r : Fin k, M.beta r * (X ^ q : ℝ[X]).derivative.eval ((r : ℝ) + 1) = 0 := by
      intro q hqp
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · simp [hα]
      · have h0 := hq q hqpos hqp
        have hpow : (0 : ℝ) ^ q = 0 := zero_pow (Nat.ne_of_gt hqpos)
        simp only [eval_pow, eval_X, hpow, zero_sub, derivative_X_pow, eval_mul, eval_C]
        calc -(∑ r : Fin k, M.alpha r * ((r : ℝ) + 1) ^ q) +
              ∑ r : Fin k, M.beta r * ((q : ℝ) * ((r : ℝ) + 1) ^ (q - 1))
            = -∑ r : Fin k, (M.alpha r * ((r : ℝ) + 1) ^ q -
                M.beta r * ((q : ℝ) * ((r : ℝ) + 1) ^ (q - 1))) := by
              rw [Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg, add_comm]
          _ = -∑ r : Fin k, (((r : ℝ) + 1) ^ q * M.alpha r -
                (q : ℝ) * ((r : ℝ) + 1) ^ (q - 1) * M.beta r) := by
              refine congrArg Neg.neg (Finset.sum_congr rfl fun r _ ↦ by ring)
          _ = 0 := by rw [h0, neg_zero]
    have hQ_all : Q.eval 0 - (∑ r : Fin k, M.alpha r * Q.eval ((r : ℝ) + 1)) +
        ∑ r : Fin k, M.beta r * Q.derivative.eval ((r : ℝ) + 1) = 0 := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hQnat : Q.natDegree ≤ p := natDegree_le_iff_degree_le.mpr hQdeg
        have hexp : Q = ∑ q ∈ Finset.range (p + 1), C (Q.coeff q) * X ^ q := by
          simpa [C_mul_X_pow_eq_monomial] using as_sum_range' Q (p + 1) (Nat.lt_succ_of_le hQnat)
        have hevQ : ∀ τ, Q.eval τ =
            ∑ q ∈ Finset.range (p + 1), Q.coeff q * (X ^ q : ℝ[X]).eval τ :=
          fun τ ↦ by simpa using eval_eq_sum_range' (Nat.lt_succ_of_le hQnat) τ
        have hevQ' : ∀ τ, Q.derivative.eval τ =
            ∑ q ∈ Finset.range (p + 1), Q.coeff q * (X ^ q : ℝ[X]).derivative.eval τ := by
          intro τ
          conv_lhs => rw [hexp]; rw [derivative_sum, eval_finsetSum]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [derivative_C_mul, eval_mul, eval_C]
        simp only [hevQ, hevQ', Finset.mul_sum]
        calc (∑ q ∈ Finset.range (p + 1), Q.coeff q * (X ^ q : ℝ[X]).eval 0) -
              (∑ r : Fin k, ∑ q ∈ Finset.range (p + 1),
                M.alpha r * (Q.coeff q * (X ^ q : ℝ[X]).eval ((r : ℝ) + 1))) +
              (∑ r : Fin k, ∑ q ∈ Finset.range (p + 1),
                M.beta r * (Q.coeff q * (X ^ q : ℝ[X]).derivative.eval ((r : ℝ) + 1)))
            = ∑ q ∈ Finset.range (p + 1), Q.coeff q * ((X ^ q : ℝ[X]).eval 0 -
                (∑ r : Fin k, M.alpha r * (X ^ q : ℝ[X]).eval ((r : ℝ) + 1)) +
                ∑ r : Fin k, M.beta r * (X ^ q : ℝ[X]).derivative.eval ((r : ℝ) + 1)) := by
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (p + 1))]
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (p + 1))]
              rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              simp only [Finset.mul_sum, mul_sub, mul_add]
              congr 1
              · congr 1
                refine Finset.sum_congr rfl fun r _ ↦ by ring
              · refine Finset.sum_congr rfl fun r _ ↦ by ring
          _ = 0 := Finset.sum_eq_zero fun q hq ↦ by
              rw [hQ_zero q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), mul_zero]
    rw [hdef]
    calc P.eval (k : ℝ) - (∑ r : Fin k, M.alpha r * P.eval ((k : ℝ) - ((r : ℝ) + 1))) -
          ∑ r : Fin k, M.beta r * P.derivative.eval ((k : ℝ) - ((r : ℝ) + 1))
        = Q.eval 0 - (∑ r : Fin k, M.alpha r * Q.eval ((r : ℝ) + 1)) +
            ∑ r : Fin k, M.beta r * Q.derivative.eval ((r : ℝ) + 1) := by
          simp only [hQeval, hQderiv, sub_zero, mul_neg, Finset.sum_neg_distrib]
          ring
      _ = 0 := hQ_all
  · intro hpoly
    refine ⟨?_, fun q hq1 hqp ↦ ?_⟩
    · have h0 := hpoly 1 (by simp)
      rw [multistepDefect_toLinearMultistep_eq] at h0
      simp only [eval_one, derivative_one, eval_zero, mul_one, mul_zero, Finset.sum_const_zero,
        sub_zero, sub_eq_zero] at h0
      exact h0.symm
    · let P : ℝ[X] := ((C (k : ℝ) - X) ^ q)
      have hPdeg : P.degree ≤ p := by
        have hk1 : (C (k : ℝ) - X : ℝ[X]).natDegree ≤ 1 := by
          calc (C (k : ℝ) - X : ℝ[X]).natDegree
              ≤ max (C (k : ℝ)).natDegree X.natDegree := natDegree_sub_le _ _
            _ ≤ 1 := by simp
        calc P.degree ≤ (P.natDegree : WithBot ℕ) := degree_le_natDegree
          _ ≤ ((q * (C (k : ℝ) - X).natDegree : ℕ) : WithBot ℕ) := by
            exact_mod_cast natDegree_pow_le
          _ ≤ ((q * 1 : ℕ) : WithBot ℕ) := by
            exact_mod_cast Nat.mul_le_mul_left q hk1
          _ = (q : WithBot ℕ) := by rw [mul_one]
          _ ≤ p := by exact_mod_cast hqp
      have h0 := hpoly P hPdeg
      rw [multistepDefect_toLinearMultistep_eq] at h0
      have hPeval : ∀ τ : ℝ, P.eval τ = ((k : ℝ) - τ) ^ q := fun τ ↦ by simp [P]
      have hPderiv : ∀ τ : ℝ, P.derivative.eval τ = -(q : ℝ) * ((k : ℝ) - τ) ^ (q - 1) := by
        intro τ
        have hder : P.derivative = C (q : ℝ) * (C (k : ℝ) - X) ^ (q - 1) * (-1) := by
          have hp := derivative_pow (C (k : ℝ) - X : ℝ[X]) q
          have hlin : (C (k : ℝ) - X : ℝ[X]).derivative = -1 := by simp
          rw [show P = (C (k : ℝ) - X) ^ q from rfl, hp, hlin]
        rw [hder]
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_neg, eval_one]
        ring
      simp only [hPeval, hPderiv, sub_self, zero_pow (Nat.ne_of_gt hq1), zero_sub] at h0
      have hsub : ∀ r : Fin k, (k : ℝ) - ((k : ℝ) - ((r : ℝ) + 1)) = (r : ℝ) + 1 := fun r ↦ by ring
      simp only [hsub] at h0
      calc ∑ r : Fin k, (((r : ℝ) + 1) ^ q * M.alpha r -
              (q : ℝ) * ((r : ℝ) + 1) ^ (q - 1) * M.beta r)
          = -(-∑ r : Fin k, M.alpha r * ((r : ℝ) + 1) ^ q -
              ∑ r : Fin k, M.beta r * (-(q : ℝ) * ((r : ℝ) + 1) ^ (q - 1))) := by
            rw [neg_sub', neg_neg, sub_eq_add_neg, Finset.sum_sub_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun r _ ↦ by ring
            · rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = -0 := by rw [h0]
        _ = 0 := neg_zero

/-- For an `MPLMMethod` with non-negative coefficients satisfying pre-consistency of order
`p ≥ 1`, the sum of rate weights satisfies `1 ≤ ∑ r, M.beta r`. -/
theorem MPLMMethod.sum_beta_ge_one_of_lmPreConsistent {k p : ℕ} (M : MPLMMethod k)
    [NonnegCoeffs M] (hp : 1 ≤ p) (hcons : M.LMPreConsistent p) :
    1 ≤ ∑ r : Fin k, M.beta r := by
  have h1 := ((M.lmPreConsistent_iff p).mp hcons).2 1 le_rfl hp
  simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    Finset.sum_sub_distrib, sub_eq_zero] at h1
  have hle : ∑ r : Fin k, M.alpha r ≤ ∑ r : Fin k, ((r : ℝ) + 1) * M.alpha r := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hαr : 0 ≤ M.alpha r := NonnegCoeffs.alpha_nonneg r
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ r from Nat.cast_nonneg _]
    linarith [mul_le_mul_of_nonneg_right hr1 hαr]
  calc (1 : ℝ) = ∑ r : Fin k, M.alpha r := ((M.lmPreConsistent_iff p).mp hcons).1.symm
    _ ≤ ∑ r : Fin k, ((r : ℝ) + 1) * M.alpha r := hle
    _ = ∑ r : Fin k, M.beta r := h1

/-- For an `MPLMMethod` with non-negative coefficients satisfying pre-consistency of order
`p ≥ 1`, the sum of rate weights is strictly positive. -/
theorem MPLMMethod.sum_beta_pos_of_lmPreConsistent {k p : ℕ} (M : MPLMMethod k)
    [NonnegCoeffs M] (hp : 1 ≤ p) (hcons : M.LMPreConsistent p) :
    0 < ∑ r : Fin k, M.beta r :=
  lt_of_lt_of_le zero_lt_one (M.sum_beta_ge_one_of_lmPreConsistent hp hcons)

end MultistepConsistencyBridge

/-! ### 2. ODE Smoothness Bootstrap & Local `deltaLM` Taylor Bound -/

section ODESmoothnessAndTaylor

/-- Restricting a `C^m` function on `u` to a subset `s ⊆ u` with `UniqueDiffOn ℝ s` preserves
iterated derivatives of order `d ≤ m` on `s`. -/
private lemma iteratedDerivWithin_eq_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {s u : Set ℝ} {m d : ℕ} (hsu : s ⊆ u) (hs : UniqueDiffOn ℝ s)
    (hu : UniqueDiffOn ℝ u) (hf : ContDiffOn ℝ m f u) (hdm : d ≤ m) :
    ∀ t ∈ s, iteratedDerivWithin d f s t = iteratedDerivWithin d f u t := by
  intro t ht
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
  have hf_d : ContDiffOn ℝ d f u := hf.of_le (by exact_mod_cast hdm)
  rw [iteratedFDerivWithin_subset hsu hs hu hf_d ht]

/-- If `y` solves `pds.IsODETrajectory y y₀ (Set.Icc 0 T)` (`0 < T`), remains inside `Ω`, and
`pds.rhsVec` is `C^p` on `Ω`, then `y` is `C^(p + 1)` on `[0, T]`. -/
theorem contDiffOn_odeTrajectory {N p : ℕ} {pds : ProdDestruction N} {T : ℝ} (hT : 0 < T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} {Ω : Set (Fin N → ℝ)}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T))
    (hyΩ : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω)
    (hrhs : ContDiffOn ℝ p pds.rhsVec Ω) :
    ContDiffOn ℝ (p + 1 : ℕ) y (Set.Icc 0 T) := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hy_ode := isODETrajectory_iff.mp hy
  have hdiff : DifferentiableOn ℝ y (Set.Icc 0 T) :=
    fun t ht ↦ (hy_ode.2 t ht).differentiableWithinAt
  have hderiv_eq : ∀ t ∈ Set.Icc 0 T, derivWithin y (Set.Icc 0 T) t = pds.rhsVec (y t) :=
    fun t ht ↦ (hy_ode.2 t ht).derivWithin (hu t ht)
  have hboot : ∀ m : ℕ, m ≤ p → ContDiffOn ℝ (m + 1 : ℕ) y (Set.Icc 0 T) := by
    intro m hm
    induction m with
    | zero =>
      have hy_cont : ContDiffOn ℝ 0 y (Set.Icc 0 T) :=
        contDiffOn_zero.mpr hdiff.continuousOn
      have hrhs_cont : ContinuousOn pds.rhsVec Ω := (hrhs.of_le zero_le).continuousOn
      have hdv_cont : ContDiffOn ℝ 0 (derivWithin y (Set.Icc 0 T)) (Set.Icc 0 T) :=
        contDiffOn_zero.mpr
          ((hrhs_cont.comp hy_cont.continuousOn hyΩ).congr fun t ht ↦ hderiv_eq t ht)
      rw [show ((0 + 1 : ℕ) : WithTop ℕ∞) = (0 : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hdiff, fun h ↦ by simp at h, hdv_cont⟩
    | succ m ih =>
      have hy_m : ContDiffOn ℝ (m + 1 : ℕ) y (Set.Icc 0 T) := ih (Nat.le_of_succ_le hm)
      have hrhs_m : ContDiffOn ℝ (m + 1 : ℕ) pds.rhsVec Ω := hrhs.of_le (by exact_mod_cast hm)
      have hdv : ContDiffOn ℝ (m + 1 : ℕ) (derivWithin y (Set.Icc 0 T)) (Set.Icc 0 T) :=
        (hrhs_m.comp hy_m hyΩ).congr hderiv_eq
      rw [show ((m + 1 + 1 : ℕ) : WithTop ℕ∞) = ((m + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast,
        contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hdiff, fun h ↦ by simp at h, hdv⟩
  exact hboot p le_rfl

/-- Algebraic decomposition of `M.localTruncationError - M.deltaLM` along any trajectory `y` and
any denominator map `σ`. -/
lemma localTruncationError_sub_deltaLM_eq {k N : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ) (y : ℝ → Fin N → ℝ) (h : ℝ) (n : ℕ) (i : Fin N) :
    M.localTruncationError pds σ y h n i - M.deltaLM pds y h n i =
      h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
        (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
          (1 - y ((n : ℝ) * h) j / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
        pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
          (1 - y ((n : ℝ) * h) i / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i)) := by
  rw [MPLMMethod.localTruncationError_apply, MPLMMethod.deltaLM_apply]
  have hsub : ∀ r : Fin k,
      (∑ j : Fin N, (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
          (y ((n : ℝ) * h) j / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
        pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
          (y ((n : ℝ) * h) i / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i))) -
      ((∑ j : Fin N, pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j) -
        ∑ j : Fin N, pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j) =
      -(∑ j : Fin N,
        (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
          (1 - y ((n : ℝ) * h) j / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
        pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
          (1 - y ((n : ℝ) * h) i / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i))) := by
    intro r
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have houter :
      (y ((n : ℝ) * h) i - ∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i -
        h * ∑ r : Fin k, M.beta r * ∑ j : Fin N,
          (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
            (y ((n : ℝ) * h) j / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
          pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
            (y ((n : ℝ) * h) i / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i))) -
      (y ((n : ℝ) * h) i - ∑ r : Fin k, M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i -
        h * ∑ r : Fin k, M.beta r *
          ((∑ j : Fin N, pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j) -
            ∑ j : Fin N, pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j)) =
      -(h * ∑ r : Fin k, M.beta r *
          ((∑ j : Fin N, (pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
              (y ((n : ℝ) * h) j / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) j) -
            pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j *
              (y ((n : ℝ) * h) i / σ (fun s ↦ y (((n - 1 - (s : ℕ) : ℕ) : ℝ) * h)) i))) -
          ((∑ j : Fin N, pds.prod (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j) -
            ∑ j : Fin N, pds.dest (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i j))) := by
    rw [sub_sub_sub_cancel_left, ← neg_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [houter]
  simp only [hsub, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- Order-`p` linear multistep local truncation error bound `|M.deltaLM pds y h n i| ≤ C * h^(p+1)`
for trajectories of a PDS with `C^p` right-hand side on `Ω` (`1 ≤ p`, `M.LMPreConsistent p`). -/
theorem norm_deltaLM_le {k N p : ℕ} (M : MPLMMethod k) (pds : ProdDestruction N)
    {T : ℝ} (hT : 0 < T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ} {Ω : Set (Fin N → ℝ)}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hyΩ : ∀ t ∈ Set.Icc 0 T, y t ∈ Ω)
    (hp : 1 ≤ p) (hrhs : ContDiffOn ℝ (p : ℕ) pds.rhsVec Ω) (hcons : M.LMPreConsistent p) :
    ∃ C ≥ 0, ∀ h : ℝ, 0 ≤ h → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |M.deltaLM pds y h n i| ≤ C * h ^ (p + 1) := by
  have hy_cd : ContDiffOn ℝ (p + 1 : ℕ) y (Set.Icc 0 T) :=
    contDiffOn_odeTrajectory hT hy hyΩ hrhs
  have hu : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hy_ode := isODETrajectory_iff.mp hy
  let g : ℝ → ℝ := fun t ↦ ‖iteratedDerivWithin (p + 1) y (Set.Icc 0 T) t‖
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (hy_cd.continuousOn_iteratedDerivWithin (by exact_mod_cast le_rfl) hu).norm
  have hcomp : IsCompact (Set.Icc 0 T) := isCompact_Icc
  have hne : (Set.Icc 0 T).Nonempty := ⟨0, le_rfl, hT.le⟩
  obtain ⟨t_max, _, hmax⟩ := hcomp.exists_isMaxOn hne hg_cont
  let B : ℝ := g t_max
  have hB_nonneg : 0 ≤ B := norm_nonneg _
  have hB_bound : ∀ t ∈ Set.Icc 0 T, ‖iteratedDerivWithin (p + 1) y (Set.Icc 0 T) t‖ ≤ B :=
    fun t ht ↦ hmax ht
  let W : ℝ := ∑ j : Fin (k + 1),
    ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |M.toLinearMultistep.alpha j| +
      (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.toLinearMultistep.beta j|)
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨B * W, mul_nonneg hB_nonneg hW_nonneg, fun h hh n hn hnT i ↦ ?_⟩
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · have hα := ((M.lmPreConsistent_iff p).mp hcons).1
    rw [MPLMMethod.deltaLM_eq_rhsVec]
    simp only [mul_zero, zero_mul, sub_zero, zero_pow (Nat.succ_ne_zero p)]
    rw [← Finset.sum_mul, hα, one_mul, sub_self, abs_zero]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hp_eq : p = m + 1 := hm
    have hconsLM : M.toLinearMultistep.IsConsistentOfOrder p :=
      (M.lmPreConsistent_iff_isConsistentOfOrder).mp hcons
    let t₀ : ℝ := ((n - k : ℕ) : ℝ) * h
    have ht₀_nonneg : 0 ≤ t₀ := mul_nonneg (Nat.cast_nonneg _) hh
    have htk_eq : t₀ + (k : ℝ) * h = (n : ℝ) * h := by
      dsimp [t₀]
      rw [Nat.cast_sub hn]
      ring
    have hsub_Icc : Set.Icc t₀ (t₀ + (k : ℝ) * h) ⊆ Set.Icc 0 T :=
      Set.Icc_subset_Icc ht₀_nonneg (htk_eq.symm ▸ hnT)
    have h_delta_eq : M.deltaLM pds y h n i =
        M.toLinearMultistep.multistepDefect y (derivWithin y (Set.Icc 0 T)) t₀ h i := by
      rw [MPLMMethod.deltaLM_eq_rhsVec]
      rw [LinearMultistep.multistepDefect_apply]
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_castSucc]
      have hlast_α : M.toLinearMultistep.alpha (Fin.last k) = 1 := by
        rw [MPLMMethod.toLinearMultistep_alpha]
        simp [Fin.val_last]
      have hlast_β : M.toLinearMultistep.beta (Fin.last k) = 0 := by
        rw [MPLMMethod.toLinearMultistep_beta]
        simp [Fin.val_last]
      rw [hlast_α, hlast_β]
      simp only [Fin.val_last, htk_eq, one_mul]
      have hrev := Equiv.sum_comp (Fin.revPerm (n := k)) (fun r : Fin k ↦
        M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i +
          h * M.beta r * pds.rhsVec (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i)
      have hsum_cast :
          ∑ j : Fin k, (M.toLinearMultistep.alpha (Fin.castSucc j) * y (t₀ + (j : ℝ) * h) i -
            h * M.toLinearMultistep.beta (Fin.castSucc j) *
              derivWithin y (Set.Icc 0 T) (t₀ + (j : ℝ) * h) i) =
          -(∑ r : Fin k, (M.alpha r * y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) i +
            h * M.beta r * pds.rhsVec (y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i)) := by
        rw [← hrev, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : ((Fin.castSucc j : Fin (k + 1)) : ℕ) < k := by simp [j.isLt]
        rw [MPLMMethod.toLinearMultistep_alpha, MPLMMethod.toLinearMultistep_beta,
          dite_eq_left hj, dite_eq_left hj]
        have hidx : (⟨k - 1 - ((Fin.castSucc j : Fin (k + 1)) : ℕ), by omega⟩ : Fin k) = j.rev := by
          ext
          simp only [Fin.val_castSucc, Fin.val_rev]
          omega
        have hsub : t₀ + (j : ℝ) * h = (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h) := by
          dsimp only [t₀]
          have hj_lt : (j : ℕ) < k := j.isLt
          rw [Fin.val_rev]
          have hcast_j : ((n - 1 - (k - ((j : ℕ) + 1)) : ℕ) : ℝ) =
              ((n - k + (j : ℕ) : ℕ) : ℝ) := by
            congr 1; omega
          rw [hcast_j, Nat.cast_add, Nat.cast_sub hn]
          ring
        have hdv_j : derivWithin y (Set.Icc 0 T) (t₀ + (j : ℝ) * h) i =
            pds.rhsVec (y (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h)) i := by
          have hr_mem : (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h) ∈ Set.Icc 0 T := by
            refine ⟨mul_nonneg (Nat.cast_nonneg _) hh, ?_⟩
            have hle : n - 1 - (j.rev : ℕ) ≤ n := by omega
            calc (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h) ≤ (n : ℝ) * h :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hh
              _ ≤ T := hnT
          rw [hsub]
          exact congrFun ((hy_ode.2 _ hr_mem).derivWithin (hu _ hr_mem)) i
        simp only [Fin.val_castSucc] at hidx ⊢
        have hidx' : (⟨k - 1 - (j : ℕ), by omega⟩ : Fin k) = j.rev := hidx
        change -M.alpha ⟨k - 1 - (j : ℕ), _⟩ * y (t₀ + (j : ℝ) * h) i -
            h * M.beta ⟨k - 1 - (j : ℕ), _⟩ * derivWithin y (Set.Icc 0 T) (t₀ + (j : ℝ) * h) i =
          -(M.alpha (Fin.revPerm j) * y (((n - 1 - (Fin.revPerm j : ℕ) : ℕ) : ℝ) * h) i +
            h * M.beta (Fin.revPerm j) *
              pds.rhsVec (y (((n - 1 - (Fin.revPerm j : ℕ) : ℕ) : ℝ) * h)) i)
        rw [hidx']
        change -M.alpha j.rev * y (t₀ + (j : ℝ) * h) i -
            h * M.beta j.rev * derivWithin y (Set.Icc 0 T) (t₀ + (j : ℝ) * h) i =
          -(M.alpha j.rev * y (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h) i +
            h * M.beta j.rev * pds.rhsVec (y (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h)) i)
        rw [hsub]
        have hdv_j' : derivWithin y (Set.Icc 0 T) (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h) i =
            pds.rhsVec (y (((n - 1 - (j.rev : ℕ) : ℕ) : ℝ) * h)) i := by
          simpa [hsub] using hdv_j
        rw [hdv_j']
        ring
      simp only [Fin.val_castSucc] at hsum_cast ⊢
      have hterm0 : h * 0 * derivWithin y (Set.Icc 0 T) (↑n * h) i = 0 := by ring
      rw [hterm0, sub_zero, hsum_cast, Finset.sum_add_distrib, Finset.mul_sum]
      simp only [mul_assoc]
      ring
    rw [h_delta_eq]
    have hnorm_i :
        |M.toLinearMultistep.multistepDefect y (derivWithin y (Set.Icc 0 T)) t₀ h i| ≤
          ‖M.toLinearMultistep.multistepDefect y (derivWithin y (Set.Icc 0 T)) t₀ h‖ :=
      norm_le_pi_norm (M.toLinearMultistep.multistepDefect y (derivWithin y (Set.Icc 0 T)) t₀ h) i
    refine hnorm_i.trans ?_
    let R (d : ℕ) (j : Fin (k + 1)) : Fin N → ℝ :=
      ∫ s in t₀..(t₀ + (j : ℝ) * h),
        ((t₀ + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ)) •
          iteratedDerivWithin (p + 1) y (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) s
    have hy_deriv_cd : ContDiffOn ℝ p (derivWithin y (Set.Icc 0 T)) (Set.Icc 0 T) :=
      hy_cd.derivWithin hu (by exact_mod_cast le_rfl)
    have h_taylor_y (j : Fin (k + 1)) :
        y (t₀ + (j : ℝ) * h) =
          (∑ q ∈ Finset.range (p + 1),
            ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
              iteratedDerivWithin q y (Set.Icc 0 T) t₀)) + R p j := by
      have htj : t₀ ≤ t₀ + (j : ℝ) * h := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
      have huIcc_eq : Set.uIcc t₀ (t₀ + (j : ℝ) * h) = Set.Icc t₀ (t₀ + (j : ℝ) * h) :=
        Set.uIcc_of_le htj
      have hsub_j : Set.uIcc t₀ (t₀ + (j : ℝ) * h) ⊆ Set.Icc 0 T := by
        rw [huIcc_eq]
        exact (Set.Icc_subset_Icc_right (by nlinarith [mul_le_mul_of_nonneg_right hj_le hh])).trans
          hsub_Icc
      have hcd_j : ContDiffOn ℝ (p + 1 : ℕ) y (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) :=
        hy_cd.mono hsub_j
      have hrem := taylor_integral_remainder (x₀ := t₀) (x := t₀ + (j : ℝ) * h) (n := p) hcd_j
      have hpoly :
          taylorWithinEval y p (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) t₀ (t₀ + (j : ℝ) * h) =
            ∑ q ∈ Finset.range (p + 1),
              ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
                iteratedDerivWithin q y (Set.Icc 0 T) t₀) := by
        rcases eq_or_ne t₀ (t₀ + (j : ℝ) * h) with h_eq | h_ne
        · have hj0 : (j : ℝ) * h = 0 := by linarith
          rw [← h_eq, taylorWithinEval_self, hj0, Finset.sum_range_succ']
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
            iteratedDerivWithin_zero, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul,
            Finset.sum_const_zero, zero_add]
        · rw [taylor_within_apply]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq_le : q ≤ p + 1 :=
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ p)
          have hu_j : UniqueDiffOn ℝ (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) := uniqueDiffOn_uIcc h_ne
          rw [iteratedDerivWithin_eq_of_subset hsub_j hu_j hu hy_cd hq_le t₀
            Set.left_mem_uIcc, add_sub_cancel_left, div_eq_inv_mul]
      rw [hpoly] at hrem
      exact eq_add_of_sub_eq' hrem
    have h_taylor_y' (j : Fin (k + 1)) :
        derivWithin y (Set.Icc 0 T) (t₀ + (j : ℝ) * h) =
          (∑ q ∈ Finset.range p,
            ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
              iteratedDerivWithin (q + 1) y (Set.Icc 0 T) t₀)) + R m j := by
      have htj : t₀ ≤ t₀ + (j : ℝ) * h := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
      have huIcc_eq : Set.uIcc t₀ (t₀ + (j : ℝ) * h) = Set.Icc t₀ (t₀ + (j : ℝ) * h) :=
        Set.uIcc_of_le htj
      have hsub_j : Set.uIcc t₀ (t₀ + (j : ℝ) * h) ⊆ Set.Icc 0 T := by
        rw [huIcc_eq]
        exact (Set.Icc_subset_Icc_right (by nlinarith [mul_le_mul_of_nonneg_right hj_le hh])).trans
          hsub_Icc
      have hcd_j' : ContDiffOn ℝ (m + 1 : ℕ) (derivWithin y (Set.Icc 0 T))
          (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) :=
        (hy_deriv_cd.of_le (by exact_mod_cast hp_eq.symm.le)).mono hsub_j
      have hrem := taylor_integral_remainder (x₀ := t₀) (x := t₀ + (j : ℝ) * h) (n := m) hcd_j'
      rcases eq_or_ne t₀ (t₀ + (j : ℝ) * h) with h_eq | h_ne
      · have hj0 : (j : ℝ) * h = 0 := by linarith
        have hR0 : R m j = 0 := by
          dsimp [R]
          rw [← h_eq, intervalIntegral.integral_same]
        rw [← h_eq, hR0, add_zero, hj0, hp_eq, Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add,
          iteratedDerivWithin_one, zero_pow (Nat.succ_ne_zero _), zero_div, zero_smul,
          Finset.sum_const_zero]
      · have hu_j : UniqueDiffOn ℝ (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) := uniqueDiffOn_uIcc h_ne
        have hpoly :
            taylorWithinEval (derivWithin y (Set.Icc 0 T)) m
              (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) t₀ (t₀ + (j : ℝ) * h) =
            ∑ q ∈ Finset.range p,
              ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
                iteratedDerivWithin (q + 1) y (Set.Icc 0 T) t₀) := by
          rw [hp_eq, taylor_within_apply]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hq_le : q ≤ m + 1 :=
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ m)
          rw [iteratedDerivWithin_eq_of_subset hsub_j hu_j hu
              (hy_deriv_cd.of_le (by exact_mod_cast hp_eq.symm.le)) hq_le t₀ Set.left_mem_uIcc,
            ← iteratedDerivWithin_succ', add_sub_cancel_left, div_eq_inv_mul]
        have hint_congr :
            ∫ s in t₀..(t₀ + (j : ℝ) * h),
              ((t₀ + (j : ℝ) * h - s) ^ m / (m.factorial : ℝ)) •
                iteratedDerivWithin (m + 1) (derivWithin y (Set.Icc 0 T))
                  (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) s =
            R m j := by
          dsimp [R]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          have hderiv_s :
              iteratedDerivWithin (m + 1) (derivWithin y (Set.Icc 0 T))
                (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) s =
              iteratedDerivWithin (m + 1) (derivWithin y (Set.Icc 0 T)) (Set.Icc 0 T) s :=
            iteratedDerivWithin_eq_of_subset hsub_j hu_j hu
              (hy_deriv_cd.of_le (by exact_mod_cast hp_eq.symm.le)) le_rfl s hs
          have hy_s :
              iteratedDerivWithin (p + 1) y (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) s =
              iteratedDerivWithin (p + 1) y (Set.Icc 0 T) s :=
            iteratedDerivWithin_eq_of_subset hsub_j hu_j hu hy_cd le_rfl s hs
          rw [hderiv_s, hy_s, hp_eq, ← iteratedDerivWithin_succ']
        rw [hpoly, hint_congr] at hrem
        exact eq_add_of_sub_eq' hrem
    have hdefect_eq :
        M.toLinearMultistep.multistepDefect y (derivWithin y (Set.Icc 0 T)) t₀ h =
          ∑ j : Fin (k + 1),
            (M.toLinearMultistep.alpha j • R p j - (h * M.toLinearMultistep.beta j) • R m j) := by
      rw [LinearMultistep.multistepDefect_apply]
      rw [show ∑ j : Fin (k + 1),
            (M.toLinearMultistep.alpha j • y (t₀ + (j : ℝ) * h) -
              (h * M.toLinearMultistep.beta j) •
                derivWithin y (Set.Icc 0 T) (t₀ + (j : ℝ) * h)) =
          (∑ j : Fin (k + 1), M.toLinearMultistep.alpha j • ∑ q ∈ Finset.range (p + 1),
            ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
              iteratedDerivWithin q y (Set.Icc 0 T) t₀)) -
          (∑ j : Fin (k + 1), (h * M.toLinearMultistep.beta j) • ∑ q ∈ Finset.range p,
            ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
              iteratedDerivWithin (q + 1) y (Set.Icc 0 T) t₀)) +
          ∑ j : Fin (k + 1),
            (M.toLinearMultistep.alpha j • R p j -
              (h * M.toLinearMultistep.beta j) • R m j) by
        simp only [h_taylor_y, h_taylor_y', smul_add, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by abel]
      have hS1 :
          (∑ j : Fin (k + 1), M.toLinearMultistep.alpha j • ∑ q ∈ Finset.range (p + 1),
            ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
              iteratedDerivWithin q y (Set.Icc 0 T) t₀)) =
          M.toLinearMultistep.errorConstant 0 • y t₀ +
          ∑ q ∈ Finset.range p,
            (∑ j : Fin (k + 1), M.toLinearMultistep.alpha j *
              (((j : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ)) * h ^ (q + 1))) •
              iteratedDerivWithin (q + 1) y (Set.Icc 0 T) t₀ := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm, Finset.sum_range_succ', add_comm]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
          iteratedDerivWithin_zero, ← Finset.sum_smul, LinearMultistep.errorConstant_zero]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ congrArg (· • _) ?_
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [mul_pow]
        ring
      have hS2 :
          (∑ j : Fin (k + 1), (h * M.toLinearMultistep.beta j) • ∑ q ∈ Finset.range p,
            ((((j : ℝ) * h) ^ q / (q.factorial : ℝ)) •
              iteratedDerivWithin (q + 1) y (Set.Icc 0 T) t₀)) =
          ∑ q ∈ Finset.range p,
            (∑ j : Fin (k + 1), M.toLinearMultistep.beta j *
              (((j : ℝ) ^ q / (q.factorial : ℝ)) * h ^ (q + 1))) •
              iteratedDerivWithin (q + 1) y (Set.Icc 0 T) t₀ := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [← Finset.sum_smul]
        refine congrArg (· • _) (Finset.sum_congr rfl fun _ _ ↦ ?_)
        rw [mul_pow]
        ring
      rw [hS1, hS2, hconsLM 0 (Nat.zero_le _), zero_smul, zero_add, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_zero fun q hq ↦ ?_, zero_add]
      rw [← sub_smul]
      have herr :
          (∑ j : Fin (k + 1), M.toLinearMultistep.alpha j *
              (((j : ℝ) ^ (q + 1) / ((q + 1).factorial : ℝ)) * h ^ (q + 1))) -
            ∑ j : Fin (k + 1), M.toLinearMultistep.beta j *
              (((j : ℝ) ^ q / (q.factorial : ℝ)) * h ^ (q + 1)) =
          h ^ (q + 1) * M.toLinearMultistep.errorConstant (q + 1) := by
        rw [LinearMultistep.errorConstant_succ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [herr, hconsLM (q + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hq)), mul_zero, zero_smul]
    rw [hdefect_eq]
    have htj : ∀ j : Fin (k + 1), t₀ ≤ t₀ + (j : ℝ) * h :=
      fun j ↦ le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh)
    have hR_le : ∀ d : ℕ, ∀ j : Fin (k + 1),
        ‖R d j‖ ≤ B * ((j : ℝ) * h) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
      intro d j
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast Fin.is_le j
      have huIcc_eq : Set.uIcc t₀ (t₀ + (j : ℝ) * h) = Set.Icc t₀ (t₀ + (j : ℝ) * h) :=
        Set.uIcc_of_le (htj j)
      have hsub_j : Set.uIcc t₀ (t₀ + (j : ℝ) * h) ⊆ Set.Icc 0 T := by
        rw [huIcc_eq]
        exact (Set.Icc_subset_Icc_right (by nlinarith [mul_le_mul_of_nonneg_right hj_le hh])).trans
          hsub_Icc
      dsimp [R]
      rcases eq_or_ne t₀ (t₀ + (j : ℝ) * h) with h_eq | h_ne
      · have hj0 : (j : ℝ) * h = 0 := by linarith
        rw [← h_eq, intervalIntegral.integral_same, norm_zero, hj0,
          zero_pow (Nat.succ_ne_zero d), mul_zero, zero_div]
      · have hu_j : UniqueDiffOn ℝ (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) := uniqueDiffOn_uIcc h_ne
        have hint : IntervalIntegrable
            (fun s ↦ ((t₀ + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ)) * B)
            MeasureTheory.volume t₀ (t₀ + (j : ℝ) * h) :=
          Continuous.intervalIntegrable (by fun_prop) _ _
        have hdom : ∀ s ∈ Set.Ioc t₀ (t₀ + (j : ℝ) * h),
            ‖((t₀ + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ)) •
                iteratedDerivWithin (p + 1) y (Set.uIcc t₀ (t₀ + (j : ℝ) * h)) s‖ ≤
              ((t₀ + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ)) * B := by
          intro s hs
          have hs0 : 0 ≤ t₀ + (j : ℝ) * h - s := sub_nonneg.mpr hs.2
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hs_sub : s ∈ Set.uIcc t₀ (t₀ + (j : ℝ) * h) := by
            rw [huIcc_eq]
            exact Set.Ioc_subset_Icc_self hs
          have heq_s := iteratedDerivWithin_eq_of_subset hsub_j hu_j hu hy_cd le_rfl s hs_sub
          rw [heq_s]
          exact mul_le_mul_of_nonneg_left (hB_bound s (hsub_j hs_sub)) (by positivity)
        have h1 := intervalIntegral.norm_integral_le_of_norm_le (htj j)
          (Filter.Eventually.of_forall hdom) hint
        have hint_pow :
            ∫ s in t₀..(t₀ + (j : ℝ) * h), (t₀ + (j : ℝ) * h - s) ^ d / (d.factorial : ℝ) =
              ((j : ℝ) * h) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_div,
            intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ d) (t₀ + (j : ℝ) * h),
            sub_self, add_sub_cancel_left, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero,
            div_div, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          ring
        rw [intervalIntegral.integral_mul_const, hint_pow] at h1
        exact h1.trans_eq (by ring)
    calc ‖∑ j : Fin (k + 1),
            (M.toLinearMultistep.alpha j • R p j - (h * M.toLinearMultistep.beta j) • R m j)‖
        ≤ ∑ j : Fin (k + 1),
            ‖M.toLinearMultistep.alpha j • R p j - (h * M.toLinearMultistep.beta j) • R m j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin (k + 1), B * h ^ (p + 1) *
            ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) * |M.toLinearMultistep.alpha j| +
              (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.toLinearMultistep.beta j|) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc ‖M.toLinearMultistep.alpha j • R p j - (h * M.toLinearMultistep.beta j) • R m j‖
              ≤ |M.toLinearMultistep.alpha j| * ‖R p j‖ +
                  (h * |M.toLinearMultistep.beta j|) * ‖R m j‖ :=
                (norm_sub_le _ _).trans_eq <| by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg hh]
            _ ≤ |M.toLinearMultistep.alpha j| *
                    (B * ((j : ℝ) * h) ^ (p + 1) / ((p + 1).factorial : ℝ)) +
                  (h * |M.toLinearMultistep.beta j|) *
                    (B * ((j : ℝ) * h) ^ (m + 1) / ((m + 1).factorial : ℝ)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hR_le p j) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left (hR_le m j) (by positivity))
            _ = B * h ^ (p + 1) *
                  ((((j : ℕ) : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ)) *
                      |M.toLinearMultistep.alpha j| +
                    (((j : ℕ) : ℝ) ^ p / (p.factorial : ℝ)) * |M.toLinearMultistep.beta j|) := by
                rw [← hp_eq, mul_pow, mul_pow, pow_succ h p]
                ring
      _ = B * W * h ^ (p + 1) := by
          rw [← Finset.mul_sum]
          dsimp [W]
          ring

end ODESmoothnessAndTaylor

/-! ### 3. Theorem 3.1: Sufficient Condition for Order-`p` Consistency -/

section Theorem31Sufficient

/-- Along a positive conservative trajectory on `[0, T]` (`0 ≤ T`), every state `y t` lies in the
invariant box `omegaZero y₀`. -/
lemma odeTrajectory_mem_omegaZero {N : ℕ} (pds : ProdDestruction N)
    [IsFullyConservative pds] [IsPositivePDS pds] {T : ℝ} (hT : 0 ≤ T)
    {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i) :
    ∀ t ∈ Set.Icc 0 T, y t ∈ omegaZero y₀ := by
  have hpos := IsPositivePDS.pos_of_pos hT hy hy₀
  have hmass := continuous_mass_conservation_of_isPositivePDS pds hT hy hy₀
  intro t ht
  rw [mem_omegaZero_iff]
  intro i
  refine ⟨(hpos t ht i).le, ?_⟩
  rw [← hmass t ht]
  exact Finset.single_le_sum (fun j _ ↦ (hpos t ht j).le) (Finset.mem_univ i)

/-- Along a positive trajectory on `[0, T]` (`0 ≤ T`), there exists a uniform positive lower bound
`μ > 0` such that `μ ≤ y t i` for all `t ∈ [0, T]` and all `i : Fin N`. -/
lemma odeTrajectory_pos_lower_bound {N : ℕ} [NeZero N] (pds : ProdDestruction N)
    [IsPositivePDS pds] {T : ℝ} (hT : 0 ≤ T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i) :
    ∃ μ > 0, ∀ t ∈ Set.Icc 0 T, ∀ i : Fin N, μ ≤ y t i := by
  have hpos := IsPositivePDS.pos_of_pos hT hy hy₀
  have hy_cont : ContinuousOn y (Set.Icc 0 T) := by
    intro t ht
    exact ((isODETrajectory_iff.mp hy).2 t ht).continuousWithinAt
  have hmin_cont : ContinuousOn (fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y t i))
      (Set.Icc 0 T) :=
    ContinuousOn.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
      (continuous_apply i).continuousOn.comp hy_cont (Set.mapsTo_univ _ _)
  obtain ⟨t_min, ht_min, hle⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT⟩ hmin_cont
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ y t_min i)
  have hμ_pos : 0 < μ := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hpos t_min ht_min i
  refine ⟨μ, hμ_pos, fun t ht i ↦ ?_⟩
  exact le_trans (hle ht) (Finset.inf'_le (fun j ↦ y t j) (Finset.mem_univ i))

private lemma contDiffOn_rhsVec_of_entries {N p : ℕ} {pds : ProdDestruction N}
    {Ω : Set (Fin N → ℝ)}
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) Ω)
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) Ω) :
    ContDiffOn ℝ (p : ℕ) pds.rhsVec Ω := by
  rw [contDiffOn_pi]
  intro i
  simp only [ProdDestruction.rhsVec_apply]
  exact (ContDiffOn.sum fun j _ ↦ hprod i j).sub (ContDiffOn.sum fun j _ ↦ hdest i j)

/-- Sufficient order-`p` consistency condition, uniform `h`-family
version: if `σ h n` approximates `y (n * h)` to order `h^p` uniformly for `0 < h ≤ hσ₀` on `[0, T]`,
then `|M.localTruncationError pds (σ h n) y h n i| ≤ C * h^(p + 1)` uniformly for small `h`. -/
theorem localTruncationError_bound_of_pwd_family {k N p : ℕ} (M : MPLMMethod k)
    (pds : ProdDestruction N) [IsPositivePDS pds] [IsFullyConservative pds]
    {T : ℝ} (hT : 0 < T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i)
    (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (hcons : M.LMPreConsistent p)
    (σ : ℝ → ℕ → (Fin k → Fin N → ℝ) → Fin N → ℝ)
    {Cσ hσ₀ : ℝ} (hCσ : 0 ≤ Cσ) (hhσ₀ : 0 < hσ₀)
    (hσ_approx : ∀ h : ℝ, 0 < h → h ≤ hσ₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |σ h n (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤
        Cσ * h ^ p) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |M.localTruncationError pds (σ h n) y h n i| ≤ C * h ^ (p + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨0, le_rfl, 1, zero_lt_one, fun _ _ _ _ _ _ i ↦ Fin.elim0 i⟩
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hyΩ : ∀ t ∈ Set.Icc 0 T, y t ∈ omegaZero y₀ :=
    odeTrajectory_mem_omegaZero pds hT.le hy hy₀
  obtain ⟨μ, hμ_pos, hμ_le⟩ := odeTrajectory_pos_lower_bound pds hT.le hy hy₀
  have hrhs : ContDiffOn ℝ (p : ℕ) pds.rhsVec (omegaZero y₀) :=
    contDiffOn_rhsVec_of_entries hprod hdest
  obtain ⟨C_LM, hC_LM, hdelta⟩ :=
    norm_deltaLM_le M pds hT hy hyΩ hp hrhs hcons
  have hcomp_Ω : IsCompact (omegaZero y₀) := by
    have hpi : omegaZero y₀ = Set.univ.pi (fun _ : Fin N ↦ Set.Icc 0 (∑ j, y₀ j)) := by
      ext z
      rw [mem_omegaZero_iff, Set.mem_univ_pi]
      exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩
    rw [hpi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hy₀_mem : y₀ ∈ omegaZero y₀ := by
    rw [mem_omegaZero_iff]
    intro i
    exact ⟨(hy₀ i).le, Finset.single_le_sum (fun j _ ↦ (hy₀ j).le) (Finset.mem_univ i)⟩
  have hB_pd : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ omegaZero y₀, ∀ i : Fin N,
      ∑ j : Fin N, (|pds.prod z i j| + |pds.dest z i j|) ≤ B := by
    let F (z : Fin N → ℝ) : ℝ := ∑ i : Fin N, ∑ j : Fin N, (|pds.prod z i j| + |pds.dest z i j|)
    have hF_cont : ContinuousOn F (omegaZero y₀) := by
      refine continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun j _ ↦ ContinuousOn.add ?_ ?_
      · exact ((hprod i j).of_le zero_le).continuousOn.abs
      · exact ((hdest i j).of_le zero_le).continuousOn.abs
    obtain ⟨z_max, _, hz_le⟩ := hcomp_Ω.exists_isMaxOn ⟨y₀, hy₀_mem⟩ hF_cont
    refine ⟨F z_max, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity, ?_⟩
    intro z hz i
    have hsingle : ∑ j : Fin N, (|pds.prod z i j| + |pds.dest z i j|) ≤ F z :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun i' ↦ ∑ j : Fin N, (|pds.prod z i' j| + |pds.dest z i' j|))
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ by positivity) (Finset.mem_univ i)
    exact hsingle.trans (hz_le hz)
  obtain ⟨B, hB_nonneg, hB_le⟩ := hB_pd
  let βsum : ℝ := ∑ r : Fin k, |M.beta r|
  have hβsum : 0 ≤ βsum := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let h₀ : ℝ := min hσ₀ (min 1 (μ / (2 * (Cσ + 1))))
  have hh₀_pos : 0 < h₀ := by
    refine lt_min hhσ₀ (lt_min zero_lt_one (div_pos hμ_pos (by positivity)))
  let C : ℝ := C_LM + βsum * B * (2 * Cσ / μ)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, h₀, hh₀_pos, fun h hh_pos hh_le n hn hnT i ↦ ?_⟩
  have hh_hσ₀ : h ≤ hσ₀ := hh_le.trans (min_le_left _ _)
  have hh_le_one : h ≤ 1 := hh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_mu : h ≤ μ / (2 * (Cσ + 1)) :=
    hh_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let past : Fin k → Fin N → ℝ := fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)
  have hσ_lb : ∀ j : Fin N, μ / 2 ≤ σ h n past j := by
    intro j
    have hny_mem : (n : ℝ) * h ∈ Set.Icc 0 T := ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, hnT⟩
    have hy_lb : μ ≤ y ((n : ℝ) * h) j := hμ_le ((n : ℝ) * h) hny_mem j
    have hdiff := hσ_approx h hh_pos hh_hσ₀ n hn hnT j
    have hhp : h ^ p ≤ h := pow_le_of_le_one hh_pos.le hh_le_one (by omega)
    have hCσ_h : Cσ * h ^ p ≤ μ / 2 := by
      calc Cσ * h ^ p ≤ (Cσ + 1) * h := by nlinarith [hhp, hh_pos, hCσ]
        _ ≤ (Cσ + 1) * (μ / (2 * (Cσ + 1))) :=
          mul_le_mul_of_nonneg_left hh_le_mu (by positivity)
        _ = μ / 2 := by field_simp [show Cσ + 1 ≠ 0 by positivity]
    linarith [(abs_le.mp hdiff).1]
  have hσ_pos : ∀ j : Fin N, 0 < σ h n past j := fun j ↦ lt_of_lt_of_le (half_pos hμ_pos) (hσ_lb j)
  have hratio : ∀ j : Fin N, |1 - y ((n : ℝ) * h) j / σ h n past j| ≤ (2 * Cσ / μ) * h ^ p := by
    intro j
    have hσne : σ h n past j ≠ 0 := (hσ_pos j).ne'
    have h1 : 1 - y ((n : ℝ) * h) j / σ h n past j =
        (σ h n past j - y ((n : ℝ) * h) j) / σ h n past j := by
      field_simp [hσne]
    rw [h1, abs_div, abs_of_pos (hσ_pos j)]
    have hnum := hσ_approx h hh_pos hh_hσ₀ n hn hnT j
    calc |σ h n past j - y ((n : ℝ) * h) j| / σ h n past j
        ≤ (Cσ * h ^ p) / (μ / 2) := div_le_div₀ (by positivity) hnum (half_pos hμ_pos) (hσ_lb j)
      _ = (2 * Cσ / μ) * h ^ p := by ring
  have hsub := localTruncationError_sub_deltaLM_eq M pds (σ h n) y h n i
  have hdiff_bound :
      |M.localTruncationError pds (σ h n) y h n i - M.deltaLM pds y h n i| ≤
        (βsum * B * (2 * Cσ / μ)) * h ^ (p + 1) := by
    rw [hsub, abs_mul, abs_of_pos hh_pos]
    have hsum_le :
        |∑ r : Fin k, M.beta r * ∑ j : Fin N,
          (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
            pds.dest (past r) i j * (1 - y ((n : ℝ) * h) i / σ h n past i))| ≤
          βsum * (B * ((2 * Cσ / μ) * h ^ p)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin k, |M.beta r * ∑ j : Fin N,
            (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
              pds.dest (past r) i j * (1 - y ((n : ℝ) * h) i / σ h n past i))|
          ≤ ∑ r : Fin k, |M.beta r| * (B * ((2 * Cσ / μ) * h ^ p)) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hpast_mem : (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) ∈ Set.Icc 0 T := by
              refine ⟨mul_nonneg (Nat.cast_nonneg _) hh_pos.le, ?_⟩
              have hle : n - 1 - (r : ℕ) ≤ n := by omega
              calc (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h) ≤ (n : ℝ) * h :=
                    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hh_pos.le
                _ ≤ T := hnT
            have hyr_mem : past r ∈ omegaZero y₀ := hyΩ _ hpast_mem
            have hinner :
                |∑ j : Fin N, (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
                    pds.dest (past r) i j * (1 - y ((n : ℝ) * h) i / σ h n past i))| ≤
                  (∑ j : Fin N, (|pds.prod (past r) i j| + |pds.dest (past r) i j|)) *
                    ((2 * Cσ / μ) * h ^ p) := by
              rw [Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              calc |pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
                      pds.dest (past r) i j * (1 - y ((n : ℝ) * h) i / σ h n past i)|
                  ≤ |pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j)| +
                      |pds.dest (past r) i j * (1 - y ((n : ℝ) * h) i / σ h n past i)| :=
                    abs_sub _ _
                _ = |pds.prod (past r) i j| * |1 - y ((n : ℝ) * h) j / σ h n past j| +
                      |pds.dest (past r) i j| * |1 - y ((n : ℝ) * h) i / σ h n past i| := by
                    rw [abs_mul, abs_mul]
                _ ≤ |pds.prod (past r) i j| * ((2 * Cσ / μ) * h ^ p) +
                      |pds.dest (past r) i j| * ((2 * Cσ / μ) * h ^ p) := by
                    gcongr <;> [exact hratio j; exact hratio i]
                _ = (|pds.prod (past r) i j| + |pds.dest (past r) i j|) *
                      ((2 * Cσ / μ) * h ^ p) := by ring
            exact hinner.trans (mul_le_mul_of_nonneg_right (hB_le (past r) hyr_mem i)
              (by positivity))
        _ = βsum * (B * ((2 * Cσ / μ) * h ^ p)) := by rw [← Finset.sum_mul]
    calc h * |∑ r : Fin k, M.beta r * ∑ j : Fin N,
            (pds.prod (past r) i j * (1 - y ((n : ℝ) * h) j / σ h n past j) -
              pds.dest (past r) i j * (1 - y ((n : ℝ) * h) i / σ h n past i))|
        ≤ h * (βsum * (B * ((2 * Cσ / μ) * h ^ p))) :=
          mul_le_mul_of_nonneg_left hsum_le hh_pos.le
      _ = (βsum * B * (2 * Cσ / μ)) * h ^ (p + 1) := by
          rw [pow_succ']
          ring
  calc |M.localTruncationError pds (σ h n) y h n i|
      = |(M.localTruncationError pds (σ h n) y h n i - M.deltaLM pds y h n i) +
          M.deltaLM pds y h n i| := by ring_nf
    _ ≤ |M.localTruncationError pds (σ h n) y h n i - M.deltaLM pds y h n i| +
          |M.deltaLM pds y h n i| := abs_add_le _ _
    _ ≤ (βsum * B * (2 * Cσ / μ)) * h ^ (p + 1) + C_LM * h ^ (p + 1) :=
        add_le_add hdiff_bound (hdelta h hh_pos.le n hn hnT i)
    _ = C * h ^ (p + 1) := by ring

/-- Single-$h$-independent PWD specialization of the sufficient order-`p` consistency condition:
when `σ : (Fin k → Fin N → ℝ) → Fin N → ℝ` satisfies the $O(h^p)$
approximation condition `hσ_approx`, `M.localTruncationError pds σ y h n i` is $O(h^{p+1})$. -/
theorem localTruncationError_bound_of_sigma {k N p : ℕ} (M : MPLMMethod k)
    (pds : ProdDestruction N) [IsPositivePDS pds] [IsFullyConservative pds]
    {T : ℝ} (hT : 0 < T) {y : ℝ → Fin N → ℝ} {y₀ : Fin N → ℝ}
    (hy : pds.IsODETrajectory y y₀ (Set.Icc 0 T)) (hy₀ : ∀ i, 0 < y₀ i)
    (hp : 1 ≤ p)
    (hprod : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.prod z i j) (omegaZero y₀))
    (hdest : ∀ i j : Fin N, ContDiffOn ℝ (p : ℕ) (fun z ↦ pds.dest z i j) (omegaZero y₀))
    (hcons : M.LMPreConsistent p)
    (σ : (Fin k → Fin N → ℝ) → Fin N → ℝ)
    {Cσ hσ₀ : ℝ} (hCσ : 0 ≤ Cσ) (hhσ₀ : 0 < hσ₀)
    (hσ_approx : ∀ h : ℝ, 0 < h → h ≤ hσ₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |σ (fun r ↦ y (((n - 1 - (r : ℕ) : ℕ) : ℝ) * h)) i - y ((n : ℝ) * h) i| ≤ Cσ * h ^ p) :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, k ≤ n → (n : ℝ) * h ≤ T → ∀ i : Fin N,
      |M.localTruncationError pds σ y h n i| ≤ C * h ^ (p + 1) :=
  localTruncationError_bound_of_pwd_family M pds hT hy hy₀ hp hprod hdest hcons
    (fun _ _ ↦ σ) hCσ hhσ₀ hσ_approx

end Theorem31Sufficient

end Papers.arxiv_2407_12540
