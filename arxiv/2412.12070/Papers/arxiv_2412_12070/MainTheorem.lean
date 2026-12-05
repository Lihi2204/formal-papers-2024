module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.MomentTransference
public import Papers.arxiv_2412_12070.BumpSetup
public import Papers.arxiv_2412_12070.AppendixBridge
public import Papers.arxiv_2412_12070.ExpectationTransference
public import Papers.arxiv_2412_12070.VarianceTransference
public import Papers.arxiv_2412_12070.VarianceTransferenceConclusion
public import Papers.arxiv_2412_12070.OverlapLemmas
public import Papers.arxiv_2412_12070.LebesgueSecondMoment
public import Papers.arxiv_2412_12070.ConvergentTheory
public import Papers.arxiv_2412_12070.HausdorffBound
public import Papers.arxiv_2412_12070.InhomJarnikBesicovitch
public import Papers.arxiv_2412_12070.DivergentTheory

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Main Theorem, Divergent Gallagher Theory, and Joint Non-Vacuity (§1.2, §1.4–1.5, §5.2)

This module completes the main results of Chow–Yu, *Simultaneous and multiplicative Diophantine
approximation on missing-digit fractals* (`arXiv:2412.12070`), proved completely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 1.13 (`\label{thm: divergence}`, Gallagher part and combined)**:
   `isInhomDivergentGallagher_of_mainAssumption` and `isInhomDivergent_of_mainAssumption`.
2. **Theorem 1.8 (`\label{thm: main}` — Main Theorem, repaired with $[0, 1]^k$ support)**:
   `isKhinchinMeasure_of_mainAssumption`, `isGallagherMeasure_of_mainAndSplit`, and `main_theorem`.
3. **Theorem 1.15 (`\label{HausdorffConvThm}` in literal Jarník–Besicovitch form)**:
   `hausdorffConvThm_exists_eps`, combining `HausdorffBound` with Levesley's inhomogeneous
   Jarník–Besicovitch theorem (`InhomJarnikBesicovitch.dimH_inhomSimulApproxSet_rpow`).
4. **Joint non-vacuity witnesses on proper missing-digit measures**:
   `exists_properMissingDigit_isKhinchinMeasure` and
   `exists_properSplitMissingDigit_isKhinchin_and_isGallagher`.

## Main declarations

- `Papers.arxiv_2412_12070.isInhomDivergentGallagher_of_mainAssumption`,
  `Papers.arxiv_2412_12070.isInhomDivergent_of_mainAssumption`.
- `Papers.arxiv_2412_12070.isKhinchinMeasure_of_mainAssumption`,
  `Papers.arxiv_2412_12070.isGallagherMeasure_of_mainAndSplit`,
  `Papers.arxiv_2412_12070.main_theorem`.
- `Papers.arxiv_2412_12070.hausdorffConvThm_exists_eps`.
- `Papers.arxiv_2412_12070.exists_properMissingDigit_isKhinchinMeasure`,
  `Papers.arxiv_2412_12070.exists_properSplitMissingDigit_isKhinchin_and_isGallagher`.

## Source correspondence

Corresponds to `GallagherOnFractals.tex` (`arXiv:2412.12070`), lines 588–606 (Theorem 1.8
`\label{thm: main}`), lines 689–696 (Theorem 1.13 `\label{thm: divergence}`), lines 717–730
(Theorem 1.15 `\label{HausdorffConvThm}`), and lines 1756–1790 (§5.2).

## Formalization Notes

- `GallagherOnFractals.tex` Theorem 1.8 (`\label{thm: main}`, `arXiv:2412.12070`, lines 588–606)
  omits the hypothesis that $\mu$ is supported on $[0, 1]^k$, although $W_k(\psi)$ and
  $W_k^\times(\psi)$ are subsets of $[0, 1)^k$ and the proof relies on Theorems 1.12–1.13 for
  measures supported on $[0, 1]^k$. Here `isKhinchinMeasure_of_mainAssumption`,
  `isGallagherMeasure_of_mainAndSplit`, and `main_theorem` include the sharp $[0, 1]^k$ support
  hypothesis (with support counterexamples in `HausdorffBound.lean`).
-/

public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Helper lemmas for multiplicative dyadic box families -/

private lemma pairwiseDisjoint_approxAnnulus_dyadicBoxSide {k : ℕ} (hk : 2 ≤ k)
    (y : Fin k → ℝ) (n : ℕ) (V : ℝ) (S : Set (Fin (k - 1) → ℤ)) :
    S.PairwiseDisjoint (fun i ↦ approxAnnulus y n (dyadicBoxSide k V i)) := by
  intro i₁ _ i₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hne
  let j : Fin k := ⟨l.1, by omega⟩
  have h1 := hx₁.2 j; have h2 := hx₂.2 j
  have hd1 : dyadicBoxSide k V i₁ j = (2 : ℝ) ^ (-i₁ l) := dyadicBoxSide_of_lt V i₁ l.isLt
  have hd2 : dyadicBoxSide k V i₂ j = (2 : ℝ) ^ (-i₂ l) := dyadicBoxSide_of_lt V i₂ l.isLt
  rw [hd1] at h1; rw [hd2] at h2
  rcases lt_or_gt_of_ne hl with hlt | hgt
  · have hle : (2 : ℝ) ^ (-i₂ l) ≤ (2 : ℝ) ^ (-i₁ l) / 2 :=
      (zpow_le_zpow_right₀ one_le_two (by omega : -i₂ l ≤ -i₁ l - 1)).trans_eq
        (by rw [zpow_sub₀ two_ne_zero, zpow_one])
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n); linarith [h1.1, h2.2]
  · have hle : (2 : ℝ) ^ (-i₁ l) ≤ (2 : ℝ) ^ (-i₂ l) / 2 :=
      (zpow_le_zpow_right₀ one_le_two (by omega : -i₁ l ≤ -i₂ l - 1)).trans_eq
        (by rw [zpow_sub₀ two_ne_zero, zpow_one])
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n); linarith [h2.1, h1.2]

private lemma dyadicBoxSide_two_sided_of_mem_Icc {k : ℕ} (hk : 2 ≤ k) {fd V : ℝ}
    (hfd_pos : 0 < fd) (hV : V = fd ^ k) {L : ℤ} {s : ℕ}
    (hL1 : (1 / 2 : ℝ) * fd ≤ (2 : ℝ) ^ (-L)) (hL2 : (2 : ℝ) ^ (-L) ≤ fd)
    {i : Fin (k - 1) → ℤ} (hi : ∀ l : Fin (k - 1), L ≤ i l ∧ i l ≤ L + (s : ℤ)) (j : Fin k) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) * fd ≤ dyadicBoxSide k V i j ∧
      dyadicBoxSide k V i j ≤
        (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s : ℝ)) * fd := by
  have hcoord_lo : ∀ l : Fin (k - 1), (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) * fd ≤ (2 : ℝ) ^ (-i l) :=
    fun l ↦ by
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) * fd
          = (2 : ℝ) ^ (-(s : ℤ)) * ((1 / 2 : ℝ) * fd) := by
            rw [← Real.rpow_intCast (2 : ℝ), Int.cast_neg, Int.cast_natCast]; ring
        _ ≤ (2 : ℝ) ^ (-(s : ℤ)) * (2 : ℝ) ^ (-L) := by gcongr
        _ = (2 : ℝ) ^ (-(L + (s : ℤ))) := by rw [← zpow_add₀ two_ne_zero]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-i l) := zpow_le_zpow_right₀ one_le_two (by have := (hi l).2; omega)
  by_cases hj : j.1 < k - 1
  · rw [dyadicBoxSide_of_lt V i hj]
    let l : Fin (k - 1) := ⟨j.1, hj⟩
    refine ⟨hcoord_lo l, ?_⟩
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s : ℝ)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
        (Real.one_le_rpow one_le_two (by positivity))
    calc (2 : ℝ) ^ (-i l) ≤ (2 : ℝ) ^ (-L) :=
          zpow_le_zpow_right₀ one_le_two (by have := (hi l).1; omega)
      _ ≤ fd := hL2
      _ ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s : ℝ)) * fd := by nlinarith
  · rw [dyadicBoxSide_of_not_lt V i hj, hV]
    have hprod_lo : fd⁻¹ ^ (k - 1) ≤ ∏ l : Fin (k - 1), (2 : ℝ) ^ (i l) := by
      calc fd⁻¹ ^ (k - 1) = ∏ _l : Fin (k - 1), fd⁻¹ := by simp
        _ ≤ ∏ l : Fin (k - 1), (2 : ℝ) ^ (i l) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun l _ ↦ ?_
            have h1 : (2 : ℝ) ^ (-i l) ≤ fd :=
              (zpow_le_zpow_right₀ one_le_two (by have := (hi l).1; omega)).trans hL2
            rw [zpow_neg] at h1
            exact (inv_anti₀ (inv_pos.mpr (zpow_pos two_pos _)) h1).trans_eq (inv_inv _)
    have hprod_hi : (∏ l : Fin (k - 1), (2 : ℝ) ^ (i l)) ≤
        (2 * (2 : ℝ) ^ (s : ℝ) * fd⁻¹) ^ (k - 1) := by
      calc (∏ l : Fin (k - 1), (2 : ℝ) ^ (i l))
          ≤ ∏ _l : Fin (k - 1), (2 * (2 : ℝ) ^ (s : ℝ) * fd⁻¹) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ (zpow_pos two_pos _).le) fun l _ ↦ ?_
            have h1 := hcoord_lo l
            rw [zpow_neg] at h1
            have h2 := inv_anti₀ (by positivity) h1
            rw [inv_inv] at h2
            refine h2.trans_eq ?_
            rw [mul_inv, mul_inv, Real.rpow_neg two_pos.le, inv_inv, one_div, inv_inv]
        _ = (2 * (2 : ℝ) ^ (s : ℝ) * fd⁻¹) ^ (k - 1) := by simp
    have hfd_cancel : fd ^ k * fd⁻¹ ^ (k - 1) = fd := by
      have hk_pow : fd ^ k = fd ^ (k - 1) * fd := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hk_pow, inv_pow]; field_simp [hfd_pos.ne']
    constructor
    · have hle1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 := by
        have : (2 : ℝ) ^ (-(s : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg s))
        linarith
      calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s : ℝ)) * fd ≤ 1 * fd := by gcongr
        _ = fd ^ k * fd⁻¹ ^ (k - 1) := by rw [one_mul, hfd_cancel]
        _ ≤ fd ^ k * ∏ l : Fin (k - 1), (2 : ℝ) ^ (i l) := by gcongr
    · calc fd ^ k * ∏ l : Fin (k - 1), (2 : ℝ) ^ (i l)
          ≤ fd ^ k * (2 * (2 : ℝ) ^ (s : ℝ) * fd⁻¹) ^ (k - 1) := by gcongr
        _ = (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (s : ℝ)) ^ (k - 1) * (fd ^ k * fd⁻¹ ^ (k - 1)) := by
            rw [mul_pow, mul_pow]; ring
        _ = (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s : ℝ)) * fd := by
            rw [hfd_cancel, ← Real.rpow_natCast ((2 : ℝ) ^ (s : ℝ)) (k - 1),
              ← Real.rpow_mul two_pos.le, mul_comm (s : ℝ)]

private lemma not_summable_gallagher_M {k m₀ : ℕ} (hk2 : 2 ≤ k) {p : ℕ → ℝ}
    (hp_nn : ∀ r : ℕ, 0 ≤ p r)
    (hdiv : ¬Summable fun r : ℕ ↦ (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * p r) :
    ¬Summable fun r : ℕ ↦
      if r ∈ {r : ℕ | m₀ ≤ r ∧ (2 : ℝ) ^ (-(r : ℤ)) * ((r : ℝ) + 1) ^ (-(k + 1 : ℤ)) ≤ p r} then
        (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * p r
      else 0 := by
  classical
  let ψL : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ (-(r : ℤ)) * ((r : ℝ) + 1) ^ (-(k + 1 : ℤ))
  let M : Set ℕ := {r | m₀ ≤ r ∧ ψL r ≤ p r}
  intro hsum_M; apply hdiv
  have hsum_compl : Summable fun r : ℕ ↦
      if r ∈ M then 0 else (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * p r := by
    have htail : Summable fun r : ℕ ↦
        if r + m₀ ∈ M then 0
        else (2 : ℝ) ^ (r + m₀) * ((r + m₀ : ℕ) : ℝ) ^ (k - 1) * p (r + m₀) := by
      refine Summable.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
        ((summable_nat_add_iff (m₀ + 1)).mpr (Real.summable_nat_pow_inv.mpr one_lt_two))
      · split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (hp_nn (r + m₀))
      · split_ifs with hmem
        · positivity
        · have hlt : p (r + m₀) < ψL (r + m₀) := by
            by_contra hge; push Not at hge; exact hmem ⟨by omega, hge⟩
          have hpow_sub : ((r + m₀ : ℝ) + 1) ^ (k - 1) *
              ((r + m₀ : ℝ) + 1) ^ (-(k + 1 : ℤ)) = (((r + (m₀ + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
            have hpos : (0 : ℝ) < (r + m₀ : ℝ) + 1 := by positivity
            have hexp : ((k - 1 : ℕ) : ℤ) + -(k + 1 : ℤ) = -2 := by omega
            rw [← zpow_natCast ((r + m₀ : ℝ) + 1) (k - 1), ← zpow_add₀ hpos.ne', hexp, zpow_neg,
              zpow_ofNat]
            have hcast : ((r + m₀ : ℝ) + 1) = ((r + (m₀ + 1) : ℕ) : ℝ) := by push_cast; ring
            rw [hcast]
          calc (2 : ℝ) ^ (r + m₀) * ((r + m₀ : ℕ) : ℝ) ^ (k - 1) * p (r + m₀)
              ≤ (2 : ℝ) ^ (r + m₀) * ((r + m₀ : ℝ) + 1) ^ (k - 1) * ψL (r + m₀) := by
                have h1 : ((r + m₀ : ℕ) : ℝ) ≤ (r + m₀ : ℝ) + 1 := by push_cast; linarith
                exact (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 (k - 1))
                    (by positivity)) (hp_nn _)).trans
                  (mul_le_mul_of_nonneg_left hlt.le (by positivity))
            _ = ((2 : ℝ) ^ (r + m₀) * (2 : ℝ) ^ (-((r + m₀ : ℕ) : ℤ))) *
                  (((r + m₀ : ℝ) + 1) ^ (k - 1) * ((r + m₀ : ℝ) + 1) ^ (-(k + 1 : ℤ))) := by
                dsimp only [ψL]; push_cast; ring
            _ = (((r + (m₀ + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
                rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity), one_mul, hpow_sub]
    exact (summable_nat_add_iff m₀).mp htail
  change Summable fun r : ℕ ↦ if r ∈ M then (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * p r else 0 at hsum_M
  exact (hsum_M.add hsum_compl).congr fun r ↦ by by_cases h : r ∈ M <;> simp [h]

private lemma gallagher_fd_lb_half {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ_pos : 0 < τ)
    {p : ℕ → ℝ} (r : ℕ) :
    let ψL : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ (-(r : ℤ)) * ((r : ℝ) + 1) ^ (-(k + 1 : ℤ))
    let fd : ℕ → ℝ := fun r ↦ (max (p r) (ψL r)) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r
    let Cpoly2 : ℝ := (2 : ℝ) ^ (τ / (2 * (k : ℝ))) *
      ((((2 : ℕ) + 1 : ℝ) / ((τ / (2 * (k : ℝ))) * Real.log 2)) ^ 3)
    Cpoly2⁻¹ * (2 : ℝ) ^ (-(1 + (1 + τ / 2) / (k : ℝ)) * (r : ℝ)) ≤ fd r := by
  intro ψL fd Cpoly2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hψL_pos : 0 < ψL r := mul_pos (zpow_pos two_pos _) (zpow_pos (by positivity) _)
  have hCpoly2_pos : 0 < Cpoly2 := by
    have := Real.log_pos one_lt_two; dsimp only [Cpoly2]; positivity
  have hinv_le : Cpoly2⁻¹ * (2 : ℝ) ^ (-(τ / (2 * (k : ℝ))) * (r : ℝ)) ≤ ((r + 1 : ℝ) ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    rw [mul_inv, inv_inv, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    simpa [Cpoly2] using poly_mul_two_rpow_neg_le 2 (by positivity : 0 < τ / (2 * (k : ℝ))) r
  have hpow_ge : ((r + 1 : ℝ) ^ 2)⁻¹ ≤
      (((r : ℝ) + 1) ^ (-(k + 1 : ℤ))) ^ ((1 : ℝ) / (k : ℝ)) := by
    rw [← Real.rpow_natCast (r + 1 : ℝ) 2, ← Real.rpow_neg (by positivity),
      ← Real.rpow_intCast ((r : ℝ) + 1) (-(k + 1 : ℤ)), ← Real.rpow_mul (by positivity)]
    push_cast
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) ?_
    have h1 : ((k : ℝ) + 1) / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
    have h2 : -((k : ℝ) + 1) * (1 / (k : ℝ)) = -(((k : ℝ) + 1) / (k : ℝ)) := by ring
    linarith
  have hψL_rpow : (ψL r) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r =
      (((r : ℝ) + 1) ^ (-(k + 1 : ℤ))) ^ ((1 : ℝ) / (k : ℝ)) *
        (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by
    dsimp only [ψL]
    rw [Real.mul_rpow (zpow_pos two_pos _).le (zpow_pos (by positivity) _).le,
      div_eq_mul_inv, ← Real.rpow_intCast (2 : ℝ) (-(r : ℤ)),
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_neg two_pos.le,
      mul_comm ((2 : ℝ) ^ _), mul_assoc, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  have hexp_comb : (2 : ℝ) ^ (-(τ / (2 * (k : ℝ))) * (r : ℝ)) *
      (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) =
      (2 : ℝ) ^ (-(1 + (1 + τ / 2) / (k : ℝ)) * (r : ℝ)) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  calc Cpoly2⁻¹ * (2 : ℝ) ^ (-(1 + (1 + τ / 2) / (k : ℝ)) * (r : ℝ))
      = (Cpoly2⁻¹ * (2 : ℝ) ^ (-(τ / (2 * (k : ℝ))) * (r : ℝ))) *
          (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by rw [← hexp_comb]; ring
    _ ≤ (((r : ℝ) + 1) ^ (-(k + 1 : ℤ))) ^ ((1 : ℝ) / (k : ℝ)) *
          (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by gcongr; exact hinv_le.trans hpow_ge
    _ = (ψL r) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r := hψL_rpow.symm
    _ ≤ fd r := by
        dsimp only [fd]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hψL_pos.le (le_max_right _ _) (by positivity)) (by positivity)

private lemma not_summable_volume_of_card_ge {k : ℕ} {M : Set ℕ} [DecidablePred (· ∈ M)]
    {I : ℕ → Finset (Fin (k - 1) → ℤ)} {p : ℕ → ℝ} {c_I : ℝ} (hc_I : 0 < c_I)
    (hp_nn : ∀ r, 1 ≤ r → 0 ≤ p r)
    (hI_card_ge : ∀ r ∈ M, c_I * (r : ℝ) ^ (k - 1) ≤ ((I r).card : ℝ))
    (hdiv_M : ¬Summable fun r : ℕ ↦
      if r ∈ M then (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * p r else 0) :
    ¬Summable fun m : ℕ ↦
      ((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k * (m + 1)) *
        (p (m + 1) / (2 : ℝ) ^ (k * (m + 1))) := by
  intro hsum; apply hdiv_M
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    (hsum.mul_left c_I⁻¹))
  · split_ifs with hm
    · exact mul_nonneg (by positivity) (hp_nn (m + 1) (Nat.succ_pos m))
    · exact le_rfl
  · split_ifs with hm
    · have hge := hI_card_ge (m + 1) hm
      have hpr_nn : 0 ≤ p (m + 1) := hp_nn (m + 1) (Nat.succ_pos m)
      have h2ne : (2 : ℝ) ^ (k * (m + 1)) ≠ 0 := by positivity
      have hmul : c_I * ((2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (k - 1) * p (m + 1)) ≤
          ((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k * (m + 1)) *
            (p (m + 1) / (2 : ℝ) ^ (k * (m + 1))) := by
        have hstep1 : c_I * ((2 : ℝ) ^ (m + 1) * ((m + 1 : ℕ) : ℝ) ^ (k - 1) * p (m + 1)) =
            (c_I * ((m + 1 : ℕ) : ℝ) ^ (k - 1)) * ((2 : ℝ) ^ (m + 1) * p (m + 1)) := by ring
        have hstep2 : (c_I * ((m + 1 : ℕ) : ℝ) ^ (k - 1)) * ((2 : ℝ) ^ (m + 1) * p (m + 1)) ≤
            ((I (m + 1)).card : ℝ) * ((2 : ℝ) ^ (m + 1) * p (m + 1)) :=
          mul_le_mul_of_nonneg_right hge (mul_nonneg (by positivity) hpr_nn)
        have hstep3 : ((I (m + 1)).card : ℝ) * ((2 : ℝ) ^ (m + 1) * p (m + 1)) =
            ((I (m + 1)).card : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (k * (m + 1)) *
              (p (m + 1) / (2 : ℝ) ^ (k * (m + 1))) := by
          field_simp [h2ne]
        linarith
      exact (le_inv_mul_iff₀ hc_I).mpr hmul
    · exact mul_nonneg (inv_nonneg.mpr hc_I.le)
        (mul_nonneg (by positivity) (div_nonneg (hp_nn (m + 1) (Nat.succ_pos m)) (by positivity)))

/-! ### Theorem 1.13: Part 2 — Inhomogeneous divergent Gallagher -/

/-- **Theorem 1.13 (`\label{thm: divergence}`, Gallagher part)**: every Borel probability measure
$\mu$ supported on $[0, 1]^k$ ($k \ge 1$) satisfying
$\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$ is inhomogeneous divergent Gallagher (no split
assumption is required). -/
theorem isInhomDivergentGallagher_of_mainAssumption {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    IsInhomDivergentGallagher μ := by
  classical
  have hk2 : 2 ≤ k := two_le_of_mainAssumption hk μ hμ_supp hmain
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hhalf_one : μ (unitHalfOpenCube k) = 1 :=
    measure_unitHalfOpenCube_eq_one_of_fourierL1Dim_gt μ hμ_supp
      (dim_gt_sub_one_of_mainAssumption μ hmain)
  let Δ : ℝ := (1 + 1 / (k : ℝ)) * fourierL1Dim μ - (k : ℝ)
  have hΔ_pos : 0 < Δ := main_etp_gap_pos hk μ hmain
  obtain ⟨τ₀, hτ₀_pos, hVTP_all⟩ := variance_transference_principle_exists_tau hk μ hμ_supp hmain
  let τ : ℝ := min (min (τ₀ / 2) (1 / (4 * (k : ℝ)))) (Δ / (4 * (2 * (k : ℝ) + 1)))
  have hτ_pos : 0 < τ := lt_min (lt_min (half_pos hτ₀_pos) (by positivity)) (by positivity)
  have hτ_lt_τ₀ : τ < τ₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hτ₀_pos)
  have hτ_le_4k : τ ≤ 1 / (4 * (k : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
  have hτ_lt_2k : τ < 1 / (2 * (k : ℝ)) :=
    hτ_le_4k.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  have hτ_ETP : (2 * (k : ℝ) + 1) * τ ≤ Δ / 4 := by
    have hτ_le : τ ≤ Δ / (4 * (2 * (k : ℝ) + 1)) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (2 * (k : ℝ) + 1))).mp hτ_le
    linarith
  let m₀ : ℕ := max 2 (2 * k ^ 2)
  have hm₀_ge2 : 2 ≤ m₀ := le_max_left _ _
  have hm₀_ge2k2 : 2 * k ^ 2 ≤ m₀ := le_max_right _ _
  rw [isInhomDivergentGallagher_def]
  intro ψ hψ hdiv y
  obtain ⟨ψ₁, hψ₁, hψ₁_le, hψ₁_ub, hdiv₁⟩ := exists_antitone_le_gallagher hψ hdiv
  have hdiv₁_dyad : ¬Summable fun r : ℕ ↦ (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * ψ₁ (2 ^ r) :=
    not_summable_dyadic_gallagher hk2 hψ₁ hdiv₁
  let ψL : ℕ → ℝ := fun r ↦ (2 : ℝ) ^ (-(r : ℤ)) * ((r : ℝ) + 1) ^ (-(k + 1 : ℤ))
  have hψL_pos : ∀ r : ℕ, 0 < ψL r := fun r ↦
    mul_pos (zpow_pos two_pos _) (zpow_pos (by positivity) _)
  let p : ℕ → ℝ := fun r ↦ ψ₁ (2 ^ r)
  have hp_anti : AntitoneOn p (Set.Ici 1) := fun r _ s _ hrs ↦
    hψ₁.antitoneOn Nat.one_le_two_pow Nat.one_le_two_pow (Nat.pow_le_pow_right (by omega) hrs)
  have hp_bounds : ∀ r, 1 ≤ r → 0 ≤ p r ∧ p r ≤ (2 : ℝ) ^ (-(r : ℤ)) := fun r _ ↦ by
    refine ⟨hψ₁.nonneg Nat.one_le_two_pow, ?_⟩
    rw [zpow_neg, zpow_natCast]
    calc ψ₁ (2 ^ r) ≤ (1 / 2 : ℝ) * (((2 ^ r : ℕ) : ℝ))⁻¹ := hψ₁_ub (2 ^ r) Nat.one_le_two_pow
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹ := by push_cast; rfl
      _ ≤ 1 * ((2 : ℝ) ^ r)⁻¹ := by gcongr; norm_num
      _ = ((2 : ℝ) ^ r)⁻¹ := one_mul _
  let M : Set ℕ := {r | m₀ ≤ r ∧ ψL r ≤ p r}
  have hM_props : ∀ r ∈ M, 1 ≤ r ∧ 0 < p r := fun r hr ↦
    ⟨by have := hr.1; omega, (hψL_pos r).trans_le hr.2⟩
  have hdiv_M : ¬Summable fun r : ℕ ↦
      if r ∈ M then (2 : ℝ) ^ r * (r : ℝ) ^ (k - 1) * p r else 0 :=
    not_summable_gallagher_M hk2 (fun r ↦ hψ₁.nonneg Nat.one_le_two_pow) hdiv₁_dyad
  let fd : ℕ → ℝ := fun r ↦ (max (p r) (ψL r)) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r
  have hfd_pos : ∀ r : ℕ, 0 < fd r := fun r ↦
    div_pos (Real.rpow_pos_of_pos ((hψL_pos r).trans_le (le_max_right _ _)) _) (by positivity)
  have hfd_pow_k : ∀ r ∈ M, (fd r) ^ k = p r / (2 : ℝ) ^ (k * r) := fun r hr ↦ by
    dsimp only [fd]; rw [max_eq_left hr.2, div_pow, ← Real.rpow_natCast (_ ^ _) k,
      ← Real.rpow_mul (hM_props r hr).2.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      ← pow_mul, mul_comm r k]
  have hfd_ub : ∀ r : ℕ, 1 ≤ r → fd r ≤ (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := fun r hr ↦ by
    have hψL_le : ψL r ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
      dsimp only [ψL]
      have h1 : ((r : ℝ) + 1) ^ (-(k + 1 : ℤ)) ≤ 1 := by
        rw [zpow_neg]
        exact inv_le_one_of_one_le₀ (one_le_zpow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r])
          (by omega))
      exact (mul_le_mul_of_nonneg_left h1 (zpow_pos two_pos _).le).trans_eq (mul_one _)
    have hmax_le : max (p r) (ψL r) ≤ (2 : ℝ) ^ (-(r : ℤ)) := max_le (hp_bounds r hr).2 hψL_le
    dsimp only [fd]
    calc (max (p r) (ψL r)) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r
        ≤ ((2 : ℝ) ^ (-(r : ℤ))) ^ ((1 : ℝ) / (k : ℝ)) / (2 : ℝ) ^ r :=
          div_le_div_of_nonneg_right
            (Real.rpow_le_rpow ((hψL_pos r).le.trans (le_max_right _ _)) hmax_le (by positivity))
            (by positivity)
      _ = (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_intCast (2 : ℝ) (-(r : ℤ)),
            ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 : ℝ) r,
            ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
          push_cast; congr 1; ring
  let Cpoly2 : ℝ := (2 : ℝ) ^ (τ / (2 * (k : ℝ))) *
    ((((2 : ℕ) + 1 : ℝ) / ((τ / (2 * (k : ℝ))) * Real.log 2)) ^ 3)
  have hCpoly2_pos : 0 < Cpoly2 := by have := Real.log_pos one_lt_two; positivity
  let c_d : ℝ := Cpoly2⁻¹
  have hc_d_pos : 0 < c_d := inv_pos.mpr hCpoly2_pos
  have hfd_lb_half : ∀ r : ℕ, 1 ≤ r →
      c_d * (2 : ℝ) ^ (-(1 + (1 + τ / 2) / (k : ℝ)) * (r : ℝ)) ≤ fd r := fun r _ ↦
    gallagher_fd_lb_half hk hτ_pos (p := p) r
  have hfd_lb : ∀ r : ℕ, 1 ≤ r →
      c_d * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤ fd r := fun r hr ↦ by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      hc_d_pos.le) (hfd_lb_half r hr)
    have : (1 + τ / 2) / (k : ℝ) ≤ (1 + τ) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hk_pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  let L : ℕ → ℤ := fun r ↦ ⌈-Real.logb 2 (fd r)⌉
  let s : ℕ → ℕ := fun r ↦ ⌊(τ / (2 * (k : ℝ))) * (r : ℝ)⌋₊
  let I : ℕ → Finset (Fin (k - 1) → ℤ) := fun r ↦
    if r ∈ M then Fintype.piFinset (fun _ : Fin (k - 1) ↦ Finset.Icc (L r) (L r + (s r : ℤ)))
    else ∅
  let d : ℕ → (Fin (k - 1) → ℤ) → Fin k → ℝ := fun r i ↦
    dyadicBoxSide k (p r / (2 : ℝ) ^ (k * r)) i
  have hL_bounds : ∀ r : ℕ, (1 / 2 : ℝ) * fd r ≤ (2 : ℝ) ^ (-L r) ∧ (2 : ℝ) ^ (-L r) ≤ fd r := by
    intro r
    have hlog := Real.rpow_logb two_pos one_lt_two.ne' (hfd_pos r)
    constructor
    · rw [← Real.rpow_intCast (2 : ℝ) (-L r), Int.cast_neg]
      calc (1 / 2 : ℝ) * fd r = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (Real.logb 2 (fd r)) := by
            rw [hlog, Real.rpow_neg_one]; norm_num
        _ = (2 : ℝ) ^ (Real.logb 2 (fd r) - 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (-(L r : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (by linarith [Int.ceil_lt_add_one (-Real.logb 2 (fd r))])
    · rw [← Real.rpow_intCast (2 : ℝ) (-L r), Int.cast_neg, ← hlog]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [Int.le_ceil (-Real.logb 2 (fd r))])
  have hs_le : ∀ r : ℕ, (s r : ℝ) ≤ (τ / (2 * (k : ℝ))) * (r : ℝ) := fun r ↦
    Nat.floor_le (by positivity)
  have hd_two_sided : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s r : ℝ)) * fd r ≤ d r i j ∧
        d r i j ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s r : ℝ)) * fd r := by
    intro r hr i hi j
    simp only [I, hr, ↓reduceIte, Fintype.mem_piFinset, Finset.mem_Icc] at hi
    exact dyadicBoxSide_two_sided_of_mem_Icc hk2 (hfd_pos r) (hfd_pow_k r hr).symm
      (hL_bounds r).1 (hL_bounds r).2 hi j
  let c₀ : ℝ := (1 / 2 : ℝ) * c_d
  have hc₀_pos : 0 < c₀ := by positivity
  have hd_lebesgue_bounds : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
      c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) ≤ d r i j ∧
        d r i j ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
    intro r hr i hi j
    have hr1 : 1 ≤ r := (hM_props r hr).1
    obtain ⟨hlo, hhi⟩ := hd_two_sided r hr i hi j
    constructor
    · have hs_exp : (2 : ℝ) ^ (-(τ / (2 * (k : ℝ))) * (r : ℝ)) ≤ (2 : ℝ) ^ (-(s r : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hs_le r])
      have hexp : (2 : ℝ) ^ (-(τ / (2 * (k : ℝ))) * (r : ℝ)) *
          (2 : ℝ) ^ (-(1 + (1 + τ / 2) / (k : ℝ)) * (r : ℝ)) =
          (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ)) := by
        rw [← Real.rpow_add two_pos]; congr 1; ring
      calc c₀ * (2 : ℝ) ^ (-(1 + (1 + τ) / (k : ℝ)) * (r : ℝ))
          = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(τ / (2 * (k : ℝ))) * (r : ℝ)) *
              (c_d * (2 : ℝ) ^ (-(1 + (1 + τ / 2) / (k : ℝ)) * (r : ℝ))) := by
            dsimp only [c₀]; rw [← hexp]; ring
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s r : ℝ)) * fd r := by
            have h1 := hfd_lb_half r hr1; gcongr
        _ ≤ d r i j := hlo
    · have hks_le : ((k - 1 : ℕ) : ℝ) * (s r : ℝ) ≤ (τ / 2) * (r : ℝ) := by
        have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        calc ((k - 1 : ℕ) : ℝ) * (s r : ℝ)
            ≤ (k : ℝ) * ((τ / (2 * (k : ℝ))) * (r : ℝ)) :=
              mul_le_mul hk1_le (hs_le r) (Nat.cast_nonneg _) hk_pos.le
          _ = (τ / 2) * (r : ℝ) := by field_simp [hk_pos.ne']
      have hr_2k2 : 2 * (k : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast (hm₀_ge2k2.trans hr.1)
      have hexp_neg : ((k : ℝ) - 1) + (τ / 2) * (r : ℝ) - (r : ℝ) / (k : ℝ) ≤ -1 := by
        have hτ2 : (τ / 2) * (r : ℝ) ≤ (r : ℝ) / (2 * (k : ℝ)) := by
          have : τ / 2 ≤ 1 / (2 * (k : ℝ)) := by linarith [hτ_lt_2k]
          calc (τ / 2) * (r : ℝ) ≤ (1 / (2 * (k : ℝ))) * (r : ℝ) := by gcongr
            _ = (r : ℝ) / (2 * (k : ℝ)) := by ring
        have hrk : (k : ℝ) ≤ (r : ℝ) / (2 * (k : ℝ)) :=
          (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        have hsplit : (r : ℝ) / (k : ℝ) = (r : ℝ) / (2 * (k : ℝ)) + (r : ℝ) / (2 * (k : ℝ)) := by
          field_simp [hk_pos.ne']; ring
        linarith
      calc d r i j
          ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) * (s r : ℝ)) * fd r := hhi
        _ ≤ (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ ((τ / 2) * (r : ℝ)) *
              (2 : ℝ) ^ (-(1 + 1 / (k : ℝ)) * (r : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two hks_le
            have h2 := hfd_ub r hr1; gcongr
        _ = (2 : ℝ) ^ (((k : ℝ) - 1) + (τ / 2) * (r : ℝ) - (r : ℝ) / (k : ℝ)) *
              (2 : ℝ) ^ (-(r : ℤ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (k - 1), Nat.cast_sub hk, Nat.cast_one,
              ← Real.rpow_intCast (2 : ℝ) (-(r : ℤ)), Int.cast_neg, Int.cast_natCast,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_neg)
              (zpow_pos two_pos _).le
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by rw [Real.rpow_neg_one]; norm_num
  have hd_pos : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k, 0 < d r i j := fun r hr i hi j ↦
    lt_of_lt_of_le (by positivity) (hd_lebesgue_bounds r hr i hi j).1
  have hd_ETP_bounds : ∀ r ∈ M, ∀ i ∈ I r, ∀ j : Fin k,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (r - 1)) ^ (-τ) * fd r ≤ d r i j ∧
        d r i j ≤ (2 : ℝ) ^ (k - 1) * ((2 : ℝ) ^ (r - 1)) ^ τ * fd r := by
    intro r hr i hi j
    have hr2 : 2 ≤ r := hm₀_ge2.trans hr.1
    obtain ⟨hlo, hhi⟩ := hd_two_sided r hr i hi j
    have hrm1 : (r : ℝ) / 2 ≤ ((r - 1 : ℕ) : ℝ) := by
      have : (r : ℝ) ≤ 2 * ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ 2 * (r - 1))
      linarith
    have h2m_pow : ∀ e : ℝ,
        ((2 : ℝ) ^ (r - 1)) ^ e = (2 : ℝ) ^ (e * ((r - 1 : ℕ) : ℝ)) := fun e ↦ by
      rw [← Real.rpow_natCast (2 : ℝ) (r - 1), ← Real.rpow_mul two_pos.le, mul_comm]
    constructor
    · have hexp : -τ * ((r - 1 : ℕ) : ℝ) ≤ -(s r : ℝ) := by
        have h1 : (s r : ℝ) ≤ (τ / 2) * (r : ℝ) :=
          (hs_le r).trans (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hτ_pos.le two_pos (by linarith)) (Nat.cast_nonneg r))
        nlinarith
      rw [h2m_pow (-τ)]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
          (by norm_num)) (hfd_pos r).le).trans hlo
    · have hexp : ((k - 1 : ℕ) : ℝ) * (s r : ℝ) ≤ τ * ((r - 1 : ℕ) : ℝ) := by
        have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have h1 : ((k - 1 : ℕ) : ℝ) * (s r : ℝ) ≤ (τ / 2) * (r : ℝ) :=
          (mul_le_mul hk1_le (hs_le r) (Nat.cast_nonneg _) hk_pos.le).trans_eq (by
            field_simp [hk_pos.ne'])
        nlinarith
      rw [h2m_pow τ]
      exact hhi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)
          (by positivity)) (hfd_pos r).le)
  have hd_VTP_lb : ∀ r ≥ 1, ∀ i ∈ I r, ∀ j : Fin k,
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-τ * (r : ℝ)) * fd r ≤ d r i j := fun r _ i hi j ↦ by
    have hrM : r ∈ M := by by_contra hnot; simp [I, hnot] at hi
    have hpow : (2 : ℝ) ^ (-τ * (r : ℝ)) ≤ ((2 : ℝ) ^ (r - 1)) ^ (-τ) := by
      rw [← Real.rpow_natCast (2 : ℝ) (r - 1), ← Real.rpow_mul two_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      nlinarith
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
      (hfd_pos r).le).trans (hd_ETP_bounds r hrM i hi j).1
  have hI_card_eq : ∀ r ∈ M, (I r).card = (s r + 1) ^ (k - 1) := fun r hr ↦ by
    simp only [I, hr, ↓reduceIte, Fintype.card_piFinset_const, Int.card_Icc]
    have : L r + (s r : ℤ) + 1 - L r = ((s r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have hI_card_le : ∀ r ∈ M, ((I r).card : ℝ) ≤ (r + 1 : ℝ) ^ (k - 1) := fun r hr ↦ by
    rw [hI_card_eq r hr, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    refine pow_le_pow_left₀ (by positivity) ?_ (k - 1)
    have hτ_le1 : τ / (2 * (k : ℝ)) ≤ 1 := by
      have : τ ≤ 1 := hτ_le_4k.trans ((div_le_one (by positivity)).mpr (by linarith))
      exact (div_le_one (by positivity)).mpr (by linarith)
    nlinarith [hs_le r, Nat.cast_nonneg (α := ℝ) r]
  have hI_card_ge : ∀ r ∈ M, (τ / (2 * (k : ℝ))) ^ (k - 1) * (r : ℝ) ^ (k - 1) ≤
      ((I r).card : ℝ) := fun r hr ↦ by
    rw [hI_card_eq r hr, Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le (k - 1)
  obtain ⟨C_err, _, hA_qia_mult⟩ := lebesgue_secondMoment_multiplicative hk2 y hτ_pos hτ_lt_2k
    hc₀_pos zero_lt_one p hp_anti hp_bounds M hM_props I
    (fun r hr ↦ by rw [one_mul]; exact hI_card_le r hr) hd_lebesgue_bounds
    (fun r _ n _ ↦ pairwiseDisjoint_approxAnnulus_dyadicBoxSide hk2 y n _ _)
  have hlimsup_sub : unitHalfOpenCube k ∩
      Filter.limsup (fun n ↦ admissibleSet y M I d (n + 1)) Filter.atTop ⊆
      inhomMultApproxSet k ψ y := by
    rintro x ⟨hxc, hlim⟩
    refine inhomMultApproxSet_mono hψ₁_le y (mem_inhomMultApproxSet.mpr ⟨hxc,
      ((infinite_of_mem_limsup hlim).image (add_left_injective 1).injOn).mono ?_⟩)
    rintro _ ⟨n, hxn, rfl⟩
    change x ∈ admissibleSet y M I d (n + 1) at hxn
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    let r := dyadicBlockOf (n + 1)
    have hrM : r ∈ M := by
      by_contra hnot
      rw [admissibleSet_of_not_mem y M I d (fun h ↦ hnot h.2)] at hxn; exact hxn
    rw [admissibleSet_of_mem y M I d hn1 hrM] at hxn
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hxn
    refine ⟨hn1, ?_⟩
    have hprod_lt : (∏ j : Fin k, Real.distInt (((n + 1 : ℕ) : ℝ) * x j - y j)) <
        ∏ j : Fin k, (((n + 1 : ℕ) : ℝ) * d r i j) := by
      let j₀ : Fin k := ⟨0, hk⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      have herase_le := Finset.prod_le_prod₀ (s := Finset.univ.erase j₀)
        (fun _ _ ↦ Real.distInt_nonneg _) fun j _ ↦ (hxi.2 j).2.le
      have herase_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, (((n + 1 : ℕ) : ℝ) * d r i j) :=
        Finset.prod_pos fun j _ ↦ mul_pos (by positivity) (hd_pos r hrM i hi j)
      calc Real.distInt (((n + 1 : ℕ) : ℝ) * x j₀ - y j₀) *
              (∏ j ∈ Finset.univ.erase j₀, Real.distInt (((n + 1 : ℕ) : ℝ) * x j - y j))
          ≤ Real.distInt (((n + 1 : ℕ) : ℝ) * x j₀ - y j₀) *
              (∏ j ∈ Finset.univ.erase j₀, (((n + 1 : ℕ) : ℝ) * d r i j)) :=
            mul_le_mul_of_nonneg_left herase_le (Real.distInt_nonneg _)
        _ < (((n + 1 : ℕ) : ℝ) * d r i j₀) *
              (∏ j ∈ Finset.univ.erase j₀, (((n + 1 : ℕ) : ℝ) * d r i j)) :=
            mul_lt_mul_of_pos_right (hxi.2 j₀).2 herase_pos
    have hmem_Ico := mem_Ico_of_dyadicBlockOf hn1
    have hn_le : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast (Finset.mem_Ico.mp hmem_Ico).2.le
    have hprod_eq : (∏ j : Fin k, (((n + 1 : ℕ) : ℝ) * d r i j)) =
        ((n + 1 : ℕ) : ℝ) ^ k * (p r / (2 : ℝ) ^ (k * r)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_dyadicBoxSide hk2]
    have hpr_nn : 0 ≤ p r := (hM_props r hrM).2.le
    calc ∏ j : Fin k, Real.distInt (((n + 1 : ℕ) : ℝ) * x j - y j)
        < ((n + 1 : ℕ) : ℝ) ^ k * (p r / (2 : ℝ) ^ (k * r)) := hprod_eq ▸ hprod_lt
      _ ≤ ((2 : ℝ) ^ r) ^ k * (p r / (2 : ℝ) ^ (k * r)) := by gcongr
      _ = p r := by
          rw [← pow_mul, mul_comm r k]; field_simp [(by positivity : (2 : ℝ) ^ (k * r) ≠ 0)]
      _ ≤ ψ₁ (n + 1) := hψ₁.antitoneOn hn1 Nat.one_le_two_pow (Finset.mem_Ico.mp hmem_Ico).2.le
  refine admissibleSet_limsup_measure_eq_one hk μ hμ_supp hhalf_one y M I d
    (fun r ↦ p r / (2 : ℝ) ^ (k * r))
    (fun r hr ↦ by simp [I, hr])
    hd_pos
    (fun r hr n hn i hi j ↦ by
      have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      have hhi := (hd_lebesgue_bounds r hr i hi j).2
      rw [zpow_neg, zpow_natCast] at hhi
      calc (n : ℝ) * d r i j ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * ((2 : ℝ) ^ r)⁻¹) :=
            mul_le_mul hn_le hhi (hd_pos r hr i hi j).le (by positivity)
        _ = 1 / 2 := by field_simp [(by positivity : (2 : ℝ) ^ r ≠ 0)])
    (fun r _ i _ ↦ prod_dyadicBoxSide hk2 _ i)
    (fun r hr ↦ div_nonneg (hp_bounds r hr).1 (by positivity))
    (fun r _ n _ ↦ pairwiseDisjoint_approxAnnulus_dyadicBoxSide hk2 y n _ _)
    ⟨C_err, hA_qia_mult⟩
    (not_summable_volume_of_card_ge (by positivity : 0 < (τ / (2 * (k : ℝ))) ^ (k - 1))
      (fun r hr ↦ (hp_bounds r hr).1) hI_card_ge hdiv_M)
    (fun η hη0 hη1 ↦ satisfiesETP_admissibleFunc_of_mainAssumption hk2 μ hμ_supp hmain y M I d fd
      hτ_pos.le hτ_ETP (by norm_num) (by positivity) (fun r hr ↦ by simp [I, hr]) hI_card_le
      (fun r _ ↦ hfd_pos r) hfd_ub hd_ETP_bounds hη0 hη1)
    (fun η hη0 hη1 _ ↦
      (hVTP_all τ hτ_pos hτ_lt_τ₀ (1 / 2) ((2 : ℝ) ^ (k - 1)) c_d (by norm_num) (by positivity)
        hc_d_pos (annulusBump η hη0 hη1) (contDiff_annulusBump η hη0 hη1)
        (hasCompactSupport_annulusBump η hη0 hη1) (annulusBump_nonneg η hη0 hη1)
        (integral_annulusBump_pos hη0 hη1) y I d fd hfd_lb
        (fun r hr ↦ by
          refine (hfd_ub r hr).trans ?_
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
          have h1k : 1 ≤ 1 + 1 / (k : ℝ) := by linarith [div_nonneg zero_le_one hk_pos.le]
          have hexp : -(1 + 1 / (k : ℝ)) * (r : ℝ) ≤ (-1 : ℝ) := by nlinarith
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two hexp).trans_eq
            (by rw [Real.rpow_neg_one]; norm_num))
        hd_VTP_lb
        (fun r _ i hi j ↦ by
          have hrM : r ∈ M := by by_contra hnot; simp [I, hnot] at hi
          have hpow : ((2 : ℝ) ^ (r - 1)) ^ τ ≤ (2 : ℝ) ^ (τ * (r : ℝ)) := by
            rw [← Real.rpow_natCast (2 : ℝ) (r - 1), ← Real.rpow_mul two_pos.le]
            refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
            have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
            nlinarith
          exact (hd_ETP_bounds r hrM i hi j).2.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
              (hfd_pos r).le))
        (fun r _ ↦ ⟨p r / (2 : ℝ) ^ (k * r), fun i _ ↦ prod_dyadicBoxSide hk2 _ i⟩)).2)
    hlimsup_sub

/-! ### Combined Theorem 1.13 and Theorem 1.8 -/

/-- **Theorem 1.13 (`\label{thm: divergence}`, combined)**: every Borel probability measure $\mu$
supported on $[0, 1]^k$ ($k \ge 1$) with $\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$ is both
inhomogeneous divergent Khinchin and inhomogeneous divergent Gallagher. -/
theorem isInhomDivergent_of_mainAssumption {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    IsInhomDivergentKhinchin μ ∧ IsInhomDivergentGallagher μ :=
  ⟨isInhomDivergentKhinchin_of_mainAssumption hk μ hμ_supp hmain,
    isInhomDivergentGallagher_of_mainAssumption hk μ hμ_supp hmain⟩

/-- **Theorem 1.8 (`\label{thm: main}`, Khinchin part, repaired with $[0, 1]^k$ support)**: every
Borel probability measure $\mu$ supported on $[0, 1]^k$ ($k \ge 1$) with
$\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$ is a Khinchin measure. -/
theorem isKhinchinMeasure_of_mainAssumption {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    IsKhinchinMeasure μ :=
  isKhinchinMeasure_of_inhom
    (isInhomConvergentKhinchin_of_weakAssumption hk μ hμ_supp
      (weakAssumption_of_mainAssumption μ hmain))
    (isInhomDivergentKhinchin_of_mainAssumption hk μ hμ_supp hmain)

/-- **Theorem 1.8 (`\label{thm: main}`, Gallagher part, repaired with $[0, 1]^k$ support)**: every
split Borel probability measure $\mu = \bigotimes_{j=1}^k \nu_j$ supported on $[0, 1]^k$ ($k \ge 1$)
satisfying $\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$ and
$\dim_{\ell^1}(\nu_j) > 1 - \frac{1}{k + 1}$ for all $j$ is a Gallagher measure. -/
theorem isGallagherMeasure_of_mainAndSplit {k : ℕ} (hk : 1 ≤ k)
    (ν : Fin k → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    (hν_supp : ∀ j : Fin k, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim (Measure.pi ν))
    (hsplit : ∀ j : Fin k, 1 - 1 / ((k : ℝ) + 1) < fourierL1Dim1D (ν j)) :
    IsGallagherMeasure (Measure.pi ν) :=
  isGallagherMeasure_of_inhom
    (isInhomConvergentGallagher_of_splitAssumption hk ν hν_supp hsplit)
    (isInhomDivergentGallagher_of_mainAssumption hk (Measure.pi ν)
      (pi_compl_Icc_eq_zero_of_marginals ν hν_supp) hmain)

/-- **Theorem 1.8 (`\label{thm: main}`, Main Theorem, repaired with $[0, 1]^k$ support)**:
let $\mu$ be a Borel probability measure supported on $[0, 1]^k$ ($k \ge 1$) with
$\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$. Then $\mu$ is Khinchin; if moreover
$\mu = \bigotimes_{j=1}^k \nu_j$ is split and $\dim_{\ell^1}(\nu_j) > 1 - \frac{1}{k + 1}$ for all
$j$, then $\mu$ is Gallagher. -/
theorem main_theorem {k : ℕ} (hk : 1 ≤ k)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (hμ_supp : μ (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0)
    (hmain : (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim μ) :
    IsKhinchinMeasure μ ∧
      (∀ (ν : Fin k → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)],
        μ = Measure.pi ν →
        (∀ j : Fin k, 1 - 1 / ((k : ℝ) + 1) < fourierL1Dim1D (ν j)) →
        IsGallagherMeasure μ) := by
  refine ⟨isKhinchinMeasure_of_mainAssumption hk μ hμ_supp hmain, ?_⟩
  intro ν _ hμ_eq hsplit
  subst hμ_eq
  exact isGallagherMeasure_of_mainAndSplit hk ν
    (marginals_compl_Icc_eq_zero_of_pi ν hμ_supp) hmain hsplit

/-! ### Theorem 1.15 combined with Levesley's theorem -/

/-- **Theorem 1.15 (`\label{HausdorffConvThm}`, literal form via Levesley's theorem)**: for every
missing-digit fractal $\mathcal{K}_{b,\mathcal{D}}$ ($k \ge 1$, $b \ge 2$, $\mathcal{D}$ nonempty)
whose Cantor–Lebesgue measure satisfies $\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \frac{k}{k + 1}$,
there exists $\varepsilon > 0$ (depending on $\mathcal{K}_{b,\mathcal{D}}$) such that for all
$0 \le t < \frac{1}{k} + \varepsilon$,
$\dim_{\mathrm{H}}(W_k(\psi_t, \mathbf{y}) \cap \mathcal{K}_{b,\mathcal{D}}) \le
\dim_{\mathrm{H}}(W_k(\psi_t, \mathbf{y})) + \dim_{\mathrm{H}}(\mathcal{K}_{b,\mathcal{D}}) - k$. -/
theorem hausdorffConvThm_exists_eps {k b : ℕ} (hk : 1 ≤ k) (hb : 2 ≤ b)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) (y : Fin k → ℝ)
    (hweak : (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D)) :
    ∃ ε > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t < 1 / (k : ℝ) + ε →
      dimH (inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y ∩ missingDigitFractal D) ≤
        ENNReal.ofReal ((dimH (inhomSimulApproxSet k (fun n ↦ (n : ℝ) ^ (-t)) y)).toReal +
          (dimH (missingDigitFractal D)).toReal - (k : ℝ)) := by
  obtain ⟨ε, hε, hbd⟩ := exists_eps_dimH_inhomSimulApproxSet_inter_missingDigitFractal_le
    hk hb hD y hweak
  refine ⟨ε, hε, fun t ht0 ht_lt ↦ ?_⟩
  have hle := hbd t ht0 ht_lt
  have hlev := dimH_inhomSimulApproxSet_rpow hk ht0 y
  have hmin_nn : 0 ≤ min (((k : ℝ) + 1) / (t + 1)) (k : ℝ) :=
    le_min (by positivity) (Nat.cast_nonneg k)
  rw [hlev, ENNReal.toReal_ofReal hmin_nn]
  exact hle

/-! ### Joint non-vacuity witnesses on proper missing-digit measures -/

/-- **Joint non-vacuity witness for Khinchin and inhomogeneous divergence on proper missing-digit
measures**: for every dimension $k \ge 2$, there exist a base $b \ge 2$ and a digit alphabet
$\mathcal{D} \subseteq \{0, \dots, b - 1\}^k$ such that $\mathcal{K}_{b,\mathcal{D}}$ is a proper
missing-digit fractal, $\mu_{b,\mathcal{D}}$ is a proper missing-digit Borel probability measure,
and $\mu_{b,\mathcal{D}}$ is Khinchin, inhomogeneous divergent Khinchin, and inhomogeneous
divergent Gallagher. -/
theorem exists_properMissingDigit_isKhinchinMeasure {k : ℕ} (hk : 2 ≤ k) :
    ∃ (b : ℕ) (_ : 2 ≤ b) (D : Finset (Fin k → Fin b)),
      IsProperMissingDigitFractal (missingDigitFractal D) ∧
      IsProperMissingDigitMeasure (cantorLebesgueMeasure D) ∧
      IsProbabilityMeasure (cantorLebesgueMeasure D) ∧
      IsKhinchinMeasure (cantorLebesgueMeasure D) ∧
      IsInhomDivergentKhinchin (cantorLebesgueMeasure D) ∧
      IsInhomDivergentGallagher (cantorLebesgueMeasure D) := by
  obtain ⟨b, hb, D, hfrac, hmain⟩ := exists_properMissingDigit_mainAssumption hk
  have hcard : 2 ≤ D.card ∧ D.card < b ^ k :=
    (isProperMissingDigitFractal_missingDigitFractal_iff_card hb).mp hfrac
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by omega)
  have hprob : IsProbabilityMeasure (cantorLebesgueMeasure D) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD_ne
  have hproper : IsProperMissingDigitMeasure (cantorLebesgueMeasure D) :=
    (isProperMissingDigitMeasure_cantorLebesgueMeasure_iff hb hD_ne).mpr hcard
  have hsupp : cantorLebesgueMeasure D (Set.Icc (0 : Fin k → ℝ) 1)ᶜ = 0 := by
    rw [cantorLebesgueMeasure_def]
    exact missingDigitMeasure_compl_Icc_eq_zero (uniformDigitMeasure D)
  have hdiv := isInhomDivergent_of_mainAssumption (by omega : 1 ≤ k)
    (cantorLebesgueMeasure D) hsupp hmain
  exact ⟨b, hb, D, hfrac, hproper, hprob,
    isKhinchinMeasure_of_mainAssumption (by omega : 1 ≤ k) (cantorLebesgueMeasure D) hsupp hmain,
    hdiv.1, hdiv.2⟩

/-- **Joint non-vacuity witness for split proper missing-digit measures**: for every dimension
$k \ge 2$, there exist $1$-dimensional Borel probability measures $\nu_1, \dots, \nu_k$ supported on
$[0, 1]$ such that $\mu = \bigotimes_{j=1}^k \nu_j$ is a proper missing-digit measure on
$\mathbb{R}^k$ that is both Khinchin and Gallagher. -/
theorem exists_properSplitMissingDigit_isKhinchin_and_isGallagher {k : ℕ} (hk : 2 ≤ k) :
    ∃ ν : Fin k → Measure ℝ,
      (∀ j : Fin k, IsProbabilityMeasure (ν j)) ∧
      (∀ j : Fin k, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      IsProperMissingDigitMeasure (Measure.pi ν) ∧
      IsKhinchinMeasure (Measure.pi ν) ∧
      IsGallagherMeasure (Measure.pi ν) := by
  obtain ⟨ν, hν_prob, hν_supp, hproper, hmain, hsplit⟩ :=
    exists_properSplitMissingDigit_mainAndSplit hk
  let _ : ∀ j, IsProbabilityMeasure (ν j) := hν_prob
  refine ⟨ν, hν_prob, hν_supp, hproper, ?_, ?_⟩
  · exact isKhinchinMeasure_of_mainAssumption (by omega : 1 ≤ k) (Measure.pi ν)
      (pi_compl_Icc_eq_zero_of_marginals ν hν_supp) hmain
  · exact isGallagherMeasure_of_mainAndSplit (by omega : 1 ≤ k) ν hν_supp hmain hsplit

end Papers.arxiv_2412_12070
