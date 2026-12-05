module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Kalev, Itay Hen, "A simple quantum
   simulation algorithm with near-optimal precision scaling", arXiv:2412.10667,
   https://arxiv.org/abs/2412.10667, DOI: https://doi.org/10.1088/2058-9565/ae075a. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2412_10667.DividedDiff
public import Papers.arxiv_2412_10667.HermiteGenocchi
public import Papers.arxiv_2412_10667.PhaseApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Divided-Difference Approximation Error Bounds and Appendix B Analysis

This module formalizes Appendix B (Eqs. (38)–(42)) and sharp unconditional error bounds for
the `K`-subdivision phase-sum approximation of Amir Kalev and Itay Hen, *A simple quantum
simulation algorithm with near-optimal precision scaling* (`arXiv:2412.10667`).

## Main results

* `expDividedDiff_arithProg`, `expDividedDiffApprox_arithProg`,
  `expDividedDiff_div_approx_arithProg`: exact Appendix B arithmetic-progression evaluations
  (Eqs. (38)–(40)).
* `norm_expDividedDiffApprox_le`: unconditional magnitude bound `‖\hat{e}_K‖ ≤ |τ|^q / q!`
  (final bound of Eq. (41)).
* `norm_expDividedDiff_sub_approx_le`: sharp unconditional error bound
  `‖e^{-i τ [x]} - \hat{e}_K^{-i τ [x]}‖ ≤ (|τ|^q / q!) · (q / 6) · (τ ΔE / (2 K))^2`
  for all real nodes with `|x_{j+1} - x_j| ≤ ΔE`, all `q : ℕ`, `K ≥ 1`, `τ : ℝ`, proved via
  matrix telescoping without the Appendix B variance-maximization heuristic.
* `counterexample_eq_5_28_k_fourth`, `counterexample_eq_42_q_independent`,
  `counterexample_eq_41_middle_step`, `counterexample_arithProg_not_maximizer`: compiling
  counterexamples documenting the intermediate discrepancies in Eqs. (5), (28), (41), (42)
  and lines 598–606 in `README.md ## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2412_10667

open Complex Finset Matrix
open scoped BigOperators

/-! ### Exact Appendix B evaluations on arithmetic progressions (Eqs. (38)–(40)) -/

/-- Exact divided difference on the arithmetic progression `0, ΔE, ..., q ΔE`
(Appendix B, Eq. (38)):
`e^{-i τ [0, ΔE, ..., q ΔE]} = ((-2 i e^{-i τ ΔE / 2} / ΔE) sin(τ ΔE / 2))^q / q!`. -/
theorem expDividedDiff_arithProg (τ : ℝ) {ΔE : ℝ} (hΔE : ΔE ≠ 0) :
    ∀ q : ℕ,
      expDividedDiff τ (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) =
        ((-2 * Complex.I * Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) / (ΔE : ℂ) *
          (Real.sin (τ * ΔE / 2) : ℂ)) ^ q) / (q.factorial : ℂ)
  | 0 => by
    simp [expDividedDiff_zero]
  | q + 1 => by
    have hrec := expDividedDiff_recursion τ (fun j : Fin (q + 2) ↦ (j.1 : ℝ) * ΔE)
    have hsucc : (fun j : Fin (q + 2) ↦ (j.1 : ℝ) * ΔE) ∘ Fin.succ =
        fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE + ΔE := by
      ext j; simp only [Function.comp_apply, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring
    have hcast : (fun j : Fin (q + 2) ↦ (j.1 : ℝ) * ΔE) ∘ Fin.castSucc =
        fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE := by
      ext j; simp
    rw [hsucc, hcast, expDividedDiff_shift] at hrec
    have hdiff : (((Fin.last (q + 1) : Fin (q + 2)).1 : ℝ) * ΔE - ((0 : Fin (q + 2)).1 : ℝ) * ΔE) =
        ((q + 1 : ℕ) : ℝ) * ΔE := by simp
    rw [hdiff] at hrec
    have hne : ((((q + 1 : ℕ) : ℝ) * ΔE : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_mul, Complex.ofReal_natCast]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)) (Complex.ofReal_ne_zero.mpr hΔE)
    have heq : expDividedDiff τ (fun j : Fin (q + 2) ↦ (j.1 : ℝ) * ΔE) =
        (Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ)) - 1) / ((((q + 1 : ℕ) : ℝ) * ΔE : ℝ) : ℂ) *
          expDividedDiff τ (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) := by
      rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
      linear_combination hrec
    have hsin : Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ)) - 1 =
        -2 * Complex.I * Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) *
          (Real.sin (τ * ΔE / 2) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have ha : Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) *
          Complex.exp (((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have : -Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2 + ((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [this, Complex.exp_zero]
      have hb : Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) *
          Complex.exp (-((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have hmul : -2 * Complex.I * Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) *
          ((Complex.exp (-((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
          -Complex.I ^ 2 *
            (Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) *
              Complex.exp (-((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I) -
             Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) *
              Complex.exp (((τ * ΔE / 2 : ℝ) : ℂ) * Complex.I)) := by ring
      rw [hmul, hI2, ha, hb]
      ring
    rw [heq, hsin, expDividedDiff_arithProg τ hΔE q, Nat.factorial_succ, pow_succ]
    have hΔEc : (ΔE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔE
    have hq1 : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    push_cast
    field_simp [hΔEc, hq1, hqf]

private theorem sum_geom_phase_odd (K : ℕ) (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    ∑ k : Fin K, Complex.exp (-Complex.I * ((2 * (k.1 : ℝ) + 1) * θ : ℝ)) =
      Complex.exp (-Complex.I * ((K : ℝ) * θ : ℝ)) *
        ((Real.sin ((K : ℝ) * θ) : ℂ) / (Real.sin θ : ℂ)) := by
  have hsc : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [mul_div_assoc', eq_div_iff hsc]
  -- Multiply both sides by `2 i sin θ = e^{i θ} - e^{-i θ}` to telescope!
  have h2i : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  apply mul_left_cancel₀ h2i
  have hsin_eq (α : ℝ) :
      (2 : ℂ) * Complex.I * (Real.sin α : ℂ) =
        Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (-Complex.I * (α : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hneg : -(α : ℂ) * Complex.I = -Complex.I * (α : ℂ) := by ring
    have hpos : (α : ℂ) * Complex.I = Complex.I * (α : ℂ) := by ring
    rw [hneg, hpos]
    have hmul : (2 : ℂ) * Complex.I *
        ((Complex.exp (-Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (α : ℂ))) *
          Complex.I / 2) =
        Complex.I ^ 2 *
          (Complex.exp (-Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (α : ℂ))) := by ring
    rw [hmul, hI2]
    ring
  have hlhs : (2 : ℂ) * Complex.I *
      ((∑ k : Fin K, Complex.exp (-Complex.I * ((2 * (k.1 : ℝ) + 1) * θ : ℝ))) *
        (Real.sin θ : ℂ)) =
      ∑ k : Fin K, (Complex.exp (-Complex.I * ((2 * (k.1 : ℝ)) * θ : ℝ)) -
        Complex.exp (-Complex.I * ((2 * ((k.1 : ℝ) + 1)) * θ : ℝ))) := by
    rw [mul_comm _ (Real.sin θ : ℂ), ← mul_assoc, hsin_eq θ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> (congr 1; push_cast; ring)
  rw [hlhs]
  have htel : ∀ m : ℕ,
      ∑ k : Fin m, (Complex.exp (-Complex.I * ((2 * (k.1 : ℝ)) * θ : ℝ)) -
        Complex.exp (-Complex.I * ((2 * ((k.1 : ℝ) + 1)) * θ : ℝ))) =
      1 - Complex.exp (-Complex.I * ((2 * (m : ℝ)) * θ : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      ring
  rw [htel K, mul_left_comm, hsin_eq ((K : ℝ) * θ), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  have h0 : -Complex.I * (((K : ℝ) * θ : ℝ) : ℂ) + Complex.I * (((K : ℝ) * θ : ℝ) : ℂ) = 0 := by
    ring
  have h2K : -Complex.I * (((K : ℝ) * θ : ℝ) : ℂ) +
      -Complex.I * (((K : ℝ) * θ : ℝ) : ℂ) = -Complex.I * (((2 * (K : ℝ)) * θ : ℝ) : ℂ) := by
    push_cast; ring
  rw [h0, Complex.exp_zero, h2K]

/-- Exact approximation formula on the arithmetic progression `0, ΔE, ..., q ΔE`
(Appendix B, Eq. (39)):
`\hat{e}_K^{-i τ [0, ΔE, ..., q ΔE]} =
((-2 i τ e^{-i τ ΔE / 2} / (2 K sin(τ ΔE / (2 K)))) sin(τ ΔE / 2))^q / q!`. -/
theorem expDividedDiffApprox_arithProg {K : ℕ} (hK : 0 < K) (τ ΔE : ℝ)
    (hsin : Real.sin (τ * ΔE / (2 * K)) ≠ 0) (q : ℕ) :
    expDividedDiffApprox K τ (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) =
      ((-2 * Complex.I * (τ : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) /
          (2 * (K : ℂ) * (Real.sin (τ * ΔE / (2 * K)) : ℂ)) *
          (Real.sin (τ * ΔE / 2) : ℂ)) ^ q) / (q.factorial : ℂ) := by
  rw [expDividedDiffApprox_eq_phase_sum]
  set δ : ℝ := τ / K
  set θ : ℝ := τ * ΔE / (2 * K)
  -- For x_j = j * ΔE, ∑_s α_s(k) x_s = (ΔE / 2) * ∑_m (2(K - 1 - k_m) + 1)
  have hexp_linear (k : Fin q → Fin K) :
      ∑ s : Fin (q + 1), phaseWeight k s * ((s.1 : ℝ) * ΔE) =
        ∑ m : Fin q, (2 * ((K - 1 - (k m).1 : ℕ) : ℝ) + 1) * (ΔE / 2) := by
    have hmono : Monotone (prefixChain k) := (mem_monChains.mp (prefixChain_mem_monChains k)).1
    simp_rw [phaseWeight_eq_chainPhaseWeight]
    rw [← sum_intervalMean_eq_sum_phaseWeight (c := prefixChain k) hmono
      (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE)]
    have hmean_ap (l : Fin K) :
        nodeMean (subSlice (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE)
          (prefixChain k l.castSucc) (prefixChain k l.succ)
          (hmono (Fin.castSucc_le_succ l))) =
        (((prefixCount k l.castSucc : ℝ) + (prefixCount k l.succ : ℝ)) / 2) * ΔE := by
      rw [nodeMean_eq_sum]
      set a : ℕ := prefixCount k l.castSucc
      set b : ℕ := prefixCount k l.succ
      have hab : a ≤ b := prefixCount_mono k (Fin.castSucc_le_succ l)
      have hsum_j : ∑ j : Fin (b - a + 1), (((a + j.1 : ℕ) : ℝ) * ΔE) =
          (((b - a + 1 : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ)) / 2) * ΔE := by
        have hlin : ∀ j : Fin (b - a + 1),
            (((a + j.1 : ℕ) : ℝ) * ΔE) = (a : ℝ) * ΔE + (j.1 : ℝ) * ΔE := fun j ↦ by
          push_cast; ring
        simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul]
        have hnat : ∀ n : ℕ, ∑ j : Fin n, (j.1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
            rw [ih]; push_cast; ring
        rw [hnat (b - a + 1), Nat.cast_add, Nat.cast_sub hab, Nat.cast_one]
        ring
      have hsum_sub :
          ∑ j : Fin ((prefixChain k l.succ).1 - (prefixChain k l.castSucc).1 + 1),
            subSlice (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE)
              (prefixChain k l.castSucc) (prefixChain k l.succ)
              (hmono (Fin.castSucc_le_succ l)) j =
          ∑ j : Fin (b - a + 1), (((a + j.1 : ℕ) : ℝ) * ΔE) := by
        refine Finset.sum_nbij
          (fun j ↦ (⟨j.1, by have := j.2; simp only [val_prefixChain] at this; exact this⟩ :
            Fin (b - a + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.1, by simp only [val_prefixChain]; exact j.2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ ↦ by rw [subSlice_apply]; simp [a])
      rw [hsum_sub, hsum_j, val_prefixChain, val_prefixChain]
      have hden : ((b - a : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [a, b] at hden ⊢
      push_cast
      field_simp [hden]
    simp_rw [hmean_ap]
    -- Count how many times `m : Fin q` enters `prefixCount k l.castSucc + prefixCount k l.succ`
    have hcount (l : Fin (K + 1)) :
        (prefixCount k l : ℝ) = ∑ m : Fin q, if (k m).1 < l.1 then (1 : ℝ) else 0 := by
      rw [prefixCount_eq_card, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    simp_rw [hcount, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h1 : ∑ l : Fin K, (if (k m).1 < l.1 then (1 : ℝ) else 0) =
        ((K - 1 - (k m).1 : ℕ) : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun l : Fin K ↦ (k m).1 < l.1).card = K - 1 - (k m).1 := by
        have hbij : (Finset.univ.filter fun l : Fin K ↦ (k m).1 < l.1).card =
            (Finset.Ioo (k m).1 K).card := by
          refine Finset.card_nbij (fun l : Fin K ↦ l.1)
            (fun l hl ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
              exact Finset.mem_coe.mpr <| Finset.mem_Ioo.mpr ⟨hl, l.2⟩)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h)
            (fun n hn ↦ by
              simp only [Finset.mem_coe, Finset.mem_Ioo] at hn
              exact ⟨⟨n, hn.2⟩, Finset.mem_coe.mpr <| Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hn.1⟩, rfl⟩)
        rw [hbij, Nat.card_Ioo]
        have := (k m).2
        omega
      rw [hcard]
    have h2 : ∑ l : Fin K, (if (k m).1 < l.1 + 1 then (1 : ℝ) else 0) =
        ((K - 1 - (k m).1 : ℕ) : ℝ) + 1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun l : Fin K ↦ (k m).1 < l.1 + 1).card =
          K - 1 - (k m).1 + 1 := by
        have hbij : (Finset.univ.filter fun l : Fin K ↦ (k m).1 < l.1 + 1).card =
            (Finset.Ico (k m).1 K).card := by
          refine Finset.card_nbij (fun l : Fin K ↦ l.1)
            (fun l hl ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hl
              exact Finset.mem_coe.mpr <| Finset.mem_Ico.mpr ⟨show (k m).1 ≤ l.1 by omega, l.2⟩)
            (fun l₁ _ l₂ _ h ↦ Fin.ext h)
            (fun n hn ↦ by
              simp only [Finset.mem_coe, Finset.mem_Ico] at hn
              exact ⟨⟨n, hn.2⟩, Finset.mem_coe.mpr <| Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, show (k m).1 < n + 1 by omega⟩, rfl⟩)
        rw [hbij, Nat.card_Ico]
        have := (k m).2
        omega
      rw [hcard]; push_cast; rfl
    have hsplit : ∑ l : Fin K,
        (((if (k m).1 < l.castSucc.1 then (1 : ℝ) else 0) +
          (if (k m).1 < l.succ.1 then (1 : ℝ) else 0)) / 2 * ΔE) =
        ((∑ l : Fin K, if (k m).1 < l.1 then (1 : ℝ) else 0) +
          (∑ l : Fin K, if (k m).1 < l.1 + 1 then (1 : ℝ) else 0)) / 2 * ΔE := by
      simp only [Fin.val_castSucc, Fin.val_succ, ← Finset.sum_mul, ← Finset.sum_div,
        ← Finset.sum_add_distrib]
    rw [hsplit, h1, h2]
    ring
  simp_rw [hexp_linear]
  have hprod_sum :
      ∑ k : Fin q → Fin K,
        Complex.exp (-Complex.I * (δ : ℂ) *
          ((∑ m : Fin q, (2 * ((K - 1 - (k m).1 : ℕ) : ℝ) + 1) * (ΔE / 2) : ℝ) : ℂ)) =
      (∑ j : Fin K, Complex.exp (-Complex.I * ((2 * (j.1 : ℝ) + 1) * θ : ℝ))) ^ q := by
    have hterm (k : Fin q → Fin K) :
        Complex.exp (-Complex.I * (δ : ℂ) *
          ((∑ m : Fin q, (2 * ((K - 1 - (k m).1 : ℕ) : ℝ) + 1) * (ΔE / 2) : ℝ) : ℂ)) =
        ∏ m : Fin q,
          Complex.exp (-Complex.I * ((2 * ((K - 1 - (k m).1 : ℕ) : ℝ) + 1) * θ : ℝ)) := by
      rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [δ, θ]; push_cast; ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun _ : Fin q ↦ fun j : Fin K ↦
        Complex.exp (-Complex.I * ((2 * ((K - 1 - j.1 : ℕ) : ℝ) + 1) * θ : ℝ))),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    refine Finset.sum_nbij (fun j : Fin K ↦ (⟨K - 1 - j.1, by omega⟩ : Fin K))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ by ext; simp only [Fin.mk.injEq] at h; omega)
      (fun j _ ↦ ⟨⟨K - 1 - j.1, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_sum, sum_geom_phase_odd K θ hsin]
  have hKθ : (K : ℝ) * θ = τ * ΔE / 2 := by
    dsimp only [θ]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp [hK0]
  rw [hKθ, div_mul_eq_mul_div, ← mul_pow]
  congr 2
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsc : (Real.sin (τ * ΔE / (2 * K)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  dsimp only [δ, θ]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  field_simp [hK0, hsc]

/-- Exact ratio formula on the arithmetic progression (Appendix B, Eq. (40)):
`e^{-i τ [0, ΔE, ..., q ΔE]} / \hat{e}_K^{-i τ [0, ΔE, ..., q ΔE]} = (sin θ / θ)^q`
where `θ = τ ΔE / (2 K)`. -/
theorem expDividedDiff_div_approx_arithProg {K : ℕ} (hK : 0 < K) {τ ΔE : ℝ}
    (hτ : τ ≠ 0) (hΔE : ΔE ≠ 0) (hsin1 : Real.sin (τ * ΔE / 2) ≠ 0)
    (hsinK : Real.sin (τ * ΔE / (2 * K)) ≠ 0) (q : ℕ) :
    expDividedDiff τ (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) /
        expDividedDiffApprox K τ (fun j : Fin (q + 1) ↦ (j.1 : ℝ) * ΔE) =
      (((Real.sin (τ * ΔE / (2 * K)) / (τ * ΔE / (2 * K)) : ℝ) : ℂ)) ^ q := by
  rw [expDividedDiff_arithProg τ hΔE q, expDividedDiffApprox_arithProg hK τ ΔE hsinK q]
  have hqf : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [div_div_div_cancel_right₀ hqf, ← div_pow]
  congr 1
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ
  have hΔEc : (ΔE : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔE
  have hKc : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hs1 : (Real.sin (τ * ΔE / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin1
  have hsK : (Real.sin (τ * ΔE / (2 * K)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinK
  have hexp : Complex.exp (-Complex.I * (τ : ℂ) * (ΔE : ℂ) / 2) ≠ 0 := Complex.exp_ne_zero _
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  field_simp [hτc, hΔEc, hKc, hs1, hsK, hexp]

/-- Unconditional magnitude bound for `\hat{e}_K` (Appendix B, final bound of Eq. (41)):
`‖\hat{e}_K^{-i τ [x_0, ..., x_q]}‖ ≤ |τ|^q / q!` for all `K ≥ 1`, `τ : ℝ`, and real nodes `x`. -/
theorem norm_expDividedDiffApprox_le {K : ℕ} (hK : 0 < K) (τ : ℝ) {q : ℕ}
    (x : Fin (q + 1) → ℝ) :
    ‖expDividedDiffApprox K τ x‖ ≤ |τ| ^ q / (q.factorial : ℝ) := by
  rw [expDividedDiffApprox_eq_phase_sum, norm_mul, norm_div, norm_pow, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hsum : ‖∑ k : Fin q → Fin K,
      Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
        ((∑ s : Fin (q + 1), phaseWeight k s * x s : ℝ) : ℂ))‖ ≤ (K : ℝ) ^ q := by
    calc
      ‖∑ k : Fin q → Fin K,
          Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
            ((∑ s : Fin (q + 1), phaseWeight k s * x s : ℝ) : ℂ))‖
        ≤ ∑ k : Fin q → Fin K,
            ‖Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
              ((∑ s : Fin (q + 1), phaseWeight k s * x s : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ = ∑ _k : Fin q → Fin K, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have : -Complex.I * ((τ / K : ℝ) : ℂ) *
              ((∑ s : Fin (q + 1), phaseWeight k s * x s : ℝ) : ℂ) =
              ((-(τ / K * ∑ s : Fin (q + 1), phaseWeight k s * x s) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
      _ = (K : ℝ) ^ q := by
          simp [Finset.sum_const, Fintype.card_fin]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  calc
    |τ / K| ^ q / (q.factorial : ℝ) *
        ‖∑ k : Fin q → Fin K,
          Complex.exp (-Complex.I * ((τ / K : ℝ) : ℂ) *
            ((∑ s : Fin (q + 1), phaseWeight k s * x s : ℝ) : ℂ))‖
      ≤ |τ / K| ^ q / (q.factorial : ℝ) * (K : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = |τ| ^ q / (q.factorial : ℝ) := by
        rw [abs_div, abs_of_pos hKpos, div_pow]
        have hKq : (K : ℝ) ^ q ≠ 0 := pow_ne_zero q hKpos.ne'
        field_simp [hKq]

/-! ### Sharp unconditional error bound via matrix telescoping -/

/-- Upper-triangular real dominating matrix `R(t)_{a, b} = t^{b - a} / (b - a)!` for `a ≤ b`. -/
private noncomputable def domMatrix (q : ℕ) (t : ℝ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b ↦ if a ≤ b then t ^ (b.1 - a.1) / ((b.1 - a.1).factorial : ℝ) else 0

/-- Upper-triangular real weighted matrix `S(t)_{a, b} = (b - a) t^{b - a} / (b - a)!`. -/
private noncomputable def diffDomMatrix (q : ℕ) (t : ℝ) : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ :=
  Matrix.of fun a b ↦
    if a ≤ b then ((b.1 - a.1 : ℕ) : ℝ) * (t ^ (b.1 - a.1) / ((b.1 - a.1).factorial : ℝ)) else 0

private theorem domMatrix_nonneg (q : ℕ) {t : ℝ} (ht : 0 ≤ t) (a b : Fin (q + 1)) :
    0 ≤ domMatrix q t a b := by
  simp only [domMatrix, Matrix.of_apply]
  split_ifs <;> positivity

private theorem domMatrix_mul (q : ℕ) (t₁ t₂ : ℝ) :
    domMatrix q t₁ * domMatrix q t₂ = domMatrix q (t₁ + t₂) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [domMatrix, Matrix.of_apply]
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hab).elim)]
    have hfilt :
        ∑ k : Fin (q + 1),
            (if a ≤ k then t₁ ^ (k.1 - a.1) / ((k.1 - a.1).factorial : ℝ) else 0) *
              (if k ≤ b then t₂ ^ (b.1 - k.1) / ((b.1 - k.1).factorial : ℝ) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) ↦ a ≤ k ∧ k ≤ b),
            (t₁ ^ (k.1 - a.1) / ((k.1 - a.1).factorial : ℝ)) *
              (t₂ ^ (b.1 - k.1) / ((b.1 - k.1).factorial : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h1 : a ≤ k <;> by_cases h2 : k ≤ b <;> simp [h1, h2]
    rw [hfilt]
    set m : ℕ := b.1 - a.1
    have hbij :
        ∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) ↦ a ≤ k ∧ k ≤ b),
            (t₁ ^ (k.1 - a.1) / ((k.1 - a.1).factorial : ℝ)) *
              (t₂ ^ (b.1 - k.1) / ((b.1 - k.1).factorial : ℝ)) =
        ∑ j ∈ Finset.range (m + 1),
            (t₁ ^ j / (j.factorial : ℝ)) * (t₂ ^ (m - j) / ((m - j).factorial : ℝ)) := by
      symm
      refine Finset.sum_bij
        (fun (j : ℕ) (hj : j ∈ Finset.range (m + 1)) ↦
          (⟨a.1 + j, by have := Finset.mem_range.mp hj; omega⟩ : Fin (q + 1)))
        (fun j hj ↦ by
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
          omega)
        (fun j₁ _ j₂ _ h ↦ by simp only [Fin.mk.injEq] at h; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
          refine ⟨k.1 - a.1, Finset.mem_range.mpr (by omega), ?_⟩
          ext; dsimp; omega)
        (fun j hj ↦ by
          have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : a.1 + j - a.1 = j := by omega
          have h2 : b.1 - (a.1 + j) = m - j := by omega
          simp [h1, h2])
    rw [hbij]
    have hbinom := add_pow t₁ t₂ m
    have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        (t₁ ^ j / (j.factorial : ℝ)) * (t₂ ^ (m - j) / ((m - j).factorial : ℝ)) =
          (t₁ ^ j * t₂ ^ (m - j) * (m.choose j : ℝ)) / (m.factorial : ℝ) := by
      have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hc : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
      have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2, hfm]
      linear_combination -(t₁ ^ j * t₂ ^ (m - j)) * hc
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← hbinom]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hab hc).elim)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : a ≤ k
    · have h2 : ¬ k ≤ b := fun h2 ↦ hab (h1.trans h2)
      simp [h1, h2]
    · simp [h1]

private theorem domMatrix_pow (q : ℕ) (t : ℝ) :
    ∀ k : ℕ, domMatrix q t ^ k = domMatrix q ((k : ℝ) * t)
  | 0 => by
    ext a b
    simp only [pow_zero, Matrix.one_apply, Nat.cast_zero, zero_mul, domMatrix, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab; simp
    · by_cases hle : a ≤ b
      · have hpos : 0 < b.1 - a.1 := by
          have : a.1 < b.1 := lt_of_le_of_ne hle (fun h ↦ hab (Fin.ext h))
          omega
        simp [hab, hle, zero_pow hpos.ne']
      · simp [hab, hle]
  | k + 1 => by
    rw [pow_succ, domMatrix_pow q t k, domMatrix_mul]
    congr 1; push_cast; ring

private theorem diffDomMatrix_mul_domMatrix (q : ℕ) (t₁ t₂ : ℝ) (a b : Fin (q + 1)) :
    (diffDomMatrix q t₁ * domMatrix q t₂) a b =
      if a ≤ b then
        if b.1 - a.1 = 0 then 0
        else t₁ * ((t₁ + t₂) ^ (b.1 - a.1 - 1) / ((b.1 - a.1 - 1).factorial : ℝ))
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [diffDomMatrix, domMatrix, Matrix.of_apply]
  by_cases hab : a ≤ b
  · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hab).elim)]
    have hfilt :
        ∑ k : Fin (q + 1),
            (if a ≤ k then ((k.1 - a.1 : ℕ) : ℝ) * (t₁ ^ (k.1 - a.1) / ((k.1 - a.1).factorial : ℝ))
              else 0) *
            (if k ≤ b then t₂ ^ (b.1 - k.1) / ((b.1 - k.1).factorial : ℝ) else 0) =
        ∑ j ∈ Finset.range (b.1 - a.1 + 1),
            ((j : ℝ) * (t₁ ^ j / (j.factorial : ℝ))) *
              (t₂ ^ (b.1 - a.1 - j) / ((b.1 - a.1 - j).factorial : ℝ)) := by
      have h1 :
          ∑ k : Fin (q + 1),
              (if a ≤ k then ((k.1 - a.1 : ℕ) : ℝ) *
                  (t₁ ^ (k.1 - a.1) / ((k.1 - a.1).factorial : ℝ)) else 0) *
              (if k ≤ b then t₂ ^ (b.1 - k.1) / ((b.1 - k.1).factorial : ℝ) else 0) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (q + 1) ↦ a ≤ k ∧ k ≤ b),
              (((k.1 - a.1 : ℕ) : ℝ) * (t₁ ^ (k.1 - a.1) / ((k.1 - a.1).factorial : ℝ))) *
                (t₂ ^ (b.1 - k.1) / ((b.1 - k.1).factorial : ℝ)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases h1 : a ≤ k <;> by_cases h2 : k ≤ b <;> simp [h1, h2]
      rw [h1]
      symm
      refine Finset.sum_bij
        (fun (j : ℕ) (hj : j ∈ Finset.range (b.1 - a.1 + 1)) ↦
          (⟨a.1 + j, by have := Finset.mem_range.mp hj; omega⟩ : Fin (q + 1)))
        (fun j hj ↦ by
          have hj' : j ≤ b.1 - a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega)
        (fun j₁ _ j₂ _ h ↦ by simp only [Fin.mk.injEq] at h; omega)
        (fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hk
          refine ⟨k.1 - a.1, Finset.mem_range.mpr (by omega), ?_⟩
          ext; dsimp; omega)
        (fun j hj ↦ by
          have hj' : j ≤ b.1 - a.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 : a.1 + j - a.1 = j := by omega
          have h2 : b.1 - (a.1 + j) = b.1 - a.1 - j := by omega
          simp [h1, h2])
    rw [hfilt]
    cases hm : b.1 - a.1 with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
          (((j + 1 : ℕ) : ℝ) * (t₁ ^ (j + 1) / ((j + 1).factorial : ℝ))) *
            (t₂ ^ (m + 1 - (j + 1)) / ((m + 1 - (j + 1)).factorial : ℝ)) =
          t₁ * ((t₁ ^ j * t₂ ^ (m - j) * (m.choose j : ℝ)) / (m.factorial : ℝ)) := by
        have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub, Nat.factorial_succ, pow_succ']
        have hc : (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) =
            (m.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
        have hf1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hf2 : ((m - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        push_cast
        field_simp [hj1, hf1, hf2, hfm]
        linear_combination -(t₁ * (t₁ ^ j * t₂ ^ (m - j))) * hc
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_div, ← add_pow]
  · rw [ite_eq_right_iff.mpr (fun hc ↦ (hab hc).elim)]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases h1 : a ≤ k
    · have h2 : ¬ k ≤ b := fun h2 ↦ hab (h1.trans h2)
      simp [h1, h2]
    · simp [h1]

private theorem domMatrix_mul_diffDomMatrix_mul_domMatrix (q : ℕ) (t₁ t₂ t₃ : ℝ) :
    (domMatrix q t₁ * (diffDomMatrix q t₂ * domMatrix q t₃)) 0 (Fin.last q) =
      if q = 0 then 0 else t₂ * ((t₁ + t₂ + t₃) ^ (q - 1) / ((q - 1).factorial : ℝ)) := by
  rw [Matrix.mul_apply]
  cases q with
  | zero =>
    simp [diffDomMatrix_mul_domMatrix]
  | succ q =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hterm (k : Fin (q + 2)) :
        domMatrix (q + 1) t₁ 0 k *
          (diffDomMatrix (q + 1) t₂ * domMatrix (q + 1) t₃) k (Fin.last (q + 1)) =
        if k.1 = q + 1 then 0 else
          t₂ * ((t₁ ^ k.1 / (k.1.factorial : ℝ)) *
            ((t₂ + t₃) ^ (q - k.1) / ((q - k.1).factorial : ℝ))) := by
      rw [diffDomMatrix_mul_domMatrix]
      simp only [domMatrix, Matrix.of_apply, Fin.zero_le, Fin.le_last, ↓reduceIte, Fin.val_zero,
        Nat.sub_zero, Fin.val_last]
      by_cases hk : k.1 = q + 1
      · simp [hk]
      · have hne : q + 1 - k.1 ≠ 0 := by omega
        have hsub : q + 1 - k.1 - 1 = q - k.1 := by omega
        simp only [hk, hne, ↓reduceIte, hsub]
        ring
    simp_rw [hterm]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, ↓reduceIte, add_zero]
    have hlt (k : Fin (q + 1)) : k.castSucc.1 ≠ q + 1 := by
      simp only [Fin.val_castSucc]; omega
    have hterm' (k : Fin (q + 1)) :
        (if k.castSucc.1 = q + 1 then (0 : ℝ) else
          t₂ * ((t₁ ^ k.castSucc.1 / (k.castSucc.1.factorial : ℝ)) *
            ((t₂ + t₃) ^ (q - k.castSucc.1) / ((q - k.castSucc.1).factorial : ℝ)))) =
        t₂ * ((t₁ ^ k.1 * (t₂ + t₃) ^ (q - k.1) * (q.choose k.1 : ℝ)) / (q.factorial : ℝ)) := by
      rw [ite_eq_right_iff.mpr (fun hc ↦ (hlt k hc).elim)]
      simp only [Fin.val_castSucc]
      have hk : k.1 ≤ q := Nat.le_of_lt_succ k.2
      have hc : (q.choose k.1 : ℝ) * (k.1.factorial : ℝ) * ((q - k.1).factorial : ℝ) =
          (q.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have hf1 : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((q - k.1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfq : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hf1, hf2, hfq]
      linear_combination -(t₂ * (t₁ ^ k.1 * (t₂ + t₃) ^ (q - k.1))) * hc
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm' k), ← Finset.mul_sum, ← Finset.sum_div,
      Fin.sum_univ_eq_sum_range (fun j ↦ t₁ ^ j * (t₂ + t₃) ^ (q - j) * (q.choose j : ℝ)) (q + 1),
      ← add_pow, add_assoc]

private theorem norm_matrix_mul_le {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} {RA RB : Matrix n n ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ RA i j) (hB : ∀ i j, ‖B i j‖ ≤ RB i j) (i j : n) :
    ‖(A * B) i j‖ ≤ (RA * RB) i j := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))

private theorem norm_matrix_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {R : Matrix n n ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ R i j)
    (hR1 : ∀ i j, ‖(1 : Matrix n n ℂ) i j‖ ≤ (1 : Matrix n n ℝ) i j) :
    ∀ (k : ℕ) (i j : n), ‖(A ^ k) i j‖ ≤ (R ^ k) i j
  | 0, i, j => by simpa using hR1 i j
  | k + 1, i, j => by
    rw [pow_succ, pow_succ]
    exact norm_matrix_mul_le (norm_matrix_pow_le hA hR1 k) hA i j

private theorem matrix_pow_sub_pow {R : Type*} [Ring R] (A B : R) :
    ∀ K : ℕ, A ^ K - B ^ K = ∑ r ∈ Finset.range K, A ^ r * (A - B) * B ^ (K - 1 - r)
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have htel : A ^ (K + 1) - B ^ (K + 1) = (A ^ K - B ^ K) * B + A ^ K * (A - B) := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [htel, matrix_pow_sub_pow A B K, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr' : r < K := Finset.mem_range.mp hr
    have hsub : K - r = (K - 1 - r) + 1 := by omega
    rw [hsub, pow_succ, mul_assoc]

/-- **Sharp unconditional divided-difference approximation error bound** (strengthening and
repairing Appendix B Eq. (42) and Section 3.4 Eq. (28)):
for every `K ≥ 1`, `τ : ℝ`, `ΔE : ℝ`, and real sequence `x_0, ..., x_q` with
`|x_{j+1} - x_j| ≤ ΔE` for all `j`,
`‖e^{-i τ [x_0, ..., x_q]} - \hat{e}_K^{-i τ [x_0, ..., x_q]}‖ ≤
(|τ|^q / q!) · (q / 6) · (τ ΔE / (2 K))^2`. -/
theorem norm_expDividedDiff_sub_approx_le {K : ℕ} (hK : 0 < K) (τ : ℝ) {q : ℕ}
    {x : Fin (q + 1) → ℝ} {ΔE : ℝ}
    (hstep : ∀ j : Fin q, |x j.succ - x j.castSucc| ≤ ΔE) :
    ‖expDividedDiff τ x - expDividedDiffApprox K τ x‖ ≤
      |τ| ^ q / (q.factorial : ℝ) * ((q : ℝ) / 6 * (τ * ΔE / (2 * K)) ^ 2) := by
  set δ : ℝ := τ / K
  set M₁ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
    NormedSpace.exp ((-Complex.I * (δ : ℂ)) • bidiagMatrix x)
  set M₂ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := phaseApproxMatrix δ x
  set C : ℝ := (δ * ΔE / 2) ^ 2 / 6
  have hC_nonneg : 0 ≤ C := by positivity
  have hK0 : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hM1_pow : expDividedDiff τ x = (M₁ ^ K) 0 (Fin.last q) := by
    have hexp_mul : ∀ n : ℕ,
        NormedSpace.exp (((n : ℂ) * (-Complex.I * (δ : ℂ))) • bidiagMatrix x) = M₁ ^ n := by
      intro n
      induction n with
      | zero => simp [NormedSpace.exp_zero]
      | succ n ih =>
        have hadd : (((n + 1 : ℕ) : ℂ) * (-Complex.I * (δ : ℂ))) • bidiagMatrix x =
            (((n : ℂ) * (-Complex.I * (δ : ℂ))) • bidiagMatrix x) +
              ((-Complex.I * (δ : ℂ)) • bidiagMatrix x) := by
          rw [← add_smul]; congr 1; push_cast; ring
        have hcomm : Commute (((n : ℂ) * (-Complex.I * (δ : ℂ))) • bidiagMatrix x)
            ((-Complex.I * (δ : ℂ)) • bidiagMatrix x) :=
          (Commute.refl (bidiagMatrix x)).smul_left _ |>.smul_right _
        rw [hadd, Matrix.exp_add_of_commute _ _ hcomm, ih, pow_succ]
    have hpow : NormedSpace.exp ((-Complex.I * (τ : ℂ)) • bidiagMatrix x) = M₁ ^ K := by
      have hsc : (-Complex.I * (τ : ℂ)) = (K : ℂ) * (-Complex.I * (δ : ℂ)) := by
        dsimp only [δ]; push_cast; field_simp [hK0]
      rw [hsc]
      exact hexp_mul K
    rw [← exp_bidiagMatrix_top_right, hpow]
  have hM2_pow : expDividedDiffApprox K τ x = (M₂ ^ K) 0 (Fin.last q) :=
    expDividedDiffApprox_eq_pow_apply K τ x
  rw [hM1_pow, hM2_pow, ← Matrix.sub_apply, matrix_pow_sub_pow M₁ M₂ K]
  -- Entrywise domination of M₁, M₂ by domMatrix q |δ| and (M₁ - M₂) by C • diffDomMatrix q |δ|
  have hM1_le : ∀ a b : Fin (q + 1), ‖M₁ a b‖ ≤ domMatrix q |δ| a b := by
    intro a b
    simp only [domMatrix, Matrix.of_apply]
    by_cases hab : a ≤ b
    · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hab).elim)]
      dsimp only [M₁]
      rw [exp_bidiagMatrix_apply_eq_expDividedDiff δ x hab]
      exact norm_expDividedDiff_le δ (subSlice x a b hab)
    · rw [ite_eq_right_iff.mpr (fun hc ↦ (hab hc).elim)]
      dsimp only [M₁]
      rw [exp_bidiagMatrix_apply_eq_zero_of_lt δ x (lt_of_not_ge hab), norm_zero]
  have hM2_le : ∀ a b : Fin (q + 1), ‖M₂ a b‖ ≤ domMatrix q |δ| a b := by
    intro a b
    simp only [domMatrix, Matrix.of_apply]
    by_cases hab : a ≤ b
    · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hab).elim)]
      dsimp only [M₂]
      rw [phaseApproxMatrix_apply_of_le δ x hab, norm_mul, norm_div, norm_pow, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have : -Complex.I * (δ : ℂ) * (nodeMean (subSlice x a b hab) : ℂ) =
          ((-(δ * nodeMean (subSlice x a b hab)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
    · rw [ite_eq_right_iff.mpr (fun hc ↦ (hab hc).elim)]
      dsimp only [M₂]
      rw [phaseApproxMatrix_apply_of_lt δ x (lt_of_not_ge hab), norm_zero]
  have hdiff_le : ∀ a b : Fin (q + 1), ‖(M₁ - M₂) a b‖ ≤ (C • diffDomMatrix q |δ|) a b := by
    intro a b
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [diffDomMatrix, Matrix.of_apply]
    by_cases hab : a ≤ b
    · rw [ite_eq_left_iff.mpr (fun hc ↦ (hc hab).elim)]
      dsimp only [M₁, M₂]
      rw [exp_bidiagMatrix_apply_eq_expDividedDiff δ x hab,
        phaseApproxMatrix_apply_of_le δ x hab]
      have hsub_step : ∀ j : Fin (b.1 - a.1),
          |subSlice x a b hab j.succ - subSlice x a b hab j.castSucc| ≤ ΔE := by
        intro j
        have hlt : a.1 + j.1 < q := by omega
        have heq : subSlice x a b hab j.succ - subSlice x a b hab j.castSucc =
            x (⟨a.1 + j.1, hlt⟩ : Fin q).succ - x (⟨a.1 + j.1, hlt⟩ : Fin q).castSucc := by
          simp only [subSlice_apply, Fin.val_succ, Fin.val_castSucc]
          congr 2
        rw [heq]
        exact hstep ⟨a.1 + j.1, hlt⟩
      refine (norm_expDividedDiff_sub_phase_step_le δ hsub_step).trans_eq ?_
      dsimp only [C]; ring
    · rw [ite_eq_right_iff.mpr (fun hc ↦ (hab hc).elim), mul_zero]
      dsimp only [M₁, M₂]
      rw [exp_bidiagMatrix_apply_eq_zero_of_lt δ x (lt_of_not_ge hab),
        phaseApproxMatrix_apply_of_lt δ x (lt_of_not_ge hab), sub_self, norm_zero]
  have hR1 : ∀ a b : Fin (q + 1),
      ‖(1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) a b‖ ≤
        (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [Matrix.one_apply_ne hab]
  have hsum_apply :
      (∑ r ∈ Finset.range K, M₁ ^ r * (M₁ - M₂) * M₂ ^ (K - 1 - r)) 0 (Fin.last q) =
      ∑ r ∈ Finset.range K, (M₁ ^ r * ((M₁ - M₂) * M₂ ^ (K - 1 - r))) 0 (Fin.last q) := by
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mul_assoc]
  rw [hsum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le (r : ℕ) (hr : r ∈ Finset.range K) :
      ‖(M₁ ^ r * ((M₁ - M₂) * M₂ ^ (K - 1 - r))) 0 (Fin.last q)‖ ≤
      C * (if q = 0 then 0 else |δ| * (|τ| ^ (q - 1) / ((q - 1).factorial : ℝ))) := by
    have hr' : r < K := Finset.mem_range.mp hr
    have hM1r := norm_matrix_pow_le hM1_le hR1 r
    have hM2r := norm_matrix_pow_le hM2_le hR1 (K - 1 - r)
    rw [domMatrix_pow] at hM1r hM2r
    have hright : ∀ a b : Fin (q + 1),
        ‖((M₁ - M₂) * M₂ ^ (K - 1 - r)) a b‖ ≤
          ((C • diffDomMatrix q |δ|) * domMatrix q (((K - 1 - r : ℕ) : ℝ) * |δ|)) a b :=
      fun a b ↦ norm_matrix_mul_le hdiff_le hM2r a b
    have hfull := norm_matrix_mul_le hM1r hright 0 (Fin.last q)
    refine hfull.trans_eq ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      domMatrix_mul_diffDomMatrix_mul_domMatrix]
    have hsum_t : (r : ℝ) * |δ| + |δ| + ((K - 1 - r : ℕ) : ℝ) * |δ| = |τ| := by
      have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
      have hnat : (r : ℝ) + 1 + ((K - 1 - r : ℕ) : ℝ) = (K : ℝ) := by
        exact_mod_cast (show r + 1 + (K - 1 - r) = K by omega)
      calc
        (r : ℝ) * |δ| + |δ| + ((K - 1 - r : ℕ) : ℝ) * |δ|
          = ((r : ℝ) + 1 + ((K - 1 - r : ℕ) : ℝ)) * |δ| := by ring
        _ = (K : ℝ) * |τ / K| := by rw [hnat]
        _ = |τ| := by rw [abs_div, abs_of_pos hKpos]; field_simp [hKpos.ne']
    rw [hsum_t]
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  cases q with
  | zero =>
    simp
  | succ q =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hKδ : (K : ℝ) * |δ| = |τ| := by
      dsimp only [δ]; rw [abs_div, abs_of_pos hKpos]; field_simp [hKpos.ne']
    have hfac : ((q + 1).factorial : ℝ) = ((q + 1 : ℕ) : ℝ) * (q.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    have hqf : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    refine le_of_eq ?_
    calc
      (K : ℝ) * (C * (|δ| * (|τ| ^ q / (q.factorial : ℝ))))
        = C * (((K : ℝ) * |δ|) * |τ| ^ q / (q.factorial : ℝ)) := by ring
      _ = C * (|τ| ^ (q + 1) / (q.factorial : ℝ)) := by rw [hKδ, pow_succ']
      _ = |τ| ^ (q + 1) / ((q + 1).factorial : ℝ) *
            (((q + 1 : ℕ) : ℝ) / 6 * (τ * ΔE / (2 * K)) ^ 2) := by
          rw [hfac]
          dsimp only [C, δ]
          field_simp [hq1, hqf, hKpos.ne']

/-! ### Counterexamples for intermediate Appendix B statements (`## Formalization Notes`) -/

private theorem sin_ge_taylor3 {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u :=
    fun u _ ↦ Real.one_sub_sq_div_two_le_cos (x := u)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t _
    have hd1 := Real.hasDerivAt_sin t
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) t :=
        (hasDerivAt_pow 3 t).div_const 6
      have heq : (1 : ℝ) - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 = 1 - t ^ 2 / 2 := by norm_num; ring
      rw [← heq]
      exact (hasDerivAt_id t).sub hp
    exact hd1.sub hd2
  have hmono : MonotoneOn (fun s : ℝ ↦ Real.sin s - (s - s ^ 3 / 6)) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [h1 t (interior_subset ht).1])
  have h0 := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] at h0
  linarith

private theorem sin_le_taylor5 {x : ℝ} (hx0 : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h3 : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
    intro u hu
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s)
          (Real.sin t - (t - t ^ 3 / 6)) t := by
      intro t _
      have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) (((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      have hp4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24) t :=
        (hasDerivAt_pow 4 t).div_const 24
      have heq : (0 : ℝ) - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 +
          ((4 : ℕ) : ℝ) * t ^ (4 - 1) / 24 - (-Real.sin t) = Real.sin t - (t - t ^ 3 / 6) := by
        norm_num; ring
      rw [← heq]
      exact (((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).sub (Real.hasDerivAt_cos t)
    have hmono : MonotoneOn (fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - Real.cos s) (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hderiv t (interior_subset ht)).deriv]
          linarith [sin_ge_taylor3 (interior_subset ht).1])
    have h0 := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
      zero_div, sub_zero, add_zero, sub_self] at h0
    linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t _
    have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6) t :=
      (hasDerivAt_pow 3 t).div_const 6
    have hp5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 120) (((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120) t :=
      (hasDerivAt_pow 5 t).div_const 120
    have heq : (1 : ℝ) - ((3 : ℕ) : ℝ) * t ^ (3 - 1) / 6 +
        ((5 : ℕ) : ℝ) * t ^ (5 - 1) / 120 - Real.cos t =
        1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t := by
      norm_num; ring
    rw [← heq]
    exact (((hasDerivAt_id t).sub hp3).add hp5).sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn (fun s : ℝ ↦ s - s ^ 3 / 6 + s ^ 5 / 120 - Real.sin s) (Set.Icc 0 x) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [h3 t (interior_subset ht).1])
  have h0 := hmono (Set.left_mem_Icc.mpr hx0) (Set.right_mem_Icc.mpr hx0) hx0
  simp only [Real.sin_zero, zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 5 ≠ 0),
    zero_div, sub_zero, add_zero] at h0
  linarith

/-- **Counterexample to the `1/K^4` exponent in Section 3.1 Eq. (5) and Eq. `eq:bigApprox`**:
for `q = 1`, `K = 4` (`κ = 2`), `Δt = 1`, `ΔE = 1`, and `x = (0, 1)`, the actual error strictly
exceeds `(Δt^1 / 1!) (Δt ΔE / (2 K^2))^2 = 1 / 1024`. -/
theorem counterexample_eq_5_28_k_fourth :
    let K : ℕ := 4
    let τ : ℝ := 1
    let ΔE : ℝ := 1
    let x : Fin 2 → ℝ := fun j ↦ (j.1 : ℝ) * ΔE
    (∀ j : Fin 1, |x j.succ - x j.castSucc| ≤ ΔE) ∧
      |τ| ^ 1 / ((1 : ℕ).factorial : ℝ) * (τ * ΔE / (2 * (K : ℝ) ^ 2)) ^ 2 <
        ‖expDividedDiff τ x - expDividedDiffApprox K τ x‖ := by
  have hstep : ∀ j : Fin 1, |(((j.succ.1 : ℝ) * 1) - ((j.castSucc.1 : ℝ) * 1))| ≤ 1 := by
    intro j; fin_cases j; norm_num
  refine ⟨hstep, ?_⟩
  have hsin1_pos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin8_pos : 0 < Real.sin (1 / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hex := expDividedDiff_arithProg (1 : ℝ) (ΔE := 1) one_ne_zero 1
  have hap := expDividedDiffApprox_arithProg (K := 4) (by norm_num) 1 1 (by
    norm_num; exact hsin8_pos.ne') 1
  have hdiff : expDividedDiff 1 (fun j : Fin 2 ↦ (j.1 : ℝ) * 1) -
      expDividedDiffApprox 4 1 (fun j : Fin 2 ↦ (j.1 : ℝ) * 1) =
      (-2 * Complex.I * Complex.exp (-Complex.I * 1 * 1 / 2)) *
        ((Real.sin (1 / 2) : ℂ) * (1 - (1 / 8 : ℝ) / (Real.sin (1 / 8) : ℝ))) := by
    rw [hex, hap]
    have h8 : (1 : ℝ) * 1 / (2 * (4 : ℕ)) = 1 / 8 := by norm_num
    have h2 : (1 : ℝ) * 1 / 2 = 1 / 2 := by norm_num
    rw [h8, h2]
    push_cast
    ring
  have hnorm : ‖expDividedDiff 1 (fun j : Fin 2 ↦ (j.1 : ℝ) * 1) -
      expDividedDiffApprox 4 1 (fun j : Fin 2 ↦ (j.1 : ℝ) * 1)‖ =
      2 * Real.sin (1 / 2) * ((1 / 8) / Real.sin (1 / 8) - 1) := by
    rw [hdiff, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hexp1 : ‖Complex.exp (-Complex.I * 1 * 1 / 2)‖ = 1 := by
      have : -Complex.I * (1 : ℂ) * 1 / 2 = (((-1 / 2 : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsin1_pos.le]
    have hsub_cast : (1 : ℂ) - ((1 / 8 : ℝ) : ℂ) / ((Real.sin (1 / 8) : ℝ) : ℂ) =
        (((1 - (1 / 8 : ℝ) / Real.sin (1 / 8) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hsub_cast, Complex.norm_real]
    have hlt : Real.sin (1 / 8) < 1 / 8 := Real.sin_lt (by norm_num)
    have hgt1 : 1 < (1 / 8 : ℝ) / Real.sin (1 / 8) := (one_lt_div hsin8_pos).mpr hlt
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  rw [hnorm]
  have hsin8_le : Real.sin (1 / 8) ≤ 1 / 8 - (1 / 8) ^ 3 / 6 + (1 / 8) ^ 5 / 120 :=
    sin_le_taylor5 (by norm_num)
  have hsin2_ge : (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 ≤ Real.sin (1 / 2) :=
    sin_ge_taylor3 (by norm_num)
  have hratio : (1 / 8 : ℝ) / Real.sin (1 / 8) - 1 ≥ 1 / 400 := by
    rw [ge_iff_le, le_sub_iff_add_le, le_div_iff₀ hsin8_pos]
    nlinarith
  have h2sin : 2 * Real.sin (1 / 2) ≥ 9 / 10 := by linarith
  have hrhs : |(1 : ℝ)| ^ 1 / ((1 : ℕ).factorial : ℝ) *
      ((1 : ℝ) * 1 / (2 * ((4 : ℕ) : ℝ) ^ 2)) ^ 2 = 1 / 1024 := by norm_num
  rw [hrhs]
  nlinarith

/-- **Counterexample to the `q`-independent bound in Appendix B Eq. (42)** (line 637):
for `q = 8`, `K = 2` (`κ = 1`), `Δt = 1`, `ΔE = 2 / 5` (`θ = Δt ΔE / (2 K) = 1 / 10`),
both `1 - (sin θ / θ)^8 > θ^2` and the full divided-difference error
`‖e^{-i Δt [0, ..., 8 ΔE]} - \hat{e}_2^{-i Δt [0, ..., 8 ΔE]}‖ > (Δt^8 / 8!) (Δt ΔE / (2 K))^2`. -/
theorem counterexample_eq_42_q_independent :
    let K : ℕ := 2
    let τ : ℝ := 1
    let ΔE : ℝ := 2 / 5
    let θ : ℝ := τ * ΔE / (2 * K)
    let x : Fin 9 → ℝ := fun j ↦ (j.1 : ℝ) * ΔE
    (∀ j : Fin 8, |x j.succ - x j.castSucc| ≤ ΔE) ∧
      θ ^ 2 < 1 - (Real.sin θ / θ) ^ 8 ∧
      |τ| ^ 8 / ((8 : ℕ).factorial : ℝ) * θ ^ 2 <
        ‖expDividedDiff τ x - expDividedDiffApprox K τ x‖ := by
  have hstep : ∀ j : Fin 8, |(((j.succ.1 : ℝ) * (2 / 5)) - ((j.castSucc.1 : ℝ) * (2 / 5)))| ≤
      2 / 5 := by
    intro j
    have : ((j.succ.1 : ℝ) * (2 / 5)) - ((j.castSucc.1 : ℝ) * (2 / 5)) = 2 / 5 := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    rw [this]; norm_num
  have hθ : (1 : ℝ) * (2 / 5) / (2 * (2 : ℕ)) = 1 / 10 := by norm_num
  have hsin_pos : 0 < Real.sin (1 / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin2_pos : 0 < Real.sin (1 / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hsin_le : Real.sin (1 / 10) ≤ 1 / 10 - (1 / 10) ^ 3 / 6 + (1 / 10) ^ 5 / 120 :=
    sin_le_taylor5 (by norm_num)
  have hsinc_le : Real.sin (1 / 10) / (1 / 10) ≤ 1198001 / 1200000 := by
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hsinc_nonneg : 0 ≤ Real.sin (1 / 10) / (1 / 10) := by positivity
  have hpow8_le : (Real.sin (1 / 10) / (1 / 10)) ^ 8 ≤ (1198001 / 1200000 : ℝ) ^ 8 :=
    pow_le_pow_left₀ hsinc_nonneg hsinc_le 8
  have hnum : (1198001 / 1200000 : ℝ) ^ 8 < 987 / 1000 := by norm_num
  have hineq1 : (1 / 10 : ℝ) ^ 2 < 1 - (Real.sin (1 / 10) / (1 / 10)) ^ 8 := by linarith
  refine ⟨hstep, by simpa only [hθ] using hineq1, ?_⟩
  -- Compute exact norm of error using Eqs. (38)–(40)
  have hratio := expDividedDiff_div_approx_arithProg (K := 2) (by norm_num)
    (τ := 1) (ΔE := 2 / 5) one_ne_zero (by norm_num)
    (by norm_num; exact hsin2_pos.ne') (by norm_num; exact hsin_pos.ne') 8
  have hap := expDividedDiffApprox_arithProg (K := 2) (by norm_num) 1 (2 / 5)
    (by norm_num; exact hsin_pos.ne') 8
  have hap_ne : expDividedDiffApprox 2 1 (fun j : Fin 9 ↦ (j.1 : ℝ) * (2 / 5)) ≠ 0 := by
    rw [hap]
    refine div_ne_zero (pow_ne_zero 8 ?_) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 8))
    have h2 : (1 : ℝ) * (2 / 5) / 2 = 1 / 5 := by norm_num
    have h10 : (1 : ℝ) * (2 / 5) / (2 * (2 : ℕ)) = 1 / 10 := by norm_num
    rw [h2, h10]
    refine mul_ne_zero (div_ne_zero ?_ ?_) (Complex.ofReal_ne_zero.mpr hsin2_pos.ne')
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)
        one_ne_zero) (Complex.exp_ne_zero _)
    · exact mul_ne_zero (mul_ne_zero two_ne_zero (by norm_num))
        (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  have hfact : expDividedDiff 1 (fun j : Fin 9 ↦ (j.1 : ℝ) * (2 / 5)) -
      expDividedDiffApprox 2 1 (fun j : Fin 9 ↦ (j.1 : ℝ) * (2 / 5)) =
      expDividedDiffApprox 2 1 (fun j : Fin 9 ↦ (j.1 : ℝ) * (2 / 5)) *
        (((Real.sin (1 / 10) / (1 / 10) : ℝ) : ℂ) ^ 8 - 1) := by
    rw [hθ] at hratio
    have hmul := (div_eq_iff hap_ne).mp hratio
    rw [hmul]; ring
  have hnorm_ap : ‖expDividedDiffApprox 2 1 (fun j : Fin 9 ↦ (j.1 : ℝ) * (2 / 5))‖ =
      (Real.cos (1 / 10)) ^ 8 / ((8 : ℕ).factorial : ℝ) := by
    rw [hap, norm_div, norm_pow, Complex.norm_natCast]
    congr 2
    have h2 : (1 : ℝ) * (2 / 5) / 2 = 1 / 5 := by norm_num
    have h10 : (1 : ℝ) * (2 / 5) / (2 * (2 : ℕ)) = 1 / 10 := by norm_num
    rw [h2, h10]
    have hsin_dbl : Real.sin (1 / 5) = 2 * Real.sin (1 / 10) * Real.cos (1 / 10) := by
      have : (1 / 5 : ℝ) = 2 * (1 / 10) := by norm_num
      rw [this, Real.sin_two_mul]
    simp only [Complex.ofReal_one]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_I, norm_one, mul_one, mul_one]
    have hexp1 : ‖Complex.exp (-Complex.I * 1 * (2 / 5 : ℝ) / 2)‖ = 1 := by
      have : -Complex.I * (1 : ℂ) * ((2 / 5 : ℝ) : ℂ) / 2 =
          ((-(1 / 5) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hcos_pos : 0 < Real.cos (1 / 10) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    rw [hexp1, mul_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsin_pos.le,
      Real.norm_of_nonneg hsin2_pos.le, hsin_dbl]
    field_simp [hsin_pos.ne']
    ring
  rw [hfact, norm_mul, hnorm_ap]
  have hsub_cast : (((Real.sin (1 / 10) / (1 / 10) : ℝ) : ℂ) ^ 8 - 1) =
      ((((Real.sin (1 / 10) / (1 / 10)) ^ 8 - 1 : ℝ) : ℂ)) := by push_cast; rfl
  have hneg : (Real.sin (1 / 10) / (1 / 10)) ^ 8 - 1 < 0 := by linarith
  rw [hsub_cast, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hneg]
  have hcos_ge : (995 / 1000 : ℝ) ≤ Real.cos (1 / 10) := by
    have := Real.one_sub_sq_div_two_le_cos (x := 1 / 10)
    linarith
  have hcos8 : (995 / 1000 : ℝ) ^ 8 ≤ Real.cos (1 / 10) ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hcos_ge 8
  have hcos8_num : (96 / 100 : ℝ) ≤ (995 / 1000 : ℝ) ^ 8 := by norm_num
  have hfac_pos : (0 : ℝ) < ((8 : ℕ).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 8)
  have hθ_eq : ((1 : ℝ) * (2 / 5) / (2 * ((2 : ℕ) : ℝ))) ^ 2 = 1 / 100 := by norm_num
  rw [hθ_eq]
  have h1 : (1 : ℝ) / 100 < (96 / 100) * (13 / 1000) := by norm_num
  have h2 : (96 / 100 : ℝ) * (13 / 1000) ≤ Real.cos (1 / 10) ^ 8 *
      -((Real.sin (1 / 10) / (1 / 10)) ^ 8 - 1) := by
    nlinarith
  have h3 : |(1 : ℝ)| ^ 8 / ((8 : ℕ).factorial : ℝ) * (1 / 100) =
      (1 / 100 : ℝ) / ((8 : ℕ).factorial : ℝ) := by norm_num
  rw [h3, div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right (lt_of_lt_of_le h1 h2) hfac_pos

/-- **Counterexample to the middle inequality direction in Appendix B Eq. (41)** (line 624):
since `0 < sin θ < θ` for `0 < θ < π`, replacing `sin θ` by `θ` in the denominator reverses
the inequality (`1 / sin θ > 1 / θ`, not `≤`). -/
theorem counterexample_eq_41_middle_step :
    let θ : ℝ := 1 / 2
    0 < Real.sin θ ∧ θ⁻¹ < (Real.sin θ)⁻¹ := by
  have hpos : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have hlt : Real.sin (1 / 2) < 1 / 2 := Real.sin_lt (by norm_num)
  exact ⟨hpos, (inv_lt_inv₀ (by norm_num) hpos).mpr hlt⟩

/-- **Resonance counterexample to the Appendix B variance-maximization claim** (lines 598–606):
for `q = 1`, `K = 2`, `Δt = 1`, `ΔE = 2 π`, the arithmetic progression `x_ap = (0, 2 π)` has
exact error `0` (since `sin π = 0`), whereas `x = (0, π)` satisfies `|x 1 - x 0| = π ≤ 2 π`
and has strictly positive approximation error `√2 / 2 - 2 / π > 0`. -/
theorem counterexample_arithProg_not_maximizer :
    let K : ℕ := 2
    let τ : ℝ := 1
    let ΔE : ℝ := 2 * Real.pi
    let xAP : Fin 2 → ℝ := fun j ↦ (j.1 : ℝ) * ΔE
    let xAlt : Fin 2 → ℝ := ![0, Real.pi]
    (∀ j : Fin 1, |xAlt j.succ - xAlt j.castSucc| ≤ ΔE) ∧
      ‖expDividedDiff τ xAP - expDividedDiffApprox K τ xAP‖ = 0 ∧
      0 < ‖expDividedDiff τ xAlt - expDividedDiffApprox K τ xAlt‖ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hstep : ∀ j : Fin 1, |((![0, Real.pi] : Fin 2 → ℝ) j.succ) -
      ((![0, Real.pi] : Fin 2 → ℝ) j.castSucc)| ≤ 2 * Real.pi := by
    intro j; fin_cases j
    change |Real.pi - 0| ≤ 2 * Real.pi
    rw [sub_zero, abs_of_pos hpi_pos]
    linarith
  -- Error on arithmetic progression (0, 2π) is identically 0
  have hap0 : ‖expDividedDiff 1 (fun j : Fin 2 ↦ (j.1 : ℝ) * (2 * Real.pi)) -
      expDividedDiffApprox 2 1 (fun j : Fin 2 ↦ (j.1 : ℝ) * (2 * Real.pi))‖ = 0 := by
    have h1 : (1 : ℝ) * (2 * Real.pi) / 2 = Real.pi := by ring
    have h2 : (1 : ℝ) * (2 * Real.pi) / (2 * (2 : ℕ)) = Real.pi / 2 := by push_cast; ring
    have hsinK : Real.sin ((1 : ℝ) * (2 * Real.pi) / (2 * (2 : ℕ))) ≠ 0 := by
      rw [h2, Real.sin_pi_div_two]; exact one_ne_zero
    rw [expDividedDiff_arithProg 1 (by positivity) 1,
      expDividedDiffApprox_arithProg (by norm_num) 1 (2 * Real.pi) hsinK 1,
      h1, Real.sin_pi]
    simp
  -- Error on xAlt = ![0, π] is strictly positive
  have halt_eq : (![0, Real.pi] : Fin 2 → ℝ) = fun j : Fin 2 ↦ (j.1 : ℝ) * Real.pi := by
    ext j; fin_cases j <;> simp
  have halt_pos : 0 < ‖expDividedDiff 1 (![0, Real.pi] : Fin 2 → ℝ) -
      expDividedDiffApprox 2 1 (![0, Real.pi] : Fin 2 → ℝ)‖ := by
    rw [halt_eq]
    have h1 : (1 : ℝ) * Real.pi / 2 = Real.pi / 2 := by ring
    have h2 : (1 : ℝ) * Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 := by push_cast; ring
    have hsin4_pos : 0 < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]; positivity
    rw [expDividedDiff_arithProg 1 hpi_pos.ne' 1,
      expDividedDiffApprox_arithProg (by norm_num) 1 Real.pi (by rw [h2]; exact hsin4_pos.ne') 1,
      h1, h2, Real.sin_pi_div_two, Real.sin_pi_div_four]
    have hdiff :
        (-2 * Complex.I * Complex.exp (-Complex.I * 1 * (Real.pi : ℂ) / 2) / (Real.pi : ℂ) *
            (1 : ℂ)) ^ 1 / ((1 : ℕ).factorial : ℂ) -
        (-2 * Complex.I * 1 * Complex.exp (-Complex.I * 1 * (Real.pi : ℂ) / 2) /
            (2 * ((2 : ℕ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (1 : ℂ)) ^ 1 /
            ((1 : ℕ).factorial : ℂ) =
        (-Complex.I * Complex.exp (-Complex.I * 1 * (Real.pi : ℂ) / 2)) *
          (((2 / Real.pi - 1 / Real.sqrt 2 : ℝ) : ℂ)) := by
      have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi_pos.ne'
      push_cast
      field_simp [hsq, hpic]
      ring
    simp only [Complex.ofReal_one]
    rw [hdiff, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hexp1 : ‖Complex.exp (-Complex.I * 1 * (Real.pi : ℂ) / 2)‖ = 1 := by
      have : -Complex.I * (1 : ℂ) * (Real.pi : ℂ) / 2 =
          ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hlt : 2 / Real.pi < 1 / Real.sqrt 2 := by
      have h3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h2_lt : 2 / Real.pi < 2 / 3 := by
        rw [div_lt_div_iff₀ hpi_pos (by norm_num)]; linarith
      have hsq_lt : (2 / 3 : ℝ) < 1 / Real.sqrt 2 := by
        rw [lt_div_iff₀ (by positivity)]
        have hsq : Real.sqrt 2 < 3 / 2 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      exact h2_lt.trans hsq_lt
    exact abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  exact ⟨hstep, hap0, halt_pos⟩

end Papers.arxiv_2412_10667
