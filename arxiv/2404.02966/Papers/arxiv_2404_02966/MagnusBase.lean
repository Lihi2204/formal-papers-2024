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

public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2404_02966.Preliminaries
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Magnus Expansion: Core Definitions, Hadamard Integral, and Algebraic Degree Cancellation

This module establishes the core recursive definitions and purely algebraic identities for the
Magnus expansion of time-dependent matrix generators `A : ℝ → QubitOp n` from Appendices A and C
of `arXiv:2404.02966`:

* Iterated adjoint operators `adPow`, exact finite Taylor expansion `integral_conj_exp_taylor`,
  Hadamard series `hasSum_adPow_div_factorial_eq_integral`, and Duhamel derivative formulas
  `hasDerivAt_exp_comp_eq_integral` / `hasDerivAt_exp_neg_comp_eq_integral` (main.tex:L661).
* Degree-graded nested commutator sums `nestedCommSum` (`S_j^{(k)}`) and their composition
  identity `sum_nestedCommSum_nestedCommSum`.
* Recursive Magnus terms `magnusTerm`, derivatives `magnusDeriv` (Appendix A, Lemma 2,
  main.tex:L539–549), explicit formulas for `j = 1, 2, 3, 4`, continuity, differentiability,
  skew-adjointness, and Bernoulli convolution identity `bernoulli_conv_eq`.
* Purely algebraic degree-`D` cancellation identity `magnus_degree_slice_eq`, used in both the
  convergent Magnus ODE (Lemma 2) and the finite-order Appendix C error analysis (Theorem 1).

## Main definitions

* `Papers.arxiv_2404_02966.adPow`, `nestedCommSum`: iterated adjoint operator and degree-graded
  nested commutator sums `S_j^{(k)}`.
* `magnusTerm`, `magnusDeriv`, `truncatedMagnus`, `truncatedMagnusDeriv`, `magnusSum`,
  `magnusSumDeriv`: Magnus expansion terms, partial sums, and formal series.

## Main results

* `integral_conj_exp_taylor`, `hasSum_adPow_div_factorial_eq_integral`: finite Taylor and Hadamard
  expansions of the Duhamel conjugation integral.
* `magnusDeriv_one`, `magnusDeriv_two`, `magnusDeriv_three`, `magnusDeriv_four`: explicit
  derivatives (Appendix A, main.tex:L540–543).
* `magnus_degree_slice_eq`: degree-graded cancellation identity underlying Lemma 2 and Appendix C.
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

/-- Characterization of `interactionUnitary` as `TauCeti.dysonSeriesLeft (interactionHam A B α)`. -/
lemma interactionUnitary_eq_dysonSeriesLeft {n : ℕ} (A B : QubitOp n) (α t : ℝ) :
    interactionUnitary A B α t = TauCeti.dysonSeriesLeft (interactionHam A B α) t := by
  have h0 : interactionUnitary A B α 0 = 1 := by
    have h := timeEvol_add_eq_mul_interactionUnitary A B α 0
    simpa [timeEvol_zero] using h.symm
  have hEq := TauCeti.eq_dysonSeriesLeft_mul (continuous_interactionHam A B α)
    (hasDerivAt_interactionUnitary A B α) t
  simpa [h0] using hEq

section AdjointAndHadamard

/-- Iterated adjoint operator `adPow X k Y = [X, [X, ..., [X, Y]...]]` (`k` nested commutators). -/
def adPow {n : ℕ} (X : QubitOp n) : ℕ → QubitOp n → QubitOp n
  | 0, Y => Y
  | k + 1, Y => ⁅X, adPow X k Y⁆

@[simp]
lemma adPow_zero {n : ℕ} (X Y : QubitOp n) : adPow X 0 Y = Y := by rfl

@[simp]
lemma adPow_succ {n : ℕ} (X Y : QubitOp n) (k : ℕ) :
    adPow X (k + 1) Y = ⁅X, adPow X k Y⁆ := by rfl

lemma adPow_one {n : ℕ} (X Y : QubitOp n) : adPow X 1 Y = ⁅X, Y⁆ := by
  rw [adPow_succ, adPow_zero]

lemma adPow_add_right {n : ℕ} (X Y₁ Y₂ : QubitOp n) (k : ℕ) :
    adPow X k (Y₁ + Y₂) = adPow X k Y₁ + adPow X k Y₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [adPow_succ, ih, Ring.lie_def, mul_add, add_mul]
    abel

lemma adPow_zero_right {n : ℕ} (X : QubitOp n) (k : ℕ) : adPow X k 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [adPow_succ, ih, Ring.lie_def]

lemma adPow_smul_right {n : ℕ} (X Y : QubitOp n) (c : ℂ) (k : ℕ) :
    adPow X k (c • Y) = c • adPow X k Y := by
  induction k with
  | zero => simp
  | succ k ih => simp [adPow_succ, ih, lie_smul_complex]

lemma adPow_real_smul_right {n : ℕ} (X Y : QubitOp n) (c : ℝ) (k : ℕ) :
    adPow X k (c • Y) = c • adPow X k Y := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact adPow_smul_right X Y (c : ℂ) k

lemma adPow_smul_left {n : ℕ} (X Y : QubitOp n) (c : ℂ) (k : ℕ) :
    adPow (c • X) k Y = c ^ k • adPow X k Y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adPow_succ, ih, smul_lie_complex, lie_smul_complex, smul_smul, pow_succ', adPow_succ]

lemma adPow_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (X : QubitOp n) (f : ι → QubitOp n)
    (k : ℕ) : adPow X k (∑ i ∈ s, f i) = ∑ i ∈ s, adPow X k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adPow_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, adPow_add_right, ih, Finset.sum_insert ha]

lemma lie_skew_of_skew {n : ℕ} {X Y : QubitOp n} (hX : star X = -X) (hY : star Y = -Y) :
    star ⁅X, Y⁆ = -⁅X, Y⁆ := by
  rw [Ring.lie_def, star_sub, star_mul, star_mul, hX, hY]
  simp only [neg_mul, mul_neg, neg_neg]
  abel

lemma adPow_skew {n : ℕ} {X Y : QubitOp n} (hX : star X = -X) (hY : star Y = -Y) (k : ℕ) :
    star (adPow X k Y) = -adPow X k Y := by
  induction k with
  | zero => simpa using hY
  | succ k ih => rw [adPow_succ]; exact lie_skew_of_skew hX ih

lemma norm_adPow_le {n : ℕ} (X Y : QubitOp n) (k : ℕ) :
    ‖adPow X k Y‖ ≤ (2 * ‖X‖) ^ k * ‖Y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adPow_succ, Ring.lie_def]
    calc ‖X * adPow X k Y - adPow X k Y * X‖
        ≤ ‖X * adPow X k Y‖ + ‖adPow X k Y * X‖ := norm_sub_le _ _
      _ ≤ ‖X‖ * ‖adPow X k Y‖ + ‖adPow X k Y‖ * ‖X‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = 2 * ‖X‖ * ‖adPow X k Y‖ := by ring
      _ ≤ 2 * ‖X‖ * ((2 * ‖X‖) ^ k * ‖Y‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * ‖X‖) ^ (k + 1) * ‖Y‖ := by rw [pow_succ']; ring

lemma continuous_adPow {n : ℕ} {f g : ℝ → QubitOp n} (hf : Continuous f) (hg : Continuous g)
    (k : ℕ) : Continuous (fun s => adPow (f s) k (g s)) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have hfun : (fun s => adPow (f s) (k + 1) (g s)) =
        fun s => f s * adPow (f s) k (g s) - adPow (f s) k (g s) * f s :=
      funext fun s => by rw [adPow_succ, Ring.lie_def]
    rw [hfun]
    exact (hf.mul ih).sub (ih.mul hf)

/-- Derivative of `x ↦ exp(x • X) * Y * exp((-x) • X)`. -/
private lemma hasDerivAt_conj_exp {n : ℕ} (X Y : QubitOp n) (x : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * Y * NormedSpace.exp ((-s) • X))
      (NormedSpace.exp (x • X) * ⁅X, Y⁆ * NormedSpace.exp ((-x) • X)) x := by
  have hL : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X))
      (NormedSpace.exp (x • X) * X) x := hasDerivAt_exp_smul_const X x
  have hR : HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • X))
      ((-X) * NormedSpace.exp ((-x) • X)) x := by
    have hfun : (fun s : ℝ => NormedSpace.exp ((-s) • X)) =
        fun s : ℝ => NormedSpace.exp (s • (-X)) := funext fun s => by rw [neg_smul, smul_neg]
    rw [hfun, show (-x) • X = x • (-X) by rw [neg_smul, smul_neg]]
    exact hasDerivAt_exp_smul_const' (-X) x
  have hprod := (hL.mul_const Y).mul hR
  refine hprod.congr_deriv ?_
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
  abel

/-- Integration-by-parts helper for Taylor remainders on `[0, 1]`:
`∫ v in 0..1, ((1 - v)^m / m!) • (∫ u in 0..v, g u) = ∫ v in 0..1, ((1 - v)^(m+1) / (m+1)!) • g v`.
-/
private lemma integral_pow_sub_integral_unit {n : ℕ} {g : ℝ → QubitOp n} (hg : Continuous g)
    (m : ℕ) :
    ∫ v in (0 : ℝ)..1, (((1 - v) ^ m / (m.factorial : ℝ)) • ∫ u in (0 : ℝ)..v, g u) =
      ∫ v in (0 : ℝ)..1, (((1 - v) ^ (m + 1) / ((m + 1).factorial : ℝ)) • g v) := by
  let G : ℝ → QubitOp n := fun v => ∫ u in (0 : ℝ)..v, g u
  have hG : ∀ v, HasDerivAt G (g v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 v)
      (hg.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 v)) hg.continuousAt
  have hGcont : Continuous G :=
    continuous_iff_continuousAt.mpr fun v => (hG v).continuousAt
  let ι : ℝ →L[ℝ] QubitOp n := (Algebra.linearMap ℝ (QubitOp n)).toContinuousLinearMap
  have hι_mul : ∀ (r : ℝ) (M : QubitOp n), ι r * M = r • M := fun r M => by
    change algebraMap ℝ (QubitOp n) r * M = r • M
    rw [Algebra.smul_def]
  let w : ℝ → ℝ := fun v => -((1 - v) ^ (m + 1) / ((m + 1).factorial : ℝ))
  have hw : ∀ v, HasDerivAt w ((1 - v) ^ m / (m.factorial : ℝ)) v := by
    intro v
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) v := by
      simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (1 - v) ^ m * (-1)) v := h1.pow (m + 1)
    have h3 : HasDerivAt w (-((((m + 1 : ℕ) : ℝ) * (1 - v) ^ m * (-1)) /
        ((m + 1).factorial : ℝ))) v := (h2.div_const _).neg
    convert h3 using 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  let Φ : ℝ → QubitOp n := fun v => ι (w v) * G v
  have hΦ : ∀ v, HasDerivAt Φ
      (((1 - v) ^ m / (m.factorial : ℝ)) • G v -
        ((1 - v) ^ (m + 1) / ((m + 1).factorial : ℝ)) • g v) v := by
    intro v
    have hιw : HasDerivAt (fun x => ι (w x)) (ι ((1 - v) ^ m / (m.factorial : ℝ))) v :=
      ι.hasFDerivAt.comp_hasDerivAt v (hw v)
    have hm := hιw.mul (hG v)
    rw [hι_mul, hι_mul] at hm
    convert hm using 1
    dsimp [w]
    rw [neg_smul, sub_eq_add_neg]
  have hi1 : IntervalIntegrable (fun v => ((1 - v) ^ m / (m.factorial : ℝ)) • G v)
      MeasureTheory.volume 0 1 :=
    ((((continuous_const.sub continuous_id).pow m).div_const _).smul hGcont).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun v => ((1 - v) ^ (m + 1) / ((m + 1).factorial : ℝ)) • g v)
      MeasureTheory.volume 0 1 :=
    ((((continuous_const.sub continuous_id).pow (m + 1)).div_const _).smul hg).intervalIntegrable
      0 1
  have hftc : ∫ v in (0 : ℝ)..1,
      (((1 - v) ^ m / (m.factorial : ℝ)) • G v -
        ((1 - v) ^ (m + 1) / ((m + 1).factorial : ℝ)) • g v) = Φ 1 - Φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hΦ v) (hi1.sub hi2)
  have hΦ1 : Φ 1 = 0 := by simp [Φ, w]
  have hΦ0 : Φ 0 = 0 := by simp [Φ, G]
  rw [hΦ1, hΦ0, sub_zero, intervalIntegral.integral_sub hi1 hi2] at hftc
  exact sub_eq_zero.mp hftc

/-- Exact finite Taylor expansion of the Duhamel conjugation integral on `[0, 1]`
(Appendix C, main.tex:L681–708). -/
theorem integral_conj_exp_taylor {n : ℕ} (X Y : QubitOp n) (N : ℕ) :
    ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • X) * Y * NormedSpace.exp ((-x) • X) =
      (∑ r ∈ Finset.range (N + 1), ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow X r Y) +
        ∫ v in (0 : ℝ)..1, ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
          (NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X)) := by
  have hcont_conj : ∀ Z : QubitOp n, Continuous (fun u : ℝ =>
      NormedSpace.exp (u • X) * Z * NormedSpace.exp ((-u) • X)) := fun Z => by
    have h1 : Continuous (fun u : ℝ => NormedSpace.exp (u • X)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const X u).continuousAt
    exact (h1.mul_const Z).mul (h1.comp continuous_neg)
  have hstep : ∀ (Z : QubitOp n) (x : ℝ),
      NormedSpace.exp (x • X) * Z * NormedSpace.exp ((-x) • X) =
        Z + ∫ u in (0 : ℝ)..x, NormedSpace.exp (u • X) * ⁅X, Z⁆ * NormedSpace.exp ((-u) • X) := by
    intro Z x
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun u _ => hasDerivAt_conj_exp X Z u) ((hcont_conj ⁅X, Z⁆).intervalIntegrable 0 x)
    simp only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, mul_one] at hftc
    exact eq_add_of_sub_eq' hftc.symm
  induction N with
  | zero =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.factorial_one, Nat.cast_one,
      div_one, one_smul, adPow_zero, pow_one, adPow_one]
    have hcongr : ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • X) * Y * NormedSpace.exp ((-x) • X) =
        ∫ x in (0 : ℝ)..1,
          (Y + ∫ u in (0 : ℝ)..x,
            NormedSpace.exp (u • X) * ⁅X, Y⁆ * NormedSpace.exp ((-u) • X)) :=
      intervalIntegral.integral_congr fun x _ => hstep Y x
    rw [hcongr]
    have hi_int : IntervalIntegrable (fun x : ℝ =>
        ∫ u in (0 : ℝ)..x, NormedSpace.exp (u • X) * ⁅X, Y⁆ * NormedSpace.exp ((-u) • X))
        MeasureTheory.volume 0 1 := by
      have hG : Continuous (fun x : ℝ =>
          ∫ u in (0 : ℝ)..x, NormedSpace.exp (u • X) * ⁅X, Y⁆ * NormedSpace.exp ((-u) • X)) :=
        continuous_iff_continuousAt.mpr fun x =>
          (intervalIntegral.integral_hasDerivAt_right ((hcont_conj _).intervalIntegrable 0 x)
            ((hcont_conj _).stronglyMeasurableAtFilter _ _)
            (hcont_conj _).continuousAt).continuousAt
      exact hG.intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1) hi_int,
      intervalIntegral.integral_const, sub_zero, one_smul]
    congr 1
    have h0 := integral_pow_sub_integral_unit (hcont_conj ⁅X, Y⁆) 0
    simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add, pow_one,
      Nat.factorial_one] using h0
  | succ N ih =>
    rw [ih]
    conv_rhs => rw [Finset.sum_range_succ, add_assoc]
    congr 1
    have hcongr :
        ∫ v in (0 : ℝ)..1, ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
          (NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X)) =
        ∫ v in (0 : ℝ)..1,
          (((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) • adPow X (N + 1) Y +
           ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
             ∫ u in (0 : ℝ)..v, NormedSpace.exp (u • X) * adPow X (N + 2) Y *
               NormedSpace.exp ((-u) • X)) := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [hstep (adPow X (N + 1) Y) v, smul_add, ← adPow_succ]
    rw [hcongr]
    have hi1 : IntervalIntegrable (fun v : ℝ =>
        ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) • adPow X (N + 1) Y)
        MeasureTheory.volume 0 1 :=
      ((((continuous_const.sub continuous_id).pow (N + 1)).div_const _).smul
        continuous_const).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun v : ℝ =>
        ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
          ∫ u in (0 : ℝ)..v, NormedSpace.exp (u • X) * adPow X (N + 2) Y *
            NormedSpace.exp ((-u) • X)) MeasureTheory.volume 0 1 := by
      have hG : Continuous (fun v : ℝ =>
          ∫ u in (0 : ℝ)..v, NormedSpace.exp (u • X) * adPow X (N + 2) Y *
            NormedSpace.exp ((-u) • X)) :=
        continuous_iff_continuousAt.mpr fun v =>
          (intervalIntegral.integral_hasDerivAt_right ((hcont_conj _).intervalIntegrable 0 v)
            ((hcont_conj _).stronglyMeasurableAtFilter _ _)
            (hcont_conj _).continuousAt).continuousAt
      exact ((((continuous_const.sub continuous_id).pow (N + 1)).div_const _).smul
        hG).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2]
    congr 1
    · rw [intervalIntegral.integral_smul_const]
      congr 1
      have hsub : ∫ v in (0 : ℝ)..1, (1 - v) ^ (N + 1) = (1 : ℝ) / ((N + 2 : ℕ) : ℝ) := by
        have hcomp := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (N + 1)) (1 : ℝ)
          (a := 0) (b := 1)
        simp only [sub_zero, sub_self, integral_pow, one_pow,
          zero_pow (Nat.succ_ne_zero _)] at hcomp
        have hcast : ((N + 1 : ℕ) : ℝ) + 1 = ((N + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : N + 1 + 1 = N + 2)
        rw [hcast] at hcomp
        exact hcomp
      rw [intervalIntegral.integral_div, hsub, Nat.factorial_succ (N + 1), Nat.cast_mul]
      field_simp
    · exact integral_pow_sub_integral_unit (hcont_conj (adPow X (N + 2) Y)) (N + 1)

/-- Hadamard series for the Duhamel integral:
`∑_{r=0}^∞ (1 / (r+1)!) ad_X^r(Y) = ∫₀¹ e^{x X} Y e^{-x X} dx`. -/
theorem hasSum_adPow_div_factorial_eq_integral {n : ℕ} (X Y : QubitOp n) :
    HasSum (fun r : ℕ => ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow X r Y)
      (∫ x in (0 : ℝ)..1, NormedSpace.exp (x • X) * Y * NormedSpace.exp ((-x) • X)) := by
  have hsum : Summable (fun r : ℕ => ‖((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow X r Y‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
      ((Real.summable_pow_div_factorial (2 * ‖X‖)).mul_right ‖Y‖)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfac : (r.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    have hinv : (1 : ℝ) / ((r + 1).factorial : ℝ) ≤ (1 : ℝ) / (r.factorial : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hfac
    calc (1 : ℝ) / ((r + 1).factorial : ℝ) * ‖adPow X r Y‖
        ≤ (1 : ℝ) / (r.factorial : ℝ) * ((2 * ‖X‖) ^ r * ‖Y‖) :=
          mul_le_mul hinv (norm_adPow_le X Y r) (norm_nonneg _) (by positivity)
      _ = (2 * ‖X‖) ^ r / (r.factorial : ℝ) * ‖Y‖ := by ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N : ℕ,
      ‖(∑ r ∈ Finset.range (N + 1), ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow X r Y) -
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • X) * Y * NormedSpace.exp ((-x) • X)‖ ≤
      (Real.exp (2 * ‖X‖) * ‖Y‖) * ((2 * ‖X‖) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
    intro N
    have htay := integral_conj_exp_taylor X Y N
    have hdiff : (∑ r ∈ Finset.range (N + 1), ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow X r Y) -
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • X) * Y * NormedSpace.exp ((-x) • X) =
        -∫ v in (0 : ℝ)..1, ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
          (NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X)) := by
      rw [htay]; abel
    rw [hdiff, norm_neg]
    have hcont : Continuous (fun v : ℝ =>
        ‖((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
          (NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X))‖) := by
      have h1 : Continuous (fun u : ℝ => NormedSpace.exp (u • X)) :=
        continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const X u).continuousAt
      exact ((((continuous_const.sub continuous_id).pow (N + 1)).div_const _).smul
        ((h1.mul_const _).mul (h1.comp continuous_neg))).norm
    calc ‖∫ v in (0 : ℝ)..1, ((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
            (NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X))‖
        ≤ ∫ v in (0 : ℝ)..1, ‖((1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ)) •
            (NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ _v in (0 : ℝ)..1,
            (Real.exp (2 * ‖X‖) * ‖Y‖) * ((2 * ‖X‖) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
          refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
            (continuous_const.intervalIntegrable 0 1) fun v hv => ?_
          have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
          have hv2 : 1 - v ≤ 1 := by linarith [hv.1]
          have hpow1 : (1 - v) ^ (N + 1) ≤ 1 := pow_le_one₀ hv1 hv2
          have hone : ‖(1 : QubitOp n)‖ ≤ 1 := norm_one.le
          have hexp1 : ‖NormedSpace.exp (v • X)‖ ≤ Real.exp ‖X‖ := by
            calc ‖NormedSpace.exp (v • X)‖ ≤ Real.exp ‖v • X‖ :=
                  TauCeti.norm_exp_le_exp_norm hone _
              _ = Real.exp (v * ‖X‖) := by
                  rw [norm_smul, Real.norm_of_nonneg hv.1]
              _ ≤ Real.exp (1 * ‖X‖) :=
                  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv.2 (norm_nonneg X))
              _ = Real.exp ‖X‖ := by rw [one_mul]
          have hexp2 : ‖NormedSpace.exp ((-v) • X)‖ ≤ Real.exp ‖X‖ := by
            calc ‖NormedSpace.exp ((-v) • X)‖ ≤ Real.exp ‖(-v) • X‖ :=
                  TauCeti.norm_exp_le_exp_norm hone _
              _ = Real.exp (v * ‖X‖) := by
                  rw [norm_smul, norm_neg, Real.norm_of_nonneg hv.1]
              _ ≤ Real.exp ‖X‖ := by
                  simpa using
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hv.2 (norm_nonneg X))
          have hmul_le : ‖NormedSpace.exp (v • X) * adPow X (N + 1) Y *
                NormedSpace.exp ((-v) • X)‖ ≤
              Real.exp (2 * ‖X‖) * ((2 * ‖X‖) ^ (N + 1) * ‖Y‖) := by
            calc ‖NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X)‖
                ≤ ‖NormedSpace.exp (v • X) * adPow X (N + 1) Y‖ *
                    ‖NormedSpace.exp ((-v) • X)‖ :=
                  norm_mul_le _ _
              _ ≤ (‖NormedSpace.exp (v • X)‖ * ‖adPow X (N + 1) Y‖) *
                    ‖NormedSpace.exp ((-v) • X)‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (Real.exp ‖X‖ * ((2 * ‖X‖) ^ (N + 1) * ‖Y‖)) * Real.exp ‖X‖ := by
                  have h1 := mul_le_mul hexp1 (norm_adPow_le X Y (N + 1)) (norm_nonneg _)
                    (Real.exp_pos _).le
                  exact mul_le_mul h1 hexp2 (norm_nonneg _) (by positivity)
              _ = (Real.exp ‖X‖ * Real.exp ‖X‖) * ((2 * ‖X‖) ^ (N + 1) * ‖Y‖) := by ring
              _ = Real.exp (2 * ‖X‖) * ((2 * ‖X‖) ^ (N + 1) * ‖Y‖) := by
                  rw [← Real.exp_add, two_mul]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ) *
                ‖NormedSpace.exp (v • X) * adPow X (N + 1) Y * NormedSpace.exp ((-v) • X)‖
              ≤ (1 / ((N + 1).factorial : ℝ)) *
                  (Real.exp (2 * ‖X‖) * ((2 * ‖X‖) ^ (N + 1) * ‖Y‖)) := by
                have hd : (1 - v) ^ (N + 1) / ((N + 1).factorial : ℝ) ≤
                    1 / ((N + 1).factorial : ℝ) :=
                  div_le_div_of_nonneg_right hpow1 (by positivity)
                exact mul_le_mul hd hmul_le (norm_nonneg _) (by positivity)
            _ = (Real.exp (2 * ‖X‖) * ‖Y‖) *
                  ((2 * ‖X‖) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
                ring
      _ = (Real.exp (2 * ‖X‖) * ‖Y‖) * ((2 * ‖X‖) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by simp
  have htend_shift : Tendsto (fun N : ℕ =>
      ‖(∑ r ∈ Finset.range (N + 1), ((1 : ℝ) / ((r + 1).factorial : ℝ)) • adPow X r Y) -
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • X) * Y * NormedSpace.exp ((-x) • X)‖)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) hbound ?_
    have h0 := ((FloorSemiring.tendsto_pow_div_factorial_atTop (2 * ‖X‖)).comp
      (tendsto_add_atTop_nat 1)).const_mul (Real.exp (2 * ‖X‖) * ‖Y‖)
    simpa [mul_zero] using h0
  exact (tendsto_add_atTop_iff_nat 1).mp htend_shift

/-- Derivative of `s ↦ exp(Ω s)` in left-Duhamel form. -/
theorem hasDerivAt_exp_comp_eq_integral {n : ℕ} {Ω : ℝ → QubitOp n} {Ω' : QubitOp n} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (fun s => NormedSpace.exp (Ω s))
      ((∫ x in (0 : ℝ)..1, NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) *
        NormedSpace.exp (Ω t)) t := by
  have h1 : HasDerivAt (fun s => NormedSpace.exp (Ω s)) (TauCeti.expFDeriv ℝ (Ω t) Ω') t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (Ω t)).comp_hasDerivAt t hΩ
  convert h1 using 1
  rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (Ω t) Ω']
  have hcont : Continuous (fun x : ℝ =>
      NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) := by
    have he : Continuous (fun u : ℝ => NormedSpace.exp (u • Ω t)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const (Ω t) u).continuousAt
    exact (he.mul_const Ω').mul (he.comp continuous_neg)
  let R : QubitOp n →L[ℝ] QubitOp n := (ContinuousLinearMap.mul ℝ (QubitOp n)).flip
    (NormedSpace.exp (Ω t))
  have hR : (∫ x in (0 : ℝ)..1, NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) *
      NormedSpace.exp (Ω t) =
      ∫ x in (0 : ℝ)..1,
        (NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) *
          NormedSpace.exp (Ω t) :=
    (ContinuousLinearMap.intervalIntegral_comp_comm R (hcont.intervalIntegrable 0 1)).symm
  rw [hR]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ => (NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) *
      NormedSpace.exp (Ω t)) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [mul_assoc]
  congr 2
  have hcomm : Commute ((-(1 - u)) • Ω t) (Ω t) := (Commute.refl (Ω t)).smul_left _
  rw [← NormedSpace.exp_add_of_commute hcomm]
  congr 1
  calc (-(1 - u)) • Ω t + Ω t = (-(1 - u)) • Ω t + (1 : ℝ) • Ω t := by rw [one_smul]
    _ = (-(1 - u) + 1) • Ω t := (add_smul _ _ _).symm
    _ = u • Ω t := by congr 1; ring

/-- Derivative of `s ↦ exp(-Ω s)` in Appendix C main.tex:L661 form:
`∂_t e^{-Ω(t)} = -e^{-Ω(t)} ∫₀¹ e^{x Ω(t)} Ω'(t) e^{-x Ω(t)} dx`. -/
theorem hasDerivAt_exp_neg_comp_eq_integral {n : ℕ} {Ω : ℝ → QubitOp n} {Ω' : QubitOp n} {t : ℝ}
    (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (fun s => NormedSpace.exp (-Ω s))
      (-NormedSpace.exp (-Ω t) *
        ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) t := by
  have h1 : HasDerivAt (fun s => NormedSpace.exp (-Ω s)) (TauCeti.expFDeriv ℝ (-Ω t) (-Ω')) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (-Ω t)).comp_hasDerivAt t hΩ.neg
  convert h1 using 1
  rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (-Ω t) (-Ω')]
  have hcont : Continuous (fun x : ℝ =>
      NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) := by
    have he : Continuous (fun u : ℝ => NormedSpace.exp (u • Ω t)) :=
      continuous_iff_continuousAt.mpr fun u => (hasDerivAt_exp_smul_const (Ω t) u).continuousAt
    exact (he.mul_const Ω').mul (he.comp continuous_neg)
  let L : QubitOp n →L[ℝ] QubitOp n :=
    ContinuousLinearMap.mul ℝ (QubitOp n) (-NormedSpace.exp (-Ω t))
  have hL : -NormedSpace.exp (-Ω t) *
      ∫ x in (0 : ℝ)..1, NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t) =
      ∫ x in (0 : ℝ)..1, -NormedSpace.exp (-Ω t) *
        (NormedSpace.exp (x • Ω t) * Ω' * NormedSpace.exp ((-x) • Ω t)) :=
    (ContinuousLinearMap.intervalIntegral_comp_comm L (hcont.intervalIntegrable 0 1)).symm
  rw [hL]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hcomm : Commute (-Ω t) (u • Ω t) := by
    have h := (Commute.refl (Ω t)).smul_right u
    exact h.neg_left
  have hexp : NormedSpace.exp (-Ω t) * NormedSpace.exp (u • Ω t) =
      NormedSpace.exp ((1 - u) • (-Ω t)) := by
    rw [← NormedSpace.exp_add_of_commute hcomm]
    congr 1
    rw [smul_neg, ← neg_smul, show -Ω t = (-1 : ℝ) • Ω t by simp, ← add_smul]
    congr 1
    ring
  rw [show u • (-Ω t) = (-u) • Ω t by rw [smul_neg, neg_smul],
    neg_mul, ← mul_assoc, ← mul_assoc, hexp, mul_neg, neg_mul]

end AdjointAndHadamard

section NestedCommutators

/-- Degree-graded nested commutator sum `S^{(k)}_m`:
`nestedCommSum Ω X k m = ∑_{i_1 + ⋯ + i_k = m, i_r ≥ 1} [Ω_{i_1}, [⋯, [Ω_{i_k}, X]⋯]]`. -/
def nestedCommSum {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) : ℕ → ℕ → QubitOp n
  | 0, m => if m = 0 then X else 0
  | k + 1, m => ∑ i ∈ Finset.Icc 1 m, ⁅Ω i, nestedCommSum Ω X k (m - i)⁆

@[simp]
lemma nestedCommSum_zero {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) (m : ℕ) :
    nestedCommSum Ω X 0 m = if m = 0 then X else 0 := by rfl

lemma nestedCommSum_succ {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) (k m : ℕ) :
    nestedCommSum Ω X (k + 1) m =
      ∑ i ∈ Finset.Icc 1 m, ⁅Ω i, nestedCommSum Ω X k (m - i)⁆ := by rfl

lemma nestedCommSum_one {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) {m : ℕ} (hm : 1 ≤ m) :
    nestedCommSum Ω X 1 m = ⁅Ω m, X⁆ := by
  rw [nestedCommSum_succ]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i hi hne
    have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
    have hsub : m - i ≠ 0 := by omega
    simp [hsub, Ring.lie_def]
  · intro hnot
    exact absurd (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) hnot

lemma nestedCommSum_eq_zero_of_lt {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) :
    ∀ {k m : ℕ}, m < k → nestedCommSum Ω X k m = 0 := by
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rw [nestedCommSum_succ]
    refine Finset.sum_eq_zero fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    rw [ih (by omega : m - i < k)]
    simp [Ring.lie_def]

lemma nestedCommSum_congr {n : ℕ} {Ω₁ Ω₂ : ℕ → QubitOp n} (X : QubitOp n) :
    ∀ {k m : ℕ}, (∀ i, 1 ≤ i → i ≤ m → Ω₁ i = Ω₂ i) →
      nestedCommSum Ω₁ X k m = nestedCommSum Ω₂ X k m := by
  intro k
  induction k with
  | zero => intro m _; simp
  | succ k ih =>
    intro m hEq
    rw [nestedCommSum_succ, nestedCommSum_succ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    rw [hEq i hi1 him, ih fun j hj1 hjm => hEq j hj1 (by omega)]

lemma nestedCommSum_add_right {n : ℕ} (Ω : ℕ → QubitOp n) (X₁ X₂ : QubitOp n) :
    ∀ k m, nestedCommSum Ω (X₁ + X₂) k m = nestedCommSum Ω X₁ k m + nestedCommSum Ω X₂ k m := by
  intro k
  induction k with
  | zero => intro m; by_cases h : m = 0 <;> simp [h]
  | succ k ih =>
    intro m
    simp only [nestedCommSum_succ, ih, Ring.lie_def, mul_add, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    abel

lemma nestedCommSum_zero_right {n : ℕ} (Ω : ℕ → QubitOp n) :
    ∀ k m, nestedCommSum Ω (0 : QubitOp n) k m = 0 := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [nestedCommSum_succ]
    refine Finset.sum_eq_zero fun i _ => by simp [ih, Ring.lie_def]

lemma nestedCommSum_smul_right {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) (c : ℂ) :
    ∀ k m, nestedCommSum Ω (c • X) k m = c • nestedCommSum Ω X k m := by
  intro k
  induction k with
  | zero => intro m; by_cases h : m = 0 <;> simp [h]
  | succ k ih =>
    intro m
    rw [nestedCommSum_succ, nestedCommSum_succ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [ih, lie_smul_complex]

lemma nestedCommSum_real_smul_right {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) (c : ℝ)
    (k m : ℕ) : nestedCommSum Ω (c • X) k m = c • nestedCommSum Ω X k m := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact nestedCommSum_smul_right Ω X (c : ℂ) k m

lemma nestedCommSum_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (Ω : ℕ → QubitOp n)
    (f : ι → QubitOp n) (k m : ℕ) :
    nestedCommSum Ω (∑ a ∈ s, f a) k m = ∑ a ∈ s, nestedCommSum Ω (f a) k m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nestedCommSum_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, nestedCommSum_add_right, ih, Finset.sum_insert ha]

lemma nestedCommSum_skew {n : ℕ} {Ω : ℕ → QubitOp n} {X : QubitOp n}
    (hΩ : ∀ i, 1 ≤ i → star (Ω i) = -Ω i) (hX : star X = -X) :
    ∀ k m, star (nestedCommSum Ω X k m) = -nestedCommSum Ω X k m := by
  intro k
  induction k with
  | zero =>
    intro m
    by_cases h : m = 0 <;> simp [h, hX]
  | succ k ih =>
    intro m
    rw [nestedCommSum_succ, star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi =>
      lie_skew_of_skew (hΩ i (Finset.mem_Icc.mp hi).1) (ih (m - i))

lemma continuous_nestedCommSum {n : ℕ} {Ω : ℕ → ℝ → QubitOp n} {X : ℝ → QubitOp n}
    (hΩ : ∀ i, Continuous (Ω i)) (hX : Continuous X) :
    ∀ k m, Continuous (fun s => nestedCommSum (fun i => Ω i s) (X s) k m) := by
  intro k
  induction k with
  | zero =>
    intro m
    by_cases h : m = 0 <;> simp [h, hX, continuous_const]
  | succ k ih =>
    intro m
    have hfun0 : (fun s => nestedCommSum (fun i => Ω i s) (X s) (k + 1) m) =
        fun s => ∑ i ∈ Finset.Icc 1 m,
          ⁅Ω i s, nestedCommSum (fun j => Ω j s) (X s) k (m - i)⁆ :=
      funext fun s => nestedCommSum_succ _ _ _ _
    rw [hfun0]
    refine continuous_finset_sum_fun (Finset.Icc 1 m) fun i _ => ?_
    have hfun : (fun s => ⁅Ω i s, nestedCommSum (fun j => Ω j s) (X s) k (m - i)⁆) =
        fun s => Ω i s * nestedCommSum (fun j => Ω j s) (X s) k (m - i) -
          nestedCommSum (fun j => Ω j s) (X s) k (m - i) * Ω i s :=
      funext fun s => Ring.lie_def _ _
    rw [hfun]
    exact ((hΩ i).mul (ih (m - i))).sub ((ih (m - i)).mul (hΩ i))

/-- Cutoff vanishing: if `Ω i = 0` for `i > q`, then `nestedCommSum Ω X k m = 0` for `m > k * q`.
-/
lemma nestedCommSum_cut_eq_zero_of_gt {n : ℕ} {Ω : ℕ → QubitOp n} {q : ℕ}
    (hcut : ∀ i, q < i → Ω i = 0) (X : QubitOp n) :
    ∀ {k m : ℕ}, k * q < m → nestedCommSum Ω X k m = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm
    have hne : m ≠ 0 := by omega
    simp [hne]
  | succ k ih =>
    intro m hm
    rw [nestedCommSum_succ]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hiq : q < i
    · rw [hcut i hiq]; simp [Ring.lie_def]
    · have hsub : k * q < m - i := by
        have hmul : (k + 1) * q = k * q + q := by ring
        omega
      rw [ih hsub]; simp [Ring.lie_def]

/-- Expanding `adPow (∑_{i=1}^q Ω i) k X` into degree-graded `nestedCommSum` terms. -/
lemma adPow_sum_eq_sum_nestedCommSum {n : ℕ} (Ω : ℕ → QubitOp n) (q : ℕ) (X : QubitOp n)
    (k : ℕ) :
    let Ω_cut : ℕ → QubitOp n := fun i => if i ≤ q then Ω i else 0
    adPow (∑ i ∈ Finset.Icc 1 q, Ω i) k X =
      ∑ m ∈ Finset.range (k * q + 1), nestedCommSum Ω_cut X k m := by
  intro Ω_cut
  have hcut : ∀ i, q < i → Ω_cut i = 0 := fun i hi => by
    dsimp [Ω_cut]; simp [Nat.not_le.mpr hi]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [adPow_succ, ih]
    have hlie_sum : ⁅∑ i ∈ Finset.Icc 1 q, Ω i,
          ∑ m ∈ Finset.range (k * q + 1), nestedCommSum Ω_cut X k m⁆ =
        ∑ i ∈ Finset.Icc 1 q, ∑ m ∈ Finset.range (k * q + 1),
          ⁅Ω i, nestedCommSum Ω_cut X k m⁆ := by
      rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => (Ring.lie_def _ _).symm
    rw [hlie_sum]
    have hRHS : ∑ M ∈ Finset.range ((k + 1) * q + 1), nestedCommSum Ω_cut X (k + 1) M =
        ∑ M ∈ Finset.range ((k + 1) * q + 1),
          ∑ i ∈ Finset.Icc 1 q,
            if i ≤ M then ⁅Ω i, nestedCommSum Ω_cut X k (M - i)⁆ else 0 := by
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [nestedCommSum_succ]
      have h1 : ∑ i ∈ Finset.Icc 1 M, ⁅Ω_cut i, nestedCommSum Ω_cut X k (M - i)⁆ =
          ∑ i ∈ (Finset.Icc 1 M).filter (· ≤ q), ⁅Ω i, nestedCommSum Ω_cut X k (M - i)⁆ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hiq : i ≤ q
        · simp [Ω_cut, hiq]
        · simp [Ω_cut, hiq, Ring.lie_def]
      have h2 : ∑ i ∈ Finset.Icc 1 q,
            (if i ≤ M then ⁅Ω i, nestedCommSum Ω_cut X k (M - i)⁆ else 0) =
          ∑ i ∈ (Finset.Icc 1 q).filter (· ≤ M), ⁅Ω i, nestedCommSum Ω_cut X k (M - i)⁆ := by
        rw [Finset.sum_filter]
      have hset : (Finset.Icc 1 M).filter (· ≤ q) = (Finset.Icc 1 q).filter (· ≤ M) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [h1, h2, hset]
    rw [hRHS]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiq⟩
    rw [← Finset.sum_filter]
    have hsub_eq : ∑ M ∈ (Finset.range ((k + 1) * q + 1)).filter (i ≤ ·),
          ⁅Ω i, nestedCommSum Ω_cut X k (M - i)⁆ =
        ∑ M ∈ Finset.Icc i (k * q + i), ⁅Ω i, nestedCommSum Ω_cut X k (M - i)⁆ := by
      refine (Finset.sum_subset ?_ fun M hM hnot => ?_).symm
      · intro M hM
        rw [Finset.mem_Icc] at hM
        rw [Finset.mem_filter, Finset.mem_range]
        have hmul : (k + 1) * q = k * q + q := by ring
        exact ⟨by omega, hM.1⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hM
        rw [Finset.mem_Icc] at hnot
        have hgt : k * q < M - i := by omega
        rw [nestedCommSum_cut_eq_zero_of_gt hcut X hgt]
        simp [Ring.lie_def]
    rw [hsub_eq]
    refine Finset.sum_bij (fun m _ => m + i) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      omega
    · intro m₁ _ m₂ _ h; omega
    · intro M hM
      rw [Finset.mem_Icc] at hM
      exact ⟨M - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _; simp

/-- Associativity (composition) of `nestedCommSum`:
`∑_{m=0}^M nestedCommSum Ω (nestedCommSum Ω X k m) r (M - m) = nestedCommSum Ω X (r + k) M`. -/
lemma sum_nestedCommSum_nestedCommSum {n : ℕ} (Ω : ℕ → QubitOp n) (X : QubitOp n) :
    ∀ (r k M : ℕ),
      ∑ m ∈ Finset.range (M + 1), nestedCommSum Ω (nestedCommSum Ω X k m) r (M - m) =
        nestedCommSum Ω X (r + k) M := by
  intro r
  induction r with
  | zero =>
    intro k M
    rw [zero_add]
    rw [Finset.sum_eq_single M]
    · simp
    · intro m hm hne
      rw [Finset.mem_range] at hm
      have hsub : M - m ≠ 0 := by omega
      simp [hsub]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self M)) hnot
  | succ r ih =>
    intro k M
    have hstep : ∑ m ∈ Finset.range (M + 1),
          nestedCommSum Ω (nestedCommSum Ω X k m) (r + 1) (M - m) =
        ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.Icc 1 M,
          if i ≤ M - m then
            ⁅Ω i, nestedCommSum Ω (nestedCommSum Ω X k m) r (M - m - i)⁆
          else 0 := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [nestedCommSum_succ, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [hstep, Finset.sum_comm]
    rw [show r + 1 + k = (r + k) + 1 by omega, nestedCommSum_succ]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hiM⟩
    rw [← ih k (M - i)]
    have hlie_sum : ⁅Ω i, ∑ m ∈ Finset.range (M - i + 1),
          nestedCommSum Ω (nestedCommSum Ω X k m) r (M - i - m)⁆ =
        ∑ m ∈ Finset.range (M - i + 1),
          ⁅Ω i, nestedCommSum Ω (nestedCommSum Ω X k m) r (M - i - m)⁆ := by
      rw [Ring.lie_def, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => (Ring.lie_def _ _).symm
    rw [hlie_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun m hm => ?_
    · ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · rw [Nat.sub_right_comm]

end NestedCommutators

section MagnusRecursion

/-- Convolution identity for Bernoulli numbers (direct consequence of `bernoulli_spec'`):
`∑_{k + r = n} (B_k / k!) * (1 / (r + 1)!) = if n = 0 then 1 else 0`. -/
lemma bernoulli_conv_eq (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
        ((bernoulli p.1 : ℝ) / (p.1.factorial : ℝ)) * ((1 : ℝ) / ((p.2 + 1).factorial : ℝ)) =
      if n = 0 then 1 else 0 := by
  have hq := bernoulli_spec' n
  have hreal : (∑ p ∈ Finset.antidiagonal n,
      (((p.1 + p.2).choose p.2 : ℝ) / ((p.2 : ℝ) + 1)) * (bernoulli p.1 : ℝ)) =
      if n = 0 then (1 : ℝ) else 0 := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at hcast
    by_cases hn : n = 0
    · simp [hn]
    · simpa [hn] using hcast
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hdiv : ∑ p ∈ Finset.antidiagonal n,
      ((bernoulli p.1 : ℝ) / (p.1.factorial : ℝ)) * ((1 : ℝ) / ((p.2 + 1).factorial : ℝ)) =
      (∑ p ∈ Finset.antidiagonal n,
        (((p.1 + p.2).choose p.2 : ℝ) / ((p.2 : ℝ) + 1)) * (bernoulli p.1 : ℝ)) /
        (n.factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    have hch : ((p.1 + p.2).choose p.2 : ℝ) * (p.1.factorial : ℝ) * (p.2.factorial : ℝ) =
        (n.factorial : ℝ) := by
      rw [hsum]
      have h1 : n.choose p.2 * p.2.factorial * (n - p.2).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial (by omega : p.2 ≤ n)
      have hsub : n - p.2 = p.1 := by omega
      rw [hsub] at h1
      have h1r : (n.choose p.2 : ℝ) * (p.2.factorial : ℝ) * (p.1.factorial : ℝ) =
          (n.factorial : ℝ) := by exact_mod_cast h1
      linarith
    have hf1 : (p.1.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : (p.2.factorial : ℝ) ≠ 0 := by positivity
    have hp2 : ((p.2 : ℝ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hfac_ne, hf1, hf2, hp2]
    rw [← hch]
    ring
  rw [hdiv, hreal]
  by_cases hn : n = 0 <;> simp [hn]

/-- The `j`-th Magnus expansion term `Ω_j(t)` defined recursively from `A : ℝ → QubitOp n`
(Appendix A, Lemma 2, main.tex:L539–549). Convention: `Ω_0(t) = 0`. -/
def magnusTerm {n : ℕ} (A : ℝ → QubitOp n) : ℕ → ℝ → QubitOp n
  | 0, _ => 0
  | 1, t => ∫ s in (0 : ℝ)..t, A s
  | j + 2, t =>
    ∫ s in (0 : ℝ)..t,
      ∑ k ∈ Finset.Icc 1 (j + 1),
        ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
          nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm A i s else 0)
            (A s) k (j + 1)

/-- The time derivative `Ω_j'(t)` of the `j`-th Magnus term (Appendix A, main.tex:L540–545). -/
def magnusDeriv {n : ℕ} (A : ℝ → QubitOp n) : ℕ → ℝ → QubitOp n
  | 0, _ => 0
  | 1, t => A t
  | j + 2, t =>
    ∑ k ∈ Finset.Icc 1 (j + 1),
      ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
        nestedCommSum (fun i => magnusTerm A i t) (A t) k (j + 1)

/-- Truncated Magnus operator `Ω̄_q(t) = ∑_{j=1}^q Ω_j(t)`. -/
def truncatedMagnus {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) : QubitOp n :=
  ∑ j ∈ Finset.Icc 1 q, magnusTerm A j t

/-- Derivative of the truncated Magnus operator `Ω̄_q'(t) = ∑_{j=1}^q Ω_j'(t)`. -/
def truncatedMagnusDeriv {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) : QubitOp n :=
  ∑ j ∈ Finset.Icc 1 q, magnusDeriv A j t

/-- Full Magnus series `Ω(t) = ∑'_{j=0}^∞ Ω_{j+1}(t)`. -/
def magnusSum {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) : QubitOp n :=
  ∑' j : ℕ, magnusTerm A (j + 1) t

/-- Termwise derivative series `Ω'(t) = ∑'_{j=0}^∞ Ω'_{j+1}(t)`. -/
def magnusSumDeriv {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) : QubitOp n :=
  ∑' j : ℕ, magnusDeriv A (j + 1) t

@[simp]
lemma magnusTerm_zero_idx {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) : magnusTerm A 0 t = 0 := by
  unfold magnusTerm; rfl

@[simp]
lemma magnusDeriv_zero_idx {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) : magnusDeriv A 0 t = 0 := by
  unfold magnusDeriv; rfl

/-- `Ω_1'(t) = A(t)` (Appendix A, main.tex:L540). -/
@[simp]
lemma magnusDeriv_one {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) : magnusDeriv A 1 t = A t := by
  unfold magnusDeriv; rfl

/-- `Ω_1(t) = ∫₀ᵗ A(s) ds` (Appendix A, main.tex:L517). -/
lemma magnusTerm_one {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    magnusTerm A 1 t = ∫ s in (0 : ℝ)..t, A s := by
  rw [magnusTerm]

/-- Recursive integral formula for `magnusTerm A (j + 2) t`. -/
lemma magnusTerm_succ_succ {n : ℕ} (A : ℝ → QubitOp n) (j : ℕ) (t : ℝ) :
    magnusTerm A (j + 2) t =
      ∫ s in (0 : ℝ)..t,
        ∑ k ∈ Finset.Icc 1 (j + 1),
          ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
            nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm A i s else 0)
              (A s) k (j + 1) := by
  conv_lhs => rw [magnusTerm]

/-- Recursive formula for `magnusDeriv A (j + 2) t` (Appendix A, main.tex:L544). -/
lemma magnusDeriv_succ_succ {n : ℕ} (A : ℝ → QubitOp n) (j : ℕ) (t : ℝ) :
    magnusDeriv A (j + 2) t =
      ∑ k ∈ Finset.Icc 1 (j + 1),
        ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
          nestedCommSum (fun i => magnusTerm A i t) (A t) k (j + 1) := by rfl

/-- Expansion of `truncatedMagnus A q t` as a finite sum over `1..q`. -/
lemma truncatedMagnus_eq {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) :
    truncatedMagnus A q t = ∑ j ∈ Finset.Icc 1 q, magnusTerm A j t := by rfl

/-- Expansion of `truncatedMagnusDeriv A q t` as a finite sum over `1..q`. -/
lemma truncatedMagnusDeriv_eq {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) (t : ℝ) :
    truncatedMagnusDeriv A q t = ∑ j ∈ Finset.Icc 1 q, magnusDeriv A j t := by rfl

/-- Expansion of `magnusSum A t` as an infinite series. -/
lemma magnusSum_eq {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    magnusSum A t = ∑' j : ℕ, magnusTerm A (j + 1) t := by rfl

/-- Expansion of `magnusSumDeriv A t` as an infinite series. -/
lemma magnusSumDeriv_eq {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    magnusSumDeriv A t = ∑' j : ℕ, magnusDeriv A (j + 1) t := by rfl

/-- `Ω_j(t) = ∫₀ᵗ Ω_j'(s) ds` for every `j`. -/
lemma magnusTerm_eq_integral_magnusDeriv {n : ℕ} (A : ℝ → QubitOp n) (j : ℕ) (t : ℝ) :
    magnusTerm A j t = ∫ s in (0 : ℝ)..t, magnusDeriv A j s := by
  match j with
  | 0 => simp [magnusDeriv]
  | 1 => rw [magnusTerm_one]; simp
  | j + 2 =>
    rw [magnusTerm]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [magnusDeriv]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine nestedCommSum_congr (A s) fun i _ him => ?_
    have hlt : i < j + 2 := by omega
    simp [hlt]

/-- `Ω_j(0) = 0` for every `j`. -/
@[simp]
lemma magnusTerm_at_zero {n : ℕ} (A : ℝ → QubitOp n) (j : ℕ) : magnusTerm A j 0 = 0 := by
  rw [magnusTerm_eq_integral_magnusDeriv, intervalIntegral.integral_same]

/-- `truncatedMagnus A q 0 = 0`. -/
@[simp]
lemma truncatedMagnus_at_zero {n : ℕ} (A : ℝ → QubitOp n) (q : ℕ) :
    truncatedMagnus A q 0 = 0 := by
  simp [truncatedMagnus]

/-- `magnusSum A 0 = 0`. -/
@[simp]
lemma magnusSum_at_zero {n : ℕ} (A : ℝ → QubitOp n) : magnusSum A 0 = 0 := by
  simp [magnusSum]

/-- Unified formula for `Ω_j'(t)` valid for all `j ≥ 1`:
`Ω_j'(t) = ∑_{k=0}^{j-1} (B_k / k!) nestedCommSum (magnusTerm A · t) (A t) k (j - 1)`. -/
lemma magnusDeriv_eq_sum_range {n : ℕ} (A : ℝ → QubitOp n) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    magnusDeriv A j t =
      ∑ k ∈ Finset.range j,
        ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
          nestedCommSum (fun i => magnusTerm A i t) (A t) k (j - 1) := by
  match j with
  | 0 => omega
  | 1 => simp [magnusDeriv, bernoulli_zero]
  | j + 2 =>
    rw [magnusDeriv, Finset.sum_range_succ']
    have h0 : nestedCommSum (fun i => magnusTerm A i t) (A t) 0 (j + 1) = 0 := by simp
    rw [show j + 2 - 1 = j + 1 by omega, h0, smul_zero, add_zero]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Nat.sub_add_cancel hk1]

/-- `Ω_2'(t) = -(1/2) [Ω_1(t), A(t)]` (Appendix A, main.tex:L541). -/
lemma magnusDeriv_two {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    magnusDeriv A 2 t = (-1 / 2 : ℝ) • ⁅magnusTerm A 1 t, A t⁆ := by
  rw [magnusDeriv]
  simp only [Finset.Icc_self, Finset.sum_singleton, bernoulli_one, Nat.factorial_one,
    Nat.cast_one, div_one]
  rw [nestedCommSum_one _ _ le_rfl]
  congr 1
  norm_num

/-- `Ω_3'(t) = -(1/2)[Ω_2(t), A(t)] + (1/12)[Ω_1(t), [Ω_1(t), A(t)]]` (Appendix A,
`main.tex:L542`). -/
lemma magnusDeriv_three {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    magnusDeriv A 3 t =
      (-1 / 2 : ℝ) • ⁅magnusTerm A 2 t, A t⁆ +
        (1 / 12 : ℝ) • ⁅magnusTerm A 1 t, ⁅magnusTerm A 1 t, A t⁆⁆ := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [magnusDeriv, hIcc, Finset.sum_pair (by decide)]
  rw [nestedCommSum_one _ _ (by omega : 1 ≤ 2)]
  have h2 : nestedCommSum (fun i => magnusTerm A i t) (A t) 2 2 =
      ⁅magnusTerm A 1 t, ⁅magnusTerm A 1 t, A t⁆⁆ := by
    rw [nestedCommSum_succ, hIcc, Finset.sum_pair (by decide)]
    have hzero : nestedCommSum (fun i => magnusTerm A i t) (A t) 1 0 = 0 :=
      nestedCommSum_eq_zero_of_lt _ _ (by omega)
    rw [show 2 - 1 = 1 by decide, show 2 - 2 = 0 by decide, hzero,
      nestedCommSum_one _ _ le_rfl]
    simp [Ring.lie_def]
  rw [h2]
  have hb1 : ((bernoulli 1 : ℝ) / ((1 : ℕ).factorial : ℝ)) = (-1 / 2 : ℝ) := by
    rw [bernoulli_one]; norm_num
  have hb2 : ((bernoulli 2 : ℝ) / ((2 : ℕ).factorial : ℝ)) = (1 / 12 : ℝ) := by
    rw [bernoulli_two]; norm_num
  rw [hb1, hb2]

/-- `Ω_4'(t) = -(1/2)[Ω_3, A] + (1/12)([Ω_1, [Ω_2, A]] + [Ω_2, [Ω_1, A]])` (Appendix A,
`main.tex:L543`). -/
lemma magnusDeriv_four {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) :
    magnusDeriv A 4 t =
      (-1 / 2 : ℝ) • ⁅magnusTerm A 3 t, A t⁆ +
        (1 / 12 : ℝ) • (⁅magnusTerm A 1 t, ⁅magnusTerm A 2 t, A t⁆⁆ +
          ⁅magnusTerm A 2 t, ⁅magnusTerm A 1 t, A t⁆⁆) := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [magnusDeriv, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  have hb1 : ((bernoulli 1 : ℝ) / ((1 : ℕ).factorial : ℝ)) = (-1 / 2 : ℝ) := by
    rw [bernoulli_one]; norm_num
  have hb2 : ((bernoulli 2 : ℝ) / ((2 : ℕ).factorial : ℝ)) = (1 / 12 : ℝ) := by
    rw [bernoulli_two]; norm_num
  have hb3 : ((bernoulli 3 : ℝ) / ((3 : ℕ).factorial : ℝ)) = 0 := by
    rw [bernoulli_eq_zero_of_odd (by decide) (by decide)]; norm_num
  rw [hb1, hb2, hb3, zero_smul, add_zero, nestedCommSum_one _ _ (by omega : 1 ≤ 3)]
  have h2 : nestedCommSum (fun i => magnusTerm A i t) (A t) 2 3 =
      ⁅magnusTerm A 1 t, ⁅magnusTerm A 2 t, A t⁆⁆ +
        ⁅magnusTerm A 2 t, ⁅magnusTerm A 1 t, A t⁆⁆ := by
    rw [nestedCommSum_succ, hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have hzero : nestedCommSum (fun i => magnusTerm A i t) (A t) 1 0 = 0 :=
      nestedCommSum_eq_zero_of_lt _ _ (by omega)
    rw [show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide, show 3 - 3 = 0 by decide,
      hzero, nestedCommSum_one _ _ (by omega : 1 ≤ 2), nestedCommSum_one _ _ le_rfl]
    simp [Ring.lie_def]
  rw [h2]

/-- Continuity and differentiability of `magnusTerm A j` and `magnusDeriv A j`. -/
lemma continuous_magnusTerm_and_deriv {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) :
    ∀ j : ℕ, Continuous (magnusDeriv A j) ∧ Continuous (magnusTerm A j) ∧
      ∀ t, HasDerivAt (magnusTerm A j) (magnusDeriv A j t) t := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hcont_d : Continuous (magnusDeriv A j) := by
      match j with
      | 0 =>
        have h0 : magnusDeriv A 0 = fun _ => 0 := funext (magnusDeriv_zero_idx A)
        rw [h0]
        exact continuous_const
      | 1 =>
        have h1 : magnusDeriv A 1 = A := funext (magnusDeriv_one A)
        rw [h1]
        exact hA
      | j + 2 =>
        have hfun0 : magnusDeriv A (j + 2) = fun s =>
            ∑ k ∈ Finset.Icc 1 (j + 1),
              ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1) :=
          funext fun _ => by rw [magnusDeriv]
        rw [hfun0]
        refine continuous_finset_sum_fun (Finset.Icc 1 (j + 1)) fun k _ => ?_
        have hfun : (fun s => ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
              nestedCommSum (fun i => magnusTerm A i s) (A s) k (j + 1)) =
            fun s => ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
              nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm A i s else 0)
                (A s) k (j + 1) := by
          funext s
          congr 1
          exact nestedCommSum_congr (A s) fun i _ him => by simp [show i < j + 2 by omega]
        rw [hfun]
        refine (continuous_nestedCommSum (fun i => ?_) hA k (j + 1)).const_smul
          (((bernoulli k : ℝ) / (k.factorial : ℝ)) : ℝ)
        by_cases hi : i < j + 2
        · simp only [hi, ↓reduceDIte]
          exact (ih i hi).2.1
        · simp only [hi, ↓reduceDIte]
          exact continuous_const
    have hderiv : ∀ t, HasDerivAt (magnusTerm A j) (magnusDeriv A j t) t := by
      intro t
      have hfun : magnusTerm A j = fun s => ∫ u in (0 : ℝ)..s, magnusDeriv A j u :=
        funext (magnusTerm_eq_integral_magnusDeriv A j)
      rw [hfun]
      exact intervalIntegral.integral_hasDerivAt_right (hcont_d.intervalIntegrable 0 t)
        (hcont_d.stronglyMeasurableAtFilter _ _) hcont_d.continuousAt
    have hcont_t : Continuous (magnusTerm A j) :=
      continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
    exact ⟨hcont_d, hcont_t, hderiv⟩

lemma continuous_magnusDeriv {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) (j : ℕ) :
    Continuous (magnusDeriv A j) := (continuous_magnusTerm_and_deriv hA j).1

lemma continuous_magnusTerm {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) (j : ℕ) :
    Continuous (magnusTerm A j) := (continuous_magnusTerm_and_deriv hA j).2.1

lemma hasDerivAt_magnusTerm {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) (j : ℕ) (t : ℝ) :
    HasDerivAt (magnusTerm A j) (magnusDeriv A j t) t :=
  (continuous_magnusTerm_and_deriv hA j).2.2 t

lemma hasDerivAt_truncatedMagnus {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A) (q : ℕ) (t : ℝ) :
    HasDerivAt (truncatedMagnus A q) (truncatedMagnusDeriv A q t) t := by
  have hfun : truncatedMagnus A q = fun s => ∑ j ∈ Finset.Icc 1 q, magnusTerm A j s := rfl
  rw [hfun, truncatedMagnusDeriv]
  exact HasDerivAt.fun_sum fun j _ => hasDerivAt_magnusTerm hA j t

/-- Skew-adjointness of `magnusDeriv` and `magnusTerm` when `A(s)` is skew-adjoint. -/
lemma magnusTerm_skew {n : ℕ} {A : ℝ → QubitOp n} (hA : Continuous A)
    (hskew : ∀ s, star (A s) = -A s) :
    ∀ j t, star (magnusDeriv A j t) = -magnusDeriv A j t ∧
      star (magnusTerm A j t) = -magnusTerm A j t := by
  let starCLM : QubitOp n →L[ℝ] QubitOp n :=
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => by simp
      cont := continuous_star }
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hd : ∀ t, star (magnusDeriv A j t) = -magnusDeriv A j t := by
      intro t
      match j with
      | 0 => simp
      | 1 => rw [magnusDeriv_one]; exact hskew t
      | j + 2 =>
        rw [magnusDeriv, star_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hcongr : nestedCommSum (fun i => magnusTerm A i t) (A t) k (j + 1) =
            nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm A i t else 0)
              (A t) k (j + 1) :=
          nestedCommSum_congr (A t) fun i _ him => by simp [show i < j + 2 by omega]
        rw [hcongr, star_smul, star_trivial, ← smul_neg]
        congr 1
        refine nestedCommSum_skew (fun i _ => ?_) (hskew t) k (j + 1)
        by_cases hi : i < j + 2
        · simp only [hi, ↓reduceDIte]; exact (ih i hi t).2
        · simp [hi]
    intro t
    refine ⟨hd t, ?_⟩
    rw [magnusTerm_eq_integral_magnusDeriv]
    have hcomm : star (∫ s in (0 : ℝ)..t, magnusDeriv A j s) =
        ∫ s in (0 : ℝ)..t, star (magnusDeriv A j s) :=
      (ContinuousLinearMap.intervalIntegral_comp_comm starCLM
        ((continuous_magnusDeriv hA j).intervalIntegrable 0 t)).symm
    rw [hcomm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ => hd s

/-- Agreement of Magnus terms when two generators agree on `[0, T]`. -/
lemma magnusTerm_congr_Icc {n : ℕ} {A₁ A₂ : ℝ → QubitOp n} {T : ℝ}
    (hEq : ∀ s ∈ Set.Icc (0 : ℝ) T, A₁ s = A₂ s) :
    ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) T,
      magnusDeriv A₁ j t = magnusDeriv A₂ j t ∧ magnusTerm A₁ j t = magnusTerm A₂ j t := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) T, magnusDeriv A₁ j t = magnusDeriv A₂ j t := by
      intro t ht
      match j with
      | 0 => simp
      | 1 => rw [magnusDeriv_one, magnusDeriv_one]; exact hEq t ht
      | j + 2 =>
        rw [magnusDeriv, magnusDeriv]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hEq t ht]
        congr 1
        exact nestedCommSum_congr (A₂ t) fun i _ him => (ih i (by omega) t ht).2
    intro t ht
    refine ⟨hd t ht, ?_⟩
    rw [magnusTerm_eq_integral_magnusDeriv, magnusTerm_eq_integral_magnusDeriv]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact hd s ⟨hs.1, hs.2.trans ht.2⟩

/-- Purely algebraic degree-`D` cancellation identity for the Magnus recursion:
`∑_{m + j = D} ∑_{r=0}^m (1/(r+1)!) nestedCommSum Ω (Ω'_{j+1}) r m = if D = 0 then A t else 0`. -/
lemma magnus_degree_slice_eq {n : ℕ} (A : ℝ → QubitOp n) (t : ℝ) (D : ℕ) :
    ∑ p ∈ Finset.antidiagonal D, ∑ r ∈ Finset.range (p.1 + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
          nestedCommSum (fun i => magnusTerm A i t) (magnusDeriv A (p.2 + 1) t) r p.1 =
      if D = 0 then A t else 0 := by
  let Ω : ℕ → QubitOp n := fun i => magnusTerm A i t
  have h1 : ∑ p ∈ Finset.antidiagonal D, ∑ r ∈ Finset.range (p.1 + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
          nestedCommSum Ω (magnusDeriv A (p.2 + 1) t) r p.1 =
      ∑ p ∈ Finset.antidiagonal D, ∑ r ∈ Finset.range (D + 1), ∑ k ∈ Finset.range (D + 1),
        (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
          nestedCommSum Ω (nestedCommSum Ω (A t) k p.2) r p.1 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_sum : p.1 + p.2 = D := Finset.mem_antidiagonal.mp hp
    have hr_ext : ∑ r ∈ Finset.range (p.1 + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            nestedCommSum Ω (magnusDeriv A (p.2 + 1) t) r p.1 =
        ∑ r ∈ Finset.range (D + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            nestedCommSum Ω (magnusDeriv A (p.2 + 1) t) r p.1 := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
      rw [Finset.mem_range] at hr
      rw [nestedCommSum_eq_zero_of_lt _ _ (by omega), smul_zero]
    rw [hr_ext]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [magnusDeriv_eq_sum_range A (Nat.succ_pos p.2) t, show p.2 + 1 - 1 = p.2 by omega,
      nestedCommSum_sum_right, Finset.smul_sum]
    have hk_ext : ∑ k ∈ Finset.range (p.2 + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) •
            nestedCommSum Ω (((bernoulli k : ℝ) / (k.factorial : ℝ)) •
              nestedCommSum Ω (A t) k p.2) r p.1 =
        ∑ k ∈ Finset.range (D + 1),
          (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
            nestedCommSum Ω (nestedCommSum Ω (A t) k p.2) r p.1 := by
      trans ∑ k ∈ Finset.range (p.2 + 1),
          (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
            nestedCommSum Ω (nestedCommSum Ω (A t) k p.2) r p.1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [nestedCommSum_real_smul_right, smul_smul, mul_comm]
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
        rw [Finset.mem_range] at hk
        rw [nestedCommSum_eq_zero_of_lt Ω (A t) (by omega), nestedCommSum_zero_right, smul_zero]
    exact hk_ext
  rw [h1, Finset.sum_comm]
  have h2 : ∑ r ∈ Finset.range (D + 1), ∑ p ∈ Finset.antidiagonal D,
        ∑ k ∈ Finset.range (D + 1),
          (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
            nestedCommSum Ω (nestedCommSum Ω (A t) k p.2) r p.1 =
      ∑ r ∈ Finset.range (D + 1), ∑ k ∈ Finset.range (D + 1),
        (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
          nestedCommSum Ω (A t) (r + k) D := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.smul_sum]
    congr 1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      nestedCommSum Ω (nestedCommSum Ω (A t) k b) r a)]
    have hrev : ∑ m ∈ Finset.range (D + 1), nestedCommSum Ω (nestedCommSum Ω (A t) k (D - m)) r m =
        ∑ m ∈ Finset.range (D + 1), nestedCommSum Ω (nestedCommSum Ω (A t) k m) r (D - m) := by
      refine Finset.sum_bij (fun m _ => D - m) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_range] at hm₁ hm₂; omega
      · intro b hb; rw [Finset.mem_range] at hb
        exact ⟨D - b, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm; rw [Finset.mem_range] at hm; rw [Nat.sub_sub_self (by omega)]
    rw [hrev]
    exact sum_nestedCommSum_nestedCommSum Ω (A t) r k D
  rw [h2]
  have h3 : ∑ r ∈ Finset.range (D + 1), ∑ k ∈ Finset.range (D + 1),
        (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
          nestedCommSum Ω (A t) (r + k) D =
      ∑ m ∈ Finset.range (D + 1),
        (∑ q ∈ Finset.antidiagonal m,
          ((bernoulli q.1 : ℝ) / (q.1.factorial : ℝ)) * ((1 : ℝ) / ((q.2 + 1).factorial : ℝ))) •
          nestedCommSum Ω (A t) m D := by
    have hprod : ∑ r ∈ Finset.range (D + 1), ∑ k ∈ Finset.range (D + 1),
          (((bernoulli k : ℝ) / (k.factorial : ℝ)) * ((1 : ℝ) / ((r + 1).factorial : ℝ))) •
            nestedCommSum Ω (A t) (r + k) D =
        ∑ rk ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
          (((bernoulli rk.2 : ℝ) / (rk.2.factorial : ℝ)) *
            ((1 : ℝ) / ((rk.1 + 1).factorial : ℝ))) •
            nestedCommSum Ω (A t) (rk.1 + rk.2) D :=
      (Finset.sum_product (Finset.range (D + 1)) (Finset.range (D + 1))
        (fun rk : ℕ × ℕ =>
          (((bernoulli rk.2 : ℝ) / (rk.2.factorial : ℝ)) *
            ((1 : ℝ) / ((rk.1 + 1).factorial : ℝ))) •
            nestedCommSum Ω (A t) (rk.1 + rk.2) D)).symm
    rw [hprod]
    have hfilt : ∑ rk ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1),
          (((bernoulli rk.2 : ℝ) / (rk.2.factorial : ℝ)) *
            ((1 : ℝ) / ((rk.1 + 1).factorial : ℝ))) •
            nestedCommSum Ω (A t) (rk.1 + rk.2) D =
        ∑ rk ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun rk => rk.1 + rk.2 ≤ D),
          (((bernoulli rk.2 : ℝ) / (rk.2.factorial : ℝ)) *
            ((1 : ℝ) / ((rk.1 + 1).factorial : ℝ))) •
            nestedCommSum Ω (A t) (rk.1 + rk.2) D := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun rk _ hnot => ?_).symm
      rw [Finset.mem_filter] at hnot
      have hgt : D < rk.1 + rk.2 := by
        by_contra hle; push Not at hle; exact hnot ⟨‹_›, hle⟩
      rw [nestedCommSum_eq_zero_of_lt _ _ hgt, smul_zero]
    rw [hfilt]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun rk => rk.1 + rk.2 ≤ D))
      (t := Finset.range (D + 1)) (g := fun rk => rk.1 + rk.2)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_bij (fun rk _ => (rk.2, rk.1)) ?_ ?_ ?_ ?_
      · intro rk hrk
        rw [Finset.mem_filter] at hrk
        rw [Finset.mem_antidiagonal]; omega
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        rw [Finset.mem_antidiagonal] at hq
        rw [Finset.mem_range] at hm
        refine ⟨(q.2, q.1), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
      · intro rk hrk
        rw [Finset.mem_filter] at hrk
        rw [hrk.2]
    · intro rk hrk
      rw [Finset.mem_filter] at hrk
      rw [Finset.mem_range]
      omega
  rw [h3]
  simp_rw [bernoulli_conv_eq]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [hm]
  · simp

end MagnusRecursion

end Papers.arxiv_2404_02966
