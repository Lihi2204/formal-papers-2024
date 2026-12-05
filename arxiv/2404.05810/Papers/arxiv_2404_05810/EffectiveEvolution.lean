module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danial Motlagh, Modjtaba Shokrian Zini,
   Juan Miguel Arrazola, Nathan Wiebe, "Ground State Preparation via Dynamical Cooling",
   arXiv:2404.05810, https://arxiv.org/abs/2404.05810. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2404_05810.DysonLeakage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Evolution Theorem (Theorem 6, Appendix B & Section 3.4)

This module formalizes Theorem 6 (`thm:how_it_be`, `main.tex:296-302` and Appendix B,
`main.tex:527-595`) and the first-order expansion of §3.4 (`main.tex:324-327`) of
*Ground State Preparation via Dynamical Cooling* (`arXiv:2404.05810`).

## Main results

* `effective_evolution_interaction` — exact interaction-picture bound:
  `‖P * U(t, 0) * P - exp(-i P (A / 2) P) * P‖² ≤ δ` at `t = 1 / √δ`.
* `effective_evolution_bound` — sharp repaired Theorem 6 (`thm:how_it_be`) restoring the
  interaction-picture phase `e^{i t}` from `P e^{-i t REF(P)} = e^{i t} P`:
  `‖P * exp(-i t H̃) * P - e^{i t} • (exp(-i P (A / 2) P) * P)‖² ≤ δ`.
* `effective_evolution_bound_matrix` — finite-dimensional matrix specialization of
  `effective_evolution_bound`.
* `effective_evolution_bound_unphased_of_two_pi_mul` — unphased form whenever `t = 2 m π`.
* `effective_evolution_literal_counterexample` — public standard-Lean-axioms counterexample on
  `Matrix (Fin 2) (Fin 2) ℂ` proving that the literal unphased inequality in `main.tex:296-302`
  fails at `δ = 1 / π²` (where `t = π`, giving LHS `= 4 > 1 / π² = δ`).
* `first_order_effective_evolution` — quantitative `O(‖A‖²)` Taylor bound for
  `exp(-i P (A / 2) P) - (1 - i P (A / 2) P)` (§3.4, Eq. 11).
-/

public section

noncomputable section

open Complex MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Papers.arxiv_2404_05810

/-! ### Per-Order Projected Remainder Bound -/

/-- The `k`-th term of the projected effective exponential `exp(-i t (√δ / 2) P A P) * P`. -/
private def effExpTerm {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ) (t : ℝ) : B :=
  ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) •
    (((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P)) ^ k * P)

private theorem effExpTerm_zero {B : Type*} [CStarAlgebra B] (P A : B) (δ t : ℝ) :
    effExpTerm P A δ 0 t = P := by
  simp [effExpTerm]

private theorem effExpTerm_succ {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ) (t : ℝ) :
    effExpTerm P A δ (k + 1) t =
      ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P)) *
        ∫ s in (0 : ℝ)..t, effExpTerm P A δ k s := by
  let M : B := (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P)
  have hint : IntervalIntegrable (fun s : ℝ => ((s ^ k / (k.factorial : ℝ) : ℝ) : ℂ))
      volume 0 t :=
    (Complex.continuous_ofReal.comp ((continuous_pow k).div_const _)).intervalIntegrable 0 t
  have hsmul := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (M ^ k * P))
    |>.intervalIntegral_comp_comm hint
  dsimp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hsmul
  have hInt : (∫ s in (0 : ℝ)..t, effExpTerm P A δ k s) =
      ((t ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) • (M ^ k * P) := by
    change (∫ s in (0 : ℝ)..t, ((s ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • (M ^ k * P)) = _
    rw [hsmul]
    congr 1
    rw [intervalIntegral.integral_ofReal]
    congr 1
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
      Nat.factorial_succ]
    push_cast
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkp1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hfac, hkp1]
  rw [hInt, mul_smul_comm]
  simp only [effExpTerm, M, pow_succ', mul_assoc]

private theorem continuous_effExpTerm {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ) :
    Continuous (effExpTerm P A δ k) := by
  unfold effExpTerm
  exact (Complex.continuous_ofReal.comp ((continuous_pow k).div_const _)).smul continuous_const

private theorem proj_mul_interactionGenerator_mul_proj {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (δ s : ℝ) :
    P * interactionGenerator P A δ s * P =
      (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P) := by
  rw [interactionGenerator_eq, mul_smul_comm, smul_mul_assoc]
  have hL : P * NormedSpace.exp ((Complex.I * (s : ℂ)) • reflection P) =
      Complex.exp (-(Complex.I * (s : ℂ))) • P :=
    proj_mul_exp_smul_reflection hP (Complex.I * (s : ℂ))
  have hR : NormedSpace.exp (-(Complex.I * (s : ℂ)) • reflection P) * P =
      Complex.exp (Complex.I * (s : ℂ)) • P := by
    simpa only [neg_neg] using exp_smul_reflection_mul_proj hP (-(Complex.I * (s : ℂ)))
  calc
    (-Complex.I * ↑(Real.sqrt δ / 2)) •
        (P * (NormedSpace.exp ((Complex.I * ↑s) • reflection P) * A *
          NormedSpace.exp (-(Complex.I * ↑s) • reflection P)) * P)
      = (-Complex.I * ↑(Real.sqrt δ / 2)) •
          ((P * NormedSpace.exp ((Complex.I * ↑s) • reflection P)) * A *
            (NormedSpace.exp (-(Complex.I * ↑s) • reflection P) * P)) := by
        simp only [mul_assoc]
    _ = (-Complex.I * ↑(Real.sqrt δ / 2)) •
          ((Complex.exp (-(Complex.I * ↑s)) • P) * A *
            (Complex.exp (Complex.I * ↑s) • P)) := by rw [hL, hR]
    _ = (-Complex.I * ↑(Real.sqrt δ / 2)) •
          ((Complex.exp (-(Complex.I * ↑s)) * Complex.exp (Complex.I * ↑s)) • (P * A * P)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1; ring
    _ = (-Complex.I * ↑(Real.sqrt δ / 2)) • (P * A * P) := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

private theorem proj_mul_interactionGenerator_mul_one_sub {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (δ s : ℝ) :
    P * interactionGenerator P A δ s * (1 - P) =
      ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) * Complex.exp (-2 * Complex.I * (s : ℂ))) •
        (P * A * (1 - P)) := by
  rw [interactionGenerator_eq, mul_smul_comm, smul_mul_assoc]
  have hL : P * NormedSpace.exp ((Complex.I * (s : ℂ)) • reflection P) =
      Complex.exp (-(Complex.I * (s : ℂ))) • P :=
    proj_mul_exp_smul_reflection hP (Complex.I * (s : ℂ))
  have hR : NormedSpace.exp (-(Complex.I * (s : ℂ)) • reflection P) * (1 - P) =
      Complex.exp (-(Complex.I * (s : ℂ))) • (1 - P) :=
    exp_smul_reflection_mul_one_sub hP (-(Complex.I * (s : ℂ)))
  calc
    (-Complex.I * ↑(Real.sqrt δ / 2)) •
        (P * (NormedSpace.exp ((Complex.I * ↑s) • reflection P) * A *
          NormedSpace.exp (-(Complex.I * ↑s) • reflection P)) * (1 - P))
      = (-Complex.I * ↑(Real.sqrt δ / 2)) •
          ((P * NormedSpace.exp ((Complex.I * ↑s) • reflection P)) * A *
            (NormedSpace.exp (-(Complex.I * ↑s) • reflection P) * (1 - P))) := by
        simp only [mul_assoc]
    _ = (-Complex.I * ↑(Real.sqrt δ / 2)) •
          ((Complex.exp (-(Complex.I * ↑s)) • P) * A *
            (Complex.exp (-(Complex.I * ↑s)) • (1 - P))) := by rw [hL, hR]
    _ = ((-Complex.I * ↑(Real.sqrt δ / 2)) *
          (Complex.exp (-(Complex.I * ↑s)) * Complex.exp (-(Complex.I * ↑s)))) •
          (P * A * (1 - P)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = ((-Complex.I * ↑(Real.sqrt δ / 2)) * Complex.exp (-2 * Complex.I * ↑s)) •
          (P * A * (1 - P)) := by
        rw [← Complex.exp_add]; congr 3; ring

private theorem proj_dysonOrderTerm_sub_effExpTerm_zero {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (δ t : ℝ) :
    P * dysonOrderTerm P A δ 0 t * P - effExpTerm P A δ 0 t = 0 := by
  rw [dysonOrderTerm_zero, mul_one, hP.isIdempotentElem.eq, effExpTerm_zero, sub_self]

private theorem proj_dysonOrderTerm_sub_effExpTerm_one {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (δ t : ℝ) :
    P * dysonOrderTerm P A δ 1 t * P - effExpTerm P A δ 1 t = 0 := by
  have hint : IntervalIntegrable (fun s : ℝ => interactionGenerator P A δ s * (1 : B)) volume 0 t :=
    ((continuous_interactionGenerator P A δ).mul continuous_const).intervalIntegrable 0 t
  have hleft := (ContinuousLinearMap.mul ℂ B P).intervalIntegral_comp_comm hint
  have hint2 : IntervalIntegrable (fun s : ℝ => P * (interactionGenerator P A δ s * 1))
      volume 0 t :=
    (continuous_const.mul
      ((continuous_interactionGenerator P A δ).mul continuous_const)).intervalIntegrable 0 t
  have hright := ((ContinuousLinearMap.mul ℂ B).flip P).intervalIntegral_comp_comm hint2
  dsimp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hleft hright
  have h1 : P * dysonOrderTerm P A δ 1 t * P =
      ∫ s in (0 : ℝ)..t, P * interactionGenerator P A δ s * P := by
    rw [dysonOrderTerm_succ]
    simp only [dysonOrderTerm_zero]
    rw [← hleft, ← hright]
    exact intervalIntegral.integral_congr fun s _ => by simp only [mul_one, mul_assoc]
  rw [h1]
  have hcongr : (∫ s in (0 : ℝ)..t, P * interactionGenerator P A δ s * P) =
      ∫ _s in (0 : ℝ)..t, (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P) :=
    intervalIntegral.integral_congr fun s _ => proj_mul_interactionGenerator_mul_proj hP δ s
  rw [hcongr, intervalIntegral.integral_const, sub_zero, effExpTerm_succ]
  have hInt0 : (∫ _s in (0 : ℝ)..t, effExpTerm P A δ 0 _s) = (t : ℝ) • P := by
    simp only [effExpTerm_zero, intervalIntegral.integral_const, sub_zero]
  rw [hInt0]
  have hP2 : (P * A * P) * P = P * A * P := by rw [mul_assoc, hP.isIdempotentElem.eq]
  rw [smul_mul_assoc, mul_smul_comm, hP2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
    smul_smul, mul_comm (t : ℂ), sub_self]

/-- Key inductive norm bound on the projected Dyson remainder:
`‖P U_k(t, 0) P - effExpTerm P A δ k t‖ ≤ (1 / 2) * t^{k-1} * δ^{k/2} / (k - 1)!`
for all `k ≥ 1` and `t ≥ 0`. -/
private theorem norm_proj_dysonOrderTerm_sub_effExpTerm_le {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ‖P * dysonOrderTerm P A δ k t * P - effExpTerm P A δ k t‖ ≤
      (1 / 2 : ℝ) * (t ^ (k - 1) * δ ^ ((k : ℝ) / 2) / ((k - 1).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m generalizing t with
  | zero =>
    rw [proj_dysonOrderTerm_sub_effExpTerm_one hP δ t, norm_zero]
    positivity
  | succ m ih =>
    have hcont_G := continuous_interactionGenerator P A δ
    have hcont_U := continuous_dysonOrderTerm P A δ (m + 1)
    have hcont_E := continuous_effExpTerm P A δ (m + 1)
    have hint_GU : IntervalIntegrable
        (fun s => interactionGenerator P A δ s * dysonOrderTerm P A δ (m + 1) s) volume 0 t :=
      (hcont_G.mul hcont_U).intervalIntegrable 0 t
    have hleft := (ContinuousLinearMap.mul ℂ B P).intervalIntegral_comp_comm hint_GU
    have hint_L : IntervalIntegrable
        (fun s => P * (interactionGenerator P A δ s * dysonOrderTerm P A δ (m + 1) s)) volume 0 t :=
      (continuous_const.mul (hcont_G.mul hcont_U)).intervalIntegrable 0 t
    have hright := ((ContinuousLinearMap.mul ℂ B).flip P).intervalIntegral_comp_comm hint_L
    dsimp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hleft hright
    have hsplit : P * dysonOrderTerm P A δ (m + 2) t * P =
        (∫ s in (0 : ℝ)..t,
          P * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P) +
        (∫ s in (0 : ℝ)..t,
          P * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P) := by
      rw [dysonOrderTerm_succ, ← hleft, ← hright]
      have hInt1 : IntervalIntegrable (fun s =>
          P * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P) volume 0 t :=
        ((((continuous_const.mul hcont_G).mul continuous_const).mul hcont_U).mul
          continuous_const).intervalIntegrable 0 t
      have hInt2 : IntervalIntegrable (fun s =>
          P * interactionGenerator P A δ s * (1 - P) *
            dysonOrderTerm P A δ (m + 1) s * P) volume 0 t :=
        ((((continuous_const.mul hcont_G).mul continuous_const).mul hcont_U).mul
          continuous_const).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_add hInt1 hInt2]
      refine intervalIntegral.integral_congr fun s _ => ?_
      noncomm_ring
    let M : B := (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P)
    have hterm1_rew : (∫ s in (0 : ℝ)..t,
          P * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P) -
        effExpTerm P A δ (m + 2) t =
        M * ∫ s in (0 : ℝ)..t,
          (P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s) := by
      rw [effExpTerm_succ]
      have hInt_PU : IntervalIntegrable
          (fun s => P * dysonOrderTerm P A δ (m + 1) s * P) volume 0 t :=
        ((continuous_const.mul hcont_U).mul continuous_const).intervalIntegrable 0 t
      have hInt_E : IntervalIntegrable (fun s => effExpTerm P A δ (m + 1) s) volume 0 t :=
        hcont_E.intervalIntegrable 0 t
      have hM_PU := (ContinuousLinearMap.mul ℂ B M).intervalIntegral_comp_comm hInt_PU
      dsimp only [ContinuousLinearMap.mul_apply'] at hM_PU
      have hcongr1 : (∫ s in (0 : ℝ)..t,
            P * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P) =
          ∫ s in (0 : ℝ)..t, M * (P * dysonOrderTerm P A δ (m + 1) s * P) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        calc
          P * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P
            = (P * interactionGenerator P A δ s * P) * (dysonOrderTerm P A δ (m + 1) s * P) := by
              simp only [mul_assoc]
          _ = M * (dysonOrderTerm P A δ (m + 1) s * P) := by
              rw [proj_mul_interactionGenerator_mul_proj hP δ s]
          _ = M * (P * dysonOrderTerm P A δ (m + 1) s * P) := by
              simp only [M, smul_mul_assoc, mul_assoc]
              rw [← mul_assoc P P, hP.isIdempotentElem.eq]
      rw [hcongr1, hM_PU, ← mul_sub, intervalIntegral.integral_sub hInt_PU hInt_E]
    have hrem_eq : P * dysonOrderTerm P A δ (m + 2) t * P - effExpTerm P A δ (m + 2) t =
        M * (∫ s in (0 : ℝ)..t,
          (P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s)) +
        ∫ s in (0 : ℝ)..t,
          P * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P := by
      rw [hsplit, add_sub_right_comm, hterm1_rew]
    have hpow_δ : Real.sqrt δ * δ ^ (((m + 1 : ℕ) : ℝ) / 2) = δ ^ (((m + 2 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
      congr 1; push_cast; ring
    have hM_norm : ‖M‖ ≤ Real.sqrt δ / 2 := by
      simp only [M, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt δ / 2)]
      have hPAP : ‖P * A * P‖ ≤ 1 := by
        calc ‖P * A * P‖ ≤ ‖P * A‖ * ‖P‖ := norm_mul_le _ _
          _ ≤ (‖P‖ * ‖A‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * 1 := by
              gcongr
              · exact hP.norm_le
              · exact hP.norm_le
          _ = 1 := by norm_num
      calc Real.sqrt δ / 2 * ‖P * A * P‖ ≤ Real.sqrt δ / 2 * 1 :=
            mul_le_mul_of_nonneg_left hPAP (by positivity)
        _ = Real.sqrt δ / 2 := mul_one _
    -- Bound Term 1 by `(1 / 4) * t^(m+1) * δ^((m+2)/2) / (m+1)!`.
    have hbound1 : ‖M * ∫ s in (0 : ℝ)..t,
          (P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s)‖ ≤
        (1 / 4 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) / ((m + 1).factorial : ℝ)) := by
      let C₁ : ℝ := (1 / 2 : ℝ) * (δ ^ (((m + 1 : ℕ) : ℝ) / 2) / (m.factorial : ℝ))
      have hpt1 : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ‖P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s‖ ≤ C₁ * s ^ m := by
        intro s hs
        have hih := ih hs.1.le (Nat.succ_pos m)
        simp only [Nat.succ_sub_one] at hih
        calc
          ‖P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s‖
            ≤ 1 / 2 * (s ^ m * δ ^ (((m + 1 : ℕ) : ℝ) / 2) / (m.factorial : ℝ)) := hih
          _ = C₁ * s ^ m := by simp only [C₁]; ring
      have hint1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
        (Filter.Eventually.of_forall hpt1)
        ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 t)
      have hint1_eval : (∫ s in (0 : ℝ)..t, C₁ * s ^ m) =
          (1 / 2 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) / ((m + 1).factorial : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
          sub_zero, Nat.factorial_succ]
        simp only [C₁]; push_cast
        have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hfac, hmp1]
      rw [hint1_eval] at hint1
      calc
        ‖M * ∫ s in (0 : ℝ)..t,
            (P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s)‖
          ≤ ‖M‖ * ‖∫ s in (0 : ℝ)..t,
              (P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s)‖ :=
            norm_mul_le _ _
        _ ≤ (Real.sqrt δ / 2) *
              ((1 / 2 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) /
                ((m + 1).factorial : ℝ))) := by gcongr
        _ = (1 / 4 : ℝ) * (t ^ (m + 1) * (Real.sqrt δ * δ ^ (((m + 1 : ℕ) : ℝ) / 2)) /
              ((m + 1).factorial : ℝ)) := by ring
        _ = (1 / 4 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) /
              ((m + 1).factorial : ℝ)) := by rw [hpow_δ]
    -- Bound Term 2 via Lemma 6 (`per_term_violation`).
    have hbound2 : ‖∫ s in (0 : ℝ)..t,
          P * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P‖ ≤
        (1 / 4 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) / ((m + 1).factorial : ℝ)) := by
      let C₂ : ℝ := (Real.sqrt δ / 2) * (δ ^ (((m + 1 : ℕ) : ℝ) / 2) / ((m.factorial : ℝ) * 2))
      have hpt2 : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ‖P * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P‖ ≤
            C₂ * s ^ m := by
        intro s hs
        have hrew : P * interactionGenerator P A δ s * (1 - P) *
            dysonOrderTerm P A δ (m + 1) s * P =
            (P * interactionGenerator P A δ s * (1 - P)) *
              ((1 - P) * dysonOrderTerm P A δ (m + 1) s * P) := by
          have hid : (1 - P) * (1 - P) = 1 - P := hP.one_sub.isIdempotentElem.eq
          calc
            P * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P
              = P * interactionGenerator P A δ s * ((1 - P) * (1 - P)) *
                  dysonOrderTerm P A δ (m + 1) s * P := by rw [hid]
            _ = (P * interactionGenerator P A δ s * (1 - P)) *
                  ((1 - P) * dysonOrderTerm P A δ (m + 1) s * P) := by simp only [mul_assoc]
        rw [hrew]
        have hG2 : ‖P * interactionGenerator P A δ s * (1 - P)‖ ≤ Real.sqrt δ / 2 := by
          rw [proj_mul_interactionGenerator_mul_one_sub hP δ s, norm_smul, norm_mul, norm_mul,
            norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity : 0 ≤ Real.sqrt δ / 2),
            show -2 * Complex.I * (s : ℂ) = (((-2 * s : ℝ) : ℂ)) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          have hPA1P : ‖P * A * (1 - P)‖ ≤ 1 := by
            calc ‖P * A * (1 - P)‖ ≤ ‖P * A‖ * ‖1 - P‖ := norm_mul_le _ _
              _ ≤ (‖P‖ * ‖A‖) * ‖1 - P‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ ≤ (1 * 1) * 1 := by
                  gcongr
                  · exact hP.norm_le
                  · exact hP.one_sub.norm_le
              _ = 1 := by norm_num
          calc Real.sqrt δ / 2 * ‖P * A * (1 - P)‖ ≤ Real.sqrt δ / 2 * 1 :=
                mul_le_mul_of_nonneg_left hPA1P (by positivity)
            _ = Real.sqrt δ / 2 := mul_one _
        have hlem6 := per_term_violation hP hAsa hA hδ (Nat.succ_pos m) hs.1.le
        simp only [Nat.succ_sub_one] at hlem6
        calc
          ‖(P * interactionGenerator P A δ s * (1 - P)) *
              ((1 - P) * dysonOrderTerm P A δ (m + 1) s * P)‖
            ≤ ‖P * interactionGenerator P A δ s * (1 - P)‖ *
                ‖(1 - P) * dysonOrderTerm P A δ (m + 1) s * P‖ := norm_mul_le _ _
          _ ≤ (Real.sqrt δ / 2) *
                (s ^ m * δ ^ (((m + 1 : ℕ) : ℝ) / 2) / ((m.factorial : ℝ) * 2)) := by gcongr
          _ = C₂ * s ^ m := by simp only [C₂]; ring
      have hint2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
        (Filter.Eventually.of_forall hpt2)
        ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 t)
      refine hint2.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero, Nat.factorial_succ]
      simp only [C₂]; push_cast
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc
        Real.sqrt δ / 2 * (δ ^ (((m : ℝ) + 1) / 2) / ((m.factorial : ℝ) * 2)) *
            (t ^ (m + 1) / ((m : ℝ) + 1))
          = 1 / 4 * (t ^ (m + 1) * (Real.sqrt δ * δ ^ (((m + 1 : ℕ) : ℝ) / 2)) /
              (((m : ℝ) + 1) * (m.factorial : ℝ))) := by
            push_cast; field_simp [hfac, hmp1]; ring
        _ = 1 / 4 * (t ^ (m + 1) * δ ^ (((m : ℝ) + 2) / 2) /
              (((m : ℝ) + 1) * (m.factorial : ℝ))) := by
            rw [hpow_δ]; push_cast; rfl
    simp only [Nat.succ_sub_one]
    calc
      ‖P * dysonOrderTerm P A δ (m + 2) t * P - effExpTerm P A δ (m + 2) t‖
        ≤ ‖M * ∫ s in (0 : ℝ)..t,
            (P * dysonOrderTerm P A δ (m + 1) s * P - effExpTerm P A δ (m + 1) s)‖ +
          ‖∫ s in (0 : ℝ)..t,
            P * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P‖ := by
          rw [hrem_eq]; exact norm_add_le _ _
      _ ≤ 1 / 2 * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) / ((m + 1).factorial : ℝ)) := by
          linarith

/-! ### Theorem 6: Effective Evolution (Interaction Picture & Sharp Repaired Form) -/

/-- **Interaction-Picture Effective Evolution (Appendix B)**:
At `t = 1 / √δ`, the interaction-picture propagator `U(t, 0)` satisfies
`‖P * U(t, 0) * P - exp(-i P (A / 2) P) * P‖² ≤ δ`. -/
theorem effective_evolution_interaction {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    ‖P * interactionPropagator P A δ (effectiveEvolutionTime δ) * P -
      NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) * P‖ ^ 2 ≤ δ := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let t : ℝ := effectiveEvolutionTime δ
  have ht_eq : t = (Real.sqrt δ)⁻¹ := by simp [t, effectiveEvolutionTime_eq]
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have ht_mul_sqrt : t * Real.sqrt δ = 1 := by
    rw [ht_eq, inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ0).ne']
  -- Series for `P * U(t, 0) * P`.
  have hsum_U : HasSum (fun k : ℕ => P * dysonOrderTerm P A δ k t * P)
      (P * interactionPropagator P A δ t * P) := by
    let L : B →L[ℂ] B :=
      ((ContinuousLinearMap.mul ℂ B).flip P).comp (ContinuousLinearMap.mul ℂ B P)
    have h := L.hasSum (hasSum_dysonOrderTerm P A δ t)
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.mul_apply'] using h
  -- Series for `exp(-i P (A / 2) P) * P` matches `effExpTerm P A δ k t` at `t = 1 / √δ`.
  let X : B := (-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)
  have hterm_eff : ∀ k : ℕ,
      effExpTerm P A δ k t = ((k.factorial : ℂ)⁻¹ • X ^ k) * P := by
    intro k
    have hbase : (t : ℂ) • ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • (P * A * P)) = X := by
      simp only [X, smul_smul, mul_smul_comm, smul_mul_assoc]
      congr 1
      have hcast : (t : ℂ) * (Real.sqrt δ : ℂ) = 1 := by exact_mod_cast ht_mul_sqrt
      calc
        (t : ℂ) * (-Complex.I * ↑(Real.sqrt δ / 2))
          = ((t : ℂ) * (Real.sqrt δ : ℂ)) * (-Complex.I * (1 / 2 : ℂ)) := by
            push_cast; ring
        _ = -Complex.I * (1 / 2 : ℂ) := by rw [hcast, one_mul]
    simp only [effExpTerm]
    rw [← hbase]
    simp only [smul_pow, smul_mul_assoc, smul_smul]
    congr 1
    push_cast
    rw [div_eq_mul_inv]
    ring
  have hsum_exp : HasSum (fun k : ℕ => effExpTerm P A δ k t) (NormedSpace.exp X * P) := by
    have h1 : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ • X ^ k) (NormedSpace.exp X) := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      refine Summable.hasSum ?_
      refine Summable.of_norm_bounded (g := fun k : ℕ => ‖X‖ ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖X‖) fun k => ?_
      rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one]
        exact IsStarProjection.norm_le (1 : B) (IsStarProjection.one B)
      · exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.pos_of_ne_zero hk)) (by positivity)
    have h2 := ((ContinuousLinearMap.mul ℂ B).flip P).hasSum h1
    dsimp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h2
    exact h2.congr_fun fun k => hterm_eff k
  have hsum_diff : HasSum (fun k : ℕ => P * dysonOrderTerm P A δ k t * P - effExpTerm P A δ k t)
      (P * interactionPropagator P A δ t * P - NormedSpace.exp X * P) :=
    hsum_U.sub hsum_exp
  -- Bound the norm of the difference series by `(√δ / 2) * (e - 1) ≤ √δ`.
  let g : ℕ → ℝ := fun k =>
    if k < 2 then 0 else (Real.sqrt δ / 2) * (1 / ((k - 1).factorial : ℝ))
  have hg_sum : Summable g := by
    have h1 : Summable (fun m : ℕ => (Real.sqrt δ / 2) * ((1 : ℝ) ^ m / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial 1).mul_left (Real.sqrt δ / 2)
    have hshift : Summable (fun m : ℕ => g (m + 2)) := by
      have h2 : Summable (fun m : ℕ => (Real.sqrt δ / 2) * (1 / ((m + 1).factorial : ℝ))) := by
        have := (summable_nat_add_iff 1).mpr h1
        simpa only [one_pow] using this
      refine h2.congr fun m => ?_
      simp [g]
    exact (summable_nat_add_iff 2).mp hshift
  have hpt_le : ∀ k : ℕ, ‖P * dysonOrderTerm P A δ k t * P - effExpTerm P A δ k t‖ ≤ g k := by
    intro k
    match k with
    | 0 => rw [proj_dysonOrderTerm_sub_effExpTerm_zero hP δ t, norm_zero]; simp [g]
    | 1 => rw [proj_dysonOrderTerm_sub_effExpTerm_one hP δ t, norm_zero]; simp [g]
    | m + 2 =>
      simp only [g, show ¬(m + 2 < 2) by omega, ↓reduceIte]
      have hb := norm_proj_dysonOrderTerm_sub_effExpTerm_le hP hAsa hA hδ0 (k := m + 2)
        (by omega) ht_pos.le
      refine hb.trans_eq ?_
      have hpow : t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) = Real.sqrt δ := by
        have hδ_split : δ ^ (((m + 2 : ℕ) : ℝ) / 2) = Real.sqrt δ * (Real.sqrt δ) ^ (m + 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ0.le, ← Real.rpow_add hδ0]
          congr 1; push_cast; ring
        rw [hδ_split, mul_comm (Real.sqrt δ), ← mul_assoc, ← mul_pow, ht_mul_sqrt, one_pow,
          one_mul]
      rw [show m + 2 - 1 = m + 1 by omega, hpow]
      ring
  have hsum_norm : Summable (fun k : ℕ =>
      ‖P * dysonOrderTerm P A δ k t * P - effExpTerm P A δ k t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le hg_sum
  have hg_tsum : (∑' k : ℕ, g k) = (Real.sqrt δ / 2) * (Real.exp 1 - 1) := by
    rw [← hg_sum.sum_add_tsum_nat_add 2]
    have hfin : ∑ k ∈ Finset.range 2, g k = 0 := by
      simp [Finset.sum_range_succ, g]
    rw [hfin, zero_add]
    have htail : (∑' m : ℕ, g (m + 2)) =
        (Real.sqrt δ / 2) * ∑' m : ℕ, (1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => by simp [g]
    rw [htail]
    congr 1
    have hexp1 : (∑' k : ℕ, (1 : ℝ) ^ k / (k.factorial : ℝ)) = Real.exp 1 := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    have hsplit := (Real.summable_pow_div_factorial (1 : ℝ)).tsum_eq_zero_add
    rw [hexp1, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsplit
    linarith
  have hnorm_le : ‖P * interactionPropagator P A δ t * P - NormedSpace.exp X * P‖ ≤
      Real.sqrt δ := by
    have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_d9]
    calc
      ‖P * interactionPropagator P A δ t * P - NormedSpace.exp X * P‖
        = ‖∑' k : ℕ, (P * dysonOrderTerm P A δ k t * P - effExpTerm P A δ k t)‖ := by
          rw [hsum_diff.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖P * dysonOrderTerm P A δ k t * P - effExpTerm P A δ k t‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, g k := Summable.tsum_le_tsum hpt_le hsum_norm hg_sum
      _ = (Real.sqrt δ / 2) * (Real.exp 1 - 1) := hg_tsum
      _ ≤ (Real.sqrt δ / 2) * 2 := mul_le_mul_of_nonneg_left he1 (by positivity)
      _ = Real.sqrt δ := by ring
  calc
    ‖P * interactionPropagator P A δ t * P - NormedSpace.exp X * P‖ ^ 2
      ≤ (Real.sqrt δ) ^ 2 := by gcongr
    _ = δ := Real.sq_sqrt hδ0.le

/-- **Sharp Repaired Theorem 6 (`thm:how_it_be`, `main.tex:296-302`)**:
Let `A` be self-adjoint in a C⋆-algebra `B` with `‖A‖ ≤ 1`, `P` a star projection, `δ > 0`,
`t = 1 / √δ`, and `H̃ = REF(P) + (√δ / 2) A`. Restoring the interaction-picture phase `e^{i t}`
coming from `P e^{-i t REF(P)} = e^{i t} P`, we have:
`‖P * exp(-i t H̃) * P - e^{i t} • (exp(-i P (A / 2) P) * P)‖² ≤ δ`. -/
theorem effective_evolution_bound {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let t := effectiveEvolutionTime δ
    ‖P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • perturbedHamiltonian P A δ) * P -
      Complex.exp (Complex.I * (t : ℂ)) •
        (NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) * P)‖ ^ 2 ≤ δ := by
  dsimp only
  let t : ℝ := effectiveEvolutionTime δ
  have hphase : P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • perturbedHamiltonian P A δ) * P =
      Complex.exp (Complex.I * (t : ℂ)) • (P * interactionPropagator P A δ t * P) := by
    rw [exp_perturbedHamiltonian_eq_interaction]
    have hPexp : P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • reflection P) =
        Complex.exp (Complex.I * (t : ℂ)) • P := by
      have h := proj_mul_exp_smul_reflection hP (-Complex.I * (t : ℂ))
      simpa only [neg_mul, neg_neg] using h
    calc
      P * (NormedSpace.exp ((-Complex.I * ↑t) • reflection P) *
          interactionPropagator P A δ t) * P
        = (P * NormedSpace.exp ((-Complex.I * ↑t) • reflection P)) *
            interactionPropagator P A δ t * P := by simp only [mul_assoc]
      _ = (Complex.exp (Complex.I * ↑t) • P) * interactionPropagator P A δ t * P := by rw [hPexp]
      _ = Complex.exp (Complex.I * ↑t) • (P * interactionPropagator P A δ t * P) := by
          simp only [smul_mul_assoc]
  rw [hphase, ← smul_sub, norm_smul,
    show Complex.I * (t : ℂ) = (t : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact effective_evolution_interaction hP hAsa hA hδ0

open scoped Matrix.Norms.L2Operator in
/-- Matrix specialization of the sharp repaired **Theorem 6 (`thm:how_it_be`)**. -/
theorem effective_evolution_bound_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P A : Matrix ι ι ℂ} (hP : IsStarProjection P) (hA_herm : A.IsHermitian) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    let t := effectiveEvolutionTime δ
    ‖P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • perturbedHamiltonian P A δ) * P -
      Complex.exp (Complex.I * (t : ℂ)) •
        (NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) * P)‖ ^ 2 ≤ δ :=
  effective_evolution_bound hP hA_herm hA hδ0

/-- Unphased form of **Theorem 6** when `t = 1 / √δ` is an integer multiple of `2π`. -/
theorem effective_evolution_bound_unphased_of_two_pi_mul {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) {m : ℕ} (hm : effectiveEvolutionTime δ = 2 * (m : ℝ) * Real.pi) :
    let t := effectiveEvolutionTime δ
    ‖P * NormedSpace.exp ((-Complex.I * (t : ℂ)) • perturbedHamiltonian P A δ) * P -
      NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) * P‖ ^ 2 ≤ δ := by
  have h := effective_evolution_bound hP hAsa hA hδ0
  dsimp only at h ⊢
  have hexp : Complex.exp (Complex.I * (effectiveEvolutionTime δ : ℂ)) = 1 := by
    rw [hm]
    have harg : Complex.I * ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rwa [hexp, one_smul] at h

/-! ### Counterexample to the Literal Unphased Statement of Theorem 6 (`main.tex:296-302`) -/

open scoped Matrix.Norms.L2Operator in
/-- **Counterexample to the literal unphased inequality in Theorem 6 (`thm:how_it_be`,
`main.tex:296-302`)**:
Take `P = diag(1, 0)` and `A = diag(0, 1)` in `Matrix (Fin 2) (Fin 2) ℂ` (so `P` is a nontrivial
orthogonal projector, `A` is Hermitian with `‖A‖ = 1 ≤ 1`), and `δ = 1 / π² ∈ (0, 1)` (so
`t = 1 / √δ = π`). Then `P e^{-i t H̃} P = -P`, while `e^{-i P (A/2) P} P = P`, so
`‖P e^{-i t H̃} P - e^{-i P (A/2) P} P‖² = ‖-2 P‖² = 4 > 1 / π² = δ`. -/
theorem effective_evolution_literal_counterexample :
    ∃ (P A : Matrix (Fin 2) (Fin 2) ℂ) (δ : ℝ),
      IsStarProjection P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      A.IsHermitian ∧ A ≠ 0 ∧ ‖A‖ ≤ 1 ∧
      0 < δ ∧ δ < 1 ∧
      δ < ‖P * NormedSpace.exp ((-Complex.I * (effectiveEvolutionTime δ : ℂ)) •
            perturbedHamiltonian P A δ) * P -
          NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) * P‖ ^ 2 := by
  let _ : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1 - P
  let δ : ℝ := 1 / Real.pi ^ 2
  have hP : IsStarProjection P := by
    rw [isStarProjection_iff']
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P]
  have hP_ne0 : P ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [P] at this
  have hP_ne1 : P ≠ 1 := by
    intro h
    have := congrFun (congrFun h 1) 1
    simp [P] at this
  have hA_proj : IsStarProjection A := hP.one_sub
  have hA_herm : A.IsHermitian := hA_proj.isSelfAdjoint
  have hA_ne0 : A ≠ 0 := sub_ne_zero.mpr hP_ne1.symm
  have hA_norm : ‖A‖ ≤ 1 := hA_proj.norm_le
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [div_lt_one (by positivity)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  have ht : effectiveEvolutionTime δ = Real.pi := by
    rw [effectiveEvolutionTime_eq]
    simp only [δ, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
      Real.sqrt_sq Real.pi_pos.le, one_div_one_div]
  have hPA : P * A = 0 := hP.mul_one_sub_self
  have hAP : A * P = 0 := hP.one_sub_mul_self
  -- Since `A = 1 - P`, `H̃` commutes with `P` and `H̃ * P = -P`.
  have hH_comm : Commute (reflection P) (((Real.sqrt δ / 2 : ℝ) : ℂ) • A) := by
    rw [Commute, SemiconjBy, reflection_eq_one_sub]
    have h2PA : (2 * P) * A = 0 := by rw [mul_assoc, hPA, mul_zero]
    have hA2P : A * (2 * P) = 0 := by
      rw [show (2 : Matrix (Fin 2) (Fin 2) ℂ) * P = P + P by
        rw [show (2 : Matrix (Fin 2) (Fin 2) ℂ) = 1 + 1 by norm_num, add_mul, one_mul],
        mul_add, hAP, add_zero]
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, one_mul, mul_one, h2PA, hA2P,
      smul_zero, sub_zero]
  have hP_exp_Htilde : P * NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) •
        perturbedHamiltonian P A δ) * P = -P := by
    rw [perturbedHamiltonian_eq, smul_add,
      NormedSpace.exp_add_of_commute (hH_comm.smul_left _ |>.smul_right _)]
    have hP_expA : P * NormedSpace.exp
        ((-Complex.I * (Real.pi : ℂ)) • (((Real.sqrt δ / 2 : ℝ) : ℂ) • A)) = P := by
      let Y : Matrix (Fin 2) (Fin 2) ℂ :=
        (-Complex.I * (Real.pi : ℂ)) • (((Real.sqrt δ / 2 : ℝ) : ℂ) • A)
      have hPA_pow : ∀ n : ℕ, P * Y ^ n = if n = 0 then P else 0 := by
        intro n
        cases n with
        | zero => simp
        | succ n =>
          simp only [Y, Nat.succ_ne_zero, ↓reduceIte, pow_succ', smul_mul_assoc, ← mul_assoc,
            mul_smul_comm, hPA, smul_zero, zero_mul]
      have hsum : HasSum (fun n : ℕ => P * ((n.factorial : ℂ)⁻¹ • Y ^ n)) P := by
        have h := hasSum_ite_eq 0 P
        refine h.congr_fun fun n => ?_
        rw [mul_smul_comm, hPA_pow n]
        split_ifs with hn
        · subst hn; simp
        · simp
      have hsum_Y : HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ • Y ^ n) (NormedSpace.exp Y) := by
        rw [NormedSpace.exp_eq_tsum ℂ]
        refine Summable.hasSum ?_
        refine Summable.of_norm_bounded (g := fun n : ℕ => ‖Y‖ ^ n / (n.factorial : ℝ))
          (Real.summable_pow_div_factorial ‖Y‖) fun n => ?_
        rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        rcases eq_or_ne n 0 with rfl | hn
        · simp
        · exact mul_le_mul_of_nonneg_left (norm_pow_le' Y (Nat.pos_of_ne_zero hn)) (by positivity)
      have hsum2 := (ContinuousLinearMap.mul ℂ (Matrix (Fin 2) (Fin 2) ℂ) P).hasSum hsum_Y
      dsimp only [ContinuousLinearMap.mul_apply'] at hsum2
      exact hsum2.unique hsum
    have hP_expR : P * NormedSpace.exp ((-Complex.I * (Real.pi : ℂ)) • reflection P) = -P := by
      have h := proj_mul_exp_smul_reflection hP (-Complex.I * (Real.pi : ℂ))
      rw [show -(-Complex.I * (Real.pi : ℂ)) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I, neg_one_smul] at h
      exact h
    calc
      P * (NormedSpace.exp ((-Complex.I * ↑Real.pi) • reflection P) *
          NormedSpace.exp ((-Complex.I * ↑Real.pi) • (((Real.sqrt δ / 2 : ℝ) : ℂ) • A))) * P
        = (P * NormedSpace.exp ((-Complex.I * ↑Real.pi) • reflection P)) *
            NormedSpace.exp ((-Complex.I * ↑Real.pi) • (((Real.sqrt δ / 2 : ℝ) : ℂ) • A)) * P := by
          simp only [mul_assoc]
      _ = (-P) * NormedSpace.exp ((-Complex.I * ↑Real.pi) • (((Real.sqrt δ / 2 : ℝ) : ℂ) • A)) *
            P := by rw [hP_expR]
      _ = -(P * NormedSpace.exp ((-Complex.I * ↑Real.pi) • (((Real.sqrt δ / 2 : ℝ) : ℂ) • A))) *
            P := by rw [neg_mul]
      _ = (-P) * P := by rw [hP_expA]
      _ = -P := by rw [neg_mul, hP.isIdempotentElem.eq]
  have hPAP : P * ((1 / 2 : ℂ) • A) * P = 0 := by
    rw [mul_smul_comm, hPA, smul_zero, zero_mul]
  have hP_norm_eq_one : ‖P‖ = 1 := by
    have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
      rw [← CStarRing.norm_self_mul_star, hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]
    have hpos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne0
    nlinarith
  refine ⟨P, A, δ, hP, hP_ne0, hP_ne1, hA_herm, hA_ne0, hA_norm, hδ0, hδ1, ?_⟩
  rw [ht, hP_exp_Htilde, hPAP, smul_zero, NormedSpace.exp_zero, one_mul]
  have hdiff : -P - P = (-2 : ℂ) • P := by
    rw [show (-2 : ℂ) = -(1 + 1) by norm_num, neg_smul, add_smul, one_smul, sub_eq_add_neg,
      neg_add]
  rw [hdiff, norm_smul, norm_neg, Complex.norm_ofNat, hP_norm_eq_one, mul_one]
  linarith

/-! ### First-Order Expansion (§3.4, Eq. 11, `main.tex:324-327`) -/

/-- **First-order approximation (§3.4, Eq. 11, `main.tex:324-327`)**:
For any star projection `P` and operator `A` in a C⋆-algebra `B`,
`‖exp(-i P (A / 2) P) - (1 - i P (A / 2) P)‖ ≤ (Real.exp (‖A‖ / 2) / 8) * ‖A‖²`. -/
theorem first_order_effective_evolution {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) :
    ‖NormedSpace.exp ((-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)) -
      (1 - Complex.I • (P * ((1 / 2 : ℂ) • A) * P))‖ ≤
      (Real.exp (‖A‖ / 2) / 8) * ‖A‖ ^ 2 := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let X : B := (-Complex.I) • (P * ((1 / 2 : ℂ) • A) * P)
  have hX_norm : ‖X‖ ≤ ‖A‖ / 2 := by
    simp only [X, norm_smul, norm_neg, Complex.norm_I, one_mul, mul_smul_comm, smul_mul_assoc,
      norm_div, norm_one, Complex.norm_ofNat]
    calc
      1 / 2 * ‖P * A * P‖ ≤ 1 / 2 * (‖P * A‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
      _ ≤ 1 / 2 * ((‖P‖ * ‖A‖) * ‖P‖) := by
        gcongr; exact norm_mul_le _ _
      _ ≤ 1 / 2 * ((1 * ‖A‖) * 1) := by
        gcongr
        · exact hP.norm_le
        · exact hP.norm_le
      _ = ‖A‖ / 2 := by ring
  have hterm_sum : Summable (fun k : ℕ => (k.factorial : ℂ)⁻¹ • X ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ‖X‖ ^ k / (k.factorial : ℝ))
      (Real.summable_pow_div_factorial ‖X‖) fun k => ?_
    rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one]
      exact IsStarProjection.norm_le (1 : B) (IsStarProjection.one B)
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.pos_of_ne_zero hk)) (by positivity)
  have hsplit := hterm_sum.sum_add_tsum_nat_add 2
  rw [← congrFun (NormedSpace.exp_eq_tsum ℂ) X] at hsplit
  have hfin : ∑ k ∈ Finset.range 2, (k.factorial : ℂ)⁻¹ • X ^ k =
      1 - Complex.I • (P * ((1 / 2 : ℂ) • A) * P) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, Nat.factorial_one, pow_one,
      X, neg_smul, sub_eq_add_neg]
  have hdiff : NormedSpace.exp X - (1 - Complex.I • (P * ((1 / 2 : ℂ) • A) * P)) =
      ∑' m : ℕ, ((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2) := by
    rw [← hfin, ← hsplit, add_sub_cancel_left]
  rw [hdiff]
  have hdom : Summable (fun m : ℕ => (1 / 2 * ‖X‖ ^ 2) * (‖X‖ ^ m / (m.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_left _
  have hpt : ∀ m : ℕ, ‖((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2)‖ ≤
      (1 / 2 * ‖X‖ ^ 2) * (‖X‖ ^ m / (m.factorial : ℝ)) := by
    intro m
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖X ^ (m + 2)‖ ≤ ‖X‖ ^ (m + 2) := norm_pow_le' X (by omega)
    have hfac_ge : (2 : ℝ) * (m.factorial : ℝ) ≤ ((m + 2).factorial : ℝ) := by
      have hnat : 2 * m.factorial ≤ (m + 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      exact_mod_cast hnat
    have hinv : (((m + 2).factorial : ℝ))⁻¹ ≤ (2 * (m.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hfac_ge
    calc
      (((m + 2).factorial : ℝ))⁻¹ * ‖X ^ (m + 2)‖
        ≤ (2 * (m.factorial : ℝ))⁻¹ * ‖X‖ ^ (m + 2) := by
          gcongr
      _ = (1 / 2 * ‖X‖ ^ 2) * (‖X‖ ^ m / (m.factorial : ℝ)) := by
          rw [pow_add, mul_inv]; ring
  have htail_norm_sum : Summable (fun m : ℕ => ‖((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hdom
  have hnorm_bound : ‖∑' m : ℕ, ((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2)‖ ≤
      (1 / 2 * ‖X‖ ^ 2) * Real.exp ‖X‖ := by
    calc
      ‖∑' m : ℕ, ((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2)‖
        ≤ ∑' m : ℕ, ‖((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2)‖ :=
          norm_tsum_le_tsum_norm htail_norm_sum
      _ ≤ ∑' m : ℕ, (1 / 2 * ‖X‖ ^ 2) * (‖X‖ ^ m / (m.factorial : ℝ)) :=
          Summable.tsum_le_tsum hpt htail_norm_sum hdom
      _ = (1 / 2 * ‖X‖ ^ 2) * ∑' m : ℕ, ‖X‖ ^ m / (m.factorial : ℝ) := tsum_mul_left
      _ = (1 / 2 * ‖X‖ ^ 2) * Real.exp ‖X‖ := by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  calc
    ‖∑' m : ℕ, ((m + 2).factorial : ℂ)⁻¹ • X ^ (m + 2)‖
      ≤ (1 / 2 * ‖X‖ ^ 2) * Real.exp ‖X‖ := hnorm_bound
    _ ≤ (1 / 2 * (‖A‖ / 2) ^ 2) * Real.exp (‖A‖ / 2) := by gcongr
    _ = (Real.exp (‖A‖ / 2) / 8) * ‖A‖ ^ 2 := by ring

end Papers.arxiv_2404_05810

end
