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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2404_05810.Defs
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Dyson Series Bounds and the Evolution Leakage Bound (Theorem 5 & Appendix A)

This module formalizes Appendix A (`lem:per_term_bound`, `lem:per_term_violation`,
`lem:first_term_violation`, `main.tex:400-525`) and proves Theorem 5 (`thm:hamLeak`,
`main.tex:286-292`) of *Ground State Preparation via Dynamical Cooling* (`arXiv:2404.05810`)
for any unital complex C⋆-algebra (specializing immediately to finite-dimensional Hermitian
matrices with spectral norm as well as bounded operators on arbitrary Hilbert spaces).

## Main results

* `exp_perturbedHamiltonian_eq_interaction` — exact interaction-picture factorization
  `exp(-i t H̃) = exp(-i t REF(P)) * U(t, 0)` where `U(t, 0) = ∑' k, U_k(t, 0)`.
* `per_term_bound` — Lemma 5 (`lem:per_term_bound`):
  `‖U_k(t, 0)‖ ≤ t^k δ^{k/2} / (k! 2^k)`.
* `per_term_violation` — Lemma 6 (`lem:per_term_violation`):
  `‖(1 - P) U_k(t, 0) P‖ ≤ t^{k-1} δ^{k/2} / ((k - 1)! 2)`.
* `first_term_violation` — Lemma 7 (`lem:first_term_violation`):
  `‖(1 - P) U_1(k π, 0) P‖ = 0` for all `k : ℕ`.
* `evolution_leakage_bound_forall_time` — spectral-projection perturbation proof establishing
  `‖(1 - P) exp(-i t H̃) P‖² ≤ (2 / (4 - √δ))² δ ≤ δ` for every `t : ℝ` and `δ ∈ (0, 1)`.
* `evolution_leakage_bound` & `evolution_leakage_bound_matrix` — Theorem 5 (`thm:hamLeak`) at
  `t = π ⌈1 / (π √δ)⌉`.
-/

public section

noncomputable section

open Complex MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Papers.arxiv_2404_05810

/-! ### Interaction-Picture Dyson Series Bridge (`TauCeti.Analysis.ODE.DysonSeries`) -/

/-- The interaction-picture propagator `U(t, 0) = ∑' k, U_k(t, 0)` defined via
`TauCeti.dysonSeriesLeft` on the interaction-picture generator. -/
def interactionPropagator {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (t : ℝ) : B :=
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  TauCeti.dysonSeriesLeft (interactionGenerator P A δ) t

/-- Continuity of the interaction-picture generator `t ↦ interactionGenerator P A δ t`. -/
theorem continuous_interactionGenerator {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) :
    Continuous (interactionGenerator P A δ) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have h1 : Continuous fun t : ℝ =>
      NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
  have h2 : Continuous fun t : ℝ =>
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P) :=
    NormedSpace.exp_continuous.comp
      (((continuous_const.mul Complex.continuous_ofReal).neg).smul continuous_const)
  have heq : interactionGenerator P A δ = fun t : ℝ =>
      (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) •
        (NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)) :=
    funext fun t => interactionGenerator_eq P A δ t
  rw [heq]
  exact continuous_const.smul ((h1.mul continuous_const).mul h2)

/-- Norm bound `‖interactionGenerator P A δ t‖ ≤ √δ / 2` for `‖A‖ ≤ 1` and `IsStarProjection P`. -/
theorem norm_interactionGenerator_le {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hA : ‖A‖ ≤ 1) (δ t : ℝ) :
    ‖interactionGenerator P A δ t‖ ≤ Real.sqrt δ / 2 := by
  rw [interactionGenerator_eq, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he1 : ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P)‖ ≤ 1 :=
    norm_exp_I_mul_reflection_le_one hP t
  have he2 : ‖NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)‖ ≤ 1 := by
    have hneg : -(Complex.I * (t : ℂ)) = Complex.I * ((-t : ℝ) : ℂ) := by push_cast; ring
    rw [hneg]
    exact norm_exp_I_mul_reflection_le_one hP (-t)
  have hprod : ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)‖ ≤ 1 := by
    calc
      ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)‖
        ≤ ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A‖ *
            ‖NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)‖ := norm_mul_le _ _
      _ ≤ (‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P)‖ * ‖A‖) *
            ‖NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  calc
    Real.sqrt δ / 2 * ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • reflection P) * A *
        NormedSpace.exp (-(Complex.I * (t : ℂ)) • reflection P)‖
      ≤ Real.sqrt δ / 2 * 1 := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = Real.sqrt δ / 2 := mul_one _

/-- Bridge identifying `dysonOrderTerm` with `TauCeti.dysonTerm` in the opposite algebra. -/
private theorem dysonOrderTerm_eq_tauCeti {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ)
    (t : ℝ) :
    dysonOrderTerm P A δ k t =
      let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
      MulOpposite.unop
        (TauCeti.dysonTerm (fun s => MulOpposite.op (interactionGenerator P A δ s)) k t) := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  induction k generalizing t with
  | zero =>
    dsimp only
    simp [dysonOrderTerm_zero, TauCeti.dysonTerm_zero]
  | succ k ih =>
    dsimp only at ih ⊢
    rw [dysonOrderTerm_succ, TauCeti.dysonTerm_succ]
    have hcont_op : Continuous (fun s => MulOpposite.op (interactionGenerator P A δ s)) :=
      MulOpposite.continuous_op.comp (continuous_interactionGenerator P A δ)
    have hint : IntervalIntegrable
        (fun s => TauCeti.dysonTerm (fun r => MulOpposite.op (interactionGenerator P A δ r)) k s *
          MulOpposite.op (interactionGenerator P A δ s)) volume 0 t :=
      ((TauCeti.continuous_dysonTerm hcont_op k).mul hcont_op).intervalIntegrable 0 t
    have hmap := (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap
      |>.intervalIntegral_comp_comm hint
    simp only [ContinuousLinearEquiv.coe_coe, MulOpposite.opContinuousLinearEquiv_symm_apply]
      at hmap
    rw [← hmap]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, ih s]

/-- Continuity of `t ↦ dysonOrderTerm P A δ k t`. -/
theorem continuous_dysonOrderTerm {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ) :
    Continuous (dysonOrderTerm P A δ k) := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  have hcont_op : Continuous (fun s => MulOpposite.op (interactionGenerator P A δ s)) :=
    MulOpposite.continuous_op.comp (continuous_interactionGenerator P A δ)
  have heq : dysonOrderTerm P A δ k = fun t =>
      MulOpposite.unop
        (TauCeti.dysonTerm (fun s => MulOpposite.op (interactionGenerator P A δ s)) k t) :=
    funext fun t => dysonOrderTerm_eq_tauCeti P A δ k t
  rw [heq]
  exact MulOpposite.continuous_unop.comp (TauCeti.continuous_dysonTerm hcont_op k)

/-- Derivative `d/dt U_{k+1}(t, 0) = interactionGenerator P A δ t * U_k(t, 0)`. -/
theorem hasDerivAt_dysonOrderTerm_succ {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (k : ℕ)
    (t : ℝ) :
    HasDerivAt (dysonOrderTerm P A δ (k + 1))
      (interactionGenerator P A δ t * dysonOrderTerm P A δ k t) t := by
  have heq : dysonOrderTerm P A δ (k + 1) = fun u =>
      ∫ s in (0 : ℝ)..u, interactionGenerator P A δ s * dysonOrderTerm P A δ k s :=
    funext fun u => dysonOrderTerm_succ P A δ k u
  rw [heq]
  exact (((continuous_interactionGenerator P A δ).mul
    (continuous_dysonOrderTerm P A δ k)).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- Norm convergence of the Dyson series `∑' k, U_k(t, 0) = interactionPropagator P A δ t`. -/
theorem hasSum_dysonOrderTerm {B : Type*} [CStarAlgebra B] (P A : B) (δ : ℝ) (t : ℝ) :
    HasSum (fun k : ℕ => dysonOrderTerm P A δ k t) (interactionPropagator P A δ t) := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  have hcont_op : Continuous (fun s => MulOpposite.op (interactionGenerator P A δ s)) :=
    MulOpposite.continuous_op.comp (continuous_interactionGenerator P A δ)
  have hs := TauCeti.hasSum_dysonSeries hcont_op t
  have hu := (MulOpposite.opContinuousLinearEquiv ℝ (M := B)).symm.toContinuousLinearMap.hasSum hs
  simp only [ContinuousLinearEquiv.coe_coe, MulOpposite.opContinuousLinearEquiv_symm_apply] at hu
  have hval : MulOpposite.unop
      (TauCeti.dysonSeries (fun s => MulOpposite.op (interactionGenerator P A δ s)) t) =
      interactionPropagator P A δ t := by
    rw [← TauCeti.op_dysonSeriesLeft, MulOpposite.unop_op]
    rfl
  rw [hval] at hu
  refine hu.congr_fun fun k => ?_
  exact dysonOrderTerm_eq_tauCeti P A δ k t

/-- Exact interaction-picture factorization:
`exp(-i t H̃) = exp(-i t REF(P)) * U(t, 0)`. -/
theorem exp_perturbedHamiltonian_eq_interaction {B : Type*} [CStarAlgebra B] (P A : B)
    (δ : ℝ) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • perturbedHamiltonian P A δ) =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • reflection P) *
        interactionPropagator P A δ t := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let H0 : B := reflection P
  let Htilde : B := perturbedHamiltonian P A δ
  let f : ℝ → B := fun s =>
    NormedSpace.exp ((Complex.I * (s : ℂ)) • H0) *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • Htilde)
  have hsmul1 : ∀ s : ℝ, (Complex.I * (s : ℂ)) • H0 = s • (Complex.I • H0) := by
    intro s
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  have hsmul2 : ∀ s : ℝ, (-Complex.I * (s : ℂ)) • Htilde = s • ((-Complex.I) • Htilde) := by
    intro s
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  have hd : ∀ s : ℝ, HasDerivAt f (interactionGenerator P A δ s * f s) s := by
    intro s
    have hd1 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((Complex.I * (u : ℂ)) • H0))
        (NormedSpace.exp ((Complex.I * (s : ℂ)) • H0) * (Complex.I • H0)) s := by
      simpa only [hsmul1] using hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H0) s
    have hd2 : HasDerivAt (fun u : ℝ => NormedSpace.exp ((-Complex.I * (u : ℂ)) • Htilde))
        (((-Complex.I) • Htilde) * NormedSpace.exp ((-Complex.I * (s : ℂ)) • Htilde)) s := by
      simpa only [hsmul2] using hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • Htilde) s
    refine (hd1.mul hd2).congr_deriv ?_
    have hexp_inv : NormedSpace.exp (-(Complex.I * (s : ℂ)) • H0) *
        NormedSpace.exp ((Complex.I * (s : ℂ)) • H0) = 1 := by
      rw [neg_smul, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
        neg_add_cancel, NormedSpace.exp_zero]
    have hdiff : Complex.I • H0 + (-Complex.I) • Htilde =
        (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • A := by
      simp only [Htilde, perturbedHamiltonian_eq, H0, smul_add, neg_smul, smul_smul]
      abel_nf
    calc
      NormedSpace.exp ((Complex.I * ↑s) • H0) * (Complex.I • H0) *
          NormedSpace.exp ((-Complex.I * ↑s) • Htilde) +
        NormedSpace.exp ((Complex.I * ↑s) • H0) *
          ((-Complex.I) • Htilde * NormedSpace.exp ((-Complex.I * ↑s) • Htilde))
        = NormedSpace.exp ((Complex.I * ↑s) • H0) * (Complex.I • H0 + (-Complex.I) • Htilde) *
            NormedSpace.exp ((-Complex.I * ↑s) • Htilde) := by noncomm_ring
      _ = NormedSpace.exp ((Complex.I * ↑s) • H0) *
            ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) • A) *
            NormedSpace.exp ((-Complex.I * ↑s) • Htilde) := by rw [hdiff]
      _ = (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) •
            (NormedSpace.exp ((Complex.I * ↑s) • H0) * A *
              (NormedSpace.exp (-(Complex.I * ↑s) • H0) *
                NormedSpace.exp ((Complex.I * ↑s) • H0)) *
              NormedSpace.exp ((-Complex.I * ↑s) • Htilde)) := by
            rw [hexp_inv, mul_one, mul_smul_comm, smul_mul_assoc]
      _ = interactionGenerator P A δ s * f s := by
            rw [interactionGenerator_eq]
            simp only [f, H0, Htilde, smul_mul_assoc, mul_assoc]
  have hsol : f t = interactionPropagator P A δ t := by
    have h := TauCeti.eq_dysonSeriesLeft_mul (continuous_interactionGenerator P A δ) hd t
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0, mul_one] at h
    exact h
  have hexp_cancel : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H0) *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H0) = 1 := by
    have hneg : (-Complex.I * (t : ℂ)) • H0 = -((Complex.I * (t : ℂ)) • H0) := by
      rw [← neg_smul]; congr 1; ring
    rw [hneg, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)), neg_add_cancel,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp ((-Complex.I * ↑t) • Htilde)
      = (NormedSpace.exp ((-Complex.I * ↑t) • H0) * NormedSpace.exp ((Complex.I * ↑t) • H0)) *
          NormedSpace.exp ((-Complex.I * ↑t) • Htilde) := by rw [hexp_cancel, one_mul]
    _ = NormedSpace.exp ((-Complex.I * ↑t) • H0) * f t := by simp only [f, mul_assoc]
    _ = NormedSpace.exp ((-Complex.I * ↑t) • reflection P) * interactionPropagator P A δ t := by
          rw [hsol]

/-! ### Appendix A Lemmas (Lemmas 5–7) -/

/-- **Lemma 5 (`lem:per_term_bound`, `main.tex:400-406`)**:
For Hermitian `A` with `‖A‖ ≤ 1`, projector `P`, `δ ∈ (0, 1)`, `k : ℕ`, and `t ≥ 0`:
`‖U_k(t, 0)‖ ≤ t^k * δ^{k/2} / (k! * 2^k)`. -/
theorem per_term_bound {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (_hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖dysonOrderTerm P A δ k t‖ ≤ t ^ k * δ ^ ((k : ℝ) / 2) / ((k.factorial : ℝ) * 2 ^ k) := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  rw [dysonOrderTerm_eq_tauCeti]
  have hnorm_unop : ∀ x : Bᵐᵒᵖ, ‖MulOpposite.unop x‖ = ‖x‖ := fun _ => rfl
  rw [hnorm_unop]
  have hC : ∀ s : ℝ, |s| ≤ |t| → ‖MulOpposite.op (interactionGenerator P A δ s)‖ ≤
      Real.sqrt δ / 2 := by
    intro s _
    exact norm_interactionGenerator_le hP hA δ s
  have hbound := TauCeti.norm_dysonTerm_le hC k (le_refl |t|)
  have h1 : ‖(1 : Bᵐᵒᵖ)‖ ≤ 1 := by
    change ‖(1 : B)‖ ≤ 1
    exact IsStarProjection.norm_le (1 : B) (IsStarProjection.one B)
  have hpow : (Real.sqrt δ / 2 * |t|) ^ k = t ^ k * δ ^ ((k : ℝ) / 2) / 2 ^ k := by
    rw [abs_of_nonneg ht, mul_pow, div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hδ.le]
    have hexp : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
    rw [hexp]
    ring
  calc
    ‖TauCeti.dysonTerm (fun s => MulOpposite.op (interactionGenerator P A δ s)) k t‖
      ≤ ‖(1 : Bᵐᵒᵖ)‖ * (Real.sqrt δ / 2 * |t|) ^ k / (k.factorial : ℝ) := hbound
    _ ≤ 1 * (Real.sqrt δ / 2 * |t|) ^ k / (k.factorial : ℝ) := by gcongr
    _ = t ^ k * δ ^ ((k : ℝ) / 2) / ((k.factorial : ℝ) * 2 ^ k) := by
          rw [one_mul, hpow, div_div, mul_comm (2 ^ k : ℝ)]

/-- Exact scalar oscillation formula for `(1 - P) * U_1(t, 0) * P`. -/
private theorem one_sub_mul_dysonOrderTerm_one_mul_proj {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (δ t : ℝ) :
    (1 - P) * dysonOrderTerm P A δ 1 t * P =
      ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) *
        ((Complex.exp (2 * Complex.I * (t : ℂ)) - 1) / (2 * Complex.I))) • ((1 - P) * A * P) := by
  rw [dysonOrderTerm_succ]
  have hint : IntervalIntegrable (fun s : ℝ => interactionGenerator P A δ s * (1 : B)) volume 0 t :=
    ((continuous_interactionGenerator P A δ).mul continuous_const).intervalIntegrable 0 t
  have hleft := (ContinuousLinearMap.mul ℂ B (1 - P)).intervalIntegral_comp_comm hint
  have hint2 : IntervalIntegrable (fun s : ℝ => (1 - P) * (interactionGenerator P A δ s * 1))
      volume 0 t :=
    (continuous_const.mul ((continuous_interactionGenerator P A δ).mul
      continuous_const)).intervalIntegrable 0 t
  have hright := ((ContinuousLinearMap.mul ℂ B).flip P).intervalIntegral_comp_comm hint2
  dsimp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hleft hright
  have h1 : (1 - P) * (∫ s in (0 : ℝ)..t, interactionGenerator P A δ s * dysonOrderTerm P A δ 0 s) *
      P = ∫ s in (0 : ℝ)..t, (1 - P) * interactionGenerator P A δ s * P := by
    simp only [dysonOrderTerm_zero]
    rw [← hleft, ← hright]
    refine intervalIntegral.integral_congr fun s _ => by simp only [mul_one, mul_assoc]
  rw [h1]
  have hintegrand : ∀ s : ℝ,
      (1 - P) * interactionGenerator P A δ s * P =
        ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * (s : ℂ))) •
          ((1 - P) * A * P) := by
    intro s
    rw [interactionGenerator_eq, mul_smul_comm, smul_mul_assoc]
    have hL : (1 - P) * NormedSpace.exp ((Complex.I * (s : ℂ)) • reflection P) =
        Complex.exp (Complex.I * (s : ℂ)) • (1 - P) :=
      one_sub_mul_exp_smul_reflection hP (Complex.I * (s : ℂ))
    have hR : NormedSpace.exp (-(Complex.I * (s : ℂ)) • reflection P) * P =
        Complex.exp (Complex.I * (s : ℂ)) • P := by
      have := exp_smul_reflection_mul_proj hP (-(Complex.I * (s : ℂ)))
      simpa only [neg_neg] using this
    calc
      (-Complex.I * ↑(Real.sqrt δ / 2)) •
          ((1 - P) * (NormedSpace.exp ((Complex.I * ↑s) • reflection P) * A *
            NormedSpace.exp (-(Complex.I * ↑s) • reflection P)) * P)
        = (-Complex.I * ↑(Real.sqrt δ / 2)) •
            (((1 - P) * NormedSpace.exp ((Complex.I * ↑s) • reflection P)) * A *
              (NormedSpace.exp (-(Complex.I * ↑s) • reflection P) * P)) := by
          simp only [mul_assoc]
      _ = (-Complex.I * ↑(Real.sqrt δ / 2)) •
            ((Complex.exp (Complex.I * ↑s) • (1 - P)) * A *
              (Complex.exp (Complex.I * ↑s) • P)) := by rw [hL, hR]
      _ = ((-Complex.I * ↑(Real.sqrt δ / 2)) *
            (Complex.exp (Complex.I * ↑s) * Complex.exp (Complex.I * ↑s))) • ((1 - P) * A * P) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ((-Complex.I * ↑(Real.sqrt δ / 2)) * Complex.exp (2 * Complex.I * ↑s)) •
            ((1 - P) * A * P) := by
          rw [← Complex.exp_add]; congr 3; ring
  have hcongr : (∫ s in (0 : ℝ)..t, (1 - P) * interactionGenerator P A δ s * P) =
      ∫ s in (0 : ℝ)..t,
        ((-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * (s : ℂ))) •
          ((1 - P) * A * P) :=
    intervalIntegral.integral_congr fun s _ => hintegrand s
  rw [hcongr]
  have hint_sc : IntervalIntegrable (fun s : ℝ =>
      (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) * Complex.exp (2 * Complex.I * (s : ℂ)))
      volume 0 t :=
    (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 t
  have hsmul := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      ((1 - P) * A * P)).intervalIntegral_comp_comm hint_sc
  dsimp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hsmul
  rw [hsmul]
  congr 1
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Complex.exp (2 * Complex.I * (u : ℂ)) / (2 * Complex.I))
        (Complex.exp (2 * Complex.I * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => 2 * Complex.I * (u : ℂ)) (2 * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 * Complex.I)
    have h2 := (Complex.hasDerivAt_exp _).comp s h1
    have h3 := h2.div_const (2 * Complex.I)
    refine h3.congr_deriv ?_
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp
    field_simp [h2I]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 t)]
  simp [sub_div]

/-- **Lemma 7 (`lem:first_term_violation`, `main.tex:479-500`)**:
Whenever `t = k * π` for `k : ℕ` (in particular `k ∈ ℕ⁺`), the first-order Dyson leakage
vanishes identically: `‖(1 - P) U_1(k π, 0) P‖ = 0`. -/
theorem first_term_violation {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (_hAsa : IsSelfAdjoint A) (_hA : ‖A‖ ≤ 1)
    (δ : ℝ) (k : ℕ) :
    ‖(1 - P) * dysonOrderTerm P A δ 1 ((k : ℝ) * Real.pi) * P‖ = 0 := by
  rw [one_sub_mul_dysonOrderTerm_one_mul_proj hP δ ((k : ℝ) * Real.pi)]
  have hexp : Complex.exp (2 * Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ)) = 1 := by
    have harg : 2 * Complex.I * (((k : ℝ) * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hexp, sub_self, zero_div, mul_zero, zero_smul, norm_zero]

/-- Integration-by-parts bound used in the inductive step of Lemma 6 (`main.tex:459-475`). -/
private theorem norm_integral_exp_two_I_smul_dysonOrderTerm_le {B : Type*} [CStarAlgebra B]
    {P A : B} (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0 : ℝ)..t, Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ k s‖ ≤
      t ^ k * δ ^ ((k : ℝ) / 2) / ((k.factorial : ℝ) * 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  let f : ℝ → ℂ := fun s => Complex.exp (2 * Complex.I * (s : ℂ)) / (2 * Complex.I)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Complex.exp (2 * Complex.I * (s : ℂ))) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => 2 * Complex.I * (u : ℂ)) (2 * Complex.I) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 * Complex.I)
    refine ((Complex.hasDerivAt_exp _).comp s h1 |>.div_const (2 * Complex.I)).congr_deriv ?_
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp
    field_simp [h2I]
  have hprod_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => f u • dysonOrderTerm P A δ (m + 1) u)
        (Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ (m + 1) s +
          f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)) s := by
    intro s _
    have h := (hf_deriv s).fun_smul (hasDerivAt_dysonOrderTerm_succ P A δ m s)
    exact h.congr_deriv (add_comm _ _)
  have hint1 : IntervalIntegrable
      (fun s : ℝ => Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ (m + 1) s)
      volume 0 t :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      (continuous_dysonOrderTerm P A δ (m + 1))).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable
      (fun s : ℝ => f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)) volume 0 t :=
    (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).div_const _).smul
      ((continuous_interactionGenerator P A δ).mul
        (continuous_dysonOrderTerm P A δ m))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, dysonOrderTerm_succ_zero, smul_zero, sub_zero]
    at hftc
  have hibp : (∫ s in (0 : ℝ)..t,
        Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ (m + 1) s) =
      f t • dysonOrderTerm P A δ (m + 1) t -
        ∫ s in (0 : ℝ)..t, f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s) :=
    eq_sub_of_add_eq hftc
  have hf_norm : ∀ s : ℝ, ‖f s‖ = 1 / 2 := by
    intro s
    simp only [f, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [show 2 * Complex.I * (s : ℂ) = (((2 * s : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hterm1 : ‖f t • dysonOrderTerm P A δ (m + 1) t‖ ≤
      (1 / 2 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) /
        (((m + 1).factorial : ℝ) * 2 ^ (m + 1))) := by
    rw [norm_smul, hf_norm]
    exact mul_le_mul_of_nonneg_left (per_term_bound hP hAsa hA hδ (m + 1) ht) (by norm_num)
  have hterm2 : ‖∫ s in (0 : ℝ)..t,
        f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)‖ ≤
      (1 / 2 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) /
        (((m + 1).factorial : ℝ) * 2 ^ (m + 1))) := by
    let C : ℝ := (1 / 2 : ℝ) * (Real.sqrt δ / 2) * (δ ^ ((m : ℝ) / 2) / ((m.factorial : ℝ) * 2 ^ m))
    have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t,
        ‖f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)‖ ≤ C * s ^ m := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1.le
      calc
        ‖f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)‖
          = ‖f s‖ * ‖interactionGenerator P A δ s * dysonOrderTerm P A δ m s‖ := norm_smul _ _
        _ ≤ (1 / 2 : ℝ) * (‖interactionGenerator P A δ s‖ * ‖dysonOrderTerm P A δ m s‖) := by
            rw [hf_norm]
            exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * ((Real.sqrt δ / 2) *
              (s ^ m * δ ^ ((m : ℝ) / 2) / ((m.factorial : ℝ) * 2 ^ m))) := by
            gcongr
            · exact norm_interactionGenerator_le hP hA δ s
            · exact per_term_bound hP hAsa hA hδ m hs0
        _ = C * s ^ m := by simp only [C]; ring
    have hbound_int := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
      (Filter.Eventually.of_forall hpt)
      ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 t)
    refine hbound_int.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    have hpow_δ : Real.sqrt δ * δ ^ ((m : ℝ) / 2) = δ ^ (((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
      congr 1; push_cast; ring
    simp only [C, Nat.factorial_succ, pow_succ]
    push_cast
    have hfac : ((m.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    calc
      1 / 2 * (Real.sqrt δ / 2) * (δ ^ ((m : ℝ) / 2) / ((m.factorial : ℝ) * 2 ^ m)) *
          (t ^ (m + 1) / ((m : ℝ) + 1))
        = (1 / 2) * (t ^ (m + 1) * (Real.sqrt δ * δ ^ ((m : ℝ) / 2)) /
            (((m : ℝ) + 1) * (m.factorial : ℝ) * (2 ^ m * 2))) := by
          field_simp [hfac, hmp1, h2m]
      _ = 1 / 2 * (t ^ (m + 1) * δ ^ (((m : ℝ) + 1) / 2) /
            (((m : ℝ) + 1) * (m.factorial : ℝ) * (2 ^ m * 2))) := by
          rw [hpow_δ]; push_cast; rfl
  have h2pow : (2 : ℝ) ≤ 2 ^ (m + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le m))
  calc
    ‖∫ s in (0 : ℝ)..t, Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ (m + 1) s‖
      = ‖f t • dysonOrderTerm P A δ (m + 1) t -
          ∫ s in (0 : ℝ)..t, f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)‖ := by
        rw [hibp]
    _ ≤ ‖f t • dysonOrderTerm P A δ (m + 1) t‖ +
        ‖∫ s in (0 : ℝ)..t, f s • (interactionGenerator P A δ s * dysonOrderTerm P A δ m s)‖ :=
        norm_sub_le _ _
    _ ≤ t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) / (((m + 1).factorial : ℝ) * 2 ^ (m + 1)) := by
        linarith
    _ ≤ t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) / (((m + 1).factorial : ℝ) * 2) := by
        gcongr

/-- **Lemma 6 (`lem:per_term_violation`, `main.tex:408-477`)**:
For Hermitian `A` with `‖A‖ ≤ 1`, projector `P`, `δ ∈ (0, 1)`, `k ≥ 1`, and `t ≥ 0`:
`‖(1 - P) U_k(t, 0) P‖ ≤ t^{k-1} δ^{k/2} / ((k - 1)! * 2)`. -/
theorem per_term_violation {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    ‖(1 - P) * dysonOrderTerm P A δ k t * P‖ ≤
      t ^ (k - 1) * δ ^ ((k : ℝ) / 2) / (((k - 1).factorial : ℝ) * 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m generalizing t with
  | zero =>
    rw [one_sub_mul_dysonOrderTerm_one_mul_proj hP δ t, norm_smul, norm_mul, norm_mul,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hosc : ‖(Complex.exp (2 * Complex.I * (t : ℂ)) - 1) / (2 * Complex.I)‖ ≤ 1 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      have hnum : ‖Complex.exp (2 * Complex.I * (t : ℂ)) - 1‖ ≤ 2 := by
        calc
          ‖Complex.exp (2 * Complex.I * (t : ℂ)) - 1‖
            ≤ ‖Complex.exp (2 * Complex.I * (t : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [show 2 * Complex.I * (t : ℂ) = (((2 * t : ℝ) : ℂ)) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, norm_one]
          _ = 2 := by norm_num
      linarith
    have hPAP : ‖(1 - P) * A * P‖ ≤ 1 := by
      calc ‖(1 - P) * A * P‖ ≤ ‖(1 - P) * A‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ (‖1 - P‖ * ‖A‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * 1 := by
            gcongr
            · exact hP.one_sub.norm_le
            · exact hP.norm_le
        _ = 1 := by norm_num
    simp only [Nat.succ_sub_one, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul,
      ← Real.sqrt_eq_rpow]
    calc
      Real.sqrt δ / 2 * ‖(Complex.exp (2 * Complex.I * ↑t) - 1) / (2 * Complex.I)‖ *
          ‖(1 - P) * A * P‖
        ≤ Real.sqrt δ / 2 * 1 * 1 := by gcongr
      _ = Real.sqrt δ / 2 := by ring
  | succ m ih =>
    -- Split `1 = (1 - P) + P` inside `U_{m+2}(t, 0) = ∫_0^t G(s) U_{m+1}(s, 0) ds`.
    have hcont_G : Continuous (interactionGenerator P A δ) :=
      continuous_interactionGenerator P A δ
    have hcont_U : Continuous (dysonOrderTerm P A δ (m + 1)) :=
      continuous_dysonOrderTerm P A δ (m + 1)
    have hint_GU : IntervalIntegrable
        (fun s => interactionGenerator P A δ s * dysonOrderTerm P A δ (m + 1) s) volume 0 t :=
      (hcont_G.mul hcont_U).intervalIntegrable 0 t
    have hleft := (ContinuousLinearMap.mul ℂ B (1 - P)).intervalIntegral_comp_comm hint_GU
    have hint_L : IntervalIntegrable
        (fun s => (1 - P) * (interactionGenerator P A δ s * dysonOrderTerm P A δ (m + 1) s))
        volume 0 t :=
      (continuous_const.mul (hcont_G.mul hcont_U)).intervalIntegrable 0 t
    have hright := ((ContinuousLinearMap.mul ℂ B).flip P).intervalIntegral_comp_comm hint_L
    dsimp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hleft hright
    have hmain_eq : (1 - P) * dysonOrderTerm P A δ (m + 2) t * P =
        (∫ s in (0 : ℝ)..t,
          (1 - P) * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P) +
        (∫ s in (0 : ℝ)..t,
          (1 - P) * interactionGenerator P A δ s * (1 - P) *
            dysonOrderTerm P A δ (m + 1) s * P) := by
      rw [dysonOrderTerm_succ, ← hleft, ← hright]
      have hInt1 : IntervalIntegrable (fun s =>
          (1 - P) * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P)
          volume 0 t :=
        ((((continuous_const.mul hcont_G).mul continuous_const).mul hcont_U).mul
          continuous_const).intervalIntegrable 0 t
      have hInt2 : IntervalIntegrable (fun s =>
          (1 - P) * interactionGenerator P A δ s * (1 - P) * dysonOrderTerm P A δ (m + 1) s * P)
          volume 0 t :=
        ((((continuous_const.mul hcont_G).mul continuous_const).mul hcont_U).mul
          continuous_const).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_add hInt1 hInt2]
      refine intervalIntegral.integral_congr fun s _ => ?_
      noncomm_ring
    -- Term 1: pull out `(-I * √δ/2) • ((1 - P) * A * P)` and `* P`, then use IBP lemma.
    have hterm1_eq : (∫ s in (0 : ℝ)..t,
          (1 - P) * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P) =
        (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) •
          (((1 - P) * A * P) *
            (∫ s in (0 : ℝ)..t,
              Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ (m + 1) s) * P) := by
      have hint_eU : IntervalIntegrable (fun s : ℝ =>
          Complex.exp (2 * Complex.I * (s : ℂ)) • dysonOrderTerm P A δ (m + 1) s) volume 0 t :=
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
          hcont_U).intervalIntegrable 0 t
      let L : B →L[ℂ] B :=
        (-Complex.I * ((Real.sqrt δ / 2 : ℝ) : ℂ)) •
          (((ContinuousLinearMap.mul ℂ B).flip P).comp
            (ContinuousLinearMap.mul ℂ B ((1 - P) * A * P)))
      have hL := L.intervalIntegral_comp_comm hint_eU
      simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at hL
      rw [← hL]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [interactionGenerator_eq]
      have hLexp : (1 - P) * NormedSpace.exp ((Complex.I * (s : ℂ)) • reflection P) =
          Complex.exp (Complex.I * (s : ℂ)) • (1 - P) :=
        one_sub_mul_exp_smul_reflection hP (Complex.I * (s : ℂ))
      have hRexp : NormedSpace.exp (-(Complex.I * (s : ℂ)) • reflection P) * P =
          Complex.exp (Complex.I * (s : ℂ)) • P := by
        simpa only [neg_neg] using exp_smul_reflection_mul_proj hP (-(Complex.I * (s : ℂ)))
      have hmid : (1 - P) * (NormedSpace.exp ((Complex.I * (s : ℂ)) • reflection P) * A *
          NormedSpace.exp (-(Complex.I * (s : ℂ)) • reflection P)) * P =
          Complex.exp (2 * Complex.I * (s : ℂ)) • ((1 - P) * A * P) := by
        calc
          (1 - P) * (NormedSpace.exp ((Complex.I * ↑s) • reflection P) * A *
              NormedSpace.exp (-(Complex.I * ↑s) • reflection P)) * P
            = ((1 - P) * NormedSpace.exp ((Complex.I * ↑s) • reflection P)) * A *
                (NormedSpace.exp (-(Complex.I * ↑s) • reflection P) * P) := by simp only [mul_assoc]
          _ = (Complex.exp (Complex.I * ↑s) • (1 - P)) * A *
                (Complex.exp (Complex.I * ↑s) • P) := by rw [hLexp, hRexp]
          _ = (Complex.exp (Complex.I * ↑s) * Complex.exp (Complex.I * ↑s)) • ((1 - P) * A * P) :=
              by simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          _ = Complex.exp (2 * Complex.I * ↑s) • ((1 - P) * A * P) := by
              rw [← Complex.exp_add]; congr 2; ring
      simp only [mul_smul_comm, smul_mul_assoc]
      rw [hmid]
      simp only [smul_mul_assoc, mul_assoc]
    have hpow_δ : Real.sqrt δ * δ ^ (((m + 1 : ℕ) : ℝ) / 2) = δ ^ (((m + 2 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hδ]
      congr 1; push_cast; ring
    have hterm1 : ‖∫ s in (0 : ℝ)..t,
          (1 - P) * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P‖ ≤
        (1 / 2 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) /
          (((m + 1).factorial : ℝ) * 2)) := by
      rw [hterm1_eq, norm_smul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hPAP : ‖(1 - P) * A * P‖ ≤ 1 := by
        calc ‖(1 - P) * A * P‖ ≤ ‖(1 - P) * A‖ * ‖P‖ := norm_mul_le _ _
          _ ≤ (‖1 - P‖ * ‖A‖) * ‖P‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * 1 := by
              gcongr
              · exact hP.one_sub.norm_le
              · exact hP.norm_le
          _ = 1 := by norm_num
      have hibp := norm_integral_exp_two_I_smul_dysonOrderTerm_le hP hAsa hA hδ
        (Nat.succ_pos m) ht
      calc
        Real.sqrt δ / 2 * ‖((1 - P) * A * P) *
            (∫ s in (0 : ℝ)..t,
              Complex.exp (2 * Complex.I * ↑s) • dysonOrderTerm P A δ (m + 1) s) * P‖
          ≤ Real.sqrt δ / 2 * (‖((1 - P) * A * P) *
              (∫ s in (0 : ℝ)..t,
                Complex.exp (2 * Complex.I * ↑s) • dysonOrderTerm P A δ (m + 1) s)‖ * ‖P‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
        _ ≤ Real.sqrt δ / 2 * ((‖(1 - P) * A * P‖ *
              ‖∫ s in (0 : ℝ)..t,
                Complex.exp (2 * Complex.I * ↑s) • dysonOrderTerm P A δ (m + 1) s‖) * ‖P‖) := by
            gcongr; exact norm_mul_le _ _
        _ ≤ Real.sqrt δ / 2 * ((1 * (t ^ (m + 1) * δ ^ (((m + 1 : ℕ) : ℝ) / 2) /
              (((m + 1).factorial : ℝ) * 2))) * 1) := by
            gcongr; exact hP.norm_le
        _ = (1 / 2) * (t ^ (m + 1) * (Real.sqrt δ * δ ^ (((m + 1 : ℕ) : ℝ) / 2)) /
              (((m + 1).factorial : ℝ) * 2)) := by ring
        _ = (1 / 2) * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) /
              (((m + 1).factorial : ℝ) * 2)) := by rw [hpow_δ]
    -- Term 2: use `(1 - P) = (1 - P) * (1 - P)` and the induction hypothesis `ih`.
    have hterm2 : ‖∫ s in (0 : ℝ)..t,
          (1 - P) * interactionGenerator P A δ s * (1 - P) *
            dysonOrderTerm P A δ (m + 1) s * P‖ ≤
        (1 / 2 : ℝ) * (t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) /
          (((m + 1).factorial : ℝ) * 2)) := by
      let C : ℝ := (Real.sqrt δ / 2) * (δ ^ (((m + 1 : ℕ) : ℝ) / 2) / ((m.factorial : ℝ) * 2))
      have hpt : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ‖(1 - P) * interactionGenerator P A δ s * (1 - P) *
            dysonOrderTerm P A δ (m + 1) s * P‖ ≤ C * s ^ m := by
        intro s hs
        have hs0 : 0 ≤ s := hs.1.le
        have hrew : (1 - P) * interactionGenerator P A δ s * (1 - P) *
            dysonOrderTerm P A δ (m + 1) s * P =
            ((1 - P) * interactionGenerator P A δ s) *
              ((1 - P) * dysonOrderTerm P A δ (m + 1) s * P) := by
          simp only [mul_assoc]
        rw [hrew]
        have hG : ‖(1 - P) * interactionGenerator P A δ s‖ ≤ Real.sqrt δ / 2 := by
          calc ‖(1 - P) * interactionGenerator P A δ s‖
              ≤ ‖1 - P‖ * ‖interactionGenerator P A δ s‖ := norm_mul_le _ _
            _ ≤ 1 * (Real.sqrt δ / 2) := by
                gcongr
                · exact hP.one_sub.norm_le
                · exact norm_interactionGenerator_le hP hA δ s
            _ = Real.sqrt δ / 2 := one_mul _
        have hih := ih hs0 (Nat.succ_pos m)
        simp only [Nat.succ_sub_one] at hih
        calc
          ‖((1 - P) * interactionGenerator P A δ s) *
              ((1 - P) * dysonOrderTerm P A δ (m + 1) s * P)‖
            ≤ ‖(1 - P) * interactionGenerator P A δ s‖ *
                ‖(1 - P) * dysonOrderTerm P A δ (m + 1) s * P‖ := norm_mul_le _ _
          _ ≤ (Real.sqrt δ / 2) *
                (s ^ m * δ ^ (((m + 1 : ℕ) : ℝ) / 2) / ((m.factorial : ℝ) * 2)) := by
              gcongr
          _ = C * s ^ m := by simp only [C]; ring
      have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht
        (Filter.Eventually.of_forall hpt)
        ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 t)
      refine hb.trans_eq ?_
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero]
      simp only [C, Nat.factorial_succ]
      push_cast
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc
        Real.sqrt δ / 2 * (δ ^ (((m : ℝ) + 1) / 2) / ((m.factorial : ℝ) * 2)) *
            (t ^ (m + 1) / ((m : ℝ) + 1))
          = 1 / 2 * (t ^ (m + 1) * (Real.sqrt δ * δ ^ (((m + 1 : ℕ) : ℝ) / 2)) /
              (((m : ℝ) + 1) * (m.factorial : ℝ) * 2)) := by
            push_cast; field_simp [hfac, hmp1]
        _ = 1 / 2 * (t ^ (m + 1) * δ ^ (((m : ℝ) + 2) / 2) /
              (((m : ℝ) + 1) * (m.factorial : ℝ) * 2)) := by
            rw [hpow_δ]; push_cast; rfl
    simp only [Nat.succ_sub_one]
    calc
      ‖(1 - P) * dysonOrderTerm P A δ (m + 2) t * P‖
        ≤ ‖∫ s in (0 : ℝ)..t,
            (1 - P) * interactionGenerator P A δ s * P * dysonOrderTerm P A δ (m + 1) s * P‖ +
          ‖∫ s in (0 : ℝ)..t,
            (1 - P) * interactionGenerator P A δ s * (1 - P) *
              dysonOrderTerm P A δ (m + 1) s * P‖ := by
          rw [hmain_eq]; exact norm_add_le _ _
      _ ≤ t ^ (m + 1) * δ ^ (((m + 2 : ℕ) : ℝ) / 2) / (((m + 1).factorial : ℝ) * 2) := by
          linarith

/-! ### Theorem 5: Evolution Leakage Bound (`thm:hamLeak`, `main.tex:286-292`) -/

/-- Spectral gap of the perturbed Hamiltonian `H̃ = REF(P) + (√δ / 2) A`:
no real scalar `λ` with `|λ| < 1 - √δ / 2` lies in `spectrum ℝ H̃`. -/
private theorem notMem_spectrum_perturbedHamiltonian {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hA : ‖A‖ ≤ 1) {δ lam : ℝ}
    (hlam : |lam| < 1 - Real.sqrt δ / 2) :
    lam ∉ spectrum ℝ (perturbedHamiltonian P A δ) := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  have hlam_lt_one : |lam| < 1 := by linarith [Real.sqrt_nonneg δ]
  have h1m : 1 - lam ≠ 0 := by linarith [(abs_lt.mp hlam_lt_one).2]
  have h1p : 1 + lam ≠ 0 := by linarith [(abs_lt.mp hlam_lt_one).1]
  have hdist_pos : 0 < 1 - |lam| := by linarith
  -- Explicit resolvent `R₀ = (1 - lam)⁻¹ • (1 - P) + (-1 - lam)⁻¹ • P` of `REF(P) - lam • 1`.
  let R₀ : B := ((1 - lam)⁻¹ : ℝ) • (1 - P) + ((-1 - lam)⁻¹ : ℝ) • P
  have hdecomp : algebraMap ℝ B lam - reflection P =
      ((lam - 1 : ℝ) : ℝ) • (1 - P) + ((lam + 1 : ℝ) : ℝ) • P := by
    rw [Algebra.algebraMap_eq_smul_one, reflection_eq_one_sub]
    have h2P : (2 : B) * P = P + P := by
      rw [show (2 : B) = 1 + 1 by norm_num, add_mul, one_mul]
    rw [h2P, smul_sub, sub_smul, sub_smul, add_smul]
    simp only [one_smul]
    abel
  have hne_neg : -1 - lam ≠ 0 := fun h => h1p (by linarith)
  have hR₀_mul : R₀ * (algebraMap ℝ B lam - reflection P) = -1 := by
    rw [hdecomp]
    simp only [R₀, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hP.one_sub.isIdempotentElem.eq, hP.isIdempotentElem.eq, hP.one_sub_mul_self,
      hP.mul_one_sub_self, smul_zero, add_zero, zero_add]
    have ha : (lam - 1) * (1 - lam)⁻¹ = -1 := by field_simp [h1m]; ring
    have hb : lam * (-1 - lam)⁻¹ + 1 * (-1 - lam)⁻¹ = -1 := by field_simp [hne_neg]; ring
    rw [ha, hb, neg_smul, neg_smul, one_smul, one_smul]
    abel
  have hR₀_mul' : (algebraMap ℝ B lam - reflection P) * R₀ = -1 := by
    rw [hdecomp]
    simp only [R₀, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      hP.one_sub.isIdempotentElem.eq, hP.isIdempotentElem.eq, hP.one_sub_mul_self,
      hP.mul_one_sub_self, smul_zero, add_zero, zero_add]
    have ha : (1 - lam)⁻¹ * (lam - 1) = -1 := by field_simp [h1m]; ring
    have hb : (-1 - lam)⁻¹ * lam + (-1 - lam)⁻¹ * 1 = -1 := by field_simp [hne_neg]; ring
    rw [ha, hb, neg_smul, neg_smul, one_smul, one_smul]
    abel
  -- C⋆-norm bound `‖R₀‖ ≤ (1 - |lam|)⁻¹` via `cfc` on `P`.
  have hR₀_norm : ‖R₀‖ ≤ (1 - |lam|)⁻¹ := by
    have hPsa : IsSelfAdjoint P := hP.isSelfAdjoint
    have hcfc : R₀ = cfc (fun x : ℝ => (1 - lam)⁻¹ * (1 - x) + (-1 - lam)⁻¹ * x) P := by
      have hc1 : ContinuousOn (fun x : ℝ => 1 - x) (spectrum ℝ P) :=
        continuousOn_const.sub continuousOn_id
      have hc2 : ContinuousOn (fun x : ℝ => (1 - lam)⁻¹ * (1 - x)) (spectrum ℝ P) :=
        continuousOn_const.mul hc1
      have hc3 : ContinuousOn (fun x : ℝ => (-1 - lam)⁻¹ * x) (spectrum ℝ P) :=
        continuousOn_const.mul continuousOn_id
      rw [cfc_add (f := fun x : ℝ => (1 - lam)⁻¹ * (1 - x))
          (g := fun x : ℝ => (-1 - lam)⁻¹ * x) (a := P) hc2 hc3]
      rw [cfc_const_mul (1 - lam)⁻¹ (fun x : ℝ => 1 - x) P hc1]
      rw [cfc_const_mul (-1 - lam)⁻¹ (fun x : ℝ => x) P continuousOn_id]
      rw [cfc_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x) (a := P)
          continuousOn_const continuousOn_id]
      rw [cfc_const (1 : ℝ) P, map_one, cfc_id' ℝ P]
    rw [hcfc]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    have hx01 : x = 0 ∨ x = 1 := by
      have hspec := cfc_map_spectrum (f := fun t : ℝ => t * t - t) (a := P)
        (hf := (continuousOn_id.mul continuousOn_id).sub continuousOn_id)
      have hzero : cfc (fun t : ℝ => t * t - t) P = 0 := by
        rw [cfc_sub (f := fun t : ℝ => t * t) (g := fun t : ℝ => t) (a := P)
            (continuousOn_id.mul continuousOn_id) continuousOn_id,
          cfc_mul (f := fun t : ℝ => t) (g := fun t : ℝ => t) (a := P)
            continuousOn_id continuousOn_id,
          cfc_id' ℝ P, hP.isIdempotentElem.eq, sub_self]
      have hmem : x * x - x ∈ spectrum ℝ (0 : B) := by
        rw [← hzero, hspec]; exact ⟨x, hx, rfl⟩
      have h0 : x * x - x = 0 := by
        by_contra hne
        rw [spectrum.mem_iff, sub_zero] at hmem
        exact hmem ((isUnit_iff_ne_zero.mpr hne).map (algebraMap ℝ B))
      have hfac : x * (x - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0' | h1'
      · exact Or.inl h0'
      · exact Or.inr (sub_eq_zero.mp h1')
    rcases hx01 with rfl | rfl
    · simp only [sub_zero, mul_one, mul_zero, add_zero, Real.norm_eq_abs, abs_inv]
      rw [inv_le_inv₀ (abs_pos.mpr h1m) hdist_pos]
      rw [abs_of_pos (a := 1 - lam) (by linarith [(abs_lt.mp hlam_lt_one).2])]
      linarith [le_abs_self lam]
    · simp only [sub_self, mul_zero, zero_add, mul_one, Real.norm_eq_abs, abs_inv]
      rw [inv_le_inv₀ (abs_pos.mpr hne_neg) hdist_pos]
      rw [abs_of_neg (a := -1 - lam) (by linarith [(abs_lt.mp hlam_lt_one).1])]
      linarith [neg_abs_le lam]
  -- Neumann series: `‖R₀ * V‖ < 1`, so `1 + R₀ * V` is a unit, hence `lam • 1 - H̃` is a unit.
  let V : B := ((Real.sqrt δ / 2 : ℝ) : ℂ) • A
  have hV_norm : ‖V‖ ≤ Real.sqrt δ / 2 := by
    rw [show V = (Real.sqrt δ / 2 : ℝ) • A by
      simp only [V]; rw [Complex.coe_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc Real.sqrt δ / 2 * ‖A‖ ≤ Real.sqrt δ / 2 * 1 :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = Real.sqrt δ / 2 := mul_one _
  have hRV_lt : ‖R₀ * V‖ < 1 := by
    calc ‖R₀ * V‖ ≤ ‖R₀‖ * ‖V‖ := norm_mul_le _ _
      _ ≤ (1 - |lam|)⁻¹ * (Real.sqrt δ / 2) :=
          mul_le_mul hR₀_norm hV_norm (norm_nonneg _) (by positivity)
      _ < 1 := by
          rw [inv_mul_lt_one₀ hdist_pos]
          linarith
  have hu_neumann : IsUnit (1 + R₀ * V) := by
    have h1 := isUnit_one_sub_of_norm_lt_one (x := -(R₀ * V)) (by rwa [norm_neg])
    simpa only [sub_neg_eq_add] using h1
  have hu_R₀ : IsUnit (algebraMap ℝ B lam - reflection P) := by
    refine ⟨⟨algebraMap ℝ B lam - reflection P, -R₀, ?_, ?_⟩, rfl⟩
    · rw [mul_neg, hR₀_mul', neg_neg]
    · rw [neg_mul, hR₀_mul, neg_neg]
  have hfactor : algebraMap ℝ B lam - perturbedHamiltonian P A δ =
      (algebraMap ℝ B lam - reflection P) * (1 + R₀ * V) := by
    rw [perturbedHamiltonian_eq]
    calc
      algebraMap ℝ B lam - (reflection P + V)
        = (algebraMap ℝ B lam - reflection P) - V := by abel
      _ = (algebraMap ℝ B lam - reflection P) * 1 + (-1) * V := by
            rw [mul_one, neg_one_mul, sub_eq_add_neg]
      _ = (algebraMap ℝ B lam - reflection P) * 1 +
            ((algebraMap ℝ B lam - reflection P) * R₀) * V := by rw [hR₀_mul']
      _ = (algebraMap ℝ B lam - reflection P) * (1 + R₀ * V) := by noncomm_ring
  rw [spectrum.mem_iff, not_not, hfactor]
  exact hu_R₀.mul hu_neumann

/-- **All-Time Evolution Leakage Bound (stronger general form of Theorem 5)**:
In any unital C⋆-algebra `B`, for any star projection `P`, self-adjoint `A` with `‖A‖ ≤ 1`,
`δ ∈ (0, 1)`, and ANY evolution time `t : ℝ`,
`‖(1 - P) * exp(-i t H̃) * P‖² ≤ (2 / (4 - √δ))² * δ ≤ δ`. -/
theorem evolution_leakage_bound_forall_time {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℝ) :
    ‖(1 - P) * NormedSpace.exp ((-Complex.I * (t : ℂ)) • perturbedHamiltonian P A δ) * P‖ ^ 2 ≤
      δ := by
  let _ : NormedAlgebra ℝ B := NormedAlgebra.restrictScalars ℝ ℂ B
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let Htilde : B := perturbedHamiltonian P A δ
  let V : B := ((Real.sqrt δ / 2 : ℝ) : ℂ) • A
  have hHsa : IsSelfAdjoint Htilde := by
    simp only [IsSelfAdjoint, Htilde, perturbedHamiltonian_eq, star_add,
      (isSelfAdjoint_reflection hP).star_eq, star_smul, hAsa.star_eq, Complex.star_def,
      Complex.conj_ofReal]
  have hsqrt_lt : Real.sqrt δ < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hgap_pos : 0 < 1 - Real.sqrt δ / 2 := by linarith
  have hspec_gap : ∀ x ∈ spectrum ℝ Htilde, 1 - Real.sqrt δ / 2 ≤ |x| := by
    intro x hx
    by_contra hlt
    push Not at hlt
    exact notMem_spectrum_perturbedHamiltonian hP hA hlt hx
  have hspec_disj : ∀ x ∈ spectrum ℝ Htilde, x ≠ 0 := by
    intro x hx h0
    have := hspec_gap x hx
    rw [h0, abs_zero] at this
    linarith
  -- Define spectral projection `Q = cfc f Htilde` onto `(-∞, 0]`, and resolvent pieces `g, h`.
  let f : ℝ → ℝ := fun x => if x ≤ 0 then 1 else 0
  let g : ℝ → ℝ := fun x => if x ≤ 0 then (1 - x)⁻¹ else 0
  let h : ℝ → ℝ := fun x => if x ≤ 0 then 0 else (1 + x)⁻¹
  have hf_cont : ContinuousOn f (spectrum ℝ Htilde) := by
    intro x hx
    have hx0 := hspec_disj x hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · exact ((continuousAt_const (y := (1 : ℝ))).congr
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg)
          fun y hy => by simp [f, le_of_lt hy])).continuousWithinAt
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos)
          fun y hy => by simp [f, not_le.mpr hy])).continuousWithinAt
  have hg_cont : ContinuousOn g (spectrum ℝ Htilde) := by
    intro x hx
    have hx0 := hspec_disj x hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · have h1x : 1 - x ≠ 0 := by linarith
      exact (((continuousAt_const.sub continuousAt_id).inv₀ h1x).congr
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg)
          fun y hy => by simp [g, le_of_lt hy])).continuousWithinAt
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos)
          fun y hy => by simp [g, not_le.mpr hy])).continuousWithinAt
  have hh_cont : ContinuousOn h (spectrum ℝ Htilde) := by
    intro x hx
    have hx0 := hspec_disj x hx
    rcases lt_or_gt_of_ne hx0 with hneg | hpos
    · exact ((continuousAt_const (y := (0 : ℝ))).congr
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg)
          fun y hy => by simp [h, le_of_lt hy])).continuousWithinAt
    · have h1x : 1 + x ≠ 0 := by linarith
      exact (((continuousAt_const.add continuousAt_id).inv₀ h1x).congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos)
          fun y hy => by simp [h, not_le.mpr hy])).continuousWithinAt
  let Q : B := cfc f Htilde
  have hQ_proj : IsStarProjection Q := by
    rw [isStarProjection_iff']
    constructor
    · rw [← cfc_mul (f := f) (g := f) (a := Htilde) hf_cont hf_cont]
      refine cfc_congr fun x _ => ?_
      simp only [f]; split_ifs <;> norm_num
    · rw [← cfc_star (f := f) (a := Htilde)]
      refine cfc_congr fun x _ => ?_
      simp [f]
  have hQ_comm_H : Commute Q Htilde := by
    have h1 := cfc_commute_cfc f id Htilde
    rwa [cfc_id ℝ Htilde] at h1
  have hQ_comm_U : Commute Q (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Htilde)) := by
    have h1 : Commute Q ((-Complex.I * (t : ℂ)) • Htilde) := hQ_comm_H.smul_right _
    exact h1.exp_right
  have h1Q_comm_U : Commute (1 - Q) (NormedSpace.exp ((-Complex.I * (t : ℂ)) • Htilde)) :=
    (Commute.one_left _).sub_left hQ_comm_U
  -- Resolvent identities for `(1 - Htilde) Q` and `(1 + Htilde) (1 - Q)`.
  have hres_neg : (1 - Htilde) * Q * cfc g Htilde = Q := by
    have hc1m : ContinuousOn (fun x : ℝ => 1 - x) (spectrum ℝ Htilde) :=
      continuousOn_const.sub continuousOn_id
    have h1H : 1 - Htilde = cfc (fun x : ℝ => 1 - x) Htilde := by
      rw [cfc_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x) (a := Htilde)
          continuousOn_const continuousOn_id,
        cfc_const (1 : ℝ) Htilde, map_one, cfc_id' ℝ Htilde]
    rw [h1H, ← cfc_mul (f := fun x : ℝ => 1 - x) (g := f) (a := Htilde) hc1m hf_cont,
      ← cfc_mul (f := fun x : ℝ => (1 - x) * f x) (g := g) (a := Htilde)
        (hc1m.mul hf_cont) hg_cont]
    refine cfc_congr fun x hx => ?_
    simp only [f, g]
    split_ifs with hle
    · have h1x : 1 - x ≠ 0 := by linarith
      field_simp [h1x]
    · ring
  have hres_pos : (1 + Htilde) * (1 - Q) * cfc h Htilde = 1 - Q := by
    have hc1p : ContinuousOn (fun x : ℝ => 1 + x) (spectrum ℝ Htilde) :=
      continuousOn_const.add continuousOn_id
    have hc1mf : ContinuousOn (fun x : ℝ => 1 - f x) (spectrum ℝ Htilde) :=
      continuousOn_const.sub hf_cont
    have h1H : 1 + Htilde = cfc (fun x : ℝ => 1 + x) Htilde := by
      rw [cfc_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x) (a := Htilde)
          continuousOn_const continuousOn_id,
        cfc_const (1 : ℝ) Htilde, map_one, cfc_id' ℝ Htilde]
    have h1Q : 1 - Q = cfc (fun x : ℝ => 1 - f x) Htilde := by
      rw [cfc_sub (f := fun _ : ℝ => (1 : ℝ)) (g := f) (a := Htilde)
          continuousOn_const hf_cont,
        cfc_const (1 : ℝ) Htilde, map_one]
    rw [h1H, h1Q, ← cfc_mul (f := fun x : ℝ => 1 + x) (g := fun x : ℝ => 1 - f x) (a := Htilde)
        hc1p hc1mf,
      ← cfc_mul (f := fun x : ℝ => (1 + x) * (1 - f x)) (g := h) (a := Htilde)
        (hc1p.mul hc1mf) hh_cont]
    refine cfc_congr fun x hx => ?_
    simp only [f, h]
    split_ifs with hle
    · ring
    · have h1x : 1 + x ≠ 0 := by linarith
      field_simp [h1x]
  -- Norm bounds on `cfc g Htilde`, `cfc h Htilde`, and `V`.
  have hdenom_pos : 0 < 2 - Real.sqrt δ / 2 := by linarith
  have hnorm_g : ‖cfc g Htilde‖ ≤ (2 - Real.sqrt δ / 2)⁻¹ := by
    refine norm_cfc_le (by positivity) fun x hx => ?_
    have hgap := hspec_gap x hx
    simp only [g, Real.norm_eq_abs]
    split_ifs with hle
    · have hxle : x ≤ -(1 - Real.sqrt δ / 2) := by
        rw [abs_of_nonpos hle] at hgap; linarith
      have h1x : 2 - Real.sqrt δ / 2 ≤ 1 - x := by linarith
      rw [abs_inv, abs_of_pos (by linarith)]
      exact inv_anti₀ hdenom_pos h1x
    · rw [abs_zero]; positivity
  have hnorm_h : ‖cfc h Htilde‖ ≤ (2 - Real.sqrt δ / 2)⁻¹ := by
    refine norm_cfc_le (by positivity) fun x hx => ?_
    have hgap := hspec_gap x hx
    simp only [h, Real.norm_eq_abs]
    split_ifs with hle
    · rw [abs_zero]; positivity
    · push Not at hle
      have hxge : 1 - Real.sqrt δ / 2 ≤ x := by
        rw [abs_of_pos hle] at hgap; linarith
      have h1x : 2 - Real.sqrt δ / 2 ≤ 1 + x := by linarith
      rw [abs_inv, abs_of_pos (by linarith)]
      exact inv_anti₀ hdenom_pos h1x
  have hV_norm : ‖V‖ ≤ Real.sqrt δ / 2 := by
    rw [show V = (Real.sqrt δ / 2 : ℝ) • A by simp only [V]; rw [Complex.coe_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc Real.sqrt δ / 2 * ‖A‖ ≤ Real.sqrt δ / 2 * 1 :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = Real.sqrt δ / 2 := mul_one _
  -- Davis-Kahan off-diagonal bounds on `(1 - P) * Q` and `(1 - Q) * P`.
  have h1PQ_eq : (1 - P) * Q = -((1 - P) * V * Q * cfc g Htilde) := by
    have hcomm1 : (1 - P) * (1 - Htilde) = -((1 - P) * V) := by
      have h1P_H0 : (1 - P) * reflection P = 1 - P := one_sub_mul_reflection hP
      simp only [Htilde, perturbedHamiltonian_eq]
      calc (1 - P) * (1 - (reflection P + V))
          = (1 - P) - (1 - P) * reflection P - (1 - P) * V := by noncomm_ring
        _ = (1 - P) - (1 - P) - (1 - P) * V := by rw [h1P_H0]
        _ = -((1 - P) * V) := by abel
    calc
      (1 - P) * Q = (1 - P) * ((1 - Htilde) * Q * cfc g Htilde) := by rw [hres_neg]
      _ = ((1 - P) * (1 - Htilde)) * Q * cfc g Htilde := by simp only [mul_assoc]
      _ = -((1 - P) * V) * Q * cfc g Htilde := by rw [hcomm1]
      _ = -((1 - P) * V * Q * cfc g Htilde) := by simp only [neg_mul]
  have h1PQ_norm : ‖(1 - P) * Q‖ ≤ (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by
    rw [h1PQ_eq, norm_neg]
    calc
      ‖(1 - P) * V * Q * cfc g Htilde‖
        ≤ ‖(1 - P) * V * Q‖ * ‖cfc g Htilde‖ := norm_mul_le _ _
      _ ≤ (‖(1 - P) * V‖ * ‖Q‖) * ‖cfc g Htilde‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖1 - P‖ * ‖V‖) * ‖Q‖) * ‖cfc g Htilde‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((1 * (Real.sqrt δ / 2)) * 1) * (2 - Real.sqrt δ / 2)⁻¹ := by
          gcongr
          · exact hP.one_sub.norm_le
          · exact hQ_proj.norm_le
      _ = (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by ring
  have hP1Q_eq : P * (1 - Q) = P * V * (1 - Q) * cfc h Htilde := by
    have hP_H0 : P * reflection P = -P := proj_mul_reflection hP
    have hcomm2 : P * (1 + Htilde) = P * V := by
      simp only [Htilde, perturbedHamiltonian_eq]
      calc P * (1 + (reflection P + V)) = P + P * reflection P + P * V := by noncomm_ring
        _ = P + (-P) + P * V := by rw [hP_H0]
        _ = P * V := by abel
    calc
      P * (1 - Q) = P * ((1 + Htilde) * (1 - Q) * cfc h Htilde) := by rw [hres_pos]
      _ = (P * (1 + Htilde)) * (1 - Q) * cfc h Htilde := by simp only [mul_assoc]
      _ = P * V * (1 - Q) * cfc h Htilde := by rw [hcomm2]
  have h1QP_norm : ‖(1 - Q) * P‖ ≤ (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by
    have hstar : star (P * (1 - Q)) = (1 - Q) * P := by
      rw [star_mul, hP.isSelfAdjoint.star_eq, hQ_proj.one_sub.isSelfAdjoint.star_eq]
    rw [← hstar, norm_star, hP1Q_eq]
    calc
      ‖P * V * (1 - Q) * cfc h Htilde‖
        ≤ ‖P * V * (1 - Q)‖ * ‖cfc h Htilde‖ := norm_mul_le _ _
      _ ≤ (‖P * V‖ * ‖1 - Q‖) * ‖cfc h Htilde‖ :=
          mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ ((‖P‖ * ‖V‖) * ‖1 - Q‖) * ‖cfc h Htilde‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ ≤ ((1 * (Real.sqrt δ / 2)) * 1) * (2 - Real.sqrt δ / 2)⁻¹ := by
          gcongr
          · exact hP.norm_le
          · exact hQ_proj.one_sub.norm_le
      _ = (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by ring
  -- Unitarity norm bound `‖exp(-i t H̃)‖ ≤ 1`.
  let U : B := NormedSpace.exp ((-Complex.I * (t : ℂ)) • Htilde)
  have hU_norm : ‖U‖ ≤ 1 := by
    have hu : U * star U = 1 := by
      simp only [U, NormedSpace.star_exp, star_smul, hHsa.star_eq, star_mul',
        Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, neg_neg]
      have harg : (Complex.I * (t : ℂ)) • Htilde = -((-Complex.I * (t : ℂ)) • Htilde) := by
        rw [← neg_smul]; congr 1; ring
      rw [harg, ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
        add_neg_cancel, NormedSpace.exp_zero]
    have hsq : ‖U‖ ^ 2 ≤ 1 := by
      rw [sq, ← CStarRing.norm_self_mul_star, hu]
      exact IsStarProjection.norm_le (1 : B) (IsStarProjection.one B)
    nlinarith [norm_nonneg U]
  -- Split `1 = Q + (1 - Q)` and commute `Q` with `U`.
  have hsplit : (1 - P) * U * P =
      ((1 - P) * Q) * U * (Q * P) + ((1 - P) * (1 - Q)) * U * ((1 - Q) * P) := by
    have hQ2 : Q * U = Q * U * Q := by
      calc Q * U = (Q * Q) * U := by rw [hQ_proj.isIdempotentElem.eq]
        _ = Q * (Q * U) := by rw [mul_assoc]
        _ = Q * (U * Q) := by rw [hQ_comm_U.eq]
        _ = Q * U * Q := by rw [mul_assoc]
    have h1Q2 : (1 - Q) * U = (1 - Q) * U * (1 - Q) := by
      calc (1 - Q) * U = ((1 - Q) * (1 - Q)) * U := by rw [hQ_proj.one_sub.isIdempotentElem.eq]
        _ = (1 - Q) * ((1 - Q) * U) := by rw [mul_assoc]
        _ = (1 - Q) * (U * (1 - Q)) := by rw [h1Q_comm_U.eq]
        _ = (1 - Q) * U * (1 - Q) := by rw [mul_assoc]
    calc
      (1 - P) * U * P = (1 - P) * ((Q + (1 - Q)) * U) * P := by simp
      _ = (1 - P) * (Q * U) * P + (1 - P) * ((1 - Q) * U) * P := by noncomm_ring
      _ = (1 - P) * (Q * U * Q) * P + (1 - P) * ((1 - Q) * U * (1 - Q)) * P := by
          rw [← hQ2, ← h1Q2]
      _ = ((1 - P) * Q) * U * (Q * P) + ((1 - P) * (1 - Q)) * U * ((1 - Q) * P) := by
          simp only [mul_assoc]
  have hleak_norm : ‖(1 - P) * U * P‖ ≤ Real.sqrt δ := by
    have hQP : ‖Q * P‖ ≤ 1 := by
      calc ‖Q * P‖ ≤ ‖Q‖ * ‖P‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by
            gcongr
            · exact hQ_proj.norm_le
            · exact hP.norm_le
        _ = 1 := one_mul 1
    have h1P1Q : ‖(1 - P) * (1 - Q)‖ ≤ 1 := by
      calc ‖(1 - P) * (1 - Q)‖ ≤ ‖1 - P‖ * ‖1 - Q‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := by
            gcongr
            · exact hP.one_sub.norm_le
            · exact hQ_proj.one_sub.norm_le
        _ = 1 := one_mul 1
    have h1 : ‖((1 - P) * Q) * U * (Q * P)‖ ≤ (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by
      calc
        ‖((1 - P) * Q) * U * (Q * P)‖
          ≤ ‖((1 - P) * Q) * U‖ * ‖Q * P‖ := norm_mul_le _ _
        _ ≤ (‖(1 - P) * Q‖ * ‖U‖) * ‖Q * P‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (((Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹) * 1) * 1 := by gcongr
        _ = (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by ring
    have h2 : ‖((1 - P) * (1 - Q)) * U * ((1 - Q) * P)‖ ≤
        (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by
      calc
        ‖((1 - P) * (1 - Q)) * U * ((1 - Q) * P)‖
          ≤ ‖((1 - P) * (1 - Q)) * U‖ * ‖(1 - Q) * P‖ := norm_mul_le _ _
        _ ≤ (‖(1 - P) * (1 - Q)‖ * ‖U‖) * ‖(1 - Q) * P‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (1 * 1) * ((Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹) := by gcongr
        _ = (Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹ := by ring
    have hratio : 2 * ((Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹) ≤ Real.sqrt δ := by
      have hge1 : (1 : ℝ) ≤ 2 - Real.sqrt δ / 2 := by linarith
      have hinv : (2 - Real.sqrt δ / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      calc
        2 * ((Real.sqrt δ / 2) * (2 - Real.sqrt δ / 2)⁻¹)
          = Real.sqrt δ * (2 - Real.sqrt δ / 2)⁻¹ := by ring
        _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg δ)
        _ = Real.sqrt δ := mul_one _
    calc
      ‖(1 - P) * U * P‖
        ≤ ‖((1 - P) * Q) * U * (Q * P)‖ + ‖((1 - P) * (1 - Q)) * U * ((1 - Q) * P)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ ≤ Real.sqrt δ := by linarith
  calc
    ‖(1 - P) * U * P‖ ^ 2 ≤ (Real.sqrt δ) ^ 2 := by
      gcongr
    _ = δ := Real.sq_sqrt hδ0.le

/-- **Theorem 5 (`thm:hamLeak`, Evolution Leakage Bound, `main.tex:286-292`)**:
Let `A` be a self-adjoint operator in a C⋆-algebra `B` with `‖A‖ ≤ 1`, `P` a star projection,
`δ ∈ (0, 1)`, `t = π ⌈1 / (π √δ)⌉`, and `H̃ = REF(P) + (√δ / 2) A`. Then:
`‖(1 - P) * exp(-i t H̃) * P‖² ≤ δ`. -/
theorem evolution_leakage_bound {B : Type*} [CStarAlgebra B] {P A : B}
    (hP : IsStarProjection P) (hAsa : IsSelfAdjoint A) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖(1 - P) *
      NormedSpace.exp ((-Complex.I * (leakageEvolutionTime δ : ℂ)) •
        perturbedHamiltonian P A δ) * P‖ ^ 2 ≤ δ :=
  evolution_leakage_bound_forall_time hP hAsa hA hδ0 hδ1 (leakageEvolutionTime δ)

open scoped Matrix.Norms.L2Operator in
/-- Matrix specialization of **Theorem 5 (`thm:hamLeak`, `main.tex:286-292`)** for
finite-dimensional Hermitian matrices `A : Matrix ι ι ℂ` with spectral norm `‖A‖ ≤ 1` and
orthogonal projector `P`. -/
theorem evolution_leakage_bound_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P A : Matrix ι ι ℂ} (hP : IsStarProjection P) (hA_herm : A.IsHermitian) (hA : ‖A‖ ≤ 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ‖(1 - P) *
      NormedSpace.exp ((-Complex.I * (leakageEvolutionTime δ : ℂ)) •
        perturbedHamiltonian P A δ) * P‖ ^ 2 ≤ δ :=
  evolution_leakage_bound hP hA_herm hA hδ0 hδ1

end Papers.arxiv_2404_05810

end
