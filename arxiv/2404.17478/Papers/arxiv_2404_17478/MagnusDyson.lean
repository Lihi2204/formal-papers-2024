module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna Kirchhoff, Frank K. Wilhelm, Felix
   Motzoi, "Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving",
   arXiv:2404.17478, https://arxiv.org/abs/2404.17478, DOI:
   https://doi.org/10.1103/PRXQuantum.6.010328. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Time Propagation, Dyson–Magnus Relations, and Glauber BCH (`arXiv:2404.17478`, Section II)

This module formalizes Section II.A–B and the Baker–Campbell–Hausdorff (BCH) factorization
of `arXiv:2404.17478` (*Correction Formulas for the Mølmer-Sørensen Gate Under Strong Driving*):

## Main definitions

* `Papers.arxiv_2404_17478.dysonTermP`: the `k`-th time-ordered Dyson term `P_k(T)`
  (`main.tex:106`, Eq. `eq:Dyson terms`), built directly on `TauCeti.dysonTerm` via `MulOpposite`.
* `Papers.arxiv_2404_17478.dysonPropagator`: the Dyson propagator `U(T)` (`main.tex:101`,
  Eq. `eq:Dyson`), built directly on `TauCeti.dysonSeriesLeft`.
* `Papers.arxiv_2404_17478.magnusZ1`, `magnusZ2`, `magnusZ3`: the first three Magnus expansion
  generators `Z_1, Z_2, Z_3` for `U(T) = exp(-i ∑ Z_k(T))` (`main.tex:114–124`, Eqs.
  `eq:Magnus`–`eq:Z def`), with the consistent sign `-i/(2 ℏ^2)` on `Z_2`.
* `Papers.arxiv_2404_17478.magnusZ2Printed`: the literal sign `+i/(2 ℏ^2)` printed in
  `main.tex:121, 165` (for the counterexample comparing against `Z_2 = i P_2`).

## Main results

* `hasSum_dysonTermP`, `hasDerivAt_dysonPropagator`, `dysonPropagator_mem_unitary`: convergence,
  Schrödinger equation, and unitarity of the Dyson propagator.
* `magnusZ1_eq_I_mul_dysonTermP_one`, `magnusZ2_eq_I_mul_dysonTermP_two`,
  `magnusZ3_eq_I_mul_dysonTermP_three`: exact integral identities `Z_k = i P_k` (`k = 1, 2, 3`)
  when `Z_1 = 0` (`main.tex:131–132`, Eq. `eq:Magnus terms for P1=0`).
* `salzman_magnus_dyson_iff`: analytic Salzman relation up to fifth order
  (`main.tex:128–136`, Eq. `eq:Magnus terms for P1=0`) characterizing `Z_2, Z_3, Z_4, Z_5`
  via `exp(-i ∑_{k=2}^5 ε^k Z_k) = 1 + ∑_{k=2}^5 ε^k P_k + O(ε^6)`.
* `magnusZ2_printed_sign_counterexample`: concrete `2 × 2` Hamiltonian with `Z_1 = 0` showing
  that the printed `+i/(2 ℏ^2)` sign in `main.tex:121, 165` yields `-i P_2 ≠ i P_2`.
* `commutator_perturbed_hamiltonian`, `nested_commutator_fourth_order_scaling`: Section II.B
  perturbation expansions (`main.tex:169–188`, Eq. `eq:general comm Z2`).
* `exp_add_of_commute_commutator`: Glauber's BCH factorization
  `exp(x + y) = exp(x) * exp(y) * exp(-(1/2) [x, y])` when `[x, y]` commutes with `x` and `y`
  (used in `main.tex:235`, Eq. `eq:BCH trap`).
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2404_17478

/-! ### Section II.A: Dyson Expansion and Magnus Expansion -/

section DysonMagnus

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]

private def unopCLM : Bᵐᵒᵖ →L[ℝ] B :=
  { toLinearMap := (MulOpposite.opLinearEquiv ℝ (M := B)).symm.toLinearMap
    cont := MulOpposite.continuous_unop }

private lemma unopCLM_apply (x : Bᵐᵒᵖ) : unopCLM x = MulOpposite.unop x := rfl

private lemma integral_const_mul_banach [CompleteSpace B] (a : B) {f : ℝ → B} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) :
    ∫ t in u..v, a * f t = a * ∫ t in u..v, f t :=
  (ContinuousLinearMap.mul ℝ B a).intervalIntegral_comp_comm hf

private lemma integral_mul_const_banach [CompleteSpace B] (a : B) {f : ℝ → B} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) :
    ∫ t in u..v, f t * a = (∫ t in u..v, f t) * a :=
  ((ContinuousLinearMap.mul ℝ B).flip a).intervalIntegral_comp_comm hf

/-- The scaled Schrödinger generator `p(t) = (-i / ℏ) • H(t)` entering the left Dyson series
`U'(t) = p(t) U(t)` (`main.tex:106`). -/
def schrodingerGen (H : ℝ → B) (ℏ : ℝ) (t : ℝ) : B :=
  (-Complex.I / (ℏ : ℂ)) • H t

/-- The `k`-th time-ordered Dyson term `P_k(T)` (`main.tex:106`, Eq. `eq:Dyson terms`), defined
via `TauCeti.dysonTerm` in the opposite algebra so that left-ordered products
`H(t₁) ⋯ H(t_k)` are integrated over `0 ≤ t_k ≤ ⋯ ≤ t₁ ≤ T`. -/
def dysonTermP (H : ℝ → B) (ℏ : ℝ) (k : ℕ) (T : ℝ) : B :=
  MulOpposite.unop (TauCeti.dysonTerm (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) k T)

/-- The Dyson time-evolution propagator `U(T) = 1 + ∑_{k=1}^∞ P_k(T)` (`main.tex:101`,
Eq. `eq:Dyson`), defined directly via `TauCeti.dysonSeriesLeft`. -/
def dysonPropagator (H : ℝ → B) (ℏ : ℝ) (T : ℝ) : B :=
  TauCeti.dysonSeriesLeft (schrodingerGen H ℏ) T

@[simp]
theorem dysonTermP_zero (H : ℝ → B) (ℏ T : ℝ) : dysonTermP H ℏ 0 T = 1 := by
  simp [dysonTermP]

/-- Recursive integral formula for the time-ordered Dyson terms (`main.tex:106`). -/
theorem dysonTermP_succ [CompleteSpace B] {H : ℝ → B} (hH : Continuous H) (ℏ : ℝ) (k : ℕ)
    (T : ℝ) :
    dysonTermP H ℏ (k + 1) T = ∫ t in (0 : ℝ)..T, schrodingerGen H ℏ t * dysonTermP H ℏ k t := by
  unfold dysonTermP
  rw [TauCeti.dysonTerm_succ]
  have hp : Continuous (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) :=
    MulOpposite.continuous_op.comp (continuous_const.smul hH)
  have hint : IntervalIntegrable
      (fun s ↦
        TauCeti.dysonTerm (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) k s *
          MulOpposite.op (schrodingerGen H ℏ s)) volume 0 T :=
    ((TauCeti.continuous_dysonTerm hp k).mul hp).intervalIntegrable 0 T
  have hcomp := (unopCLM (B := B)).intervalIntegral_comp_comm hint
  simpa only [unopCLM_apply, MulOpposite.unop_mul, MulOpposite.unop_op] using hcomp.symm

/-- Explicit formula for `P_1(T) = (-i/ℏ) ∫_0^T H(t) dt` (`main.tex:106`). -/
theorem dysonTermP_one [CompleteSpace B] {H : ℝ → B} (hH : Continuous H) (ℏ T : ℝ) :
    dysonTermP H ℏ 1 T = (-Complex.I / (ℏ : ℂ)) • ∫ t in (0 : ℝ)..T, H t := by
  rw [dysonTermP_succ hH]
  simp only [dysonTermP_zero, mul_one, schrodingerGen, intervalIntegral.integral_smul]

/-- Explicit formula for `P_2(T) = (-i/ℏ)^2 ∫_0^T dt ∫_0^t dτ H(t) H(τ)` (`main.tex:106`). -/
theorem dysonTermP_two [CompleteSpace B] {H : ℝ → B} (hH : Continuous H) (ℏ T : ℝ) :
    dysonTermP H ℏ 2 T =
      (-Complex.I / (ℏ : ℂ)) ^ 2 •
        ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, H t * H τ := by
  rw [dysonTermP_succ hH]
  have h1 : ∀ t : ℝ,
      schrodingerGen H ℏ t * dysonTermP H ℏ 1 t =
        (-Complex.I / (ℏ : ℂ)) ^ 2 • ∫ τ in (0 : ℝ)..t, H t * H τ := by
    intro t
    rw [dysonTermP_one hH, schrodingerGen, smul_mul_smul_comm, sq]
    congr 1
    exact (integral_const_mul_banach (H t) (hH.intervalIntegrable 0 t)).symm
  simp_rw [h1]
  exact intervalIntegral.integral_smul _ _

/-- Explicit formula for `P_3(T) = (-i/ℏ)^3 ∫_0^T dt ∫_0^t dτ ∫_0^τ dτ' H(t) H(τ) H(τ')`
(`main.tex:106`). -/
theorem dysonTermP_three [CompleteSpace B] {H : ℝ → B} (hH : Continuous H) (ℏ T : ℝ) :
    dysonTermP H ℏ 3 T =
      (-Complex.I / (ℏ : ℂ)) ^ 3 •
        ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, H t * (H τ * H τ') := by
  rw [dysonTermP_succ hH]
  have hFc : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, H τ) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hH.intervalIntegrable a b) 0
  have h2 : ∀ t : ℝ,
      schrodingerGen H ℏ t * dysonTermP H ℏ 2 t =
        (-Complex.I / (ℏ : ℂ)) ^ 3 •
          ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, H t * (H τ * H τ') := by
    intro t
    rw [dysonTermP_two hH, schrodingerGen, smul_mul_smul_comm, ← pow_succ']
    congr 1
    have hc_inner : Continuous (fun τ ↦ ∫ τ' in (0 : ℝ)..τ, H τ * H τ') := by
      have heq : (fun τ ↦ ∫ τ' in (0 : ℝ)..τ, H τ * H τ') =
          fun τ ↦ H τ * ∫ τ' in (0 : ℝ)..τ, H τ' :=
        funext fun τ ↦ integral_const_mul_banach (H τ) (hH.intervalIntegrable 0 τ)
      rw [heq]; exact hH.mul hFc
    rw [← integral_const_mul_banach (H t) (hc_inner.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact (integral_const_mul_banach (H t)
      ((continuous_const.mul hH).intervalIntegrable 0 τ)).symm
  simp_rw [h2]
  exact intervalIntegral.integral_smul _ _

@[simp]
theorem dysonPropagator_zero (H : ℝ → B) (ℏ : ℝ) : dysonPropagator H ℏ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The Dyson series `∑_{k=0}^∞ P_k(T)` converges unconditionally to `U(T)` (`main.tex:101`,
Eq. `eq:Dyson`). -/
theorem hasSum_dysonTermP [CompleteSpace B] {H : ℝ → B} (hH : Continuous H) (ℏ T : ℝ) :
    HasSum (fun k ↦ dysonTermP H ℏ k T) (dysonPropagator H ℏ T) := by
  have hp : Continuous (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) :=
    MulOpposite.continuous_op.comp (continuous_const.smul hH)
  have hs := TauCeti.hasSum_dysonSeries hp T
  have hunop := hs.map (unopCLM (B := B)) (unopCLM (B := B)).continuous
  have heq : unopCLM (TauCeti.dysonSeries (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) T) =
      dysonPropagator H ℏ T := by
    rw [unopCLM_apply, ← TauCeti.op_dysonSeriesLeft, MulOpposite.unop_op]
    rfl
  rw [heq] at hunop
  exact hunop

/-- The Dyson propagator solves the time-dependent Schrödinger equation
`U'(t) = (-i/ℏ) H(t) U(t)` (`main.tex:96–106`). -/
theorem hasDerivAt_dysonPropagator [CompleteSpace B] {H : ℝ → B} (hH : Continuous H) (ℏ T : ℝ) :
    HasDerivAt (dysonPropagator H ℏ) (schrodingerGen H ℏ T * dysonPropagator H ℏ T) T :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_const.smul hH) T

/-- If `H(t)` is self-adjoint for all `t`, then the Dyson propagator `U(T)` is unitary. -/
theorem dysonPropagator_mem_unitary [CompleteSpace B] [StarRing B] [ContinuousStar B]
    [StarModule ℂ B] {H : ℝ → B} (hH : Continuous H) (hsa : ∀ t, star (H t) = H t) (ℏ T : ℝ) :
    dysonPropagator H ℏ T ∈ unitary B := by
  have hgen : Continuous (schrodingerGen H ℏ) := continuous_const.smul hH
  have hskew : ∀ t, star (schrodingerGen H ℏ t) = -schrodingerGen H ℏ t := by
    intro t
    unfold schrodingerGen
    rw [star_smul, hsa t, neg_div, star_neg, star_div₀, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, neg_div, neg_neg, neg_smul, neg_neg]
  have hop_cont : Continuous (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) :=
    MulOpposite.continuous_op.comp hgen
  have hop_skew : ∀ t,
      star (MulOpposite.op (schrodingerGen H ℏ t)) = -MulOpposite.op (schrodingerGen H ℏ t) := by
    intro t
    rw [← MulOpposite.op_star, hskew t, MulOpposite.op_neg]
  have hmem := TauCeti.dysonSeries_mem_unitary hop_cont hop_skew T
  have heq : MulOpposite.unop
      (TauCeti.dysonSeries (fun t ↦ MulOpposite.op (schrodingerGen H ℏ t)) T) =
      dysonPropagator H ℏ T := by
    rw [← TauCeti.op_dysonSeriesLeft, MulOpposite.unop_op]
    rfl
  rw [Unitary.mem_iff] at hmem ⊢
  constructor
  · have h := congrArg MulOpposite.unop hmem.2
    rw [MulOpposite.unop_mul, MulOpposite.unop_star, MulOpposite.unop_one, heq] at h
    exact h
  · have h := congrArg MulOpposite.unop hmem.1
    rw [MulOpposite.unop_mul, MulOpposite.unop_star, MulOpposite.unop_one, heq] at h
    exact h

/-- First-order Magnus generator `Z_1(T) = (1/ℏ) ∫_0^T H(t) dt` (`main.tex:120`, Eq. `eq:Z def`). -/
def magnusZ1 (H : ℝ → B) (ℏ T : ℝ) : B :=
  ((1 : ℂ) / (ℏ : ℂ)) • ∫ t in (0 : ℝ)..T, H t

/-- Second-order Magnus generator `Z_2(T) = (-i/(2 ℏ^2)) ∫_0^T dt ∫_0^t dτ [H(t), H(τ)]` for
`U(T) = exp(-i ∑ Z_k(T))` (`main.tex:114, 121, 131`, sign aligned with `Z_2 = i P_2`). -/
def magnusZ2 (H : ℝ → B) (ℏ T : ℝ) : B :=
  (-Complex.I / (2 * (ℏ : ℂ) ^ 2)) •
    ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, (H t * H τ - H τ * H t)

/-- The literal printed sign `+i/(2 ℏ^2)` for `Z_2` in `main.tex:121, 165` (equal to `-magnusZ2`,
used to state the Case-1 discrepancy witness). -/
def magnusZ2Printed (H : ℝ → B) (ℏ T : ℝ) : B :=
  (Complex.I / (2 * (ℏ : ℂ) ^ 2)) •
    ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, (H t * H τ - H τ * H t)

/-- Third-order Magnus generator `Z_3(T)` (`main.tex:122`, Eq. `eq:Z def`). -/
def magnusZ3 (H : ℝ → B) (ℏ T : ℝ) : B :=
  (-(1 : ℂ) / (6 * (ℏ : ℂ) ^ 3)) •
    ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
      (((H t * H τ - H τ * H t) * H τ' - H τ' * (H t * H τ - H τ * H t)) +
        (H t * (H τ * H τ' - H τ' * H τ) - (H τ * H τ' - H τ' * H τ) * H t))

/-- Exact identity `Z_1 = i P_1` (`main.tex:127`). -/
theorem magnusZ1_eq_I_mul_dysonTermP_one [CompleteSpace B] {H : ℝ → B} (hH : Continuous H)
    (ℏ T : ℝ) :
    magnusZ1 H ℏ T = Complex.I • dysonTermP H ℏ 1 T := by
  rw [magnusZ1, dysonTermP_one hH, smul_smul]
  congr 1
  ring_nf
  simp

private lemma primitive_hasDerivAt [CompleteSpace B] {f : ℝ → B} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, f s) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

private lemma continuous_primitive_zero {f : ℝ → B} (hf : Continuous f) :
    Continuous (fun x ↦ ∫ s in (0 : ℝ)..x, f s) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0

/-- Triangle-swap identity proved via the 1D fundamental theorem of calculus:
`∫_0^T ∫_0^t H(t) H(τ) + ∫_0^T ∫_0^t H(τ) H(t) = (∫_0^T H)^2`. -/
private lemma integral_triangle_add_swap [CompleteSpace B] {H : ℝ → B} (hH : Continuous H)
    (T : ℝ) :
    (∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, H t * H τ) +
        (∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, H τ * H t) =
      (∫ t in (0 : ℝ)..T, H t) * (∫ t in (0 : ℝ)..T, H t) := by
  let F : ℝ → B := fun t ↦ ∫ s in (0 : ℝ)..t, H s
  have hF : ∀ t, HasDerivAt F (H t) t := primitive_hasDerivAt hH
  have hFc : Continuous F := continuous_primitive_zero hH
  have hprod : ∀ t, HasDerivAt (fun x ↦ F x * F x) (H t * F t + F t * H t) t :=
    fun t ↦ (hF t).mul (hF t)
  have hint : IntervalIntegrable (fun t ↦ H t * F t + F t * H t) volume 0 T :=
    ((hH.mul hFc).add (hFc.mul hH)).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprod t) hint
  simp only [F, intervalIntegral.integral_same, mul_zero, sub_zero] at hftc
  have hadd := intervalIntegral.integral_add (μ := volume)
    (f := fun y ↦ H y * F y) (g := fun y ↦ F y * H y)
    ((hH.mul hFc).intervalIntegrable 0 T) ((hFc.mul hH).intervalIntegrable 0 T)
  rw [← hftc]
  change _ = ∫ y in (0 : ℝ)..T, H y * F y + F y * H y
  rw [hadd]
  congr 1
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact integral_const_mul_banach (H t) (hH.intervalIntegrable 0 t)
  · refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact integral_mul_const_banach (H t) (hH.intervalIntegrable 0 t)

/-- Exact second-order Magnus–Dyson relation: when `∫_0^T H(t) dt = 0` (i.e. `Z_1 = 0`),
`Z_2(T) = i P_2(T)` (`main.tex:131`, Eq. `eq:Magnus terms for P1=0`). -/
theorem magnusZ2_eq_I_mul_dysonTermP_two [CompleteSpace B] {H : ℝ → B} (hH : Continuous H)
    (ℏ T : ℝ) (hZ1 : ∫ t in (0 : ℝ)..T, H t = 0) :
    magnusZ2 H ℏ T = Complex.I • dysonTermP H ℏ 2 T := by
  have hFc : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, H τ) := continuous_primitive_zero hH
  have hswap := integral_triangle_add_swap hH T
  rw [hZ1, mul_zero] at hswap
  have hsub :
      (∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, (H t * H τ - H τ * H t)) =
        (2 : ℂ) • ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, H t * H τ := by
    have hlin : ∀ t : ℝ,
        (∫ τ in (0 : ℝ)..t, (H t * H τ - H τ * H t)) =
          (∫ τ in (0 : ℝ)..t, H t * H τ) - ∫ τ in (0 : ℝ)..t, H τ * H t :=
      fun t ↦ intervalIntegral.integral_sub
        ((continuous_const.mul hH).intervalIntegrable 0 t)
        ((hH.mul continuous_const).intervalIntegrable 0 t)
    simp_rw [hlin]
    have hcont1 : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, H t * H τ) := by
      have : (fun t ↦ ∫ τ in (0 : ℝ)..t, H t * H τ) = fun t ↦ H t * ∫ τ in (0 : ℝ)..t, H τ :=
        funext fun t ↦ integral_const_mul_banach (H t) (hH.intervalIntegrable 0 t)
      rw [this]; exact hH.mul hFc
    have hcont2 : Continuous (fun t ↦ ∫ τ in (0 : ℝ)..t, H τ * H t) := by
      have : (fun t ↦ ∫ τ in (0 : ℝ)..t, H τ * H t) = fun t ↦ (∫ τ in (0 : ℝ)..t, H τ) * H t :=
        funext fun t ↦ integral_mul_const_banach (H t) (hH.intervalIntegrable 0 t)
      rw [this]; exact hFc.mul hH
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 T)
      (hcont2.intervalIntegrable 0 T)]
    have hneg : (∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, H τ * H t) =
        -(∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, H t * H τ) :=
      eq_neg_of_add_eq_zero_right hswap
    rw [hneg, sub_neg_eq_add, two_smul]
  rw [magnusZ2, hsub, dysonTermP_two hH, smul_smul, smul_smul]
  congr 1
  by_cases h0 : (ℏ : ℂ) = 0
  · simp [h0]
  · field_simp [h0]
    ring_nf
    simp

/-- Exact third-order Magnus–Dyson relation: when `∫_0^T H(t) dt = 0` (i.e. `Z_1 = 0`),
`Z_3(T) = i P_3(T)` (`main.tex:132`, Eq. `eq:Magnus terms for P1=0`). -/
theorem magnusZ3_eq_I_mul_dysonTermP_three [CompleteSpace B] {H : ℝ → B} (hH : Continuous H)
    (ℏ T : ℝ) (hZ1 : ∫ t in (0 : ℝ)..T, H t = 0) :
    magnusZ3 H ℏ T = Complex.I • dysonTermP H ℏ 3 T := by
  let F : ℝ → B := fun t ↦ ∫ s in (0 : ℝ)..t, H s
  let G : ℝ → B := fun t ↦ ∫ s in (0 : ℝ)..t, H s * F s
  let Gt : ℝ → B := fun t ↦ ∫ s in (0 : ℝ)..t, F s * H s
  have hF : ∀ t, HasDerivAt F (H t) t := primitive_hasDerivAt hH
  have hFc : Continuous F := continuous_primitive_zero hH
  have hG : ∀ t, HasDerivAt G (H t * F t) t := primitive_hasDerivAt (hH.mul hFc)
  have hGc : Continuous G := continuous_primitive_zero (hH.mul hFc)
  have hGt : ∀ t, HasDerivAt Gt (F t * H t) t := primitive_hasDerivAt (hFc.mul hH)
  have hGtc : Continuous Gt := continuous_primitive_zero (hFc.mul hH)
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFT : F T = 0 := hZ1
  -- Step 1: Express the inner double integral at fixed `t` in terms of `F, G, Gt`.
  have hG_add_Gt : ∀ t, G t + Gt t = F t * F t := by
    intro t
    have h := integral_triangle_add_swap hH t
    have h1 : G t = ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, H s * H τ :=
      intervalIntegral.integral_congr fun s _ ↦
        (integral_const_mul_banach (H s) (hH.intervalIntegrable 0 s)).symm
    have h2 : Gt t = ∫ s in (0 : ℝ)..t, ∫ τ in (0 : ℝ)..s, H τ * H s :=
      intervalIntegral.integral_congr fun s _ ↦
        (integral_mul_const_banach (H s) (hH.intervalIntegrable 0 s)).symm
    rw [h1, h2]; exact h
  have hmid : ∀ t, ∫ τ in (0 : ℝ)..t, (H τ * H t * F τ + F τ * H t * H τ) = F t * H t * F t := by
    intro t
    have hd : ∀ τ, HasDerivAt (fun x ↦ F x * H t * F x)
        (H τ * H t * F τ + F τ * H t * H τ) τ := by
      intro τ
      have h1 : HasDerivAt (fun x ↦ F x * H t) (H τ * H t) τ := (hF τ).mul_const (H t)
      exact h1.mul (hF τ)
    have hint : IntervalIntegrable (fun τ ↦ H τ * H t * F τ + F τ * H t * H τ) volume 0 t :=
      (((hH.mul continuous_const).mul hFc).add
        ((hFc.mul continuous_const).mul hH)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ) hint
    simpa [hF0] using hftc
  have hinner : ∀ t,
      (∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
        (((H t * H τ - H τ * H t) * H τ' - H τ' * (H t * H τ - H τ * H t)) +
          (H t * (H τ * H τ' - H τ' * H τ) - (H τ * H τ' - H τ' * H τ) * H t))) =
      (2 : ℂ) • (H t * G t) - H t * Gt t - F t * H t * F t - G t * H t +
        (2 : ℂ) • (Gt t * H t) := by
    intro t
    have hstep1 : ∀ τ : ℝ,
        (∫ τ' in (0 : ℝ)..τ,
          (((H t * H τ - H τ * H t) * H τ' - H τ' * (H t * H τ - H τ * H t)) +
            (H t * (H τ * H τ' - H τ' * H τ) - (H τ * H τ' - H τ' * H τ) * H t))) =
        (2 : ℂ) • (H t * (H τ * F τ)) - H t * (F τ * H τ) - (H τ * H t * F τ + F τ * H t * H τ) -
          (H τ * F τ) * H t + (2 : ℂ) • ((F τ * H τ) * H t) := by
      intro τ
      have halg : ∀ τ' : ℝ,
          (((H t * H τ - H τ * H t) * H τ' - H τ' * (H t * H τ - H τ * H t)) +
            (H t * (H τ * H τ' - H τ' * H τ) - (H τ * H τ' - H τ' * H τ) * H t)) =
          ((2 : ℂ) • (H t * H τ) - H τ * H t) * H τ' +
            H τ' * ((2 : ℂ) • (H τ * H t) - H t * H τ) -
            (H t * H τ' * H τ + H τ * H τ' * H t) := by
        intro τ'
        simp only [two_smul]
        noncomm_ring
      simp_rw [halg]
      have hc1 : IntervalIntegrable (fun τ' ↦ ((2 : ℂ) • (H t * H τ) - H τ * H t) * H τ')
          volume 0 τ := (continuous_const.mul hH).intervalIntegrable 0 τ
      have hc2 : IntervalIntegrable (fun τ' ↦ H τ' * ((2 : ℂ) • (H τ * H t) - H t * H τ))
          volume 0 τ := (hH.mul continuous_const).intervalIntegrable 0 τ
      have hc3 : IntervalIntegrable (fun τ' ↦ H t * H τ' * H τ) volume 0 τ :=
        ((continuous_const.mul hH).mul continuous_const).intervalIntegrable 0 τ
      have hc4 : IntervalIntegrable (fun τ' ↦ H τ * H τ' * H t) volume 0 τ :=
        ((continuous_const.mul hH).mul continuous_const).intervalIntegrable 0 τ
      rw [intervalIntegral.integral_sub (hc1.add hc2) (hc3.add hc4),
        intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_add hc3 hc4,
        integral_const_mul_banach _ (hH.intervalIntegrable 0 τ),
        integral_mul_const_banach _ (hH.intervalIntegrable 0 τ)]
      have h3 : (∫ τ' in (0 : ℝ)..τ, H t * H τ' * H τ) = H t * F τ * H τ := by
        rw [integral_mul_const_banach (f := fun τ' ↦ H t * H τ') (H τ)
          ((continuous_const.mul hH).intervalIntegrable 0 τ),
          integral_const_mul_banach (f := H) (H t) (hH.intervalIntegrable 0 τ)]
      have h4 : (∫ τ' in (0 : ℝ)..τ, H τ * H τ' * H t) = H τ * F τ * H t := by
        rw [integral_mul_const_banach (f := fun τ' ↦ H τ * H τ') (H t)
          ((continuous_const.mul hH).intervalIntegrable 0 τ),
          integral_const_mul_banach (f := H) (H τ) (hH.intervalIntegrable 0 τ)]
      rw [h3, h4]
      simp only [two_smul]
      noncomm_ring
    simp_rw [hstep1]
    have hi1 : IntervalIntegrable (fun τ ↦ (2 : ℂ) • (H t * (H τ * F τ))) volume 0 t :=
      (continuous_const.smul (continuous_const.mul (hH.mul hFc))).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun τ ↦ H t * (F τ * H τ)) volume 0 t :=
      (continuous_const.mul (hFc.mul hH)).intervalIntegrable 0 t
    have hi3 : IntervalIntegrable (fun τ ↦ H τ * H t * F τ + F τ * H t * H τ) volume 0 t :=
      (((hH.mul continuous_const).mul hFc).add
        ((hFc.mul continuous_const).mul hH)).intervalIntegrable 0 t
    have hi4 : IntervalIntegrable (fun τ ↦ (H τ * F τ) * H t) volume 0 t :=
      ((hH.mul hFc).mul continuous_const).intervalIntegrable 0 t
    have hi5 : IntervalIntegrable (fun τ ↦ (2 : ℂ) • ((F τ * H τ) * H t)) volume 0 t :=
      (continuous_const.smul ((hFc.mul hH).mul continuous_const)).intervalIntegrable 0 t
    rw [intervalIntegral.integral_add (((hi1.sub hi2).sub hi3).sub hi4) hi5,
      intervalIntegral.integral_sub ((hi1.sub hi2).sub hi3) hi4,
      intervalIntegral.integral_sub (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul,
      integral_const_mul_banach (f := fun τ ↦ H τ * F τ) (H t)
        ((hH.mul hFc).intervalIntegrable 0 t),
      integral_const_mul_banach (f := fun τ ↦ F τ * H τ) (H t)
        ((hFc.mul hH).intervalIntegrable 0 t),
      integral_mul_const_banach (f := fun τ ↦ H τ * F τ) (H t)
        ((hH.mul hFc).intervalIntegrable 0 t),
      integral_mul_const_banach (f := fun τ ↦ F τ * H τ) (H t)
        ((hFc.mul hH).intervalIntegrable 0 t),
      hmid t]
  -- Step 2: Apply 1D FTC identities using `F T = 0` to collapse all outer integrals to `I123`.
  let I123 : B := ∫ t in (0 : ℝ)..T, H t * G t
  let I132 : B := ∫ t in (0 : ℝ)..T, H t * Gt t
  let Imid : B := ∫ t in (0 : ℝ)..T, F t * H t * F t
  let I231 : B := ∫ t in (0 : ℝ)..T, G t * H t
  let I321 : B := ∫ t in (0 : ℝ)..T, Gt t * H t
  have hA : I123 + Imid = 0 := by
    have hd : ∀ t, HasDerivAt (fun x ↦ F x * G x) (H t * G t + F t * H t * F t) t := by
      intro t
      have h := (hF t).mul (hG t)
      rwa [← mul_assoc] at h
    have hint : IntervalIntegrable (fun t ↦ H t * G t + F t * H t * F t) volume 0 T :=
      ((hH.mul hGc).add ((hFc.mul hH).mul hFc)).intervalIntegrable 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun y ↦ H y * G y) (g := fun y ↦ F y * H y * F y)
      ((hH.mul hGc).intervalIntegrable 0 T) (((hFc.mul hH).mul hFc).intervalIntegrable 0 T)
    rw [hadd] at hftc
    simpa [I123, Imid, hFT, hF0] using hftc
  have hB : Imid + I321 = 0 := by
    have hd : ∀ t, HasDerivAt (fun x ↦ Gt x * F x) (F t * H t * F t + Gt t * H t) t :=
      fun t ↦ (hGt t).mul (hF t)
    have hint : IntervalIntegrable (fun t ↦ F t * H t * F t + Gt t * H t) volume 0 T :=
      (((hFc.mul hH).mul hFc).add (hGtc.mul hH)).intervalIntegrable 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint
    have hadd := intervalIntegral.integral_add (μ := volume)
      (f := fun y ↦ F y * H y * F y) (g := fun y ↦ Gt y * H y)
      (((hFc.mul hH).mul hFc).intervalIntegrable 0 T) ((hGtc.mul hH).intervalIntegrable 0 T)
    rw [hadd] at hftc
    simpa [Imid, I321, hFT, hF0] using hftc
  have hC : I123 + I132 + I231 = 0 := by
    have hd : ∀ t, HasDerivAt (fun x ↦ G x * F x) (H t * G t + H t * Gt t + G t * H t) t := by
      intro t
      have h := (hG t).mul (hF t)
      have heq : H t * F t * F t + G t * H t = H t * G t + H t * Gt t + G t * H t := by
        rw [mul_assoc, ← hG_add_Gt t, mul_add]
      rwa [heq] at h
    have hint : IntervalIntegrable (fun t ↦ H t * G t + H t * Gt t + G t * H t) volume 0 T :=
      (((hH.mul hGc).add (hH.mul hGtc)).add (hGc.mul hH)).intervalIntegrable 0 T
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint
    have hadd1 := intervalIntegral.integral_add (μ := volume)
      (f := fun y ↦ H y * G y + H y * Gt y) (g := fun y ↦ G y * H y)
      (((hH.mul hGc).add (hH.mul hGtc)).intervalIntegrable 0 T)
      ((hGc.mul hH).intervalIntegrable 0 T)
    have hadd2 := intervalIntegral.integral_add (μ := volume)
      (f := fun y ↦ H y * G y) (g := fun y ↦ H y * Gt y)
      ((hH.mul hGc).intervalIntegrable 0 T) ((hH.mul hGtc).intervalIntegrable 0 T)
    rw [hadd1, hadd2] at hftc
    simpa [I123, I132, I231, hFT, hF0] using hftc
  -- Step 3: Evaluate the outer integral of `magnusZ3` and match `I • dysonTermP H ℏ 3 T`.
  have houter :
      (∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ,
        (((H t * H τ - H τ * H t) * H τ' - H τ' * (H t * H τ - H τ * H t)) +
          (H t * (H τ * H τ' - H τ' * H τ) - (H τ * H τ' - H τ' * H τ) * H t))) =
      (6 : ℂ) • I123 := by
    simp_rw [hinner]
    have ho1 : IntervalIntegrable (fun t ↦ (2 : ℂ) • (H t * G t)) volume 0 T :=
      (continuous_const.smul (hH.mul hGc)).intervalIntegrable 0 T
    have ho2 : IntervalIntegrable (fun t ↦ H t * Gt t) volume 0 T :=
      (hH.mul hGtc).intervalIntegrable 0 T
    have ho3 : IntervalIntegrable (fun t ↦ F t * H t * F t) volume 0 T :=
      ((hFc.mul hH).mul hFc).intervalIntegrable 0 T
    have ho4 : IntervalIntegrable (fun t ↦ G t * H t) volume 0 T :=
      (hGc.mul hH).intervalIntegrable 0 T
    have ho5 : IntervalIntegrable (fun t ↦ (2 : ℂ) • (Gt t * H t)) volume 0 T :=
      (continuous_const.smul (hGtc.mul hH)).intervalIntegrable 0 T
    rw [intervalIntegral.integral_add (((ho1.sub ho2).sub ho3).sub ho4) ho5,
      intervalIntegral.integral_sub ((ho1.sub ho2).sub ho3) ho4,
      intervalIntegral.integral_sub (ho1.sub ho2) ho3,
      intervalIntegral.integral_sub ho1 ho2,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
    change (2 : ℂ) • I123 - I132 - Imid - I231 + (2 : ℂ) • I321 = (6 : ℂ) • I123
    have hImid : Imid = -I123 := eq_neg_of_add_eq_zero_right hA
    have hI321 : I321 = I123 := by
      have := eq_neg_of_add_eq_zero_right hB
      rw [this, hImid, neg_neg]
    have hI132_231 : I132 + I231 = -I123 := by
      have h' : I123 + (I132 + I231) = 0 := by rwa [← add_assoc]
      exact eq_neg_of_add_eq_zero_right h'
    have h6 : (6 : ℂ) = 2 + 1 + 1 + 2 := by norm_num
    rw [h6, add_smul, add_smul, add_smul, one_smul, hI321, hImid]
    have hsub : (2 : ℂ) • I123 - I132 - -I123 - I231 =
        (2 : ℂ) • I123 - (I132 + I231) + I123 := by abel
    rw [hsub, hI132_231, sub_neg_eq_add]
  have hI123_eq : I123 =
      ∫ t in (0 : ℝ)..T, ∫ τ in (0 : ℝ)..t, ∫ τ' in (0 : ℝ)..τ, H t * (H τ * H τ') := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change H t * ∫ τ in (0 : ℝ)..t, H τ * F τ = _
    rw [← integral_const_mul_banach (f := fun τ ↦ H τ * F τ) (H t)
      ((hH.mul hFc).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change H t * (H τ * ∫ τ' in (0 : ℝ)..τ, H τ') = _
    rw [← integral_const_mul_banach (f := H) (H τ) (hH.intervalIntegrable 0 τ),
      ← integral_const_mul_banach (f := fun τ' ↦ H τ * H τ') (H t)
        ((continuous_const.mul hH).intervalIntegrable 0 τ)]
  rw [magnusZ3, houter, hI123_eq, dysonTermP_three hH, smul_smul, smul_smul]
  congr 1
  by_cases h0 : (ℏ : ℂ) = 0
  · simp [h0]
  · field_simp [h0]
    ring_nf
    simp

/-! ### Salzman's Magnus–Dyson Relations up to Fifth Order (`main.tex:128–136`) -/

private lemma exp_small_approx_fifth [CompleteSpace B] (A : ℝ → B)
    (hA : A =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2) :
    (fun ε : ℝ ↦
      NormedSpace.exp (A ε) -
        (1 + A ε + ((1 : ℂ) / 2) • (A ε) ^ 2)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6 := by
  have h1 : (fun ε : ℝ ↦ NormedSpace.exp (A ε) -
      ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹ • (A ε) ^ k)) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ‖A ε‖ ^ 3 := by
    have h0 : Tendsto A (𝓝 (0 : ℝ)) (𝓝 (0 : B)) := by
      have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using
          ((continuous_pow 2 : Continuous fun ε : ℝ ↦ ε ^ 2).continuousAt (x := 0)).tendsto
      exact hA.trans_tendsto hsq
    have hrem : ∀ᶠ x : B in 𝓝 (0 : B),
        ‖NormedSpace.exp x - ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹ • x ^ k)‖ ≤
          Real.exp 1 * ‖x‖ ^ 3 := by
      filter_upwards [Metric.ball_mem_nhds (0 : B) zero_lt_one] with x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • x ^ k) (NormedSpace.exp x) :=
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x
      have htail := (hasSum_nat_add_iff' 3).2 hsum
      have hdiff : NormedSpace.exp x - ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹ • x ^ k) =
          ∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹ • x ^ (k + 3)) := htail.tsum_eq.symm
      rw [hdiff]
      have hbound : ∀ k : ℕ, ‖(((k + 3).factorial : ℂ)⁻¹ • x ^ (k + 3))‖ ≤
          (1 / (k.factorial : ℝ)) * ‖x‖ ^ 3 := by
        intro k
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc
          ((k + 3).factorial : ℝ)⁻¹ * ‖x ^ (k + 3)‖
            ≤ ((k + 3).factorial : ℝ)⁻¹ * ‖x‖ ^ (k + 3) := by
              gcongr; exact norm_pow_le' _ (by omega)
          _ = ((k + 3).factorial : ℝ)⁻¹ * ‖x‖ ^ k * ‖x‖ ^ 3 := by rw [pow_add]; ring
          _ ≤ (k.factorial : ℝ)⁻¹ * 1 * ‖x‖ ^ 3 := by
              have hfk : (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
                exact_mod_cast Nat.factorial_le (by omega)
              have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
              have hpow : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hx.le
              have hinv : ((k + 3).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
                inv_anti₀ hfk_pos hfk
              gcongr
          _ = (1 / (k.factorial : ℝ)) * ‖x‖ ^ 3 := by ring
      have hsumm : Summable (fun k : ℕ ↦ (1 / (k.factorial : ℝ)) * ‖x‖ ^ 3) :=
        ((Real.summable_pow_div_factorial 1).congr (fun k ↦ by simp)).mul_right _
      calc
        ‖∑' k : ℕ, (((k + 3).factorial : ℂ)⁻¹ • x ^ (k + 3))‖
          ≤ ∑' k : ℕ, ‖(((k + 3).factorial : ℂ)⁻¹ • x ^ (k + 3))‖ :=
            norm_tsum_le_tsum_norm (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound)
        _ ≤ ∑' k : ℕ, (1 / (k.factorial : ℝ)) * ‖x‖ ^ 3 :=
            (hsumm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound).tsum_le_tsum hbound hsumm
        _ = (∑' k : ℕ, (1 : ℝ) ^ k / (k.factorial : ℝ)) * ‖x‖ ^ 3 := by
            rw [tsum_mul_right]; simp
        _ = Real.exp 1 * ‖x‖ ^ 3 := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.exp 1, ?_⟩
    filter_upwards [h0.eventually hrem] with ε hε
    simpa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hε
  have h2 : (fun ε : ℝ ↦ ‖A ε‖ ^ 3) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6 := by
    have hpow := (hA.norm_left).pow 3
    refine hpow.trans ?_
    have : (fun ε : ℝ ↦ (ε ^ 2) ^ 3) = fun ε : ℝ ↦ ε ^ 6 := funext fun ε ↦ by ring
    rw [this]
    exact Asymptotics.isBigO_refl _ _
  have hsum3 : ∀ ε : ℝ,
      ∑ k ∈ Finset.range 3, ((k.factorial : ℂ)⁻¹ • (A ε) ^ k) =
        1 + A ε + ((1 : ℂ) / 2) • (A ε) ^ 2 := by
    intro ε
    simp [Finset.sum_range_succ, Nat.factorial]
  simp_rw [hsum3] at h1
  exact h1.trans h2

private lemma poly_eq_zero_of_isBigO_pow_six (c₂ c₃ c₄ c₅ : B)
    (h : (fun ε : ℝ ↦
      (ε : ℂ) ^ 2 • c₂ + (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 6) :
    c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 ∧ c₅ = 0 := by
  have extract : ∀ (n : ℕ) (c : B) (r : ℝ → B),
      (fun ε : ℝ ↦ (ε : ℂ) ^ n • c + r ε) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (n + 1)) →
      r =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (n + 1)) → c = 0 := by
    intro n c r hsum hr
    have hc : (fun ε : ℝ ↦ (ε : ℂ) ^ n • c) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (n + 1) := by
      have hsub := hsum.sub hr
      simpa using hsub
    rw [Asymptotics.isBigO_iff] at hc
    rcases hc with ⟨C, hC⟩
    rw [Metric.eventually_nhds_iff] at hC
    rcases hC with ⟨δ, hδ, hball⟩
    by_contra hne
    have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hne
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    let ε : ℝ := min (δ / 2) (‖c‖ / (2 * (max C 0 + 1)))
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (div_pos hnc (by positivity))
    have hε_lt : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hbound := hball hε_lt
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε_pos.le,
      Real.norm_of_nonneg (pow_nonneg hε_pos.le _), pow_succ] at hbound
    have hpow_pos : 0 < ε ^ n := pow_pos hε_pos n
    have hle : ‖c‖ ≤ C * ε := by
      have hmul : ε ^ n * ‖c‖ ≤ ε ^ n * (C * ε) := by linarith
      exact le_of_mul_le_mul_left hmul hpow_pos
    have hlt : C * ε < ‖c‖ := by
      have h1 : C * ε ≤ max C 0 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le
      have h2 : ε ≤ ‖c‖ / (2 * (max C 0 + 1)) := min_le_right _ _
      have h3 : max C 0 * ε ≤ max C 0 * (‖c‖ / (2 * (max C 0 + 1))) :=
        mul_le_mul_of_nonneg_left h2 hC0
      have h4 : max C 0 * (‖c‖ / (2 * (max C 0 + 1))) < ‖c‖ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  have hpow_le : ∀ (a b : ℕ), a ≤ b →
      (fun ε : ℝ ↦ ε ^ b) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ a := by
    intro a b hab
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg _) hε.le hab
  have hterm : ∀ (k : ℕ) (c : B),
      (fun ε : ℝ ↦ (ε : ℂ) ^ k • c) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ k := by
    intro k c
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖c‖, ?_⟩
    filter_upwards with ε
    simp [norm_smul, norm_pow, mul_comm]
  have hc2 : c₂ = 0 := by
    refine extract 2 c₂ (fun ε ↦ (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) ?_ ?_
    · simpa [add_assoc] using h.trans (hpow_le 3 6 (by omega))
    · exact (((hterm 3 c₃).add ((hterm 4 c₄).trans (hpow_le 3 4 (by omega)))).add
        ((hterm 5 c₅).trans (hpow_le 3 5 (by omega))))
  have h3_in : (fun ε : ℝ ↦ (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 6 := by
    simpa [hc2] using h
  have hc3 : c₃ = 0 := by
    refine extract 3 c₃ (fun ε ↦ (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) ?_ ?_
    · simpa [add_assoc] using h3_in.trans (hpow_le 4 6 (by omega))
    · exact (hterm 4 c₄).add ((hterm 5 c₅).trans (hpow_le 4 5 (by omega)))
  have h4_in : (fun ε : ℝ ↦ (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) =O[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ε ^ 6 := by
    simpa [hc3] using h3_in
  have hc4 : c₄ = 0 := by
    refine extract 4 c₄ (fun ε ↦ (ε : ℂ) ^ 5 • c₅) ?_ ?_
    · exact h4_in.trans (hpow_le 5 6 (by omega))
    · exact hterm 5 c₅
  have h5_in : (fun ε : ℝ ↦ (ε : ℂ) ^ 5 • c₅) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6 := by
    simpa [hc4] using h4_in
  have hc5 : c₅ = 0 := by
    refine extract 5 c₅ (fun _ ↦ 0) ?_ ?_
    · simpa using h5_in
    · exact Asymptotics.isBigO_zero _ _
  exact ⟨hc2, hc3, hc4, hc5⟩

/-- **Salzman's Magnus–Dyson relation up to fifth order (`main.tex:128–136`, Eq.
`eq:Magnus terms for P1=0`)**: when the first-order term vanishes (`P_1 = Z_1 = 0`),
`exp(-i (ε^2 Z_2 + ε^3 Z_3 + ε^4 Z_4 + ε^5 Z_5))` agrees with
`1 + ε^2 P_2 + ε^3 P_3 + ε^4 P_4 + ε^5 P_5` up to `O(ε^6)` as `ε → 0` if and only if
`Z_2 = i P_2`, `Z_3 = i P_3`, `Z_4 = i (P_4 - (1/2) P_2^2)`, and
`Z_5 = i (P_5 - (1/2) (P_2 P_3 + P_3 P_2))`. -/
theorem salzman_magnus_dyson_iff [CompleteSpace B] (Z₂ Z₃ Z₄ Z₅ P₂ P₃ P₄ P₅ : B) :
    ((fun ε : ℝ ↦
      NormedSpace.exp (-Complex.I • ((ε : ℂ) ^ 2 • Z₂ + (ε : ℂ) ^ 3 • Z₃ +
        (ε : ℂ) ^ 4 • Z₄ + (ε : ℂ) ^ 5 • Z₅)) -
      (1 + (ε : ℂ) ^ 2 • P₂ + (ε : ℂ) ^ 3 • P₃ + (ε : ℂ) ^ 4 • P₄ + (ε : ℂ) ^ 5 • P₅))
        =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6) ↔
    Z₂ = Complex.I • P₂ ∧
    Z₃ = Complex.I • P₃ ∧
    Z₄ = Complex.I • (P₄ - ((1 : ℂ) / 2) • (P₂ * P₂)) ∧
    Z₅ = Complex.I • (P₅ - ((1 : ℂ) / 2) • (P₂ * P₃ + P₃ * P₂)) := by
  let A : ℝ → B := fun ε ↦
    -Complex.I • ((ε : ℂ) ^ 2 • Z₂ + (ε : ℂ) ^ 3 • Z₃ + (ε : ℂ) ^ 4 • Z₄ + (ε : ℂ) ^ 5 • Z₅)
  have hpow_le : ∀ (a b : ℕ), a ≤ b →
      (fun ε : ℝ ↦ ε ^ b) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ a := by
    intro a b hab
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg _) hε.le hab
  have hterm : ∀ (k : ℕ) (c : B),
      (fun ε : ℝ ↦ (ε : ℂ) ^ k • c) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ k := by
    intro k c
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖c‖, ?_⟩
    filter_upwards with ε
    simp [norm_smul, norm_pow, mul_comm]
  have hA : A =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    have hinner : (fun ε : ℝ ↦ (ε : ℂ) ^ 2 • Z₂ + (ε : ℂ) ^ 3 • Z₃ +
        (ε : ℂ) ^ 4 • Z₄ + (ε : ℂ) ^ 5 • Z₅) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 :=
      (((hterm 2 Z₂).add ((hterm 3 Z₃).trans (hpow_le 2 3 (by omega)))).add
        ((hterm 4 Z₄).trans (hpow_le 2 4 (by omega)))).add
        ((hterm 5 Z₅).trans (hpow_le 2 5 (by omega)))
    exact hinner.const_smul_left (-Complex.I)
  have hexp := exp_small_approx_fifth A hA
  let c₂ : B := (-Complex.I) • Z₂ - P₂
  let c₃ : B := (-Complex.I) • Z₃ - P₃
  let c₄ : B := (-Complex.I) • Z₄ - ((1 : ℂ) / 2) • (Z₂ * Z₂) - P₄
  let c₅ : B := (-Complex.I) • Z₅ - ((1 : ℂ) / 2) • (Z₂ * Z₃ + Z₃ * Z₂) - P₅
  let rem : ℝ → B := fun ε ↦
    -((1 : ℂ) / 2) •
      ((ε : ℂ) ^ 6 • (Z₂ * Z₄ + Z₃ * Z₃ + Z₄ * Z₂) +
       (ε : ℂ) ^ 7 • (Z₂ * Z₅ + Z₃ * Z₄ + Z₄ * Z₃ + Z₅ * Z₂) +
       (ε : ℂ) ^ 8 • (Z₃ * Z₅ + Z₄ * Z₄ + Z₅ * Z₃) +
       (ε : ℂ) ^ 9 • (Z₄ * Z₅ + Z₅ * Z₄) +
       (ε : ℂ) ^ 10 • (Z₅ * Z₅))
  have hrem_O6 : rem =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6 := by
    have h6 := hterm 6 (Z₂ * Z₄ + Z₃ * Z₃ + Z₄ * Z₂)
    have h7 := (hterm 7 (Z₂ * Z₅ + Z₃ * Z₄ + Z₄ * Z₃ + Z₅ * Z₂)).trans (hpow_le 6 7 (by omega))
    have h8 := (hterm 8 (Z₃ * Z₅ + Z₄ * Z₄ + Z₅ * Z₃)).trans (hpow_le 6 8 (by omega))
    have h9 := (hterm 9 (Z₄ * Z₅ + Z₅ * Z₄)).trans (hpow_le 6 9 (by omega))
    have h10 := (hterm 10 (Z₅ * Z₅)).trans (hpow_le 6 10 (by omega))
    exact ((((h6.add h7).add h8).add h9).add h10).const_smul_left (-((1 : ℂ) / 2))
  have hpoly_eq : ∀ ε : ℝ,
      (1 + A ε + ((1 : ℂ) / 2) • (A ε) ^ 2) -
        (1 + (ε : ℂ) ^ 2 • P₂ + (ε : ℂ) ^ 3 • P₃ + (ε : ℂ) ^ 4 • P₄ + (ε : ℂ) ^ 5 • P₅) =
      ((ε : ℂ) ^ 2 • c₂ + (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) + rem ε := by
    intro ε
    have hAsq : ((1 : ℂ) / 2) • (A ε) ^ 2 =
        -((1 : ℂ) / 2) •
          ((ε : ℂ) ^ 4 • (Z₂ * Z₂) + (ε : ℂ) ^ 5 • (Z₂ * Z₃ + Z₃ * Z₂) +
           (ε : ℂ) ^ 6 • (Z₂ * Z₄ + Z₃ * Z₃ + Z₄ * Z₂) +
           (ε : ℂ) ^ 7 • (Z₂ * Z₅ + Z₃ * Z₄ + Z₄ * Z₃ + Z₅ * Z₂) +
           (ε : ℂ) ^ 8 • (Z₃ * Z₅ + Z₄ * Z₄ + Z₅ * Z₃) +
           (ε : ℂ) ^ 9 • (Z₄ * Z₅ + Z₅ * Z₄) +
           (ε : ℂ) ^ 10 • (Z₅ * Z₅)) := by
      have hI2 : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by simp
      have hsq : (A ε) ^ 2 = (-1 : ℂ) •
          (((ε : ℂ) ^ 2 • Z₂ + (ε : ℂ) ^ 3 • Z₃ + (ε : ℂ) ^ 4 • Z₄ + (ε : ℂ) ^ 5 • Z₅) *
           ((ε : ℂ) ^ 2 • Z₂ + (ε : ℂ) ^ 3 • Z₃ + (ε : ℂ) ^ 4 • Z₄ + (ε : ℂ) ^ 5 • Z₅)) := by
        simp only [A, sq, smul_mul_smul_comm, hI2]
      rw [hsq, smul_smul]
      have hhalf : ((1 : ℂ) / 2) * (-1 : ℂ) = -((1 : ℂ) / 2) := by ring
      rw [hhalf]
      congr 1
      simp only [add_mul, mul_add, smul_mul_smul_comm, smul_add]
      have hpow_add : ∀ a b : ℕ, (ε : ℂ) ^ a * (ε : ℂ) ^ b = (ε : ℂ) ^ (a + b) :=
        fun a b ↦ (pow_add (ε : ℂ) a b).symm
      simp only [hpow_add]
      abel
    rw [hAsq]
    have hsmul_comm : ∀ (x y : ℂ) (v : B), (x * y) • v = (y * x) • v := fun x y v ↦ by
      rw [mul_comm]
    simp only [A, c₂, c₃, c₄, c₅, rem, smul_add, smul_sub, smul_smul, neg_smul, neg_mul,
      smul_neg, hsmul_comm Complex.I, hsmul_comm ((1 : ℂ) / 2)]
    abel
  have hiff_poly :
      ((fun ε : ℝ ↦
        NormedSpace.exp (A ε) -
          (1 + (ε : ℂ) ^ 2 • P₂ + (ε : ℂ) ^ 3 • P₃ + (ε : ℂ) ^ 4 • P₄ + (ε : ℂ) ^ 5 • P₅))
          =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6) ↔
      ((fun ε : ℝ ↦
        (ε : ℂ) ^ 2 • c₂ + (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅)
          =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6) := by
    have hsplit : ∀ ε : ℝ,
        NormedSpace.exp (A ε) -
            (1 + (ε : ℂ) ^ 2 • P₂ + (ε : ℂ) ^ 3 • P₃ + (ε : ℂ) ^ 4 • P₄ + (ε : ℂ) ^ 5 • P₅) =
          (NormedSpace.exp (A ε) - (1 + A ε + ((1 : ℂ) / 2) • (A ε) ^ 2)) +
          (((ε : ℂ) ^ 2 • c₂ + (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) +
            rem ε) := by
      intro ε; rw [← hpoly_eq ε]; abel
    constructor
    · intro h
      have h1 : (fun ε : ℝ ↦
          ((ε : ℂ) ^ 2 • c₂ + (ε : ℂ) ^ 3 • c₃ + (ε : ℂ) ^ 4 • c₄ + (ε : ℂ) ^ 5 • c₅) +
            rem ε) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ 6 := by
        have hsub := h.sub hexp
        refine hsub.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
        dsimp only
        rw [hsplit ε]; abel
      have h2 := h1.sub hrem_O6
      simpa using h2
    · intro h
      have h1 := hexp.add (h.add hrem_O6)
      refine h1.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
      dsimp only
      exact (hsplit ε).symm
  rw [hiff_poly]
  constructor
  · intro h
    obtain ⟨h2, h3, h4, h5⟩ := poly_eq_zero_of_isBigO_pow_six c₂ c₃ c₄ c₅ h
    have hZ2 : Z₂ = Complex.I • P₂ := by
      have h2' : (-Complex.I) • Z₂ = P₂ := sub_eq_zero.mp h2
      calc Z₂ = Complex.I • ((-Complex.I) • Z₂) := by rw [smul_smul]; simp
        _ = Complex.I • P₂ := by rw [h2']
    have hZ3 : Z₃ = Complex.I • P₃ := by
      have h3' : (-Complex.I) • Z₃ = P₃ := sub_eq_zero.mp h3
      calc Z₃ = Complex.I • ((-Complex.I) • Z₃) := by rw [smul_smul]; simp
        _ = Complex.I • P₃ := by rw [h3']
    have hZ4 : Z₄ = Complex.I • (P₄ - ((1 : ℂ) / 2) • (P₂ * P₂)) := by
      have h4' : (-Complex.I) • Z₄ = P₄ + ((1 : ℂ) / 2) • (Z₂ * Z₂) := by
        have := sub_eq_zero.mp h4; exact eq_add_of_sub_eq this
      have hZ2sq : Z₂ * Z₂ = -(P₂ * P₂) := by
        rw [hZ2, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
      rw [hZ2sq, smul_neg, ← sub_eq_add_neg] at h4'
      calc Z₄ = Complex.I • ((-Complex.I) • Z₄) := by rw [smul_smul]; simp
        _ = Complex.I • (P₄ - ((1 : ℂ) / 2) • (P₂ * P₂)) := by rw [h4']
    have hZ5 : Z₅ = Complex.I • (P₅ - ((1 : ℂ) / 2) • (P₂ * P₃ + P₃ * P₂)) := by
      have h5' : (-Complex.I) • Z₅ = P₅ + ((1 : ℂ) / 2) • (Z₂ * Z₃ + Z₃ * Z₂) := by
        have := sub_eq_zero.mp h5; exact eq_add_of_sub_eq this
      have hZ23 : Z₂ * Z₃ + Z₃ * Z₂ = -(P₂ * P₃ + P₃ * P₂) := by
        rw [hZ2, hZ3, smul_mul_smul_comm, smul_mul_smul_comm, Complex.I_mul_I,
          neg_one_smul, neg_one_smul, neg_add]
      rw [hZ23, smul_neg, ← sub_eq_add_neg] at h5'
      calc Z₅ = Complex.I • ((-Complex.I) • Z₅) := by rw [smul_smul]; simp
        _ = Complex.I • (P₅ - ((1 : ℂ) / 2) • (P₂ * P₃ + P₃ * P₂)) := by rw [h5']
    exact ⟨hZ2, hZ3, hZ4, hZ5⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    have hc2 : c₂ = 0 := by simp [c₂, smul_smul]
    have hc3 : c₃ = 0 := by simp [c₃, smul_smul]
    have hc4 : c₄ = 0 := by
      simp only [c₄, smul_smul, smul_mul_smul_comm, Complex.I_mul_I, neg_mul, neg_neg, one_smul,
        neg_one_smul, smul_neg, sub_neg_eq_add, sub_add_cancel]
      simp
    have hc5 : c₅ = 0 := by
      simp only [c₅, smul_smul, smul_mul_smul_comm, Complex.I_mul_I, neg_mul, neg_neg, one_smul,
        neg_one_smul, smul_add, smul_neg, ← neg_add, sub_neg_eq_add, sub_add_cancel]
      simp
    simp only [hc2, hc3, hc4, hc5, smul_zero, add_zero]
    exact Asymptotics.isBigO_zero _ _

/-! ### Case-1 Witness: Sign of `Z_2` in `main.tex:121, 165` -/

/-- Counterexample showing that the literal sign `+i/(2 ℏ^2)` printed for `Z_2` in `main.tex:121`
(and `main.tex:165`) fails `Z_2 = i P_2` (`main.tex:131`): for the unbiased `2 × 2` Hamiltonian
`H(t) = cos(t) σ_x + sin(t) σ_y` on `[0, 2π]` with `ℏ = 1`, we have `Z_1 = 0`,
`magnusZ2 H 1 (2π) = i P_2`, and `magnusZ2Printed H 1 (2π) = -i P_2 ≠ i P_2`. -/
theorem magnusZ2_printed_sign_counterexample :
    ∃ (H : ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      Continuous H ∧
      (∀ t, (H t).IsHermitian) ∧
      magnusZ1 H 1 (2 * Real.pi) = 0 ∧
      magnusZ2 H 1 (2 * Real.pi) = Complex.I • dysonTermP H 1 2 (2 * Real.pi) ∧
      magnusZ2Printed H 1 (2 * Real.pi) ≠ Complex.I • dysonTermP H 1 2 (2 * Real.pi) := by
  let σx : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
  let σy : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
  let σz : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
  let H : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ (Real.cos t : ℂ) • σx + (Real.sin t : ℂ) • σy
  have hcont : Continuous H :=
    ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const)
  have hintH : ∫ t in (0 : ℝ)..2 * Real.pi, H t = 0 := by
    change ∫ t in (0 : ℝ)..2 * Real.pi, ((Real.cos t : ℂ) • σx + (Real.sin t : ℂ) • σy) = 0
    rw [intervalIntegral.integral_add
      (f := fun t ↦ (Real.cos t : ℂ) • σx) (g := fun t ↦ (Real.sin t : ℂ) • σy)
      ((Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const
        |>.intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const
        |>.intervalIntegrable _ _),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
    have h1 : ∫ t in (0 : ℝ)..2 * Real.pi, (Real.cos t : ℂ) = 0 := by
      rw [intervalIntegral.integral_ofReal, integral_cos]; simp
    have h2 : ∫ t in (0 : ℝ)..2 * Real.pi, (Real.sin t : ℂ) = 0 := by
      rw [intervalIntegral.integral_ofReal, integral_sin]; simp
    rw [h1, h2, zero_smul, zero_smul, add_zero]
  refine ⟨H, hcont, ?_, ?_, magnusZ2_eq_I_mul_dysonTermP_two hcont 1 (2 * Real.pi) hintH, ?_⟩
  · intro t
    have hx := TauCeti.isHermitian_pauli ![1, 0, 0]
    have hy := TauCeti.isHermitian_pauli ![0, 1, 0]
    change (((Real.cos t : ℂ) • σx + (Real.sin t : ℂ) • σy)ᴴ) = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, hx.eq, hy.eq]
  · simp [magnusZ1, hintH]
  · have hcomm : ∀ t τ : ℝ, H t * H τ - H τ * H t =
        (2 * Complex.I * (Real.sin (τ - t) : ℂ)) • σz := by
      intro t τ
      have hxy : σx * σy - σy * σx = (2 * Complex.I) • σz := by
        have h := TauCeti.pauli_mul_sub_mul_pauli ![1, 0, 0] ![0, 1, 0]
        have hcross : (![1, 0, 0] : Fin 3 → ℝ) ⨯₃ ![0, 1, 0] = ![0, 0, 1] := by
          ext i; fin_cases i <;> simp [crossProduct]
        simpa [σx, σy, σz, hcross] using h
      have hsin : (Real.cos t : ℂ) * (Real.sin τ : ℂ) - (Real.sin t : ℂ) * (Real.cos τ : ℂ) =
          (Real.sin (τ - t) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Real.sin_sub]
        ring_nf
      calc
        H t * H τ - H τ * H t
          = ((Real.cos t : ℂ) * (Real.sin τ : ℂ) - (Real.sin t : ℂ) * (Real.cos τ : ℂ)) •
              (σx * σy - σy * σx) := by
            simp only [H, add_mul, mul_add, smul_mul_smul_comm, smul_sub, sub_smul]
            have hc : (Real.cos t : ℂ) * (Real.cos τ : ℂ) =
                (Real.cos τ : ℂ) * (Real.cos t : ℂ) := mul_comm _ _
            have hs : (Real.sin t : ℂ) * (Real.sin τ : ℂ) =
                (Real.sin τ : ℂ) * (Real.sin t : ℂ) := mul_comm _ _
            have hcs : (Real.cos τ : ℂ) * (Real.sin t : ℂ) =
                (Real.sin t : ℂ) * (Real.cos τ : ℂ) := mul_comm _ _
            have hsc : (Real.sin τ : ℂ) * (Real.cos t : ℂ) =
                (Real.cos t : ℂ) * (Real.sin τ : ℂ) := mul_comm _ _
            rw [hc, hs, hcs, hsc]
            abel
        _ = (2 * Complex.I * (Real.sin (τ - t) : ℂ)) • σz := by
            rw [hsin, hxy, smul_smul, mul_comm]
    have hdouble :
        (∫ t in (0 : ℝ)..2 * Real.pi, ∫ τ in (0 : ℝ)..t, (H t * H τ - H τ * H t)) =
          (-(4 * Real.pi : ℂ) * Complex.I) • σz := by
      simp_rw [hcomm]
      have h1 : ∀ t : ℝ,
          (∫ τ in (0 : ℝ)..t, (2 * Complex.I * (Real.sin (τ - t) : ℂ)) • σz) =
            (2 * Complex.I * ((Real.cos t : ℂ) - 1)) • σz := by
        intro t
        rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
        congr 2
        rw [intervalIntegral.integral_ofReal]
        have hsin_int : ∫ τ in (0 : ℝ)..t, Real.sin (τ - t) = Real.cos t - 1 := by
          have hd : ∀ τ, HasDerivAt (fun x ↦ -Real.cos (x - t)) (Real.sin (τ - t)) τ := by
            intro τ
            have h :=
              ((Real.hasDerivAt_cos (τ - t)).comp τ ((hasDerivAt_id τ).sub_const t)).neg
            exact h.congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd τ)
            ((Real.continuous_sin.comp
              (continuous_id.sub continuous_const)).intervalIntegrable 0 t)]
          simp only [sub_self, Real.cos_zero, zero_sub, Real.cos_neg]
          ring
        rw [hsin_int]
        push_cast
        rfl
      simp_rw [h1]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul]
      have h2 : ∫ t in (0 : ℝ)..2 * Real.pi, ((Real.cos t : ℂ) - 1) = -(2 * Real.pi : ℂ) := by
        rw [intervalIntegral.integral_sub
          (f := fun t ↦ (Real.cos t : ℂ)) (g := fun _ ↦ (1 : ℂ))
          ((Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _),
          intervalIntegral.integral_ofReal, integral_cos, intervalIntegral.integral_const]
        simp
      rw [h2]
      congr 1
      ring
    rw [← magnusZ2_eq_I_mul_dysonTermP_two hcont 1 (2 * Real.pi) hintH]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [magnusZ2Printed, magnusZ2, hdouble, Complex.ofReal_one, one_pow,
      mul_one, Matrix.smul_apply, smul_eq_mul, σz, TauCeti.pauli_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one] at h00
    have hval2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    rw [hval2, Complex.ofReal_one, mul_one] at h00
    have hpi : (4 * (Real.pi : ℂ)) = 0 := by
      have hcalc : (Complex.I / 2) * (-(4 * (Real.pi : ℂ)) * Complex.I) = 2 * (Real.pi : ℂ) := by
        ring_nf; simp
      have hcalc2 : (-Complex.I / 2) * (-(4 * (Real.pi : ℂ)) * Complex.I) =
          -(2 * (Real.pi : ℂ)) := by
        ring_nf; simp
      rw [hcalc, hcalc2] at h00
      linear_combination h00
    exact (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hpi

end DysonMagnus

/-! ### Section II.B: Generic Perturbed Driven Oscillator Commutators (`main.tex:169–188`) -/

section PerturbationCommutators

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Second-order commutator breakdown of `H(t) = H_0(t) + λ H_1(t)` (`main.tex:169–174`,
Eq. `eq:general comm Z2`). -/
theorem commutator_perturbed_hamiltonian (H₀ H₁ : ℝ → A) (lam : ℂ) (t τ : ℝ) :
    let H := fun s ↦ H₀ s + lam • H₁ s
    H t * H τ - H τ * H t =
      (H₀ t * H₀ τ - H₀ τ * H₀ t) +
      lam ^ 2 • (H₁ t * H₁ τ - H₁ τ * H₁ t) +
      lam • (H₁ t * H₀ τ - H₀ τ * H₁ t) +
      lam • (H₀ t * H₁ τ - H₁ τ * H₀ t) := by
  dsimp only
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, sq]
  abel

/-- Fourth-order nested commutator scaling: an alternating commutator of two `H_0` and two
`λ H_1` factors scales as `λ^2`, matching the leading `Z_2` perturbation order
(`main.tex:186–192`). -/
theorem nested_commutator_fourth_order_scaling (H₀ H₁ : ℝ → A) (lam : ℂ) (t τ τ' τ'' : ℝ) :
    let comm := fun x y : A ↦ x * y - y * x
    comm (comm (comm (H₀ t) (lam • H₁ τ)) (H₀ τ')) (lam • H₁ τ'') =
      lam ^ 2 • comm (comm (comm (H₀ t) (H₁ τ)) (H₀ τ')) (H₁ τ'') := by
  dsimp only
  simp only [mul_smul_comm, smul_mul_assoc, smul_sub, sub_mul, mul_sub, smul_smul, sq]

end PerturbationCommutators

/-! ### Glauber Baker–Campbell–Hausdorff Factorization (`main.tex:235`, Eq. `eq:BCH trap`) -/

section GlauberBCH

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

private lemma exp_add_commute_complex {x y : B} (hxy : Commute x y) :
    NormedSpace.exp (x + y) = NormedSpace.exp x * NormedSpace.exp y := by
  have hmem : ∀ z : B, z ∈ Metric.eball (0 : B) (NormedSpace.expSeries ℂ B).radius := fun z ↦ by
    rw [NormedSpace.expSeries_radius_eq_top (𝕂 := ℂ) (𝔸 := B)]
    exact Metric.mem_eball.mpr (edist_lt_top z 0)
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hxy (hmem x) (hmem y)

private lemma hasDerivAt_exp_smul (a : B) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • a)) (a * NormedSpace.exp (t • a)) t := by
  have heq : (fun u : ℝ ↦ NormedSpace.exp (u • a)) = TauCeti.dysonSeriesLeft (fun _ ↦ a) :=
    funext fun u ↦ (TauCeti.dysonSeriesLeft_const a u).symm
  rw [heq, ← TauCeti.dysonSeriesLeft_const a t]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (B := B) (p := fun _ ↦ a) continuous_const t

/-- Adjoint action identity `exp(t x) y exp(-t x) = y + t [x, y]` when `[x, y]` commutes
with `x`. -/
private lemma exp_conj_of_commute_commutator {x y : B} (hx : Commute x (x * y - y * x)) (t : ℝ) :
    NormedSpace.exp (t • x) * y * NormedSpace.exp ((-t) • x) = y + t • (x * y - y * x) := by
  let c : B := x * y - y * x
  let g : ℝ → B := fun s ↦ NormedSpace.exp (s • x) * y * NormedSpace.exp ((-s) • x)
  let h : ℝ → B := fun s ↦ y + s • c
  have hderiv_pos : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • x)) (NormedSpace.exp (s • x) * x) s := by
    intro s
    have h1 := hasDerivAt_exp_smul x s
    have hcomm : x * NormedSpace.exp (s • x) = NormedSpace.exp (s • x) * x :=
      ((Commute.smul_right (Commute.refl x) s).exp_right).eq
    rwa [hcomm] at h1
  have hderiv_neg : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • x))
        ((-x) * NormedSpace.exp ((-s) • x)) s := by
    intro s
    have h1 : (fun u : ℝ ↦ NormedSpace.exp ((-u) • x)) =
        (fun u : ℝ ↦ NormedSpace.exp (u • (-x))) := funext fun u ↦ by rw [neg_smul, smul_neg]
    rw [h1]
    simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul (-x) s
  have hcomm_exp_c : ∀ s : ℝ, Commute (NormedSpace.exp (s • x)) c :=
    fun s ↦ (hx.smul_left s).exp_left
  have hdg : ∀ s : ℝ, HasDerivAt g c s := by
    intro s
    have h1 := ((hderiv_pos s).mul_const y).mul (hderiv_neg s)
    have hval :
        NormedSpace.exp (s • x) * x * y * NormedSpace.exp ((-s) • x) +
          NormedSpace.exp (s • x) * y * ((-x) * NormedSpace.exp ((-s) • x)) = c := by
      have hinv : NormedSpace.exp (s • x) * NormedSpace.exp ((-s) • x) = 1 := by
        rw [← exp_add_commute_complex
          ((Commute.refl x).smul_left s |>.smul_right (-s)),
          ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
      calc
        NormedSpace.exp (s • x) * x * y * NormedSpace.exp ((-s) • x) +
            NormedSpace.exp (s • x) * y * ((-x) * NormedSpace.exp ((-s) • x))
          = NormedSpace.exp (s • x) * (x * y - y * x) * NormedSpace.exp ((-s) • x) := by
            noncomm_ring
        _ = c * (NormedSpace.exp (s • x) * NormedSpace.exp ((-s) • x)) := by
            rw [← mul_assoc, ← (hcomm_exp_c s).eq, mul_assoc]
        _ = c := by rw [hinv, mul_one]
    exact h1.congr_deriv hval
  have hdh : ∀ s : ℝ, HasDerivAt h c s := fun s ↦ by
    have h1 := (hasDerivAt_const s y).add ((hasDerivAt_id s).smul_const c)
    exact h1.congr_deriv (by simp)
  have hdiff : ∀ s : ℝ, HasDerivAt (fun u ↦ g u - h u) 0 s := fun s ↦
    ((hdg s).sub (hdh s)).congr_deriv (sub_self c)
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hdiff s).differentiableAt)
    (fun s ↦ (hdiff s).deriv) t 0
  have h0 : g 0 - h 0 = 0 := by simp [g, h]
  rw [h0] at hconst
  exact sub_eq_zero.mp hconst

/-- **Glauber's Baker–Campbell–Hausdorff formula** (`main.tex:235`, Eq. `eq:BCH trap`):
if `[x, y]` commutes with both `x` and `y` in a complete normed `ℂ`-algebra, then
`exp (x + y) = exp x * exp y * exp (-(1/2) [x, y])`. -/
theorem exp_add_of_commute_commutator {x y : B}
    (hx : Commute x (x * y - y * x)) (hy : Commute y (x * y - y * x)) :
    NormedSpace.exp (x + y) =
      NormedSpace.exp x * NormedSpace.exp y *
        NormedSpace.exp ((-(1 : ℂ) / 2) • (x * y - y * x)) := by
  let c : B := x * y - y * x
  let f : ℝ → B := fun t ↦
    NormedSpace.exp (t • x) * NormedSpace.exp (t • y) *
      NormedSpace.exp ((-(t ^ 2 / 2)) • c)
  have hdc : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-(u ^ 2 / 2)) • c))
      (((-t) • c) * NormedSpace.exp ((-(t ^ 2 / 2)) • c)) t := by
    intro t
    have hq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-t) t := by
      have h := (((hasDerivAt_pow 2 t).div_const 2).neg)
      convert h using 1; ring
    have hcomp := (hasDerivAt_exp_smul c (-(t ^ 2 / 2))).scomp t hq
    exact hcomp.congr_deriv (smul_mul_assoc (-t) c _).symm
  have hcomm_c : ∀ t : ℝ,
      Commute (NormedSpace.exp (t • x)) c ∧ Commute (NormedSpace.exp (t • y)) c :=
    fun t ↦ ⟨(hx.smul_left t).exp_left, (hy.smul_left t).exp_left⟩
  have hcomm_conj : ∀ t : ℝ,
      NormedSpace.exp (t • x) * y = (y + t • c) * NormedSpace.exp (t • x) := by
    intro t
    have h := exp_conj_of_commute_commutator hx t
    have hinv : NormedSpace.exp ((-t) • x) * NormedSpace.exp (t • x) = 1 := by
      rw [← exp_add_commute_complex
        ((Commute.refl x).smul_left (-t) |>.smul_right t),
        ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
    calc
      NormedSpace.exp (t • x) * y
        = (NormedSpace.exp (t • x) * y * NormedSpace.exp ((-t) • x)) * NormedSpace.exp (t • x) := by
          rw [mul_assoc, hinv, mul_one]
      _ = (y + t • c) * NormedSpace.exp (t • x) := by rw [h]
  have hdf : ∀ t : ℝ, HasDerivAt f ((x + y) * f t) t := by
    intro t
    have h1 := ((hasDerivAt_exp_smul x t).mul (hasDerivAt_exp_smul y t)).mul (hdc t)
    refine h1.congr_deriv ?_
    change (x * NormedSpace.exp (t • x) * NormedSpace.exp (t • y) +
          NormedSpace.exp (t • x) * (y * NormedSpace.exp (t • y))) *
        NormedSpace.exp ((-(t ^ 2 / 2)) • c) +
      NormedSpace.exp (t • x) * NormedSpace.exp (t • y) *
        (((-t) • c) * NormedSpace.exp ((-(t ^ 2 / 2)) • c)) = (x + y) * f t
    have hcy : NormedSpace.exp (t • y) * ((-t) • c) = ((-t) • c) * NormedSpace.exp (t • y) :=
      ((hcomm_c t).2.smul_right (-t)).eq
    have hcx : NormedSpace.exp (t • x) * ((-t) • c) = ((-t) • c) * NormedSpace.exp (t • x) :=
      ((hcomm_c t).1.smul_right (-t)).eq
    have hterm2 : NormedSpace.exp (t • x) * (y * NormedSpace.exp (t • y)) =
        (y + t • c) * (NormedSpace.exp (t • x) * NormedSpace.exp (t • y)) := by
      rw [← mul_assoc, hcomm_conj t, mul_assoc]
    have hterm3 : NormedSpace.exp (t • x) * NormedSpace.exp (t • y) *
          (((-t) • c) * NormedSpace.exp ((-(t ^ 2 / 2)) • c)) =
        -(t • (c * f t)) := by
      calc
        NormedSpace.exp (t • x) * NormedSpace.exp (t • y) *
            (((-t) • c) * NormedSpace.exp ((-(t ^ 2 / 2)) • c))
          = NormedSpace.exp (t • x) * (NormedSpace.exp (t • y) * ((-t) • c)) *
              NormedSpace.exp ((-(t ^ 2 / 2)) • c) := by noncomm_ring
        _ = (NormedSpace.exp (t • x) * ((-t) • c)) * NormedSpace.exp (t • y) *
              NormedSpace.exp ((-(t ^ 2 / 2)) • c) := by rw [hcy]; noncomm_ring
        _ = ((-t) • c) * f t := by rw [hcx]; simp only [f]; noncomm_ring
        _ = -(t • (c * f t)) := by rw [neg_smul, neg_mul, smul_mul_assoc]
    rw [hterm2, hterm3]
    simp only [f, add_mul, smul_mul_assoc, mul_assoc]
    abel
  have heq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hdf 1
  rw [TauCeti.dysonSeriesLeft_const] at heq
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0, mul_one, one_smul] at heq
  have hcast : ((-(1 ^ 2 / 2 : ℝ)) • c) = (-(1 : ℂ) / 2) • c := by
    rw [← Complex.coe_smul]
    congr 1
    push_cast
    ring
  change NormedSpace.exp (x + y) =
    NormedSpace.exp x * NormedSpace.exp y * NormedSpace.exp ((-(1 : ℂ) / 2) • c)
  rw [← hcast]
  simpa only [f, one_smul] using heq.symm

end GlauberBCH

end Papers.arxiv_2404_17478
