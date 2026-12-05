module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexFloquet
public import Papers.arxiv_2406_16787.Defs

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import PaperLib.Analysis.ODE.ComplexCare
import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Continuous-Time Floquet Theory and Asymptotic Stability

Formalization of Appendix B (`\label{sec:flo}`, Definition B.1, Theorem B.2, Remarks B.1--B.3,
and continuous-time Floquet stability) of `manuscript_final.tex`
(`arXiv:2406.16787v3`).

## Main declarations

* `IsPeriodicSystem`, `complex_floquet_normal_form_dyson`,
  `complex_floquet_normal_form_fundamental`, `real_complexified_floquet_normal_form`,
  `real_two_period_floquet_normal_form`, `real_two_period_floquet_normal_form_fundamental`, and
  `theoremB2_real_period_T_counterexample` (Definition B.1; Theorem B.2 repairs & counterexample).
* `monodromy_relation_fundamental` (Remarks B.1--B.3),
  `perronRoot_pos_of_isUnit`, `perronRoot_lt_one_iff_spectralRadius_lt_one`, `perronRoot_conj`,
  `log_perronRoot_div_neg_iff`, `floquet_exponents_neg_re_iff_spectralRadius_lt_one`,
  `isSchurStable_tfae_tail`, `tendsto_mulVec_atTop_zero_of_period_pow_lt_one`,
  `continuous_periodic_asymptotic_stability_tfae`,
  `continuous_periodic_tendsto_zero_iff_log_perronRoot_lt_zero`, and
  `continuous_periodic_tendsto_zero_iff_spectralRadius_lt_one`.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2406_16787

/-! ### 1. Periodic Dynamical Systems (Appendix B, Definition B.1) -/

section PeriodicSystem

/-- A non-autonomous ODE `x'(t) = M(t, x(t))` is a **$T$-periodic system** if `0 < T` and
`M (t + T) x = M t x` for all `t, x` (Appendix B, Definition B.1). -/
def IsPeriodicSystem {E : Type*} (M : ℝ → E → E) (T : ℝ) : Prop :=
  0 < T ∧ ∀ t : ℝ, ∀ x : E, M (t + T) x = M t x

/-- Definitional unfolding of `IsPeriodicSystem`. -/
theorem isPeriodicSystem_def {E : Type*} (M : ℝ → E → E) (T : ℝ) :
    IsPeriodicSystem M T ↔ 0 < T ∧ ∀ t : ℝ, ∀ x : E, M (t + T) x = M t x := Iff.rfl

/-- Characterization of `IsPeriodicSystem` by positive period and pointwise shift invariance. -/
@[grind =]
theorem isPeriodicSystem_iff {E : Type*} {M : ℝ → E → E} {T : ℝ} :
    IsPeriodicSystem M T ↔ 0 < T ∧ ∀ t : ℝ, ∀ x : E, M (t + T) x = M t x := Iff.rfl

/-- Equivalence between `IsPeriodicSystem M T` and `0 < T ∧ Function.Periodic M T`. -/
theorem isPeriodicSystem_iff_periodic {E : Type*} {M : ℝ → E → E} {T : ℝ} :
    IsPeriodicSystem M T ↔ 0 < T ∧ Function.Periodic M T := by
  rw [isPeriodicSystem_def]
  exact and_congr_right fun _ ↦ ⟨fun h t ↦ funext (h t), fun h t x ↦ congrFun (h t) x⟩

/-- A `T`-periodic matrix path `A` (`0 < T`) induces a `T`-periodic linear system `A t *ᵥ x`. -/
theorem isPeriodicSystem_mulVec_of_periodic {ι R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] {A : ℝ → Matrix ι ι R} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic A T) :
    IsPeriodicSystem (fun t x ↦ A t *ᵥ x) T :=
  isPeriodicSystem_iff_periodic.2 ⟨hT, fun t ↦ funext fun x ↦ by dsimp only; rw [hper t]⟩

/-- Over a semiring, `fun t x ↦ A t *ᵥ x` is `T`-periodic iff `0 < T ∧ Function.Periodic A T`. -/
theorem isPeriodicSystem_mulVec_iff {ι R : Type*} [Fintype ι] [Semiring R]
    {A : ℝ → Matrix ι ι R} {T : ℝ} :
    IsPeriodicSystem (fun t x ↦ A t *ᵥ x) T ↔ 0 < T ∧ Function.Periodic A T := by
  classical
  rw [isPeriodicSystem_def]
  refine and_congr_right fun _ ↦ ⟨fun h t ↦ ?_, fun h t x ↦ by rw [h t]⟩
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (h t (Pi.single j 1)) i

/-- The linearized switching SIS ODE vector field is periodic with period `switchingPeriod tau`. -/
theorem isPeriodicSystem_switching_lin {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    [NeZero k] (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ} (hT : 0 < switchingPeriod tau)
    (beta mu : ℝ) :
    IsPeriodicSystem (fun t x ↦ staticLinMatrix (switchingMatrix A tau t) beta mu *ᵥ x)
      (switchingPeriod tau) :=
  isPeriodicSystem_mulVec_of_periodic (A := fun t ↦ staticLinMatrix (switchingMatrix A tau t)
    beta mu) hT fun t ↦ by dsimp only; rw [switchingMatrix_periodic A hT.ne' t]

end PeriodicSystem

/-! ### 2. Continuous-Time Floquet Normal Form and Monodromy (Theorem B.2, Remarks B.1--B.3) -/

section ContinuousFloquetNormalForm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem map_ofReal_mul (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

omit [Fintype ι] in
private theorem map_ofReal_one : (1 : Matrix ι ι ℝ).map Complex.ofReal = (1 : Matrix ι ι ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private theorem dysonSeriesLeft_map_ofReal {M : ℝ → Matrix ι ι ℝ} (hM : Continuous M) (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun s ↦ (M s).map Complex.ofReal) t =
      (TauCeti.dysonSeriesLeft M t).map Complex.ofReal := by
  have hM_C : Continuous (fun s ↦ (M s).map Complex.ofReal) :=
    hM.matrix_map Complex.continuous_ofReal
  let Y : ℝ → Matrix ι ι ℂ := fun s ↦ (TauCeti.dysonSeriesLeft M s).map Complex.ofReal
  let f : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ :=
    { toFun := fun A ↦ A.map Complex.ofReal
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp
      cont := continuous_id.matrix_map Complex.continuous_ofReal }
  have hYderiv : ∀ s : ℝ, HasDerivAt Y ((M s).map Complex.ofReal * Y s) s := fun s ↦
    (f.hasFDerivAt.comp_hasDerivAt s (TauCeti.hasDerivAt_dysonSeriesLeft hM s)).congr_deriv
      (map_ofReal_mul (M s) (TauCeti.dysonSeriesLeft M s))
  have heq := TauCeti.eq_dysonSeriesLeft_mul hM_C hYderiv t
  rw [show Y 0 = 1 by simp [Y, TauCeti.dysonSeriesLeft_zero], mul_one] at heq
  exact heq.symm

private theorem isUnit_map_ofReal {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    IsUnit (A.map Complex.ofReal) := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨(u : Matrix ι ι ℝ).map Complex.ofReal, (↑u⁻¹ : Matrix ι ι ℝ).map Complex.ofReal,
    by rw [← map_ofReal_mul, Units.mul_inv, map_ofReal_one],
    by rw [← map_ofReal_mul, Units.inv_mul, map_ofReal_one]⟩, rfl⟩

private theorem mul_conj {R : Type*} [Ring R] {u v a b : R} (h : u * v = 1) :
    (v * a * u) * (v * b * u) = v * (a * b) * u := by
  calc (v * a * u) * (v * b * u)
      = v * a * (u * v) * b * u := by simp only [mul_assoc]
    _ = v * (a * b) * u := by rw [h, mul_one]; simp only [mul_assoc]

private theorem pow_conj {R : Type*} [Ring R] {u v a : R} (h1 : u * v = 1) (h2 : v * u = 1)
    (n : ℕ) : (v * a * u) ^ n = v * a ^ n * u := by
  induction n with
  | zero => simp [h2]
  | succ m ih => rw [pow_succ, pow_succ, ih, mul_conj h1]

private theorem fundamental_floquet_of_dyson {𝕜 : Type*} [RCLike 𝕜] {A X : ℝ → Matrix ι ι 𝕜}
    {T₀ : ℝ} {P₀ : ℝ → Matrix ι ι 𝕜} {B₀ : Matrix ι ι 𝕜} (hA : Continuous A)
    (hrep : TauCeti.IsFloquetRepresentation A T₀ P₀ B₀)
    (hP₀deriv : ∀ t : ℝ, HasDerivAt P₀ (A t * P₀ t - P₀ t * B₀) t)
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (hX0 : IsUnit (X 0)) :
    let P : ℝ → Matrix ι ι 𝕜 := fun t ↦ P₀ t * X 0
    let B : Matrix ι ι 𝕜 := (X 0)⁻¹ * B₀ * X 0
    Function.Periodic P T₀ ∧ (∀ t : ℝ, IsUnit (P t)) ∧
      (∀ t : ℝ, HasDerivAt P (A t * P t - P t * B) t) ∧
      (∀ t : ℝ, X t = P t * NormedSpace.exp (t • B)) ∧
      (∀ t : ℝ, NormedSpace.exp (t • B) = (X 0)⁻¹ * NormedSpace.exp (t • B₀) * X 0) := by
  intro P B
  have hXeq := TauCeti.eq_dysonSeriesLeft_mul hA hX
  have hX0_mul : X 0 * (X 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
  have hexp_conj (t : ℝ) :
      NormedSpace.exp (t • B) = (X 0)⁻¹ * NormedSpace.exp (t • B₀) * X 0 := by
    rw [show t • B = (X 0)⁻¹ * (t • B₀) * X 0 by simp [B], Matrix.exp_conj' (X 0) (t • B₀) hX0]
  have hrep_unfold := TauCeti.isFloquetRepresentation_iff.mp hrep
  refine ⟨fun t ↦ by dsimp only [P]; rw [hrep_unfold.1 t],
    fun t ↦ (hrep_unfold.2.1 t).mul hX0, fun t ↦ ?_, fun t ↦ ?_, hexp_conj⟩
  · refine ((hP₀deriv t).mul_const (X 0)).congr_deriv ?_
    calc (A t * P₀ t - P₀ t * B₀) * X 0
        = A t * (P₀ t * X 0) - P₀ t * (X 0 * (X 0)⁻¹) * B₀ * X 0 := by
            rw [hX0_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
      _ = A t * P t - P t * B := by simp only [P, B, Matrix.mul_assoc]
  · rw [hXeq t, hrep_unfold.2.2 t, hexp_conj t]
    calc P₀ t * NormedSpace.exp (t • B₀) * X 0
        = P₀ t * (X 0 * (X 0)⁻¹) * NormedSpace.exp (t • B₀) * X 0 := by
            rw [hX0_mul, Matrix.mul_one]
      _ = P t * ((X 0)⁻¹ * NormedSpace.exp (t • B₀) * X 0) := by simp only [P, Matrix.mul_assoc]

/-- **Complex Floquet normal form for Dyson propagator (Theorem B.2 over `ℂ`).** -/
theorem complex_floquet_normal_form_dyson {A : ℝ → Matrix ι ι ℂ} (hA : Continuous A) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic A T) :
    ∃ (P : ℝ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ),
      TauCeti.IsFloquetRepresentation A T P B ∧ P 0 = 1 ∧
        (∀ t : ℝ, HasDerivAt P (A t * P t - P t * B) t) ∧
        NormedSpace.exp (T • B) = TauCeti.dysonSeriesLeft A T ∧
        ∀ (x : ℝ → ι → ℂ), (∀ t : ℝ, HasDerivAt x (A t *ᵥ x t) t) →
          ∀ t : ℝ, x t = P t *ᵥ (NormedSpace.exp (t • B) *ᵥ x 0) := by
  obtain ⟨P, B, hrep, hP0, hPderiv⟩ :=
    TauCeti.exists_isFloquetRepresentation_of_continuous_periodic hA hT hper
  refine ⟨P, B, hrep, hP0, hPderiv, hrep.dysonSeriesLeft_period.symm, fun x hx t ↦ ?_⟩
  rw [TauCeti.eq_dysonSeriesLeft_mulVec_complex hA hx t,
    (TauCeti.isFloquetRepresentation_iff.mp hrep).2.2 t, Matrix.mulVec_mulVec]; rfl

/-- **Complex Floquet normal form for an arbitrary fundamental matrix (Theorem B.2 over `ℂ` and
Eq. `\label{floquet_solutuon}`).** -/
theorem complex_floquet_normal_form_fundamental {A X : ℝ → Matrix ι ι ℂ} (hA : Continuous A)
    {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic A T)
    (hX : ∀ t : ℝ, HasDerivAt X (A t * X t) t) (hX0 : IsUnit (X 0)) :
    ∃ (P : ℝ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ),
      Function.Periodic P T ∧ (∀ t : ℝ, IsUnit (P t)) ∧
        (∀ t : ℝ, HasDerivAt P (A t * P t - P t * B) t) ∧
        (∀ t : ℝ, X t = P t * NormedSpace.exp (t • B)) ∧
        NormedSpace.exp (T • B) = (X 0)⁻¹ * X T ∧
        ∀ (x : ℝ → ι → ℂ), (∀ t : ℝ, HasDerivAt x (A t *ᵥ x t) t) →
          ∀ t : ℝ, x t = P t *ᵥ (NormedSpace.exp (t • B) *ᵥ ((X 0)⁻¹ *ᵥ x 0)) := by
  obtain ⟨P₀, B₀, hrep, _, hP₀deriv⟩ :=
    TauCeti.exists_isFloquetRepresentation_of_continuous_periodic hA hT hper
  obtain ⟨hPper, hPunit, hPderiv, hfact, hexp_conj⟩ :=
    fundamental_floquet_of_dyson hA hrep hP₀deriv hX hX0
  have hXeq := TauCeti.eq_dysonSeriesLeft_mul hA hX
  have hX0_mul : X 0 * (X 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
  have hper_exp : TauCeti.dysonSeriesLeft A T = NormedSpace.exp (T • B₀) :=
    hrep.dysonSeriesLeft_period
  refine ⟨fun t ↦ P₀ t * X 0, (X 0)⁻¹ * B₀ * X 0, hPper, hPunit, hPderiv, hfact, ?_, ?_⟩
  · rw [hexp_conj T, ← hper_exp, hXeq T, Matrix.mul_assoc]
  · intro x hx t
    rw [TauCeti.eq_dysonSeriesLeft_mulVec_complex hA hx t,
      show TauCeti.dysonSeriesLeft A t = X t * (X 0)⁻¹ by
        rw [hXeq t, Matrix.mul_assoc, hX0_mul, Matrix.mul_one],
      hfact t, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Complexified Floquet normal form for real periodic linear systems (Theorem B.2 repair).** -/
theorem real_complexified_floquet_normal_form {M : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic M T) :
    ∃ (P : ℝ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ),
      TauCeti.IsFloquetRepresentation (fun t ↦ (M t).map Complex.ofReal) T P B ∧ P 0 = 1 ∧
        (∀ t : ℝ, HasDerivAt P ((M t).map Complex.ofReal * P t - P t * B) t) ∧
        NormedSpace.exp (T • B) = (TauCeti.dysonSeriesLeft M T).map Complex.ofReal ∧
        ∀ (x : ℝ → ι → ℝ), (∀ t : ℝ, HasDerivAt x (M t *ᵥ x t) t) →
          ∀ t : ℝ, Complex.ofReal ∘ x t =
            P t *ᵥ (NormedSpace.exp (t • B) *ᵥ (Complex.ofReal ∘ x 0)) := by
  have hM_C : Continuous (fun t ↦ (M t).map Complex.ofReal) :=
    hM.matrix_map Complex.continuous_ofReal
  obtain ⟨P, B, hrep, hP0, hPderiv, hmono, _⟩ :=
    complex_floquet_normal_form_dyson hM_C hT fun t ↦ congrArg (·.map Complex.ofReal) (hper t)
  refine ⟨P, B, hrep, hP0, hPderiv, by rw [hmono, dysonSeriesLeft_map_ofReal hM T], fun x hx t ↦ ?_⟩
  rw [TauCeti.eq_dysonSeriesLeft_mulVec hM hx t]
  have hmap_vec : Complex.ofReal ∘ (TauCeti.dysonSeriesLeft M t *ᵥ x 0) =
      (TauCeti.dysonSeriesLeft M t).map Complex.ofReal *ᵥ (Complex.ofReal ∘ x 0) :=
    funext fun i ↦ by simp [Matrix.mulVec, dotProduct]
  rw [hmap_vec, ← dysonSeriesLeft_map_ofReal hM t,
    (TauCeti.isFloquetRepresentation_iff.mp hrep).2.2 t, Matrix.mulVec_mulVec]; rfl

/-- **Real two-period Floquet normal form (Theorem B.2 over `ℝ`, period `2T` repair).** -/
theorem real_two_period_floquet_normal_form {M : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {T : ℝ}
    (hT : T ≠ 0) (hper : Function.Periodic M T) :
    ∃ (P : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ),
      TauCeti.IsFloquetRepresentation M (2 * T) P B ∧ P 0 = 1 ∧
        (∀ t : ℝ, HasDerivAt P (M t * P t - P t * B) t) ∧
        NormedSpace.exp ((2 * T) • B) = TauCeti.dysonSeriesLeft M T ^ 2 ∧
        ∀ (x : ℝ → ι → ℝ), (∀ t : ℝ, HasDerivAt x (M t *ᵥ x t) t) →
          ∀ t : ℝ, x t = P t *ᵥ (NormedSpace.exp (t • B) *ᵥ x 0) := by
  obtain ⟨L, hL⟩ := Matrix.sq_mem_range_exp_of_isUnit (TauCeti.isUnit_dysonSeriesLeft hM T)
  let B : Matrix ι ι ℝ := (2 * T)⁻¹ • L
  have hB : TauCeti.dysonSeriesLeft M T ^ 2 = NormedSpace.exp ((2 * T) • B) := by
    rw [← hL, smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hT), one_smul]
  have hrep := TauCeti.isFloquetRepresentation_two_mul_of_sq_eq_exp hM hper hB
  refine ⟨TauCeti.floquetPeriodicFactor M B, B, hrep, TauCeti.floquetPeriodicFactor_zero M B,
    TauCeti.hasDerivAt_floquetPeriodicFactor hM B, hB.symm, fun x hx t ↦ ?_⟩
  rw [TauCeti.eq_dysonSeriesLeft_mulVec hM hx t,
    (TauCeti.isFloquetRepresentation_iff.mp hrep).2.2 t, Matrix.mulVec_mulVec]; rfl

/-- **Real two-period Floquet normal form for an arbitrary real fundamental matrix.** -/
theorem real_two_period_floquet_normal_form_fundamental {M X : ℝ → Matrix ι ι ℝ}
    (hM : Continuous M) {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic M T)
    (hX : ∀ t : ℝ, HasDerivAt X (M t * X t) t) (hX0 : IsUnit (X 0)) :
    ∃ (P : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ),
      Function.Periodic P (2 * T) ∧ (∀ t : ℝ, IsUnit (P t)) ∧
        (∀ t : ℝ, HasDerivAt P (M t * P t - P t * B) t) ∧
        (∀ t : ℝ, X t = P t * NormedSpace.exp (t • B)) ∧
        NormedSpace.exp ((2 * T) • B) = ((X 0)⁻¹ * X T) ^ 2 := by
  obtain ⟨P₀, B₀, hrep, _, hP₀deriv, hsq, _⟩ := real_two_period_floquet_normal_form hM hT hper
  obtain ⟨hPper, hPunit, hPderiv, hfact, hexp_conj⟩ :=
    fundamental_floquet_of_dyson hM hrep hP₀deriv hX hX0
  have hXeq := TauCeti.eq_dysonSeriesLeft_mul hM hX
  have hX0_mul : X 0 * (X 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
  refine ⟨fun t ↦ P₀ t * X 0, (X 0)⁻¹ * B₀ * X 0, hPper, hPunit, hPderiv, hfact, ?_⟩
  rw [hexp_conj (2 * T), hsq, hXeq T, sq, sq, ← mul_conj (v := (X 0)⁻¹) hX0_mul]
  simp only [Matrix.mul_assoc]

/-- **Refutation of Theorem B.2's literal real period-`T` claim (source discrepancy).** -/
theorem theoremB2_real_period_T_counterexample :
    ∃ M : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      Continuous M ∧ Function.Periodic M 1 ∧
        (¬ ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
          TauCeti.IsFloquetRepresentation M 1 P B) ∧
        (¬ ∃ (P : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℂ),
          Function.Periodic P 1 ∧ (∀ t : ℝ, IsUnit (P t)) ∧
            ∀ t : ℝ, (TauCeti.dysonSeriesLeft M t).map Complex.ofReal =
              (P t).map Complex.ofReal * NormedSpace.exp ((t : ℂ) • B)) := by
  obtain ⟨M, hM, hper, hno⟩ := TauCeti.exists_fin_two_isFloquetRepresentation_and_not.2
  refine ⟨M, hM, hper, hno, ?_⟩
  rintro ⟨P, B, hPper, hPunit, hfact⟩
  have hexp_real : ∀ t : ℝ, ∀ i j : Fin 2, (NormedSpace.exp ((t : ℂ) • B) i j).im = 0 := by
    intro t i j
    have hinv : (P t)⁻¹ * P t = 1 :=
      Matrix.nonsing_inv_mul (P t) ((Matrix.isUnit_iff_isUnit_det _).mp (hPunit t))
    have hPt : NormedSpace.exp ((t : ℂ) • B) =
        ((P t)⁻¹ * TauCeti.dysonSeriesLeft M t).map Complex.ofReal := by
      rw [map_ofReal_mul, hfact t, ← Matrix.mul_assoc, ← map_ofReal_mul, hinv, map_ofReal_one,
        Matrix.one_mul]
    rw [hPt]; simp
  have hB_im : ∀ i j : Fin 2, (B i j).im = 0 := fun i j ↦ by
    have hderiv_R : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • B)) B 0 := by
      have h :=
        TauCeti.hasDerivAt_dysonSeriesLeft (continuous_const : Continuous (fun _ : ℝ ↦ B)) 0
      rw [TauCeti.dysonSeriesLeft_zero, mul_one] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [TauCeti.dysonSeriesLeft_const]
      congr 1
    let imCLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
      { toFun := fun A ↦ (A i j).im
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r A ↦ by simp [Complex.real_smul]
        cont := Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i)) }
    have hderiv_im := imCLM.hasFDerivAt.comp_hasDerivAt 0 hderiv_R
    rw [show (⇑imCLM ∘ fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • B)) = 0 from
      funext fun t ↦ hexp_real t i j] at hderiv_im
    exact hderiv_im.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := B.map Complex.re
  have hB_eq : B = B₀.map Complex.ofReal := by ext i j; exact Complex.ext rfl (hB_im i j)
  apply hno
  refine ⟨P, B₀, TauCeti.isFloquetRepresentation_iff.2 ⟨hPper, hPunit, fun t ↦ ?_⟩⟩
  have hmap_exp : (NormedSpace.exp (t • B₀)).map Complex.ofReal =
      NormedSpace.exp ((t : ℂ) • B) := by
    have hd := dysonSeriesLeft_map_ofReal (continuous_const : Continuous (fun _ : ℝ ↦ B₀)) t
    rw [TauCeti.dysonSeriesLeft_const, TauCeti.dysonSeriesLeft_const,
      show t • B₀.map Complex.ofReal = (t : ℂ) • B by
        ext i j; simp [hB_eq, Complex.real_smul]] at hd
    exact hd.symm
  have hC : (TauCeti.dysonSeriesLeft M t).map Complex.ofReal =
      (P t * NormedSpace.exp (t • B₀)).map Complex.ofReal :=
    (hfact t).trans (by rw [← hmap_exp, ← map_ofReal_mul])
  have hre : TauCeti.dysonSeriesLeft M t = P t * NormedSpace.exp (t • B₀) := by
    ext i j
    exact Complex.ofReal_injective
      (by simpa only [Matrix.map_apply] using congrFun (congrFun hC i) j)
  exact hre

/-- **Monodromy matrix characterization and uniqueness (Remarks B.1--B.3).** -/
theorem monodromy_relation_fundamental {M X : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {T : ℝ}
    (hper : Function.Periodic M T) (hX : ∀ t : ℝ, HasDerivAt X (M t * X t) t)
    (hX0 : IsUnit (X 0)) :
    let Mtilde : Matrix ι ι ℝ := (X 0)⁻¹ * X T
    IsUnit Mtilde ∧
      (∀ t : ℝ, X (t + T) = X t * Mtilde) ∧
      (∀ N : Matrix ι ι ℝ, (∀ t : ℝ, X (t + T) = X t * N) → N = Mtilde) ∧
      Mtilde = (X 0)⁻¹ * TauCeti.dysonSeriesLeft M T * X 0 ∧
      (X 0 = 1 → Mtilde = X T) ∧
      (T ≠ 0 → ∃ B : Matrix ι ι ℂ,
        NormedSpace.exp ((T : ℂ) • B) = Mtilde.map Complex.ofReal) := by
  intro Mtilde
  have hXeq := TauCeti.eq_dysonSeriesLeft_mul hM hX
  have hX0_mul : X 0 * (X 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
  have hX0_inv_mul : (X 0)⁻¹ * X 0 = 1 :=
    Matrix.nonsing_inv_mul (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
  have hMconj : Mtilde = (X 0)⁻¹ * TauCeti.dysonSeriesLeft M T * X 0 := by
    simp only [Mtilde, hXeq T, Matrix.mul_assoc]
  have hinv_unit : IsUnit (X 0)⁻¹ := ⟨⟨(X 0)⁻¹, X 0, hX0_inv_mul, hX0_mul⟩, rfl⟩
  have hMunit : IsUnit Mtilde := by
    rw [hMconj]; exact (hinv_unit.mul (TauCeti.isUnit_dysonSeriesLeft hM T)).mul hX0
  have hshift : ∀ t : ℝ, X (t + T) = X t * Mtilde := fun t ↦ by
    rw [hXeq (t + T), TauCeti.dysonSeriesLeft_add_of_periodic hM hper t, hMconj]
    calc TauCeti.dysonSeriesLeft M t * TauCeti.dysonSeriesLeft M T * X 0
        = TauCeti.dysonSeriesLeft M t * (X 0 * (X 0)⁻¹) *
            TauCeti.dysonSeriesLeft M T * X 0 := by rw [hX0_mul, Matrix.mul_one]
      _ = X t * ((X 0)⁻¹ * TauCeti.dysonSeriesLeft M T * X 0) := by
            rw [hXeq t]; simp only [Matrix.mul_assoc]
  refine ⟨hMunit, hshift, fun N hN ↦ ?_, hMconj, fun h1 ↦ by simp [Mtilde, h1], fun hT ↦ ?_⟩
  · have h0 := hN 0; rw [zero_add] at h0
    rw [← Matrix.one_mul N, ← hX0_inv_mul, Matrix.mul_assoc, ← h0]
  · obtain ⟨L, hL⟩ := Matrix.mem_range_exp_of_isUnit (isUnit_map_ofReal hMunit)
    exact ⟨(T : ℂ)⁻¹ • L, by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hT), one_smul, hL]⟩

end ContinuousFloquetNormalForm

/-! ### 3. Floquet Multipliers, Largest Floquet Exponent, and Asymptotic Stability -/

section FloquetStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An invertible real square matrix on a nonempty finite index type has strictly positive Perron
root (spectral radius). -/
theorem perronRoot_pos_of_isUnit [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    0 < Matrix.perronRoot A := by
  let Aℂ : Matrix ι ι ℂ := A.map Complex.ofReal
  have hdeg : Aℂ.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic Aℂ).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits Aℂ.charpoly).exists_eval_eq_zero hdeg
  have hz_mem : z ∈ spectrum ℂ Aℂ := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
  have hz_ne : z ≠ 0 := by
    rintro rfl
    rw [spectrum.mem_iff, map_zero, zero_sub] at hz_mem
    exact hz_mem (isUnit_map_ofReal hA).neg
  have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Aℂ := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ Aℂ) ↦ (‖k‖₊ : ℝ≥0∞)) z hz_mem
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A,
    ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hle
  exact lt_of_lt_of_le (norm_pos_iff.mpr hz_ne) hle

omit [DecidableEq ι] in
/-- `Matrix.perronRoot A < 1` if and only if `spectralRadius ℂ (A.map Complex.ofReal) < 1`. -/
theorem perronRoot_lt_one_iff_spectralRadius_lt_one (A : Matrix ι ι ℝ) :
    Matrix.perronRoot A < 1 ↔ spectralRadius ℂ (A.map Complex.ofReal) < 1 := by
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A]
  exact ENNReal.ofReal_lt_one.symm

private theorem spectrum_conj {A U : Matrix ι ι ℝ} (hU : IsUnit U) :
    spectrum ℂ ((U⁻¹ * A * U).map Complex.ofReal) = spectrum ℂ (A.map Complex.ofReal) := by
  have hchar : ((U⁻¹ * A * U).map Complex.ofReal).charpoly = (A.map Complex.ofReal).charpoly := by
    rw [Matrix.charpoly_map_ofReal, Matrix.charpoly_map_ofReal, Matrix.charpoly_mul_comm,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det _).mp hU),
      Matrix.one_mul]
  ext z; simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar]

/-- Conjugation by an invertible matrix preserves `Matrix.perronRoot`. -/
theorem perronRoot_conj {A U : Matrix ι ι ℝ} (hU : IsUnit U) :
    Matrix.perronRoot (U⁻¹ * A * U) = Matrix.perronRoot A := by
  simp only [Matrix.perronRoot_def, spectralRadius_eq_of_unital, spectrum_conj hU]

omit [Fintype ι] [DecidableEq ι] in
private theorem map_ofReal_eq_map_ofRealHom (A : Matrix ι ι ℝ) :
    A.map Complex.ofReal = A.map Complex.ofRealHom := rfl

private theorem isSchurStable_iff_forall_mulVec_tendsto (A : Matrix ι ι ℝ) :
    A.IsSchurStable ↔ ∀ x₀ : ι → ℝ, Tendsto (fun n : ℕ ↦ (A ^ n) *ᵥ x₀) atTop (𝓝 0) := by
  rw [Matrix.isSchurStable_iff]
  refine ⟨fun h x₀ ↦ ?_, fun h ↦ tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_⟩
  · have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ M *ᵥ x₀) := by fun_prop
    simpa [Function.comp_def, Matrix.zero_mulVec] using (hcont.tendsto 0).comp h
  · simpa [Matrix.mulVec_single_one] using (tendsto_pi_nhds.1 (h (Pi.single j 1))) i

/-- Equivalence between `Real.log (perronRoot A) / T < 0` and `perronRoot A < 1`. -/
theorem log_perronRoot_div_neg_iff [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) {T : ℝ}
    (hT : 0 < T) :
    Real.log (Matrix.perronRoot A) / T < 0 ↔ Matrix.perronRoot A < 1 := by
  have hpos := perronRoot_pos_of_isUnit hA
  rw [div_neg_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨_, hTneg⟩ ↦ by linarith) fun ⟨hlog, _⟩ ↦
    (Real.log_neg_iff hpos).mp hlog, fun hlt ↦ Or.inr ⟨(Real.log_neg_iff hpos).mpr hlt, hT⟩⟩

/-- Every complex Floquet exponent `ν ∈ spectrum ℂ B` has negative real part if and only if
`exp ((T : ℂ) • B)` has spectral radius strictly less than `1` (for `0 < T`). -/
theorem floquet_exponents_neg_re_iff_spectralRadius_lt_one (B : Matrix ι ι ℂ) {T : ℝ}
    (hT : 0 < T) :
    (∀ ν ∈ spectrum ℂ B, ν.re < 0) ↔
      spectralRadius ℂ (NormedSpace.exp ((T : ℂ) • B)) < 1 := by
  constructor
  · intro hneg
    have hhurwitz : B.IsComplexHurwitz :=
      Matrix.isComplexHurwitz_iff.2 fun z hz ↦
        hneg z (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz)
    rw [← Matrix.forall_tendsto_pow_mulVec_atTop_nhds_zero_iff_spectralRadius_lt_one]
    intro v
    refine ((hhurwitz.tendsto_exp_smul_mulVec_atTop_zero v).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hT)).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hpow : (NormedSpace.exp ((T : ℂ) • B)) ^ n = NormedSpace.exp (((n : ℝ) * T) • B) := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ih]
        have hcomm : Commute (((m : ℝ) * T) • B) ((T : ℂ) • B) := by
          rw [show ((m : ℝ) * T) • B = (((m : ℝ) * T : ℝ) : ℂ) • B by
            ext i j; simp [Complex.real_smul]]
          exact ((Commute.refl B).smul_left _).smul_right _
        rw [← Matrix.exp_add_of_commute _ _ hcomm]
        congr 1; ext i j; simp [Complex.real_smul]; ring
    rw [hpow]
  · intro hrad ν hν
    have hTν : (T : ℂ) * ν ∈ spectrum ℂ ((T : ℂ) • B) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hν ⊢
      obtain ⟨v, hv, hBv⟩ := hν
      exact ⟨v, hv, by rw [Matrix.smul_mulVec, hBv, smul_smul]⟩
    have hexp_mem := spectrum.exp_mem_exp ((T : ℂ) • B) hTν
    have hnorm_lt : ‖NormedSpace.exp ((T : ℂ) * ν)‖ < 1 := by
      have hle : (‖NormedSpace.exp ((T : ℂ) * ν)‖₊ : ℝ≥0∞) ≤
          spectralRadius ℂ (NormedSpace.exp ((T : ℂ) • B)) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) ↦ (‖k‖₊ : ℝ≥0∞)) _ hexp_mem
      exact_mod_cast hle.trans_lt hrad
    rw [← Complex.exp_eq_exp_ℂ, Complex.norm_exp,
      show ((T : ℂ) * ν).re = T * ν.re by simp, Real.exp_lt_one_iff] at hnorm_lt
    exact (mul_neg_iff.mp hnorm_lt).elim (fun ⟨_, h⟩ ↦ h) fun ⟨h, _⟩ ↦ absurd h hT.not_gt

/-- Discrete-time Schur stability equivalences for an invertible monodromy matrix `Mtilde` and
period `T > 0`. -/
theorem isSchurStable_tfae_tail [Nonempty ι] {Mtilde : Matrix ι ι ℝ}
    (hMunit : IsUnit Mtilde) {T : ℝ} (hT : 0 < T) :
    List.TFAE [
      ∀ x₀ : ι → ℝ, Tendsto (fun n : ℕ ↦ (Mtilde ^ n) *ᵥ x₀) atTop (𝓝 0),
      Tendsto (fun n : ℕ ↦ Mtilde ^ n) atTop (𝓝 0),
      spectralRadius ℂ (Mtilde.map Complex.ofReal) < 1,
      ∀ μ ∈ spectrum ℂ (Mtilde.map Complex.ofReal), ‖μ‖ < 1,
      Real.log (Matrix.perronRoot Mtilde) / T < 0
    ] := by
  tfae_have 1 ↔ 2 := (isSchurStable_iff_forall_mulVec_tendsto Mtilde).symm
  tfae_have 2 ↔ 3 := by
    rw [← Matrix.isSchurStable_iff, Matrix.isSchurStable_iff_spectralRadius_lt_one,
      map_ofReal_eq_map_ofRealHom]
  tfae_have 2 ↔ 4 := by
    rw [← Matrix.isSchurStable_iff, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one,
      map_ofReal_eq_map_ofRealHom]
  tfae_have 3 ↔ 5 := by
    rw [← perronRoot_lt_one_iff_spectralRadius_lt_one, log_perronRoot_div_neg_iff hMunit hT]
  tfae_finish

/-- If a matrix propagator `X` is continuous on `[0, T]` and satisfies the period-shift relation
`X (r + n * T) = X r * Mtilde ^ n` with `spectralRadius ℂ (Mtilde.map Complex.ofReal) < 1`, then
every trajectory `t ↦ X t *ᵥ x₀` converges to `0` as `t → ∞`. -/
theorem tendsto_mulVec_atTop_zero_of_period_pow_lt_one [Nonempty ι] {X : ℝ → Matrix ι ι ℝ}
    {Mtilde : Matrix ι ι ℝ} {T : ℝ} (hT : 0 < T) (hX : ContinuousOn X (Set.Icc 0 T))
    (hpow : ∀ (n : ℕ) (r : ℝ), X (r + (n : ℝ) * T) = X r * Mtilde ^ n)
    (hrad : spectralRadius ℂ (Mtilde.map Complex.ofReal) < 1) (x₀ : ι → ℝ) :
    Tendsto (fun t : ℝ ↦ X t *ᵥ x₀) atTop (𝓝 0) := by
  have hschur : Mtilde.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_spectralRadius_lt_one, ← map_ofReal_eq_map_ofRealHom]; exact hrad
  have hvec := (isSchurStable_iff_forall_mulVec_tendsto Mtilde).mp hschur x₀
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hX
  let K₀ : ℝ := max K 0
  have hnorm_t : Tendsto (fun t : ℝ ↦ ‖(Mtilde ^ ⌊t / T⌋₊) *ᵥ x₀‖) atTop (𝓝 0) := by
    simpa using (hvec.comp (tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hT))).norm
  have hbound : ∀ᶠ t : ℝ in atTop, ‖X t *ᵥ x₀‖ ≤ K₀ * ‖(Mtilde ^ ⌊t / T⌋₊) *ᵥ x₀‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    let n : ℕ := ⌊t / T⌋₊
    let r : ℝ := t - (n : ℝ) * T
    have hr0 : 0 ≤ r := by
      have hfl := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg ht hT.le)) hT.le
      rw [div_mul_cancel₀ t hT.ne'] at hfl; dsimp only [r, n]; linarith
    have hrT : r ≤ T := by
      have hfl := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t / T)) hT
      rw [add_mul, one_mul, div_mul_cancel₀ t hT.ne'] at hfl; dsimp only [r, n]; linarith
    rw [show X t = X r * Mtilde ^ n by rw [show t = r + (n : ℝ) * T by dsimp only [r]; ring,
      hpow n r], ← Matrix.mulVec_mulVec]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      (mul_le_mul_of_nonneg_right ((hK r ⟨hr0, hrT⟩).trans (le_max_left K 0)) (norm_nonneg _))
  exact squeeze_zero_norm' hbound (by simpa [mul_zero] using hnorm_t.const_mul K₀)

/-- **Floquet asymptotic stability equivalence (continuous-time `T`-periodic linear systems,
Appendix B L845--850).** -/
theorem continuous_periodic_asymptotic_stability_tfae [Nonempty ι]
    {M X : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic M T) (hX : ∀ t : ℝ, HasDerivAt X (M t * X t) t)
    (hX0 : IsUnit (X 0)) :
    let Mtilde : Matrix ι ι ℝ := (X 0)⁻¹ * X T
    List.TFAE [
      ∀ x : ℝ → ι → ℝ, (∀ t : ℝ, HasDerivAt x (M t *ᵥ x t) t) → Tendsto x atTop (𝓝 0),
      ∀ x₀ : ι → ℝ, Tendsto (fun t : ℝ ↦ TauCeti.dysonSeriesLeft M t *ᵥ x₀) atTop (𝓝 0),
      ∀ x₀ : ι → ℝ, Tendsto (fun n : ℕ ↦ (Mtilde ^ n) *ᵥ x₀) atTop (𝓝 0),
      Tendsto (fun n : ℕ ↦ Mtilde ^ n) atTop (𝓝 0),
      spectralRadius ℂ (Mtilde.map Complex.ofReal) < 1,
      ∀ μ ∈ spectrum ℂ (Mtilde.map Complex.ofReal), ‖μ‖ < 1,
      Real.log (Matrix.perronRoot Mtilde) / T < 0
    ] := by
  intro Mtilde
  obtain ⟨hMunit, _, _, hMconj, _, _⟩ := monodromy_relation_fundamental hM hper hX hX0
  have htail := isSchurStable_tfae_tail (Mtilde := Mtilde) hMunit hT
  have hMconj' : Mtilde = (X 0)⁻¹ * TauCeti.dysonSeriesLeft M T * X 0 := hMconj
  have hspec_eq : spectrum ℂ (Mtilde.map Complex.ofReal) =
      spectrum ℂ ((TauCeti.dysonSeriesLeft M T).map Complex.ofReal) := by
    rw [hMconj', spectrum_conj hX0]
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h x₀ ↦ h _ (TauCeti.hasDerivAt_dysonSeriesLeft_mulVec hM x₀), fun h x hx ↦ ?_⟩
    rw [show x = fun t ↦ TauCeti.dysonSeriesLeft M t *ᵥ x 0 from
      funext (TauCeti.eq_dysonSeriesLeft_mulVec hM hx)]
    exact h (x 0)
  tfae_have 3 ↔ 4 := htail.out 1 2
  tfae_have 4 ↔ 5 := htail.out 2 3
  tfae_have 4 ↔ 6 := htail.out 2 4
  tfae_have 5 ↔ 7 := htail.out 3 5
  tfae_have 2 → 3 := by
    intro h x₀
    have hX0_mul : X 0 * (X 0)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
    have hX0_inv_mul : (X 0)⁻¹ * X 0 = 1 :=
      Matrix.nonsing_inv_mul (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
    have hpow_conj : ∀ n : ℕ, Mtilde ^ n = (X 0)⁻¹ * TauCeti.dysonSeriesLeft M T ^ n * X 0 :=
      fun n ↦ by rw [hMconj', pow_conj (v := (X 0)⁻¹) hX0_mul hX0_inv_mul]
    have hcont : Continuous (fun v : ι → ℝ ↦ (X 0)⁻¹ *ᵥ v) := by fun_prop
    have hlim := (hcont.tendsto 0).comp
      ((h (X 0 *ᵥ x₀)).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT))
    rw [Matrix.mulVec_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [TauCeti.dysonSeriesLeft_natCast_mul_of_periodic hM hper n, hpow_conj n,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  tfae_have 5 → 2 := by
    intro hrad x₀
    have hpow : ∀ (n : ℕ) (r : ℝ), TauCeti.dysonSeriesLeft M (r + (n : ℝ) * T) =
        TauCeti.dysonSeriesLeft M r * TauCeti.dysonSeriesLeft M T ^ n := fun n r ↦ by
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [show r + ((m + 1 : ℕ) : ℝ) * T = (r + (m : ℝ) * T) + T by push_cast; ring,
          TauCeti.dysonSeriesLeft_add_of_periodic hM hper, ihm, pow_succ, Matrix.mul_assoc]
    have hrad' : spectralRadius ℂ ((TauCeti.dysonSeriesLeft M T).map Complex.ofReal) < 1 := by
      rw [spectralRadius_eq_of_unital, ← hspec_eq, ← spectralRadius_eq_of_unital]; exact hrad
    exact tendsto_mulVec_atTop_zero_of_period_pow_lt_one hT
      (TauCeti.continuous_dysonSeriesLeft hM).continuousOn hpow hrad' x₀
  tfae_finish

/-- Continuous-time `T`-periodic linear systems are asymptotically stable iff the largest Floquet
exponent `Real.log (perronRoot ((X 0)⁻¹ * X T)) / T < 0`. -/
theorem continuous_periodic_tendsto_zero_iff_log_perronRoot_lt_zero [Nonempty ι]
    {M X : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic M T) (hX : ∀ t : ℝ, HasDerivAt X (M t * X t) t)
    (hX0 : IsUnit (X 0)) :
    (∀ x : ℝ → ι → ℝ, (∀ t : ℝ, HasDerivAt x (M t *ᵥ x t) t) → Tendsto x atTop (𝓝 0)) ↔
      Real.log (Matrix.perronRoot ((X 0)⁻¹ * X T)) / T < 0 :=
  (continuous_periodic_asymptotic_stability_tfae hM hT hper hX hX0).out 1 7

/-- Continuous-time `T`-periodic linear systems are asymptotically stable iff the monodromy matrix
has complex spectral radius strictly less than `1`. -/
theorem continuous_periodic_tendsto_zero_iff_spectralRadius_lt_one [Nonempty ι]
    {M X : ℝ → Matrix ι ι ℝ} (hM : Continuous M) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic M T) (hX : ∀ t : ℝ, HasDerivAt X (M t * X t) t)
    (hX0 : IsUnit (X 0)) :
    (∀ x : ℝ → ι → ℝ, (∀ t : ℝ, HasDerivAt x (M t *ᵥ x t) t) → Tendsto x atTop (𝓝 0)) ↔
      spectralRadius ℂ (((X 0)⁻¹ * X T).map Complex.ofReal) < 1 :=
  (continuous_periodic_asymptotic_stability_tfae hM hT hper hX hX0).out 1 5

end FloquetStability

end Papers.arxiv_2406_16787
