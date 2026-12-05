module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Li, "Analysis of The Limiting
   Spectral Distribution of Large Random Matrices of The Marčenko-Pastur Type",
   arXiv:2408.10068, https://arxiv.org/abs/2408.10068, DOI:
   https://doi.org/10.1142/S2010326325500078. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.DeformedMarchenkoPastur
import Papers.arxiv_2408_10068.TechnicalLemmas
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic

/-!
# Core Carriers, Auxiliary Integrals, and Master Equations for Deformed Marčenko–Pastur Laws

Core carriers, Stieltjes transform objects, auxiliary integrals, master equation identities, and
real boundary extension domains for `arXiv:2408.10068`, proved under standard Lean axioms.

## Main declarations

* `upperHalfNhd`, `nonsigSet`: upper-half-plane neighborhood `𝔑(x, ε)` and open set `D`.
* `limitingMeasure`, `stieltjesM`, `shiftedArg`: deformed Marčenko–Pastur law `F`, Stieltjes
  transform `m(z)`, and shifted spectral argument solving `m(z) = m_B(shiftedArg γ A B z)`.
* `alphaAux`, `betaAux`, `alphaDiag`, `betaDiag`: auxiliary integrals, master positivity identity
  `1 - α(z, z*) β(z, z*) = (Im z / Im m(z)) α(z, z*) > 0`, Cauchy–Schwarz bounds, and two-point
  difference identity for `m(z₁) - m(z₂)`.
* `underlineM`, `limitingDensity`, `extDomainA`, `realStieltjesB`, `supportDomainH`, `xMap`,
  `xMapDerivExpr`: boundary Stieltjes limit `m̲(x)`, density `f(x)`, open extension domains `E(A)`
  and `ℋ`, real Stieltjes transform `m_B(h)`, inverse map `x(h)`, and derivative expression.

## Source correspondence

* `\label{eq:main_eq}` (`draft.tex:280-283`): `limitingMeasure`, `stieltjesM`, `shiftedArg`,
  `stieltjesM_master_eq`.
* `\label{eq:def_D}` (`draft.tex:304-310`): `upperHalfNhd`, `nonsigSet`, `isOpen_nonsigSet`.
* `\label{eq:ineq_core}` (`draft.tex:325-346, 387, 390, 437, 443`): `alphaAux`, `betaAux`,
  `alphaDiag`, `betaDiag`, `one_sub_alphaDiag_mul_betaDiag_eq`, `stieltjesM_sub_stieltjesM_eq`.
* `\label{eq:expression_density}`,
  `\label{eq:derivative_x_to_h_positive}` (`draft.tex:354-357, 564-568, 628-652`): `underlineM`,
  `limitingDensity`, `extDomainA`, `realStieltjesB`, `supportDomainH`, `xMap`, `xMapDerivExpr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_10068

open Filter MeasureTheory ProbabilityTheory Complex Set
open scoped Topology ComplexConjugate

/-! ### Upper-half-plane neighborhoods and the non-singular set `D` -/

/-- Closed-ball intersection `{z ∈ ℂ | ‖z - x‖ ≤ ε ∧ 0 < Im z}` in the open upper half-plane. -/
def upperHalfNhd (x ε : ℝ) : Set ℂ := {z : ℂ | ‖z - (x : ℂ)‖ ≤ ε ∧ 0 < z.im}
/-- Explicit set description of `upperHalfNhd`. -/
theorem upperHalfNhd_def (x ε : ℝ) :
    upperHalfNhd x ε = {z : ℂ | ‖z - (x : ℂ)‖ ≤ ε ∧ 0 < z.im} := by rfl
/-- Membership characterization for `upperHalfNhd`. -/
@[simp, grind =] theorem mem_upperHalfNhd_iff {x ε : ℝ} {z : ℂ} :
    z ∈ upperHalfNhd x ε ↔ ‖z - (x : ℂ)‖ ≤ ε ∧ 0 < z.im := Iff.rfl
/-- Monotonicity of `upperHalfNhd` in the radius parameter. -/
theorem upperHalfNhd_mono {x ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    upperHalfNhd x ε₁ ⊆ upperHalfNhd x ε₂ := fun _ hz ↦ ⟨hz.1.trans hε, hz.2⟩

/-- Shifted inclusion for upper-half-plane neighborhoods when `|y - x| + δ ≤ ε`. -/
theorem upperHalfNhd_subset_of_abs_sub_le {x y δ ε : ℝ} (h : |y - x| + δ ≤ ε) :
    upperHalfNhd y δ ⊆ upperHalfNhd x ε := by
  intro z hz; rw [mem_upperHalfNhd_iff] at hz ⊢
  have hsub : z - (x : ℂ) = (z - (y : ℂ)) + ((y - x : ℝ) : ℂ) := by rw [Complex.ofReal_sub]; ring
  refine ⟨(hsub ▸ norm_add_le _ _).trans ?_, hz.2⟩
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hz.1]

/-- Non-singular set of `B`: real points possessing a neighborhood `upperHalfNhd x ε` (`ε > 0`) on
which `resolventTransform B` is bounded. -/
def nonsigSet (B : Measure ℝ) : Set ℝ :=
  {x : ℝ | ∃ ε > 0, ∃ C : ℝ, ∀ z ∈ upperHalfNhd x ε, ‖resolventTransform B z‖ ≤ C}
/-- Explicit set description of `nonsigSet`. -/
theorem nonsigSet_def (B : Measure ℝ) : nonsigSet B =
    {x : ℝ | ∃ ε > 0, ∃ C : ℝ, ∀ z ∈ upperHalfNhd x ε, ‖resolventTransform B z‖ ≤ C} := by rfl
/-- Membership characterization for `nonsigSet`. -/
@[simp, grind =] theorem mem_nonsigSet_iff {B : Measure ℝ} {x : ℝ} :
    x ∈ nonsigSet B ↔ ∃ ε > 0, ∃ C : ℝ, ∀ z ∈ upperHalfNhd x ε, ‖resolventTransform B z‖ ≤ C :=
  Iff.rfl

/-- The non-singular set `nonsigSet B` is open in `ℝ`. -/
theorem isOpen_nonsigSet (B : Measure ℝ) : IsOpen (nonsigSet B) := by
  rw [Metric.isOpen_iff]; intro x hx
  obtain ⟨ε, hε, C, hC⟩ := mem_nonsigSet_iff.mp hx
  refine ⟨ε / 2, half_pos hε, fun y hy ↦ mem_nonsigSet_iff.mpr ⟨ε / 2, half_pos hε, C, ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy
  exact fun z hz ↦ hC z (upperHalfNhd_subset_of_abs_sub_le (by linarith) hz)

/-! ### Limiting spectral measure, Stieltjes transform, and auxiliary definitions -/

/-- Limiting spectral distribution associated with aspect ratio `γ` and baseline laws `A, B`. -/
noncomputable def limitingMeasure (γ : ℝ) (A B : Measure ℝ) : Measure ℝ :=
  ProbabilityTheory.deformedMarchenkoPasturMeasure γ A B
/-- Explicit characterization of `limitingMeasure`. -/
theorem limitingMeasure_def (γ : ℝ) (A B : Measure ℝ) :
    limitingMeasure γ A B = ProbabilityTheory.deformedMarchenkoPasturMeasure γ A B := by rfl

/-- Stieltjes transform `m(z)` of `limitingMeasure γ A B`. -/
noncomputable def stieltjesM (γ : ℝ) (A B : Measure ℝ) (z : ℂ) : ℂ :=
  resolventTransform (limitingMeasure γ A B) z
/-- Unapplied function identity for `stieltjesM`. -/
theorem stieltjesM_def (γ : ℝ) (A B : Measure ℝ) :
    stieltjesM γ A B = resolventTransform (limitingMeasure γ A B) := by rfl
/-- Evaluation formula for `stieltjesM` as the resolvent transform of `limitingMeasure`. -/
theorem stieltjesM_apply (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    stieltjesM γ A B z = resolventTransform (limitingMeasure γ A B) z := by rfl
/-- Conjugation symmetry `m(conj z) = conj (m(z))` of `stieltjesM`. -/
@[simp, grind =] theorem stieltjesM_conj (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    stieltjesM γ A B (conj z) = conj (stieltjesM γ A B z) :=
  MeasureTheory.Measure.resolventTransform_conj (limitingMeasure γ A B) z

/-- Shifted spectral argument `z - γ ∫ u / (1 + u m(z)) dA(u)` in the master equation. -/
noncomputable def shiftedArg (γ : ℝ) (A B : Measure ℝ) (z : ℂ) : ℂ :=
  z - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A
/-- Unapplied function identity for `shiftedArg`. -/
theorem shiftedArg_def (γ : ℝ) (A B : Measure ℝ) : shiftedArg γ A B =
    fun z : ℂ ↦ z - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A := by rfl
/-- Evaluation formula for `shiftedArg`. -/
theorem shiftedArg_apply (γ : ℝ) (A B : Measure ℝ) (z : ℂ) : shiftedArg γ A B z =
    z - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A := by rfl
/-- Conjugation symmetry of `shiftedArg`. -/
@[simp, grind =] theorem shiftedArg_conj (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    shiftedArg γ A B (conj z) = conj (shiftedArg γ A B z) := by
  rw [shiftedArg_apply, shiftedArg_apply, map_sub, map_mul, Complex.conj_ofReal]; congr 2
  exact (integral_congr_ae (ae_of_all _ fun u ↦ by simp [stieltjesM_conj])).trans integral_conj

/-- Two-point auxiliary integral `α(z₁, z₂)` against `B`. -/
noncomputable def alphaAux (γ : ℝ) (A B : Measure ℝ) (z₁ z₂ : ℂ) : ℂ :=
  ∫ τ : ℝ, (((τ : ℂ) - shiftedArg γ A B z₁) * ((τ : ℂ) - shiftedArg γ A B z₂))⁻¹ ∂B
/-- Unapplied function identity for `alphaAux`. -/
theorem alphaAux_def (γ : ℝ) (A B : Measure ℝ) : alphaAux γ A B = fun z₁ z₂ ↦
    ∫ τ : ℝ, (((τ : ℂ) - shiftedArg γ A B z₁) * ((τ : ℂ) - shiftedArg γ A B z₂))⁻¹ ∂B := by rfl
/-- Evaluation formula for `alphaAux`. -/
theorem alphaAux_apply (γ : ℝ) (A B : Measure ℝ) (z₁ z₂ : ℂ) : alphaAux γ A B z₁ z₂ =
    ∫ τ : ℝ, (((τ : ℂ) - shiftedArg γ A B z₁) * ((τ : ℂ) - shiftedArg γ A B z₂))⁻¹ ∂B := by rfl

/-- Two-point auxiliary integral `β(z₁, z₂)` against `A`, scaled by `γ`. -/
noncomputable def betaAux (γ : ℝ) (A B : Measure ℝ) (z₁ z₂ : ℂ) : ℂ := (γ : ℂ) * ∫ u : ℝ,
  ((u : ℂ) ^ 2) / ((1 + (u : ℂ) * stieltjesM γ A B z₁) * (1 + (u : ℂ) * stieltjesM γ A B z₂)) ∂A
/-- Unapplied function identity for `betaAux`. -/
theorem betaAux_def (γ : ℝ) (A B : Measure ℝ) : betaAux γ A B = fun z₁ z₂ ↦ (γ : ℂ) * ∫ u : ℝ,
    ((u : ℂ) ^ 2) / ((1 + (u : ℂ) * stieltjesM γ A B z₁) *
      (1 + (u : ℂ) * stieltjesM γ A B z₂)) ∂A := by rfl
/-- Evaluation formula for `betaAux`. -/
theorem betaAux_apply (γ : ℝ) (A B : Measure ℝ) (z₁ z₂ : ℂ) : betaAux γ A B z₁ z₂ =
    (γ : ℂ) * ∫ u : ℝ, ((u : ℂ) ^ 2) / ((1 + (u : ℂ) * stieltjesM γ A B z₁) *
      (1 + (u : ℂ) * stieltjesM γ A B z₂)) ∂A := by rfl

/-- Real conjugate-diagonal auxiliary integral `α(z, z*) = ∫ ‖τ - shiftedArg z‖⁻² dB(τ)`. -/
noncomputable def alphaDiag (γ : ℝ) (A B : Measure ℝ) (z : ℂ) : ℝ :=
  ∫ τ : ℝ, (‖(τ : ℂ) - shiftedArg γ A B z‖ ^ 2)⁻¹ ∂B
/-- Unapplied function identity for `alphaDiag`. -/
theorem alphaDiag_def (γ : ℝ) (A B : Measure ℝ) :
    alphaDiag γ A B = fun z ↦ ∫ τ : ℝ, (‖(τ : ℂ) - shiftedArg γ A B z‖ ^ 2)⁻¹ ∂B := by rfl
/-- Evaluation formula for `alphaDiag`. -/
theorem alphaDiag_apply (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    alphaDiag γ A B z = ∫ τ : ℝ, (‖(τ : ℂ) - shiftedArg γ A B z‖ ^ 2)⁻¹ ∂B := by rfl

/-- Real conjugate-diagonal auxiliary integral `β(z, z*) = γ ∫ u² / ‖1 + u m(z)‖² dA(u)`. -/
noncomputable def betaDiag (γ : ℝ) (A B : Measure ℝ) (z : ℂ) : ℝ :=
  γ * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ^ 2 ∂A
/-- Unapplied function identity for `betaDiag`. -/
theorem betaDiag_def (γ : ℝ) (A B : Measure ℝ) : betaDiag γ A B =
    fun z ↦ γ * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ^ 2 ∂A := by rfl
/-- Evaluation formula for `betaDiag`. -/
theorem betaDiag_apply (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    betaDiag γ A B z = γ * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ^ 2 ∂A := by rfl

/-- Evaluating `alphaAux` at `(z, conj z)` recovers `alphaDiag`. -/
@[simp, grind =] theorem alphaAux_conj_right (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    alphaAux γ A B z (conj z) = (alphaDiag γ A B z : ℂ) := by
  rw [alphaAux_apply, alphaDiag_apply]
  refine (integral_congr_ae (ae_of_all _ fun τ ↦ ?_)).trans integral_ofReal
  have hconj : (τ : ℂ) - shiftedArg γ A B (conj z) = conj ((τ : ℂ) - shiftedArg γ A B z) := by
    simp [shiftedArg_conj]
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Evaluating `betaAux` at `(z, conj z)` recovers `betaDiag`. -/
@[simp, grind =] theorem betaAux_conj_right (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    betaAux γ A B z (conj z) = (betaDiag γ A B z : ℂ) := by
  rw [betaAux_apply, betaDiag_apply, Complex.ofReal_mul]; congr 1
  refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans integral_ofReal
  have hconj : 1 + (u : ℂ) * stieltjesM γ A B (conj z) =
      conj (1 + (u : ℂ) * stieltjesM γ A B z) := by simp [stieltjesM_conj]
  rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Nonnegativity of `betaDiag` whenever `0 ≤ γ`. -/
theorem betaDiag_nonneg {γ : ℝ} {A B : Measure ℝ} {z : ℂ} (hγ : 0 ≤ γ) :
    0 ≤ betaDiag γ A B z := by
  rw [betaDiag_apply]
  exact mul_nonneg hγ (integral_nonneg fun u ↦ div_nonneg (sq_nonneg u) (sq_nonneg _))

/-! ### Master equation, core positivity inequality, and Cauchy–Schwarz bounds -/

private theorem one_add_ofReal_mul_ne_zero {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    1 + (u : ℂ) * m ≠ 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · exact fun h0 ↦ mul_ne_zero hu hm (by simpa using congrArg Complex.im h0)

private theorem norm_div_one_add_le {m : ℂ} (hm : m.im ≠ 0) (u : ℝ) :
    ‖(u : ℂ) / (1 + (u : ℂ) * m)‖ ≤ |m.im|⁻¹ := by
  have hpos : 0 < ‖1 + (u : ℂ) * m‖ := norm_pos_iff.mpr (one_add_ofReal_mul_ne_zero hm u)
  have him_pos : 0 < |m.im| := abs_pos.mpr hm
  have him_le : |u| * |m.im| ≤ ‖1 + (u : ℂ) * m‖ :=
    (by simp [abs_mul] : |u| * |m.im| = |(1 + (u : ℂ) * m).im|).trans_le (Complex.abs_im_le_norm _)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hpos, mul_comm]
  calc |u| = |u| * |m.im| * |m.im|⁻¹ := by rw [mul_inv_cancel_right₀ him_pos.ne']
    _ ≤ ‖1 + (u : ℂ) * m‖ * |m.im|⁻¹ :=
        mul_le_mul_of_nonneg_right him_le (inv_nonneg.mpr him_pos.le)

private theorem continuous_div_one_add {m : ℂ} (hm : m.im ≠ 0) :
    Continuous (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) :=
  Complex.continuous_ofReal.div
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (one_add_ofReal_mul_ne_zero hm)

private theorem integrable_div_one_add {A : Measure ℝ} [IsFiniteMeasure A] {m : ℂ}
    (hm : m.im ≠ 0) : Integrable (fun u : ℝ ↦ (u : ℂ) / (1 + (u : ℂ) * m)) A :=
  Integrable.of_bound (continuous_div_one_add hm).aestronglyMeasurable |m.im|⁻¹
    (ae_of_all _ (norm_div_one_add_le hm))

private theorem im_div_one_add (m : ℂ) (u : ℝ) :
    ((u : ℂ) / (1 + (u : ℂ) * m)).im = -m.im * (u ^ 2 / ‖1 + (u : ℂ) * m‖ ^ 2) := by
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
  simp only [ofReal_re, ofReal_im, add_re, add_im, one_re, one_im, mul_re, mul_im, zero_mul,
    add_zero, zero_add, zero_div, zero_sub]; ring

private theorem im_resolventTransform_shiftedArg (γ : ℝ) (A B : Measure ℝ) [IsFiniteMeasure B]
    (z : ℂ) : (resolventTransform B (shiftedArg γ A B z)).im =
      (shiftedArg γ A B z).im * alphaDiag γ A B z := by
  rw [MeasureTheory.im_resolventTransform, alphaDiag_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
  dsimp only
  have hns : (τ - (shiftedArg γ A B z).re) ^ 2 + (shiftedArg γ A B z).im ^ 2 =
      ‖(τ : ℂ) - shiftedArg γ A B z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [hns, div_eq_mul_inv]

private theorem integral_norm_resolvent_shiftedArg_sq (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    (∫ τ : ℝ, ‖resolvent (R := ℝ) (shiftedArg γ A B z) τ‖ ^ 2 ∂B) = alphaDiag γ A B z := by
  rw [alphaDiag_apply]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, inv_pow])

private theorem gamma_mul_integral_norm_div_stieltjesM_sq (γ : ℝ) (A B : Measure ℝ) (z : ℂ) :
    γ * ∫ u : ℝ, ‖(u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z)‖ ^ 2 ∂A = betaDiag γ A B z := by
  rw [betaDiag_apply]
  exact congrArg (γ * ·) (integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]))

section UpperHalfPlane

variable {γ : ℝ} {A B : Measure ℝ} [IsProbabilityMeasure A] [IsProbabilityMeasure B]

/-- For `0 ≤ γ` and probability measures `A, B`, `limitingMeasure γ A B` is a probability
measure. -/
theorem isProbabilityMeasure_limitingMeasure (hγ : 0 ≤ γ) :
    IsProbabilityMeasure (limitingMeasure γ A B) :=
  ProbabilityTheory.isProbabilityMeasure_deformedMarchenkoPasturMeasure hγ

/-- Identification of `stieltjesM` on `ℂ⁺` with `deformedMarchenkoPasturStieltjes`. -/
theorem stieltjesM_eq_deformedMarchenkoPasturStieltjes {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    stieltjesM γ A B z = ProbabilityTheory.deformedMarchenkoPasturStieltjes γ A B z :=
  ProbabilityTheory.resolventTransform_deformedMarchenkoPasturMeasure hγ hz

/-- Uniqueness of the upper-half-plane fixed point characterizing `stieltjesM`. -/
theorem eq_stieltjesM_of_fixedPoint {z m : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) (hm : 0 < m.im)
    (hfix : m = resolventTransform B (z - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * m) ∂A)) :
    m = stieltjesM γ A B z :=
  (ProbabilityTheory.eq_deformedMarchenkoPasturStieltjes_of_fixedPoint hγ hz hm hfix).trans
    (stieltjesM_eq_deformedMarchenkoPasturStieltjes hγ hz).symm

/-- On the open upper half-plane, `stieltjesM` has strictly positive imaginary part. -/
theorem im_stieltjesM_pos {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) : 0 < (stieltjesM γ A B z).im :=
  stieltjesM_eq_deformedMarchenkoPasturStieltjes (A := A) (B := B) hγ hz ▸
    ProbabilityTheory.im_deformedMarchenkoPasturStieltjes_pos hγ hz

/-- Holomorphicity of `stieltjesM` on `{z : ℂ | 0 < z.im}`. -/
theorem differentiableOn_stieltjesM (hγ : 0 ≤ γ) :
    DifferentiableOn ℂ (stieltjesM γ A B) {z : ℂ | 0 < z.im} :=
  (ProbabilityTheory.differentiableOn_deformedMarchenkoPasturStieltjes (A := A) (B := B) hγ).congr
    fun _ hz ↦ stieltjesM_eq_deformedMarchenkoPasturStieltjes hγ hz

/-- Standard upper-half-plane norm bound `‖m(z)‖ ≤ (Im z)⁻¹` for `stieltjesM`. -/
theorem norm_stieltjesM_le_inv_im {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    ‖stieltjesM γ A B z‖ ≤ (z.im)⁻¹ := by
  have := isProbabilityMeasure_limitingMeasure (A := A) (B := B) hγ
  exact norm_stieltjes_le_inv_im hz

/-- Master fixed-point equation `m(z) = m_B(shiftedArg γ A B z)` on `ℂ⁺`. -/
theorem stieltjesM_master_eq {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    stieltjesM γ A B z = resolventTransform B (shiftedArg γ A B z) :=
  ProbabilityTheory.resolventTransform_deformedMarchenkoPasturMeasure_eq hγ hz

/-- Imaginary-part identity `Im (shiftedArg z) = Im z + β(z, z*) Im m(z)` on `ℂ⁺`. -/
theorem im_shiftedArg_eq {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    (shiftedArg γ A B z).im = z.im + betaDiag γ A B z * (stieltjesM γ A B z).im := by
  have hm : (stieltjesM γ A B z).im ≠ 0 := (im_stieltjesM_pos hγ hz).ne'
  have him_int : (∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A).im =
      -(stieltjesM γ A B z).im * ∫ u : ℝ, u ^ 2 / ‖1 + (u : ℂ) * stieltjesM γ A B z‖ ^ 2 ∂A := by
    have h1 : (∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A).im =
        ∫ u : ℝ, ((u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z)).im ∂A := by
      simpa [RCLike.im_eq_complex_im] using (integral_im (integrable_div_one_add hm)).symm
    rw [h1, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (im_div_one_add (stieltjesM γ A B z)))
  rw [shiftedArg_apply, betaDiag_apply]
  simp only [sub_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, him_int]; ring

/-- Lower bound `Im z ≤ Im (shiftedArg z)` on `ℂ⁺`. -/
theorem im_shiftedArg_ge_im {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    z.im ≤ (shiftedArg γ A B z).im := by
  rw [im_shiftedArg_eq hγ hz]
  linarith [mul_nonneg (betaDiag_nonneg (A := A) (B := B) (z := z) hγ)
    (im_stieltjesM_pos (A := A) (B := B) hγ hz).le]

/-- Strict positivity `0 < Im (shiftedArg z)` on `ℂ⁺`. -/
theorem im_shiftedArg_pos {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    0 < (shiftedArg γ A B z).im := hz.trans_le (im_shiftedArg_ge_im hγ hz)

/-- Pointwise kernel lower bound `Im z ≤ ‖τ - shiftedArg z‖` for real `τ`. -/
theorem norm_sub_shiftedArg_ge_im {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) (τ : ℝ) :
    z.im ≤ ‖(τ : ℂ) - shiftedArg γ A B z‖ :=
  (im_shiftedArg_ge_im hγ hz).trans
    ((le_abs_self _).trans (by simpa using Complex.abs_im_le_norm ((τ : ℂ) - shiftedArg γ A B z)))

/-- Strict positivity `0 < α(z, z*)` on `ℂ⁺`. -/
theorem alphaDiag_pos {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) : 0 < alphaDiag γ A B z := by
  have hw : 0 < (shiftedArg γ A B z).im := im_shiftedArg_pos hγ hz
  have hpos := MeasureTheory.im_resolventTransform_pos (IsProbabilityMeasure.ne_zero B) hw
  rw [im_resolventTransform_shiftedArg] at hpos
  exact pos_of_mul_pos_right hpos hw.le

/-- Imaginary part of the master equation: `Im m(z) = (Im z + β(z, z*) Im m(z)) * α(z, z*)`. -/
theorem im_stieltjesM_eq_add_mul_alphaDiag {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    (stieltjesM γ A B z).im =
      (z.im + betaDiag γ A B z * (stieltjesM γ A B z).im) * alphaDiag γ A B z := by
  have h := congrArg Complex.im (stieltjesM_master_eq (A := A) (B := B) hγ hz)
  rwa [im_resolventTransform_shiftedArg, im_shiftedArg_eq hγ hz] at h

/-- Master algebraic identity `1 - α(z, z*) β(z, z*) = (Im z / Im m(z)) α(z, z*)` on `ℂ⁺`. -/
theorem one_sub_alphaDiag_mul_betaDiag_eq {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    1 - alphaDiag γ A B z * betaDiag γ A B z =
      (z.im / (stieltjesM γ A B z).im) * alphaDiag γ A B z := by
  have hm : 0 < (stieltjesM γ A B z).im := im_stieltjesM_pos hγ hz
  have him := im_stieltjesM_eq_add_mul_alphaDiag (A := A) (B := B) hγ hz
  field_simp [hm.ne']; linarith

/-- Strict positivity `0 < 1 - α(z, z*) β(z, z*)` on `ℂ⁺`. -/
theorem one_sub_alphaDiag_mul_betaDiag_pos {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    0 < 1 - alphaDiag γ A B z * betaDiag γ A B z := by
  rw [one_sub_alphaDiag_mul_betaDiag_eq hγ hz]
  exact mul_pos (div_pos hz (im_stieltjesM_pos hγ hz)) (alphaDiag_pos hγ hz)

/-- Core product bound `α(z, z*) β(z, z*) < 1` on `ℂ⁺`. -/
theorem alphaDiag_mul_betaDiag_lt_one {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    alphaDiag γ A B z * betaDiag γ A B z < 1 := by
  linarith [one_sub_alphaDiag_mul_betaDiag_pos (A := A) (B := B) hγ hz]

private theorem memLp_norm_resolvent_shiftedArg {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    MemLp (fun τ : ℝ ↦ ‖resolvent (R := ℝ) (shiftedArg γ A B z) τ‖) 2 B := by
  have hw : (shiftedArg γ A B z).im ≠ 0 := (im_shiftedArg_pos hγ hz).ne'
  refine MemLp.of_bound
    (continuous_norm.comp (Complex.continuous_resolvent_real hw)).aestronglyMeasurable
    |(shiftedArg γ A B z).im|⁻¹ (ae_of_all _ fun τ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact Complex.norm_resolvent_real_le (shiftedArg γ A B z) τ hw

private theorem memLp_norm_div_stieltjesM {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    MemLp (fun u : ℝ ↦ ‖(u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z)‖) 2 A := by
  have hm : (stieltjesM γ A B z).im ≠ 0 := (im_stieltjesM_pos hγ hz).ne'
  refine MemLp.of_bound
    (continuous_norm.comp (continuous_div_one_add hm)).aestronglyMeasurable
    |(stieltjesM γ A B z).im|⁻¹ (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact norm_div_one_add_le hm u

/-- Cauchy–Schwarz bound `‖m(z)‖ ≤ √(α(z, z*))` on `ℂ⁺`. -/
theorem norm_stieltjesM_le_sqrt_alphaDiag {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    ‖stieltjesM γ A B z‖ ≤ Real.sqrt (alphaDiag γ A B z) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnorm : ‖stieltjesM γ A B z‖ ≤
      ∫ τ : ℝ, ‖resolvent (R := ℝ) (shiftedArg γ A B z) τ‖ * (1 : ℝ) ∂B := by
    rw [stieltjesM_master_eq hγ hz, resolventTransform_apply]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun τ ↦ (mul_one _).symm))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_norm_resolvent_shiftedArg (A := A) (B := B) hγ hz) (memLp_const (1 : ℝ))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (hcs.trans_eq (by simp [integral_norm_resolvent_shiftedArg_sq]))

/-- Cauchy–Schwarz bound `γ ‖∫ u / (1 + u m(z)) dA(u)‖² ≤ β(z, z*)` on `ℂ⁺`. -/
theorem gamma_mul_norm_integral_sq_le_betaDiag {z : ℂ} (hγ : 0 ≤ γ) (hz : 0 < z.im) :
    γ * ‖∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A‖ ^ 2 ≤ betaDiag γ A B z := by
  have hnorm : ‖∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A‖ ≤
      ∫ u : ℝ, ‖(u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z)‖ * (1 : ℝ) ∂A :=
    (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun u ↦ (mul_one _).symm))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_norm_div_stieltjesM (A := A) (B := B) hγ hz) (memLp_const (1 : ℝ))
  have hsq : ‖∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z) ∂A‖ ^ 2 ≤
      ∫ u : ℝ, ‖(u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z)‖ ^ 2 ∂A :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by simpa using hcs)
  exact (mul_le_mul_of_nonneg_left hsq hγ).trans_eq
    (gamma_mul_integral_norm_div_stieltjesM_sq γ A B z)

/-- Cauchy–Schwarz bound `‖α(z₁, z₂)‖ ≤ √(α(z₁, z₁*) α(z₂, z₂*))` on `ℂ⁺`. -/
theorem norm_alphaAux_le_sqrt_mul_sqrt {z₁ z₂ : ℂ} (hγ : 0 ≤ γ) (hz₁ : 0 < z₁.im)
    (hz₂ : 0 < z₂.im) :
    ‖alphaAux γ A B z₁ z₂‖ ≤ Real.sqrt (alphaDiag γ A B z₁ * alphaDiag γ A B z₂) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnorm : ‖alphaAux γ A B z₁ z₂‖ ≤ ∫ τ : ℝ, ‖resolvent (R := ℝ) (shiftedArg γ A B z₁) τ‖ *
      ‖resolvent (R := ℝ) (shiftedArg γ A B z₂) τ‖ ∂B := by
    rw [alphaAux_apply]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun τ ↦ ?_))
    dsimp only; simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]
    rw [norm_inv, norm_mul, mul_inv, norm_inv, norm_inv]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_norm_resolvent_shiftedArg (A := A) (B := B) hγ hz₁)
    (memLp_norm_resolvent_shiftedArg (A := A) (B := B) hγ hz₂)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (by simpa [integral_norm_resolvent_shiftedArg_sq] using hcs)

/-- Cauchy–Schwarz bound `‖β(z₁, z₂)‖ ≤ √(β(z₁, z₁*) β(z₂, z₂*))` on `ℂ⁺`. -/
theorem norm_betaAux_le_sqrt_mul_sqrt {z₁ z₂ : ℂ} (hγ : 0 ≤ γ) (hz₁ : 0 < z₁.im)
    (hz₂ : 0 < z₂.im) :
    ‖betaAux γ A B z₁ z₂‖ ≤ Real.sqrt (betaDiag γ A B z₁ * betaDiag γ A B z₂) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnorm : ‖betaAux γ A B z₁ z₂‖ ≤ γ * ∫ u : ℝ,
      ‖(u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₁)‖ *
        ‖(u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₂)‖ ∂A := by
    rw [betaAux_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
    refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) hγ
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [norm_div, norm_div, norm_div, norm_pow, norm_mul, div_mul_div_comm, sq])
  have hcs := mul_le_mul_of_nonneg_left
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
      (memLp_norm_div_stieltjesM (A := A) (B := B) hγ hz₁)
      (memLp_norm_div_stieltjesM (A := A) (B := B) hγ hz₂)) (sq_nonneg γ)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    ((mul_pow _ _ 2).trans_le (hcs.trans_eq ?_))
  rw [← gamma_mul_integral_norm_div_stieltjesM_sq γ A B z₁,
    ← gamma_mul_integral_norm_div_stieltjesM_sq γ A B z₂]; ring

/-- Exact two-point difference equation for `stieltjesM` on `ℂ⁺`:
`m(z₁) - m(z₂) = (z₁ - z₂) α(z₁, z₂) + (m(z₁) - m(z₂)) α(z₁, z₂) β(z₁, z₂)`. -/
theorem stieltjesM_sub_stieltjesM_eq {z₁ z₂ : ℂ} (hγ : 0 ≤ γ) (hz₁ : 0 < z₁.im)
    (hz₂ : 0 < z₂.im) :
    stieltjesM γ A B z₁ - stieltjesM γ A B z₂ = (z₁ - z₂) * alphaAux γ A B z₁ z₂ +
      (stieltjesM γ A B z₁ - stieltjesM γ A B z₂) * alphaAux γ A B z₁ z₂ * betaAux γ A B z₁ z₂ := by
  have hw₁ : (shiftedArg γ A B z₁).im ≠ 0 := (im_shiftedArg_pos hγ hz₁).ne'
  have hw₂ : (shiftedArg γ A B z₂).im ≠ 0 := (im_shiftedArg_pos hγ hz₂).ne'
  have hm₁ : (stieltjesM γ A B z₁).im ≠ 0 := (im_stieltjesM_pos hγ hz₁).ne'
  have hm₂ : (stieltjesM γ A B z₂).im ≠ 0 := (im_stieltjesM_pos hγ hz₂).ne'
  have hres : stieltjesM γ A B z₁ - stieltjesM γ A B z₂ =
      (shiftedArg γ A B z₁ - shiftedArg γ A B z₂) * alphaAux γ A B z₁ z₂ := by
    rw [stieltjesM_master_eq hγ hz₁, stieltjesM_master_eq hγ hz₂, resolventTransform_apply,
      resolventTransform_apply,
      ← integral_sub (MeasureTheory.integrable_resolvent_of_im_ne_zero hw₁)
        (MeasureTheory.integrable_resolvent_of_im_ne_zero hw₂),
      alphaAux_apply, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun τ ↦ ?_)
    dsimp only
    rw [spectrum.resolvent_sub_resolvent (Complex.mem_resolventSet_real hw₁ τ)
      (Complex.mem_resolventSet_real hw₂ τ)]
    simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]; rw [mul_inv]; ring
  have hw_diff : shiftedArg γ A B z₁ - shiftedArg γ A B z₂ =
      (z₁ - z₂) + (stieltjesM γ A B z₁ - stieltjesM γ A B z₂) * betaAux γ A B z₁ z₂ := by
    have hsub : (∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₁) ∂A) -
        (∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₂) ∂A) =
        -(stieltjesM γ A B z₁ - stieltjesM γ A B z₂) * ∫ u : ℝ, ((u : ℂ) ^ 2) /
          ((1 + (u : ℂ) * stieltjesM γ A B z₁) * (1 + (u : ℂ) * stieltjesM γ A B z₂)) ∂A := by
      rw [← integral_sub (integrable_div_one_add hm₁) (integrable_div_one_add hm₂),
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      field_simp [one_add_ofReal_mul_ne_zero hm₁ u, one_add_ofReal_mul_ne_zero hm₂ u]; ring
    rw [shiftedArg_apply, shiftedArg_apply, betaAux_apply]
    calc (z₁ - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₁) ∂A) -
          (z₂ - (γ : ℂ) * ∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₂) ∂A)
        = (z₁ - z₂) - (γ : ℂ) * ((∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₁) ∂A) -
            (∫ u : ℝ, (u : ℂ) / (1 + (u : ℂ) * stieltjesM γ A B z₂) ∂A)) := by ring
      _ = _ := by rw [hsub]; ring
  exact hres.trans (by rw [hw_diff]; ring)

end UpperHalfPlane

/-! ### Boundary Stieltjes limit, density function, and real support carriers -/

/-- Every real point `x` lies in the closure of `{z : ℂ | 0 < z.im}`, so the boundary filter is
nontrivial. -/
theorem nhdsWithin_im_pos_neBot (x : ℝ) : (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, mem_closure_iff_seq_limit]
  let y (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  refine ⟨fun n : ℕ ↦ (x : ℂ) + (y n : ℂ) * I, fun n ↦ ?_, ?_⟩
  · change 0 < ((x : ℂ) + (y n : ℂ) * I).im
    have him : ((x : ℂ) + (y n : ℂ) * I).im = y n := by simp
    rw [him]; exact one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  · have hy : Tendsto (fun n : ℕ ↦ (y n : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add (hy.mul_const I)

/-- Upper-half-plane boundary limit `m̲(x) = lim_{z ∈ ℂ⁺ → x} m(z)` of `stieltjesM`. -/
noncomputable def underlineM (γ : ℝ) (A B : Measure ℝ) (x : ℝ) : ℂ :=
  limUnder (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (stieltjesM γ A B)
/-- Unapplied function identity for `underlineM`. -/
theorem underlineM_def (γ : ℝ) (A B : Measure ℝ) : underlineM γ A B =
    fun x : ℝ ↦ limUnder (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (stieltjesM γ A B) := by rfl
/-- Evaluation formula for `underlineM`. -/
theorem underlineM_apply (γ : ℝ) (A B : Measure ℝ) (x : ℝ) : underlineM γ A B x =
    limUnder (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (stieltjesM γ A B) := by rfl

/-- Whenever `stieltjesM γ A B` converges to `w` along `𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)`,
`underlineM γ A B x = w`. -/
theorem underlineM_eq_of_tendsto {γ : ℝ} {A B : Measure ℝ} {x : ℝ} {w : ℂ}
    (h : Tendsto (stieltjesM γ A B) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 w)) :
    underlineM γ A B x = w := by
  have := nhdsWithin_im_pos_neBot x; exact h.limUnder_eq

/-- Limiting spectral density `f(x) = π⁻¹ Im m̲(x)` associated with `limitingMeasure`. -/
noncomputable def limitingDensity (γ : ℝ) (A B : Measure ℝ) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * (underlineM γ A B x).im
/-- Unapplied function identity for `limitingDensity`. -/
theorem limitingDensity_def (γ : ℝ) (A B : Measure ℝ) :
    limitingDensity γ A B = fun x : ℝ ↦ Real.pi⁻¹ * (underlineM γ A B x).im := by rfl
/-- Evaluation formula for `limitingDensity`. -/
@[simp, grind =] theorem limitingDensity_apply (γ : ℝ) (A B : Measure ℝ) (x : ℝ) :
    limitingDensity γ A B x = Real.pi⁻¹ * (underlineM γ A B x).im := by rfl

/-- Real extension domain `E(A)` on which `u ↦ u / (1 + u m)` avoids `A.support`, including `0`
precisely when `A.support` is compact. -/
def extDomainA (A : Measure ℝ) : Set ℝ :=
  {m : ℝ | (m = 0 ∧ IsCompact A.support) ∨ (m ≠ 0 ∧ -m⁻¹ ∉ A.support)}
/-- Explicit set description of `extDomainA`. -/
theorem extDomainA_def (A : Measure ℝ) :
    extDomainA A = {m : ℝ | (m = 0 ∧ IsCompact A.support) ∨ (m ≠ 0 ∧ -m⁻¹ ∉ A.support)} := by rfl
/-- Membership characterization for `extDomainA`. -/
@[simp, grind =] theorem mem_extDomainA_iff {A : Measure ℝ} {m : ℝ} :
    m ∈ extDomainA A ↔ (m = 0 ∧ IsCompact A.support) ∨ (m ≠ 0 ∧ -m⁻¹ ∉ A.support) := Iff.rfl

/-- When `A.support` is compact, `extDomainA A = {0} ∪ {m ≠ 0 | -m⁻¹ ∉ A.support}`. -/
theorem extDomainA_eq_of_isCompact {A : Measure ℝ} (hA : IsCompact A.support) :
    extDomainA A = {0} ∪ {m : ℝ | m ≠ 0 ∧ -m⁻¹ ∉ A.support} := by
  ext m; simp [mem_extDomainA_iff, hA]

/-- When `A.support` is not compact, `extDomainA A = {m ≠ 0 | -m⁻¹ ∉ A.support}`. -/
theorem extDomainA_eq_of_not_isCompact {A : Measure ℝ} (hA : ¬ IsCompact A.support) :
    extDomainA A = {m : ℝ | m ≠ 0 ∧ -m⁻¹ ∉ A.support} := by
  ext m; simp [mem_extDomainA_iff, hA]

/-- The extension domain `extDomainA A` is open in `ℝ`. -/
theorem isOpen_extDomainA (A : Measure ℝ) : IsOpen (extDomainA A) := by
  have hopen_ne : IsOpen {m : ℝ | m ≠ 0 ∧ -m⁻¹ ∉ A.support} :=
    continuousOn_inv₀.neg.isOpen_inter_preimage
      isOpen_compl_singleton Measure.isClosed_support.isOpen_compl
  by_cases hA : IsCompact A.support
  · rw [Metric.isOpen_iff]; intro m hm
    rcases mem_extDomainA_iff.mp hm with ⟨rfl, _⟩ | hm_ne
    · obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall 0
      let M : ℝ := max R 0 + 1
      have hM : 0 < M := by positivity
      refine ⟨1 / M, one_div_pos.mpr hM, fun y hy ↦ ?_⟩
      by_cases hy0 : y = 0
      · exact mem_extDomainA_iff.mpr (Or.inl ⟨hy0, hA⟩)
      · refine mem_extDomainA_iff.mpr (Or.inr ⟨hy0, fun hmem ↦ ?_⟩)
        have hbd : |-y⁻¹| ≤ R := by
          have := hR hmem; rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ hM] at hy
        have hinv : M < |-y⁻¹| := by
          rw [abs_neg, abs_inv, ← one_div]
          exact (lt_div_iff₀ (abs_pos.mpr hy0)).mpr (by linarith)
        linarith [lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)]
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_ne m hm_ne
      exact ⟨δ, hδ, fun y hy ↦ mem_extDomainA_iff.mpr (Or.inr (hball hy))⟩
  · exact extDomainA_eq_of_not_isCompact hA ▸ hopen_ne

/-- Real-line Stieltjes transform `m_B(h) = ∫ (τ - h)⁻¹ dB(τ)` evaluated at `h ∈ ℝ`. -/
noncomputable def realStieltjesB (B : Measure ℝ) (h : ℝ) : ℝ := ∫ τ : ℝ, (τ - h)⁻¹ ∂B
/-- Unapplied function identity for `realStieltjesB`. -/
theorem realStieltjesB_def (B : Measure ℝ) :
    realStieltjesB B = fun h : ℝ ↦ ∫ τ : ℝ, (τ - h)⁻¹ ∂B := by rfl
/-- Evaluation formula for `realStieltjesB`. -/
theorem realStieltjesB_apply (B : Measure ℝ) (h : ℝ) :
    realStieltjesB B h = ∫ τ : ℝ, (τ - h)⁻¹ ∂B := by rfl

/-- Identification of `realStieltjesB B` with `resolventTransform B` over `ℝ`. -/
theorem realStieltjesB_eq_resolventTransform (B : Measure ℝ) (h : ℝ) :
    realStieltjesB B h = resolventTransform B h := by
  rw [realStieltjesB_apply, resolventTransform_apply]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by simp [resolvent, Ring.inverse_eq_inv'])

/-- Complex coercion of `realStieltjesB B h` coincides with `resolventTransform B (h : ℂ)`. -/
theorem ofReal_realStieltjesB_eq_resolventTransform (B : Measure ℝ) (h : ℝ) :
    (realStieltjesB B h : ℂ) = resolventTransform B (h : ℂ) := by
  rw [realStieltjesB_apply, resolventTransform_apply]
  refine integral_ofReal.symm.trans (integral_congr_ae (ae_of_all _ fun τ ↦ ?_))
  simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap]

/-- Outside `B.support`, `realStieltjesB B` has derivative `∫ ((τ - h) ^ 2)⁻¹ dB(τ)`. -/
theorem hasDerivAt_realStieltjesB {B : Measure ℝ} [IsFiniteMeasure B] {h : ℝ}
    (hh : h ∉ B.support) :
    HasDerivAt (realStieltjesB B) (∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B) h := by
  have heq : realStieltjesB B = resolventTransform (A := ℝ) B :=
    funext (realStieltjesB_eq_resolventTransform B)
  have hnotMem : h ∉ algebraMap ℝ ℝ '' B.support := by simpa using hh
  exact heq ▸ (MeasureTheory.hasDerivAt_resolventTransform (A := ℝ) (μ := B) h hnotMem).congr_deriv
    (integral_congr_ae (ae_of_all _ fun τ ↦ by simp [resolvent, Ring.inverse_eq_inv', inv_pow]))

/-- Continuity of `realStieltjesB B` on `B.supportᶜ`. -/
theorem continuousOn_realStieltjesB (B : Measure ℝ) [IsFiniteMeasure B] :
    ContinuousOn (realStieltjesB B) B.supportᶜ :=
  fun _ hh ↦ (hasDerivAt_realStieltjesB hh).continuousAt.continuousWithinAt

/-- Open real domain `ℋ = {h ∉ B.support | m_B(h) ∈ E(A)}` parameterizing real master-equation
solutions outside `B.support`. -/
def supportDomainH (A B : Measure ℝ) : Set ℝ :=
  {h : ℝ | h ∉ B.support ∧ realStieltjesB B h ∈ extDomainA A}
/-- Explicit set description of `supportDomainH`. -/
theorem supportDomainH_def (A B : Measure ℝ) :
    supportDomainH A B = {h : ℝ | h ∉ B.support ∧ realStieltjesB B h ∈ extDomainA A} := by rfl
/-- Membership characterization for `supportDomainH`. -/
@[simp, grind =] theorem mem_supportDomainH_iff {A B : Measure ℝ} {h : ℝ} :
    h ∈ supportDomainH A B ↔ h ∉ B.support ∧ realStieltjesB B h ∈ extDomainA A := Iff.rfl
/-- For any finite measure `B`, `supportDomainH A B` is open in `ℝ`. -/
theorem isOpen_supportDomainH (A B : Measure ℝ) [IsFiniteMeasure B] :
    IsOpen (supportDomainH A B) :=
  (continuousOn_realStieltjesB B).isOpen_inter_preimage
    Measure.isClosed_support.isOpen_compl (isOpen_extDomainA A)

/-- Real inverse spectral map `x(h) = h + γ ∫ u / (1 + u m_B(h)) dA(u)`. -/
noncomputable def xMap (γ : ℝ) (A B : Measure ℝ) (h : ℝ) : ℝ :=
  h + γ * ∫ u : ℝ, u / (1 + u * realStieltjesB B h) ∂A
/-- Unapplied function identity for `xMap`. -/
theorem xMap_def (γ : ℝ) (A B : Measure ℝ) :
    xMap γ A B = fun h : ℝ ↦ h + γ * ∫ u : ℝ, u / (1 + u * realStieltjesB B h) ∂A := by rfl
/-- Evaluation formula for `xMap`. -/
theorem xMap_apply (γ : ℝ) (A B : Measure ℝ) (h : ℝ) :
    xMap γ A B h = h + γ * ∫ u : ℝ, u / (1 + u * realStieltjesB B h) ∂A := by rfl

/-- Formal derivative expression `1 - γ (∫ u² / (1 + u m_B(h))² dA(u)) (∫ ((τ - h)²)⁻¹ dB(τ))`
for `xMap` on `supportDomainH A B`. -/
noncomputable def xMapDerivExpr (γ : ℝ) (A B : Measure ℝ) (h : ℝ) : ℝ :=
  1 - γ * (∫ u : ℝ, u ^ 2 / (1 + u * realStieltjesB B h) ^ 2 ∂A) * ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B
/-- Unapplied function identity for `xMapDerivExpr`. -/
theorem xMapDerivExpr_def (γ : ℝ) (A B : Measure ℝ) : xMapDerivExpr γ A B = fun h : ℝ ↦
    1 - γ * (∫ u : ℝ, u ^ 2 / (1 + u * realStieltjesB B h) ^ 2 ∂A) *
      ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B := by rfl
/-- Evaluation formula for `xMapDerivExpr`. -/
theorem xMapDerivExpr_apply (γ : ℝ) (A B : Measure ℝ) (h : ℝ) : xMapDerivExpr γ A B h =
    1 - γ * (∫ u : ℝ, u ^ 2 / (1 + u * realStieltjesB B h) ^ 2 ∂A) *
      ∫ τ : ℝ, ((τ - h) ^ 2)⁻¹ ∂B := by rfl

end Papers.arxiv_2408_10068
