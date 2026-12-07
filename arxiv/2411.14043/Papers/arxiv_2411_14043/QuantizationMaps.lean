module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v2), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14043.ClassicalGaussian
public import Papers.arxiv_2411_14043.FockOperators
public import Papers.arxiv_2411_14043.WeylMatrixElements

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weyl and Cahill-Glauber Quantization Maps, Quantizers, and Dequantizers

This module formalizes the strongly integrated Weyl operator framework `weylIntOp`, the general
`γ`-ordered Weyl quantization `weylQuantize`, the Cahill-Glauber `s`-ordered quantization
`cgQuantize`, phase-space shift conjugation, the Cahill-Glauber quantizer `quantizerOp` and
dequantizer `dequantizerOp`, the explicit Fock-diagonal expansion of `quantizerOp s 0`, and the
coherent-state projector identity at `s = -1`, verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter MeasureTheory PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace lp Topology

/-! ### 1. Strongly Integrated Weyl Operators -/

/-- Bochner integrability of `ξ ↦ φ ξ • SymmetricFock.weylOp ξ Ψ` for `φ ∈ L¹(ℂ)`. -/
theorem integrable_smul_weylOp {φ : ℂ → ℂ} (hφ : Integrable φ volume)
    (Ψ : SymmetricFock.SymFock ℂ) :
    Integrable (fun ξ : ℂ ↦ φ ξ • SymmetricFock.weylOp ξ Ψ) volume := by
  refine (hφ.norm.mul_const ‖Ψ‖).mono'
    (hφ.aestronglyMeasurable.smul (continuous_weylOp_apply Ψ).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_smul, (SymmetricFock.weylOp ξ).norm_map]

/-- Pointwise Bochner integral norm bound for `ξ ↦ φ ξ • SymmetricFock.weylOp ξ Ψ`. -/
theorem norm_integral_smul_weylOp_le {φ : ℂ → ℂ} (Ψ : SymmetricFock.SymFock ℂ) :
    ‖∫ ξ : ℂ, φ ξ • SymmetricFock.weylOp ξ Ψ‖ ≤ (∫ ξ : ℂ, ‖φ ξ‖) * ‖Ψ‖ := by
  calc
    ‖∫ ξ : ℂ, φ ξ • SymmetricFock.weylOp ξ Ψ‖
        ≤ ∫ ξ : ℂ, ‖φ ξ • SymmetricFock.weylOp ξ Ψ‖ := norm_integral_le_integral_norm _
    _ = ∫ ξ : ℂ, ‖φ ξ‖ * ‖Ψ‖ := by
        refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_smul, (SymmetricFock.weylOp ξ).norm_map]
    _ = (∫ ξ : ℂ, ‖φ ξ‖) * ‖Ψ‖ := integral_mul_const _ _

private lemma norm_exp_symplectic_conj (ξ α : ℂ) :
    ‖Complex.exp (-ξ * star α + star ξ * α)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-ξ * star α + star ξ * α).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma weylOp_conj_apply (ξ α : ℂ) (Ψ : SymmetricFock.SymFock ℂ) :
    SymmetricFock.weylOp α (SymmetricFock.weylOp ξ (SymmetricFock.weylOp (-α) Ψ)) =
      Complex.exp (-ξ * star α + star ξ * α) • SymmetricFock.weylOp ξ Ψ := by
  rw [SymmetricFock.weylOp_comp_apply ξ (-α) Ψ, map_smul,
    SymmetricFock.weylOp_comp_apply α (ξ + -α) Ψ, smul_smul, ← Complex.exp_add]
  have hadd : α + (ξ + -α) = ξ := by ring
  rw [hadd]
  congr 2
  apply Complex.ext
  · simp only [Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  · simp only [RCLike.inner_apply, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.add_re,
      Complex.neg_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring

/-- Strongly integrated Weyl operator `∫ ξ, φ(ξ) W(ξ) d^2ξ` on `SymFock ℂ` for `φ ∈ L^1(ℂ)`,
defaulting to `0` when `φ` is not integrable. -/
def weylIntOp (φ : ℂ → ℂ) : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
  by classical
  exact if hφ : Integrable φ volume then
    LinearMap.mkContinuous
      { toFun := fun Ψ ↦ ∫ ξ : ℂ, φ ξ • SymmetricFock.weylOp ξ Ψ
        map_add' := fun Ψ₁ Ψ₂ ↦ by
          simp only [map_add, smul_add]
          exact integral_add (integrable_smul_weylOp hφ Ψ₁) (integrable_smul_weylOp hφ Ψ₂)
        map_smul' := fun c Ψ ↦ by
          simp only [RingHom.id_apply, map_smul, smul_comm _ c]
          exact integral_smul c _ }
      (∫ ξ : ℂ, ‖φ ξ‖)
      (norm_integral_smul_weylOp_le)
  else 0

/-- Definitional equation for `weylIntOp`. -/
theorem weylIntOp_def (φ : ℂ → ℂ) :
    weylIntOp φ =
      (by classical
       exact if hφ : Integrable φ volume then
        LinearMap.mkContinuous
          { toFun := fun Ψ ↦ ∫ ξ : ℂ, φ ξ • SymmetricFock.weylOp ξ Ψ
            map_add' := fun Ψ₁ Ψ₂ ↦ by
              simp only [map_add, smul_add]
              exact integral_add (integrable_smul_weylOp hφ Ψ₁) (integrable_smul_weylOp hφ Ψ₂)
            map_smul' := fun c Ψ ↦ by
              simp only [RingHom.id_apply, map_smul, smul_comm _ c]
              exact integral_smul c _ }
          (∫ ξ : ℂ, ‖φ ξ‖)
          (norm_integral_smul_weylOp_le)
      else 0) := by rfl

/-- Pointwise evaluation of `weylIntOp φ` for integrable `φ`. -/
@[simp] theorem weylIntOp_apply {φ : ℂ → ℂ} (hφ : Integrable φ volume)
    (Ψ : SymmetricFock.SymFock ℂ) :
    weylIntOp φ Ψ = ∫ ξ : ℂ, φ ξ • SymmetricFock.weylOp ξ Ψ := by
  classical
  rw [weylIntOp_def]
  split_ifs
  rfl

/-- `weylIntOp φ` vanishes when `φ` is not integrable. -/
theorem weylIntOp_of_not_integrable {φ : ℂ → ℂ} (hφ : ¬ Integrable φ volume) :
    weylIntOp φ = 0 := by
  classical
  rw [weylIntOp_def]
  split_ifs
  rfl

/-- Operator norm bound `‖weylIntOp φ‖ ≤ ∫ ξ, ‖φ ξ‖` for integrable `φ`. -/
theorem norm_weylIntOp_le {φ : ℂ → ℂ} (hφ : Integrable φ volume) :
    ‖weylIntOp φ‖ ≤ ∫ ξ : ℂ, ‖φ ξ‖ := by
  classical
  rw [weylIntOp_def]
  split_ifs
  exact LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- Inner product matrix element `⟪Φ, weylIntOp φ Ψ⟫_ℂ` as a Bochner integral. -/
theorem inner_weylIntOp {φ : ℂ → ℂ} (hφ : Integrable φ volume)
    (Φ Ψ : SymmetricFock.SymFock ℂ) :
    ⟪Φ, weylIntOp φ Ψ⟫_ℂ = ∫ ξ : ℂ, φ ξ * ⟪Φ, SymmetricFock.weylOp ξ Ψ⟫_ℂ := by
  rw [weylIntOp_apply hφ]
  have hcomm := (innerSL ℂ Φ).integral_comp_comm (integrable_smul_weylOp hφ Ψ)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [inner_smul_right]

/-- Fock-basis matrix element of `weylIntOp φ`. -/
theorem inner_fockKet_weylIntOp {φ : ℂ → ℂ} (hφ : Integrable φ volume) (n m : ℕ) :
    ⟪fockKet n, weylIntOp φ (fockKet m)⟫_ℂ = ∫ ξ : ℂ, φ ξ * weylMatrixElem ξ n m := by
  rw [inner_weylIntOp hφ]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [inner_fockKet_weylOp_fockKet]

/-- Adjoint of `weylIntOp φ` equals `weylIntOp (fun ξ ↦ star (φ (-ξ)))`. -/
theorem weylIntOp_adjoint {φ : ℂ → ℂ} (hφ : Integrable φ volume) :
    (weylIntOp φ).adjoint = weylIntOp (fun ξ ↦ star (φ (-ξ))) := by
  have hmp : MeasurePreserving (Neg.neg : ℂ → ℂ) volume volume :=
    Measure.measurePreserving_neg volume
  have hφ_neg : Integrable (fun ξ : ℂ ↦ φ (-ξ)) volume :=
    hmp.integrable_comp_emb (Homeomorph.neg ℂ).measurableEmbedding |>.mpr hφ
  have hφ_adj : Integrable (fun ξ : ℂ ↦ star (φ (-ξ))) volume :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ_neg).congr
      (Eventually.of_forall fun _ ↦ rfl)
  refine ContinuousLinearMap.ext fun Ψ ↦ ext_inner_left ℂ fun Φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_weylIntOp hφ Ψ Φ,
    ← integral_conj]
  have hswap : (∫ ξ : ℂ, starRingEnd ℂ (φ ξ * ⟪Ψ, SymmetricFock.weylOp ξ Φ⟫_ℂ)) =
      ∫ ξ : ℂ, star (φ (-ξ)) * ⟪Φ, SymmetricFock.weylOp ξ Ψ⟫_ℂ := by
    rw [← hmp.integral_comp' (f := (MeasurableEquiv.neg ℂ : ℂ ≃ᵐ ℂ))
      (fun ξ : ℂ ↦ star (φ (-ξ)) * ⟪Φ, SymmetricFock.weylOp ξ Ψ⟫_ℂ)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    change starRingEnd ℂ (φ ξ * ⟪Ψ, SymmetricFock.weylOp ξ Φ⟫_ℂ) =
      star (φ (-(-ξ))) * ⟪Φ, SymmetricFock.weylOp (-ξ) Ψ⟫_ℂ
    rw [neg_neg, map_mul, starRingEnd_apply, inner_weylOp_symm (-ξ) Φ Ψ, neg_neg,
      ← inner_conj_symm, Complex.conj_conj]
  rw [hswap, ← inner_weylIntOp hφ_adj Φ Ψ]

/-- Reality condition `star (φ (-ξ)) = φ ξ` implies self-adjointness of `weylIntOp φ`. -/
theorem isSelfAdjoint_weylIntOp_of_reality {φ : ℂ → ℂ} (hφ : Integrable φ volume)
    (hreal : ∀ ξ : ℂ, star (φ (-ξ)) = φ ξ) :
    IsSelfAdjoint (weylIntOp φ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, weylIntOp_adjoint hφ]
  congr 1
  exact funext hreal

/-- Conjugating `weylIntOp φ` by `weylOp α` multiplies `φ ξ` by `exp (-ξ * star α + star ξ * α)`. -/
theorem weylIntOp_conj_weylOp {φ : ℂ → ℂ} (hφ : Integrable φ volume) (α : ℂ) :
    (SymmetricFock.weylOp α).toContinuousLinearEquiv.toContinuousLinearMap ∘L weylIntOp φ ∘L
        (SymmetricFock.weylOp (-α)).toContinuousLinearEquiv.toContinuousLinearMap =
      weylIntOp (fun ξ ↦ φ ξ * Complex.exp (-ξ * star α + star ξ * α)) := by
  have hφ' : Integrable (fun ξ : ℂ ↦ φ ξ * Complex.exp (-ξ * star α + star ξ * α)) volume := by
    refine hφ.norm.mono' (hφ.aestronglyMeasurable.mul ?_) (Eventually.of_forall fun ξ ↦ ?_)
    · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, norm_exp_symplectic_conj, mul_one]
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [weylIntOp_apply hφ, weylIntOp_apply hφ']
  have hcomm := (SymmetricFock.weylOp α).toContinuousLinearEquiv.toContinuousLinearMap
    |>.integral_comp_comm (integrable_smul_weylOp hφ (SymmetricFock.weylOp (-α) Ψ))
  simp only [ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [map_smul, weylOp_conj_apply, smul_smul]

/-! ### 2. Radial Fock-Diagonality and Operator Identification -/

/-- Off-diagonal Fock matrix elements of `weylIntOp φ` vanish for radial integrable symbols `φ`. -/
theorem inner_fockKet_weylIntOp_radial_ne {φ : ℂ → ℂ} (hφ : Integrable φ volume)
    (hrad : ∃ F : ℝ → ℂ, ∀ ξ : ℂ, φ ξ = F ‖ξ‖) {n m : ℕ} (hnm : n ≠ m) :
    ⟪fockKet n, weylIntOp φ (fockKet m)⟫_ℂ = 0 := by
  obtain ⟨F, hF⟩ := hrad
  have hF_int : Integrable (fun ξ : ℂ ↦ F ‖ξ‖) volume := by
    simpa [← hF] using hφ
  rw [inner_weylIntOp hφ]
  simp_rw [hF]
  exact integral_radial_mul_inner_fockKet_weylOp_eq_zero hnm F hF_int

/-- Any bounded operator on `SymFock ℂ` with diagonal Fock matrix elements `d` equals
`fockDiagOp d`. -/
theorem fockDiagOp_eq_of_diag {T : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ}
    {d : ℓ^∞(ℕ, ℂ)}
    (hdiag : ∀ n m : ℕ, ⟪fockKet n, T (fockKet m)⟫_ℂ = if n = m then d n else 0) :
    fockDiagOp d = T := by
  have hket : ∀ m : ℕ, fockDiagOp d (fockKet m) = T (fockKet m) := fun m ↦ by
    refine sub_eq_zero.mp (eq_zero_of_forall_inner_fockKet_eq_zero fun n ↦ ?_)
    rw [inner_sub_right, inner_fockKet_fockDiagOp, hdiag n m, sub_self]
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  have hs1 := (fockDiagOp d).hasSum (fockBasis.hasSum_repr Ψ)
  have hs2 := T.hasSum (fockBasis.hasSum_repr Ψ)
  have hfun : (fun m : ℕ ↦ fockDiagOp d (fockBasis.repr Ψ m • fockBasis m)) =
      fun m : ℕ ↦ T (fockBasis.repr Ψ m • fockBasis m) := by
    ext m; rw [map_smul, map_smul, fockBasis_apply, hket m]
  rw [hfun] at hs1
  exact hs1.unique hs2

/-- A radial integrable `weylIntOp φ` with bounded diagonal matrix elements `d` equals
`fockDiagOp (mkLInfty d hd)`. -/
theorem fockDiagOp_eq_weylIntOp_of_radial {φ : ℂ → ℂ} (hφ : Integrable φ volume)
    (hrad : ∃ F : ℝ → ℂ, ∀ ξ : ℂ, φ ξ = F ‖ξ‖) {d : ℕ → ℂ} (hd : ∃ C : ℝ, ∀ n, ‖d n‖ ≤ C)
    (hdiag : ∀ n : ℕ, ⟪fockKet n, weylIntOp φ (fockKet n)⟫_ℂ = d n) :
    fockDiagOp (mkLInfty d hd) = weylIntOp φ := by
  refine fockDiagOp_eq_of_diag fun n m ↦ ?_
  split_ifs with h
  · subst h; rw [hdiag n, mkLInfty_apply]
  · exact inner_fockKet_weylIntOp_radial_ne hφ hrad h

/-! ### 3. General `γ`-Ordered Weyl Quantization -/

/-- Phase-space wavevector `(y - i x) / √2` corresponding to `exp (-i (x p̂ + y q̂))`. -/
def weylVec (x y : ℝ) : ℂ :=
  ((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2

/-- Definitional equation for `weylVec`. -/
theorem weylVec_def :
    weylVec = fun x y : ℝ ↦ ((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2 := by rfl

/-- Pointwise evaluation of `weylVec`. -/
@[simp] theorem weylVec_apply (x y : ℝ) :
    weylVec x y = ((y : ℂ) - Complex.I * (x : ℂ)) / Real.sqrt 2 := by rfl

/-- Weighted Fourier symbol `realFourier ρ x y * exp (i γ x y / 2)` for Weyl quantization. -/
def weylSymbol (γ : ℝ) (ρ : ℝ × ℝ → ℝ) (x y : ℝ) : ℂ :=
  realFourier (fun qp ↦ (ρ qp : ℂ)) x y * Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ))

/-- Definitional equation for `weylSymbol`. -/
theorem weylSymbol_def :
    weylSymbol = fun (γ : ℝ) (ρ : ℝ × ℝ → ℝ) (x y : ℝ) ↦
      realFourier (fun qp ↦ (ρ qp : ℂ)) x y *
        Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `weylSymbol`. -/
@[simp] theorem weylSymbol_apply (γ : ℝ) (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    weylSymbol γ ρ x y = realFourier (fun qp ↦ (ρ qp : ℂ)) x y *
      Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ)) := by rfl

private lemma continuous_weylVec_apply (Ψ : SymmetricFock.SymFock ℂ) :
    Continuous (fun p : ℝ × ℝ ↦ SymmetricFock.weylOp (weylVec p.1 p.2) Ψ) := by
  refine (continuous_weylOp_apply Ψ).comp ?_
  change Continuous (fun p : ℝ × ℝ ↦ ((p.2 : ℂ) - Complex.I * (p.1 : ℂ)) / Real.sqrt 2)
  fun_prop

private lemma norm_weylSymbol_phase (γ x y : ℝ) :
    ‖Complex.exp (Complex.I * ((γ * x * y / 2 : ℝ) : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma weylSymbol_reality (γ : ℝ) (ρ : ℝ × ℝ → ℝ) (x y : ℝ) :
    star (weylSymbol γ ρ (-x) (-y)) = weylSymbol (-γ) ρ x y := by
  rw [weylSymbol_apply, weylSymbol_apply, star_mul', realFourier_reality,
    Complex.star_def, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

private lemma weylVec_neg (x y : ℝ) : weylVec (-x) (-y) = -weylVec x y := by
  simp only [weylVec_apply, Complex.ofReal_neg]
  ring

/-- Bochner integrability of `p ↦ weylSymbol γ ρ p.1 p.2 • weylOp (weylVec p.1 p.2) Ψ`. -/
theorem integrable_smul_weylVec {γ : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (Function.uncurry (weylSymbol γ ρ)) volume)
    (Ψ : SymmetricFock.SymFock ℂ) :
    Integrable (fun p : ℝ × ℝ ↦
      weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ) volume := by
  refine (hint.norm.mul_const ‖Ψ‖).mono'
    (hint.aestronglyMeasurable.smul (continuous_weylVec_apply Ψ).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_smul, (SymmetricFock.weylOp _).norm_map]
  rfl

/-- Pointwise Bochner integral norm bound for `weylQuantize γ ρ`. -/
theorem norm_integral_smul_weylVec_le {γ : ℝ} {ρ : ℝ × ℝ → ℝ}
    (Ψ : SymmetricFock.SymFock ℂ) :
    ‖∫ p : ℝ × ℝ, weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ‖ ≤
      (∫ p : ℝ × ℝ, ‖weylSymbol γ ρ p.1 p.2‖) * ‖Ψ‖ := by
  calc
    ‖∫ p : ℝ × ℝ, weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ‖
        ≤ ∫ p : ℝ × ℝ,
            ‖weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ p : ℝ × ℝ, ‖weylSymbol γ ρ p.1 p.2‖ * ‖Ψ‖ := by
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [norm_smul, (SymmetricFock.weylOp _).norm_map]
    _ = (∫ p : ℝ × ℝ, ‖weylSymbol γ ρ p.1 p.2‖) * ‖Ψ‖ := integral_mul_const _ _

/-- General `γ`-ordered Weyl quantization operator `Ω̂_γ(ρ)` on `SymFock ℂ`, defaulting to `0` when
`weylSymbol γ ρ` is not integrable on `ℝ × ℝ`. -/
def weylQuantize (γ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
  by classical
  exact if hint : Integrable (Function.uncurry (weylSymbol γ ρ)) volume then
    LinearMap.mkContinuous
      { toFun := fun Ψ ↦
          ∫ p : ℝ × ℝ, weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ
        map_add' := fun Ψ₁ Ψ₂ ↦ by
          simp only [map_add, smul_add]
          exact integral_add (integrable_smul_weylVec hint Ψ₁) (integrable_smul_weylVec hint Ψ₂)
        map_smul' := fun c Ψ ↦ by
          simp only [RingHom.id_apply, map_smul, smul_comm _ c]
          exact integral_smul c _ }
      (∫ p : ℝ × ℝ, ‖weylSymbol γ ρ p.1 p.2‖)
      (norm_integral_smul_weylVec_le)
  else 0

/-- Definitional equation for `weylQuantize`. -/
theorem weylQuantize_def (γ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    weylQuantize γ ρ =
      (by classical
       exact if hint : Integrable (Function.uncurry (weylSymbol γ ρ)) volume then
        LinearMap.mkContinuous
          { toFun := fun Ψ ↦
              ∫ p : ℝ × ℝ, weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ
            map_add' := fun Ψ₁ Ψ₂ ↦ by
              simp only [map_add, smul_add]
              exact integral_add (integrable_smul_weylVec hint Ψ₁)
                (integrable_smul_weylVec hint Ψ₂)
            map_smul' := fun c Ψ ↦ by
              simp only [RingHom.id_apply, map_smul, smul_comm _ c]
              exact integral_smul c _ }
          (∫ p : ℝ × ℝ, ‖weylSymbol γ ρ p.1 p.2‖)
          (norm_integral_smul_weylVec_le)
      else 0) := by rfl

/-- Pointwise evaluation of `weylQuantize γ ρ` when the symbol is integrable. -/
@[simp] theorem weylQuantize_apply {γ : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (Function.uncurry (weylSymbol γ ρ)) volume)
    (Ψ : SymmetricFock.SymFock ℂ) :
    weylQuantize γ ρ Ψ =
      ∫ p : ℝ × ℝ, weylSymbol γ ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ := by
  classical
  rw [weylQuantize_def]
  split_ifs
  rfl

/-- `weylQuantize γ ρ` vanishes when the symbol is not integrable. -/
theorem weylQuantize_of_not_integrable {γ : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : ¬ Integrable (Function.uncurry (weylSymbol γ ρ)) volume) :
    weylQuantize γ ρ = 0 := by
  classical
  rw [weylQuantize_def]
  split_ifs
  rfl

private lemma inner_weylQuantize {γ : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (Function.uncurry (weylSymbol γ ρ)) volume)
    (Φ Ψ : SymmetricFock.SymFock ℂ) :
    ⟪Φ, weylQuantize γ ρ Ψ⟫_ℂ =
      ∫ p : ℝ × ℝ,
        weylSymbol γ ρ p.1 p.2 * ⟪Φ, SymmetricFock.weylOp (weylVec p.1 p.2) Ψ⟫_ℂ := by
  rw [weylQuantize_apply hint]
  have hcomm := (innerSL ℂ Φ).integral_comp_comm (integrable_smul_weylVec hint Ψ)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [inner_smul_right]

private lemma measurePreserving_neg_prod :
    MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)

private lemma integrable_weylSymbol_neg_iff (γ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    Integrable (Function.uncurry (weylSymbol (-γ) ρ)) volume ↔
      Integrable (Function.uncurry (weylSymbol γ ρ)) volume := by
  have hmp := measurePreserving_neg_prod
  have hfun : Function.uncurry (weylSymbol (-γ) ρ) =
      fun p : ℝ × ℝ ↦ star (Function.uncurry (weylSymbol γ ρ) (-p)) := by
    ext p; exact (weylSymbol_reality γ ρ p.1 p.2).symm
  rw [hfun]
  constructor
  · intro h
    have h1 : Integrable (fun p : ℝ × ℝ ↦ Function.uncurry (weylSymbol γ ρ) (-p)) volume :=
      (Complex.conjCLE.toContinuousLinearMap.integrable_comp h).congr
        (Eventually.of_forall fun p ↦ by
          simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply,
            star_star])
    exact (hmp.integrable_comp_emb (Homeomorph.neg (ℝ × ℝ)).measurableEmbedding).mp h1
  · intro h
    have h1 : Integrable (fun p : ℝ × ℝ ↦ Function.uncurry (weylSymbol γ ρ) (-p)) volume :=
      (hmp.integrable_comp_emb (Homeomorph.neg (ℝ × ℝ)).measurableEmbedding).mpr h
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp h1).congr
      (Eventually.of_forall fun _ ↦ rfl)

/-- Adjoint of `weylQuantize γ ρ` equals `weylQuantize (-γ) ρ`. -/
theorem weylQuantize_adjoint (γ : ℝ) (ρ : ℝ × ℝ → ℝ) :
    (weylQuantize γ ρ).adjoint = weylQuantize (-γ) ρ := by
  by_cases hint : Integrable (Function.uncurry (weylSymbol γ ρ)) volume
  · have hint' : Integrable (Function.uncurry (weylSymbol (-γ) ρ)) volume :=
      (integrable_weylSymbol_neg_iff γ ρ).mpr hint
    have hmp := measurePreserving_neg_prod
    refine ContinuousLinearMap.ext fun Ψ ↦ ext_inner_left ℂ fun Φ ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      inner_weylQuantize hint Ψ Φ, ← integral_conj]
    have hswap : (∫ p : ℝ × ℝ, starRingEnd ℂ
        (weylSymbol γ ρ p.1 p.2 * ⟪Ψ, SymmetricFock.weylOp (weylVec p.1 p.2) Φ⟫_ℂ)) =
        ∫ p : ℝ × ℝ,
          weylSymbol (-γ) ρ p.1 p.2 * ⟪Φ, SymmetricFock.weylOp (weylVec p.1 p.2) Ψ⟫_ℂ := by
      rw [← hmp.integral_comp' (f := (MeasurableEquiv.neg (ℝ × ℝ) : ℝ × ℝ ≃ᵐ ℝ × ℝ))
        (fun p : ℝ × ℝ ↦
          weylSymbol (-γ) ρ p.1 p.2 * ⟪Φ, SymmetricFock.weylOp (weylVec p.1 p.2) Ψ⟫_ℂ)]
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      change starRingEnd ℂ
          (weylSymbol γ ρ p.1 p.2 * ⟪Ψ, SymmetricFock.weylOp (weylVec p.1 p.2) Φ⟫_ℂ) =
        weylSymbol (-γ) ρ (-p.1) (-p.2) *
          ⟪Φ, SymmetricFock.weylOp (weylVec (-p.1) (-p.2)) Ψ⟫_ℂ
      have hsym := weylSymbol_reality γ ρ (-p.1) (-p.2)
      rw [neg_neg, neg_neg] at hsym
      rw [map_mul, starRingEnd_apply, hsym, weylVec_neg,
        inner_weylOp_symm (-weylVec p.1 p.2) Φ Ψ, neg_neg, ← inner_conj_symm,
        Complex.conj_conj]
    rw [hswap, ← inner_weylQuantize hint' Φ Ψ]
  · have hint' : ¬ Integrable (Function.uncurry (weylSymbol (-γ) ρ)) volume := by
      rwa [integrable_weylSymbol_neg_iff]
    rw [weylQuantize_of_not_integrable hint, weylQuantize_of_not_integrable hint', map_zero]

/-- Symmetric Weyl ordering (`γ = 0`) is always self-adjoint. -/
theorem isSelfAdjoint_weylQuantize_zero (ρ : ℝ × ℝ → ℝ) :
    IsSelfAdjoint (weylQuantize 0 ρ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, weylQuantize_adjoint, neg_zero]

private lemma integrable_weylSymbol_gaussianDensity_one (γ : ℝ) :
    Integrable (Function.uncurry (weylSymbol γ (gaussianDensity 1))) volume := by
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hint1.mul_prod hint1
  have hcont : Continuous (Function.uncurry (weylSymbol γ (gaussianDensity 1))) := by
    refine Continuous.mul ?_ (Complex.continuous_exp.comp (by fun_prop))
    exact continuous_realFourier (isClassicalDensity_gaussianDensity one_pos).integrable
  refine (hprod.const_mul (2 * Real.pi)⁻¹).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  change ‖weylSymbol γ (gaussianDensity 1) p.1 p.2‖ ≤
    (2 * Real.pi)⁻¹ * (Real.exp (-(1 / 4 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 4 : ℝ) * p.2 ^ 2))
  rw [weylSymbol_apply, norm_mul, norm_weylSymbol_phase, mul_one,
    realFourier_gaussianDensity one_pos p.1 p.2, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp, Complex.neg_re,
    Complex.ofReal_re, ← Real.exp_add]
  refine le_of_eq ?_
  congr 2
  ring

private lemma norm_inner_expVec_weylQuantize_gaussianDensity_one (γ : ℝ) :
    ‖⟪SymmetricFock.expVec (Real.sqrt 2 : ℂ),
        weylQuantize γ (gaussianDensity 1)
          (SymmetricFock.expVec ((Real.sqrt 2 : ℂ) * Complex.I))⟫_ℂ‖ =
      ‖(2 * Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        ((Real.pi : ℂ) / (((4 + γ ^ 2) / 8 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ *
        Real.exp (4 * γ / (4 + γ ^ 2)) := by
  let z : ℂ := (Real.sqrt 2 : ℂ)
  let w : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
  have hint := integrable_weylSymbol_gaussianDensity_one γ
  rw [inner_weylQuantize hint]
  let g : ℝ → ℝ → ℂ := fun x y ↦
    (2 * Real.pi : ℂ)⁻¹ * Complex.exp
      ((-1 / 2 : ℂ) * (y : ℂ) ^ 2 +
        ((1 - Complex.I) + (Complex.I * (γ : ℂ) / 2) * (x : ℂ)) * (y : ℂ) +
        ((-1 / 2 : ℂ) * (x : ℂ) ^ 2 + (1 - Complex.I) * (x : ℂ) + 2 * Complex.I))
  have hfun : (fun p : ℝ × ℝ ↦ weylSymbol γ (gaussianDensity 1) p.1 p.2 *
      ⟪SymmetricFock.expVec z, SymmetricFock.weylOp (weylVec p.1 p.2)
        (SymmetricFock.expVec w)⟫_ℂ) = fun p ↦ g p.1 p.2 := by
    ext p
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt zero_le_two
    have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
    have hnorm_sq : ((‖weylVec p.1 p.2‖ ^ 2 : ℝ) : ℂ) = (((p.1 ^ 2 + p.2 ^ 2) / 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (weylVec p.1 p.2).re = p.2 / Real.sqrt 2 := by
        simp [weylVec_apply, Complex.div_ofReal_re]
      have him : (weylVec p.1 p.2).im = -p.1 / Real.sqrt 2 := by
        simp [weylVec_apply, Complex.div_ofReal_im]
      rw [hre, him]
      push_cast
      field_simp [hs2_ne]
      rw [hs2]
      ring
    have hinner1 : ⟪weylVec p.1 p.2, w⟫_ℂ = -(p.1 : ℂ) + Complex.I * (p.2 : ℂ) := by
      rw [RCLike.inner_apply, weylVec_apply]
      simp only [w, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hs2_ne]
      rw [mul_sub, mul_neg, sub_neg_eq_add, ← mul_assoc, Complex.I_mul_I]
      ring
    have hinner2 : ⟪z, w + weylVec p.1 p.2⟫_ℂ =
        2 * Complex.I + (p.2 : ℂ) - Complex.I * (p.1 : ℂ) := by
      rw [RCLike.inner_apply, weylVec_apply]
      simp only [z, w, Complex.conj_ofReal]
      field_simp [hs2_ne]
      rw [hs2]
      ring
    rw [SymmetricFock.weylOp_expVec, inner_smul_right, SymmetricFock.inner_expVec,
      weylSymbol_apply, realFourier_gaussianDensity one_pos p.1 p.2, hnorm_sq, hinner1, hinner2]
    simp only [mul_assoc]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    dsimp only [g]
    congr 2
    push_cast
    ring
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hfun]
    refine (hint.norm.mul_const (‖SymmetricFock.expVec z‖ * ‖SymmetricFock.expVec w‖)).mono' ?_
      (Eventually.of_forall fun p ↦ ?_)
    · exact hint.aestronglyMeasurable.mul
        ((continuous_const.inner
          (continuous_weylVec_apply (SymmetricFock.expVec w))).aestronglyMeasurable)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        ‖⟪SymmetricFock.expVec z, SymmetricFock.weylOp (weylVec p.1 p.2)
            (SymmetricFock.expVec w)⟫_ℂ‖
            ≤ ‖SymmetricFock.expVec z‖ *
                ‖SymmetricFock.weylOp (weylVec p.1 p.2) (SymmetricFock.expVec w)‖ :=
              norm_inner_le_norm _ _
        _ = ‖SymmetricFock.expVec z‖ * ‖SymmetricFock.expVec w‖ := by
            rw [(SymmetricFock.weylOp _).norm_map]
  rw [hfun, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hg_int]
  have hy : ∀ x : ℝ, (∫ y : ℝ, g x y) =
      (2 * Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(((4 + γ ^ 2) / 8 : ℝ) : ℂ) * (x : ℂ) ^ 2 +
          (((1 + γ / 2 : ℝ) : ℂ) + ((γ / 2 - 1 : ℝ) : ℂ) * Complex.I) * (x : ℂ) +
          Complex.I) := by
    intro x
    simp_rw [g, integral_const_mul]
    have hre1 : ((-1 / 2 : ℂ)).re < 0 := by norm_num
    have hq1 := integral_cexp_quadratic hre1
      ((1 - Complex.I) + (Complex.I * (γ : ℂ) / 2) * (x : ℂ))
      ((-1 / 2 : ℂ) * (x : ℂ) ^ 2 + (1 - Complex.I) * (x : ℂ) + 2 * Complex.I)
    rw [hq1, ← mul_assoc]
    congr 1
    · congr 2; norm_num
    · congr 1
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      ring_nf
      rw [hI2]
      ring
  simp_rw [hy, integral_const_mul]
  have hre2 : (-(((4 + γ ^ 2) / 8 : ℝ) : ℂ)).re < 0 := by
    simp only [Complex.neg_re, Complex.ofReal_re]
    have hpos : 0 < (4 + γ ^ 2) / 8 := by positivity
    linarith
  have hq2 := integral_cexp_quadratic hre2
    (((1 + γ / 2 : ℝ) : ℂ) + ((γ / 2 - 1 : ℝ) : ℂ) * Complex.I) Complex.I
  rw [hq2, ← mul_assoc, norm_mul, Complex.norm_exp, neg_neg]
  congr 1
  have h4pos : (4 + γ ^ 2 : ℝ) ≠ 0 := by positivity
  have hre_val : (Complex.I -
      (((1 + γ / 2 : ℝ) : ℂ) + ((γ / 2 - 1 : ℝ) : ℂ) * Complex.I) ^ 2 /
        (4 * -(((4 + γ ^ 2) / 8 : ℝ) : ℂ))).re = 4 * γ / (4 + γ ^ 2) := by
    have hden : (4 * -(((4 + γ ^ 2) / 8 : ℝ) : ℂ)) = -(((4 + γ ^ 2) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hden, div_neg, sub_neg_eq_add]
    have hc : ((((1 + γ / 2 : ℝ) : ℂ) + ((γ / 2 - 1 : ℝ) : ℂ) * Complex.I) ^ 2).re = 2 * γ := by
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.add_re, Complex.I_re, zero_add, Complex.div_ofReal_re, hc]
    field_simp [h4pos]
    ring
  rw [hre_val]

/-- Non-symmetric Weyl ordering (`γ ≠ 0`) fails self-adjointness on `gaussianDensity 1`. -/
theorem weylQuantize_not_selfAdjoint_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) :
    ¬ IsSelfAdjoint (weylQuantize γ (gaussianDensity 1)) := by
  intro hsa
  have hadj : weylQuantize (-γ) (gaussianDensity 1) = weylQuantize γ (gaussianDensity 1) := by
    rw [← weylQuantize_adjoint, hsa.adjoint_eq]
  have hnorm_eq :
      ‖⟪SymmetricFock.expVec (Real.sqrt 2 : ℂ),
          weylQuantize (-γ) (gaussianDensity 1)
            (SymmetricFock.expVec ((Real.sqrt 2 : ℂ) * Complex.I))⟫_ℂ‖ =
        ‖⟪SymmetricFock.expVec (Real.sqrt 2 : ℂ),
          weylQuantize γ (gaussianDensity 1)
            (SymmetricFock.expVec ((Real.sqrt 2 : ℂ) * Complex.I))⟫_ℂ‖ := by
    rw [hadj]
  rw [norm_inner_expVec_weylQuantize_gaussianDensity_one (-γ),
    norm_inner_expVec_weylQuantize_gaussianDensity_one γ] at hnorm_eq
  have hsq : (-γ) ^ 2 = γ ^ 2 := neg_sq γ
  rw [hsq] at hnorm_eq
  let P : ℂ := (2 * Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
    ((Real.pi : ℂ) / (((4 + γ ^ 2) / 8 : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero ?_) ?_) ?_
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · rw [Complex.cpow_ne_zero_iff]
      left
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
    · rw [Complex.cpow_ne_zero_iff]
      left
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr (by positivity))
  have hPnorm : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hexp_eq : Real.exp (4 * (-γ) / (4 + γ ^ 2)) = Real.exp (4 * γ / (4 + γ ^ 2)) :=
    mul_left_cancel₀ hPnorm.ne' hnorm_eq
  have hval := Real.exp_injective hexp_eq
  have h4pos : (4 + γ ^ 2 : ℝ) ≠ 0 := by positivity
  have hzero : 8 * γ / (4 + γ ^ 2) = 0 := by
    have : 4 * γ / (4 + γ ^ 2) - 4 * (-γ) / (4 + γ ^ 2) = 0 := sub_eq_zero.mpr hval.symm
    linarith [show 8 * γ / (4 + γ ^ 2) = 4 * γ / (4 + γ ^ 2) - 4 * (-γ) / (4 + γ ^ 2) by ring]
  exact hγ (by
    rcases div_eq_zero_iff.mp hzero with h8 | h4
    · linarith
    · exact absurd h4 h4pos)

/-! ### 4. Cahill-Glauber `s`-Ordered Quantization -/

/-- Cahill-Glauber `s`-ordered symbol `cplxFourier ρ ξ * exp ((s / 2) * ‖ξ‖^2)`. -/
def cgSymbol (s : ℝ) (ρ : ℝ × ℝ → ℝ) (ξ : ℂ) : ℂ :=
  cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ)

/-- Definitional equation for `cgSymbol`. -/
theorem cgSymbol_def :
    cgSymbol = fun (s : ℝ) (ρ : ℝ × ℝ → ℝ) (ξ : ℂ) ↦
      cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) := by rfl

/-- Pointwise evaluation of `cgSymbol`. -/
@[simp] theorem cgSymbol_apply (s : ℝ) (ρ : ℝ × ℝ → ℝ) (ξ : ℂ) :
    cgSymbol s ρ ξ = cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ *
      (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) := by rfl

/-- Cahill-Glauber `s`-ordered quantization operator `Ω̂_s(ρ) = weylIntOp (cgSymbol s ρ)`. -/
def cgQuantize (s : ℝ) (ρ : ℝ × ℝ → ℝ) :
    SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
  weylIntOp (cgSymbol s ρ)

/-- Definitional equation for `cgQuantize`. -/
theorem cgQuantize_def :
    cgQuantize = fun (s : ℝ) (ρ : ℝ × ℝ → ℝ) ↦ weylIntOp (cgSymbol s ρ) := by rfl

/-- Pointwise evaluation of `cgQuantize s ρ` when `cgSymbol s ρ` is integrable. -/
@[simp] theorem cgQuantize_apply {s : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (cgSymbol s ρ) volume) (Ψ : SymmetricFock.SymFock ℂ) :
    cgQuantize s ρ Ψ = ∫ ξ : ℂ, cgSymbol s ρ ξ • SymmetricFock.weylOp ξ Ψ :=
  weylIntOp_apply hint Ψ

private lemma integrable_real_exp_neg_mul_norm_sq {α : ℝ} (hα : 0 < α) :
    Integrable (fun ξ : ℂ ↦ Real.exp (-α * ‖ξ‖ ^ 2)) volume := by
  have : Fact (0 < α) := ⟨hα⟩
  have hgp : Integrable (fun _ : ℂ ↦ (1 : ℝ)) (Complex.gaussianPlanarMeasure α) :=
    integrable_const 1
  have hvol := (Complex.integrable_gaussianPlanarMeasure_iff hα.le).mp hgp
  have heq : (fun ξ : ℂ ↦ Real.exp (-α * ‖ξ‖ ^ 2)) =
      fun ξ ↦ (Real.pi / α) * (((α / Real.pi) * Real.exp (-α * ‖ξ‖ ^ 2)) • (1 : ℝ)) := by
    ext ξ
    rw [smul_eq_mul, mul_one]
    field_simp [hα.ne', Real.pi_ne_zero]
  rw [heq]
  exact hvol.const_mul (Real.pi / α)

/-- For `s < 0`, `cgSymbol s ρ` is automatically integrable for any classical density `ρ`. -/
theorem integrable_cgSymbol_of_neg {s : ℝ} (hs : s < 0) {ρ : ℝ × ℝ → ℝ}
    (hρ : IsClassicalDensity ρ) :
    Integrable (cgSymbol s ρ) volume := by
  have hα : 0 < -(s / 2) := by linarith
  have hdom := (integrable_real_exp_neg_mul_norm_sq hα).const_mul Real.pi⁻¹
  have hcont : Continuous (cgSymbol s ρ) := by
    change Continuous (fun ξ : ℂ ↦
      cplxFourier (fun qp ↦ (ρ qp : ℂ)) ξ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ))
    exact (continuous_cplxFourier hρ.integrable).mul (Complex.continuous_ofReal.comp (by fun_prop))
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [cgSymbol_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have heq : Real.exp ((s / 2) * ‖ξ‖ ^ 2) = Real.exp (-(-(s / 2)) * ‖ξ‖ ^ 2) := by ring_nf
  rw [heq]
  exact mul_le_mul_of_nonneg_right (norm_cplxFourier_le hρ ξ) (Real.exp_pos _).le

/-- Integrability of `cgSymbol s (gaussianDensity lam)` holds iff `s * lam < 1`. -/
theorem integrable_cgSymbol_gaussianDensity_iff {s lam : ℝ} (hlam : 0 < lam) :
    Integrable (cgSymbol s (gaussianDensity lam)) volume ↔ s * lam < 1 := by
  have heq : cgSymbol s (gaussianDensity lam) = fun ξ : ℂ ↦
      ((Real.pi⁻¹ * Real.exp (-((1 - s * lam) / (2 * lam)) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
    ext ξ
    rw [cgSymbol_apply, cplxFourier_gaussianDensity hlam ξ, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_exp, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast
    field_simp [hlam0]
    ring
  rw [heq]
  constructor
  · intro hint
    by_contra hnot
    have hge : 1 ≤ s * lam := not_lt.mp hnot
    have hnonneg : ∀ ξ : ℂ, 0 ≤ -((1 - s * lam) / (2 * lam)) * ‖ξ‖ ^ 2 := fun ξ ↦ by
      have hcoef : 0 ≤ -((1 - s * lam) / (2 * lam)) := by
        rw [← neg_div]
        exact div_nonneg (by linarith) (by positivity)
      exact mul_nonneg hcoef (sq_nonneg ‖ξ‖)
    have hlb : ∀ ξ : ℂ, Real.pi⁻¹ ≤
        ‖((Real.pi⁻¹ * Real.exp (-((1 - s * lam) / (2 * lam)) * ‖ξ‖ ^ 2) : ℝ) : ℂ)‖ :=
      fun ξ ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Real.exp_pos _).le)]
        exact le_mul_of_one_le_right (inv_nonneg.mpr Real.pi_pos.le)
          (Real.one_le_exp (hnonneg ξ))
    have hconst : Integrable (fun _ : ℂ ↦ Real.pi⁻¹) volume :=
      hint.norm.mono' aestronglyMeasurable_const (Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]; exact hlb ξ)
    have hfin : IsFiniteMeasure (volume : Measure ℂ) :=
      (MeasureTheory.integrable_const_iff_isFiniteMeasure
        (inv_ne_zero Real.pi_ne_zero)).mp hconst
    have huniv : (volume : Measure ℂ) Set.univ < ∞ := hfin.measure_univ_lt_top
    have htop : (volume : Measure ℂ) Set.univ = ∞ := by
      have h1 : (volume : Measure ℂ) Set.univ = (volume : Measure (ℝ × ℝ)) Set.univ := by
        simpa using Complex.volume_preserving_equiv_real_prod.measure_preimage
          (MeasurableSet.univ.nullMeasurableSet)
      rw [h1, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, Real.volume_univ,
        ENNReal.top_mul_top]
    rw [htop] at huniv
    exact lt_irrefl ∞ huniv
  · intro hsl
    have hα : 0 < (1 - s * lam) / (2 * lam) := div_pos (sub_pos.mpr hsl) (by positivity)
    exact Complex.ofRealCLM.integrable_comp
      ((integrable_real_exp_neg_mul_norm_sq hα).const_mul Real.pi⁻¹)

/-- Cahill-Glauber quantization of any real density is self-adjoint for every real `s`. -/
theorem isSelfAdjoint_cgQuantize (s : ℝ) {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (cgSymbol s ρ) volume) :
    IsSelfAdjoint (cgQuantize s ρ) := by
  refine isSelfAdjoint_weylIntOp_of_reality hint fun ξ ↦ ?_
  rw [cgSymbol_apply, cgSymbol_apply, star_mul', cplxFourier_reality, Complex.star_def,
    Complex.conj_ofReal, norm_neg, mul_comm]

private def weylPhaseEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.prodComm).trans ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ))

private lemma weylPhaseEquiv_apply (p : ℝ × ℝ) : weylPhaseEquiv p = (p.2, -p.1) := rfl

private lemma measurePreserving_weylPhaseEquiv :
    MeasurePreserving weylPhaseEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h2 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  exact h2.comp h1

private lemma phaseZ_weylPhaseEquiv (p : ℝ × ℝ) :
    phaseZ (weylPhaseEquiv p) = weylVec p.1 p.2 := by
  simp only [weylPhaseEquiv_apply, phaseZ_apply, weylVec_apply, Complex.ofReal_neg]
  ring

private lemma integrable_comp_weylVec_iff {E : Type*} [NormedAddCommGroup E] {F : ℂ → E} :
    Integrable (fun p : ℝ × ℝ ↦ F (weylVec p.1 p.2)) volume ↔ Integrable F volume := by
  have hfun : (fun p : ℝ × ℝ ↦ F (weylVec p.1 p.2)) =
      (fun qp : ℝ × ℝ ↦ F (phaseZ qp)) ∘ weylPhaseEquiv := by
    ext p; simp [phaseZ_weylPhaseEquiv]
  rw [hfun, measurePreserving_weylPhaseEquiv.integrable_comp_emb weylPhaseEquiv.measurableEmbedding,
    integrable_comp_phaseZ_iff]

private lemma integral_comp_weylVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) :
    (∫ p : ℝ × ℝ, F (weylVec p.1 p.2)) = (2 : ℝ) • ∫ ξ : ℂ, F ξ := by
  have hfun : (fun p : ℝ × ℝ ↦ F (weylVec p.1 p.2)) =
      fun p ↦ F (phaseZ (weylPhaseEquiv p)) := by
    ext p; simp [phaseZ_weylPhaseEquiv]
  rw [hfun, measurePreserving_weylPhaseEquiv.integral_comp'
    (fun qp : ℝ × ℝ ↦ F (phaseZ qp)), integral_comp_phaseZ]

/-- Integrability of `weylSymbol 0 ρ` on `ℝ × ℝ` matches integrability of `cgSymbol 0 ρ` on `ℂ`. -/
theorem integrable_weylSymbol_zero_iff_cgSymbol_zero (ρ : ℝ × ℝ → ℝ) :
    Integrable (Function.uncurry (weylSymbol 0 ρ)) volume ↔ Integrable (cgSymbol 0 ρ) volume := by
  have hfun : Function.uncurry (weylSymbol 0 ρ) =
      fun p : ℝ × ℝ ↦ (2 : ℂ)⁻¹ * cgSymbol 0 ρ (weylVec p.1 p.2) := by
    ext p
    have h := cplxFourier_eq_two_mul_realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2
    change realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2 *
        Complex.exp (Complex.I * ((0 * p.1 * p.2 / 2 : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ * (cplxFourier (fun qp ↦ (ρ qp : ℂ)) (weylVec p.1 p.2) *
        (Real.exp ((0 / 2 : ℝ) * ‖weylVec p.1 p.2‖ ^ 2) : ℂ))
    simp only [zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.exp_zero,
      Complex.ofReal_one, mul_one]
    rw [show weylVec p.1 p.2 = (((p.2 : ℂ) - Complex.I * (p.1 : ℂ)) / Real.sqrt 2) from rfl, h]
    ring
  rw [hfun, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero two_ne_zero)),
    integrable_comp_weylVec_iff]

/-- Symmetric Weyl quantization coincides with `s = 0` Cahill-Glauber quantization. -/
theorem weylQuantize_zero_eq_cgQuantize_zero (ρ : ℝ × ℝ → ℝ) :
    weylQuantize 0 ρ = cgQuantize 0 ρ := by
  by_cases hint : Integrable (cgSymbol 0 ρ) volume
  · have hint0 : Integrable (Function.uncurry (weylSymbol 0 ρ)) volume :=
      (integrable_weylSymbol_zero_iff_cgSymbol_zero ρ).mpr hint
    refine ContinuousLinearMap.ext fun Ψ ↦ ?_
    rw [weylQuantize_apply hint0, cgQuantize_apply hint]
    have hfun : (fun p : ℝ × ℝ ↦
        weylSymbol 0 ρ p.1 p.2 • SymmetricFock.weylOp (weylVec p.1 p.2) Ψ) =
        fun p : ℝ × ℝ ↦ (2 : ℂ)⁻¹ • (cgSymbol 0 ρ (weylVec p.1 p.2) •
          SymmetricFock.weylOp (weylVec p.1 p.2) Ψ) := by
      ext p
      have hw : cplxFourier (fun qp ↦ (ρ qp : ℂ)) (weylVec p.1 p.2) =
          2 * realFourier (fun qp ↦ (ρ qp : ℂ)) p.1 p.2 := by
        rw [weylVec_apply]
        exact cplxFourier_eq_two_mul_realFourier _ p.1 p.2
      rw [weylSymbol_apply, cgSymbol_apply]
      simp only [zero_mul, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.exp_zero,
        Complex.ofReal_one, mul_one]
      rw [hw, smul_smul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]
    rw [hfun, integral_smul,
      integral_comp_weylVec (fun ξ : ℂ ↦ cgSymbol 0 ρ ξ • SymmetricFock.weylOp ξ Ψ)]
    have htwo : ((2 : ℝ) • ∫ ξ : ℂ, cgSymbol 0 ρ ξ • SymmetricFock.weylOp ξ Ψ) =
        (2 : ℂ) • ∫ ξ : ℂ, cgSymbol 0 ρ ξ • SymmetricFock.weylOp ξ Ψ := by
      rw [two_smul, two_smul]
    rw [htwo, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · have hint0 : ¬ Integrable (Function.uncurry (weylSymbol 0 ρ)) volume := by
      rwa [integrable_weylSymbol_zero_iff_cgSymbol_zero]
    change weylQuantize 0 ρ = weylIntOp (cgSymbol 0 ρ)
    rw [weylQuantize_of_not_integrable hint0, weylIntOp_of_not_integrable hint]

/-- Integrability of `cgSymbol s` is invariant under phase-space translation. -/
@[simp] theorem integrable_cgSymbol_shiftDensity_iff (s : ℝ) (ρ : ℝ × ℝ → ℝ) (q₀ p₀ : ℝ) :
    Integrable (cgSymbol s (shiftDensity ρ q₀ p₀)) volume ↔ Integrable (cgSymbol s ρ) volume := by
  let α : ℂ := phaseZ (q₀, p₀)
  have hfun : cgSymbol s (shiftDensity ρ q₀ p₀) =
      fun ξ : ℂ ↦ cgSymbol s ρ ξ * Complex.exp (-ξ * star (-α) + star ξ * (-α)) := by
    ext ξ
    rw [cgSymbol_apply, cgSymbol_apply, cplxFourier_shiftDensity]
    have hexp : -(star ξ * α - ξ * star α) = -ξ * star (-α) + star ξ * (-α) := by
      rw [star_neg]; ring
    rw [hexp]
    ring
  rw [hfun]
  constructor
  · intro h
    refine h.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
    · have hmeas : AEStronglyMeasurable (fun ξ : ℂ ↦
          cgSymbol s ρ ξ * Complex.exp (-ξ * star (-α) + star ξ * (-α))) volume :=
        h.aestronglyMeasurable
      have heq : cgSymbol s ρ = fun ξ : ℂ ↦
          (cgSymbol s ρ ξ * Complex.exp (-ξ * star (-α) + star ξ * (-α))) *
            Complex.exp (-(-ξ * star (-α) + star ξ * (-α))) := by
        ext ξ
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      rw [heq]
      exact hmeas.mul (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
    · rw [norm_mul, norm_exp_symplectic_conj, mul_one]
  · intro h
    refine h.norm.mono' (h.aestronglyMeasurable.mul
      (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [norm_mul, norm_exp_symplectic_conj, mul_one]

/-- Phase-space translation of `ρ` conjugates `cgQuantize s ρ` by `weylOp (-phaseZ (q₀, p₀))`. -/
theorem cgQuantize_shiftDensity {s : ℝ} {ρ : ℝ × ℝ → ℝ} (hint : Integrable (cgSymbol s ρ) volume)
    (q₀ p₀ : ℝ) :
    (SymmetricFock.weylOp (-phaseZ (q₀, p₀))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        cgQuantize s ρ ∘L
        (SymmetricFock.weylOp (phaseZ (q₀, p₀))).toContinuousLinearEquiv.toContinuousLinearMap =
      cgQuantize s (shiftDensity ρ q₀ p₀) := by
  have hconj := weylIntOp_conj_weylOp hint (-phaseZ (q₀, p₀))
  rw [neg_neg] at hconj
  change (SymmetricFock.weylOp (-phaseZ (q₀, p₀))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      weylIntOp (cgSymbol s ρ) ∘L
      (SymmetricFock.weylOp (phaseZ (q₀, p₀))).toContinuousLinearEquiv.toContinuousLinearMap =
    weylIntOp (cgSymbol s (shiftDensity ρ q₀ p₀))
  rw [hconj]
  congr 1
  ext ξ
  rw [cgSymbol_apply, cgSymbol_apply, cplxFourier_shiftDensity]
  have hexp : -(star ξ * phaseZ (q₀, p₀) - ξ * star (phaseZ (q₀, p₀))) =
      -ξ * star (-phaseZ (q₀, p₀)) + star ξ * (-phaseZ (q₀, p₀)) := by
    rw [star_neg]; ring
  rw [hexp]
  ring

/-- Centering `ρ` conjugates `cgQuantize s ρ` by `weylOp (-phaseZ (meanQ ρ, meanP ρ))`. -/
theorem cgQuantize_centerDensity {s : ℝ} {ρ : ℝ × ℝ → ℝ}
    (hint : Integrable (cgSymbol s ρ) volume) :
    (SymmetricFock.weylOp
          (-phaseZ (meanQ ρ, meanP ρ))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        cgQuantize s ρ ∘L
        (SymmetricFock.weylOp
          (phaseZ (meanQ ρ, meanP ρ))).toContinuousLinearEquiv.toContinuousLinearMap =
      cgQuantize s (centerDensity ρ) := by
  rw [centerDensity_def]
  exact cgQuantize_shiftDensity hint (meanQ ρ) (meanP ρ)

/-! ### 5. Cahill-Glauber Quantizer, Dequantizer, and Exact Fock Spectrum -/

/-- Kernel `π⁻¹ exp ((s / 2) * ‖ξ‖^2) exp (-ξ z̄ + ξ̄ z)` defining `quantizerOp s z`. -/
def cgQuantizerKernel (s : ℝ) (z ξ : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) *
    Complex.exp (-ξ * star z + star ξ * z)

/-- Definitional equation for `cgQuantizerKernel`. -/
theorem cgQuantizerKernel_def :
    cgQuantizerKernel = fun (s : ℝ) (z ξ : ℂ) ↦
      (Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) *
        Complex.exp (-ξ * star z + star ξ * z) := by rfl

/-- Pointwise evaluation of `cgQuantizerKernel`. -/
@[simp] theorem cgQuantizerKernel_apply (s : ℝ) (z ξ : ℂ) :
    cgQuantizerKernel s z ξ = (Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) *
      Complex.exp (-ξ * star z + star ξ * z) := by rfl

/-- Cahill-Glauber `s`-ordered quantizer operator `D̂_s(z)`. -/
def quantizerOp (s : ℝ) (z : ℂ) : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
  weylIntOp (cgQuantizerKernel s z)

/-- Definitional equation for `quantizerOp`. -/
theorem quantizerOp_def :
    quantizerOp = fun (s : ℝ) (z : ℂ) ↦ weylIntOp (cgQuantizerKernel s z) := by rfl

/-- Cahill-Glauber `s`-ordered dequantizer operator `Û_s(z) = D̂_{-s}(z)`. -/
def dequantizerOp (s : ℝ) (z : ℂ) : SymmetricFock.SymFock ℂ →L[ℂ] SymmetricFock.SymFock ℂ :=
  quantizerOp (-s) z

/-- Definitional equation for `dequantizerOp`. -/
theorem dequantizerOp_def :
    dequantizerOp = fun (s : ℝ) (z : ℂ) ↦ quantizerOp (-s) z := by rfl

/-- Pointwise relation `dequantizerOp s z = quantizerOp (-s) z`. -/
@[simp] theorem dequantizerOp_apply (s : ℝ) (z : ℂ) :
    dequantizerOp s z = quantizerOp (-s) z := by rfl

/-- For `s < 0`, `cgQuantizerKernel s z` is integrable on `ℂ`. -/
theorem integrable_cgQuantizerKernel {s : ℝ} (hs : s < 0) (z : ℂ) :
    Integrable (cgQuantizerKernel s z) volume := by
  have hα : 0 < -(s / 2) := by linarith
  have hdom := (integrable_real_exp_neg_mul_norm_sq hα).const_mul Real.pi⁻¹
  have hcont : Continuous (cgQuantizerKernel s z) := by
    change Continuous (fun ξ : ℂ ↦
      (Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) *
        Complex.exp (-ξ * star z + star ξ * z))
    fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [cgQuantizerKernel_apply, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_exp_symplectic_conj, mul_one]
  refine le_of_eq ?_
  congr 2
  ring

/-- Pointwise evaluation of `quantizerOp s z` for `s < 0`. -/
@[simp] theorem quantizerOp_apply {s : ℝ} (hs : s < 0) (z : ℂ)
    (Ψ : SymmetricFock.SymFock ℂ) :
    quantizerOp s z Ψ = ∫ ξ : ℂ, cgQuantizerKernel s z ξ • SymmetricFock.weylOp ξ Ψ :=
  weylIntOp_apply (integrable_cgQuantizerKernel hs z) Ψ

/-- Displacement covariance `D̂_s(z) = W(z) D̂_s(0) W(-z)` for `s < 0`. -/
theorem quantizerOp_conj_weylOp {s : ℝ} (hs : s < 0) (z : ℂ) :
    quantizerOp s z =
      (SymmetricFock.weylOp z).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        quantizerOp s 0 ∘L
        (SymmetricFock.weylOp (-z)).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hconj := weylIntOp_conj_weylOp (integrable_cgQuantizerKernel hs 0) z
  change weylIntOp (cgQuantizerKernel s z) =
    (SymmetricFock.weylOp z).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      weylIntOp (cgQuantizerKernel s 0) ∘L
      (SymmetricFock.weylOp (-z)).toContinuousLinearEquiv.toContinuousLinearMap
  rw [hconj]
  congr 1
  ext ξ
  simp [cgQuantizerKernel_apply]

/-- Integrability of `exp (-α * ‖ξ‖^2) * ‖ξ‖^(2i)` on `ℂ` for `α > 0`. -/
theorem integrable_cexp_neg_mul_norm_sq_mul_norm_sq_pow {α : ℝ} (hα : 0 < α) (i : ℕ) :
    Integrable (fun ξ : ℂ ↦ (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) volume := by
  have hgp := Complex.integrable_norm_pow_gaussianPlanarMeasure hα (2 * i)
  have hvol := (Complex.integrable_gaussianPlanarMeasure_iff hα.le).mp hgp
  have hreal : Integrable (fun ξ : ℂ ↦ Real.exp (-α * ‖ξ‖ ^ 2) * (‖ξ‖ ^ 2) ^ i) volume := by
    have heq : (fun ξ : ℂ ↦ Real.exp (-α * ‖ξ‖ ^ 2) * (‖ξ‖ ^ 2) ^ i) =
        fun ξ ↦ (Real.pi / α) *
          (((α / Real.pi) * Real.exp (-α * ‖ξ‖ ^ 2)) • ‖ξ‖ ^ (2 * i)) := by
      ext ξ
      rw [smul_eq_mul, pow_mul]
      field_simp [hα.ne', Real.pi_ne_zero]
    rw [heq]
    exact hvol.const_mul (Real.pi / α)
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_mul, Complex.ofReal_pow] using
    Complex.ofRealCLM.integrable_comp hreal

/-- Gaussian radial moment integral `∫ ξ : ℂ, exp (-α ‖ξ‖^2) ‖ξ‖^(2i) = π * i! / α^(i + 1)`. -/
theorem integral_cexp_neg_mul_norm_sq_mul_norm_sq_pow {α : ℝ} (hα : 0 < α) (i : ℕ) :
    (∫ ξ : ℂ, (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) =
      (Real.pi : ℂ) * (i.factorial : ℂ) / (α : ℂ) ^ (i + 1) := by
  have hmom := Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure hα i i
  simp only [↓reduceIte] at hmom
  have hconj : (fun ξ : ℂ ↦ conj ξ ^ i * ξ ^ i) = fun ξ : ℂ ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i := by
    ext ξ
    rw [← mul_pow, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hconj, Complex.integral_gaussianPlanarMeasure hα.le] at hmom
  have hsmul : (fun ξ : ℂ ↦
      ((α / Real.pi) * Real.exp (-α * ‖ξ‖ ^ 2)) • ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) =
      fun ξ : ℂ ↦ ((α : ℂ) / (Real.pi : ℂ)) *
        ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) := by
    ext ξ
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hsmul, integral_const_mul] at hmom
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    (∫ ξ : ℂ, (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i)
        = ((Real.pi : ℂ) / (α : ℂ)) * (((α : ℂ) / (Real.pi : ℂ)) *
            (∫ ξ : ℂ, (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i)) := by
          field_simp [hαc, hpic]
    _ = ((Real.pi : ℂ) / (α : ℂ)) * ((i.factorial : ℂ) / (α : ℂ) ^ i) := by rw [hmom]
    _ = (Real.pi : ℂ) * (i.factorial : ℂ) / (α : ℂ) ^ (i + 1) := by
          rw [pow_succ']
          ring

/-- Diagonal Fock-basis eigenvalue of `quantizerOp s 0` for `s < 0`. -/
theorem quantizerOp_zero_coeff {s : ℝ} (hs : s < 0) (n : ℕ) :
    ⟪fockKet n, quantizerOp s 0 (fockKet n)⟫_ℂ =
      (((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ) := by
  let α : ℝ := (1 - s) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [quantizerOp_def, inner_fockKet_weylIntOp (integrable_cgQuantizerKernel hs 0)]
  have hfun : (fun ξ : ℂ ↦ cgQuantizerKernel s 0 ξ * weylMatrixElem ξ n n) =
      fun ξ : ℂ ↦ (Real.pi : ℂ)⁻¹ * ∑ i ∈ Finset.range (n + 1),
        ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
          ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) := by
    ext ξ
    rw [cgQuantizerKernel_apply, weylMatrixElem_diag]
    simp only [star_zero, mul_zero, add_zero, Complex.exp_zero, mul_one]
    have hexp : (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) =
        (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      dsimp [α]
      ring
    rw [mul_assoc (Real.pi : ℂ)⁻¹ _, ← mul_assoc (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ), hexp,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hfun, integral_const_mul]
  have hint_sum : ∀ i ∈ Finset.range (n + 1),
      Integrable (fun ξ : ℂ ↦ ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
        ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i)) volume := fun i _ ↦
    (integrable_cexp_neg_mul_norm_sq_mul_norm_sq_pow hα i).const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint_sum]
  simp_rw [integral_const_mul, integral_cexp_neg_mul_norm_sq_mul_norm_sq_pow hα]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
        ((Real.pi : ℂ) * (i.factorial : ℂ) / (α : ℂ) ^ (i + 1))) =
        (Real.pi : ℂ) * (α : ℂ)⁻¹ *
          ((-(α : ℂ)⁻¹) ^ i * (1 : ℂ) ^ (n - i) * (Nat.choose n i : ℂ)) := fun i _ ↦ by
    have hi_ne : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
    rw [one_pow, mul_one, pow_succ', neg_eq_neg_one_mul (α : ℂ)⁻¹, mul_pow, inv_pow]
    field_simp [hi_ne, hαc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
  have h1s_r : (1 - s : ℝ) ≠ 0 := by linarith
  have h1s : (1 - (s : ℂ)) ≠ 0 := by exact_mod_cast h1s_r
  have hα_val : (α : ℂ) = (1 - (s : ℂ)) / 2 := by push_cast [α]; rfl
  have hinv : (α : ℂ)⁻¹ = 2 / (1 - (s : ℂ)) := by rw [hα_val, inv_div]
  have hratio : -(α : ℂ)⁻¹ + (1 : ℂ) = -(1 + (s : ℂ)) / (1 - (s : ℂ)) := by
    rw [hinv]; field_simp [h1s]; ring
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpic, one_mul, hratio, hinv]
  push_cast
  ring

/-- Uniform bound on the Fock-diagonal eigenvalues of `quantizerOp s 0` for `s < 0`. -/
theorem quantizerOp_zero_coeff_bound {s : ℝ} (hs : s < 0) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ)‖ ≤ C := by
  refine ⟨2 / (1 - s), fun n ↦ ?_⟩
  have h1s : 0 < 1 - s := by linarith
  have habs : |-(1 + s) / (1 - s)| < 1 := by
    rw [abs_div, abs_of_pos h1s, div_lt_one h1s, abs_lt]
    constructor <;> linarith
  rw [Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity), norm_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) habs.le)

/-- For `s < 0`, `quantizerOp s 0` is diagonal in the Fock basis. -/
theorem quantizerOp_zero_eq_fockDiagOp {s : ℝ} (hs : s < 0) :
    quantizerOp s 0 =
      fockDiagOp (mkLInfty
        (fun n : ℕ ↦ (((2 / (1 - s)) * (-(1 + s) / (1 - s)) ^ n : ℝ) : ℂ))
        (quantizerOp_zero_coeff_bound hs)) := by
  symm
  refine fockDiagOp_eq_weylIntOp_of_radial (integrable_cgQuantizerKernel hs 0)
    ⟨fun r ↦ (Real.pi : ℂ)⁻¹ * (Real.exp ((s / 2) * r ^ 2) : ℂ), fun ξ ↦ by
      simp [cgQuantizerKernel_apply]⟩
    (quantizerOp_zero_coeff_bound hs) (fun n ↦ quantizerOp_zero_coeff hs n)

/-- For `s < 0`, `quantizerOp s 0` is a quantum state iff `s ≤ -1`. -/
theorem isQuantumState_quantizerOp_zero_iff {s : ℝ} (hs : s < 0) :
    IsQuantumState (quantizerOp s 0) ↔ s ≤ -1 := by
  rw [quantizerOp_zero_eq_fockDiagOp hs]
  have h1s : 0 < 1 - s := by linarith
  let r : ℝ := -(1 + s) / (1 - s)
  have habs : |r| < 1 := by
    dsimp [r]
    rw [abs_div, abs_of_pos h1s, div_lt_one h1s, abs_lt]
    constructor <;> linarith
  constructor
  · intro hqs
    have hp := (isPositive_fockDiagOp_iff _).mp hqs.isPositive 1
    simp only [mkLInfty_apply, Complex.ofReal_im, Complex.ofReal_re, pow_one, true_and] at hp
    have hc : 0 < 2 / (1 - s) := by positivity
    have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right hp hc
    have hnum : 0 ≤ -(1 + s) := nonneg_of_mul_nonneg_left (by
      simpa [r, div_eq_mul_inv] using hr0) (inv_pos.mpr h1s)
    linarith
  · intro hs1
    have hr0 : 0 ≤ r := div_nonneg (by linarith) h1s.le
    have hpos_coeff : ∀ n : ℕ, 0 ≤ 2 / (1 - s) * r ^ n := fun n ↦
      mul_nonneg (div_pos two_pos h1s).le (pow_nonneg hr0 n)
    have hsum_norm : Summable (fun n : ℕ ↦
        ‖mkLInfty (fun k : ℕ ↦ (((2 / (1 - s)) * r ^ k : ℝ) : ℂ))
          (quantizerOp_zero_coeff_bound hs) n‖) := by
      have hgeom :=
        (summable_geometric_of_lt_one hr0 (lt_of_le_of_lt (le_abs_self r) habs)).mul_left
          (2 / (1 - s))
      refine hgeom.congr fun n ↦ ?_
      dsimp only
      rw [mkLInfty_apply, Complex.norm_real, Real.norm_of_nonneg (hpos_coeff n)]
    refine ⟨?_, ?_, ?_⟩
    · rw [isPositive_fockDiagOp_iff]
      intro n
      simp only [mkLInfty_apply, Complex.ofReal_im, Complex.ofReal_re, true_and]
      exact hpos_coeff n
    · exact (mem_traceClass_fockDiagOp_iff _).mpr hsum_norm
    · rw [operatorTrace_fockDiagOp hsum_norm]
      have hgeom_r : (∑' n : ℕ, (2 / (1 - s)) * r ^ n) = 1 := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (lt_of_le_of_lt (le_abs_self r) habs)]
        have h1mr : 1 - r = 2 / (1 - s) := by
          dsimp [r]
          field_simp [h1s.ne']
          ring
        rw [h1mr]
        field_simp [h1s.ne']
      have hc : (∑' n : ℕ,
          mkLInfty (fun k : ℕ ↦ (((2 / (1 - s)) * r ^ k : ℝ) : ℂ))
            (quantizerOp_zero_coeff_bound hs) n) =
          (((∑' n : ℕ, (2 / (1 - s)) * r ^ n : ℝ) : ℂ)) := by
        simpa [mkLInfty_apply] using
          (Complex.ofReal_tsum (fun n : ℕ ↦ (2 / (1 - s)) * r ^ n)).symm
      rw [hc, hgeom_r, Complex.ofReal_one]

/-- Antinormal (`s = -1`) quantizer `D̂_{-1}(z)` equals the coherent-state projector `|z⟩⟨z|`. -/
theorem quantizerOp_neg_one_eq_rankOne (z : ℂ) :
    quantizerOp (-1) z =
      InnerProductSpace.rankOne ℂ (SymmetricFock.coherentState z)
        (SymmetricFock.coherentState z) := by
  have h0 : quantizerOp (-1) 0 =
      InnerProductSpace.rankOne ℂ SymmetricFock.vacuum SymmetricFock.vacuum := by
    rw [quantizerOp_zero_eq_fockDiagOp (by norm_num : (-1 : ℝ) < 0)]
    refine ContinuousLinearMap.ext fun Ψ ↦ fockBasis.repr.injective ?_
    ext n
    rw [fockBasis_repr_fockDiagOp, mkLInfty_apply, InnerProductSpace.rankOne_apply,
      ← fockKet_zero, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fockBasis_repr_apply,
      fockBasis_repr_apply, inner_fockKet]
    cases n with
    | zero => norm_num
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  rw [quantizerOp_conj_weylOp (by norm_num : (-1 : ℝ) < 0) z, h0]
  refine ContinuousLinearMap.ext fun Ψ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.rankOne_apply, map_smul,
    SymmetricFock.weylOp_vacuum_eq_coherentState]
  rw [inner_weylOp_symm (-z) SymmetricFock.vacuum Ψ, neg_neg,
    SymmetricFock.weylOp_vacuum_eq_coherentState]

/-- For every `z : ℂ`, `quantizerOp (-1) z` is a pure quantum state. -/
theorem isQuantumState_quantizerOp_neg_one (z : ℂ) :
    IsQuantumState (quantizerOp (-1) z) := by
  rw [quantizerOp_neg_one_eq_rankOne]
  exact isQuantumState_rankOne_unit (SymmetricFock.norm_coherentState z)

end Papers.arxiv_2411_14043
