module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.Embedding
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.Wkp.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence

/-!
# Section 2 Setup: Domain, Potential, Bilinear Forms, and Sobolev Embeddings

This module formalizes the functional-analytic setting of Section 2 of
Barrenechea, Pryer, and Trenam (`arXiv:2410.05040`):

* Bounded open domains `Ω ⊂ ℝ^d` (`1 ≤ d ≤ 3`), potentials `ψ ∈ W^{2,∞}(Ω)`,
  and weak gradient/Laplacian components `gradWkp`, `laplacianWkp`.
* The diffusion and drift bilinear forms `formA` on `H¹₀(Ω) × H¹₀(Ω)` and `formBL2` / `formB` on
  `L²(Ω) × H¹₀(Ω)` and `H¹₀(Ω) × H¹₀(Ω)` (together with bundled continuous linear maps
  `formBL2L`, `formBL`).
* Integration-by-parts identification with `TauCeti.PDE.energyFormH1` and
  `lem:Laplacian-sign` (`laplacian_sign`).
* The Poincaré inequality (`exists_poincare_const`) and the Sobolev embedding `H¹₀(Ω) ↪ L⁶(Ω)` for
  dimensions `1 ≤ d ≤ 3` (`exists_sobolevL6_const`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_05040

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Distributions Gradient

section DomainSetup

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- A bounded open set in `EuclideanSpace ℝ (Fin d)` has finite Lebesgue measure. -/
theorem isFiniteMeasure_restrict_of_isBounded
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono hR)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top

/-- The first-order weak gradient `∇ψ ∈ L^∞(Ω; ℝ^d)` of `ψ ∈ W^{2,∞}(Ω)`. -/
def gradWkp (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    Lp (EuclideanSpace ℝ (Fin d)) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ψ)

/-- Definitional unfolding of `gradWkp`. -/
theorem gradWkp_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    gradWkp ψ = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 ψ) := rfl

/-- The distributional/strong Laplacian `Δψ = tr(D²ψ)` of `ψ ∈ W^{2,∞}(Ω)`. -/
def laplacianWkp (ψ : TauCeti.Wkp volume Ω ⊤ 2) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (TauCeti.Wkp.iteratedGradient 1 ψ x)

/-- Definitional unfolding of `laplacianWkp`. -/
theorem laplacianWkp_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (x : EuclideanSpace ℝ (Fin d)) :
    laplacianWkp ψ x =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (TauCeti.Wkp.iteratedGradient 1 ψ x) := rfl

/-- The Laplacian `Δψ` of `ψ ∈ W^{2,∞}(Ω)` belongs to `L^∞(Ω)`. -/
theorem memLp_laplacianWkp (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    MemLp (laplacianWkp ψ) ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let trCLM : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))).comp
        (ContinuousLinearMap.coeLM ℝ))
  have hcomp : MemLp (trCLM ∘ TauCeti.Wkp.iteratedGradient 1 ψ) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    trCLM.comp_memLp (TauCeti.Wkp.iteratedGradient 1 ψ)
  have heq : (trCLM ∘ TauCeti.Wkp.iteratedGradient 1 ψ) = laplacianWkp ψ := by
    ext x
    rfl
  rwa [heq] at hcomp

/-- `Δψ` is integrable on any bounded open set `Ω` for `ψ ∈ W^{2,∞}(Ω)`. -/
theorem integrable_laplacianWkp
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    Integrable (laplacianWkp ψ) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  exact (memLp_laplacianWkp ψ).integrable le_top

private lemma ae_norm_le_lpNorm {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (f : Lp E ⊤ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖f‖ := by
  have htop : eLpNorm (f : EuclideanSpace ℝ (Fin d) → E) ⊤ μ =
      eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → E) μ :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable f)
  filter_upwards [eNorm_ae_le_eLpNormEssSup (f : EuclideanSpace ℝ (Fin d) → E) μ] with x hx
  rw [← htop] at hx
  have hfin : eLpNorm (f : EuclideanSpace ℝ (Fin d) → E) ⊤ μ ≠ ⊤ := (Lp.eLpNorm_lt_top f).ne
  have hto := ENNReal.toReal_mono hfin hx
  rwa [toReal_eNorm, ← Lp.norm_def] at hto

/-- Clamped representative of `∇ψ` agreeing a.e. on `Ω` and bounded pointwise by `‖gradWkp ψ‖`. -/
def clampedGradWkp (ψ : TauCeti.Wkp volume Ω ⊤ 2) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖gradWkp ψ x‖ ≤ ‖gradWkp ψ‖ then gradWkp ψ x else 0

/-- Clamped representative of `-Δψ` agreeing a.e. on `Ω` and bounded pointwise by
`‖(memLp_laplacianWkp ψ).toLp _‖`. -/
def clampedNegLaplacianWkp (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if |laplacianWkp ψ x| ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ then
    -laplacianWkp ψ x
  else 0

/-- `clampedGradWkp ψ` agrees a.e. on `Ω` with `gradWkp ψ`. -/
theorem clampedGradWkp_ae_eq (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    clampedGradWkp ψ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      gradWkp ψ := by
  filter_upwards [ae_norm_le_lpNorm (gradWkp ψ)] with x hx
  simp [clampedGradWkp, hx]

/-- Pointwise bound `‖clampedGradWkp ψ x‖ ≤ ‖gradWkp ψ‖` for all `x`. -/
theorem norm_clampedGradWkp_le (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖clampedGradWkp ψ x‖ ≤ ‖gradWkp ψ‖ := by
  by_cases hx : ‖gradWkp ψ x‖ ≤ ‖gradWkp ψ‖
  · simp [clampedGradWkp, hx]
  · simp [clampedGradWkp, hx, norm_nonneg]

/-- `clampedNegLaplacianWkp ψ` agrees a.e. on `Ω` with `-laplacianWkp ψ`. -/
theorem clampedNegLaplacianWkp_ae_eq (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    clampedNegLaplacianWkp ψ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ -laplacianWkp ψ x := by
  set L := (memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)
  filter_upwards [ae_norm_le_lpNorm L, (memLp_laplacianWkp ψ).coeFn_toLp] with x hx hcoe
  have hle : |laplacianWkp ψ x| ≤ ‖L‖ := by
    rwa [← hcoe, ← Real.norm_eq_abs]
  simp only [clampedNegLaplacianWkp, L, hle, ↓reduceIte]

/-- Pointwise bound `‖clampedNegLaplacianWkp ψ x‖ ≤ ‖(memLp_laplacianWkp ψ).toLp _‖`. -/
theorem norm_clampedNegLaplacianWkp_le (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖clampedNegLaplacianWkp ψ x‖ ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖ := by
  by_cases hx : |laplacianWkp ψ x| ≤ ‖(memLp_laplacianWkp ψ).toLp (laplacianWkp ψ)‖
  · simp only [clampedNegLaplacianWkp, hx, ↓reduceIte, Real.norm_eq_abs, abs_neg]
  · simp only [clampedNegLaplacianWkp, hx, ↓reduceIte, norm_zero]
    exact norm_nonneg _

/-- The `L³(Ω)` norm bound for `Δψ` on a bounded domain `Ω` (`‖Δψ‖_{L³(Ω)}`). -/
def laplacianL3Norm (ψ : TauCeti.Wkp volume Ω ⊤ 2) : ℝ :=
  (eLpNorm (laplacianWkp ψ) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal

/-- Nonnegativity of `laplacianL3Norm ψ`. -/
theorem laplacianL3Norm_nonneg (ψ : TauCeti.Wkp volume Ω ⊤ 2) : 0 ≤ laplacianL3Norm ψ :=
  ENNReal.toReal_nonneg

/-- `Δψ ∈ L³(Ω)` on bounded `Ω`. -/
theorem memLp_three_laplacianWkp
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    MemLp (laplacianWkp ψ) 3 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  exact (memLp_laplacianWkp ψ).mono_exponent le_top

/-! ### Bilinear forms `a` and `b` -/

/-- Diffusion bilinear form `a(w, v) = ∫_Ω ⟪∇w, ∇v⟫` on `H¹₀(Ω) × H¹₀(Ω)`. -/
def formA (w v : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω, ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
    TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ

/-- Definitional unfolding of `formA`. -/
theorem formA_def (w v : TauCeti.W1p0 volume Ω 2) :
    formA w v = ∫ x in Ω, ⟪TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := rfl

/-- `formA w w = ‖∇w‖²_{L²(Ω)}`. -/
@[simp]
theorem formA_self (w : TauCeti.W1p0 volume Ω 2) :
    formA w w = ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  rw [formA_def, ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq
    (w : TauCeti.W1p volume Ω 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq _

/-- Identification `formA w v = energyFormH1 1 0 0 w v`. -/
theorem formA_eq_energyFormH1 (w v : TauCeti.W1p0 volume Ω 2) :
    formA w v = TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (w : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) := by
  rw [formA_def, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [TauCeti.PDE.matrixBilinearForm_apply, PiLp.inner_apply, dotProduct]

/-- Symmetry of `formA`. -/
theorem formA_comm (w v : TauCeti.W1p0 volume Ω 2) : formA w v = formA v w := by
  simp only [formA_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-- Advection bilinear form `b : L²(Ω) × H¹₀(Ω) → ℝ` defined by
`b(w, v) = ∫_Ω w ⟪∇ψ, ∇v⟫`. -/
def formBL2 (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) : ℝ :=
  ∫ x in Ω, w x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ

/-- Definitional unfolding of `formBL2`. -/
theorem formBL2_def (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    formBL2 ψ w v =
      ∫ x in Ω, w x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := rfl

/-- Advection bilinear form `b(w, v)` restricted to `H¹₀(Ω) × H¹₀(Ω)`. -/
def formB (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p0 volume Ω 2) : ℝ :=
  formBL2 ψ (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)) v

/-- Definitional unfolding of `formB`. -/
theorem formB_def (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p0 volume Ω 2) :
    formB ψ w v = ∫ x in Ω, TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
      ⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ := rfl

private lemma memLp_inner_gradWkp (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (v : TauCeti.W1p0 volume Ω 2) :
    MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  MemLp.of_bilin (inner ℝ) 1 (Lp.memLp (gradWkp ψ))
    (Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))) continuous_inner
    (Filter.Eventually.of_forall fun x ↦ by simpa using nnNorm_inner_le_nnNorm _ _)

private lemma integral_norm_rpow_two_one_half {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (f : Lp E 2 μ) :
    (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = ‖f‖ := by
  have hmem : MemLp (f : EuclideanSpace ℝ (Fin d) → E) 2 μ := Lp.memLp f
  have he := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hto := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_ofNat, ← Lp.norm_def, Real.rpow_ofNat, one_div] at hto ⊢
  rw [hto, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun x ↦ sq_nonneg ‖f x‖) _

/-- Cauchy–Schwarz bound for `formBL2 ψ`:
`|b(w, v)| ≤ ‖∇ψ‖_{L^∞(Ω)} ‖w‖_{L²(Ω)} ‖∇v‖_{L²(Ω)}`. -/
theorem abs_formBL2_le (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    |formBL2 ψ w v| ≤ ‖gradWkp ψ‖ * ‖w‖ *
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := by
  have hmem_gv := Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))
  have hmem_w := Lp.memLp w
  have hint_prod :
      Integrable (fun x ↦ |w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hmem_w.norm.integrable_mul hmem_gv.norm).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs])
  have hle_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖w x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ‖ ≤
        ‖gradWkp ψ‖ * (|w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖) := by
    filter_upwards [ae_norm_le_lpNorm (gradWkp ψ)] with x hxg
    rw [Real.norm_eq_abs, abs_mul]
    have hcs : |⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ| ≤
        ‖gradWkp ψ‖ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxg (norm_nonneg _))
    calc |w x| * |⟪gradWkp ψ x, TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ|
        ≤ |w x| * (‖gradWkp ψ‖ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = ‖gradWkp ψ‖ * (|w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖) := by ring
  have h1 : |formBL2 ψ w v| ≤
      ‖gradWkp ψ‖ * ∫ x in Ω, |w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ := by
    rw [formBL2_def, ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint_prod.const_mul _) hle_ae
  have hcs_L2 : ∫ x in Ω, |w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ ≤
      ‖w‖ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := by
    have hmw : MemLp (w : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hmem_w
    have hmgv : MemLp (fun x ↦ ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖)
        (ENNReal.ofReal 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hmem_gv.norm
    have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
      Real.HolderConjugate.two_two hmw hmgv
    have hl : ∫ x in Ω, ‖w x‖ * ‖‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖‖ =
        ∫ x in Ω, |w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖ := by
      simp_rw [norm_norm, Real.norm_eq_abs]
    have hr : (∫ x in Ω, ‖‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖‖ ^ (2 : ℝ)) ^
          (1 / (2 : ℝ)) =
        ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := by
      simpa only [norm_norm] using
        integral_norm_rpow_two_one_half (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))
    rw [hl, integral_norm_rpow_two_one_half w, hr] at hmul
    exact hmul
  exact h1.trans (by
    calc ‖gradWkp ψ‖ * ∫ x in Ω, |w x| * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x‖
        ≤ ‖gradWkp ψ‖ * (‖w‖ * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖) :=
          mul_le_mul_of_nonneg_left hcs_L2 (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm)

/-- Cauchy–Schwarz bound for `formA`. -/
theorem abs_formA_le (w v : TauCeti.W1p0 volume Ω 2) :
    |formA w v| ≤ ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ *
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)‖ := by
  have hw := Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))
  have hv := Lp.memLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))
  rw [formA_def, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hw.norm.integrable_mul hv.norm) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
  · have hmw : MemLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hw
    have hmv : MemLp (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hv
    have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hmw hmv
    rwa [integral_norm_rpow_two_one_half (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)),
      integral_norm_rpow_two_one_half (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))] at hmul

end DomainSetup

/-! ### Integration-by-Parts Bridge and Energy Identity (`lem:Laplacian-sign`) -/

section IBPBridge

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- Additivity of `formBL2 ψ` in its left `L²` argument. -/
theorem formBL2_add_left (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w₁ w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    formBL2 ψ (w₁ + w₂) v = formBL2 ψ w₁ v + formBL2 ψ w₂ v := by
  have h1 : Integrable (fun x ↦ w₁ x * ⟪gradWkp ψ x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp w₁).integrable_mul (memLp_inner_gradWkp ψ v)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : Integrable (fun x ↦ w₂ x * ⟪gradWkp ψ x,
      TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp w₂).integrable_mul (memLp_inner_gradWkp ψ v)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [formBL2_def]
  rw [← integral_add h1 h2]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add w₁ w₂] with x hadd
  rw [hadd, Pi.add_apply, add_mul]

/-- Scalar homogeneity of `formBL2 ψ` in its left `L²` argument. -/
theorem formBL2_smul_left (ψ : TauCeti.Wkp volume Ω ⊤ 2) (c : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    formBL2 ψ (c • w) v = c * formBL2 ψ w v := by
  simp only [formBL2_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c w] with x hsm
  rw [hsm, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Additivity of `formBL2 ψ` in its right `H¹₀` argument. -/
theorem formBL2_add_right (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v₁ v₂ : TauCeti.W1p0 volume Ω 2) :
    formBL2 ψ w (v₁ + v₂) = formBL2 ψ w v₁ + formBL2 ψ w v₂ := by
  have h1 : Integrable (fun x ↦ w x * ⟪gradWkp ψ x,
      TauCeti.W1p.gradient (v₁ : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp w).integrable_mul (memLp_inner_gradWkp ψ v₁)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have h2 : Integrable (fun x ↦ w x * ⟪gradWkp ψ x,
      TauCeti.W1p.gradient (v₂ : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp w).integrable_mul (memLp_inner_gradWkp ψ v₂)).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [formBL2_def]
  rw [← integral_add h1 h2]
  have hgrad : TauCeti.W1p.gradient ((v₁ + v₂ : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) =
      TauCeti.W1p.gradient (v₁ : TauCeti.W1p volume Ω 2) +
      TauCeti.W1p.gradient (v₂ : TauCeti.W1p volume Ω 2) := by
    rw [Submodule.coe_add, TauCeti.W1p.gradient_add]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient (v₁ : TauCeti.W1p volume Ω 2))
    (TauCeti.W1p.gradient (v₂ : TauCeti.W1p volume Ω 2))] with x hx
  rw [hgrad, hx, Pi.add_apply, inner_add_right, mul_add]

/-- Scalar homogeneity of `formBL2 ψ` in its right `H¹₀` argument. -/
theorem formBL2_smul_right (ψ : TauCeti.Wkp volume Ω ⊤ 2) (c : ℝ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    formBL2 ψ w (c • v) = c * formBL2 ψ w v := by
  simp only [formBL2_def, ← integral_const_mul]
  have hgrad : TauCeti.W1p.gradient ((c • v : TauCeti.W1p0 volume Ω 2) :
      TauCeti.W1p volume Ω 2) =
      c • TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) := by
    rw [Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2))] with x hx
  rw [hgrad, hx, Pi.smul_apply, real_inner_smul_right]
  ring

/-- The drift form `b : L²(Ω) × H¹₀(Ω) → ℝ` bundled as a continuous bilinear map. -/
def formBL2L (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun v ↦ formBL2 ψ w v
          map_add' := fun v₁ v₂ ↦ formBL2_add_right ψ w v₁ v₂
          map_smul' := fun c v ↦ by simpa using formBL2_smul_right ψ c w v }
      map_add' := fun w₁ w₂ ↦ by ext v; exact formBL2_add_left ψ w₁ w₂ v
      map_smul' := fun c w ↦ by ext v; simpa using formBL2_smul_left ψ c w v }
    ‖gradWkp ψ‖
    fun w v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      exact (abs_formBL2_le ψ w v).trans
        (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le _ |>.trans_eq rfl)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))

@[simp]
theorem formBL2L_apply (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : TauCeti.W1p0 volume Ω 2) :
    formBL2L ψ w v = formBL2 ψ w v := rfl

/-- The drift form `b` on `H¹₀(Ω) × H¹₀(Ω)` bundled as a continuous bilinear map. -/
def formBL (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  (formBL2L ψ).bilinearComp TauCeti.W1p0.valueL (ContinuousLinearMap.id ℝ _)

@[simp]
theorem formBL_apply (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p0 volume Ω 2) :
    formBL ψ w v = formB ψ w v := by
  simp [formBL, formB, TauCeti.W1p0.valueL_apply]

/-- Boundedness of `MemLp (energyIntegrand 1 (-clampedGradWkp) clampedNegLaplacianWkp) ⊤`
required by `TauCeti.PDE.energyFormH1L0`. -/
theorem memLp_driftDiffusionIntegrand (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ)
      (-clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds zero_le_one
    aestronglyMeasurable_const
    ((Lp.aestronglyMeasurable (gradWkp ψ)).congr (clampedGradWkp_ae_eq ψ).symm).neg
    ((memLp_laplacianWkp ψ).aestronglyMeasurable.neg.congr (clampedNegLaplacianWkp_ae_eq ψ).symm)
      (fun _ _ η ξ ↦ by
        have h1 : |dotProduct η ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec ξ)| =
            |⟪(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)),
              (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))⟫_ℝ| := by
          simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
        rw [h1]
        exact (abs_real_inner_le_norm (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))).trans_eq (by rw [one_mul, mul_comm]))
    (fun x _ ↦ by simpa only [norm_neg] using norm_clampedGradWkp_le ψ x)
    (fun x _ ↦ norm_clampedNegLaplacianWkp_le ψ x)

/-- Product of two compactly supported smooth test functions on `Ω` is a test function on `Ω`. -/
private def mulTestFunction (φ η : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) where
  toFun x := φ x * η x
  contDiff' := φ.contDiff.mul η.contDiff
  hasCompactSupport' := φ.hasCompactSupport.mul_right
  tsupport_subset' :=
    (tsupport_mul_subset_left (f := (φ : EuclideanSpace ℝ (Fin d) → ℝ))
      (g := (η : EuclideanSpace ℝ (Fin d) → ℝ))).trans φ.tsupport_subset

/-- Integration by parts for `formB` on test functions `φ, η ∈ C_c^∞(Ω)`. -/
private theorem formB_testFunction (ψ : TauCeti.Wkp volume Ω ⊤ 2) (φ η : 𝓓(Ω, ℝ)) :
    ∫ x in Ω, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η) x⟫_ℝ =
      - ∫ x in Ω, (⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ +
          laplacianWkp ψ x * φ x) * η x := by
  let χ : 𝓓(Ω, ℝ) := mulTestFunction φ η
  have hweak := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (mu := volume) (Omega := Ω)
    (p := ⊤) 0 ψ
  rw [TauCeti.Wkp.iteratedGradient_zero] at hweak
  have hibp := TauCeti.HasWeakFDerivOn.integral_inner_gradient_eq_neg_integral_smul_trace
    hweak χ
  change ∫ x, ⟪∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x, gradWkp ψ x⟫_ℝ =
      - ∫ x, (χ : EuclideanSpace ℝ (Fin d) → ℝ) x • laplacianWkp ψ x at hibp
  have hgrad_χ : ∀ x, ∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x =
      (φ x) • ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x +
      (η x) • ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := fun x ↦ by
    have h1 : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      (φ.contDiff.differentiable (by simp)) x
    have h2 : DifferentiableAt ℝ (η : EuclideanSpace ℝ (Fin d) → ℝ) x :=
      (η.contDiff.differentiable (by simp)) x
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (fderiv ℝ (fun y ↦ φ y * η y) x) = _
    rw [fderiv_fun_mul h1 h2, map_add, map_smul, map_smul]
    rfl
  have hout₁ : ∫ x, ⟪∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x, gradWkp ψ x⟫_ℝ =
      ∫ x in Ω, ⟪∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x, gradWkp ψ x⟫_ℝ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦ hx (χ.tsupport_subset h)
    have hfd0 : ∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
    simp [hfd0]
  have hout₂ : ∫ x, (χ : EuclideanSpace ℝ (Fin d) → ℝ) x • laplacianWkp ψ x =
      ∫ x in Ω, (χ : EuclideanSpace ℝ (Fin d) → ℝ) x * laplacianWkp ψ x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin d) → ℝ) := fun h ↦ hx (χ.tsupport_subset h)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hout₁, hout₂] at hibp
  have hmem_g := Lp.memLp (gradWkp ψ)
  have hmem_lap := memLp_laplacianWkp ψ
  have hmem_φ : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).restrict _
  have hmem_η : MemLp (η : EuclideanSpace ℝ (Fin d) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (η.contDiff.continuous.memLp_of_hasCompactSupport η.hasCompactSupport).restrict _
  have hmem_dφ : MemLp (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      ((φ.hasCompactSupport.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ _).symm)
        (by simp))).restrict _
  have hmem_dη : MemLp (∇ (η : EuclideanSpace ℝ (Fin d) → ℝ)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((η.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      ((η.hasCompactSupport.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ _).symm)
        (by simp))).restrict _
  have hi_g_dη : MemLp (fun x ↦ ⟪gradWkp ψ x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bilin (inner ℝ) 1 hmem_g hmem_dη continuous_inner
      (Filter.Eventually.of_forall fun x ↦ by
        rw [one_mul]; exact nnNorm_inner_le_nnNorm _ _)
  have hi_g_dφ : MemLp (fun x ↦ ⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bilin (inner ℝ) 1 hmem_g hmem_dφ continuous_inner
      (Filter.Eventually.of_forall fun x ↦ by
        rw [one_mul]; exact nnNorm_inner_le_nnNorm _ _)
  have hi1 : Integrable (fun x ↦ φ x * ⟪gradWkp ψ x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hmem_φ.integrable_mul hi_g_dη
  have hi2 : Integrable (fun x ↦ ⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * η x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hi_g_dφ.integrable_mul hmem_η
  have hi3 : Integrable (fun x ↦ (laplacianWkp ψ x * φ x) * η x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((hmem_lap.fun_mul (r := 2) hmem_φ).integrable_mul hmem_η).congr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hlhs_eq : ∫ x in Ω, ⟪∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x, gradWkp ψ x⟫_ℝ =
      (∫ x in Ω, φ x * ⟪gradWkp ψ x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) +
      ∫ x in Ω, ⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * η x := by
    calc ∫ x in Ω, ⟪∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x, gradWkp ψ x⟫_ℝ
        = ∫ x in Ω, (φ x * ⟪gradWkp ψ x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ +
            ⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * η x) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [hgrad_χ x, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (∇ (η : _ → ℝ) x), real_inner_comm (∇ (φ : _ → ℝ) x)]
          ring
      _ = _ := integral_add hi1 hi2
  have hform_eq : ∫ x in Ω, TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η) x⟫_ℝ =
      ∫ x in Ω, φ x * ⟪gradWkp ψ x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ,
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 η] with x hxφ hxdη
    rw [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.gradient_ofTestFunctionₗ, hxφ, hxdη]
  have hrhs_eq : ∫ x in Ω, (χ : EuclideanSpace ℝ (Fin d) → ℝ) x * laplacianWkp ψ x =
      ∫ x in Ω, (laplacianWkp ψ x * φ x) * η x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change (φ x * η x) * laplacianWkp ψ x = (laplacianWkp ψ x * φ x) * η x
    ring
  have hsum : ∫ x in Ω, (⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ +
        laplacianWkp ψ x * φ x) * η x =
      (∫ x in Ω, ⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * η x) +
      ∫ x in Ω, (laplacianWkp ψ x * φ x) * η x := by
    simp_rw [add_mul]
    exact integral_add hi2 hi3
  rw [hform_eq, hsum]
  have hibp' :
      (∫ x in Ω, φ x * ⟪gradWkp ψ x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) +
        (∫ x in Ω, ⟪gradWkp ψ x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ * η x) =
      - ∫ x in Ω, (laplacianWkp ψ x * φ x) * η x := by
    calc _ = ∫ x in Ω, ⟪∇ (χ : EuclideanSpace ℝ (Fin d) → ℝ) x, gradWkp ψ x⟫_ℝ := hlhs_eq.symm
      _ = - ∫ x in Ω, (χ : EuclideanSpace ℝ (Fin d) → ℝ) x * laplacianWkp ψ x := hibp
      _ = - ∫ x in Ω, (laplacianWkp ψ x * φ x) * η x := by rw [hrhs_eq]
  linarith

end IBPBridge

section W1pBridge

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma memLp_energyIntegrand_zero_drift (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) x)
      (-clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  TauCeti.PDE.memLp_energyIntegrand_of_bounds le_rfl
    aestronglyMeasurable_const
    ((Lp.aestronglyMeasurable (gradWkp ψ)).congr (clampedGradWkp_ae_eq ψ).symm).neg
    ((memLp_laplacianWkp ψ).aestronglyMeasurable.neg.congr (clampedNegLaplacianWkp_ae_eq ψ).symm)
    (fun _ _ η ξ ↦ by simp)
    (fun x _ ↦ by simpa only [norm_neg] using norm_clampedGradWkp_le ψ x)
    (fun x _ ↦ norm_clampedNegLaplacianWkp_le ψ x)

private lemma memLp_inner_gradWkp_W1p (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (v : TauCeti.W1p volume Ω 2) :
    MemLp (fun x ↦ ⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  MemLp.of_bilin (inner ℝ) 1 (Lp.memLp (gradWkp ψ))
    (Lp.memLp (TauCeti.W1p.gradient v)) continuous_inner
    (Filter.Eventually.of_forall fun _ ↦ by rw [one_mul]; exact nnNorm_inner_le_nnNorm _ _)

private def formBW1p (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p volume Ω 2) : ℝ :=
  ∫ x in Ω, TauCeti.W1p.value w x * ⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ

private lemma abs_formBW1p_le (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p volume Ω 2) :
    |formBW1p ψ w v| ≤ ‖gradWkp ψ‖ * ‖w‖ * ‖v‖ := by
  have hmem_gv := Lp.memLp (TauCeti.W1p.gradient v)
  have hmem_w := Lp.memLp (TauCeti.W1p.value w)
  have hint_prod : Integrable (fun x ↦ |TauCeti.W1p.value w x| * ‖TauCeti.W1p.gradient v x‖)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (hmem_w.norm.integrable_mul hmem_gv.norm).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs])
  have hle_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖TauCeti.W1p.value w x * ⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ‖ ≤
        ‖gradWkp ψ‖ * (|TauCeti.W1p.value w x| * ‖TauCeti.W1p.gradient v x‖) := by
    filter_upwards [ae_norm_le_lpNorm (gradWkp ψ)] with x hxg
    rw [Real.norm_eq_abs, abs_mul]
    have hcs : |⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ| ≤
        ‖gradWkp ψ‖ * ‖TauCeti.W1p.gradient v x‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxg (norm_nonneg _))
    calc |TauCeti.W1p.value w x| * |⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ|
        ≤ |TauCeti.W1p.value w x| * (‖gradWkp ψ‖ * ‖TauCeti.W1p.gradient v x‖) :=
          mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
      _ = ‖gradWkp ψ‖ * (|TauCeti.W1p.value w x| * ‖TauCeti.W1p.gradient v x‖) := by ring
  have h1 : |formBW1p ψ w v| ≤
      ‖gradWkp ψ‖ * ∫ x in Ω, |TauCeti.W1p.value w x| * ‖TauCeti.W1p.gradient v x‖ := by
    rw [formBW1p, ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint_prod.const_mul _) hle_ae
  have hcs_L2 : ∫ x in Ω, |TauCeti.W1p.value w x| * ‖TauCeti.W1p.gradient v x‖ ≤
      ‖TauCeti.W1p.value w‖ * ‖TauCeti.W1p.gradient v‖ := by
    have hmw : MemLp (TauCeti.W1p.value w : EuclideanSpace ℝ (Fin d) → ℝ) (ENNReal.ofReal 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hmem_w
    have hmgv : MemLp (fun x ↦ ‖TauCeti.W1p.gradient v x‖)
        (ENNReal.ofReal 2) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
      simpa only [ENNReal.ofReal_ofNat] using hmem_gv.norm
    have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hmw hmgv
    have hl : ∫ x in Ω, ‖TauCeti.W1p.value w x‖ * ‖‖TauCeti.W1p.gradient v x‖‖ =
        ∫ x in Ω, |TauCeti.W1p.value w x| * ‖TauCeti.W1p.gradient v x‖ := by
      simp_rw [norm_norm, Real.norm_eq_abs]
    have hr : (∫ x in Ω, ‖‖TauCeti.W1p.gradient v x‖‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ‖TauCeti.W1p.gradient v‖ := by
      simpa only [norm_norm] using integral_norm_rpow_two_one_half (TauCeti.W1p.gradient v)
    rw [hl, integral_norm_rpow_two_one_half (TauCeti.W1p.value w), hr] at hmul
    exact hmul
  calc |formBW1p ψ w v|
      ≤ ‖gradWkp ψ‖ * (‖TauCeti.W1p.value w‖ * ‖TauCeti.W1p.gradient v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left hcs_L2 (norm_nonneg _))
    _ ≤ ‖gradWkp ψ‖ * (‖w‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact mul_le_mul (TauCeti.W1p.norm_value_le w) (TauCeti.W1p.norm_gradient_le v)
          (norm_nonneg _) (norm_nonneg _)
    _ = ‖gradWkp ψ‖ * ‖w‖ * ‖v‖ := (mul_assoc _ _ _).symm

private def formBW1pL (ψ : TauCeti.Wkp volume Ω ⊤ 2) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun w ↦
        { toFun := fun v ↦ formBW1p ψ w v
          map_add' := fun v₁ v₂ ↦ by
            have h1 : Integrable (fun x ↦ TauCeti.W1p.value w x *
                ⟪gradWkp ψ x, TauCeti.W1p.gradient v₁ x⟫_ℝ)
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
              ((Lp.memLp (TauCeti.W1p.value w)).integrable_mul
                (memLp_inner_gradWkp_W1p ψ v₁)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
            have h2 : Integrable (fun x ↦ TauCeti.W1p.value w x *
                ⟪gradWkp ψ x, TauCeti.W1p.gradient v₂ x⟫_ℝ)
                (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
              ((Lp.memLp (TauCeti.W1p.value w)).integrable_mul
                (memLp_inner_gradWkp_W1p ψ v₂)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
            simp only [formBW1p, TauCeti.W1p.gradient_add]
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient v₁)
              (TauCeti.W1p.gradient v₂)] with x hx
            rw [hx, Pi.add_apply, inner_add_right, mul_add]
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, formBW1p, smul_eq_mul, ← integral_const_mul]
            have hgrad : TauCeti.W1p.gradient (c • v) = c • TauCeti.W1p.gradient v := by
              rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.gradient v)] with x hx
            rw [hgrad, hx, Pi.smul_apply, real_inner_smul_right]
            ring }
      map_add' := fun w₁ w₂ ↦ by
        ext v
        have h1 : Integrable (fun x ↦ TauCeti.W1p.value w₁ x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
          ((Lp.memLp (TauCeti.W1p.value w₁)).integrable_mul
            (memLp_inner_gradWkp_W1p ψ v)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have h2 : Integrable (fun x ↦ TauCeti.W1p.value w₂ x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient v x⟫_ℝ)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
          ((Lp.memLp (TauCeti.W1p.value w₂)).integrable_mul
            (memLp_inner_gradWkp_W1p ψ v)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
        have hval : TauCeti.W1p.value (w₁ + w₂) =
            TauCeti.W1p.value w₁ + TauCeti.W1p.value w₂ := by
          rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply]
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, formBW1p]
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (TauCeti.W1p.value w₁) (TauCeti.W1p.value w₂)] with x hx
        rw [hval, hx, Pi.add_apply, add_mul]
      map_smul' := fun c w ↦ by
        ext v
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, formBW1p, ← integral_const_mul]
        have hval : TauCeti.W1p.value (c • w) = c • TauCeti.W1p.value w := by
          rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value w)] with x hx
        rw [hval, hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ‖gradWkp ψ‖
    (fun w v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
      exact abs_formBW1p_le ψ w v)

private lemma formBW1pL_apply (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p volume Ω 2) :
    formBW1pL ψ w v = formBW1p ψ w v := rfl

private theorem formBW1pL_testFunction_eq_energyFormH1 (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (hcoeff0 : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) x)
      (-clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (φ η : 𝓓(Ω, ℝ)) :
    formBW1pL ψ (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η) =
      TauCeti.PDE.energyFormH1L hcoeff0 (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ)
        (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η) := by
  rw [formBW1pL_apply, formBW1p, formB_testFunction ψ φ η, TauCeti.PDE.energyFormH1L_apply,
    TauCeti.PDE.energyFormH1_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [clampedGradWkp_ae_eq ψ, clampedNegLaplacianWkp_ae_eq ψ,
    TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ,
    TauCeti.testFunctionLp_apply_ae (mu := volume) 2 η,
    TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hg hlap hxφ hxη hxdφ
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, TauCeti.W1p.value_ofTestFunctionₗ,
    TauCeti.W1p.gradient_ofTestFunctionₗ, hxφ, hxη, hxdφ, hg, hlap, zero_add]
  rw [inner_neg_left, real_inner_comm (∇ (φ : _ → ℝ) x)]
  ring

/-- The drift bilinear form matches
`TauCeti.PDE.energyFormH1 0 (-clampedGradWkp) clampedNegLaplacianWkp` on `H¹₀(Ω) × H¹₀(Ω)`. -/
theorem formB_eq_energyFormH1 (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w v : TauCeti.W1p0 volume Ω 2) :
    formB ψ w v = TauCeti.PDE.energyFormH1 (0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (fun x ↦ -clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ)
      (w : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) := by
  have hcoeff0 := memLp_energyIntegrand_zero_drift ψ
  have hfirst : ∀ η : 𝓓(Ω, ℝ),
      formBW1pL ψ (w : TauCeti.W1p volume Ω 2) (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η) =
        TauCeti.PDE.energyFormH1L hcoeff0 (w : TauCeti.W1p volume Ω 2)
          (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η) := by
    intro η
    let vη := TauCeti.W1p.ofTestFunctionₗ volume Ω 2 η
    have hcl : IsClosed {z : TauCeti.W1p volume Ω 2 |
        formBW1pL ψ z vη = TauCeti.PDE.energyFormH1L hcoeff0 z vη} :=
      isClosed_eq ((formBW1pL ψ).flip vη).continuous
        ((TauCeti.PDE.energyFormH1L hcoeff0).flip vη).continuous
    exact TauCeti.w1p0Submodule_subset_of_isClosed hcl
      (fun φ ↦ formBW1pL_testFunction_eq_energyFormH1 ψ hcoeff0 φ η) w.2
  have hcl2 : IsClosed {z : TauCeti.W1p volume Ω 2 |
      formBW1pL ψ (w : TauCeti.W1p volume Ω 2) z =
        TauCeti.PDE.energyFormH1L hcoeff0 (w : TauCeti.W1p volume Ω 2) z} :=
    isClosed_eq (formBW1pL ψ (w : TauCeti.W1p volume Ω 2)).continuous
      (TauCeti.PDE.energyFormH1L hcoeff0 (w : TauCeti.W1p volume Ω 2)).continuous
  have hfinal := TauCeti.w1p0Submodule_subset_of_isClosed hcl2 hfirst v.2
  rw [formB_def]
  simpa only [Set.mem_ofPred_eq, formBW1pL_apply, formBW1p,
    TauCeti.PDE.energyFormH1L_apply] using hfinal

end W1pBridge

section IBPBridge

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Total bilinear form `a(w, v) + b(w, v)` equals
`TauCeti.PDE.energyFormH1 1 (-clampedGradWkp ψ) (clampedNegLaplacianWkp ψ)`. -/
theorem formA_add_formB_eq_energyFormH1 (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    (w v : TauCeti.W1p0 volume Ω 2) :
    formA w v + formB ψ w v =
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun x ↦ -clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ)
        (w : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) := by
  rw [formA_eq_energyFormH1, formB_eq_energyFormH1, TauCeti.PDE.energyFormH1_def,
    TauCeti.PDE.energyFormH1_def, TauCeti.PDE.energyFormH1_def]
  have hcoeff1 : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x)
      ((0 : EuclideanSpace ℝ (Fin d) → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    TauCeti.PDE.memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) zero_le_one
      aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ _ η ξ ↦ by
        have h1 : |dotProduct η ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec ξ)| =
            |⟪(WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)),
              (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))⟫_ℝ| := by
          simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply]
        rw [h1]
        exact (abs_real_inner_le_norm (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 η : EuclideanSpace ℝ (Fin d))).trans_eq (by rw [one_mul, mul_comm]))
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hcoeff0 : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand
      ((0 : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) x)
      (-clampedGradWkp ψ x) (clampedNegLaplacianWkp ψ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    refine TauCeti.PDE.memLp_energyIntegrand_of_bounds le_rfl
      aestronglyMeasurable_const
      ((Lp.aestronglyMeasurable (gradWkp ψ)).congr (clampedGradWkp_ae_eq ψ).symm).neg
      ((memLp_laplacianWkp ψ).aestronglyMeasurable.neg.congr (clampedNegLaplacianWkp_ae_eq ψ).symm)
      (fun _ _ η ξ ↦ by simp)
      (fun x _ ↦ by simpa only [norm_neg] using norm_clampedGradWkp_le ψ x)
      (fun x _ ↦ norm_clampedNegLaplacianWkp_le ψ x)
  rw [← integral_add
    (TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff1 _ _)
    (TauCeti.PDE.integrable_energyIntegrand_jetField hcoeff0 _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]
  ring

/-- `formB ψ w v` in explicit IBP integral form:
`b(w, v) = - ∫_Ω (⟪∇ψ, ∇w⟫ + (Δψ) w) v`. -/
theorem formB_eq_ibp (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w v : TauCeti.W1p0 volume Ω 2) :
    formB ψ w v = - ∫ x in Ω, (⟪gradWkp ψ x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ +
        laplacianWkp ψ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) *
      TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x := by
  rw [formB_eq_energyFormH1, TauCeti.PDE.energyFormH1_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [clampedGradWkp_ae_eq ψ, clampedNegLaplacianWkp_ae_eq ψ] with x hg hlap
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.matrixBilinearForm_apply, Pi.zero_apply, Matrix.zero_mulVec, dotProduct_zero,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply, hg, hlap, zero_add]
  rw [inner_neg_left]
  ring

/-- Diagonal identity `b(w, w) = - (1/2) ∫_Ω (Δψ) w²` for `w ∈ H¹₀(Ω)` and `ψ ∈ W^{2,∞}(Ω)`. -/
theorem formB_self (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : TauCeti.W1p0 volume Ω 2) :
    formB ψ w w = - (1 / 2 : ℝ) *
      ∫ x in Ω, laplacianWkp ψ x * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  have hibp := formB_eq_ibp ψ w w
  have hi_gw : Integrable
      (fun x ↦ TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x *
        ⟪gradWkp ψ x, TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2))).integrable_mul
      (memLp_inner_gradWkp ψ w)).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hi_lap : Integrable
      (fun x ↦ laplacianWkp ψ x * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hsq := ((memLp_laplacianWkp ψ).fun_mul (r := 2)
      (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)))).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)))
    refine hsq.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Pi.mul_apply]
    ring
  have hsplit : ∫ x in Ω, (⟪gradWkp ψ x,
        TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) x⟫_ℝ +
        laplacianWkp ψ x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) *
      TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x =
      formB ψ w w +
      ∫ x in Ω, laplacianWkp ψ x * (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 := by
    rw [formB_def, ← integral_add hi_gw hi_lap]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  rw [hsplit] at hibp
  linarith

/-- **Lemma `lem:Laplacian-sign` (Energy identity)**: for `w ∈ H¹₀(Ω)` and `ψ ∈ W^{2,∞}(Ω)`,
`a(w, w) + b(w, w) = ‖∇w‖²_{L²(Ω)} - (1/2) ⟨Δψ, w²⟩`. -/
theorem laplacian_sign (ψ : TauCeti.Wkp volume Ω ⊤ 2) (w : TauCeti.W1p0 volume Ω 2) :
    formA w w + formB ψ w w =
      ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ ^ 2 -
        (1 / 2 : ℝ) *
          ∫ x in Ω, laplacianWkp ψ x *
            (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) ^ 2 := by
  rw [formA_self, formB_self]
  ring

end IBPBridge

/-! ### Poincaré Inequality and `H¹₀(Ω) ↪ L⁶(Ω)` for `1 ≤ d ≤ 3` -/

section Embeddings

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Poincaré inequality on `H¹₀(Ω)`**: on any bounded open domain `Ω ⊂ ℝ^d` (`1 ≤ d`), there is
`C_P > 0` such that `‖w‖_{L²(Ω)} ≤ C_P ‖∇w‖_{L²(Ω)}` for all `w ∈ H¹₀(Ω)`. -/
theorem exists_poincare_const (hd : 1 ≤ d)
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ w : TauCeti.W1p0 volume Ω 2,
      ‖TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2)‖ ≤
        C_P * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
  have hR_pos : 0 < max R 1 := by positivity
  have hsub : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      Metric.ball 0 (max R 1) :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  refine ⟨2 * max R 1, by positivity, fun w ↦ ?_⟩
  exact TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hsub w.2

private def lineIso1D : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ ↦ t)
  invFun x := x 0
  left_inv t := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' t₁ t₂ := by ext i; simp
  map_smul' c t := by ext i; simp
  norm_map' t := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma eLpNorm_testFunction_L6_dim1
    {Ω : Opens (EuclideanSpace ℝ (Fin 1))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ φ : 𝓓(Ω, ℝ),
      eLpNorm (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 6 volume ≤
        C * eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℝ (Fin 1))
  set R₁ : ℝ := max R 1
  have hR₁_pos : 0 < R₁ := by positivity
  have hΩ_ball : (Ω : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.ball 0 R₁ :=
    hR.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hmp : MeasurePreserving lineIso1D volume volume := lineIso1D.measurePreserving
  let measΩ : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin 1)))
  have hC_pos : 0 < (Real.sqrt (2 * R₁) * (measΩ + 1) ^ (1 / 6 : ℝ)) + 1 := by positivity
  let C : ℝ≥0 := ⟨Real.sqrt (2 * R₁) * (measΩ + 1) ^ (1 / 6 : ℝ) + 1, hC_pos.le⟩
  refine ⟨C, hC_pos, fun φ ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ φ (lineIso1D t)
  have hg_c1 : ContDiff ℝ 1 g := (φ.contDiff.of_le (by simp)).comp lineIso1D.contDiff
  have hsupp_g : Function.support g ⊆ Set.Ioo (-R₁) R₁ := by
    intro t ht
    have ht_tsupp : lineIso1D t ∈ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
      subset_tsupport _ ht
    have hball : lineIso1D t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R₁ :=
      hΩ_ball (φ.tsupport_subset ht_tsupp)
    rw [Metric.mem_ball, dist_zero_right, lineIso1D.norm_map, Real.norm_eq_abs] at hball
    exact abs_lt.mp hball
  have hg_left : g (-R₁) = 0 := by
    by_contra hnz
    have := hsupp_g (Function.mem_support.mpr hnz)
    linarith [this.1]
  have hderiv_bound : ∀ t : ℝ, ‖deriv g t‖ ≤ ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (lineIso1D t)‖ := fun t ↦ by
    have hcomp : HasFDerivAt g
        ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t)).comp
          (lineIso1D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))) t :=
      ((φ.contDiff.differentiable (by simp)) (lineIso1D t)).hasFDerivAt.comp t
        lineIso1D.hasFDerivAt
    have hd : deriv g t = fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t)
        (lineIso1D 1) := by
      rw [hcomp.hasDerivAt.deriv]; rfl
    rw [hd]
    calc ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t) (lineIso1D 1)‖
        ≤ ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t)‖ * ‖lineIso1D 1‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t)‖ := by
          simp [lineIso1D.norm_map]
  have hgrad_int : ∫⁻ t in Set.Ioo (-R₁) R₁, ‖deriv g t‖ₑ ^ (2 : ℝ) ≤
      eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume ^ (2 : ℝ) := by
    have hle_lint : ∫⁻ t in Set.Ioo (-R₁) R₁, ‖deriv g t‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ t, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t)‖ₑ ^ (2 : ℝ) := by
      have h1 : ∫⁻ t in Set.Ioo (-R₁) R₁, ‖deriv g t‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ t in Set.Ioo (-R₁) R₁,
            ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (lineIso1D t)‖ₑ ^ (2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioo fun t _ ↦
          ENNReal.rpow_le_rpow (by
            rw [← ofReal_norm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hderiv_bound t)) (by norm_num)
      exact h1.trans (setLIntegral_le_lintegral _ _)
    refine hle_lint.trans ?_
    have hm : Measurable
        (fun x : EuclideanSpace ℝ (Fin 1) ↦
          ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) x‖ₑ ^ (2 : ℝ)) :=
      ((φ.contDiff.continuous_fderiv (by simp)).eNorm.measurable).pow_const _
    rw [hmp.lintegral_comp hm]
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := volume) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable)
    rw [he]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    exact le_rfl
  have hfin_grad : eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume < ⊤ :=
    ((φ.contDiff.continuous_fderiv (by simp)).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ)).eLpNorm_lt_top
  have hsup_pt : ∀ x : EuclideanSpace ℝ (Fin 1),
      |φ x| ≤ Real.sqrt (2 * R₁) *
        (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal := by
    intro x
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 1)))
    · set t : ℝ := x 0
      have hxt : lineIso1D t = x := lineIso1D.right_inv x
      have htb : |t| < R₁ := by
        have hball := hΩ_ball hx
        rw [Metric.mem_ball, dist_zero_right, ← hxt, lineIso1D.norm_map, Real.norm_eq_abs] at hball
        exact hball
      have ht_mem : t ∈ Set.Icc (-R₁) R₁ := abs_le.mp htb.le
      have hint_g : g t = ∫ s in (-R₁)..t, deriv g s := by
        have hftc := intervalIntegral.integral_deriv_eq_sub (a := -R₁) (b := t) (f := g)
          (fun s _ ↦ hg_c1.differentiable (by simp) s)
          ((hg_c1.continuous_deriv le_rfl).intervalIntegrable _ _)
        linarith [hg_left]
      have hcs : |g t| ≤ Real.sqrt (2 * R₁) *
          Real.sqrt (∫ s in (-R₁)..R₁, deriv g s ^ 2) := by
        have hle1 : |g t| ≤ ∫ s in (-R₁)..t, |deriv g s| := by
          rw [hint_g, ← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm ht_mem.1
        have hle2 : ∫ s in (-R₁)..t, |deriv g s| ≤ ∫ s in (-R₁)..R₁, |deriv g s| := by
          refine intervalIntegral.integral_mono_interval le_rfl ht_mem.1 ht_mem.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
          exact ((hg_c1.continuous_deriv le_rfl).abs.intervalIntegrable _ _)
        have hle3 : ∫ s in (-R₁)..R₁, |deriv g s| ≤
            Real.sqrt (2 * R₁) * Real.sqrt (∫ s in (-R₁)..R₁, deriv g s ^ 2) := by
          have hIcc : -R₁ ≤ R₁ := by linarith
          rw [intervalIntegral.integral_of_le hIcc, intervalIntegral.integral_of_le hIcc]
          have hmem_one : MemLp (fun _ : ℝ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
              (volume.restrict (Set.Ioc (-R₁) R₁)) :=
            memLp_const 1
          have hmem_dg : MemLp (deriv g) (ENNReal.ofReal 2)
              (volume.restrict (Set.Ioc (-R₁) R₁)) := by
            obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
              (hg_c1.continuous_deriv le_rfl).continuousOn
            have : IsFiniteMeasure (volume.restrict (Set.Ioc (-R₁) R₁)) :=
              ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
            rw [ENNReal.ofReal_ofNat]
            exact MemLp.of_bound (hg_c1.continuous_deriv le_rfl).aestronglyMeasurable B
              (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact hB s (Set.Ioc_subset_Icc_self hs))
          have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
            hmem_one hmem_dg
          have hl : ∫ s in Set.Ioc (-R₁) R₁, ‖(1 : ℝ)‖ * ‖deriv g s‖ =
              ∫ s in Set.Ioc (-R₁) R₁, |deriv g s| := by
            simp [Real.norm_eq_abs]
          rw [hl] at hmul
          refine hmul.trans_eq ?_
          have hleft : (∫ _s in Set.Ioc (-R₁) R₁, ‖(1 : ℝ)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
              Real.sqrt (2 * R₁) := by
            simp only [norm_one, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one,
              Real.volume_real_Ioc_of_le hIcc, Real.sqrt_eq_rpow]
            congr 1; ring
          have hright : (∫ s in Set.Ioc (-R₁) R₁, ‖deriv g s‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
              Real.sqrt (∫ s in Set.Ioc (-R₁) R₁, deriv g s ^ 2) := by
            simp [Real.norm_eq_abs, sq_abs, Real.sqrt_eq_rpow]
          rw [hleft, hright]
        exact (hle1.trans hle2).trans hle3
      have hsq_le : ∫ s in (-R₁)..R₁, deriv g s ^ 2 ≤
          (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal ^ 2 := by
        have hIcc : -R₁ ≤ R₁ := by linarith
        rw [intervalIntegral.integral_of_le hIcc, integral_Ioc_eq_integral_Ioo]
        have hdg_cont := hg_c1.continuous_deriv le_rfl
        have hint_dg : IntegrableOn (fun s ↦ deriv g s ^ 2) (Set.Ioo (-R₁) R₁) volume :=
          ((hdg_cont.pow 2).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
        have hnn : ∀ s : ℝ, 0 ≤ deriv g s ^ 2 := fun _ ↦ sq_nonneg _
        rw [← ENNReal.toReal_ofReal (integral_nonneg fun s ↦ hnn s)]
        have hof := ofReal_integral_eq_lintegral_ofReal hint_dg (Filter.Eventually.of_forall hnn)
        have hlint_eq : ∫⁻ s in Set.Ioo (-R₁) R₁, ENNReal.ofReal (deriv g s ^ 2) =
            ∫⁻ s in Set.Ioo (-R₁) R₁, ‖deriv g s‖ₑ ^ (2 : ℝ) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← sq_abs (deriv g s),
            ← ENNReal.ofReal_pow (abs_nonneg _)]
        rw [hof, hlint_eq]
        refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) ?_
        refine hgrad_int.trans ?_
        set n := (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal
        have hn_eq : eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume =
            ENNReal.ofReal n := (ENNReal.ofReal_toReal hfin_grad.ne).symm
        rw [hn_eq, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      have hsqrt_le : Real.sqrt (∫ s in (-R₁)..R₁, deriv g s ^ 2) ≤
          (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal :=
        Real.sqrt_le_iff.mpr ⟨ENNReal.toReal_nonneg, hsq_le⟩
      have hgx : φ x = g t := by rw [← hxt]
      rw [hgx]
      exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
    · have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin 1) → ℝ) :=
        fun h ↦ hx (φ.tsupport_subset h)
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hL6_bound : eLpNorm (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 6 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * R₁) * measΩ ^ (1 / 6 : ℝ)) *
        eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume := by
    have hsup_eq : eLpNorm (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 6 volume =
        eLpNorm (φ : EuclideanSpace ℝ (Fin 1) → ℝ) 6 (volume.restrict Ω) :=
      (eLpNorm_restrict_eq_of_support_subset φ.contDiff.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans φ.tsupport_subset)).symm
    rw [hsup_eq]
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) :=
      isFiniteMeasure_restrict_of_isBounded hbdd
    have htop := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict Ω)
      (f := (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) (p := 6) (q := ⊤) le_top
      φ.contDiff.continuous.aestronglyMeasurable
    simp only [ENNReal.toReal_top, div_zero, sub_zero, ENNReal.toReal_ofNat] at htop
    have htop_le : eLpNorm (φ : EuclideanSpace ℝ (Fin 1) → ℝ) ⊤ (volume.restrict Ω) ≤
        ENNReal.ofReal (Real.sqrt (2 * R₁) *
          (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal) := by
      rw [eLpNorm_exponent_top φ.contDiff.continuous.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
      simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hsup_pt x)
    refine htop.trans ?_
    have hmeas : ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))) univ) ^ (1 / (6 : ℝ)) =
        ENNReal.ofReal (measΩ ^ (1 / 6 : ℝ)) := by
      rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hbdd.measure_lt_top.ne,
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)]
      rfl
    rw [hmeas]
    refine (mul_le_mul_of_nonneg_right htop_le zero_le).trans_eq ?_
    have hmul_pos : 0 ≤ Real.sqrt (2 * R₁) * measΩ ^ (1 / 6 : ℝ) := by positivity
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg),
      show Real.sqrt (2 * R₁) *
          (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal *
          measΩ ^ (1 / 6 : ℝ) =
        (Real.sqrt (2 * R₁) * measΩ ^ (1 / 6 : ℝ)) *
          (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 1) → ℝ)) 2 volume).toReal by ring,
      ENNReal.ofReal_mul hmul_pos, ENNReal.ofReal_toReal hfin_grad.ne]
  rw [← ENNReal.ofReal_coe_nnreal]
  refine hL6_bound.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
  have hmeas_le : measΩ ^ (1 / 6 : ℝ) ≤ (measΩ + 1) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow ENNReal.toReal_nonneg (by linarith) (by norm_num)
  have h1 : Real.sqrt (2 * R₁) * measΩ ^ (1 / 6 : ℝ) ≤
      Real.sqrt (2 * R₁) * (measΩ + 1) ^ (1 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_left hmeas_le (Real.sqrt_nonneg _)
  exact h1.trans (le_add_of_nonneg_right zero_le_one)

private lemma eLpNorm_testFunction_L6_dim2
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ φ : 𝓓(Ω, ℝ),
      eLpNorm (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 6 volume ≤
        C * eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  let C_emb : ℝ≥0 :=
    SNormLESNormFDerivOfEqConst ℝ (E := EuclideanSpace ℝ (Fin 2)) volume (3 / 2 : ℝ)
  let measΩ : ℝ≥0 := (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toNNReal
  let C : ℝ≥0 := C_emb * (measΩ + 1) ^ (1 / 6 : ℝ) + 1
  refine ⟨C, by positivity, fun φ ↦ ?_⟩
  have hfin : (2 : ℕ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hsobolev : eLpNorm (φ : EuclideanSpace ℝ (Fin 2) → ℝ) 6 volume ≤
      C_emb * eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (3 / 2 : ℝ≥0∞) volume := by
    have hp1 : (1 : ℝ≥0) ≤ (3 / 2 : ℝ≥0) := by
      exact_mod_cast (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hhn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
    have hreal : ((6 : ℝ≥0) : ℝ)⁻¹ = ((3 / 2 : ℝ≥0) : ℝ)⁻¹ -
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ)⁻¹ := by
      rw [← hfin]; norm_num
    simpa [C_emb] using eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) volume
      (φ.contDiff.of_le (by simp)) φ.hasCompactSupport hp1 hhn hreal
  have hsupp : Function.support (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset)
  have hcont_fd : Continuous (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    φ.contDiff.continuous_fderiv (by simp)
  have hrest32 : eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (3 / 2 : ℝ≥0∞) volume =
      eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (3 / 2 : ℝ≥0∞) (volume.restrict Ω) :=
    (eLpNorm_restrict_eq_of_support_subset hcont_fd.aestronglyMeasurable hsupp).symm
  have hrest2 : eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 (volume.restrict Ω) =
      eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume :=
    eLpNorm_restrict_eq_of_support_subset hcont_fd.aestronglyMeasurable hsupp
  have hcomp : eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (3 / 2 : ℝ≥0∞)
      (volume.restrict Ω) ≤
      eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 (volume.restrict Ω) *
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) univ) ^ (1 / 6 : ℝ) := by
    have hle32 : (3 / 2 : ℝ≥0∞) ≤ 2 := by
      rw [show (3 / 2 : ℝ≥0∞) = ((3 / 2 : ℝ≥0) : ℝ≥0∞) from by
          rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]; simp,
        show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl, ENNReal.coe_le_coe]
      exact_mod_cast (by norm_num : (3 / 2 : ℝ) ≤ 2)
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict Ω)
      (f := fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ))
      (p := 3 / 2) (q := 2) hle32 (by norm_num)
    have hexp : 1 / (3 / 2 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 6 : ℝ) := by
      rw [ENNReal.toReal_div]; norm_num
    rwa [hexp] at h
  have hmeas_le : (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) univ) ^ (1 / 6 : ℝ) ≤
      ((measΩ + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / 6 : ℝ) := by
    rw [Measure.restrict_apply_univ]
    gcongr
    rw [← ENNReal.coe_toNNReal hbdd.measure_lt_top.ne]
    exact ENNReal.coe_le_coe.mpr le_self_add
  refine hsobolev.trans ?_
  rw [hrest32]
  have h1 : (C_emb : ℝ≥0∞) *
      eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (3 / 2 : ℝ≥0∞) (volume.restrict Ω) ≤
      (C_emb : ℝ≥0∞) * (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume *
        ((measΩ + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / 6 : ℝ)) := by
    gcongr
    calc eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) (3 / 2 : ℝ≥0∞) (volume.restrict Ω)
        ≤ eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 (volume.restrict Ω) *
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))) univ) ^ (1 / 6 : ℝ) := hcomp
      _ ≤ eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume *
            ((measΩ + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / 6 : ℝ) := by
          rw [hrest2]; exact mul_le_mul_of_nonneg_left hmeas_le zero_le
  refine h1.trans ?_
  have hrhs_eq : (C_emb : ℝ≥0∞) *
      (eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume *
        ((measΩ + 1 : ℝ≥0) : ℝ≥0∞) ^ (1 / 6 : ℝ)) =
      ((C_emb * (measΩ + 1) ^ (1 / 6 : ℝ) : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 volume := by
    rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
    ring
  rw [hrhs_eq]
  exact mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr le_self_add) zero_le

private lemma memLp_and_toReal_le_of_eLpNorm_bound
    {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w : TauCeti.W1p0 volume Ω 2) {C : ℝ≥0}
    (he : eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) :
        EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
      (C : ℝ≥0∞) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ₑ) :
    MemLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
    (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
      (C : ℝ) * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := by
  refine ⟨lt_of_le_of_lt he (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top), ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (NNReal.coe_nonneg C) (norm_nonneg _)) ?_
  refine he.trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal, ofReal_norm]

/-- **Sobolev embedding `H¹₀(Ω) ↪ L⁶(Ω)` for `1 ≤ d ≤ 3`**: on any bounded open domain
`Ω ⊂ ℝ^d` (`1 ≤ d ≤ 3`), there exists `C_Sob > 0` such that every `w ∈ H¹₀(Ω)` belongs to `L⁶(Ω)`
and satisfies `(eLpNorm w 6 Ω).toReal ≤ C_Sob * ‖∇w‖_{L²(Ω)}`. -/
theorem exists_sobolevL6_const (hd₁ : 1 ≤ d) (hd₃ : d ≤ 3)
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C_Sob : ℝ, 0 < C_Sob ∧ ∀ w : TauCeti.W1p0 volume Ω 2,
      MemLp (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (eLpNorm (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) : EuclideanSpace ℝ (Fin d) → ℝ) 6
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).toReal ≤
        C_Sob * ‖TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2)‖ := by
  have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · obtain ⟨C, hC_pos, hC⟩ := eLpNorm_testFunction_L6_dim1 hbdd
    exact ⟨C, hC_pos, fun w ↦
      memLp_and_toReal_le_of_eLpNorm_bound w
        (TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction hC w.2)⟩
  · obtain ⟨C, hC_pos, hC⟩ := eLpNorm_testFunction_L6_dim2 hbdd
    exact ⟨C, hC_pos, fun w ↦
      memLp_and_toReal_le_of_eLpNorm_bound w
        (TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction hC w.2)⟩
  · let C : ℝ≥0 := SNormLESNormFDerivOfEqConst ℝ (E := EuclideanSpace ℝ (Fin 3)) volume (2 : ℝ) + 1
    refine ⟨C, by positivity, fun w ↦ ?_⟩
    have hexp : (6 : ℝ≥0∞)⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞)⁻¹ =
        (2 : ℝ≥0∞)⁻¹ := by
      rw [finrank_euclideanSpace_fin,
        show (6 : ℝ≥0∞) = ((6 : ℝ≥0) : ℝ≥0∞) from rfl,
        show ((3 : ℕ) : ℝ≥0∞) = ((3 : ℝ≥0) : ℝ≥0∞) from rfl,
        show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num),
        ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ENNReal.coe_inj]
      exact NNReal.coe_inj.mp (by push_cast; norm_num)
    have he0 := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient
      (by norm_num : (6 : ℝ≥0∞) ≠ ∞) hexp w.2
    refine memLp_and_toReal_le_of_eLpNorm_bound w
      (he0.trans (mul_le_mul_of_nonneg_right ?_ zero_le))
    simp [C]

end Embeddings

end Papers.arxiv_2410_05040

end
