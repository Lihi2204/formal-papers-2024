module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirasek, Martin Horak, Emma La Malfa
   Ribolla, Chiara Bonvissuto, "Shear-flexible geometrically exact beam element based on finite
   differences", arXiv:2410.04915 (v3), https://arxiv.org/abs/2410.04915v3, DOI:
   https://doi.org/10.1016/j.cma.2024.117671. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_04915.ZieglerFiniteDiff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Ziegler Consistent Implicit Linearization and Jacobi-Matrix Algorithm

Implicit-function differentiability of the Ziegler midpoint shear angle, exact algorithmic
differentiation of the consistent Jacobi-matrix shooting loop, and resolution of the midpoint
rotation-increment discrepancy in the printed shear-angle sensitivity under standard Lean axioms
for Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto, *Shear-flexible
geometrically exact beam element based on finite differences* (`arXiv:2410.04915v3`).

## Main declarations

* `Papers.arxiv_2410_04915.zieglerMidDNt`, `Papers.arxiv_2410_04915.zieglerMidDQs`,
  `Papers.arxiv_2410_04915.zieglerMidDLam`, `Papers.arxiv_2410_04915.zieglerDChi`,
  `Papers.arxiv_2410_04915.zieglerDChiPrinted`,
  `Papers.arxiv_2410_04915.ziegler_linearized_residual_eq_zero_iff`,
  `Papers.arxiv_2410_04915.zieglerDChi_of_hasDerivAt_root`,
  `Papers.arxiv_2410_04915.hasStrictFDerivAt_zieglerImplicitShearAngle`,
  `Papers.arxiv_2410_04915.hasDerivAt_zieglerImplicitShearAngle`.
* `Papers.arxiv_2410_04915.ZieglerFDTangentState`,
  `Papers.arxiv_2410_04915.zieglerFDTangentInit`,
  `Papers.arxiv_2410_04915.zieglerFDTangentStep`,
  `Papers.arxiv_2410_04915.zieglerFDTangentStepPrinted`,
  `Papers.arxiv_2410_04915.zieglerFDTangentLoop`,
  `Papers.arxiv_2410_04915.zieglerDiscreteForceJac`,
  `Papers.arxiv_2410_04915.zieglerDiscreteCoordJac`,
  `Papers.arxiv_2410_04915.hasDerivAt_zieglerFDLoop`,
  `Papers.arxiv_2410_04915.hasFDerivAt_zieglerDiscreteShootingMap`,
  `Papers.arxiv_2410_04915.zieglerFDTangentLoop_unit_seeds`,
  `Papers.arxiv_2410_04915.ziegler_erratum_2B_counterexample`.

## Source correspondence

* Section 3.4.3 (`\label{ee232}`–`\label{ee235}`, lines 1040–1116): consistent implicit
  linearization of `F = 0` and single-pass evaluation of the three columns of `G`, the third
  column of `G_r`, and the distributed-moment sensitivities `∂M_{pN} / ∂(f_a, φ_a)`.

## Formalization Notes

* **Section 3.4.3, lines 1072 and 1089 (`arXiv:2410.04915v3`)**: In the solved numerator for
  `dχ_{i-1/2}`, left-end `dφ_a` is printed in place of segment midpoint `dφ_{i-1/2}` (with end
  subscripts `dX_a, dZ_a` for `dX_{ab}, dZ_{ab}`). Substituting `\label{ee233}`–`\label{ee235}`
  into `\label{ee232}` gives `dφ_{i-1/2}` in the third numerator term; for columns of `G` where
  `dφ_a = 0` and `dM_{i-1} ≠ 0`, omitting `dφ_{i-1/2}` drops the coupling term
  `(λ_{i-1/2} Ñ_{i-1/2} - Q^{*2}_{i-1/2} / EA) dφ_{i-1/2}` (`ziegler_erratum_2B_counterexample`).
-/

public section
noncomputable section
namespace Papers.arxiv_2410_04915

open Filter Set Topology
open Real (cos sin sqrt)

/-! ### Consistent linearization of `F = 0`, Jacobi-matrix loop, and Erratum 2B -/

/-- Linearized midpoint normal-force increment
`dÑ = -c dX_{ab} + s dZ_{ab} - Q^* (dφ_h - dχ)`. -/
def zieglerMidDNt (PxTotal PzTotal φh χ dXab dZab dφh dχ : ℝ) : ℝ :=
  -cos (φh - χ) * dXab + sin (φh - χ) * dZab -
    zieglerMidFQ PxTotal PzTotal φh χ * (dφh - dχ)

theorem zieglerMidDNt_def (PxTotal PzTotal φh χ dXab dZab dφh dχ : ℝ) :
    zieglerMidDNt PxTotal PzTotal φh χ dXab dZab dφh dχ =
      -cos (φh - χ) * dXab + sin (φh - χ) * dZab -
        zieglerMidFQ PxTotal PzTotal φh χ * (dφh - dχ) := by rfl

/-- Linearized midpoint true-shear increment
`dQ^* = -s dX_{ab} - c dZ_{ab} + Ñ (dφ_h - dχ)`. -/
def zieglerMidDQs (PxTotal PzTotal φh χ dXab dZab dφh dχ : ℝ) : ℝ :=
  -sin (φh - χ) * dXab - cos (φh - χ) * dZab +
    zieglerMidFN PxTotal PzTotal φh χ * (dφh - dχ)

theorem zieglerMidDQs_def (PxTotal PzTotal φh χ dXab dZab dφh dχ : ℝ) :
    zieglerMidDQs PxTotal PzTotal φh χ dXab dZab dφh dχ =
      -sin (φh - χ) * dXab - cos (φh - χ) * dZab +
        zieglerMidFN PxTotal PzTotal φh χ * (dφh - dχ) := by rfl

/-- Linearized midpoint centerline-stretch increment `dλ = dÑ / EA`. -/
def zieglerMidDLam (S : SectionStiffness) (PxTotal PzTotal φh χ dXab dZab dφh dχ : ℝ) : ℝ :=
  zieglerMidDNt PxTotal PzTotal φh χ dXab dZab dφh dχ / S.axial

theorem zieglerMidDLam_def (S : SectionStiffness) (PxTotal PzTotal φh χ dXab dZab dφh dχ : ℝ) :
    zieglerMidDLam S PxTotal PzTotal φh χ dXab dZab dφh dχ =
      zieglerMidDNt PxTotal PzTotal φh χ dXab dZab dφh dχ / S.axial := by rfl

/-- Repaired midpoint shear-angle increment `dχ_{i-1/2}` obtained by solving `GA_s dχ - Q^* dλ -
λ dQ^* = 0` with current midpoint rotation increment `dφh = dφ_{i-1/2}` and force increments
`dX_{ab}, dZ_{ab}`. -/
def zieglerDChi (S : SectionStiffness) (PxTotal PzTotal φh χ dXab dZab dφh : ℝ) : ℝ :=
  let c := cos (φh - χ)
  let s := sin (φh - χ)
  let Nt := zieglerMidFN PxTotal PzTotal φh χ
  let Qs := zieglerMidFQ PxTotal PzTotal φh χ
  let lam := zieglerMidStretch S PxTotal PzTotal φh χ
  ((-c * Qs / S.axial - s * lam) * dXab + (s * Qs / S.axial - c * lam) * dZab +
    (lam * Nt - Qs ^ 2 / S.axial) * dφh) / zieglerMidFDeriv S PxTotal PzTotal φh χ

theorem zieglerDChi_def (S : SectionStiffness) (PxTotal PzTotal φh χ dXab dZab dφh : ℝ) :
    zieglerDChi S PxTotal PzTotal φh χ dXab dZab dφh =
      let c := cos (φh - χ)
      let s := sin (φh - χ)
      let Nt := zieglerMidFN PxTotal PzTotal φh χ
      let Qs := zieglerMidFQ PxTotal PzTotal φh χ
      let lam := zieglerMidStretch S PxTotal PzTotal φh χ
      ((-c * Qs / S.axial - s * lam) * dXab + (s * Qs / S.axial - c * lam) * dZab +
        (lam * Nt - Qs ^ 2 / S.axial) * dφh) / zieglerMidFDeriv S PxTotal PzTotal φh χ := by rfl

/-- Literal printed expression for `dχ_{i-1/2}` using left-end rotation increment `dφa = dφ_a`
in place of `dφ_{i-1/2}`. -/
def zieglerDChiPrinted (S : SectionStiffness) (PxTotal PzTotal φh χ dXab dZab dφa : ℝ) : ℝ :=
  zieglerDChi S PxTotal PzTotal φh χ dXab dZab dφa

theorem zieglerDChiPrinted_def (S : SectionStiffness)
    (PxTotal PzTotal φh χ dXab dZab dφa : ℝ) :
    zieglerDChiPrinted S PxTotal PzTotal φh χ dXab dZab dφa =
      zieglerDChi S PxTotal PzTotal φh χ dXab dZab dφa := by rfl

/-- Algebraic consistent-linearization equivalence: when `F'(χ) ≠ 0`,
`GA_s dχ - Q^* dλ - λ dQ^* = 0` holds if and only if
`dχ = zieglerDChi S PxTotal PzTotal φh χ dXab dZab dφh`. -/
theorem ziegler_linearized_residual_eq_zero_iff {S : SectionStiffness}
    {PxTotal PzTotal φh χ : ℝ} (hF' : zieglerMidFDeriv S PxTotal PzTotal φh χ ≠ 0)
    (dXab dZab dφh dχ : ℝ) :
    S.shear * dχ -
      zieglerMidFQ PxTotal PzTotal φh χ *
        zieglerMidDLam S PxTotal PzTotal φh χ dXab dZab dφh dχ -
      zieglerMidStretch S PxTotal PzTotal φh χ *
        zieglerMidDQs PxTotal PzTotal φh χ dXab dZab dφh dχ = 0 ↔
      dχ = zieglerDChi S PxTotal PzTotal φh χ dXab dZab dφh := by
  have halg : S.shear * dχ -
      zieglerMidFQ PxTotal PzTotal φh χ *
        zieglerMidDLam S PxTotal PzTotal φh χ dXab dZab dφh dχ -
      zieglerMidStretch S PxTotal PzTotal φh χ *
        zieglerMidDQs PxTotal PzTotal φh χ dXab dZab dφh dχ =
      zieglerMidFDeriv S PxTotal PzTotal φh χ * dχ -
        ((-cos (φh - χ) * zieglerMidFQ PxTotal PzTotal φh χ / S.axial -
            sin (φh - χ) * zieglerMidStretch S PxTotal PzTotal φh χ) * dXab +
          (sin (φh - χ) * zieglerMidFQ PxTotal PzTotal φh χ / S.axial -
            cos (φh - χ) * zieglerMidStretch S PxTotal PzTotal φh χ) * dZab +
          (zieglerMidStretch S PxTotal PzTotal φh χ * zieglerMidFN PxTotal PzTotal φh χ -
            zieglerMidFQ PxTotal PzTotal φh χ ^ 2 / S.axial) * dφh) := by
    rw [zieglerMidDLam_def, zieglerMidDNt_def, zieglerMidDQs_def, zieglerMidFDeriv_def,
      zieglerMidStretch_def]
    ring
  rw [halg, sub_eq_zero, zieglerDChi_def, eq_div_iff hF', mul_comm]

/-- Chain-rule derivative of `t ↦ zieglerMidF S (Px t) (Pz t) (φh t) (χ t)` along differentiable
parameter trajectories. -/
theorem hasDerivAt_zieglerMidF_curve (S : SectionStiffness)
    {Px Pz φh χ : ℝ → ℝ} {t0 dPx dPz dφh dχ : ℝ}
    (hPx : HasDerivAt Px dPx t0) (hPz : HasDerivAt Pz dPz t0)
    (hφh : HasDerivAt φh dφh t0) (hχ : HasDerivAt χ dχ t0) :
    HasDerivAt (fun t ↦ zieglerMidF S (Px t) (Pz t) (φh t) (χ t))
      (S.shear * dχ -
        zieglerMidFQ (Px t0) (Pz t0) (φh t0) (χ t0) *
          zieglerMidDLam S (Px t0) (Pz t0) (φh t0) (χ t0) dPx dPz dφh dχ -
        zieglerMidStretch S (Px t0) (Pz t0) (φh t0) (χ t0) *
          zieglerMidDQs (Px t0) (Pz t0) (φh t0) (χ t0) dPx dPz dφh dχ) t0 := by
  have hθ := hφh.fun_sub hχ
  have hc := (Real.hasDerivAt_cos (φh t0 - χ t0)).comp t0 hθ
  have hs := (Real.hasDerivAt_sin (φh t0 - χ t0)).comp t0 hθ
  have hdfN : HasDerivAt (fun t ↦ zieglerMidFN (Px t) (Pz t) (φh t) (χ t))
      (zieglerMidDNt (Px t0) (Pz t0) (φh t0) (χ t0) dPx dPz dφh dχ) t0 :=
    (((hPx.fun_neg.fun_mul hc).fun_add (hPz.fun_mul hs)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [zieglerMidFN_def])).congr_deriv
      (by simp only [Function.comp_apply, zieglerMidDNt_def, zieglerMidFQ_def]; ring)
  have hdfQ : HasDerivAt (fun t ↦ zieglerMidFQ (Px t) (Pz t) (φh t) (χ t))
      (zieglerMidDQs (Px t0) (Pz t0) (φh t0) (χ t0) dPx dPz dφh dχ) t0 :=
    (((hPx.fun_neg.fun_mul hs).fun_sub (hPz.fun_mul hc)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [zieglerMidFQ_def])).congr_deriv
      (by simp only [Function.comp_apply, zieglerMidDQs_def, zieglerMidFN_def]; ring)
  have hdlam : HasDerivAt (fun t ↦ 1 + zieglerMidFN (Px t) (Pz t) (φh t) (χ t) / S.axial)
      (zieglerMidDLam S (Px t0) (Pz t0) (φh t0) (χ t0) dPx dPz dφh dχ) t0 :=
    (hdfN.div_const S.axial).const_add 1
  exact (((hχ.const_mul S.shear).fun_sub (hdlam.fun_mul hdfQ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [zieglerMidF_def])).congr_deriv
    (by rw [zieglerMidStretch_def]; ring)

/-- Along any differentiable curve of inputs `(Px t, Pz t, φh t)` and differentiable root curve
`χ t` satisfying `zieglerMidF S (Px t) (Pz t) (φh t) (χ t) = 0` near `t0` with `F' ≠ 0`, the
derivative `dχ` equals the repaired formula `zieglerDChi`. -/
theorem zieglerDChi_of_hasDerivAt_root {S : SectionStiffness}
    {Px Pz φh χ : ℝ → ℝ} {t0 dPx dPz dφh dχ : ℝ}
    (hPx : HasDerivAt Px dPx t0) (hPz : HasDerivAt Pz dPz t0)
    (hφh : HasDerivAt φh dφh t0) (hχ : HasDerivAt χ dχ t0)
    (hroot : ∀ᶠ t in 𝓝 t0, zieglerMidF S (Px t) (Pz t) (φh t) (χ t) = 0)
    (hF' : zieglerMidFDeriv S (Px t0) (Pz t0) (φh t0) (χ t0) ≠ 0) :
    dχ = zieglerDChi S (Px t0) (Pz t0) (φh t0) (χ t0) dPx dPz dφh := by
  have hd0 : HasDerivAt (fun t ↦ zieglerMidF S (Px t) (Pz t) (φh t) (χ t)) 0 t0 :=
    (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hroot
  have heq := (hasDerivAt_zieglerMidF_curve S hPx hPz hφh hχ).unique hd0
  exact (ziegler_linearized_residual_eq_zero_iff hF' dPx dPz dφh dχ).mp heq

/-- Continuous linear map `(dφ, dP1, dP2) ↦ zieglerDChi S P1 P2 φ χ dP1 dP2 dφ` representing the
Fréchet derivative of `zieglerImplicitShearAngle S` at `(φ, P1, P2)`. -/
def zieglerImplicitShearFDeriv (S : SectionStiffness) (φ P1 P2 : ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let χ := zieglerImplicitShearAngle S φ P1 P2
  let c := cos (φ - χ)
  let s := sin (φ - χ)
  let Nt := zieglerMidFN P1 P2 φ χ
  let Qs := zieglerMidFQ P1 P2 φ χ
  let lam := zieglerMidStretch S P1 P2 φ χ
  let F' := zieglerMidFDeriv S P1 P2 φ χ
  let πφ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let πP1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let πP2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  (((lam * Nt - Qs ^ 2 / S.axial) / F') • πφ +
    ((-c * Qs / S.axial - s * lam) / F') • πP1 +
    ((s * Qs / S.axial - c * lam) / F') • πP2)

@[simp, grind =] theorem zieglerImplicitShearFDeriv_apply (S : SectionStiffness)
    (φ P1 P2 : ℝ) (dw : ℝ × ℝ × ℝ) :
    zieglerImplicitShearFDeriv S φ P1 P2 dw =
      zieglerDChi S P1 P2 φ (zieglerImplicitShearAngle S φ P1 P2) dw.2.1 dw.2.2 dw.1 := by
  simp only [zieglerImplicitShearFDeriv, zieglerDChi_def, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Strict Fréchet differentiability of `(φ, P1, P2) ↦ zieglerImplicitShearAngle S φ P1 P2` at
every point in the unique-solvability ball, proved via the Banach-space implicit function theorem
(`HasStrictFDerivAt.implicitFunctionOfProdDomain`). -/
theorem hasStrictFDerivAt_zieglerImplicitShearAngle {S : SectionStiffness} (hS : S.IsPositive)
    (φ0 P10 P20 : ℝ)
    (hF' : sqrt (P10 ^ 2 + P20 ^ 2) + (P10 ^ 2 + P20 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (P10 ^ 2 + P20 ^ 2) * (1 + sqrt (P10 ^ 2 + P20 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    HasStrictFDerivAt (fun w : ℝ × ℝ × ℝ ↦ zieglerImplicitShearAngle S w.1 w.2.1 w.2.2)
      (zieglerImplicitShearFDeriv S φ0 P10 P20) (φ0, P10, P20) := by
  set w0 : ℝ × ℝ × ℝ := (φ0, P10, P20)
  set χ0 := zieglerImplicitShearAngle S φ0 P10 P20
  set u : (ℝ × ℝ × ℝ) × ℝ := (w0, χ0)
  obtain ⟨hχ0_mem, hχ0_res⟩ := zieglerImplicitShearAngle_spec hS φ0 P10 P20 hF' hBnd
  have hF'pos : 0 < zieglerMidFDeriv S P10 P20 φ0 χ0 := zieglerMidFDeriv_pos hS φ0 χ0 hF'
  have hF'0 : zieglerMidFDeriv S P10 P20 φ0 χ0 ≠ 0 := hF'pos.ne'
  let πw := ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ
  let πφ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp πw
  let πP1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp πw)
  let πP2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp πw)
  let πχ := ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ
  have hθ : HasStrictFDerivAt (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ q.1.1 - q.2) (πφ - πχ) u :=
    πφ.hasStrictFDerivAt.sub πχ.hasStrictFDerivAt
  have hc := HasStrictDerivAt.comp_hasStrictFDerivAt (h₂ := cos) u
    (Real.hasStrictDerivAt_cos (φ0 - χ0)) hθ
  have hs := HasStrictDerivAt.comp_hasStrictFDerivAt (h₂ := sin) u
    (Real.hasStrictDerivAt_sin (φ0 - χ0)) hθ
  have hfN := (πP1.hasStrictFDerivAt.neg.smul hc).add (πP2.hasStrictFDerivAt.smul hs)
  have hfQ := (πP1.hasStrictFDerivAt.neg.smul hs).sub (πP2.hasStrictFDerivAt.smul hc)
  have hlam := (hasStrictFDerivAt_const (1 : ℝ) u).add (hfN.smul_const (1 / S.axial))
  have hF_raw := (πχ.hasStrictFDerivAt.smul_const S.shear).sub (hlam.smul hfQ)
  let c := cos (φ0 - χ0)
  let s := sin (φ0 - χ0)
  let Nt := zieglerMidFN P10 P20 φ0 χ0
  let Qs := zieglerMidFQ P10 P20 φ0 χ0
  let lam := zieglerMidStretch S P10 P20 φ0 χ0
  let F' := zieglerMidFDeriv S P10 P20 φ0 χ0
  let f'u : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
    F' • πχ - (lam * Nt - Qs ^ 2 / S.axial) • πφ -
      (-c * Qs / S.axial - s * lam) • πP1 -
      (s * Qs / S.axial - c * lam) • πP2
  have congr_strict {f₁ f₂ : (ℝ × ℝ × ℝ) × ℝ → ℝ} {f₁' f₂' : ((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ}
      (h : HasStrictFDerivAt f₁ f₁' u) (heq : ∀ q, f₁ q = f₂ q) (h' : f₁' = f₂') :
      HasStrictFDerivAt f₂ f₂' u := by
    subst h'; exact funext heq ▸ h
  have dfu : HasStrictFDerivAt
      (fun q : (ℝ × ℝ × ℝ) × ℝ ↦ zieglerMidF S q.1.2.1 q.1.2.2 q.1.1 q.2) f'u u :=
    congr_strict hF_raw
      (fun q ↦ by
        simp [zieglerMidF_def, zieglerMidFN_def, zieglerMidFQ_def, πw, πP1, πP2, πχ]; ring)
      (ContinuousLinearMap.ext fun q ↦ by
        simp [f'u, F', lam, Nt, Qs, c, s, u, w0, πw, πφ, πP1, πP2, πχ,
          zieglerMidFDeriv_def, zieglerMidStretch_def, zieglerMidFN_def, zieglerMidFQ_def]
        ring)
  have hinr : f'u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ =
      F' • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun r ↦ by simp [f'u, πw, πφ, πP1, πP2, πχ]
  have hf1 : (f'u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) ∘L
      (F'⁻¹ • ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    rw [hinr]
    refine ContinuousLinearMap.ext fun r ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hF'0, one_mul]
  have hf2 : (F'⁻¹ • ContinuousLinearMap.id ℝ ℝ) ∘L
      (f'u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) = ContinuousLinearMap.id ℝ ℝ := by
    rw [hinr]
    refine ContinuousLinearMap.ext fun r ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hF'0, one_mul]
  have if₂u := ContinuousLinearMap.IsInvertible.of_inverse hf1 hf2
  have hinv := ContinuousLinearMap.inverse_eq hf1 hf2
  have hψ_deriv := dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u
  have hfu0 : zieglerMidF S u.1.2.1 u.1.2.2 u.1.1 u.2 = 0 := by
    dsimp only [u, w0]; rwa [zieglerMidF_eq_zieglerShearResidual]
  have hres : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 w0,
      zieglerShearResidual S w.1 w.2.1 w.2.2 (dfu.implicitFunctionOfProdDomain if₂u w) = 0 := by
    filter_upwards [dfu.eventually_apply_implicitFunctionOfProdDomain if₂u] with w hw
    rw [← zieglerMidF_eq_zieglerShearResidual, hw, hfu0]
  have hmem : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 w0,
      dfu.implicitFunctionOfProdDomain if₂u w ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    (dfu.tendsto_implicitFunctionOfProdDomain if₂u).eventually
      (Ioo_mem_nhds hχ0_mem.1 hχ0_mem.2)
  have hcont_sq : Continuous (fun w : ℝ × ℝ × ℝ ↦ w.2.1 ^ 2 + w.2.2 ^ 2) :=
    ((continuous_fst.comp continuous_snd).pow 2).add ((continuous_snd.comp continuous_snd).pow 2)
  have hcont_R : Continuous (fun w : ℝ × ℝ × ℝ ↦ sqrt (w.2.1 ^ 2 + w.2.2 ^ 2)) :=
    Real.continuous_sqrt.comp hcont_sq
  have hbnd1 : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 w0,
      sqrt (w.2.1 ^ 2 + w.2.2 ^ 2) + (w.2.1 ^ 2 + w.2.2 ^ 2) / S.axial < S.shear :=
    (isOpen_lt (hcont_R.add (hcont_sq.div_const S.axial)) continuous_const).mem_nhds hF'
  have hbnd2 : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 w0,
      sqrt (w.2.1 ^ 2 + w.2.2 ^ 2) * (1 + sqrt (w.2.1 ^ 2 + w.2.2 ^ 2) / S.axial) <
        S.shear * (Real.pi / 2) :=
    (isOpen_lt (hcont_R.mul (continuous_const.add (hcont_R.div_const S.axial)))
      continuous_const).mem_nhds hBnd
  have heq : dfu.implicitFunctionOfProdDomain if₂u =ᶠ[𝓝 w0]
      fun w : ℝ × ℝ × ℝ ↦ zieglerImplicitShearAngle S w.1 w.2.1 w.2.2 := by
    filter_upwards [hres, hmem, hbnd1, hbnd2] with w hw0 hwm hw1 hw2
    exact ((zieglerImplicitShearAngle_eq_iff hS w.1 w.2.1 w.2.2 hw1 hw2 hwm).mpr hw0).symm
  have hclm : -(f'u ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ).inverse ∘L
      (f'u ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ × ℝ) ℝ) =
      zieglerImplicitShearFDeriv S φ0 P10 P20 := by
    rw [hinv]
    refine ContinuousLinearMap.ext fun ⟨dφ, dP1, dP2⟩ ↦ ?_
    rw [zieglerImplicitShearFDeriv_apply, zieglerDChi_def]
    simp [f'u, F', lam, Nt, Qs, c, s, χ0, πw, πφ, πP1, πP2, πχ, div_eq_mul_inv]
    ring
  rw [hclm] at hψ_deriv
  exact HasStrictFDerivAt.of_isLittleO <| hψ_deriv.isLittleO.congr'
    ((heq.prodMk_nhds heq).mono fun p hp ↦ by dsimp only; rw [hp.1, hp.2]) EventuallyEq.rfl

/-- Fréchet derivative of `zieglerImplicitShearAngle S` on the unique-solvability ball. -/
theorem hasFDerivAt_zieglerImplicitShearAngle {S : SectionStiffness} (hS : S.IsPositive)
    (φ0 P10 P20 : ℝ)
    (hF' : sqrt (P10 ^ 2 + P20 ^ 2) + (P10 ^ 2 + P20 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (P10 ^ 2 + P20 ^ 2) * (1 + sqrt (P10 ^ 2 + P20 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ ↦ zieglerImplicitShearAngle S w.1 w.2.1 w.2.2)
      (zieglerImplicitShearFDeriv S φ0 P10 P20) (φ0, P10, P20) :=
  (hasStrictFDerivAt_zieglerImplicitShearAngle hS φ0 P10 P20 hF' hBnd).hasFDerivAt

/-- Directional derivative of `t ↦ zieglerImplicitShearAngle S (φh t) (Px t) (Pz t)` along any
differentiable trajectory on the unique-solvability ball. -/
theorem hasDerivAt_zieglerImplicitShearAngle {S : SectionStiffness} (hS : S.IsPositive)
    {φh Px Pz : ℝ → ℝ} {t0 dφh dPx dPz : ℝ}
    (hφh : HasDerivAt φh dφh t0) (hPx : HasDerivAt Px dPx t0) (hPz : HasDerivAt Pz dPz t0)
    (hF' : sqrt (Px t0 ^ 2 + Pz t0 ^ 2) + (Px t0 ^ 2 + Pz t0 ^ 2) / S.axial < S.shear)
    (hBnd : sqrt (Px t0 ^ 2 + Pz t0 ^ 2) * (1 + sqrt (Px t0 ^ 2 + Pz t0 ^ 2) / S.axial) <
      S.shear * (Real.pi / 2)) :
    HasDerivAt (fun t ↦ zieglerImplicitShearAngle S (φh t) (Px t) (Pz t))
      (zieglerDChi S (Px t0) (Pz t0) (φh t0)
        (zieglerImplicitShearAngle S (φh t0) (Px t0) (Pz t0)) dPx dPz dφh) t0 := by
  have hcomp := (hasFDerivAt_zieglerImplicitShearAngle hS (φh t0) (Px t0) (Pz t0) hF' hBnd)
    |>.comp_hasDerivAt t0 (hφh.prodMk (hPx.prodMk hPz))
  simpa only [Function.comp_def, zieglerImplicitShearFDeriv_apply] using hcomp

/-- Grid-point linearized state `(dx_i, dz_i, dφ_i, dM_{pi}, dM_i)` of the Ziegler Jacobi-matrix
algorithm. -/
@[ext]
structure ZieglerFDTangentState where
  /-- Linearized horizontal displacement increment `dx_i`. -/
  dx : ℝ
  /-- Linearized vertical displacement increment `dz_i`. -/
  dz : ℝ
  /-- Linearized rotation increment `dφ_i`. -/
  dφ : ℝ
  /-- Linearized distributed-load moment increment `dM_{pi}`. -/
  dMp : ℝ
  /-- Linearized total bending moment increment `dM_i`. -/
  dM : ℝ

/-- Initial linearized state `(0, 0, dφ_a, 0, -dM_{ab})` at the left beam end. -/
def zieglerFDTangentInit (dfa : Fin 3 → ℝ) (dφa : ℝ) : ZieglerFDTangentState :=
  ⟨0, 0, dφa, 0, -dfa 2⟩

theorem zieglerFDTangentInit_def (dfa : Fin 3 → ℝ) (dφa : ℝ) :
    zieglerFDTangentInit dfa dφa = ⟨0, 0, dφa, 0, -dfa 2⟩ := by rfl

/-- Repaired single-segment linearized Ziegler tangent update using `dφh = dφ_{i-1/2}` in
`zieglerDChi`. -/
def zieglerFDTangentStep (S : SectionStiffness) (Δξ PxMid PzMid mMid : ℝ)
    (fa ra dfa : Fin 3 → ℝ) (st : ZieglerFDStepState) (tg : ZieglerFDTangentState) :
    ZieglerFDTangentState :=
  let φh := st.φ + st.M / S.bending * (Δξ / 2)
  let dφh := tg.dφ + tg.dM / S.bending * (Δξ / 2)
  let P1 := fa 0 + PxMid; let P2 := fa 1 + PzMid
  let χh := zieglerImplicitShearAngle S φh P1 P2
  let c := cos (φh - χh); let s := sin (φh - χh)
  let Qs := zieglerMidFQ P1 P2 φh χh; let lam := zieglerMidStretch S P1 P2 φh χh
  let dχh := zieglerDChi S P1 P2 φh χh (dfa 0) (dfa 1) dφh
  let dNt := -c * dfa 0 + s * dfa 1 - Qs * (dφh - dχh)
  let dlam := dNt / S.axial
  let dΔx := (c * dlam - s * lam * (dφh - dχh)) * Δξ
  let dΔz := (-s * dlam - c * lam * (dφh - dχh)) * Δξ
  let dxi := tg.dx + dΔx; let dzi := tg.dz + dΔz
  let dMpi := tg.dMp + PxMid * dΔz - PzMid * dΔx
  let next := zieglerFDStep S (zieglerImplicitShearAngle S) Δξ PxMid PzMid mMid fa ra st
  let dMi := -dfa 2 + dfa 0 * (next.z - ra 1) + fa 0 * dzi -
    dfa 1 * (next.x - ra 0) - fa 1 * dxi + dMpi
  let dφi := dφh + dMi / S.bending * (Δξ / 2)
  ⟨dxi, dzi, dφi, dMpi, dMi⟩

theorem zieglerFDTangentStep_def (S : SectionStiffness) (Δξ PxMid PzMid mMid : ℝ)
    (fa ra dfa : Fin 3 → ℝ) (st : ZieglerFDStepState) (tg : ZieglerFDTangentState) :
    zieglerFDTangentStep S Δξ PxMid PzMid mMid fa ra dfa st tg =
      let φh := st.φ + st.M / S.bending * (Δξ / 2)
      let dφh := tg.dφ + tg.dM / S.bending * (Δξ / 2)
      let P1 := fa 0 + PxMid; let P2 := fa 1 + PzMid
      let χh := zieglerImplicitShearAngle S φh P1 P2
      let c := cos (φh - χh); let s := sin (φh - χh)
      let Qs := zieglerMidFQ P1 P2 φh χh; let lam := zieglerMidStretch S P1 P2 φh χh
      let dχh := zieglerDChi S P1 P2 φh χh (dfa 0) (dfa 1) dφh
      let dNt := -c * dfa 0 + s * dfa 1 - Qs * (dφh - dχh)
      let dlam := dNt / S.axial
      let dΔx := (c * dlam - s * lam * (dφh - dχh)) * Δξ
      let dΔz := (-s * dlam - c * lam * (dφh - dχh)) * Δξ
      let dxi := tg.dx + dΔx; let dzi := tg.dz + dΔz
      let dMpi := tg.dMp + PxMid * dΔz - PzMid * dΔx
      let next := zieglerFDStep S (zieglerImplicitShearAngle S) Δξ PxMid PzMid mMid fa ra st
      let dMi := -dfa 2 + dfa 0 * (next.z - ra 1) + fa 0 * dzi -
        dfa 1 * (next.x - ra 0) - fa 1 * dxi + dMpi
      let dφi := dφh + dMi / S.bending * (Δξ / 2)
      ⟨dxi, dzi, dφi, dMpi, dMi⟩ := by rfl

/-- Literal printed single-segment tangent update using `dφa = dφ_a` in place of `dφ_{i-1/2}`
inside `zieglerDChiPrinted`. -/
def zieglerFDTangentStepPrinted (S : SectionStiffness) (Δξ PxMid PzMid mMid : ℝ)
    (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) (st : ZieglerFDStepState) (tg : ZieglerFDTangentState) :
    ZieglerFDTangentState :=
  let φh := st.φ + st.M / S.bending * (Δξ / 2)
  let dφh := tg.dφ + tg.dM / S.bending * (Δξ / 2)
  let P1 := fa 0 + PxMid; let P2 := fa 1 + PzMid
  let χh := zieglerImplicitShearAngle S φh P1 P2
  let c := cos (φh - χh); let s := sin (φh - χh)
  let Qs := zieglerMidFQ P1 P2 φh χh; let lam := zieglerMidStretch S P1 P2 φh χh
  let dχh := zieglerDChiPrinted S P1 P2 φh χh (dfa 0) (dfa 1) dφa
  let dNt := -c * dfa 0 + s * dfa 1 - Qs * (dφh - dχh)
  let dlam := dNt / S.axial
  let dΔx := (c * dlam - s * lam * (dφh - dχh)) * Δξ
  let dΔz := (-s * dlam - c * lam * (dφh - dχh)) * Δξ
  let dxi := tg.dx + dΔx; let dzi := tg.dz + dΔz
  let dMpi := tg.dMp + PxMid * dΔz - PzMid * dΔx
  let next := zieglerFDStep S (zieglerImplicitShearAngle S) Δξ PxMid PzMid mMid fa ra st
  let dMi := -dfa 2 + dfa 0 * (next.z - ra 1) + fa 0 * dzi -
    dfa 1 * (next.x - ra 0) - fa 1 * dxi + dMpi
  let dφi := dφh + dMi / S.bending * (Δξ / 2)
  ⟨dxi, dzi, dφi, dMpi, dMi⟩

theorem zieglerFDTangentStepPrinted_def (S : SectionStiffness) (Δξ PxMid PzMid mMid : ℝ)
    (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) (st : ZieglerFDStepState) (tg : ZieglerFDTangentState) :
    zieglerFDTangentStepPrinted S Δξ PxMid PzMid mMid fa ra dfa dφa st tg =
      let φh := st.φ + st.M / S.bending * (Δξ / 2)
      let dφh := tg.dφ + tg.dM / S.bending * (Δξ / 2)
      let P1 := fa 0 + PxMid; let P2 := fa 1 + PzMid
      let χh := zieglerImplicitShearAngle S φh P1 P2
      let c := cos (φh - χh); let s := sin (φh - χh)
      let Qs := zieglerMidFQ P1 P2 φh χh; let lam := zieglerMidStretch S P1 P2 φh χh
      let dχh := zieglerDChiPrinted S P1 P2 φh χh (dfa 0) (dfa 1) dφa
      let dNt := -c * dfa 0 + s * dfa 1 - Qs * (dφh - dχh)
      let dlam := dNt / S.axial
      let dΔx := (c * dlam - s * lam * (dφh - dχh)) * Δξ
      let dΔz := (-s * dlam - c * lam * (dφh - dχh)) * Δξ
      let dxi := tg.dx + dΔx; let dzi := tg.dz + dΔz
      let dMpi := tg.dMp + PxMid * dΔz - PzMid * dΔx
      let next := zieglerFDStep S (zieglerImplicitShearAngle S) Δξ PxMid PzMid mMid fa ra st
      let dMi := -dfa 2 + dfa 0 * (next.z - ra 1) + fa 0 * dzi -
        dfa 1 * (next.x - ra 0) - fa 1 * dxi + dMpi
      let dφi := dφh + dMi / S.bending * (Δξ / 2)
      ⟨dxi, dzi, dφi, dMpi, dMi⟩ := by rfl

/-- Auxiliary `n`-segment tangent march at fixed step size `Δξ`. -/
def zieglerFDTangentLoopAux (S : SectionStiffness) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) : ℕ → ZieglerFDTangentState
  | 0 => zieglerFDTangentInit dfa dφa
  | i + 1 =>
      zieglerFDTangentStep S Δξ (Px i) (Pz i) (mMid i) fa ra dfa
        (zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid fa ra i)
        (zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa i)

@[simp, grind =] theorem zieglerFDTangentLoopAux_zero (S : SectionStiffness) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) :
    zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa 0 =
      zieglerFDTangentInit dfa dφa := by rfl

@[simp, grind =] theorem zieglerFDTangentLoopAux_succ (S : SectionStiffness) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) (i : ℕ) :
    zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa (i + 1) =
      zieglerFDTangentStep S Δξ (Px i) (Pz i) (mMid i) fa ra dfa
        (zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid fa ra i)
        (zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa i) := by rfl

/-- `N`-segment repaired Ziegler Jacobi-matrix loop on `[0, L]` (`Δξ = L / N`). -/
def zieglerFDTangentLoop (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) : ZieglerFDTangentState :=
  zieglerFDTangentLoopAux S (L / N) Px Pz mMid fa ra dfa dφa N

theorem zieglerFDTangentLoop_def (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) :
    zieglerFDTangentLoop S L N Px Pz mMid fa ra dfa dφa =
      zieglerFDTangentLoopAux S (L / N) Px Pz mMid fa ra dfa dφa N := by rfl

/-- Unique-solvability condition `(R_i + R_i^2 / EA < GA_s ∧ R_i (1 + R_i / EA) < GA_s π / 2)`
at every segment midpoint `i < N` for total force `(fa 0 + Px i, fa 1 + Pz i)`. -/
def ZieglerMidpointsInBall (S : SectionStiffness) (N : ℕ) (Px Pz : ℕ → ℝ)
    (fa : Fin 3 → ℝ) : Prop :=
  ∀ i < N,
    let P1 := fa 0 + Px i
    let P2 := fa 1 + Pz i
    sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear ∧
      sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) < S.shear * (Real.pi / 2)

theorem ZieglerMidpointsInBall_def (S : SectionStiffness) (N : ℕ) (Px Pz : ℕ → ℝ)
    (fa : Fin 3 → ℝ) :
    ZieglerMidpointsInBall S N Px Pz fa = ∀ i < N,
      let P1 := fa 0 + Px i
      let P2 := fa 1 + Pz i
      sqrt (P1 ^ 2 + P2 ^ 2) + (P1 ^ 2 + P2 ^ 2) / S.axial < S.shear ∧
        sqrt (P1 ^ 2 + P2 ^ 2) * (1 + sqrt (P1 ^ 2 + P2 ^ 2) / S.axial) <
          S.shear * (Real.pi / 2) := by rfl

private structure ZieglerTangentCLM where
  Lx : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ
  Lz : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ
  Lφ : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ
  LMp : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ
  LM : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ

private def zieglerTangentCLMAux (S : SectionStiffness) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : ℕ → ZieglerTangentCLM
  | 0 =>
      let πM := (ContinuousLinearMap.proj (2 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
      let πφa := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ
      ⟨0, 0, πφa, 0, -πM⟩
  | i + 1 =>
      let prev := zieglerTangentCLMAux S Δξ Px Pz mMid fa ra i
      let st := zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid fa ra i
      let next := zieglerFDStep S (zieglerImplicitShearAngle S) Δξ (Px i) (Pz i) (mMid i) fa ra st
      let πfa := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ
      let πX := (ContinuousLinearMap.proj (0 : Fin 3)).comp πfa
      let πZ := (ContinuousLinearMap.proj (1 : Fin 3)).comp πfa
      let πM := (ContinuousLinearMap.proj (2 : Fin 3)).comp πfa
      let φh := st.φ + st.M / S.bending * (Δξ / 2)
      let P1 := fa 0 + Px i
      let P2 := fa 1 + Pz i
      let χh := zieglerImplicitShearAngle S φh P1 P2
      let c := cos (φh - χh)
      let s := sin (φh - χh)
      let Qs := zieglerMidFQ P1 P2 φh χh
      let lam := zieglerMidStretch S P1 P2 φh χh
      let Lφh := prev.Lφ + ((Δξ / 2) / S.bending) • prev.LM
      let Lχh := (zieglerImplicitShearFDeriv S φh P1 P2).comp (Lφh.prod (πX.prod πZ))
      let Lθ := Lφh - Lχh
      let LNt := (-c) • πX + s • πZ - Qs • Lθ
      let Llam := (1 / S.axial) • LNt
      let LΔx := Δξ • (c • Llam - (s * lam) • Lθ)
      let LΔz := Δξ • ((-s) • Llam - (c * lam) • Lθ)
      let Lxi := prev.Lx + LΔx
      let Lzi := prev.Lz + LΔz
      let LMpi := prev.LMp + Px i • LΔz - Pz i • LΔx
      let LMi := -πM + (next.z - ra 1) • πX + fa 0 • Lzi -
        (next.x - ra 0) • πZ - fa 1 • Lxi + LMpi
      let Lφi := Lφh + ((Δξ / 2) / S.bending) • LMi
      ⟨Lxi, Lzi, Lφi, LMpi, LMi⟩

private lemma zieglerTangentCLMAux_apply (S : SectionStiffness) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) (n : ℕ) :
    let clm := zieglerTangentCLMAux S Δξ Px Pz mMid fa ra n
    let tg := zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa n
    clm.Lx (dfa, dφa) = tg.dx ∧ clm.Lz (dfa, dφa) = tg.dz ∧
      clm.Lφ (dfa, dφa) = tg.dφ ∧ clm.LMp (dfa, dφa) = tg.dMp ∧
      clm.LM (dfa, dφa) = tg.dM := by
  induction n with
  | zero => simp [zieglerTangentCLMAux, zieglerFDTangentInit_def]
  | succ i ih =>
    rcases ih with ⟨hdx, hdz, hdφ, hdMp, hdM⟩
    simp only [zieglerTangentCLMAux, zieglerFDTangentLoopAux_succ, zieglerFDTangentStep_def,
      add_apply, sub_apply, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', smul_eq_mul,
      zieglerImplicitShearFDeriv_apply, hdx, hdz, hdφ, hdMp, hdM]
    rw [show Δξ / 2 / S.bending *
        (zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa i).dM =
        (zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa i).dM /
          S.bending * (Δξ / 2) by ring]
    exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma hasFDerivAt_zieglerFDLoopAux_fa_φa {S : SectionStiffness} (hS : S.IsPositive)
    (Δξ : ℝ) (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) (n : ℕ)
    (hball : ZieglerMidpointsInBall S n Px Pz fa) :
    let clm := zieglerTangentCLMAux S Δξ Px Pz mMid fa ra n
    let F : (Fin 3 → ℝ) × ℝ → ZieglerFDStepState := fun p ↦
      zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid p.1 ![ra 0, ra 1, p.2] n
    HasFDerivAt (fun p ↦ (F p).x) clm.Lx (fa, ra 2) ∧
      HasFDerivAt (fun p ↦ (F p).z) clm.Lz (fa, ra 2) ∧
      HasFDerivAt (fun p ↦ (F p).φ) clm.Lφ (fa, ra 2) ∧
      HasFDerivAt (fun p ↦ (F p).Mp) clm.LMp (fa, ra 2) ∧
      HasFDerivAt (fun p ↦ (F p).M) clm.LM (fa, ra 2) := by
  have hra_eta : ![ra 0, ra 1, ra 2] = ra := by rw [← vec3_def, vec3_eta]
  induction n with
  | zero =>
    dsimp only [zieglerTangentCLMAux]
    let πM := (ContinuousLinearMap.proj (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)
    let πφa := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℝ
    refine ⟨(hasFDerivAt_const (ra 0) (fa, ra 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp),
      (hasFDerivAt_const (ra 1) (fa, ra 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp),
      πφa.hasFDerivAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp [πφa]),
      (hasFDerivAt_const (0 : ℝ) (fa, ra 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp),
      πM.hasFDerivAt.neg.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by simp [πM])⟩
  | succ i ih =>
    have hball_i : ZieglerMidpointsInBall S i Px Pz fa :=
      fun j hj ↦ hball j (Nat.lt_succ_of_lt hj)
    obtain ⟨hx, hz, hφ, hMp, hM⟩ := ih hball_i
    obtain ⟨hF'i, hBndi⟩ := hball i (Nat.lt_succ_self i)
    set prev := zieglerTangentCLMAux S Δξ Px Pz mMid fa ra i
    set st := zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid fa ra i
    set F_i : (Fin 3 → ℝ) × ℝ → ZieglerFDStepState := fun p ↦
      zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid p.1 ![ra 0, ra 1, p.2] i
    have hFi0 : F_i (fa, ra 2) = st := by dsimp only [F_i, st]; rw [hra_eta]
    let πfa := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ
    let πX := (ContinuousLinearMap.proj (0 : Fin 3)).comp πfa
    let πZ := (ContinuousLinearMap.proj (1 : Fin 3)).comp πfa
    let πM := (ContinuousLinearMap.proj (2 : Fin 3)).comp πfa
    set φh0 := st.φ + st.M / S.bending * (Δξ / 2)
    set P10 := fa 0 + Px i
    set P20 := fa 1 + Pz i
    set χh0 := zieglerImplicitShearAngle S φh0 P10 P20
    have hφh : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        (F_i p).φ + (F_i p).M / S.bending * (Δξ / 2))
        (prev.Lφ + ((Δξ / 2) / S.bending) • prev.LM) (fa, ra 2) := by
      refine ((hφ.add (hM.smul_const ((Δξ / 2) / S.bending))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [Pi.add_apply, smul_eq_mul]; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul]; ring)
    have hP1 : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 0 + Px i) πX (fa, ra 2) :=
      πX.hasFDerivAt.add_const (Px i)
    have hP2 : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦ p.1 1 + Pz i) πZ (fa, ra 2) :=
      πZ.hasFDerivAt.add_const (Pz i)
    have hw_pt : ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2),
        fa 0 + Px i, fa 1 + Pz i) = (φh0, P10, P20) := by rw [hFi0]
    have himp : HasFDerivAt (fun w : ℝ × ℝ × ℝ ↦ zieglerImplicitShearAngle S w.1 w.2.1 w.2.2)
        (zieglerImplicitShearFDeriv S φh0 P10 P20)
        ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2),
          fa 0 + Px i, fa 1 + Pz i) := by
      rw [hw_pt]
      exact hasFDerivAt_zieglerImplicitShearAngle hS φh0 P10 P20 hF'i hBndi
    have hχh : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦ zieglerImplicitShearAngle S
        ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i))
        ((zieglerImplicitShearFDeriv S φh0 P10 P20).comp
          ((prev.Lφ + ((Δξ / 2) / S.bending) • prev.LM).prod (πX.prod πZ))) (fa, ra 2) :=
      (himp.comp (fa, ra 2) (hφh.prodMk (hP1.prodMk hP2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    set Lφh := prev.Lφ + ((Δξ / 2) / S.bending) • prev.LM
    set Lχh := (zieglerImplicitShearFDeriv S φh0 P10 P20).comp (Lφh.prod (πX.prod πZ))
    set Lθ := Lφh - Lχh
    have hθ := hφh.sub hχh
    have hθ0 : (F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2) -
        zieglerImplicitShearAngle S
          ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2))
          (fa 0 + Px i) (fa 1 + Pz i) = φh0 - χh0 := by rw [hFi0]
    have hcos0 : HasDerivAt cos (-sin (φh0 - χh0))
        ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2) -
          zieglerImplicitShearAngle S
            ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2))
            (fa 0 + Px i) (fa 1 + Pz i)) := by
      rw [hθ0]; exact Real.hasDerivAt_cos (φh0 - χh0)
    have hsin0 : HasDerivAt sin (cos (φh0 - χh0))
        ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2) -
          zieglerImplicitShearAngle S
            ((F_i (fa, ra 2)).φ + (F_i (fa, ra 2)).M / S.bending * (Δξ / 2))
            (fa 0 + Px i) (fa 1 + Pz i)) := by
      rw [hθ0]; exact Real.hasDerivAt_sin (φh0 - χh0)
    have hc := hcos0.comp_hasFDerivAt (fa, ra 2) hθ
    have hs := hsin0.comp_hasFDerivAt (fa, ra 2) hθ
    set c0 := cos (φh0 - χh0)
    set s0 := sin (φh0 - χh0)
    set Qs0 := zieglerMidFQ P10 P20 φh0 χh0
    set lam0 := zieglerMidStretch S P10 P20 φh0 χh0
    have hNt : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        -cos ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
            zieglerImplicitShearAngle S
              ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
          (p.1 0 + Px i) +
        sin ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
            zieglerImplicitShearAngle S
              ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
          (p.1 1 + Pz i))
        ((-c0) • πX + s0 • πZ - Qs0 • Lθ) (fa, ra 2) := by
      refine ((hc.neg.smul hP1).add (hs.smul hP2)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ ?_)
      simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, hθ0, c0, s0, Qs0, P10, P20,
        Lθ, zieglerMidFQ_def, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    set LNt := (-c0) • πX + s0 • πZ - Qs0 • Lθ
    set Llam := (1 / S.axial) • LNt
    have hlam : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        1 + (-cos ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
            zieglerImplicitShearAngle S
              ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
          (p.1 0 + Px i) +
        sin ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
            zieglerImplicitShearAngle S
              ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
          (p.1 1 + Pz i)) / S.axial) Llam (fa, ra 2) := by
      refine ((hasFDerivAt_const (1 : ℝ) (fa, ra 2)).add
        (hNt.smul_const (1 / S.axial))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [Llam, smul_eq_mul]; ring)
      simp only [Pi.add_apply, smul_eq_mul]; ring
    set LΔx := Δξ • (c0 • Llam - (s0 * lam0) • Lθ)
    set LΔz := Δξ • ((-s0) • Llam - (c0 * lam0) • Lθ)
    have hlam0 : 1 + (-cos (φh0 - χh0) * P10 + sin (φh0 - χh0) * P20) / S.axial = lam0 := by
      dsimp only [lam0]; rw [zieglerMidStretch_def, zieglerMidFN_def]; ring
    have hΔx : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        cos ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
            zieglerImplicitShearAngle S
              ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
          (1 + (-cos ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
              zieglerImplicitShearAngle S
                ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
            (p.1 0 + Px i) +
          sin ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
              zieglerImplicitShearAngle S
                ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
            (p.1 1 + Pz i)) / S.axial) * Δξ) LΔx (fa, ra 2) := by
      refine ((hc.smul hlam).smul_const Δξ).congr_fderiv (ContinuousLinearMap.ext fun q ↦ ?_)
      simp only [Function.comp_apply, Pi.sub_apply, hθ0, P10, P20, hlam0, c0, s0, LΔx, Lθ,
        add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    have hΔz : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        -sin ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
            zieglerImplicitShearAngle S
              ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
          (1 + (-cos ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
              zieglerImplicitShearAngle S
                ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
            (p.1 0 + Px i) +
          sin ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2) -
              zieglerImplicitShearAngle S
                ((F_i p).φ + (F_i p).M / S.bending * (Δξ / 2)) (p.1 0 + Px i) (p.1 1 + Pz i)) *
            (p.1 1 + Pz i)) / S.axial) * Δξ) LΔz (fa, ra 2) := by
      refine ((hs.neg.smul hlam).smul_const Δξ).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ ?_)
      simp only [Function.comp_apply, Pi.neg_apply, Pi.sub_apply, hθ0, P10, P20, hlam0, c0, s0,
        LΔz, Lθ, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    have hxi := hx.add hΔx
    have hzi := hz.add hΔz
    have hMpi : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        (zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid
          p.1 ![ra 0, ra 1, p.2] (i + 1)).Mp)
        (prev.LMp + Px i • LΔz - Pz i • LΔx) (fa, ra 2) := by
      refine (((hMp.sub_const (mMid i * Δξ)).add (hΔz.const_mul (Px i))).sub
        (hΔx.const_mul (Pz i))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [zieglerFDLoopAux_succ, zieglerFDStep_def, F_i]
    set next := zieglerFDStep S (zieglerImplicitShearAngle S) Δξ (Px i) (Pz i) (mMid i) fa ra st
    have hxi0 : (F_i (fa, ra 2)).x + cos (φh0 - χh0) * lam0 * Δξ = next.x := by
      rw [hFi0]; simp [next, zieglerFDStep_def, φh0, P10, P20, χh0, ← hlam0]
    have hzi0 : (F_i (fa, ra 2)).z + -sin (φh0 - χh0) * lam0 * Δξ = next.z := by
      rw [hFi0]; simp [next, zieglerFDStep_def, φh0, P10, P20, χh0, ← hlam0]
    have hMi : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        (zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid
          p.1 ![ra 0, ra 1, p.2] (i + 1)).M)
        (-πM + (next.z - ra 1) • πX + fa 0 • (prev.Lz + LΔz) -
          (next.x - ra 0) • πZ - fa 1 • (prev.Lx + LΔx) +
          (prev.LMp + Px i • LΔz - Pz i • LΔx)) (fa, ra 2) := by
      have hz_sub := hzi.sub_const (ra 1)
      have hx_sub := hxi.sub_const (ra 0)
      refine ((((πM.hasFDerivAt.neg.add (πX.hasFDerivAt.smul hz_sub)).sub
        (πZ.hasFDerivAt.smul hx_sub)).add hMpi).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ ?_)).congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ ?_)
      · simp [zieglerFDLoopAux_succ, zieglerFDStep_def, F_i, πM, πX, πZ, πfa, smul_eq_mul]
      · simp only [Pi.add_apply, hθ0, P10, P20, hlam0, hxi0, hzi0,
          add_apply, sub_apply, neg_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', πfa, πX, πZ, smul_eq_mul]
        ring
    have hφi : HasFDerivAt (fun p : (Fin 3 → ℝ) × ℝ ↦
        (zieglerFDLoopAux S (zieglerImplicitShearAngle S) Δξ Px Pz mMid
          p.1 ![ra 0, ra 1, p.2] (i + 1)).φ)
        (Lφh + ((Δξ / 2) / S.bending) •
          (-πM + (next.z - ra 1) • πX + fa 0 • (prev.Lz + LΔz) -
            (next.x - ra 0) • πZ - fa 1 • (prev.Lx + LΔx) +
            (prev.LMp + Px i • LΔz - Pz i • LΔx))) (fa, ra 2) := by
      refine (hφh.add (hMi.smul_const ((Δξ / 2) / S.bending))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ ?_) |>.congr_fderiv
        (ContinuousLinearMap.ext fun q ↦ by simp [smul_eq_mul]; ring)
      simp only [Pi.add_apply, zieglerFDLoopAux_succ, zieglerFDStep_def, F_i, smul_eq_mul]
      ring
    dsimp only [zieglerTangentCLMAux]
    refine ⟨hxi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [zieglerFDLoopAux_succ, zieglerFDStep_def, F_i]),
      hzi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
        simp [zieglerFDLoopAux_succ, zieglerFDStep_def, F_i]),
      hφi, hMpi, hMi⟩

/-- Directional-derivative theorem for `zieglerFDLoop`: along any differentiable trajectory
`(fa t, φa t)` at fixed left-end position `(xa, za)`, the repaired tangent loop
`zieglerFDTangentLoop` computes the exact derivatives of `(x_N, z_N, φ_N, M_{pN}, M_N)`. -/
theorem hasDerivAt_zieglerFDLoop {S : SectionStiffness} (hS : S.IsPositive)
    (L : ℝ) (N : ℕ) (Px Pz mMid : ℕ → ℝ) (xa za : ℝ)
    {fa : ℝ → Fin 3 → ℝ} {φa : ℝ → ℝ} {t0 : ℝ} {dfa : Fin 3 → ℝ} {dφa : ℝ}
    (hfa : HasDerivAt fa dfa t0) (hφa : HasDerivAt φa dφa t0)
    (hball : ZieglerMidpointsInBall S N Px Pz (fa t0)) :
    let ra0 : Fin 3 → ℝ := ![xa, za, φa t0]
    let tg := zieglerFDTangentLoop S L N Px Pz mMid (fa t0) ra0 dfa dφa
    let st := fun t ↦ zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid
      (fa t) ![xa, za, φa t]
    HasDerivAt (fun t ↦ (st t).x) tg.dx t0 ∧
      HasDerivAt (fun t ↦ (st t).z) tg.dz t0 ∧
      HasDerivAt (fun t ↦ (st t).φ) tg.dφ t0 ∧
      HasDerivAt (fun t ↦ (st t).Mp) tg.dMp t0 ∧
      HasDerivAt (fun t ↦ (st t).M) tg.dM t0 := by
  intro ra0 tg st
  have hfd := hasFDerivAt_zieglerFDLoopAux_fa_φa hS (L / N) Px Pz mMid (fa t0) ra0 N hball
  have happ := zieglerTangentCLMAux_apply S (L / N) Px Pz mMid (fa t0) ra0 dfa dφa N
  have hp : HasDerivAt (fun t ↦ (fa t, φa t)) (dfa, dφa) t0 := hfa.prodMk hφa
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.comp_def, ra0, tg, st, Matrix.cons_val_zero, Matrix.cons_val_one,
      happ.1, ← zieglerFDLoop_def, ← zieglerFDTangentLoop_def] using hfd.1.comp_hasDerivAt t0 hp
  · simpa only [Function.comp_def, ra0, tg, st, Matrix.cons_val_zero, Matrix.cons_val_one,
      happ.2.1, ← zieglerFDLoop_def, ← zieglerFDTangentLoop_def] using
      hfd.2.1.comp_hasDerivAt t0 hp
  · simpa only [Function.comp_def, ra0, tg, st, Matrix.cons_val_zero, Matrix.cons_val_one,
      happ.2.2.1, ← zieglerFDLoop_def, ← zieglerFDTangentLoop_def] using
      hfd.2.2.1.comp_hasDerivAt t0 hp
  · simpa only [Function.comp_def, ra0, tg, st, Matrix.cons_val_zero, Matrix.cons_val_one,
      happ.2.2.2.1, ← zieglerFDLoop_def, ← zieglerFDTangentLoop_def] using
      hfd.2.2.2.1.comp_hasDerivAt t0 hp
  · simpa only [Function.comp_def, ra0, tg, st, Matrix.cons_val_zero, Matrix.cons_val_one,
      happ.2.2.2.2, ← zieglerFDLoop_def, ← zieglerFDTangentLoop_def] using
      hfd.2.2.2.2.comp_hasDerivAt t0 hp

/-- `3 × 3` shooting force Jacobian `G = ∂g / ∂f_a` assembled from the three unit end-force seeds
`(1, 0, 0)^T`, `(0, 1, 0)^T`, and `(0, 0, 1)^T` of `zieglerFDTangentLoop`. -/
def zieglerDiscreteForceJac (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let c0 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![1, 0, 0] 0
  let c1 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![0, 1, 0] 0
  let c2 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![0, 0, 1] 0
  let col : Fin 3 → Fin 3 → ℝ := fun j ↦ match j with
    | ⟨0, _⟩ => ![c0.dx, c0.dz, c0.dφ]
    | ⟨1, _⟩ => ![c1.dx, c1.dz, c1.dφ]
    | ⟨2, _⟩ => ![c2.dx, c2.dz, c2.dφ]
  Matrix.of fun i j ↦ col j i

theorem zieglerDiscreteForceJac_def (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) :
    zieglerDiscreteForceJac S L N Px Pz mMid fa ra =
      let c0 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![1, 0, 0] 0
      let c1 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![0, 1, 0] 0
      let c2 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![0, 0, 1] 0
      let col : Fin 3 → Fin 3 → ℝ := fun j ↦ match j with
        | ⟨0, _⟩ => ![c0.dx, c0.dz, c0.dφ]
        | ⟨1, _⟩ => ![c1.dx, c1.dz, c1.dφ]
        | ⟨2, _⟩ => ![c2.dx, c2.dz, c2.dφ]
      Matrix.of fun i j ↦ col j i := by rfl

/-- `3 × 3` shooting coordinate Jacobian `G_r = ∂g / ∂r_a` combining rigid-translation columns
`(1, 0, 0)^T`, `(0, 1, 0)^T` with the `dφ_a = 1` column of `zieglerFDTangentLoop`. -/
def zieglerDiscreteCoordJac (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let cφ := zieglerFDTangentLoop S L N Px Pz mMid fa ra 0 1
  let col : Fin 3 → Fin 3 → ℝ := fun j ↦ match j with
    | ⟨0, _⟩ => ![1, 0, 0]
    | ⟨1, _⟩ => ![0, 1, 0]
    | ⟨2, _⟩ => ![cφ.dx, cφ.dz, cφ.dφ]
  Matrix.of fun i j ↦ col j i

theorem zieglerDiscreteCoordJac_def (S : SectionStiffness) (L : ℝ) (N : ℕ)
    (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ) :
    zieglerDiscreteCoordJac S L N Px Pz mMid fa ra =
      let cφ := zieglerFDTangentLoop S L N Px Pz mMid fa ra 0 1
      let col : Fin 3 → Fin 3 → ℝ := fun j ↦ match j with
        | ⟨0, _⟩ => ![1, 0, 0]
        | ⟨1, _⟩ => ![0, 1, 0]
        | ⟨2, _⟩ => ![cφ.dx, cφ.dz, cφ.dφ]
      Matrix.of fun i j ↦ col j i := by rfl

private lemma zieglerFDTangentLoop_invariant_xy (S : SectionStiffness) (Δξ : ℝ)
    (Px Pz mMid : ℕ → ℝ) (fa ra dfa : Fin 3 → ℝ) (dφa : ℝ) (n : ℕ) :
    zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ![0, 0, ra 2] dfa dφa n =
      zieglerFDTangentLoopAux S Δξ Px Pz mMid fa ra dfa dφa n := by
  have hra : ra = ![0, 0, ra 2] + ![ra 0, ra 1, 0] := by ext k; fin_cases k <;> simp
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [zieglerFDTangentLoopAux_succ, ih, zieglerFDTangentLoopAux_succ]
    have htr1 := zieglerFDLoopAux_translate S (zieglerImplicitShearAngle S) Δξ
      Px Pz mMid fa ![0, 0, ra 2] (ra 0) (ra 1) i
    have htr2 := zieglerFDLoopAux_translate S (zieglerImplicitShearAngle S) Δξ
      Px Pz mMid fa ![0, 0, ra 2] (ra 0) (ra 1) (i + 1)
    dsimp only at htr1 htr2
    rw [← hra] at htr1 htr2
    rw [zieglerFDTangentStep_def, zieglerFDTangentStep_def]
    dsimp only
    rw [← zieglerFDLoopAux_succ, ← zieglerFDLoopAux_succ, htr1, htr2]
    ext <;> simp

/-- Full joint Fréchet derivative of `zieglerDiscreteShootingMap` with respect to `(fa, ra)`,
establishing `G = zieglerDiscreteForceJac` and `G_r = zieglerDiscreteCoordJac`. -/
theorem hasFDerivAt_zieglerDiscreteShootingMap {S : SectionStiffness} (hS : S.IsPositive)
    (L : ℝ) (N : ℕ) (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ)
    (hball : ZieglerMidpointsInBall S N Px Pz fa) :
    HasFDerivAt
      (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ zieglerDiscreteShootingMap S L N Px Pz mMid p.1 p.2)
      ((LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (zieglerDiscreteForceJac S L N Px Pz mMid fa ra))).coprod
        (LinearMap.toContinuousLinearMap
          (Matrix.mulVecLin (zieglerDiscreteCoordJac S L N Px Pz mMid fa ra))))
      (fa, ra) := by
  set ra0 : Fin 3 → ℝ := ![0, 0, ra 2]
  have hfd0 := hasFDerivAt_zieglerFDLoopAux_fa_φa hS (L / N) Px Pz mMid fa ra0 N hball
  let proj : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).prod
      ((ContinuousLinearMap.proj (2 : Fin 3)).comp
        (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))
  let πra0 := (ContinuousLinearMap.proj (0 : Fin 3)).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
  let πra1 := (ContinuousLinearMap.proj (1 : Fin 3)).comp
    (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))
  have hpt : proj (fa, ra) = (fa, ra0 2) := rfl
  have hx := (hpt.symm ▸ hfd0.1).comp (fa, ra) proj.hasFDerivAt |>.add πra0.hasFDerivAt
  have hz := (hpt.symm ▸ hfd0.2.1).comp (fa, ra) proj.hasFDerivAt |>.add πra1.hasFDerivAt
  have hφ := (hpt.symm ▸ hfd0.2.2.1).comp (fa, ra) proj.hasFDerivAt
  have hclm_val (dfa : Fin 3 → ℝ) (dφa : ℝ) :
      let clm := zieglerTangentCLMAux S (L / N) Px Pz mMid fa ra0 N
      let tg := zieglerFDTangentLoop S L N Px Pz mMid fa ra dfa dφa
      clm.Lx (dfa, dφa) = tg.dx ∧ clm.Lz (dfa, dφa) = tg.dz ∧ clm.Lφ (dfa, dφa) = tg.dφ := by
    have ha := zieglerTangentCLMAux_apply S (L / N) Px Pz mMid fa ra0 dfa dφa N
    rw [zieglerFDTangentLoop_invariant_xy, ← zieglerFDTangentLoop_def] at ha
    exact ⟨ha.1, ha.2.1, ha.2.2.1⟩
  have hdecomp : ∀ (Lclm : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ℝ) (dfa : Fin 3 → ℝ) (dφa : ℝ),
      Lclm (dfa, dφa) = dfa 0 * Lclm (![1, 0, 0], 0) + dfa 1 * Lclm (![0, 1, 0], 0) +
        dfa 2 * Lclm (![0, 0, 1], 0) + dφa * Lclm (0, 1) := fun Lclm dfa dφa ↦ by
    have hv : (dfa, dφa) = dfa 0 • (![(1 : ℝ), 0, 0], (0 : ℝ)) +
        dfa 1 • (![0, 1, 0], 0) + dfa 2 • (![0, 0, 1], 0) + dφa • (0, 1) := by
      refine Prod.ext (funext fun k ↦ ?_) (by simp)
      fin_cases k <;> simp
    nth_rw 1 [hv]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hasFDerivAt_pi']
  intro k
  have htr_all : ∀ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
      zieglerDiscreteShootingMap S L N Px Pz mMid p.1 p.2 =
        let st := zieglerFDLoopAux S (zieglerImplicitShearAngle S) (L / N)
          Px Pz mMid p.1 ![0, 0, p.2 2] N
        ![st.x + p.2 0, st.z + p.2 1, st.φ] := fun p ↦ by
    have hp2 : p.2 = ![0, 0, p.2 2] + ![p.2 0, p.2 1, 0] := by ext j; fin_cases j <;> simp
    have htr := zieglerFDLoopAux_translate S (zieglerImplicitShearAngle S) (L / N)
      Px Pz mMid p.1 ![0, 0, p.2 2] (p.2 0) (p.2 1) N
    dsimp only at htr
    rw [← hp2] at htr
    rw [zieglerDiscreteShootingMap_def, zieglerFDLoop_def, htr]
  fin_cases k
  · refine (hx.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      rw [htr_all p]
      simp [proj, πra0, ra0])).congr_fderiv (ContinuousLinearMap.ext fun ⟨dfa, dra⟩ ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      zieglerDiscreteForceJac_def, zieglerDiscreteCoordJac_def, proj, πra0,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [hdecomp _ dfa (dra 2), (hclm_val ![1, 0, 0] 0).1, (hclm_val ![0, 1, 0] 0).1,
      (hclm_val ![0, 0, 1] 0).1, (hclm_val 0 1).1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · refine (hz.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      rw [htr_all p]
      simp [proj, πra1, ra0])).congr_fderiv (ContinuousLinearMap.ext fun ⟨dfa, dra⟩ ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      zieglerDiscreteForceJac_def, zieglerDiscreteCoordJac_def, proj, πra1,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [hdecomp _ dfa (dra 2), (hclm_val ![1, 0, 0] 0).2.1, (hclm_val ![0, 1, 0] 0).2.1,
      (hclm_val ![0, 0, 1] 0).2.1, (hclm_val 0 1).2.1]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · refine (hφ.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
      rw [htr_all p]
      simp [proj, ra0])).congr_fderiv (ContinuousLinearMap.ext fun ⟨dfa, dra⟩ ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
      zieglerDiscreteForceJac_def, zieglerDiscreteCoordJac_def, proj,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [hdecomp _ dfa (dra 2), (hclm_val ![1, 0, 0] 0).2.2, (hclm_val ![0, 1, 0] 0).2.2,
      (hclm_val ![0, 0, 1] 0).2.2, (hclm_val 0 1).2.2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Exact four-seed Jacobi-matrix theorem: running `zieglerFDTangentLoop` with the four standard
unit seeds `(1, 0, 0; 0)`, `(0, 1, 0; 0)`, `(0, 0, 1; 0)`, and `(0, 0, 0; 1)` yields the three
columns of `G = zieglerDiscreteForceJac`, the third column of `G_r = zieglerDiscreteCoordJac`,
and the exact partial derivatives `∂M_{pN} / ∂(X_{ab}, Z_{ab}, M_{ab}, φ_a)`. -/
theorem zieglerFDTangentLoop_unit_seeds {S : SectionStiffness} (hS : S.IsPositive)
    (L : ℝ) (N : ℕ) (Px Pz mMid : ℕ → ℝ) (fa ra : Fin 3 → ℝ)
    (hball : ZieglerMidpointsInBall S N Px Pz fa) :
    let G := zieglerDiscreteForceJac S L N Px Pz mMid fa ra
    let Gr := zieglerDiscreteCoordJac S L N Px Pz mMid fa ra
    let tg0 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![1, 0, 0] 0
    let tg1 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![0, 1, 0] 0
    let tg2 := zieglerFDTangentLoop S L N Px Pz mMid fa ra ![0, 0, 1] 0
    let tgφ := zieglerFDTangentLoop S L N Px Pz mMid fa ra 0 1
    G.mulVec ![1, 0, 0] = ![tg0.dx, tg0.dz, tg0.dφ] ∧
      G.mulVec ![0, 1, 0] = ![tg1.dx, tg1.dz, tg1.dφ] ∧
      G.mulVec ![0, 0, 1] = ![tg2.dx, tg2.dz, tg2.dφ] ∧
      Gr.mulVec ![0, 0, 1] = ![tgφ.dx, tgφ.dz, tgφ.dφ] ∧
      HasDerivAt (fun t : ℝ ↦ (zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid
        (fa + t • ![1, 0, 0]) ra).Mp) tg0.dMp 0 ∧
      HasDerivAt (fun t : ℝ ↦ (zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid
        (fa + t • ![0, 1, 0]) ra).Mp) tg1.dMp 0 ∧
      HasDerivAt (fun t : ℝ ↦ (zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid
        (fa + t • ![0, 0, 1]) ra).Mp) tg2.dMp 0 ∧
      HasDerivAt (fun t : ℝ ↦ (zieglerFDLoop S (zieglerImplicitShearAngle S) L N Px Pz mMid
        fa ![ra 0, ra 1, ra 2 + t]).Mp) tgφ.dMp 0 := by
  intro G Gr tg0 tg1 tg2 tgφ
  have hdir (e : Fin 3 → ℝ) :
      HasDerivAt (fun t : ℝ ↦ fa + t • e) e 0 := by
    rw [hasDerivAt_pi]; intro k
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e k)).const_add (fa k)
  have hball0 (e : Fin 3 → ℝ) : ZieglerMidpointsInBall S N Px Pz (fa + (0 : ℝ) • e) := by
    simpa using hball
  have hra_eta : ![ra 0, ra 1, ra 2] = ra := by rw [← vec3_def, vec3_eta]
  have hd0 := (hasDerivAt_zieglerFDLoop hS L N Px Pz mMid (ra 0) (ra 1)
    (hdir ![1, 0, 0]) (hasDerivAt_const (0 : ℝ) (ra 2)) (hball0 ![1, 0, 0])).2.2.2.1
  have hd1 := (hasDerivAt_zieglerFDLoop hS L N Px Pz mMid (ra 0) (ra 1)
    (hdir ![0, 1, 0]) (hasDerivAt_const (0 : ℝ) (ra 2)) (hball0 ![0, 1, 0])).2.2.2.1
  have hd2 := (hasDerivAt_zieglerFDLoop hS L N Px Pz mMid (ra 0) (ra 1)
    (hdir ![0, 0, 1]) (hasDerivAt_const (0 : ℝ) (ra 2)) (hball0 ![0, 0, 1])).2.2.2.1
  have hdφ := (hasDerivAt_zieglerFDLoop hS L N Px Pz mMid (ra 0) (ra 1)
    (hasDerivAt_const (0 : ℝ) fa) ((hasDerivAt_id (0 : ℝ)).const_add (ra 2))
    (by simpa using hball)).2.2.2.1
  simp only [zero_smul, add_zero, id_eq, hra_eta] at hd0 hd1 hd2 hdφ
  refine ⟨?_, ?_, ?_, ?_, hd0, hd1, hd2, hdφ⟩
  · ext k; fin_cases k <;> simp [G, zieglerDiscreteForceJac_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, tg0]
  · ext k; fin_cases k <;> simp [G, zieglerDiscreteForceJac_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, tg1]
  · ext k; fin_cases k <;> simp [G, zieglerDiscreteForceJac_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, tg2]
  · ext k; fin_cases k <;> simp [Gr, zieglerDiscreteCoordJac_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, tgφ]

/-- **Erratum 2B counterexample**: on the positive isotropic rectangular cross section
`S = SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1` with `L = 1`, `N = 1`, zero distributed
loads, axial force `fa0 = ![1 / 10, 0, 0]` (`Ñ = -1 / 10 ≠ 0`, `Q^* = 0`, `χ_{1/2} = 0`,
`F' = 73 / 300 > 0`), `ra0 = 0`, and `M_{ab}`-column seed `dfa = ![0, 0, 1]`, `dφa = 0`:
1. The true midpoint shear-angle derivative along `fa(t) = ![1 / 10, 0, t]` is `162 / 73 ≠ 0`,
   whereas `zieglerDChiPrinted` (using `dφ_a = 0` in place of `dφ_{1/2} = -6`) evaluates to `0`.
2. The true Jacobian entry `∂(g_1) / ∂M_{ab} = ∂z_1 / ∂M_{ab}` is `540 / 73` (computed exactly by
   `zieglerFDTangentLoop`), whereas `zieglerFDTangentStepPrinted` yields `27 / 5 ≠ 540 / 73`. -/
theorem ziegler_erratum_2B_counterexample :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let fa0 : Fin 3 → ℝ := ![1 / 10, 0, 0]
    let dfa : Fin 3 → ℝ := ![0, 0, 1]
    let φh : ℝ → ℝ := fun t ↦ -t / S.bending * (1 / 2)
    let tg_true := zieglerFDTangentLoop S 1 1 0 0 0 fa0 0 dfa 0
    let tg_printed := zieglerFDTangentStepPrinted S 1 0 0 0 fa0 0 dfa 0
      (zieglerFDInit fa0 0) (zieglerFDTangentInit dfa 0)
    S.IsPositive ∧
      ZieglerMidpointsInBall S 1 0 0 fa0 ∧
      HasDerivAt (fun t ↦ zieglerImplicitShearAngle S (φh t) (1 / 10) 0) (162 / 73) 0 ∧
      zieglerDChiPrinted S (1 / 10) 0 0 0 0 0 0 = 0 ∧
      (162 / 73 : ℝ) ≠ zieglerDChiPrinted S (1 / 10) 0 0 0 0 0 0 ∧
      HasDerivAt (fun t ↦ zieglerDiscreteShootingMap S 1 1 0 0 0 ![1 / 10, 0, t] 0 1)
        (540 / 73) 0 ∧
      tg_true.dz = 540 / 73 ∧
      tg_printed.dz = 27 / 5 ∧
      tg_printed.dz ≠ tg_true.dz := by
  intro S fa0 dfa φh tg_true tg_printed
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular one_pos (by norm_num) one_pos one_pos
  have hSval : S.axial = 1 ∧ S.shear = 1 / 3 ∧ S.bending = 1 / 12 := by
    dsimp only [S]
    simp only [SectionStiffness.isotropicRectangular_axial,
      SectionStiffness.isotropicRectangular_shear,
      SectionStiffness.isotropicRectangular_bending]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq : sqrt ((1 / 10 : ℝ) ^ 2 + 0 ^ 2) = 1 / 10 := by
    rw [show (1 / 10 : ℝ) ^ 2 + 0 ^ 2 = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hF'1 : sqrt ((1 / 10 : ℝ) ^ 2 + 0 ^ 2) + ((1 / 10 : ℝ) ^ 2 + 0 ^ 2) / S.axial <
      S.shear := by
    rw [hsq, hSval.1, hSval.2.1]; norm_num
  have hBnd1 : sqrt ((1 / 10 : ℝ) ^ 2 + 0 ^ 2) *
      (1 + sqrt ((1 / 10 : ℝ) ^ 2 + 0 ^ 2) / S.axial) < S.shear * (Real.pi / 2) := by
    rw [hsq, hSval.1, hSval.2.1]; linarith
  have hball : ZieglerMidpointsInBall S 1 0 0 fa0 := by
    rw [ZieglerMidpointsInBall_def]
    intro i hi
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi
    subst hi0
    simpa [fa0] using And.intro hF'1 hBnd1
  have hχ0 : zieglerImplicitShearAngle S 0 (1 / 10) 0 = 0 := by
    refine (zieglerImplicitShearAngle_eq_iff hS 0 (1 / 10) 0 hF'1 hBnd1
      ⟨by linarith, by linarith⟩).mpr ?_
    simp [zieglerShearResidual_def]
  have hdφh : HasDerivAt φh (-6) 0 := by
    have hEq : φh = fun t : ℝ ↦ (-6 : ℝ) * t := by
      ext t; dsimp [φh]; rw [hSval.2.2]; ring
    rw [hEq]
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)
  have hdχ : HasDerivAt (fun t ↦ zieglerImplicitShearAngle S (φh t) (1 / 10) 0) (162 / 73) 0 := by
    have hd := hasDerivAt_zieglerImplicitShearAngle hS hdφh
      (hasDerivAt_const (0 : ℝ) (1 / 10 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hF'1 hBnd1
    have hφh0 : φh 0 = 0 := by dsimp [φh]; ring
    have hval : zieglerDChi S (1 / 10) 0 (φh 0)
        (zieglerImplicitShearAngle S (φh 0) (1 / 10) 0) 0 0 (-6) = 162 / 73 := by
      rw [hφh0, hχ0, zieglerDChi_def, zieglerMidStretch_def, zieglerMidFDeriv_def,
        zieglerMidFN_def, zieglerMidFQ_def, hSval.1, hSval.2.1]
      simp only [sub_zero, Real.cos_zero, Real.sin_zero]
      norm_num
    exact hd.congr_deriv hval
  have hpr0 : zieglerDChiPrinted S (1 / 10) 0 0 0 0 0 0 = 0 := by
    rw [zieglerDChiPrinted_def, zieglerDChi_def, zieglerMidStretch_def, zieglerMidFDeriv_def,
      zieglerMidFN_def, zieglerMidFQ_def, hSval.1, hSval.2.1]
    simp only [sub_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  have htg_true : tg_true.dz = 540 / 73 := by
    dsimp only [tg_true]
    rw [zieglerFDTangentLoop_def]
    simp only [Nat.cast_one, div_one, zieglerFDTangentLoopAux_succ, zieglerFDTangentLoopAux_zero,
      zieglerFDLoopAux_zero, zieglerFDTangentStep_def, zieglerFDInit_φ, zieglerFDInit_M,
      zieglerFDTangentInit_def, fa0, dfa, Pi.zero_apply, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show (0 : ℝ) + -0 / S.bending * (1 / 2) = 0 by ring, hχ0,
      zieglerDChi_def, zieglerMidStretch_def, zieglerMidFDeriv_def,
      zieglerMidFN_def, zieglerMidFQ_def, hSval.1, hSval.2.1, hSval.2.2]
    simp only [sub_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  have htg_printed : tg_printed.dz = 27 / 5 := by
    dsimp only [tg_printed, fa0, dfa]
    rw [zieglerFDTangentStepPrinted_def]
    simp only [zieglerFDInit_φ, zieglerFDInit_M, zieglerFDTangentInit_def, Pi.zero_apply,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [show (0 : ℝ) + -0 / S.bending * (1 / 2) = 0 by ring, hχ0, hpr0,
      zieglerMidStretch_def, zieglerMidFQ_def, zieglerMidFN_def, hSval.1, hSval.2.2]
    simp only [sub_zero, Real.cos_zero, Real.sin_zero]
    norm_num
  have hfa_curve : HasDerivAt (fun t : ℝ ↦ ![(1 / 10 : ℝ), 0, t]) dfa 0 := by
    rw [hasDerivAt_pi]; intro k; fin_cases k
    · exact hasDerivAt_const (0 : ℝ) (1 / 10 : ℝ)
    · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · exact hasDerivAt_id (0 : ℝ)
  have hdz_deriv : HasDerivAt
      (fun t ↦ zieglerDiscreteShootingMap S 1 1 0 0 0 ![1 / 10, 0, t] 0 1) (540 / 73) 0 := by
    have hd := (hasDerivAt_zieglerFDLoop hS 1 1 0 0 0 0 0 hfa_curve
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)) hball).2.1
    have h0eq : (![(0 : ℝ), 0, 0] : Fin 3 → ℝ) = 0 := by rw [← vec3_def, vec3_zero]
    simp only [h0eq] at hd
    exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
      simp [zieglerDiscreteShootingMap_def])).congr_deriv htg_true
  exact ⟨hS, hball, hdχ, hpr0, by rw [hpr0]; norm_num, hdz_deriv, htg_true, htg_printed,
    by rw [htg_printed, htg_true]; norm_num⟩

/-- Concrete multi-segment (`N = 2`) joint-hypothesis non-vacuity witness for
`hasFDerivAt_zieglerDiscreteShootingMap` under combined nonzero axial, shear, and moment end forces
`fa = ![1 / 20, -1 / 20, 1 / 30]` on `SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1`. -/
theorem nonvacuity_zieglerDiscreteShootingMap_fderiv :
    let S := SectionStiffness.isotropicRectangular 1 (1 / 4) 1 1
    let fa : Fin 3 → ℝ := ![1 / 20, -1 / 20, 1 / 30]
    let ra : Fin 3 → ℝ := ![0, 0, 1 / 10]
    S.IsPositive ∧
      ZieglerMidpointsInBall S 2 0 0 fa ∧
      HasFDerivAt
        (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ zieglerDiscreteShootingMap S 1 2 0 0 0 p.1 p.2)
        ((LinearMap.toContinuousLinearMap
            (Matrix.mulVecLin (zieglerDiscreteForceJac S 1 2 0 0 0 fa ra))).coprod
          (LinearMap.toContinuousLinearMap
            (Matrix.mulVecLin (zieglerDiscreteCoordJac S 1 2 0 0 0 fa ra))))
        (fa, ra) := by
  intro S fa ra
  have hS : S.IsPositive :=
    SectionStiffness.isPositive_isotropicRectangular one_pos (by norm_num) one_pos one_pos
  have hSval : S.axial = 1 ∧ S.shear = 1 / 3 := by
    dsimp only [S]
    simp only [SectionStiffness.isotropicRectangular_axial,
      SectionStiffness.isotropicRectangular_shear]
    exact ⟨by norm_num, by norm_num⟩
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hsq_lt : sqrt ((1 / 20 : ℝ) ^ 2 + (-1 / 20 : ℝ) ^ 2) < 1 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq_nn : 0 ≤ sqrt ((1 / 20 : ℝ) ^ 2 + (-1 / 20 : ℝ) ^ 2) := Real.sqrt_nonneg _
  have hball : ZieglerMidpointsInBall S 2 0 0 fa := by
    rw [ZieglerMidpointsInBall_def]
    intro i _
    dsimp only [fa]
    simp only [Pi.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hSval.1, hSval.2]
    exact ⟨by linarith, by nlinarith⟩
  exact ⟨hS, hball, hasFDerivAt_zieglerDiscreteShootingMap hS 1 2 0 0 0 fa ra hball⟩

end Papers.arxiv_2410_04915
end
