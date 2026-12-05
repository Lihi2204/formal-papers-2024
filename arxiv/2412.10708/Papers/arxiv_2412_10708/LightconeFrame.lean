module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nozomi Nakatsuyama, Masatomo Takahashi,
   "Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space", arXiv:2412.10708,
   https://arxiv.org/abs/2412.10708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10708.LorentzSpace

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Section 1.2 (Part 1): Lightcone Framed Curves, Moving Frame, and Frenet Equations

This module develops the moving frame, lightcone curvature invariants, Frenet–Serret equations,
and causal velocity classification for lightcone framed curves from Section 1.2 of
Nakatsuyama–Takahashi, *Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space*
(`arXiv:2412.10708`):

1. **Definitions**: `IsLightconeFramedCurve`, `IsLightconeFramedBaseCurve`, orthonormal frame
   `{nT, nS, nVec}`, and column-frame matrix `frameMat` in `SO(1, 2)`.
2. **Algebraic identities**: pseudo-orthonormality (`isPseudoOrthonormalFrame_lightcone`), cross
   products (`minkowskiCross_nT_nS`, `minkowskiCross_nVec_nT`, `minkowskiCross_nS_nVec`,
   `minkowskiCross_lp_nVec`, `minkowskiCross_lm_nVec`), and frame-basis expansions
   (`eq_orthonormal_expansion`, `eq_lightcone_expansion`, `eq_coeffs_of_eq_lightcone_combo`,
   `eq_coeffs_of_eq_orthonormal_combo`).
3. **Curvatures and Frenet equations**: `kappa1`, `kappa2`, `kappa3`, `alphaCoeff`, `betaCoeff`,
   `kappaT`, `kappaS`, `aCoeff`, `bCoeff`, smoothness on open sets, Frenet derivatives
   (`hasDerivAt_lp`, `hasDerivAt_lm`, `hasDerivAt_nVec`, `hasDerivAt_nT`, `hasDerivAt_nS`,
   `hasDerivAt_nVec_orthonormal`, `hasDerivAt_gamma_orthonormal`), and Frenet matrix
   `frenetMat`.
4. **Causal classification of `γ'(t)`**: `minkowskiInner_deriv_gamma_self`,
   `isSpacelikeVec_deriv_gamma_iff`, `isTimelikeVec_deriv_gamma_iff`, `deriv_gamma_eq_zero_iff`,
   `isLightlikeVec_deriv_gamma_iff`.

## Source correspondence

- Section 1.2: `IsLightconeFramedCurve`, `IsLightconeFramedBaseCurve`, `nT`, `nS`, `nVec`,
  `kappa1`, `kappa2`, `kappa3`, `alphaCoeff`, `betaCoeff`, `kappaT`, `kappaS`, `aCoeff`, `bCoeff`,
  `hasDerivAt_lp`, `hasDerivAt_lm`, `hasDerivAt_nVec`, `hasDerivAt_nT`, `hasDerivAt_nS`,
  `hasDerivAt_nVec_orthonormal`, `hasDerivAt_gamma_orthonormal`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Lightcone Framed Curves and Moving Frame Vectors -/

/-- A smooth map `(γ, lp, lm) : I → ℝ³₁ × Δ₄` is a **lightcone framed curve** on `I` if there
exist smooth functions `α, β : I → ℝ` with `γ'(t) = α(t) lp(t) + β(t) lm(t)` on `I`. -/
def IsLightconeFramedCurve (I : Set ℝ) (γ lp lm : ℝ → Fin 3 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ lp I ∧ ContDiffOn ℝ ∞ lm I ∧
    (∀ t ∈ I, (lp t, lm t) ∈ Delta4) ∧
    ∃ α β : ℝ → ℝ, ContDiffOn ℝ ∞ α I ∧ ContDiffOn ℝ ∞ β I ∧
      ∀ t ∈ I, HasDerivAt γ (α t • lp t + β t • lm t) t

theorem isLightconeFramedCurve_def (I : Set ℝ) (γ lp lm : ℝ → Fin 3 → ℝ) :
    IsLightconeFramedCurve I γ lp lm =
      (ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ lp I ∧ ContDiffOn ℝ ∞ lm I ∧
        (∀ t ∈ I, (lp t, lm t) ∈ Delta4) ∧
        ∃ α β : ℝ → ℝ, ContDiffOn ℝ ∞ α I ∧ ContDiffOn ℝ ∞ β I ∧
          ∀ t ∈ I, HasDerivAt γ (α t • lp t + β t • lm t) t) := rfl

theorem isLightconeFramedCurve_iff {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ} :
    IsLightconeFramedCurve I γ lp lm ↔
      ContDiffOn ℝ ∞ γ I ∧ ContDiffOn ℝ ∞ lp I ∧ ContDiffOn ℝ ∞ lm I ∧
        (∀ t ∈ I, (lp t, lm t) ∈ Delta4) ∧
        ∃ α β : ℝ → ℝ, ContDiffOn ℝ ∞ α I ∧ ContDiffOn ℝ ∞ β I ∧
          ∀ t ∈ I, HasDerivAt γ (α t • lp t + β t • lm t) t := Iff.rfl

/-- `γ` is a **lightcone framed base curve** on `I` if it admits some lightcone frame `(lp, lm)`. -/
def IsLightconeFramedBaseCurve (I : Set ℝ) (γ : ℝ → Fin 3 → ℝ) : Prop :=
  ∃ lp lm : ℝ → Fin 3 → ℝ, IsLightconeFramedCurve I γ lp lm

theorem isLightconeFramedBaseCurve_def (I : Set ℝ) (γ : ℝ → Fin 3 → ℝ) :
    IsLightconeFramedBaseCurve I γ =
      (∃ lp lm : ℝ → Fin 3 → ℝ, IsLightconeFramedCurve I γ lp lm) := rfl

theorem isLightconeFramedBaseCurve_iff {I : Set ℝ} {γ : ℝ → Fin 3 → ℝ} :
    IsLightconeFramedBaseCurve I γ ↔
      ∃ lp lm : ℝ → Fin 3 → ℝ, IsLightconeFramedCurve I γ lp lm := Iff.rfl

/-- Timelike unit frame vector `n^T = (ℓ^+ + ℓ^-) / 2`. -/
def nT (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := (1 / 2 : ℝ) • (lp t + lm t)

/-- Spacelike unit frame vector `n^S = (ℓ^+ - ℓ^-) / 2`. -/
def nS (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ := (1 / 2 : ℝ) • (lp t - lm t)

/-- Spacelike normal vector `n = n^T ∧ n^S = -(1/2)(ℓ^+ ∧ ℓ^-)`. -/
def nVec (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  -(1 / 2 : ℝ) • minkowskiCross (lp t) (lm t)

theorem nT_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    nT lp lm t = (1 / 2 : ℝ) • (lp t + lm t) := rfl

theorem nS_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    nS lp lm t = (1 / 2 : ℝ) • (lp t - lm t) := rfl

theorem nVec_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    nVec lp lm t = -(1 / 2 : ℝ) • minkowskiCross (lp t) (lm t) := rfl

theorem nT_add_nS (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    nT lp lm t + nS lp lm t = lp t := by
  ext i; simp [nT_def, nS_def]; ring

theorem nT_sub_nS (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    nT lp lm t - nS lp lm t = lm t := by
  ext i; simp [nT_def, nS_def]; ring

section MovingFrameAlgebra

variable {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}

theorem nT_nS_mem_Delta1 (h : (lp t, lm t) ∈ Delta4) : (nT lp lm t, nS lp lm t) ∈ Delta1 := by
  have h1 : (nT lp lm t, nS lp lm t) = phiMap (lp t, lm t) := rfl
  rw [h1]
  exact phiMap_mem_Delta1 h

theorem minkowskiInner_nT_self (h : (lp t, lm t) ∈ Delta4) :
    minkowskiInner (nT lp lm t) (nT lp lm t) = -1 := (nT_nS_mem_Delta1 h).1

theorem minkowskiInner_nS_self (h : (lp t, lm t) ∈ Delta4) :
    minkowskiInner (nS lp lm t) (nS lp lm t) = 1 := (nT_nS_mem_Delta1 h).2.1

theorem minkowskiInner_nT_nS (h : (lp t, lm t) ∈ Delta4) :
    minkowskiInner (nT lp lm t) (nS lp lm t) = 0 := (nT_nS_mem_Delta1 h).2.2

theorem minkowskiInner_nVec_self (h : (lp t, lm t) ∈ Delta4) :
    minkowskiInner (nVec lp lm t) (nVec lp lm t) = 1 := by
  rw [nVec_def, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_minkowskiCross_self, h.1.2, h.2.1.2, h.2.2]
  norm_num

theorem nVec_mem_S2_1 (h : (lp t, lm t) ∈ Delta4) : nVec lp lm t ∈ S2_1 :=
  minkowskiInner_nVec_self h

theorem minkowskiInner_lp_nVec (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    minkowskiInner (lp t) (nVec lp lm t) = 0 := by
  rw [nVec_def, minkowskiInner_smul_right, minkowskiInner_comm,
    minkowskiInner_minkowskiCross_left, mul_zero]

theorem minkowskiInner_lm_nVec (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    minkowskiInner (lm t) (nVec lp lm t) = 0 := by
  rw [nVec_def, minkowskiInner_smul_right, minkowskiInner_comm,
    minkowskiInner_minkowskiCross_right, mul_zero]

theorem minkowskiInner_nT_nVec (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    minkowskiInner (nT lp lm t) (nVec lp lm t) = 0 := by
  rw [nT_def, minkowskiInner_smul_left, minkowskiInner_add_left,
    minkowskiInner_lp_nVec, minkowskiInner_lm_nVec, add_zero, mul_zero]

theorem minkowskiInner_nS_nVec (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    minkowskiInner (nS lp lm t) (nVec lp lm t) = 0 := by
  rw [nS_def, minkowskiInner_smul_left, minkowskiInner_sub_left,
    minkowskiInner_lp_nVec, minkowskiInner_lm_nVec, sub_zero, mul_zero]

theorem isPseudoOrthonormalFrame_lightcone (h : (lp t, lm t) ∈ Delta4) :
    PseudoEuclidean.IsPseudoOrthonormalFrame lorentzSign lorentzSign
      ![nT lp lm t, nS lp lm t, nVec lp lm t] := by
  refine ⟨isCausalSignVec_lorentzSign, fun a b ↦ ?_⟩
  change minkowskiInner (![nT lp lm t, nS lp lm t, nVec lp lm t] a)
      (![nT lp lm t, nS lp lm t, nVec lp lm t] b) =
    if a = b then lorentzSign a else 0
  fin_cases a <;> fin_cases b <;> dsimp
  · exact minkowskiInner_nT_self h
  · exact minkowskiInner_nT_nS h
  · exact minkowskiInner_nT_nVec lp lm t
  · rw [minkowskiInner_comm]; exact minkowskiInner_nT_nS h
  · exact minkowskiInner_nS_self h
  · exact minkowskiInner_nS_nVec lp lm t
  · rw [minkowskiInner_comm]; exact minkowskiInner_nT_nVec lp lm t
  · rw [minkowskiInner_comm]; exact minkowskiInner_nS_nVec lp lm t
  · exact minkowskiInner_nVec_self h

theorem minkowskiCross_lp_lm (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    minkowskiCross (lp t) (lm t) = (-2 : ℝ) • nVec lp lm t := by
  rw [nVec_def, smul_smul]; norm_num

theorem minkowskiCross_nT_nS (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    minkowskiCross (nT lp lm t) (nS lp lm t) = nVec lp lm t := by
  rw [nT_def, nS_def, minkowskiCross_smul_left, minkowskiCross_smul_right,
    minkowskiCross_add_left, minkowskiCross_sub_right, minkowskiCross_sub_right,
    minkowskiCross_self, minkowskiCross_self, zero_sub, sub_zero,
    minkowskiCross_antisymm (lm t) (lp t)]
  rw [nVec_def]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem minkowskiCross_nVec_nT (h : (lp t, lm t) ∈ Delta4) :
    minkowskiCross (nVec lp lm t) (nT lp lm t) = nS lp lm t :=
  (minkowskiCross_cyclic_of_unit_timelike_spacelike (minkowskiInner_nT_self h)
    (minkowskiInner_nS_self h) (minkowskiInner_nT_nS h) (minkowskiCross_nT_nS lp lm t).symm).1

theorem minkowskiCross_nS_nVec (h : (lp t, lm t) ∈ Delta4) :
    minkowskiCross (nS lp lm t) (nVec lp lm t) = -nT lp lm t :=
  (minkowskiCross_cyclic_of_unit_timelike_spacelike (minkowskiInner_nT_self h)
    (minkowskiInner_nS_self h) (minkowskiInner_nT_nS h) (minkowskiCross_nT_nS lp lm t).symm).2

theorem minkowskiCross_lp_nVec (h : (lp t, lm t) ∈ Delta4) :
    minkowskiCross (lp t) (nVec lp lm t) = -lp t := by
  rw [← nT_add_nS lp lm t, minkowskiCross_add_left,
    minkowskiCross_antisymm (nT lp lm t), minkowskiCross_nVec_nT h,
    minkowskiCross_nS_nVec h]
  abel

theorem minkowskiCross_lm_nVec (h : (lp t, lm t) ∈ Delta4) :
    minkowskiCross (lm t) (nVec lp lm t) = lm t := by
  rw [← nT_sub_nS lp lm t, minkowskiCross_sub_left,
    minkowskiCross_antisymm (nT lp lm t), minkowskiCross_nVec_nT h,
    minkowskiCross_nS_nVec h]
  abel

theorem eq_orthonormal_expansion (h : (lp t, lm t) ∈ Delta4) (w : Fin 3 → ℝ) :
    w = (-minkowskiInner w (nT lp lm t)) • nT lp lm t +
      minkowskiInner w (nS lp lm t) • nS lp lm t +
      minkowskiInner w (nVec lp lm t) • nVec lp lm t := by
  have he := PseudoEuclidean.eq_sum_dualOneForm_smul isCausalSignVec_lorentzSign
    (isPseudoOrthonormalFrame_lightcone h) w
  rw [Fin.sum_univ_three] at he
  simp only [PseudoEuclidean.dualOneForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, lorentzSign_zero, lorentzSign_one, lorentzSign_two, one_mul,
    neg_one_mul] at he
  convert he using 1
  simp only [minkowskiInner_def, PseudoEuclidean.signedInner_comm lorentzSign w]
  abel

theorem eq_lightcone_expansion (h : (lp t, lm t) ∈ Delta4) (w : Fin 3 → ℝ) :
    w = (-(1 / 2 : ℝ) * minkowskiInner w (lm t)) • lp t +
      (-(1 / 2 : ℝ) * minkowskiInner w (lp t)) • lm t +
      minkowskiInner w (nVec lp lm t) • nVec lp lm t := by
  conv_lhs => rw [eq_orthonormal_expansion h w]
  have h1 : (-minkowskiInner w (nT lp lm t)) • nT lp lm t +
      minkowskiInner w (nS lp lm t) • nS lp lm t =
      (-(1 / 2 : ℝ) * minkowskiInner w (lm t)) • lp t +
      (-(1 / 2 : ℝ) * minkowskiInner w (lp t)) • lm t := by
    ext i
    simp only [nT_def, nS_def, minkowskiInner_smul_right, minkowskiInner_add_right,
      minkowskiInner_sub_right, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1]

theorem eq_coeffs_of_eq_lightcone_combo (h : (lp t, lm t) ∈ Delta4)
    {w : Fin 3 → ℝ} {a b c : ℝ}
    (hw : w = a • lp t + b • lm t + c • nVec lp lm t) :
    a = -(1 / 2 : ℝ) * minkowskiInner w (lm t) ∧
      b = -(1 / 2 : ℝ) * minkowskiInner w (lp t) ∧
      c = minkowskiInner w (nVec lp lm t) := by
  have ha : minkowskiInner w (lm t) = -2 * a := by
    rw [hw, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, h.2.1.2, h.2.2,
      minkowskiInner_comm (nVec lp lm t), minkowskiInner_lm_nVec]
    ring
  have hb : minkowskiInner w (lp t) = -2 * b := by
    rw [hw, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, h.1.2,
      minkowskiInner_comm (lm t), h.2.2, minkowskiInner_comm (nVec lp lm t),
      minkowskiInner_lp_nVec]
    ring
  have hc : minkowskiInner w (nVec lp lm t) = c := by
    rw [hw, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_lp_nVec,
      minkowskiInner_lm_nVec, minkowskiInner_nVec_self h]
    ring
  exact ⟨by linarith, by linarith, hc.symm⟩

theorem eq_coeffs_of_eq_orthonormal_combo (h : (lp t, lm t) ∈ Delta4)
    {w : Fin 3 → ℝ} {a b c : ℝ}
    (hw : w = a • nT lp lm t + b • nS lp lm t + c • nVec lp lm t) :
    a = -minkowskiInner w (nT lp lm t) ∧
      b = minkowskiInner w (nS lp lm t) ∧
      c = minkowskiInner w (nVec lp lm t) := by
  have ha : minkowskiInner w (nT lp lm t) = -a := by
    rw [hw, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_nT_self h,
      minkowskiInner_comm (nS lp lm t), minkowskiInner_nT_nS h,
      minkowskiInner_comm (nVec lp lm t), minkowskiInner_nT_nVec]
    ring
  have hb : minkowskiInner w (nS lp lm t) = b := by
    rw [hw, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_nT_nS h,
      minkowskiInner_nS_self h, minkowskiInner_comm (nVec lp lm t), minkowskiInner_nS_nVec]
    ring
  have hc : minkowskiInner w (nVec lp lm t) = c := by
    rw [hw, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
      minkowskiInner_smul_left, minkowskiInner_smul_left, minkowskiInner_nT_nVec,
      minkowskiInner_nS_nVec, minkowskiInner_nVec_self h]
    ring
  exact ⟨by linarith, hb.symm, hc.symm⟩

/-- Column-frame matrix `[n^T(t) | n^S(t) | n(t)]` in `SO(1, 2)`. -/
def frameMat (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![nT lp lm t, nS lp lm t, nVec lp lm t])ᵀ

theorem frameMat_mulVec_basis (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    frameMat lp lm t *ᵥ ![1, 0, 0] = nT lp lm t ∧
      frameMat lp lm t *ᵥ ![0, 1, 0] = nS lp lm t ∧
      frameMat lp lm t *ᵥ ![0, 0, 1] = nVec lp lm t := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; simp [frameMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three])

theorem frameMat_mem_SO12 (h : (lp t, lm t) ∈ Delta4) : frameMat lp lm t ∈ SO12 := by
  refine ⟨?_, ?_⟩
  · rw [O12.mem_iff]
    ext a b
    have hmul : ((frameMat lp lm t)ᵀ * ZMat * frameMat lp lm t) a b =
        minkowskiInner (![nT lp lm t, nS lp lm t, nVec lp lm t] a)
          (![nT lp lm t, nS lp lm t, nVec lp lm t] b) := by
      simp only [frameMat, Matrix.transpose_transpose, Matrix.mul_apply,
        ZMat_def, Matrix.diagonal_apply, Fin.sum_univ_three, minkowskiInner_apply,
        lorentzSign_zero, lorentzSign_one, lorentzSign_two]
      simp [Matrix.transpose_apply]
    rw [hmul]
    fin_cases a <;> fin_cases b <;> dsimp
    · rw [minkowskiInner_nT_self h]; norm_num [ZMat_def]
    · rw [minkowskiInner_nT_nS h]; norm_num [ZMat_def]
    · rw [minkowskiInner_nT_nVec]; norm_num [ZMat_def]
    · rw [minkowskiInner_comm, minkowskiInner_nT_nS h]; norm_num [ZMat_def]
    · rw [minkowskiInner_nS_self h]; norm_num [ZMat_def]
    · rw [minkowskiInner_nS_nVec]; norm_num [ZMat_def]
    · rw [minkowskiInner_comm, minkowskiInner_nT_nVec]; norm_num [ZMat_def]
    · rw [minkowskiInner_comm, minkowskiInner_nS_nVec]; norm_num [ZMat_def]
    · rw [minkowskiInner_nVec_self h]; norm_num [ZMat_def]
  · change (Matrix.of ![nT lp lm t, nS lp lm t, nVec lp lm t])ᵀ.det = 1
    rw [Matrix.det_transpose]
    change Matrix.det ![nT lp lm t, nS lp lm t, nVec lp lm t] = 1
    rw [← minkowskiInner_minkowskiCross_eq_det, minkowskiCross_nS_nVec h,
      minkowskiInner_neg_right, minkowskiInner_nT_self h, neg_neg]

end MovingFrameAlgebra

/-! ### 2. Curvature Invariants, Smoothness, and Frenet Equations -/

/-- Lightcone curvature `κ₁(t) = -(1/2) ⟨(ℓ^+)'(t), ℓ^-(t)⟩`. -/
def kappa1 (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * minkowskiInner (deriv lp t) (lm t)

/-- Lightcone curvature `κ₂(t) = (1/2) ⟨(ℓ^-)'(t), n(t)⟩`. -/
def kappa2 (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * minkowskiInner (deriv lm t) (nVec lp lm t)

/-- Lightcone curvature `κ₃(t) = (1/2) ⟨(ℓ^+)'(t), n(t)⟩`. -/
def kappa3 (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * minkowskiInner (deriv lp t) (nVec lp lm t)

/-- Velocity coefficient `α(t) = -(1/2) ⟨γ'(t), ℓ^-(t)⟩`. -/
def alphaCoeff (γ lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * minkowskiInner (deriv γ t) (lm t)

/-- Velocity coefficient `β(t) = -(1/2) ⟨γ'(t), ℓ^+(t)⟩`. -/
def betaCoeff (γ lp : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * minkowskiInner (deriv γ t) (lp t)

/-- Orthonormal curvature `κ^T = κ₂ + κ₃`. -/
def kappaT (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  kappa2 lp lm t + kappa3 lp lm t

/-- Orthonormal curvature `κ^S = κ₂ - κ₃`. -/
def kappaS (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  kappa2 lp lm t - kappa3 lp lm t

/-- Orthonormal velocity coefficient `a = α + β`. -/
def aCoeff (γ lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  alphaCoeff γ lm t + betaCoeff γ lp t

/-- Orthonormal velocity coefficient `b = α - β`. -/
def bCoeff (γ lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : ℝ :=
  alphaCoeff γ lm t - betaCoeff γ lp t

theorem kappa1_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappa1 lp lm t = -(1 / 2 : ℝ) * minkowskiInner (deriv lp t) (lm t) := rfl

theorem kappa2_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappa2 lp lm t = (1 / 2 : ℝ) * minkowskiInner (deriv lm t) (nVec lp lm t) := rfl

theorem kappa3_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappa3 lp lm t = (1 / 2 : ℝ) * minkowskiInner (deriv lp t) (nVec lp lm t) := rfl

theorem alphaCoeff_def (γ lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    alphaCoeff γ lm t = -(1 / 2 : ℝ) * minkowskiInner (deriv γ t) (lm t) := rfl

theorem betaCoeff_def (γ lp : ℝ → Fin 3 → ℝ) (t : ℝ) :
    betaCoeff γ lp t = -(1 / 2 : ℝ) * minkowskiInner (deriv γ t) (lp t) := rfl

theorem kappaT_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappaT lp lm t = kappa2 lp lm t + kappa3 lp lm t := rfl

theorem kappaS_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    kappaS lp lm t = kappa2 lp lm t - kappa3 lp lm t := rfl

theorem aCoeff_def (γ lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    aCoeff γ lp lm t = alphaCoeff γ lm t + betaCoeff γ lp t := rfl

theorem bCoeff_def (γ lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    bCoeff γ lp lm t = alphaCoeff γ lm t - betaCoeff γ lp t := rfl

theorem contDiffOn_nT {m : WithTop ℕ∞} {I : Set ℝ} {lp lm : ℝ → Fin 3 → ℝ}
    (hlp : ContDiffOn ℝ m lp I) (hlm : ContDiffOn ℝ m lm I) :
    ContDiffOn ℝ m (nT lp lm) I :=
  (hlp.add hlm).const_smul (1 / 2 : ℝ)

theorem contDiffOn_nS {m : WithTop ℕ∞} {I : Set ℝ} {lp lm : ℝ → Fin 3 → ℝ}
    (hlp : ContDiffOn ℝ m lp I) (hlm : ContDiffOn ℝ m lm I) :
    ContDiffOn ℝ m (nS lp lm) I :=
  (hlp.sub hlm).const_smul (1 / 2 : ℝ)

theorem contDiffOn_nVec {m : WithTop ℕ∞} {I : Set ℝ} {lp lm : ℝ → Fin 3 → ℝ}
    (hlp : ContDiffOn ℝ m lp I) (hlm : ContDiffOn ℝ m lm I) :
    ContDiffOn ℝ m (nVec lp lm) I :=
  (contDiffOn_minkowskiCross hlp hlm).const_smul (-(1 / 2 : ℝ))

theorem contDiffOn_kappa1 {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (kappa1 lp lm) I :=
  contDiffOn_const.mul (contDiffOn_minkowskiInner (h.2.1.deriv_of_isOpen hI le_rfl) h.2.2.1)

theorem contDiffOn_kappa2 {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (kappa2 lp lm) I :=
  contDiffOn_const.mul (contDiffOn_minkowskiInner (h.2.2.1.deriv_of_isOpen hI le_rfl)
    (contDiffOn_nVec h.2.1 h.2.2.1))

theorem contDiffOn_kappa3 {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (kappa3 lp lm) I :=
  contDiffOn_const.mul (contDiffOn_minkowskiInner (h.2.1.deriv_of_isOpen hI le_rfl)
    (contDiffOn_nVec h.2.1 h.2.2.1))

theorem contDiffOn_alphaCoeff {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (alphaCoeff γ lm) I :=
  contDiffOn_const.mul (contDiffOn_minkowskiInner (h.1.deriv_of_isOpen hI le_rfl) h.2.2.1)

theorem contDiffOn_betaCoeff {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (betaCoeff γ lp) I :=
  contDiffOn_const.mul (contDiffOn_minkowskiInner (h.1.deriv_of_isOpen hI le_rfl) h.2.1)

theorem contDiffOn_kappaT {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (kappaT lp lm) I :=
  (contDiffOn_kappa2 hI h).add (contDiffOn_kappa3 hI h)

theorem contDiffOn_kappaS {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (kappaS lp lm) I :=
  (contDiffOn_kappa2 hI h).sub (contDiffOn_kappa3 hI h)

theorem contDiffOn_aCoeff {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (aCoeff γ lp lm) I :=
  (contDiffOn_alphaCoeff hI h).add (contDiffOn_betaCoeff hI h)

theorem contDiffOn_bCoeff {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) : ContDiffOn ℝ ∞ (bCoeff γ lp lm) I :=
  (contDiffOn_alphaCoeff hI h).sub (contDiffOn_betaCoeff hI h)

theorem eq_alpha_beta_of_hasDerivAt {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) {γ : ℝ → Fin 3 → ℝ} {α' β' : ℝ}
    (hγ : HasDerivAt γ (α' • lp t + β' • lm t) t) :
    α' = alphaCoeff γ lm t ∧ β' = betaCoeff γ lp t := by
  have h1 := eq_coeffs_of_eq_lightcone_combo h4 (w := deriv γ t) (a := α') (b := β') (c := 0)
    (by rw [hγ.deriv, zero_smul, add_zero])
  exact ⟨h1.1, h1.2.1⟩

theorem alphaCoeff_eq_of_isLightconeFramedCurve {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) :
    ∀ t ∈ I, HasDerivAt γ (alphaCoeff γ lm t • lp t + betaCoeff γ lp t • lm t) t := by
  obtain ⟨α, β, _, _, hγ⟩ := h.2.2.2.2
  intro t ht
  have heq := eq_alpha_beta_of_hasDerivAt (h.2.2.2.1 t ht) (hγ t ht)
  rw [← heq.1, ← heq.2]
  exact hγ t ht

theorem lightcone_deriv_inner_rels {I : Set ℝ} (hI : IsOpen I)
    {lp lm : ℝ → Fin 3 → ℝ} (hlp : ContDiffOn ℝ ∞ lp I) (hlm : ContDiffOn ℝ ∞ lm I)
    (h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4) {t : ℝ} (ht : t ∈ I) :
    minkowskiInner (deriv lp t) (lp t) = 0 ∧
      minkowskiInner (deriv lm t) (lm t) = 0 ∧
      minkowskiInner (deriv lp t) (lm t) + minkowskiInner (lp t) (deriv lm t) = 0 := by
  have hdp : HasDerivAt lp (deriv lp t) t :=
    (hlp.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht) |>.hasDerivAt
  have hdm : HasDerivAt lm (deriv lm t) t :=
    (hlm.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht) |>.hasDerivAt
  have h0p : HasDerivAt (fun s ↦ minkowskiInner (lp s) (lp s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (h4 s hs).1.2)
  have h0m : HasDerivAt (fun s ↦ minkowskiInner (lm s) (lm s)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (h4 s hs).2.1.2)
  have h0pm : HasDerivAt (fun s ↦ minkowskiInner (lp s) (lm s)) 0 t :=
    (hasDerivAt_const t (-2 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs ↦ (h4 s hs).2.2)
  have hp := (hasDerivAt_minkowskiInner hdp hdp).unique h0p
  rw [minkowskiInner_comm (lp t) (deriv lp t)] at hp
  have hm := (hasDerivAt_minkowskiInner hdm hdm).unique h0m
  rw [minkowskiInner_comm (lm t) (deriv lm t)] at hm
  have hpm := (hasDerivAt_minkowskiInner hdp hdm).unique h0pm
  exact ⟨by linarith, by linarith, hpm⟩

theorem hasDerivAt_lp {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt lp (kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t) t := by
  have hdp : HasDerivAt lp (deriv lp t) t :=
    (h.2.1.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht) |>.hasDerivAt
  have hrel := lightcone_deriv_inner_rels hI h.2.1 h.2.2.1 h.2.2.2.1 ht
  have hexp := eq_lightcone_expansion (h.2.2.2.1 t ht) (deriv lp t)
  rw [hrel.1, mul_zero, zero_smul, add_zero] at hexp
  have heq : deriv lp t = kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t := by
    rw [hexp, kappa1_def, kappa3_def]; congr 2; ring
  rwa [← heq]

theorem hasDerivAt_lm {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt lm ((-kappa1 lp lm t) • lm t + (2 * kappa2 lp lm t) • nVec lp lm t) t := by
  have hdm : HasDerivAt lm (deriv lm t) t :=
    (h.2.2.1.differentiableOn (by simp) t ht).differentiableAt (hI.mem_nhds ht) |>.hasDerivAt
  have hrel := lightcone_deriv_inner_rels hI h.2.1 h.2.2.1 h.2.2.2.1 ht
  have hexp := eq_lightcone_expansion (h.2.2.2.1 t ht) (deriv lm t)
  rw [hrel.2.1, mul_zero, zero_smul, zero_add] at hexp
  have heq : deriv lm t = (-kappa1 lp lm t) • lm t + (2 * kappa2 lp lm t) • nVec lp lm t := by
    rw [hexp, kappa1_def, kappa2_def, minkowskiInner_comm (deriv lm t) (lp t)]
    have : -(1 / 2 : ℝ) * minkowskiInner (lp t) (deriv lm t) =
        (1 / 2 : ℝ) * minkowskiInner (deriv lp t) (lm t) := by linarith [hrel.2.2]
    rw [this]; congr 2 <;> ring
  rwa [← heq]

theorem hasDerivAt_nVec {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (nVec lp lm) (kappa2 lp lm t • lp t + kappa3 lp lm t • lm t) t := by
  have h4 := h.2.2.2.1 t ht
  have hd := (hasDerivAt_minkowskiCross (hasDerivAt_lp hI h ht) (hasDerivAt_lm hI h ht)).const_smul
    (-(1 / 2 : ℝ))
  have hfn : -(1 / 2 : ℝ) • (fun s ↦ minkowskiCross (lp s) (lm s)) = nVec lp lm := rfl
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  rw [minkowskiCross_add_left, minkowskiCross_smul_left, minkowskiCross_smul_left,
    minkowskiCross_add_right, minkowskiCross_smul_right, minkowskiCross_smul_right,
    minkowskiCross_lp_lm, minkowskiCross_antisymm (nVec lp lm t) (lm t),
    minkowskiCross_lm_nVec h4, minkowskiCross_lp_nVec h4]
  module

theorem hasDerivAt_nT {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (nT lp lm) (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t) t := by
  have hd := ((hasDerivAt_lp hI h ht).add (hasDerivAt_lm hI h ht)).const_smul (1 / 2 : ℝ)
  have hfn : (1 / 2 : ℝ) • (lp + lm) = nT lp lm := rfl
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  rw [← nT_add_nS lp lm t, ← nT_sub_nS lp lm t, kappaT_def]
  module

theorem hasDerivAt_nS {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (nS lp lm) (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t) t := by
  have hd := ((hasDerivAt_lp hI h ht).sub (hasDerivAt_lm hI h ht)).const_smul (1 / 2 : ℝ)
  have hfn : (1 / 2 : ℝ) • (lp - lm) = nS lp lm := rfl
  rw [hfn] at hd
  refine hd.congr_deriv ?_
  rw [← nT_add_nS lp lm t, ← nT_sub_nS lp lm t, kappaS_def]
  module

theorem hasDerivAt_nVec_orthonormal {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (nVec lp lm) (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t) t := by
  refine (hasDerivAt_nVec hI h ht).congr_deriv ?_
  rw [← nT_add_nS lp lm t, ← nT_sub_nS lp lm t, kappaT_def, kappaS_def]
  module

theorem hasDerivAt_gamma_orthonormal {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt γ (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) t := by
  refine (alphaCoeff_eq_of_isLightconeFramedCurve h t ht).congr_deriv ?_
  rw [← nT_add_nS lp lm t, ← nT_sub_nS lp lm t, aCoeff_def, bCoeff_def]
  module

theorem eq_kappa_of_hasDerivAt {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) {k1 k2 k3 : ℝ}
    (hlp : HasDerivAt lp (k1 • lp t + (2 * k3) • nVec lp lm t) t)
    (hlm : HasDerivAt lm ((-k1) • lm t + (2 * k2) • nVec lp lm t) t) :
    k1 = kappa1 lp lm t ∧ k2 = kappa2 lp lm t ∧ k3 = kappa3 lp lm t := by
  have hp := eq_coeffs_of_eq_lightcone_combo h4 (w := deriv lp t) (a := k1) (b := 0) (c := 2 * k3)
    (by rw [hlp.deriv, zero_smul, add_zero])
  have hm := eq_coeffs_of_eq_lightcone_combo h4 (w := deriv lm t) (a := 0) (b := -k1) (c := 2 * k2)
    (by rw [hlm.deriv, zero_smul, zero_add])
  exact ⟨hp.1, by linarith [hm.2.2, kappa2_def lp lm t], by linarith [hp.2.2, kappa3_def lp lm t]⟩

theorem minkowskiInner_deriv_gamma_self {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    minkowskiInner (deriv γ t) (deriv γ t) = -4 * alphaCoeff γ lm t * betaCoeff γ lp t := by
  have hd := (alphaCoeff_eq_of_isLightconeFramedCurve h t ht).deriv
  have h4 := h.2.2.2.1 t ht
  have h1 : minkowskiInner (lp t) (lp t) = 0 := h4.1.2
  have h2 : minkowskiInner (lm t) (lm t) = 0 := h4.2.1.2
  have h12 : minkowskiInner (lp t) (lm t) = -2 := h4.2.2
  have h21 : minkowskiInner (lm t) (lp t) = -2 := by rw [minkowskiInner_comm]; exact h12
  rw [hd, minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_smul_left,
    minkowskiInner_smul_right, minkowskiInner_smul_left, minkowskiInner_smul_right,
    minkowskiInner_smul_left, minkowskiInner_smul_right, h1, h12, h21, h2]
  ring

theorem isSpacelikeVec_deriv_gamma_iff {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    IsSpacelikeVec (deriv γ t) ↔ alphaCoeff γ lm t * betaCoeff γ lp t < 0 := by
  rw [isSpacelikeVec_iff, minkowskiInner_deriv_gamma_self h ht]
  constructor <;> intro hh <;> linarith

theorem isTimelikeVec_deriv_gamma_iff {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    IsTimelikeVec (deriv γ t) ↔ 0 < alphaCoeff γ lm t * betaCoeff γ lp t := by
  rw [isTimelikeVec_iff, minkowskiInner_deriv_gamma_self h ht]
  constructor <;> intro hh <;> linarith

theorem deriv_gamma_eq_zero_iff {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    deriv γ t = 0 ↔ alphaCoeff γ lm t = 0 ∧ betaCoeff γ lp t = 0 := by
  constructor
  · intro hz
    simp [alphaCoeff_def, betaCoeff_def, hz]
  · rintro ⟨ha, hb⟩
    rw [(alphaCoeff_eq_of_isLightconeFramedCurve h t ht).deriv, ha, hb, zero_smul, zero_smul,
      add_zero]

theorem isLightlikeVec_deriv_gamma_iff {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    IsLightlikeVec (deriv γ t) ↔
      alphaCoeff γ lm t * betaCoeff γ lp t = 0 ∧
        (alphaCoeff γ lm t ≠ 0 ∨ betaCoeff γ lp t ≠ 0) := by
  rw [isLightlikeVec_iff, minkowskiInner_deriv_gamma_self h ht, Ne,
    deriv_gamma_eq_zero_iff h ht, not_and_or]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

/-- Frenet matrix `K(κ₁, κᵀ, κˢ)` for column-frame ODE `M'(t) = M(t) K(t)`. -/
def frenetMat (k1 kT kS : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, k1, kT], ![k1, 0, kS], ![kT, -kS, 0]]

theorem frenetMat_def (k1 kT kS : ℝ) :
    frenetMat k1 kT kS = ![![0, k1, kT], ![k1, 0, kS], ![kT, -kS, 0]] := rfl

theorem ZMat_frenetMat_skew (k1 kT kS : ℝ) :
    frenetMat k1 kT kS * ZMat + ZMat * (frenetMat k1 kT kS)ᵀ = 0 := by
  ext i j
  rw [Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [frenetMat, ZMat_def]

theorem trace_frenetMat (k1 kT kS : ℝ) : (frenetMat k1 kT kS).trace = 0 := by
  simp [frenetMat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]

theorem frameMat_hasDerivAt {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    ∀ i j : Fin 3, HasDerivAt (fun s ↦ frameMat lp lm s i j)
      ((frameMat lp lm t * frenetMat (kappa1 lp lm t) (kappaT lp lm t) (kappaS lp lm t)) i j)
      t := by
  have hd0 := hasDerivAt_nT hI h ht
  have hd1 := hasDerivAt_nS hI h ht
  have hd2 := hasDerivAt_nVec_orthonormal hI h ht
  intro i j
  have hi0 := (hasDerivAt_pi.mp hd0) i
  have hi1 := (hasDerivAt_pi.mp hd1) i
  have hi2 := (hasDerivAt_pi.mp hd2) i
  fin_cases j
  · refine hi0.congr_deriv ?_
    change (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t) i =
      ∑ k : Fin 3, frameMat lp lm t i k *
        frenetMat (kappa1 lp lm t) (kappaT lp lm t) (kappaS lp lm t) k 0
    rw [Fin.sum_univ_three]
    simp [frameMat, frenetMat]; ring
  · refine hi1.congr_deriv ?_
    change (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t) i =
      ∑ k : Fin 3, frameMat lp lm t i k *
        frenetMat (kappa1 lp lm t) (kappaT lp lm t) (kappaS lp lm t) k 1
    rw [Fin.sum_univ_three]
    simp [frameMat, frenetMat]; ring
  · refine hi2.congr_deriv ?_
    change (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t) i =
      ∑ k : Fin 3, frameMat lp lm t i k *
        frenetMat (kappa1 lp lm t) (kappaT lp lm t) (kappaS lp lm t) k 2
    rw [Fin.sum_univ_three]
    simp [frameMat, frenetMat]; ring

end

end Papers.arxiv_2412_10708
