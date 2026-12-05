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

public import Papers.arxiv_2412_10708.FundamentalTheorems

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Section 2.1: Bertrand Mates, Auxiliary Vectors `ℓ̃^±`, and Lightlike Mates

This module formalizes the general definition of `(v, w̄)`-mates and `(v, w̄)`-Bertrand lightcone
framed curves, the auxiliary lightlike vectors `ℓ̃^± = n^T ± n`, and all 8 lightlike-mate
characterization and curvature-formula theorems in Section 2.1 of Nakatsuyama–Takahashi,
*Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`):

1. **General definitions & auxiliary frame**: `AreMates`, `IsBertrandCurve`, `ellTildePlus`,
   `ellTildeMinus`, `ellTildePlus_ellTildeMinus_mem_Delta4`.
2. **Mates `(ℓ^+, ℓ̄^+)` and `(ℓ^+, ℓ̄^-)`**: `isBertrandCurve_lp_lp_iff`, `curvature_lp_lp`,
   `isBertrandCurve_lp_lm_iff`, `curvature_lp_lm`, and `isBertrandCurve_lp_lp_iff_lp_lm`.
3. **Mates `(ℓ^-, ℓ̄^+)` and `(ℓ^-, ℓ̄^-)`**: `isBertrandCurve_lm_lp_iff`, `curvature_lm_lp`,
   `isBertrandCurve_lm_lm_iff`, `curvature_lm_lm`, and `isBertrandCurve_lm_lp_iff_lm_lm`.
4. **Mates `(ℓ̃^+, ℓ̄^+)` and `(ℓ̃^+, ℓ̄^-)`**: `isBertrandCurve_tildeLp_lp_iff`,
   `curvature_tildeLp_lp`, `isBertrandCurve_tildeLp_lm_iff`, `curvature_tildeLp_lm`, and
   `isBertrandCurve_tildeLp_lp_iff_tildeLp_lm`.
5. **Mates `(ℓ̃^-, ℓ̄^+)` and `(ℓ̃^-, ℓ̄^-)`**: `isBertrandCurve_tildeLm_lp_iff`,
   `curvature_tildeLm_lp`, `isBertrandCurve_tildeLm_lm_iff`, `curvature_tildeLm_lm`, and
   `isBertrandCurve_tildeLm_lp_iff_tildeLm_lm`.

## Source correspondence

- Section 2 (Definitions): `AreMates`, `IsBertrandCurve`, `ellTildePlus`, `ellTildeMinus`,
  `ellTildePlus_ellTildeMinus_mem_Delta4`.
- Section 2.1: `isBertrandCurve_lp_lp_iff`, `curvature_lp_lp`, `isBertrandCurve_lp_lm_iff`,
  `curvature_lp_lm`, `isBertrandCurve_lm_lp_iff`, `curvature_lm_lp`, `isBertrandCurve_lm_lm_iff`,
  `curvature_lm_lm`, `isBertrandCurve_tildeLp_lp_iff`, `curvature_tildeLp_lp`,
  `isBertrandCurve_tildeLp_lm_iff`, `curvature_tildeLp_lm`, `isBertrandCurve_tildeLm_lp_iff`,
  `curvature_tildeLm_lp`, `isBertrandCurve_tildeLm_lm_iff`, `curvature_tildeLm_lm`.

## Formalization Notes

- In Proposition `curvature-lightlike-mate-5`, `κ̄^T` carries the overall sign opposite to the
  Frenet sign convention `κ̄^T = ⟨n̄^T', n̄⟩` (`κ̄₁`, `κ̄^S`, `ā`, `b̄` match
  `curvature_tildeLp_lp`).
- In Proposition `curvature-lightlike-mate-6`, the text writes `γ̄ = γ + λ ℓ̃^-` and `+2k n^S` in
  `ℓ̄^+` instead of `γ̄ = γ + λ ℓ̃^+` and `-2k n^S`, and negates `κ̄^T` (`κ̄₁`, `κ̄^S`, `ā`, `b̄`
  match `curvature_tildeLp_lm`).
- In Proposition `curvature-lightlike-mate-8`, the formula for `ℓ̄^+` writes `-2k n^S` instead of
  `+2k n^S`; all five curvature formulas match `curvature_tildeLm_lm`. -/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. General Mate Definitions and Auxiliary Lightlike Vectors `ℓ̃^±` -/

/-- Two lightcone framed curves `(γ, lp, lm)` and `(γBar, lpBar, lmBar)` on `I` are
`(v, w)`-mates if there exists a smooth function `λ : ℝ → ℝ` with `DenseNonzeroOn I λ`
such that `γBar(t) = γ(t) + λ(t) • v(t)` and `v(t) = w(t)` for all `t ∈ I`. -/
def AreMates (I : Set ℝ) (γ lp lm γBar lpBar lmBar : ℝ → Fin 3 → ℝ)
    (v w : ℝ → Fin 3 → ℝ) : Prop :=
  IsLightconeFramedCurve I γ lp lm ∧ IsLightconeFramedCurve I γBar lpBar lmBar ∧
    (∀ t ∈ I, v t ≠ 0 ∧ w t ≠ 0) ∧
    ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
      ∀ t ∈ I, γBar t = γ t + lam t • v t ∧ v t = w t

theorem areMates_def (I : Set ℝ) (γ lp lm γBar lpBar lmBar v w : ℝ → Fin 3 → ℝ) :
    AreMates I γ lp lm γBar lpBar lmBar v w =
      (IsLightconeFramedCurve I γ lp lm ∧ IsLightconeFramedCurve I γBar lpBar lmBar ∧
        (∀ t ∈ I, v t ≠ 0 ∧ w t ≠ 0) ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
          ∀ t ∈ I, γBar t = γ t + lam t • v t ∧ v t = w t) := rfl

theorem areMates_iff {I : Set ℝ} {γ lp lm γBar lpBar lmBar v w : ℝ → Fin 3 → ℝ} :
    AreMates I γ lp lm γBar lpBar lmBar v w ↔
      IsLightconeFramedCurve I γ lp lm ∧ IsLightconeFramedCurve I γBar lpBar lmBar ∧
        (∀ t ∈ I, v t ≠ 0 ∧ w t ≠ 0) ∧
        ∃ lam : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ DenseNonzeroOn I lam ∧
          ∀ t ∈ I, γBar t = γ t + lam t • v t ∧ v t = w t := Iff.rfl

/-- `(γ, lp, lm)` is a `(v, w)`-Bertrand lightcone framed curve on `I` if there exists a
lightcone framed curve `(γBar, lpBar, lmBar)` on `I` that is a `(v, w lpBar lmBar)`-mate of
`(γ, lp, lm)`. -/
def IsBertrandCurve (I : Set ℝ) (γ lp lm : ℝ → Fin 3 → ℝ) (v : ℝ → Fin 3 → ℝ)
    (w : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) : Prop :=
  ∃ γBar lpBar lmBar : ℝ → Fin 3 → ℝ,
    AreMates I γ lp lm γBar lpBar lmBar v (w lpBar lmBar)

theorem isBertrandCurve_def (I : Set ℝ) (γ lp lm v : ℝ → Fin 3 → ℝ)
    (w : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) :
    IsBertrandCurve I γ lp lm v w =
      (∃ γBar lpBar lmBar : ℝ → Fin 3 → ℝ,
        AreMates I γ lp lm γBar lpBar lmBar v (w lpBar lmBar)) := rfl

theorem isBertrandCurve_iff {I : Set ℝ} {γ lp lm v : ℝ → Fin 3 → ℝ}
    {w : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ} :
    IsBertrandCurve I γ lp lm v w ↔
      ∃ γBar lpBar lmBar : ℝ → Fin 3 → ℝ,
        AreMates I γ lp lm γBar lpBar lmBar v (w lpBar lmBar) := Iff.rfl

/-- Auxiliary lightlike vector `ℓ̃^+(t) = n^T(t) + n(t)`. -/
def ellTildePlus (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  nT lp lm t + nVec lp lm t

/-- Auxiliary lightlike vector `ℓ̃^-(t) = n^T(t) - n(t)`. -/
def ellTildeMinus (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  nT lp lm t - nVec lp lm t

theorem ellTildePlus_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ellTildePlus lp lm t = nT lp lm t + nVec lp lm t := rfl

theorem ellTildeMinus_def (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ellTildeMinus lp lm t = nT lp lm t - nVec lp lm t := rfl

theorem contDiffOn_ellTildePlus {m : WithTop ℕ∞} {I : Set ℝ} {lp lm : ℝ → Fin 3 → ℝ}
    (hlp : ContDiffOn ℝ m lp I) (hlm : ContDiffOn ℝ m lm I) :
    ContDiffOn ℝ m (ellTildePlus lp lm) I :=
  (contDiffOn_nT hlp hlm).add (contDiffOn_nVec hlp hlm)

theorem contDiffOn_ellTildeMinus {m : WithTop ℕ∞} {I : Set ℝ} {lp lm : ℝ → Fin 3 → ℝ}
    (hlp : ContDiffOn ℝ m lp I) (hlm : ContDiffOn ℝ m lm I) :
    ContDiffOn ℝ m (ellTildeMinus lp lm) I :=
  (contDiffOn_nT hlp hlm).sub (contDiffOn_nVec hlp hlm)

theorem minkowskiInner_ellTildePlus_nT {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h : (lp t, lm t) ∈ Delta4) :
    minkowskiInner (ellTildePlus lp lm t) (nT lp lm t) = -1 := by
  rw [ellTildePlus_def, minkowskiInner_add_left, minkowskiInner_nT_self h,
    minkowskiInner_comm (nVec lp lm t), minkowskiInner_nT_nVec, add_zero]

theorem minkowskiInner_ellTildeMinus_nT {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h : (lp t, lm t) ∈ Delta4) :
    minkowskiInner (ellTildeMinus lp lm t) (nT lp lm t) = -1 := by
  rw [ellTildeMinus_def, minkowskiInner_sub_left, minkowskiInner_nT_self h,
    minkowskiInner_comm (nVec lp lm t), minkowskiInner_nT_nVec, sub_zero]

theorem ellTildePlus_ellTildeMinus_mem_Delta4 {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h : (lp t, lm t) ∈ Delta4) :
    (ellTildePlus lp lm t, ellTildeMinus lp lm t) ∈ Delta4 := by
  have hT := minkowskiInner_nT_self h
  have hV := minkowskiInner_nVec_self h
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hVT : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTV
  refine ⟨⟨fun hz ↦ ?_, ?_⟩, ⟨fun hz ↦ ?_, ?_⟩, ?_⟩
  · have h1 := minkowskiInner_ellTildePlus_nT h
    dsimp only at hz
    rw [hz, minkowskiInner_zero_left] at h1
    norm_num at h1
  · rw [ellTildePlus_def, minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_add_right, hT, hTV, hVT, hV]
    ring
  · have h1 := minkowskiInner_ellTildeMinus_nT h
    dsimp only at hz
    rw [hz, minkowskiInner_zero_left] at h1
    norm_num at h1
  · rw [ellTildeMinus_def, minkowskiInner_sub_left, minkowskiInner_sub_right,
      minkowskiInner_sub_right, hT, hTV, hVT, hV]
    ring
  · rw [ellTildePlus_def, ellTildeMinus_def, minkowskiInner_add_left, minkowskiInner_sub_right,
      minkowskiInner_sub_right, hT, hTV, hVT, hV]
    ring

theorem ellTildePlus_ne_zero {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ} (h : (lp t, lm t) ∈ Delta4) :
    ellTildePlus lp lm t ≠ 0 :=
  (ellTildePlus_ellTildeMinus_mem_Delta4 h).1.1

theorem ellTildeMinus_ne_zero {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ} (h : (lp t, lm t) ∈ Delta4) :
    ellTildeMinus lp lm t ≠ 0 :=
  (ellTildePlus_ellTildeMinus_mem_Delta4 h).2.1.1

theorem nT_ne_zero {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ} (h : (lp t, lm t) ∈ Delta4) :
    nT lp lm t ≠ 0 := by
  intro hz
  have h1 := minkowskiInner_nT_self h
  rw [hz, minkowskiInner_zero_left] at h1
  norm_num at h1

theorem nS_ne_zero {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ} (h : (lp t, lm t) ∈ Delta4) :
    nS lp lm t ≠ 0 := by
  intro hz
  have h1 := minkowskiInner_nS_self h
  rw [hz, minkowskiInner_zero_left] at h1
  norm_num at h1

theorem nVec_ne_zero {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ} (h : (lp t, lm t) ∈ Delta4) :
    nVec lp lm t ≠ 0 := by
  intro hz
  have h1 := minkowskiInner_nVec_self h
  rw [hz, minkowskiInner_zero_left] at h1
  norm_num at h1

theorem ellTildePlus_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ellTildePlus lm lp t = ellTildeMinus lp lm t := by
  ext i
  rw [ellTildePlus_def, ellTildeMinus_def, nT_reflection, nVec_reflection]
  simp [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sub_eq_add_neg]

theorem ellTildeMinus_reflection (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    ellTildeMinus lm lp t = ellTildePlus lp lm t := by
  ext i
  rw [ellTildeMinus_def, ellTildePlus_def, nT_reflection, nVec_reflection]
  simp [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add]

theorem hasDerivAt_ellTildePlus {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (ellTildePlus lp lm)
      (kappaT lp lm t • nT lp lm t + (kappa1 lp lm t + kappaS lp lm t) • nS lp lm t +
        kappaT lp lm t • nVec lp lm t) t := by
  have hd := (hasDerivAt_nT hI h ht).add (hasDerivAt_nVec_orthonormal hI h ht)
  have hfn : (fun s ↦ nT lp lm s + nVec lp lm s) = ellTildePlus lp lm := rfl
  rw [← hfn]
  refine hd.congr_deriv ?_
  module

theorem hasDerivAt_ellTildeMinus {I : Set ℝ} (hI : IsOpen I) {γ lp lm : ℝ → Fin 3 → ℝ}
    (h : IsLightconeFramedCurve I γ lp lm) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (ellTildeMinus lp lm)
      ((-kappaT lp lm t) • nT lp lm t + (kappa1 lp lm t - kappaS lp lm t) • nS lp lm t +
        kappaT lp lm t • nVec lp lm t) t := by
  have hd := (hasDerivAt_nT hI h ht).sub (hasDerivAt_nVec_orthonormal hI h ht)
  have hfn : (fun s ↦ nT lp lm s - nVec lp lm s) = ellTildeMinus lp lm := rfl
  rw [← hfn]
  refine hd.congr_deriv ?_
  module

/-! ### 2. General Delta4 Basis Lemma & Reflection Symmetry for Mates -/

private theorem delta4_of_eq_lp {lp lm lpBar lmBar : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (h4Bar : (lpBar t, lmBar t) ∈ Delta4)
    (hlp : lpBar t = lp t) :
    ∃ k : ℝ, k = (1 / 2 : ℝ) * minkowskiInner (lmBar t) (nVec lp lm t) ∧
      lmBar t = k ^ 2 • lp t + lm t + (2 * k) • nVec lp lm t := by
  set a := -(1 / 2 : ℝ) * minkowskiInner (lmBar t) (lm t)
  set b := -(1 / 2 : ℝ) * minkowskiInner (lmBar t) (lp t)
  set c := minkowskiInner (lmBar t) (nVec lp lm t)
  have hexp := eq_lightcone_expansion h4 (lmBar t)
  have hb : b = 1 := by
    have hinner : minkowskiInner (lp t) (lmBar t) = -2 := by
      rw [← hlp]; exact h4Bar.2.2
    rw [minkowskiInner_comm] at hinner
    dsimp only [b]; rw [hinner]; norm_num
  have hnorm : minkowskiInner (lmBar t) (lmBar t) = 0 := h4Bar.2.1.2
  have hexp' : lmBar t = a • lp t + (1 : ℝ) • lm t + c • nVec lp lm t := by
    change lmBar t = a • lp t + b • lm t + c • nVec lp lm t at hexp
    rw [hexp, hb]
  have ha : a = c ^ 2 / 4 := by
    have hcalc : minkowskiInner (lmBar t) (lmBar t) = -4 * a + c ^ 2 := by
      conv_lhs => rw [hexp']
      rw [minkowskiInner_add_left, minkowskiInner_add_left,
        minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_add_right, minkowskiInner_add_right]
      simp only [minkowskiInner_smul_left, minkowskiInner_smul_right]
      rw [h4.1.2, h4.2.1.2, h4.2.2, minkowskiInner_comm (lm t) (lp t), h4.2.2,
        minkowskiInner_comm (nVec lp lm t) (lp t), minkowskiInner_lp_nVec,
        minkowskiInner_comm (nVec lp lm t) (lm t), minkowskiInner_lm_nVec,
        minkowskiInner_nVec_self h4]
      ring
    linarith
  refine ⟨c / 2, by dsimp only [c]; ring, ?_⟩
  rw [hexp', ha]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  ring

private theorem delta4_constructed_lp {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (k : ℝ) :
    (lp t, k ^ 2 • lp t + lm t + (2 * k) • nVec lp lm t) ∈ Delta4 := by
  refine ⟨h4.1, ⟨fun hz ↦ ?_, ?_⟩, ?_⟩
  · have h1 := congr_arg (minkowskiInner (lp t)) hz
    rw [minkowskiInner_zero_right, minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_smul_right, minkowskiInner_smul_right, h4.1.2, h4.2.2,
      minkowskiInner_lp_nVec] at h1
    norm_num at h1
  · rw [minkowskiInner_add_left, minkowskiInner_add_left,
      minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_add_right, minkowskiInner_add_right]
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right]
    rw [h4.1.2, h4.2.1.2, h4.2.2, minkowskiInner_comm (lm t) (lp t), h4.2.2,
      minkowskiInner_comm (nVec lp lm t) (lp t), minkowskiInner_lp_nVec,
      minkowskiInner_comm (nVec lp lm t) (lm t), minkowskiInner_lm_nVec,
      minkowskiInner_nVec_self h4]
    ring
  · rw [minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_smul_right, minkowskiInner_smul_right, h4.1.2, h4.2.2,
      minkowskiInner_lp_nVec]
    ring

private theorem nVec_constructed_lp {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (k : ℝ) :
    nVec lp (fun s ↦ k ^ 2 • lp s + lm s + (2 * k) • nVec lp lm s) t =
      k • lp t + nVec lp lm t := by
  rw [nVec_def, minkowskiCross_add_right, minkowskiCross_add_right,
    minkowskiCross_smul_right, minkowskiCross_smul_right, minkowskiCross_self,
    minkowskiCross_lp_lm, minkowskiCross_lp_nVec h4]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, smul_zero, zero_add]
  ring

private theorem areMates_reflection_right {I : Set ℝ} {γ lp lm γBar lpBar lmBar v : ℝ → Fin 3 → ℝ}
    {w1 w2 : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hswap : ∀ t ∈ I, w1 lpBar lmBar t = w2 lmBar lpBar t)
    (hm : AreMates I γ lp lm γBar lpBar lmBar v (w1 lpBar lmBar)) :
    AreMates I γ lp lm γBar lmBar lpBar v (w2 lmBar lpBar) := by
  obtain ⟨h1, h2, hnz, lam, hlam, hdnz, heq⟩ := hm
  refine ⟨h1, h2.reflection, fun t ht ↦ ⟨(hnz t ht).1, ?_⟩, lam, hlam, hdnz, fun t ht ↦ ?_⟩
  · rw [← hswap t ht]; exact (hnz t ht).2
  · rw [← hswap t ht]; exact heq t ht

private theorem isBertrandCurve_reflection_right {I : Set ℝ} {γ lp lm v : ℝ → Fin 3 → ℝ}
    {w1 w2 : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hswap : ∀ lpBar lmBar, ∀ t ∈ I, w1 lpBar lmBar t = w2 lmBar lpBar t) :
    IsBertrandCurve I γ lp lm v w1 ↔ IsBertrandCurve I γ lp lm v w2 := by
  constructor
  · rintro ⟨γBar, lpBar, lmBar, hm⟩
    exact ⟨γBar, lmBar, lpBar, areMates_reflection_right (hswap lpBar lmBar) hm⟩
  · rintro ⟨γBar, lpBar, lmBar, hm⟩
    exact ⟨γBar, lmBar, lpBar,
      areMates_reflection_right (fun t ht ↦ (hswap lmBar lpBar t ht).symm) hm⟩

private theorem isBertrandCurve_reflection_left {I : Set ℝ} {γ lp lm : ℝ → Fin 3 → ℝ}
    {v1 v2 : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    {w : (ℝ → Fin 3 → ℝ) → (ℝ → Fin 3 → ℝ) → ℝ → Fin 3 → ℝ}
    (hswap : ∀ t ∈ I, v1 lm lp t = v2 lp lm t) :
    IsBertrandCurve I γ lm lp (v1 lm lp) w ↔ IsBertrandCurve I γ lp lm (v2 lp lm) w := by
  constructor <;> rintro ⟨γBar, lpBar, lmBar, h1, h2, hnz, lam, hlam, hdnz, heq⟩ <;>
    refine ⟨γBar, lpBar, lmBar, h1.reflection, h2, fun t ht ↦ ?_, lam, hlam, hdnz, fun t ht ↦ ?_⟩
  · rw [← hswap t ht]; exact hnz t ht
  · rw [← hswap t ht]; exact heq t ht
  · rw [hswap t ht]; exact hnz t ht
  · rw [hswap t ht]; exact heq t ht

/-! ### 3. Lightlike Mates `(ℓ^+, ℓ̄^+)` and `(ℓ^+, ℓ̄^-)` -/

/-- **Characterization of `(ℓ^+, ℓ̄^+)`-Bertrand curves**: `(γ, lp, lm)` is a `(ℓ^+, ℓ̄^+)`-Bertrand
lightcone framed curve on an open interval `I` if and only if there exist smooth functions `λ, k`
with `DenseNonzeroOn I λ` and `k(t) β(t) = λ(t) κ₃(t)` on `I`. -/
theorem isBertrandCurve_lp_lp_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧ ∀ t ∈ I, k t * betaCoeff γ lp t = lam t * kappa3 lp lm t := by
  constructor
  · rintro ⟨γBar, lpBar, lmBar, _, hBar, _, lam, hlam, hdnz, heq⟩
    have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := h.2.2.2.1
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := hBar.2.2.2.1
    let k : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * minkowskiInner (lmBar t) (nVec lp lm t)
    have hk_cd : ContDiffOn ℝ ∞ k I :=
      contDiffOn_const.mul (contDiffOn_minkowskiInner hBar.2.2.1 (contDiffOn_nVec h.2.1 h.2.2.1))
    refine ⟨lam, k, hlam, hk_cd, hdnz, fun t ht ↦ ?_⟩
    have hlp_eq : lpBar t = lp t := (heq t ht).2.symm
    obtain ⟨k', hk', hlm_eq⟩ := delta4_of_eq_lp (h4 t ht) (h4Bar t ht) hlp_eq
    have hk_eq : k' = k t := hk'
    rw [hk_eq] at hlm_eq
    have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h t ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdlp := hasDerivAt_lp hI.isOpen h ht
    have hd_sum : HasDerivAt (fun s ↦ γ s + lam s • lp s)
        ((alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t) • lp t +
          betaCoeff γ lp t • lm t + (2 * lam t * kappa3 lp lm t) • nVec lp lm t) t := by
      refine (hdγ.add (hdlam.smul hdlp)).congr_deriv ?_
      module
    have hdγBar_eq : HasDerivAt γBar
        ((alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t) • lp t +
          betaCoeff γ lp t • lm t + (2 * lam t * kappa3 lp lm t) • nVec lp lm t) t :=
      hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht)
        fun s hs ↦ (heq s hs).1)
    have hdγBar_bar := alphaCoeff_eq_of_isLightconeFramedCurve hBar t ht
    have heq_deriv := hdγBar_bar.unique hdγBar_eq
    rw [hlp_eq, hlm_eq] at heq_deriv
    have hvec : (alphaCoeff γBar lmBar t + betaCoeff γBar lpBar t * k t ^ 2) • lp t +
        betaCoeff γBar lpBar t • lm t + (2 * k t * betaCoeff γBar lpBar t) • nVec lp lm t =
        (alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t) • lp t +
          betaCoeff γ lp t • lm t + (2 * lam t * kappa3 lp lm t) • nVec lp lm t := by
      rw [← heq_deriv]; module
    have hcmp1 := eq_coeffs_of_eq_lightcone_combo (h4 t ht)
      (w := (alphaCoeff γBar lmBar t + betaCoeff γBar lpBar t * k t ^ 2) • lp t +
        betaCoeff γBar lpBar t • lm t + (2 * k t * betaCoeff γBar lpBar t) • nVec lp lm t) rfl
    have hcmp2 := eq_coeffs_of_eq_lightcone_combo (h4 t ht) hvec
    have hβBar : betaCoeff γBar lpBar t = betaCoeff γ lp t := by
      have h1 := hcmp1.2.1; have h2 := hcmp2.2.1
      rw [hvec] at h1; linarith
    have hn1 := hcmp1.2.2
    have hn2 := hcmp2.2.2
    rw [hvec] at hn1
    have hmul : 2 * k t * betaCoeff γBar lpBar t = 2 * lam t * kappa3 lp lm t := by linarith
    rw [hβBar] at hmul
    linarith
  · rintro ⟨lam, k, hlam, hk, hdnz, hrel⟩
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • lp t
    let lpBar : ℝ → Fin 3 → ℝ := lp
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ k t ^ 2 • lp t + lm t + (2 * k t) • nVec lp lm t
    have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I :=
      (((hk.pow 2).smul h.2.1).add h.2.2.1).add ((contDiffOn_const.mul hk).smul
        (contDiffOn_nVec h.2.1 h.2.2.1))
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 :=
      fun t ht ↦ delta4_constructed_lp (h.2.2.2.1 t ht) (k t)
    let αBar : ℝ → ℝ := fun t ↦
      alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t - betaCoeff γ lp t * k t ^ 2
    let βBar : ℝ → ℝ := fun t ↦ betaCoeff γ lp t
    have hαBar_cd : ContDiffOn ℝ ∞ αBar I :=
      (((contDiffOn_alphaCoeff hI.isOpen h).add
        (ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl)).add
        (hlam.mul (contDiffOn_kappa1 hI.isOpen h))).sub
        ((contDiffOn_betaCoeff hI.isOpen h).mul (hk.pow 2))
    have hβBar_cd : ContDiffOn ℝ ∞ βBar I := contDiffOn_betaCoeff hI.isOpen h
    have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
      intro t ht
      have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h t ht
      have hdlam : HasDerivAt lam (deriv lam t) t :=
        ((hlam.differentiableOn (by simp) t ht).differentiableAt
          (hI.isOpen.mem_nhds ht)).hasDerivAt
      have hdlp := hasDerivAt_lp hI.isOpen h ht
      refine (hdγ.add (hdlam.smul hdlp)).congr_deriv ?_
      dsimp only [αBar, βBar, lpBar, lmBar]
      have hr : k t * betaCoeff γ lp t = lam t * kappa3 lp lm t := hrel t ht
      have heq1 : (alphaCoeff γ lm t • lp t + betaCoeff γ lp t • lm t) +
          (lam t • (kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t) +
            deriv lam t • lp t) =
          (alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t) • lp t +
            betaCoeff γ lp t • lm t + (2 * (lam t * kappa3 lp lm t)) • nVec lp lm t := by
        module
      rw [heq1, ← hr]
      module
    have hγBar_cd : ContDiffOn ℝ ∞ γBar I :=
      h.1.add (hlam.smul h.2.1)
    have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
      ⟨hγBar_cd, h.2.1, hlmBar_cd, h4Bar, αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
    exact ⟨γBar, lpBar, lmBar, h, hBar, fun t ht ↦
      ⟨(h.2.2.2.1 t ht).1.1, (h4Bar t ht).1.1⟩, lam, hlam, hdnz, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **Curvature formulas for `(ℓ^+, ℓ̄^+)`-mates** (`Proposition curvature-lightlike-mate-1`). -/
theorem curvature_lp_lp {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * betaCoeff γ lp t = lam t * kappa3 lp lm t) {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • lp s
    let lpBar : ℝ → Fin 3 → ℝ := lp
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ k s ^ 2 • lp s + lm s + (2 * k s) • nVec lp lm s
    kappa1 lpBar lmBar t = kappa1 lp lm t - 2 * kappa3 lp lm t * k t ∧
      kappa2 lpBar lmBar t = deriv k t + kappa1 lp lm t * k t + kappa2 lp lm t -
        kappa3 lp lm t * k t ^ 2 ∧
      kappa3 lpBar lmBar t = kappa3 lp lm t ∧
      alphaCoeff γBar lmBar t = alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t -
        betaCoeff γ lp t * k t ^ 2 ∧
      betaCoeff γBar lpBar t = betaCoeff γ lp t := by
  intro γBar lpBar lmBar
  have h4 := h.2.2.2.1 t ht
  have h4Bar : (lpBar t, lmBar t) ∈ Delta4 := delta4_constructed_lp h4 (k t)
  have hnBar : nVec lpBar lmBar t = k t • lp t + nVec lp lm t := by
    change nVec lp (fun s ↦ k s ^ 2 • lp s + lm s + (2 * k s) • nVec lp lm s) t = _
    rw [nVec_def, minkowskiCross_add_right, minkowskiCross_add_right,
      minkowskiCross_smul_right, minkowskiCross_smul_right, minkowskiCross_self,
      minkowskiCross_lp_lm, minkowskiCross_lp_nVec h4]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, smul_zero, zero_add]
    ring
  have hdk : HasDerivAt k (deriv k t) t :=
    ((hk.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdlam : HasDerivAt lam (deriv lam t) t :=
    ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdlp := hasDerivAt_lp hI.isOpen h ht
  have hdlm := hasDerivAt_lm hI.isOpen h ht
  have hdn := hasDerivAt_nVec hI.isOpen h ht
  have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h t ht
  have hdlpBar : HasDerivAt lpBar
      ((kappa1 lp lm t - 2 * kappa3 lp lm t * k t) • lpBar t +
        (2 * kappa3 lp lm t) • nVec lpBar lmBar t) t := by
    refine hdlp.congr_deriv ?_
    rw [hnBar]
    dsimp only [lpBar]
    module
  have hdlmBar : HasDerivAt lmBar
      ((-(kappa1 lp lm t - 2 * kappa3 lp lm t * k t)) • lmBar t +
        (2 * (deriv k t + kappa1 lp lm t * k t + kappa2 lp lm t - kappa3 lp lm t * k t ^ 2)) •
          nVec lpBar lmBar t) t := by
    have hpow : HasDerivAt (fun s ↦ k s ^ 2) (2 * k t * deriv k t) t :=
      (hdk.pow 2).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun s ↦ k s ^ 2 • lp s)
        ((2 * k t * deriv k t) • lp t + k t ^ 2 • (kappa1 lp lm t • lp t +
          (2 * kappa3 lp lm t) • nVec lp lm t)) t :=
      (hpow.smul hdlp).congr_deriv (by module)
    have hd2 : HasDerivAt (fun s ↦ (2 * k s) • nVec lp lm s)
        ((2 * deriv k t) • nVec lp lm t + (2 * k t) •
          (kappa2 lp lm t • lp t + kappa3 lp lm t • lm t)) t :=
      ((hdk.const_mul 2).smul hdn).congr_deriv (by module)
    refine ((hd1.add hdlm).add hd2).congr_deriv ?_
    rw [hnBar]
    dsimp only [lmBar]
    module
  have hdγBar : HasDerivAt γBar
      ((alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t - betaCoeff γ lp t * k t ^ 2) •
          lpBar t +
        betaCoeff γ lp t • lmBar t) t := by
    refine (hdγ.add (hdlam.smul hdlp)).congr_deriv ?_
    dsimp only [lpBar, lmBar]
    have hr : k t * betaCoeff γ lp t = lam t * kappa3 lp lm t := hrel t ht
    have heq1 : (alphaCoeff γ lm t • lp t + betaCoeff γ lp t • lm t) +
        (lam t • (kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t) +
          deriv lam t • lp t) =
        (alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t) • lp t +
          betaCoeff γ lp t • lm t + (2 * (lam t * kappa3 lp lm t)) • nVec lp lm t := by
      module
    rw [heq1, ← hr]
    module
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt h4Bar hdlpBar hdlmBar
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt h4Bar hdγBar
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

/-- **Characterization of `(ℓ^+, ℓ̄^-)`-Bertrand curves** (`Theorem lightlike-mate-2`). -/
theorem isBertrandCurve_lp_lm_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm lp (fun _ lmBar ↦ lmBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧ ∀ t ∈ I, k t * betaCoeff γ lp t = lam t * kappa3 lp lm t := by
  have hsymm : IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm lp (fun _ lmBar ↦ lmBar) :=
    isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)
  exact hsymm.symm.trans (isBertrandCurve_lp_lp_iff hI h)

/-- **Equivalence of `(ℓ^+, ℓ̄^+)` and `(ℓ^+, ℓ̄^-)` Bertrand curves**. -/
theorem isBertrandCurve_lp_lp_iff_lp_lm {I : Set ℝ}
    {γ lp lm : ℝ → Fin 3 → ℝ} :
    IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm lp (fun _ lmBar ↦ lmBar) :=
  isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)

/-- **Curvature formulas for `(ℓ^+, ℓ̄^-)`-mates** (`Proposition curvature-lightlike-mate-2`). -/
theorem curvature_lp_lm {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * betaCoeff γ lp t = lam t * kappa3 lp lm t) {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • lp s
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ k s ^ 2 • lp s + lm s + (2 * k s) • nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := lp
    kappa1 lpBar lmBar t = -(kappa1 lp lm t - 2 * kappa3 lp lm t * k t) ∧
      kappa2 lpBar lmBar t = -kappa3 lp lm t ∧
      kappa3 lpBar lmBar t = -(deriv k t + kappa1 lp lm t * k t + kappa2 lp lm t -
        kappa3 lp lm t * k t ^ 2) ∧
      alphaCoeff γBar lmBar t = betaCoeff γ lp t ∧
      betaCoeff γBar lpBar t = alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t -
        betaCoeff γ lp t * k t ^ 2 := by
  intro γBar lpBar lmBar
  have hcurv := curvature_lp_lp hI h hlam hk hrel ht
  let lp0 : ℝ → Fin 3 → ℝ := lp
  let lm0 : ℝ → Fin 3 → ℝ := fun s ↦ k s ^ 2 • lp s + lm s + (2 * k s) • nVec lp lm s
  have hBar0 : IsLightconeFramedCurve I γBar lp0 lm0 := by
    have hcd_lm0 : ContDiffOn ℝ ∞ lm0 I :=
      (((hk.pow 2).smul h.2.1).add h.2.2.1).add ((contDiffOn_const.mul hk).smul
        (contDiffOn_nVec h.2.1 h.2.2.1))
    refine ⟨h.1.add (hlam.smul h.2.1), h.2.1, hcd_lm0,
      fun s hs ↦ delta4_constructed_lp (h.2.2.2.1 s hs) (k s),
      fun s ↦ alphaCoeff γ lm s + deriv lam s + lam s * kappa1 lp lm s -
        betaCoeff γ lp s * k s ^ 2,
      fun s ↦ betaCoeff γ lp s,
      (((contDiffOn_alphaCoeff hI.isOpen h).add
        (ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl)).add
        (hlam.mul (contDiffOn_kappa1 hI.isOpen h))).sub
        ((contDiffOn_betaCoeff hI.isOpen h).mul (hk.pow 2)),
      contDiffOn_betaCoeff hI.isOpen h, fun s hs ↦ ?_⟩
    have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h s hs
    have hdlam : HasDerivAt lam (deriv lam s) s :=
      ((hlam.differentiableOn (by simp) s hs).differentiableAt
        (hI.isOpen.mem_nhds hs)).hasDerivAt
    refine (hdγ.add (hdlam.smul (hasDerivAt_lp hI.isOpen h hs))).congr_deriv ?_
    dsimp only [lp0, lm0]
    have hr : k s * betaCoeff γ lp s = lam s * kappa3 lp lm s := hrel s hs
    have heq1 : (alphaCoeff γ lm s • lp s + betaCoeff γ lp s • lm s) +
        (lam s • (kappa1 lp lm s • lp s + (2 * kappa3 lp lm s) • nVec lp lm s) +
          deriv lam s • lp s) =
        (alphaCoeff γ lm s + deriv lam s + lam s * kappa1 lp lm s) • lp s +
          betaCoeff γ lp s • lm s + (2 * (lam s * kappa3 lp lm s)) • nVec lp lm s := by
      module
    rw [heq1, ← hr]
    module
  have hr1 := kappa1_reflection hI.isOpen hBar0 ht
  have hr2 := kappa2_reflection lp0 lm0 t
  have hr3 := kappa3_reflection lp0 lm0 t
  have hrα := alphaCoeff_reflection γBar lm0 t
  have hrβ := betaCoeff_reflection γBar lp0 t
  change kappa1 lm0 lp0 t = _ ∧ kappa2 lm0 lp0 t = _ ∧ kappa3 lm0 lp0 t = _ ∧
    alphaCoeff γBar lp0 t = _ ∧ betaCoeff γBar lm0 t = _
  rw [hr1, hr2, hr3, ← hrα, ← hrβ]
  exact ⟨by linarith [hcurv.1], by linarith [hcurv.2.2.1], by linarith [hcurv.2.1],
    hcurv.2.2.2.2, hcurv.2.2.2.1⟩

/-! ### 4. Lightlike Mates `(ℓ^-, ℓ̄^+)` and `(ℓ^-, ℓ̄^-)` -/

/-- **Characterization of `(ℓ^-, ℓ̄^+)`-Bertrand curves** (`Theorem lightlike-mate-3`). -/
theorem isBertrandCurve_lm_lp_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧ ∀ t ∈ I, k t * alphaCoeff γ lm t = lam t * kappa2 lp lm t := by
  have h1 : IsBertrandCurve I γ lm lp lm (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) := by
    constructor <;> rintro ⟨γBar, lpBar, lmBar, ha, hb, hnz, lam, hlam, hdnz, heq⟩ <;>
      exact ⟨γBar, lpBar, lmBar, ha.reflection, hb, hnz, lam, hlam, hdnz, heq⟩
  rw [← h1, isBertrandCurve_lp_lp_iff hI h.reflection]
  constructor <;> rintro ⟨lam, k, hlam, hk, hdnz, hrel⟩
  · refine ⟨lam, -k, hlam, hk.neg, hdnz, fun t ht ↦ ?_⟩
    have h1' := hrel t ht
    rw [betaCoeff_reflection γ lm t, kappa3_reflection lp lm t] at h1'
    simp only [Pi.neg_apply]
    linarith
  · refine ⟨lam, -k, hlam, hk.neg, hdnz, fun t ht ↦ ?_⟩
    have h1' := hrel t ht
    rw [betaCoeff_reflection γ lm t, kappa3_reflection lp lm t]
    simp only [Pi.neg_apply]
    linarith

/-- **Curvature formulas for `(ℓ^-, ℓ̄^+)`-mates** (`Proposition curvature-lightlike-mate-3`). -/
theorem curvature_lm_lp {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * alphaCoeff γ lm t = lam t * kappa2 lp lm t) {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • lm s
    let lpBar : ℝ → Fin 3 → ℝ := lm
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ lp s + k s ^ 2 • lm s + (2 * k s) • nVec lp lm s
    kappa1 lpBar lmBar t = -kappa1 lp lm t - 2 * k t * kappa2 lp lm t ∧
      kappa2 lpBar lmBar t = -deriv k t + k t * kappa1 lp lm t + k t ^ 2 * kappa2 lp lm t -
        kappa3 lp lm t ∧
      kappa3 lpBar lmBar t = -kappa2 lp lm t ∧
      alphaCoeff γBar lmBar t = betaCoeff γ lp t + deriv lam t - lam t * kappa1 lp lm t -
        k t ^ 2 * alphaCoeff γ lm t ∧
      betaCoeff γBar lpBar t = alphaCoeff γ lm t := by
  intro γBar lpBar lmBar
  have hrel' : ∀ s ∈ I, (-k s) * betaCoeff γ lm s = lam s * kappa3 lm lp s := by
    intro s hs
    rw [betaCoeff_reflection γ lm s, kappa3_reflection lp lm s]
    linarith [hrel s hs]
  have hc := curvature_lp_lp hI h.reflection hlam hk.neg hrel' ht
  have heq_lm : (fun s ↦ (-k s) ^ 2 • lm s + lp s + (2 * -k s) • nVec lm lp s) = lmBar := by
    ext s i
    rw [nVec_reflection]
    simp only [lmBar, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  change kappa1 lm lmBar t = _ ∧ kappa2 lm lmBar t = _ ∧ kappa3 lm lmBar t = _ ∧
    alphaCoeff γBar lmBar t = _ ∧ betaCoeff γBar lm t = _
  dsimp only at hc
  rw [heq_lm, kappa1_reflection hI.isOpen h ht, kappa2_reflection lp lm t,
    kappa3_reflection lp lm t, alphaCoeff_reflection γ lp t,
    betaCoeff_reflection γ lm t] at hc
  have hdneg : deriv (fun x ↦ -k x) t = -deriv k t :=
    (hasDerivAt_deriv_iff.mpr ((hk.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht))).fun_neg.deriv
  rw [hdneg] at hc
  refine ⟨by linarith [hc.1], by linarith [hc.2.1], by linarith [hc.2.2.1],
    by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.2]⟩

/-- **Characterization of `(ℓ^-, ℓ̄^-)`-Bertrand curves** (`Theorem lightlike-mate-4`). -/
theorem isBertrandCurve_lm_lm_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧ ∀ t ∈ I, k t * alphaCoeff γ lm t = lam t * kappa2 lp lm t := by
  have hsymm : IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar) :=
    isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)
  exact hsymm.symm.trans (isBertrandCurve_lm_lp_iff hI h)

/-- **Equivalence of `(ℓ^-, ℓ̄^+)` and `(ℓ^-, ℓ̄^-)` Bertrand curves**. -/
theorem isBertrandCurve_lm_lp_iff_lm_lm {I : Set ℝ}
    {γ lp lm : ℝ → Fin 3 → ℝ} :
    IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm lm (fun _ lmBar ↦ lmBar) :=
  isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)

/-- **Curvature formulas for `(ℓ^-, ℓ̄^-)`-mates** (`Proposition curvature-lightlike-mate-4`). -/
theorem curvature_lm_lm {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * alphaCoeff γ lm t = lam t * kappa2 lp lm t) {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • lm s
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ lp s + k s ^ 2 • lm s + (2 * k s) • nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := lm
    kappa1 lpBar lmBar t = kappa1 lp lm t + 2 * k t * kappa2 lp lm t ∧
      kappa2 lpBar lmBar t = kappa2 lp lm t ∧
      kappa3 lpBar lmBar t = deriv k t - k t * kappa1 lp lm t - k t ^ 2 * kappa2 lp lm t +
        kappa3 lp lm t ∧
      alphaCoeff γBar lmBar t = alphaCoeff γ lm t ∧
      betaCoeff γBar lpBar t = betaCoeff γ lp t + deriv lam t - lam t * kappa1 lp lm t -
        k t ^ 2 * alphaCoeff γ lm t := by
  intro γBar lpBar lmBar
  have hrel' : ∀ s ∈ I, (-k s) * betaCoeff γ lm s = lam s * kappa3 lm lp s := by
    intro s hs
    rw [betaCoeff_reflection γ lm s, kappa3_reflection lp lm s]
    linarith [hrel s hs]
  have hc := curvature_lp_lm hI h.reflection hlam hk.neg hrel' ht
  have heq_lp : (fun s ↦ (-k s) ^ 2 • lm s + lp s + (2 * -k s) • nVec lm lp s) = lpBar := by
    ext s i
    rw [nVec_reflection]
    simp only [lpBar, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  change kappa1 lpBar lm t = _ ∧ kappa2 lpBar lm t = _ ∧ kappa3 lpBar lm t = _ ∧
    alphaCoeff γBar lm t = _ ∧ betaCoeff γBar lpBar t = _
  dsimp only at hc
  rw [heq_lp, kappa1_reflection hI.isOpen h ht, kappa2_reflection lp lm t,
    kappa3_reflection lp lm t, alphaCoeff_reflection γ lp t,
    betaCoeff_reflection γ lm t] at hc
  have hdneg : deriv (fun x ↦ -k x) t = -deriv k t :=
    (hasDerivAt_deriv_iff.mpr ((hk.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht))).fun_neg.deriv
  rw [hdneg] at hc
  refine ⟨by linarith [hc.1], by linarith [hc.2.1], by linarith [hc.2.2.1],
    by linarith [hc.2.2.2.1], by linarith [hc.2.2.2.2]⟩

/-! ### 5. Lightlike Mates `(ℓ̃^+, ℓ̄^+)`, `(ℓ̃^+, ℓ̄^-)`, `(ℓ̃^-, ℓ̄^+)`, and `(ℓ̃^-, ℓ̄^-)` -/

private theorem delta4_of_eq_tildeLp {lp lm lpBar lmBar : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (h4Bar : (lpBar t, lmBar t) ∈ Delta4)
    (hlp : lpBar t = ellTildePlus lp lm t) :
    ∃ k : ℝ, k = -(1 / 2 : ℝ) * minkowskiInner (lmBar t) (nS lp lm t) ∧
      lmBar t = (k ^ 2 + 1) • nT lp lm t - (2 * k) • nS lp lm t +
        (k ^ 2 - 1) • nVec lp lm t := by
  have hT := minkowskiInner_nT_self h4
  have hS := minkowskiInner_nS_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTS := minkowskiInner_nT_nS h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hSV := minkowskiInner_nS_nVec lp lm t
  have hST : minkowskiInner (nS lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTS
  have hVT : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTV
  have hVS : minkowskiInner (nVec lp lm t) (nS lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hSV
  set u := -minkowskiInner (lmBar t) (nT lp lm t)
  set v := minkowskiInner (lmBar t) (nS lp lm t)
  set w := minkowskiInner (lmBar t) (nVec lp lm t)
  have hexp : lmBar t = u • nT lp lm t + v • nS lp lm t + w • nVec lp lm t :=
    eq_orthonormal_expansion h4 (lmBar t)
  have huw : u - w = 2 := by
    have hpm : minkowskiInner (ellTildePlus lp lm t) (lmBar t) = -2 := by
      rw [← hlp]; exact h4Bar.2.2
    rw [ellTildePlus_def, minkowskiInner_add_left, minkowskiInner_comm (nT lp lm t),
      minkowskiInner_comm (nVec lp lm t)] at hpm
    dsimp only [u, w]
    linarith
  have hnorm : -u ^ 2 + v ^ 2 + w ^ 2 = 0 := by
    have h0 : minkowskiInner (lmBar t) (lmBar t) = 0 := h4Bar.2.1.2
    conv_lhs at h0 => rw [hexp]
    rw [minkowskiInner_add_left, minkowskiInner_add_left,
      minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_add_right, minkowskiInner_add_right,
      minkowskiInner_add_right, minkowskiInner_add_right] at h0
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
      hT, hS, hV, hTS, hTV, hSV, hST, hVT, hVS] at h0
    linarith
  set k := -(v / 2)
  have hu : u = k ^ 2 + 1 := by
    have : u ^ 2 - w ^ 2 = v ^ 2 := by linarith
    have : (u - w) * (u + w) = v ^ 2 := by linarith
    rw [huw] at this
    dsimp only [k]; linarith
  have hw : w = k ^ 2 - 1 := by linarith
  refine ⟨k, by dsimp only [k, v]; ring, ?_⟩
  rw [hexp, hu, hw]
  have hv : v = -(2 * k) := by dsimp only [k]; ring
  rw [hv]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem delta4_constructed_tildeLp {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (k : ℝ) :
    (ellTildePlus lp lm t,
      (k ^ 2 + 1) • nT lp lm t - (2 * k) • nS lp lm t + (k ^ 2 - 1) • nVec lp lm t) ∈ Delta4 := by
  have hT := minkowskiInner_nT_self h4
  have hS := minkowskiInner_nS_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTS := minkowskiInner_nT_nS h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hSV := minkowskiInner_nS_nVec lp lm t
  have hST : minkowskiInner (nS lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTS
  have hVT : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTV
  have hVS : minkowskiInner (nVec lp lm t) (nS lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hSV
  refine ⟨(ellTildePlus_ellTildeMinus_mem_Delta4 h4).1, ⟨fun hz ↦ ?_, ?_⟩, ?_⟩
  · have h1 := congr_arg (minkowskiInner (nT lp lm t)) hz
    rw [minkowskiInner_zero_right, minkowskiInner_add_right, minkowskiInner_sub_right,
      minkowskiInner_smul_right, minkowskiInner_smul_right, minkowskiInner_smul_right,
      hT, hTS, hTV] at h1
    nlinarith [sq_nonneg k]
  · rw [minkowskiInner_add_left, minkowskiInner_sub_left,
      minkowskiInner_add_right, minkowskiInner_sub_right,
      minkowskiInner_add_right, minkowskiInner_sub_right,
      minkowskiInner_add_right, minkowskiInner_sub_right]
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
      hT, hS, hV, hTS, hTV, hSV, hST, hVT, hVS]
    ring
  · rw [ellTildePlus_def, minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_sub_right, minkowskiInner_add_right, minkowskiInner_sub_right]
    simp only [minkowskiInner_smul_right, hT, hV, hTS, hTV, hVT, hVS]
    ring

private theorem frame_constructed_tildeLp {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (k : ℝ) :
    let lpBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      (k ^ 2 + 1) • nT lp lm s - (2 * k) • nS lp lm s + (k ^ 2 - 1) • nVec lp lm s
    nT lpBar lmBar t = (k ^ 2 / 2 + 1) • nT lp lm t - k • nS lp lm t +
        (k ^ 2 / 2) • nVec lp lm t ∧
      nS lpBar lmBar t = (-(k ^ 2 / 2)) • nT lp lm t + k • nS lp lm t +
        (1 - k ^ 2 / 2) • nVec lp lm t ∧
      nVec lpBar lmBar t = k • nT lp lm t - nS lp lm t + k • nVec lp lm t := by
  intro lpBar lmBar
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [nT_def, lpBar, lmBar, ellTildePlus_def, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  · ext i
    simp only [nS_def, lpBar, lmBar, ellTildePlus_def, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  · rw [nVec_def]
    dsimp only [lpBar, lmBar]
    rw [ellTildePlus_def, minkowskiCross_add_left, minkowskiCross_add_right,
      minkowskiCross_sub_right, minkowskiCross_add_right, minkowskiCross_sub_right,
      minkowskiCross_smul_right, minkowskiCross_smul_right, minkowskiCross_smul_right,
      minkowskiCross_smul_right, minkowskiCross_smul_right, minkowskiCross_smul_right,
      minkowskiCross_self, minkowskiCross_self, minkowskiCross_nT_nS,
      minkowskiCross_antisymm (nT lp lm t) (nVec lp lm t), minkowskiCross_nVec_nT h4,
      minkowskiCross_antisymm (nVec lp lm t) (nS lp lm t), minkowskiCross_nS_nVec h4]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul, smul_zero, add_zero]
    ring

/-- **Characterization of `(ℓ̃^+, ℓ̄^+)`-Bertrand curves** (`Theorem lightlike-mate-5`). -/
theorem isBertrandCurve_tildeLp_lp_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) +
          (alphaCoeff γ lm t - betaCoeff γ lp t) +
          lam t * (kappa1 lp lm t + kappa2 lp lm t - kappa3 lp lm t) = 0 := by
  constructor
  · rintro ⟨γBar, lpBar, lmBar, _, hBar, _, lam, hlam, hdnz, heq⟩
    have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := h.2.2.2.1
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := hBar.2.2.2.1
    let k : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * minkowskiInner (lmBar t) (nS lp lm t)
    have hk_cd : ContDiffOn ℝ ∞ k I :=
      contDiffOn_const.mul (contDiffOn_minkowskiInner hBar.2.2.1 (contDiffOn_nS h.2.1 h.2.2.1))
    refine ⟨lam, k, hlam, hk_cd, hdnz, fun t ht ↦ ?_⟩
    have hlp_eq : lpBar t = ellTildePlus lp lm t := (heq t ht).2.symm
    obtain ⟨k', hk', hlm_eq⟩ := delta4_of_eq_tildeLp (h4 t ht) (h4Bar t ht) hlp_eq
    have hk_eq : k' = k t := hk'
    rw [hk_eq] at hlm_eq
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdtilde := hasDerivAt_ellTildePlus hI.isOpen h ht
    have hd_sum : HasDerivAt (fun s ↦ γ s + lam s • ellTildePlus lp lm s)
        ((aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * (kappa1 lp lm t + kappaS lp lm t)) • nS lp lm t +
          (deriv lam t + lam t * kappaT lp lm t) • nVec lp lm t) t := by
      refine (hdγ.add (hdlam.smul hdtilde)).congr_deriv ?_
      rw [ellTildePlus_def]
      module
    have hdγBar_eq : HasDerivAt γBar
        ((aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * (kappa1 lp lm t + kappaS lp lm t)) • nS lp lm t +
          (deriv lam t + lam t * kappaT lp lm t) • nVec lp lm t) t :=
      hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht)
        fun s hs ↦ (heq s hs).1)
    have hdγBar_bar := alphaCoeff_eq_of_isLightconeFramedCurve hBar t ht
    have heq_deriv := hdγBar_bar.unique hdγBar_eq
    rw [hlp_eq, hlm_eq, ellTildePlus_def] at heq_deriv
    have hvec : (alphaCoeff γBar lmBar t + (k t ^ 2 + 1) * betaCoeff γBar lpBar t) • nT lp lm t +
        (-(2 * k t * betaCoeff γBar lpBar t)) • nS lp lm t +
        (alphaCoeff γBar lmBar t + (k t ^ 2 - 1) * betaCoeff γBar lpBar t) • nVec lp lm t =
        (aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * (kappa1 lp lm t + kappaS lp lm t)) • nS lp lm t +
          (deriv lam t + lam t * kappaT lp lm t) • nVec lp lm t := by
      rw [← heq_deriv]; module
    have hc1 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht)
      (w := (alphaCoeff γBar lmBar t + (k t ^ 2 + 1) * betaCoeff γBar lpBar t) • nT lp lm t +
        (-(2 * k t * betaCoeff γBar lpBar t)) • nS lp lm t +
        (alphaCoeff γBar lmBar t + (k t ^ 2 - 1) * betaCoeff γBar lpBar t) • nVec lp lm t) rfl
    have hc2 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht) hvec
    have hT : alphaCoeff γBar lmBar t + (k t ^ 2 + 1) * betaCoeff γBar lpBar t =
        aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t := by
      have h1 := hc1.1; have h2 := hc2.1; rw [hvec] at h1; linarith
    have hS : -(2 * k t * betaCoeff γBar lpBar t) =
        bCoeff γ lp lm t + lam t * (kappa1 lp lm t + kappaS lp lm t) := by
      have h1 := hc1.2.1; have h2 := hc2.2.1; rw [hvec] at h1; linarith
    have hV : alphaCoeff γBar lmBar t + (k t ^ 2 - 1) * betaCoeff γBar lpBar t =
        deriv lam t + lam t * kappaT lp lm t := by
      have h1 := hc1.2.2; have h2 := hc2.2.2; rw [hvec] at h1; linarith
    have hβBar : 2 * betaCoeff γBar lpBar t = aCoeff γ lp lm t := by linarith
    rw [bCoeff_def, kappaS_def] at hS
    rw [aCoeff_def] at hβBar
    linear_combination -hS - k t * hβBar
  · rintro ⟨lam, k, hlam, hk, hdnz, hrel⟩
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildePlus lp lm t
    let lpBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦
      (k t ^ 2 + 1) • nT lp lm t - (2 * k t) • nS lp lm t + (k t ^ 2 - 1) • nVec lp lm t
    have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I :=
      ((((hk.pow 2).add contDiffOn_const).smul (contDiffOn_nT h.2.1 h.2.2.1)).sub
        ((contDiffOn_const.mul hk).smul (contDiffOn_nS h.2.1 h.2.2.1))).add
        ((((hk.pow 2).sub contDiffOn_const).smul (contDiffOn_nVec h.2.1 h.2.2.1)))
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 :=
      fun t ht ↦ delta4_constructed_tildeLp (h.2.2.2.1 t ht) (k t)
    let aBar : ℝ → ℝ := fun t ↦
      deriv lam t + lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2 + aCoeff γ lp lm t
    let bBar : ℝ → ℝ := fun t ↦
      deriv lam t + lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2
    let αBar : ℝ → ℝ := fun t ↦ (aBar t + bBar t) / 2
    let βBar : ℝ → ℝ := fun t ↦ (aBar t - bBar t) / 2
    have haBar_cd : ContDiffOn ℝ ∞ aBar I :=
      (((ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl).add
        (hlam.mul (contDiffOn_kappaT hI.isOpen h))).sub
        (((hk.pow 2).mul (contDiffOn_aCoeff hI.isOpen h)).div_const 2)).add
        (contDiffOn_aCoeff hI.isOpen h)
    have hbBar_cd : ContDiffOn ℝ ∞ bBar I :=
      ((ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl).add
        (hlam.mul (contDiffOn_kappaT hI.isOpen h))).sub
        (((hk.pow 2).mul (contDiffOn_aCoeff hI.isOpen h)).div_const 2)
    have hαBar_cd : ContDiffOn ℝ ∞ αBar I := (haBar_cd.add hbBar_cd).div_const 2
    have hβBar_cd : ContDiffOn ℝ ∞ βBar I := (haBar_cd.sub hbBar_cd).div_const 2
    have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
      intro t ht
      have hdγ := hasDerivAt_gamma_orthonormal h ht
      have hdlam : HasDerivAt lam (deriv lam t) t :=
        ((hlam.differentiableOn (by simp) t ht).differentiableAt
          (hI.isOpen.mem_nhds ht)).hasDerivAt
      have hdtilde := hasDerivAt_ellTildePlus hI.isOpen h ht
      refine (hdγ.add (hdlam.smul hdtilde)).congr_deriv ?_
      have hrel' : bCoeff γ lp lm t + lam t * (kappa1 lp lm t + kappaS lp lm t) =
          -(k t * aCoeff γ lp lm t) := by
        rw [aCoeff_def, bCoeff_def, kappaS_def]; linarith [hrel t ht]
      have hsub : bCoeff γ lp lm t + lam t * kappa1 lp lm t + lam t * kappaS lp lm t =
          -(k t * aCoeff γ lp lm t) := by linarith
      dsimp only [αBar, βBar, aBar, bBar, lpBar, lmBar]
      rw [ellTildePlus_def]
      have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
          (lam t • (kappaT lp lm t • nT lp lm t +
            (kappa1 lp lm t + kappaS lp lm t) • nS lp lm t +
            kappaT lp lm t • nVec lp lm t) +
            deriv lam t • (nT lp lm t + nVec lp lm t)) =
          (aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t) • nT lp lm t +
            (bCoeff γ lp lm t + lam t * kappa1 lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
            (deriv lam t + lam t * kappaT lp lm t) • nVec lp lm t := by
        module
      rw [heq1, hsub]
      module
    have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
      ⟨h.1.add (hlam.smul (contDiffOn_ellTildePlus h.2.1 h.2.2.1)),
        contDiffOn_ellTildePlus h.2.1 h.2.2.1, hlmBar_cd, h4Bar, αBar, βBar,
        hαBar_cd, hβBar_cd, hγBar_deriv⟩
    exact ⟨γBar, lpBar, lmBar, h, hBar, fun t ht ↦
      ⟨ellTildePlus_ne_zero (h.2.2.2.1 t ht), (h4Bar t ht).1.1⟩,
      lam, hlam, hdnz, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **Curvature formulas for `(ℓ̃^+, ℓ̄^+)`-mates** (exact verified formulas; in Proposition
`curvature-lightlike-mate-5`, `κ̄^T` carries the overall sign opposite to the calculated
Frenet equations `(κ̄^T = ⟨n̄^T', n̄⟩)`). -/
theorem curvature_tildeLp_lp {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) +
      (alphaCoeff γ lm t - betaCoeff γ lp t) +
      lam t * (kappa1 lp lm t + kappa2 lp lm t - kappa3 lp lm t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • ellTildePlus lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s - (2 * k s) • nS lp lm s + (k s ^ 2 - 1) • nVec lp lm s
    let k1Bar := k t * kappa1 lp lm t + kappaT lp lm t + k t * kappaS lp lm t
    let kTBar := (k t ^ 2 / 2 - 1) * kappa1 lp lm t + k t * kappaT lp lm t +
      k t ^ 2 / 2 * kappaS lp lm t + deriv k t
    let kSBar := k t ^ 2 / 2 * kappa1 lp lm t + k t * kappaT lp lm t +
      (k t ^ 2 / 2 + 1) * kappaS lp lm t + deriv k t
    let aBar := deriv lam t + lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2 +
      aCoeff γ lp lm t
    let bBar := deriv lam t + lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧ alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have h4 := h.2.2.2.1 t ht
  have h4Bar : (lpBar t, lmBar t) ∈ Delta4 := delta4_constructed_tildeLp h4 (k t)
  have hf := frame_constructed_tildeLp h4 (k t)
  set nTBar := nT lpBar lmBar t
  set nSBar := nS lpBar lmBar t
  set nVBar := nVec lpBar lmBar t
  have hnTBar : nTBar = (k t ^ 2 / 2 + 1) • nT lp lm t - k t • nS lp lm t +
      (k t ^ 2 / 2) • nVec lp lm t := hf.1
  have hnSBar : nSBar = (-(k t ^ 2 / 2)) • nT lp lm t + k t • nS lp lm t +
      (1 - k t ^ 2 / 2) • nVec lp lm t := hf.2.1
  have hnVBar : nVBar = k t • nT lp lm t - nS lp lm t + k t • nVec lp lm t := hf.2.2
  have hdk : HasDerivAt k (deriv k t) t :=
    ((hk.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdlam : HasDerivAt lam (deriv lam t) t :=
    ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdT := hasDerivAt_nT hI.isOpen h ht
  have hdS := hasDerivAt_nS hI.isOpen h ht
  have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
  have hdtilde := hasDerivAt_ellTildePlus hI.isOpen h ht
  have hdγ := hasDerivAt_gamma_orthonormal h ht
  have hdnTBar_eq : HasDerivAt (nT lpBar lmBar)
      (k1Bar • nSBar + kTBar • nVBar) t := by
    have hpow : HasDerivAt (fun s ↦ k s ^ 2 / 2 + 1) (k t * deriv k t) t :=
      (((hdk.pow 2).div_const 2).add_const 1).congr_deriv (by ring)
    have hpow0 : HasDerivAt (fun s ↦ k s ^ 2 / 2) (k t * deriv k t) t :=
      ((hdk.pow 2).div_const 2).congr_deriv (by ring)
    have hfn : (fun s ↦ (k s ^ 2 / 2 + 1) • nT lp lm s - k s • nS lp lm s +
        (k s ^ 2 / 2) • nVec lp lm s) = nT lpBar lmBar := by
      ext s i
      simp only [nT_def, lpBar, lmBar, ellTildePlus_def, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    have hd1 : HasDerivAt (fun s ↦ (k s ^ 2 / 2 + 1) • nT lp lm s)
        ((k t * deriv k t) • nT lp lm t + (k t ^ 2 / 2 + 1) •
          (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t)) t :=
      (hpow.smul hdT).congr_deriv (by module)
    have hd2 : HasDerivAt (fun s ↦ k s • nS lp lm s)
        (deriv k t • nS lp lm t + k t •
          (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t)) t :=
      (hdk.smul hdS).congr_deriv (by module)
    have hd3 : HasDerivAt (fun s ↦ (k s ^ 2 / 2) • nVec lp lm s)
        ((k t * deriv k t) • nVec lp lm t + (k t ^ 2 / 2) •
          (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t)) t :=
      (hpow0.smul hdV).congr_deriv (by module)
    have hd : HasDerivAt (fun s ↦ (k s ^ 2 / 2 + 1) • nT lp lm s - k s • nS lp lm s +
        (k s ^ 2 / 2) • nVec lp lm s) (k1Bar • nSBar + kTBar • nVBar) t := by
      refine ((hd1.sub hd2).add hd3).congr_deriv ?_
      rw [hnSBar, hnVBar]
      dsimp only [k1Bar, kTBar]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hd
  have hdnSBar_eq : HasDerivAt (nS lpBar lmBar)
      (k1Bar • nTBar + (-kSBar) • nVBar) t := by
    have hpow1 : HasDerivAt (fun s ↦ -(k s ^ 2 / 2)) (-(k t * deriv k t)) t :=
      (((hdk.pow 2).div_const 2).fun_neg).congr_deriv (by ring)
    have hpow2 : HasDerivAt (fun s ↦ 1 - k s ^ 2 / 2) (-(k t * deriv k t)) t :=
      ((hasDerivAt_const t 1).sub ((hdk.pow 2).div_const 2)).congr_deriv (by ring)
    have hfn : (fun s ↦ (-(k s ^ 2 / 2)) • nT lp lm s + k s • nS lp lm s +
        (1 - k s ^ 2 / 2) • nVec lp lm s) = nS lpBar lmBar := by
      ext s i
      simp only [nS_def, lpBar, lmBar, ellTildePlus_def, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    have hd1 : HasDerivAt (fun s ↦ (-(k s ^ 2 / 2)) • nT lp lm s)
        ((-(k t * deriv k t)) • nT lp lm t + (-(k t ^ 2 / 2)) •
          (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t)) t :=
      (hpow1.smul hdT).congr_deriv (by module)
    have hd2 : HasDerivAt (fun s ↦ k s • nS lp lm s)
        (deriv k t • nS lp lm t + k t •
          (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t)) t :=
      (hdk.smul hdS).congr_deriv (by module)
    have hd3 : HasDerivAt (fun s ↦ (1 - k s ^ 2 / 2) • nVec lp lm s)
        ((-(k t * deriv k t)) • nVec lp lm t + (1 - k t ^ 2 / 2) •
          (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t)) t :=
      (hpow2.smul hdV).congr_deriv (by module)
    have hd : HasDerivAt (fun s ↦ (-(k s ^ 2 / 2)) • nT lp lm s + k s • nS lp lm s +
        (1 - k s ^ 2 / 2) • nVec lp lm s) (k1Bar • nTBar + (-kSBar) • nVBar) t := by
      refine ((hd1.add hd2).add hd3).congr_deriv ?_
      rw [hnTBar, hnVBar]
      dsimp only [k1Bar, kSBar]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hd
  have hdlpBar : HasDerivAt lpBar
      (k1Bar • lpBar t + (2 * ((kTBar - kSBar) / 2)) • nVec lpBar lmBar t) t := by
    have hfn : (fun s ↦ nT lpBar lmBar s + nS lpBar lmBar s) = lpBar := by
      ext s i; exact congr_fun (nT_add_nS lpBar lmBar s) i
    have hd : HasDerivAt (nT lpBar lmBar + nS lpBar lmBar)
        (k1Bar • lpBar t + (2 * ((kTBar - kSBar) / 2)) • nVec lpBar lmBar t) t := by
      refine (hdnTBar_eq.add hdnSBar_eq).congr_deriv ?_
      change k1Bar • nSBar + kTBar • nVBar + (k1Bar • nTBar + (-kSBar) • nVBar) = _
      have hadd : nTBar + nSBar = lpBar t := nT_add_nS lpBar lmBar t
      rw [← hadd]
      module
    rwa [show nT lpBar lmBar + nS lpBar lmBar = lpBar from hfn] at hd
  have hdlmBar : HasDerivAt lmBar
      ((-k1Bar) • lmBar t + (2 * ((kTBar + kSBar) / 2)) • nVec lpBar lmBar t) t := by
    have hfn : (fun s ↦ nT lpBar lmBar s - nS lpBar lmBar s) = lmBar := by
      ext s i; exact congr_fun (nT_sub_nS lpBar lmBar s) i
    have hd : HasDerivAt (nT lpBar lmBar - nS lpBar lmBar)
        ((-k1Bar) • lmBar t + (2 * ((kTBar + kSBar) / 2)) • nVec lpBar lmBar t) t := by
      refine (hdnTBar_eq.sub hdnSBar_eq).congr_deriv ?_
      change k1Bar • nSBar + kTBar • nVBar - (k1Bar • nTBar + (-kSBar) • nVBar) = _
      have hsub : nTBar - nSBar = lmBar t := nT_sub_nS lpBar lmBar t
      rw [← hsub]
      module
    rwa [show nT lpBar lmBar - nS lpBar lmBar = lmBar from hfn] at hd
  have hdγBar :
      HasDerivAt γBar (((aBar + bBar) / 2) • lpBar t + ((aBar - bBar) / 2) • lmBar t) t := by
    have hsub : bCoeff γ lp lm t + lam t * kappa1 lp lm t + lam t * kappaS lp lm t =
        -(k t * aCoeff γ lp lm t) := by
      rw [aCoeff_def, bCoeff_def, kappaS_def]; linarith [hrel t ht]
    refine (hdγ.add (hdlam.smul hdtilde)).congr_deriv ?_
    dsimp only [aBar, bBar, lpBar, lmBar]
    rw [ellTildePlus_def]
    have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
        (lam t • (kappaT lp lm t • nT lp lm t +
          (kappa1 lp lm t + kappaS lp lm t) • nS lp lm t +
          kappaT lp lm t • nVec lp lm t) +
          deriv lam t • (nT lp lm t + nVec lp lm t)) =
        (aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappa1 lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
          (deriv lam t + lam t * kappaT lp lm t) • nVec lp lm t := by
      module
    rw [heq1, hsub]
    module
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt h4Bar hdlpBar hdlmBar
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt h4Bar hdγBar
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

/-- **Characterization of `(ℓ̃^+, ℓ̄^-)`-Bertrand curves** (`Theorem lightlike-mate-6`). -/
theorem isBertrandCurve_tildeLp_lm_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) +
          (alphaCoeff γ lm t - betaCoeff γ lp t) +
          lam t * (kappa1 lp lm t + kappa2 lp lm t - kappa3 lp lm t) = 0 := by
  have hsymm : IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar) :=
    isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)
  exact hsymm.symm.trans (isBertrandCurve_tildeLp_lp_iff hI h)

/-- **Equivalence of `(ℓ̃^+, ℓ̄^+)` and `(ℓ̃^+, ℓ̄^-)` Bertrand curves**. -/
theorem isBertrandCurve_tildeLp_lp_iff_tildeLp_lm {I : Set ℝ}
    {γ lp lm : ℝ → Fin 3 → ℝ} :
    IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun _ lmBar ↦ lmBar) :=
  isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)

/-- **Curvature formulas for `(ℓ̃^+, ℓ̄^-)`-mates** (resolving the `ℓ̃^-` and `-2k` typos and
`κ̄^T` sign in Prop. `curvature-lightlike-mate-6` via reflection of `curvature_tildeLp_lp`). -/
theorem curvature_tildeLp_lm {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) +
      (alphaCoeff γ lm t - betaCoeff γ lp t) +
      lam t * (kappa1 lp lm t + kappa2 lp lm t - kappa3 lp lm t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • ellTildePlus lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s - (2 * k s) • nS lp lm s + (k s ^ 2 - 1) • nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let k1Bar := -(k t * kappa1 lp lm t + kappaT lp lm t + k t * kappaS lp lm t)
    let kTBar := -(k t ^ 2 / 2 - 1) * kappa1 lp lm t - k t * kappaT lp lm t -
      k t ^ 2 / 2 * kappaS lp lm t - deriv k t
    let kSBar := k t ^ 2 / 2 * kappa1 lp lm t + k t * kappaT lp lm t +
      (k t ^ 2 / 2 + 1) * kappaS lp lm t + deriv k t
    let aBar := deriv lam t + lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2 +
      aCoeff γ lp lm t
    let bBar := -(deriv lam t + lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2)
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧ alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have hcurv := curvature_tildeLp_lp hI h hlam hk hrel ht
  let lp0 : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
  let lm0 : ℝ → Fin 3 → ℝ := fun s ↦
    (k s ^ 2 + 1) • nT lp lm s - (2 * k s) • nS lp lm s + (k s ^ 2 - 1) • nVec lp lm s
  have hBar0 : IsLightconeFramedCurve I γBar lp0 lm0 := by
    have hlm0_cd : ContDiffOn ℝ ∞ lm0 I :=
      ((((hk.pow 2).add contDiffOn_const).smul (contDiffOn_nT h.2.1 h.2.2.1)).sub
        ((contDiffOn_const.mul hk).smul (contDiffOn_nS h.2.1 h.2.2.1))).add
        ((((hk.pow 2).sub contDiffOn_const).smul (contDiffOn_nVec h.2.1 h.2.2.1)))
    let a0 : ℝ → ℝ := fun s ↦
      deriv lam s + lam s * kappaT lp lm s - k s ^ 2 * aCoeff γ lp lm s / 2 + aCoeff γ lp lm s
    let b0 : ℝ → ℝ := fun s ↦
      deriv lam s + lam s * kappaT lp lm s - k s ^ 2 * aCoeff γ lp lm s / 2
    refine ⟨h.1.add (hlam.smul (contDiffOn_ellTildePlus h.2.1 h.2.2.1)),
      contDiffOn_ellTildePlus h.2.1 h.2.2.1, hlm0_cd,
      fun s hs ↦ delta4_constructed_tildeLp (h.2.2.2.1 s hs) (k s),
      fun s ↦ (a0 s + b0 s) / 2, fun s ↦ (a0 s - b0 s) / 2,
      ((((((ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl).add
        (hlam.mul (contDiffOn_kappaT hI.isOpen h))).sub
        (((hk.pow 2).mul (contDiffOn_aCoeff hI.isOpen h)).div_const 2)).add
        (contDiffOn_aCoeff hI.isOpen h)).add
        (((ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl).add
          (hlam.mul (contDiffOn_kappaT hI.isOpen h))).sub
          (((hk.pow 2).mul (contDiffOn_aCoeff hI.isOpen h)).div_const 2))).div_const 2),
      ((((((ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl).add
        (hlam.mul (contDiffOn_kappaT hI.isOpen h))).sub
        (((hk.pow 2).mul (contDiffOn_aCoeff hI.isOpen h)).div_const 2)).add
        (contDiffOn_aCoeff hI.isOpen h)).sub
        (((ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl).add
          (hlam.mul (contDiffOn_kappaT hI.isOpen h))).sub
          (((hk.pow 2).mul (contDiffOn_aCoeff hI.isOpen h)).div_const 2))).div_const 2),
      fun s hs ↦ ?_⟩
    have hdγ := hasDerivAt_gamma_orthonormal h hs
    have hdlam : HasDerivAt lam (deriv lam s) s :=
      ((hlam.differentiableOn (by simp) s hs).differentiableAt
        (hI.isOpen.mem_nhds hs)).hasDerivAt
    have hdtilde := hasDerivAt_ellTildePlus hI.isOpen h hs
    have hsub : bCoeff γ lp lm s + lam s * kappa1 lp lm s + lam s * kappaS lp lm s =
        -(k s * aCoeff γ lp lm s) := by
      rw [aCoeff_def, bCoeff_def, kappaS_def]; linarith [hrel s hs]
    refine (hdγ.add (hdlam.smul hdtilde)).congr_deriv ?_
    dsimp only [a0, b0, lp0, lm0]
    rw [ellTildePlus_def]
    have heq1 : (aCoeff γ lp lm s • nT lp lm s + bCoeff γ lp lm s • nS lp lm s) +
        (lam s • (kappaT lp lm s • nT lp lm s +
          (kappa1 lp lm s + kappaS lp lm s) • nS lp lm s +
          kappaT lp lm s • nVec lp lm s) +
          deriv lam s • (nT lp lm s + nVec lp lm s)) =
        (aCoeff γ lp lm s + deriv lam s + lam s * kappaT lp lm s) • nT lp lm s +
          (bCoeff γ lp lm s + lam s * kappa1 lp lm s + lam s * kappaS lp lm s) • nS lp lm s +
          (deriv lam s + lam s * kappaT lp lm s) • nVec lp lm s := by
      module
    rw [heq1, hsub]
    module
  have hr1 := kappa1_reflection hI.isOpen hBar0 ht
  have hr2 := kappa2_reflection lp0 lm0 t
  have hr3 := kappa3_reflection lp0 lm0 t
  have hrα := alphaCoeff_reflection γBar lm0 t
  have hrβ := betaCoeff_reflection γBar lp0 t
  change kappa1 lm0 lp0 t = _ ∧ kappa2 lm0 lp0 t = _ ∧ kappa3 lm0 lp0 t = _ ∧
    alphaCoeff γBar lp0 t = _ ∧ betaCoeff γBar lm0 t = _
  rw [hr1, hr2, hr3, ← hrα, ← hrβ]
  refine ⟨by dsimp only [k1Bar]; linarith [hcurv.1],
    by dsimp only [kTBar, kSBar]; linarith [hcurv.2.2.1],
    by dsimp only [kTBar, kSBar]; linarith [hcurv.2.1],
    by dsimp only [aBar, bBar]; linarith [hcurv.2.2.2.2],
    by dsimp only [aBar, bBar]; linarith [hcurv.2.2.2.1]⟩

/-- **Characterization of `(ℓ̃^-, ℓ̄^+)`-Bertrand curves** (`Theorem lightlike-mate-7`). -/
theorem isBertrandCurve_tildeLm_lp_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) -
          (alphaCoeff γ lm t - betaCoeff γ lp t) -
          lam t * (kappa1 lp lm t - kappa2 lp lm t + kappa3 lp lm t) = 0 := by
  have h1 : IsBertrandCurve I γ lm lp (ellTildePlus lm lp) (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) := by
    constructor <;> rintro ⟨γBar, lpBar, lmBar, ha, hb, hnz, lam, hlam, hdnz, heq⟩ <;>
      refine ⟨γBar, lpBar, lmBar, ha.reflection, hb, fun t ht ↦ ?_, lam, hlam, hdnz, fun t ht ↦ ?_⟩
    · rw [← ellTildePlus_reflection lp lm t]; exact hnz t ht
    · rw [← ellTildePlus_reflection lp lm t]; exact heq t ht
    · rw [ellTildePlus_reflection lp lm t]; exact hnz t ht
    · rw [ellTildePlus_reflection lp lm t]; exact heq t ht
  rw [← h1, isBertrandCurve_tildeLp_lp_iff hI h.reflection]
  constructor <;> rintro ⟨lam, k, hlam, hk, hdnz, hrel⟩
  · refine ⟨lam, k, hlam, hk, hdnz, fun t ht ↦ ?_⟩
    have h1' := hrel t ht
    rw [← alphaCoeff_reflection γ lm t, ← betaCoeff_reflection γ lp t,
      kappa1_reflection hI.isOpen h ht, kappa2_reflection lp lm t,
      kappa3_reflection lp lm t] at h1'
    linarith
  · refine ⟨lam, k, hlam, hk, hdnz, fun t ht ↦ ?_⟩
    have h1' := hrel t ht
    rw [← alphaCoeff_reflection γ lm t, ← betaCoeff_reflection γ lp t,
      kappa1_reflection hI.isOpen h ht, kappa2_reflection lp lm t,
      kappa3_reflection lp lm t]
    linarith

/-- **Curvature formulas for `(ℓ̃^-, ℓ̄^+)`-mates** (`Proposition curvature-lightlike-mate-7`). -/
theorem curvature_tildeLm_lp {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) -
      (alphaCoeff γ lm t - betaCoeff γ lp t) -
      lam t * (kappa1 lp lm t - kappa2 lp lm t + kappa3 lp lm t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • ellTildeMinus lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := ellTildeMinus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s + (2 * k s) • nS lp lm s + (-k s ^ 2 + 1) • nVec lp lm s
    let k1Bar := -k t * kappa1 lp lm t - kappaT lp lm t + k t * kappaS lp lm t
    let kTBar := -(k t ^ 2 / 2 - 1) * kappa1 lp lm t - k t * kappaT lp lm t +
      k t ^ 2 / 2 * kappaS lp lm t + deriv k t
    let kSBar := -k t ^ 2 / 2 * kappa1 lp lm t - k t * kappaT lp lm t +
      (k t ^ 2 / 2 + 1) * kappaS lp lm t + deriv k t
    let aBar := deriv lam t - lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2 +
      aCoeff γ lp lm t
    let bBar := deriv lam t - lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧ alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have hrel' : ∀ s ∈ I, k s * (alphaCoeff γ lp s + betaCoeff γ lm s) +
      (alphaCoeff γ lp s - betaCoeff γ lm s) +
      lam s * (kappa1 lm lp s + kappa2 lm lp s - kappa3 lm lp s) = 0 := by
    intro s hs
    rw [← alphaCoeff_reflection γ lm s, ← betaCoeff_reflection γ lp s,
      kappa1_reflection hI.isOpen h hs, kappa2_reflection lp lm s, kappa3_reflection lp lm s]
    linarith [hrel s hs]
  have hc := curvature_tildeLp_lp hI h.reflection hlam hk hrel' ht
  have heq_γ : (fun s ↦ γ s + lam s • ellTildePlus lm lp s) = γBar := by
    ext s i; simp only [γBar, ellTildePlus_reflection]
  have heq_lp : ellTildePlus lm lp = lpBar := by
    ext s i; exact congr_fun (ellTildePlus_reflection lp lm s) i
  have heq_lm : (fun s ↦ (k s ^ 2 + 1) • nT lm lp s - (2 * k s) • nS lm lp s +
      (k s ^ 2 - 1) • nVec lm lp s) = lmBar := by
    ext s i
    rw [nT_reflection, nS_reflection, nVec_reflection]
    simp only [lmBar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  change kappa1 lpBar lmBar t = _ ∧ kappa2 lpBar lmBar t = _ ∧ kappa3 lpBar lmBar t = _ ∧
    alphaCoeff γBar lmBar t = _ ∧ betaCoeff γBar lpBar t = _
  dsimp only at hc
  rw [heq_γ, heq_lp, heq_lm, kappa1_reflection hI.isOpen h ht] at hc
  have hkt : kappaT lm lp t = -kappaT lp lm t := by
    rw [kappaT_def, kappaT_def, kappa2_reflection lp lm t, kappa3_reflection lp lm t]; ring
  have hks : kappaS lm lp t = kappaS lp lm t := by
    rw [kappaS_def, kappaS_def, kappa2_reflection lp lm t, kappa3_reflection lp lm t]; ring
  have ha : aCoeff γ lm lp t = aCoeff γ lp lm t := by
    rw [aCoeff_def, aCoeff_def, alphaCoeff_reflection γ lm t,
      betaCoeff_reflection γ lp t]; ring
  rw [hkt, hks, ha] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [k1Bar]; linarith [hc.1]
  · dsimp only [kTBar, kSBar]; linarith [hc.2.1]
  · dsimp only [kTBar, kSBar]; linarith [hc.2.2.1]
  · dsimp only [aBar, bBar]; linarith [hc.2.2.2.1]
  · dsimp only [aBar, bBar]; linarith [hc.2.2.2.2]

/-- **Characterization of `(ℓ̃^-, ℓ̄^-)`-Bertrand curves** (`Theorem lightlike-mate-8`). -/
theorem isBertrandCurve_tildeLm_lm_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar) ↔
      ∃ lam k : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ k I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) -
          (alphaCoeff γ lm t - betaCoeff γ lp t) -
          lam t * (kappa1 lp lm t - kappa2 lp lm t + kappa3 lp lm t) = 0 := by
  have hsymm : IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar) :=
    isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)
  exact hsymm.symm.trans (isBertrandCurve_tildeLm_lp_iff hI h)

/-- **Equivalence of `(ℓ̃^-, ℓ̄^+)` and `(ℓ̃^-, ℓ̄^-)` Bertrand curves**. -/
theorem isBertrandCurve_tildeLm_lp_iff_tildeLm_lm {I : Set ℝ}
    {γ lp lm : ℝ → Fin 3 → ℝ} :
    IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) ↔
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun _ lmBar ↦ lmBar) :=
  isBertrandCurve_reflection_right (fun _ _ _ _ ↦ rfl)

/-- **Curvature formulas for `(ℓ̃^-, ℓ̄^-)`-mates** (`Proposition curvature-lightlike-mate-8`). -/
theorem curvature_tildeLm_lm {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hrel : ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) -
      (alphaCoeff γ lm t - betaCoeff γ lp t) -
      lam t * (kappa1 lp lm t - kappa2 lp lm t + kappa3 lp lm t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • ellTildeMinus lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s + (2 * k s) • nS lp lm s + (-k s ^ 2 + 1) • nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := ellTildeMinus lp lm
    let k1Bar := k t * kappa1 lp lm t + kappaT lp lm t - k t * kappaS lp lm t
    let kTBar := (k t ^ 2 / 2 - 1) * kappa1 lp lm t + k t * kappaT lp lm t -
      k t ^ 2 / 2 * kappaS lp lm t - deriv k t
    let kSBar := -k t ^ 2 / 2 * kappa1 lp lm t - k t * kappaT lp lm t +
      (k t ^ 2 / 2 + 1) * kappaS lp lm t + deriv k t
    let aBar := deriv lam t - lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2 +
      aCoeff γ lp lm t
    let bBar := -(deriv lam t - lam t * kappaT lp lm t - k t ^ 2 * aCoeff γ lp lm t / 2)
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧ alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have hrel' : ∀ s ∈ I, k s * (alphaCoeff γ lp s + betaCoeff γ lm s) +
      (alphaCoeff γ lp s - betaCoeff γ lm s) +
      lam s * (kappa1 lm lp s + kappa2 lm lp s - kappa3 lm lp s) = 0 := by
    intro s hs
    rw [← alphaCoeff_reflection γ lm s, ← betaCoeff_reflection γ lp s,
      kappa1_reflection hI.isOpen h hs, kappa2_reflection lp lm s, kappa3_reflection lp lm s]
    linarith [hrel s hs]
  have hc := curvature_tildeLp_lm hI h.reflection hlam hk hrel' ht
  have heq_γ : (fun s ↦ γ s + lam s • ellTildePlus lm lp s) = γBar := by
    ext s i; simp only [γBar, ellTildePlus_reflection]
  have heq_lm : ellTildePlus lm lp = lmBar := by
    ext s i; exact congr_fun (ellTildePlus_reflection lp lm s) i
  have heq_lp : (fun s ↦ (k s ^ 2 + 1) • nT lm lp s - (2 * k s) • nS lm lp s +
      (k s ^ 2 - 1) • nVec lm lp s) = lpBar := by
    ext s i
    rw [nT_reflection, nS_reflection, nVec_reflection]
    simp only [lpBar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  change kappa1 lpBar lmBar t = _ ∧ kappa2 lpBar lmBar t = _ ∧ kappa3 lpBar lmBar t = _ ∧
    alphaCoeff γBar lmBar t = _ ∧ betaCoeff γBar lpBar t = _
  dsimp only at hc
  rw [heq_γ, heq_lp, heq_lm, kappa1_reflection hI.isOpen h ht] at hc
  have hkt : kappaT lm lp t = -kappaT lp lm t := by
    rw [kappaT_def, kappaT_def, kappa2_reflection lp lm t, kappa3_reflection lp lm t]; ring
  have hks : kappaS lm lp t = kappaS lp lm t := by
    rw [kappaS_def, kappaS_def, kappa2_reflection lp lm t, kappa3_reflection lp lm t]; ring
  have ha : aCoeff γ lm lp t = aCoeff γ lp lm t := by
    rw [aCoeff_def, aCoeff_def, alphaCoeff_reflection γ lm t,
      betaCoeff_reflection γ lp t]; ring
  rw [hkt, hks, ha] at hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [k1Bar]; linarith [hc.1]
  · dsimp only [kTBar, kSBar]; linarith [hc.2.1]
  · dsimp only [kTBar, kSBar]; linarith [hc.2.2.1]
  · dsimp only [aBar, bBar]; linarith [hc.2.2.2.1]
  · dsimp only [aBar, bBar]; linarith [hc.2.2.2.2]

end

end Papers.arxiv_2412_10708
