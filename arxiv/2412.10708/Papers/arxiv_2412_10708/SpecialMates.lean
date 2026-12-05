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

public import Papers.arxiv_2412_10708.LightlikeMates

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Section 2 & Section 2.1 Remarks: Auxiliary Frame `(γ, ℓ̃^+, ℓ̃^-)` and Evolute Mates

This module formalizes the Section 2 auxiliary lightcone pair remark (`main.tex:395`) and the
pseudo-circular / mixed-type evolute constructions in the remarks of Section 2.1 of
Nakatsuyama–Takahashi, *Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space*
(`arXiv:2412.10708`):

1. **Auxiliary frame `(γ, ℓ̃^+, ℓ̃^-)`**: `isLightconeFramedCurve_ellTilde_iff` characterizes when
   `(γ, ellTildePlus lp lm, ellTildeMinus lp lm)` is itself a lightcone framed curve on `I` (iff
   `α = β`, equivalently `b = 0`), and `exists_not_isLightconeFramedCurve_ellTilde` exhibits a
   concrete curve for which `(ℓ̃^+, ℓ̃^-)` takes values in `Δ₄` yet `(γ, ℓ̃^+, ℓ̃^-)` fails to be
   a lightcone framed curve.
2. **Evolutes in `Remark lightlike-mate-1-re` and `Remark lightlike-mate-3-re`**:
   `evolute_lp_lp_of_kappa3_ne_zero`, `evolute_lp_lp_of_beta_ne_zero`,
   `evolute_lm_lp_of_kappa2_ne_zero`, and `evolute_lm_lp_of_alpha_ne_zero`.
3. **Pseudo-circular evolutes in remarks after `curvature-lightlike-mate-5` and
   `curvature-lightlike-mate-7`**: `evolute_tildeLp_lp_case0`, `evolute_tildeLp_lp_case1`,
   `evolute_tildeLp_lp_caseNeg1`, `evolute_tildeLm_lp_case0`, `evolute_tildeLm_lp_case1`, and
   `evolute_tildeLm_lp_caseNeg1`.

## Source correspondence

- Section 2 (`(γ, ℓ̃^+, ℓ̃^-)` observation): `isLightconeFramedCurve_ellTilde_iff`,
  `exists_not_isLightconeFramedCurve_ellTilde`.
- Section 2.1 (`Remark lightlike-mate-1-re`): `evolute_lp_lp_of_kappa3_ne_zero`,
  `evolute_lp_lp_of_beta_ne_zero`.
- Section 2.1 (`Remark lightlike-mate-3-re`): `evolute_lm_lp_of_kappa2_ne_zero`,
  `evolute_lm_lp_of_alpha_ne_zero`.
- Section 2.1 (Remarks after `curvature-lightlike-mate-5` & `curvature-lightlike-mate-7`):
  `evolute_tildeLp_lp_case0`, `evolute_tildeLp_lp_case1`, `evolute_tildeLp_lp_caseNeg1`,
  `evolute_tildeLm_lp_case0`, `evolute_tildeLm_lp_case1`, `evolute_tildeLm_lp_caseNeg1`.

## Formalization Notes

- In `Remark lightlike-mate-1-re` (2), the source prints `k(t) = κ₂(t)` and
  `ℓ̄^-(t) = κ₂²(t) ℓ^+(t) + ℓ^-(t) + 2 β(t) n(t)`; the mate equation `k β = λ κ₃` with
  `λ = β` requires `k = κ₃` and `ℓ̄^- = κ₃² ℓ^+ + ℓ^- + 2 κ₃ n`
  (`evolute_lp_lp_of_beta_ne_zero`).
- In the Remark (1) after `curvature-lightlike-mate-7`, `ℓ̄^+(t)` is printed as `ℓ̃^+(t)` instead
  of `ℓ̃^-(t)` (`evolute_tildeLm_lp_case0`).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Auxiliary Lightcone Pair `(γ, ℓ̃^+, ℓ̃^-)` -/

/-- The auxiliary lightlike frame `(γ, ℓ̃^+, ℓ̃^-)` is a lightcone framed curve on an open
interval `I` if and only if `α(t) = β(t)` (equivalently `b(t) = 0`) for all `t ∈ I`. -/
theorem isLightconeFramedCurve_ellTilde_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsLightconeFramedCurve I γ (ellTildePlus lp lm) (ellTildeMinus lp lm) ↔
      ∀ t ∈ I, alphaCoeff γ lm t = betaCoeff γ lp t := by
  constructor
  · intro hT t ht
    have hd1 := hasDerivAt_gamma_orthonormal h ht
    have hd2 := alphaCoeff_eq_of_isLightconeFramedCurve hT t ht
    have heq := hd1.unique hd2
    have h4 := h.2.2.2.1 t ht
    have hin2 : minkowskiInner (alphaCoeff γ (ellTildeMinus lp lm) t • ellTildePlus lp lm t +
        betaCoeff γ (ellTildePlus lp lm) t • ellTildeMinus lp lm t) (nS lp lm t) = 0 := by
      rw [ellTildePlus_def, ellTildeMinus_def, minkowskiInner_add_left, minkowskiInner_smul_left,
        minkowskiInner_smul_left, minkowskiInner_add_left, minkowskiInner_sub_left,
        minkowskiInner_nT_nS h4, minkowskiInner_comm (nVec lp lm t), minkowskiInner_nS_nVec]
      ring
    have hin : minkowskiInner (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t)
        (nS lp lm t) = 0 := by
      rw [heq, hin2]
    rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
      minkowskiInner_nT_nS h4, minkowskiInner_nS_self h4, bCoeff_def] at hin
    linarith
  · intro hαβ
    refine ⟨h.1, contDiffOn_ellTildePlus h.2.1 h.2.2.1,
      contDiffOn_ellTildeMinus h.2.1 h.2.2.1,
      fun t ht ↦ ellTildePlus_ellTildeMinus_mem_Delta4 (h.2.2.2.1 t ht),
      fun t ↦ aCoeff γ lp lm t / 2, fun t ↦ aCoeff γ lp lm t / 2,
      (contDiffOn_aCoeff hI.isOpen h).div_const 2,
      (contDiffOn_aCoeff hI.isOpen h).div_const 2, fun t ht ↦ ?_⟩
    refine (hasDerivAt_gamma_orthonormal h ht).congr_deriv ?_
    have hb : bCoeff γ lp lm t = 0 := by rw [bCoeff_def, hαβ t ht, sub_self]
    rw [hb, zero_smul, add_zero, ellTildePlus_def, ellTildeMinus_def]
    module

/-- Concrete lightcone framed curve `(γ, ℓ^+, ℓ^-)` on `ℝ` for which `(ℓ̃^+, ℓ̃^-) : ℝ → Δ₄`
everywhere, yet `(γ, ℓ̃^+, ℓ̃^-)` is not a lightcone framed curve (`main.tex:395`). -/
theorem exists_not_isLightconeFramedCurve_ellTilde :
    ∃ γ lp lm : ℝ → Fin 3 → ℝ,
      IsLightconeFramedCurve Set.univ γ lp lm ∧
      (∀ t : ℝ, (ellTildePlus lp lm t, ellTildeMinus lp lm t) ∈ Delta4) ∧
      ¬ IsLightconeFramedCurve Set.univ γ (ellTildePlus lp lm) (ellTildeMinus lp lm) := by
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![0, t, 0]
  let lp : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, 1, 0]
  let lm : ℝ → Fin 3 → ℝ := fun _ ↦ ![1, -1, 0]
  have hγ_cd : ContDiffOn ℝ ∞ γ Set.univ := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_id
    · exact contDiffOn_const
  have hγ_deriv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt γ ((1 / 2 : ℝ) • lp t + (-(1 / 2 : ℝ)) • lm t) t := by
    intro t _
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [γ, lp, lm] using hasDerivAt_const t (0 : ℝ)
    · exact (hasDerivAt_id t).congr_deriv (by simp [lp, lm]; norm_num)
    · simpa [γ, lp, lm] using hasDerivAt_const t (0 : ℝ)
  have h4 : ∀ t ∈ (Set.univ : Set ℝ), (lp t, lm t) ∈ Delta4 := by
    intro t _
    refine ⟨⟨fun hz ↦ by have := congr_fun hz 0; norm_num [lp] at this, ?_⟩,
      ⟨fun hz ↦ by have := congr_fun hz 0; norm_num [lm] at this, ?_⟩, ?_⟩
    · simp [lp, minkowskiInner_apply]
    · simp [lm, minkowskiInner_apply]
    · simp [lp, lm, minkowskiInner_apply]; norm_num
  have hcurv : IsLightconeFramedCurve Set.univ γ lp lm :=
    ⟨hγ_cd, contDiffOn_const, contDiffOn_const, h4, fun _ ↦ 1 / 2, fun _ ↦ -(1 / 2),
      contDiffOn_const, contDiffOn_const, hγ_deriv⟩
  refine ⟨γ, lp, lm, hcurv, fun t ↦ ellTildePlus_ellTildeMinus_mem_Delta4 (h4 t trivial), ?_⟩
  rw [isLightconeFramedCurve_ellTilde_iff isOpenInterval_univ hcurv]
  intro hEq
  have h0 := hEq 0 trivial
  have hd : deriv γ 0 = (1 / 2 : ℝ) • lp 0 + (-(1 / 2 : ℝ)) • lm 0 :=
    (hγ_deriv 0 trivial).deriv
  have hα : alphaCoeff γ lm 0 = 1 / 2 := by
    rw [alphaCoeff_def, hd]; simp [lp, lm, minkowskiInner_apply]; norm_num
  have hβ : betaCoeff γ lp 0 = -(1 / 2) := by
    rw [betaCoeff_def, hd]; simp [lp, lm, minkowskiInner_apply]; norm_num
  rw [hα, hβ] at h0
  norm_num at h0

/-! ### 2. Algebraic Identities & Mate Builder Helpers for Section 2.1 Remarks -/

/-- Exact identity `ℓ^+(t) + ℓ^-(t) + 2 n(t) = 2 ℓ̃^+(t)` used in Remarks `1` and `3`. -/
theorem lp_add_lm_add_two_nVec (lp lm : ℝ → Fin 3 → ℝ) (t : ℝ) :
    lp t + lm t + (2 : ℝ) • nVec lp lm t = (2 : ℝ) • ellTildePlus lp lm t := by
  ext i
  simp only [ellTildePlus_def, nT_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma denseNonzeroOn_div {I : Set ℝ} {f g : ℝ → ℝ}
    (hf : DenseNonzeroOn I f) (hg : ∀ t ∈ I, g t ≠ 0) :
    DenseNonzeroOn I (fun t ↦ f t / g t) := by
  intro t ht
  have heq : {s ∈ I | f s / g s ≠ 0} = {s ∈ I | f s ≠ 0} := by
    ext s
    simp only [Set.mem_ofPred_eq, ne_eq, div_eq_zero_iff]
    exact ⟨fun ⟨hs, h⟩ ↦ ⟨hs, fun hf0 ↦ h (Or.inl hf0)⟩,
      fun ⟨hs, hf0⟩ ↦ ⟨hs, fun h ↦ h.elim hf0 (hg s hs)⟩⟩
  rw [heq]
  exact hf ht

private lemma denseNonzeroOn_neg_two_mul {I : Set ℝ} {f : ℝ → ℝ} (hf : DenseNonzeroOn I f) :
    DenseNonzeroOn I (fun t ↦ -(2 * f t)) := by
  intro t ht
  have heq : {s ∈ I | -(2 * f s) ≠ 0} = {s ∈ I | f s ≠ 0} := by
    ext s
    simp
  rw [heq]
  exact hf ht

private lemma areMates_lp_lp_of_rel {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hdnz : DenseNonzeroOn I lam)
    (hrel : ∀ t ∈ I, k t * betaCoeff γ lp t = lam t * kappa3 lp lm t) :
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • lp t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ k t ^ 2 • lp t + lm t + (2 * k t) • nVec lp lm t
    AreMates I γ lp lm γBar lp lmBar lp lp := by
  intro γBar lmBar
  have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I :=
    (((hk.pow 2).smul h.2.1).add h.2.2.1).add
      ((contDiffOn_const.mul hk).smul (contDiffOn_nVec h.2.1 h.2.2.1))
  have h4Bar : ∀ t ∈ I, (lp t, lmBar t) ∈ Delta4 := by
    intro t ht
    have h4 := h.2.2.2.1 t ht
    refine ⟨h4.1, ⟨fun hz ↦ ?_, ?_⟩, ?_⟩
    · have h1 := congr_arg (minkowskiInner (lp t)) hz
      rw [minkowskiInner_zero_right, minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_smul_right, minkowskiInner_smul_right, h4.1.2, h4.2.2,
        minkowskiInner_lp_nVec] at h1
      norm_num at h1
    · dsimp only [lmBar]
      rw [minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_add_right,
        minkowskiInner_add_right, minkowskiInner_add_right, minkowskiInner_add_right,
        minkowskiInner_add_right, minkowskiInner_add_right]
      simp only [minkowskiInner_smul_left, minkowskiInner_smul_right]
      rw [h4.1.2, h4.2.1.2, h4.2.2, minkowskiInner_comm (lm t) (lp t), h4.2.2,
        minkowskiInner_comm (nVec lp lm t) (lp t), minkowskiInner_lp_nVec,
        minkowskiInner_comm (nVec lp lm t) (lm t), minkowskiInner_lm_nVec,
        minkowskiInner_nVec_self h4]
      ring
    · dsimp only [lmBar]
      rw [minkowskiInner_add_right, minkowskiInner_add_right, minkowskiInner_smul_right,
        minkowskiInner_smul_right, h4.1.2, h4.2.2, minkowskiInner_lp_nVec]
      ring
  let αBar : ℝ → ℝ := fun t ↦
    alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t - betaCoeff γ lp t * k t ^ 2
  let βBar : ℝ → ℝ := fun t ↦ betaCoeff γ lp t
  have hαBar_cd : ContDiffOn ℝ ∞ αBar I :=
    (((contDiffOn_alphaCoeff hI.isOpen h).add
      (ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl)).add
      (hlam.mul (contDiffOn_kappa1 hI.isOpen h))).sub
      ((contDiffOn_betaCoeff hI.isOpen h).mul (hk.pow 2))
  have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lp t + βBar t • lmBar t) t := by
    intro t ht
    have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h t ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    refine (hdγ.add (hdlam.smul (hasDerivAt_lp hI.isOpen h ht))).congr_deriv ?_
    dsimp only [αBar, βBar, lmBar]
    have hr := hrel t ht
    have heq1 : (alphaCoeff γ lm t • lp t + betaCoeff γ lp t • lm t) +
        (lam t • (kappa1 lp lm t • lp t + (2 * kappa3 lp lm t) • nVec lp lm t) +
          deriv lam t • lp t) =
        (alphaCoeff γ lm t + deriv lam t + lam t * kappa1 lp lm t) • lp t +
          betaCoeff γ lp t • lm t + (2 * (lam t * kappa3 lp lm t)) • nVec lp lm t := by module
    rw [heq1, ← hr]
    module
  have hBar : IsLightconeFramedCurve I γBar lp lmBar :=
    ⟨h.1.add (hlam.smul h.2.1), h.2.1, hlmBar_cd, h4Bar, αBar, βBar, hαBar_cd,
      contDiffOn_betaCoeff hI.isOpen h, hγBar_deriv⟩
  exact ⟨h, hBar, fun t ht ↦ ⟨(h.2.2.2.1 t ht).1.1, (h4Bar t ht).1.1⟩,
    lam, hlam, hdnz, fun _ _ ↦ ⟨rfl, rfl⟩⟩

private lemma areMates_tildeLp_lp_of_rel {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hdnz : DenseNonzeroOn I lam)
    (hrel : ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) +
      (alphaCoeff γ lm t - betaCoeff γ lp t) +
      lam t * (kappa1 lp lm t + kappa2 lp lm t - kappa3 lp lm t) = 0) :
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildePlus lp lm t
    let lpBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦
      (k t ^ 2 + 1) • nT lp lm t - (2 * k t) • nS lp lm t + (k t ^ 2 - 1) • nVec lp lm t
    AreMates I γ lp lm γBar lpBar lmBar lpBar lpBar := by
  intro γBar lpBar lmBar
  have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I :=
    ((((hk.pow 2).add contDiffOn_const).smul (contDiffOn_nT h.2.1 h.2.2.1)).sub
      ((contDiffOn_const.mul hk).smul (contDiffOn_nS h.2.1 h.2.2.1))).add
      (((hk.pow 2).sub contDiffOn_const).smul (contDiffOn_nVec h.2.1 h.2.2.1))
  have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := by
    intro t ht
    have h4 := h.2.2.2.1 t ht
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
      nlinarith [sq_nonneg (k t)]
    · dsimp only [lmBar]
      rw [minkowskiInner_add_left, minkowskiInner_sub_left, minkowskiInner_add_right,
        minkowskiInner_sub_right, minkowskiInner_add_right, minkowskiInner_sub_right,
        minkowskiInner_add_right, minkowskiInner_sub_right]
      simp only [minkowskiInner_smul_left, minkowskiInner_smul_right,
        hT, hS, hV, hTS, hTV, hSV, hST, hVT, hVS]
      ring
    · dsimp only [lpBar, lmBar, ellTildePlus_def]
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_sub_right,
        minkowskiInner_add_right, minkowskiInner_sub_right]
      simp only [minkowskiInner_smul_right, hT, hV, hTS, hTV, hVT, hVS]
      ring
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
  have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
    intro t ht
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    refine (hdγ.add (hdlam.smul (hasDerivAt_ellTildePlus hI.isOpen h ht))).congr_deriv ?_
    have hsub : bCoeff γ lp lm t + lam t * kappa1 lp lm t + lam t * kappaS lp lm t =
        -(k t * aCoeff γ lp lm t) := by
      rw [aCoeff_def, bCoeff_def, kappaS_def]; linarith [hrel t ht]
    dsimp only [αBar, βBar, aBar, bBar, lpBar, lmBar]
    rw [ellTildePlus_def]
    have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
        (lam t • (kappaT lp lm t • nT lp lm t + (kappa1 lp lm t + kappaS lp lm t) • nS lp lm t +
          kappaT lp lm t • nVec lp lm t) + deriv lam t • (nT lp lm t + nVec lp lm t)) =
        (aCoeff γ lp lm t + deriv lam t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappa1 lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
          (deriv lam t + lam t * kappaT lp lm t) • nVec lp lm t := by module
    rw [heq1, hsub]
    module
  have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
    ⟨h.1.add (hlam.smul (contDiffOn_ellTildePlus h.2.1 h.2.2.1)),
      contDiffOn_ellTildePlus h.2.1 h.2.2.1, hlmBar_cd, h4Bar, αBar, βBar,
      (haBar_cd.add hbBar_cd).div_const 2, (haBar_cd.sub hbBar_cd).div_const 2, hγBar_deriv⟩
  exact ⟨h, hBar, fun t ht ↦
    ⟨ellTildePlus_ne_zero (h.2.2.2.1 t ht), ellTildePlus_ne_zero (h.2.2.2.1 t ht)⟩,
    lam, hlam, hdnz, fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-! ### 3. Remarks `lightlike-mate-1-re` and `lightlike-mate-3-re` -/

/-- **Mixed-type evolute in `Remark lightlike-mate-1-re` (1)**: when `κ₃ ≠ 0` on `I` and
`DenseNonzeroOn I β`, setting `k = 1` and `λ = β / κ₃` gives an `(ℓ^+, ℓ̄^+)`-mate with
`ℓ̄^+ = ℓ^+` and `ℓ̄^- = ℓ^+ + ℓ^- + 2 n = 2 ℓ̃^+`. -/
theorem evolute_lp_lp_of_kappa3_ne_zero {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk3 : ∀ t ∈ I, kappa3 lp lm t ≠ 0) (hβ : DenseNonzeroOn I (betaCoeff γ lp)) :
    let lam : ℝ → ℝ := fun t ↦ betaCoeff γ lp t / kappa3 lp lm t
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • lp t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ (2 : ℝ) • ellTildePlus lp lm t
    AreMates I γ lp lm γBar lp lmBar lp lp ∧
      IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) := by
  intro lam γBar lmBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_betaCoeff hI.isOpen h).div (contDiffOn_kappa3 hI.isOpen h) hk3
  have hm0 := areMates_lp_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (1 : ℝ)))
    (denseNonzeroOn_div hβ hk3) fun t ht ↦ by
      dsimp only [lam]
      field_simp [hk3 t ht]
  have heq_lm : (fun t ↦ (1 : ℝ) ^ 2 • lp t + lm t + (2 * (1 : ℝ)) • nVec lp lm t) = lmBar := by
    ext t i
    have h1 := congr_fun (lp_add_lm_add_two_nVec lp lm t) i
    simpa [lmBar] using h1
  have hm : AreMates I γ lp lm γBar lp lmBar lp lp := by rwa [← heq_lm]
  exact ⟨hm, γBar, lp, lmBar, hm⟩

/-- **Repaired `Remark lightlike-mate-1-re` (2)**: when `DenseNonzeroOn I β`, setting `k = κ₃`
(repaired from printed `κ₂`) and `λ = β` yields an `(ℓ^+, ℓ̄^+)`-mate with
`ℓ̄^- = κ₃² ℓ^+ + ℓ^- + 2 κ₃ n` (repaired from printed `2 β n`). -/
theorem evolute_lp_lp_of_beta_ne_zero {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hβ : DenseNonzeroOn I (betaCoeff γ lp)) :
    let lam : ℝ → ℝ := betaCoeff γ lp
    let k : ℝ → ℝ := kappa3 lp lm
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • lp t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ k t ^ 2 • lp t + lm t + (2 * k t) • nVec lp lm t
    AreMates I γ lp lm γBar lp lmBar lp lp ∧
      IsBertrandCurve I γ lp lm lp (fun lpBar _ ↦ lpBar) := by
  intro lam k γBar lmBar
  have hm := areMates_lp_lp_of_rel hI h (contDiffOn_betaCoeff hI.isOpen h)
    (contDiffOn_kappa3 hI.isOpen h) hβ fun t _ ↦ by ring
  exact ⟨hm, γBar, lp, lmBar, hm⟩

/-- **Mixed-type evolute in `Remark lightlike-mate-3-re` (1)**: when `κ₂ ≠ 0` on `I` and
`DenseNonzeroOn I α`, setting `k = 1` and `λ = α / κ₂` gives an `(ℓ^-, ℓ̄^+)`-mate with
`ℓ̄^+ = ℓ^-` and `ℓ̄^- = ℓ^+ + ℓ^- + 2 n = 2 ℓ̃^+`. -/
theorem evolute_lm_lp_of_kappa2_ne_zero {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk2 : ∀ t ∈ I, kappa2 lp lm t ≠ 0) (hα : DenseNonzeroOn I (alphaCoeff γ lm)) :
    let lam : ℝ → ℝ := fun t ↦ alphaCoeff γ lm t / kappa2 lp lm t
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • lm t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ (2 : ℝ) • ellTildePlus lp lm t
    AreMates I γ lp lm γBar lm lmBar lm lm ∧
      IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) := by
  intro lam γBar lmBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_alphaCoeff hI.isOpen h).div (contDiffOn_kappa2 hI.isOpen h) hk2
  have hm0 := areMates_lp_lp_of_rel hI h.reflection hlam_cd (contDiffOn_const (c := (-1 : ℝ)))
    (denseNonzeroOn_div hα hk2) fun t ht ↦ by
      dsimp only [lam]
      rw [betaCoeff_reflection γ lm t, kappa3_reflection lp lm t]
      field_simp [hk2 t ht]
  have heq_lm : (fun t ↦ (-1 : ℝ) ^ 2 • lm t + lp t + (2 * (-1 : ℝ)) • nVec lm lp t) =
      lmBar := by
    ext t i
    have h1 := congr_fun (lp_add_lm_add_two_nVec lp lm t) i
    rw [nVec_reflection]
    simp only [lmBar] at h1 ⊢
    calc ((-1 : ℝ) ^ 2 • lm t + lp t + ((2 : ℝ) * (-1 : ℝ)) • (-nVec lp lm t)) i
        = (lp t + lm t + (2 : ℝ) • nVec lp lm t) i := by simp; ring
      _ = ((2 : ℝ) • ellTildePlus lp lm t) i := h1
  rw [heq_lm] at hm0
  obtain ⟨_, hBar, hnz, l', hl', hd', heq'⟩ := hm0
  have hm : AreMates I γ lp lm γBar lm lmBar lm lm := ⟨h, hBar, hnz, l', hl', hd', heq'⟩
  exact ⟨hm, γBar, lm, lmBar, hm⟩

/-- **Mixed-type evolute in `Remark lightlike-mate-3-re` (2)**: when `DenseNonzeroOn I α`,
setting `k = κ₂` and `λ = α` gives an `(ℓ^-, ℓ̄^+)`-mate with
`ℓ̄^+ = ℓ^-` and `ℓ̄^- = ℓ^+ + κ₂² ℓ^- + 2 κ₂ n`. -/
theorem evolute_lm_lp_of_alpha_ne_zero {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hα : DenseNonzeroOn I (alphaCoeff γ lm)) :
    let lam : ℝ → ℝ := alphaCoeff γ lm
    let k : ℝ → ℝ := kappa2 lp lm
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • lm t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ lp t + k t ^ 2 • lm t + (2 * k t) • nVec lp lm t
    AreMates I γ lp lm γBar lm lmBar lm lm ∧
      IsBertrandCurve I γ lp lm lm (fun lpBar _ ↦ lpBar) := by
  intro lam k γBar lmBar
  have hm0 := areMates_lp_lp_of_rel hI h.reflection (contDiffOn_alphaCoeff hI.isOpen h)
    (contDiffOn_kappa2 hI.isOpen h).neg hα fun t _ ↦ by
      rw [betaCoeff_reflection γ lm t, kappa3_reflection lp lm t]; ring
  have heq_lm : (fun t ↦ (-k t) ^ 2 • lm t + lp t + (2 * -k t) • nVec lm lp t) = lmBar := by
    ext t i
    rw [nVec_reflection]
    simp only [lmBar, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  obtain ⟨_, hBar, hnz, l', hl', hd', heq'⟩ := hm0
  have hm : AreMates I γ lp lm γBar lm lmBar lm lm := ⟨h, hBar, hnz, l', hl', hd', heq'⟩
  exact ⟨hm, γBar, lm, lmBar, hm⟩

/-! ### 4. Pseudo-Circular Evolutes in Remarks after `curvature-lightlike-mate-5` & `7` -/

/-- **Pseudo-circular evolute after Prop. `curvature-lightlike-mate-5` (1)**: when
`κ₁ + κ^S ≠ 0` on `I` and `DenseNonzeroOn I b`, `k = 0` and `λ = -b / (κ₁ + κ^S)` give an
`(ℓ̃^+, ℓ̄^+)`-mate with `ℓ̄^+ = ℓ̃^+` and `ℓ̄^- = ℓ̃^-`. -/
theorem evolute_tildeLp_lp_case0 {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk : ∀ t ∈ I, kappa1 lp lm t + kappaS lp lm t ≠ 0)
    (hb : DenseNonzeroOn I (bCoeff γ lp lm)) :
    let lam : ℝ → ℝ := fun t ↦ -(bCoeff γ lp lm t) / (kappa1 lp lm t + kappaS lp lm t)
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildePlus lp lm t
    AreMates I γ lp lm γBar (ellTildePlus lp lm) (ellTildeMinus lp lm)
        (ellTildePlus lp lm) (ellTildePlus lp lm) ∧
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) := by
  intro lam γBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_bCoeff hI.isOpen h).neg.div
      ((contDiffOn_kappa1 hI.isOpen h).add (contDiffOn_kappaS hI.isOpen h)) hk
  have hdnz : DenseNonzeroOn I lam :=
    denseNonzeroOn_div (denseNonzeroOn_neg.mpr hb) hk
  have hm0 := areMates_tildeLp_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (0 : ℝ))) hdnz
    fun t ht ↦ by
      dsimp only [lam]
      have hne := hk t ht
      rw [kappaS_def] at hne ⊢
      rw [← bCoeff_def]
      field_simp [hne]
      linarith
  have heq_lm : (fun t ↦ ((0 : ℝ) ^ 2 + 1) • nT lp lm t - (2 * (0 : ℝ)) • nS lp lm t +
      ((0 : ℝ) ^ 2 - 1) • nVec lp lm t) = ellTildeMinus lp lm := by
    ext t i
    simp only [ellTildeMinus_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  exact ⟨hm0, γBar, ellTildePlus lp lm, ellTildeMinus lp lm, hm0⟩

/-- **Pseudo-circular evolute after Prop. `curvature-lightlike-mate-5` (2)**: when
`κ₁ + κ^S ≠ 0` on `I` and `DenseNonzeroOn I α`, `k = 1` and `λ = -2α / (κ₁ + κ^S)` give an
`(ℓ̃^+, ℓ̄^+)`-mate with `ℓ̄^+ = ℓ̃^+` and `ℓ̄^- = 2 ℓ^-`. -/
theorem evolute_tildeLp_lp_case1 {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk : ∀ t ∈ I, kappa1 lp lm t + kappaS lp lm t ≠ 0)
    (hα : DenseNonzeroOn I (alphaCoeff γ lm)) :
    let lam : ℝ → ℝ := fun t ↦ -(2 * alphaCoeff γ lm t) / (kappa1 lp lm t + kappaS lp lm t)
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildePlus lp lm t
    AreMates I γ lp lm γBar (ellTildePlus lp lm) (fun t ↦ (2 : ℝ) • lm t)
        (ellTildePlus lp lm) (ellTildePlus lp lm) ∧
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) := by
  intro lam γBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_const.mul (contDiffOn_alphaCoeff hI.isOpen h)).neg.div
      ((contDiffOn_kappa1 hI.isOpen h).add (contDiffOn_kappaS hI.isOpen h)) hk
  have hdnz : DenseNonzeroOn I lam :=
    denseNonzeroOn_div (denseNonzeroOn_neg_two_mul hα) hk
  have hm0 := areMates_tildeLp_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (1 : ℝ))) hdnz
    fun t ht ↦ by
      have hne := hk t ht; rw [kappaS_def] at hne
      simp only [lam, kappaS_def]; field_simp [hne]; ring
  have heq_lm : (fun t ↦ ((1 : ℝ) ^ 2 + 1) • nT lp lm t - (2 * (1 : ℝ)) • nS lp lm t +
      ((1 : ℝ) ^ 2 - 1) • nVec lp lm t) = fun t ↦ (2 : ℝ) • lm t := by
    ext t i
    simp only [nT_def, nS_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  exact ⟨hm0, γBar, ellTildePlus lp lm, (fun t ↦ (2 : ℝ) • lm t), hm0⟩

/-- **Pseudo-circular evolute after Prop. `curvature-lightlike-mate-5` (3)**: when
`κ₁ + κ^S ≠ 0` on `I` and `DenseNonzeroOn I β`, `k = -1` and `λ = 2β / (κ₁ + κ^S)` give an
`(ℓ̃^+, ℓ̄^+)`-mate with `ℓ̄^+ = ℓ̃^+` and `ℓ̄^- = 2 ℓ^+`. -/
theorem evolute_tildeLp_lp_caseNeg1 {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk : ∀ t ∈ I, kappa1 lp lm t + kappaS lp lm t ≠ 0)
    (hβ : DenseNonzeroOn I (betaCoeff γ lp)) :
    let lam : ℝ → ℝ := fun t ↦ (2 * betaCoeff γ lp t) / (kappa1 lp lm t + kappaS lp lm t)
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildePlus lp lm t
    AreMates I γ lp lm γBar (ellTildePlus lp lm) (fun t ↦ (2 : ℝ) • lp t)
        (ellTildePlus lp lm) (ellTildePlus lp lm) ∧
      IsBertrandCurve I γ lp lm (ellTildePlus lp lm) (fun lpBar _ ↦ lpBar) := by
  intro lam γBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_const.mul (contDiffOn_betaCoeff hI.isOpen h)).div
      ((contDiffOn_kappa1 hI.isOpen h).add (contDiffOn_kappaS hI.isOpen h)) hk
  have hdnz : DenseNonzeroOn I lam :=
    denseNonzeroOn_div ((denseNonzeroOn_smul (show (2 : ℝ) ≠ 0 by norm_num)).mpr hβ) hk
  have hm0 := areMates_tildeLp_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (-1 : ℝ))) hdnz
    fun t ht ↦ by
      have hne := hk t ht; rw [kappaS_def] at hne
      simp only [lam, kappaS_def]; field_simp [hne]; ring
  have heq_lm : (fun t ↦ ((-1 : ℝ) ^ 2 + 1) • nT lp lm t - (2 * (-1 : ℝ)) • nS lp lm t +
      ((-1 : ℝ) ^ 2 - 1) • nVec lp lm t) = fun t ↦ (2 : ℝ) • lp t := by
    ext t i
    simp only [nT_def, nS_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  exact ⟨hm0, γBar, ellTildePlus lp lm, (fun t ↦ (2 : ℝ) • lp t), hm0⟩

private lemma areMates_tildeLm_lp_of_rel {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam k : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hk : ContDiffOn ℝ ∞ k I)
    (hdnz : DenseNonzeroOn I lam)
    (hrel : ∀ t ∈ I, k t * (alphaCoeff γ lm t + betaCoeff γ lp t) -
      (alphaCoeff γ lm t - betaCoeff γ lp t) -
      lam t * (kappa1 lp lm t - kappa2 lp lm t + kappa3 lp lm t) = 0) :
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildeMinus lp lm t
    let lpBar : ℝ → Fin 3 → ℝ := ellTildeMinus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦
      (k t ^ 2 + 1) • nT lp lm t + (2 * k t) • nS lp lm t + (-k t ^ 2 + 1) • nVec lp lm t
    AreMates I γ lp lm γBar lpBar lmBar lpBar lpBar := by
  intro γBar lpBar lmBar
  have hrel' : ∀ t ∈ I, k t * (alphaCoeff γ lp t + betaCoeff γ lm t) +
      (alphaCoeff γ lp t - betaCoeff γ lm t) +
      lam t * (kappa1 lm lp t + kappa2 lm lp t - kappa3 lm lp t) = 0 := fun t ht ↦ by
    rw [← alphaCoeff_reflection γ lm t, ← betaCoeff_reflection γ lp t,
      kappa1_reflection hI.isOpen h ht, kappa2_reflection lp lm t, kappa3_reflection lp lm t]
    linarith [hrel t ht]
  have hm0 := areMates_tildeLp_lp_of_rel hI h.reflection hlam hk hdnz hrel'
  have heq_γ : (fun t ↦ γ t + lam t • ellTildePlus lm lp t) = γBar := by
    ext t i; simp only [γBar, ellTildePlus_reflection]
  have heq_lp : ellTildePlus lm lp = lpBar := by
    ext t i; exact congr_fun (ellTildePlus_reflection lp lm t) i
  have heq_lm : (fun t ↦ (k t ^ 2 + 1) • nT lm lp t - (2 * k t) • nS lm lp t +
      (k t ^ 2 - 1) • nVec lm lp t) = lmBar := by
    ext t i
    rw [nT_reflection, nS_reflection, nVec_reflection]
    simp only [lmBar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  rw [heq_γ, heq_lp, heq_lm] at hm0
  obtain ⟨_, hBar, hnz, l', hl', hd', heq'⟩ := hm0
  exact ⟨h, hBar, hnz, l', hl', hd', heq'⟩

/-- **Repaired pseudo-circular evolute after Prop. `curvature-lightlike-mate-7` (1)**: when
`κ₁ - κ^S ≠ 0` on `I` and `DenseNonzeroOn I b`, `k = 0` and `λ = -b / (κ₁ - κ^S)` give an
`(ℓ̃^-, ℓ̄^+)`-mate with `ℓ̄^+ = ℓ̃^-` (repaired from printed `ℓ̃^+`) and `ℓ̄^- = ℓ̃^+`. -/
theorem evolute_tildeLm_lp_case0 {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk : ∀ t ∈ I, kappa1 lp lm t - kappaS lp lm t ≠ 0)
    (hb : DenseNonzeroOn I (bCoeff γ lp lm)) :
    let lam : ℝ → ℝ := fun t ↦ -(bCoeff γ lp lm t) / (kappa1 lp lm t - kappaS lp lm t)
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildeMinus lp lm t
    AreMates I γ lp lm γBar (ellTildeMinus lp lm) (ellTildePlus lp lm)
        (ellTildeMinus lp lm) (ellTildeMinus lp lm) ∧
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) := by
  intro lam γBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_bCoeff hI.isOpen h).neg.div
      ((contDiffOn_kappa1 hI.isOpen h).sub (contDiffOn_kappaS hI.isOpen h)) hk
  have hdnz : DenseNonzeroOn I lam := denseNonzeroOn_div (denseNonzeroOn_neg.mpr hb) hk
  have hm0 := areMates_tildeLm_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (0 : ℝ))) hdnz
    fun t ht ↦ by
      dsimp only [lam]
      have hne := hk t ht
      rw [kappaS_def] at hne ⊢
      rw [← bCoeff_def]
      field_simp [hne]
      linarith
  have heq_lm : (fun t ↦ ((0 : ℝ) ^ 2 + 1) • nT lp lm t + (2 * (0 : ℝ)) • nS lp lm t +
      (-(0 : ℝ) ^ 2 + 1) • nVec lp lm t) = ellTildePlus lp lm := by
    ext t i
    simp only [ellTildePlus_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  exact ⟨hm0, γBar, ellTildeMinus lp lm, ellTildePlus lp lm, hm0⟩

/-- **Pseudo-circular evolute after Prop. `curvature-lightlike-mate-7` (2)**: when
`κ₁ - κ^S ≠ 0` on `I` and `DenseNonzeroOn I β`, `k = 1` and `λ = 2β / (κ₁ - κ^S)` give an
`(ℓ̃^-, ℓ̄^+)`-mate with `ℓ̄^+ = ℓ̃^-` and `ℓ̄^- = 2 ℓ^+`. -/
theorem evolute_tildeLm_lp_case1 {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk : ∀ t ∈ I, kappa1 lp lm t - kappaS lp lm t ≠ 0)
    (hβ : DenseNonzeroOn I (betaCoeff γ lp)) :
    let lam : ℝ → ℝ := fun t ↦ (2 * betaCoeff γ lp t) / (kappa1 lp lm t - kappaS lp lm t)
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildeMinus lp lm t
    AreMates I γ lp lm γBar (ellTildeMinus lp lm) (fun t ↦ (2 : ℝ) • lp t)
        (ellTildeMinus lp lm) (ellTildeMinus lp lm) ∧
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) := by
  intro lam γBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_const.mul (contDiffOn_betaCoeff hI.isOpen h)).div
      ((contDiffOn_kappa1 hI.isOpen h).sub (contDiffOn_kappaS hI.isOpen h)) hk
  have hdnz : DenseNonzeroOn I lam :=
    denseNonzeroOn_div ((denseNonzeroOn_smul (show (2 : ℝ) ≠ 0 by norm_num)).mpr hβ) hk
  have hm0 := areMates_tildeLm_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (1 : ℝ))) hdnz
    fun t ht ↦ by
      have hne := hk t ht; rw [kappaS_def] at hne
      simp only [lam, kappaS_def]; field_simp [hne]; ring
  have heq_lm : (fun t ↦ ((1 : ℝ) ^ 2 + 1) • nT lp lm t + (2 * (1 : ℝ)) • nS lp lm t +
      (-(1 : ℝ) ^ 2 + 1) • nVec lp lm t) = fun t ↦ (2 : ℝ) • lp t := by
    ext t i
    simp only [nT_def, nS_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  exact ⟨hm0, γBar, ellTildeMinus lp lm, (fun t ↦ (2 : ℝ) • lp t), hm0⟩

/-- **Pseudo-circular evolute after Prop. `curvature-lightlike-mate-7` (3)**: when
`κ₁ - κ^S ≠ 0` on `I` and `DenseNonzeroOn I α`, `k = -1` and `λ = -2α / (κ₁ - κ^S)` give an
`(ℓ̃^-, ℓ̄^+)`-mate with `ℓ̄^+ = ℓ̃^-` and `ℓ̄^- = 2 ℓ^-`. -/
theorem evolute_tildeLm_lp_caseNeg1 {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk : ∀ t ∈ I, kappa1 lp lm t - kappaS lp lm t ≠ 0)
    (hα : DenseNonzeroOn I (alphaCoeff γ lm)) :
    let lam : ℝ → ℝ := fun t ↦ -(2 * alphaCoeff γ lm t) / (kappa1 lp lm t - kappaS lp lm t)
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • ellTildeMinus lp lm t
    AreMates I γ lp lm γBar (ellTildeMinus lp lm) (fun t ↦ (2 : ℝ) • lm t)
        (ellTildeMinus lp lm) (ellTildeMinus lp lm) ∧
      IsBertrandCurve I γ lp lm (ellTildeMinus lp lm) (fun lpBar _ ↦ lpBar) := by
  intro lam γBar
  have hlam_cd : ContDiffOn ℝ ∞ lam I :=
    (contDiffOn_const.mul (contDiffOn_alphaCoeff hI.isOpen h)).neg.div
      ((contDiffOn_kappa1 hI.isOpen h).sub (contDiffOn_kappaS hI.isOpen h)) hk
  have hdnz : DenseNonzeroOn I lam :=
    denseNonzeroOn_div (denseNonzeroOn_neg_two_mul hα) hk
  have hm0 := areMates_tildeLm_lp_of_rel hI h hlam_cd (contDiffOn_const (c := (-1 : ℝ))) hdnz
    fun t ht ↦ by
      have hne := hk t ht; rw [kappaS_def] at hne
      simp only [lam, kappaS_def]; field_simp [hne]; ring
  have heq_lm : (fun t ↦ ((-1 : ℝ) ^ 2 + 1) • nT lp lm t + (2 * (-1 : ℝ)) • nS lp lm t +
      (-(-1 : ℝ) ^ 2 + 1) • nVec lp lm t) = fun t ↦ (2 : ℝ) • lm t := by
    ext t i
    simp only [nT_def, nS_def, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq_lm] at hm0
  exact ⟨hm0, γBar, ellTildeMinus lp lm, (fun t ↦ (2 : ℝ) • lm t), hm0⟩

end

end Papers.arxiv_2412_10708
