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

public import Papers.arxiv_2412_10708.Examples

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Compiled-Source Discrepancy Counterexamples for `arXiv:2412.10708`

This module exhibits concrete, compiling counterexamples on smooth `IsLightconeFramedCurve`
objects satisfying every standing assumption of Nakatsuyama–Takahashi,
*Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`),
refuting the printed formulas identified in `README.md#formalization-notes`.

## Main counterexamples

- `erratum_pi41_domain`: printed domain `Δ₁` for `π₄₁, π₄₂ : Δ₁ → LC*` (`main.tex:155`).
- `erratum_rescaled_kappa1`: printed `κ̄₁ = (-c' + c κ₁) / c²` (`main.tex:325`).
- `erratum_remark_lightlike_mate_1_re_part2`: printed `k = κ₂` and `2 β n` (`main.tex:496-498`).
- `erratum_curvature_lightlike_mate_5`: negated `κ̄^T` in `curvature-lightlike-mate-5`
  (`main.tex:741`).
- `erratum_curvature_lightlike_mate_6`: printed `γ + λ ℓ̃^-`, `+2k n^S`, and negated `κ̄^T` in
  `curvature-lightlike-mate-6` (`main.tex:813, 820`).
- `erratum_remark_lightlike_mate_7_case1`: printed `ℓ̄^+ = ℓ̃^+, ℓ̄^- = ℓ̃^+` (`main.tex:933`).
- `erratum_curvature_lightlike_mate_8`: printed `-2k n^S` in `curvature-lightlike-mate-8`
  (`main.tex:966`).
- `erratum_curvature_timelike_mate`: printed `-κ^T sin θ` in `curvature-timelike-mate`
  (`main.tex:1065`).
- `erratum_curvature_spacelike_mate2`: lower-sign `-` in `κ̄^T = ±(θ' + κ^T)`
  (`main.tex:1246`).
- `erratum_curvature_spacelike_mate3`: lower-sign `+` in `κ̄^T = ∓(θ' + κ₁)`
  (`main.tex:1369`).
- `erratum_spacelike_mate4_proof`: swapped `(κ̄^T, κ̄^S)` and `ℓ̃^±` labels and missing integration
  constant in the proof of `spacelike-mate4` (`main.tex:1419-1434`).
- `erratum_example1`: sign errors in `γ₃`, `λ` for `(ℓ̃^-, ℓ̄^±)`, and `λ` for `(n, n̄^S)`
  (`main.tex:1458, 1475, 1479`).
- `erratum_example2`: sign errors in `λ = -2 cos t` (`sin` curve) and
  `λ = -tanh θ (cosh t - 1)` (`sinh` curve) (`main.tex:1512, 1522`).
-/

public section

open scoped BigOperators ContDiff Real

namespace Papers.arxiv_2412_10708

noncomputable section

/-- Counterexample to the printed domain `Δ₁` for `π₄₁, π₄₂ : Δ₁ → LC*` (`main.tex:155`): the
standard pair `(e₀, e₁) ∈ Δ₁` does not have first component in `LC*`. -/
theorem erratum_pi41_domain :
    ∃ p ∈ Delta1, p.1 ∉ LCStar := by
  refine ⟨(![1, 0, 0], ![0, 1, 0]), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [mem_H2_iff, minkowskiInner_apply]
  · simp [mem_S2_1_iff, minkowskiInner_apply]
  · simp [minkowskiInner_apply]
  · simp [mem_LCStar_iff, minkowskiInner_apply]

/-- Counterexample to the printed rescaled curvature formula `κ̄₁ = (-c' + c κ₁) / c²`
(`main.tex:325`): on the smooth lightcone framed curve `(e^t(1,1,0), e^t(1,1,0), e^{-t}(1,-1,0))`
with `c ≡ 2`, the true value `kappa1 lpBar lmBar 0 = 1` differs from `(-0 + 2 * 1) / 2² = 1/2`. -/
theorem erratum_rescaled_kappa1 :
    let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.exp t, Real.exp t, 0]
    let lp : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.exp t, Real.exp t, 0]
    let lm : ℝ → Fin 3 → ℝ := fun t ↦ ![Real.exp (-t), -Real.exp (-t), 0]
    let c : ℝ → ℝ := fun _ ↦ 2
    let lpBar : ℝ → Fin 3 → ℝ := fun t ↦ (c t)⁻¹ • lp t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ c t • lm t
    IsLightconeFramedCurve Set.univ γ lp lm ∧
      kappa1 lp lm 0 = 1 ∧
      kappa1 lpBar lmBar 0 = (-deriv c 0 + c 0 * kappa1 lp lm 0) / c 0 ∧
      kappa1 lpBar lmBar 0 ≠ (-deriv c 0 + c 0 * kappa1 lp lm 0) / c 0 ^ 2 := by
  intro γ lp lm c lpBar lmBar
  have hγ_cd : ContDiffOn ℝ ∞ γ Set.univ := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact Real.contDiff_exp.contDiffOn
    · exact Real.contDiff_exp.contDiffOn
    · exact contDiffOn_const
  have hlm_cd : ContDiffOn ℝ ∞ lm Set.univ := by
    have hneg : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (-t)) :=
      Real.contDiff_exp.comp contDiff_neg
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact hneg.contDiffOn
    · exact hneg.neg.contDiffOn
    · exact contDiffOn_const
  have h4 : ∀ t ∈ (Set.univ : Set ℝ), (lp t, lm t) ∈ Delta4 := by
    intro t _
    refine ⟨⟨fun hz ↦ (Real.exp_pos t).ne' (by simpa [lp] using congr_fun hz 0), ?_⟩,
      ⟨fun hz ↦ (Real.exp_pos (-t)).ne' (by simpa [lm] using congr_fun hz 0), ?_⟩, ?_⟩
    · simp only [lp, minkowskiInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · simp only [lm, minkowskiInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    · simp only [lp, lm, minkowskiInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -2 * hexp
  have hγ_deriv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt γ ((1 : ℝ) • lp t + (0 : ℝ) • lm t) t := by
    intro t _
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · simpa [γ, lp] using Real.hasDerivAt_exp t
    · simpa [γ, lp] using Real.hasDerivAt_exp t
    · simpa [γ, lp, lm] using hasDerivAt_const t (0 : ℝ)
  have hcurve : IsLightconeFramedCurve Set.univ γ lp lm :=
    ⟨hγ_cd, hγ_cd, hlm_cd, h4, fun _ ↦ 1, fun _ ↦ 0, contDiffOn_const, contDiffOn_const,
      hγ_deriv⟩
  have hk1 : kappa1 lp lm 0 = 1 := by
    have hdlp : HasDerivAt lp (lp 0) 0 := by
      rw [hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [lp] using Real.hasDerivAt_exp 0
      · simpa [lp] using Real.hasDerivAt_exp 0
      · simpa [lp] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    rw [kappa1_def, hdlp.deriv]
    have hinner := (h4 0 trivial).2.2
    rw [hinner]
    ring
  have hresc := kappa1_rescaled isOpen_univ hcurve (contDiffOn_const (c := (2 : ℝ)))
    (fun _ _ ↦ by norm_num) (Set.mem_univ 0)
  have hdc0 : deriv c 0 = 0 := deriv_const 0 (2 : ℝ)
  refine ⟨hcurve, hk1, hresc, ?_⟩
  rw [hresc, hk1, hdc0]
  dsimp only [c]
  norm_num

/-- Counterexample to `Remark lightlike-mate-1-re` (2) (`main.tex:496-498`): on the `sin` curve of
`Example 2` (which has `β(t) = cos t` densely nonzero), the printed parameter `k = κ₂ ≡ 0` fails
the mate equation `k β = λ κ₃` at `t = π/4`, and the printed `ℓ̄^- = k² ℓ^+ + ℓ^- + 2 β n` fails
`(ℓ^+, ℓ̄^-) ∈ Δ₄` at `t = 0`. -/
theorem erratum_remark_lightlike_mate_1_re_part2 :
    let γ := example2SinGamma
    let lp := example2SinLp
    let lm := example2SinLm
    let kPrinted := kappa2 lp lm
    let lam := betaCoeff γ lp
    let lmBarPrinted : ℝ → Fin 3 → ℝ := fun t ↦
      kPrinted t ^ 2 • lp t + lm t + (2 * lam t) • nVec lp lm t
    let lmBarHalfFixed : ℝ → Fin 3 → ℝ := fun t ↦
      kappa3 lp lm t ^ 2 • lp t + lm t + (2 * lam t) • nVec lp lm t
    IsLightconeFramedCurve Set.univ γ lp lm ∧
      kPrinted (Real.pi / 4) * lam (Real.pi / 4) ≠
        lam (Real.pi / 4) * kappa3 lp lm (Real.pi / 4) ∧
      (lp 0, lmBarPrinted 0) ∉ Delta4 ∧
      (lp 0, lmBarHalfFixed 0) ∉ Delta4 := by
  intro γ lp lm kPrinted lam lmBarPrinted lmBarHalfFixed
  have hc := example2Sin_isLightconeFramedCurve
  refine ⟨hc.1, ?_, ?_, ?_⟩
  · obtain ⟨_, hk2, hk3, _, hβ, _⟩ := hc.2 (Real.pi / 4)
    dsimp only [kPrinted, lam]
    rw [hk2, hk3, hβ, zero_mul]
    have hpos : 0 < Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by
      simp [Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact hpos.ne
  · intro hmem
    have h4 : (lp 0, lm 0) ∈ Delta4 := hc.1.2.2.2.1 0 trivial
    obtain ⟨_, hk2, _, _, hβ, _⟩ := hc.2 0
    have hk20 : kPrinted 0 = 0 := hk2
    have hβ0 : lam 0 = 1 := by
      dsimp only [lam, γ, lp]
      rw [hβ, Real.cos_zero]
    have hvec : lmBarPrinted 0 = lm 0 + (2 : ℝ) • nVec lp lm 0 := by
      dsimp only [lmBarPrinted]
      rw [hk20, hβ0]
      module
    have hself := hmem.2.1.2
    rw [hvec] at hself
    simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
      minkowskiInner_smul_right, h4.2.1.2, minkowskiInner_lm_nVec,
      minkowskiInner_comm (nVec lp lm 0) (lm 0), minkowskiInner_nVec_self h4] at hself
    norm_num at hself
  · intro hmem
    have h4 : (lp 0, lm 0) ∈ Delta4 := hc.1.2.2.2.1 0 trivial
    obtain ⟨_, _, hk3, _, hβ, _⟩ := hc.2 0
    have hk30 : kappa3 lp lm 0 = 0 := by
      dsimp only [lp, lm]
      rw [hk3, Real.sin_zero]
    have hβ0 : lam 0 = 1 := by
      dsimp only [lam, γ, lp]
      rw [hβ, Real.cos_zero]
    have hvec : lmBarHalfFixed 0 = lm 0 + (2 : ℝ) • nVec lp lm 0 := by
      dsimp only [lmBarHalfFixed]
      rw [hk30, hβ0]
      module
    have hself := hmem.2.1.2
    rw [hvec] at hself
    simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_smul_left,
      minkowskiInner_smul_right, h4.2.1.2, minkowskiInner_lm_nVec,
      minkowskiInner_comm (nVec lp lm 0) (lm 0), minkowskiInner_nVec_self h4] at hself
    norm_num at hself

/-- Counterexample to Proposition `curvature-lightlike-mate-5` (`main.tex:741`): on the `sin` curve
of `Example 2` with `k ≡ 1` and `λ(t) = 2 cos t`, the printed formula for `κ̄^T(t)` is the
negation of the true Frenet value `kappaT lpBar lmBar (π/2) = 1/2`. -/
theorem erratum_curvature_lightlike_mate_5 :
    let lp := example2SinLp
    let lm := example2SinLm
    let k : ℝ → ℝ := fun _ ↦ 1
    let lpBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s - (2 * k s) • nS lp lm s + (k s ^ 2 - 1) • nVec lp lm s
    let t := Real.pi / 2
    let kTBarPrinted := -((k t ^ 2 / 2 - 1) * kappa1 lp lm t + k t * kappaT lp lm t +
      k t ^ 2 / 2 * kappaS lp lm t + deriv k t)
    kappaT lpBar lmBar t = 1 / 2 ∧
      kTBarPrinted = -(1 / 2) ∧
      kappaT lpBar lmBar t ≠ kTBarPrinted := by
  intro lp lm k lpBar lmBar t kTBarPrinted
  have hc := example2Sin_isLightconeFramedCurve
  have hcurv := curvature_tildeLp_lp isOpenInterval_univ hc.1
    (lam := fun s ↦ 2 * Real.cos s) (k := k)
    (contDiffOn_const.mul Real.contDiff_cos.contDiffOn) contDiffOn_const
    (fun s _ ↦ by
      obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 s
      rw [hk1, hk2, hk3, hα, hβ]
      dsimp only [k]
      ring)
    (Set.mem_univ t)
  obtain ⟨hk1, _, _, _, _, hkT, hkS, _, _⟩ := hc.2 t
  have hdk : deriv k t = 0 := deriv_const t (1 : ℝ)
  have htrue : kappaT lpBar lmBar t = 1 / 2 := by
    dsimp only [lpBar, lmBar]
    rw [kappaT_def, hcurv.2.1, hcurv.2.2.1, hk1, hkT, hkS, hdk]
    dsimp only [k, t]
    rw [Real.sin_pi_div_two]
    norm_num
  have hpr : kTBarPrinted = -(1 / 2) := by
    dsimp only [kTBarPrinted]
    rw [hk1, hkT, hkS, hdk]
    dsimp only [k, t]
    rw [Real.sin_pi_div_two]
    norm_num
  exact ⟨htrue, hpr, by rw [htrue, hpr]; norm_num⟩

/-- Counterexample to Proposition `curvature-lightlike-mate-6` (`main.tex:813, 820`): on the `sin`
curve of `Example 2` with `k ≡ 1` and `λ(t) = 2 cos t`, (1) the printed mate with `γ + λ ℓ̃^-` and
`+2k n^S` fails `IsLightconeFramedCurve` because `⟨γ̄'(π/4), n̄(π/4)⟩ = 2 ≠ 0`, and (2) on the
repaired frame, the printed formula for `κ̄^T(π/2)` has the opposite sign (`+1/2` vs `-1/2`). -/
theorem erratum_curvature_lightlike_mate_6 :
    let γ := example2SinGamma
    let lp := example2SinLp
    let lm := example2SinLm
    let k : ℝ → ℝ := fun _ ↦ 1
    let lam : ℝ → ℝ := fun s ↦ 2 * Real.cos s
    let γBarPrinted : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • ellTildeMinus lp lm s
    let lpBarPrinted : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s + (2 * k s) • nS lp lm s + (k s ^ 2 - 1) • nVec lp lm s
    let lmBarPrinted : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let lpBarFixed : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s - (2 * k s) • nS lp lm s + (k s ^ 2 - 1) • nVec lp lm s
    let lmBarFixed : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let t := Real.pi / 2
    let kTBarPrinted := (k t ^ 2 / 2 - 1) * kappa1 lp lm t + k t * kappaT lp lm t +
      k t ^ 2 / 2 * kappaS lp lm t + deriv k t
    ¬ IsLightconeFramedCurve Set.univ γBarPrinted lpBarPrinted lmBarPrinted ∧
      kappaT lpBarFixed lmBarFixed t ≠ kTBarPrinted := by
  intro γ lp lm k lam γBarPrinted lpBarPrinted lmBarPrinted lpBarFixed lmBarFixed t kTBarPrinted
  have hc := example2Sin_isLightconeFramedCurve
  refine ⟨?_, ?_⟩
  · intro hBar
    have hd1 := alphaCoeff_eq_of_isLightconeFramedCurve hBar (Real.pi / 4) trivial
    have hdγ := hasDerivAt_gamma_orthonormal hc.1 (Set.mem_univ (Real.pi / 4))
    have hdlam : HasDerivAt lam (-2 * Real.sin (Real.pi / 4)) (Real.pi / 4) := by
      have hd := (Real.hasDerivAt_cos (Real.pi / 4)).const_mul 2
      refine hd.congr_deriv ?_
      ring
    have hdt := hasDerivAt_ellTildeMinus isOpen_univ hc.1 (Set.mem_univ (Real.pi / 4))
    have hd2 : HasDerivAt γBarPrinted
        ((aCoeff γ lp lm (Real.pi / 4) • nT lp lm (Real.pi / 4) +
            bCoeff γ lp lm (Real.pi / 4) • nS lp lm (Real.pi / 4)) +
          (lam (Real.pi / 4) • ((-kappaT lp lm (Real.pi / 4)) • nT lp lm (Real.pi / 4) +
              (kappa1 lp lm (Real.pi / 4) - kappaS lp lm (Real.pi / 4)) • nS lp lm (Real.pi / 4) +
              kappaT lp lm (Real.pi / 4) • nVec lp lm (Real.pi / 4)) +
            (-2 * Real.sin (Real.pi / 4)) •
              (nT lp lm (Real.pi / 4) - nVec lp lm (Real.pi / 4))))
        (Real.pi / 4) := by
      refine (hdγ.add (hdlam.smul hdt)).congr_deriv ?_
      rw [ellTildeMinus_def]
    have huniq := hd1.unique hd2
    have hinner : minkowskiInner (alphaCoeff γBarPrinted lmBarPrinted (Real.pi / 4) •
        lpBarPrinted (Real.pi / 4) +
        betaCoeff γBarPrinted lpBarPrinted (Real.pi / 4) • lmBarPrinted (Real.pi / 4))
        (nVec lpBarPrinted lmBarPrinted (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        minkowskiInner_lp_nVec, minkowskiInner_lm_nVec, mul_zero, mul_zero, add_zero]
    have h4 : (lp (Real.pi / 4), lm (Real.pi / 4)) ∈ Delta4 :=
      hc.1.2.2.2.1 (Real.pi / 4) trivial
    have hlp_eq : lpBarPrinted (Real.pi / 4) =
        (2 : ℝ) • nT lp lm (Real.pi / 4) + (2 : ℝ) • nS lp lm (Real.pi / 4) := by
      dsimp only [lpBarPrinted, k]
      module
    have hnBar : nVec lpBarPrinted lmBarPrinted (Real.pi / 4) =
        nT lp lm (Real.pi / 4) + nS lp lm (Real.pi / 4) + nVec lp lm (Real.pi / 4) := by
      rw [nVec_def, hlp_eq]
      dsimp only [lmBarPrinted]
      rw [ellTildePlus_def, minkowskiCross_add_left, minkowskiCross_smul_left,
        minkowskiCross_smul_left, minkowskiCross_add_right, minkowskiCross_add_right,
        minkowskiCross_self,
        minkowskiCross_antisymm (nS lp lm (Real.pi / 4)) (nT lp lm (Real.pi / 4)),
        minkowskiCross_nT_nS,
        minkowskiCross_antisymm (nT lp lm (Real.pi / 4)) (nVec lp lm (Real.pi / 4)),
        minkowskiCross_nVec_nT h4,
        minkowskiCross_nS_nVec h4]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
      ring
    obtain ⟨hk1, _, _, _, _, hkT, hkS, ha, hb⟩ := hc.2 (Real.pi / 4)
    have hcomb : alphaCoeff γBarPrinted lmBarPrinted (Real.pi / 4) •
        lpBarPrinted (Real.pi / 4) +
        betaCoeff γBarPrinted lpBarPrinted (Real.pi / 4) • lmBarPrinted (Real.pi / 4) =
        (Real.cos (Real.pi / 4) - Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) -
            2 * Real.sin (Real.pi / 4)) • nT lp lm (Real.pi / 4) +
          (3 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) - Real.cos (Real.pi / 4)) •
            nS lp lm (Real.pi / 4) +
          (2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) +
            2 * Real.sin (Real.pi / 4)) • nVec lp lm (Real.pi / 4) := by
      rw [huniq, hk1, hkT, hkS, ha, hb]
      dsimp only [lam]
      module
    rw [hcomb, hnBar] at hinner
    have hT := minkowskiInner_nT_self h4
    have hS := minkowskiInner_nS_self h4
    have hV := minkowskiInner_nVec_self h4
    have hTS := minkowskiInner_nT_nS h4
    have hTV := minkowskiInner_nT_nVec lp lm (Real.pi / 4)
    have hSV := minkowskiInner_nS_nVec lp lm (Real.pi / 4)
    have hST : minkowskiInner (nS lp lm (Real.pi / 4)) (nT lp lm (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_comm]; exact hTS
    have hVT : minkowskiInner (nVec lp lm (Real.pi / 4)) (nT lp lm (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_comm]; exact hTV
    have hVS : minkowskiInner (nVec lp lm (Real.pi / 4)) (nS lp lm (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_comm]; exact hSV
    simp only [minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_smul_left, hT, hS, hV, hTS, hTV, hSV, hST, hVT, hVS] at hinner
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at hinner
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · have hcurv := curvature_tildeLp_lm isOpenInterval_univ hc.1
      (lam := lam) (k := k)
      (contDiffOn_const.mul Real.contDiff_cos.contDiffOn) contDiffOn_const
      (fun s _ ↦ by
        obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 s
        rw [hk1, hk2, hk3, hα, hβ]
        dsimp only [k, lam]
        ring)
      (Set.mem_univ t)
    obtain ⟨hk1, _, _, _, _, hkT, hkS, _, _⟩ := hc.2 t
    have hdk : deriv k t = 0 := deriv_const t (1 : ℝ)
    have htrue : kappaT lpBarFixed lmBarFixed t = -(1 / 2) := by
      dsimp only [lpBarFixed, lmBarFixed]
      rw [kappaT_def, hcurv.2.1, hcurv.2.2.1, hk1, hkT, hkS, hdk]
      dsimp only [k, t]
      rw [Real.sin_pi_div_two]
      norm_num
    have hpr : kTBarPrinted = 1 / 2 := by
      dsimp only [kTBarPrinted]
      rw [hk1, hkT, hkS, hdk]
      dsimp only [k, t]
      rw [Real.sin_pi_div_two]
      norm_num
    rw [htrue, hpr]
    norm_num

/-- Counterexample to the remark (1) after Proposition `curvature-lightlike-mate-7`
(`main.tex:931-933`): on `I = (0, π/2)` for the `sin` curve of `Example 2` (where
`κ₁(s) - κ^S(s) = sin s ≠ 0` everywhere on `I` and `b` is densely nonzero on `I`), setting
`ℓ̄^+ = ℓ̃^+` and `ℓ̄^- = n^T + n = ℓ̃^+` yields a pair outside `Δ₄` at `t = π/4 ∈ I` and does not
match `ℓ̄^+ = ℓ̃^-`. -/
theorem erratum_remark_lightlike_mate_7_case1 :
    let I : Set ℝ := Set.Ioo 0 (Real.pi / 2)
    let γ := example2SinGamma
    let lp := example2SinLp
    let lm := example2SinLm
    let lpBarPrinted := ellTildePlus lp lm
    let lmBarPrinted := fun s ↦ nT lp lm s + nVec lp lm s
    let t := Real.pi / 4
    IsOpenInterval I ∧
      IsLightconeFramedCurve I γ lp lm ∧
      (∀ s ∈ I, kappa1 lp lm s - kappaS lp lm s ≠ 0) ∧
      DenseNonzeroOn I (bCoeff γ lp lm) ∧
      t ∈ I ∧
      (lpBarPrinted t, lmBarPrinted t) ∉ Delta4 ∧
      lpBarPrinted t ≠ ellTildeMinus lp lm t := by
  intro I γ lp lm lpBarPrinted lmBarPrinted t
  have hc := example2Sin_isLightconeFramedCurve
  have hI : IsOpenInterval I := isOpenInterval_Ioo (by positivity)
  have hcurve : IsLightconeFramedCurve I γ lp lm := by
    obtain ⟨h1, h2, h3, h4, α, β, hα, hβ, hd⟩ := hc.1
    exact ⟨h1.mono (Set.subset_univ _), h2.mono (Set.subset_univ _), h3.mono (Set.subset_univ _),
      fun s _ ↦ h4 s trivial, α, β, hα.mono (Set.subset_univ _), hβ.mono (Set.subset_univ _),
      fun s _ ↦ hd s trivial⟩
  have hk_ne : ∀ s ∈ I, kappa1 lp lm s - kappaS lp lm s ≠ 0 := by
    intro s hs
    obtain ⟨hk1, _, _, _, _, _, hkS, _, _⟩ := hc.2 s
    rw [hk1, hkS, zero_sub, neg_neg]
    exact (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])).ne'
  have hb_dnz : DenseNonzeroOn I (bCoeff γ lp lm) := by
    refine denseNonzeroOn_of_ne_zero fun s hs ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := hc.2 s
    rw [hb]
    have hcos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
    have hsin_lt : Real.sin s < 1 := by
      nlinarith [Real.sin_sq_add_cos_sq s, sq_pos_of_pos hcos]
    exact mul_ne_zero hcos.ne' (sub_ne_zero.mpr hsin_lt.ne)
  have ht : t ∈ I := by
    dsimp only [I, t]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h4 := hc.1.2.2.2.1 t trivial
  have hT := minkowskiInner_nT_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hVT : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTV
  refine ⟨hI, hcurve, hk_ne, hb_dnz, ht, ?_, ?_⟩
  · intro hmem
    have h12 := hmem.2.2
    dsimp only [lpBarPrinted, lmBarPrinted] at h12
    rw [ellTildePlus_def, minkowskiInner_add_left, minkowskiInner_add_right,
      minkowskiInner_add_right, hT, hTV, hVT, hV] at h12
    norm_num at h12
  · intro heq
    have h1 : minkowskiInner (lpBarPrinted t) (nVec lp lm t) =
        minkowskiInner (ellTildeMinus lp lm t) (nVec lp lm t) := by rw [heq]
    dsimp only [lpBarPrinted] at h1
    rw [ellTildePlus_def, ellTildeMinus_def, minkowskiInner_add_left, minkowskiInner_sub_left,
      hTV, hV] at h1
    norm_num at h1

/-- Counterexample to Proposition `curvature-lightlike-mate-8` (`main.tex:966`): on the `sin` curve
of `Example 2` with `k ≡ -1` and `λ(t) = -2 cos t`, the printed formula for `ℓ̄^+` using `-2k n^S`
instead of `+2k n^S` produces a curve `(γ̄, ℓ̄^+, ℓ̄^-)` that is not a lightcone framed curve
(`⟨γ̄'(π/4), n̄(π/4)⟩ ≠ 0`) and gives `κ̄₁(π/2) = 2 ≠ 0`. -/
theorem erratum_curvature_lightlike_mate_8 :
    let γ := example2SinGamma
    let lp := example2SinLp
    let lm := example2SinLm
    let k : ℝ → ℝ := fun _ ↦ -1
    let lam : ℝ → ℝ := fun s ↦ -(2 * Real.cos s)
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • ellTildeMinus lp lm s
    let lpBarPrinted : ℝ → Fin 3 → ℝ := fun s ↦
      (k s ^ 2 + 1) • nT lp lm s - (2 * k s) • nS lp lm s - (k s ^ 2 - 1) • nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := ellTildeMinus lp lm
    ¬ IsLightconeFramedCurve Set.univ γBar lpBarPrinted lmBar ∧
      kappa1 lpBarPrinted lmBar (Real.pi / 2) ≠
        k (Real.pi / 2) * kappa1 lp lm (Real.pi / 2) + kappaT lp lm (Real.pi / 2) -
          k (Real.pi / 2) * kappaS lp lm (Real.pi / 2) := by
  intro γ lp lm k lam γBar lpBarPrinted lmBar
  have hc := example2Sin_isLightconeFramedCurve
  have h4_fn : ∀ t : ℝ, (lp t, lm t) ∈ Delta4 := fun t ↦ hc.1.2.2.2.1 t trivial
  have hlp_eq : ∀ s : ℝ,
      lpBarPrinted s = (2 : ℝ) • nT lp lm s + (2 : ℝ) • nS lp lm s := fun s ↦ by
    dsimp only [lpBarPrinted, k]
    module
  have hnBar_fn : ∀ t : ℝ, nVec lpBarPrinted lmBar t =
      -nT lp lm t - nS lp lm t + nVec lp lm t := fun t ↦ by
    have h4 := h4_fn t
    rw [nVec_def, hlp_eq t]
    dsimp only [lmBar]
    rw [ellTildeMinus_def, minkowskiCross_add_left, minkowskiCross_smul_left,
      minkowskiCross_smul_left, minkowskiCross_sub_right, minkowskiCross_sub_right,
      minkowskiCross_self,
      minkowskiCross_antisymm (nS lp lm t) (nT lp lm t), minkowskiCross_nT_nS,
      minkowskiCross_antisymm (nT lp lm t) (nVec lp lm t), minkowskiCross_nVec_nT h4,
      minkowskiCross_nS_nVec h4]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · intro hBar
    have hd1 := alphaCoeff_eq_of_isLightconeFramedCurve hBar (Real.pi / 4) trivial
    have hdγ := hasDerivAt_gamma_orthonormal hc.1 (Set.mem_univ (Real.pi / 4))
    have hdlam : HasDerivAt lam (2 * Real.sin (Real.pi / 4)) (Real.pi / 4) := by
      have hd := ((Real.hasDerivAt_cos (Real.pi / 4)).const_mul 2).neg
      refine hd.congr_deriv ?_
      ring
    have hdt := hasDerivAt_ellTildeMinus isOpen_univ hc.1 (Set.mem_univ (Real.pi / 4))
    have hd2 : HasDerivAt γBar
        ((aCoeff γ lp lm (Real.pi / 4) • nT lp lm (Real.pi / 4) +
            bCoeff γ lp lm (Real.pi / 4) • nS lp lm (Real.pi / 4)) +
          (lam (Real.pi / 4) • ((-kappaT lp lm (Real.pi / 4)) • nT lp lm (Real.pi / 4) +
              (kappa1 lp lm (Real.pi / 4) - kappaS lp lm (Real.pi / 4)) • nS lp lm (Real.pi / 4) +
              kappaT lp lm (Real.pi / 4) • nVec lp lm (Real.pi / 4)) +
            (2 * Real.sin (Real.pi / 4)) •
              (nT lp lm (Real.pi / 4) - nVec lp lm (Real.pi / 4))))
        (Real.pi / 4) := by
      refine (hdγ.add (hdlam.smul hdt)).congr_deriv ?_
      rw [ellTildeMinus_def]
    have huniq := hd1.unique hd2
    have hinner : minkowskiInner (alphaCoeff γBar lmBar (Real.pi / 4) •
        lpBarPrinted (Real.pi / 4) +
        betaCoeff γBar lpBarPrinted (Real.pi / 4) • lmBar (Real.pi / 4))
        (nVec lpBarPrinted lmBar (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        minkowskiInner_lp_nVec, minkowskiInner_lm_nVec, mul_zero, mul_zero, add_zero]
    have h4 := h4_fn (Real.pi / 4)
    obtain ⟨hk1, _, _, _, _, hkT, hkS, ha, hb⟩ := hc.2 (Real.pi / 4)
    have hcomb : alphaCoeff γBar lmBar (Real.pi / 4) • lpBarPrinted (Real.pi / 4) +
        betaCoeff γBar lpBarPrinted (Real.pi / 4) • lmBar (Real.pi / 4) =
        (Real.cos (Real.pi / 4) + 3 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) +
            2 * Real.sin (Real.pi / 4)) • nT lp lm (Real.pi / 4) +
          (-(Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) - Real.cos (Real.pi / 4)) •
            nS lp lm (Real.pi / 4) +
          (-(2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4)) -
            2 * Real.sin (Real.pi / 4)) • nVec lp lm (Real.pi / 4) := by
      rw [huniq, hk1, hkT, hkS, ha, hb]
      dsimp only [lam]
      module
    rw [hcomb, hnBar_fn (Real.pi / 4)] at hinner
    have hT := minkowskiInner_nT_self h4
    have hS := minkowskiInner_nS_self h4
    have hV := minkowskiInner_nVec_self h4
    have hTS := minkowskiInner_nT_nS h4
    have hTV := minkowskiInner_nT_nVec lp lm (Real.pi / 4)
    have hSV := minkowskiInner_nS_nVec lp lm (Real.pi / 4)
    have hST : minkowskiInner (nS lp lm (Real.pi / 4)) (nT lp lm (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_comm]; exact hTS
    have hVT : minkowskiInner (nVec lp lm (Real.pi / 4)) (nT lp lm (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_comm]; exact hTV
    have hVS : minkowskiInner (nVec lp lm (Real.pi / 4)) (nS lp lm (Real.pi / 4)) = 0 := by
      rw [minkowskiInner_comm]; exact hSV
    simp only [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_sub_right,
      minkowskiInner_neg_right, minkowskiInner_smul_left, hT, hS, hV, hTS, hTV, hSV, hST, hVT,
      hVS] at hinner
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at hinner
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · let t := Real.pi / 2
    obtain ⟨hk1, _, _, _, _, hkT, hkS, _, _⟩ := hc.2 t
    have hfn : lpBarPrinted = fun s ↦ (2 : ℝ) • nT lp lm s + (2 : ℝ) • nS lp lm s :=
      funext hlp_eq
    have hdT := (hasDerivAt_nT isOpen_univ hc.1 (Set.mem_univ t)).const_smul (2 : ℝ)
    have hdS := (hasDerivAt_nS isOpen_univ hc.1 (Set.mem_univ t)).const_smul (2 : ℝ)
    have hdlpBar : HasDerivAt lpBarPrinted
        ((2 : ℝ) • (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t) +
          (2 : ℝ) • (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t)) t := by
      rw [hfn]
      exact hdT.add hdS
    have hk1Bar : kappa1 lpBarPrinted lmBar t = 2 := by
      rw [kappa1_def, hdlpBar.deriv]
      dsimp only [lmBar]
      rw [ellTildeMinus_def, hk1, hkT, hkS]
      dsimp only [t]
      rw [Real.sin_pi_div_two]
      have h4 := h4_fn (Real.pi / 2)
      have hV := minkowskiInner_nVec_self h4
      have hTV := minkowskiInner_nT_nVec lp lm (Real.pi / 2)
      have hVT : minkowskiInner (nVec lp lm (Real.pi / 2)) (nT lp lm (Real.pi / 2)) = 0 := by
        rw [minkowskiInner_comm]; exact hTV
      simp only [zero_smul, one_smul, zero_add, neg_neg, minkowskiInner_add_left,
        minkowskiInner_sub_right, minkowskiInner_smul_left, hVT, hV]
      ring
    rw [hk1Bar, hk1, hkT, hkS]
    dsimp only [k, t]
    rw [Real.sin_pi_div_two]
    norm_num

/-- Counterexample to Proposition `curvature-timelike-mate` (`main.tex:1065`): on the `sin` curve
of `Example 2` with `θ(t) = t` and `λ(t) = sin t - 1`, at `t = π/2` the true curvature
`kappa1 lpBar lmBar (π/2) = 1` disagrees with the printed formula `κ₁ cos θ - κ^T sin θ = -1`. -/
theorem erratum_curvature_timelike_mate :
    let lp := example2SinLp
    let lm := example2SinLm
    let θ : ℝ → ℝ := id
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦
      nT lp lm s + Real.sin (θ s) • nVec lp lm s + Real.cos (θ s) • nS lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      nT lp lm s - Real.sin (θ s) • nVec lp lm s - Real.cos (θ s) • nS lp lm s
    let t := Real.pi / 2
    kappa1 lpBar lmBar t = 1 ∧
      kappa1 lp lm t * Real.cos (θ t) - kappaT lp lm t * Real.sin (θ t) = -1 ∧
      kappa1 lpBar lmBar t ≠ kappa1 lp lm t * Real.cos (θ t) - kappaT lp lm t * Real.sin (θ t) := by
  intro lp lm θ lpBar lmBar t
  have hc := example2Sin_isLightconeFramedCurve
  have hcurv := curvature_nT isOpenInterval_univ hc.1
    (lam := fun s ↦ Real.sin s - 1) (θ := θ)
    (Real.contDiff_sin.contDiffOn.sub contDiffOn_const) contDiffOn_id
    (fun s _ ↦ by
      obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 s
      rw [hk1, hk2, hk3, hα, hβ]
      dsimp only [θ, id_eq]
      ring)
    (Set.mem_univ t)
  obtain ⟨hk1, _, _, _, _, hkT, _, _, _⟩ := hc.2 t
  have htrue : kappa1 lpBar lmBar t = 1 := by
    dsimp only [lpBar, lmBar]
    rw [hcurv.1, hk1, hkT]
    dsimp only [θ, id_eq, t]
    rw [Real.sin_pi_div_two]
    norm_num
  have hpr : kappa1 lp lm t * Real.cos (θ t) - kappaT lp lm t * Real.sin (θ t) = -1 := by
    rw [hk1, hkT]
    dsimp only [θ, id_eq, t]
    rw [Real.sin_pi_div_two]
    norm_num
  exact ⟨htrue, hpr, by rw [htrue, hpr]; norm_num⟩

/-- Counterexample to Proposition `curvature-spacelike-mate2` (`main.tex:1246`): for the lower sign
`σ = -1`, `κ̄^T(t) = θ'(t) + κ^T(t)` rather than `-(θ'(t) + κ^T(t))`; on the `sinh` curve of
`Example 2` with `θ ≡ 1`, `λ(t) = tanh 1 (cosh t - 1)`, and `σ = -1`, at `t = 1` the true value
is `+sinh 1 ≠ -sinh 1`. -/
theorem erratum_curvature_spacelike_mate2 :
    let lp := example2SinhLp
    let lm := example2SinhLm
    let θ : ℝ → ℝ := fun _ ↦ 1
    let nTB : ℝ → Fin 3 → ℝ := fun s ↦
      (-1 : ℝ) • (Real.sinh (θ s) • nVec lp lm s + Real.cosh (θ s) • nT lp lm s)
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s + nS lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s - nS lp lm s
    kappaT lpBar lmBar 1 = Real.sinh 1 ∧
      (-1 : ℝ) * (deriv θ 1 + kappaT lp lm 1) = -Real.sinh 1 ∧
      kappaT lpBar lmBar 1 ≠ (-1 : ℝ) * (deriv θ 1 + kappaT lp lm 1) := by
  intro lp lm θ nTB lpBar lmBar
  have hc := example2Sinh_isLightconeFramedCurve
  have hcurv := curvature_nS isOpenInterval_univ hc.1
    (lam := fun s ↦ Real.tanh 1 * (Real.cosh s - 1)) (θ := θ)
    (contDiffOn_const.mul (Real.contDiff_cosh.contDiffOn.sub contDiffOn_const))
    contDiffOn_const (-1 : ℝ) (Or.inr rfl)
    (fun s _ ↦ by
      obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 s
      rw [hk1, hk2, hk3, hα, hβ, Real.tanh_eq_sinh_div_cosh]
      dsimp only [θ]
      have hch : Real.cosh (1 : ℝ) ≠ 0 := (Real.cosh_pos 1).ne'
      field_simp [hch]
      ring)
    (Set.mem_univ (1 : ℝ))
  obtain ⟨_, _, _, _, _, hkT, _, _, _⟩ := hc.2 1
  have hdθ : deriv θ 1 = 0 := deriv_const 1 (1 : ℝ)
  have htrue : kappaT lpBar lmBar 1 = Real.sinh 1 := by
    dsimp only [lpBar, lmBar, nTB]
    rw [kappaT_def, hcurv.2.1, hcurv.2.2.1, hdθ, hkT]
    ring
  have hpr : (-1 : ℝ) * (deriv θ 1 + kappaT lp lm 1) = -Real.sinh 1 := by
    rw [hdθ, hkT]
    ring
  have hsh_ne : Real.sinh 1 ≠ 0 := by simp [Real.sinh_eq_zero]
  refine ⟨htrue, hpr, ?_⟩
  rw [htrue, hpr]
  intro heq
  exact hsh_ne (by linarith)

/-- Counterexample to Proposition `curvature-spacelike-mate3` (`main.tex:1369`): for the lower sign
`σ = -1`, `κ̄^T(t) = -(θ'(t) + κ₁(t))` rather than `+(θ'(t) + κ₁(t))`; on the `sinh` curve of
`Example 2` with `θ(t) = t`, `λ(t) = exp(-2t) cosh t + 1`, and `σ = -1`, at `t = 0` the true
value is `-1 ≠ +1`. -/
theorem erratum_curvature_spacelike_mate3 :
    let lp := example2SinhLp
    let lm := example2SinhLm
    let θ : ℝ → ℝ := id
    let nTB : ℝ → Fin 3 → ℝ := fun s ↦
      -((-1 : ℝ)) • (Real.cosh (θ s) • nT lp lm s + Real.sinh (θ s) • nS lp lm s)
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s + nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s - nVec lp lm s
    kappaT lpBar lmBar 0 = -1 ∧
      -(-1 : ℝ) * (deriv θ 0 + kappa1 lp lm 0) = 1 ∧
      kappaT lpBar lmBar 0 ≠ -(-1 : ℝ) * (deriv θ 0 + kappa1 lp lm 0) := by
  intro lp lm θ nTB lpBar lmBar
  have hc := example2Sinh_isLightconeFramedCurve
  have hcurv := curvature_nVec_nS isOpenInterval_univ hc.1
    (lam := fun s ↦ Real.exp (-2 * s) * Real.cosh s + 1) (θ := θ)
    (((Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul contDiffOn_id)).mul
      Real.contDiff_cosh.contDiffOn).add contDiffOn_const)
    contDiffOn_id (-1 : ℝ) (Or.inr rfl)
    (fun s _ ↦ by
      obtain ⟨_, hk2, hk3, hα, hβ, _⟩ := hc.2 s
      rw [hk2, hk3, hα, hβ]
      dsimp only [θ, id_eq]
      have hch := Real.cosh_add_sinh s
      have hdiff := Real.cosh_sub_sinh s
      have hexp : Real.exp (-2 * s) * Real.exp s = Real.exp (-s) := by
        rw [← Real.exp_add]; ring_nf
      linear_combination Real.sinh s * Real.cosh s * (Real.exp (-2 * s) * hch - hdiff + hexp))
    (Set.mem_univ (0 : ℝ))
  obtain ⟨hk1, _, _, _, _, _, _, _, _⟩ := hc.2 0
  have hdθ : deriv θ 0 = 1 := by simp [θ]
  have htrue : kappaT lpBar lmBar 0 = -1 := by
    dsimp only [lpBar, lmBar, nTB]
    rw [kappaT_def, hcurv.2.1, hcurv.2.2.1, hdθ, hk1]
    ring
  have hpr : -(-1 : ℝ) * (deriv θ 0 + kappa1 lp lm 0) = 1 := by
    rw [hdθ, hk1]
    ring
  exact ⟨htrue, hpr, by rw [htrue, hpr]; norm_num⟩

/-- Counterexamples to the proof of Theorem `spacelike-mate4` (`main.tex:1419-1434`):
(1) on the `sinh` curve of `Example 2` at `t = 1`, the swapped frame `(ℓ̃^-, ℓ̃^+)` satisfies
`(κ̄₁, κ̄^T, κ̄^S) = (-κ^T, κ₁, κ^S) = (-sinh 1, 0, -sinh 1)` rather than printed
`(-κ^T, κ^S, κ₁) = (-sinh 1, -sinh 1, 0)`; (2) the literal pair `(ℓ̃^+, ℓ̃^-)` reverses `n̄ = -n^S`;
(3) on `example1GammaNe 1 0 1 2` (`b ≡ 0`), any antiderivative `λ(t) = -∫_{0}^t b(s) ds` with
zero integration constant vanishes identically (`¬ DenseNonzeroOn`). -/
theorem erratum_spacelike_mate4_proof :
    let lp := example2SinhLp
    let lm := example2SinhLm
    (kappaT (ellTildeMinus lp lm) (ellTildePlus lp lm) 1 = 0 ∧
      kappaS (ellTildeMinus lp lm) (ellTildePlus lp lm) 1 = -Real.sinh 1 ∧
      kappaT (ellTildeMinus lp lm) (ellTildePlus lp lm) 1 ≠ kappaS lp lm 1 ∧
      kappaS (ellTildeMinus lp lm) (ellTildePlus lp lm) 1 ≠ kappa1 lp lm 1) ∧
    (nVec (ellTildePlus lp lm) (ellTildeMinus lp lm) 1 = -nS lp lm 1 ∧
      nVec (ellTildePlus lp lm) (ellTildeMinus lp lm) 1 ≠ nS lp lm 1) ∧
    ∀ {lam : ℝ → ℝ}, (∀ t : ℝ, HasDerivAt lam (-bCoeff (example1GammaNe 1 0 1 2)
        (example1Lp 1) (example1Lm 1) t) t) →
      lam 0 = 0 → ¬ DenseNonzeroOn Set.univ lam := by
  intro lp lm
  have hc := example2Sinh_isLightconeFramedCurve
  obtain ⟨hk1, _, _, _, _, _, hkS, _, _⟩ := hc.2 1
  have hsh_ne : Real.sinh 1 ≠ 0 := by simp [Real.sinh_eq_zero]
  have hcurv := curvature_nS_nVec isOpenInterval_univ hc.1
    (lam := fun t ↦ -(Real.cosh t ^ 2 / 2 + Real.cosh t))
    ((((Real.contDiff_cosh.contDiffOn.pow 2).div_const 2).add Real.contDiff_cosh.contDiffOn).neg)
    (fun s _ ↦ by
      have hd : HasDerivAt (fun t ↦ -(Real.cosh t ^ 2 / 2 + Real.cosh t))
          (-(Real.sinh s * Real.cosh s + Real.sinh s)) s := by
        refine ((((Real.hasDerivAt_cosh s).pow 2).div_const 2).add
          (Real.hasDerivAt_cosh s)).neg.congr_deriv ?_
        ring
      have hb := (hc.2 s).2.2.2.2.2.2.2.2
      rw [hd.deriv, hb]
      ring)
    (Set.mem_univ (1 : ℝ))
  have h4 := hc.1.2.2.2.1 1 trivial
  have hvec : nVec (ellTildePlus lp lm) (ellTildeMinus lp lm) 1 = -nS lp lm 1 := by
    rw [nVec_def, ellTildePlus_def, ellTildeMinus_def, minkowskiCross_add_left,
      minkowskiCross_sub_right, minkowskiCross_sub_right, minkowskiCross_self,
      minkowskiCross_self, minkowskiCross_antisymm (nT lp lm 1) (nVec lp lm 1),
      minkowskiCross_nVec_nT h4]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨hvec, ?_⟩, ?_⟩
  · rw [kappaT_def, hcurv.2.1, hcurv.2.2.1, hk1]; ring
  · rw [kappaS_def, hcurv.2.1, hcurv.2.2.1, hkS]; ring
  · rw [kappaT_def, hcurv.2.1, hcurv.2.2.1, hk1, hkS]
    intro heq
    exact hsh_ne (by linarith)
  · rw [kappaS_def, hcurv.2.1, hcurv.2.2.1, hk1, hkS]
    intro heq
    exact hsh_ne (by linarith)
  · intro heq
    rw [hvec] at heq
    have hin : minkowskiInner (-nS lp lm 1) (nS lp lm 1) =
        minkowskiInner (nS lp lm 1) (nS lp lm 1) := by rw [heq]
    rw [minkowskiInner_neg_left, minkowskiInner_nS_self h4] at hin
    norm_num at hin
  · intro lam hderiv hlam0 hdnz
    have hc1 := example1Ne_isLightconeFramedCurve isOpen_univ (1 : ℝ) 0 (n := 1) (m := 2)
      (by decide) (by decide)
    have hderiv0 : ∀ t : ℝ, HasDerivAt lam 0 t := fun t ↦ by
      have hb0 : bCoeff (example1GammaNe 1 0 1 2) (example1Lp 1) (example1Lm 1) t = 0 := by
        simpa using (hc1.2 t trivial).2.2.2.2.2.2.2.2
      simpa [hb0] using hderiv t
    have hzero : ∀ t : ℝ, lam t = 0 := fun t ↦
      (isOpenInterval_univ.eq_const_of_hasDerivAt_zero (fun s _ ↦ hderiv0 s)
        (Set.mem_univ t) (Set.mem_univ 0)).trans hlam0
    have h1 := hdnz.exists_ne_zero_of_isOpen_nonempty (Set.subset_univ _) isOpen_univ ⟨0, trivial⟩
    obtain ⟨t, _, ht⟩ := h1
    exact ht (hzero t)

/-- Counterexamples to `Example 1` (`main.tex:1458, 1475, 1479`): with `p = 3, q = 1, n = 1, m = 2`,
(1) the printed third coordinate `-q/2 (...)` fails the derivative identity at `t = π/4`; (2) the
printed `λ(t) = -((k p - q)/n) sin mt` with `k ≡ 1` fails Theorem `lightlike-mate-7` at
`t = π/4`; (3) the printed `λ(t) = ((p tanh θ - q)/n) sin mt` with `θ ≡ 0` fails Theorem
`spacelike-mate3` at `t = π/4`. -/
theorem erratum_example1 :
    let p : ℝ := 3
    let q : ℝ := 1
    let n : ℕ := 1
    let m : ℕ := 2
    let γPrinted : ℝ → Fin 3 → ℝ := fun t ↦
      ![-(p / m) * Real.cos (m * t),
        -(q / 2) * (Real.cos (((m : ℝ) - n) * t) / ((m : ℝ) - n) +
          Real.cos (((m : ℝ) + n) * t) / ((m : ℝ) + n)),
        -(q / 2) * (Real.sin (((m : ℝ) - n) * t) / ((m : ℝ) - n) -
          Real.sin (((m : ℝ) + n) * t) / ((m : ℝ) + n))]
    let lp := example1Lp n
    let lm := example1Lm n
    let γ := example1GammaNe p q n m
    let t := Real.pi / 4
    let lam7Printed : ℝ → ℝ := fun s ↦ -((1 * p - q) / n * Real.sin (m * s))
    let lamS3Printed : ℝ → ℝ := fun s ↦ (p * Real.tanh 0 - q) / n * Real.sin (m * s)
    ¬ HasDerivAt γPrinted
        (((p + q) / 2 * Real.sin (m * t)) • lp t + ((p - q) / 2 * Real.sin (m * t)) • lm t) t ∧
      1 * (alphaCoeff γ lm t + betaCoeff γ lp t) - (alphaCoeff γ lm t - betaCoeff γ lp t) -
        lam7Printed t * (kappa1 lp lm t - kappa2 lp lm t + kappa3 lp lm t) ≠ 0 ∧
      (alphaCoeff γ lm t + betaCoeff γ lp t + lamS3Printed t * (kappa2 lp lm t + kappa3 lp lm t)) *
          Real.sinh 0 -
        (alphaCoeff γ lm t - betaCoeff γ lp t +
          lamS3Printed t * (kappa2 lp lm t - kappa3 lp lm t)) * Real.cosh 0 ≠ 0 := by
  intro p q n m γPrinted lp lm γ t lam7Printed lamS3Printed
  have hc := example1Ne_isLightconeFramedCurve isOpen_univ p q (n := n) (m := m)
    (by decide) (by decide)
  obtain ⟨hk1, hk2, hk3, hα, hβ, _⟩ := hc.2 t trivial
  refine ⟨?_, ?_, ?_⟩
  · intro hd
    have hd2 := (hasDerivAt_pi.mp hd) 2
    have hd_calc : HasDerivAt (fun s ↦ γPrinted s 2)
        (-(q / 2) * (Real.cos (((m : ℝ) - n) * t) - Real.cos (((m : ℝ) + n) * t))) t := by
      have hmn : (m : ℝ) - n ≠ 0 := by norm_num [m, n]
      have hmpn : (m : ℝ) + n ≠ 0 := by norm_num [m, n]
      have h1 : HasDerivAt (fun s ↦ Real.sin (((m : ℝ) - n) * s) / ((m : ℝ) - n))
          (Real.cos (((m : ℝ) - n) * t)) t := by
        refine (((hasDerivAt_id t).const_mul ((m : ℝ) - n)).sin.div_const _).congr_deriv ?_
        simp only [id_eq]
        field_simp [hmn]
      have h2 : HasDerivAt (fun s ↦ Real.sin (((m : ℝ) + n) * s) / ((m : ℝ) + n))
          (Real.cos (((m : ℝ) + n) * t)) t := by
        refine (((hasDerivAt_id t).const_mul ((m : ℝ) + n)).sin.div_const _).congr_deriv ?_
        simp only [id_eq]
        field_simp [hmpn]
      exact (h1.sub h2).const_mul (-(q / 2))
    have huniq := hd2.unique hd_calc
    have htrig : Real.cos (((m : ℝ) - n) * t) - Real.cos (((m : ℝ) + n) * t) =
        2 * Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) := by
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    rw [htrig] at huniq
    dsimp only [lp, lm] at huniq
    rw [example1Lp_def, example1Lm_def] at huniq
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at huniq
    have hsin2 : Real.sin ((2 : ℝ) * (Real.pi / 4)) = 1 := by
      rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    dsimp only [p, q, n, m, t] at huniq
    norm_num [hsin2] at huniq
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    linarith [Real.sin_pi_div_four]
  · rw [hk1, hk2, hk3, hα, hβ]
    dsimp only [lam7Printed, p, q, n, m, t]
    have hsin2 : Real.sin ((2 : ℝ) * (Real.pi / 4)) = 1 := by
      rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num [hsin2]
  · rw [hk2, hk3, hα, hβ]
    dsimp only [lamS3Printed, p, q, n, m, t]
    have hsin2 : Real.sin ((2 : ℝ) * (Real.pi / 4)) = 1 := by
      rw [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num [Real.sinh_zero, Real.cosh_zero, Real.tanh_zero, hsin2]

/-- Counterexamples to `Example 2` (`main.tex:1512, 1522`): (1) on the `sin` curve with `k ≡ 1`,
the printed `λ(t) = -2 cos t` fails Theorem `lightlike-mate-5` at `t = π/4`; (2) on the `sinh`
curve with `θ ≡ 1`, the printed `λ(t) = -tanh θ(t) (cosh t - 1)` fails Theorem `spacelike-mate2`
at `t = 1`. -/
theorem erratum_example2 :
    let γ1 := example2SinGamma
    let lp1 := example2SinLp
    let lm1 := example2SinLm
    let t1 := Real.pi / 4
    let lam1Printed : ℝ → ℝ := fun s ↦ -2 * Real.cos s
    let γ2 := example2SinhGamma
    let lp2 := example2SinhLp
    let lm2 := example2SinhLm
    let lam2Printed : ℝ → ℝ := fun s ↦ -Real.tanh 1 * (Real.cosh s - 1)
    1 * (alphaCoeff γ1 lm1 t1 + betaCoeff γ1 lp1 t1) +
        (alphaCoeff γ1 lm1 t1 - betaCoeff γ1 lp1 t1) +
        lam1Printed t1 * (kappa1 lp1 lm1 t1 + kappa2 lp1 lm1 t1 - kappa3 lp1 lm1 t1) ≠ 0 ∧
      lam2Printed 1 * (kappa2 lp2 lm2 1 - kappa3 lp2 lm2 1) * Real.cosh 1 +
        (alphaCoeff γ2 lm2 1 + betaCoeff γ2 lp2 1 + lam2Printed 1 * kappa1 lp2 lm2 1) *
          Real.sinh 1 ≠ 0 := by
  intro γ1 lp1 lm1 t1 lam1Printed γ2 lp2 lm2 lam2Printed
  obtain ⟨hk1₁, hk2₁, hk3₁, hα₁, hβ₁, _⟩ := example2Sin_isLightconeFramedCurve.2 t1
  obtain ⟨hk1₂, hk2₂, hk3₂, hα₂, hβ₂, _⟩ := example2Sinh_isLightconeFramedCurve.2 1
  refine ⟨?_, ?_⟩
  · rw [hk1₁, hk2₁, hk3₁, hα₁, hβ₁]
    dsimp only [lam1Printed, t1]
    have hsq : Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) = 1 / 2 := by
      rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  · rw [hk1₂, hk2₂, hk3₂, hα₂, hβ₂]
    dsimp only [lam2Printed]
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : Real.cosh (1 : ℝ) ≠ 0 := (Real.cosh_pos 1).ne'
    have heq : -(Real.sinh 1 / Real.cosh 1) * (Real.cosh 1 - 1) * (0 - Real.sinh 1) *
          Real.cosh 1 +
        (Real.sinh 1 * Real.cosh 1 + -Real.sinh 1 +
          -(Real.sinh 1 / Real.cosh 1) * (Real.cosh 1 - 1) * 0) * Real.sinh 1 =
        2 * Real.sinh 1 ^ 2 * (Real.cosh 1 - 1) := by
      field_simp [hch]
      ring
    rw [heq]
    have hsh : Real.sinh 1 ≠ 0 := by simp [Real.sinh_eq_zero]
    have hch_gt : 1 < Real.cosh 1 := by
      have hsq := Real.cosh_sq_sub_sinh_sq (1 : ℝ)
      have hpos : 0 < Real.cosh 1 := Real.cosh_pos 1
      nlinarith [sq_pos_iff.mpr hsh]
    exact (mul_pos (mul_pos zero_lt_two (sq_pos_iff.mpr hsh)) (sub_pos.mpr hch_gt)).ne'

end

end Papers.arxiv_2412_10708
