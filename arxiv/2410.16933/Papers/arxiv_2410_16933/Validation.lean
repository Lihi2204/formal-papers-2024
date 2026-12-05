module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Fortunati, Massimiliano
   d'Aquino, Claudio Serpico, "Analytical solutions for ultra-fast precessional switching in
   inertial magnetization dynamics", arXiv:2410.16933, https://arxiv.org/abs/2410.16933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_16933.Approximation
public import Papers.arxiv_2410_16933.Switching

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2410_16933.SwitchingErrata

/-!
# Main Theorems, Appendix B Algorithms, Section 7 Validation, and Errata

This module formalizes the combined main theorem, the constructive
validation algorithms, the theoretical and experimental
validation case studies, and the remaining source
errata witnesses of Fortunati–d'Aquino–Serpico,
*Analytical solutions for ultra-fast precessional switching in inertial magnetization dynamics*
(`main.tex`, lines 786–827, 951–1099, and 1136–1180).

## Main declarations

* `thm_main_approx`, `thm_main`: short-time general-colatitude approximation theorem
  ( Part 1) and the combined main approximation-plus-switching theorem.
* `algOneAngles`, `algOneAngles_def`, `algOneAngles_spec`, `algOneApprox`, `algOneApprox_def`,
  `IsAlgOneAdmissible`, `isAlgOneAdmissible_def`, `isAlgOneAdmissible_iff`, `algOne_sound`:
  trajectory-approximation algorithm and its soundness theorem.
* `IsAlgTwoAccepted`, `isAlgTwoAccepted_def`, `isAlgTwoAccepted_iff`, `algTwoWindow`,
  `algTwoWindow_def`, `mem_algTwoWindow_iff`, `algTwo_sound`: repaired switching-existence
  algorithm and its soundness theorem.
* `erratum_alg_two_hyp_typo`: counterexample witnesses for literal `main.tex:1159`
  ("Hyp. 1 and Hyp. 1") and lines `1160–1161` ( / ).
* `caseStudyOneD`, `caseStudyOneAlphaHat`, `caseStudyOneEtaHat`, `caseStudyOneHHat`,
  `caseStudyOne_params_spec`, `caseStudyOne_case_i_joint_witness`,
  `caseStudyOne_case_ii_joint_witness`, `erratum_case_study_one_tilde_mu_zero_typo_witness`:
  theoretical case study parameters, Case (i) and Case (ii) joint
  intended-domain witnesses, and `\tilde{μ}_0` denominator typo witness.
* `caseStudyTwoHHat`, `caseStudyTwo_params_spec`, `caseStudyTwo_case_ii_joint_witness`,
  `erratum_case_study_two_n_and_tilde_mu_zero_witness`: experimental case study parameters, Case
  (ii) joint intended-domain witness, and `n = 1` /
  un-hatted `\tilde{μ}_0` errata witness.

## Source correspondence

* `main.tex`:  (`786–827`),
   (`1136–1153`),  (`1155–1180`),
  (`951–1048`), and  (`1052–1099`).

## Formalization Notes

*  (`main.tex:1159–1161`): prints "Hyp. 1 and Hyp. 1" (omitting transverse
  `hHat 0 = 0`, failing at `(100, 1, 0)`) and assumes  /  for
  every transverse field (failing at `(0, 0, 1)` and `(0, 1, 1)`):
  `erratum_alg_two_hyp_typo`.
*  (`main.tex:976`): prints linear-in-`b` denominator
  `30.8245 * b + 2.0294` instead of quadratic `4 * ωHat ^ 2 + |EHat 0 0| + |EHat 1 1|`:
  `erratum_case_study_one_tilde_mu_zero_typo_witness`.
*  (`main.tex:1063`): prints `ωHat = 5 / n` and chooses `n = 1` claiming
  `ωHat = 1` (whereas `n = 1` gives `ωHat = 5`, and `ωHat = 1` requires `n = 5`), and prints
  `\tilde{μ}_0 = 1.2299` computed from un-hatted `E` instead of `EHat` (actual `\tilde{μ}_0 <
  1.02`): `erratum_case_study_two_n_and_tilde_mu_zero_witness`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace Dynamics.InertialLLG

/-! ### 1. Main Approximation and Combined Theorem -/

section MainTheorem

/-- Pulling back a unit sphere vector `m₀` by `(rotC hHat)ᵀ` preserves unit norm when
`rotSigma hHat ≠ 0`. -/
theorem norm_rotC_transpose_mulVec_eq_one {hHat m₀ : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) (hm₀ : m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀)‖ = 1 := by
  have hC_orth : (rotC hHat)ᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact rotC_transpose_mul_self hσ
  have hnorm : ‖WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀)‖ = ‖m₀‖ := by
    simpa only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using
      (Matrix.UnitaryGroup.toLinearIsometryEquiv
        (⟨(rotC hHat)ᵀ, hC_orth⟩ : Matrix.unitaryGroup (Fin 3) ℝ)).norm_map m₀
  exact hnorm.trans (mem_sphere_zero_iff_norm.mp hm₀)

private lemma rotC_mulVec_toLp_of_transpose_eq {hHat m₀ x : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) (hx : x = WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀)) :
    m₀ = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp x) := by
  rw [hx]; symm
  calc WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀)))
      = WithLp.toLp 2 ((rotC hHat * (rotC hHat)ᵀ) *ᵥ WithLp.ofLp m₀) := by
          simp only [Matrix.mulVec_mulVec]
    _ = m₀ := by rw [rotC_mul_transpose_self hσ, Matrix.one_mulVec, WithLp.toLp_ofLp]

private lemma thm_main_approx_of_angles
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    (D : Fin 3 → ℝ) {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    {m₀ : EuclideanSpace ℝ (Fin 3)} (hm₀ : m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {θBase φBase : ℝ} (hθBase : θBase ∈ Ioo 0 Real.pi)
    (hm₀_eq : m₀ = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θBase φBase))) :
    ∃ μStar ∈ Ioc 0 (generalMuZero θBase (omegaHat αHat ηHat hHat)
        (eHatMatrix αHat ηHat hHat D) T),
      ∃ C ≥ 0,
        ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
          IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
          ∀ z, IsILLGSixDSol (fun _ ↦ ha) D α η z → z 0 = (m₀, 0) →
            (IsILLGSol (fun _ ↦ ha) D α η (fun t ↦ (z t).1) (fun t ↦ (z t).2)
                (fun t ↦ (illgSixDRHS ha D α η (z t)).2) ∧
              ∀ t ∈ Icc 0 ((ηHat * ε ^ 2) * T),
                let z_ap := generalSixDApprox hHat D αHat ηHat ε θBase φBase t
                let μ := muParam αHat ε
                ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 2 ∧
                ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧
                ‖(z t).2 - z_ap.2‖ ≤ C * μ) := by
  obtain ⟨μStar, hμStar, C, hC, happrox⟩ :=
    approximation_general_illgSixD_short hh (D := D) hαHat hηHat hT hθBase φBase
  refine ⟨μStar, hμStar, C, hC, fun ha α η ε h1 h2 hμ z hz hz0 ↦ ?_⟩
  have hε_pos : 0 < ε := (isHypOne_iff ha hHat ε).mp h1 |>.1
  have hη_eq : η = ε ^ 2 * ηHat := (isHypTwo_iff α η αHat ηHat ε).mp h2 |>.2
  have hη_ne : η ≠ 0 := by rw [hη_eq]; positivity
  have hz0_ts : z 0 ∈ tangentSphere := by
    rw [hz0, mem_tangentSphere_iff, mem_sphere_zero_iff_norm.mp hm₀, inner_zero_right]
    exact ⟨rfl, rfl⟩
  have hz0_sph :
      z 0 = (WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θBase φBase)), 0) :=
    hz0.trans (Prod.ext hm₀_eq rfl)
  have hμ_le_one : muParam αHat ε ≤ 1 := by
    have h1' : muParam αHat ε ≤
        generalMuZero θBase (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) T :=
      hμ.2.trans hμStar.2
    rw [generalMuZero_def] at h1'
    exact h1'.trans (min_le_left _ _)
  have hμ3_le_μ2 : muParam αHat ε ^ 3 ≤ muParam αHat ε ^ 2 := by
    have hμ_pos : 0 < muParam αHat ε := hμ.1
    rw [show muParam αHat ε ^ 3 = muParam αHat ε ^ 2 * muParam αHat ε by ring]
    exact mul_le_of_le_one_right (sq_nonneg _) hμ_le_one
  refine ⟨isILLGSol_of_isILLGSixDSol hη_ne hz0_ts hz, fun t ht ↦ ?_⟩
  obtain ⟨hm_err, hv_err⟩ := happrox ha α η ε h1 h2 hμ z hz hz0_sph t ht
  exact ⟨hm_err.trans (mul_le_mul_of_nonneg_left hμ3_le_μ2 hC), hm_err, hv_err⟩

/-- **Main Approximation Theorem (, Part 1)**: for every initial unit
magnetization `m₀` away from the `rotC`-aligned poles (`|((rotC hHat)ᵀ *ᵥ m₀) 2| < 1`) with zero
initial velocity, there exist spherical angles `(θBase, φBase)` and thresholds `μStar > 0, C ≥ 0`
such that for all `μ ∈ (0, μStar]`, any 6D iLLG solution satisfies the physical iLLG equation and
is approximated on `[0, ηHat * ε² * T]` by `generalSixDApprox` to `O(μ³)`/`O(μ²)` in `m` and
`O(μ)` in `v`. -/
theorem thm_main_approx
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    (D : Fin 3 → ℝ) {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    {m₀ : EuclideanSpace ℝ (Fin 3)} (hm₀ : m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpole : |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1) :
    ∃ θBase ∈ Ioo 0 Real.pi, ∃ φBase ∈ Ico 0 (2 * Real.pi),
      m₀ = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θBase φBase)) ∧
      ∃ μStar ∈ Ioc 0 (generalMuZero θBase (omegaHat αHat ηHat hHat)
          (eHatMatrix αHat ηHat hHat D) T),
        ∃ C ≥ 0,
          ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
            IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
            ∀ z, IsILLGSixDSol (fun _ ↦ ha) D α η z → z 0 = (m₀, 0) →
              (IsILLGSol (fun _ ↦ ha) D α η (fun t ↦ (z t).1) (fun t ↦ (z t).2)
                  (fun t ↦ (illgSixDRHS ha D α η (z t)).2) ∧
                ∀ t ∈ Icc 0 ((ηHat * ε ^ 2) * T),
                  let z_ap := generalSixDApprox hHat D αHat ηHat ε θBase φBase t
                  let μ := muParam αHat ε
                  ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 2 ∧
                  ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧
                  ‖(z t).2 - z_ap.2‖ ≤ C * μ) := by
  have hσ : rotSigma hHat ≠ 0 := rotSigma_ne_zero hh
  obtain ⟨φBase, hφBase, θBase, hθBase, hsph⟩ :=
    exists_sphericalMap_eq_of_abs_lt_one (norm_rotC_transpose_mulVec_eq_one hσ hm₀) hpole
  have hm₀_eq := rotC_mulVec_toLp_of_transpose_eq hσ hsph
  exact ⟨θBase, hθBase, φBase, hφBase, hm₀_eq,
    thm_main_approx_of_angles hh D hαHat hηHat hT hm₀ hθBase hm₀_eq⟩

/-- **Combined Main Theorem**: unites the short-time general-colatitude
approximation (`thm_main_approx`) with the transverse precessional switching theorem
(`thm_main_switching`) in both Case (i) (`1 ≤ Ξ`) and Case (ii) (`Ξ < 1`). -/
theorem thm_main
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    (D : Fin 3 → ℝ) {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T) :
    (∀ m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1 →
      ∃ θBase ∈ Ioo 0 Real.pi, ∃ φBase ∈ Ico 0 (2 * Real.pi),
        m₀ = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θBase φBase)) ∧
        ∃ μStar ∈ Ioc 0 (generalMuZero θBase (omegaHat αHat ηHat hHat)
            (eHatMatrix αHat ηHat hHat D) T),
          ∃ C ≥ 0,
            ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
              IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
              ∀ z, IsILLGSixDSol (fun _ ↦ ha) D α η z → z 0 = (m₀, 0) →
                (IsILLGSol (fun _ ↦ ha) D α η (fun t ↦ (z t).1) (fun t ↦ (z t).2)
                    (fun t ↦ (illgSixDRHS ha D α η (z t)).2) ∧
                  ∀ t ∈ Icc 0 ((ηHat * ε ^ 2) * T),
                    let z_ap := generalSixDApprox hHat D αHat ηHat ε θBase φBase t
                    let μ := muParam αHat ε
                    ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 2 ∧
                    ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧
                    ‖(z t).2 - z_ap.2‖ ≤ C * μ)) ∧
    (IsEasyAxis D → IsHypTransverse hHat →
      let ωHat := omegaHat αHat ηHat hHat
      let EHat := eHatMatrix αHat ηHat hHat D
      let Ξ := xiParam D αHat ηHat ωHat
      ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
        (1 ≤ Ξ → ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
          IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
          let μ := muParam αHat ε
          ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitching D μ αHat ηHat ωHat)
              (tSwitching μ αHat ηHat ωHat + deltaSwitching D μ αHat ηHat ωHat),
            ∃ z, IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
              ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                EqOn δ z (Ici 0)) ∧
        (Ξ < 1 → ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
          IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ∈ Ioc 0 μStar →
          let μ := muParam αHat ε
          ∀ n : ℕ, 0 < n → ωHat = 1 / (2 * μ * n) →
            ∀ tStar ∈ Icc (tSwitching μ αHat ηHat ωHat - deltaSwitchingStar D μ αHat ηHat ωHat)
                (tSwitching μ αHat ηHat ωHat + deltaSwitchingStar D μ αHat ηHat ωHat),
              ∃ z, z tStar ∈ attractivityMinus D η ∧
                IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
                ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                  EqOn δ z (Ici 0))) :=
  ⟨fun m₀ hm₀ hpole ↦ thm_main_approx hh D hαHat hηHat hT (m₀ := m₀) hm₀ hpole,
   fun hD htrans ↦ thm_main_switching hD htrans hαHat hηHat⟩

end MainTheorem

/-! ### 2. Appendix B Algorithms and Erratum Witness -/

section AppendixBAlgorithms

/-- Spherical angles `(φ₀, θ₀)` extracted from `m₀` via `(rotC hHat)ᵀ`,
returning `(0, π / 2)` outside the pole-free unit-sphere transverse domain. -/
noncomputable def algOneAngles (hHat m₀ : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀)
  @dite (ℝ × ℝ)
    (rotSigma hHat ≠ 0 ∧ m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ |x₀ 2| < 1)
    (Classical.propDecidable _)
    (fun h ↦
      let hex := exists_sphericalMap_eq_of_abs_lt_one
        (norm_rotC_transpose_mulVec_eq_one h.1 h.2.1) h.2.2
      (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2))
    (fun _ ↦ (0, Real.pi / 2))

/-- Definitional unfolding of `Dynamics.InertialLLG.algOneAngles`. -/
lemma algOneAngles_def (hHat m₀ : EuclideanSpace ℝ (Fin 3)) :
    algOneAngles hHat m₀ =
      let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀)
      @dite (ℝ × ℝ)
        (rotSigma hHat ≠ 0 ∧ m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ |x₀ 2| < 1)
        (Classical.propDecidable _)
        (fun h ↦
          let hex := exists_sphericalMap_eq_of_abs_lt_one
            (norm_rotC_transpose_mulVec_eq_one h.1 h.2.1) h.2.2
          (Classical.choose hex, Classical.choose (Classical.choose_spec hex).2))
        (fun _ ↦ (0, Real.pi / 2)) := rfl

/-- Specification of `algOneAngles` on the pole-free unit sphere when `rotSigma hHat ≠ 0`. -/
theorem algOneAngles_spec {hHat m₀ : EuclideanSpace ℝ (Fin 3)}
    (hσ : rotSigma hHat ≠ 0) (hm₀ : m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpole : |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1) :
    let (φ₀, θ₀) := algOneAngles hHat m₀
    φ₀ ∈ Ico 0 (2 * Real.pi) ∧ θ₀ ∈ Ioo 0 Real.pi ∧
      m₀ = WithLp.toLp 2 (rotC hHat *ᵥ WithLp.ofLp (sphericalMap 1 θ₀ φ₀)) := by
  have hcond : rotSigma hHat ≠ 0 ∧ m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      |((WithLp.toLp 2 ((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) :
        EuclideanSpace ℝ (Fin 3)) 2)| < 1 :=
    ⟨hσ, hm₀, hpole⟩
  rw [algOneAngles_def]
  dsimp only
  split_ifs with h
  · set hex := exists_sphericalMap_eq_of_abs_lt_one
      (norm_rotC_transpose_mulVec_eq_one h.1 h.2.1) h.2.2
    have hφ_spec := Classical.choose_spec hex
    have hθ_spec := Classical.choose_spec hφ_spec.2
    exact ⟨hφ_spec.1, hθ_spec.1, rotC_mulVec_toLp_of_transpose_eq hσ hθ_spec.2⟩
  · exact absurd hcond h

/-- Closed-form trajectory approximation output by . -/
noncomputable def algOneApprox (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let (φ₀, θ₀) := algOneAngles hHat m₀
  generalSixDApprox hHat D αHat ηHat ε θ₀ φ₀ t

/-- Definitional unfolding of `Dynamics.InertialLLG.algOneApprox`. -/
lemma algOneApprox_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    algOneApprox hHat D αHat ηHat ε m₀ t =
      let (φ₀, θ₀) := algOneAngles hHat m₀
      generalSixDApprox hHat D αHat ηHat ε θ₀ φ₀ t := rfl

/-- Admissibility predicate for  (`main.tex:1136–1153`). -/
def IsAlgOneAdmissible (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε T : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3)) : Prop :=
  0 < αHat ∧ 0 < ηHat ∧ 0 ≤ T ∧ IsHypOneNonDegenerate hHat ∧
    m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
    |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1 ∧ 0 < ε ∧
    muParam αHat ε ≤ generalMuZero (algOneAngles hHat m₀).2
      (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) T

/-- Definitional unfolding of `Dynamics.InertialLLG.IsAlgOneAdmissible`. -/
lemma isAlgOneAdmissible_def (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε T : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3)) :
    IsAlgOneAdmissible hHat D αHat ηHat ε T m₀ =
      (0 < αHat ∧ 0 < ηHat ∧ 0 ≤ T ∧ IsHypOneNonDegenerate hHat ∧
        m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1 ∧ 0 < ε ∧
        muParam αHat ε ≤ generalMuZero (algOneAngles hHat m₀).2
          (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) T) := rfl

/-- Equivalence characterization for `Dynamics.InertialLLG.IsAlgOneAdmissible`. -/
@[simp, grind =]
theorem isAlgOneAdmissible_iff (hHat : EuclideanSpace ℝ (Fin 3)) (D : Fin 3 → ℝ)
    (αHat ηHat ε T : ℝ) (m₀ : EuclideanSpace ℝ (Fin 3)) :
    IsAlgOneAdmissible hHat D αHat ηHat ε T m₀ ↔
      0 < αHat ∧ 0 < ηHat ∧ 0 ≤ T ∧ IsHypOneNonDegenerate hHat ∧
        m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
        |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1 ∧ 0 < ε ∧
        muParam αHat ε ≤ generalMuZero (algOneAngles hHat m₀).2
          (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) T := Iff.rfl

/-- **Soundness of **: for every pole-free initial magnetization `m₀` and
sufficiently small `μ ∈ (0, μStar]`, the  admissibility check `IsAlgOneAdmissible`
holds, there exists a unique global forward 6D/iLLG solution `z` starting at `(m₀, 0)`, and
`algOneApprox` approximates `z` on `[0, ηHat * ε² * T]` to `O(μ³)`/`O(μ²)` in `m` and `O(μ)` in
`v`. -/
theorem algOne_sound
    {hHat : EuclideanSpace ℝ (Fin 3)} (hh : IsHypOneNonDegenerate hHat)
    (D : Fin 3 → ℝ) {αHat ηHat T : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) (hT : 0 ≤ T)
    {m₀ : EuclideanSpace ℝ (Fin 3)} (hm₀ : m₀ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hpole : |((rotC hHat)ᵀ *ᵥ WithLp.ofLp m₀) 2| < 1) :
    let θ₀ := (algOneAngles hHat m₀).2
    ∃ μStar ∈ Ioc 0 (generalMuZero θ₀ (omegaHat αHat ηHat hHat)
        (eHatMatrix αHat ηHat hHat D) T),
      ∃ C ≥ 0,
        ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
          IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε → muParam αHat ε ≤ μStar →
          IsAlgOneAdmissible hHat D αHat ηHat ε T m₀ ∧
          ∃ z, IsILLGSixDSol (fun _ ↦ ha) D α η z ∧ z 0 = (m₀, 0) ∧
            IsILLGSol (fun _ ↦ ha) D α η (fun t ↦ (z t).1) (fun t ↦ (z t).2)
              (fun t ↦ (illgSixDRHS ha D α η (z t)).2) ∧
            (∀ δ, IsILLGSixDSol (fun _ ↦ ha) D α η δ → δ 0 = (m₀, 0) → EqOn δ z (Ici 0)) ∧
            (∀ m v a, IsILLGSol (fun _ ↦ ha) D α η m v a → m 0 = m₀ → v 0 = 0 →
              EqOn m (fun t ↦ (z t).1) (Ici 0) ∧
              EqOn v (fun t ↦ (z t).2) (Ici 0) ∧
              ∀ t ∈ Ici (0 : ℝ), a t = (illgSixDRHS ha D α η (z t)).2) ∧
            ∀ t ∈ Icc 0 ((ηHat * ε ^ 2) * T),
              let z_ap := algOneApprox hHat D αHat ηHat ε m₀ t
              let μ := muParam αHat ε
              ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 2 ∧
              ‖(z t).1 - z_ap.1‖ ≤ C * μ ^ 3 ∧
              ‖(z t).2 - z_ap.2‖ ≤ C * μ := by
  intro θ₀
  have hspec := algOneAngles_spec (rotSigma_ne_zero hh) hm₀ hpole
  dsimp only at hspec
  obtain ⟨_, hθ₀, hm₀_eq⟩ := hspec
  obtain ⟨μStar, hμStar, C, hC, happrox⟩ :=
    thm_main_approx_of_angles hh D hαHat hηHat hT hm₀ hθ₀ hm₀_eq
  refine ⟨μStar, hμStar, C, hC, fun ha α η ε h1 h2 hμ_le ↦ ?_⟩
  have hε_pos : 0 < ε := (isHypOne_iff ha hHat ε).mp h1 |>.1
  have hadm : IsAlgOneAdmissible hHat D αHat ηHat ε T m₀ :=
    (isAlgOneAdmissible_iff hHat D αHat ηHat ε T m₀).mpr
      ⟨hαHat, hηHat, hT, hh, hm₀, hpole, hε_pos, hμ_le.trans hμStar.2⟩
  have hα_eq : α = ε ^ 2 * αHat := (isHypTwo_iff α η αHat ηHat ε).mp h2 |>.1
  have hη_eq : η = ε ^ 2 * ηHat := (isHypTwo_iff α η αHat ηHat ε).mp h2 |>.2
  have hα_pos : 0 < α := by rw [hα_eq]; positivity
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hm₀_norm : ‖m₀‖ = 1 := mem_sphere_zero_iff_norm.mp hm₀
  have hz₀_ts : (m₀, (0 : EuclideanSpace ℝ (Fin 3))) ∈ tangentSphere := by
    rw [mem_tangentSphere_iff, hm₀_norm, inner_zero_right]; exact ⟨rfl, rfl⟩
  obtain ⟨z, hz0, hz_prop, hz_uniq⟩ :=
    existsUnique_globalForward_illgSixD ha D hα_pos.le hη_pos hz₀_ts
  have hz_sol : IsILLGSixDSol (fun _ ↦ ha) D α η z :=
    ⟨fun r hr ↦ (hz_prop r hr).2.2.continuousAt.continuousWithinAt,
     fun r hr ↦ (hz_prop r hr).2.2.hasDerivWithinAt⟩
  have hμ_mem : muParam αHat ε ∈ Ioc 0 μStar :=
    ⟨muParam_pos hαHat hε_pos, hμ_le⟩
  obtain ⟨hz_illg, hbounds⟩ := happrox ha α η ε h1 h2 hμ_mem z hz_sol hz0
  refine ⟨hadm, z, hz_sol, hz0, hz_illg, hz_uniq, ?_, ?_⟩
  · intro m v a hsol hm0 hv0
    obtain ⟨hmv_sol, -, ha_eq⟩ :=
      isILLGSixDSol_of_isILLGSol hη_pos.ne' (hm0 ▸ hm₀_norm) hsol
    have heq := hz_uniq (fun t ↦ (m t, v t)) hmv_sol (Prod.ext hm0 hv0)
    refine ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht),
      fun t ht ↦ ?_⟩
    have hzv : (m t, v t) = z t := heq ht
    rw [ha_eq t ht, hzv]
  · intro t ht
    have hzap : algOneApprox hHat D αHat ηHat ε m₀ t =
        generalSixDApprox hHat D αHat ηHat ε θ₀ (algOneAngles hHat m₀).1 t := by
      rw [algOneApprox_def]
    rw [hzap]
    exact hbounds t ht

/-- Acceptance predicate for repaired  (`main.tex:1155–1180`), repairing line
1159 ("Hyp. 1 and Hyp. 1") to `IsHypTransverse hHat`. -/
def IsAlgTwoAccepted (D : Fin 3 → ℝ) (hHat : EuclideanSpace ℝ (Fin 3))
    (αHat ηHat ε : ℝ) : Prop :=
  IsEasyAxis D ∧ IsHypTransverse hHat ∧ 0 < αHat ∧ 0 < ηHat ∧ 0 < ε ∧
    muParam αHat ε ≤ tildeMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) ∧
    (1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) ∨
      (xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1 ∧
        ∃ n : ℕ, 0 < n ∧ omegaHat αHat ηHat hHat = 1 / (2 * muParam αHat ε * n)))

/-- Definitional unfolding of `Dynamics.InertialLLG.IsAlgTwoAccepted`. -/
lemma isAlgTwoAccepted_def (D : Fin 3 → ℝ) (hHat : EuclideanSpace ℝ (Fin 3))
    (αHat ηHat ε : ℝ) :
    IsAlgTwoAccepted D hHat αHat ηHat ε =
      (IsEasyAxis D ∧ IsHypTransverse hHat ∧ 0 < αHat ∧ 0 < ηHat ∧ 0 < ε ∧
        muParam αHat ε ≤ tildeMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) ∧
        (1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) ∨
          (xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1 ∧
            ∃ n : ℕ, 0 < n ∧
              omegaHat αHat ηHat hHat = 1 / (2 * muParam αHat ε * n)))) := rfl

/-- Equivalence characterization for `Dynamics.InertialLLG.IsAlgTwoAccepted`. -/
@[simp, grind =]
theorem isAlgTwoAccepted_iff (D : Fin 3 → ℝ) (hHat : EuclideanSpace ℝ (Fin 3))
    (αHat ηHat ε : ℝ) :
    IsAlgTwoAccepted D hHat αHat ηHat ε ↔
      IsEasyAxis D ∧ IsHypTransverse hHat ∧ 0 < αHat ∧ 0 < ηHat ∧ 0 < ε ∧
        muParam αHat ε ≤ tildeMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D) ∧
        (1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) ∨
          (xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1 ∧
            ∃ n : ℕ, 0 < n ∧
              omegaHat αHat ηHat hHat = 1 / (2 * muParam αHat ε * n))) := Iff.rfl

/-- Safe switching window output by : `[T_sw - δ_sw, T_sw + δ_sw]` when `1 ≤ Ξ`
and `[T_sw - δ_sw^*, T_sw + δ_sw^*]` when `Ξ < 1`. -/
noncomputable def algTwoWindow (D : Fin 3 → ℝ) (hHat : EuclideanSpace ℝ (Fin 3))
    (αHat ηHat ε : ℝ) : Set ℝ :=
  let ωHat := omegaHat αHat ηHat hHat
  let μ := muParam αHat ε
  let tSw := tSwitching μ αHat ηHat ωHat
  let δ := @ite ℝ (1 ≤ xiParam D αHat ηHat ωHat) (Classical.propDecidable _)
    (deltaSwitching D μ αHat ηHat ωHat) (deltaSwitchingStar D μ αHat ηHat ωHat)
  Icc (tSw - δ) (tSw + δ)

/-- Definitional unfolding of `Dynamics.InertialLLG.algTwoWindow`. -/
lemma algTwoWindow_def (D : Fin 3 → ℝ) (hHat : EuclideanSpace ℝ (Fin 3))
    (αHat ηHat ε : ℝ) :
    algTwoWindow D hHat αHat ηHat ε =
      (let ωHat := omegaHat αHat ηHat hHat
       let μ := muParam αHat ε
       let tSw := tSwitching μ αHat ηHat ωHat
       let δ := @ite ℝ (1 ≤ xiParam D αHat ηHat ωHat) (Classical.propDecidable _)
         (deltaSwitching D μ αHat ηHat ωHat) (deltaSwitchingStar D μ αHat ηHat ωHat)
       Icc (tSw - δ) (tSw + δ)) := rfl

/-- Membership characterization for `Dynamics.InertialLLG.algTwoWindow`. -/
@[simp, grind =]
theorem mem_algTwoWindow_iff {D : Fin 3 → ℝ} {hHat : EuclideanSpace ℝ (Fin 3)}
    {αHat ηHat ε tStar : ℝ} :
    tStar ∈ algTwoWindow D hHat αHat ηHat ε ↔
      (1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) ∧
        tStar ∈ Icc
          (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) -
            deltaSwitching D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))
          (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) +
            deltaSwitching D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))) ∨
      (xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1 ∧
        tStar ∈ Icc
          (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) -
            deltaSwitchingStar D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))
          (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) +
            deltaSwitchingStar D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))) := by
  rw [algTwoWindow_def]
  dsimp only
  split_ifs with hxi
  · exact ⟨fun ht ↦ Or.inl ⟨hxi, ht⟩, fun h ↦ h.elim (fun h1 ↦ h1.2)
      (fun h2 ↦ absurd h2.1 (not_lt_of_ge hxi))⟩
  · have hlt : xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1 := lt_of_not_ge hxi
    exact ⟨fun ht ↦ Or.inr ⟨hlt, ht⟩, fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hxi)
      (fun h2 ↦ h2.2)⟩

/-- **Soundness of repaired **: for any `IsEasyAxis D`, `IsHypTransverse hHat`,
`0 < αHat`, `0 < ηHat`, there exists `μStar > 0` such that whenever `IsAlgTwoAccepted` holds with
`μ ≤ μStar` and `tStar ∈ algTwoWindow`, there is a unique `IsSwitchingProcess` for
`switchOffField ha tStar`. -/
theorem algTwo_sound {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
      ∀ (ha : EuclideanSpace ℝ (Fin 3)) (α η ε : ℝ),
        IsHypOne ha hHat ε → IsHypTwo α η αHat ηHat ε →
        IsAlgTwoAccepted D hHat αHat ηHat ε → muParam αHat ε ≤ μStar →
        ∀ tStar ∈ algTwoWindow D hHat αHat ηHat ε,
          ∃ z, IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
            (xiParam D αHat ηHat ωHat < 1 → z tStar ∈ attractivityMinus D η) ∧
            ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
              EqOn δ z (Ici 0) := by
  intro ωHat EHat
  obtain ⟨μStar, hμStar, hcase1, hcase2⟩ := thm_main_switching hD htrans hαHat hηHat
  refine ⟨μStar, hμStar, fun ha α η ε h1 h2 hacc hμ_le tStar htStar ↦ ?_⟩
  have hε_pos : 0 < ε := (isHypOne_iff ha hHat ε).mp h1 |>.1
  have hμ_mem : muParam αHat ε ∈ Ioc 0 μStar := ⟨muParam_pos hαHat hε_pos, hμ_le⟩
  rw [isAlgTwoAccepted_iff] at hacc
  rw [mem_algTwoWindow_iff] at htStar
  rcases hacc.2.2.2.2.2.2 with hxi_ge | ⟨hxi_lt, n, hn_pos, hωn⟩
  · have ht_i := htStar.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt_of_ge hxi_ge))
    obtain ⟨z, hsw, huniq⟩ := hcase1 hxi_ge ha α η ε h1 h2 hμ_mem tStar ht_i
    exact ⟨z, hsw, fun hlt ↦ absurd hlt (not_lt_of_ge hxi_ge), huniq⟩
  · have ht_ii := htStar.elim (fun h ↦ absurd h.1 (not_le_of_gt hxi_lt)) (fun h ↦ h.2)
    obtain ⟨z, hz_att, hsw, huniq⟩ :=
      hcase2 hxi_lt ha α η ε h1 h2 hμ_mem n hn_pos hωn tStar ht_ii
    exact ⟨z, hsw, fun _ ↦ hz_att, huniq⟩

/-- **Erratum witness for  (`main.tex:1159–1161`)**:
1. Literal line 1159 ("Hyp. 1 and Hyp. 1", missing `hHat 0 = 0`) admits `hHat = ![100, 1, 0]` with
   `D = ![0, 100000, 200000]`, `αHat = 1`, `ηHat = 1`, satisfying `IsEasyAxis D`,
   `IsHypOneNonDegenerate hHat`, `IsHypThird hHat`, and `1 ≤ xiParam ...`, yet `¬ IsHypTransverse
   hHat`, and for all small `ε` with `μ ≤ tildeMuZero` and every `tStar ∈ algTwoWindow ...`, the
   unique switched trajectory remains trapped in `attractivityPlus` and fails `IsSwitchingProcess`.
2. Literal lines 1160–1161 claim  and , which fail for the
   transverse fields `![0, 0, 1]` and `![0, 1, 1]`. -/
theorem erratum_alg_two_hyp_typo :
    (let D : Fin 3 → ℝ := ![0, 100000, 200000]
     let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 1, 0]
     let αHat : ℝ := 1; let ηHat : ℝ := 1
     IsEasyAxis D ∧ IsHypOneNonDegenerate hHat ∧ IsHypThird hHat ∧
       ¬ IsHypTransverse hHat ∧ 1 ≤ xiParam D αHat ηHat (omegaHat αHat ηHat hHat) ∧
       ∃ μ₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioc (0 : ℝ) μ₀,
         let μ := muParam αHat ε; let ωHat := omegaHat αHat ηHat hHat
         let EHat := eHatMatrix αHat ηHat hHat D
         μ ≤ tildeMuZero ωHat EHat ∧
         ∀ tStar ∈ algTwoWindow D hHat αHat ηHat ε,
           let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
           ∃ z, IsILLGSixDSol (switchOffField ha tStar) D α η z ∧ z 0 = eqPlus 0 ∧
             z tStar ∈ attractivityPlus D η ∧
             ¬ IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
             ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
               EqOn δ z (Ici 0)) ∧
    (∀ D : Fin 3 → ℝ, IsEasyAxis D →
      let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
      IsHypTransverse hHat ∧
        rotC hHat ≠ Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] ∧
        eMatrix hHat D ≠ Matrix.diagonal ![D 0, D 2, D 1]) ∧
    (∀ D : Fin 3 → ℝ, IsEasyAxis D →
      let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1]
      IsHypTransverse hHat ∧ eMatrix hHat D 1 2 ≠ 0) := by
  obtain ⟨hD, hnd, h3, hxi, hw⟩ := erratum_hyp_third_nonzero_h1_witness
  obtain ⟨hw001, hw011⟩ := erratum_thm_main_e_printed_witness
  let D : Fin 3 → ℝ := ![0, 100000, 200000]
  let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![100, 1, 0]
  let αHat : ℝ := 1; let ηHat : ℝ := 1
  have hnot_trans : ¬ IsHypTransverse hHat := fun ht ↦ by
    have h0 := (isHypTransverse_iff hHat).mp ht |>.1
    norm_num [hHat] at h0
  have hω_pos : 0 < omegaHat αHat ηHat hHat := by
    rw [omegaHat_def]
    have hro := rotOmega_pos hnd
    have hsa := Real.sqrt_pos.mpr (zero_lt_one' ℝ)
    positivity
  let tmu := tildeMuZero (omegaHat αHat ηHat hHat) (eHatMatrix αHat ηHat hHat D)
  have htmu_pos : 0 < tmu := tildeMuZero_pos hω_pos _
  refine ⟨⟨hD, hnd, h3, hnot_trans, hxi, min 1 tmu, ⟨lt_min zero_lt_one htmu_pos, min_le_left _ _⟩,
      fun ε hε ↦ ?_⟩,
    fun D' hD' ↦ ?_, fun D' hD' ↦ ?_⟩
  · dsimp only
    have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    have hμ_eq : muParam αHat ε = ε := by
      rw [muParam_def, show αHat = 1 from rfl, Real.sqrt_one, one_mul]
    have hμ_le : muParam αHat ε ≤ tmu := by
      rw [hμ_eq]; exact hε.2.trans (min_le_right _ _)
    refine ⟨hμ_le, fun tStar htStar ↦ ?_⟩
    rw [mem_algTwoWindow_iff] at htStar
    have ht_i := htStar.elim (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt_of_ge hxi))
    have hμ_pos : 0 < muParam αHat ε := muParam_pos (zero_lt_one' ℝ) hε.1
    have hts_pos := tSwitching_sub_deltaSwitching_pos hD hμ_pos (zero_lt_one' ℝ) (zero_lt_one' ℝ)
      hω_pos
    have ht_hw : tStar ∈ Icc 0
        (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) +
          deltaSwitching D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat)) :=
      ⟨hts_pos.le.trans ht_i.1, ht_i.2⟩
    obtain ⟨z, hz_sol, hz0, hz_att, -, hnot_sw, hz_uniq⟩ := hw ε hε1 tStar ht_hw
    exact ⟨z, hz_sol, hz0, hz_att, hnot_sw, hz_uniq⟩
  · obtain ⟨hnd', _, hC_ne, hE_ne⟩ := hw001 D' hD'
    exact ⟨(isHypTransverse_iff _).mpr ⟨by simp, hnd'⟩, hC_ne, hE_ne⟩
  · obtain ⟨hnd', _, hE12_ne⟩ := hw011 D' hD'
    exact ⟨(isHypTransverse_iff _).mpr ⟨by simp, hnd'⟩, hE12_ne⟩

end AppendixBAlgorithms

/-! ### 3. Section 7 Case Studies and Errata -/

section SectionSevenValidation

/-- Anisotropy tensor `D = (-0.1087, 0, 1)` used in  and
. -/
noncomputable def caseStudyOneD : Fin 3 → ℝ := ![-(1087 / 10000), 0, 1]

/-- Definitional unfolding of `Dynamics.InertialLLG.caseStudyOneD`. -/
lemma caseStudyOneD_def : caseStudyOneD = ![-(1087 / 10000), 0, 1] := rfl

/-- Rescaled damping `αHat = 2.3` for . -/
noncomputable def caseStudyOneAlphaHat : ℝ := 23 / 10

/-- Definitional unfolding of `Dynamics.InertialLLG.caseStudyOneAlphaHat`. -/
lemma caseStudyOneAlphaHat_def : caseStudyOneAlphaHat = 23 / 10 := rfl

/-- Rescaled inertia `ηHat = 4.21` for . -/
noncomputable def caseStudyOneEtaHat : ℝ := 421 / 100

/-- Definitional unfolding of `Dynamics.InertialLLG.caseStudyOneEtaHat`. -/
lemma caseStudyOneEtaHat_def : caseStudyOneEtaHat = 421 / 100 := rfl

/-- Transverse applied field direction `hHat = (0, b, 0)` for . -/
noncomputable def caseStudyOneHHat (b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, b, 0]

/-- Definitional unfolding of `Dynamics.InertialLLG.caseStudyOneHHat`. -/
lemma caseStudyOneHHat_def (b : ℝ) :
    caseStudyOneHHat b = WithLp.toLp 2 ![0, b, 0] := rfl

/-- Experimental transverse applied field `hHat = (0, 0.5, 0)` for . -/
noncomputable def caseStudyTwoHHat : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1 / 2, 0]

/-- Definitional unfolding of `Dynamics.InertialLLG.caseStudyTwoHHat`. -/
lemma caseStudyTwoHHat_def : caseStudyTwoHHat = WithLp.toLp 2 ![0, 1 / 2, 0] := rfl

private lemma isEasyAxis_caseStudyOneD : IsEasyAxis caseStudyOneD := by
  rw [isEasyAxis_iff, caseStudyOneD_def]
  norm_num

private lemma isHypTransverse_e2 {b : ℝ} (hb : 0 < b) :
    IsHypTransverse (WithLp.toLp 2 ![0, b, 0]) := by
  rw [isHypTransverse_iff, isHypOneNonDegenerate_iff]
  exact ⟨by simp, Or.inl (by simpa using hb)⟩

private lemma rotOmega_e2 {b : ℝ} (hb : 0 < b) :
    rotOmega (WithLp.toLp 2 ![0, b, 0]) = b := by
  rw [← rotSigma_eq_rotOmega_of_fst_eq_zero (by simp), rotSigma_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  exact Real.sqrt_sq hb.le

private lemma tildeMuZero_e2 (αHat ηHat : ℝ) {b : ℝ}
    (D : Fin 3 → ℝ) (e00 e11 : ℝ)
    (he00 : eHatMatrix αHat ηHat (WithLp.toLp 2 ![0, b, 0]) D 0 0 = e00)
    (he11 : eHatMatrix αHat ηHat (WithLp.toLp 2 ![0, b, 0]) D 1 1 = e11) :
    let hHat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, b, 0]
    let ωHat := omegaHat αHat ηHat hHat
    tildeMuZero ωHat (eHatMatrix αHat ηHat hHat D) =
      2 * Real.pi * ωHat / (4 * ωHat ^ 2 + (|e00| + |e11|)) := by
  intro hHat ωHat
  rw [tildeMuZero_def, he00, he11]
  ring

private lemma case_ii_archimedean_step {D : Fin 3 → ℝ} (hD : IsEasyAxis D)
    {hHat : EuclideanSpace ℝ (Fin 3)} (htrans : IsHypTransverse hHat)
    {αHat ηHat : ℝ} (hαHat : 0 < αHat) (hηHat : 0 < ηHat)
    (hxi : xiParam D αHat ηHat (omegaHat αHat ηHat hHat) < 1) :
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
      ∃ n : ℕ, 0 < n ∧
        let μ := 1 / (2 * ωHat * n)
        let ε := μ / Real.sqrt αHat
        let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
        let tSw := tSwitching μ αHat ηHat ωHat
        let δSwStar := deltaSwitchingStar D μ αHat ηHat ωHat
        μ ∈ Ioc 0 μStar ∧ 0 < ε ∧ muParam αHat ε = μ ∧
          IsHypOne ha hHat ε ∧ IsHypTwo α η αHat ηHat ε ∧
          IsAlgTwoAccepted D hHat αHat ηHat ε ∧
          tSw ∈ Icc (tSw - δSwStar) (tSw + δSwStar) ∧ tSw ∈ algTwoWindow D hHat αHat ηHat ε ∧
          ∃ z, z tSw ∈ attractivityMinus D η ∧
            IsSwitchingProcess (switchOffField ha tSw) D α η z ∧
            ∀ δ, IsILLGSixDSol (switchOffField ha tSw) D α η δ → δ 0 = eqPlus 0 →
              EqOn δ z (Ici 0) := by
  intro ωHat EHat
  obtain ⟨μStar, hμStar, hcase⟩ := thm_main_switching_case_ii hD htrans hαHat hηHat hxi
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hro := rotOmega_pos htrans.isHypOneNonDegenerate
    have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  have hden_pos : 0 < 2 * ωHat * μStar := mul_pos (mul_pos (by norm_num) hω_pos) hμStar.1
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ωHat * μStar))
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos one_pos hden_pos) hn
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_real
  let μ : ℝ := 1 / (2 * ωHat * n)
  let ε : ℝ := μ / Real.sqrt αHat
  let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
  let tSw := tSwitching μ αHat ηHat ωHat
  let δSwStar := deltaSwitchingStar D μ αHat ηHat ωHat
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hμ_lt : μ < μStar := by
    have h1 : 1 < (n : ℝ) * (2 * ωHat * μStar) := (div_lt_iff₀ hden_pos).mp hn
    dsimp only [μ]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * ωHat * (n : ℝ))]
    nlinarith only [h1]
  have hε_pos : 0 < ε := div_pos hμ_pos (Real.sqrt_pos.mpr hαHat)
  have hμ_param : muParam αHat ε = μ := by
    rw [muParam_def]; dsimp only [ε]; field_simp [(Real.sqrt_pos.mpr hαHat).ne']
  have h1 : IsHypOne ha hHat ε :=
    (isHypOne_iff ha hHat ε).mpr ⟨hε_pos, rfl, htrans.isHypOneNonDegenerate⟩
  have h2 : IsHypTwo α η αHat ηHat ε := (isHypTwo_iff α η αHat ηHat ε).mpr ⟨rfl, rfl⟩
  have hω_eq : ωHat = 1 / (2 * μ * (n : ℝ)) := by
    dsimp only [μ]; field_simp [hω_pos.ne', hn_pos_real.ne']
  have hacc : IsAlgTwoAccepted D hHat αHat ηHat ε := by
    rw [isAlgTwoAccepted_iff]
    refine ⟨hD, htrans, hαHat, hηHat, hε_pos, ?_, Or.inr ⟨hxi, n, hn_pos, ?_⟩⟩
    · rw [hμ_param]; exact hμ_lt.le.trans (hμStar.2.trans (min_le_right _ _))
    · rw [hμ_param]; exact hω_eq
  have hδ_pos : 0 < δSwStar := deltaSwitchingStar_pos hD hμ_pos hαHat hηHat hω_pos
  have ht_mem : tSw ∈ Icc (tSw - δSwStar) (tSw + δSwStar) :=
    ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩
  have ht_win : tSw ∈ algTwoWindow D hHat αHat ηHat ε := by
    rw [mem_algTwoWindow_iff]; refine Or.inr ⟨hxi, ?_⟩; rw [hμ_param]; exact ht_mem
  have hμ_mem : muParam αHat ε ∈ Ioc 0 μStar := by
    rw [hμ_param]; exact ⟨hμ_pos, hμ_lt.le⟩
  have hω_eq' : omegaHat αHat ηHat hHat = 1 / (2 * muParam αHat ε * (n : ℝ)) := by
    dsimp only [ωHat] at hω_eq; rw [hμ_param]; exact hω_eq
  have ht_mem' : tSw ∈ Icc
      (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) -
        deltaSwitchingStar D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat))
      (tSwitching (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat) +
        deltaSwitchingStar D (muParam αHat ε) αHat ηHat (omegaHat αHat ηHat hHat)) := by
    rw [hμ_param]; exact ht_mem
  obtain ⟨z, hz_att, hsw, huniq⟩ :=
    hcase ha α η ε h1 h2 hμ_mem n hn_pos hω_eq' tSw ht_mem'
  exact ⟨μStar, hμStar, n, hn_pos, ⟨hμ_pos, hμ_lt.le⟩, hε_pos, hμ_param, h1, h2, hacc,
    ht_mem, ht_win, z, hz_att, hsw, huniq⟩

/-- Exact parameter specification for Case Study 1 (, `main.tex:951–977`):
`IsEasyAxis caseStudyOneD`, `IsHypTransverse (caseStudyOneHHat b)` for `0 < b`, explicit
diagonal `eMatrix` and `eHatMatrix`, exact `xiParam = 1087 / (336800 * b ^ 2)` with
`0.003227 < 1087 / 336800 < 0.003228`, and exact `tildeMuZero`. -/
theorem caseStudyOne_params_spec :
    IsEasyAxis caseStudyOneD ∧
    (3227 / 1000000 : ℝ) < 1087 / 336800 ∧ (1087 / 336800 : ℝ) < 3228 / 1000000 ∧
    ∀ b : ℝ, 0 < b →
      let hHat := caseStudyOneHHat b
      let ωHat := omegaHat caseStudyOneAlphaHat caseStudyOneEtaHat hHat
      let EHat := eHatMatrix caseStudyOneAlphaHat caseStudyOneEtaHat hHat caseStudyOneD
      IsHypTransverse hHat ∧
        eMatrix hHat caseStudyOneD = Matrix.diagonal ![-(1087 / 10000), 1, 0] ∧
        EHat = Matrix.diagonal ![-(457627 / 2300000), 421 / 230, 0] ∧
        ωHat ^ 2 = (177241 / 23000) * b ^ 2 ∧
        xiParam caseStudyOneD caseStudyOneAlphaHat caseStudyOneEtaHat ωHat =
          1087 / (336800 * b ^ 2) ∧
        tildeMuZero ωHat EHat =
          2 * Real.pi * ωHat / (4 * ωHat ^ 2 + 4667627 / 2300000) := by
  refine ⟨isEasyAxis_caseStudyOneD, by norm_num, by norm_num, fun b hb ↦ ?_⟩
  intro hHat ωHat EHat
  have htrans : IsHypTransverse hHat := by
    dsimp only [hHat]; rw [caseStudyOneHHat_def]; exact isHypTransverse_e2 hb
  have he : eMatrix hHat caseStudyOneD = Matrix.diagonal ![-(1087 / 10000), 1, 0] := by
    dsimp only [hHat]
    rw [caseStudyOneHHat_def, eMatrix_eq_diagonal_of_e2 hb, caseStudyOneD_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have heHat : EHat = Matrix.diagonal ![-(457627 / 2300000), 421 / 230, 0] := by
    dsimp only [EHat]
    rw [eHatMatrix_def, he, caseStudyOneAlphaHat_def, caseStudyOneEtaHat_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hω2 : ωHat ^ 2 = (177241 / 23000) * b ^ 2 := by
    dsimp only [ωHat, hHat]
    rw [omegaHat_def, caseStudyOneAlphaHat_def, caseStudyOneEtaHat_def,
      caseStudyOneHHat_def, rotOmega_e2 hb, mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23 / 10)]
    norm_num
  have hxi : xiParam caseStudyOneD caseStudyOneAlphaHat caseStudyOneEtaHat ωHat =
      1087 / (336800 * b ^ 2) := by
    rw [xiParam_def, dDiff_def, caseStudyOneD_def, caseStudyOneAlphaHat_def,
      caseStudyOneEtaHat_def]
    have hb_ne : b ≠ 0 := hb.ne'
    calc (8 * (23 / 10) * ωHat ^ 2)⁻¹ * (0 - -(1087 / 10000)) * (421 / 100)
        = (8 * (23 / 10) * ((177241 / 23000) * b ^ 2))⁻¹ *
            ((1087 / 10000) * (421 / 100)) := by rw [hω2]; ring
      _ = 1087 / (336800 * b ^ 2) := by field_simp [hb_ne]; norm_num
  have he00 : eHatMatrix caseStudyOneAlphaHat caseStudyOneEtaHat
      (WithLp.toLp 2 ![0, b, 0]) caseStudyOneD 0 0 = -(457627 / 2300000) := by
    rw [← caseStudyOneHHat_def b]; change EHat 0 0 = _; rw [heHat]; simp
  have he11 : eHatMatrix caseStudyOneAlphaHat caseStudyOneEtaHat
      (WithLp.toLp 2 ![0, b, 0]) caseStudyOneD 1 1 = 421 / 230 := by
    rw [← caseStudyOneHHat_def b]; change EHat 1 1 = _; rw [heHat]; simp
  have htmu : tildeMuZero ωHat EHat =
      2 * Real.pi * ωHat / (4 * ωHat ^ 2 + 4667627 / 2300000) := by
    have h0 := tildeMuZero_e2 caseStudyOneAlphaHat caseStudyOneEtaHat (b := b) caseStudyOneD
      (-(457627 / 2300000)) (421 / 230) he00 he11
    dsimp only at h0
    have hnum : |(-(457627 / 2300000) : ℝ)| + |(421 / 230 : ℝ)| = 4667627 / 2300000 := by
      norm_num
    rw [hnum, ← caseStudyOneHHat_def b] at h0
    exact h0
  exact ⟨htrans, he, heHat, hω2, hxi, htmu⟩

/-- **Case Study 1, Case (i) joint intended-domain witness**: at `b = 1 / 20`
(`≤ 0.05681`), all hypotheses of `thm_main_switching_case_i` hold jointly (`1 ≤ Ξ = 1087 / 842`),
producing a nonempty safe window `[T_sw - δ_sw, T_sw + δ_sw]` and a unique `IsSwitchingProcess`. -/
theorem caseStudyOne_case_i_joint_witness :
    let D := caseStudyOneD
    let hHat := caseStudyOneHHat (1 / 20)
    let αHat := caseStudyOneAlphaHat
    let ηHat := caseStudyOneEtaHat
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    IsEasyAxis D ∧ IsHypTransverse hHat ∧ 0 < αHat ∧ 0 < ηHat ∧
      1 ≤ xiParam D αHat ηHat ωHat ∧
      ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
        let ε := μStar / Real.sqrt αHat
        let μ := muParam αHat ε
        let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
        let tSw := tSwitching μ αHat ηHat ωHat
        let δSw := deltaSwitching D μ αHat ηHat ωHat
        0 < ε ∧ μ = μStar ∧ IsHypOne ha hHat ε ∧ IsHypTwo α η αHat ηHat ε ∧
          IsAlgTwoAccepted D hHat αHat ηHat ε ∧
          (Icc (tSw - δSw) (tSw + δSw)).Nonempty ∧ tSw ∈ algTwoWindow D hHat αHat ηHat ε ∧
          ∀ tStar ∈ Icc (tSw - δSw) (tSw + δSw),
            ∃ z, IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
              ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                EqOn δ z (Ici 0) := by
  intro D hHat αHat ηHat ωHat EHat
  obtain ⟨hD, -, -, hspec⟩ := caseStudyOne_params_spec
  obtain ⟨htrans, -, -, -, hxi_eq, -⟩ := hspec (1 / 20) (by norm_num)
  have hαHat : 0 < αHat := by dsimp only [αHat]; rw [caseStudyOneAlphaHat_def]; norm_num
  have hηHat : 0 < ηHat := by dsimp only [ηHat]; rw [caseStudyOneEtaHat_def]; norm_num
  have hxi : 1 ≤ xiParam D αHat ηHat ωHat := by
    dsimp only [D, αHat, ηHat, ωHat, hHat]
    rw [hxi_eq]; norm_num
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hro := rotOmega_pos htrans.isHypOneNonDegenerate
    have hsa := Real.sqrt_pos.mpr hαHat
    positivity
  obtain ⟨μStar, hμStar, hcase⟩ := thm_main_switching_case_i hD htrans hαHat hηHat hxi
  let ε : ℝ := μStar / Real.sqrt αHat
  let μ := muParam αHat ε
  let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
  let tSw := tSwitching μ αHat ηHat ωHat
  let δSw := deltaSwitching D μ αHat ηHat ωHat
  have hε_pos : 0 < ε := div_pos hμStar.1 (Real.sqrt_pos.mpr hαHat)
  have hμ_eq : μ = μStar := by
    dsimp only [μ, ε]; rw [muParam_def]; field_simp [(Real.sqrt_pos.mpr hαHat).ne']
  have hμ_par : muParam αHat ε = μStar := hμ_eq
  have h1 : IsHypOne ha hHat ε :=
    (isHypOne_iff ha hHat ε).mpr ⟨hε_pos, rfl, htrans.isHypOneNonDegenerate⟩
  have h2 : IsHypTwo α η αHat ηHat ε := (isHypTwo_iff α η αHat ηHat ε).mpr ⟨rfl, rfl⟩
  have hacc : IsAlgTwoAccepted D hHat αHat ηHat ε := by
    rw [isAlgTwoAccepted_iff]
    refine ⟨hD, htrans, hαHat, hηHat, hε_pos, ?_, Or.inl hxi⟩
    rw [hμ_par]; exact hμStar.2.trans (min_le_right _ _)
  have hδ_pos : 0 < δSw := deltaSwitching_pos hD (hμ_eq ▸ hμStar.1) hαHat hηHat hω_pos
  have hne : (Icc (tSw - δSw) (tSw + δSw)).Nonempty :=
    ⟨tSw, ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩⟩
  have ht_win : tSw ∈ algTwoWindow D hHat αHat ηHat ε := by
    rw [mem_algTwoWindow_iff]
    refine Or.inl ⟨hxi, ?_⟩
    change tSw ∈ Icc (tSwitching (muParam αHat ε) αHat ηHat ωHat -
      deltaSwitching D (muParam αHat ε) αHat ηHat ωHat)
      (tSwitching (muParam αHat ε) αHat ηHat ωHat +
      deltaSwitching D (muParam αHat ε) αHat ηHat ωHat)
    exact ⟨by linarith only [hδ_pos], by linarith only [hδ_pos]⟩
  have hμ_mem : muParam αHat ε ∈ Ioc 0 μStar := by rw [hμ_par]; exact ⟨hμStar.1, le_rfl⟩
  exact ⟨hD, htrans, hαHat, hηHat, hxi, μStar, hμStar, hε_pos, hμ_eq, h1, h2, hacc, hne,
    ht_win, fun tStar htStar ↦ hcase ha α η ε h1 h2 hμ_mem tStar htStar⟩

/-- **Case Study 1, Case (ii) joint intended-domain witness**: at `b = 1`,
all hypotheses of `thm_main_switching_case_ii` hold jointly (`Ξ = 1087 / 336800 < 1`), and
Archimedean choice produces `n : ℕ` (`0 < n`), `μ = 1 / (2 * ωHat * n) ∈ (0, μStar]`, `ε > 0`,
and `tStar = tSwitching μ αHat ηHat ωHat` yielding a concrete `IsSwitchingProcess` entering
`attractivityMinus`. -/
theorem caseStudyOne_case_ii_joint_witness :
    let D := caseStudyOneD
    let hHat := caseStudyOneHHat 1
    let αHat := caseStudyOneAlphaHat
    let ηHat := caseStudyOneEtaHat
    let ωHat := omegaHat αHat ηHat hHat
    let EHat := eHatMatrix αHat ηHat hHat D
    IsEasyAxis D ∧ IsHypTransverse hHat ∧ 0 < αHat ∧ 0 < ηHat ∧
      xiParam D αHat ηHat ωHat < 1 ∧
      ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
        ∃ n : ℕ, 0 < n ∧
          let μ := 1 / (2 * ωHat * n)
          let ε := μ / Real.sqrt αHat
          let ha := ε⁻¹ • hHat; let α := ε ^ 2 * αHat; let η := ε ^ 2 * ηHat
          let tStar := tSwitching μ αHat ηHat ωHat
          let δSwStar := deltaSwitchingStar D μ αHat ηHat ωHat
          μ ∈ Ioc 0 μStar ∧ 0 < ε ∧ muParam αHat ε = μ ∧
            IsHypOne ha hHat ε ∧ IsHypTwo α η αHat ηHat ε ∧
            IsAlgTwoAccepted D hHat αHat ηHat ε ∧
            tStar ∈ Icc (tStar - δSwStar) (tStar + δSwStar) ∧
            tStar ∈ algTwoWindow D hHat αHat ηHat ε ∧
            ∃ z, z tStar ∈ attractivityMinus D η ∧
              IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
              ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                EqOn δ z (Ici 0) := by
  intro D hHat αHat ηHat ωHat EHat
  obtain ⟨hD, -, -, hspec⟩ := caseStudyOne_params_spec
  obtain ⟨htrans, -, -, -, hxi_eq, -⟩ := hspec 1 one_pos
  have hαHat : 0 < αHat := by dsimp only [αHat]; rw [caseStudyOneAlphaHat_def]; norm_num
  have hηHat : 0 < ηHat := by dsimp only [ηHat]; rw [caseStudyOneEtaHat_def]; norm_num
  have hxi : xiParam D αHat ηHat ωHat < 1 := by
    dsimp only [D, αHat, ηHat, ωHat, hHat]
    rw [hxi_eq]; norm_num
  exact ⟨hD, htrans, hαHat, hηHat, hxi, case_ii_archimedean_step hD htrans hαHat hηHat hxi⟩

/-- **Erratum witness for  (`main.tex:976`)**: at `b = 1 / 10`, the printed
formula `(174421 / 10000) * b / ((308245 / 10000) * b + 20294 / 10000)` has a linear-in-`b`
denominator instead of `4 * ωHat ^ 2`, differing from the exact `tildeMuZero` by more than `1 / 5`.
-/
theorem erratum_case_study_one_tilde_mu_zero_typo_witness :
    let b : ℝ := 1 / 10
    let hHat := caseStudyOneHHat b
    let ωHat := omegaHat caseStudyOneAlphaHat caseStudyOneEtaHat hHat
    let EHat := eHatMatrix caseStudyOneAlphaHat caseStudyOneEtaHat hHat caseStudyOneD
    let printed := (174421 / 10000 : ℝ) * b / ((308245 / 10000) * b + 20294 / 10000)
    (1 / 5 : ℝ) < tildeMuZero ωHat EHat - printed ∧
      (1 / 5 : ℝ) < |tildeMuZero ωHat EHat - printed| ∧
      tildeMuZero ωHat EHat ≠ printed := by
  intro b hHat ωHat EHat printed
  obtain ⟨-, -, -, hspec⟩ := caseStudyOne_params_spec
  obtain ⟨htrans, -, -, hω2, -, htmu⟩ := hspec (1 / 10) (by norm_num)
  have hω_pos : 0 < ωHat := by
    dsimp only [ωHat]; rw [omegaHat_def]
    have hro : 0 < rotOmega hHat := rotOmega_pos htrans.isHypOneNonDegenerate
    have hα_pos : 0 < caseStudyOneAlphaHat := by rw [caseStudyOneAlphaHat_def]; norm_num
    have hη_pos : 0 < caseStudyOneEtaHat := by rw [caseStudyOneEtaHat_def]; norm_num
    have hsa := Real.sqrt_pos.mpr hα_pos
    positivity
  have hω_gt : (27 / 100 : ℝ) < ωHat := by
    have hsq : (27 / 100 : ℝ) ^ 2 < ωHat ^ 2 := by
      dsimp only [ωHat, hHat, b] at hω2 ⊢; rw [hω2]; norm_num
    nlinarith [hω_pos]
  have hnum_gt : (81 / 50 : ℝ) < 2 * Real.pi * ωHat := by
    have h1 : (2 * 3 : ℝ) * (27 / 100) < 2 * Real.pi * ωHat :=
      mul_lt_mul' (by linarith [Real.pi_gt_three]) hω_gt (by positivity) (by positivity)
    linarith only [h1]
  have hden_pos : 0 < 4 * ωHat ^ 2 + 4667627 / 2300000 := by
    linarith [sq_nonneg ωHat]
  have hden_lt : 4 * ωHat ^ 2 + 4667627 / 2300000 < 12 / 5 := by
    dsimp only [ωHat, hHat, b] at hω2 ⊢; rw [hω2]; norm_num
  have htmu_gt : (27 / 40 : ℝ) < tildeMuZero ωHat EHat := by
    dsimp only [ωHat, EHat, hHat, b] at htmu ⊢
    rw [htmu]
    calc (27 / 40 : ℝ) = (81 / 50) / (12 / 5) := by norm_num
      _ < (2 * Real.pi * ωHat) / (12 / 5) := div_lt_div_of_pos_right hnum_gt (by norm_num)
      _ < 2 * Real.pi * ωHat / (4 * ωHat ^ 2 + 4667627 / 2300000) :=
          div_lt_div_of_pos_left (by linarith only [hnum_gt]) hden_pos hden_lt
  have hpr_lt : printed < 35 / 100 := by dsimp only [printed, b]; norm_num
  have hdiff : (1 / 5 : ℝ) < tildeMuZero ωHat EHat - printed := by linarith only [htmu_gt, hpr_lt]
  refine ⟨hdiff, hdiff.trans_le (le_abs_self _), fun heq ↦ ?_⟩
  rw [heq, sub_self] at hdiff
  norm_num at hdiff

/-- Exact parameter specification for Case Study 2 (, `main.tex:1052–1064`):
verifies `IsEasyAxis caseStudyOneD`, `IsHypTransverse caseStudyTwoHHat`, `IsHypOne` / `IsHypTwo`
for `(![0, 5, 0], 1 / 100, 2 / 100, 1, 2, 1 / 10)`, `muParam 1 (1 / 10) = 1 / 10`,
`omegaHat 1 2 caseStudyTwoHHat = 1`, `xiParam = 1087 / 40000 < 1`, repaired `n = 5`,
`tSwitching = π / 5 ∈ (0.628, 0.629)`, `muParam ≤ tildeMuZero`, and `IsAlgTwoAccepted`. -/
theorem caseStudyTwo_params_spec :
    let D := caseStudyOneD
    let hHat := caseStudyTwoHHat
    let ha : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 5, 0]
    let ωHat := omegaHat 1 2 hHat
    let EHat := eHatMatrix 1 2 hHat D
    let μ := muParam 1 (1 / 10)
    IsEasyAxis D ∧ IsHypTransverse hHat ∧ IsHypOne ha hHat (1 / 10) ∧
      IsHypTwo (1 / 100) (2 / 100) 1 2 (1 / 10) ∧
      μ = 1 / 10 ∧ ωHat = 1 ∧
      EHat = Matrix.diagonal ![-(1087 / 5000), 2, 0] ∧
      xiParam D 1 2 ωHat = 1087 / 40000 ∧ xiParam D 1 2 ωHat < 1 ∧
      ωHat = 1 / (2 * μ * (5 : ℕ)) ∧
      tSwitching μ 1 2 ωHat = Real.pi / 5 ∧
      (628 / 1000 : ℝ) < tSwitching μ 1 2 ωHat ∧
      tSwitching μ 1 2 ωHat < 629 / 1000 ∧
      tildeMuZero ωHat EHat = 2 * Real.pi * 1 / (4 * 1 ^ 2 + 11087 / 5000) ∧
      μ ≤ tildeMuZero ωHat EHat ∧
      IsAlgTwoAccepted D hHat 1 2 (1 / 10) := by
  intro D hHat ha ωHat EHat μ
  have hD := isEasyAxis_caseStudyOneD
  have htrans : IsHypTransverse hHat := by
    dsimp only [hHat]; rw [caseStudyTwoHHat_def]; exact isHypTransverse_e2 (by norm_num)
  have h1 : IsHypOne ha hHat (1 / 10) := by
    rw [isHypOne_iff]
    refine ⟨by norm_num, ?_, htrans.isHypOneNonDegenerate⟩
    dsimp only [hHat]; rw [caseStudyTwoHHat_def]
    ext i; fin_cases i <;> simp [ha]; norm_num
  have h2 : IsHypTwo (1 / 100) (2 / 100) 1 2 (1 / 10) := by
    rw [isHypTwo_iff]; constructor <;> norm_num
  have hμ : μ = 1 / 10 := by dsimp only [μ]; rw [muParam_def, Real.sqrt_one, one_mul]
  have hω : ωHat = 1 := by
    dsimp only [ωHat, hHat]; rw [omegaHat_def, Real.sqrt_one, inv_one, one_mul]
    rw [caseStudyTwoHHat_def, rotOmega_e2 (by norm_num)]; norm_num
  have he : eMatrix hHat D = Matrix.diagonal ![-(1087 / 10000), 1, 0] := by
    dsimp only [hHat, D]
    rw [caseStudyTwoHHat_def, eMatrix_eq_diagonal_of_e2 (by norm_num), caseStudyOneD_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have heHat : EHat = Matrix.diagonal ![-(1087 / 5000), 2, 0] := by
    dsimp only [EHat]; rw [eHatMatrix_def, he]
    ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
  have hxi_eq : xiParam D 1 2 ωHat = 1087 / 40000 := by
    dsimp only [D]; rw [xiParam_def, hω, dDiff_def, caseStudyOneD_def]; norm_num
  have hxi_lt : xiParam D 1 2 ωHat < 1 := by rw [hxi_eq]; norm_num
  have hωn : ωHat = 1 / (2 * μ * (5 : ℕ)) := by rw [hω, hμ]; norm_num
  have htsw_eq : tSwitching μ 1 2 ωHat = Real.pi / 5 := by
    rw [tSwitching_def, hμ, hω]; ring
  have htsw_gt : (628 / 1000 : ℝ) < tSwitching μ 1 2 ωHat := by
    rw [htsw_eq]; linarith [Real.pi_gt_d4]
  have htsw_lt : tSwitching μ 1 2 ωHat < 629 / 1000 := by
    rw [htsw_eq]; linarith [Real.pi_lt_d4]
  have htmu_eq : tildeMuZero ωHat EHat = 2 * Real.pi * 1 / (4 * 1 ^ 2 + 11087 / 5000) := by
    have he00 : EHat 0 0 = -(1087 / 5000) := by rw [heHat]; simp
    have he11 : EHat 1 1 = 2 := by rw [heHat]; simp
    rw [tildeMuZero_def, hω, he00, he11]; norm_num; ring
  have hμ_le : μ ≤ tildeMuZero ωHat EHat := by
    rw [hμ, htmu_eq, show 2 * Real.pi * 1 / (4 * 1 ^ 2 + 11087 / 5000 : ℝ) =
      (10000 / 31087) * Real.pi by ring]
    linarith [Real.pi_gt_three]
  have hacc : IsAlgTwoAccepted D hHat 1 2 (1 / 10) := by
    rw [isAlgTwoAccepted_iff]
    exact ⟨hD, htrans, zero_lt_one, by norm_num, by norm_num, hμ_le,
      Or.inr ⟨hxi_lt, 5, by norm_num, hωn⟩⟩
  exact ⟨hD, htrans, h1, h2, hμ, hω, heHat, hxi_eq, hxi_lt, hωn, htsw_eq, htsw_gt, htsw_lt,
    htmu_eq, hμ_le, hacc⟩

/-- **Case Study 2, Case (ii) joint intended-domain witness**: at
`(caseStudyOneD, caseStudyTwoHHat, 1, 2)`, all hypotheses of `thm_main_switching_case_ii` hold
jointly (`Ξ = 1087 / 40000 < 1`), and Archimedean choice yields `n : ℕ` (`0 < n`),
`μ = 1 / (2 * 1 * n) ∈ (0, μStar]` with an `IsSwitchingProcess` entering `attractivityMinus`. -/
theorem caseStudyTwo_case_ii_joint_witness :
    let D := caseStudyOneD
    let hHat := caseStudyTwoHHat
    let ωHat := omegaHat 1 2 hHat
    let EHat := eHatMatrix 1 2 hHat D
    IsEasyAxis D ∧ IsHypTransverse hHat ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      xiParam D 1 2 ωHat < 1 ∧
      ∃ μStar ∈ Ioc 0 (min (repairedMuZero ωHat EHat) (tildeMuZero ωHat EHat)),
        ∃ n : ℕ, 0 < n ∧
          let μ := 1 / (2 * (1 : ℝ) * n)
          let ε := μ
          let ha := ε⁻¹ • hHat; let α := ε ^ 2 * (1 : ℝ); let η := ε ^ 2 * (2 : ℝ)
          let tStar := tSwitching μ 1 2 ωHat
          let δSwStar := deltaSwitchingStar D μ 1 2 ωHat
          μ ∈ Ioc 0 μStar ∧ 0 < ε ∧ muParam 1 ε = μ ∧
            IsHypOne ha hHat ε ∧ IsHypTwo α η 1 2 ε ∧
            IsAlgTwoAccepted D hHat 1 2 ε ∧
            tStar ∈ Icc (tStar - δSwStar) (tStar + δSwStar) ∧
            tStar ∈ algTwoWindow D hHat 1 2 ε ∧
            ∃ z, z tStar ∈ attractivityMinus D η ∧
              IsSwitchingProcess (switchOffField ha tStar) D α η z ∧
              ∀ δ, IsILLGSixDSol (switchOffField ha tStar) D α η δ → δ 0 = eqPlus 0 →
                EqOn δ z (Ici 0) := by
  intro D hHat ωHat EHat
  obtain ⟨hD, htrans, -, -, -, hω, -, -, hxi, -⟩ := caseStudyTwo_params_spec
  obtain ⟨μStar, hμStar, n, hn, hμ_mem, hε, hμ_par, h1, h2, hacc, ht_mem, ht_win, z, hz⟩ :=
    case_ii_archimedean_step hD htrans zero_lt_one (by norm_num : (0 : ℝ) < 2) hxi
  have hω_simp : omegaHat 1 2 caseStudyTwoHHat = 1 := hω
  simp only [hω_simp, Real.sqrt_one, div_one] at hμ_mem hε hμ_par h1 h2 hacc ht_mem ht_win hz
  refine ⟨hD, htrans, zero_lt_one, by norm_num, hxi, μStar, hμStar, n, hn, ?_⟩
  dsimp only [D, hHat, ωHat]
  simp only [hω_simp]
  exact ⟨hμ_mem, hε, hμ_par, h1, h2, hacc, ht_mem, ht_win, z, hz⟩

/-- **Erratum witness for  (`main.tex:1063`)**:
1. With `μ = 1 / 10` and `ωHat = 1`, `n = 1` gives `1 / (2 * (1 / 10) * 1) = 5 ≠ 1 = ωHat`
   (whereas `ωHat = 1` requires `n = 5`, not `n = 1`).
2. The exact `tildeMuZero` computed from `EHat = 2 • E` is `< 102 / 100`, strictly smaller than
   the printed value `12299 / 10000` obtained from un-hatted `E`. -/
theorem erratum_case_study_two_n_and_tilde_mu_zero_witness :
    let D := caseStudyOneD
    let hHat := caseStudyTwoHHat
    let ωHat := omegaHat 1 2 hHat
    let EHat := eHatMatrix 1 2 hHat D
    let μ := muParam 1 (1 / 10)
    (1 : ℝ) / (2 * μ * (1 : ℕ)) = 5 ∧
      (1 : ℝ) / (2 * μ * (1 : ℕ)) ≠ ωHat ∧
      ωHat = 1 / (2 * μ * (5 : ℕ)) ∧
      tildeMuZero ωHat EHat < 102 / 100 ∧
      (102 / 100 : ℝ) < 12299 / 10000 ∧
      (12298 / 10000 : ℝ) < tildeMuZero ωHat (eMatrix hHat D) ∧
      tildeMuZero ωHat (eMatrix hHat D) < 12300 / 10000 := by
  intro D hHat ωHat EHat μ
  obtain ⟨-, -, -, -, hμ, hω, -, -, -, hωn, -, -, -, htmu_eq, -⟩ := caseStudyTwo_params_spec
  have he : eMatrix hHat D = Matrix.diagonal ![-(1087 / 10000), 1, 0] := by
    dsimp only [hHat, D]
    rw [caseStudyTwoHHat_def, eMatrix_eq_diagonal_of_e2 (by norm_num), caseStudyOneD_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have htmu_e : tildeMuZero ωHat (eMatrix hHat D) = 2 * Real.pi * 1 / (4 + 11087 / 10000) := by
    have he00 : eMatrix hHat D 0 0 = -(1087 / 10000) := by rw [he]; simp
    have he11 : eMatrix hHat D 1 1 = 1 := by rw [he]; simp
    dsimp only [ωHat]
    rw [tildeMuZero_def, hω, he00, he11]; norm_num; ring
  refine ⟨?_, ?_, hωn, ?_, by norm_num, ?_, ?_⟩
  · dsimp only [μ]; rw [hμ]; norm_num
  · dsimp only [μ, ωHat]; rw [hμ, hω]; norm_num
  · dsimp only [ωHat, EHat, hHat, D] at htmu_eq ⊢
    rw [htmu_eq, show 2 * Real.pi * 1 / (4 * 1 ^ 2 + 11087 / 5000 : ℝ) =
      (10000 / 31087) * Real.pi by ring]
    linarith [Real.pi_lt_d4]
  · rw [htmu_e, show 2 * Real.pi * 1 / (4 + 11087 / 10000 : ℝ) =
      (20000 / 51087) * Real.pi by ring]
    linarith [Real.pi_gt_d4]
  · rw [htmu_e, show 2 * Real.pi * 1 / (4 + 11087 / 10000 : ℝ) =
      (20000 / 51087) * Real.pi by ring]
    linarith [Real.pi_lt_d4]

end SectionSevenValidation

end Dynamics.InertialLLG
