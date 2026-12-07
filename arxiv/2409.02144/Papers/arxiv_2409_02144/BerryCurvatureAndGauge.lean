module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chen Zhao, "Note on Dirac monopole
   theory and Berry geometric phase", arXiv:2409.02144 (v2), https://arxiv.org/abs/2409.02144.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.Basic
public import PaperLib.Analysis.Calculus.VectorCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2409_02144.BerryConnection
public import Papers.arxiv_2409_02144.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Berry Curvature, Non-Integrability, and Gauge Freedom

Formalization of the second half of Section 3 of `arXiv:2409.02144v2`, under standard Lean
axioms.

## Main results

* `curl3DC_realToComplexVec_eq_vecCurl`, `curl3DC_complexBerryConn_im_eq_zero`,
  `curl3DC_complexBerryConnPosComp_im_eq_zero`, `curl3DC_complexBerryConnNegComp_im_eq_zero`:
  `Electromagnetism.curl3DC` / `VectorCalculus3D.curl3D` bridges and curl-free imaginary part of
  $\tilde{\mathbf{A}}_\pm$.
* `contDiffAt_berryConnPos`, `contDiffOn_berryConnPos`, `contDiffAt_berryConnNeg`,
  `contDiffOn_berryConnNeg`, `vecCurl_berryConnPos`, `vecCurl_berryConnNeg`,
  `curl3DC_berryConnPos`, `curl3DC_berryConnNeg`, `curl3DC_complexBerryConnPosComp`,
  `curl3DC_complexBerryConnNegComp`: smoothness and monopole Berry curvature
  $\mathbf{B}_{\mp 1/2}$ away from the respective Dirac strings.
* `not_exists_c2_potential_berryConnPos`, `not_exists_c2_potential_berryConnNeg`,
  `not_exists_c2_complex_potential_eigenStatePos`,
  `not_exists_c2_complex_potential_eigenStateNeg`: non-integrability of both the real Berry
  connections $\mathbf{A}_\pm$ and the complex Berry connections $\tilde{\mathbf{A}}_\pm$ on the
  complements of their Dirac strings.
* `berryConnPosAlt`, `complexBerryConn_altEigenStatePos_eq`, `berryConnPosAlt_eq_neg_berryConnNeg`,
  `berryConnPosAlt_eq_explicit`, `altEigenStatePos_eq_smul_eigenStatePos`,
  `contDiffAt_berryConnPosAlt`, `contDiffOn_berryConnPosAlt`, `berryConnPosAlt_sub_berryConnPos`,
  `berryConnPosAlt_sub_berryConnPos_eq_fderiv_arctan`, `vecCurl_berryConnPosAlt`,
  `curl3DC_berryConnPosAlt`: gauge freedom shifting the $E_+$ Dirac string to $Z \ge 0$ by
  $\nabla \arctan(Y / X)$ while preserving $\mathbf{B}_{-1/2}$.
* `complexBerryConn_altEigenStateNeg_eq`, `berryConnNegAlt_eq_neg_berryConnPos`,
  `berryConnNegAlt_eq_explicit`, `altEigenStateNeg_eq_smul_eigenStateNeg`,
  `contDiffAt_berryConnNegAlt`, `contDiffOn_berryConnNegAlt`, `berryConnNegAlt_sub_berryConnNeg`,
  `berryConnNegAlt_sub_berryConnNeg_eq_fderiv_arctan`, `vecCurl_berryConnNegAlt`,
  `curl3DC_berryConnNegAlt`: symmetric $E_-$ gauge freedom shifting the $E_-$ Dirac string to
  $Z \le 0$ by $\nabla \arctan(Y / X)$ while preserving $\mathbf{B}_{1/2}$.
* `vecCurl_add_fderiv_eq`, `vecCurl_sub_fderiv_eq`, `vecCurl_gauge_smul_exp_phase`:
  general $C^2$ gauge invariance of the Berry curvature under $U(1)$ phase shifts.

## Source correspondence

Corresponds to `Dirac_and_Berry_MS.tex` (`arXiv:2409.02144v2`):
* Sec. 3, L88, L106, Eq. (8) (L108): non-integrability of both real and complex potentials
  (`not_exists_c2_potential_berryConnPos/Neg`,
  `not_exists_c2_complex_potential_eigenStatePos/Neg`), showing literal Eq. (8)
  $\tilde{\mathbf{A}}(\mathbf{R}) = \nabla_{\mathbf{R}}\gamma_\pm(\mathbf{R})$ fails even for
  complex $C^2$ potentials.
* Sec. 3, Eqs. (8)–(9) (L114–118): monopole Berry curvature $\nabla \times \mathbf{A}_\pm$.
* Sec. 3, L120: gauge freedom via `altEigenStatePos`, `altEigenStateNeg`, and general $C^2$ phase
  shifts.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_02144

open Complex EuclideanSpace InnerProductSpace TauCeti VectorCalculus3D
open scoped RealInnerProductSpace Topology

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | 0 => h0 | 1 => h1

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | 0 => h0 | 1 => h1 | 2 => h2

private lemma mul_I_div_eq_ofReal_add_I {u v x y d : ℝ} (hd : d ≠ 0)
    (hre : -v = x * d) (him : u = y * d) :
    Complex.I * ((u : ℂ) + (v : ℂ) * Complex.I) / (d : ℂ) = (x : ℂ) + Complex.I * (y : ℂ) := by
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr hd)]; apply Complex.ext <;> simp [hre, him]

private lemma ofReal_add_I_im (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp

private lemma I_mul_ofReal_im (y : ℝ) : (Complex.I * (y : ℂ)).im = y := by simp

private lemma neg_re_add_I_im (x y : ℝ) :
    (-((x : ℂ) + Complex.I * (y : ℂ))).re + Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)).im =
      ((-x : ℝ) : ℂ) + Complex.I * (y : ℂ) := by simp

private lemma neg_re_add_I_im_neg_zero (y : ℝ) :
    (-(Complex.I * -(y : ℂ))).re + Complex.I * (Complex.I * -(y : ℂ)).im =
      ((0 : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) := by simp

/-! ### 1. Electromagnetism.curl3DC Bridges and Curl-Free Imaginary Parts -/

/-- Bridge between `Electromagnetism.curl3DC` on real-valued fields and
`VectorCalculus3D.curl3D`. -/
theorem curl3DC_realToComplexVec_eq_vecCurl (w : ParamVec → ParamVec) (R : ParamVec) :
    Electromagnetism.curl3DC
        (fun x ↦ Electromagnetism.realToComplexVec (WithLp.ofLp (w (WithLp.toLp 2 x))))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec
        (WithLp.ofLp (VectorCalculus3D.curl3D w R)) := by
  let e : Electromagnetism.Vec3R ≃L[ℝ] ParamVec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hestd : ∀ i : Fin 3, e (Electromagnetism.stdBasisR i) = EuclideanSpace.single i 1 :=
    fun i ↦ by ext j; simp [e, Electromagnetism.stdBasisR_apply, PiLp.single_apply, eq_comm]
  have hpartial : ∀ (f : ParamVec → ℝ) (i : Fin 3),
      Electromagnetism.partialDerivC i (fun x ↦ (f (WithLp.toLp 2 x) : ℂ)) (WithLp.ofLp R) =
        ((fderiv ℝ f R (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    intro f i; rw [Electromagnetism.partialDerivC_apply]
    have hcomp : fderiv ℝ (fun x : Electromagnetism.Vec3R ↦ f (e x)) (WithLp.ofLp R) =
        (fderiv ℝ f R).comp e.toContinuousLinearMap :=
      e.comp_right_fderiv (f := f) (x := WithLp.ofLp R)
    by_cases hd : DifferentiableAt ℝ (fun x : Electromagnetism.Vec3R ↦ f (e x)) (WithLp.ofLp R)
    · have hc := Complex.ofRealCLM.hasFDerivAt.comp (WithLp.ofLp R) hd.hasFDerivAt
      have heq : (fun x : Electromagnetism.Vec3R ↦ (f (WithLp.toLp 2 x) : ℂ)) =
          Complex.ofRealCLM ∘ fun x ↦ f (e x) := rfl
      rw [heq, hc.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, hcomp,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hestd]
    · have hnd : ¬ DifferentiableAt ℝ
          (fun x : Electromagnetism.Vec3R ↦ (f (e x) : ℂ)) (WithLp.ofLp R) := fun hc ↦ hd <| by
        rw [show (fun x ↦ f (e x)) = fun x ↦ Complex.reCLM ((f (e x) : ℂ)) from
          funext fun x ↦ by simp]
        exact Complex.reCLM.differentiableAt.comp (WithLp.ofLp R) hc
      have h2 := congrArg
        (fun L : Electromagnetism.Vec3R →L[ℝ] ℝ ↦ L (Electromagnetism.stdBasisR i))
        ((fderiv_zero_of_not_differentiableAt hd).symm.trans hcomp)
      have heq : (fun x : Electromagnetism.Vec3R ↦ (f (WithLp.toLp 2 x) : ℂ)) =
          fun x ↦ (f (e x) : ℂ) := rfl
      rw [heq, fderiv_zero_of_not_differentiableAt hnd, zero_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hestd,
        zero_apply] at h2
      rw [← h2, Complex.ofReal_zero]
  ext m; revert m; refine fin3_cases ?_ ?_ ?_
  · rw [Electromagnetism.curl3DC_apply_zero, Electromagnetism.realToComplexVec_apply,
      curl3D_apply_zero, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def]
    simp only [Electromagnetism.realToComplexVec_apply]
    rw [hpartial (fun y ↦ w y 2) 1, hpartial (fun y ↦ w y 1) 2, Complex.ofReal_sub]
  · rw [Electromagnetism.curl3DC_apply_one, Electromagnetism.realToComplexVec_apply,
      curl3D_apply_one, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def]
    simp only [Electromagnetism.realToComplexVec_apply]
    rw [hpartial (fun y ↦ w y 0) 2, hpartial (fun y ↦ w y 2) 0, Complex.ofReal_sub]
  · rw [Electromagnetism.curl3DC_apply_two, Electromagnetism.realToComplexVec_apply,
      curl3D_apply_two, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def]
    simp only [Electromagnetism.realToComplexVec_apply]
    rw [hpartial (fun y ↦ w y 1) 0, hpartial (fun y ↦ w y 0) 1, Complex.ofReal_sub]

private lemma curl3DC_of_vecCurl_eq_zero {w : ParamVec → ParamVec} {R : ParamVec}
    (h : VectorCalculus3D.curl3D w R = 0) :
    Electromagnetism.curl3DC (fun x k ↦ (w (WithLp.toLp 2 x) k : ℂ)) (WithLp.ofLp R) = 0 := by
  have heq : (fun (x : Electromagnetism.Vec3R) (k : Fin 3) ↦ (w (WithLp.toLp 2 x) k : ℂ)) =
      fun x ↦ Electromagnetism.realToComplexVec (WithLp.ofLp (w (WithLp.toLp 2 x))) := rfl
  rw [heq, curl3DC_realToComplexVec_eq_vecCurl w R, h]; simp

/-- `Electromagnetism.curl3DC` version of the vanishing curl of the imaginary part of
`complexBerryConn`. -/
theorem curl3DC_complexBerryConn_im_eq_zero {V : ParamVec → Spinor} {R : ParamVec}
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0) :
    Electromagnetism.curl3DC
        (fun x k ↦ ((complexBerryConn V (WithLp.toLp 2 x) (EuclideanSpace.single k 1)).im : ℂ))
        (WithLp.ofLp R) = 0 :=
  curl3DC_of_vecCurl_eq_zero (vecCurl_complexBerryConn_im_eq_zero hV hVne)

/-- `Electromagnetism.curl3DC` of the imaginary part of `complexBerryConnPosComp` vanishes off
`diracStringPos`. -/
theorem curl3DC_complexBerryConnPosComp_im_eq_zero {R : ParamVec} (hR : R ∉ diracStringPos) :
    Electromagnetism.curl3DC
        (fun x k ↦ ((complexBerryConnPosComp (WithLp.toLp 2 x) k).im : ℂ))
        (WithLp.ofLp R) = 0 :=
  curl3DC_of_vecCurl_eq_zero (vecCurl_complexBerryConnPosComp_im_eq_zero hR)

/-- `Electromagnetism.curl3DC` of the imaginary part of `complexBerryConnNegComp` vanishes off
`diracStringNeg`. -/
theorem curl3DC_complexBerryConnNegComp_im_eq_zero {R : ParamVec} (hR : R ∉ diracStringNeg) :
    Electromagnetism.curl3DC
        (fun x k ↦ ((complexBerryConnNegComp (WithLp.toLp 2 x) k).im : ℂ))
        (WithLp.ofLp R) = 0 :=
  curl3DC_of_vecCurl_eq_zero (vecCurl_complexBerryConnNegComp_im_eq_zero hR)

/-! ### 2. Smoothness and Berry Curvature of Real Berry Connections -/

private def denomSigned (s : ℝ) (y : ParamVec) : ℝ := 2 * ‖y‖ * (‖y‖ + s * y 2)

private def berryConnSigned (s : ℝ) (y : ParamVec) : ParamVec :=
  WithLp.toLp 2 ![y 1 / denomSigned s y, -y 0 / denomSigned s y, 0]

private lemma berryConnSigned_one : berryConnSigned 1 = berryConnPos := by
  funext y; ext k; fin_cases k <;> simp [berryConnSigned, denomSigned, berryConnPos_zero,
    berryConnPos_one, berryConnPos_two]

private lemma berryConnSigned_neg_one : berryConnSigned (-1) = berryConnNeg := by
  funext y; ext k; fin_cases k <;> simp [berryConnSigned, denomSigned, berryConnNeg_zero,
    berryConnNeg_one, berryConnNeg_two, sub_eq_add_neg]

private lemma hasFDerivAt_inv_denomSigned {s : ℝ} {R : ParamVec} (hR : R ≠ 0)
    (hz : ‖R‖ + s * R 2 ≠ 0) :
    ∃ D : ParamVec →L[ℝ] ℝ, HasFDerivAt (fun y ↦ (denomSigned s y)⁻¹) D R ∧
      ∀ k : Fin 3, D (EuclideanSpace.single k 1) =
        -((2 * (R k / ‖R‖) * (‖R‖ + s * R 2) +
            2 * ‖R‖ * (R k / ‖R‖ + s * if (2 : Fin 3) = k then 1 else 0)) /
          denomSigned s R ^ 2) := by
  have hdne : denomSigned s R ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hR)) hz
  have hnorm_d := TauCeti.hasFDerivAt_norm_of_ne hR
  have hprod : HasFDerivAt (denomSigned s)
      ((2 * ‖R‖) • (‖R‖⁻¹ • innerSL ℝ R + s • (EuclideanSpace.proj 2 : ParamVec →L[ℝ] ℝ)) +
        (‖R‖ + s * R 2) • ((2 : ℝ) • (‖R‖⁻¹ • innerSL ℝ R))) R :=
    (hnorm_d.const_mul 2).mul (hnorm_d.add ((hasFDerivAt_coord 2 R).const_mul s))
  refine ⟨_, (hasDerivAt_inv hdne).comp_hasFDerivAt R hprod, fun k ↦ ?_⟩
  simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, proj_single]; ring

private lemma contDiffAt_berryConnSigned {s : ℝ} {n : WithTop ℕ∞} {R : ParamVec} (hR : R ≠ 0)
    (hz : ‖R‖ + s * R 2 ≠ 0) : ContDiffAt ℝ n (berryConnSigned s) R := by
  have hdne : denomSigned s R ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hR)) hz
  have hc2 : ContDiffAt ℝ n (fun y : ParamVec ↦ y 2) R :=
    (EuclideanSpace.proj 2 : ParamVec →L[ℝ] ℝ).contDiff.contDiffAt
  have hden : ContDiffAt ℝ n (denomSigned s) R :=
    (contDiffAt_const.mul (contDiffAt_norm ℝ hR)).mul
      ((contDiffAt_norm ℝ hR).add (contDiffAt_const.mul hc2))
  have hinv : ContDiffAt ℝ n (fun y ↦ (denomSigned s y)⁻¹) R := hden.inv hdne
  let eSymm : (Fin 3 → ℝ) →L[ℝ] ParamVec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  change ContDiffAt ℝ n (fun y ↦ eSymm (fun j ↦ berryConnSigned s y j)) R
  refine eSymm.contDiff.contDiffAt.comp R (contDiffAt_pi.mpr fun j ↦ ?_)
  fin_cases j <;> dsimp
  · rw [show (fun y ↦ berryConnSigned s y 0) = fun y ↦ y 1 * (denomSigned s y)⁻¹ from
      funext fun y ↦ by simp [berryConnSigned, div_eq_mul_inv]]
    exact (EuclideanSpace.proj 1 : ParamVec →L[ℝ] ℝ).contDiff.contDiffAt.mul hinv
  · rw [show (fun y ↦ berryConnSigned s y 1) = fun y ↦ (-y 0) * (denomSigned s y)⁻¹ from
      funext fun y ↦ by simp [berryConnSigned, div_eq_mul_inv]]
    exact (EuclideanSpace.proj 0 : ParamVec →L[ℝ] ℝ).contDiff.contDiffAt.neg.mul hinv
  · rw [show (fun y ↦ berryConnSigned s y 2) = fun _ ↦ 0 from
      funext fun y ↦ by simp [berryConnSigned]]
    exact contDiffAt_const

private lemma differentiableAt_berryConnSigned {s : ℝ} {R : ParamVec} (hR : R ≠ 0)
    (hz : ‖R‖ + s * R 2 ≠ 0) : DifferentiableAt ℝ (berryConnSigned s) R :=
  (contDiffAt_berryConnSigned (n := 1) hR hz).differentiableAt one_ne_zero

/-- Smoothness of `berryConnPos` away from `diracStringPos`. -/
theorem contDiffAt_berryConnPos {n : WithTop ℕ∞} {R : ParamVec} (hR : R ∉ diracStringPos) :
    ContDiffAt ℝ n berryConnPos R := by
  rw [← berryConnSigned_one]
  exact contDiffAt_berryConnSigned (s := 1) (not_mem_diracStringPos_ne_zero hR)
    (by simpa only [one_mul] using (paramRadius_add_z_pos_norm hR).ne')

/-- Smoothness of `berryConnPos` on `diracStringPosᶜ`. -/
theorem contDiffOn_berryConnPos {n : WithTop ℕ∞} :
    ContDiffOn ℝ n berryConnPos diracStringPosᶜ :=
  fun _ hR ↦ (contDiffAt_berryConnPos hR).contDiffWithinAt

/-- Smoothness of `berryConnNeg` away from `diracStringNeg`. -/
theorem contDiffAt_berryConnNeg {n : WithTop ℕ∞} {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ContDiffAt ℝ n berryConnNeg R := by
  rw [← berryConnSigned_neg_one]
  exact contDiffAt_berryConnSigned (s := -1) (not_mem_diracStringNeg_ne_zero hR)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using (paramRadius_sub_z_pos_norm hR).ne')

/-- Smoothness of `berryConnNeg` on `diracStringNegᶜ`. -/
theorem contDiffOn_berryConnNeg {n : WithTop ℕ∞} :
    ContDiffOn ℝ n berryConnNeg diracStringNegᶜ :=
  fun _ hR ↦ (contDiffAt_berryConnNeg hR).contDiffWithinAt

private lemma vecCurl_berryConnSigned {s : ℝ} (hs : s ^ 2 = 1) {R : ParamVec} (hR : R ≠ 0)
    (hz : ‖R‖ + s * R 2 ≠ 0) :
    VectorCalculus3D.curl3D (berryConnSigned s) R = monopoleField (-s / 2) R := by
  have hr : ‖R‖ ≠ 0 := norm_ne_zero_iff.mpr hR
  have hz' : ‖R‖ + R 2 * s ≠ 0 := by simpa only [mul_comm] using hz
  obtain ⟨D, hinv, hD⟩ := hasFDerivAt_inv_denomSigned (s := s) hR hz
  have h0 : ∀ k : Fin 3, fderiv ℝ (fun y ↦ berryConnSigned s y 0) R (EuclideanSpace.single k 1) =
      (if (1 : Fin 3) = k then 1 else 0) * (denomSigned s R)⁻¹ +
        R 1 * D (EuclideanSpace.single k 1) := fun k ↦ by
    rw [show (fun y ↦ berryConnSigned s y 0) = (fun y ↦ y 1) * fun y ↦ (denomSigned s y)⁻¹ from
        funext fun y ↦ by simp [berryConnSigned, div_eq_mul_inv],
      ((hasFDerivAt_coord 1 R).mul hinv).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, proj_single]; ring
  have h1 : ∀ k : Fin 3, fderiv ℝ (fun y ↦ berryConnSigned s y 1) R (EuclideanSpace.single k 1) =
      -(if (0 : Fin 3) = k then 1 else 0) * (denomSigned s R)⁻¹ -
        R 0 * D (EuclideanSpace.single k 1) := fun k ↦ by
    rw [show (fun y ↦ berryConnSigned s y 1) = -((fun y ↦ y 0) * fun y ↦ (denomSigned s y)⁻¹) from
        funext fun y ↦ by simp [berryConnSigned, div_eq_mul_inv],
      ((hasFDerivAt_coord 0 R).mul hinv).neg.fderiv]
    simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, proj_single]; ring
  have h2 : ∀ k : Fin 3,
      fderiv ℝ (fun y ↦ berryConnSigned s y 2) R (EuclideanSpace.single k 1) = 0 := fun k ↦ by
    rw [show (fun y ↦ berryConnSigned s y 2) = fun _ ↦ 0 from
      funext fun y ↦ by simp [berryConnSigned]]; simp
  have hR01 : R 1 ^ 2 = ‖R‖ ^ 2 - R 2 ^ 2 - R 0 ^ 2 := by linarith [coord_sq_add_sq_eq (R := R)]
  ext m; revert m; refine fin3_cases ?_ ?_ ?_
  · rw [curl3D_apply_zero, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def, monopoleField_apply, h2 1, h1 2, hD 2]
    norm_num [denomSigned]; field_simp [hr, hz, hz']
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  · rw [curl3D_apply_one, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def, monopoleField_apply, h0 2, h2 0, hD 2]
    norm_num [denomSigned]; field_simp [hr, hz, hz']
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring
  · rw [curl3D_apply_two, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def, monopoleField_apply, h1 0, h0 1, hD 0, hD 1]
    norm_num [denomSigned]; field_simp [hr, hz, hz']; rw [hR01]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

lemma differentiableAt_berryConnPos {R : ParamVec} (hR : R ∉ diracStringPos) :
    DifferentiableAt ℝ berryConnPos R := by
  rw [← berryConnSigned_one]
  exact differentiableAt_berryConnSigned (s := 1) (not_mem_diracStringPos_ne_zero hR)
    (by simpa only [one_mul] using (paramRadius_add_z_pos_norm hR).ne')

lemma differentiableAt_berryConnNeg {R : ParamVec} (hR : R ∉ diracStringNeg) :
    DifferentiableAt ℝ berryConnNeg R := by
  rw [← berryConnSigned_neg_one]
  exact differentiableAt_berryConnSigned (s := -1) (not_mem_diracStringNeg_ne_zero hR)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using (paramRadius_sub_z_pos_norm hR).ne')

/-- The curl of the upper-branch Berry connection `berryConnPos` equals the Dirac monopole
magnetic field `monopoleField (-1 / 2)` away from `diracStringPos`. -/
theorem vecCurl_berryConnPos {R : ParamVec} (hR : R ∉ diracStringPos) :
    VectorCalculus3D.curl3D berryConnPos R = monopoleField (-1 / 2) R := by
  rw [← berryConnSigned_one]
  exact vecCurl_berryConnSigned (s := 1) (by norm_num) (not_mem_diracStringPos_ne_zero hR)
    (by simpa only [one_mul] using (paramRadius_add_z_pos_norm hR).ne')

/-- The curl of the lower-branch Berry connection `berryConnNeg` equals the Dirac monopole
magnetic field `monopoleField (1 / 2)` away from `diracStringNeg`. -/
theorem vecCurl_berryConnNeg {R : ParamVec} (hR : R ∉ diracStringNeg) :
    VectorCalculus3D.curl3D berryConnNeg R = monopoleField (1 / 2) R := by
  rw [← berryConnSigned_neg_one]
  simpa only [neg_neg] using vecCurl_berryConnSigned (s := -1) (by norm_num)
    (not_mem_diracStringNeg_ne_zero hR)
    (by simpa only [neg_one_mul, ← sub_eq_add_neg] using (paramRadius_sub_z_pos_norm hR).ne')

/-- `Electromagnetism.curl3DC` version of `vecCurl_berryConnPos`. -/
theorem curl3DC_berryConnPos {R : ParamVec} (hR : R ∉ diracStringPos) :
    Electromagnetism.curl3DC
        (fun x ↦ Electromagnetism.realToComplexVec (WithLp.ofLp (berryConnPos (WithLp.toLp 2 x))))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField (-1 / 2) R)) := by
  rw [curl3DC_realToComplexVec_eq_vecCurl, vecCurl_berryConnPos hR]

/-- `Electromagnetism.curl3DC` version of `vecCurl_berryConnNeg`. -/
theorem curl3DC_berryConnNeg {R : ParamVec} (hR : R ∉ diracStringNeg) :
    Electromagnetism.curl3DC
        (fun x ↦ Electromagnetism.realToComplexVec (WithLp.ofLp (berryConnNeg (WithLp.toLp 2 x))))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField (1 / 2) R)) := by
  rw [curl3DC_realToComplexVec_eq_vecCurl, vecCurl_berryConnNeg hR]

private lemma differentiableAt_complexBerryConn_im {V : ParamVec → Spinor} {R : ParamVec}
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ (complexBerryConn V y (EuclideanSpace.single k 1)).im) R := by
  have hfd_log : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ Real.log ‖V z‖) y (EuclideanSpace.single k 1)) R :=
    (((contDiffAt_log_norm_spinor hV hVne).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  refine hfd_log.congr_of_eventuallyEq ?_
  filter_upwards [hV.eventually (by simp), hV.continuousAt.eventually_ne hVne] with y hy hyne
  exact complexBerryConn_im_eq_fderiv_log_norm (hy.differentiableAt (by simp)) hyne _

private lemma curl3DC_complex_split_eq_monopole
    {V : ParamVec → Spinor} {f : ParamVec → Fin 3 → ℂ} {reV : ParamVec → ParamVec}
    {S : Set ParamVec} {μ : ℝ} {R : ParamVec} (hR : R ∉ S) (hS : IsClosed S)
    (hV_cd : ContDiffAt ℝ 2 V R) (hV_ne : V R ≠ 0) (hre_d : DifferentiableAt ℝ reV R)
    (hre_curl : Electromagnetism.curl3DC
        (fun x ↦ Electromagnetism.realToComplexVec (WithLp.ofLp (reV (WithLp.toLp 2 x))))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField μ R)))
    (him_curl : Electromagnetism.curl3DC
        (fun x k ↦ ((f (WithLp.toLp 2 x) k).im : ℂ)) (WithLp.ofLp R) = 0)
    (hsplit : ∀ x, f x = fun k ↦ (reV x k : ℂ) + Complex.I * ((f x k).im : ℂ))
    (him_eq : ∀ x ∉ S, ∀ k : Fin 3,
      (f x k).im = (complexBerryConn V x (EuclideanSpace.single k 1)).im) :
    Electromagnetism.curl3DC (fun x ↦ f (WithLp.toLp 2 x)) (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField μ R)) := by
  let reF : Electromagnetism.Vec3R → Electromagnetism.Vec3C :=
    fun x ↦ Electromagnetism.realToComplexVec (WithLp.ofLp (reV (WithLp.toLp 2 x)))
  let imF : Electromagnetism.Vec3R → Electromagnetism.Vec3C :=
    fun x k ↦ ((f (WithLp.toLp 2 x) k).im : ℂ)
  have he : DifferentiableAt ℝ
      (fun x : Electromagnetism.Vec3R ↦ WithLp.toLp 2 x : Electromagnetism.Vec3R → ParamVec)
      (WithLp.ofLp R) := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiableAt
  have hreF_d : DifferentiableAt ℝ reF (WithLp.ofLp R) := by
    have hre_comp := hre_d.comp (WithLp.ofLp R) he
    rw [show reF = fun x k ↦ ((reV (WithLp.toLp 2 x) k : ℝ) : ℂ) from funext fun x ↦ funext fun k ↦
      by dsimp only [reF]; rw [Electromagnetism.realToComplexVec_apply], differentiableAt_pi]
    exact fun k ↦ Complex.ofRealCLM.differentiableAt.comp (WithLp.ofLp R)
      ((EuclideanSpace.proj k : ParamVec →L[ℝ] ℝ).differentiableAt.comp (WithLp.ofLp R) hre_comp)
  have himF_d : DifferentiableAt ℝ imF (WithLp.ofLp R) := by
    have him_ev : ∀ᶠ x in 𝓝 (WithLp.ofLp R), imF x = fun k ↦
        ((complexBerryConn V (WithLp.toLp 2 x) (EuclideanSpace.single k 1)).im : ℂ) := by
      have hopen : ∀ᶠ x in 𝓝 (WithLp.ofLp R), WithLp.toLp 2 x ∉ S :=
        (hS.isOpen_compl.preimage
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous).mem_nhds hR
      filter_upwards [hopen] with x hx; ext k; exact congrArg Complex.ofReal (him_eq _ hx k)
    refine DifferentiableAt.congr_of_eventuallyEq ?_ him_ev; rw [differentiableAt_pi]
    exact fun k ↦ (Complex.ofRealCLM.differentiableAt.comp R
      (differentiableAt_complexBerryConn_im hV_cd hV_ne k)).comp (WithLp.ofLp R) he
  have hfun : (fun x ↦ f (WithLp.toLp 2 x)) = fun x ↦ reF x + (Complex.I • imF) x := by
    funext x k; exact hsplit (WithLp.toLp 2 x) ▸ rfl
  rw [hfun, Electromagnetism.curl3DC_add hreF_d (himF_d.const_smul Complex.I)]
  change Electromagnetism.curl3DC reF _ + Electromagnetism.curl3DC (fun y ↦ Complex.I • imF y) _ = _
  rw [Electromagnetism.curl3DC_smul Complex.I himF_d, hre_curl, him_curl, smul_zero, add_zero]

/-- The full complex Berry connection `complexBerryConnPosComp` has `Electromagnetism.curl3DC`
equal to the real Dirac monopole magnetic field `monopoleField (-1 / 2)` off `diracStringPos`. -/
theorem curl3DC_complexBerryConnPosComp {R : ParamVec} (hR : R ∉ diracStringPos) :
    Electromagnetism.curl3DC (fun x ↦ complexBerryConnPosComp (WithLp.toLp 2 x))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField (-1 / 2) R)) := by
  refine curl3DC_complex_split_eq_monopole hR isClosed_diracStringPos
    (contDiffAt_eigenStatePos (not_mem_diracStringPos_ne_zero hR))
    (eigenStatePos_ne_zero_of_notMem hR) (differentiableAt_berryConnPos hR)
    (curl3DC_berryConnPos hR) (curl3DC_complexBerryConnPosComp_im_eq_zero hR) ?_ ?_
  · intro x; ext k; revert k; refine fin3_cases ?_ ?_ ?_
    · rw [complexBerryConnPosComp_zero, berryConnPos_zero, ofReal_add_I_im]
    · rw [complexBerryConnPosComp_one, berryConnPos_one, ofReal_add_I_im]
    · rw [complexBerryConnPosComp_two, berryConnPos_two, I_mul_ofReal_im, Complex.ofReal_zero,
        zero_add]
  · intro x hx k; simp only [complexBerryConn_eigenStatePos_eq hx k]

/-- The full complex Berry connection `complexBerryConnNegComp` has `Electromagnetism.curl3DC`
equal to the real Dirac monopole magnetic field `monopoleField (1 / 2)` off `diracStringNeg`. -/
theorem curl3DC_complexBerryConnNegComp {R : ParamVec} (hR : R ∉ diracStringNeg) :
    Electromagnetism.curl3DC (fun x ↦ complexBerryConnNegComp (WithLp.toLp 2 x))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField (1 / 2) R)) := by
  refine curl3DC_complex_split_eq_monopole hR isClosed_diracStringNeg
    (contDiffAt_eigenStateNeg (not_mem_diracStringNeg_ne_zero hR))
    (eigenStateNeg_ne_zero_of_notMem hR) (differentiableAt_berryConnNeg hR)
    (curl3DC_berryConnNeg hR) (curl3DC_complexBerryConnNegComp_im_eq_zero hR) ?_ ?_
  · intro x; ext k; revert k; refine fin3_cases ?_ ?_ ?_
    · rw [complexBerryConnNegComp_zero, berryConnNeg_zero, ofReal_add_I_im]
    · rw [complexBerryConnNegComp_one, berryConnNeg_one, ofReal_add_I_im]
    · rw [complexBerryConnNegComp_two, berryConnNeg_two, ← Complex.ofReal_neg, I_mul_ofReal_im,
        Complex.ofReal_zero, zero_add]
  · intro x hx k; simp only [complexBerryConn_eigenStateNeg_eq hx k]

/-! ### 3. Non-Integrability of Berry Connections -/

private lemma not_exists_c2_potential_on_compl {A : ParamVec → ParamVec} {S : Set ParamVec}
    {R₀ : ParamVec} (hS : IsClosed S) (hR₀ : R₀ ∉ S)
    (hcurl : VectorCalculus3D.curl3D A R₀ ≠ 0) :
    ¬ ∃ γ : ParamVec → ℝ, ContDiffOn ℝ 2 γ {R | R ∉ S} ∧
      ∀ R ∉ S, ∀ k : Fin 3, fderiv ℝ γ R (EuclideanSpace.single k 1) = A R k := by
  rintro ⟨γ, hγ, hgrad⟩
  have hopen : IsOpen {R : ParamVec | R ∉ S} := hS.isOpen_compl
  have hcd : ContDiffAt ℝ 2 γ R₀ := hγ.contDiffAt (hopen.mem_nhds hR₀)
  have hev : (fun x ↦ WithLp.toLp 2 fun k ↦ fderiv ℝ γ x (EuclideanSpace.single k 1)) =ᶠ[𝓝 R₀]
      A := by
    filter_upwards [hopen.mem_nhds hR₀] with x hx
    ext k; exact hgrad x hx k
  have hzero := vecCurl_fderiv_eq_zero hcd
  rw [vecCurl_congr_nhds hev] at hzero
  exact hcurl hzero

private lemma unitX_monopoleField_ne_zero {μ : ℝ} (hμ : μ ≠ 0) :
    monopoleField μ (WithLp.toLp 2 ![1, 0, 0]) ≠ 0 := by
  let R₀ : ParamVec := WithLp.toLp 2 ![1, 0, 0]
  have hne : R₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : ParamVec ↦ v 0) h; norm_num [R₀] at h0
  intro hz
  have h0 := congrArg (fun v : ParamVec ↦ v 0) hz
  rw [monopoleField_apply, PiLp.zero_apply, show R₀ 0 = 1 from rfl, mul_one, div_eq_zero_iff]
    at h0
  rcases h0 with h0 | hpow
  · exact hμ h0
  · exact pow_ne_zero 3 (norm_ne_zero_iff.mpr hne) hpow

/-- Non-integrability of `berryConnPos`: there is no $C^2$ scalar potential $\gamma_+$ on
$\mathbb{R}^3 \setminus \mathrm{diracStringPos}$ whose gradient equals `berryConnPos`. -/
theorem not_exists_c2_potential_berryConnPos :
    ¬ ∃ γ : ParamVec → ℝ, ContDiffOn ℝ 2 γ {R | R ∉ diracStringPos} ∧
      ∀ R ∉ diracStringPos, ∀ k : Fin 3,
        fderiv ℝ γ R (EuclideanSpace.single k 1) = berryConnPos R k := by
  let R₀ : ParamVec := WithLp.toLp 2 ![1, 0, 0]
  have hR₀ : R₀ ∉ diracStringPos := fun h ↦ by
    have h0 := (mem_diracStringPos_iff.mp h).1; norm_num [R₀] at h0
  refine not_exists_c2_potential_on_compl isClosed_diracStringPos hR₀ ?_
  rw [vecCurl_berryConnPos hR₀]; exact unitX_monopoleField_ne_zero (by norm_num)

/-- Non-integrability of `berryConnNeg`: there is no $C^2$ scalar potential $\gamma_-$ on
$\mathbb{R}^3 \setminus \mathrm{diracStringNeg}$ whose gradient equals `berryConnNeg`. -/
theorem not_exists_c2_potential_berryConnNeg :
    ¬ ∃ γ : ParamVec → ℝ, ContDiffOn ℝ 2 γ {R | R ∉ diracStringNeg} ∧
      ∀ R ∉ diracStringNeg, ∀ k : Fin 3,
        fderiv ℝ γ R (EuclideanSpace.single k 1) = berryConnNeg R k := by
  let R₀ : ParamVec := WithLp.toLp 2 ![1, 0, 0]
  have hR₀ : R₀ ∉ diracStringNeg := fun h ↦ by
    have h0 := (mem_diracStringNeg_iff.mp h).1; norm_num [R₀] at h0
  refine not_exists_c2_potential_on_compl isClosed_diracStringNeg hR₀ ?_
  rw [vecCurl_berryConnNeg hR₀]; exact unitX_monopoleField_ne_zero (by norm_num)

private lemma not_exists_c2_complex_potential_on_compl {V : ParamVec → Spinor}
    {A : ParamVec → ParamVec} {S : Set ParamVec} (hS : IsClosed S)
    (hre : ∀ R ∉ S, ∀ k : Fin 3,
      (complexBerryConn V R (EuclideanSpace.single k 1)).re = A R k)
    (hreal : ¬ ∃ γ : ParamVec → ℝ, ContDiffOn ℝ 2 γ {R | R ∉ S} ∧
      ∀ R ∉ S, ∀ k : Fin 3, fderiv ℝ γ R (EuclideanSpace.single k 1) = A R k) :
    ¬ ∃ γ : ParamVec → ℂ, ContDiffOn ℝ 2 γ {R | R ∉ S} ∧
      ∀ R ∉ S, ∀ k : Fin 3,
        fderiv ℝ γ R (EuclideanSpace.single k 1) =
          complexBerryConn V R (EuclideanSpace.single k 1) := by
  rintro ⟨γ, hγ, hgrad⟩
  refine hreal ⟨Complex.reCLM ∘ γ, Complex.reCLM.contDiff.comp_contDiffOn hγ, fun R hR k ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ γ R :=
    (hγ.contDiffAt (hS.isOpen_compl.mem_nhds hR)).differentiableAt (by simp)
  rw [fderiv_comp R Complex.reCLM.differentiableAt hdiff, ContinuousLinearMap.comp_apply,
    Complex.reCLM.fderiv, Complex.reCLM_apply, hgrad R hR k, hre R hR k]

/-- Complex non-integrability of `complexBerryConn eigenStatePos`: there is no $C^2$ complex
potential $\gamma_+ : \mathbb{R}^3 \to \mathbb{C}$ on
$\mathbb{R}^3 \setminus \mathrm{diracStringPos}$ whose gradient equals
`complexBerryConn eigenStatePos`. -/
theorem not_exists_c2_complex_potential_eigenStatePos :
    ¬ ∃ γ : ParamVec → ℂ, ContDiffOn ℝ 2 γ {R | R ∉ diracStringPos} ∧
      ∀ R ∉ diracStringPos, ∀ k : Fin 3,
        fderiv ℝ γ R (EuclideanSpace.single k 1) =
          complexBerryConn eigenStatePos R (EuclideanSpace.single k 1) :=
  not_exists_c2_complex_potential_on_compl isClosed_diracStringPos
    (fun _ hR k ↦ complexBerryConn_eigenStatePos_re hR k) not_exists_c2_potential_berryConnPos

/-- Complex non-integrability of `complexBerryConn eigenStateNeg`: there is no $C^2$ complex
potential $\gamma_- : \mathbb{R}^3 \to \mathbb{C}$ on
$\mathbb{R}^3 \setminus \mathrm{diracStringNeg}$ whose gradient equals
`complexBerryConn eigenStateNeg`. -/
theorem not_exists_c2_complex_potential_eigenStateNeg :
    ¬ ∃ γ : ParamVec → ℂ, ContDiffOn ℝ 2 γ {R | R ∉ diracStringNeg} ∧
      ∀ R ∉ diracStringNeg, ∀ k : Fin 3,
        fderiv ℝ γ R (EuclideanSpace.single k 1) =
          complexBerryConn eigenStateNeg R (EuclideanSpace.single k 1) :=
  not_exists_c2_complex_potential_on_compl isClosed_diracStringNeg
    (fun _ hR k ↦ complexBerryConn_eigenStateNeg_re hR k) not_exists_c2_potential_berryConnNeg

/-! ### 4. Gauge Freedom via Alternative Upper-Branch Eigenstate -/

/-- Alternative physical real Berry connection derived from `altEigenStatePos`, whose Dirac
string lies on the positive $Z$-axis `diracStringNeg`. -/
def berryConnPosAlt (R : ParamVec) : ParamVec :=
  WithLp.toLp 2 fun k ↦ (complexBerryConn altEigenStatePos R (EuclideanSpace.single k 1)).re

lemma berryConnPosAlt_def (R : ParamVec) :
    berryConnPosAlt R =
      WithLp.toLp 2 fun k ↦ (complexBerryConn altEigenStatePos R (EuclideanSpace.single k 1)).re :=
  (rfl)

@[simp, grind =] lemma berryConnPosAlt_apply (R : ParamVec) (k : Fin 3) :
    berryConnPosAlt R k = (complexBerryConn altEigenStatePos R (EuclideanSpace.single k 1)).re :=
  (rfl)

private lemma complexBerryConn_altEigenStatePos_aux {R : ParamVec} (hrpos : 0 < ‖R‖)
    (hzpos : 0 < ‖R‖ - R 2) (k : Fin 3) :
    Complex.I *
        ((((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 0 +
            (if (1 : Fin 3) = k then 1 else 0) * R 1 +
            (R k / ‖R‖ - if (2 : Fin 3) = k then 1 else 0) * (‖R‖ - R 2) : ℝ) : ℂ) +
          (((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 1 -
            (if (1 : Fin 3) = k then 1 else 0) * R 0 : ℝ) : ℂ) * Complex.I) /
        ((2 * ‖R‖ * (‖R‖ - R 2) : ℝ) : ℂ) =
      (-complexBerryConnNegComp R k).re + Complex.I * (complexBerryConnNegComp R k).im := by
  have hd : 2 * ‖R‖ * (‖R‖ - R 2) ≠ 0 := by positivity
  revert k; refine fin3_cases ?_ ?_ ?_
  · rw [complexBerryConnNegComp_zero, neg_re_add_I_im]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num; field_simp [hd]) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; ring
  · rw [complexBerryConnNegComp_one, neg_re_add_I_im]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num; field_simp [hd]) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; ring
  · rw [complexBerryConnNegComp_two, neg_re_add_I_im_neg_zero]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; ring

/-- Explicit complex Berry connection components of `altEigenStatePos` off `diracStringNeg`. -/
theorem complexBerryConn_altEigenStatePos_eq {R : ParamVec} (hR : R ∉ diracStringNeg)
    (k : Fin 3) :
    complexBerryConn altEigenStatePos R (EuclideanSpace.single k 1) =
      (-complexBerryConnNegComp R k).re + Complex.I * (complexBerryConnNegComp R k).im := by
  have hne := not_mem_diracStringNeg_ne_zero hR
  have hrpos : 0 < ‖R‖ := norm_pos_iff.mpr hne
  have hzpos := paramRadius_sub_z_pos_norm hR
  rw [complexBerryConn_apply, altEigenStatePos_norm_sq_eq, fderiv_altEigenStatePos_apply hne,
    PiLp.inner_apply, Fin.sum_univ_two, altEigenStatePos_zero, altEigenStatePos_one,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, map_sub, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Matrix.cons_val_zero, Matrix.cons_val_one, single_apply]
  rw [show ((↑(if (0 : Fin 3) = k then (1 : ℝ) else 0) -
        ↑(if (1 : Fin 3) = k then (1 : ℝ) else 0) * Complex.I) *
        (↑(R 0) - ↑(R 1) * -Complex.I) +
      ↑(R k / ‖R‖ - if (2 : Fin 3) = k then (1 : ℝ) else 0) * ↑(‖R‖ - R 2)) =
      (((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 0 +
        (if (1 : Fin 3) = k then 1 else 0) * R 1 +
        (R k / ‖R‖ - if (2 : Fin 3) = k then 1 else 0) * (‖R‖ - R 2) : ℝ) : ℂ) +
      (((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 1 -
        (if (1 : Fin 3) = k then 1 else 0) * R 0 : ℝ) : ℂ) * Complex.I by
    apply Complex.ext <;> simp; ring]
  exact complexBerryConn_altEigenStatePos_aux hrpos hzpos k

private lemma complex_ofReal_add_I_re (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp

/-- Off `diracStringNeg`, `berryConnPosAlt` satisfies the explicit formula
$(-Y / (2 R (R - Z)),\, X / (2 R (R - Z)),\, 0)$ and equals `-berryConnNeg`. -/
theorem berryConnPosAlt_eq_neg_berryConnNeg {R : ParamVec} (hR : R ∉ diracStringNeg) :
    berryConnPosAlt R = -berryConnNeg R := by
  ext k; rw [berryConnPosAlt_apply, PiLp.neg_apply, complexBerryConn_altEigenStatePos_eq hR k]
  revert k; refine fin3_cases ?_ ?_ ?_
  · rw [complexBerryConnNegComp_zero, neg_re_add_I_im, complex_ofReal_add_I_re, berryConnNeg_zero]
  · rw [complexBerryConnNegComp_one, neg_re_add_I_im, complex_ofReal_add_I_re, berryConnNeg_one]
  · rw [complexBerryConnNegComp_two, neg_re_add_I_im_neg_zero, complex_ofReal_add_I_re,
      berryConnNeg_two, neg_zero]

/-- Explicit coordinate formula for `berryConnPosAlt` off `diracStringNeg`. -/
theorem berryConnPosAlt_eq_explicit {R : ParamVec} (hR : R ∉ diracStringNeg) :
    berryConnPosAlt R =
      WithLp.toLp 2 ![-R 1 / (2 * ‖R‖ * (‖R‖ - R 2)), R 0 / (2 * ‖R‖ * (‖R‖ - R 2)), 0] := by
  rw [berryConnPosAlt_eq_neg_berryConnNeg hR]
  ext k; fin_cases k <;> simp [berryConnNeg_zero, berryConnNeg_one, berryConnNeg_two, neg_div]

/-- Smoothness of `berryConnPosAlt` away from `diracStringNeg`. -/
theorem contDiffAt_berryConnPosAlt {n : WithTop ℕ∞} {R : ParamVec} (hR : R ∉ diracStringNeg) :
    ContDiffAt ℝ n berryConnPosAlt R := by
  have heq : berryConnPosAlt =ᶠ[𝓝 R] (-berryConnNeg) := by
    filter_upwards [isClosed_diracStringNeg.isOpen_compl.mem_nhds hR] with x hx
    exact berryConnPosAlt_eq_neg_berryConnNeg hx
  exact (contDiffAt_berryConnNeg hR).neg.congr_of_eventuallyEq heq

/-- Smoothness of `berryConnPosAlt` on `diracStringNegᶜ`. -/
theorem contDiffOn_berryConnPosAlt {n : WithTop ℕ∞} :
    ContDiffOn ℝ n berryConnPosAlt diracStringNegᶜ :=
  fun _ hR ↦ (contDiffAt_berryConnPosAlt hR).contDiffWithinAt

/-- Gauge relation between `altEigenStatePos` and `eigenStatePos` away from `diracStringPos`. -/
theorem altEigenStatePos_eq_smul_eigenStatePos {R : ParamVec} (hR : R ∉ diracStringPos) :
    altEigenStatePos R =
      (((R 0 : ℂ) - (R 1 : ℂ) * Complex.I) / ((R 2 + ‖R‖ : ℝ) : ℂ)) • eigenStatePos R := by
  have hz := paramRadius_add_z_pos_norm hR
  have hzc : ((R 2 + ‖R‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsq : R 0 ^ 2 + R 1 ^ 2 = ‖R‖ ^ 2 - R 2 ^ 2 := coord_sq_add_sq_eq
  ext i; revert i; refine fin2_cases ?_ ?_
  · rw [altEigenStatePos_zero, PiLp.smul_apply, smul_eq_mul, eigenStatePos_zero,
      div_mul_cancel₀ _ hzc]
  · rw [altEigenStatePos_one, PiLp.smul_apply, smul_eq_mul, eigenStatePos_one, div_mul_eq_mul_div]
    have hmul : ((R 0 : ℂ) - (R 1 : ℂ) * Complex.I) * ((R 0 : ℂ) + (R 1 : ℂ) * Complex.I) =
        ((R 0 ^ 2 + R 1 ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -(R 1 : ℂ) ^ 2 * Complex.I_sq
    rw [hmul, hsq]
    exact (congrArg Complex.ofReal (by field_simp [(by linarith : R 2 + ‖R‖ ≠ 0)]; ring)).trans
      (Complex.ofReal_div _ _)

/-- Off the $Z$-axis, `berryConnPosAlt` and `berryConnPos` differ by the pure azimuthal gauge
vector field $(-Y / (X^2 + Y^2),\, X / (X^2 + Y^2),\, 0)$. -/
theorem berryConnPosAlt_sub_berryConnPos {R : ParamVec} (hR : R ∉ zAxis) :
    berryConnPosAlt R - berryConnPos R =
      WithLp.toLp 2 ![-R 1 / (R 0 ^ 2 + R 1 ^ 2), R 0 / (R 0 ^ 2 + R 1 ^ 2), 0] := by
  have hpos := not_mem_zAxis_not_mem_diracStringPos hR
  have hneg := not_mem_zAxis_not_mem_diracStringNeg hR
  have hrpos : 0 < ‖R‖ := norm_pos_iff.mpr (not_mem_diracStringPos_ne_zero hpos)
  have hadd := paramRadius_add_z_pos_norm hpos
  have hsub := paramRadius_sub_z_pos_norm hneg
  have hsq : R 0 ^ 2 + R 1 ^ 2 = (‖R‖ + R 2) * (‖R‖ - R 2) := by
    calc R 0 ^ 2 + R 1 ^ 2 = ‖R‖ ^ 2 - R 2 ^ 2 := coord_sq_add_sq_eq
      _ = (‖R‖ + R 2) * (‖R‖ - R 2) := by ring
  rw [berryConnPosAlt_eq_explicit hneg]; ext k; revert k; refine fin3_cases ?_ ?_ ?_
  · change -R 1 / (2 * ‖R‖ * (‖R‖ - R 2)) - berryConnPos R 0 = -R 1 / (R 0 ^ 2 + R 1 ^ 2)
    rw [berryConnPos_zero, hsq]; field_simp [hrpos.ne', hadd.ne', hsub.ne']; ring
  · change R 0 / (2 * ‖R‖ * (‖R‖ - R 2)) - berryConnPos R 1 = R 0 / (R 0 ^ 2 + R 1 ^ 2)
    rw [berryConnPos_one, hsq]; field_simp [hrpos.ne', hadd.ne', hsub.ne']; ring
  · simp [berryConnPos_two]

/-- Off the $Z$-axis with $X \ne 0$, the gauge difference `berryConnPosAlt - berryConnPos` is
the gradient of $\arctan(Y / X)$. -/
theorem berryConnPosAlt_sub_berryConnPos_eq_fderiv_arctan {R : ParamVec} (hx : R 0 ≠ 0)
    (k : Fin 3) :
    (berryConnPosAlt R - berryConnPos R) k =
      fderiv ℝ (fun y : ParamVec ↦ Real.arctan (y 1 / y 0)) R (EuclideanSpace.single k 1) := by
  rw [berryConnPosAlt_sub_berryConnPos (fun h ↦ hx (mem_zAxis_iff.mp h).1)]
  have hdiv : HasFDerivAt (fun y : ParamVec ↦ y 1 / y 0)
      (R 1 • (-(R 0 ^ 2)⁻¹ • (EuclideanSpace.proj 0 : ParamVec →L[ℝ] ℝ)) +
        (R 0)⁻¹ • (EuclideanSpace.proj 1 : ParamVec →L[ℝ] ℝ)) R := by
    rw [show (fun y : ParamVec ↦ y 1 / y 0) = fun y ↦ y 1 * (y 0)⁻¹ from
      funext fun y ↦ div_eq_mul_inv (y 1) (y 0)]
    exact (hasFDerivAt_coord 1 R).mul
      ((hasDerivAt_inv hx).comp_hasFDerivAt R (hasFDerivAt_coord 0 R))
  have harc := (Real.hasDerivAt_arctan (R 1 / R 0)).comp_hasFDerivAt R hdiv
  rw [show (fun y : ParamVec ↦ Real.arctan (y 1 / y 0)) =
      Real.arctan ∘ fun y : ParamVec ↦ y 1 / y 0 from rfl, harc.fderiv]
  simp only [smul_apply, add_apply, smul_eq_mul, proj_single]
  have hden2 : R 0 ^ 2 + R 1 ^ 2 ≠ 0 := by positivity
  have hinv_den : (1 + (R 1 / R 0) ^ 2)⁻¹ = R 0 ^ 2 / (R 0 ^ 2 + R 1 ^ 2) := by
    field_simp [hx, hden2]
  revert k; refine fin3_cases ?_ ?_ ?_
  · change -R 1 / (R 0 ^ 2 + R 1 ^ 2) = _; norm_num [hinv_den]
    field_simp [pow_ne_zero 2 hx, hden2]
  · change R 0 / (R 0 ^ 2 + R 1 ^ 2) = _; norm_num [hinv_den]
    field_simp [hx, hden2]
  · change (0 : ℝ) = _; norm_num

private lemma vecCurl_neg (A : ParamVec → ParamVec) (R : ParamVec) :
    VectorCalculus3D.curl3D (-A) R = -VectorCalculus3D.curl3D A R := by
  ext m; revert m; refine fin3_cases ?_ ?_ ?_
  · rw [curl3D_apply_zero, PiLp.neg_apply, curl3D_apply_zero, partialDeriv3D_apply,
      partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def]
    change fderiv ℝ (-(fun y ↦ A y 2)) R _ - fderiv ℝ (-(fun y ↦ A y 1)) R _ = _
    rw [fderiv_neg, fderiv_neg]; simp only [neg_apply]; ring
  · rw [curl3D_apply_one, PiLp.neg_apply, curl3D_apply_one, partialDeriv3D_apply,
      partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def]
    change fderiv ℝ (-(fun y ↦ A y 0)) R _ - fderiv ℝ (-(fun y ↦ A y 2)) R _ = _
    rw [fderiv_neg, fderiv_neg]; simp only [neg_apply]; ring
  · rw [curl3D_apply_two, PiLp.neg_apply, curl3D_apply_two, partialDeriv3D_apply,
      partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def,
      basisVec3D_def]
    change fderiv ℝ (-(fun y ↦ A y 1)) R _ - fderiv ℝ (-(fun y ↦ A y 0)) R _ = _
    rw [fderiv_neg, fderiv_neg]; simp only [neg_apply]; ring

/-- The curl of `berryConnPosAlt` equals `monopoleField (-1 / 2)` everywhere off `diracStringNeg`,
showing gauge invariance of the monopole Berry curvature under moving the Dirac string. -/
theorem vecCurl_berryConnPosAlt {R : ParamVec} (hR : R ∉ diracStringNeg) :
    VectorCalculus3D.curl3D berryConnPosAlt R = monopoleField (-1 / 2) R := by
  have heq : berryConnPosAlt =ᶠ[𝓝 R] (-berryConnNeg) := by
    filter_upwards [isClosed_diracStringNeg.isOpen_compl.mem_nhds hR] with x hx
    exact berryConnPosAlt_eq_neg_berryConnNeg hx
  rw [vecCurl_congr_nhds heq, vecCurl_neg, vecCurl_berryConnNeg hR]
  ext m; simp [monopoleField_apply, neg_div]

/-- `Electromagnetism.curl3DC` version of `vecCurl_berryConnPosAlt`. -/
theorem curl3DC_berryConnPosAlt {R : ParamVec} (hR : R ∉ diracStringNeg) :
    Electromagnetism.curl3DC
        (fun x ↦ Electromagnetism.realToComplexVec
          (WithLp.ofLp (berryConnPosAlt (WithLp.toLp 2 x))))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField (-1 / 2) R)) := by
  rw [curl3DC_realToComplexVec_eq_vecCurl, vecCurl_berryConnPosAlt hR]

/-! ### 5. Symmetric Gauge Freedom via Alternative Lower-Branch Eigenstate -/

private lemma complexBerryConn_altEigenStateNeg_aux {R : ParamVec} (hrpos : 0 < ‖R‖)
    (hzpos : 0 < ‖R‖ + R 2) (k : Fin 3) :
    Complex.I *
        ((((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 0 +
            (if (1 : Fin 3) = k then 1 else 0) * R 1 +
            (R k / ‖R‖ + if (2 : Fin 3) = k then 1 else 0) * (‖R‖ + R 2) : ℝ) : ℂ) +
          (((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 1 -
            (if (1 : Fin 3) = k then 1 else 0) * R 0 : ℝ) : ℂ) * Complex.I) /
        ((2 * ‖R‖ * (‖R‖ + R 2) : ℝ) : ℂ) =
      (-complexBerryConnPosComp R k).re + Complex.I * (complexBerryConnPosComp R k).im := by
  have hd : 2 * ‖R‖ * (‖R‖ + R 2) ≠ 0 := by positivity
  revert k; refine fin3_cases ?_ ?_ ?_
  · rw [complexBerryConnPosComp_zero, neg_re_add_I_im]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num; field_simp [hd]) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; ring
  · rw [complexBerryConnPosComp_one, neg_re_add_I_im]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num; field_simp [hd]) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; ring
  · rw [complexBerryConnPosComp_two]
    have htwo :
        (-(Complex.I * (((‖R‖ + R 2) ^ 2 / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ))).re +
          Complex.I *
            (Complex.I * (((‖R‖ + R 2) ^ 2 / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ)).im =
          ((0 : ℝ) : ℂ) +
            Complex.I * (((‖R‖ + R 2) ^ 2 / (2 * ‖R‖ ^ 2 * (‖R‖ + R 2)) : ℝ) : ℂ) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_mul, zero_add, neg_zero]
    rw [htwo]
    refine mul_I_div_eq_ofReal_add_I hd (by norm_num) ?_
    norm_num; field_simp [hd, hrpos.ne', hzpos.ne']; ring

/-- Explicit complex Berry connection components of `altEigenStateNeg` off `diracStringPos`. -/
theorem complexBerryConn_altEigenStateNeg_eq {R : ParamVec} (hR : R ∉ diracStringPos)
    (k : Fin 3) :
    complexBerryConn altEigenStateNeg R (EuclideanSpace.single k 1) =
      (-complexBerryConnPosComp R k).re + Complex.I * (complexBerryConnPosComp R k).im := by
  have hne := not_mem_diracStringPos_ne_zero hR
  have hrpos : 0 < ‖R‖ := norm_pos_iff.mpr hne
  have hzpos := paramRadius_add_z_pos_norm hR
  rw [complexBerryConn_apply, altEigenStateNeg_norm_sq_eq, fderiv_altEigenStateNeg_apply hne,
    PiLp.inner_apply, Fin.sum_univ_two, altEigenStateNeg_zero, altEigenStateNeg_one,
    EuclideanSpace.inner_single_right]
  simp only [RCLike.inner_apply, conj_trivial, one_mul, map_add, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Matrix.cons_val_zero, Matrix.cons_val_one, single_apply]
  rw [show ((-(↑(if (0 : Fin 3) = k then (1 : ℝ) else 0) : ℂ) +
        ↑(if (1 : Fin 3) = k then (1 : ℝ) else 0) * Complex.I) *
        (-↑(R 0) + ↑(R 1) * -Complex.I) +
      ↑(R k / ‖R‖ + if (2 : Fin 3) = k then (1 : ℝ) else 0) * ↑(‖R‖ + R 2)) =
      (((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 0 +
        (if (1 : Fin 3) = k then 1 else 0) * R 1 +
        (R k / ‖R‖ + if (2 : Fin 3) = k then 1 else 0) * (‖R‖ + R 2) : ℝ) : ℂ) +
      (((if (0 : Fin 3) = k then (1 : ℝ) else 0) * R 1 -
        (if (1 : Fin 3) = k then 1 else 0) * R 0 : ℝ) : ℂ) * Complex.I by
    apply Complex.ext <;> simp; ring]
  exact complexBerryConn_altEigenStateNeg_aux hrpos hzpos k

/-- Off `diracStringPos`, `berryConnNegAlt` equals `-berryConnPos`. -/
theorem berryConnNegAlt_eq_neg_berryConnPos {R : ParamVec} (hR : R ∉ diracStringPos) :
    berryConnNegAlt R = -berryConnPos R := by
  ext k; rw [berryConnNegAlt_apply, PiLp.neg_apply, complexBerryConn_altEigenStateNeg_eq hR k]
  revert k; refine fin3_cases ?_ ?_ ?_
  · rw [complexBerryConnPosComp_zero, neg_re_add_I_im, complex_ofReal_add_I_re, berryConnPos_zero]
  · rw [complexBerryConnPosComp_one, neg_re_add_I_im, complex_ofReal_add_I_re, berryConnPos_one]
  · rw [complexBerryConnPosComp_two, berryConnPos_two, neg_zero]
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
      Complex.add_re, Complex.mul_im, one_mul, add_zero, Complex.ofReal_re, Complex.ofReal_im,
      neg_zero]

/-- Explicit coordinate formula for `berryConnNegAlt` off `diracStringPos`. -/
theorem berryConnNegAlt_eq_explicit {R : ParamVec} (hR : R ∉ diracStringPos) :
    berryConnNegAlt R =
      WithLp.toLp 2 ![-R 1 / (2 * ‖R‖ * (‖R‖ + R 2)), R 0 / (2 * ‖R‖ * (‖R‖ + R 2)), 0] := by
  rw [berryConnNegAlt_eq_neg_berryConnPos hR]
  ext k; fin_cases k <;> simp [berryConnPos_zero, berryConnPos_one, berryConnPos_two, neg_div]

/-- Smoothness of `berryConnNegAlt` away from `diracStringPos`. -/
theorem contDiffAt_berryConnNegAlt {n : WithTop ℕ∞} {R : ParamVec} (hR : R ∉ diracStringPos) :
    ContDiffAt ℝ n berryConnNegAlt R := by
  have heq : berryConnNegAlt =ᶠ[𝓝 R] (-berryConnPos) := by
    filter_upwards [isClosed_diracStringPos.isOpen_compl.mem_nhds hR] with x hx
    exact berryConnNegAlt_eq_neg_berryConnPos hx
  exact (contDiffAt_berryConnPos hR).neg.congr_of_eventuallyEq heq

/-- Smoothness of `berryConnNegAlt` on `diracStringPosᶜ`. -/
theorem contDiffOn_berryConnNegAlt {n : WithTop ℕ∞} :
    ContDiffOn ℝ n berryConnNegAlt diracStringPosᶜ :=
  fun _ hR ↦ (contDiffAt_berryConnNegAlt hR).contDiffWithinAt

/-- Gauge relation between `altEigenStateNeg` and `eigenStateNeg` away from `diracStringNeg`. -/
theorem altEigenStateNeg_eq_smul_eigenStateNeg {R : ParamVec} (hR : R ∉ diracStringNeg) :
    altEigenStateNeg R =
      ((-(R 0 : ℂ) + (R 1 : ℂ) * Complex.I) / ((R 2 - ‖R‖ : ℝ) : ℂ)) • eigenStateNeg R := by
  have hz := paramRadius_sub_z_pos_norm hR
  have hzc : ((R 2 - ‖R‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsq : R 0 ^ 2 + R 1 ^ 2 = ‖R‖ ^ 2 - R 2 ^ 2 := coord_sq_add_sq_eq
  ext i; revert i; refine fin2_cases ?_ ?_
  · rw [altEigenStateNeg_zero, PiLp.smul_apply, smul_eq_mul, eigenStateNeg_zero,
      div_mul_cancel₀ _ hzc]
  · rw [altEigenStateNeg_one, PiLp.smul_apply, smul_eq_mul, eigenStateNeg_one, div_mul_eq_mul_div]
    have hmul : (-(R 0 : ℂ) + (R 1 : ℂ) * Complex.I) * ((R 0 : ℂ) + (R 1 : ℂ) * Complex.I) =
        -((R 0 ^ 2 + R 1 ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination (R 1 : ℂ) ^ 2 * Complex.I_sq
    rw [hmul, hsq, ← Complex.ofReal_neg]
    exact (congrArg Complex.ofReal (by field_simp [(by linarith : R 2 - ‖R‖ ≠ 0)]; ring)).trans
      (Complex.ofReal_div _ _)

/-- Off the $Z$-axis, `berryConnNegAlt` and `berryConnNeg` differ by the same azimuthal gauge
vector field $(-Y / (X^2 + Y^2),\, X / (X^2 + Y^2),\, 0)$. -/
theorem berryConnNegAlt_sub_berryConnNeg {R : ParamVec} (hR : R ∉ zAxis) :
    berryConnNegAlt R - berryConnNeg R =
      WithLp.toLp 2 ![-R 1 / (R 0 ^ 2 + R 1 ^ 2), R 0 / (R 0 ^ 2 + R 1 ^ 2), 0] := by
  have hpos := not_mem_zAxis_not_mem_diracStringPos hR
  have hneg := not_mem_zAxis_not_mem_diracStringNeg hR
  rw [berryConnNegAlt_eq_neg_berryConnPos hpos,
    show -berryConnPos R - berryConnNeg R = berryConnPosAlt R - berryConnPos R from by
      rw [berryConnPosAlt_eq_neg_berryConnNeg hneg]; abel]
  exact berryConnPosAlt_sub_berryConnPos hR

/-- Off the $Z$-axis with $X \ne 0$, the gauge difference `berryConnNegAlt - berryConnNeg` is
the gradient of $\arctan(Y / X)$. -/
theorem berryConnNegAlt_sub_berryConnNeg_eq_fderiv_arctan {R : ParamVec} (hx : R 0 ≠ 0)
    (k : Fin 3) :
    (berryConnNegAlt R - berryConnNeg R) k =
      fderiv ℝ (fun y : ParamVec ↦ Real.arctan (y 1 / y 0)) R (EuclideanSpace.single k 1) := by
  have hz : R ∉ zAxis := fun h ↦ hx (mem_zAxis_iff.mp h).1
  rw [berryConnNegAlt_sub_berryConnNeg hz, ← berryConnPosAlt_sub_berryConnPos hz]
  exact berryConnPosAlt_sub_berryConnPos_eq_fderiv_arctan hx k

/-- The curl of `berryConnNegAlt` equals `monopoleField (1 / 2)` everywhere off `diracStringPos`,
showing gauge invariance of the $E_-$ monopole Berry curvature under moving the Dirac string. -/
theorem vecCurl_berryConnNegAlt {R : ParamVec} (hR : R ∉ diracStringPos) :
    VectorCalculus3D.curl3D berryConnNegAlt R = monopoleField (1 / 2) R := by
  have heq : berryConnNegAlt =ᶠ[𝓝 R] (-berryConnPos) := by
    filter_upwards [isClosed_diracStringPos.isOpen_compl.mem_nhds hR] with x hx
    exact berryConnNegAlt_eq_neg_berryConnPos hx
  rw [vecCurl_congr_nhds heq, vecCurl_neg, vecCurl_berryConnPos hR]
  ext m; simp [monopoleField_apply, neg_div]

/-- `Electromagnetism.curl3DC` version of `vecCurl_berryConnNegAlt`. -/
theorem curl3DC_berryConnNegAlt {R : ParamVec} (hR : R ∉ diracStringPos) :
    Electromagnetism.curl3DC
        (fun x ↦ Electromagnetism.realToComplexVec
          (WithLp.ofLp (berryConnNegAlt (WithLp.toLp 2 x))))
        (WithLp.ofLp R) =
      Electromagnetism.realToComplexVec (WithLp.ofLp (monopoleField (1 / 2) R)) := by
  rw [curl3DC_realToComplexVec_eq_vecCurl, vecCurl_berryConnNegAlt hR]

/-! ### 6. General $C^2$ Gauge Invariance of Berry Curvature -/

private lemma differentiableAt_coord_apply {A : ParamVec → ParamVec} {R : ParamVec}
    (hA : DifferentiableAt ℝ A R) (k : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ A y k) R :=
  (EuclideanSpace.proj k : ParamVec →L[ℝ] ℝ).differentiableAt.comp R hA

private lemma differentiableAt_fderiv_grad {χ : ParamVec → ℝ} {R : ParamVec}
    (hχ : ContDiffAt ℝ 2 χ R) :
    DifferentiableAt ℝ
      (fun x ↦ WithLp.toLp 2 fun k ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) R := by
  let eSymm : (Fin 3 → ℝ) →L[ℝ] ParamVec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  change DifferentiableAt ℝ
    (fun x ↦ eSymm fun k ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) R
  refine eSymm.differentiableAt.comp R (differentiableAt_pi.mpr fun k ↦ ?_)
  exact ((hχ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

private lemma vecCurl_add {A B : ParamVec → ParamVec} {R : ParamVec}
    (hA : DifferentiableAt ℝ A R) (hB : DifferentiableAt ℝ B R) :
    VectorCalculus3D.curl3D (fun x ↦ A x + B x) R =
      VectorCalculus3D.curl3D A R + VectorCalculus3D.curl3D B R := by
  have hcomp : ∀ i : Fin 3,
      fderiv ℝ (fun x ↦ A x i + B x i) R =
        fderiv ℝ (fun x ↦ A x i) R + fderiv ℝ (fun x ↦ B x i) R := fun i ↦
    fderiv_add (differentiableAt_coord_apply hA i) (differentiableAt_coord_apply hB i)
  ext m; revert m; refine fin3_cases ?_ ?_ ?_
  · rw [PiLp.add_apply, curl3D_apply_zero, curl3D_apply_zero, curl3D_apply_zero,
      partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
      partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def, basisVec3D_def]
    simp only [PiLp.add_apply, hcomp 2, hcomp 1, add_apply]
    ring
  · rw [PiLp.add_apply, curl3D_apply_one, curl3D_apply_one, curl3D_apply_one,
      partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
      partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def, basisVec3D_def]
    simp only [PiLp.add_apply, hcomp 0, hcomp 2, add_apply]
    ring
  · rw [PiLp.add_apply, curl3D_apply_two, curl3D_apply_two, curl3D_apply_two,
      partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply, partialDeriv3D_apply,
      partialDeriv3D_apply, partialDeriv3D_apply, basisVec3D_def, basisVec3D_def]
    simp only [PiLp.add_apply, hcomp 1, hcomp 0, add_apply]
    ring

/-- Adding a $C^2$ scalar gradient $\nabla \chi$ preserves `VectorCalculus3D.curl3D`. -/
theorem vecCurl_add_fderiv_eq {A : ParamVec → ParamVec} {χ : ParamVec → ℝ} {R : ParamVec}
    (hA : DifferentiableAt ℝ A R) (hχ : ContDiffAt ℝ 2 χ R) :
    VectorCalculus3D.curl3D
        (fun x ↦ A x + WithLp.toLp 2 fun k ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) R =
      VectorCalculus3D.curl3D A R := by
  rw [vecCurl_add hA (differentiableAt_fderiv_grad hχ), vecCurl_fderiv_eq_zero hχ, add_zero]

/-- Subtracting a $C^2$ scalar gradient $\nabla \chi$ preserves `VectorCalculus3D.curl3D`. -/
theorem vecCurl_sub_fderiv_eq {A : ParamVec → ParamVec} {χ : ParamVec → ℝ} {R : ParamVec}
    (hA : DifferentiableAt ℝ A R) (hχ : ContDiffAt ℝ 2 χ R) :
    VectorCalculus3D.curl3D
        (fun x ↦ A x - WithLp.toLp 2 fun k ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) R =
      VectorCalculus3D.curl3D A R := by
  rw [show (fun x ↦ A x - WithLp.toLp 2 fun k ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) =
      fun x ↦ A x + (-fun y ↦ WithLp.toLp 2 fun k ↦ fderiv ℝ χ y (EuclideanSpace.single k 1)) x from
    funext fun x ↦ sub_eq_add_neg _ _,
    vecCurl_add hA (differentiableAt_fderiv_grad hχ).neg, vecCurl_neg,
    vecCurl_fderiv_eq_zero hχ, neg_zero, add_zero]

private lemma differentiableAt_complexBerryConn_re {V : ParamVec → Spinor} {R : ParamVec}
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0) :
    DifferentiableAt ℝ
      (fun x ↦ WithLp.toLp 2 fun k ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).re) R := by
  let eSymm : (Fin 3 → ℝ) →L[ℝ] ParamVec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  change DifferentiableAt ℝ
    (fun x ↦ eSymm fun k ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).re) R
  refine eSymm.differentiableAt.comp R (differentiableAt_pi.mpr fun k ↦ ?_)
  have hVd : DifferentiableAt ℝ V R := hV.differentiableAt (by norm_num)
  have hfV : DifferentiableAt ℝ (fun x ↦ fderiv ℝ V x (EuclideanSpace.single k 1)) R :=
    ((hV.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hinner : DifferentiableAt ℝ
      (fun x ↦ Complex.I * ⟪V x, fderiv ℝ V x (EuclideanSpace.single k 1)⟫_ℂ) R :=
    (hVd.inner ℂ hfV).const_mul Complex.I
  have hden : DifferentiableAt ℝ (fun x ↦ ((‖V x‖ ^ 2 : ℝ) : ℂ)) R := by
    have hnormsq : (fun x ↦ ((‖V x‖ ^ 2 : ℝ) : ℂ)) =
        fun x ↦ ((⟪V x, V x⟫_ℂ).re : ℂ) := funext fun x ↦ by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hnormsq]
    exact Complex.ofRealCLM.differentiableAt.comp R
      (Complex.reCLM.differentiableAt.comp R (hVd.inner ℂ hVd))
  have hne : ((‖V R‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hVne)
  rw [show (fun x ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).re) =
      fun x ↦ Complex.reCLM ((Complex.I * ⟪V x, fderiv ℝ V x (EuclideanSpace.single k 1)⟫_ℂ) *
        ((‖V x‖ ^ 2 : ℝ) : ℂ)⁻¹) from
    funext fun x ↦ by rw [complexBerryConn_apply, div_eq_mul_inv, Complex.reCLM_apply]]
  exact Complex.reCLM.differentiableAt.comp R (hinner.mul (hden.inv hne))

/-- General $C^2$ $U(1)$ gauge invariance of the real Berry curvature under local phase shifts
$V(\mathbf{R}) \mapsto e^{i \chi(\mathbf{R})} V(\mathbf{R})$. -/
theorem vecCurl_gauge_smul_exp_phase {V : ParamVec → Spinor} {χ : ParamVec → ℝ} {R : ParamVec}
    (hV : ContDiffAt ℝ 2 V R) (hVne : V R ≠ 0) (hχ : ContDiffAt ℝ 2 χ R) :
    VectorCalculus3D.curl3D
        (fun x ↦ WithLp.toLp 2 fun k ↦
          (complexBerryConn (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) • V y) x
            (EuclideanSpace.single k 1)).re) R =
      VectorCalculus3D.curl3D
        (fun x ↦ WithLp.toLp 2 fun k ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).re)
        R := by
  have hev :
      (fun x ↦ WithLp.toLp 2 fun k ↦
        (complexBerryConn (fun y ↦ Complex.exp (Complex.I * (χ y : ℂ)) • V y) x
          (EuclideanSpace.single k 1)).re) =ᶠ[𝓝 R]
        (fun x ↦ (WithLp.toLp 2 fun k ↦ (complexBerryConn V x (EuclideanSpace.single k 1)).re) -
          WithLp.toLp 2 fun k ↦ fderiv ℝ χ x (EuclideanSpace.single k 1)) := by
    filter_upwards [hV.eventually (by simp), hV.continuousAt.eventually_ne hVne,
      hχ.eventually (by simp)] with x hxV hxne hxχ
    ext k
    dsimp only [PiLp.sub_apply]
    rw [complexBerryConn_smul_exp_phase (hxχ.differentiableAt (by simp))
      (hxV.differentiableAt (by simp)) hxne]
    simp
  rw [vecCurl_congr_nhds hev]
  exact vecCurl_sub_fderiv_eq (differentiableAt_complexBerryConn_re hV hVne) hχ

end Papers.arxiv_2409_02144
