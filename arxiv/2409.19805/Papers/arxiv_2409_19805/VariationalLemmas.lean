module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import PaperLib.Analysis.C1Vanishing.Dual
public import Papers.arxiv_2409_19805.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steps 1 and 2 of Theorem 2 (`arxiv-2409.19805`, Section 4)

Formalization of Steps 1 and 2 of the proof of Theorem 2 in Section 4 of Barrionuevo, Gonçalves,
Medeiros, and Oliveira, *On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
(`FinalBGOM.tex`), in `namespace Papers.«arxiv-2409.19805»`:

- **Step 1 (General-point formula, functional form)**: `eq_genid_of_linear_weak_at_I`
  (`\label{eq:genid}`).
- **Step 2 (Variational functional identity)**:
  `etaTest`, `derivMulEta`, `var_identity_functional`, and `var_identity_measures`
  (`\label{eq:varidentity}`).

## Source correspondence

- `FinalBGOM.tex`, Section 4 (lines 772–802):
  - Step 1 (`\label{eq:genid}`): `eq_genid_of_linear_weak_at_I`.
  - Step 2 (`\label{eq:varidentity}`): `etaTest`, `derivMulEta`, `var_identity_functional`,
    `var_identity_measures`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace UpperHalfPlane
open scoped ContDiff Distributions Topology

namespace Papers.arxiv_2409_19805

/-! ### 1. Perturbations of the Identity and Variational Test Functions -/

section Helpers

private lemma isBiLipschitzC1_add_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hφ : C1VanishingMap.derivNorm φ < 1) : IsBiLipschitzC1 (fun x : ℝ ↦ x + φ x) := by
  have hc1 : ContDiff ℝ 1 (fun x : ℝ ↦ x + φ x) :=
    contDiff_id.add (φ.contDiff.of_le (by simp))
  have hderiv (x : ℝ) : deriv (fun t : ℝ ↦ t + φ t) x = 1 + deriv φ x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t + φ t) (1 + deriv φ x) x :=
      (hasDerivAt_id x).add ((φ.contDiff.differentiable (by simp) x).hasDerivAt)
    exact hd.deriv
  refine ⟨hc1, 1 - C1VanishingMap.derivNorm φ, 1 + C1VanishingMap.derivNorm φ,
    sub_pos.mpr hφ, fun x ↦ ?_⟩
  have habs : |deriv φ x| ≤ C1VanishingMap.derivNorm φ := C1VanishingMap.abs_deriv_le_derivNorm φ x
  rw [hderiv x]
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

private def testPerturb (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < 1) :
    BiLipschitzC1 :=
  ⟨fun x ↦ x + φ x, isBiLipschitzC1_add_testFunction φ hφ⟩

private lemma testPerturb_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (hφ : C1VanishingMap.derivNorm φ < 1) (x : ℝ) : testPerturb φ hφ x = x + φ x := rfl

/-- The affine-corrected test function `η_ψ(t) = ψ(t) - Re(Λ(ψ)) - Im(Λ(ψ)) * t` appearing in
the variational identity (`\label{eq:varidentity}`). -/
def etaTest (Λ : C1VanishingMap →L[ℝ] ℂ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) : ℝ :=
  ψ t - (Λ (C1VanishingMap.ofTestFunction ψ)).re - (Λ (C1VanishingMap.ofTestFunction ψ)).im * t

lemma etaTest_def (Λ : C1VanishingMap →L[ℝ] ℂ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    etaTest Λ ψ = fun t ↦
      ψ t - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
        (Λ (C1VanishingMap.ofTestFunction ψ)).im * t := rfl

@[simp, grind =]
lemma etaTest_apply (Λ : C1VanishingMap →L[ℝ] ℂ) (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    etaTest Λ ψ t =
      ψ t - (Λ (C1VanishingMap.ofTestFunction ψ)).re -
        (Λ (C1VanishingMap.ofTestFunction ψ)).im * t := rfl

private lemma contDiff_deriv_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) :=
  (contDiff_infty_iff_deriv.mp φ.contDiff).2

/-- Product test function `t ↦ deriv φ t * etaTest Λ ψ t` in `𝓓(⊤, ℝ)`. -/
def derivMulEta (Λ : C1VanishingMap →L[ℝ] ℂ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    𝓓((⊤ : Opens ℝ), ℝ) where
  toFun t := deriv φ t * etaTest Λ ψ t
  contDiff' := (contDiff_infty_iff_deriv.mp φ.contDiff).2.mul
    ((ψ.contDiff.sub contDiff_const).sub (contDiff_const.mul contDiff_id))
  hasCompactSupport' := φ.hasCompactSupport.deriv.mul_right
  tsupport_subset' := by simp

lemma derivMulEta_def (Λ : C1VanishingMap →L[ℝ] ℂ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (derivMulEta Λ φ ψ : ℝ → ℝ) = fun t ↦ deriv φ t * etaTest Λ ψ t := rfl

@[simp, grind =]
lemma derivMulEta_apply (Λ : C1VanishingMap →L[ℝ] ℂ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (t : ℝ) :
    derivMulEta Λ φ ψ t = deriv φ t * etaTest Λ ψ t := rfl

end Helpers

/-! ### 2. Step 1: Integral Representation and General-Point Formula -/

section Step1

/-- **Step 1b (`\label{eq:genid}`, functional form)**: by `(P2)` and `(P3)`, the linear expansion
of `E` at `i` propagates to every point `z ∈ ℍ` via the affine rescaling
`φ_z(t) = z.im⁻¹ * φ(z.re + z.im * t)`. -/
theorem eq_genid_of_linear_weak_at_I {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (z : ℍ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) (hφ : C1VanishingMap.derivNorm φ < ε₀)
    (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)) :
    (E ⟨fun x ↦ x + φ x, hf⟩ z : ℂ) =
      (z : ℂ) +
        (z.im : ℂ) * Λ (C1VanishingMap.ofTestFunction (C1VanishingMap.rescaleAffine z.re z.im φ)) +
        (z.im : ℂ) * R (C1VanishingMap.rescaleAffine z.re z.im φ) := by
  obtain ⟨-, hP2, hP3, -⟩ := (isAdmissibleExtension_iff.mp hE)
  set x : ℝ := z.re
  set y : ℝ := z.im
  have hy : 0 < y := z.im_pos
  set φz : 𝓓((⊤ : Opens ℝ), ℝ) := C1VanishingMap.rescaleAffine x y φ
  have hφz_norm : C1VanishingMap.derivNorm φz < ε₀ := by
    rwa [C1VanishingMap.derivNorm_rescale_affine hy.ne' x φ]
  have hφz_lt1 : C1VanishingMap.derivNorm φz < 1 := hφz_norm.trans hε₀.2
  set f : BiLipschitzC1 := ⟨fun s ↦ s + φ s, hf⟩
  set fz : BiLipschitzC1 := testPerturb φz hφz_lt1
  set a : BiLipschitzC1 := BiLipschitzC1.affine y x hy
  have hcomp : f * a = a * fz := by
    ext t
    simp only [BiLipschitzC1.mul_apply, f, a, fz, testPerturb_apply, φz,
      C1VanishingMap.rescaleAffine_apply]
    change y * t + x + φ (y * t + x) = y * (t + y⁻¹ * φ (x + y * t)) + x
    have hy_ne : y ≠ 0 := hy.ne'
    calc y * t + x + φ (y * t + x)
        = y * t + (y * y⁻¹) * φ (x + y * t) + x := by
          rw [mul_inv_cancel₀ hy_ne, one_mul, add_comm (y * t) x]; ring
      _ = y * (t + y⁻¹ * φ (x + y * t)) + x := by ring
  have haI : E a UpperHalfPlane.I = z := by
    apply UpperHalfPlane.ext
    rw [hP2 y x hy UpperHalfPlane.I, UpperHalfPlane.coe_I]
    have hz := Complex.re_add_im (z : ℂ)
    rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hz
    calc (y : ℂ) * Complex.I + (x : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I := add_comm _ _
      _ = (z : ℂ) := hz
  have hP3_lhs : E (f * a) UpperHalfPlane.I = E f z := by
    rw [hP3 f a UpperHalfPlane.I, haI]
  have hP3_rhs : (E (a * fz) UpperHalfPlane.I : ℂ) =
      (y : ℂ) * (E fz UpperHalfPlane.I : ℂ) + (x : ℂ) := by
    rw [hP3 a fz UpperHalfPlane.I, hP2 y x hy]
  have hfzI : (E fz UpperHalfPlane.I : ℂ) =
      Complex.I + Λ (C1VanishingMap.ofTestFunction φz) + R φz :=
    hE_I φz hφz_norm (isBiLipschitzC1_add_testFunction φz hφz_lt1)
  have hstep : (E f z : ℂ) = (y : ℂ) * (E fz UpperHalfPlane.I : ℂ) + (x : ℂ) := by
    rw [← hP3_lhs, hcomp, hP3_rhs]
  rw [hstep, hfzI]
  have hz := Complex.re_add_im (z : ℂ)
  rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hz
  calc (y : ℂ) * (Complex.I + Λ (C1VanishingMap.ofTestFunction φz) + R φz) + (x : ℂ)
      = ((x : ℂ) + (y : ℂ) * Complex.I) + (y : ℂ) * Λ (C1VanishingMap.ofTestFunction φz) +
          (y : ℂ) * R φz := by ring
    _ = (z : ℂ) + (y : ℂ) * Λ (C1VanishingMap.ofTestFunction φz) + (y : ℂ) * R φz := by
          rw [← hz]

end Step1

/-! ### 3. Step 2: Variational Functional Identity (`\label{eq:varidentity}`) -/

section Step2

private lemma exists_bound_tsupport (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, K ≤ |t| →
      φ t = 0 ∧ deriv φ t = 0 ∧ deriv (deriv (φ : ℝ → ℝ)) t = 0 := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R₀ 0 + 1, by linarith [le_max_right R₀ 0], fun t ht ↦ ?_⟩
  have ht_not : t ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ by
    have h1 : |t| ≤ R₀ := by simpa [Real.norm_eq_abs] using hR₀ hmem
    linarith [le_max_left R₀ 0]
  have h1 : φ t = 0 := image_eq_zero_of_notMem_tsupport ht_not
  have h2 : deriv φ t = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht_not (tsupport_deriv_subset hm)
  have h3 : deriv (deriv (φ : ℝ → ℝ)) t = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦
      ht_not (tsupport_deriv_subset (tsupport_deriv_subset hm))
  exact ⟨h1, h2, h3⟩

private lemma testFunction_norm_bound (g : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |g t| ≤ M :=
  ⟨‖C1VanishingMap.ofTestFunction g‖, norm_nonneg _, fun t ↦ by
    simpa only [C1VanishingMap.ofTestFunction_apply] using
      (C1VanishingMap.ofTestFunction g).abs_apply_le_norm t⟩

private lemma deriv_deriv_testFunction_norm_bound (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv (deriv (φ : ℝ → ℝ)) t| ≤ M := by
  let dφ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨deriv φ, contDiff_deriv_testFunction φ, φ.hasCompactSupport.deriv, by simp⟩
  exact ⟨C1VanishingMap.derivNorm dφ, C1VanishingMap.derivNorm_nonneg dφ,
    C1VanishingMap.abs_deriv_le_derivNorm dφ⟩

private def compPerturbTest (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℝ) : 𝓓((⊤ : Opens ℝ), ℝ) where
  toFun t := φ (t + r * ψ t)
  contDiff' := φ.contDiff.comp (contDiff_id.add (contDiff_const.mul ψ.contDiff))
  hasCompactSupport' := by
    obtain ⟨K₀, hK₀_ge1, hK₀⟩ := exists_bound_tsupport φ
    obtain ⟨Mψ, hMψ_nn, hMψ⟩ := testFunction_norm_bound ψ
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(K₀ + |r| * Mψ))
      (b := K₀ + |r| * Mψ)) fun t ht ↦ ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    have hgt : K₀ + |r| * Mψ < |t| := by
      rcases hnot with h1 | h2
      · have hpos : 0 < K₀ + |r| * Mψ := by positivity
        have ht_neg : t < 0 := by linarith
        rw [abs_of_neg ht_neg]; linarith
      · exact lt_of_lt_of_le h2 (le_abs_self t)
    have htr : K₀ ≤ |t + r * ψ t| := by
      have h1 : |r * ψ t| ≤ |r| * Mψ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMψ t) (abs_nonneg r)
      have h2 := abs_sub_abs_le_abs_sub t (-(r * ψ t))
      rw [sub_neg_eq_add, abs_neg] at h2
      linarith
    exact ht (hK₀ _ htr).1
  tsupport_subset' := by simp

@[simp]
private lemma compPerturbTest_apply (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (r t : ℝ) :
    compPerturbTest φ ψ r t = φ (t + r * ψ t) := rfl

private lemma deriv_compPerturbTest (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (r t : ℝ) :
    deriv (compPerturbTest φ ψ r) t = deriv φ (t + r * ψ t) * (1 + r * deriv ψ t) := by
  have h1 : HasDerivAt (fun s ↦ s + r * ψ s) (1 + r * deriv ψ t) t :=
    (hasDerivAt_id t).add ((ψ.contDiff.differentiable (by simp) t).hasDerivAt.const_mul r)
  have h2 : HasDerivAt (φ : ℝ → ℝ) (deriv φ (t + r * ψ t)) (t + r * ψ t) :=
    (φ.contDiff.differentiable (by simp) (t + r * ψ t)).hasDerivAt
  exact (h2.comp t h1).deriv

private lemma derivNorm_theta_le (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hrψ : r * C1VanishingMap.derivNorm ψ ≤ 1) :
    C1VanishingMap.derivNorm (r • ψ + r • compPerturbTest φ ψ r) ≤
      r * (C1VanishingMap.derivNorm ψ + 2 * C1VanishingMap.derivNorm φ) := by
  refine (C1VanishingMap.derivNorm_le_iff (mul_nonneg hr0 (by
    linarith [C1VanishingMap.derivNorm_nonneg ψ, C1VanishingMap.derivNorm_nonneg φ]))).mpr
    fun t ↦ ?_
  have hd1 : DifferentiableAt ℝ (fun s : ℝ ↦ r * ψ s) t :=
    ((ψ.contDiff.differentiable (by simp) t).const_mul r)
  have hd2 : DifferentiableAt ℝ (fun s : ℝ ↦ r * compPerturbTest φ ψ r s) t :=
    (((compPerturbTest φ ψ r).contDiff.differentiable (by simp) t).const_mul r)
  have hsum : deriv (⇑(r • ψ + r • compPerturbTest φ ψ r)) t =
      r * deriv ψ t + r * deriv (compPerturbTest φ ψ r) t := by
    change deriv ((fun s ↦ r * ψ s) + (fun s ↦ r * compPerturbTest φ ψ r s)) t = _
    rw [deriv_add hd1 hd2, deriv_const_mul _ (ψ.contDiff.differentiable (by simp) t),
      deriv_const_mul _ ((compPerturbTest φ ψ r).contDiff.differentiable (by simp) t)]
  rw [hsum, deriv_compPerturbTest]
  have hψt := C1VanishingMap.abs_deriv_le_derivNorm ψ t
  have hφt := C1VanishingMap.abs_deriv_le_derivNorm φ (t + r * ψ t)
  have h1r : |1 + r * deriv ψ t| ≤ 2 := by
    have hle1 : |r * deriv ψ t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hr0]
      exact (mul_le_mul_of_nonneg_left hψt hr0).trans hrψ
    rw [abs_mul] at hle1
    have h1 := abs_add_le (1 : ℝ) (r * deriv ψ t)
    norm_num at h1
    linarith
  have hDφ_nn : 0 ≤ C1VanishingMap.derivNorm φ := C1VanishingMap.derivNorm_nonneg φ
  calc |r * deriv ψ t + r * (deriv φ (t + r * ψ t) * (1 + r * deriv ψ t))|
      ≤ |r * deriv ψ t| + |r * (deriv φ (t + r * ψ t) * (1 + r * deriv ψ t))| := abs_add_le _ _
    _ = r * |deriv ψ t| + r * (|deriv φ (t + r * ψ t)| * |1 + r * deriv ψ t|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hr0]
    _ ≤ r * C1VanishingMap.derivNorm ψ + r * (C1VanishingMap.derivNorm φ * 2) := by gcongr
    _ = r * (C1VanishingMap.derivNorm ψ + 2 * C1VanishingMap.derivNorm φ) := by ring

private lemma abs_deriv_sub_le_of_bound {g : ℝ → ℝ} {M₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hM₂ : ∀ s, |deriv (deriv g) s| ≤ M₂) (a b : ℝ) : |deriv g a - deriv g b| ≤ M₂ * |a - b| := by
  have hdg_c1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hdg_diff : Differentiable ℝ (deriv g) := hdg_c1.differentiable one_ne_zero
  have hftc : deriv g a - deriv g b = ∫ w in b..a, deriv (deriv g) w :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ ↦ (hdg_diff w).hasDerivAt)
      ((hdg_c1.continuous_deriv le_rfl).intervalIntegrable b a)).symm
  rw [hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := a)
    (f := deriv (deriv g)) (C := M₂) fun w _ ↦ by simpa only [Real.norm_eq_abs] using hM₂ w
  simpa only [Real.norm_eq_abs, abs_sub_comm b a] using hle

private lemma abs_sub_sub_deriv_mul_le {g : ℝ → ℝ} {M₂ : ℝ} (hg : ContDiff ℝ 2 g)
    (hM₂ : ∀ s, |deriv (deriv g) s| ≤ M₂) (t u v : ℝ) :
    |g u - g v - deriv g t * (u - v)| ≤ M₂ * (|u - t| + |v - t|) * |u - v| := by
  have hg_diff : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdg_cont : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hftc : g u - g v = ∫ s in v..u, deriv g s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hg_diff s).hasDerivAt)
      (hdg_cont.intervalIntegrable v u)).symm
  have hconst : deriv g t * (u - v) = ∫ _ in v..u, deriv g t := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hdiff_int : g u - g v - deriv g t * (u - v) = ∫ s in v..u, (deriv g s - deriv g t) := by
    rw [hftc, hconst, intervalIntegral.integral_sub (hdg_cont.intervalIntegrable v u)
      intervalIntegrable_const]
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hbound : ∀ s ∈ Set.uIoc v u, ‖deriv g s - deriv g t‖ ≤ M₂ * (|u - t| + |v - t|) := by
    intro s hs
    have hs' : s ∈ Set.uIcc v u := Set.uIoc_subset_uIcc hs
    rw [Real.norm_eq_abs]
    have hst : |s - t| ≤ |u - t| + |v - t| := by
      rcases Set.mem_uIcc.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases le_total s t with hst | hts
        · have : |s - t| = -(s - t) := abs_of_nonpos (sub_nonpos.mpr hst)
          linarith [le_abs_self (-(v - t)), abs_neg (v - t), abs_nonneg (u - t)]
        · have : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
          linarith [le_abs_self (u - t), abs_nonneg (v - t)]
      · rcases le_total s t with hst | hts
        · have : |s - t| = -(s - t) := abs_of_nonpos (sub_nonpos.mpr hst)
          linarith [le_abs_self (-(u - t)), abs_neg (u - t), abs_nonneg (v - t)]
        · have : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
          linarith [le_abs_self (v - t), abs_nonneg (u - t)]
    exact (abs_deriv_sub_le_of_bound hg hM₂ s t).trans (mul_le_mul_of_nonneg_left hst hM₂_nn)
  rw [hdiff_int]
  simpa only [Real.norm_eq_abs, abs_sub_comm v u] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma tendsto_nhdsWithin_id_zero :
    Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma tendsto_mul_const_nhdsWithin_zero (c : ℝ) :
    Tendsto (fun r : ℝ ↦ r * c) (𝓝[>] 0) (𝓝 0) := by
  simpa using tendsto_nhdsWithin_id_zero.mul_const c

private lemma tendsto_zero_of_abs_div_tendsto_zero {f : ℝ → ℝ}
    (hf : Tendsto (fun r ↦ |f r| / r) (𝓝[>] 0) (𝓝 0)) : Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun r ↦ (|f r| / r) * r) (𝓝[>] 0) (𝓝 (0 * 0)) :=
    hf.mul tendsto_nhdsWithin_id_zero
  rw [zero_mul] at hmul
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simpa only [Real.norm_eq_abs] using hmul.congr' (by
      filter_upwards [eventually_mem_nhdsWithin] with r hr; field_simp [hr.ne']))

private lemma quot_step_bounds {Λ : C1VanishingMap →L[ℝ] ℂ} {ψ : 𝓓((⊤ : Opens ℝ), ℝ)}
    {K₁ Mψ Mη : ℝ} (hMψ : ∀ s, |ψ s| ≤ Mψ)
    (hη_bd : ∀ s ∈ Icc (-K₁) K₁, |etaTest Λ ψ s| ≤ Mη)
    {r xr yr e0r e1r t : ℝ} (hr_pos : 0 < r) (ht : |t| ≤ K₁)
    (hxr : xr = r * (Λ (C1VanishingMap.ofTestFunction ψ)).re + e0r)
    (hyr : yr = 1 + r * (Λ (C1VanishingMap.ofTestFunction ψ)).im + e1r) :
    let u := t + r * ψ t
    let v := xr + yr * t
    u - v = r * etaTest Λ ψ t - (e0r + e1r * t) ∧
    |e0r + e1r * t| / r ≤ (|e0r| + |e1r| * K₁) / r ∧
    |u - t| ≤ r * Mψ ∧
    |v - t| ≤ |xr| + |yr - 1| * K₁ ∧
    |u - t| + |v - t| ≤ r * Mψ + |xr| + |yr - 1| * K₁ ∧
    |u - v| / r ≤ Mη + (|e0r| + |e1r| * K₁) / r := by
  intro u v
  have huv_eq : u - v = r * etaTest Λ ψ t - (e0r + e1r * t) := by
    dsimp only [u, v]; rw [hxr, hyr, etaTest_apply]; ring
  have he_bd : |e0r + e1r * t| / r ≤ (|e0r| + |e1r| * K₁) / r := by
    have h1 : |e0r + e1r * t| ≤ |e0r| + |e1r| * K₁ := by
      calc |e0r + e1r * t| ≤ |e0r| + |e1r * t| := abs_add_le _ _
        _ = |e0r| + |e1r| * |t| := by rw [abs_mul]
        _ ≤ |e0r| + |e1r| * K₁ := by gcongr
    exact div_le_div_of_nonneg_right h1 hr_pos.le
  have hu_t : |u - t| ≤ r * Mψ := by
    dsimp only [u]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (hMψ t) hr_pos.le
  have hv_t : |v - t| ≤ |xr| + |yr - 1| * K₁ := by
    dsimp only [v]
    rw [show xr + yr * t - t = xr + (yr - 1) * t by ring]
    calc |xr + (yr - 1) * t| ≤ |xr| + |(yr - 1) * t| := abs_add_le _ _
      _ = |xr| + |yr - 1| * |t| := by rw [abs_mul]
      _ ≤ |xr| + |yr - 1| * K₁ := by gcongr
  have hust : |u - t| + |v - t| ≤ r * Mψ + |xr| + |yr - 1| * K₁ := by linarith
  have huv_div : |u - v| / r ≤ Mη + (|e0r| + |e1r| * K₁) / r := by
    rw [huv_eq]
    have h1 : |r * etaTest Λ ψ t - (e0r + e1r * t)| ≤ r * |etaTest Λ ψ t| + |e0r + e1r * t| := by
      grw [abs_sub, abs_mul, abs_of_pos hr_pos]
    calc |r * etaTest Λ ψ t - (e0r + e1r * t)| / r
        ≤ (r * |etaTest Λ ψ t| + |e0r + e1r * t|) / r :=
          div_le_div_of_nonneg_right h1 hr_pos.le
      _ = |etaTest Λ ψ t| + |e0r + e1r * t| / r := by field_simp [hr_pos.ne']
      _ ≤ Mη + (|e0r| + |e1r| * K₁) / r := add_le_add (hη_bd t (abs_le.mp ht)) he_bd
  exact ⟨huv_eq, he_bd, hu_t, hv_t, hust, huv_div⟩

private lemma quot_err_step_limits {Λ : C1VanishingMap →L[ℝ] ℂ} {φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)}
    {x y e0 e1 : ℝ → ℝ}
    (hx_eq : ∀ᶠ r in 𝓝[>] 0, x r = r * (Λ (C1VanishingMap.ofTestFunction ψ)).re + e0 r)
    (hy_eq : ∀ᶠ r in 𝓝[>] 0, y r = 1 + r * (Λ (C1VanishingMap.ofTestFunction ψ)).im + e1 r)
    (he0_div : Tendsto (fun r ↦ |e0 r| / r) (𝓝[>] 0) (𝓝 0))
    (he1_div : Tendsto (fun r ↦ |e1 r| / r) (𝓝[>] 0) (𝓝 0))
    {Mψ K₀ Mη : ℝ} (hK₀_ge1 : 1 ≤ K₀)
    (hK₀ : ∀ t : ℝ, K₀ ≤ |t| → φ t = 0 ∧ deriv φ t = 0 ∧ deriv (deriv (φ : ℝ → ℝ)) t = 0)
    (hMψ : ∀ t : ℝ, |ψ t| ≤ Mψ) (hMη : Mη = Mψ + |(Λ (C1VanishingMap.ofTestFunction ψ)).re| +
      |(Λ (C1VanishingMap.ofTestFunction ψ)).im| * (2 * K₀ + 4)) :
    let K₁ : ℝ := 2 * K₀ + 4
    let err : ℝ → ℝ := fun r ↦ (|e0 r| + |e1 r| * K₁) / r
    let step : ℝ → ℝ := fun r ↦ r * Mψ + |x r| + |y r - 1| * K₁
    Tendsto x (𝓝[>] 0) (𝓝 0) ∧ Tendsto y (𝓝[>] 0) (𝓝 1) ∧
    (∀ t ∈ Icc (-K₁) K₁, |etaTest Λ ψ t| ≤ Mη) ∧
    Tendsto err (𝓝[>] 0) (𝓝 0) ∧ Tendsto step (𝓝[>] 0) (𝓝 0) ∧
    (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ |y r - 1| ≤ 1 / 2 ∧ ∀ t : ℝ, K₁ < |t| →
      φ (t + r * ψ t) = 0 ∧ deriv φ (t + r * ψ t) = 0 ∧ φ (x r + y r * t) = 0 ∧
      deriv φ (x r + y r * t) = 0 ∧ deriv φ t = 0 ∧ deriv (deriv (φ : ℝ → ℝ)) t = 0) := by
  intro K₁ err step
  set A := (Λ (C1VanishingMap.ofTestFunction ψ)).re
  set B := (Λ (C1VanishingMap.ofTestFunction ψ)).im
  have he0_lim := tendsto_zero_of_abs_div_tendsto_zero he0_div
  have he1_lim := tendsto_zero_of_abs_div_tendsto_zero he1_div
  have hx_lim : Tendsto x (𝓝[>] 0) (𝓝 0) :=
    (by simpa using (tendsto_mul_const_nhdsWithin_zero A).add he0_lim :
      Tendsto (fun r ↦ r * A + e0 r) (𝓝[>] 0) (𝓝 0)).congr'
      (by filter_upwards [hx_eq] with r hr; exact hr.symm)
  have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 1) :=
    (by simpa using (tendsto_const_nhds.add (tendsto_mul_const_nhdsWithin_zero B)).add he1_lim :
      Tendsto (fun r ↦ 1 + r * B + e1 r) (𝓝[>] 0) (𝓝 1)).congr'
      (by filter_upwards [hy_eq] with r hr; exact hr.symm)
  have hrψ := (tendsto_mul_const_nhdsWithin_zero Mψ).eventually (Iic_mem_nhds zero_lt_one)
  have hx1 : ∀ᶠ r in 𝓝[>] 0, |x r| ≤ 1 :=
    (by simpa using hx_lim.abs : Tendsto (fun r ↦ |x r|) (𝓝[>] 0) (𝓝 0)).eventually
      (Iic_mem_nhds zero_lt_one)
  have hyh : ∀ᶠ r in 𝓝[>] 0, |y r - 1| ≤ 1 / 2 :=
    (by simpa using (hy_lim.sub_const 1).abs :
      Tendsto (fun r ↦ |y r - 1|) (𝓝[>] 0) (𝓝 0)).eventually (Iic_mem_nhds (by norm_num))
  refine ⟨hx_lim, hy_lim, fun t ht ↦ ?_, ?_, ?_, ?_⟩
  · rw [etaTest_apply]; have ht_abs : |t| ≤ K₁ := abs_le.mpr ht
    calc |ψ t - A - B * t| ≤ |ψ t - A| + |B * t| := abs_sub _ _
      _ ≤ |ψ t| + |A| + |B| * |t| := by grw [abs_sub, abs_mul]
      _ ≤ Mη := by rw [hMη]; gcongr; exact hMψ t
  · exact (by simpa using he0_div.add (he1_div.mul_const K₁) :
      Tendsto (fun r ↦ |e0 r| / r + (|e1 r| / r) * K₁) (𝓝[>] 0) (𝓝 0)).congr
      fun r ↦ by dsimp only [err]; ring
  · simpa [step] using ((tendsto_mul_const_nhdsWithin_zero Mψ).add hx_lim.abs).add
      ((hy_lim.sub_const 1).abs.mul_const K₁)
  · filter_upwards [eventually_mem_nhdsWithin, hrψ, hx1, hyh] with r hr_pos h1 h2 h3
    refine ⟨hr_pos, h3, fun t ht ↦ ?_⟩
    have hy_ge : 1 / 2 ≤ y r := by linarith [(abs_le.mp h3).1]
    have hu_bd : K₀ ≤ |t + r * ψ t| := by
      have hm : |r * ψ t| ≤ 1 := by
        rw [abs_mul, abs_of_pos hr_pos]
        exact (mul_le_mul_of_nonneg_left (hMψ t) hr_pos.le).trans h1
      have hsub := abs_sub_abs_le_abs_sub t (-(r * ψ t)); rw [sub_neg_eq_add, abs_neg] at hsub
      linarith
    have hv_bd : K₀ ≤ |x r + y r * t| := by
      have hm : K₀ + 1 ≤ y r * |t| := by nlinarith
      have hy_eq_abs : |y r * t| = y r * |t| := by rw [abs_mul, abs_of_nonneg (by linarith)]
      have hsub := abs_sub_abs_le_abs_sub (y r * t) (-(x r))
      rw [sub_neg_eq_add, abs_neg, add_comm (y r * t) (x r)] at hsub; linarith
    exact ⟨(hK₀ _ hu_bd).1, (hK₀ _ hu_bd).2.1, (hK₀ _ hv_bd).1, (hK₀ _ hv_bd).2.1,
      (hK₀ _ (by linarith)).2.1, (hK₀ _ (by linarith)).2.2⟩

private lemma abs_deriv_mul_eta_sub_quot_le {g : ℝ → ℝ} {M₂ G t u v r er : ℝ}
    (hg : ContDiff ℝ 2 g) (hM₂ : ∀ s, |deriv (deriv g) s| ≤ M₂) (hr_pos : 0 < r)
    (hG : |deriv g t| ≤ G) {step Mη err : ℝ} (hstep : |u - t| + |v - t| ≤ step)
    (huv_div : |u - v| / r ≤ Mη + err) (her : |er| / r ≤ err) (hstep_nn : 0 ≤ step) :
    |r⁻¹ * (-(g u - g v - deriv g t * (u - v)) + deriv g t * er)| ≤
      M₂ * step * (Mη + err) + G * err := by
  have hmvt := abs_sub_sub_deriv_mul_le hg hM₂ t u v
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hG_nn : 0 ≤ G := (abs_nonneg _).trans hG
  rw [abs_mul, abs_inv, abs_of_pos hr_pos]
  calc r⁻¹ * |-(g u - g v - deriv g t * (u - v)) + deriv g t * er|
      ≤ r⁻¹ * (|g u - g v - deriv g t * (u - v)| + |deriv g t| * |er|) := by
        gcongr; grw [abs_add_le, abs_neg, abs_mul]
    _ ≤ r⁻¹ * (M₂ * (|u - t| + |v - t|) * |u - v| + G * |er|) := by gcongr
    _ = M₂ * (|u - t| + |v - t|) * (|u - v| / r) + G * (|er| / r) := by field_simp [hr_pos.ne']
    _ ≤ M₂ * step * (Mη + err) + G * err := by gcongr

private lemma deriv_derivMulEta_eq (Λ : C1VanishingMap →L[ℝ] ℂ) (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ))
    (t : ℝ) :
    deriv (⇑(C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ))) t =
      deriv (deriv (φ : ℝ → ℝ)) t * etaTest Λ ψ t +
        deriv φ t * (deriv ψ t - (Λ (C1VanishingMap.ofTestFunction ψ)).im) := by
  rw [C1VanishingMap.coe_ofTestFunction, derivMulEta_def]
  have h1 : HasDerivAt (deriv (φ : ℝ → ℝ)) (deriv (deriv (φ : ℝ → ℝ)) t) t :=
    ((contDiff_deriv_testFunction φ).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (etaTest Λ ψ)
      (deriv ψ t - (Λ (C1VanishingMap.ofTestFunction ψ)).im) t := by
    have hlin := ((ψ.contDiff.differentiable (by simp) t).hasDerivAt.sub_const
      (Λ (C1VanishingMap.ofTestFunction ψ)).re).sub
      ((hasDerivAt_id t).const_mul (Λ (C1VanishingMap.ofTestFunction ψ)).im)
    convert hlin using 1; · ext s; simp [etaTest_apply]
    · ring
  exact (h1.mul h2).deriv

private lemma deriv_quotPerturbTest_eq (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {r xr yr : ℝ}
    (hr_ne : r ≠ 0) (hy_ne : yr ≠ 0) (t : ℝ) :
    deriv (⇑(C1VanishingMap.ofTestFunction
      (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine yr xr φ)))) t =
      r⁻¹ * (deriv φ (t + r * ψ t) - deriv φ (xr + yr * t)) +
        deriv φ (t + r * ψ t) * deriv ψ t - deriv φ (xr + yr * t) * ((yr - 1) / r) := by
  rw [C1VanishingMap.coe_ofTestFunction]
  have hd1 : HasDerivAt (compPerturbTest φ ψ r : ℝ → ℝ)
      (deriv φ (t + r * ψ t) * (1 + r * deriv ψ t)) t := by
    rw [← deriv_compPerturbTest]
    exact ((compPerturbTest φ ψ r).contDiff.differentiable (by simp) t).hasDerivAt
  have hd2 : HasDerivAt (C1VanishingMap.compAffine yr xr φ : ℝ → ℝ)
      (yr * deriv φ (xr + yr * t)) t := by
    rw [add_comm xr (yr * t), ← C1VanishingMap.deriv_compAffine hy_ne xr φ t]
    exact ((C1VanishingMap.compAffine yr xr φ).contDiff.differentiable (by simp) t).hasDerivAt
  have hdsub := (hd1.sub hd2).const_mul r⁻¹
  change HasDerivAt (fun s ↦ r⁻¹ * (compPerturbTest φ ψ r s -
      C1VanishingMap.compAffine yr xr φ s)) _ t at hdsub
  have hfun : (⇑(r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine yr xr φ))) =
      fun s ↦ r⁻¹ * (compPerturbTest φ ψ r s - C1VanishingMap.compAffine yr xr φ s) := rfl
  rw [hfun, hdsub.deriv]; field_simp [hr_ne]; ring

private lemma tendstoUniformly_quotTest_val {Λ : C1VanishingMap →L[ℝ] ℂ}
    {φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)} {x y e0 e1 : ℝ → ℝ}
    (hx_eq : ∀ᶠ r in 𝓝[>] 0, x r = r * (Λ (C1VanishingMap.ofTestFunction ψ)).re + e0 r)
    (hy_eq : ∀ᶠ r in 𝓝[>] 0, y r = 1 + r * (Λ (C1VanishingMap.ofTestFunction ψ)).im + e1 r)
    (he0_div : Tendsto (fun r ↦ |e0 r| / r) (𝓝[>] 0) (𝓝 0))
    (he1_div : Tendsto (fun r ↦ |e1 r| / r) (𝓝[>] 0) (𝓝 0)) :
    TendstoUniformly (fun r t ↦ C1VanishingMap.ofTestFunction
        (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine (y r) (x r) φ)) t)
      (fun t ↦ C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ) t) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := testFunction_norm_bound ψ
  obtain ⟨K₀, hK₀_ge1, hK₀⟩ := exists_bound_tsupport φ
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := deriv_deriv_testFunction_norm_bound φ
  set Dφ := C1VanishingMap.derivNorm φ
  set K₁ : ℝ := 2 * K₀ + 4
  set Mη : ℝ := Mψ + |(Λ (C1VanishingMap.ofTestFunction ψ)).re| +
    |(Λ (C1VanishingMap.ofTestFunction ψ)).im| * K₁
  have hMη_nn : 0 ≤ Mη := by positivity
  obtain ⟨-, -, hη_bd, herr_lim, hstep_lim, hvanish⟩ :=
    quot_err_step_limits hx_eq hy_eq he0_div he1_div hK₀_ge1 hK₀ hMψ rfl
  set err : ℝ → ℝ := fun r ↦ (|e0 r| + |e1 r| * K₁) / r
  set step : ℝ → ℝ := fun r ↦ r * Mψ + |x r| + |y r - 1| * K₁
  have hlim0 : Tendsto (fun r ↦ M₂ * step r * (Mη + err r) + Dφ * err r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hstep_lim).mul (tendsto_const_nhds.add herr_lim)).add
      (tendsto_const_nhds.mul herr_lim)
  have hderiv_φ_c2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  intro ε hε
  filter_upwards [hlim0.eventually (gt_mem_nhds hε), hvanish, hx_eq, hy_eq] with
    r hbd ⟨hr_pos, hyh, hvan⟩ hxr hyr t
  rw [Real.dist_eq, C1VanishingMap.ofTestFunction_apply, C1VanishingMap.ofTestFunction_apply,
    derivMulEta_apply]
  have hy_ne : y r ≠ 0 := by linarith [(abs_le.mp hyh).1]
  change |deriv φ t * etaTest Λ ψ t - r⁻¹ * (compPerturbTest φ ψ r t -
      C1VanishingMap.compAffine (y r) (x r) φ t)| < ε
  rw [compPerturbTest_apply, C1VanishingMap.compAffine_apply hy_ne, add_comm (y r * t) (x r)]
  by_cases ht : K₁ < |t|
  · obtain ⟨h1, -, h3, -, h5, -⟩ := hvan t ht
    rw [h1, h3, h5]; simpa using hε
  · push Not at ht
    obtain ⟨huv_eq, he_bd, -, -, hust, huv_div⟩ :=
      quot_step_bounds hMψ hη_bd hr_pos ht hxr hyr
    have h_id : deriv φ t * etaTest Λ ψ t - r⁻¹ * (φ (t + r * ψ t) - φ (x r + y r * t)) =
        r⁻¹ * (-(φ (t + r * ψ t) - φ (x r + y r * t) -
          deriv φ t * ((t + r * ψ t) - (x r + y r * t))) + deriv φ t * (e0 r + e1 r * t)) := by
      rw [huv_eq]; field_simp [hr_pos.ne']; ring
    rw [h_id]
    exact (abs_deriv_mul_eta_sub_quot_le hderiv_φ_c2 hM₂ hr_pos
      (C1VanishingMap.abs_deriv_le_derivNorm φ t) hust huv_div he_bd
      (by positivity)).trans_lt hbd

private lemma tendstoUniformly_quotTest_deriv {Λ : C1VanishingMap →L[ℝ] ℂ}
    {φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)} {x y e0 e1 : ℝ → ℝ}
    (hx_eq : ∀ᶠ r in 𝓝[>] 0, x r = r * (Λ (C1VanishingMap.ofTestFunction ψ)).re + e0 r)
    (hy_eq : ∀ᶠ r in 𝓝[>] 0, y r = 1 + r * (Λ (C1VanishingMap.ofTestFunction ψ)).im + e1 r)
    (he0_div : Tendsto (fun r ↦ |e0 r| / r) (𝓝[>] 0) (𝓝 0))
    (he1_div : Tendsto (fun r ↦ |e1 r| / r) (𝓝[>] 0) (𝓝 0)) :
    TendstoUniformly (fun r ↦ deriv (C1VanishingMap.ofTestFunction
        (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine (y r) (x r) φ))))
      (deriv (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ))) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  set B := (Λ (C1VanishingMap.ofTestFunction ψ)).im
  obtain ⟨Mψ, hMψ_nn, hMψ⟩ := testFunction_norm_bound ψ
  obtain ⟨K₀, hK₀_ge1, hK₀⟩ := exists_bound_tsupport φ
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := deriv_deriv_testFunction_norm_bound φ
  let dφ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨deriv φ, contDiff_deriv_testFunction φ, φ.hasCompactSupport.deriv, by simp⟩
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := deriv_deriv_testFunction_norm_bound dφ
  set Dφ := C1VanishingMap.derivNorm φ
  set Dψ := C1VanishingMap.derivNorm ψ
  set K₁ : ℝ := 2 * K₀ + 4
  set Mη : ℝ := Mψ + |(Λ (C1VanishingMap.ofTestFunction ψ)).re| + |B| * K₁
  have hMη_nn : 0 ≤ Mη := by positivity
  obtain ⟨hx_lim, hy_lim, hη_bd, herr_lim, hstep_lim, hvanish⟩ :=
    quot_err_step_limits hx_eq hy_eq he0_div he1_div hK₀_ge1 hK₀ hMψ rfl
  set err : ℝ → ℝ := fun r ↦ (|e0 r| + |e1 r| * K₁) / r
  set step : ℝ → ℝ := fun r ↦ r * Mψ + |x r| + |y r - 1| * K₁
  have hderiv_φ_c2 : ContDiff ℝ 2 (φ : ℝ → ℝ) := φ.contDiff.of_le (by simp)
  have hderiv_dφ_c2 : ContDiff ℝ 2 (deriv (φ : ℝ → ℝ)) :=
    (contDiff_deriv_testFunction φ).of_le (by simp)
  have hlim0 : Tendsto (fun r ↦
      M₃ * step r * (Mη + err r) + M₂ * err r + M₂ * (r * Mψ) * Dψ +
      M₂ * (|x r| + |y r - 1| * K₁) * |B| + Dφ * (|e1 r| / r)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r ↦ M₃ * step r * (Mη + err r) + M₂ * err r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hstep_lim).mul (tendsto_const_nhds.add herr_lim)).add
        (tendsto_const_nhds.mul herr_lim)
    have h2 : Tendsto (fun r ↦ M₂ * (r * Mψ) * Dψ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_mul_const_nhdsWithin_zero Mψ)).mul_const Dψ
    have h3 : Tendsto (fun r ↦ M₂ * (|x r| + |y r - 1| * K₁) * |B|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hx_lim.abs.add
        ((hy_lim.sub_const 1).abs.mul_const K₁))).mul_const |B|
    have h4 : Tendsto (fun r ↦ Dφ * (|e1 r| / r)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul he1_div
    simpa using (((h1.add h2).add h3).add h4)
  intro ε hε
  filter_upwards [hlim0.eventually (gt_mem_nhds hε), hvanish, hx_eq, hy_eq] with
    r hbd ⟨hr_pos, hyh, hvan⟩ hxr hyr t
  rw [Real.dist_eq, deriv_derivMulEta_eq]
  have hy_ne : y r ≠ 0 := by linarith [(abs_le.mp hyh).1]
  rw [deriv_quotPerturbTest_eq φ ψ hr_pos.ne' hy_ne t]
  by_cases ht : K₁ < |t|
  · obtain ⟨-, h2, -, h4, h5, h6⟩ := hvan t ht
    rw [h2, h4, h5, h6]; simpa using hε
  · push Not at ht
    obtain ⟨huv_eq, he_bd, hu_t, _, hust, huv_div⟩ :=
      quot_step_bounds hMψ hη_bd hr_pos ht hxr hyr
    set u := t + r * ψ t
    set v := x r + y r * t
    have hlip_dφ := abs_deriv_sub_le_of_bound hderiv_φ_c2 hM₂
    have hy_diff : (y r - 1) / r - B = e1 r / r := by
      rw [hyr]; field_simp [hr_pos.ne']; ring
    have hsplit :
        deriv (deriv (φ : ℝ → ℝ)) t * etaTest Λ ψ t + deriv φ t * (deriv ψ t - B) -
          (r⁻¹ * (deriv φ u - deriv φ v) + deriv φ u * deriv ψ t -
            deriv φ v * ((y r - 1) / r)) =
        (r⁻¹ * (-(deriv φ u - deriv φ v - deriv (deriv (φ : ℝ → ℝ)) t * (u - v)) +
          deriv (deriv (φ : ℝ → ℝ)) t * (e0 r + e1 r * t))) +
        ((deriv φ t - deriv φ u) * deriv ψ t) +
        ((deriv φ v - deriv φ t) * B + deriv φ v * ((y r - 1) / r - B)) := by
      rw [huv_eq]; field_simp [hr_pos.ne']; ring
    have hb1 := abs_deriv_mul_eta_sub_quot_le hderiv_dφ_c2 hM₃ hr_pos (hM₂ t) hust huv_div
      he_bd (by positivity)
    have hb2 : |(deriv φ t - deriv φ u) * deriv ψ t| ≤ M₂ * (r * Mψ) * Dψ := by
      rw [abs_mul, abs_sub_comm]
      exact mul_le_mul ((hlip_dφ u t).trans (mul_le_mul_of_nonneg_left hu_t hM₂_nn))
        (C1VanishingMap.abs_deriv_le_derivNorm ψ t) (abs_nonneg _) (by positivity)
    have hDφ_nn : 0 ≤ Dφ := C1VanishingMap.derivNorm_nonneg φ
    have hb3 : |(deriv φ v - deriv φ t) * B + deriv φ v * ((y r - 1) / r - B)| ≤
        M₂ * (|x r| + |y r - 1| * K₁) * |B| + Dφ * (|e1 r| / r) := by
      calc |(deriv φ v - deriv φ t) * B + deriv φ v * ((y r - 1) / r - B)|
          ≤ |deriv φ v - deriv φ t| * |B| + |deriv φ v| * |(y r - 1) / r - B| := by
            grw [abs_add_le, abs_mul, abs_mul]
        _ ≤ (M₂ * |v - t|) * |B| + Dφ * (|e1 r| / r) := by
            gcongr
            · exact hlip_dφ v t
            · exact C1VanishingMap.abs_deriv_le_derivNorm φ v
            · rw [hy_diff, abs_div, abs_of_pos hr_pos]
        _ ≤ M₂ * (|x r| + |y r - 1| * K₁) * |B| + Dφ * (|e1 r| / r) := by gcongr
    rw [hsplit]
    calc |r⁻¹ * (-(deriv φ u - deriv φ v - deriv (deriv (φ : ℝ → ℝ)) t * (u - v)) +
            deriv (deriv (φ : ℝ → ℝ)) t * (e0 r + e1 r * t)) +
          (deriv φ t - deriv φ u) * deriv ψ t +
          ((deriv φ v - deriv φ t) * B + deriv φ v * ((y r - 1) / r - B))|
        ≤ |r⁻¹ * (-(deriv φ u - deriv φ v - deriv (deriv (φ : ℝ → ℝ)) t * (u - v)) +
              deriv (deriv (φ : ℝ → ℝ)) t * (e0 r + e1 r * t))| +
            |(deriv φ t - deriv φ u) * deriv ψ t| +
            |(deriv φ v - deriv φ t) * B + deriv φ v * ((y r - 1) / r - B)| := by
          grw [abs_add_le, abs_add_le]
      _ ≤ M₃ * step r * (Mη + err r) + M₂ * err r + M₂ * (r * Mψ) * Dψ +
            (M₂ * (|x r| + |y r - 1| * K₁) * |B| + Dφ * (|e1 r| / r)) := by gcongr
      _ < ε := by linarith

private lemma exists_uhpPt_var_identity {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) (r : ℝ) (hr_pos : 0 < r)
    (hr_lt : r * (C1VanishingMap.derivNorm ψ + 2 * C1VanishingMap.derivNorm φ + 1) < ε₀) :
    let w : ℍ := E (testPerturb (r • ψ) (by
      rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos]
      have := C1VanishingMap.derivNorm_nonneg φ
      exact (by nlinarith : r * C1VanishingMap.derivNorm ψ < ε₀).trans hε₀.2)) UpperHalfPlane.I
    (w : ℂ) = Complex.I + (r : ℂ) * Λ (C1VanishingMap.ofTestFunction ψ) + R (r • ψ) ∧
    (r : ℂ) ^ 2 * Λ (C1VanishingMap.ofTestFunction
      (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine w.im w.re φ))) =
      R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
        (w.im : ℂ) * R (C1VanishingMap.rescaleAffine w.re w.im (r • φ)) := by
  obtain ⟨-, hP2, hP3, -⟩ := isAdmissibleExtension_iff.mp hE
  have hDφ_nn : 0 ≤ C1VanishingMap.derivNorm φ := C1VanishingMap.derivNorm_nonneg φ
  have hDψ_nn : 0 ≤ C1VanishingMap.derivNorm ψ := C1VanishingMap.derivNorm_nonneg ψ
  have hrψ_lt : C1VanishingMap.derivNorm (r • ψ) < ε₀ := by
    rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos]; nlinarith
  have hrφ_lt : C1VanishingMap.derivNorm (r • φ) < ε₀ := by
    rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos]; nlinarith
  have hrψ_le1 : r * C1VanishingMap.derivNorm ψ ≤ 1 := by
    have : r * C1VanishingMap.derivNorm ψ < ε₀ := by nlinarith
    linarith [hε₀.2]
  set θ := r • ψ + r • compPerturbTest φ ψ r
  have hθ_lt : C1VanishingMap.derivNorm θ < ε₀ :=
    (derivNorm_theta_le φ ψ hr_pos.le hrψ_le1).trans_lt (by nlinarith)
  have hθ_lt1 : C1VanishingMap.derivNorm θ < 1 := hθ_lt.trans hε₀.2
  have hrψ_lt1 : C1VanishingMap.derivNorm (r • ψ) < 1 := hrψ_lt.trans hε₀.2
  have hrφ_lt1 : C1VanishingMap.derivNorm (r • φ) < 1 := hrφ_lt.trans hε₀.2
  set gr : BiLipschitzC1 := testPerturb (r • ψ) hrψ_lt1
  set fr : BiLipschitzC1 := testPerturb (r • φ) hrφ_lt1
  set w : ℍ := E gr UpperHalfPlane.I
  have hw_eq : (w : ℂ) = Complex.I + (r : ℂ) * Λ (C1VanishingMap.ofTestFunction ψ) +
      R (r • ψ) := by
    have hw0 := hE_I (r • ψ) hrψ_lt (isBiLipschitzC1_add_testFunction (r • ψ) hrψ_lt1)
    simpa [w, gr, testPerturb, map_smul, Complex.real_smul] using hw0
  refine ⟨hw_eq, ?_⟩
  have hfg : fr * gr = testPerturb θ hθ_lt1 := by
    ext t
    simp only [BiLipschitzC1.mul_apply, fr, gr, testPerturb_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply, compPerturbTest_apply, θ]
    ring
  have hLHS : (E (fr * gr) UpperHalfPlane.I : ℂ) =
      Complex.I + (r : ℂ) * Λ (C1VanishingMap.ofTestFunction ψ) +
        (r : ℂ) * Λ (C1VanishingMap.ofTestFunction (compPerturbTest φ ψ r)) + R θ := by
    rw [hfg]
    have hval := hE_I θ hθ_lt (isBiLipschitzC1_add_testFunction θ hθ_lt1)
    simpa only [θ, testPerturb, map_add, map_smul, Complex.real_smul, add_assoc] using hval
  have hRHS : (E (fr * gr) UpperHalfPlane.I : ℂ) =
      (w : ℂ) +
        (w.im : ℂ) * Λ (C1VanishingMap.ofTestFunction
          (C1VanishingMap.rescaleAffine w.re w.im (r • φ))) +
        (w.im : ℂ) * R (C1VanishingMap.rescaleAffine w.re w.im (r • φ)) := by
    rw [hP3 fr gr UpperHalfPlane.I]
    exact eq_genid_of_linear_weak_at_I hE hε₀ hE_I w (r • φ) hrφ_lt
      (isBiLipschitzC1_add_testFunction (r • φ) hrφ_lt1)
  have h_tf : (w.im : ℝ) • C1VanishingMap.rescaleAffine w.re w.im (r • φ) =
      r • C1VanishingMap.compAffine w.im w.re φ := by
    ext t
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      C1VanishingMap.rescaleAffine_apply,
      C1VanishingMap.compAffine_apply w.im_pos.ne' w.re φ t]
    rw [← mul_assoc, mul_inv_cancel₀ w.im_pos.ne', one_mul, add_comm w.re (w.im * t)]
  have h_map := congrArg (fun x ↦ Λ (C1VanishingMap.ofTestFunction x)) h_tf
  simp only [map_smul, Complex.real_smul] at h_map
  have hcomb := hLHS.symm.trans hRHS
  rw [hw_eq, h_map] at hcomb
  have hq : Λ (C1VanishingMap.ofTestFunction
        (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine w.im w.re φ))) =
      ((r : ℂ)⁻¹) * (Λ (C1VanishingMap.ofTestFunction (compPerturbTest φ ψ r)) -
        Λ (C1VanishingMap.ofTestFunction (C1VanishingMap.compAffine w.im w.re φ))) := by
    simp only [map_smul, map_sub, Complex.real_smul, Complex.ofReal_inv]
  rw [hq]
  have hsub : (r : ℂ) * (Λ (C1VanishingMap.ofTestFunction (compPerturbTest φ ψ r)) -
        Λ (C1VanishingMap.ofTestFunction (C1VanishingMap.compAffine w.im w.re φ))) =
      R (r • ψ) - R θ + (w.im : ℂ) * R (C1VanishingMap.rescaleAffine w.re w.im (r • φ)) := by
    have h0 := sub_eq_zero.mpr hcomb
    have h1 : (r : ℂ) * (Λ (C1VanishingMap.ofTestFunction (compPerturbTest φ ψ r)) -
          Λ (C1VanishingMap.ofTestFunction (C1VanishingMap.compAffine w.im w.re φ))) -
        (R (r • ψ) - R θ +
          (w.im : ℂ) * R (C1VanishingMap.rescaleAffine w.re w.im (r • φ))) = 0 := by
      calc _ = (Complex.I + (r : ℂ) * Λ (C1VanishingMap.ofTestFunction ψ) +
            (r : ℂ) * Λ (C1VanishingMap.ofTestFunction (compPerturbTest φ ψ r)) + R θ) -
            (Complex.I + (r : ℂ) * Λ (C1VanishingMap.ofTestFunction ψ) + R (r • ψ) +
              (r : ℂ) * Λ (C1VanishingMap.ofTestFunction (C1VanishingMap.compAffine w.im w.re φ)) +
              (w.im : ℂ) * R (C1VanishingMap.rescaleAffine w.re w.im (r • φ))) := by ring
        _ = 0 := h0
    exact sub_eq_zero.mp h1
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  calc (r : ℂ) ^ 2 * ((r : ℂ)⁻¹ * _) = (r : ℂ) * _ := by field_simp [hrc]
    _ = R (r • ψ) - R θ + (w.im : ℂ) * R (C1VanishingMap.rescaleAffine w.re w.im (r • φ)) := hsub

private lemma tendsto_rhs_quot_zero {ε₀ : ℝ} {Λ : C1VanishingMap →L[ℝ] ℂ}
    {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ} (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) {w : ℝ → ℍ}
    (hw_hid : ∀ r : ℝ, 0 < r →
      r * (C1VanishingMap.derivNorm ψ + 2 * C1VanishingMap.derivNorm φ + 1) < ε₀ →
      (r : ℂ) ^ 2 * Λ (C1VanishingMap.ofTestFunction (r⁻¹ • (compPerturbTest φ ψ r -
        C1VanishingMap.compAffine (w r).im (w r).re φ))) =
        R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
          ((w r).im : ℂ) * R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ)))
    (hy_lim : Tendsto (fun r ↦ (w r).im) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r ↦ Λ (C1VanishingMap.ofTestFunction
        (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine (w r).im (w r).re φ))))
      (𝓝[>] 0) (𝓝 0) := by
  set Dφ := C1VanishingMap.derivNorm φ
  set Dψ := C1VanishingMap.derivNorm ψ
  have hDφ_nn : 0 ≤ Dφ := C1VanishingMap.derivNorm_nonneg φ
  have hDψ_nn : 0 ≤ Dψ := C1VanishingMap.derivNorm_nonneg ψ
  let M : ℝ := Dψ + 2 * Dφ + 1
  have hr_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r * M < ε₀ :=
    eventually_mem_nhdsWithin.and
      ((tendsto_mul_const_nhdsWithin_zero M).eventually (gt_mem_nhds hε₀.1))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set C : ℝ := Dψ ^ 2 + (Dψ + 2 * Dφ) ^ 2 + 2 * Dφ ^ 2 + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨ε, hε, hRε⟩ := hR (δ / C) (div_pos hδ hC_pos)
  have hr_ε : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * M < ε :=
    (tendsto_mul_const_nhdsWithin_zero M).eventually (gt_mem_nhds hε.1)
  have hy_le2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (w r).im ≤ 2 := hy_lim.eventually (Iic_mem_nhds one_lt_two)
  filter_upwards [hr_small, hr_ε, hy_le2] with r ⟨hr_pos, hr_lt⟩ hr_eps hy2
  rw [dist_zero_right]
  have hrc2 : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hq_eq : Λ (C1VanishingMap.ofTestFunction (r⁻¹ • (compPerturbTest φ ψ r -
        C1VanishingMap.compAffine (w r).im (w r).re φ))) =
      (R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
        ((w r).im : ℂ) * R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ))) /
        (r : ℂ) ^ 2 :=
    eq_div_of_mul_eq hrc2 (by rw [mul_comm]; exact hw_hid r hr_pos hr_lt)
  rw [hq_eq, norm_div, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
  have h1 : C1VanishingMap.derivNorm (r • ψ) < ε := by
    rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos]; nlinarith
  have hrψ_le1 : r * Dψ ≤ 1 := by
    have : r * Dψ < ε₀ := by nlinarith
    linarith [hε₀.2]
  have h2 : C1VanishingMap.derivNorm (r • ψ + r • compPerturbTest φ ψ r) < ε :=
    (derivNorm_theta_le φ ψ hr_pos.le hrψ_le1).trans_lt (by nlinarith)
  have h3 : C1VanishingMap.derivNorm
      (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ)) < ε := by
    rw [C1VanishingMap.derivNorm_rescale_affine (w r).im_pos.ne', C1VanishingMap.derivNorm_smul,
      abs_of_pos hr_pos]
    nlinarith
  have hb1 := hRε (r • ψ) h1
  rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos, mul_pow] at hb1
  have hb2 := hRε (r • ψ + r • compPerturbTest φ ψ r) h2
  have hθ_sq : (C1VanishingMap.derivNorm (r • ψ + r • compPerturbTest φ ψ r)) ^ 2 ≤
      r ^ 2 * (Dψ + 2 * Dφ) ^ 2 := by
    have h0 := derivNorm_theta_le φ ψ hr_pos.le hrψ_le1
    have hsq := sq_le_sq' (by
      have hnn : 0 ≤ r * (Dψ + 2 * Dφ) := by positivity
      linarith [C1VanishingMap.derivNorm_nonneg (r • ψ + r • compPerturbTest φ ψ r)]) h0
    simpa only [mul_pow] using hsq
  have hb2' : ‖R (r • ψ + r • compPerturbTest φ ψ r)‖ ≤ (δ / C) * (r ^ 2 * (Dψ + 2 * Dφ) ^ 2) :=
    hb2.trans (mul_le_mul_of_nonneg_left hθ_sq (by positivity))
  have hb3 := hRε (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ)) h3
  rw [C1VanishingMap.derivNorm_rescale_affine (w r).im_pos.ne', C1VanishingMap.derivNorm_smul,
    abs_of_pos hr_pos, mul_pow] at hb3
  have hy_norm : ‖((w r).im : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (w r).im_pos]
    exact hy2
  have hsum : ‖R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
        ((w r).im : ℂ) * R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ))‖ ≤
      (δ / C) * (Dψ ^ 2 + (Dψ + 2 * Dφ) ^ 2 + 2 * Dφ ^ 2) * r ^ 2 := by
    calc ‖R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
          ((w r).im : ℂ) * R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ))‖
        ≤ ‖R (r • ψ)‖ + ‖R (r • ψ + r • compPerturbTest φ ψ r)‖ +
            ‖((w r).im : ℂ)‖ * ‖R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ))‖ := by
          grw [norm_add_le, norm_sub_le, norm_mul]
      _ ≤ (δ / C) * (r ^ 2 * Dψ ^ 2) + (δ / C) * (r ^ 2 * (Dψ + 2 * Dφ) ^ 2) +
            2 * ((δ / C) * (r ^ 2 * Dφ ^ 2)) := by gcongr
      _ = (δ / C) * (Dψ ^ 2 + (Dψ + 2 * Dφ) ^ 2 + 2 * Dφ ^ 2) * r ^ 2 := by ring
  calc ‖R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
          ((w r).im : ℂ) * R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ))‖ / r ^ 2
      ≤ ((δ / C) * (Dψ ^ 2 + (Dψ + 2 * Dφ) ^ 2 + 2 * Dφ ^ 2) * r ^ 2) / r ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = δ * ((Dψ ^ 2 + (Dψ + 2 * Dφ) ^ 2 + 2 * Dφ ^ 2) / C) := by field_simp [hr_pos.ne']
    _ < δ * 1 := by gcongr; rw [div_lt_one hC_pos]; dsimp only [C]; linarith
    _ = δ := mul_one δ

/-- **Step 2 (`\label{eq:varidentity}`, functional form)**: for all test functions
`φ, ψ : 𝓓(⊤, ℝ)`, the variational functional `Λ` annihilates `φ' * η_ψ`. -/
theorem var_identity_functional {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)) = 0 := by
  set Dφ := C1VanishingMap.derivNorm φ
  set Dψ := C1VanishingMap.derivNorm ψ
  have hDφ_nn : 0 ≤ Dφ := C1VanishingMap.derivNorm_nonneg φ
  have hDψ_nn : 0 ≤ Dψ := C1VanishingMap.derivNorm_nonneg ψ
  let M : ℝ := Dψ + 2 * Dφ + 1
  let w : ℝ → ℍ := fun r ↦
    if hr : 0 < r ∧ r * M < ε₀ then
      E (testPerturb (r • ψ) (by
        rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr.1]
        exact (by nlinarith [hr.1, hr.2] : r * Dψ < ε₀).trans hε₀.2)) UpperHalfPlane.I
    else UpperHalfPlane.I
  have hw : ∀ r : ℝ, 0 < r → r * M < ε₀ →
      (w r : ℂ) = Complex.I + (r : ℂ) * Λ (C1VanishingMap.ofTestFunction ψ) + R (r • ψ) ∧
      (r : ℂ) ^ 2 * Λ (C1VanishingMap.ofTestFunction
        (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine (w r).im (w r).re φ))) =
        R (r • ψ) - R (r • ψ + r • compPerturbTest φ ψ r) +
          ((w r).im : ℂ) * R (C1VanishingMap.rescaleAffine (w r).re (w r).im (r • φ)) := by
    intro r hr_pos hr_lt
    dsimp only [w]
    split_ifs with hr_if
    · exact exists_uhpPt_var_identity hE hε₀ hE_I φ ψ r hr_pos hr_lt
    · exact absurd ⟨hr_pos, hr_lt⟩ hr_if
  let x : ℝ → ℝ := fun r ↦ (w r).re
  let y : ℝ → ℝ := fun r ↦ (w r).im
  let e0 : ℝ → ℝ := fun r ↦ (R (r • ψ)).re
  let e1 : ℝ → ℝ := fun r ↦ (R (r • ψ)).im
  have hr_small : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r * M < ε₀ :=
    eventually_mem_nhdsWithin.and
      ((tendsto_mul_const_nhdsWithin_zero M).eventually (gt_mem_nhds hε₀.1))
  have hR_psi_div : Tendsto (fun r ↦ ‖R (r • ψ)‖ / r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨ε, hε, hRε⟩ := hR (δ / (Dψ ^ 2 + 1)) (by positivity)
    filter_upwards [eventually_mem_nhdsWithin,
      (tendsto_mul_const_nhdsWithin_zero Dψ).eventually (gt_mem_nhds hε.1)] with r hr_pos hr_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h2 := hRε (r • ψ) (by rwa [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos])
    rw [C1VanishingMap.derivNorm_smul, abs_of_pos hr_pos, mul_pow] at h2
    have h3 : ‖R (r • ψ)‖ / r ^ 2 ≤ (δ / (Dψ ^ 2 + 1)) * Dψ ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]; linarith
    exact h3.trans_lt (by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith)
  have he_div : ∀ (g : ℝ → ℝ), (∀ r, |g r| ≤ ‖R (r • ψ)‖) →
      Tendsto (fun r ↦ |g r| / r) (𝓝[>] 0) (𝓝 0) := fun g hg ↦ by
    refine squeeze_zero' (eventually_mem_nhdsWithin.mono fun r hr_pos ↦
      div_nonneg (abs_nonneg _) hr_pos.le) (eventually_mem_nhdsWithin.mono fun r hr_pos ↦ ?_)
      (by simpa using hR_psi_div.mul tendsto_nhdsWithin_id_zero :
        Tendsto (fun r ↦ (‖R (r • ψ)‖ / r ^ 2) * r) (𝓝[>] 0) (𝓝 0))
    calc |g r| / r ≤ ‖R (r • ψ)‖ / r := div_le_div_of_nonneg_right (hg r) hr_pos.le
      _ = (‖R (r • ψ)‖ / r ^ 2) * r := by field_simp [hr_pos.ne']
  have he0_div := he_div e0 fun r ↦ Complex.abs_re_le_norm _
  have he1_div := he_div e1 fun r ↦ Complex.abs_im_le_norm _
  have hx_eq : ∀ᶠ r in 𝓝[>] 0, x r = r * (Λ (C1VanishingMap.ofTestFunction ψ)).re + e0 r :=
    hr_small.mono fun r ⟨hr1, hr2⟩ ↦ by
      simpa [x, e0, UpperHalfPlane.coe_re] using congrArg Complex.re (hw r hr1 hr2).1
  have hy_eq : ∀ᶠ r in 𝓝[>] 0,
      y r = 1 + r * (Λ (C1VanishingMap.ofTestFunction ψ)).im + e1 r :=
    hr_small.mono fun r ⟨hr1, hr2⟩ ↦ by
      simpa [y, e1, UpperHalfPlane.coe_im] using congrArg Complex.im (hw r hr1 hr2).1
  have hLHS_lim : Tendsto (fun r ↦ Λ (C1VanishingMap.ofTestFunction
        (r⁻¹ • (compPerturbTest φ ψ r - C1VanishingMap.compAffine (y r) (x r) φ))))
      (𝓝[>] 0) (𝓝 (Λ (C1VanishingMap.ofTestFunction (derivMulEta Λ φ ψ)))) :=
    (Λ.continuous.tendsto _).comp <|
      (C1VanishingMap.tendsto_iff_tendstoUniformly).mpr
        ⟨tendstoUniformly_quotTest_val hx_eq hy_eq he0_div he1_div,
          tendstoUniformly_quotTest_deriv hx_eq hy_eq he0_div he1_div⟩
  have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 1) := by
    have he1_lim := tendsto_zero_of_abs_div_tendsto_zero he1_div
    exact (by simpa using (tendsto_const_nhds.add
        (tendsto_mul_const_nhdsWithin_zero _)).add he1_lim :
      Tendsto (fun r ↦ 1 + r * (Λ (C1VanishingMap.ofTestFunction ψ)).im + e1 r)
        (𝓝[>] 0) (𝓝 1)).congr' (hy_eq.mono fun r hr ↦ hr.symm)
  exact tendsto_nhds_unique hLHS_lim
    (tendsto_rhs_quot_zero hε₀ hR φ ψ (fun r hr1 hr2 ↦ (hw r hr1 hr2).2) hy_lim)

/-- **Step 2 (`\label{eq:varidentity}`, measure form)**: when `Λ = complexDualPairing ν μ`,
`∫ φ' η_ψ dν + i ∫ (φ' η_ψ)' dμ = 0` for all `φ, ψ : 𝓓(⊤, ℝ)`. -/
theorem var_identity_measures {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)} {ε₀ : ℝ}
    {Λ : C1VanishingMap →L[ℝ] ℂ} {R : 𝓓((⊤ : Opens ℝ), ℝ) → ℂ}
    {ν μ : ComplexMeasure ℝ}
    (hE : IsAdmissibleExtension E) (hε₀ : ε₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hE_I : ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)), C1VanishingMap.derivNorm φ < ε₀ →
      ∀ (hf : IsBiLipschitzC1 (fun x ↦ x + φ x)),
        (E ⟨fun x ↦ x + φ x, hf⟩ UpperHalfPlane.I : ℂ) =
          Complex.I + Λ (C1VanishingMap.ofTestFunction φ) + R φ)
    (hR : ∀ c > 0, ∃ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ (φ : 𝓓((⊤ : Opens ℝ), ℝ)),
      C1VanishingMap.derivNorm φ < ε → ‖R φ‖ ≤ c * (C1VanishingMap.derivNorm φ) ^ 2)
    (hΛ : C1VanishingMap.complexDualPairing ν μ = Λ)
    (φ ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    (∫ᵛ t, (derivMulEta Λ φ ψ t : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) +
      Complex.I * ∫ᵛ t, ((deriv (derivMulEta Λ φ ψ) t : ℝ) : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0 := by
  have h := var_identity_functional hE hε₀ hE_I hR φ ψ
  rw [← hΛ] at h ⊢
  rwa [C1VanishingMap.complexDualPairing_ofTestFunction] at h

end Step2

end Papers.arxiv_2409_19805
