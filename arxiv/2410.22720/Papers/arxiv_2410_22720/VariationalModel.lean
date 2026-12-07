module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei
   Zhang, "Amplitude Expansion Phase Field Crystal (APFC) Modeling based Efficient Dislocation
   Simulations using Fourier Pseudospectral Method", arXiv:2410.22720 (v3),
   https://arxiv.org/abs/2410.22720, DOI: https://doi.org/10.1007/s10915-026-03376-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.TrigonometricInterpolation
public import Papers.arxiv_2410_22720.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# APFC Envelope Laplacian, Variational Derivative, and Energy Dissipation

Formalization of the Section 2 envelope operator identities and the Appendix B.1 variational
derivation and energy dissipation law for the Amplitude Expansion Phase Field Crystal (APFC) model
of `arXiv:2410.22720v3`:

1. Exact envelope Laplacian identities for modulated plane waves `η(r) e^{i k · r}`, their complex
   conjugates, and the reconstructed atomic density `apfcDensity`, together with a concrete smooth
   counterexample (`apfcPrintedLaplacian_ne_laplacian`) to the sign misprint in the conjugate sum
   of Eq. (5).
2. Expanded APFC free-energy identities matching Eq. (41) (`apfcEnergy_expanded_eq`,
   `apfcEnergy_expanded_split_eq`).
3. Pointwise Wirtinger-Gateaux derivatives of the 2D triangular and 3D BCC symmetry potentials
   (`hasDerivAt_triCrystalSymmetry_symPotential`, `hasDerivAt_bccCrystalSymmetry_symPotential`),
   Gateaux consistency (`IsGateauxConsistent`), and a concrete counterexample
   (`bccLiteralPrintedPotential_deriv_ne`) for the typographical monomial in
   `bccLiteralPrintedPotential`.
4. Formal periodic self-adjointness of `apfcSigmaOp` on `NumericalAnalysis.torusBox d`
   (`integral_torusBox_apfcSigmaOp_mul_conj`), the functional Gateaux variational derivative of
   `apfcEnergy` (`hasDerivAt_apfcEnergy_torusBox`), and the APFC energy dissipation law along
   smooth `2π`-periodic solutions (`hasDerivAt_apfcEnergy_along_apfcRhs`,
   `hasDerivAt_apfcEnergy_of_isApfcSolutionOn`).
-/

public section

namespace Papers.arxiv_2410_22720

open scoped InnerProductSpace Laplacian Pointwise
open MeasureTheory

/-! ### 1. Envelope Laplacian Identity (Eq. (5)) and Conjugate-Sign Counterexample -/

private lemma hasFDerivAt_exp_I_inner {d : ℕ} (k r : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k).smulRight
        (Complex.I * Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)))) r := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    (Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k)).smulRight
      Complex.I
  have hL : (fun x ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) = fun x ↦ Complex.exp (L x) := by
    ext x; simp [L, mul_comm]
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (Complex.exp (L r)) |>.restrictScalars ℝ) (L r) :=
    (Complex.hasDerivAt_exp (L r)).hasFDerivAt.restrictScalars ℝ
  rw [hL]
  refine (hexp.comp r L.hasFDerivAt).congr_fderiv ?_
  ext v; simp [L, Complex.real_smul, mul_assoc, mul_left_comm, mul_comm]

private lemma contDiff_exp_I_inner {d : ℕ} {n : WithTop ℕ∞} (k : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ n (fun x ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) k)
  exact Complex.contDiff_exp.comp (contDiff_const.mul L.contDiff)

private lemma fderiv_exp_I_inner_val {d : ℕ} (k r v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) r v =
      Complex.I * (⟪k, v⟫_ℝ : ℂ) * Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) := by
  rw [(hasFDerivAt_exp_I_inner k r).fderiv]
  simp [Complex.real_smul, mul_assoc, mul_left_comm, mul_comm]

private lemma fderiv_mul_exp_I_inner_apply {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d) → ℂ} {r : EuclideanSpace ℝ (Fin d)}
    (hη : DifferentiableAt ℝ η r) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x ↦ η x * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) r v =
      (fderiv ℝ η r v + Complex.I * (⟪k, v⟫_ℝ : ℂ) * η r) *
        Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) := by
  rw [fderiv_fun_mul hη (hasFDerivAt_exp_I_inner k r).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_exp_I_inner_val]
  ring

/-- Envelope Laplacian identity for a single modulated plane wave:
`Δ (η(r) e^{i k · r}) = e^{i k · r} (Δ η(r) + 2 i Df(r)(k) - ‖k‖² η(r))`. -/
theorem laplacian_mul_exp_I_inner {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : ContDiff ℝ 2 η)
    (r : EuclideanSpace ℝ (Fin d)) :
    Δ (fun x ↦ η x * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) r =
      Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) * apfcLinOp k η r := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  let f : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ η x * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))
  have hf_d1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    (hη.mul (contDiff_exp_I_inner k)).fderiv_right (m := 1) (by norm_num)
  have hη_d1 : ContDiff ℝ 1 (fderiv ℝ η) := hη.fderiv_right (m := 1) (by norm_num)
  have hf_d2 : DifferentiableAt ℝ (fderiv ℝ f) r := hf_d1.differentiable (by norm_num) r
  have hη_d2 : DifferentiableAt ℝ (fderiv ℝ η) r := hη_d1.differentiable (by norm_num) r
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf_d2]
  have hterm : ∀ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) r (b i) =
        (fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) r (b i) +
          2 * Complex.I * (⟪k, b i⟫_ℝ : ℂ) * fderiv ℝ η r (b i) -
          ((⟪k, b i⟫_ℝ : ℂ) ^ 2) * η r) *
          Complex.exp (Complex.I * (⟪k, r⟫_ℝ : ℂ)) := by
    intro i
    have hfun : (fun y ↦ fderiv ℝ f y (b i)) =
        fun y ↦ (fderiv ℝ η y (b i) + Complex.I * (⟪k, b i⟫_ℝ : ℂ) * η y) *
          Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) :=
      funext fun y ↦ fderiv_mul_exp_I_inner_apply k (hη.differentiable (by norm_num) y) (b i)
    rw [hfun]
    have h1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ η y (b i)) r :=
      (ContinuousLinearMap.apply ℝ ℂ (b i)).differentiableAt.comp r hη_d2
    have h2 : DifferentiableAt ℝ (fun y ↦ (Complex.I * (⟪k, b i⟫_ℝ : ℂ)) * η y) r :=
      (hη.differentiable (by norm_num) r).const_mul _
    have hg_diff : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ η y (b i) + Complex.I * (⟪k, b i⟫_ℝ : ℂ) * η y) r := h1.add h2
    rw [fderiv_mul_exp_I_inner_apply k hg_diff (b i)]
    congr 1
    have hfd : fderiv ℝ (fun y ↦ fderiv ℝ η y (b i) + Complex.I * (⟪k, b i⟫_ℝ : ℂ) * η y) r (b i) =
        fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) r (b i) +
          Complex.I * (⟪k, b i⟫_ℝ : ℂ) * fderiv ℝ η r (b i) := by
      change fderiv ℝ ((fun y ↦ fderiv ℝ η y (b i)) +
        fun y ↦ (Complex.I * (⟪k, b i⟫_ℝ : ℂ)) * η y) r (b i) = _
      rw [fderiv_add h1 h2, add_apply, fderiv_const_mul (hη.differentiable (by norm_num) r),
        smul_apply, smul_eq_mul]
    rw [hfd]
    linear_combination ((⟪k, b i⟫_ℝ : ℂ) ^ 2) * η r * Complex.I_sq
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hlap : ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ η y (b i)) r (b i) = Δ η r :=
    (TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hη_d2).symm
  have hgrad : ∑ i : Fin d, 2 * Complex.I * (⟪k, b i⟫_ℝ : ℂ) * fderiv ℝ η r (b i) =
      2 * Complex.I * fderiv ℝ η r k := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hlin : ∀ i : Fin d,
        (⟪k, b i⟫_ℝ : ℂ) * fderiv ℝ η r (b i) = fderiv ℝ η r (⟪b i, k⟫_ℝ • b i) := fun i ↦ by
      rw [map_smul, real_inner_comm, Complex.real_smul]
    simp_rw [hlin, ← map_sum, b.sum_repr' k]
  have hnorm : ∑ i : Fin d, ((⟪k, b i⟫_ℝ : ℂ) ^ 2) * η r = (‖k‖ ^ 2 : ℂ) * η r := by
    rw [← Finset.sum_mul]
    congr 1
    have hsq : ∑ i : Fin d, ⟪k, b i⟫_ℝ ^ 2 = ‖k‖ ^ 2 := by
      simpa only [real_inner_comm k, Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right k
    exact_mod_cast hsq
  rw [hlap, hgrad, hnorm, apfcLinOp_apply, apfcSigmaOp_apply, mul_comm]

/-- Explicit action of complex conjugation on `apfcLinOp k η r`: conjugation flips the sign of the
advective `2 i k · ∇` term to `-2 i k · ∇`. -/
theorem conj_apfcLinOp_eq {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    (η : EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (apfcLinOp k η r) =
      Δ (fun x ↦ starRingEnd ℂ (η x)) r -
        2 * Complex.I * fderiv ℝ (fun x ↦ starRingEnd ℂ (η x)) r k -
        (‖k‖ ^ 2 : ℂ) * starRingEnd ℂ (η r) := by
  have hlap : starRingEnd ℂ (Δ η r) = Δ (fun x ↦ starRingEnd ℂ (η x)) r :=
    (congrFun (InnerProductSpace.laplacian_CLE_comp_left (l := Complex.conjCLE) (f := η)) r).symm
  have hfd : starRingEnd ℂ (fderiv ℝ η r k) =
      fderiv ℝ (fun x ↦ starRingEnd ℂ (η x)) r k :=
    (congrArg (fun L ↦ L k)
      (ContinuousLinearEquiv.comp_fderiv Complex.conjCLE (f := η) (x := r))).symm
  rw [apfcLinOp_apply, apfcSigmaOp_apply, map_sub, map_add, map_mul, map_mul, map_mul, hlap, hfd]
  simp only [Complex.conj_I, map_ofNat, Complex.conj_ofReal, map_pow]
  ring

/-- Envelope Laplacian identity for the conjugate plane wave `conj(η(r)) e^{-i k · r}`. -/
theorem laplacian_conj_mul_exp_neg_I_inner {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {η : EuclideanSpace ℝ (Fin d) → ℂ} (hη : ContDiff ℝ 2 η)
    (r : EuclideanSpace ℝ (Fin d)) :
    Δ (fun x ↦ starRingEnd ℂ (η x) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) r =
      Complex.exp (-Complex.I * (⟪k, r⟫_ℝ : ℂ)) * starRingEnd ℂ (apfcLinOp k η r) := by
  have hfun : (fun x ↦ starRingEnd ℂ (η x) * Complex.exp (-Complex.I * (⟪k, x⟫_ℝ : ℂ))) =
      Complex.conjCLE ∘ (fun x ↦ η x * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
    ext x; simp only [Function.comp_apply, Complex.conjCLE_apply, map_mul, ← Complex.exp_conj]
    congr 2; simp
  rw [hfun, InnerProductSpace.laplacian_CLE_comp_left, Function.comp_apply,
    laplacian_mul_exp_I_inner k hη r, Complex.conjCLE_apply, map_mul, ← Complex.exp_conj]
  congr 2; simp

private lemma laplacian_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℂ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i))
    (r : EuclideanSpace ℝ (Fin d)) :
    Δ (fun x ↦ ∑ i ∈ s, f i x) r = ∑ i ∈ s, Δ (f i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ContDiff ℝ 2 (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : ContDiff ℝ 2 (fun x ↦ ∑ i ∈ s, f i x) := ContDiff.sum hfs
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [heq, (hfa.contDiffAt (x := r)).laplacian_add (hsum.contDiffAt (x := r)),
      Finset.sum_insert ha, ih hfs]

/-- Exact envelope Laplacian expansion of `apfcDensity` (repairing the sign of `2 i k_j · ∇` in
the conjugate sum of Eq. (5)). -/
theorem laplacian_apfcDensity_coe_complex {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    {nZero : EuclideanSpace ℝ (Fin d) → ℝ} {η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    (hn : ContDiff ℝ 2 nZero) (hη : ∀ j, ContDiff ℝ 2 (η j))
    (r : EuclideanSpace ℝ (Fin d)) :
    (Δ (apfcDensity k nZero η) r : ℂ) =
      (Δ nZero r : ℂ) + ∑ j : Fin M,
        (Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) * apfcLinOp (k j) (η j) r +
          Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) *
            starRingEnd ℂ (apfcLinOp (k j) (η j) r)) := by
  have h1 : ∀ j, ContDiff ℝ 2 (fun x ↦ η j x * Complex.exp (Complex.I * (⟪k j, x⟫_ℝ : ℂ))) :=
    fun j ↦ (hη j).mul (contDiff_exp_I_inner (k j))
  have h2 : ∀ j, ContDiff ℝ 2
      (fun x ↦ starRingEnd ℂ (η j x) * Complex.exp (-Complex.I * (⟪k j, x⟫_ℝ : ℂ))) := fun j ↦ by
    have hc : ContDiff ℝ 2 (fun x ↦ starRingEnd ℂ (η j x)) :=
      Complex.conjCLE.contDiff.comp (hη j)
    have he : ContDiff ℝ 2 (fun x ↦ Complex.exp (-Complex.I * (⟪k j, x⟫_ℝ : ℂ))) := by
      simpa [neg_mul] using (contDiff_exp_I_inner (-k j))
    exact hc.mul he
  let term : Fin M → EuclideanSpace ℝ (Fin d) → ℂ := fun j x ↦
    η j x * Complex.exp (Complex.I * (⟪k j, x⟫_ℝ : ℂ)) +
      starRingEnd ℂ (η j x) * Complex.exp (-Complex.I * (⟪k j, x⟫_ℝ : ℂ))
  have hterm_cd : ∀ j : Fin M, ContDiff ℝ 2 (term j) := fun j ↦ (h1 j).add (h2 j)
  have hn_c : ContDiff ℝ 2 (Complex.ofRealCLM ∘ nZero) := Complex.ofRealCLM.contDiff.comp hn
  have hsum_cd : ContDiff ℝ 2 (fun x ↦ ∑ j : Fin M, term j x) := ContDiff.sum fun j _ ↦ hterm_cd j
  have hd_cd : ContDiff ℝ 2 (apfcDensity k nZero η) := by
    have heq : apfcDensity k nZero η =
        Complex.reCLM ∘ ((Complex.ofRealCLM ∘ nZero) + fun x ↦ ∑ j : Fin M, term j x) := by
      ext x; exact (congrArg Complex.re (apfcDensity_coe_complex k nZero η x)).trans
        (by simp [term, Function.comp_apply])
    rw [heq]; exact Complex.reCLM.contDiff.comp (hn_c.add hsum_cd)
  have hcoe : (Δ (apfcDensity k nZero η) r : ℂ) =
      Δ (Complex.ofRealCLM ∘ apfcDensity k nZero η) r :=
    ((hd_cd.contDiffAt (x := r)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)).symm
  have hfun : Complex.ofRealCLM ∘ apfcDensity k nZero η =
      (Complex.ofRealCLM ∘ nZero) + fun x ↦ ∑ j : Fin M, term j x :=
    funext (apfcDensity_coe_complex k nZero η)
  rw [hcoe, hfun, (hn_c.contDiffAt (x := r)).laplacian_add (hsum_cd.contDiffAt (x := r)),
    (hn.contDiffAt (x := r)).laplacian_CLM_comp_left (l := Complex.ofRealCLM),
    Function.comp_apply, Complex.ofRealCLM_apply,
    laplacian_finset_sum Finset.univ (fun j _ ↦ hterm_cd j) r]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change Δ ((fun x ↦ η j x * Complex.exp (Complex.I * (⟪k j, x⟫_ℝ : ℂ))) +
      fun x ↦ starRingEnd ℂ (η j x) * Complex.exp (-Complex.I * (⟪k j, x⟫_ℝ : ℂ))) r = _
  rw [((h1 j).contDiffAt (x := r)).laplacian_add ((h2 j).contDiffAt (x := r)),
    laplacian_mul_exp_I_inner (k j) (hη j) r, laplacian_conj_mul_exp_neg_I_inner (k j) (hη j) r]

/-- Literal right-hand side printed in Eq. (5) (`template.tex`, line 184), where the conjugate sum
applies `+2 i k_j · ∇` (`apfcLinOp (k j)`) instead of `-2 i k_j · ∇` to `conj(η_j)`. -/
noncomputable def apfcPrintedLaplacian {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ j : Fin M,
    (Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) * apfcLinOp (k j) (η j) r +
      Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) *
        apfcLinOp (k j) (fun x ↦ starRingEnd ℂ (η j x)) r)

theorem apfcPrintedLaplacian_def {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) :
    apfcPrintedLaplacian k η = fun r ↦ ∑ j : Fin M,
      (Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) * apfcLinOp (k j) (η j) r +
        Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) *
          apfcLinOp (k j) (fun x ↦ starRingEnd ℂ (η j x)) r) := by rfl

@[simp]
theorem apfcPrintedLaplacian_apply {d M : ℕ} (k : Fin M → EuclideanSpace ℝ (Fin d))
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcPrintedLaplacian k η r = ∑ j : Fin M,
      (Complex.exp (Complex.I * (⟪k j, r⟫_ℝ : ℂ)) * apfcLinOp (k j) (η j) r +
        Complex.exp (-Complex.I * (⟪k j, r⟫_ℝ : ℂ)) *
          apfcLinOp (k j) (fun x ↦ starRingEnd ℂ (η j x)) r) := by rfl

/-- Concrete smooth counterexample to the literal printed Eq. (5): for `d = 1`, `M = 1`,
`k 0 = e_0`, `nZero = 0`, and smooth linear envelope `η 0 r = r 0`, `apfcPrintedLaplacian k η 0`
has imaginary part `4 ≠ 0` and therefore disagrees with `(Δ (apfcDensity k 0 η) 0 : ℂ)`. -/
theorem apfcPrintedLaplacian_ne_laplacian :
    let k : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 1
    let η : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℂ := fun _ r ↦ (r 0 : ℂ)
    ContDiff ℝ 2 (η 0) ∧
      (apfcPrintedLaplacian k η 0).im = 4 ∧
      apfcPrintedLaplacian k η 0 ≠ (Δ (apfcDensity k 0 η) 0 : ℂ) := by
  intro k η
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 0)
  have hηL : η 0 = L := by ext r; simp [η, L]
  have hcd : ContDiff ℝ 2 (η 0) := by rw [hηL]; exact L.contDiff
  have hconj : (fun x ↦ starRingEnd ℂ (η 0 x)) = η 0 := by ext x; simp [η]
  have hfd : fderiv ℝ (η 0) 0 (k 0) = 1 := by rw [hηL, L.fderiv]; simp [L, k]
  have hlap : Δ (η 0) 0 = 0 := by
    have hfd_const : fderiv ℝ (η 0) = Function.const (EuclideanSpace ℝ (Fin 1)) L := by
      ext x v; rw [hηL, L.fderiv, Function.const_apply]
    rw [TauCeti.laplacian_eq_traceL, hfd_const, fderiv_const, Pi.zero_apply, map_zero]
  have hval : apfcPrintedLaplacian k η 0 = 4 * Complex.I := by
    rw [apfcPrintedLaplacian_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hconj, inner_zero_right, Complex.ofReal_zero, mul_zero, mul_zero, Complex.exp_zero, one_mul,
      apfcLinOp_apply, apfcSigmaOp_apply, hlap, hfd]
    have hη0 : η 0 0 = 0 := by simp [η]
    rw [hη0]; ring
  refine ⟨hcd, by rw [hval]; simp, fun heq ↦ ?_⟩
  have him := congrArg Complex.im heq; rw [hval] at him; simp at him

/-! ### 2. Appendix B.1: Energy Expansion, Symmetry Potentials, and Gateaux Consistency -/

private lemma mul_conj_re_eq_norm_sq (z : ℂ) : (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Expanded form of `apfcEnergy` matching Eq. (41) (`eqn:Fexpan`), substituting
`A² = 2 ∑ j, ‖η_j‖²` and `A⁴ = 4 (∑ j, η_j η_j*)²`. -/
theorem apfcEnergy_expanded_eq (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ) :
    apfcEnergy p S Ω η =
      (volume.real Ω)⁻¹ * ∫ r in Ω,
        (p.bZero * ∑ j : Fin M, ‖η j r‖ ^ 2 +
          3 * p.coeffV * (∑ j : Fin M, (η j r * starRingEnd ℂ (η j r)).re) ^ 2 +
          ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (η j) r‖ ^ 2 -
            3 * p.coeffV / 2 * ‖η j r‖ ^ 4) +
          S.symPotential p (fun j ↦ η j r)) := by
  rw [apfcEnergy_apply]; congr 2; ext r
  simp_rw [amplitudeSq_apply, mul_conj_re_eq_norm_sq]; ring

/-- Split two-integral form of Eq. (41) (`eqn:Fexpan`, `template.tex` lines 916-917) separating the
universal elastic-quartic energy from the lattice-symmetry potential integral. -/
theorem apfcEnergy_expanded_split_eq (p : PfcCoefficients) {d M : ℕ} (S : CrystalSymmetry d M)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    (h_bulk : IntegrableOn (fun r ↦
      p.bZero * ∑ j : Fin M, ‖η j r‖ ^ 2 +
        3 * p.coeffV * (∑ j : Fin M, (η j r * starRingEnd ℂ (η j r)).re) ^ 2 +
        ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (η j) r‖ ^ 2 -
          3 * p.coeffV / 2 * ‖η j r‖ ^ 4)) Ω)
    (h_sym : IntegrableOn (fun r ↦ S.symPotential p (fun j ↦ η j r)) Ω) :
    apfcEnergy p S Ω η =
      (volume.real Ω)⁻¹ * (∫ r in Ω,
        (p.bZero * ∑ j : Fin M, ‖η j r‖ ^ 2 +
          3 * p.coeffV * (∑ j : Fin M, (η j r * starRingEnd ℂ (η j r)).re) ^ 2 +
          ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (η j) r‖ ^ 2 -
            3 * p.coeffV / 2 * ‖η j r‖ ^ 4))) +
        (volume.real Ω)⁻¹ * ∫ r in Ω, S.symPotential p (fun j ↦ η j r) := by
  rw [apfcEnergy_expanded_eq, integral_add h_bulk h_sym, mul_add]

/-- Consistency predicate recording that `S.symPotential` is `C¹`, `S.symVarDeriv` is continuous,
and they satisfy the real Wirtinger-Gateaux derivative identity
`d/ds f^s(z + s w)|_{s=0} = 2 ∑ j, Re((δf^s / δη_j*)(z) · conj(w_j))`. -/
def IsGateauxConsistent {d M : ℕ} (S : CrystalSymmetry d M) : Prop :=
  ∀ p : PfcCoefficients,
    ContDiff ℝ 1 (S.symPotential p) ∧
      (∀ j : Fin M, Continuous (S.symVarDeriv p j)) ∧
      ∀ z w : Fin M → ℂ,
        HasDerivAt (fun s : ℝ ↦ S.symPotential p (z + s • w))
          (2 * ∑ j : Fin M, (S.symVarDeriv p j z * starRingEnd ℂ (w j)).re) 0

theorem isGateauxConsistent_def {d M : ℕ} (S : CrystalSymmetry d M) :
    IsGateauxConsistent S =
      (∀ p : PfcCoefficients,
        ContDiff ℝ 1 (S.symPotential p) ∧
          (∀ j : Fin M, Continuous (S.symVarDeriv p j)) ∧
          ∀ z w : Fin M → ℂ,
            HasDerivAt (fun s : ℝ ↦ S.symPotential p (z + s • w))
              (2 * ∑ j : Fin M, (S.symVarDeriv p j z * starRingEnd ℂ (w j)).re) 0) := by rfl

@[simp]
theorem isGateauxConsistent_iff {d M : ℕ} (S : CrystalSymmetry d M) :
    IsGateauxConsistent S ↔
      ∀ p : PfcCoefficients,
        ContDiff ℝ 1 (S.symPotential p) ∧
          (∀ j : Fin M, Continuous (S.symVarDeriv p j)) ∧
          ∀ z w : Fin M → ℂ,
            HasDerivAt (fun s : ℝ ↦ S.symPotential p (z + s • w))
              (2 * ∑ j : Fin M, (S.symVarDeriv p j z * starRingEnd ℂ (w j)).re) 0 := by rfl

private lemma hasDerivAt_add_fn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' g' : F} {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ f τ + g τ) (f' + g') s := hf.add hg

private lemma hasDerivAt_sub_fn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {f' g' : F} {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ f τ - g τ) (f' - g') s := hf.sub hg

private lemma hasDerivAt_mul_fn {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    {f g : ℝ → A} {f' g' : A} {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ f τ * g τ) (f' * g s + f s * g') s := hf.mul hg

private lemma hasDerivAt_const_mul_fn {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (c : A) {f : ℝ → A} {f' : A} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ ↦ c * f τ) (c * f') s := hf.const_mul c

private lemma hasDerivAt_conj {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ starRingEnd ℂ (g τ)) (starRingEnd ℂ g') s :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hg

private lemma hasDerivAt_re {g : ℝ → ℂ} {g' : ℂ} {s : ℝ} (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ (g τ).re) g'.re s :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hg

private lemma hasDerivAt_pi_line {M : ℕ} (z w : Fin M → ℂ) (j : Fin M) :
    HasDerivAt (fun s : ℝ ↦ (z + s • w) j) (w j) 0 := by
  simpa [Pi.add_apply, Pi.smul_apply, Complex.real_smul] using
    hasDerivAt_add_fn (hasDerivAt_const (0 : ℝ) (z j))
      (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (w j))

private lemma hasDerivAt_conj_pi_line {M : ℕ} (z w : Fin M → ℂ) (j : Fin M) :
    HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ ((z + s • w) j)) (starRingEnd ℂ (w j)) 0 :=
  hasDerivAt_conj (hasDerivAt_pi_line z w j)

/-- Pointwise Wirtinger-Gateaux derivative of `triCrystalSymmetry.symPotential`. -/
theorem hasDerivAt_triCrystalSymmetry_symPotential (p : PfcCoefficients) (z w : Fin 3 → ℂ) :
    HasDerivAt (fun s : ℝ ↦ triCrystalSymmetry.symPotential p (z + s • w))
      (2 * ∑ j : Fin 3, (triCrystalSymmetry.symVarDeriv p j z * starRingEnd ℂ (w j)).re) 0 := by
  simp_rw [triCrystalSymmetry_symPotential]; let d := hasDerivAt_pi_line z w
  have hprod := hasDerivAt_mul_fn (hasDerivAt_mul_fn (d 0) (d 1)) (d 2)
  have hre := hasDerivAt_re (hasDerivAt_add_fn hprod (hasDerivAt_conj hprod))
  refine (hasDerivAt_const_mul_fn (-2 * p.gamma) hre).congr_deriv ?_
  rw [Fin.sum_univ_three]; simp only [triCrystalSymmetry_symVarDeriv]
  rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide,
    show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide,
    show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]
  simp only [zero_smul, add_zero,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1} : Finset (Fin 3))),
    Finset.prod_singleton, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]; ring

/-- The 2D triangular crystal symmetry configuration is Gateaux-consistent. -/
theorem isGateauxConsistent_triCrystalSymmetry : IsGateauxConsistent triCrystalSymmetry := by
  intro p
  refine ⟨?_, ?_, hasDerivAt_triCrystalSymmetry_symPotential p⟩
  · rw [funext (triCrystalSymmetry_symPotential p)]
    have hc : ∀ i : Fin 3, ContDiff ℝ 1 (fun z : Fin 3 → ℂ ↦ z i) :=
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).contDiff
    have hprod : ContDiff ℝ 1 (fun z : Fin 3 → ℂ ↦ z 0 * z 1 * z 2) :=
      ((hc 0).mul (hc 1)).mul (hc 2)
    exact contDiff_const.mul
      (Complex.reCLM.contDiff.comp (hprod.add (Complex.conjCLE.contDiff.comp hprod)))
  · intro j
    rw [funext (triCrystalSymmetry_symVarDeriv p j)]
    fun_prop

/-- Pointwise Wirtinger-Gateaux derivative of `bccCrystalSymmetry.symPotential` (Eqs. (43a)-(43b),
matching all six `bccSymmetryVarDeriv` components). -/
theorem hasDerivAt_bccCrystalSymmetry_symPotential (p : PfcCoefficients)
    (z w : Fin 6 → ℂ) :
    HasDerivAt (fun s : ℝ ↦ bccCrystalSymmetry.symPotential p (z + s • w))
      (2 * ∑ j : Fin 6, (bccCrystalSymmetry.symVarDeriv p j z * starRingEnd ℂ (w j)).re) 0 := by
  simp_rw [bccCrystalSymmetry_symPotential, bccSymmetryPotential_apply]
  let d := hasDerivAt_pi_line z w
  let c := hasDerivAt_conj_pi_line z w
  have hw3 := hasDerivAt_add_fn
    (hasDerivAt_add_fn
      (hasDerivAt_add_fn (hasDerivAt_mul_fn (hasDerivAt_mul_fn (c 0) (d 1)) (d 3))
        (hasDerivAt_mul_fn (hasDerivAt_mul_fn (c 1) (d 2)) (d 4)))
      (hasDerivAt_mul_fn (hasDerivAt_mul_fn (c 2) (d 0)) (d 5)))
    (hasDerivAt_mul_fn (hasDerivAt_mul_fn (c 3) (c 4)) (c 5))
  have hw4 := hasDerivAt_add_fn
    (hasDerivAt_add_fn
      (hasDerivAt_mul_fn (hasDerivAt_mul_fn (hasDerivAt_mul_fn (d 0) (c 2)) (c 3)) (c 4))
      (hasDerivAt_mul_fn (hasDerivAt_mul_fn (hasDerivAt_mul_fn (d 1) (c 0)) (c 4)) (c 5)))
    (hasDerivAt_mul_fn (hasDerivAt_mul_fn (hasDerivAt_mul_fn (d 2) (c 1)) (c 5)) (c 3))
  have hre3 := hasDerivAt_const_mul_fn (-2 * p.gamma)
    (hasDerivAt_re (hasDerivAt_add_fn hw3 (hasDerivAt_conj hw3)))
  have hre4 := hasDerivAt_const_mul_fn (6 * p.coeffV)
    (hasDerivAt_re (hasDerivAt_add_fn hw4 (hasDerivAt_conj hw4)))
  refine (hasDerivAt_add_fn hre3 hre4).congr_deriv ?_
  rw [Fin.sum_univ_six]
  simp only [zero_smul, add_zero, bccCrystalSymmetry_symVarDeriv, bccSymmetryVarDeriv_zero,
    bccSymmetryVarDeriv_one, bccSymmetryVarDeriv_two, bccSymmetryVarDeriv_three,
    bccSymmetryVarDeriv_four, bccSymmetryVarDeriv_five, Complex.add_re, Complex.mul_re,
    Complex.mul_im, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- The 3D BCC crystal symmetry configuration is Gateaux-consistent. -/
theorem isGateauxConsistent_bccCrystalSymmetry : IsGateauxConsistent bccCrystalSymmetry := by
  intro p
  refine ⟨?_, ?_, hasDerivAt_bccCrystalSymmetry_symPotential p⟩
  · rw [bccCrystalSymmetry_symPotential, funext (bccSymmetryPotential_apply p)]
    have hc : ∀ i : Fin 6, ContDiff ℝ 1 (fun z : Fin 6 → ℂ ↦ z i) :=
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℂ) i).contDiff
    have hcc : ∀ i : Fin 6, ContDiff ℝ 1 (fun z : Fin 6 → ℂ ↦ starRingEnd ℂ (z i)) :=
      fun i ↦ Complex.conjCLE.contDiff.comp (hc i)
    have hw3 : ContDiff ℝ 1 (fun z : Fin 6 → ℂ ↦
        starRingEnd ℂ (z 0) * z 1 * z 3 + starRingEnd ℂ (z 1) * z 2 * z 4 +
          starRingEnd ℂ (z 2) * z 0 * z 5 +
          starRingEnd ℂ (z 3) * starRingEnd ℂ (z 4) * starRingEnd ℂ (z 5)) :=
      ((((hcc 0).mul (hc 1)).mul (hc 3)).add (((hcc 1).mul (hc 2)).mul (hc 4))).add
        (((hcc 2).mul (hc 0)).mul (hc 5)) |>.add (((hcc 3).mul (hcc 4)).mul (hcc 5))
    have hw4 : ContDiff ℝ 1 (fun z : Fin 6 → ℂ ↦
        z 0 * starRingEnd ℂ (z 2) * starRingEnd ℂ (z 3) * starRingEnd ℂ (z 4) +
          z 1 * starRingEnd ℂ (z 0) * starRingEnd ℂ (z 4) * starRingEnd ℂ (z 5) +
          z 2 * starRingEnd ℂ (z 1) * starRingEnd ℂ (z 5) * starRingEnd ℂ (z 3)) :=
      (((((hc 0).mul (hcc 2)).mul (hcc 3)).mul (hcc 4)).add
        ((((hc 1).mul (hcc 0)).mul (hcc 4)).mul (hcc 5))).add
        ((((hc 2).mul (hcc 1)).mul (hcc 5)).mul (hcc 3))
    exact (contDiff_const.mul
      (Complex.reCLM.contDiff.comp (hw3.add (Complex.conjCLE.contDiff.comp hw3)))).add
      (contDiff_const.mul
        (Complex.reCLM.contDiff.comp (hw4.add (Complex.conjCLE.contDiff.comp hw4))))
  · intro j; rw [bccCrystalSymmetry_symVarDeriv]; fin_cases j
    · change Continuous (bccSymmetryVarDeriv p 0); rw [funext (bccSymmetryVarDeriv_zero p)]
      fun_prop
    · change Continuous (bccSymmetryVarDeriv p 1); rw [funext (bccSymmetryVarDeriv_one p)]; fun_prop
    · change Continuous (bccSymmetryVarDeriv p 2); rw [funext (bccSymmetryVarDeriv_two p)]; fun_prop
    · change Continuous (bccSymmetryVarDeriv p 3); rw [funext (bccSymmetryVarDeriv_three p)]
      fun_prop
    · change Continuous (bccSymmetryVarDeriv p 4); rw [funext (bccSymmetryVarDeriv_four p)]
      fun_prop
    · change Continuous (bccSymmetryVarDeriv p 5); rw [funext (bccSymmetryVarDeriv_five p)]
      fun_prop

/-- Erratum counterexample for `bccLiteralPrintedPotential`: whenever `p.gamma ≠ 0`, the literal
printed potential (with non-resonant monomial `conj(z₀) z₁ z₂`) has directional derivative
`-4 * p.gamma ≠ 0` at `z = ![0, 1, 1, 0, 0, 0]` along `w = ![1, 0, 0, 0, 0, 0]`, whereas
`2 ∑ j, Re(bccSymmetryVarDeriv p j z · conj(w_j)) = 0`. -/
theorem bccLiteralPrintedPotential_deriv_ne (p : PfcCoefficients) (hγ : p.gamma ≠ 0) :
    ∃ z w : Fin 6 → ℂ,
      HasDerivAt (fun s : ℝ ↦ bccLiteralPrintedPotential p (z + s • w)) (-4 * p.gamma) 0 ∧
        2 * ∑ j : Fin 6, (bccSymmetryVarDeriv p j z * starRingEnd ℂ (w j)).re = 0 ∧
        deriv (fun s : ℝ ↦ bccLiteralPrintedPotential p (z + s • w)) 0 ≠
          2 * ∑ j : Fin 6, (bccSymmetryVarDeriv p j z * starRingEnd ℂ (w j)).re := by
  let z : Fin 6 → ℂ := ![0, 1, 1, 0, 0, 0]
  let w : Fin 6 → ℂ := ![1, 0, 0, 0, 0, 0]
  have hlin : (fun s : ℝ ↦ bccLiteralPrintedPotential p (z + s • w)) =
      fun s : ℝ ↦ -4 * p.gamma * s := by
    ext s; rw [bccLiteralPrintedPotential_apply]
    simp only [z, w, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    simp [Complex.ofReal_re]; ring
  have hrhs : 2 * ∑ j : Fin 6, (bccSymmetryVarDeriv p j z * starRingEnd ℂ (w j)).re = 0 := by
    rw [Fin.sum_univ_six]; simp [z, w]
  have hd : HasDerivAt (fun s : ℝ ↦ -4 * p.gamma * s) (-4 * p.gamma) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-4 * p.gamma)
  refine ⟨z, w, by rwa [hlin], hrhs, ?_⟩
  rw [hlin, hd.deriv, hrhs]; exact mul_ne_zero (by norm_num) hγ

/-- Benchmark-parameter instantiation of `bccLiteralPrintedPotential_deriv_ne`. -/
theorem bccLiteralPrintedPotential_deriv_ne_benchmarkPfc :
    ∃ z w : Fin 6 → ℂ,
      deriv (fun s : ℝ ↦ bccLiteralPrintedPotential benchmarkPfc (z + s • w)) 0 ≠
        2 * ∑ j : Fin 6, (bccSymmetryVarDeriv benchmarkPfc j z * starRingEnd ℂ (w j)).re := by
  obtain ⟨z, w, _, _, hne⟩ :=
    bccLiteralPrintedPotential_deriv_ne benchmarkPfc (by simp [benchmarkPfc_gamma])
  exact ⟨z, w, hne⟩

/-! ### 3. Periodic Self-Adjointness of `apfcSigmaOp`, Gateaux Derivative, and Dissipation -/

private lemma hasDerivAt_comp_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x w : E}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • w)) (fderiv ℝ f x w) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • w) := by simpa using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

private lemma integrableOn_torusBox_of_continuous {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] {f : EuclideanSpace ℝ (Fin d) → E} (hf : Continuous f) :
    IntegrableOn f (NumericalAnalysis.torusBox d) :=
  hf.continuousOn.integrableOn_compact (NumericalAnalysis.isCompact_torusBox d)

private lemma setIntegral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {A : Set α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, IntegrableOn (f i) A μ) :
    (∫ x in A, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in A, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_s : ∀ i ∈ s, IntegrableOn (f i) A μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_sum : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A μ := by
      clear ih ha hf; induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simpa [Finset.sum_insert hb, Pi.add_def] using
          (hf_s b (Finset.mem_insert_self b t)).add
            (iht fun i hi ↦ hf_s i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hf_sum, ih hf_s]

private lemma smul_two_pi_unitCube_eq_torusBox {d : ℕ} :
    (2 * Real.pi) • {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} =
      NumericalAnalysis.torusBox d := by
  rw [NumericalAnalysis.torusBox_def]; ext x
  simp only [Set.mem_smul_set, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨?_, fun hx ↦ ⟨(2 * Real.pi)⁻¹ • x, fun i ↦ ?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ i; simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (by positivity) (hy i).1,
      (mul_le_mul_of_nonneg_left (hy i).2 (by positivity)).trans_eq (mul_one _)⟩
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg (by positivity) (hx i).1,
      (inv_mul_le_iff₀ (by positivity)).mpr (by linarith [(hx i).2])⟩
  · ext i; simp only [PiLp.smul_apply, smul_eq_mul]; field_simp

private lemma integral_unitAddTorus_eq_torusBox_aux {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℂ) (g : UnitAddTorus (Fin d) → ℂ)
    (hg : ∀ y : Fin d → ℝ,
      g (fun i ↦ (y i : UnitAddCircle)) = F (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i))) :
    ∫ z : UnitAddTorus (Fin d), g z =
      ((2 * Real.pi) ^ d)⁻¹ • ∫ x in NumericalAnalysis.torusBox d, F x := by
  have h1 : ∫ z : UnitAddTorus (Fin d), g z =
      ∫ y : Fin d → ℝ in {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1},
        g (fun i ↦ (y i : UnitAddCircle)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (UnitAddTorus.integral_preimage g 0).trans (by simp [Set.mem_Ioc])
  rw [h1]; simp_rw [hg]
  have hmeas_eq : (volume : Measure (Fin d → ℝ)).restrict {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1} =
      (volume : Measure (Fin d → ℝ)).restrict {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [show {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1} =
        Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 by
          ext; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi],
      show {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 by
          ext; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi],
      MeasureTheory.volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    congr 1; funext _; exact restrict_Ioc_eq_restrict_Icc
  rw [hmeas_eq]
  let cubeE : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have htoLp_eq : ∫ y : Fin d → ℝ in {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1},
        F (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i)) =
      ∫ x in cubeE, F ((2 * Real.pi) • x) := by
    have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' cubeE =
        {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := rfl
    rw [← hpre, ← MeasurePreserving.setIntegral_preimage_emb (PiLp.volume_preserving_toLp (Fin d))
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun x ↦ F ((2 * Real.pi) • x)) cubeE]; rfl
  rw [htoLp_eq, Measure.setIntegral_comp_smul_of_pos volume F cubeE
    (by positivity : 0 < 2 * Real.pi), finrank_euclideanSpace_fin,
    smul_two_pi_unitCube_eq_torusBox]

private lemma integral_torusBox_fderiv_eq_zero {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℂ}
    (hF_per : NumericalAnalysis.IsTwoPiPeriodic F) (hF : ContDiff ℝ 1 F)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ r in NumericalAnalysis.torusBox d, fderiv ℝ F r w = 0 := by
  let F' : EuclideanSpace ℝ (Fin d) → ℂ := fun r ↦ fderiv ℝ F r w
  have hF'_cont : Continuous F' :=
    (ContinuousLinearMap.apply ℝ ℂ w).continuous.comp (hF.continuous_fderiv one_ne_zero)
  have hF'_per : NumericalAnalysis.IsTwoPiPeriodic F' :=
    (NumericalAnalysis.isTwoPiPeriodic_iff).mpr fun x m ↦
      congrArg (fun L ↦ L w) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hF_per.fderiv x m)
  let G : (Fin d → ℝ) → ℂ := fun y ↦ F (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i))
  let G' : (Fin d → ℝ) → ℂ := fun y ↦ F' (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i))
  have hscale_cont : Continuous (fun y : Fin d → ℝ ↦ WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i)) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
  have hscale_add : ∀ (y : Fin d → ℝ) (m : Fin d → ℤ),
      WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (y i + (m i : ℝ))) =
        WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i) +
          WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ)) := fun y m ↦ by ext i; simp [mul_add]
  have hG_per : ∀ m : Fin d → ℤ, Function.Periodic G (fun i ↦ (m i : ℝ)) := fun m y ↦ by
    dsimp [G]; rw [hscale_add, NumericalAnalysis.isTwoPiPeriodic_iff.mp hF_per]
  have hG'_per : ∀ m : Fin d → ℤ, Function.Periodic G' (fun i ↦ (m i : ℝ)) := fun m y ↦ by
    dsimp [G']; rw [hscale_add, NumericalAnalysis.isTwoPiPeriodic_iff.mp hF'_per]
  obtain ⟨f, hf_cont, hf_eq⟩ :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (hF.continuous.comp hscale_cont) hG_per
  obtain ⟨g, hg_cont, hg_eq⟩ :=
    TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq (hF'_cont.comp hscale_cont) hG'_per
  let w' : Fin d → ℝ := fun i ↦ w i / (2 * Real.pi)
  have hfg : ∀ z : UnitAddTorus (Fin d),
      HasDerivAt (fun t : ℝ ↦ f (z + fun i ↦ ((t * w' i : ℝ) : UnitAddCircle))) (g z) 0 := by
    intro z; obtain ⟨y, rfl⟩ := TauCeti.UnitAddTorus.surjective_coe z
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i)
    have hfun : (fun t : ℝ ↦ f ((fun i ↦ (y i : UnitAddCircle)) +
          fun i ↦ ((t * w' i : ℝ) : UnitAddCircle))) = fun t : ℝ ↦ F (x + t • w) := by
      ext t
      rw [show ((fun i ↦ (y i : UnitAddCircle)) + fun i ↦ ((t * w' i : ℝ) : UnitAddCircle)) =
          fun i ↦ (((y i + t * w' i : ℝ)) : UnitAddCircle) from
        funext fun i ↦ (AddCircle.coe_add (1 : ℝ) (y i) (t * w' i)).symm, hf_eq]
      dsimp [G, x, w']; congr 1; ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp
    rw [hfun, hg_eq y]
    exact hasDerivAt_comp_line (hF.differentiable one_ne_zero x)
  have hzero := TauCeti.UnitAddTorus.mFourierCoeff_eq_smul_of_hasDerivAt hf_cont hg_cont hfg 0
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    zero_smul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero,
    UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul] at hzero
  rw [integral_unitAddTorus_eq_torusBox_aux F' g hg_eq] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero (by positivity))

private lemma isTwoPiPeriodic_conj {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : NumericalAnalysis.IsTwoPiPeriodic u) :
    NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ starRingEnd ℂ (u r)) :=
  (NumericalAnalysis.isTwoPiPeriodic_iff).mpr fun x m ↦
    congrArg (starRingEnd ℂ) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hu x m)

private lemma integral_torusBox_fderiv_mul_conj {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu_per : NumericalAnalysis.IsTwoPiPeriodic u)
    (hv_per : NumericalAnalysis.IsTwoPiPeriodic v)
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (w : EuclideanSpace ℝ (Fin d)) :
    ∫ r in NumericalAnalysis.torusBox d, fderiv ℝ u r w * starRingEnd ℂ (v r) =
      -∫ r in NumericalAnalysis.torusBox d, u r * starRingEnd ℂ (fderiv ℝ v r w) := by
  let vConj : EuclideanSpace ℝ (Fin d) → ℂ := fun r ↦ starRingEnd ℂ (v r)
  have hvConj_cd : ContDiff ℝ 1 vConj := Complex.conjCLE.contDiff.comp hv
  have hvConj_per : NumericalAnalysis.IsTwoPiPeriodic vConj := isTwoPiPeriodic_conj hv_per
  have hzero := integral_torusBox_fderiv_eq_zero (hu_per.mul hvConj_per) (hu.mul hvConj_cd) w
  have hfd : ∀ r : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (u * vConj) r w =
        fderiv ℝ u r w * starRingEnd ℂ (v r) + u r * starRingEnd ℂ (fderiv ℝ v r w) := fun r ↦ by
    have hc : fderiv ℝ vConj r w = starRingEnd ℂ (fderiv ℝ v r w) :=
      congrArg (fun L ↦ L w) (ContinuousLinearEquiv.comp_fderiv Complex.conjCLE (f := v) (x := r))
    change fderiv ℝ (fun x ↦ u x * vConj x) r w = _
    rw [fderiv_fun_mul (hu.differentiable one_ne_zero r) (hvConj_cd.differentiable one_ne_zero r)]
    simp only [add_apply, smul_apply, smul_eq_mul, hc, vConj]; ring
  simp_rw [hfd] at hzero
  have hint1 : IntegrableOn (fun r ↦ fderiv ℝ u r w * starRingEnd ℂ (v r))
      (NumericalAnalysis.torusBox d) :=
    integrableOn_torusBox_of_continuous (((ContinuousLinearMap.apply ℝ ℂ w).continuous.comp
      (hu.continuous_fderiv one_ne_zero)).mul (Complex.continuous_conj.comp hv.continuous))
  have hint2 : IntegrableOn (fun r ↦ u r * starRingEnd ℂ (fderiv ℝ v r w))
      (NumericalAnalysis.torusBox d) :=
    integrableOn_torusBox_of_continuous (hu.continuous.mul (Complex.continuous_conj.comp
      ((ContinuousLinearMap.apply ℝ ℂ w).continuous.comp (hv.continuous_fderiv one_ne_zero))))
  rw [integral_add hint1 hint2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Formal periodic self-adjointness of the covariant envelope operator
`apfcSigmaOp k = Δ + 2 i k · ∇` on `NumericalAnalysis.torusBox d` for `2π`-periodic `C²` fields. -/
theorem integral_torusBox_apfcSigmaOp_mul_conj {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {u v : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu_per : NumericalAnalysis.IsTwoPiPeriodic u)
    (hv_per : NumericalAnalysis.IsTwoPiPeriodic v)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ∫ r in NumericalAnalysis.torusBox d, apfcSigmaOp k u r * starRingEnd ℂ (v r) =
      ∫ r in NumericalAnalysis.torusBox d, u r * starRingEnd ℂ (apfcSigmaOp k v r) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu_d1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hv_d1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (m := 1) (by norm_num)
  have hui_cd : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ u y (b i)) :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℂ (b i)).contDiff.comp hu_d1
  have hvi_cd : ∀ i, ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (b i)) :=
    fun i ↦ (ContinuousLinearMap.apply ℝ ℂ (b i)).contDiff.comp hv_d1
  have hlap : ∫ r in NumericalAnalysis.torusBox d, Δ u r * starRingEnd ℂ (v r) =
      ∫ r in NumericalAnalysis.torusBox d, u r * starRingEnd ℂ (Δ v r) := by
    have hu_lap : ∀ r, Δ u r = ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) r (b i) :=
      fun r ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hu_d1.differentiable one_ne_zero r)
    have hv_lap : ∀ r, Δ v r = ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) r (b i) :=
      fun r ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hv_d1.differentiable one_ne_zero r)
    simp_rw [hu_lap, hv_lap, Finset.sum_mul, map_sum, Finset.mul_sum]
    have hintL : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
        (fun r ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) r (b i) * starRingEnd ℂ (v r))
        (NumericalAnalysis.torusBox d) := fun i _ ↦
      integrableOn_torusBox_of_continuous
        (((ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp
          ((hui_cd i).continuous_fderiv one_ne_zero)).mul
            (Complex.continuous_conj.comp hv.continuous))
    have hintR : ∀ i ∈ (Finset.univ : Finset (Fin d)), IntegrableOn
        (fun r ↦ u r * starRingEnd ℂ (fderiv ℝ (fun y ↦ fderiv ℝ v y (b i)) r (b i)))
        (NumericalAnalysis.torusBox d) := fun i _ ↦
      integrableOn_torusBox_of_continuous (hu.continuous.mul (Complex.continuous_conj.comp
        ((ContinuousLinearMap.apply ℝ ℂ (b i)).continuous.comp
          ((hvi_cd i).continuous_fderiv one_ne_zero))))
    rw [setIntegral_finset_sum Finset.univ hintL, setIntegral_finset_sum Finset.univ hintR]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_per : NumericalAnalysis.IsTwoPiPeriodic (fun y ↦ fderiv ℝ u y (b i)) :=
      (NumericalAnalysis.isTwoPiPeriodic_iff).mpr fun x m ↦
        congrArg (fun L ↦ L (b i)) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hu_per.fderiv x m)
    have hvi_per : NumericalAnalysis.IsTwoPiPeriodic (fun y ↦ fderiv ℝ v y (b i)) :=
      (NumericalAnalysis.isTwoPiPeriodic_iff).mpr fun x m ↦
        congrArg (fun L ↦ L (b i)) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hv_per.fderiv x m)
    rw [integral_torusBox_fderiv_mul_conj hui_per hv_per (hui_cd i) (hv.of_le one_le_two) (b i),
      integral_torusBox_fderiv_mul_conj hu_per hvi_per (hu.of_le one_le_two) (hvi_cd i) (b i),
      neg_neg]
  have hadv : ∫ r in NumericalAnalysis.torusBox d,
        (2 * Complex.I * fderiv ℝ u r k) * starRingEnd ℂ (v r) =
      ∫ r in NumericalAnalysis.torusBox d,
        u r * starRingEnd ℂ (2 * Complex.I * fderiv ℝ v r k) := by
    have hL : (fun r ↦ (2 * Complex.I * fderiv ℝ u r k) * starRingEnd ℂ (v r)) =
        fun r ↦ (2 * Complex.I) * (fderiv ℝ u r k * starRingEnd ℂ (v r)) := by ext r; ring
    have hR : (fun r ↦ u r * starRingEnd ℂ (2 * Complex.I * fderiv ℝ v r k)) =
        fun r ↦ (-2 * Complex.I) * (u r * starRingEnd ℂ (fderiv ℝ v r k)) := by
      ext r; simp only [map_mul, Complex.conj_I, map_ofNat]; ring
    rw [hL, hR, integral_const_mul, integral_const_mul,
      integral_torusBox_fderiv_mul_conj hu_per hv_per (hu.of_le one_le_two)
        (hv.of_le one_le_two) k]
    ring
  have hint_lapL : IntegrableOn (fun r ↦ Δ u r * starRingEnd ℂ (v r))
      (NumericalAnalysis.torusBox d) :=
    integrableOn_torusBox_of_continuous
      (hu.continuous_laplacian.mul (Complex.continuous_conj.comp hv.continuous))
  have hint_advL : IntegrableOn (fun r ↦ (2 * Complex.I * fderiv ℝ u r k) * starRingEnd ℂ (v r))
      (NumericalAnalysis.torusBox d) :=
    integrableOn_torusBox_of_continuous
      (((continuous_const (y := 2 * Complex.I)).mul
        ((ContinuousLinearMap.apply ℝ ℂ k).continuous.comp
          (hu.continuous_fderiv (by norm_num)))).mul (Complex.continuous_conj.comp hv.continuous))
  have hint_lapR : IntegrableOn (fun r ↦ u r * starRingEnd ℂ (Δ v r))
      (NumericalAnalysis.torusBox d) :=
    integrableOn_torusBox_of_continuous
      (hu.continuous.mul (Complex.continuous_conj.comp hv.continuous_laplacian))
  have hint_advR : IntegrableOn (fun r ↦ u r * starRingEnd ℂ (2 * Complex.I * fderiv ℝ v r k))
      (NumericalAnalysis.torusBox d) :=
    integrableOn_torusBox_of_continuous
      (hu.continuous.mul (Complex.continuous_conj.comp
        ((continuous_const (y := 2 * Complex.I)).mul
          ((ContinuousLinearMap.apply ℝ ℂ k).continuous.comp
            (hv.continuous_fderiv (by norm_num))))))
  simp_rw [apfcSigmaOp_apply, add_mul, map_add, mul_add]
  rw [integral_add hint_lapL hint_advL, integral_add hint_lapR hint_advR, hlap, hadv]

private lemma continuous_sum_finset {X ι E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_norm_sq_complex {g : ℝ → ℂ} {g' : ℂ} {s : ℝ}
    (hg : HasDerivAt g g' s) :
    HasDerivAt (fun τ ↦ ‖g τ‖ ^ 2) (2 * (g s * starRingEnd ℂ g').re) s := by
  have heq : (fun τ ↦ ‖g τ‖ ^ 2) = fun τ ↦ (g τ * starRingEnd ℂ (g τ)).re :=
    funext fun τ ↦ (mul_conj_re_eq_norm_sq (g τ)).symm
  rw [heq]
  refine (hasDerivAt_re (hasDerivAt_mul_fn hg (hasDerivAt_conj hg))).congr_deriv ?_
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_symPotential_curve {d M : ℕ} {S : CrystalSymmetry d M}
    (hS : IsGateauxConsistent S) (p : PfcCoefficients)
    {z : ℝ → Fin M → ℂ} {z' : Fin M → ℂ} {s : ℝ}
    (hz : ∀ j, HasDerivAt (fun τ ↦ z τ j) (z' j) s) :
    HasDerivAt (fun τ ↦ S.symPotential p (z τ))
      (2 * ∑ j : Fin M, (S.symVarDeriv p j (z s) * starRingEnd ℂ (z' j)).re) s := by
  obtain ⟨hcd, _, hgat⟩ := (isGateauxConsistent_iff S).mp hS p
  have hdiff : DifferentiableAt ℝ (S.symPotential p) (z s) := hcd.differentiable one_ne_zero (z s)
  have hfd_eq : fderiv ℝ (S.symPotential p) (z s) z' =
      2 * ∑ j : Fin M, (S.symVarDeriv p j (z s) * starRingEnd ℂ (z' j)).re :=
    (hasDerivAt_comp_line hdiff).unique (hgat (z s) z')
  have hz_sum : HasDerivAt
      (fun τ ↦ ∑ j : Fin M, ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) j (z τ j))
      (∑ j : Fin M, ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) j (z' j)) s :=
    HasDerivAt.fun_sum fun j _ ↦
      (ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt s (hz j)
  have h1 : (fun τ ↦ ∑ j : Fin M, ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) j (z τ j)) =
      z := by ext τ i; simp [ContinuousLinearMap.single_apply, Pi.single_apply]
  have h2 : (∑ j : Fin M, ContinuousLinearMap.single ℝ (fun _ : Fin M ↦ ℂ) j (z' j)) = z' := by
    ext i; simp [ContinuousLinearMap.single_apply, Pi.single_apply]
  rw [h1, h2] at hz_sum
  rw [← hfd_eq]
  exact hdiff.hasFDerivAt.comp_hasDerivAt s hz_sum

private lemma contDiff_apfcSigmaOp {d : ℕ} {n m : WithTop ℕ∞} (k : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ n u) (hm : m + 2 ≤ n) :
    ContDiff ℝ m (apfcSigmaOp k u) := by
  have hlap : ContDiff ℝ m (Δ u) := hu.laplacian hm
  have hd1 : ContDiff ℝ (m + 1) (fderiv ℝ u) :=
    hu.fderiv_right (by simpa [add_assoc, one_add_one_eq_two] using hm)
  have hfd : ContDiff ℝ m (fun r ↦ fderiv ℝ u r k) :=
    ((ContinuousLinearMap.apply ℝ ℂ k).contDiff.comp hd1).of_le le_self_add
  rw [apfcSigmaOp_def]
  exact hlap.add (contDiff_const.mul hfd)

private lemma isTwoPiPeriodic_apfcSigmaOp {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : NumericalAnalysis.IsTwoPiPeriodic u)
    (hu : ContDiff ℝ 2 u) :
    NumericalAnalysis.IsTwoPiPeriodic (apfcSigmaOp k u) := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hu_d1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  rw [NumericalAnalysis.isTwoPiPeriodic_iff]
  intro x m
  let T : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))
  have hlap_x : Δ u (x + T) = Δ u x := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hu_d1.differentiable one_ne_zero (x + T)),
      TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hu_d1.differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_per : NumericalAnalysis.IsTwoPiPeriodic (fun y ↦ fderiv ℝ u y (b i)) := by
      rw [NumericalAnalysis.isTwoPiPeriodic_iff]
      exact fun z n ↦
        congrArg (fun L ↦ L (b i)) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hu_per.fderiv z n)
    exact congrArg (fun L ↦ L (b i)) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hui_per.fderiv x m)
  have hfd_x : fderiv ℝ u (x + T) k = fderiv ℝ u x k :=
    congrArg (fun L ↦ L k) (NumericalAnalysis.isTwoPiPeriodic_iff.mp hu_per.fderiv x m)
  simp only [apfcSigmaOp_apply, T] at hlap_x hfd_x ⊢
  rw [hlap_x, hfd_x]

private noncomputable def apfcCurveIntegrand {d M : ℕ} (p : PfcCoefficients)
    (S : CrystalSymmetry d M) (γ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (s : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  p.bZero / 2 * amplitudeSq (fun j ↦ γ j r s) +
    3 * p.coeffV / 4 * amplitudeSq (fun j ↦ γ j r s) ^ 2 +
    ∑ j : Fin M, (p.bX * ‖apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x s) r‖ ^ 2 -
      3 * p.coeffV / 2 * ‖γ j r s‖ ^ 4) +
    S.symPotential p (fun j ↦ γ j r s)

private noncomputable def apfcCurveIntegrandDeriv {d M : ℕ} (p : PfcCoefficients)
    (S : CrystalSymmetry d M) (γ φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ)
    (s : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * ∑ j : Fin M,
    (p.bZero * (γ j r s * starRingEnd ℂ (φ j r s)).re +
      3 * p.coeffV * (amplitudeSq (fun l ↦ γ l r s) - ‖γ j r s‖ ^ 2) *
        (γ j r s * starRingEnd ℂ (φ j r s)).re +
      p.bX * (apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x s) r *
        starRingEnd ℂ (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x s) r)).re +
      (S.symVarDeriv p j (fun l ↦ γ l r s) * starRingEnd ℂ (φ j r s)).re)

private lemma hasDerivAt_apfcCurveIntegrand {d M : ℕ} (p : PfcCoefficients)
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {γ φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    {s : ℝ} {r : EuclideanSpace ℝ (Fin d)}
    (hγ : ∀ j, HasDerivAt (fun τ ↦ γ j r τ) (φ j r s) s)
    (hσ : ∀ j, HasDerivAt (fun τ ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x τ) r)
      (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x s) r) s) :
    HasDerivAt (fun τ ↦ apfcCurveIntegrand p S γ τ r)
      (apfcCurveIntegrandDeriv p S γ φ s r) s := by
  let a : Fin M → ℝ := fun j ↦ (γ j r s * starRingEnd ℂ (φ j r s)).re
  let A2 : ℝ := amplitudeSq (fun l ↦ γ l r s)
  have hnorm2 : ∀ j, HasDerivAt (fun τ ↦ ‖γ j r τ‖ ^ 2) (2 * a j) s :=
    fun j ↦ hasDerivAt_norm_sq_complex (hγ j)
  have hamp : HasDerivAt (fun τ ↦ amplitudeSq (fun j ↦ γ j r τ))
      (2 * ∑ j : Fin M, 2 * a j) s := by
    simp_rw [amplitudeSq_apply]
    exact hasDerivAt_const_mul_fn 2 (HasDerivAt.fun_sum fun j _ ↦ hnorm2 j)
  have hamp2 : HasDerivAt (fun τ ↦ amplitudeSq (fun j ↦ γ j r τ) ^ 2)
      (2 * A2 * (2 * ∑ j : Fin M, 2 * a j)) s := by
    have heq : (fun τ ↦ amplitudeSq (fun j ↦ γ j r τ) ^ 2) =
        fun τ ↦ amplitudeSq (fun j ↦ γ j r τ) * amplitudeSq (fun j ↦ γ j r τ) :=
      funext fun _ ↦ sq _
    rw [heq]
    exact (hasDerivAt_mul_fn hamp hamp).congr_deriv (by dsimp [A2]; ring)
  have hnorm4 : ∀ j, HasDerivAt (fun τ ↦ ‖γ j r τ‖ ^ 4)
      (2 * ‖γ j r s‖ ^ 2 * (2 * a j)) s := fun j ↦ by
    have heq : (fun τ ↦ ‖γ j r τ‖ ^ 4) = fun τ ↦ ‖γ j r τ‖ ^ 2 * ‖γ j r τ‖ ^ 2 := by ext τ; ring
    rw [heq]
    exact (hasDerivAt_mul_fn (hnorm2 j) (hnorm2 j)).congr_deriv (by ring)
  have hsigma2 : ∀ j, HasDerivAt
      (fun τ ↦ ‖apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x τ) r‖ ^ 2)
      (2 * (apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x s) r *
        starRingEnd ℂ (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x s) r)).re) s :=
    fun j ↦ hasDerivAt_norm_sq_complex (hσ j)
  have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    hasDerivAt_sub_fn (hasDerivAt_const_mul_fn p.bX (hsigma2 j))
      (hasDerivAt_const_mul_fn (3 * p.coeffV / 2) (hnorm4 j))
  have htot := hasDerivAt_add_fn
    (hasDerivAt_add_fn
      (hasDerivAt_add_fn (hasDerivAt_const_mul_fn (p.bZero / 2) hamp)
        (hasDerivAt_const_mul_fn (3 * p.coeffV / 4) hamp2))
      hsum_d)
    (hasDerivAt_symPotential_curve hS p hγ)
  refine htot.congr_deriv ?_
  dsimp [apfcCurveIntegrandDeriv, a, A2]
  rw [← Finset.mul_sum]
  have hlin : p.bZero / 2 * (2 * (2 * ∑ j : Fin M, a j)) +
      3 * p.coeffV / 4 * (2 * amplitudeSq (fun l ↦ γ l r s) * (2 * (2 * ∑ j : Fin M, a j))) =
      ∑ j : Fin M, (2 * p.bZero * a j +
        6 * p.coeffV * amplitudeSq (fun l ↦ γ l r s) * a j) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hlin, Finset.mul_sum (Finset.univ : Finset (Fin M)) _ 2,
    Finset.mul_sum (Finset.univ : Finset (Fin M)) _ 2, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma integral_apfcCurveIntegrandDeriv_eq {d M : ℕ} (p : PfcCoefficients)
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {γ φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {t : ℝ}
    (hη_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ γ j r t))
    (hψ_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ φ j r t))
    (hη_cd : ∀ j, ContDiff ℝ 4 (fun r ↦ γ j r t))
    (hψ_cd : ∀ j, ContDiff ℝ 2 (fun r ↦ φ j r t)) :
    ∫ r in NumericalAnalysis.torusBox d, apfcCurveIntegrandDeriv p S γ φ t r =
      2 * ∫ r in NumericalAnalysis.torusBox d,
        ∑ j : Fin M,
          (apfcVarDeriv p S (fun l x ↦ γ l x t) j r * starRingEnd ℂ (φ j r t)).re := by
  obtain ⟨_, hS_var_cont, _⟩ := (isGateauxConsistent_iff S).mp hS p
  let Ω := NumericalAnalysis.torusBox d
  let alg : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun j r ↦
    p.bZero * (γ j r t * starRingEnd ℂ (φ j r t)).re +
      3 * p.coeffV * (amplitudeSq (fun l ↦ γ l r t) - ‖γ j r t‖ ^ 2) *
        (γ j r t * starRingEnd ℂ (φ j r t)).re +
      (S.symVarDeriv p j (fun l ↦ γ l r t) * starRingEnd ℂ (φ j r t)).re
  let term1 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun j r ↦
    alg j r + p.bX * (apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x t) r *
      starRingEnd ℂ (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x t) r)).re
  let term2 : Fin M → EuclideanSpace ℝ (Fin d) → ℝ := fun j r ↦
    (apfcVarDeriv p S (fun l x ↦ γ l x t) j r * starRingEnd ℂ (φ j r t)).re
  have hF't_eq : apfcCurveIntegrandDeriv p S γ φ t = fun r ↦ 2 * ∑ j : Fin M, term1 j r := by
    ext r; dsimp [apfcCurveIntegrandDeriv, term1, alg]; congr 1; exact Finset.sum_congr rfl
      fun j _ ↦ by ring
  rw [hF't_eq, integral_const_mul]
  congr 1
  have hγt : ∀ l, Continuous (fun r ↦ γ l r t) := fun l ↦ (hη_cd l).continuous
  have hφt : ∀ j, Continuous (fun r ↦ φ j r t) := fun j ↦ (hψ_cd j).continuous
  have hamp : Continuous (fun r ↦ amplitudeSq (fun l ↦ γ l r t)) := by
    simp_rw [amplitudeSq_apply]
    exact continuous_const.mul (continuous_sum_finset Finset.univ fun l _ ↦
      (continuous_norm.comp (hγt l)).pow 2)
  have halg_cont : ∀ j, Continuous (alg j) := fun j ↦ by
    have hsym_j : Continuous (fun r ↦ S.symVarDeriv p j (fun l ↦ γ l r t)) :=
      (hS_var_cont j).comp (continuous_pi hγt)
    dsimp [alg]; fun_prop
  have hint1 : ∀ j ∈ (Finset.univ : Finset (Fin M)), IntegrableOn (term1 j) Ω := fun j _ ↦ by
    have hσγt : Continuous (apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x t)) :=
      (contDiff_apfcSigmaOp (S.wavevec j) (hη_cd j) (m := 2) (by norm_num)).continuous
    have hσφt : Continuous (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x t)) :=
      (contDiff_apfcSigmaOp (S.wavevec j) (hψ_cd j) (m := 0) (by norm_num)).continuous
    exact integrableOn_torusBox_of_continuous ((halg_cont j).add (by fun_prop))
  have hint2 : ∀ j ∈ (Finset.univ : Finset (Fin M)), IntegrableOn (term2 j) Ω := fun j _ ↦ by
    have hσ2t : Continuous
        (apfcSigmaOp (S.wavevec j) (apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x t))) :=
      (contDiff_apfcSigmaOp (S.wavevec j)
        (contDiff_apfcSigmaOp (S.wavevec j) (hη_cd j) (m := 2) (by norm_num))
        (m := 0) (by norm_num)).continuous
    have hsym_j : Continuous (fun r ↦ S.symVarDeriv p j (fun l ↦ γ l r t)) :=
      (hS_var_cont j).comp (continuous_pi hγt)
    have hvar : Continuous (fun r ↦ apfcVarDeriv p S (fun l x ↦ γ l x t) j r) := by
      simp_rw [apfcVarDeriv_apply]; fun_prop
    exact integrableOn_torusBox_of_continuous (by dsimp [term2]; fun_prop)
  rw [setIntegral_finset_sum Finset.univ hint1, setIntegral_finset_sum Finset.univ hint2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let u : EuclideanSpace ℝ (Fin d) → ℂ := apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x t)
  let v : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ φ j x t
  have hu_cd : ContDiff ℝ 2 u :=
    contDiff_apfcSigmaOp (S.wavevec j) (hη_cd j) (m := 2) (by norm_num)
  have hu_per : NumericalAnalysis.IsTwoPiPeriodic u :=
    isTwoPiPeriodic_apfcSigmaOp (S.wavevec j) (hη_per j) ((hη_cd j).of_le (by norm_num))
  have hadj := integral_torusBox_apfcSigmaOp_mul_conj (S.wavevec j) hu_per (hψ_per j)
    hu_cd (hψ_cd j)
  have hσφ_c : Continuous (apfcSigmaOp (S.wavevec j) v) :=
    (contDiff_apfcSigmaOp (S.wavevec j) (hψ_cd j) (m := 0) (by norm_num)).continuous
  have hσu_c : Continuous (apfcSigmaOp (S.wavevec j) u) :=
    (contDiff_apfcSigmaOp (S.wavevec j) hu_cd (m := 0) (by norm_num)).continuous
  have hint_u : IntegrableOn (fun r ↦ u r * starRingEnd ℂ (apfcSigmaOp (S.wavevec j) v r)) Ω :=
    integrableOn_torusBox_of_continuous (hu_cd.continuous.mul (Complex.continuous_conj.comp hσφ_c))
  have hint_su : IntegrableOn (fun r ↦ apfcSigmaOp (S.wavevec j) u r * starRingEnd ℂ (v r)) Ω :=
    integrableOn_torusBox_of_continuous (hσu_c.mul (Complex.continuous_conj.comp (hφt j)))
  have hadj_re : ∫ r in Ω, (u r * starRingEnd ℂ (apfcSigmaOp (S.wavevec j) v r)).re =
      ∫ r in Ω, (apfcSigmaOp (S.wavevec j) u r * starRingEnd ℂ (v r)).re := by
    change (∫ r in Ω, Complex.reCLM (u r * starRingEnd ℂ (apfcSigmaOp (S.wavevec j) v r))) =
      ∫ r in Ω, Complex.reCLM (apfcSigmaOp (S.wavevec j) u r * starRingEnd ℂ (v r))
    rw [Complex.reCLM.integral_comp_comm hint_u, Complex.reCLM.integral_comp_comm hint_su, hadj]
  have halg_int : IntegrableOn (alg j) Ω := integrableOn_torusBox_of_continuous (halg_cont j)
  have hre_u_int : IntegrableOn
      (fun r ↦ p.bX * (u r * starRingEnd ℂ (apfcSigmaOp (S.wavevec j) v r)).re) Ω :=
    (Complex.reCLM.integrable_comp hint_u).const_mul p.bX
  have hre_su_int : IntegrableOn
      (fun r ↦ p.bX * (apfcSigmaOp (S.wavevec j) u r * starRingEnd ℂ (v r)).re) Ω :=
    (Complex.reCLM.integrable_comp hint_su).const_mul p.bX
  have ht2 : ∀ r, term2 j r =
      alg j r + p.bX * (apfcSigmaOp (S.wavevec j) u r * starRingEnd ℂ (v r)).re := fun r ↦ by
    dsimp [term2, alg, u, v]; rw [apfcVarDeriv_apply]
    simp only [← Complex.ofReal_pow, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat]; ring
  simp_rw [ht2]
  change (∫ r in Ω, alg j r + p.bX * (u r * starRingEnd ℂ (apfcSigmaOp (S.wavevec j) v r)).re) =
    ∫ r in Ω, alg j r + p.bX * (apfcSigmaOp (S.wavevec j) u r * starRingEnd ℂ (v r)).re
  rw [integral_add halg_int hre_u_int, integral_add halg_int hre_su_int,
    integral_const_mul, integral_const_mul, hadj_re]

private lemma continuous_apfcCurveIntegrand_joint {d M : ℕ} (p : PfcCoefficients)
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {γ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hγ_cont : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ γ j q.2 q.1))
    (hσγ_cont : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x q.1) q.2)) :
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcCurveIntegrand p S γ q.1 q.2) := by
  obtain ⟨hS_cd, _, _⟩ := (isGateauxConsistent_iff S).mp hS p
  have hamp : Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ amplitudeSq (fun j ↦ γ j q.2 q.1)) := by
    simp_rw [amplitudeSq_apply]
    exact continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
      (continuous_norm.comp (hγ_cont j)).pow 2)
  dsimp [apfcCurveIntegrand]
  exact (((continuous_const.mul hamp).add (continuous_const.mul (hamp.pow 2))).add
    (continuous_sum_finset Finset.univ fun j _ ↦
      (continuous_const.mul ((continuous_norm.comp (hσγ_cont j)).pow 2)).sub
        (continuous_const.mul ((continuous_norm.comp (hγ_cont j)).pow 4)))).add
    (hS_cd.continuous.comp (continuous_pi hγ_cont))

private lemma continuous_apfcCurveIntegrandDeriv_joint {d M : ℕ} (p : PfcCoefficients)
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {γ φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hγ_cont : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ γ j q.2 q.1))
    (hφ_cont : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ j q.2 q.1))
    (hσγ_cont : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x q.1) q.2))
    (hσφ_cont : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x q.1) q.2)) :
    Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcCurveIntegrandDeriv p S γ φ q.1 q.2) := by
  obtain ⟨_, hS_var_cont, _⟩ := (isGateauxConsistent_iff S).mp hS p
  have hamp : Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ amplitudeSq (fun j ↦ γ j q.2 q.1)) := by
    simp_rw [amplitudeSq_apply]
    exact continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
      (continuous_norm.comp (hγ_cont j)).pow 2)
  have hre_γφ : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (γ j q.2 q.1 * starRingEnd ℂ (φ j q.2 q.1)).re) :=
    fun j ↦ Complex.continuous_re.comp ((hγ_cont j).mul (Complex.continuous_conj.comp (hφ_cont j)))
  dsimp [apfcCurveIntegrandDeriv]
  exact continuous_const.mul (continuous_sum_finset Finset.univ fun j _ ↦
    (((continuous_const.mul (hre_γφ j)).add
      ((continuous_const.mul (hamp.sub ((continuous_norm.comp (hγ_cont j)).pow 2))).mul
        (hre_γφ j))).add
      (continuous_const.mul (Complex.continuous_re.comp
        ((hσγ_cont j).mul (Complex.continuous_conj.comp (hσφ_cont j)))))).add
      (Complex.continuous_re.comp (((hS_var_cont j).comp (continuous_pi hγ_cont)).mul
        (Complex.continuous_conj.comp (hφ_cont j)))))

private lemma hasDerivAt_apfcEnergy_curve {d M : ℕ} (p : PfcCoefficients)
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {γ φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ} {t δ : ℝ} (hδ : 0 < δ)
    (hγ_cont : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ γ j q.2 q.1))
    (hφ_cont : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ φ j q.2 q.1))
    (hσγ_cont : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x q.1) q.2))
    (hσφ_cont : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x q.1) q.2))
    (hγ_deriv : ∀ j s r, HasDerivAt (fun τ ↦ γ j r τ) (φ j r s) s)
    (hσ_deriv : ∀ j s r, HasDerivAt (fun τ ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x τ) r)
      (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x s) r) s)
    (hη_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ γ j r t))
    (hψ_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ φ j r t))
    (hη_cd : ∀ j, ContDiff ℝ 4 (fun r ↦ γ j r t))
    (hψ_cd : ∀ j, ContDiff ℝ 2 (fun r ↦ φ j r t)) :
    HasDerivAt
      (fun s : ℝ ↦ apfcEnergy p S (NumericalAnalysis.torusBox d) (fun j r ↦ γ j r s))
      (2 * (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
        ∫ r in NumericalAnalysis.torusBox d,
          ∑ j : Fin M,
            (apfcVarDeriv p S (fun l x ↦ γ l x t) j r * starRingEnd ℂ (φ j r t)).re) t := by
  have hE_eq : (fun s : ℝ ↦ apfcEnergy p S (NumericalAnalysis.torusBox d) (fun j r ↦ γ j r s)) =
      fun s ↦ (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
        ∫ r in NumericalAnalysis.torusBox d, apfcCurveIntegrand p S γ s r :=
    funext fun s ↦ apfcEnergy_apply p S (NumericalAnalysis.torusBox d) (fun j r ↦ γ j r s)
  rw [hE_eq]
  have hF_joint := continuous_apfcCurveIntegrand_joint p hS hγ_cont hσγ_cont
  have hF'_joint := continuous_apfcCurveIntegrandDeriv_joint p hS hγ_cont hφ_cont hσγ_cont hσφ_cont
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ s ∈ Set.Icc (t - δ) (t + δ), ∀ r ∈ NumericalAnalysis.torusBox d,
      ‖apfcCurveIntegrandDeriv p S γ φ s r‖ ≤ B := by
    obtain ⟨q, _, hq⟩ := ((isCompact_Icc (a := t - δ) (b := t + δ)).prod
      (NumericalAnalysis.isCompact_torusBox d)).exists_isMaxOn
      ⟨(t, 0), ⟨by linarith, by linarith⟩,
        (NumericalAnalysis.mem_torusBox_iff).mpr fun _ ↦ ⟨le_rfl, by positivity⟩⟩
      hF'_joint.norm.continuousOn
    exact ⟨‖apfcCurveIntegrandDeriv p S γ φ q.1 q.2‖,
      fun s hs r hr ↦ isMaxOn_iff.mp hq (s, r) ⟨hs, hr⟩⟩
  have hF_cont_s : ∀ s, Continuous (apfcCurveIntegrand p S γ s) :=
    fun s ↦ hF_joint.comp (continuous_const.prodMk continuous_id)
  have hF'_cont_s : ∀ s, Continuous (apfcCurveIntegrandDeriv p S γ φ s) :=
    fun s ↦ hF'_joint.comp (continuous_const.prodMk continuous_id)
  have h_int_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Icc_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ))
    (Filter.Eventually.of_forall fun s ↦ (hF_cont_s s).aestronglyMeasurable)
    (integrableOn_torusBox_of_continuous (hF_cont_s t))
    (hF'_cont_s t).aestronglyMeasurable
    ((ae_restrict_mem (NumericalAnalysis.measurableSet_torusBox d)).mono fun r hr s hs ↦
      hB s hs r hr)
    (integrableOn_torusBox_of_continuous (f := fun _ ↦ B) continuous_const)
    (Filter.Eventually.of_forall fun r s _ ↦
      hasDerivAt_apfcCurveIntegrand p hS (fun j ↦ hγ_deriv j s r) (fun j ↦ hσ_deriv j s r))).2
  refine (hasDerivAt_const_mul_fn (volume.real (NumericalAnalysis.torusBox d))⁻¹
    h_int_deriv).congr_deriv ?_
  rw [integral_apfcCurveIntegrandDeriv_eq p hS hη_per hψ_per hη_cd hψ_cd, ← mul_assoc,
    mul_comm (volume.real (NumericalAnalysis.torusBox d))⁻¹ 2]

private lemma apfcSigmaOp_line {d : ℕ} (k : EuclideanSpace ℝ (Fin d))
    {u v : EuclideanSpace ℝ (Fin d) → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (s : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    apfcSigmaOp k (fun x ↦ u x + (s : ℂ) * v x) r =
      apfcSigmaOp k u r + (s : ℂ) * apfcSigmaOp k v r := by
  have hsv : ContDiff ℝ 2 ((s : ℂ) • v) := hv.const_smul (s : ℂ)
  have hfun : (fun x ↦ u x + (s : ℂ) * v x) = u + (s : ℂ) • v := by ext x; simp
  rw [apfcSigmaOp_apply, hfun, (hu.contDiffAt (x := r)).laplacian_add (hsv.contDiffAt (x := r)),
    InnerProductSpace.laplacian_smul (s : ℂ) (hv.contDiffAt (x := r)),
    fderiv_add (hu.differentiable (by norm_num) r) (hsv.differentiable (by norm_num) r),
    add_apply]
  have hfd_smul : fderiv ℝ ((s : ℂ) • v) r k = (s : ℂ) * fderiv ℝ v r k := by
    change fderiv ℝ (fun x ↦ (s : ℂ) * v x) r k = _
    rw [fderiv_const_mul (hv.differentiable (by norm_num) r), smul_apply, smul_eq_mul]
  rw [hfd_smul, smul_eq_mul, apfcSigmaOp_apply, apfcSigmaOp_apply]; ring

/-- Functional Gateaux variational derivative of `apfcEnergy` on `NumericalAnalysis.torusBox d`
along `η + s • φ` at `s = 0` for `2π`-periodic fields (`C⁴` base state `η`, `C²` variation `φ`),
establishing Eq. (42) (`eqn:proofrightterm`). -/
theorem hasDerivAt_apfcEnergy_torusBox (p : PfcCoefficients) {d M : ℕ}
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {η φ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    (hη_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (η j))
    (hφ_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (φ j))
    (hη : ∀ j, ContDiff ℝ 4 (η j)) (hφ : ∀ j, ContDiff ℝ 2 (φ j)) :
    HasDerivAt
      (fun s : ℝ ↦ apfcEnergy p S (NumericalAnalysis.torusBox d)
        (fun j r ↦ η j r + (s : ℂ) * φ j r))
      (2 * (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
        ∫ r in NumericalAnalysis.torusBox d,
          ∑ j : Fin M, (apfcVarDeriv p S η j r * starRingEnd ℂ (φ j r)).re) 0 := by
  let γ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun j r s ↦ η j r + (s : ℂ) * φ j r
  let ψ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun j r _ ↦ φ j r
  have hσ_eq : ∀ j s r, apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x s) r =
      apfcSigmaOp (S.wavevec j) (η j) r + (s : ℂ) * apfcSigmaOp (S.wavevec j) (φ j) r :=
    fun j s r ↦ apfcSigmaOp_line (S.wavevec j) ((hη j).of_le (by norm_num)) (hφ j) s r
  have hγ_c : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ γ j q.2 q.1) := fun j ↦ by
    have h1 := (hη j).continuous; have h2 := (hφ j).continuous; dsimp [γ]; fun_prop
  have hψ_c : ∀ j, Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ j q.2 q.1) :=
    fun j ↦ (hφ j).continuous.comp continuous_snd
  have hσγ_c : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x q.1) q.2) := fun j ↦ by
    simp_rw [hσ_eq j]
    have h1 := (contDiff_apfcSigmaOp (S.wavevec j) (hη j) (m := 2) (by norm_num)).continuous
    have h2 := (contDiff_apfcSigmaOp (S.wavevec j) (hφ j) (m := 0) (by norm_num)).continuous
    fun_prop
  have hσψ_c : ∀ j, Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        apfcSigmaOp (S.wavevec j) (fun x ↦ ψ j x q.1) q.2) :=
    fun j ↦ (contDiff_apfcSigmaOp (S.wavevec j) (hφ j) (m := 0) (by norm_num)).continuous.comp
      continuous_snd
  have hγ_d : ∀ j s r, HasDerivAt (fun τ : ℝ ↦ γ j r τ) (ψ j r s) s := fun j s r ↦
    (hasDerivAt_add_fn (hasDerivAt_const s (η j r))
      (((hasDerivAt_id s).ofReal_comp).mul_const (φ j r))).congr_deriv (by simp [ψ])
  have hσ_d : ∀ j s r, HasDerivAt
      (fun τ : ℝ ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ γ j x τ) r)
      (apfcSigmaOp (S.wavevec j) (fun x ↦ ψ j x s) r) s := fun j s r ↦ by
    simp_rw [hσ_eq j _ r]
    exact (hasDerivAt_add_fn (hasDerivAt_const s (apfcSigmaOp (S.wavevec j) (η j) r))
      (((hasDerivAt_id s).ofReal_comp).mul_const (apfcSigmaOp (S.wavevec j) (φ j) r))).congr_deriv
      (by simp [ψ])
  have hγ0 : ∀ j, (fun r ↦ γ j r 0) = η j := fun j ↦ by ext r; simp [γ]
  have hcurve := hasDerivAt_apfcEnergy_curve p hS (γ := γ) (φ := ψ) (t := 0) (δ := 1) zero_lt_one
    hγ_c hψ_c hσγ_c hσψ_c hγ_d hσ_d
    (fun j ↦ by rw [hγ0 j]; exact hη_per j) hφ_per
    (fun j ↦ by rw [hγ0 j]; exact hη j) hφ
  have hγ0_all : (fun l x ↦ γ l x 0) = η := by ext l x; simp [γ]
  rw [hγ0_all] at hcurve; exact hcurve

/-- Gateaux variational derivative of `apfcEnergy` for the 2D triangular crystal symmetry. -/
theorem hasDerivAt_apfcEnergy_triCrystalSymmetry (p : PfcCoefficients)
    {η φ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hη_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (η j))
    (hφ_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (φ j))
    (hη : ∀ j, ContDiff ℝ 4 (η j)) (hφ : ∀ j, ContDiff ℝ 2 (φ j)) :
    HasDerivAt
      (fun s : ℝ ↦ apfcEnergy p triCrystalSymmetry (NumericalAnalysis.torusBox 2)
        (fun j r ↦ η j r + (s : ℂ) * φ j r))
      (2 * (volume.real (NumericalAnalysis.torusBox 2))⁻¹ *
        ∫ r in NumericalAnalysis.torusBox 2,
          ∑ j : Fin 3,
            (apfcVarDeriv p triCrystalSymmetry η j r * starRingEnd ℂ (φ j r)).re) 0 :=
  hasDerivAt_apfcEnergy_torusBox p isGateauxConsistent_triCrystalSymmetry hη_per hφ_per hη hφ

/-- Gateaux variational derivative of `apfcEnergy` for the 3D BCC crystal symmetry. -/
theorem hasDerivAt_apfcEnergy_bccCrystalSymmetry (p : PfcCoefficients)
    {η φ : Fin 6 → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hη_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (η j))
    (hφ_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (φ j))
    (hη : ∀ j, ContDiff ℝ 4 (η j)) (hφ : ∀ j, ContDiff ℝ 2 (φ j)) :
    HasDerivAt
      (fun s : ℝ ↦ apfcEnergy p bccCrystalSymmetry (NumericalAnalysis.torusBox 3)
        (fun j r ↦ η j r + (s : ℂ) * φ j r))
      (2 * (volume.real (NumericalAnalysis.torusBox 3))⁻¹ *
        ∫ r in NumericalAnalysis.torusBox 3,
          ∑ j : Fin 6,
            (apfcVarDeriv p bccCrystalSymmetry η j r * starRingEnd ℂ (φ j r)).re) 0 :=
  hasDerivAt_apfcEnergy_torusBox p isGateauxConsistent_bccCrystalSymmetry hη_per hφ_per hη hφ

private lemma fderiv_slice_fst {d : ℕ} {H : EuclideanSpace ℝ (Fin d) × ℝ → ℂ}
    (hH : Differentiable ℝ H) (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ H (y, τ)) x v = fderiv ℝ H (x, τ) (v, 0) := by
  have hemb : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y, τ))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ) x :=
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const τ x)).congr_fderiv (by ext u <;> simp)
  exact congrArg (fun L ↦ L v) ((hH (x, τ)).hasFDerivAt.comp x hemb).fderiv

private lemma hasDerivAt_fderiv_fst_time {d : ℕ} {H : EuclideanSpace ℝ (Fin d) × ℝ → ℂ}
    (hH : ContDiff ℝ 2 H) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ H (y, τ)) x v)
      (fderiv ℝ (fun y ↦ fderiv ℝ H (y, s) (0, 1)) x v) s := by
  have hH_diff : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hH_d1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
  have hH_d2 : Differentiable ℝ (fderiv ℝ H) := hH_d1.differentiable one_ne_zero
  simp_rw [fderiv_slice_fst hH_diff x _ v]
  let Lv := ContinuousLinearMap.apply ℝ ℂ (v, (0 : ℝ))
  let Lt := ContinuousLinearMap.apply ℝ ℂ ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))
  let gv : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := Lv ∘ fderiv ℝ H
  let gt : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := Lt ∘ fderiv ℝ H
  have hgv_fd : ∀ q, fderiv ℝ gv q = Lv.comp (fderiv ℝ (fderiv ℝ H) q) :=
    fun q ↦ (Lv.hasFDerivAt.comp q (hH_d2 q).hasFDerivAt).fderiv
  have hgt_fd : ∀ q, fderiv ℝ gt q = Lt.comp (fderiv ℝ (fderiv ℝ H) q) :=
    fun q ↦ (Lt.hasFDerivAt.comp q (hH_d2 q).hasFDerivAt).fderiv
  have hline : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) s :=
    (hasDerivAt_const s x).prodMk (hasDerivAt_id s)
  have hd_tau : HasDerivAt (fun τ ↦ gv (x, τ)) (fderiv ℝ gv (x, s) (0, 1)) s :=
    (Lv.differentiableAt.comp (x, s) (hH_d2 (x, s))).hasFDerivAt.comp_hasDerivAt s hline
  have hd_x : fderiv ℝ (fun y ↦ gt (y, s)) x v = fderiv ℝ gt (x, s) (v, 0) :=
    fderiv_slice_fst (fun q ↦ Lt.differentiableAt.comp q (hH_d2 q)) x s v
  refine hd_tau.congr_deriv ?_
  change (fderiv ℝ gv (x, s)) (0, 1) = (fderiv ℝ (fun y ↦ gt (y, s)) x) v
  rw [hd_x, hgv_fd (x, s), hgt_fd (x, s)]
  simp only [ContinuousLinearMap.comp_apply, Lv, Lt, ContinuousLinearMap.apply_apply]
  exact ((hH.contDiffAt (x := (x, s))).isSymmSndFDerivAt (by simp)).eq (0, 1) (v, 0)

private lemma apfcDissipationRate_eq_and_nonpos (p : PfcCoefficients) {d M : ℕ}
    (S : CrystalSymmetry d M) (η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ)
    {φ : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ j r, φ j r = apfcRhs p S η j r) :
    let rate := -2 * (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
      ∫ r in NumericalAnalysis.torusBox d,
        ∑ j : Fin M, ‖S.wavevec j‖ ^ 2 * ‖apfcVarDeriv p S η j r‖ ^ 2
    2 * (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
      (∫ r in NumericalAnalysis.torusBox d,
        ∑ j : Fin M, (apfcVarDeriv p S η j r * starRingEnd ℂ (φ j r)).re) = rate ∧
      rate ≤ 0 := by
  intro rate
  have hpt : ∀ r : EuclideanSpace ℝ (Fin d),
      ∑ j : Fin M, (apfcVarDeriv p S η j r * starRingEnd ℂ (φ j r)).re =
        -∑ j : Fin M, ‖S.wavevec j‖ ^ 2 * ‖apfcVarDeriv p S η j r‖ ^ 2 := fun r ↦ by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hφ j r, apfcRhs_apply, map_mul, map_neg, Complex.conj_ofReal]
    have hmul : apfcVarDeriv p S η j r *
        (-((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (apfcVarDeriv p S η j r)) =
        -((‖S.wavevec j‖ ^ 2 : ℝ) : ℂ) *
          (apfcVarDeriv p S η j r * starRingEnd ℂ (apfcVarDeriv p S η j r)) :=
      mul_left_comm _ _ _
    rw [hmul, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero, mul_conj_re_eq_norm_sq, neg_mul]
  refine ⟨by simp_rw [hpt, integral_neg]; dsimp [rate]; rw [mul_neg, ← neg_mul, ← neg_mul], ?_⟩
  dsimp [rate]
  have hvol : 0 ≤ (volume.real (NumericalAnalysis.torusBox d))⁻¹ := by
    rw [NumericalAnalysis.volume_real_torusBox]; positivity
  have hint_nonneg : 0 ≤ ∫ r in NumericalAnalysis.torusBox d,
      ∑ j : Fin M, ‖S.wavevec j‖ ^ 2 * ‖apfcVarDeriv p S η j r‖ ^ 2 :=
    setIntegral_nonneg (NumericalAnalysis.measurableSet_torusBox d) fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hvol)
    hint_nonneg

/-- Instantaneous directional APFC energy dissipation identity: along the APFC evolution velocity
`φ = apfcRhs p S η`, the Gateaux rate of change of `apfcEnergy` on `NumericalAnalysis.torusBox d`
equals `-2 |Ω|⁻¹ ∫_Ω ∑_j ‖k_j‖² ‖δF/δη_j*‖² ≤ 0`. -/
theorem hasDerivAt_apfcEnergy_along_apfcRhs (p : PfcCoefficients) {d M : ℕ}
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {η : Fin M → EuclideanSpace ℝ (Fin d) → ℂ}
    (hη_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (η j))
    (hrhs_per : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (apfcRhs p S η j))
    (hη : ∀ j, ContDiff ℝ 4 (η j))
    (hrhs : ∀ j, ContDiff ℝ 2 (apfcRhs p S η j)) :
    let rate := -2 * (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
      ∫ r in NumericalAnalysis.torusBox d,
        ∑ j : Fin M, ‖S.wavevec j‖ ^ 2 * ‖apfcVarDeriv p S η j r‖ ^ 2
    HasDerivAt
      (fun s : ℝ ↦ apfcEnergy p S (NumericalAnalysis.torusBox d)
        (fun j r ↦ η j r + (s : ℂ) * apfcRhs p S η j r)) rate 0 ∧ rate ≤ 0 := by
  intro rate
  obtain ⟨heq, hle⟩ := apfcDissipationRate_eq_and_nonpos p S η (fun _ _ ↦ rfl)
  exact ⟨(hasDerivAt_apfcEnergy_torusBox p hS hη_per hrhs_per hη hrhs).congr_deriv heq, hle⟩

/-- APFC energy dissipation law along classical `2π`-periodic solutions `IsApfcSolutionOn` of the
fourth-order parabolic evolution Eq. (11):
`d/dt F(η(·, t)) = -2 |Ω|⁻¹ ∫_Ω ∑_j ‖k_j‖² ‖δF/δη_j*‖² ≤ 0`. -/
theorem hasDerivAt_apfcEnergy_of_isApfcSolutionOn (p : PfcCoefficients) {d M : ℕ}
    {S : CrystalSymmetry d M} (hS : IsGateauxConsistent S)
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {η : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ}
    (hsol : IsApfcSolutionOn p S Set.univ I η)
    (hη_reg : ∀ j, ContDiff ℝ 4 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ η j q.1 q.2))
    (hη_per : ∀ j s, NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ η j r s)) :
    let rate := -2 * (volume.real (NumericalAnalysis.torusBox d))⁻¹ *
      ∫ r in NumericalAnalysis.torusBox d,
        ∑ j : Fin M, ‖S.wavevec j‖ ^ 2 *
          ‖apfcVarDeriv p S (fun l x ↦ η l x t) j r‖ ^ 2
    HasDerivAt
      (fun s : ℝ ↦ apfcEnergy p S (NumericalAnalysis.torusBox d) (fun j r ↦ η j r s))
      rate t ∧ rate ≤ 0 := by
  intro rate
  let G : Fin M → EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun j q ↦ η j q.1 q.2
  let Lt := ContinuousLinearMap.apply ℝ ℂ ((0 : EuclideanSpace ℝ (Fin d)), (1 : ℝ))
  let φ : Fin M → EuclideanSpace ℝ (Fin d) → ℝ → ℂ := fun j r s ↦ (Lt ∘ fderiv ℝ (G j)) (r, s)
  have hG_d1 : ∀ j, ContDiff ℝ 3 (fderiv ℝ (G j)) :=
    fun j ↦ (hη_reg j).fderiv_right (m := 3) (by norm_num)
  have hφ_joint_cd : ∀ j, ContDiff ℝ 3 (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ j q.1 q.2) :=
    fun j ↦ Lt.contDiff.comp (hG_d1 j)
  have hγ_deriv : ∀ j s r, HasDerivAt (fun τ ↦ η j r τ) (φ j r s) s := fun j s r ↦
    ((hη_reg j).differentiable (by norm_num) (r, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s r).prodMk (hasDerivAt_id s))
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hσ_deriv : ∀ j s r, HasDerivAt
      (fun τ ↦ apfcSigmaOp (S.wavevec j) (fun x ↦ η j x τ) r)
      (apfcSigmaOp (S.wavevec j) (fun x ↦ φ j x s) r) s := fun j s r ↦ by
    have hadv : HasDerivAt (fun τ ↦ fderiv ℝ (fun x ↦ η j x τ) r (S.wavevec j))
        (fderiv ℝ (fun x ↦ φ j x s) r (S.wavevec j)) s :=
      hasDerivAt_fderiv_fst_time ((hη_reg j).of_le (by norm_num)) r s (S.wavevec j)
    have hlap : HasDerivAt (fun τ ↦ Δ (fun x ↦ η j x τ) r) (Δ (fun x ↦ φ j x s) r) s := by
      have hlap_τ : ∀ τ, Δ (fun x ↦ η j x τ) r =
          ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ η j x τ) y (b i)) r (b i) := fun τ ↦ by
        have hd1 : ContDiff ℝ 1 (fderiv ℝ (fun x ↦ η j x τ)) :=
          ((hη_reg j).comp (contDiff_id.prodMk contDiff_const)).fderiv_right (m := 1) (by norm_num)
        exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hd1.differentiable one_ne_zero r)
      have hlap_φ : Δ (fun x ↦ φ j x s) r =
          ∑ i : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ j x s) y (b i)) r (b i) := by
        have hd1 : ContDiff ℝ 1 (fderiv ℝ (fun x ↦ φ j x s)) :=
          ((hφ_joint_cd j).comp (contDiff_id.prodMk contDiff_const)).fderiv_right
            (m := 1) (by norm_num)
        exact TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hd1.differentiable one_ne_zero r)
      simp_rw [hlap_τ, hlap_φ]
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      let Lbi := ContinuousLinearMap.apply ℝ ℂ (b i, (0 : ℝ))
      let Hi : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := Lbi ∘ fderiv ℝ (G j)
      have hHi_cd : ContDiff ℝ 3 Hi := Lbi.contDiff.comp (hG_d1 j)
      have hHi_eq : ∀ y τ, fderiv ℝ (fun x ↦ η j x τ) y (b i) = Hi (y, τ) :=
        fun y τ ↦ fderiv_slice_fst ((hη_reg j).differentiable (by norm_num)) y τ (b i)
      have hHi_t : ∀ y, fderiv ℝ Hi (y, s) (0, 1) = fderiv ℝ (fun x ↦ φ j x s) y (b i) := fun y ↦ by
        have h1 := hasDerivAt_fderiv_fst_time ((hη_reg j).of_le (by norm_num)) y s (b i)
        simp_rw [hHi_eq] at h1
        have h2 : HasDerivAt (fun τ ↦ Hi (y, τ)) (fderiv ℝ Hi (y, s) (0, 1)) s :=
          (hHi_cd.differentiable (by norm_num) (y, s)).hasFDerivAt.comp_hasDerivAt s
            ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
        exact h2.unique h1
      simp_rw [hHi_eq, ← hHi_t]
      exact hasDerivAt_fderiv_fst_time (hHi_cd.of_le (by norm_num)) r s (b i)
    simp_rw [apfcSigmaOp_apply]
    exact hasDerivAt_add_fn hlap (hasDerivAt_const_mul_fn (2 * Complex.I) hadv)
  have hσ_joint_cont : ∀ (k : EuclideanSpace ℝ (Fin d))
      {H : EuclideanSpace ℝ (Fin d) × ℝ → ℂ}, ContDiff ℝ 2 H →
      Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        apfcSigmaOp k (fun x ↦ H (x, q.1)) q.2) := fun k H hH ↦ by
    have hH_diff : Differentiable ℝ H := hH.differentiable (by norm_num)
    have hH_d1 : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (m := 1) (by norm_num)
    have hadv_c : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fun x ↦ H (x, q.1)) q.2 k) := by
      rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (fun x ↦ H (x, q.1)) q.2 k) =
          fun q ↦ fderiv ℝ H (q.2, q.1) (k, 0) from
        funext fun q ↦ fderiv_slice_fst hH_diff q.2 q.1 k]
      exact (ContinuousLinearMap.apply ℝ ℂ (k, (0 : ℝ))).continuous.comp
        ((hH.continuous_fderiv (by norm_num)).comp continuous_swap)
    have hlap_c : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Δ (fun x ↦ H (x, q.1)) q.2) := by
      let Lbi : Fin d → ((EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ) :=
        fun i ↦ ContinuousLinearMap.apply ℝ ℂ (b i, (0 : ℝ))
      let Hi : Fin d → EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun i ↦ Lbi i ∘ fderiv ℝ H
      have hHi_cd : ∀ i, ContDiff ℝ 1 (Hi i) := fun i ↦ (Lbi i).contDiff.comp hH_d1
      have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (fun x ↦ H (x, q.1)) q.2) =
          fun q ↦ ∑ i : Fin d, fderiv ℝ (Hi i) (q.2, q.1) (b i, 0) := by
        ext q
        have hd1 : ContDiff ℝ 1 (fderiv ℝ (fun x ↦ H (x, q.1))) :=
          (hH.comp (contDiff_id.prodMk contDiff_const)).fderiv_right (m := 1) (by norm_num)
        rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hd1.differentiable one_ne_zero q.2)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hHi_eq : (fun y ↦ fderiv ℝ (fun x ↦ H (x, q.1)) y (b i)) =
            fun y ↦ Hi i (y, q.1) :=
          funext fun y ↦ fderiv_slice_fst hH_diff y q.1 (b i)
        rw [hHi_eq, fderiv_slice_fst ((hHi_cd i).differentiable one_ne_zero) q.2 q.1 (b i)]
      rw [heq]
      exact continuous_sum_finset Finset.univ fun i _ ↦ (Lbi i).continuous.comp
        (((hHi_cd i).continuous_fderiv one_ne_zero).comp continuous_swap)
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ apfcSigmaOp k (fun x ↦ H (x, q.1)) q.2) =
        fun q ↦ Δ (fun x ↦ H (x, q.1)) q.2 + 2 * Complex.I * fderiv ℝ (fun x ↦ H (x, q.1)) q.2 k
      from funext fun q ↦ apfcSigmaOp_apply k _ q.2]
    exact hlap_c.add (continuous_const.mul hadv_c)
  have hφ_per_t : ∀ j, NumericalAnalysis.IsTwoPiPeriodic (fun r ↦ φ j r t) := fun j ↦ by
    rw [NumericalAnalysis.isTwoPiPeriodic_iff]
    intro x m
    let T : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))
    have hd1 := hγ_deriv j t (x + T)
    rw [show (fun τ ↦ η j (x + T) τ) = fun τ ↦ η j x τ from
      funext fun τ ↦ NumericalAnalysis.isTwoPiPeriodic_iff.mp (hη_per j τ) x m] at hd1
    exact hd1.unique (hγ_deriv j t x)
  have hcurve := hasDerivAt_apfcEnergy_curve p hS (γ := η) (φ := φ) (t := t) (δ := 1) zero_lt_one
    (fun j ↦ (hη_reg j).continuous.comp continuous_swap)
    (fun j ↦ (hφ_joint_cd j).continuous.comp continuous_swap)
    (fun j ↦ hσ_joint_cont (S.wavevec j) ((hη_reg j).of_le (by norm_num)))
    (fun j ↦ hσ_joint_cont (S.wavevec j) ((hφ_joint_cd j).of_le (by norm_num)))
    hγ_deriv hσ_deriv (fun j ↦ hη_per j t) hφ_per_t
    (fun j ↦ (hη_reg j).comp (contDiff_id.prodMk contDiff_const))
    (fun j ↦ ((hφ_joint_cd j).comp (contDiff_id.prodMk contDiff_const)).of_le (by norm_num))
  have hφ_eq_rhs : ∀ j r, φ j r t = apfcRhs p S (fun l x ↦ η l x t) j r := fun j r ↦
    (hγ_deriv j t r).unique
      ((((isApfcSolutionOn_iff p S Set.univ I η).mp hsol j).2 r (Set.mem_univ r) t ht).hasDerivAt
        (hI.mem_nhds ht))
  obtain ⟨heq, hle⟩ := apfcDissipationRate_eq_and_nonpos p S (fun l x ↦ η l x t)
    (φ := fun j r ↦ φ j r t) hφ_eq_rhs
  exact ⟨hcurve.congr_deriv heq, hle⟩

end Papers.arxiv_2410_22720
