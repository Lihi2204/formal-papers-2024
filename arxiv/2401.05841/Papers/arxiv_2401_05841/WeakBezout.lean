module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Brüning, Anne Driemel, Alperen
   Ergür, Heiko Röglin, "On the number of iterations of the DBA algorithm", arXiv:2401.05841,
   https://arxiv.org/abs/2401.05841. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Geometry.Manifold.DeRham.CompactSupport
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.Degree.Global
import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.Orientation.Preserving
import TauCeti.Geometry.Manifold.Orientation.Sign
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Weak Bézout Theorem via Mapping Degree (`arXiv:2401.05841`)

This module proves the complex and real Weak Bézout theorems unconditionally under standard Lean
axioms, building on `TauCeti`'s mapping degree, compactly supported de Rham cohomology, homotopy
operator, and Sard's theorem:

## Main results

* `hasFDerivAt_mvPolynomial_eval`, `contDiff_mvPolynomial_eval`, `hasFDerivAt_mvPolynomial_pi`:
  exact Fréchet derivatives and `C^∞` regularity of polynomial maps over `ℝ` and `ℂ`.
* `card_regularZeros_le_prod_deg`: Weak Bézout theorem — a polynomial system
  `P : Fin s → MvPolynomial (Fin s) ℂ` of degrees `≤ d i` (`1 ≤ d i`) has at most
  `∏ i, d i` isolated regular zeros.
* `card_realRegularZeros_le_prod_deg`: real counterpart for `P : Fin s → MvPolynomial (Fin s) ℝ`.
-/

public section

namespace Papers.arxiv_2401_05841

open scoped BigOperators ContDiff Manifold Topology
open Set Filter MeasureTheory

/-! ### Part 1: Proper Smooth Homotopy Invariance of `TauCeti.degree` -/

/-- Proper smooth homotopy invariance of `TauCeti.degree` on non-compact oriented boundaryless
manifolds of positive dimension `n + 1`. -/
private theorem degree_eq_of_proper_homotopy
    {E H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J ∞ N] [BoundarylessManifold J N] [T2Space N] [SigmaCompactSpace N]
    [ConnectedSpace N] {k : ℕ} (hk : 1 ≤ k)
    (o : TauCeti.Manifold.Orientation I M (Fin k))
    (o' : TauCeti.Manifold.Orientation J N (Fin k))
    {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    (hfp : IsProperMap f) (hgp : IsProperMap g)
    {F : M × Icc (0 : ℝ) 1 → N} (hF : ContMDiff (I.prod (𝓡∂ 1)) J ∞ F) (hFp : IsProperMap F)
    (h₀ : ∀ x, F (x, 0) = f x) (h₁ : ∀ x, F (x, 1) = g x) :
    TauCeti.degree o o' f = TauCeti.degree o o' g := by
  cases k with
  | zero => omega
  | succ n =>
  obtain ⟨c, hc⟩ := TauCeti.compactlySupportedDeRhamCohomology.surjective_integral o' 1
  obtain ⟨θ, rfl⟩ := TauCeti.compactlySupportedDeRhamCohomology.mk_surjective J (n + 1) c
  let ψ : TauCeti.SmoothForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) ℝ (n + 1) :=
    TauCeti.SmoothForm.mpullback F hF θ.1
  have hψ_coe : ψ.1 = TauCeti.mpullback (I.prod (𝓡∂ 1)) J F θ.1.1 :=
    TauCeti.SmoothForm.coe_mpullback F hF θ.1
  have hθc : IsCompact (_root_.tsupport (α := E [⋀^Fin (n + 1)]→L[ℝ] ℝ) θ.1.1) :=
    (TauCeti.mem_compactlySupportedForms J).mp
      ((TauCeti.mem_compactlySupportedClosedForms J).mp θ.2).1
  have hψc : IsCompact (_root_.tsupport
      (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ.1) := by
    rw [hψ_coe]
    exact TauCeti.RoughForm.isCompact_tsupport_mpullback hFp hθc
  have hθclosed : TauCeti.mextDeriv θ.1.1 = 0 :=
    (TauCeti.mem_closedForms J θ.1).mp ((TauCeti.mem_compactlySupportedClosedForms J).mp θ.2).2
  have hψclosed : TauCeti.mextDeriv ψ.1 = 0 := by
    rw [hψ_coe]
    exact TauCeti.IsSmoothForm.mextDeriv_mpullback_eq_zero (θ.1.isSmoothForm.of_le (by simp))
      hθclosed (hF.of_le (by simp))
  have _ : IsManifold I ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) M := IsManifold.of_le (n := ∞) (by simp)
  let η : TauCeti.SmoothForm I M ℝ n :=
    ⟨TauCeti.homotopyOperator ψ.1,
      (TauCeti.IsSmoothForm.homotopyOperator ψ.isSmoothForm).mem_smoothBundleForms⟩
  have hηc : η ∈ TauCeti.compactlySupportedForms I M n := by
    rw [TauCeti.mem_compactlySupportedForms]
    let K : Set M := Prod.fst '' _root_.tsupport
      (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ.1
    have hKc : IsCompact K := hψc.image continuous_fst
    refine hKc.of_isClosed_subset (_root_.isClosed_tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) η.1)
      (closure_minimal ?_ hKc.isClosed)
    intro x hx
    by_contra hxK
    apply hx
    refine TauCeti.homotopyOperator_apply_eq_zero fun t v ↦ ?_
    have hnot : (x, t) ∉ _root_.tsupport
        (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ.1 :=
      fun hm ↦ hxK ⟨(x, t), hm, rfl⟩
    have h0 : ψ.1 (x, t) = 0 := by
      by_contra hne
      exact hnot (subset_tsupport
        (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ.1 hne)
    simp [h0]
  have hexact :
      TauCeti.SmoothForm.mpullback g hg θ.1 - TauCeti.SmoothForm.mpullback f hf θ.1 ∈
        TauCeti.exactCompactlySupportedForms I M (n + 1) := by
    rw [TauCeti.exactCompactlySupportedForms_succ]
    refine ⟨η, hηc, ?_⟩
    refine Subtype.ext (funext fun x ↦ ?_)
    have hd := TauCeti.mextDeriv_homotopyOperator (ψ.isSmoothForm.of_le (by simp)) hψclosed x
    have hcomp1 : TauCeti.mpullback I (I.prod (𝓡∂ 1)) (fun y ↦ (y, (1 : Icc (0 : ℝ) 1))) ψ.1 =
        TauCeti.mpullback I J g θ.1.1 := by
      have hg' : F ∘ (fun y : M ↦ (y, (1 : Icc (0 : ℝ) 1))) = g := funext h₁
      rw [hψ_coe, ← hg']
      exact (TauCeti.mpullback_comp (I := I) (I' := I.prod (𝓡∂ 1)) (I'' := J)
        ((contMDiff_id (n := ∞)).prodMk contMDiff_const |>.mdifferentiable (by simp))
        (hF.mdifferentiable (by simp)) θ.1.1).symm
    have hcomp0 : TauCeti.mpullback I (I.prod (𝓡∂ 1)) (fun y ↦ (y, (0 : Icc (0 : ℝ) 1))) ψ.1 =
        TauCeti.mpullback I J f θ.1.1 := by
      have hf' : F ∘ (fun y : M ↦ (y, (0 : Icc (0 : ℝ) 1))) = f := funext h₀
      rw [hψ_coe, ← hf']
      exact (TauCeti.mpullback_comp (I := I) (I' := I.prod (𝓡∂ 1)) (I'' := J)
        ((contMDiff_id (n := ∞)).prodMk contMDiff_const |>.mdifferentiable (by simp))
        (hF.mdifferentiable (by simp)) θ.1.1).symm
    have hη_der : (TauCeti.mextDerivₗ I (F := ℝ) n η).1 x = TauCeti.mextDeriv η.1 x := by
      rw [TauCeti.mextDerivₗ_apply]
    have hsub_val :
        (TauCeti.SmoothForm.mpullback g hg θ.1 - TauCeti.SmoothForm.mpullback f hf θ.1).1 x =
          TauCeti.mpullback I J g θ.1.1 x - TauCeti.mpullback I J f θ.1.1 x := by
      change (TauCeti.SmoothForm.mpullback g hg θ.1).1 x -
        (TauCeti.SmoothForm.mpullback f hf θ.1).1 x = _
      rw [TauCeti.SmoothForm.coe_mpullback, TauCeti.SmoothForm.coe_mpullback]
    rw [hη_der, hsub_val, ← hcomp1, ← hcomp0]
    exact hd
  have hmap_eq :
      TauCeti.compactlySupportedDeRhamCohomology.map g hg hgp (n + 1)
          (TauCeti.compactlySupportedDeRhamCohomology.mk J (n + 1) θ) =
        TauCeti.compactlySupportedDeRhamCohomology.map f hf hfp (n + 1)
          (TauCeti.compactlySupportedDeRhamCohomology.mk J (n + 1) θ) := by
    rw [TauCeti.compactlySupportedDeRhamCohomology.map_mk,
      TauCeti.compactlySupportedDeRhamCohomology.map_mk,
      TauCeti.compactlySupportedDeRhamCohomology.mk_eq_mk_iff,
      TauCeti.compactlySupportedClosedForms.coe_mpullback,
      TauCeti.compactlySupportedClosedForms.coe_mpullback]
    exact hexact
  have hi := congrArg (TauCeti.compactlySupportedDeRhamCohomology.integral o) hmap_eq
  rw [TauCeti.compactlySupportedDeRhamCohomology.integral_map_eq_degree_mul o o' hg hgp,
    TauCeti.compactlySupportedDeRhamCohomology.integral_map_eq_degree_mul o o' hf hfp,
    hc, mul_one, mul_one] at hi
  exact_mod_cast hi.symm

/-! ### Part 2: Smoothness, Derivatives, and Complex Orientation of Polynomial Maps -/

/-- Exact Fréchet derivative of `MvPolynomial.eval · p` over any nontrivially normed field `𝕜`. -/
theorem hasFDerivAt_mvPolynomial_eval {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s : ℕ} (p : MvPolynomial (Fin s) 𝕜) (z : Fin s → 𝕜) :
    HasFDerivAt (fun x : Fin s → 𝕜 ↦ MvPolynomial.eval x p)
      (∑ j : Fin s, MvPolynomial.eval z (MvPolynomial.pderiv j p) •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) j) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ j : Fin s, MvPolynomial.eval z (MvPolynomial.pderiv j (MvPolynomial.C a)) •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) j) = 0 := by
      simp
    rw [h0]
    simpa [MvPolynomial.eval_C] using hasFDerivAt_const a z
  | add p q ihp ihq =>
    have hsum : (∑ j : Fin s, MvPolynomial.eval z (MvPolynomial.pderiv j (p + q)) •
        ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) j) =
        (∑ j : Fin s, MvPolynomial.eval z (MvPolynomial.pderiv j p) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) j) +
        (∑ j : Fin s, MvPolynomial.eval z (MvPolynomial.pderiv j q) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_add, add_smul]
    rw [hsum]
    have hadd := ihp.add ihq
    convert hadd using 1
    funext x; simp [map_add]
  | mul_X p k ihp =>
    have hX : HasFDerivAt (fun x : Fin s → 𝕜 ↦ x k)
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) k) z :=
      hasFDerivAt_apply k z
    have hmul := ihp.mul hX
    convert hmul using 1
    · funext x; simp [map_mul, MvPolynomial.eval_X]
    · ext v
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.eval_X]
      have hdelta : (∑ j : Fin s, (MvPolynomial.eval z p *
          MvPolynomial.eval z
            (Pi.single (M := fun _ : Fin s ↦ MvPolynomial (Fin s) 𝕜) j 1 k)) * v j) =
          MvPolynomial.eval z p * v k := by
        rw [Finset.sum_eq_single k]
        · simp [Pi.single_eq_same]
        · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hdelta]
      ring_nf

/-- `MvPolynomial.eval · p` is `C^∞` over `ℝ` and `ℂ`. -/
theorem contDiff_mvPolynomial_eval {𝕜 : Type*} [RCLike 𝕜]
    {s : ℕ} (p : MvPolynomial (Fin s) 𝕜) :
    ContDiff 𝕜 ∞ (fun x : Fin s → 𝕜 ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.eval_C] using contDiff_const
  | add p q ihp ihq => simpa [map_add] using ihp.add ihq
  | mul_X p k ihp =>
    simpa [map_mul, MvPolynomial.eval_X] using
      ihp.mul (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) k).contDiff

/-- `fderiv` of a polynomial map `F z i = eval z (P i)` equals the Jacobian matrix linear map. -/
theorem hasFDerivAt_mvPolynomial_pi {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {s m : ℕ} (P : Fin m → MvPolynomial (Fin s) 𝕜) (z : Fin s → 𝕜) :
    HasFDerivAt (fun x : Fin s → 𝕜 ↦ fun i : Fin m ↦ MvPolynomial.eval x (P i))
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin s, MvPolynomial.eval z (MvPolynomial.pderiv j (P i)) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin s ↦ 𝕜) j) z :=
  hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_mvPolynomial_eval (P i) z

/-- A polynomial map `F : (Fin s → ℂ) → (Fin s → ℂ)` is smooth as a real manifold map. -/
private theorem contMDiff_real_of_contDiff_complex {s : ℕ}
    {f : (Fin s → ℂ) → (Fin s → ℂ)} (hf : ContDiff ℂ ∞ f) :
    ContMDiff 𝓘(ℝ, Fin s → ℂ) 𝓘(ℝ, Fin s → ℂ) ∞ f :=
  (hf.restrict_scalars ℝ).contMDiff

/-- Real dimension of `Fin s → ℂ` is `2 * s`. -/
private theorem finrank_real_pi_complex (s : ℕ) :
    Module.finrank ℝ (Fin s → ℂ) = 2 * s := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul, mul_comm]

/-- Standard orientation on `Fin s → ℂ` as a `2 * s`-dimensional real manifold. -/
private noncomputable def complexOrientation (s : ℕ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, Fin s → ℂ) (Fin s → ℂ) (Fin (2 * s)) :=
  TauCeti.Manifold.Orientation.model
    (Module.finBasisOfFinrankEq ℝ (Fin s → ℂ) (finrank_real_pi_complex s)).orientation
    (by rw [Fintype.card_fin, finrank_real_pi_complex])

/-- Positive real Jacobian determinant implies orientation preservation on a model space. -/
private theorem isOrientationPreservingAt_of_det_fderiv_pos {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E ι) {f : E → E} {v : E}
    (hdet : 0 < (fderiv ℝ f v).det) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt o o f v := by
  let D : E ≃L[ℝ] E := (fderiv ℝ f v).toContinuousLinearEquivOfDetNeZero hdet.ne'
  refine (TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o f v D ?_).mpr ?_
  · rw [mfderiv_eq_fderiv]
    exact (fderiv ℝ f v).coe_toContinuousLinearEquivOfDetNeZero hdet.ne'
  · rw [TauCeti.Manifold.Orientation.orientationAt_eq_orientationAt o (f v) v]
    exact (_root_.Orientation.map_eq_iff_det_pos _ _ o.card_eq).mpr hdet

/-- Every regular point of a `ℂ`-differentiable map `f : (Fin s → ℂ) → (Fin s → ℂ)` has real
orientation sign `+1`. -/
private theorem orientationSign_eq_one_of_holomorphic {s : ℕ}
    {f : (Fin s → ℂ) → (Fin s → ℂ)} {z : Fin s → ℂ}
    (hf : DifferentiableAt ℂ f z) (hreg : (fderiv ℂ f z).det ≠ 0) :
    TauCeti.Manifold.Orientation.orientationSign
      (complexOrientation s) (complexOrientation s) f z = 1 := by
  have hfR : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have hdet_pos : 0 < (fderiv ℝ f z).det := by
    rw [hfR]
    exact LinearMap.det_restrictScalars_pos hreg
  exact TauCeti.Manifold.Orientation.orientationSign_of_isOrientationPreservingAt
    (isOrientationPreservingAt_of_det_fderiv_pos (complexOrientation s) hdet_pos)

/-- For a `ℂ`-differentiable map `f`, `(fderiv ℂ f z).det ≠ 0` iff `f` is regular over `ℝ`. -/
private theorem isRegularPoint_iff_complex_det_ne_zero {s : ℕ}
    {f : (Fin s → ℂ) → (Fin s → ℂ)} {z : Fin s → ℂ} (hf : DifferentiableAt ℂ f z) :
    TauCeti.IsRegularPoint 𝓘(ℝ, Fin s → ℂ) 𝓘(ℝ, Fin s → ℂ) f z ↔ (fderiv ℂ f z).det ≠ 0 := by
  rw [TauCeti.isRegularPoint_iff_isInvertible_mfderiv rfl, mfderiv_eq_fderiv]
  have hfR : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hfR]
  have hdet : (((fderiv ℂ f z).restrictScalars ℝ) : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)).det =
      Complex.normSq (fderiv ℂ f z).det :=
    LinearMap.det_restrictScalars_eq_normSq _
  constructor
  · rintro ⟨e, he⟩ h0
    let e' : (Fin s → ℂ) ≃L[ℝ] (Fin s → ℂ) := e
    have hdet0 : (e'.toLinearEquiv : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)).det = 0 := by
      have h1 : (e' : (Fin s → ℂ) →L[ℝ] (Fin s → ℂ)) = (fderiv ℂ f z).restrictScalars ℝ := he
      have h2 : (e'.toLinearEquiv : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)) =
          (((fderiv ℂ f z).restrictScalars ℝ) : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)) :=
        congrArg ContinuousLinearMap.toLinearMap h1
      rw [h2, hdet, h0, map_zero]
    have hmul :
        (e'.toLinearEquiv : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)).det *
          (e'.symm.toLinearEquiv : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)).det = 1 := by
      rw [← LinearMap.det_comp]
      have hcomp :
          (e'.toLinearEquiv : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)).comp
            (e'.symm.toLinearEquiv : (Fin s → ℂ) →ₗ[ℝ] (Fin s → ℂ)) = LinearMap.id := by
        ext v; simp
      rw [hcomp, LinearMap.det_id]
    rw [hdet0, zero_mul] at hmul
    exact zero_ne_one hmul
  · intro hne
    have hpos : 0 < ((fderiv ℂ f z).restrictScalars ℝ).det :=
      LinearMap.det_restrictScalars_pos hne
    exact ⟨((fderiv ℂ f z).restrictScalars ℝ).toContinuousLinearEquivOfDetNeZero hpos.ne',
      ((fderiv ℂ f z).restrictScalars ℝ).coe_toContinuousLinearEquivOfDetNeZero hpos.ne'⟩

/-- Over a regular value of a proper holomorphic map `f : (Fin s → ℂ) → (Fin s → ℂ)`, the fibre is
finite and `TauCeti.degree` equals its cardinality. -/
private theorem degree_eq_ncard_preimage_of_holomorphic {s : ℕ}
    {f : (Fin s → ℂ) → (Fin s → ℂ)} (hf : ContDiff ℂ ∞ f) (hfp : IsProperMap f)
    {y : Fin s → ℂ} (hy : TauCeti.IsRegularValue 𝓘(ℝ, Fin s → ℂ) 𝓘(ℝ, Fin s → ℂ) f y) :
    (f ⁻¹' {y}).Finite ∧
      TauCeti.degree (complexOrientation s) (complexOrientation s) f =
        ((f ⁻¹' {y}).ncard : ℤ) := by
  have hfin : (f ⁻¹' {y}).Finite := by
    have hcomp : IsCompact (f ⁻¹' {y}) := hfp.isCompact_preimage isCompact_singleton
    have hdisc : ∀ x ∈ f ⁻¹' {y}, ∃ V : Set (Fin s → ℂ), IsOpen V ∧ x ∈ V ∧
        V ∩ (f ⁻¹' {y}) = {x} := by
      intro x hx
      have hreg : TauCeti.IsRegularPoint 𝓘(ℝ, Fin s → ℂ) 𝓘(ℝ, Fin s → ℂ) f x :=
        TauCeti.isRegularValue_iff.mp hy x hx
      have hdet : (fderiv ℂ f x).det ≠ 0 :=
        (isRegularPoint_iff_complex_det_ne_zero (hf.differentiable (by simp) x)).mp hreg
      have hfR : HasStrictFDerivAt f ((fderiv ℂ f x).restrictScalars ℝ) x :=
        (hf.restrict_scalars ℝ).contDiffAt.hasStrictFDerivAt
          ((hf.differentiable (by simp) x).hasFDerivAt.restrictScalars ℝ) (by simp)
      have hpos : 0 < ((fderiv ℂ f x).restrictScalars ℝ).det :=
        LinearMap.det_restrictScalars_pos hdet
      let e := ((fderiv ℂ f x).restrictScalars ℝ).toContinuousLinearEquivOfDetNeZero hpos.ne'
      have hstr : HasStrictFDerivAt f (e : (Fin s → ℂ) →L[ℝ] (Fin s → ℂ)) x := by
        simpa [e, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using hfR
      let φ := hstr.toOpenPartialHomeomorph f
      refine ⟨φ.source, φ.open_source, hstr.mem_toOpenPartialHomeomorph_source, ?_⟩
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      constructor
      · rintro ⟨hzs, hfz⟩
        have hx' : x ∈ φ.source := hstr.mem_toOpenPartialHomeomorph_source
        have heq : φ z = φ x := by
          change f z = f x
          rw [hfz, hx]
        exact φ.injOn hzs hx' heq
      · rintro rfl
        exact ⟨hstr.mem_toOpenPartialHomeomorph_source, hx⟩
    choose V hVopen hxV hVinter using fun x : f ⁻¹' {y} ↦ hdisc x.1 x.2
    obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover V hVopen fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    refine (t.image Subtype.val).finite_toSet.subset fun x hx ↦ ?_
    obtain ⟨x', hx't, hxV'⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hmem : x ∈ V x' ∩ f ⁻¹' {y} := ⟨hxV', hx⟩
    rw [hVinter x', mem_singleton_iff] at hmem
    subst hmem
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx't)
  refine ⟨hfin, ?_⟩
  rw [TauCeti.degree_eq_degreeAtRegularValue _ _ (contMDiff_real_of_contDiff_complex hf) hfp hy,
    TauCeti.degreeAtRegularValue_eq_sum_of_finite hfin]
  have hsum : ∑ x ∈ hfin.toFinset,
      TauCeti.Manifold.Orientation.orientationSign
        (complexOrientation s) (complexOrientation s) f x =
      ∑ _x ∈ hfin.toFinset, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hmem : x ∈ f ⁻¹' {y} := hfin.mem_toFinset.mp hx
    have hdet : (fderiv ℂ f x).det ≠ 0 :=
      (isRegularPoint_iff_complex_det_ne_zero (hf.differentiable (by simp) x)).mp
        (TauCeti.isRegularValue_iff.mp hy x hmem)
    exact orientationSign_eq_one_of_holomorphic (hf.differentiable (by simp) x) hdet
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card _ hfin]

/-! ### Part 3: Degree of the Decoupled Monomial Map `z ↦ (c_i * z_i^{d_i} - 1)` -/

/-- For `a ≠ 0` and `d ≥ 1`, `{w : ℂ | w ^ d = a}` is finite with cardinality `d`. -/
private theorem ncard_complex_roots_eq {a : ℂ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    {w : ℂ | w ^ d = a}.Finite ∧ {w : ℂ | w ^ d = a}.ncard = d := by
  let p : Polynomial ℂ := Polynomial.X ^ d - Polynomial.C a
  have hp0 : p ≠ 0 := by
    intro h
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff 0) h
    simp [p, show (0 : ℕ) ≠ d by omega, ha] at hc
  have hsub : {w : ℂ | w ^ d = a} ⊆ (p.roots.toFinset : Set ℂ) := by
    intro w hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
      Polynomial.IsRoot.def, p, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    exact hw
  have hfin : {w : ℂ | w ^ d = a}.Finite := (p.roots.toFinset.finite_toSet).subset hsub
  have hle : {w : ℂ | w ^ d = a}.ncard ≤ d := by
    calc {w : ℂ | w ^ d = a}.ncard
        ≤ (p.roots.toFinset : Set ℂ).ncard := Set.ncard_le_ncard hsub p.roots.toFinset.finite_toSet
      _ = p.roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ d := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp [Polynomial.natDegree_C]
  -- Construct `d` explicit distinct roots using polar form `a = ‖a‖ * exp (I * arg a)`:
  let r : ℝ := (‖a‖ : ℝ) ^ ((d : ℝ)⁻¹)
  let θ : ℝ := Complex.arg a
  let root : Fin d → ℂ := fun k ↦
    (r : ℂ) * Complex.exp (Complex.I * ((θ + 2 * Real.pi * (k.val : ℝ)) / (d : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _
  have hmem : ∀ k : Fin d, root k ∈ {w : ℂ | w ^ d = a} := by
    intro k
    change (root k) ^ d = a
    simp only [root, mul_pow, ← Complex.exp_nat_mul]
    have hrd : (r : ℂ) ^ d = (‖a‖ : ℂ) := by
      have hR : r ^ d = ‖a‖ := by
        rw [show r ^ d = r ^ (d : ℝ) from (Real.rpow_natCast r d).symm]
        dsimp only [r]
        rw [← Real.rpow_mul (norm_nonneg a), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one]
      exact_mod_cast hR
    have hexp : (d : ℂ) * (Complex.I * ((θ + 2 * Real.pi * (k.val : ℝ)) / (d : ℝ))) =
        Complex.I * θ + (k.val : ℤ) * (2 * Real.pi * Complex.I) := by
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp
    rw [hrd, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I a
  have hinj : Function.Injective root := by
    intro k₁ k₂ heq
    have hcancel : Complex.exp (Complex.I * ((θ + 2 * Real.pi * (k₁.val : ℝ)) / (d : ℝ))) =
        Complex.exp (Complex.I * ((θ + 2 * Real.pi * (k₂.val : ℝ)) / (d : ℝ))) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hcancel
    obtain ⟨n, hn⟩ := hcancel
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_eq :
        Complex.I * (((θ + 2 * Real.pi * (k₁.val : ℝ)) / (d : ℝ) : ℝ) : ℂ) -
        Complex.I * (((θ + 2 * Real.pi * (k₂.val : ℝ)) / (d : ℝ) : ℝ) : ℂ) =
        ((n : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
      push_cast; linear_combination hn
    have him := congrArg Complex.im hsub_eq
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, one_mul, mul_zero, mul_one,
      add_zero, zero_add] at him
    have hdiff : ((k₁.val : ℝ) - (k₂.val : ℝ)) / (d : ℝ) = (n : ℝ) := by
      have h1 : (2 * Real.pi) * (((k₁.val : ℝ) - (k₂.val : ℝ)) / (d : ℝ)) =
          (2 * Real.pi) * (n : ℝ) := by
        have : (θ + 2 * Real.pi * (k₁.val : ℝ)) / (d : ℝ) -
            (θ + 2 * Real.pi * (k₂.val : ℝ)) / (d : ℝ) =
            (2 * Real.pi) * (((k₁.val : ℝ) - (k₂.val : ℝ)) / (d : ℝ)) := by ring
        linarith
      exact mul_left_cancel₀ (by positivity) h1
    have hlt1 : (k₁.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr k₁.isLt
    have hlt2 : (k₂.val : ℝ) < (d : ℝ) := Nat.cast_lt.mpr k₂.isLt
    have hbound : |(n : ℝ)| < 1 := by
      rw [← hdiff, abs_div, abs_of_pos hd_pos, div_lt_one hd_pos, abs_lt]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k₁.val, Nat.cast_nonneg (α := ℝ) k₂.val]
    have hn0 : n = 0 := by
      have hZ : |n| < 1 := by exact_mod_cast hbound
      exact Int.abs_lt_one_iff.mp hZ
    rw [hn0, Int.cast_zero, div_eq_zero_iff] at hdiff
    have hk_eq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
      rcases hdiff with h | h
      · linarith
      · exact absurd h hd_pos.ne'
    exact Fin.ext (Nat.cast_injective hk_eq)
  have hge : d ≤ {w : ℂ | w ^ d = a}.ncard := by
    have hcard : (Set.range root).ncard = d := by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hcard.symm.le.trans (Set.ncard_le_ncard (Set.range_subset_iff.mpr hmem) hfin)
  exact ⟨hfin, le_antisymm hle hge⟩

/-- Degree of the decoupled monomial map `G_c(z)_i = c_i * z_i^{d_i} - 1` equals `∏ i, d i`. -/
private theorem degree_decoupled_monomial {s : ℕ} (hs : 1 ≤ s) (d : Fin s → ℕ)
    (hd : ∀ i, 1 ≤ d i) (c : Fin s → ℂ) (hc : ∀ i, c i ≠ 0) :
    let G : (Fin s → ℂ) → (Fin s → ℂ) := fun z i ↦ c i * (z i) ^ (d i) - 1
    ContDiff ℂ ∞ G ∧ IsProperMap G ∧
      TauCeti.degree (complexOrientation s) (complexOrientation s) G =
        ((∏ i : Fin s, d i : ℕ) : ℤ) := by
  intro G
  have hG_smooth : ContDiff ℂ ∞ G :=
    contDiff_pi.mpr fun i ↦
      (contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i).contDiff.pow (d i))).sub
        contDiff_const
  have hG_proper : IsProperMap G := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hG_smooth.continuous, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin s → ℂ)
    have hne_univ : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
    let cmin : ℝ := ((Finset.univ : Finset (Fin s)).image fun i : Fin s ↦ ‖c i‖).min'
      (hne_univ.image fun i : Fin s ↦ ‖c i‖)
    have hcmin_pos : 0 < cmin := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp
        (Finset.min'_mem ((Finset.univ : Finset (Fin s)).image fun i : Fin s ↦ ‖c i‖)
          (hne_univ.image fun i : Fin s ↦ ‖c i‖))
      dsimp only [cmin]; rw [← hi]; exact norm_pos_iff.mpr (hc i)
    let B : ℝ := max 1 ((max R 0 + 1) / cmin)
    refine (isCompact_closedBall (0 : Fin s → ℂ) B).of_isClosed_subset
      (hK.isClosed.preimage hG_smooth.continuous) fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hGz : ‖G z‖ ≤ max R 0 := by
      have h1 : ‖G z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
      exact h1.trans (le_max_left _ _)
    have hGi : ‖c i * (z i) ^ (d i) - 1‖ ≤ max R 0 := (norm_le_pi_norm (G z) i).trans hGz
    have htri : ‖c i‖ * ‖z i‖ ^ (d i) ≤ max R 0 + 1 := by
      have h1 := norm_sub_norm_le (c i * (z i) ^ (d i)) (1 : ℂ)
      rw [norm_mul, norm_pow, norm_one] at h1
      linarith
    have hci : cmin ≤ ‖c i‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hpow : ‖z i‖ ^ (d i) ≤ (max R 0 + 1) / cmin := by
      rw [le_div_iff₀ hcmin_pos]
      nlinarith [pow_nonneg (norm_nonneg (z i)) (d i)]
    by_cases h1 : ‖z i‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      have hle_pow : ‖z i‖ ≤ ‖z i‖ ^ (d i) := by
        calc ‖z i‖ = ‖z i‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖z i‖ ^ (d i) := pow_le_pow_right₀ h1.le (hd i)
      exact (hle_pow.trans hpow).trans (le_max_right _ _)
  -- Show `0` is a regular value of `G` and compute `ncard (G ⁻¹' {0})`:
  have hreg0 : TauCeti.IsRegularValue 𝓘(ℝ, Fin s → ℂ) 𝓘(ℝ, Fin s → ℂ) G 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro z hz
    rw [isRegularPoint_iff_complex_det_ne_zero (hG_smooth.differentiable (by simp) z)]
    have hder : HasFDerivAt G
        (ContinuousLinearMap.pi fun i ↦
          (c i * (d i : ℂ) * (z i) ^ (d i - 1)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i) z := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      have h1 : HasFDerivAt (fun x : Fin s → ℂ ↦ (x i) ^ (d i))
          (((d i : ℂ) * (z i) ^ (d i - 1)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i) z := by
        simpa [smul_smul] using
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i).hasFDerivAt (x := z)).pow
            (d i)
      have h2 := (h1.const_mul (c i)).sub_const (1 : ℂ)
      convert h2 using 1
      ext v; simp [mul_assoc]
    rw [hder.fderiv]
    -- The derivative is diagonal with diagonal entries `c i * d i * z i ^ (d i - 1) ≠ 0`:
    let diag : Fin s → ℂ := fun i ↦ c i * (d i : ℂ) * (z i) ^ (d i - 1)
    have hmat : LinearMap.toMatrix'
        ((ContinuousLinearMap.pi fun i ↦
          diag i • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i).toLinearMap) =
        Matrix.diagonal diag := by
      ext i j
      simp [LinearMap.toMatrix'_apply, Matrix.diagonal_apply, Pi.single_apply]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix' (A := ℂ), hmat, Matrix.det_diagonal,
      Finset.prod_ne_zero_iff]
    intro i _
    have hzi : c i * (z i) ^ (d i) = 1 := sub_eq_zero.mp (congrFun hz i)
    have hzi0 : z i ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by have := hd i; omega), mul_zero] at hzi
      exact zero_ne_one hzi
    exact mul_ne_zero (mul_ne_zero (hc i) (Nat.cast_ne_zero.mpr (by have := hd i; omega)))
      (pow_ne_zero _ hzi0)
  have hcard : (G ⁻¹' {0}).ncard = ∏ i : Fin s, d i := by
    have hset : G ⁻¹' {0} = Set.univ.pi fun i : Fin s ↦ {w : ℂ | w ^ (d i) = (c i)⁻¹} := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply, G, sub_eq_zero,
        mem_univ_pi, mem_ofPred_eq]
      refine forall_congr' fun i ↦ ?_
      constructor <;> intro h
      · calc (z i) ^ (d i) = (c i)⁻¹ * (c i * (z i) ^ (d i)) := (inv_mul_cancel_left₀ (hc i) _).symm
          _ = (c i)⁻¹ := by rw [h, mul_one]
      · rw [h, mul_inv_cancel₀ (hc i)]
    rw [hset]
    have hfin_i : ∀ i : Fin s, ({w : ℂ | w ^ (d i) = (c i)⁻¹}).Finite :=
      fun i ↦ (ncard_complex_roots_eq (inv_ne_zero (hc i)) (hd i)).1
    let S : Fin s → Finset ℂ := fun i ↦ (hfin_i i).toFinset
    have hpi_eq : (Set.univ.pi fun i : Fin s ↦ {w : ℂ | w ^ (d i) = (c i)⁻¹}) =
        ((Fintype.piFinset S : Finset (Fin s → ℂ)) : Set (Fin s → ℂ)) := by
      ext z; simp [S]
    rw [hpi_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Set.ncard_eq_toFinset_card _ (hfin_i i)]
    exact (ncard_complex_roots_eq (inv_ne_zero (hc i)) (hd i)).2
  refine ⟨hG_smooth, hG_proper, ?_⟩
  rw [(degree_eq_ncard_preimage_of_holomorphic hG_smooth hG_proper hreg0).2, hcard]

/-! ### Part 4: Weak Bézout Theorem -/

/-- Homogeneity scaling for `MvPolynomial.eval` of a homogeneous polynomial. -/
private theorem eval_smul_of_isHomogeneous {R : Type*} [CommSemiring R] {s n : ℕ}
    {p : MvPolynomial (Fin s) R} (hp : p.IsHomogeneous n) (a : R) (w : Fin s → R) :
    MvPolynomial.eval (a • w) p = a ^ n * MvPolynomial.eval w p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i : Fin s, e i = n := by
    have h := hp (MvPolynomial.mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- Existence of a generic `c : Fin s → ℂ` with `c i ≠ 0` such that the top-degree homogeneous
homotopy has no nontrivial zero `(w, t) ∈ (ℂ^s \ {0}) × (0, 1]`. -/
private theorem exists_generic_homotopy_coeff {s : ℕ} (P : Fin s → MvPolynomial (Fin s) ℂ)
    (d : Fin s → ℕ) :
    ∃ c : Fin s → ℂ, (∀ i, c i ≠ 0) ∧
      ∀ (w : Fin s → ℂ) (t : ℝ), 0 < t → t ≤ 1 → w ≠ 0 →
        ¬(∀ i, (1 - (t : ℂ)) * MvPolynomial.eval w (MvPolynomial.homogeneousComponent (d i) (P i)) +
          (t : ℂ) * c i * (w i) ^ (d i) = 0) := by
  -- For each nonempty subset `I` of `Fin s` with chosen `i₀ ∈ I`, the bad `c`'s with `supp w = I`
  -- lie in the image of a smooth map from real dimension `2 * s - 1 < 2 * s`.
  let BadZero (i : Fin s) : Set (Fin s → ℂ) := {c | c i = 0}
  have hBadZero_null : ∀ i : Fin s, volume (BadZero i) = 0 := by
    intro i
    let E₀ := {j : Fin s // j ≠ i} → ℂ
    let φ : E₀ → (Fin s → ℂ) := fun x j ↦ if h : j = i then 0 else x ⟨j, h⟩
    have hdiff : DifferentiableOn ℝ φ Set.univ := by
      refine (differentiable_pi.mpr fun j ↦ ?_).differentiableOn
      by_cases h : j = i
      · simp [φ, h]
      · simp only [φ, h, ↓reduceDIte]
        exact differentiable_apply (⟨j, h⟩ : {k : Fin s // k ≠ i})
    have hdim : Module.finrank ℝ E₀ < Module.finrank ℝ (Fin s → ℂ) := by
      have hcard : Fintype.card {j : Fin s // j ≠ i} = s - 1 := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun j : Fin s ↦ j ≠ i) = Finset.univ.erase i := by
          ext j; simp
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, hcard,
        Complex.finrank_real_complex, finrank_real_pi_complex, smul_eq_mul]
      have hi : 0 < s := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      omega
    have hsub : BadZero i ⊆ φ '' Set.univ := by
      intro c hc
      refine ⟨(fun j : {j : Fin s // j ≠ i} ↦ c j.1), mem_univ _, funext fun j ↦ ?_⟩
      by_cases h : j = i
      · subst h; simp only [φ, ↓reduceDIte]; exact hc.symm
      · simp [φ, h]
    exact measure_mono_null hsub (hdiff.addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim)
  let BadSupp (I : Finset (Fin s)) : Set (Fin s → ℂ) :=
    {c | ∃ (w : Fin s → ℂ) (t : ℝ), 0 < t ∧ t ≤ 1 ∧ (∀ i, w i ≠ 0 ↔ i ∈ I) ∧
      ∀ i, (1 - (t : ℂ)) * MvPolynomial.eval w (MvPolynomial.homogeneousComponent (d i) (P i)) +
        (t : ℂ) * c i * (w i) ^ (d i) = 0}
  have hBadSupp_null : ∀ I : Finset (Fin s), I.Nonempty → volume (BadSupp I) = 0 := by
    intro I hI
    obtain ⟨i₀, hi₀⟩ := hI
    let E_in := {j : Fin s // j ∈ I ∧ j ≠ i₀} → ℂ
    let E_out := {j : Fin s // j ∉ I} → ℂ
    let Dom := E_in × ℝ × E_out
    let U : Set Dom := {p | (∀ j, p.1 j ≠ 0) ∧ 0 < p.2.1}
    let mkW : E_in → (Fin s → ℂ) := fun win j ↦
      if h : j = i₀ then 1 else if hI : j ∈ I then win ⟨j, hI, h⟩ else 0
    let Φ : Dom → (Fin s → ℂ) := fun p j ↦
      if hI : j ∈ I then
        -((1 - (p.2.1 : ℂ)) *
          MvPolynomial.eval (mkW p.1) (MvPolynomial.homogeneousComponent (d j) (P j))) /
          ((p.2.1 : ℂ) * (mkW p.1 j) ^ (d j))
      else p.2.2 ⟨j, hI⟩
    have hdim : Module.finrank ℝ Dom < Module.finrank ℝ (Fin s → ℂ) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
        Module.finrank_pi_fintype, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ,
        Complex.finrank_real_complex, finrank_real_pi_complex, smul_eq_mul, smul_eq_mul]
      have hcard_in : Fintype.card {j : Fin s // j ∈ I ∧ j ≠ i₀} = I.card - 1 := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun j : Fin s ↦ j ∈ I ∧ j ≠ i₀) = I.erase i₀ := by
          ext j; simp [and_comm]
        rw [heq, Finset.card_erase_of_mem hi₀]
      have hcard_out : Fintype.card {j : Fin s // j ∉ I} = s - I.card := by
        rw [Fintype.card_subtype]
        have heq : (Finset.univ.filter fun j : Fin s ↦ j ∉ I) = Finset.univ \ I := by
          ext j; simp
        rw [heq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      rw [hcard_in, hcard_out]
      have hIpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨i₀, hi₀⟩
      have hIle : I.card ≤ s := by
        simpa using Finset.card_le_univ I
      omega
    have hdiff : DifferentiableOn ℝ Φ U := by
      intro p hp
      have hfst : DifferentiableAt ℝ (fun q : Dom ↦ q.1) p :=
        (ContinuousLinearMap.fst ℝ E_in (ℝ × E_out)).differentiableAt
      have hsnd : DifferentiableAt ℝ (fun q : Dom ↦ q.2) p :=
        (ContinuousLinearMap.snd ℝ E_in (ℝ × E_out)).differentiableAt
      have hmkW : DifferentiableAt ℝ (fun q : Dom ↦ mkW q.1) p := by
        refine differentiableAt_pi.mpr fun j ↦ ?_
        by_cases hj0 : j = i₀
        · simp [mkW, hj0]
        · by_cases hjI : j ∈ I
          · simp only [mkW, hj0, hjI, ↓reduceDIte]
            exact (differentiableAt_apply ⟨j, hjI, hj0⟩ p.1).comp p hfst
          · simp [mkW, hj0, hjI]
      refine (differentiableAt_pi.mpr fun j ↦ ?_).differentiableWithinAt
      by_cases hjI : j ∈ I
      · simp only [Φ, hjI, ↓reduceDIte]
        have ht : DifferentiableAt ℝ (fun q : Dom ↦ (q.2.1 : ℂ)) p :=
          Complex.ofRealCLM.differentiableAt.comp p
            ((ContinuousLinearMap.fst ℝ ℝ E_out).differentiableAt.comp p hsnd)
        let ev : (Fin s → ℂ) → ℂ := fun x ↦
          MvPolynomial.eval x (MvPolynomial.homogeneousComponent (d j) (P j))
        have hev : DifferentiableAt ℝ ev (mkW p.1) :=
          ((contDiff_mvPolynomial_eval
              (MvPolynomial.homogeneousComponent (d j) (P j))).differentiable (by simp)
            (mkW p.1)).restrictScalars ℝ
        have hpoly : DifferentiableAt ℝ (ev ∘ fun q : Dom ↦ mkW q.1) p :=
          DifferentiableAt.comp p hev hmkW
        have hnum : DifferentiableAt ℝ (fun q : Dom ↦
            -((1 - (q.2.1 : ℂ)) * ev (mkW q.1))) p :=
          (((differentiableAt_const (1 : ℂ)).sub ht).mul hpoly).neg
        have hwj : DifferentiableAt ℝ (fun q : Dom ↦ mkW q.1 j) p :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℂ) j).differentiableAt.comp p
            hmkW
        have hden : DifferentiableAt ℝ (fun q : Dom ↦ (q.2.1 : ℂ) * (mkW q.1 j) ^ (d j)) p :=
          ht.mul (hwj.pow (d j))
        have hden0 : (p.2.1 : ℂ) * (mkW p.1 j) ^ (d j) ≠ 0 := by
          have hw0 : mkW p.1 j ≠ 0 := by
            by_cases hj0 : j = i₀
            · simp [mkW, hj0]
            · simp only [mkW, hj0, hjI, ↓reduceDIte]; exact hp.1 ⟨j, hjI, hj0⟩
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.2.ne') (pow_ne_zero _ hw0)
        have hdiv : DifferentiableAt ℝ (fun q : Dom ↦
            (-((1 - (q.2.1 : ℂ)) * ev (mkW q.1))) * ((q.2.1 : ℂ) * (mkW q.1 j) ^ (d j))⁻¹) p :=
          hnum.mul (((differentiableAt_inv (𝕜 := ℂ) hden0).restrictScalars ℝ).comp p hden)
        convert hdiv using 1
        funext q
        simp [ev, div_eq_mul_inv]
      · simp only [Φ, hjI, ↓reduceDIte]
        exact (differentiableAt_apply ⟨j, hjI⟩ p.2.2).comp p
          ((ContinuousLinearMap.snd ℝ ℝ E_out).differentiableAt.comp p hsnd)
    have hsub : BadSupp I ⊆ Φ '' U := by
      rintro c ⟨w, t, ht0, _, hsupp, heq⟩
      have hwi0 : w i₀ ≠ 0 := (hsupp i₀).mpr hi₀
      let w' : Fin s → ℂ := (w i₀)⁻¹ • w
      have hw'i0 : w' i₀ = 1 := inv_mul_cancel₀ hwi0
      have hw'supp : ∀ j, w' j ≠ 0 ↔ j ∈ I := by
        intro j
        simp only [w', Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff,
          and_iff_right (inv_ne_zero hwi0), hsupp]
      have hw'eq : ∀ j, (1 - (t : ℂ)) *
          MvPolynomial.eval w' (MvPolynomial.homogeneousComponent (d j) (P j)) +
          (t : ℂ) * c j * (w' j) ^ (d j) = 0 := by
        intro j
        rw [eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
        simp only [w', Pi.smul_apply, smul_eq_mul, mul_pow]
        have h1 := heq j
        calc (1 - (t : ℂ)) * ((w i₀)⁻¹ ^ (d j) *
              MvPolynomial.eval w (MvPolynomial.homogeneousComponent (d j) (P j))) +
            (t : ℂ) * c j * ((w i₀)⁻¹ ^ (d j) * w j ^ (d j))
            = (w i₀)⁻¹ ^ (d j) * ((1 - (t : ℂ)) *
              MvPolynomial.eval w (MvPolynomial.homogeneousComponent (d j) (P j)) +
              (t : ℂ) * c j * w j ^ (d j)) := by ring
          _ = 0 := by rw [h1, mul_zero]
      let p : Dom := (fun j ↦ w' j.1, t, fun j ↦ c j.1)
      have hpU : p ∈ U := ⟨fun j ↦ (hw'supp j.1).mpr j.2.1, ht0⟩
      have hmkW : mkW p.1 = w' := by
        funext j
        by_cases hj0 : j = i₀
        · subst hj0; simp [mkW, hw'i0]
        · by_cases hjI : j ∈ I
          · simp [mkW, hj0, hjI, p]
          · simp only [mkW, hj0, hjI, ↓reduceDIte]
            exact (not_not.mp (mt (hw'supp j).mp hjI)).symm
      refine ⟨p, hpU, funext fun j ↦ ?_⟩
      by_cases hjI : j ∈ I
      · simp only [Φ, hjI, ↓reduceDIte, hmkW]
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have hwj0 : w' j ≠ 0 := (hw'supp j).mpr hjI
        have hden0 : (t : ℂ) * (w' j) ^ (d j) ≠ 0 := mul_ne_zero htC (pow_ne_zero _ hwj0)
        rw [div_eq_iff hden0]
        have := hw'eq j
        linear_combination -this
      · simp [Φ, hjI, p]
    exact measure_mono_null hsub (hdiff.addHaar_image_eq_zero_of_finrank_lt_finrank volume hdim)
  let neSubsets : Finset (Finset (Fin s)) :=
    (Finset.univ : Finset (Finset (Fin s))).filter Finset.Nonempty
  let BadAll : Set (Fin s → ℂ) :=
    (⋃ i : Fin s, BadZero i) ∪ (⋃ I ∈ (neSubsets : Set (Finset (Fin s))), BadSupp I)
  have hBadAll_null : volume BadAll = 0 := by
    refine measure_union_null (measure_iUnion_null hBadZero_null) ?_
    rw [measure_biUnion_null_iff neSubsets.countable_toSet]
    intro I hI
    exact hBadSupp_null I (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
  have hne : BadAllᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    have huniv : volume (Set.univ : Set (Fin s → ℂ)) = 0 := hemp ▸ hBadAll_null
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty huniv
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, fun i hi ↦ hc (Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)), ?_⟩
  intro w t ht0 ht1 hw0 hsys
  let I : Finset (Fin s) := Finset.univ.filter fun i ↦ w i ≠ 0
  have hI : I.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  apply hc
  refine Or.inr (Set.mem_biUnion
    (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)) ?_)
  exact ⟨w, t, ht0, ht1, fun i ↦ by simp [I], hsys⟩

/-- Lower-degree polynomial terms vanish when divided by `R ^ d` as `R → ∞`. -/
private theorem tendsto_eval_div_pow_eq_homogeneous {s d : ℕ} (p : MvPolynomial (Fin s) ℂ)
    (hp : p.totalDegree ≤ d) {u : ℕ → Fin s → ℂ} {r : ℕ → ℝ} {w : Fin s → ℂ}
    (hu : Tendsto u atTop (𝓝 w)) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n ↦ MvPolynomial.eval (r n • u n) p / ((r n : ℂ) ^ d)) atTop
      (𝓝 (MvPolynomial.eval w (MvPolynomial.homogeneousComponent d p))) := by
  have hdecomp : p = ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := p)]
    refine Finset.sum_subset (f := fun k ↦ MvPolynomial.homogeneousComponent k p)
      (Finset.range_mono (by omega : p.totalDegree + 1 ≤ d + 1)) fun k hk hnot ↦ ?_
    exact MvPolynomial.homogeneousComponent_eq_zero k p (by
      simp only [Finset.mem_range] at hk hnot; omega)
  have hterm : ∀ k ∈ Finset.range (d + 1),
      Tendsto (fun n ↦ MvPolynomial.eval (r n • u n) (MvPolynomial.homogeneousComponent k p) /
          ((r n : ℂ) ^ d)) atTop
        (𝓝 (if k = d then MvPolynomial.eval w (MvPolynomial.homogeneousComponent d p) else 0)) := by
    intro k hk
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcont : Tendsto (fun n ↦ MvPolynomial.eval (u n)
        (MvPolynomial.homogeneousComponent k p)) atTop
        (𝓝 (MvPolynomial.eval w (MvPolynomial.homogeneousComponent k p))) :=
      ((contDiff_mvPolynomial_eval _).continuous.tendsto w).comp hu
    by_cases hkd : k = d
    · subst hkd
      simp only [↓reduceIte]
      refine hcont.congr' ?_
      filter_upwards [hr.eventually_gt_atTop 0] with n hn
      have hr0 : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      have hsmul : r n • u n = (r n : ℂ) • u n := by
        ext i; simp [Complex.real_smul]
      rw [hsmul, eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _),
        mul_div_cancel_left₀ _ (pow_ne_zero _ hr0)]
    · simp only [hkd, ↓reduceIte]
      have hsub : 1 ≤ d - k := by omega
      have hinv : Tendsto (fun n ↦ ((r n : ℂ) ^ (d - k))⁻¹) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun n ↦ (r n) ^ (d - k)) atTop atTop :=
          (tendsto_pow_atTop (by omega)).comp hr
        exact (tendsto_inv_atTop_zero.comp h1).congr' (by
          filter_upwards [hr.eventually_gt_atTop 0] with n hn
          simp [norm_inv, norm_pow, abs_of_pos hn])
      have hprod := hinv.mul hcont
      rw [zero_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [hr.eventually_gt_atTop 0] with n hn
      have hr0 : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      have hsmul : r n • u n = (r n : ℂ) • u n := by ext i; simp [Complex.real_smul]
      rw [hsmul, eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _)]
      have hpow : (r n : ℂ) ^ d = (r n : ℂ) ^ k * (r n : ℂ) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkle]
      rw [hpow]; field_simp
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range (d + 1),
      MvPolynomial.eval (r n • u n) (MvPolynomial.homogeneousComponent k p) / ((r n : ℂ) ^ d))
      atTop (𝓝 (∑ k ∈ Finset.range (d + 1),
        if k = d then MvPolynomial.eval w (MvPolynomial.homogeneousComponent d p) else 0)) := by
    have hgen : ∀ (S : Finset ℕ) (f : ℕ → ℕ → ℂ) (l : ℕ → ℂ),
        (∀ k ∈ S, Tendsto (f k) atTop (𝓝 (l k))) →
        Tendsto (fun n ↦ ∑ k ∈ S, f k n) atTop (𝓝 (∑ k ∈ S, l k)) := by
      intro S f l hf
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact (hf a (Finset.mem_cons_self a s)).add
          (ih fun k hk ↦ hf k (Finset.mem_cons.mpr (Or.inr hk)))
    exact hgen (Finset.range (d + 1)) _ _ hterm
  rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d,
    ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self d))] at hsum
  refine hsum.congr fun n ↦ ?_
  conv_rhs => rw [hdecomp]
  rw [map_sum, Finset.sum_div]

/-- **Weak Bézout Theorem**: a polynomial system `P : Fin s → MvPolynomial (Fin s) ℂ` of degrees
`≤ d i` (`1 ≤ d i`) has at most `∏ i, d i` regular zeros. -/
theorem card_regularZeros_le_prod_deg {s : ℕ} (P : Fin s → MvPolynomial (Fin s) ℂ)
    (d : Fin s → ℕ) (hd : ∀ i, 1 ≤ d i) (hdeg : ∀ i, (P i).totalDegree ≤ d i)
    (S : Finset (Fin s → ℂ))
    (hS : ∀ z ∈ S, (∀ i, MvPolynomial.eval z (P i) = 0) ∧
      (fderiv ℂ (fun x i ↦ MvPolynomial.eval x (P i)) z).det ≠ 0) :
    S.card ≤ ∏ i : Fin s, d i := by
  by_cases hs : s = 0
  · subst hs
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    simpa using hcard
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
  let F : (Fin s → ℂ) → (Fin s → ℂ) := fun z i ↦ MvPolynomial.eval z (P i)
  have hF_smooth : ContDiff ℂ ∞ F := contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval (P i)
  obtain ⟨c, hc0, hc_gen⟩ := exists_generic_homotopy_coeff P d
  let G : (Fin s → ℂ) → (Fin s → ℂ) := fun z i ↦ c i * (z i) ^ (d i) - 1
  obtain ⟨hG_smooth, hG_proper, hG_deg⟩ := degree_decoupled_monomial hs1 d hd c hc0
  let H : (Fin s → ℂ) → ℝ → (Fin s → ℂ) := fun z t i ↦
    (1 - (t : ℂ)) * F z i + (t : ℂ) * G z i
  -- Step 1: For every `t₀ ∈ (0, 1]`, the homotopy `(z, u) ↦ H z (t₀ + (1 - t₀) * u)` is proper.
  have hH_proper : ∀ t₀ : ℝ, 0 < t₀ → t₀ ≤ 1 →
      IsProperMap (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ H p.1 (t₀ + (1 - t₀) * p.2.1)) := by
    intro t₀ ht₀0 ht₀1
    let τ : Icc (0 : ℝ) 1 → ℝ := fun u ↦ t₀ + (1 - t₀) * u.1
    have hcont : Continuous fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ H p.1 (τ p.2) := by
      refine continuous_pi fun i ↦ ?_
      have hτ : Continuous fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ (τ p.2 : ℂ) :=
        Complex.continuous_ofReal.comp
          (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
      exact (((continuous_const.sub hτ).mul
          ((continuous_apply i).comp (hF_smooth.continuous.comp continuous_fst))).add
        (hτ.mul ((continuous_apply i).comp (hG_smooth.continuous.comp continuous_fst))))
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hcont, fun K hK ↦ ?_⟩
    -- Boundedness of preimage via contradiction + unit sphere compactness!
    have hbdd : ∃ B : ℝ, ∀ p : (Fin s → ℂ) × Icc (0 : ℝ) 1,
        H p.1 (τ p.2) ∈ K → ‖p.1‖ ≤ B := by
      by_contra hunbdd
      push Not at hunbdd
      choose p hpK hpnorm using fun n : ℕ ↦ hunbdd (n + 1 : ℝ)
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin s → ℂ)
      have hnorm_pos : ∀ n, (0 : ℝ) < ‖(p n).1‖ := fun n ↦ by
        have := hpnorm n; linarith
      let r : ℕ → ℝ := fun n ↦ ‖(p n).1‖
      let u : ℕ → Fin s → ℂ := fun n ↦ (r n)⁻¹ • (p n).1
      have hr_top : Tendsto r atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (hpnorm n).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : Fin s → ℂ) 1 := by
        intro n
        simp only [Metric.mem_sphere, dist_zero_right, u, r, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (hnorm_pos n).ne'
      have hcomp_prod :
          IsCompact (Metric.sphere (0 : Fin s → ℂ) 1 ×ˢ (Set.univ : Set (Icc (0 : ℝ) 1))) :=
        (isCompact_sphere _ _).prod isCompact_univ
      obtain ⟨⟨w, u₀⟩, ⟨hw_sph, -⟩, φ, hφ_mono, hφ_tend⟩ :=
        hcomp_prod.tendsto_subseq (x := fun n ↦ (u n, (p n).2)) fun n ↦ ⟨hu_sphere n, mem_univ _⟩
      have hu_tend : Tendsto (u ∘ φ) atTop (𝓝 w) := (continuous_fst.tendsto _).comp hφ_tend
      have ht_tend : Tendsto (fun n ↦ τ (p (φ n)).2) atTop (𝓝 (τ u₀)) :=
        ((continuous_const.add (continuous_const.mul continuous_subtype_val)).tendsto u₀).comp
          ((continuous_snd.tendsto _).comp hφ_tend)
      have hτ0 : 0 < τ u₀ := by
        have : 0 ≤ (1 - t₀) * u₀.1 := mul_nonneg (by linarith) u₀.2.1
        dsimp only [τ]; linarith
      have hτ1 : τ u₀ ≤ 1 := by
        have : (1 - t₀) * u₀.1 ≤ 1 - t₀ := by nlinarith [u₀.2.2]
        dsimp only [τ]; linarith
      have hw0 : w ≠ 0 := by
        intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hw_sph
        exact zero_ne_one hw_sph
      refine hc_gen w (τ u₀) hτ0 hτ1 hw0 fun i ↦ ?_
      have hrφ : Tendsto (r ∘ φ) atTop atTop := hr_top.comp hφ_mono.tendsto_atTop
      -- Divide `H (p (φ n)).1 (τ (p (φ n)).2) i` by `(r (φ n))^(d i)` and take limit!
      have hH_zero : Tendsto (fun n ↦ H (p (φ n)).1 (τ (p (φ n)).2) i / ((r (φ n) : ℂ) ^ (d i)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hpow_top : Tendsto (fun n ↦ (r (φ n)) ^ (d i)) atTop atTop :=
          (tendsto_pow_atTop (by have := hd i; omega)).comp hrφ
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := max R 0)).mul (tendsto_inv_atTop_zero.comp hpow_top) |>
            fun h ↦ by simpa using h)
        filter_upwards [hrφ.eventually_gt_atTop 0] with n hn
        have hbn : ‖H (p (φ n)).1 (τ (p (φ n)).2) i‖ ≤ max R 0 := by
          have h1 := norm_le_pi_norm (H (p (φ n)).1 (τ (p (φ n)).2)) i
          have h2 : ‖H (p (φ n)).1 (τ (p (φ n)).2)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR (hpK (φ n))
          exact h1.trans (h2.trans (le_max_left _ _))
        have hpos : 0 < r (φ n) := hn
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hbn (inv_nonneg.mpr (pow_nonneg hpos.le _))
      have hH_lim : Tendsto (fun n ↦ H (p (φ n)).1 (τ (p (φ n)).2) i / ((r (φ n) : ℂ) ^ (d i)))
          atTop (𝓝 ((1 - (τ u₀ : ℂ)) *
            MvPolynomial.eval w (MvPolynomial.homogeneousComponent (d i) (P i)) +
            (τ u₀ : ℂ) * c i * (w i) ^ (d i))) := by
        have hF_lim := tendsto_eval_div_pow_eq_homogeneous (P i) (hdeg i) hu_tend hrφ
        have hG_lim : Tendsto (fun n ↦ G (r (φ n) • u (φ n)) i / ((r (φ n) : ℂ) ^ (d i)))
            atTop (𝓝 (c i * (w i) ^ (d i))) := by
          have hpow_top : Tendsto (fun n ↦ (r (φ n)) ^ (d i)) atTop atTop :=
            (tendsto_pow_atTop (by have := hd i; omega)).comp hrφ
          have hinv0 : Tendsto (fun n ↦ ((r (φ n) : ℂ) ^ (d i))⁻¹) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            exact (tendsto_inv_atTop_zero.comp hpow_top).congr' (by
              filter_upwards [hrφ.eventually_gt_atTop 0] with n hn
              have hpos : 0 < r (φ n) := hn
              simp [norm_inv, norm_pow, abs_of_pos hpos])
          have hwi : Tendsto (fun n ↦ c i * (u (φ n) i) ^ (d i) - ((r (φ n) : ℂ) ^ (d i))⁻¹)
              atTop (𝓝 (c i * (w i) ^ (d i) - 0)) :=
            (tendsto_const_nhds.mul
              ((((continuous_apply i).tendsto w).comp hu_tend).pow (d i))).sub hinv0
          rw [sub_zero] at hwi
          refine hwi.congr' ?_
          filter_upwards [hrφ.eventually_gt_atTop 0] with n hn
          have hr0 : (r (φ n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
          simp only [G, Pi.smul_apply, Complex.real_smul, mul_pow]
          field_simp
        have hτC : Tendsto (fun n ↦ (τ (p (φ n)).2 : ℂ)) atTop (𝓝 (τ u₀ : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp ht_tend
        have hcomb := (((tendsto_const_nhds (x := (1 : ℂ))).sub hτC).mul hF_lim).add
          (hτC.mul hG_lim)
        have hcomb' : Tendsto (fun n ↦
            (1 - (τ (p (φ n)).2 : ℂ)) * (F (r (φ n) • u (φ n)) i / (r (φ n) : ℂ) ^ (d i)) +
            (τ (p (φ n)).2 : ℂ) * (G (r (φ n) • u (φ n)) i / (r (φ n) : ℂ) ^ (d i))) atTop
            (𝓝 ((1 - (τ u₀ : ℂ)) *
              MvPolynomial.eval w (MvPolynomial.homogeneousComponent (d i) (P i)) +
              (τ u₀ : ℂ) * c i * (w i) ^ (d i))) := by
          simpa [mul_assoc] using hcomb
        refine hcomb'.congr fun n ↦ ?_
        have hru : r (φ n) • u (φ n) = (p (φ n)).1 := by
          dsimp only [u]; rw [smul_inv_smul₀ (hnorm_pos (φ n)).ne']
        simp only [H, hru]; ring
      exact tendsto_nhds_unique hH_lim hH_zero
    obtain ⟨B, hB⟩ := hbdd
    exact ((isCompact_closedBall (0 : Fin s → ℂ) B).prod isCompact_univ).of_isClosed_subset
      (hK.isClosed.preimage hcont) fun p hp ↦
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hB p hp, mem_univ _⟩
  -- Step 2: By IFT at each `z ∈ S`, `(z, t) ↦ (H z t, t)` is a local diffeomorphism near `(z, 0)`.
  have hloc : ∀ z ∈ S, ∀ r > 0, ∃ δ > 0, ∃ ε > 0,
      ∀ t, 0 < t → t < δ → ∀ a ∈ Metric.ball (0 : Fin s → ℂ) ε,
        ∃ z' ∈ Metric.ball z r, H z' t = a := by
    intro z hz r hr
    let Φ : (Fin s → ℂ) × ℝ → (Fin s → ℂ) × ℝ := fun p ↦ (H p.1 p.2, p.2)
    have hΦ_smooth : ContDiff ℝ ∞ Φ := by
      refine (contDiff_pi.mpr fun i ↦ ?_).prodMk contDiff_snd
      have ht : ContDiff ℝ ∞ (fun p : (Fin s → ℂ) × ℝ ↦ (p.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd
      have hFi : ContDiff ℝ ∞ (fun p : (Fin s → ℂ) × ℝ ↦ F p.1 i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℂ) i).contDiff).comp
          ((hF_smooth.restrict_scalars ℝ).comp contDiff_fst)
      have hGi : ContDiff ℝ ∞ (fun p : (Fin s → ℂ) × ℝ ↦ G p.1 i) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℂ) i).contDiff).comp
          ((hG_smooth.restrict_scalars ℝ).comp contDiff_fst)
      exact ((contDiff_const.sub ht).mul hFi).add (ht.mul hGi)
    -- Derivative of `Φ` at `(z, 0)` is block-triangular with invertible diagonal `(DF(z), 1)`:
    let A : (Fin s → ℂ) →L[ℝ] (Fin s → ℂ) := (fderiv ℂ F z).restrictScalars ℝ
    have hA_det : 0 < A.det := LinearMap.det_restrictScalars_pos (hS z hz).2
    let eA : (Fin s → ℂ) ≃L[ℝ] (Fin s → ℂ) := A.toContinuousLinearEquivOfDetNeZero hA_det.ne'
    have hDΦ : HasStrictFDerivAt Φ (fderiv ℝ Φ (z, 0)) (z, 0) :=
      hΦ_smooth.contDiffAt.hasStrictFDerivAt
        (hΦ_smooth.differentiable (by simp) (z, 0)).hasFDerivAt (by simp)
    have hDF_fst : ∀ v : Fin s → ℂ, fderiv ℝ Φ (z, 0) (v, 0) = (A v, 0) := by
      intro v
      have harg : HasFDerivAt (fun x : Fin s → ℂ ↦ (x, (0 : ℝ)))
          ((ContinuousLinearMap.id ℝ (Fin s → ℂ)).prod (0 : (Fin s → ℂ) →L[ℝ] ℝ)) z :=
        (hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)
      have hcomp : HasFDerivAt (fun x : Fin s → ℂ ↦ Φ (x, 0))
          ((fderiv ℝ Φ (z, 0)).comp
            ((ContinuousLinearMap.id ℝ (Fin s → ℂ)).prod (0 : (Fin s → ℂ) →L[ℝ] ℝ))) z :=
        hDΦ.hasFDerivAt.comp z harg
      have hcomp' : (fun x : Fin s → ℂ ↦ Φ (x, 0)) = fun x ↦ (F x, (0 : ℝ)) := by
        funext x; ext <;> simp [Φ, H]
      have hF' : HasFDerivAt (fun x : Fin s → ℂ ↦ (F x, (0 : ℝ)))
          (A.prod (0 : (Fin s → ℂ) →L[ℝ] ℝ)) z :=
        ((hF_smooth.differentiable (by simp) z).hasFDerivAt.restrictScalars ℝ).prodMk
          (hasFDerivAt_const (0 : ℝ) z)
      rw [hcomp'] at hcomp
      have heq := hcomp.unique hF'
      exact congrArg (fun L ↦ L v) heq
    have hDF_snd : (fderiv ℝ Φ (z, 0) (0, 1)).2 = 1 := by
      have hcomp : HasFDerivAt (fun t : ℝ ↦ (Φ (z, t)).2)
          ((ContinuousLinearMap.snd ℝ (Fin s → ℂ) ℝ).comp
            ((fderiv ℝ Φ (z, 0)).comp
              ((0 : ℝ →L[ℝ] (Fin s → ℂ)).prod (ContinuousLinearMap.id ℝ ℝ)))) 0 :=
        ((ContinuousLinearMap.snd ℝ (Fin s → ℂ) ℝ).hasFDerivAt.comp (z, 0) hDΦ.hasFDerivAt).comp 0
          ((hasFDerivAt_const z (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))
      have hid : (fun t : ℝ ↦ (Φ (z, t)).2) = id := rfl
      rw [hid] at hcomp
      exact congrArg (fun L ↦ L 1) (hcomp.unique (hasFDerivAt_id (0 : ℝ)))
    -- Invertibility of `fderiv ℝ Φ (z, 0)`:
    have hbij : Function.Bijective (fderiv ℝ Φ (z, 0)) := by
      have hinj : Function.Injective (fderiv ℝ Φ (z, 0)) := by
        intro p₁ p₂ hp
        have hsub : fderiv ℝ Φ (z, 0) (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
        have hdecomp : p₁ - p₂ = (p₁.1 - p₂.1, 0) + (p₁.2 - p₂.2) • ((0 : Fin s → ℂ), (1 : ℝ)) := by
          ext <;> simp
        rw [hdecomp, map_add, map_smul, hDF_fst] at hsub
        have hsnd := congrArg Prod.snd hsub
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, zero_add, hDF_snd, mul_one,
          Prod.snd_zero] at hsnd
        rw [hsnd, zero_smul, add_zero] at hsub
        have hfst := congrArg Prod.fst hsub
        simp only [Prod.fst_zero] at hfst
        have hAinj : Function.Injective A := by
          have : (A : (Fin s → ℂ) → (Fin s → ℂ)) = eA :=
            (A.coe_toContinuousLinearEquivOfDetNeZero hA_det.ne').symm ▸ rfl
          rw [this]; exact eA.injective
        have h1 : p₁.1 - p₂.1 = 0 := hAinj (hfst.trans (map_zero A).symm)
        exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp hsnd)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eΦ : ((Fin s → ℂ) × ℝ) ≃L[ℝ] ((Fin s → ℂ) × ℝ) :=
      ContinuousLinearEquiv.ofBijective (fderiv ℝ Φ (z, 0))
        (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
    have hstr : HasStrictFDerivAt Φ (eΦ : ((Fin s → ℂ) × ℝ) →L[ℝ] ((Fin s → ℂ) × ℝ)) (z, 0) := hDΦ
    let ψ := hstr.toOpenPartialHomeomorph Φ
    have hsrc : (z, (0 : ℝ)) ∈ ψ.source := hstr.mem_toOpenPartialHomeomorph_source
    have hΦz0 : Φ (z, 0) = (0, 0) := by
      ext i
      · simp [Φ, H, F, (hS z hz).1 i]
      · simp [Φ]
    have htgt : ((0 : Fin s → ℂ), (0 : ℝ)) ∈ ψ.target := by
      rw [← hΦz0]; exact hstr.image_mem_toOpenPartialHomeomorph_target
    have hsymm_cont : ContinuousAt ψ.symm (0, 0) := ψ.continuousOn_symm.continuousAt
      (ψ.open_target.mem_nhds htgt)
    have hsymm0 : ψ.symm (0, 0) = (z, 0) := by
      rw [← hΦz0]; exact hstr.localInverse_apply_image
    have hmem_nhds : ψ.symm ⁻¹' (Metric.ball z r ×ˢ Set.univ) ∩ ψ.target ∈
        𝓝 ((0 : Fin s → ℂ), (0 : ℝ)) := by
      refine Filter.inter_mem ?_ (ψ.open_target.mem_nhds htgt)
      exact hsymm_cont.preimage_mem_nhds (by
        rw [hsymm0]
        exact (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hr, mem_univ _⟩)
    rw [Metric.mem_nhds_iff] at hmem_nhds
    obtain ⟨η, hη_pos, hη_sub⟩ := hmem_nhds
    refine ⟨η, hη_pos, η, hη_pos, fun t ht0 htη a ha ↦ ?_⟩
    have hpt_ball : (a, t) ∈ Metric.ball ((0 : Fin s → ℂ), (0 : ℝ)) η := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨ha, by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htη⟩
    have hpt := hη_sub hpt_ball
    refine ⟨(ψ.symm (a, t)).1, hpt.1.1, ?_⟩
    have hrinv : Φ (ψ.symm (a, t)) = (a, t) := ψ.right_inv hpt.2
    have ht_eq : (ψ.symm (a, t)).2 = t := congrArg Prod.snd hrinv
    have hH_eq : H (ψ.symm (a, t)).1 (ψ.symm (a, t)).2 = a := congrArg Prod.fst hrinv
    rwa [ht_eq] at hH_eq
  -- Step 3: Choose disjoint balls around `S`, small `t₀ > 0`, and a regular value `a` of `H · t₀`.
  by_cases hSempty : S = ∅
  · simp [hSempty]
  have hSnonempty : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
  have hsep : ∃ r > 0, ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ →
      Disjoint (Metric.ball z₁ r) (Metric.ball z₂ r) := by
    by_cases hcard1 : S.card ≤ 1
    · refine ⟨1, zero_lt_one, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
      exact absurd (Finset.card_le_one.mp hcard1 z₁ hz₁ z₂ hz₂) hne
    · let pairs := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
      have hp_ne : pairs.Nonempty := by
        obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
        exact ⟨(z₁, z₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩⟩
      let dmin : ℝ := (pairs.image fun p ↦ dist p.1 p.2).min' (hp_ne.image _)
      have hdmin_pos : 0 < dmin := by
        obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp
          (Finset.min'_mem (pairs.image fun p ↦ dist p.1 p.2)
            (hp_ne.image fun p ↦ dist p.1 p.2))
        dsimp only [dmin]; rw [← hpeq]; exact dist_pos.mpr (Finset.mem_filter.mp hp).2
      refine ⟨dmin / 2, by linarith, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_⟩
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hd : dmin ≤ dist z₁ z₂ := by
        dsimp only [dmin]
        exact Finset.min'_le (pairs.image fun p ↦ dist p.1 p.2) (dist z₁ z₂)
          (Finset.mem_image.mpr ⟨(z₁, z₂),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁, hz₂⟩, hne⟩, rfl⟩)
      have htri := dist_triangle_right z₁ z₂ x
      rw [Metric.mem_ball] at hx₁ hx₂
      rw [dist_comm x z₁] at hx₁
      rw [dist_comm x z₂] at hx₂
      linarith
  obtain ⟨r, hr_pos, hdisj⟩ := hsep
  choose δ hδ_pos ε hε_pos hball using fun z (hz : z ∈ S) ↦ hloc z hz r hr_pos
  let δmin : ℝ := (S.attach.image fun z ↦ δ z.1 z.2).min' (hSnonempty.attach.image _)
  let εmin : ℝ := (S.attach.image fun z ↦ ε z.1 z.2).min' (hSnonempty.attach.image _)
  have hδmin : 0 < δmin := by
    have hmem := Finset.min'_mem (S.attach.image fun z : {w // w ∈ S} ↦ δ z.1 z.2)
      (hSnonempty.attach.image fun z : {w // w ∈ S} ↦ δ z.1 z.2)
    rcases Finset.mem_image.mp hmem with ⟨z, -, hz⟩
    dsimp only [δmin]; rw [← hz]; exact hδ_pos z.1 z.2
  have hεmin : 0 < εmin := by
    have hmem := Finset.min'_mem (S.attach.image fun z : {w // w ∈ S} ↦ ε z.1 z.2)
      (hSnonempty.attach.image fun z : {w // w ∈ S} ↦ ε z.1 z.2)
    rcases Finset.mem_image.mp hmem with ⟨z, -, hz⟩
    dsimp only [εmin]; rw [← hz]; exact hε_pos z.1 z.2
  let t₀ : ℝ := min (δmin / 2) 1
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) zero_lt_one
  have ht₀_le1 : t₀ ≤ 1 := min_le_right _ _
  let Ht0 : (Fin s → ℂ) → (Fin s → ℂ) := fun z ↦ H z t₀
  have hHt0_smooth : ContDiff ℂ ∞ Ht0 :=
    contDiff_pi.mpr fun i ↦
      (contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i).contDiff.comp
          hF_smooth)).add
      (contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) i).contDiff.comp
          hG_smooth))
  have hHom_proper := hH_proper t₀ ht₀_pos ht₀_le1
  have hHt0_proper : IsProperMap Ht0 := by
    have heq : Ht0 = (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦
        H p.1 (t₀ + (1 - t₀) * p.2.1)) ∘ (fun z ↦ (z, (0 : Icc (0 : ℝ) 1))) := by
      funext z; simp [Ht0, H]
    rw [heq]
    refine hHom_proper.comp ?_
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨continuous_id.prodMk continuous_const, fun K hK ↦ ?_⟩
    exact (hK.image continuous_fst).of_isClosed_subset
      (hK.isClosed.preimage (continuous_id.prodMk continuous_const))
      fun z hz ↦ ⟨(z, 0), hz, rfl⟩
  have hHom_smooth : ContMDiff (𝓘(ℝ, Fin s → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, Fin s → ℂ) ∞
      (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ H p.1 (t₀ + (1 - t₀) * p.2.1)) := by
    have hτ : ContMDiff (𝓘(ℝ, Fin s → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ t₀ + (1 - t₀) * p.2.1) := by
      have haff : ContDiff ℝ ∞ (fun x : ℝ ↦ t₀ + (1 - t₀) * x) :=
        contDiff_const.add (contDiff_const.mul contDiff_id)
      exact haff.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
    have hF1 : ContMDiff (𝓘(ℝ, Fin s → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, Fin s → ℂ) ∞
        (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ F p.1) :=
      (contMDiff_real_of_contDiff_complex hF_smooth).comp contMDiff_fst
    have hG1 : ContMDiff (𝓘(ℝ, Fin s → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, Fin s → ℂ) ∞
        (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ G p.1) :=
      (contMDiff_real_of_contDiff_complex hG_smooth).comp contMDiff_fst
    have h1τ : ContMDiff (𝓘(ℝ, Fin s → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : (Fin s → ℂ) × Icc (0 : ℝ) 1 ↦ 1 - (t₀ + (1 - t₀) * p.2.1)) :=
      (contMDiff_const (c := (1 : ℝ))).sub hτ
    have hcomb := (h1τ.smul hF1).add (hτ.smul hG1)
    convert hcomb using 1
    funext p i
    simp [H, Complex.real_smul]
  -- Apply proper homotopy invariance to get `degree Ht0 = degree G = ∏ d i`!
  have hdeg_eq :
      TauCeti.degree (complexOrientation s) (complexOrientation s) Ht0 =
        ((∏ i : Fin s, d i : ℕ) : ℤ) := by
    rw [← hG_deg]
    exact degree_eq_of_proper_homotopy (hk := by omega)
      (complexOrientation s) (complexOrientation s)
      (contMDiff_real_of_contDiff_complex hHt0_smooth)
      (contMDiff_real_of_contDiff_complex hG_smooth)
      hHt0_proper hG_proper hHom_smooth hHom_proper
      (fun z ↦ by change H z (t₀ + (1 - t₀) * (0 : ℝ)) = H z t₀; simp)
      (fun z ↦ by change H z (t₀ + (1 - t₀) * (1 : ℝ)) = G z; simp [H])
  -- Pick a regular value `a ∈ Metric.ball 0 εmin` of `Ht0` by Sard's theorem!
  have hdense := TauCeti.dense_isRegularValue (I := 𝓘(ℝ, Fin s → ℂ)) (J := 𝓘(ℝ, Fin s → ℂ))
    rfl ((contMDiff_real_of_contDiff_complex hHt0_smooth).mdifferentiable (by simp))
  obtain ⟨a, ha_ball, ha_reg⟩ := hdense.inter_open_nonempty (Metric.ball 0 εmin)
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hεmin⟩
  obtain ⟨hfin_a, hdeg_a⟩ := degree_eq_ncard_preimage_of_holomorphic hHt0_smooth hHt0_proper ha_reg
  -- Each `z ∈ S` yields a distinct preimage `z' ∈ ball z r ∩ Ht0 ⁻¹' {a}`!
  have hex : ∀ z : S, ∃ z' ∈ Metric.ball z.1 r, Ht0 z' = a := by
    intro ⟨z, hz⟩
    have htlt : t₀ < δ z hz := by
      have hle : δmin ≤ δ z hz := by
        dsimp only [δmin]
        exact Finset.min'_le (S.attach.image fun w ↦ δ w.1 w.2) (δ z hz)
          (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
      have : t₀ ≤ δmin / 2 := min_le_left _ _
      linarith
    have ha_z : a ∈ Metric.ball (0 : Fin s → ℂ) (ε z hz) := by
      have hle : εmin ≤ ε z hz := by
        dsimp only [εmin]
        exact Finset.min'_le (S.attach.image fun w ↦ ε w.1 w.2) (ε z hz)
          (Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach _ _, rfl⟩)
      exact Metric.ball_subset_ball hle ha_ball
    exact hball z hz t₀ ht₀_pos htlt a ha_z
  choose f_pre hf_ball hf_eq using hex
  have hf_inj : Function.Injective f_pre := by
    intro z₁ z₂ heq
    by_contra hne
    have hne' : z₁.1 ≠ z₂.1 := fun h ↦ hne (Subtype.ext h)
    exact Set.disjoint_left.mp (hdisj z₁.1 z₁.2 z₂.1 z₂.2 hne')
      (hf_ball z₁) (heq ▸ hf_ball z₂)
  have hcard_le : S.card ≤ (Ht0 ⁻¹' {a}).ncard := by
    have h1 : (Set.range f_pre).ncard = S.card := by
      rw [Set.ncard_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← h1]
    exact Set.ncard_le_ncard (Set.range_subset_iff.mpr fun z ↦ hf_eq z) hfin_a
  have hcast : ((Ht0 ⁻¹' {a}).ncard : ℤ) = ((∏ i : Fin s, d i : ℕ) : ℤ) :=
    hdeg_a.symm.trans hdeg_eq
  exact hcard_le.trans (Int.ofNat.inj hcast).le

/-! ### Part 5: Real Regular Zeros and Milnor's Zero-Set Component Bound -/

/-- Real Weak Bézout theorem: a real polynomial system `P : Fin s → MvPolynomial (Fin s) ℝ` of
degrees `≤ d i` (`1 ≤ d i`) has at most `∏ i, d i` real regular zeros. -/
theorem card_realRegularZeros_le_prod_deg {s : ℕ} (P : Fin s → MvPolynomial (Fin s) ℝ)
    (d : Fin s → ℕ) (hd : ∀ i, 1 ≤ d i) (hdeg : ∀ i, (P i).totalDegree ≤ d i)
    (S : Finset (Fin s → ℝ))
    (hS : ∀ x ∈ S, (∀ i, MvPolynomial.eval x (P i) = 0) ∧
      (fderiv ℝ (fun y i ↦ MvPolynomial.eval y (P i)) x).det ≠ 0) :
    S.card ≤ ∏ i : Fin s, d i := by
  let emb : (Fin s → ℝ) → (Fin s → ℂ) := fun x j ↦ (x j : ℂ)
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h ↦
    funext fun j ↦ Complex.ofReal_injective (congrFun h j)
  let Pℂ : Fin s → MvPolynomial (Fin s) ℂ := fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P i)
  have hdegℂ : ∀ i, (Pℂ i).totalDegree ≤ d i := fun i ↦
    (MvPolynomial.totalDegree_map_le _ _).trans (hdeg i)
  have hevalℂ : ∀ (p : MvPolynomial (Fin s) ℝ) (x : Fin s → ℝ),
      MvPolynomial.eval (emb x) (MvPolynomial.map (algebraMap ℝ ℂ) p) =
        ((MvPolynomial.eval x p : ℝ) : ℂ) := by
    intro p x
    induction p using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.map_C]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p k ihp => simp [map_mul, MvPolynomial.map_X, emb, ihp]
  have hpderivℂ : ∀ (j : Fin s) (p : MvPolynomial (Fin s) ℝ),
      MvPolynomial.pderiv j (MvPolynomial.map (algebraMap ℝ ℂ) p) =
        MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.pderiv j p) := by
    intro j p
    induction p using MvPolynomial.induction_on with
    | C a => simp [MvPolynomial.map_C]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p k ihp =>
      simp only [map_mul, MvPolynomial.map_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        map_add, ihp]
      by_cases hjk : j = k <;> simp [hjk]
  have hcard : S.card = (S.image emb).card := (Finset.card_image_of_injective S hemb_inj).symm
  rw [hcard]
  refine card_regularZeros_le_prod_deg Pℂ d hd hdegℂ (S.image emb) ?_
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  refine ⟨fun i ↦ by rw [hevalℂ, (hS x hx).1 i, Complex.ofReal_zero], ?_⟩
  have hFR := (hasFDerivAt_mvPolynomial_pi P x).fderiv
  have hFC := (hasFDerivAt_mvPolynomial_pi Pℂ (emb x)).fderiv
  rw [hFC]
  have hmatC : LinearMap.toMatrix'
      ((ContinuousLinearMap.pi fun i ↦ ∑ j : Fin s,
        MvPolynomial.eval (emb x) (MvPolynomial.pderiv j (Pℂ i)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s ↦ ℂ) j).toLinearMap) =
      (LinearMap.toMatrix' ((ContinuousLinearMap.pi fun i ↦ ∑ j : Fin s,
        MvPolynomial.eval x (MvPolynomial.pderiv j (P i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s ↦ ℝ) j).toLinearMap)).map
        (algebraMap ℝ ℂ) := by
    ext i j
    simp only [LinearMap.toMatrix'_apply, Matrix.map_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.pi_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pℂ, hpderivℂ, hevalℂ, Complex.coe_algebraMap]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix' (A := ℂ), hmatC,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    LinearMap.det_toMatrix' (A := ℝ), ← ContinuousLinearMap.det, ← hFR]
  exact Complex.ofReal_ne_zero.mpr (hS x hx).2


end Papers.arxiv_2401_05841
