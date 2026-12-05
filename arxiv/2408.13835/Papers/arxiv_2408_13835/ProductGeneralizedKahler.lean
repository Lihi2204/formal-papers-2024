module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janet Talvacchia, "CR structures, k-contact
   structures, and generalized Sasakian structures", arXiv:2408.13835,
   https://arxiv.org/abs/2408.13835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13835.ProductObstruction

import all PaperLib.Geometry.Contact.GeneralizedContact
import PaperLib.Geometry.Complex.GeneralizedComplex.Manifold
import PaperLib.Geometry.Manifold.CartanCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Section 1 & 3 (Cone Construction): Symplectic Integrability and Generalized Kähler `M × ℝ`

Formalization of the valid generalized Kähler cone construction on `M × ℝ` for Sasakian manifolds
(`main.tex` line 87), the generalized-Sasakian / generalized-coKähler disjointness property
(`main.tex` line 87), and the real-line model boundary, strictly inside
`namespace Papers.arxiv_2408_13835`.

## Main results

- `isIntegrableGeneralizedComplex_ofSymplectic`: every symplectic `2`-form `σ` defines a
  Courant-integrable generalized complex structure `AlmostGeneralizedComplexStructure.ofSymplectic`.
- `isGeneralizedKahler_ofAlmostComplex_ofSymplectic`: if `ofAlmostComplex J` is integrable, `σ`
  is symplectic and `J`-invariant, and `(-σ).Tames J`, then `(ofAlmostComplex J, ofSymplectic σ)`
  is generalized Kähler (`IsGeneralizedKahler`).
- `canonicalSharp_line_eq_zero`, `canonicalPoissonBracket_line_eq_zero`, and
  `not_isGeneralizedSasakian_line`: boundary properties of `lineAlmostGeneralizedContact` on `ℝ`.
- `lineSmoothAlmostContact`, `coneAlmostComplex`, `coneSymplecticForm`, and
  `prodLineGeneralizedKahler_of_isSasakian`: for every Hausdorff Sasakian manifold `(M, S)`, the
  product `𝓙₁ = (ofAlmostContactMetric S) × lineAlmostGeneralizedContact` and the cone symplectic
  generalized complex structure `𝓙₂ = ofSymplectic (coneSymplecticForm S) _` form a generalized
  Kähler structure on `M × ℝ`.
- `stdSphereProdLineGeneralizedKahler`: concrete witness on `S^{2n+1} × ℝ` for every `n : ℕ`.
- `isGeneralizedSasakian_disjoint_closedEta`: generalized Sasakian structures never overlap with
  normal generalized contact metric structures satisfying `dη = 0` (`main.tex` line 87).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open PaperLib PaperLib.GeneralizedContact
open scoped ContDiff InnerProductSpace Manifold TensorProduct Topology

namespace Papers.arxiv_2408_13835

section LocalContactUnfoldings

private theorem evalAt_def'
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (s : ComplexGeneralizedSection I M) (x : M) :
    s.evalAt x =
      (1 : ℂ) ⊗ₜ[ℝ] (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) +
        Complex.I ⊗ₜ[ℝ] (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := rfl

private theorem complexCourantBracket_def'
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (s₁ s₂ : ComplexGeneralizedSection I M) :
    complexCourantBracket s₁ s₂ =
      (courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2,
        courantBracket s₁.1 s₂.2 + courantBracket s₁.2 s₂.1) := rfl

private theorem lineLinearGeneralizedAlmostContact_apply (u : ℝ × Module.Dual ℝ ℝ) :
    lineLinearGeneralizedAlmostContact u = 0 := rfl

end LocalContactUnfoldings

section SymplecticGeneralizedComplex

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private lemma symplecticFormAt_toBilinForm_apply
    (σ : SmoothTwoForm I M) (hσ : σ.IsNondegenerate) (x : M) (u v : TangentSpace I x) :
    (hσ.symplecticFormAt x).toBilinForm u v = σ.eval₂ x u v := by
  rw [SmoothTwoForm.IsNondegenerate.toBilinForm_symplecticFormAt, SmoothForm.bilinFormAt_apply]

omit [FiniteDimensional ℝ E] in
private lemma interior_apply_one_eq_eval₂
    (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (w : TangentSpace I x) :
    (σ.interior X).1 x ![w] = σ.eval₂ x (X x) w := by
  rw [SmoothForm.interior_apply, SmoothBundleForm.eval₂_apply]

omit [FiniteDimensional ℝ E] in
private lemma eval₂_swap_twoForm
    (σ : SmoothTwoForm I M) (x : M) (u v : TangentSpace I x) :
    σ.eval₂ x u v = -σ.eval₂ x v u := by
  have h := (SmoothForm.isAlt_bilinFormAt σ x) (u + v)
  simp only [map_add, LinearMap.add_apply, (SmoothForm.isAlt_bilinFormAt σ x) u,
    (SmoothForm.isAlt_bilinFormAt σ x) v, zero_add, add_zero, SmoothForm.bilinFormAt_apply] at h
  linarith

private lemma mem_complexPlusIEigenspace_ofSymplectic_iff
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (s : ComplexGeneralizedSection I M) :
    (∀ x : M, s.evalAt x ∈
        ((PaperLib.AlmostGeneralizedComplexStructure.ofSymplectic σ hσ).atPoint x
          ).complexPlusIEigenspace) ↔
      s.1.2 = σ.interior s.2.1 ∧ s.2.2 = -(σ.interior s.1.1) := by
  constructor
  · intro hs
    have hpt : ∀ x : M,
        (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap =
          (hσ.isNondegenerate.symplecticFormAt x).toBilinForm (s.2.1 x) ∧
        (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap =
          -((hσ.isNondegenerate.symplecticFormAt x).toBilinForm (s.1.1 x)) := fun x ↦ by
      have hx := hs x
      rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofSymplectic,
        PaperLib.LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff] at hx
      let ω₀ := hσ.isNondegenerate.symplecticFormAt x
      have hre := congrArg (TauCeti.realPart _) hx
      have him := congrArg (TauCeti.imaginaryPart _) hx
      rw [TauCeti.realPart_baseChange, TauCeti.realPart_smul, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub] at hre
      rw [TauCeti.imaginaryPart_baseChange, TauCeti.imaginaryPart_smul, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_add] at him
      have hsre : TauCeti.realPart _ (s.evalAt x) =
          (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) := by
        rw [evalAt_def']
        simp [TauCeti.realPart_tmul]
      have hsim : TauCeti.imaginaryPart _ (s.evalAt x) =
          (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := by
        rw [evalAt_def']
        simp [TauCeti.imaginaryPart_tmul]
      change (PaperLib.LinearGeneralizedComplexStructure.ofSymplectic ω₀)
          (TauCeti.realPart _ (s.evalAt x)) = -(TauCeti.imaginaryPart _ (s.evalAt x)) at hre
      change (PaperLib.LinearGeneralizedComplexStructure.ofSymplectic ω₀)
          (TauCeti.imaginaryPart _ (s.evalAt x)) = TauCeti.realPart _ (s.evalAt x) at him
      rw [hsre, hsim, PaperLib.LinearGeneralizedComplexStructure.ofSymplectic_apply] at hre him
      exact ⟨(congrArg Prod.snd him).symm,
        neg_eq_iff_eq_neg.mp (congrArg Prod.snd hre).symm⟩
    refine ⟨?_, ?_⟩
    · ext x v
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv, interior_apply_one_eq_eval₂,
        ← symplecticFormAt_toBilinForm_apply σ hσ.isNondegenerate]
      have h0 := congrArg (fun (f : Module.Dual ℝ (TangentSpace I x)) ↦ f (v 0)) (hpt x).1
      rw [ContinuousLinearMap.coe_coe, SmoothForm.degreeOneEquiv_apply_apply_vec] at h0
      exact h0
    · ext x v
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv]
      change s.2.2.1 x ![v 0] = -((σ.interior s.1.1).1 x ![v 0])
      rw [interior_apply_one_eq_eval₂,
        ← symplecticFormAt_toBilinForm_apply σ hσ.isNondegenerate]
      have h0 := congrArg (fun (f : Module.Dual ℝ (TangentSpace I x)) ↦ f (v 0)) (hpt x).2
      rw [ContinuousLinearMap.coe_coe, SmoothForm.degreeOneEquiv_apply_apply_vec,
        LinearMap.neg_apply] at h0
      exact h0
  · rintro ⟨hs1, hs2⟩ x
    rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofSymplectic,
      PaperLib.LinearGeneralizedComplexStructure.mem_complexPlusIEigenspace_iff]
    let ω₀ := hσ.isNondegenerate.symplecticFormAt x
    have hdual_symm (u : TangentSpace I x) :
        (ω₀.toBilinForm.toDual ω₀.nondegenerate).symm (ω₀.toBilinForm u) = u :=
      (ω₀.toBilinForm.toDual ω₀.nondegenerate).injective (LinearMap.ext fun w ↦ by
        rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.apply_toDual_symm_apply,
          LinearMap.BilinForm.toDual_def])
    have hsre : TauCeti.realPart _ (s.evalAt x) =
        (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) := by
      rw [evalAt_def']
      simp [TauCeti.realPart_tmul]
    have hsim : TauCeti.imaginaryPart _ (s.evalAt x) =
        (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) := by
      rw [evalAt_def']
      simp [TauCeti.imaginaryPart_tmul]
    have h12 : (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap = ω₀.toBilinForm (s.2.1 x) :=
      LinearMap.ext fun w ↦ by
        rw [ContinuousLinearMap.coe_coe, SmoothForm.degreeOneEquiv_apply_apply_vec, hs1,
          interior_apply_one_eq_eval₂, symplecticFormAt_toBilinForm_apply]
    have h22 : (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap = -(ω₀.toBilinForm (s.1.1 x)) :=
      LinearMap.ext fun w ↦ by
        rw [LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
          SmoothForm.degreeOneEquiv_apply_apply_vec, hs2]
        change -(σ.interior s.1.1).1 x ![w] = -(ω₀.toBilinForm (s.1.1 x) w)
        rw [interior_apply_one_eq_eval₂, symplecticFormAt_toBilinForm_apply]
    apply TauCeti.complexification_ext
    · rw [TauCeti.realPart_baseChange, TauCeti.realPart_smul, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, hsre, hsim]
      change PaperLib.LinearGeneralizedComplexStructure.ofSymplectic ω₀
          (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap) =
        -(s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap)
      rw [PaperLib.LinearGeneralizedComplexStructure.ofSymplectic_apply]
      dsimp only
      rw [h12, h22, hdual_symm, Prod.neg_mk, neg_neg]
    · rw [TauCeti.imaginaryPart_baseChange, TauCeti.imaginaryPart_smul, Complex.I_re,
        Complex.I_im, zero_smul, one_smul, zero_add, hsre, hsim]
      change PaperLib.LinearGeneralizedComplexStructure.ofSymplectic ω₀
          (s.2.1 x, (SmoothForm.degreeOneEquiv s.2.2 x).toLinearMap) =
        (s.1.1 x, (SmoothForm.degreeOneEquiv s.1.2 x).toLinearMap)
      rw [PaperLib.LinearGeneralizedComplexStructure.ofSymplectic_apply]
      dsimp only
      rw [h12, h22, map_neg, hdual_symm, neg_neg]

private lemma courantBracket_ofSymplectic_aux
    {σ : SmoothTwoForm I M} (hσc : σ.IsClosed)
    (A A' B B' : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (courantBracket (A, σ.interior A') (B, σ.interior B') -
        courantBracket (A', -(σ.interior A)) (B', -(σ.interior B))).2 =
      σ.interior ((LieAlgebroid.tangent I M).bracket A B' +
        (LieAlgebroid.tangent I M).bracket A' B) := by
  have hL (U V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      SmoothForm.lieDeriv U (σ.interior V) =
        σ.interior ((LieAlgebroid.tangent I M).bracket U V) +
          (mextDerivₗ I 1 (σ.interior U)).interior V := by
    rw [SmoothForm.lieDeriv_interior, SmoothForm.lieDeriv_eq_mextDeriv_interior_of_isClosed U hσc]
  have hp_zero : courantPairing (A, σ.interior A') (B, σ.interior B') -
      courantPairing (A', -(σ.interior A)) (B', -(σ.interior B)) = 0 := by
    ext x
    change courantPairing (A, σ.interior A') (B, σ.interior B') x -
      courantPairing (A', -(σ.interior A)) (B', -(σ.interior B)) x = 0
    rw [courantPairing_apply, courantPairing_apply]
    change ((σ.interior A').1 x ![B x] + (σ.interior B').1 x ![A x]) -
      ((-(σ.interior A)).1 x ![B' x] + (-(σ.interior B)).1 x ![A' x]) = 0
    simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      interior_apply_one_eq_eval₂]
    rw [eval₂_swap_twoForm σ x (A' x) (B x), eval₂_swap_twoForm σ x (B' x) (A x)]
    ring
  have hd_diff : (courantDiffLift (courantPairing (A, σ.interior A') (B, σ.interior B'))).2 -
      (courantDiffLift (courantPairing (A', -(σ.interior A)) (B', -(σ.interior B)))).2 = 0 := by
    rw [courantDiffLift_def, courantDiffLift_def]
    dsimp only
    rw [← SmoothForm.ofFunctionLinearMap_apply, ← SmoothForm.ofFunctionLinearMap_apply,
      ← map_sub, ← map_sub, hp_zero, map_zero, map_zero]
  have hsm (c : ℝ) (e : GeneralizedTangentSection I M) : (c • e).2 = c • e.2 := rfl
  rw [Prod.snd_sub, courantBracket_def, courantBracket_def, Prod.snd_sub, Prod.snd_sub,
    hsm, hsm, dorfmanBracket_snd, dorfmanBracket_snd,
    map_neg, map_neg, SmoothForm.interior_neg, hL A B', hL A' B]
  have halg :
      (σ.interior ((LieAlgebroid.tangent I M).bracket A B') +
          (mextDerivₗ I 1 (σ.interior A)).interior B' -
          (mextDerivₗ I 1 (σ.interior A')).interior B -
          (2⁻¹ : ℝ) •
            (courantDiffLift (courantPairing (A, σ.interior A') (B, σ.interior B'))).2) -
        (-(σ.interior ((LieAlgebroid.tangent I M).bracket A' B) +
            (mextDerivₗ I 1 (σ.interior A')).interior B) -
          -(mextDerivₗ I 1 (σ.interior A)).interior B' -
          (2⁻¹ : ℝ) •
            (courantDiffLift (courantPairing (A', -(σ.interior A)) (B', -(σ.interior B)))).2) =
      (σ.interior ((LieAlgebroid.tangent I M).bracket A B') +
          σ.interior ((LieAlgebroid.tangent I M).bracket A' B)) -
        (2⁻¹ : ℝ) •
          ((courantDiffLift (courantPairing (A, σ.interior A') (B, σ.interior B'))).2 -
            (courantDiffLift (courantPairing (A', -(σ.interior A)) (B', -(σ.interior B)))).2) := by
    rw [smul_sub]
    abel
  rw [halg, hd_diff, smul_zero, sub_zero, SmoothForm.interior_add_field]

/-- **Integrability of symplectic generalized complex structures**: for any symplectic `2`-form
`σ` on a Hausdorff smooth manifold `M`, `AlmostGeneralizedComplexStructure.ofSymplectic σ hσ` is
Courant-integrable (`IsIntegrableGeneralizedComplex`). -/
theorem isIntegrableGeneralizedComplex_ofSymplectic
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    IsIntegrableGeneralizedComplex
      (PaperLib.AlmostGeneralizedComplexStructure.ofSymplectic σ hσ) := by
  rw [isIntegrableGeneralizedComplex_iff]
  intro s₁ s₂ hs₁ hs₂
  rw [mem_complexPlusIEigenspace_ofSymplectic_iff] at hs₁ hs₂ ⊢
  rcases hs₁ with ⟨hs₁1, hs₁2⟩
  rcases hs₂ with ⟨hs₂1, hs₂2⟩
  let X₁ := s₁.1.1
  let Y₁ := s₁.2.1
  let X₂ := s₂.1.1
  let Y₂ := s₂.2.1
  have hs₁_eq : s₁ = ((X₁, σ.interior Y₁), (Y₁, -(σ.interior X₁))) := by
    ext1 <;> exact Prod.ext rfl (by assumption)
  have hs₂_eq : s₂ = ((X₂, σ.interior Y₂), (Y₂, -(σ.interior X₂))) := by
    ext1 <;> exact Prod.ext rfl (by assumption)
  refine ⟨?_, ?_⟩
  · rw [complexCourantBracket_def', hs₁_eq, hs₂_eq]
    dsimp only
    rw [Prod.fst_add, courantBracket_fst, courantBracket_fst]
    exact courantBracket_ofSymplectic_aux hσ.isClosed X₁ Y₁ X₂ Y₂
  · rw [complexCourantBracket_def', hs₁_eq, hs₂_eq]
    dsimp only
    rw [Prod.fst_sub, courantBracket_fst, courantBracket_fst]
    have haux := courantBracket_ofSymplectic_aux hσ.isClosed X₁ Y₁ (-Y₂) X₂
    have hneg_pair :
        ((-Y₂, σ.interior X₂) : GeneralizedTangentSection I M) = -(Y₂, -(σ.interior X₂)) := by
      ext1 <;> simp
    have hneg_neg : -(σ.interior (-Y₂)) = σ.interior Y₂ := by
      rw [SmoothForm.interior_neg_field, neg_neg]
    rw [hneg_pair, map_neg, hneg_neg, sub_eq_add_neg, ← neg_add, Prod.snd_neg,
      neg_eq_iff_eq_neg] at haux
    rw [haux]
    congr 1
    rw [SmoothForm.interior_add_field, SmoothForm.interior_sub_field, map_neg,
      SmoothForm.interior_neg_field]
    dsimp only
    rw [sub_eq_add_neg]

/-- General criterion for `(ofAlmostComplex J, ofSymplectic σ hσ)` to be generalized Kähler:
`ofAlmostComplex J` is integrable, `σ` is `J`-invariant symplectic, and `(-σ).Tames J`. -/
theorem isGeneralizedKahler_ofAlmostComplex_ofSymplectic
    {J : TauCeti.SmoothAlmostComplexStructure I M} {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    (hJ : IsIntegrableGeneralizedComplex
      (PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex J))
    (hinv : σ.Invariant J) (htame : (-σ).Tames J) :
    IsGeneralizedKahler
      (PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex J)
      (PaperLib.AlmostGeneralizedComplexStructure.ofSymplectic σ hσ) := by
  rw [isGeneralizedKahler_iff]
  refine ⟨hJ, isIntegrableGeneralizedComplex_ofSymplectic σ hσ, ?_, ?_⟩
  · intro x u
    rcases u with ⟨u, α⟩
    let ω₀ := hσ.isNondegenerate.symplecticFormAt x
    let Jp := J.almostComplexStructureAt x
    let w := (ω₀.toBilinForm.toDual ω₀.nondegenerate).symm α
    have hJinv : ∀ a b : TangentSpace I x, ω₀.toBilinForm (Jp a) (Jp b) = ω₀.toBilinForm a b :=
      fun a b ↦ by
        rw [symplecticFormAt_toBilinForm_apply, symplecticFormAt_toBilinForm_apply,
          TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
          TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
        exact (σ.invariant_iff.mp hinv) x a b
    have hJskew : ∀ a b : TangentSpace I x,
        ω₀.toBilinForm (Jp a) b = -(ω₀.toBilinForm a (Jp b)) := fun a b ↦ by
      have h := hJinv a (Jp b)
      change ω₀.toBilinForm (Jp a) (Jp (Jp b)) = ω₀.toBilinForm a (Jp b) at h
      rw [Jp.apply_apply, map_neg] at h
      linarith
    have hαw : ∀ z : TangentSpace I x, ω₀.toBilinForm w z = α z :=
      fun z ↦ LinearMap.BilinForm.apply_toDual_symm_apply α z
    have hpre : -(ω₀.toBilinForm.toDual ω₀.nondegenerate).symm (α.comp Jp.toLinearMap) = Jp w := by
      rw [neg_eq_iff_eq_neg]
      apply (ω₀.toBilinForm.toDual ω₀.nondegenerate).injective
      ext z
      rw [LinearEquiv.apply_symm_apply, LinearMap.BilinForm.toDual_def, LinearMap.comp_apply,
        map_neg]
      change α (Jp z) = -(ω₀.toBilinForm (Jp w) z)
      rw [hJskew w z, neg_neg, hαw (Jp z)]
    rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofAlmostComplex,
      PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofSymplectic,
      PaperLib.LinearGeneralizedComplexStructure.ofSymplectic_apply,
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply,
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply,
      PaperLib.LinearGeneralizedComplexStructure.ofSymplectic_apply]
    refine Prod.ext ?_ (LinearMap.ext fun z ↦ ?_)
    · dsimp only
      rw [map_neg, neg_neg, hpre]
    · simp only [LinearMap.comp_apply, map_neg, LinearMap.neg_apply]
      change ω₀.toBilinForm u (Jp z) = -(ω₀.toBilinForm (Jp u) z)
      rw [hJskew u z, neg_neg]
  · intro x u hu
    rcases u with ⟨u, α⟩
    let ω₀ := hσ.isNondegenerate.symplecticFormAt x
    let Jp := J.almostComplexStructureAt x
    let w := (ω₀.toBilinForm.toDual ω₀.nondegenerate).symm α
    have hαw : ∀ z : TangentSpace I x, ω₀.toBilinForm w z = α z :=
      fun z ↦ LinearMap.BilinForm.apply_toDual_symm_apply α z
    rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofAlmostComplex,
      PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofSymplectic,
      PaperLib.LinearGeneralizedComplexStructure.ofSymplectic_apply,
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply,
      Prod.neg_mk, generalizedPairing_apply]
    simp only [neg_neg, LinearMap.neg_apply, LinearMap.comp_apply]
    rw [map_neg, map_neg]
    change -(ω₀.toBilinForm u (Jp u)) + -(α (Jp w)) > 0
    rw [← hαw (Jp w)]
    have ht1 : ∀ v : TangentSpace I x, 0 ≤ -ω₀.toBilinForm v (Jp v) := fun v ↦ by
      by_cases hv : v = 0
      · simp [hv]
      · have hp := (-σ).tames_iff.mp htame x v hv
        rw [SmoothBundleForm.eval₂_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
          ContinuousAlternatingMap.neg_apply] at hp
        rw [symplecticFormAt_toBilinForm_apply, SmoothBundleForm.eval₂_apply,
          TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
        exact le_of_lt hp
    have ht_pos : ∀ v : TangentSpace I x, v ≠ 0 → 0 < -ω₀.toBilinForm v (Jp v) := fun v hv ↦ by
      have hp := (-σ).tames_iff.mp htame x v hv
      rw [SmoothBundleForm.eval₂_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
        ContinuousAlternatingMap.neg_apply] at hp
      rw [symplecticFormAt_toBilinForm_apply, SmoothBundleForm.eval₂_apply,
        TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
      exact hp
    have hne : u ≠ 0 ∨ w ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hu
      refine Prod.ext h0.1 (LinearMap.ext fun z ↦ ?_)
      rw [← hαw z, h0.2, map_zero, LinearMap.zero_apply]
      rfl
    have hgoal : -(ω₀.toBilinForm u (Jp u)) + -ω₀.toBilinForm w (Jp w) > 0 := by
      rcases hne with hu0 | hw0
      · exact add_pos_of_pos_of_nonneg (ht_pos u hu0) (ht1 w)
      · exact add_pos_of_nonneg_of_pos (ht1 u) (ht_pos w hw0)
    change 0 < -(ω₀.toBilinForm u (Jp u)) + -(ω₀.toBilinForm w (Jp w))
    exact hgoal

end SymplecticGeneralizedComplex

section LineModelAndConeGeneralizedKahler

section LineModel

/-- The canonical Poisson sharp map `π♯` on the line model `(ℝ, ∂_t, dt)` vanishes identically. -/
theorem canonicalSharp_line_eq_zero (t : ℝ) :
    canonicalSharp lineAlmostGeneralizedContact t = 0 := by
  ext α
  rw [canonicalSharp_apply, zero_apply, lineAlmostGeneralizedContact_atPoint,
    lineAlmostGeneralizedContact_eMinusSection_fst, ContMDiffSection.coe_zero, Pi.zero_apply,
    map_zero, zero_smul, smul_zero, add_zero, sub_zero]
  exact congrArg Prod.fst (lineLinearGeneralizedAlmostContact_apply _)

/-- The canonical Poisson bracket on the line model `(ℝ, ∂_t, dt)` vanishes identically. -/
theorem canonicalPoissonBracket_line_eq_zero (f g : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯) :
    canonicalPoissonBracket lineAlmostGeneralizedContact f g = 0 := by
  ext t
  rw [canonicalPoissonBracket_eq_mvfderiv_canonicalSharp, canonicalSharp_line_eq_zero,
    zero_apply, map_zero]
  rfl

/-- Under the `dη ≠ 0` clause (`main.tex` line 272), the `1`-dimensional real line model
`lineGeneralizedAlmostContactMetric` is normal with `π_ℝ = 0`, yet **not** generalized Sasakian. -/
theorem not_isGeneralizedSasakian_line :
    lineAlmostGeneralizedContact.IsNormal ∧
      ¬ lineGeneralizedAlmostContactMetric.IsGeneralizedSasakian :=
  ⟨isNormal_lineAlmostGeneralizedContact,
    GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_finrank_le_one
      (by rw [finrank_self]) _⟩

/-- Generalized Sasakian structures never overlap with normal generalized contact metric structures
having `dη = 0` (`main.tex` line 87). -/
theorem isGeneralizedSasakian_disjoint_closedEta
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (G𝓟 : GeneralizedAlmostContactMetric I M) :
    (G𝓟.IsGeneralizedSasakian → mextDerivₗ I 1 G𝓟.etaForm ≠ 0) ∧
      (mextDerivₗ I 1 G𝓟.etaForm = 0 → ¬ G𝓟.IsGeneralizedSasakian) :=
  ⟨fun h ↦ ((GeneralizedAlmostContactMetric.isGeneralizedSasakian_def G𝓟).mp h).2.1,
    GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_mextDeriv_eq_zero⟩

/-- Smooth almost contact structure `(0, ∂_t, dt)` on `(𝓘(ℝ), ℝ)` realizing
`lineAlmostGeneralizedContact` via `ofAlmostContact`. -/
@[expose] def lineSmoothAlmostContact : SmoothAlmostContactStructure 𝓘(ℝ) ℝ where
  toAlmostContact t :=
    { φ := 0
      ξ := (NormedSpace.fromTangentSpace t).symm 1
      η := (NormedSpace.fromTangentSpace t).toLinearMap
      φ_apply_φ := fun v ↦ by
        apply (NormedSpace.fromTangentSpace t).injective
        simp
      η_ξ := by simp }
  contMDiff_ξ := by
    have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
        (fun x : ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) x (1 : TangentSpace 𝓘(ℝ) x)) :=
      (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ) (V := fun _ ↦ (1 : ℝ))).2
        contDiff_const
    exact h1.congr fun t ↦ TotalSpace.ext rfl (heq_of_eq (by
      dsimp only
      exact (NormedSpace.fromTangentSpace_symm_apply t 1).symm))
  contMDiff_φ_apply := fun _ _ ↦
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ) (V := fun _ ↦ (0 : ℝ))).2
      contDiff_const
  contMDiff_η_apply := fun X hX ↦ by
    have hX' : ContDiff ℝ ∞ (fun t : ℝ ↦ (X t : ℝ)) :=
      (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (E := ℝ) (V := X)).1 hX
    exact hX'.contMDiff.congr fun t ↦ by
      dsimp only
      exact (NormedSpace.fromTangentSpace_apply t (X t)).symm

@[simp]
theorem lineSmoothAlmostContact_φ (t : ℝ) : lineSmoothAlmostContact.φ t = 0 := rfl

@[simp]
theorem lineSmoothAlmostContact_ξ (t : ℝ) :
    lineSmoothAlmostContact.ξ t = (NormedSpace.fromTangentSpace t).symm 1 := rfl

@[simp]
theorem lineSmoothAlmostContact_η (t : ℝ) :
    lineSmoothAlmostContact.η t = (NormedSpace.fromTangentSpace t).toLinearMap := rfl

/-- `ofAlmostContact lineSmoothAlmostContact` agrees with `lineAlmostGeneralizedContact`. -/
theorem ofAlmostContact_lineSmoothAlmostContact :
    ofAlmostContact lineSmoothAlmostContact = lineAlmostGeneralizedContact := by
  refine AlmostGeneralizedContactStructure.ext (fun t ↦ ?_) ?_ ?_
  · refine LinearGeneralizedAlmostContact.ext (fun u ↦ ?_) ?_ ?_
    · rw [ofAlmostContact_atPoint, linearOfAlmostContact_apply,
        lineAlmostGeneralizedContact_atPoint]
      refine (Prod.ext ?_ (LinearMap.ext fun w ↦ ?_)).trans
        (lineLinearGeneralizedAlmostContact_apply (u.1, u.2)).symm
      · change (0 : TangentSpace 𝓘(ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ) t) u.1 = 0
        simp
      · change -(u.2 ((0 : TangentSpace 𝓘(ℝ) t →ₗ[ℝ] TangentSpace 𝓘(ℝ) t) w)) = 0
        simp
    · rw [ofAlmostContact_atPoint, linearOfAlmostContact_ePlus,
        lineAlmostGeneralizedContact_atPoint]
      refine Prod.ext ?_ rfl
      change (NormedSpace.fromTangentSpace t).symm 1 = (1 : ℝ)
      rw [NormedSpace.fromTangentSpace_symm_apply]
    · rw [ofAlmostContact_atPoint, linearOfAlmostContact_eMinus,
        lineAlmostGeneralizedContact_atPoint]
      refine Prod.ext rfl (LinearMap.ext fun w ↦ ?_)
      change NormedSpace.fromTangentSpace t w = w
      rw [NormedSpace.fromTangentSpace_apply]
  · refine Prod.ext (ContMDiffSection.ext fun t ↦ ?_) ?_
    · rw [ofAlmostContact_ePlusSection, lineAlmostGeneralizedContact_ePlusSection_fst]
      change (NormedSpace.fromTangentSpace t).symm 1 = (1 : ℝ)
      rw [NormedSpace.fromTangentSpace_symm_apply]
    · ext t v
      rw [ofAlmostContact_ePlusSection, lineAlmostGeneralizedContact_ePlusSection_snd]
  · refine Prod.ext (ContMDiffSection.ext fun t ↦ ?_) ?_
    · rw [ofAlmostContact_eMinusSection, lineAlmostGeneralizedContact_eMinusSection_fst]
    · ext t v
      have hv : v = ![v 0] := by ext i; fin_cases i; rfl
      rw [hv, ofAlmostContact_eMinusSection, lineAlmostGeneralizedContact_eMinusSection_snd,
        SmoothAlmostContactStructure.etaSmoothForm_apply, lineSmoothAlmostContact_η,
        SmoothForm.realLineCoordForm_apply]
      change NormedSpace.fromTangentSpace t (v 0) = v 0
      rw [NormedSpace.fromTangentSpace_apply]

end LineModel

section SasakianConeGeneralizedKahler

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private def coneExpFun : C^∞⟮I.prod 𝓘(ℝ), M × ℝ; ℝ⟯ :=
  ⟨fun p : M × ℝ ↦ Real.exp (2 * p.2),
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul contMDiff_snd)⟩

/-- The canonical product almost complex structure on `M × ℝ` associated to a smooth almost contact
metric structure `S` on `M` and the real line `(𝓘(ℝ), ℝ)`. -/
def coneAlmostComplex [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) :
    TauCeti.SmoothAlmostComplexStructure (I.prod 𝓘(ℝ)) (M × ℝ) :=
  prodOfAlmostContact (toSmoothAlmostContact S) lineSmoothAlmostContact

theorem prodGeneralizedComplex_line_eq_ofAlmostComplex [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) :
    (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.prodGeneralizedComplex
        lineAlmostGeneralizedContact =
      PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex (coneAlmostComplex S) := by
  rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure,
    ← ofAlmostContact_lineSmoothAlmostContact]
  dsimp only [coneAlmostComplex]
  exact prodGeneralizedComplex_ofAlmostContact (toSmoothAlmostContact S) lineSmoothAlmostContact

private lemma coneAlmostComplex_apply [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ)) p) :
    (Manifold.tangentSpaceProdEquiv p (coneAlmostComplex S p v)).1 =
      -S.φ p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
        NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 • S.ξ p.1 ∧
    NormedSpace.fromTangentSpace p.2
        (Manifold.tangentSpaceProdEquiv p (coneAlmostComplex S p v)).2 =
      -S.η p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
  let v' : TangentSpace I p.1 × TangentSpace 𝓘(ℝ) p.2 := Manifold.tangentSpaceProdEquiv p v
  let w' : TangentSpace I p.1 × TangentSpace 𝓘(ℝ) p.2 :=
    Manifold.tangentSpaceProdEquiv p (coneAlmostComplex S p v)
  have heq := congrArg
    (fun (𝓙 : PaperLib.AlmostGeneralizedComplexStructure (I.prod 𝓘(ℝ)) (M × ℝ)) ↦
      PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv (TangentSpace I p.1)
        (TangentSpace 𝓘(ℝ) p.2) (𝓙.atPoint p (v', 0)))
    (prodGeneralizedComplex_line_eq_ofAlmostComplex S)
  have hv' : v' = v := Manifold.tangentSpaceProdEquiv_apply p v
  have hw' : ((coneAlmostComplex S).almostComplexStructureAt p).toLinearMap (v', 0).1 = w' := by
    change (coneAlmostComplex S).almostComplexStructureAt p v' = w'
    rw [hv', SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    exact (Manifold.tangentSpaceProdEquiv_apply p (coneAlmostComplex S p v)).symm
  rw [AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
    ofAlmostContactMetric_toAlmostGeneralizedContactStructure, ofAlmostContact_atPoint,
    ← ofAlmostContact_lineSmoothAlmostContact, ofAlmostContact_atPoint,
    PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofAlmostComplex,
    PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply, hw'] at heq
  change PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv (TangentSpace I p.1)
      (TangentSpace 𝓘(ℝ) p.2)
      (((linearOfAlmostContact ((toSmoothAlmostContact S).toAlmostContact p.1)
        ).prodGeneralizedComplex
          (linearOfAlmostContact (lineSmoothAlmostContact.toAlmostContact p.2))) (v', 0)) =
      PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv (TangentSpace I p.1)
        (TangentSpace 𝓘(ℝ) p.2) ((-w'.1, -w'.2),
          (v', 0).2 ∘ₗ ((coneAlmostComplex S).almostComplexStructureAt p).toLinearMap) at heq
  rw [LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
    PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply] at heq
  have hL := congrArg (fun (q : (TangentSpace I p.1 × Module.Dual ℝ (TangentSpace I p.1)) ×
      (TangentSpace 𝓘(ℝ) p.2 × Module.Dual ℝ (TangentSpace 𝓘(ℝ) p.2))) ↦ (-q.1.1, -q.2.1))
    heq
  dsimp only at hL
  simp only [PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply,
    linearOfAlmostContact_apply, linearOfAlmostContact_ePlus, linearOfAlmostContact_eMinus,
    generalizedPairing_apply, ← SmoothAlmostContactStructure.φ_def,
    ← SmoothAlmostContactStructure.ξ_def, ← SmoothAlmostContactStructure.η_def,
    toSmoothAlmostContact_φ, toSmoothAlmostContact_ξ, toSmoothAlmostContact_η,
    lineSmoothAlmostContact_φ, lineSmoothAlmostContact_ξ, lineSmoothAlmostContact_η,
    LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
    Prod.fst_add, Prod.fst_sub, Prod.smul_fst, map_zero, add_zero, sub_zero, zero_smul,
    neg_neg] at hL
  refine ⟨?_, ?_⟩
  · have h1 := congrArg Prod.fst hL
    dsimp only at h1
    exact h1.symm.trans (by module)
  · have h2 := congrArg Prod.snd hL
    dsimp only at h2
    have h2' : w'.2 = -(S.η p.1 v'.1 • (NormedSpace.fromTangentSpace p.2).symm (1 : ℝ)) := by
      simpa only [zero_add] using h2.symm
    change NormedSpace.fromTangentSpace p.2 w'.2 = _
    rw [h2', map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- The radial-rescaled contact `1`-form `θ = e^{2t} π₁^* η` on `M × ℝ`. -/
def coneTheta [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) :
    SmoothForm (I.prod 𝓘(ℝ)) (M × ℝ) ℝ 1 :=
  (coneExpFun (I := I) (M := M)) •
    SmoothForm.mpullback Prod.fst contMDiff_fst (toSmoothAlmostContact S).etaSmoothForm

/-- The cone symplectic `2`-form `ω = -d(e^{2t} π₁^* η)` on `M × ℝ`. -/
def coneSymplecticForm [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) :
    SmoothTwoForm (I.prod 𝓘(ℝ)) (M × ℝ) :=
  -(mextDerivₗ (I.prod 𝓘(ℝ)) 1 (coneTheta S))

private lemma mextDeriv_etaSmoothForm_of_isContactMetric
    [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    (x : M) (u v : TangentSpace I x) :
    mextDeriv (toSmoothAlmostContact S).etaSmoothForm.1 x ![u, v] =
      2 * ⟪u, S.φ x v⟫_ℝ := by
  obtain ⟨X, hX_sm, hX_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY_sm, hY_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hm := SmoothForm.mextDeriv_apply_one (φ := (toSmoothAlmostContact S).etaSmoothForm)
    ((hX_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    ((hY_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp))
  have h2 := (S.isContactMetric_iff_twoDEta.mp hS) hX_sm hY_sm x
  rw [← hX_eq, ← hY_eq, hm]
  simp only [SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
  rw [← S.twoDEta_def, h2, S.fundamentalForm_def]

theorem coneSymplecticForm_apply
    [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric)
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    (coneSymplecticForm S).eval₂ p v w =
      -2 * Real.exp (2 * p.2) *
        (NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 *
            S.η p.1 (Manifold.tangentSpaceProdEquiv p w).1 -
          NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p w).2 *
            S.η p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
          ⟪(Manifold.tangentSpaceProdEquiv p v).1,
            S.φ p.1 (Manifold.tangentSpaceProdEquiv p w).1⟫_ℝ) := by
  let α : SmoothForm (I.prod 𝓘(ℝ)) (M × ℝ) ℝ 1 :=
    SmoothForm.mpullback Prod.fst contMDiff_fst (toSmoothAlmostContact S).etaSmoothForm
  have hθ : (coneTheta S).1 = fun q : M × ℝ ↦ Real.exp (2 * q.2) • α.1 q :=
    SmoothForm.coe_smul_contMDiffMap coneExpFun α
  rw [SmoothBundleForm.eval₂_apply]
  change -((mextDerivₗ (I.prod 𝓘(ℝ)) 1 (coneTheta S)).1 p ![v, w]) = _
  rw [mextDerivₗ_apply, hθ]
  have hf_md : MDifferentiableAt (I.prod 𝓘(ℝ)) 𝓘(ℝ) (fun q : M × ℝ ↦ Real.exp (2 * q.2)) p :=
    (coneExpFun (I := I) (M := M)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hα_md : MDifferentiableAt (I.prod 𝓘(ℝ))
      ((I.prod 𝓘(ℝ)).prod 𝓘(ℝ, (E × ℝ) [⋀^Fin 1]→L[ℝ] ℝ))
      (fun q ↦ TotalSpace.mk' ((E × ℝ) [⋀^Fin 1]→L[ℝ] ℝ) q (α.1 q)) p :=
    (α.contMDiff.contMDiffAt (x := p)).mdifferentiableAt (by simp)
  rw [TauCeti.mextDeriv_fun_smul_apply hf_md hα_md v w]
  have hderiv (z : ℝ) : deriv (fun r : ℝ ↦ Real.exp (2 * r)) z = 2 * Real.exp (2 * z) := by
    have hd := (Real.hasDerivAt_exp (2 * z)).comp z ((hasDerivAt_id z).const_mul (2 : ℝ))
    change deriv (Real.exp ∘ (2 * ·)) z = 2 * Real.exp (2 * z)
    rw [hd.deriv]
    ring
  have hmv (z : TangentSpace (I.prod 𝓘(ℝ)) p) :
      mvfderiv (I.prod 𝓘(ℝ)) (fun q : M × ℝ ↦ Real.exp (2 * q.2)) p z =
        NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p z).2 *
          (2 * Real.exp (2 * p.2)) := by
    have h := TauCeti.mvfderiv_comp_snd_apply_eq_smul_deriv
      (fun r : ℝ ↦ Real.exp (2 * r)) p z
    rw [hderiv p.2] at h
    rw [NormedSpace.fromTangentSpace_apply, Manifold.tangentSpaceProdEquiv_apply]
    exact h
  have hα_eval (z : TangentSpace (I.prod 𝓘(ℝ)) p) :
      α.1 p ![z] = S.η p.1 (Manifold.tangentSpaceProdEquiv p z).1 := by
    dsimp only [α]
    rw [SmoothForm.mpullback_fst_apply]
    have hvec : (fun i : Fin 1 ↦ (Manifold.tangentSpaceProdEquiv p (![z] i)).1) =
        ![(Manifold.tangentSpaceProdEquiv p z).1] := by
      ext i; fin_cases i; rfl
    rw [hvec, SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
  have hdα : mextDeriv α.1 p ![v, w] =
      2 * ⟪(Manifold.tangentSpaceProdEquiv p v).1,
        S.φ p.1 (Manifold.tangentSpaceProdEquiv p w).1⟫_ℝ := by
    have hmp := SmoothForm.mextDerivₗ_mpullback (Prod.fst : M × ℝ → M)
      (contMDiff_fst : ContMDiff (I.prod 𝓘(ℝ)) I ∞ Prod.fst) 1
      (toSmoothAlmostContact S).etaSmoothForm
    rw [← mextDerivₗ_apply (I := I.prod 𝓘(ℝ)) (k := 1) α]
    dsimp only [α]
    rw [hmp, SmoothForm.mpullback_fst_apply]
    have hvec : (fun i : Fin 2 ↦ (Manifold.tangentSpaceProdEquiv p (![v, w] i)).1) =
        ![(Manifold.tangentSpaceProdEquiv p v).1, (Manifold.tangentSpaceProdEquiv p w).1] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, mextDerivₗ_apply]
    exact mextDeriv_etaSmoothForm_of_isContactMetric hS p.1 _ _
  rw [hmv v, hmv w, hα_eval v, hα_eval w, hdα]
  ring

theorem coneSymplecticForm_invariant
    [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    (coneSymplecticForm S).Invariant (coneAlmostComplex S) := by
  rw [SmoothTwoForm.invariant_iff]
  intro p v w
  have hv := coneAlmostComplex_apply S p v
  have hw := coneAlmostComplex_apply S p w
  rw [coneSymplecticForm_apply hS, coneSymplecticForm_apply hS, hv.1, hv.2, hw.1, hw.2]
  set u₁ := (Manifold.tangentSpaceProdEquiv p v).1
  set a : ℝ := NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2
  set v₁ := (Manifold.tangentSpaceProdEquiv p w).1
  set b : ℝ := NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p w).2
  have hη1 : S.η p.1 (-S.φ p.1 u₁ + a • S.ξ p.1) = a := by
    rw [map_add, map_neg, S.η_φ, neg_zero, zero_add, map_smul, S.η_ξ, smul_eq_mul, mul_one]
  have hη2 : S.η p.1 (-S.φ p.1 v₁ + b • S.ξ p.1) = b := by
    rw [map_add, map_neg, S.η_φ, neg_zero, zero_add, map_smul, S.η_ξ, smul_eq_mul, mul_one]
  have hφ : S.φ p.1 (-S.φ p.1 v₁ + b • S.ξ p.1) = v₁ - S.η p.1 v₁ • S.ξ p.1 := by
    rw [map_add, map_neg, S.φ_apply_φ, map_smul, S.φ_ξ, smul_zero, add_zero]
    abel
  have hinn : ⟪-S.φ p.1 u₁ + a • S.ξ p.1, v₁ - S.η p.1 v₁ • S.ξ p.1⟫_ℝ =
      ⟪u₁, S.φ p.1 v₁⟫_ℝ := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_neg_left, inner_neg_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      S.inner_ξ_right, S.inner_ξ_left, S.η_φ, S.inner_ξ_ξ, S.inner_φ_left]
    ring
  rw [hη1, hη2, hφ, hinn]
  ring

theorem neg_coneSymplecticForm_tames
    [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    (-(coneSymplecticForm S)).Tames (coneAlmostComplex S) := by
  rw [SmoothTwoForm.tames_iff]
  intro p v hv
  have hJ := coneAlmostComplex_apply S p v
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, ← SmoothBundleForm.eval₂_apply,
    coneSymplecticForm_apply hS, hJ.1, hJ.2]
  set u := (Manifold.tangentSpaceProdEquiv p v).1
  set a : ℝ := NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2
  have hη : S.η p.1 (-S.φ p.1 u + a • S.ξ p.1) = a := by
    rw [map_add, map_neg, S.η_φ, neg_zero, zero_add, map_smul, S.η_ξ, smul_eq_mul, mul_one]
  have hφ : S.φ p.1 (-S.φ p.1 u + a • S.ξ p.1) = u - S.η p.1 u • S.ξ p.1 := by
    rw [map_add, map_neg, S.φ_apply_φ, map_smul, S.φ_ξ, smul_zero, add_zero]
    abel
  have hinn : ⟪u, u - S.η p.1 u • S.ξ p.1⟫_ℝ = ⟪u, u⟫_ℝ - (S.η p.1 u) ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, S.inner_ξ_right]
    ring
  rw [hη, hφ, hinn]
  have hsq : -( -2 * Real.exp (2 * p.2) *
      (a * a - (-S.η p.1 u) * S.η p.1 u + (⟪u, u⟫_ℝ - S.η p.1 u ^ 2))) =
      2 * Real.exp (2 * p.2) * (a ^ 2 + ⟪u, u⟫_ℝ) := by
    ring
  rw [hsq]
  have hpos_exp : 0 < 2 * Real.exp (2 * p.2) := by positivity
  have hpos_vec : 0 < a ^ 2 + ⟪u, u⟫_ℝ := by
    by_cases ha : a = 0
    · have ha' : (Manifold.tangentSpaceProdEquiv p v).2 = 0 :=
        (NormedSpace.fromTangentSpace p.2).injective (by simpa [a] using ha)
      have hu_ne : u ≠ 0 := by
        intro hu0
        apply hv
        exact (Manifold.tangentSpaceProdEquiv p).injective
          ((Prod.ext hu0 ha').trans (map_zero (Manifold.tangentSpaceProdEquiv p)).symm)
      have hinner : 0 < ⟪u, u⟫_ℝ := real_inner_self_pos.mpr hu_ne
      linarith [sq_nonneg a]
    · have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
      have hnn : 0 ≤ ⟪u, u⟫_ℝ := real_inner_self_nonneg
      linarith
  exact mul_pos hpos_exp hpos_vec

theorem coneSymplecticForm_isSymplectic
    [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hS : S.IsContactMetric) :
    (coneSymplecticForm S).IsSymplectic := by
  refine ⟨(SmoothForm.isClosed_mextDerivₗ _).neg, ?_⟩
  have hn := (neg_coneSymplecticForm_tames hS).isNondegenerate.neg
  rwa [neg_neg] at hn

/-- **Valid cone generalized Kähler structure on `M × ℝ`** (`main.tex` line 87): for every
Hausdorff Sasakian manifold `(M, S)`, `𝓙₁ = (ofAlmostContactMetric S) ×`
`lineAlmostGeneralizedContact` and `𝓙₂ = ofSymplectic (coneSymplecticForm S)` form a
generalized Kähler structure on `M × ℝ`. -/
def prodLineGeneralizedKahler_of_isSasakian
    [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {S : AlmostContactMetricStructure I M} (hS : S.IsSasakian) :
    GeneralizedKahlerStructure (I.prod 𝓘(ℝ)) (M × ℝ) where
  j1 := (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.prodGeneralizedComplex
    lineAlmostGeneralizedContact
  j2 := PaperLib.AlmostGeneralizedComplexStructure.ofSymplectic (coneSymplecticForm S)
    (coneSymplecticForm_isSymplectic hS.1)
  isGeneralizedKahler := by
    rw [prodGeneralizedComplex_line_eq_ofAlmostComplex]
    refine isGeneralizedKahler_ofAlmostComplex_ofSymplectic
      (coneSymplecticForm_isSymplectic hS.1) ?_
      (coneSymplecticForm_invariant hS.1)
      (neg_coneSymplecticForm_tames hS.1)
    rw [← prodGeneralizedComplex_line_eq_ofAlmostComplex]
    exact AlmostGeneralizedContactStructure.isIntegrable_prodGeneralizedComplex
      ((isSasakian_iff_isNormal_ofAlmostContactMetric hS.1).mp hS)
      isNormal_lineAlmostGeneralizedContact

/-- Concrete positive witness of the cone generalized Kähler structure on `S^{2n+1} × ℝ` for every
`n : ℕ`. -/
def stdSphereProdLineGeneralizedKahler (n : ℕ) :
    GeneralizedKahlerStructure ((𝓡 (2 * n + 1)).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1 × ℝ) :=
  prodLineGeneralizedKahler_of_isSasakian (isSasakian_stdSphereSasakianStructure n)

end SasakianConeGeneralizedKahler

end LineModelAndConeGeneralizedKahler

end Papers.arxiv_2408_13835
