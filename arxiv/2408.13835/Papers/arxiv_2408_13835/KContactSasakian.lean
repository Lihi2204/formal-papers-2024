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

public import Papers.arxiv_2408_13835.ContactNormality
public import Papers.arxiv_2408_13835.GeneralizedContact

import all PaperLib.Geometry.Contact.GeneralizedContact

/-!
# Section 4: Main Theorem 1 — k-Contact Structures are Generalized Sasakian iff Sasakian

Formalization of Section 4 (`main.tex` lines 301--316) and Introduction Theorem 1 (`main.tex`
lines 91--92) of Janet Talvacchia,
*"CR manifolds, k-contact manifolds, and generalized Sasakian structures"* (`arXiv:2408.13835v1`),
strictly inside `namespace Papers.arxiv_2408_13835`.

## Main results

- `kContact_isSasakian_of_associated_isStrong`: the paper's exact splitting argument (`main.tex`
  lines 307--313): if `S` is k-contact and `𝓟₀` is any strong generalized contact structure whose
  `+i`-eigenbundle `E^{(1,0)}` satisfies `E^{(1,0)} ∩ (T_ℂ M ⊕ {0}) = D^{(1,0)}`, then `D^{(1,0)}`
  is involutive and `S` is Sasakian.
- `kContact_isGeneralizedSasakian_iff_isSasakian`: **Main Theorem 1** (`main.tex` lines 91--92,
  303--316): on a nonempty Hausdorff manifold of dimension `≥ 3`, a k-contact structure `S` has
  generalized Sasakian induced structure `ofAlmostContactMetric S` if and only if `S` is Sasakian.
- `kContact_bFieldTransform_isGeneralizedSasakian_imp_isSasakian`: gauge-invariant strengthening
  showing that even any closed `B`-field transform `(ofAlmostContactMetric S).bFieldTransform B`
  being generalized Sasakian forces `S` to be Sasakian.
- `not_isGeneralizedSasakian_stdSphere_zero`: sharpness of the `dim ≥ 3` hypothesis on `S¹`
  (`stdSphereSasakianStructure 0` is Sasakian and k-contact, yet `dη = 0`, hence not generalized
  Sasakian).
-/

public section

noncomputable section

open Bundle Filter Function Module Set TauCeti TauCeti.Manifold VectorField
open PaperLib.GeneralizedContact
open scoped ContDiff InnerProductSpace Manifold TensorProduct Topology

namespace Papers.arxiv_2408_13835

section KContactHelpers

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

/-- Embed a complexified tangent vector `z ∈ ℂ ⊗ T_x M` into `ℂ ⊗ (T_x M × T^*_x M)` with zero
cotangent component. -/
@[expose] def embedTangentComplex
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) (z : ℂ ⊗[ℝ] TangentSpace I x) :
    ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x)) :=
  (1 : ℂ) ⊗ₜ[ℝ] (TauCeti.realPart _ z, 0) + Complex.I ⊗ₜ[ℝ] (TauCeti.imaginaryPart _ z, 0)

/-- Unfolding lemma for `embedTangentComplex`. -/
theorem embedTangentComplex_def
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (x : M) (z : ℂ ⊗[ℝ] TangentSpace I x) :
    embedTangentComplex x z =
      (1 : ℂ) ⊗ₜ[ℝ] (TauCeti.realPart _ z, (0 : Module.Dual ℝ (TangentSpace I x))) +
        Complex.I ⊗ₜ[ℝ] (TauCeti.imaginaryPart _ z, (0 : Module.Dual ℝ (TangentSpace I x))) := rfl

private theorem courantBracket_zero_form
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    courantBracket (X, (0 : SmoothForm I M ℝ 1)) (Y, (0 : SmoothForm I M ℝ 1)) =
      ((LieAlgebroid.tangent I M).bracket X Y, 0) := by
  have hp : courantPairing (X, (0 : SmoothForm I M ℝ 1)) (Y, 0) = 0 := by
    ext y
    rw [courantPairing_apply]
    change (0 : SmoothForm I M ℝ 1).1 y ![Y y] + (0 : SmoothForm I M ℝ 1).1 y ![X y] = 0
    simp
  rw [courantBracket_def, hp, map_zero, smul_zero, sub_zero]
  ext x v
  · simp [dorfmanBracket_fst]
  · simp [dorfmanBracket_snd, SmoothForm.interior_zero]

end KContactHelpers

section KContactMainTheorem

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **Section 4 splitting argument** (`main.tex` lines 307--313): let `S` be a k-contact structure
and let `𝓟₀` be any strong generalized contact structure on `M` whose `+i`-eigenbundle `E^{(1,0)}`
satisfies `(z, 0) ∈ E^{(1,0)}_x ↔ z ∈ D^{(1,0)}_x` (as holds when
`E^{(1,0)} = D^{(1,0)} ⊕ (D^{(1,0)})^*`). Then `D^{(1,0)}` is involutive and `S` is Sasakian. -/
theorem kContact_isSasakian_of_associated_isStrong [T2Space M]
    {S : AlmostContactMetricStructure I M} (hK : S.IsKContact)
    {𝓟₀ : AlmostGeneralizedContactStructure I M} (hStrong : 𝓟₀.IsStrong)
    (hSplit : ∀ (x : M) (z : ℂ ⊗[ℝ] TangentSpace I x),
      embedTangentComplex x z ∈ (𝓟₀.atPoint x).eigOneZero ↔
        z ∈ (toSmoothAlmostContact S).dOneZero x) :
    S.IsSasakian := by
  rw [isSasakian_iff_isKContact_and_involutive_dOneZero hK.1]
  refine ⟨hK, isInvolutiveComplexDistribution_dOneZero_of_bracket_mem S
    fun X Y hX_sm hY_sm hXker hYker p ↦ ?_⟩
  let φX : Π y : M, TangentSpace I y := fun y ↦ -S.φ y (X y)
  let φY : Π y : M, TangentSpace I y := fun y ↦ -S.φ y (Y y)
  have hφX_sm : ContMDiff I I.tangent ∞ (T% φX) := (S.contMDiff_φ_apply hX_sm).neg_section
  have hφY_sm : ContMDiff I I.tangent ∞ (T% φY) := (S.contMDiff_φ_apply hY_sm).neg_section
  let ZX : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
    fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] X y - Complex.I ⊗ₜ[ℝ] S.φ y (X y)
  let ZY : Π y : M, ℂ ⊗[ℝ] TangentSpace I y :=
    fun y ↦ (1 : ℂ) ⊗ₜ[ℝ] Y y - Complex.I ⊗ₜ[ℝ] S.φ y (Y y)
  have hZX_mem : ∀ y, ZX y ∈ (toSmoothAlmostContact S).dOneZero y := fun y ↦
    (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
      ⟨X y, by simpa [toSmoothAlmostContact_η] using hXker y,
        by simp [ZX, toSmoothAlmostContact_φ]⟩
  have hZY_mem : ∀ y, ZY y ∈ (toSmoothAlmostContact S).dOneZero y := fun y ↦
    (SmoothAlmostContactStructure.mem_dOneZero_iff_exists _ _ _).mpr
      ⟨Y y, by simpa [toSmoothAlmostContact_η] using hYker y,
        by simp [ZY, toSmoothAlmostContact_φ]⟩
  let s₁ : ComplexGeneralizedSection I M := ((⟨X, hX_sm⟩, 0), (⟨φX, hφX_sm⟩, 0))
  let s₂ : ComplexGeneralizedSection I M := ((⟨Y, hY_sm⟩, 0), (⟨φY, hφY_sm⟩, 0))
  have hs₁_eq : ∀ y, s₁.evalAt y = embedTangentComplex y (ZX y) := fun y ↦ by
    rw [evalAt_def', embedTangentComplex_def]
    simp only [s₁, ZX, map_sub, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.toLinearMap_zero, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, sub_zero,
      zero_sub, φX]
    rfl
  have hs₂_eq : ∀ y, s₂.evalAt y = embedTangentComplex y (ZY y) := fun y ↦ by
    rw [evalAt_def', embedTangentComplex_def]
    simp only [s₂, ZY, map_sub, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.toLinearMap_zero, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul, sub_zero,
      zero_sub, φY]
    rfl
  have hs₁_eig : ∀ y, s₁.evalAt y ∈ (𝓟₀.atPoint y).eigOneZero := fun y ↦ by
    rw [hs₁_eq y]; exact (hSplit y (ZX y)).mpr (hZX_mem y)
  have hs₂_eig : ∀ y, s₂.evalAt y ∈ (𝓟₀.atPoint y).eigOneZero := fun y ↦ by
    rw [hs₂_eq y]; exact (hSplit y (ZY y)).mpr (hZY_mem y)
  have hs₁_mem : ∀ y, s₁.evalAt y ∈ (𝓟₀.atPoint y).lPlus ⊓ (𝓟₀.atPoint y).lMinus := fun y ↦ by
    rw [(𝓟₀.atPoint y).lPlus_inf_lMinus]; exact hs₁_eig y
  have hs₂_mem : ∀ y, s₂.evalAt y ∈ (𝓟₀.atPoint y).lPlus ⊓ (𝓟₀.atPoint y).lMinus := fun y ↦ by
    rw [(𝓟₀.atPoint y).lPlus_inf_lMinus]; exact hs₂_eig y
  have hbr_lPlus : (complexCourantBracket s₁ s₂).evalAt p ∈ (𝓟₀.atPoint p).lPlus :=
    hStrong.1 (fun y ↦ (hs₁_mem y).1) (fun y ↦ (hs₂_mem y).1) p
  have hbr_lMinus : (complexCourantBracket s₁ s₂).evalAt p ∈ (𝓟₀.atPoint p).lMinus :=
    hStrong.2 (fun y ↦ (hs₁_mem y).2) (fun y ↦ (hs₂_mem y).2) p
  have hbr_eig : (complexCourantBracket s₁ s₂).evalAt p ∈ (𝓟₀.atPoint p).eigOneZero :=
    (𝓟₀.atPoint p).mem_eigOneZero_of_mem_lPlus_of_mem_lMinus hbr_lPlus hbr_lMinus
  have hbr_eq : (complexCourantBracket s₁ s₂).evalAt p =
      embedTangentComplex p (complexMlieBracket I ZX ZY p) := by
    have h1 : (fun y ↦ TauCeti.realPart _ (ZX y)) = X :=
      funext fun y ↦ by simp [ZX, TauCeti.realPart_tmul]
    have h2 : (fun y ↦ TauCeti.realPart _ (ZY y)) = Y :=
      funext fun y ↦ by simp [ZY, TauCeti.realPart_tmul]
    have h3 : (fun y ↦ TauCeti.imaginaryPart _ (ZX y)) = φX :=
      funext fun y ↦ by simp [ZX, φX, TauCeti.imaginaryPart_tmul]
    have h4 : (fun y ↦ TauCeti.imaginaryPart _ (ZY y)) = φY :=
      funext fun y ↦ by simp [ZY, φY, TauCeti.imaginaryPart_tmul]
    rw [evalAt_def', complexCourantBracket_def', embedTangentComplex_def]
    simp only [s₁, s₂, courantBracket_zero_form, realPart_complexMlieBracket,
      imaginaryPart_complexMlieBracket, h1, h2, h3, h4, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, sub_zero, add_zero, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
      ContinuousLinearMap.toLinearMap_zero, ContMDiffSection.coe_sub, ContMDiffSection.coe_add,
      Pi.sub_apply, Pi.add_apply, LieAlgebroid.tangent_bracket_apply]
    rfl
  rw [hbr_eq] at hbr_eig
  exact (hSplit p (complexMlieBracket I ZX ZY p)).mp hbr_eig

/-- **Main Theorem 1 (Section 4 & Introduction Theorem 1)** (`main.tex` lines 91--92, 303--316):
on a nonempty Hausdorff manifold of dimension `≥ 3`, a k-contact structure `S` is generalized
Sasakian (via its associated generalized almost contact metric structure `ofAlmostContactMetric S`)
if and only if `S` is classically Sasakian. -/
theorem kContact_isGeneralizedSasakian_iff_isSasakian [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M} (hK : S.IsKContact) :
    (ofAlmostContactMetric S).IsGeneralizedSasakian ↔ S.IsSasakian := by
  constructor
  · intro hGS
    exact (isSasakian_iff_isNormal_ofAlmostContactMetric hK.1).mpr
      ((GeneralizedAlmostContactMetric.isGeneralizedSasakian_def _).mp hGS).1
  · exact isGeneralizedSasakian_of_isSasakian hdim

/-- **Gauge-invariant strengthening of Main Theorem 1**: if a k-contact structure `S` becomes
generalized Sasakian after applying *any* closed `B`-field gauge transformation `e^B` to
`ofAlmostContactMetric S`, then `S` is already classically Sasakian. -/
theorem kContact_bFieldTransform_isGeneralizedSasakian_imp_isSasakian [T2Space M]
    {S : AlmostContactMetricStructure I M} (hK : S.IsKContact)
    {B : SmoothTwoForm I M} (hB : B.IsClosed)
    (hGS : ((ofAlmostContactMetric S).bFieldTransform B).IsGeneralizedSasakian) :
    S.IsSasakian := by
  have hnormB : ((ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.bFieldTransform
      B).IsNormal := ((GeneralizedAlmostContactMetric.isGeneralizedSasakian_def _).mp hGS).1
  have hnorm : (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.IsNormal :=
    ((ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.isNormal_bFieldTransform_iff
      hB).mp hnormB
  exact (isSasakian_iff_isNormal_ofAlmostContactMetric hK.1).mpr hnorm

/-- **Sharpness of `dim ≥ 3` in Main Theorem 1**: on the circle `S¹ = S^{2·0+1}`, the standard
Sasakian structure `stdSphereSasakianStructure 0` is both Sasakian and k-contact, yet `dη = 0` for
degree reasons, so `ofAlmostContactMetric (stdSphereSasakianStructure 0)` is **not** generalized
Sasakian. -/
theorem not_isGeneralizedSasakian_stdSphere_zero :
    (stdSphereSasakianStructure 0).IsSasakian ∧
      (stdSphereSasakianStructure 0).IsKContact ∧
      ¬ (ofAlmostContactMetric (stdSphereSasakianStructure 0)).IsGeneralizedSasakian := by
  refine ⟨isSasakian_stdSphereSasakianStructure 0, isKContact_stdSphereSasakianStructure 0, ?_⟩
  apply GeneralizedAlmostContactMetric.not_isGeneralizedSasakian_of_finrank_le_one
  rw [finrank_euclideanSpace_fin]

end KContactMainTheorem

end Papers.arxiv_2408_13835
