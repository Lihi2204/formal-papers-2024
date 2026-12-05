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

public import PaperLib.Geometry.Contact.GeneralizedKahler
public import Papers.arxiv_2408_13835.CRCounterexample

import all PaperLib.Geometry.Contact.GeneralizedContact
import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Instances.Icc
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.FundamentalGroup.PuncturedStarConvex
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
import TauCeti.Geometry.Manifold.DeRham.MayerVietoris
import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DeRham.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Products, Dual `[GT2]` Obstructions, and Source Discrepancy 2 (`S³ × S³`)

Formalization of the product generalized contact constructions and obstructions in Section 1
(`main.tex` line 85), the valid CR `L⁻`-involutivity / `dη ≠ 0` half of Section 3 (`main.tex`
line 261), and **Source Discrepancy 2** refuting the `[T1]` product theorem (`main.tex`
lines 291--296) on
`S³ × S³`, strictly inside `namespace Papers.arxiv_2408_13835`.

## Main results

- `cr_tanakaWebster_isLMinusClosed`, `cr_tanakaWebster_isGeneralizedContact`, and
  `cr_tanakaWebster_mextDeriv_eta_ne_zero`: valid half of `main.tex` line 261 for strictly
  pseudoconvex CR manifolds (and `dη ≠ 0` in dimension `≥ 3`).
- `linearSwapped`, `swappedStructure`, and `swappedEndoStructure`: the metric-twisted structure
  `(GΦ, GE₊, GE₋)` (and partner `(GΦ, E₊, E₋)`) from `main.tex` line 85.
- `gt2_isGeneralizedKahler_prod`: positive `[GT2]` product theorem (`main.tex` line 85): if `G₁`
  and `G₂` are strong with `[E₊, E₋] = 0` and their `G`-twisted structures are also strong, then
  `(Φ₁ × Φ₂, (G₁Φ₁) × (G₂Φ₂))` defines a generalized Kähler structure with `G = G₁ ⊕ G₂`.
- `ofAlmostContactMetric_swapped_not_isStrong`: negative theorem from `main.tex` line 85: on any
  nonempty Hausdorff contact metric manifold of dimension `≥ 3` (including Sasakian, k-contact, and
  strictly pseudoconvex CR manifolds), `(GΦ, GE₊, GE₋)` is **never** strong.
- `prodOfAlmostContact` and `prodGeneralizedComplex_ofAlmostContact`: product of two
  `ofAlmostContact` structures agrees with `AlmostGeneralizedComplexStructure.ofAlmostComplex`.
- `subsingleton_deRhamCohomology_two_sphere3_prod_sphere3` and `s3_prod_s3_not_isGeneralizedKahler`:
  **Source Discrepancy 2** refuting `main.tex` lines 291--296: `(S³, G_Sas)` satisfies all
  hypotheses (it is
  generalized Sasakian with `π_{S³} = 0`), yet `S³ × S³` admits no generalized Kähler pair with
  `𝓙₁ = Φ₁ × Φ₂` (nor any closed `B`-field transform thereof).
-/

public section

noncomputable section

open Bundle Function Module Set TauCeti TauCeti.Manifold VectorField
open PaperLib PaperLib.GeneralizedContact CRGeometry
open scoped ContDiff InnerProductSpace Manifold TensorProduct Topology

namespace Papers.arxiv_2408_13835

section CRGeneralizedContactHalf

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Locally scoped Hausdorff instance on `WithMetric g`. -/
local instance instT2SpaceWithMetricPO [T2Space M]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    T2Space (WithMetric g) :=
  (WithMetric.homeomorph g).symm.t2Space

/-- **Valid half of `main.tex` line 261**: for every strictly pseudoconvex smooth CR manifold
`(M, CR, η)`, the `L⁻` subbundle of `ofAlmostContactMetric (CR.toAlmostContactMetric hsp)` is
Courant-closed (`IsLMinusClosed`), automatically from involutivity of `CR.subbundle = D^{(1,0)}`. -/
theorem cr_tanakaWebster_isLMinusClosed [T2Space M]
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    (ofAlmostContactMetric (CR.toAlmostContactMetric hsp)
      ).toAlmostGeneralizedContactStructure.IsLMinusClosed := by
  rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure,
    isLMinusClosed_ofAlmostContact_iff]
  exact cr_tanakaWebster_involutive_dOneZero CR hsp

/-- Consequently, every strictly pseudoconvex smooth CR manifold induces a generalized contact
structure via `ofAlmostContactMetric (CR.toAlmostContactMetric hsp)`. -/
theorem cr_tanakaWebster_isGeneralizedContact [T2Space M]
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    (ofAlmostContactMetric (CR.toAlmostContactMetric hsp)
      ).toAlmostGeneralizedContactStructure.IsGeneralizedContact :=
  (AlmostGeneralizedContactStructure.isGeneralizedContact_iff _).mpr
    (Or.inr (cr_tanakaWebster_isLMinusClosed CR hsp))

/-- For any strictly pseudoconvex smooth CR manifold of dimension `≥ 3`, `dη ≠ 0` (`main.tex`
line 261). -/
theorem cr_tanakaWebster_mextDeriv_eta_ne_zero [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E)
    (CR : SmoothCRStructure I M) {η : SmoothForm I M ℝ 1}
    (hsp : IsStrictlyPseudoconvexForm η CR.toAlmostCRStructure) :
    mextDerivₗ I 1 (ofAlmostContactMetric (CR.toAlmostContactMetric hsp)).etaForm ≠ 0 := by
  have : Nonempty (WithMetric (CR.toRiemannianMetric hsp)) :=
    ⟨WithMetric.toWithMetric _ (Classical.arbitrary M)⟩
  exact mextDeriv_etaForm_ofAlmostContactMetric_ne_zero hdim
    (CR.isContactMetric_toAlmostContactMetric hsp)

end CRGeneralizedContactHalf

section SwappedAndGT2

private theorem phi_commute_metric {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) (u : V × Module.Dual ℝ V) :
    𝓟 (G u) = G (𝓟 u) := by
  have hcompat := (LinearGeneralizedAlmostContact.compatible_iff 𝓟 G).mp h (𝓟 u)
  simp only [𝓟.pairing_ePlus_apply, 𝓟.pairing_eMinus_apply, zero_smul, sub_zero] at hcompat
  have hsq := 𝓟.sq_eq u
  have hleft : -(𝓟 (G (𝓟 (𝓟 u)))) = 𝓟 (G u) := by
    simp only [hsq, map_add, map_neg, map_smul, h.apply_ePlus, h.apply_eMinus,
      𝓟.apply_eMinus, 𝓟.apply_ePlus, smul_zero, add_zero, neg_neg]
  exact hleft.symm.trans hcompat

private theorem metric_phi_skew_pairing {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) (u v : V × Module.Dual ℝ V) :
    generalizedPairing (G (𝓟 u)) v + generalizedPairing u (G (𝓟 v)) = 0 := by
  have h1 : generalizedPairing (G (𝓟 u)) v = generalizedPairing (𝓟 u) (G v) :=
    G.symm_pairing (𝓟 u) v
  have hc : G (𝓟 v) = 𝓟 (G v) := (phi_commute_metric 𝓟 G h v).symm
  rw [h1, hc]
  exact 𝓟.skew_pairing u (G v)

private theorem metric_phi_sq_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) (u : V × Module.Dual ℝ V) :
    G (𝓟 (G (𝓟 u))) = -u + generalizedPairing 𝓟.eMinus u • 𝓟.ePlus +
      generalizedPairing 𝓟.ePlus u • 𝓟.eMinus := by
  rw [phi_commute_metric 𝓟 G h (𝓟 u), G.sq_eq_id, 𝓟.sq_eq]

/-- Pointwise metric-twisted linear generalized almost contact structure `(GΦ, GE₊, GE₋)`
(`main.tex` line 85). -/
def linearSwapped {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) : LinearGeneralizedAlmostContact V where
  toLinearMap := G.toLinearMap.comp 𝓟.toLinearMap
  ePlus := G 𝓟.ePlus
  eMinus := G 𝓟.eMinus
  skew_pairing u v := metric_phi_skew_pairing 𝓟 G h u v
  sq_eq u := by
    simp only [LinearMap.comp_apply]
    rw [h.apply_ePlus, h.apply_eMinus, metric_phi_sq_eq 𝓟 G h u]
    abel
  pairing_ePlus_self := by rw [h.apply_ePlus]; exact 𝓟.pairing_eMinus_self
  pairing_eMinus_self := by rw [h.apply_eMinus]; exact 𝓟.pairing_ePlus_self
  pairing_ePlus_eMinus := by
    rw [h.apply_ePlus, h.apply_eMinus]
    exact 𝓟.pairing_eMinus_ePlus

/-- Partner metric-twisted linear generalized almost contact structure `(GΦ, E₊, E₋)` used on the
second factor in `[GT2]` (`main.tex` line 85). -/
def linearSwappedEndo {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) : LinearGeneralizedAlmostContact V where
  toLinearMap := G.toLinearMap.comp 𝓟.toLinearMap
  ePlus := 𝓟.ePlus
  eMinus := 𝓟.eMinus
  skew_pairing u v := metric_phi_skew_pairing 𝓟 G h u v
  sq_eq u := metric_phi_sq_eq 𝓟 G h u
  pairing_ePlus_self := 𝓟.pairing_ePlus_self
  pairing_eMinus_self := 𝓟.pairing_eMinus_self
  pairing_ePlus_eMinus := 𝓟.pairing_ePlus_eMinus

/-- Application formula for `linearSwapped`. -/
@[simp]
theorem linearSwapped_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) (u : V × Module.Dual ℝ V) :
    linearSwapped 𝓟 G h u = G (𝓟 u) := by rfl

/-- `ePlus` of `linearSwapped` equals `𝓟.eMinus`. -/
@[simp]
theorem linearSwapped_ePlus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwapped 𝓟 G h).ePlus = 𝓟.eMinus := h.apply_ePlus

/-- `eMinus` of `linearSwapped` equals `𝓟.ePlus`. -/
@[simp]
theorem linearSwapped_eMinus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwapped 𝓟 G h).eMinus = 𝓟.ePlus := h.apply_eMinus

/-- Application formula for `linearSwappedEndo`. -/
@[simp]
theorem linearSwappedEndo_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) (u : V × Module.Dual ℝ V) :
    linearSwappedEndo 𝓟 G h u = G (𝓟 u) := by rfl

/-- `ePlus` of `linearSwappedEndo` equals `𝓟.ePlus`. -/
@[simp]
theorem linearSwappedEndo_ePlus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwappedEndo 𝓟 G h).ePlus = 𝓟.ePlus := by rfl

/-- `eMinus` of `linearSwappedEndo` equals `𝓟.eMinus`. -/
@[simp]
theorem linearSwappedEndo_eMinus {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwappedEndo 𝓟 G h).eMinus = 𝓟.eMinus := by rfl

private theorem contMDiff_comp_linearEndo
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (G𝓟 : GeneralizedAlmostContactMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))) ∞
      (fun x : M ↦ TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) →L[ℝ] (E × (E →L[ℝ] ℝ)))
        (E := fun y : M ↦ GeneralizedTangentFiber I M y →L[ℝ] GeneralizedTangentFiber I M y)
        x (linearSwapped (G𝓟.toAlmostGeneralizedContactStructure.atPoint x)
            (G𝓟.metric.atPoint x) (G𝓟.compatible x)).toContinuousEndomorphism) := by
  have hcomp := G𝓟.metric.contMDiff_toEndomorphism.clm_bundle_comp
    G𝓟.toAlmostGeneralizedContactStructure.contMDiff_toEndomorphism
  refine hcomp.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply,
    LinearGeneralizedMetric.toContinuousEndomorphism_apply,
    LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply]
  exact Prod.ext rfl (ContinuousLinearMap.ext fun _ ↦ rfl)

/-- Smooth metric-twisted generalized almost contact structure `(GΦ, GE₊, GE₋)` associated to a
generalized almost contact metric structure `(Φ, E₊, E₋, G)` (`main.tex` line 85). -/
def swappedStructure {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G𝓟 : GeneralizedAlmostContactMetric I M) : AlmostGeneralizedContactStructure I M where
  atPoint x := linearSwapped (G𝓟.toAlmostGeneralizedContactStructure.atPoint x)
    (G𝓟.metric.atPoint x) (G𝓟.compatible x)
  ePlusSection := G𝓟.eMinusSection
  eMinusSection := G𝓟.ePlusSection
  ePlus_eq x := (G𝓟.compatible x).apply_ePlus.trans (G𝓟.eMinus_eq x)
  eMinus_eq x := (G𝓟.compatible x).apply_eMinus.trans (G𝓟.ePlus_eq x)
  contMDiff_toEndomorphism := contMDiff_comp_linearEndo G𝓟

/-- Pointwise value of `swappedStructure G𝓟`. -/
@[simp]
theorem swappedStructure_atPoint {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G𝓟 : GeneralizedAlmostContactMetric I M) (x : M) :
    (swappedStructure G𝓟).atPoint x = linearSwapped
      (G𝓟.toAlmostGeneralizedContactStructure.atPoint x)
      (G𝓟.metric.atPoint x) (G𝓟.compatible x) := by rfl

/-- Smooth partner metric-twisted generalized almost contact structure `(GΦ, E₊, E₋)` used on the
second factor in `[GT2]` (`main.tex` line 85). -/
def swappedEndoStructure {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G𝓟 : GeneralizedAlmostContactMetric I M) : AlmostGeneralizedContactStructure I M where
  atPoint x := linearSwappedEndo (G𝓟.toAlmostGeneralizedContactStructure.atPoint x)
    (G𝓟.metric.atPoint x) (G𝓟.compatible x)
  ePlusSection := G𝓟.ePlusSection
  eMinusSection := G𝓟.eMinusSection
  ePlus_eq x := G𝓟.ePlus_eq x
  eMinus_eq x := G𝓟.eMinus_eq x
  contMDiff_toEndomorphism := by
    refine (contMDiff_comp_linearEndo G𝓟).congr fun x ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    refine ContinuousLinearMap.ext fun u ↦ ?_
    simp [LinearGeneralizedAlmostContact.toContinuousEndomorphism_apply]

/-- Pointwise value of `swappedEndoStructure G𝓟`. -/
@[simp]
theorem swappedEndoStructure_atPoint {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (G𝓟 : GeneralizedAlmostContactMetric I M) (x : M) :
    (swappedEndoStructure G𝓟).atPoint x = linearSwappedEndo
      (G𝓟.toAlmostGeneralizedContactStructure.atPoint x)
      (G𝓟.metric.atPoint x) (G𝓟.compatible x) := by rfl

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

private theorem lPlus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lPlus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.ePlus)) ⊔ 𝓟.eigOneZero := rfl

private theorem lMinus_def' {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) :
    𝓟.lMinus = (ℂ ∙ ((1 : ℂ) ⊗ₜ[ℝ] 𝓟.eMinus)) ⊔ 𝓟.eigOneZero := rfl

private theorem isLPlusClosed_def'
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLPlusClosed =
      ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
        (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lPlus) →
        (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lPlus) →
        ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lPlus := rfl

private theorem isLMinusClosed_def'
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (𝓟 : AlmostGeneralizedContactStructure I M) :
    𝓟.IsLMinusClosed =
      ∀ ⦃s₁ s₂ : ComplexGeneralizedSection I M⦄,
        (∀ x, s₁.evalAt x ∈ (𝓟.atPoint x).lMinus) →
        (∀ x, s₂.evalAt x ∈ (𝓟.atPoint x).lMinus) →
        ∀ x, (complexCourantBracket s₁ s₂).evalAt x ∈ (𝓟.atPoint x).lMinus := rfl

private theorem swapped_eigOneZero_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwapped 𝓟 G h).eigOneZero = (linearSwappedEndo 𝓟 G h).eigOneZero := by
  ext z
  rw [(linearSwapped 𝓟 G h).mem_eigOneZero_iff, (linearSwappedEndo 𝓟 G h).mem_eigOneZero_iff]
  simp only [linearSwapped_ePlus, linearSwapped_eMinus]
  constructor
  · rintro ⟨hz1, hz2, hz3⟩; exact ⟨hz1, hz3, hz2⟩
  · rintro ⟨hz1, hz2, hz3⟩; exact ⟨hz1, hz3, hz2⟩

private theorem swapped_lPlus_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwapped 𝓟 G h).lPlus = (linearSwappedEndo 𝓟 G h).lMinus := by
  rw [lPlus_def', lMinus_def', swapped_eigOneZero_eq, linearSwapped_ePlus]
  rfl

private theorem swapped_lMinus_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝓟 : LinearGeneralizedAlmostContact V) (G : LinearGeneralizedMetric V)
    (h : 𝓟.Compatible G) :
    (linearSwapped 𝓟 G h).lMinus = (linearSwappedEndo 𝓟 G h).lPlus := by
  rw [lMinus_def', lPlus_def', swapped_eigOneZero_eq, linearSwapped_eMinus]
  rfl

/-- `swappedStructure G𝓟` is strong if and only if `swappedEndoStructure G𝓟` is strong. -/
theorem swappedStructure_isStrong_iff_swappedEndoStructure
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (G𝓟 : GeneralizedAlmostContactMetric I M) :
    (swappedStructure G𝓟).IsStrong ↔ (swappedEndoStructure G𝓟).IsStrong := by
  rw [AlmostGeneralizedContactStructure.isStrong_iff,
    AlmostGeneralizedContactStructure.isStrong_iff]
  rw [isLPlusClosed_def', isLMinusClosed_def', isLPlusClosed_def', isLMinusClosed_def']
  simp only [swappedStructure, swappedEndoStructure, swapped_lPlus_eq, swapped_lMinus_eq]
  exact and_comm

private lemma generalizedPairing_prodDualEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (a b : (V₁ × V₂) × Module.Dual ℝ (V₁ × V₂)) :
    generalizedPairing a b =
      generalizedPairing (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ a).1
          (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ b).1 +
        generalizedPairing (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ a).2
          (LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂ b).2 := by
  simp only [generalizedPairing_apply, LinearGeneralizedComplexStructure.prodDualEquiv_apply,
    LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
  have split (f : Module.Dual ℝ (V₁ × V₂)) (x : V₁ × V₂) : f x = f (x.1, 0) + f (0, x.2) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [split a.2 b.1, split b.2 a.1]
  ring

/-- **`[GT2]` Product Generalized Kähler Theorem** (`main.tex` line 85): if `G₁` on `M₁` and `G₂`
on `M₂` are strong generalized contact metric structures with `[E₊, E₋] = 0` (i.e. normal) whose
metric-twisted structures `(G₁Φ₁, G₁E₊₁, G₁E₋₁)` and `(G₂Φ₂, G₂E₊₂, G₂E₋₂)` are strong as well,
then `𝓙₁ = Φ₁ × Φ₂` and `𝓙₂ = (G₁Φ₁, G₁E₊₁, G₁E₋₁) × (G₂Φ₂, E₊₂, E₋₂)` form a generalized Kähler
structure on `M₁ × M₂` whose induced generalized metric `-𝓙₁ 𝓙₂` is `G₁ ⊕ G₂`. -/
theorem gt2_isGeneralizedKahler_prod
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    (G₁ : GeneralizedAlmostContactMetric I₁ M₁)
    (G₂ : GeneralizedAlmostContactMetric I₂ M₂)
    (hN₁ : G₁.toAlmostGeneralizedContactStructure.IsNormal)
    (hN₂ : G₂.toAlmostGeneralizedContactStructure.IsNormal)
    (hS₁ : (swappedStructure G₁).IsStrong)
    (hS₂ : (swappedStructure G₂).IsStrong) :
    IsGeneralizedKahler
      (G₁.toAlmostGeneralizedContactStructure.prodGeneralizedComplex
        G₂.toAlmostGeneralizedContactStructure)
      ((swappedStructure G₁).prodGeneralizedComplex (swappedEndoStructure G₂)) := by
  have hbr₁ : courantBracket (swappedStructure G₁).ePlusSection
      (swappedStructure G₁).eMinusSection = 0 := by
    change courantBracket G₁.eMinusSection G₁.ePlusSection = 0
    rw [courantBracket_swap, (AlmostGeneralizedContactStructure.isNormal_iff _).mp hN₁ |>.2.2,
      neg_zero]
  have hbr₂ : courantBracket (swappedEndoStructure G₂).ePlusSection
      (swappedEndoStructure G₂).eMinusSection = 0 :=
    (AlmostGeneralizedContactStructure.isNormal_iff _).mp hN₂ |>.2.2
  have hS₁' := (AlmostGeneralizedContactStructure.isStrong_iff _).mp hS₁
  have hSN₁ : (swappedStructure G₁).IsNormal :=
    (AlmostGeneralizedContactStructure.isNormal_iff _).mpr ⟨hS₁'.1, hS₁'.2, hbr₁⟩
  have hS₂' : (swappedEndoStructure G₂).IsStrong :=
    (swappedStructure_isStrong_iff_swappedEndoStructure G₂).mp hS₂
  have hS₂'' := (AlmostGeneralizedContactStructure.isStrong_iff _).mp hS₂'
  have hSN₂ : (swappedEndoStructure G₂).IsNormal :=
    (AlmostGeneralizedContactStructure.isNormal_iff _).mpr ⟨hS₂''.1, hS₂''.2, hbr₂⟩
  rw [isGeneralizedKahler_iff]
  refine ⟨AlmostGeneralizedContactStructure.isIntegrable_prodGeneralizedComplex hN₁ hN₂,
    AlmostGeneralizedContactStructure.isIntegrable_prodGeneralizedComplex hSN₁ hSN₂,
    fun p u ↦ ?_, fun p u hu ↦ ?_⟩
  · let 𝓟₁ := G₁.toAlmostGeneralizedContactStructure.atPoint p.1
    let 𝓟₂ := G₂.toAlmostGeneralizedContactStructure.atPoint p.2
    let gm₁ := G₁.metric.atPoint p.1
    let gm₂ := G₂.metric.atPoint p.2
    have hcomp₁ := G₁.compatible p.1
    have hcomp₂ := G₂.compatible p.2
    let u' : (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) ×
        Module.Dual ℝ (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) := u
    let E := LinearGeneralizedComplexStructure.prodDualEquiv
      (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
    apply E.injective
    rw [AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
      AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
      swappedStructure_atPoint, swappedEndoStructure_atPoint]
    change E ((𝓟₁.prodGeneralizedComplex 𝓟₂)
        (((linearSwapped 𝓟₁ gm₁ hcomp₁).prodGeneralizedComplex
          (linearSwappedEndo 𝓟₂ gm₂ hcomp₂)) u')) =
      E (((linearSwapped 𝓟₁ gm₁ hcomp₁).prodGeneralizedComplex
        (linearSwappedEndo 𝓟₂ gm₂ hcomp₂)) ((𝓟₁.prodGeneralizedComplex 𝓟₂) u'))
    rw [LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
      LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
      LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
      LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex]
    let u₁ := (E u').1
    let u₂ := (E u').2
    have hm1 (v) : generalizedPairing 𝓟₁.eMinus (gm₁ (𝓟₁ v)) = 0 := by
      rw [← hcomp₁.apply_ePlus, gm₁.symm_pairing, gm₁.sq_eq_id]
      exact 𝓟₁.pairing_ePlus_apply v
    have hp1 (v) : generalizedPairing 𝓟₁.ePlus (gm₁ (𝓟₁ v)) = 0 := by
      rw [← hcomp₁.apply_eMinus, gm₁.symm_pairing, gm₁.sq_eq_id]
      exact 𝓟₁.pairing_eMinus_apply v
    have hm2 (v) : generalizedPairing 𝓟₂.eMinus (gm₂ (𝓟₂ v)) = 0 := by
      rw [← hcomp₂.apply_ePlus, gm₂.symm_pairing, gm₂.sq_eq_id]
      exact 𝓟₂.pairing_ePlus_apply v
    have hp2 (v) : generalizedPairing 𝓟₂.ePlus (gm₂ (𝓟₂ v)) = 0 := by
      rw [← hcomp₂.apply_eMinus, gm₂.symm_pairing, gm₂.sq_eq_id]
      exact 𝓟₂.pairing_eMinus_apply v
    have hc1 := (LinearGeneralizedAlmostContact.compatible_iff 𝓟₁ gm₁).mp hcomp₁ u₁
    have hc2 := (LinearGeneralizedAlmostContact.compatible_iff 𝓟₂ gm₂).mp hcomp₂ u₂
    have hc1' : 𝓟₁ (gm₁ (𝓟₁ u₁)) = -gm₁ u₁ + generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₁.ePlus +
        generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₁.eMinus := by
      rw [← neg_neg (𝓟₁ (gm₁ (𝓟₁ u₁))), hc1]; abel
    have hc2' : 𝓟₂ (gm₂ (𝓟₂ u₂)) = -gm₂ u₂ + generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₂.ePlus +
        generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₂.eMinus := by
      rw [← neg_neg (𝓟₂ (gm₂ (𝓟₂ u₂))), hc2]; abel
    have hL1 : 𝓟₁ (gm₁ (𝓟₁ u₁) - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.eMinus -
          generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.ePlus) -
        generalizedPairing 𝓟₂.eMinus (gm₂ (𝓟₂ u₂) +
          generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.eMinus) • 𝓟₁.ePlus -
        generalizedPairing 𝓟₂.ePlus (gm₂ (𝓟₂ u₂) +
          generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.eMinus) • 𝓟₁.eMinus = -gm₁ u₁ := by
      simp only [map_sub, map_smul, 𝓟₁.apply_eMinus, 𝓟₁.apply_ePlus, smul_zero, sub_zero,
        map_add, hm2, hp2, 𝓟₂.pairing_eMinus_self, 𝓟₂.pairing_ePlus_self,
        𝓟₂.pairing_eMinus_ePlus, 𝓟₂.pairing_ePlus_eMinus, smul_eq_mul, mul_zero, mul_one,
        add_zero, zero_add]
      rw [hc1']; module
    have hL2 : 𝓟₂ (gm₂ (𝓟₂ u₂) + generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.eMinus) +
        generalizedPairing 𝓟₁.eMinus (gm₁ (𝓟₁ u₁) -
          generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.eMinus -
          generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.ePlus) • 𝓟₂.ePlus +
        generalizedPairing 𝓟₁.ePlus (gm₁ (𝓟₁ u₁) -
          generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.eMinus -
          generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.ePlus) • 𝓟₂.eMinus = -gm₂ u₂ := by
      simp only [map_add, map_sub, map_smul, 𝓟₂.apply_ePlus, 𝓟₂.apply_eMinus, smul_zero,
        add_zero, hm1, hp1, 𝓟₁.pairing_eMinus_self, 𝓟₁.pairing_ePlus_self,
        𝓟₁.pairing_eMinus_ePlus, 𝓟₁.pairing_ePlus_eMinus, smul_eq_mul, mul_zero, mul_one,
        zero_sub]
      rw [hc2']; module
    have hg1p : gm₁.toLinearMap 𝓟₁.ePlus = 𝓟₁.eMinus := hcomp₁.apply_ePlus
    have hg1m : gm₁.toLinearMap 𝓟₁.eMinus = 𝓟₁.ePlus := hcomp₁.apply_eMinus
    have hg2p : gm₂.toLinearMap 𝓟₂.ePlus = 𝓟₂.eMinus := hcomp₂.apply_ePlus
    have hg2m : gm₂.toLinearMap 𝓟₂.eMinus = 𝓟₂.ePlus := hcomp₂.apply_eMinus
    have hp1p : 𝓟₁.toLinearMap 𝓟₁.ePlus = 0 := 𝓟₁.apply_ePlus
    have hp1m : 𝓟₁.toLinearMap 𝓟₁.eMinus = 0 := 𝓟₁.apply_eMinus
    have hR1 : gm₁ (𝓟₁ (𝓟₁ u₁ - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.ePlus -
          generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.eMinus)) -
        generalizedPairing 𝓟₂.eMinus (𝓟₂ u₂ + generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.eMinus) • 𝓟₁.eMinus -
        generalizedPairing 𝓟₂.ePlus (𝓟₂ u₂ + generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.eMinus) • 𝓟₁.ePlus = -gm₁ u₁ := by
      simp only [𝓟₁.sq_eq, map_neg, map_sub, map_add, map_smul,
        hp1p, hp1m, hg1p, hg1m, smul_zero, 𝓟₂.pairing_eMinus_apply, 𝓟₂.pairing_ePlus_apply,
        𝓟₂.pairing_eMinus_self, 𝓟₂.pairing_ePlus_self, 𝓟₂.pairing_eMinus_ePlus,
        𝓟₂.pairing_ePlus_eMinus, smul_eq_mul, mul_zero, mul_one, zero_add, sub_zero]
      module
    have hR2 : gm₂ (𝓟₂ (𝓟₂ u₂ + generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₂.eMinus)) +
        generalizedPairing 𝓟₁.ePlus (𝓟₁ u₁ - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.ePlus -
          generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.eMinus) • 𝓟₂.ePlus +
        generalizedPairing 𝓟₁.eMinus (𝓟₁ u₁ - generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₁.ePlus -
          generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₁.eMinus) • 𝓟₂.eMinus = -gm₂ u₂ := by
      simp only [map_add, map_sub, map_neg, map_smul, 𝓟₂.apply_ePlus, 𝓟₂.apply_eMinus,
        smul_zero, add_zero, 𝓟₂.sq_eq, hg2p, hg2m, 𝓟₁.pairing_ePlus_apply,
        𝓟₁.pairing_eMinus_apply, 𝓟₁.pairing_ePlus_self, 𝓟₁.pairing_eMinus_self,
        𝓟₁.pairing_ePlus_eMinus, 𝓟₁.pairing_eMinus_ePlus, smul_eq_mul, mul_zero, mul_one,
        zero_sub]
      module
    exact Prod.ext
      (by simpa [u₁, u₂, E, LinearGeneralizedComplexStructure.prodDualEquiv_apply] using
        hL1.trans hR1.symm)
      (by simpa [u₁, u₂, E, LinearGeneralizedComplexStructure.prodDualEquiv_apply] using
        hL2.trans hR2.symm)
  · let 𝓟₁ := G₁.toAlmostGeneralizedContactStructure.atPoint p.1
    let 𝓟₂ := G₂.toAlmostGeneralizedContactStructure.atPoint p.2
    let gm₁ := G₁.metric.atPoint p.1
    let gm₂ := G₂.metric.atPoint p.2
    have hcomp₁ := G₁.compatible p.1
    have hcomp₂ := G₂.compatible p.2
    let u' : (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) ×
        Module.Dual ℝ (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) := u
    let E := LinearGeneralizedComplexStructure.prodDualEquiv
      (TangentSpace I₁ p.1) (TangentSpace I₂ p.2)
    let u₁ := (E u').1
    let u₂ := (E u').2
    have hG_eq : E (-((𝓟₁.prodGeneralizedComplex 𝓟₂)
          (((linearSwapped 𝓟₁ gm₁ hcomp₁).prodGeneralizedComplex
            (linearSwappedEndo 𝓟₂ gm₂ hcomp₂)) u'))) = (gm₁ u₁, gm₂ u₂) := by
      rw [map_neg, LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
        LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex]
      simp only [linearSwapped_apply, linearSwapped_ePlus, linearSwapped_eMinus,
        linearSwappedEndo_apply, linearSwappedEndo_ePlus, linearSwappedEndo_eMinus]
      have hm1 (v) : generalizedPairing 𝓟₁.eMinus (gm₁ (𝓟₁ v)) = 0 := by
        rw [← hcomp₁.apply_ePlus, gm₁.symm_pairing, gm₁.sq_eq_id]
        exact 𝓟₁.pairing_ePlus_apply v
      have hp1 (v) : generalizedPairing 𝓟₁.ePlus (gm₁ (𝓟₁ v)) = 0 := by
        rw [← hcomp₁.apply_eMinus, gm₁.symm_pairing, gm₁.sq_eq_id]
        exact 𝓟₁.pairing_eMinus_apply v
      have hm2 (v) : generalizedPairing 𝓟₂.eMinus (gm₂ (𝓟₂ v)) = 0 := by
        rw [← hcomp₂.apply_ePlus, gm₂.symm_pairing, gm₂.sq_eq_id]
        exact 𝓟₂.pairing_ePlus_apply v
      have hp2 (v) : generalizedPairing 𝓟₂.ePlus (gm₂ (𝓟₂ v)) = 0 := by
        rw [← hcomp₂.apply_eMinus, gm₂.symm_pairing, gm₂.sq_eq_id]
        exact 𝓟₂.pairing_eMinus_apply v
      have hc1 := (LinearGeneralizedAlmostContact.compatible_iff 𝓟₁ gm₁).mp hcomp₁ u₁
      have hc2 := (LinearGeneralizedAlmostContact.compatible_iff 𝓟₂ gm₂).mp hcomp₂ u₂
      have hc1' : 𝓟₁ (gm₁ (𝓟₁ u₁)) = -gm₁ u₁ + generalizedPairing 𝓟₁.ePlus u₁ • 𝓟₁.ePlus +
          generalizedPairing 𝓟₁.eMinus u₁ • 𝓟₁.eMinus := by
        rw [← neg_neg (𝓟₁ (gm₁ (𝓟₁ u₁))), hc1]; abel
      have hc2' : 𝓟₂ (gm₂ (𝓟₂ u₂)) = -gm₂ u₂ + generalizedPairing 𝓟₂.ePlus u₂ • 𝓟₂.ePlus +
          generalizedPairing 𝓟₂.eMinus u₂ • 𝓟₂.eMinus := by
        rw [← neg_neg (𝓟₂ (gm₂ (𝓟₂ u₂))), hc2]; abel
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_neg, map_sub, map_smul, 𝓟₁.apply_eMinus, 𝓟₁.apply_ePlus, smul_zero,
          sub_zero, map_add, hm2, hp2, 𝓟₂.pairing_eMinus_self, 𝓟₂.pairing_ePlus_self,
          𝓟₂.pairing_eMinus_ePlus, 𝓟₂.pairing_ePlus_eMinus, smul_eq_mul, mul_one, mul_zero,
          add_zero, zero_add]
        rw [hc1']; abel
      · simp only [Prod.snd_neg, map_add, map_sub, map_smul, 𝓟₂.apply_ePlus, 𝓟₂.apply_eMinus,
          smul_zero, add_zero, hm1, hp1, 𝓟₁.pairing_eMinus_self, 𝓟₁.pairing_ePlus_self,
          𝓟₁.pairing_eMinus_ePlus, 𝓟₁.pairing_ePlus_eMinus, smul_eq_mul, mul_one, mul_zero,
          sub_zero, zero_sub, neg_smul]
        rw [hc2']; abel
    rw [AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
      AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
      swappedStructure_atPoint, swappedEndoStructure_atPoint]
    change 0 < generalizedPairing (-((𝓟₁.prodGeneralizedComplex 𝓟₂)
        (((linearSwapped 𝓟₁ gm₁ hcomp₁).prodGeneralizedComplex
          (linearSwappedEndo 𝓟₂ gm₂ hcomp₂)) u'))) u'
    have hpair : generalizedPairing
        (-((𝓟₁.prodGeneralizedComplex 𝓟₂)
          (((linearSwapped 𝓟₁ gm₁ hcomp₁).prodGeneralizedComplex
            (linearSwappedEndo 𝓟₂ gm₂ hcomp₂)) u')))
        u' = generalizedPairing (gm₁ u₁) u₁ + generalizedPairing (gm₂ u₂) u₂ := by
      rw [generalizedPairing_prodDualEquiv, hG_eq]
    rw [hpair]
    have hne : u₁ ≠ 0 ∨ u₂ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hu (E.injective (Prod.ext h0.1 h0.2))
    rcases hne with h1 | h2
    · exact add_pos_of_pos_of_nonneg (gm₁.pos_def u₁ h1) (by
        by_cases h2 : u₂ = 0
        · simp [h2]
        · exact le_of_lt (gm₂.pos_def u₂ h2))
    · exact add_pos_of_nonneg_of_pos (by
        by_cases h1 : u₁ = 0
        · simp [h1]
        · exact le_of_lt (gm₁.pos_def u₁ h1)) (gm₂.pos_def u₂ h2)

end SwappedAndGT2

section SwappedNonStrongObstruction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private lemma rieszDual_symm_apply
    (x : M) (v w : TangentSpace I x) :
    ((Riemannian.Tensor.rieszDual (I := I) x).symm v) w = ⟪v, w⟫_ℝ := by
  rw [← Riemannian.Tensor.inner_rieszDual,
    (Riemannian.Tensor.rieszDual (I := I) x).apply_symm_apply]

private theorem riemannianMetric_form_of_vectorField [T2Space M]
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∃ α : SmoothForm I M ℝ 1, ∀ (x : M) (w : TangentSpace I x), α.1 x ![w] = ⟪X x, w⟫_ℝ := by
  let G := generalizedMetricOfRiemannian I M
  have happ : ContMDiff I (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
      (fun y : M ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ)) (E := GeneralizedTangentFiber I M) y
        ((G.atPoint y).toContinuousEndomorphism (X y, 0))) := fun y ↦
    (G.contMDiff_toEndomorphism y).clm_bundle_apply
      ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
        (E₂ := CotangentFiber I M)).mpr
        ⟨X.contMDiff y, (contMDiff_zeroSection ℝ (CotangentFiber I M) y)⟩)
  have hcot : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y : M ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M) y
        (((G.atPoint y).toContinuousEndomorphism (X y, 0)).2)) := fun y ↦
    ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
      (E₂ := CotangentFiber I M)).mp (happ y)).2
  let α : SmoothForm I M ℝ 1 := SmoothForm.degreeOneEquiv.symm ⟨_, hcot⟩
  refine ⟨α, fun x w ↦ ?_⟩
  rw [SmoothForm.degreeOneEquiv_symm_apply_apply]
  change (((G.atPoint x).toContinuousEndomorphism (X x, 0)).2) w = ⟪X x, w⟫_ℝ
  rw [LinearGeneralizedMetric.toContinuousEndomorphism_apply, generalizedMetricOfRiemannian_atPoint,
    riemannianGeneralizedMetric_apply]
  exact rieszDual_symm_apply x (X x) w

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem riemannianGeneralizedMetric_self_eq
    (x : M) (v : TangentSpace I x) (α : Module.Dual ℝ (TangentSpace I x))
    (hα : ∀ w, α w = ⟪v, w⟫_ℝ) :
    riemannianGeneralizedMetric x (v, α) = (v, α) := by
  rw [riemannianGeneralizedMetric_apply]
  have hcl : α.toContinuousLinearMap = (Riemannian.Tensor.rieszDual (I := I) x).symm v := by
    ext w
    rw [LinearMap.coe_toContinuousLinearMap', rieszDual_symm_apply]
    exact hα w
  refine Prod.ext (by rw [hcl]; simp) (LinearMap.ext fun w ↦ ?_)
  rw [ContinuousLinearMap.coe_coe, rieszDual_symm_apply]
  exact (hα w).symm

private theorem swapped_lPlus_zero_vec_apply_phi [T2Space M]
    (S : AlmostContactMetricStructure I M) (x : M)
    (z : ℂ ⊗[ℝ] (TangentSpace I x × Module.Dual ℝ (TangentSpace I x)))
    (hz : z ∈ (linearSwapped
        ((ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.atPoint x)
        ((ofAlmostContactMetric S).metric.atPoint x)
        ((ofAlmostContactMetric S).compatible x)).lPlus)
    (hre : (TauCeti.realPart _ z).1 = 0)
    (him : (TauCeti.imaginaryPart _ z).1 = 0)
    (u : TangentSpace I x) :
    (TauCeti.realPart _ z).2 (S.φ x u) = 0 := by
  let 𝓟 := (ofAlmostContactMetric S).toAlmostGeneralizedContactStructure.atPoint x
  let G := (ofAlmostContactMetric S).metric.atPoint x
  have hc := (ofAlmostContactMetric S).compatible x
  rw [lPlus_def'] at hz
  rw [Submodule.mem_sup] at hz
  rcases hz with ⟨z₁, hz₁, z₂, hz₂, hz_eq⟩
  rw [Submodule.mem_span_singleton] at hz₁
  rcases hz₁ with ⟨c, rfl⟩
  have hz₂_eig := ((linearSwapped 𝓟 G hc).mem_eigOneZero_iff z₂).mp hz₂
  have hre_eq : TauCeti.realPart _ z =
      c.re • (linearSwapped 𝓟 G hc).ePlus + TauCeti.realPart _ z₂ := by
    rw [← hz_eq, map_add, TauCeti.realPart_smul, TauCeti.realPart_tmul, TauCeti.imaginaryPart_tmul,
      Complex.one_re, Complex.one_im, one_smul, zero_smul, smul_zero, sub_zero]
  have him_eq : TauCeti.imaginaryPart _ z =
      c.im • (linearSwapped 𝓟 G hc).ePlus + TauCeti.imaginaryPart _ z₂ := by
    rw [← hz_eq, map_add, TauCeti.imaginaryPart_smul, TauCeti.realPart_tmul,
      TauCeti.imaginaryPart_tmul, Complex.one_re, Complex.one_im, one_smul, zero_smul, smul_zero,
      zero_add]
  have hePlus_eq : (linearSwapped 𝓟 G hc).ePlus = ((0 : TangentSpace I x), S.η x) := by
    rw [linearSwapped_ePlus]
    simp only [𝓟, ofAlmostContactMetric_toAlmostGeneralizedContactStructure,
      ofAlmostContact_atPoint, linearOfAlmostContact_eMinus]
    rw [← SmoothAlmostContactStructure.η_def, toSmoothAlmostContact_η]
  have hre2_fst : (TauCeti.realPart _ z₂).1 = 0 := by
    have := congrArg Prod.fst hre_eq
    rw [hre, Prod.fst_add, Prod.smul_fst, hePlus_eq, smul_zero, zero_add] at this
    exact this.symm
  have him2_fst : (TauCeti.imaginaryPart _ z₂).1 = 0 := by
    have := congrArg Prod.fst him_eq
    rw [him, Prod.fst_add, Prod.smul_fst, hePlus_eq, smul_zero, zero_add] at this
    exact this.symm
  have happ_re := congrArg (fun w ↦ (TauCeti.realPart _ w).1) hz₂_eig.1
  rw [TauCeti.realPart_baseChange, TauCeti.realPart_smul, Complex.I_re, Complex.I_im, zero_smul,
    one_smul, zero_sub, Prod.fst_neg, him2_fst, neg_zero] at happ_re
  have happ_re' : (linearSwapped 𝓟 G hc (TauCeti.realPart _ z₂)).1 = 0 := happ_re
  have hpair_z2 : (TauCeti.realPart _ z₂) = (0, (TauCeti.realPart _ z₂).2) :=
    Prod.ext hre2_fst rfl
  rw [hpair_z2, linearSwapped_apply] at happ_re'
  simp only [𝓟, G, ofAlmostContactMetric_toAlmostGeneralizedContactStructure,
    ofAlmostContactMetric_metric, generalizedMetricOfRiemannian_atPoint, ofAlmostContact_atPoint,
    linearOfAlmostContact_apply, map_zero, riemannianGeneralizedMetric_apply] at happ_re'
  rw [← SmoothAlmostContactStructure.φ_def, toSmoothAlmostContact_φ] at happ_re'
  change (Riemannian.Tensor.rieszDual (I := I) x)
      (-((TauCeti.realPart _ z₂).2.comp (S.φ x))).toContinuousLinearMap = 0 at happ_re'
  have hdual0 : ((-((TauCeti.realPart _ z₂).2.comp (S.φ x))).toContinuousLinearMap) = 0 :=
    (Riemannian.Tensor.rieszDual (I := I) x).injective
      (happ_re'.trans (map_zero (Riemannian.Tensor.rieszDual (I := I) x)).symm)
  have hphi0 : (TauCeti.realPart _ z₂).2 (S.φ x u) = 0 := by
    have hu := congrArg (fun (f : TangentSpace I x →L[ℝ] ℝ) ↦ f u) hdual0
    simpa [LinearMap.coe_toContinuousLinearMap'] using hu
  have hβ_eq : (TauCeti.realPart _ z).2 = c.re • S.η x + (TauCeti.realPart _ z₂).2 := by
    have h := congrArg Prod.snd hre_eq
    rw [Prod.snd_add, hePlus_eq] at h
    exact h
  rw [hβ_eq, LinearMap.add_apply, LinearMap.smul_apply, S.η_φ, smul_zero, zero_add, hphi0]

/-- **Main negative theorem of `main.tex` line 85**: for any contact metric manifold `(M, S)` of
dimension `≥ 3` (in particular, any Sasakian, k-contact, or strictly pseudoconvex CR manifold of
dimension `≥ 3`), the metric-twisted structure `(GΦ, GE₊, GE₋)` fails `IsLPlusClosed`, hence is
**never** strong (`¬ .IsStrong`). -/
theorem ofAlmostContactMetric_swapped_not_isLPlusClosed [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hS : S.IsContactMetric) :
    ¬ (swappedStructure (ofAlmostContactMetric S)).IsLPlusClosed := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hfin : 2 ≤ Module.finrank ℝ (TangentSpace I x) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  obtain ⟨u, hu_ker, hu_ne⟩ : ∃ u : TangentSpace I x, S.η x u = 0 ∧ u ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hker_bot : LinearMap.ker (S.η x) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr hnone
    have hrk := LinearMap.finrank_range_add_finrank_ker (S.η x)
    rw [hker_bot, finrank_bot, add_zero] at hrk
    have hle : Module.finrank ℝ (LinearMap.range (S.η x)) ≤ 1 := by
      simpa only [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (S.η x))
    omega
  obtain ⟨W, hW_sm, hW_eq⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  let Ws : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨W, hW_sm⟩
  let η : SmoothForm I M ℝ 1 := (toSmoothAlmostContact S).etaSmoothForm
  let f : C^∞⟮I, M; ℝ⟯ := η.evalVectorField Ws
  let ξs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨S.ξ, S.contMDiff_ξ⟩
  let Xs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := Ws - f • ξs
  have hXs_apply (y : M) : Xs y = W y - f y • S.ξ y := by
    simp only [Xs, Ws, ξs, ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.coeFn_mk]
    rfl
  have hηX : ∀ y : M, S.η y (Xs y) = 0 := fun y ↦ by
    rw [hXs_apply y, map_sub, map_smul, S.η_ξ, smul_eq_mul, mul_one]
    have hf : f y = S.η y (W y) := by
      rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
      rfl
    rw [hf, sub_self]
  have hXs_x : Xs x = u := by
    rw [hXs_apply x]
    have hf : f x = 0 := by
      rw [SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
        SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
      change S.η x (W x) = 0
      rw [hW_eq, hu_ker]
    rw [hf, zero_smul, sub_zero, hW_eq]
  let φXs : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y ↦ S.φ y (Xs y), S.contMDiff_φ_apply Xs.contMDiff⟩
  obtain ⟨gX, hgX⟩ := riemannianMetric_form_of_vectorField Xs
  obtain ⟨gφX, hgφX⟩ := riemannianMetric_form_of_vectorField φXs
  let s₁ : ComplexGeneralizedSection I M := ((0, η), (0, 0))
  let s₂ : ComplexGeneralizedSection I M := ((Xs, gX), (-φXs, -gφX))
  let sw := swappedStructure (ofAlmostContactMetric S)
  have hs₁_mem : ∀ y : M, s₁.evalAt y ∈ (sw.atPoint y).lPlus := fun y ↦ by
    rw [lPlus_def']
    refine Submodule.mem_sup_left (Submodule.mem_span_singleton.mpr ⟨1, ?_⟩)
    rw [one_smul]
    have hs₁_eval : s₁.evalAt y =
        (1 : ℂ) ⊗ₜ[ℝ] ((0 : TangentSpace I y), (SmoothForm.degreeOneEquiv η y).toLinearMap) := by
      rw [evalAt_def']
      simp only [s₁, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply,
        ContinuousLinearMap.toLinearMap_zero, Prod.mk_zero_zero, TensorProduct.tmul_zero, add_zero]
    rw [hs₁_eval]
    congr 1
    rw [swappedStructure_atPoint, linearSwapped_ePlus,
      ofAlmostContactMetric_toAlmostGeneralizedContactStructure, ofAlmostContact_atPoint,
      linearOfAlmostContact_eMinus]
    refine Prod.ext rfl (LinearMap.ext fun w ↦ ?_)
    dsimp only
    rw [← SmoothAlmostContactStructure.η_def, toSmoothAlmostContact_η,
      ContinuousLinearMap.coe_coe, SmoothForm.degreeOneEquiv_apply_apply_vec,
      SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
  have hs₂_mem : ∀ y : M, s₂.evalAt y ∈ (sw.atPoint y).lPlus := fun y ↦ by
    rw [lPlus_def']
    refine Submodule.mem_sup_right ((sw.atPoint y).mem_eigOneZero_iff_exists _ |>.mpr ?_)
    let v : TangentSpace I y × Module.Dual ℝ (TangentSpace I y) :=
      (Xs y, (SmoothForm.degreeOneEquiv gX y).toLinearMap)
    have hv_ker : v ∈ (sw.atPoint y).kerPair := by
      rw [(sw.atPoint y).mem_kerPair_iff]
      rw [swappedStructure_atPoint, linearSwapped_ePlus, linearSwapped_eMinus,
        ofAlmostContactMetric_toAlmostGeneralizedContactStructure, ofAlmostContact_atPoint,
        linearOfAlmostContact_ePlus, linearOfAlmostContact_eMinus,
        ← SmoothAlmostContactStructure.ξ_def, ← SmoothAlmostContactStructure.η_def,
        toSmoothAlmostContact_ξ, toSmoothAlmostContact_η]
      rw [generalizedPairing_apply, generalizedPairing_apply]
      refine ⟨?_, ?_⟩
      · dsimp only [v]
        rw [hηX, map_zero, add_zero]
      · dsimp only [v]
        rw [LinearMap.zero_apply, zero_add, ContinuousLinearMap.coe_coe,
          SmoothForm.degreeOneEquiv_apply_apply_vec, hgX, S.inner_ξ_right, hηX]
    refine ⟨v, hv_ker, ?_⟩
    have hsw_v : (sw.atPoint y) v =
        (φXs y, (SmoothForm.degreeOneEquiv gφX y).toLinearMap) := by
      rw [swappedStructure_atPoint, linearSwapped_apply,
        ofAlmostContactMetric_toAlmostGeneralizedContactStructure, ofAlmostContactMetric_metric,
        generalizedMetricOfRiemannian_atPoint, ofAlmostContact_atPoint, linearOfAlmostContact_apply,
        ← SmoothAlmostContactStructure.φ_def, toSmoothAlmostContact_φ]
      have hφ_dual : -((SmoothForm.degreeOneEquiv gX y).toLinearMap.comp (S.φ y)) =
          (SmoothForm.degreeOneEquiv gφX y).toLinearMap := LinearMap.ext fun w ↦ by
        simp only [LinearMap.neg_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
        rw [SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
          hgX, hgφX]
        change -⟪Xs y, S.φ y w⟫_ℝ = ⟪S.φ y (Xs y), w⟫_ℝ
        rw [← S.inner_φ_left]
      change riemannianGeneralizedMetric y
          (S.φ y (Xs y), -((SmoothForm.degreeOneEquiv gX y).toLinearMap.comp (S.φ y))) = _
      rw [hφ_dual]
      exact riemannianGeneralizedMetric_self_eq y (φXs y) _ fun w ↦ by
        rw [ContinuousLinearMap.coe_coe, SmoothForm.degreeOneEquiv_apply_apply_vec, hgφX]
    rw [hsw_v, evalAt_def']
    change (1 : ℂ) ⊗ₜ[ℝ] (Xs y, (SmoothForm.degreeOneEquiv gX y).toLinearMap) +
        Complex.I ⊗ₜ[ℝ] ((-φXs) y, (SmoothForm.degreeOneEquiv (-gφX) y).toLinearMap) =
      (1 : ℂ) ⊗ₜ[ℝ] v - Complex.I ⊗ₜ[ℝ] (φXs y, (SmoothForm.degreeOneEquiv gφX y).toLinearMap)
    rw [ContMDiffSection.coe_neg, Pi.neg_apply, map_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
      ContinuousLinearMap.toLinearMap_neg, ← Prod.neg_mk, TensorProduct.tmul_neg, ← sub_eq_add_neg]
  intro hLPlus
  rw [isLPlusClosed_def'] at hLPlus
  have hbr_mem := hLPlus hs₁_mem hs₂_mem x
  let br := complexCourantBracket s₁ s₂
  have hbr1_fst : (TauCeti.realPart _ (br.evalAt x)).1 = 0 := by
    have hre_pt : TauCeti.realPart _ (br.evalAt x) =
        (br.1.1 x, (SmoothForm.degreeOneEquiv br.1.2 x).toLinearMap) := by
      rw [evalAt_def']
      simp [TauCeti.realPart_tmul]
    rw [hre_pt]
    dsimp only [br]
    rw [complexCourantBracket_def']
    dsimp only
    rw [Prod.fst_sub, ContMDiffSection.coe_sub, Pi.sub_apply, courantBracket_fst,
      courantBracket_fst, LieAlgebroid.tangent_bracket_apply, LieAlgebroid.tangent_bracket_apply]
    change mlieBracket I (0 : Π y : M, TangentSpace I y) Xs x -
      mlieBracket I (0 : Π y : M, TangentSpace I y) (-φXs) x = 0
    simp [VectorField.mlieBracket_zero_left]
  have hbr2_fst : (TauCeti.imaginaryPart _ (br.evalAt x)).1 = 0 := by
    have him_pt : TauCeti.imaginaryPart _ (br.evalAt x) =
        (br.2.1 x, (SmoothForm.degreeOneEquiv br.2.2 x).toLinearMap) := by
      rw [evalAt_def']
      simp [TauCeti.imaginaryPart_tmul]
    rw [him_pt]
    dsimp only [br]
    rw [complexCourantBracket_def']
    dsimp only
    rw [Prod.fst_add, ContMDiffSection.coe_add, Pi.add_apply, courantBracket_fst,
      courantBracket_fst, LieAlgebroid.tangent_bracket_apply, LieAlgebroid.tangent_bracket_apply]
    change mlieBracket I (0 : Π y : M, TangentSpace I y) (-φXs) x +
      mlieBracket I (0 : Π y : M, TangentSpace I y) Xs x = 0
    simp [VectorField.mlieBracket_zero_left]
  have hzero := swapped_lPlus_zero_vec_apply_phi S x (br.evalAt x) hbr_mem hbr1_fst hbr2_fst u
  have hbr1_snd : (TauCeti.realPart _ (br.evalAt x)).2 (S.φ x u) =
      2 * ⟪u, u⟫_ℝ := by
    have hre_pt : TauCeti.realPart _ (br.evalAt x) =
        (br.1.1 x, (SmoothForm.degreeOneEquiv br.1.2 x).toLinearMap) := by
      rw [evalAt_def']
      simp [TauCeti.realPart_tmul]
    rw [hre_pt]
    change (SmoothForm.degreeOneEquiv br.1.2 x).toLinearMap (S.φ x u) = 2 * ⟪u, u⟫_ℝ
    rw [ContinuousLinearMap.coe_coe, SmoothForm.degreeOneEquiv_apply_apply_vec]
    have hcb : (courantBracket (0, η) (Xs, gX)).2 = -(mextDerivₗ I 1 η).interior Xs := by
      have hp : courantPairing ((0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯), η) (Xs, gX) =
          0 := by
        ext y
        rw [courantPairing_apply]
        change η.1 y ![Xs y] + gX.1 y ![0] = 0
        rw [SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η, hηX,
          (gX.1 y).map_coord_zero 0 rfl, add_zero]
      have hd : courantDiffLift (I := I) (0 : C^∞⟮I, M; ℝ⟯) = 0 := by
        rw [courantDiffLift_def, show SmoothForm.ofFunction (0 : C^∞⟮I, M; ℝ⟯) = 0 from by
          rw [← SmoothForm.ofFunctionLinearMap_apply, map_zero], map_zero]; rfl
      rw [courantBracket_def, hp, hd, smul_zero, sub_zero, dorfmanBracket_def]
      rw [twistedDorfmanBracket_snd, SmoothForm.lieDeriv_zero_field, zero_sub,
        SmoothForm.interior_zero, SmoothForm.interior_zero, add_zero]
    have hbr_snd : br.1.2 = (courantBracket (0, η) (Xs, gX)).2 := by
      change (courantBracket s₁.1 s₂.1 - courantBracket s₁.2 s₂.2).2 = _
      rw [show s₁.2 = (0 : GeneralizedTangentSection I M) from rfl, map_zero,
        LinearMap.zero_apply, sub_zero]
    rw [hbr_snd, hcb]
    change -((mextDerivₗ I 1 η).interior Xs).1 x ![S.φ x u] = 2 * ⟪u, u⟫_ℝ
    rw [SmoothForm.interior_apply, mextDerivₗ_apply]
    let YXs : Π y : M, TangentSpace I y := fun y ↦ S.φ y (Xs y)
    have hYXs_sm : ContMDiff I I.tangent ∞ (T% YXs) := S.contMDiff_φ_apply Xs.contMDiff
    have hm := SmoothForm.mextDeriv_apply_one (φ := η)
      ((Xs.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp))
      ((hYXs_sm.contMDiffAt (x := x)).mdifferentiableAt (by simp))
    have h2 := (S.isContactMetric_iff_twoDEta.mp hS) Xs.contMDiff hYXs_sm x
    have h3 : mextDeriv η.1 x ![Xs x, S.φ x (Xs x)] =
        2 * ⟪Xs x, S.φ x (S.φ x (Xs x))⟫_ℝ := by
      change mextDeriv η.1 x ![Xs x, YXs x] = 2 * ⟪Xs x, S.φ x (YXs x)⟫_ℝ
      rw [hm]
      simp only [η, SmoothAlmostContactStructure.etaSmoothForm_apply, toSmoothAlmostContact_η]
      rw [← S.twoDEta_def, h2, S.fundamentalForm_def]
    rw [hXs_x] at h3 ⊢
    rw [h3, S.φ_apply_φ, hu_ker, zero_smul, add_zero, inner_neg_right]
    ring
  rw [hbr1_snd] at hzero
  have hself : ⟪u, u⟫_ℝ = 0 := by linarith
  exact hu_ne (inner_self_eq_zero.mp hself)

/-- Any contact metric manifold of dimension `≥ 3` (Sasakian, k-contact, or strictly pseudoconvex
CR) has non-strong metric-twisted structure `(GΦ, GE₊, GE₋)` (`main.tex` line 85). -/
theorem ofAlmostContactMetric_swapped_not_isStrong [T2Space M] [Nonempty M]
    (hdim : 3 ≤ Module.finrank ℝ E) {S : AlmostContactMetricStructure I M}
    (hS : S.IsContactMetric) :
    ¬ (swappedStructure (ofAlmostContactMetric S)).IsStrong := fun hSt ↦
  ofAlmostContactMetric_swapped_not_isLPlusClosed hdim hS
    ((AlmostGeneralizedContactStructure.isStrong_iff _).mp hSt).1

/-- Concrete witness of `main.tex` line 85 on every odd sphere `S^{2n+1}` (`n ≥ 1`):
`ofAlmostContactMetric (stdSphereSasakianStructure n)` is normal and strong, yet its metric-twisted
structure `(GΦ, GE₊, GE₋)` is **not** strong. -/
theorem stdSphere_swapped_not_isStrong (n : ℕ) (hn : 1 ≤ n) :
    (ofAlmostContactMetric (stdSphereSasakianStructure n)
      ).toAlmostGeneralizedContactStructure.IsStrong ∧
      ¬ (swappedStructure (ofAlmostContactMetric (stdSphereSasakianStructure n))).IsStrong := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * n + 2))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact ⟨isStrong_ofAlmostContactMetric_stdSphere n,
    ofAlmostContactMetric_swapped_not_isStrong hdim (isContactMetric_stdSphereSasakianStructure n)⟩

end SwappedNonStrongObstruction

section Discrepancy2S3ProdS3

private def prodOfAlmostContactMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (S₁ : TauCeti.AlmostContactStructure V₁) (S₂ : TauCeti.AlmostContactStructure V₂) :
    (V₁ × V₂) →ₗ[ℝ] (V₁ × V₂) where
  toFun v := (-S₁.φ v.1 + S₂.η v.2 • S₁.ξ, -S₂.φ v.2 - S₁.η v.1 • S₂.ξ)
  map_add' u v := Prod.ext (by simp; module) (by simp; module)
  map_smul' c v := Prod.ext (by simp; module) (by simp; module)

private def linearProdOfAlmostContact {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (S₁ : TauCeti.AlmostContactStructure V₁) (S₂ : TauCeti.AlmostContactStructure V₂) :
    TauCeti.AlmostComplexStructure (V₁ × V₂) where
  toLinearMap := prodOfAlmostContactMap S₁ S₂
  square_neg := LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
      prodOfAlmostContactMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_neg, map_sub,
      map_smul, S₁.φ_ξ, S₂.φ_ξ, S₁.η_φ, S₂.η_φ, S₁.η_ξ, S₂.η_ξ, S₁.φ_apply_φ, S₂.φ_apply_φ,
      smul_zero, neg_zero, add_zero, zero_sub, sub_zero, smul_eq_mul, mul_one]
    exact Prod.ext (by simp) (by simp)

private theorem prodGeneralizedComplex_linearOfAlmostContact {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂]
    (S₁ : TauCeti.AlmostContactStructure V₁) (S₂ : TauCeti.AlmostContactStructure V₂) :
    (linearOfAlmostContact S₁).prodGeneralizedComplex (linearOfAlmostContact S₂) =
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex
        (linearProdOfAlmostContact S₁ S₂) := by
  let E := PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv V₁ V₂
  refine PaperLib.LinearGeneralizedComplexStructure.ext fun u ↦ E.injective ?_
  rw [LinearGeneralizedAlmostContact.prodDualEquiv_prodGeneralizedComplex,
    PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply]
  rcases u with ⟨⟨v₁, v₂⟩, α⟩
  have hsplit (x : V₁) (y : V₂) : α (x, y) = α (x, 0) + α (0, y) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have h00 : α ((0 : V₁), (0 : V₂)) = 0 := map_zero α
  simp only [linearOfAlmostContact_apply, linearOfAlmostContact_ePlus,
    linearOfAlmostContact_eMinus, generalizedPairing_apply, LinearMap.zero_apply, zero_add]
  refine Prod.ext (Prod.ext ?_ (LinearMap.ext fun w₁ ↦ ?_))
      (Prod.ext ?_ (LinearMap.ext fun w₂ ↦ ?_))
  · simp [E, PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply,
      linearProdOfAlmostContact, prodOfAlmostContactMap, h00]
    module
  · dsimp only [E]
    rw [PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply,
      PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply]
    simp only [Prod.snd_sub, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.smul_apply, smul_eq_mul, Prod.smul_snd,
      smul_zero, sub_zero, linearProdOfAlmostContact, prodOfAlmostContactMap, LinearMap.coe_mk,
      AddHom.coe_mk, map_zero, zero_smul, add_zero, neg_zero, zero_sub]
    rw [hsplit (-S₁.φ w₁) (-(S₁.η w₁ • S₂.ξ)),
      show ((-S₁.φ w₁, (0 : V₂)) : V₁ × V₂) = -(S₁.φ w₁, (0 : V₂)) from
        Prod.ext rfl neg_zero.symm,
      show (((0 : V₁), -(S₁.η w₁ • S₂.ξ)) : V₁ × V₂) = -(S₁.η w₁ • ((0 : V₁), S₂.ξ)) from
        Prod.ext (by simp) (by simp),
      map_neg, map_neg, map_smul, smul_eq_mul]
    ring
  · simp [E, PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply,
      linearProdOfAlmostContact, prodOfAlmostContactMap, h00]
    module
  · dsimp only [E]
    rw [PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply,
      PaperLib.LinearGeneralizedComplexStructure.prodDualEquiv_apply]
    simp only [Prod.snd_add, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.inr_apply, LinearMap.inl_apply, LinearMap.smul_apply, smul_eq_mul, Prod.smul_snd,
      smul_zero, add_zero, linearProdOfAlmostContact, prodOfAlmostContactMap, LinearMap.coe_mk,
      AddHom.coe_mk, map_zero, zero_smul, neg_zero, zero_add, sub_zero]
    rw [hsplit (S₂.η w₂ • S₁.ξ) (-S₂.φ w₂),
      show ((S₂.η w₂ • S₁.ξ, (0 : V₂)) : V₁ × V₂) = S₂.η w₂ • (S₁.ξ, (0 : V₂)) from
        Prod.ext rfl (smul_zero _).symm,
      show (((0 : V₁), -S₂.φ w₂) : V₁ × V₂) = -((0 : V₁), S₂.φ w₂) from
        Prod.ext neg_zero.symm rfl,
      map_smul, map_neg, smul_eq_mul]
    ring

/-- Extract the underlying smooth almost complex structure from any generalized complex structure
`𝓙` whose action on `(v, 0)` has vanishing cotangent part. -/
def smoothAlmostComplexOfGeneralized
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (𝓙 : PaperLib.AlmostGeneralizedComplexStructure I M)
    (J_pt : ∀ x : M, TauCeti.AlmostComplexStructure (TangentSpace I x))
    (hJ : ∀ (x : M) (v : TangentSpace I x), 𝓙.atPoint x (v, 0) = (-(J_pt x v), 0)) :
    TauCeti.SmoothAlmostComplexStructure I M where
  toEndomorphism :=
    { toFun x :=
        -(ContinuousLinearMap.fst ℝ (TangentSpace I x) (CotangentFiber I M x)).comp
          ((𝓙.atPoint x).toContinuousEndomorphism.comp
            (ContinuousLinearMap.inl ℝ (TangentSpace I x) (CotangentFiber I M x)))
      contMDiff_toFun := by
        rw [TauCeti.contMDiff_hom_bundle_iff]
        intro q
        let TI := I.prod 𝓘(ℝ, E)
        let Tot := TotalSpace E (TangentSpace I : M → Type _)
        have hproj : ContMDiffAt TI I ∞ (fun r : Tot ↦ r.proj) q := (contMDiff_proj _).contMDiffAt
        have h0 : ContMDiffAt TI (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
            (fun r : Tot ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := CotangentFiber I M)
              r.proj (0 : CotangentFiber I M r.proj)) q :=
          ((contMDiff_zeroSection ℝ (CotangentFiber I M)).contMDiffAt).comp q hproj
        have hin : ContMDiffAt TI (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
            (fun r : Tot ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ))
              (E := GeneralizedTangentFiber I M) r.proj (r.2, 0)) q :=
          (Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
            (E₂ := CotangentFiber I M)).mpr ⟨contMDiffAt_id, h0⟩
        have happ : ContMDiffAt TI (I.prod 𝓘(ℝ, E × (E →L[ℝ] ℝ))) ∞
            (fun r : Tot ↦ TotalSpace.mk' (E × (E →L[ℝ] ℝ))
              (E := GeneralizedTangentFiber I M) r.proj
              ((𝓙.atPoint r.proj).toContinuousEndomorphism (r.2, 0))) q :=
          ((𝓙.contMDiff_toEndomorphism q.proj).comp q hproj).clm_bundle_apply hin
        have hfst := ((Bundle.contMDiffAt_totalSpace_prod_iff (E₁ := TangentSpace I)
          (E₂ := CotangentFiber I M)).mp happ).1
        exact ((contMDiffAt_const (c := (-1 : ℝ))).smul_totalSpace hfst).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ TotalSpace.ext rfl (heq_of_eq (by simp))) }
  square_neg x := ContinuousLinearMap.ext fun v ↦ by
    have h_act (w : TangentSpace I x) : -(𝓙.atPoint x (w, 0)).1 = J_pt x w := by
      have hw := congrArg Prod.fst (hJ x w)
      dsimp only at hw
      rw [hw, neg_neg]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply]
    change -(𝓙.atPoint x (-(𝓙.atPoint x (v, 0)).1, 0)).1 = -v
    rw [h_act v, h_act (J_pt x v), (J_pt x).apply_apply]

/-- Smooth almost complex structure `J(S₁, S₂)` on `M₁ × M₂` induced by two smooth almost contact
structures `S₁` and `S₂`. -/
def prodOfAlmostContact
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    (S₁ : SmoothAlmostContactStructure I₁ M₁) (S₂ : SmoothAlmostContactStructure I₂ M₂) :
    TauCeti.SmoothAlmostComplexStructure (I₁.prod I₂) (M₁ × M₂) :=
  smoothAlmostComplexOfGeneralized
    ((ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂))
    (fun p ↦ (linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2) :
      TauCeti.AlmostComplexStructure (TangentSpace (I₁.prod I₂) p)))
    (fun p v ↦ by
      let v' : TangentSpace I₁ p.1 × TangentSpace I₂ p.2 := v
      have h1 :
          ((ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂)).atPoint p (v', 0) =
          PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex
            (linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2))
            (v', 0) := by
        rw [AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
          ofAlmostContact_atPoint, ofAlmostContact_atPoint,
          prodGeneralizedComplex_linearOfAlmostContact]
        rfl
      have h2 :
          PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex
              (linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2))
              (v', 0) =
            (-(linearProdOfAlmostContact (S₁.toAlmostContact p.1)
              (S₂.toAlmostContact p.2) v'), 0) := by
        rw [PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply]
        exact Prod.ext rfl (LinearMap.zero_comp _)
      exact h1.trans h2)

/-- On `M₁ × M₂`, `(ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂)` equals
`AlmostGeneralizedComplexStructure.ofAlmostComplex (prodOfAlmostContact S₁ S₂)`. -/
theorem prodGeneralizedComplex_ofAlmostContact
    {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] [T2Space M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
    (S₁ : SmoothAlmostContactStructure I₁ M₁) (S₂ : SmoothAlmostContactStructure I₂ M₂) :
    (ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂) =
      PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex (prodOfAlmostContact S₁ S₂) := by
  refine AlmostGeneralizedComplexStructure.ext_apply fun p u ↦ ?_
  let u' : (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) ×
      Module.Dual ℝ (TangentSpace I₁ p.1 × TangentSpace I₂ p.2) := u
  have h1 : ∀ (w : TangentSpace I₁ p.1 × TangentSpace I₂ p.2)
      (β : Module.Dual ℝ (TangentSpace I₁ p.1 × TangentSpace I₂ p.2)),
      ((ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂)).atPoint p (w, β) =
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex
        (linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2))
        (w, β) := fun w β ↦ by
    rw [AlmostGeneralizedContactStructure.atPoint_prodGeneralizedComplex,
      ofAlmostContact_atPoint, ofAlmostContact_atPoint,
      prodGeneralizedComplex_linearOfAlmostContact]
    rfl
  have hJ : ∀ v : TangentSpace (I₁.prod I₂) p,
      (prodOfAlmostContact S₁ S₂).almostComplexStructureAt p v =
        linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2) v := by
    intro v
    rw [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    let v' : TangentSpace I₁ p.1 × TangentSpace I₂ p.2 := v
    have hfst : (((ofAlmostContact S₁).prodGeneralizedComplex
        (ofAlmostContact S₂)).atPoint p (v', 0)).1 =
        -(linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2) v') := by
      have h := congrArg Prod.fst (h1 v' 0)
      rw [PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply] at h
      exact h
    change -((((ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂)).atPoint p
        (v', 0)).1) = _
    rw [hfst]; exact neg_neg _
  have h1' :
      ((ofAlmostContact S₁).prodGeneralizedComplex (ofAlmostContact S₂)).atPoint p u =
      (-(linearProdOfAlmostContact (S₁.toAlmostContact p.1) (S₂.toAlmostContact p.2) u'.1),
        u'.2.comp (linearProdOfAlmostContact (S₁.toAlmostContact p.1)
          (S₂.toAlmostContact p.2)).toLinearMap) := by
    rw [h1 u'.1 u'.2, PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply]
  have h2' :
      (PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex
          (prodOfAlmostContact S₁ S₂)).atPoint p u =
      (-((prodOfAlmostContact S₁ S₂).almostComplexStructureAt p u.1),
        u.2.comp ((prodOfAlmostContact S₁ S₂).almostComplexStructureAt p).toLinearMap) := by
    rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_ofAlmostComplex,
      PaperLib.LinearGeneralizedComplexStructure.ofAlmostComplex_apply]
  rw [h1', h2']
  refine Prod.ext (congrArg Neg.neg (hJ u.1).symm) (LinearMap.ext fun w ↦ ?_)
  exact congrArg u.2 (hJ w).symm

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem subsingleton_deRham_compl_prod (v : S3) :
    Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3))
      (⟨{v}ᶜ ×ˢ Set.univ, isOpen_compl_singleton.prod isOpen_univ⟩ :
        TopologicalSpace.Opens (S3 × S3)) 2) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let U : TopologicalSpace.Opens (S3 × S3) :=
    ⟨{v}ᶜ ×ˢ Set.univ, isOpen_compl_singleton.prod isOpen_univ⟩
  let Φ : U ≃ₘ⟮(𝓡 3).prod (𝓡 3), (𝓡 3).prod (𝓡 3)⟯ (EuclideanSpace ℝ (Fin 3) × S3) :=
    { toFun := fun p ↦ (TauCeti.stereographicDiffeomorph v ⟨p.1.1, p.2.1⟩, p.1.2)
      invFun := fun q ↦
        ⟨((TauCeti.stereographicDiffeomorph v).symm q.1, q.2),
          ⟨((TauCeti.stereographicDiffeomorph v).symm q.1).2, trivial⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val ((TauCeti.stereographicDiffeomorph v).left_inv ⟨p.1.1, p.2.1⟩))
        rfl)
      right_inv := fun q ↦ Prod.ext
        ((TauCeti.stereographicDiffeomorph v).right_inv q.1) rfl
      contMDiff_toFun := by
        have hsub : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
            (fun p : U ↦ (⟨p.1.1, p.2.1⟩ :
              (⟨{v}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens S3))) :=
          (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp
            (contMDiff_fst.comp contMDiff_subtype_val)
        exact ((TauCeti.stereographicDiffeomorph v).contMDiff.comp hsub).prodMk
          (contMDiff_snd.comp contMDiff_subtype_val)
      contMDiff_invFun := by
        refine (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).mp ?_
        have h1 : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞
            (fun q : EuclideanSpace ℝ (Fin 3) × S3 ↦
              (((TauCeti.stereographicDiffeomorph v).symm q.1 :
                (⟨{v}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens S3)) : S3)) :=
          contMDiff_subtype_val.comp
            ((TauCeti.stereographicDiffeomorph v).symm.contMDiff.comp contMDiff_fst)
        exact h1.prodMk contMDiff_snd }
  let f : EuclideanSpace ℝ (Fin 3) × S3 → S3 := Prod.snd
  let g : S3 → EuclideanSpace ℝ (Fin 3) × S3 := fun z ↦ (0, z)
  let F : (EuclideanSpace ℝ (Fin 3) × S3) × Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) × S3 :=
    fun p ↦ ((p.2 : ℝ) • p.1.1, p.1.2)
  let G : S3 × Set.Icc (0 : ℝ) 1 → S3 := fun q ↦ q.1
  have hf : ContMDiff ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ f := contMDiff_snd
  have hg : ContMDiff (𝓡 3) ((𝓡 3).prod (𝓡 3)) ∞ g := contMDiff_const.prodMk contMDiff_id
  have hF : ContMDiff (((𝓡 3).prod (𝓡 3)).prod (𝓡∂ 1)) ((𝓡 3).prod (𝓡 3)) ∞ F := by
    have ht : ContMDiff (((𝓡 3).prod (𝓡 3)).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun p : (EuclideanSpace ℝ (Fin 3) × S3) × Set.Icc (0 : ℝ) 1 ↦ (p.2 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_snd
    have hx : ContMDiff (((𝓡 3).prod (𝓡 3)).prod (𝓡∂ 1)) (𝓡 3) ∞
        (fun p : (EuclideanSpace ℝ (Fin 3) × S3) × Set.Icc (0 : ℝ) 1 ↦ p.1.1) :=
      contMDiff_fst.comp contMDiff_fst
    exact (ht.smul hx).prodMk (contMDiff_snd.comp contMDiff_fst)
  have hG : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) (𝓡 3) ∞ G := contMDiff_fst
  let e1 := TauCeti.deRhamCohomology.equivOfDiffeomorph Φ 2
  let e2 := TauCeti.deRhamCohomology.equivOfHomotopy hf hg hF
    (fun p ↦ Prod.ext (by simp [F, g]) rfl)
    (fun p ↦ Prod.ext (by simp [F]) rfl)
    hG (fun _ ↦ rfl) (fun _ ↦ rfl) 2
  have hS3 : Subsingleton (TauCeti.deRhamCohomology (𝓡 3) S3 2) :=
    TauCeti.subsingleton_deRhamCohomology_sphere (by decide) (by decide)
  exact (e2.trans e1).symm.toEquiv.subsingleton

/-- Second de Rham cohomology `H²_dR(S³ × S³)` vanishes (`Subsingleton`). -/
theorem subsingleton_deRhamCohomology_two_sphere3_prod_sphere3 :
    Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) := by
  change Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3)) (S3 × S3) 2)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let v0 : S3 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  let U : TopologicalSpace.Opens (S3 × S3) :=
    ⟨{v0}ᶜ ×ˢ Set.univ, isOpen_compl_singleton.prod isOpen_univ⟩
  let V : TopologicalSpace.Opens (S3 × S3) :=
    ⟨{-v0}ᶜ ×ˢ Set.univ, isOpen_compl_singleton.prod isOpen_univ⟩
  have hUV : U ⊔ V = ⊤ := by
    ext p
    simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top,
      Set.mem_union, Set.mem_univ, iff_true]
    have hsup := TauCeti.compl_singleton_sup_compl_singleton_neg_eq_top v0
    have hp : p.1 ∈ (⟨{v0}ᶜ, isOpen_compl_singleton⟩ ⊔
        ⟨{-v0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens S3) := by
      rw [hsup]; trivial
    rcases hp with hp | hp
    · exact Or.inl ⟨hp, trivial⟩
    · exact Or.inr ⟨hp, trivial⟩
  have hU : Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3)) U 2) :=
    subsingleton_deRham_compl_prod v0
  have hV : Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3)) V 2) :=
    subsingleton_deRham_compl_prod (-v0)
  let O3 : Set (EuclideanSpace ℝ (Fin 3)) := Set.univ \ {0}
  have hrank : 2 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have hf := Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 3))
    rw [finrank_euclideanSpace_fin] at hf
    have hf' : (3 : Cardinal) = Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simpa using hf
    rw [← hf']
    norm_num
  have hsc_O3 : SimplyConnectedSpace O3 :=
    (StarConvex.isSimplyConnected_sdiff_singleton hrank (starConvex_univ 0) zero_lt_one
      (Set.subset_univ _)).simplyConnectedSpace
  have hsc_S3 : SimplyConnectedSpace S3 :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (by decide : 2 ≤ 3)
  have hsc_prod : SimplyConnectedSpace (O3 × S3) := inferInstance
  let hPunc := (TauCeti.stereographicPuncturedDiffeomorph (n := 3) v0).toHomeomorph
  let he_UV : (U ⊓ V : TopologicalSpace.Opens (S3 × S3)) ≃ₜ (O3 × S3) :=
    { toFun := fun p ↦
        (⟨(hPunc ⟨p.1.1, p.2.1.1, p.2.2.1⟩).1, Set.mem_univ _,
          (hPunc ⟨p.1.1, p.2.1.1, p.2.2.1⟩).2⟩, p.1.2)
      invFun := fun q ↦
        ⟨((hPunc.symm ⟨q.1.1, q.1.2.2⟩ :
            (⟨{v0}ᶜ ∩ {-v0}ᶜ,
              isOpen_compl_singleton.inter isOpen_compl_singleton⟩ :
              TopologicalSpace.Opens S3)).1, q.2),
          ⟨((hPunc.symm ⟨q.1.1, q.1.2.2⟩).2).1, trivial⟩,
          ⟨((hPunc.symm ⟨q.1.1, q.1.2.2⟩).2).2, trivial⟩⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext
        (congrArg Subtype.val (hPunc.symm_apply_apply ⟨p.1.1, p.2.1.1, p.2.2.1⟩)) rfl)
      right_inv := fun q ↦ Prod.ext (Subtype.ext (by
        dsimp only
        exact congrArg Subtype.val (hPunc.apply_symm_apply ⟨q.1.1, q.1.2.2⟩))) rfl
      continuous_toFun := by
        have hp : Continuous (fun p : (U ⊓ V : TopologicalSpace.Opens (S3 × S3)) ↦
            (⟨p.1.1, p.2.1.1, p.2.2.1⟩ :
              (⟨{v0}ᶜ ∩ {-v0}ᶜ,
                isOpen_compl_singleton.inter isOpen_compl_singleton⟩ :
                TopologicalSpace.Opens S3))) :=
          (continuous_fst.comp continuous_subtype_val).subtype_mk _
        have h1 := hPunc.continuous.comp hp
        exact (Continuous.subtype_mk (continuous_subtype_val.comp h1) _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := by
        have hq : Continuous (fun q : O3 × S3 ↦
            (⟨q.1.1, q.1.2.2⟩ :
              (⟨{0}ᶜ, isOpen_compl_singleton⟩ :
                TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))))) :=
          (continuous_subtype_val.comp continuous_fst).subtype_mk _
        have h1 := hPunc.symm.continuous.comp hq
        exact ((continuous_subtype_val.comp h1).prodMk continuous_snd).subtype_mk _ }
  have hsc_UV : SimplyConnectedSpace (U ⊓ V : TopologicalSpace.Opens (S3 × S3)) :=
    he_UV.toHomotopyEquiv.simplyConnectedSpace
  have h1 : Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3))
      (U ⊓ V : TopologicalSpace.Opens (S3 × S3)) 1) :=
    TauCeti.subsingleton_deRhamCohomology_one_of_simplyConnectedSpace
      (U ⊓ V : TopologicalSpace.Opens (S3 × S3)) ((𝓡 3).prod (𝓡 3))
  have hsurj := TauCeti.deRhamCohomology.mayerVietorisδ_surjective hU hV (k := 1)
  have hsup_sub : Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3))
      (U ⊔ V : TopologicalSpace.Opens (S3 × S3)) 2) := hsurj.subsingleton
  exact @Equiv.subsingleton _ _ (TauCeti.deRhamCohomology.equivOfDiffeomorph
    (Diffeomorph.ofTop (I := (𝓡 3).prod (𝓡 3)) (U ⊔ V) hUV) 2).toEquiv hsup_sub

/-- No generalized Kähler pair `(ofAlmostComplex J, 𝓙₂)` exists on `S³ × S³`, for *any*
smooth almost complex structure `J` and *any* second generalized complex structure `𝓙₂`. -/
theorem s3_prod_s3_not_exists_isGeneralizedKahler_ofAlmostComplex
    (J : TauCeti.SmoothAlmostComplexStructure ((𝓡 3).prod (𝓡 3))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure ((𝓡 3).prod (𝓡 3))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsGeneralizedKahler (PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex J) 𝓙₂ := by
  intro hGK
  obtain ⟨symp, hsymp_c, hsymp_t⟩ :=
    exists_isClosed_tames_of_isGeneralizedKahler_ofAlmostComplex hGK
  have hsymp : symp.IsSymplectic := ⟨hsymp_c, hsymp_t.isNondegenerate⟩
  have hne : Nonempty (S3 × S3) :=
    ⟨(⟨EuclideanSpace.single 0 (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩,
      ⟨EuclideanSpace.single 0 (1 : ℝ), by
        rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩)⟩
  have hsub : Subsingleton (TauCeti.deRhamCohomology ((𝓡 3).prod (𝓡 3)) (S3 × S3) 2) :=
    subsingleton_deRhamCohomology_two_sphere3_prod_sphere3
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) = 2 * 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  exact TauCeti.not_exists_isSymplectic_of_subsingleton_deRhamCohomology_two hdim (by decide)
    ⟨symp, hsymp⟩

/-- **Source Discrepancy 2 (refuting `[T1]` / `main.tex` lines 291--296)**:
Let `G_sas := ofAlmostContactMetric (stdSphereSasakianStructure 1)` on `S³`.
Then `stdSphereSasakianStructure 1` is classically Sasakian, `G_sas` is generalized Sasakian with
vanishing canonical Poisson structure (`canonicalSharp = 0`), yet on `S³ × S³` there is **no**
generalized Kähler structure `(𝓙₁.bFieldTransform B, 𝓙₂)` for *any* closed `2`-form `B` and
*any* second generalized complex structure `𝓙₂`, where `𝓙₁ = G_sas × G_sas`. -/
theorem s3_prod_s3_not_isGeneralizedKahler :
    let G_sas := ofAlmostContactMetric (stdSphereSasakianStructure 1)
    (stdSphereSasakianStructure 1).IsSasakian ∧
      G_sas.IsGeneralizedSasakian ∧
      (∀ x, canonicalSharp G_sas.toAlmostGeneralizedContactStructure x = 0) ∧
      ∀ (B : SmoothTwoForm ((𝓡 3).prod (𝓡 3))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
        B.IsClosed →
        ∀ (𝓙₂ : PaperLib.AlmostGeneralizedComplexStructure ((𝓡 3).prod (𝓡 3))
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
          ¬ IsGeneralizedKahler
              ((G_sas.toAlmostGeneralizedContactStructure.prodGeneralizedComplex
                G_sas.toAlmostGeneralizedContactStructure).bFieldTransform B)
              𝓙₂ := by
  intro G_sas
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * 1 + 2))) 1) :=
    (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hdim : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * 1 + 1))) := by
    rw [finrank_euclideanSpace_fin]
  refine ⟨isSasakian_stdSphereSasakianStructure 1,
    isGeneralizedSasakian_of_isSasakian hdim (isSasakian_stdSphereSasakianStructure 1),
    fun x ↦ ?_, fun B hB 𝓙₂ hGK ↦ ?_⟩
  · rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure]
    exact canonicalSharp_ofAlmostContact_eq_zero _ x
  · have hBm : (-B).IsClosed := by
      rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero, map_neg,
        (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero B).mp hB, neg_zero]
    have hGK0 := hGK.bFieldTransform hBm
    have hcancel :
        ((G_sas.toAlmostGeneralizedContactStructure.prodGeneralizedComplex
          G_sas.toAlmostGeneralizedContactStructure).bFieldTransform B).bFieldTransform (-B) =
        G_sas.toAlmostGeneralizedContactStructure.prodGeneralizedComplex
          G_sas.toAlmostGeneralizedContactStructure := by
      refine PaperLib.AlmostGeneralizedComplexStructure.ext_apply fun p u ↦ ?_
      have hnegB : (-B).bilinFormAt p = -B.bilinFormAt p :=
        LinearMap.ext₂ fun a b ↦ by simp [SmoothForm.bilinFormAt_apply]
      have hinv1 (w) : linearBFieldGauge (-B.bilinFormAt p)
          (linearBFieldGauge (B.bilinFormAt p) w) = w := by simp
      rw [PaperLib.AlmostGeneralizedComplexStructure.atPoint_bFieldTransform,
        PaperLib.AlmostGeneralizedComplexStructure.atPoint_bFieldTransform,
        PaperLib.LinearGeneralizedComplexStructure.bFieldTransform_apply,
        PaperLib.LinearGeneralizedComplexStructure.bFieldTransform_apply]
      simp only [hnegB, neg_neg]
      rw [hinv1, hinv1]
    rw [hcancel] at hGK0
    have hGeq :
        G_sas.toAlmostGeneralizedContactStructure.prodGeneralizedComplex
          G_sas.toAlmostGeneralizedContactStructure =
        PaperLib.AlmostGeneralizedComplexStructure.ofAlmostComplex
          (prodOfAlmostContact (toSmoothAlmostContact (stdSphereSasakianStructure 1))
            (toSmoothAlmostContact (stdSphereSasakianStructure 1))) := by
      change (ofAlmostContactMetric (stdSphereSasakianStructure 1)
          ).toAlmostGeneralizedContactStructure.prodGeneralizedComplex
          (ofAlmostContactMetric (stdSphereSasakianStructure 1)
            ).toAlmostGeneralizedContactStructure = _
      rw [ofAlmostContactMetric_toAlmostGeneralizedContactStructure]
      exact prodGeneralizedComplex_ofAlmostContact _ _
    rw [hGeq] at hGK0
    exact s3_prod_s3_not_exists_isGeneralizedKahler_ofAlmostComplex _ _ hGK0

end Discrepancy2S3ProdS3

end Papers.arxiv_2408_13835
