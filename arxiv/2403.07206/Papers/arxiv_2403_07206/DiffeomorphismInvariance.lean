module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.EmbeddingProperties
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import TauCeti.Analysis.Distribution.SmulLeft
public import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
public import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Order.Filter.FilterProduct
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Section 5, Theorem 5.2(vi): Diffeomorphism Invariance of the Embedding

This module formalizes Section 5, Theorem 5.2(vi) ("Properties of the Embedding") of Todor D.
Todorov, *Non-Standard Version of Egorov
Algebra of Generalized Functions* (`arXiv:2403.07206v1`):

- Smooth multiplication of test functions on open domains (`smulLeftOnCLM`), used both here for
  Jacobian factors $|\det D\theta|$ and in `ExamplesAndMultiplication.lean` for Corollary 5.4(iv).
- Change of variables under a canonical Mathlib $C^\infty$ diffeomorphism
  $\theta : X \simeq_{\mathrm{diff}} Y$ (`Diffeomorph 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) X Y ∞`)
  between open subsets $X, Y \subseteq \mathbb{R}^d$, proving
  $\theta_*(\iota_X(T)) \cong \iota_Y(T(\theta))$ (`weaklyEqual_diffeoPushforward_distEmbedding`).
- Joint non-vacuity witness (`exists_nonvacuous_diffeoPushforward_distEmbedding`) verifying all
  hypotheses of Theorem 5.2(vi) simultaneously on a non-identity translation diffeomorphism and the
  Dirac delta distribution.
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Manifold Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Smooth Multiplication on Open Domains for Test Functions -/

private def smulOnTestFun {Ω : Opens (EucSpace d)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EucSpace d → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, F)) : 𝓓(Ω, F) :=
  ⟨fun x ↦ g x • φ x,
    by
      rcases TestFunction.exists_coe_eq_smul_of_contDiffOn hg φ with ⟨ψ, hψ⟩
      simpa only [← hψ] using ψ.contDiff,
    φ.hasCompactSupport.smul_left,
    (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩

/-- Multiplication of test functions on $\Omega$ by a real-valued function $g$ that is smooth on
$\Omega$, as a continuous linear map $\mathcal{D}(\Omega, F) \toL[\mathbb{R}]
\mathcal{D}(\Omega, F)$. -/
def smulLeftOnCLM {Ω : Opens (EucSpace d)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EucSpace d → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) : 𝓓(Ω, F) →L[ℝ] 𝓓(Ω, F) :=
  TestFunction.limitCLM ℝ (smulOnTestFun hg)
    (fun K hK ↦
      let χ := Classical.choose
        (TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) K.isCompact hK)
      let ψ := Classical.choose (TestFunction.exists_coe_eq_smul_of_contDiffOn hg χ)
      (TestFunction.ofSupportedInCLM ℝ hK).comp
        (ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.lsmul ℝ ℝ).flip ψ.contDiff))
    (fun K hK φ ↦ by
      let χ := Classical.choose
        (TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) K.isCompact hK)
      have hχ : ∀ᶠ x in 𝓝ˢ (K : Set (EucSpace d)), χ x = 1 :=
        (Classical.choose_spec
          (TestFunction.exists_eventually_eq_one (n := (⊤ : ℕ∞)) K.isCompact hK)).1
      let ψ := Classical.choose (TestFunction.exists_coe_eq_smul_of_contDiffOn hg χ)
      have hψ : ⇑ψ = fun x ↦ g x • χ x :=
        Classical.choose_spec (TestFunction.exists_coe_eq_smul_of_contDiffOn hg χ)
      ext x
      change g x • φ x = ψ x • φ x
      by_cases hxK : x ∈ (K : Set (EucSpace d))
      · have hχx : χ x = 1 := hχ.self_of_nhdsSet x hxK
        rw [congr_fun hψ x, hχx, smul_eq_mul, mul_one]
      · have hφx : (φ : EucSpace d → F) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hxK (φ.tsupport_subset h)
        simp [hφx])

@[simp]
theorem smulLeftOnCLM_apply {Ω : Opens (EucSpace d)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : EucSpace d → ℝ}
    (hg : ContDiffOn ℝ ∞ g Ω) (φ : 𝓓(Ω, F)) (x : EucSpace d) :
    smulLeftOnCLM hg φ x = g x • φ x := by
  rw [smulLeftOnCLM, TestFunction.limitCLM_apply]; rfl

/-! ### Section 5, Theorem 5.2(vi): Canonical Diffeomorphisms Between Open Subsets -/

/-- Canonical extension by zero outside $X$ of a $C^\infty$ diffeomorphism
$\theta : X \simeq_{\mathrm{diff}} Y$ between open subsets $X, Y \subseteq \mathbb{R}^d$. -/
def diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) : EucSpace d → EucSpace d :=
  Function.extend Subtype.val (fun x : X ↦ (θ x).1) 0

theorem diffeoExtend_def {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    diffeoExtend θ = Function.extend Subtype.val (fun x : X ↦ (θ x).1) 0 := by rfl

theorem diffeoExtend_apply_of_mem {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) {x : EucSpace d} (hx : x ∈ X) :
    diffeoExtend θ x = (θ ⟨x, hx⟩).1 :=
  Subtype.val_injective.extend_apply (fun x : X ↦ (θ x).1) 0 ⟨x, hx⟩

theorem mapsTo_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    Set.MapsTo (diffeoExtend θ) X Y := fun x hx ↦ by
  rw [diffeoExtend_apply_of_mem θ hx]; exact (θ ⟨x, hx⟩).2

theorem injOn_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    Set.InjOn (diffeoExtend θ) X := fun x₁ hx₁ x₂ hx₂ h ↦ by
  rw [diffeoExtend_apply_of_mem θ hx₁, diffeoExtend_apply_of_mem θ hx₂] at h
  exact congr_arg Subtype.val (θ.injective (Subtype.ext h))

theorem image_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    diffeoExtend θ '' (X : Set (EucSpace d)) = (Y : Set (EucSpace d)) := by
  ext y
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact mapsTo_diffeoExtend θ hx, fun hy ↦ ?_⟩
  refine ⟨(θ.symm ⟨y, hy⟩).1, (θ.symm ⟨y, hy⟩).2, ?_⟩
  rw [diffeoExtend_apply_of_mem θ (θ.symm ⟨y, hy⟩).2]
  exact congr_arg Subtype.val (θ.apply_symm_apply ⟨y, hy⟩)

theorem left_inv_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) {x : EucSpace d} (hx : x ∈ X) :
    diffeoExtend θ.symm (diffeoExtend θ x) = x := by
  rw [diffeoExtend_apply_of_mem θ hx, diffeoExtend_apply_of_mem θ.symm (θ ⟨x, hx⟩).2]
  exact congr_arg Subtype.val (θ.symm_apply_apply ⟨x, hx⟩)

theorem right_inv_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) {y : EucSpace d} (hy : y ∈ Y) :
    diffeoExtend θ (diffeoExtend θ.symm y) = y :=
  left_inv_diffeoExtend θ.symm hy

theorem contDiffOn_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    ContDiffOn ℝ ∞ (diffeoExtend θ) X := fun x hx ↦ by
  have hθ_at : ContMDiffAt 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) ∞
      (fun u : X ↦ (θ u).1) ⟨x, hx⟩ :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff Y θ ⟨x, hx⟩).mpr θ.contMDiffAt
  have hext : ContMDiffAt 𝓘(ℝ, EucSpace d) 𝓘(ℝ, EucSpace d) ∞ (diffeoExtend θ) x :=
    hθ_at.extend_subtypeVal 0
  exact (contMDiffAt_iff_contDiffAt.mp hext).contDiffWithinAt

theorem preimage_inter_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {K : Set (EucSpace d)} (hKY : K ⊆ Y) :
    (X : Set (EucSpace d)) ∩ diffeoExtend θ ⁻¹' K = diffeoExtend θ.symm '' K := by
  ext x
  refine ⟨fun ⟨hx, hxK⟩ ↦ ⟨diffeoExtend θ x, hxK, left_inv_diffeoExtend θ hx⟩, ?_⟩
  rintro ⟨y, hyK, rfl⟩
  exact ⟨mapsTo_diffeoExtend θ.symm (hKY hyK), by simpa [right_inv_diffeoExtend θ (hKY hyK)]⟩

theorem isCompact_inter_preimage_diffeoExtend {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    (K : Set (EucSpace d)) (hK : IsCompact K) (hKY : K ⊆ Y) :
    IsCompact ((X : Set (EucSpace d)) ∩ diffeoExtend θ ⁻¹' K) := by
  rw [preimage_inter_diffeoExtend θ hKY]
  exact hK.image_of_continuousOn ((contDiffOn_diffeoExtend θ.symm).continuousOn.mono hKY)

theorem fderiv_diffeoExtend_comp {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) {x : EucSpace d} (hx : x ∈ X) :
    (fderiv ℝ (diffeoExtend θ.symm) (diffeoExtend θ x)).comp (fderiv ℝ (diffeoExtend θ) x) =
      ContinuousLinearMap.id ℝ (EucSpace d) := by
  have hd_to : DifferentiableAt ℝ (diffeoExtend θ) x :=
    ((contDiffOn_diffeoExtend θ).contDiffAt (X.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_inv : DifferentiableAt ℝ (diffeoExtend θ.symm) (diffeoExtend θ x) :=
    ((contDiffOn_diffeoExtend θ.symm).contDiffAt
      (Y.isOpen.mem_nhds (mapsTo_diffeoExtend θ hx))).differentiableAt (by simp)
  have hloc : (diffeoExtend θ.symm ∘ diffeoExtend θ) =ᶠ[𝓝 x] id := by
    filter_upwards [X.isOpen.mem_nhds hx] with z hz; exact left_inv_diffeoExtend θ hz
  rw [← fderiv_comp x hd_inv hd_to, hloc.fderiv_eq, fderiv_id]

theorem det_fderiv_diffeoExtend_ne_zero {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) {x : EucSpace d} (hx : x ∈ X) :
    (fderiv ℝ (diffeoExtend θ) x).det ≠ 0 := by
  intro hzero
  have hcomp := congr_arg ContinuousLinearMap.det (fderiv_diffeoExtend_comp θ hx)
  change LinearMap.det
      ((fderiv ℝ (diffeoExtend θ.symm) (diffeoExtend θ x) : EucSpace d →ₗ[ℝ] EucSpace d).comp
        (fderiv ℝ (diffeoExtend θ) x : EucSpace d →ₗ[ℝ] EucSpace d)) =
    LinearMap.det (LinearMap.id : EucSpace d →ₗ[ℝ] EucSpace d) at hcomp
  rw [LinearMap.det_comp, LinearMap.det_id] at hcomp
  change (fderiv ℝ (diffeoExtend θ.symm) (diffeoExtend θ x)).det *
      (fderiv ℝ (diffeoExtend θ) x).det = 1 at hcomp
  rw [hzero, mul_zero] at hcomp
  exact zero_ne_one hcomp

private theorem contDiffAt_abs_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (fun s : ℝ ↦ |s|) t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · refine contDiffAt_id.neg.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs; exact abs_of_neg hs
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs; exact abs_of_pos hs

/-- The Jacobian determinant $x \mapsto |\det D\theta(x)|$ of a diffeomorphism
$\theta : X \simeq_{\mathrm{diff}} Y$. -/
def diffeoJacDet {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (x : EucSpace d) : ℝ :=
  |(fderiv ℝ (diffeoExtend θ) x).det|

theorem contDiffOn_diffeoJacDet {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    ContDiffOn ℝ ∞ (diffeoJacDet θ) X := by
  have hfderiv : ContDiffOn ℝ ∞ (fderiv ℝ (diffeoExtend θ)) X :=
    (contDiffOn_diffeoExtend θ).fderiv_of_isOpen X.isOpen (by simp)
  have hdet : ContDiffOn ℝ ∞ (fun x ↦ (fderiv ℝ (diffeoExtend θ) x).det) X :=
    (ContinuousLinearMap.contDiff_det (𝕜 := ℝ) (E := EucSpace d) (r := ∞)).comp_contDiffOn hfderiv
  intro x hx
  exact ((contDiffAt_abs_of_ne_zero (det_fderiv_diffeoExtend_ne_zero θ hx)).comp x
    (hdet.contDiffAt (X.isOpen.mem_nhds hx))).contDiffWithinAt

/-- Composition of test functions $\varphi \in \mathcal{D}(Y, F)$ with $\theta : X \to Y$, extended
by zero outside $X$, as a continuous linear map $\mathcal{D}(Y, F) \toL[\mathbb{R}]
\mathcal{D}(X, F)$. -/
def compDiffeoTestCLM {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] : 𝓓(Y, F) →L[ℝ] 𝓓(X, F) :=
  let e : F ≃L[ℝ] (EucSpace d [⋀^Fin 0]→L[ℝ] F) :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (EucSpace d) F (Fin 0)).toContinuousLinearEquiv
  (TestFunction.postcompCLM (𝕜 := ℝ) e.symm.toContinuousLinearMap).comp
    ((TestFunction.pullbackCLM (diffeoExtend θ) (contDiffOn_diffeoExtend θ)
      (isCompact_inter_preimage_diffeoExtend θ)).comp
      (TestFunction.postcompCLM (𝕜 := ℝ) e.toContinuousLinearMap))

theorem compDiffeoTestCLM_apply_of_mem {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓓(Y, F)) {x : EucSpace d} (hx : x ∈ X) :
    compDiffeoTestCLM θ φ x = φ (diffeoExtend θ x) := by
  dsimp [compDiffeoTestCLM]
  rw [TestFunction.pullbackCLM_apply_of_mem _ hx]
  rfl

theorem compDiffeoTestCLM_apply_of_notMem {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓓(Y, F)) {x : EucSpace d} (hx : x ∉ X) :
    compDiffeoTestCLM θ φ x = 0 := by
  dsimp [compDiffeoTestCLM]
  rw [TestFunction.pullbackCLM_apply_of_notMem _ hx, map_zero]

/-- Pullback of test functions $\varphi \in \mathcal{D}(Y, F)$ under $\theta \in
\mathrm{Diff}(X, Y)$ weighted by the Jacobian $|\det D\theta(x)|$:
$(\theta^* \varphi)(x) = |\det D\theta(x)| \cdot \varphi(\theta(x))$ on $X$ and $0$ outside $X$. -/
def diffeoPullbackTestCLM {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] : 𝓓(Y, F) →L[ℝ] 𝓓(X, F) :=
  (smulLeftOnCLM (contDiffOn_diffeoJacDet θ)).comp (compDiffeoTestCLM θ)

theorem diffeoPullbackTestCLM_apply_of_mem {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓓(Y, F)) {x : EucSpace d} (hx : x ∈ X) :
    diffeoPullbackTestCLM θ φ x = |(fderiv ℝ (diffeoExtend θ) x).det| • φ (diffeoExtend θ x) := by
  rw [diffeoPullbackTestCLM, ContinuousLinearMap.comp_apply, smulLeftOnCLM_apply,
    compDiffeoTestCLM_apply_of_mem θ φ hx, diffeoJacDet]

theorem diffeoPullbackTestCLM_apply_of_notMem {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : 𝓓(Y, F)) {x : EucSpace d} (hx : x ∉ X) :
    diffeoPullbackTestCLM θ φ x = 0 := by
  rw [diffeoPullbackTestCLM, ContinuousLinearMap.comp_apply, smulLeftOnCLM_apply,
    compDiffeoTestCLM_apply_of_notMem θ φ hx, smul_zero]

theorem postcompCLM_diffeoPullbackTestCLM {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (φ : 𝓓(Y, F)) :
    TestFunction.postcompCLM (𝕜 := ℝ) L (diffeoPullbackTestCLM θ φ) =
      diffeoPullbackTestCLM θ (TestFunction.postcompCLM (𝕜 := ℝ) L φ) := by
  ext x; by_cases hx : x ∈ X
  · change L (diffeoPullbackTestCLM θ φ x) = _
    rw [diffeoPullbackTestCLM_apply_of_mem θ φ hx,
      diffeoPullbackTestCLM_apply_of_mem θ _ hx, L.map_smul]; rfl
  · change L (diffeoPullbackTestCLM θ φ x) = _
    rw [diffeoPullbackTestCLM_apply_of_notMem θ φ hx,
      diffeoPullbackTestCLM_apply_of_notMem θ _ hx, L.map_zero]

/-- Change of variables $T(\theta) \in \mathcal{D}'(Y, \mathbb{C})$ of a distribution
$T \in \mathcal{D}'(X, \mathbb{C})$ under a diffeomorphism $\theta : X \simeq_{\mathrm{diff}} Y$,
defined by $\langle T(\theta), \varphi \rangle =
\langle T(x), |\det D\theta(x)|\,\varphi(\theta(x)) \rangle$. -/
def diffeoPushforwardDist {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (T : 𝓓'(X, ℂ)) : 𝓓'(Y, ℂ) :=
  T.comp (diffeoPullbackTestCLM θ)

@[simp]
theorem diffeoPushforwardDist_apply {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (T : 𝓓'(X, ℂ)) (φ : 𝓓(Y, ℝ)) :
    diffeoPushforwardDist θ T φ = T (diffeoPullbackTestCLM θ φ) := by rfl

theorem complexPairing_diffeoPushforwardDist {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (T : 𝓓'(X, ℂ)) (φ : 𝓓(Y, ℂ)) :
    (diffeoPushforwardDist θ T).complexPairing φ =
      T.complexPairing (diffeoPullbackTestCLM θ φ) := by
  rw [Distribution.complexPairing_apply, Distribution.complexPairing_apply,
    diffeoPushforwardDist_apply, diffeoPushforwardDist_apply,
    postcompCLM_diffeoPullbackTestCLM, postcompCLM_diffeoPullbackTestCLM]

/-- Pushforward of smooth functions $\mathcal{E}(X, \mathbb{C}) \to \mathcal{E}(Y, \mathbb{C})$
along $\theta : X \simeq_{\mathrm{diff}} Y$ via precomposition with $\theta^{-1}$. -/
def smoothDiffeoPushforward {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    SmoothMap X ℂ →ₐ[ℂ] SmoothMap Y ℂ where
  toFun := SmoothMap.compCLM ℂ (diffeoExtend θ.symm)
    (contDiffOn_diffeoExtend θ.symm) (mapsTo_diffeoExtend θ.symm)
  map_one' := by ext y; simp [SmoothMap.compCLM_apply]
  map_mul' f g := by ext y; simp [SmoothMap.compCLM_apply]
  map_zero' := by ext y; simp
  map_add' f g := by ext y; simp [SmoothMap.compCLM_apply]
  commutes' c := by ext y; simp [SmoothMap.compCLM_apply, SmoothMap.algebraMap_apply]

@[simp]
theorem smoothDiffeoPushforward_apply {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (f : SmoothMap X ℂ) (y : Y) :
    smoothDiffeoPushforward θ f y =
      f ⟨diffeoExtend θ.symm y.1, mapsTo_diffeoExtend θ.symm y.2⟩ := by
  rw [smoothDiffeoPushforward, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    SmoothMap.compCLM_apply]

/-- Pushforward ${}^*\mathcal{E}(X, \mathbb{C}) \to {}^*\mathcal{E}(Y, \mathbb{C})$ along
$\theta : X \simeq_{\mathrm{diff}} Y$ via precomposition with ${}^*\theta^{-1}$. -/
def starSmoothDiffeoPushforward {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    StarSmoothMap U X →ₐ[StarComplex U] StarSmoothMap U Y where
  toFun := Filter.Germ.map (smoothDiffeoPushforward θ)
  map_one' := by
    change Filter.Germ.map (smoothDiffeoPushforward θ)
        ((fun _ : I ↦ (1 : SmoothMap X ℂ)) : StarSmoothMap U X) =
      ((fun _ : I ↦ (1 : SmoothMap Y ℂ)) : StarSmoothMap U Y)
    exact congr_arg Filter.Germ.ofFun (funext fun _ ↦ map_one (smoothDiffeoPushforward θ))
  map_mul' f g := by
    induction f using Filter.Germ.inductionOn with | h f =>
    induction g using Filter.Germ.inductionOn with | h g =>
      exact congr_arg Filter.Germ.ofFun (funext fun i ↦ map_mul (smoothDiffeoPushforward θ) _ _)
  map_zero' := by
    change Filter.Germ.map (smoothDiffeoPushforward θ)
        ((fun _ : I ↦ (0 : SmoothMap X ℂ)) : StarSmoothMap U X) =
      ((fun _ : I ↦ (0 : SmoothMap Y ℂ)) : StarSmoothMap U Y)
    exact congr_arg Filter.Germ.ofFun (funext fun _ ↦ map_zero (smoothDiffeoPushforward θ))
  map_add' f g := by
    induction f using Filter.Germ.inductionOn with | h f =>
    induction g using Filter.Germ.inductionOn with | h g =>
      exact congr_arg Filter.Germ.ofFun (funext fun i ↦ map_add (smoothDiffeoPushforward θ) _ _)
  commutes' c := by
    induction c using Filter.Germ.inductionOn with | h c =>
      exact congr_arg Filter.Germ.ofFun (funext fun i ↦
        (smoothDiffeoPushforward θ).commutes (c i))

@[simp]
theorem starSmoothDiffeoPushforward_coe {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (f : I → SmoothMap X ℂ) :
    starSmoothDiffeoPushforward U θ (f : StarSmoothMap U X) =
      ((fun i ↦ smoothDiffeoPushforward θ (f i)) : StarSmoothMap U Y) := by
  rw [starSmoothDiffeoPushforward, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Filter.Germ.map_coe]; rfl

theorem diffeoExtend_symm_mem_nearstandardSet {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {η : StarEuc U d} (hη : η ∈ nearstandardSet U (Y : Set (EucSpace d))) :
    Filter.Germ.map (diffeoExtend θ.symm) η ∈ nearstandardSet U (X : Set (EucSpace d)) := by
  rcases (mem_nearstandardSet_iff U).mp hη with ⟨y, hyY, hmon⟩
  have hcont : ContinuousAt (diffeoExtend θ.symm) y :=
    (contDiffOn_diffeoExtend θ.symm).continuousOn.continuousAt (Y.isOpen.mem_nhds hyY)
  exact (mem_nearstandardSet_iff U).mpr ⟨diffeoExtend θ.symm y, mapsTo_diffeoExtend θ.symm hyY,
    hcont.map_mem_monadSet U hmon⟩

theorem starSmoothEval_starSmoothDiffeoPushforward {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (f : StarSmoothMap U X)
    {η : StarEuc U d} (hη : η ∈ nearstandardSet U (Y : Set (EucSpace d))) :
    starSmoothEval U (starSmoothDiffeoPushforward U θ f) η =
      starSmoothEval U f (Filter.Germ.map (diffeoExtend θ.symm) η) := by
  have hηY : η ∈ U.starSet (Y : Set (EucSpace d)) :=
    (mem_starOpen_iff U).mp (nearstandardSet_open_subset_starOpen U Y hη)
  induction f using Filter.Germ.inductionOn with | h f =>
  induction η using Filter.Germ.inductionOn with | h y =>
    rw [starSmoothDiffeoPushforward_coe, starSmoothEval_coe, Filter.Germ.map_coe,
      starSmoothEval_coe, Filter.Germ.coe_eq]
    filter_upwards [(U.coe_mem_starSet y).mp hηY] with i hyi
    rw [SmoothMap.extend_apply_of_mem _ hyi, smoothDiffeoPushforward_apply]
    exact (SmoothMap.extend_apply_of_mem (f i) (mapsTo_diffeoExtend θ.symm hyi)).symm

theorem starSmoothDiffeoPushforward_mem_negligibleIdeal {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) {f : StarSmoothMap U X}
    (hf : f ∈ negligibleIdeal U X) :
    starSmoothDiffeoPushforward U θ f ∈ negligibleIdeal U Y := by
  rw [mem_negligibleIdeal_iff] at hf ⊢
  intro η hη
  rw [starSmoothEval_starSmoothDiffeoPushforward U θ f hη]
  exact hf (Filter.Germ.map (diffeoExtend θ.symm) η)
    (diffeoExtend_symm_mem_nearstandardSet U θ hη)

/-- Change of variables $\widehat{f} \mapsto \widehat{f} \circ \theta^{-1}$ on the Egorov algebra
$\widehat{{}^*\mathcal{E}}(X) \to \widehat{{}^*\mathcal{E}}(Y)$ induced by a diffeomorphism
$\theta : X \simeq_{\mathrm{diff}} Y$. -/
def diffeoPushforwardEgorov {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) :
    EgorovAlgebra U X →ₐ[StarComplex U] EgorovAlgebra U Y :=
  Ideal.Quotient.liftₐ (negligibleIdeal U X)
    ((mkEgorov U Y).comp (starSmoothDiffeoPushforward U θ))
    (fun _ hf ↦ (mkEgorov_eq_zero_iff U).mpr
      (starSmoothDiffeoPushforward_mem_negligibleIdeal U θ hf))

@[simp]
theorem diffeoPushforwardEgorov_mk {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (f : StarSmoothMap U X) :
    diffeoPushforwardEgorov U θ (mkEgorov U X f) =
      mkEgorov U Y (starSmoothDiffeoPushforward U θ f) := by
  rw [diffeoPushforwardEgorov, mkEgorov_def]; rfl

@[simp]
theorem egorovEval_diffeoPushforwardEgorov {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    (f : EgorovAlgebra U X) (η : nearstandardSet U (Y : Set (EucSpace d))) :
    egorovEval U (diffeoPushforwardEgorov U θ f) η =
      egorovEval U f
        ⟨Filter.Germ.map (diffeoExtend θ.symm) η.1,
          diffeoExtend_symm_mem_nearstandardSet U θ η.2⟩ := by
  rcases mkEgorov_surjective U X f with ⟨g, rfl⟩
  rw [diffeoPushforwardEgorov_mk, egorovEval_mk, egorovEval_mk,
    starSmoothEval_starSmoothDiffeoPushforward U θ g η.2]

private theorem integral_smoothDiffeoPushforward_mul_test {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (g : SmoothMap X ℂ) (φ : 𝓓(Y, ℂ)) :
    (∫ y, (smoothDiffeoPushforward θ g).extend y * φ y) =
      ∫ x, g.extend x * diffeoPullbackTestCLM θ φ x := by
  let H : EucSpace d → ℂ := fun y ↦ (smoothDiffeoPushforward θ g).extend y * φ y
  have hY : (∫ y, H y) = ∫ y in (Y : Set (EucSpace d)), H y := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hnot : y ∉ tsupport (φ : EucSpace d → ℂ) := fun h ↦ hy (φ.tsupport_subset h)
    simp [H, image_eq_zero_of_notMem_tsupport hnot]
  have hX : (∫ x, g.extend x * diffeoPullbackTestCLM θ φ x) =
      ∫ x in (X : Set (EucSpace d)),
        |(fderiv ℝ (diffeoExtend θ) x).det| • H (diffeoExtend θ x) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [diffeoPullbackTestCLM_apply_of_notMem θ φ hx]]
    refine setIntegral_congr_fun X.isOpen.measurableSet fun x hx ↦ ?_
    have hθx : diffeoExtend θ x ∈ Y := mapsTo_diffeoExtend θ hx
    rw [diffeoPullbackTestCLM_apply_of_mem θ φ hx]
    dsimp only [H]
    rw [SmoothMap.extend_apply_of_mem _ hθx, smoothDiffeoPushforward_apply]
    have hgx : g ⟨diffeoExtend θ.symm (diffeoExtend θ x),
        mapsTo_diffeoExtend θ.symm hθx⟩ = g.extend x := by
      rw [SmoothMap.extend_apply_of_mem _ hx]
      congr 1; exact Subtype.ext (left_inv_diffeoExtend θ hx)
    rw [hgx, Complex.real_smul, Complex.real_smul]; ring
  have hfderiv : ∀ x ∈ (X : Set (EucSpace d)),
      HasFDerivWithinAt (diffeoExtend θ) (fderiv ℝ (diffeoExtend θ) x) X x := fun x hx ↦
    (((contDiffOn_diffeoExtend θ).contDiffAt (X.isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) X.isOpen.measurableSet hfderiv (injOn_diffeoExtend θ) H
  rw [image_diffeoExtend θ] at hjac
  rw [hY, hX, hjac]

theorem egorovPairing_diffeoPushforwardEgorov {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y) (f : EgorovAlgebra U X) (φ : 𝓓(Y, ℂ)) :
    egorovPairing U (diffeoPushforwardEgorov U θ f) φ =
      egorovPairing U f (diffeoPullbackTestCLM θ φ) := by
  rcases mkEgorov_surjective U X f with ⟨g, rfl⟩
  induction g using Filter.Germ.inductionOn with | h g =>
    rw [diffeoPushforwardEgorov_mk, egorovPairing_mk, egorovPairing_mk,
      starSmoothDiffeoPushforward_coe, starSmoothPairing_coe, starSmoothPairing_coe,
      Filter.Germ.coe_eq]
    exact Filter.Eventually.of_forall fun i ↦ integral_smoothDiffeoPushforward_mul_test θ (g i) φ

/-- Theorem 5.2(vi): For every $C^\infty$ diffeomorphism
$\theta : X \simeq_{\mathrm{diff}} Y$ between open sets $X, Y \subseteq \mathbb{R}^d$ ($d \ge 1$)
and every distribution $T \in \mathcal{D}'(X)$,
$\theta_*(\iota_X(T)) \cong \iota_Y(T(\theta))$ in $\widehat{{}^*\mathcal{E}}(Y)$. -/
theorem weaklyEqual_diffeoPushforward_distEmbedding [NeZero d] {X Y : Opens (EucSpace d)}
    (θ : X ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ Y)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(X, ℂ)) :
    WeaklyEqual U (diffeoPushforwardEgorov U θ (distEmbedding U X Δ T))
      (distEmbedding U Y Δ (diffeoPushforwardDist θ T)) := by
  rw [weaklyEqual_iff]; intro φ
  rw [egorovPairing_diffeoPushforwardEgorov U θ, egorovPairing_distEmbedding U X hΔ,
    egorovPairing_distEmbedding U Y hΔ, complexPairing_diffeoPushforwardDist]

/-- Translation $x \mapsto x + a$ on $\mathbb{R}^d$ as a canonical Mathlib diffeomorphism
of $(\top : \mathrm{Opens}\,(\mathbb{R}^d))$. -/
def translationDiffeomorph (a : EucSpace d) :
    (⊤ : Opens (EucSpace d)) ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯ (⊤ : Opens (EucSpace d)) where
  toFun x := ⟨x.1 + a, trivial⟩
  invFun y := ⟨y.1 - a, trivial⟩
  left_inv x := Subtype.ext (add_sub_cancel_right x.1 a)
  right_inv y := Subtype.ext (sub_add_cancel y.1 a)
  contMDiff_toFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact ((contDiff_id.add contDiff_const).contMDiff).comp contMDiff_subtype_val
  contMDiff_invFun := by
    rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]
    exact ((contDiff_id.sub contDiff_const).contMDiff).comp contMDiff_subtype_val

/-- Joint non-vacuity witness for Theorem 5.2(vi): for every $d \ge 1$, there exist a saturated
ultrapower, a non-standard delta-function $\Delta$, a non-identity diffeomorphism
$\theta \neq \mathrm{id}$, and a nonzero distribution $T \in \mathcal{D}'(\mathbb{R}^d)$ satisfying
the diffeomorphism invariance law $\theta_*(\iota_{\mathbb{R}^d}(T)) \cong
\iota_{\mathbb{R}^d}(T(\theta))$. -/
theorem exists_nonvacuous_diffeoPushforward_distEmbedding (d : ℕ) [NeZero d] :
    ∃ (I : Type) (U : Ultrafilter I) (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
      (θ : (⊤ : Opens (EucSpace d)) ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯
        (⊤ : Opens (EucSpace d)))
      (T : 𝓓'((⊤ : Opens (EucSpace d)), ℂ)),
      IsNonstandardDelta U Δ ∧
        θ ≠ Diffeomorph.refl 𝓘(ℝ, EucSpace d) (⊤ : Opens (EucSpace d)) ∞ ∧ T ≠ 0 ∧
        WeaklyEqual U (diffeoPushforwardEgorov U θ (distEmbedding U ⊤ Δ T))
          (distEmbedding U ⊤ Δ (diffeoPushforwardDist θ T)) := by
  rcases exists_saturatedUltrapower_isNonstandardDelta d with ⟨I, U, _, Δ, hΔ⟩
  let e₀ : EucSpace d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  let θ := translationDiffeomorph e₀
  let T : 𝓓'((⊤ : Opens (EucSpace d)), ℂ) :=
    Complex.ofRealCLM.comp (Distribution.delta (0 : EucSpace d))
  have hθ_ne : θ ≠ Diffeomorph.refl 𝓘(ℝ, EucSpace d) (⊤ : Opens (EucSpace d)) ∞ := by
    intro h
    have h0 := congr_arg
      (fun f : (⊤ : Opens (EucSpace d)) ≃ₘ⟮𝓘(ℝ, EucSpace d), 𝓘(ℝ, EucSpace d)⟯
          (⊤ : Opens (EucSpace d)) ↦ (f ⟨0, trivial⟩).1) h
    change (0 : EucSpace d) + e₀ = 0 at h0
    rw [zero_add] at h0
    have hnorm : ‖e₀‖ = 1 := by simp [e₀]
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hT_ne : T ≠ 0 := by
    intro h
    let b : ContDiffBump (0 : EucSpace d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let φ : 𝓓((⊤ : Opens (EucSpace d)), ℝ) :=
      ⟨b, b.contDiff, b.hasCompactSupport, subset_univ _⟩
    have h0 : T φ = 0 := by rw [h]; rfl
    have h1 : T φ = 1 := by
      change (b 0 : ℂ) = 1
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), Complex.ofReal_one]
    exact one_ne_zero (h1.symm.trans h0)
  exact ⟨I, U, Δ, θ, T, hΔ, hθ_ne, hT_ne, weaklyEqual_diffeoPushforward_distEmbedding U θ hΔ T⟩

end Papers.arxiv_2403_07206
