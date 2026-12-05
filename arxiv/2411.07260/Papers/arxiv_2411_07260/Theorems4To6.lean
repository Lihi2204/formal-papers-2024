module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "Some generalized
   inequalities in Riemannian Geometry", arXiv:2411.07260, https://arxiv.org/abs/2411.07260v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07260.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import PaperLib.Geometry.Riemannian.KillingFlow
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.MeasureTheory.Integral.ComapSubtype

/-!
# Non-Vacuity and Formal Disproofs of Theorems 4–6 (`arXiv:2411.07260`)

Formal refutations (under standard Lean axioms) of the fourth, fifth, and sixth claimed
generalized Hardy–Poincaré inequalities in Shouvik Datta Choudhury,
*Some generalized inequalities in Riemannian Geometry* (`arXiv:2411.07260`), together with a
non-vacuity witness confirming that all standing and local hypotheses of `Theorem4Stmt` are
jointly satisfiable on a smooth connected noncompact boundaryless Riemannian `3`-manifold with a
nontrivial test function.

## Mathematical mechanism of the counterexample

Consider the open upper half-space `H₊ = {x ∈ ℝ³ : x₀ > 0}` with the restricted flat Euclidean
metric, which is convex (`IsRiemannianManifold`), smooth, connected, noncompact, and boundaryless.
Notice that completeness is not assumed in Theorems 4–6. On `H₊`, for every `c > 0`, the scaled
Euclidean norm `ρ_c(x) = c ‖x‖` is smooth (`x ≠ 0` everywhere on `H₊`), strictly positive, has
constant gradient norm `‖∇ρ_c‖ = c`, and satisfies
`div(ρ_c ∇ρ_c) = div(c² x) = 3 c²` everywhere. Thus `HasDistributionalDivPLaplaceLowerBound`
holds with `C = 3 c²`, `δ = 0`, `p = 2`, and either `(a = 1, γ = 1)` (Theorems 4–5) or
`(a = ρ_c¹, γ = 0)` (Theorem 6).

Fixing a smooth compactly supported bump function `φ₀` on `H₊` (supported in a closed ball
around `2 e₀` of radius `1/2`), the right-hand side of Theorems 4–5 scales as `c⁴` while the
left-hand side scales as `c⁶` (from `C = 3 c²` and `‖∇ρ_c‖ = c`, giving `(C/2 * c)² ~ c⁶`), and
similarly for Theorem 6 the right-hand side scales as `c³` while the left-hand side scales as
`c⁷`. Taking `c` sufficiently large violates all three inequalities.

## Main declarations

- `Papers.arxiv_2411_07260.theorems4To6_nonvacuity`: witnesses joint satisfiability of all
  standing and local hypotheses of `Theorem4Stmt` on `H₊ ⊂ ℝ³` with `c = 2`, `C = 12`, `γ = 1`,
  `δ = 0`, `p = 2`, `ρ(x) = 2 ‖x‖`, `a(x) = 1`, and a nontrivial smooth compactly supported `φ`.
- `Papers.arxiv_2411_07260.theorem4_disproof`: proof of `¬ Theorem4Stmt`.
- `Papers.arxiv_2411_07260.theorem5_disproof`: proof of `¬ Theorem5Stmt`.
- `Papers.arxiv_2411_07260.theorem6_disproof`: proof of `¬ Theorem6Stmt`.

## Source correspondence

- `main.tex` (`arXiv:2411.07260`):
  - Fourth theorem (`main.tex:195-206`): `theorem4_disproof`
  - Fifth theorem (`main.tex:306-311`): `theorem5_disproof`
  - Sixth theorem (`main.tex:315-320`): `theorem6_disproof`
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07260

section HalfSpace

open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold TauCeti Topology

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev I3 : ModelWithCorners ℝ E3 E3 := 𝓘(ℝ, E3)

private def e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma e0_apply_zero : e0 0 = 1 := by
  simp [e0]

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private def halfSpaceFin3 : Opens E3 :=
  ⟨{x : E3 | 0 < x 0}, isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 3)).continuous⟩

private lemma mem_halfSpaceFin3 {x : E3} : x ∈ (halfSpaceFin3 : Set E3) ↔ 0 < x 0 :=
  Iff.rfl

private lemma convex_halfSpaceFin3 : Convex ℝ (halfSpaceFin3 : Set E3) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfSpaceFin3] at hx hy ⊢
  have h0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  rw [h0]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy
  · have h1 : 0 < a * x 0 := mul_pos ha' hx
    have h2 : 0 ≤ b * y 0 := mul_nonneg hb (le_of_lt hy)
    linarith

private lemma ne_zero_of_mem_halfSpace (x : halfSpaceFin3) : (x : E3) ≠ 0 := by
  intro hx0
  have hpos : 0 < (x : E3) 0 := x.2
  rw [hx0] at hpos
  simp at hpos

private lemma norm_pos_of_mem_halfSpace (x : halfSpaceFin3) : 0 < ‖(x : E3)‖ :=
  norm_pos_iff.mpr (ne_zero_of_mem_halfSpace x)

private local instance instIsRiemannianManifoldHalfSpace :
    IsRiemannianManifold I3 halfSpaceFin3 :=
  TopologicalSpace.Opens.isRiemannianManifold_of_convex halfSpaceFin3 convex_halfSpaceFin3

private local instance instIsContinuousRiemannianBundleE3 :
    IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace I3 x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I3) (n := ω)

private local instance instLocallyCompactHalfSpace : LocallyCompactSpace halfSpaceFin3 :=
  halfSpaceFin3.isOpen.locallyCompactSpace

private local instance instNonemptyHalfSpace : Nonempty halfSpaceFin3 :=
  ⟨⟨e0, mem_halfSpaceFin3.mpr (by rw [e0_apply_zero]; exact zero_lt_one)⟩⟩

private local instance instConnectedHalfSpace : ConnectedSpace halfSpaceFin3 :=
  Subtype.connectedSpace ⟨⟨e0, mem_halfSpaceFin3.mpr (by rw [e0_apply_zero]; exact zero_lt_one)⟩,
    convex_halfSpaceFin3.isPreconnected⟩

private local instance instNoncompactHalfSpace : NoncompactSpace halfSpaceFin3 := by
  refine ⟨fun hcomp ↦ ?_⟩
  have hcomp_img :
      IsCompact ((Subtype.val : halfSpaceFin3 → E3) '' (Set.univ : Set halfSpaceFin3)) :=
    hcomp.image continuous_subtype_val
  obtain ⟨R, hR⟩ := hcomp_img.isBounded.subset_closedBall (0 : E3)
  let t : ℝ := max R 0 + 1
  have ht_pos : 0 < t := by positivity
  let p : halfSpaceFin3 := ⟨t • e0, by
    change 0 < (t • e0) 0
    simp [e0_apply_zero, ht_pos]⟩
  have hp_mem :
      (p : E3) ∈ (Subtype.val : halfSpaceFin3 → E3) '' (Set.univ : Set halfSpaceFin3) :=
    ⟨p, mem_univ p, rfl⟩
  have hle : ‖(p : E3)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hp_mem
  have hnorm : ‖(p : E3)‖ = t := by
    simp [p, norm_smul, norm_e0, abs_of_pos ht_pos]
  linarith [le_max_left R 0]

private lemma finrank_E3 : 2 ≤ Module.finrank ℝ E3 := by
  rw [finrank_euclideanSpace_fin]
  decide

private lemma riemannianVolume_E3_eq_volume :
    TauCeti.riemannianVolume I3 E3 = (volume : Measure E3) :=
  TauCeti.Manifold.riemannianVolume_innerProductSpace_eq_volume

private lemma riemannianVolume_halfSpace_eq_comap :
    TauCeti.riemannianVolume I3 halfSpaceFin3 =
      (volume : Measure E3).comap (Subtype.val : halfSpaceFin3 → E3) := by
  rw [TauCeti.Manifold.riemannianVolume_open_eq_comap halfSpaceFin3, riemannianVolume_E3_eq_volume]

private lemma inner_halfSpace_eq (x : halfSpaceFin3) (v w : TangentSpace I3 x) :
    inner ℝ v w =
      inner ℝ
        (NormedSpace.fromTangentSpace (x : E3)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x v))
        (NormedSpace.fromTangentSpace (x : E3)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x w)) :=
  (TauCeti.Manifold.inner_tangentSpace_open (I := I3) halfSpaceFin3 x v w).trans
    (TauCeti.Manifold.inner_tangentSpace_vectorSpace (F := E3) _ _)

private lemma fromTangentSpace_openEquiv_mgradient_comp {g : E3 → ℝ} {x : halfSpaceFin3}
    (hg : DifferentiableAt ℝ g (x : E3)) :
    NormedSpace.fromTangentSpace (x : E3)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x
          (TauCeti.Manifold.mgradient I3 (fun y : halfSpaceFin3 ↦ g (y : E3)) x)) =
      gradient g (x : E3) := by
  apply ext_inner_right ℝ
  intro u
  have h1 : inner ℝ (NormedSpace.fromTangentSpace (x : E3)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x
        (TauCeti.Manifold.mgradient I3 (fun y : halfSpaceFin3 ↦ g (y : E3)) x))) u =
      inner ℝ (TauCeti.Manifold.mgradient I3 (fun y : halfSpaceFin3 ↦ g (y : E3)) x)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x).symm
          ((NormedSpace.fromTangentSpace (x : E3)).symm u)) := by
    symm
    rw [inner_halfSpace_eq, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [h1, TauCeti.Manifold.inner_mgradient]
  have hsub : MDifferentiableAt I3 I3 (Subtype.val : halfSpaceFin3 → E3) x :=
    (contMDiff_subtype_val (x := x)).mdifferentiableAt one_ne_zero
  change mvfderiv I3 (g ∘ (Subtype.val : halfSpaceFin3 → E3)) x _ = _
  rw [mvfderiv_comp_apply x hg.mdifferentiableAt hsub, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, mvfderiv_eq_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ← toDual_gradient,
    InnerProductSpace.toDual_apply_apply]

private def rho (c : ℝ) (x : halfSpaceFin3) : ℝ := c * ‖(x : E3)‖

private lemma rho_pos {c : ℝ} (hc : 0 < c) (x : halfSpaceFin3) : 0 < rho c x :=
  mul_pos hc (norm_pos_of_mem_halfSpace x)

private lemma contMDiff_rho (c : ℝ) : ContMDiff I3 𝓘(ℝ) ∞ (rho c) := by
  intro x
  have hnorm : ContDiffAt ℝ ∞ (fun y : E3 ↦ c * ‖y‖) (x : E3) :=
    contDiffAt_const.mul (contDiffAt_norm ℝ (ne_zero_of_mem_halfSpace x))
  exact hnorm.contMDiffAt.comp x (contMDiff_subtype_val x)

private lemma hasFDerivAt_norm_of_ne_zero {y : E3} (hy : y ≠ 0) :
    HasFDerivAt (fun z : E3 ↦ ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hsq : HasFDerivAt (fun z : E3 ↦ √(‖z‖ ^ 2))
      ((1 / (2 * √(‖y‖ ^ 2))) • (2 • innerSL ℝ y)) y :=
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt).sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))
  have hfun : (fun z : E3 ↦ √(‖z‖ ^ 2)) = fun z : E3 ↦ ‖z‖ := by
    ext z
    exact Real.sqrt_sq (norm_nonneg z)
  rw [hfun, Real.sqrt_sq (norm_nonneg y)] at hsq
  have hderiv : ((1 / (2 * ‖y‖)) • (2 • innerSL ℝ y)) = ‖y‖⁻¹ • innerSL ℝ y := by
    ext v
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    rw [two_smul, two_mul]
    field_simp
  rwa [hderiv] at hsq

private lemma gradient_mul_norm {c : ℝ} {y : E3} (hy : y ≠ 0) :
    gradient (fun z : E3 ↦ c * ‖z‖) y = (c / ‖y‖) • y := by
  have hfn : HasFDerivAt (fun z : E3 ↦ c * ‖z‖) ((c / ‖y‖) • innerSL ℝ y) y := by
    have h1 := (hasFDerivAt_norm_of_ne_zero hy).const_mul c
    convert h1 using 1
    ext u
    simp [div_eq_mul_inv, mul_assoc]
  apply (InnerProductSpace.toDual ℝ E3).injective
  rw [toDual_gradient, hfn.fderiv]
  ext u
  simp [innerSL_apply_apply]

private lemma mgradient_rho (c : ℝ) (x : halfSpaceFin3) :
    NormedSpace.fromTangentSpace (x : E3)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x
          (TauCeti.Manifold.mgradient I3 (rho c) x)) =
      (c / ‖(x : E3)‖) • (x : E3) := by
  have hdiff : DifferentiableAt ℝ (fun z : E3 ↦ c * ‖z‖) (x : E3) :=
    ((hasFDerivAt_norm_of_ne_zero (ne_zero_of_mem_halfSpace x)).const_mul c).differentiableAt
  change NormedSpace.fromTangentSpace (x : E3)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x
        (TauCeti.Manifold.mgradient I3 (fun y : halfSpaceFin3 ↦ c * ‖(y : E3)‖) x)) = _
  rw [fromTangentSpace_openEquiv_mgradient_comp hdiff]
  exact gradient_mul_norm (ne_zero_of_mem_halfSpace x)

private lemma norm_mgradient_rho {c : ℝ} (hc : 0 < c) (x : halfSpaceFin3) :
    ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ = c := by
  rw [TauCeti.Manifold.norm_tangentSpace_open, norm_tangentSpace_vectorSpace, mgradient_rho]
  simp only [norm_smul, Real.norm_eq_abs]
  have hpos : 0 < ‖(x : E3)‖ := norm_pos_of_mem_halfSpace x
  rw [abs_of_pos (div_pos hc hpos), div_mul_cancel₀ _ hpos.ne']

private lemma hasDistributionalDivPLaplaceLowerBound_rho {c : ℝ} (hc : 0 < c) :
    HasDistributionalDivPLaplaceLowerBound I3 (fun _ ↦ (1 : ℝ)) (rho c) 1 0 (3 * c ^ 2) 2 := by
  rw [hasDistributionalDivPLaplaceLowerBound_iff]
  intro ψ hψ hψc hψ0
  let ψExt : E3 → ℝ := Function.extend (Subtype.val : halfSpaceFin3 → E3) ψ 0
  let K : Set E3 := (Subtype.val : halfSpaceFin3 → E3) '' tsupport ψ
  have hK : IsCompact K := hψc.image continuous_subtype_val
  have hK_sub : K ⊆ (halfSpaceFin3 : Set E3) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hψExt_zero : ∀ y ∉ K, ψExt y = 0 := by
    intro y hy
    by_cases hyU : y ∈ (halfSpaceFin3 : Set E3)
    · have hyn : (⟨y, hyU⟩ : halfSpaceFin3) ∉ tsupport ψ := fun hmem ↦ hy ⟨⟨y, hyU⟩, hmem, rfl⟩
      have hval : ψExt y = ψ ⟨y, hyU⟩ := Subtype.val_injective.extend_apply ψ 0 ⟨y, hyU⟩
      rw [hval]
      exact image_eq_zero_of_notMem_tsupport hyn
    · exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hyU (hx ▸ x.2)
  have hψExt_supp : Function.support ψExt ⊆ K := by
    intro y hy
    by_contra hyK
    exact hy (hψExt_zero y hyK)
  have hψExt_c : HasCompactSupport ψExt :=
    HasCompactSupport.of_support_subset_isCompact hK hψExt_supp
  have hψExt_smooth : ContDiff ℝ ∞ ψExt := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ (halfSpaceFin3 : Set E3)
    · have hat : ContMDiffAt I3 𝓘(ℝ) ∞ ψExt ((⟨y, hyU⟩ : halfSpaceFin3) : E3) :=
        (hψ ⟨y, hyU⟩).extend_subtypeVal 0
      exact contMDiffAt_iff_contDiffAt.mp hat
    · have hyK : y ∉ K := fun h ↦ hyU (hK_sub h)
      have hev : ψExt =ᶠ[𝓝 y] 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) fun z hz ↦
          hψExt_zero z hz
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let X : (y : E3) → TangentSpace I3 y := fun y ↦ (NormedSpace.fromTangentSpace y).symm (c ^ 2 • y)
  have hX_smooth : ContMDiff I3 I3.tangent 1 (T% X) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact (contDiff_const.smul contDiff_id).of_le le_top
  have hdiv : ∀ y : E3, TauCeti.Manifold.divergence I3 X y = 3 * c ^ 2 := by
    intro y
    have hX_diff : DifferentiableAt ℝ X y := differentiableAt_id.const_smul (c ^ 2)
    rw [TauCeti.Manifold.divergence_eq_trace_fderiv_model_space hX_diff]
    have hfderiv : fderiv ℝ X y = c ^ 2 • ContinuousLinearMap.id ℝ E3 := by
      have hhas : HasFDerivAt X (c ^ 2 • ContinuousLinearMap.id ℝ E3) y :=
        (hasFDerivAt_id y).const_smul (c ^ 2)
      exact hhas.fderiv
    rw [hfderiv]
    change LinearMap.trace ℝ E3 (c ^ 2 • LinearMap.id) = 3 * c ^ 2
    rw [LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul, finrank_euclideanSpace_fin]
    norm_num
    ring
  have hibp := TauCeti.Manifold.integral_mul_divergence (I := I3)
    (hψExt_smooth.contMDiff.of_le (by simp)) hψExt_c hX_smooth
  have hψ_grad : ∀ x : halfSpaceFin3,
      NormedSpace.fromTangentSpace (x : E3)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x (TauCeti.Manifold.mgradient I3 ψ x)) =
        gradient ψExt (x : E3) := by
    intro x
    have hcomp : (fun y : halfSpaceFin3 ↦ ψExt (y : E3)) = ψ := by
      ext y
      exact Subtype.val_injective.extend_apply ψ 0 y
    have hdiff : DifferentiableAt ℝ ψExt (x : E3) :=
      (hψExt_smooth.contDiffAt).differentiableAt (by simp)
    simpa [hcomp] using fromTangentSpace_openEquiv_mgradient_comp hdiff (x := x)
  have hintegrand_open : ∀ x : halfSpaceFin3,
      1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
          inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x) =
        mvfderiv I3 ψExt (x : E3) (X (x : E3)) := by
    intro x
    have h2 : ((2 : ℝ) - 2) = 0 := by norm_num
    rw [h2, Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
    rw [inner_halfSpace_eq, mgradient_rho, hψ_grad]
    have hm : mvfderiv I3 ψExt (x : E3) (X (x : E3)) =
        inner ℝ (c ^ 2 • (x : E3)) (gradient ψExt (x : E3)) := by
      rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        show X (x : E3) = (NormedSpace.fromTangentSpace (x : E3)).symm (c ^ 2 • (x : E3)) from rfl,
        ContinuousLinearEquiv.apply_symm_apply, ← toDual_gradient,
        InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hm, rho, real_inner_smul_left, real_inner_smul_left]
    have hnx : ‖(x : E3)‖ ≠ 0 := (norm_pos_of_mem_halfSpace x).ne'
    field_simp
  have hLHS_open : ∀ x : halfSpaceFin3,
      (3 * c ^ 2 / (rho c x) ^ (0 : ℝ)) * ψ x = ψExt (x : E3) * (3 * c ^ 2) := by
    intro x
    rw [Real.rpow_zero, div_one]
    have hval : ψExt (x : E3) = ψ x := Subtype.val_injective.extend_apply ψ 0 x
    rw [hval, mul_comm]
  have hrhs_cont :
      Continuous (fun x : halfSpaceFin3 ↦ (3 * c ^ 2 / (rho c x) ^ (0 : ℝ)) * ψ x) := by
    have hfun : (fun x : halfSpaceFin3 ↦ (3 * c ^ 2 / (rho c x) ^ (0 : ℝ)) * ψ x) =
        fun x ↦ 3 * c ^ 2 * ψ x := by
      ext x
      simp [Real.rpow_zero]
    rw [hfun]
    exact continuous_const.mul hψ.continuous
  have hrhs_int : Integrable (fun x : halfSpaceFin3 ↦ (3 * c ^ 2 / (rho c x) ^ (0 : ℝ)) * ψ x)
      (TauCeti.riemannianVolume I3 halfSpaceFin3) :=
    hrhs_cont.integrable_of_hasCompactSupport (by
      refine hψc.mono ?_
      intro x hx
      rw [Function.mem_support, Real.rpow_zero, div_one] at hx
      exact Function.mem_support.mpr (right_ne_zero_of_mul hx))
  have hlhs_cont : Continuous (fun x : halfSpaceFin3 ↦
      1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x)) := by
    have heq : (fun x : halfSpaceFin3 ↦
        1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
          inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x)) =
        fun x ↦ rho c x *
          inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x)
            (TauCeti.Manifold.mgradient I3 ψ x) := by
      ext x
      rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, Real.rpow_one, one_mul, mul_one]
    rw [heq]
    exact (contMDiff_rho c).continuous.mul
      (TauCeti.Manifold.continuous_inner_mgradient
        ((contMDiff_rho c).of_le (by simp)) (hψ.of_le (by simp)))
  have hlhs_supp : HasCompactSupport (fun x : halfSpaceFin3 ↦
      1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x)) := by
    refine (hψc.inner_mgradient (TauCeti.Manifold.mgradient I3 (rho c))).mono ?_
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx ⊢
    intro hz
    apply hx
    rw [real_inner_comm, hz, mul_zero]
  have hlhs_int : Integrable (fun x : halfSpaceFin3 ↦
      1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x))
      (TauCeti.riemannianVolume I3 halfSpaceFin3) :=
    hlhs_cont.integrable_of_hasCompactSupport hlhs_supp
  refine ⟨hlhs_int, hrhs_int, ?_⟩
  have hLHS_eq :
      ∫ x : halfSpaceFin3, (3 * c ^ 2 / (rho c x) ^ (0 : ℝ)) * ψ x
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 =
        ∫ y : E3, ψExt y * (3 * c ^ 2) ∂TauCeti.riemannianVolume I3 E3 := by
    rw [riemannianVolume_halfSpace_eq_comap, riemannianVolume_E3_eq_volume]
    have hcongr : (fun x : halfSpaceFin3 ↦ (3 * c ^ 2 / (rho c x) ^ (0 : ℝ)) * ψ x) =
        fun x : halfSpaceFin3 ↦ ψExt (x : E3) * (3 * c ^ 2) := funext hLHS_open
    rw [hcongr]
    refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
      (s := (halfSpaceFin3 : Set E3)) (f := fun y : E3 ↦ ψExt y * (3 * c ^ 2))
      halfSpaceFin3.isOpen.measurableSet ?_).symm
    filter_upwards [ae_restrict_mem halfSpaceFin3.isOpen.measurableSet.compl] with y hy
    have hyK : y ∉ K := fun h ↦ hy (hK_sub h)
    simp [hψExt_zero y hyK]
  have hRHS_eq :
      ∫ x : halfSpaceFin3,
          1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
            inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x)
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 =
        ∫ y : E3, mvfderiv I3 ψExt y (X y) ∂TauCeti.riemannianVolume I3 E3 := by
    rw [riemannianVolume_halfSpace_eq_comap, riemannianVolume_E3_eq_volume]
    have hcongr : (fun x : halfSpaceFin3 ↦
        1 * (rho c x) ^ (1 : ℝ) * ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
          inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x)) =
        fun x : halfSpaceFin3 ↦ mvfderiv I3 ψExt (x : E3) (X (x : E3)) :=
      funext hintegrand_open
    rw [hcongr]
    refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
      (s := (halfSpaceFin3 : Set E3)) (f := fun y : E3 ↦ mvfderiv I3 ψExt y (X y))
      halfSpaceFin3.isOpen.measurableSet ?_).symm
    filter_upwards [ae_restrict_mem halfSpaceFin3.isOpen.measurableSet.compl] with y hy
    have hyK : y ∉ K := fun h ↦ hy (hK_sub h)
    have hev : ψExt =ᶠ[𝓝 y] 0 :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hyK) fun z hz ↦
        hψExt_zero z hz
    have hmv0 : mvfderiv I3 ψExt y = 0 := by
      have hf0 : fderiv ℝ ψExt y = 0 := by
        rw [hev.fderiv_eq]
        simp
      ext v
      rw [mvfderiv_eq_fderiv, hf0]
      simp
    simp [hmv0]
  rw [hLHS_eq, hRHS_eq]
  have hdiv_eq : (fun y : E3 ↦ ψExt y * TauCeti.Manifold.divergence I3 X y) =
      fun y : E3 ↦ ψExt y * (3 * c ^ 2) := by
    ext y
    rw [hdiv y]
  rw [← hdiv_eq, hibp]

private lemma hasDistributionalDivPLaplaceLowerBound_rho_thm6 {c : ℝ} (hc : 0 < c) :
    HasDistributionalDivPLaplaceLowerBound I3 (fun y ↦ (rho c y) ^ (1 : ℝ)) (rho c) 0 0
      (3 * c ^ 2) 2 := by
  rw [hasDistributionalDivPLaplaceLowerBound_iff]
  have hbase := (hasDistributionalDivPLaplaceLowerBound_iff I3 (fun _ ↦ (1 : ℝ)) (rho c)
    1 0 (3 * c ^ 2) 2).mp (hasDistributionalDivPLaplaceLowerBound_rho hc)
  intro ψ hψ hψc hψ0
  obtain ⟨h1, h2, h3⟩ := hbase ψ hψ hψc hψ0
  have heq : (fun x : halfSpaceFin3 ↦
      (rho c x) ^ (1 : ℝ) * (rho c x) ^ (0 : ℝ) *
        ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
        inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x) (TauCeti.Manifold.mgradient I3 ψ x)) =
      (fun x : halfSpaceFin3 ↦
        1 * (rho c x) ^ (1 : ℝ) *
          ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ ((2 : ℝ) - 2) *
          inner ℝ (TauCeti.Manifold.mgradient I3 (rho c) x)
            (TauCeti.Manifold.mgradient I3 ψ x)) := by
    ext x
    rw [Real.rpow_zero, mul_one, one_mul]
  rw [heq]
  exact ⟨h1, h2, h3⟩

private def bumpCenter : E3 := (2 : ℝ) • e0

private def bump0 : ContDiffBump bumpCenter := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma bump0_rIn : bump0.rIn = 1 / 4 := rfl

private lemma bump0_rOut : bump0.rOut = 1 / 2 := rfl

private lemma closedBall_bump0_subset_halfSpace :
    Metric.closedBall bumpCenter (1 / 2 : ℝ) ⊆ (halfSpaceFin3 : Set E3) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hcoord : |(y - bumpCenter) 0| ≤ ‖y - bumpCenter‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - bumpCenter) (0 : Fin 3)
  have hsub : (y - bumpCenter) 0 = y 0 - 2 := by
    simp [bumpCenter, e0_apply_zero]
  have hab : |y 0 - 2| ≤ 1 / 2 := by
    rw [← hsub]
    exact hcoord.trans hy
  have hge : (3 / 2 : ℝ) ≤ y 0 := by linarith [(abs_le.mp hab).1]
  change 0 < y 0
  linarith

private lemma one_le_norm_of_mem_closedBall_bump0 {y : E3}
    (hy : y ∈ Metric.closedBall bumpCenter (1 / 2 : ℝ)) : 1 ≤ ‖y‖ := by
  have hy0 : (3 / 2 : ℝ) ≤ y 0 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hcoord : |(y - bumpCenter) 0| ≤ ‖y - bumpCenter‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - bumpCenter) (0 : Fin 3)
    have hsub : (y - bumpCenter) 0 = y 0 - 2 := by
      simp [bumpCenter, e0_apply_zero]
    have hab : |y 0 - 2| ≤ 1 / 2 := by
      rw [← hsub]
      exact hcoord.trans hy
    linarith [(abs_le.mp hab).1]
  have hcoord : |y 0| ≤ ‖y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 3)
  linarith [le_abs_self (y 0)]

private def phi0 : halfSpaceFin3 → ℝ := fun x ↦ bump0 (x : E3)

private lemma contMDiff_phi0 : ContMDiff I3 𝓘(ℝ) ∞ phi0 :=
  bump0.contDiff.contMDiff.comp contMDiff_subtype_val

private lemma hasCompactSupport_comp_subtypeVal {α : Type*} [TopologicalSpace α]
    (U : Opens α) {f : α → ℝ} (hf : HasCompactSupport f)
    (hsub : tsupport f ⊆ (U : Set α)) :
    HasCompactSupport (fun x : U ↦ f (x : α)) := by
  have hrange : tsupport f ⊆ Set.range (Subtype.val : U → α) := by
    rw [Subtype.range_coe]
    exact hsub
  have hK : IsCompact ((Subtype.val : U → α) ⁻¹' tsupport f) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_iff.mpr hrange]
    exact hf
  have hKc : IsClosed ((Subtype.val : U → α) ⁻¹' tsupport f) :=
    (isClosed_tsupport f).preimage continuous_subtype_val
  refine HasCompactSupport.intro' hK hKc fun x hx ↦ ?_
  exact image_eq_zero_of_notMem_tsupport hx

private lemma hasCompactSupport_phi0 : HasCompactSupport phi0 :=
  hasCompactSupport_comp_subtypeVal halfSpaceFin3 bump0.hasCompactSupport (by
    rw [bump0.tsupport_eq, bump0_rOut]
    exact closedBall_bump0_subset_halfSpace)

private lemma norm_mgradient_phi0 (x : halfSpaceFin3) :
    ‖TauCeti.Manifold.mgradient I3 phi0 x‖ = ‖gradient bump0 (x : E3)‖ := by
  rw [TauCeti.Manifold.norm_tangentSpace_open, norm_tangentSpace_vectorSpace]
  have hdiff : DifferentiableAt ℝ bump0 (x : E3) :=
    bump0.contDiff.contDiffAt.differentiableAt one_ne_zero
  change ‖NormedSpace.fromTangentSpace (x : E3) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I3) x
      (TauCeti.Manifold.mgradient I3 (fun y : halfSpaceFin3 ↦ bump0 (y : E3)) x))‖ = _
  rw [fromTangentSpace_openEquiv_mgradient_comp hdiff]

private lemma hasCompactSupport_bump0_abs_sq :
    HasCompactSupport (fun y : E3 ↦ |bump0 y| ^ 2) := by
  refine bump0.hasCompactSupport.mono fun y hy ↦ ?_
  by_contra hy0
  simp [hy0] at hy

private lemma integral_phi0_sq_eq :
    ∫ x : halfSpaceFin3, |phi0 x| ^ (2 : ℝ) ∂TauCeti.riemannianVolume I3 halfSpaceFin3 =
      ∫ y : E3, |bump0 y| ^ 2 ∂(volume : Measure E3) := by
  rw [riemannianVolume_halfSpace_eq_comap]
  have hcongr : (fun x : halfSpaceFin3 ↦ |phi0 x| ^ (2 : ℝ)) =
      fun x : halfSpaceFin3 ↦ |bump0 (x : E3)| ^ 2 := by
    ext x
    norm_cast
  rw [hcongr]
  refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
    (s := (halfSpaceFin3 : Set E3)) (f := fun y : E3 ↦ |bump0 y| ^ 2)
    halfSpaceFin3.isOpen.measurableSet ?_).symm
  filter_upwards [ae_restrict_mem halfSpaceFin3.isOpen.measurableSet.compl] with y hy
  have hy_out : y ∉ Metric.closedBall bumpCenter (1 / 2 : ℝ) :=
    fun h ↦ hy (closedBall_bump0_subset_halfSpace h)
  have hy_supp : y ∉ Function.support bump0 := by
    rw [bump0.support_eq, bump0_rOut]
    exact fun h ↦ hy_out (Metric.ball_subset_closedBall h)
  have hb0 : bump0 y = 0 := Function.notMem_support.mp hy_supp
  simp [hb0]

private lemma integral_phi0_sq_pos :
    0 < ∫ y : E3, |bump0 y| ^ 2 ∂(volume : Measure E3) := by
  have hcont : Continuous (fun y : E3 ↦ |bump0 y| ^ 2) :=
    (bump0.continuous.abs).pow 2
  have hint : Integrable (fun y : E3 ↦ |bump0 y| ^ 2) (volume : Measure E3) :=
    hcont.integrable_of_hasCompactSupport hasCompactSupport_bump0_abs_sq
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg _) hint]
  have hsub : Metric.ball bumpCenter (1 / 4 : ℝ) ⊆
      Function.support (fun y : E3 ↦ |bump0 y| ^ 2) := by
    intro y hy
    have h1 : bump0 y = 1 :=
      bump0.one_of_mem_closedBall (by rw [bump0_rIn]; exact Metric.ball_subset_closedBall hy)
    simp [h1]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume bumpCenter (by norm_num))
    (measure_mono hsub)

private lemma integral_norm_mul_phi0_sq_eq :
    ∫ x : halfSpaceFin3, ‖(x : E3)‖ * |phi0 x| ^ (2 : ℝ)
        ∂TauCeti.riemannianVolume I3 halfSpaceFin3 =
      ∫ y : E3, ‖y‖ * |bump0 y| ^ 2 ∂(volume : Measure E3) := by
  rw [riemannianVolume_halfSpace_eq_comap]
  have hcongr : (fun x : halfSpaceFin3 ↦ ‖(x : E3)‖ * |phi0 x| ^ (2 : ℝ)) =
      fun x : halfSpaceFin3 ↦ ‖(x : E3)‖ * |bump0 (x : E3)| ^ 2 := by
    ext x
    norm_cast
  rw [hcongr]
  refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
    (s := (halfSpaceFin3 : Set E3)) (f := fun y : E3 ↦ ‖y‖ * |bump0 y| ^ 2)
    halfSpaceFin3.isOpen.measurableSet ?_).symm
  filter_upwards [ae_restrict_mem halfSpaceFin3.isOpen.measurableSet.compl] with y hy
  have hy_out : y ∉ Metric.closedBall bumpCenter (1 / 2 : ℝ) :=
    fun h ↦ hy (closedBall_bump0_subset_halfSpace h)
  have hy_supp : y ∉ Function.support bump0 := by
    rw [bump0.support_eq, bump0_rOut]
    exact fun h ↦ hy_out (Metric.ball_subset_closedBall h)
  simp [Function.notMem_support.mp hy_supp]

private lemma integral_norm_mul_phi0_sq_pos :
    0 < ∫ y : E3, ‖y‖ * |bump0 y| ^ 2 ∂(volume : Measure E3) := by
  have hcont1 : Continuous (fun y : E3 ↦ |bump0 y| ^ 2) :=
    (bump0.continuous.abs).pow 2
  have hint1 : Integrable (fun y : E3 ↦ |bump0 y| ^ 2) (volume : Measure E3) :=
    hcont1.integrable_of_hasCompactSupport hasCompactSupport_bump0_abs_sq
  have hcont2 : Continuous (fun y : E3 ↦ ‖y‖ * |bump0 y| ^ 2) :=
    continuous_norm.mul hcont1
  have hint2 : Integrable (fun y : E3 ↦ ‖y‖ * |bump0 y| ^ 2) (volume : Measure E3) :=
    hcont2.integrable_of_hasCompactSupport hasCompactSupport_bump0_abs_sq.mul_left
  refine lt_of_lt_of_le integral_phi0_sq_pos (integral_mono hint1 hint2 fun y ↦ ?_)
  by_cases hy : y ∈ Metric.closedBall bumpCenter (1 / 2 : ℝ)
  · exact le_mul_of_one_le_left (sq_nonneg _) (one_le_norm_of_mem_closedBall_bump0 hy)
  · have hy_supp : y ∉ Function.support bump0 := by
      rw [bump0.support_eq, bump0_rOut]
      exact fun h ↦ hy (Metric.ball_subset_closedBall h)
    simp [Function.notMem_support.mp hy_supp]

private lemma integral_norm_pow_mul_grad_phi0_sq_eq (k : ℕ) :
    ∫ x : halfSpaceFin3,
        ‖(x : E3)‖ ^ k * ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)
        ∂TauCeti.riemannianVolume I3 halfSpaceFin3 =
      ∫ y : E3, ‖y‖ ^ k * ‖gradient bump0 y‖ ^ 2 ∂(volume : Measure E3) := by
  rw [riemannianVolume_halfSpace_eq_comap]
  have hcongr : (fun x : halfSpaceFin3 ↦
        ‖(x : E3)‖ ^ k * ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)) =
      fun x : halfSpaceFin3 ↦ ‖(x : E3)‖ ^ k * ‖gradient bump0 (x : E3)‖ ^ 2 := by
    ext x
    rw [norm_mgradient_phi0 x]
    norm_cast
  rw [hcongr]
  refine (MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero
    (s := (halfSpaceFin3 : Set E3)) (f := fun y : E3 ↦ ‖y‖ ^ k * ‖gradient bump0 y‖ ^ 2)
    halfSpaceFin3.isOpen.measurableSet ?_).symm
  filter_upwards [ae_restrict_mem halfSpaceFin3.isOpen.measurableSet.compl] with y hy
  have hy_out : y ∉ Metric.closedBall bumpCenter (1 / 2 : ℝ) :=
    fun h ↦ hy (closedBall_bump0_subset_halfSpace h)
  have hev : (bump0 : E3 → ℝ) =ᶠ[𝓝 y] 0 := by
    refine Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy_out) ?_
    intro z hz
    have hzs : z ∉ Function.support bump0 := by
      rw [bump0.support_eq, bump0_rOut]
      exact fun h ↦ hz (Metric.ball_subset_closedBall h)
    exact Function.notMem_support.mp hzs
  have hgrad0 : gradient bump0 y = 0 := by
    have hg : gradient bump0 y = gradient (0 : E3 → ℝ) y := hev.gradient_eq
    simpa [gradient] using hg
  simp [hgrad0]

/-- Non-vacuity witness for the hypotheses of `Theorem4Stmt`: on the open upper half-space
`{x ∈ ℝ³ : x₀ > 0}` with the restricted flat Euclidean metric, taking `c = 2`, `C = 12`,
`γ = 1`, `δ = 0`, `p = 2`, `ρ(x) = 2 ‖x‖`, `a(x) = 1`, and a smooth compactly supported bump
`φ`, all standing and local hypotheses of `Theorem4Stmt` hold jointly and `∫ |φ|² > 0`. -/
theorem theorems4To6_nonvacuity :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (H : Type) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
      (M : Type) (_ : MetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold I ∞ M)
      (_ : MeasurableSpace M) (_ : BorelSpace M) (_ : SigmaCompactSpace M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace I x))
      (_ : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x))
      (_ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x))
      (_ : IsRiemannianManifold I M)
      (_ : NoncompactSpace M) (_ : ConnectedSpace M),
      Nonempty M ∧ 2 ≤ Module.finrank ℝ E ∧
      ∃ (ρ a : M → ℝ) (c C γ δ p : ℝ),
        0 < c ∧ 0 < C ∧ 1 < p ∧
        ContMDiff I 𝓘(ℝ) ∞ ρ ∧
        (∀ x, 0 < ρ x) ∧
        (∀ᵐ x ∂TauCeti.riemannianVolume I M, c ≤ ‖TauCeti.Manifold.mgradient I ρ x‖) ∧
        ContMDiff I 𝓘(ℝ) ∞ a ∧
        (∀ x, 0 ≤ a x) ∧
        (∀ᵐ x ∂TauCeti.riemannianVolume I M,
          0 ≤ inner ℝ (TauCeti.Manifold.mgradient I a x) (TauCeti.Manifold.mgradient I ρ x)) ∧
        HasDistributionalDivPLaplaceLowerBound I a ρ γ δ C p ∧
        ∃ (φ : M → ℝ),
          ContMDiff I 𝓘(ℝ) ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ {x : M | ρ x ≠ 0} ∧
          0 < ∫ x, |φ x| ^ p ∂TauCeti.riemannianVolume I M := by
  refine ⟨E3, inferInstance, inferInstance, inferInstance,
    E3, inferInstance, I3, inferInstance,
    halfSpaceFin3, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, finrank_E3,
    rho 2, fun _ ↦ 1, 2, 12, 1, 0, 2,
    by norm_num, by norm_num, by norm_num,
    contMDiff_rho 2, rho_pos (by norm_num),
    Filter.Eventually.of_forall (fun x ↦ le_of_eq (norm_mgradient_rho (by norm_num) x).symm),
    contMDiff_const, fun _ ↦ zero_le_one,
    Filter.Eventually.of_forall (fun x ↦ by simp [TauCeti.Manifold.mgradient_const]),
    by simpa [show (3 * (2 : ℝ) ^ 2) = 12 by norm_num] using
      hasDistributionalDivPLaplaceLowerBound_rho (c := 2) (by norm_num),
    phi0, contMDiff_phi0, hasCompactSupport_phi0,
    fun x _ ↦ (rho_pos (by norm_num) x).ne', ?_⟩
  rw [integral_phi0_sq_eq]
  exact integral_phi0_sq_pos

/-- Formal disproof of the fourth claimed generalized Hardy–Poincaré inequality (`Theorem4Stmt`)
in `arXiv:2411.07260`, using the open upper half-space `H₊ ⊂ ℝ³`, `ρ(x) = c ‖x‖`, `a = 1`,
`γ = 1`, `δ = 0`, `p = 2`, `C = 3 c²`, and a fixed smooth compactly supported bump `φ₀` for
sufficiently large `c`. -/
theorem theorem4_disproof : ¬ Theorem4Stmt := by
  intro hthm
  rw [theorem4Stmt_iff] at hthm
  let I0 : ℝ := ∫ y : E3, |bump0 y| ^ 2 ∂(volume : Measure E3)
  let J0 : ℝ := ∫ y : E3, ‖y‖ ^ 2 * ‖gradient bump0 y‖ ^ 2 ∂(volume : Measure E3)
  have hI0_pos : 0 < I0 := integral_phi0_sq_pos
  let c : ℝ := max 2 (J0 / I0 + 1)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hc_gt : J0 / I0 < c := lt_of_lt_of_le (lt_add_one (J0 / I0)) (le_max_right _ _)
  have hc_sq_gt : J0 / I0 < c ^ 2 := by
    have hc1 : 1 ≤ c := by linarith
    exact lt_of_lt_of_le hc_gt (le_self_pow₀ hc1 (by norm_num))
  have hineq := hthm E3 E3 I3 halfSpaceFin3 finrank_E3
    (rho c) (fun _ ↦ 1) c (3 * c ^ 2) 1 0 2
    hc_pos (by positivity) (by norm_num)
    (contMDiff_rho c) (rho_pos hc_pos)
    (Filter.Eventually.of_forall (fun x ↦ le_of_eq (norm_mgradient_rho hc_pos x).symm))
    contMDiff_const (fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall (fun x ↦ by simp [TauCeti.Manifold.mgradient_const]))
    (hasDistributionalDivPLaplaceLowerBound_rho hc_pos)
    0 phi0 contMDiff_phi0 hasCompactSupport_phi0
    (fun x _ ↦ (rho_pos hc_pos x).ne')
  have hLHS_simp :
      ∫ x : halfSpaceFin3, 1 * (rho c x) ^ ((0 : ℝ) - 0) * |phi0 x| ^ (2 : ℝ)
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = I0 := by
    have heq : (fun x : halfSpaceFin3 ↦ 1 * (rho c x) ^ ((0 : ℝ) - 0) * |phi0 x| ^ (2 : ℝ)) =
        fun x : halfSpaceFin3 ↦ |phi0 x| ^ (2 : ℝ) := by
      ext x
      simp [sub_self, Real.rpow_zero]
    rw [heq, integral_phi0_sq_eq]
  have hzero_term :
      ∫ x : halfSpaceFin3, (rho c x) ^ ((0 : ℝ) + 1) * |phi0 x| ^ (2 : ℝ) *
          inner ℝ (TauCeti.Manifold.mgradient I3 (fun _ : halfSpaceFin3 ↦ (1 : ℝ)) x)
            (TauCeti.Manifold.mgradient I3 (rho c) x)
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = 0 := by
    simp [TauCeti.Manifold.mgradient_const]
  have hRHS_simp :
      ∫ x : halfSpaceFin3, 1 * (rho c x) ^ ((0 : ℝ) + 2) *
          ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ (2 : ℝ) *
          ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = c ^ 4 * J0 := by
    have heq : (fun x : halfSpaceFin3 ↦
        1 * (rho c x) ^ ((0 : ℝ) + 2) *
          ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ (2 : ℝ) *
          ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)) =
        fun x : halfSpaceFin3 ↦
          c ^ 4 * (‖(x : E3)‖ ^ 2 * ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)) := by
      ext x
      rw [one_mul, zero_add, norm_mgradient_rho hc_pos x]
      have hp1 : (rho c x) ^ (2 : ℝ) = (c * ‖(x : E3)‖) ^ 2 := by norm_cast
      have hp2 : c ^ (2 : ℝ) = c ^ 2 := by norm_cast
      rw [hp1, hp2]
      ring
    rw [heq, integral_const_mul, integral_norm_pow_mul_grad_phi0_sq_eq 2]
  rw [hLHS_simp, hzero_term, mul_zero, add_zero, hRHS_simp] at hineq
  have hbound : (9 / 4 : ℝ) * c ^ 6 * I0 ≤
      ((3 * c ^ 2 + (1 + 0)) / 2 * c) ^ (2 : ℝ) * I0 := by
    have hcoeff : (3 / 2 : ℝ) * c ^ 3 ≤ (3 * c ^ 2 + (1 + 0)) / 2 * c := by nlinarith
    have hsq : ((3 / 2 : ℝ) * c ^ 3) ^ (2 : ℝ) ≤ ((3 * c ^ 2 + (1 + 0)) / 2 * c) ^ (2 : ℝ) := by
      norm_cast
      nlinarith [pow_pos hc_pos 3]
    have h94 : ((3 / 2 : ℝ) * c ^ 3) ^ (2 : ℝ) = (9 / 4 : ℝ) * c ^ 6 := by
      norm_cast
      ring
    rw [h94] at hsq
    exact mul_le_mul_of_nonneg_right hsq hI0_pos.le
  have hle : (9 / 4 : ℝ) * c ^ 6 * I0 ≤ c ^ 4 * J0 := hbound.trans hineq
  have hJ0_lt : J0 < c ^ 2 * I0 := (div_lt_iff₀ hI0_pos).mp hc_sq_gt
  nlinarith [pow_pos hc_pos 4, pow_pos hc_pos 6, hI0_pos]

/-- Formal disproof of the fifth claimed generalized Hardy–Poincaré inequality (`Theorem5Stmt`)
in `arXiv:2411.07260`, via the same `H₊ ⊂ ℝ³` family with `a₀ = 1`, `γ = 1`, `δ = 0`, `p = 2`,
and `C = 3 c²`. -/
theorem theorem5_disproof : ¬ Theorem5Stmt := by
  intro hthm
  rw [theorem5Stmt_iff] at hthm
  let I0 : ℝ := ∫ y : E3, |bump0 y| ^ 2 ∂(volume : Measure E3)
  let J0 : ℝ := ∫ y : E3, ‖y‖ ^ 2 * ‖gradient bump0 y‖ ^ 2 ∂(volume : Measure E3)
  have hI0_pos : 0 < I0 := integral_phi0_sq_pos
  let c : ℝ := max 2 (J0 / I0 + 1)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hc_gt : J0 / I0 < c := lt_of_lt_of_le (lt_add_one (J0 / I0)) (le_max_right _ _)
  have hc_sq_gt : J0 / I0 < c ^ 2 := by
    have hc1 : 1 ≤ c := by linarith
    exact lt_of_lt_of_le hc_gt (le_self_pow₀ hc1 (by norm_num))
  have hineq := hthm E3 E3 I3 halfSpaceFin3 finrank_E3
    (rho c) 1 c (3 * c ^ 2) 1 0 2
    hc_pos (by positivity) (by norm_num) zero_le_one
    (contMDiff_rho c) (rho_pos hc_pos)
    (Filter.Eventually.of_forall (fun x ↦ le_of_eq (norm_mgradient_rho hc_pos x).symm))
    (hasDistributionalDivPLaplaceLowerBound_rho hc_pos)
    0 phi0 contMDiff_phi0 hasCompactSupport_phi0
    (fun x _ ↦ (rho_pos hc_pos x).ne')
  have hLHS_simp :
      ∫ x : halfSpaceFin3, 1 * (rho c x) ^ ((0 : ℝ) - 0) * |phi0 x| ^ (2 : ℝ)
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = I0 := by
    have heq : (fun x : halfSpaceFin3 ↦ 1 * (rho c x) ^ ((0 : ℝ) - 0) * |phi0 x| ^ (2 : ℝ)) =
        fun x : halfSpaceFin3 ↦ |phi0 x| ^ (2 : ℝ) := by
      ext x
      simp [sub_self, Real.rpow_zero]
    rw [heq, integral_phi0_sq_eq]
  have hRHS_simp :
      ∫ x : halfSpaceFin3, 1 * (rho c x) ^ ((0 : ℝ) + 2) *
          ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ (2 : ℝ) *
          ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = c ^ 4 * J0 := by
    have heq : (fun x : halfSpaceFin3 ↦
        1 * (rho c x) ^ ((0 : ℝ) + 2) *
          ‖TauCeti.Manifold.mgradient I3 (rho c) x‖ ^ (2 : ℝ) *
          ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)) =
        fun x : halfSpaceFin3 ↦
          c ^ 4 * (‖(x : E3)‖ ^ 2 * ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)) := by
      ext x
      rw [one_mul, zero_add, norm_mgradient_rho hc_pos x]
      have hp1 : (rho c x) ^ (2 : ℝ) = (c * ‖(x : E3)‖) ^ 2 := by norm_cast
      have hp2 : c ^ (2 : ℝ) = c ^ 2 := by norm_cast
      rw [hp1, hp2]
      ring
    rw [heq, integral_const_mul, integral_norm_pow_mul_grad_phi0_sq_eq 2]
  rw [hLHS_simp, hRHS_simp] at hineq
  have hbound : (9 / 4 : ℝ) * c ^ 6 * I0 ≤
      ((3 * c ^ 2 + 0 + 1) / 2 * c) ^ (2 : ℝ) * I0 := by
    have hcoeff : (3 / 2 : ℝ) * c ^ 3 ≤ (3 * c ^ 2 + 0 + 1) / 2 * c := by nlinarith
    have hsq : ((3 / 2 : ℝ) * c ^ 3) ^ (2 : ℝ) ≤ ((3 * c ^ 2 + 0 + 1) / 2 * c) ^ (2 : ℝ) := by
      norm_cast
      nlinarith [pow_pos hc_pos 3]
    have h94 : ((3 / 2 : ℝ) * c ^ 3) ^ (2 : ℝ) = (9 / 4 : ℝ) * c ^ 6 := by
      norm_cast
      ring
    rw [h94] at hsq
    exact mul_le_mul_of_nonneg_right hsq hI0_pos.le
  have hle : (9 / 4 : ℝ) * c ^ 6 * I0 ≤ c ^ 4 * J0 := hbound.trans hineq
  have hJ0_lt : J0 < c ^ 2 * I0 := (div_lt_iff₀ hI0_pos).mp hc_sq_gt
  nlinarith [pow_pos hc_pos 4, pow_pos hc_pos 6, hI0_pos]

/-- Formal disproof of the sixth claimed generalized Hardy–Poincaré inequality (`Theorem6Stmt`)
in `arXiv:2411.07260`, using `H₊ ⊂ ℝ³`, `ρ(x) = c ‖x‖`, `β = 1`, `γ = 0`, `δ = 0`, `C = 3 c²`,
and `φ₀` for sufficiently large `c`. -/
theorem theorem6_disproof : ¬ Theorem6Stmt := by
  intro hthm
  rw [theorem6Stmt_iff] at hthm
  let I1 : ℝ := ∫ y : E3, ‖y‖ * |bump0 y| ^ 2 ∂(volume : Measure E3)
  let J1 : ℝ := ∫ y : E3, ‖y‖ ^ 3 * ‖gradient bump0 y‖ ^ 2 ∂(volume : Measure E3)
  have hI1_pos : 0 < I1 := integral_norm_mul_phi0_sq_pos
  let c : ℝ := max 2 (J1 / I1 + 1)
  have hc2 : 2 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := by linarith
  have hc_gt : J1 / I1 < c := lt_of_lt_of_le (lt_add_one (J1 / I1)) (le_max_right _ _)
  have hc_pow4_gt : J1 / I1 < c ^ 4 := by
    have hc1 : 1 ≤ c := by linarith
    exact lt_of_lt_of_le hc_gt (le_self_pow₀ hc1 (by norm_num))
  have hpow1 : (fun y : halfSpaceFin3 ↦ (rho c y) ^ (1 : ℝ)) = rho c := by
    ext y
    exact Real.rpow_one _
  have hineq := hthm E3 E3 I3 halfSpaceFin3 finrank_E3
    (rho c) c (3 * c ^ 2) 0 0 1
    hc_pos (by positivity) zero_le_one
    (contMDiff_rho c) (rho_pos hc_pos)
    (Filter.Eventually.of_forall (fun x ↦ le_of_eq (norm_mgradient_rho hc_pos x).symm))
    (Filter.Eventually.of_forall (fun x ↦ by
      rw [hpow1]
      exact real_inner_self_nonneg))
    (hasDistributionalDivPLaplaceLowerBound_rho_thm6 hc_pos)
    0 phi0 contMDiff_phi0 hasCompactSupport_phi0
    (fun x _ ↦ (rho_pos hc_pos x).ne')
  have hLHS_simp :
      ∫ x : halfSpaceFin3, (rho c x) ^ ((0 : ℝ) + 1 - 0) * |phi0 x| ^ 2
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = c * I1 := by
    have heq : (fun x : halfSpaceFin3 ↦ (rho c x) ^ ((0 : ℝ) + 1 - 0) * |phi0 x| ^ 2) =
        fun x : halfSpaceFin3 ↦ c * (‖(x : E3)‖ * |phi0 x| ^ (2 : ℝ)) := by
      ext x
      have h1 : ((0 : ℝ) + 1 - 0) = 1 := by norm_num
      rw [h1, Real.rpow_one, rho]
      have hsq : |phi0 x| ^ (2 : ℕ) = |phi0 x| ^ (2 : ℝ) := by norm_cast
      rw [hsq]
      ring
    rw [heq, integral_const_mul, integral_norm_mul_phi0_sq_eq]
  have hsecond_nonneg :
      0 ≤ ((3 * c ^ 2 + 0 + 0) / 2 * c) * 1 *
        ∫ x : halfSpaceFin3, (rho c x) ^ ((0 : ℝ) + 1 + 1) * |phi0 x| ^ 2
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 := by
    refine mul_nonneg (by positivity) (integral_nonneg fun x ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (rho_pos hc_pos x).le _) (sq_nonneg _)
  have hRHS_simp :
      ∫ x : halfSpaceFin3, (rho c x) ^ ((0 : ℝ) + 1 + 2) *
          ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ 2
          ∂TauCeti.riemannianVolume I3 halfSpaceFin3 = c ^ 3 * J1 := by
    have heq : (fun x : halfSpaceFin3 ↦
        (rho c x) ^ ((0 : ℝ) + 1 + 2) * ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ 2) =
        fun x : halfSpaceFin3 ↦
          c ^ 3 * (‖(x : E3)‖ ^ 3 * ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ)) := by
      ext x
      have h3 : ((0 : ℝ) + 1 + 2) = (3 : ℝ) := by norm_num
      rw [h3]
      have hp3 : (rho c x) ^ (3 : ℝ) = (c * ‖(x : E3)‖) ^ 3 := by norm_cast
      have hsq : ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℕ) =
          ‖TauCeti.Manifold.mgradient I3 phi0 x‖ ^ (2 : ℝ) := by norm_cast
      rw [hp3, hsq]
      ring
    rw [heq, integral_const_mul, integral_norm_pow_mul_grad_phi0_sq_eq 3]
  rw [hLHS_simp, hRHS_simp] at hineq
  have hle : ((3 * c ^ 2 + 0 + 0) / 2 * c) ^ 2 * (c * I1) ≤ c ^ 3 * J1 := by linarith
  have h94 : ((3 * c ^ 2 + 0 + 0) / 2 * c) ^ 2 * (c * I1) = (9 / 4 : ℝ) * c ^ 7 * I1 := by
    ring
  rw [h94] at hle
  have hJ1_lt : J1 < c ^ 4 * I1 := (div_lt_iff₀ hI1_pos).mp hc_pow4_gt
  nlinarith [pow_pos hc_pos 3, pow_pos hc_pos 7, hI1_pos]

end HalfSpace

end Papers.arxiv_2411_07260
