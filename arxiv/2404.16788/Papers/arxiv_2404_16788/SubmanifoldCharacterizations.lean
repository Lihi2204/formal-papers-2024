module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Rectifying submanifolds of Riemannian manifolds with anti-torqued axis",
   arXiv:2404.16788, https://arxiv.org/abs/2404.16788v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16788.Defs

import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Characterizations of Submanifolds by Anti-Torqued and Torqued Vector Fields

Formalization of Section 4 of Aydin, Mihai, and Özgür, *"Rectifying
submanifolds of Riemannian manifolds with anti-torqued axis"* (`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.antiTorqued_tangential_eq_zero_parallel_umbilic` (Theorem 4.1(1)):
  if $V$ is a unit anti-torqued vector field on $N$ and $V^\top = 0$ identically on $M$, then
  $V^\perp$ is normal-parallel and an umbilical direction ($A_{V^\perp} = -(f \circ \varphi)
  \mathrm{Id}$).
- `Papers.arxiv_2404_16788.antiTorqued_normal_eq_zero_det_shape_and_curvature` (Theorem 4.1(2)):
  if $V$ is a unit anti-torqued vector field on $N$ and $V^\perp = 0$ identically on $M$, then
  $V^\top$ is unit anti-torqued on $M$, $h(X, V^\top) = 0$, $\det(A_\xi) = 0$ for every normal
  vector $\xi$, and $\widetilde{R}(d\varphi u, d\varphi w)\,d\varphi V^\top =
  d\varphi(R(u, w) V^\top)$ (yielding Eq. (14)).
- `Papers.arxiv_2404_16788.totallyUmbilical_of_codim_one_of_antiTorqued_tangential_eq_zero`
  (Corollary 4.2): every hypersurface in $N$ on which $V^\top = 0$ identically is totally
  umbilical.
- `Papers.arxiv_2404_16788.shapeOperator_det_eq_zero_of_rectifying_hypersurface` (Corollary 4.4):
  for any rectifying hypersurface with axis $V$, every normal shape operator vanishes and has
  determinant zero.
- `Papers.arxiv_2404_16788.torqued_normal_eq_zero_torqued_and_det_zero` (Proposition 4.7(1),
  unconditional part): if $V$ is torqued with $(f, \omega)$ and $V^\perp = 0$ on $M$, then
  $V^\top$ is torqued on $M$ with generating 1-form $\omega \circ d\varphi$, $h(u, V^\top) = 0$,
  and $\det(A_\xi) = 0$ for every normal vector $\xi$ whenever $\dim M \ge 1$.
- `Papers.arxiv_2404_16788.torqued_normal_eq_zero_concircular_and_det_zero` (Proposition 4.7(1),
  repaired concircular part): if in addition $\omega$ vanishes on $TM$ ($W^\top = 0$), then
  $V^\top$ is concircular on $M$ and $\det(A_\xi) = 0$ for every normal vector $\xi$.
- `Papers.arxiv_2404_16788.torqued_tangential_eq_zero_umbilic_and_normalCovDeriv`
  (Proposition 4.7(2)): if $V$ is torqued and $V^\top = 0$ on $M$, then $V^\perp$ is an umbilical
  direction and $D_X V^\perp = \langle W^\top, X \rangle V^\perp$, so $D_X V^\perp = 0$ for
  $X \perp W^\top$ and $D_{W^\top} V^\perp = \|W^\top\|^2 V^\perp$.

## Source correspondence (`main.tex`)

- Theorem 4.1:
  `antiTorqued_tangential_eq_zero_parallel_umbilic`,
  `antiTorqued_normal_eq_zero_det_shape_and_curvature`.
- Corollary 4.2:
  `totallyUmbilical_of_codim_one_of_antiTorqued_tangential_eq_zero`.
- Corollary 4.4:
  `shapeOperator_det_eq_zero_of_rectifying_hypersurface`.
- Eq. (14) (lines 412–419):
  `antiTorqued_normal_eq_zero_sectional_numerator`.
- Proposition 4.7:
  `torqued_normal_eq_zero_torqued_and_det_zero`,
  `torqued_normal_eq_zero_concircular_and_det_zero`,
  `torqued_tangential_eq_zero_umbilic_and_normalCovDeriv`.

## Formalization Notes

Proposition 4.7(1) omits the condition that the tangential part
$W^\top$ of the Riesz dual $W$ of $\omega$ vanishes on $M$ (i.e. $\omega$ vanishes on $TM$),
which is required for $V^\top$ to be concircular (whereas $h(u, V^\top) = 0$ and $\det(A_\xi) = 0$
hold unconditionally when $V^\perp = 0$); see `README.md#formalization-notes` and
`ErrataCounterexamples.lean` (`counterexample_prop_4_7_item1`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module Set VectorField
open PaperLib.Geometry.Riemannian
open Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2404_16788

section SubmanifoldSection

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)] in
/-- Helper: smoothness of the pullback section `x ↦ V (φ x)` along a `C^∞` map `φ`. -/
private theorem contMDiff_pullback_section (φ : C^∞⟮I, M; J, N⟯)
    {V : Π y : N, TangentSpace J y} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (V (φ x))) := fun x ↦
  ((Bundle.Pullback.contMDiffAt_iff φ φ.contMDiff.contMDiffAt).mpr
    ⟨contMDiffAt_id, (hV (φ x)).comp x φ.contMDiff.contMDiffAt⟩).contMDiffWithinAt

/-- Helper: if an endomorphism of a finite-dimensional real vector space kills a nonzero vector,
its determinant is zero. -/
private theorem linearMap_det_eq_zero_of_apply_eq_zero
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : W →ₗ[ℝ] W) {v : W} (hv : v ≠ 0) (hLv : L v = 0) :
    LinearMap.det L = 0 := by
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  apply hv
  rw [← Submodule.mem_bot (R := ℝ), ← hbot]
  exact hLv

omit [I.Boundaryless] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Helper: extend any tangent vector `u ∈ T_x M` to a globally smooth vector field on `M`. -/
private theorem exists_contMDiff_section_eq {x : M} (u : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧ X x = u := by
  obtain ⟨s, hs, hsX⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) I E u
  have hs_int : interior s ∈ 𝓝 x := interior_mem_nhds.mpr hs
  obtain ⟨χ, hχ_sub, _⟩ :=
    (SmoothBumpFunction.nhds_basis_support (I := I) (c := x) hs_int).mem_iff.mp hs_int
  refine ⟨fun y ↦ χ y • FiberBundle.extend E u y, fun y ↦ ?_, by simp⟩
  by_cases hy : y ∈ interior s
  · exact χ.contMDiffAt.smul_section
      ((hsX y (interior_subset hy)).contMDiffAt
        (Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset))
  · have hzero : (fun z ↦ TotalSpace.mk' E z (χ z • FiberBundle.extend E u z)) =ᶠ[𝓝 y]
        fun z ↦ TotalSpace.mk' E z 0 := by
      have hnot_tsupp : y ∉ tsupport χ := fun hmem ↦ hy (hχ_sub hmem)
      filter_upwards [(isClosed_closure.isOpen_compl).mem_nhds hnot_tsupp] with z hz
      have hχz : χ z = 0 := Function.notMem_support.mp fun hsup ↦ hz (subset_closure hsup)
      simp [hχz]
    exact (contMDiff_zeroSection ℝ (TangentSpace I) y).congr_of_eventuallyEq hzero

/-! ### 1. Characterizations via anti-torqued vector fields (Theorem 4.1, Corollaries 4.2 & 4.4) -/

omit [T2Space N] in
/-- **Theorem 4.1(1)**: Let $V$ be a smooth unit anti-torqued
vector field on $N$ with conformal scalar $f$, and let $\varphi : M \to N$ be a smooth isometric
immersion. If the tangential component $V^\top = 0$ identically on $M$, then $V^\perp$ is
normal-parallel (`IsNormalParallel`) and an umbilical direction (`IsUmbilicalDirection`), with
shape operator $A_{V^\perp} = -(f \circ \varphi) \mathrm{Id}$. -/
theorem antiTorqued_tangential_eq_zero_parallel_umbilic
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    {f : N → ℝ} (hV : IsAntiTorquedField J V f)
    (htan : ∀ x : M, tangentialVector I J φ x (V (φ x)) = 0) :
    let V_norm : Π x : M, TangentSpace J (φ x) :=
      fun x ↦ immersionNormalPart I J φ x (V (φ x))
    IsNormalParallel I J φ V_norm ∧
      IsUmbilicalDirection I J φ V_norm ∧
      ∀ x : M, immersionShapeOperator I J φ x (V_norm x) = (-f (φ x)) • LinearMap.id := by
  intro V_norm
  have ⟨_, _, _, _⟩ : IsManifold I 2 M ∧ IsManifold J 2 N ∧
      IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) ∧
      IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    ⟨IsManifold.of_le (n := ∞) (by simp), IsManifold.of_le (n := ∞) (by simp),
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp),
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)⟩
  have hV_eq : ∀ x : M, V_norm x = V (φ x) := fun x ↦ by
    have horth := (tangentialVector_eq_zero_iff_mem_orthogonal).mp (htan x)
    exact immersionNormalPart_of_mem_orthogonal horth
  have hV_norm_sm : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (V_norm x)) :=
    (contMDiff_pullback_section φ hV_sm).congr fun x ↦ congrArg
      (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x) (hV_eq x)
  have hmain : ∀ (x : M) (u : TangentSpace I x),
      normalCovDeriv I J φ V_norm x u = 0 ∧
        immersionShapeOperator I J φ x (V_norm x) u = (-f (φ x)) • u := by
    intro x u
    have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ
      ((hV_norm_sm x).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y ↦ immersionNormalPart_mem_orthogonal φ y (V (φ y))) u
    have hpb : pullbackCovDeriv I J φ V_norm x u =
        (leviCivitaConnection J N) V (φ x) (mfderiv I J φ x u) := by
      have heq : V_norm = fun y ↦ V (φ y) := funext hV_eq
      rw [heq, pullbackCovDeriv_def, pullback_comp_apply (leviCivitaConnection J N) φ
        (φ.contMDiff.mdifferentiable (by simp) x) ((hV_sm (φ x)).mdifferentiableAt (by simp)) u]
    have hinner0 : inner ℝ (mfderiv I J φ x u) (V (φ x)) = 0 := by
      rw [← hV_eq x, real_inner_comm]
      exact inner_immersionNormalPart_mfderiv_eq_zero φ x (V (φ x)) u
    rw [hpb, hV.leviCivitaConnection_apply (φ x) (mfderiv I J φ x u), hinner0, zero_smul,
      sub_zero, ← map_smul] at hwein
    have htan_proj := congrArg (tangentialPart I J φ x) hwein
    rw [tangentialPart_mfderiv, tangentialPart_add, tangentialPart_neg, tangentialPart_mfderiv,
      tangentialPart_of_mem_orthogonal (normalCovDeriv_mem_orthogonal φ V_norm x u),
      add_zero] at htan_proj
    have hA : immersionShapeOperator I J φ x (V_norm x) u = (-f (φ x)) • u := by
      apply hφ.mfderiv_injective x
      rw [neg_smul, map_neg, ← neg_inj, neg_neg]
      exact htan_proj.symm
    have hnorm_proj := congrArg (immersionNormalPart I J φ x) hwein
    rw [immersionNormalPart_mfderiv, immersionNormalPart_add, immersionNormalPart_neg,
      immersionNormalPart_mfderiv, neg_zero, zero_add, immersionNormalPart_of_mem_orthogonal
        (normalCovDeriv_mem_orthogonal φ V_norm x u)] at hnorm_proj
    exact ⟨hnorm_proj.symm, hA⟩
  exact ⟨isNormalParallel_iff.mpr fun x u ↦ (hmain x u).1,
    isUmbilicalDirection_iff.mpr fun x ↦
      isUmbilicalDirectionAt_iff.mpr ⟨-f (φ x), LinearMap.ext fun u ↦ (hmain x u).2⟩,
    fun x ↦ LinearMap.ext fun u ↦ (hmain x u).2⟩

/-- **Theorem 4.1(2)**: Let $V$ be a smooth unit anti-torqued
vector field on $N$ with conformal scalar $f$, and let $\varphi : M \to N$ be a smooth isometric
immersion. If the normal component $V^\perp = 0$ identically on $M$, then:
1. $V^\top$ is a smooth unit anti-torqued vector field on $M$ with conformal scalar
   $f \circ \varphi$;
2. $h(u, V^\top(x)) = 0$ for all $x \in M$ and $u \in T_x M$, so $\det(A_\xi) = 0$ for every normal
   vector $\xi \in (d\varphi_x(T_x M))^\perp$ whenever $\dim M \ge 1$;
3. $\widetilde{R}(d\varphi_x u, d\varphi_x w)\,d\varphi_x(V^\top(x)) =
     d\varphi_x(R^M_x(u, w)\,V^\top(x))$
   for all $x \in M$ and $u, w \in T_x M$. -/
theorem antiTorqued_normal_eq_zero_det_shape_and_curvature
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    (hV_unit : ∀ y : N, ‖V y‖ = 1)
    {f : N → ℝ} (hV : IsAntiTorquedField J V f)
    (hnorm : ∀ x : M, immersionNormalPart I J φ x (V (φ x)) = 0) :
    let V_tan : Π x : M, TangentSpace I x :=
      fun x ↦ tangentialVector I J φ x (V (φ x))
    (∀ x : M, ‖V_tan x‖ = 1) ∧
      IsAntiTorquedField I V_tan (f ∘ φ) ∧
      (∀ (x : M) (u : TangentSpace I x),
        manifoldSecondFundamentalForm I J φ x u (V_tan x) = 0) ∧
      (∀ (x : M) (ξ : TangentSpace J (φ x)),
        ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
        immersionShapeOperator I J φ x ξ (V_tan x) = 0) ∧
      (1 ≤ Module.finrank ℝ E →
        ∀ (x : M) (ξ : TangentSpace J (φ x)),
          ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
          LinearMap.det (immersionShapeOperator I J φ x ξ) = 0) ∧
      (∀ (x : M) (u w : TangentSpace I x),
        (leviCivitaConnection J N).curvatureTensor (φ x)
            (mfderiv I J φ x u) (mfderiv I J φ x w) (mfderiv I J φ x (V_tan x)) =
          mfderiv I J φ x ((leviCivitaConnection I M).curvatureTensor x u w (V_tan x))) := by
  intro V_tan
  have hM2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hN2 : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have hR1 : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hR2 : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmf_V : ∀ x : M, mfderiv I J φ x (V_tan x) = V (φ x) := fun x ↦ by
    have hsplit := mfderiv_tangentialVector_add_immersionNormalPart hφ x (V (φ x))
    rw [hnorm x, add_zero] at hsplit
    exact hsplit
  have hV_tan_unit : ∀ x : M, ‖V_tan x‖ = 1 := fun x ↦ by
    have hsq := norm_sq_eq_norm_sq_tangentialVector_add_immersionNormalPart hφ x (V (φ x))
    rw [hV_unit (φ x), hnorm x, norm_zero] at hsq
    have hsq1 : ‖V_tan x‖ ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq1 with h1 | hneg1
    · exact h1
    · linarith [norm_nonneg (V_tan x)]
  have hV_tan_ne : ∀ x : M, V_tan x ≠ 0 := fun x h0 ↦ by
    have h1 := hV_tan_unit x
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hV_tan_sm : CMDiff ∞ (T% V_tan) := fun x ↦
    (contMDiffOn_tangentialVector_apply φ isOpen_univ
      (contMDiff_pullback_section φ hV_sm).contMDiffOn x (mem_univ x)).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))
  have hgauss_split : ∀ (x : M) (u : TangentSpace I x),
      leviCivitaConnection I M V_tan x u =
        f (φ x) • (u - inner ℝ u (V_tan x) • V_tan x) ∧
      manifoldSecondFundamentalForm I J φ x u (V_tan x) = 0 := by
    intro x u
    have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (hφ.of_le (by simp)) ((hV_tan_sm x).mdifferentiableAt (by simp)) u
    have hpb : pullbackCovDeriv I J φ (fun y ↦ mfderiv I J φ y (V_tan y)) x u =
        (leviCivitaConnection J N) V (φ x) (mfderiv I J φ x u) := by
      have heq : (fun y ↦ mfderiv I J φ y (V_tan y)) = fun y ↦ V (φ y) := funext hmf_V
      rw [heq, pullbackCovDeriv_def, pullback_comp_apply (leviCivitaConnection J N) φ
        (φ.contMDiff.mdifferentiable (by simp) x) ((hV_sm (φ x)).mdifferentiableAt (by simp)) u]
    rw [hpb, hV.leviCivitaConnection_apply (φ x) (mfderiv I J φ x u), ← hmf_V x,
      hφ.inner_mfderiv, ← map_smul, ← map_sub, ← map_smul] at hgauss
    have htan_proj := congrArg (tangentialPart I J φ x) hgauss
    rw [tangentialPart_mfderiv, tangentialPart_add, tangentialPart_mfderiv,
      tangentialPart_of_mem_orthogonal (manifoldSecondFundamentalForm_mem_orthogonal φ x u _),
      add_zero] at htan_proj
    have hnorm_proj := congrArg (immersionNormalPart I J φ x) hgauss
    rw [immersionNormalPart_mfderiv, immersionNormalPart_add, immersionNormalPart_mfderiv,
      zero_add, immersionNormalPart_of_mem_orthogonal
        (manifoldSecondFundamentalForm_mem_orthogonal φ x u _)] at hnorm_proj
    exact ⟨hφ.mfderiv_injective x htan_proj.symm, hnorm_proj.symm⟩
  have hAT_tan : IsAntiTorquedField I V_tan (f ∘ φ) :=
    (isAntiTorquedField_iff _ _ _).mpr ⟨hV_tan_ne, fun x u ↦ (hgauss_split x u).1⟩
  have hII_zero : ∀ (x : M) (u : TangentSpace I x),
      manifoldSecondFundamentalForm I J φ x u (V_tan x) = 0 :=
    fun x u ↦ (hgauss_split x u).2
  have hA_zero : ∀ (x : M) (ξ : TangentSpace J (φ x)),
      ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
      immersionShapeOperator I J φ x ξ (V_tan x) = 0 := by
    intro x ξ _
    have hφ2 : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
    apply ext_inner_right ℝ; intro w
    rw [inner_immersionShapeOperator_apply hφ2,
      manifoldSecondFundamentalForm_symm hφ2 (V_tan x) w, hII_zero x w, inner_zero_left,
      inner_zero_left]
  have hdet_zero : 1 ≤ Module.finrank ℝ E →
      ∀ (x : M) (ξ : TangentSpace J (φ x)),
        ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
        LinearMap.det (immersionShapeOperator I J φ x ξ) = 0 := fun _ x ξ hξ ↦
    linearMap_det_eq_zero_of_apply_eq_zero _ (hV_tan_ne x) (hA_zero x ξ hξ)
  have hcurv : ∀ (x : M) (u w : TangentSpace I x),
      (leviCivitaConnection J N).curvatureTensor (φ x)
          (mfderiv I J φ x u) (mfderiv I J φ x w) (mfderiv I J φ x (V_tan x)) =
        mfderiv I J φ x ((leviCivitaConnection I M).curvatureTensor x u w (V_tan x)) := by
    intro x u w
    have hφ2 : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
    obtain ⟨X, hX, hX_self⟩ := exists_contMDiff_section_eq (I := I) u
    obtain ⟨Y, hY, hY_self⟩ := exists_contMDiff_section_eq (I := I) w
    have hfull := curvatureTensor_ambient_mfderiv_eq hφ x hX hY hV_tan_sm
    have hII_YV : manifoldSecondFundamentalForm I J φ x (Y x) (V_tan x) = 0 :=
      hII_zero x (Y x)
    have hII_XV : manifoldSecondFundamentalForm I J φ x (X x) (V_tan x) = 0 :=
      hII_zero x (X x)
    have hII_br : manifoldSecondFundamentalForm I J φ x (mlieBracket I X Y x) (V_tan x) = 0 :=
      hII_zero x (mlieBracket I X Y x)
    have hD_YV : normalCovDeriv I J φ
        (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (V_tan y)) x (X x) = 0 := by
      have hsec : (fun y ↦ manifoldSecondFundamentalForm I J φ y (Y y) (V_tan y)) = 0 :=
        funext fun y ↦ hII_zero y (Y y)
      rw [hsec, normalCovDeriv_zero_section]
    have hD_XV : normalCovDeriv I J φ
        (fun y ↦ manifoldSecondFundamentalForm I J φ y (X y) (V_tan y)) x (Y x) = 0 := by
      have hsec : (fun y ↦ manifoldSecondFundamentalForm I J φ y (X y) (V_tan y)) = 0 :=
        funext fun y ↦ hII_zero y (X y)
      rw [hsec, normalCovDeriv_zero_section]
    have hII_cov :
        manifoldSecondFundamentalForm I J φ x (X x) (leviCivitaConnection I M V_tan x (Y x)) -
          manifoldSecondFundamentalForm I J φ x (Y x) (leviCivitaConnection I M V_tan x (X x)) =
          0 := by
      rw [(hgauss_split x (Y x)).1, (hgauss_split x (X x)).1,
        sub_eq_add_neg (Y x), sub_eq_add_neg (X x),
        manifoldSecondFundamentalForm_smul_right hφ2,
        manifoldSecondFundamentalForm_smul_right hφ2,
        manifoldSecondFundamentalForm_add_right hφ2,
        manifoldSecondFundamentalForm_add_right hφ2,
        ← neg_one_smul ℝ (inner ℝ (Y x) (V_tan x) • V_tan x),
        ← neg_one_smul ℝ (inner ℝ (X x) (V_tan x) • V_tan x),
        manifoldSecondFundamentalForm_smul_right hφ2,
        manifoldSecondFundamentalForm_smul_right hφ2,
        manifoldSecondFundamentalForm_smul_right hφ2,
        manifoldSecondFundamentalForm_smul_right hφ2,
        hII_zero x (X x), hII_zero x (Y x), smul_zero, smul_zero, add_zero, smul_zero, smul_zero,
        add_zero, manifoldSecondFundamentalForm_symm hφ2 (X x) (Y x), sub_self]
    rw [hII_YV, hII_XV, hII_br, hD_YV, hD_XV, hX_self, hY_self] at hfull
    rw [hfull]
    rw [immersionShapeOperator_zero, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero,
      add_zero, sub_zero, add_zero, sub_zero]
    have hcov0 :
        manifoldSecondFundamentalForm I J φ x u (leviCivitaConnection I M V_tan x w) -
          manifoldSecondFundamentalForm I J φ x w (leviCivitaConnection I M V_tan x u) = 0 := by
      simpa [hX_self, hY_self] using hII_cov
    rw [add_sub_assoc, hcov0, add_zero]
  exact ⟨hV_tan_unit, hAT_tan, hII_zero, hA_zero, hdet_zero, hcurv⟩

/-- **Eq. (14) (lines 412–419)**: Under the hypotheses of Theorem 4.1(2),
$\tilde{g}(\widetilde{R}(d\varphi X, d\varphi V^\top) d\varphi V^\top, d\varphi X) =
g(R(X, V^\top) V^\top, X)$ for every $X \in T_x M$. -/
theorem antiTorqued_normal_eq_zero_sectional_numerator
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    (hV_unit : ∀ y : N, ‖V y‖ = 1)
    {f : N → ℝ} (hV : IsAntiTorquedField J V f)
    (hnorm : ∀ x : M, immersionNormalPart I J φ x (V (φ x)) = 0)
    (x : M) (u : TangentSpace I x) :
    let V_tan := tangentialVector I J φ x (V (φ x))
    inner ℝ ((leviCivitaConnection J N).curvatureTensor (φ x)
        (mfderiv I J φ x u) (mfderiv I J φ x V_tan) (mfderiv I J φ x V_tan))
        (mfderiv I J φ x u) =
      inner ℝ ((leviCivitaConnection I M).curvatureTensor x u V_tan V_tan) u := by
  intro V_tan
  obtain ⟨_, _, _, _, _, hcurv⟩ :=
    antiTorqued_normal_eq_zero_det_shape_and_curvature hφ hV_sm hV_unit hV hnorm
  rw [hcurv x u V_tan, hφ.inner_mfderiv]

omit [T2Space N] in
/-- **Corollary 4.2**: Let $V$ be a smooth unit anti-torqued vector field
on $N$. Every hypersurface $\varphi : M \to N$ ($\dim N = \dim M + 1$) on which the tangential
component $V^\top = 0$ identically is totally umbilical (`IsTotallyUmbilical`). -/
theorem totallyUmbilical_of_codim_one_of_antiTorqued_tangential_eq_zero
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    {f : N → ℝ} (hV : IsAntiTorquedField J V f)
    (htan : ∀ x : M, tangentialVector I J φ x (V (φ x)) = 0) :
    IsTotallyUmbilical I J φ := by
  obtain ⟨_, humb, _⟩ := antiTorqued_tangential_eq_zero_parallel_umbilic hφ hV_sm hV htan
  refine isTotallyUmbilical_of_codim_one (r := 2) (hφ.of_le (by simp)) hcodim
    (isNormalSection_iff.mpr fun x ↦
      immersionNormalPart_mem_orthogonal (I := I) (J := J) φ x (V (φ x)))
    (fun x h0 ↦ ?_) humb
  have hsplit := mfderiv_tangentialVector_add_immersionNormalPart hφ x (V (φ x))
  rw [htan x, map_zero, zero_add, h0] at hsplit
  exact hV.ne_zero (φ x) hsplit.symm

omit [T2Space N] in
/-- **Corollary 4.4**: Let $V$ be a vector field on $N$ and let
$\varphi : M \to N$ be a $C^2$ rectifying hypersurface ($\dim N = \dim M + 1$) with axis $V$.
Then every normal shape operator $A_\xi$ vanishes identically and has $\det(A_\xi) = 0$
whenever $\dim M \ge 1$. -/
theorem shapeOperator_det_eq_zero_of_rectifying_hypersurface
    {φ : M → N} (hφ : IsIsometricImmersion I J 2 φ)
    (hcodim : Module.finrank ℝ F = Module.finrank ℝ E + 1)
    {V : Π y : N, TangentSpace J y} (hrect : IsRectifyingSubmanifold I J V φ) :
    (∀ (x : M) (ξ : TangentSpace J (φ x)),
      ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
      immersionShapeOperator I J φ x ξ = 0) ∧
    (1 ≤ Module.finrank ℝ E →
      ∀ (x : M) (ξ : TangentSpace J (φ x)),
        ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
        LinearMap.det (immersionShapeOperator I J φ x ξ) = 0) := by
  have hφ2 : ∀ x : M, ContMDiffAt I J 2 φ x := fun _ ↦ hφ.contMDiff.contMDiffAt
  obtain ⟨_, hperp_ne, hA_perp⟩ :=
    (isRectifyingSubmanifold_iff_immersionShapeOperator_eq_zero hφ2).mp hrect
  have hA_all : ∀ (x : M) (ξ : TangentSpace J (φ x)),
      ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
      immersionShapeOperator I J φ x ξ = 0 := by
    intro x ξ hξ
    let K := LinearMap.range (mfderiv I J φ x).toLinearMap
    have hsum := Submodule.finrank_add_finrank_orthogonal K
    rw [LinearMap.finrank_range_of_inj (hφ.mfderiv_injective x)] at hsum
    change Module.finrank ℝ E + Module.finrank ℝ Kᗮ = Module.finrank ℝ F at hsum
    rw [hcodim] at hsum
    have hdimK : Module.finrank ℝ Kᗮ = 1 := by omega
    let v₀ : Kᗮ := ⟨immersionNormalPart I J φ x (V (φ x)),
      immersionNormalPart_mem_orthogonal φ x (V (φ x))⟩
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ hperp_ne x (congrArg Subtype.val h)
    have htop : (ℝ ∙ v₀) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_ne, hdimK])
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨ξ, hξ⟩ : Kᗮ) ∈ _ by rw [htop]; trivial)
    have hξ_eq : ξ = c • immersionNormalPart I J φ x (V (φ x)) :=
      (congrArg Subtype.val hc).symm
    rw [hξ_eq, immersionShapeOperator_smul, hA_perp x, smul_zero]
  refine ⟨hA_all, fun hdimE x ξ hξ ↦ ?_⟩
  have hpos : 0 < Module.finrank ℝ (TangentSpace I x) := by
    change 0 < Module.finrank ℝ E; omega
  let _ : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
  refine linearMap_det_eq_zero_of_apply_eq_zero _ hv ?_
  rw [hA_all x ξ hξ, LinearMap.zero_apply]

/-! ### 2. Characterizations via torqued vector fields (Proposition 4.7) -/

omit [T2Space N] in
/-- **Proposition 4.7(1) (unconditional part)**: Let $V$ be a smooth torqued vector field on $N$
with conformal scalar $f$ and generating 1-form $\omega$, and let $\varphi : M \to N$ be a smooth
isometric immersion. If $V^\perp = 0$ identically on $M$, then $V^\top$ is a torqued vector field
on $M$ with conformal scalar $f \circ \varphi$ and generating 1-form $\omega \circ d\varphi$,
$h(u, V^\top(x)) = 0$ for all $u \in T_x M$, and $\det(A_\xi) = 0$ for every normal vector $\xi$
whenever $\dim M \ge 1$ (without requiring $\omega|_{TM} = 0$). -/
theorem torqued_normal_eq_zero_torqued_and_det_zero
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    {f : N → ℝ} {«ω» : Π y : N, TangentSpace J y →L[ℝ] ℝ}
    (hV : IsTorquedField J V f «ω»)
    (hnorm : ∀ x : M, immersionNormalPart I J φ x (V (φ x)) = 0) :
    let V_tan : Π x : M, TangentSpace I x :=
      fun x ↦ tangentialVector I J φ x (V (φ x))
    let ω_tan : Π x : M, TangentSpace I x →L[ℝ] ℝ :=
      fun x ↦ («ω» (φ x)).comp (mfderiv I J φ x)
    IsTorquedField I V_tan (f ∘ φ) ω_tan ∧
      (∀ (x : M) (u : TangentSpace I x),
        manifoldSecondFundamentalForm I J φ x u (V_tan x) = 0) ∧
      (1 ≤ Module.finrank ℝ E →
        ∀ (x : M) (ξ : TangentSpace J (φ x)),
          ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
          LinearMap.det (immersionShapeOperator I J φ x ξ) = 0) := by
  intro V_tan ω_tan
  have hM2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hN2 : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  have hR1 : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hR2 : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmf_V : ∀ x : M, mfderiv I J φ x (V_tan x) = V (φ x) := fun x ↦ by
    have hsplit := mfderiv_tangentialVector_add_immersionNormalPart hφ x (V (φ x))
    rw [hnorm x, add_zero] at hsplit
    exact hsplit
  have hV_tan_ne : ∀ x : M, V_tan x ≠ 0 := fun x h0 ↦
    hV.ne_zero (φ x) (by rw [← hmf_V x, h0, map_zero])
  have hV_tan_sm : CMDiff ∞ (T% V_tan) := fun x ↦
    (contMDiffOn_tangentialVector_apply φ isOpen_univ
      (contMDiff_pullback_section φ hV_sm).contMDiffOn x (mem_univ x)).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))
  have hgauss_split : ∀ (x : M) (u : TangentSpace I x),
      leviCivitaConnection I M V_tan x u =
        f (φ x) • u + ω_tan x u • V_tan x ∧
      manifoldSecondFundamentalForm I J φ x u (V_tan x) = 0 := by
    intro x u
    have hgauss := pullback_leviCivitaConnection_mfderiv_eq_add_manifoldSecondFundamentalForm
      (hφ.of_le (by simp)) ((hV_tan_sm x).mdifferentiableAt (by simp)) u
    have hpb : pullbackCovDeriv I J φ (fun y ↦ mfderiv I J φ y (V_tan y)) x u =
        (leviCivitaConnection J N) V (φ x) (mfderiv I J φ x u) := by
      have heq : (fun y ↦ mfderiv I J φ y (V_tan y)) = fun y ↦ V (φ y) := funext hmf_V
      rw [heq, pullbackCovDeriv_def, pullback_comp_apply (leviCivitaConnection J N) φ
        (φ.contMDiff.mdifferentiable (by simp) x) ((hV_sm (φ x)).mdifferentiableAt (by simp)) u]
    rw [hpb, (isTorseFormingField_iff _ _ _ _).mp hV.isTorseFormingField (φ x) (mfderiv I J φ x u),
      ← hmf_V x, ← map_smul, ← map_smul, ← map_add] at hgauss
    have htan_proj := congrArg (tangentialPart I J φ x) hgauss
    rw [tangentialPart_mfderiv, tangentialPart_add, tangentialPart_mfderiv,
      tangentialPart_of_mem_orthogonal (manifoldSecondFundamentalForm_mem_orthogonal φ x u _),
      add_zero] at htan_proj
    have hnorm_proj := congrArg (immersionNormalPart I J φ x) hgauss
    rw [immersionNormalPart_mfderiv, immersionNormalPart_add, immersionNormalPart_mfderiv,
      zero_add, immersionNormalPart_of_mem_orthogonal
        (manifoldSecondFundamentalForm_mem_orthogonal φ x u _)] at hnorm_proj
    exact ⟨hφ.mfderiv_injective x htan_proj.symm, hnorm_proj.symm⟩
  have hV_tan_torq : IsTorquedField I V_tan (f ∘ φ) ω_tan :=
    (isTorquedField_iff _ _ _ _).mpr ⟨hV_tan_ne,
      (isTorseFormingField_iff _ _ _ _).mpr fun x u ↦ (hgauss_split x u).1,
      fun x ↦ by simp only [ω_tan, ContinuousLinearMap.coe_comp, Function.comp_apply,
        hmf_V x]; exact hV.apply_self_eq_zero (φ x)⟩
  refine ⟨hV_tan_torq, fun x u ↦ (hgauss_split x u).2, fun _ x ξ _ ↦ ?_⟩
  have hφ2 : ContMDiffAt I J 2 φ x := φ.contMDiff.contMDiffAt.of_le (by simp)
  refine linearMap_det_eq_zero_of_apply_eq_zero _ (hV_tan_ne x) ?_
  apply ext_inner_right ℝ; intro w
  rw [inner_immersionShapeOperator_apply hφ2,
    manifoldSecondFundamentalForm_symm hφ2 (V_tan x) w, (hgauss_split x w).2, inner_zero_left,
    inner_zero_left]

omit [T2Space N] in
/-- **Proposition 4.7(1) (repaired with `W^\top = 0`)**: Let $V$ be a smooth torqued vector field on
$N$ with conformal scalar $f$ and generating 1-form $\omega$, and let $\varphi : M \to N$ be a
smooth isometric immersion. If $V^\perp = 0$ identically on $M$ and $\omega$ vanishes along
$d\varphi(TM)$ (i.e. $W^\top = 0$), then $V^\top$ is a concircular vector field on $M$ with
conformal scalar $f \circ \varphi$, $h(u, V^\top(x)) = 0$ for all $u \in T_x M$, and
$\det(A_\xi) = 0$ for every normal vector $\xi$ whenever $\dim M \ge 1$. -/
theorem torqued_normal_eq_zero_concircular_and_det_zero
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    {f : N → ℝ} {«ω» : Π y : N, TangentSpace J y →L[ℝ] ℝ}
    (hV : IsTorquedField J V f «ω»)
    (hnorm : ∀ x : M, immersionNormalPart I J φ x (V (φ x)) = 0)
    (hω_tan : ∀ (x : M) (u : TangentSpace I x), «ω» (φ x) (mfderiv I J φ x u) = 0) :
    let V_tan : Π x : M, TangentSpace I x :=
      fun x ↦ tangentialVector I J φ x (V (φ x))
    IsConcircularField I V_tan (f ∘ φ) ∧
      (∀ (x : M) (u : TangentSpace I x),
        manifoldSecondFundamentalForm I J φ x u (V_tan x) = 0) ∧
      (1 ≤ Module.finrank ℝ E →
        ∀ (x : M) (ξ : TangentSpace J (φ x)),
          ξ ∈ (LinearMap.range (mfderiv I J φ x).toLinearMap)ᗮ →
          LinearMap.det (immersionShapeOperator I J φ x ξ) = 0) := by
  intro V_tan
  obtain ⟨htorq, hII, hdet⟩ := torqued_normal_eq_zero_torqued_and_det_zero hφ hV_sm hV hnorm
  have hM2 : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hR1 : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨(isConcircularField_iff _ _ _).mpr fun x u ↦ ?_, hII, hdet⟩
  have htf := (isTorseFormingField_iff _ _ _ _).mp htorq.isTorseFormingField x u
  change leviCivitaConnection I M V_tan x u =
      (f ∘ φ) x • u + «ω» (φ x) (mfderiv I J φ x u) • V_tan x at htf
  rw [htf, hω_tan x u, zero_smul, add_zero]

omit [T2Space N] in
/-- **Proposition 4.7(2)**: Let $V$ be a smooth torqued vector field
on $N$ with conformal scalar $f$ and generating 1-form $\omega$, and let $W^\top(x) =
(d\varphi_x)^*(\omega_{\varphi(x)}^\sharp)$ be the tangential lift of the Riesz dual of $\omega$.
If $V^\top = 0$ identically on $M$, then $V^\perp$ is an umbilical direction
($A_{V^\perp} = -(f \circ \varphi)\mathrm{Id}$) and
$D_X V^\perp = \langle W^\top(x), X \rangle V^\perp(x)$; in particular, $D_X V^\perp = 0$ for every
$X \perp W^\top(x)$ and $D_{W^\top(x)} V^\perp = \|W^\top(x)\|^2 V^\perp(x)$. -/
theorem torqued_tangential_eq_zero_umbilic_and_normalCovDeriv
    {φ : C^∞⟮I, M; J, N⟯} (hφ : IsIsometricImmersion I J ∞ φ)
    {V : Π y : N, TangentSpace J y} (hV_sm : CMDiff ∞ (T% V))
    {f : N → ℝ} {«ω» : Π y : N, TangentSpace J y →L[ℝ] ℝ}
    (hV : IsTorquedField J V f «ω»)
    (htan : ∀ x : M, tangentialVector I J φ x (V (φ x)) = 0) :
    let V_norm : Π x : M, TangentSpace J (φ x) :=
      fun x ↦ immersionNormalPart I J φ x (V (φ x))
    let W_tan : Π x : M, TangentSpace I x :=
      fun x ↦ tangentialVector I J φ x
        ((InnerProductSpace.toDual ℝ (TangentSpace J (φ x))).symm («ω» (φ x)))
    IsUmbilicalDirection I J φ V_norm ∧
      (∀ (x : M) (u : TangentSpace I x),
        normalCovDeriv I J φ V_norm x u = inner ℝ (W_tan x) u • V_norm x) ∧
      (∀ (x : M) (u : TangentSpace I x),
        inner ℝ u (W_tan x) = 0 → normalCovDeriv I J φ V_norm x u = 0) ∧
      (∀ x : M,
        normalCovDeriv I J φ V_norm x (W_tan x) = (‖W_tan x‖ ^ 2) • V_norm x) := by
  intro V_norm W_tan
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hV_eq : ∀ x : M, V_norm x = V (φ x) := fun x ↦
    immersionNormalPart_of_mem_orthogonal
      ((tangentialVector_eq_zero_iff_mem_orthogonal).mp (htan x))
  have hV_norm_sm : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x
        (V_norm x)) :=
    (contMDiff_pullback_section φ hV_sm).congr fun x ↦ congrArg
      (TotalSpace.mk' F (E := (φ : M → N) *ᵖ (TangentSpace J : N → Type _)) x) (hV_eq x)
  have hmain : ∀ (x : M) (u : TangentSpace I x),
      normalCovDeriv I J φ V_norm x u = inner ℝ (W_tan x) u • V_norm x ∧
        immersionShapeOperator I J φ x (V_norm x) u = (-f (φ x)) • u := by
    intro x u
    have hwein := pullback_leviCivitaConnection_normal_eq_weingarten hφ
      ((hV_norm_sm x).mdifferentiableAt (by simp))
      (Filter.Eventually.of_forall fun y ↦ immersionNormalPart_mem_orthogonal φ y (V (φ y))) u
    have hpb : pullbackCovDeriv I J φ V_norm x u =
        (leviCivitaConnection J N) V (φ x) (mfderiv I J φ x u) := by
      have heq : V_norm = fun y ↦ V (φ y) := funext hV_eq
      rw [heq, pullbackCovDeriv_def, pullback_comp_apply (leviCivitaConnection J N) φ
        (φ.contMDiff.mdifferentiable (by simp) x) ((hV_sm (φ x)).mdifferentiableAt (by simp)) u]
    have hω_eq : «ω» (φ x) (mfderiv I J φ x u) = inner ℝ (W_tan x) u := by
      rw [← InnerProductSpace.toDual_symm_apply, ← inner_tangentialVector_eq]
    rw [hpb, (isTorseFormingField_iff _ _ _ _).mp hV.isTorseFormingField (φ x) (mfderiv I J φ x u),
      hω_eq, ← hV_eq x, ← map_smul] at hwein
    have htan_proj := congrArg (tangentialPart I J φ x) hwein
    rw [tangentialPart_add, tangentialPart_mfderiv,
      tangentialPart_of_mem_orthogonal (Submodule.smul_mem _ _
        (immersionNormalPart_mem_orthogonal φ x (V (φ x)))), add_zero,
      tangentialPart_add, tangentialPart_neg, tangentialPart_mfderiv,
      tangentialPart_of_mem_orthogonal (normalCovDeriv_mem_orthogonal φ V_norm x u),
      add_zero] at htan_proj
    have hA : immersionShapeOperator I J φ x (V_norm x) u = (-f (φ x)) • u := by
      apply hφ.mfderiv_injective x
      rw [neg_smul, map_neg, ← neg_inj, neg_neg]
      exact htan_proj.symm
    have hnorm_proj := congrArg (immersionNormalPart I J φ x) hwein
    rw [immersionNormalPart_add, immersionNormalPart_mfderiv,
      zero_add, immersionNormalPart_of_mem_orthogonal (Submodule.smul_mem _ _
        (immersionNormalPart_mem_orthogonal φ x (V (φ x)))),
      immersionNormalPart_add, immersionNormalPart_neg, immersionNormalPart_mfderiv, neg_zero,
      zero_add, immersionNormalPart_of_mem_orthogonal
        (normalCovDeriv_mem_orthogonal φ V_norm x u)] at hnorm_proj
    exact ⟨hnorm_proj.symm, hA⟩
  refine ⟨isUmbilicalDirection_iff.mpr fun x ↦
      isUmbilicalDirectionAt_iff.mpr ⟨-f (φ x), LinearMap.ext fun u ↦ (hmain x u).2⟩,
    fun x u ↦ (hmain x u).1,
    fun x u hu ↦ by rw [(hmain x u).1, real_inner_comm, hu, zero_smul],
    fun x ↦ by rw [(hmain x (W_tan x)).1, real_inner_self_eq_norm_sq]⟩

end SubmanifoldSection

end Papers.arxiv_2404_16788

end
