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

public import PaperLib.Geometry.Riemannian.NormalConnection
public import PaperLib.Geometry.Riemannian.TorseForming
public import PaperLib.Geometry.Riemannian.WarpedReconstruction

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.WarpedProd

/-!
# Rectifying Submanifolds, Space Forms, and Warped-Product Connection Formulas

Core definitions and foundational submanifold/warped-product identities for Aydin, Mihai, and
Özgür, *"Rectifying submanifolds of Riemannian manifolds with anti-torqued axis"*
(`arXiv:2404.16788v1`).

## Main declarations

- `Papers.arxiv_2404_16788.firstNormalSpace`: the first normal space
  $\mathrm{Im} h_p = \mathrm{Span}\{h(u, w) : u, w \in T_p M\} \le
  (d\varphi_p(T_p M))^\perp$.
- `Papers.arxiv_2404_16788.IsRectifyingSubmanifold`: rectifying submanifold with axis $V$
  ($V^\perp(p) \neq 0$ and $\tilde{g}(V(p), \mathrm{Im} h_p) = 0$ for all $p \in M$).
- `Papers.arxiv_2404_16788.IsProperRectifyingSubmanifold`: proper rectifying submanifold
  ($V^\top(p) \neq 0$ and $V^\perp(p) \neq 0$ for all $p \in M$).
- `Papers.arxiv_2404_16788.IsRealSpaceForm`: constant sectional curvature $c$ characterization of
  the ambient curvature tensor $\widetilde{R}$.
- `Papers.arxiv_2404_16788.warpedProd_leviCivitaConnection_horizontal`,
  `Papers.arxiv_2404_16788.warpedProd_leviCivitaConnection_mixed`: Levi-Civita connection formulas
  on a warped product $M_1 \times_\lambda M_2$ for horizontal and vertical product vector fields.

## Source correspondence (`main.tex`)

- Definition 1.1: `IsRectifyingSubmanifold`,
  `isRectifyingSubmanifold_iff_immersionShapeOperator_eq_zero`.
- Section 2: `firstNormalSpace`, `IsRealSpaceForm`,
  `inner_curvatureTensor_eq_realSpaceForm_add_secondFundamentalForm`.
- Proposition 2.1: `warpedProd_leviCivitaConnection_horizontal`,
  `warpedProd_leviCivitaConnection_mixed`.
- Section 5: `IsProperRectifyingSubmanifold`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Manifold Module Set VectorField
open PaperLib.Geometry.Riemannian
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2404_16788

/-! ### 1. First normal space and rectifying submanifolds -/

section RectifyingSubmanifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- The **first normal space** $\mathrm{Im} h_p = \mathrm{Span}\{h(u, w) :
u, w \in T_p M\} \le (d\varphi_p(T_p M))^\perp$ of $\varphi : M \to N$ at $p \in M$. -/
@[expose] def firstNormalSpace (φ : M → N) (p : M) : Submodule ℝ (TangentSpace J (φ p)) :=
  Submodule.span ℝ
    {ξ : TangentSpace J (φ p) |
      ∃ u w : TangentSpace I p, ξ = manifoldSecondFundamentalForm I J φ p u w}

variable {I J}

omit [I.Boundaryless] [T2Space M] in
/-- Definitional unfolding of `firstNormalSpace`. -/
theorem firstNormalSpace_def (φ : M → N) (p : M) :
    firstNormalSpace I J φ p =
      Submodule.span ℝ
        {ξ : TangentSpace J (φ p) |
          ∃ u w : TangentSpace I p, ξ = manifoldSecondFundamentalForm I J φ p u w} := rfl

omit [I.Boundaryless] [T2Space M] in
/-- Every value of the second fundamental form belongs to the first normal space. -/
theorem manifoldSecondFundamentalForm_mem_firstNormalSpace (φ : M → N) (p : M)
    (u w : TangentSpace I p) :
    manifoldSecondFundamentalForm I J φ p u w ∈ firstNormalSpace I J φ p :=
  Submodule.subset_span ⟨u, w, rfl⟩

omit [I.Boundaryless] [T2Space M] in
/-- The first normal space is contained in the normal space `(range (dφ_p))ᗮ`. -/
theorem firstNormalSpace_le_orthogonal (φ : M → N) (p : M) :
    firstNormalSpace I J φ p ≤ (LinearMap.range (mfderiv I J φ p).toLinearMap)ᗮ := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, w, rfl⟩
  exact manifoldSecondFundamentalForm_mem_orthogonal φ p u w

omit [I.Boundaryless] [T2Space M] in
/-- Orthogonality to `firstNormalSpace I J φ p` is equivalent to orthogonality to every
`manifoldSecondFundamentalForm I J φ p u w`. -/
theorem inner_firstNormalSpace_eq_zero_iff (φ : M → N) (p : M) (v : TangentSpace J (φ p)) :
    (∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ v ξ = 0) ↔
      ∀ u w : TangentSpace I p, inner ℝ v (manifoldSecondFundamentalForm I J φ p u w) = 0 := by
  refine ⟨fun h u w ↦ h _ (manifoldSecondFundamentalForm_mem_firstNormalSpace φ p u w),
    fun h ξ hξ ↦ ?_⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hξ
  · rintro _ ⟨u, w, rfl⟩; exact h u w
  · exact inner_zero_right _
  · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
  · intro c a _ ha; rw [real_inner_smul_right, ha, mul_zero]

omit [I.Boundaryless] [T2Space M] in
/-- Orthogonality of `v` to `firstNormalSpace` depends only on its normal projection `v⊥`. -/
theorem inner_firstNormalSpace_eq_zero_iff_immersionNormalPart (φ : M → N) (p : M)
    (v : TangentSpace J (φ p)) :
    (∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ v ξ = 0) ↔
      ∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ (immersionNormalPart I J φ p v) ξ = 0 := by
  refine forall₂_congr fun ξ hξ ↦ ?_
  have hξ_orth := firstNormalSpace_le_orthogonal φ p hξ
  have hsplit := tangentialPart_add_immersionNormalPart (I := I) (J := J) φ p v
  conv_lhs => rw [← hsplit]
  rw [inner_add_left,
    Submodule.inner_right_of_mem_orthogonal (tangentialPart_mem_range φ p v) hξ_orth, zero_add]

/-- At a $C^2$ point, `v` is orthogonal to `firstNormalSpace` if and only if the shape operator
along `immersionNormalPart I J φ p v` vanishes identically. -/
theorem inner_firstNormalSpace_eq_zero_iff_immersionShapeOperator_eq_zero {φ : M → N} {p : M}
    (hφ : ContMDiffAt I J 2 φ p) (v : TangentSpace J (φ p)) :
    (∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ v ξ = 0) ↔
      immersionShapeOperator I J φ p (immersionNormalPart I J φ p v) = 0 := by
  rw [inner_firstNormalSpace_eq_zero_iff_immersionNormalPart, inner_firstNormalSpace_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h u w ↦ ?_⟩
  · refine ((eq_immersionShapeOperator_iff hφ).2 fun u w ↦ ?_).symm
    rw [LinearMap.zero_apply, inner_zero_left, real_inner_comm, h u w]
  · rw [real_inner_comm, ← inner_immersionShapeOperator_apply hφ, h, LinearMap.zero_apply,
      inner_zero_left]

variable (I J)

/-- **Definition 1.1**: Given a non-zero vector field $V$ on $(N, \tilde{g})$,
an isometric immersion $\varphi : M \to N$ is a **rectifying submanifold** with axis $V$ if
$V^\perp(p) \neq 0$ and $\tilde{g}(V(p), \mathrm{Im} h_p) = 0$ for every $p \in M$. -/
def IsRectifyingSubmanifold (V : Π y : N, TangentSpace J y) (φ : M → N) : Prop :=
  (∀ y : N, V y ≠ 0) ∧
    (∀ p : M, immersionNormalPart I J φ p (V (φ p)) ≠ 0) ∧
    (∀ p : M, ∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ (V (φ p)) ξ = 0)

/-- **Proper rectifying submanifold** (`Section 5`): a rectifying submanifold with axis $V$ on
which the tangential component $V^\top$ is also nowhere vanishing ($V^\top(p) \neq 0$ for all
$p \in M$). -/
def IsProperRectifyingSubmanifold (V : Π y : N, TangentSpace J y) (φ : M → N) : Prop :=
  IsRectifyingSubmanifold I J V φ ∧
    ∀ p : M, tangentialVector I J φ p (V (φ p)) ≠ 0

variable {I J}

omit [I.Boundaryless] [T2Space M] in
/-- Definitional unfolding of `IsRectifyingSubmanifold`. -/
theorem isRectifyingSubmanifold_def (V : Π y : N, TangentSpace J y) (φ : M → N) :
    IsRectifyingSubmanifold I J V φ ↔
      (∀ y : N, V y ≠ 0) ∧
        (∀ p : M, immersionNormalPart I J φ p (V (φ p)) ≠ 0) ∧
        (∀ p : M, ∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ (V (φ p)) ξ = 0) := Iff.rfl

omit [I.Boundaryless] [T2Space M] in
@[simp, grind =]
theorem isRectifyingSubmanifold_iff {V : Π y : N, TangentSpace J y} {φ : M → N} :
    IsRectifyingSubmanifold I J V φ ↔
      (∀ y : N, V y ≠ 0) ∧
        (∀ p : M, immersionNormalPart I J φ p (V (φ p)) ≠ 0) ∧
        (∀ p : M, ∀ ξ ∈ firstNormalSpace I J φ p, inner ℝ (V (φ p)) ξ = 0) := Iff.rfl

omit [I.Boundaryless] [T2Space M] in
/-- Definitional unfolding of `IsProperRectifyingSubmanifold`. -/
theorem isProperRectifyingSubmanifold_def (V : Π y : N, TangentSpace J y) (φ : M → N) :
    IsProperRectifyingSubmanifold I J V φ ↔
      IsRectifyingSubmanifold I J V φ ∧
        ∀ p : M, tangentialVector I J φ p (V (φ p)) ≠ 0 := Iff.rfl

omit [I.Boundaryless] [T2Space M] in
@[simp, grind =]
theorem isProperRectifyingSubmanifold_iff {V : Π y : N, TangentSpace J y} {φ : M → N} :
    IsProperRectifyingSubmanifold I J V φ ↔
      IsRectifyingSubmanifold I J V φ ∧
        ∀ p : M, tangentialVector I J φ p (V (φ p)) ≠ 0 := Iff.rfl

/-- For a $C^2$ map $\varphi$, `IsRectifyingSubmanifold` is equivalent to $V$ being nowhere zero,
$V^\perp(p) \neq 0$, and $A_{V^\perp(p)} = 0$ for all $p \in M$. -/
theorem isRectifyingSubmanifold_iff_immersionShapeOperator_eq_zero
    {V : Π y : N, TangentSpace J y} {φ : M → N} (hφ : ∀ p : M, ContMDiffAt I J 2 φ p) :
    IsRectifyingSubmanifold I J V φ ↔
      (∀ y : N, V y ≠ 0) ∧
        (∀ p : M, immersionNormalPart I J φ p (V (φ p)) ≠ 0) ∧
        (∀ p : M, immersionShapeOperator I J φ p (immersionNormalPart I J φ p (V (φ p))) = 0) := by
  rw [isRectifyingSubmanifold_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  exact inner_firstNormalSpace_eq_zero_iff_immersionShapeOperator_eq_zero (hφ p) (V (φ p))

end RectifyingSubmanifold

/-! ### 2. Real space forms and Gauss curvature identity -/

section RealSpaceForm

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  (N : Type*) [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- A Riemannian manifold $(N, \tilde{g})$ is a **real space form** of constant sectional
curvature $c \in \mathbb{R}$ (`Section 2`) if
$\widetilde{R}(X, Y)Z = c\{\tilde{g}(Y, Z)X - \tilde{g}(X, Z)Y\}$ for all tangent vectors
$X, Y, Z$. -/
def IsRealSpaceForm (c : ℝ) : Prop :=
  ∀ (y : N) (X Y Z : TangentSpace J y),
    (leviCivitaConnection J N).curvatureTensor y X Y Z =
      c • (inner ℝ Y Z • X - inner ℝ X Z • Y)

variable {J N}

/-- Definitional unfolding of `IsRealSpaceForm`. -/
theorem isRealSpaceForm_def (c : ℝ) :
    IsRealSpaceForm J N c ↔
      ∀ (y : N) (X Y Z : TangentSpace J y),
        (leviCivitaConnection J N).curvatureTensor y X Y Z =
          c • (inner ℝ Y Z • X - inner ℝ X Z • Y) := Iff.rfl

@[simp, grind =]
theorem isRealSpaceForm_iff {c : ℝ} :
    IsRealSpaceForm J N c ↔
      ∀ (y : N) (X Y Z : TangentSpace J y),
        (leviCivitaConnection J N).curvatureTensor y X Y Z =
          c • (inner ℝ Y Z • X - inner ℝ X Z • Y) := Iff.rfl

/-- **Gauss equation in a real space form of constant sectional curvature `c`**
(`\eqref{gauss-eq2}`): $g(R(X, Y)Z, W) = c(g(Y, Z)g(X, W) - g(X, Z)g(Y, W)) +
\tilde{g}(h(X, W), h(Y, Z)) - \tilde{g}(h(X, Z), h(Y, W))$. -/
theorem inner_curvatureTensor_eq_realSpaceForm_add_secondFundamentalForm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} (hN : IsRealSpaceForm J N c)
    {φ : M → N} (hφ : IsIsometricImmersion I J 3 φ) (x : M)
    (X Y Z W : TangentSpace I x) :
    inner ℝ ((leviCivitaConnection I M).curvatureTensor x X Y Z) W =
      c * (inner ℝ Y Z * inner ℝ X W - inner ℝ X Z * inner ℝ Y W) +
        inner ℝ (manifoldSecondFundamentalForm I J φ x X W)
          (manifoldSecondFundamentalForm I J φ x Y Z) -
        inner ℝ (manifoldSecondFundamentalForm I J φ x X Z)
          (manifoldSecondFundamentalForm I J φ x Y W) := by
  have hM3 : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by simp)
  have hN3 : IsManifold J 3 N := IsManifold.of_le (n := ∞) (by simp)
  have hR1 : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hR2 : IsContMDiffRiemannianBundle J 2 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [inner_curvatureTensor_eq_ambient_add_secondFundamentalForm hφ x X Y Z W,
    hN (φ x) (mfderiv I J φ x X) (mfderiv I J φ x Y) (mfderiv I J φ x Z),
    real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    hφ.inner_mfderiv, hφ.inner_mfderiv, hφ.inner_mfderiv, hφ.inner_mfderiv,
    real_inner_comm (manifoldSecondFundamentalForm I J φ x Y Z)]

end RealSpaceForm

/-! ### 3. Levi-Civita connection formulas on warped products (Proposition 2.1) -/

section WarpedProductConnection

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 2 M₁]
  [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
  [IsContMDiffRiemannianBundle I₁ 1 E₁ (fun x : M₁ ↦ TangentSpace I₁ x)]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 2 M₂]
  [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
  [IsContMDiffRiemannianBundle I₂ 1 E₂ (fun y : M₂ ↦ TangentSpace I₂ y)]

/-- **Proposition 2.1(1)**: On a warped product $M_1 \times_\lambda M_2$, the
Levi-Civita covariant derivative of a horizontal lift $(Y_1, 0)$ along a horizontal lift
$(X_1, 0)$ is the horizontal lift of ${}^1\widetilde{\nabla}_{X_1} Y_1$. -/
theorem warpedProd_leviCivitaConnection_horizontal
    {lam : M₁ → ℝ} (hwarp : IsWarpedProduct I₁ I₂ M₂ lam)
    {X₁ Y₁ : Π x : M₁, TangentSpace I₁ x} (p : M₁ × M₂)
    (hlam : MDiffAt lam p.1) (hY₁ : MDiffAt (T% Y₁) p.1) :
    tangentSpaceProdEquiv p
        (leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) (prodVectorField Y₁ 0) p
          (prodVectorField X₁ 0 p)) =
      (leviCivitaConnection I₁ M₁ Y₁ p.1 (X₁ p.1), 0) := by
  let _ := hwarp.isContMDiffRiemannianBundle (n := 1)
  rw [hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hlam hY₁
    (prodVectorField X₁ 0 p), tangentSpaceProdEquiv_prodVectorField]
  simp

/-- **Proposition 2.1(2)**: On a warped product $M_1 \times_\lambda M_2$
with positive warping function $\lambda$, $\widetilde{\nabla}_{(X_1, 0)} (0, X_2) =
\widetilde{\nabla}_{(0, X_2)} (X_1, 0) = (X_1 \log \lambda)(0, X_2)$. -/
theorem warpedProd_leviCivitaConnection_mixed
    {lam : M₁ → ℝ} (hwarp : IsWarpedProduct I₁ I₂ M₂ lam)
    {X₁ : Π x : M₁, TangentSpace I₁ x} {X₂ : Π y : M₂, TangentSpace I₂ y} (p : M₁ × M₂)
    (hlam : MDiffAt lam p.1) (hlam_pos : 0 < lam p.1)
    (hX₁ : MDiffAt (T% X₁) p.1) (hX₂ : MDiffAt (T% X₂) p.2) :
    leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) (prodVectorField 0 X₂) p
        (prodVectorField X₁ 0 p) =
      mvfderiv I₁ (fun x ↦ Real.log (lam x)) p.1 (X₁ p.1) • prodVectorField 0 X₂ p ∧
    leviCivitaConnection (I₁.prod I₂) (M₁ × M₂) (prodVectorField X₁ 0) p
        (prodVectorField 0 X₂ p) =
      mvfderiv I₁ (fun x ↦ Real.log (lam x)) p.1 (X₁ p.1) • prodVectorField 0 X₂ p := by
  let _ := hwarp.isContMDiffRiemannianBundle (n := 1)
  have hlog : mvfderiv I₁ (fun x ↦ Real.log (lam x)) p.1 (X₁ p.1) =
      mvfderiv I₁ lam p.1 (X₁ p.1) / lam p.1 := by
    have hd := congrArg (fun L : TangentSpace I₁ p.1 →L[ℝ] ℝ ↦ L (X₁ p.1))
      (TauCeti.mvfderiv_scalar_comp hlam (Real.hasDerivAt_log hlam_pos.ne').differentiableAt)
    simp only [Function.comp_def, smul_apply, smul_eq_mul,
      (Real.hasDerivAt_log hlam_pos.ne').deriv] at hd
    rw [hd, inv_mul_eq_div]
  have h0M : MDiffAt (T% (0 : Π x : M₁, TangentSpace I₁ x)) p.1 :=
    (contMDiff_zeroSection ℝ (TangentSpace I₁)).mdifferentiableAt one_ne_zero
  refine ⟨?_, ?_⟩
  · apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).injective
    rw [hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField hlam h0M hX₂
      (prodVectorField X₁ 0 p), map_smul, tangentSpaceProdEquiv_prodVectorField,
      tangentSpaceProdEquiv_prodVectorField, Prod.smul_mk, hlog]
    simp [(leviCivitaConnection I₁ M₁).isCovariantDerivativeOnUniv.zero]
  · apply (tangentSpaceProdEquiv (I := I₁) (J := I₂) p).injective
    rw [hwarp.tangentSpaceProdEquiv_leviCivitaConnection_prodVectorField_zero hlam hX₁
      (prodVectorField 0 X₂ p), map_smul, tangentSpaceProdEquiv_prodVectorField,
      Prod.smul_mk, hlog]
    simp

end WarpedProductConnection

end Papers.arxiv_2404_16788

end
