module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Matheus Cavalheiro, Alexandre José
   Santana, Eduardo Celso Viscovini, "An accessibility condition for discrete-time linear
   systems on Lie groups", arXiv:2406.16237, https://arxiv.org/abs/2406.16237. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.Geometry.Lie.AutomaticSmoothness
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.RightInvariantVectorField
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.Algebra.Lie.Subalgebra.Automorphism
import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
import TauCeti.Geometry.Lie.Adjoint.Smooth
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.InvariantVectorField.Basic
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Right-Invariant Derivative `d̂` and Accessibility Subalgebras

Formalization of Section 3.1 (lines 308–395) of Cavalheiro, Santana, and Viscovini,
*An accessibility condition for discrete-time linear systems on Lie groups* (`arXiv:2406.16237v1`):
the right-translation tangent isomorphism `φ_g : 𝔤 ≃L[ℝ] T_g G`, the right-invariant derivative
`d̂ f_h = d(R_{f(h)⁻¹})_{f(h)} ∘ df_h ∘ d(R_h)_1` (`hatDeriv` between Lie groups, `addHatDeriv`
from normed spaces into Lie groups, and `hatDerivToNormed` from Lie groups into normed spaces),
its algebraic rules (linearity, chain rule, product rule, inverse rule, agreement with the Fréchet
derivative on normed spaces, evaluation on homomorphisms, right translations, left translations,
and the adjoint action `Ad(·)(X)`), and the invariant subspaces `W`, `V`, `h`, and
`SatisfiesAdRank` (`Definition \ref{adrankdef}`).

## Main declarations

* `Papers.arxiv_2406_16237.rightTranslateEquiv`: the canonical right-translation isomorphism
  `φ_g : GroupLieAlgebra I G ≃L[ℝ] TangentSpace I g`.
* `Papers.arxiv_2406_16237.hatDeriv`: right Maurer–Cartan derivative `d̂ f_h` between Lie groups,
  with `hatDeriv_comp`, `hatDeriv_mul`, `hatDeriv_inv`, `hatDeriv_const`, `hatDeriv_monoidHom`,
  `hatDeriv_mul_right`, `hatDeriv_mul_left`, and `hatDeriv_multiplicative_eq_fderiv`.
* `Papers.arxiv_2406_16237.addHatDeriv`: right-invariant derivative `d̂ F_u` for maps `F : V → G`
  from a normed vector space to a Lie group, with `addHatDeriv_zero_eq_mfderiv`,
  `addHatDeriv_comp_hatDeriv`, `addHatDeriv_mul`, `addHatDeriv_monoidHom`,
  `addHatDeriv_mul_right`, `addHatDeriv_mul_left`, and `addHatDeriv_multiplicative_eq_fderiv`.
* `Papers.arxiv_2406_16237.hatDerivToNormed`: right-invariant derivative for Lie-group-to-normed
  maps, including `hatDerivToNormed_tangentAd` (`d̂(Ad(·)(X))_g(Y) = ad(Y)(Ad(g)(X))`).
* `Papers.arxiv_2406_16237.smallestInvariantSubspace`,
  `Papers.arxiv_2406_16237.smallestInvariantSubspace_eq_iSup_fin`,
  `Papers.arxiv_2406_16237.SatisfiesAdRank`,
  `Papers.arxiv_2406_16237.controlDerivSpan`,
  `Papers.arxiv_2406_16237.controlAdSpan`,
  `Papers.arxiv_2406_16237.accessibilitySubalgebra`,
  `Papers.arxiv_2406_16237.map_accessibilitySubalgebra_eq`:
  Kalman-invariant subspaces, `Definition \ref{adrankdef}`, `W`, `V`, and `h`.

## Source correspondence

Compiled `main.tex` (`arXiv:2406.16237v1`):
* Section 3.1, lines 314–318: `rightTranslateEquiv`, `mfderiv_mulInvariantExp_smul_mul_zero`.
* Section 3.1, lines 320–330: `hatDeriv`, `hatDeriv_comp`, `hatDeriv_mul`, `hatDeriv_inv`.
* Section 3.1, Remark (lines 332–342): `hatDeriv_multiplicative_eq_fderiv`,
  `addHatDeriv_multiplicative_eq_fderiv`.
* Section 3.1, lines 349–370: `hatDeriv_monoidHom`, `hatDeriv_mul_right`, `hatDeriv_mul_left`.
* Section 3.1, `\label{adrankdef}` and lines 380–395: `SatisfiesAdRank`,
  `smallestInvariantSubspace_eq_iSup_fin`, `controlDerivSpan`, `controlAdSpan`,
  `accessibilitySubalgebra`, `map_accessibilitySubalgebra_eq`.
-/

@[expose] public section

noncomputable section

open Function Manifold Set TauCeti.Lie
open scoped ContDiff Manifold

namespace Papers.arxiv_2406_16237

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section RightTranslateEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The right-translation linear homeomorphism `φ_g : 𝔤 ≃L[ℝ] T_g G` mapping `X` to
`X_R(g) = d(R_g)_1(X)`. -/
def rightTranslateEquiv [ContMDiffMul I 1 G] (g : G) :
    GroupLieAlgebra I G ≃L[ℝ] TangentSpace I g where
  toFun X := mfderiv I I (· * g) 1 X
  invFun v := mfderiv I I (· * g⁻¹) g v
  left_inv X := by
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) (1 : G)
      ((contMDiff_mul_right (I := I) (n := 1) (a := g⁻¹)).mdifferentiable one_ne_zero g)
      ((contMDiff_mul_right (I := I) (n := 1) (a := g)).mdifferentiable one_ne_zero 1)
      (one_mul g) X
    have hid : ((· * g⁻¹) ∘ (· * g) : G → G) = id := funext fun y ↦ mul_inv_cancel_right y g
    rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at h
    exact h.symm
  right_inv v := by
    have h := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) g
      ((contMDiff_mul_right (I := I) (n := 1) (a := g)).mdifferentiable one_ne_zero 1)
      ((contMDiff_mul_right (I := I) (n := 1) (a := g⁻¹)).mdifferentiable one_ne_zero g)
      (mul_inv_cancel g) v
    have hid : ((· * g) ∘ (· * g⁻¹) : G → G) = id := funext fun y ↦ inv_mul_cancel_right y g
    rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at h
    exact h.symm
  map_add' X Y := (mfderiv I I (· * g) 1).map_add X Y
  map_smul' c X := (mfderiv I I (· * g) 1).map_smul c X
  continuous_toFun := (mfderiv I I (· * g) 1).continuous
  continuous_invFun := (mfderiv I I (· * g⁻¹) g).continuous

@[simp]
theorem rightTranslateEquiv_apply [ContMDiffMul I 1 G] (g : G) (X : GroupLieAlgebra I G) :
    rightTranslateEquiv I g X = mulRightInvariantVectorField X g :=
  (mulRightInvariantVectorField_apply X g).symm

@[simp]
theorem rightTranslateEquiv_symm_apply [ContMDiffMul I 1 G] (g : G) (v : TangentSpace I g) :
    (rightTranslateEquiv I g).symm v = mfderiv I I (· * g⁻¹) g v := rfl

/-- Along the right-translated exponential curve `t ↦ exp(t X) * g`, the velocity at `t = 0` is
`φ_g(X) = X_R(g)`. -/
theorem mfderiv_mulInvariantExp_smul_mul_zero [CompleteSpace E] [LieGroup I ∞ G]
    (X : GroupLieAlgebra I G) (g : G) :
    mfderiv 𝓘(ℝ, ℝ) I
        (fun t : ℝ ↦
          @mulInvariantExp E _ _ H _ I G _ _ _ _ _ (I.t2Space_of_lieGroup ∞) _ (t • X) * g)
        0 (1 : ℝ) =
      rightTranslateEquiv I g X := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hexp := hasMFDerivAt_mulInvariantExp_smul_zero (I := I) (G := G) X
  have hmul : HasMFDerivAt I I (· * g) (mulInvariantExp (I := I) ((0 : ℝ) • X))
      (mfderiv I I (· * g) 1) := by
    rw [zero_smul, mulInvariantExp_zero]
    exact ((contMDiff_mul_right (I := I) (n := ∞) (a := g)).mdifferentiable
      (by simp) 1).hasMFDerivAt
  have hcomp := (hmul.comp 0 hexp).mfderiv
  have heval := DFunLike.congr_fun hcomp (1 : ℝ)
  change mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ mulInvariantExp (I := I) (t • X) * g) 0 (1 : ℝ) =
    (mfderiv I I (· * g) 1) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) X 1) at heval
  simpa [rightTranslateEquiv_apply, mulRightInvariantVectorField_apply] using heval

end RightTranslateEquiv

section HatDeriv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HF : Type*} [TopologicalSpace HF] (J : ModelWithCorners ℝ F HF)
  {H_G : Type*} [TopologicalSpace H_G] [ChartedSpace HF H_G] [Group H_G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- The right-invariant derivative `d̂ f_h : 𝔤_H →L[ℝ] 𝔤_G` defined by
`d̂ f_h(X) = d(R_{f(h)⁻¹})_{f(h)} (df_h (d(R_h)_1 (X)))`. -/
def hatDeriv (f : H_G → G) (h : H_G) :
    GroupLieAlgebra J H_G →L[ℝ] GroupLieAlgebra I G :=
  (mfderiv I I (· * (f h)⁻¹) (f h)).comp
    ((mfderiv J I f h).comp (mfderiv J J (· * h) 1))

theorem hatDeriv_apply (f : H_G → G) (h : H_G) (X : GroupLieAlgebra J H_G) :
    hatDeriv J I f h X =
      mfderiv I I (· * (f h)⁻¹) (f h)
        (mfderiv J I f h (mulRightInvariantVectorField X h)) := by
  rw [mulRightInvariantVectorField_apply]
  rfl

/-- Characterization of `hatDeriv` via `rightTranslateEquiv` (`φ_{f(h)}⁻¹ ∘ df_h ∘ φ_h`). -/
theorem hatDeriv_eq_rightTranslateEquiv [ContMDiffMul J 1 H_G] [ContMDiffMul I 1 G]
    (f : H_G → G) (h : H_G) (X : GroupLieAlgebra J H_G) :
    hatDeriv J I f h X =
      (rightTranslateEquiv I (f h)).symm (mfderiv J I f h (rightTranslateEquiv J h X)) := by
  rw [hatDeriv_apply, rightTranslateEquiv_apply, rightTranslateEquiv_symm_apply]

/-- Applying `φ_{f(h)}` recovers `df_h(X_R(h))` from `d̂ f_h(X)`. -/
theorem rightTranslateEquiv_hatDeriv [ContMDiffMul I 1 G]
    (f : H_G → G) (h : H_G) (X : GroupLieAlgebra J H_G) :
    rightTranslateEquiv I (f h) (hatDeriv J I f h X) =
      mfderiv J I f h (mulRightInvariantVectorField X h) := by
  rw [hatDeriv_apply, ← rightTranslateEquiv_symm_apply]
  exact (rightTranslateEquiv I (f h)).apply_symm_apply _

/-- Constant maps have zero right-invariant derivative. -/
@[simp]
theorem hatDeriv_const (c : G) (h : H_G) :
    hatDeriv J I (fun _ : H_G ↦ c) h = 0 := by
  ext X
  simp [hatDeriv_apply, mfderiv_const, zero_apply]
  rfl

/-- **Chain rule** for `hatDeriv`: `d̂(g ∘ f)_x = d̂ g_{f(x)} ∘ d̂ f_x`. -/
theorem hatDeriv_comp
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (K : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [Group M]
    [ContMDiffMul I 1 G]
    {g : G → M} {f : H_G → G} {x : H_G}
    (hg : MDifferentiableAt I K g (f x)) (hf : MDifferentiableAt J I f x) :
    hatDeriv J K (g ∘ f) x = (hatDeriv I K g (f x)).comp (hatDeriv J I f x) := by
  ext X
  rw [ContinuousLinearMap.comp_apply, hatDeriv_apply, hatDeriv_apply,
    mfderiv_comp_apply x hg hf]
  have hrt := (rightTranslateEquiv_hatDeriv J I f x X).symm
  rw [rightTranslateEquiv_apply] at hrt
  rw [hrt]
  rfl

/-- For differentiable `f`, right-multiplying by `(f h)⁻¹` and computing `mfderiv` gives
`hatDeriv`. -/
private theorem hatDeriv_eq_mfderiv_mul_inv [ContMDiffMul I 1 G]
    {f : H_G → G} {h : H_G} (hf : MDifferentiableAt J I f h) (X : GroupLieAlgebra J H_G) :
    hatDeriv J I f h X =
      mfderiv J I (fun x : H_G ↦ f x * (f h)⁻¹) h (mulRightInvariantVectorField X h) := by
  rw [hatDeriv_apply]
  exact (mfderiv_comp_apply h
    ((contMDiff_mul_right (I := I) (n := 1) (a := (f h)⁻¹)).mdifferentiable one_ne_zero (f h))
    hf (mulRightInvariantVectorField X h)).symm

/-- **Product rule** for `hatDeriv`:
`d̂(f₁ * f₂)_h(X) = d̂(f₁)_h(X) + Ad(f₁ h)(d̂(f₂)_h(X))`. -/
theorem hatDeriv_mul [CompleteSpace E] [LieGroup I ∞ G]
    {f₁ f₂ : H_G → G} {h : H_G}
    (hf₁ : MDifferentiableAt J I f₁ h) (hf₂ : MDifferentiableAt J I f₂ h)
    (X : GroupLieAlgebra J H_G) :
    hatDeriv J I (fun x ↦ f₁ x * f₂ x) h X =
      hatDeriv J I f₁ h X + TauCeti.Lie.tangentAd (I := I) (f₁ h) (hatDeriv J I f₂ h X) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let g₁ := f₁ h
  let g₂ := f₂ h
  let φ₁ : H_G → G := fun x ↦ f₁ x * g₁⁻¹
  let φ₂ : H_G → G := fun x ↦ conjDiffeomorph (I := I) (n := 1) g₁ (f₂ x * g₂⁻¹)
  have hfun : (fun x : H_G ↦ (f₁ x * f₂ x) * (g₁ * g₂)⁻¹) = fun x ↦ φ₁ x * φ₂ x := by
    funext x
    simp [φ₁, φ₂, conjDiffeomorph_apply, mul_inv_rev, mul_assoc]
  have hφ₁_at : φ₁ h = 1 := mul_inv_cancel g₁
  have hφ₂_at : φ₂ h = 1 := by simp [φ₂, g₂]
  have hφ₁_diff : MDifferentiableAt J I φ₁ h :=
    ((contMDiff_mul_right (I := I) (n := 1) (a := g₁⁻¹)).mdifferentiable
      one_ne_zero g₁).comp h hf₁
  have hφ₂_mid : MDifferentiableAt J I (fun x ↦ f₂ x * g₂⁻¹) h :=
    ((contMDiff_mul_right (I := I) (n := 1) (a := g₂⁻¹)).mdifferentiable
      one_ne_zero g₂).comp h hf₂
  have hφ₂_diff : MDifferentiableAt J I φ₂ h :=
    ((conjDiffeomorph (I := I) (n := 1) g₁).mdifferentiable
      one_ne_zero (f₂ h * g₂⁻¹)).comp h hφ₂_mid
  have hprod_diff : MDifferentiableAt J I (fun x ↦ f₁ x * f₂ x) h :=
    ((contMDiff_mul (I := I) (n := ∞)).mdifferentiable (by simp) (g₁, g₂)).comp h
      (hf₁.prodMk hf₂)
  rw [hatDeriv_eq_mfderiv_mul_inv J I hprod_diff X]
  change mfderiv J I (fun x ↦ (f₁ x * f₂ x) * (g₁ * g₂)⁻¹) h
    (mulRightInvariantVectorField X h) = _
  rw [hfun]
  have hcomp_mul := mfderiv_comp_apply (I := J) (I' := I.prod I) (I'' := I) h
    (f := fun x ↦ (φ₁ x, φ₂ x)) (g := fun p : G × G ↦ p.1 * p.2)
    ((contMDiff_mul (I := I) (n := ∞)).mdifferentiable (by simp) (φ₁ h, φ₂ h))
    (hφ₁_diff.prodMk hφ₂_diff) (mulRightInvariantVectorField X h)
  change mfderiv J I ((fun p : G × G ↦ p.1 * p.2) ∘ fun x ↦ (φ₁ x, φ₂ x)) h
    (mulRightInvariantVectorField X h) = _
  have h1 : mfderiv J I φ₁ h (mulRightInvariantVectorField X h) = hatDeriv J I f₁ h X :=
    (hatDeriv_eq_mfderiv_mul_inv J I hf₁ X).symm
  have h2 : mfderiv J I φ₂ h (mulRightInvariantVectorField X h) =
      TauCeti.Lie.tangentAd (I := I) g₁ (hatDeriv J I f₂ h X) := by
    have hc := mfderiv_comp_apply_of_eq h
      ((conjDiffeomorph (I := I) (n := 1) g₁).mdifferentiable one_ne_zero 1)
      hφ₂_mid (mul_inv_cancel g₂) (mulRightInvariantVectorField X h)
    have hc' : mfderiv J I φ₂ h (mulRightInvariantVectorField X h) =
        mfderiv I I (conjDiffeomorph (I := I) (n := 1) g₁) 1
          (mfderiv J I (fun x ↦ f₂ x * g₂⁻¹) h (mulRightInvariantVectorField X h)) := hc
    rw [hc', ← hatDeriv_eq_mfderiv_mul_inv J I hf₂ X,
      ← TauCeti.Lie.adjointContinuousLinearMap_apply, ← TauCeti.Lie.tangentAd_apply]
  have heval : ∀ (a b : G) (_ : φ₁ h = a) (_ : φ₂ h = b)
      (w₁ : TangentSpace I a) (w₂ : TangentSpace I b),
      mfderiv J I φ₁ h (mulRightInvariantVectorField X h) = w₁ →
      mfderiv J I φ₂ h (mulRightInvariantVectorField X h) = w₂ →
      mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (φ₁ h, φ₂ h)
        (mfderiv J (I.prod I) (fun x ↦ (φ₁ x, φ₂ x)) h (mulRightInvariantVectorField X h)) =
      mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (a, b) (w₁, w₂) := by
    rintro _ _ rfl rfl w₁ w₂ hw₁ hw₂
    have hp : mfderiv J (I.prod I) (fun x ↦ (φ₁ x, φ₂ x)) h (mulRightInvariantVectorField X h) =
        (w₁, w₂) := by
      rw [mfderiv_prodMk hφ₁_diff hφ₂_diff]
      exact Prod.ext hw₁ hw₂
    exact congrArg (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (φ₁ h, φ₂ h)) hp
  rw [hcomp_mul, heval 1 1 hφ₁_at hφ₂_at _ _ h1 h2, mfderiv_mul_apply_one (I := I)]

/-- **Inverse rule** for `hatDeriv`: `d̂(f⁻¹)_h(X) = - Ad(f(h)⁻¹)(d̂ f_h(X))`. -/
theorem hatDeriv_inv [CompleteSpace E] [LieGroup I ∞ G]
    {f : H_G → G} {h : H_G} (hf : MDifferentiableAt J I f h) (X : GroupLieAlgebra J H_G) :
    hatDeriv J I (fun x ↦ (f x)⁻¹) h X =
      - TauCeti.Lie.tangentAd (I := I) (f h)⁻¹ (hatDeriv J I f h X) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hinv_diff : MDifferentiableAt J I (fun x ↦ (f x)⁻¹) h :=
    ((contMDiff_inv I ∞).mdifferentiable (by simp) (f h)).comp h hf
  have hmul := hatDeriv_mul J I hinv_diff hf X
  have hone : (fun x : H_G ↦ (f x)⁻¹ * f x) = fun _ ↦ (1 : G) := funext fun x ↦ inv_mul_cancel _
  rw [hone, hatDeriv_const, zero_apply] at hmul
  have hzero := congrArg (TauCeti.Lie.tangentAd (I := I) (f h)) hmul
  rw [map_zero, map_add, TauCeti.Lie.tangentAd_inv, LieEquiv.apply_symm_apply] at hzero
  have hneg := eq_neg_of_add_eq_zero_left hzero.symm
  have hneg' := congrArg (TauCeti.Lie.tangentAd (I := I) (f h)).symm hneg
  rw [map_neg, LieEquiv.symm_apply_apply, ← TauCeti.Lie.tangentAd_inv] at hneg'
  exact hneg'

private lemma mfderiv_mul_right_inv_mulRightInvariantVectorField
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [Group M] [ContMDiffMul I' 1 M]
    (h : M) (X : GroupLieAlgebra I' M) :
    mfderiv I' I' (fun x ↦ x * h⁻¹) h (mulRightInvariantVectorField X h) = X := by
  have hinv := (rightTranslateEquiv I' h).symm_apply_apply X
  rwa [rightTranslateEquiv_symm_apply, rightTranslateEquiv_apply] at hinv

/-- **Right translation (`main.tex` lines 356–361)**: `d̂(R_g)_h = id` for all `h : G`. -/
@[simp]
theorem hatDeriv_mul_right [ContMDiffMul I 1 G] (g h : G) :
    hatDeriv I I (fun x ↦ x * g) h = ContinuousLinearMap.id ℝ (GroupLieAlgebra I G) := by
  ext X
  have hdiff : MDifferentiableAt I I (fun x ↦ x * g) h :=
    (contMDiff_mul_right (I := I) (n := 1) (a := g)).mdifferentiable one_ne_zero h
  rw [hatDeriv_eq_mfderiv_mul_inv I I hdiff X]
  have hid : (fun x : G ↦ (x * g) * (h * g)⁻¹) = (fun x : G ↦ x * h⁻¹) := by
    funext x
    simp [mul_inv_rev, mul_assoc]
  rw [hid]
  exact mfderiv_mul_right_inv_mulRightInvariantVectorField I h X

/-- **Left translation (`main.tex` lines 362–369)**: `d̂(L_g)_h(X) = Ad(g)(X)` for all `h : G`. -/
@[simp]
theorem hatDeriv_mul_left [CompleteSpace E] [LieGroup I ∞ G] (g h : G)
    (X : GroupLieAlgebra I G) :
    hatDeriv I I (fun x ↦ g * x) h X = TauCeti.Lie.tangentAd (I := I) g X := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hdiff : MDifferentiableAt I I (fun x ↦ g * x) h :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiable (by simp) h
  rw [hatDeriv_eq_mfderiv_mul_inv I I hdiff X]
  have hfun : (fun x : G ↦ (g * x) * (g * h)⁻¹) =
      (conjDiffeomorph (I := I) (n := 1) g) ∘ (fun x ↦ x * h⁻¹) := by
    funext x
    simp [conjDiffeomorph_apply, mul_inv_rev, mul_assoc]
  have hcongr := congrArg
    (fun φ : G → G ↦ mfderiv I I φ h (mulRightInvariantVectorField X h)) hfun
  have hc := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I) h
    ((conjDiffeomorph (I := I) (n := 1) g).mdifferentiable one_ne_zero 1)
    ((contMDiff_mul_right (I := I) (n := 1) (a := h⁻¹)).mdifferentiable one_ne_zero h)
    (mul_inv_cancel h) (mulRightInvariantVectorField X h)
  have htr := mfderiv_mul_right_inv_mulRightInvariantVectorField I h X
  have hfin : mfderiv I I (conjDiffeomorph (I := I) (n := 1) g) 1
      (mfderiv I I (fun x ↦ x * h⁻¹) h (mulRightInvariantVectorField X h)) =
      TauCeti.Lie.tangentAd (I := I) g X := by
    rw [htr, ← TauCeti.Lie.adjointContinuousLinearMap_apply, ← TauCeti.Lie.tangentAd_apply]
  exact hcongr.trans (hc.trans hfin)

/-- **Group homomorphisms (`main.tex` lines 349–355)**: for any continuous group homomorphism
`ψ : H_G →* G` between finite-dimensional Lie groups, `d̂ ψ_h = dψ_1` for every `h : H_G`. -/
@[simp]
theorem hatDeriv_monoidHom [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    [LieGroup J ∞ H_G] [LieGroup I ∞ G]
    (ψ : H_G →* G) (hψ : Continuous ψ) (h : H_G) :
    hatDeriv J I ψ h = ψ.groupLieAlgebraMap J I := by
  let _ : ContMDiffMul J 1 H_G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hψ_sm : ContMDiff J I ∞ ψ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ hψ
  ext X
  rw [hatDeriv_eq_mfderiv_mul_inv J I ((hψ_sm.mdifferentiable (by simp)) h) X]
  have hfun : (fun x : H_G ↦ ψ x * (ψ h)⁻¹) = (fun x : H_G ↦ ψ (x * h⁻¹)) := by
    funext x
    simp [map_mul, map_inv]
  change @Eq E _ _
  rw [hfun]
  have hc := mfderiv_comp_apply (I := J) (I' := J) (I'' := I) h
    ((hψ_sm.mdifferentiable (by simp)) (h * h⁻¹))
    ((contMDiff_mul_right (I := J) (n := 1) (a := h⁻¹)).mdifferentiable one_ne_zero h)
    (mulRightInvariantVectorField X h)
  change mfderiv J I (ψ ∘ fun x ↦ x * h⁻¹) h (mulRightInvariantVectorField X h) = _
  have htr := mfderiv_mul_right_inv_mulRightInvariantVectorField J h X
  have heval : ∀ (y : H_G) (_ : h * h⁻¹ = y) (w : TangentSpace J y),
      mfderiv J J (fun x ↦ x * h⁻¹) h (mulRightInvariantVectorField X h) = w →
      mfderiv J I ψ (h * h⁻¹)
        (mfderiv J J (fun x ↦ x * h⁻¹) h (mulRightInvariantVectorField X h)) =
      mfderiv J I ψ y w := by
    rintro y rfl w rfl; rfl
  rw [hc, heval 1 (mul_inv_cancel h) X htr, MonoidHom.groupLieAlgebraMap_apply]

end HatDeriv

/-- Canonical homeomorphism `Multiplicative V ≃ₜ V` identifying the additive and multiplicative
topologies on a topological vector space. -/
def mulAddHomeo (V : Type*) [TopologicalSpace V] : Multiplicative V ≃ₜ V where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
theorem mulAddHomeo_apply (V : Type*) [TopologicalSpace V] (x : Multiplicative V) :
    mulAddHomeo V x = x.toAdd := rfl

@[simp]
theorem mulAddHomeo_symm_apply (V : Type*) [TopologicalSpace V] (v : V) :
    (mulAddHomeo V).symm v = Multiplicative.ofAdd v := rfl

section NormedAndAddHatDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- Right-invariant derivative `d̂ F_u : V →L[ℝ] GroupLieAlgebra I G` for a map `F : V → G`
from a normed vector space (additive Lie group) to a multiplicative Lie group `G`:
`d̂ F_u(v) = d(R_{F(u)⁻¹})_{F(u)} (dF_u(v))`. -/
def addHatDeriv (F : V → G) (u : V) : V →L[ℝ] GroupLieAlgebra I G :=
  (mfderiv I I (· * (F u)⁻¹) (F u)).comp (mfderiv 𝓘(ℝ, V) I F u)

theorem addHatDeriv_apply (F : V → G) (u v : V) :
    addHatDeriv I F u v =
      mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v) := rfl

/-- Constant maps have zero `addHatDeriv`. -/
@[simp]
theorem addHatDeriv_const (c : G) (u : V) :
    addHatDeriv I (fun _ : V ↦ c) u = 0 := by
  ext v
  let v' : TangentSpace 𝓘(ℝ, V) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v
  change mfderiv I I (· * c⁻¹) c (mfderiv 𝓘(ℝ, V) I (fun _ : V ↦ c) u v') = 0
  rw [mfderiv_const, zero_apply, map_zero]

/-- **Remark (`main.tex` line 644)**: when `F 0 = 1`, `d̂ F_0 = dF_0`. -/
theorem addHatDeriv_zero_eq_mfderiv {F : V → G} (hF0 : F 0 = 1) :
    addHatDeriv I F 0 = mfderiv 𝓘(ℝ, V) I F 0 := by
  ext v
  have hfun : (fun x : G ↦ x * (F 0)⁻¹) = id := funext fun x ↦ by simp [hF0]
  rw [addHatDeriv_apply, hfun, mfderiv_id]
  rfl

/-- Differentiable maps `F : V → G` satisfy `addHatDeriv I F u = mfderiv (· * (F u)⁻¹ ∘ F) u`. -/
private theorem addHatDeriv_eq_mfderiv_mul_inv [ContMDiffMul I 1 G]
    {F : V → G} {u : V} (hF : MDifferentiableAt 𝓘(ℝ, V) I F u) (v : V) :
    addHatDeriv I F u v = mfderiv 𝓘(ℝ, V) I (fun w : V ↦ F w * (F u)⁻¹) u v := by
  rw [addHatDeriv_apply]
  exact (mfderiv_comp_apply u
    ((contMDiff_mul_right (I := I) (n := 1) (a := (F u)⁻¹)).mdifferentiable one_ne_zero (F u))
    hF v).symm

/-- Chain rule for `g ∘ F` with `g : G → M` and `F : V → G`. -/
theorem addHatDeriv_comp_hatDeriv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [Group M]
    [ContMDiffMul I 1 G]
    {g : G → M} {F : V → G} {u : V}
    (hg : MDifferentiableAt I I' g (F u)) (hF : MDifferentiableAt 𝓘(ℝ, V) I F u) :
    addHatDeriv I' (g ∘ F) u = (hatDeriv I I' g (F u)).comp (addHatDeriv I F u) := by
  ext v
  rw [addHatDeriv_apply, ContinuousLinearMap.comp_apply, hatDeriv_apply, addHatDeriv_apply]
  let v' : TangentSpace 𝓘(ℝ, V) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v
  have hc : mfderiv 𝓘(ℝ, V) I' (g ∘ F) u v' =
      mfderiv I I' g (F u) (mfderiv 𝓘(ℝ, V) I F u v') :=
    mfderiv_comp_apply u hg hF v'
  have hr : mulRightInvariantVectorField
        (mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v')) (F u) =
      mfderiv 𝓘(ℝ, V) I F u v' := by
    rw [← rightTranslateEquiv_symm_apply, ← rightTranslateEquiv_apply]
    exact (rightTranslateEquiv I (F u)).apply_symm_apply _
  have hgoal : mfderiv I' I' (· * (g (F u))⁻¹) (g (F u)) (mfderiv 𝓘(ℝ, V) I' (g ∘ F) u v') =
      mfderiv I' I' (· * (g (F u))⁻¹) (g (F u))
        (mfderiv I I' g (F u) (mulRightInvariantVectorField
          (mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v')) (F u))) := by
    rw [hr, hc]
  change mfderiv I' I' (· * (g (F u))⁻¹) (g (F u)) (mfderiv 𝓘(ℝ, V) I' (g ∘ F) u v') =
      mfderiv I' I' (· * (g (F u))⁻¹) (g (F u))
        (mfderiv I I' g (F u) (mulRightInvariantVectorField
          (mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v')) (F u)))
  exact hgoal

/-- Chain rule for `F ∘ φ` with `φ : W → V` and `F : V → G`. -/
theorem addHatDeriv_comp_fderiv
    {F : V → G} {φ : W → V} {w : W}
    (hF : MDifferentiableAt 𝓘(ℝ, V) I F (φ w)) (hφ : DifferentiableAt ℝ φ w) (v : W) :
    addHatDeriv I (F ∘ φ) w v = addHatDeriv I F (φ w) (fderiv ℝ φ w v) := by
  simp only [addHatDeriv_apply]
  rw [mfderiv_comp_apply w hF hφ.mdifferentiableAt v, mfderiv_eq_fderiv]
  rfl

/-- Product rule for `addHatDeriv`:
`d̂(F₁ * F₂)_u(v) = d̂(F₁)_u(v) + Ad(F₁ u)(d̂(F₂)_u(v))`. -/
theorem addHatDeriv_mul [CompleteSpace E] [LieGroup I ∞ G]
    {F₁ F₂ : V → G} {u : V}
    (hF₁ : MDifferentiableAt 𝓘(ℝ, V) I F₁ u) (hF₂ : MDifferentiableAt 𝓘(ℝ, V) I F₂ u) (v : V) :
    addHatDeriv I (fun w ↦ F₁ w * F₂ w) u v =
      addHatDeriv I F₁ u v + TauCeti.Lie.tangentAd (I := I) (F₁ u) (addHatDeriv I F₂ u v) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let g₁ := F₁ u
  let g₂ := F₂ u
  let φ₁ : V → G := fun w ↦ F₁ w * g₁⁻¹
  let φ₂ : V → G := fun w ↦ conjDiffeomorph (I := I) (n := 1) g₁ (F₂ w * g₂⁻¹)
  have hfun : (fun w : V ↦ (F₁ w * F₂ w) * (g₁ * g₂)⁻¹) = fun w ↦ φ₁ w * φ₂ w := by
    funext w
    simp [φ₁, φ₂, conjDiffeomorph_apply, mul_inv_rev, mul_assoc]
  have hφ₁_at : φ₁ u = 1 := mul_inv_cancel g₁
  have hφ₂_at : φ₂ u = 1 := by simp [φ₂, g₂]
  have hφ₁_diff : MDifferentiableAt 𝓘(ℝ, V) I φ₁ u :=
    ((contMDiff_mul_right (I := I) (n := 1) (a := g₁⁻¹)).mdifferentiable
      one_ne_zero g₁).comp u hF₁
  have hφ₂_mid : MDifferentiableAt 𝓘(ℝ, V) I (fun w ↦ F₂ w * g₂⁻¹) u :=
    ((contMDiff_mul_right (I := I) (n := 1) (a := g₂⁻¹)).mdifferentiable
      one_ne_zero g₂).comp u hF₂
  have hφ₂_diff : MDifferentiableAt 𝓘(ℝ, V) I φ₂ u :=
    ((conjDiffeomorph (I := I) (n := 1) g₁).mdifferentiable
      one_ne_zero (F₂ u * g₂⁻¹)).comp u hφ₂_mid
  have hprod_diff : MDifferentiableAt 𝓘(ℝ, V) I (fun w ↦ F₁ w * F₂ w) u :=
    ((contMDiff_mul (I := I) (n := ∞)).mdifferentiable (by simp) (g₁, g₂)).comp u
      (hF₁.prodMk hF₂)
  rw [addHatDeriv_eq_mfderiv_mul_inv I hprod_diff v]
  change mfderiv 𝓘(ℝ, V) I (fun w ↦ (F₁ w * F₂ w) * (g₁ * g₂)⁻¹) u v = _
  rw [hfun]
  have hcomp_mul := mfderiv_comp_apply (I := 𝓘(ℝ, V)) (I' := I.prod I) (I'' := I) u
    (f := fun w ↦ (φ₁ w, φ₂ w)) (g := fun p : G × G ↦ p.1 * p.2)
    ((contMDiff_mul (I := I) (n := ∞)).mdifferentiable (by simp) (φ₁ u, φ₂ u))
    (hφ₁_diff.prodMk hφ₂_diff) v
  change mfderiv 𝓘(ℝ, V) I ((fun p : G × G ↦ p.1 * p.2) ∘ fun w ↦ (φ₁ w, φ₂ w)) u v = _
  have h1 : mfderiv 𝓘(ℝ, V) I φ₁ u v = addHatDeriv I F₁ u v :=
    (addHatDeriv_eq_mfderiv_mul_inv I hF₁ v).symm
  have h2 : mfderiv 𝓘(ℝ, V) I φ₂ u v =
      TauCeti.Lie.tangentAd (I := I) g₁ (addHatDeriv I F₂ u v) := by
    have hc := mfderiv_comp_apply_of_eq u
      ((conjDiffeomorph (I := I) (n := 1) g₁).mdifferentiable one_ne_zero 1)
      hφ₂_mid (mul_inv_cancel g₂) v
    have hc' : mfderiv 𝓘(ℝ, V) I φ₂ u v =
        mfderiv I I (conjDiffeomorph (I := I) (n := 1) g₁) 1
          (mfderiv 𝓘(ℝ, V) I (fun w ↦ F₂ w * g₂⁻¹) u v) := hc
    rw [hc', ← addHatDeriv_eq_mfderiv_mul_inv I hF₂ v,
      ← TauCeti.Lie.adjointContinuousLinearMap_apply, ← TauCeti.Lie.tangentAd_apply]
  have heval : ∀ (a b : G) (_ : φ₁ u = a) (_ : φ₂ u = b)
      (w₁ : TangentSpace I a) (w₂ : TangentSpace I b),
      mfderiv 𝓘(ℝ, V) I φ₁ u v = w₁ →
      mfderiv 𝓘(ℝ, V) I φ₂ u v = w₂ →
      mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (φ₁ u, φ₂ u)
        (mfderiv 𝓘(ℝ, V) (I.prod I) (fun w ↦ (φ₁ w, φ₂ w)) u v) =
      mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (a, b) (w₁, w₂) := by
    rintro _ _ rfl rfl w₁ w₂ hw₁ hw₂
    have hp : mfderiv 𝓘(ℝ, V) (I.prod I) (fun w ↦ (φ₁ w, φ₂ w)) u v = (w₁, w₂) := by
      rw [mfderiv_prodMk hφ₁_diff hφ₂_diff]
      exact Prod.ext hw₁ hw₂
    exact congrArg (mfderiv (I.prod I) I (fun p : G × G ↦ p.1 * p.2) (φ₁ u, φ₂ u)) hp
  rw [hcomp_mul, heval 1 1 hφ₁_at hφ₂_at _ _ h1 h2, mfderiv_mul_apply_one (I := I)]

@[simp]
theorem addHatDeriv_mul_right [ContMDiffMul I 1 G] {F : V → G} {u : V}
    (hF : MDifferentiableAt 𝓘(ℝ, V) I F u) (g : G) :
    addHatDeriv I (fun w ↦ F w * g) u = addHatDeriv I F u := by
  have hR : MDifferentiableAt I I (· * g) (F u) :=
    (contMDiff_mul_right (I := I) (n := 1) (a := g)).mdifferentiable one_ne_zero (F u)
  have hc := addHatDeriv_comp_hatDeriv I I hR hF
  change addHatDeriv I ((fun x ↦ x * g) ∘ F) u = addHatDeriv I F u
  simpa using hc

@[simp]
theorem addHatDeriv_mul_left [CompleteSpace E] [LieGroup I ∞ G] {F : V → G} {u : V}
    (hF : MDifferentiableAt 𝓘(ℝ, V) I F u) (g : G) (v : V) :
    addHatDeriv I (fun w ↦ g * F w) u v =
      TauCeti.Lie.tangentAd (I := I) g (addHatDeriv I F u v) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hL : MDifferentiableAt I I (g * ·) (F u) :=
    (contMDiff_mul_left (I := I) (n := ∞) (a := g)).mdifferentiable (by simp) (F u)
  have hc := addHatDeriv_comp_hatDeriv I I hL hF
  change addHatDeriv I ((fun x ↦ g * x) ∘ F) u v = _
  simpa using DFunLike.congr_fun hc v

theorem addHatDeriv_monoidHom [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
    (ψ : G →* G') (hψ : Continuous ψ) {F : V → G} {u : V}
    (hF : MDifferentiableAt 𝓘(ℝ, V) I F u) :
    addHatDeriv I' (ψ ∘ F) u = (ψ.groupLieAlgebraMap I I').comp (addHatDeriv I F u) := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hψ_sm : ContMDiff I I' ∞ ψ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ hψ
  have hc := addHatDeriv_comp_hatDeriv I I' ((hψ_sm.mdifferentiable (by simp)) (F u)) hF
  rwa [hatDeriv_monoidHom I I' ψ hψ (F u)] at hc

private lemma mfderiv_pullbackHomeo_self {A E' : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : A ≃ₜ E')
    [cA : ChartedSpace E' A] (hcA : cA = e.pullbackChartedSpace)
    (x : A) (v : TangentSpace 𝓘(ℝ, E') x) :
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e x v : E') = (v : E') := by
  subst hcA
  let _ : ChartedSpace E' A := e.pullbackChartedSpace
  let _ : IsManifold 𝓘(ℝ, E') ∞ A := e.pullback_isManifold 𝓘(ℝ, E') ∞
  let φ := e.pullbackDiffeomorph 𝓘(ℝ, E') ∞
  have hφ : (φ : A → E') = e := Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, E') ∞ e
  have hdiff : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') e x :=
    hφ ▸ (φ.contMDiff.mdifferentiable (by simp)) x
  rw [← mvfderiv_apply_eq_mfderiv_apply, hdiff.mvfderiv]
  have hwr : writtenInExtChartAt 𝓘(ℝ, E') 𝓘(ℝ, E') x e = id := by
    ext y
    simp [writtenInExtChartAt]
  rw [hwr, (𝓘(ℝ, E')).range_eq_univ, fderivWithin_univ, fderiv_id]
  rfl

private lemma mfderiv_pullbackHomeo_symm_self {A E' : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : A ≃ₜ E')
    [cA : ChartedSpace E' A] (hcA : cA = e.pullbackChartedSpace)
    (y : E') (v : TangentSpace 𝓘(ℝ, E') y) :
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e.symm y v : E') = (v : E') := by
  subst hcA
  let _ : ChartedSpace E' A := e.pullbackChartedSpace
  let _ : IsManifold 𝓘(ℝ, E') ∞ A := e.pullback_isManifold 𝓘(ℝ, E') ∞
  let φ := e.pullbackDiffeomorph 𝓘(ℝ, E') ∞
  have hφ : (φ : A → E') = e := Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, E') ∞ e
  have hφ_symm : (φ.symm : E' → A) = e.symm :=
    Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, E') ∞ e
  have hφ_diff : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') e (e.symm y) :=
    hφ ▸ (φ.contMDiff.mdifferentiable (by simp)) (e.symm y)
  have hsymm_diff : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E') e.symm y :=
    hφ_symm ▸ (φ.symm.contMDiff.mdifferentiable (by simp)) y
  have hcomp := mfderiv_comp_apply y hφ_diff hsymm_diff v
  have hid : (e ∘ e.symm : E' → E') = id := funext fun z ↦ e.apply_symm_apply z
  rw [hid, mfderiv_id] at hcomp
  have h1 := mfderiv_pullbackHomeo_self e rfl (e.symm y) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e.symm y v)
  refine h1.symm.trans ?_
  rw [← hcomp]
  rfl

private lemma mfderiv_pullbackHomeo_conj {A B E₁ E₂ : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (eA : A ≃ₜ E₁) (eB : B ≃ₜ E₂)
    [cA : ChartedSpace E₁ A] (hcA : cA = eA.pullbackChartedSpace)
    [cB : ChartedSpace E₂ B] (hcB : cB = eB.pullbackChartedSpace)
    (f : E₁ → E₂) (x : A) (v : TangentSpace 𝓘(ℝ, E₁) x) :
    (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) (fun a : A ↦ eB.symm (f (eA a))) x v : E₂) =
      fderiv ℝ f (eA x) (v : E₁) := by
  subst hcA hcB
  let _ : ChartedSpace E₁ A := eA.pullbackChartedSpace
  let _ : ChartedSpace E₂ B := eB.pullbackChartedSpace
  let _ : IsManifold 𝓘(ℝ, E₁) ∞ A := eA.pullback_isManifold 𝓘(ℝ, E₁) ∞
  let _ : IsManifold 𝓘(ℝ, E₂) ∞ B := eB.pullback_isManifold 𝓘(ℝ, E₂) ∞
  let φA := eA.pullbackDiffeomorph 𝓘(ℝ, E₁) ∞
  let φB := eB.pullbackDiffeomorph 𝓘(ℝ, E₂) ∞
  have hφA : (φA : A → E₁) = eA := Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, E₁) ∞ eA
  have hφB : (φB : B → E₂) = eB := Homeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, E₂) ∞ eB
  have hφA_symm : (φA.symm : E₁ → A) = eA.symm :=
    Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, E₁) ∞ eA
  have hφB_symm : (φB.symm : E₂ → B) = eB.symm :=
    Homeomorph.coe_pullbackDiffeomorph_symm 𝓘(ℝ, E₂) ∞ eB
  let F : A → B := fun a ↦ eB.symm (f (eA a))
  by_cases hf : DifferentiableAt ℝ f (eA x)
  · have hA : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) eA x :=
      hφA ▸ (φA.contMDiff.mdifferentiable (by simp)) x
    have hB : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) eB.symm (f (eA x)) :=
      hφB_symm ▸ (φB.symm.contMDiff.mdifferentiable (by simp)) (f (eA x))
    have hcomp1 := mfderiv_comp_apply (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, E₂)) (I'' := 𝓘(ℝ, E₂)) x
      hB (hf.mdifferentiableAt.comp x hA) v
    have hcomp2 := mfderiv_comp_apply (I := 𝓘(ℝ, E₁)) (I' := 𝓘(ℝ, E₁)) (I'' := 𝓘(ℝ, E₂)) x
      hf.mdifferentiableAt hA v
    change (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) (eB.symm ∘ (f ∘ eA)) x v : E₂) = _
    rw [hcomp1, hcomp2]
    have hsymmB := mfderiv_pullbackHomeo_symm_self eB rfl (f (eA x))
      (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f (eA x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) eA x v))
    have hselfA := mfderiv_pullbackHomeo_self eA rfl x v
    refine hsymmB.trans ?_
    change (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f (eA x) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) eA x v) : E₂) = _
    rw [mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ f (eA x)) hselfA
  · have hndF : ¬ MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) F x := by
      intro hF
      have hf_eq : f = eB ∘ F ∘ eA.symm := by
        ext y
        simp [F, eA.apply_symm_apply, eB.apply_symm_apply]
      have hB : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) eB (F (eA.symm (eA x))) :=
        hφB ▸ (φB.contMDiff.mdifferentiable (by simp)) _
      have hAsymm : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) eA.symm (eA x) :=
        hφA_symm ▸ (φA.symm.contMDiff.mdifferentiable (by simp)) (eA x)
      have hF' : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) F (eA.symm (eA x)) := by
        simpa [eA.symm_apply_apply] using hF
      have hf_md : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) f (eA x) := by
        rw [hf_eq]
        exact hB.comp (eA x) (hF'.comp (eA x) hAsymm)
      exact hf hf_md.differentiableAt
    change (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) F x v : E₂) = _
    rw [mfderiv_zero_of_not_mdifferentiableAt hndF, fderiv_zero_of_not_differentiableAt hf]
    rfl

/-- **Remark (`main.tex` lines 332–342)**: on additive normed vector spaces `V` and `W` viewed
as multiplicative Lie groups via `Multiplicative.ofAdd`, `hatDeriv` coincides with the usual
Fréchet derivative `fderiv ℝ f g`. -/
theorem hatDeriv_multiplicative_eq_fderiv (f : V → W) (g v : V)
    [cV : ChartedSpace V (Multiplicative V)] (hcV : cV = (mulAddHomeo V).pullbackChartedSpace)
    [cW : ChartedSpace W (Multiplicative W)] (hcW : cW = (mulAddHomeo W).pullbackChartedSpace) :
    (hatDeriv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : Multiplicative V ↦ Multiplicative.ofAdd (f x.toAdd))
        (Multiplicative.ofAdd g) v : W) =
      fderiv ℝ f g v := by
  subst hcV hcW
  let _ : ChartedSpace V (Multiplicative V) := (mulAddHomeo V).pullbackChartedSpace
  let _ : ChartedSpace W (Multiplicative W) := (mulAddHomeo W).pullbackChartedSpace
  let v1 : TangentSpace 𝓘(ℝ, V) (1 : Multiplicative V) := v
  have hv1 : (v1 : V) = v := rfl
  change (hatDeriv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : Multiplicative V ↦ Multiplicative.ofAdd (f x.toAdd))
      (Multiplicative.ofAdd g) v1 : W) = fderiv ℝ f g v
  rw [hatDeriv_apply, mulRightInvariantVectorField_apply]
  have hR_eq : (fun x : Multiplicative V ↦ x * Multiplicative.ofAdd g) =
      fun x ↦ (mulAddHomeo V).symm ((fun y : V ↦ y + g) (mulAddHomeo V x)) := by
    funext x; rfl
  have hL_eq : (fun x : Multiplicative W ↦
        x * (Multiplicative.ofAdd (f (Multiplicative.ofAdd g).toAdd))⁻¹) =
      fun x ↦ (mulAddHomeo W).symm ((fun y : W ↦ y - f g) (mulAddHomeo W x)) := by
    funext x
    change Multiplicative.ofAdd (x.toAdd + (-f g)) = Multiplicative.ofAdd (x.toAdd - f g)
    rw [sub_eq_add_neg]
  have h1 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : Multiplicative V ↦ x * Multiplicative.ofAdd g)
      (1 : Multiplicative V) v1 : V) = v := by
    have h1a := congrArg
      (fun φ : Multiplicative V → Multiplicative V ↦ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) φ 1 v1 : V))
      hR_eq
    have h1b := mfderiv_pullbackHomeo_conj (mulAddHomeo V) (mulAddHomeo V) rfl rfl
      (fun y : V ↦ y + g) 1 v1
    have hd : HasFDerivAt (fun y : V ↦ y + g) (ContinuousLinearMap.id ℝ V)
        (mulAddHomeo V 1) :=
      (hasFDerivAt_id (mulAddHomeo V 1)).add_const g
    have hd_eq : fderiv ℝ (fun y : V ↦ y + g) (mulAddHomeo V 1) (v1 : V) = v := by
      rw [hd.fderiv, ContinuousLinearMap.id_apply]
    exact h1a.trans (h1b.trans hd_eq)
  have h2 := mfderiv_pullbackHomeo_conj (mulAddHomeo V) (mulAddHomeo W) rfl rfl f
    (Multiplicative.ofAdd g)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : Multiplicative V ↦ x * Multiplicative.ofAdd g)
      (1 : Multiplicative V) v1)
  have h3 := mfderiv_pullbackHomeo_conj (mulAddHomeo W) (mulAddHomeo W) rfl rfl
    (fun y : W ↦ y - f g) (Multiplicative.ofAdd (f (Multiplicative.ofAdd g).toAdd))
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : Multiplicative V ↦ Multiplicative.ofAdd (f x.toAdd))
      (Multiplicative.ofAdd g)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : Multiplicative V ↦ x * Multiplicative.ofAdd g)
        (1 : Multiplicative V) v1))
  rw [hL_eq]
  refine h3.trans ?_
  have hdW : HasFDerivAt (fun y : W ↦ y - f g) (ContinuousLinearMap.id ℝ W)
      (mulAddHomeo W (Multiplicative.ofAdd (f (Multiplicative.ofAdd g).toAdd))) :=
    (hasFDerivAt_id _).sub_const (f g)
  rw [hdW.fderiv]
  change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : Multiplicative V ↦ Multiplicative.ofAdd (f x.toAdd))
      (Multiplicative.ofAdd g)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun x : Multiplicative V ↦ x * Multiplicative.ofAdd g)
        (1 : Multiplicative V) v1) : W) = fderiv ℝ f g v
  refine h2.trans ?_
  exact congrArg (fderiv ℝ f g) h1

/-- Additive-domain variant of `hatDeriv_multiplicative_eq_fderiv`: for `f : V → W` into
`Multiplicative W`, `addHatDeriv` coincides with `fderiv ℝ f g`. -/
theorem addHatDeriv_multiplicative_eq_fderiv (f : V → W) (g v : V)
    [cW : ChartedSpace W (Multiplicative W)] (hcW : cW = (mulAddHomeo W).pullbackChartedSpace) :
    (addHatDeriv 𝓘(ℝ, W) (fun x : V ↦ Multiplicative.ofAdd (f x)) g v : W) =
      fderiv ℝ f g v := by
  subst hcW
  let _ : ChartedSpace W (Multiplicative W) := (mulAddHomeo W).pullbackChartedSpace
  let v' : TangentSpace 𝓘(ℝ, V) g := (NormedSpace.fromTangentSpace (𝕜 := ℝ) g).symm v
  have hv' : (v' : V) = v := NormedSpace.fromTangentSpace_symm_apply g v
  have hchart : (Homeomorph.refl V).pullbackChartedSpace (H := V) =
      (inferInstance : ChartedSpace V V) :=
    Homeomorph.pullbackChartedSpace_refl
  rw [addHatDeriv_apply]
  have hcongr_v : (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W)
      (fun x : Multiplicative W ↦ x * (Multiplicative.ofAdd (f g))⁻¹)
      (Multiplicative.ofAdd (f g))
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : V ↦ Multiplicative.ofAdd (f x)) g v) : W) =
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W)
        (fun x : Multiplicative W ↦ x * (Multiplicative.ofAdd (f g))⁻¹)
        (Multiplicative.ofAdd (f g))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : V ↦ Multiplicative.ofAdd (f x)) g v') : W) :=
    congrArg (fun u : TangentSpace 𝓘(ℝ, V) g ↦
      (mfderiv 𝓘(ℝ, W) 𝓘(ℝ, W)
        (fun x : Multiplicative W ↦ x * (Multiplicative.ofAdd (f g))⁻¹)
        (Multiplicative.ofAdd (f g))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : V ↦ Multiplicative.ofAdd (f x)) g u) : W))
      (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) g v).symm
  have hL_eq : (fun x : Multiplicative W ↦ x * (Multiplicative.ofAdd (f g))⁻¹) =
      fun x ↦ (mulAddHomeo W).symm ((fun y : W ↦ y - f g) (mulAddHomeo W x)) := by
    funext x
    change Multiplicative.ofAdd (x.toAdd + (-f g)) = Multiplicative.ofAdd (x.toAdd - f g)
    rw [sub_eq_add_neg]
  rw [hcongr_v, hL_eq]
  have h3 := mfderiv_pullbackHomeo_conj (mulAddHomeo W) (mulAddHomeo W) rfl rfl
    (fun y : W ↦ y - f g) (Multiplicative.ofAdd (f g))
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : V ↦ Multiplicative.ofAdd (f x)) g v')
  refine h3.trans ?_
  have hdW : HasFDerivAt (fun y : W ↦ y - f g) (ContinuousLinearMap.id ℝ W)
      (mulAddHomeo W (Multiplicative.ofAdd (f g))) :=
    (hasFDerivAt_id _).sub_const (f g)
  rw [hdW.fderiv]
  change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) (fun x : V ↦ Multiplicative.ofAdd (f x)) g v' : W) =
    fderiv ℝ f g v
  have h2 := mfderiv_pullbackHomeo_conj (Homeomorph.refl V) (mulAddHomeo W) hchart.symm rfl f g v'
  exact h2.trans (congrArg (fderiv ℝ f g) hv')

/-- Right-invariant derivative for a map `f : G → W` from a Lie group into a normed vector space
(viewed as its own additive Lie group `𝔤_W = W`): `d̂ f_g(X) = df_g(X_R(g))`. -/
def hatDerivToNormed (f : G → W) (g : G) : GroupLieAlgebra I G →L[ℝ] W :=
  (mvfderiv I f g).comp (mfderiv I I (· * g) 1)

theorem hatDerivToNormed_apply (f : G → W) (g : G) (X : GroupLieAlgebra I G) :
    hatDerivToNormed I f g X = mvfderiv I f g (mulRightInvariantVectorField X g) := by
  rw [mulRightInvariantVectorField_apply]
  rfl

/-- Chain rule between `hatDerivToNormed` and `addHatDeriv`:
`d̂ f_{F(u)} (d̂ F_u(v)) = d(f ∘ F)_u(v)`. -/
theorem hatDerivToNormed_comp_addHatDeriv [ContMDiffMul I 1 G]
    {f : G → W} {F : V → G} {u : V}
    (hf : MDifferentiableAt I 𝓘(ℝ, W) f (F u)) (hF : MDifferentiableAt 𝓘(ℝ, V) I F u) (v : V) :
    hatDerivToNormed I f (F u) (addHatDeriv I F u v) = fderiv ℝ (f ∘ F) u v := by
  rw [hatDerivToNormed_apply, addHatDeriv_apply]
  let v' : TangentSpace 𝓘(ℝ, V) u := (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm v
  have hr : mulRightInvariantVectorField
        (mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v')) (F u) =
      mfderiv 𝓘(ℝ, V) I F u v' := by
    rw [← rightTranslateEquiv_symm_apply, ← rightTranslateEquiv_apply]
    exact (rightTranslateEquiv I (F u)).apply_symm_apply _
  have h1 : mvfderiv I f (F u) (mulRightInvariantVectorField
        (mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v')) (F u)) =
      fderiv ℝ (f ∘ F) u v := by
    rw [hr, ← mvfderiv_comp_apply u hf hF, TauCeti.mvfderiv_eq_fderiv_apply]
    exact congrArg (fderiv ℝ (f ∘ F) u) (NormedSpace.fromTangentSpace_symm_apply (𝕜 := ℝ) u v)
  change mvfderiv I f (F u) (mulRightInvariantVectorField
    (mfderiv I I (· * (F u)⁻¹) (F u) (mfderiv 𝓘(ℝ, V) I F u v')) (F u)) = fderiv ℝ (f ∘ F) u v
  exact h1

/-- Derivative of `F_X : G → 𝔤`, `g ↦ Ad(g)(X)` (`main.tex` lines 513–519):
`d̂(F_X)_g(Y) = ad(Y)(Ad(g)(X)) = ⁅Y, Ad(g)(X)⁆`. -/
theorem hatDerivToNormed_tangentAd [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (X : GroupLieAlgebra I G) (g : G) (Y : GroupLieAlgebra I G) :
    hatDerivToNormed I (fun h : G ↦ show E from TauCeti.Lie.tangentAd (I := I) h X) g Y =
      (LieAlgebra.ad ℝ (GroupLieAlgebra I G) Y (TauCeti.Lie.tangentAd (I := I) g X) : E) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  dsimp only
  let xE : E := X
  let FX : G → E := fun h ↦ show E from TauCeti.Lie.tangentAd (I := I) h (xE : GroupLieAlgebra I G)
  change hatDerivToNormed I FX g Y = _
  rw [hatDerivToNormed_apply (f := FX), mulRightInvariantVectorField_apply]
  have hFX_cont : ContMDiff I 𝓘(ℝ, E) ∞ FX :=
    TauCeti.Lie.contMDiff_tangentAd_apply_const (I := I) (G := G) xE
  have hR_diff : MDifferentiableAt I I (· * g) 1 :=
    (contMDiff_mul_right (I := I) (n := ∞) (a := g)).mdifferentiable (by simp) 1
  have hc := mvfderiv_comp_apply_of_eq (I := I) (I' := I) (F := E) (1 : G) (y := g)
    ((hFX_cont.mdifferentiable (by simp)) g) hR_diff (one_mul g) Y
  change mvfderiv I FX g ((mfderiv I I (· * g) 1) Y) = _
  rw [← hc]
  have hfun : FX ∘ (· * g) =
      fun y : G ↦ show E from
        TauCeti.Lie.tangentAd (I := I) y (TauCeti.Lie.tangentAd (I := I) g X) := by
    funext y
    change (TauCeti.Lie.tangentAd (I := I) (y * g) (xE : GroupLieAlgebra I G) : E) =
      (TauCeti.Lie.tangentAd (I := I) y (TauCeti.Lie.tangentAd (I := I) g X) : E)
    rw [TauCeti.Lie.tangentAd_mul]
    rfl
  change mvfderiv I (FX ∘ (· * g)) 1 Y = _
  rw [hfun]
  exact TauCeti.Lie.mvfderiv_tangentAd_apply_one Y (TauCeti.Lie.tangentAd (I := I) g X)

end NormedAndAddHatDeriv

section AdRankAndSubalgebras

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {HG : Type*} [TopologicalSpace HG] (I : ModelWithCorners ℝ E HG)
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- Smallest `T`-invariant `ℝ`-submodule of `M` containing `S₀`. -/
def smallestInvariantSubspace {M : Type*} [AddCommGroup M] [Module ℝ M]
    (T : M →ₗ[ℝ] M) (S₀ : Submodule ℝ M) : Submodule ℝ M :=
  sInf { S : Submodule ℝ M | S₀ ≤ S ∧ S.map T ≤ S }

theorem le_smallestInvariantSubspace {M : Type*} [AddCommGroup M] [Module ℝ M]
    (T : M →ₗ[ℝ] M) (S₀ : Submodule ℝ M) :
    S₀ ≤ smallestInvariantSubspace T S₀ :=
  le_sInf fun _ h ↦ h.1

theorem map_smallestInvariantSubspace_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    (T : M →ₗ[ℝ] M) (S₀ : Submodule ℝ M) :
    (smallestInvariantSubspace T S₀).map T ≤ smallestInvariantSubspace T S₀ := by
  rw [smallestInvariantSubspace, le_sInf_iff]
  intro S hS
  exact le_trans (Submodule.map_mono (sInf_le hS)) hS.2

theorem smallestInvariantSubspace_le {M : Type*} [AddCommGroup M] [Module ℝ M]
    {T : M →ₗ[ℝ] M} {S₀ S : Submodule ℝ M} (h0 : S₀ ≤ S) (hT : S.map T ≤ S) :
    smallestInvariantSubspace T S₀ ≤ S :=
  sInf_le ⟨h0, hT⟩

/-- Iterated characterization `smallestInvariantSubspace T S₀ = ⨆ k : ℕ, S₀.map (T ^ k)`. -/
theorem smallestInvariantSubspace_eq_iSup {M : Type*} [AddCommGroup M] [Module ℝ M]
    (T : M →ₗ[ℝ] M) (S₀ : Submodule ℝ M) :
    smallestInvariantSubspace T S₀ = ⨆ k : ℕ, S₀.map (T ^ k) := by
  apply le_antisymm
  · refine smallestInvariantSubspace_le (le_iSup_of_le 0 (by simp [Module.End.one_eq_id])) ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun k ↦ le_iSup_of_le (k + 1) ?_
    rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ']
  · refine iSup_le fun k ↦ ?_
    induction k with
    | zero => simpa [Module.End.one_eq_id] using le_smallestInvariantSubspace T S₀
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
      exact le_trans (Submodule.map_mono ih) (map_smallestInvariantSubspace_le T S₀)

/-- Finite-dimensional Kalman stabilization (`main.tex` lines 389–394, 620, 647–652):
`smallestInvariantSubspace T S₀ = ⨆ k : Fin (finrank ℝ M), S₀.map (T ^ (k : ℕ))`. -/
theorem smallestInvariantSubspace_eq_iSup_fin {M : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] (T : M →ₗ[ℝ] M) (S₀ : Submodule ℝ M) :
    smallestInvariantSubspace T S₀ =
      ⨆ k : Fin (Module.finrank ℝ M), S₀.map (T ^ (k : ℕ)) := by
  by_cases hzero : Module.finrank ℝ M = 0
  · have : Subsingleton M := Module.finrank_zero_iff.mp hzero
    exact Subsingleton.elim _ _
  · have hpos : 0 < Module.finrank ℝ M := Nat.pos_of_ne_zero hzero
    let K : Submodule ℝ M := ⨆ k : Fin (Module.finrank ℝ M), S₀.map (T ^ (k : ℕ))
    apply le_antisymm
    · refine smallestInvariantSubspace_le
          (le_iSup_of_le ⟨0, hpos⟩ (by simp [Module.End.one_eq_id])) ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun k ↦ ?_
      rw [← Submodule.map_comp]
      by_cases hlt : k.1 + 1 < Module.finrank ℝ M
      · exact le_iSup_of_le ⟨k.1 + 1, hlt⟩ (by rw [pow_succ', Module.End.mul_eq_comp])
      · have heq : k.1 + 1 = Module.finrank ℝ M := by omega
        rw [← Module.End.mul_eq_comp, ← pow_succ', heq]
        rintro _ ⟨x, hx, rfl⟩
        have hch := LinearMap.aeval_self_charpoly T
        have hdeg : T.charpoly.natDegree = Module.finrank ℝ M := T.charpoly_natDegree
        have hmonic : T.charpoly.Monic := T.charpoly_monic
        rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmonic.coeff_natDegree,
          one_smul, hdeg] at hch
        have hpow : T ^ Module.finrank ℝ M =
            - ∑ i ∈ Finset.range (Module.finrank ℝ M),
                T.charpoly.coeff i • T ^ i := by
          simpa [Algebra.smul_def] using eq_neg_of_add_eq_zero_right hch
        have hx_eval : (T ^ Module.finrank ℝ M) x =
            ∑ i ∈ Finset.range (Module.finrank ℝ M),
              (-T.charpoly.coeff i) • (T ^ i) x := by
          rw [hpow, LinearMap.neg_apply, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp [neg_smul]
        rw [hx_eval]
        refine Submodule.sum_mem K fun i hi ↦ Submodule.smul_mem K _ ?_
        have hi_lt : i < Module.finrank ℝ M := Finset.mem_range.mp hi
        exact Submodule.mem_iSup_of_mem ⟨i, hi_lt⟩ ⟨x, hx, rfl⟩
    · refine iSup_le fun k ↦ ?_
      rw [smallestInvariantSubspace_eq_iSup]
      exact le_iSup_of_le k.1 le_rfl

/-- **Definition (`\ref{adrankdef}`, line 381)**: the discrete-time linear system satisfies the
ad-rank condition when the smallest `dψ_1`-invariant subspace of `𝔤` containing `im(d̂ F_0)`
equals `𝔤`. -/
def SatisfiesAdRank (F : V → G) (ψ : G ≃* G) : Prop :=
  smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
    (LinearMap.range (addHatDeriv I F 0).toLinearMap) = ⊤

/-- The subspace `W ⊆ 𝔤` (`main.tex` line 386) spanned by `{d̂ F_x(y) : x ∈ U, y ∈ V}`. -/
def controlDerivSpan (F : V → G) (U : Set V) : Submodule ℝ (GroupLieAlgebra I G) :=
  ⨆ x ∈ U, LinearMap.range (addHatDeriv I F x).toLinearMap

theorem mem_controlDerivSpan_of_mem {F : V → G} {U : Set V} {x : V} (hx : x ∈ U) (y : V) :
    addHatDeriv I F x y ∈ controlDerivSpan I F U :=
  Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem hx ⟨y, rfl⟩)

theorem controlDerivSpan_eq_span (F : V → G) (U : Set V) :
    controlDerivSpan I F U =
      Submodule.span ℝ { z | ∃ x ∈ U, ∃ y : V, addHatDeriv I F x y = z } := by
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span ⟨x, hx, y, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, y, rfl⟩
    exact mem_controlDerivSpan_of_mem I hx y

/-- The smallest `dψ_1`-invariant subspace `V ⊆ 𝔤` containing `W` (`main.tex` line 389). -/
def controlAdSpan (F : V → G) (ψ : G ≃* G) (U : Set V) : Submodule ℝ (GroupLieAlgebra I G) :=
  smallestInvariantSubspace (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap
    (controlDerivSpan I F U)

/-- The accessibility Lie subalgebra `h ⊆ 𝔤` (`main.tex` line 395) generated by `V`. -/
def accessibilitySubalgebra [CompleteSpace E] [LieGroup I ∞ G]
    (F : V → G) (ψ : G ≃* G) (U : Set V) :
    LieSubalgebra ℝ (GroupLieAlgebra I G) :=
  LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G) (controlAdSpan I F ψ U : Set (GroupLieAlgebra I G))

theorem addHatDeriv_mem_accessibilitySubalgebra [CompleteSpace E] [LieGroup I ∞ G]
    (F : V → G) (ψ : G ≃* G) {U : Set V} {x : V} (hx : x ∈ U) (y : V) :
    addHatDeriv I F x y ∈ accessibilitySubalgebra I F ψ U :=
  LieSubalgebra.subset_lieSpan
    (le_smallestInvariantSubspace _ _ (mem_controlDerivSpan_of_mem I hx y))

/-- Infinitesimal Lie-algebra automorphism `bψ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤` induced by a continuous group
automorphism `ψ : G ≃* G`. -/
def infAutOfMulEquiv [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) :
    GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ GroupLieAlgebra I G :=
  let φ : ContMDiffMonoidMorphism I I ∞ G G :=
    { toMonoidHom := ψ.toMonoidHom
      contMDiff_toFun := TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ }
  { toFun := ψ.toMonoidHom.groupLieAlgebraMap I I
    invFun := ψ.symm.toMonoidHom.groupLieAlgebraMap I I
    left_inv := fun X ↦ by
      rw [← ContinuousLinearMap.comp_apply,
        ← MonoidHom.groupLieAlgebraMap_comp (I := I) (J := I) (J' := I)
          ψ.symm.toMonoidHom ψ.toMonoidHom]
      · have hcomp : ψ.symm.toMonoidHom.comp ψ.toMonoidHom = MonoidHom.id G := by
          ext g; simp
        rw [hcomp, MonoidHom.groupLieAlgebraMap_id, ContinuousLinearMap.id_apply]
      · exact ((TauCeti.Lie.contMDiff_of_continuous_monoidHom
          ψ.symm.toMonoidHom hψ_inv).mdifferentiable (by simp)) 1
      · exact ((TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ).mdifferentiable
          (by simp)) 1
    right_inv := fun X ↦ by
      rw [← ContinuousLinearMap.comp_apply,
        ← MonoidHom.groupLieAlgebraMap_comp (I := I) (J := I) (J' := I)
          ψ.toMonoidHom ψ.symm.toMonoidHom]
      · have hcomp : ψ.toMonoidHom.comp ψ.symm.toMonoidHom = MonoidHom.id G := by
          ext g; simp
        rw [hcomp, MonoidHom.groupLieAlgebraMap_id, ContinuousLinearMap.id_apply]
      · exact ((TauCeti.Lie.contMDiff_of_continuous_monoidHom ψ.toMonoidHom hψ).mdifferentiable
          (by simp)) 1
      · exact ((TauCeti.Lie.contMDiff_of_continuous_monoidHom
          ψ.symm.toMonoidHom hψ_inv).mdifferentiable (by simp)) 1
    map_add' := map_add _
    map_smul' := map_smul _
    map_lie' := fun {X Y} ↦ φ.groupLieAlgebraMap_lie X Y }

@[simp]
theorem infAutOfMulEquiv_apply [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    (X : GroupLieAlgebra I G) :
    infAutOfMulEquiv I ψ hψ hψ_inv X = ψ.toMonoidHom.groupLieAlgebraMap I I X := rfl

@[simp]
theorem infAutOfMulEquiv_symm_apply [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm)
    (X : GroupLieAlgebra I G) :
    (infAutOfMulEquiv I ψ hψ hψ_inv).symm X = ψ.symm.toMonoidHom.groupLieAlgebraMap I I X := rfl

/-- The accessibility subalgebra `h` is invariant under `dψ_1` (`main.tex` line 395). -/
theorem map_accessibilitySubalgebra_eq [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) (U : Set V) :
    (accessibilitySubalgebra I F ψ U).map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom =
      accessibilitySubalgebra I F ψ U := by
  let bpsi := infAutOfMulEquiv I ψ hψ hψ_inv
  have hV_map : Submodule.map bpsi.toLinearMap (controlAdSpan I F ψ U) ≤ controlAdSpan I F ψ U :=
    map_smallestInvariantSubspace_le (ψ.toMonoidHom.groupLieAlgebraMap I I).toLinearMap _
  have hV_eq : Submodule.map bpsi.toLinearMap (controlAdSpan I F ψ U) = controlAdSpan I F ψ U :=
    Submodule.eq_of_le_of_finrank_eq hV_map
      (bpsi.toLinearEquiv.finrank_map_eq (controlAdSpan I F ψ U))
  have hmap_sub : (accessibilitySubalgebra I F ψ U).map bpsi.toLieHom =
      LieSubalgebra.lieSpan ℝ (GroupLieAlgebra I G)
        ((bpsi.toLieHom : _ → GroupLieAlgebra I G) '' (controlAdSpan I F ψ U : Set _)) := by
    rw [accessibilitySubalgebra, LieSubalgebra.map_lieSpan]
  have himg : (bpsi.toLieHom : _ → GroupLieAlgebra I G) '' (controlAdSpan I F ψ U : Set _) =
      (controlAdSpan I F ψ U : Set _) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [← hV_eq]
      exact Submodule.mem_map_of_mem hx
    · intro hy
      rw [← hV_eq] at hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩
  rw [hmap_sub, himg]
  rfl

/-- Equivalence in `main.tex` line 395: `h` is the smallest `dψ_1`-invariant Lie subalgebra of `𝔤`
containing `d̂ F_x(y)` for all `x ∈ U` and `y ∈ V`. -/
theorem accessibilitySubalgebra_le_of_invariant [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (F : V → G) (ψ : G ≃* G) (hψ : Continuous ψ) (hψ_inv : Continuous ψ.symm) (U : Set V)
    (K : LieSubalgebra ℝ (GroupLieAlgebra I G))
    (hK_img : ∀ x ∈ U, ∀ y : V, addHatDeriv I F x y ∈ K)
    (hK_inv : K.map (infAutOfMulEquiv I ψ hψ hψ_inv).toLieHom ≤ K) :
    accessibilitySubalgebra I F ψ U ≤ K := by
  rw [accessibilitySubalgebra, LieSubalgebra.lieSpan_le]
  change (controlAdSpan I F ψ U : Set (GroupLieAlgebra I G)) ⊆ K.toSubmodule
  refine smallestInvariantSubspace_le ?_ ?_
  · rw [controlDerivSpan]
    refine iSup₂_le fun x hx ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact hK_img x hx y
  · rintro _ ⟨X, hX, rfl⟩
    exact hK_inv ⟨X, hX, rfl⟩

end AdRankAndSubalgebras

end Papers.arxiv_2406_16237
