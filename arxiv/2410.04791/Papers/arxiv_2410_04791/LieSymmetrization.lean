module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kexiang Cao, Fangyang Zheng, "Streets-Tian
   Conjecture on Lie algebras with codimension $2$ abelian ideals", arXiv:2410.04791 (v1),
   https://arxiv.org/abs/2410.04791. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.HermitianForm
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Kahler
public import PaperLib.Geometry.Lie.BiInvariant
public import Papers.arxiv_2410_04791.LieQuotient
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.Orientation.TopForm

/-!
# Milnor Unimodularity, Belgun/EFV Symmetrization, and Left-Invariant Kähler Descent

Formalization of Milnor's unimodularity theorem for compact quotients $\Gamma \backslash G$ by
discrete subgroups, Belgun / Enrietti--Fino--Vezzoni symmetrization of taming closed $2$-forms to
left-invariant Hermitian-symplectic $2$-cocycles, complex-manifold quotient bridges, and
left-invariant Kähler descent for compact quotients $\Gamma \backslash G$ from Cao and Zheng,
*Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals*
(`arXiv:2410.04791v1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04791.isUnimodular_of_compactSpace_quotient`: Milnor unimodularity of
  `GroupLieAlgebra 𝓘(ℝ, E) G` when `Γ \ G` is compact.
- `Papers.arxiv_2410_04791.exists_isLieTwoCocycle_tames_of_compactSpace_quotient`: Belgun /
  Enrietti--Fino--Vezzoni symmetrization of a closed taming $2$-form on compact `Γ \ G`.
- `Papers.arxiv_2410_04791.lieComplexQuotient_unimodular_and_isComplexLieStructure`,
  `Papers.arxiv_2410_04791.exists_isLieTwoCocycle_tames_of_lieComplexQuotient`,
  `Papers.arxiv_2410_04791.kahler_descent_of_isHermitian_isLieTwoCocycle`,
  `Papers.arxiv_2410_04791.kahler_descent_of_quotient_complexManifold`: complex-manifold
  quotient bridge and left-invariant Kähler descent.

## Source correspondence

In `main.tex` (`arXiv:2410.04791v1`):
- Lines 181--184: Milnor unimodularity (`isUnimodular_of_compactSpace_quotient`) and
  Belgun / Enrietti--Fino--Vezzoni symmetrization
  (`exists_isLieTwoCocycle_tames_of_compactSpace_quotient`).
- Lines 148--150: Complex-manifold quotient reduction and left-invariant Kähler
  descent (`lieComplexQuotient_unimodular_and_isComplexLieStructure`,
  `exists_isLieTwoCocycle_tames_of_lieComplexQuotient`,
  `kahler_descent_of_isHermitian_isLieTwoCocycle`,
  `kahler_descent_of_quotient_complexManifold`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle FiberBundle Filter Manifold Set VectorField
open scoped ContDiff Manifold Pointwise Topology TauCeti.ComplexManifold Papers.arxiv_2410_04791

namespace Papers.arxiv_2410_04791

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Milnor Unimodularity and Belgun / EFV Symmetrization on Compact Quotients -/

/-- Scalar multiplication of a smooth `k`-form by a smooth real-valued function. -/
def smoothFunSmul {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {k : ℕ} {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ k) : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ k :=
  ⟨fun x ↦ f x • φ.1 x, by exact (φ.isSmoothForm.fun_smul hf).mem_smoothBundleForms⟩

@[simp]
theorem smoothFunSmul_apply {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {k : ℕ} {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ k) (x : M) :
    (smoothFunSmul hf φ).1 x = f x • φ.1 x := rfl

private theorem mextDeriv_eq_of_mextDerivₗ_eq {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {k : ℕ} {α : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ k}
    {β : TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ (k + 1)}
    (h : TauCeti.mextDerivₗ 𝓘(ℝ, E) k α = β) : TauCeti.mextDeriv α.1 = β.1 :=
  (TauCeti.mextDerivₗ_apply 𝓘(ℝ, E) k α).symm.trans (congrArg Subtype.val h)

private theorem isClosed_mpullback_of_isClosed {E₁ M₁ E₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [IsManifold 𝓘(ℝ, E₁) ∞ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    [IsManifold 𝓘(ℝ, E₂) ∞ M₂]
    {k : ℕ} {f : M₁ → M₂} (hf : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f)
    {η : TauCeti.SmoothForm 𝓘(ℝ, E₂) M₂ ℝ k} (hη : η.IsClosed) :
    (TauCeti.SmoothForm.mpullback f hf η).IsClosed := by
  rw [TauCeti.SmoothForm.isClosed_def]
  have hd : TauCeti.mextDerivₗ 𝓘(ℝ, E₂) k η = 0 := Subtype.ext <|
    (TauCeti.mextDerivₗ_apply 𝓘(ℝ, E₂) k η).trans ((TauCeti.SmoothForm.isClosed_def η).mp hη)
  rw [← TauCeti.mextDerivₗ_apply, TauCeti.SmoothForm.mextDerivₗ_mpullback, hd, map_zero]; rfl

section UnimodularAndSymmetrization

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

private lemma mlieBracket_mulInvariant (g : G) (A B : GroupLieAlgebra 𝓘(ℝ, E) G) :
    mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField A) (mulInvariantVectorField B) g =
      mulInvariantVectorField ⁅A, B⁆ g := by
  rw [GroupLieAlgebra.bracket_def, ← mulInvariantVector_mlieBracket, mulInvariantVectorField_one]

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private lemma mulInvariantVectorField_map_add (A B : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) :
    mulInvariantVectorField (A + B) g =
      mulInvariantVectorField A g + mulInvariantVectorField B g :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1).map_add A B

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private lemma mulInvariantVectorField_map_smul (r : ℝ) (A : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) :
    mulInvariantVectorField (r • A) g = r • mulInvariantVectorField A g :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1).map_smul r A

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private lemma mulInvariantVectorField_map_neg (A : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) :
    mulInvariantVectorField (-A) g = -mulInvariantVectorField A g :=
  (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1).map_neg A

omit [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ, E) ∞ G] in
private lemma sum_apply_update_eq_trace_mul {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (vol₀ : GroupLieAlgebra 𝓘(ℝ, E) G [⋀^Fin n]→L[ℝ] ℝ)
    (L : Module.End ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) :
    ∑ i : Fin n, vol₀ (Function.update b i (L (b i))) =
      LinearMap.trace ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) L * vol₀ b := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← b.sum_repr (L (b i))]
  rw [← vol₀.coe_toAlternatingMap, vol₀.toAlternatingMap.map_update_sum, Finset.sum_eq_single i]
  · simp [Matrix.diag, LinearMap.toMatrix_apply, vol₀.toAlternatingMap.map_update_smul]
  · intro j _ hji
    rw [vol₀.toAlternatingMap.map_update_smul]
    have heq : Function.update (⇑b) i (b j) i = Function.update (⇑b) i (b j) j := by
      rw [Function.update_self, Function.update_of_ne hji]
    rw [vol₀.toAlternatingMap.map_eq_zero_of_eq _ heq hji.symm, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private def mulInvariantBasisAt {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (g : G) :
    Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) g) :=
  b.map
    { toFun := fun Z ↦ mulInvariantVectorField Z g
      map_add' := fun Z₁ Z₂ ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1).map_add Z₁ Z₂
      map_smul' := fun r Z ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g * ·) 1).map_smul r Z
      invFun := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g⁻¹ * ·) g
      left_inv := fun Z ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField Z g
      right_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v }

omit [FiniteDimensional ℝ E] in
private lemma coe_mulInvariantBasisAt {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) (g : G) :
    (mulInvariantBasisAt b g : Fin n → TangentSpace 𝓘(ℝ, E) g) =
      fun i ↦ mulInvariantVectorField (b i) g := rfl

/-- Unified Cartan formula for `f • η_X` on `G`: for any top-degree alternating map `vol₀` on
`𝔤 = GroupLieAlgebra 𝓘(ℝ, E) G`, left-invariant vector `X ∈ 𝔤`, and smooth scalar function
`f : G → ℝ`, `d(f • ι_X ν) = (X^L(f) - tr(ad_X) f) • ν`. -/
theorem mextDeriv_fun_smul_leftInvariantForm_curryLeft {m : ℕ}
    (hd : Module.finrank ℝ E = m + 1)
    (vol₀ : GroupLieAlgebra 𝓘(ℝ, E) G [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) {f : G → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) :
    TauCeti.mextDeriv
        (smoothFunSmul hf (TauCeti.leftInvariantForm (vol₀.curryLeftTopological X))).1 =
      fun g ↦ (mvfderiv 𝓘(ℝ, E) f g (mulInvariantVectorField X g) -
        f g * LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X) •
          (TauCeti.leftInvariantForm vol₀).1 g := by
  let _ : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := inferInstanceAs (FiniteDimensional ℝ E)
  let ν := TauCeti.leftInvariantForm vol₀
  let ψ := smoothFunSmul hf ν
  have hclosed : TauCeti.mextDeriv ψ.1 = 0 :=
    TauCeti.mextDeriv_eq_zero_of_finrank_le (by rw [hd]) ψ.1
  have hint : TauCeti.RoughForm.interior (mulInvariantVectorField X) ψ.1 =
      (smoothFunSmul hf (TauCeti.leftInvariantForm (vol₀.curryLeftTopological X))).1 := by
    funext g; ext v
    rw [TauCeti.RoughForm.interior_apply, smoothFunSmul_apply, ContinuousAlternatingMap.smul_apply,
      smoothFunSmul_apply, ContinuousAlternatingMap.smul_apply, TauCeti.leftInvariantForm_apply,
      TauCeti.leftInvariantForm_apply]
    let w : Fin m → GroupLieAlgebra 𝓘(ℝ, E) G := fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g⁻¹ * ·) g (v i)
    have hcurry : (vol₀.curryLeftTopological X) w = vol₀ (Matrix.vecCons X w) :=
      ContinuousAlternatingMap.curryLeftTopological_apply_apply vol₀ X w
    refine congrArg (f g • ·) ((congrArg vol₀ (funext fun j ↦ ?_)).trans hcurry.symm)
    cases j using Fin.cases with
    | zero => exact TauCeti.mfderiv_inv_mul_mulInvariantVectorField X g
    | succ _ => rfl
  have hcartan := TauCeti.mlieDerivForm_eq_mextDeriv_interior ψ.mdifferentiable
    ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp)) hclosed
  rw [← hint, ← hcartan]
  let b : Module.Basis (Fin (m + 1)) ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    Module.finBasisOfFinrankEq ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) hd
  funext g
  refine sub_eq_zero.mp (((TauCeti.mlieDerivForm (mulInvariantVectorField X) ψ.1 g -
    (mvfderiv 𝓘(ℝ, E) f g (mulInvariantVectorField X g) -
      f g * LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X) • ν.1 g).map_basis_eq_zero_iff
        (mulInvariantBasisAt b g)).mp ?_)
  rw [ContinuousAlternatingMap.sub_apply, coe_mulInvariantBasisAt,
    TauCeti.mlieDerivForm_apply_vectorField (ψ.mdifferentiableAt g)
      (fun i ↦ (contMDiff_mulInvariantVectorField_infty (b i)).mdifferentiable (by simp) g)]
  have heval (y : G) : ψ.1 y (fun i ↦ mulInvariantVectorField (b i) y) = f y * vol₀ b := by
    simp only [ψ, smoothFunSmul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, ν,
      TauCeti.leftInvariantForm_apply, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  have hupd (i : Fin (m + 1)) :
      ψ.1 g (Function.update (fun j ↦ mulInvariantVectorField (b j) g) i
        (mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField X) (mulInvariantVectorField (b i)) g)) =
      f g * vol₀ (Function.update b i (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X (b i))) := by
    rw [mlieBracket_mulInvariant, smoothFunSmul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, TauCeti.leftInvariantForm_apply]
    congr 2; funext j
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, Function.update_self]
      exact TauCeti.mfderiv_inv_mul_mulInvariantVectorField ⁅X, b j⁆ g
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact TauCeti.mfderiv_inv_mul_mulInvariantVectorField (b j) g
  have hmvf : mvfderiv 𝓘(ℝ, E) (fun y ↦ f y * vol₀ b) g (mulInvariantVectorField X g) =
      mvfderiv 𝓘(ℝ, E) f g (mulInvariantVectorField X g) * vol₀ b := by
    let L : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (vol₀ b)
    have hcomp : (fun y : G ↦ f y * vol₀ b) = L ∘ f := funext fun y ↦ by simp [L]
    rw [hcomp, L.mvfderiv_comp_apply ((hf g).mdifferentiableAt (by simp))]
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  simp only [heval, hmvf, hupd, ← Finset.mul_sum, sum_apply_update_eq_trace_mul b vol₀,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, ν, TauCeti.leftInvariantForm_apply,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField, LieAlgebra.traceAd_apply]
  ring

/-- **Exterior derivative of a contracted left-invariant volume form**:
for `vol₀ : 𝔤 [⋀^Fin (m + 1)]→L[ℝ] ℝ` in top degree `finrank ℝ E = m + 1`, the contracted
`m`-form `η_X = leftInvariantForm (vol₀.curryLeftTopological X)` satisfies
`d η_X = -tr(ad_X) • leftInvariantForm vol₀`. -/
theorem mextDerivₗ_leftInvariantForm_curryLeft {m : ℕ} (hd : Module.finrank ℝ E = m + 1)
    (vol₀ : GroupLieAlgebra 𝓘(ℝ, E) G [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    (X : GroupLieAlgebra 𝓘(ℝ, E) G) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) m (TauCeti.leftInvariantForm (vol₀.curryLeftTopological X)) =
      -(LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X) • TauCeti.leftInvariantForm vol₀ := by
  have h1 := mextDeriv_fun_smul_leftInvariantForm_curryLeft hd vol₀ X
    (f := fun _ : G ↦ (1 : ℝ)) contMDiff_const
  have hone : smoothFunSmul (E := E) (f := fun _ : G ↦ (1 : ℝ)) contMDiff_const
      (TauCeti.leftInvariantForm (vol₀.curryLeftTopological X)) =
      TauCeti.leftInvariantForm (vol₀.curryLeftTopological X) := by
    ext g v; simp [smoothFunSmul_apply]
  rw [hone] at h1; ext g v
  rw [TauCeti.mextDerivₗ_apply, congrFun h1 g]; simp [mvfderiv_const]

section CompactQuotient

variable [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ]

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [DiscreteTopology Γ] in
/-- Descent of a `Γ`-invariant real function on `G` to `Γ \ G` via `Quotient.lift`. -/
def descendSmoothFunction (f : G → ℝ) (hinv : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = f g) :
    MulAction.orbitRel.Quotient Γ G → ℝ :=
  Quotient.lift f (by rintro _ b ⟨γ, rfl⟩; exact hinv γ b)

omit [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [DiscreteTopology Γ] in
@[simp]
theorem descendSmoothFunction_mk (f : G → ℝ) (hinv : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = f g)
    (g : G) :
    descendSmoothFunction Γ f hinv (Quotient.mk (MulAction.orbitRel Γ G) g) = f g := rfl

theorem contMDiff_descendSmoothFunction {f : G → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hinv : ∀ (γ : Γ) (g : G), f ((γ : G) * g) = f g) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (descendSmoothFunction Γ f hinv) := by
  let fC : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
  let η₀ := TauCeti.SmoothForm.ofFunction (I := 𝓘(ℝ, E)) fC
  have hη₀ : ∀ γ : Γ, TauCeti.SmoothForm.mpullback (γ • ·) (contMDiff_const_smul γ) η₀ = η₀ := by
    intro γ; ext g v
    rw [TauCeti.SmoothForm.mpullback_apply]
    dsimp only [η₀]
    rw [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply,
      TauCeti.RoughForm.ofFunction_apply]
    exact hinv γ g
  let η := descendFormDiscrete Γ η₀ hη₀
  have hrough : η.1 = TauCeti.RoughForm.ofFunction 𝓘(ℝ, E) (descendSmoothFunction Γ f hinv) := by
    funext q; obtain ⟨g, rfl⟩ := Quotient.mk_surjective q; ext v
    have hp := mpullback_quotientMk_descendFormDiscrete Γ η₀ hη₀
    let v₀ : Fin 0 → TangentSpace 𝓘(ℝ, E) g := Fin.elim0
    have hg := (TauCeti.SmoothForm.mpullback_apply _ _ η g v₀).symm.trans
      (DFunLike.congr_fun (congrFun (congrArg Subtype.val hp) g) v₀)
    dsimp only [η₀] at hg
    rw [TauCeti.SmoothForm.coe_ofFunction, TauCeti.RoughForm.ofFunction_apply] at hg
    change _ = f g at hg
    rw [TauCeti.RoughForm.ofFunction_apply, descendSmoothFunction_mk, ← hg]
    congr 1; funext i; fin_cases i
  exact TauCeti.isSmoothForm_ofFunction_iff.mp (hrough ▸ η.isSmoothForm)

private lemma mvfderiv_quotient_comp_inv (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {F : MulAction.orbitRel.Quotient Γ G → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F)
    (γ : Γ) (g : G) :
    mvfderiv 𝓘(ℝ, E) (F ∘ Quotient.mk (MulAction.orbitRel Γ G)) ((γ : G) * g)
        (mulInvariantVectorField X ((γ : G) * g)) =
      mvfderiv 𝓘(ℝ, E) (F ∘ Quotient.mk (MulAction.orbitRel Γ G)) g
        (mulInvariantVectorField X g) := by
  let f : G → ℝ := F ∘ Quotient.mk (MulAction.orbitRel Γ G)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f :=
    hF.comp (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
  have hfg : f ∘ ((γ : G) * ·) = f := funext fun y ↦ congrArg F (Quotient.sound ⟨γ, rfl⟩)
  change mvfderiv 𝓘(ℝ, E) f ((γ : G) * g) (mulInvariantVectorField X ((γ : G) * g)) =
    mvfderiv 𝓘(ℝ, E) f g (mulInvariantVectorField X g)
  rw [← mfderiv_mul_left_mulInvariantVectorField, mvfderiv_apply_eq_mfderiv_apply,
    mvfderiv_apply_eq_mfderiv_apply, ← ContinuousLinearMap.comp_apply,
    ← mfderiv_comp g ((hf ((γ : G) * g)).mdifferentiableAt (by simp))
      ((contMDiff_mul_left (G := G) (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiableAt (by simp)), hfg]
  rfl

/-- Directional derivative `L_X F` on `Γ \ G` of a smooth function `F : Γ \ G → ℝ` along a
left-invariant vector field `X^L`, descended from `g ↦ mvfderiv (F ∘ q) g (X^L_g)` on `G`. -/
def quotientDirectionalDeriv (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {F : MulAction.orbitRel.Quotient Γ G → ℝ}
    (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F) : MulAction.orbitRel.Quotient Γ G → ℝ :=
  descendSmoothFunction Γ
    (fun g ↦ mvfderiv 𝓘(ℝ, E) (F ∘ Quotient.mk (MulAction.orbitRel Γ G)) g
      (mulInvariantVectorField X g))
    (by exact mvfderiv_quotient_comp_inv Γ X hF)

@[simp]
theorem quotientDirectionalDeriv_mk (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {F : MulAction.orbitRel.Quotient Γ G → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F) (g : G) :
    quotientDirectionalDeriv Γ X hF (Quotient.mk (MulAction.orbitRel Γ G) g) =
      mvfderiv 𝓘(ℝ, E) (F ∘ Quotient.mk (MulAction.orbitRel Γ G)) g
        (mulInvariantVectorField X g) := rfl

theorem contMDiff_quotientDirectionalDeriv (X : GroupLieAlgebra 𝓘(ℝ, E) G)
    {F : MulAction.orbitRel.Quotient Γ G → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (quotientDirectionalDeriv Γ X hF) := by
  let f : G → ℝ := F ∘ Quotient.mk (MulAction.orbitRel Γ G)
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f :=
    hF.comp (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
  let fC : C^∞⟮𝓘(ℝ, E), G; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨f, hf⟩
  let α := TauCeti.mextDerivₗ 𝓘(ℝ, E) 0 (TauCeti.SmoothForm.ofFunction fC)
  have hint_eq : TauCeti.RoughForm.interior (mulInvariantVectorField X) α.1 =
      TauCeti.RoughForm.ofFunction 𝓘(ℝ, E)
        (fun g : G ↦ mvfderiv 𝓘(ℝ, E) f g (mulInvariantVectorField X g)) := by
    funext g; ext v
    rw [TauCeti.RoughForm.interior_apply, TauCeti.RoughForm.ofFunction_apply,
      show Matrix.vecCons (mulInvariantVectorField X g) v = ![mulInvariantVectorField X g] from
        funext fun i ↦ by fin_cases i; rfl,
      show α.1 = TauCeti.mextDeriv (TauCeti.SmoothForm.ofFunction fC).1 from
        TauCeti.mextDerivₗ_apply 𝓘(ℝ, E) 0 _,
      TauCeti.SmoothForm.coe_ofFunction, TauCeti.mextDeriv_ofFunction_apply]
    rfl
  exact contMDiff_descendSmoothFunction Γ
    (TauCeti.isSmoothForm_ofFunction_iff.mp
      (hint_eq ▸ α.isSmoothForm.interior (contMDiff_mulInvariantVectorField_infty X)))
    (mvfderiv_quotient_comp_inv Γ X hF)

/-- On `Γ \ G`, when `tr(ad_X) = 0`, `d(F • descend η_X) = (L_X F) • descend ν`. -/
theorem mextDerivₗ_fun_smul_descend_curryLeft {m : ℕ} (hd : Module.finrank ℝ E = m + 1)
    (vol₀ : GroupLieAlgebra 𝓘(ℝ, E) G [⋀^Fin (m + 1)]→L[ℝ] ℝ)
    {X : GroupLieAlgebra 𝓘(ℝ, E) G}
    (htr : LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X = 0)
    {F : MulAction.orbitRel.Quotient Γ G → ℝ} (hF : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E) m
        (smoothFunSmul hF (descendLeftInvariantForm Γ
          (TauCeti.isLeftInvariant_leftInvariantForm (vol₀.curryLeftTopological X)))) =
      smoothFunSmul (contMDiff_quotientDirectionalDeriv Γ X hF)
        (descendLeftInvariantForm Γ (TauCeti.isLeftInvariant_leftInvariantForm vol₀)) := by
  apply mpullback_quotientMk_discrete_injective Γ
  rw [← TauCeti.SmoothForm.mextDerivₗ_mpullback]
  let q := Quotient.mk (MulAction.orbitRel Γ G)
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
  have hp {k : ℕ} {H : MulAction.orbitRel.Quotient Γ G → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H)
      (A : GroupLieAlgebra 𝓘(ℝ, E) G [⋀^Fin k]→L[ℝ] ℝ) :
      TauCeti.SmoothForm.mpullback q hq
        (smoothFunSmul hH (descendLeftInvariantForm Γ
          (TauCeti.isLeftInvariant_leftInvariantForm A))) =
        smoothFunSmul (hH.comp hq) (TauCeti.leftInvariantForm A) := by
    have hdA := mpullback_quotientMk_descendLeftInvariantForm Γ
      (TauCeti.isLeftInvariant_leftInvariantForm A)
    ext g v
    rw [TauCeti.SmoothForm.mpullback_apply, smoothFunSmul_apply,
      ContinuousAlternatingMap.smul_apply, smoothFunSmul_apply, ContinuousAlternatingMap.smul_apply]
    exact congrArg (H (q g) • ·)
      ((TauCeti.SmoothForm.mpullback_apply q hq _ g v).symm.trans
        (DFunLike.congr_fun (congrFun (congrArg Subtype.val hdA) g) v))
  rw [hp hF, hp (contMDiff_quotientDirectionalDeriv Γ X hF)]
  ext g v
  have hm := congrFun (mextDeriv_fun_smul_leftInvariantForm_curryLeft hd vol₀ X (hF.comp hq)) g
  rw [TauCeti.mextDerivₗ_apply, hm, htr, mul_zero, sub_zero, smoothFunSmul_apply]
  change _ = (quotientDirectionalDeriv Γ X hF (q g) • (TauCeti.leftInvariantForm vol₀).1 g) v
  rw [quotientDirectionalDeriv_mk]

private def basisDetTopForm {m : ℕ} (hd : Module.finrank ℝ E = m + 1) :
    GroupLieAlgebra 𝓘(ℝ, E) G [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  let bE := Module.finBasisOfFinrankEq ℝ E hd
  show E [⋀^Fin (m + 1)]→L[ℝ] ℝ from
    { bE.det with
      cont := by
        change Continuous (⇑bE.det : (Fin (m + 1) → E) → ℝ)
        rw [show (⇑bE.det : (Fin (m + 1) → E) → ℝ) =
            fun v ↦ (Matrix.of fun i j ↦ bE.coord i (v j)).det from funext bE.det_apply]
        exact Continuous.matrix_det <| continuous_matrix fun i j ↦
          (bE.coord i).continuous_of_finiteDimensional.comp (continuous_apply j) }

private lemma descend_basisDetTopForm_ne_zero {m : ℕ} (hd : Module.finrank ℝ E = m + 1)
    (q : MulAction.orbitRel.Quotient Γ G) :
    (descendLeftInvariantForm Γ
      (TauCeti.isLeftInvariant_leftInvariantForm (basisDetTopForm (G := G) hd))).1 q ≠ 0 := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q; intro h0
  let bE := Module.finBasisOfFinrankEq ℝ E hd
  let bG : Fin (m + 1) → GroupLieAlgebra 𝓘(ℝ, E) G := fun i ↦ bE i
  have hval := descendLeftInvariantForm_apply_mfderiv Γ
    (TauCeti.isLeftInvariant_leftInvariantForm (basisDetTopForm (G := G) hd)) x
    (fun i ↦ mulInvariantVectorField (bG i) x)
  rw [h0, ContinuousAlternatingMap.coe_zero, Pi.zero_apply, TauCeti.leftInvariantForm_apply] at hval
  have hinv : (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (x⁻¹ * ·) x (mulInvariantVectorField (bG i) x)) =
      bG := funext fun i ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField (bG i) x
  rw [hinv] at hval; change 0 = bE.det bE at hval
  rw [bE.det_self] at hval; exact one_ne_zero hval.symm

private def quotientTopOrientation {m : ℕ} (hd : Module.finrank ℝ E = m + 1) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) (Fin (m + 1)) :=
  have _ : T2Space (MulAction.orbitRel.Quotient Γ G) := t2Space_quotient_discrete (E := E) Γ
  TauCeti.Manifold.Orientation.ofTopForm hd
    (descendLeftInvariantForm Γ
      (TauCeti.isLeftInvariant_leftInvariantForm (basisDetTopForm (G := G) hd))).1
    ((descendLeftInvariantForm Γ
      (TauCeti.isLeftInvariant_leftInvariantForm
        (basisDetTopForm (G := G) hd))).isSmoothForm.of_le bot_le)
    (descend_basisDetTopForm_ne_zero Γ hd)

private theorem integralTopForm_fun_smul_pos [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
    {m : ℕ} (hd : Module.finrank ℝ E = m + 1)
    {H : MulAction.orbitRel.Quotient Γ G → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H)
    (hH_pos : ∀ x, 0 < H x) :
    0 < TauCeti.integralTopForm (quotientTopOrientation Γ hd)
      (smoothFunSmul hH (descendLeftInvariantForm Γ
        (TauCeti.isLeftInvariant_leftInvariantForm (basisDetTopForm (G := G) hd)))).1 := by
  have _ : T2Space (MulAction.orbitRel.Quotient Γ G) := t2Space_quotient_discrete (E := E) Γ
  let ν_Q := descendLeftInvariantForm Γ
    (TauCeti.isLeftInvariant_leftInvariantForm (basisDetTopForm (G := G) hd))
  let o := quotientTopOrientation Γ hd
  have hpos_basis (x : MulAction.orbitRel.Quotient Γ G)
      (c : Module.Basis (Fin (m + 1)) ℝ (TangentSpace 𝓘(ℝ, E) x))
      (hc : c.orientation = o.orientationAt x) :
      0 < (smoothFunSmul hH ν_Q).1 x c := by
    rw [smoothFunSmul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    exact mul_pos (hH_pos x)
      ((TauCeti.Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff hd
        (ν_Q.isSmoothForm.of_le bot_le) (descend_basisDetTopForm_ne_zero Γ hd) c).mp hc)
  let q₀ : MulAction.orbitRel.Quotient Γ G := Quotient.mk (MulAction.orbitRel Γ G) 1
  let bE : Module.Basis (Fin (m + 1)) ℝ E := Module.finBasisOfFinrankEq ℝ E hd
  let c₀ : Module.Basis (Fin (m + 1)) ℝ (TangentSpace 𝓘(ℝ, E) q₀) :=
    bE.adjustToOrientation (o.orientationAt q₀)
  exact TauCeti.integralTopForm_pos o ((smoothFunSmul hH ν_Q).isSmoothForm.of_le bot_le)
    (_root_.isClosed_tsupport _).isCompact (fun x c hc ↦ (hpos_basis x c hc).le)
    ⟨q₀, c₀, bE.orientation_adjustToOrientation _,
      hpos_basis q₀ c₀ (bE.orientation_adjustToOrientation _)⟩

/-- **Milnor Unimodularity Theorem**: if a Hausdorff smooth Lie group `G` admits a discrete
subgroup `Γ` with compact quotient `Γ \ G`, then the Lie algebra `GroupLieAlgebra 𝓘(ℝ, E) G` is
unimodular (`tr(ad_X) = 0` for all `X`). -/
theorem isUnimodular_of_compactSpace_quotient
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)] :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, E) G) := ‹Subsingleton E›
    refine ⟨fun x ↦ ?_⟩; rw [Subsingleton.elim x 0, map_zero, map_zero]
  · obtain ⟨m, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdim
    have : T2Space (MulAction.orbitRel.Quotient Γ G) := t2Space_quotient_discrete (E := E) Γ
    let vol₀ := basisDetTopForm (G := G) hd
    let ν_Q := descendLeftInvariantForm Γ (TauCeti.isLeftInvariant_leftInvariantForm vol₀)
    let o := quotientTopOrientation Γ hd
    have hint_pos : 0 < TauCeti.integralTopForm o ν_Q.1 := by
      have h1 := integralTopForm_fun_smul_pos Γ hd (H := fun _ ↦ (1 : ℝ)) contMDiff_const
        (fun _ ↦ one_pos)
      have hone : (smoothFunSmul (f := fun _ ↦ (1 : ℝ)) contMDiff_const ν_Q).1 = ν_Q.1 := by
        funext q; simp [smoothFunSmul_apply]
      rwa [hone] at h1
    refine ⟨fun X ↦ ?_⟩
    let η_Q := descendLeftInvariantForm Γ
      (TauCeti.isLeftInvariant_leftInvariantForm (vol₀.curryLeftTopological X))
    have hdη : TauCeti.mextDerivₗ 𝓘(ℝ, E) m η_Q =
        -(LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X) • ν_Q := by
      apply mpullback_quotientMk_discrete_injective Γ
      rw [mextDerivₗ_descendLeftInvariantForm, mpullback_quotientMk_descendLeftInvariantForm,
        map_smul, mpullback_quotientMk_descendLeftInvariantForm,
        mextDerivₗ_leftInvariantForm_curryLeft hd vol₀ X]
    have hstokes : TauCeti.integralTopForm o (TauCeti.mextDeriv η_Q.1) = 0 :=
      TauCeti.integralTopForm_mextDeriv_eq_zero o (η_Q.isSmoothForm.of_le (by simp))
        (_root_.isClosed_tsupport _).isCompact
    rw [mextDeriv_eq_of_mextDerivₗ_eq hdη,
      show ((-(LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X)) • ν_Q).1 =
        (-(LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) X)) • ν_Q.1 from rfl,
      TauCeti.integralTopForm_smul, neg_mul, neg_eq_zero, mul_eq_zero] at hstokes
    exact hstokes.resolve_right hint_pos.ne'

/-- **Belgun / Enrietti--Fino--Vezzoni Symmetrization**:
if `Γ \ G` is compact, `J_G` is a left-invariant smooth almost complex structure on `G` descending
to `J_Q` on `Γ \ G`, and `Ω_Q` is a closed smooth `2`-form on `Γ \ G` taming `J_Q`, then the Lie
algebra `𝔤 = GroupLieAlgebra 𝓘(ℝ, E) G` admits an alternating Lie `2`-cocycle `Ω₀` taming
`J₀ = J_G 1` (`0 < Ω₀ X (J₀ X)` for every `X ≠ 0`). -/
theorem exists_isLieTwoCocycle_tames_of_compactSpace_quotient
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    {Ω_Q : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G)}
    (hΩ_closed : Ω_Q.IsClosed) (hΩ_tames : Ω_Q.Tames (hJG.descendQuotient Γ)) :
    ∃ Ω₀ : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      Ω₀.IsAlt ∧ Ω₀.IsLieTwoCocycle ∧
        ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, X ≠ 0 → 0 < Ω₀ X (J_G.toEndomorphism 1 X) := by
  have hunimod : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    isUnimodular_of_compactSpace_quotient Γ
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, E) G) := ‹Subsingleton E›
    refine ⟨0, fun _ ↦ rfl, LinearMap.BilinForm.isLieTwoCocycle_iff.mpr fun _ _ _ ↦ by simp,
      fun X hX ↦ absurd (Subsingleton.elim X 0) hX⟩
  · obtain ⟨m, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdim
    let Q := MulAction.orbitRel.Quotient Γ G
    have : T2Space Q := t2Space_quotient_discrete (E := E) Γ
    have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Quotient.mk (MulAction.orbitRel Γ G)) :=
      (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
    let Ω_G : TauCeti.SmoothTwoForm 𝓘(ℝ, E) G :=
      TauCeti.SmoothForm.mpullback (Quotient.mk (MulAction.orbitRel Γ G)) hq Ω_Q
    have hΩG_closed : Ω_G.IsClosed := isClosed_mpullback_of_isClosed hq hΩ_closed
    have hΩG_tames : Ω_G.Tames J_G := (hJG.tames_descendQuotient_iff Γ Ω_Q).mp hΩ_tames
    let f (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) : ℝ :=
      Ω_G.eval₂ g (mulInvariantVectorField X g) (mulInvariantVectorField Y g)
    have hf_smooth (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f X Y) :=
      fun g₀ ↦ (contMDiffAt_totalSpace_iff.mp ((Ω_G.contMDiff_eval₂ (b := id)
        (contMDiff_mulInvariantVectorField_infty X)
        (contMDiff_mulInvariantVectorField_infty Y)) g₀)).2
    have hf_inv (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) (γ : Γ) (g : G) :
        f X Y ((γ : G) * g) = f X Y g := by
      let _ := isTopologicalGroup_of_lieGroup (E := E) (G := G)
      have _ := continuousConstSMul_subgroup Γ
      have _ := properlyDiscontinuousSMul_of_isTopologicalGroup Γ
      have _ := locallyCompactSpace_of_chartedSpace (E := E) (M := G)
      have hqγ : Quotient.mk (MulAction.orbitRel Γ G) ((γ : G) * g) =
          Quotient.mk (MulAction.orbitRel Γ G) g := Quotient.sound ⟨γ, rfl⟩
      have hmfd (Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) (γ • g)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (γ • · : G → G) g (mulInvariantVectorField Z g)) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g
            (mulInvariantVectorField Z g) :=
        TauCeti.mfderiv_quotientMk_smul_apply (I := 𝓘(ℝ, E)) (n := ∞) (G := Γ) (g := γ) (by simp)
          ((hq (γ • g)).mdifferentiableAt (by simp)) (mulInvariantVectorField Z g)
      dsimp only [f, Ω_G]
      rw [TauCeti.SmoothForm.eval₂_mpullback, TauCeti.SmoothForm.eval₂_mpullback,
        ← mfderiv_mul_left_mulInvariantVectorField, ← mfderiv_mul_left_mulInvariantVectorField]
      have hcast : ∀ (y : Q), y = Quotient.mk (MulAction.orbitRel Γ G) g →
          ∀ (u₁ v₁ : TangentSpace 𝓘(ℝ, E) y)
            (u₂ v₂ : TangentSpace 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G) g)),
          (show E from u₁) = (show E from u₂) → (show E from v₁) = (show E from v₂) →
          Ω_Q.eval₂ y u₁ v₁ = Ω_Q.eval₂ (Quotient.mk (MulAction.orbitRel Γ G) g) u₂ v₂ := by
        rintro _ rfl _ _ _ _ rfl rfl; rfl
      exact hcast _ hqγ _ _ _ _ (hmfd X) (hmfd Y)
    let F (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) : Q → ℝ := descendSmoothFunction Γ (f X Y) (hf_inv X Y)
    have hF_smooth (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (F X Y) :=
      contMDiff_descendSmoothFunction Γ (hf_smooth X Y) (hf_inv X Y)
    have hF_mk (X Y : GroupLieAlgebra 𝓘(ℝ, E) G) (g : G) :
        F X Y (Quotient.mk (MulAction.orbitRel Γ G) g) = f X Y g := rfl
    let vol₀ := basisDetTopForm (G := G) hd
    let ν_Q := descendLeftInvariantForm Γ (TauCeti.isLeftInvariant_leftInvariantForm vol₀)
    let o := quotientTopOrientation Γ hd
    let bE : Module.Basis (Fin (m + 1)) ℝ E := Module.finBasisOfFinrankEq ℝ E hd
    have hint_form {H : Q → ℝ} (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ H) :
        TauCeti.IntegrableTopForm (smoothFunSmul hH ν_Q).1 :=
      ((smoothFunSmul hH ν_Q).isSmoothForm.of_le bot_le).integrableTopForm
        (_root_.isClosed_tsupport _).isCompact bE
    let Ω₀ : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
      LinearMap.mk₂ ℝ (fun X Y ↦ TauCeti.integralTopForm o (smoothFunSmul (hF_smooth X Y) ν_Q).1)
        (fun X₁ X₂ Y ↦ by
          have heq : (smoothFunSmul (hF_smooth (X₁ + X₂) Y) ν_Q).1 =
              (smoothFunSmul (hF_smooth X₁ Y) ν_Q).1 + (smoothFunSmul (hF_smooth X₂ Y) ν_Q).1 := by
            funext x; obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
            rw [Pi.add_apply, smoothFunSmul_apply, smoothFunSmul_apply, smoothFunSmul_apply,
              hF_mk, hF_mk, hF_mk]; dsimp only [f]
            rw [mulInvariantVectorField_map_add, TauCeti.SmoothBundleForm.eval₂_add_left, add_smul]
          rw [heq, TauCeti.integralTopForm_add_of_integrable o (hint_form _) (hint_form _)])
        (fun r X Y ↦ by
          have heq : (smoothFunSmul (hF_smooth (r • X) Y) ν_Q).1 =
              r • (smoothFunSmul (hF_smooth X Y) ν_Q).1 := by
            funext x; obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
            rw [Pi.smul_apply, smoothFunSmul_apply, smoothFunSmul_apply, hF_mk, hF_mk]
            dsimp only [f]
            rw [mulInvariantVectorField_map_smul, TauCeti.SmoothBundleForm.eval₂_smul_left,
              smul_eq_mul, mul_smul]
          rw [heq, TauCeti.integralTopForm_smul, smul_eq_mul])
        (fun X Y₁ Y₂ ↦ by
          have heq : (smoothFunSmul (hF_smooth X (Y₁ + Y₂)) ν_Q).1 =
              (smoothFunSmul (hF_smooth X Y₁) ν_Q).1 + (smoothFunSmul (hF_smooth X Y₂) ν_Q).1 := by
            funext x; obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
            rw [Pi.add_apply, smoothFunSmul_apply, smoothFunSmul_apply, smoothFunSmul_apply,
              hF_mk, hF_mk, hF_mk]; dsimp only [f]
            rw [mulInvariantVectorField_map_add, TauCeti.SmoothBundleForm.eval₂_add_right, add_smul]
          rw [heq, TauCeti.integralTopForm_add_of_integrable o (hint_form _) (hint_form _)])
        (fun r X Y ↦ by
          have heq : (smoothFunSmul (hF_smooth X (r • Y)) ν_Q).1 =
              r • (smoothFunSmul (hF_smooth X Y) ν_Q).1 := by
            funext x; obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
            rw [Pi.smul_apply, smoothFunSmul_apply, smoothFunSmul_apply, hF_mk, hF_mk]
            dsimp only [f]
            rw [mulInvariantVectorField_map_smul, TauCeti.SmoothBundleForm.eval₂_smul_right,
              smul_eq_mul, mul_smul]
          rw [heq, TauCeti.integralTopForm_smul, smul_eq_mul])
    refine ⟨Ω₀, ?_, ?_, ?_⟩
    · intro X
      have h0 : (smoothFunSmul (hF_smooth X X) ν_Q).1 = 0 := by
        funext x; obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
        rw [smoothFunSmul_apply, hF_mk]; dsimp only [f]
        rw [TauCeti.SmoothBundleForm.eval₂_self, zero_smul, Pi.zero_apply]
      change TauCeti.integralTopForm o (smoothFunSmul (hF_smooth X X) ν_Q).1 = 0
      rw [h0, TauCeti.integralTopForm_zero]
    · rw [LinearMap.BilinForm.isLieTwoCocycle_iff]; intro X Y Z
      have htr (W : GroupLieAlgebra 𝓘(ℝ, E) G) :
          LieAlgebra.traceAd ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) W = 0 :=
        LieAlgebra.trace_ad_eq_zero ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) W
      have hexact (W A B : GroupLieAlgebra 𝓘(ℝ, E) G) :
          TauCeti.integralTopForm o
            (smoothFunSmul (contMDiff_quotientDirectionalDeriv Γ W (hF_smooth A B)) ν_Q).1 = 0 := by
        rw [← mextDeriv_eq_of_mextDerivₗ_eq
          (mextDerivₗ_fun_smul_descend_curryLeft Γ hd vol₀ (htr W) (hF_smooth A B))]
        exact TauCeti.integralTopForm_mextDeriv_eq_zero o
          ((smoothFunSmul (hF_smooth A B) _).isSmoothForm.of_le (by simp))
          (_root_.isClosed_tsupport _).isCompact
      have hcyc_pt (x : Q) :
          F ⁅X, Y⁆ Z x + F ⁅Y, Z⁆ X x + F ⁅Z, X⁆ Y x =
            quotientDirectionalDeriv Γ X (hF_smooth Y Z) x -
              quotientDirectionalDeriv Γ Y (hF_smooth X Z) x +
              quotientDirectionalDeriv Γ Z (hF_smooth X Y) x := by
        obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
        rw [hF_mk, hF_mk, hF_mk, quotientDirectionalDeriv_mk, quotientDirectionalDeriv_mk,
          quotientDirectionalDeriv_mk]
        have hcomp (A B : GroupLieAlgebra 𝓘(ℝ, E) G) :
            F A B ∘ Quotient.mk (MulAction.orbitRel Γ G) = f A B := funext (hF_mk A B)
        rw [hcomp Y Z, hcomp X Z, hcomp X Y]
        have hdΩ : TauCeti.mextDeriv Ω_G.1 g
            ![mulInvariantVectorField X g, mulInvariantVectorField Y g,
              mulInvariantVectorField Z g] = 0 := by
          rw [(TauCeti.SmoothForm.isClosed_def Ω_G).mp hΩG_closed]; rfl
        rw [TauCeti.mextDeriv_apply_two (Ω_G.mdifferentiableAt g)
          ((contMDiff_mulInvariantVectorField_infty X).mdifferentiable (by simp) g)
          ((contMDiff_mulInvariantVectorField_infty Y).mdifferentiable (by simp) g)
          ((contMDiff_mulInvariantVectorField_infty Z).mdifferentiable (by simp) g),
          mlieBracket_mulInvariant, mlieBracket_mulInvariant, mlieBracket_mulInvariant] at hdΩ
        simp only [← TauCeti.SmoothBundleForm.eval₂_apply] at hdΩ
        have hskew : Ω_G.eval₂ g (mulInvariantVectorField ⁅X, Z⁆ g) (mulInvariantVectorField Y g) =
            -f ⁅Z, X⁆ Y g := by
          rw [← lie_skew X Z, mulInvariantVectorField_map_neg,
            TauCeti.SmoothBundleForm.eval₂_neg_left]
        rw [hskew] at hdΩ
        change mvfderiv 𝓘(ℝ, E) (f Y Z) g (mulInvariantVectorField X g) -
          mvfderiv 𝓘(ℝ, E) (f X Z) g (mulInvariantVectorField Y g) +
          mvfderiv 𝓘(ℝ, E) (f X Y) g (mulInvariantVectorField Z g) -
          f ⁅X, Y⁆ Z g + -f ⁅Z, X⁆ Y g - f ⁅Y, Z⁆ X g = 0 at hdΩ
        linarith
      let ψ₁ := (smoothFunSmul (contMDiff_quotientDirectionalDeriv Γ X (hF_smooth Y Z)) ν_Q).1
      let ψ₂ := (-1 : ℝ) •
        (smoothFunSmul (contMDiff_quotientDirectionalDeriv Γ Y (hF_smooth X Z)) ν_Q).1
      let ψ₃ := (smoothFunSmul (contMDiff_quotientDirectionalDeriv Γ Z (hF_smooth X Y)) ν_Q).1
      have hsum_eq : (smoothFunSmul (hF_smooth ⁅X, Y⁆ Z) ν_Q).1 +
          (smoothFunSmul (hF_smooth ⁅Y, Z⁆ X) ν_Q).1 +
          (smoothFunSmul (hF_smooth ⁅Z, X⁆ Y) ν_Q).1 = ψ₁ + ψ₂ + ψ₃ := by
        funext x; simp only [Pi.add_apply, Pi.smul_apply, smoothFunSmul_apply, ψ₁, ψ₂, ψ₃]
        rw [← add_smul, ← add_smul, hcyc_pt x]; module
      have hi1 := hint_form (contMDiff_quotientDirectionalDeriv Γ X (hF_smooth Y Z))
      have hi2 : TauCeti.IntegrableTopForm ψ₂ := by
        have hneg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
            (fun x ↦ (-1 : ℝ) * quotientDirectionalDeriv Γ Y (hF_smooth X Z) x) :=
          (contMDiff_const (c := (-1 : ℝ))).mul
            (contMDiff_quotientDirectionalDeriv Γ Y (hF_smooth X Z))
        have heq2 : ψ₂ = (smoothFunSmul hneg ν_Q).1 := by
          funext x; simp [ψ₂, smoothFunSmul_apply]
        rw [heq2]; exact hint_form hneg
      have hi3 := hint_form (contMDiff_quotientDirectionalDeriv Γ Z (hF_smooth X Y))
      change TauCeti.integralTopForm o (smoothFunSmul (hF_smooth ⁅X, Y⁆ Z) ν_Q).1 +
        TauCeti.integralTopForm o (smoothFunSmul (hF_smooth ⁅Y, Z⁆ X) ν_Q).1 +
        TauCeti.integralTopForm o (smoothFunSmul (hF_smooth ⁅Z, X⁆ Y) ν_Q).1 = 0
      rw [← TauCeti.integralTopForm_add_of_integrable o (hint_form _) (hint_form _),
        ← TauCeti.integralTopForm_add_of_integrable o
          ((hint_form _).add (hint_form _)) (hint_form _),
        hsum_eq, TauCeti.integralTopForm_add_of_integrable o (hi1.add hi2) hi3,
        TauCeti.integralTopForm_add_of_integrable o hi1 hi2,
        TauCeti.integralTopForm_smul, hexact X Y Z, hexact Y X Z, hexact Z X Y]
      ring
    · intro X hX
      refine integralTopForm_fun_smul_pos Γ hd (hF_smooth X (J_G.toEndomorphism 1 X)) fun x ↦ ?_
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective x
      rw [hF_mk]; dsimp only [f]; rw [← hJG.apply_mulInvariantVectorField]
      refine TauCeti.SmoothTwoForm.tames_iff.mp hΩG_tames g (mulInvariantVectorField X g) ?_
      intro h0; apply hX
      have hinv := TauCeti.mfderiv_inv_mul_mulInvariantVectorField X g
      rw [h0, map_zero] at hinv; exact hinv.symm

end CompactQuotient

end UnimodularAndSymmetrization

/-! ### 2. Complex-Manifold Quotient Bridge and Left-Invariant Kähler Descent -/

section LieComplexQuotientBridge

/-- Fundamental alternating bilinear form `ω₀(X, Y) = b(J₀ X, Y)` associated to a bilinear form
`b` and an endomorphism `J₀`. -/
def hermitianFundamentalBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J₀ : Module.End ℝ V) (b : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  b.compl₁₂ J₀ LinearMap.id

theorem hermitianFundamentalBilin_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J₀ : Module.End ℝ V) (b : LinearMap.BilinForm ℝ V) :
    hermitianFundamentalBilin J₀ b = b.compl₁₂ J₀ LinearMap.id := rfl

@[simp, grind =]
theorem hermitianFundamentalBilin_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (J₀ : Module.End ℝ V) (b : LinearMap.BilinForm ℝ V) (X Y : V) :
    hermitianFundamentalBilin J₀ b X Y = b (J₀ X) Y := rfl

theorem isAlt_hermitianFundamentalBilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    {J₀ : Module.End ℝ V} (hJ₀ : ∀ X, J₀ (J₀ X) = -X)
    {b : LinearMap.BilinForm ℝ V} (hb_symm : b.IsSymm)
    (hb_J : ∀ X Y, b (J₀ X) (J₀ Y) = b X Y) :
    (hermitianFundamentalBilin J₀ b).IsAlt := by
  intro X
  have h1 : b (J₀ X) X = -b X (J₀ X) := by
    have h := hb_J (J₀ X) X; rw [hJ₀ X, map_neg, LinearMap.neg_apply] at h; exact h.symm
  have h2 : b (J₀ X) X = b X (J₀ X) := hb_symm.eq (J₀ X) X
  simp only [hermitianFundamentalBilin_apply]; linarith

section GeneralDiffeomorph

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
  {Eℂ M : Type*} [NormedAddCommGroup Eℂ] [NormedSpace ℂ Eℂ] [FiniteDimensional ℂ Eℂ]
  [TopologicalSpace M] [ChartedSpace Eℂ M] [IsManifold 𝓘(ℂ, Eℂ) ∞ M] [CompactSpace M] [T2Space M]
  (φ : M ≃ₘ⟮𝓘(ℝ, Eℂ), 𝓘(ℝ, E)⟯ MulAction.orbitRel.Quotient Γ G)

local instance instFiniteDimensionalRealModel : FiniteDimensional ℝ Eℂ := .trans ℝ ℂ Eℂ

omit [CompactSpace M] [T2Space M] in
private theorem descendQuotient_eq_pullback_symm
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v)) :
    (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).pullback φ.symm =
      hJG.descendQuotient Γ := by
  rw [hJG.eq_descendQuotient_iff Γ]
  intro g v
  let q : G → MulAction.orbitRel.Quotient Γ G := Quotient.mk (MulAction.orbitRel Γ G)
  have hq_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q g :=
    ((isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff g).mdifferentiableAt (by simp)
  apply (φ.symm.isInvertible_mfderiv (n := ∞) (x := q g) (by simp)).injective
  rw [TauCeti.SmoothAlmostComplexStructure.mfderiv_pullback_apply]
  have hcomp := mfderiv_comp g ((φ.symm.contMDiff (q g)).mdifferentiableAt (by simp)) hq_diff
  have h1 := DFunLike.congr_fun hcomp v
  have h2 := DFunLike.congr_fun hcomp (J_G g v)
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  exact h1.symm ▸ h2.symm ▸ (hπJ g v).symm

private theorem nijenhuis_eq_zero_of_isLocalDiffeomorph_descend
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hJQ : (hJG.descendQuotient Γ).nijenhuis = 0) : J_G.nijenhuis = 0 := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) G := IsManifold.of_le (n := ∞) (by simp)
  let Q := MulAction.orbitRel.Quotient Γ G
  have _ : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) Q := IsManifold.of_le (n := ∞) (by simp)
  let q : G → Q := Quotient.mk (MulAction.orbitRel Γ G)
  let J_Q := hJG.descendQuotient Γ
  have hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := isLocalDiffeomorph_quotientMk_discrete Γ
  ext x v w
  have hinv := (hq x).isInvertible_mfderiv (by simp)
  apply hinv.injective
  let V' : Π z : Q, TangentSpace 𝓘(ℝ, E) z := extend E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x v)
  let W' : Π z : Q, TangentSpace 𝓘(ℝ, E) z := extend E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x w)
  have hV'c : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun z : Q ↦ (V' z : TangentBundle 𝓘(ℝ, E) Q)) (q x) := contMDiffAt_extend 𝓘(ℝ, E) E _
  have hW'c : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).tangent) ∞
      (fun z : Q ↦ (W' z : TangentBundle 𝓘(ℝ, E) Q)) (q x) := contMDiffAt_extend 𝓘(ℝ, E) E _
  have hV' := hV'c.mdifferentiableAt (by simp)
  have hW' := hW'c.mdifferentiableAt (by simp)
  let V := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q V'
  let W := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q W'
  have hV := (hV'c.mpullback_vectorField_preimage (hq.contMDiff x) hinv le_rfl).mdifferentiableAt
    (by simp)
  have hW := (hW'c.mpullback_vectorField_preimage (hq.contMDiff x) hinv le_rfl).mdifferentiableAt
    (by simp)
  have hVx : V x = v := by
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x).inverse (extend E _ (q x)) = v
    rw [extend_apply_self, hinv.inverse_apply_self]
  have hWx : W x = w := by
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q x).inverse (extend E _ (q x)) = w
    rw [extend_apply_self, hinv.inverse_apply_self]
  have hJGq (y : G) (u : TangentSpace 𝓘(ℝ, E) y) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y (J_G y u) = J_Q (q y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y u) :=
    (hJG.descendQuotient_apply_mfderiv Γ y u).symm
  have hJpull {U' : Π z : Q, TangentSpace 𝓘(ℝ, E) z} :
      (fun y ↦ J_G y (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q U' y)) =
        VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) q (fun z ↦ J_Q z (U' z)) := funext fun y ↦ by
    have hinvy := (hq y).isInvertible_mfderiv (by simp)
    apply hinvy.injective
    rw [hJGq y, VectorField.mpullback_apply, VectorField.mpullback_apply,
      hinvy.self_apply_inverse, hinvy.self_apply_inverse]
  have hN1 := J_G.nijenhuis_apply hV hW
  have hN2 := J_Q.nijenhuis_apply hV' hW'
  simp only [Pi.zero_apply, zero_apply, map_zero]
  rw [← hVx, ← hWx, hN1, hJpull, hJpull,
    ← VectorField.mpullback_mlieBracket (J_Q.mdifferentiableAt_apply hV')
      (J_Q.mdifferentiableAt_apply hW') (hq.contMDiff x) (n := ∞) (by simp),
    ← VectorField.mpullback_mlieBracket hV' hW' (hq.contMDiff x) (n := ∞) (by simp),
    ← VectorField.mpullback_mlieBracket (J_Q.mdifferentiableAt_apply hV') hW'
      (hq.contMDiff x) (n := ∞) (by simp),
    ← VectorField.mpullback_mlieBracket hV' (J_Q.mdifferentiableAt_apply hW')
      (hq.contMDiff x) (n := ∞) (by simp)]
  simp only [map_sub, hJGq x, VectorField.mpullback_apply, hinv.self_apply_inverse]
  rw [← hN2, hJQ]; simp only [Pi.zero_apply, zero_apply]

omit [T2Space M] in
/-- **Unimodularity and Lie-algebra integrability of a compact Lie-complex quotient**:
if a compact complex manifold `M` is diffeomorphic via `φ` to `Γ \ G` and its complex structure
lifts along `φ.symm ∘ Quotient.mk` to a left-invariant almost complex structure `J_G` on `G`,
then `𝔤 = GroupLieAlgebra 𝓘(ℝ, E) G` is unimodular and `J₀ = J_G 1` is an integrable complex
structure on `𝔤`. -/
theorem lieComplexQuotient_unimodular_and_isComplexLieStructure
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v)) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) ∧
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
        (J_G.toEndomorphism 1).toLinearMap := by
  have hsurj : Function.Surjective φ := fun q ↦ ⟨φ.symm q, φ.apply_symm_apply q⟩
  have : CompactSpace (MulAction.orbitRel.Quotient Γ G) :=
    ⟨hsurj.range_eq ▸ isCompact_range φ.continuous⟩
  refine ⟨isUnimodular_of_compactSpace_quotient Γ, ?_⟩
  rw [← hJG.nijenhuis_eq_zero_iff_isComplexLieStructure]
  refine nijenhuis_eq_zero_of_isLocalDiffeomorph_descend Γ hJG ?_
  rw [← descendQuotient_eq_pullback_symm Γ φ hJG hπJ]
  exact TauCeti.SmoothAlmostComplexStructure.nijenhuis_pullback_eq_zero φ.symm
    TauCeti.SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold

omit [T2Space M] in
/-- **Hermitian-symplectic symmetrization on a compact Lie-complex quotient**:
if `M ≃ₘ Γ \ G` admits a closed `2`-form `Ω_M` taming `ofComplexManifold Eℂ M`, then `𝔤` admits an
alternating Lie `2`-cocycle `Ω₀` taming `J₀ = J_G 1`. -/
theorem exists_isLieTwoCocycle_tames_of_lieComplexQuotient
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v))
    {Ω_M : TauCeti.SmoothTwoForm 𝓘(ℝ, Eℂ) M} (hΩ_closed : Ω_M.IsClosed)
    (hΩ_tames : Ω_M.Tames (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M)) :
    ∃ Ω₀ : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      Ω₀.IsAlt ∧ Ω₀.IsLieTwoCocycle ∧
        ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, X ≠ 0 → 0 < Ω₀ X (J_G.toEndomorphism 1 X) := by
  have hsurj : Function.Surjective φ := fun q ↦ ⟨φ.symm q, φ.apply_symm_apply q⟩
  have : CompactSpace (MulAction.orbitRel.Quotient Γ G) :=
    ⟨hsurj.range_eq ▸ isCompact_range φ.continuous⟩
  let Ω_Q : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) :=
    TauCeti.SmoothForm.mpullback φ.symm φ.symm.contMDiff Ω_M
  have hΩQ_tames : Ω_Q.Tames (hJG.descendQuotient Γ) := by
    rw [← descendQuotient_eq_pullback_symm Γ φ hJG hπJ]; exact hΩ_tames.pullback φ.symm
  exact exists_isLieTwoCocycle_tames_of_compactSpace_quotient Γ hJG
    (isClosed_mpullback_of_isClosed φ.symm.contMDiff hΩ_closed) hΩQ_tames

omit [CompactSpace M] [T2Space M] in
/-- **Left-Invariant Kähler Descent**:
given any `J₀`-Hermitian inner product `b` on `𝔤 = GroupLieAlgebra 𝓘(ℝ, E) G` whose fundamental
bilinear form `ω₀(X, Y) = b(J₀ X, Y)` is a Lie `2`-cocycle, `leftInvariantTwoForm ω₀` descends
along `proj = φ.symm ∘ Quotient.mk` to a Kähler form `ω_M` on `M` whose associated Hermitian
Riemannian metric pulls back along `proj` to `TauCeti.leftInvariantMetric` on `G`. -/
theorem kahler_descent_of_isHermitian_isLieTwoCocycle
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g
          (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
          (φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ)
            (fun x ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) x)) g v))
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hb_symm : b.IsSymm)
    (hb_pos : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, X ≠ 0 → 0 < b X X)
    (hb_J : ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
      b (J_G.toEndomorphism 1 X) (J_G.toEndomorphism 1 Y) = b X Y)
    (hω₀_cocycle :
      (hermitianFundamentalBilin (J_G.toEndomorphism 1).toLinearMap b).IsLieTwoCocycle) :
    let proj : G → M := fun g ↦ φ.symm (Quotient.mk (MulAction.orbitRel Γ G) g)
    let hproj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) ∞ proj :=
      φ.symm.contMDiff.comp (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
    let hproj' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (∞ + 1) proj := by simpa using hproj
    let b_cont : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ :=
      LinearMap.toContinuousBilinearMap (show LinearMap.BilinForm ℝ E from b)
    ∃ (ω_M : TauCeti.SmoothTwoForm 𝓘(ℝ, Eℂ) M) (hωM : ω_M.IsKahler Eℂ)
      (hproj_inj : ∀ g : G, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) proj g)),
      TauCeti.SmoothForm.mpullback proj hproj ω_M =
        TauCeti.leftInvariantTwoForm
          (hermitianFundamentalBilin (J_G.toEndomorphism 1).toLinearMap b)
          (isAlt_hermitianFundamentalBilin (J_G.apply_apply 1) hb_symm hb_J) ∧
      hωM.isHermitian.toContMDiffRiemannianMetric.pullback proj hproj' hproj_inj =
        TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp) b_cont
          (fun X Y ↦ hb_symm.eq X Y) hb_pos := by
  let J₀ := (J_G.toEndomorphism 1).toLinearMap
  let ω₀ := hermitianFundamentalBilin J₀ b
  have hω₀_alt : ω₀.IsAlt := isAlt_hermitianFundamentalBilin (J_G.apply_apply 1) hb_symm hb_J
  let ω_G := TauCeti.leftInvariantTwoForm ω₀ hω₀_alt
  have hωG_left : ω_G.IsLeftInvariant := TauCeti.isLeftInvariant_leftInvariantTwoForm ω₀ hω₀_alt
  have hωG_closed : ω_G.IsClosed := by
    rw [hωG_left.isClosed_iff_isLieTwoCocycle, TauCeti.leftInvariantTwoForm_bilinFormAt_one]
    exact hω₀_cocycle
  have hωG_compat : ω_G.Compatible J_G := by
    refine ⟨TauCeti.SmoothTwoForm.invariant_iff.mpr fun g u v ↦ ?_,
      TauCeti.SmoothTwoForm.tames_iff.mpr fun g v hv ↦ ?_⟩
    · obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq u
      obtain ⟨Y, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
      rw [hJG.apply_mulInvariantVectorField, hJG.apply_mulInvariantVectorField,
        TauCeti.leftInvariantTwoForm_mulInvariantVectorField,
        TauCeti.leftInvariantTwoForm_mulInvariantVectorField]
      exact hb_J (J₀ X) Y
    · obtain ⟨X, rfl⟩ := TauCeti.exists_mulInvariantVectorField_eq v
      rw [hJG.apply_mulInvariantVectorField, TauCeti.leftInvariantTwoForm_mulInvariantVectorField]
      simp only [ω₀, hermitianFundamentalBilin_apply]
      change 0 < b (J_G.toEndomorphism 1 X) (J_G.toEndomorphism 1 X)
      rw [hb_J X X]
      refine hb_pos X fun hX0 ↦ hv ?_
      rw [hX0]; exact congrFun mulInvariantVectorField_zero g
  let ω_Q : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) :=
    descendLeftInvariantForm Γ hωG_left
  have hωQ_closed : ω_Q.IsClosed :=
    (isClosed_descendLeftInvariantForm_iff Γ hωG_left).mpr hωG_closed
  have hωQ_compat : ω_Q.Compatible (hJG.descendQuotient Γ) := by
    rw [hJG.compatible_descendQuotient_iff Γ ω_Q, mpullback_quotientMk_descendLeftInvariantForm]
    exact hωG_compat
  let ω_M : TauCeti.SmoothTwoForm 𝓘(ℝ, Eℂ) M :=
    TauCeti.SmoothForm.mpullback φ φ.contMDiff ω_Q
  have hJM_eq : TauCeti.SmoothAlmostComplexStructure.ofComplexManifold Eℂ M =
      (hJG.descendQuotient Γ).pullback φ := by
    rw [← descendQuotient_eq_pullback_symm Γ φ hJG hπJ,
      ← TauCeti.SmoothAlmostComplexStructure.pullback_trans,
      φ.self_trans_symm, TauCeti.SmoothAlmostComplexStructure.pullback_refl]
  have hωM_kahler : ω_M.IsKahler Eℂ :=
    TauCeti.SmoothTwoForm.isKahler_iff.mpr
      ⟨isClosed_mpullback_of_isClosed φ.contMDiff hωQ_closed, hJM_eq ▸ hωQ_compat.pullback φ⟩
  let q : G → MulAction.orbitRel.Quotient Γ G := Quotient.mk (MulAction.orbitRel Γ G)
  let proj : G → M := fun g ↦ φ.symm (q g)
  have hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
  have hproj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) ∞ proj := φ.symm.contMDiff.comp hq
  have hproj' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (∞ + 1) proj := by simpa using hproj
  have hproj_inj : ∀ g : G, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) proj g) := fun g ↦ by
    change Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) (φ.symm ∘ q) g)
    rw [mfderiv_comp g ((φ.symm.contMDiff (q g)).mdifferentiableAt (by simp))
      ((hq g).mdifferentiableAt (by simp))]
    exact (φ.symm.isInvertible_mfderiv (n := ∞) (x := q g) (by simp)).injective.comp
      (((isLocalDiffeomorph_quotientMk_discrete Γ) g).isInvertible_mfderiv (by simp)).injective
  have hpull_ω : TauCeti.SmoothForm.mpullback proj hproj ω_M = ω_G := by
    ext g v
    rw [TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.mpullback_apply]
    have hcomp_φ : ∀ x : G, (φ ∘ proj) x = q x := fun x ↦ φ.apply_symm_apply (q x)
    have hmfd_φ : ∀ i, mfderiv 𝓘(ℝ, Eℂ) 𝓘(ℝ, E) φ (proj g) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) proj g (v i)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ proj) g (v i) := fun i ↦ by
      rw [mfderiv_comp g ((φ.contMDiff (proj g)).mdifferentiableAt (by simp))
        ((hproj g).mdifferentiableAt (by simp))]
      rfl
    have hcast : ∀ (f₁ : G → MulAction.orbitRel.Quotient Γ G), f₁ = q →
        ω_Q.1 (f₁ g) (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f₁ g (v i)) =
          ω_Q.1 (q g) (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q g (v i)) := by
      rintro _ rfl; rfl
    have heq_lhs : ω_Q.1 (φ (proj g))
        (fun i ↦ mfderiv 𝓘(ℝ, Eℂ) 𝓘(ℝ, E) φ (proj g) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Eℂ) proj g (v i))) =
        ω_Q.1 ((φ ∘ proj) g) (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ proj) g (v i)) :=
      congrArg (ω_Q.1 (φ (proj g))) (funext hmfd_φ)
    rw [heq_lhs, hcast (φ ∘ proj) (funext hcomp_φ)]
    exact descendLeftInvariantForm_apply_mfderiv Γ hωG_left g v
  refine ⟨ω_M, hωM_kahler, hproj_inj, hpull_ω, ?_⟩
  refine TauCeti.eq_leftInvariantMetric (by simp) _ _ _ _ fun g X Y ↦ ?_
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner _ proj hproj' hproj_inj,
    TauCeti.SmoothTwoForm.IsHermitian.toContMDiffRiemannianMetric_inner, ← hπJ g]
  have hev := TauCeti.SmoothForm.eval₂_mpullback proj hproj ω_M g (mulInvariantVectorField X g)
    (J_G g (mulInvariantVectorField Y g))
  rw [hpull_ω] at hev
  rw [← hev, hJG.apply_mulInvariantVectorField,
    TauCeti.leftInvariantTwoForm_mulInvariantVectorField]
  exact hb_J X Y

end GeneralDiffeomorph

section QuotientRefl

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  (Γ : Subgroup G) [DiscreteTopology Γ]

local instance instFiniteDimensionalRealOfComplex : FiniteDimensional ℝ E := .trans ℝ ℂ E

/-- Direct specialization of `lieComplexQuotient_unimodular_and_isComplexLieStructure` when
`Γ \ G` itself carries a complex manifold structure (`φ = Diffeomorph.refl`). -/
theorem quotient_unimodular_and_isComplexLieStructure
    [IsManifold 𝓘(ℂ, E) ∞ (MulAction.orbitRel.Quotient Γ G)]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
          (MulAction.orbitRel.Quotient Γ G) (Quotient.mk (MulAction.orbitRel Γ G) g)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g v)) :
    LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) ∧
      LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
        (J_G.toEndomorphism 1).toLinearMap :=
  lieComplexQuotient_unimodular_and_isComplexLieStructure Γ
    (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞) hJG hπJ

/-- Direct specialization of `exists_isLieTwoCocycle_tames_of_lieComplexQuotient` on `Γ \ G`
(`φ = Diffeomorph.refl`). -/
theorem exists_isLieTwoCocycle_tames_of_quotient_complexManifold
    [IsManifold 𝓘(ℂ, E) ∞ (MulAction.orbitRel.Quotient Γ G)]
    [CompactSpace (MulAction.orbitRel.Quotient Γ G)]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
          (MulAction.orbitRel.Quotient Γ G) (Quotient.mk (MulAction.orbitRel Γ G) g)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g v))
    {Ω_Q : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G)}
    (hΩ_closed : Ω_Q.IsClosed)
    (hΩ_tames : Ω_Q.Tames
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
        (MulAction.orbitRel.Quotient Γ G))) :
    ∃ Ω₀ : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G),
      Ω₀.IsAlt ∧ Ω₀.IsLieTwoCocycle ∧
        ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, X ≠ 0 → 0 < Ω₀ X (J_G.toEndomorphism 1 X) :=
  exists_isLieTwoCocycle_tames_of_lieComplexQuotient Γ
    (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞) hJG hπJ hΩ_closed hΩ_tames

/-- Direct specialization of `kahler_descent_of_isHermitian_isLieTwoCocycle` on `Γ \ G`
(`φ = Diffeomorph.refl`). -/
theorem kahler_descent_of_quotient_complexManifold
    [IsManifold 𝓘(ℂ, E) ∞ (MulAction.orbitRel.Quotient Γ G)]
    {J_G : TauCeti.SmoothAlmostComplexStructure 𝓘(ℝ, E) G}
    (hJG : IsLeftInvariantAlmostComplex J_G)
    (hπJ : ∀ (g : G) (v : TangentSpace 𝓘(ℝ, E) g),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g (J_G g v) =
        TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E
          (MulAction.orbitRel.Quotient Γ G) (Quotient.mk (MulAction.orbitRel Γ G) g)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Quotient.mk (MulAction.orbitRel Γ G)) g v))
    (b : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hb_symm : b.IsSymm)
    (hb_pos : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, X ≠ 0 → 0 < b X X)
    (hb_J : ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
      b (J_G.toEndomorphism 1 X) (J_G.toEndomorphism 1 Y) = b X Y)
    (hω₀_cocycle :
      (hermitianFundamentalBilin (J_G.toEndomorphism 1).toLinearMap b).IsLieTwoCocycle) :
    let q : G → MulAction.orbitRel.Quotient Γ G := Quotient.mk (MulAction.orbitRel Γ G)
    let hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := (isLocalDiffeomorph_quotientMk_discrete Γ).contMDiff
    let hq' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) (∞ + 1) q := by simpa using hq
    let b_cont : TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →L[ℝ] ℝ :=
      LinearMap.toContinuousBilinearMap (show LinearMap.BilinForm ℝ E from b)
    ∃ (ω_Q : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G))
      (hωQ : ω_Q.IsKahler E)
      (hq_inj : ∀ g : G, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q g)),
      TauCeti.SmoothForm.mpullback q hq ω_Q =
        TauCeti.leftInvariantTwoForm
          (hermitianFundamentalBilin (J_G.toEndomorphism 1).toLinearMap b)
          (isAlt_hermitianFundamentalBilin (J_G.apply_apply 1) hb_symm hb_J) ∧
      hωQ.isHermitian.toContMDiffRiemannianMetric.pullback q hq' hq_inj =
        TauCeti.leftInvariantMetric (m := ∞) (n := ∞) (by simp) b_cont
          (fun X Y ↦ hb_symm.eq X Y) hb_pos :=
  kahler_descent_of_isHermitian_isLieTwoCocycle Γ
    (Diffeomorph.refl 𝓘(ℝ, E) (MulAction.orbitRel.Quotient Γ G) ∞)
    hJG hπJ b hb_symm hb_pos hb_J hω₀_cocycle

end QuotientRefl

end LieComplexQuotientBridge

end Papers.arxiv_2410_04791
