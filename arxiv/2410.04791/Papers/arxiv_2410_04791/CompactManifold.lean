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
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic

/-!
# Hermitian-Symplectic Forms and Metrics on Complex Manifolds

Formalization under standard Lean axioms of the Hermitian-symplectic definitions, the `(2,0)`-form
characterization, and the taming symplectic form equivalences from Kexiang Cao and Fangyang Zheng,
*Streets-Tian Conjecture on Lie algebras with codimension $2$ abelian ideals*
(`arXiv:2410.04791v1`).

## Main declarations

- `Papers.arxiv_2410_04791.conjSmoothForm`: pointwise complex conjugation of smooth
  complex-valued differential forms.
- `Papers.arxiv_2410_04791.IsHermitianSymplecticForm`,
  `Papers.arxiv_2410_04791.IsHermitianSymplecticManifold`: Hermitian-symplectic forms and
  Riemannian metrics on a complex manifold.
- `Papers.arxiv_2410_04791.isHermitianSymplecticForm_iff_exists_type_two_zero`: `(2,0)`-form
  characterization `Ω = α + σ + ᾱ` of Hermitian-symplectic forms.
- `Papers.arxiv_2410_04791.exists_isHermitianSymplecticForm_iff_exists_isSymplectic_tames`,
  `Papers.arxiv_2410_04791.exists_isHermitianSymplecticManifold_iff_exists_isSymplectic_tames`:
  equivalence between admitting a Hermitian-symplectic metric/form and admitting a symplectic
  form taming the complex structure.

## Source correspondence

From `main.tex` (`arXiv:2410.04791v1`):
- Section 1 (lines 123–125): `IsHermitianSymplecticForm`, `IsHermitianSymplecticManifold`,
  `isHermitianSymplecticForm_iff_exists_type_two_zero`,
  `exists_isHermitianSymplecticForm_iff_exists_isSymplectic_tames`, and
  `exists_isHermitianSymplecticManifold_iff_exists_isSymplectic_tames`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousAlternatingMap FiberBundle Module Set TauCeti
open scoped ContDiff ComplexConjugate InnerProductSpace Manifold RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold

namespace Papers.arxiv_2410_04791

/-! ### Hermitian-Symplectic Forms and Metrics -/

section HermitianSymplectic

variable (Eℂ : Type*) [NormedAddCommGroup Eℂ] [NormedSpace ℂ Eℂ]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Eℂ M] [IsManifold 𝓘(ℂ, Eℂ) ∞ M]

/-- Pointwise complex conjugation of a smooth complex-valued `k`-form. -/
def conjSmoothForm {k : ℕ} (α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ k) : SmoothForm 𝓘(ℝ, Eℂ) M ℂ k :=
  SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α

/-- Definitional formula for `conjSmoothForm`. -/
theorem conjSmoothForm_def {k : ℕ} (α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ k) :
    conjSmoothForm Eℂ α = SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α := by rfl

/-- Pointwise evaluation of `conjSmoothForm`. -/
@[simp, grind =]
theorem conjSmoothForm_apply {k : ℕ} (α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ k) (x : M)
    (v : Fin k → TangentSpace 𝓘(ℝ, Eℂ) x) :
    (conjSmoothForm Eℂ α).1 x v = star (α.1 x v) := by
  rw [conjSmoothForm_def, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]; rfl

/-- A smooth real `2`-form `σ` on a complex manifold `M` is **Hermitian-symplectic** if `σ` is
Hermitian and occurs as the `(1,1)`-part of a `d`-closed smooth real `2`-form `Ω`. -/
def IsHermitianSymplecticForm (σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M) : Prop :=
  σ.IsHermitian Eℂ ∧ ∃ Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M, Ω.IsClosed ∧
    ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x),
      (1 / 2 : ℝ) * (Ω.eval₂ x u v +
        Ω.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x u)
          (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x v)) = σ.eval₂ x u v

variable {Eℂ}

/-- Definitional characterization of `IsHermitianSymplecticForm`. -/
theorem isHermitianSymplecticForm_def (σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M) :
    IsHermitianSymplecticForm Eℂ σ =
      (σ.IsHermitian Eℂ ∧ ∃ Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M, Ω.IsClosed ∧
        ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x),
          (1 / 2 : ℝ) * (Ω.eval₂ x u v +
            Ω.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x u)
              (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x v)) = σ.eval₂ x u v) := by
  rfl

/-- Unfolded characterization of `IsHermitianSymplecticForm`. -/
@[simp, grind =]
theorem isHermitianSymplecticForm_iff {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M} :
    IsHermitianSymplecticForm Eℂ σ ↔
      σ.IsHermitian Eℂ ∧ ∃ Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M, Ω.IsClosed ∧
        ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x),
          (1 / 2 : ℝ) * (Ω.eval₂ x u v +
            Ω.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x u)
              (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x v)) = σ.eval₂ x u v := by
  rfl

/-- Every Hermitian-symplectic `2`-form is Hermitian. -/
theorem IsHermitianSymplecticForm.isHermitian {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M}
    (hσ : IsHermitianSymplecticForm Eℂ σ) : σ.IsHermitian Eℂ := hσ.1

/-- Positive real scaling preserves `IsHermitianSymplecticForm`. -/
theorem IsHermitianSymplecticForm.smul_of_pos {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M}
    (hσ : IsHermitianSymplecticForm Eℂ σ) {c : ℝ} (hc : 0 < c) :
    IsHermitianSymplecticForm Eℂ (c • σ) := by
  rcases hσ with ⟨h_herm, Ω, hΩ_closed, hΩ_part⟩
  refine ⟨h_herm.smul_of_pos hc, c • Ω, hΩ_closed.smul c, fun x u v ↦ ?_⟩
  simp only [SmoothForm.eval₂_smul, smul_eq_mul, ← hΩ_part x u v]; ring

/-- Sums of Hermitian-symplectic forms are Hermitian-symplectic. -/
theorem IsHermitianSymplecticForm.add {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, Eℂ) M}
    (h₁ : IsHermitianSymplecticForm Eℂ σ₁) (h₂ : IsHermitianSymplecticForm Eℂ σ₂) :
    IsHermitianSymplecticForm Eℂ (σ₁ + σ₂) := by
  rcases h₁ with ⟨hh₁, Ω₁, hc₁, hp₁⟩
  rcases h₂ with ⟨hh₂, Ω₂, hc₂, hp₂⟩
  refine ⟨hh₁.add hh₂, Ω₁ + Ω₂, hc₁.add hc₂, fun x u v ↦ ?_⟩
  simp only [SmoothBundleForm.eval₂_add, ← hp₁ x u v, ← hp₂ x u v]; ring

/-- Every Kähler form on `M` is Hermitian-symplectic (with `Ω = σ`). -/
theorem isHermitianSymplecticForm_of_isKahler {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M}
    (hσ : σ.IsKahler Eℂ) : IsHermitianSymplecticForm Eℂ σ := by
  refine ⟨hσ.isHermitian, σ, hσ.isClosed, fun x u v ↦ ?_⟩
  rw [SmoothTwoForm.invariant_iff.mp hσ.invariant x u v]; ring

section MetricDef

variable (Eℂ M) [FiniteDimensional ℂ Eℂ]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x)]

/-- A smooth Riemannian metric on a complex manifold `M` is **Hermitian-symplectic** if the
complex structure is Riemannian-Hermitian and its fundamental `2`-form is Hermitian-symplectic. -/
def IsHermitianSymplecticManifold : Prop :=
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).IsRiemannianHermitian ∧
    IsHermitianSymplecticForm Eℂ
      (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).fundamentalTwoForm

/-- Definitional characterization of `IsHermitianSymplecticManifold`. -/
theorem isHermitianSymplecticManifold_def :
    IsHermitianSymplecticManifold Eℂ M =
      (have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
      (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).IsRiemannianHermitian ∧
        IsHermitianSymplecticForm Eℂ
          (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).fundamentalTwoForm) := by
  rfl

/-- Unfolded characterization of `IsHermitianSymplecticManifold`. -/
@[simp, grind =]
theorem isHermitianSymplecticManifold_iff :
    IsHermitianSymplecticManifold Eℂ M ↔
      have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
      (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).IsRiemannianHermitian ∧
        IsHermitianSymplecticForm Eℂ
          (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).fundamentalTwoForm := by
  rfl

/-- Every Kähler metric on `M` is Hermitian-symplectic. -/
theorem isHermitianSymplecticManifold_of_isKahlerStructure
    (hK : have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
      (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).IsKahlerStructure) :
    IsHermitianSymplecticManifold Eℂ M := by
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  exact ⟨hK.1, isHermitianSymplecticForm_of_isKahler
    ((SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hK.1).mp hK)⟩

end MetricDef

private lemma isClosed_iff_mextDerivₗ_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (φ : SmoothForm 𝓘(ℝ, Eℂ) M F k) :
    φ.IsClosed ↔ mextDerivₗ 𝓘(ℝ, Eℂ) k φ = 0 := by
  rw [φ.isClosed_def, Subtype.ext_iff, mextDerivₗ_apply]; rfl

private lemma isClosed_mapCoeff {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {k : ℕ}
    {φ : SmoothForm 𝓘(ℝ, Eℂ) M F k} (hφ : φ.IsClosed) :
    (SmoothForm.mapCoeff L φ).IsClosed := by
  rw [isClosed_iff_mextDerivₗ_eq_zero] at hφ ⊢
  rw [SmoothForm.mextDerivₗ_mapCoeff, hφ, _root_.map_zero]

private lemma type_two_zero_add_apply_J_eq_zero
    {α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ 2}
    (hα : α.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M) 2 0)
    (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x) :
    α.1 x ![u, v] + α.1 x ![SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x u,
      SmoothAlmostComplexStructure.ofComplexManifold Eℂ M x v] = 0 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
  have hJ (w : TangentSpace 𝓘(ℝ, Eℂ) x) : J.toEndomorphism x (J.toEndomorphism x w) = -w :=
    J.apply_apply x w
  have hproj : (J.toEndomorphism x).typeProjection 1 1 (α.1 x) = 0 :=
    (hα.apply x).typeProjection_of_ne (by decide)
  have heval := congrArg (fun β : TangentSpace 𝓘(ℝ, Eℂ) x [⋀^Fin 2]→L[ℝ] ℂ ↦ β ![u, v]) hproj
  rw [(J.toEndomorphism x).typeProjection_one_one_apply hJ (α.1 x) u v,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at heval
  exact (smul_eq_zero.mp heval).resolve_left (by norm_num)

/-- **`(2,0)`-form characterization of Hermitian-symplectic forms**: a Hermitian form `σ` is
Hermitian-symplectic iff there exists a smooth `(2,0)`-form `α` such that `α + σ + ᾱ` is
`d`-closed. -/
theorem isHermitianSymplecticForm_iff_exists_type_two_zero
    {σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M} (hσ : σ.IsHermitian Eℂ) :
    IsHermitianSymplecticForm Eℂ σ ↔
      ∃ α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ 2,
        α.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M) 2 0 ∧
        (α + SmoothForm.mapCoeff Complex.ofRealCLM σ + conjSmoothForm Eℂ α).IsClosed := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
  constructor
  · rintro ⟨-, Ω, hΩ_closed, hΩ_part⟩
    let Ωℂ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ 2 := SmoothForm.mapCoeff Complex.ofRealCLM Ω
    let α : SmoothForm 𝓘(ℝ, Eℂ) M ℂ 2 := J.typeProjection 2 0 Ωℂ
    refine ⟨α, J.isOfType_typeProjection (by omega) Ωℂ, ?_⟩
    suffices hsum : α + SmoothForm.mapCoeff Complex.ofRealCLM σ + conjSmoothForm Eℂ α = Ωℂ by
      rw [hsum]; exact isClosed_mapCoeff Complex.ofRealCLM hΩ_closed
    ext x v
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    have hJ (w : TangentSpace 𝓘(ℝ, Eℂ) x) : J.toEndomorphism x (J.toEndomorphism x w) = -w :=
      J.apply_apply x w
    rw [hv]
    simp only [Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      conjSmoothForm_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      Complex.ofRealCLM_apply]
    have hα_eval (u w : TangentSpace 𝓘(ℝ, Eℂ) x) :
        α.1 x ![u, w] = (4 : ℂ)⁻¹ • (Ωℂ.1 x ![u, w] - Ωℂ.1 x ![J x u, J x w] -
          Complex.I • (Ωℂ.1 x ![J x u, w] + Ωℂ.1 x ![u, J x w])) := by
      change (J.typeProjection 2 0 Ωℂ).1 x ![u, w] = _
      rw [SmoothAlmostComplexStructure.coe_typeProjection]
      exact (J.toEndomorphism x).typeProjection_two_zero_apply hJ (Ωℂ.1 x) u w
    rw [hα_eval (v 0) (v 1)]
    simp only [Ωℂ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply,
      ← SmoothBundleForm.eval₂_apply]
    have hpart := hΩ_part x (v 0) (v 1)
    change (1 / 2 : ℝ) * (Ω.eval₂ x (v 0) (v 1) + Ω.eval₂ x (J x (v 0)) (J x (v 1))) =
      σ.eval₂ x (v 0) (v 1) at hpart
    rw [← hpart]
    simp only [smul_eq_mul, Complex.star_def, map_mul, map_inv₀, map_ofNat, map_sub, map_add,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · rintro ⟨α, hα_type, hclosed⟩
    let Ψ : SmoothForm 𝓘(ℝ, Eℂ) M ℂ 2 :=
      α + SmoothForm.mapCoeff Complex.ofRealCLM σ + conjSmoothForm Eℂ α
    let Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M := SmoothForm.mapCoeff Complex.reCLM Ψ
    refine ⟨hσ, Ω, isClosed_mapCoeff Complex.reCLM hclosed, fun x u v ↦ ?_⟩
    have hα_cancel := type_two_zero_add_apply_J_eq_zero hα_type x u v
    have hconj_cancel : star (α.1 x ![u, v]) + star (α.1 x ![J x u, J x v]) = 0 := by
      rw [← star_add]; exact star_eq_zero.mpr hα_cancel
    have hσ_inv : σ.eval₂ x (J x u) (J x v) = σ.eval₂ x u v :=
      SmoothTwoForm.invariant_iff.mp (SmoothTwoForm.isRealOneOne_iff.mp hσ.isRealOneOne) x u v
    have hΩ_eval (a b : TangentSpace 𝓘(ℝ, Eℂ) x) :
        Ω.eval₂ x a b = (α.1 x ![a, b]).re + σ.eval₂ x a b + (star (α.1 x ![a, b])).re := by
      rw [SmoothBundleForm.eval₂_apply]
      simp only [Ω, Ψ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
        Submodule.coe_add, Pi.add_apply, ContinuousAlternatingMap.add_apply, conjSmoothForm_apply,
        Complex.ofRealCLM_apply, Complex.add_re, Complex.ofReal_re]
      rw [SmoothBundleForm.eval₂_apply]
    rw [hΩ_eval u v, hΩ_eval (J x u) (J x v), hσ_inv]
    have hre1 : (α.1 x ![u, v]).re + (α.1 x ![J x u, J x v]).re = 0 := by
      rw [← Complex.add_re]; exact congrArg Complex.re hα_cancel
    have hre2 : (star (α.1 x ![u, v])).re + (star (α.1 x ![J x u, J x v])).re = 0 := by
      rw [← Complex.add_re]; exact congrArg Complex.re hconj_cancel
    linarith

/-- A complex manifold admits a Hermitian-symplectic form iff it admits a symplectic form taming
its complex structure. -/
theorem exists_isHermitianSymplecticForm_iff_exists_isSymplectic_tames :
    (∃ σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M, IsHermitianSymplecticForm Eℂ σ) ↔
      ∃ Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M,
        Ω.IsSymplectic ∧ Ω.Tames (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
  constructor
  · rintro ⟨σ, hσ, Ω, hΩ_closed, hΩ_part⟩
    have htame : Ω.Tames J := SmoothTwoForm.tames_iff.mpr fun x v hv ↦ by
      have hpart := hΩ_part x v (J x v)
      rw [J.apply_apply x v, SmoothBundleForm.eval₂_neg_right,
        SmoothBundleForm.eval₂_swap Ω x (J x v) v, neg_neg] at hpart
      have heq : Ω.eval₂ x v (J x v) = σ.eval₂ x v (J x v) := by linarith
      rw [heq]; exact SmoothTwoForm.tames_iff.mp hσ.tames x v hv
    exact ⟨Ω, ⟨hΩ_closed, htame.isNondegenerate⟩, htame⟩
  · rintro ⟨Ω, hΩ_symp, hΩ_tame⟩
    let σ : SmoothTwoForm 𝓘(ℝ, Eℂ) M := SmoothForm.mapCoeff Complex.reCLM
      (J.typeProjection 1 1 (SmoothForm.mapCoeff Complex.ofRealCLM Ω))
    have hσ_eval (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x) :
        σ.eval₂ x u v = (1 / 2 : ℝ) * (Ω.eval₂ x u v + Ω.eval₂ x (J x u) (J x v)) := by
      have hJ (w : TangentSpace 𝓘(ℝ, Eℂ) x) : J.toEndomorphism x (J.toEndomorphism x w) = -w :=
        J.apply_apply x w
      rw [SmoothBundleForm.eval₂_apply]
      simp only [σ, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, Complex.reCLM_apply,
        SmoothAlmostComplexStructure.coe_typeProjection]
      rw [(J.toEndomorphism x).typeProjection_one_one_apply hJ _ u v]
      simp only [RoughForm.mapCoeff_apply, Complex.ofRealCLM_apply, ← SmoothBundleForm.eval₂_apply,
        smul_eq_mul]
      norm_num [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hσ_inv : σ.Invariant J := SmoothTwoForm.invariant_iff.mpr fun x u v ↦ by
      rw [hσ_eval x (J x u) (J x v), hσ_eval x u v, J.apply_apply x u, J.apply_apply x v,
        SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg]; ring
    have hσ_tame : σ.Tames J := SmoothTwoForm.tames_iff.mpr fun x v hv ↦ by
      rw [hσ_eval x v (J x v), J.apply_apply x v, SmoothBundleForm.eval₂_neg_right,
        SmoothBundleForm.eval₂_swap Ω x (J x v) v, neg_neg]
      linarith [SmoothTwoForm.tames_iff.mp hΩ_tame x v hv]
    exact ⟨σ, SmoothTwoForm.isHermitian_iff.mpr ⟨hσ_inv, hσ_tame⟩,
      Ω, hΩ_symp.isClosed, fun x u v ↦ (hσ_eval x u v).symm⟩

/-- A finite-dimensional complex manifold admits a smooth Hermitian-symplectic Riemannian metric
iff it admits a symplectic form taming its complex structure. -/
theorem exists_isHermitianSymplecticManifold_iff_exists_isSymplectic_tames
    [FiniteDimensional ℂ Eℂ] :
    (∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Eℂ) ∞ Eℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x),
        let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := ⟨g.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ
          (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := Bundle.instIsContMDiffRiemannianBundle g
        IsHermitianSymplecticManifold Eℂ M) ↔
      ∃ Ω : SmoothTwoForm 𝓘(ℝ, Eℂ) M,
        Ω.IsSymplectic ∧ Ω.Tames (SmoothAlmostComplexStructure.ofComplexManifold Eℂ M) := by
  have : FiniteDimensional ℝ Eℂ := FiniteDimensional.trans ℝ ℂ Eℂ
  rw [← exists_isHermitianSymplecticForm_iff_exists_isSymplectic_tames]
  constructor
  · rintro ⟨g, hM⟩
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := Bundle.instIsContMDiffRiemannianBundle g
    exact ⟨(SmoothAlmostComplexStructure.ofComplexManifold Eℂ M).fundamentalTwoForm, hM.2⟩
  · rintro ⟨σ, hσ⟩
    let J := SmoothAlmostComplexStructure.ofComplexManifold Eℂ M
    let g := hσ.isHermitian.toContMDiffRiemannianMetric
    refine ⟨g, ?_⟩
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, Eℂ) ∞ Eℂ
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Eℂ) x) := Bundle.instIsContMDiffRiemannianBundle g
    have hinner (x : M) (u v : TangentSpace 𝓘(ℝ, Eℂ) x) : ⟪u, v⟫ = σ.eval₂ x u (J x v) :=
      hσ.isHermitian.toContMDiffRiemannianMetric_inner x u v
    have hinv := SmoothTwoForm.invariant_iff.mp
      (SmoothTwoForm.isRealOneOne_iff.mp hσ.isHermitian.isRealOneOne)
    have hHerm : J.IsRiemannianHermitian := fun x u v ↦ by
      rw [hinner x (J x u) (J x v), hinner x u v]; exact hinv x u (J x v)
    have hfund : J.fundamentalTwoForm = σ := SmoothBundleForm.ext_eval₂ fun x u v ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq x u v, hinner x (J x u) v]; exact hinv x u v
    exact ⟨hHerm, hfund ▸ hσ⟩

end HermitianSymplectic

end Papers.arxiv_2410_04791

end
